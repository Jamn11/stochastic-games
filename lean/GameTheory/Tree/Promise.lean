import GameTheory.Tree.Moment

/-! Promise boxes, the finite-tree rules and their cost function. The
variance allowance uses the full second moment, including terminal
outcomes. This only enlarges the allowance from the manuscript. The
proof of implementation below uses this larger quantity throughout. -/
noncomputable section
open Set Finset Function
open scoped Classical
namespace SG.Game
open Moment
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def box (s : S) (η : ℝ) := Icc (fun i => G.level s i - η) (fun _ => (1:ℝ))

def Inside (s : S) (η : ℝ) (v : I → ℝ) : Prop :=
  v ∈ G.box s η ∧ ∀ i, v i ∈ Icc (0:ℝ) 1

def ended (T : Set S) (o : Joint A × S) : Prop := o.2 ∈ T

def hazard (T : Set S) (s : S) (x : Profile A) :=
  prob (G.outcome s x) (ended (A := A) T)

def amount (T : Set S) (s : S) (x : Profile A) (z : Joint A × S → I → ℝ) (v : I → ℝ) :=
  mass (G.outcome s x) (ended T) z v

/-- A one-step prescription with conditional promise estimates. -/
structure Offer (T : Set S) (η : ℝ) (s : S) (x : Profile A) (z : Joint A × S → I → ℝ)
    (v : I → ℝ) (Z : Score A) : Prop where
  terminal : ∀ o, ended T o → z o = G.level o.2
  mean : Mean (G.outcome s x) z v
  outside : ∀ i (b : A i), ¬ 0 < (x i).val b →
    (G.outcome s (update x i (Law.dirac b))).avg (fun o => G.level o.2 i) ≤ v i + 2*η
  center : ∀ i, (x i).avg (Z i) = 0
  size : ∀ i (b : A i), 0 < (x i).val b → |Z i b| ≤ η
  second : ∀ i, (x i).avg (fun b => (Z i b)^2) ≤ η^6 * G.amount T s x z v
  bound : ∀ i (b : A i), 0 < (x i).val b →
    (G.outcome s (update x i (Law.dirac b))).avg (fun o => z o i) ≤ v i + Z i b +
      η^3 * (G.hazard T s (update x i (Law.dirac b)) + G.hazard T s x)

/-- Each proof of Tree has finite height. At a play node, only outcomes
of positive probability under compliance need children. -/
inductive Tree (T : Set S) (η : ℝ) : S → (I → ℝ) → ℝ → Prop where
  | leaf {s v} (hs : s ∉ T) (hv : G.Inside s η v) : Tree T η s v 1
  | gap {s v z c} (hv : G.Inside s η v) (tail : Tree T η s z c) :
      Tree T η s v (dist v z + c)
  | call {s t y p z c} (hs : s ∉ T) (h : G.Call T s t y p)
      (hy : ∀ i, G.level t i ≤ y i + η) (hz : ∀ i, |z i - y i| ≤ η^3)
      (hv : G.Inside s η (G.output p t z)) (tail : Tree T η t z c) :
      Tree T η s (G.output p t z) (p.val t * c)
  | play {s v x z Z} (hs : s ∉ T) (hv : G.Inside s η v)
      (h : G.Offer T η s x z v Z) (c : Joint A × S → ℝ)
      (tail : ∀ o, 0 < (G.outcome s x).val o → ¬ ended T o → Tree T η o.2 (z o) (c o)) :
      Tree T η s v ((G.outcome s x).avg (keep (ended T) c))

variable {G} {T : Set S} {η : ℝ} {s : S} {v : I → ℝ} {c : ℝ}

theorem Tree.mem (h : G.Tree T η s v c) : G.Inside s η v := by
  cases h with
  | leaf _ hv => exact hv
  | gap hv _ => exact hv
  | call _ _ _ _ hv _ => exact hv
  | play _ hv _ _ _ => exact hv

theorem Tree.live (h : G.Tree T η s v c) : s ∉ T := by
  induction h with
  | leaf hs _ => exact hs
  | gap _ _ ih => exact ih
  | call hs _ _ _ _ _ _ => exact hs
  | play hs _ _ _ _ _ => exact hs

theorem Tree.nn (h : G.Tree T η s v c) : 0 ≤ c := by
  induction h with
  | leaf => exact zero_le_one
  | gap _ _ ih => exact add_nonneg dist_nonneg ih
  | @call _ t _ p _ _ _ _ _ _ _ _ ih => exact mul_nonneg (p.nn t) ih
  | play _ _ _ _ _ ih =>
    apply Law.lower_pos
    intro o ho
    unfold keep
    split
    · exact le_rfl
    next he => exact ih o ho he

/-- Lipschitz extension from admissible promises by the gap rule. -/
def costs (G : Game S A) (T : Set S) (η : ℝ) (s : S) (v : I → ℝ) :=
  {u : ℝ | ∃ z c, G.Tree T η s z c ∧ u = dist v z + c}

def cost (G : Game S A) (T : Set S) (η : ℝ) (s : S) (v : I → ℝ) :=
  sInf (G.costs T η s v)

theorem costs_nn (v : I → ℝ) : ∀ u ∈ G.costs T η s v, 0 ≤ u := by
  rintro _ ⟨z,c,h,rfl⟩
  exact add_nonneg dist_nonneg h.nn

theorem Tree.gap_cost (h : G.Tree T η s v c) (w : I → ℝ) :
    G.cost T η s w ≤ dist w v + c :=
  csInf_le ⟨0,costs_nn _⟩ ⟨v,c,h,rfl⟩

theorem Tree.cost_le (h : G.Tree T η s v c) : G.cost T η s v ≤ c := by
  simpa only [dist_self,zero_add] using h.gap_cost v

theorem inside_unit {η : ℝ} (hv : G.Inside s η v) (i : I) :
    G.level s i ≤ v i + η := by
  have h : G.level s i - η ≤ v i := hv.1.1 i
  linarith

theorem cost_lt_tree (hv : G.Inside s η v) (hs : s ∉ T) {b : ℝ} (h : G.cost T η s v < b) :
    ∃ c < b, G.Tree T η s v c := by
  have hn : (G.costs T η s v).Nonempty := ⟨_,v,1,.leaf hs hv,rfl⟩
  obtain ⟨c,⟨z,d,ht,rfl⟩,hc⟩ := exists_lt_of_csInf_lt hn h
  exact ⟨_,hc,.gap hv ht⟩

theorem cost_upper (hv : G.Inside s η v) (hs : s ∉ T) :
    G.cost T η s v ≤ 1 := (Tree.leaf hs hv).cost_le

theorem cost_nonneg (hv : G.Inside s η v) (hs : s ∉ T) :
    0 ≤ G.cost T η s v :=
  le_csInf ⟨_,v,1,.leaf hs hv,rfl⟩ (costs_nn _)

end SG.Game
