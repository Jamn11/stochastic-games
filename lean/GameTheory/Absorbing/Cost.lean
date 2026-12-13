import GameTheory.Absorbing.Punishment
import GameTheory.Descent

/-! Section 2. Inductively generated finite plans, their true infimum,
and its Lipschitz and stage inequalities. -/
noncomputable section
open Function Set Finset
namespace SG

namespace Arena
variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

def lower (d : ℝ) (i : I) := G.m i - d
def box (d : ℝ) := Icc (G.lower d) (fun _ => (1:ℝ))

theorem lower_mem {d : ℝ} (hd : 0 ≤ d) : G.lower d ∈ G.box d :=
  ⟨le_rfl,fun i => (sub_le_self _ hd).trans (G.m_unit i).2⟩

theorem in_unit {d : ℝ} (hd : d ≤ 1/8) {y : I → ℝ} (hy : y ∈ G.box d) (i : I) :
    y i ∈ Icc (0:ℝ) 1 := by
  have hl : G.m i - d ≤ y i := hy.1 i
  exact ⟨by linarith [(G.m_bounds i).1], hy.2 i⟩

def Allowed (d τ : ℝ) (x : Profile A) (y : I → ℝ) : Prop :=
  G.H x y ∈ G.box d ∧ ∀ i (b : A i),
    G.value (update x i (Law.dirac b)) i (y i) ≤
      G.H x y i + τ * (G.p x + G.p (update x i (Law.dirac b)))

/-- A chain has exactly three constructors. Its cost and starting promise
are indices, so an existence proof has to supply the permitted operations. -/
inductive Plan (d τ : ℝ) : (I → ℝ) → ℝ → Prop where
  | leaf {v} (hv : v ∈ G.box d) : Plan d τ v 1
  | gap {v y c} (hv : v ∈ G.box d) (tail : Plan d τ y c) :
      Plan d τ v (dist v y + c)
  | stage {x y c} (h : G.Allowed d τ x y) (tail : Plan d τ y c) :
      Plan d τ (G.H x y) ((1-G.p x)*c)

variable {G} {d τ : ℝ} {y v : I → ℝ} {c : ℝ}
theorem Plan.mem (h : G.Plan d τ y c) : y ∈ G.box d := by
  cases h with
  | leaf hv => exact hv
  | gap hv _ => exact hv
  | stage ha _ => exact ha.1

theorem Plan.nonneg (h : G.Plan d τ y c) : 0 ≤ c := by
  induction h with
  | leaf => norm_num
  | gap _ _ ih => exact add_nonneg dist_nonneg ih
  | stage _ _ ih => exact mul_nonneg (sub_nonneg.mpr (G.p_bounds _).2) ih

variable (G) (d τ)

/-- The extra initial gap extends the infimum to the ambient space.
On the box it is just the infimum of realizable costs, as proved below. -/
def costs (v : I → ℝ) : Set ℝ :=
  {u | ∃ y c, G.Plan d τ y c ∧ u = dist v y + c}

def U (v : I → ℝ) : ℝ := sInf (G.costs d τ v)

theorem costs_nonneg (v : I → ℝ) : ∀ u ∈ G.costs d τ v, (0:ℝ) ≤ u := by
  rintro _ ⟨y,c,h,rfl⟩
  exact add_nonneg dist_nonneg h.nonneg

theorem costs_nonempty (hd : 0 ≤ d) (v : I → ℝ) : (G.costs d τ v).Nonempty :=
  ⟨_,G.lower d,1,Plan.leaf (G.lower_mem hd),rfl⟩

variable {G d τ}
theorem Plan.cost_le (h : G.Plan d τ y c) : G.U d τ y ≤ c :=
  csInf_le ⟨0,G.costs_nonneg _ _ _⟩ ⟨y,c,h,by simp⟩

theorem Plan.gap_cost_le (h : G.Plan d τ y c) (v : I → ℝ) :
    G.U d τ v ≤ dist v y + c :=
  csInf_le ⟨0,G.costs_nonneg _ _ _⟩ ⟨y,c,h,rfl⟩

theorem realize (hv : v ∈ G.box d) {u : ℝ} (hu : u ∈ G.costs d τ v) :
    G.Plan d τ v u := by
  obtain ⟨y,c,h,rfl⟩ := hu
  exact Plan.gap hv h

variable (G) (τ)
theorem U_nonneg (hd : 0 ≤ d) (y : I → ℝ) : 0 ≤ G.U d τ y :=
  le_csInf (G.costs_nonempty d τ hd y) (G.costs_nonneg _ _ _)

theorem U_le_one (hy : y ∈ G.box d) : G.U d τ y ≤ 1 :=
  (Plan.leaf hy).cost_le

theorem continuous_U (hd : 0 ≤ d) : Continuous (G.U d τ) := by
  apply continuous_one_lip
  intro x y
  rw [sub_le_comm]
  apply le_csInf (G.costs_nonempty d τ hd y)
  rintro _ ⟨z,c,hc,rfl⟩
  linarith [hc.gap_cost_le x,dist_triangle x y z]

variable {G τ}
theorem drop {x : Profile A} (hd : 0 ≤ d) (hy : y ∈ G.box d)
    (ha : G.Allowed d τ x y) :
    G.U d τ (G.H x y) ≤ (1-G.p x)*G.U d τ y := by
  rcases (G.p_bounds x).2.eq_or_lt with e|e
  · rw [e,sub_self,zero_mul]
    simpa only [e,sub_self,zero_mul] using (Plan.stage ha (Plan.leaf hy)).cost_le
  rw [mul_comm,← div_le_iff₀ (sub_pos.mpr e)]
  apply le_csInf (G.costs_nonempty d τ hd y)
  intro u hu
  rw [div_le_iff₀ (sub_pos.mpr e),mul_comm]
  exact (Plan.stage ha (realize hy hu)).cost_le

theorem cheap (hd : 0 ≤ d) (hy : y ∈ G.box d) {a : ℝ} (h : G.U d τ y < a) :
    ∃ c, G.Plan d τ y c ∧ c < a := by
  obtain ⟨c,hc,he⟩ := exists_lt_of_csInf_lt (G.costs_nonempty d τ hd y) h
  exact ⟨c,realize hy hc,he⟩

variable (G) [Nonempty I]

def slack (y : I → ℝ) : ℝ := Finset.univ.inf' univ_nonempty (fun i => y i - G.rho i)

theorem slack_le (y : I → ℝ) (i : I) : G.slack y ≤ y i - G.rho i :=
  inf'_le (fun j => y j - G.rho j) (mem_univ i)

theorem slack_min (y : I → ℝ) : ∃ i, G.slack y = y i - G.rho i :=
  let ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun i => y i - G.rho i)
  ⟨i,hi⟩

theorem le_slack {u : ℝ} (h : ∀ i, u ≤ y i - G.rho i) : u ≤ G.slack y :=
  le_inf' _ _ fun i _ => h i

theorem continuous_slack : Continuous G.slack := by
  apply continuous_one_lip
  intro y z
  obtain ⟨i,hi⟩ := G.slack_min z
  linarith [G.slack_le y i,(abs_le.mp (coordinate_dist y z i)).2]

end Arena
end SG
