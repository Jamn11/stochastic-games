import GameTheory.Law

/-!
Model and quantifiers. States and the entire joint action at each preceding
stage are public. A history is in chronological order. The next/current
state is passed as a separate argument. There are no correlation devices.
-/
noncomputable section
open Function Set Filter Topology
namespace SG

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]

structure Game (S : Type) {I : Type} (A : I → Type) [Fintype S] where
  r : S → Joint A → I → ℝ
  q : S → Joint A → Law S

abbrev History (S : Type) {I : Type} (A : I → Type) := List (S × Joint A)
abbrev Behavior (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] :=
  History S A → S → Profile A
abbrev Reply (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] (i : I) :=
  History S A → S → Law (A i)

def after (σ : Behavior S A) (s : S) (a : Joint A) : Behavior S A :=
  fun h => σ ((s,a)::h)
def tailReply {i : I} (π : Reply S A i) (s : S) (a : Joint A) : Reply S A i :=
  fun h => π ((s,a)::h)

def prepend (x : S → Profile A) (t : S → Joint A → Behavior S A) : Behavior S A
  | [],s => x s
  | (s,a)::h,z => t s a h z

@[simp] theorem after_prepend (x : S → Profile A) (t : S → Joint A → Behavior S A)
    (s : S) (a : Joint A) : after (prepend x t) s a = t s a := rfl

def constBehavior (x : Profile A) : Behavior S A := fun _ _ => x

variable [DecidableEq I]

/-- A replacement at *every* history, including histories of probability zero. -/
def deviate (σ : Behavior S A) (i : I) (π : Reply S A i) : Behavior S A :=
  fun h z => update (σ h z) i (π h z)

theorem after_deviate (σ : Behavior S A) (i : I) (π : Reply S A i) (s : S) (a : Joint A) :
    after (deviate σ i π) s a = deviate (after σ s a) i (tailReply π s a) := rfl

namespace Game
variable [Fintype I] [Fintype S] (G : Game S A)

/-- Expected sum of the first k stage rewards, by conditioning on the
current independent joint move, then on the next state. -/
def total : ℕ → S → Behavior S A → I → ℝ
  | 0, _, _, _ => 0
  | k+1, s, σ, i => (joint (σ [] s)).avg fun a =>
      G.r s a i + (G.q s a).avg fun z => total k z (after σ s a) i

@[simp] theorem total_zero (s : S) (σ : Behavior S A) (i : I) : G.total 0 s σ i = 0 := rfl

theorem total_step (k : ℕ) (s : S) (σ : Behavior S A) (i : I) :
    G.total (k+1) s σ i = (joint (σ [] s)).avg (fun a =>
      G.r s a i + (G.q s a).avg fun z => G.total k z (after σ s a) i) := rfl

def gamma (k : ℕ) (z : S) (σ : Behavior S A) (i : I) := G.total k z σ i / (k:ℝ)

/-- One target for the game, and for each ε one profile and one threshold.
The deviator may condition on the entire observed history. -/
def Uniform (g : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (σ : Behavior S A) (K : ℕ),
    ∀ k : ℕ, K ≤ k → ∀ z i,
      |G.gamma k z σ i - g z i| ≤ ε ∧
      ∀ π : Reply S A i, G.gamma k z (deviate σ i π) i ≤ g z i + ε

def HasUniform : Prop := ∃ g, G.Uniform g

/-- A uniform estimate in total rewards. The additive constant may depend
on the chosen construction but cannot depend on the deviation or horizon. -/
def Bounds (σ : Behavior S A) (z : S) (v : I → ℝ) (e D : ℝ) : Prop :=
  ∀ k : ℕ, ∀ i, (k:ℝ) * (v i - e) - D ≤ G.total k z σ i ∧
    G.total k z σ i ≤ k * (v i + e) + D ∧
    ∀ π : Reply S A i, G.total k z (deviate σ i π) i ≤ k * (v i + e) + D

theorem total_range (hb : ∀ z a i, G.r z a i ∈ Icc (0:ℝ) 1)
    (k : ℕ) (z : S) (σ : Behavior S A) (i : I) :
    G.total k z σ i ∈ Icc 0 (k:ℝ) := by
  induction k generalizing z σ with
  | zero => simp
  | succ k ih =>
    rw [G.total_step, Nat.cast_succ]
    constructor
    · apply Law.lower
      intro a
      exact add_nonneg (hb z a i).1 (Law.lower _ fun s => (ih s _).1)
    · apply Law.upper
      intro a
      rw [add_comm (k:ℝ)]
      exact add_le_add (hb z a i).2 (Law.upper _ fun s => (ih s _).2)

/-- Compactness removes the tolerance-dependence of the approximate target. -/
theorem hasUniform_of_bounds (lo hi : S → I → ℝ)
    (h : ∀ e : ℝ, 0 < e → ∃ v ∈ Icc lo hi, ∃ (σ : Behavior S A) (D : ℝ),
      ∀ z, G.Bounds σ z (v z) e D) : G.HasUniform := by
  let e : ℕ → ℝ := fun n => 1 / (n+1:ℝ)
  have ep (n) : 0 < e n := by unfold e; positivity
  choose v hv σ D hσ using fun n => h _ (ep n)
  obtain ⟨g,_,φ,hφ,hg⟩ := (isCompact_Icc (a := lo) (b := hi)).isSeqCompact hv
  refine ⟨g, ?_⟩
  intro ε hε
  have he : Tendsto (e ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have heps : 0 < ε/3 := by linarith
  obtain ⟨m,hem,hgm⟩ := ((he.eventually (gt_mem_nhds heps)).and
    (hg.eventually (Metric.ball_mem_nhds g heps))).exists
  let n := φ m
  change e n < ε/3 at hem
  have hm : dist (v n) g < ε/3 := hgm
  obtain ⟨K,hK⟩ := exists_nat_gt (D n / (ε/3))
  refine ⟨σ n, K+1,?_⟩
  intro k hk z i
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hKk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
  have hD : D n < (k:ℝ) * (ε/3) := (div_lt_iff₀ heps).mp (hK.trans_le hKk)
  have hdist := (dist_pi_le_iff heps.le).mp
    ((dist_pi_le_iff heps.le).mp hm.le z) i
  rw [Real.dist_eq,abs_le] at hdist
  obtain ⟨hl,hu,hd⟩ := hσ n z k i
  have high (u : ℝ) (hu' : u ≤ k * (v n z i + e n) + D n) :
      u / k ≤ g z i + ε := by
    apply (div_le_iff₀ hk0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hdist.2 hk0.le, mul_le_mul_of_nonneg_left hem.le hk0.le]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,fun π => high _ (hd π)⟩
  · unfold gamma
    rw [le_sub_iff_add_le,le_div_iff₀ hk0]
    nlinarith [mul_le_mul_of_nonneg_left hdist.1 hk0.le,mul_le_mul_of_nonneg_left hem.le hk0.le]
  · unfold gamma
    linarith [high _ hu]

/-- Changing all stage rewards by a common positive affine map does not
change the existence problem. -/
theorem total_affine (G' : Game S A) (a b : ℝ) (hq : G'.q = G.q)
    (hr : ∀ s x i, G'.r s x i = b + a * G.r s x i)
    (k : ℕ) (z : S) (σ : Behavior S A) (i : I) :
    G'.total k z σ i = k*b + a * G.total k z σ i := by
  induction k generalizing z σ with
  | zero => simp
  | succ k ih =>
    rw [G'.total_step,G.total_step,Nat.cast_succ,hq]
    simp only [ih,hr,Law.add,Law.const,Law.mul]
    ring

theorem of_affine (G' : Game S A) (a b : ℝ) (ha : 0 < a) (hq : G'.q = G.q)
    (hr : ∀ s x i, G'.r s x i = b + a * G.r s x i)
    (h : G'.HasUniform) : G.HasUniform := by
  obtain ⟨g,hg⟩ := h
  refine ⟨fun s i => (g s i - b) / a, ?_⟩
  intro ε hε
  obtain ⟨σ,K,hσ⟩ := hg (a*ε) (mul_pos ha hε)
  refine ⟨σ,K+1,?_⟩
  intro k hk z i
  have hpos : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have eq (τ : Behavior S A) : G'.gamma k z τ i = b + a*G.gamma k z τ i := by
    simp only [gamma,G.total_affine G' a b hq hr]
    field_simp
    ring
  obtain ⟨h0,h1⟩ := hσ k (by omega) z i
  rw [eq,abs_le] at h0
  constructor
  · rw [abs_le]
    constructor
    · rw [le_sub_comm, div_le_iff₀ ha]
      linarith
    · rw [sub_le_comm,le_div_iff₀ ha]
      linarith
  · intro π
    specialize h1 π
    rw [eq] at h1
    rw [← sub_le_iff_le_add,le_div_iff₀ ha]
    linarith

end Game
end SG
