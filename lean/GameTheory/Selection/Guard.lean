import GameTheory.Expansion.Gradient

/-! A sequential variant of the protection against a single rival's
change. Each operation adds an unnormalized weight on one rival move.
At the candidate it subtracts precisely T times a squared shortfall.
The maximum of the modified comparison remains nonnegative because
the operation is a positive multiple of independent mixing by a rival. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
  {F : Profile A → ℝ} {i : I} {x : Profile A} {T : ℝ}

def Secures (i : I) (F : Profile A → ℝ) :=
  ∀ x, ∃ b, 0 ≤ F (force x i b)

namespace Shield

def weight (i : I) (x : Profile A) (T : ℝ) (e : Σ j, A j) (F : Profile A → ℝ) :=
  if e.1 = i then 0 else T * max 0 (-F (force x e.1 e.2))

def step (i : I) (x : Profile A) (T : ℝ) (e : Σ j, A j) (F : Profile A → ℝ)
    (y : Profile A) := F y + weight i x T e F * F (force y e.1 e.2)

def protect (i : I) (x : Profile A) (T : ℝ) (F : Profile A → ℝ) :
    List (Σ j, A j) → Profile A → ℝ
  | [] => F
  | e :: L => step i x T e (protect i x T F L)

variable {L : List (Σ j, A j)} {e : Σ j, A j}

theorem multi (i : I) (x : Profile A) (T : ℝ) (h : Multi F) (L : List (Σ j, A j)) :
    Multi (protect i x T F L) := by
  induction L with
  | nil => exact h
  | cons e L ih => exact ih.add ((ih.at_force _ _).mul _)

theorem weight_nn (ht : 0 ≤ T) : 0 ≤ weight i x T e F := by
  unfold weight
  split
  · exact le_rfl
  exact mul_nonneg ht (le_max_left _ _)

theorem step_secure (h : Multi F) (hs : Secures i F) (ht : 0 ≤ T) :
    Secures i (step i x T e F) := by
  by_cases he : e.1 = i
  · simpa only [Secures,step,weight,if_pos he,zero_mul,add_zero] using hs
  intro y
  let w := weight i x T e F
  have hw : 0 ≤ w := weight_nn ht
  have h₁ : 0 < 1+w := by linarith
  have hr : w/(1+w) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hw h₁.le,(div_le_iff₀ h₁).mpr (by linarith)⟩
  obtain ⟨b,hb⟩ := hs (update y e.1 ((y e.1).mix (Law.dirac e.2) _ hr))
  refine ⟨b,?_⟩
  rw [force,update_comm he,h.mix] at hb
  have heq : update (force y i b) e.1 (y e.1) = force y i b := by
    rw [force,update_comm (Ne.symm he),update_eq_self]
  change 0 ≤ (1-w/(1+w))*F (update (force y i b) e.1 (y e.1)) +
    w/(1+w)*F (force (force y i b) e.1 e.2) at hb
  rw [heq] at hb
  change 0 ≤ F (force y i b) + w * F (force (force y i b) e.1 e.2)
  field_simp at hb
  simpa only [zero_mul] using (le_div_iff₀ h₁).mp hb

theorem secure (x : Profile A) (ht : 0 ≤ T) (h : Multi F) (hs : Secures i F)
    (L : List (Σ j, A j)) : Secures i (protect i x T F L) := by
  induction L with
  | nil => exact hs
  | cons e L ih => exact step_secure (multi _ _ _ h L) ih ht

theorem continuous [TopologicalSpace Z] {u : Z → Profile A} {t : Z → ℝ}
    {f : Z → Profile A → ℝ} (i : I) (hu : Continuous u) (ht : Continuous t)
    (hf : ∀ y : Z → Profile A, Continuous y → Continuous fun k => f k (y k))
    (L : List (Σ j, A j)) (y : Z → Profile A) (hy : Continuous y) :
    Continuous fun k => protect i (u k) (t k) (f k) L (y k) := by
  induction L generalizing y with
  | nil => exact hf y hy
  | cons e L ih =>
    have hc {b : Z → Profile A} (hb : Continuous b) :
        Continuous fun k => force (b k) e.1 e.2 :=
      (continuous_update e.1).comp (hb.prodMk continuous_const)
    simp only [protect,step]
    apply (ih y hy).add
    apply Continuous.mul _ (ih _ (hc hy))
    by_cases he : e.1 = i
    · simp only [weight,if_pos he]; exact continuous_const
    simp only [weight,if_neg he]
    exact ht.mul (continuous_const.max (ih _ (hc hu)).neg)

theorem falls (ht : 0 ≤ T) : step i x T e F x ≤ F x := by
  unfold step
  apply add_le_of_nonpos_right
  by_cases hh : F (force x e.1 e.2) ≤ 0
  · exact mul_nonpos_of_nonneg_of_nonpos (weight_nn ht) hh
  simp only [weight,max_eq_left (neg_nonpos.mpr (not_le.mp hh).le),mul_zero,ite_self,
    zero_mul,le_refl]

theorem le (ht : 0 ≤ T) : protect i x T F L x ≤ F x := by
  induction L with
  | nil => exact le_rfl
  | cons e L ih => exact (falls ht).trans ih

theorem loss (he : e.1 ≠ i) :
    T * (max 0 (-F (force x e.1 e.2)))^2 ≤ F x - step i x T e F x := by
  unfold step weight
  rw [if_neg he]
  rcases le_total 0 (-F (force x e.1 e.2)) with h|h
  · rw [max_eq_right h]; exact le_of_eq (by ring)
  rw [max_eq_left h]; simp

end Shield
end SG
