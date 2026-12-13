import GameTheory.Tree.Promise

/-! Deterministic accounts for implementing finite trees. The variable
l is normalized expenditure on gaps and termination risks. C contains
the accumulated centered scores. The honest potential pays for stopping
when l or a score becomes too large. The deviation bound is affine in
the expenditure and the player's own score. -/
noncomputable section
open Function Set Finset
namespace SG.Account
open Moment

variable {I : Type} [Fintype I] {η l c : ℝ} {v C : I → ℝ}

def β (I : Type) [Fintype I] (η : ℝ) := η^2 + Fintype.card I * η^6 / η^2
def A (I : Type) [Fintype I] (η : ℝ) := 1 + 1/η + 2*Fintype.card I*β I η
def D (η l : ℝ) (C v : I → ℝ) (c : ℝ) :=
  A I η * c + l + Moment.sq C/η^2 + β I η * slack v
def E (η l : ℝ) (C : I → ℝ) (i : I) := 7*η - η*l - C i

structure Valid (η l : ℝ) (C : I → ℝ) : Prop where
  nn : 0 ≤ l
  le : l ≤ 2
  score : ∀ i, C i ≤ 2*η

structure Active (η l : ℝ) (C : I → ℝ) (c : ℝ) : Prop where
  nn : 0 ≤ l
  le : l ≤ 1
  score : ∀ i, C i ≤ η
  budget : c < η

theorem β_nonneg (I : Type) [Fintype I] (η : ℝ) : 0 ≤ β I η := by unfold β; positivity

theorem A_one (I : Type) [Fintype I] (_hη : 0 < η) : 1 + 1/η ≤ A I η :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (β_nonneg _ _))

omit [Fintype I] in
theorem valid_E (hη : 0 < η) (h : Valid η l C) (i : I) : 3*η ≤ E η l C i := by
  unfold E
  linarith [mul_le_mul_of_nonneg_left h.le hη.le,h.score i]

theorem active (hη : 0 < η) (h : Valid η l C) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ c) (ha : D η l C v c < 1) : Active η l C c := by
  have h₁ := mul_le_mul_of_nonneg_right (A_one I hη) hc
  rw [add_mul,one_mul,one_div,inv_mul_eq_div] at h₁
  have h₂ := div_nonneg (sq_nn C) (sq_nonneg η)
  have h₃ := mul_nonneg (β_nonneg I η) (zero_le_one.trans (slack_one hv))
  have h₄ := div_nonneg hc hη.le
  unfold D at ha
  refine ⟨h.nn,by linarith,fun i => ?_,?_⟩
  · have hs : C i ^ 2 ≤ Moment.sq C :=
      single_le_sum (fun j _ => sq_nonneg (C j)) (mem_univ i)
    have hl : Moment.sq C < η^2 := (div_lt_one (sq_pos_of_pos hη)).mp (by linarith [h.nn])
    nlinarith
  · exact (div_lt_one hη).mp (by linarith [h.nn])

omit [Fintype I] in
theorem Active.gap (hη : 0 < η) (h : Active η l C c) {g : ℝ} (hg : 0 ≤ g) (hgc : g ≤ c) :
    Valid η (l+g/η) C :=
  ⟨add_nonneg h.nn (div_nonneg hg hη.le),
    by linarith [h.le,(div_lt_one hη).mpr (hgc.trans_lt h.budget)],
    fun i => by linarith [h.score i]⟩

omit [Fintype I] in
theorem Active.advance (hη : η ∈ Ioc (0:ℝ) 1) (h : Active η l C c)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) {Z : I → ℝ} (hZ : ∀ i, Z i ≤ η) :
    Valid η (l+η^2*p) (C+Z) := by
  have h₁ := mul_le_of_le_one_right (sq_nonneg η) hp.2
  have h₂ := pow_le_one₀ hη.1.le hη.2 (n := 2)
  exact ⟨add_nonneg h.nn (mul_nonneg (sq_nonneg _) hp.1),by linarith [h.le],
    fun i => add_le_add (h.score i) (hZ i) |>.trans_eq (two_mul _).symm⟩

theorem gap_honest (_hη : 0 < η) {z : I → ℝ}
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) (hz : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (C : I → ℝ) (l c : ℝ) :
    D η (l+dist v z/η) C z c + dist v z ≤ D η l C v (dist v z + c) := by
  have h := mul_le_mul_of_nonneg_left (sq_change hv hz) (β_nonneg I η)
  unfold D slack A
  rw [div_eq_inv_mul (dist v z),one_div]
  linarith

theorem call_honest (hη : 0 < η) {z : I → ℝ} {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hs : p*slack z + (1-p) ≤ slack v) (C : I → ℝ) (c : ℝ) (hl : 0 ≤ l) :
    p*D η (l+η^2*(1-p)) C z c ≤ D η l C v (p*c) := by
  have h := mul_le_mul_of_nonneg_left hs (β_nonneg I η)
  have h₀ := mul_le_of_le_one_left hl hp.2
  have h₁ := mul_le_of_le_one_left (div_nonneg (sq_nn C) (sq_nonneg η)) hp.2
  have h₂ := mul_le_of_le_one_left (mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hp.2)) hp.2
  have h₃ : η^2*(1-p) ≤ β I η*(1-p) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sub_nonneg.mpr hp.2)
  unfold D
  linarith

theorem root (hη : η ∈ Ioc (0:ℝ) 1) (hc : c ≤ η^2) (v : I → ℝ) :
    D η 0 0 v c ≤ (4 + (Fintype.card I+1)*(3*Fintype.card I+1):ℝ)*η := by
  let n : ℝ := Fintype.card I
  have hp := hη.1
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hb := β_nonneg I η
  have hA := zero_le_one.trans ((le_add_of_nonneg_right (div_nonneg one_pos.le hp.le)).trans
    (A_one I hp))
  have hβ : β I η ≤ (n+1)*η := by
    have he : β I η = η^2 + n*η^4 := by
      unfold β n
      field_simp
      ring
    rw [he]
    linarith [pow_le_of_le_one hp.le hη.2 (show 2 ≠ 0 by decide),
      mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.le hη.2 (show 4 ≠ 0 by decide)) hn]
  have ha : A I η * η^2 = η^2 + η + 2*n*β I η*η^2 := by
    unfold A n
    field_simp
    ring
  have h₁ : 2*n*β I η*η^2 ≤ 2*n*((n+1)*η) := by
    apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hη.2)).trans
    exact mul_le_mul_of_nonneg_left hβ (by positivity)
  have h₂ : β I η * slack v ≤ (n+1)*η*(n+1) := by
    apply (mul_le_mul_of_nonneg_left (show slack v ≤ n+1 from sub_le_self _ (sq_nn _)) hb).trans
    exact mul_le_mul_of_nonneg_right hβ (by positivity)
  have hzero : Moment.sq (0 : I → ℝ) = 0 := by simp [Moment.sq]
  unfold D
  rw [hzero,zero_div]
  change _ ≤ (4 + (n+1)*(3*n+1))*η
  linarith [mul_le_mul_of_nonneg_left hc hA,pow_le_of_le_one hp.le hη.2 (show 2 ≠ 0 by decide)]

end SG.Account
