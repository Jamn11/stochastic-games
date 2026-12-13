import GameTheory.General.Common

/-! A deterministic score test. If a compliant player's action has a
centered score Z of magnitude at most M, update a public reserve r to
r + e - Z. As long as r is at least the threshold L, the new reserve
is positive and L/r is a supermartingale. At a crossing L/r ≥ 1.
This avoids any appeal to infinite-horizon probability spaces. -/
noncomputable section
open Function Finset Set
namespace SG.Reserve

def limit (M e : ℝ) : ℝ := M + 1 + M^2 / e
def weight (L r : ℝ) : ℝ := L/r

variable {M e r z : ℝ}

theorem positive (hM : 0 ≤ M) (he : 0 < e) : 0 < limit M e := by
  unfold limit
  positivity

theorem next_pos (he : 0 < e) (hr : limit M e ≤ r) (hz : |z| ≤ M) : 0 < r + e - z := by
  unfold limit at hr
  linarith [(abs_le.mp hz).2,div_nonneg (sq_nonneg M) he.le]

theorem linear (hM : 0 ≤ M) (he : 0 < e) (hr : limit M e ≤ r) (hz : |z| ≤ M) :
    weight (limit M e) (r+e-z) ≤ weight (limit M e) r + (limit M e / r^2) * z := by
  have hl := positive hM he
  have hr0 := hl.trans_le hr
  have hn := next_pos he hr hz
  have hz2 : z^2 ≤ M^2 := by
    nlinarith [sq_abs z, abs_nonneg z]
  have he' : M^2 ≤ (r+z)*e := by
    apply (div_le_iff₀ he).mp
    unfold limit at hr
    linarith [(abs_le.mp hz).1]
  have h : r^2 ≤ (r+z)*(r+e-z) := by nlinarith
  unfold weight
  rw [show limit M e / r + limit M e / r^2 * z = limit M e * (r+z)/r^2 by
    field_simp; ring]
  rw [div_le_div_iff₀ hn (sq_pos_of_pos hr0),mul_assoc]
  exact mul_le_mul_of_nonneg_left h hl.le

theorem super {B : Type} [Fintype B] (p : Law B) (Z : B → ℝ)
    (hM : 0 ≤ M) (he : 0 < e) (hr : limit M e ≤ r)
    (hz : ∀ b, 0 < p.val b → |Z b| ≤ M) (hc : p.avg Z = 0) :
    p.avg (fun b => weight (limit M e) (r + e - Z b)) ≤ weight (limit M e) r := by
  refine (p.mono_pos (g := fun b => weight (limit M e) r + (limit M e / r^2) * Z b)
    (fun b hb => linear hM he hr (hz b hb))).trans ?_
  rw [Law.add,Law.const,Law.mul,hc,mul_zero,add_zero]

variable {I : Type} [Fintype I] (J : Finset I)
def cost (L : ℝ) (r : I → ℝ) : ℝ := ∑ i ∈ J, weight L (r i)

omit [Fintype I] in
theorem nonneg {L : ℝ} (hl : 0 ≤ L) {r : I → ℝ} (hr : ∀ i, 0 < r i) :
    0 ≤ cost J L r := sum_nonneg (fun i _ => div_nonneg hl (hr i).le)

omit [Fintype I] in
theorem crossing {L : ℝ} (hl : 0 < L) {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {i : I} (hi : i ∈ J) (h : r i < L) : 1 ≤ cost J L r := by
  apply le_trans (b := L / r i)
  · exact (one_le_div (hr i)).mpr h.le
  · exact single_le_sum (fun j _ => div_nonneg hl.le (hr j).le) hi

theorem start_large {L : ℝ} (hl : 0 < L) (he : 0 < e) :
    ∃ R : ℝ, L ≤ R ∧ ∀ J : Finset I, cost J L (fun _ => R) ≤ e := by
  let R := L + Fintype.card I * L / e
  have hR : L ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨R,hR,fun J => ?_⟩
  unfold cost weight
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ J)
    (fun _ _ _ => div_nonneg hl.le (hl.le.trans hR)))
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc]
  rw [div_le_iff₀ (hl.trans_le hR),mul_comm e]
  exact (div_le_iff₀ he).mp (le_add_of_nonneg_left hl.le)

end SG.Reserve
