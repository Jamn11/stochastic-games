import GameTheory.Finite

/-! A scalar, discrete version of the Mertens–Neyman account. At
parameter t the current discount odds are c t^K. Changes of parameter
are proportional to those odds. The two potentials are t/κ and
1/(κ c (K-1) t^(K-1)). The latter is controlled by Bernoulli's
inequality, so no differentiation or integration is required. -/
noncomputable section
open Set Function
namespace SG

structure Scale (c L e : ℝ) (K : ℕ) where
  pos : 0 < c
  degree : 2 ≤ K
  error : 0 < e
  lip : 0 ≤ L
  κ : ℝ
  kp : 0 < κ
  slow : 2*κ*L ≤ e
  small : 2*κ*c ≤ 1/2
  ratio : ∀ x : ℝ, |x-1| ≤ 2*κ*c → |1/x^K - 1| ≤ e/2
  T : ℝ
  tp : 0 < T
  unit : T ≤ 1
  init : T/κ ≤ e

namespace Scale
variable {c L e : ℝ} {K : ℕ}

theorem exists_scale (hc : 0 < c) (hk : 2 ≤ K) (he : 0 < e) (hl : 0 ≤ L) :
    Nonempty (Scale c L e K) := by
  have hcont : ContinuousAt (fun x : ℝ => 1 / x^K) 1 :=
    continuousAt_const.div (continuousAt_id.pow _) (by simp)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hcont (e/2) (by linarith)
  let κ := min (e/(2*(L+1))) (min (1/(4*c)) (δ/(4*c)))
  have hp : 0 < κ := by unfold κ; positivity
  have h₁ : κ * (2*(L+1)) ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h₂ : κ * (4*c) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : κ * (4*c) ≤ δ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨hc,hk,he,hl,κ,hp,by linarith,by linarith,?_,min 1 (e*κ),by positivity,
    min_le_left _ _,(div_le_iff₀ hp).mpr (min_le_right _ _)⟩⟩
  intro x hx
  specialize hd (x := x) (by rw [Real.dist_eq]; linarith)
  simpa only [Real.dist_eq,one_pow,div_one] using hd.le

variable (W : Scale c L e K)

def potential (t : ℝ) := 1/(W.κ*c*(K-1:ℕ)*t^(K-1))
def rate := c * (W.T/2)^K

def update (t d : ℝ) := min W.T (t + W.κ*(c*t^K)*d)
def gain (t d : ℝ) := (W.update t d - t)/(W.κ*(c*t^K))
def excess (t d : ℝ) := c*t^K * (d-W.gain t d)

theorem rate_pos : 0 < W.rate := mul_pos W.pos (pow_pos (half_pos W.tp) _)

theorem pot_nn {t : ℝ} (ht : 0 < t) : 0 ≤ W.potential t := by
  have := W.kp
  have := W.pos
  unfold potential
  positivity

theorem tangent {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (u-t)/(W.κ*(c*u^K)) ≤ W.potential t - W.potential u := by
  have hc := W.pos
  have hp := W.kp
  let n := K-1
  have hk : n+1 = K := by unfold n; have := W.degree; omega
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by unfold n; have := W.degree; omega)
  have h := one_add_mul_le_pow (show -2 ≤ u/t-1 by linarith [div_pos hu ht]) n
  rw [add_sub_cancel,div_pow] at h
  have h₁ := (le_div_iff₀ (pow_pos ht n)).mp h
  have heq : (1+(n:ℝ)*((u-t)/u)) * t^n ≤ u^n := by
    have hle : (u-t)/u ≤ u/t-1 := by
      rw [div_sub_one ht.ne',div_le_div_iff₀ hu ht]
      nlinarith [sq_nonneg (u-t)]
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hn.le))
      (pow_nonneg ht.le n)).trans h₁
  have hh : ((u-t)/(W.κ*(c*u^K))) * (W.κ*c*n*u^n) = (n:ℝ)*((u-t)/u) := by
    rw [show u^K = u^n*u by rw [← pow_succ,hk]]
    field_simp; ring
  apply le_of_mul_le_mul_right _ (show 0 < W.κ*c*n*u^n by positivity)
  rw [hh,sub_mul]
  change _ ≤ 1/(W.κ*c*n*t^n)*(W.κ*c*n*u^n) - 1/(W.κ*c*n*u^n)*(W.κ*c*n*u^n)
  rw [div_mul_cancel₀ _ (by positivity),le_sub_iff_add_le,add_comm]
  have h₃ := (le_div_iff₀ (pow_pos ht n)).mpr heq
  apply h₃.trans_eq
  field_simp
  ring

theorem update_step {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    |W.update t d - t| ≤ 2*W.κ*(c*t^K) := by
  have h := abs_min_sub_min_le_max W.T (t+W.κ*(c*t^K)*d) W.T t
  rw [min_eq_right ht.2,sub_self,abs_zero,add_sub_cancel_left,max_eq_right (abs_nonneg _),
    abs_mul,abs_of_pos (mul_pos W.kp (mul_pos W.pos (pow_pos ht.1 _)))] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hd
    (mul_pos W.kp (mul_pos W.pos (pow_pos ht.1 _))).le).trans_eq (by ring))

theorem relative {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    |W.update t d / t - 1| ≤ 2*W.κ*c := by
  rw [div_sub_one ht.1.ne',abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1]
  apply (W.update_step ht hd).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_of_le_one ht.1.le (ht.2.trans W.unit) (by have := W.degree; omega))
    (mul_nonneg (mul_nonneg (by norm_num) W.kp.le) W.pos.le)

theorem next_mem {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    W.update t d ∈ Ioc 0 W.T := by
  have h := (abs_le.mp ((W.relative ht hd).trans W.small)).1
  have hp : 0 < W.update t d / t := by linarith
  exact ⟨by simpa only [zero_mul] using (lt_div_iff₀ ht.1).mp hp,min_le_left _ _⟩

theorem gain_bound {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    |W.gain t d| ≤ 2 := by
  rw [gain,abs_div,abs_of_pos (mul_pos W.kp (mul_pos W.pos (pow_pos ht.1 _))),
    div_le_iff₀ (mul_pos W.kp (mul_pos W.pos (pow_pos ht.1 _))),← mul_assoc]
  exact W.update_step ht hd

theorem excess_nn {t : ℝ} (ht : 0 < t) (d : ℝ) : 0 ≤ W.excess t d := by
  apply mul_nonneg (mul_nonneg W.pos.le (pow_nonneg ht.le _))
  rw [sub_nonneg,gain,div_le_iff₀ (mul_pos W.kp (mul_pos W.pos (pow_pos ht _)))]
  linarith [show W.update t d ≤ t + W.κ*(c*t^K)*d from min_le_right _ _]

theorem excess_eq {t : ℝ} (ht : 0 < t) (d : ℝ) :
    (W.update t d - t)/W.κ = c*t^K*d - W.excess t d := by
  have := W.kp
  have := W.pos
  unfold excess gain
  field_simp
  ring

theorem excess_cost {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    d - W.gain t d ≤ W.excess t d / W.rate := by
  rw [le_div_iff₀ W.rate_pos]
  have hp := mul_pos W.kp (mul_pos W.pos (pow_pos ht.1 K))
  rcases le_total (t + W.κ*(c*t^K)*d) W.T with h|h
  · have heq : W.gain t d = d := by
      rw [gain,update,min_eq_right h,add_sub_cancel_left,mul_div_cancel_left₀ _ hp.ne']
    rw [heq,sub_self,zero_mul]
    exact W.excess_nn ht.1 _
  · have h₁ := (abs_le.mp ((W.relative ht hd).trans W.small)).2
    rw [update,min_eq_left h] at h₁
    have h₂ : W.T/2 ≤ t := by
      have h₃ := (div_le_iff₀ ht.1).mp (show W.T/t ≤ 2 by linarith)
      linarith
    have hle : W.rate ≤ c*t^K :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos W.tp).le h₂ _) W.pos.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hle (nonneg_of_mul_nonneg_right (W.excess_nn ht.1 d)
      (mul_pos W.pos (pow_pos ht.1 _)))

theorem charge {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    d ≤ e + W.potential t - W.potential (W.update t d) + W.excess t d/W.rate := by
  let u := W.update t d
  have hu : 0 < u := (W.next_mem ht hd).1
  have hh := W.ratio _ (W.relative ht hd)
  have hg := W.gain_bound ht hd
  have h := mul_le_mul hg hh (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at h
  have heq : W.gain t d * (1/(u/t)^K - 1) = (u-t)/(W.κ*(c*u^K)) - W.gain t d := by
    have h₀ := ht.1
    have hc := W.pos
    have hk := W.kp
    rw [mul_sub,mul_one,div_pow]
    change (u-t)/(W.κ*(c*t^K)) * _ - _ = _
    congr 1
    field_simp
    ring
  have hlow := h.1
  change -(2*(e/2)) ≤ W.gain t d * (1/(u/t)^K-1) at hlow
  rw [heq] at hlow
  change d ≤ e + W.potential t - W.potential u + _
  linarith [W.tangent ht.1 hu,W.excess_cost ht hd]

end Scale
end SG
