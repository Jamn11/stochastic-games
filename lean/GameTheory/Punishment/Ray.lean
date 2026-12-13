import GameTheory.Punishment.Polynomial

/-! For a fixed power curve, cancel the smallest power of t occurring
with positive coefficient. The normalized average is Lipschitz up to
zero and stays close to the original ratio if the higher order terms
had small weight. -/
noncomputable section
open Finset Set
open scoped Classical
namespace SG.Bundle

theorem pow_diff {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |t^n-u^n| ≤ n*|t-u| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ,show t^n*t-u^n*u =
      t^n*(t-u)+(t^n-u^n)*u by ring,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ht.1 _),abs_of_nonneg hu.1]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ ht.1 ht.2)) ((mul_le_of_le_one_right (abs_nonneg _) hu.2).trans ih)

variable {J : Type} [Fintype J] (P : Bundle J) (w : J → ℝ) (k : J → ℕ)

def Lead (b : P.T) : Prop := 0 < P.term w b ∧
  ∀ a, 0 < P.term w a → order k (P.powers b) ≤ order k (P.powers a)

def Light (e : ℝ) : Prop :=
  ∀ a b, order k (P.powers b) < order k (P.powers a) → 0 < P.term w b →
    P.term w a ≤ e * P.term w b

theorem lead (hm : 0 < P.mass w) : ∃ b, P.Lead w k b := by
  have hn : (univ.filter fun a => 0 < P.term w a).Nonempty := by
    by_contra hn
    have hh (a) : P.term w a ≤ 0 :=
      le_of_not_gt (fun h => hn ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    exact hm.not_le (sum_nonpos (fun a _ => hh a))
  obtain ⟨b,hb,h⟩ := Finset.exists_min_image _ (fun a => order k (P.powers a)) hn
  exact ⟨b,(mem_filter.mp hb).2,fun a ha => h a (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩

def degree (b a : P.T) := order k (P.powers a) - order k (P.powers b)

def scaled (b : P.T) (t : ℝ) (a : P.T) := P.term w a * t^(P.degree k b a)

theorem scaled_nn (hw : ∀ j, 0 ≤ w j) (b : P.T) {t : ℝ} (ht : 0 ≤ t) (a : P.T) :
    0 ≤ P.scaled w k b t a :=
  mul_nonneg (P.term_nn w hw a) (pow_nonneg ht _)

theorem scaled_mass (hw : ∀ j, 0 ≤ w j) (b : P.T) {t : ℝ} (ht : 0 ≤ t) :
    P.term w b ≤ ∑ a, P.scaled w k b t a := by
  have eq : P.scaled w k b t b = P.term w b := by simp [scaled,degree]
  exact eq.symm.trans_le (single_le_sum (fun a _ => P.scaled_nn w k hw b ht a) (mem_univ b))

theorem term_scaled (hw : ∀ j, 0 ≤ w j) {b : P.T} (h : P.Lead w k b) (t : ℝ) (a : P.T) :
    P.term (ray w k t) a = t ^ (order k (P.powers b)) * P.scaled w k b t a := by
  have h₁ : P.term (ray w k t) a = P.term w a * t ^ order k (P.powers a) := by
    rw [term,monomial_ray,← mul_assoc]; rfl
  rw [h₁,scaled,degree]
  rcases (P.term_nn w hw a).eq_or_lt with ha|ha
  · rw [← ha,zero_mul,zero_mul,mul_zero]
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (h.2 a ha)]

theorem ray_mass (hw : ∀ j, 0 ≤ w j) {b : P.T} (h : P.Lead w k b)
    {t : ℝ} (ht : 0 < t) : 0 < P.mass (ray w k t) := by
  unfold mass
  simp only [P.term_scaled w k hw h,← mul_sum]
  exact mul_pos (pow_pos ht _) (h.1.trans_le (P.scaled_mass w k hw b ht.le))

theorem ray_unit (hw : ∀ j, 0 ≤ w j) {b : P.T} (h : P.Lead w k b)
    {t : ℝ} (ht : 0 < t) : P.ratio (ray w k t) ∈ Icc (0:ℝ) 1 :=
  P.ratio_unit _ (fun j => mul_nonneg (hw j) (pow_nonneg ht.le _))
    (P.ray_mass w k hw h ht)

theorem scaled_identity (hw : ∀ j, 0 ≤ w j) {b : P.T} (h : P.Lead w k b)
    {t : ℝ} (ht : 0 < t) :
    (∑ a, P.scaled w k b t a) * P.ratio (ray w k t) =
      ∑ a, P.scaled w k b t a * P.reward a := by
  apply mul_left_cancel₀ (pow_pos ht (order k (P.powers b))).ne'
  rw [← mul_assoc, mul_sum,mul_sum]
  simp only [← mul_assoc,← P.term_scaled w k hw h]
  exact mul_div_cancel₀ _ (P.ray_mass w k hw h ht).ne'

theorem scaled_diff (hw : ∀ j, 0 ≤ w j) {b : P.T} (h : P.Lead w k b)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (∑ a, P.scaled w k b t a) * |P.ratio (ray w k t) - P.ratio (ray w k u)| ≤
      ∑ a, |P.scaled w k b t a - P.scaled w k b u a| := by
  let X := P.scaled w k b t
  let Y := P.scaled w k b u
  let r := P.ratio (ray w k t)
  let s := P.ratio (ray w k u)
  have h₁ : (∑ a, X a) * r = ∑ a, X a * P.reward a := P.scaled_identity w k hw h ht
  have h₂ : (∑ a, Y a) * s = ∑ a, Y a * P.reward a := P.scaled_identity w k hw h hu
  have heq : (∑ a, X a) * (r-s) = ∑ a, (X a - Y a) * (P.reward a - s) := by
    simp only [mul_sub,sub_mul,sum_sub_distrib,← sum_mul]
    linarith
  have hn : 0 ≤ ∑ a, X a := sum_nonneg fun a _ => P.scaled_nn w k hw b ht.le a
  change (∑ a, X a) * |r-s| ≤ ∑ a, |X a - Y a|
  rw [← abs_of_nonneg hn,← abs_mul,heq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  obtain ⟨hl₁,hu₁⟩ := P.unit a
  have hs : s ∈ Icc (0:ℝ) 1 := P.ray_unit w k hw h hu
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hs.2],by linarith [hs.1]⟩)

theorem ray_lipschitz (hw : ∀ j, 0 ≤ w j) (hm : 0 < P.mass w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ u ∈ Ioc (0:ℝ) 1,
      |P.ratio (ray w k t) - P.ratio (ray w k u)| ≤ D*|t-u| := by
  obtain ⟨b,hb⟩ := P.lead w k hm
  let K := ∑ a, P.term w a * (P.degree k b a:ℝ)
  have hK : 0 ≤ K := sum_nonneg fun a _ => mul_nonneg (P.term_nn w hw a) (Nat.cast_nonneg _)
  refine ⟨K/P.term w b,div_nonneg hK hb.1.le,fun t ht u hu => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hb.1,mul_comm _ (P.term w b)]
  apply le_trans (mul_le_mul_of_nonneg_right (P.scaled_mass w k hw b ht.1.le) (abs_nonneg _))
  apply (P.scaled_diff w k hw hb ht.1 hu.1).trans
  unfold K
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  rw [scaled,scaled,← mul_sub,abs_mul,abs_of_nonneg (P.term_nn w hw a),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_diff (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hu) _) (P.term_nn w hw a)

theorem ray_close (hw : ∀ j, 0 ≤ w j) (hm : 0 < P.mass w) {e : ℝ} (he : 0 < e)
    (h : P.Light w k (e/(Fintype.card P.T+1))) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    |P.ratio w - P.ratio (ray w k t)| ≤ e := by
  obtain ⟨b,hb⟩ := P.lead w k hm
  have hr := P.scaled_diff w k hw hb one_pos ht.1
  have heq : ray w k 1 = w := by ext j; simp [ray]
  have heq' (a) : P.scaled w k b 1 a = P.term w a := by simp [scaled]
  simp only [heq,heq'] at hr
  let n := (Fintype.card P.T:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hsmall : 0 < e/(n+1) := div_pos he (by linarith)
  have hl (a) : |P.term w a - P.scaled w k b t a| ≤ e/(n+1)*P.term w b := by
    have hnn := P.term_nn w hw a
    have hle : P.scaled w k b t a ≤ P.term w a :=
      mul_le_of_le_one_right hnn (pow_le_one₀ ht.1.le ht.2)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    by_cases hlt : order k (P.powers b) < order k (P.powers a)
    · exact (sub_le_self _ (P.scaled_nn w k hw b ht.1.le a)).trans (h _ _ hlt hb.1)
    · simp only [scaled,degree,Nat.sub_eq_zero_of_le (le_of_not_gt hlt),pow_zero,mul_one,sub_self]
      exact mul_nonneg hsmall.le hb.1.le
  apply le_of_mul_le_mul_left _ hm
  apply hr.trans
  apply (sum_le_sum (s := univ) (fun a _ => hl a)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  have hle : n * (e/(n+1)) ≤ e := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < n+1)]
    linarith
  rw [mul_comm (P.mass w)]
  exact mul_le_mul hle (single_le_sum (fun a _ => P.term_nn w hw a) (mem_univ b)) hb.1.le he.le

end SG.Bundle
