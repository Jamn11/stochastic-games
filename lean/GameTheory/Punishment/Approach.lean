import GameTheory.Punishment.Dyadic
import GameTheory.Punishment.Ray

/-! A single power curve controls finitely many ratios simultaneously.
The base point can be taken arbitrarily late in a given sequence. The
distinguished parameter tends to zero and has exponent at least two. -/
noncomputable section
open Finset Set Filter Topology
open scoped Classical
namespace SG.Dyadic
variable {J B : Type} [Fintype J] [Fintype B]

theorem negligible (P : Bundle J) (w : ℕ → J → ℝ) (d : ℕ → J → ℕ)
    (hw : ∀ n j, 0 ≤ w n j) (hd : ∀ n j, w n j ≤ half ^ d n j)
    (hl : ∀ n j, 0 < w n j → half ^ (d n j + 1) ≤ w n j)
    (a b : P.T)
    (h : ∀ n, 0 < n → n + order (d n) (P.powers b) ≤ order (d n) (P.powers a))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 0 < P.term (w n) b → P.term (w n) a ≤ δ * P.term (w n) b := by
  have hbc := P.nn b
  rcases hbc.eq_or_lt with hz|hb
  · exact Eventually.of_forall fun n h => (h.ne' (by rw [Bundle.term,← hz,zero_mul])).elim
  have small : Tendsto (fun n : ℕ => P.coeff a * half^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le h1).const_mul (P.coeff a)
  have hp' := mul_pos (mul_pos hδ hb) (pow_pos hp (∑ j, P.powers b j))
  filter_upwards [small.eventually (gt_mem_nhds hp'),eventually_gt_atTop 0] with n hn hn' hpos
  have hb' : 0 < monomial (w n) (P.powers b) := pos_of_mul_pos_right hpos hb.le
  have ha := upper (hw n) (hd n) (P.powers a)
  have h₁ := ha.trans (pow_le_pow_of_le_one hp.le h1.le (h n hn'))
  have h₂ := lower (hw n) (hl n) (P.powers b) hb'
  unfold Bundle.term
  apply (mul_le_mul_of_nonneg_left h₁ (P.nn a)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hb.le) hδ.le)
  rw [pow_add]
  change P.coeff a * half ^ n < _ at hn
  linarith [mul_le_mul_of_nonneg_right hn.le (pow_nonneg hp.le (order (d n) (P.powers b)))]

omit [Fintype J] in
theorem scales (w : ℕ → J → ℝ) (hw : ∀ n j, w n j ∈ Icc (0:ℝ) 1) (j₀ : J)
    (h₀ : Tendsto (fun n => w n j₀) atTop (𝓝 0)) (hp₀ : ∀ n, 0 < w n j₀) :
    ∃ d : ℕ → J → ℕ, (∀ n j, w n j ≤ half ^ d n j) ∧
      (∀ n j, 0 < w n j → half ^ (d n j + 1) ≤ w n j) ∧
      Tendsto (fun n => d n j₀) atTop atTop := by
  choose d h₁ h₂ using fun n j => dyadic_exists (hw n j)
  refine ⟨d,h₁,h₂,tendsto_atTop.mpr fun N => ?_⟩
  filter_upwards [h₀.eventually (gt_mem_nhds (pow_pos hp N))] with n hn
  apply le_of_not_gt
  intro h
  exact hn.not_le ((pow_le_pow_of_le_one hp.le h1.le
    (show d n j₀ + 1 ≤ N from h)).trans (h₂ n j₀ (hp₀ n)))

theorem approach (P : B → Bundle J) (w : ℕ → J → ℝ)
    (hw : ∀ n j, w n j ∈ Icc (0:ℝ) 1) (j₀ : J)
    (h₀ : Tendsto (fun n => w n j₀) atTop (𝓝 0)) (hp₀ : ∀ n, 0 < w n j₀)
    (hm : ∀ n b, 0 < (P b).mass (w n)) {e : ℝ} (he : 0 < e) (N : ℕ) :
    ∃ (n : ℕ) (k : J → ℕ), N ≤ n ∧ 2 ≤ k j₀ ∧
      ∀ b, ∀ t ∈ Ioc (0:ℝ) 1,
        |(P b).ratio (w n) - (P b).ratio (ray (w n) k t)| ≤ e := by
  obtain ⟨d,hd,hl,ht⟩ := scales w hw j₀ h₀ hp₀
  let T := (b : B) × (P b).T
  let A : T → J → ℕ := fun t => (P t.1).powers t.2
  obtain ⟨φ,k,hφ,hk,h⟩ := direction d A j₀ ht
  have hall : ∀ᶠ n in atTop, ∀ b, (P b).Light (w (φ n)) k
      (e/(Fintype.card (P b).T + 1)) := by
    apply eventually_all.mpr
    intro b
    unfold Bundle.Light
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro c
    by_cases hc : order k ((P b).powers c) < order k ((P b).powers a)
    · have hh := negligible (P b) (w ∘ φ) (d ∘ φ) (fun n j => (hw (φ n) j).1)
        (fun n => hd (φ n)) (fun n => hl (φ n)) a c (h ⟨b,a⟩ ⟨b,c⟩ hc)
        (show 0 < e/(Fintype.card (P b).T+1) by positivity)
      exact hh.mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ h' => (hc h').elim
  obtain ⟨n,hn,hn'⟩ := (hall.and (hφ.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
  exact ⟨φ n,k,hn',hk,fun b _ ht =>
    (P b).ray_close _ _ (fun j => (hw _ j).1) (hm _ _) he (hn b) ht⟩

end SG.Dyadic
