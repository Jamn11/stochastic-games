import GameTheory.Occupation.Drift

/-! The discount chosen at a class depends continuously on the
candidate's live reward under its restart law. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {l m r : ℝ}

def adjustRate (l m r : ℝ) :=
  l^2 + (l-l^2)*min 1 (max 0 ((m-r)/Real.sqrt l))

theorem adjust_range (hl : l ∈ Ioc (0:ℝ) 1) (m r : ℝ) :
    adjustRate l m r ∈ Ioc (0:ℝ) l := by
  have he : 0 ≤ l - l^2 := by nlinarith [hl.1,hl.2]
  exact ⟨add_pos_of_pos_of_nonneg (pow_pos hl.1 _) (mul_nonneg he
    (le_min zero_le_one (le_max_left _ _))),
    (add_le_add le_rfl (mul_le_of_le_one_right he (min_le_left 1 _))).trans_eq
      (add_sub_cancel _ _)⟩

theorem adjust_surplus (hl : l ∈ Ioc (0:ℝ) 1) (hm : 0 ≤ m) (hr : r ≤ 1) :
    adjustRate l m r * (r-m) ≤ l^2 := by
  by_cases hh : m ≤ r
  · rw [adjustRate,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh)
      (Real.sqrt_nonneg l)),min_eq_right zero_le_one,mul_zero,add_zero]
    exact mul_le_of_le_one_right (sq_nonneg l) (by linarith)
  exact (mul_nonpos_of_nonneg_of_nonpos (adjust_range hl _ _).1.le
    (sub_nonpos.mpr (not_le.mp hh).le)).trans (sq_nonneg _)

theorem adjust_short (hl : 0 < l) (hh : r ≤ m - Real.sqrt l) :
    adjustRate l m r = l := by
  have hu : 1 ≤ (m-r) / Real.sqrt l := (le_div_iff₀ (Real.sqrt_pos.mpr hl)).mpr (by linarith)
  rw [adjustRate,min_eq_left (hu.trans (le_max_right _ _)),mul_one]
  ring

namespace Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] (G : Game S A) {D B T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x : S → Profile A} {η w t : ℝ} {C : Smoothing I η} {p : Law S}

def matrix (x : S → Profile A) (s : S) := G.trans s (x s)

def outflow (B : Set S) (x : S → Profile A) (p : Law S) := (p.chain (G.matrix x)).rate B

def occupation (B : Set S) (h : B.Nonempty) (l : ℝ) (x : S → Profile A) :=
  Law.occupation (G.matrix x) B (Law.uniformOn B h) l

theorem outflow_avg (B : Set S) (x : S → Profile A) (p : Law S) :
    G.outflow B x p = p.avg (fun s => G.leave B s (x s)) :=
  Law.chain_avg _ _ _

theorem outflow_unit (B : Set S) (x : S → Profile A) (p : Law S) :
    G.outflow B x p ∈ Icc (0:ℝ) 1 := Law.rate_unit _ _

theorem occupation_on (B : Set S) (h : B.Nonempty) (hl : l ∈ Ioc (0:ℝ) 1) (x : S → Profile A) :
    (G.occupation B h l x).On B :=
  (Law.occupation_restarts _ _ _ hl).on (Law.uniform_on _ _)

theorem occupation_continuous (B : Set S) (h : B.Nonempty) (hl : l ∈ Ioc (0:ℝ) 1) :
    Continuous (G.occupation B h l) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact Law.occupation_limit B (Law.uniformOn _ h) hl
    (fun s => G.trans_limit s (continuous_apply s).continuousAt.tendsto)

def adaptive (T : Set S) (t : ℝ) (x : S → Profile A) (s : S) (i : I) :=
  if h : s ∉ T then
    let p := G.occupation (G.cluster T s) (G.cluster_class h).nonempty (G.schedule t) x
    adjustRate (G.schedule t) (G.level s i) (G.income x p i)
  else G.schedule t

theorem adaptive_eq (h : B.Nonempty) (hs : s ∉ T) (hc : G.cluster T s = B)
    (t : ℝ) (x : S → Profile A) (i : I) :
    G.adaptive T t x s i = adjustRate (G.schedule t) (G.level s i)
      (G.income x (G.occupation B h (G.schedule t) x) i) := by
  subst B
  simp only [adaptive,dif_pos hs]

variable {G}
theorem adaptive_range (ht : G.Tuning t l) (he : l = G.schedule t)
    (T : Set S) (x : S → Profile A) (s : S) (i : I) :
    G.adaptive T t x s i ∈ Ioc (0:ℝ) l := by
  subst l
  unfold adaptive
  split
  · exact adjust_range ht.unit _ _
  exact ⟨ht.unit.1,le_rfl⟩

variable [∀ i, Nonempty (A i)]

theorem adaptive_coupled (hb : G.Normal) (T : Set S) : G.Coupled (G.adaptive T) := by
  filter_upwards [scheduled hb] with t ht
  refine ⟨?_,fun x s => ⟨_,ht,adaptive_range ht rfl T x s⟩⟩
  intro s i
  by_cases hs : s ∉ T
  · let p := G.occupation (G.cluster T s) (G.cluster_class hs).nonempty (G.schedule t)
    have hc : Continuous (fun x => G.income x (p x) i) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact tendsto_pi_nhds.mp (G.income_limit tendsto_id
        (G.occupation_continuous _ _ ht.unit).continuousAt.tendsto) i
    simp only [adaptive,dif_pos hs,adjustRate]
    exact continuous_const.add (continuous_const.mul (continuous_const.min
      (continuous_const.max ((continuous_const.sub hc).div_const _))))
  simp only [adaptive,dif_neg hs]; exact continuous_const

def Global (G : Game S A) (T : Set S) (C : Smoothing I η) (v : I → ℝ)
    (x : S → Profile A) (u : ℝ → S → Profile A) :=
  ∀ s ∉ T, G.Candidate T C Tᶜ s v (G.constant T v) vanish id
    (fun t => G.adaptive T t (u t) s) (fun t => u t s) (x s)

theorem Bottom.global (h : G.Bottom T C v w) (H : G.Obstruction T η) :
    ∃ x u, G.Global T C v x u := h.choose H (adaptive_coupled H.bounded.normal T)

end Game
end SG
