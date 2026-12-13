import GameTheory.Occupation.Restart

/-! Continuity and an explicit error bound on the stationarity equation. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Law
variable {S Z : Type} [Fintype S] {B : Set S} {p q e : Law S} {P : S → Law S}
  {l ε : ℝ}

def occupation (P : S → Law S) (B : Set S) (e : Law S) (l : ℝ) :=
  if h : l ∈ Ioc (0:ℝ) 1 then (renew_exists P B e (Ioc_subset_Icc_self h)).choose else e

theorem occupation_fixed (P : S → Law S) (B : Set S) (e : Law S) (hl : l ∈ Ioc (0:ℝ) 1) :
    renew P B e l (Ioc_subset_Icc_self hl) (occupation P B e l) = occupation P B e l := by
  rw [occupation,dif_pos hl]
  exact (renew_exists P B e (Ioc_subset_Icc_self hl)).choose_spec

theorem occupation_restarts (P : S → Law S) (B : Set S) (e : Law S) (hl : l ∈ Ioc (0:ℝ) 1) :
    (occupation P B e l).Restarts P B e l := renew_restarts (occupation_fixed P B e hl)

theorem occupation_limit {L : Filter Z} {v : Z → S → Law S} (B : Set S) (e : Law S)
    (hl : l ∈ Ioc (0:ℝ) 1) (hv : ∀ s, Tendsto (fun k => v k s) L (𝓝 (P s))) :
    Tendsto (fun k => occupation (v k) B e l) L (𝓝 (occupation P B e l)) := by
  apply tendsto_def.mpr
  intro U hU
  have he : ∀ᶠ k in L, ∀ q : Law S, renew (v k) B e l (Ioc_subset_Icc_self hl) q = q → q ∈ U := by
    apply eventually_compact
    intro q
    by_cases hq : renew P B e l (Ioc_subset_Icc_self hl) q = q
    · have eq := (renew_restarts hq).unique (occupation_restarts P B e hl) hl
      subst q
      filter_upwards [tendsto_snd.eventually hU] with y hy
      exact fun _ => hy
    have hs : Tendsto Prod.snd (L ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
    have hh := renew_limit (v:=fun y : Z × Law S => v y.1) (Ioc_subset_Icc_self hl)
      B e hs (fun s => (hv s).comp tendsto_fst)
    exact (eventually_distinct hh hs hq).mono fun _ hn he => (hn he).elim
  exact he.mono fun _ hh => hh _ (occupation_fixed _ _ _ hl)

theorem bounded_gap (p q : Law S) {f : S → ℝ} (hf : ∀ s, |f s| ≤ ε) :
    |p.avg f - q.avg f| ≤ 2*ε := by
  have h : |p.avg f| ≤ ε := p.abs_le (fun s _ => hf s)
  have h' : |q.avg f| ≤ ε := q.abs_le (fun s _ => hf s)
  exact (abs_sub _ _).trans ((add_le_add h h').trans_eq (two_mul ε).symm)

theorem Restarts.drift (h : p.Restarts P B e l) (hl : 0 ≤ l)
    {f : S → ℝ} (hf : ∀ s, |f s| ≤ ε) :
    |(p.chain P).avg f - p.avg f| ≤ (l + (p.chain P).rate B) * (2*ε) := by
  let q := p.chain P
  let g (s) := (reset B e s).avg f
  have hb : |q.avg f - q.avg g| ≤ q.rate B * (2*ε) := by
    have hh (t) : |f t - g t| ≤ (if t ∉ B then 1 else 0) * (2*ε) := by
      by_cases ht : t ∈ B
      · simp [g,reset,ht]
      rw [if_pos ht,one_mul,← dirac_avg t f]
      exact bounded_gap _ _ hf
    rw [← Law.sub,rate,← Law.mul_right,_root_.abs_le]
    constructor
    · rw [← neg_one_mul,← q.mul (-1)]
      apply q.mono
      intro t
      rw [neg_one_mul]
      exact (_root_.abs_le.mp (hh t)).1
    exact q.mono fun t => (_root_.abs_le.mp (hh t)).2
  have ha : |q.avg g - e.avg f| ≤ 2*ε := by
    rw [show q.avg g = (q.chain (reset B e)).avg f from (chain_avg _ _ _).symm]
    exact bounded_gap _ _ hf
  have he : q.avg f - p.avg f = l*(q.avg g - e.avg f) + (q.avg f - q.avg g) := by
    rw [h f]
    unfold g q
    ring
  rw [he,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hl]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hl) hb

end SG.Law
