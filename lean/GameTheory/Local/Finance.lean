import GameTheory.Local.Score

/-! Funding the score test at a minimal exit. The conditional law
of the exit is fixed as its probability tends to zero. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
open Moment
variable {I S : Type} [Fintype S] [Fintype I] {p q : Law S} {D T : Set S} {h : ℝ}
    {z : S → I → ℝ} {v : I → ℝ}

theorem Law.Depart.variance (hp : p.Depart D h q) (hd : ∀ t ∈ D, z t = v) (u : I → ℝ) :
    h * Moment.variance q z u ≤ Moment.variance p z u := by
  unfold Moment.variance
  rw [hp.split _ (Moment.sq (v-u)) (by intro t ht; rw [hd t ht])]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hp.rate_eq ▸ (p.rate_unit D).2)) (sq_nn (v-u))]

theorem Law.Depart.term (hp : p.Depart D h q) (hd : D ⊆ Tᶜ) :
    prob p (fun t => t ∈ T) = h * prob q (fun t => t ∈ T) := by
  unfold prob
  rw [hp.split _ 0 (fun t ht => if_neg (hd ht)),zero_add,sub_zero]

theorem variance_zero (h : Moment.variance q z v = 0) (t : S) (ht : 0 < q.val t) :
    z t = v := by
  apply sq_zero
  by_contra! he
  exact h.not_gt (q.pos_term (f := fun u => Moment.sq (z u - v)) (fun _ => sq_nn _) ht he)

theorem continuous_variance (q : Law S) (z : S → I → ℝ) :
    Continuous (Moment.variance q z) := by
  unfold Moment.variance Law.avg Moment.sq
  fun_prop

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
  {G : Game S A} {s : S} {x : Profile A} {a : Joint A} {J : Finset I} {η : ℝ}

theorem Exit.energy (e : G.Exit D s x J a) (hp : (G.trans s (replaceAt x a J)).Depart D h q)
    (hD : D ⊆ Tᶜ) (hd : ∀ t ∈ D, z t = v) (hv : 0 < variance q z v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      G.leave D s (SG.pulse x a J r)*c ≤ G.energy T s (SG.pulse x a J r) z := by
  rcases (prob_unit q (fun t => t ∈ T)).1.eq_or_lt with he|he
  · refine ⟨_,half_pos hv,?_⟩
    have hl := G.earn_limit s (pulse_zero x a J) (tendsto_const_nhds (x := z))
    rw [e.stays.earn hd] at hl
    have hh := (continuous_variance q z).continuousAt.tendsto.comp hl
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hh.eventually (le_mem_nhds (half_lt_self hv))]
      with r hr hu
    have hm := e.pulse hp hr
    rw [leave,hm.rate_eq,Game.energy,hazard_state,hm.term hD,← he,mul_zero,if_pos rfl]
    exact (mul_le_mul_of_nonneg_left hu hm.pos.le).trans (hm.variance hd _)
  refine ⟨_,he,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have hm := e.pulse hp hr
  rw [leave,hm.rate_eq,Game.energy,hazard_state,hm.term hD,if_neg (mul_pos hm.pos he).ne']

theorem Exit.second (e : G.Exit D s x J a) (hp : (G.trans s (replaceAt x a J)).Depart D h q)
    (hD : D ⊆ Tᶜ) (hd : ∀ t ∈ D, z t = v) (hz : ∀ t i, z t i ∈ Icc (0:ℝ) 1)
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) (hm : G.Matches s x J a z v) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i,
      (SG.pulse x a J r i).avg (fun b => (G.scores s (SG.pulse x a J r) z i b)^2) ≤
        η^6 * G.energy T s (SG.pulse x a J r) z := by
  rcases (variance_nn q z v).eq_or_lt with hh|hh
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    have he (t) (ht : 0 < (G.trans s (SG.pulse x a J r)).val t) : z t = v := by
      by_cases hd' : t ∈ D
      · exact hd t hd'
      exact variance_zero hh.symm t ((e.pulse hp hr).pull hd' ht)
    intro i
    apply Law.upper_pos
    intro b hb
    rw [score_zero he i hb,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (energy_nn _ _ _ _ _)
  obtain ⟨c,hc,hl⟩ := e.energy hp hD hd hh
  filter_upwards [hl,e.small_scores hd hm (by positivity : 0 < η^6*c/2)] with r hr hs
  intro i
  apply (G.score_second s _ hd hz hv (by positivity) i (hs i)).trans
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ η^6)]

theorem Exit.funded (e : G.Exit D s x J a) (hη : 0 < η) (hD : D ⊆ Tᶜ)
    (hd : ∀ t ∈ D, z t = v) (hz : ∀ t i, z t i ∈ Icc (0:ℝ) 1)
    (hf : ∀ t ∈ T, z t = G.level t) (hc : ∀ t ∉ T, G.Room t η (z t))
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hu : ∀ᶠ u in 𝓝 v, G.Room s η u)
    (ht : G.Test G.level s x v (η/2)) (hm : G.Matches s x J a z v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), G.Funded T η s (SG.pulse x a J r) z := by
  have hl := G.earn_limit s (pulse_zero x a J) (tendsto_const_nhds (x := z))
  rw [e.stays.earn hd] at hl
  filter_upwards [hl.eventually hu,e.test_near hd ht hη,e.small_scores hd hm hη,
    e.second e.departs hD hd hz hv hm hη] with r hr h₁ h₂ h₃
  exact ⟨hf,fun t _ hn => hc t hn,hr,h₁,h₂,h₃⟩

end Game
end SG
