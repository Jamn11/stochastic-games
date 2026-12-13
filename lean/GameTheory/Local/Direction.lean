import GameTheory.Local.Finance

/-! The exit direction inequality and its specialization to transitions
of marked classes. A single inequality retains both the variation penalty
and the strict terminal deduction. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Game
open Moment
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {D T : Set S} {s : S} {x : Profile A} {a : Joint A}
  {J : Finset I} {η h : ℝ} {C : Smoothing I η} {p q : Law S} {v y : I → ℝ}
  {z : S → I → ℝ}

theorem Transfer.depart (ht : G.Transfer T C s y p id z) (hp : p.Depart D h q)
    (hD : D ⊆ Tᶜ) (hd : ∀ t ∈ D, z t = v) (hw : ∀ t ∈ D, G.W T C t v = G.W T C s v) :
    h⁻¹ * (G.W T C s y - G.W T C s v) ≤
      q.avg (fun t => G.charge T C t (z t) - C.β/2 * Moment.sq (z t - y)) - G.W T C s v := by
  let f := fun t => G.charge T C t (z t) - C.β/2 * Moment.sq (z t - y)
  have he (t) (ht : t ∈ D) : f t = G.W T C s v - C.β/2*Moment.sq (v-y) := by
    simp only [f,charge,if_neg (hD ht),hd t ht,hw t ht]
  have h₁ : h ≤ 1 := hp.rate_eq ▸ (p.rate_unit D).2
  change G.W T C s y ≤ p.avg f at ht
  rw [hp.split _ _ he] at ht
  change _ ≤ q.avg f - _
  rw [inv_mul_le_iff₀ hp.pos]
  linarith only [ht,mul_nonneg (sub_nonneg.mpr h₁)
    (mul_nonneg (half_pos C.pos).le (sq_nn (v-y)))]

def Direction (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (v : I → ℝ)
    (q : Law S) (z : S → I → ℝ) :=
  fderiv ℝ (G.W T C s) v (q.vector z - v) ≤
    q.avg (fun t => G.charge T C t (z t) - C.β/2 * Moment.sq (z t - v)) - G.W T C s v

theorem Direction.transfer (h : G.Direction T C s v q z) (he : q.vector z = v) :
    G.Transfer T C s v q id z := by
  unfold Direction at h
  rw [he,sub_self,map_zero,sub_nonneg] at h
  exact h

theorem Direction.strict (h : G.Direction T C s v q z) (hη : 0 < η)
    (hw : -(η^2/8) ≤ G.W T C s v)
    (hu : ∀ t, 0 < q.val t → t ∉ T → G.W T C t (z t) ≤ G.W T C s v)
    (hne : ¬ ∀ t, 0 < q.val t → t ∉ T ∧ z t = v ∧ G.W T C t (z t) = G.W T C s v) :
    fderiv ℝ (G.W T C s) v (q.vector z - v) < 0 := by
  by_contra! hn
  have he : G.Transfer T C s v q id z := sub_nonneg.mp (hn.trans h)
  exact hne fun t ht => he.rigid hη hw hu le_rfl ht

theorem Direction.terminal (h : G.Direction T C s v q z)
    (hq : ∀ t, 0 < q.val t → t ∈ T) :
    fderiv ℝ (G.W T C s) v (q.vector z - v) ≤ -(η^2/2) - G.W T C s v := by
  apply LE.le.trans h
  apply sub_le_sub _ le_rfl
  apply Law.upper_pos
  intro t ht
  rw [charge,if_pos (hq t ht)]
  exact sub_le_self _ (mul_nonneg (half_pos C.pos).le (sq_nn _))

variable [∀ i, Nonempty (A i)]

theorem Exit.direction (e : G.Exit D s x J a)
    (hp : (G.trans s (replaceAt x a J)).Depart D h q)
    (H : G.Obstruction T η) (C : Smoothing I η) (hD : D ⊆ Tᶜ) (hs : s ∈ D)
    (hd : ∀ t ∈ D, z t = v) (hz : ∀ t i, z t i ∈ Icc (0:ℝ) 1)
    (hf : ∀ t ∈ T, z t = G.level t) (hc : ∀ t ∉ T, G.Room t η (z t))
    (hv : ∀ᶠ u in 𝓝 v, G.Room s η u)
    (ht : G.Test G.level s x v (η/2)) (hm : G.Matches s x J a z v)
    (hw : ∀ t ∈ D, G.W T C t v = G.W T C s v) :
    G.Direction T C s v q z := by
  have hu : ∀ i, v i ∈ Icc (0:ℝ) 1 := hd s hs ▸ hz s
  have hn := e.funded H.pos hD hd hz hf hc hu hv ht hm
  have hl := e.tends hp.pos
  have h₁ := (slope_right v (q.vector z - v)
    ((H.regular C s).differentiable (by norm_num) v)).comp hl
  let Y := fun r : ℝ => v + (r^J.card*h) • (q.vector z - v)
  have hy : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 v) := (line_tendsto v (q.vector z - v)).comp hl
  let R := fun u => q.avg (fun t => G.charge T C t (z t) - C.β/2 * Moment.sq (z t - u))
  have hr : Continuous R := by
    unfold R Law.avg Moment.sq
    fun_prop
  have h₂ := (hr.continuousAt.tendsto.comp hy).sub_const (G.W T C s v)
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [hn,Ioc_mem_nhdsGT zero_lt_one] with r hfr hpr
  have hh := e.pulse hp hpr
  have he : G.earn s (SG.pulse x a J r) z = Y r := hh.mean hd
  have ha := (hfr.transfer H C (hD hs)).depart hh hD hd hw
  rw [he] at ha
  exact ha

theorem Exit.at_inner (e : G.Exit D s x J a)
    (hp : (G.trans s (replaceAt x a J)).Depart D h q)
    (H : G.Obstruction T η) (C : Smoothing I η) (hD : D ⊆ Tᶜ) (hs : s ∈ D)
    (hd : ∀ t ∈ D, z t = v) (hz : G.Prices T η z)
    (ht : G.Test G.level s x v (η/2)) (hm : G.Matches s x J a z v)
    (hw : ∀ t ∈ D, G.W T C t v = G.W T C s v) :
    G.Direction T C s v q z := by
  apply e.direction hp H C hD hs hd _ hz.final (fun t hn =>
    inner_room (hz.live t hn) H.pos.le) _ ht hm hw
  · intro t
    by_cases h : t ∈ T
    · rw [hz.final t h]; exact level_within H.bounded.normal _
    exact (H.core_inside (hz.live t h)).2
  have hy : v ∈ G.innerBox s η := hd s hs ▸ hz.live s (hD hs)
  filter_upwards [Metric.ball_mem_nhds v (by linarith [H.pos] : 0 < η/4)] with u hu
  exact ⟨v,hy,(Metric.mem_ball.mp hu).le⟩

end SG.Game
