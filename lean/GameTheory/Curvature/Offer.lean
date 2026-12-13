import GameTheory.Curvature.Noise

/-! Perturbations of live credits that leave every supported action
indifferent. On all actually reached outcomes the smoothing shift is
shared, so zero scores suffice. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
open Moment
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {x : Profile A}
  {η : ℝ} {C : Smoothing I η} {v y : I → ℝ} {Z : Joint A × S → ℝ}
  {z : Joint A × S → I → ℝ}

def Neutral (G : Game S A) (s : S) (x : Profile A) (Z : Joint A × S → ℝ) (v : I → ℝ) :=
  ∀ i b, 0 < (x i).val b → (G.outcome s (force x i b)).avg Z * v i = 0

def grant (G : Game S A) (T : Set S) (z : Joint A × S → I → ℝ) (d : I → ℝ)
    (o : Joint A × S) := if ended T o then G.level o.2 else z o + d

theorem Stays.reached (h : G.Stays D s x) {o : Joint A × S}
    (ho : 0 < (G.outcome s x).val o) : o.2 ∈ D :=
  let hp := G.outcome_pos.mp ho
  h _ hp.1 _ hp.2

theorem Stays.grant (h : G.Stays D s x) (hd : D ⊆ Tᶜ) (z : Joint A × S → I → ℝ)
    (d : I → ℝ) (i : I) :
    (G.outcome s x).avg (fun o => G.grant T z d o i) =
    (G.outcome s x).avg (fun o => z o i) + d i := by
  rw [← (G.outcome s x).const (d i),← Law.add]
  exact Law.cong _ fun _ ho => congrFun (if_neg (show ¬ ended T _ from hd (h.reached ho))) _

theorem Legal.gives (h : G.Legal D G.level y (η/2) s x) (hd : D ⊆ Tᶜ)
    (hp : 0 < η) (hm : Mean (G.outcome s x) z y)
    (hb : ∀ i b, 0 < (x i).val b → (G.outcome s (force x i b)).avg (fun o => z o i) = y i)
    {d : I → ℝ} (hh : ‖d‖ ≤ C.φ.rOut) :
    G.Offer T η s x (fun o => G.grant T z d o) (y+d) (fun _ _ => 0) := by
  refine ⟨fun _ ho => if_pos ho,?_,?_,fun i => (x i).const 0,fun _ _ _ => by
    rw [abs_zero]; exact hp.le,?_,?_⟩
  · intro i
    rw [h.1.grant hd z d i,hm i]; rfl
  · intro i b _
    rw [G.outcome_avg,Pi.add_apply]
    exact (h.2 i b).trans (by linarith [C.room,(abs_le.mp ((coordinate_norm d i).trans hh)).1])
  · intro i
    simp only [Law.const,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) ((prob_unit _ _).1.trans (mass_ge _ _ _ _))
  intro i b hi
  change (G.outcome s (force x i b)).avg (fun o => G.grant T z d o i) ≤ _
  rw [(h.1.force hi).grant hd z d i,hb i b hi,Pi.add_apply,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (add_nonneg (G.hazard_unit _ _ _).1 (G.hazard_unit _ _ _).1))

variable [∀ i, Nonempty (A i)]

theorem Legal.transfer (h : G.Legal D G.level y (η/2) s x) (H : G.Obstruction T η)
    (C : Smoothing I η) (hd : D ⊆ Tᶜ) (hs : s ∈ D) (hy : G.InAll D η y)
    (hm : Mean (G.outcome s x) z y)
    (hb : ∀ i b, 0 < (x i).val b → (G.outcome s (force x i b)).avg (fun o => z o i) = y i)
    (hz : ∀ o, dist (z o) y ≤ η/4) :
    G.Transfer T C s y (G.outcome s x) Prod.snd z := by
  have he (o) (ho : 0 < (G.outcome s x).val o) : o.2 ∉ T := hd (h.1.reached ho)
  apply H.transfer C (hd hs) _ _ _ hm (fun _ ho ht => (he _ ho ht).elim)
  intro d hh
  rw [prob_eq he,sub_zero,one_smul]
  have hu := h.gives (C:=C) hd H.pos hm hb hh
  refine (hu.cost_play (hd hs) ((inner_room (hy s hs) H.pos.le).shift H C hh) ?_).trans ?_
  · intro o ho hn
    rw [grant,if_neg hn]
    exact Room.shift H C ⟨y,hy _ (h.1.reached ho),hz o⟩ hh
  apply Law.mono_pos
  intro o ho
  simp only [keep,grant,ended,if_neg (he o ho),le_refl]

theorem Legal.neutral (h : G.Legal D G.level y (η/2) s x) (H : G.Obstruction T η)
    (hd : D ⊆ Tᶜ) (hs : s ∈ D) (hy : G.InAll D η y) (ha : G.Agrees T C D y)
    (hv : v ≠ 0) (hc : Ceiling (G.W T C s) y v)
    (hz : (G.outcome s x).avg Z = 0) (hn : G.Neutral s x Z v) :
    ∀ o, 0 < (G.outcome s x).val o → Z o = 0 := by
  refine ha.noise (u:=Prod.snd) hs hd (fun _ ho => h.1.reached ho) hz hv hc ?_
  have hh : ∀ᶠ r in 𝓝 0, ∀ o, vary y v Z r o ∈ Metric.ball y (η/4) :=
    eventually_all.mpr fun t => (vary_limit y v Z t).eventually
      (Metric.ball_mem_nhds _ (by linarith [H.pos]))
  filter_upwards [hh] with r hr
  apply h.transfer H C hd hs hy (vary_mean hz y v r) _ (fun o => (Metric.mem_ball.mp (hr o)).le)
  intro i b hb
  simp only [vary,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Law.add,Law.const,
    Law.mul_right,Law.mul,mul_assoc,hn i b hb,mul_zero,add_zero]

end SG.Game
