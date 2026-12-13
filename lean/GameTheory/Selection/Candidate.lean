import GameTheory.Selection.Limit

/-! Fixed points of the continuous modified map, with common or
profile-dependent discounts. At a staying limit, every action that
remains in use has zero limiting comparison gain. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ}
  {z : S → I → ℝ} {x : Profile A} {i : I} {b : A i} {η t : ℝ} {C : Smoothing I η}

theorem choose_continuous [TopologicalSpace Z] (hb : G.Normal)
    (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η : ℝ)
    {u : Z → Profile A} {a : Z → I → ℝ} (hu : Continuous u)
    (ha : ∀ i, Continuous fun k => a k i) (ha' : ∀ k i, a k i ∈ Ioc (0:ℝ) 1) :
    Continuous fun k => G.chooseMap D s v z η t (a k) (u k) := by
  apply continuous_adjust hu
  intro i b
  apply Continuous.add _ continuous_const
  have hw : Continuous (fun k => force (u k) i b) :=
    (continuous_update i).comp (hu.prodMk continuous_const)
  have hc : Continuous (fun k => G.change D s v z (force (u k) i b) i) :=
    continuous_iff_continuousAt.mpr fun _ => tendsto_pi_nhds.mp
      (G.change_limit _ _ tendsto_const_nhds tendsto_const_nhds hw.continuousAt.tendsto) _
  have hd : Continuous (fun k => G.drive η s v t (u k) i) :=
    continuous_iff_continuousAt.mpr fun _ =>
      G.drive_limit _ hu.continuousAt.tendsto tendsto_const_nhds _
  have hg : Continuous (fun k => G.guard η s v t (u k) i (a k i) (force (u k) i b)) :=
    Shield.continuous i hu hd
      (fun _ hy => adv_continuous hb i s (ha i) hy (fun k => ha' k i)) _ _ hw
  have hv : Continuous (fun k => G.V s (force (u k) i b) i) :=
    continuous_iff_continuousAt.mpr fun _ => tendsto_pi_nhds.mp
      (G.V_limit _ hw.continuousAt.tendsto) _
  by_cases hf : G.Floor η s v i
  · simp only [hf.key,aux,bonus,if_pos hf]
    exact hg.add (continuous_const.mul (hc.sub hv))
  have hp : Continuous (fun k => G.leave D s (force (u k) i b)) :=
    continuous_iff_continuousAt.mpr fun _ => G.leave_limit D s hw.continuousAt.tendsto
  have hr : Continuous (fun k => ramp t (G.leave D s (force (u k) i b))) :=
    continuous_const.min (continuous_const.max ((hp.sub continuous_const).div_const t))
  simp only [key,if_neg hf,aux,bonus,add_zero]
  exact (((continuous_const.sub hr).mul continuous_const).mul hg).add (hr.mul hc)

variable {L : Filter Z} {τ : Z → ℝ} {a : Z → I → ℝ} {u : Z → Profile A}

structure Candidate (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (s : S) (v : I → ℝ) (z : S → I → ℝ) (L : Filter Z) (τ : Z → ℝ)
    (a : Z → I → ℝ) (u : Z → Profile A) (x : Profile A) : Prop where
  pit : G.Pit T C D s v z
  tune : G.Approach L τ a
  chosen : ∀ᶠ k in L, G.Chooses D s v z η (τ k) (a k) (u k)
  conv : Tendsto u L (𝓝 x)
  stays : G.Stays D s x

theorem Approach.nash [L.NeBot] (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x))
    (hc : ∀ᶠ k in L, G.Chooses D s v z η (τ k) (a k) (u k)) :
    G.Nash s x (fill D v z) := by
  apply G.stage_fixed.mp
  apply tendsto_nhds_unique (h.map hu D s v z η)
  exact hu.congr' (hc.mono fun _ he => (G.chooses_fixed.mpr he).symm)

namespace Candidate
variable (h : G.Candidate T C D s v z L τ a u x)
include h

theorem binds : ∀ᶠ k in L, G.Binds D s v z x (u k) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  by_cases hb : G.change D s v z (force x i b) i = 0
  · exact Eventually.of_forall fun _ _ => hb
  have hm := Law.tendsto (tendsto_pi_nhds.mp h.conv i) (h.tune.key h.conv D s v z η i)
  rw [change_avg,h.stays.zero,Pi.zero_apply] at hm
  filter_upwards [h.chosen,eventually_distinct (h.tune.key h.conv D s v z η i b) hm hb]
    with k hk hn
  exact fun hp => (hn (hk.support hp)).elim

variable [L.NeBot]
theorem feasible : G.Feasible D s v z x :=
  feasible_iff.mpr ⟨h.stays,h.tune.nash h.conv h.chosen⟩

theorem eligible (hf : G.Floor η s v i) : G.Eligible D s x i :=
  hf.eligible h.pit.box h.pit.margin h.feasible

end Candidate
end SG.Game
