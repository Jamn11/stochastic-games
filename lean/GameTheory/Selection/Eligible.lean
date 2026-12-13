import GameTheory.Selection.Forced

/-! Finishing the selection estimates for players off the floor. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ}
  {z : S → I → ℝ} {x : Profile A} {i : I} {b : A i} {η t : ℝ}
  {C : Smoothing I η} {α : I → ℝ}

theorem Chooses.other (h : G.Chooses D s v z η t α x)
    (hs : G.Site T C D s v z) (hp : G.Parameters t α) (hi : ¬ G.Floor η s v i)
    (B : A i → Prop) (hb : ∀ b, 0 < (x i).val b → B b)
    (hl : ∀ b, B b → G.leave D s (force x i b) ≤ t)
    (hn : ∀ b, ¬B b → G.aux D s v z η t x i (α i) (force x i b) < 0) :
    G.Chosen D s v z η t α x i := by
  have he : (x i).avg (G.key D s v z η t x i (α i)) = t * G.aux D s v z η t x i (α i) x := by
    rw [G.multi_aux.at_value x i,← Law.mul]
    exact (x i).cong (fun b hh => key_low hi hp.small.1 (hl b (hb b hh)))
  have hh (b) (hh' : B b) : G.aux D s v z η t x i (α i) (force x i b) ≤
      G.aux D s v z η t x i (α i) x := by
    have hw := h i b
    rw [he,key_low hi hp.small.1 (hl b hh')] at hw
    exact le_of_mul_le_mul_left hw hp.small.1
  have hg : Secures i (G.guard η s v t x i (α i)) :=
    Shield.secure _ (drive_pos hp.small.1).le (G.multi_adv _ _ _)
      (adv_secure hs.obs.bounded.normal (hp.unit i) _ _) _
  obtain ⟨c,hc⟩ := hg x
  have hu : 0 ≤ G.aux D s v z η t x i (α i) (force x i c) :=
    add_nonneg hc (hs.bonus_nn hp.small.2 _ _)
  have ht := hu.trans (hh c (by_contra fun hx => (hn c hx).not_le hu))
  intro b
  by_cases h' : B b
  · exact hh b h'
  exact (hn b h').le.trans ht

variable {L : Filter Z} {τ : Z → ℝ} {a : Z → I → ℝ} {u : Z → Profile A}

namespace Candidate
variable [L.NeBot] (h : G.Candidate T C D s v z L τ a u x)
include h

omit [L.NeBot] in
theorem aux_limit (hi : ¬ G.Floor η s v i) (he : G.Eligible D s x i) (b : A i) :
    Tendsto (fun k => G.aux D s v z η (τ k) (u k) i (a k i) (force (u k) i b)) L
      (𝓝 (G.V s (force x i b) i)) := by
  simp only [aux,bonus,if_neg hi,add_zero]
  exact h.tune.guard_zero h.conv (force_limit h.conv _ _)
    (he.drive_zero h.pit.obs.bounded.normal η v)

theorem optimal (he : G.Eligible D s x i) :
    ∀ᶠ k in L, G.Chosen D s v z η (τ k) (a k) (u k) i := by
  by_cases hi : G.Floor η s v i
  · exact h.chosen.mono fun _ hc => hc.floor hi
  have hh : ∀ᶠ k in L, ∀ b, ¬G.Stays D s (force x i b) →
      G.aux D s v z η (τ k) (u k) i (a k i) (force (u k) i b) < 0 := by
    apply eventually_all.mpr
    intro b
    by_cases hs : G.Stays D s (force x i b)
    · exact Eventually.of_forall fun _ hn => (hn hs).elim
    exact ((h.aux_limit hi he b).eventually (gt_mem_nhds (he.2 b hs))).mono fun _ hh _ => hh
  filter_upwards [h.chosen,h.supports,h.off_floor hi,h.tune.good,hh] with k hc hs hl hp hn
  exact hc.other h.pit.toSite hp hi _ (hs i) hl hn

theorem support_zero (he : G.Eligible D s x i) :
    ∀ᶠ k in L, ∀ b, 0 < (u k i).val b → G.V s (force x i b) i = 0 := by
  by_cases hi : G.Floor η s v i
  · exact h.floor_support hi
  apply eventually_all.mpr
  intro b
  by_cases hz : G.V s (force x i b) i = 0
  · exact Eventually.of_forall fun _ _ => hz
  have hh := (h.aux_limit hi he b).eventually (gt_mem_nhds ((he.1 b).lt_of_ne hz))
  filter_upwards [hh,h.optimal he,h.tune.good] with k hk hc hp
  intro hb
  exact (hk.not_le ((hc.nonneg h.pit.toSite hp).trans_eq (hc.support hb).symm)).elim

theorem zero (he : G.Eligible D s x i) : G.V s x i = 0 := by
  obtain ⟨k,hk,hs⟩ := ((h.conv.eventually (extends_near x)).and (h.support_zero he)).exists
  rw [← G.V_avg s x i i]
  exact ((x i).cong (g:=fun _ => 0) (fun b hb => hs b (hk i b hb))).trans (Law.const _ _)

theorem discount (he : G.Eligible D s x i) : ∀ᶠ k in L,
    0 ≤ G.adv i (a k i) s (u k) + G.bonus D s v z η (τ k) i (u k) :=
  ((h.optimal he).and h.tune.good).mono fun _ hh => hh.1.discount h.pit.toSite hh.2

theorem guarded (he : G.Eligible D s x i) : G.Guarded s x i := by
  refine ⟨h.zero he,?_⟩
  by_cases hi : G.Floor η s v i
  · exact fun _ hj b => h.floor_guard hi hj b
  intro j hj b
  let r := fun k => G.drive η s v (τ k) (u k) i
  have ht : Tendsto r L (𝓝 0) := by
    have he' := G.drive_limit (η:=η) (v:=v) s h.conv h.tune.zero i
    rw [he.drive_zero h.pit.obs.bounded.normal η v] at he'
    exact he'
  have hr := ht.const_mul (Shield.size A)
  rw [mul_zero] at hr
  have hl : Tendsto (fun k => -Real.sqrt (2*r k) - Shield.size A * r k - τ k^8) L (𝓝 0) := by
    simpa using (((ht.const_mul 2).sqrt.neg.sub hr).sub (h.tune.zero.pow 8))
  apply le_of_tendsto_of_tendsto hl (tendsto_pi_nhds.mp (G.V_limit s (force_limit h.conv _ _)) i)
  filter_upwards [h.tune.good,h.optimal he,hr.eventually (gt_mem_nhds zero_lt_one)] with k hp hc hk
  apply hc.shortfall h.pit.toSite hp (Real.sqrt_nonneg _) hk.le _ hj b
  have hp' := peak_nn h.pit.obs.bounded.normal s (u k) i
  have h₁ : Real.sqrt (G.peak s (u k) i) ≤ r k := by
    rw [show r k = _ from (if_neg hi : G.drive η s v (τ k) (u k) i = _)]
    exact le_max_right _ _
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
  rw [Real.sq_sqrt hp'] at h₂
  have h₃ : τ k ^ 8 ≤ (r k)^2 := by
    rw [show 8 = 4 * 2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) G.drive_ge 2
  rw [bonus,if_neg hi,add_zero,Real.sq_sqrt (mul_nonneg (by norm_num)
    (show 0 ≤ r k from (drive_pos hp.small.1).le))]
  change _ ≤ r k * (2*r k)
  linarith [(abs_le.mp (hp.close i s (u k))).2,G.V_peak s (u k) i]

end Candidate
end SG.Game
