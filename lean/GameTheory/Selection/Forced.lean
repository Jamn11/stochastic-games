import GameTheory.Selection.Floor

/-! Forcing an action of limiting rate zero. The forced rate is O(t²)
when the owner is off the floor or still uses the action. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ}
  {z : S → I → ℝ} {x : Profile A} {i : I} {b : A i} {η t : ℝ}
  {C : Smoothing I η} {α : I → ℝ}

theorem Floor.used (hf : G.Floor η s v i) (h : G.Pit T C D s v z)
    (hp : G.Parameters t α) (ht : Shield.size A * t^4 ≤ 1)
    (hc : G.Chooses D s v z η t α x) (hb : 0 < (x i).val b) :
    -(1+Shield.size A)*t^2 ≤ t*G.V s (force x i b) i + (1-t)*G.change D s v z (force x i b) i := by
  have hn := (hc.floor hf).nonneg h.toSite hp
  rw [← (hc.floor hf).support hb] at hn
  have hh := hn.trans (hf.aux_bound h.toSite hp ht _)
  have h₁ := pow_le_pow_of_le_one hp.small.1.le hp.small.2 (by decide : 2 ≤ 4)
  have h₂ := pow_le_pow_of_le_one hp.small.1.le hp.small.2 (by decide : 2 ≤ 8)
  linarith [mul_le_mul_of_nonneg_left h₁ (Shield.size_nn A)]

variable {L : Filter Z} {τ : Z → ℝ} {a : Z → I → ℝ} {u : Z → Profile A}

namespace Candidate
variable [L.NeBot] (h : G.Candidate T C D s v z L τ a u x)
include h

theorem forced (hs : G.Stays D s (force x i b)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ᶠ k in L, (G.Floor η s v i → 0 < (u k i).val b) →
      G.leave D s (force (u k) i b) ≤ N * τ k ^ 2 := by
  obtain ⟨M,hM,hm⟩ := h.rare
  obtain ⟨R,hR,hr⟩ := h.rival_floor
  obtain ⟨c,hc,he⟩ := h.pit.forced_rate h.pit.critical (h.pit.cap h.feasible) hs
  let W := R + 1 + Shield.size A
  have hw := Shield.size_nn A
  have hw' : 0 ≤ W := by unfold W; positivity
  refine ⟨c*(W+M),by positivity,?_⟩
  filter_upwards [hm,hr,h.conv.eventually he,h.tune.good,h.chosen,h.tune.four]
    with k hk hk' hy hp hch ht
  intro hb
  apply (hy (W * τ k^2) (mul_nonneg hw' (sq_nonneg _)) ?_).trans
  · rw [mul_assoc,add_mul W M]
    apply mul_le_mul_of_nonneg_left _ hc
    exact add_le_add le_rfl (hk.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.small.1.le hp.small.2 (by decide : 2 ≤ 8)) hM))
  intro j hj
  have hl := hj.weak h.pit.box h.pit.prices h.pit.obs.pos.le (force (u k) i b)
  unfold W
  by_cases hh : i = j
  · subst j
    have h₁ := hj.used h.pit hp ht hch (hb hj)
    linarith [mul_le_mul_of_nonneg_left hl hp.small.1.le,mul_nonneg hR (sq_nonneg (τ k))]
  linarith [hk' j hj i hh b,mul_nonneg hw (sq_nonneg (τ k)),sq_nonneg (τ k)]

theorem off_floor (hi : ¬ G.Floor η s v i) :
    ∀ᶠ k in L, ∀ b, G.Stays D s (force x i b) → G.leave D s (force (u k) i b) ≤ τ k := by
  apply eventually_all.mpr
  intro b
  by_cases hs : G.Stays D s (force x i b)
  · obtain ⟨N,_,he⟩ := h.forced hs
    have hh := h.tune.zero.const_mul N
    rw [mul_zero] at hh
    filter_upwards [he,hh.eventually (gt_mem_nhds zero_lt_one),h.tune.pos] with k hk hc ht
    intro _
    exact (hk (fun he => (hi he).elim)).trans (by nlinarith)
  exact Eventually.of_forall fun _ he => (hs he).elim

theorem floor_support (hi : G.Floor η s v i) :
    ∀ᶠ k in L, ∀ b, 0 < (u k i).val b → G.V s (force x i b) i = 0 := by
  apply eventually_all.mpr
  intro b
  by_cases he : G.V s (force x i b) i = 0
  · exact Eventually.of_forall fun _ _ => he
  by_cases hs : G.Stays D s (force x i b)
  · obtain ⟨N,_,hn⟩ := h.forced hs
    have hl : G.V s (force x i b) i < 0 := ((h.eligible hi).1 b).lt_of_ne he
    have hc := h.tune.zero.const_mul (-(N+1+Shield.size A))
    rw [mul_zero] at hc
    have ht := (tendsto_pi_nhds.mp (G.V_limit s (force_limit h.conv i b)) i).eventually_lt hc hl
    filter_upwards [hn,ht,h.tune.good,h.chosen,h.tune.four] with k hk hk' hp hch htt
    intro hb
    have hh := hi.used h.pit hp htt hch hb
    have hy := (abs_le.mp (change_bound h.pit.obs h.pit.mem h.pit.box h.pit.prices
      (force (u k) i b) i)).2
    have hz := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp.small.2)
    have hu := mul_nonneg hp.small.1.le (G.leave_unit D s (force (u k) i b)).1
    exfalso
    linarith [hk (fun _ => hb),mul_lt_mul_of_pos_left hk' hp.small.1]
  exact h.supports.mono fun _ hh hb => (hs (hh i b hb)).elim

end Candidate
end SG.Game
