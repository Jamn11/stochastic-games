import GameTheory.Selection.Candidate

/-! Quantitative protection for every player at the lower bound.
Along the selection the departure rate is O(t^8), and each rival's
forced comparison in V is bounded below by −O(t²). -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y : Profile A} {i : I} {b : A i} {η t : ℝ} {C : Smoothing I η} {α : I → ℝ}

theorem Floor.estimate (hf : G.Floor η s v i) (h : G.Site T C D s v z)
    (hp : G.Parameters t α) (y : Profile A) :
    G.adv i (α i) s y + G.bonus D s v z η t i y ≤ G.change D s v z y i + t^8 := by
  rw [bonus,if_pos hf]
  linarith [(abs_le.mp (hp.close i s y)).2,mul_le_mul_of_nonneg_left
    (hf.weak h.box h.prices h.obs.pos.le y) hp.small.1.le]

variable [∀ i, Nonempty (A i)]

theorem Floor.aux_bound (hf : G.Floor η s v i) (h : G.Site T C D s v z)
    (hp : G.Parameters t α) (ht : Shield.size A * t^4 ≤ 1) (y : Profile A) :
    G.aux D s v z η t x i (α i) y ≤
      t * G.V s y i + (1-t)*G.change D s v z y i + t^8 + Shield.size A * t^4 := by
  have hh : |G.guard η s v t x i (α i) y - G.adv i (α i) s y| ≤ Shield.size A * t^4 := by
    rw [guard,drive,if_pos hf]
    exact Shield.difference _ _ (pow_nonneg hp.small.1.le _)
      (adv_bound h.obs.bounded.normal (hp.unit i) i s) ht y
  rw [aux,bonus,if_pos hf]
  linarith [(abs_le.mp (hp.close i s y)).2,(abs_le.mp hh).2]

variable {L : Filter Z} {τ : Z → ℝ} {a : Z → I → ℝ} {u : Z → Profile A}

omit [∀ i, Nonempty (A i)] in
theorem Approach.four (h : G.Approach L τ a) : ∀ᶠ k in L, Shield.size A * τ k ^ 4 ≤ 1 := by
  have he := (h.zero.pow 4).const_mul (Shield.size A)
  simp only [zero_pow (by decide : 4 ≠ 0),mul_zero] at he
  exact (he.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hh => hh.le

namespace Candidate
variable [L.NeBot] (h : G.Candidate T C D s v z L τ a u x)
include h

theorem rare : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in L, G.leave D s (u k) ≤ M * τ k ^ 8 := by
  obtain ⟨M,hM,hh⟩ := h.pit.rate h.pit.critical h.feasible
  refine ⟨M,hM,?_⟩
  filter_upwards [h.conv.eventually hh,h.binds,h.tune.good,h.chosen] with k hk hb hp hc
  apply hk hb _ (pow_nonneg hp.small.1.le _)
  intro j hj
  have h₁ := (hc.floor hj).discount h.pit.toSite hp
  linarith [hj.estimate h.pit.toSite hp (u k)]

theorem rival_floor : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ k in L, ∀ i, G.Floor η s v i →
    ∀ j, j ≠ i → ∀ b, -R * τ k ^ 2 ≤ G.V s (force (u k) j b) i := by
  obtain ⟨M,hM,hp⟩ := h.rare
  refine ⟨M+1 + Shield.size A + 1,by have := Shield.size_nn A; positivity,?_⟩
  filter_upwards [hp,h.tune.good,h.chosen,h.tune.four] with k hk ht hc hh
  intro i hi j hj b
  have h₀ := ht.small.1.le
  have he : G.drive η s v (τ k) (u k) i = τ k ^ 4 := if_pos hi
  have hn := hi.estimate h.pit.toSite ht (u k)
  have hl := (abs_le.mp (change_bound h.pit.obs h.pit.mem h.pit.box h.pit.prices (u k) i)).2
  have hu : G.adv i (a k i) s (u k) + G.bonus D s v z η (τ k) i (u k) ≤
      G.drive η s v (τ k) (u k) i * ((M+1)*τ k ^ 2)^2 := by
    rw [he]
    have he' : M + 1 ≤ (M+1)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right he' (pow_nonneg h₀ 8)]
  have hr := (hc.floor hi).shortfall h.pit.toSite ht
    (mul_nonneg (by linarith : 0 ≤ M+1) (sq_nonneg _)) (he.symm ▸ hh) hu hj b
  rw [he] at hr
  have h₁ := pow_le_pow_of_le_one h₀ ht.small.2 (by decide : 2 ≤ 4)
  have h₂ := pow_le_pow_of_le_one h₀ ht.small.2 (by decide : 2 ≤ 8)
  linarith [mul_le_mul_of_nonneg_left h₁ (Shield.size_nn A)]

theorem floor_guard (hi : G.Floor η s v i) {j : I} (hj : j ≠ i) (b : A j) :
    0 ≤ G.V s (force x j b) i := by
  obtain ⟨R,_,he⟩ := h.rival_floor
  have ht := (h.tune.zero.pow 2).const_mul (-R)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  exact le_of_tendsto_of_tendsto ht (tendsto_pi_nhds.mp
    (G.V_limit s (force_limit h.conv j b)) i) (he.mono fun _ hh => hh i hi j hj b)

theorem deter : G.Deter D s v z x := by
  refine ⟨h.stays,fun i b hb => (h.feasible.best i b).lt_of_ne ?_⟩
  intro he
  obtain ⟨d,_⟩ := (joint x).exists_pos
  let a := update d i b
  have ha : a i = b := update_self _ _ _
  have hp := Law.depart (leave_pos.mpr hb)
  have e := unilateral h.stays hp a ha
  have hm : G.Matches s x {i} a (fill D v z) v := by
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    rw [ha]
    exact sub_eq_zero.mp he
  obtain ⟨j,hj,hl⟩ := h.pit.loss h.pit.critical (h.pit.cap h.feasible) e hm
  rw [replace_single,ha] at hl
  by_cases hi : i = j
  · subst j; exact hl.ne he
  exact hl.not_le ((h.floor_guard hj hi b).trans
    (hj.weak h.pit.box h.pit.prices h.pit.obs.pos.le _))

theorem supports : ∀ᶠ k in L, ∀ i b, 0 < (u k i).val b → G.Stays D s (force x i b) :=
  h.binds.mono fun _ hb i b he => by
    by_contra hn
    exact (h.deter.strict i b hn).ne (hb i b he)

end Candidate
end SG.Game
