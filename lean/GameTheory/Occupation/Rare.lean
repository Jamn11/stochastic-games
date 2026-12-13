import GameTheory.Occupation.Weights

/-! Quantitative rate of departure from a final class reached without
a merger. The same error bound works simultaneously for all players. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG

theorem rate_algebra {p l e d : ℝ} (hp : 0 ≤ p) (hl : 0 < l) (hd : 0 ≤ d)
    (he : d * (e+l) ≤ 1/2) (hh : p ≤ d*((l+p)*e+l^2)) :
    p ≤ l * (2*(d*(e+l))) := by
  linarith [mul_nonneg hd (mul_nonneg hl.le hp),mul_le_mul_of_nonneg_left he hp]

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {B T : Set S} {s : S}
  {x : S → Profile A} {v : I → ℝ} {η w : ℝ} {C : Smoothing I η} {u : ℝ → S → Profile A}

theorem schedule_limit (hb : G.Normal) : Tendsto G.schedule vanish (𝓝 0) :=
  tendsto_const_nhds.squeeze' vanish_tends ((scheduled hb).mono fun _ h => h.disc.1.le)
    ((scheduled hb).mono fun _ h => h.disc.2)

theorem Pool.net_upper (hc : G.Pool T B) (H : G.Obstruction T η)
    {t : ℝ} (ht : G.Tuning t (G.schedule t)) (x : S → Profile A) (v : I → ℝ) (i : I) :
    (hc.law t x).avg (fun s => G.net T η v s (x s) i) ≤ 2*hc.rate t x := by
  rw [← hc.avg_rate,← Law.mul]
  apply Law.mono_pos
  intro s hs
  have hh := (abs_le.mp (hc.V_abs H.bounded.normal (hc.support ht x s hs) (x s) i)).2
  have he : G.extra T η v s (x s) i ≤ G.leave B s (x s) := by
    have h₁ := (G.leave_unit B s (x s)).1
    unfold extra
    split
    · apply (mul_le_of_le_one_left (G.leave_unit _ _ _).1 (by linarith [H.small])).trans
      apply Law.mono
      intro t
      by_cases ht : t ∉ Tᶜ
      · have hb : t ∉ B := fun he => ht (hc.live he)
        rw [if_pos ht,if_pos hb]
      rw [if_neg ht]; split <;> simp
    exact h₁
  unfold net
  linarith

theorem Global.rare (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hc : G.Pool T B)
    (hx : G.Ready B x) (hd : G.Ranking B Tᶜ x) :
    ∃ e : ℝ → ℝ, Tendsto e vanish (𝓝 0) ∧ ∀ᶠ t in vanish,
      hc.rate t (u t) ≤ G.schedule t * e t := by
  obtain ⟨d,hd',he⟩ := g.departure_bound h H hg hc hx hd
  obtain ⟨s,hs⟩ := hc.nonempty
  let D := ∑ i, d i
  have hn : 0 ≤ D := sum_nonneg fun i _ => hd' i
  let b := fun t => 3*t^8 + G.schedule t
  let a := fun t => D * (b t + G.schedule t)
  have hl := schedule_limit H.bounded.normal
  have ht : Tendsto a vanish (𝓝 0) := by
    simpa only [id_eq,zero_pow (by decide : 8 ≠ 0),mul_zero,add_zero] using
      ((((vanish_tends.pow 8).const_mul 3).add hl).add hl).const_mul D
  refine ⟨fun t => 2*a t,by simpa using ht.const_mul 2,?_⟩
  filter_upwards [he,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    scheduled H.bounded.normal,hc.balance hs g h H hg hx] with t hw ha ht' hb
  apply rate_algebra (hc.rate_nn _ _) ht'.unit.1 hn ha.le
  let p := hc.law t (u t)
  have hh : (∑ i, d i * (-(hc.err t (u t) + G.schedule t ^ 2))) ≤
      ∑ i, d i * p.avg (fun r => G.net T η v r (u t r) i) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hd' i)
    have h₀ := adjust_surplus ht'.unit (level_within H.bounded.normal s i).1
      (hc.pay_unit H.bounded.normal t (u t) i).2
    unfold p
    linarith [hb i]
  rw [← sum_mul] at hh
  change hc.rate t (u t) ≤ D * (hc.err t (u t) + G.schedule t ^ 2)
  unfold p at hh
  unfold D
  linarith

theorem Global.earnings (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hc : G.Pool T B) (hs : s ∈ B)
    (hx : G.Ready B x) (hd : G.Ranking B Tᶜ x) :
    ∃ e : ℝ → ℝ, Tendsto e vanish (𝓝 0) ∧ ∀ᶠ t in vanish,
      ∀ i, G.level s i - e t ≤ hc.pay t (u t) i := by
  obtain ⟨e,he,hr⟩ := g.rare h H hg hc hx hd
  let b := fun t => 3*t^8 + G.schedule t
  have hl := schedule_limit H.bounded.normal
  have hb : Tendsto b vanish (𝓝 0) := by simpa using ((vanish_tends.pow 8).const_mul 3).add hl
  refine ⟨fun t => Real.sqrt (G.schedule t) + 2*b t + 2*e t,?_,?_⟩
  · simpa using (hl.sqrt.add (hb.const_mul 2)).add (he.const_mul 2)
  filter_upwards [hr,he.eventually (gt_mem_nhds zero_lt_one),scheduled H.bounded.normal,
    hc.balance hs g h H hg hx] with t hp ht ht' hh
  have h₁ := ht'.unit.1
  have h₂ := hc.rate_nn t (u t)
  have hu := hp.trans (mul_le_of_le_one_right h₁.le ht.le)
  have hn : 0 ≤ e t := nonneg_of_mul_nonneg_right (h₂.trans hp) h₁
  have h₀ : 0 ≤ b t := add_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht'.pos.le _)) h₁.le
  intro i
  by_cases hi : hc.pay t (u t) i ≤ G.level s i - Real.sqrt (G.schedule t)
  · have hw := hh i
    rw [adjust_short h₁ hi] at hw
    have hE : hc.err t (u t) ≤ 2*G.schedule t*b t :=
      mul_le_mul_of_nonneg_right (by linarith) h₀
    apply le_of_mul_le_mul_left _ h₁
    linarith [hc.net_upper H ht' (u t) v i,mul_nonneg h₁.le (Real.sqrt_nonneg (G.schedule t))]
  linarith

end Game
end SG
