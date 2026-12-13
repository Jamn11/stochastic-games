import GameTheory.Occupation.Slope

/-! Combining the lexicographic weights with the gradient. The
resulting inequality holds before taking any conditional limits. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T : Set S} {s r : S} {x : S → Profile A}
  {y : Profile A} {J : Finset I} {a : Joint A} {v : I → ℝ} {η w : ℝ} {C : Smoothing I η}
  {u : ℝ → S → Profile A}

theorem Obstruction.weighted_extra (H : G.Obstruction T η)
    (s : S) (y : Profile A) (v : I → ℝ) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∑ i, d i * G.net T η v s y i ≤
      (∑ i, d i * G.V s y i) + (∑ i, d i) * G.leave Tᶜ s y := by
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [net,mul_add]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (hd i)
  unfold extra
  split
  · exact mul_le_of_le_one_left (G.leave_unit _ _ _).1 (by linarith [H.small])
  exact (G.leave_unit _ _ _).1

variable [∀ i, Nonempty (A i)]

theorem Global.weights (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hb : G.Pool T B)
    (hd : G.Ranking B Tᶜ x) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i) ∧ ∀ s ∈ B, ∀ a, G.Tied T v x s a → ∀ J,
      G.Exit B s (x s) J a →
      let y := replaceAt (x s) a J
      G.leave B s y + ∑ i, d i * G.net T η v s y i < 0 := by
  obtain ⟨r,hr⟩ := hb.nonempty
  obtain ⟨K,hK,hk⟩ := g.penalty h H hg hb hr
  obtain ⟨M,d,hM,hw,he⟩ := hd
  let R := M + ∑ i, d i
  have hR : 0 ≤ R := add_nonneg hM (sum_nonneg fun i _ => hw i)
  let z := G.slopeWeight T C v r
  have hz (i) : 0 ≤ z i := le_max_left _ _
  refine ⟨fun i => 2*(d i + R*K*z i),fun i => mul_nonneg (by norm_num)
    (add_nonneg (hw i) (mul_nonneg (mul_nonneg hR hK) (hz i))),?_⟩
  intro s hs a ha J e
  let y := replaceAt (x s) a J
  have h₁ : G.leave B s y + ∑ i, d i * G.V s y i ≤ M * G.leave Tᶜ s y := he s hs J a e
  have h₂ : G.leave Tᶜ s y ≤ K * (-(∑ i, z i * G.net T η v s y i)) := hk s hs a ha J e
  have h₃ := H.weighted_extra s y v hw
  have h₄ : G.leave B s y + ∑ i, d i * G.net T η v s y i ≤ R * G.leave Tᶜ s y := by
    unfold R
    linarith
  have h₅ : 0 < G.leave B s y := leave_pos.mpr e.leaves
  change G.leave B s y + ∑ i, 2*(d i + R*K*z i) * G.net T η v s y i < 0
  have eq : (∑ i, 2*(d i + R*K*z i) * G.net T η v s y i) =
      2*((∑ i, d i * G.net T η v s y i) + R*K*(∑ i, z i * G.net T η v s y i)) := by
    rw [mul_sum,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  linarith [mul_le_mul_of_nonneg_left h₂ hR]

theorem Global.departure_bound (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hb : G.Pool T B)
    (hx : G.Ready B x) (hd : G.Ranking B Tᶜ x) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i) ∧ ∀ᶠ t in vanish,
      hb.rate t (u t) + ∑ i, d i * (hb.law t (u t)).avg
        (fun s => G.net T η v s (u t s) i) ≤ 0 := by
  obtain ⟨d,hd',he⟩ := g.weights h H hg hb hd
  refine ⟨d,hd',?_⟩
  let F := fun s y => (0:ℝ) - (G.leave B s y + ∑ i, d i * G.net T η v s y i)
  have hm (s) : Multi (F s) := (Multi.const _).sub ((G.multi_leave _ _).add
    (Multi.sum _ (fun i => (G.multi_net T η v s i).mul (d i))))
  have hh : ∀ᶠ t in vanish, ∀ s ∈ B, 0 ≤ F s (u t s) := by
    apply eventually_all.mpr
    intro s
    by_cases hs : s ∈ B
    · have ha := g s (hb.live hs)
      have hu := expand_exit (U:=G.Tied T v x s) (hx.stays s hs) (hm s)
        (fun y hy => by
          simp only [F,leave_zero.mpr hy,hb.net_zero hs hy,mul_zero,sum_const_zero,add_zero,
            sub_zero]) (fun a ht J e => sub_pos.mpr (he s hs a ht J e))
      obtain ⟨c,hc,hc'⟩ := hu
      filter_upwards [ha.conv.eventually hc',ha.binds] with t ht ht'
      intro _
      exact (mul_nonneg hc.le (G.leave_unit _ _ _).1).trans
        (ht (fun _ h' i => ht' i _ (joint_pos_iff.mp h' i)))
    exact Eventually.of_forall fun _ he => (hs he).elim
  filter_upwards [hh,scheduled H.bounded.normal] with t ht hs
  let p := hb.law t (u t)
  have hu : p.avg (fun s => G.leave B s (u t s) + ∑ i, d i * G.net T η v s (u t s) i) ≤ 0 :=
    p.upper_pos fun s hp => sub_nonneg.mp (ht s (hb.support hs _ s hp))
  rw [Law.add,p.sum Finset.univ (fun i s => d i * G.net T η v s (u t s) i)] at hu
  simp only [Law.mul] at hu
  rw [← hb.avg_rate]
  exact hu

end SG.Game
