import GameTheory.Tree.Account

/-! Honest and deviation estimates for one weighted node. All
probabilities are computed with the product law followed by the
actual transition. Unilateral substitutions may change the probability
of reaching a terminal. -/
noncomputable section
open Set Finset Function
open scoped Classical
namespace SG.Game.Offer
open Moment Account
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  {T : Set S} {s : S} {η : ℝ} {x : Profile A} {v : I → ℝ}
  {z : Joint A × S → I → ℝ} {Z : Score A}
  (h : G.Offer T η s x z v Z)

def addScore (C : I → ℝ) (Z : Score A) (o : Joint A × S) := C + fun i => Z i (o.1 i)

include h in
theorem score_sq (C : I → ℝ) :
    (G.outcome s x).avg (fun o => Moment.sq (addScore C Z o)) ≤
    Moment.sq C + Fintype.card I * η^6 * G.amount T s x z v := by
  have h₁ (i) : (G.outcome s x).avg (fun o => (addScore C Z o i)^2) ≤
      (C i)^2 + η^6 * G.amount T s x z v := by
    change (G.outcome s x).avg (fun o => (C i + Z i (o.1 i))^2) ≤ _
    rw [G.outcome_marginal s x i (fun b => (C i + Z i b)^2)]
    simp only [show ∀ b, (C i+Z i b)^2 = (C i)^2 + 2*C i*Z i b + (Z i b)^2 by
      intro b; ring,Law.add,Law.const,Law.mul,h.center i,mul_zero,add_zero]
    exact add_le_add le_rfl (h.second i)
  unfold Moment.sq
  rw [Law.sum _ _ (fun i o => (addScore C Z o i)^2)]
  apply (sum_le_sum (s := univ) (fun i _ => h₁ i)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem harmless (G : Game S A) (T : Set S) (s : S) (x : Profile A) :
    G.hazard T s x ∈ Icc (0:ℝ) 1 := prob_unit _ _

include h in
theorem honest {l : ℝ} (hl : 0 ≤ l) (C : I → ℝ)
    (c : Joint A × S → ℝ)
    (hz : ∀ o, 0 < (G.outcome s x).val o → ∀ i, z o i ∈ Icc (0:ℝ) 1) :
    (G.outcome s x).avg (keep (ended T) fun o =>
        D η (l+η^2*G.hazard T s x) (addScore C Z o) (z o) (c o)) ≤
      D η l C v ((G.outcome s x).avg (keep (ended T) c)) := by
  let p := G.outcome s x
  let a := G.hazard T s x
  let b := G.amount T s x z v
  have ha : 0 ≤ a := (harmless G T s x).1
  have hu : a ≤ b := mass_ge _ _ _ _
  have hs : p.avg (keep (ended T) fun o => slack (z o)) + b ≤ slack v := keep_slack h.mean _ hz
  have hsq : p.avg (fun o => Moment.sq (addScore C Z o)) ≤
      Moment.sq C + Fintype.card I * η^6 * b := h.score_sq C
  apply le_trans (b := p.avg fun o =>
    Account.A I η * keep (ended T) c o + (l+η^2*a) + Moment.sq (addScore C Z o)/η^2 +
      β I η * keep (ended T) (fun j => slack (z j)) o)
  · apply Law.mono
    intro o
    unfold keep
    split
    · simp only [mul_zero,add_zero,zero_add]
      exact add_nonneg (add_nonneg hl (mul_nonneg (sq_nonneg _) ha))
        (div_nonneg (sq_nn _) (sq_nonneg _))
    · exact le_rfl
  · simp only [Law.add,Law.mul,Law.const,Law.div]
    have hd := div_le_div_of_nonneg_right hsq (sq_nonneg η)
    rw [add_div,mul_div_right_comm] at hd
    have hβ := mul_le_mul_of_nonneg_left hs (β_nonneg I η)
    have heq : β I η * b = η^2*b+(Fintype.card I * η^6 / η^2)*b := by rw [β,add_mul]
    change _ ≤ D η l C v (p.avg _)
    unfold D
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg η)]

include h in
theorem next_valid {l d : ℝ} {C : I → ℝ} (hη : η ∈ Ioc (0:ℝ) 1)
    (ha : Active η l C d) {o : Joint A × S} (ho : 0 < (G.outcome s x).val o) :
    Valid η (l+η^2*G.hazard T s x) (addScore C Z o) :=
  ha.advance hη (harmless G T s x) (fun i => (abs_le.mp
    (h.size i _ (joint_pos_iff.mp (G.outcome_pos.mp ho).1 i))).2)

include h in
theorem reply {l d : ℝ} {C : I → ℝ} (hη : η ∈ Ioc (0:ℝ) 1)
    (ha : Active η l C d) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (P : Joint A × S → Plan S A)
    (hs : ∀ o, ¬ 0 < (G.outcome s x).val o → P o = .stop)
    (ht : ∀ o, ended T o → P o = .stop)
    (hd : ∀ o, 0 < (G.outcome s x).val o → ¬ ended T o → ∀ i (π : Reply S A i),
       (P o).response G o.2 i π (fun t => G.level t i) ≤
         z o i + (E η (l+η^2*G.hazard T s x) (addScore C Z o) i + ξ))
    (i : I) (π : Reply S A i) :
    (Plan.play x fun a t => P (a,t)).response G s i π (fun t => G.level t i) ≤
      v i + (E η l C i + ξ) := by
  let r := fun o : Joint A × S => (P o).response G o.2 i (tailReply π s o.1)
    (fun t => G.level t i)
  rw [Plan.response_play,joint_update]
  apply Law.upper
  intro b
  let y := update x i (Law.dirac b)
  let q := G.outcome s y
  change (joint y).avg (fun a => (G.q s a).avg fun t => r (a,t)) ≤ _
  rw [← G.outcome_avg s y r]
  by_cases hb : 0 < (x i).val b
  · let e' := 7*η - η*(l+η^2*G.hazard T s x) - (C i + Z i b)
    have hp : η^3 ≤ e' := by
      obtain ⟨o,ho⟩ := q.exists_pos
      obtain ⟨h₁,h₂⟩ := G.outcome_update (s := s) hb ho
      have he := valid_E hη.1 (h.next_valid hη ha h₁) i
      simp only [E,addScore,Pi.add_apply,h₂] at he
      unfold e'
      linarith [pow_le_of_le_one hη.1.le hη.2 (show 3 ≠ 0 by decide),hη.1]
    let F := fun o : Joint A × S => if ended T o then (1:ℝ) else 0
    apply le_trans (b := q.avg fun o => z o i + (e'+ξ) - η^3 * F o)
    · apply Law.mono_pos
      intro o ho
      obtain ⟨h₁,h₂⟩ := G.outcome_update (s := s) hb ho
      by_cases he : ended T o
      · simp only [r,F,if_pos he,ht _ he,Plan.response_stop,h.terminal o he,mul_one]
        linarith
      · have h₃ := hd o h₁ he i (tailReply π s o.1)
        simp only [E,addScore,Pi.add_apply,h₂] at h₃
        simp only [F,if_neg he,mul_zero,sub_zero]
        exact h₃
    · rw [Law.sub,Law.add,Law.const,Law.mul]
      have hq : q.avg F = G.hazard T s y := rfl
      have hbound : q.avg (fun o => z o i) ≤ v i + Z i b + η^3 *
          (G.hazard T s y + G.hazard T s x) := h.bound i b hb
      rw [hq]
      unfold E e'
      linarith
  · have heq : q.avg r = q.avg (fun o => G.level o.2 i) := by
      apply Law.cong
      intro o ho
      have he : ¬ 0 < (G.outcome s x).val o := by
        intro hx
        have hai := joint_pos_iff.mp (G.outcome_pos.mp hx).1 i
        rw [joint_dirac x i b (G.outcome_pos.mp ho).1] at hai
        exact hb hai
      simp only [r,hs o he,Plan.response_stop]
    apply heq.trans_le
    apply (h.outside i b hb).trans
    have hle := mul_le_mul_of_nonneg_left ha.le hη.1.le
    unfold E
    linarith [ha.score i,hη.1]

end SG.Game.Offer
