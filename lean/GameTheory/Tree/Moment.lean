import GameTheory.Alternative.Lift

/-! Probability and payoff accounting for one node of a promise tree.
All terminal outcomes are included in the joint law on moves and states.
At a terminal, the child cost and the continuation errors are zero. -/
noncomputable section
open Set Finset Function
open scoped Classical
namespace SG
variable {B I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] [Fintype B]

namespace Game
variable (G : Game S A)

/-- The actual outcome law, before conditioning on either observation. -/
def outcome (s : S) (x : Profile A) : Law (Joint A × S) :=
  ⟨fun z => (joint x).val z.1 * (G.q s z.1).val z.2,
    fun _ => mul_nonneg (Law.nn _ _) (Law.nn _ _),by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum,Law.mass,mul_one]⟩

theorem outcome_avg (s : S) (x : Profile A) (f : Joint A × S → ℝ) :
    (G.outcome s x).avg f =
      (joint x).avg (fun a => (G.q s a).avg fun t => f (a,t)) := by
  simp only [Law.avg,outcome,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem outcome_pos {s : S} {x : Profile A} {z : Joint A × S} :
    0 < (G.outcome s x).val z ↔ 0 < (joint x).val z.1 ∧ 0 < (G.q s z.1).val z.2 :=
  ⟨fun h => ⟨pos_of_mul_pos_left h ((G.q s z.1).nn _),pos_of_mul_pos_right h ((joint x).nn _)⟩,
    fun h => mul_pos h.1 h.2⟩

theorem outcome_update {s : S} {x : Profile A} {z : Joint A × S}
    {i : I} {b : A i} (hs : 0 < (x i).val b)
    (hz : 0 < (G.outcome s (update x i (Law.dirac b))).val z) :
    0 < (G.outcome s x).val z ∧ z.1 i = b := by
  obtain ⟨ha,ht⟩ := G.outcome_pos.mp hz
  have heq := joint_dirac _ _ _ ha
  exact ⟨G.outcome_pos.mpr ⟨joint_pos_of_supported ha (heq.symm ▸ hs),ht⟩,heq⟩

theorem outcome_marginal (s : S) (x : Profile A) (i : I) (f : A i → ℝ) :
    (G.outcome s x).avg (fun z => f (z.1 i)) = (x i).avg f := by
  rw [outcome_avg]
  simp only [Law.const]
  exact joint_marginal x i f

theorem outcome_state (s : S) (x : Profile A) (f : S → ℝ) :
    (G.outcome s x).avg (fun z => f z.2) = (G.trans s x).avg f := by
  rw [outcome_avg,trans_avg]

end Game

namespace Moment

def sq (v : I → ℝ) := ∑ i, (v i)^2

omit [DecidableEq I] in
theorem sq_nn (v : I → ℝ) : 0 ≤ sq v := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
theorem sq_unit {v : I → ℝ} (h : ∀ i, v i ∈ Icc (0:ℝ) 1) :
    sq v ≤ Fintype.card I := by
  calc
    _ ≤ ∑ _i : I, (1:ℝ) := sum_le_sum fun i _ => pow_le_one₀ (h i).1 (h i).2
    _ = _ := by simp

omit [DecidableEq I] in
theorem sq_change {v w : I → ℝ} (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) :
    sq v - sq w ≤ 2 * Fintype.card I * dist v w := by
  rw [sq,sq,← sum_sub_distrib]
  calc
    _ ≤ ∑ _i : I, 2 * dist v w := by
      apply sum_le_sum
      intro i _
      have h : v i - w i ≤ dist v w := (abs_le.mp (coordinate_dist v w i)).2
      have h₁ : 0 ≤ v i + w i := add_nonneg (hv i).1 (hw i).1
      have h₂ : v i + w i ≤ 2 := by linarith [(hv i).2,(hw i).2]
      nlinarith [mul_le_mul_of_nonneg_right h h₁,mul_le_mul_of_nonneg_right h₂
        (dist_nonneg (x := v) (y := w))]
    _ = _ := by simp; ring

def Mean (p : Law B) (z : B → I → ℝ) (v : I → ℝ) : Prop :=
  ∀ i, p.avg (fun a => z a i) = v i

def variance (p : Law B) (z : B → I → ℝ) (v : I → ℝ) :=
  p.avg (fun a => sq (z a - v))

omit [DecidableEq I] in
theorem variance_nn (p : Law B) (z : B → I → ℝ) (v : I → ℝ) :
    0 ≤ variance p z v := Law.lower _ fun _ => sq_nn _

omit [DecidableEq I] in
theorem variance_id {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v) :
    variance p z v = p.avg (fun a => sq (z a)) - sq v := by
  unfold variance sq
  simp only [Pi.sub_apply]
  rw [Law.sum _ _ (fun i a => (z a i - v i)^2),
    Law.sum _ _ (fun i a => (z a i)^2),← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [show ∀ a, (z a i - v i)^2 = (z a i)^2 - 2*v i*z a i + (v i)^2 by
    intro a; ring,Law.add,Law.sub,Law.mul,Law.const,h i]
  ring

def slack (v : I → ℝ) := (Fintype.card I:ℝ)+1-sq v

omit [DecidableEq I] in
theorem slack_one {v : I → ℝ} (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) : 1 ≤ slack v := by
  unfold slack
  linarith [sq_unit hv]

omit [DecidableEq I] in
theorem slack_id {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v) :
    p.avg (fun a => slack (z a)) + variance p z v = slack v := by
  rw [variance_id h]
  unfold slack
  rw [Law.sub,Law.const]
  ring

/-- Keep a continuation only on nonterminal outcomes. -/
def keep (F : B → Prop) (f : B → ℝ) (a : B) : ℝ := if F a then 0 else f a
def prob (p : Law B) (F : B → Prop) := p.avg fun a => if F a then 1 else 0
def mass (p : Law B) (F : B → Prop) (z : B → I → ℝ) (v : I → ℝ) :=
  prob p F + variance p z v

theorem prob_unit (p : Law B) (F : B → Prop) : prob p F ∈ Icc (0:ℝ) 1 :=
  p.range (fun _ => by split <;> simp)

omit [DecidableEq I] in
theorem mass_ge (p : Law B) (F : B → Prop) (z : B → I → ℝ) (v : I → ℝ) :
    prob p F ≤ mass p F z v := le_add_of_nonneg_right (variance_nn _ _ _)

omit [DecidableEq I] in
theorem keep_slack {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v)
    (F : B → Prop) (hz : ∀ a, 0 < p.val a → ∀ i, z a i ∈ Icc (0:ℝ) 1) :
    p.avg (keep F fun a => slack (z a)) + mass p F z v ≤ slack v := by
  rw [← slack_id h,mass,← add_assoc]
  apply add_le_add _ le_rfl
  rw [prob,← Law.add]
  apply Law.mono_pos
  intro a ha
  unfold keep
  split
  · simpa only [zero_add] using slack_one (hz a ha)
  · simp

end Moment
end SG
