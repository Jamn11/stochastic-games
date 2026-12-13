import GameTheory.Local.Stage
import GameTheory.Geometry.Box

/-! Shifting all live credits. When there is any terminal mass it alone
can fund the second-moment estimate. With zero terminal mass the full
variance is translation invariant. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
open Moment
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {T : Set S} {η : ℝ} {s t : S} {x : Profile A}
  {z : S → I → ℝ} {v : I → ℝ}

def shifted (T : Set S) (z : S → I → ℝ) (d : I → ℝ) (t : S) :=
  if t ∈ T then z t else z t + d

def energy (G : Game S A) (T : Set S) (s : S) (x : Profile A) (z : S → I → ℝ) :=
  if G.hazard T s x = 0 then variance (G.trans s x) z (G.earn s x z) else G.hazard T s x

def Room (G : Game S A) (s : S) (η : ℝ) (v : I → ℝ) :=
  ∃ y ∈ G.innerBox s η, dist v y ≤ η/4

structure Funded (G : Game S A) (T : Set S) (η : ℝ) (s : S) (x : Profile A)
    (z : S → I → ℝ) : Prop where
  final : ∀ t ∈ T, z t = G.level t
  children : ∀ t, 0 < (G.trans s x).val t → t ∉ T → G.Room t η (z t)
  parent : G.Room s η (G.earn s x z)
  test : G.Test G.level s x (G.earn s x z) η
  small : ∀ i b, 0 < (x i).val b → |G.scores s x z i b| ≤ η
  second : ∀ i, (x i).avg (fun b => (G.scores s x z i b)^2) ≤ η^6 * G.energy T s x z

theorem hazard_state : G.hazard T s x = prob (G.trans s x) (fun t => t ∈ T) :=
  G.outcome_state s x (fun t => if t ∈ T then 1 else 0)

theorem hazard_unit (G : Game S A) (T : Set S) (s : S) (x : Profile A) :
    G.hazard T s x ∈ Icc (0:ℝ) 1 := prob_unit _ _

theorem energy_nn (G : Game S A) (T : Set S) (s : S) (x : Profile A) (z : S → I → ℝ) :
    0 ≤ G.energy T s x z := by
  unfold energy
  split
  · exact variance_nn _ _ _
  exact (G.hazard_unit _ _ _).1

theorem shifted_mean (G : Game S A) (T : Set S) (s : S) (x : Profile A)
    (z : S → I → ℝ) (d : I → ℝ) :
    G.earn s x (shifted T z d) = G.earn s x z + (1 - G.hazard T s x) • d := by
  ext i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hazard_state,prob,earn,earn,
    ← (G.trans s x).const 1,← Law.sub,← Law.mul_right,← Law.add]
  apply Law.cong
  intro t _
  simp only [shifted,Law.const]
  split <;> simp

theorem energy_le (G : Game S A) (T : Set S) (s : S) (x : Profile A)
    (z : S → I → ℝ) (d : I → ℝ) :
    G.energy T s x z ≤ G.amount T s x (fun o => shifted T z d o.2) (G.earn s x (shifted T z d)) := by
  unfold energy
  split
  next he =>
    rw [shifted_mean,he,sub_zero,one_smul,amount,Moment.mass]
    change _ ≤ G.hazard T s x + _
    rw [he,zero_add,variance,variance,G.outcome_state s x
      (fun t => Moment.sq (shifted T z d t - (G.earn s x z + d)))]
    apply Law.mono_pos
    intro t ht
    rw [hazard_state] at he
    simp only [shifted,if_neg (prob_zero he ht),add_sub_add_right_eq_sub,le_refl]
  exact mass_ge _ _ _ _

theorem inner_room (hv : v ∈ G.innerBox s η) (hη : 0 ≤ η) : G.Room s η v :=
  ⟨v,hv,by rw [dist_self]; positivity⟩

variable [∀ i, Nonempty (A i)] (H : G.Obstruction T η) (C : Smoothing I η)
include H

theorem Room.shift (h : G.Room s η v) {d : I → ℝ} (hd : ‖d‖ ≤ C.φ.rOut) :
    G.Inside s η (v+d) := by
  obtain ⟨y,hy,hv⟩ := h
  apply H.core_shift hy
  have hh := dist_triangle (v+d) v y
  rw [dist_eq_norm (v+d) v,add_sub_cancel_left] at hh
  linarith [C.room,H.pos]

omit [∀ i, Nonempty (A i)] in
theorem Funded.offer (h : G.Funded T η s x z) {d : I → ℝ} (hd : ‖d‖ ≤ C.φ.rOut) :
    G.Offer T η s x (fun o => shifted T z d o.2) (G.earn s x (shifted T z d))
      (G.scores s x z) := by
  have hp := G.hazard_unit T s x
  have hi (i) := abs_le.mp ((coordinate_norm d i).trans hd)
  refine ⟨?_,?_,?_,G.scores_avg s x z,h.small,?_,?_⟩
  · intro o ho
    change o.2 ∈ T at ho
    simp only [shifted,if_pos ho,h.final _ ho]
  · intro i; exact G.outcome_state s x (fun t => shifted T z d t i)
  · intro i b _
    rw [G.outcome_state _ _ (fun t => G.level t i),shifted_mean,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    have he := (test_iff.mp h.test) i b
    change G.compare s x G.level i b ≤ _
    have hm : -(η:ℝ) ≤ (1 - G.hazard T s x)*d i := by
      nlinarith [C.room,H.pos,mul_le_mul_of_nonneg_left (hi i).1 (sub_nonneg.mpr hp.2),
        mul_nonneg hp.1 C.φ.rOut_pos.le]
    linarith
  · intro i
    exact (h.second i).trans (mul_le_mul_of_nonneg_left (G.energy_le _ _ _ _ _) (by positivity))
  intro i b _
  rw [G.outcome_state _ _ (fun t => shifted T z d t i)]
  change G.earn s (force x i b) (shifted T z d) i ≤ _ + _ *
    (G.hazard T s (force x i b) + G.hazard T s x)
  rw [shifted_mean,shifted_mean,scores,compare]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hb := (G.hazard_unit T s (force x i b)).1
  have hlo : -η^3 ≤ d i := by linarith [(hi i).1,C.score,C.φ.rOut_pos]
  have hhi : d i ≤ η^3 := by linarith [(hi i).2,C.score,C.φ.rOut_pos]
  linarith only [mul_le_mul_of_nonneg_left hlo hb,mul_le_mul_of_nonneg_left hhi hp.1]

theorem Funded.transfer (h : G.Funded T η s x z) (hs : s ∉ T) :
    G.Transfer T C s (G.earn s x z) (G.trans s x) id z := by
  apply H.transfer (v := G.earn s x z) C hs (G.trans s x) id z (fun i => rfl)
  · intro t _ ht
    rw [h.final t ht]; exact level_within H.bounded.normal t
  intro d hd
  have hh := h.offer H C hd
  have hm : G.Inside s η (G.earn s x (shifted T z d)) := by
    rw [shifted_mean]
    apply h.parent.shift H C
    have hp := G.hazard_unit T s x
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.2)]
    exact (mul_le_of_le_one_left (norm_nonneg d) (sub_le_self _ hp.1)).trans hd
  have hl := hh.cost_play hs hm (fun o ho he => by
    obtain ⟨ha,ht⟩ := G.outcome_pos.mp ho
    change o.2 ∉ T at he
    simp only [shifted,if_neg he]
    exact (h.children o.2 (G.trans_pos.mpr ⟨o.1,ha,ht⟩) he).shift H C hd)
  simp only [id_eq,← hazard_state,← G.shifted_mean]
  apply hl.trans
  rw [← G.outcome_state]
  apply Law.mono
  intro o
  simp only [keep,ended,shifted]
  split <;> simp

end SG.Game
