import GameTheory.Geometry.Generic

/-! Choose the quantitative constants and a single linear coefficient
for all states. Each fixed coordinate may independently take an upper
endpoint or the lower endpoint of any state, covering all intersections. -/
noncomputable section
open Set Finset Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} [Fintype I] {η : ℝ}

theorem Smoothing.small_penalty {β : ℝ} (hb : 0 < β)
    (hβ : β * (Fintype.card I + 1 : ℝ) ≤ η^2 / 16) {b : I → ℝ} (h : ‖b‖ ≤ β)
    (x : I → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    |Moment.penalty β b x| ≤ η^2/8 := by
  have hl : |Moment.linear b x| ≤ (Fintype.card I:ℝ)*β := by
    unfold Moment.linear
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : I, β := by
        apply sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (hx i).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hx i).2).trans
          ((coordinate_norm b i).trans h)
      _ = _ := by simp
  unfold Moment.penalty
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg (half_pos hb).le (Moment.sq_nn x))]
  nlinarith [mul_le_mul_of_nonneg_left (Moment.sq_unit hx) hb.le,mul_nonneg
    (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _) hb.le]

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I] [Fintype S]
  {G : Game S A} {T : Set S}

def endpoints (G : Game S A) (η : ℝ) (a : I → Option S) (i : I) : ℝ :=
  match a i with
  | none => 7/8
  | some t => G.level t i - η/8

def Generic (G : Game S A) (T : Set S) (C : Smoothing I η) :=
  Tilt.Generic (G.W T C) (G.endpoints η)

theorem Obstruction.choose [∀ i, Nonempty (A i)] (H : G.Obstruction T η) :
    ∃ C : Smoothing I η, G.Generic T C := by
  let r := min (min (η^2/8) (η^3/4)) (η/16)
  have hp := H.pos
  have hr : 0 < r := by unfold r; positivity
  let φ : Kernel I := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let β := η^2/16 / (Fintype.card I+1:ℝ)
  have hb : 0 < β := by unfold β; positivity
  have hβ : β * (Fintype.card I + 1 : ℝ) ≤ η^2 / 16 := by
    unfold β; rw [div_mul_cancel₀ _ (by positivity)]
  let F := fun s x => φ.smooth (G.cost T η s) x + β/2 * Moment.sq x - η^2
  have hh (s) : ContDiff ℝ 2 (F s) := by
    have hsq : ContDiff ℝ 2 (Moment.sq (I := I)) :=
      ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
    exact ((φ.regular (H.continuous s)).add (contDiff_const.mul hsq)).sub contDiff_const
  obtain ⟨b,h,hh'⟩ := Tilt.choose_tilt F hh (G.endpoints η) hb
  let C : Smoothing I η := ⟨φ,β,b,hb,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _,
    Smoothing.small_penalty hb hβ h.le⟩
  refine ⟨C,?_⟩
  have he : G.W T C = fun s => Tilt.adjust (F s) b := by
    ext s x
    simp only [W,C,F,Tilt.adjust,Moment.penalty]
    ring
  rw [Generic,he]
  exact hh'

end Game
end SG
