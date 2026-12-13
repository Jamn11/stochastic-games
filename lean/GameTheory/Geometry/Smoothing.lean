import GameTheory.Geometry.Kernel
import GameTheory.Alternative.Induction

/-! Smoothing the Lipschitz cost. A common kernel works simultaneously
at all live states. The variance term includes the terminal children. -/
noncomputable section
open Set Finset Function Filter Topology
open scoped Classical
namespace SG
variable {I B S : Type} [Fintype I] [Fintype B]

namespace Moment
def linear (b x : I → ℝ) := ∑ i, b i * x i
def penalty (β : ℝ) (b x : I → ℝ) := β/2 * sq x + linear b x

theorem avg_linear {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v) (b : I → ℝ) :
    p.avg (fun a => linear b (z a)) = linear b v := by
  unfold linear
  rw [Law.sum _ _ (fun i a => b i * z a i)]
  simp only [Law.mul,h _]

theorem avg_penalty {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v)
    (β : ℝ) (b : I → ℝ) :
    p.avg (fun a => penalty β b (z a)) = penalty β b v + β/2 * variance p z v := by
  unfold penalty
  rw [Law.add,Law.mul,avg_linear h,variance_id h]
  ring

theorem penalty_regular (β : ℝ) (b : I → ℝ) : ContDiff ℝ 2 (penalty β b) := by
  unfold penalty sq linear
  apply ContDiff.add
  · exact contDiff_const.mul (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2)
  · exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)

theorem keep_cost {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v)
    (F : B → Prop) (u : B → ℝ) {β δ : ℝ} {b : I → ℝ}
    (ht : ∀ a, 0 < p.val a → F a → penalty β b (z a) ≤ δ/8) :
    p.avg (keep F u) + penalty β b v - δ + (7*δ/8)*prob p F + β/2*variance p z v ≤
      p.avg (keep F fun a => u a + penalty β b (z a) - δ) := by
  calc
    _ = p.avg (fun a => keep F u a + penalty β b (z a) - δ +
        (7*δ/8)*(if F a then 1 else 0)) := by
      rw [Law.add,Law.sub,Law.add,Law.const,avg_penalty h,Law.mul,prob]
      ring
    _ ≤ _ := by
      apply Law.mono_pos
      intro a ha
      unfold keep
      split
      next he => linarith [ht a ha he]
      · simp

end Moment
open Moment

structure Smoothing (I : Type) [Fintype I] (η : ℝ) where
  φ : Kernel I
  β : ℝ
  b : I → ℝ
  pos : 0 < β
  radius : φ.rOut ≤ η^2/8
  score : φ.rOut ≤ η^3/4
  room : φ.rOut ≤ η/16
  small : ∀ x, (∀ i, x i ∈ Icc (0:ℝ) 1) → |penalty β b x| ≤ η^2/8

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I] [Fintype S]
  {G : Game S A} {T : Set S} {η : ℝ} {s : S} {v : I → ℝ}

def innerBox (G : Game S A) (s : S) (η : ℝ) :=
  Icc (fun i => G.level s i - η/8) (fun _ => (7:ℝ)/8)

def W (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (y : I → ℝ) :=
  C.φ.smooth (G.cost T η s) y + penalty C.β C.b y - η^2

variable [∀ i, Nonempty (A i)]
namespace Obstruction
variable (H : G.Obstruction T η) (C : Smoothing I η)
include H

theorem continuous (s : S) : Continuous (G.cost T η s) := by
  by_cases hs : s ∉ T
  · exact cost_continuous H.bounded.normal hs H.pos.le
  have hc : ∀ x, G.costs T η s x = ∅ := by
    intro x
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro _ ⟨_,_,ht,_⟩
    exact hs ht.live
  unfold cost
  simp only [hc]
  exact continuous_const

theorem regular (s : S) : ContDiff ℝ 2 (G.W T C s) :=
  ((C.φ.regular (H.continuous s)).add (penalty_regular _ _)).sub contDiff_const

theorem core_shift (hv : v ∈ G.innerBox s η) {y : I → ℝ} (h : dist y v ≤ η/2) :
    G.Inside s η y := by
  have hm (i : I) : G.level s i - η ≤ y i ∧ y i ≤ 1 ∧ 0 ≤ y i := by
    have h₁ : G.level s i - η/8 ≤ v i := hv.1 i
    have h₂ : v i ≤ 7/8 := hv.2 i
    have hg := abs_le.mp ((coordinate_dist y v i).trans h)
    have hl := (H.bounded.level s i).1
    refine ⟨?_,?_,?_⟩ <;> linarith [H.small,H.pos]
  exact ⟨⟨fun i => (hm i).1,fun i => (hm i).2.1⟩,fun i => ⟨(hm i).2.2,(hm i).2.1⟩⟩

theorem core_inside (hv : v ∈ G.innerBox s η) : G.Inside s η v :=
  H.core_shift hv (by rw [dist_self]; exact (half_pos H.pos).le)

theorem lower (hs : s ∉ T) (hv : v ∈ G.innerBox s η) :
    -(η^2/8) ≤ G.W T C s v := by
  have hc : η^2 ≤ C.φ.smooth (G.cost T η s) v := by
    rw [← C.φ.const (η^2)]
    apply C.φ.mono continuous_const ((H.continuous s).comp (continuous_const.add continuous_id))
    intro y hy
    apply H.gap s hs _ (H.core_shift hv _)
    rw [dist_eq_norm,add_sub_cancel_left,id_eq]
    linarith [C.room,H.pos]
  unfold W
  linarith [(abs_le.mp (C.small v (H.core_inside hv).2)).1]

theorem smooth_node (hs : s ∉ T) (p : Law B) (F : B → Prop)
    (t : B → S) (z : B → I → ℝ) (hm : Mean p z v)
    (ht : ∀ a, 0 < p.val a → F a → ∀ i, z a i ∈ Icc (0:ℝ) 1)
    (hc : ∀ y : I → ℝ, ‖y‖ ≤ C.φ.rOut →
      G.cost T η s (v + (1 - prob p F) • y) ≤
        p.avg (keep F fun a => G.cost T η (t a) (z a + y))) :
    G.W T C s v ≤ p.avg (keep F fun a => G.W T C (t a) (z a)) -
      η^2/2 * prob p F - C.β/2 * variance p z v := by
  let u := fun (a : B) (y : I → ℝ) => keep F (fun k => G.cost T η (t k) (z k+y)) a
  have hu (a) : Continuous (u a) := by
    unfold u keep
    by_cases h : F a
    · simp only [if_pos h]; exact continuous_const
    simp only [if_neg h]
    exact (H.continuous (t a)).comp (continuous_const.add continuous_id)
  have hh : Continuous (fun y => p.avg (fun a => u a y)) := by
    unfold Law.avg
    exact continuous_finset_sum _ fun a _ => continuous_const.mul (hu a)
  have h₀ := (prob_unit p F).1
  have he : C.φ.smooth (G.cost T η s) v ≤
      C.φ.avg (fun y => p.avg (fun a => u a y) + η^2/8 * prob p F) := by
    apply C.φ.mono ((H.continuous s).comp (continuous_const.add continuous_id))
      (hh.add continuous_const)
    intro y hy
    apply le_trans (b := G.cost T η s (v + (1 - prob p F) • y) + η^2/8*prob p F)
    · rw [← sub_le_iff_le_add']
      apply (cost_lip H.bounded.normal hs H.pos.le _ _).trans
      rw [dist_add_left,dist_eq_norm,id_eq,sub_smul,one_smul,sub_sub_cancel,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg h₀,mul_comm]
      exact mul_le_mul_of_nonneg_right (hy.trans C.radius) h₀
    exact add_le_add (hc y hy) le_rfl
  rw [C.φ.add hh continuous_const,C.φ.const,C.φ.exchange p hu] at he
  have heu : (fun a => C.φ.avg (u a)) =
      keep F (fun a => C.φ.smooth (G.cost T η (t a)) (z a)) := by
    funext a
    by_cases h : F a <;> simp only [u,keep,h,if_true,if_false,Kernel.const,Kernel.smooth]
  rw [heu] at he
  have hl := keep_cost (δ := η^2) (β := C.β) (b := C.b) hm F
    (fun a => C.φ.smooth (G.cost T η (t a)) (z a))
    (fun a ha h => (abs_le.mp (C.small _ (ht a ha h))).2)
  unfold W
  linarith only [he,hl,mul_nonneg (sq_nonneg η) h₀]

end Obstruction
end Game
end SG
