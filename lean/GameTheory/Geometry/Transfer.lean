import GameTheory.Geometry.Smoothing

/-! Strictness and equality conditions for smooth cost transfers. -/
noncomputable section
open Set Finset Function Filter Topology
open scoped Classical
namespace SG
variable {I B S : Type} [Fintype I] [Fintype B]

theorem Law.eq_upper {p : Law B} {f : B → ℝ} {w : ℝ}
    (hu : ∀ a, 0 < p.val a → f a ≤ w) (hl : w ≤ p.avg f)
    {a : B} (ha : 0 < p.val a) : f a = w := by
  refine le_antisymm (hu a ha) (le_of_not_gt fun h => ?_)
  have h' : p.avg f < p.avg (fun _ => w) := by
    apply Finset.sum_lt_sum
    · intro b _
      rcases (p.nn b).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hu b he) he.le
    · exact ⟨a,mem_univ _,mul_lt_mul_of_pos_left h ha⟩
  exact hl.not_lt (h'.trans_eq (p.const w))

namespace Moment
theorem sq_zero {z v : I → ℝ} (h : sq (z-v) ≤ 0) : z = v := by
  funext i
  have hi : (z i - v i)^2 ≤ 0 :=
    (single_le_sum (f := fun j => ((z-v) j)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans h
  exact sub_eq_zero.mp (by nlinarith [sq_nonneg (z i-v i)])

theorem prob_eq {p : Law B} {F : B → Prop} (h : ∀ a, 0 < p.val a → ¬ F a) :
    prob p F = 0 := by
  rw [prob,← p.const 0]
  apply p.cong
  intro a ha
  simp [h a ha]

theorem prob_zero {p : Law B} {F : B → Prop} (h : prob p F = 0)
    {a : B} (ha : 0 < p.val a) : ¬ F a := by
  intro hf
  have hp : 0 < prob p F := p.pos_term (f := fun b => if F b then 1 else 0)
    (by intro b; dsimp only; split <;> simp) ha (by simp [hf])
  exact h.not_gt hp

end Moment
open Moment
namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I] [Fintype S]
  {G : Game S A} {T : Set S} {η : ℝ} {s t : S} {v : I → ℝ}

def charge (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (v : I → ℝ) :=
  if s ∈ T then -(η^2/2) else G.W T C s v

def Transfer (G : Game S A) (T : Set S) (C : Smoothing I η)
    (s : S) (v : I → ℝ) (p : Law B) (t : B → S) (z : B → I → ℝ) :=
  G.W T C s v ≤ p.avg (fun a => G.charge T C (t a) (z a) - C.β/2 * Moment.sq (z a - v))

variable {C : Smoothing I η} {p : Law B} {u : B → S} {z : B → I → ℝ} {w : ℝ}

theorem Transfer.bound (h : G.Transfer T C s v p u z) :
    G.W T C s v ≤ p.avg (fun a => G.charge T C (u a) (z a)) := by
  apply LE.le.trans h
  exact p.mono (fun a => sub_le_self _ (mul_nonneg (half_pos C.pos).le (sq_nn _)))

theorem charge_le (hη : 0 < η) (hw : -(η^2/8) ≤ w)
    (hz : s ∉ T → G.W T C s v ≤ w) : G.charge T C s v ≤ w := by
  unfold charge
  split
  · linarith [sq_pos_of_pos hη]
  next h => exact hz h

theorem Transfer.upper (h : G.Transfer T C s v p u z) (hη : 0 < η)
    (hw : -(η^2/8) ≤ w) (hz : ∀ a, 0 < p.val a → u a ∉ T → G.W T C (u a) (z a) ≤ w) :
    G.W T C s v ≤ w :=
  h.bound.trans (p.upper_pos fun a ha => charge_le hη hw (hz a ha))

theorem Transfer.rigid (h : G.Transfer T C s v p u z) (hη : 0 < η)
    (hw : -(η^2/8) ≤ w) (hz : ∀ a, 0 < p.val a → u a ∉ T → G.W T C (u a) (z a) ≤ w)
    (hs : w ≤ G.W T C s v) {a : B} (ha : 0 < p.val a) :
    u a ∉ T ∧ z a = v ∧ G.W T C (u a) (z a) = w := by
  have hh := Law.eq_upper (fun b hb => (sub_le_self _ (mul_nonneg (half_pos C.pos).le
    (sq_nn _))).trans (charge_le hη hw (hz b hb))) (hs.trans h) ha
  have hl := charge_le hη hw (hz a ha)
  have he := mul_nonneg (half_pos C.pos).le (sq_nn (z a - v))
  have hd : G.charge T C (u a) (z a) = w := by linarith
  have hn : u a ∉ T := by
    intro ht
    rw [charge,if_pos ht] at hd
    nlinarith [sq_pos_of_pos hη]
  refine ⟨hn,sq_zero (le_of_mul_le_mul_left ?_ (half_pos C.pos)),?_⟩
  · linarith
  simpa only [charge,if_neg hn] using hd

namespace Obstruction
variable [∀ i, Nonempty (A i)] (H : G.Obstruction T η) (C : Smoothing I η)
include H

theorem transfer (hs : s ∉ T) (p : Law B) (u : B → S) (z : B → I → ℝ)
    (hm : Mean p z v) (ht : ∀ a, 0 < p.val a → u a ∈ T → ∀ i, z a i ∈ Icc (0:ℝ) 1)
    (hc : ∀ y : I → ℝ, ‖y‖ ≤ C.φ.rOut →
      G.cost T η s (v + (1 - prob p (fun a => u a ∈ T)) • y) ≤
        p.avg (keep (fun a => u a ∈ T) fun a => G.cost T η (u a) (z a + y))) :
    G.Transfer T C s v p u z := by
  have hh := H.smooth_node C hs p (fun a => u a ∈ T) u z hm ht hc
  unfold Transfer
  rw [Law.sub,Law.mul]
  refine hh.trans_eq (congrArg (fun x => x - C.β/2 * variance p z v) ?_)
  rw [prob,← Law.mul,← Law.sub]
  apply p.cong
  intro a _
  unfold keep charge
  split <;> ring

theorem inner_level (s : S) : G.level s ∈ G.innerBox s η :=
  ⟨fun _ => sub_le_self _ (by linarith [H.pos]),
    fun i => ((H.bounded.level s i).2.trans (by norm_num : (3:ℝ)/4 ≤ 7/8))⟩

omit [∀ i, Nonempty (A i)] H in
theorem inner_floor (hv : v ∈ G.innerBox s η) (i : I) : G.level s i ≤ v i + η/8 := by
  have hi : G.level s i - η/8 ≤ v i := hv.1 i
  linarith

theorem shift_inside (hv : v ∈ G.innerBox s η) {y : I → ℝ}
    (hy : ‖y‖ ≤ C.φ.rOut) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    G.Inside s η (v + a • y) := by
  apply H.core_shift hv
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans (by linarith [H.pos,C.room])

end Obstruction
end Game
end SG
