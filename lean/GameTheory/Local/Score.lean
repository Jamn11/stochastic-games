import GameTheory.Local.Agreement
import GameTheory.Local.Departure

/-! Bounds for the second moments at small independent substitutions.
Use E[Z²] ≤ max |Z| E[|Z|] and a bound on E[|Z|] by twice the
departure probability. This handles all substitution sizes at once. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} [Fintype S] {p : Law S} {D : Set S}

theorem Law.abs_center_le {f : S → ℝ} {v : ℝ} (hf : ∀ t, f t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hd : ∀ t ∈ D, f t = v) :
    |p.avg f - v| ≤ p.rate D := by
  rw [← p.const v,← Law.sub,_root_.abs_le,Law.rate]
  constructor
  · rw [← neg_one_mul,← Law.mul]
    apply p.mono
    intro t
    by_cases ht : t ∈ D
    · simp [ht,hd t ht]
    simp only [if_pos ht]
    linarith [(hf t).1,hv.2]
  apply p.mono
  intro t
  by_cases ht : t ∈ D
  · simp [ht,hd t ht]
  simp only [if_pos ht]
  linarith [(hf t).2,hv.1]

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {G : Game S A} {T : Set S} {s : S} {x : Profile A}
  {a : Joint A} {J : Finset I} {z : S → I → ℝ} {v : I → ℝ} {ε η : ℝ}

theorem score_second (G : Game S A) (s : S) (x : Profile A)
    (hd : ∀ t ∈ D, z t = v) (hz : ∀ t i, z t i ∈ Icc (0:ℝ) 1)
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) (he : 0 ≤ ε) (i : I)
    (hs : ∀ b, 0 < (x i).val b → |G.scores s x z i b| ≤ ε) :
    (x i).avg (fun b => (G.scores s x z i b)^2) ≤ 2*ε*G.leave D s x := by
  have hl (y : Profile A) : |G.earn s y z i - v i| ≤ G.leave D s y :=
    Law.abs_center_le (fun t => hz t i) (hv i) (fun t ht => congrFun (hd t ht) i)
  calc
    _ ≤ (x i).avg (fun b => ε*(G.leave D s (force x i b) + G.leave D s x)) := by
      apply Law.mono_pos
      intro b hb
      have hh : |G.scores s x z i b| ≤ G.leave D s (force x i b) + G.leave D s x := by
        rw [scores,compare]
        exact (abs_sub_le _ (v i) _).trans (add_le_add (hl _)
          ((abs_sub_comm _ _).trans_le (hl _)))
      rw [← sq_abs, sq (|G.scores s x z i b|)]
      exact mul_le_mul (hs _ hb) hh (abs_nonneg _) he
    _ = _ := by
      rw [Law.mul,Law.add,Law.const]
      unfold leave Law.rate
      rw [← trans_expand]
      ring

theorem score_zero {x : Profile A} (he : ∀ t, 0 < (G.trans s x).val t → z t = v)
    (i : I) {b : A i} (hb : 0 < (x i).val b) : G.scores s x z i b = 0 := by
  have hh (y : Profile A) (hy : ∀ t, 0 < (G.trans s y).val t → z t = v) :
      G.earn s y z i = v i := (Law.cong _ (g := fun _ => v i)
        (fun t ht => congrFun (hy _ ht) i)).trans (Law.const _ _)
  rw [scores,compare,hh x he,hh _ (fun t ht => he t (G.trans_force hb ht)),sub_self]

def Matches (G : Game S A) (s : S) (x : Profile A) (J : Finset I) (a : Joint A)
    (z : S → I → ℝ) (v : I → ℝ) :=
  ∀ i ∈ J, G.compare s x z i (a i) = v i

theorem Exit.small_scores (e : G.Exit D s x J a) (hd : ∀ t ∈ D, z t = v)
    (hm : G.Matches s x J a z v) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i b, 0 < (SG.pulse x a J r i).val b →
      |G.scores s (SG.pulse x a J r) z i b| ≤ ε := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  by_cases hh : 0 < (x i).val b ∨ i ∈ J ∧ b = a i
  · have ho : G.compare s x z i b = v i := by
      rcases hh with h|⟨h,rfl⟩
      · exact congrFun ((e.stays.force h).earn hd) i
      exact hm i h
    have hl := ((G.compare_limit s (pulse_zero x a J) (tendsto_const_nhds (x := z)) i b).sub
      (tendsto_pi_nhds.mp (G.earn_limit s (pulse_zero x a J) (tendsto_const_nhds (x := z))) i)).abs
    rw [ho,e.stays.earn hd,sub_self,abs_zero] at hl
    exact (hl.eventually (ge_mem_nhds he)).mono fun _ h _ => h
  exact Eventually.of_forall fun _ h => (hh (pulse_pos x a h)).elim

theorem Exit.test_near (e : G.Exit D s x J a) (hd : ∀ t ∈ D, z t = v)
    (ht : G.Test G.level s x v (η/2)) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), G.Test G.level s (SG.pulse x a J r)
      (G.earn s (SG.pulse x a J r) z) η := by
  simp only [test_iff]
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  have hh := tendsto_pi_nhds.mp (G.earn_limit s (pulse_zero x a J) (tendsto_const_nhds (x := z))) i
  rw [e.stays.earn hd] at hh
  exact (G.compare_limit s (pulse_zero x a J) (tendsto_const_nhds (x := G.level)) i b
    |>.eventually_lt (hh.add_const η) (by linarith [(test_iff.mp ht) i b])).mono
    (fun _ he => he.le)

end Game
end SG
