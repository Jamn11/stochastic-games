import GameTheory.Law

open Finset
open scoped Classical
namespace SG

theorem finite_bound {J : Type} [Fintype J] (f : J → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j, f j ≤ D := by
  refine ⟨∑ j, |f j|,sum_nonneg (fun _ _ => abs_nonneg _), fun j => ?_⟩
  exact (le_abs_self _).trans (single_le_sum (fun k _ => abs_nonneg (f k)) (mem_univ j))

theorem small_positive {J : Type} [Fintype J] (f : J → ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ d : ℝ, 0 < d ∧ d ≤ M ∧ ∀ j, 0 < f j → d < f j := by
  by_cases h : Nonempty J
  · let g : J → ℝ := fun j => if 0 < f j then f j / 2 else M
    obtain ⟨j,_,hj⟩ := univ.exists_min_image g univ_nonempty
    refine ⟨min (g j) M,lt_min ?_ hM,min_le_right _ _,?_⟩
    · unfold g; split <;> linarith
    · intro k hk
      have hg := (min_le_left (g j) M).trans (hj k (mem_univ k))
      rw [show g k = f k/2 from if_pos hk] at hg
      linarith
  · exact ⟨M,hM,le_rfl,fun j => (h ⟨j⟩).elim⟩

open Set

theorem coordinate_dist {I : Type} [Fintype I] (y z : I → ℝ) (i : I) :
    |y i - z i| ≤ dist y z := by
  rw [← Real.dist_eq]
  exact (dist_pi_le_iff dist_nonneg).mp le_rfl i

theorem continuous_one_lip {X : Type} [MetricSpace X] (f : X → ℝ)
    (h : ∀ x y, f x - f y ≤ dist x y) : Continuous f := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_sub_le_iff]
  simpa only [NNReal.coe_one,one_mul,dist_comm y x] using And.intro (h x y) (h y x)

end SG

noncomputable section
namespace SG
variable {B : Type} [Fintype B] [Nonempty B]

def maximum (f : B → ℝ) : ℝ := univ.sup' univ_nonempty f

theorem maximum_attained (f : B → ℝ) : ∃ b, maximum f = f b := by
  obtain ⟨b,_,h⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨b,h⟩

theorem le_maximum (f : B → ℝ) (b : B) : f b ≤ maximum f :=
  le_sup' f (mem_univ _)

theorem maximum_le {f : B → ℝ} {x : ℝ} (h : ∀ b, f b ≤ x) : maximum f ≤ x := by
  obtain ⟨b,hb⟩ := maximum_attained f
  exact hb.trans_le (h b)

theorem continuous_maximum : Continuous (maximum (B := B)) := by
  apply continuous_one_lip
  intro x y
  obtain ⟨b,h⟩ := maximum_attained x
  linarith [le_maximum y b, (abs_le.mp (coordinate_dist x y b)).2]

theorem minimum_exists {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X → B → ℝ} (hf : ∀ b, Continuous fun x => f x b) :
    ∃ v : ℝ, (∃ x, ∀ b, f x b ≤ v) ∧ ∀ x, ∃ b, v ≤ f x b := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_maximum.comp (continuous_pi hf)).continuousOn
  refine ⟨maximum (f y),⟨y,le_maximum _⟩,fun x => ?_⟩
  obtain ⟨b,h⟩ := maximum_attained (f x)
  exact ⟨b,(show maximum (f y) ≤ maximum (f x) from hy (Set.mem_univ x)).trans_eq h⟩

end SG
