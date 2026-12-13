import GameTheory.Punishment.Polynomial

/-! Elimination for a finite chain with a positive terminal weight at
each state. All the resulting weights are nonnegative polynomials in
the original parameters. The same formula handles exact equations and
supersolutions. -/
noncomputable section
open Finset
open scoped Classical
namespace SG

structure Chain (S J : Type) where
  final : S → Bundle J
  rate : S → S → Bundle J

namespace Chain
variable {S J : Type} [Fintype S] [Fintype J] (Q : Chain S J) (w : J → ℝ)

def residual (v : S → ℝ) (s : S) :=
  (Q.final s).mass w * v s - (Q.final s).paid w +
    ∑ t, (Q.rate s t).mass w * (v s - v t)

def pivot (j : S) := (Q.final j).plus
  (Bundle.total fun t => if t = j then Bundle.zero J else Q.rate j t)

def eliminate (j : S) : Chain S J where
  final s := ((Q.pivot j).times (Q.final s)).plus ((Q.rate s j).times (Q.final j))
  rate s t := if t = j then Bundle.zero J else
    ((Q.pivot j).times (Q.rate s t)).plus ((Q.rate s j).times (Q.rate j t))

theorem pivot_mass (j : S) :
    (Q.pivot j).mass w = (Q.final j).mass w + ∑ t ∈ univ.erase j, (Q.rate j t).mass w := by
  simp only [pivot,Bundle.plus_mass,Bundle.total_mass]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ j)]
  simp only [ite_true,Bundle.zero_mass,zero_add]
  apply sum_congr rfl
  intro t ht
  rw [if_neg (mem_erase.mp ht).1]

theorem pivot_pos (hw : ∀ j, 0 ≤ w j) (hP : ∀ s, 0 < (Q.final s).mass w)
    (j : S) : 0 < (Q.pivot j).mass w := by
  rw [pivot_mass]
  exact add_pos_of_pos_of_nonneg (hP _) (sum_nonneg fun t _ => (Q.rate _ _).mass_nn w hw)

theorem eliminate_pos (hw : ∀ j, 0 ≤ w j) (hP : ∀ s, 0 < (Q.final s).mass w)
    (j s : S) : 0 < ((Q.eliminate j).final s).mass w := by
  simp only [eliminate,Bundle.plus_mass,Bundle.times_mass]
  exact add_pos_of_pos_of_nonneg (mul_pos (Q.pivot_pos w hw hP _) (hP _))
    (mul_nonneg ((Q.rate _ _).mass_nn w hw) (hP _).le)

theorem eliminate_residual (j : S) (v : S → ℝ) (s : S) :
    (Q.eliminate j).residual w v s =
      (Q.pivot j).mass w * Q.residual w v s + (Q.rate s j).mass w * Q.residual w v j := by
  let P := (Q.pivot j).mass w
  let a := fun t => (Q.rate s t).mass w
  let b := fun t => (Q.rate j t).mass w
  have h : ∑ t, ((Q.eliminate j).rate s t).mass w * (v s - v t) =
      P * (∑ t ∈ univ.erase j, a t * (v s - v t)) +
      a j * (∑ t ∈ univ.erase j, b t * (v j - v t)) +
      a j * (v s - v j) * ∑ t ∈ univ.erase j, b t := by
    rw [← add_sum_erase _ _ (mem_univ j)]
    have hzero : ((Q.eliminate j).rate s j).mass w = 0 := by simp [eliminate]
    rw [hzero,zero_mul,zero_add,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    simp only [eliminate,if_neg (mem_erase.mp ht).1,Bundle.plus_mass,Bundle.times_mass,P,a,b]
    ring
  have hs : Q.residual w v s = (Q.final s).mass w * v s - (Q.final s).paid w +
      (a j * (v s - v j) + ∑ t ∈ univ.erase j, a t * (v s - v t)) := by
    unfold residual
    rw [← add_sum_erase _ _ (mem_univ j)]
  have hj : Q.residual w v j = (Q.final j).mass w * v j - (Q.final j).paid w +
      ∑ t ∈ univ.erase j, b t * (v j - v t) := by
    unfold residual
    rw [← add_sum_erase _ _ (mem_univ j),sub_self,mul_zero,zero_add]
  rw [hs,hj,residual,h]
  simp only [eliminate,Bundle.plus_mass,Bundle.times_mass,Bundle.plus_paid,Bundle.times_paid,
    P,a,b,pivot_mass]
  ring

/-- Eliminate every column in a specified finite set. The resulting
chain works simultaneously at all choices of parameters. -/
theorem reduce (D : Finset S) :
    ∃ H : Chain S J, (∀ s, ∀ t ∈ D, ∀ w, (H.rate s t).mass w = 0) ∧
      ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ s, 0 < (Q.final s).mass w) →
        (∀ s, 0 < (H.final s).mass w) ∧
        ∀ v : S → ℝ, ((∀ s, 0 ≤ Q.residual w v s) → ∀ s, 0 ≤ H.residual w v s) ∧
          ((∀ s, Q.residual w v s = 0) → ∀ s, H.residual w v s = 0) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨Q,fun _ _ ht => by simp at ht,
      fun _ _ h => ⟨h,fun _ => ⟨id,id⟩⟩⟩
  | @insert j D _ ih =>
    obtain ⟨H,h₀,hH⟩ := ih
    refine ⟨H.eliminate j,?_,fun w hw hP => ?_⟩
    · intro s t ht w
      by_cases h : t = j
      · simp [eliminate,h]
      have hD := (mem_insert.mp ht).resolve_left h
      simp only [eliminate,if_neg h,Bundle.plus_mass,Bundle.times_mass,
        h₀ s t hD w,h₀ j t hD w,mul_zero,add_zero]
    obtain ⟨hf,hr⟩ := hH w hw hP
    refine ⟨H.eliminate_pos w hw hf j,fun v => ⟨fun h s => ?_,fun h s => ?_⟩⟩
    · rw [eliminate_residual]
      exact add_nonneg (mul_nonneg (H.pivot_pos w hw hf j).le ((hr v).1 h s))
        (mul_nonneg ((H.rate s j).mass_nn w hw) ((hr v).1 h j))
    · rw [eliminate_residual,(hr v).2 h s,(hr v).2 h j,mul_zero,mul_zero,add_zero]

theorem formula :
    ∃ P : S → Bundle J, ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ s, 0 < (Q.final s).mass w) →
      (∀ s, 0 < (P s).mass w) ∧
      ∀ v : S → ℝ, ((∀ s, 0 ≤ Q.residual w v s) → ∀ s, (P s).ratio w ≤ v s) ∧
        ((∀ s, Q.residual w v s = 0) → ∀ s, (P s).ratio w = v s) := by
  obtain ⟨H,h₀,hH⟩ := Q.reduce univ
  refine ⟨H.final,fun w hw hP => ?_⟩
  obtain ⟨hp,hr⟩ := hH w hw hP
  have h (v : S → ℝ) (s : S) : H.residual w v s =
      (H.final s).mass w * v s - (H.final s).paid w := by
    simp only [residual,fun t => h₀ s t (mem_univ t) w,zero_mul,sum_const_zero,add_zero]
  refine ⟨hp,fun v => ⟨fun hv s => ?_,fun hv s => ?_⟩⟩
  · apply (div_le_iff₀ (hp s)).mpr
    linarith [h v s,(hr v).1 hv s]
  · apply (div_eq_iff (hp s).ne').mpr
    linarith [h v s,(hr v).2 hv s]

end Chain
end SG
