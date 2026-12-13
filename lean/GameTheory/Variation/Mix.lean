import GameTheory.Prices.Promote

/-! A one-coordinate variation of a product profile. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {i : I} {r : ℝ} {B : Set (Joint A)} {F : Profile A → ℝ}

def mixLine (x y : Profile A) (r : ℝ) := blend x y (clamp r)

omit [Fintype I] [DecidableEq I] in
theorem mixLine_continuous (x y : Profile A) : Continuous (mixLine x y) :=
  blend_continuous continuous_const continuous_const clamp_continuous

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mixLine_zero (x y : Profile A) : mixLine x y 0 = x := by
  rw [mixLine,show clamp 0 = 0 from clamp_in 0,blend_zero]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mixLine_one (x y : Profile A) : mixLine x y 1 = y := by
  rw [mixLine,show clamp 1 = 1 from clamp_in 1,blend_one]

omit [Fintype I] [DecidableEq I] in
theorem mixLine_extends (x y : Profile A) (hr : r ∈ Ico (0:ℝ) 1) :
    Extends (mixLine x y r) x := by
  intro i b hb
  rw [mixLine,show clamp r = ⟨r,Ico_subset_Icc_self hr⟩ from clamp_in ⟨r,Ico_subset_Icc_self hr⟩]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr.2) hb) (mul_nonneg hr.1 ((y i).nn _))

omit [Fintype I] in
theorem update_rivals (he : ∀ j, j ≠ i → x j = y j) : update x i (y i) = y := by
  funext j
  by_cases hj : j = i
  · subst j; rw [update_self]
  rw [update_of_ne hj,he j hj]

omit [Fintype I] in
theorem Multi.rivals (h : Multi F) (he : ∀ j, j ≠ i → x j = y j) :
    F y = (y i).avg (fun b => F (force x i b)) :=
  (congrArg F (update_rivals he)).symm.trans (h x i (y i))

omit [Fintype I] in
theorem Multi.line (h : Multi F) (he : ∀ j, j ≠ i → x j = y j) (hr : r ∈ Icc (0:ℝ) 1) :
    F (mixLine x y r) = (1-r)*F x + r*F y := by
  have hh : mixLine x y r = update x i ((x i).mix (y i) r hr) := by
    rw [mixLine,show clamp r = ⟨r,hr⟩ from clamp_in ⟨r,hr⟩]
    funext j
    by_cases hj : j = i
    · subst j; rw [update_self]; rfl
    rw [update_of_ne hj]
    apply Subtype.ext
    funext b
    simp only [blend,Law.mix,he j hj]
    ring
  rw [hh,h.mix,update_eq_self,update_rivals he]

namespace Game
variable [Fintype S] {G : Game S A} {D : Set S} {s : S}

theorem trans_extends (G : Game S A) (s : S) (he : Extends y x) {t : S}
    (ht : 0 < (G.trans s x).val t) : 0 < (G.trans s y).val t := by
  obtain ⟨a,ha,h⟩ := G.trans_pos.mp ht
  exact G.trans_pos.mpr ⟨_,he.support ha,h⟩

theorem Cell.equiv (h : G.Cell D s B) (ht : Thin B) (hx : Fits B x) (hy : Fits B y)
    {b : A i} : G.Stays D s (SG.force x i b) ↔ G.Stays D s (SG.force y i b) := by
  have hr := ht.rect h.nonempty
  exact (h.force_iff hr hx).trans (h.force_iff hr hy).symm

end Game
end SG
