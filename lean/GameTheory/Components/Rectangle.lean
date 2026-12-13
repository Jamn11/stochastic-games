import GameTheory.Components.Box

/-! Absence of minimal joint exits forces a product of action sets.
The argument uses the relative clopen definition of components. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {i : I} {b : A i} {a : Joint A} {J : Finset I}

omit [Fintype I] in
theorem Extends.supported_force (h : Extends y x) (hb : 0 < (y i).val b) :
    Extends y (SG.force x i b) := by
  intro j c hc
  by_cases hj : j = i
  · subst j
    by_cases he : c = b
    · exact he ▸ hb
    simp [SG.force,Law.dirac_ne he] at hc
  exact h j c (by simpa only [SG.force,update_of_ne hj] using hc)

omit [Fintype I] in
theorem replace_force (x : Profile A) (a : Joint A) (i : I) (J : Finset I) :
    replaceAt x a (insert i J) = force (replaceAt x a J) i (a i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceAt,force]
  simp [replaceAt,force,hj,update_of_ne]

theorem replace_univ (x : Profile A) (a : Joint A) :
    replaceAt x a Finset.univ = point a := by funext i; simp [replaceAt,point]

namespace Game
variable [Fintype S] {G : Game S A} {s : S} {D : Set S} {C : Set (Joint A)}

theorem Stays.exit_of (hx : G.Stays D s x) (hy : ¬ G.Stays D s (replaceAt x a J)) :
    ∃ K ⊆ J, G.Exit D s x K a := by
  let F := J.powerset.filter (fun K => ¬ G.Stays D s (replaceAt x a K))
  obtain ⟨K,hK,hmin⟩ := F.exists_min_image Finset.card
    ⟨J,mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),hy⟩⟩
  have hh := mem_filter.mp hK
  have hKJ := mem_powerset.mp hh.1
  refine ⟨K,hKJ,?_,hh.2,?_⟩
  · by_contra! he
    apply hh.2
    rw [Finset.not_nonempty_iff_eq_empty.mp he,replace_empty]; exact hx
  intro B hb
  by_contra hn
  exact (Finset.card_lt_card hb).not_le (hmin B
    (mem_filter.mpr ⟨mem_powerset.mpr (hb.1.trans hKJ),hn⟩))

def NoJoint (G : Game S A) (D : Set S) (s : S) (x : Profile A) :=
  ∀ J a, G.Exit D s x J a → ∃ i, J = {i}

theorem NoJoint.combine (h : G.NoJoint D s x) (hx : G.Stays D s x)
    (ha : ∀ i ∈ J, G.Stays D s (force x i (a i))) :
    G.Stays D s (replaceAt x a J) := by
  by_contra hn
  obtain ⟨K,hK,he⟩ := hx.exit_of hn
  obtain ⟨j,rfl⟩ := h K a he
  exact he.leaves (by rw [replace_single]; exact ha j (hK (mem_singleton_self _)))

theorem NoJoint.extend (h : G.NoJoint D s x) (hy : G.Stays D s y)
    (he : Extends y x) (hb : G.Stays D s (force x i b)) : G.Stays D s (force y i b) := by
  apply stays_force_iff.mpr
  intro d hd
  apply stays_point.mp
  rw [← replace_univ x]
  apply h.combine (hy.sub he)
  intro j _
  by_cases hj : j = i
  · subst j; simpa using hb
  rw [update_of_ne hj]
  exact hy.sub (he.supported_force (joint_pos_iff.mp hd j))

theorem Cell.staying (h : G.Cell D s C) (hn : ∀ x, Fits C x → G.NoJoint D s x)
    (hx : Fits C x) (hb : b ∈ options C i) : G.Stays D s (SG.force x i b) := by
  obtain ⟨a,ha,rfl⟩ := hb
  have he : Part (G.Stays D s) (fun y => Fits C y ∧ G.Stays D s (SG.force y i (a i))) := by
    apply h.part.localize
    intro u hu
    filter_upwards [extends_near u] with y hy
    intro h'
    exact ⟨fun hw => hw.sub (hy.force _ _), (hn u hu.2).extend h'.1 hy⟩
  have hp := fits_point.mpr ha
  exact ((h.connected hx hp _ he).mpr ⟨hp,by
    rw [SG.force,point_update,update_eq_self]; exact h.stays hp⟩).2

theorem Cell.rect (h : G.Cell D s C) (hn : ∀ x, Fits C x → G.NoJoint D s x) :
    Rectangular C := by
  intro a ha
  obtain ⟨d,hd⟩ := h.nonempty
  have hf (J : Finset I) : Fits C (replaceAt (point d) a J) := by
    induction J using Finset.induction_on with
    | empty => simpa using fits_point.mpr hd
    | @insert i J hi ih =>
      rw [replace_force]
      exact h.force ih (h.staying hn ih (ha i))
  exact fits_point.mp (by rw [← replace_univ (point d)]; exact hf _)

theorem Cell.noJoint (h : G.Cell D s C) (hr : Rectangular C) (hx : Fits C x) :
    G.NoJoint D s x := by
  intro J a e
  by_contra hn
  apply e.leaves
  apply h.stays
  apply hr.fits
  intro j b hb
  by_cases hj : j ∈ J
  · have hs := e.minimal {j} (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hj,fun he => hn ⟨j,he.symm⟩⟩)
    rw [replace_single] at hs
    by_cases he : b = a j
    · exact he ▸ h.force_option hx hs
    simp [replaceAt,hj,Law.dirac_ne he] at hb
  exact hx.option (by simpa only [replaceAt,if_neg hj] using hb)

end Game
end SG
