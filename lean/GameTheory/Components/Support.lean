import GameTheory.Index.Profile
import GameTheory.Local.Departure

/-! Support inclusions for product strategies, including the exact
condition for a pure tuple to survive a unilateral replacement. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y z : Profile A} {a b : Joint A} {C : Set (Joint A)} {i : I}

def Extends (y x : Profile A) := ∀ i b, 0 < (x i).val b → 0 < (y i).val b

def Fits (C : Set (Joint A)) (x : Profile A) := ∀ a, 0 < (joint x).val a → a ∈ C

def blend (x y : Profile A) (t : unitInterval) : Profile A :=
  fun i => (x i).mix (y i) t.val t.property

omit [Fintype I] [DecidableEq I] in
@[simp] theorem blend_zero (x y : Profile A) : blend x y 0 = x := by
  funext i; apply Subtype.ext; ext b; simp [blend,Law.mix]
omit [Fintype I] [DecidableEq I] in
@[simp] theorem blend_one (x y : Profile A) : blend x y 1 = y := by
  funext i; apply Subtype.ext; ext b; simp [blend,Law.mix]
omit [Fintype I] [DecidableEq I] in
theorem blend_continuous {Z : Type} [TopologicalSpace Z]
    {u v : Z → Profile A} {t : Z → unitInterval}
    (hu : Continuous u) (hv : Continuous v) (ht : Continuous t) :
    Continuous fun z => blend (u z) (v z) (t z) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  apply continuous_pi
  intro b
  have hc := continuous_subtype_val.comp ht
  exact ((continuous_const.sub hc).mul ((continuous_apply b).comp
    (continuous_subtype_val.comp ((continuous_apply i).comp hu)))).add
    (hc.mul ((continuous_apply b).comp (continuous_subtype_val.comp ((continuous_apply i).comp hv))))

omit [Fintype I] [DecidableEq I] in
theorem extends_near (x : Profile A) [Fintype I] : ∀ᶠ y in 𝓝 x, Extends y x := by
  unfold Extends
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  by_cases hb : 0 < (x i).val b
  · have hc : Continuous (fun y : Profile A => (y i).val b) :=
      (continuous_apply b).comp (continuous_subtype_val.comp (continuous_apply i))
    exact (hc.continuousAt.eventually (lt_mem_nhds hb)).mono fun _ hh _ => hh
  exact Eventually.of_forall fun _ h => (hb h).elim

omit [Fintype I] [DecidableEq I] in
theorem Extends.trans (h : Extends z y) (h' : Extends y x) : Extends z x :=
  fun i b hb => h _ _ (h' i b hb)

omit [Fintype I] [DecidableEq I] in
theorem Extends.blend (h : Extends z x) (h' : Extends z y) (t : unitInterval) :
    Extends z (SG.blend x y t) := by
  intro i b hb
  by_contra hn
  have hx := le_antisymm (not_lt.mp (fun h₁ => hn (h i b h₁))) ((x i).nn b)
  have hy := le_antisymm (not_lt.mp (fun h₁ => hn (h' i b h₁))) ((y i).nn b)
  simp [SG.blend,Law.mix,hx,hy] at hb

omit [Fintype I] [DecidableEq I] in
theorem extends_self (x : Profile A) : Extends x x := fun _ _ h => h

theorem Extends.support (h : Extends y x) (ha : 0 < (joint x).val a) :
    0 < (joint y).val a := joint_pos_iff.mpr fun i => h i _ (joint_pos_iff.mp ha i)

theorem extend_point (ha : 0 < (joint x).val a) : Extends x (point a) := by
  intro i b hb
  by_cases he : b = a i
  · rw [he]; exact joint_pos_iff.mp ha i
  simp [point,Law.dirac_ne he] at hb

omit [Fintype I] in
theorem Extends.force (h : Extends y x) (i : I) (b : A i) :
    Extends (SG.force y i b) (SG.force x i b) := by
  intro j c hc
  by_cases he : j = i
  · subst j; simpa only [SG.force,update_self] using hc
  simp only [SG.force,update_of_ne he] at hc ⊢
  exact h j c hc

theorem Fits.sub (h : Fits C y) (he : Extends y x) : Fits C x :=
  fun _ ha => h _ (he.support ha)

theorem Fits.mono {D : Set (Joint A)} (h : Fits C x) (hc : C ⊆ D) : Fits D x :=
  fun _ ha => hc (h _ ha)

theorem fits_point : Fits C (point a) ↔ a ∈ C := by
  constructor
  · exact fun h => h a (by simp)
  intro h b hb
  by_cases he : b = a
  · exact he ▸ h
  simp [Law.dirac_ne he] at hb

theorem fits_closed (C : Set (Joint A)) : IsClosed {x | Fits C x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [extends_near x] with y hy
  exact fun he => hx (Fits.sub he hy)

theorem joint_force_pos (ha : 0 < (joint x).val a) (i : I) (b : A i) :
    0 < (joint (force x i b)).val (update a i b) := by
  apply joint_pos_iff.mpr
  intro j
  by_cases hj : j = i
  · subst j; simp [force]
  simpa only [force,update_of_ne hj] using joint_pos_iff.mp ha j

theorem supported_action {b : A i} (hb : 0 < (x i).val b) :
    ∃ a, 0 < (joint x).val a ∧ a i = b := by
  obtain ⟨a,ha⟩ := (joint (force x i b)).exists_pos
  have he := joint_dirac _ _ _ ha
  exact ⟨a,joint_pos_of_supported ha (he.symm ▸ hb),he⟩

namespace Game
variable [Fintype S] {G : Game S A} {D : Set S} {s : S}

def Pure (G : Game S A) (D : Set S) (s : S) (a : Joint A) :=
  ∀ t, 0 < (G.q s a).val t → t ∈ D

theorem stays_point : G.Stays D s (point a) ↔ G.Pure D s a := by
  constructor
  · intro h; exact h a (by simp)
  intro h b hb
  by_cases he : b = a
  · subst b; exact h
  simp [Law.dirac_ne he] at hb

theorem Stays.sub (h : G.Stays D s y) (he : Extends y x) : G.Stays D s x :=
  fun _ ha => h _ (he.support ha)

theorem stays_closed (G : Game S A) (D : Set S) (s : S) :
    IsClosed {x | G.Stays D s x} := fits_closed {a | G.Pure D s a}

theorem stays_force_iff {b : A i} : G.Stays D s (force x i b) ↔
    ∀ a, 0 < (joint x).val a → G.Pure D s (update a i b) := by
  refine ⟨fun h a ha => h _ (joint_force_pos ha i b),?_⟩
  intro h a ha
  obtain ⟨c,hc⟩ := (x i).exists_pos
  have he := joint_force_pos ha i c
  have hh : 0 < (joint x).val (update a i c) := by
    apply joint_pos_of_supported (u := Law.dirac c) (i := i)
    · simpa only [force,update_idem] using he
    simpa using hc
  have hx := h _ hh
  rw [update_idem,← joint_dirac _ _ _ ha,update_eq_self] at hx
  exact hx

end Game
end SG
