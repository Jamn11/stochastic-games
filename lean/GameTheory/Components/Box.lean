import GameTheory.Components.Cell

/-! Rectangular components and restrictions with at most one controller. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {C K : Set (Joint A)} {x y : Profile A} {a c : Joint A} {i : I} {b : A i}

def options (C : Set (Joint A)) (i : I) : Set (A i) := {b | ∃ a ∈ C, a i = b}

def Rectangular (C : Set (Joint A)) := ∀ a, (∀ i, a i ∈ options C i) → a ∈ C

def Controller (C : Set (Joint A)) (i : I) := ∃ a ∈ C, ∃ b ∈ C, a i ≠ b i

def Thin (C : Set (Joint A)) := ∀ i j, Controller C i → Controller C j → i = j

theorem Fits.option (hx : Fits C x) (hb : 0 < (x i).val b) : b ∈ options C i := by
  obtain ⟨a,ha,he⟩ := supported_action hb
  exact ⟨a,hx _ ha,he⟩

theorem Rectangular.fits (h : Rectangular C) (hx : ∀ i b, 0 < (x i).val b → b ∈ options C i) :
    Fits C x := fun a ha => h a fun i => hx i _ (joint_pos_iff.mp ha i)

theorem Rectangular.force (h : Rectangular C) (hx : Fits C x) (hb : b ∈ options C i) :
    Fits C (SG.force x i b) := by
  apply h.fits
  intro j d hd
  by_cases hj : j = i
  · subst j
    by_cases he : d = b
    · exact he ▸ hb
    simp [SG.force,Law.dirac_ne he] at hd
  exact hx.option (by simpa only [SG.force,update_of_ne hj] using hd)

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem Thin.sub (h : Thin C) (hk : K ⊆ C) : Thin K := by
  have hm {i} : Controller K i → Controller C i :=
    fun ⟨a,ha,c,hc,he⟩ => ⟨a,hk ha,c,hk hc,he⟩
  exact fun _ _ hi hj => h _ _ (hm hi) (hm hj)

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem Thin.fixed (h : Thin C) (hi : Controller C i) (ha : a ∈ C)
    (hc : c ∈ C) {j : I} (hj : j ≠ i) : a j = c j := by
  by_contra he
  exact hj (h j i ⟨a,ha,c,hc,he⟩ hi)

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem Thin.rect (h : Thin C) (hne : C.Nonempty) : Rectangular C := by
  obtain ⟨a,ha⟩ := hne
  intro c hc
  by_cases he : c = a
  · exact he ▸ ha
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  obtain ⟨d,hd,hdi⟩ := hc i
  have hu : Controller C i := ⟨d,hd,a,ha,hdi.symm ▸ hi⟩
  suffices c = d from this ▸ hd
  funext j
  by_cases hj : j = i
  · subst j; exact hdi.symm
  obtain ⟨b,hb,hbj⟩ := hc j
  exact hbj.symm.trans (h.fixed hu hb hd hj)

theorem fixed_action (hi : ¬Controller C i) (hx : Fits C x) (ha : a ∈ C) :
    x i = Law.dirac (a i) := by
  apply Law.eq_dirac_of_support
  intro b hb
  obtain ⟨d,hd,rfl⟩ := hx.option hb
  exact by_contra fun he => hi ⟨d,hd,a,ha,he⟩

theorem fixed_rivals (h : Thin C) (hi : Controller C i) (hx : Fits C x) (hy : Fits C y)
    (j : I) (hj : j ≠ i) : x j = y j := by
  obtain ⟨a,ha⟩ := (joint x).exists_pos
  have hn : ¬ Controller C j := fun hc => hj (h j i hc hi)
  exact (fixed_action hn hx (hx _ ha)).trans (fixed_action hn hy (hx _ ha)).symm

def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩

omit [Fintype I] [DecidableEq I] in
theorem half_extends (x y : Profile A) :
    Extends (blend x y half) x ∧ Extends (blend x y half) y := by
  constructor <;> intro i b hb <;> simp only [blend,half,Law.mix] <;>
    linarith [(x i).nn b,(y i).nn b]

omit [Fintype I] [DecidableEq I] in
theorem blend_pos {t : unitInterval} (hb : 0 < (blend x y t i).val b) :
    0 < (x i).val b ∨ 0 < (y i).val b := by
  by_contra! hn
  simp [blend,Law.mix,le_antisymm hn.1 ((x i).nn b),le_antisymm hn.2 ((y i).nn b)] at hb

namespace Game
variable [Fintype S] {G : Game S A} {D B : Set S} {s : S}

theorem Stays.adjacent (hx : G.Stays D s x) (hy : G.Stays D s y)
    (he : ∀ j, j ≠ i → x j = y j) : G.Same D s x y := by
  have hw : G.Stays D s (blend x y half) := by
    intro d hd
    have hh (j) (hj : j ≠ i) : 0 < (x j).val (d j) ∧ 0 < (y j).val (d j) := by
      have hp := blend_pos (joint_pos_iff.mp hd j)
      rw [he j hj] at hp ⊢
      exact ⟨or_self_iff.mp hp,or_self_iff.mp hp⟩
    rcases blend_pos (joint_pos_iff.mp hd i) with h|h
    · apply hx d (joint_pos_iff.mpr ?_)
      intro j
      by_cases hj : j = i
      · subst j; exact h
      exact (hh j hj).1
    apply hy d (joint_pos_iff.mpr ?_)
    intro j
    by_cases hj : j = i
    · subst j; exact h
    exact (hh j hj).2
  exact (hw.same (half_extends x y).1).symm.trans (hw.same (half_extends x y).2)

theorem Cell.force (h : G.Cell D s C) (hx : Fits C x) (hy : G.Stays D s (SG.force x i b)) :
    Fits C (SG.force x i b) := by
  have he := (h.stays hx).adjacent (i := i) hy
    (fun j hj => by simp only [SG.force,update_of_ne hj])
  rw [h.eq hx,he.eq]
  exact hy.fits

theorem Cell.force_option (h : G.Cell D s C) (hx : Fits C x) (hy : G.Stays D s (SG.force x i b)) :
    b ∈ options C i := (h.force hx hy).option (by simp [SG.force])

theorem Cell.force_iff (h : G.Cell D s C) (hr : Rectangular C) (hx : Fits C x) :
    G.Stays D s (SG.force x i b) ↔ b ∈ options C i :=
  ⟨h.force_option hx,fun hb => h.stays (hr.force hx hb)⟩

theorem thin_same (h : Thin C) (hx : Fits C x) (hy : Fits C y)
    (hs : G.Stays D s x) (ht : G.Stays D s y) : G.Same D s x y := by
  by_cases he : x = y
  · subst y; exact fun _ _ => Iff.rfl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hc : Controller C i := by
    by_contra hn
    obtain ⟨a,ha⟩ := (joint x).exists_pos
    exact hi ((fixed_action hn hx (hx _ ha)).trans (fixed_action hn hy (hx _ ha)).symm)
  exact hs.adjacent ht (fixed_rivals h hc hx hy)

theorem Cell.restrict (h : G.Cell D s C) (ht : Thin C) (hb : B ⊆ D)
    (hx : Fits C x) (hs : G.Stays B s x) :
    G.component B s x = {a ∈ C | G.Pure B s a} := by
  ext a
  constructor
  · intro ha
    have he := Stays.subset G s x hb ha
    rw [← h.eq hx] at he
    exact ⟨he,ha.1⟩
  intro ha
  exact ⟨ha.2,thin_same ht hx (fits_point.mpr ha.1) hs (stays_point.mpr ha.2)⟩

end Game
end SG
