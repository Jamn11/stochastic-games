import GameTheory.Components.Support

/-! Finite components of the profiles staying in a designated set.
Equality of components is expressed by all relatively clopen tests.
Every profile is joined to each of its supported pure tuples by the
independent coordinatewise mixture. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG

theorem Part.path {X : Type} [TopologicalSpace X] {q P : X → Prop} (h : Part q P)
    {f : unitInterval → X} (hf : Continuous f) (hq : ∀ t, q (f t)) : P (f 0) ↔ P (f 1) := by
  let U := {t | P (f t)}
  have hp (t) : ∀ᶠ r in 𝓝 t, P (f r) ↔ P (f t) :=
    (hf.continuousAt.eventually (h _ (hq t))).mono fun _ hh => hh (hq _)
  have hc : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun t ht =>
        (hp t).mono fun _ hh hu => ht (hh.mp hu)
    exact isOpen_iff_mem_nhds.mpr fun t ht => (hp t).mono fun _ hh => hh.mpr ht
  exact ⟨fun h => (show (1:unitInterval) ∈ U by rw [hc.eq_univ ⟨0,h⟩]; trivial),
    fun h => (show (0:unitInterval) ∈ U by rw [hc.eq_univ ⟨1,h⟩]; trivial)⟩

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
   [Fintype S] {G : Game S A} {s : S} {D B : Set S} {x y z : Profile A}
   {a b : Joint A} {C K : Set (Joint A)}

def Same (G : Game S A) (D : Set S) (s : S) (x y : Profile A) :=
  ∀ P, Part (G.Stays D s) P → (P x ↔ P y)

def component (G : Game S A) (D : Set S) (s : S) (x : Profile A) :=
  {a : Joint A | G.Pure D s a ∧ G.Same D s x (point a)}

def Cell (G : Game S A) (D : Set S) (s : S) (C : Set (Joint A)) :=
  ∃ x, G.Stays D s x ∧ C = G.component D s x

theorem Same.symm (h : G.Same D s x y) : G.Same D s y x :=
  fun _ hp => (h _ hp).symm

theorem Same.trans (h : G.Same D s x y) (h' : G.Same D s y z) : G.Same D s x z :=
  fun _ hp => (h _ hp).trans (h' _ hp)

theorem Same.mono (h : G.Same D s x y) (hd : D ⊆ B) : G.Same B s x y := by
  intro P hp
  apply h
  intro u hu
  exact (hp u (hu.mono hd)).mono fun _ hh hv => hh (hv.mono hd)

theorem Stays.same (h : G.Stays D s x) (he : Extends x y) : G.Same D s x y := by
  intro P hp
  have hh := hp.path (f := blend x y) (blend_continuous continuous_const continuous_const continuous_id)
    (fun t => h.sub ((extends_self x).blend he t))
  simpa using hh

theorem Stays.component (h : G.Stays D s x) : G.Cell D s (G.component D s x) := ⟨x,h,rfl⟩

theorem Stays.fits (h : G.Stays D s x) : Fits (G.component D s x) x :=
  fun _ ha => ⟨h _ ha,h.same (extend_point ha)⟩

theorem Same.eq (h : G.Same D s x y) : G.component D s x = G.component D s y := by
  ext a
  exact and_congr Iff.rfl ⟨fun ha => h.symm.trans ha,fun ha => h.trans ha⟩

theorem Stays.subset (G : Game S A) (s : S) (x : Profile A) (h : D ⊆ B) :
    G.component D s x ⊆ G.component B s x :=
  fun _ ha => ⟨fun _ ht => h (ha.1 _ ht),ha.2.mono h⟩

theorem Cell.pure (h : G.Cell D s C) (ha : a ∈ C) : G.Pure D s a := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ha.1

theorem Cell.stays (h : G.Cell D s C) (hx : Fits C x) : G.Stays D s x :=
  fun _ ha => h.pure (hx _ ha)

theorem Cell.nonempty (h : G.Cell D s C) : C.Nonempty := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨a,ha⟩ := (joint x).exists_pos
  exact ⟨a,hx.fits _ ha⟩

theorem Cell.of_support (h : G.Cell D s C) (hx : G.Stays D s x)
    (ha : a ∈ C) (ha' : 0 < (joint x).val a) : C = G.component D s x := by
  obtain ⟨y,hy,rfl⟩ := h
  exact (ha.2.trans (hx.same (extend_point ha')).symm).eq

theorem Cell.eq (h : G.Cell D s C) (hx : Fits C x) : C = G.component D s x := by
  obtain ⟨a,ha⟩ := (joint x).exists_pos
  exact h.of_support (h.stays hx) (hx _ ha) ha

theorem Cell.whole (h : G.Cell D s C) (hx : G.Stays D s x)
    (ha : a ∈ C) (ha' : 0 < (joint x).val a) : Fits C x :=
  h.of_support hx ha ha' ▸ hx.fits

theorem Cell.connected (h : G.Cell D s C) (hx : Fits C x) (hy : Fits C y) :
    G.Same D s x y := by
  obtain ⟨a,ha⟩ := (joint y).exists_pos
  have h' := hy a ha
  rw [h.eq hx] at h'
  exact h'.2.trans ((h.stays hy).same (extend_point ha)).symm

theorem Cell.unique (h : G.Cell D s C) (h' : G.Cell D s K)
    (hx : Fits C x) (hx' : Fits K x) : C = K := (h.eq hx).trans (h'.eq hx').symm

theorem Cell.sub (h : G.Cell D s C) (h' : G.Cell B s K) (hd : D ⊆ B)
    (hx : Fits C x) (hx' : Fits K x) : C ⊆ K := by
  rw [h.eq hx,h'.eq hx']
  exact Stays.subset _ _ _ hd

theorem Cell.part (h : G.Cell D s C) : Part (G.Stays D s) (Fits C) := by
  intro x hx
  obtain ⟨a,ha⟩ := (joint x).exists_pos
  filter_upwards [extends_near x] with y hy
  intro hs
  exact ⟨fun hf => hf.sub hy,fun hf => h.whole hs (hf _ ha) (hy.support ha)⟩

end Game
end SG
