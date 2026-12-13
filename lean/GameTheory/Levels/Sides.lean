import GameTheory.Levels.Boxes

/-! Simultaneous identification of the two sides at all retained
states. The line is oriented toward the original component. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s t : S}
  {η a : ℝ} {C : Smoothing I η} {p d : I → ℝ} {U W : Set (I → ℝ)}
  {V : S → Set (I → ℝ)}

structure Sides (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (a : ℝ) (U : Set (I → ℝ)) (V : S → Set (I → ℝ)) (p d : I → ℝ) : Prop where
  scene : G.Scene T C
  live : D ⊆ Tᶜ
  box : G.InAll D η p
  aligned : G.Aligned D η p
  agree : G.Agrees T C D p
  down : ∀ s ∈ D, G.Down T C s p d
  meet : ∀ s ∈ D, G.Meets T C s a U (V s) p
  lower : RayIn U p d
  upper : ∀ s ∈ D, RayIn (V s) p (-d)

variable [∀ i, Nonempty (A i)]

theorem Aligned.down (ha : G.Aligned D η p) (hx : G.InAll D η p) (hs : s ∈ D) (ht : t ∈ D)
    (he : G.Agrees T C D p) (h : G.Scene T C) (hd : G.Down T C s p d) :
    G.Down T C t p d := by
  refine ⟨hx _ ht,h.regular t,ha.critical hx hs ht he hd.critical,?_,?_⟩
  · intro i hi
    exact hd.free i (fun hh => hi ⟨ha.slack hx hs ht i hh.1,hh.2⟩)
  rw [second_eq (he t ht s hs)]
  exact hd.drop

theorem Scene.sides (h : G.Scene T C) (hl : D ⊆ Tᶜ) (hs : s ∈ D)
    (hb : ∀ t ∈ D, G.Basin T C t a U) (ha : G.Aligned D η p)
    (he : G.Agrees T C D p) (hm : G.Meets T C s a U W p) :
    ∃ V d, G.Sides T C D a U V p d := by
  obtain ⟨d,hd,hp,hn⟩ := h.orient hm
  have hx : G.InAll D η p := fun t ht => (hb t ht).box hm.here
  have hf (t) (ht : t ∈ D) := ha.down hx hs ht he h hd
  have hu (t : S) : ∃ V, t ∈ D → G.Meets T C t a U V p ∧ RayIn V p (-d) := by
    by_cases ht : t ∈ D
    · obtain ⟨V,hV⟩ := (hf t ht).other (hb t ht)
        ((he t ht s hs).eq_of_nhds.trans hm.level) hp (hm.opposite hn)
      exact ⟨V,fun _ => hV⟩
    exact ⟨∅,fun h' => (ht h').elim⟩
  choose V hv using hu
  exact ⟨V,d,h,hl,hx,ha,he,hf,fun t ht => (hv t ht).1,hp,fun t ht => (hv t ht).2⟩

namespace Sides
omit [∀ i, Nonempty (A i)] in
theorem line (h : G.Sides T C D a U V p d) (he : E ⊆ D) (hs : s ∈ E) :
    G.UpperLine T C E s p d :=
  ⟨h.scene.obs,he.trans h.live,hs,fun _ ht => h.box _ (he ht),
    fun _ ht _ hu => h.agree _ (he ht) _ (he hu),(h.down s (he hs)).nz,
    (h.down s (he hs)).ceiling⟩

omit [∀ i, Nonempty (A i)] in
theorem saddle (h : G.Sides T C D a U V p d) (he : E ⊆ D) (hs : s ∈ E) :
    G.Saddle T C E s p := by
  have hd := h.down s (he hs)
  exact ⟨hd.critical,d,h.line he hs,fun i hi => hd.free i (fun ha => ha.1.ne hi.symm)⟩

omit [∀ i, Nonempty (A i)] in
theorem cover (h : G.Sides T C D a U V p d) (hs : s ∈ D) :
    ∀ᶠ y in 𝓝 p, y ∈ G.below T C s a → y ∈ U ∪ V s := by
  have hm := h.meet s hs
  have hd := h.down s hs
  have hh := hm.level
  subst a
  exact hd.cover hm.left hm.right h.lower (h.upper s hs)

theorem deterministic (h : G.Sides T C D a U V p d) (hv : G.Valid T D)
    (hs : s ∈ D) (hm : G.Marked T s) : (G.route T s).Deterministic :=
  hm.spec.deterministic h.scene.obs (hv.self hs) (hv.whole s hs) h.live (hv.routes s hs hm)
    h.box h.agree (h.down s hs).nz (h.down s hs).ceiling

end Sides
end SG.Game
