import GameTheory.Track.Sup

/-! An interval ends at a new floor, a meeting, or the designated end level. In every other case a neighborhood of the closure would allow further growth. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

namespace Accept
variable (g : G.Accept T C R P a K b U) (h : G.Track T C R P a K) (H : G.Seed T C R)
include g h

theorem shared (hs : s ∈ P.D) (hi : G.Touched η s U i) (ht : t ∈ P.D) :
    G.level s i = G.level t i := by
  obtain ⟨x,hx,hf⟩ := g.touched hs hi
  exact h.aligned _ hx _ hs _ hf _ ht

include H

theorem band (hn : ∀ s ∈ P.D, ∀ p i, ¬G.First T C s b U p i) :
    G.Band T C R P b U := by
  have hd (s) (hs : s ∈ P.D) (i) (hi : G.Touched η s (closure U) i) :
      G.Touched η s U i := by
    obtain ⟨p,hp,hf⟩ := hi
    exact by_contra fun hh => hn s hs _ _ ⟨g.basin _ hs,hp,hf,hh⟩
  exact ⟨h.toRecord,g.le,g.sub h.here,h.web,fun _ hs => g.front h H hs,
    fun _ hv _ hs _ hf _ ht => g.shared h hs (hd _ hs _ ⟨_,hv,hf⟩) ht,hd,
    fun _ _ hu => (g.rim h H hu).close (hd _ hu.1),
    fun _ _ hu i => h.access _ _ hu i _ g.lt⟩

theorem beyond (hb : G.Band T C R P b U) (hl : b < R.top)
    (hn : ∀ s ∈ P.D, ∀ V p, ¬G.Meets T C s b U V p) :
    ∃ c V, b < c ∧ G.Accept T C R P a K c V := by
  have hp : G.Patch T C P.D b (closure U) :=
    ⟨fun _ hs => H.scene.single (g.basin _ hs) (hn _ hs),hb.aligned,
      fun _ hv => g.agree h H hv⟩
  obtain ⟨c,⟨V,hv,hc⟩,hc'⟩ := ((hp.grow h.web.nonempty H.scene (subset_closure hb.here)
    (fun _ hx => check_near hb.book hx)).and (Ioc_mem_nhdsGT hl)).exists
  have hm (s) (hs : s ∈ P.D) (i) (hi : G.Touched η s (closure U) i) :=
    g.touched hs (hb.touched _ hs _ hi)
  refine ⟨c,V,hv.lt,g.lt.trans hv.lt,hc'.2,(g.sub.trans subset_closure).trans hv.sub,
    hv.basin,?_,?_⟩
  · intro s hs x hx hw
    have hl' := hw.trans_lt g.lt
    have hh := hv.old _ hs _ (subset_closure hx) hl'.le
    exact g.old _ hs _ ((g.basin _ hs).lower hh hl') hw
  intro x hx
  have hh := hc _ (subset_closure hx)
  exact ⟨fun _ hs _ hf => hm _ hs _ (hh.1 _ hs _ hf),
    fun _ _ hu hy _ hz => hh.2 _ _ hu hy _ (family_mono Subset.rfl (hm _ hu.1) hz)⟩

end Accept

theorem Band.agree (h : G.Band T C R P b U) (hv : v ∈ closure U) :
    G.Agrees T C P.D v := by
  obtain ⟨s,hs⟩ := h.web.nonempty
  have hf := h.front s hs
  exact h.web.agrees hf.scene.obs C (hf.box _ hv)
    fun _ _ hu => (h.book _ _ hu).cap hf.scene.obs h.web.live hv (hf.box _ hv)

theorem Band.lower (h : G.Band T C R P b U) (H : G.Seed T C R) : R.w < b := by
  obtain ⟨s,hs⟩ := h.web.nonempty
  exact (H.value _ (h.sub hs)).symm.trans_lt ((h.front _ hs).basin.sub h.here).2

theorem Band.widen (h : G.Band T C R P b U) (hu : G.Uses T P.D R.L s B)
    (ht : Thin (G.component P.D s (P.X s B))) :
    G.Book T C P.D s (closure U) (P.X s B) (P.Z s B) True :=
  (h.book _ _ hu).widen (h.front _ hu.1) (fun i => (h.access _ _ hu i).cheap)
    (h.touched _ hu.1) ht

end Game
end SG
