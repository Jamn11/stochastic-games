import GameTheory.Track.Bottom

/-! The first retained set. Only after restriction do we need the costs to agree near the initial point. -/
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

namespace Seed
variable (h : G.Seed T C R)
include h

theorem prices : G.Prices T η R.r := by
  obtain ⟨s,hs⟩ := h.valid.nonempty
  exact (h.pit s hs).prices

theorem box (hs : s ∈ R.H) : R.u ∈ G.innerBox s η :=
  (h.pit s hs).box _ hs

theorem basin (hs : s ∈ R.H) (hl : R.w < a) :
    G.Basin T C s a (G.basin T C s a R.u) :=
  h.scene.basin ⟨h.box hs,(h.value _ hs).trans_lt hl⟩

theorem packet : G.Packet T C R R.initial R.w {R.u} := by
  have hr : G.Record T C R R.initial :=
    ⟨Subset.rfl,⟨h.valid,h.list,fun _ _ hu => (h.deter _ _ hu).stays⟩,h.rates,
      fun _ _ hu => (h.label _ _ hu).2,h.source,fun _ => ⟨fun _ _ _ => rfl,
        fun _ _ _ _ hh => hh⟩⟩
  refine ⟨hr,h.lt,mem_singleton _,?_,?_,?_,?_⟩
  · intro s hs
    rw [← h.value _ hs]
    exact h.scene.start (h.box hs) (h.pit _ hs).least
  · rintro y hy s hs t ht
    obtain rfl := mem_singleton_iff.mp hy
    exact (h.value s hs).trans (h.value t ht).symm
  · intro s B hu
    exact (h.pit _ hu.1).book (h.deter _ _ hu) (h.source _ _ hu)
  intro s B hu i b hb t ht _
  exact well_self ⟨h.prices.live t ht,(h.refBound ht).trans_lt hb⟩

theorem align (hd : D ⊆ R.H) (ha : G.Agrees T C D R.u) : G.Aligned D η R.u := by
  intro s hs i hi t ht
  have hc := (h.pit _ (hd ht)).critical
  have hg := h.scene.generic.transverse (inner_grid (h.box (hd hs)))
    (Constrained.stationary (h.pit s (hd hs)).critical) i (fun h' => hi.not_gt h'.1)
  have hl : G.level t i - η/8 ≤ R.u i := (h.box (hd ht)).1 i
  rcases hl.eq_or_lt with hl|hl
  · unfold Floor at hi; linarith
  apply (hg _).elim
  unfold grad
  rw [(ha _ hs _ ht).fderiv_eq]
  exact le_antisymm (hc.minus i hl) (hc.plus i (hi.below h.scene.obs))

theorem start : ∃ P, G.Track T C R P R.w {R.u} := by
  obtain ⟨P,_,hp⟩ := h.packet.select h (fun D hd v hv => by
    obtain rfl := mem_singleton_iff.mp hv
    exact h.align hd)
  exact ⟨P,hp⟩

theorem noFirst (hs : s ∈ R.H) (hf : G.First T C s a U p i) : a ≠ R.top := by
  rintro rfl
  rcases h.endLevel s hs with hl|⟨v,hv,hh,hc⟩
  · exact hf.level.not_lt (hl _ (hf.basin.box hf.here))
  exact hf.excludes h.scene (hc.special hv) hh hc EventuallyEq.rfl

end Seed

end Game
end SG
