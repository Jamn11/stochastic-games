import GameTheory.Track.Accept

/-! Every point of the strict sublevel at the supremum already belongs to an accepted component. No monotonicity of the set of accepted levels is assumed. -/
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

theorem Track.maximum (h : G.Track T C R P a K) (H : G.Seed T C R) :
    ∃ b U, G.Accept T C R P a K b U ∧
      ∀ c V, G.Accept T C R P a K c V → c ≤ b := by
  let W := {b | ∃ U, G.Accept T C R P a K b U}
  let b := sSup W
  obtain ⟨c,V,g⟩ := h.extend H
  have hc : c ∈ W := ⟨V,g⟩
  have hn : W.Nonempty := ⟨c,hc⟩
  have hu : ∀ r ∈ W, r ≤ R.top := by
    rintro _ ⟨_,hr⟩; exact hr.le
  have hb : BddAbove W := ⟨_,fun _ hr => hu _ hr⟩
  have hm (r Y) (hr : G.Accept T C R P a K r Y) : r ≤ b := le_csSup hb ⟨Y,hr⟩
  have hs (t) (ht : t ∈ P.D) (r Y) (hr : G.Accept T C R P a K r Y) :
      Y ⊆ G.basin T C t b R.u := by
    rw [(hr.basin t ht).eq (hr.sub h.here)]
    exact well_mono (hm _ _ hr)
  have hi (t) (ht : t ∈ P.D) : R.u ∈ G.below T C t b :=
    ⟨h.box h.here _ ht,((h.island _ ht).bound _ h.here).trans_lt (g.lt.trans_le (hm _ _ g))⟩
  have hh (t) (ht : t ∈ P.D) {v} (hv : v ∈ G.basin T C t b R.u) :
      ∃ r Y, G.Accept T C R P a K r Y ∧ v ∈ Y := by
    obtain ⟨l,hl,hv'⟩ := (H.scene.basin (hi _ ht)).smaller (well_self (hi _ ht)) hv
    obtain ⟨r,⟨Y,hr⟩,hh⟩ := exists_lt_of_lt_csSup hn hl
    refine ⟨r,Y,hr,?_⟩
    rw [(hr.basin t ht).eq (hr.sub h.here)]
    exact well_mono hh.le hv'
  obtain ⟨s,ht⟩ := h.web.nonempty
  let U := G.basin T C s b R.u
  have he (t) (ht' : t ∈ P.D) : U = G.basin T C t b R.u := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨r,Y,hr,hy⟩ := hh s ht hv
      exact hs t ht' _ _ hr hy
    intro v hv
    obtain ⟨r,Y,hr,hy⟩ := hh t ht' hv
    exact hs s ht _ _ hr hy
  refine ⟨b,U,⟨g.lt.trans_le (hm _ _ g),csSup_le hn hu,g.sub.trans (hs _ ht _ _ g),
    ?_,?_,?_⟩,hm⟩
  · intro t ht'
    rw [he t ht']; exact H.scene.basin (hi t ht')
  · intro t ht' v hv hv'
    obtain ⟨r,Y,hr,hy⟩ := hh s ht hv
    exact hr.old _ ht' _ hy hv'
  intro v hv
  obtain ⟨r,Y,hr,hy⟩ := hh s ht hv
  exact hr.check v hy

end Game
end SG
