import GameTheory.Match.Quotes

/-! Reassemble all paired labels, take a bottom component and resume above the meeting. This discharges the crossing premise. -/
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

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {X : Reps S A} {J L : Set (Joint A)}

namespace Return
variable (h : G.Return T C R P a U Y p d E v b z X Q V)
include h

theorem combined (s B) (hu : G.Uses T Q.D R.L s B) :
    ∃ x Z, Fits B x ∧ G.Source T C Q.D (switchRates Q.δ P.δ (fun i => 0 < d i)) s x ∧
      G.Book T C Q.D s (closure U ∪ closure V) x Z True ∧
      ∀ i c, a < c → G.Access T C R Q.D c (Z i) := by
  obtain ⟨J,L,hj⟩ := h.pair hu
  exact hj.combine

theorem merge : ∃ W, G.Track T C R W a (closure U ∪ closure V) := by
  letI : Nonempty (Profile A) := ⟨point (Classical.arbitrary (Joint A))⟩
  choose! F Z hf hs hb ha using h.combined
  let N : Crew S A := ⟨Q.D,F,switchRates Q.δ P.δ (fun i => 0 < d i),Z,True⟩
  have hl : G.Listed T N.D R.L N.X :=
    ⟨h.finish.web.toValid,fun _ ht => h.band.web.list _ (h.sub ht),
      fun _ _ hu => (hb _ _ hu).stays⟩
  have hh : G.Record T C R N :=
    ⟨h.sub.trans h.band.sub,hl,h.finish.rates.switch h.band.rates _,hf,hs,
      fun hn => (hn trivial).elim⟩
  have hi (s) (ht : s ∈ N.D) : G.Island T C s a (closure U ∪ closure V) := by
    rw [h.same ht]; exact h.sides.island (h.sub ht)
  have hp : G.Packet T C R N a (closure U ∪ closure V) := by
    refine ⟨hh,h.lt,Or.inl (subset_closure h.band.here),hi,?_,hb,ha⟩
    intro y hy s hu t ht
    rcases hy with hy|hy
    · exact (h.band.agree hy _ (h.sub hu) _ (h.sub ht)).eq_of_nhds
    exact (h.finish.agree hy _ hu _ ht).eq_of_nhds
  have hd (y) (hy : y ∈ closure U ∪ closure V) : G.Aligned N.D η y :=
    hy.elim (fun hu => (h.band.aligned _ hu).sub h.sub) (h.finish.aligned _)
  obtain ⟨W,_,hw⟩ := hp.trim h.seed hd
  exact ⟨W,hw⟩

end Return

theorem crossing (G : Game S A) (T : Set S) {η : ℝ} (C : Smoothing I η) :
    G.Crossing T C := by
  intro R P a U Y p d h g hs hl ih
  have hj : G.Junction T C R P a U Y p d := ⟨h,g,hs,hl⟩
  obtain ⟨E,v,b,hb⟩ := hj.peak
  obtain ⟨z,hz⟩ := hj.launch hb
  obtain ⟨X,Q,V,hr⟩ := hz.recurse ih
  obtain ⟨W,hw⟩ := hr.merge
  exact ⟨W,_,hw⟩

end Game
end SG
