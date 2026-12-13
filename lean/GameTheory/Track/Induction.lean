import GameTheory.Track.Advance

/-! Nested inductions. The recursive call has a smaller end level. After it returns the current run resumes at a strictly later stationary level. -/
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

def Crossing (G : Game S A) (T : Set S) (C : Smoothing I η) :=
  ∀ R P a U Y p d, G.Seed T C R → G.Band T C R P a U →
    G.Sides T C P.D a U Y p d → a < R.top →
    (∀ R' : Run S A, G.Seed T C R' → R'.top = a → G.Finished T C R') →
    ∃ Q K, G.Track T C R Q a K

theorem Track.finish (H : G.Seed T C R) (hx : G.Crossing T C)
    (ih : ∀ R' : Run S A, G.Seed T C R' → R'.top ∈ G.levels T C → R'.top < R.top →
      G.Finished T C R') {P : Crew S A} {a : ℝ} {K : Set (I → ℝ)}
    (h : G.Track T C R P a K) : G.Finished T C R := by
  rcases h.advance H with hf|⟨Q,b,U,Y,p,d,hl,hb,hq,hy⟩
  · exact hf
  obtain ⟨s,hs⟩ := hq.web.nonempty
  have he := hy.meet s hs
  have hn := (H.scene.meeting he).level (hy.box _ hs) he.level
  obtain ⟨P',K',hp⟩ := hx R Q b U Y p d H hq hy hb
    (fun _ hr heq => ih _ hr (by rw [heq]; exact hn) (heq.trans_lt hb))
  have hlt : (G.levels T C ∩ Ioi b).ncard < (G.levels T C ∩ Ioi a).ncard := by
    apply ncard_lt_ncard _ (H.scene.levels.inter_of_left _)
    exact ⟨inter_subset_inter_right _ (Ioi_subset_Ioi hl.le),
      fun hh => lt_irrefl b (hh (show b ∈ G.levels T C ∩ Ioi a from ⟨hn,hl⟩)).2⟩
  exact Track.finish H hx ih hp
termination_by (G.levels T C ∩ Ioi a).ncard
decreasing_by exact hlt

theorem Seed.finish (hx : G.Crossing T C) {R : Run S A} (H : G.Seed T C R) :
    G.Finished T C R := by
  obtain ⟨P,hp⟩ := H.start
  apply Track.finish H hx _ hp
  intro R' hr hn hl
  have hlt : (G.levels T C ∩ Iio R'.top).ncard < (G.levels T C ∩ Iio R.top).ncard := by
    apply ncard_lt_ncard _ (H.scene.levels.inter_of_left _)
    exact ⟨inter_subset_inter_right _ (Iio_subset_Iio hl.le),
      fun hh => lt_irrefl R'.top (hh (show R'.top ∈ G.levels T C ∩ Iio R.top from ⟨hn,hl⟩)).2⟩
  exact Seed.finish hx hr
termination_by (G.levels T C ∩ Iio R.top).ncard
decreasing_by exact hlt

end Game
end SG
