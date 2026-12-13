import GameTheory.Track.Cut

/-! First contacts consume distinct coordinates. Iterating them reaches the end or a meeting at a strictly higher stationary level. -/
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

def untouched (G : Game S A) (D : Set S) (η : ℝ) (K : Set (I → ℝ)) :=
  {i | ∀ s ∈ D, ¬G.Touched η s K i}

theorem Accept.fewer (g : G.Accept T C R P a K b U) (h : G.Track T C R P a K)
    (he : G.Highest P.D E i) (hf : ∀ s ∈ E, G.First T C s b U p i)
    (hd : D ⊆ E) (hn : D.Nonempty) :
    (G.untouched D η (closure U)).ncard < (G.untouched P.D η K).ncard := by
  obtain ⟨s,hs⟩ := hn
  have hs' := he.1 (hd hs)
  have hh := hf s (hd hs)
  apply ncard_lt_ncard _ (Set.toFinite _)
  constructor
  · intro j hj t ht
    rintro ⟨y,hy,hy'⟩
    exact hj s hs ⟨y,subset_closure (g.sub hy),(h.aligned _ hy).floor ht hs' hy'⟩
  intro hl
  apply hl (a:=i) _ s hs ⟨p,hh.here,hh.floor⟩
  intro t ht
  rintro ⟨y,hy,hy'⟩
  exact hh.fresh ⟨y,g.sub hy,(h.aligned _ hy).floor ht hs' hy'⟩

def Finished (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A) :=
  ∃ P U, G.Band T C R P R.top U

theorem Track.advance {P : Crew S A} {a : ℝ} {K : Set (I → ℝ)} (h : G.Track T C R P a K) (H : G.Seed T C R) :
    G.Finished T C R ∨ ∃ Q b U Y p d,
      a < b ∧ b < R.top ∧ G.Band T C R Q b U ∧ G.Sides T C Q.D b U Y p d := by
  obtain ⟨b,U,g,hm⟩ := h.maximum H
  by_cases hn : ∀ s ∈ P.D, ∀ p i, ¬G.First T C s b U p i
  · have hb := g.band h H hn
    rcases g.le.eq_or_lt with he|he
    · exact Or.inl ⟨P,U,he ▸ hb⟩
    right
    by_cases ht : ∀ s ∈ P.D, ∀ V p, ¬G.Meets T C s b U V p
    · obtain ⟨c,V,hbc,hc⟩ := g.beyond h H hb he ht
      exact (hbc.not_le (hm c V hc)).elim
    push_neg at ht
    obtain ⟨s,hs,V,p,hp⟩ := ht
    obtain ⟨Y,d,hy⟩ := H.scene.sides h.web.live hs g.basin (hb.aligned p hp.here)
      (hb.agree hp.here) hp
    exact ⟨P,b,U,Y,p,d,g.lt,he,hb,hy⟩
  push_neg at hn
  obtain ⟨s,hs,p,i,hf⟩ := hn
  obtain ⟨E,he,hn,he'⟩ := g.highest hs hf
  obtain ⟨Q,hq,hh⟩ := g.cut h H he hn he'
  have hl := g.fewer h he he' hq hh.web.nonempty
  rcases Track.advance hh H with hf|⟨Q',c,V,Y,v,d,hl',hc,hb,hy⟩
  · exact Or.inl hf
  exact Or.inr ⟨Q',c,V,Y,v,d,g.lt.trans hl',hc,hb,hy⟩
termination_by (G.untouched P.D η K).ncard
decreasing_by exact hl

end Game
end SG
