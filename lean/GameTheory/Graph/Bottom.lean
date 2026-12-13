import GameTheory.Graph.Enlarge

/-! Bottom strongly connected components of the retained graph.
Restricting the graph preserves all old edges starting in the component. -/
noncomputable section
open Set Function Filter Topology Relation
open scoped Classical
namespace SG
variable {S : Type} {R : S → S → Prop} {D E : Set S} {s t : S}

def Strong (R : S → S → Prop) (D : Set S) :=
  ∀ s ∈ D, ∀ t ∈ D, ReflTransGen R s t

def Sealed (R : S → S → Prop) (D : Set S) :=
  ∀ s ∈ D, ∀ t, R s t → t ∈ D

theorem sealed_reach (h : Sealed R D) (hs : s ∈ D) (hr : ReflTransGen R s t) : t ∈ D := by
  induction hr with
  | refl => exact hs
  | tail _ h' ih => exact h _ ih _ h'

theorem sink_exists [Fintype S] (h : Sealed R D) (hd : D.Nonempty) :
    ∃ E ⊆ D, E.Nonempty ∧ Sealed R E ∧ Strong R E := by
  let F := Finset.univ.filter (fun E : Set S => E ⊆ D ∧ E.Nonempty ∧ Sealed R E)
  obtain ⟨E,hE,hmin⟩ := F.exists_min_image Set.ncard
    ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.Subset.rfl,hd,h⟩⟩
  obtain ⟨hs,hn,he⟩ := (Finset.mem_filter.mp hE).2
  refine ⟨E,hs,hn,he,?_⟩
  intro s h₁ t h₂
  let K := {a | ReflTransGen R s a}
  have hk : K ⊆ E := fun _ ha => sealed_reach he h₁ ha
  have hz : K ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.trans hs,
    ⟨s,ReflTransGen.refl⟩,fun _ hh _ hr => ReflTransGen.tail hh hr⟩
  have heq : K = E := Set.eq_of_subset_of_ncard_le hk (hmin K hz)
  exact (show t ∈ K by rw [heq]; exact h₂)

namespace Game
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T : Set S} {L : Labels S A} {X : Reps S A}
  {B : Set (Joint A)} {x : Profile A}

def Edge (G : Game S A) (T D : Set S) (L : Labels S A) (X : Reps S A) (s t : S) :=
  s ∈ D ∧ (t ∈ G.cluster T s ∨
    G.Marked T s ∧ 0 < (G.route T s).val t ∨
    ∃ B, G.Uses T D L s B ∧ ∃ y, Extends y (X s B) ∧ G.Stays D s y ∧
      0 < (G.trans s y).val t)

structure Web (G : Game S A) (T D : Set S) (L : Labels S A) (X : Reps S A) : Prop
    extends G.Listed T D L X where
  strong : Strong (G.Edge T D L X) D

structure Sink (G : Game S A) (T D : Set S) (L : Labels S A) (X : Reps S A) (E : Set S) : Prop where
  sub : E ⊆ D
  nonempty : E.Nonempty
  closed : Sealed (G.Edge T D L X) E
  reach : Strong (G.Edge T D L X) E

theorem Listed.closed (h : G.Listed T D L X) : Sealed (G.Edge T D L X) D := by
  rintro s hs t ⟨_,ht|⟨hm,ht⟩|⟨_,_,_,_,hy,ht⟩⟩
  · exact h.whole s hs ht
  · exact h.routes s hs hm _ ht
  exact hy.support ht

theorem Listed.sink (h : G.Listed T D L X) : ∃ E, G.Sink T D L X E := by
  obtain ⟨E,h₁,h₂,h₃,h₄⟩ := sink_exists h.closed h.nonempty
  exact ⟨E,h₁,h₂,h₃,h₄⟩

theorem Sink.preserves (h : G.Sink T D L X E) (hs : G.Uses T E L s B) :
    G.Preserves D E s (X s B) := by
  intro y he hy
  apply G.stays_iff.mpr
  intro t ht
  exact h.closed _ hs.1 _ ⟨h.sub hs.1,Or.inr (Or.inr ⟨B,hs.mono h.sub,y,he,hy,ht⟩)⟩

theorem Sink.edge (h : G.Sink T D L X E) (hs : s ∈ E) (he : G.Edge T D L X s t) :
    G.Edge T E L X s t := by
  refine ⟨hs,?_⟩
  rcases he.2 with ht|ht|⟨B,hb,y,hy,h₁,ht⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  have hu : G.Uses T E L s B := ⟨hs,hb.2⟩
  exact Or.inr (Or.inr ⟨B,hu,y,hy,h.preserves hu y hy h₁,ht⟩)

theorem Sink.strong (h : G.Sink T D L X E) : Strong (G.Edge T E L X) E := by
  intro s hs t ht
  have ha := h.reach s hs t ht
  clear ht
  induction ha with
  | refl => exact .refl
  | tail hh he ih => exact .tail ih (h.edge (sealed_reach h.closed hs hh) he)

theorem Sink.valid (h : G.Sink T D L X E) (hd : G.Valid T D) : G.Valid T E :=
  ⟨⟨h.nonempty,h.sub.trans hd.live,fun _ hs _ ht =>
    h.closed _ hs _ ⟨h.sub hs,Or.inl ht⟩⟩,fun _ hs hm _ ht =>
    h.closed _ hs _ ⟨h.sub hs,Or.inr (Or.inl ⟨hm,ht⟩)⟩⟩

theorem Sink.web (h : G.Sink T D L X E) (hd : G.Listed T D L X) : G.Web T E L X :=
  ⟨⟨h.valid hd.toValid,fun _ hs => hd.list _ (h.sub hs),fun _ _ hu =>
    (h.preserves hu).base (hd.stays _ _ (hu.mono h.sub))⟩,h.strong⟩

theorem Sink.ranking (h : G.Sink T D L X E) {B : Set S} {x : S → Profile A}
    (hb : B ⊆ E) (hr : G.Ranking B E x)
    (hx : ∀ s ∈ B, ∃ b, G.Uses T E L s b ∧ X s b = x s) : G.Ranking B D x := by
  apply hr.reach
  intro s hs J a e
  obtain ⟨b,hu,he⟩ := hx s hs
  have hp := h.preserves hu
  rw [he] at hp
  exact hp.exit (hb.trans h.sub) e

end Game
end SG
