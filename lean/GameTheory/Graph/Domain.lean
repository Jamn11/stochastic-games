import GameTheory.Occupation.Reduction

/-! Domains are unions of communication classes. A marked class uses
a fixed departure law, shared by all its states. Ordinary-state lists
are indexed by the components at the start of a continuation. -/
noncomputable section
open Set Function Filter Topology Relation
open scoped Classical
namespace SG
abbrev Labels {I : Type} (S : Type) (A : I → Type) := S → Set (Set (Joint A))
abbrev Reps {I : Type} (S : Type) (A : I → Type) [∀ i, Fintype (A i)] :=
  S → Set (Joint A) → Profile A

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s t : S} {L : Labels S A} {X : Reps S A}
  {B : Set (Joint A)} {η w : ℝ} {C : Smoothing I η} {v : I → ℝ}

def Marked (G : Game S A) (T : Set S) (s : S) := ∃ q, G.Mark T (G.cluster T s) q

def route (G : Game S A) (T : Set S) (s : S) : Law S :=
  if h : G.Marked T s then h.choose else Law.dirac s

theorem Marked.spec (h : G.Marked T s) : G.Mark T (G.cluster T s) (G.route T s) := by
  rw [route,dif_pos h]
  exact h.choose_spec

theorem marked_eq (ht : t ∈ G.cluster T s) : G.Marked T t ↔ G.Marked T s := by
  unfold Marked
  rw [cluster_eq ht]

theorem Marked.route_eq (h : G.Marked T s) (ht : t ∈ G.cluster T s) :
    G.route T t = G.route T s := by
  have h' := (marked_eq ht).mpr h
  rw [route,route,dif_pos h,dif_pos h']
  have hx : (fun q => G.Mark T (G.cluster T t) q) = (fun q => G.Mark T (G.cluster T s) q) := by rw [cluster_eq ht]
  exact (show ∀ {P Q : Law S → Prop} (h : ∃ x, P x) (h' : ∃ x, Q x), P = Q → h.choose = h'.choose from by
    intro P Q h h' hh; subst Q; rfl) h' h hx

structure Domain (G : Game S A) (T D : Set S) : Prop where
  nonempty : D.Nonempty
  live : D ⊆ Tᶜ
  whole : ∀ s ∈ D, G.cluster T s ⊆ D

structure Valid (G : Game S A) (T D : Set S) : Prop extends G.Domain T D where
  routes : ∀ s ∈ D, G.Marked T s → (G.route T s).On D

def Uses (G : Game S A) (T D : Set S) (L : Labels S A) (s : S) (B : Set (Joint A)) :=
  s ∈ D ∧ ¬G.Marked T s ∧ B ∈ L s

structure Listed (G : Game S A) (T D : Set S) (L : Labels S A) (X : Reps S A) : Prop
    extends G.Valid T D where
  list : ∀ s ∈ D, ¬G.Marked T s → (L s).Nonempty
  stays : ∀ s B, G.Uses T D L s B → G.Stays D s (X s B)

theorem Uses.mono (h : G.Uses T D L s B) (hd : D ⊆ E) : G.Uses T E L s B :=
  ⟨hd h.1,h.2⟩

theorem Domain.self (h : G.Domain T D) (hs : s ∈ D) : s ∈ G.cluster T s :=
  G.self_cluster (h.live hs)

theorem Domain.pool (h : G.Domain T D) (hc : G.ClassSet T D) : G.Pool T D :=
  ⟨hc,fun _ hs => Subset.antisymm (h.whole _ hs) (hc.sub hs)⟩

theorem Valid.ordinary (h : G.Valid T D) (hc : G.Pool T D) (hs : s ∈ D) :
    ¬ G.Marked T s := by
  intro hm
  obtain ⟨t,ht⟩ := (G.route T s).exists_pos
  have hh := h.routes s hs hm t ht
  exact hm.spec.out _ ht (by rw [hc.full s hs]; exact hh)

theorem Valid.global [∀ i, Nonempty (A i)] (H : G.Obstruction T η)
    (h : G.Bottom T C v w) : G.Valid T Tᶜ :=
  ⟨⟨H.live,Set.Subset.rfl,fun _ _ => G.cluster_live _ _⟩,
    fun _ _ hm _ ht => hm.spec.live H h ht⟩

theorem Domain.highest (h : G.Domain T D) {i : I} (he : G.Highest D E i)
    (hne : E.Nonempty) : G.Domain T E := by
  refine ⟨hne,he.1.trans h.live,fun s hs t ht => ?_⟩
  exact (he.2 s hs t (h.whole _ (he.1 hs) ht)).2 (congrFun (cluster_level ht) i)

theorem Valid.highest (h : G.Valid T D) {i : I} (he : G.Highest D E i)
    (hne : E.Nonempty) : G.Valid T E := by
  refine ⟨h.toDomain.highest he hne,fun s hs hm t ht => ?_⟩
  have hr := h.routes s (he.1 hs) hm
  exact (he.2 s hs t (hr t ht)).2 (Law.eq_upper (fun u hu => (he.2 s hs u (hr u hu)).1)
    (hm.spec.floor (h.self (he.1 hs)) i) ht)

end Game
end SG
