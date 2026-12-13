import GameTheory.Prices.Guards

/-! Price a newly discarded state at a point minimizing the coordinate
on the retained compact piece, breaking ties by cost. All comparisons
are made before dividing by the departure probability. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s : S} {i : I} {b : A i}
  {η : ℝ} {C : Smoothing I η} {p y : I → ℝ} {x : Profile A} {z : S → I → ℝ}
  {K U : Set (I → ℝ)}

structure Anchor (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (K : Set (I → ℝ))
    (i : I) (p : I → ℝ) : Prop where
  mem : p ∈ K
  small : ∀ y ∈ K, p i ≤ y i
  cost : ∀ y ∈ K, p i = y i → G.W T C s p ≤ G.W T C s y

theorem anchor_exists (H : G.Scene T C) (hk : IsCompact K) (hn : K.Nonempty)
    (s : S) (i : I) [∀ j, Nonempty (A j)] :
    ∃ p, G.Anchor T C s K i p := by
  obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn hn (continuous_apply i).continuousOn
  have hc : IsClosed {y : I → ℝ | y i = x i} := isClosed_eq (continuous_apply i) continuous_const
  obtain ⟨p,⟨hp,he⟩,hl⟩ := (hk.inter_right hc).exists_isMinOn ⟨x,hx,rfl⟩
    (H.regular s).continuous.continuousOn
  change p i = x i at he
  exact ⟨p,hp,fun _ hy => he.trans_le (hm hy),fun _ hy hh => hl ⟨hy,hh.symm.trans he⟩⟩

theorem Anchor.floor (h : G.Anchor T C s K i p) (hp : p ∈ G.innerBox s η)
    (hy : y ∈ K) (hf : G.Floor η s y i) : G.Floor η s p i :=
  le_antisymm ((h.small y hy).trans_eq hf) (hp.1 i)

theorem Anchor.touched (h : G.Anchor T C s K i p) (hp : p ∈ G.innerBox s η)
    (hh : G.Touched η s K i) : G.Floor η s p i :=
  let ⟨_,hy,hf⟩ := hh
  h.floor hp hy hf

theorem Anchor.cost_le (h : G.Anchor T C s K i p) (hp : p ∈ G.innerBox s η)
    (hy : y ∈ K) (hf : G.Floor η s y i) : G.W T C s p ≤ G.W T C s y :=
  h.cost y hy ((h.floor hp hy hf).trans hf.symm)

theorem change_reprice (G : Game S A) (s : S) (x : Profile A) (z : S → I → ℝ)
    (p : I → ℝ) (he : E ⊆ D) : G.change E s p (fill D p z) x = G.change D s p z x := by
  have hh : fill E p (fill D p z) = fill D p z := by
    funext t
    by_cases ht : t ∈ E
    · rw [fill_in ht,fill_in (he ht)]
    exact fill_out ht
  rw [change,change,hh]

theorem change_reprice_eq (G : Game S A) (s : S) (x : Profile A) (z : S → I → ℝ)
    (he : E ⊆ D) (hi : y i = p i) :
    G.change E s y (fill D p z) x i = G.change D s y z x i := by
  rw [G.change_same E _ _ x hi,G.change_reprice _ _ _ _ he,G.change_same D _ _ x hi.symm]

theorem Anchor.credit (h : G.Anchor T C s K i p) (hp : p ∈ G.innerBox s η)
    (hu : p ∈ U) (hc : G.Credit T C D s U i z)
    (hw : ∀ t ∈ D, G.W T C t p = G.W T C s p) :
    G.Credit T C E s K i (fill D p z) := by
  intro y hy hf t ht _
  have hl := h.cost_le hp hy hf
  by_cases hd : t ∈ D
  · rw [fill_in hd,hw t hd]; exact hl
  rw [fill_out hd]; exact (hc p hu (h.floor hp hy hf) t ht hd).trans hl

theorem Anchor.term (h : G.Anchor T C s K i p) (hp : p ∈ G.innerBox s η)
    (hu : p ∈ U) (hk : U ⊆ K) (he : E ⊆ D) (ht : G.Term D η s U i z x)
    (hs : ¬G.Touched η s K i → ∀ b, G.Stays D s (force x i b) → G.Stays E s (force x i b)) :
    G.Term E η s K i (fill D p z) x := by
  constructor
  · intro y hy b
    apply (G.change_le E s (fill D p z) _ (h.small _ hy)).trans
    rw [G.change_reprice _ _ _ _ he]; exact ht.best p hu b
  · intro hn y hy b hb
    apply (G.change_le E s (fill D p z) _ (h.small _ hy)).trans_lt
    rw [G.change_reprice _ _ _ _ he]
    exact ht.high (fun hi => hn (hi.mono hk)) p hu b (fun hh => hb (hs hn b hh))
  exact fun hi => ht.low ⟨p,hu,h.touched hp hi⟩

end SG.Game
