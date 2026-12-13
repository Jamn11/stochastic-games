import GameTheory.Meeting.Move

/-! The minima on the opposite sides lie strictly above the old minimum. The states where their values are greatest share a single minimizing point. -/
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

structure Junction (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (U : Set (I → ℝ)) (Y : S → Set (I → ℝ)) (p d : I → ℝ) :
    Prop where
  seed : G.Seed T C R
  band : G.Band T C R P a U
  sides : G.Sides T C P.D a U Y p d
  lt : a < R.top

structure Peak (G : Game S A) (T : Set S) (C : Smoothing I η)
    (D : Set S) (Y : S → Set (I → ℝ)) (E : Set S) (v : I → ℝ) (b : ℝ) : Prop where
  sub : E ⊆ D
  nonempty : E.Nonempty
  mem : ∀ s ∈ E, v ∈ Y s
  value : ∀ s ∈ E, G.W T C s v = b
  min : ∀ s ∈ E, ∀ y ∈ Y s, b ≤ G.W T C s y
  smaller : ∀ t ∈ D, t ∉ E → ∃ y ∈ Y t, G.W T C t y < b

namespace Junction
variable (h : G.Junction T C R P a U Y p d)
include h

theorem later (hs : s ∈ P.D) (hc : a < c) :
    closure U ∪ closure (Y s) ⊆ G.basin T C s c (R.r s) := by
  rw [h.seed.ref _ (h.band.sub hs)]
  exact ((h.sides.island hs).larger h.seed.scene
    (Or.inl (subset_closure h.band.here)) hc).2

theorem earlier (hs : s ∈ P.D) (hv : v ∈ Y s) : R.w < G.W T C s v := by
  have hm := h.sides.meet s hs
  have hp := h.band.sub hs
  have hu := h.seed.basin hp h.seed.lt
  have ht : v ∈ G.basin T C s R.top R.u := by
    rw [← h.seed.ref _ hp]
    exact h.later hs h.lt (Or.inr (subset_closure hv))
  have hr : R.u ∈ G.basin T C s R.top R.u :=
    well_self ⟨h.seed.box hp,(h.seed.value _ hp).trans_lt h.seed.lt⟩
  apply (h.seed.min _ hp _ ht).lt_of_ne
  intro he
  have hh := h.seed.value _ hp
  have hf := h.seed.scene.at_min hu hr (fun _ hy => hh.trans_le (h.seed.min _ hp _ hy))
  have hg := h.seed.scene.at_min hu ht (fun _ hy => he.symm.trans_le (h.seed.min _ hp _ hy))
  have he' := h.seed.scene.unique hf hg (hh.trans he)
  exact hm.ne (hm.left.unique hm.right (he' ▸ h.band.here) hv)

theorem peak : ∃ E v b, G.Peak T C P.D Y E v b := by
  have hi (s) (hs : s ∈ P.D) := (h.sides.meet s hs).right.minimum
  choose! u hu hm using hi
  let F := fun s => G.W T C s (u s)
  letI : Nonempty P.D := h.band.web.nonempty.to_subtype
  obtain ⟨⟨s,hs⟩,hmx⟩ := maximum_attained (fun t : P.D => F t)
  have hh {t} (ht : t ∈ P.D) : F t ≤ F s := (le_maximum (fun t : P.D => F t) ⟨t,ht⟩).trans_eq hmx
  let E := {t ∈ P.D | F t = F s}
  have hd (t) (ht : t ∈ E) : u s = u t := by
    have hx (t) (ht : t ∈ P.D) := h.seed.scene.at_min (h.sides.meet t ht).right
      (hu _ ht) (hm _ ht)
    exact h.seed.scene.unique (hx s hs) (hx t ht.1) ht.2.symm
  refine ⟨E,u s,F s,fun _ ht => ht.1,⟨s,hs,rfl⟩,?_,?_,?_,?_⟩
  · intro t ht; rw [hd t ht]; exact hu t ht.1
  · intro t ht; rw [hd t ht]; exact ht.2
  · intro t ht y hy
    exact ht.2.symm.trans_le (hm _ ht.1 _ hy)
  intro t ht hn
  exact ⟨u t,hu t ht,(hh ht).lt_of_ne (fun he => hn ⟨ht,he⟩)⟩

theorem gap (k : G.Peak T C P.D Y E v b) : R.w < b ∧ b < a := by
  obtain ⟨s,hs⟩ := k.nonempty
  have hv := k.mem _ hs
  exact ⟨(h.earlier (k.sub hs) hv).trans_eq (k.value _ hs),
    (k.value _ hs).symm.trans_lt ((h.sides.meet _ (k.sub hs)).right.sub hv).2⟩

theorem base : -(η^2/8) ≤ R.w := by
  obtain ⟨s,hs⟩ := h.band.web.nonempty
  exact (h.seed.scene.obs.lower C (h.band.web.live hs) (h.seed.box (h.band.sub hs))).trans_eq
    (h.seed.value _ (h.band.sub hs))

end Junction

end Game
end SG
