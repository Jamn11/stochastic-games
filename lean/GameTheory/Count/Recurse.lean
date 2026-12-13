import GameTheory.Count.Cells

/-! Construct the recursive input with all nonzero components and the standard synchronized rate. The child returns a common opposite component for a nonempty subset. -/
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

variable {X : Reps S A}

def child (G : Game S A) (E : Set S) (v : I → ℝ) (b a : ℝ)
    (z : S → I → ℝ) (X : Reps S A) : Run S A :=
  ⟨E,v,b,a,z,fun s => ↑(G.activeCells E s v z),X,fun t _ _ => G.schedule t⟩

structure Return (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (U : Set (I → ℝ)) (Y : S → Set (I → ℝ)) (p d : I → ℝ)
    (E : Set S) (v : I → ℝ) (b : ℝ) (z : S → I → ℝ)
    (X : Reps S A) (Q : Crew S A) (V : Set (I → ℝ)) : Prop
    extends G.Launch T C R P a U Y p d E v b z where
  start : G.Seed T C (G.child E v b a z X)
  finish : G.Band T C (G.child E v b a z X) Q a V

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem recursive : ∃ X, G.Seed T C (G.child E v b a z X) := by
  have he (s) (hs : s ∈ E) (B) (hb : B ∈ G.activeCells E s v z) :=
    (h.pit hs).choose (active_iff.mp hb).1 (active_iff.mp hb).2
  letI : Nonempty (Profile A) := ⟨point (Classical.arbitrary (Joint A))⟩
  choose! X u hx hh using he
  refine ⟨X,h.seed.scene,h.valid h.peak,(h.gap h.peak).2,h.ref,h.peak.value,
    fun _ hs => h.pit hs,?_,?_,Rates.standard h.seed.scene.obs.bounded.normal T,
    fun _ hs hn => h.positive hs hn,?_,?_,?_⟩
  · intro s hs y hy
    apply h.peak.min s hs y
    rw [h.above hs]
    exact hy
  · intro s hs
    have hm := h.sides.meet s (h.peak.sub hs)
    exact Or.inr ⟨p,h.sides.box s (h.peak.sub hs),hm.level,hm.critical (h.seed.scene.regular s)⟩
  · intro s B hu
    exact ⟨(active_iff.mp hu.2.2).1,hx s hu.1 B hu.2.2⟩
  · intro s B hu
    exact (hh s hu.1 B hu.2.2).source
  intro s B hu
  exact (hh s hu.1 B hu.2.2).deter

theorem recurse (ih : ∀ R' : Run S A, G.Seed T C R' → R'.top = a → G.Finished T C R') :
    ∃ X Q V, G.Return T C R P a U Y p d E v b z X Q V := by
  obtain ⟨X,hx⟩ := h.recursive
  obtain ⟨Q,V,hv⟩ := ih _ hx rfl
  exact ⟨X,Q,V,h,hx,hv⟩

end Launch

namespace Return
variable (h : G.Return T C R P a U Y p d E v b z X Q V)
include h

theorem sub : Q.D ⊆ P.D := h.finish.sub.trans h.peak.sub

theorem same (hs : s ∈ Q.D) : V = Y s :=
  ((h.finish.front s hs).basin.eq h.finish.here).trans (h.above (h.finish.sub hs)).symm

theorem meet (hs : s ∈ Q.D) : G.Meets T C s a U V p := by
  rw [h.same hs]
  exact h.sides.meet s (h.sub hs)


end Return

end Game
end SG
