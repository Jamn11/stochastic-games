import GameTheory.Local.Stage

/-! One prescribed product per possible destination suffices for the
communication list at a state. Indexing by B gives at most |B| products
and permits duplicate padding. -/
noncomputable section
open Set Finset Function
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A} {T : Set S}

namespace Game

def ListedMoves (G : Game S A) (B : Set S) (L : S → B → Profile A) (s t : S) : Prop :=
  s ∈ B ∧ t ∈ B ∧ ∃ j : B, 0 < (G.trans s (L s j)).val t

def FiniteLive (G : Game S A) (T : Set S) (m : S → I → ℝ) :=
  ∃ (B : Set S) (v : I → ℝ) (x : S → Profile A) (p : Law S),
    B.Nonempty ∧ B ⊆ Tᶜ ∧ (∀ s, 0 < p.val s → s ∈ B) ∧
    G.Invariant x p ∧ (∀ s ∈ B, G.Legal B m v 0 s (x s)) ∧
    (∀ i, p.avg (fun s => (joint (x s)).avg fun a => G.r s a i) = v i) ∧
    ∀ e : ℝ, 0 < e → ∃ L : S → B → Profile A,
      (∀ s ∈ B, ∀ j : B, G.Legal B m v e s (L s j)) ∧
      ∀ s ∈ B, ∀ t ∈ B, Relation.ReflTransGen (G.ListedMoves B L) s t

theorem finiteLive_iff {m : S → I → ℝ} : G.FiniteLive T m ↔ G.StaysSome T m := by
  constructor
  · rintro ⟨B,v,x,p,hb,ht,hp,hi,hl,hv,hh⟩
    refine ⟨B,ht,v,hb,?_,x,p,hp,hi,hl,hv⟩
    intro e he s hs t h'
    obtain ⟨L,hL,hc⟩ := hh e he
    apply Relation.ReflTransGen.mono _ (hc s hs t h')
    rintro u z ⟨hu,_,j,hj⟩
    exact ⟨hu,L u j,hL _ hu j,hj⟩
  rintro ⟨B,ht,v,hb,hh,x,p,hp,hi,hl,hv⟩
  refine ⟨B,v,x,p,hb,ht,hp,hi,hl,hv,?_⟩
  intro e he
  have choose (s : S) (j : B) : ∃ y, (s ∈ B → G.Legal B m v e s y) ∧
      (G.Arrow B m v e s j.val → 0 < (G.trans s y).val j.val) := by
    by_cases h : G.Arrow B m v e s j.val
    · obtain ⟨_,y,hy,hz⟩ := h
      exact ⟨y,fun _ => hy,fun _ => hz⟩
    refine ⟨x s,fun hs => ⟨(hl s hs).1,fun i b => ?_⟩,fun h' => (h h').elim⟩
    exact ((hl s hs).2 i b).trans (add_le_add le_rfl he.le)
  choose L hL hkeep using choose
  refine ⟨L,fun _ hs j => hL _ j hs,?_⟩
  intro s hs t h'
  apply Relation.ReflTransGen.mono _ (hh e he s hs t h')
  intro u z h
  obtain ⟨hu,y,hy,hz⟩ := h
  have ht' : z ∈ B := G.stays_iff.mp hy.1 z hz
  exact ⟨hu,ht',⟨z,ht'⟩,hkeep _ ⟨z,ht'⟩ ⟨hu,y,hy,hz⟩⟩

end Game
end SG
