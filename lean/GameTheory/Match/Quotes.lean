import GameTheory.Match.Choose

/-! For each coordinate minimize over the union of the two closures, breaking ties by cost. Transport that side's prices and guards to the full piece. -/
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

namespace Pairing
variable (h : G.Pairing T C R P a U Y p d E v b z X Q V s B J L)
include h

theorem return_access (i) (hc : a < c) : G.Access T C R Q.D c (Q.Z s J i) := by
  intro t ht hn
  have hu : Q.Z s J i t ∈ G.basin T C t a (z t) := h.finish.access _ _ h.new i t ht hn
  by_cases hd : t ∈ P.D
  · rw [h.inside hd] at hu
    exact h.later hd hc (Or.inr (subset_closure hu))
  rw [h.outside ht hd] at hu
  exact well_mono hc.le hu

theorem quote (hl : x ∈ G.family P.D s η (closure U) (P.X s B) True)
    (hr : x ∈ G.family Q.D s η (closure V) (Q.X s J) True) (i) :
    ∃ w, G.Prices T η w ∧ G.Credit T C Q.D s (closure U ∪ closure V) i w ∧
      (∀ y ∈ G.family Q.D s η (closure U ∪ closure V) x True,
        G.Term Q.D η s (closure U ∪ closure V) i w y) ∧
      ∀ c, a < c → G.Access T C R Q.D c w := by
  have hm := h.meet h.old.1
  obtain ⟨q,hq⟩ := anchor_exists h.seed.scene (hm.left.close.union hm.right.close)
    ⟨p,Or.inl hm.here⟩ s i
  rcases hq.mem with hu|hu
  · have hf := h.band.front s h.oldUse.1
    have hb := hf.box q hu
    have hp := hb _ h.oldUse.1
    have hk := h.lower_book
    refine ⟨_,(hk.prices i).fill hf.live hb,
      hq.credit hp hu (hk.cost i) (hf.equal q hu),?_,?_⟩
    · intro y hy
      have hy' := h.lower_family hl hy
      have ht := family_fits hk.stays hy'
      rw [h.lower_eq] at ht
      exact hq.term hp hu subset_union_left h.sub (hk.holds _ hy' i) (fun _ =>
        h.keep_action ht (family_stays h.upper_stays (h.upper_family hr hy)) (h.anchor_side hq hu))
    intro c hc
    exact ((h.band.access _ _ h.oldUse i).mono hc.le).fill
      (fun _ ht => h.later ht hc (Or.inl hu)) Q.D
  have hf := h.finish.front s h.old.1
  have hb := hf.box q hu
  have hp := hb _ h.old.1
  have hk := h.upper_book
  refine ⟨_,(hk.prices i).fill hf.live hb,
    hq.credit hp hu (hk.cost i) (hf.equal q hu),?_,?_⟩
  · exact fun _ hy => hq.term hp hu subset_union_right Subset.rfl
      (hk.holds _ (h.upper_family hr hy) i) (fun _ _ => id)
  intro c hc
  apply (h.return_access i hc).fill
  intro t ht
  apply h.later (h.sub ht) hc
  right
  rw [← h.same ht]; exact hu

theorem combine :
    ∃ x Z, Fits B x ∧ G.Source T C Q.D (switchRates Q.δ P.δ (fun i => 0 < d i)) s x ∧
      G.Book T C Q.D s (closure U ∪ closure V) x Z True ∧
      ∀ i c, a < c → G.Access T C R Q.D c (Z i) := by
  obtain ⟨x,hl,hr,hs⟩ := h.choose
  choose Z hp hc ht ha using h.quote hl hr
  have hx := family_fits h.lower_book.stays hl
  rw [h.lower_eq] at hx
  have he := family_stays h.upper_stays hr
  refine ⟨x,Z,h.old_label hx,hs,⟨he,hp,hc,fun _ hy i => ht i _ hy,
    fun hn => (hn trivial).elim,?_⟩,ha⟩
  intro _
  exact h.shape.thin.sub ((Stays.subset G s x h.sub).trans (h.shape.cell.eq hx).symm.subset)

end Pairing

end Game
end SG
