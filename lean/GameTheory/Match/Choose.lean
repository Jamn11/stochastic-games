import GameTheory.Match.Sign

/-! Choose from the lower side unless a controller points positively along the lower ray. The sign rule switches the common rate coordinate by coordinate, independently of the label and state. -/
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

omit [∀ i, Nonempty (A i)] in
theorem family_trans {y r : Profile A} {m : Prop} (hs : G.Stays D s r)
    (hx : x ∈ G.family D s η K r m) (hy : y ∈ G.family D s η K x m) :
    y ∈ G.family D s η K r m := by
  rcases hy with rfl|⟨hm,hh,hf⟩
  · exact hx
  have he := hs.component.eq (family_fits hs hx)
  right
  rw [he]
  exact ⟨hm,hh,hf⟩

namespace Pairing
variable (h : G.Pairing T C R P a U Y p d E v b z X Q V s B J L)
include h

theorem old_label (hx : Fits L x) : Fits B x := by
  have hh := h.oldUse.mono h.band.sub
  exact hx.mono (h.shape.cell.sub (h.seed.label _ _ hh).1 h.band.sub
    h.lowFits (h.band.fits _ _ h.oldUse))

theorem choose : ∃ x, x ∈ G.family P.D s η (closure U) (P.X s B) True ∧
    x ∈ G.family Q.D s η (closure V) (Q.X s J) True ∧
    G.Source T C Q.D (switchRates Q.δ P.δ (fun i => 0 < d i)) s x := by
  by_cases he : ∃ i, Controller L i ∧ 0 < d i
  · obtain ⟨i,hi,hd⟩ := he
    refine ⟨_,h.lower_flexible hi hd h.highFits,family_self,?_⟩
    apply (h.finish.source _ _ h.new).shrink Subset.rfl
    intro j hj t
    have heq := h.shape.thin i j hi (hj.mono h.upper_sub)
    subst j
    exact (if_pos hd).symm
  refine ⟨P.X s B,family_self,?_,?_⟩
  · by_cases hh : P.X s B = Q.X s J
    · exact Or.inl hh
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
    have hc := h.lowFits.diff h.highFits hi
    exact h.upper_flexible hc (lt_of_le_of_ne (le_of_not_gt (fun h' => he ⟨i,hc,h'⟩))
      (h.nz hc)) h.lowFits
  apply (h.band.source _ _ h.oldUse).shrink h.sub
  intro i hi t
  have hh := hi.mono ((Stays.subset G s _ h.sub).trans h.lower_eq.subset)
  exact (if_neg (show ¬ 0 < d i from fun h' => he ⟨i,hh,h'⟩)).symm

theorem lower_book :
    G.Book T C P.D s (closure U) (P.X s B) (P.Z s B) True :=
  h.band.widen h.oldUse (by rw [h.lower_eq]; exact h.shape.thin)

theorem upper_book :
    G.Book T C Q.D s (closure V) (Q.X s J) (Q.Z s J) True :=
  h.finish.widen h.new (h.shape.thin.sub h.upper_sub)

theorem lower_family {y : Profile A} (hx : x ∈ G.family P.D s η (closure U) (P.X s B) True)
    (hy : y ∈ G.family Q.D s η (closure U ∪ closure V) x True) :
    y ∈ G.family P.D s η (closure U) (P.X s B) True :=
  family_trans h.lower_book.stays hx
    (family_mono h.sub (fun _ ht => ht.mono subset_union_left) hy)

theorem upper_family {y : Profile A} (hx : x ∈ G.family Q.D s η (closure V) (Q.X s J) True)
    (hy : y ∈ G.family Q.D s η (closure U ∪ closure V) x True) :
    y ∈ G.family Q.D s η (closure V) (Q.X s J) True :=
  family_trans h.upper_stays hx
    (family_mono Subset.rfl (fun _ ht => ht.mono subset_union_right) hy)

end Pairing

end Game
end SG
