import GameTheory.Prices.Lists

/-! The additional mixtures to be tested after a meeting. They form a
compact family. If the staying component is thin, the set of actions
that amount to departures is constant on the family. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {B J : Set (Joint A)} {i : I} {b : A i}

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem Controller.mono (h : Controller J i) (he : J ⊆ B) : Controller B i :=
  let ⟨a,ha,c,hc,hn⟩ := h
  ⟨a,he ha,c,he hc,hn⟩

theorem Fits.diff (hx : Fits B x) (hy : Fits B y) (hi : x i ≠ y i) : Controller B i := by
  obtain ⟨a,ha⟩ := (joint x).exists_pos
  by_contra hn
  exact hi ((fixed_action hn hx (hx _ ha)).trans (fixed_action hn hy (hx _ ha)).symm)

namespace Game
variable [Fintype S] {G : Game S A} {T D E : Set S} {s : S} {η : ℝ}
  {K U : Set (I → ℝ)} {m : Prop}

def family (G : Game S A) (D : Set S) (s : S) (η : ℝ) (K : Set (I → ℝ))
    (x : Profile A) (m : Prop) : Set (Profile A) :=
  {y | y = x ∨ m ∧ (∃ i, Controller (G.component D s x) i ∧ ¬G.Touched η s K i) ∧
    Fits (G.component D s x) y}

theorem family_self : x ∈ G.family D s η K x m := Or.inl rfl

theorem family_fits (hx : G.Stays D s x) (hy : y ∈ G.family D s η K x m) :
    Fits (G.component D s x) y := by
  rcases hy with rfl|h
  · exact hx.fits
  exact h.2.2

theorem family_stays (hx : G.Stays D s x) (hy : y ∈ G.family D s η K x m) :
    G.Stays D s y := hx.component.stays (family_fits hx hy)

theorem family_compact (G : Game S A) (D : Set S) (s : S) (η : ℝ)
    (K : Set (I → ℝ)) (x : Profile A) (m : Prop) : IsCompact (G.family D s η K x m) := by
  let P := m ∧ (∃ i, Controller (G.component D s x) i ∧ ¬G.Touched η s K i)
  have he : G.family D s η K x m = {x} ∪ ({_y | P} ∩ {y | Fits (G.component D s x) y}) := by
    ext y
    simp only [family,mem_setOf_eq,mem_union,mem_singleton_iff,mem_inter_iff,P,and_assoc]
  rw [he]
  have hc : IsClosed {_y : Profile A | P} := by by_cases h : P <;> simp [h]
  exact isCompact_singleton.union (hc.inter (fits_closed _)).isCompact

theorem family_mono (he : E ⊆ D) (hh : ∀ i, G.Touched η s K i → G.Touched η s U i)
    (hy : y ∈ G.family E s η U x m) : y ∈ G.family D s η K x m := by
  rcases hy with h|⟨hm,⟨i,hi,hn⟩,hf⟩
  · exact Or.inl h
  have ht := Stays.subset G s x he
  exact Or.inr ⟨hm,⟨i,hi.mono ht,mt (hh i) hn⟩,hf.mono ht⟩

theorem family_force (hx : G.Stays D s x) (hm : m → Thin (G.component D s x))
    (hy : y ∈ G.family D s η K x m) :
    G.Stays D s (force y i b) ↔ G.Stays D s (force x i b) := by
  rcases hy with rfl|⟨ha,_,hf⟩
  · rfl
  have hr := (hm ha).rect hx.component.nonempty
  exact (hx.component.force_iff hr hf).trans (hx.component.force_iff hr hx.fits).symm

theorem Cell.not_alone (hc : G.Cell D s B) (hr : Rectangular B)
    (hx : Fits B x) (hi : Controller B i) : ¬G.Alone D s x i := by
  obtain ⟨a,ha,c,hc',hn⟩ := hi
  intro hh
  have he := hh _ (hc.stays (hr.force hx (i:=i) ⟨a,ha,rfl⟩))
  have he' := hh _ (hc.stays (hr.force hx (i:=i) ⟨c,hc',rfl⟩))
  have ht : 0 < (x i).val (a i) := by simp [he]
  simp [he',Law.dirac_ne hn] at ht

end Game
end SG
