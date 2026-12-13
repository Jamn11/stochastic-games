import GameTheory.Count.Equal

/-! Decomposition of the staying count over the nonzero components. Here every such component at the saddle contributes exactly one. -/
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

def activeCells (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) :=
  Finset.univ.filter (fun B => G.Cell D s B ∧ G.count D s v z B ≠ 0)

theorem active_iff : B ∈ G.activeCells D s v z ↔ G.Cell D s B ∧ G.count D s v z B ≠ 0 := by
  simp [activeCells]

theorem count_sum (hp : Part (fixed (G.stageMap s (fill D v z))) (G.Stays D s)) :
    G.stayingCount D s v z = ∑ B ∈ G.activeCells D s v z, G.count D s v z B := by
  let F := G.stageMap s (fill D v z)
  let L := Finset.univ.filter (G.Cell D s)
  have hL (B) : B ∈ L ↔ G.Cell D s B := by simp [L]
  have ha (B) (hb : B ∈ L) : Part (fixed F) (Fits B) := by
    have hc := (hL _).mp hb
    exact (hp.localize (fun x hx => hc.part x hx.2 |>.mono fun _ he hy => he hy.2)).congr
      (fun _ _ => ⟨And.right,fun hf => ⟨hc.stays hf,hf⟩⟩)
  have hh := (playerChart A).index_sum (G.stage_map _ _) Fits L ha
    (fun _ hi _ hj _ _ hx hy => ((hL _).mp hi).unique ((hL _).mp hj) hx hy)
  have he (x) (_ : F x = x) : G.Stays D s x ↔ ∃ B ∈ L, Fits B x := by
    exact ⟨fun hx => ⟨_,(hL _).mpr hx.component,hx.fits⟩,fun ⟨_,hb,hx⟩ =>
      ((hL _).mp hb).stays hx⟩
  refine ((playerChart A).index_congr (G.stage_map _ _) hp he).trans (hh.2.trans ?_)
  symm
  apply Finset.sum_subset
  · exact fun _ hb => (hL _).mpr (active_iff.mp hb).1
  intro B hb hn
  exact by_contra fun h' => hn (active_iff.mpr ⟨(hL _).mp hb,h'⟩)

theorem count_card (hp : Part (fixed (G.stageMap s (fill D v z))) (G.Stays D s))
    (ho : ∀ B ∈ G.activeCells D s v z, G.count D s v z B = 1) :
    G.stayingCount D s v z = ↑(G.activeCells D s v z).card := by
  rw [count_sum hp]
  exact (Finset.sum_congr rfl ho).trans (by simp)

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem active (hs : s ∈ P.D) (hb : B ∈ G.activeCells P.D s p z) :
    G.Simple P.D s p z B := by
  obtain ⟨hc,hn⟩ := active_iff.mp hb
  obtain ⟨x,hx,hx'⟩ := (playerChart A).index_exists (G.stage_map _ _) hn
  have ht := hc.stays hx'
  rw [hc.eq hx']
  exact h.simple hs (feasible_iff.mpr ⟨ht,G.stage_fixed.mp hx⟩)

theorem represented (hu : G.Uses T P.D R.L s B) :
    G.component P.D s (P.X s B) ∈ G.activeCells P.D s p z := by
  have hh := h.simple hu.1 (h.lower hu)
  exact active_iff.mpr ⟨hh.cell,hh.count.2.trans_ne one_ne_zero⟩

theorem card (hs : s ∈ P.D) :
    G.stayingCount P.D s p z = ↑(G.activeCells P.D s p z).card :=
  count_card (h.part hs) (fun _ hb => (h.active hs hb).count.2)

theorem positive (hs : s ∈ E) (hn : ¬G.Marked T s) : (G.activeCells E s v z).Nonempty := by
  obtain ⟨B,hb⟩ := h.band.web.list _ (h.peak.sub hs) hn
  have hu : G.Uses T P.D R.L s B := ⟨h.peak.sub hs,hn,hb⟩
  have hv : 0 < (G.activeCells P.D s p z).card := Finset.card_pos.mpr ⟨_,h.represented hu⟩
  by_contra he
  have hh := h.count_eq hs
  rw [count_sum (h.pit hs).part,Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty,
    h.card (h.peak.sub hs)] at hh
  exact hv.ne' (counts_cast_injective (hh.symm.trans Nat.cast_zero.symm))

end Launch

end Game
end SG
