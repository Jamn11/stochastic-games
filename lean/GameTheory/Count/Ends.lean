import GameTheory.Count.Into

/-! Value of the output count on the two products. At the upper input, only staying in the smaller domain can attain its minimum. -/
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

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem outsideBelow (t) (ht : t ∉ T) (hd : t ∉ P.D) : z t ∈ G.below T C t a :=
  well_sub (h.access t ht hd)

theorem left_zero (hs : s ∈ E) : G.intoCount s (Y s) (fill P.D R.u z) = 0 := by
  have hg := h.gap h.peak
  apply (playerChart A).index_zero (G.stage_map _ _)
  intro x hx hy
  have hn := G.stage_fixed.mp hx
  have hw : G.Prices T η (fill P.D R.u z) := h.prices.fill h.band.web.live
    (fun _ ht => h.seed.box (h.band.sub ht))
  have hb := h.peak.min _ hs _ hy
  have he := hn.transfer h.seed.scene.obs C (h.band.web.live (h.peak.sub hs)) hw
  have hh (t) (ht : t ∉ T) : G.W T C t (fill P.D R.u z t) < b := by
    by_cases hd : t ∈ P.D
    · rw [fill_in hd,h.seed.value t (h.band.sub hd)]; exact hg.1
    rw [fill_out hd]; exact h.cheaper _ ht (fun he => hd (h.peak.sub he))
  obtain ⟨t,ht⟩ := (G.trans s x).exists_pos
  have hf := he.rigid h.seed.scene.obs.pos (h.base.trans hg.1.le)
    (fun _ _ ht => (hh _ ht).le) hb ht
  exact (hh t hf.1).ne hf.2.2

theorem left (hs : s ∈ E) {y} (hy : y ∈ U) :
    G.intoCount s (Y s) (fill P.D y z) = 0 := by
  have hh (t) (ht : t ∈ P.D) := (h.sides.meet _ ht).left
  rw [← h.left_zero hs]
  apply into_path h.seed.scene (h.band.web.live (h.peak.sub hs))
    (h.base.trans (h.band.lower h.seed).le) (h.sides.meet _ (h.peak.sub hs)).right
    (h.prices.fill h.band.web.live (fun _ ht => ((hh _ ht).sub hy).1))
    (h.prices.fill h.band.web.live (fun _ ht => ((hh _ ht).sub h.band.here).1))
  intro t ht
  by_cases hd : t ∈ P.D
  · rw [fill_in hd,fill_in hd]
    exact ((hh _ hd).path.joinedIn _ hy _ h.band.here).mono (hh _ hd).sub
  rw [fill_out hd,fill_out hd]
  exact JoinedIn.refl (h.outsideBelow t ht hd)

theorem right_value (hs : s ∈ E) :
    G.intoCount s (Y s) z = G.stayingCount E s v z := by
  unfold stayingCount intoCount
  have hp := h.pit hs
  have hm := hp.part
  rw [h.filled] at hm ⊢
  symm
  apply (playerChart A).index_congr (G.stage_map _ _) hm
  intro x hx
  constructor
  · intro ht
    rw [ht.earn h.ref]
    exact h.peak.mem _ hs
  intro hy
  have he := hp.toSite.stays (x:=x)
  rw [h.filled] at he
  exact he (G.stage_fixed.mp hx) ((h.peak.value _ hs).trans_le (h.peak.min _ hs _ hy))

theorem right (hs : s ∈ E) {y} (hy : ∀ t ∈ P.D, y ∈ Y t) :
    G.intoCount s (Y s) (fill P.D y z) = G.stayingCount E s v z := by
  have hh (t) (ht : t ∈ P.D) := (h.sides.meet _ ht).right
  rw [← h.right_value hs]
  apply into_path h.seed.scene (h.band.web.live (h.peak.sub hs))
    (h.base.trans (h.band.lower h.seed).le) (hh _ (h.peak.sub hs))
    (h.prices.fill h.band.web.live (fun _ ht => ((hh _ ht).sub (hy _ ht)).1)) h.prices
  intro t ht
  by_cases hd : t ∈ P.D
  · rw [fill_in hd]
    exact ((hh _ hd).path.joinedIn _ (hy _ hd) _ (h.upper t hd)).mono (hh _ hd).sub
  rw [fill_out hd]
  exact JoinedIn.refl (h.outsideBelow t ht hd)

end Launch

end Game
end SG
