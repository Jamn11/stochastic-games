import GameTheory.Count.Recurse

/-! Approach the common credit along the opposite ray. All upper representatives become feasible on the old domain, with the same common exterior prices as the lower representatives. -/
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

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem fill_again (hd : E ⊆ D) : fill E p (fill D p z) = fill D p z := by
  funext t
  by_cases ht : t ∈ E
  · rw [fill_in ht,fill_in (hd ht)]
  exact fill_out ht

namespace Return
variable (h : G.Return T C R P a U Y p d E v b z X Q V)
include h

theorem revalue (hu : G.Uses T Q.D (G.child E v b a z X).L s J)
    {y} (hy : ∀ t ∈ P.D, y ∈ Y t) :
    G.Deter Q.D s p (fill P.D y z) (Q.X s J) := by
  have hm := h.meet hu.1
  have hb : G.InAll P.D η y := fun _ ht => ((h.sides.meet _ ht).right.sub (hy _ ht)).1
  apply h.finish.move h.start hu hm.there hm.level (hm.critical (h.seed.scene.regular s))
    (h.prices.fill h.band.web.live hb)
  intro t ht _
  change fill P.D y z t ∈ G.basin T C t a (z t)
  by_cases hd : t ∈ P.D
  · rw [fill_in hd,h.inside hd]; exact hy t hd
  rw [fill_out hd,h.outside ht hd]
  exact h.access t ht hd

theorem nearUpper :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ P.D, p + r • (-d) ∈ Y t :=
  (Set.toFinite P.D).eventually_all.mpr h.sides.upper

theorem lift (hu : G.Uses T Q.D (G.child E v b a z X).L s J) :
    G.Feasible P.D s p z (Q.X s J) := by
  have hx := h.finish.web.stays s J hu
  have hf := fill_limit P.D (line_tendsto p (-d)) (tendsto_const_nhds (x:=z))
  have he := fill_limit Q.D (tendsto_const_nhds (x:=p)) hf
  rw [fill_again h.sub] at he
  refine feasible_iff.mpr ⟨hx.mono h.sub,?_⟩
  intro i c
  apply le_of_tendsto_of_tendsto
    (G.compare_limit s (tendsto_const_nhds (x:=Q.X s J)) he i c)
    (tendsto_pi_nhds.mp (G.earn_limit s (tendsto_const_nhds (x:=Q.X s J)) he) i)
  exact h.nearUpper.mono fun r hr => (feasible_iff.mp (h.revalue hu hr).feasible).2 i c

theorem raised (hu : G.Uses T Q.D (G.child E v b a z X).L s J) :
    G.Simple P.D s p z (G.component P.D s (Q.X s J)) :=
  h.simple (h.sub hu.1) (h.lift hu)

theorem original (hu : G.Uses T Q.D (G.child E v b a z X).L s J) :
    J = {c ∈ G.component P.D s (Q.X s J) | G.Pure E s c} := by
  have hh := h.raised hu
  have hc := (h.start.label _ _ (hu.mono h.finish.sub)).1
  exact (hc.eq (h.finish.fits _ _ hu)).trans (hh.cell.restrict hh.thin h.peak.sub
    (h.lift hu).stays.fits ((h.finish.web.stays _ _ hu).mono h.finish.sub))

theorem thin (hu : G.Uses T Q.D (G.child E v b a z X).L s J) : Thin J :=
  (h.raised hu).thin.sub (fun _ hc => (show _ ∈ {c ∈ G.component P.D s (Q.X s J) |
    G.Pure E s c} from (h.original hu) ▸ hc).1)

end Return

end Game
end SG
