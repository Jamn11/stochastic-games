import GameTheory.Variation.Guard

/-! A low-player comparison that was weak at the original product is
safe throughout the variation. An originally strict one cannot bind at
a product that still contains the original supports. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i j : I} {b : A i}
  {η a : ℝ} {C : Smoothing I η} {x y : Profile A}
  {U : Set (I → ℝ)} {Z : Quotes S I} {p : I → ℝ}

namespace Variation
variable (h : G.Variation T C D s a U x Z j)
include h

theorem stable (hy : Fits (G.component D s x) y) (hi : G.Touched η s (closure U) i)
    (hf : G.Floor η s p i) (he : G.change D s p (Z i) (force x i b) i = 0) :
    G.change D s p (Z i) (force y i b) i ≤ 0 := by
  have hh := ((G.multi_change D s p (Z i) i).at_force i b).rivals
    (fixed_rivals h.thin h.control h.book.stays.fits hy)
  rw [hh]
  apply Law.upper_pos
  intro c hc
  have hu := h.book.stays.component
  exact (h.book.fresh id).pair h.solo i hi _ hf _ he j h.high _
    ((hu.force_iff (h.thin.rect hu.nonempty) h.book.stays.fits).mpr (hy.option hc))

variable [∀ i, Nonempty (A i)]
theorem strict_high (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hi : ¬ G.Touched η s (closure U) i) (hp : p ∈ closure U) :
    G.Strict D s p (Z i) y i := by
  have hf := h.front
  have hs := h.book.stays.component.stays hy
  intro b hb
  exact hf.high (fun hh => hi (hh.mono subset_closure)) hs (h.book.prices i) (h.cheap i)
    (fun _ hh => h.guard hy hw (hh.mono subset_closure)) hb
    (fun q hq => hw q (subset_closure hq) i b) hp
    ((hw p hp).cap hs hf.scene.obs.pos.le hf.live (hf.box _ hp) h.book.prices)

theorem binding (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hex : Extends y x) (hi : G.Touched η s (closure U) i)
    (hb : ¬ G.Stays D s (force y i b)) (hp : G.Floor η s p i)
    (he : G.change D s p (Z i) (force y i b) i = 0) :
    G.change D s p (Z i) (force x i b) i = 0 := by
  have hf := h.front
  have hs := h.book.stays.component.stays hy
  obtain ⟨u,hu,hu',hm⟩ := (h.touch i hi).minimum hf.basin
  have ht := (hw u (subset_closure hu)).cap hs hf.scene.obs.pos.le hf.live
    (hf.box _ (subset_closure hu)) h.book.prices
  have he' := (G.change_same D s (Z i) (force y i b) (hu'.trans hp.symm)).trans he
  have hr (t : S) := hf.rigid (t:=t) hu hu' hm hs ht (h.book.prices i)
    (h.book.cost i _ (subset_closure hu) hu')
    (fun _ hh => h.guard hy hw (hh.mono subset_closure)) hb he'
  apply sub_eq_zero.mpr
  let q := G.trans s (force x i b)
  change q.avg (fun t => fill D p (Z i) t i) = p i
  refine (q.cong (g:=fun _ => p i) ?_).trans (q.const _)
  intro t ht'
  by_cases ho : t ∈ D
  · rw [fill_in ho]
  have hh := hr t ho (G.trans_extends s (hex.force i b) ht')
  rw [fill_out ho,hh.2.1]
  exact hu'.trans hp.symm

theorem holds (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y) :
    G.Holds D η s (closure U) Z y :=
  fun i => ⟨fun _ hp => hw _ hp i,fun hi _ hp => h.strict_high hy hw hi hp,h.guard hy hw⟩

end Variation
end SG.Game
