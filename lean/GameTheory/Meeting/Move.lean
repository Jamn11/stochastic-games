import GameTheory.Track.Global

/-! At a critical point the guards exclude exact binding, separately for each action, at every list of prices in the prescribed components. Hence price paths may include the boundary of a box. -/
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

omit [DecidableEq I] [Fintype I] [Fintype S] in
theorem path_product {U : S → Set (I → ℝ)}
    (h : ∀ t, JoinedIn (U t) (z t) (w t)) :
    ∃ f : Path z w, ∀ r t, f r t ∈ U t := by
  choose f hf using h
  exact ⟨Path.pi f,fun r t => hf t r⟩

namespace Band
variable (h : G.Band T C R P a U)
include h

theorem join (H : G.Seed T C R)
    (hz : G.Prices T η z) (ha : G.Access T C R P.D a z)
    (hw : G.Prices T η w) (hb : G.Access T C R P.D a w) :
    ∃ f : Path z w, ∀ r, G.Prices T η (f r) ∧ G.Access T C R P.D a (f r) := by
  let V (t : S) := {v | (t ∈ T → v = G.level t) ∧ (t ∉ T → v ∈ G.innerBox t η) ∧
    (t ∈ Tᶜ → t ∉ P.D → v ∈ G.basin T C t a (R.r t))}
  have hh (t : S) : JoinedIn (V t) (z t) (w t) := by
    by_cases ht : t ∈ T
    · rw [hz.final _ ht,hw.final _ ht]
      exact JoinedIn.refl ⟨fun _ => rfl,fun hn => (hn ht).elim,fun hn => (hn ht).elim⟩
    by_cases hd : t ∈ P.D
    · exact (((show Convex ℝ (G.innerBox t η) from convex_Icc _ _).isPathConnected ⟨_,hz.live _ ht⟩).joinedIn
        _ (hz.live _ ht) _ (hw.live _ ht)).mono (fun _ hv =>
          ⟨fun hn => (ht hn).elim,fun _ => hv,fun _ hn => (hn hd).elim⟩)
    have hu := H.scene.basin (show R.r t ∈ G.below T C t a from
      ⟨H.prices.live _ ht,(H.refBound ht).trans_lt (h.lower H)⟩)
    exact (hu.path.joinedIn _ (ha _ ht hd) _ (hb _ ht hd)).mono (fun _ hv =>
      ⟨fun hn => (ht hn).elim,fun _ => (hu.sub hv).1,fun _ _ => hv⟩)
  obtain ⟨f,hf⟩ := path_product hh
  exact ⟨f,fun r => ⟨⟨fun t => (hf r t).1,fun t => (hf r t).2.1⟩,fun t => (hf r t).2.2⟩⟩

theorem capped (hp : p ∈ closure U) : G.Capped T P.D R.L P.X η p := by
  obtain ⟨s,hs⟩ := h.web.nonempty
  have hf := h.front s hs
  exact ⟨hf.box _ hp,fun _ _ hu => (h.book _ _ hu).cap hf.scene.obs h.web.live hp (hf.box _ hp)⟩

theorem move (H : G.Seed T C R) (hu : G.Uses T P.D R.L s B)
    (hp : p ∈ closure U) (he : G.W T C s p = a) (hc : G.Critical T C s p)
    (hz : G.Prices T η z) (ha : G.Access T C R P.D a z) : G.Deter P.D s p z (P.X s B) := by
  have hh := h.book _ _ hu
  have hf := h.front _ hu.1
  have hg (j) (hj : G.Floor η s p j) := (hh.base j).low ⟨_,hp,hj⟩
  have ht := (h.capped hp).cap _ _ hu
  refine ⟨hh.stays,?_⟩
  intro i b hb
  obtain ⟨f,hf'⟩ := h.join H (hh.prices i) (h.access _ _ hu i) hz ha
  let g := fun t => G.change P.D s p (f t) (force (P.X s B) i b) i
  have hd : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    tendsto_pi_nhds.mp (G.change_limit P.D s tendsto_const_nhds f.continuous.continuousAt
      tendsto_const_nhds) i
  have hl : g 0 ≤ 0 := by simpa only [g,Path.source] using hh.base.best hp i b
  by_contra! hn
  have hr : 0 ≤ g 1 := by simpa only [g,Path.target] using hn
  obtain ⟨r,_,hr'⟩ := isPreconnected_univ.intermediate_value (mem_univ _) (mem_univ _)
    hd.continuousOn (show (0:ℝ) ∈ Icc (g 0) (g 1) from ⟨hl,hr⟩)
  exact (hf.critical_strict hp he hc hh.stays ht (hf' r).1 (hf' r).2.cheap hg hb
    hr'.le).ne hr'

end Band

end Game
end SG
