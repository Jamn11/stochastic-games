import GameTheory.Count.Moving

/-! A staying equilibrium at a meeting lies in a rectangular component with all outside options strictly worse. Every nearby equilibrium for nearby inputs stays in that component. -/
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

variable {Z : Type} {l : Filter Z} {f : Z → S → I → ℝ} {y : Z → Profile A}

omit [∀ i, Nonempty (A i)] in
theorem Simple.nearby (h : G.Simple D s v z B) (hx : Fits B x)
    (hf : Tendsto f l (𝓝 (fill D v z))) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ k in l, G.Nash s (y k) (f k) → Fits B (y k) := by
  have hr := h.thin.rect h.cell.nonempty
  have hh : ∀ᶠ k in l, ∀ i b, G.Nash s (y k) (f k) → 0 < (y k i).val b → b ∈ options B i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro b
    by_cases hb : b ∈ options B i
    · exact Eventually.of_forall fun _ _ _ => hb
    have he := (h.strict _ hx).strict i b (mt (h.cell.force_iff hr hx).mp hb)
    have hn : G.compare s x (fill D v z) i b < G.earn s x (fill D v z) i := by
      rw [(h.cell.stays hx).earn (v:=v) (fun _ ht => fill_in ht)]
      exact sub_neg.mp he
    have ht := (G.compare_limit s hy hf i b).eventually_lt
      (tendsto_pi_nhds.mp (G.earn_limit s hy hf) i) hn
    exact ht.mono fun k hl hm hp => (hl.ne (hm.support i hp)).elim
  exact hh.mono fun _ hk hn => hr.fits (fun i b => hk i b hn)

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem isolated (hs : s ∈ P.D) (hn : G.Nash s x (fill P.D p z))
    (hf : Tendsto f l (𝓝 (fill P.D p z))) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ k in l, G.Nash s (y k) (f k) → (G.Stays P.D s (y k) ↔ G.Stays P.D s x) := by
  by_cases hx : G.Stays P.D s x
  · have hc := h.simple hs (feasible_iff.mpr ⟨hx,hn⟩)
    exact (hc.nearby hx.fits hf hy).mono fun _ he hh => iff_of_true (hc.cell.stays (he hh)) hx
  exact (hy.eventually ((G.stays_closed P.D s).isOpen_compl.mem_nhds hx)).mono
    fun _ hh _ => iff_of_false hh hx

theorem part (hs : s ∈ P.D) :
    Part (fixed (G.stageMap s (fill P.D p z))) (G.Stays P.D s) := by
  intro x hx
  exact (h.isolated hs (G.stage_fixed.mp hx) tendsto_const_nhds
    (tendsto_id : Tendsto id (𝓝 x) (𝓝 x))).mono fun _ hh hy => hh (G.stage_fixed.mp hy)

theorem departure (hs : s ∈ P.D) (hn : G.Nash s x (fill P.D p z)) (hx : ¬ G.Stays P.D s x) :
    G.earn s x (fill P.D p z) ∈ G.below T C s a := by
  have hh := h.hole hs
  refine ⟨hn.inner hh.obs hh.filled,?_⟩
  rw [← (h.sides.meet s hs).level]
  exact lt_of_not_ge (fun he => hx (hh.stays hn he))

theorem leaving_part (hs : s ∈ P.D) :
    Part (fixed (G.stageMap s (fill P.D p z)))
      (fun x => ¬G.Stays P.D s x ∧ G.earn s x (fill P.D p z) ∈ Y s) :=
  (h.part hs).neg.localize ((h.sides.meet s hs).right.part.pull
    (G.earn_cont s continuous_const continuous_id)
    (fun _ hx => h.departure hs (G.stage_fixed.mp hx.1) hx.2))

end Launch

end Game
end SG
