import GameTheory.Selection.Eligible

/-! A single ultrafilter refining t ↓ 0 serves throughout the finite
recursion. This keeps all previously taken limits intact. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG

theorem select_eventually {X Y : Type} [Nonempty Y] {L : Filter X} {P : X → Y → Prop}
    (h : ∀ᶠ x in L, ∃ y, P x y) : ∃ f : X → Y, ∀ᶠ x in L, P x (f x) := by
  let f (x : X) := if hh : ∃ y, P x y then hh.choose else Classical.arbitrary Y
  exact ⟨f,h.mono fun x hx => by rw [show f x = _ from dif_pos hx]; exact hx.choose_spec⟩

def vanish : Filter ℝ := (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ)
instance : vanish.NeBot := by unfold vanish; infer_instance

theorem vanish_small : ∀ᶠ t in vanish, t ∈ Ioc (0:ℝ) 1 :=
  (Ioc_mem_nhdsGT zero_lt_one : Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ)) |>
    fun h => Ultrafilter.of_le _ h

theorem vanish_tends : Tendsto id vanish (𝓝 (0:ℝ)) :=
  tendsto_id.mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)

theorem vanish_or {p q : ℝ → Prop} (h : ∀ᶠ t in vanish, p t ∨ q t) :
    (∀ᶠ t in vanish, p t) ∨ ∀ᶠ t in vanish, q t := Ultrafilter.eventually_or.mp h

theorem vanish_limit {X : Type} [TopologicalSpace X] [CompactSpace X] (f : ℝ → X) :
    ∃ x, Tendsto f vanish (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.ultrafilter_le_nhds'
    (Ultrafilter.map f (Ultrafilter.of (𝓝[>] (0:ℝ)))) (show Set.univ ∈ (Ultrafilter.map f (Ultrafilter.of (𝓝[>] (0:ℝ))) : Filter X) from univ_mem)
  exact ⟨x,hx⟩

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ}
  {z : S → I → ℝ} {η : ℝ} {C : Smoothing I η} {B : Set (Joint A)}

def schedule (G : Game S A) (t : ℝ) :=
  if h : ∃ l, G.Tuning t l then h.choose else 1

theorem scheduled (hb : G.Normal) : ∀ᶠ t in vanish, G.Tuning t (G.schedule t) := by
  filter_upwards [vanish_small] with t ht
  rw [schedule,dif_pos (tuning hb ht)]
  exact (tuning hb ht).choose_spec

theorem scheduled_common (hb : G.Normal) : G.Approach vanish id (fun t _ => G.schedule t) :=
  ⟨vanish_tends,(scheduled hb).mono fun _ hh => hh.common⟩

def count (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ)
    (B : Set (Joint A)) : Counts :=
  (playerChart A).index (G.stageMap s (fill D v z)) (Fits B)

def stayingCount (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) : Counts :=
  (playerChart A).index (G.stageMap s (fill D v z)) (G.Stays D s)

theorem Pit.choose (h : G.Pit T C D s v z) (hc : G.Cell D s B)
    (hn : G.count D s v z B ≠ 0) :
    ∃ x u, Fits B x ∧ G.Candidate T C D s v z vanish id (fun t _ => G.schedule t) u x := by
  let f := G.stageMap s (fill D v z)
  let a := fun t (_ : I) => G.schedule t
  let g (t) := G.chooseMap D s v z η t (a t)
  have hf : Continuous f := G.stage_map _ _
  have ht : G.Approach vanish id a := scheduled_common h.obs.bounded.normal
  obtain ⟨U,hU⟩ := (h.cell hc).fence hf
  have hg : ∀ᶠ t in vanish, Continuous (g t) := by
    filter_upwards [ht.good] with t hh
    exact choose_continuous (t:=t) (a:=fun _ => a t) h.obs.bounded.normal D s v z η
      continuous_id (fun _ => continuous_const) (fun _ => hh.unit)
  have he := (playerChart A).index_near hf (h.cell hc) hU (ht.perturb D s v z η) hg
  have hw : ∀ᶠ t in vanish, ∃ x, g t x = x ∧ U x := by
    filter_upwards [hg,he] with t hh hk
    apply (playerChart A).index_exists hh
    exact fun heq => hn (hk.2.symm.trans heq)
  letI : Nonempty (Profile A) := ⟨point (Classical.arbitrary (Joint A))⟩
  obtain ⟨u,hu⟩ := select_eventually hw
  obtain ⟨x,hx⟩ := vanish_limit u
  have hh : ∀ᶠ t in vanish, G.Chooses D s v z η t (a t) (u t) :=
    hu.mono fun _ h => G.chooses_fixed.mp h.1
  have hfx : f x = x := G.stage_fixed.mpr (ht.nash hx hh)
  obtain ⟨_,hh',hh''⟩ := (hu.and (hx.eventually (hU _ hfx))).exists
  have hB := hh''.mp hh'.2
  exact ⟨x,u,hB,h,ht,hh,hx,hc.stays hB⟩

end Game
end SG
