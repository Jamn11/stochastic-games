import GameTheory.Meeting.Site

/-! Count the equilibria with outputs in one well. The count is invariant under independent motion of the live inputs through their strict sublevels. -/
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

def intoCount (G : Game S A) (s : S) (U : Set (I → ℝ)) (z : S → I → ℝ) : Counts :=
  (playerChart A).index (G.stageMap s z) (fun x => G.earn s x z ∈ U)

omit [∀ i, Nonempty (A i)] in
theorem earn_cont {Z : Type} [TopologicalSpace Z] (G : Game S A) (s : S)
    {u : Z → S → I → ℝ} {y : Z → Profile A} (hu : Continuous u) (hy : Continuous y) :
    Continuous fun k => G.earn s (y k) (u k) :=
  continuous_iff_continuousAt.mpr fun _ => G.earn_limit s hy.continuousAt hu.continuousAt

theorem Nash.below (hx : G.Nash s x z) (H : G.Scene T C) (hs : s ∉ T)
    (ha : -(η^2/8) ≤ a) (hz : G.Prices T η z)
    (hl : ∀ t ∉ T, G.W T C t (z t) < a) : G.earn s x z ∈ G.below T C s a := by
  refine ⟨hx.inner H.obs hz,lt_of_not_ge (fun hh => ?_)⟩
  obtain ⟨t,ht⟩ := (G.trans s x).exists_pos
  have he := (hx.transfer H.obs C hs hz).rigid H.obs.pos ha
    (fun _ _ h' => (hl _ h').le) hh ht
  exact (hl t he.1).ne he.2.2

theorem into_path (H : G.Scene T C) (hs : s ∉ T) (ha : -(η^2/8) ≤ a)
    (hu : G.Basin T C s a U) (hz : G.Prices T η z) (hw : G.Prices T η w)
    (hj : ∀ t ∉ T, JoinedIn (G.below T C t a) (z t) (w t)) :
    G.intoCount s U z = G.intoCount s U w := by
  let V (t : S) := {y | (t ∈ T → y = G.level t) ∧ (t ∉ T → y ∈ G.below T C t a)}
  have he (t : S) : JoinedIn (V t) (z t) (w t) := by
    by_cases ht : t ∈ T
    · rw [hz.final _ ht,hw.final _ ht]; exact JoinedIn.refl ⟨fun _ => rfl,fun hh => (hh ht).elim⟩
    exact (hj _ ht).mono fun _ hy => ⟨fun hh => (ht hh).elim,fun _ => hy⟩
  obtain ⟨f,hf⟩ := path_product he
  let F := fun r => G.stageMap s (f r)
  let L := fun u : unitInterval × Profile A => G.earn s u.2 (f u.1) ∈ U
  have hc := f.continuous.comp (continuous_fst (Y:=Profile A))
  have hp : Part (graphFix F) L := by
    apply hu.part.pull (G.earn_cont s hc continuous_snd)
    intro u hx
    exact (G.stage_fixed.mp hx).below H hs ha
      ⟨fun t => (hf _ t).1,fun t ht => ((hf _ t).2 ht).1⟩
      (fun t ht => ((hf _ t).2 ht).2)
  have hh := (playerChart A).index_homotopy (F:=F)
    (G.stage_continuous s hc continuous_snd) hp 0 1
  simpa only [intoCount,F,L,Path.source,Path.target] using hh

end Game
end SG
