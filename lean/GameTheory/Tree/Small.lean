import GameTheory.Tree.Cost
import GameTheory.Tree.Realize

/-! Small-cost trees suffice for the exit branch. Contrapositively,
at an arbitrarily small positive accuracy all admissible promises have
tree cost bounded below by the square of that accuracy. -/
noncomputable section
open Set Function
open scoped Classical
namespace SG.Game
open Account

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A} {T : Set S} {s : S}
  {η δ : ℝ} {v : I → ℝ}

def costFactor (I : Type) [Fintype I] : ℝ :=
  13 + (Fintype.card I+1)*(3*Fintype.card I+1)

theorem small_cost (hb : G.Normal) (ht : G.AbsorbingOn T)
    (hη : η ∈ Ioc (0:ℝ) 1) (hs : s ∉ T) (hv : G.Inside s η v)
    (hc : G.cost T η s v < η^2) :
    ∃ P : Plan S A, P.mean G s (failAt T) ≤ costFactor I * η ∧
      ∀ i (π : Reply S A i), P.response G s i π (fun t => G.level t i) ≤
        P.credit G s G.level i + costFactor I * η := by
  obtain ⟨c,hc,h⟩ := cost_lt_tree hv hs hc
  have h₀ : Valid η 0 (0 : I → ℝ) := ⟨le_rfl,by norm_num,fun _ => by
    simp only [Pi.zero_apply]; linarith [hη.1]⟩
  obtain ⟨P,hf,hc',hd⟩ := h.realize hb ht hη h₀ hη.1
  have hh := root hη hc.le v
  unfold costFactor
  refine ⟨P,by linarith [hη.1],fun i π => ?_⟩
  specialize hd i π
  simp only [E,Pi.zero_apply,mul_zero,sub_zero] at hd
  linarith [(abs_le.mp (hc' i)).1]

def CostGap (G : Game S A) (T : Set S) (η : ℝ) :=
  ∀ s ∉ T, ∀ v, G.Inside s η v → η^2 ≤ G.cost T η s v

theorem Cuts.cost_gap (h : G.Cuts T δ) (hδ : 0 < δ) (hb : G.Normal)
    (ht : G.AbsorbingOn T) (hn : ¬ G.Exits T G.level) {R : ℝ} (hR : 0 < R) :
    ∃ η : ℝ, η ∈ Ioo 0 R ∧ G.CostGap T η := by
  by_contra! hfail
  apply hn
  apply h.propagate hδ hb ht
  intro ε hε
  have hK : 0 < costFactor I := by unfold costFactor; positivity
  let η := min (R/2) (min 1 (ε/costFactor I))
  have he : 0 < η := lt_min (half_pos hR) (lt_min one_pos (div_pos hε hK))
  have heR : η < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have he1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hle : costFactor I * η ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp ((min_le_right _ _).trans (min_le_right _ _))
  specialize hfail η ⟨he,heR⟩
  unfold CostGap at hfail
  push_neg at hfail
  obtain ⟨s,hs,v,hv,hc⟩ := hfail
  obtain ⟨P,hf,hd⟩ := small_cost hb ht ⟨he,he1⟩ hs hv hc
  exact ⟨s,hs,P,hf.trans hle,fun i π => (hd i π).trans (add_le_add le_rfl hle)⟩

end SG.Game
