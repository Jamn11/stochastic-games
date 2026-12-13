import GameTheory.Count.Ends

/-! A moving part of a fixed-point set has stable count when, near
each limiting fixed point, it selects exactly according to the limiting
part. The statement uses joint convergence in the parameter and profile. -/
noncomputable section
open Set Filter Function Topology
open scoped Classical
namespace SG
variable {V X Z : Type} [Fintype V] [MetricSpace X] [CompactSpace X]
  {l : Filter Z} {f : X → X} {A : X → Prop} {g : Z → X → X} {B : Z → X → Prop}

theorem Embedding.index_moving (e : SG.Embedding X V) (hf : Continuous f)
    (ha : Part (fixed f) A) (h : Perturb g l f) (hg : ∀ z, Continuous (g z))
    (hc : ∀ x, f x = x → ∀ᶠ y in l ×ˢ 𝓝 x, g y.1 y.2 = y.2 → (B y.1 y.2 ↔ A x)) :
    ∀ᶠ z in l, e.index (g z) (B z) = e.index f A := by
  obtain ⟨U,hu⟩ := ha.fence hf
  have hh : ∀ᶠ z in l, ∀ x, g z x = x → (U x ↔ B z x) := by
    apply eventually_compact
    intro x
    by_cases hx : f x = x
    · filter_upwards [hc x hx,tendsto_snd.eventually (hu x hx)] with z hz hl
      exact fun he => hl.trans (hz he).symm
    exact (eventually_distinct (h x) tendsto_snd hx).mono fun _ hn he => (hn he).elim
  filter_upwards [hh,e.index_near hf ha hu h (Eventually.of_forall hg)] with z hz he
  exact (e.index_congr (hg z) he.1 hz).symm.trans he.2

end SG
