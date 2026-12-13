import GameTheory.Occupation.Source

/-! At a thin final component, all sufficiently late approximants
stay inside it. Noncontrollers can use any available discount. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {B T D : Set S} {s : S}
  {x : Profile A} {v : I → ℝ} {z : S → I → ℝ} {η : ℝ} {C : Smoothing I η}
  {u : ℝ → Profile A} {δ : ℝ → S → I → ℝ} {a : ℝ → I → ℝ}

theorem Candidate.inside (h : G.Candidate T C D s v z vanish id a u x)
    (hs : G.Stays B s x) (he : ∀ i, G.Eligible B s x i)
    (ht : Thin (G.component B s x)) (hb : B ⊆ D) :
    ∀ᶠ t in vanish, Fits (G.component B s x) (u t) := by
  have hh := eventually_all.mpr fun i => h.support_zero ((he i).larger hb)
  filter_upwards [hh] with t hv
  apply (ht.rect hs.component.nonempty).fits
  intro i b hu
  exact hs.component.force_option hs.fits (by_contra fun hn =>
    ((he i).2 b hn).ne (hv i b hu))

theorem Source.synchronize (h : G.Source T C B δ s x) (hr : G.Rates T δ)
    (hc : G.Pool T B) (hs : s ∈ B) (hx : G.Stays B s x)
    (he : ∀ i, G.Eligible B s x i) (ht : Thin (G.component B s x)) :
    ∃ u : ℝ → Profile A, Tendsto u vanish (𝓝 x) ∧
      ∀ᶠ t in vanish, G.Stays B s (u t) ∧ ∀ i, 0 ≤ G.adv i (δ t s i) s (u t) := by
  obtain ⟨D,v,z,u,a,hb,hk,ha⟩ := h
  have hf := hk.inside hx he ht hb
  refine ⟨u,hk.conv,(hf.mono fun _ hh => hx.component.stays hh).and ?_⟩
  apply eventually_all.mpr
  intro i
  by_cases hi : Controller (G.component B s x) i
  · filter_upwards [hf,hk.discount ((he i).larger hb)] with t hh hd
    have h₁ := hx.component.stays hh
    have h₂ := hc.V_zero hs h₁
    have h₃ := (h₁.mono hb).zero v z
    simp only [ha i hi,bonus,h₂,h₃,Pi.zero_apply,sub_self,mul_zero,ite_self,add_zero] at hd
    exact hd
  have hn := (hx.component.alone hx.fits hi).discount (he i) hk.pit.obs.bounded.normal
    (a:=fun t => δ t s i) hk.conv (hr.range.mono fun _ hh => hh _ _)
  obtain ⟨b,hB⟩ := hx.component.nonempty
  filter_upwards [hf,hn] with t hh hd
  rw [(fixed_action hi hx.fits hB).trans (fixed_action hi hh hB).symm,update_eq_self] at hd
  exact hd

variable {X : S → Profile A}

structure Synced (G : Game S A) (B : Set S) (δ : ℝ → S → I → ℝ)
    (X : S → Profile A) (U : ℝ → S → Profile A) : Prop where
  conv : Tendsto U vanish (𝓝 X)
  holds : ∀ᶠ t in vanish, ∀ s ∈ B, G.Stays B s (U t s) ∧
    ∀ i, 0 ≤ G.adv i (δ t s i) s (U t s)

theorem Ready.synchronize (hx : G.Ready B X) (hr : G.Rates T δ)
    (hc : G.Pool T B) (hs : ∀ s ∈ B, G.Source T C B δ s (X s))
    (ht : ∀ s ∈ B, Thin (G.component B s (X s))) :
    ∃ U, G.Synced B δ X U := by
  have he (s) : ∃ u : ℝ → Profile A, Tendsto u vanish (𝓝 (X s)) ∧
      ∀ᶠ t in vanish, s ∈ B → G.Stays B s (u t) ∧ ∀ i, 0 ≤ G.adv i (δ t s i) s (u t) := by
    by_cases h : s ∈ B
    · obtain ⟨u,hu,hh⟩ := (hs s h).synchronize hr hc h (hx.stays s h) (hx.eligible s h) (ht s h)
      exact ⟨u,hu,hh.mono fun _ hy _ => hy⟩
    exact ⟨fun _ => X s,tendsto_const_nhds,Eventually.of_forall fun _ hh => (h hh).elim⟩
  choose u hu hh using he
  exact ⟨fun t s => u s t,tendsto_pi_nhds.mpr hu,eventually_all.mpr hh⟩

end SG.Game
