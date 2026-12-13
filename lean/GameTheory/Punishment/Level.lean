import GameTheory.Punishment.Uniform
import GameTheory.General.Glue

/-! Passing to the limit in the lower one-step inequality, terminal
values, and comparison upon declaring further states terminal. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG

theorem Law.tendsto_avg {B Z : Type} [Fintype B] (p : Law B) {l : Filter Z}
    {f : Z → B → ℝ} {g : B → ℝ} (h : ∀ b, Tendsto (fun z => f z b) l (𝓝 (g b))) :
    Tendsto (fun z => p.avg (f z)) l (𝓝 (p.avg g)) :=
  tendsto_finset_sum _ (fun b _ => (h b).const_mul _)

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  [∀ i, Nonempty (A i)]

theorem step_limit (hb : G.Normal) (i : I) (s : S) (x : Profile A) (b : A i) :
    Tendsto (fun l => G.step i l (G.value i l) s x b) (𝓝[>] (0:ℝ))
      (𝓝 ((joint (update x i (Law.dirac b))).avg (fun a => (G.q s a).avg fun t => G.level t i))) := by
  apply Law.tendsto_avg
  intro a
  have h : Tendsto (fun l : ℝ => l) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hq := (G.q s a).tendsto_avg (f := G.value i) (g := fun t => G.level t i) (value_limit hb i)
  simpa only [zero_mul,sub_zero,one_mul,zero_add] using
    (h.mul_const (G.r s a i)).add ((tendsto_const_nhds (x := (1:ℝ))).sub h |>.mul hq)

theorem lower_level (hb : G.Normal) : G.LowerStep G.level := by
  intro s x i
  by_contra! hn
  have h : ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ b, G.step i l (G.value i l) s x b < G.value i l s :=
    eventually_all.mpr fun b =>
      (step_limit hb i s x b).eventually_lt (value_limit hb i s) (hn b)
  obtain ⟨l,hh,hl⟩ := (h.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨b,hb⟩ := ((value_spec hb i (Ioc_subset_Icc_self hl)).2 s).2 x
  exact (hh b).not_le hb

theorem terminal_value (hb : G.Normal) {s : S} {v : I → ℝ} (hs : G.Terminal s v)
    (i : I) {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1) : G.value i l s = v i := by
  have hh := (value_spec hb i (Ioc_subset_Icc_self hl)).2 s
  obtain ⟨x,hx⟩ := hh.1
  obtain ⟨b,hb⟩ := hh.2 x
  have heq : G.step i l (G.value i l) s x b = G.value i l s := le_antisymm (hx b) hb
  simp only [step,fun a => (hs a).2 i,fun a => (hs a).1,Law.dirac_avg,Law.const] at heq
  apply mul_left_cancel₀ hl.1.ne'
  linarith

theorem terminal_level (hb : G.Normal) {s : S} {v : I → ℝ} (hs : G.Terminal s v) :
    G.level s = v := by
  funext i
  apply tendsto_nhds_unique (value_limit hb i s)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with l hl
  exact (terminal_value hb hs i hl).symm

theorem levels_terminal (hb : G.Normal) {T : Set S} (ht : G.AbsorbingOn T) :
    G.Terminals T G.level := by
  intro s hs
  obtain ⟨v,hv⟩ := ht s hs
  rw [terminal_level hb hv]
  exact hv

theorem value_freeze_le (hb : G.Normal) {B : Set S} {y : S → I → ℝ}
    (hy : (G.freeze B y).Normal) (i : I) {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ t ∈ B, G.value i l t ≤ y t i + D)
    (s : S) : G.value i l s ≤ (G.freeze B y).value i l s + D := by
  let H := G.freeze B y
  let u := G.value i l
  let v := H.value i l
  obtain ⟨z,_,hz⟩ := univ.exists_max_image (fun z => u z - v z) ⟨s,mem_univ _⟩
  have hm (t) : u t - v t ≤ u z - v z := hz t (mem_univ _)
  apply sub_le_iff_le_add'.mp
  apply (hm s).trans
  by_cases h₀ : z ∈ B
  · have he : v z = y z i := terminal_value hy (G.freeze_in h₀) i hl
    rw [he]
    exact sub_le_iff_le_add'.mpr (h z h₀)
  · obtain ⟨x,hx⟩ := ((value_spec hy i (Ioc_subset_Icc_self hl)).2 z).1
    obtain ⟨b,hb⟩ := ((value_spec hb i (Ioc_subset_Icc_self hl)).2 z).2 x
    have hh : G.step i l v z x b ≤ v z := by
      have h₁ : H.step i l v z x b ≤ v z := hx b
      simpa only [H,step,fun a => (G.freeze_out (y := y) h₀ a).1,
        fun a => (G.freeze_out (y := y) h₀ a).2] using h₁
    change u z ≤ G.step i l u z x b at hb
    have h₂ := step_diff hl.2 hm G z x b
    apply le_trans _ hD
    apply nonpos_of_mul_nonpos_right _ hl.1
    linarith

theorem level_freeze_le (hb : G.Normal) {B : Set S} {y : S → I → ℝ}
    (hy : (G.freeze B y).Normal) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ t ∈ B, ∀ i, G.level t i ≤ y t i + D) (s : S) (i : I) :
    G.level s i ≤ (G.freeze B y).level s i + D := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hh : ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ t, G.value i l t < G.level t i + ε :=
    eventually_all.mpr fun t =>
      (value_limit hb i t).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have hv := value_limit hb i s
  have hw := value_limit hy i s
  apply le_of_tendsto_of_tendsto hv ((hw.add_const D).add_const ε)
  filter_upwards [hh,Ioc_mem_nhdsGT zero_lt_one] with l hl hl'
  have hsmall (t) (ht : t ∈ B) : G.value i l t ≤ y t i + (D+ε) := by
    linarith [hl t,h t ht i]
  rw [add_assoc]
  exact value_freeze_le hb hy i hl' (add_nonneg hD hε.le) hsmall s

end Game
end SG
