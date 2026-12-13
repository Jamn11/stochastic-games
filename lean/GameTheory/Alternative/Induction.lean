import GameTheory.Alternative.Affine
import GameTheory.Tree.Small

/-! Induction on live states. The sole remaining structural task in
this reduction is to exhibit a live witness under a uniform positive
lower bound on finite-tree costs. -/
noncomputable section
open Set Finset Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

def Buffered (G : Game S A) : Prop := ∀ s x i, G.r s x i ∈ Icc (1/4:ℝ) (3/4)

structure Obstruction (G : Game S A) (T : Set S) (η : ℝ) : Prop where
  bounded : G.Buffered
  terminals : G.AbsorbingOn T
  live : Tᶜ.Nonempty
  pos : 0 < η
  small : η < 1/32
  calls : G.Cuts T η
  gap : G.CostGap T η

variable {G : Game S A} {T : Set S} {η : ℝ}

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem Buffered.normal (h : G.Buffered) : G.Normal := by
  intro s a i
  constructor <;> linarith [(h s a i).1,(h s a i).2]

theorem Cuts.mono {d : ℝ} (h : G.Cuts T η) (hd : d ≤ η) : G.Cuts T d :=
  fun t ht y hy h' => h t ht y hy fun i => (h' i).trans (add_le_add le_rfl hd)

variable [∀ i, Nonempty (A i)]

theorem Buffered.value (h : G.Buffered) {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1)
    (s : S) (i : I) : G.value i l s ∈ Icc (1/4:ℝ) (3/4) := by
  let v := G.value i l
  obtain ⟨x,hx⟩ := (value_spec h.normal i (Ioc_subset_Icc_self hl)).2.rivals
  have hn : (Finset.univ : Finset S).Nonempty := ⟨s,mem_univ _⟩
  obtain ⟨t,_,ht⟩ := univ.exists_min_image v hn
  obtain ⟨u,_,hu⟩ := univ.exists_max_image v hn
  constructor
  · apply le_trans _ (ht s (mem_univ s))
    obtain ⟨b,hb⟩ := (hx.actions t).2
    have heq : l*(1/4) + (1-l)*v t ≤ v t := by
      apply le_trans _ hb.le
      apply Law.lower
      intro a
      exact add_le_add (mul_le_mul_of_nonneg_left (h t a i).1 hl.1.le)
        (mul_le_mul_of_nonneg_left (Law.lower _ (fun z => ht z (mem_univ _)))
          (sub_nonneg.mpr hl.2))
    apply le_of_mul_le_mul_left _ hl.1
    linarith
  · apply (hu s (mem_univ s)).trans
    obtain ⟨b,hb⟩ := (hx.actions u).2
    have heq : v u ≤ l*(3/4) + (1-l)*v u := by
      apply hb.ge.trans
      apply Law.upper
      intro a
      exact add_le_add (mul_le_mul_of_nonneg_left (h u a i).2 hl.1.le)
        (mul_le_mul_of_nonneg_left (Law.upper _ (fun z => hu z (mem_univ _)))
          (sub_nonneg.mpr hl.2))
    apply le_of_mul_le_mul_left _ hl.1
    linarith

theorem Buffered.level (h : G.Buffered) (s : S) (i : I) :
    G.level s i ∈ Icc (1/4:ℝ) (3/4) := by
  apply isClosed_Icc.mem_of_tendsto (value_limit h.normal i s)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with l hl
  exact h.value hl _ _

theorem buffered_alternative
    (structural : ∀ H : Game S A, ∀ T η, H.Obstruction T η → H.StaysSome T H.level)
    (h : G.Buffered) (ht : G.AbsorbingOn T) (ih : G.Smaller T) : G.Alternative T G.level := by
  by_cases ha : G.StaysSome T G.level
  · exact Or.inl ha
  right
  by_contra hn
  have hl : Tᶜ.Nonempty := by
    by_contra he
    exact hn (fun s => G.terminal_exits G.level (by by_contra h'; exact he ⟨s,h'⟩))
  obtain ⟨δ,hδ,hc⟩ := cuts h.normal ha ih
  obtain ⟨η,hη,hgap⟩ := hc.cost_gap hδ h.normal ht hn (lt_min hδ (show (0:ℝ) < 1/32 by norm_num))
  exact ha (structural G T η ⟨h,ht,hl,hη.1,(lt_min_iff.mp hη.2).2,
    hc.mono (lt_min_iff.mp hη.2).1.le,hgap⟩)

theorem alternative_of_obstruction
    (structural : ∀ H : Game S A, ∀ T η, H.Obstruction T η → H.StaysSome T H.level)
    (G : Game S A) (hb : G.Normal) (T : Set S) (ht : G.AbsorbingOn T) :
    G.Alternative T G.level := by
  obtain ⟨H,a,b,ha,hq,hr,hb'⟩ := G.normalization
  have hh : H.Buffered := hb'
  have hp : G.Rescale H a b := ⟨ha,hq,hr,hb,hh.normal⟩
  have ht' := hp.absorb ht
  apply hp.alternative
  apply buffered_alternative structural hh ht'
  intro t h y hy
  apply alternative_of_obstruction structural (H.closeAt t y) (close_normal hh.normal t hy)
    (T ∪ {t}) (H.freeze_absorbing ht' _ _)
termination_by Tᶜ.ncard
decreasing_by exact fewer_live (Set.singleton_nonempty t) (singleton_subset_iff.mpr h)

theorem uniform_of_obstruction [Nonempty I] (G : Game S A)
    (structural : ∀ H : Game S A, ∀ T η, H.Obstruction T η → H.StaysSome T H.level) :
    G.HasUniform :=
  G.uniform_of_alternative (alternative_of_obstruction structural)

end SG.Game
