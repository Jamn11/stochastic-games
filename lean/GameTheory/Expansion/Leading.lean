import GameTheory.Expansion.Spikes

/-! A sign test using the first nonzero terms of the substitution
polynomial. The same lemma applies to forced moves and weighted
departure tests. -/
noncomputable section
open Set Filter Topology Finset
open scoped Classical
namespace SG
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x : Profile A} {F : Profile A → ℝ} {U : Joint A → Prop}

omit [Fintype I] [DecidableEq I] in
theorem first_terms (J : Finset I) (f : Finset I → ℝ)
    (hf : ∀ K, (∀ B, B ⊂ K → f B = 0) → 0 ≤ f K) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ ∑ K ∈ J.powerset, r^K.card * (1-r)^(J.card-K.card) * f K := by
  let W := J.powerset.filter (fun K => f K ≠ 0)
  by_cases he : W.Nonempty
  · obtain ⟨M,hm,hle⟩ := W.exists_min_image Finset.card he
    have h₁ := mem_filter.mp hm
    have h₂ := mem_powerset.mp h₁.1
    have hzero (K) (hk : K ⊆ J) (hl : K.card < M.card) : f K = 0 := by
      by_contra hn
      exact hl.not_le (hle _ (mem_filter.mpr ⟨mem_powerset.mpr hk,hn⟩))
    have hpos (K) (hk : K ⊆ J) (hl : K.card ≤ M.card) : 0 ≤ f K :=
      hf K fun B hb => hzero B (hb.1.trans hk) ((Finset.card_lt_card hb).trans_le hl)
    let g (r : ℝ) := ∑ K ∈ J.powerset, r^(K.card-M.card)*(1-r)^(J.card-K.card)*f K
    have hc : Continuous g := by unfold g; fun_prop
    have hg : 0 < g 0 := by
      refine sum_pos' (fun K hk => ?_) ⟨M,h₁.1,?_⟩
      · by_cases hl : K.card ≤ M.card
        · exact mul_nonneg (mul_nonneg (by positivity) (by norm_num))
            (hpos K (mem_powerset.mp hk) hl)
        rw [zero_pow (Nat.sub_pos_of_lt (not_le.mp hl)).ne',zero_mul,zero_mul]
      simpa using (hpos M h₂ le_rfl).lt_of_ne h₁.2.symm
    have ht : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      hc.continuousAt.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds hg)] with r hr hh
    have heq : (∑ K ∈ J.powerset, r^K.card*(1-r)^(J.card-K.card)*f K) = r^M.card * g r := by
      unfold g
      rw [mul_sum]
      apply sum_congr rfl
      intro K hk
      by_cases hl : M.card ≤ K.card
      · rw [← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le hl]
      rw [hzero _ (mem_powerset.mp hk) (not_le.mp hl),mul_zero,mul_zero,mul_zero]
    rw [heq]
    exact (mul_pos (pow_pos (show 0 < r from hr) _) hh).le
  have hz (K) (hk : K ∈ J.powerset) : f K = 0 := by
    by_contra hn
    exact he ⟨K,mem_filter.mpr ⟨hk,hn⟩⟩
  exact Eventually.of_forall fun _ => le_of_eq (sum_eq_zero fun K hk => by rw [hz K hk,mul_zero]).symm

theorem Multi.first (h : Multi F)
    (hf : ∀ a, U a → ∀ J, (∀ K, K ⊂ J → F (replaceAt x a K) = 0) →
      0 ≤ F (replaceAt x a J)) :
    ∀ᶠ y in 𝓝 x, (∀ a, 0 < (SG.joint y).val a → U a) → 0 ≤ F y := by
  apply h.near
  intro a ha
  filter_upwards [first_terms univ (fun J => F (replaceAt x a J)) (hf a ha),
    Ioc_mem_nhdsGT zero_lt_one] with r hr hr'
  rw [h.bernstein x a univ (Ioc_subset_Icc_self hr')]
  exact hr

theorem Multi.first_event (h : Multi F) (E : Profile A → Prop)
    (hz : ∀ y, ¬ E y → F y = 0)
    (hf : ∀ a, U a → ∀ J, E (replaceAt x a J) →
      (∀ K, K ⊂ J → ¬E (replaceAt x a K)) → 0 < F (replaceAt x a J)) :
    ∀ᶠ y in 𝓝 x, (∀ a, 0 < (SG.joint y).val a → U a) → 0 ≤ F y := by
  apply h.first
  intro a ha J hJ
  by_cases he : E (replaceAt x a J)
  · let W := J.powerset.filter (fun K => E (replaceAt x a K))
    obtain ⟨K,hK,hmin⟩ := W.exists_min_image Finset.card
      ⟨J,mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),he⟩⟩
    obtain ⟨hk,hk'⟩ := mem_filter.mp hK
    have hs := mem_powerset.mp hk
    have hh := hf a ha K hk' (fun B hb hn => (Finset.card_lt_card hb).not_le
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hb.1.trans hs),hn⟩)))
    by_cases heq : K = J
    · subst K; exact hh.le
    exact (hh.ne' (hJ K (Finset.ssubset_iff_subset_ne.mpr ⟨hs,heq⟩))).elim
  exact (hz _ he).ge

end SG
