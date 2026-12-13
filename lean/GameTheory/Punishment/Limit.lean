import GameTheory.Punishment.Curve

/-! Convergence of the discounted upper value. A low value along any
sequence of odds approaching zero yields a uniform upper bound in a
whole punctured neighborhood. This rules out distinct cluster values. -/
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace SG

theorem odds_tendsto :
    Tendsto (fun l : ℝ => l/(1-l)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  have h : Tendsto (fun l : ℝ => l) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨?_,?_⟩
  · simpa using h.div (tendsto_const_nhds.sub h) (show (1:ℝ)-0 ≠ 0 by norm_num)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with l hl
    exact div_pos hl.1 (sub_pos.mpr hl.2)

theorem halfSequence (n : ℕ) : (1:ℝ)/((n:ℝ)+1) ∈ Ioc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  [∀ i, Nonempty (A i)]

theorem Curve.upper (hb : G.Normal) {i : I} (U : Curve G i) (a : ℝ) (ha : a ∈ Ioc 0 U.c) :
    ∃ t ∈ Ioc (0:ℝ) 1, ∀ s, G.value i (fromOdds a) s ≤ U.v t s := by
  let f := fun t : ℝ => U.c * t ^ U.K
  have hK : U.K ≠ 0 := by have := U.degree; omega
  have h₁ : f 0 = 0 := by simp [f,hK]
  have h₂ : f 1 = U.c := by simp [f]
  have hmem : a ∈ Icc (f 0) (f 1) := by rw [h₁,h₂]; exact Ioc_subset_Icc_self ha
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn f (Icc (0:ℝ) 1) from (by unfold f; fun_prop : Continuous f).continuousOn) hmem
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => ha.1.ne (by rw [← ht',← h,h₁])
  have hm := fromOdds_mem ha.1
  refine ⟨t,⟨ht0,ht.2⟩,(value_spec hb i (Ioc_subset_Icc_self hm)).2.le_best (x := U.x t) hm ?_⟩
  rw [← ht']
  exact U.best t ⟨ht0,ht.2⟩

theorem value_odds_limit (hb : G.Normal) (i : I) :
    ∃ m : S → ℝ, (∀ s, m s ∈ Icc (0:ℝ) 1) ∧
      (∀ s, Tendsto (fun a => G.value i (fromOdds a) s) (𝓝[>] (0:ℝ)) (𝓝 (m s))) ∧
      ∀ e : ℝ, 0 < e → ∃ U : Curve G i,
        ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, U.v t s ≤ m s + e := by
  let a := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  let V := fun z => G.value i (fromOdds z)
  have hv (n) : V (a n) ∈ Icc (0 : S → ℝ) 1 := by
    have h := (value_spec hb i (Ioc_subset_Icc_self (fromOdds_mem (halfSequence n).1))).1
    exact ⟨fun s => (h s).1,fun s => (h s).2⟩
  obtain ⟨m,hm,φ,hφ,hv'⟩ := isCompact_Icc.isSeqCompact hv
  have happ (e : ℝ) (he : 0 < e) : ∃ U : Curve G i,
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, U.v t s ≤ m s + e := by
    have he' : 0 < e/2 := by linarith
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hv') (e/2) he')
    obtain ⟨n,U,hn,hU⟩ := curve_approx hb i (a ∘ φ) (fun n => halfSequence _)
      (ha.comp hφ.tendsto_atTop) he' N
    refine ⟨U,fun t ht s => (hU t ht s).trans ?_⟩
    have hd := (abs_le.mp ((coordinate_dist _ _ s).trans (hN n hn).le)).2
    change V (a (φ n)) s + e/2 ≤ _
    change V (a (φ n)) s - m s ≤ e/2 at hd
    linarith
  refine ⟨m,fun s => ⟨hm.1 s,hm.2 s⟩,fun s => tendsto_order.mpr ⟨?_,?_⟩,happ⟩
  · intro b hb'
    by_contra hn
    have hbad : ∀ n, ∃ l ∈ Ioc 0 (a n), V l s ≤ b := by
      intro n
      by_contra! h
      exact hn (Filter.mem_of_superset (Ioc_mem_nhdsGT (halfSequence n).1) (fun _ hl => h _ hl))
    choose l hl hle using hbad
    have ht : Tendsto l atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
        (fun n => (hl n).1.le) (fun n => (hl n).2)
    have hl' (n) : l n ∈ Ioc (0:ℝ) 1 := ⟨(hl n).1,(hl n).2.trans (halfSequence _).2⟩
    have he : 0 < (m s-b)/2 := by linarith
    obtain ⟨n,U,_,hU⟩ := curve_approx hb i l hl' ht he 0
    have hcoord : Tendsto (fun n => V (a (φ n)) s) atTop (𝓝 (m s)) :=
      tendsto_pi_nhds.mp hv' s
    have hh : m s ≤ b+(m s-b)/2 := by
      apply le_of_tendsto hcoord
      filter_upwards [(ha.comp hφ.tendsto_atTop).eventually (gt_mem_nhds U.cp)] with r hr
      obtain ⟨t,ht',hval⟩ := U.upper hb (a (φ r)) ⟨(halfSequence _).1,hr.le⟩
      exact (hval s).trans ((hU t ht' s).trans (add_le_add (hle n) le_rfl))
    linarith
  · intro b hb'
    obtain ⟨U,hU⟩ := happ ((b-m s)/2) (by linarith)
    filter_upwards [Ioc_mem_nhdsGT U.cp] with l hl
    obtain ⟨t,ht,hv⟩ := U.upper hb l hl
    exact (hv s).trans_lt ((hU t ht s).trans_lt (by linarith))

def level (G : Game S A) (s : S) (i : I) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) (fun l => G.value i l s)

theorem level_spec (hb : G.Normal) (i : I) :
    (∀ s, G.level s i ∈ Icc (0:ℝ) 1) ∧
    (∀ s, Tendsto (fun l => G.value i l s) (𝓝[>] (0:ℝ)) (𝓝 (G.level s i))) ∧
    ∀ e : ℝ, 0 < e → ∃ U : Curve G i, ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, U.v t s ≤ G.level s i + e := by
  obtain ⟨m,hm,hv,hU⟩ := value_odds_limit hb i
  have h (s) : Tendsto (fun l => G.value i l s) (𝓝[>] (0:ℝ)) (𝓝 (m s)) := by
    apply ((hv s).comp odds_tendsto).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with l hl
    have h' : fromOdds (l/(1-l)) = l := by
      unfold fromOdds
      have hn := sub_pos.mpr hl.2
      have he : 1+l/(1-l) ≠ 0 := (add_pos one_pos (div_pos hl.1 hn)).ne'
      rw [div_eq_iff he]
      field_simp
    simp only [comp_apply,h']
  have heq (s) : G.level s i = m s := (h s).limUnder_eq
  simp only [heq]
  exact ⟨hm,h,hU⟩

theorem level_within (hb : G.Normal) : Within G.level :=
  fun s i => (level_spec hb i).1 s

theorem value_limit (hb : G.Normal) (i : I) (s : S) :
    Tendsto (fun l => G.value i l s) (𝓝[>] (0:ℝ)) (𝓝 (G.level s i)) :=
  (level_spec hb i).2.1 s

end Game
end SG
