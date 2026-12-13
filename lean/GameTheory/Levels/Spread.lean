import GameTheory.Levels.Isolate

/-! Compactness and relative separation keep the growing component
in any prescribed neighborhood of its closed starting piece. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG

theorem eventually_on {Z X : Type} [MetricSpace X] {K : Set X} (hk : IsCompact K)
    {l : Filter Z} {P : Z → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) : ∀ᶠ z in l, ∀ x ∈ K, P z x := by
  have hh : {z : Z × X | P z.1 z.2} ∈ l ×ˢ 𝓝ˢ K :=
    hk.mem_prod_nhdsSet_of_forall h
  obtain ⟨U,hu,A,ha,he⟩ := mem_prod_iff.mp hh
  exact Eventually.mono hu fun z hz x hx => he (a := (z,x)) ⟨hz,subset_of_mem_nhdsSet ha hx⟩

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T : Set S} {s : S}
  {η a b : ℝ} {C : Smoothing I η} {x : I → ℝ} {K : Set (I → ℝ)}

theorem Island.part (h : G.Island T C s a K) :
    Part (fun y => y ∈ G.innerBox s η ∧ G.W T C s y ≤ a) (· ∈ K) := by
  intro y _
  by_cases he : y ∈ K
  · exact (h.near y he).mono fun _ hy hh => iff_of_true (hy hh.1 hh.2) he
  filter_upwards [h.compact.isClosed.isOpen_compl.mem_nhds he] with z hz
  exact fun _ => iff_of_false hz he

variable [∀ i, Nonempty (A i)]

theorem Island.larger (h : G.Island T C s a K) (hs : G.Scene T C)
    (hx : x ∈ K) (hb : a < b) :
    G.Basin T C s b (G.basin T C s b x) ∧ K ⊆ G.basin T C s b x := by
  have he : K ⊆ G.below T C s b :=
    fun y hy => ⟨h.box hy,(h.bound y hy).trans_lt hb⟩
  have hu := hs.basin (he hx)
  exact ⟨hu,hu.absorb h.conn he (well_self (he hx)) hx⟩

theorem Island.spread (h : G.Island T C s a K) (hs : G.Scene T C)
    (hx : x ∈ K) {P : (I → ℝ) → Prop} (hp : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, P z) :
    ∀ᶠ b in 𝓝[>] a, ∀ y ∈ closure (G.basin T C s b x),
      P y ∧ (G.W T C s y ≤ a → y ∈ K) := by
  let B := G.innerBox s η
  let f := G.W T C s
  have hc : Continuous f := (hs.regular s).continuous
  have hk : IsCompact B := isCompact_Icc
  obtain ⟨w,hw⟩ := h.part.exists_codes (hk.isClosed.inter (isClosed_le hc continuous_const))
  have hf : ∀ᶠ b in 𝓝 a, ∀ y ∈ B, f y ≤ b →
      (∀ᶠ z in 𝓝 y, w z = w y) ∧ (w y = 1 → P y) := by
    apply eventually_on hk
    intro y hy
    by_cases he : f y ≤ a
    · have hm := hw y ⟨hy,he⟩
      have hq : ∀ᶠ z in 𝓝 y, w z = 1 → P z := by
        by_cases hy' : y ∈ K
        · exact (hp y hy').mono fun _ hh _ => hh
        filter_upwards [hm] with z hz
        simp [hz,tag,hy']
      filter_upwards [tendsto_snd.eventually hm,tendsto_snd.eventually hq,
        tendsto_snd.eventually (eventually_eventually_nhds.mpr hm)] with z hz hz' h'
      exact fun _ => ⟨h'.mono fun _ hh => hh.trans hz.symm,hz'⟩
    rw [← nhds_prod_eq]
    have ho : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (a,y), z.1 < f z.2 :=
      (isOpen_lt continuous_fst (hc.comp continuous_snd)).mem_nhds (lt_of_not_ge he)
    exact ho.mono fun _ h' hq => (h'.not_le hq).elim
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with b hb hb'
  obtain ⟨hu,ht⟩ := h.larger hs hx hb'
  have hl : Part (fun y => y ∈ B ∧ f y ≤ b) (fun y => w y = 1) := by
    intro y hy
    exact (hb _ hy.1 hy.2).1.mono fun _ hh _ => by simp only [hh]
  have hx' : w x = 1 := by simpa [tag,hx] using (hw _ ⟨h.box hx,h.bound _ hx⟩).self_of_nhds
  intro y hy
  have he := hl.connected hu.conn.closure (fun _ hh => ⟨hu.box hh,hu.bound _ hh⟩)
    (subset_closure (ht hx)) hy hx'
  refine ⟨(hb _ (hu.box hy) (hu.bound _ hy)).2 he,fun hm => ?_⟩
  have h' := (hw _ ⟨hu.box hy,hm⟩).self_of_nhds
  by_cases hy' : y ∈ K
  · exact hy'
  simp [tag,hy',he] at h'

end Game
end SG
