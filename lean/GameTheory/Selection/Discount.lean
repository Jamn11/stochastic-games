import GameTheory.Selection.Shortfall

/-! Discounted comparison, and a common upper bound on discounts at
each accuracy. The tolerance parameter is the fourth root of the
one used in the paper. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] (G : Game S A) {i : I} {s : S} {x : Profile A} {α t l : ℝ}

def reward (s : S) (x : Profile A) (i : I) := (joint x).avg (fun a => G.r s a i)

def adv (i : I) (α : ℝ) (s : S) (x : Profile A) :=
  (joint x).avg (fun a => α * G.r s a i + (1-α)*(G.q s a).avg (G.value i α)) -
    G.value i α s

theorem adv_eq (i : I) (α : ℝ) (s : S) (x : Profile A) :
    G.adv i α s x = α * G.reward s x i + (1-α)*(G.trans s x).avg (G.value i α) -
      G.value i α s := by
  rw [adv,Law.add,Law.mul,Law.mul,reward,trans_avg]

theorem multi_adv (i : I) (α : ℝ) (s : S) : Multi (G.adv i α s) :=
  (Multi.joint _).sub (Multi.const _)

theorem V_joint (s : S) (x : Profile A) (i : I) :
    G.V s x i = (joint x).avg (fun a => G.V s (point a) i) := by
  simp only [V,Pi.sub_apply,earn,trans_avg,joint_point,Law.dirac_avg,Law.sub,Law.const]

theorem adv_joint (i : I) (α : ℝ) (s : S) (x : Profile A) :
    G.adv i α s x = (joint x).avg (fun a => G.adv i α s (point a)) := by
  simp only [adv,joint_point,Law.dirac_avg,Law.sub,Law.const]

structure Tuning (t l : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 1
  disc : l ∈ Ioc (0:ℝ) t
  close : ∀ α ∈ Ioc (0:ℝ) l, ∀ i s (x : Profile A), |G.adv i α s x - G.V s x i| ≤ t^8
  levels : ∀ α ∈ Ioc (0:ℝ) l, ∀ i s, |G.value i α s - G.level s i| ≤ t^8

variable {G}

theorem Tuning.unit (h : G.Tuning t l) : l ∈ Ioc (0:ℝ) 1 :=
  ⟨h.disc.1,h.disc.2.trans h.small⟩

theorem Tuning.le (h : G.Tuning t l) (hα : α ∈ Ioc (0:ℝ) l) : α ∈ Ioc (0:ℝ) 1 :=
  ⟨hα.1,hα.2.trans h.unit.2⟩

theorem reward_range (hb : G.Normal) (s : S) (x : Profile A) (i : I) :
    G.reward s x i ∈ Icc (0:ℝ) 1 := (joint x).range (fun a => hb s a i)

variable [∀ i, Nonempty (A i)]

theorem adv_secure (hb : G.Normal) (hα : α ∈ Ioc (0:ℝ) 1) (i : I) (s : S) :
    Secures i (G.adv i α s) := by
  intro x
  obtain ⟨b,hh⟩ := ((value_spec hb i (Ioc_subset_Icc_self hα)).2 s).2 x
  exact ⟨b,sub_nonneg.mpr hh⟩

theorem adv_bound (hb : G.Normal) (hα : α ∈ Ioc (0:ℝ) 1) (i : I) (s : S) (x : Profile A) :
    |G.adv i α s x| ≤ 1 := by
  have hu := (value_spec hb i (Ioc_subset_Icc_self hα)).1
  have hr := reward_range hb s x i
  have ht := (G.trans s x).range hu
  have ha := hα.1.le
  have h₁ := sub_nonneg.mpr hα.2
  rw [adv_eq,abs_le]
  constructor
  · linarith [(hu s).2,mul_nonneg ha hr.1,mul_nonneg h₁ ht.1]
  linarith [(hu s).1,mul_le_mul_of_nonneg_left hr.2 ha,mul_le_mul_of_nonneg_left ht.2 h₁]

theorem adv_continuous [TopologicalSpace Z] (hb : G.Normal) (i : I) (s : S)
    {u : Z → ℝ} {y : Z → Profile A} (hu : Continuous u) (hy : Continuous y)
    (hu' : ∀ k, u k ∈ Ioc (0:ℝ) 1) :
    Continuous (fun k => G.adv i (u k) s (y k)) := by
  have hc (r) : Continuous (fun k => G.value i (u k) r) :=
    (value_continuous hb i r).comp_continuous hu hu'
  apply Continuous.sub _ (hc s)
  apply Law.continuous_avg (continuous_joint.comp hy)
  intro a
  exact (hu.mul continuous_const).add ((continuous_const.sub hu).mul
    (Law.continuous_avg continuous_const hc))

theorem adv_limit (hb : G.Normal) (i : I) (s : S) (x : Profile A) :
    Tendsto (fun a => G.adv i a s x) (𝓝[>] 0) (𝓝 (G.V s x i)) := by
  have hu := value_limit hb i
  have h : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := (G.trans s x).tendsto_avg (f:=G.value i) (g:=fun t => G.level t i) hu
  simp only [adv_eq]
  simpa only [zero_mul,sub_zero,one_mul,zero_add] using
    ((h.mul_const (G.reward s x i)).add ((tendsto_const_nhds (x:=(1:ℝ))).sub h |>.mul he)).sub
      (hu s)

theorem tuning (hb : G.Normal) (ht : t ∈ Ioc (0:ℝ) 1) : ∃ l, G.Tuning t l := by
  have hpos := pow_pos ht.1 8
  have hc : ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ i s a,
      |G.adv i α s (point a) - G.V s (point a) i| ≤ t^8 :=
    eventually_all.mpr fun i => eventually_all.mpr fun s => eventually_all.mpr fun a =>
      (Metric.tendsto_nhds.mp (adv_limit hb i s (point a)) _ hpos).mono fun _ hh =>
        (Real.dist_eq _ _ ▸ hh.le)
  have hl : ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ i s, |G.value i α s - G.level s i| ≤ t^8 :=
    eventually_all.mpr fun i => eventually_all.mpr fun s =>
      (Metric.tendsto_nhds.mp (value_limit hb i s) _ hpos).mono fun _ hh =>
        (Real.dist_eq _ _ ▸ hh.le)
  obtain ⟨d,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hc.and hl)
  change 0 < d at hd
  let l := min (d/2) t
  have he (a) (ha : a ∈ Ioc (0:ℝ) l) : a ∈ Ioo (0:ℝ) d :=
    ⟨ha.1,lt_of_le_of_lt (ha.2.trans (min_le_left _ _)) (by linarith)⟩
  refine ⟨l,ht.1,ht.2,⟨lt_min (half_pos hd) ht.1,min_le_right _ _⟩,?_,
    fun a ha => (hh (he a ha)).2⟩
  intro a ha i s x
  rw [adv_joint,V_joint,← Law.sub,abs_le]
  have hp := (hh (he a ha)).1 i s
  exact ⟨(joint x).lower (fun b => (abs_le.mp (hp b)).1),
    (joint x).upper (fun b => (abs_le.mp (hp b)).2)⟩

end SG.Game
