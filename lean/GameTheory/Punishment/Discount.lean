import GameTheory.General.Common
import GameTheory.Continuation

/-! Discounted upper values for independent rivals. The parameter l is
the weight of the current payoff. A family Y of allowed rival profiles
lets us handle both the min-max equation and the response to fixed
stationary rivals. No cooperation randomizer is allowed. -/
noncomputable section
open Set Function
open scoped Classical
namespace SG.Game

variable {I S X : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def step (i : I) (l : ℝ) (u : S → ℝ) (s : S) (x : Profile A) (b : A i) : ℝ :=
  (joint (update x i (Law.dirac b))).avg fun a =>
    l * G.r s a i + (1-l) * (G.q s a).avg u

theorem step_continuous (i : I) (l : ℝ) (u : S → ℝ) (s : S) (b : A i) :
    Continuous fun x => G.step i l u s x b := by
  apply Law.continuous_avg
  · exact continuous_joint.comp ((continuous_update i).comp (continuous_id.prodMk continuous_const))
  · exact fun _ => continuous_const

def AtValue (i : I) (l : ℝ) (Y : S → X → Profile A) (u : S → ℝ) (s : S) (z : ℝ) : Prop :=
  (∃ y : X, ∀ b, G.step i l u s (Y s y) b ≤ z) ∧
    ∀ y : X, ∃ b, z ≤ G.step i l u s (Y s y) b

def Equation (i : I) (l : ℝ) (Y : S → X → Profile A) (u : S → ℝ) : Prop :=
  ∀ s, G.AtValue i l Y u s (u s)

def Bellman (i : I) (l : ℝ) (u : S → ℝ) := G.Equation i l (fun _ => id) u

def Best (i : I) (l : ℝ) (x : S → Profile A) (u : S → ℝ) :=
  G.Equation i l (fun s (_ : Unit) => x s) u

variable {G} {i : I} {l l' : ℝ} {u w : S → ℝ} {s : S} {Y : S → X → Profile A}

theorem step_bound (hb : G.Normal) (hl : l ∈ Icc (0:ℝ) 1) (hu : ∀ s, u s ∈ Icc (0:ℝ) 1)
    (s : S) (x : Profile A) (b : A i) : G.step i l u s x b ∈ Icc (0:ℝ) 1 := by
  apply Law.range
  intro a
  have hq := (G.q s a).range hu
  exact ⟨add_nonneg (mul_nonneg hl.1 (hb s a i).1) (mul_nonneg (sub_nonneg.mpr hl.2) hq.1),
    (add_le_add (mul_le_of_le_one_right hl.1 (hb s a i).2)
      (mul_le_of_le_one_right (sub_nonneg.mpr hl.2) hq.2)).trans_eq (by ring)⟩

theorem step_diff (hl : l ≤ 1) {D : ℝ} (h : ∀ t, u t - w t ≤ D)
    (G : Game S A) (s : S) (x : Profile A) (b : A i) :
    G.step i l u s x b - G.step i l w s x b ≤ (1-l)*D := by
  unfold step
  rw [← Law.sub]
  apply Law.upper
  intro a
  rw [add_sub_add_left_eq_sub,← mul_sub,← Law.sub]
  exact mul_le_mul_of_nonneg_left (Law.upper _ h) (sub_nonneg.mpr hl)

theorem step_param (hb : G.Normal) (hu : ∀ t, u t ∈ Icc (0:ℝ) 1)
    (s : S) (x : Profile A) (b : A i) :
    |G.step i l u s x b - G.step i l' u s x b| ≤ |l-l'| := by
  unfold step
  rw [← Law.sub]
  apply Law.abs_le
  intro a _
  have hq := (G.q s a).range hu
  rw [show l*G.r s a i+(1-l)*(G.q s a).avg u -
      (l'*G.r s a i+(1-l')*(G.q s a).avg u) =
      (l-l') * (G.r s a i - (G.q s a).avg u) by ring,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [hq.1,hq.2,(hb s a i).1,(hb s a i).2]

theorem AtValue.le {a b : ℝ} (hu : G.AtValue i l Y u s a) (hw : G.AtValue i l' Y w s b)
    {D : ℝ} (h : ∀ x (c : A i), G.step i l u s x c - G.step i l' w s x c ≤ D) :
    a - b ≤ D := by
  obtain ⟨y,hy⟩ := hw.1
  obtain ⟨c,hc⟩ := hu.2 y
  linarith [hy c,h (Y s y) c]

theorem equation_exists [∀ i, Nonempty (A i)] [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (hb : G.Normal) (i : I) (hl : l ∈ Icc (0:ℝ) 1) (Y : S → X → Profile A)
    (hc : ∀ s, Continuous (Y s)) :
    ∃ u : S → ℝ, (∀ s, u s ∈ Icc (0:ℝ) 1) ∧ G.Equation i l Y u := by
  choose T hT using fun (u : S → ℝ) s => minimum_exists (f := fun x => G.step i l u s (Y s x))
    (fun b => (G.step_continuous i l u s b).comp (hc s))
  have h (u s) : G.AtValue i l Y u s (T u s) := hT u s
  have hcont : Continuous T := by
    apply continuous_pi
    intro s
    apply continuous_one_lip
    intro u w
    apply (h u s).le (h w s)
    intro x b
    have hd : ∀ t, u t - w t ≤ dist u w :=
      fun t => (abs_le.mp (coordinate_dist u w t)).2
    exact (step_diff hl.2 hd G s x b).trans
      (mul_le_of_le_one_left dist_nonneg (sub_le_self _ hl.1))
  let f := fun (u : S → unitInterval) s => T (fun t => (u t).val) s
  have hunit (u : S → unitInterval) (s) : f u s ∈ Icc (0:ℝ) 1 := by
    obtain ⟨⟨x,hx⟩,hh⟩ := h (fun t => (u t).val) s
    obtain ⟨b,hb'⟩ := hh x
    have hh' := step_bound hb hl (fun t => (u t).property) s (Y s x) b
    exact ⟨hh'.1.trans (hx b),hb'.trans hh'.2⟩
  have cf : Continuous f :=
    hcont.comp (continuous_pi fun t => continuous_subtype_val.comp (continuous_apply t))
  obtain ⟨u,hu⟩ := cubeFPP S (fun z s => ⟨f z s,hunit z s⟩)
    (continuous_pi fun s => ((continuous_apply s).comp cf).subtype_mk _)
  refine ⟨fun s => (u s).val,fun s => (u s).property,fun s => ?_⟩
  have eq : T (fun t => (u t).val) s = (u s).val := congrArg Subtype.val (congrFun hu s)
  dsimp only
  rw [← eq]
  exact h _ _

/-- Comparison at the state maximizing a possible violation. -/
theorem compare_step (hl : l ∈ Ioc (0:ℝ) 1) {D : ℝ}
    (h : ∀ s, ∃ (x : Profile A) (b : A i),
      u s - w s ≤ D + G.step i l u s x b - G.step i l w s x b) (t : S) :
    l * (u t - w t) ≤ D := by
  obtain ⟨s,_,hs⟩ := Finset.univ.exists_max_image (fun s => u s - w s)
    ⟨t,Finset.mem_univ _⟩
  have hm : ∀ z, u z - w z ≤ u s - w s := fun z => hs z (Finset.mem_univ _)
  obtain ⟨x,b,hb⟩ := h s
  have hd := step_diff hl.2 hm G s x b
  linarith [mul_le_mul_of_nonneg_left (hm t) hl.1.le]

theorem Equation.diff (hb : G.Normal) (hl : l ∈ Ioc (0:ℝ) 1)
    (hu : G.Equation i l Y u) (hw : G.Equation i l' Y w)
    (hw' : ∀ t, w t ∈ Icc (0:ℝ) 1) (t : S) : l * (u t - w t) ≤ |l-l'| := by
  apply compare_step (G := G) (i := i) hl _ t
  intro s
  obtain ⟨x,hx⟩ := (hw s).1
  obtain ⟨b,hb'⟩ := (hu s).2 x
  refine ⟨Y s x,b,?_⟩
  linarith [hx b,(abs_le.mp (step_param (l := l) (l' := l') hb hw' s (Y s x) b)).2]

theorem Bellman.le_best {x : S → Profile A} (hl : l ∈ Ioc (0:ℝ) 1)
    (hu : G.Bellman i l u) (hw : G.Best i l x w) (t : S) : u t ≤ w t := by
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hl.1
  apply compare_step (G := G) (i := i) hl _ t
  intro s
  obtain ⟨b,hb⟩ := (hu s).2 (x s)
  obtain ⟨_,hx⟩ := (hw s).1
  refine ⟨x s,b,?_⟩
  change u s ≤ G.step i l u s (x s) b at hb
  have ht : G.step i l w s (x s) b ≤ w s := hx b
  linarith

variable (G)
def value (i : I) (l : ℝ) : S → ℝ :=
  if h : ∃ u : S → ℝ, (∀ s, u s ∈ Icc (0:ℝ) 1) ∧ G.Bellman i l u then h.choose else 0

variable {G} [∀ i, Nonempty (A i)]

theorem value_spec (hb : G.Normal) (i : I) (hl : l ∈ Icc (0:ℝ) 1) :
    (∀ s, G.value i l s ∈ Icc (0:ℝ) 1) ∧ G.Bellman i l (G.value i l) := by
  letI : Nonempty (Profile A) := ⟨point (fun _ => Classical.arbitrary _)⟩
  have h : ∃ u : S → ℝ, (∀ s, u s ∈ Icc (0:ℝ) 1) ∧ G.Bellman i l u :=
    equation_exists hb i hl (fun _ => id) (fun _ => continuous_id)
  unfold value
  rw [dif_pos h]
  exact h.choose_spec

theorem best_exists (hb : G.Normal) (i : I) (hl : l ∈ Icc (0:ℝ) 1) (x : S → Profile A) :
    ∃ w : S → ℝ, (∀ s, w s ∈ Icc (0:ℝ) 1) ∧ G.Best i l x w :=
  equation_exists hb i hl (fun s (_ : Unit) => x s) (fun _ => continuous_const)

theorem value_continuous (hb : G.Normal) (i : I) (s : S) :
    ContinuousOn (fun l => G.value i l s) (Ioc (0:ℝ) 1) := by
  intro l hl
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (l/2) (l/2*ε),lt_min (by linarith [hl.1]) (mul_pos (by linarith [hl.1]) hε),?_⟩
  intro l' hl' hdist
  rw [Real.dist_eq,lt_min_iff,abs_lt] at hdist
  obtain ⟨ha,hd⟩ := hdist
  change |l'-l| < l/2*ε at hd
  obtain ⟨hu,hu'⟩ := value_spec hb i (Ioc_subset_Icc_self hl)
  obtain ⟨hw,hw'⟩ := value_spec hb i (Ioc_subset_Icc_self hl')
  have h₁ := Equation.diff hb hl hu' hw' hw s
  have h₂ := Equation.diff hb hl' hw' hu' hu s
  rw [abs_sub_comm] at h₁
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hl.1.le
    linarith [mul_pos hl.1 hε]
  · apply lt_of_mul_lt_mul_left _ hl'.1.le
    linarith [mul_lt_mul_of_pos_right (show l/2 < l' by linarith [ha.1]) hε]

end SG.Game
