import GameTheory.Geometry.Choice

/-! One-sided derivatives at box minima, the face convention and
constancy of the lower values at a common minimum. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} [Fintype I] [DecidableEq I]
  {x l u : I → ℝ} {f : (I → ℝ) → ℝ}

omit [DecidableEq I] in
theorem slope_right (x v : I → ℝ) (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun t : ℝ => t⁻¹ * (f (x + t • v) - f x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x v)) := by
  simpa only [zero_add,zero_smul,add_zero,smul_eq_mul] using
    (along x v hf).tendsto_slope_zero_right

omit [DecidableEq I] in
theorem line_tendsto (x v : I → ℝ) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
  simpa only [zero_smul,add_zero] using (line_hasDeriv x v 0).continuousAt.continuousWithinAt
    (s := Ioi (0:ℝ)) |>.tendsto

omit [DecidableEq I] in
theorem direction_min {v : I → ℝ} (hf : DifferentiableAt ℝ f x)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f x ≤ f (x + t • v)) : 0 ≤ fderiv ℝ f x v := by
  apply ge_of_tendsto (slope_right x v hf)
  filter_upwards [h,self_mem_nhdsWithin] with t ht ht'
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht')) (sub_nonneg.mpr ht)

structure Constrained (f : (I → ℝ) → ℝ) (l u x : I → ℝ) : Prop where
  plus : ∀ i, x i < u i → 0 ≤ grad f x i
  minus : ∀ i, l i < x i → grad f x i ≤ 0

theorem constrained (hf : DifferentiableAt ℝ f x) (hx : x ∈ Icc l u)
    (h : ∀ᶠ z in 𝓝 x, z ∈ Icc l u → f x ≤ f z) : Constrained f l u x := by
  constructor
  · intro i hi
    apply direction_min (v := axis i) hf
    filter_upwards [(line_tendsto x (axis i)).eventually h,
      Ioo_mem_nhdsGT (sub_pos.mpr hi)] with t ht ht'
    apply ht
    constructor
    · intro j
      by_cases he : j = i
      · subst j
        simp only [Pi.add_apply,Pi.smul_apply,axis_self,smul_eq_mul,mul_one]
        exact (hx.1 i).trans (le_add_of_nonneg_right ht'.1.le)
      simpa [axis_apply,he] using hx.1 j
    intro j
    by_cases he : j = i
    · subst j
      simp only [Pi.add_apply,Pi.smul_apply,axis_self,smul_eq_mul,mul_one]
      linarith [ht'.2]
    simpa [axis_apply,he] using hx.2 j
  intro i hi
  suffices 0 ≤ fderiv ℝ f x (-axis i) by simpa only [grad,map_neg,neg_nonneg] using this
  apply direction_min hf
  filter_upwards [(line_tendsto x (-axis i)).eventually h,
    Ioo_mem_nhdsGT (sub_pos.mpr hi)] with t ht ht'
  apply ht
  constructor
  · intro j
    by_cases he : j = i
    · subst j
      simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,axis_self,smul_eq_mul,mul_neg,mul_one]
      linarith [ht'.2]
    simpa [axis_apply,he] using hx.1 j
  intro j
  by_cases he : j = i
  · subst j
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,axis_self,smul_eq_mul,mul_neg,mul_one]
    exact (add_le_of_nonpos_right (neg_nonpos.mpr ht'.1.le)).trans (hx.2 i)
  simpa [axis_apply,he] using hx.2 j

def freeAt (l u x : I → ℝ) := {i | l i < x i ∧ x i < u i}

omit [Fintype I] in
theorem Constrained.stationary (h : Constrained f l u x) :
    Tilt.Stationary f (freeAt l u x) x :=
  fun i hi => le_antisymm (h.minus i hi.1) (h.plus i hi.2)

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [Fintype S]
  {G : Game S A} {T : Set S} {η w : ℝ} {C : Smoothing I η} {s t : S} {J : Set I}

def OnGrid (G : Game S A) (η : ℝ) (J : Set I) (x : I → ℝ) :=
  ∀ i ∉ J, x i = 7/8 ∨ ∃ t, x i = G.level t i - η/8

theorem OnGrid.exists (h : G.OnGrid η J x) :
    ∃ a, Tilt.Fixed J (G.endpoints η a) x := by
  have hh (i : I) : ∃ a : Option S, i ∉ J → x i =
      (match a with | none => 7/8 | some t => G.level t i - η/8) := by
    by_cases hi : i ∈ J
    · exact ⟨none,fun hn => (hn hi).elim⟩
    rcases h i hi with e|⟨t,ht⟩
    · exact ⟨none,fun _ => e⟩
    exact ⟨some t,fun _ => ht⟩
  choose a ha using hh
  exact ⟨a,fun i hi => ha i hi⟩

def face (G : Game S A) (s : S) (η : ℝ) (x : I → ℝ) :=
  freeAt (fun i => G.level s i - η/8) (fun _ => 7/8) x

theorem inner_grid (h : x ∈ G.innerBox s η) : G.OnGrid η (G.face s η x) x := by
  intro i hi
  rcases (show x i ≤ 7/8 from h.2 i).eq_or_lt with he|he
  · exact Or.inl he
  exact Or.inr ⟨s,((show G.level s i - η/8 ≤ x i from h.1 i).eq_of_not_lt
    fun hh => hi ⟨hh,he⟩).symm⟩

theorem Generic.transverse (h : G.Generic T C) (hg : G.OnGrid η J x)
    (hs : Tilt.Stationary (G.W T C s) J x) (i : I) (hi : i ∉ J) :
    grad (G.W T C s) x i ≠ 0 := by
  obtain ⟨a,ha⟩ := hg.exists
  exact (Tilt.Generic.good h s J a).transverse x ha hs i hi

theorem Generic.distinct {K : Set I} {y : I → ℝ}
    (h : G.Generic T C) (hx : G.OnGrid η J x) (hy : G.OnGrid η K y)
    (hs : Tilt.Stationary (G.W T C s) J x) (ht : Tilt.Stationary (G.W T C t) K y)
    (he : G.W T C s x = G.W T C t y) : x = y := by
  obtain ⟨a,ha⟩ := hx.exists
  obtain ⟨b,hb⟩ := hy.exists
  exact Tilt.Generic.separate h s t J K a b _ _ ha hb hs ht he

variable [∀ i, Nonempty (A i)]

theorem Bottom.signs (h : G.Bottom T C x w) (H : G.Obstruction T η) (hs : s ∉ T) :
    Constrained (G.W T C s) (fun i => G.level s i - η/8) (fun _ => 7/8) x :=
  constrained ((H.regular C s).differentiable (by norm_num) x) (h.member s hs)
    (Eventually.of_forall fun _ hy => (h.value s hs).trans_le (h.least s hs _ hy))

theorem Bottom.floor (h : G.Bottom T C x w) (H : G.Obstruction T η) (hg : G.Generic T C)
    (hs : s ∉ T) (ht : t ∉ T) {i : I} (hi : x i = G.level s i - η/8) :
    G.level t i = G.level s i := by
  have hh := h.signs H ht
  have hu : x i < 7/8 := by linarith [(H.bounded.level s i).2,H.pos]
  have hd := hg.transverse (inner_grid (h.member s hs)) (h.signs H hs).stationary i
    (fun h' => hi.not_gt h'.1)
  have hl : G.level t i - η/8 ≤ x i := (h.member t ht).1 i
  have he := (h.agree s hs t ht).fderiv_eq (𝕜 := ℝ)
  rcases hl.eq_or_lt with hl|hl
  · linarith
  apply (hd _).elim
  unfold grad
  rw [he]
  exact le_antisymm (hh.minus i hl) (hh.plus i hu)

end Game
end SG
