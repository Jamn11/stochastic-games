import GameTheory.Geometry.Face

/-! Generic simultaneous tilt for a finite family of functions and
affine face restrictions. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Tilt
variable {I : Type} [Fintype I] [DecidableEq I]
  {f g : (I → ℝ) → ℝ} {c d : I → ℝ} {J K : Set I}

def branch (f : (I → ℝ) → ℝ) (J : Set I) (c b x : I → ℝ) :=
  adjust f b (mask J c x)

omit [DecidableEq I] in
theorem continuous_branch (hf : ContDiff ℝ 2 f) (J : Set I) (c : I → ℝ) :
    Continuous (fun z : (I → ℝ) × (I → ℝ) => branch f J c z.1 z.2) := by
  have hh := (mask_reg J c).continuous.comp
    (continuous_snd : Continuous (Prod.snd : (I → ℝ) × (I → ℝ) → _))
  unfold branch adjust Moment.linear
  exact (hf.continuous.comp hh).add (continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp hh))

theorem branch_grad (hf : ContDiff ℝ 2 f) {u : (I → ℝ) → I → ℝ} {b x : I → ℝ}
    (hu : DifferentiableAt ℝ u b) (he : u b = mask J b x)
    (hx : Fixed J c x) (hs : Stationary (adjust f b) J x) (i : I) :
    grad (fun a => branch f J c a (u a)) b i = x i := by
  have hd : DifferentiableAt ℝ (fun a => mask J c (u a)) b :=
    ((mask_reg J c).differentiable (by norm_num) _).comp b hu
  have h₁ : mask J c (u b) = x := he ▸ mask_lift hx _
  have h₂ : ∀ a, Fixed J c (mask J c (u a)) :=
    fun _ _ hi => if_neg hi
  exact (envelope hf hd h₂ (h₁.symm ▸ hs) i).trans (congrFun h₁ i)

def Separate (f g : (I → ℝ) → ℝ) (J K : Set I) (c d : I → ℝ) :=
  ∀ x y, Fixed J c x → Fixed K d y → Stationary f J x → Stationary g K y → f x = g y → x = y

theorem separate_residual (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (J K : Set I) (c d : I → ℝ) :
    ∀ᶠ b in residual (I → ℝ), Separate (adjust f b) (adjust g b) J K c d := by
  filter_upwards [branch_collision (test_reg hf J c J) (test_reg hg K d K)
    (branch f J c) (branch g K d) (continuous_branch hf J c) (continuous_branch hg K d)]
    with b hb
  intro x y hx hy hs ht he
  have hh : branch f J c b (mask J b x) = branch g K d b (mask K b y) := by
    simpa only [branch,mask_lift hx,mask_lift hy] using he
  obtain ⟨u,v,hu,hv,hdu,hdv,hfg⟩ := hb _ _ (test_eq hf hx hs Subset.rfl)
    (test_eq hg hy ht Subset.rfl) hh
  ext i
  rw [← branch_grad hf hdu hu hx hs i,← branch_grad hg hdv hv hy ht i]
  unfold grad
  rw [hfg.fderiv_eq]

variable {S R : Type}

structure Generic (W : S → (I → ℝ) → ℝ) (c : R → I → ℝ) : Prop where
  good : ∀ s J a, Good (W s) J (c a)
  separate : ∀ s t J K a b, Separate (W s) (W t) J K (c a) (c b)

theorem choose_tilt [Fintype S] [Fintype R] (f : S → (I → ℝ) → ℝ)
    (hf : ∀ s, ContDiff ℝ 2 (f s)) (c : R → I → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ b : I → ℝ, ‖b‖ < r ∧ Generic (fun s => adjust (f s) b) c := by
  have h₁ : ∀ᶠ b in residual (I → ℝ), ∀ s J a, Good (adjust (f s) b) J (c a) :=
    eventually_all.mpr fun s => eventually_all.mpr fun J => eventually_all.mpr fun a =>
      good_residual (hf s) J (c a)
  have h₂ : ∀ᶠ b in residual (I → ℝ), ∀ s t J K a a',
      Separate (adjust (f s) b) (adjust (f t) b) J K (c a) (c a') :=
    eventually_all.mpr fun s => eventually_all.mpr fun t => eventually_all.mpr fun J =>
      eventually_all.mpr fun K => eventually_all.mpr fun a => eventually_all.mpr fun a' =>
        separate_residual (hf s) (hf t) J K (c a) (c a')
  have hd := dense_of_mem_residual (h₁.and h₂)
  obtain ⟨b,hb,h⟩ := hd.inter_open_nonempty (Metric.ball 0 r) Metric.isOpen_ball
    ⟨_,Metric.mem_ball_self hr⟩
  exact ⟨b,by simpa only [Metric.mem_ball,dist_zero_right] using hb,⟨h.1,h.2⟩⟩

end SG.Tilt
