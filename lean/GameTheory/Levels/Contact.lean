import GameTheory.Levels.Well

/-! A feasible strict descent direction prevents distinct components
from having a common boundary point. This works on a smaller box as
long as the component approaches the point from inside that box. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {x v l u : I → ℝ} {a : ℝ}
  {B U V : Set (I → ℝ)} {f : (I → ℝ) → ℝ}

omit [DecidableEq I] in
theorem Well.step (h : Well B f a U) (hb : Icc l u ⊆ B) (hs : U ⊆ Icc l u)
    (hx : x ∈ closure U) (he : f x = a) (hf : ContDiff ℝ 2 f)
    (hv : Inward l u x v) (hd : fderiv ℝ f x v < 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), x + r • v ∈ U := by
  have hm := closure_minimal hs isClosed_Icc hx
  subst a
  filter_upwards [(hv.first hm hf hd).local_path (convex_Icc _ _) hf.continuous hm trivial]
    with r hr
  obtain ⟨y,hy,hj⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hr.2).exists
  exact h.contains hy ((hj ⟨hs hy,(h.sub hy).2⟩ trivial).mono
    (fun _ hz => ⟨hb hz.1,hz.2⟩))

omit [DecidableEq I] in
theorem Well.enters (h : Well (Icc l u) f a U) (hx : x ∈ closure U)
    (hf : ContDiff ℝ 2 f) (hv : Inward l u x v) (hd : fderiv ℝ f x v < 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), x + r • v ∈ U := by
  by_cases hm : x ∈ U
  · have hh := (hv.first (h.box hx) hf hd).local_path h.convex hf.continuous (h.box hx) trivial
    filter_upwards [hh,(line_tendsto x v).eventually (h.near hm)] with r hr hn
    exact hn hr.1.1
  exact h.step Subset.rfl (fun _ hy => (h.sub hy).1) hx (h.boundary hx hm) hf hv hd

omit [Fintype I] in
theorem axis_in (_hx : x ∈ Icc l u) {i : I} (hi : x i < u i) : Inward l u x (axis i) := by
  constructor
  · intro j _; rw [axis_apply]; split <;> norm_num
  intro j hj
  have he : j ≠ i := by rintro rfl; exact hi.ne hj
  simp [axis_apply,he]

omit [Fintype I] in
theorem neg_axis_in (_hx : x ∈ Icc l u) {i : I} (hi : l i < x i) :
    Inward l u x (-axis i) := by
  constructor
  · intro j hj
    have he : j ≠ i := by rintro rfl; exact hi.ne hj.symm
    simp [axis_apply,he]
  intro j _; rw [Pi.neg_apply,axis_apply]; split <;> norm_num

omit [Fintype I] in
theorem constrained_of_inward (hx : x ∈ Icc l u)
    (h : ∀ v, Inward l u x v → 0 ≤ fderiv ℝ f x v) : Constrained f l u x := by
  refine ⟨fun _ hi => h _ (axis_in hx hi),fun i hi => ?_⟩
  simpa only [grad,map_neg,neg_nonneg] using h _ (neg_axis_in hx hi)

structure Meeting (B : Set (I → ℝ)) (f : (I → ℝ) → ℝ) (a : ℝ)
    (U V : Set (I → ℝ)) (x : I → ℝ) : Prop where
  left : Well B f a U
  right : Well B f a V
  ne : U ≠ V
  here : x ∈ closure U
  there : x ∈ closure V

namespace Meeting
omit [DecidableEq I] in
theorem swap (h : Meeting B f a U V x) : Meeting B f a V U x :=
  ⟨h.right,h.left,h.ne.symm,h.there,h.here⟩

omit [DecidableEq I] in
theorem level (h : Meeting B f a U V x) : f x = a :=
  (h.left.bound _ h.here).eq_of_not_lt fun hl => h.ne
    (h.left.unique h.right (h.left.lower h.here hl) (h.right.lower h.there hl))

theorem critical (h : Meeting (Icc l u) f a U V x) (hf : ContDiff ℝ 2 f) :
    Constrained f l u x := by
  apply constrained_of_inward (h.left.box h.here)
  intro v hv
  by_contra! hd
  obtain ⟨_,hu,hv'⟩ := ((h.left.enters h.here hf hv hd).and
    (h.right.enters h.there hf hv hd)).exists
  exact h.ne (h.left.unique h.right hu hv')

omit [DecidableEq I] in
theorem below (h : Meeting B f a U V x) :
    ¬∀ᶠ y in 𝓝 x, y ∈ B → f x ≤ f y := by
  intro hh
  obtain ⟨y,hy,he⟩ := ((mem_closure_iff_frequently.mp h.here).and_eventually hh).exists
  exact (h.left.sub hy).2.not_le (h.level.symm.trans_le (he (h.left.sub hy).1))

end Meeting
end SG
