import GameTheory.Levels.Rays

/-! At most two components can touch a generic critical point from
below. If two do touch, a free descending line can be oriented to
enter the designated lower component along the positive ray. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {x v l u : I → ℝ} {a : ℝ}
  {B U V R : Set (I → ℝ)} {f : (I → ℝ) → ℝ}

omit [DecidableEq I] in
theorem Well.covered (h : Well B f a R) (hr : x ∈ closure R)
    (hu : Well B f a U) (hv : Well B f a V)
    (hc : ∀ᶠ y in 𝓝 x, y ∈ sublevel B f a → y ∈ U ∪ V) : R = U ∨ R = V := by
  obtain ⟨y,hy,he⟩ := ((mem_closure_iff_frequently.mp hr).and_eventually hc).exists
  exact (he (h.sub hy)).imp (h.unique hu hy) (h.unique hv hy)

theorem Meeting.orient (h : Meeting (Icc l u) f a U V x) (hd : Downslope l u f x v) :
    ∃ d, Downslope l u f x d ∧ RayIn U x d ∧ RayIn V x (-d) := by
  have hm := h.level
  subst a
  obtain ⟨P,hp,hp'⟩ := hd.ray.well h.left.convex h.left.compact h.left.cont
  obtain ⟨M,hm,hm'⟩ := hd.neg.ray.well h.left.convex h.left.compact h.left.cont
  have hc := hd.cover hp hm hp' hm'
  have ht := h.right.covered h.there hp hm hc
  rcases h.left.covered h.here hp hm hc with hu|hu
  · have hv := ht.resolve_left (fun he => h.ne (hu.trans he.symm))
    exact ⟨v,hd,hu.symm ▸ hp',hv.symm ▸ hm'⟩
  have hv := ht.resolve_right (fun he => h.ne (hu.trans he.symm))
  exact ⟨-v,hd.neg,hu.symm ▸ hm',by rw [neg_neg,hv]; exact hp'⟩

theorem Downslope.other (hd : Downslope l u f x v) (hu : Well (Icc l u) f a U)
    (he : f x = a) (hp : RayIn U x v) (hn : ∀ᶠ r in 𝓝[>] (0:ℝ), x+r • (-v) ∉ U) :
    ∃ V, Meeting (Icc l u) f a U V x ∧ RayIn V x (-v) := by
  subst a
  obtain ⟨V,hv,hv'⟩ := hd.neg.ray.well hu.convex hu.compact hu.cont
  refine ⟨V,⟨hu,hv,?_,hp.limit,hv'.limit⟩,hv'⟩
  obtain ⟨r,hr,hr'⟩ := (hn.and hv').exists
  exact fun h => hr (h.symm ▸ hr')

omit [DecidableEq I] in
theorem Meeting.opposite (h : Meeting B f a U V x) (hn : RayIn V x (-v)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), x+r • (-v) ∉ U :=
  hn.mono fun _ hr hh => h.ne (h.left.unique h.right hh hr)

omit [DecidableEq I] in
theorem second_eq {g : (I → ℝ) → ℝ} (he : f =ᶠ[𝓝 x] g) (v : I → ℝ) :
    second f x v = second g x v := by
  have hh : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := he.fderiv
  rw [second,second,hh.fderiv_eq]

end SG
