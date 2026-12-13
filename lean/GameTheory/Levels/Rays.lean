import GameTheory.Levels.Contact

/-! A negative line supplies two rays in the lower sublevel. Every
sufficiently close lower point is joined to one of their endpoints.
This does not require a choice of Morse coordinates. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {x v l u : I → ℝ} {a : ℝ}
  {B U V : Set (I → ℝ)} {f : (I → ℝ) → ℝ}

def RayIn (U : Set (I → ℝ)) (x d : I → ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), x+r • d ∈ U

omit [DecidableEq I] in
theorem RayIn.limit (h : RayIn U x v) : x ∈ closure U := mem_closure_of_tendsto (line_tendsto x v) h

omit [DecidableEq I] in
theorem RayIn.well (h : RayIn (sublevel B f a) x v) (hc : Convex ℝ B) (hk : IsCompact B)
    (hf : Continuous f) : ∃ U, Well B f a U ∧ RayIn U x v := by
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  let g := fun t : ℝ => x+t • v
  have ha : g '' Ioo 0 r ⊆ sublevel B f a := by rintro _ ⟨t,ht,rfl⟩; exact hh ht
  obtain ⟨b,hb⟩ := nonempty_Ioo.mpr (show 0 < r from hr)
  have he : g b ∈ sublevel B f a := hh hb
  have hw : Well B f a (SG.well B f a (g b)) := ⟨hc,hk,hf,_,he,rfl⟩
  refine ⟨_,hw,?_⟩
  have hp := isPreconnected_Ioo (a:=(0:ℝ)) (b:=r) |>.image g
    (show Continuous g by unfold g; fun_prop).continuousOn
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r from hr)] with t ht
  exact hw.absorb hp ha (well_self he) ⟨_,hb,rfl⟩ ⟨_,ht,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem ray_ceiling (h : RayIn (sublevel B f (f x)) x v)
    (h' : RayIn (sublevel B f (f x)) x (-v)) : Ceiling f x v := by
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨s,hs,hh'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h'
  refine ⟨0,?_⟩
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos (show 0 < s from hs)) (show 0 < r from hr)] with t ht
  rw [zero_mul,add_zero]
  rcases lt_trichotomy 0 t with h|h|h
  · exact (hh (show t ∈ Ioo 0 r from ⟨h,ht.2⟩)).2.le
  · simp [← h]
  have he : f (x + (-t) • (-v)) < f x :=
    (hh' (show -t ∈ Ioo 0 s from ⟨neg_pos.mpr h,by linarith [ht.1]⟩)).2
  simpa only [neg_smul,smul_neg,neg_neg] using he.le

structure Downslope (l u : I → ℝ) (f : (I → ℝ) → ℝ) (x d : I → ℝ) : Prop where
  box : x ∈ Icc l u
  smooth : ContDiff ℝ 2 f
  critical : Constrained f l u x
  free : Tilt.Free (freeAt l u x) d
  drop : second f x d < 0

namespace Downslope

theorem nz (h : Downslope l u f x v) : v ≠ 0 := by
  rintro rfl
  simpa [second] using h.drop

theorem neg (h : Downslope l u f x v) : Downslope l u f x (-v) := by
  refine ⟨h.box,h.smooth,h.critical,?_,by rw [second_neg]; exact h.drop⟩
  intro i hi
  simp [h.free i hi]

theorem inward (h : Downslope l u f x v) : Inward l u x v :=
  ⟨fun i hi => le_of_eq (h.free i (fun he => he.1.ne hi.symm)).symm,
    fun i hi => le_of_eq (h.free i (fun he => he.2.ne hi))⟩

theorem path (h : Downslope l u f x v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), x+r • v ∈ sublevel (Icc l u) f (f x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ sublevel (Icc l u) f (f x) → fderiv ℝ f y v ≤ 0 →
        JoinedIn (sublevel (Icc l u) f (f x)) y (x+r • v) :=
  (h.inward.second h.box h.smooth h.drop).local_path (convex_Icc _ _)
    h.smooth.continuous h.box (h.critical.stationary.zero h.free).le

theorem ray (h : Downslope l u f x v) : RayIn (sublevel (Icc l u) f (f x)) x v :=
  h.path.mono fun _ hr => hr.1

theorem ceiling (h : Downslope l u f x v) : Ceiling f x v := ray_ceiling h.ray h.neg.ray

theorem cover (h : Downslope l u f x v) (hu : Well (Icc l u) f (f x) U)
    (hv : Well (Icc l u) f (f x) V) (hp : RayIn U x v) (hm : RayIn V x (-v)) :
    ∀ᶠ y in 𝓝 x, y ∈ sublevel (Icc l u) f (f x) → y ∈ U ∪ V := by
  obtain ⟨_,ha,hb⟩ := (h.path.and hp).exists
  obtain ⟨_,ha',hb'⟩ := (h.neg.path.and hm).exists
  filter_upwards [ha.2,ha'.2] with y hy hy'
  intro he
  rcases le_total (fderiv ℝ f y v) 0 with h₁|h₁
  · exact Or.inl (hu.contains hb (hy he h₁).symm)
  exact Or.inr (hv.contains hb' (hy' he (by simpa only [map_neg,neg_nonpos])).symm)

end Downslope
end SG
