import GameTheory.Levels.Slice

/-! The finite set of stationary levels used for induction. The grid
allows a different state's floor on each fixed coordinate. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG

theorem finite_isolated {X : Type} [TopologicalSpace X] {K : Set X} (h : IsCompact K)
    (hi : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ K → y = x) : K.Finite := by
  obtain ⟨A,_,ha⟩ := h.elim_nhds_subcover (fun x => {y | y ∈ K → y = x}) hi
  apply A.finite_toSet.subset
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (ha hx)
  exact (show x = y from he hx).symm ▸ hy

namespace Tilt
variable {I : Type} [Fintype I] [DecidableEq I] {f : (I → ℝ) → ℝ}
  {J : Set I} {c : I → ℝ} {K : Set (I → ℝ)}

theorem Good.finite (h : Good f J c) (hf : ContDiff ℝ 2 f) (hk : IsCompact K) :
    (K ∩ {x | Fixed J c x} ∩ {x | Stationary f J x}).Finite := by
  have hc : IsClosed {x | Fixed J c x} := by
    simp only [Fixed,setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have hs : IsClosed {x | Stationary f J x} := by
    simp only [Stationary,setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (grad_reg hf i).continuous continuous_const
  apply finite_isolated ((hk.inter_right hc).inter_right hs)
  exact fun _ hx => (h.isolated _ hx.1.2 hx.2).mono fun _ hy he => hy he.1.2 he.2

end Tilt
namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T : Set S} {s t : S}
  {η a : ℝ} {C : Smoothing I η} {x y : I → ℝ} {U V : Set (I → ℝ)}

def Special (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (x : I → ℝ) :=
  ∃ J, G.OnGrid η J x ∧ Tilt.Stationary (G.W T C s) J x

def stops (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) :=
  G.innerBox s η ∩ {x | G.Special T C s x}

def levels (G : Game S A) (T : Set S) (C : Smoothing I η) :=
  ⋃ s, G.W T C s '' (G.stops T C s)

theorem Special.level (hx : G.Special T C s x) (hm : x ∈ G.innerBox s η)
    (he : G.W T C s x = a) : a ∈ G.levels T C :=
  mem_iUnion.mpr ⟨s,x,⟨hm,hx⟩,he⟩

theorem Critical.special (hc : G.Critical T C s x) (hx : x ∈ G.innerBox s η) :
    G.Special T C s x := ⟨_,inner_grid hx,Constrained.stationary hc⟩

theorem Scene.unique (h : G.Scene T C) (hx : G.Special T C s x) (hy : G.Special T C t y)
    (he : G.W T C s x = G.W T C t y) : x = y := by
  obtain ⟨_,hx,hx'⟩ := hx
  obtain ⟨_,hy,hy'⟩ := hy
  exact h.generic.distinct hx hy hx' hy' he

variable [∀ i, Nonempty (A i)]
theorem Scene.finite (h : G.Scene T C) (s : S) : (G.stops T C s).Finite := by
  have hh (J : Set I) (b : I → Option S) := (Tilt.Generic.good h.generic s J b).finite
    (h.regular s) (show IsCompact (G.innerBox s η) from isCompact_Icc)
  apply (Set.finite_iUnion fun J => Set.finite_iUnion (hh J)).subset
  rintro x ⟨hx,J,hg,hs⟩
  obtain ⟨b,hb⟩ := hg.exists
  exact mem_iUnion.mpr ⟨J,mem_iUnion.mpr ⟨b,⟨hx,hb⟩,hs⟩⟩

theorem Scene.levels (h : G.Scene T C) : (G.levels T C).Finite :=
  Set.finite_iUnion fun s => (h.finite s).image _

theorem Scene.meeting (h : G.Scene T C) (hm : G.Meets T C s a U V x) : G.Special T C s x :=
  Critical.special (hm.critical (h.regular s)) (hm.left.box hm.here)

theorem Scene.at_min (h : G.Scene T C) (hu : G.Basin T C s a U) (hx : x ∈ U)
    (hm : ∀ y ∈ U, G.W T C s x ≤ G.W T C s y) : G.Special T C s x := by
  have hl : G.LocalMin T C s x := (hu.near hx).mono fun _ hy hh => hm _ (hy hh)
  exact (hl.critical h.obs (hu.sub hx).1).special (hu.sub hx).1

end Game
end SG
