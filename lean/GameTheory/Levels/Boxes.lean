import GameTheory.Levels.Fork

/-! Sublevel notation in the stochastic game. At a point common to
several boxes, alignment means that every active lower face is shared. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s t : S}
  {η a : ℝ} {C : Smoothing I η} {x v : I → ℝ} {U V : Set (I → ℝ)}

structure Scene (G : Game S A) (T : Set S) (C : Smoothing I η) : Prop where
  obs : G.Obstruction T η
  generic : G.Generic T C

def low (G : Game S A) (s : S) (η : ℝ) (i : I) := G.level s i - η/8

abbrev below (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (a : ℝ) :=
  sublevel (G.innerBox s η) (G.W T C s) a

abbrev basin (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (a : ℝ) :=
  well (G.innerBox s η) (G.W T C s) a

abbrev Basin (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (a : ℝ) :=
  Well (G.innerBox s η) (G.W T C s) a

abbrev Meets (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (a : ℝ) :=
  Meeting (G.innerBox s η) (G.W T C s) a

abbrev Down (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) :=
  Downslope (G.low s η) (fun _ => 7/8) (G.W T C s)

def Aligned (G : Game S A) (D : Set S) (η : ℝ) (x : I → ℝ) :=
  ∀ s ∈ D, ∀ i, G.Floor η s x i → ∀ t ∈ D, G.level s i = G.level t i

theorem Aligned.sub (ha : G.Aligned D η x) (he : E ⊆ D) : G.Aligned E η x :=
  fun _ hs _ hi _ ht => ha _ (he hs) _ hi _ (he ht)

theorem Aligned.floor (ha : G.Aligned D η x) (hs : s ∈ D) (ht : t ∈ D) {i : I}
    (hi : G.Floor η s x i) : G.Floor η t x i := by
  unfold Floor at *
  rw [← ha _ hs i hi _ ht]; exact hi

theorem Aligned.slack (ha : G.Aligned D η x) (hx : G.InAll D η x)
    (hs : s ∈ D) (ht : t ∈ D) (i : I) (hi : G.low s η i < x i) : G.low t η i < x i :=
  (show G.low t η i ≤ x i from (hx t ht).1 i).lt_of_ne
    fun he => hi.ne (ha.floor ht hs (i:=i) he.symm).symm

theorem Aligned.one (ha : G.Aligned D η x) (hx : G.InAll D η x) (hs : s ∈ D) (ht : t ∈ D) :
    ∀ᶠ y in 𝓝 x, y ∈ G.innerBox s η → y ∈ G.innerBox t η := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ i, G.low s η i ≤ y i → G.low t η i ≤ y i := by
    apply eventually_all.mpr
    intro i
    rcases (show G.low t η i ≤ x i from (hx t ht).1 i).eq_or_lt with he|he
    · have h' := ha.floor ht hs (i:=i) he.symm
      exact Eventually.of_forall fun _ hy => he.trans_le ((show x i = G.low s η i from h').trans_le hy)
    exact ((continuous_apply i).continuousAt.eventually (lt_mem_nhds he)).mono fun _ hy _ => hy.le
  exact hh.mono fun _ hy hz => ⟨fun i => hy i (hz.1 i),hz.2⟩

theorem Aligned.boxes (ha : G.Aligned D η x) (hx : G.InAll D η x) (hs : s ∈ D) (ht : t ∈ D) :
    ∀ᶠ y in 𝓝 x, y ∈ G.innerBox s η ↔ y ∈ G.innerBox t η :=
  (ha.one hx hs ht).and (ha.one hx ht hs) |>.mono fun _ h => ⟨h.1,h.2⟩

theorem Aligned.critical (ha : G.Aligned D η x) (hx : G.InAll D η x) (hs : s ∈ D) (ht : t ∈ D)
    (he : G.Agrees T C D x) (hc : G.Critical T C s x) : G.Critical T C t x := by
  have hg (i) : grad (G.W T C t) x i = grad (G.W T C s) x i := by
    rw [grad,grad,(he t ht s hs).fderiv_eq]
  exact ⟨fun i hi => by rw [hg]; exact hc.plus i hi,
    fun i hi => by rw [hg]; exact hc.minus i (ha.slack hx ht hs i hi)⟩

variable [∀ i, Nonempty (A i)]

theorem Scene.regular (h : G.Scene T C) (s : S) : ContDiff ℝ 2 (G.W T C s) :=
  h.obs.regular C s

theorem Scene.basin (h : G.Scene T C) (hx : x ∈ G.below T C s a) :
    G.Basin T C s a (G.basin T C s a x) :=
  ⟨convex_Icc _ _,isCompact_Icc,(h.regular s).continuous,_,hx,rfl⟩

theorem Scene.negative (h : G.Scene T C) (hx : x ∈ G.innerBox s η)
    (hc : G.Critical T C s x) (hl : ¬G.LocalMin T C s x) : ∃ v, G.Down T C s x v := by
  have hg := inner_grid hx
  obtain ⟨b,hb⟩ := hg.exists
  have hn := (Tilt.Generic.good h.generic s _ b).nonsingular x hb
    (Constrained.stationary hc)
  obtain ⟨v,hv,hd⟩ := Constrained.negative hc hx (h.regular s)
    (h.generic.transverse hg (Constrained.stationary hc)) hn hl
  exact ⟨v,hx,h.regular s,hc,hv,hd⟩

theorem Scene.orient (h : G.Scene T C) (hm : G.Meets T C s a U V x) :
    ∃ v, G.Down T C s x v ∧ RayIn U x v ∧ RayIn V x (-v) := by
  obtain ⟨v,hv⟩ := h.negative (hm.left.box hm.here) (hm.critical (h.regular s)) hm.below
  exact hm.orient hv

end SG.Game
