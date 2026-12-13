import GameTheory.Continuation

/-!
The sublevel argument, Section 4 of the single-profile manuscript.
The hypotheses below are local inequalities, a pulse and a strict isolation
estimate. The global assertion that a positive cost floor is impossible is
proved, including the change of component at the end of the extended path.
-/
noncomputable section
open Set Filter Topology
namespace SG

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A box can include its boundary. A path component of a strict sublevel
is recorded with a chosen point of the component. -/
def sublevel (C : Set Y) (U : Y → ℝ) (a : ℝ) := {y | y ∈ C ∧ U y < a}

section Sublevel
variable {C : Set Y} {U : Y → ℝ} {a : ℝ} {u v : Y}

theorem near_join (hc : Convex ℝ C) (hU : Continuous U) (hv : v ∈ sublevel C U a) :
    ∀ᶠ w in 𝓝 v, w ∈ C → JoinedIn (sublevel C U a) v w := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hU (continuous_const (y := a))) v hv.2
  have hv' : v ∈ C ∩ Metric.ball v r := ⟨hv.1, Metric.mem_ball_self hr⟩
  have pc := (hc.inter (convex_ball v r)).isPathConnected ⟨v,hv'⟩
  filter_upwards [Metric.ball_mem_nhds v hr] with w hw hC
  exact (pc.joinedIn _ hv' w ⟨hC,hw⟩).mono (fun _ hx => ⟨hx.1,hb hx.2⟩)

theorem component_min (hc : Convex ℝ C) (hK : IsCompact C) (hU : Continuous U)
    (hu : u ∈ sublevel C U a) :
    ∃ v, JoinedIn (sublevel C U a) u v ∧
      ∀ w, JoinedIn (sublevel C U a) u w → U v ≤ U w := by
  let V := pathComponentIn u (sublevel C U a)
  have hsub : closure V ⊆ C :=
    closure_minimal (fun _ hx => (pathComponentIn_subset hx).1) hK.isClosed
  have h0 : u ∈ closure V := subset_closure (mem_pathComponentIn_self hu)
  obtain ⟨v,hv,hm⟩ := (hK.of_isClosed_subset isClosed_closure hsub).exists_isMinOn
    ⟨u,h0⟩ hU.continuousOn
  have hv' : v ∈ sublevel C U a := ⟨hsub hv, (hm h0).trans_lt hu.2⟩
  obtain ⟨w,hw,hj⟩ := ((mem_closure_iff_frequently.mp hv).and_eventually
    (near_join hc hU hv')).exists
  refine ⟨v, JoinedIn.trans hw (hj (pathComponentIn_subset hw).1).symm, ?_⟩
  exact fun w hw => hm (subset_closure hw)

/-- Relative clopenness pulled back to a closed graph. -/
theorem closed_colors {Z : Type} [TopologicalSpace Z] {S : Set Z} {g : Z → Y}
    (hc : Convex ℝ C) (hU : Continuous U) (hS : IsClosed S) (hg : Continuous g)
    (hm : MapsTo g S (sublevel C U a)) (u : Y) :
    IsClosed {w | w ∈ S ∧ JoinedIn (sublevel C U a) u (g w)} ∧
    IsClosed {w | w ∈ S ∧ ¬ JoinedIn (sublevel C U a) u (g w)} := by
  have aux (z : Z) (hz : z ∈ S) :
      ∀ᶠ w in 𝓝 z, w ∈ S → JoinedIn (sublevel C U a) (g z) (g w) := by
    have hf : Tendsto g (𝓝 z) (𝓝 (g z)) := hg.continuousAt
    filter_upwards [hf.eventually (near_join hc hU (hm hz))] with w hw hsw
    exact hw (hm hsw).1
  constructor
  · apply isClosed_iff_frequently.mpr
    intro z hz
    have hs := isClosed_iff_frequently.mp hS z (hz.mono (fun _ h => h.1))
    obtain ⟨w,hw,he⟩ := (hz.and_eventually (aux z hs)).exists
    exact ⟨hs, hw.2.trans (he hw.1).symm⟩
  · apply isClosed_iff_frequently.mpr
    intro z hz
    have hs := isClosed_iff_frequently.mp hS z (hz.mono (fun _ h => h.1))
    obtain ⟨w,hw,he⟩ := (hz.and_eventually (aux z hs)).exists
    exact ⟨hs,fun hj => hw.2 (hj.trans (he hw.1))⟩

omit [NormedSpace ℝ Y] in
theorem first_crossing {s : Y → ℝ} {S : Set Y} {b : ℝ}
    (hs : Continuous s) (hj : JoinedIn S u v) (hu : b < s u) (hv : s v ≤ b) :
    ∃ y, s y = b ∧ JoinedIn {w | w ∈ S ∧ b ≤ s w} u y := by
  obtain ⟨p,hp⟩ := hj
  let g := s ∘ p.extend
  have hg : Continuous g := hs.comp p.continuous_extend
  have h0 : b < g 0 := by simpa [g] using hu
  have h1 : g 1 ≤ b := by simpa [g] using hv
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn
    (show b ∈ Icc (g 1) (g 0) from ⟨h1,h0.le⟩)
  obtain ⟨t,⟨ht,htb⟩,hmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hg (continuous_const (y := b)))).exists_isMinOn
      (show (Icc (0:ℝ) 1 ∩ {a | g a = b}).Nonempty from ⟨r,hr,he⟩)
      (continuous_id.continuousOn)
  change g t = b at htb
  refine ⟨p.extend t, htb, Path.ofLine (f := fun a => p.extend (a * t))
    (by fun_prop) (by simp) (by simp), ?_⟩
  intro a
  change p.extend (a.val*t) ∈ S ∧ b ≤ g (a.val*t)
  have hpos := mul_nonneg a.property.1 ht.1
  have hle := mul_le_of_le_one_left ht.1 a.property.2
  constructor
  · rw [p.extend_extends ⟨hpos,hle.trans ht.2⟩]
    exact hp _
  · by_contra! h
    obtain ⟨c,hc,hcb⟩ := intermediate_value_Icc' hpos hg.continuousOn
      (show b ∈ Icc (g (a.val*t)) (g 0) from ⟨h.le,h0.le⟩)
    have htc : t ≤ c := hmin (show c ∈ Icc (0:ℝ) 1 ∩ {a | g a = b} from ⟨⟨hc.1,hc.2.trans (hle.trans ht.2)⟩,hcb⟩)
    have et : a.val*t = t := le_antisymm hle (htc.trans hc.2)
    exact h.ne ((congrArg g et).trans htb)

end Sublevel

variable {X : Type} [MetricSpace X]

/-- Data that would result from a strictly positive lower bound for the cost.
The same η may be used for smaller positive lower bounds throughout. -/
structure DescentData (Y X : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MetricSpace X] where
  C : Set Y
  U : Y → ℝ
  f : Y → X → X
  H : Y → X → Y
  p : X → ℝ
  s : Y → ℝ
  τ : ℝ
  η : ℝ
  hτ : 0 < τ
  hη : 0 < η
  convex : Convex ℝ C
  compact : IsCompact C
  cost : Continuous U
  fixed : Continuous (fun w : Y × X => f w.1 w.2)
  out : Continuous (fun w : Y × X => H w.1 w.2)
  prob : Continuous p
  slack : Continuous s
  bounded : ∀ y ∈ C, 0 ≤ U y ∧ U y ≤ 1
  bad : ∃ u ∈ C, s u ≤ τ
  landing : ∀ y ∈ C, ∀ x, f y x = x → H y x ∈ C ∧ U (H y x) ≤ U y
  safe : ∀ y ∈ C, ∀ x, f y x = x → p x = 0 → H y x = y ∧ 0 ≤ s y
  strict : ∀ y ∈ C, ∀ x, f y x = x → p x ≠ 0 → U (H y x) < U y
  separate : ∀ y ∈ C, τ / 2 ≤ s y → ∀ x, f y x = x → p x ≠ 0 →
    η ≤ p x ∧ U (H y x) ≤ U y - η
  pulse : ∀ y ∈ C, 0 ≤ s y → s y ≤ τ → ∃ z, U z ≤ U y - η ∧ s z ≤ τ ∧
    JoinedIn {w | w ∈ C ∧ U w ≤ U y ∧ s y - τ / 2 ≤ s w} y z

namespace DescentData
open Continuation
variable (D : DescentData Y X)

def O (a : ℝ) := sublevel D.C D.U a

def InPart (a : ℝ) (u y : Y) (x : X) := JoinedIn (D.O a) u (D.H y x)

def Failure (a : ℝ) := ∃ u ∈ D.O a, D.s u ≤ D.τ ∧ Reaches D.f u (D.InPart a u u)

theorem move {a : ℝ} {u v : Y} (hj : JoinedIn (D.O a) u v)
    (hr : Reaches D.f u (D.InPart a u u)) : Reaches D.f v (D.InPart a u v) := by
  obtain ⟨γ,hγ⟩ := hj
  have hγ' (t : ℝ) : γ.extend t ∈ D.O a := by
    obtain ⟨r,hr⟩ := (γ.extend_range ▸ (mem_range_self t : γ.extend t ∈ range γ.extend)
      : γ.extend t ∈ range γ)
    exact hr ▸ hγ r
  let g : ℝ × X → Y := fun w => D.H (γ.extend w.1) w.2
  have hg : Continuous g :=
    D.out.comp ((γ.continuous_extend.comp continuous_fst).prodMk continuous_snd)
  have hmap : MapsTo g {w | Fixed D.f γ.extend w} (D.O a) := by
    rintro ⟨t,x⟩ hx
    have m := D.landing _ (hγ' t).1 x hx
    exact ⟨m.1,m.2.trans_lt (hγ' t).2⟩
  apply hr.extend γ.continuous_extend γ.extend_zero γ.extend_one
    (fun w => JoinedIn (D.O a) u (g w))
  · exact closed_colors D.convex D.cost (fixed_closed D.fixed γ.continuous_extend) hg hmap u
  · intro x _
    simp [g,InPart]
  · intro x _
    simp [g,InPart]

/-- The key transfer. On the prefix with positive slack, keep the safe
branch, and exactly those other equilibria whose outputs land in the new
component. This selects only the safe branch at the old minimum. -/
theorem transfer {a : ℝ} {u v z : Y}
    (hr : Reaches D.f v (D.InPart a u v))
    (hsafe : ∀ x, D.f v x = x → (D.InPart a u v x ↔ D.p x = 0))
    (hj : JoinedIn {w | w ∈ D.O a ∧ D.τ / 2 ≤ D.s w} v z)
    (hz : z ∈ D.O (a-D.η)) (huz : JoinedIn (D.O a) u z) :
    Reaches D.f z (D.InPart (a-D.η) z z) := by
  obtain ⟨γ,hγ⟩ := hj
  have hγ' (t : ℝ) : γ.extend t ∈ D.O a ∧ D.τ / 2 ≤ D.s (γ.extend t) := by
    obtain ⟨r,e⟩ := (γ.extend_range ▸ (mem_range_self t : γ.extend t ∈ range γ.extend)
      : γ.extend t ∈ range γ)
    exact e ▸ hγ r
  let g : ℝ × X → Y := fun w => D.H (γ.extend w.1) w.2
  have hg : Continuous g :=
    D.out.comp ((γ.continuous_extend.comp continuous_fst).prodMk continuous_snd)
  let S := {w : ℝ × X | Fixed D.f γ.extend w ∧ D.η ≤ D.p w.2}
  have hS : IsClosed S := (fixed_closed D.fixed γ.continuous_extend).inter
    (isClosed_le continuous_const (D.prob.comp continuous_snd))
  have hmap : MapsTo g S (D.O (a-D.η)) := by
    rintro ⟨t,x⟩ ⟨hx,hp⟩
    have hh := hγ' t
    have hz' : D.p x ≠ 0 := (D.hη.trans_le hp).ne'
    have drop := (D.separate _ hh.1.1 hh.2 x hx hz').2
    exact ⟨(D.landing _ hh.1.1 x hx).1, drop.trans_lt (sub_lt_sub_right hh.1.2 _)⟩
  have hcols := closed_colors D.convex D.cost hS hg hmap z
  let L := fun w : ℝ × X => D.p w.2 = 0 ∨ JoinedIn (D.O (a-D.η)) z (g w)
  apply hr.extend γ.continuous_extend γ.extend_zero γ.extend_one L
  · have hs : IsClosed {w : ℝ × X | Fixed D.f γ.extend w ∧ D.p w.2 = 0} :=
      (fixed_closed D.fixed γ.continuous_extend).inter
        (isClosed_eq (D.prob.comp continuous_snd) continuous_const)
    have hp (w : ℝ × X) (hw : Fixed D.f γ.extend w) :
        D.η ≤ D.p w.2 ↔ D.p w.2 ≠ 0 :=
      ⟨fun h => (D.hη.trans_le h).ne',fun h =>
        (D.separate _ (hγ' w.1).1.1 (hγ' w.1).2 w.2 hw h).1⟩
    constructor
    · convert hs.union hcols.1 using 1
      ext w
      simp only [mem_union,mem_setOf_eq,L,S,O]
      by_cases hx : Fixed D.f γ.extend w
      · rw [hp w hx]; tauto
      · simp [hx]
    · convert hcols.2 using 1
      ext w
      simp only [mem_setOf_eq,L,S,O]
      by_cases hx : Fixed D.f γ.extend w
      · rw [hp w hx]; tauto
      · simp [hx]
  · intro x hx
    simp only [L,g,γ.extend_zero]
    constructor
    · exact fun h => Or.inl ((hsafe _ hx).mp h)
    · rintro (h|h)
      · exact (hsafe _ hx).mpr h
      · exact huz.trans (h.mono (fun _ hw => ⟨hw.1,hw.2.trans
          (sub_lt_self _ D.hη)⟩))
  · intro x hx
    simp only [L,g,γ.extend_one,InPart]
    refine or_iff_right_iff_imp.mpr ?_
    intro h
    rw [(D.safe _ hz.1 x hx h).1]
    exact JoinedIn.refl hz

theorem lower [CompactSpace X] (hb : FPP (unitInterval × X)) {a : ℝ}
    (failure : D.Failure a) : D.Failure (a-D.η) := by
  obtain ⟨u,hu,hs,hr⟩ := failure
  obtain ⟨v,hj,hmin⟩ := component_min D.convex D.compact D.cost hu
  have hv : v ∈ D.O a := hj.target_mem
  have hr' := D.move hj hr
  have hsafe : ∀ x, D.f v x = x → (D.InPart a u v x ↔ D.p x = 0) := by
    intro x hx
    constructor
    · intro h
      by_contra hne
      exact (D.strict _ hv.1 x hx hne).not_le (hmin _ h)
    · intro h
      unfold InPart
      rw [(D.safe _ hv.1 x hx h).1]
      exact hj
  obtain ⟨x,hx,hpx⟩ := hr'.exists D.fixed hb
  have hsv := (D.safe _ hv.1 _ hx ((hsafe _ hx).mp hpx)).2
  have hs' : D.τ < D.s v := by
    apply lt_of_not_ge
    intro he
    obtain ⟨z,hz,_,hp⟩ := D.pulse _ hv.1 hsv he
    have hvz : JoinedIn (D.O a) v z :=
      hp.mono (fun _ hw => ⟨hw.1,hw.2.1.trans_lt hv.2⟩)
    have := hmin z (hj.trans hvz)
    linarith [D.hη]
  obtain ⟨y,hy,hvy⟩ := first_crossing D.slack hj.symm hs' hs
  have hym : y ∈ D.O a := hvy.target_mem.1
  obtain ⟨z,hz,hsz,hyz⟩ := D.pulse _ hym.1 (hy ▸ D.hτ.le) hy.le
  have hvz : JoinedIn {w | w ∈ D.O a ∧ D.τ / 2 ≤ D.s w} v z := by
    apply JoinedIn.trans (y := y)
    · apply hvy.mono
      intro w hw
      exact ⟨hw.1, by linarith [hw.2,D.hτ]⟩
    · apply hyz.mono
      intro w hw
      exact ⟨⟨hw.1,hw.2.1.trans_lt hym.2⟩,by linarith [hw.2.2]⟩
  have hzo : z ∈ D.O (a-D.η) :=
    ⟨hyz.target_mem.1, hz.trans_lt (sub_lt_sub_right hym.2 _)⟩
  exact ⟨z,hzo,hsz,D.transfer hr' hsafe hvz hzo (hj.trans (hvz.mono (fun _ hw => hw.1)))⟩

include D in
/-- A uniform positive decrement cannot occur on this entire system. -/
theorem impossible [CompactSpace X] (hb : FPP (unitInterval × X)) : False := by
  obtain ⟨u,hu,hs⟩ := D.bad
  have htop (v) (hv : v ∈ D.C) : v ∈ D.O 2 :=
    ⟨hv, (D.bounded _ hv).2.trans_lt (by norm_num)⟩
  have base : D.Failure 2 := by
    refine ⟨u,htop _ hu,hs,full D.fixed ?_⟩
    intro x hx
    exact ((D.convex.isPathConnected ⟨_,hu⟩).joinedIn u hu _
        (D.landing _ hu x hx).1).mono (fun _ h => htop _ h)
  have chain (m : ℕ) : D.Failure (2 - m * D.η) := by
    induction m with
    | zero => simpa using base
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
      exact D.lower hb ih
  obtain ⟨m,hm⟩ := exists_nat_gt (2/D.η)
  obtain ⟨v,hv,_⟩ := chain m
  linarith [(D.bounded _ hv.1).1,hv.2,(div_lt_iff₀ D.hη).mp hm]

end DescentData
end SG
