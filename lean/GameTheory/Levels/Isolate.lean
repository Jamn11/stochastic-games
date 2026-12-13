import GameTheory.Levels.Finite

/-! A closed sublevel consists of finitely many component closures and
possibly some additional stationary points. This gives a local
separation test for compact pieces of the closed sublevel. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S}
  {η a : ℝ} {C : Smoothing I η} {x d : I → ℝ} {K U V : Set (I → ℝ)}

structure Island (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S)
    (a : ℝ) (K : Set (I → ℝ)) : Prop where
  compact : IsCompact K
  conn : IsPreconnected K
  box : K ⊆ G.innerBox s η
  bound : ∀ x ∈ K, G.W T C s x ≤ a
  near : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ G.innerBox s η → G.W T C s y ≤ a → y ∈ K

variable [∀ i, Nonempty (A i)]

theorem Scene.finite_basins (h : G.Scene T C) (s : S) (a : ℝ) :
    {U | G.Basin T C s a U}.Finite := by
  apply ((h.finite s).image (G.basin T C s a)).subset
  intro U hu
  change G.Basin T C s a U at hu
  obtain ⟨x,hx,hm⟩ := hu.minimum
  exact ⟨x,⟨(hu.sub hx).1,h.at_min hu hx hm⟩,(hu.eq hx).symm⟩

theorem Scene.cover (h : G.Scene T C) (hx : x ∈ G.innerBox s η) (he : G.W T C s x ≤ a) :
    x ∈ G.stops T C s ∨ ∃ U, G.Basin T C s a U ∧ x ∈ closure U := by
  by_cases hl : G.LocalMin T C s x
  · exact Or.inl ⟨hx,(hl.critical h.obs hx).special hx⟩
  right
  have hc : IsClosed (⋃ U ∈ {U | G.Basin T C s a U}, closure U) :=
    (h.finite_basins s a).isClosed_biUnion (fun _ _ => isClosed_closure)
  have hu : x ∈ ⋃ U ∈ {U | G.Basin T C s a U}, closure U := by
    by_contra hn
    apply hl
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
    intro hm
    by_contra! hh
    have hf : y ∈ G.below T C s a := ⟨hm,hh.trans_le he⟩
    exact hy (mem_iUnion₂.mpr ⟨_,h.basin hf,subset_closure (well_self hf)⟩)
  obtain ⟨U,hU,hc⟩ := mem_iUnion₂.mp hu
  exact ⟨U,hU,hc⟩

theorem Scene.island (h : G.Scene T C) (hk : IsCompact K) (hc : IsPreconnected K)
    (hb : K ⊆ G.innerBox s η) (hl : ∀ x ∈ K, G.W T C s x ≤ a)
    (ht : ∀ U, G.Basin T C s a U → ∀ x ∈ K, x ∈ closure U → closure U ⊆ K) :
    G.Island T C s a K := by
  refine ⟨hk,hc,hb,hl,?_⟩
  intro x hx
  have hf : ∀ᶠ y in 𝓝 x, ∀ U ∈ {U | G.Basin T C s a U}, y ∈ closure U → y ∈ K := by
    apply (h.finite_basins s a).eventually_all.mpr
    intro U hu
    by_cases he : x ∈ closure U
    · exact Eventually.of_forall fun _ hy => ht U hu x hx he hy
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with y hy
    exact fun hz => (hy hz).elim
  have hd : IsClosed (G.stops T C s \ K) := (h.finite s).diff.isClosed
  filter_upwards [hf,hd.isOpen_compl.mem_nhds
    (show x ∉ G.stops T C s \ K from fun hh => hh.2 hx)] with y hy hn
  intro hm hh
  rcases h.cover hm hh with hs|⟨U,hu,he⟩
  · exact by_contra fun h' => hn ⟨hs,h'⟩
  exact hy _ hu he

theorem Scene.start (h : G.Scene T C) (hx : x ∈ G.innerBox s η) (hl : G.LocalMin T C s x) :
    G.Island T C s (G.W T C s x) {x} := by
  refine h.island isCompact_singleton isPreconnected_singleton
    (singleton_subset_iff.mpr hx) (by simp) ?_
  rintro U hu p hp he
  obtain rfl := mem_singleton_iff.mp hp
  obtain ⟨y,hy,hh⟩ := ((mem_closure_iff_frequently.mp he).and_eventually hl).exists
  exact ((hu.sub hy).2.not_le (hh (hu.sub hy).1)).elim

theorem Scene.single (h : G.Scene T C) (hu : G.Basin T C s a U)
    (hn : ∀ V x, ¬ G.Meets T C s a U V x) : G.Island T C s a (closure U) := by
  apply h.island hu.close hu.conn.closure hu.box hu.bound
  intro V hv x hx he
  have hh : U = V := by_contra fun h' => hn V x ⟨hu,hv,h',hx,he⟩
  rw [hh]

theorem Sides.island {Y : S → Set (I → ℝ)} (h : G.Sides T C D a U Y x d) (hs : s ∈ D) :
    G.Island T C s a (closure U ∪ closure (Y s)) := by
  have hm := h.meet s hs
  have hl := hm.left
  have hr := hm.right
  apply h.scene.island (hl.close.union hr.close) (hl.conn.closure.union x hm.here hm.there
    hr.conn.closure) (union_subset hl.box hr.box)
    (fun p hp => hp.elim (hl.bound p) (hr.bound p))
  intro V hv p hp he
  have hf := h.scene.meeting hm
  have ha (B) (hb : G.Basin T C s a B) (h' : p ∈ closure B) (hne : B ≠ V) : p = x := by
    have ht : G.Meets T C s a B V p := ⟨hb,hv,hne,h',he⟩
    exact h.scene.unique (h.scene.meeting ht) hf (ht.level.trans hm.level.symm)
  by_cases h₁ : U = V
  · rw [← h₁]; exact subset_union_left
  by_cases h₂ : Y s = V
  · rw [← h₂]; exact subset_union_right
  have hh := hp.elim (fun hp => ha U hl hp h₁) (fun hp => ha _ hr hp h₂)
  subst p
  exact ((hv.covered he hl hr (h.cover hs)).elim (fun hh => h₁ hh.symm)
    (fun hh => h₂ hh.symm)).elim

end SG.Game
