import GameTheory.Levels.Slide

/-! Path components of strict sublevels on compact convex domains. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG

theorem Part.connected {X : Type} [TopologicalSpace X] {q P : X → Prop}
    (h : Part q P) {U : Set X} (hu : IsPreconnected U) (hq : ∀ x ∈ U, q x)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hp : P x) : P y := by
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hu
  have he (x : U) : ∀ᶠ y : U in 𝓝 x, P y.val ↔ P x.val :=
    (continuous_subtype_val.continuousAt.eventually
      (h _ (hq _ x.property))).mono fun _ hh => hh (hq _ (Subtype.property _))
  have hc : IsClopen {x : U | P x.val} := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun z hz =>
        (he z).mono fun _ hh h' => hz (hh.mp h')
    exact isOpen_iff_mem_nhds.mpr fun z hz => (he z).mono fun _ hh => hh.mpr hz
  have hh := hc.eq_univ ⟨⟨x,hx⟩,hp⟩
  exact show (⟨y,hy⟩ : U) ∈ {x : U | P x.val} from by rw [hh]; trivial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B U V : Set E} {f : E → ℝ} {a b : ℝ} {x y : E}

def well (B : Set E) (f : E → ℝ) (a : ℝ) (x : E) := pathComponentIn x (sublevel B f a)

structure Well (B : Set E) (f : E → ℝ) (a : ℝ) (U : Set E) : Prop where
  convex : Convex ℝ B
  compact : IsCompact B
  cont : Continuous f
  base : ∃ x ∈ sublevel B f a, U = well B f a x

omit [NormedSpace ℝ E] in
theorem well_self (h : x ∈ sublevel B f a) : x ∈ well B f a x :=
  mem_pathComponentIn_self h

omit [NormedSpace ℝ E] in
theorem well_sub : well B f a x ⊆ sublevel B f a := pathComponentIn_subset

omit [NormedSpace ℝ E] in
theorem well_mono (h : a ≤ b) : well B f a x ⊆ well B f b x :=
  fun _ hy => JoinedIn.mono hy (fun _ hz => ⟨hz.1,hz.2.trans_le h⟩)

namespace Well
theorem sub (h : Well B f a U) : U ⊆ sublevel B f a := by
  obtain ⟨_,_,rfl⟩ := h.base
  exact well_sub

theorem path (h : Well B f a U) : IsPathConnected U := by
  obtain ⟨_,hx,rfl⟩ := h.base
  exact isPathConnected_pathComponentIn hx

theorem conn (h : Well B f a U) : IsPreconnected U := h.path.isConnected.2

theorem nonempty (h : Well B f a U) : U.Nonempty := h.path.isConnected.1

theorem contains (h : Well B f a U) (hx : x ∈ U) (hj : JoinedIn (sublevel B f a) x y) :
    y ∈ U := by
  obtain ⟨_,_,rfl⟩ := h.base
  exact JoinedIn.trans hx hj

theorem eq (h : Well B f a U) (hx : x ∈ U) : U = well B f a x :=
  Subset.antisymm (fun _ hy => (h.path.joinedIn _ hx _ hy).mono h.sub) (fun _ => h.contains hx)

theorem unique (h : Well B f a U) (h' : Well B f a V) (hx : x ∈ U) (hx' : x ∈ V) :
    U = V := (h.eq hx).trans (h'.eq hx').symm

theorem part (h : Well B f a U) : Part (· ∈ sublevel B f a) (· ∈ U) := by
  intro x hx
  filter_upwards [near_join h.convex h.cont hx] with y hy
  exact fun h' => ⟨fun hh => h.contains hh (hy h'.1).symm,fun hh => h.contains hh (hy h'.1)⟩

theorem absorb (h : Well B f a U) (hv : IsPreconnected V) (h' : V ⊆ sublevel B f a)
    (hx : x ∈ U) (hvx : x ∈ V) : V ⊆ U :=
  fun _ hy => h.part.connected hv (fun _ hh => h' hh) hvx hy hx

theorem near (h : Well B f a U) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, y ∈ B → y ∈ U :=
  (near_join h.convex h.cont (h.sub hx)).mono fun _ hh hy => h.contains hx (hh hy)

theorem box (h : Well B f a U) : closure U ⊆ B :=
  closure_minimal (fun _ hx => (h.sub hx).1) h.compact.isClosed

theorem bound (h : Well B f a U) : ∀ x ∈ closure U, f x ≤ a :=
  fun _ hx => closure_minimal (t:={x | f x ≤ a}) (fun _ hy => (h.sub hy).2.le)
    (isClosed_le h.cont continuous_const) hx

theorem close (h : Well B f a U) : IsCompact (closure U) :=
  h.compact.of_isClosed_subset isClosed_closure h.box

theorem lower (h : Well B f a U) (hx : x ∈ closure U) (hl : f x < a) : x ∈ U := by
  obtain ⟨y,hy,hh⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (near_join h.convex h.cont (show x ∈ sublevel B f a from ⟨h.box hx,hl⟩))).exists
  exact h.contains hy (hh (h.sub hy).1).symm

theorem boundary (h : Well B f a U) (hx : x ∈ closure U) (hn : x ∉ U) : f x = a :=
  (h.bound _ hx).eq_of_not_lt (fun hl => hn (h.lower hx hl))

theorem minimum (h : Well B f a U) : ∃ x ∈ U, ∀ y ∈ U, f x ≤ f y := by
  obtain ⟨p,hp,rfl⟩ := h.base
  exact component_min h.convex h.compact h.cont hp

theorem smaller (h : Well B f a U) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ b < a, y ∈ well B f b x := by
  obtain ⟨p,hp⟩ := h.path.joinedIn _ hx _ hy
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α:=unitInterval))
    (h.cont.comp p.continuous).continuousOn
  obtain ⟨b,hb,hb'⟩ := exists_between (h.sub (hp t)).2
  exact ⟨b,hb',p,fun r => ⟨(h.sub (hp r)).1,(ht (mem_univ r)).trans_lt hb⟩⟩

end Well
end SG
