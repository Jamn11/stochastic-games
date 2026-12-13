import GameTheory.Index.Rules

/-! Persistence of selected parts under perturbation. For a parameter
filter the hypotheses express joint convergence even when the candidate
profile varies along the same filter. -/
noncomputable section
open Set Filter Function Topology
open scoped Classical
namespace SG
variable {V X Y Z : Type} [Fintype V] [MetricSpace X]

theorem eventually_compact [CompactSpace X] {l : Filter Z} {P : Z → X → Prop}
    (h : ∀ x, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) : ∀ᶠ z in l, ∀ x, P z x := by
  have hh : {z : Z × X | P z.1 z.2} ∈ l ×ˢ 𝓝ˢ (univ : Set X) :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ => h x
  rw [nhdsSet_univ] at hh
  obtain ⟨U,hu,A,ha,he⟩ := mem_prod_iff.mp hh
  exact Eventually.mono hu fun z hz x => he (a := (z,x)) ⟨hz,(mem_top.mp ha).symm ▸ mem_univ x⟩

theorem eventually_distinct {l : Filter Y} {a b : Y → X} {x y : X}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (he : x ≠ y) :
    ∀ᶠ z in l, a z ≠ b z :=
  (ha.prodMk_nhds hb).eventually (isClosed_diagonal.isOpen_compl.mem_nhds he)

def Fence (f : X → X) (A U : X → Prop) :=
  ∀ x, f x = x → ∀ᶠ y in 𝓝 x, U y ↔ A x

def Perturb (g : Z → X → X) (l : Filter Z) (f : X → X) : Prop :=
  ∀ x, Tendsto (fun z : Z × X => g z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f x))

variable {l : Filter Z} {f : X → X} {A U : X → Prop} {g : Z → X → X}

theorem Perturb.limit (h : Perturb g l f) {k : Filter Y}
    {z : Y → Z} {u : Y → X} {x : X} (hz : Tendsto z k l) (hu : Tendsto u k (𝓝 x)) :
    Tendsto (fun y => g (z y) (u y)) k (𝓝 (f x)) := (h x).comp (hz.prodMk hu)

theorem Part.fence (h : Part (fixed f) A) [CompactSpace X] (hf : Continuous f) :
    ∃ U, Fence f A U := by
  let w := weight (fixed f) A
  refine ⟨fun y => w y = 1,?_⟩
  intro x hx
  filter_upwards [h.codes (isClosed_eq hf continuous_id) x hx] with y hy
  change weight (fixed f) A y = 1 ↔ _
  by_cases he : A x <;> simp [hy,tag,he]

theorem Fence.member (h : Fence f A U) {x : X} (hx : f x = x) : U x ↔ A x :=
  (h x hx).self_of_nhds

theorem Fence.near (h : Fence f A U) {x : X} (hx : f x = x) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, U z ↔ U y := by
  filter_upwards [h x hx,eventually_eventually_nhds.mpr (h x hx)] with y hy hh
  exact hh.mono fun _ he => he.trans hy.symm

namespace Embedding
variable (e : SG.Embedding X V)

def deform (f g : X → X) (t : unitInterval) (x : X) :=
  e.get ((1-t.val) • e.put (f x) + t.val • e.put (g x))

omit [Fintype V] in
@[simp] theorem deform_zero (f g : X → X) : e.deform f g 0 = f := by ext x; simp [deform,e.inverse]
omit [Fintype V] in
@[simp] theorem deform_one (f g : X → X) : e.deform f g 1 = g := by ext x; simp [deform,e.inverse]

omit [Fintype V] in
theorem deform_continuous {g : X → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z : unitInterval × X => e.deform f g z.1 z.2 :=
  e.back.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (e.forward.comp (hf.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (e.forward.comp (hg.comp continuous_snd))))

omit [Fintype V] in
theorem deform_limit (h : Perturb g l f) (hf : Continuous f) (p : unitInterval × X) :
    Tendsto (fun z : Z × (unitInterval × X) => e.deform f (g z.1) z.2.1 z.2.2)
      (l ×ˢ 𝓝 p) (𝓝 (f p.2)) := by
  have ht := (continuous_subtype_val.comp (continuous_fst : Continuous
    (Prod.fst : unitInterval × X → _))).continuousAt (x := p) |>.tendsto
  have hx : Tendsto (fun z : Z × (unitInterval × X) => z.2.2) (l ×ˢ 𝓝 p) (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp tendsto_snd
  have hu := e.forward.continuousAt.tendsto.comp (h.limit tendsto_fst hx)
  have hv := (e.forward.comp hf).continuousAt.tendsto.comp hx
  have ha : Tendsto (fun z : Z × (unitInterval × X) => z.2.1.val) (l ×ˢ 𝓝 p)
      (𝓝 p.1.val) := ht.comp tendsto_snd
  have eq : e.get ((1-p.1.val) • e.put (f p.2) + p.1.val • e.put (f p.2)) = f p.2 := by
    rw [← add_smul,sub_add_cancel,one_smul,e.inverse]
  exact eq ▸ e.back.continuousAt.tendsto.comp
    ((((tendsto_const_nhds (x := (1:ℝ))).sub ha).smul hv).add (ha.smul hu))

variable [CompactSpace X]

theorem index_near (hf : Continuous f) (ha : Part (fixed f) A)
    (hU : Fence f A U) (h : Perturb g l f) (hg : ∀ᶠ z in l, Continuous (g z)) :
    ∀ᶠ z in l, Part (fixed (g z)) U ∧ e.index (g z) U = e.index f A := by
  have he : ∀ᶠ z in l, ∀ p : unitInterval × X, e.deform f (g z) p.1 p.2 = p.2 →
      ∀ᶠ y in 𝓝 p.2, U y ↔ U p.2 := by
    apply eventually_compact
    intro p
    have hx : Tendsto (fun z : Z × (unitInterval × X) => z.2.2) (l ×ˢ 𝓝 p) (𝓝 p.2) :=
      continuous_snd.continuousAt.tendsto.comp tendsto_snd
    by_cases hx' : f p.2 = p.2
    · exact (hx.eventually (hU.near hx')).mono fun _ hh _ => hh
    exact (eventually_distinct (e.deform_limit h hf p) hx hx').mono fun _ hn hh => (hn hh).elim
  filter_upwards [he,hg] with z hz hgz
  have hp : Part (graphFix (e.deform f (g z))) (fun p => U p.2) := by
    intro p hx
    exact (continuous_snd.continuousAt.eventually (hz p hx)).mono fun _ hh _ => hh
  constructor
  · intro x hx
    exact (hz (1,x) (by simpa using hx)).mono fun _ hh _ => hh
  have hi := e.index_homotopy (F := e.deform f (g z)) (e.deform_continuous hf hgz) hp 1 0
  simp only [deform_one,deform_zero] at hi
  exact hi.trans (e.index_congr hf ha (fun _ hx => (hU.member hx).symm)).symm

end Embedding
end SG
