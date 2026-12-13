import GameTheory.Index.Part

/-! Fixed-point counts on compact retracts of cubes. The rules are
derived from the cubical calculation. There are no additional
topological axioms about the index. -/
noncomputable section
open Set Filter Function Topology
open scoped Classical
namespace SG
variable {V X P : Type} [Fintype V] [MetricSpace X] [MetricSpace P]

def fixed (f : X → X) (x : X) := f x = x
def graphFix (F : P → X → X) (z : P × X) := F z.1 z.2 = z.2

namespace Embedding
open Cubical
variable (e : SG.Embedding X V) {f : X → X} {A B : X → Prop} {F : P → X → X}

def index (f : X → X) (A : X → Prop) : Counts := e.raw f (weight (fixed f) A)

theorem raw_same (hf : Continuous f) {w u : X → ℝ}
    (h : ∀ x, f x = x → ∀ᶠ y in 𝓝 x, w y = w x ∧ u y = w x) :
    e.raw f w = e.raw f u := by
  let d := fun t : unitInterval => if t = 0 then w else u
  have hd : Stable (fun _ : unitInterval => f) d := by
    intro p x hx
    have hh := h x hx
    filter_upwards [continuous_snd.continuousAt.eventually hh] with z hz
    unfold d
    split_ifs <;> simp only [hz.1,hz.2,hh.self_of_nhds.2]
  have he := e.raw_homotopy (F := fun _ : unitInterval => f) (hf.comp continuous_snd) hd 0 1
  simpa only [d,if_true,if_neg one_ne_zero] using he

variable [CompactSpace X]

theorem index_eq (hf : Continuous f) (ha : Part (fixed f) A)
    {u : X → ℝ} (hu : Codes (fixed f) A u) : e.index f A = e.raw f u := by
  have hh := ha.codes (isClosed_eq hf continuous_id)
  apply e.raw_same hf
  intro x hx
  rw [show weight (fixed f) A x = tag (A x) from (hh x hx).self_of_nhds]
  exact (hh x hx).and (hu x hx)

theorem index_congr (hf : Continuous f) (ha : Part (fixed f) A)
    (h : ∀ x, f x = x → (A x ↔ B x)) : e.index f A = e.index f B := by
  apply e.index_eq hf ha
  intro x hx
  rw [h x hx]
  exact (ha.congr h).codes (isClosed_eq hf continuous_id) _ hx

theorem index_zero (hf : Continuous f) (h : ∀ x, f x = x → ¬ A x) : e.index f A = 0 := by
  have ha : Part (fixed f) A := (Part.empty _).congr (fun x hx => iff_of_false id (h x hx))
  apply (e.index_eq hf ha (u := fun _ => 0) ?_).trans (e.raw_zero _)
  intro x hx
  exact Eventually.of_forall fun _ => by simp [tag,h x hx]

theorem index_exists (hf : Continuous f) (h : e.index f A ≠ 0) : ∃ x, f x = x ∧ A x := by
  by_contra! hn
  exact h (e.index_zero hf hn)

theorem index_add (hf : Continuous f) (ha : Part (fixed f) A) (hb : Part (fixed f) B)
    (hd : ∀ x, f x = x → A x → ¬ B x) :
    e.index f (fun x => A x ∨ B x) = e.index f A + e.index f B := by
  unfold index
  rw [← raw_add]
  apply e.index_eq hf (ha.union hb)
  intro x hx
  filter_upwards [ha.codes (isClosed_eq hf continuous_id) x hx,
    hb.codes (isClosed_eq hf continuous_id) x hx] with y ha' hb'
  rw [ha',hb']
  by_cases h : A x
  · simp [tag,h,hd _ hx h]
  simp [tag,h]

theorem index_const (x : X) (h : A x) : e.index (fun _ => x) A = 1 := by
  have hh (y : X) (he : x = y) : A y := he ▸ h
  have ha : Part (fixed fun _ => x) A :=
    (Part.univ _).congr (fun y hy => iff_of_true trivial (hh _ hy))
  apply (e.index_eq continuous_const ha (u := fun _ => 1) ?_).trans (e.raw_one x)
  exact fun y hy => Eventually.of_forall fun _ => by simp [tag,hh _ hy]

theorem index_homotopy [CompactSpace P] [PreconnectedSpace P]
    (hf : Continuous (fun z : P × X => F z.1 z.2)) {L : P × X → Prop}
    (hL : Part (graphFix F) L) (p q : P) :
    e.index (F p) (fun x => L (p,x)) = e.index (F q) (fun x => L (q,x)) := by
  let w := weight (graphFix F) L
  have hh : Codes (graphFix F) L w := hL.codes (isClosed_eq hf continuous_snd)
  have hw : Stable F (fun r x => w (r,x)) := by
    intro p x hx
    have h := hh (p,x) hx
    exact h.mono fun _ he => he.trans h.self_of_nhds.symm
  have he (r : P) : e.index (F r) (fun x => L (r,x)) = e.raw (F r) (fun x => w (r,x)) := by
    have hc : Continuous (fun x : X => (r,x)) := continuous_const.prodMk continuous_id
    apply e.index_eq (hf.comp hc) (hL.pull hc (fun _ h => h))
    exact fun x hx => hc.continuousAt.eventually (hh (r,x) hx)
  rw [he,he,e.raw_homotopy hf hw p q]

theorem index_full (hf : Continuous f) (x : X) : e.index f (fun _ => True) = 1 := by
  let H := fun (p : unitInterval) (y : X) =>
    e.get ((1-p.val) • e.put (f y) + p.val • e.put x)
  have hc : Continuous (fun z : unitInterval × X => H z.1 z.2) :=
    e.back.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (e.forward.comp (hf.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
  have h := e.index_homotopy (F := H) hc (Part.univ _) 0 1
  simpa [H,e.inverse] using h.trans
      (by simpa [H,e.inverse] using e.index_const (A := fun _ => True) x trivial)

end Embedding
end SG
