import GameTheory.Index.Normalize
import Mathlib.Order.Filter.Germ.Basic

/-! Localization of the cubical count near true fixed points.
The coefficient ring uses equality on all sufficiently fine grids.
A nonzero natural multiple of one is never zero in this ring. -/
noncomputable section
open Set Function Filter Topology Metric
open scoped Classical
namespace SG
abbrev Counts := Filter.Germ (atTop (α := ℕ)) ℝ

theorem counts_cast_injective : Injective (fun n : ℕ => (n : Counts)) := by
  intro m n h
  have he (k : ℕ) : (k : Counts) = ((fun _ : ℕ => (k:ℝ)) : Counts) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ,ih]
      simp only [Nat.cast_succ]
      rfl
  change (m : Counts) = n at h
  rw [he,he,Germ.coe_eq] at h
  obtain ⟨_,h⟩ := h.exists
  change (m : ℝ) = n at h
  exact_mod_cast h

structure Embedding (X V : Type) [TopologicalSpace X] where
  put : X → V → ℝ
  get : (V → ℝ) → X
  forward : Continuous put
  back : Continuous get
  inverse : ∀ x, get (put x) = x
  bounds : ∀ x i, put x i ∈ Icc (0:ℝ) 1

namespace Cubical
variable {V X P : Type} [Fintype V] [MetricSpace P] [TopologicalSpace X]
  (e : Embedding X V)

omit [Fintype V] in
theorem point_in {n : ℕ} {x : Grid V} (hx : Range n x) :
    point n x ∈ Icc (fun _ => (-1:ℝ)) (fun _ => (1:ℝ)) := by
  have hp : (0:ℝ) < (n+1:ℝ) := by positivity
  constructor
  · intro i
    have hi : (-1:ℝ) ≤ (x i:ℝ) := by exact_mod_cast (hx i).1
    change -1 ≤ point n x i
    rw [point,le_div_iff₀ hp]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ _)]
  intro i
  change point n x i ≤ 1
  rw [point,div_le_iff₀ hp,one_mul]
  exact_mod_cast (hx i).2

def disp (F : P → X → X) (z : P × (V → ℝ)) (i : V) :=
  z.2 i - e.put (F z.1 (e.get z.2)) i

def Cover (F : P → X → X) (w : P → X → ℝ) (U : Set (P × (V → ℝ))) :=
  (∃ c, ∀ z ∈ U, w z.1 (e.get z.2) = c) ∨
  ∃ i, (∀ z ∈ U, 0 < disp e F z i) ∨ (∀ z ∈ U, disp e F z i < 0)

def Stable (F : P → X → X) (w : P → X → ℝ) : Prop :=
  ∀ p x, F p x = x → ∀ᶠ z : P × X in 𝓝 (p,x), w z.1 z.2 = w p x

variable {F : P → X → X} {w : P → X → ℝ}

theorem cover_exists (hf : Continuous (fun z : P × X => F z.1 z.2)) (hw : Stable F w)
    (z : P × (V → ℝ)) : ∃ U, IsOpen U ∧ z ∈ U ∧ Cover e F w U := by
  have hc := (continuous_fst.prodMk (e.back.comp continuous_snd) :
    Continuous (fun u : P × (V → ℝ) => (u.1,e.get u.2)))
  have hd (i : V) : Continuous (fun y => disp e F y i) :=
    ((continuous_apply i).comp continuous_snd).sub
      ((continuous_apply i).comp (e.forward.comp (hf.comp hc)))
  by_cases he : z.2 = e.put (F z.1 (e.get z.2))
  · have hl : F z.1 (e.get z.2) = e.get z.2 :=
      (e.inverse _).symm.trans (congrArg e.get he.symm)
    have hh := hc.continuousAt.eventually (hw z.1 _ hl)
    obtain ⟨U,hu,hop,hzu⟩ := _root_.mem_nhds_iff.mp hh
    exact ⟨U,hop,hzu,Or.inl ⟨_,fun _ hy => hu hy⟩⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hi) with h|h
  · exact ⟨_,isOpen_lt (hd i) continuous_const,h,Or.inr ⟨i,Or.inr fun _ hu => hu⟩⟩
  exact ⟨_,isOpen_lt continuous_const (hd i),h,Or.inr ⟨i,Or.inl fun _ hu => hu⟩⟩

theorem cover_uniform [CompactSpace P]
    (hf : Continuous (fun z : P × X => F z.1 z.2)) (hw : Stable F w) :
    ∃ d > (0:ℝ), ∀ p : P, ∀ y ∈ Icc (fun _ : V => (-1:ℝ)) (fun _ => 1),
      Cover e F w (ball (p,y) d) := by
  choose U ho hm hu using cover_exists e hf hw
  obtain ⟨d,hd,h⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ.prod (isCompact_Icc (a := fun _ : V => (-1:ℝ)) (b := fun _ => 1)))
    ho (fun z _ => mem_iUnion.mpr ⟨z,hm z⟩)
  refine ⟨d,hd,?_⟩
  intro p y hy
  obtain ⟨z,hz⟩ := h (p,y) ⟨mem_univ _,hy⟩
  rcases hu z with ⟨c,hc⟩|⟨i,hi|hi⟩
  · exact Or.inl ⟨c,fun _ hh => hc _ (hz hh)⟩
  · exact Or.inr ⟨i,Or.inl fun _ hh => hi _ (hz hh)⟩
  exact Or.inr ⟨i,Or.inr fun _ hh => hi _ (hz hh)⟩

end Cubical
end SG
