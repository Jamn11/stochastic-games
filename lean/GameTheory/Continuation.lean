import GameTheory.Imports
import FixedPointTheorems.apply_cubical_sperner

/-!
The continuation principle used for the single-safe-profile theorem.

A selected part of a fixed-point set is tracked through a family if its graph and
the graph of its complement among fixed points are both closed. Concatenation
and nonemptiness suffice for the paper's descending argument. This avoids
assuming a degree, an index normalization, or an additivity theorem.
-/

noncomputable section
open Set
namespace SG

def FPP (X : Type) [TopologicalSpace X] : Prop :=
  ∀ f : X → X, Continuous f → ∃ x, f x = x

theorem FPP.retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : FPP X) (e : Y → X) (r : X → Y)
    (he : Continuous e) (hr : Continuous r) (hre : ∀ y, r (e y) = y) : FPP Y := by
  intro f hf
  obtain ⟨x,hx⟩ := h (fun x => e (f (r x))) (he.comp (hf.comp hr))
  exact ⟨r x, (hre _).symm.trans (congrArg r hx)⟩

/-- Brouwer on products of finitely many closed unit intervals. -/
theorem cubeFPP (J : Type) [Fintype J] : FPP (J → unitInterval) := by
  let e := Fintype.equivFin J
  have h : FPP (@unit_cube (Fintype.card J)) :=
    fun f hf => fixed_point_unit_cube ⟨f,hf⟩
  let E : (J → unitInterval) → @unit_cube (Fintype.card J) :=
    fun x => ⟨fun i => (x (e.symm i)).val,
        (fun i => (x (e.symm i)).property.1), fun i => (x (e.symm i)).property.2⟩
  let R : @unit_cube (Fintype.card J) → (J → unitInterval) :=
    fun x j => ⟨x.val (e j),x.property.1 (e j),x.property.2 (e j)⟩
  apply h.retract E R
  · unfold E
    fun_prop
  · unfold R
    exact continuous_pi (fun j => ((continuous_apply (e j)).comp continuous_subtype_val).subtype_mk _)
  · intro x
    ext j
    simp [E, R]

theorem intervalCubeFPP (J : Type) [Fintype J] : FPP (unitInterval × (J → unitInterval)) := by
  refine (cubeFPP (Option J)).retract
    (fun x j => j.elim x.1 x.2) (fun x => (x none,fun j => x (some j))) ?_ ?_ (fun _ => rfl)
  · apply continuous_pi
    rintro (_|j)
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  · fun_prop

namespace Continuation

variable {Y X : Type} [TopologicalSpace Y] [MetricSpace X]
variable (f : Y → X → X)

def Fixed (p : ℝ → Y) (w : ℝ × X) : Prop := f (p w.1) w.2 = w.2

/-- A partition of the full fixed graph into two closed parts. Only labels
on the graph matter. -/
def Split (p : ℝ → Y) (L : ℝ × X → Prop) : Prop :=
  IsClosed {w | Fixed f p w ∧ L w} ∧ IsClosed {w | Fixed f p w ∧ ¬ L w}

/-- A track from a full fixed set at some time to the selected part at time zero. -/
def Reaches (y : Y) (P : X → Prop) : Prop :=
  ∃ (p : ℝ → Y) (L : ℝ × X → Prop) (t : ℝ),
    Continuous p ∧ p 0 = y ∧ t ≤ 0 ∧ Split f p L ∧
    (∀ x, f (p t) x = x → L (t,x)) ∧
    (∀ x, f y x = x → (L (0,x) ↔ P x))

variable {f} {y z : Y} {P Q : X → Prop}

theorem fixed_closed (hf : Continuous (fun w : Y × X => f w.1 w.2))
    {p : ℝ → Y} (hp : Continuous p) : IsClosed {w | Fixed f p w} :=
  isClosed_eq (hf.comp ((hp.comp continuous_fst).prodMk continuous_snd)) continuous_snd

theorem full (hf : Continuous (fun w : Y × X => f w.1 w.2))
    (hP : ∀ x, f y x = x → P x) : Reaches f y P := by
  refine ⟨fun _ => y, fun _ => True, 0, continuous_const, rfl, le_rfl, ?_,
    fun _ _ => trivial, fun x hx => iff_of_true trivial (hP x hx)⟩
  unfold Split
  simpa using fixed_closed hf (p := fun _ => y) continuous_const

omit [TopologicalSpace Y] in
private theorem stitchClosed {p q : ℝ → Y} {L R : ℝ × X → Prop}
    (hp : IsClosed {w | Fixed f p w ∧ L w})
    (hq : IsClosed {w | Fixed f q w ∧ R w})
    (he : p 0 = q 0) (he' : ∀ x, f (p 0) x = x → (L (0,x) ↔ R (0,x))) :
    IsClosed {w : ℝ × X |
      Fixed f (fun t => if t ≤ 0 then p t else q t) w ∧
      (if w.1 ≤ 0 then L w else R w)} := by
  have H := ((isClosed_le continuous_fst (continuous_const (y := (0:ℝ)))).inter hp).union
     ((isClosed_le (continuous_const (y := (0:ℝ))) continuous_fst).inter hq)
  convert H using 1
  ext ⟨t,x⟩
  simp only [mem_setOf_eq, mem_union, mem_inter_iff, Fixed]
  rcases lt_trichotomy t 0 with h|rfl|h
  · simp [h.le, not_le.mpr h]
  · by_cases h : f (p 0) x = x
    · simp [← he, h, he' x h]
    · simp [← he, h]
  · simp [h.le, not_le.mpr h]

/-- Concatenate two partitions by matching them only on the common fixed set. -/
theorem Reaches.extend (h : Reaches f y P) {q : ℝ → Y}
    (hq : Continuous q) (h0 : q 0 = y) (h1 : q 1 = z)
    (R : ℝ × X → Prop) (hR : Split f q R)
    (left : ∀ x, f y x = x → (P x ↔ R (0,x)))
    (right : ∀ x, f z x = x → (R (1,x) ↔ Q x)) :
    Reaches f z Q := by
  obtain ⟨p,L,t,hp,hp0,ht,hs,ha,hb⟩ := h
  have he : p 0 = q 0 := hp0.trans h0.symm
  have he' : ∀ x, f (p 0) x = x → (L (0,x) ↔ R (0,x)) := by
    rw [hp0]
    exact fun x hx => (hb x hx).trans (left x hx)
  let g := fun t : ℝ => if t ≤ 0 then p t else q t
  let B := fun w : ℝ × X => if w.1 ≤ 0 then L w else R w
  have hg : Continuous g :=
    hp.if_le hq continuous_id continuous_const (by intro a e; exact e.symm ▸ he)
  have hB : Split f g B := by
    refine ⟨stitchClosed hs.1 hR.1 he he', ?_⟩
    have hneg := stitchClosed hs.2 hR.2 he (fun x hx => not_congr (he' x hx))
    simpa only [B, g, apply_ite Not] using hneg
  let shift : ℝ × X → ℝ × X := fun w => (w.1 + 1,w.2)
  have hc : Continuous shift := by unfold shift; fun_prop
  refine ⟨fun r => g (r+1), B ∘ shift, t - 1,
    hg.comp (continuous_id.add continuous_const), ?_, by linarith,
    ⟨hB.1.preimage hc, hB.2.preimage hc⟩, ?_, ?_⟩
  · simp [g,h1]
  · intro x hx
    simp [g,ht] at hx
    simpa [B,shift,ht] using ha x hx
  · intro x hx
    simpa [B,shift, not_le.mpr (zero_lt_one : (0:ℝ)<1)] using right x hx

/-- Browder's continuation principle in the precise form needed here.
Use the two closed colors to choose a *new* parameter on the unit interval.
If the selected part vanished, the resulting self-map would lack a fixed point. -/
theorem Reaches.exists [CompactSpace X] (h : Reaches f y P)
    (hf : Continuous (fun w : Y × X => f w.1 w.2))
    (hb : FPP (unitInterval × X)) : ∃ x, f y x = x ∧ P x := by
  obtain ⟨p,L,t,hp,hp0,_,hs,ha,hend⟩ := h
  let τ : unitInterval → ℝ := fun a => t * (1 - a.val)
  let w : unitInterval × X → ℝ × X := fun a => (τ a.1,a.2)
  have hw : Continuous w := by unfold w τ; fun_prop
  obtain ⟨u,u0,u1,hu⟩ := exists_continuous_zero_one_of_isClosed (hs.2.preimage hw) (hs.1.preimage hw)
    (disjoint_left.mpr (fun _ h0 h1 => h0.2 h1.2))
  let F : unitInterval × X → unitInterval × X :=
    fun a => (⟨u a,hu _⟩, f (p (w a).1) (w a).2)
  have hc : Continuous F :=
    (u.continuous.subtype_mk _).prodMk
      (hf.comp ((hp.comp (continuous_fst.comp hw)).prodMk (continuous_snd.comp hw)))
  obtain ⟨⟨a,x⟩,he⟩ := hb F hc
  have he1 : u (a,x) = a.val := congrArg (fun b => b.1.val) he
  have he2 : f (p (τ a)) x = x := congrArg Prod.snd he
  by_cases hL : L (τ a,x)
  · have e1 : u (a,x) = 1 := u1 ⟨he2,hL⟩
    have ea : a.val = 1 := he1.symm.trans e1
    have et : τ a = 0 := by simp [τ,ea]
    rw [et,hp0] at he2
    rw [et] at hL
    exact ⟨x,he2,(hend x he2).mp hL⟩
  · have e0 : u (a,x) = 0 := u0 ⟨he2,hL⟩
    have ea : a.val = 0 := he1.symm.trans e0
    have et : τ a = t := by simp [τ, ea]
    rw [et] at he2 hL
    exact (hL (ha x he2)).elim

end Continuation
end SG
