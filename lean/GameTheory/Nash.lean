import GameTheory.Law
import GameTheory.Continuation

/-! Product simplices are retracts of cubes. For one-stage comparisons we
use Nash's positive-gain normalization. We prove the equivalence between
its fixed points and the full set of pure best-response inequalities. -/

noncomputable section
open Finset Function
open scoped Classical
namespace SG

namespace Law
variable {B : Type} [Fintype B]

def normalize (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (hp : 0 < ∑ b, w b) : Law B :=
  ⟨fun b => w b / ∑ a, w a, fun b => div_nonneg (hw b) hp.le, by
    simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ hp.ne'⟩

theorem continuous_normalize {Z : Type} [TopologicalSpace Z] (w : Z → B → ℝ)
    (hw : ∀ z b, 0 ≤ w z b) (hp : ∀ z, 0 < ∑ b, w z b)
    (hc : ∀ b, Continuous (fun z => w z b)) :
    Continuous fun z => normalize (w z) (hw z) (hp z) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi (fun b => (hc b).div
    (continuous_finset_sum univ fun a _ => hc a) (fun z => (hp z).ne'))

def embed (p : Law B) (b : B) : unitInterval :=
  ⟨p.val b,p.nn _,p.le_one _⟩

theorem continuous_embed : Continuous (embed (B := B)) := by
  exact continuous_pi fun b =>
    ((continuous_apply b).comp continuous_subtype_val).subtype_mk _

def filled (p : Law B) (w : B → unitInterval) (b : B) : ℝ :=
  (w b).val + max 0 (1 - ∑ a, (w a).val) * p.val b

theorem filled_nn (p : Law B) (w : B → unitInterval) (b : B) : 0 ≤ filled p w b :=
  add_nonneg (w b).property.1 (mul_nonneg (le_max_left _ _) (p.nn b))

theorem filled_pos (p : Law B) (w : B → unitInterval) : 0 < ∑ b, filled p w b := by
  simp only [filled,sum_add_distrib,← mul_sum,p.mass,mul_one]
  linarith [le_max_right (0:ℝ) (1 - ∑ b, (w b).val)]

def retract (p : Law B) (w : B → unitInterval) : Law B :=
  normalize _ (filled_nn p w) (filled_pos p w)

theorem continuous_retract (p : Law B) : Continuous (retract p) := by
  refine continuous_normalize _ _ _ ?_
  intro b
  unfold filled
  fun_prop

@[simp] theorem retract_embed (p x : Law B) : p.retract x.embed = x := by
  apply Subtype.ext
  funext b
  simp [retract,normalize,filled,embed]

/-- The expected value has a weakly worse supported outcome. -/
theorem exists_le_avg (p : Law B) (f : B → ℝ) :
    ∃ b, 0 < p.val b ∧ f b ≤ p.avg f := by
  by_contra! h
  have hex : ∃ b, 0 < p.val b := by
    by_contra! hn
    have e := sum_eq_zero (s := univ) (f := p.val)
      (fun b _ => le_antisymm (hn b) (p.nn b))
    exact one_ne_zero (p.mass.symm.trans e)
  obtain ⟨b,hb⟩ := hex
  have hn (a : B) (_ : a ∈ univ) : 0 ≤ p.val a * (f a - p.avg f) := by
    rcases (p.nn a).eq_or_lt with he|he
    · simp [← he]
    exact mul_nonneg he.le (sub_nonneg.mpr (h a he).le)
  have hh : 0 < p.avg (fun a => f a - p.avg f) :=
    sum_pos' hn ⟨b,mem_univ b,mul_pos hb (sub_pos.mpr (h b hb))⟩
  rw [p.sub,p.const,sub_self] at hh
  exact lt_irrefl _ hh

def gain (p : Law B) (f : B → ℝ) (b : B) : ℝ := max 0 (f b - p.avg f)

def boost (p : Law B) (f : B → ℝ) : Law B :=
  normalize (fun b => p.val b + p.gain f b)
    (fun b => add_nonneg (p.nn _) (le_max_left _ _)) (by
      rw [sum_add_distrib,p.mass]
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (sum_nonneg fun _ _ => le_max_left _ _))

theorem continuous_boost {Z : Type} [TopologicalSpace Z] {p : Z → Law B}
    {f : Z → B → ℝ} (hp : Continuous p) (hf : ∀ b, Continuous fun z => f z b) :
    Continuous (fun z => (p z).boost (f z)) := by
  refine continuous_normalize _ _ _ ?_
  intro b
  exact ((continuous_apply b).comp (continuous_subtype_val.comp hp)).add
    (continuous_const.max ((hf b).sub (continuous_avg hp hf)))

theorem boost_fixed (p : Law B) (f : B → ℝ) :
    p.boost f = p ↔ ∀ b, f b ≤ p.avg f := by
  constructor
  · intro he
    obtain ⟨b,hb,hle⟩ := p.exists_le_avg f
    have eq := congrArg (fun q : Law B => q.val b) he
    change (p.val b + p.gain f b) / (∑ a, (p.val a + p.gain f a)) = p.val b at eq
    have hnn (a : B) (_ : a ∈ univ) : 0 ≤ p.gain f a := le_max_left _ _
    have hsum := sum_nonneg hnn
    rw [sum_add_distrib,p.mass,div_eq_iff (by linarith : 1 + ∑ a, p.gain f a ≠ 0)] at eq
    have hgb : p.gain f b = 0 := max_eq_left (sub_nonpos.mpr hle)
    have h0 : ∑ a, p.gain f a = 0 := by
      exact (mul_eq_zero.mp (show p.val b * (∑ a, p.gain f a) = 0 by
        linarith)).resolve_left hb.ne'
    intro a
    have ha := (sum_eq_zero_iff_of_nonneg hnn).mp h0 a (mem_univ _)
    exact sub_nonpos.mp ((le_max_right _ _).trans_eq ha)
  · intro h
    apply Subtype.ext
    funext b
    have hz (a : B) : p.gain f a = 0 := max_eq_left (sub_nonpos.mpr (h a))
    simp [boost,normalize,hz]

end Law

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]

/-- The parameter coordinate is included because the continuation argument
uses a fixed point on the cylinder over the mixed strategy space. -/
theorem cylinderFPP (x₀ : Profile A) : FPP (unitInterval × Profile A) := by
  let E : (unitInterval × Profile A) → unitInterval × ((Σ i, A i) → unitInterval) :=
    fun w => (w.1,fun j => (w.2 j.1).embed j.2)
  let R : unitInterval × ((Σ i, A i) → unitInterval) → (unitInterval × Profile A) :=
    fun w => (w.1,fun i => (x₀ i).retract (fun b => w.2 ⟨i,b⟩))
  refine (intervalCubeFPP (Σ i, A i)).retract E R ?_ ?_ ?_
  · exact continuous_fst.prodMk (continuous_pi fun j =>
      (continuous_apply j.2).comp (Law.continuous_embed.comp
        ((continuous_apply j.1).comp continuous_snd)))
  · exact continuous_fst.prodMk (continuous_pi fun i =>
      (Law.continuous_retract (x₀ i)).comp
        (continuous_pi fun b => (continuous_apply (Sigma.mk (β := A) i b)).comp continuous_snd))
  · rintro ⟨t,x⟩
    refine Prod.ext rfl (funext fun i => ?_)
    exact Law.retract_embed (x₀ i) (x i)

abbrev Score {I : Type} (A : I → Type) := (i : I) → A i → ℝ

def adjust (x : Profile A) (g : Score A) : Profile A := fun i => (x i).boost (g i)

omit [Fintype I] in
theorem adjust_fixed (x : Profile A) (g : Score A) :
    adjust x g = x ↔ ∀ i b, g i b ≤ (x i).avg (g i) := by
  simp only [funext_iff,adjust,Law.boost_fixed]

omit [Fintype I] in
theorem continuous_adjust {Z : Type} [TopologicalSpace Z] {x : Z → Profile A}
    {g : Z → Score A} (hx : Continuous x) (hg : ∀ i b, Continuous (fun z => g z i b)) :
    Continuous fun z => adjust (x z) (g z) :=
  continuous_pi fun i => Law.continuous_boost ((continuous_apply i).comp hx) (hg i)

end SG
