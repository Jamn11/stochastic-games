import GameTheory.Imports

/-! Finite real probability vectors. Every expectation in this project is
a finite sum. The product law uses independent randomization across players. -/
noncomputable section
open Finset Function
open scoped Classical
namespace SG

def simplex (B : Type) [Fintype B] : Set (B → ℝ) :=
  {p | (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1}
abbrev Law (B : Type) [Fintype B] := ↥(simplex B)

namespace Law
variable {B : Type} [Fintype B] (p : Law B)

theorem nn (b : B) : 0 ≤ p.val b := p.property.1 b
@[simp] theorem mass : ∑ b, p.val b = 1 := p.property.2
theorem le_one (b : B) : p.val b ≤ 1 :=
  (single_le_sum (fun a _ => p.nn a) (mem_univ b)).trans_eq p.mass

instance compact (B : Type) [Fintype B] : CompactSpace (Law B) := by
  have h : IsCompact (simplex B) := by
    refine (isCompact_Icc (a := (0 : B → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have h0 : IsClosed {p : B → ℝ | ∀ b, 0 ≤ p b} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter (fun b => isClosed_le continuous_const (continuous_apply b))
      exact h0.inter (isClosed_eq (continuous_finset_sum univ (fun b _ => continuous_apply b))
        continuous_const)
    · exact fun p hp => ⟨hp.1,fun b => le_one ⟨p,hp⟩ b⟩
  exact isCompact_iff_compactSpace.mp h

def avg (f : B → ℝ) : ℝ := ∑ b, p.val b * f b

@[simp] theorem const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,mass,one_mul]

theorem cong {f g : B → ℝ} (h : ∀ b, 0 < p.val b → f b = g b) :
    p.avg f = p.avg g := by
  apply sum_congr rfl
  intro b _
  rcases (p.nn b).eq_or_lt with e|e
  · simp [← e]
  · rw [h b e]

theorem mono {f g : B → ℝ} (h : ∀ b, f b ≤ g b) : p.avg f ≤ p.avg g :=
  sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h b) (p.nn b))

theorem upper {f : B → ℝ} {c : ℝ} (h : ∀ b, f b ≤ c) : p.avg f ≤ c :=
  (p.mono (g := fun _ => c) h).trans_eq (p.const c)

theorem lower {f : B → ℝ} {c : ℝ} (h : ∀ b, c ≤ f b) : c ≤ p.avg f :=
  (p.const c).symm.trans_le (p.mono h)

theorem add (f g : B → ℝ) : p.avg (fun b => f b + g b) = p.avg f + p.avg g := by
  simp only [avg,mul_add,sum_add_distrib]
theorem sub (f g : B → ℝ) : p.avg (fun b => f b - g b) = p.avg f - p.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]
theorem mul (c : ℝ) (f : B → ℝ) : p.avg (fun b => c * f b) = c * p.avg f := by
  simp only [avg,mul_sum,mul_left_comm c]
theorem mul_right (f : B → ℝ) (c : ℝ) : p.avg (fun b => f b * c) = p.avg f * c := by
  simp only [avg,sum_mul,mul_assoc]
theorem div (f : B → ℝ) (c : ℝ) : p.avg (fun b => f b / c) = p.avg f / c := by
  simp only [div_eq_mul_inv,p.mul_right]

theorem sum {ι : Type} (s : Finset ι) (f : ι → B → ℝ) :
    p.avg (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, p.avg (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem pos_term {f : B → ℝ} (h : ∀ b, 0 ≤ f b) {a : B} (ha : 0 < p.val a)
    (hfa : 0 < f a) : 0 < p.avg f :=
  sum_pos' (fun b _ => mul_nonneg (p.nn b) (h b)) ⟨a,mem_univ a,mul_pos ha hfa⟩

theorem on_support {f : B → ℝ} (h : ∀ b, f b ≤ p.avg f) {a : B}
    (ha : 0 < p.val a) : f a = p.avg f := by
  refine le_antisymm (h a) (le_of_not_gt fun hn => ?_)
  have hh := p.pos_term (f := fun b => p.avg f - f b)
    (fun b => sub_nonneg.mpr (h b)) ha (sub_pos.mpr hn)
  rw [p.sub,p.const,sub_self] at hh
  exact lt_irrefl _ hh

def dirac (a : B) : Law B :=
  ⟨fun b => if b = a then 1 else 0, by
    constructor
    · intro b; dsimp only; split <;> norm_num
    · simp⟩

@[simp] theorem dirac_at (a : B) : (dirac a).val a = 1 := if_pos rfl
@[simp] theorem dirac_ne {a b : B} (h : b ≠ a) : (dirac a).val b = 0 := if_neg h
@[simp] theorem dirac_avg (a : B) (f : B → ℝ) : (dirac a).avg f = f a := by
  simp [avg,dirac]

theorem eq_dirac_of_support {a : B} (h : ∀ b, 0 < p.val b → b = a) :
    p = dirac a := by
  have hh (b) (hb : b ≠ a) : p.val b = 0 :=
    le_antisymm (le_of_not_gt (fun e => hb (h b e))) (p.nn _)
  apply Subtype.ext
  funext b
  by_cases e : b = a
  · subst b
    rw [dirac_at,← p.mass,Fintype.sum_eq_single a hh]
  · rw [dirac_ne e,hh _ e]

def mix (q : Law B) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Law B :=
  ⟨fun b => (1-t)*p.val b + t*q.val b,
    fun b => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (p.nn b)) (mul_nonneg ht.1 (q.nn b)),
    by rw [sum_add_distrib,← mul_sum,← mul_sum,mass,mass]; ring⟩

theorem mix_avg (q : Law B) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (f : B → ℝ) :
    (p.mix q t ht).avg f = (1-t)*p.avg f + t*q.avg f := by
  simp only [avg,mix,add_mul,mul_assoc,sum_add_distrib,mul_sum]

variable {Z : Type} [TopologicalSpace Z]
theorem continuous_avg {w : Z → Law B} {f : Z → B → ℝ}
    (hw : Continuous w) (hf : ∀ b, Continuous fun z => f z b) :
    Continuous (fun z => (w z).avg (f z)) := by
  apply continuous_finset_sum
  exact fun b _ => ((continuous_apply b).comp (continuous_subtype_val.comp hw)).mul (hf b)

end Law

abbrev Joint {I : Type} (A : I → Type) := (i : I) → A i
abbrev Profile {I : Type} (A : I → Type) [∀ i, Fintype (A i)] := (i : I) → Law (A i)

variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)]

def point (a : Joint A) : Profile A := fun i => Law.dirac (a i)

variable [Fintype I] [DecidableEq I]

def joint (x : Profile A) : Law (Joint A) :=
  ⟨fun a => ∏ i, (x i).val (a i), by
    constructor
    · intro a
      exact prod_nonneg fun i _ => (x i).nn _
    · rw [← Fintype.prod_sum (fun i b => (x i).val b)]
      simp⟩

@[simp] theorem joint_point (a : Joint A) : joint (point a) = Law.dirac a := by
  apply Law.eq_dirac_of_support
  intro b hb
  funext i
  by_contra h
  have h0 : (joint (point a)).val b = 0 :=
    prod_eq_zero (mem_univ i) (Law.dirac_ne h)
  exact hb.ne' h0

theorem joint_update_mass (x : Profile A) (i : I) (u : Law (A i)) (a : Joint A) :
    (joint (update x i u)).val a =
      u.val (a i) * ∏ j ∈ univ.erase i, (x j).val (a j) := by
  simp only [joint]
  rw [← mul_prod_erase _ _ (mem_univ i), update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1]

theorem joint_update (x : Profile A) (i : I) (u : Law (A i)) (f : Joint A → ℝ) :
    (joint (update x i u)).avg f =
      u.avg (fun b => (joint (update x i (Law.dirac b))).avg f) := by
  simp only [Law.avg,joint_update_mass,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_eq_single (a i)]
  · simp [mul_assoc]
  · intro b hb
    simp [Law.dirac_ne (Ne.symm hb)]

theorem joint_expand (x : Profile A) (i : I) (f : Joint A → ℝ) :
    (joint x).avg f = (x i).avg (fun b => (joint (update x i (Law.dirac b))).avg f) := by
  simpa only [update_eq_self] using joint_update x i (x i) f

theorem joint_dirac (x : Profile A) (i : I) (b : A i) {a : Joint A}
    (h : 0 < (joint (update x i (Law.dirac b))).val a) : a i = b := by
  by_contra hn
  rw [joint_update_mass, Law.dirac_ne hn, zero_mul] at h
  exact lt_irrefl _ h

theorem joint_marginal (x : Profile A) (i : I) (f : A i → ℝ) :
    (joint x).avg (fun a => f (a i)) = (x i).avg f := by
  rw [joint_expand x i]
  apply Law.cong
  intro b _
  refine (Law.cong _ (g := fun _ => f b) ?_).trans (Law.const _ _)
  intro a ha
  rw [joint_dirac _ _ _ ha]

omit [Fintype I] in
theorem point_update (a : Joint A) (i : I) (b : A i) :
    update (point a) i (Law.dirac b) = point (update a i b) := by
  funext j
  by_cases h : j = i
  · subst j; simp [point]
  · simp [point,update_of_ne h]

theorem joint_mix (x : Profile A) (i : I) (u v : Law (A i))
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (f : Joint A → ℝ) :
    (joint (update x i (u.mix v t ht))).avg f =
      (1-t)*(joint (update x i u)).avg f + t*(joint (update x i v)).avg f := by
  rw [joint_update, Law.mix_avg,joint_update x i u, joint_update x i v]

theorem continuous_joint : Continuous (joint (A := A)) := by
  refine Continuous.subtype_mk ?_ _
  apply continuous_pi
  intro a
  exact continuous_finset_prod _ fun i _ =>
    (continuous_apply (a i)).comp (continuous_subtype_val.comp (continuous_apply i))

end SG
