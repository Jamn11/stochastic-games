import GameTheory.Finite

/-! Positive polynomial expressions, retaining a reward in [0,1] for
each term. The mass and the reward-weighted mass use precisely the
same monomials. This is convenient for eliminating states without
introducing subtraction or dividing by small parameters. -/
noncomputable section
open Finset Set
open scoped Classical
namespace SG
variable {J : Type} [Fintype J]

def monomial (w : J → ℝ) (d : J → ℕ) := ∏ j, w j ^ d j

theorem monomial_add (w : J → ℝ) (d e : J → ℕ) :
    monomial w (d+e) = monomial w d * monomial w e := by
  simp only [monomial,Pi.add_apply,pow_add,prod_mul_distrib]

def ind (i j : J) : ℕ := if j = i then 1 else 0

theorem monomial_ind (w : J → ℝ) (i : J) : monomial w (ind i) = w i := by
  unfold monomial
  rw [Fintype.prod_eq_single i]
  · simp [ind]
  · intro j h; simp [ind,h]

theorem monomial_sum {B : Type} [Fintype B] (w : J → ℝ) (d : B → J → ℕ) :
    monomial w (fun j => ∑ b, d b j) = ∏ b, monomial w (d b) := by
  simp only [monomial,← prod_pow_eq_pow_sum]
  rw [prod_comm]

def order (k d : J → ℕ) := ∑ j, k j * d j
def ray (w : J → ℝ) (k : J → ℕ) (t : ℝ) (j : J) := w j * t ^ k j

theorem monomial_ray (w : J → ℝ) (k d : J → ℕ) (t : ℝ) :
    monomial (ray w k t) d = monomial w d * t ^ order k d := by
  simp only [monomial,ray,mul_pow,prod_mul_distrib,← pow_mul,prod_pow_eq_pow_sum,order]

structure Bundle (J : Type) where
  T : Type
  [fin : Fintype T]
  coeff : T → ℝ
  nn : ∀ a, 0 ≤ coeff a
  powers : T → J → ℕ
  reward : T → ℝ
  unit : ∀ a, reward a ∈ Icc (0:ℝ) 1

attribute [instance] Bundle.fin

namespace Bundle
variable (P Q : Bundle J) (w : J → ℝ)

def term (a : P.T) : ℝ := P.coeff a * monomial w (P.powers a)
def mass : ℝ := ∑ a, P.term w a
def paid : ℝ := ∑ a, P.term w a * P.reward a
def ratio : ℝ := P.paid w / P.mass w

theorem term_nn (hw : ∀ j, 0 ≤ w j) (a : P.T) : 0 ≤ P.term w a :=
  mul_nonneg (P.nn _) (prod_nonneg fun j _ => pow_nonneg (hw j) _)

theorem mass_nn (hw : ∀ j, 0 ≤ w j) : 0 ≤ P.mass w := sum_nonneg fun a _ => P.term_nn w hw a

theorem paid_nn (hw : ∀ j, 0 ≤ w j) : 0 ≤ P.paid w :=
  sum_nonneg fun a _ => mul_nonneg (P.term_nn w hw a) (P.unit a).1

theorem paid_le (hw : ∀ j, 0 ≤ w j) : P.paid w ≤ P.mass w :=
  sum_le_sum fun a _ => mul_le_of_le_one_right (P.term_nn w hw a) (P.unit a).2

theorem ratio_unit (hw : ∀ j, 0 ≤ w j) (hm : 0 < P.mass w) : P.ratio w ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (P.paid_nn w hw) hm.le,(div_le_one hm).mpr (P.paid_le w hw)⟩

def single (c : ℝ) (hc : 0 ≤ c) (d : J → ℕ) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : Bundle J where
  T := Unit
  coeff _ := c
  nn _ := hc
  powers _ := d
  reward _ := r
  unit _ := hr

@[simp] theorem single_mass (c : ℝ) (hc : 0 ≤ c) (d : J → ℕ)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    (single c hc d r hr).mass w = c * monomial w d := by simp [mass,term,single]

@[simp] theorem single_paid (c : ℝ) (hc : 0 ≤ c) (d : J → ℕ)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    (single c hc d r hr).paid w = c * monomial w d * r := by simp [paid,term,single]

def zero (J : Type) := single 0 le_rfl (fun _ : J => 0) 0 ⟨le_rfl,zero_le_one⟩

@[simp] theorem zero_mass : (zero J).mass w = 0 := by simp [zero]

def plus : Bundle J where
  T := P.T ⊕ Q.T
  coeff := Sum.elim P.coeff Q.coeff
  nn := by rintro (a|b); exact P.nn a; exact Q.nn b
  powers := Sum.elim P.powers Q.powers
  reward := Sum.elim P.reward Q.reward
  unit := by rintro (a|b); exact P.unit a; exact Q.unit b

@[simp] theorem plus_mass : (P.plus Q).mass w = P.mass w + Q.mass w := by
  unfold mass
  erw [Fintype.sum_sum_type]
  rfl

@[simp] theorem plus_paid : (P.plus Q).paid w = P.paid w + Q.paid w := by
  unfold paid
  erw [Fintype.sum_sum_type]
  rfl

/-- Multiply the weights in Q by the mass of P, retaining Q's rewards. -/
def times : Bundle J where
  T := P.T × Q.T
  coeff a := P.coeff a.1 * Q.coeff a.2
  nn _ := mul_nonneg (P.nn _) (Q.nn _)
  powers a := P.powers a.1 + Q.powers a.2
  reward a := Q.reward a.2
  unit _ := Q.unit _

@[simp] theorem times_mass : (P.times Q).mass w = P.mass w * Q.mass w := by
  unfold mass
  erw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [term,times,monomial_add]
  ring

@[simp] theorem times_paid : (P.times Q).paid w = P.mass w * Q.paid w := by
  unfold mass paid
  erw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [term,times,monomial_add]
  ring

variable {B : Type} [Fintype B]
def total (f : B → Bundle J) : Bundle J where
  T := (b : B) × (f b).T
  coeff a := (f a.1).coeff a.2
  nn a := (f a.1).nn _
  powers a := (f a.1).powers a.2
  reward a := (f a.1).reward a.2
  unit a := (f a.1).unit _

@[simp] theorem total_mass (f : B → Bundle J) :
    (total f).mass w = ∑ b, (f b).mass w := by
  unfold mass
  erw [Fintype.sum_sigma]
  rfl

@[simp] theorem total_paid (f : B → Bundle J) :
    (total f).paid w = ∑ b, (f b).paid w := by
  unfold paid
  erw [Fintype.sum_sigma]
  rfl

end Bundle
end SG
