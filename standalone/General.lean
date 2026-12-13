/-
Uniform equilibrium payoffs in finite stochastic games.
General proof. Lean 4.19.0, mathlib v4.19.0.
Only mathlib is imported. For the target statements search for
GameTheory.Specification.Model and GameTheory.Specification.General.

The three FixedPointTheorems sections are adapted from
https://github.com/harfe/fixed-point-theorems-lean4
commit 11a9f041246d28374edae384241757f9a0cbd5e4.

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

-/
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Defs.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Order.Filter.Germ.Basic

/-! ## GameTheory.Specification.Model -/
section
/-!
# A standalone formulation using only finite trajectories

This module imports only mathlib via a list of imports. It can be
read without any definitions from the proof. Strategies are indexed
by player. Probabilities are real-valued functions with explicit
constraints. Fin k indexes decision times from 0 to k-1.
-/
noncomputable section
open Function Finset
namespace PublicGame
variable {I S : Type} {A : I → Type}

abbrev Actions {I : Type} (A : I → Type) := ∀ i, A i
abbrev Rule (S : Type) {I : Type} (A : I → Type) (i : I) :=
  List (S × Actions A) → S → A i → ℝ
abbrev Strategies (S : Type) {I : Type} (A : I → Type) := ∀ i, Rule S A i

/-- Each entry records a simultaneous move and the state drawn *after* it.
The initial state is specified separately. -/
abbrev Play (S : Type) {I : Type} (A : I → Type) (k : ℕ) :=
  Fin k → Actions A × S

def current {k : ℕ} (z : S) (ω : Play S A k) (t : Fin k) : S :=
  if t.val = 0 then z else (ω ⟨t.val - 1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩).2

/-- Precisely the earlier states and actions in chronological order. -/
def past {k : ℕ} (z : S) (ω : Play S A k) (t : Fin k) : List (S × Actions A) :=
  List.ofFn fun j : Fin t.val =>
    let u := j.castLT (j.isLt.trans t.isLt)
    (current z ω u, (ω u).1)

def Probability {B : Type} [Fintype B] (p : B → ℝ) :=
  (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1

def Allowed [∀ i, Fintype (A i)] (i : I) (π : Rule S A i) :=
  ∀ hist s, Probability (π hist s)

def Transitions [Fintype S] (q : S → Actions A → S → ℝ) :=
  ∀ s a, Probability (q s a)

variable [Fintype I]

/-- The product over decision times includes all players' independent
action probabilities at that history and the transition probability. -/
def weight {k : ℕ} (q : S → Actions A → S → ℝ) (σ : Strategies S A)
    (z : S) (ω : Play S A k) :=
  ∏ t, (∏ i, σ i (past z ω t) (current z ω t) ((ω t).1 i)) *
    q (current z ω t) (ω t).1 (ω t).2

def rewards {k : ℕ} (r : S → Actions A → I → ℝ) (z : S) (i : I) (ω : Play S A k) :=
  ∑ t, r (current z ω t) (ω t).1 i

variable [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]

def average (r : S → Actions A → I → ℝ) (q : S → Actions A → S → ℝ)
    (k : ℕ) (z : S) (σ : Strategies S A) (i : I) :=
  ∑ ω : Play S A k, weight q σ z ω * (rewards r z i ω / (k : ℝ))

def UniformPayoff (r : S → Actions A → I → ℝ) (q : S → Actions A → S → ℝ)
    (g : S → I → ℝ) :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (σ : Strategies S A) (K : ℕ), (∀ i, Allowed i (σ i)) ∧ 0 < K ∧
      ∀ k : ℕ, K ≤ k → ∀ (z : S) (i : I),
        |average r q k z σ i - g z i| ≤ ε ∧
        ∀ π : Rule S A i, Allowed i π →
          average r q k z (update σ i π) i ≤ g z i + ε

def Existence : Prop :=
  ∀ (I S : Type) (A : I → Type) [Fintype I] [DecidableEq I] [Fintype S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : S → Actions A → I → ℝ) (q : S → Actions A → S → ℝ),
    Transitions q → ∃ g, UniformPayoff r q g

end PublicGame
end
end

/-! ## GameTheory.Specification.Split -/
section
/-! Split a play into the initial action, first state draw and all
remaining moves. This also identifies the public history seen at
each later time. -/
noncomputable section
open Function Finset
namespace PublicGame
variable {I S : Type} {A : I → Type}

variable {k : ℕ}

def initial (a : Actions A) (s : S) (ω : Play S A k) : Play S A (k+1) :=
  Fin.cons (α:=fun _ => Actions A × S) (a,s) ω

def shifted (σ : Strategies S A) (z : S) (a : Actions A) : Strategies S A :=
  fun i hist => σ i ((z,a)::hist)

variable (a : Actions A) (s z : S) (ω : Play S A k)

@[simp] theorem initial_zero : initial a s ω 0 = (a,s) := rfl

@[simp] theorem initial_succ (t : Fin k) : initial a s ω t.succ = ω t := by
  simp only [initial,Fin.cons_succ]

@[simp] theorem current_zero : current z (initial a s ω) 0 = z := rfl

@[simp] theorem current_succ (t : Fin k) :
    current z (initial a s ω) t.succ = current s ω t := by
  obtain ⟨n,h⟩ := t
  cases n <;> rfl

@[simp] theorem past_zero : past z (initial a s ω) 0 = [] := by simp [past]

@[simp] theorem past_succ (t : Fin k) :
    past z (initial a s ω) t.succ = (z,a) :: past s ω t := by
  simp only [past,Fin.val_succ,List.ofFn_succ]
  change (current z (initial a s ω) 0,(initial a s ω 0).1) ::
    List.ofFn (fun j : Fin t.val =>
      let u := j.castLT (j.isLt.trans t.isLt)
      (current z (initial a s ω) u.succ, (initial a s ω u.succ).1)) = _
  simp only [current_zero,initial_zero,current_succ,initial_succ]

theorem rewards_initial (r : S → Actions A → I → ℝ) (i : I) :
    rewards r z i (initial a s ω) = r z a i + rewards r s i ω := by
  simp only [rewards,Fin.sum_univ_succ,current_zero,initial_zero,current_succ,initial_succ]

variable [Fintype I]

theorem weight_initial (q : S → Actions A → S → ℝ) (σ : Strategies S A) :
    weight q σ z (initial a s ω) = (∏ i, σ i [] z (a i)) * q z a s *
      weight q (shifted σ z a) s ω := by
  simp only [weight,Fin.prod_univ_succ,current_zero,initial_zero,current_succ,initial_succ,
    past_zero,past_succ,shifted]

variable [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]

theorem sum_plays (f : Play S A (k+1) → ℝ) :
    ∑ ω, f ω = ∑ a : Actions A, ∑ s : S, ∑ ω : Play S A k, f (initial a s ω) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Actions A × S)) f,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

end PublicGame
end
end

/-! ## GameTheory.Specification.Probability -/
section
/-! The trajectory masses form a probability distribution, including
at zero length. Grouping the finite sum by first move yields a Bellman
identity for a fixed behavior profile, with no Markov assumption. -/
noncomputable section
open Function Finset
namespace PublicGame
variable {I S : Type} {A : I → Type}

variable [Fintype I] [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]
  {k : ℕ} {r : S → Actions A → I → ℝ} {q : S → Actions A → S → ℝ}
  {σ : Strategies S A} {z : S} {i : I}

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem allowed_shift (hs : ∀ j, Allowed j (σ j)) (z : S) (a : Actions A) :
    ∀ j, Allowed j (shifted σ z a j) := fun j _ _ => hs j _ _

omit [DecidableEq I] in
theorem weight_nn (hq : Transitions q) (hs : ∀ j, Allowed j (σ j)) (z : S) (ω : Play S A k) :
    0 ≤ weight q σ z ω :=
  prod_nonneg fun _ _ => mul_nonneg (prod_nonneg fun j _ => (hs j _ _).1 _) ((hq _ _).1 _)

theorem weights (hq : Transitions q) (hs : ∀ j, Allowed j (σ j)) (z : S) (k : ℕ) :
    ∑ ω : Play S A k, weight q σ z ω = 1 := by
  induction k generalizing z σ with
  | zero => simp [weight]
  | succ k ih =>
    rw [sum_plays]
    have hh (a : Actions A) (s : S) :
        ∑ ω : Play S A k, weight q σ z (initial a s ω) = (∏ i, σ i [] z (a i)) * q z a s := by
      simp only [weight_initial,← mul_sum,ih (allowed_shift hs _ _),mul_one]
    simp only [hh,← mul_sum,(hq _ _).2,mul_one]
    rw [← Fintype.prod_sum (fun i b => σ i [] z b)]
    exact prod_eq_one (fun i _ => (hs i [] z).2)

def expected (r : S → Actions A → I → ℝ) (q : S → Actions A → S → ℝ)
    (k : ℕ) (z : S) (σ : Strategies S A) (i : I) :=
  ∑ ω : Play S A k, weight q σ z ω * rewards r z i ω

theorem average_eq : average r q k z σ i = expected r q k z σ i / (k:ℝ) := by
  simp only [average,expected,div_eq_mul_inv,sum_mul,mul_assoc]

theorem expected_initial (hq : Transitions q) (hs : ∀ j, Allowed j (σ j))
    (r : S → Actions A → I → ℝ) (k : ℕ) (z : S) (i : I) :
    expected r q (k+1) z σ i =
      ∑ a : Actions A, (∏ j, σ j [] z (a j)) *
        (r z a i + ∑ s : S, q z a s * expected r q k s (shifted σ z a) i) := by
  unfold expected
  rw [sum_plays]
  apply sum_congr rfl
  intro a _
  have hh (s : S) :
      ∑ ω : Play S A k, weight q σ z (initial a s ω) * rewards r z i (initial a s ω) =
        (∏ j, σ j [] z (a j)) * (q z a s * (r z a i +
          ∑ ω : Play S A k, weight q (shifted σ z a) s ω * rewards r s i ω)) := by
    simp only [weight_initial,rewards_initial,mul_assoc,← mul_sum]
    simp only [mul_add,sum_add_distrib,← sum_mul,weights hq (allowed_shift hs _ _),one_mul]
  simp only [hh,← mul_sum]
  congr 1
  simp only [mul_add,sum_add_distrib,← sum_mul,(hq z a).2,one_mul]

end PublicGame
end
end

/-! ## GameTheory.Law -/
section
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
end
end

/-! ## GameTheory.Game -/
section
/-!
Model and quantifiers. States and the entire joint action at each preceding
stage are public. A history is in chronological order. The next/current
state is passed as a separate argument. There are no correlation devices.
-/
noncomputable section
open Function Set Filter Topology
namespace SG

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]

structure Game (S : Type) {I : Type} (A : I → Type) [Fintype S] where
  r : S → Joint A → I → ℝ
  q : S → Joint A → Law S

abbrev History (S : Type) {I : Type} (A : I → Type) := List (S × Joint A)
abbrev Behavior (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] :=
  History S A → S → Profile A
abbrev Reply (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] (i : I) :=
  History S A → S → Law (A i)

def after (σ : Behavior S A) (s : S) (a : Joint A) : Behavior S A :=
  fun h => σ ((s,a)::h)
def tailReply {i : I} (π : Reply S A i) (s : S) (a : Joint A) : Reply S A i :=
  fun h => π ((s,a)::h)

def prepend (x : S → Profile A) (t : S → Joint A → Behavior S A) : Behavior S A
  | [],s => x s
  | (s,a)::h,z => t s a h z

@[simp] theorem after_prepend (x : S → Profile A) (t : S → Joint A → Behavior S A)
    (s : S) (a : Joint A) : after (prepend x t) s a = t s a := rfl

def constBehavior (x : Profile A) : Behavior S A := fun _ _ => x

variable [DecidableEq I]

/-- A replacement at *every* history, including histories of probability zero. -/
def deviate (σ : Behavior S A) (i : I) (π : Reply S A i) : Behavior S A :=
  fun h z => update (σ h z) i (π h z)

theorem after_deviate (σ : Behavior S A) (i : I) (π : Reply S A i) (s : S) (a : Joint A) :
    after (deviate σ i π) s a = deviate (after σ s a) i (tailReply π s a) := rfl

namespace Game
variable [Fintype I] [Fintype S] (G : Game S A)

/-- Expected sum of the first k stage rewards, by conditioning on the
current independent joint move, then on the next state. -/
def total : ℕ → S → Behavior S A → I → ℝ
  | 0, _, _, _ => 0
  | k+1, s, σ, i => (joint (σ [] s)).avg fun a =>
      G.r s a i + (G.q s a).avg fun z => total k z (after σ s a) i

@[simp] theorem total_zero (s : S) (σ : Behavior S A) (i : I) : G.total 0 s σ i = 0 := rfl

theorem total_step (k : ℕ) (s : S) (σ : Behavior S A) (i : I) :
    G.total (k+1) s σ i = (joint (σ [] s)).avg (fun a =>
      G.r s a i + (G.q s a).avg fun z => G.total k z (after σ s a) i) := rfl

def gamma (k : ℕ) (z : S) (σ : Behavior S A) (i : I) := G.total k z σ i / (k:ℝ)

/-- One target for the game, and for each ε one profile and one threshold.
The deviator may condition on the entire observed history. -/
def Uniform (g : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (σ : Behavior S A) (K : ℕ),
    ∀ k : ℕ, K ≤ k → ∀ z i,
      |G.gamma k z σ i - g z i| ≤ ε ∧
      ∀ π : Reply S A i, G.gamma k z (deviate σ i π) i ≤ g z i + ε

def HasUniform : Prop := ∃ g, G.Uniform g

/-- A uniform estimate in total rewards. The additive constant may depend
on the chosen construction but cannot depend on the deviation or horizon. -/
def Bounds (σ : Behavior S A) (z : S) (v : I → ℝ) (e D : ℝ) : Prop :=
  ∀ k : ℕ, ∀ i, (k:ℝ) * (v i - e) - D ≤ G.total k z σ i ∧
    G.total k z σ i ≤ k * (v i + e) + D ∧
    ∀ π : Reply S A i, G.total k z (deviate σ i π) i ≤ k * (v i + e) + D

theorem total_range (hb : ∀ z a i, G.r z a i ∈ Icc (0:ℝ) 1)
    (k : ℕ) (z : S) (σ : Behavior S A) (i : I) :
    G.total k z σ i ∈ Icc 0 (k:ℝ) := by
  induction k generalizing z σ with
  | zero => simp
  | succ k ih =>
    rw [G.total_step, Nat.cast_succ]
    constructor
    · apply Law.lower
      intro a
      exact add_nonneg (hb z a i).1 (Law.lower _ fun s => (ih s _).1)
    · apply Law.upper
      intro a
      rw [add_comm (k:ℝ)]
      exact add_le_add (hb z a i).2 (Law.upper _ fun s => (ih s _).2)

/-- Compactness removes the tolerance-dependence of the approximate target. -/
theorem hasUniform_of_bounds (lo hi : S → I → ℝ)
    (h : ∀ e : ℝ, 0 < e → ∃ v ∈ Icc lo hi, ∃ (σ : Behavior S A) (D : ℝ),
      ∀ z, G.Bounds σ z (v z) e D) : G.HasUniform := by
  let e : ℕ → ℝ := fun n => 1 / (n+1:ℝ)
  have ep (n) : 0 < e n := by unfold e; positivity
  choose v hv σ D hσ using fun n => h _ (ep n)
  obtain ⟨g,_,φ,hφ,hg⟩ := (isCompact_Icc (a := lo) (b := hi)).isSeqCompact hv
  refine ⟨g, ?_⟩
  intro ε hε
  have he : Tendsto (e ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have heps : 0 < ε/3 := by linarith
  obtain ⟨m,hem,hgm⟩ := ((he.eventually (gt_mem_nhds heps)).and
    (hg.eventually (Metric.ball_mem_nhds g heps))).exists
  let n := φ m
  change e n < ε/3 at hem
  have hm : dist (v n) g < ε/3 := hgm
  obtain ⟨K,hK⟩ := exists_nat_gt (D n / (ε/3))
  refine ⟨σ n, K+1,?_⟩
  intro k hk z i
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hKk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
  have hD : D n < (k:ℝ) * (ε/3) := (div_lt_iff₀ heps).mp (hK.trans_le hKk)
  have hdist := (dist_pi_le_iff heps.le).mp
    ((dist_pi_le_iff heps.le).mp hm.le z) i
  rw [Real.dist_eq,abs_le] at hdist
  obtain ⟨hl,hu,hd⟩ := hσ n z k i
  have high (u : ℝ) (hu' : u ≤ k * (v n z i + e n) + D n) :
      u / k ≤ g z i + ε := by
    apply (div_le_iff₀ hk0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hdist.2 hk0.le, mul_le_mul_of_nonneg_left hem.le hk0.le]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,fun π => high _ (hd π)⟩
  · unfold gamma
    rw [le_sub_iff_add_le,le_div_iff₀ hk0]
    nlinarith [mul_le_mul_of_nonneg_left hdist.1 hk0.le,mul_le_mul_of_nonneg_left hem.le hk0.le]
  · unfold gamma
    linarith [high _ hu]

/-- Changing all stage rewards by a common positive affine map does not
change the existence problem. -/
theorem total_affine (G' : Game S A) (a b : ℝ) (hq : G'.q = G.q)
    (hr : ∀ s x i, G'.r s x i = b + a * G.r s x i)
    (k : ℕ) (z : S) (σ : Behavior S A) (i : I) :
    G'.total k z σ i = k*b + a * G.total k z σ i := by
  induction k generalizing z σ with
  | zero => simp
  | succ k ih =>
    rw [G'.total_step,G.total_step,Nat.cast_succ,hq]
    simp only [ih,hr,Law.add,Law.const,Law.mul]
    ring

theorem of_affine (G' : Game S A) (a b : ℝ) (ha : 0 < a) (hq : G'.q = G.q)
    (hr : ∀ s x i, G'.r s x i = b + a * G.r s x i)
    (h : G'.HasUniform) : G.HasUniform := by
  obtain ⟨g,hg⟩ := h
  refine ⟨fun s i => (g s i - b) / a, ?_⟩
  intro ε hε
  obtain ⟨σ,K,hσ⟩ := hg (a*ε) (mul_pos ha hε)
  refine ⟨σ,K+1,?_⟩
  intro k hk z i
  have hpos : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have eq (τ : Behavior S A) : G'.gamma k z τ i = b + a*G.gamma k z τ i := by
    simp only [gamma,G.total_affine G' a b hq hr]
    field_simp
    ring
  obtain ⟨h0,h1⟩ := hσ k (by omega) z i
  rw [eq,abs_le] at h0
  constructor
  · rw [abs_le]
    constructor
    · rw [le_sub_comm, div_le_iff₀ ha]
      linarith
    · rw [sub_le_comm,le_div_iff₀ ha]
      linarith
  · intro π
    specialize h1 π
    rw [eq] at h1
    rw [← sub_le_iff_le_add,le_div_iff₀ ha]
    linarith

end Game
end SG
end
end

/-! ## GameTheory.Specification.Bridge -/
section
/-!
# Comparing the two specifications

This file depends only on the two models. It establishes equivalence
for each target vector before using any equilibrium existence theorem.
-/
noncomputable section
open Function Finset
namespace PublicGame
variable {I S : Type} {A : I → Type}

variable [Fintype I] [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]
  {k : ℕ} {r : S → Actions A → I → ℝ} {q : S → Actions A → S → ℝ}
  {σ : Strategies S A} {z : S} {i : I}

def draw (G : SG.Game S A) (s : S) (a : Actions A) := (G.q s a).val

def unpack (τ : SG.Behavior S A) : Strategies S A :=
  fun j hist s => (τ hist s j).val

def pack (hs : ∀ j, Allowed j (σ j)) : SG.Behavior S A :=
  fun hist s j => ⟨σ j hist s,hs j hist s⟩

def unpackRule (π : SG.Reply S A i) : Rule S A i := fun hist s => (π hist s).val

def packRule {π : Rule S A i} (hp : Allowed i π) : SG.Reply S A i :=
  fun hist s => ⟨π hist s,hp hist s⟩

omit [DecidableEq I] [Fintype I] [Fintype S] in
theorem legal (τ : SG.Behavior S A) : ∀ j, Allowed j (unpack τ j) :=
  fun j hist s => (τ hist s j).property

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (A i)] in
theorem valid (G : SG.Game S A) : Transitions (draw G) :=
  fun s a => (G.q s a).property

omit [Fintype I] [Fintype S] [DecidableEq I] in
theorem unpack_pack (hs : ∀ j, Allowed j (σ j)) : unpack (pack hs) = σ := rfl

omit [Fintype I] [Fintype S] [DecidableEq I] in
theorem pack_unpack (τ : SG.Behavior S A) : pack (legal τ) = τ := rfl

omit [Fintype I] [Fintype S] in
theorem deviation (τ : SG.Behavior S A) (i : I) (π : SG.Reply S A i) :
    unpack (SG.deviate τ i π) = update (unpack τ) i (unpackRule π) := by
  funext j hist s
  by_cases he : j = i
  · subst j
    simp only [unpack,SG.deviate,update_self,unpackRule]
  simp only [unpack,SG.deviate,update_of_ne he]

theorem sum_equals_total (G : SG.Game S A) (k : ℕ) (z : S) (τ : SG.Behavior S A) (i : I) :
    expected G.r (draw G) k z (unpack τ) i = G.total k z τ i := by
  induction k generalizing z τ with
  | zero => simp [expected,rewards]
  | succ k ih =>
    rw [expected_initial (valid G) (legal τ),G.total_step]
    have he (a) : shifted (unpack τ) z a = unpack (SG.after τ z a) := rfl
    simp only [he,ih]
    rfl

theorem value (G : SG.Game S A) (k : ℕ) (z : S) (τ : SG.Behavior S A) (i : I) :
    average G.r (draw G) k z (unpack τ) i = G.gamma k z τ i := by
  rw [average_eq,sum_equals_total]; rfl

theorem reply_value (G : SG.Game S A) (k : ℕ) (z : S) (τ : SG.Behavior S A) (i : I)
    (π : SG.Reply S A i) :
    average G.r (draw G) k z (update (unpack τ) i (unpackRule π)) i =
      G.gamma k z (SG.deviate τ i π) i := by
  rw [← deviation,value]

theorem same_payoff (G : SG.Game S A) (g : S → I → ℝ) :
    UniformPayoff G.r (draw G) g ↔ G.Uniform g := by
  constructor
  · intro h ε hε
    obtain ⟨σ,K,hs,_,hh⟩ := h ε hε
    refine ⟨pack hs,K,fun k hk z i => ?_⟩
    obtain ⟨hl,hr⟩ := hh k hk z i
    rw [← value]
    exact ⟨hl,fun π => by
      rw [← reply_value]
      exact hr (unpackRule π) (fun hist s => (π hist s).property)⟩
  intro h ε hε
  obtain ⟨τ,K,hh⟩ := h ε hε
  refine ⟨unpack τ,K+1,legal τ,Nat.succ_pos _,fun k hk z i => ?_⟩
  obtain ⟨hl,hr⟩ := hh k ((Nat.le_succ _).trans hk) z i
  rw [value]
  exact ⟨hl,fun π hp => (reply_value G k z τ i (packRule hp)).trans_le (hr _)⟩

end PublicGame
end
end

/-! ## GameTheory.Finite -/
section
open Finset
open scoped Classical
namespace SG

theorem finite_bound {J : Type} [Fintype J] (f : J → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j, f j ≤ D := by
  refine ⟨∑ j, |f j|,sum_nonneg (fun _ _ => abs_nonneg _), fun j => ?_⟩
  exact (le_abs_self _).trans (single_le_sum (fun k _ => abs_nonneg (f k)) (mem_univ j))

theorem small_positive {J : Type} [Fintype J] (f : J → ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ d : ℝ, 0 < d ∧ d ≤ M ∧ ∀ j, 0 < f j → d < f j := by
  by_cases h : Nonempty J
  · let g : J → ℝ := fun j => if 0 < f j then f j / 2 else M
    obtain ⟨j,_,hj⟩ := univ.exists_min_image g univ_nonempty
    refine ⟨min (g j) M,lt_min ?_ hM,min_le_right _ _,?_⟩
    · unfold g; split <;> linarith
    · intro k hk
      have hg := (min_le_left (g j) M).trans (hj k (mem_univ k))
      rw [show g k = f k/2 from if_pos hk] at hg
      linarith
  · exact ⟨M,hM,le_rfl,fun j => (h ⟨j⟩).elim⟩

open Set

theorem coordinate_dist {I : Type} [Fintype I] (y z : I → ℝ) (i : I) :
    |y i - z i| ≤ dist y z := by
  rw [← Real.dist_eq]
  exact (dist_pi_le_iff dist_nonneg).mp le_rfl i

theorem continuous_one_lip {X : Type} [MetricSpace X] (f : X → ℝ)
    (h : ∀ x y, f x - f y ≤ dist x y) : Continuous f := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_sub_le_iff]
  simpa only [NNReal.coe_one,one_mul,dist_comm y x] using And.intro (h x y) (h y x)

end SG

noncomputable section
namespace SG
variable {B : Type} [Fintype B] [Nonempty B]

def maximum (f : B → ℝ) : ℝ := univ.sup' univ_nonempty f

theorem maximum_attained (f : B → ℝ) : ∃ b, maximum f = f b := by
  obtain ⟨b,_,h⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨b,h⟩

theorem le_maximum (f : B → ℝ) (b : B) : f b ≤ maximum f :=
  le_sup' f (mem_univ _)

theorem maximum_le {f : B → ℝ} {x : ℝ} (h : ∀ b, f b ≤ x) : maximum f ≤ x := by
  obtain ⟨b,hb⟩ := maximum_attained f
  exact hb.trans_le (h b)

theorem continuous_maximum : Continuous (maximum (B := B)) := by
  apply continuous_one_lip
  intro x y
  obtain ⟨b,h⟩ := maximum_attained x
  linarith [le_maximum y b, (abs_le.mp (coordinate_dist x y b)).2]

theorem minimum_exists {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X → B → ℝ} (hf : ∀ b, Continuous fun x => f x b) :
    ∃ v : ℝ, (∃ x, ∀ b, f x b ≤ v) ∧ ∀ x, ∃ b, v ≤ f x b := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_maximum.comp (continuous_pi hf)).continuousOn
  refine ⟨maximum (f y),⟨y,le_maximum _⟩,fun x => ?_⟩
  obtain ⟨b,h⟩ := maximum_attained (f x)
  exact ⟨b,(show maximum (f y) ≤ maximum (f x) from hy (Set.mem_univ x)).trans_eq h⟩

end SG
end
end

/-! ## GameTheory.General.Common -/
section
/-! General stochastic games. Public conditioning, terminal rewards, and
uniform upper punishments. All states, including absorbing states, are
actual states of the finite game. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG

namespace Law
variable {B : Type} [Fintype B] (p : Law B)

theorem mono_pos {f g : B → ℝ} (h : ∀ b, 0 < p.val b → f b ≤ g b) :
    p.avg f ≤ p.avg g := by
  apply sum_le_sum
  intro b _
  rcases (p.nn b).eq_or_lt with hb|hb
  · simp [← hb]
  exact mul_le_mul_of_nonneg_left (h b hb) hb.le

theorem upper_pos {f : B → ℝ} {c : ℝ} (h : ∀ b, 0 < p.val b → f b ≤ c) :
    p.avg f ≤ c := (p.mono_pos (g := fun _ => c) h).trans_eq (p.const c)

theorem lower_pos {f : B → ℝ} {c : ℝ} (h : ∀ b, 0 < p.val b → c ≤ f b) :
    c ≤ p.avg f := (p.const c).symm.trans_le (p.mono_pos h)

theorem exists_pos : ∃ b, 0 < p.val b := by
  by_contra! hn
  have h := sum_nonpos (s := univ) (fun b _ => hn b)
  rw [p.mass] at h
  norm_num at h

theorem range {f : B → ℝ} {l u : ℝ} (h : ∀ b, f b ∈ Icc l u) :
    p.avg f ∈ Icc l u := ⟨p.lower (fun b => (h b).1),p.upper (fun b => (h b).2)⟩

theorem range_pos {f : B → ℝ} {l u : ℝ} (h : ∀ b, 0 < p.val b → f b ∈ Icc l u) :
    p.avg f ∈ Icc l u :=
  ⟨p.lower_pos (fun b hb => (h b hb).1),p.upper_pos (fun b hb => (h b hb).2)⟩

theorem abs_le {f : B → ℝ} {c : ℝ} (h : ∀ b, 0 < p.val b → |f b| ≤ c) :
    |p.avg f| ≤ c :=
  _root_.abs_le.mpr (p.range_pos (fun b hb => _root_.abs_le.mp (h b hb)))

theorem swap {C : Type} [Fintype C] (q : Law C) (f : B → C → ℝ) :
    p.avg (fun b => q.avg (f b)) = q.avg (fun c => p.avg fun b => f b c) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

end Law

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]

/-- From a family indexed by initial state, use the member indexed
by the publicly observed first state throughout the play. -/
def start (σ : S → Behavior S A) : Behavior S A
  | [],s => σ s [] s
  | (s,a)::h,z => σ s ((s,a)::h) z

@[simp] theorem after_start (σ : S → Behavior S A) (s : S) (a : Joint A) :
    after (start σ) s a = after (σ s) s a := rfl

variable [Fintype I] [DecidableEq I]

theorem joint_pos_iff {x : Profile A} {a : Joint A} :
    0 < (joint x).val a ↔ ∀ i, 0 < (x i).val (a i) := by
  constructor
  · intro h i
    refine ((x i).nn _).lt_of_ne fun hn => h.ne' ?_
    exact prod_eq_zero (mem_univ i) hn.symm
  · exact fun h => prod_pos (fun i _ => h i)

theorem joint_pos_of_supported {x : Profile A} {a : Joint A} {i : I} {u : Law (A i)}
    (h : 0 < (joint (update x i u)).val a) (hi : 0 < (x i).val (a i)) :
    0 < (joint x).val a := by
  apply joint_pos_iff.mpr
  intro j
  by_cases e : j = i
  · subst j; exact hi
  · simpa only [update_of_ne e] using joint_pos_iff.mp h j

namespace Game
variable [Fintype S] (G : Game S A)

@[simp] theorem total_start (σ : S → Behavior S A) (k : ℕ) (s : S) (i : I) :
    G.total k s (start σ) i = G.total k s (σ s) i := by
  cases k <;> rfl

@[simp] theorem total_dev_start (σ : S → Behavior S A) (k : ℕ) (s : S)
    (i : I) (π : Reply S A i) :
    G.total k s (deviate (start σ) i π) i = G.total k s (deviate (σ s) i π) i := by
  cases k <;> rfl

def Normal : Prop := ∀ s a i, G.r s a i ∈ Icc (0:ℝ) 1

def Terminal (s : S) (v : I → ℝ) : Prop :=
  ∀ a, G.q s a = Law.dirac s ∧ ∀ i, G.r s a i = v i

def Terminals (T : Set S) (m : S → I → ℝ) : Prop :=
  ∀ s ∈ T, G.Terminal s (m s)

def Within (v : S → I → ℝ) : Prop := ∀ s i, v s i ∈ Icc (0:ℝ) 1

theorem terminal_total {s : S} {v : I → ℝ} (hs : G.Terminal s v)
    (k : ℕ) (σ : Behavior S A) (i : I) : G.total k s σ i = k * v i := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    rw [G.total_step,Nat.cast_succ]
    simp only [fun a => (hs a).1,fun a => (hs a).2 i,Law.dirac_avg,ih,Law.const]
    ring

/-- A common additive constant works simultaneously for all punished
players, starting states, response strategies and horizons. -/
def UpperPunishment (m : S → I → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ (σ : I → Behavior S A) (D : ℝ), 0 ≤ D ∧
    ∀ s i k (π : Reply S A i),
      G.total k s (deviate (σ i) i π) i ≤ k * (m s i + e) + D

/-- One-step lower property of the punishment level. -/
def LowerStep (m : S → I → ℝ) : Prop :=
  ∀ s (x : Profile A) i, ∃ b : A i,
    m s i ≤ (joint (update x i (Law.dirac b))).avg
      (fun a => (G.q s a).avg fun t => m t i)

def Test (m : S → I → ℝ) (s : S) (x : Profile A) (v : I → ℝ) (e : ℝ) : Prop :=
  ∀ i (b : A i), (joint (update x i (Law.dirac b))).avg
    (fun a => (G.q s a).avg fun t => m t i) ≤ v i + e

def Stays (B : Set S) (s : S) (x : Profile A) : Prop :=
  ∀ a, 0 < (joint x).val a → ∀ t, 0 < (G.q s a).val t → t ∈ B

def Approximable (v : S → I → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ (σ : Behavior S A) (D : ℝ), 0 ≤ D ∧
    ∀ s, G.Bounds σ s (v s) e D

theorem bounds_mono {σ : Behavior S A} {s : S} {v : I → ℝ} {e d D E : ℝ}
    (h : G.Bounds σ s v e D) (he : e ≤ d) (hD : D ≤ E) :
    G.Bounds σ s v d E := by
  intro k i
  obtain ⟨hl,hu,hd⟩ := h k i
  have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)
  exact ⟨by linarith,by linarith,fun π => by linarith [hd π]⟩

theorem bounds_combine {v : S → I → ℝ} {e : ℝ}
    (h : ∀ s, ∃ (σ : Behavior S A) (D : ℝ), G.Bounds σ s (v s) e D) :
    ∃ (σ : Behavior S A) (D : ℝ), 0 ≤ D ∧ ∀ s, G.Bounds σ s (v s) e D := by
  choose σ D hσ using h
  obtain ⟨E,hE,hDE⟩ := finite_bound D
  refine ⟨start σ,E,hE,fun s k i => ?_⟩
  simpa only [total_start,total_dev_start] using
    G.bounds_mono (hσ s) (le_refl _) (hDE s) k i

theorem hasUniform_of_local (h : ∀ e : ℝ, 0 < e → ∀ s,
    ∃ (v : I → ℝ) (_ : ∀ i, v i ∈ Icc (0:ℝ) 1)
      (σ : Behavior S A) (D : ℝ), G.Bounds σ s v e D) :
    G.HasUniform := by
  apply G.hasUniform_of_bounds 0 1
  intro e he
  choose v hv σ D hσ using h e he
  obtain ⟨u,C,_,hu⟩ := G.bounds_combine (fun s => ⟨σ s,D s,hσ s⟩)
  exact ⟨v,⟨fun s i => (hv s i).1,fun s i => (hv s i).2⟩,u,C,hu⟩

end Game
end SG
end
end

/-! ## GameTheory.Identification -/
section
/-!
A constructive alternative to the minimax argument for assignment of a
rare failure. If F is honest conditional failure probability and w_i is
a positive public weight, the budget for a possible deviator i is

    (F + d) / w_i + ∑_{j ≠ i} w_j.

Update each player's weight using conditional failure given just that
player's move. Under a deviation by i the other weights keep their means.
The own fraction also keeps its mean. At failure a wrong assignment costs
at most the budget. The proof works without likelihood ratios of deviations.
-/
noncomputable section
open Finset Function
namespace SG.Identify

variable {I : Type} [Fintype I] [DecidableEq I]

def budget (d F : ℝ) (w : I → ℝ) (i : I) : ℝ :=
  (F + d) / w i + ∑ j ∈ univ.erase i, w j

theorem nonneg {d F : ℝ} (hd : 0 ≤ d) (hF : 0 ≤ F) {w : I → ℝ} (hw : ∀ i, 0 < w i) (i : I) :
    0 ≤ budget d F w i :=
  add_nonneg (div_nonneg (add_nonneg hF hd) (hw i).le) (sum_nonneg (fun j _ => (hw j).le))

theorem wrong {d : ℝ} (hd : 0 < d) {w : I → ℝ} (hw : ∀ i, 0 < w i)
    {i j : I} (hne : j ≠ i) (hmax : w i ≤ w j) : 1 ≤ budget d 1 w i := by
  unfold budget
  have hl : w j ≤ ∑ k ∈ univ.erase i, w k :=
    single_le_sum (fun k _ => (hw k).le) (mem_erase.mpr ⟨hne,mem_univ _⟩)
  rcases le_total (w i) 1 with h|h
  · have h' : (1:ℝ) ≤ (1+d) / w i := (le_div_iff₀ (hw i)).mpr (by linarith)
    linarith [hw j]
  · linarith [div_nonneg (show 0 ≤ 1+d by linarith) (hw i).le]

theorem initial {e F : ℝ} (he : 0 < e) (hF : F ≤ e*e) (i : I) :
    budget (e*e) F (fun _ => e) i ≤ (Fintype.card I + 2:ℝ) * e := by
  have hl : (F+e*e)/e ≤ 2*e := (div_le_iff₀ he).mpr (by nlinarith)
  have hc : ∑ _j ∈ (univ : Finset I).erase i, e ≤ ∑ _j : I, e :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => he.le)
  rw [show (∑ _j : I, e) = (Fintype.card I:ℝ) * e by simp] at hc
  unfold budget
  linarith

variable {A : I → Type} [∀ i, Fintype (A i)]

def conditional (x : Profile A) (f : Joint A → ℝ) (i : I) (b : A i) : ℝ :=
  (joint (update x i (Law.dirac b))).avg f

def next (d : ℝ) (x : Profile A) (f : Joint A → ℝ) (w : I → ℝ)
    (a : Joint A) (i : I) :=
  w i * (conditional x f i (a i) + d) / ((joint x).avg f + d)

variable {d : ℝ} {x : Profile A} {f : Joint A → ℝ} {w : I → ℝ}

theorem next_pos (hd : 0 < d) (hf : ∀ a, 0 ≤ f a) (hw : ∀ i, 0 < w i)
    (a : Joint A) (i : I) : 0 < next d x f w a i := by
  have h : 0 ≤ conditional x f i (a i) := Law.lower _ hf
  exact div_pos (mul_pos (hw i) (add_pos_of_nonneg_of_pos h hd))
    (add_pos_of_nonneg_of_pos (Law.lower _ hf) hd)

theorem mean_other (hd : 0 < d) (hf : ∀ a, 0 ≤ f a)
    (x : Profile A) (w : I → ℝ) (i : I) (u : Law (A i)) {j : I} (hne : j ≠ i) :
    (joint (update x i u)).avg (fun a => next d x f w a j) = w j := by
  let v := fun b => w j * (conditional x f j b + d) / ((joint x).avg f + d)
  change (joint (update x i u)).avg (fun a => v (a j)) = _
  rw [joint_marginal,update_of_ne hne]
  have h0 := add_pos_of_nonneg_of_pos (Law.lower (joint x) hf) hd
  have he : (x j).avg (conditional x f j) = (joint x).avg f := (joint_expand x j f).symm
  unfold v
  rw [Law.div,Law.mul,Law.add,Law.const,he,mul_div_cancel_right₀ _ h0.ne']

/-- Equality first for a fixed current action of i. This proof includes
actions having prescribed probability zero. -/
theorem mean_own (hd : 0 < d) (hf : ∀ a, 0 ≤ f a) (hw : ∀ i, 0 < w i)
    (x : Profile A) (i : I) (b : A i) :
    (joint (update x i (Law.dirac b))).avg (fun a => (f a + d) / next d x f w a i) =
      ((joint x).avg f + d) / w i := by
  let q := joint (update x i (Law.dirac b))
  let z := w i * (q.avg f + d) / ((joint x).avg f + d)
  have e : q.avg (fun a => (f a + d) / next d x f w a i) =
      q.avg (fun a => (f a + d)/z) := by
    apply Law.cong
    intro a ha
    unfold next
    rw [joint_dirac x i b ha]
    rfl
  have hq := add_pos_of_nonneg_of_pos (q.lower hf) hd
  have hp := add_pos_of_nonneg_of_pos ((joint x).lower hf) hd
  rw [e,Law.div,Law.add,Law.const]
  unfold z
  have hi := hw i
  field_simp
  ring

theorem mean_budget (hd : 0 < d) (hf : ∀ a, 0 ≤ f a) (hw : ∀ i, 0 < w i)
    (x : Profile A) (i : I) (u : Law (A i)) :
    (joint (update x i u)).avg (fun a => budget d (f a) (next d x f w a) i) =
      budget d ((joint x).avg f) w i := by
  unfold budget
  rw [Law.add, Law.sum _ _ (fun j a => next d x f w a j), joint_update x i u]
  congr 1
  · simp only [mean_own hd hf hw x i, Law.const]
  · exact sum_congr rfl (fun j hj => mean_other hd hf x w i u (mem_erase.mp hj).1)

/-- Specialization when survival with probability s(a) is followed by a
continuation with honest failure probability F. No bound on the deviator's
survival appears on the right. -/
theorem survive (hd : 0 < d) {s : Joint A → ℝ} (hs : ∀ a, s a ∈ Set.Icc (0:ℝ) 1)
    {F : ℝ} (hF : 0 ≤ F) (hw : ∀ i, 0 < w i)
    (x : Profile A) (i : I) (u : Law (A i)) :
    (joint (update x i u)).avg (fun a =>
      s a * budget d F (next d x (fun a => s a * F) w a) i) ≤
      budget d ((joint x).avg s * F) w i := by
  let f := fun a => s a * F
  have hf (a) : 0 ≤ f a := mul_nonneg (hs a).1 hF
  rw [← Law.mul_right,← mean_budget hd hf hw x i u]
  apply Law.mono
  intro a
  let v := next d x f w a
  have hv (j) : 0 < v j := next_pos hd hf hw a j
  change s a * budget d F v i ≤ budget d (s a * F) v i
  rw [budget,budget,mul_add,← mul_div_assoc]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (hv i).le
    nlinarith [(hs a).2]
  · exact mul_le_of_le_one_left (sum_nonneg fun j _ => (hv j).le) (hs a).2

end SG.Identify
end
end

/-! ## GameTheory.General.Plan -/
section
/-!
Public, bounded-depth plans. The branches are exactly the observed joint
move and successor. A leaf is evaluated by a credit on the current state.
In the application a leaf outside the terminal set is a failure. A plan
can continue at a terminal without affecting any credit or stage reward.
-/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG

inductive Plan (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] where
  | stop
  | play (x : Profile A) (tail : Joint A → S → Plan S A)

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

def failAt (T : Set S) (s : S) : ℝ := if s ∈ T then 0 else 1

omit [Fintype S] in
theorem failAt_range (T : Set S) (s : S) : failAt T s ∈ Icc (0:ℝ) 1 := by
  unfold failAt
  split <;> simp

namespace Plan
variable (G : Game S A)

def mean : Plan S A → S → (S → ℝ) → ℝ
  | stop, s, u => u s
  | play x tail, s, u =>
    (joint x).avg fun a => (G.q s a).avg fun t => mean (tail a t) t u

/-- Credit under an arbitrary public-history reply. At each stage the
remainder of the reply is indexed by the observed state and actions. -/
def response : Plan S A → S → (i : I) → Reply S A i → (S → ℝ) → ℝ
  | stop, s, _, _, u => u s
  | play x tail, s, i, π, u =>
    (joint (update x i (π [] s))).avg fun a =>
      (G.q s a).avg fun t => response (tail a t) t i (tailReply π s a) u

@[simp] theorem mean_stop (s : S) (u : S → ℝ) : mean G stop s u = u s := rfl
@[simp] theorem response_stop (s : S) (i : I) (π : Reply S A i) (u : S → ℝ) :
    response G stop s i π u = u s := rfl

theorem mean_play (x : Profile A) (tail : Joint A → S → Plan S A) (s : S) (u : S → ℝ) :
    mean G (play x tail) s u =
    (joint x).avg (fun a => (G.q s a).avg fun t => mean G (tail a t) t u) := rfl

theorem response_play (x : Profile A) (tail : Joint A → S → Plan S A) (s : S) (i : I)
    (π : Reply S A i) (u : S → ℝ) :
    response G (play x tail) s i π u =
    (joint (update x i (π [] s))).avg (fun a =>
      (G.q s a).avg fun t => response G (tail a t) t i (tailReply π s a) u) := rfl

theorem mean_range (P : Plan S A) (s : S) {u : S → ℝ} {l h : ℝ}
    (hu : ∀ s, u s ∈ Icc l h) : mean G P s u ∈ Icc l h := by
  induction P generalizing s with
  | stop => exact hu s
  | play x tail ih =>
    rw [mean_play]
    exact Law.range _ fun a => Law.range _ fun t => ih a t t

theorem response_range (P : Plan S A) (s : S) (i : I) (π : Reply S A i) {u : S → ℝ}
    {l h : ℝ} (hu : ∀ s, u s ∈ Icc l h) : response G P s i π u ∈ Icc l h := by
  induction P generalizing s π with
  | stop => exact hu s
  | play x tail ih =>
    rw [response_play]
    exact Law.range _ fun a => Law.range _ fun t => ih a t t _

theorem fail_range (P : Plan S A) (s : S) (T : Set S) :
    mean G P s (failAt T) ∈ Icc (0:ℝ) 1 :=
  mean_range G P s (failAt_range T)

def credit (P : Plan S A) (s : S) (m : S → I → ℝ) (i : I) :=
  mean G P s (fun t => m t i)

theorem credit_range (P : Plan S A) (s : S) {m : S → I → ℝ} (hm : Game.Within m) (i : I) :
    credit G P s m i ∈ Icc (0:ℝ) 1 :=
  mean_range G P s (fun t => hm t i)

/-- A response can always secure at least the original one-step level.
The reply is constructed separately in each observed branch. -/
theorem response_lower [∀ i, Nonempty (A i)] {m : S → I → ℝ} (h : G.LowerStep m)
    (P : Plan S A) (s : S) (i : I) :
    ∃ π : Reply S A i, m s i ≤ response G P s i π (fun t => m t i) := by
  induction P generalizing s with
  | stop =>
    exact ⟨fun _ _ => Law.dirac (Classical.arbitrary _), le_rfl⟩
  | play x tail ih =>
    choose ρ hρ using (fun a t => ih a t t)
    obtain ⟨b,hb⟩ := h s x i
    let π : Reply S A i
      | [],_ => Law.dirac b
      | [(_,a)],t => ρ a t [] t
      | (_,a)::(t,c)::h,z => ρ a t ((t,c)::h) z
    refine ⟨π,?_⟩
    rw [response_play]
    apply hb.trans
    apply Law.mono
    intro a
    apply Law.mono
    intro t
    specialize hρ a t
    cases e : tail a t with
    | stop => exact le_rfl
    | play y u =>
      rw [e] at hρ
      exact hρ

end Plan

namespace Game
variable (G : Game S A)

/-- Part B of the finite-data alternative at one initial state. -/
def ExitsAt (T : Set S) (m : S → I → ℝ) (s : S) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ P : Plan S A,
    P.mean G s (failAt T) ≤ e ∧ ∀ i (π : Reply S A i),
      P.response G s i π (fun t => m t i) ≤ P.credit G s m i + e

def Exits (T : Set S) (m : S → I → ℝ) : Prop :=
  ∀ s, G.ExitsAt T m s

theorem terminal_exits {T : Set S} (m : S → I → ℝ) {s : S} (hs : s ∈ T) :
    G.ExitsAt T m s := by
  intro e he
  exact ⟨.stop,by simpa only [Plan.mean_stop,failAt,if_pos hs] using he.le,
    fun i π => le_add_of_nonneg_right he.le⟩

end Game
end SG
end
end

/-! ## GameTheory.General.Exit -/
section
/-! Section "Finite plans leading to a terminal". The budget from
Identification.lean is propagated through arbitrary state transitions.
All estimates below hold at every finite horizon, with one additive
constant independent of the unilateral behavior strategy. -/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SG

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

theorem Identify.budget_avg (q : Law S) (d : ℝ) (F : S → ℝ) (w : I → ℝ) (i : I) :
    q.avg (fun s => Identify.budget d (F s) w i) =
      Identify.budget d (q.avg F) w i := by
  unfold Identify.budget
  rw [Law.add,Law.const,Law.div,Law.add,Law.const]

namespace Plan

variable (G : Game S A) {m : S → I → ℝ} {T : Set S}

/-- The two error accounts carried by a plan. Honest play pays the
failure probability itself. A deviator pays the budget for assigning an
incorrect punishment. -/
def Realizes (P : Plan S A) (s : S) (T : Set S) (m : S → I → ℝ) (d e : ℝ)
    (w : I → ℝ) (σ : Behavior S A) (D : ℝ) : Prop :=
  let F := P.mean G s (failAt T)
  ∀ (k : ℕ) i,
    k * (P.credit G s m i - F) - D ≤ G.total k s σ i ∧
    G.total k s σ i ≤ k * (P.credit G s m i + F) + D ∧
    ∀ π : Reply S A i, G.total k s (deviate σ i π) i ≤
      k * (P.response G s i π (fun t => m t i) + e + Identify.budget d F w i) + D

theorem stop_realizes [Nonempty I] (hb : G.Normal) (hm : Game.Within m)
    (ht : G.Terminals T m) (hp : G.UpperPunishment m) (s : S)
    {d e : ℝ} (hd : 0 < d) (he : 0 < e) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (σ : Behavior S A) (D : ℝ), Realizes G stop s T m d e w σ D := by
  obtain ⟨σ,D,hD,hσ⟩ := hp e he
  obtain ⟨j,_,hj⟩ := univ.exists_max_image w univ_nonempty
  refine ⟨σ j,D,fun k i => ?_⟩
  change k * (m s i - failAt T s) - D ≤ _ ∧
    _ ≤ k * (m s i + failAt T s) + D ∧
    ∀ π : Reply S A i, G.total k s (deviate (σ j) i π) i ≤
      k * (m s i + e + Identify.budget d (failAt T s) w i) + D
  have h0 := Identify.nonneg hd.le (failAt_range T s).1 hw i
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hbgt := mul_nonneg hk h0
  by_cases hs : s ∈ T
  · simp only [G.terminal_total (ht s hs),failAt,if_pos hs] at *
    exact ⟨by linarith,by linarith,fun _ => by linarith [mul_nonneg hk he.le]⟩
  · simp only [failAt,if_neg hs] at *
    obtain ⟨hl,hu⟩ := G.total_range hb k s (σ j) i
    obtain ⟨hm0,hm1⟩ := hm s i
    refine ⟨by nlinarith,by nlinarith,fun π => ?_⟩
    by_cases hne : j = i
    · subst j
      linarith [hσ s i k π]
    have hwrong := Identify.wrong hd hw hne (hj i (mem_univ i))
    have hx : 1 ≤ m s i + e + Identify.budget d 1 w i := by linarith
    linarith [mul_le_mul_of_nonneg_left hx hk,
      (G.total_range hb k s (deviate (σ j) i π) i).2]

theorem realizes [Nonempty I] (hb : G.Normal) (hm : Game.Within m)
    (ht : G.Terminals T m) (hp : G.UpperPunishment m) (P : Plan S A) (s : S)
    {d e : ℝ} (hd : 0 < d) (he : 0 < e) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (σ : Behavior S A) (D : ℝ), Realizes G P s T m d e w σ D := by
  induction P generalizing s w with
  | stop => exact stop_realizes G hb hm ht hp s hd he w hw
  | play x tail ih =>
    let F := fun a t => mean G (tail a t) t (failAt T)
    let f := fun a => (G.q s a).avg (F a)
    have hf (a) : 0 ≤ f a := Law.lower _ fun t => (fail_range G (tail a t) t T).1
    let w' := Identify.next d x f w
    have hw' (a i) : 0 < w' a i := Identify.next_pos hd hf hw a i
    choose σ D hσ using (fun a t => ih a t t (w' a) (hw' a))
    obtain ⟨M,hM,hmx⟩ := finite_bound (fun p : Joint A × S => D p.1 p.2)
    have hD (a t) : D a t ≤ M := hmx (a,t)
    let τ := prepend (fun _ => x) (fun _ a => start (σ a))
    refine ⟨τ,M+1,fun k i => ?_⟩
    cases k with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,zero_sub,zero_add,Game.total_zero]
      exact ⟨by linarith,by linarith,fun _ => by linarith⟩
    | succ k =>
      let v := fun a t => credit G (tail a t) t m i
      let V := credit G (play x tail) s m i
      let H := mean G (play x tail) s (failAt T)
      have hr : V ∈ Icc (0:ℝ) 1 := credit_range G _ _ hm i
      have hH : 0 ≤ H := (fail_range G _ _ T).1
      have hV : (joint x).avg (fun a => (G.q s a).avg (v a)) = V := rfl
      have hF : (joint x).avg (fun a => (G.q s a).avg (F a)) = H := rfl
      have eq : G.total (k+1) s τ i = (joint x).avg
          (fun a => G.r s a i + (G.q s a).avg fun t => G.total k t (σ a t) i) := by
        simp only [Game.total_step,τ,after_prepend,Game.total_start]
        rfl
      refine ⟨?_,?_,fun π => ?_⟩
      · rw [eq]
        apply le_trans (b := (joint x).avg (fun a =>
          (G.q s a).avg fun t => k * (v a t - F a t) - M))
        · simp only [Law.sub,Law.const,Law.mul,hV,hF,Nat.cast_succ]
          change (_:ℝ) * (V - H) - _ ≤ _
          linarith [hr.2]
        · apply Law.mono
          intro a
          apply le_add_of_nonneg_of_le (hb s a i).1
          apply Law.mono
          intro t
          exact (sub_le_sub_left (hD a t) _).trans (hσ a t k i).1
      · rw [eq]
        apply le_trans (b := (joint x).avg (fun a =>
          1 + (G.q s a).avg fun t => k * (v a t + F a t) + M))
        · apply Law.mono
          intro a
          apply add_le_add (hb s a i).2
          apply Law.mono
          intro t
          exact (hσ a t k i).2.1.trans (add_le_add le_rfl (hD a t))
        · simp only [Law.add,Law.const,Law.mul,hV,hF,Nat.cast_succ]
          change _ ≤ (_:ℝ) * (V + H) + _
          linarith [hr.1]
      · let q := joint (update x i (π [] s))
        let r := fun a t => response G (tail a t) t i (tailReply π s a) (fun z => m z i)
        let R := response G (play x tail) s i π (fun t => m t i)
        have hR : 0 ≤ R := (response_range G _ _ i π (fun t => hm t i)).1
        have hq : q.avg (fun a => (G.q s a).avg (r a)) = R := rfl
        have heq : G.total (k+1) s (deviate τ i π) i = q.avg
            (fun a => G.r s a i + (G.q s a).avg fun t =>
              G.total k t (deviate (σ a t) i (tailReply π s a)) i) := by
          simp only [Game.total_step,τ,after_deviate,after_prepend,Game.total_dev_start]
          rfl
        have hbudget : q.avg (fun a => (G.q s a).avg (fun t =>
            Identify.budget d (F a t) (w' a) i)) = Identify.budget d H w i := by
          simp only [Identify.budget_avg]
          exact Identify.mean_budget hd hf hw x i (π [] s)
        rw [heq]
        apply le_trans (b := q.avg (fun a => 1 + (G.q s a).avg fun t =>
          k * (r a t + e + Identify.budget d (F a t) (w' a) i) + M))
        · apply Law.mono
          intro a
          apply add_le_add (hb s a i).2
          apply Law.mono
          intro t
          exact ((hσ a t k i).2.2 (tailReply π s a)).trans (add_le_add le_rfl (hD a t))
        · simp only [Law.add,Law.const,Law.mul,hq,hbudget,Nat.cast_succ]
          change _ ≤ (_:ℝ) * (R + e + Identify.budget d H w i) + _
          linarith [Identify.nonneg hd.le hH hw i]

end Plan

namespace Game
variable [Nonempty I] (G : Game S A) {m : S → I → ℝ} {T : Set S}

/-- Part B implies a uniform equilibrium payoff. This theorem assumes
upper punishments but does not need the lower one-step property. -/
theorem uniform_of_exits (hb : G.Normal) (hm : Within m)
    (ht : G.Terminals T m) (hp : G.UpperPunishment m) (h : G.Exits T m) :
    G.HasUniform := by
  apply G.hasUniform_of_local
  intro ε hε s
  let c : ℝ := Fintype.card I + 4
  have hc : 0 < c := by unfold c; positivity
  let e := min 1 (ε/c)
  have he : 0 < e := lt_min zero_lt_one (div_pos hε hc)
  have hce : c * e ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (min_le_right _ _)
  have he1 : e * e ≤ e := mul_le_of_le_one_left he.le (min_le_left _ _)
  have heε : e ≤ ε := (le_mul_of_one_le_left he.le
    (show 1 ≤ c by unfold c; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)])).trans hce
  obtain ⟨P,hF,hr⟩ := h s (e*e) (mul_pos he he)
  obtain ⟨σ,D,hσ⟩ := P.realizes G hb hm ht hp s (mul_pos he he) he (fun _ => e) (fun _ => he)
  refine ⟨P.credit G s m,P.credit_range G s hm,σ,D,fun k i => ?_⟩
  obtain ⟨hl,hu,hd⟩ := hσ k i
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hle := (hF.trans he1).trans heε
  refine ⟨le_trans ?_ hl,hu.trans ?_,fun π => (hd π).trans ?_⟩
  · exact sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) hk) _
  · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) hk) le_rfl
  · apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ hk
    unfold c at hce
    linarith [hr i π,Identify.initial he hF i]

end Game
end SG
end
end

/-! ## GameTheory.General.Block -/
section
/-! Finite live-play blocks and their deterministic concatenation. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]

def append (τ : Behavior S A) : ℕ → Behavior S A → Behavior S A
  | 0,_ => τ
  | k+1,σ => prepend (σ []) (fun s a => append τ k (after σ s a))

@[simp] theorem after_append (τ : Behavior S A) (k : ℕ) (σ : Behavior S A) (s : S)
    (a : Joint A) : after (append τ (k+1) σ) s a = append τ k (after σ s a) := rfl

@[simp] theorem first_append (τ : Behavior S A) (k : ℕ) (σ : Behavior S A) (s : S) :
    append τ (k+1) σ [] s = σ [] s := rfl

variable [Fintype I] [DecidableEq I] [Fintype S]

namespace Game
variable (G : Game S A)

/-- Safety and the public one-step test are required at every
honestly reachable history, including the start. -/
def Legal (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) (s : S) (x : Profile A) :=
  G.Stays B s x ∧ G.Test m s x v e

def Safe (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) :
    ℕ → S → Behavior S A → Prop
  | 0,s,_ => s ∈ B
  | n+1,s,σ => s ∈ B ∧ G.Legal B m v e s (σ [] s) ∧
    ∀ a, 0 < (joint (σ [] s)).val a → ∀ t, 0 < (G.q s a).val t →
      Safe B m v e n t (after σ s a)

def BlockAt (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) (n : ℕ) (s : S)
    (w : I → ℝ) (D : ℝ) : Prop :=
  ∃ σ, G.Safe B m v e n s σ ∧ ∀ i, |G.total n s σ i - w i| ≤ D

def Block (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) (n : ℕ)
    (w : I → ℝ) (D : ℝ) : Prop := ∀ s ∈ B, G.BlockAt B m v e n s w D

variable {G} {m : S → I → ℝ} {B : Set S} {v : I → ℝ} {e : ℝ}
  {n k : ℕ} {s : S} {σ τ : Behavior S A} {w u : I → ℝ} {D E : ℝ}

theorem Safe.mem (h : G.Safe B m v e n s σ) : s ∈ B := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Safe.start (ρ : S → Behavior S A) (h : G.Safe B m v e n s (ρ s)) :
    G.Safe B m v e n s (SG.start ρ) := by
  cases n <;> exact h

theorem Safe.append (h : G.Safe B m v e n s σ) (hτ : ∀ t ∈ B, G.Safe B m v e k t τ) :
    G.Safe B m v e (n+k) s (SG.append τ n σ) := by
  induction n generalizing s σ with
  | zero => rw [zero_add]; exact hτ s h
  | succ n ih =>
    rw [Nat.succ_add]
    exact ⟨h.1,h.2.1,fun a ha t ht => ih (h.2.2 a ha t ht)⟩

theorem Safe.append_total (h : G.Safe B m v e n s σ) (i : I) (b : ℝ)
    (hτ : ∀ t ∈ B, |G.total k t τ i - b| ≤ E) :
    |G.total (n+k) s (SG.append τ n σ) i - (G.total n s σ i + b)| ≤ E := by
  induction n generalizing s σ with
  | zero => rw [zero_add,total_zero,zero_add]; exact hτ s h
  | succ n ih =>
    rw [Nat.succ_add,total_step,total_step,first_append]
    have heq : (joint (σ [] s)).avg (fun a =>
        (G.q s a).avg fun t => G.total (n+k) t (SG.append τ n (after σ s a)) i -
          (G.total n t (after σ s a) i + b)) =
        (joint (σ [] s)).avg (fun a => G.r s a i +
          (G.q s a).avg fun t => G.total (n+k) t (after (SG.append τ (n+1) σ) s a) i) -
          ((joint (σ [] s)).avg (fun a => G.r s a i +
            (G.q s a).avg fun t => G.total n t (after σ s a) i) + b) := by
      simp only [after_append,Law.sub,Law.add,Law.const]
      ring
    rw [← heq]
    exact Law.abs_le _ fun a ha => Law.abs_le _ fun t ht => ih (h.2.2 a ha t ht)

theorem BlockAt.mono (h : G.BlockAt B m v e n s w D) (hle : D ≤ E) :
    G.BlockAt B m v e n s w E := by
  obtain ⟨σ,hσ,hh⟩ := h
  exact ⟨σ,hσ,fun i => (hh i).trans hle⟩

theorem BlockAt.append (h : G.BlockAt B m v e n s w D) (g : G.Block B m v e k u E) :
    G.BlockAt B m v e (n+k) s (w+u) (D+E) := by
  obtain ⟨σ,hσ,hh⟩ := h
  have ht (t : S) : ∃ τ : Behavior S A, t ∈ B → G.Safe B m v e k t τ ∧
      ∀ i, |G.total k t τ i - u i| ≤ E := by
    by_cases h : t ∈ B
    · obtain ⟨τ,hτ,hu⟩ := g t h
      exact ⟨τ,fun _ => ⟨hτ,hu⟩⟩
    · exact ⟨σ,fun ht => (h ht).elim⟩
  choose ρ hρ using ht
  refine ⟨SG.append (SG.start ρ) n σ,hσ.append (fun t ht =>
    Safe.start ρ (hρ t ht).1),fun i => ?_⟩
  have hp := hσ.append_total (k := k) (τ := SG.start ρ) (E := E) i (u i)
    (fun t ht => by rw [total_start]; exact (hρ t ht).2 i)
  simp only [Pi.add_apply]
  rw [abs_le] at hp ⊢
  obtain ⟨hl,hu⟩ := abs_le.mp (hh i)
  constructor <;> linarith

theorem Block.append (h : G.Block B m v e n w D) (g : G.Block B m v e k u E) :
    G.Block B m v e (n+k) (w+u) (D+E) :=
  fun s hs => (h s hs).append g

theorem Block.zero (x : Profile A) :
    G.Block B m v e 0 0 0 := by
  intro s hs
  exact ⟨constBehavior x,hs,fun i => by simp⟩

theorem Block.repeat (h : G.Block B m v e n w D) (x : Profile A) (k : ℕ) :
    G.Block B m v e (k*n) (fun i => k*w i) (k*D) := by
  induction k with
  | zero => simpa [Pi.zero_def] using (Block.zero (G := G) (B := B) (m := m) (v := v) (e := e) x)
  | succ k ih =>
    simpa only [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,Pi.add_def] using ih.append h

theorem Block.sum {J : Type} (x : Profile A) (F : Finset J) (l : J → ℕ)
    (w : J → I → ℝ) (D : J → ℝ) (h : ∀ j ∈ F, G.Block B m v e (l j) (w j) (D j)) :
    G.Block B m v e (∑ j ∈ F, l j) (fun i => ∑ j ∈ F, w j i) (∑ j ∈ F, D j) := by
  induction F using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using (Block.zero (G := G) (B := B) (m := m) (v := v) (e := e) x)
  | @insert j F hj ih =>
    simpa only [sum_insert hj,Pi.add_def] using
      (h j (mem_insert_self _ _)).append (ih (fun l hl => h l (mem_insert_of_mem hl)))

def stationary (x : S → Profile A) : Behavior S A := fun _ => x

theorem safe_stationary {x : S → Profile A} (hx : ∀ t ∈ B, G.Legal B m v e t (x t))
    (n : ℕ) (hs : s ∈ B) : G.Safe B m v e n s (stationary x) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    exact ⟨hs,hx _ hs,fun a ha t ht => ih ((hx _ hs).1 _ ha _ ht)⟩

theorem BlockAt.pad (h : G.BlockAt B m v e n s w D) (hb : G.Normal) {x : S → Profile A}
    (hx : ∀ t ∈ B, G.Legal B m v e t (x t)) (k : ℕ) :
    G.BlockAt B m v e (n+k) s w (D+k) := by
  have hf : G.Block B m v e k 0 k := by
    intro t ht
    refine ⟨stationary x,safe_stationary hx _ ht,fun i => ?_⟩
    obtain ⟨hl,hu⟩ := G.total_range hb k t (stationary x) i
    simp only [Pi.zero_apply,sub_zero,abs_of_nonneg hl,hu]
  simpa only [add_zero] using h.append hf

end Game
end SG
end
end

/-! ## GameTheory.General.Machine -/
section
/-! Implement public automata as behavior strategies. A transition can
depend on both the observed action profile and the new state. It can
also irrevocably switch to a specified continuation strategy. -/
noncomputable section
open Function
namespace SG

variable {I S C : Type} {A : I → Type} [∀ i, Fintype (A i)]

def initial : History S A → S → S
  | [],s => s
  | (s,_)::_,_ => s

theorem start_apply (σ : S → Behavior S A) (h : History S A) (s : S) :
    start σ h s = σ (initial h s) h s := by
  cases h <;> rfl

structure Machine (C S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] where
  act : C → S → Profile A
  advance : C → S → Joint A → S → C ⊕ Behavior S A

namespace Machine
variable (M : Machine C S A)

def policy (c : C) : Behavior S A
  | [],s => M.act c s
  | (s,a)::h,t => match M.advance c s a (initial h t) with
    | .inl c' => policy c' h t
    | .inr τ => τ h t

def cont (c : C) (s : S) (a : Joint A) (t : S) : Behavior S A :=
  Sum.elim M.policy id (M.advance c s a t)

@[simp] theorem first (c : C) (s : S) : M.policy c [] s = M.act c s := rfl

theorem shift (c : C) (s : S) (a : Joint A) :
    after (M.policy c) s a = start (M.cont c s a) := by
  funext h t
  rw [start_apply]
  simp only [after, policy, cont]
  cases M.advance c s a (initial h t) <;> rfl

variable [Fintype I] [DecidableEq I] [Fintype S]

theorem total (G : Game S A) (c : C) (s : S) (k : ℕ) (i : I) :
    G.total (k+1) s (M.policy c) i =
    (joint (M.act c s)).avg (fun a => G.r s a i +
      (G.q s a).avg fun t => G.total k t (M.cont c s a t) i) := by
  simp only [Game.total_step,first,shift,Game.total_start]

theorem dev_total (G : Game S A) (c : C) (s : S) (k : ℕ) (i : I) (π : Reply S A i) :
    G.total (k+1) s (deviate (M.policy c) i π) i =
    (joint (update (M.act c s) i (π [] s))).avg (fun a => G.r s a i +
      (G.q s a).avg fun t => G.total k t (deviate (M.cont c s a t) i (tailReply π s a)) i) := by
  simp only [Game.total_step,after_deviate,shift,Game.total_dev_start]
  rfl

end Machine
end SG
end
end

/-! ## GameTheory.General.Reserve -/
section
/-! A deterministic score test. If a compliant player's action has a
centered score Z of magnitude at most M, update a public reserve r to
r + e - Z. As long as r is at least the threshold L, the new reserve
is positive and L/r is a supermartingale. At a crossing L/r ≥ 1.
This avoids any appeal to infinite-horizon probability spaces. -/
noncomputable section
open Function Finset Set
namespace SG.Reserve

def limit (M e : ℝ) : ℝ := M + 1 + M^2 / e
def weight (L r : ℝ) : ℝ := L/r

variable {M e r z : ℝ}

theorem positive (hM : 0 ≤ M) (he : 0 < e) : 0 < limit M e := by
  unfold limit
  positivity

theorem next_pos (he : 0 < e) (hr : limit M e ≤ r) (hz : |z| ≤ M) : 0 < r + e - z := by
  unfold limit at hr
  linarith [(abs_le.mp hz).2,div_nonneg (sq_nonneg M) he.le]

theorem linear (hM : 0 ≤ M) (he : 0 < e) (hr : limit M e ≤ r) (hz : |z| ≤ M) :
    weight (limit M e) (r+e-z) ≤ weight (limit M e) r + (limit M e / r^2) * z := by
  have hl := positive hM he
  have hr0 := hl.trans_le hr
  have hn := next_pos he hr hz
  have hz2 : z^2 ≤ M^2 := by
    nlinarith [sq_abs z, abs_nonneg z]
  have he' : M^2 ≤ (r+z)*e := by
    apply (div_le_iff₀ he).mp
    unfold limit at hr
    linarith [(abs_le.mp hz).1]
  have h : r^2 ≤ (r+z)*(r+e-z) := by nlinarith
  unfold weight
  rw [show limit M e / r + limit M e / r^2 * z = limit M e * (r+z)/r^2 by
    field_simp; ring]
  rw [div_le_div_iff₀ hn (sq_pos_of_pos hr0),mul_assoc]
  exact mul_le_mul_of_nonneg_left h hl.le

theorem super {B : Type} [Fintype B] (p : Law B) (Z : B → ℝ)
    (hM : 0 ≤ M) (he : 0 < e) (hr : limit M e ≤ r)
    (hz : ∀ b, 0 < p.val b → |Z b| ≤ M) (hc : p.avg Z = 0) :
    p.avg (fun b => weight (limit M e) (r + e - Z b)) ≤ weight (limit M e) r := by
  refine (p.mono_pos (g := fun b => weight (limit M e) r + (limit M e / r^2) * Z b)
    (fun b hb => linear hM he hr (hz b hb))).trans ?_
  rw [Law.add,Law.const,Law.mul,hc,mul_zero,add_zero]

variable {I : Type} [Fintype I] (J : Finset I)
def cost (L : ℝ) (r : I → ℝ) : ℝ := ∑ i ∈ J, weight L (r i)

omit [Fintype I] in
theorem nonneg {L : ℝ} (hl : 0 ≤ L) {r : I → ℝ} (hr : ∀ i, 0 < r i) :
    0 ≤ cost J L r := sum_nonneg (fun i _ => div_nonneg hl (hr i).le)

omit [Fintype I] in
theorem crossing {L : ℝ} (hl : 0 < L) {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {i : I} (hi : i ∈ J) (h : r i < L) : 1 ≤ cost J L r := by
  apply le_trans (b := L / r i)
  · exact (one_le_div (hr i)).mpr h.le
  · exact single_le_sum (fun j _ => div_nonneg hl.le (hr j).le) hi

theorem start_large {L : ℝ} (hl : 0 < L) (he : 0 < e) :
    ∃ R : ℝ, L ≤ R ∧ ∀ J : Finset I, cost J L (fun _ => R) ≤ e := by
  let R := L + Fintype.card I * L / e
  have hR : L ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨R,hR,fun J => ?_⟩
  unfold cost weight
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ J)
    (fun _ _ _ => div_nonneg hl.le (hl.le.trans hR)))
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc]
  rw [div_le_iff₀ (hl.trans_le hR),mul_comm e]
  exact (div_le_iff₀ he).mp (le_add_of_nonneg_left hl.le)

end SG.Reserve
end
end

/-! ## GameTheory.General.Control -/
section
/-!
An implementation lemma for repeated safe play. A public controller
carries a bounded bias d. At every valid position the expectation of
stage payoff plus next bias, less current bias, is within e of v. In a
finite repeated block the bias will be the remaining honest forecast
minus the remaining benchmark, plus a constant.
-/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG
variable {I S C : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

structure Control (G : Game S A) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) (C : Type) where
  valid : C → S → Prop
  x : C → S → Profile A
  move : C → S → Joint A → S → C
  d : C → S → I → ℝ
  M : ℝ
  bound : 0 ≤ M
  bias : ∀ c s, valid c s → ∀ i, d c s i ∈ Icc 0 M
  stable : ∀ c s, valid c s → ∀ a, 0 < (joint (x c s)).val a →
    ∀ t, 0 < (G.q s a).val t → valid (move c s a t) t
  test : ∀ c s, valid c s → G.Test m s (x c s) v e
  drift : ∀ c s, valid c s → ∀ i, (joint (x c s)).avg
    (fun a => G.r s a i + (G.q s a).avg fun t => d (move c s a t) t i) ∈
      Icc (v i - e + d c s i) (v i + e + d c s i)

namespace Control
variable {G : Game S A} {m : S → I → ℝ} {v : I → ℝ} {e : ℝ} (U : Control G m v e C)

def forecast (c : C) (s : S) (i : I) (a : Joint A) : ℝ :=
  G.r s a i + (G.q s a).avg fun t => U.d (U.move c s a t) t i

def score (c : C) (s : S) (i : I) (b : A i) : ℝ :=
  (joint (update (U.x c s) i (Law.dirac b))).avg (U.forecast c s i) -
    (joint (U.x c s)).avg (U.forecast c s i)

theorem centered (c : C) (s : S) (i : I) : (U.x c s i).avg (U.score c s i) = 0 := by
  unfold score
  rw [Law.sub,Law.const,← joint_expand,sub_self]

theorem forecast_range (hb : G.Normal) {c : C} {s : S} (hc : U.valid c s)
    (i : I) {a : Joint A} (ha : 0 < (joint (U.x c s)).val a) :
    U.forecast c s i a ∈ Icc 0 (U.M+1) := by
  have h := (G.q s a).range_pos (fun t ht => U.bias _ t (U.stable _ _ hc _ ha t ht) i)
  unfold forecast
  constructor <;> linarith [h.1,h.2,(hb s a i).1,(hb s a i).2]

theorem score_bound (hb : G.Normal) {c : C} {s : S} (hc : U.valid c s)
    (i : I) (b : A i) (hs : 0 < (U.x c s i).val b) : |U.score c s i b| ≤ U.M+1 := by
  have h₁ := (joint (U.x c s)).range_pos (fun _ ha => U.forecast_range hb hc i ha)
  have h₂ := (joint (update (U.x c s) i (Law.dirac b))).range_pos
    (f := U.forecast c s i) (l := 0) (u := U.M+1) (fun a ha =>
      U.forecast_range hb hc i (joint_pos_of_supported ha (by rw [joint_dirac _ _ _ ha]; exact hs)))
  unfold score
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem level (hl : G.LowerStep m) {c : C} {s : S} (hc : U.valid c s) (i : I) :
    m s i ≤ v i + e := by
  obtain ⟨b,hb⟩ := hl s (U.x c s) i
  exact hb.trans (U.test _ _ hc i b)

def L := Reserve.limit (U.M+1) e
theorem Lpos (he : 0 < e) : 0 < U.L :=
  Reserve.positive (by linarith [U.bound]) he

def Ready (r : I → ℝ) : Prop := ∀ i, U.L ≤ r i
def renew (c : C) (s : S) (r : I → ℝ) (a : Joint A) (i : I) : ℝ :=
  r i + e - U.score c s i (a i)

theorem renew_pos (hb : G.Normal) (he : 0 < e) {c : C} {s : S} (hc : U.valid c s)
    {r : I → ℝ} (hr : U.Ready r) {a : Joint A} (ha : 0 < (joint (U.x c s)).val a)
    (i : I) : 0 < U.renew c s r a i :=
  Reserve.next_pos he (hr i) (U.score_bound hb hc i _ (joint_pos_iff.mp ha i))

abbrev cost (J : Finset I) (r : I → ℝ) := Reserve.cost J U.L r

theorem cost_nonneg (he : 0 < e) {r : I → ℝ} (hr : U.Ready r) (J : Finset I) :
    0 ≤ U.cost J r :=
  Reserve.nonneg J (U.Lpos he).le (fun i => (U.Lpos he).trans_le (hr i))

theorem expected_cost (hb : G.Normal) (he : 0 < e) {c : C} {s : S} (hc : U.valid c s)
    {r : I → ℝ} (hr : U.Ready r) (J : Finset I) (y : Profile A)
    (hy : ∀ i ∈ J, y i = U.x c s i) :
    (joint y).avg (fun a => U.cost J (U.renew c s r a)) ≤ U.cost J r := by
  unfold cost Reserve.cost
  rw [Law.sum _ _ (fun i a => Reserve.weight U.L (U.renew c s r a i))]
  apply sum_le_sum
  intro i hi
  change (joint y).avg (fun a => Reserve.weight U.L (r i + e - U.score c s i (a i))) ≤ _
  rw [joint_marginal y i (fun b => Reserve.weight U.L (r i + e - U.score c s i b)),hy i hi]
  exact Reserve.super (U.x c s i) (U.score c s i) (by linarith [U.bound]) he (hr i)
    (U.score_bound hb hc i) (U.centered c s i)

variable (P : I → Behavior S A)

/-- Unsupported moves have priority. Otherwise punish one crossing
player, or continue with updated public memory. -/
def monitor : Machine (C × (I → ℝ)) S A where
  act z s := U.x z.1 s
  advance z s a t :=
    if h : ∃ i, ¬ 0 < (U.x z.1 s i).val (a i) then Sum.inr (P h.choose)
    else if h' : ∃ i, U.renew z.1 s z.2 a i < U.L then Sum.inr (P h'.choose)
    else Sum.inl (U.move z.1 s a t,U.renew z.1 s z.2 a)

theorem unsupported {c : C} {s : S} {a : Joint A} {i : I} {b : A i}
    (ha : 0 < (joint (update (U.x c s) i (Law.dirac b))).val a)
    (hb : ¬ 0 < (U.x c s i).val b) (r : I → ℝ) (t : S) :
    (U.monitor P).cont (c,r) s a t = P i := by
  have h : ∃ j, ¬ 0 < (U.x c s j).val (a j) :=
    ⟨i,by rw [joint_dirac _ _ _ ha]; exact hb⟩
  have hi : h.choose = i := by
    by_contra hn
    apply h.choose_spec
    simpa only [update_of_ne hn] using joint_pos_iff.mp ha h.choose
  simp only [Machine.cont,monitor,dif_pos h,hi,Sum.elim_inr,id_eq]

theorem supported {c : C} {s : S} {a : Joint A}
    (ha : 0 < (joint (U.x c s)).val a) (r : I → ℝ) (t : S) :
    (U.Ready (U.renew c s r a) ∧ (U.monitor P).cont (c,r) s a t =
      (U.monitor P).policy (U.move c s a t,U.renew c s r a)) ∨
    (∃ j, U.renew c s r a j < U.L ∧ (U.monitor P).cont (c,r) s a t = P j) := by
  have h : ¬ ∃ i, ¬ 0 < (U.x c s i).val (a i) :=
    fun ⟨i,hi⟩ => hi (joint_pos_iff.mp ha i)
  simp only [Machine.cont,monitor,dif_neg h]
  by_cases h' : ∃ i, U.renew c s r a i < U.L
  · right
    rw [dif_pos h']
    exact ⟨_,h'.choose_spec,rfl⟩
  · left
    rw [dif_neg h']
    exact ⟨fun i => le_of_not_gt fun hn => h' ⟨i,hn⟩,rfl⟩

end Control
end SG
end
end

/-! ## GameTheory.General.Monitor -/
section
/-! Verification against all behavior replies. The bias and the
deviator's reserve telescope. Costs for other players decrease in
conditional expectation. All arguments are finite-horizon inductions. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG.Control
variable {I S C : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {m : S → I → ℝ} {v : I → ℝ} {e : ℝ}
  (U : Control G m v e C)

variable (hb : G.Normal) (he : 0 < e) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
  (P : I → Behavior S A)

include hb he hv in
theorem honest (k : ℕ) {c : C} {s : S} (hc : U.valid c s) {r : I → ℝ}
    (hr : U.Ready r) (i : I) :
    G.total k s ((U.monitor P).policy (c,r)) i ∈
      Icc (k * (v i - e - U.cost univ r) + U.d c s i - U.M)
          (k * (v i + e + U.cost univ r) + U.d c s i) := by
  induction k generalizing c s r with
  | zero =>
    simp only [Game.total_zero,Nat.cast_zero,zero_mul,zero_add,Set.mem_Icc]
    exact ⟨sub_nonpos.mpr (U.bias _ _ hc i).2,(U.bias _ _ hc i).1⟩
  | succ k ih =>
    let q := joint (U.x c s)
    let f := fun a => U.cost univ (U.renew c s r a)
    let d := fun a t => U.d (U.move c s a t) t i
    let τ := fun a t => (U.monitor P).cont (c,r) s a t
    have hk := Nat.cast_nonneg (α := ℝ) k
    have step (a : Joint A) (ha : 0 < q.val a) (t : S) (ht : 0 < (G.q s a).val t) :
        G.total k t (τ a t) i ∈ Icc (k * (v i - e - f a) + d a t - U.M)
          (k * (v i + e + f a) + d a t) := by
      have hc' := U.stable _ _ hc _ ha t ht
      rcases U.supported P ha r t with ⟨hr',hτ⟩|⟨j,hj,_⟩
      · unfold τ
        rw [hτ]
        exact ih hc' hr'
      · have hh : 1 ≤ f a := Reserve.crossing univ (U.Lpos he) (U.renew_pos hb he hc hr ha)
          (mem_univ j) hj
        have hl : v i - e - f a ≤ 0 := by linarith [(hv i).2]
        have hu : 1 ≤ v i + e + f a := by linarith [(hv i).1]
        have hd : d a t ∈ Icc 0 U.M := U.bias _ _ hc' i
        obtain ⟨h₁,h₂⟩ := G.total_range hb k t (τ a t) i
        exact ⟨by linarith [hd.2,mul_nonpos_of_nonneg_of_nonpos hk hl],
          by linarith [hd.1,mul_le_mul_of_nonneg_left hu hk]⟩
    have hcost : q.avg f ≤ U.cost univ r :=
      U.expected_cost hb he hc hr univ _ (fun _ _ => rfl)
    have hmul := mul_le_mul_of_nonneg_left hcost hk
    have h0 := U.cost_nonneg he hr univ
    have hd : q.avg (U.forecast c s i) ∈ Icc (v i - e + U.d c s i) (v i + e + U.d c s i) :=
      U.drift c s hc i
    rw [Machine.total,Nat.cast_succ]
    change q.avg (fun a => G.r s a i + (G.q s a).avg fun t => G.total k t (τ a t) i) ∈ _
    constructor
    · apply le_trans (b := q.avg (fun a => U.forecast c s i a +
        k * (v i - e - f a) - U.M))
      · rw [Law.sub,Law.const,Law.add,Law.mul,Law.sub,Law.const]
        linarith [hd.1]
      · apply Law.mono_pos
        intro a ha
        have h := (G.q s a).mono_pos fun t ht => (step a ha t ht).1
        rw [Law.sub,Law.const,Law.add,Law.const] at h
        change G.r s a i + (G.q s a).avg (d a) + _ - _ ≤ _
        linarith
    · apply le_trans (b := q.avg (fun a => U.forecast c s i a +
        k * (v i + e + f a)))
      · apply Law.mono_pos
        intro a ha
        have h := (G.q s a).mono_pos fun t ht => (step a ha t ht).2
        rw [Law.add,Law.const] at h
        change _ ≤ G.r s a i + (G.q s a).avg (d a) + _
        linarith
      · rw [Law.add,Law.mul,Law.add,Law.const]
        linarith [hd.2]

variable (hl : G.LowerStep m) {D : ℝ} (hD : 0 ≤ D)
  (hp : ∀ s i k (π : Reply S A i), G.total k s (deviate (P i) i π) i ≤ k * (m s i + e) + D)

include hb he hv hl hD hp in
theorem reply (k : ℕ) {c : C} {s : S} (hc : U.valid c s) {r : I → ℝ}
    (hr : U.Ready r) (i : I) (π : Reply S A i) :
    G.total k s (deviate ((U.monitor P).policy (c,r)) i π) i ≤
      k * (v i + 2*e + U.cost (univ.erase i) r) + U.d c s i + r i + D + 1 := by
  induction k generalizing c s r π with
  | zero =>
    simp only [Game.total_zero,Nat.cast_zero,zero_mul,zero_add]
    linarith [(U.bias _ _ hc i).1,(U.Lpos he).trans_le (hr i)]
  | succ k ih =>
    let J := univ.erase i
    let f := fun a => U.cost J (U.renew c s r a)
    let d := fun a t => U.d (U.move c s a t) t i
    let τ := fun a t => (U.monitor P).cont (c,r) s a t
    let g := fun a t => G.total k t (deviate (τ a t) i (tailReply π s a)) i
    let u := v i + 2*e
    have hu : 0 ≤ u := add_nonneg (hv i).1 (by positivity)
    have hk := Nat.cast_nonneg (α := ℝ) k
    have h0 := U.cost_nonneg he hr J
    have hd0 := (U.bias _ _ hc i).1
    have hr0 := (U.Lpos he).trans_le (hr i)
    have step (a : Joint A) (ha : 0 < (joint (U.x c s)).val a)
        (t : S) (ht : 0 < (G.q s a).val t) :
        g a t ≤ k * (u + f a) + d a t + U.renew c s r a i + D + 1 := by
      have hc' := U.stable _ _ hc _ ha t ht
      rcases U.supported P ha r t with ⟨hr',hτ⟩|⟨j,hj,hτ⟩
      · unfold g τ
        rw [hτ]
        exact ih hc' hr' _
      · have hn := U.renew_pos hb he hc hr ha
        have hv' : 0 ≤ d a t := (U.bias _ _ hc' i).1
        by_cases hji : j = i
        · subst j
          have hf : 0 ≤ f a := Reserve.nonneg J (U.Lpos he).le hn
          have hmi : m t i + e ≤ u + f a := by unfold u; linarith [U.level hl hc' i]
          unfold g τ
          rw [hτ]
          linarith [hp t i k (tailReply π s a),mul_le_mul_of_nonneg_left hmi hk,hn i]
        · have hf : 1 ≤ f a := Reserve.crossing J (U.Lpos he) hn
            (mem_erase.mpr ⟨hji,mem_univ j⟩) hj
          have hhi : g a t ≤ k := (G.total_range hb _ _ _ _).2
          linarith [hn i,mul_le_mul_of_nonneg_left (show 1 ≤ u + f a by linarith) hk]
    rw [Machine.dev_total,Nat.cast_succ]
    change (joint (update (U.x c s) i (π [] s))).avg (fun a => G.r s a i +
        (G.q s a).avg (g a)) ≤ ((k:ℝ)+1)*(u + U.cost J r) + U.d c s i + r i + D + 1
    rw [joint_update]
    apply Law.upper
    intro b
    let y := update (U.x c s) i (Law.dirac b)
    let q := joint y
    by_cases hs : 0 < (U.x c s i).val b
    · have hcost : q.avg f ≤ U.cost J r :=
        U.expected_cost hb he hc hr J y (fun j hj => update_of_ne (mem_erase.mp hj).1 _ _)
      let R := r i + e - U.score c s i b
      apply le_trans (b := q.avg (fun a => U.forecast c s i a +
        k * (u + f a) + R + D + 1))
      · apply Law.mono_pos
        intro a ha
        have ha' := joint_pos_of_supported (x := U.x c s) (i := i) (u := Law.dirac b)
          ha (by rw [joint_dirac _ _ _ ha]; exact hs)
        have h := (G.q s a).mono_pos fun t ht => step a ha' t ht
        simp only [Law.add,Law.const] at h
        have hR : U.renew c s r a i = R := by
          unfold renew
          rw [joint_dirac (U.x c s) i b ha]
        rw [hR] at h
        change _ ≤ G.r s a i + (G.q s a).avg (d a) + _ + _ + _ + _
        linarith
      · simp only [Law.add,Law.const,Law.mul]
        have hd : (joint (U.x c s)).avg (U.forecast c s i) ≤ v i + e + U.d c s i :=
          (U.drift c s hc i).2
        have hR : R = r i + e - (q.avg (U.forecast c s i) -
            (joint (U.x c s)).avg (U.forecast c s i)) := rfl
        have heq : u = v i + 2*e := rfl
        linarith [mul_le_mul_of_nonneg_left hcost hk]
    · apply le_trans (b := q.avg (fun a =>
        1 + (G.q s a).avg fun t => k * (m t i + e) + D))
      · apply Law.mono_pos
        intro a ha
        apply add_le_add (hb s a i).2
        apply Law.mono
        intro t
        unfold g τ
        rw [U.unsupported P (c := c) (s := s) (a := a) (i := i) (b := b) ha hs]
        exact hp _ _ _ _
      · simp only [Law.add,Law.const,Law.mul]
        have ht : q.avg (fun a => (G.q s a).avg fun t => m t i) + e ≤ u := by
          unfold u
          exact (add_le_add (U.test c s hc i b) (le_refl e)).trans_eq (by ring)
        linarith [mul_le_mul_of_nonneg_left ht hk,mul_nonneg hk h0]

include hb he hv hl in
theorem implement (hP : G.UpperPunishment m) :
    ∃ (σ : C → Behavior S A) (D : ℝ), 0 ≤ D ∧ ∀ c s, U.valid c s →
      G.Bounds (σ c) s v (3*e) D := by
  obtain ⟨P,D,hD,hp⟩ := hP e he
  obtain ⟨R,hR,hsmall⟩ := Reserve.start_large (I := I) (U.Lpos he) he
  let r : I → ℝ := fun _ => R
  have hr : U.Ready r := fun _ => hR
  have hr0 := (U.Lpos he).trans_le hR
  have hM := U.bound
  refine ⟨fun c => (U.monitor P).policy (c,r),U.M+R+D+1,by linarith,
    fun c s hc k i => ?_⟩
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hcost (J : Finset I) : k * U.cost J r ≤ k * e :=
    mul_le_mul_of_nonneg_left (hsmall J) hk
  obtain ⟨h₁,h₂⟩ := U.honest hb he hv P k hc hr i
  obtain ⟨hd₁,hd₂⟩ := U.bias _ _ hc i
  have hk' := mul_nonneg hk he.le
  refine ⟨by linarith [hcost univ],by linarith [hcost univ],fun π => ?_⟩
  apply le_trans (U.reply hb he hv P hl hD hp k hc hr i π)
  rw [show r i = R from rfl]
  linarith [hcost (univ.erase i)]

end SG.Control
end
end

/-! ## GameTheory.General.Cycle -/
section
/-! The periodic controller. A cycle has fixed length N. Its benchmark
is the expected payoff of the whole cycle conditional on the initial
state. This permits a bounded bias even when forecasts from different
starting states differ slightly. -/
noncomputable section
open Function Set
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]

structure Phase (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] where
  n : ℕ
  σ : Behavior S A
  rate : I → ℝ

variable [Fintype I] [DecidableEq I] [Fintype S]

structure Cycle (G : Game S A) (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) where
  N : ℕ
  pos : 0 < N
  σ : S → Behavior S A
  rate : S → I → ℝ
  safe : ∀ s ∈ B, G.Safe B m v e N s (σ s)
  unit : ∀ s ∈ B, ∀ i, rate s i ∈ Icc (0:ℝ) 1
  close : ∀ s ∈ B, ∀ i, rate s i ∈ Icc (v i - e) (v i + e)
  exact_rate : ∀ s ∈ B, ∀ i, G.total N s (σ s) i = N * rate s i

namespace Cycle
variable {G : Game S A} {B : Set S} {m : S → I → ℝ} {v : I → ℝ} {e : ℝ}
  (F : Cycle G B m v e)

def ready (z : Phase S A) (s : S) : Prop :=
  z.n ≤ F.N ∧ G.Safe B m v e z.n s z.σ ∧
    (∀ i, z.rate i ∈ Icc (0:ℝ) 1) ∧ ∀ i, z.rate i ∈ Icc (v i - e) (v i + e)

def valid (z : Phase S A) (s : S) : Prop :=
  s ∈ B ∧ (z.n ≠ 0 → F.ready z s)

def fresh (s : S) : Phase S A := ⟨F.N,F.σ s,F.rate s⟩

def load (z : Phase S A) (s : S) : Phase S A :=
  if z.n = 0 then F.fresh s else z

def bias (z : Phase S A) (s : S) (i : I) : ℝ :=
  F.N + G.total z.n s z.σ i - z.n * z.rate i

theorem loaded {z : Phase S A} {s : S} (hz : F.valid z s) :
    0 < (F.load z s).n ∧ F.ready (F.load z s) s ∧
    ∀ i, F.bias (F.load z s) s i = F.bias z s i := by
  unfold load
  split
  next h =>
    exact ⟨F.pos,⟨le_rfl,F.safe _ hz.1,F.unit _ hz.1,F.close _ hz.1⟩,
      fun i => by simp [bias,fresh,F.exact_rate _ hz.1,h]⟩
  next h => exact ⟨Nat.pos_of_ne_zero h,hz.2 h,fun _ => rfl⟩

def advance (z : Phase S A) (s : S) (a : Joint A) : Phase S A :=
  ⟨z.n-1,after z.σ s a,z.rate⟩

theorem step {z : Phase S A} {s : S} (hn : 0 < z.n) (hz : F.ready z s) :
    G.Legal B m v e s (z.σ [] s) ∧
    (∀ a, 0 < (joint (z.σ [] s)).val a → ∀ t, 0 < (G.q s a).val t →
      F.valid (advance z s a) t) ∧
    ∀ i, (joint (z.σ [] s)).avg (fun a =>
      G.r s a i + (G.q s a).avg fun t => F.bias (advance z s a) t i) =
      z.rate i + F.bias z s i := by
  rcases z with ⟨_ | k,σ,r⟩
  · exact (lt_irrefl _ hn).elim
  obtain ⟨hl,hs,hu,hc⟩ := hz
  change k+1 ≤ F.N at hl
  change G.Safe B m v e (k+1) s σ at hs
  refine ⟨hs.2.1,fun a ha t ht => ⟨(hs.2.1.1 _ ha _ ht),fun _ =>
    ⟨(Nat.le_succ k).trans hl,hs.2.2 a ha t ht,hu,hc⟩⟩,fun i => ?_⟩
  simp only [bias,advance,Nat.succ_sub_one,Game.total_step,Nat.cast_succ,Law.add,Law.sub,Law.const]
  ring

theorem range (hb : G.Normal) {z : Phase S A} {s : S} (hz : F.valid z s)
    (i : I) : F.bias z s i ∈ Icc 0 (2*F.N:ℝ) := by
  obtain ⟨_,⟨hn,_,hu,_⟩,h⟩ := F.loaded hz
  rw [← h]
  have hk : ((F.load z s).n : ℝ) ≤ F.N := by exact_mod_cast hn
  obtain ⟨hl,hh⟩ := G.total_range hb (F.load z s).n s (F.load z s).σ i
  have hp := Nat.cast_nonneg (α := ℝ) (F.load z s).n
  unfold bias
  constructor
  · linarith [mul_le_of_le_one_right hp (hu i).2]
  · linarith [mul_nonneg hp (hu i).1]

def controller (hb : G.Normal) : Control G m v e (Phase S A) where
  valid := F.valid
  x z s := (F.load z s).σ [] s
  move z s a _ := advance (F.load z s) s a
  d := F.bias
  M := 2*F.N
  bound := by positivity
  bias _ _ hz := F.range hb hz
  stable _ _ hz := (F.step (F.loaded hz).1 (F.loaded hz).2.1).2.1
  test _ _ hz := (F.step (F.loaded hz).1 (F.loaded hz).2.1).1.2
  drift z s hz i := by
    obtain ⟨hn,hr,h⟩ := F.loaded hz
    rw [(F.step hn hr).2.2 i,h]
    exact ⟨add_le_add (hr.2.2.2 i).1 le_rfl,add_le_add (hr.2.2.2 i).2 le_rfl⟩

theorem of_block (hb : G.Normal) {N : ℕ} (hN : 0 < N)
    (h : G.Block B m v e N (fun i => N*v i) (N*e)) (x : Profile A) :
    Nonempty (Cycle G B m v e) := by
  have h' (s : S) : ∃ σ, s ∈ B → G.Safe B m v e N s σ ∧
      ∀ i, |G.total N s σ i - N*v i| ≤ N*e := by
    by_cases hs : s ∈ B
    · obtain ⟨σ,hσ,hh⟩ := h s hs
      exact ⟨σ,fun _ => ⟨hσ,hh⟩⟩
    · exact ⟨constBehavior x,fun ha => (hs ha).elim⟩
  choose σ hσ using h'
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨⟨N,hN,σ,fun s i => G.total N s (σ s) i / N,fun s hs => (hσ s hs).1,?_,?_,?_⟩⟩
  · intro s _ i
    exact ⟨div_nonneg (G.total_range hb _ _ _ _).1 hpos.le,
      (div_le_one hpos).mpr (G.total_range hb _ _ _ _).2⟩
  · intro s hs i
    obtain ⟨hl,hu⟩ := abs_le.mp ((hσ s hs).2 i)
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith),(div_le_iff₀ hpos).mpr (by linarith)⟩
  · exact fun _ _ _ => (mul_div_cancel₀ _ hpos.ne').symm

include F in
theorem implement (hb : G.Normal) (he : 0 < e) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hl : G.LowerStep m) (hp : G.UpperPunishment m) :
    ∃ (σ : Behavior S A) (D : ℝ), 0 ≤ D ∧ ∀ s ∈ B, G.Bounds σ s v (3*e) D := by
  obtain ⟨σ,D,hD,hσ⟩ := (F.controller hb).implement hb he hv hl hp
  refine ⟨SG.start (fun s => σ (F.fresh s)),D,hD,fun s hs k i => ?_⟩
  have hvd : F.valid (F.fresh s) s :=
    ⟨hs,fun _ => ⟨le_rfl,F.safe _ hs,F.unit _ hs,F.close _ hs⟩⟩
  simp only [Game.total_start,Game.total_dev_start]
  exact hσ _ _ hvd k i

end Cycle
end SG
end
end

/-! ## GameTheory.General.Travel -/
section
/-! Connectivity implies uniformly accurate travel in a bounded time
window. The proof propagates an error factor backward along a path.
A factor strictly below one can be repeated geometrically. All choices
of profiles are made by the players, with no public lottery. -/
noncomputable section
open Function Set Finset Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def trans (s : S) (x : Profile A) : Law S :=
  ⟨fun t => (joint x).avg (fun a => (G.q s a).val t),
    fun t => Law.lower _ (fun a => (G.q s a).nn t), by
      rw [← Law.sum (joint x) univ (fun t a => (G.q s a).val t)]
      simp⟩

theorem trans_avg (s : S) (x : Profile A) (f : S → ℝ) :
    (G.trans s x).avg f = (joint x).avg (fun a => (G.q s a).avg f) := by
  change (∑ t, (joint x).avg (fun a => (G.q s a).val t) * f t) = _
  simp only [← Law.mul_right,← Law.sum (joint x) univ (fun t a => (G.q s a).val t * f t)]
  rfl

def Arrow (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) (s t : S) : Prop :=
  s ∈ B ∧ ∃ x, G.Legal B m v e s x ∧ 0 < (G.trans s x).val t

def Communicates (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) : Prop :=
  ∀ s ∈ B, ∀ t ∈ B, Relation.ReflTransGen (G.Arrow B m v e) s t

variable {G} {B : Set S} {m : S → I → ℝ} {v : I → ℝ} {e : ℝ}
  {s t : S} {x : S → Profile A}

theorem block_step (hb : G.Normal) {y : Profile A} (hs : s ∈ B)
    (hy : G.Legal B m v e s y) {k : ℕ} {w : I → ℝ} (f : S → ℝ)
    (h : ∀ t ∈ B, G.BlockAt B m v e k t w (f t)) :
    G.BlockAt B m v e (k+1) s w (1 + (G.trans s y).avg f) := by
  have h' (t) : ∃ σ, t ∈ B → G.Safe B m v e k t σ ∧ ∀ i, |G.total k t σ i - w i| ≤ f t := by
    by_cases ht : t ∈ B
    · obtain ⟨σ,hσ,hh⟩ := h t ht
      exact ⟨σ,fun _ => ⟨hσ,hh⟩⟩
    · exact ⟨constBehavior y,fun h => (ht h).elim⟩
  choose ρ hρ using h'
  let σ := prepend (fun _ : S => y) (fun _ _ => start ρ)
  refine ⟨σ,⟨hs,hy,fun a ha t ht => Safe.start ρ (hρ _ (hy.1 a ha t ht)).1⟩,fun i => ?_⟩
  have ht : G.total (k+1) s σ i = (joint y).avg
      (fun a => G.r s a i + (G.q s a).avg fun t => G.total k t (ρ t) i) := by
    simp only [total_step,σ,after_prepend,total_start]
    rfl
  have hl := (joint y).mono_pos (f := fun a => -1 + (G.q s a).avg fun t => w i - f t)
    (g := fun a => G.r s a i + (G.q s a).avg fun t => G.total k t (ρ t) i)
    (fun a ha => add_le_add (by linarith [(hb s a i).1]) (Law.mono_pos _ fun t ht => by
      linarith [(abs_le.mp ((hρ t (hy.1 a ha t ht)).2 i)).1]))
  have hu := (joint y).mono_pos (g := fun a => 1 + (G.q s a).avg fun t => w i + f t)
    (f := fun a => G.r s a i + (G.q s a).avg fun t => G.total k t (ρ t) i)
    (fun a ha => add_le_add (hb s a i).2 (Law.mono_pos _ fun t ht => by
      linarith [(abs_le.mp ((hρ t (hy.1 a ha t ht)).2 i)).2]))
  rw [ht,abs_le,trans_avg]
  simp only [Law.add,Law.sub,Law.const] at hl hu ⊢
  constructor <;> linarith

/-- If an L+n stage block has worst error n+D, a travel attempt taking
k additional stages gives error at most n+k+pD for the target forecast. -/
def Attempt (G : Game S A) (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ)
    (x : S → Profile A) (s t : S) (k : ℕ) (p : ℝ) : Prop :=
  ∀ (L n : ℕ) (D : ℝ), 0 ≤ D →
    G.Block B m v e (L+n) (G.total L t (stationary x)) (n+D) →
    G.BlockAt B m v e (L+n+k) s (G.total L t (stationary x)) (n+(k:ℝ)+p*D)

theorem Attempt.weaken (hb : G.Normal) (hx : ∀ s ∈ B, G.Legal B m v e s (x s))
    {k K : ℕ} {p P : ℝ} (h : G.Attempt B m v e x s t k p) (hk : k ≤ K) (hp : p ≤ P) :
    G.Attempt B m v e x s t K P := by
  intro L n D hD hu
  have h' := (h L n D hD hu).pad hb hx (K-k)
  rw [Nat.add_assoc,Nat.add_sub_of_le hk,Nat.cast_sub hk] at h'
  exact h'.mono (by linarith [mul_le_mul_of_nonneg_right hp hD])

theorem attempt_path (hb : G.Normal) (hx : ∀ s ∈ B, G.Legal B m v e s (x s))
    (ht : t ∈ B) (path : Relation.ReflTransGen (G.Arrow B m v e) s t) :
    ∃ (k : ℕ) (p : ℝ), 0 ≤ p ∧ p < 1 ∧ G.Attempt B m v e x s t k p := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0,0,le_rfl,zero_lt_one,fun L n _ _ _ => ?_⟩
    have h : G.BlockAt B m v e L t (G.total L t (stationary x)) 0 :=
      ⟨stationary x,safe_stationary hx L ht,fun i => by simp⟩
    simpa only [zero_mul,Nat.cast_zero,add_zero,zero_add] using h.pad hb hx n
  | @head s u arrow _ ih =>
    obtain ⟨hs,y,hy,hyu⟩ := arrow
    obtain ⟨k,p,hp,hp1,hk⟩ := ih
    let q := G.trans s y
    let a : S → ℝ := fun z => if z = u then p else 1
    have ha : 0 ≤ q.avg a := q.lower (fun z => by unfold a; split <;> linarith)
    have ha1 : q.avg a < 1 := by
      have hh := q.pos_term (f := fun z => 1 - a z)
        (fun z => by dsimp only [a]; split <;> linarith) hyu
        (by simp only [a,if_pos rfl]; linarith)
      rw [Law.sub,Law.const] at hh
      linarith
    refine ⟨k+1,q.avg a,ha,ha1,fun L n D hD hu => ?_⟩
    let f : S → ℝ := fun z => n+(k:ℝ)+a z*D
    have hf (z) (hz : z ∈ B) :
        G.BlockAt B m v e (L+n+k) z (G.total L t (stationary x)) (f z) := by
      by_cases he : z = u
      · subst z; simpa only [f,a,if_pos rfl] using hk L n D hD hu
      · exact ((hu z hz).pad hb hx k).mono (by unfold f a; rw [if_neg he]; linarith)
    rw [← Nat.add_assoc]
    apply (block_step hb hs hy f hf).mono
    change 1 + q.avg f ≤ _
    unfold f
    rw [Law.add,Law.const,Law.mul_right,Nat.cast_succ]
    linarith

theorem uniform_attempt (hb : G.Normal) (hx : ∀ s ∈ B, G.Legal B m v e s (x s))
    (hn : B.Nonempty) (hconn : G.Communicates B m v e) :
    ∃ (k : ℕ) (p : ℝ), 0 ≤ p ∧ p < 1 ∧
      ∀ s ∈ B, ∀ t ∈ B, G.Attempt B m v e x s t k p := by
  letI : Nonempty B := hn.to_subtype
  choose l r hr hr1 h using fun z : B × B =>
    attempt_path hb hx z.2.property (hconn z.1 z.1.property z.2 z.2.property)
  obtain ⟨w,_,hw⟩ := univ.exists_max_image l univ_nonempty
  obtain ⟨u,_,hu⟩ := univ.exists_max_image r univ_nonempty
  refine ⟨l w,r u,hr u,hr1 u,fun s hs t ht => ?_⟩
  let z : B × B := (⟨s,hs⟩,⟨t,ht⟩)
  exact Attempt.weaken hb hx (h z) (hw z (mem_univ _)) (hu z (mem_univ _))

theorem travel (hb : G.Normal) (hx : ∀ s ∈ B, G.Legal B m v e s (x s))
    (hn : B.Nonempty) (hconn : G.Communicates B m v e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ L : ℕ, ∀ t ∈ B, G.Block B m v e (L+M)
      (G.total L t (stationary x)) (M+δ*L) := by
  obtain ⟨k,p,hp,hp1,h⟩ := uniform_attempt hb hx hn hconn
  obtain ⟨l,hl⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hp1).eventually
    (gt_mem_nhds hδ)).exists
  refine ⟨l*k,fun L t ht => ?_⟩
  have all (n : ℕ) : G.Block B m v e (L+n*k)
      (G.total L t (stationary x)) ((n*k:ℕ) + p^n * (L:ℝ)) := by
    induction n with
    | zero =>
      intro s hs
      simp only [zero_mul,add_zero,Nat.cast_zero,zero_add,pow_zero,one_mul]
      refine ⟨stationary x,safe_stationary hx _ hs,fun i => ?_⟩
      obtain ⟨hl,hu⟩ := G.total_range hb L s (stationary x) i
      obtain ⟨hl',hu'⟩ := G.total_range hb L t (stationary x) i
      rw [abs_le]
      constructor <;> linarith
    | succ n ih =>
      intro s hs
      rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_add,pow_succ',mul_assoc]
      exact h s hs t ht L (n*k) (p^n * L) (by positivity) ih
  exact fun s hs => (all l s hs).mono (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg L)))

end SG.Game
end
end

/-! ## GameTheory.General.Frequency -/
section
/-! Approximate a finite distribution by deterministic repetition
counts. The estimate is simultaneous for every bounded payoff function. -/
noncomputable section
open Finset Set
namespace SG.Law

theorem frequencies {S : Type} [Fintype S] (p : Law S) {e : ℝ} (he : 0 < e) :
    ∃ c : S → ℕ, (∀ s, c s ≠ 0 → 0 < p.val s) ∧ 0 < ∑ s, c s ∧
      ∀ (f : S → ℝ) (D : ℝ), 0 ≤ D → (∀ s, f s ∈ Icc 0 D) →
        |(∑ s, (c s:ℝ) * f s) - (∑ s, c s : ℕ) * p.avg f| ≤
          (∑ s, c s : ℕ) * e * D := by
  let z : ℝ := Fintype.card S
  have hz : 0 ≤ z := Nat.cast_nonneg _
  obtain ⟨K,hK⟩ := exists_nat_gt (z + z/e)
  let c : S → ℕ := fun s => ⌊(K:ℝ) * p.val s⌋₊
  let R := (∑ s, c s : ℕ)
  let g := fun s => K*p.val s - c s
  have hl (s) : (c s:ℝ) ≤ K*p.val s :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (p.nn s))
  have hn (s) : 0 ≤ g s := sub_nonneg.mpr (hl s)
  have hu (s) : g s ≤ 1 := sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hg : (∑ s, g s) = (K:ℝ) - R := by
    simp only [g,R,sum_sub_distrib,← mul_sum,p.mass,mul_one,Nat.cast_sum]
  have hgap : (K:ℝ) - R ≤ z := by
    rw [← hg]
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := univ) (fun s _ => hu s)
  have hR : z/e < R := by linarith
  have hR' : (0:ℝ) < R := (div_nonneg hz he.le).trans_lt hR
  have hsmall := hgap.trans ((div_lt_iff₀ he).mp hR).le
  refine ⟨c,fun s hs => ?_,by exact_mod_cast hR',fun f D hD hf => ?_⟩
  · have hc : (0:ℝ) < c s := by exact_mod_cast Nat.pos_of_ne_zero hs
    exact pos_of_mul_pos_right (hc.trans_le (hl s)) (Nat.cast_nonneg _)
  · have hmean := p.range hf
    have hlow : 0 ≤ ∑ s, g s * f s :=
      sum_nonneg fun s _ => mul_nonneg (hn s) (hf s).1
    have hhigh : (∑ s, g s * f s) ≤ ((K:ℝ) - R)*D := by
      rw [← hg,sum_mul]
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hf s).2 (hn s)
    have heq : (∑ s, g s * f s) = K * p.avg f - ∑ s, (c s:ℝ) * f s := by
      simp only [g,avg,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
    have hKR : 0 ≤ (K:ℝ) - R := hg ▸ sum_nonneg (s := univ) (fun s _ => hn s)
    have h1 := mul_nonneg hKR hmean.1
    have h2 := mul_le_mul_of_nonneg_left hmean.2 hKR
    have h3 := mul_le_mul_of_nonneg_right hsmall hD
    change |(∑ s, (c s:ℝ) * f s) - R * p.avg f| ≤ R * e * D
    rw [_root_.abs_le]
    constructor <;> linarith

end SG.Law
end
end

/-! ## GameTheory.General.Live -/
section
/-! Part A of the finite-data alternative. A single invariant law,
possibly mixing several recurrent classes, suffices. We approximate the
law by deterministic repetition counts of long finite runs, preceded
by travel. We use invariance, without an irreducibility assumption. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def Invariant (x : S → Profile A) (p : Law S) : Prop :=
  ∀ f : S → ℝ, p.avg (fun s => (G.trans s (x s)).avg f) = p.avg f

def Live (B : Set S) (m : S → I → ℝ) (v : I → ℝ) : Prop :=
  B.Nonempty ∧ (∀ e : ℝ, 0 < e → G.Communicates B m v e) ∧
  ∃ (x : S → Profile A) (p : Law S), (∀ s, 0 < p.val s → s ∈ B) ∧
    G.Invariant x p ∧ (∀ s ∈ B, G.Legal B m v 0 s (x s)) ∧
      ∀ i, p.avg (fun s => (joint (x s)).avg fun a => G.r s a i) = v i

def StaysSome (T : Set S) (m : S → I → ℝ) : Prop :=
  ∃ B : Set S, B ⊆ Tᶜ ∧ ∃ v : I → ℝ, G.Live B m v

variable {G} {B : Set S} {m : S → I → ℝ} {v : I → ℝ} {e : ℝ}
  {x : S → Profile A} {p : Law S}

theorem Invariant.total (h : G.Invariant x p)
    (hv : ∀ i, p.avg (fun s => (joint (x s)).avg fun a => G.r s a i) = v i) (L : ℕ) (i : I) :
    p.avg (fun s => G.total L s (stationary x) i) = L * v i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have eq (s : S) : G.total (L+1) s (stationary x) i =
        (joint (x s)).avg (fun a => G.r s a i) +
        (G.trans s (x s)).avg (fun t => G.total L t (stationary x) i) := by
      rw [total_step,Law.add,trans_avg]
      rfl
    simp only [eq,Law.add,h (fun t => G.total L t (stationary x) i),hv,ih,Nat.cast_succ]
    ring

theorem Live.unit (h : G.Live B m v) (hb : G.Normal) (i : I) : v i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨_,_,x,p,_,_,_,hv⟩ := h
  rw [← hv i]
  exact p.range fun s => Law.range _ fun a => hb _ _ _

theorem Block.recenter {n : ℕ} {w u : I → ℝ} {D E : ℝ}
    (h : G.Block B m v e n w D) (hw : ∀ i, |w i - u i| + D ≤ E) :
    G.Block B m v e n u E := by
  intro s hs
  obtain ⟨σ,hσ,hh⟩ := h s hs
  refine ⟨σ,hσ,fun i => ?_⟩
  apply le_trans _ (hw i)
  have ht := abs_sub_le (G.total n s σ i) (w i) (u i)
  linarith [hh i]

theorem Live.cycle (h : G.Live B m v) (hb : G.Normal) (he : 0 < e) :
    Nonempty (Cycle G B m v e) := by
  have hu := h.unit hb
  obtain ⟨hn,hconn,x,p,hp,hi,hx,hv⟩ := h
  obtain ⟨s₀,hs₀⟩ := hn
  let δ := e/4
  have hδ : 0 < δ := by unfold δ; linarith
  have hx' : ∀ s ∈ B, G.Legal B m v e s (x s) := by
    intro s hs
    exact ⟨(hx s hs).1,fun i b => ((hx s hs).2 i b).trans (add_le_add le_rfl he.le)⟩
  obtain ⟨M,hM⟩ := travel hb hx' ⟨_,hs₀⟩ (hconn e he) hδ
  obtain ⟨L,hL⟩ := exists_nat_gt ((M:ℝ)/δ)
  have hLδ := (div_lt_iff₀ hδ).mp hL
  have hL0 : 0 < L := by
    exact_mod_cast (div_nonneg (Nat.cast_nonneg M) hδ.le).trans_lt hL
  obtain ⟨c,hc,hR,hf⟩ := p.frequencies hδ
  let R := ∑ s, c s
  let W := fun i => ∑ t, (c t:ℝ)*G.total L t (stationary x) i
  have one (t : S) : G.Block B m v e (c t*(L+M))
      (fun i => (c t:ℝ)*G.total L t (stationary x) i) ((c t:ℝ)*(M+δ*L)) := by
    by_cases hct : c t = 0
    · simpa only [hct,Nat.cast_zero,zero_mul,Pi.zero_def] using
        (Block.zero (G := G) (B := B) (m := m) (v := v) (e := e) (x s₀))
    · exact (hM L t (hp t (hc t hct))).repeat (x s₀) (c t)
  have hall : G.Block B m v e (R*(L+M)) W (R*(M+δ*L)) := by
    have hh := Block.sum (G := G) (B := B) (m := m) (v := v) (e := e)
      (x s₀) univ (fun t => c t*(L+M)) (fun t i => (c t:ℝ)*G.total L t (stationary x) i)
      (fun t => (c t:ℝ)*(M+δ*L)) (fun t _ => one t)
    unfold R
    rw [sum_mul,Nat.cast_sum,sum_mul]
    exact hh
  have hn' : 0 < R*(L+M) := Nat.mul_pos hR (by omega)
  refine Cycle.of_block hb hn' (hall.recenter ?_) (x s₀)
  intro i
  have hfr := hf (fun t => G.total L t (stationary x) i) L (Nat.cast_nonneg _)
    (fun t => G.total_range hb _ _ _ _)
  rw [hi.total hv] at hfr
  change |W i - R * ((L:ℝ)*v i)| ≤ R * δ * (L:ℝ) at hfr
  have herr : |W i - ((R*(L+M):ℕ):ℝ) * v i| ≤ R*δ*(L:ℝ) + R*(M:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_add]
    obtain ⟨hl,hh⟩ := abs_le.mp hfr
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) M)
    have hv0 := mul_nonneg h0 (hu i).1
    have hv1 := mul_le_of_le_one_right h0 (hu i).2
    rw [abs_le]
    constructor <;> linarith
  have hl : δ*(L:ℝ) + M + (M+δ*L) ≤ ((L:ℝ)+M)*e := by
    unfold δ at *
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) he.le]
  apply (add_le_add herr le_rfl).trans
  rw [Nat.cast_mul,Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) R)]

/-- A live witness supplies an actual uniform strategy family on its
states, including responses to all unilateral history-dependent moves. -/
theorem Live.implement (h : G.Live B m v) (hb : G.Normal) (hl : G.LowerStep m)
    (hp : G.UpperPunishment m) (ε : ℝ) (hε : 0 < ε) :
    ∃ (σ : Behavior S A) (D : ℝ), 0 ≤ D ∧ ∀ s ∈ B, G.Bounds σ s v ε D := by
  have he : 0 < ε/3 := by linarith
  obtain ⟨F⟩ := h.cycle hb he
  simpa only [show 3*(ε/3) = ε by ring] using F.implement hb he (h.unit hb) hl hp

end SG.Game
end
end

/-! ## GameTheory.General.Glue -/
section
/-! Reduce the game by declaring a group of states terminal. Replace the
reduced play at its first entry to that group by a live continuation in
the original game. The history before the entry is discarded there. -/
noncomputable section
open Function Set
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]

def untilHit (B : Set S) (τ : Behavior S A) (σ : Behavior S A) : Behavior S A
  | [],s => if s ∈ B then τ [] s else σ [] s
  | (s,a)::h,t => if s ∈ B then τ ((s,a)::h) t else untilHit B τ (after σ s a) h t

theorem until_here {B : Set S} (τ σ : Behavior S A) {s : S} (hs : s ∈ B) :
    untilHit B τ σ [] s = τ [] s ∧
    ∀ a, after (untilHit B τ σ) s a = after τ s a := by
  refine ⟨by simp [untilHit,hs],fun a => ?_⟩
  funext h t
  simp only [after,untilHit,if_pos hs]

theorem until_out {B : Set S} (τ σ : Behavior S A) {s : S} (hs : s ∉ B) :
    untilHit B τ σ [] s = σ [] s ∧
    ∀ a, after (untilHit B τ σ) s a = untilHit B τ (after σ s a) := by
  refine ⟨by simp [untilHit,hs],fun a => ?_⟩
  funext h t
  simp only [after,untilHit,if_neg hs]

namespace Game
variable [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def freeze (B : Set S) (y : S → I → ℝ) : Game S A where
  r s a := if s ∈ B then y s else G.r s a
  q s a := if s ∈ B then Law.dirac s else G.q s a

variable {B T : Set S} {y : S → I → ℝ} {s : S}

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem freeze_in (hs : s ∈ B) : (G.freeze B y).Terminal s (y s) :=
  fun a => by simp [freeze,hs]

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem freeze_out (hs : s ∉ B) (a : Joint A) :
    (G.freeze B y).r s a = G.r s a ∧ (G.freeze B y).q s a = G.q s a := by
  simp [freeze,hs]

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem freeze_normal (hb : G.Normal) (hy : ∀ t ∈ B, ∀ i, y t i ∈ Icc (0:ℝ) 1) :
    (G.freeze B y).Normal := by
  intro t a i
  by_cases ht : t ∈ B
  · rw [(G.freeze_in ht a).2 i]
    exact hy t ht i
  · rw [(G.freeze_out ht a).1]
    exact hb t a i

def AbsorbingOn (T : Set S) : Prop := ∀ s ∈ T, ∃ v, G.Terminal s v

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem freeze_absorbing (h : G.AbsorbingOn T) (B : Set S) (y : S → I → ℝ) :
    (G.freeze B y).AbsorbingOn (T ∪ B) := by
  intro s hs
  by_cases hs' : s ∈ B
  · exact ⟨y s,G.freeze_in hs'⟩
  obtain ⟨v,hv⟩ := h s (hs.resolve_right hs')
  refine ⟨v,fun a => ?_⟩
  rw [(G.freeze_out hs' a).1,(G.freeze_out hs' a).2]
  exact hv a

variable {τ : Behavior S A} {e D : ℝ}

theorem splice (he : 0 ≤ e) (hD : 0 ≤ D)
    (h : ∀ t ∈ B, G.Bounds τ t (y t) e D) (k : ℕ) (s : S) (σ : Behavior S A) (i : I) :
    |G.total k s (untilHit B τ σ) i - (G.freeze B y).total k s σ i| ≤ k * e + D ∧
    ∀ π : Reply S A i,
      G.total k s (deviate (untilHit B τ σ) i π) i ≤
        (G.freeze B y).total k s (deviate σ i π) i + (k * e + D) := by
  induction k generalizing s σ with
  | zero => simp [hD]
  | succ k ih =>
    by_cases hs : s ∈ B
    · have h₀ : G.total (k+1) s (untilHit B τ σ) i = G.total (k+1) s τ i := by
        simp only [total_step,(until_here τ σ hs).1,(until_here τ σ hs).2]
      have h₁ (π : Reply S A i) : G.total (k+1) s (deviate (untilHit B τ σ) i π) i =
          G.total (k+1) s (deviate τ i π) i := by
        simp only [total_step,after_deviate,(until_here τ σ hs).2]
        simp only [deviate,(until_here τ σ hs).1]
      obtain ⟨hl,hu,hd⟩ := h s hs (k+1) i
      simp only [h₀,h₁,terminal_total _ (G.freeze_in hs),abs_le]
      exact ⟨⟨by linarith,by linarith⟩,fun π => by linarith [hd π]⟩
    · have he' : k * e + D ≤ ((k+1:ℕ):ℝ) * e + D := by rw [Nat.cast_succ]; linarith
      constructor
      · simp only [total_step,(until_out τ σ hs).1,(until_out τ σ hs).2,
          fun a => (G.freeze_out (y := y) hs a).1,fun a => (G.freeze_out (y := y) hs a).2,
          ← Law.sub,add_sub_add_left_eq_sub]
        apply le_trans _ he'
        exact Law.abs_le _ fun a _ => Law.abs_le _ fun t _ => (ih t (after σ s a)).1
      · intro π
        simp only [total_step,after_deviate,(until_out τ σ hs).2,
          fun a => (G.freeze_out (y := y) hs a).1,fun a => (G.freeze_out (y := y) hs a).2]
        rw [show (deviate (untilHit B τ σ) i π) [] s = (deviate σ i π) [] s by
          simp only [deviate,(until_out τ σ hs).1]]
        rw [← sub_le_iff_le_add',← Law.sub]
        apply le_trans _ he'
        apply Law.upper
        intro a
        rw [add_sub_add_left_eq_sub,← Law.sub]
        exact Law.upper _ fun t =>
          sub_le_iff_le_add'.mpr ((ih t (after σ s a)).2 (tailReply π s a))

theorem uniform_splice (h : (G.freeze B y).HasUniform)
    (hB : ∀ e : ℝ, 0 < e → ∃ (τ : Behavior S A) (D : ℝ), 0 ≤ D ∧
      ∀ s ∈ B, G.Bounds τ s (y s) e D) : G.HasUniform := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,fun ε hε => ?_⟩
  have he : 0 < ε/3 := by linarith
  obtain ⟨τ,D,hD,hτ⟩ := hB _ he
  obtain ⟨σ,K,hσ⟩ := hg _ he
  obtain ⟨N,hN⟩ := exists_nat_gt (D/(ε/3))
  refine ⟨untilHit B τ σ,K+N+1,fun k hk s i => ?_⟩
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hNk : (N:ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
  have hsmall := (div_lt_iff₀ he).mp (hN.trans_le hNk)
  have hdiv : ((k:ℝ)*(ε/3)+D) / k ≤ 2*(ε/3) := (div_le_iff₀ hk0).mpr (by linarith)
  obtain ⟨h₁,h₂⟩ := G.splice he.le hD hτ k s σ i
  obtain ⟨h₃,h₄⟩ := hσ k (by omega) s i
  constructor
  · apply le_trans (abs_sub_le _ ((G.freeze B y).gamma k s σ i) _)
    have hh := (div_le_div_of_nonneg_right h₁ hk0.le).trans hdiv
    rw [← abs_of_pos hk0,← abs_div,sub_div] at hh
    unfold gamma at *
    linarith
  · intro π
    have hh := div_le_div_of_nonneg_right (h₂ π) hk0.le
    rw [add_div] at hh
    specialize h₄ π
    unfold gamma at *
    linarith

end Game
end SG
end
end

/-! ## GameTheory.General.Implementation -/
section
/-! The implementation theorem of the multistate paper. The hypotheses
are explicit. This file proves the implication from the alternative and
upper punishments to uniform equilibrium, including induction on the
number of live states and rescaling of rewards. -/
noncomputable section
open Set
open scoped Classical
namespace SG.Game

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def Alternative (T : Set S) (m : S → I → ℝ) : Prop :=
  G.StaysSome T m ∨ G.Exits T m

/-- This predicate has no equilibrium hypothesis. It separates the
structural assertions to be proved about normalized games. -/
def LocalData (T : Set S) : Prop :=
  ∃ m : S → I → ℝ, Within m ∧ G.Terminals T m ∧ G.LowerStep m ∧
    G.UpperPunishment m ∧ G.Alternative T m

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem fewer_live {T B : Set S} (hne : B.Nonempty) (hB : B ⊆ Tᶜ) :
    (T ∪ B)ᶜ.ncard < Tᶜ.ncard := by
  refine ncard_lt_ncard ?_ (Set.toFinite _)
  apply (ssubset_iff_of_subset (compl_subset_compl.mpr (subset_union_left : T ⊆ T ∪ B))).mpr
  obtain ⟨s,hs⟩ := hne
  exact ⟨s,hB hs,fun hn => hn (Or.inr hs)⟩

theorem normalization :
    ∃ (G' : Game S A) (a b : ℝ), 0 < a ∧ G'.q = G.q ∧
      (∀ s x i, G'.r s x i = b + a * G.r s x i) ∧
      ∀ s x i, G'.r s x i ∈ Icc (1/4:ℝ) (3/4) := by
  obtain ⟨M,hM,h⟩ := finite_bound (fun z : S × Joint A × I => |G.r z.1 z.2.1 z.2.2|)
  have hc : 0 < 4*(M+1) := by linarith
  let a := 1/(4*(M+1))
  have ha : 0 < a := div_pos one_pos hc
  refine ⟨⟨fun s x i => 1/2+a*G.r s x i,G.q⟩,a,1/2,ha,rfl,fun _ _ _ => rfl,?_⟩
  intro s x i
  have hr : |G.r s x i| ≤ M := h (s,x,i)
  have ham : a * M ≤ 1/4 := by
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ hc]
    linarith
  change (1/2+a*G.r s x i:ℝ) ∈ _
  constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp hr).1 ha.le,
    mul_le_mul_of_nonneg_left (abs_le.mp hr).2 ha.le]

variable [Nonempty I]

theorem uniform_normal_of_data (G : Game S A)
    (data : ∀ H : Game S A, H.Normal → ∀ T, H.AbsorbingOn T → H.LocalData T)
    (hb : G.Normal) (T : Set S) (ht : G.AbsorbingOn T) : G.HasUniform := by
  obtain ⟨m,hm,hT,hl,hp,h⟩ := data G hb T ht
  rcases h with ⟨B,hB,v,hv⟩|h
  · have hred := uniform_normal_of_data (G.freeze B (fun _ => v)) data
      (G.freeze_normal hb (fun _ _ => hv.unit hb)) (T ∪ B)
      (G.freeze_absorbing ht B (fun _ => v))
    exact G.uniform_splice hred (hv.implement hb hl hp)
  · exact G.uniform_of_exits hb hm hT hp h
termination_by Tᶜ.ncard
decreasing_by exact fewer_live hv.1 hB

theorem uniform_of_data
    (data : ∀ H : Game S A, H.Normal → ∀ T, H.AbsorbingOn T → H.LocalData T) :
    G.HasUniform := by
  obtain ⟨H,a,b,ha,hq,hr,hb⟩ := G.normalization
  apply G.of_affine H a b ha hq hr
  have hh : H.Normal := by
    intro s x i
    constructor <;> linarith [(hb s x i).1,(hb s x i).2]
  exact H.uniform_normal_of_data data hh ∅ (fun _ hs => hs.elim)

end SG.Game
end
end

/-! ## GameTheory.Punishment.Polynomial -/
section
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
end
end

/-! ## GameTheory.Punishment.Dyadic -/
section
/-! An elementary replacement for curve selection in the particular
positive polynomial ratios needed here. Sort finitely many integer
sequences on one subsequence, then take the differences of two dyadic
orders. Terms of strictly higher order along the resulting power curve
are negligible already at a sufficiently late sample. -/
noncomputable section
open Finset Filter Set Topology
open scoped Classical
namespace SG.Dyadic

theorem natural_subseq (f : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (StrictMono (f ∘ φ) ∨ ∀ n, f (φ n) = f (φ 0)) := by
  by_cases h : Tendsto f atTop atTop
  · obtain ⟨φ,hφ,hf⟩ := strictMono_subseq_of_tendsto_atTop h
    exact ⟨φ,hφ,Or.inl hf⟩
  have hf : ∃ y, ∃ᶠ n in atTop, f n = y := by
    by_contra hn
    apply h
    apply tendsto_atTop.mpr
    intro N
    have he : ∀ᶠ n in atTop, ∀ y ∈ Finset.range N, f n ≠ y :=
      (eventually_all_finite (Finset.range N).finite_toSet).mpr
        (fun y _ => not_frequently.mp (fun hy => hn ⟨y,hy⟩))
    exact he.mono fun n hh => le_of_not_gt (fun hs => hh _ (mem_range.mpr hs) rfl)
  obtain ⟨y,hy⟩ := hf
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop hy
  exact ⟨φ,hφ,Or.inr (fun n => (hf n).trans (hf 0).symm)⟩

theorem finite_subseq {B : Type} [Fintype B] (f : B → ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ b, StrictMono (f b ∘ φ) ∨ ∀ n, f b (φ n) = f b (φ 0) := by
  suffices ∀ F : Finset B, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ b ∈ F, StrictMono (f b ∘ φ) ∨ ∀ n, f b (φ n) = f b (φ 0) by
    obtain ⟨φ,hφ,h⟩ := this univ
    exact ⟨φ,hφ,fun b => h b (mem_univ _)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert b F _ ih =>
    obtain ⟨φ,hφ,h⟩ := ih
    obtain ⟨ψ,hψ,hb⟩ := natural_subseq (f b ∘ φ)
    refine ⟨φ ∘ ψ,hφ.comp hψ,fun c hc => ?_⟩
    rcases mem_insert.mp hc with rfl|hc
    · exact hb
    rcases h c hc with hm|hm
    · exact Or.inl (hm.comp hψ)
    exact Or.inr (fun n => (hm (ψ n)).trans (hm (ψ 0)).symm)

def half : ℝ := 1/2
theorem hp : 0 < half := by unfold half; norm_num
theorem h1 : half < 1 := by unfold half; norm_num

theorem dyadic_exists {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ n : ℕ, x ≤ half ^ n ∧ (0 < x → half ^ (n+1) ≤ x) := by
  rcases hx.1.eq_or_lt with h|h
  · exact ⟨0,by rw [← h,pow_zero]; exact zero_le_one,fun hp => (hp.ne h).elim⟩
  have hh := exists_pow_lt_of_lt_one h h1
  have hn := Nat.find_spec hh
  cases e : Nat.find hh with
  | zero => rw [e,pow_zero] at hn; exact (hn.not_le hx.2).elim
  | succ n =>
    rw [e] at hn
    exact ⟨n,le_of_not_gt (Nat.find_min hh (by omega)),fun _ => hn.le⟩

variable {J : Type} [Fintype J]

theorem order_add (k d a : J → ℕ) :
    order (fun j => k j + d j) a = order k a + order d a := by
  simp only [order,add_mul,sum_add_distrib]

theorem order_twice (k a : J → ℕ) : order (fun j => 2 * k j) a = 2 * order k a := by
  simp only [order,mul_assoc,mul_sum]

theorem direction {B : Type} [Fintype B] (d : ℕ → J → ℕ) (a : B → J → ℕ)
    (j₀ : J) (h₀ : Tendsto (fun n => d n j₀) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (k : J → ℕ), StrictMono φ ∧ 2 ≤ k j₀ ∧
      ∀ b c, order k (a c) < order k (a b) →
        ∀ n, 0 < n → n + order (d (φ n)) (a c) ≤ order (d (φ n)) (a b) := by
  let f : J ⊕ (B × B) → ℕ → ℕ := Sum.elim (fun j n => d n j)
    (fun z n => order (d n) (a z.1) - order (d n) (a z.2))
  obtain ⟨φ,hφ,hf⟩ := finite_subseq f
  have hm (b) : f b (φ 0) ≤ f b (φ 1) := by
    rcases hf b with h|h
    · exact (h Nat.zero_lt_one).le
    · exact (h 1).symm.le
  let g := fun j => d (φ 1) j - d (φ 0) j
  have hg (j) : g j + d (φ 0) j = d (φ 1) j := Nat.sub_add_cancel (hm (.inl j))
  have hpos : 0 < g j₀ := by
    rcases hf (.inl j₀) with h|h
    · exact Nat.sub_pos_of_lt (h Nat.zero_lt_one)
    obtain ⟨n,hn⟩ := ((h₀.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop (d (φ 0) j₀))).exists
    exact (hn.ne (h n).symm).elim
  refine ⟨φ,fun j => 2*g j,hφ,by dsimp only; omega,fun b c hbc n hn => ?_⟩
  rw [order_twice,order_twice] at hbc
  have heq (x) : order g (a x) + order (d (φ 0)) (a x) = order (d (φ 1)) (a x) := by
    rw [← order_add,show (fun j => g j + d (φ 0) j) = d (φ 1) from funext hg]
  have h' : order (d (φ 0)) (a c) - order (d (φ 0)) (a b) ≤
      order (d (φ 1)) (a c) - order (d (φ 1)) (a b) := hm (.inr (c,b))
  have hh : f (.inr (b,c)) (φ 0) < f (.inr (b,c)) (φ 1) := by
    change order (d (φ 0)) (a b) - order (d (φ 0)) (a c) <
      order (d (φ 1)) (a b) - order (d (φ 1)) (a c)
    have := heq b
    have := heq c
    omega
  rcases hf (.inr (b,c)) with h|h
  · have hle : n ≤ order (d (φ n)) (a b) - order (d (φ n)) (a c) := h.id_le n
    omega
  · exact (hh.ne (h 1).symm).elim

theorem upper {w : J → ℝ} {d : J → ℕ} (hw : ∀ j, 0 ≤ w j) (h : ∀ j, w j ≤ half ^ d j)
    (a : J → ℕ) : monomial w a ≤ half ^ order d a := by
  unfold monomial order
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun j _ => pow_nonneg (hw j) _)
  intro j _
  rw [pow_mul]
  exact pow_le_pow_left₀ (hw _) (h j) _

theorem lower {w : J → ℝ} {d : J → ℕ} (hw : ∀ j, 0 ≤ w j)
    (h : ∀ j, 0 < w j → half ^ (d j+1) ≤ w j) (a : J → ℕ) (ha : 0 < monomial w a) :
    half ^ order d a * half ^ (∑ j, a j) ≤ monomial w a := by
  unfold monomial order
  rw [← pow_add,← sum_add_distrib,← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun j _ => pow_nonneg hp.le _)
  intro j _
  rw [← Nat.succ_mul,pow_mul]
  rcases (hw j).eq_or_lt with he|he
  · by_cases he' : a j = 0
    · simp [he']
    · have hh : monomial w a = 0 := prod_eq_zero (mem_univ j) (by rw [← he,zero_pow he'])
      exact (ha.ne' hh).elim
  · exact pow_le_pow_left₀ (pow_nonneg hp.le _) (h j he) _

end SG.Dyadic
end
end

/-! ## GameTheory.Punishment.Ray -/
section
/-! For a fixed power curve, cancel the smallest power of t occurring
with positive coefficient. The normalized average is Lipschitz up to
zero and stays close to the original ratio if the higher order terms
had small weight. -/
noncomputable section
open Finset Set
open scoped Classical
namespace SG.Bundle

theorem pow_diff {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |t^n-u^n| ≤ n*|t-u| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ,show t^n*t-u^n*u =
      t^n*(t-u)+(t^n-u^n)*u by ring,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ht.1 _),abs_of_nonneg hu.1]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ ht.1 ht.2)) ((mul_le_of_le_one_right (abs_nonneg _) hu.2).trans ih)

variable {J : Type} [Fintype J] (P : Bundle J) (w : J → ℝ) (k : J → ℕ)

def Lead (b : P.T) : Prop := 0 < P.term w b ∧
  ∀ a, 0 < P.term w a → order k (P.powers b) ≤ order k (P.powers a)

def Light (e : ℝ) : Prop :=
  ∀ a b, order k (P.powers b) < order k (P.powers a) → 0 < P.term w b →
    P.term w a ≤ e * P.term w b

theorem lead (hm : 0 < P.mass w) : ∃ b, P.Lead w k b := by
  have hn : (univ.filter fun a => 0 < P.term w a).Nonempty := by
    by_contra hn
    have hh (a) : P.term w a ≤ 0 :=
      le_of_not_gt (fun h => hn ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    exact hm.not_le (sum_nonpos (fun a _ => hh a))
  obtain ⟨b,hb,h⟩ := Finset.exists_min_image _ (fun a => order k (P.powers a)) hn
  exact ⟨b,(mem_filter.mp hb).2,fun a ha => h a (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩

def degree (b a : P.T) := order k (P.powers a) - order k (P.powers b)

def scaled (b : P.T) (t : ℝ) (a : P.T) := P.term w a * t^(P.degree k b a)

theorem scaled_nn (hw : ∀ j, 0 ≤ w j) (b : P.T) {t : ℝ} (ht : 0 ≤ t) (a : P.T) :
    0 ≤ P.scaled w k b t a :=
  mul_nonneg (P.term_nn w hw a) (pow_nonneg ht _)

theorem scaled_mass (hw : ∀ j, 0 ≤ w j) (b : P.T) {t : ℝ} (ht : 0 ≤ t) :
    P.term w b ≤ ∑ a, P.scaled w k b t a := by
  have eq : P.scaled w k b t b = P.term w b := by simp [scaled,degree]
  exact eq.symm.trans_le (single_le_sum (fun a _ => P.scaled_nn w k hw b ht a) (mem_univ b))

theorem term_scaled (hw : ∀ j, 0 ≤ w j) {b : P.T} (h : P.Lead w k b) (t : ℝ) (a : P.T) :
    P.term (ray w k t) a = t ^ (order k (P.powers b)) * P.scaled w k b t a := by
  have h₁ : P.term (ray w k t) a = P.term w a * t ^ order k (P.powers a) := by
    rw [term,monomial_ray,← mul_assoc]; rfl
  rw [h₁,scaled,degree]
  rcases (P.term_nn w hw a).eq_or_lt with ha|ha
  · rw [← ha,zero_mul,zero_mul,mul_zero]
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (h.2 a ha)]

theorem ray_mass (hw : ∀ j, 0 ≤ w j) {b : P.T} (h : P.Lead w k b)
    {t : ℝ} (ht : 0 < t) : 0 < P.mass (ray w k t) := by
  unfold mass
  simp only [P.term_scaled w k hw h,← mul_sum]
  exact mul_pos (pow_pos ht _) (h.1.trans_le (P.scaled_mass w k hw b ht.le))

theorem ray_unit (hw : ∀ j, 0 ≤ w j) {b : P.T} (h : P.Lead w k b)
    {t : ℝ} (ht : 0 < t) : P.ratio (ray w k t) ∈ Icc (0:ℝ) 1 :=
  P.ratio_unit _ (fun j => mul_nonneg (hw j) (pow_nonneg ht.le _))
    (P.ray_mass w k hw h ht)

theorem scaled_identity (hw : ∀ j, 0 ≤ w j) {b : P.T} (h : P.Lead w k b)
    {t : ℝ} (ht : 0 < t) :
    (∑ a, P.scaled w k b t a) * P.ratio (ray w k t) =
      ∑ a, P.scaled w k b t a * P.reward a := by
  apply mul_left_cancel₀ (pow_pos ht (order k (P.powers b))).ne'
  rw [← mul_assoc, mul_sum,mul_sum]
  simp only [← mul_assoc,← P.term_scaled w k hw h]
  exact mul_div_cancel₀ _ (P.ray_mass w k hw h ht).ne'

theorem scaled_diff (hw : ∀ j, 0 ≤ w j) {b : P.T} (h : P.Lead w k b)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (∑ a, P.scaled w k b t a) * |P.ratio (ray w k t) - P.ratio (ray w k u)| ≤
      ∑ a, |P.scaled w k b t a - P.scaled w k b u a| := by
  let X := P.scaled w k b t
  let Y := P.scaled w k b u
  let r := P.ratio (ray w k t)
  let s := P.ratio (ray w k u)
  have h₁ : (∑ a, X a) * r = ∑ a, X a * P.reward a := P.scaled_identity w k hw h ht
  have h₂ : (∑ a, Y a) * s = ∑ a, Y a * P.reward a := P.scaled_identity w k hw h hu
  have heq : (∑ a, X a) * (r-s) = ∑ a, (X a - Y a) * (P.reward a - s) := by
    simp only [mul_sub,sub_mul,sum_sub_distrib,← sum_mul]
    linarith
  have hn : 0 ≤ ∑ a, X a := sum_nonneg fun a _ => P.scaled_nn w k hw b ht.le a
  change (∑ a, X a) * |r-s| ≤ ∑ a, |X a - Y a|
  rw [← abs_of_nonneg hn,← abs_mul,heq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  obtain ⟨hl₁,hu₁⟩ := P.unit a
  have hs : s ∈ Icc (0:ℝ) 1 := P.ray_unit w k hw h hu
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hs.2],by linarith [hs.1]⟩)

theorem ray_lipschitz (hw : ∀ j, 0 ≤ w j) (hm : 0 < P.mass w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ u ∈ Ioc (0:ℝ) 1,
      |P.ratio (ray w k t) - P.ratio (ray w k u)| ≤ D*|t-u| := by
  obtain ⟨b,hb⟩ := P.lead w k hm
  let K := ∑ a, P.term w a * (P.degree k b a:ℝ)
  have hK : 0 ≤ K := sum_nonneg fun a _ => mul_nonneg (P.term_nn w hw a) (Nat.cast_nonneg _)
  refine ⟨K/P.term w b,div_nonneg hK hb.1.le,fun t ht u hu => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hb.1,mul_comm _ (P.term w b)]
  apply le_trans (mul_le_mul_of_nonneg_right (P.scaled_mass w k hw b ht.1.le) (abs_nonneg _))
  apply (P.scaled_diff w k hw hb ht.1 hu.1).trans
  unfold K
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  rw [scaled,scaled,← mul_sub,abs_mul,abs_of_nonneg (P.term_nn w hw a),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_diff (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hu) _) (P.term_nn w hw a)

theorem ray_close (hw : ∀ j, 0 ≤ w j) (hm : 0 < P.mass w) {e : ℝ} (he : 0 < e)
    (h : P.Light w k (e/(Fintype.card P.T+1))) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    |P.ratio w - P.ratio (ray w k t)| ≤ e := by
  obtain ⟨b,hb⟩ := P.lead w k hm
  have hr := P.scaled_diff w k hw hb one_pos ht.1
  have heq : ray w k 1 = w := by ext j; simp [ray]
  have heq' (a) : P.scaled w k b 1 a = P.term w a := by simp [scaled]
  simp only [heq,heq'] at hr
  let n := (Fintype.card P.T:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hsmall : 0 < e/(n+1) := div_pos he (by linarith)
  have hl (a) : |P.term w a - P.scaled w k b t a| ≤ e/(n+1)*P.term w b := by
    have hnn := P.term_nn w hw a
    have hle : P.scaled w k b t a ≤ P.term w a :=
      mul_le_of_le_one_right hnn (pow_le_one₀ ht.1.le ht.2)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    by_cases hlt : order k (P.powers b) < order k (P.powers a)
    · exact (sub_le_self _ (P.scaled_nn w k hw b ht.1.le a)).trans (h _ _ hlt hb.1)
    · simp only [scaled,degree,Nat.sub_eq_zero_of_le (le_of_not_gt hlt),pow_zero,mul_one,sub_self]
      exact mul_nonneg hsmall.le hb.1.le
  apply le_of_mul_le_mul_left _ hm
  apply hr.trans
  apply (sum_le_sum (s := univ) (fun a _ => hl a)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  have hle : n * (e/(n+1)) ≤ e := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < n+1)]
    linarith
  rw [mul_comm (P.mass w)]
  exact mul_le_mul hle (single_le_sum (fun a _ => P.term_nn w hw a) (mem_univ b)) hb.1.le he.le

end SG.Bundle
end
end

/-! ## GameTheory.Punishment.Approach -/
section
/-! A single power curve controls finitely many ratios simultaneously.
The base point can be taken arbitrarily late in a given sequence. The
distinguished parameter tends to zero and has exponent at least two. -/
noncomputable section
open Finset Set Filter Topology
open scoped Classical
namespace SG.Dyadic
variable {J B : Type} [Fintype J] [Fintype B]

theorem negligible (P : Bundle J) (w : ℕ → J → ℝ) (d : ℕ → J → ℕ)
    (hw : ∀ n j, 0 ≤ w n j) (hd : ∀ n j, w n j ≤ half ^ d n j)
    (hl : ∀ n j, 0 < w n j → half ^ (d n j + 1) ≤ w n j)
    (a b : P.T)
    (h : ∀ n, 0 < n → n + order (d n) (P.powers b) ≤ order (d n) (P.powers a))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 0 < P.term (w n) b → P.term (w n) a ≤ δ * P.term (w n) b := by
  have hbc := P.nn b
  rcases hbc.eq_or_lt with hz|hb
  · exact Eventually.of_forall fun n h => (h.ne' (by rw [Bundle.term,← hz,zero_mul])).elim
  have small : Tendsto (fun n : ℕ => P.coeff a * half^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le h1).const_mul (P.coeff a)
  have hp' := mul_pos (mul_pos hδ hb) (pow_pos hp (∑ j, P.powers b j))
  filter_upwards [small.eventually (gt_mem_nhds hp'),eventually_gt_atTop 0] with n hn hn' hpos
  have hb' : 0 < monomial (w n) (P.powers b) := pos_of_mul_pos_right hpos hb.le
  have ha := upper (hw n) (hd n) (P.powers a)
  have h₁ := ha.trans (pow_le_pow_of_le_one hp.le h1.le (h n hn'))
  have h₂ := lower (hw n) (hl n) (P.powers b) hb'
  unfold Bundle.term
  apply (mul_le_mul_of_nonneg_left h₁ (P.nn a)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hb.le) hδ.le)
  rw [pow_add]
  change P.coeff a * half ^ n < _ at hn
  linarith [mul_le_mul_of_nonneg_right hn.le (pow_nonneg hp.le (order (d n) (P.powers b)))]

omit [Fintype J] in
theorem scales (w : ℕ → J → ℝ) (hw : ∀ n j, w n j ∈ Icc (0:ℝ) 1) (j₀ : J)
    (h₀ : Tendsto (fun n => w n j₀) atTop (𝓝 0)) (hp₀ : ∀ n, 0 < w n j₀) :
    ∃ d : ℕ → J → ℕ, (∀ n j, w n j ≤ half ^ d n j) ∧
      (∀ n j, 0 < w n j → half ^ (d n j + 1) ≤ w n j) ∧
      Tendsto (fun n => d n j₀) atTop atTop := by
  choose d h₁ h₂ using fun n j => dyadic_exists (hw n j)
  refine ⟨d,h₁,h₂,tendsto_atTop.mpr fun N => ?_⟩
  filter_upwards [h₀.eventually (gt_mem_nhds (pow_pos hp N))] with n hn
  apply le_of_not_gt
  intro h
  exact hn.not_le ((pow_le_pow_of_le_one hp.le h1.le
    (show d n j₀ + 1 ≤ N from h)).trans (h₂ n j₀ (hp₀ n)))

theorem approach (P : B → Bundle J) (w : ℕ → J → ℝ)
    (hw : ∀ n j, w n j ∈ Icc (0:ℝ) 1) (j₀ : J)
    (h₀ : Tendsto (fun n => w n j₀) atTop (𝓝 0)) (hp₀ : ∀ n, 0 < w n j₀)
    (hm : ∀ n b, 0 < (P b).mass (w n)) {e : ℝ} (he : 0 < e) (N : ℕ) :
    ∃ (n : ℕ) (k : J → ℕ), N ≤ n ∧ 2 ≤ k j₀ ∧
      ∀ b, ∀ t ∈ Ioc (0:ℝ) 1,
        |(P b).ratio (w n) - (P b).ratio (ray (w n) k t)| ≤ e := by
  obtain ⟨d,hd,hl,ht⟩ := scales w hw j₀ h₀ hp₀
  let T := (b : B) × (P b).T
  let A : T → J → ℕ := fun t => (P t.1).powers t.2
  obtain ⟨φ,k,hφ,hk,h⟩ := direction d A j₀ ht
  have hall : ∀ᶠ n in atTop, ∀ b, (P b).Light (w (φ n)) k
      (e/(Fintype.card (P b).T + 1)) := by
    apply eventually_all.mpr
    intro b
    unfold Bundle.Light
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro c
    by_cases hc : order k ((P b).powers c) < order k ((P b).powers a)
    · have hh := negligible (P b) (w ∘ φ) (d ∘ φ) (fun n j => (hw (φ n) j).1)
        (fun n => hd (φ n)) (fun n => hl (φ n)) a c (h ⟨b,a⟩ ⟨b,c⟩ hc)
        (show 0 < e/(Fintype.card (P b).T+1) by positivity)
      exact hh.mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ h' => (hc h').elim
  obtain ⟨n,hn,hn'⟩ := (hall.and (hφ.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
  exact ⟨φ n,k,hn',hk,fun b _ ht =>
    (P b).ray_close _ _ (fun j => (hw _ j).1) (hm _ _) he (hn b) ht⟩

end SG.Dyadic
end
end

/-! ## GameTheory.Punishment.Eliminate -/
section
/-! Elimination for a finite chain with a positive terminal weight at
each state. All the resulting weights are nonnegative polynomials in
the original parameters. The same formula handles exact equations and
supersolutions. -/
noncomputable section
open Finset
open scoped Classical
namespace SG

structure Chain (S J : Type) where
  final : S → Bundle J
  rate : S → S → Bundle J

namespace Chain
variable {S J : Type} [Fintype S] [Fintype J] (Q : Chain S J) (w : J → ℝ)

def residual (v : S → ℝ) (s : S) :=
  (Q.final s).mass w * v s - (Q.final s).paid w +
    ∑ t, (Q.rate s t).mass w * (v s - v t)

def pivot (j : S) := (Q.final j).plus
  (Bundle.total fun t => if t = j then Bundle.zero J else Q.rate j t)

def eliminate (j : S) : Chain S J where
  final s := ((Q.pivot j).times (Q.final s)).plus ((Q.rate s j).times (Q.final j))
  rate s t := if t = j then Bundle.zero J else
    ((Q.pivot j).times (Q.rate s t)).plus ((Q.rate s j).times (Q.rate j t))

theorem pivot_mass (j : S) :
    (Q.pivot j).mass w = (Q.final j).mass w + ∑ t ∈ univ.erase j, (Q.rate j t).mass w := by
  simp only [pivot,Bundle.plus_mass,Bundle.total_mass]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ j)]
  simp only [ite_true,Bundle.zero_mass,zero_add]
  apply sum_congr rfl
  intro t ht
  rw [if_neg (mem_erase.mp ht).1]

theorem pivot_pos (hw : ∀ j, 0 ≤ w j) (hP : ∀ s, 0 < (Q.final s).mass w)
    (j : S) : 0 < (Q.pivot j).mass w := by
  rw [pivot_mass]
  exact add_pos_of_pos_of_nonneg (hP _) (sum_nonneg fun t _ => (Q.rate _ _).mass_nn w hw)

theorem eliminate_pos (hw : ∀ j, 0 ≤ w j) (hP : ∀ s, 0 < (Q.final s).mass w)
    (j s : S) : 0 < ((Q.eliminate j).final s).mass w := by
  simp only [eliminate,Bundle.plus_mass,Bundle.times_mass]
  exact add_pos_of_pos_of_nonneg (mul_pos (Q.pivot_pos w hw hP _) (hP _))
    (mul_nonneg ((Q.rate _ _).mass_nn w hw) (hP _).le)

theorem eliminate_residual (j : S) (v : S → ℝ) (s : S) :
    (Q.eliminate j).residual w v s =
      (Q.pivot j).mass w * Q.residual w v s + (Q.rate s j).mass w * Q.residual w v j := by
  let P := (Q.pivot j).mass w
  let a := fun t => (Q.rate s t).mass w
  let b := fun t => (Q.rate j t).mass w
  have h : ∑ t, ((Q.eliminate j).rate s t).mass w * (v s - v t) =
      P * (∑ t ∈ univ.erase j, a t * (v s - v t)) +
      a j * (∑ t ∈ univ.erase j, b t * (v j - v t)) +
      a j * (v s - v j) * ∑ t ∈ univ.erase j, b t := by
    rw [← add_sum_erase _ _ (mem_univ j)]
    have hzero : ((Q.eliminate j).rate s j).mass w = 0 := by simp [eliminate]
    rw [hzero,zero_mul,zero_add,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    simp only [eliminate,if_neg (mem_erase.mp ht).1,Bundle.plus_mass,Bundle.times_mass,P,a,b]
    ring
  have hs : Q.residual w v s = (Q.final s).mass w * v s - (Q.final s).paid w +
      (a j * (v s - v j) + ∑ t ∈ univ.erase j, a t * (v s - v t)) := by
    unfold residual
    rw [← add_sum_erase _ _ (mem_univ j)]
  have hj : Q.residual w v j = (Q.final j).mass w * v j - (Q.final j).paid w +
      ∑ t ∈ univ.erase j, b t * (v j - v t) := by
    unfold residual
    rw [← add_sum_erase _ _ (mem_univ j),sub_self,mul_zero,zero_add]
  rw [hs,hj,residual,h]
  simp only [eliminate,Bundle.plus_mass,Bundle.times_mass,Bundle.plus_paid,Bundle.times_paid,
    P,a,b,pivot_mass]
  ring

/-- Eliminate every column in a specified finite set. The resulting
chain works simultaneously at all choices of parameters. -/
theorem reduce (D : Finset S) :
    ∃ H : Chain S J, (∀ s, ∀ t ∈ D, ∀ w, (H.rate s t).mass w = 0) ∧
      ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ s, 0 < (Q.final s).mass w) →
        (∀ s, 0 < (H.final s).mass w) ∧
        ∀ v : S → ℝ, ((∀ s, 0 ≤ Q.residual w v s) → ∀ s, 0 ≤ H.residual w v s) ∧
          ((∀ s, Q.residual w v s = 0) → ∀ s, H.residual w v s = 0) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨Q,fun _ _ ht => by simp at ht,
      fun _ _ h => ⟨h,fun _ => ⟨id,id⟩⟩⟩
  | @insert j D _ ih =>
    obtain ⟨H,h₀,hH⟩ := ih
    refine ⟨H.eliminate j,?_,fun w hw hP => ?_⟩
    · intro s t ht w
      by_cases h : t = j
      · simp [eliminate,h]
      have hD := (mem_insert.mp ht).resolve_left h
      simp only [eliminate,if_neg h,Bundle.plus_mass,Bundle.times_mass,
        h₀ s t hD w,h₀ j t hD w,mul_zero,add_zero]
    obtain ⟨hf,hr⟩ := hH w hw hP
    refine ⟨H.eliminate_pos w hw hf j,fun v => ⟨fun h s => ?_,fun h s => ?_⟩⟩
    · rw [eliminate_residual]
      exact add_nonneg (mul_nonneg (H.pivot_pos w hw hf j).le ((hr v).1 h s))
        (mul_nonneg ((H.rate s j).mass_nn w hw) ((hr v).1 h j))
    · rw [eliminate_residual,(hr v).2 h s,(hr v).2 h j,mul_zero,mul_zero,add_zero]

theorem formula :
    ∃ P : S → Bundle J, ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ s, 0 < (Q.final s).mass w) →
      (∀ s, 0 < (P s).mass w) ∧
      ∀ v : S → ℝ, ((∀ s, 0 ≤ Q.residual w v s) → ∀ s, (P s).ratio w ≤ v s) ∧
        ((∀ s, Q.residual w v s = 0) → ∀ s, (P s).ratio w = v s) := by
  obtain ⟨H,h₀,hH⟩ := Q.reduce univ
  refine ⟨H.final,fun w hw hP => ?_⟩
  obtain ⟨hp,hr⟩ := hH w hw hP
  have h (v : S → ℝ) (s : S) : H.residual w v s =
      (H.final s).mass w * v s - (H.final s).paid w := by
    simp only [residual,fun t => h₀ s t (mem_univ t) w,zero_mul,sum_const_zero,add_zero]
  refine ⟨hp,fun v => ⟨fun hv s => ?_,fun hv s => ?_⟩⟩
  · apply (div_le_iff₀ (hp s)).mpr
    linarith [h v s,(hr v).1 hv s]
  · apply (div_eq_iff (hp s).ne').mpr
    linarith [h v s,(hr v).2 hv s]

end Chain
end SG
end
end

/-! ## FixedPointTheorems.cubical_sperner_prep -/
section
open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat' _ i) j).1 ≤ (I (Fin.ofNat' _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push_neg at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.coe_eq_castSucc, Fin.coeSucc_eq_succ, Fin.val_fin_le] at h3
  convert h3
  {
    simp only [Fin.ofNat'_eq_cast, Fin.coe_eq_castSucc]
  }
  {
    have h4 : i1.succ.1 = i1 + 1 := by { rfl }
    ext
    rw [h4, Fin.ofNat'_eq_cast]
    symm
    apply Fin.val_cast_of_lt $ Nat.add_lt_add_right i1.2 1
  }
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := Nat.zero_lt_succ m
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right, Fin.is_lt]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    exact Nat.ne_of_lt hlt
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    exact ne_of_not_le hlt
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat' _ a.1)
    have h2 : a.1 = (Fin.ofNat' (n1 + 1) a.1) := by {
      rw [Fin.ofNat'_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      apply lt_of_le_of_ne
      exact Nat.le_of_not_lt hlt
      exact Fin.val_ne_of_ne (id (Ne.symm h))
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      apply Nat.sub_add_cancel
      exact Nat.one_le_of_lt h2
    }
    let a1f := Fin.ofNat' (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      rw [hn1]
      have h5 := a.2
      rw [←h3] at h5
      exact Nat.succ_lt_succ_iff.mp h5
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat'_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f.1 < j.1) := by
      rw [h6]
      omega






    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by {exact Nat.lt_add_right 1 h1}
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      exfalso
      apply h3
      exact Nat.lt_trans h1 h4
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      exact Nat.add_lt_add_right h1 1
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat'_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    exact False.elim $ Nat.not_succ_le_zero (↑k) h1
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      exact lt_of_lt_of_le hj (Nat.le_of_lt_succ hk)
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Fintype.card_congr (Equiv.ofBijective f h5)
    simp only [Fintype.card_fin] at h4
    omega



  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by {
    rw [←hij]
    simp only [lt_add_iff_pos_right, zero_lt_one]
  }
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    rw [←hij,←hn1] at h6
    exact Nat.succ_lt_succ_iff.mp h6
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte, Nat.add_left_cancel_iff]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat' _ (j2+1)) = I (Fin.ofNat' _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat'_eq_cast, Fin.val_zero, not_lt_zero', ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    rw [hn1] at h7
    exact Nat.add_lt_add_right h7 1
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat'_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat'_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    convert (h3 k1).2
    convert h6
    rw [hn1]
    simp only [Fin.ofNat'_eq_cast, Fin.natCast_eq_last]
    simp only [Fin.ofNat'_eq_cast, Fin.natCast_eq_last]
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat' _ j2) = I (Fin.ofNat' _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat' (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat'_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat'_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat'_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by {
      apply le_antisymm hj1
      exact Nat.le_of_not_lt h12
    }
    have h13 : Fin.ofNat' _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat'_eq_cast, Fin.natCast_eq_last]
      }
      rw [←hn1] at h16
      exact Nat.succ_inj.mp h16
    }
    have h14 : Fin.ofNat' _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat'_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat'_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat'_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by {
        rw [←hij]
        simp only [lt_add_iff_pos_right, zero_lt_one]
      }
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat' _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat'_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat' _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat'_eq_cast]
      rw [Fin.val_cast_of_lt]
      exact Nat.add_lt_add_right h4 1
    }
    simp only [Fin.ofNat'_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.mk.inj_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n :=  Nat.lt_of_sub_eq_succ (id (Eq.symm hn1))
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      exact Nat.ne_zero_of_lt scnpos
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    rw [h10] at c2pos
    exact Nat.not_succ_le_zero 0 c2pos
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_False, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    simp only [←hn1,←hi1] at h3
    exact Nat.succ_lt_succ_iff.mp h3
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        rcases h6.1.eq_or_lt with eq | lt
        · exact Or.inl eq.symm
        exact Or.inr (le_antisymm h6.2 (Fin.add_one_le_of_lt lt))




      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      rw [if_neg (Ne.symm hk4.1)]


    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by {
      intro g1 g2
      suffices g3 : c1 + c2 ≤ 1 + c2 by exact Nat.add_le_add_iff_right.mp g3
      rw [←g1, add_comm, Nat.le_iff_lt_add_one]
      simp only [lt_add_iff_pos_left]
      exact g2
    }
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  omega
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    have hx : (I 0 k1).val = (ins2 k1).val := congrArg Fin.val h11
    rw [h2 k1] at hx
    omega


  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  exact Nat.add_one_ne_zero n1
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    exact Nat.add_one_ne_zero n1
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero', ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  exact Nat.succ_inj.mp (Eq.symm h5)
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  exact Nat.add_one_ne_zero n1
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero', ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_setOf_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end

/-! ## FixedPointTheorems.cubical_sperner -/
section
open Classical



section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c≤m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_setOf_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat' _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_setOf_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat'_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat' _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_fintype
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_setOf_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by {
        rw [← hn1]
        exact Nat.le_add_right_of_le hc
      }
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      rw [← hn1]
      apply Nat.add_one_le_of_lt
      exact Nat.gt_of_not_le h3
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    rw [add_zero]
    exact Nat.eq_zero_of_not_pos h3
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    exact Ne.symm (Nat.ne_of_lt cpos)
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by {
    apply Nat.add_one_inj.mp
    rw [hj, hn1]
  }
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_setOf_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by {
    apply Nat.le_of_lt_add_one
    rw [hn1]
    exact j2.isLt
  }
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (by rw [hj2 i, Fin.natCast_eq_last])
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_setOf_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_False, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat' _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  simp only [Fin.natCast_eq_last]
  simp only [hj, ↓reduceIte, Fin.natCast_eq_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat' _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Fin.natCast_eq_last, Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by {
    have h2 := i.2
    rw [← hn1]
    exact Nat.add_lt_add_right h2 1
  }
  have h2 : i.1 < SC.n := Nat.lt_of_succ_lt h5
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat'_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := Nat.ne_of_lt h5
  simp only [h6, ↓reduceIte, Fin.ofNat'_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat' _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat'_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    apply Nat.lt_of_le_of_ne
    exact Nat.le_of_lt_succ h4
    exact fun a ↦ h3 (congrFun (congrArg HAdd.hAdd a) 1)
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat' _ n1)).2
      have h4 : n1 < SC.n := by {
        rw [← hn1]
        exact lt_add_one n1
      }
      simp only [Fin.ofNat'_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat' _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat' SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      rw [← hn1]
      exact Nat.lt_add_right 1 i.2
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.setOf_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      exact Nat.eq_zero_of_le_zero h2
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 := hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat' _ k)
        intro i
        rw [← Fin.natCast_eq_last]
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat' _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          rw [← h6, ← h6, ←h6, ← h6]
          exact h4 (Fin.ofNat' _ j.1)
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [Fin.natCast_eq_last, Fin.val_last, le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              apply Nat.lt_of_le_of_ne
              exact Nat.le_of_lt_succ h6
              exact fun a ↦ h5 (congrFun (congrArg HAdd.hAdd a) 1)
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat' _ j.1)
            have h8 : j = (Fin.ofNat' _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat'_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro I h3
      rwa [hcomp]
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_setOf_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      rwa [← hcomp, h4]
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := Nat.zero_lt_succ (2 * k1)
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}
end

/-! ## FixedPointTheorems.apply_cubical_sperner -/
section
open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := Nat.ne_of_lt' k.2
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', ne_eq, Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_setOf_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2, Fin.natCast_eq_last, Fin.val_last]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      exact Nat.ne_zero_of_lt ppos
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', div_add_div_same]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := Nat.zero_lt_succ p0
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := tendsto_one_div_add_atTop_nhds_zero_nat
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}
end

/-! ## GameTheory.Continuation -/
section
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
end
end

/-! ## GameTheory.Punishment.Discount -/
section
/-! Discounted upper values for independent rivals. The parameter l is
the weight of the current payoff. A family Y of allowed rival profiles
lets us handle both the min-max equation and the response to fixed
stationary rivals. No cooperation randomizer is allowed. -/
noncomputable section
open Set Function
open scoped Classical
namespace SG.Game

variable {I S X : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def step (i : I) (l : ℝ) (u : S → ℝ) (s : S) (x : Profile A) (b : A i) : ℝ :=
  (joint (update x i (Law.dirac b))).avg fun a =>
    l * G.r s a i + (1-l) * (G.q s a).avg u

theorem step_continuous (i : I) (l : ℝ) (u : S → ℝ) (s : S) (b : A i) :
    Continuous fun x => G.step i l u s x b := by
  apply Law.continuous_avg
  · exact continuous_joint.comp ((continuous_update i).comp (continuous_id.prodMk continuous_const))
  · exact fun _ => continuous_const

def AtValue (i : I) (l : ℝ) (Y : S → X → Profile A) (u : S → ℝ) (s : S) (z : ℝ) : Prop :=
  (∃ y : X, ∀ b, G.step i l u s (Y s y) b ≤ z) ∧
    ∀ y : X, ∃ b, z ≤ G.step i l u s (Y s y) b

def Equation (i : I) (l : ℝ) (Y : S → X → Profile A) (u : S → ℝ) : Prop :=
  ∀ s, G.AtValue i l Y u s (u s)

def Bellman (i : I) (l : ℝ) (u : S → ℝ) := G.Equation i l (fun _ => id) u

def Best (i : I) (l : ℝ) (x : S → Profile A) (u : S → ℝ) :=
  G.Equation i l (fun s (_ : Unit) => x s) u

variable {G} {i : I} {l l' : ℝ} {u w : S → ℝ} {s : S} {Y : S → X → Profile A}

theorem step_bound (hb : G.Normal) (hl : l ∈ Icc (0:ℝ) 1) (hu : ∀ s, u s ∈ Icc (0:ℝ) 1)
    (s : S) (x : Profile A) (b : A i) : G.step i l u s x b ∈ Icc (0:ℝ) 1 := by
  apply Law.range
  intro a
  have hq := (G.q s a).range hu
  exact ⟨add_nonneg (mul_nonneg hl.1 (hb s a i).1) (mul_nonneg (sub_nonneg.mpr hl.2) hq.1),
    (add_le_add (mul_le_of_le_one_right hl.1 (hb s a i).2)
      (mul_le_of_le_one_right (sub_nonneg.mpr hl.2) hq.2)).trans_eq (by ring)⟩

theorem step_diff (hl : l ≤ 1) {D : ℝ} (h : ∀ t, u t - w t ≤ D)
    (G : Game S A) (s : S) (x : Profile A) (b : A i) :
    G.step i l u s x b - G.step i l w s x b ≤ (1-l)*D := by
  unfold step
  rw [← Law.sub]
  apply Law.upper
  intro a
  rw [add_sub_add_left_eq_sub,← mul_sub,← Law.sub]
  exact mul_le_mul_of_nonneg_left (Law.upper _ h) (sub_nonneg.mpr hl)

theorem step_param (hb : G.Normal) (hu : ∀ t, u t ∈ Icc (0:ℝ) 1)
    (s : S) (x : Profile A) (b : A i) :
    |G.step i l u s x b - G.step i l' u s x b| ≤ |l-l'| := by
  unfold step
  rw [← Law.sub]
  apply Law.abs_le
  intro a _
  have hq := (G.q s a).range hu
  rw [show l*G.r s a i+(1-l)*(G.q s a).avg u -
      (l'*G.r s a i+(1-l')*(G.q s a).avg u) =
      (l-l') * (G.r s a i - (G.q s a).avg u) by ring,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [hq.1,hq.2,(hb s a i).1,(hb s a i).2]

theorem AtValue.le {a b : ℝ} (hu : G.AtValue i l Y u s a) (hw : G.AtValue i l' Y w s b)
    {D : ℝ} (h : ∀ x (c : A i), G.step i l u s x c - G.step i l' w s x c ≤ D) :
    a - b ≤ D := by
  obtain ⟨y,hy⟩ := hw.1
  obtain ⟨c,hc⟩ := hu.2 y
  linarith [hy c,h (Y s y) c]

theorem equation_exists [∀ i, Nonempty (A i)] [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (hb : G.Normal) (i : I) (hl : l ∈ Icc (0:ℝ) 1) (Y : S → X → Profile A)
    (hc : ∀ s, Continuous (Y s)) :
    ∃ u : S → ℝ, (∀ s, u s ∈ Icc (0:ℝ) 1) ∧ G.Equation i l Y u := by
  choose T hT using fun (u : S → ℝ) s => minimum_exists (f := fun x => G.step i l u s (Y s x))
    (fun b => (G.step_continuous i l u s b).comp (hc s))
  have h (u s) : G.AtValue i l Y u s (T u s) := hT u s
  have hcont : Continuous T := by
    apply continuous_pi
    intro s
    apply continuous_one_lip
    intro u w
    apply (h u s).le (h w s)
    intro x b
    have hd : ∀ t, u t - w t ≤ dist u w :=
      fun t => (abs_le.mp (coordinate_dist u w t)).2
    exact (step_diff hl.2 hd G s x b).trans
      (mul_le_of_le_one_left dist_nonneg (sub_le_self _ hl.1))
  let f := fun (u : S → unitInterval) s => T (fun t => (u t).val) s
  have hunit (u : S → unitInterval) (s) : f u s ∈ Icc (0:ℝ) 1 := by
    obtain ⟨⟨x,hx⟩,hh⟩ := h (fun t => (u t).val) s
    obtain ⟨b,hb'⟩ := hh x
    have hh' := step_bound hb hl (fun t => (u t).property) s (Y s x) b
    exact ⟨hh'.1.trans (hx b),hb'.trans hh'.2⟩
  have cf : Continuous f :=
    hcont.comp (continuous_pi fun t => continuous_subtype_val.comp (continuous_apply t))
  obtain ⟨u,hu⟩ := cubeFPP S (fun z s => ⟨f z s,hunit z s⟩)
    (continuous_pi fun s => ((continuous_apply s).comp cf).subtype_mk _)
  refine ⟨fun s => (u s).val,fun s => (u s).property,fun s => ?_⟩
  have eq : T (fun t => (u t).val) s = (u s).val := congrArg Subtype.val (congrFun hu s)
  dsimp only
  rw [← eq]
  exact h _ _

/-- Comparison at the state maximizing a possible violation. -/
theorem compare_step (hl : l ∈ Ioc (0:ℝ) 1) {D : ℝ}
    (h : ∀ s, ∃ (x : Profile A) (b : A i),
      u s - w s ≤ D + G.step i l u s x b - G.step i l w s x b) (t : S) :
    l * (u t - w t) ≤ D := by
  obtain ⟨s,_,hs⟩ := Finset.univ.exists_max_image (fun s => u s - w s)
    ⟨t,Finset.mem_univ _⟩
  have hm : ∀ z, u z - w z ≤ u s - w s := fun z => hs z (Finset.mem_univ _)
  obtain ⟨x,b,hb⟩ := h s
  have hd := step_diff hl.2 hm G s x b
  linarith [mul_le_mul_of_nonneg_left (hm t) hl.1.le]

theorem Equation.diff (hb : G.Normal) (hl : l ∈ Ioc (0:ℝ) 1)
    (hu : G.Equation i l Y u) (hw : G.Equation i l' Y w)
    (hw' : ∀ t, w t ∈ Icc (0:ℝ) 1) (t : S) : l * (u t - w t) ≤ |l-l'| := by
  apply compare_step (G := G) (i := i) hl _ t
  intro s
  obtain ⟨x,hx⟩ := (hw s).1
  obtain ⟨b,hb'⟩ := (hu s).2 x
  refine ⟨Y s x,b,?_⟩
  linarith [hx b,(abs_le.mp (step_param (l := l) (l' := l') hb hw' s (Y s x) b)).2]

theorem Bellman.le_best {x : S → Profile A} (hl : l ∈ Ioc (0:ℝ) 1)
    (hu : G.Bellman i l u) (hw : G.Best i l x w) (t : S) : u t ≤ w t := by
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hl.1
  apply compare_step (G := G) (i := i) hl _ t
  intro s
  obtain ⟨b,hb⟩ := (hu s).2 (x s)
  obtain ⟨_,hx⟩ := (hw s).1
  refine ⟨x s,b,?_⟩
  change u s ≤ G.step i l u s (x s) b at hb
  have ht : G.step i l w s (x s) b ≤ w s := hx b
  linarith

variable (G)
def value (i : I) (l : ℝ) : S → ℝ :=
  if h : ∃ u : S → ℝ, (∀ s, u s ∈ Icc (0:ℝ) 1) ∧ G.Bellman i l u then h.choose else 0

variable {G} [∀ i, Nonempty (A i)]

theorem value_spec (hb : G.Normal) (i : I) (hl : l ∈ Icc (0:ℝ) 1) :
    (∀ s, G.value i l s ∈ Icc (0:ℝ) 1) ∧ G.Bellman i l (G.value i l) := by
  letI : Nonempty (Profile A) := ⟨point (fun _ => Classical.arbitrary _)⟩
  have h : ∃ u : S → ℝ, (∀ s, u s ∈ Icc (0:ℝ) 1) ∧ G.Bellman i l u :=
    equation_exists hb i hl (fun _ => id) (fun _ => continuous_id)
  unfold value
  rw [dif_pos h]
  exact h.choose_spec

theorem best_exists (hb : G.Normal) (i : I) (hl : l ∈ Icc (0:ℝ) 1) (x : S → Profile A) :
    ∃ w : S → ℝ, (∀ s, w s ∈ Icc (0:ℝ) 1) ∧ G.Best i l x w :=
  equation_exists hb i hl (fun s (_ : Unit) => x s) (fun _ => continuous_const)

theorem value_continuous (hb : G.Normal) (i : I) (s : S) :
    ContinuousOn (fun l => G.value i l s) (Ioc (0:ℝ) 1) := by
  intro l hl
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (l/2) (l/2*ε),lt_min (by linarith [hl.1]) (mul_pos (by linarith [hl.1]) hε),?_⟩
  intro l' hl' hdist
  rw [Real.dist_eq,lt_min_iff,abs_lt] at hdist
  obtain ⟨ha,hd⟩ := hdist
  change |l'-l| < l/2*ε at hd
  obtain ⟨hu,hu'⟩ := value_spec hb i (Ioc_subset_Icc_self hl)
  obtain ⟨hw,hw'⟩ := value_spec hb i (Ioc_subset_Icc_self hl')
  have h₁ := Equation.diff hb hl hu' hw' hw s
  have h₂ := Equation.diff hb hl' hw' hu' hu s
  rw [abs_sub_comm] at h₁
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hl.1.le
    linarith [mul_pos hl.1 hε]
  · apply lt_of_mul_lt_mul_left _ hl'.1.le
    linarith [mul_lt_mul_of_pos_right (show l/2 < l' by linarith [ha.1]) hε]

end SG.Game
end
end

/-! ## GameTheory.Nash -/
section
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
end
end

/-! ## GameTheory.Punishment.Raw -/
section
/-! Encode the discount odds and the individual mixed actions as
nonnegative weights. Multiplying a discounted response equation by a
positive row factor yields a polynomial chain. -/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SG

abbrev Param (S : Type) {I : Type} (A : I → Type) := Option (S × ((j : I) × A j))

def fromOdds (a : ℝ) : ℝ := a/(1+a)

theorem fromOdds_mem {a : ℝ} (ha : 0 < a) : fromOdds a ∈ Ioc (0:ℝ) 1 := by
  unfold fromOdds
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

namespace Raw
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

def base (a : ℝ) (x : S → Profile A) : Param S A → ℝ
  | none => a
  | some (s,⟨j,b⟩) => (x s j).val b

def Represents (w : Param S A → ℝ) (x : S → Profile A) : Prop :=
  0 < w none ∧ ∀ s j, ∃ z : ℝ, 0 < z ∧ ∀ b, w (some (s,⟨j,b⟩)) = z * (x s j).val b

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem base_rep {a : ℝ} (ha : 0 < a) (x : S → Profile A) : Represents (base a x) x :=
  ⟨ha,fun _ _ => ⟨1,one_pos,fun _ => (one_mul _).symm⟩⟩

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem base_unit {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (x : S → Profile A) (j : Param S A) :
    base a x j ∈ Icc (0:ℝ) 1 := by
  rcases j with _|⟨s,i,b⟩
  · exact ha
  · exact ⟨(x s i).nn b,(x s i).le_one b⟩

variable {w : Param S A → ℝ} {x : S → Profile A}

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem Represents.nn (h : Represents w x) (j : Param S A) : 0 ≤ w j := by
  rcases j with _|⟨s,i,b⟩
  · exact h.1.le
  · obtain ⟨z,hz,hh⟩ := h.2 s i
    rw [hh]
    exact mul_nonneg hz.le ((x s i).nn _)

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem Represents.along (h : Represents w x) (k : Param S A → ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ y : S → Profile A, Represents (ray w k t) y := by
  let u := fun s i b => ray w k t (some (s,⟨i,b⟩))
  have hn (s i b) : 0 ≤ u s i b := mul_nonneg (h.nn _) (pow_nonneg ht.le _)
  have hp (s i) : 0 < ∑ b, u s i b := by
    obtain ⟨b,hb⟩ := (x s i).exists_pos
    obtain ⟨z,hz,hh⟩ := h.2 s i
    apply sum_pos' (fun a _ => hn s i a)
    refine ⟨b,mem_univ _,?_⟩
    unfold u ray
    rw [hh]
    exact mul_pos (mul_pos hz hb) (pow_pos ht _)
  refine ⟨fun s i => Law.normalize (u s i) (hn s i) (hp s i),
    mul_pos h.1 (pow_pos ht _),fun s i => ⟨_,hp s i,fun b => ?_⟩⟩
  exact (mul_div_cancel₀ _ (hp s i).ne').symm

def exp (i : I) (s : S) (a : Joint A) (j : Param S A) : ℕ :=
  ∑ l, if l = i then 0 else ind (some (s,⟨l,a l⟩)) j

theorem mono_exp (w : Param S A → ℝ) (i : I) (s : S) (a : Joint A) :
    monomial w (exp i s a) = ∏ l ∈ univ.erase i, w (some (s,⟨l,a l⟩)) := by
  let d := fun l j => if l = i then 0 else ind (some (s,⟨l,a l⟩)) (j : Param S A)
  change monomial w (fun j => ∑ l, d l j) = _
  rw [monomial_sum,← mul_prod_erase _ _ (mem_univ i)]
  have hi : monomial w (d i) = 1 := by simp [monomial,d]
  rw [hi,one_mul]
  apply prod_congr rfl
  intro l hl
  simpa only [d,if_neg (mem_erase.mp hl).1] using
    (monomial_ind w (some (s,⟨l,a l⟩)))

theorem Represents.row (h : Represents w x) (i : I) (s : S) (b : A i) :
    ∃ z : ℝ, 0 < z ∧ ∀ a : Joint A,
      (Law.dirac b).val (a i) * monomial w (exp i s a) =
        z * (joint (update (x s) i (Law.dirac b))).val a := by
  choose c hc he using h.2 s
  refine ⟨∏ l ∈ univ.erase i, c l,prod_pos fun l _ => hc l,fun a => ?_⟩
  rw [mono_exp,joint_update_mass]
  simp only [he,prod_mul_distrib]
  ring

variable {G : Game S A}

def system (hb : G.Normal) (i : I) (f : S → A i) : Chain S (Param S A) where
  final s := Bundle.total fun a : Joint A =>
    Bundle.single ((Law.dirac (f s)).val (a i)) ((Law.dirac _).nn _)
      (ind none + exp i s a) (G.r s a i) (hb s a i)
  rate s t := Bundle.total fun a : Joint A =>
    Bundle.single ((Law.dirac (f s)).val (a i) * (G.q s a).val t)
      (mul_nonneg ((Law.dirac _).nn _) ((G.q _ _).nn _)) (exp i s a) 0 ⟨le_rfl,zero_le_one⟩

theorem row_eval (hb : G.Normal) (i : I) (f : S → A i) (s : S) (z : ℝ)
    (law : Law (Joint A)) (h : ∀ a : Joint A, (Law.dirac (f s)).val (a i) *
      monomial w (exp i s a) = z * law.val a) :
    ((system hb i f).final s).mass w = w none * z ∧
    ((system hb i f).final s).paid w = w none * z * law.avg (fun a => G.r s a i) ∧
    ∀ t, ((system hb i f).rate s t).mass w = z * law.avg (fun a => (G.q s a).val t) := by
  have he (a : Joint A) : (Law.dirac (f s)).val (a i) *
      monomial w (ind none + exp i s a) = w none * z * law.val a := by
    rw [monomial_add,monomial_ind,mul_left_comm,h]
    ring
  simp only [system,Bundle.total_mass,Bundle.total_paid,Bundle.single_mass,
    Bundle.single_paid,he,← mul_sum,Law.mass,mul_one]
  refine ⟨trivial,?_,fun t => ?_⟩
  · simp only [Law.avg,mul_sum,mul_assoc]
  · rw [Law.avg,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_right_comm,h,mul_assoc]

theorem system_spec (hb : G.Normal) (hw : Represents w x) (i : I) (f : S → A i)
    (s : S) :
    0 < ((system hb i f).final s).mass w ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v, (system hb i f).residual w v s = C *
        (v s - G.step i (fromOdds (w none)) v s (x s) (f s)) := by
  let p := joint (update (x s) i (Law.dirac (f s)))
  obtain ⟨z,hz,hh⟩ := hw.row i s (f s)
  obtain ⟨h₁,h₂,h₃⟩ := row_eval hb i f s z p hh
  have ha := hw.1
  refine ⟨h₁.symm ▸ mul_pos ha hz,(1+w none)*z,by positivity,fun v => ?_⟩
  let g := fun a t => (G.q s a).val t * (v s - v t)
  have hsum : ∑ t, ((system hb i f).rate s t).mass w * (v s - v t) =
      z * (v s - p.avg (fun a => (G.q s a).avg v)) := by
    simp only [h₃,mul_assoc,← mul_sum,← Law.mul_right]
    rw [← Law.sum p univ (fun t a => g a t)]
    have hg (a) : ∑ t, g a t = v s - (G.q s a).avg v := by
      change (G.q s a).avg (fun t => v s - v t) = _
      rw [Law.sub,Law.const]
    simp only [hg,Law.sub,Law.const]
  rw [Chain.residual,h₁,h₂,hsum,Game.step,Law.add,Law.mul,Law.mul,fromOdds]
  unfold p
  have hx : 1 + w none ≠ 0 := by positivity
  field_simp
  ring

end Raw
end SG
end
end

/-! ## GameTheory.Punishment.Curve -/
section
/-! Power-curve approximation for discounted min-max values. Against a
stationary rival profile a best response attains the largest of finitely
many positive polynomial ratios, one per pure stationary policy. The
dyadic argument controls all of them on the same power curve. -/
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}

theorem Best.actions {i : I} {l : ℝ} {x : S → Profile A} {v : S → ℝ}
    (h : G.Best i l x v) (s : S) :
    (∀ b, G.step i l v s (x s) b ≤ v s) ∧ ∃ b, G.step i l v s (x s) b = v s := by
  obtain ⟨_,hh⟩ := (h s).1
  obtain ⟨b,hb⟩ := (h s).2 ()
  exact ⟨hh,_,le_antisymm (hh b) hb⟩

theorem Bellman.rivals {i : I} {l : ℝ} {u : S → ℝ} (hu : G.Bellman i l u) :
    ∃ x, G.Best i l x u := by
  choose x hx using fun s => (hu s).1
  exact ⟨x,fun s => ⟨⟨(),hx s⟩,fun _ => (hu s).2 (x s)⟩⟩

variable [∀ i, Nonempty (A i)]

theorem best_formula (hb : G.Normal) (i : I) :
    ∃ P : ((S → A i) × S) → Bundle (Param S A), ∀ w x, Raw.Represents w x →
      (∀ z, 0 < (P z).mass w) ∧ ∀ v, G.Best i (fromOdds (w none)) x v →
        ∀ s, v s = maximum (fun f => (P (f,s)).ratio w) := by
  choose H hH using fun f => (Raw.system hb i f).formula
  refine ⟨fun z => H z.1 z.2,fun w x hw => ?_⟩
  have hf (f) := hH f w hw.nn (fun s => (Raw.system_spec hb hw i f s).1)
  refine ⟨fun z => (hf z.1).1 z.2,fun v hv s => ?_⟩
  choose g hg using fun t => (hv.actions t).2
  have h₀ (t) : (Raw.system hb i g).residual w v t = 0 := by
    obtain ⟨C,_,hC⟩ := (Raw.system_spec hb hw i g t).2
    rw [hC,hg t,sub_self,mul_zero]
  apply le_antisymm
  · exact (((hf g).2 v).2 h₀ s).symm.trans_le
      (le_maximum (fun f => (H f s).ratio w) g)
  · apply maximum_le
    intro f
    apply ((hf f).2 v).1 _ s
    intro t
    obtain ⟨C,hp,hC⟩ := (Raw.system_spec hb hw i f t).2
    rw [hC]
    exact mul_nonneg hp.le (sub_nonneg.mpr ((hv.actions t).1 _))

structure Curve (G : Game S A) (i : I) where
  c : ℝ
  K : ℕ
  cp : 0 < c
  degree : 2 ≤ K
  x : ℝ → S → Profile A
  v : ℝ → S → ℝ
  unit : ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, v t s ∈ Icc (0:ℝ) 1
  best : ∀ t ∈ Ioc (0:ℝ) 1, G.Best i (fromOdds (c*t^K)) (x t) (v t)
  L : ℝ
  nonneg : 0 ≤ L
  lip : ∀ t ∈ Ioc (0:ℝ) 1, ∀ u ∈ Ioc (0:ℝ) 1, ∀ s,
    |v t s - v u s| ≤ L*|t-u|

theorem curve_approx (hb : G.Normal) (i : I) (a : ℕ → ℝ)
    (ha : ∀ n, a n ∈ Ioc (0:ℝ) 1) (ht : Tendsto a atTop (𝓝 0))
    {e : ℝ} (he : 0 < e) (N : ℕ) :
    ∃ (n : ℕ) (U : Curve G i), N ≤ n ∧
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, U.v t s ≤ G.value i (fromOdds (a n)) s + e := by
  choose x hx using fun n =>
    (value_spec hb i (Ioc_subset_Icc_self (fromOdds_mem (ha n).1))).2.rivals
  let w := fun n => Raw.base (a n) (x n)
  have hw (n) : Raw.Represents (w n) (x n) := Raw.base_rep (ha n).1 _
  obtain ⟨P,hP⟩ := best_formula hb i
  have h₁ (n j) : w n j ∈ Icc (0:ℝ) 1 := Raw.base_unit (Ioc_subset_Icc_self (ha n)) _ _
  have h₂ (n) := (hP _ _ (hw n)).1
  obtain ⟨n,k,hn,hk,hclose⟩ := Dyadic.approach P w h₁ none ht (fun n => (ha n).1) h₂ he N
  let V := fun (t : ℝ) (s : S) => maximum (fun f => (P (f,s)).ratio (ray (w n) k t))
  have hchoice (t : ℝ) : ∃ y, t ∈ Ioc (0:ℝ) 1 →
      (∀ s, V t s ∈ Icc (0:ℝ) 1) ∧ G.Best i (fromOdds (a n*t^k none)) y (V t) := by
    by_cases ht' : t ∈ Ioc (0:ℝ) 1
    · obtain ⟨y,hy⟩ := (hw n).along k ht'.1
      obtain ⟨v,hv,hv'⟩ := best_exists hb i (Ioc_subset_Icc_self (fromOdds_mem hy.1)) y
      have heq : v = V t := funext ((hP _ _ hy).2 v hv')
      subst v
      exact ⟨y,fun _ => ⟨hv,hv'⟩⟩
    · exact ⟨x n,fun ht'' => (ht' ht'').elim⟩
  choose y hy using hchoice
  choose D _ hD using fun z => (P z).ray_lipschitz (w n) k (hw n).nn (h₂ n z)
  obtain ⟨L,hL,hDL⟩ := finite_bound D
  have hdiff (t) (ht' : t ∈ Ioc (0:ℝ) 1) (u) (hu : u ∈ Ioc (0:ℝ) 1) (s) :
      V t s - V u s ≤ L*|t-u| := by
    obtain ⟨f,hf⟩ := maximum_attained (fun f => (P (f,s)).ratio (ray (w n) k t))
    have hle := le_maximum (fun f => (P (f,s)).ratio (ray (w n) k u)) f
    unfold V
    rw [hf]
    apply le_trans (sub_le_sub_left hle _)
    exact ((abs_le.mp (hD (f,s) t ht' u hu)).2).trans
      (mul_le_mul_of_nonneg_right (hDL _) (abs_nonneg _))
  refine ⟨n,⟨a n,k none,(ha n).1,hk,y,V,fun t h => (hy t h).1,
    fun t h => (hy t h).2,L,hL,?_⟩,hn,?_⟩
  · intro t ht' u hu s
    rw [abs_sub_le_iff]
    exact ⟨hdiff _ ht' _ hu s,by rw [abs_sub_comm t u]; exact hdiff _ hu _ ht' s⟩
  · intro t ht' s
    have heq : G.value i (fromOdds (a n)) s = maximum (fun f => (P (f,s)).ratio (w n)) :=
      (hP _ _ (hw n)).2 _ (hx n) s
    rw [heq]
    apply maximum_le
    intro f
    have h' := (abs_le.mp (hclose (f,s) t ht')).1
    have hle := le_maximum (fun f => (P (f,s)).ratio (w n)) f
    linarith

end SG.Game
end
end

/-! ## GameTheory.Punishment.Limit -/
section
/-! Convergence of the discounted upper value. A low value along any
sequence of odds approaching zero yields a uniform upper bound in a
whole punctured neighborhood. This rules out distinct cluster values. -/
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace SG

theorem odds_tendsto :
    Tendsto (fun l : ℝ => l/(1-l)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  have h : Tendsto (fun l : ℝ => l) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨?_,?_⟩
  · simpa using h.div (tendsto_const_nhds.sub h) (show (1:ℝ)-0 ≠ 0 by norm_num)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with l hl
    exact div_pos hl.1 (sub_pos.mpr hl.2)

theorem halfSequence (n : ℕ) : (1:ℝ)/((n:ℝ)+1) ∈ Ioc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  [∀ i, Nonempty (A i)]

theorem Curve.upper (hb : G.Normal) {i : I} (U : Curve G i) (a : ℝ) (ha : a ∈ Ioc 0 U.c) :
    ∃ t ∈ Ioc (0:ℝ) 1, ∀ s, G.value i (fromOdds a) s ≤ U.v t s := by
  let f := fun t : ℝ => U.c * t ^ U.K
  have hK : U.K ≠ 0 := by have := U.degree; omega
  have h₁ : f 0 = 0 := by simp [f,hK]
  have h₂ : f 1 = U.c := by simp [f]
  have hmem : a ∈ Icc (f 0) (f 1) := by rw [h₁,h₂]; exact Ioc_subset_Icc_self ha
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn f (Icc (0:ℝ) 1) from (by unfold f; fun_prop : Continuous f).continuousOn) hmem
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => ha.1.ne (by rw [← ht',← h,h₁])
  have hm := fromOdds_mem ha.1
  refine ⟨t,⟨ht0,ht.2⟩,(value_spec hb i (Ioc_subset_Icc_self hm)).2.le_best (x := U.x t) hm ?_⟩
  rw [← ht']
  exact U.best t ⟨ht0,ht.2⟩

theorem value_odds_limit (hb : G.Normal) (i : I) :
    ∃ m : S → ℝ, (∀ s, m s ∈ Icc (0:ℝ) 1) ∧
      (∀ s, Tendsto (fun a => G.value i (fromOdds a) s) (𝓝[>] (0:ℝ)) (𝓝 (m s))) ∧
      ∀ e : ℝ, 0 < e → ∃ U : Curve G i,
        ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, U.v t s ≤ m s + e := by
  let a := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  let V := fun z => G.value i (fromOdds z)
  have hv (n) : V (a n) ∈ Icc (0 : S → ℝ) 1 := by
    have h := (value_spec hb i (Ioc_subset_Icc_self (fromOdds_mem (halfSequence n).1))).1
    exact ⟨fun s => (h s).1,fun s => (h s).2⟩
  obtain ⟨m,hm,φ,hφ,hv'⟩ := isCompact_Icc.isSeqCompact hv
  have happ (e : ℝ) (he : 0 < e) : ∃ U : Curve G i,
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, U.v t s ≤ m s + e := by
    have he' : 0 < e/2 := by linarith
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hv') (e/2) he')
    obtain ⟨n,U,hn,hU⟩ := curve_approx hb i (a ∘ φ) (fun n => halfSequence _)
      (ha.comp hφ.tendsto_atTop) he' N
    refine ⟨U,fun t ht s => (hU t ht s).trans ?_⟩
    have hd := (abs_le.mp ((coordinate_dist _ _ s).trans (hN n hn).le)).2
    change V (a (φ n)) s + e/2 ≤ _
    change V (a (φ n)) s - m s ≤ e/2 at hd
    linarith
  refine ⟨m,fun s => ⟨hm.1 s,hm.2 s⟩,fun s => tendsto_order.mpr ⟨?_,?_⟩,happ⟩
  · intro b hb'
    by_contra hn
    have hbad : ∀ n, ∃ l ∈ Ioc 0 (a n), V l s ≤ b := by
      intro n
      by_contra! h
      exact hn (Filter.mem_of_superset (Ioc_mem_nhdsGT (halfSequence n).1) (fun _ hl => h _ hl))
    choose l hl hle using hbad
    have ht : Tendsto l atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
        (fun n => (hl n).1.le) (fun n => (hl n).2)
    have hl' (n) : l n ∈ Ioc (0:ℝ) 1 := ⟨(hl n).1,(hl n).2.trans (halfSequence _).2⟩
    have he : 0 < (m s-b)/2 := by linarith
    obtain ⟨n,U,_,hU⟩ := curve_approx hb i l hl' ht he 0
    have hcoord : Tendsto (fun n => V (a (φ n)) s) atTop (𝓝 (m s)) :=
      tendsto_pi_nhds.mp hv' s
    have hh : m s ≤ b+(m s-b)/2 := by
      apply le_of_tendsto hcoord
      filter_upwards [(ha.comp hφ.tendsto_atTop).eventually (gt_mem_nhds U.cp)] with r hr
      obtain ⟨t,ht',hval⟩ := U.upper hb (a (φ r)) ⟨(halfSequence _).1,hr.le⟩
      exact (hval s).trans ((hU t ht' s).trans (add_le_add (hle n) le_rfl))
    linarith
  · intro b hb'
    obtain ⟨U,hU⟩ := happ ((b-m s)/2) (by linarith)
    filter_upwards [Ioc_mem_nhdsGT U.cp] with l hl
    obtain ⟨t,ht,hv⟩ := U.upper hb l hl
    exact (hv s).trans_lt ((hU t ht s).trans_lt (by linarith))

def level (G : Game S A) (s : S) (i : I) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) (fun l => G.value i l s)

theorem level_spec (hb : G.Normal) (i : I) :
    (∀ s, G.level s i ∈ Icc (0:ℝ) 1) ∧
    (∀ s, Tendsto (fun l => G.value i l s) (𝓝[>] (0:ℝ)) (𝓝 (G.level s i))) ∧
    ∀ e : ℝ, 0 < e → ∃ U : Curve G i, ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, U.v t s ≤ G.level s i + e := by
  obtain ⟨m,hm,hv,hU⟩ := value_odds_limit hb i
  have h (s) : Tendsto (fun l => G.value i l s) (𝓝[>] (0:ℝ)) (𝓝 (m s)) := by
    apply ((hv s).comp odds_tendsto).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with l hl
    have h' : fromOdds (l/(1-l)) = l := by
      unfold fromOdds
      have hn := sub_pos.mpr hl.2
      have he : 1+l/(1-l) ≠ 0 := (add_pos one_pos (div_pos hl.1 hn)).ne'
      rw [div_eq_iff he]
      field_simp
    simp only [comp_apply,h']
  have heq (s) : G.level s i = m s := (h s).limUnder_eq
  simp only [heq]
  exact ⟨hm,h,hU⟩

theorem level_within (hb : G.Normal) : Within G.level :=
  fun s i => (level_spec hb i).1 s

theorem value_limit (hb : G.Normal) (i : I) (s : S) :
    Tendsto (fun l => G.value i l s) (𝓝[>] (0:ℝ)) (𝓝 (G.level s i)) :=
  (level_spec hb i).2.1 s

end Game
end SG
end
end

/-! ## GameTheory.Punishment.Scale -/
section
/-! A scalar, discrete version of the Mertens–Neyman account. At
parameter t the current discount odds are c t^K. Changes of parameter
are proportional to those odds. The two potentials are t/κ and
1/(κ c (K-1) t^(K-1)). The latter is controlled by Bernoulli's
inequality, so no differentiation or integration is required. -/
noncomputable section
open Set Function
namespace SG

structure Scale (c L e : ℝ) (K : ℕ) where
  pos : 0 < c
  degree : 2 ≤ K
  error : 0 < e
  lip : 0 ≤ L
  κ : ℝ
  kp : 0 < κ
  slow : 2*κ*L ≤ e
  small : 2*κ*c ≤ 1/2
  ratio : ∀ x : ℝ, |x-1| ≤ 2*κ*c → |1/x^K - 1| ≤ e/2
  T : ℝ
  tp : 0 < T
  unit : T ≤ 1
  init : T/κ ≤ e

namespace Scale
variable {c L e : ℝ} {K : ℕ}

theorem exists_scale (hc : 0 < c) (hk : 2 ≤ K) (he : 0 < e) (hl : 0 ≤ L) :
    Nonempty (Scale c L e K) := by
  have hcont : ContinuousAt (fun x : ℝ => 1 / x^K) 1 :=
    continuousAt_const.div (continuousAt_id.pow _) (by simp)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hcont (e/2) (by linarith)
  let κ := min (e/(2*(L+1))) (min (1/(4*c)) (δ/(4*c)))
  have hp : 0 < κ := by unfold κ; positivity
  have h₁ : κ * (2*(L+1)) ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h₂ : κ * (4*c) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : κ * (4*c) ≤ δ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨hc,hk,he,hl,κ,hp,by linarith,by linarith,?_,min 1 (e*κ),by positivity,
    min_le_left _ _,(div_le_iff₀ hp).mpr (min_le_right _ _)⟩⟩
  intro x hx
  specialize hd (x := x) (by rw [Real.dist_eq]; linarith)
  simpa only [Real.dist_eq,one_pow,div_one] using hd.le

variable (W : Scale c L e K)

def potential (t : ℝ) := 1/(W.κ*c*(K-1:ℕ)*t^(K-1))
def rate := c * (W.T/2)^K

def update (t d : ℝ) := min W.T (t + W.κ*(c*t^K)*d)
def gain (t d : ℝ) := (W.update t d - t)/(W.κ*(c*t^K))
def excess (t d : ℝ) := c*t^K * (d-W.gain t d)

theorem rate_pos : 0 < W.rate := mul_pos W.pos (pow_pos (half_pos W.tp) _)

theorem pot_nn {t : ℝ} (ht : 0 < t) : 0 ≤ W.potential t := by
  have := W.kp
  have := W.pos
  unfold potential
  positivity

theorem tangent {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (u-t)/(W.κ*(c*u^K)) ≤ W.potential t - W.potential u := by
  have hc := W.pos
  have hp := W.kp
  let n := K-1
  have hk : n+1 = K := by unfold n; have := W.degree; omega
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by unfold n; have := W.degree; omega)
  have h := one_add_mul_le_pow (show -2 ≤ u/t-1 by linarith [div_pos hu ht]) n
  rw [add_sub_cancel,div_pow] at h
  have h₁ := (le_div_iff₀ (pow_pos ht n)).mp h
  have heq : (1+(n:ℝ)*((u-t)/u)) * t^n ≤ u^n := by
    have hle : (u-t)/u ≤ u/t-1 := by
      rw [div_sub_one ht.ne',div_le_div_iff₀ hu ht]
      nlinarith [sq_nonneg (u-t)]
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hn.le))
      (pow_nonneg ht.le n)).trans h₁
  have hh : ((u-t)/(W.κ*(c*u^K))) * (W.κ*c*n*u^n) = (n:ℝ)*((u-t)/u) := by
    rw [show u^K = u^n*u by rw [← pow_succ,hk]]
    field_simp; ring
  apply le_of_mul_le_mul_right _ (show 0 < W.κ*c*n*u^n by positivity)
  rw [hh,sub_mul]
  change _ ≤ 1/(W.κ*c*n*t^n)*(W.κ*c*n*u^n) - 1/(W.κ*c*n*u^n)*(W.κ*c*n*u^n)
  rw [div_mul_cancel₀ _ (by positivity),le_sub_iff_add_le,add_comm]
  have h₃ := (le_div_iff₀ (pow_pos ht n)).mpr heq
  apply h₃.trans_eq
  field_simp
  ring

theorem update_step {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    |W.update t d - t| ≤ 2*W.κ*(c*t^K) := by
  have h := abs_min_sub_min_le_max W.T (t+W.κ*(c*t^K)*d) W.T t
  rw [min_eq_right ht.2,sub_self,abs_zero,add_sub_cancel_left,max_eq_right (abs_nonneg _),
    abs_mul,abs_of_pos (mul_pos W.kp (mul_pos W.pos (pow_pos ht.1 _)))] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hd
    (mul_pos W.kp (mul_pos W.pos (pow_pos ht.1 _))).le).trans_eq (by ring))

theorem relative {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    |W.update t d / t - 1| ≤ 2*W.κ*c := by
  rw [div_sub_one ht.1.ne',abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1]
  apply (W.update_step ht hd).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_of_le_one ht.1.le (ht.2.trans W.unit) (by have := W.degree; omega))
    (mul_nonneg (mul_nonneg (by norm_num) W.kp.le) W.pos.le)

theorem next_mem {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    W.update t d ∈ Ioc 0 W.T := by
  have h := (abs_le.mp ((W.relative ht hd).trans W.small)).1
  have hp : 0 < W.update t d / t := by linarith
  exact ⟨by simpa only [zero_mul] using (lt_div_iff₀ ht.1).mp hp,min_le_left _ _⟩

theorem gain_bound {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    |W.gain t d| ≤ 2 := by
  rw [gain,abs_div,abs_of_pos (mul_pos W.kp (mul_pos W.pos (pow_pos ht.1 _))),
    div_le_iff₀ (mul_pos W.kp (mul_pos W.pos (pow_pos ht.1 _))),← mul_assoc]
  exact W.update_step ht hd

theorem excess_nn {t : ℝ} (ht : 0 < t) (d : ℝ) : 0 ≤ W.excess t d := by
  apply mul_nonneg (mul_nonneg W.pos.le (pow_nonneg ht.le _))
  rw [sub_nonneg,gain,div_le_iff₀ (mul_pos W.kp (mul_pos W.pos (pow_pos ht _)))]
  linarith [show W.update t d ≤ t + W.κ*(c*t^K)*d from min_le_right _ _]

theorem excess_eq {t : ℝ} (ht : 0 < t) (d : ℝ) :
    (W.update t d - t)/W.κ = c*t^K*d - W.excess t d := by
  have := W.kp
  have := W.pos
  unfold excess gain
  field_simp
  ring

theorem excess_cost {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    d - W.gain t d ≤ W.excess t d / W.rate := by
  rw [le_div_iff₀ W.rate_pos]
  have hp := mul_pos W.kp (mul_pos W.pos (pow_pos ht.1 K))
  rcases le_total (t + W.κ*(c*t^K)*d) W.T with h|h
  · have heq : W.gain t d = d := by
      rw [gain,update,min_eq_right h,add_sub_cancel_left,mul_div_cancel_left₀ _ hp.ne']
    rw [heq,sub_self,zero_mul]
    exact W.excess_nn ht.1 _
  · have h₁ := (abs_le.mp ((W.relative ht hd).trans W.small)).2
    rw [update,min_eq_left h] at h₁
    have h₂ : W.T/2 ≤ t := by
      have h₃ := (div_le_iff₀ ht.1).mp (show W.T/t ≤ 2 by linarith)
      linarith
    have hle : W.rate ≤ c*t^K :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos W.tp).le h₂ _) W.pos.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hle (nonneg_of_mul_nonneg_right (W.excess_nn ht.1 d)
      (mul_pos W.pos (pow_pos ht.1 _)))

theorem charge {t d : ℝ} (ht : t ∈ Ioc 0 W.T) (hd : |d| ≤ 2) :
    d ≤ e + W.potential t - W.potential (W.update t d) + W.excess t d/W.rate := by
  let u := W.update t d
  have hu : 0 < u := (W.next_mem ht hd).1
  have hh := W.ratio _ (W.relative ht hd)
  have hg := W.gain_bound ht hd
  have h := mul_le_mul hg hh (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at h
  have heq : W.gain t d * (1/(u/t)^K - 1) = (u-t)/(W.κ*(c*u^K)) - W.gain t d := by
    have h₀ := ht.1
    have hc := W.pos
    have hk := W.kp
    rw [mul_sub,mul_one,div_pow]
    change (u-t)/(W.κ*(c*t^K)) * _ - _ = _
    congr 1
    field_simp
    ring
  have hlow := h.1
  change -(2*(e/2)) ≤ W.gain t d * (1/(u/t)^K-1) at hlow
  rw [heq] at hlow
  change d ≤ e + W.potential t - W.potential u + _
  linarith [W.tangent ht.1 hu,W.excess_cost ht hd]

end Scale
end SG
end
end

/-! ## GameTheory.Punishment.Uniform -/
section
/-! Uniform punishment in multistate games. The opponents play a
stationary minimizing product for an approximate value curve, changing
the parameter as a function of the publicly realized rewards. One
finite-horizon induction bounds every behavioral response. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A} {i : I}

namespace Curve
variable (U : Curve G i) {e : ℝ} (W : Scale U.c U.L e U.K)

def gap (e : ℝ) (t : ℝ) (s : S) (a : Joint A) := G.r s a i - U.v t s - e

def Y (t : ℝ) (s : S) := U.v t s + t/W.κ

def next (t : ℝ) (s : S) (a : Joint A) := W.update t (U.gap e t s a)

def overflow (t : ℝ) (s : S) (a : Joint A) := W.excess t (U.gap e t s a)

def policy : Machine ℝ S A where
  act := U.x
  advance t s a _ := .inl (U.next W t s a)

theorem gap_bound (hb : G.Normal) (he : e ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (a : Joint A) : |U.gap e t s a| ≤ 2 := by
  obtain ⟨hl,hu⟩ := U.unit t ⟨ht.1,ht.2.trans W.unit⟩ s
  rw [gap,abs_le]
  constructor <;> linarith [W.error,(hb s a i).1,(hb s a i).2]

theorem next_mem (hb : G.Normal) (he : e ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (a : Joint A) : U.next W t s a ∈ Ioc 0 W.T :=
  W.next_mem ht (U.gap_bound W hb he ht s a)

theorem expected (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (s : S) (b : A i) :
    (joint (update (U.x t s) i (Law.dirac b))).avg (fun a =>
      (G.q s a).avg (U.v t) + (U.c*t^U.K)*(G.r s a i - U.v t s)) ≤ U.v t s := by
  have h := ((U.best t ht).actions s).1 b
  have h₀ := U.cp
  have h₁ := ht.1
  have hpos : 0 < 1+U.c*t^U.K := by positivity
  simp only [step,fromOdds,Law.add,Law.mul,Law.sub,Law.const] at h ⊢
  field_simp at h
  linarith [(div_le_iff₀ hpos).mp h]

theorem amortize (hb : G.Normal) (he : e ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (a : Joint A) :
    (G.q s a).avg (U.Y W (U.next W t s a)) + U.overflow W t s a ≤
      (G.q s a).avg (U.v t) + U.c*t^U.K*(G.r s a i - U.v t s) + t/W.κ := by
  let u := U.next W t s a
  have hu := U.next_mem W hb he ht s a
  have hd := U.gap_bound W hb he ht s a
  have hl : U.L*|u-t| ≤ e * (U.c*t^U.K) := by
    apply (mul_le_mul_of_nonneg_left (W.update_step ht hd) U.nonneg).trans
    have hp := mul_pos U.cp (pow_pos ht.1 U.K)
    linarith [mul_le_mul_of_nonneg_right W.slow hp.le]
  have h : (G.q s a).avg (U.v u) - (G.q s a).avg (U.v t) ≤ e * (U.c*t^U.K) := by
    rw [← Law.sub]
    exact Law.upper _ fun z => ((abs_le.mp
      (U.lip u ⟨hu.1,hu.2.trans W.unit⟩ t ⟨ht.1,ht.2.trans W.unit⟩ z)).2).trans hl
  have hx : (u-t)/W.κ = U.c*t^U.K * (G.r s a i - U.v t s - e) - U.overflow W t s a :=
    W.excess_eq ht.1 (U.gap e t s a)
  rw [sub_div] at hx
  change (G.q s a).avg (U.Y W u) + _ ≤ _
  unfold Y
  rw [Law.add,Law.const]
  linarith

theorem super (hb : G.Normal) (he : e ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (b : A i) :
    (joint (update (U.x t s) i (Law.dirac b))).avg (fun a =>
      (G.q s a).avg (U.Y W (U.next W t s a))) +
    (joint (update (U.x t s) i (Law.dirac b))).avg (U.overflow W t s) ≤ U.Y W t s := by
  rw [← Law.add]
  apply (Law.mono _ (U.amortize W hb he ht s)).trans
  rw [Law.add,Law.const]
  exact add_le_add (U.expected _ ⟨ht.1,ht.2.trans W.unit⟩ s b) le_rfl

theorem reward (hb : G.Normal) (he : e ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (a : Joint A) :
    G.r s a i + W.potential (U.next W t s a) ≤
      U.Y W t s + 2*e + W.potential t + U.overflow W t s a / W.rate := by
  have h := W.charge ht (U.gap_bound W hb he ht s a)
  unfold Y next overflow
  unfold gap at *
  linarith [div_pos ht.1 W.kp]

theorem response (hb : G.Normal) (he : e ≤ 1) (k : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (π : Reply S A i) :
    G.total k s (deviate ((U.policy W).policy t) i π) i ≤
      k*(U.Y W t s + 2*e) + W.potential t + U.Y W t s / W.rate := by
  induction k generalizing t s π with
  | zero =>
    simp only [total_zero,Nat.cast_zero,zero_mul,zero_add]
    exact add_nonneg (W.pot_nn ht.1) (div_nonneg
      (add_nonneg (U.unit _ ⟨ht.1,ht.2.trans W.unit⟩ _).1 (div_pos ht.1 W.kp).le)
      W.rate_pos.le)
  | succ k ih =>
    rw [Machine.dev_total,Nat.cast_succ,joint_update]
    apply Law.upper
    intro b
    let p := joint (update (U.x t s) i (Law.dirac b))
    let f := fun a => (G.q s a).avg (U.Y W (U.next W t s a))
    let Z := U.overflow W t s
    have h₁ : p.avg f + p.avg Z ≤ U.Y W t s := U.super W hb he ht s b
    have h₂ : 0 ≤ p.avg Z := Law.lower _ fun a => W.excess_nn ht.1 _
    apply le_trans (b := p.avg fun a =>
      U.Y W t s + 2*e + W.potential t + Z a/W.rate +
      k*(f a+2*e) + f a/W.rate)
    · apply Law.mono
      intro a
      let u := U.next W t s a
      have h₃ := (G.q s a).mono fun z => ih (U.next_mem W hb he ht s a) z (tailReply π s a)
      simp only [Law.add,Law.const,Law.mul,Law.div] at h₃
      have h₄ : G.r s a i + W.potential u ≤ U.Y W t s + 2*e + W.potential t + Z a/W.rate :=
        U.reward W hb he ht s a
      change G.r s a i + (G.q s a).avg (fun z =>
          G.total k z (deviate ((U.policy W).policy (U.next W t s a)) i (tailReply π s a)) i) ≤ _
      unfold f
      unfold u at h₄
      linarith
    · simp only [Law.add,Law.const,Law.mul,Law.div]
      have h₃ := mul_le_mul_of_nonneg_left (show p.avg f ≤ U.Y W t s by linarith)
        (Nat.cast_nonneg (α := ℝ) k)
      have h₄ := div_le_div_of_nonneg_right h₁ W.rate_pos.le
      rw [add_div] at h₄
      linarith

end Curve

variable [∀ i, Nonempty (A i)]

theorem punish_one (hb : G.Normal) (i : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ : Behavior S A) (D : ℝ), 0 ≤ D ∧ ∀ s k (π : Reply S A i),
      G.total k s (deviate σ i π) i ≤ k * (G.level s i + ε) + D := by
  let e := min 1 (ε/4)
  have he : 0 < e := lt_min one_pos (by linarith)
  obtain ⟨U,hU⟩ := (level_spec hb i).2.2 e he
  obtain ⟨W⟩ := Scale.exists_scale U.cp U.degree he U.nonneg
  have hD := W.pot_nn W.tp
  have hd := W.rate_pos
  refine ⟨(U.policy W).policy W.T,W.potential W.T + (1+e)/W.rate,by positivity,
    fun s k π => ?_⟩
  apply (U.response W hb (min_le_left _ _) k ⟨W.tp,le_rfl⟩ s π).trans
  have ht : W.T ∈ Ioc (0:ℝ) 1 := ⟨W.tp,W.unit⟩
  have hy : U.Y W W.T s ≤ 1+e := add_le_add (U.unit _ ht s).2 W.init
  have hv : U.Y W W.T s + 2*e ≤ G.level s i + ε := by
    unfold Curve.Y
    linarith [W.init,hU W.T ht s,show e ≤ ε/4 from min_le_right _ _]
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) k),
    div_le_div_of_nonneg_right hy hd.le]

/-- Uniform upper punishment for all players of a finite normalized
stochastic game, using independent behavioral randomization. -/
theorem upper_level (hb : G.Normal) : G.UpperPunishment G.level := by
  intro ε hε
  choose σ D _ h using fun i => punish_one hb i hε
  obtain ⟨M,hM,hD⟩ := finite_bound D
  exact ⟨σ,M,hM,fun s i k π => (h i s k π).trans (add_le_add le_rfl (hD i))⟩

end SG.Game
end
end

/-! ## GameTheory.Punishment.Level -/
section
/-! Passing to the limit in the lower one-step inequality, terminal
values, and comparison upon declaring further states terminal. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG

theorem Law.tendsto_avg {B Z : Type} [Fintype B] (p : Law B) {l : Filter Z}
    {f : Z → B → ℝ} {g : B → ℝ} (h : ∀ b, Tendsto (fun z => f z b) l (𝓝 (g b))) :
    Tendsto (fun z => p.avg (f z)) l (𝓝 (p.avg g)) :=
  tendsto_finset_sum _ (fun b _ => (h b).const_mul _)

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  [∀ i, Nonempty (A i)]

theorem step_limit (hb : G.Normal) (i : I) (s : S) (x : Profile A) (b : A i) :
    Tendsto (fun l => G.step i l (G.value i l) s x b) (𝓝[>] (0:ℝ))
      (𝓝 ((joint (update x i (Law.dirac b))).avg (fun a => (G.q s a).avg fun t => G.level t i))) := by
  apply Law.tendsto_avg
  intro a
  have h : Tendsto (fun l : ℝ => l) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hq := (G.q s a).tendsto_avg (f := G.value i) (g := fun t => G.level t i) (value_limit hb i)
  simpa only [zero_mul,sub_zero,one_mul,zero_add] using
    (h.mul_const (G.r s a i)).add ((tendsto_const_nhds (x := (1:ℝ))).sub h |>.mul hq)

theorem lower_level (hb : G.Normal) : G.LowerStep G.level := by
  intro s x i
  by_contra! hn
  have h : ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ b, G.step i l (G.value i l) s x b < G.value i l s :=
    eventually_all.mpr fun b =>
      (step_limit hb i s x b).eventually_lt (value_limit hb i s) (hn b)
  obtain ⟨l,hh,hl⟩ := (h.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨b,hb⟩ := ((value_spec hb i (Ioc_subset_Icc_self hl)).2 s).2 x
  exact (hh b).not_le hb

theorem terminal_value (hb : G.Normal) {s : S} {v : I → ℝ} (hs : G.Terminal s v)
    (i : I) {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1) : G.value i l s = v i := by
  have hh := (value_spec hb i (Ioc_subset_Icc_self hl)).2 s
  obtain ⟨x,hx⟩ := hh.1
  obtain ⟨b,hb⟩ := hh.2 x
  have heq : G.step i l (G.value i l) s x b = G.value i l s := le_antisymm (hx b) hb
  simp only [step,fun a => (hs a).2 i,fun a => (hs a).1,Law.dirac_avg,Law.const] at heq
  apply mul_left_cancel₀ hl.1.ne'
  linarith

theorem terminal_level (hb : G.Normal) {s : S} {v : I → ℝ} (hs : G.Terminal s v) :
    G.level s = v := by
  funext i
  apply tendsto_nhds_unique (value_limit hb i s)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with l hl
  exact (terminal_value hb hs i hl).symm

theorem levels_terminal (hb : G.Normal) {T : Set S} (ht : G.AbsorbingOn T) :
    G.Terminals T G.level := by
  intro s hs
  obtain ⟨v,hv⟩ := ht s hs
  rw [terminal_level hb hv]
  exact hv

theorem value_freeze_le (hb : G.Normal) {B : Set S} {y : S → I → ℝ}
    (hy : (G.freeze B y).Normal) (i : I) {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ t ∈ B, G.value i l t ≤ y t i + D)
    (s : S) : G.value i l s ≤ (G.freeze B y).value i l s + D := by
  let H := G.freeze B y
  let u := G.value i l
  let v := H.value i l
  obtain ⟨z,_,hz⟩ := univ.exists_max_image (fun z => u z - v z) ⟨s,mem_univ _⟩
  have hm (t) : u t - v t ≤ u z - v z := hz t (mem_univ _)
  apply sub_le_iff_le_add'.mp
  apply (hm s).trans
  by_cases h₀ : z ∈ B
  · have he : v z = y z i := terminal_value hy (G.freeze_in h₀) i hl
    rw [he]
    exact sub_le_iff_le_add'.mpr (h z h₀)
  · obtain ⟨x,hx⟩ := ((value_spec hy i (Ioc_subset_Icc_self hl)).2 z).1
    obtain ⟨b,hb⟩ := ((value_spec hb i (Ioc_subset_Icc_self hl)).2 z).2 x
    have hh : G.step i l v z x b ≤ v z := by
      have h₁ : H.step i l v z x b ≤ v z := hx b
      simpa only [H,step,fun a => (G.freeze_out (y := y) h₀ a).1,
        fun a => (G.freeze_out (y := y) h₀ a).2] using h₁
    change u z ≤ G.step i l u z x b at hb
    have h₂ := step_diff hl.2 hm G z x b
    apply le_trans _ hD
    apply nonpos_of_mul_nonpos_right _ hl.1
    linarith

theorem level_freeze_le (hb : G.Normal) {B : Set S} {y : S → I → ℝ}
    (hy : (G.freeze B y).Normal) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ t ∈ B, ∀ i, G.level t i ≤ y t i + D) (s : S) (i : I) :
    G.level s i ≤ (G.freeze B y).level s i + D := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hh : ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ t, G.value i l t < G.level t i + ε :=
    eventually_all.mpr fun t =>
      (value_limit hb i t).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have hv := value_limit hb i s
  have hw := value_limit hy i s
  apply le_of_tendsto_of_tendsto hv ((hw.add_const D).add_const ε)
  filter_upwards [hh,Ioc_mem_nhdsGT zero_lt_one] with l hl hl'
  have hsmall (t) (ht : t ∈ B) : G.value i l t ≤ y t i + (D+ε) := by
    linarith [hl t,h t ht i]
  rw [add_assoc]
  exact value_freeze_le hb hy i hl' (add_nonneg hD hε.le) hsmall s

end Game
end SG
end
end

/-! ## GameTheory.General.Reduction -/
section
/-! The exact remaining premise for the multistate existence result. -/
noncomputable section
open Set Function
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] [Nonempty I] (G : Game S A)

theorem uniform_of_alternative
    (alt : ∀ H : Game S A, H.Normal → ∀ T, H.AbsorbingOn T → H.Alternative T H.level) :
    G.HasUniform := by
  apply G.uniform_of_data
  intro H hb T ht
  exact ⟨H.level,level_within hb,levels_terminal hb ht,lower_level hb,upper_level hb,alt H hb T ht⟩

end SG.Game
end
end

/-! ## GameTheory.Alternative.Stability -/
section
/-! Compactness in the finite-data alternative. Approximate tests and
communication for arbitrarily small errors give a live witness. Each
graph used in the conclusion is taken at a finite approximation. The
limiting products themselves may lose edges. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG

theorem infinite_subseq {B : Type} [Finite B] (b : ℕ → B) :
    ∃ (c : B) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, b (φ n) = c := by
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber b
  have hh : (b ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
  refine ⟨c,Nat.exists_strictMono_subsequence (P := fun n => b n = c) (fun N => ?_)⟩
  obtain ⟨n,hn,hN⟩ := hh.exists_gt N
  exact ⟨n,hN,hn⟩

variable {Z : Type} {l : Filter Z} {B₀ : Type} [Fintype B₀]

theorem Law.tendsto_coord {p : Z → Law B₀} {q : Law B₀} (h : Tendsto p l (𝓝 q)) (b : B₀) :
    Tendsto (fun z => (p z).val b) l (𝓝 (q.val b)) :=
  ((continuous_apply b).comp continuous_subtype_val).continuousAt.tendsto.comp h

theorem Law.tendsto {p : Z → Law B₀} {q : Law B₀} (h : Tendsto p l (𝓝 q))
    {f : Z → B₀ → ℝ} {g : B₀ → ℝ} (hf : ∀ b, Tendsto (fun z => f z b) l (𝓝 (g b))) :
    Tendsto (fun z => (p z).avg (f z)) l (𝓝 (q.avg g)) :=
  tendsto_finset_sum _ fun b _ => (Law.tendsto_coord h _).mul (hf b)

theorem Law.tendsto_fixed {p : Z → Law B₀} {q : Law B₀} (h : Tendsto p l (𝓝 q)) (f : B₀ → ℝ) :
    Tendsto (fun z => (p z).avg f) l (𝓝 (q.avg f)) :=
  Law.tendsto h fun _ => tendsto_const_nhds

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

theorem joint_limit {x : Z → Profile A} {y : Profile A} (h : Tendsto x l (𝓝 y)) :
    Tendsto (fun z => joint (x z)) l (𝓝 (joint y)) :=
  continuous_joint.continuousAt.tendsto.comp h

omit [Fintype I] in
theorem update_limit {x : Z → Profile A} {y : Profile A} (h : Tendsto x l (𝓝 y))
    (i : I) (b : Law (A i)) :
    Tendsto (fun z => update (x z) i b) l (𝓝 (update y i b)) :=
  (continuous_update i).continuousAt.tendsto.comp (h.prodMk_nhds tendsto_const_nhds)

namespace Game
variable (G : Game S A) {B T : Set S} {m : S → I → ℝ}

def income (x : S → Profile A) (p : Law S) (i : I) :=
  p.avg (fun s => (joint (x s)).avg fun a => G.r s a i)

def ApproxLive (B : Set S) (m : S → I → ℝ) (e : ℝ) : Prop :=
  ∃ (x : S → Profile A) (p : Law S), (∀ s, 0 < p.val s → s ∈ B) ∧
    G.Invariant x p ∧ (∀ s ∈ B, G.Legal B m (G.income x p) e s (x s)) ∧
    G.Communicates B m (G.income x p) e

theorem income_limit {x : Z → S → Profile A} {y : S → Profile A}
    {p : Z → Law S} {q : Law S} (h : Tendsto x l (𝓝 y)) (h' : Tendsto p l (𝓝 q)) :
    Tendsto (fun z => G.income (x z) (p z)) l (𝓝 (G.income y q)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact Law.tendsto h' fun s =>
    Law.tendsto_fixed (joint_limit (tendsto_pi_nhds.mp h s)) _

variable {G}

theorem Legal.weaken {v w : I → ℝ} {e d : ℝ} {s : S} {x : Profile A}
    (h : G.Legal B m v e s x) (hl : ∀ i, v i + e ≤ w i + d) :
    G.Legal B m w d s x := ⟨h.1,fun i b => (h.2 i b).trans (hl i)⟩

theorem Communicates.weaken {v w : I → ℝ} {e d : ℝ}
    (h : G.Communicates B m v e) (hl : ∀ i, v i + e ≤ w i + d) :
    G.Communicates B m w d := by
  intro s hs t ht
  apply Relation.ReflTransGen.mono _ (h s hs t ht)
  rintro a b ⟨ha,x,hx,hb⟩
  exact ⟨ha,x,hx.weaken hl,hb⟩

theorem approximate_limit {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, G.ApproxLive B m (e n)) : ∃ v, G.Live B m v := by
  choose x p hs hi hl hc using h
  obtain ⟨⟨y,q⟩,_,φ,hφ,hlim⟩ := isCompact_univ.isSeqCompact
    (fun n => mem_univ (x n,p n))
  have hx : Tendsto (fun n => x (φ n)) atTop (𝓝 y) := continuous_fst.continuousAt.tendsto.comp hlim
  have hp : Tendsto (fun n => p (φ n)) atTop (𝓝 q) := continuous_snd.continuousAt.tendsto.comp hlim
  have hq (s) (h₀ : 0 < q.val s) : s ∈ B := by
    obtain ⟨n,hn⟩ := ((Law.tendsto_coord hp s).eventually (lt_mem_nhds h₀)).exists
    exact hs _ _ hn
  obtain ⟨u,hu⟩ := q.exists_pos
  have hv := G.income_limit hx hp
  have ht (i : I) : Tendsto (fun n => G.income (x (φ n)) (p (φ n)) i + e (φ n)) atTop
      (𝓝 (G.income y q i)) := by
    simpa only [add_zero] using ((tendsto_pi_nhds.mp hv i).add (he.comp hφ.tendsto_atTop))
  refine ⟨G.income y q,⟨u,hq _ hu⟩,?_,y,q,hq,?_,?_,fun i => rfl⟩
  · intro d hd
    have h' : ∀ᶠ n in atTop, ∀ i,
        G.income (x (φ n)) (p (φ n)) i + e (φ n) ≤ G.income y q i + d :=
      eventually_all.mpr fun i => (ht i).eventually (ge_mem_nhds (lt_add_of_pos_right _ hd))
    obtain ⟨n,hn⟩ := h'.exists
    exact (hc (φ n)).weaken hn
  · intro f
    have h' (s) : Tendsto (fun n => (G.trans s (x (φ n) s)).avg f) atTop
        (𝓝 ((G.trans s (y s)).avg f)) := by
      simp only [trans_avg]
      exact Law.tendsto_fixed (joint_limit (tendsto_pi_nhds.mp hx s)) _
    have h₁ := Law.tendsto hp (f := fun n s => (G.trans s (x (φ n) s)).avg f)
      (g := fun s => (G.trans s (y s)).avg f) h'
    exact tendsto_nhds_unique h₁ ((Law.tendsto_fixed hp f).congr'
      (Eventually.of_forall fun n => (hi _ f).symm))
  · intro s h₀
    have h' := tendsto_pi_nhds.mp hx s
    constructor
    · intro a ha t hq
      obtain ⟨n,hn⟩ := ((Law.tendsto_coord (joint_limit h') a).eventually (lt_mem_nhds ha)).exists
      exact (hl (φ n) s h₀).1 a hn t hq
    · intro i b
      rw [add_zero]
      have hb := Law.tendsto_fixed (joint_limit (update_limit h' i (Law.dirac b)))
        (fun a => (G.q s a).avg fun t => m t i)
      exact le_of_tendsto_of_tendsto hb (ht i)
        (Eventually.of_forall fun n => (hl (φ n) s h₀).2 i b)

theorem no_live_gap (h : ¬ G.StaysSome T m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B ⊆ Tᶜ, ¬ G.ApproxLive B m δ := by
  by_contra! hh
  choose B hB hx using fun n => hh _ (halfSequence n).1
  obtain ⟨D,φ,hφ,hd⟩ := infinite_subseq B
  have hu (n) : G.ApproxLive D m (1/((φ n:ℝ)+1)) := hd n ▸ hx (φ n)
  obtain ⟨v,hv⟩ := approximate_limit (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) hu
  exact h ⟨D,hd 0 ▸ hB (φ 0),v,hv⟩

end Game
end SG
end
end

/-! ## GameTheory.Alternative.PlanLaw -/
section
/-! Expectation algebra for finite public plans. A deviating plan is
itself a public plan with the prescribed coordinate changed at every
history. When a set B is frozen in a reduced game, the original game
can run the plan to its first entry into B, then append a new plan. -/
noncomputable section
open Set Function Finset
open scoped Classical
namespace SG.Plan
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A) (P : Plan S A) (s : S)

def replace (i : I) : Plan S A → S → Reply S A i → Plan S A
  | stop,_,_ => stop
  | play x tail,s,π => play (update x i (π [] s)) fun a t =>
    replace i (tail a t) t (tailReply π s a)

theorem response_mean (i : I) (π : Reply S A i) (f : S → ℝ) :
    P.response G s i π f = (P.replace i s π).mean G s f := by
  induction P generalizing s π with
  | stop => rfl
  | play x tail ih => simp only [response_play,ih,replace,mean_play]

theorem mean_mono {f g : S → ℝ} (h : ∀ t, f t ≤ g t) :
    P.mean G s f ≤ P.mean G s g := by
  induction P generalizing s with
  | stop => exact h s
  | play x tail ih =>
    rw [mean_play,mean_play]
    exact Law.mono _ fun a => Law.mono _ fun t => ih a t t

theorem mean_const (c : ℝ) : P.mean G s (fun _ => c) = c := by
  induction P generalizing s with
  | stop => rfl
  | play x tail ih => simp only [mean_play,ih,Law.const]

theorem mean_add (f g : S → ℝ) :
    P.mean G s (fun t => f t + g t) = P.mean G s f + P.mean G s g := by
  induction P generalizing s with
  | stop => rfl
  | play x tail ih => simp only [mean_play,ih,Law.add]

theorem mean_sub (f g : S → ℝ) :
    P.mean G s (fun t => f t - g t) = P.mean G s f - P.mean G s g := by
  induction P generalizing s with
  | stop => rfl
  | play x tail ih => simp only [mean_play,ih,Law.sub]

theorem mean_mul (c : ℝ) (f : S → ℝ) :
    P.mean G s (fun t => c * f t) = c * P.mean G s f := by
  induction P generalizing s with
  | stop => rfl
  | play x tail ih => simp only [mean_play,ih,Law.mul]

theorem mean_abs {f g : S → ℝ} (h : ∀ t, |f t| ≤ g t) :
    |P.mean G s f| ≤ P.mean G s g := by
  rw [abs_le]
  constructor
  · have hh := P.mean_mono G s (f := fun t => 0 - g t) (g := f)
      (fun t => by simpa only [zero_sub] using (abs_le.mp (h t)).1)
    rwa [mean_sub,mean_const,zero_sub] at hh
  · exact P.mean_mono G s (fun t => (abs_le.mp (h t)).2)

theorem mean_terminal {v : I → ℝ} (h : G.Terminal s v) (f : S → ℝ) :
    P.mean G s f = f s := by
  induction P with
  | stop => rfl
  | play x tail ih => simp only [mean_play,fun a => (h a).1,Law.dirac_avg,ih,Law.const]

theorem response_terminal {v : I → ℝ} (h : G.Terminal s v)
    (i : I) (π : Reply S A i) (f : S → ℝ) : P.response G s i π f = f s := by
  rw [response_mean,mean_terminal G _ _ h]

def reopen (B : Set S) (Q : S → Plan S A) : Plan S A → S → Plan S A
  | stop,s => if s ∈ B then Q s else stop
  | play x tail,s => if s ∈ B then Q s else play x fun a t => reopen B Q (tail a t) t

theorem reopen_mean (B : Set S) (y : S → I → ℝ) (Q : S → Plan S A) (f : S → ℝ) :
    (P.reopen B Q s).mean G s f = P.mean (G.freeze B y) s
      (fun t => if t ∈ B then (Q t).mean G t f else f t) := by
  induction P generalizing s with
  | stop =>
    rw [reopen,mean_stop]
    split <;> rfl
  | play x tail ih =>
    by_cases hs : s ∈ B
    · rw [reopen,if_pos hs,mean_terminal _ _ _ (G.freeze_in hs),if_pos hs]
    · simp only [reopen,if_neg hs,mean_play,fun a => (G.freeze_out (y := y) hs a).2,ih]

theorem reopen_bound (B : Set S) (y : S → I → ℝ) (Q : S → Plan S A) (i : I)
    (π : Reply S A i) {f g : S → ℝ}
    (hin : ∀ t ∈ B, ∀ ρ : Reply S A i, (Q t).response G t i ρ f ≤ g t)
    (hout : ∀ t ∉ B, f t ≤ g t) :
    (P.reopen B Q s).response G s i π f ≤ P.response (G.freeze B y) s i π g := by
  induction P generalizing s π with
  | stop =>
    rw [reopen,response_stop]
    split
    next hs => exact hin s hs π
    next hs => exact hout s hs
  | play x tail ih =>
    by_cases hs : s ∈ B
    · rw [reopen,if_pos hs,response_terminal _ _ _ (G.freeze_in hs)]
      exact hin s hs π
    · simp only [reopen,if_neg hs,response_play,fun a => (G.freeze_out (y := y) hs a).2]
      exact Law.mono _ fun a => Law.mono _ fun t => ih a t t _

theorem credit_ge [∀ i, Nonempty (A i)] {m : S → I → ℝ} (hl : G.LowerStep m)
    {e : ℝ} (h : ∀ i (π : Reply S A i),
      P.response G s i π (fun t => m t i) ≤ P.credit G s m i + e) (i : I) :
    m s i ≤ P.credit G s m i + e := by
  obtain ⟨π,hπ⟩ := P.response_lower G hl s i
  exact hπ.trans (h i π)

end SG.Plan
end
end

/-! ## GameTheory.Alternative.Affine -/
section
/-! Affine normalization of the alternative itself. Terminal reductions
may touch the edge of the unit cube. Induction can still normalize every
new game into the interior before applying the structural argument. -/
noncomputable section
open Function Set Filter Topology
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I]
  [DecidableEq I] [Fintype S]

structure Rescale (G H : Game S A) (a b : ℝ) : Prop where
  pos : 0 < a
  same : H.q = G.q
  eqn : ∀ s x i, H.r s x i = b + a*G.r s x i
  orig : G.Normal
  dest : H.Normal

namespace Rescale
variable {G H : Game S A} {a b : ℝ} (h : G.Rescale H a b) {T : Set S}
include h

theorem step (i : I) (l : ℝ) (u : S → ℝ) (s : S) (x : Profile A) (d : A i) :
    H.step i l (fun t => b + a*u t) s x d = b + a*G.step i l u s x d := by
  simp only [Game.step,h.same,h.eqn,Law.add,Law.const,Law.mul]
  ring

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem absorb (ht : G.AbsorbingOn T) : H.AbsorbingOn T := by
  intro s hs
  obtain ⟨v,hv⟩ := ht s hs
  exact ⟨fun i => b + a*v i,fun x => ⟨by rw [h.same,(hv x).1],
    fun i => by rw [h.eqn,(hv x).2 i]⟩⟩

theorem mean (P : Plan S A) (s : S) (f : S → ℝ) : P.mean H s f = P.mean G s f := by
  induction P generalizing s with
  | stop => rfl
  | play x u ih => simp only [Plan.mean_play,h.same,ih]

variable [∀ i, Nonempty (A i)]

theorem value (i : I) {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1) (s : S) :
    H.value i l s = b + a*G.value i l s := by
  let v := fun t => b + a*G.value i l t
  have hu := (value_spec h.orig i (Ioc_subset_Icc_self hl)).2
  have hw := (value_spec h.dest i (Ioc_subset_Icc_self hl)).2
  have hv : H.Bellman i l v := by
    intro t
    obtain ⟨⟨x,hx⟩,hy⟩ := hu t
    constructor
    · refine ⟨x,fun d => ?_⟩
      unfold v
      rw [h.step]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hx d) h.pos.le)
    · intro x
      obtain ⟨d,hd⟩ := hy x
      refine ⟨d,?_⟩
      unfold v
      rw [h.step]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd h.pos.le)
  have cmp {u w} (h₁ : H.Bellman i l u) (h₂ : H.Bellman i l w) : u s ≤ w s := by
    obtain ⟨x,hx⟩ := h₂.rivals
    exact h₁.le_best hl hx s
  exact le_antisymm (cmp hw hv) (cmp hv hw)

theorem level (s : S) (i : I) : H.level s i = b + a*G.level s i := by
  apply tendsto_nhds_unique (value_limit h.dest i s)
  apply ((value_limit h.orig i s).const_mul a |>.const_add b).congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with l hl
  exact (h.value i hl s).symm

theorem credit (P : Plan S A) (s : S) (i : I) :
    P.credit H s H.level i = b + a*P.credit G s G.level i := by
  simp only [Plan.credit,h.level,h.mean,Plan.mean_add,Plan.mean_const,Plan.mean_mul]

theorem exits (ht : H.Exits T H.level) : G.Exits T G.level := by
  intro s e he
  let d := min e (a*e)
  obtain ⟨P,hP,hd⟩ := ht s d (lt_min he (mul_pos h.pos he))
  refine ⟨P,by rw [← h.mean]; exact hP.trans (min_le_left _ _),fun i π => ?_⟩
  specialize hd i π
  rw [Plan.response_mean] at hd ⊢
  change (P.replace i s π).credit H s H.level i ≤ _ at hd
  rw [h.credit,h.credit] at hd
  change (P.replace i s π).credit G s G.level i ≤ _
  apply le_of_mul_le_mul_left _ h.pos
  linarith [show d ≤ a*e from min_le_right _ _]

theorem legal {B : Set S} {s : S} {x : Profile A} {e : ℝ} {v : I → ℝ}
    (hl : H.Legal B H.level (fun i => b + a*v i) (a*e) s x) :
    G.Legal B G.level v e s x := by
  refine ⟨fun u hu t ht => hl.1 _ hu _ (by rw [h.same]; exact ht),fun i d => ?_⟩
  have h' := hl.2 i d
  simp only [h.same,h.level,Law.add,Law.const,Law.mul] at h'
  apply le_of_mul_le_mul_left _ h.pos
  linarith

theorem live (ht : H.StaysSome T H.level) : G.StaysSome T G.level := by
  obtain ⟨B,hB,w,hn,hc,x,p,hp,hi,hl,hr⟩ := ht
  let v := G.income x p
  have heq : w = fun i => b+a*v i := by
    funext i
    rw [← hr i]
    simp only [h.eqn,Law.add,Law.const,Law.mul]
    rfl
  subst w
  refine ⟨B,hB,v,hn,?_,x,p,hp,?_,?_,fun i => rfl⟩
  · intro e he s hs t ht
    apply Relation.ReflTransGen.mono _ (hc _ (mul_pos h.pos he) s hs t ht)
    rintro u z ⟨hu,y,hy,hz⟩
    exact ⟨hu,y,h.legal hy,by simpa only [trans,h.same] using hz⟩
  · intro f
    simpa only [trans,h.same] using hi f
  · intro s hs
    apply h.legal
    rw [mul_zero]
    exact hl s hs

theorem alternative (ht : H.Alternative T H.level) : G.Alternative T G.level :=
  ht.imp h.live h.exits

end Rescale
end SG.Game
end
end

/-! ## GameTheory.Alternative.Cut -/
section
/-! Terminal reductions in the induction proving the alternative. If a
live witness is impossible, the reduced games have exit plans uniformly
over all sufficiently accurate replacement credits. -/
noncomputable section
open Function Set
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  {T B D : Set S} {y : S → I → ℝ} {e : ℝ}

theorem trans_freeze {s : S} (hs : s ∉ D) (x : Profile A) :
    (G.freeze D y).trans s x = G.trans s x := by
  apply Subtype.ext
  funext t
  simp only [trans,fun a => (G.freeze_out (y := y) hs a).2]

theorem freeze_legal {s : S} {v : I → ℝ} {m m' : S → I → ℝ} {x : Profile A} {d : ℝ}
    (hs : s ∉ D) (hm : ∀ t i, m t i ≤ m' t i + e)
    (h : (G.freeze D y).Legal B m' v d s x) : G.Legal B m v (d+e) s x := by
  constructor
  · intro a ha t ht
    exact h.1 a ha t (by rw [(G.freeze_out hs a).2]; exact ht)
  · intro i b
    apply le_trans (b := (joint (update x i (Law.dirac b))).avg
      (fun a => ((G.freeze D y).q s a).avg fun t => m' t i + e))
    · apply Law.mono
      intro a
      rw [(G.freeze_out hs a).2]
      exact Law.mono _ fun t => hm _ _
    simp only [Law.add,Law.const,← add_assoc]
    exact add_le_add (h.2 i b) le_rfl

variable [∀ i, Nonempty (A i)]

theorem approximate_of_freeze (hb : G.Normal) (hy : (G.freeze D y).Normal)
    (he : 0 ≤ e) (hh : ∀ t ∈ D, ∀ i, G.level t i ≤ y t i + e) (hB : B ⊆ Dᶜ)
    {v : I → ℝ} (hv : (G.freeze D y).Live B (G.freeze D y).level v) {δ : ℝ} (hδ : e < δ) :
    G.ApproxLive B G.level δ := by
  let H := G.freeze D y
  obtain ⟨_,hconn,x,p,hp,hi,hl,hr⟩ := hv
  have hcmp := level_freeze_le hb hy he hh
  have heq : G.income x p = v := by
    funext i
    rw [← hr i]
    apply Law.cong
    intro s hs
    simp only [fun a => (G.freeze_out (y := y) (hB (hp s hs)) a).1]
  refine ⟨x,p,hp,?_,?_,?_⟩
  · intro f
    rw [← hi f]
    apply Law.cong
    intro s hs
    rw [trans_freeze (hB (hp s hs))]
  · intro s hs
    rw [heq]
    exact (freeze_legal (hB hs) hcmp (hl s hs)).weaken (fun i => by linarith)
  · rw [heq]
    intro s hs t ht
    apply Relation.ReflTransGen.mono _ (hconn (δ-e) (sub_pos.mpr hδ) s hs t ht)
    rintro u z ⟨hu,w,hw,hz⟩
    rw [trans_freeze (hB hu)] at hz
    exact ⟨hu,w,(freeze_legal (hB hu) hcmp hw).weaken (fun i => by linarith),hz⟩

def closeAt (G : Game S A) (t : S) (y : I → ℝ) : Game S A := G.freeze {t} (fun _ => y)

omit [∀ i, Nonempty (A i)] [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem close_normal (hb : G.Normal) (t : S) {y : I → ℝ} (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) :
    (G.closeAt t y).Normal := G.freeze_normal hb (fun _ _ => hy)

theorem level_close (hb : G.Normal) {t : S} {y : I → ℝ} (hy : ∀ i, y i ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ e) (hd : ∀ i, G.level t i ≤ y i + e) (s : S) (i : I) :
    G.level s i ≤ (G.closeAt t y).level s i + e :=
  level_freeze_le hb (close_normal hb t hy) he
    (by intro s hs; rw [Set.mem_singleton_iff.mp hs]; exact hd) s i

theorem close_value (hb : G.Normal) (t : S) {y : I → ℝ} (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) :
    (G.closeAt t y).level t = y :=
  terminal_level (close_normal hb t hy) (G.freeze_in (mem_singleton t))

def Cuts (G : Game S A) (T : Set S) (δ : ℝ) : Prop :=
  ∀ t ∉ T, ∀ y : I → ℝ, (∀ i, y i ∈ Icc (0:ℝ) 1) → (∀ i, G.level t i ≤ y i + δ) →
    (G.closeAt t y).Exits (T ∪ {t}) (G.closeAt t y).level

def Smaller (G : Game S A) (T : Set S) : Prop :=
  ∀ t ∉ T, ∀ y : I → ℝ, (∀ i, y i ∈ Icc (0:ℝ) 1) →
    (G.closeAt t y).Alternative (T ∪ {t}) (G.closeAt t y).level

theorem cuts (hb : G.Normal) (no : ¬ G.StaysSome T G.level) (ih : G.Smaller T) :
    ∃ δ : ℝ, 0 < δ ∧ G.Cuts T δ := by
  obtain ⟨a,ha,hh⟩ := no_live_gap no
  refine ⟨a/2,half_pos ha,fun t ht y hy hd => ?_⟩
  rcases ih t ht y hy with ⟨B,hB,v,hv⟩|h
  · have hn : B ⊆ ({t} : Set S)ᶜ := fun z hz h => hB hz (Or.inr h)
    have h' : B ⊆ Tᶜ := fun z hz h => hB hz (Or.inl h)
    apply (hh B h' _).elim
    exact approximate_of_freeze hb (close_normal hb t hy) (half_pos ha).le
      (by intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hd) hn hv (by linarith)
  · exact h

end SG.Game
end
end

/-! ## GameTheory.Alternative.Calls -/
section
/-! Limiting calls to a live state. Although the limiting law is useful
for algebra, implementation always chooses an ordinary finite plan and
runs its public prescriptions. No limiting lottery is available. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

namespace Plan
variable (G : Game S A) (P : Plan S A) (s : S)

theorem mean_sum {B : Type} [Fintype B] (f : B → S → ℝ) :
    P.mean G s (fun t => ∑ b, f b t) = ∑ b, P.mean G s (f b) := by
  induction P generalizing s with
  | stop => rfl
  | play x tail ih =>
    simp only [mean_play,ih]
    rw [← Law.sum (joint x) univ (fun b a => (G.q s a).avg
      (fun t => (tail a t).mean G t (f b)))]
    apply Law.cong
    intro a _
    exact Law.sum _ _ (fun b t => (tail a t).mean G t (f b))

def endpoint : Law S :=
  ⟨fun z => P.mean G s (fun t => (Law.dirac t).val z),by
    intro z
    exact (P.mean_range G s (u := fun t => (Law.dirac t).val z)
      (l := 0) (h := 1) (fun t => ⟨(Law.dirac t).nn z,(Law.dirac t).le_one z⟩)).1, by
    rw [← mean_sum G P s (fun z t => (Law.dirac t).val z)]
    simp only [Law.mass,mean_const]⟩

theorem endpoint_avg (f : S → ℝ) : (P.endpoint G s).avg f = P.mean G s f := by
  have hh (t) : ∑ z, f z * (Law.dirac t).val z = f t := by simp [Law.dirac]
  change (∑ z, P.mean G s (fun t => (Law.dirac t).val z) * f z) = _
  simp only [mul_comm _ (f _),← mean_mul]
  rw [← mean_sum G P s (fun z t => f z * (Law.dirac t).val z)]
  simp only [hh]

def Covers (T : Set S) (v : I → ℝ) (D : ℝ) (E : I → ℝ) : Prop :=
  P.mean G s (failAt T) ≤ D ∧
  (∀ i, |P.credit G s G.level i - v i| ≤ D) ∧
  ∀ i (π : Reply S A i), P.response G s i π (fun t => G.level t i) ≤ v i + E i

end Plan

namespace Game
variable (G : Game S A)

/-- A limiting distribution of accurate public plans. -/
def EndLaw (T : Set S) (s : S) (p : Law S) : Prop :=
  (∀ t, 0 < p.val t → t ∈ T) ∧
  ∃ (P : ℕ → Plan S A) (d : ℕ → ℝ),
    Tendsto (fun n => (P n).endpoint G s) atTop (𝓝 p) ∧ Tendsto d atTop (𝓝 0) ∧
    ∀ n i (π : Reply S A i), (P n).response G s i π (fun t => G.level t i) ≤
      (P n).credit G s G.level i + d n

variable {G} {T : Set S} {s t : S} {y : I → ℝ} {p : Law S} {δ e : ℝ}

theorem ExitsAt.endLaw (h : G.ExitsAt T G.level s) : ∃ p, G.EndLaw T s p := by
  let d := fun n : ℕ => (1:ℝ)/(n+1:ℝ)
  choose P hf hd using fun n => h _ (halfSequence n).1
  obtain ⟨p,_,φ,hφ,hl⟩ := isCompact_univ.isSeqCompact
    (fun n => mem_univ ((P n).endpoint G s))
  have h₀ : Tendsto (d ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨p,?_,P ∘ φ,d ∘ φ,hl,h₀,fun n => hd (φ n)⟩
  have hzero : p.avg (failAt T) ≤ 0 := by
    apply le_of_tendsto_of_tendsto (Law.tendsto_fixed hl (failAt T)) h₀
    apply Eventually.of_forall
    intro n
    change ((P (φ n)).endpoint G s).avg _ ≤ _
    rw [Plan.endpoint_avg]
    exact hf _
  intro t ht
  by_contra hn
  exact hzero.not_lt (p.pos_term (f := failAt T) (fun z => (failAt_range T z).1)
    ht (by simp [failAt,hn]))

theorem EndLaw.approx (h : G.EndLaw T s p) {Z : Type} [Fintype Z]
    (f : Z → S → ℝ) (he : 0 < e) :
    ∃ P : Plan S A, (∀ z, |P.mean G s (f z) - p.avg (f z)| ≤ e) ∧
      ∀ i (π : Reply S A i), P.response G s i π (fun t => G.level t i) ≤
        p.avg (fun t => G.level t i) + e := by
  obtain ⟨_,P,d,hl,hd,hr⟩ := h
  have hc (g : S → ℝ) : Tendsto (fun n => (P n).mean G s g) atTop (𝓝 (p.avg g)) := by
    simpa only [Plan.endpoint_avg] using Law.tendsto_fixed hl g
  have hh : ∀ᶠ n in atTop, ∀ z, |(P n).mean G s (f z) - p.avg (f z)| ≤ e := by
    apply eventually_all.mpr
    intro z
    filter_upwards [Metric.tendsto_nhds.mp (hc (f z)) e he] with _ hn
    rw [Real.dist_eq] at hn; exact hn.le
  have hv : ∀ᶠ n in atTop, ∀ i, (P n).credit G s G.level i + d n ≤
      p.avg (fun t => G.level t i) + e := by
    apply eventually_all.mpr
    intro i
    have ht := (hc (fun t => G.level t i)).add hd
    rw [add_zero] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ he))
  obtain ⟨n,hn,hn'⟩ := (hh.and hv).exists
  exact ⟨P n,hn,fun i π => (hr n i π).trans (hn' i)⟩

theorem EndLaw.lower [∀ i, Nonempty (A i)] (hb : G.Normal) (h : G.EndLaw T s p) (i : I) :
    G.level s i ≤ p.avg (fun t => G.level t i) := by
  obtain ⟨_,P,d,hl,hd,hr⟩ := h
  have hc := (Law.tendsto_fixed hl (fun t => G.level t i)).add hd
  rw [add_zero] at hc
  apply ge_of_tendsto hc
  exact Eventually.of_forall fun n => by
    rw [Plan.endpoint_avg]
    exact (P n).credit_ge G s (lower_level hb) (hr n) i

def Call (G : Game S A) (T : Set S) (s t : S) (y : I → ℝ) (p : Law S) :=
  t ∉ T ∧ (∀ i, y i ∈ Icc (0:ℝ) 1) ∧ (G.closeAt t y).EndLaw (T ∪ {t}) s p

def price (G : Game S A) (t : S) (z : I → ℝ) (u : S) :=
  if u = t then z else G.level u

def output (G : Game S A) (p : Law S) (t : S) (z : I → ℝ) (i : I) :=
  p.avg fun u => G.price t z u i

theorem Cuts.call (h : G.Cuts T δ) (ht : t ∉ T) (hy : ∀ i, y i ∈ Icc (0:ℝ) 1)
    (hd : ∀ i, G.level t i ≤ y i + δ) (s : S) : ∃ p, G.Call T s t y p := by
  obtain ⟨p,hp⟩ := (h t ht y hy hd s).endLaw
  exact ⟨p,ht,hy,hp⟩

theorem output_add (G : Game S A) (p : Law S) (t : S) (y z : I → ℝ) (i : I) :
    G.output p t z i = G.output p t y i + p.val t * (z i - y i) := by
  rw [← sub_eq_iff_eq_add',output,output,← Law.sub]
  unfold Law.avg
  rw [Fintype.sum_eq_single t]
  · simp [price]
  · exact fun u hu => by simp [price,hu]

variable [∀ i, Nonempty (A i)]

theorem Call.identity (h : G.Call T s t y p) (hb : G.Normal) (ht : G.AbsorbingOn T) (i : I) :
    p.avg (fun u => (G.closeAt t y).level u i) = G.output p t y i := by
  apply Law.cong
  intro u hu
  obtain ⟨hn,hy,hp⟩ := h
  by_cases he : u = t
  · subst u; simp only [close_value hb t hy,price,ite_true]
  obtain ⟨v,hv⟩ := ht u ((hp.1 u hu).resolve_right (by simpa using he))
  have h' : (G.closeAt t y).Terminal u v := by
    intro a
    simp only [closeAt,freeze,mem_singleton_iff,if_neg he]
    exact hv a
  simp only [terminal_level (close_normal hb t hy) h',price,if_neg he,terminal_level hb hv]

theorem Call.floor (h : G.Call T s t y p) (hb : G.Normal) (ht : G.AbsorbingOn T)
    (he : 0 ≤ e) (hy : ∀ i, G.level t i ≤ y i + e) (i : I) :
    G.level s i ≤ G.output p t y i + e := by
  rw [← h.identity hb ht]
  exact (level_close hb h.2.1 he hy s i).trans (add_le_add
    (h.2.2.lower (close_normal hb t h.2.1) i) le_rfl)

end Game
end SG
end
end

/-! ## GameTheory.Alternative.Lift -/
section
/-! Implement a call by a genuine finite public plan. A continuation
may have a different credit z from the credit y used to obtain the
call. The deviation estimate charges this change in proportion to the
probability of not reaching the continuation. -/
noncomputable section
open Function Set
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  {T : Set S} {s t : S} {y z : I → ℝ} {p : Law S} {δ e τ ξ D : ℝ} {E : I → ℝ}

theorem Call.lift (h : G.Call T s t y p) (hb : G.Normal) (ht : G.AbsorbingOn T)
    (he : 0 ≤ e) (hy : ∀ i, G.level t i ≤ y i + e)
    (hz : ∀ i, |z i - y i| ≤ τ) {Q : Plan S A} (hQ : Q.Covers G t T z D E)
    (hE : ∀ i, e + τ ≤ E i) (hξ : 0 < ξ) :
    ∃ R : Plan S A, R.Covers G s T (G.output p t z) (p.val t*D+ξ)
      (fun i => E i + (1-p.val t)*τ + ξ) := by
  let H := G.closeAt t y
  let F := Q.mean G t (failAt T)
  let Z := Q.credit G t G.level
  let f : Option I → S → ℝ
    | none,u => if u = t then F else failAt T u
    | some i,u => G.price t Z u i
  obtain ⟨P,hP,hdev⟩ := h.2.2.approx f hξ
  let R := P.reopen {t} (fun _ => Q) s
  have hF : R.mean G s (failAt T) = P.mean H s (f none) := by
    unfold R H closeAt
    rw [Plan.reopen_mean _ _ _ _ (fun _ => y)]
    simp only [f,mem_singleton_iff,F]
    congr 1
    funext u
    split
    next hu => rw [hu]
    next => rfl
  have hcredit (i) : R.credit G s G.level i = P.mean H s (f (some i)) := by
    unfold R H closeAt Plan.credit
    rw [Plan.reopen_mean _ _ _ _ (fun _ => y)]
    congr 1
    funext u
    simp only [f,price,mem_singleton_iff,Z,Plan.credit]
    split
    next hu => rw [hu]; rfl
    next => rfl
  have hp : p.avg (f none) = p.val t * F := by
    have heq : p.avg (f none) = p.avg (fun u => if u = t then F else 0) := by
      apply Law.cong
      intro u hu
      by_cases he' : u = t
      · simp [he',f]
      have hu' := (h.2.2.1 u hu).resolve_right (by simpa using he')
      simp [f,he',failAt,hu']
    rw [heq]
    simp [Law.avg]
  refine ⟨R,?_,fun i => ?_,fun i π => ?_⟩
  · rw [hF]
    have hl := (abs_le.mp (hP none)).2
    rw [hp] at hl
    have hle : F ≤ D := hQ.1
    linarith [mul_le_mul_of_nonneg_left hle (p.nn t)]
  · rw [hcredit]
    have hc : |P.mean H s (f (some i)) - G.output p t Z i| ≤ ξ := hP (some i)
    have hle : |Z i - z i| ≤ D := hQ.2.1 i
    have hz' : |G.output p t Z i - G.output p t z i| ≤ p.val t * D := by
      rw [output_add G p t z Z i,add_sub_cancel_left,abs_mul,abs_of_nonneg (p.nn t)]
      exact mul_le_mul_of_nonneg_left hle (p.nn t)
    exact (abs_sub_le _ (G.output p t Z i) _).trans (by linarith)
  · let d := z i - y i
    let g := fun u => H.level u i + (d+E i)
    have hin (u) (hu : u ∈ ({t} : Set S)) (ρ : Reply S A i) :
        Q.response G u i ρ (fun v => G.level v i) ≤ g u := by
      rw [mem_singleton_iff.mp hu]
      unfold g H
      rw [close_value hb t h.2.1]
      unfold d
      linarith [hQ.2.2 i ρ]
    have hout (u) (_ : u ∉ ({t} : Set S)) : G.level u i ≤ g u := by
      have hle : G.level u i ≤ H.level u i + e := level_close hb h.2.1 he hy u i
      unfold g d
      linarith [hE i,(abs_le.mp (hz i)).1]
    have hr : R.response G s i π (fun v => G.level v i) ≤ P.response H s i π g :=
      P.reopen_bound G s {t} (fun _ => y) (fun _ => Q) i π hin hout
    have heq : P.response H s i π g = P.response H s i π (fun v => H.level v i) + (d+E i) := by
      unfold g
      rw [Plan.response_mean,Plan.mean_add,Plan.mean_const,← Plan.response_mean]
    have hl : P.response H s i π (fun v => H.level v i) ≤ G.output p t y i + ξ := by
      rw [← h.identity hb ht]
      exact hdev i π
    have hn := mul_le_mul_of_nonneg_left (abs_le.mp (hz i)).2 (sub_nonneg.mpr (p.le_one t))
    rw [heq] at hr
    rw [output_add G p t y z]
    unfold d at hr
    dsimp only
    linarith

/-- A sufficiently good plan at just one live state suffices at each
accuracy. The state may vary with the accuracy. -/
theorem Cuts.propagate (cut : G.Cuts T δ) (hδ : 0 < δ) (hb : G.Normal) (ht : G.AbsorbingOn T)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t ∉ T, ∃ P : Plan S A, P.mean G t (failAt T) ≤ ε ∧
      ∀ i (π : Reply S A i), P.response G t i π (fun u => G.level u i) ≤
        P.credit G t G.level i + ε) :
    G.Exits T G.level := by
  intro s ε hε
  let e := min δ (ε/4)
  have he : 0 < e := lt_min hδ (by linarith)
  have hsmall : e ≤ ε/4 := min_le_right _ _
  obtain ⟨t,ht',Q,hF,hq⟩ := h e he
  let y := Q.credit G t G.level
  have hy := Q.credit_range G t (level_within hb)
  have h₁ (i) : G.level t i ≤ y i + e := Q.credit_ge G t (lower_level hb) hq i
  obtain ⟨p,hp⟩ := cut.call ht' hy (fun i => (h₁ i).trans
    (add_le_add le_rfl (min_le_left _ _))) s
  have hQ : Q.Covers G t T y e (fun _ => e) := ⟨hF,fun i => by simp [y,he.le],hq⟩
  obtain ⟨R,hR,hc,hd⟩ := hp.lift hb ht he.le h₁ (τ := 0) (z := y)
    (fun i => by change |y i - y i| ≤ (0:ℝ); simp) hQ (fun _ => by simp) he
  have hle := mul_le_of_le_one_left he.le (p.le_one t)
  refine ⟨R,hR.trans (by linarith),fun i π => ?_⟩
  simp only [mul_zero,add_zero] at hd
  linarith [(abs_le.mp (hc i)).1,hd i π]

end SG.Game
end
end

/-! ## GameTheory.Tree.Moment -/
section
/-! Probability and payoff accounting for one node of a promise tree.
All terminal outcomes are included in the joint law on moves and states.
At a terminal, the child cost and the continuation errors are zero. -/
noncomputable section
open Set Finset Function
open scoped Classical
namespace SG
variable {B I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] [Fintype B]

namespace Game
variable (G : Game S A)

/-- The actual outcome law, before conditioning on either observation. -/
def outcome (s : S) (x : Profile A) : Law (Joint A × S) :=
  ⟨fun z => (joint x).val z.1 * (G.q s z.1).val z.2,
    fun _ => mul_nonneg (Law.nn _ _) (Law.nn _ _),by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum,Law.mass,mul_one]⟩

theorem outcome_avg (s : S) (x : Profile A) (f : Joint A × S → ℝ) :
    (G.outcome s x).avg f =
      (joint x).avg (fun a => (G.q s a).avg fun t => f (a,t)) := by
  simp only [Law.avg,outcome,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem outcome_pos {s : S} {x : Profile A} {z : Joint A × S} :
    0 < (G.outcome s x).val z ↔ 0 < (joint x).val z.1 ∧ 0 < (G.q s z.1).val z.2 :=
  ⟨fun h => ⟨pos_of_mul_pos_left h ((G.q s z.1).nn _),pos_of_mul_pos_right h ((joint x).nn _)⟩,
    fun h => mul_pos h.1 h.2⟩

theorem outcome_update {s : S} {x : Profile A} {z : Joint A × S}
    {i : I} {b : A i} (hs : 0 < (x i).val b)
    (hz : 0 < (G.outcome s (update x i (Law.dirac b))).val z) :
    0 < (G.outcome s x).val z ∧ z.1 i = b := by
  obtain ⟨ha,ht⟩ := G.outcome_pos.mp hz
  have heq := joint_dirac _ _ _ ha
  exact ⟨G.outcome_pos.mpr ⟨joint_pos_of_supported ha (heq.symm ▸ hs),ht⟩,heq⟩

theorem outcome_marginal (s : S) (x : Profile A) (i : I) (f : A i → ℝ) :
    (G.outcome s x).avg (fun z => f (z.1 i)) = (x i).avg f := by
  rw [outcome_avg]
  simp only [Law.const]
  exact joint_marginal x i f

theorem outcome_state (s : S) (x : Profile A) (f : S → ℝ) :
    (G.outcome s x).avg (fun z => f z.2) = (G.trans s x).avg f := by
  rw [outcome_avg,trans_avg]

end Game

namespace Moment

def sq (v : I → ℝ) := ∑ i, (v i)^2

omit [DecidableEq I] in
theorem sq_nn (v : I → ℝ) : 0 ≤ sq v := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
theorem sq_unit {v : I → ℝ} (h : ∀ i, v i ∈ Icc (0:ℝ) 1) :
    sq v ≤ Fintype.card I := by
  calc
    _ ≤ ∑ _i : I, (1:ℝ) := sum_le_sum fun i _ => pow_le_one₀ (h i).1 (h i).2
    _ = _ := by simp

omit [DecidableEq I] in
theorem sq_change {v w : I → ℝ} (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) :
    sq v - sq w ≤ 2 * Fintype.card I * dist v w := by
  rw [sq,sq,← sum_sub_distrib]
  calc
    _ ≤ ∑ _i : I, 2 * dist v w := by
      apply sum_le_sum
      intro i _
      have h : v i - w i ≤ dist v w := (abs_le.mp (coordinate_dist v w i)).2
      have h₁ : 0 ≤ v i + w i := add_nonneg (hv i).1 (hw i).1
      have h₂ : v i + w i ≤ 2 := by linarith [(hv i).2,(hw i).2]
      nlinarith [mul_le_mul_of_nonneg_right h h₁,mul_le_mul_of_nonneg_right h₂
        (dist_nonneg (x := v) (y := w))]
    _ = _ := by simp; ring

def Mean (p : Law B) (z : B → I → ℝ) (v : I → ℝ) : Prop :=
  ∀ i, p.avg (fun a => z a i) = v i

def variance (p : Law B) (z : B → I → ℝ) (v : I → ℝ) :=
  p.avg (fun a => sq (z a - v))

omit [DecidableEq I] in
theorem variance_nn (p : Law B) (z : B → I → ℝ) (v : I → ℝ) :
    0 ≤ variance p z v := Law.lower _ fun _ => sq_nn _

omit [DecidableEq I] in
theorem variance_id {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v) :
    variance p z v = p.avg (fun a => sq (z a)) - sq v := by
  unfold variance sq
  simp only [Pi.sub_apply]
  rw [Law.sum _ _ (fun i a => (z a i - v i)^2),
    Law.sum _ _ (fun i a => (z a i)^2),← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [show ∀ a, (z a i - v i)^2 = (z a i)^2 - 2*v i*z a i + (v i)^2 by
    intro a; ring,Law.add,Law.sub,Law.mul,Law.const,h i]
  ring

def slack (v : I → ℝ) := (Fintype.card I:ℝ)+1-sq v

omit [DecidableEq I] in
theorem slack_one {v : I → ℝ} (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) : 1 ≤ slack v := by
  unfold slack
  linarith [sq_unit hv]

omit [DecidableEq I] in
theorem slack_id {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v) :
    p.avg (fun a => slack (z a)) + variance p z v = slack v := by
  rw [variance_id h]
  unfold slack
  rw [Law.sub,Law.const]
  ring

/-- Keep a continuation only on nonterminal outcomes. -/
def keep (F : B → Prop) (f : B → ℝ) (a : B) : ℝ := if F a then 0 else f a
def prob (p : Law B) (F : B → Prop) := p.avg fun a => if F a then 1 else 0
def mass (p : Law B) (F : B → Prop) (z : B → I → ℝ) (v : I → ℝ) :=
  prob p F + variance p z v

theorem prob_unit (p : Law B) (F : B → Prop) : prob p F ∈ Icc (0:ℝ) 1 :=
  p.range (fun _ => by split <;> simp)

omit [DecidableEq I] in
theorem mass_ge (p : Law B) (F : B → Prop) (z : B → I → ℝ) (v : I → ℝ) :
    prob p F ≤ mass p F z v := le_add_of_nonneg_right (variance_nn _ _ _)

omit [DecidableEq I] in
theorem keep_slack {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v)
    (F : B → Prop) (hz : ∀ a, 0 < p.val a → ∀ i, z a i ∈ Icc (0:ℝ) 1) :
    p.avg (keep F fun a => slack (z a)) + mass p F z v ≤ slack v := by
  rw [← slack_id h,mass,← add_assoc]
  apply add_le_add _ le_rfl
  rw [prob,← Law.add]
  apply Law.mono_pos
  intro a ha
  unfold keep
  split
  · simpa only [zero_add] using slack_one (hz a ha)
  · simp

end Moment
end SG
end
end

/-! ## GameTheory.Tree.Promise -/
section
/-! Promise boxes, the finite-tree rules and their cost function. The
variance allowance uses the full second moment, including terminal
outcomes. This only enlarges the allowance from the manuscript. The
proof of implementation below uses this larger quantity throughout. -/
noncomputable section
open Set Finset Function
open scoped Classical
namespace SG.Game
open Moment
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def box (s : S) (η : ℝ) := Icc (fun i => G.level s i - η) (fun _ => (1:ℝ))

def Inside (s : S) (η : ℝ) (v : I → ℝ) : Prop :=
  v ∈ G.box s η ∧ ∀ i, v i ∈ Icc (0:ℝ) 1

def ended (T : Set S) (o : Joint A × S) : Prop := o.2 ∈ T

def hazard (T : Set S) (s : S) (x : Profile A) :=
  prob (G.outcome s x) (ended (A := A) T)

def amount (T : Set S) (s : S) (x : Profile A) (z : Joint A × S → I → ℝ) (v : I → ℝ) :=
  mass (G.outcome s x) (ended T) z v

/-- A one-step prescription with conditional promise estimates. -/
structure Offer (T : Set S) (η : ℝ) (s : S) (x : Profile A) (z : Joint A × S → I → ℝ)
    (v : I → ℝ) (Z : Score A) : Prop where
  terminal : ∀ o, ended T o → z o = G.level o.2
  mean : Mean (G.outcome s x) z v
  outside : ∀ i (b : A i), ¬ 0 < (x i).val b →
    (G.outcome s (update x i (Law.dirac b))).avg (fun o => G.level o.2 i) ≤ v i + 2*η
  center : ∀ i, (x i).avg (Z i) = 0
  size : ∀ i (b : A i), 0 < (x i).val b → |Z i b| ≤ η
  second : ∀ i, (x i).avg (fun b => (Z i b)^2) ≤ η^6 * G.amount T s x z v
  bound : ∀ i (b : A i), 0 < (x i).val b →
    (G.outcome s (update x i (Law.dirac b))).avg (fun o => z o i) ≤ v i + Z i b +
      η^3 * (G.hazard T s (update x i (Law.dirac b)) + G.hazard T s x)

/-- Each proof of Tree has finite height. At a play node, only outcomes
of positive probability under compliance need children. -/
inductive Tree (T : Set S) (η : ℝ) : S → (I → ℝ) → ℝ → Prop where
  | leaf {s v} (hs : s ∉ T) (hv : G.Inside s η v) : Tree T η s v 1
  | gap {s v z c} (hv : G.Inside s η v) (tail : Tree T η s z c) :
      Tree T η s v (dist v z + c)
  | call {s t y p z c} (hs : s ∉ T) (h : G.Call T s t y p)
      (hy : ∀ i, G.level t i ≤ y i + η) (hz : ∀ i, |z i - y i| ≤ η^3)
      (hv : G.Inside s η (G.output p t z)) (tail : Tree T η t z c) :
      Tree T η s (G.output p t z) (p.val t * c)
  | play {s v x z Z} (hs : s ∉ T) (hv : G.Inside s η v)
      (h : G.Offer T η s x z v Z) (c : Joint A × S → ℝ)
      (tail : ∀ o, 0 < (G.outcome s x).val o → ¬ ended T o → Tree T η o.2 (z o) (c o)) :
      Tree T η s v ((G.outcome s x).avg (keep (ended T) c))

variable {G} {T : Set S} {η : ℝ} {s : S} {v : I → ℝ} {c : ℝ}

theorem Tree.mem (h : G.Tree T η s v c) : G.Inside s η v := by
  cases h with
  | leaf _ hv => exact hv
  | gap hv _ => exact hv
  | call _ _ _ _ hv _ => exact hv
  | play _ hv _ _ _ => exact hv

theorem Tree.live (h : G.Tree T η s v c) : s ∉ T := by
  induction h with
  | leaf hs _ => exact hs
  | gap _ _ ih => exact ih
  | call hs _ _ _ _ _ _ => exact hs
  | play hs _ _ _ _ _ => exact hs

theorem Tree.nn (h : G.Tree T η s v c) : 0 ≤ c := by
  induction h with
  | leaf => exact zero_le_one
  | gap _ _ ih => exact add_nonneg dist_nonneg ih
  | @call _ t _ p _ _ _ _ _ _ _ _ ih => exact mul_nonneg (p.nn t) ih
  | play _ _ _ _ _ ih =>
    apply Law.lower_pos
    intro o ho
    unfold keep
    split
    · exact le_rfl
    next he => exact ih o ho he

/-- Lipschitz extension from admissible promises by the gap rule. -/
def costs (G : Game S A) (T : Set S) (η : ℝ) (s : S) (v : I → ℝ) :=
  {u : ℝ | ∃ z c, G.Tree T η s z c ∧ u = dist v z + c}

def cost (G : Game S A) (T : Set S) (η : ℝ) (s : S) (v : I → ℝ) :=
  sInf (G.costs T η s v)

theorem costs_nn (v : I → ℝ) : ∀ u ∈ G.costs T η s v, 0 ≤ u := by
  rintro _ ⟨z,c,h,rfl⟩
  exact add_nonneg dist_nonneg h.nn

theorem Tree.gap_cost (h : G.Tree T η s v c) (w : I → ℝ) :
    G.cost T η s w ≤ dist w v + c :=
  csInf_le ⟨0,costs_nn _⟩ ⟨v,c,h,rfl⟩

theorem Tree.cost_le (h : G.Tree T η s v c) : G.cost T η s v ≤ c := by
  simpa only [dist_self,zero_add] using h.gap_cost v

theorem inside_unit {η : ℝ} (hv : G.Inside s η v) (i : I) :
    G.level s i ≤ v i + η := by
  have h : G.level s i - η ≤ v i := hv.1.1 i
  linarith

theorem cost_lt_tree (hv : G.Inside s η v) (hs : s ∉ T) {b : ℝ} (h : G.cost T η s v < b) :
    ∃ c < b, G.Tree T η s v c := by
  have hn : (G.costs T η s v).Nonempty := ⟨_,v,1,.leaf hs hv,rfl⟩
  obtain ⟨c,⟨z,d,ht,rfl⟩,hc⟩ := exists_lt_of_csInf_lt hn h
  exact ⟨_,hc,.gap hv ht⟩

theorem cost_upper (hv : G.Inside s η v) (hs : s ∉ T) :
    G.cost T η s v ≤ 1 := (Tree.leaf hs hv).cost_le

theorem cost_nonneg (hv : G.Inside s η v) (hs : s ∉ T) :
    0 ≤ G.cost T η s v :=
  le_csInf ⟨_,v,1,.leaf hs hv,rfl⟩ (costs_nn _)

end SG.Game
end
end

/-! ## GameTheory.Tree.Cost -/
section
/-! The unsmoothed tree cost and the inequalities obtained by adjoining
nodes. The infimum is taken over actual finite trees only. -/
noncomputable section
open Set Function
open scoped Classical
namespace SG.Game
open Moment

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I]
  [DecidableEq I] [Fintype S] {G : Game S A} {T : Set S} {s t : S}
  {η : ℝ} {y z v : I → ℝ} {p : Law S}

theorem cost_call (hs : s ∉ T) (h : G.Call T s t y p)
    (hy : ∀ i, G.level t i ≤ y i + η) (hz : ∀ i, |z i - y i| ≤ η^3)
    (hv : G.Inside s η (G.output p t z)) (hchild : G.Inside t η z) :
    G.cost T η s (G.output p t z) ≤ p.val t * G.cost T η t z := by
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨c,hc,ht⟩ := cost_lt_tree hchild h.1 (lt_add_of_pos_right _ he)
  apply (Tree.call hs h hy hz hv ht).cost_le.trans
  apply (mul_le_mul_of_nonneg_left hc.le (p.nn _)).trans
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left he.le (p.le_one _))

theorem Offer.cost_play {x : Profile A} {u : Joint A × S → I → ℝ} {Z : Score A}
    (h : G.Offer T η s x u v Z) (hs : s ∉ T) (hv : G.Inside s η v)
    (hz : ∀ o, 0 < (G.outcome s x).val o → ¬ ended T o → G.Inside o.2 η (u o)) :
    G.cost T η s v ≤ (G.outcome s x).avg (keep (ended T) fun o => G.cost T η o.2 (u o)) := by
  apply le_of_forall_pos_le_add
  intro e he
  have hh (o) : ∃ c, 0 < (G.outcome s x).val o → ¬ ended T o →
      G.Tree T η o.2 (u o) c ∧ c < G.cost T η o.2 (u o) + e := by
    by_cases h₀ : 0 < (G.outcome s x).val o ∧ ¬ ended T o
    · obtain ⟨c,hc,ht⟩ := cost_lt_tree (hz _ h₀.1 h₀.2) h₀.2 (lt_add_of_pos_right _ he)
      exact ⟨c,fun _ _ => ⟨ht,hc⟩⟩
    · exact ⟨0,fun h₁ h₂ => (h₀ ⟨h₁,h₂⟩).elim⟩
  choose c hc using hh
  apply (Tree.play hs hv h c (fun o ho hn => (hc o ho hn).1)).cost_le.trans
  rw [← (G.outcome s x).const e,← Law.add]
  apply Law.mono_pos
  intro o ho
  unfold keep
  split
  · exact le_add_of_nonneg_right he.le
  next h' => exact (hc o ho h').2.le

variable [∀ i, Nonempty (A i)]

theorem inside_level (hb : G.Normal) (s : S) (hη : 0 ≤ η) : G.Inside s η (G.level s) :=
  ⟨⟨fun _ => sub_le_self _ hη,fun i => (level_within hb s i).2⟩,level_within hb s⟩

theorem costs_nonempty (hb : G.Normal) (hs : s ∉ T) (hη : 0 ≤ η) (v : I → ℝ) :
    (G.costs T η s v).Nonempty :=
  ⟨_,G.level s,1,Tree.leaf hs (inside_level hb s hη),rfl⟩

theorem cost_lip (hb : G.Normal) (hs : s ∉ T) (hη : 0 ≤ η) (v w : I → ℝ) :
    G.cost T η s v - G.cost T η s w ≤ dist v w := by
  rw [sub_le_comm]
  apply le_csInf (costs_nonempty hb hs hη _)
  rintro _ ⟨z,c,ht,rfl⟩
  linarith [ht.gap_cost v,dist_triangle v w z]

theorem cost_continuous (hb : G.Normal) (hs : s ∉ T) (hη : 0 ≤ η) :
    Continuous (G.cost T η s) := continuous_one_lip _ (cost_lip hb hs hη)

end SG.Game
end
end

/-! ## GameTheory.Tree.Account -/
section
/-! Deterministic accounts for implementing finite trees. The variable
l is normalized expenditure on gaps and termination risks. C contains
the accumulated centered scores. The honest potential pays for stopping
when l or a score becomes too large. The deviation bound is affine in
the expenditure and the player's own score. -/
noncomputable section
open Function Set Finset
namespace SG.Account
open Moment

variable {I : Type} [Fintype I] {η l c : ℝ} {v C : I → ℝ}

def β (I : Type) [Fintype I] (η : ℝ) := η^2 + Fintype.card I * η^6 / η^2
def A (I : Type) [Fintype I] (η : ℝ) := 1 + 1/η + 2*Fintype.card I*β I η
def D (η l : ℝ) (C v : I → ℝ) (c : ℝ) :=
  A I η * c + l + Moment.sq C/η^2 + β I η * slack v
def E (η l : ℝ) (C : I → ℝ) (i : I) := 7*η - η*l - C i

structure Valid (η l : ℝ) (C : I → ℝ) : Prop where
  nn : 0 ≤ l
  le : l ≤ 2
  score : ∀ i, C i ≤ 2*η

structure Active (η l : ℝ) (C : I → ℝ) (c : ℝ) : Prop where
  nn : 0 ≤ l
  le : l ≤ 1
  score : ∀ i, C i ≤ η
  budget : c < η

theorem β_nonneg (I : Type) [Fintype I] (η : ℝ) : 0 ≤ β I η := by unfold β; positivity

theorem A_one (I : Type) [Fintype I] (_hη : 0 < η) : 1 + 1/η ≤ A I η :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (β_nonneg _ _))

omit [Fintype I] in
theorem valid_E (hη : 0 < η) (h : Valid η l C) (i : I) : 3*η ≤ E η l C i := by
  unfold E
  linarith [mul_le_mul_of_nonneg_left h.le hη.le,h.score i]

theorem active (hη : 0 < η) (h : Valid η l C) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ c) (ha : D η l C v c < 1) : Active η l C c := by
  have h₁ := mul_le_mul_of_nonneg_right (A_one I hη) hc
  rw [add_mul,one_mul,one_div,inv_mul_eq_div] at h₁
  have h₂ := div_nonneg (sq_nn C) (sq_nonneg η)
  have h₃ := mul_nonneg (β_nonneg I η) (zero_le_one.trans (slack_one hv))
  have h₄ := div_nonneg hc hη.le
  unfold D at ha
  refine ⟨h.nn,by linarith,fun i => ?_,?_⟩
  · have hs : C i ^ 2 ≤ Moment.sq C :=
      single_le_sum (fun j _ => sq_nonneg (C j)) (mem_univ i)
    have hl : Moment.sq C < η^2 := (div_lt_one (sq_pos_of_pos hη)).mp (by linarith [h.nn])
    nlinarith
  · exact (div_lt_one hη).mp (by linarith [h.nn])

omit [Fintype I] in
theorem Active.gap (hη : 0 < η) (h : Active η l C c) {g : ℝ} (hg : 0 ≤ g) (hgc : g ≤ c) :
    Valid η (l+g/η) C :=
  ⟨add_nonneg h.nn (div_nonneg hg hη.le),
    by linarith [h.le,(div_lt_one hη).mpr (hgc.trans_lt h.budget)],
    fun i => by linarith [h.score i]⟩

omit [Fintype I] in
theorem Active.advance (hη : η ∈ Ioc (0:ℝ) 1) (h : Active η l C c)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) {Z : I → ℝ} (hZ : ∀ i, Z i ≤ η) :
    Valid η (l+η^2*p) (C+Z) := by
  have h₁ := mul_le_of_le_one_right (sq_nonneg η) hp.2
  have h₂ := pow_le_one₀ hη.1.le hη.2 (n := 2)
  exact ⟨add_nonneg h.nn (mul_nonneg (sq_nonneg _) hp.1),by linarith [h.le],
    fun i => add_le_add (h.score i) (hZ i) |>.trans_eq (two_mul _).symm⟩

theorem gap_honest (_hη : 0 < η) {z : I → ℝ}
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) (hz : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (C : I → ℝ) (l c : ℝ) :
    D η (l+dist v z/η) C z c + dist v z ≤ D η l C v (dist v z + c) := by
  have h := mul_le_mul_of_nonneg_left (sq_change hv hz) (β_nonneg I η)
  unfold D slack A
  rw [div_eq_inv_mul (dist v z),one_div]
  linarith

theorem call_honest (hη : 0 < η) {z : I → ℝ} {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hs : p*slack z + (1-p) ≤ slack v) (C : I → ℝ) (c : ℝ) (hl : 0 ≤ l) :
    p*D η (l+η^2*(1-p)) C z c ≤ D η l C v (p*c) := by
  have h := mul_le_mul_of_nonneg_left hs (β_nonneg I η)
  have h₀ := mul_le_of_le_one_left hl hp.2
  have h₁ := mul_le_of_le_one_left (div_nonneg (sq_nn C) (sq_nonneg η)) hp.2
  have h₂ := mul_le_of_le_one_left (mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hp.2)) hp.2
  have h₃ : η^2*(1-p) ≤ β I η*(1-p) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sub_nonneg.mpr hp.2)
  unfold D
  linarith

theorem root (hη : η ∈ Ioc (0:ℝ) 1) (hc : c ≤ η^2) (v : I → ℝ) :
    D η 0 0 v c ≤ (4 + (Fintype.card I+1)*(3*Fintype.card I+1):ℝ)*η := by
  let n : ℝ := Fintype.card I
  have hp := hη.1
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hb := β_nonneg I η
  have hA := zero_le_one.trans ((le_add_of_nonneg_right (div_nonneg one_pos.le hp.le)).trans
    (A_one I hp))
  have hβ : β I η ≤ (n+1)*η := by
    have he : β I η = η^2 + n*η^4 := by
      unfold β n
      field_simp
      ring
    rw [he]
    linarith [pow_le_of_le_one hp.le hη.2 (show 2 ≠ 0 by decide),
      mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.le hη.2 (show 4 ≠ 0 by decide)) hn]
  have ha : A I η * η^2 = η^2 + η + 2*n*β I η*η^2 := by
    unfold A n
    field_simp
    ring
  have h₁ : 2*n*β I η*η^2 ≤ 2*n*((n+1)*η) := by
    apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hη.2)).trans
    exact mul_le_mul_of_nonneg_left hβ (by positivity)
  have h₂ : β I η * slack v ≤ (n+1)*η*(n+1) := by
    apply (mul_le_mul_of_nonneg_left (show slack v ≤ n+1 from sub_le_self _ (sq_nn _)) hb).trans
    exact mul_le_mul_of_nonneg_right hβ (by positivity)
  have hzero : Moment.sq (0 : I → ℝ) = 0 := by simp [Moment.sq]
  unfold D
  rw [hzero,zero_div]
  change _ ≤ (4 + (n+1)*(3*n+1))*η
  linarith [mul_le_mul_of_nonneg_left hc hA,pow_le_of_le_one hp.le hη.2 (show 2 ≠ 0 by decide)]

end SG.Account
end
end

/-! ## GameTheory.Tree.Step -/
section
/-! Honest and deviation estimates for one weighted node. All
probabilities are computed with the product law followed by the
actual transition. Unilateral substitutions may change the probability
of reaching a terminal. -/
noncomputable section
open Set Finset Function
open scoped Classical
namespace SG.Game.Offer
open Moment Account
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  {T : Set S} {s : S} {η : ℝ} {x : Profile A} {v : I → ℝ}
  {z : Joint A × S → I → ℝ} {Z : Score A}
  (h : G.Offer T η s x z v Z)

def addScore (C : I → ℝ) (Z : Score A) (o : Joint A × S) := C + fun i => Z i (o.1 i)

include h in
theorem score_sq (C : I → ℝ) :
    (G.outcome s x).avg (fun o => Moment.sq (addScore C Z o)) ≤
    Moment.sq C + Fintype.card I * η^6 * G.amount T s x z v := by
  have h₁ (i) : (G.outcome s x).avg (fun o => (addScore C Z o i)^2) ≤
      (C i)^2 + η^6 * G.amount T s x z v := by
    change (G.outcome s x).avg (fun o => (C i + Z i (o.1 i))^2) ≤ _
    rw [G.outcome_marginal s x i (fun b => (C i + Z i b)^2)]
    simp only [show ∀ b, (C i+Z i b)^2 = (C i)^2 + 2*C i*Z i b + (Z i b)^2 by
      intro b; ring,Law.add,Law.const,Law.mul,h.center i,mul_zero,add_zero]
    exact add_le_add le_rfl (h.second i)
  unfold Moment.sq
  rw [Law.sum _ _ (fun i o => (addScore C Z o i)^2)]
  apply (sum_le_sum (s := univ) (fun i _ => h₁ i)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem harmless (G : Game S A) (T : Set S) (s : S) (x : Profile A) :
    G.hazard T s x ∈ Icc (0:ℝ) 1 := prob_unit _ _

include h in
theorem honest {l : ℝ} (hl : 0 ≤ l) (C : I → ℝ)
    (c : Joint A × S → ℝ)
    (hz : ∀ o, 0 < (G.outcome s x).val o → ∀ i, z o i ∈ Icc (0:ℝ) 1) :
    (G.outcome s x).avg (keep (ended T) fun o =>
        D η (l+η^2*G.hazard T s x) (addScore C Z o) (z o) (c o)) ≤
      D η l C v ((G.outcome s x).avg (keep (ended T) c)) := by
  let p := G.outcome s x
  let a := G.hazard T s x
  let b := G.amount T s x z v
  have ha : 0 ≤ a := (harmless G T s x).1
  have hu : a ≤ b := mass_ge _ _ _ _
  have hs : p.avg (keep (ended T) fun o => slack (z o)) + b ≤ slack v := keep_slack h.mean _ hz
  have hsq : p.avg (fun o => Moment.sq (addScore C Z o)) ≤
      Moment.sq C + Fintype.card I * η^6 * b := h.score_sq C
  apply le_trans (b := p.avg fun o =>
    Account.A I η * keep (ended T) c o + (l+η^2*a) + Moment.sq (addScore C Z o)/η^2 +
      β I η * keep (ended T) (fun j => slack (z j)) o)
  · apply Law.mono
    intro o
    unfold keep
    split
    · simp only [mul_zero,add_zero,zero_add]
      exact add_nonneg (add_nonneg hl (mul_nonneg (sq_nonneg _) ha))
        (div_nonneg (sq_nn _) (sq_nonneg _))
    · exact le_rfl
  · simp only [Law.add,Law.mul,Law.const,Law.div]
    have hd := div_le_div_of_nonneg_right hsq (sq_nonneg η)
    rw [add_div,mul_div_right_comm] at hd
    have hβ := mul_le_mul_of_nonneg_left hs (β_nonneg I η)
    have heq : β I η * b = η^2*b+(Fintype.card I * η^6 / η^2)*b := by rw [β,add_mul]
    change _ ≤ D η l C v (p.avg _)
    unfold D
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg η)]

include h in
theorem next_valid {l d : ℝ} {C : I → ℝ} (hη : η ∈ Ioc (0:ℝ) 1)
    (ha : Active η l C d) {o : Joint A × S} (ho : 0 < (G.outcome s x).val o) :
    Valid η (l+η^2*G.hazard T s x) (addScore C Z o) :=
  ha.advance hη (harmless G T s x) (fun i => (abs_le.mp
    (h.size i _ (joint_pos_iff.mp (G.outcome_pos.mp ho).1 i))).2)

include h in
theorem reply {l d : ℝ} {C : I → ℝ} (hη : η ∈ Ioc (0:ℝ) 1)
    (ha : Active η l C d) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (P : Joint A × S → Plan S A)
    (hs : ∀ o, ¬ 0 < (G.outcome s x).val o → P o = .stop)
    (ht : ∀ o, ended T o → P o = .stop)
    (hd : ∀ o, 0 < (G.outcome s x).val o → ¬ ended T o → ∀ i (π : Reply S A i),
       (P o).response G o.2 i π (fun t => G.level t i) ≤
         z o i + (E η (l+η^2*G.hazard T s x) (addScore C Z o) i + ξ))
    (i : I) (π : Reply S A i) :
    (Plan.play x fun a t => P (a,t)).response G s i π (fun t => G.level t i) ≤
      v i + (E η l C i + ξ) := by
  let r := fun o : Joint A × S => (P o).response G o.2 i (tailReply π s o.1)
    (fun t => G.level t i)
  rw [Plan.response_play,joint_update]
  apply Law.upper
  intro b
  let y := update x i (Law.dirac b)
  let q := G.outcome s y
  change (joint y).avg (fun a => (G.q s a).avg fun t => r (a,t)) ≤ _
  rw [← G.outcome_avg s y r]
  by_cases hb : 0 < (x i).val b
  · let e' := 7*η - η*(l+η^2*G.hazard T s x) - (C i + Z i b)
    have hp : η^3 ≤ e' := by
      obtain ⟨o,ho⟩ := q.exists_pos
      obtain ⟨h₁,h₂⟩ := G.outcome_update (s := s) hb ho
      have he := valid_E hη.1 (h.next_valid hη ha h₁) i
      simp only [E,addScore,Pi.add_apply,h₂] at he
      unfold e'
      linarith [pow_le_of_le_one hη.1.le hη.2 (show 3 ≠ 0 by decide),hη.1]
    let F := fun o : Joint A × S => if ended T o then (1:ℝ) else 0
    apply le_trans (b := q.avg fun o => z o i + (e'+ξ) - η^3 * F o)
    · apply Law.mono_pos
      intro o ho
      obtain ⟨h₁,h₂⟩ := G.outcome_update (s := s) hb ho
      by_cases he : ended T o
      · simp only [r,F,if_pos he,ht _ he,Plan.response_stop,h.terminal o he,mul_one]
        linarith
      · have h₃ := hd o h₁ he i (tailReply π s o.1)
        simp only [E,addScore,Pi.add_apply,h₂] at h₃
        simp only [F,if_neg he,mul_zero,sub_zero]
        exact h₃
    · rw [Law.sub,Law.add,Law.const,Law.mul]
      have hq : q.avg F = G.hazard T s y := rfl
      have hbound : q.avg (fun o => z o i) ≤ v i + Z i b + η^3 *
          (G.hazard T s y + G.hazard T s x) := h.bound i b hb
      rw [hq]
      unfold E e'
      linarith
  · have heq : q.avg r = q.avg (fun o => G.level o.2 i) := by
      apply Law.cong
      intro o ho
      have he : ¬ 0 < (G.outcome s x).val o := by
        intro hx
        have hai := joint_pos_iff.mp (G.outcome_pos.mp hx).1 i
        rw [joint_dirac x i b (G.outcome_pos.mp ho).1] at hai
        exact hb hai
      simp only [r,hs o he,Plan.response_stop]
    apply heq.trans_le
    apply (h.outside i b hb).trans
    have hle := mul_le_mul_of_nonneg_left ha.le hη.1.le
    unfold E
    linarith [ha.score i,hη.1]

end SG.Game.Offer
end
end

/-! ## GameTheory.Tree.Realize -/
section
/-! Implementation of an arbitrary finite promise tree, with explicit
balances at every node and arbitrarily accurate calls. -/
noncomputable section
open Set Function Finset
open scoped Classical
namespace SG.Game
open Moment Account
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  {T : Set S} {s t : S} {η l c ξ : ℝ} {v C : I → ℝ}

theorem stop_cover (hη : 0 < η) (hv : G.Inside s η v)
    (hm : Within G.level) (h : Valid η l C) (hd : 1 ≤ D η l C v c) (hξ : 0 ≤ ξ) :
    Plan.Covers G .stop s T v (D η l C v c+ξ) (fun i => E η l C i+ξ) := by
  refine ⟨(failAt_range T s).2.trans (by linarith),fun i => ?_,fun i π => ?_⟩
  · change |G.level s i - v i| ≤ _
    rw [abs_le]
    constructor <;> linarith [(hm s i).1,(hm s i).2,(hv.2 i).1,(hv.2 i).2]
  · change G.level s i ≤ v i + (E η l C i + ξ)
    linarith [inside_unit hv i,valid_E hη h i]

theorem Offer.realize (hη : η ∈ Ioc (0:ℝ) 1) (hm : Within G.level)
    {x : Profile A} {z : Joint A × S → I → ℝ} {Z : Score A}
    (h : G.Offer T η s x z v Z) (b : Joint A × S → ℝ)
    (hz : ∀ o, 0 < (G.outcome s x).val o → ¬ ended T o → G.Inside o.2 η (z o))
    (ha : Active η l C ((G.outcome s x).avg (keep (ended T) b))) (hξ : 0 < ξ)
    (ih : ∀ o, 0 < (G.outcome s x).val o → ¬ ended T o →
      ∀ {l' C'}, Valid η l' C' → ∃ P : Plan S A, P.Covers G o.2 T (z o)
        (D η l' C' (z o) (b o)+ξ) (fun i => E η l' C' i+ξ)) :
    ∃ P : Plan S A, P.Covers G s T v
      (D η l C v ((G.outcome s x).avg (keep (ended T) b))+ξ) (fun i => E η l C i+ξ) := by
  let p := G.outcome s x
  let l' := l+η^2*G.hazard T s x
  let C' := addScore C Z (S := S)
  let d := fun o => D η l' (C' o) (z o) (b o)
  have hplans (o) : ∃ Q : Plan S A, (¬ 0 < p.val o → Q = .stop) ∧ (ended T o → Q = .stop) ∧
      (0 < p.val o → ¬ ended T o → Q.Covers G o.2 T (z o) (d o+ξ)
        (fun i => E η l' (C' o) i+ξ)) := by
    by_cases hp : 0 < p.val o
    · by_cases he : ended T o
      · exact ⟨.stop,fun _ => rfl,fun _ => rfl,fun _ hn => (hn he).elim⟩
      obtain ⟨Q,hQ⟩ := ih o hp he (h.next_valid hη ha hp)
      exact ⟨Q,fun hn => (hn hp).elim,fun hn => (he hn).elim,fun _ _ => hQ⟩
    · exact ⟨.stop,fun _ => rfl,fun _ => rfl,fun h' => (hp h').elim⟩
  choose Q h₀ ht hh using hplans
  let P := Plan.play x fun a t => Q (a,t)
  have hu (o) (ho : 0 < p.val o) (i) : z o i ∈ Icc (0:ℝ) 1 := by
    by_cases he : ended T o
    · rw [h.terminal o he]; exact hm _ _
    · exact (hz _ ho he).2 i
  have hd : p.avg (fun o => keep (ended T) d o + ξ) ≤
      D η l C v (p.avg (keep (ended T) b))+ξ := by
    rw [Law.add,Law.const]
    exact add_le_add (h.honest ha.nn C b hu) le_rfl
  have heq (f : S → ℝ) : P.mean G s f = p.avg (fun o => (Q o).mean G o.2 f) :=
    (G.outcome_avg s x (fun o => (Q o).mean G o.2 f)).symm
  refine ⟨P,?_,fun i => ?_,h.reply hη ha ξ hξ.le Q h₀ ht (fun o ho hn => (hh o ho hn).2.2)⟩
  · rw [heq]
    apply le_trans _ hd
    apply Law.mono_pos
    intro o ho
    by_cases he : ended T o
    · simp only [ht _ he,Plan.mean_stop,failAt,if_pos (show o.2 ∈ T from he),
        keep,if_pos he,zero_add]
      exact hξ.le
    · rw [keep,if_neg he]
      exact (hh o ho he).1
  · rw [Plan.credit,heq,← h.mean i,← Law.sub]
    apply le_trans _ hd
    let hb := fun o => (Q o).credit G o.2 G.level i - z o i
    change |p.avg _| ≤ _
    have hh' (o) (ho : 0 < p.val o) : |hb o| ≤ keep (ended T) d o + ξ := by
      by_cases he : ended T o
      · simp only [hb,h.terminal _ he,ht _ he,Plan.credit,Plan.mean_stop,sub_self,abs_zero,
          keep,if_pos he,zero_add]
        exact hξ.le
      · rw [keep,if_neg he]
        exact (hh o ho he).2.1 i
    rw [abs_le]
    constructor
    · rw [← zero_sub,← p.const 0,← Law.sub]
      apply Law.mono_pos
      intro o ho
      rw [zero_sub]
      exact (abs_le.mp (hh' o ho)).1
    · exact p.mono_pos fun o ho => (abs_le.mp (hh' o ho)).2

variable [∀ i, Nonempty (A i)]

theorem output_slack (hb : G.Normal) (p : Law S) (t : S) {z : I → ℝ}
    (_hz : ∀ i, z i ∈ Icc (0:ℝ) 1) :
    p.val t * slack z + (1-p.val t) ≤ slack (G.output p t z) := by
  let f := G.price t z
  have hmean : Mean p f (G.output p t z) := fun _ => rfl
  have hs := slack_id hmean
  have hl := variance_nn p f (G.output p t z)
  have hh : p.avg (fun u => (if u = t then slack z else 1)) ≤
      p.avg (fun u => slack (f u)) := by
    apply Law.mono
    intro u
    by_cases e : u = t
    · simp [e,f,price]
    · simp only [f,price,if_neg e]
      exact slack_one (level_within hb u)
  have heq : p.avg (fun u => if u = t then slack z else 1) = p.val t*slack z + (1-p.val t) := by
    have h₀ : (fun u => if u = t then slack z else 1) =
        (fun u => (if u = t then slack z - 1 else 0) + 1) := by
      funext u; split <;> ring
    rw [h₀,Law.add,Law.const]
    simp [Law.avg]
    ring
  linarith

theorem Tree.realize (hb : G.Normal) (ht : G.AbsorbingOn T) (hη : η ∈ Ioc (0:ℝ) 1)
    (h : G.Tree T η s v c) (hvalid : Valid η l C) (hξ : 0 < ξ) :
    ∃ P : Plan S A, P.Covers G s T v (D η l C v c+ξ) (fun i => E η l C i+ξ) := by
  have hm := level_within hb
  induction h generalizing l C ξ with
  | leaf hs hv =>
    refine ⟨.stop,stop_cover hη.1 hv hm hvalid ?_ hξ.le⟩
    by_contra! hn
    exact (active hη.1 hvalid hv.2 zero_le_one hn).budget.not_le hη.2
  | @gap s v z c hv tail ih =>
    by_cases ha : 1 ≤ D η l C v (dist v z+c)
    · exact ⟨.stop,stop_cover hη.1 hv hm hvalid ha hξ.le⟩
    have h₀ := active hη.1 hvalid hv.2 (add_nonneg dist_nonneg tail.nn) (lt_of_not_ge ha)
    obtain ⟨P,hp,hc,hd⟩ := ih (h₀.gap hη.1 dist_nonneg (le_add_of_nonneg_right tail.nn)) hξ
    have hh := gap_honest hη.1 hv.2 tail.mem.2 C l c
    refine ⟨P,hp.trans (by linarith [dist_nonneg (x := v) (y := z)]),fun i => ?_,fun i π => ?_⟩
    · apply (abs_sub_le _ (z i) _).trans
      linarith [hc i,coordinate_dist z v i,dist_comm v z]
    · apply (hd i π).trans
      simp only [E,mul_add,mul_div_cancel₀ _ hη.1.ne']
      linarith [(abs_le.mp (coordinate_dist v z i)).1]
  | @call s t y p z c hs h hy hz hv tail ih =>
    by_cases ha : 1 ≤ D η l C (G.output p t z) (p.val t*c)
    · exact ⟨.stop,stop_cover hη.1 hv hm hvalid ha hξ.le⟩
    have h₀ := active hη.1 hvalid hv.2 (mul_nonneg (p.nn _) tail.nn) (lt_of_not_ge ha)
    have hp : 1-p.val t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (p.le_one _),
      sub_le_self _ (p.nn _)⟩
    have hl : Valid η (l+η^2*(1-p.val t)) C := by
      simpa only [add_zero] using h₀.advance hη hp (Z := 0) (fun _ => hη.1.le)
    obtain ⟨Q,hQ⟩ := ih hl (half_pos hξ)
    have hE (i) : η + η^3 ≤ E η (l+η^2*(1-p.val t)) C i + ξ/2 := by
      linarith [valid_E hη.1 hl i,pow_le_of_le_one hη.1.le hη.2 (show 3 ≠ 0 by decide),hη.1]
    obtain ⟨R,hf,hc,hd⟩ := h.lift hb ht hη.1.le hy hz hQ hE (half_pos hξ)
    have hh := call_honest hη.1 ⟨p.nn t,p.le_one t⟩ (output_slack hb p t tail.mem.2) C c h₀.nn
    have hg := mul_le_of_le_one_left (half_pos hξ).le (p.le_one t)
    refine ⟨R,hf.trans (by linarith),fun i => (hc i).trans (by linarith),fun i π => ?_⟩
    apply (hd i π).trans
    simp only [E]
    linarith
  | @play s v x z Z hs hv h c tail ih =>
    by_cases ha : 1 ≤ D η l C v ((G.outcome s x).avg (keep (ended T) c))
    · exact ⟨.stop,stop_cover hη.1 hv hm hvalid ha hξ.le⟩
    exact h.realize hη hm c (fun o ho he => (tail o ho he).mem)
      (active hη.1 hvalid hv.2 (Tree.play hs hv h c tail).nn (lt_of_not_ge ha)) hξ
      (fun o ho he _ _ h' => ih o ho he h' hξ)

end SG.Game
end
end

/-! ## GameTheory.Tree.Small -/
section
/-! Small-cost trees suffice for the exit branch. Contrapositively,
at an arbitrarily small positive accuracy all admissible promises have
tree cost bounded below by the square of that accuracy. -/
noncomputable section
open Set Function
open scoped Classical
namespace SG.Game
open Account

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A} {T : Set S} {s : S}
  {η δ : ℝ} {v : I → ℝ}

def costFactor (I : Type) [Fintype I] : ℝ :=
  13 + (Fintype.card I+1)*(3*Fintype.card I+1)

theorem small_cost (hb : G.Normal) (ht : G.AbsorbingOn T)
    (hη : η ∈ Ioc (0:ℝ) 1) (hs : s ∉ T) (hv : G.Inside s η v)
    (hc : G.cost T η s v < η^2) :
    ∃ P : Plan S A, P.mean G s (failAt T) ≤ costFactor I * η ∧
      ∀ i (π : Reply S A i), P.response G s i π (fun t => G.level t i) ≤
        P.credit G s G.level i + costFactor I * η := by
  obtain ⟨c,hc,h⟩ := cost_lt_tree hv hs hc
  have h₀ : Valid η 0 (0 : I → ℝ) := ⟨le_rfl,by norm_num,fun _ => by
    simp only [Pi.zero_apply]; linarith [hη.1]⟩
  obtain ⟨P,hf,hc',hd⟩ := h.realize hb ht hη h₀ hη.1
  have hh := root hη hc.le v
  unfold costFactor
  refine ⟨P,by linarith [hη.1],fun i π => ?_⟩
  specialize hd i π
  simp only [E,Pi.zero_apply,mul_zero,sub_zero] at hd
  linarith [(abs_le.mp (hc' i)).1]

def CostGap (G : Game S A) (T : Set S) (η : ℝ) :=
  ∀ s ∉ T, ∀ v, G.Inside s η v → η^2 ≤ G.cost T η s v

theorem Cuts.cost_gap (h : G.Cuts T δ) (hδ : 0 < δ) (hb : G.Normal)
    (ht : G.AbsorbingOn T) (hn : ¬ G.Exits T G.level) {R : ℝ} (hR : 0 < R) :
    ∃ η : ℝ, η ∈ Ioo 0 R ∧ G.CostGap T η := by
  by_contra! hfail
  apply hn
  apply h.propagate hδ hb ht
  intro ε hε
  have hK : 0 < costFactor I := by unfold costFactor; positivity
  let η := min (R/2) (min 1 (ε/costFactor I))
  have he : 0 < η := lt_min (half_pos hR) (lt_min one_pos (div_pos hε hK))
  have heR : η < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have he1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hle : costFactor I * η ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp ((min_le_right _ _).trans (min_le_right _ _))
  specialize hfail η ⟨he,heR⟩
  unfold CostGap at hfail
  push_neg at hfail
  obtain ⟨s,hs,v,hv,hc⟩ := hfail
  obtain ⟨P,hf,hd⟩ := small_cost hb ht ⟨he,he1⟩ hs hv hc
  exact ⟨s,hs,P,hf.trans hle,fun i π => (hd i π).trans (add_le_add le_rfl hle)⟩

end SG.Game
end
end

/-! ## GameTheory.Alternative.Induction -/
section
/-! Induction on live states. The sole remaining structural task in
this reduction is to exhibit a live witness under a uniform positive
lower bound on finite-tree costs. -/
noncomputable section
open Set Finset Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

def Buffered (G : Game S A) : Prop := ∀ s x i, G.r s x i ∈ Icc (1/4:ℝ) (3/4)

structure Obstruction (G : Game S A) (T : Set S) (η : ℝ) : Prop where
  bounded : G.Buffered
  terminals : G.AbsorbingOn T
  live : Tᶜ.Nonempty
  pos : 0 < η
  small : η < 1/32
  calls : G.Cuts T η
  gap : G.CostGap T η

variable {G : Game S A} {T : Set S} {η : ℝ}

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem Buffered.normal (h : G.Buffered) : G.Normal := by
  intro s a i
  constructor <;> linarith [(h s a i).1,(h s a i).2]

theorem Cuts.mono {d : ℝ} (h : G.Cuts T η) (hd : d ≤ η) : G.Cuts T d :=
  fun t ht y hy h' => h t ht y hy fun i => (h' i).trans (add_le_add le_rfl hd)

variable [∀ i, Nonempty (A i)]

theorem Buffered.value (h : G.Buffered) {l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1)
    (s : S) (i : I) : G.value i l s ∈ Icc (1/4:ℝ) (3/4) := by
  let v := G.value i l
  obtain ⟨x,hx⟩ := (value_spec h.normal i (Ioc_subset_Icc_self hl)).2.rivals
  have hn : (Finset.univ : Finset S).Nonempty := ⟨s,mem_univ _⟩
  obtain ⟨t,_,ht⟩ := univ.exists_min_image v hn
  obtain ⟨u,_,hu⟩ := univ.exists_max_image v hn
  constructor
  · apply le_trans _ (ht s (mem_univ s))
    obtain ⟨b,hb⟩ := (hx.actions t).2
    have heq : l*(1/4) + (1-l)*v t ≤ v t := by
      apply le_trans _ hb.le
      apply Law.lower
      intro a
      exact add_le_add (mul_le_mul_of_nonneg_left (h t a i).1 hl.1.le)
        (mul_le_mul_of_nonneg_left (Law.lower _ (fun z => ht z (mem_univ _)))
          (sub_nonneg.mpr hl.2))
    apply le_of_mul_le_mul_left _ hl.1
    linarith
  · apply (hu s (mem_univ s)).trans
    obtain ⟨b,hb⟩ := (hx.actions u).2
    have heq : v u ≤ l*(3/4) + (1-l)*v u := by
      apply hb.ge.trans
      apply Law.upper
      intro a
      exact add_le_add (mul_le_mul_of_nonneg_left (h u a i).2 hl.1.le)
        (mul_le_mul_of_nonneg_left (Law.upper _ (fun z => hu z (mem_univ _)))
          (sub_nonneg.mpr hl.2))
    apply le_of_mul_le_mul_left _ hl.1
    linarith

theorem Buffered.level (h : G.Buffered) (s : S) (i : I) :
    G.level s i ∈ Icc (1/4:ℝ) (3/4) := by
  apply isClosed_Icc.mem_of_tendsto (value_limit h.normal i s)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with l hl
  exact h.value hl _ _

theorem buffered_alternative
    (structural : ∀ H : Game S A, ∀ T η, H.Obstruction T η → H.StaysSome T H.level)
    (h : G.Buffered) (ht : G.AbsorbingOn T) (ih : G.Smaller T) : G.Alternative T G.level := by
  by_cases ha : G.StaysSome T G.level
  · exact Or.inl ha
  right
  by_contra hn
  have hl : Tᶜ.Nonempty := by
    by_contra he
    exact hn (fun s => G.terminal_exits G.level (by by_contra h'; exact he ⟨s,h'⟩))
  obtain ⟨δ,hδ,hc⟩ := cuts h.normal ha ih
  obtain ⟨η,hη,hgap⟩ := hc.cost_gap hδ h.normal ht hn (lt_min hδ (show (0:ℝ) < 1/32 by norm_num))
  exact ha (structural G T η ⟨h,ht,hl,hη.1,(lt_min_iff.mp hη.2).2,
    hc.mono (lt_min_iff.mp hη.2).1.le,hgap⟩)

theorem alternative_of_obstruction
    (structural : ∀ H : Game S A, ∀ T η, H.Obstruction T η → H.StaysSome T H.level)
    (G : Game S A) (hb : G.Normal) (T : Set S) (ht : G.AbsorbingOn T) :
    G.Alternative T G.level := by
  obtain ⟨H,a,b,ha,hq,hr,hb'⟩ := G.normalization
  have hh : H.Buffered := hb'
  have hp : G.Rescale H a b := ⟨ha,hq,hr,hb,hh.normal⟩
  have ht' := hp.absorb ht
  apply hp.alternative
  apply buffered_alternative structural hh ht'
  intro t h y hy
  apply alternative_of_obstruction structural (H.closeAt t y) (close_normal hh.normal t hy)
    (T ∪ {t}) (H.freeze_absorbing ht' _ _)
termination_by Tᶜ.ncard
decreasing_by exact fewer_live (Set.singleton_nonempty t) (singleton_subset_iff.mpr h)

theorem uniform_of_obstruction [Nonempty I] (G : Game S A)
    (structural : ∀ H : Game S A, ∀ T η, H.Obstruction T η → H.StaysSome T H.level) :
    G.HasUniform :=
  G.uniform_of_alternative (alternative_of_obstruction structural)

end SG.Game
end
end

/-! ## GameTheory.Local.Stage -/
section
/-! Next-state credits, comparisons, and support of product moves. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

theorem Law.positive_avg {p : Law S} {f : S → ℝ} (hn : ∀ t, 0 ≤ f t) :
    0 < p.avg f ↔ ∃ t, 0 < p.val t ∧ 0 < f t := by
  refine ⟨fun h => ?_,fun ⟨t,ht,hh⟩ => p.pos_term hn ht hh⟩
  by_contra! hh
  exact h.not_le (p.upper_pos hh)

omit [Fintype I] in
def force (x : Profile A) (i : I) (a : A i) := update x i (Law.dirac a)
omit [Fintype I] in
theorem force_limit {l : Filter Z} {x : Z → Profile A} {y : Profile A}
    (h : Tendsto x l (𝓝 y)) (i : I) (b : A i) :
    Tendsto (fun z => force (x z) i b) l (𝓝 (force y i b)) :=
  update_limit h _ _

namespace Game
variable (G : Game S A) {T D : Set S} {s t : S} {x : Profile A} {z : S → I → ℝ}
  {v : I → ℝ} {l : Filter Z}

theorem trans_expand (s : S) (x : Profile A) (i : I) (f : S → ℝ) :
    (G.trans s x).avg f = (x i).avg (fun b => (G.trans s (force x i b)).avg f) := by
  simp only [trans_avg,force]
  exact joint_expand _ i _

theorem trans_update (s : S) (x : Profile A) (i : I) (p : Law (A i)) (f : S → ℝ) :
    (G.trans s (update x i p)).avg f = p.avg (fun b => (G.trans s (force x i b)).avg f) := by
  simp only [trans_avg,force]
  exact joint_update _ i p _

theorem trans_pos :
    0 < (G.trans s x).val t ↔ ∃ a, 0 < (joint x).val a ∧ 0 < (G.q s a).val t :=
  Law.positive_avg fun a => (G.q s a).nn t

theorem trans_force {i : I} {b : A i} (hb : 0 < (x i).val b)
    (ht : 0 < (G.trans s (force x i b)).val t) : 0 < (G.trans s x).val t := by
  obtain ⟨a,ha,hh⟩ := G.trans_pos.mp ht
  have hd := joint_dirac _ _ _ ha
  exact G.trans_pos.mpr ⟨a,joint_pos_of_supported ha (hd.symm ▸ hb),hh⟩

theorem stays_iff : G.Stays D s x ↔ ∀ t, 0 < (G.trans s x).val t → t ∈ D := by
  constructor
  · intro h t ht
    obtain ⟨a,ha,hh⟩ := G.trans_pos.mp ht
    exact h a ha t hh
  exact fun h a ha t ht => h t (G.trans_pos.mpr ⟨a,ha,ht⟩)

theorem trans_limit (s : S) {w : Z → Profile A} (h : Tendsto w l (𝓝 x)) :
    Tendsto (fun k => G.trans s (w k)) l (𝓝 (G.trans s x)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro t
  exact Law.tendsto_fixed (joint_limit h) (fun a => (G.q s a).val t)

def earn (s : S) (x : Profile A) (z : S → I → ℝ) (i : I) :=
  (G.trans s x).avg (fun t => z t i)

def compare (s : S) (x : Profile A) (z : S → I → ℝ) : Score A :=
  fun i b => G.earn s (force x i b) z i

def Nash (s : S) (x : Profile A) (z : S → I → ℝ) :=
  ∀ i b, G.compare s x z i b ≤ G.earn s x z i

def scores (s : S) (x : Profile A) (z : S → I → ℝ) : Score A :=
  fun i b => G.compare s x z i b - G.earn s x z i

theorem compare_avg (s : S) (x : Profile A) (z : S → I → ℝ) (i : I) :
    (x i).avg (G.compare s x z i) = G.earn s x z i :=
  (G.trans_expand s x i _).symm

theorem scores_avg (s : S) (x : Profile A) (z : S → I → ℝ) (i : I) :
    (x i).avg (G.scores s x z i) = 0 := by
  unfold scores
  rw [Law.sub,Law.const,compare_avg,sub_self]

theorem earn_limit (s : S) {w : Z → Profile A} (h : Tendsto w l (𝓝 x))
    {u : Z → S → I → ℝ} (hu : Tendsto u l (𝓝 z)) :
    Tendsto (fun k => G.earn s (w k) (u k)) l (𝓝 (G.earn s x z)) :=
  tendsto_pi_nhds.mpr fun i => Law.tendsto (G.trans_limit s h)
    fun t => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu t) i

theorem compare_limit (s : S) {w : Z → Profile A} (h : Tendsto w l (𝓝 x))
    {u : Z → S → I → ℝ} (hu : Tendsto u l (𝓝 z)) (i : I) (b : A i) :
    Tendsto (fun k => G.compare s (w k) (u k) i b) l (𝓝 (G.compare s x z i b)) :=
  tendsto_pi_nhds.mp (G.earn_limit s (force_limit h i b) hu) i

variable {G}

theorem test_iff {e : ℝ} : G.Test z s x v e ↔ ∀ i b, G.compare s x z i b ≤ v i + e := by
  simp only [Test,compare,earn,trans_avg,force]

theorem Nash.support (h : G.Nash s x z) (i : I) {b : A i} (hb : 0 < (x i).val b) :
    G.compare s x z i b = G.earn s x z i := by
  rw [← G.compare_avg s x z i]
  exact (x i).on_support (fun a => (h i a).trans_eq (G.compare_avg _ _ _ _).symm) hb

theorem Nash.fixed (h : G.Nash s x z) : adjust x (G.compare s x z) = x :=
  (adjust_fixed _ _).mpr fun i b => (h i b).trans_eq (G.compare_avg _ _ _ _).symm

theorem nash_of_fixed (h : adjust x (G.compare s x z) = x) : G.Nash s x z :=
  fun i b => ((adjust_fixed _ _).mp h i b).trans_eq (G.compare_avg _ _ _ _)

theorem Stays.support (h : G.Stays D s x) {t : S} (ht : 0 < (G.trans s x).val t) : t ∈ D :=
  G.stays_iff.mp h t ht

theorem Stays.force {i : I} {b : A i} (h : G.Stays D s x) (hb : 0 < (x i).val b) :
    G.Stays D s (SG.force x i b) :=
  G.stays_iff.mpr fun _ ht => h.support (G.trans_force hb ht)

theorem Stays.earn (h : G.Stays D s x) (hz : ∀ t ∈ D, z t = v) : G.earn s x z = v := by
  ext i
  unfold Game.earn
  rw [← (G.trans s x).const (v i)]
  exact Law.cong _ fun t ht => congrFun (hz t (h.support ht)) i

theorem Stays.mono (h : G.Stays D s x) (hd : D ⊆ T) : G.Stays T s x :=
  fun a ha t ht => hd (h a ha t ht)

end Game
end SG
end
end

/-! ## GameTheory.Geometry.Regular -/
section
/-! Regular parameters and countably many inverse charts. Equal values
of two continuous local branches at a residual parameter imply that the
two values coincide locally. This gives a category argument for the
distinct-value requirement of the generic linear term. -/
noncomputable section
open Filter Topology Set MeasureTheory Function Metric
open scoped Classical
namespace SG.Tilt
variable {I : Type} [Fintype I]
local notation "E" => I → ℝ

def Regular (P : (E) → E) (x : E) := (fderiv ℝ P x).det ≠ 0

theorem regular_residual {P : (E) → E} (h : ContDiff ℝ 1 P) :
    ∀ᶠ b in residual (E), ∀ x, P x = b → Regular P x := by
  let D (n : ℕ) := closedBall (0 : E) n ∩ {x | (fderiv ℝ P x).det = 0}
  have hd (n : ℕ) : (P '' D n)ᶜ ∈ residual (E) := by
    have hc : IsCompact (D n) := (isCompact_closedBall _ _).inter_right
      (isClosed_eq (ContinuousLinearMap.continuous_det.comp (h.continuous_fderiv le_rfl))
        continuous_const)
    have hn : volume (P '' D n) = 0 :=
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ P)
        volume (fun x _ => ((h.differentiable le_rfl) x).hasFDerivAt.hasFDerivWithinAt)
        (fun _ hx => hx.2)
    apply residual_of_dense_open (hc.image h.continuous).isClosed.isOpen_compl
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra hh
    exact isOpen_interior.measure_ne_zero volume (nonempty_iff_ne_empty.mpr hh)
      (measure_mono_null interior_subset hn)
  have hall : ∀ᶠ b in residual (E), ∀ n, b ∉ P '' D n :=
    eventually_countable_forall.mpr hd
  filter_upwards [hall] with b hb
  intro x hx hs
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact hb n ⟨x,⟨mem_closedBall.mpr (by simpa only [dist_zero_right] using hn.le),hs⟩,hx⟩

theorem regular_equiv {P : (E) → E} {x : E} (h : ContDiff ℝ 1 P) (hx : Regular P x) :
    ∃ L : (E) ≃L[ℝ] (E), HasStrictFDerivAt P (L : (E) →L[ℝ] (E)) x :=
  ⟨(LinearMap.equivOfDetNeZero (fderiv ℝ P x).toLinearMap hx).toContinuousLinearEquiv,
    h.hasStrictFDerivAt le_rfl⟩

theorem Regular.injective {P : (E) → E} {x : E} (hx : Regular P x) :
    Injective (fderiv ℝ P x) :=
  (LinearMap.equivOfDetNeZero (fderiv ℝ P x).toLinearMap hx).injective

theorem Regular.isolated {P : (E) → E} {x : E} (hx : Regular P x) (h : ContDiff ℝ 1 P) :
    ∀ᶠ y in 𝓝 x, P y = P x → y = x := by
  obtain ⟨L,hl⟩ := regular_equiv h hx
  filter_upwards [hl.eventually_left_inverse] with y hy
  intro he
  rw [he,hl.localInverse_apply_image] at hy
  exact hy.symm

theorem charts {P : (E) → E} (h : ContDiff ℝ 1 P) :
    ∃ D : Set ((E) → E), D.Countable ∧ ∀ x, Regular P x → ∃ g ∈ D,
      g (P x) = x ∧ DifferentiableAt ℝ g (P x) ∧ ∀ᶠ b in 𝓝 (P x), ContinuousAt g b := by
  let S := {x | Regular P x}
  choose L hL using fun x : S => regular_equiv h x.property
  let e (x : S) := (hL x).toPartialHomeomorph P
  have hc : S ⊆ ⋃ x : S, (e x).source :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(hL _).mem_toPartialHomeomorph_source⟩
  obtain ⟨s,hs,ht⟩ := (HereditarilyLindelof_LindelofSets S).elim_countable_subcover
    (fun x => (e x).source) (fun x => (e x).open_source) hc
  let g : S → (E) → E := fun x => (e x).symm
  refine ⟨g '' s,hs.image g,?_⟩
  intro x hx
  obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (ht hx)
  have h' := (e i).map_source hix
  obtain ⟨M,hM⟩ := regular_equiv h hx
  refine ⟨g i,mem_image_of_mem _ hi,(e i).left_inv hix,?_,?_⟩
  · exact (hM.to_local_left_inverse ((e i).eventually_left_inverse hix)).differentiableAt
  · exact ((e i).open_target.eventually_mem h').mono (fun _ hb => (e i).continuousAt_symm hb)

omit [Fintype I] in
theorem tie (f g : (E) → ℝ) :
    ∀ᶠ b in residual (E), f b = g b → (∀ᶠ x in 𝓝 b, ContinuousAt f x) →
      (∀ᶠ x in 𝓝 b, ContinuousAt g x) → f =ᶠ[𝓝 b] g := by
  let D := closure {x | f x = g x}
  have ho : (frontier D)ᶜ ∈ residual (E) := residual_of_dense_open isClosed_frontier.isOpen_compl
    (interior_eq_empty_iff_dense_compl.mp (interior_frontier isClosed_closure))
  filter_upwards [ho] with b hb
  intro he hf hg
  have hm : b ∈ interior D := by
    by_contra hn
    apply hb
    rw [(show IsClosed D from isClosed_closure).frontier_eq]
    exact ⟨subset_closure he,hn⟩
  filter_upwards [hf,hg,mem_interior_iff_mem_nhds.mp hm] with x hfx hgx hdx
  exact tendsto_nhds_unique_of_frequently_eq hfx hgx (mem_closure_iff_frequently.mp hdx)

theorem branch_collision {P Q : (E) → E} (hp : ContDiff ℝ 1 P) (hq : ContDiff ℝ 1 Q)
    (u v : (E) → (E) → ℝ)
    (hu : Continuous (fun z : (E) × (E) => u z.1 z.2))
    (hv : Continuous (fun z : (E) × (E) => v z.1 z.2)) :
    ∀ᶠ b in residual (E), ∀ x y, P x = b → Q y = b → u b x = v b y →
      ∃ f g : (E) → E, f b = x ∧ g b = y ∧ DifferentiableAt ℝ f b ∧
        DifferentiableAt ℝ g b ∧ (fun c => u c (f c)) =ᶠ[𝓝 b] (fun c => v c (g c)) := by
  obtain ⟨D,hD,hd⟩ := charts hp
  obtain ⟨D',hD',hd'⟩ := charts hq
  haveI := hD.to_subtype
  haveI := hD'.to_subtype
  have ht : ∀ᶠ b in residual (E), ∀ f : D, ∀ g : D',
      u b (f.val b) = v b (g.val b) →
      (∀ᶠ x in 𝓝 b, ContinuousAt (fun c => u c (f.val c)) x) →
      (∀ᶠ x in 𝓝 b, ContinuousAt (fun c => v c (g.val c)) x) →
      (fun c => u c (f.val c)) =ᶠ[𝓝 b] (fun c => v c (g.val c)) :=
    eventually_countable_forall.mpr fun f => eventually_countable_forall.mpr fun g =>
      tie (fun c => u c (f.val c)) (fun c => v c (g.val c))
  filter_upwards [ht,regular_residual hp,regular_residual hq] with b hb h₁ h₂
  intro x y hx hy he
  obtain ⟨f,hf,hfx,hdf,hcf⟩ := hd x (h₁ _ hx)
  obtain ⟨g,hg,hgy,hdg,hcg⟩ := hd' y (h₂ _ hy)
  rw [hx] at hfx hdf hcf
  rw [hy] at hgy hdg hcg
  refine ⟨f,g,hfx,hgy,hdf,hdg,hb ⟨f,hf⟩ ⟨g,hg⟩ ?_ ?_ ?_⟩
  · simpa only [hfx,hgy] using he
  · exact hcf.mono fun c hc => hu.continuousAt.comp (continuousAt_id.prodMk_nhds hc)
  · exact hcg.mono fun c hc => hv.continuousAt.comp (continuousAt_id.prodMk_nhds hc)

end SG.Tilt
end
end

/-! ## GameTheory.Geometry.Kernel -/
section
/-! A common, positive, compactly supported smoothing operator. The minus
sign in the integral is the convolution convention used in mathlib. -/
noncomputable section
open MeasureTheory Function Finset
namespace SG
variable {I B : Type} [Fintype I] [Fintype B]

abbrev Kernel (I : Type) [Fintype I] := ContDiffBump (0 : I → ℝ)
namespace Kernel
variable (φ : Kernel I) {f g : (I → ℝ) → ℝ}

def avg (f : (I → ℝ) → ℝ) : ℝ := ∫ h, φ.normed volume h * f (-h)

theorem integrable (hf : Continuous f) :
    Integrable (fun h => φ.normed volume h * f (-h)) := by
  apply (φ.continuous_normed.mul (hf.comp continuous_neg)).integrable_of_hasCompactSupport
  exact φ.hasCompactSupport_normed.mul_right

@[simp] theorem const (c : ℝ) : φ.avg (fun _ => c) = c := by
  rw [avg,integral_mul_const,φ.integral_normed,one_mul]

theorem add (hf : Continuous f) (hg : Continuous g) :
    φ.avg (fun h => f h + g h) = φ.avg f + φ.avg g := by
  simp only [avg,mul_add]
  exact integral_add (φ.integrable hf) (φ.integrable hg)

theorem mono (hf : Continuous f) (hg : Continuous g)
    (h : ∀ d, ‖d‖ ≤ φ.rOut → f d ≤ g d) : φ.avg f ≤ φ.avg g := by
  apply integral_mono (φ.integrable hf) (φ.integrable hg)
  intro d
  by_cases hd : φ.normed volume d = 0
  · simp [hd]
  apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed d)
  apply h
  have hi : d ∈ support (φ.normed volume) := hd
  rw [φ.support_normed_eq,Metric.mem_ball,dist_zero_right] at hi
  simpa only [norm_neg] using hi.le

theorem exchange (p : Law B) {u : B → (I → ℝ) → ℝ} (hu : ∀ a, Continuous (u a)) :
    φ.avg (fun h => p.avg (fun a => u a h)) = p.avg (fun a => φ.avg (u a)) := by
  simp only [avg, Law.avg, mul_sum]
  have hh (a : B) : Integrable (fun h => φ.normed volume h * (p.val a * u a (-h))) :=
    φ.integrable (continuous_const.mul (hu a))
  rw [integral_finset_sum _ (fun a _ => hh a)]
  apply sum_congr rfl
  intro a _
  simp only [mul_left_comm (φ.normed volume _) (p.val a),integral_const_mul]

def smooth (f : (I → ℝ) → ℝ) (x : I → ℝ) := φ.avg (fun h => f (x+h))

theorem regular (hf : Continuous f) : ContDiff ℝ 2 (φ.smooth f) := by
  have he : φ.smooth f = convolution (φ.normed volume) f
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    ext x
    simp only [smooth,avg,convolution_mul,sub_eq_add_neg]
  rw [he]
  exact φ.hasCompactSupport_normed.contDiff_convolution_left (n := 2)
    (ContinuousLinearMap.mul ℝ ℝ) φ.contDiff_normed hf.locallyIntegrable

end Kernel
end SG
end
end

/-! ## GameTheory.Geometry.Smoothing -/
section
/-! Smoothing the Lipschitz cost. A common kernel works simultaneously
at all live states. The variance term includes the terminal children. -/
noncomputable section
open Set Finset Function Filter Topology
open scoped Classical
namespace SG
variable {I B S : Type} [Fintype I] [Fintype B]

namespace Moment
def linear (b x : I → ℝ) := ∑ i, b i * x i
def penalty (β : ℝ) (b x : I → ℝ) := β/2 * sq x + linear b x

theorem avg_linear {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v) (b : I → ℝ) :
    p.avg (fun a => linear b (z a)) = linear b v := by
  unfold linear
  rw [Law.sum _ _ (fun i a => b i * z a i)]
  simp only [Law.mul,h _]

theorem avg_penalty {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v)
    (β : ℝ) (b : I → ℝ) :
    p.avg (fun a => penalty β b (z a)) = penalty β b v + β/2 * variance p z v := by
  unfold penalty
  rw [Law.add,Law.mul,avg_linear h,variance_id h]
  ring

theorem penalty_regular (β : ℝ) (b : I → ℝ) : ContDiff ℝ 2 (penalty β b) := by
  unfold penalty sq linear
  apply ContDiff.add
  · exact contDiff_const.mul (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2)
  · exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)

theorem keep_cost {p : Law B} {z : B → I → ℝ} {v : I → ℝ} (h : Mean p z v)
    (F : B → Prop) (u : B → ℝ) {β δ : ℝ} {b : I → ℝ}
    (ht : ∀ a, 0 < p.val a → F a → penalty β b (z a) ≤ δ/8) :
    p.avg (keep F u) + penalty β b v - δ + (7*δ/8)*prob p F + β/2*variance p z v ≤
      p.avg (keep F fun a => u a + penalty β b (z a) - δ) := by
  calc
    _ = p.avg (fun a => keep F u a + penalty β b (z a) - δ +
        (7*δ/8)*(if F a then 1 else 0)) := by
      rw [Law.add,Law.sub,Law.add,Law.const,avg_penalty h,Law.mul,prob]
      ring
    _ ≤ _ := by
      apply Law.mono_pos
      intro a ha
      unfold keep
      split
      next he => linarith [ht a ha he]
      · simp

end Moment
open Moment

structure Smoothing (I : Type) [Fintype I] (η : ℝ) where
  φ : Kernel I
  β : ℝ
  b : I → ℝ
  pos : 0 < β
  radius : φ.rOut ≤ η^2/8
  score : φ.rOut ≤ η^3/4
  room : φ.rOut ≤ η/16
  small : ∀ x, (∀ i, x i ∈ Icc (0:ℝ) 1) → |penalty β b x| ≤ η^2/8

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I] [Fintype S]
  {G : Game S A} {T : Set S} {η : ℝ} {s : S} {v : I → ℝ}

def innerBox (G : Game S A) (s : S) (η : ℝ) :=
  Icc (fun i => G.level s i - η/8) (fun _ => (7:ℝ)/8)

def W (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (y : I → ℝ) :=
  C.φ.smooth (G.cost T η s) y + penalty C.β C.b y - η^2

variable [∀ i, Nonempty (A i)]
namespace Obstruction
variable (H : G.Obstruction T η) (C : Smoothing I η)
include H

theorem continuous (s : S) : Continuous (G.cost T η s) := by
  by_cases hs : s ∉ T
  · exact cost_continuous H.bounded.normal hs H.pos.le
  have hc : ∀ x, G.costs T η s x = ∅ := by
    intro x
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro _ ⟨_,_,ht,_⟩
    exact hs ht.live
  unfold cost
  simp only [hc]
  exact continuous_const

theorem regular (s : S) : ContDiff ℝ 2 (G.W T C s) :=
  ((C.φ.regular (H.continuous s)).add (penalty_regular _ _)).sub contDiff_const

theorem core_shift (hv : v ∈ G.innerBox s η) {y : I → ℝ} (h : dist y v ≤ η/2) :
    G.Inside s η y := by
  have hm (i : I) : G.level s i - η ≤ y i ∧ y i ≤ 1 ∧ 0 ≤ y i := by
    have h₁ : G.level s i - η/8 ≤ v i := hv.1 i
    have h₂ : v i ≤ 7/8 := hv.2 i
    have hg := abs_le.mp ((coordinate_dist y v i).trans h)
    have hl := (H.bounded.level s i).1
    refine ⟨?_,?_,?_⟩ <;> linarith [H.small,H.pos]
  exact ⟨⟨fun i => (hm i).1,fun i => (hm i).2.1⟩,fun i => ⟨(hm i).2.2,(hm i).2.1⟩⟩

theorem core_inside (hv : v ∈ G.innerBox s η) : G.Inside s η v :=
  H.core_shift hv (by rw [dist_self]; exact (half_pos H.pos).le)

theorem lower (hs : s ∉ T) (hv : v ∈ G.innerBox s η) :
    -(η^2/8) ≤ G.W T C s v := by
  have hc : η^2 ≤ C.φ.smooth (G.cost T η s) v := by
    rw [← C.φ.const (η^2)]
    apply C.φ.mono continuous_const ((H.continuous s).comp (continuous_const.add continuous_id))
    intro y hy
    apply H.gap s hs _ (H.core_shift hv _)
    rw [dist_eq_norm,add_sub_cancel_left,id_eq]
    linarith [C.room,H.pos]
  unfold W
  linarith [(abs_le.mp (C.small v (H.core_inside hv).2)).1]

theorem smooth_node (hs : s ∉ T) (p : Law B) (F : B → Prop)
    (t : B → S) (z : B → I → ℝ) (hm : Mean p z v)
    (ht : ∀ a, 0 < p.val a → F a → ∀ i, z a i ∈ Icc (0:ℝ) 1)
    (hc : ∀ y : I → ℝ, ‖y‖ ≤ C.φ.rOut →
      G.cost T η s (v + (1 - prob p F) • y) ≤
        p.avg (keep F fun a => G.cost T η (t a) (z a + y))) :
    G.W T C s v ≤ p.avg (keep F fun a => G.W T C (t a) (z a)) -
      η^2/2 * prob p F - C.β/2 * variance p z v := by
  let u := fun (a : B) (y : I → ℝ) => keep F (fun k => G.cost T η (t k) (z k+y)) a
  have hu (a) : Continuous (u a) := by
    unfold u keep
    by_cases h : F a
    · simp only [if_pos h]; exact continuous_const
    simp only [if_neg h]
    exact (H.continuous (t a)).comp (continuous_const.add continuous_id)
  have hh : Continuous (fun y => p.avg (fun a => u a y)) := by
    unfold Law.avg
    exact continuous_finset_sum _ fun a _ => continuous_const.mul (hu a)
  have h₀ := (prob_unit p F).1
  have he : C.φ.smooth (G.cost T η s) v ≤
      C.φ.avg (fun y => p.avg (fun a => u a y) + η^2/8 * prob p F) := by
    apply C.φ.mono ((H.continuous s).comp (continuous_const.add continuous_id))
      (hh.add continuous_const)
    intro y hy
    apply le_trans (b := G.cost T η s (v + (1 - prob p F) • y) + η^2/8*prob p F)
    · rw [← sub_le_iff_le_add']
      apply (cost_lip H.bounded.normal hs H.pos.le _ _).trans
      rw [dist_add_left,dist_eq_norm,id_eq,sub_smul,one_smul,sub_sub_cancel,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg h₀,mul_comm]
      exact mul_le_mul_of_nonneg_right (hy.trans C.radius) h₀
    exact add_le_add (hc y hy) le_rfl
  rw [C.φ.add hh continuous_const,C.φ.const,C.φ.exchange p hu] at he
  have heu : (fun a => C.φ.avg (u a)) =
      keep F (fun a => C.φ.smooth (G.cost T η (t a)) (z a)) := by
    funext a
    by_cases h : F a <;> simp only [u,keep,h,if_true,if_false,Kernel.const,Kernel.smooth]
  rw [heu] at he
  have hl := keep_cost (δ := η^2) (β := C.β) (b := C.b) hm F
    (fun a => C.φ.smooth (G.cost T η (t a)) (z a))
    (fun a ha h => (abs_le.mp (C.small _ (ht a ha h))).2)
  unfold W
  linarith only [he,hl,mul_nonneg (sq_nonneg η) h₀]

end Obstruction
end Game
end SG
end
end

/-! ## GameTheory.Geometry.Transfer -/
section
/-! Strictness and equality conditions for smooth cost transfers. -/
noncomputable section
open Set Finset Function Filter Topology
open scoped Classical
namespace SG
variable {I B S : Type} [Fintype I] [Fintype B]

theorem Law.eq_upper {p : Law B} {f : B → ℝ} {w : ℝ}
    (hu : ∀ a, 0 < p.val a → f a ≤ w) (hl : w ≤ p.avg f)
    {a : B} (ha : 0 < p.val a) : f a = w := by
  refine le_antisymm (hu a ha) (le_of_not_gt fun h => ?_)
  have h' : p.avg f < p.avg (fun _ => w) := by
    apply Finset.sum_lt_sum
    · intro b _
      rcases (p.nn b).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hu b he) he.le
    · exact ⟨a,mem_univ _,mul_lt_mul_of_pos_left h ha⟩
  exact hl.not_lt (h'.trans_eq (p.const w))

namespace Moment
theorem sq_zero {z v : I → ℝ} (h : sq (z-v) ≤ 0) : z = v := by
  funext i
  have hi : (z i - v i)^2 ≤ 0 :=
    (single_le_sum (f := fun j => ((z-v) j)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans h
  exact sub_eq_zero.mp (by nlinarith [sq_nonneg (z i-v i)])

theorem prob_eq {p : Law B} {F : B → Prop} (h : ∀ a, 0 < p.val a → ¬ F a) :
    prob p F = 0 := by
  rw [prob,← p.const 0]
  apply p.cong
  intro a ha
  simp [h a ha]

theorem prob_zero {p : Law B} {F : B → Prop} (h : prob p F = 0)
    {a : B} (ha : 0 < p.val a) : ¬ F a := by
  intro hf
  have hp : 0 < prob p F := p.pos_term (f := fun b => if F b then 1 else 0)
    (by intro b; dsimp only; split <;> simp) ha (by simp [hf])
  exact h.not_gt hp

end Moment
open Moment
namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I] [Fintype S]
  {G : Game S A} {T : Set S} {η : ℝ} {s t : S} {v : I → ℝ}

def charge (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (v : I → ℝ) :=
  if s ∈ T then -(η^2/2) else G.W T C s v

def Transfer (G : Game S A) (T : Set S) (C : Smoothing I η)
    (s : S) (v : I → ℝ) (p : Law B) (t : B → S) (z : B → I → ℝ) :=
  G.W T C s v ≤ p.avg (fun a => G.charge T C (t a) (z a) - C.β/2 * Moment.sq (z a - v))

variable {C : Smoothing I η} {p : Law B} {u : B → S} {z : B → I → ℝ} {w : ℝ}

theorem Transfer.bound (h : G.Transfer T C s v p u z) :
    G.W T C s v ≤ p.avg (fun a => G.charge T C (u a) (z a)) := by
  apply LE.le.trans h
  exact p.mono (fun a => sub_le_self _ (mul_nonneg (half_pos C.pos).le (sq_nn _)))

theorem charge_le (hη : 0 < η) (hw : -(η^2/8) ≤ w)
    (hz : s ∉ T → G.W T C s v ≤ w) : G.charge T C s v ≤ w := by
  unfold charge
  split
  · linarith [sq_pos_of_pos hη]
  next h => exact hz h

theorem Transfer.upper (h : G.Transfer T C s v p u z) (hη : 0 < η)
    (hw : -(η^2/8) ≤ w) (hz : ∀ a, 0 < p.val a → u a ∉ T → G.W T C (u a) (z a) ≤ w) :
    G.W T C s v ≤ w :=
  h.bound.trans (p.upper_pos fun a ha => charge_le hη hw (hz a ha))

theorem Transfer.rigid (h : G.Transfer T C s v p u z) (hη : 0 < η)
    (hw : -(η^2/8) ≤ w) (hz : ∀ a, 0 < p.val a → u a ∉ T → G.W T C (u a) (z a) ≤ w)
    (hs : w ≤ G.W T C s v) {a : B} (ha : 0 < p.val a) :
    u a ∉ T ∧ z a = v ∧ G.W T C (u a) (z a) = w := by
  have hh := Law.eq_upper (fun b hb => (sub_le_self _ (mul_nonneg (half_pos C.pos).le
    (sq_nn _))).trans (charge_le hη hw (hz b hb))) (hs.trans h) ha
  have hl := charge_le hη hw (hz a ha)
  have he := mul_nonneg (half_pos C.pos).le (sq_nn (z a - v))
  have hd : G.charge T C (u a) (z a) = w := by linarith
  have hn : u a ∉ T := by
    intro ht
    rw [charge,if_pos ht] at hd
    nlinarith [sq_pos_of_pos hη]
  refine ⟨hn,sq_zero (le_of_mul_le_mul_left ?_ (half_pos C.pos)),?_⟩
  · linarith
  simpa only [charge,if_neg hn] using hd

namespace Obstruction
variable [∀ i, Nonempty (A i)] (H : G.Obstruction T η) (C : Smoothing I η)
include H

theorem transfer (hs : s ∉ T) (p : Law B) (u : B → S) (z : B → I → ℝ)
    (hm : Mean p z v) (ht : ∀ a, 0 < p.val a → u a ∈ T → ∀ i, z a i ∈ Icc (0:ℝ) 1)
    (hc : ∀ y : I → ℝ, ‖y‖ ≤ C.φ.rOut →
      G.cost T η s (v + (1 - prob p (fun a => u a ∈ T)) • y) ≤
        p.avg (keep (fun a => u a ∈ T) fun a => G.cost T η (u a) (z a + y))) :
    G.Transfer T C s v p u z := by
  have hh := H.smooth_node C hs p (fun a => u a ∈ T) u z hm ht hc
  unfold Transfer
  rw [Law.sub,Law.mul]
  refine hh.trans_eq (congrArg (fun x => x - C.β/2 * variance p z v) ?_)
  rw [prob,← Law.mul,← Law.sub]
  apply p.cong
  intro a _
  unfold keep charge
  split <;> ring

theorem inner_level (s : S) : G.level s ∈ G.innerBox s η :=
  ⟨fun _ => sub_le_self _ (by linarith [H.pos]),
    fun i => ((H.bounded.level s i).2.trans (by norm_num : (3:ℝ)/4 ≤ 7/8))⟩

omit [∀ i, Nonempty (A i)] H in
theorem inner_floor (hv : v ∈ G.innerBox s η) (i : I) : G.level s i ≤ v i + η/8 := by
  have hi : G.level s i - η/8 ≤ v i := hv.1 i
  linarith

theorem shift_inside (hv : v ∈ G.innerBox s η) {y : I → ℝ}
    (hy : ‖y‖ ≤ C.φ.rOut) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    G.Inside s η (v + a • y) := by
  apply H.core_shift hv
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans (by linarith [H.pos,C.room])

end Obstruction
end Game
end SG
end
end

/-! ## GameTheory.Geometry.Minimum -/
section
/-! Common minimization using the laws of calls in the reduced games.
The comparison near the minimum is valid on a full neighborhood in
payoff space, even when the minimum is on the boundary of a box. -/
noncomputable section
open Set Finset Function Filter Topology
open scoped Classical
namespace SG
open Moment
variable {I S : Type} [Fintype I]

theorem coordinate_norm (x : I → ℝ) (i : I) : |x i| ≤ ‖x‖ := by
  simpa only [Pi.zero_apply,sub_zero,dist_zero_right] using coordinate_dist x 0 i

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I] [Fintype S]
  {G : Game S A} {T : Set S} {η : ℝ} {s t : S} {y : I → ℝ} {p : Law S}

theorem Call.target (h : G.Call T s t y p) (u : S) (hu : 0 < p.val u) (hl : u ∉ T) :
    u = t := (h.2.2.1 u hu).resolve_left hl

theorem Call.keep (h : G.Call T s t y p) (f : S → ℝ) :
    p.avg (Moment.keep (fun u => u ∈ T) f) = p.val t * f t := by
  rw [Law.avg,Fintype.sum_eq_single t]
  · simp [Moment.keep,h.1]
  intro u hu
  rcases (p.nn u).eq_or_lt with he|he
  · rw [← he,zero_mul]
  have hi : u ∈ T := by by_contra hn; exact hu (h.target u he hn)
  simp [Moment.keep,hi]

theorem Call.prob (h : G.Call T s t y p) : 1 - Moment.prob p (fun u => u ∈ T) = p.val t := by
  have he := h.keep (fun _ => 1)
  rw [mul_one] at he
  rw [Moment.prob,← he,← p.const 1,← Law.sub]
  apply p.cong
  intro a _
  simp only [Law.const,Moment.keep]
  split <;> simp

theorem output_dirac (G : Game S A) (t : S) (z : I → ℝ) :
    G.output (Law.dirac t) t z = z := by ext i; simp [output,price]

structure Bottom (G : Game S A) (T : Set S) (C : Smoothing I η) (y : I → ℝ) (w : ℝ) :
    Prop where
  member : ∀ s ∉ T, y ∈ G.innerBox s η
  value : ∀ s ∉ T, G.W T C s y = w
  least : ∀ s ∉ T, ∀ v ∈ G.innerBox s η, w ≤ G.W T C s v
  agree : ∀ s ∉ T, ∀ t ∉ T, G.W T C s =ᶠ[𝓝 y] G.W T C t
  lower : -(η^2/8) ≤ w

namespace Obstruction
variable [∀ i, Nonempty (A i)] (H : G.Obstruction T η) (C : Smoothing I η)
include H

theorem output_inner (h : G.Call T s t y p) (hy : y ∈ G.innerBox t η) :
    G.output p t y ∈ G.innerBox s η := by
  constructor
  · intro i
    exact sub_le_iff_le_add.mpr (h.floor H.bounded.normal H.terminals
      (by linarith [H.pos] : 0 ≤ η/8) (inner_floor hy) i)
  intro i
  apply p.upper
  intro u
  unfold price
  split
  · exact hy.2 i
  · exact (H.inner_level u).2 i

theorem call_transfer (hs : s ∉ T) (h : G.Call T s t y p) (hy : y ∈ G.innerBox t η) :
    G.Transfer T C s (G.output p t y) p id (G.price t y) := by
  apply H.transfer (v := G.output p t y) C hs p id (G.price t y) (fun _ => rfl)
  · intro a _ ha
    have he : a ≠ t := by rintro rfl; exact h.1 ha
    simpa only [price,if_neg he] using level_within H.bounded.normal a
  intro d hd
  simp only [id_eq,h.prob,h.keep]
  have ho : G.output p t y + p.val t • d = G.output p t (y+d) := by
    ext i
    rw [output_add G p t y (y+d)]
    simp
  rw [ho]
  simp only [price,if_true]
  apply cost_call hs h (inside_unit (H.core_inside hy))
  · intro i
    simp only [Pi.add_apply,add_sub_cancel_left]
    linarith [coordinate_norm d i,C.score,C.φ.rOut_pos]
  · rw [← ho]
    exact H.shift_inside C (H.output_inner h hy) hd ⟨p.nn _,p.le_one _⟩
  · simpa only [one_smul] using H.shift_inside C hy hd (a := 1) ⟨zero_le_one,le_rfl⟩

theorem minimum_exists :
    ∃ t ∉ T, ∃ y ∈ G.innerBox t η, ∀ s ∉ T, ∀ z ∈ G.innerBox s η,
      G.W T C t y ≤ G.W T C s z := by
  have hh (s : S) := (show IsCompact (G.innerBox s η) from isCompact_Icc).exists_isMinOn
    ⟨_,H.inner_level s⟩ (H.regular C s).continuous.continuousOn
  choose z hz hm using hh
  have hn : (univ.filter fun s => s ∉ T).Nonempty := by
    obtain ⟨s,hs⟩ := H.live
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨t,ht,hmin⟩ := exists_min_image _ (fun s => G.W T C s (z s)) hn
  exact ⟨t,(mem_filter.mp ht).2,z t,hz t,fun s hs _ hv =>
    (hmin s (mem_filter.mpr ⟨mem_univ _,hs⟩)).trans (hm s hv)⟩

theorem min_call (hs : s ∉ T) (ht : t ∉ T) (hy : y ∈ G.innerBox t η)
    (hm : ∀ z ∈ G.innerBox s η, G.W T C t y ≤ G.W T C s z) :
    G.Call T s t y (Law.dirac t) ∧ y ∈ G.innerBox s η ∧ G.W T C s y = G.W T C t y := by
  obtain ⟨p,hp⟩ := H.calls.call ht (H.core_inside hy).2 (inside_unit (H.core_inside hy)) s
  have ho := H.output_inner hp hy
  have hh := H.call_transfer C hs hp hy
  have h₁ (u : S) (hu : 0 < p.val u) (hn : id u ∉ T) :
      G.W T C (id u) (G.price t y u) ≤ G.W T C t y := by
    simp [price,hp.target u hu hn]
  have he : p = Law.dirac t := p.eq_dirac_of_support fun u hu =>
    hp.target u hu (hh.rigid H.pos (H.lower C ht hy) h₁ (hm _ ho) hu).1
  have hb := hh.upper H.pos (H.lower C ht hy) h₁
  subst p
  rw [output_dirac] at ho hb
  exact ⟨hp,ho,le_antisymm hb (hm _ ho)⟩

theorem nearby_le (hs : s ∉ T) (h : G.Call T s t y (Law.dirac t))
    (hs' : y ∈ G.innerBox s η) (ht' : y ∈ G.innerBox t η) :
    ∀ᶠ z in 𝓝 y, G.W T C s z ≤ G.W T C t z := by
  filter_upwards [Metric.ball_mem_nhds y C.φ.rOut_pos] with z hz
  unfold W
  refine sub_le_sub (add_le_add ?_ le_rfl) le_rfl
  apply C.φ.mono ((H.continuous s).comp (continuous_const.add continuous_id))
    ((H.continuous t).comp (continuous_const.add continuous_id))
  intro d hd
  simp only [Function.comp_apply,id_eq]
  have hg : dist (z+d) y ≤ 2*C.φ.rOut := by
    have hx := dist_triangle (z+d) z y
    rw [dist_eq_norm (z+d) z,add_sub_cancel_left] at hx
    linarith [Metric.mem_ball.mp hz]
  have hf : dist (z+d) y ≤ η/2 := by linarith [C.room,H.pos]
  have he := cost_call (z := z+d) hs h (inside_unit (H.core_inside ht'))
    (fun i => (coordinate_dist (z+d) y i).trans (by linarith [C.score,C.φ.rOut_pos]))
    (by rw [output_dirac]; exact H.core_shift hs' hf) (H.core_shift ht' hf)
  simpa only [output_dirac,Law.dirac_at,one_mul] using he

theorem bottom : ∃ y w, G.Bottom T C y w := by
  obtain ⟨t,ht,y,hy,hm⟩ := H.minimum_exists C
  have he (s) (hs : s ∉ T) := H.min_call C hs ht hy (hm s hs)
  refine ⟨y,G.W T C t y,fun s hs => (he s hs).2.1,fun s hs => (he s hs).2.2,
    hm,?_,H.lower C ht hy⟩
  have hle (s) (hs : s ∉ T) (u) (hu : u ∉ T) : ∀ᶠ z in 𝓝 y, G.W T C s z ≤ G.W T C u z := by
    have hv := H.min_call C hs hu (he u hu).2.1
      (fun z hz => (he u hu).2.2.trans_le (hm s hs z hz))
    exact H.nearby_le C hs hv.1 hv.2.1 (he u hu).2.1
  intro s hs u hu
  filter_upwards [hle s hs u hu,hle u hu s hs] with z h₁ h₂
  exact le_antisymm h₁ h₂

end Obstruction
end Game
end SG
end
end

/-! ## GameTheory.Geometry.Directions -/
section
/-! Coordinate derivatives, restrictions to affine faces, and
differentiation of stationary values with respect to the tilt. -/
noncomputable section
open Set Filter Topology Function Finset
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "E" => I → ℝ

def axis (i : I) : E := Pi.single i 1
omit [Fintype I] in
@[simp] theorem axis_self (i : I) : axis i i = 1 := Pi.single_eq_same _ _
omit [Fintype I] in
theorem axis_apply (i j : I) : axis i j = if j = i then 1 else 0 := Pi.single_apply _ _ _

def grad (f : (E) → ℝ) (x : E) (i : I) := fderiv ℝ f x (axis i)

theorem sum_axes (v : E) : ∑ i, v i • axis i = v := by
  ext j
  simp [Finset.sum_apply,axis_apply]

theorem deriv_axes (f : (E) → ℝ) (x v : E) :
    fderiv ℝ f x v = ∑ i, v i * grad f x i := by
  nth_rw 1 [← sum_axes v]
  simp only [map_sum,map_smul,smul_eq_mul,grad]

theorem grad_reg {f : (E) → ℝ} (h : ContDiff ℝ 2 f) (i : I) :
    ContDiff ℝ 1 (fun x => grad f x i) :=
  (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

omit [DecidableEq I] in
theorem line_hasDeriv (x v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

omit [DecidableEq I] in
theorem along {f : (E) → ℝ} (x v : E) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have ha : DifferentiableAt ℝ f (x + (0:ℝ) • v) := by simpa
  simpa only [zero_smul,add_zero,Function.comp_def] using
    ha.hasFDerivAt.comp_hasDerivAt 0 (line_hasDeriv x v 0)

namespace Tilt
open Moment

def adjust (f : (E) → ℝ) (b x : E) := f x + linear b x

omit [DecidableEq I] in
theorem adjust_reg {f : (E) → ℝ} (h : ContDiff ℝ 2 f) (b : E) :
    ContDiff ℝ 2 (adjust f b) :=
  h.add (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i))

omit [DecidableEq I] in
theorem adjust_deriv {f : (E) → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (b v : E) :
    fderiv ℝ (adjust f b) x v = fderiv ℝ f x v + linear b v := by
  have hl : HasFDerivAt (linear b)
      (∑ i, b i • (ContinuousLinearMap.proj i : (E) →L[ℝ] ℝ)) x :=
    HasFDerivAt.sum (A := fun (i : I) (y : E) => b i * y i)
      (A' := fun i => b i • (ContinuousLinearMap.proj i : (E) →L[ℝ] ℝ))
      fun i _ => (hasFDerivAt_apply i x).const_mul (b i)
  unfold adjust
  rw [(hf.hasFDerivAt.add hl).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,linear]

theorem grad_adjust {f : (E) → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (b : E) (i : I) :
    grad (adjust f b) x i = grad f x i + b i := by
  unfold grad
  rw [adjust_deriv hf]
  simp [linear,axis_apply]

def mask (J : Set I) (c x : E) (i : I) := if i ∈ J then x i else c i

def Fixed (J : Set I) (c x : E) : Prop := ∀ i ∉ J, x i = c i
def Free (J : Set I) (v : E) := Fixed J 0 v
def Stationary (f : (E) → ℝ) (J : Set I) (x : E) : Prop := ∀ i ∈ J, grad f x i = 0

omit [DecidableEq I] in
theorem mask_reg (J : Set I) (c : E) : ContDiff ℝ 2 (mask J c) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i ∈ J
  · simp only [mask,if_pos h]; exact contDiff_apply ℝ ℝ i
  simp only [mask,if_neg h]
  exact contDiff_const

omit [Fintype I] [DecidableEq I] in
theorem mask_eq {J : Set I} {c x : E} (h : Fixed J c x) : mask J c x = x := by
  ext i
  unfold mask
  split
  · rfl
  next hi => exact (h i hi).symm

theorem Stationary.zero {J : Set I} {x v : E} {f : (E) → ℝ}
    (h : Stationary f J x) (hv : Free J v) : fderiv ℝ f x v = 0 := by
  rw [deriv_axes]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ J
  · rw [h i hi,mul_zero]
  rw [hv i hi,Pi.zero_apply,zero_mul]

omit [DecidableEq I] in
theorem fixed_deriv {J : Set I} {c b : E} {u : (E) → E} (hu : DifferentiableAt ℝ u b)
    (hf : ∀ d, Fixed J c (u d)) (v : E) : Free J (fderiv ℝ u b v) := by
  intro i hi
  have hh := (hasFDerivAt_apply i (u b)).comp b hu.hasFDerivAt
  have he : (fun x : E => x i) ∘ u = fun _ => c i := funext fun d => hf d i hi
  rw [he] at hh
  have hm := congrArg (fun l : (E) →L[ℝ] ℝ => l v)
    (hh.unique (hasFDerivAt_const (c i) b))
  exact hm

omit [DecidableEq I] in
theorem moving_linear {b : E} {u : (E) → E} (hu : DifferentiableAt ℝ u b) (v : E) :
    fderiv ℝ (fun d => linear d (u d)) b v = linear b (fderiv ℝ u b v) + linear v (u b) := by
  let e := fun i => (ContinuousLinearMap.proj i : (E) →L[ℝ] ℝ)
  have hc (i : I) : HasFDerivAt (fun d => u d i) ((e i).comp (fderiv ℝ u b)) b := by
    exact (hasFDerivAt_apply (𝕜 := ℝ) i (u b)).comp b hu.hasFDerivAt
  have hl : HasFDerivAt (fun d => linear d (u d))
      (∑ i, (b i • (e i).comp (fderiv ℝ u b) + u b i • e i)) b :=
    HasFDerivAt.sum (A := fun i d => d i * u d i) (A' := fun i =>
      b i • (e i).comp (fderiv ℝ u b) + u b i • e i) fun i _ =>
        (hasFDerivAt_apply (𝕜 := ℝ) i b).mul (hc i)
  rw [hl.fderiv]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,e,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,linear,sum_add_distrib,mul_comm (u b _)]

theorem envelope {f : (E) → ℝ} (h : ContDiff ℝ 2 f) {J : Set I} {c b : E}
    {u : (E) → E} (hu : DifferentiableAt ℝ u b)
    (hf : ∀ d, Fixed J c (u d)) (hs : Stationary (adjust f b) J (u b)) (i : I) :
    grad (fun d => adjust f d (u d)) b i = u b i := by
  have hd := h.differentiable (by norm_num) (u b)
  have hL : DifferentiableAt ℝ (fun d => linear d (u d)) b := by
    unfold linear
    fun_prop
  have he := hs.zero (fixed_deriv hu hf (axis i))
  rw [adjust_deriv hd] at he
  unfold grad adjust
  have hdv := ((hd.hasFDerivAt.comp b hu.hasFDerivAt).add hL.hasFDerivAt).fderiv
  simp only [comp_apply] at hdv
  rw [hdv,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,moving_linear hu,
    ← add_assoc,he,zero_add]
  simp [linear,axis_apply]

end Tilt
end SG
end
end

/-! ## GameTheory.Geometry.Face -/
section
/-! Affine faces are treated in the original ambient space by carrying
through dummy coordinates. Adding one extra partial-derivative condition
makes the test map independent of one dummy variable. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Tilt
variable {I : Type} [Fintype I] [DecidableEq I]
variable {f g : ((I → ℝ)) → ℝ} {x y c b : (I → ℝ)} {J K : Set I}

def test (f : ((I → ℝ)) → ℝ) (J : Set I) (c : (I → ℝ)) (K : Set I) (u : (I → ℝ)) (i : I) :=
  if i ∈ K then -grad f (mask J c u) i else u i

theorem test_reg (hf : ContDiff ℝ 2 f) (J : Set I) (c : (I → ℝ)) (K : Set I) :
    ContDiff ℝ 1 (test f J c K) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i ∈ K
  · simp only [test,if_pos hi]
    exact ((grad_reg hf i).comp ((mask_reg J c).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2))).neg
  simp only [test,if_neg hi]
  exact contDiff_apply ℝ ℝ i

omit [Fintype I] [DecidableEq I] in
theorem mask_lift (hx : Fixed J c x) (b : (I → ℝ)) : mask J c (mask J b x) = x := by
  ext i
  by_cases hi : i ∈ J
  · simp only [mask,if_pos hi]
  simp only [mask,if_neg hi,hx i hi]

theorem test_eq (hf : ContDiff ℝ 2 f) (hx : Fixed J c x)
    (hs : Stationary (adjust f b) K x) (hk : J ⊆ K) :
    test f J c K (mask J b x) = b := by
  ext i
  by_cases hi : i ∈ K
  · have hh := hs i hi
    rw [grad_adjust (hf.differentiable (by norm_num) x)] at hh
    rw [test,if_pos hi,mask_lift hx]
    linarith
  simp only [test,if_neg hi,mask,if_neg (mt (@hk i) hi)]

theorem test_trivial (hf : ContDiff ℝ 2 f) {u v : (I → ℝ)} (hr : Regular (test f J c K) u)
    (h : HasDerivAt (fun t : ℝ => test f J c K (u + t • v)) 0 0) : v = 0 := by
  have hd := ((test_reg hf J c K).differentiable le_rfl (u + (0:ℝ) • v)).hasFDerivAt
    |>.comp_hasDerivAt 0 (line_hasDeriv u v 0)
  have he := hd.unique h
  apply hr.injective
  simpa only [zero_smul,add_zero,map_zero] using he

theorem extra (hf : ContDiff ℝ 2 f) {u : (I → ℝ)} (hr : Regular (test f J c K) u) : K ⊆ J := by
  intro i hi
  by_contra hn
  have he (t : ℝ) : test f J c K (u + t • axis i) = test f J c K u := by
    have hh : mask J c (u + t • axis i) = mask J c u := by
      ext j
      by_cases hj : j = i
      · subst j; simp [mask,hn]
      simp [mask,axis_apply,hj]
    ext j
    by_cases hj : j = i
    · subst j; simp [test,hh,hi]
    simp [test,hh,axis_apply,hj]
  have heq := test_trivial (v := axis i) hf hr (by
    simp only [he]
    exact hasDerivAt_const _ _)
  have := congrFun heq i
  simp at this

def Nondegenerate (f : ((I → ℝ)) → ℝ) (J : Set I) (x : (I → ℝ)) :=
  ∀ v, Free J v → (∀ i ∈ J, fderiv ℝ (fun z => grad f z i) x v = 0) → v = 0

theorem nondegenerate (hf : ContDiff ℝ 2 f) (hx : Fixed J c x)
    (hr : Regular (test f J c J) (mask J b x)) : Nondegenerate (adjust f b) J x := by
  intro v hv hz
  have he (t : ℝ) : mask J c (mask J b x + t • v) = x + t • v := by
    ext i
    by_cases hi : i ∈ J
    · simp [mask,hi]
    simp [mask,hi,hv i hi,hx i hi]
  apply test_trivial hf hr
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i ∈ J
  · have hh := along x v ((grad_reg (adjust_reg hf b) i).differentiable le_rfl x)
    rw [hz i hi] at hh
    have he' (t : ℝ) : test f J c J (mask J b x + t • v) i =
        -(grad (adjust f b) (x+t • v) i) + b i := by
      rw [test,if_pos hi,he,grad_adjust (hf.differentiable (by norm_num) _)]
      ring
    simp only [he',Pi.zero_apply]
    simpa only [neg_zero] using hh.neg.add_const (b i)
  simp only [test,if_neg hi,Pi.add_apply,Pi.smul_apply,hv i hi,Pi.zero_apply,smul_zero,add_zero]
  exact hasDerivAt_const _ _

structure Good (f : ((I → ℝ)) → ℝ) (J : Set I) (c : (I → ℝ)) : Prop where
  nonsingular : ∀ x, Fixed J c x → Stationary f J x → Nondegenerate f J x
  transverse : ∀ x, Fixed J c x → Stationary f J x → ∀ i ∉ J, grad f x i ≠ 0
  isolated : ∀ x, Fixed J c x → Stationary f J x →
    ∀ᶠ y in 𝓝 x, Fixed J c y → Stationary f J y → y = x

theorem good_residual (hf : ContDiff ℝ 2 f) (J : Set I) (c : (I → ℝ)) :
    ∀ᶠ b in residual ((I → ℝ)), Good (adjust f b) J c := by
  have hr : ∀ᶠ b in residual ((I → ℝ)), ∀ K : Set I, ∀ u, test f J c K u = b →
      Regular (test f J c K) u := eventually_all.mpr fun K => regular_residual (test_reg hf J c K)
  filter_upwards [hr] with b hb
  constructor
  · intro x hx hs
    exact nondegenerate hf hx (hb J _ (test_eq hf hx hs Subset.rfl))
  · intro x hx hs i hi hn
    have hh : Stationary (adjust f b) (insert i J) x := by
      intro j hj
      rcases hj with rfl|hj
      · exact hn
      exact hs j hj
    have he := hb _ _ (test_eq hf hx hh (subset_insert _ _))
    exact hi (extra hf he (mem_insert _ _))
  intro x hx hs
  have he := test_eq hf hx hs Subset.rfl
  have hl := (hb J _ he).isolated (test_reg hf J c J)
  filter_upwards [(mask_reg J b).continuous.continuousAt.eventually hl] with y hy
  intro hy' hst
  have hi := hy ((test_eq hf hy' hst Subset.rfl).trans he.symm)
  exact (mask_lift hy' b).symm.trans ((congrArg (mask J c) hi).trans (mask_lift hx b))

end SG.Tilt
end
end

/-! ## GameTheory.Geometry.Generic -/
section
/-! Generic simultaneous tilt for a finite family of functions and
affine face restrictions. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Tilt
variable {I : Type} [Fintype I] [DecidableEq I]
  {f g : (I → ℝ) → ℝ} {c d : I → ℝ} {J K : Set I}

def branch (f : (I → ℝ) → ℝ) (J : Set I) (c b x : I → ℝ) :=
  adjust f b (mask J c x)

omit [DecidableEq I] in
theorem continuous_branch (hf : ContDiff ℝ 2 f) (J : Set I) (c : I → ℝ) :
    Continuous (fun z : (I → ℝ) × (I → ℝ) => branch f J c z.1 z.2) := by
  have hh := (mask_reg J c).continuous.comp
    (continuous_snd : Continuous (Prod.snd : (I → ℝ) × (I → ℝ) → _))
  unfold branch adjust Moment.linear
  exact (hf.continuous.comp hh).add (continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp hh))

theorem branch_grad (hf : ContDiff ℝ 2 f) {u : (I → ℝ) → I → ℝ} {b x : I → ℝ}
    (hu : DifferentiableAt ℝ u b) (he : u b = mask J b x)
    (hx : Fixed J c x) (hs : Stationary (adjust f b) J x) (i : I) :
    grad (fun a => branch f J c a (u a)) b i = x i := by
  have hd : DifferentiableAt ℝ (fun a => mask J c (u a)) b :=
    ((mask_reg J c).differentiable (by norm_num) _).comp b hu
  have h₁ : mask J c (u b) = x := he ▸ mask_lift hx _
  have h₂ : ∀ a, Fixed J c (mask J c (u a)) :=
    fun _ _ hi => if_neg hi
  exact (envelope hf hd h₂ (h₁.symm ▸ hs) i).trans (congrFun h₁ i)

def Separate (f g : (I → ℝ) → ℝ) (J K : Set I) (c d : I → ℝ) :=
  ∀ x y, Fixed J c x → Fixed K d y → Stationary f J x → Stationary g K y → f x = g y → x = y

theorem separate_residual (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (J K : Set I) (c d : I → ℝ) :
    ∀ᶠ b in residual (I → ℝ), Separate (adjust f b) (adjust g b) J K c d := by
  filter_upwards [branch_collision (test_reg hf J c J) (test_reg hg K d K)
    (branch f J c) (branch g K d) (continuous_branch hf J c) (continuous_branch hg K d)]
    with b hb
  intro x y hx hy hs ht he
  have hh : branch f J c b (mask J b x) = branch g K d b (mask K b y) := by
    simpa only [branch,mask_lift hx,mask_lift hy] using he
  obtain ⟨u,v,hu,hv,hdu,hdv,hfg⟩ := hb _ _ (test_eq hf hx hs Subset.rfl)
    (test_eq hg hy ht Subset.rfl) hh
  ext i
  rw [← branch_grad hf hdu hu hx hs i,← branch_grad hg hdv hv hy ht i]
  unfold grad
  rw [hfg.fderiv_eq]

variable {S R : Type}

structure Generic (W : S → (I → ℝ) → ℝ) (c : R → I → ℝ) : Prop where
  good : ∀ s J a, Good (W s) J (c a)
  separate : ∀ s t J K a b, Separate (W s) (W t) J K (c a) (c b)

theorem choose_tilt [Fintype S] [Fintype R] (f : S → (I → ℝ) → ℝ)
    (hf : ∀ s, ContDiff ℝ 2 (f s)) (c : R → I → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ b : I → ℝ, ‖b‖ < r ∧ Generic (fun s => adjust (f s) b) c := by
  have h₁ : ∀ᶠ b in residual (I → ℝ), ∀ s J a, Good (adjust (f s) b) J (c a) :=
    eventually_all.mpr fun s => eventually_all.mpr fun J => eventually_all.mpr fun a =>
      good_residual (hf s) J (c a)
  have h₂ : ∀ᶠ b in residual (I → ℝ), ∀ s t J K a a',
      Separate (adjust (f s) b) (adjust (f t) b) J K (c a) (c a') :=
    eventually_all.mpr fun s => eventually_all.mpr fun t => eventually_all.mpr fun J =>
      eventually_all.mpr fun K => eventually_all.mpr fun a => eventually_all.mpr fun a' =>
        separate_residual (hf s) (hf t) J K (c a) (c a')
  have hd := dense_of_mem_residual (h₁.and h₂)
  obtain ⟨b,hb,h⟩ := hd.inter_open_nonempty (Metric.ball 0 r) Metric.isOpen_ball
    ⟨_,Metric.mem_ball_self hr⟩
  exact ⟨b,by simpa only [Metric.mem_ball,dist_zero_right] using hb,⟨h.1,h.2⟩⟩

end SG.Tilt
end
end

/-! ## GameTheory.Geometry.Choice -/
section
/-! Choose the quantitative constants and a single linear coefficient
for all states. Each fixed coordinate may independently take an upper
endpoint or the lower endpoint of any state, covering all intersections. -/
noncomputable section
open Set Finset Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} [Fintype I] {η : ℝ}

theorem Smoothing.small_penalty {β : ℝ} (hb : 0 < β)
    (hβ : β * (Fintype.card I + 1 : ℝ) ≤ η^2 / 16) {b : I → ℝ} (h : ‖b‖ ≤ β)
    (x : I → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    |Moment.penalty β b x| ≤ η^2/8 := by
  have hl : |Moment.linear b x| ≤ (Fintype.card I:ℝ)*β := by
    unfold Moment.linear
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : I, β := by
        apply sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (hx i).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hx i).2).trans
          ((coordinate_norm b i).trans h)
      _ = _ := by simp
  unfold Moment.penalty
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg (half_pos hb).le (Moment.sq_nn x))]
  nlinarith [mul_le_mul_of_nonneg_left (Moment.sq_unit hx) hb.le,mul_nonneg
    (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _) hb.le]

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I] [Fintype S]
  {G : Game S A} {T : Set S}

def endpoints (G : Game S A) (η : ℝ) (a : I → Option S) (i : I) : ℝ :=
  match a i with
  | none => 7/8
  | some t => G.level t i - η/8

def Generic (G : Game S A) (T : Set S) (C : Smoothing I η) :=
  Tilt.Generic (G.W T C) (G.endpoints η)

theorem Obstruction.choose [∀ i, Nonempty (A i)] (H : G.Obstruction T η) :
    ∃ C : Smoothing I η, G.Generic T C := by
  let r := min (min (η^2/8) (η^3/4)) (η/16)
  have hp := H.pos
  have hr : 0 < r := by unfold r; positivity
  let φ : Kernel I := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let β := η^2/16 / (Fintype.card I+1:ℝ)
  have hb : 0 < β := by unfold β; positivity
  have hβ : β * (Fintype.card I + 1 : ℝ) ≤ η^2 / 16 := by
    unfold β; rw [div_mul_cancel₀ _ (by positivity)]
  let F := fun s x => φ.smooth (G.cost T η s) x + β/2 * Moment.sq x - η^2
  have hh (s) : ContDiff ℝ 2 (F s) := by
    have hsq : ContDiff ℝ 2 (Moment.sq (I := I)) :=
      ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
    exact ((φ.regular (H.continuous s)).add (contDiff_const.mul hsq)).sub contDiff_const
  obtain ⟨b,h,hh'⟩ := Tilt.choose_tilt F hh (G.endpoints η) hb
  let C : Smoothing I η := ⟨φ,β,b,hb,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _,
    Smoothing.small_penalty hb hβ h.le⟩
  refine ⟨C,?_⟩
  have he : G.W T C = fun s => Tilt.adjust (F s) b := by
    ext s x
    simp only [W,C,F,Tilt.adjust,Moment.penalty]
    ring
  rw [Generic,he]
  exact hh'

end Game
end SG
end
end

/-! ## GameTheory.Geometry.Box -/
section
/-! One-sided derivatives at box minima, the face convention and
constancy of the lower values at a common minimum. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} [Fintype I] [DecidableEq I]
  {x l u : I → ℝ} {f : (I → ℝ) → ℝ}

omit [DecidableEq I] in
theorem slope_right (x v : I → ℝ) (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun t : ℝ => t⁻¹ * (f (x + t • v) - f x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x v)) := by
  simpa only [zero_add,zero_smul,add_zero,smul_eq_mul] using
    (along x v hf).tendsto_slope_zero_right

omit [DecidableEq I] in
theorem line_tendsto (x v : I → ℝ) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
  simpa only [zero_smul,add_zero] using (line_hasDeriv x v 0).continuousAt.continuousWithinAt
    (s := Ioi (0:ℝ)) |>.tendsto

omit [DecidableEq I] in
theorem direction_min {v : I → ℝ} (hf : DifferentiableAt ℝ f x)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f x ≤ f (x + t • v)) : 0 ≤ fderiv ℝ f x v := by
  apply ge_of_tendsto (slope_right x v hf)
  filter_upwards [h,self_mem_nhdsWithin] with t ht ht'
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht')) (sub_nonneg.mpr ht)

structure Constrained (f : (I → ℝ) → ℝ) (l u x : I → ℝ) : Prop where
  plus : ∀ i, x i < u i → 0 ≤ grad f x i
  minus : ∀ i, l i < x i → grad f x i ≤ 0

theorem constrained (hf : DifferentiableAt ℝ f x) (hx : x ∈ Icc l u)
    (h : ∀ᶠ z in 𝓝 x, z ∈ Icc l u → f x ≤ f z) : Constrained f l u x := by
  constructor
  · intro i hi
    apply direction_min (v := axis i) hf
    filter_upwards [(line_tendsto x (axis i)).eventually h,
      Ioo_mem_nhdsGT (sub_pos.mpr hi)] with t ht ht'
    apply ht
    constructor
    · intro j
      by_cases he : j = i
      · subst j
        simp only [Pi.add_apply,Pi.smul_apply,axis_self,smul_eq_mul,mul_one]
        exact (hx.1 i).trans (le_add_of_nonneg_right ht'.1.le)
      simpa [axis_apply,he] using hx.1 j
    intro j
    by_cases he : j = i
    · subst j
      simp only [Pi.add_apply,Pi.smul_apply,axis_self,smul_eq_mul,mul_one]
      linarith [ht'.2]
    simpa [axis_apply,he] using hx.2 j
  intro i hi
  suffices 0 ≤ fderiv ℝ f x (-axis i) by simpa only [grad,map_neg,neg_nonneg] using this
  apply direction_min hf
  filter_upwards [(line_tendsto x (-axis i)).eventually h,
    Ioo_mem_nhdsGT (sub_pos.mpr hi)] with t ht ht'
  apply ht
  constructor
  · intro j
    by_cases he : j = i
    · subst j
      simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,axis_self,smul_eq_mul,mul_neg,mul_one]
      linarith [ht'.2]
    simpa [axis_apply,he] using hx.1 j
  intro j
  by_cases he : j = i
  · subst j
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,axis_self,smul_eq_mul,mul_neg,mul_one]
    exact (add_le_of_nonpos_right (neg_nonpos.mpr ht'.1.le)).trans (hx.2 i)
  simpa [axis_apply,he] using hx.2 j

def freeAt (l u x : I → ℝ) := {i | l i < x i ∧ x i < u i}

omit [Fintype I] in
theorem Constrained.stationary (h : Constrained f l u x) :
    Tilt.Stationary f (freeAt l u x) x :=
  fun i hi => le_antisymm (h.minus i hi.1) (h.plus i hi.2)

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [Fintype S]
  {G : Game S A} {T : Set S} {η w : ℝ} {C : Smoothing I η} {s t : S} {J : Set I}

def OnGrid (G : Game S A) (η : ℝ) (J : Set I) (x : I → ℝ) :=
  ∀ i ∉ J, x i = 7/8 ∨ ∃ t, x i = G.level t i - η/8

theorem OnGrid.exists (h : G.OnGrid η J x) :
    ∃ a, Tilt.Fixed J (G.endpoints η a) x := by
  have hh (i : I) : ∃ a : Option S, i ∉ J → x i =
      (match a with | none => 7/8 | some t => G.level t i - η/8) := by
    by_cases hi : i ∈ J
    · exact ⟨none,fun hn => (hn hi).elim⟩
    rcases h i hi with e|⟨t,ht⟩
    · exact ⟨none,fun _ => e⟩
    exact ⟨some t,fun _ => ht⟩
  choose a ha using hh
  exact ⟨a,fun i hi => ha i hi⟩

def face (G : Game S A) (s : S) (η : ℝ) (x : I → ℝ) :=
  freeAt (fun i => G.level s i - η/8) (fun _ => 7/8) x

theorem inner_grid (h : x ∈ G.innerBox s η) : G.OnGrid η (G.face s η x) x := by
  intro i hi
  rcases (show x i ≤ 7/8 from h.2 i).eq_or_lt with he|he
  · exact Or.inl he
  exact Or.inr ⟨s,((show G.level s i - η/8 ≤ x i from h.1 i).eq_of_not_lt
    fun hh => hi ⟨hh,he⟩).symm⟩

theorem Generic.transverse (h : G.Generic T C) (hg : G.OnGrid η J x)
    (hs : Tilt.Stationary (G.W T C s) J x) (i : I) (hi : i ∉ J) :
    grad (G.W T C s) x i ≠ 0 := by
  obtain ⟨a,ha⟩ := hg.exists
  exact (Tilt.Generic.good h s J a).transverse x ha hs i hi

theorem Generic.distinct {K : Set I} {y : I → ℝ}
    (h : G.Generic T C) (hx : G.OnGrid η J x) (hy : G.OnGrid η K y)
    (hs : Tilt.Stationary (G.W T C s) J x) (ht : Tilt.Stationary (G.W T C t) K y)
    (he : G.W T C s x = G.W T C t y) : x = y := by
  obtain ⟨a,ha⟩ := hx.exists
  obtain ⟨b,hb⟩ := hy.exists
  exact Tilt.Generic.separate h s t J K a b _ _ ha hb hs ht he

variable [∀ i, Nonempty (A i)]

theorem Bottom.signs (h : G.Bottom T C x w) (H : G.Obstruction T η) (hs : s ∉ T) :
    Constrained (G.W T C s) (fun i => G.level s i - η/8) (fun _ => 7/8) x :=
  constrained ((H.regular C s).differentiable (by norm_num) x) (h.member s hs)
    (Eventually.of_forall fun _ hy => (h.value s hs).trans_le (h.least s hs _ hy))

theorem Bottom.floor (h : G.Bottom T C x w) (H : G.Obstruction T η) (hg : G.Generic T C)
    (hs : s ∉ T) (ht : t ∉ T) {i : I} (hi : x i = G.level s i - η/8) :
    G.level t i = G.level s i := by
  have hh := h.signs H ht
  have hu : x i < 7/8 := by linarith [(H.bounded.level s i).2,H.pos]
  have hd := hg.transverse (inner_grid (h.member s hs)) (h.signs H hs).stationary i
    (fun h' => hi.not_gt h'.1)
  have hl : G.level t i - η/8 ≤ x i := (h.member t ht).1 i
  have he := (h.agree s hs t ht).fderiv_eq (𝕜 := ℝ)
  rcases hl.eq_or_lt with hl|hl
  · linarith
  apply (hd _).elim
  unfold grad
  rw [he]
  exact le_antisymm (hh.minus i hl) (hh.plus i hu)

end Game
end SG
end
end

/-! ## GameTheory.Local.Shift -/
section
/-! Shifting all live credits. When there is any terminal mass it alone
can fund the second-moment estimate. With zero terminal mass the full
variance is translation invariant. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
open Moment
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {T : Set S} {η : ℝ} {s t : S} {x : Profile A}
  {z : S → I → ℝ} {v : I → ℝ}

def shifted (T : Set S) (z : S → I → ℝ) (d : I → ℝ) (t : S) :=
  if t ∈ T then z t else z t + d

def energy (G : Game S A) (T : Set S) (s : S) (x : Profile A) (z : S → I → ℝ) :=
  if G.hazard T s x = 0 then variance (G.trans s x) z (G.earn s x z) else G.hazard T s x

def Room (G : Game S A) (s : S) (η : ℝ) (v : I → ℝ) :=
  ∃ y ∈ G.innerBox s η, dist v y ≤ η/4

structure Funded (G : Game S A) (T : Set S) (η : ℝ) (s : S) (x : Profile A)
    (z : S → I → ℝ) : Prop where
  final : ∀ t ∈ T, z t = G.level t
  children : ∀ t, 0 < (G.trans s x).val t → t ∉ T → G.Room t η (z t)
  parent : G.Room s η (G.earn s x z)
  test : G.Test G.level s x (G.earn s x z) η
  small : ∀ i b, 0 < (x i).val b → |G.scores s x z i b| ≤ η
  second : ∀ i, (x i).avg (fun b => (G.scores s x z i b)^2) ≤ η^6 * G.energy T s x z

theorem hazard_state : G.hazard T s x = prob (G.trans s x) (fun t => t ∈ T) :=
  G.outcome_state s x (fun t => if t ∈ T then 1 else 0)

theorem hazard_unit (G : Game S A) (T : Set S) (s : S) (x : Profile A) :
    G.hazard T s x ∈ Icc (0:ℝ) 1 := prob_unit _ _

theorem energy_nn (G : Game S A) (T : Set S) (s : S) (x : Profile A) (z : S → I → ℝ) :
    0 ≤ G.energy T s x z := by
  unfold energy
  split
  · exact variance_nn _ _ _
  exact (G.hazard_unit _ _ _).1

theorem shifted_mean (G : Game S A) (T : Set S) (s : S) (x : Profile A)
    (z : S → I → ℝ) (d : I → ℝ) :
    G.earn s x (shifted T z d) = G.earn s x z + (1 - G.hazard T s x) • d := by
  ext i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hazard_state,prob,earn,earn,
    ← (G.trans s x).const 1,← Law.sub,← Law.mul_right,← Law.add]
  apply Law.cong
  intro t _
  simp only [shifted,Law.const]
  split <;> simp

theorem energy_le (G : Game S A) (T : Set S) (s : S) (x : Profile A)
    (z : S → I → ℝ) (d : I → ℝ) :
    G.energy T s x z ≤ G.amount T s x (fun o => shifted T z d o.2) (G.earn s x (shifted T z d)) := by
  unfold energy
  split
  next he =>
    rw [shifted_mean,he,sub_zero,one_smul,amount,Moment.mass]
    change _ ≤ G.hazard T s x + _
    rw [he,zero_add,variance,variance,G.outcome_state s x
      (fun t => Moment.sq (shifted T z d t - (G.earn s x z + d)))]
    apply Law.mono_pos
    intro t ht
    rw [hazard_state] at he
    simp only [shifted,if_neg (prob_zero he ht),add_sub_add_right_eq_sub,le_refl]
  exact mass_ge _ _ _ _

theorem inner_room (hv : v ∈ G.innerBox s η) (hη : 0 ≤ η) : G.Room s η v :=
  ⟨v,hv,by rw [dist_self]; positivity⟩

variable [∀ i, Nonempty (A i)] (H : G.Obstruction T η) (C : Smoothing I η)
include H

theorem Room.shift (h : G.Room s η v) {d : I → ℝ} (hd : ‖d‖ ≤ C.φ.rOut) :
    G.Inside s η (v+d) := by
  obtain ⟨y,hy,hv⟩ := h
  apply H.core_shift hy
  have hh := dist_triangle (v+d) v y
  rw [dist_eq_norm (v+d) v,add_sub_cancel_left] at hh
  linarith [C.room,H.pos]

omit [∀ i, Nonempty (A i)] in
theorem Funded.offer (h : G.Funded T η s x z) {d : I → ℝ} (hd : ‖d‖ ≤ C.φ.rOut) :
    G.Offer T η s x (fun o => shifted T z d o.2) (G.earn s x (shifted T z d))
      (G.scores s x z) := by
  have hp := G.hazard_unit T s x
  have hi (i) := abs_le.mp ((coordinate_norm d i).trans hd)
  refine ⟨?_,?_,?_,G.scores_avg s x z,h.small,?_,?_⟩
  · intro o ho
    change o.2 ∈ T at ho
    simp only [shifted,if_pos ho,h.final _ ho]
  · intro i; exact G.outcome_state s x (fun t => shifted T z d t i)
  · intro i b _
    rw [G.outcome_state _ _ (fun t => G.level t i),shifted_mean,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    have he := (test_iff.mp h.test) i b
    change G.compare s x G.level i b ≤ _
    have hm : -(η:ℝ) ≤ (1 - G.hazard T s x)*d i := by
      nlinarith [C.room,H.pos,mul_le_mul_of_nonneg_left (hi i).1 (sub_nonneg.mpr hp.2),
        mul_nonneg hp.1 C.φ.rOut_pos.le]
    linarith
  · intro i
    exact (h.second i).trans (mul_le_mul_of_nonneg_left (G.energy_le _ _ _ _ _) (by positivity))
  intro i b _
  rw [G.outcome_state _ _ (fun t => shifted T z d t i)]
  change G.earn s (force x i b) (shifted T z d) i ≤ _ + _ *
    (G.hazard T s (force x i b) + G.hazard T s x)
  rw [shifted_mean,shifted_mean,scores,compare]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hb := (G.hazard_unit T s (force x i b)).1
  have hlo : -η^3 ≤ d i := by linarith [(hi i).1,C.score,C.φ.rOut_pos]
  have hhi : d i ≤ η^3 := by linarith [(hi i).2,C.score,C.φ.rOut_pos]
  linarith only [mul_le_mul_of_nonneg_left hlo hb,mul_le_mul_of_nonneg_left hhi hp.1]

theorem Funded.transfer (h : G.Funded T η s x z) (hs : s ∉ T) :
    G.Transfer T C s (G.earn s x z) (G.trans s x) id z := by
  apply H.transfer (v := G.earn s x z) C hs (G.trans s x) id z (fun i => rfl)
  · intro t _ ht
    rw [h.final t ht]; exact level_within H.bounded.normal t
  intro d hd
  have hh := h.offer H C hd
  have hm : G.Inside s η (G.earn s x (shifted T z d)) := by
    rw [shifted_mean]
    apply h.parent.shift H C
    have hp := G.hazard_unit T s x
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.2)]
    exact (mul_le_of_le_one_left (norm_nonneg d) (sub_le_self _ hp.1)).trans hd
  have hl := hh.cost_play hs hm (fun o ho he => by
    obtain ⟨ha,ht⟩ := G.outcome_pos.mp ho
    change o.2 ∉ T at he
    simp only [shifted,if_neg he]
    exact (h.children o.2 (G.trans_pos.mpr ⟨o.1,ha,ht⟩) he).shift H C hd)
  simp only [id_eq,← hazard_state,← G.shifted_mean]
  apply hl.trans
  rw [← G.outcome_state]
  apply Law.mono
  intro o
  simp only [keep,ended,shifted]
  split <;> simp

end SG.Game
end
end

/-! ## GameTheory.Local.Nash -/
section
/-! One-stage Nash equilibria respect the smaller boxes. Their
smoothed costs decrease strictly in the presence of terminal mass or
a nonconstant vector of destination promises. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
open Moment
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {T D : Set S} {η w : ℝ} {s t : S} {x : Profile A}
  {z : S → I → ℝ} {v : I → ℝ} {C : Smoothing I η}

structure Prices (G : Game S A) (T : Set S) (η : ℝ) (z : S → I → ℝ) : Prop where
  final : ∀ t ∈ T, z t = G.level t
  live : ∀ t ∉ T, z t ∈ G.innerBox t η

def constant (G : Game S A) (T : Set S) (v : I → ℝ) (t : S) :=
  if t ∈ T then G.level t else v

theorem Bottom.prices (h : G.Bottom T C v w) : G.Prices T η (G.constant T v) := by
  exact ⟨fun _ ht => if_pos ht,fun t ht => by simp only [constant,if_neg ht,h.member t ht]⟩

theorem Prices.floor (h : G.Prices T η z) (hη : 0 ≤ η) (t : S) (i : I) :
    G.level t i ≤ z t i + η/8 := by
  by_cases ht : t ∈ T
  · rw [h.final t ht]; linarith
  exact Obstruction.inner_floor (h.live t ht) i

theorem Prices.compare (h : G.Prices T η z) (hη : 0 ≤ η) (s : S) (x : Profile A)
    (i : I) (b : A i) : G.compare s x G.level i b ≤ G.compare s x z i b + η/8 := by
  unfold Game.compare earn
  rw [← (G.trans s (force x i b)).const (η/8),← Law.add]
  exact Law.mono _ fun t => h.floor hη t i

theorem Nash.test (h : G.Nash s x z) (hz : G.Prices T η z) (hη : 0 ≤ η) :
    G.Test G.level s x (G.earn s x z) (η/8) :=
  test_iff.mpr fun i b => (hz.compare hη s x i b).trans (add_le_add (h i b) le_rfl)

variable [∀ i, Nonempty (A i)]

theorem Prices.upper (h : G.Prices T η z) (H : G.Obstruction T η) (t : S) (i : I) :
    z t i ≤ 7/8 := by
  by_cases ht : t ∈ T
  · rw [h.final _ ht]; exact (H.inner_level t).2 i
  exact (h.live t ht).2 i

theorem Nash.inner (h : G.Nash s x z) (H : G.Obstruction T η) (hz : G.Prices T η z) :
    G.earn s x z ∈ G.innerBox s η := by
  constructor
  · intro i
    obtain ⟨b,hb⟩ := lower_level H.bounded.normal s x i
    exact sub_le_iff_le_add.mpr (hb.trans (h.test hz H.pos.le i b))
  exact fun i => Law.upper _ fun t => hz.upper H t i

theorem Nash.funded (h : G.Nash s x z) (H : G.Obstruction T η) (hz : G.Prices T η z) :
    G.Funded T η s x z := by
  have h₀ (i) (b) (hb : 0 < (x i).val b) : G.scores s x z i b = 0 :=
    sub_eq_zero.mpr (h.support i hb)
  refine ⟨hz.final,fun t _ ht => inner_room (hz.live t ht) H.pos.le,
    inner_room (h.inner H hz) H.pos.le,?_,?_,?_⟩
  · exact fun i b => (h.test hz H.pos.le i b).trans
      (add_le_add le_rfl (by linarith [H.pos]))
  · intro i b hb
    rw [h₀ i b hb,abs_zero]; exact H.pos.le
  intro i
  apply (x i).upper_pos
  intro b hb
  rw [h₀ i b hb,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (G.energy_nn _ _ _ _)

theorem Nash.transfer (h : G.Nash s x z) (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∉ T) (hz : G.Prices T η z) :
    G.Transfer T C s (G.earn s x z) (G.trans s x) id z :=
  (h.funded H hz).transfer H C hs

theorem Bottom.nash (h : G.Bottom T C v w) (H : G.Obstruction T η)
    (hs : s ∉ T) (he : G.Nash s x (G.constant T v)) :
    G.Stays Tᶜ s x ∧ G.earn s x (G.constant T v) = v := by
  have hh := he.transfer H C hs h.prices
  have hu : G.Stays Tᶜ s x := G.stays_iff.mpr fun t ht =>
    (hh.rigid H.pos h.lower (fun a _ ha => by
      simp only [id_eq] at ha ⊢
      rw [constant,if_neg ha,h.value a ha])
      (h.least s hs _ (he.inner H h.prices)) ht).1
  exact ⟨hu,hu.earn (fun t ht => if_neg ht)⟩

end SG.Game
end
end

/-! ## GameTheory.Local.Agreement -/
section
/-! Propagation of a maximum through communication arrows. -/
noncomputable section
open Set Function Filter Topology Finset Relation
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {T D : Set S} {η : ℝ} {s t : S} {x : Profile A}
  {v y : I → ℝ} {C : Smoothing I η}

def InAll (G : Game S A) (D : Set S) (η : ℝ) (v : I → ℝ) :=
  ∀ t ∈ D, v ∈ G.innerBox t η

def Agrees (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (v : I → ℝ) :=
  ∀ s ∈ D, ∀ t ∈ D, G.W T C s =ᶠ[𝓝 v] G.W T C t

def Propagates (G : Game S A) (T : Set S) (C : Smoothing I η)
    (D : Set S) (v : I → ℝ) (s t : S) :=
  ∀ᶠ y in 𝓝 v, (∀ u ∈ D, G.W T C u y ≤ G.W T C s y) → G.W T C t y = G.W T C s y

theorem propagate_avg {p : Law S} (hp : ∀ u, 0 < p.val u → u ∈ D)
    (ht : 0 < p.val t)
    (h : ∀ᶠ y in 𝓝 v, G.W T C s y ≤ p.avg fun u => G.W T C u y) :
    G.Propagates T C D v s t := by
  filter_upwards [h] with y hy
  intro hh
  exact Law.eq_upper (fun u hu => hh u (hp u hu)) hy ht

theorem propagate_agree {R : S → S → Prop}
    (hc : ∀ s ∈ D, ∀ t ∈ D, ReflTransGen R s t)
    (h : ∀ s t, R s t → G.Propagates T C D v s t) :
    G.Agrees T C D v := by
  have hh : ∀ᶠ y in 𝓝 v, ∀ s t, R s t → (∀ u ∈ D, G.W T C u y ≤ G.W T C s y) →
      G.W T C t y = G.W T C s y := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases he : R a b
    · exact (h a b he).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hr => (he hr).elim
  intro s hs t ht
  filter_upwards [hh] with y hy
  let q := fun a => G.W T C a y
  obtain ⟨u,hu,hm⟩ := exists_max_image (univ.filter fun a => a ∈ D) q
    ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have hu' := (mem_filter.mp hu).2
  have he {a : S} (ha : ReflTransGen R u a) : q a = q u := by
    induction ha with
    | refl => rfl
    | tail _ h' ih =>
      exact (hy _ _ h' (fun z hz => (hm z (mem_filter.mpr ⟨mem_univ _,hz⟩)).trans_eq
        ih.symm)).trans ih
  exact (he (hc u hu' s hs)).trans (he (hc u hu' t ht)).symm

theorem Legal.flat {d : ℝ} (h : G.Legal D G.level v d s x) (hη : 0 < η)
    (hd : ∀ i, v i+d ≤ y i+η) (hD : D ⊆ Tᶜ) (hs : s ∈ D)
    (hy : ∀ u ∈ D, G.Room u η y) :
    G.Funded T η s x (G.constant T y) := by
  have hz (t) (ht : t ∈ D) : G.constant T y t = y := if_neg (hD ht)
  have he := h.1.earn hz
  have h₀ (i) (b) (hb : 0 < (x i).val b) : G.scores s x (G.constant T y) i b = 0 := by
    rw [scores,compare,(h.1.force hb).earn hz,he,sub_self]
  refine ⟨fun _ ht => if_pos ht,?_,he.symm ▸ hy s hs,?_,?_,?_⟩
  · intro t ht _
    rw [hz t (h.1.support ht)]
    exact hy t (h.1.support ht)
  · rw [he]; exact (h.weaken hd).2
  · intro i b hb
    rw [h₀ i b hb,abs_zero]; exact hη.le
  intro i
  apply Law.upper_pos
  intro b hb
  rw [h₀ i b hb,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (energy_nn _ _ _ _ _)

variable [∀ i, Nonempty (A i)]

theorem Legal.propagates (h : G.Legal D G.level v (η/2) s x) (H : G.Obstruction T η)
    (C : Smoothing I η) (hD : D ⊆ Tᶜ) (hs : s ∈ D)
    (hv : G.InAll D η v) (ht : 0 < (G.trans s x).val t) :
    G.Propagates T C D v s t := by
  apply propagate_avg (fun _ hu => h.1.support hu) ht
  filter_upwards [Metric.ball_mem_nhds v (by linarith [H.pos] : 0 < η/4)] with y hy
  have hd := (Metric.mem_ball.mp hy).le
  have he := h.flat H.pos (y := y) (fun i => by
    linarith [(abs_le.mp ((coordinate_dist y v i).trans hd)).1,H.pos])
    hD hs (fun u hu => ⟨v,hv u hu,hd⟩)
  have hb := (he.transfer H C (hD hs)).bound
  have hz (u) (hu : u ∈ D) : G.constant T y u = y := if_neg (hD hu)
  rw [h.1.earn hz] at hb
  apply hb.trans_eq
  apply Law.cong
  intro u hu
  simp only [id_eq,hz u (h.1.support hu),charge,if_neg (hD (h.1.support hu))]

theorem Communicates.agrees (h : G.Communicates D G.level v (η/2)) (H : G.Obstruction T η)
    (C : Smoothing I η) (hD : D ⊆ Tᶜ) (hv : G.InAll D η v) : G.Agrees T C D v := by
  apply propagate_agree h
  rintro s t ⟨hs,x,hx,ht⟩
  exact hx.propagates H C hD hs hv ht

end SG.Game
end
end

/-! ## GameTheory.Local.Classes -/
section
/-! Maximal classes for communication at a constant vector of
punishment levels. Classes are defined before any profile selection. -/
noncomputable section
open Set Function Filter Topology Relation
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {T B D : Set S} {s t u : S}
  {v : I → ℝ} {η e : ℝ}

structure ClassSet (G : Game S A) (T B : Set S) : Prop where
  nonempty : B.Nonempty
  live : B ⊆ Tᶜ
  equal : ∀ s ∈ B, ∀ t ∈ B, G.level s = G.level t
  comm : ∀ s ∈ B, ∀ e, 0 < e → G.Communicates B G.level (G.level s) e

def cluster (G : Game S A) (T : Set S) (s : S) :=
  {t | ∃ B, G.ClassSet T B ∧ s ∈ B ∧ t ∈ B}

theorem ClassSet.single (G : Game S A) (hs : s ∉ T) : G.ClassSet T {s} := by
  refine ⟨singleton_nonempty s,singleton_subset_iff.mpr hs,?_,?_⟩
  · rintro _ rfl _ rfl; rfl
  rintro _ _ _ _ _ rfl _ rfl
  exact .refl

theorem ClassSet.sub (h : G.ClassSet T B) (hs : s ∈ B) : B ⊆ G.cluster T s :=
  fun _ ht => ⟨B,h,hs,ht⟩

theorem self_cluster (G : Game S A) (hs : s ∉ T) : s ∈ G.cluster T s :=
  (ClassSet.single G hs).sub (mem_singleton _) (mem_singleton _)

theorem cluster_level (ht : t ∈ G.cluster T s) : G.level t = G.level s := by
  obtain ⟨_,h,h₁,h₂⟩ := ht
  exact h.equal _ h₂ _ h₁

theorem cluster_live (G : Game S A) (T : Set S) (s : S) : G.cluster T s ⊆ Tᶜ := by
  rintro t ⟨_,h,_,ht⟩
  exact h.live ht

theorem class_path (h : G.ClassSet T B) (hd : B ⊆ D) (hs : s ∈ B) (ht : t ∈ B)
    (he : 0 < e) (hv : G.level s = v) :
    ReflTransGen (G.Arrow D G.level v e) s t := by
  subst v
  apply ReflTransGen.mono _ (h.comm s hs e he s hs t ht)
  rintro u z ⟨hu,x,hx,hz⟩
  exact ⟨hd hu,x,⟨hx.1.mono hd,hx.2⟩,hz⟩

theorem cluster_class (G : Game S A) (hs : s ∉ T) : G.ClassSet T (G.cluster T s) := by
  refine ⟨⟨s,G.self_cluster hs⟩,G.cluster_live _ _,
    fun _ ha _ hb => (cluster_level ha).trans (cluster_level hb).symm,?_⟩
  intro a ha e he u hu t ht
  rw [cluster_level ha]
  obtain ⟨B,hb,hsb,hu⟩ := hu
  obtain ⟨D,hd,hsd,ht⟩ := ht
  exact (class_path hb (hb.sub hsb) hu hsb he (hb.equal _ hu _ hsb)).trans
    (class_path hd (hd.sub hsd) hsd ht he rfl)

theorem cluster_eq (ht : t ∈ G.cluster T s) : G.cluster T t = G.cluster T s := by
  have hs : s ∉ T := by
    obtain ⟨_,h,h',_⟩ := ht
    exact h.live h'
  have hc := G.cluster_class hs
  have hd := hc.sub ht
  exact Subset.antisymm ((G.cluster_class (hc.live ht)).sub (hd (G.self_cluster hs))) hd

theorem ClassSet.same_box (h : G.ClassSet T B) (hs : s ∈ B) (ht : t ∈ B) :
    G.innerBox s η = G.innerBox t η := by rw [innerBox,innerBox,h.equal _ hs _ ht]

theorem ClassSet.in_all (h : G.ClassSet T B) (hs : s ∈ B) (hv : v ∈ G.innerBox s η) :
    G.InAll B η v := fun _ ht => (h.same_box hs ht).symm ▸ hv

theorem ClassSet.agrees [∀ i, Nonempty (A i)] (h : G.ClassSet T B)
    (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∈ B) (hv : v ∈ G.innerBox s η) : G.Agrees T C B v := by
  have hh : G.Communicates B G.level v (η/2) :=
    (h.comm s hs _ (by linarith [H.pos] : 0 < η/8)).weaken fun i =>
      by linarith [Obstruction.inner_floor hv i,H.pos]
  exact hh.agrees H C h.live (h.in_all hs hv)

end SG.Game
end
end

/-! ## GameTheory.Local.Substitute -/
section
/-! Independent, small substitutions. A function with constant
expectation on every proper substitution has a single surviving
nonconstant term. This is the exact probability identity behind the
local exit calculation. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] {J K : Finset I} {i : I} {r : ℝ}

def replaceAt (x : Profile A) (a : Joint A) (J : Finset I) : Profile A :=
  fun i => if i ∈ J then Law.dirac (a i) else x i

def pulse (x : Profile A) (a : Joint A) (J : Finset I) (r : ℝ) : Profile A :=
  fun i => if i ∈ J then if h : r ∈ Icc (0:ℝ) 1 then (x i).mix (Law.dirac (a i)) r h
      else x i else x i

variable (x : Profile A) (a : Joint A)

omit [Fintype I] in
@[simp] theorem replace_empty : replaceAt x a ∅ = x := by ext i; simp [replaceAt]
omit [Fintype I] in
@[simp] theorem pulse_empty (r : ℝ) : pulse x a ∅ r = x := by ext i; simp [pulse]
omit [Fintype I] in
theorem replace_single (i : I) : replaceAt x a {i} = force x i (a i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceAt,force]
  simp [force,replaceAt,hj,update_of_ne]

omit [Fintype I] in
theorem replace_insert (i : I) (J : Finset I) :
    replaceAt x a (insert i J) = replaceAt (force x i (a i)) a J := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceAt,force]
  simp [replaceAt,force,hj,update_of_ne]

omit [Fintype I] in
theorem pulse_insert (i : I) (J : Finset I) (hr : r ∈ Icc (0:ℝ) 1) :
    pulse x a (insert i J) r =
      update (pulse x a J r) i ((x i).mix (Law.dirac (a i)) r hr) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [pulse,hr]
  simp [pulse,hj,update_of_ne]

omit [Fintype I] in
theorem force_pulse (hi : i ∉ J) (r : ℝ) :
    force (pulse x a J r) i (a i) = pulse (force x i (a i)) a J r := by
  funext j
  by_cases hj : j = i
  · subst j; simp [pulse,hi,force]
  simp [pulse,force,hj,update_of_ne]

omit [Fintype I] in
theorem pulse_zero (J : Finset I) :
    Tendsto (pulse x a J) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro b
  by_cases hi : i ∈ J
  · have ht : Tendsto (fun r : ℝ => (1-r)*(x i).val b + r*(Law.dirac (a i)).val b)
        (𝓝[>] 0) (𝓝 ((x i).val b)) := by
      simpa only [sub_zero,one_mul,zero_mul,add_zero] using
        (((tendsto_const_nhds (x := (1:ℝ))).sub h).mul_const ((x i).val b)).add
          (h.mul_const ((Law.dirac (a i)).val b))
    apply ht.congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    simp only [pulse,if_pos hi,dif_pos (Ioc_subset_Icc_self hr),Law.mix]
  simp only [pulse,if_neg hi]
  exact tendsto_const_nhds

omit [Fintype I] in
theorem pulse_pos {b : A i} (h : 0 < (pulse x a J r i).val b) :
    0 < (x i).val b ∨ i ∈ J ∧ b = a i := by
  by_cases hi : i ∈ J
  · by_cases hb : b = a i
    · exact Or.inr ⟨hi,hb⟩
    left
    by_cases hr : r ∈ Icc (0:ℝ) 1
    · simp only [pulse,if_pos hi,dif_pos hr,Law.mix,Law.dirac_ne hb,mul_zero,add_zero] at h
      exact pos_of_mul_pos_right h (sub_nonneg.mpr hr.2)
    simpa only [pulse,if_pos hi,dif_neg hr] using h
  exact Or.inl (by simpa only [pulse,if_neg hi] using h)

theorem pulse_avg (J : Finset I) (hr : r ∈ Icc (0:ℝ) 1) (f : Joint A → ℝ) (c : ℝ)
    (hh : ∀ K, K ⊂ J → (joint (replaceAt x a K)).avg f = c) :
    (joint (pulse x a J r)).avg f = c + r^J.card * ((joint (replaceAt x a J)).avg f - c) := by
  induction J using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i J hi ih =>
    have h₁ : (joint (pulse x a J r)).avg f = c := by
      rw [ih x (fun K hK => hh K (hK.trans (ssubset_insert hi))),
        hh J (ssubset_insert hi),sub_self,mul_zero,add_zero]
    have h₂ := ih (force x i (a i)) (fun K hK => by
      rw [← replace_insert]
      apply hh
      refine ⟨Finset.insert_subset_insert i hK.1,fun h => hK.2 ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hj)) with rfl|hj'
      · exact (hi hj).elim
      exact hj')
    have he : update (pulse x a J r) i (x i) = pulse x a J r := by
      conv_lhs => arg 3; rw [show x i = pulse x a J r i from (if_neg hi).symm]
      exact update_eq_self _ _
    rw [pulse_insert x a i J hr,joint_mix,he,h₁]
    change (1-r)*c + r * (joint (force (pulse x a J r) i (a i))).avg f = _
    rw [force_pulse x a hi,h₂,replace_insert,card_insert_of_not_mem hi,pow_succ]
    ring

end SG
end
end

/-! ## GameTheory.Local.Departure -/
section
/-! Conditional departure laws, including exact identities under a
minimal simultaneous substitution. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} [Fintype S] {p q : Law S} {D : Set S} {h : ℝ}

namespace Law
def rate (p : Law S) (D : Set S) := p.avg (fun t => if t ∉ D then 1 else 0)
def vector (p : Law S) (z : S → I → ℝ) (i : I) := p.avg (fun t => z t i)

theorem rate_unit (p : Law S) (D : Set S) : p.rate D ∈ Icc (0:ℝ) 1 :=
  p.range fun _ => by split <;> simp

theorem rate_pos : 0 < p.rate D ↔ ∃ t, 0 < p.val t ∧ t ∉ D := by
  rw [rate,Law.positive_avg (by intro t; split <;> simp)]
  apply exists_congr
  intro t
  by_cases ht : t ∈ D <;> simp [ht]

def outside (p : Law S) (D : Set S) : Law S :=
  if h : 0 < p.rate D then
    ⟨fun t => (if t ∉ D then p.val t else 0) / p.rate D,
      fun t => div_nonneg (by split; exact p.nn t; exact le_rfl) h.le,by
        simp only [div_eq_mul_inv,← sum_mul]
        have he : (∑ t, if t ∉ D then p.val t else 0) = p.rate D := by
          simp only [rate,avg,mul_ite,mul_one,mul_zero]
        rw [he,mul_inv_cancel₀ h.ne']⟩
  else p

structure Depart (p : Law S) (D : Set S) (h : ℝ) (q : Law S) : Prop where
  pos : 0 < h
  out : ∀ t, 0 < q.val t → t ∉ D
  split : ∀ (f : S → ℝ) c, (∀ t ∈ D, f t = c) → p.avg f = c + h * (q.avg f - c)

theorem depart (hp : 0 < p.rate D) : p.Depart D (p.rate D) (p.outside D) := by
  refine ⟨hp,?_,?_⟩
  · intro t ht hi
    simp [outside,hp,hi] at ht
  intro f c hc
  rw [← sub_eq_iff_eq_add',← p.const c,← Law.sub]
  simp only [Law.const]
  rw [← (p.outside D).const c,← Law.sub]
  simp only [Law.const]
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases ht : t ∈ D
  · simp only [hc t ht,sub_self,mul_zero]
  simp only [outside,dif_pos hp,if_pos ht]
  field_simp

theorem Depart.val (hp : p.Depart D h q) {t : S} (ht : t ∉ D) :
    p.val t = h * q.val t := by
  have he := hp.split (fun u => if u = t then 1 else 0) 0
    (fun u hu => if_neg (fun he : u = t => ht (he ▸ hu)))
  simpa [avg] using he

theorem Depart.rate_eq (hp : p.Depart D h q) : p.rate D = h := by
  have hh : q.rate D = 1 := by
    rw [rate,← q.const 1]
    exact q.cong fun t ht => by simp only [if_pos (hp.out _ ht),Law.const]
  have he := hp.split (fun t => if t ∉ D then 1 else 0) 0
    (fun _ ht => if_neg (not_not.mpr ht))
  change p.rate D = 0 + h * (q.rate D - 0) at he
  simpa only [hh,sub_zero,mul_one,zero_add] using he

theorem Depart.mean (hp : p.Depart D h q) {z : S → I → ℝ} {v : I → ℝ}
    (hz : ∀ t ∈ D, z t = v) :
    p.vector z = v + h • (q.vector z - v) := by
  ext i
  exact hp.split (fun t => z t i) (v i) (fun t ht => congrFun (hz t ht) i)

theorem Depart.pull (hp : p.Depart D h q) {t : S} (ht : t ∉ D) (ha : 0 < p.val t) :
    0 < q.val t := pos_of_mul_pos_right ((hp.val ht) ▸ ha) hp.pos.le

theorem Depart.push (hp : p.Depart D h q) {t : S} (ht : 0 < q.val t) : 0 < p.val t := by
  rw [hp.val (hp.out _ ht)]
  exact mul_pos hp.pos ht

end Law

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {G : Game S A} {s : S} {x : Profile A} {a : Joint A} {J : Finset I} {r : ℝ}

def leave (G : Game S A) (D : Set S) (s : S) (x : Profile A) := (G.trans s x).rate D

theorem leave_pos : 0 < G.leave D s x ↔ ¬ G.Stays D s x := by
  rw [leave,Law.rate_pos,G.stays_iff]; push_neg; rfl

theorem leave_zero : G.leave D s x = 0 ↔ G.Stays D s x := by
  rw [← not_iff_not,← leave_pos]
  exact ne_iff_lt_or_gt.trans (or_iff_right (G.trans s x |>.rate_unit D).1.not_lt)

theorem Stays.avg (h : G.Stays D s x) {f : S → ℝ} {c : ℝ} (hz : ∀ t ∈ D, f t = c) :
    (G.trans s x).avg f = c :=
  (Law.cong _ (g := fun _ => c) (fun t ht => hz t (h.support ht))).trans (Law.const _ _)

structure Exit (G : Game S A) (D : Set S) (s : S) (x : Profile A) (J : Finset I)
    (a : Joint A) : Prop where
  nonempty : J.Nonempty
  leaves : ¬ G.Stays D s (replaceAt x a J)
  minimal : ∀ K, K ⊂ J → G.Stays D s (replaceAt x a K)

theorem Exit.stays (e : G.Exit D s x J a) : G.Stays D s x := by
  simpa only [replace_empty] using e.minimal ∅ (empty_ssubset.mpr e.nonempty)

theorem Exit.pulse (e : G.Exit D s x J a)
    (hp : (G.trans s (replaceAt x a J)).Depart D h q) (hr : r ∈ Ioc (0:ℝ) 1) :
    (G.trans s (SG.pulse x a J r)).Depart D (r^J.card * h) q := by
  refine ⟨mul_pos (pow_pos hr.1 _) hp.pos,hp.out,?_⟩
  intro f c hf
  rw [trans_avg,pulse_avg x a J (Ioc_subset_Icc_self hr) _ c]
  · rw [← trans_avg,hp.split f c hf]
    ring
  intro K hk
  rw [← trans_avg]
  exact (e.minimal K hk).avg hf

theorem Exit.departs (e : G.Exit D s x J a) :
    (G.trans s (replaceAt x a J)).Depart D (G.leave D s (replaceAt x a J))
      ((G.trans s (replaceAt x a J)).outside D) := Law.depart (leave_pos.mpr e.leaves)

theorem Exit.tends (e : G.Exit D s x J a) (hhp : 0 < h) :
    Tendsto (fun r : ℝ => r^J.card*h) (𝓝[>] 0) (𝓝[>] 0) := by
  have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [zero_pow (card_pos.mpr e.nonempty).ne',zero_mul] using
      (hh.pow J.card).mul_const h
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_pos (pow_pos (show 0 < r from hr) _) hhp

end Game
end SG
end
end

/-! ## GameTheory.Local.Score -/
section
/-! Bounds for the second moments at small independent substitutions.
Use E[Z²] ≤ max |Z| E[|Z|] and a bound on E[|Z|] by twice the
departure probability. This handles all substitution sizes at once. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} [Fintype S] {p : Law S} {D : Set S}

theorem Law.abs_center_le {f : S → ℝ} {v : ℝ} (hf : ∀ t, f t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hd : ∀ t ∈ D, f t = v) :
    |p.avg f - v| ≤ p.rate D := by
  rw [← p.const v,← Law.sub,_root_.abs_le,Law.rate]
  constructor
  · rw [← neg_one_mul,← Law.mul]
    apply p.mono
    intro t
    by_cases ht : t ∈ D
    · simp [ht,hd t ht]
    simp only [if_pos ht]
    linarith [(hf t).1,hv.2]
  apply p.mono
  intro t
  by_cases ht : t ∈ D
  · simp [ht,hd t ht]
  simp only [if_pos ht]
  linarith [(hf t).2,hv.1]

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {G : Game S A} {T : Set S} {s : S} {x : Profile A}
  {a : Joint A} {J : Finset I} {z : S → I → ℝ} {v : I → ℝ} {ε η : ℝ}

theorem score_second (G : Game S A) (s : S) (x : Profile A)
    (hd : ∀ t ∈ D, z t = v) (hz : ∀ t i, z t i ∈ Icc (0:ℝ) 1)
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) (he : 0 ≤ ε) (i : I)
    (hs : ∀ b, 0 < (x i).val b → |G.scores s x z i b| ≤ ε) :
    (x i).avg (fun b => (G.scores s x z i b)^2) ≤ 2*ε*G.leave D s x := by
  have hl (y : Profile A) : |G.earn s y z i - v i| ≤ G.leave D s y :=
    Law.abs_center_le (fun t => hz t i) (hv i) (fun t ht => congrFun (hd t ht) i)
  calc
    _ ≤ (x i).avg (fun b => ε*(G.leave D s (force x i b) + G.leave D s x)) := by
      apply Law.mono_pos
      intro b hb
      have hh : |G.scores s x z i b| ≤ G.leave D s (force x i b) + G.leave D s x := by
        rw [scores,compare]
        exact (abs_sub_le _ (v i) _).trans (add_le_add (hl _)
          ((abs_sub_comm _ _).trans_le (hl _)))
      rw [← sq_abs, sq (|G.scores s x z i b|)]
      exact mul_le_mul (hs _ hb) hh (abs_nonneg _) he
    _ = _ := by
      rw [Law.mul,Law.add,Law.const]
      unfold leave Law.rate
      rw [← trans_expand]
      ring

theorem score_zero {x : Profile A} (he : ∀ t, 0 < (G.trans s x).val t → z t = v)
    (i : I) {b : A i} (hb : 0 < (x i).val b) : G.scores s x z i b = 0 := by
  have hh (y : Profile A) (hy : ∀ t, 0 < (G.trans s y).val t → z t = v) :
      G.earn s y z i = v i := (Law.cong _ (g := fun _ => v i)
        (fun t ht => congrFun (hy _ ht) i)).trans (Law.const _ _)
  rw [scores,compare,hh x he,hh _ (fun t ht => he t (G.trans_force hb ht)),sub_self]

def Matches (G : Game S A) (s : S) (x : Profile A) (J : Finset I) (a : Joint A)
    (z : S → I → ℝ) (v : I → ℝ) :=
  ∀ i ∈ J, G.compare s x z i (a i) = v i

theorem Exit.small_scores (e : G.Exit D s x J a) (hd : ∀ t ∈ D, z t = v)
    (hm : G.Matches s x J a z v) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i b, 0 < (SG.pulse x a J r i).val b →
      |G.scores s (SG.pulse x a J r) z i b| ≤ ε := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  by_cases hh : 0 < (x i).val b ∨ i ∈ J ∧ b = a i
  · have ho : G.compare s x z i b = v i := by
      rcases hh with h|⟨h,rfl⟩
      · exact congrFun ((e.stays.force h).earn hd) i
      exact hm i h
    have hl := ((G.compare_limit s (pulse_zero x a J) (tendsto_const_nhds (x := z)) i b).sub
      (tendsto_pi_nhds.mp (G.earn_limit s (pulse_zero x a J) (tendsto_const_nhds (x := z))) i)).abs
    rw [ho,e.stays.earn hd,sub_self,abs_zero] at hl
    exact (hl.eventually (ge_mem_nhds he)).mono fun _ h _ => h
  exact Eventually.of_forall fun _ h => (hh (pulse_pos x a h)).elim

theorem Exit.test_near (e : G.Exit D s x J a) (hd : ∀ t ∈ D, z t = v)
    (ht : G.Test G.level s x v (η/2)) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), G.Test G.level s (SG.pulse x a J r)
      (G.earn s (SG.pulse x a J r) z) η := by
  simp only [test_iff]
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  have hh := tendsto_pi_nhds.mp (G.earn_limit s (pulse_zero x a J) (tendsto_const_nhds (x := z))) i
  rw [e.stays.earn hd] at hh
  exact (G.compare_limit s (pulse_zero x a J) (tendsto_const_nhds (x := G.level)) i b
    |>.eventually_lt (hh.add_const η) (by linarith [(test_iff.mp ht) i b])).mono
    (fun _ he => he.le)

end Game
end SG
end
end

/-! ## GameTheory.Local.Finance -/
section
/-! Funding the score test at a minimal exit. The conditional law
of the exit is fixed as its probability tends to zero. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
open Moment
variable {I S : Type} [Fintype S] [Fintype I] {p q : Law S} {D T : Set S} {h : ℝ}
    {z : S → I → ℝ} {v : I → ℝ}

theorem Law.Depart.variance (hp : p.Depart D h q) (hd : ∀ t ∈ D, z t = v) (u : I → ℝ) :
    h * Moment.variance q z u ≤ Moment.variance p z u := by
  unfold Moment.variance
  rw [hp.split _ (Moment.sq (v-u)) (by intro t ht; rw [hd t ht])]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hp.rate_eq ▸ (p.rate_unit D).2)) (sq_nn (v-u))]

theorem Law.Depart.term (hp : p.Depart D h q) (hd : D ⊆ Tᶜ) :
    prob p (fun t => t ∈ T) = h * prob q (fun t => t ∈ T) := by
  unfold prob
  rw [hp.split _ 0 (fun t ht => if_neg (hd ht)),zero_add,sub_zero]

theorem variance_zero (h : Moment.variance q z v = 0) (t : S) (ht : 0 < q.val t) :
    z t = v := by
  apply sq_zero
  by_contra! he
  exact h.not_gt (q.pos_term (f := fun u => Moment.sq (z u - v)) (fun _ => sq_nn _) ht he)

theorem continuous_variance (q : Law S) (z : S → I → ℝ) :
    Continuous (Moment.variance q z) := by
  unfold Moment.variance Law.avg Moment.sq
  fun_prop

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
  {G : Game S A} {s : S} {x : Profile A} {a : Joint A} {J : Finset I} {η : ℝ}

theorem Exit.energy (e : G.Exit D s x J a) (hp : (G.trans s (replaceAt x a J)).Depart D h q)
    (hD : D ⊆ Tᶜ) (hd : ∀ t ∈ D, z t = v) (hv : 0 < variance q z v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      G.leave D s (SG.pulse x a J r)*c ≤ G.energy T s (SG.pulse x a J r) z := by
  rcases (prob_unit q (fun t => t ∈ T)).1.eq_or_lt with he|he
  · refine ⟨_,half_pos hv,?_⟩
    have hl := G.earn_limit s (pulse_zero x a J) (tendsto_const_nhds (x := z))
    rw [e.stays.earn hd] at hl
    have hh := (continuous_variance q z).continuousAt.tendsto.comp hl
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hh.eventually (le_mem_nhds (half_lt_self hv))]
      with r hr hu
    have hm := e.pulse hp hr
    rw [leave,hm.rate_eq,Game.energy,hazard_state,hm.term hD,← he,mul_zero,if_pos rfl]
    exact (mul_le_mul_of_nonneg_left hu hm.pos.le).trans (hm.variance hd _)
  refine ⟨_,he,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have hm := e.pulse hp hr
  rw [leave,hm.rate_eq,Game.energy,hazard_state,hm.term hD,if_neg (mul_pos hm.pos he).ne']

theorem Exit.second (e : G.Exit D s x J a) (hp : (G.trans s (replaceAt x a J)).Depart D h q)
    (hD : D ⊆ Tᶜ) (hd : ∀ t ∈ D, z t = v) (hz : ∀ t i, z t i ∈ Icc (0:ℝ) 1)
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) (hm : G.Matches s x J a z v) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i,
      (SG.pulse x a J r i).avg (fun b => (G.scores s (SG.pulse x a J r) z i b)^2) ≤
        η^6 * G.energy T s (SG.pulse x a J r) z := by
  rcases (variance_nn q z v).eq_or_lt with hh|hh
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    have he (t) (ht : 0 < (G.trans s (SG.pulse x a J r)).val t) : z t = v := by
      by_cases hd' : t ∈ D
      · exact hd t hd'
      exact variance_zero hh.symm t ((e.pulse hp hr).pull hd' ht)
    intro i
    apply Law.upper_pos
    intro b hb
    rw [score_zero he i hb,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (energy_nn _ _ _ _ _)
  obtain ⟨c,hc,hl⟩ := e.energy hp hD hd hh
  filter_upwards [hl,e.small_scores hd hm (by positivity : 0 < η^6*c/2)] with r hr hs
  intro i
  apply (G.score_second s _ hd hz hv (by positivity) i (hs i)).trans
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ η^6)]

theorem Exit.funded (e : G.Exit D s x J a) (hη : 0 < η) (hD : D ⊆ Tᶜ)
    (hd : ∀ t ∈ D, z t = v) (hz : ∀ t i, z t i ∈ Icc (0:ℝ) 1)
    (hf : ∀ t ∈ T, z t = G.level t) (hc : ∀ t ∉ T, G.Room t η (z t))
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hu : ∀ᶠ u in 𝓝 v, G.Room s η u)
    (ht : G.Test G.level s x v (η/2)) (hm : G.Matches s x J a z v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), G.Funded T η s (SG.pulse x a J r) z := by
  have hl := G.earn_limit s (pulse_zero x a J) (tendsto_const_nhds (x := z))
  rw [e.stays.earn hd] at hl
  filter_upwards [hl.eventually hu,e.test_near hd ht hη,e.small_scores hd hm hη,
    e.second e.departs hD hd hz hv hm hη] with r hr h₁ h₂ h₃
  exact ⟨hf,fun t _ hn => hc t hn,hr,h₁,h₂,h₃⟩

end Game
end SG
end
end

/-! ## GameTheory.Local.Direction -/
section
/-! The exit direction inequality and its specialization to transitions
of marked classes. A single inequality retains both the variation penalty
and the strict terminal deduction. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Game
open Moment
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {D T : Set S} {s : S} {x : Profile A} {a : Joint A}
  {J : Finset I} {η h : ℝ} {C : Smoothing I η} {p q : Law S} {v y : I → ℝ}
  {z : S → I → ℝ}

theorem Transfer.depart (ht : G.Transfer T C s y p id z) (hp : p.Depart D h q)
    (hD : D ⊆ Tᶜ) (hd : ∀ t ∈ D, z t = v) (hw : ∀ t ∈ D, G.W T C t v = G.W T C s v) :
    h⁻¹ * (G.W T C s y - G.W T C s v) ≤
      q.avg (fun t => G.charge T C t (z t) - C.β/2 * Moment.sq (z t - y)) - G.W T C s v := by
  let f := fun t => G.charge T C t (z t) - C.β/2 * Moment.sq (z t - y)
  have he (t) (ht : t ∈ D) : f t = G.W T C s v - C.β/2*Moment.sq (v-y) := by
    simp only [f,charge,if_neg (hD ht),hd t ht,hw t ht]
  have h₁ : h ≤ 1 := hp.rate_eq ▸ (p.rate_unit D).2
  change G.W T C s y ≤ p.avg f at ht
  rw [hp.split _ _ he] at ht
  change _ ≤ q.avg f - _
  rw [inv_mul_le_iff₀ hp.pos]
  linarith only [ht,mul_nonneg (sub_nonneg.mpr h₁)
    (mul_nonneg (half_pos C.pos).le (sq_nn (v-y)))]

def Direction (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (v : I → ℝ)
    (q : Law S) (z : S → I → ℝ) :=
  fderiv ℝ (G.W T C s) v (q.vector z - v) ≤
    q.avg (fun t => G.charge T C t (z t) - C.β/2 * Moment.sq (z t - v)) - G.W T C s v

theorem Direction.transfer (h : G.Direction T C s v q z) (he : q.vector z = v) :
    G.Transfer T C s v q id z := by
  unfold Direction at h
  rw [he,sub_self,map_zero,sub_nonneg] at h
  exact h

theorem Direction.strict (h : G.Direction T C s v q z) (hη : 0 < η)
    (hw : -(η^2/8) ≤ G.W T C s v)
    (hu : ∀ t, 0 < q.val t → t ∉ T → G.W T C t (z t) ≤ G.W T C s v)
    (hne : ¬ ∀ t, 0 < q.val t → t ∉ T ∧ z t = v ∧ G.W T C t (z t) = G.W T C s v) :
    fderiv ℝ (G.W T C s) v (q.vector z - v) < 0 := by
  by_contra! hn
  have he : G.Transfer T C s v q id z := sub_nonneg.mp (hn.trans h)
  exact hne fun t ht => he.rigid hη hw hu le_rfl ht

theorem Direction.terminal (h : G.Direction T C s v q z)
    (hq : ∀ t, 0 < q.val t → t ∈ T) :
    fderiv ℝ (G.W T C s) v (q.vector z - v) ≤ -(η^2/2) - G.W T C s v := by
  apply LE.le.trans h
  apply sub_le_sub _ le_rfl
  apply Law.upper_pos
  intro t ht
  rw [charge,if_pos (hq t ht)]
  exact sub_le_self _ (mul_nonneg (half_pos C.pos).le (sq_nn _))

variable [∀ i, Nonempty (A i)]

theorem Exit.direction (e : G.Exit D s x J a)
    (hp : (G.trans s (replaceAt x a J)).Depart D h q)
    (H : G.Obstruction T η) (C : Smoothing I η) (hD : D ⊆ Tᶜ) (hs : s ∈ D)
    (hd : ∀ t ∈ D, z t = v) (hz : ∀ t i, z t i ∈ Icc (0:ℝ) 1)
    (hf : ∀ t ∈ T, z t = G.level t) (hc : ∀ t ∉ T, G.Room t η (z t))
    (hv : ∀ᶠ u in 𝓝 v, G.Room s η u)
    (ht : G.Test G.level s x v (η/2)) (hm : G.Matches s x J a z v)
    (hw : ∀ t ∈ D, G.W T C t v = G.W T C s v) :
    G.Direction T C s v q z := by
  have hu : ∀ i, v i ∈ Icc (0:ℝ) 1 := hd s hs ▸ hz s
  have hn := e.funded H.pos hD hd hz hf hc hu hv ht hm
  have hl := e.tends hp.pos
  have h₁ := (slope_right v (q.vector z - v)
    ((H.regular C s).differentiable (by norm_num) v)).comp hl
  let Y := fun r : ℝ => v + (r^J.card*h) • (q.vector z - v)
  have hy : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 v) := (line_tendsto v (q.vector z - v)).comp hl
  let R := fun u => q.avg (fun t => G.charge T C t (z t) - C.β/2 * Moment.sq (z t - u))
  have hr : Continuous R := by
    unfold R Law.avg Moment.sq
    fun_prop
  have h₂ := (hr.continuousAt.tendsto.comp hy).sub_const (G.W T C s v)
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [hn,Ioc_mem_nhdsGT zero_lt_one] with r hfr hpr
  have hh := e.pulse hp hpr
  have he : G.earn s (SG.pulse x a J r) z = Y r := hh.mean hd
  have ha := (hfr.transfer H C (hD hs)).depart hh hD hd hw
  rw [he] at ha
  exact ha

theorem Exit.at_inner (e : G.Exit D s x J a)
    (hp : (G.trans s (replaceAt x a J)).Depart D h q)
    (H : G.Obstruction T η) (C : Smoothing I η) (hD : D ⊆ Tᶜ) (hs : s ∈ D)
    (hd : ∀ t ∈ D, z t = v) (hz : G.Prices T η z)
    (ht : G.Test G.level s x v (η/2)) (hm : G.Matches s x J a z v)
    (hw : ∀ t ∈ D, G.W T C t v = G.W T C s v) :
    G.Direction T C s v q z := by
  apply e.direction hp H C hD hs hd _ hz.final (fun t hn =>
    inner_room (hz.live t hn) H.pos.le) _ ht hm hw
  · intro t
    by_cases h : t ∈ T
    · rw [hz.final t h]; exact level_within H.bounded.normal _
    exact (H.core_inside (hz.live t h)).2
  have hy : v ∈ G.innerBox s η := hd s hs ▸ hz.live s (hD hs)
  filter_upwards [Metric.ball_mem_nhds v (by linarith [H.pos] : 0 < η/4)] with u hu
  exact ⟨v,hy,(Metric.mem_ball.mp hu).le⟩

end SG.Game
end
end

/-! ## GameTheory.Local.Mark -/
section
/-! A marked transition replaces the local game by a fixed law on
departures. The law itself is obtained from a unilateral substitution. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} [Fintype S] {p q : Law S} {D B T : Set S}
  {h : ℝ} {z : S → I → ℝ} {v : I → ℝ}

def fill (D : Set S) (v : I → ℝ) (z : S → I → ℝ) (t : S) :=
  if t ∈ D then v else z t

omit [Fintype S] in
theorem fill_in {t : S} (ht : t ∈ D) : fill D v z t = v := if_pos ht
omit [Fintype S] in
theorem fill_out {t : S} (ht : t ∉ D) : fill D v z t = z t := if_neg ht

theorem Law.vector_fill (hq : ∀ t, 0 < q.val t → t ∉ D) (v : I → ℝ) (z : S → I → ℝ) :
    q.vector (fill D v z) = q.vector z :=
  funext fun _ => q.cong (fun t ht => congrFun (fill_out (hq t ht)) _)

theorem Law.Depart.earn (hp : p.Depart D h q) (v : I → ℝ) (z : S → I → ℝ) :
    p.vector (fill D v z) = v + h • (q.vector z - v) := by
  rw [hp.mean (v := v) (fun _ ht => fill_in ht),vector_fill hp.out]

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {G : Game S A} {s t : S} {x : Profile A} {a : Joint A}
  {η w : ℝ} {C : Smoothing I η}

def Mark (G : Game S A) (T B : Set S) (q : Law S) :=
  G.ClassSet T B ∧ ∃ s ∈ B, ∃ x : Profile A, G.Legal B G.level (G.level s) 0 s x ∧
    ∃ (i : I) (b : A i) (h : ℝ), (G.trans s (force x i b)).Depart B h q ∧
      ∀ j, G.level s j ≤ q.vector G.level j

theorem Mark.out (m : G.Mark T B q) : ∀ t, 0 < q.val t → t ∉ B := by
  obtain ⟨_,_,_,_,_,_,_,_,hp,_⟩ := m
  exact hp.out

theorem Mark.floor (m : G.Mark T B q) (hs : s ∈ B) (i : I) : G.level s i ≤ q.vector G.level i := by
  obtain ⟨hc,t,ht,_,_,_,_,_,_,hm⟩ := m
  rw [hc.equal _ hs _ ht]
  exact hm i

theorem Prices.fill (hz : G.Prices T η z) (hd : D ⊆ Tᶜ) (hv : G.InAll D η v) :
    G.Prices T η (SG.fill D v z) := by
  constructor
  · intro t ht
    rw [fill_out (show t ∉ D from fun h => hd h ht),hz.final t ht]
  intro t ht
  by_cases he : t ∈ D
  · rw [fill_in he]; exact hv t he
  rw [fill_out he]; exact hz.live _ ht

theorem unilateral {i : I} {b : A i} (hs : G.Stays D s x)
    (hp : (G.trans s (force x i b)).Depart D h q)
    (a : Joint A) (ha : a i = b) : G.Exit D s x {i} a := by
  refine ⟨singleton_nonempty i,?_,?_⟩
  · rw [replace_single,ha,← leave_pos,leave,hp.rate_eq]
    exact hp.pos
  intro K hk
  have he := Finset.ssubset_singleton_iff.mp hk
  rw [he,replace_empty]
  exact hs

theorem Mark.output (m : G.Mark T B q) (H : G.Obstruction T η)
    [∀ i, Nonempty (A i)] (hz : G.Prices T η z) (hs : s ∈ B) :
    q.vector z ∈ G.innerBox s η := by
  constructor
  · intro i
    have hh : q.vector G.level i ≤ q.vector z i + η/8 := by
      unfold Law.vector
      rw [← q.const (η/8),← Law.add]
      exact q.mono fun t => hz.floor H.pos.le t i
    exact sub_le_iff_le_add.mpr ((m.floor hs i).trans hh)
  exact fun i => q.upper fun t => hz.upper H t i

variable [∀ i, Nonempty (A i)]

theorem Mark.raw (m : G.Mark T B q) (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∈ B) (he : q.vector z = v)
    (hz : ∀ t i, z t i ∈ Icc (0:ℝ) 1)
    (hf : ∀ t ∈ T, z t = G.level t) (hc : ∀ t ∉ T, G.Room t η (z t))
    (hv : ∀ t ∈ B, ∀ᶠ u in 𝓝 v, G.Room t η u)
    (ht : ∀ i, G.level s i ≤ v i + η/2)
    (hw : ∀ t ∈ B, G.W T C t v = G.W T C s v) :
    G.Transfer T C s v q id z := by
  obtain ⟨hB,u,hu,x,hx,i,b,h,hp,_⟩ := m
  let a : Joint A := update (Classical.arbitrary (Joint A)) i b
  have ha : a i = b := update_self _ _ _
  have e := unilateral hx.1 hp a ha
  have hp' : (G.trans u (replaceAt x a {i})).Depart B h q := by
    rw [replace_single,ha]; exact hp
  have hy : q.vector (fill B v z) = v := (q.vector_fill hp.out _ _).trans he
  have hm : G.Matches u x {i} a (fill B v z) v := by
    intro j hj
    rw [Finset.mem_singleton.mp hj,ha,compare]
    change (G.trans u (force x i b)).vector (fill B v z) i = v i
    rw [hp.earn,he,sub_self,smul_zero,add_zero]
  have hh : G.Test G.level u x v (η/2) := (hx.weaken (w := v) (d := η/2)
    (fun j => by rw [add_zero,hB.equal _ hu _ hs]; exact ht j)).2
  have h₁ (t) (j) : fill B v z t j ∈ Icc (0:ℝ) 1 := by
    by_cases h' : t ∈ B
    · rw [fill_in h',← he]; exact q.range fun t => hz t j
    rw [fill_out h']; exact hz t j
  have h₂ (t) (htt : t ∈ T) : fill B v z t = G.level t := by
    rw [fill_out (show t ∉ B from fun h' => hB.live h' htt),hf _ htt]
  have h₃ (t) (htt : t ∉ T) : G.Room t η (fill B v z t) := by
    by_cases h' : t ∈ B
    · rw [fill_in h']; exact (hv t h').self_of_nhds
    rw [fill_out h']; exact hc _ htt
  have hh' := (e.direction hp' H C hB.live hu (fun _ h' => fill_in h') h₁ h₂ h₃
    (hv u hu) hh hm (fun t h' => (hw t h').trans (hw u hu).symm)).transfer hy
  unfold Transfer at *
  rw [← hw u hu]
  apply hh'.trans_eq
  apply Law.cong
  intro t ht'
  simp only [fill_out (hp.out t ht')]

theorem Mark.transfer (m : G.Mark T B q) (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∈ B) (hz : G.Prices T η z) :
    G.Transfer T C s (q.vector z) q id z := by
  have hb := m.1
  have hy := m.output H hz hs
  refine m.raw H C hs rfl ?_ hz.final (fun t ht => inner_room (hz.live _ ht) H.pos.le)
    ?_ ?_ (fun t ht => (hb.agrees H C hs hy _ ht _ hs).eq_of_nhds)
  · intro t
    by_cases ht : t ∈ T
    · rw [hz.final t ht]; exact level_within H.bounded.normal _
    exact (H.core_inside (hz.live t ht)).2
  · intro t ht
    filter_upwards [Metric.ball_mem_nhds _ (by linarith [H.pos] : 0 < η/4)] with u hu
    exact ⟨_,hb.in_all hs hy t ht,(Metric.mem_ball.mp hu).le⟩
  intro i
  linarith [Obstruction.inner_floor hy i,H.pos]

theorem Mark.live (m : G.Mark T B q) (H : G.Obstruction T η)
    (bottom : G.Bottom T C v w) {t : S} (ht : 0 < q.val t) : t ∉ T := by
  obtain ⟨s,hs⟩ := m.1.nonempty
  have hh := m.transfer H C hs bottom.prices
  exact (hh.rigid H.pos bottom.lower (fun a _ ha => by
    simp only [id_eq] at ha ⊢
    rw [constant,if_neg ha,bottom.value a ha])
    (bottom.least s (m.1.live hs) _ (m.output H bottom.prices hs)) ht).1

end Game
end SG
end
end

/-! ## GameTheory.Local.MarkNear -/
section
/-! The marked transition inequality is local in the ambient space,
including at a boundary point. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {D B T : Set S} {s t : S} {q : Law S}
  {η : ℝ} {v : I → ℝ} {z : S → I → ℝ}

theorem Mark.near (m : G.Mark T B q) (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∈ B) (hb : B ⊆ D) (hd : D ⊆ Tᶜ) (hq : ∀ t, 0 < q.val t → t ∈ D)
    (hv : G.InAll D η v) :
    ∀ᶠ y in 𝓝 v, ∀ z : S → I → ℝ, q.vector z = y →
      (∀ t ∈ D, dist (z t) v ≤ η/4) → G.Transfer T C s y q id z := by
  have ha := m.1.agrees H C hs (hv s (hb hs))
  have hh : ∀ᶠ y in 𝓝 v, ∀ t ∈ B, G.W T C t y = G.W T C s y := by
    apply eventually_all.mpr
    intro t
    by_cases ht : t ∈ B
    · exact (ha t ht s hs).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (ht h).elim
  filter_upwards [hh,Metric.ball_mem_nhds v (by linarith [H.pos] : 0 < η/4)]
    with y hy hd'
  intro z he hz
  let z' := fun t => if t ∈ D then z t else G.level t
  have ho (t) (ht : t ∈ D) : z' t = z t := if_pos ht
  have hc : q.vector z' = y := by
    rw [← he]
    exact funext fun i => q.cong fun t ht => congrFun (ho t (hq t ht)) i
  have hu (t) : G.Room t η (z' t) := by
    by_cases ht : t ∈ D
    · rw [ho t ht]; exact ⟨v,hv _ ht,hz _ ht⟩
    simp only [z',if_neg ht]
    exact inner_room (H.inner_level t) H.pos.le
  have h₁ (t) : ∀ i, z' t i ∈ Icc (0:ℝ) 1 := by
    obtain ⟨w,hw,hw'⟩ := hu t
    exact (H.core_shift hw (by linarith [H.pos] : dist (z' t) w ≤ η/2)).2
  have h₂ (t) (ht : t ∈ B) : ∀ᶠ u in 𝓝 y, G.Room t η u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hd'] with u hu'
    exact ⟨v,hv t (hb ht),(Metric.mem_ball.mp hu').le⟩
  have h₃ (i) : G.level s i ≤ y i + η/2 := by
    linarith [Obstruction.inner_floor (hv _ (hb hs)) i,
      (abs_le.mp ((coordinate_dist y v i).trans (Metric.mem_ball.mp hd').le)).1,H.pos]
  have ht := m.raw H C hs hc h₁ (fun _ ht => if_neg fun h => hd h ht) (fun t _ => hu t) h₂ h₃ hy
  apply LE.le.trans ht
  apply Law.mono_pos
  intro t ht'
  rw [ho t (hq t ht')]

theorem Mark.propagates (m : G.Mark T B q) (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∈ B) (hb : B ⊆ D) (hd : D ⊆ Tᶜ) (hq : ∀ t, 0 < q.val t → t ∈ D)
    (hv : G.InAll D η v) (ht : 0 < q.val t) : G.Propagates T C D v s t := by
  apply propagate_avg hq ht
  filter_upwards [m.near H C hs hb hd hq hv,Metric.ball_mem_nhds v
    (by linarith [H.pos] : 0 < η/4)] with y hy hd'
  apply (hy (fun _ => y) (funext fun i => q.const (y i)) (fun _ _ =>
    (Metric.mem_ball.mp hd').le)).bound.trans_eq
  exact q.cong fun u hu => if_neg (hd (hq u hu))

end SG.Game
end
end

/-! ## GameTheory.Index.Cochain -/
section
/-! Oriented cubical differences. An ordered list of coordinate
directions orients each face. The alternating boundary is recursive,
so no choice of an order on the coordinate type is needed. -/
noncomputable section
open Function
namespace SG.Cubical
variable {U V X : Type}
abbrev Cochain (U X : Type) := List U → X → ℝ

def diff (δ : U → X → X) (q : Cochain U X) : Cochain U X
  | [], _ => 0
  | i::L, x => q L (δ i x) - q L x - diff δ (fun M => q (i::M)) L x

def factor (f : X → ℝ) (q : Cochain U X) : Cochain U X := fun L x => f x * q L x

def form (δ : U → X → X) (f : V → X → ℝ) : List V → Cochain U X
  | [] => fun _ _ => 1
  | i::L => diff δ (factor (f i) (form δ f L))

variable {δ : U → X → X} {q r : Cochain U X} {f : V → X → ℝ}

theorem diff_sub (δ : U → X → X) (q r : Cochain U X) (L : List U) (x : X) :
    diff δ (fun M y => q M y - r M y) L x = diff δ q L x - diff δ r L x := by
  induction L generalizing q r with
  | nil => simp [diff]
  | cons i L ih =>
    simp only [diff]
    rw [ih (fun M => q (i::M)) (fun M => r (i::M))]
    ring

theorem diff_shift (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (q : Cochain U X) (L : List U) (x : X) (i : U) :
    diff δ (fun M y => q M (δ i y)) L x = diff δ q L (δ i x) := by
  induction L generalizing q with
  | nil => rfl
  | cons j L ih =>
    simp only [diff]
    rw [ih (fun M => q (j::M)),hc i j]

theorem diff_diff (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (q : Cochain U X) (L : List U) (x : X) : diff δ (diff δ q) L x = 0 := by
  induction L generalizing q with
  | nil => rfl
  | cons i L ih =>
    rw [diff]
    have he : (fun M => diff δ q (i::M)) = fun M y =>
        q M (δ i y) - q M y - diff δ (fun K => q (i::K)) M y := rfl
    rw [he,diff_sub,ih,diff_sub,diff_shift hc]
    ring

theorem diff_const (δ : U → X → X) (L : List U) (x : X) (c : ℝ) :
    diff δ (fun _ _ => c) L x = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [diff,ih]; ring

theorem closed (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (f : V → X → ℝ) (N : List V) (L : List U) (x : X) :
    diff δ (form δ f N) L x = 0 := by
  cases N with
  | nil => exact diff_const δ _ _ _
  | cons i N => exact diff_diff hc _ _ _

theorem diff_factor {g : X → ℝ} (q : Cochain U X) (L : List U) (x : X)
    (h : ∀ i ∈ L, g (δ i x) = g x) :
    diff δ (factor g q) L x = g x * diff δ q L x := by
  induction L generalizing q with
  | nil => simp [diff]
  | cons i L ih =>
    have he := ih (fun M => q (i::M)) (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [diff]
    unfold factor at *
    rw [he,h i List.mem_cons_self]
    ring

theorem first_factor (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x)) (j : V)
    (N : List V) (i : U) (L : List U) (x : X)
    (h : ∀ k ∈ L, f j (δ k x) = f j x) :
    form δ f (j::N) (i::L) x = (f j (δ i x) - f j x)*form δ f N L (δ i x) := by
  have he := diff_factor (fun M => form δ f N (i::M)) L x h
  have hh := closed hc f N (i::L) x
  rw [diff] at hh
  rw [form,diff]
  unfold factor at *
  rw [he]
  linear_combination f j x * hh

/-- Each summand of the oriented boundary uses one direction and a
sublist of the others. -/
theorem diff_zero (L : List U) (x : X) (hd : L.Nodup)
    (h : ∀ i ∈ L, ∀ M : List U, M ⊆ L → M.Nodup → i ∉ M → q M (δ i x) = q M x) :
    diff δ q L x = 0 := by
  induction L generalizing q with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hd
    rw [diff,h i List.mem_cons_self L (List.subset_cons_of_subset _ (List.Subset.refl _)) hL hi,
      sub_self]
    apply sub_eq_zero.mpr
    symm
    apply ih hL
    intro j hj M hm hM hn
    apply h j (List.mem_cons_of_mem _ hj) (i::M) (List.cons_subset_cons i hm) (List.nodup_cons.mpr ⟨fun h => hi (hm h),hM⟩)
    intro hh
    rcases List.mem_cons.mp hh with he|he
    · exact hi (he ▸ hj)
    exact hn he

def run (δ : U → X → X) : List U → X → X
  | [], x => x
  | i::L, x => run δ L (δ i x)

def Cube (δ : U → X → X) (L : List U) (x y : X) :=
  ∃ P : List U, P.Nodup ∧ P ⊆ L ∧ y = run δ P x

theorem Cube.base (δ : U → X → X) (L : List U) (x : X) : Cube δ L x x :=
  ⟨[],List.nodup_nil,List.nil_subset _,rfl⟩

theorem Cube.next {i : U} {L : List U} {x : X} (hi : i ∈ L) : Cube δ L x (δ i x) :=
  ⟨[i],by simp,by simpa using hi,rfl⟩

theorem Cube.sub {L M : List U} {x y : X} (h : Cube δ M x y) (hm : M ⊆ L) :
    Cube δ L x y := by
  obtain ⟨P,hp,hh,he⟩ := h
  exact ⟨P,hp,hh.trans hm,he⟩

theorem Cube.extend {i : U} {L M : List U} {x y : X}
    (h : Cube δ M (δ i x) y) (hi : i ∈ L) (hm : M ⊆ L) (hn : i ∉ M) :
    Cube δ L x y := by
  obtain ⟨P,hp,hh,he⟩ := h
  exact ⟨i::P,List.nodup_cons.mpr ⟨fun hi => hn (hh hi),hp⟩,
    List.cons_subset.mpr ⟨hi,hh.trans hm⟩,he⟩

theorem form_zero (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    {N : List V} {j : V} (hj : j ∈ N) {L : List U} (hl : L.Nodup) {x : X} {c : ℝ}
    (h : ∀ y, Cube δ L x y → f j y = c) : form δ f N L x = 0 := by
  induction N generalizing L x with
  | nil => simp at hj
  | cons i N ih =>
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [form,diff_factor _ _ _ (fun k hk => (h _ (Cube.next hk)).trans
        (h _ (Cube.base _ _ _)).symm),closed hc,mul_zero]
    rw [form]
    apply diff_zero L x hl
    intro k hk M hm hm' hn
    unfold factor
    rw [ih hj hm' (fun y hy => h y (hy.extend hk hm hn)),ih hj hm'
      (fun y hy => h y (hy.sub hm)),mul_zero,mul_zero]

end SG.Cubical
end
end

/-! ## GameTheory.Index.Closed -/
section
/-! A spatially varying weight preserves the zero-boundary identity
provided that it is locally constant wherever all labels can change. -/
noncomputable section
namespace SG.Cubical
variable {U V X : Type} {δ : U → X → X} {q r : Cochain U X}
    {f g : V → X → ℝ} {x : X} {L : List U}

theorem diff_congr (hd : L.Nodup)
    (h : ∀ M : List U, M ⊆ L → M.Nodup → ∀ y, Cube δ L x y → q M y = r M y) :
    diff δ q L x = diff δ r L x := by
  rw [← sub_eq_zero,← diff_sub]
  apply diff_zero _ _ hd
  intro i hi M hm hM _
  rw [h M hm hM _ (Cube.next hi),h M hm hM _ (Cube.base _ _ _),sub_self,sub_self]

theorem form_congr (hd : L.Nodup) (N : List V)
    (h : ∀ i ∈ N, ∀ y, Cube δ L x y → f i y = g i y) :
    form δ f N L x = form δ g N L x := by
  induction N generalizing x L with
  | nil => rfl
  | cons i N ih =>
    rw [form,form]
    rw [← sub_eq_zero,← diff_sub]
    apply diff_zero _ _ hd
    intro k hk M hm hM hn
    have h₁ := ih hM (x := δ k x)
      (fun j hj _ hy => h j (List.mem_cons_of_mem i hj) _ (hy.extend hk hm hn))
    have h₀ := ih hM (x := x)
      (fun j hj _ hy => h j (List.mem_cons_of_mem i hj) _ (hy.sub hm))
    unfold factor
    rw [h₁,h₀,h i List.mem_cons_self _ (Cube.next hk),
      h i List.mem_cons_self _ (Cube.base _ _ _),sub_self,sub_self]

def UniformWeight (δ : U → X → X) (f : V → X → ℝ) (N : List V)
    (w : X → ℝ) (L : List U) (x : X) : Prop :=
  (∀ y, Cube δ L x y → w y = w x) ∨
  ∃ j ∈ N, ∃ c, ∀ y, Cube δ L x y → f j y = c

theorem weighted_closed (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    {N : List V} {w : X → ℝ} (hd : L.Nodup) (h : UniformWeight δ f N w L x) :
    diff δ (factor w (form δ f N)) L x = 0 := by
  rcases h with hh|⟨j,hj,c,hf⟩
  · rw [diff_factor _ _ _ (fun i hi => hh _ (Cube.next hi)),closed hc,mul_zero]
  apply diff_zero _ _ hd
  intro i hi M hm hM hn
  unfold factor
  rw [form_zero hc hj hM (fun y hy => hf y (hy.extend hi hm hn)),
    form_zero hc hj hM (fun y hy => hf y (hy.sub hm)),mul_zero,mul_zero]

end SG.Cubical
end
end

/-! ## GameTheory.Index.Grid -/
section
/-! The spatial grid has one extra, two-valued time coordinate.
All weighted sums below have finite support. -/
noncomputable section
open Set Function Filter Finset
open scoped Classical
namespace SG.Cubical
variable {V : Type}
abbrev Grid (V : Type) := V → ℤ
abbrev Node (V : Type) := Grid V × Bool

def axis (i : V) : Grid V := fun j => if j = i then 1 else 0
def step : Option V → Node V → Node V
  | none, x => (x.1,true)
  | some i, x => (x.1 + axis i,x.2)

theorem commute (i j : Option V) (x : Node V) : step i (step j x) = step j (step i x) := by
  cases i <;> cases j <;> simp only [step,add_right_comm]

theorem run_space (L : List (Option V)) (x : Node V) (i : V) :
    (run step L x).1 i = x.1 i + (L.count (some i) : ℤ) := by
  induction L generalizing x with
  | nil => simp [run]
  | cons j L ih =>
    rw [run,ih,List.count_cons]
    cases j with
    | none => simp [step]
    | some j =>
      by_cases h : j = i
      · subst j; simp [step,axis]; ring
      simp [step,axis,h,Ne.symm h]

theorem Cube.space {L : List (Option V)} {x y : Node V} (h : Cube step L x y) (i : V) :
    y.1 i ∈ Set.Icc (x.1 i) (x.1 i + 1) := by
  obtain ⟨P,hp,hpl,rfl⟩ := h
  rw [run_space]
  have hh : List.count (some i) P ≤ 1 := by
    clear hpl
    induction P with
    | nil => simp
    | cons j P ih =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp hp
      by_cases he : j = some i
      · subst j
        simp [List.count_cons,List.count_eq_zero_of_not_mem hn]
      simpa [List.count_cons,he] using ih hd
  exact ⟨le_add_of_nonneg_right (Int.ofNat_nonneg _),add_le_add le_rfl (by exact_mod_cast hh)⟩

theorem run_time {L : List (Option V)} (hn : none ∉ L) (x : Node V) :
    (run step L x).2 = x.2 := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    cases j
    · simp at hn
    rw [run,ih (fun h => hn (List.mem_cons_of_mem _ h))]
    rfl

theorem Cube.time {N : List V} {x y : Node V} (h : Cube step (N.map some) x y) :
    y.2 = x.2 := by
  obtain ⟨P,_,hp,rfl⟩ := h
  exact run_time (fun h => (show none ∉ N.map some by simp) (hp h)) x

def point (n : ℕ) (x : Grid V) (i : V) : ℝ := x i / (n+1:ℝ)

theorem Cube.point_close {L : List (Option V)} {x y : Node V}
    (h : Cube step L x y) (n : ℕ) [Fintype V] :
    dist (point n y.1) (point n x.1) ≤ 1/(n+1:ℝ) := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ 1/(n+1:ℝ))).mpr
  intro i
  obtain ⟨hl,hu⟩ := h.space i
  have h₁ : (x.1 i : ℝ) ≤ (y.1 i : ℝ) := by exact_mod_cast hl
  have h₂ : (y.1 i : ℝ) ≤ x.1 i + (1:ℝ) := by exact_mod_cast hu
  rw [Real.dist_eq,point,point,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n+1:ℝ))]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (by positivity)

variable [Fintype V]

def order (V : Type) [Fintype V] := (Finset.univ : Finset V).toList
def space (V : Type) [Fintype V] := (order V).map some
def prism (V : Type) [Fintype V] := none :: space V

@[simp] theorem mem_order (i : V) : i ∈ order V := by simp [order]
theorem nodup_order (V : Type) [Fintype V] : (order V).Nodup := nodup_toList _
theorem nodup_space (V : Type) [Fintype V] : (space V).Nodup :=
  (nodup_order V).map (Option.some_injective _)
theorem nodup_prism (V : Type) [Fintype V] : (prism V).Nodup :=
  List.nodup_cons.mpr ⟨by simp [space],nodup_space V⟩

def label (a : Node V → V → ℝ) (n : ℕ) (i : V) (x : Node V) : ℝ :=
  if a x i ≤ point n x.1 i then 1 else 0

def Bounded (a : Node V → V → ℝ) := ∀ x i, a x i ∈ Set.Icc (0:ℝ) 1
def Range (n : ℕ) (x : Grid V) := ∀ i, x i ∈ Set.Icc (-1:ℤ) (n+1)

omit [Fintype V] in
theorem far_constant {a : Node V → V → ℝ} (ha : Bounded a) {n : ℕ} {x : Node V}
    (h : ¬ Range n x.1) (L : List (Option V)) :
    ∃ i c, ∀ y, Cube step L x y → label a n i y = c := by
  unfold Range at h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  by_cases hlo : x.1 i < -1
  · refine ⟨i,0,fun y hy => if_neg ?_⟩
    apply not_le.mpr
    apply lt_of_lt_of_le _ (ha y i).1
    have hl := (hy.space i).2
    have hh : y.1 i < 0 := by omega
    exact div_neg_of_neg_of_pos (by exact_mod_cast hh) (by positivity)
  refine ⟨i,1,fun y hy => if_pos ?_⟩
  apply (ha y i).2.trans
  have hl := (hy.space i).1
  have hh : (n:ℤ)+1 ≤ y.1 i := by simp only [Set.mem_Icc] at hi; omega
  unfold point
  exact (one_le_div (by positivity : 0 < (n+1:ℝ))).mpr (by exact_mod_cast hh)

theorem finite_range (V : Type) [Fintype V] (n : ℕ) : {x : Grid V | Range n x}.Finite := by
  refine (Set.Finite.pi (fun _ : V => finite_Icc (-1:ℤ) (n+1))).subset ?_
  exact fun _ hx i _ => hx i

theorem grid_summable {a : Node V → V → ℝ} (ha : Bounded a)
    (w : Node V → ℝ) (n : ℕ) {L : List (Option V)} (hd : L.Nodup) (t : Bool) :
    Summable (fun x : Grid V => factor w (form step (label a n) (order V)) L (x,t)) := by
  apply summable_of_ne_finset_zero (s := (finite_range V n).toFinset)
  intro x hx
  have he : ¬ Range n x := fun h => hx ((finite_range V n).mem_toFinset.mpr h)
  obtain ⟨i,c,hi⟩ := far_constant (x := (x,t)) ha he L
  rw [factor,form_zero commute (mem_order i) hd hi,mul_zero]

end SG.Cubical
end
end

/-! ## GameTheory.Index.Balance -/
section
/-! The cubical conservation law. Summing the zero boundary over
space cancels each spatial contribution with its translate, leaving
the difference between the final and initial counts. -/
noncomputable section
open Set Function Filter
open scoped Classical
namespace SG.Cubical
variable {V : Type}

theorem spatial_cancel (q : Cochain (Option V) (Node V)) (N : List V) (hd : N.Nodup)
    (h : ∀ M : List (Option V), M.Nodup → M ⊆ N.map some →
      Summable (fun x : Grid V => q M (x,false))) :
    HasSum (fun x : Grid V => diff step q (N.map some) (x,false)) 0 := by
  induction N generalizing q with
  | nil => exact hasSum_zero
  | cons i N ih =>
    have hi := List.nodup_cons.mp hd
    have hn : some i ∉ N.map some := by simpa using hi.1
    have hs := h _ (hi.2.map (Option.some_injective _))
      (List.subset_cons_of_subset _ (List.Subset.refl _))
    have ht := (Equiv.addRight (axis i)).hasSum_iff.mpr hs.hasSum
    have hz := ih (fun M => q (some i::M)) hi.2 (by
      intro M hm hM
      apply h
      · exact List.nodup_cons.mpr ⟨fun he => hn (hM he),hm⟩
      · exact List.cons_subset_cons _ hM)
    have hh := (ht.sub hs.hasSum).sub hz
    rw [sub_self,sub_zero] at hh
    exact hh

variable [Fintype V]

def density (a : Node V → V → ℝ) (n : ℕ) (w : Node V → ℝ) (t : Bool) (x : Grid V) :=
  factor w (form step (label a n) (order V)) (space V) (x,t)

def total (a : Node V → V → ℝ) (n : ℕ) (w : Node V → ℝ) (t : Bool) :=
  ∑' x, density a n w t x

theorem density_sum {a : Node V → V → ℝ} (ha : Bounded a)
    (n : ℕ) (w : Node V → ℝ) (t : Bool) :
    HasSum (density a n w t) (total a n w t) :=
  (grid_summable ha w n (nodup_space V) t).hasSum

theorem balance {a : Node V → V → ℝ} (ha : Bounded a) {n : ℕ} {w : Node V → ℝ}
    (h : ∀ x : Grid V, UniformWeight step (label a n) (order V) w (prism V) (x,false)) :
    total a n w false = total a n w true := by
  let q := factor w (form step (label a n) (order V))
  have ht := spatial_cancel (fun M => q (none::M)) (order V) (nodup_order _) (by
    intro M hm hM
    have hn : none ∉ M := fun h => (show none ∉ space V by simp [space]) (hM h)
    exact grid_summable ha w n (List.nodup_cons.mpr ⟨hn,hm⟩) false)
  have hs := ((density_sum ha n w true).sub (density_sum ha n w false)).sub ht
  have hz : HasSum (fun x : Grid V => diff step q (prism V) (x,false)) 0 :=
    hasSum_zero.congr_fun fun x => weighted_closed commute (nodup_prism V) (h x)
  rw [sub_zero] at hs
  exact (sub_eq_zero.mp (hs.unique hz)).symm

theorem total_congr {a b : Node V → V → ℝ} {w u : Node V → ℝ} {t t' : Bool} (n : ℕ)
    (ha : ∀ x, a (x,t) = b (x,t')) (hw : ∀ x, w (x,t) = u (x,t')) :
    total a n w t = total b n u t' := by
  apply tsum_congr
  intro x
  let swap := fun y : Node V => (y.1,t')
  have hh (M : List (Option V)) (hm : none ∉ M) (hd : M.Nodup) (y : Node V)
      (hy : y.2 = t) (N : List V) :
      form step (label a n) N M y = form step (label b n) N M (swap y) := by
    induction N generalizing M y with
    | nil => rfl
    | cons i N ih =>
      suffices ∀ (L : List (Option V)) (k : List (Option V) → List (Option V)),
          none ∉ L → L.Nodup → (∀ P, P.Nodup → P ⊆ L → none ∉ k P ∧ (k P).Nodup) →
          diff step (fun P => factor (label a n i) (form step (label a n) N) (k P)) L y =
          diff step (fun P => factor (label b n i) (form step (label b n) N) (k P)) L (swap y) by
        exact this M id hm hd fun P hp hP => ⟨fun hn => hm (hP hn),hp⟩
      intro L
      induction L with
      | nil => intros; rfl
      | cons j L ihL =>
        intro k hn hl hk
        have hh := List.nodup_cons.mp hl
        have hne : none ∉ L := fun h => hn (List.mem_cons_of_mem _ h)
        have hq := hk L hh.2 (List.subset_cons_of_subset _ (List.Subset.refl _))
        have hE (m : Node V) (h : m.2 = t) :
            factor (label a n i) (form step (label a n) N) (k L) m =
            factor (label b n i) (form step (label b n) N) (k L) (swap m) := by
          rcases m with ⟨z,r⟩
          change r = t at h
          subst r
          rw [factor,factor,ih _ hq.1 hq.2 _ rfl]
          simp only [label,swap,ha]
        cases j with
        | none => exact (hn List.mem_cons_self).elim
        | some j =>
          have ht := ihL (fun P => k (some j::P)) hne hh.2 (by
            intro P hp hP
            exact hk _ (List.nodup_cons.mpr ⟨fun h => hh.1 (hP h),hp⟩) (List.cons_subset_cons _ hP))
          rw [diff,diff,hE y hy,hE (step (some j) y) hy,ht]
          rfl
  rw [density,density,factor,factor,hw]
  exact congrArg _ (hh _ (by simp [space]) (nodup_space V) _ rfl (order V))

end SG.Cubical
end
end

/-! ## GameTheory.Index.Normalize -/
section
/-! Normalization of the signed count for a constant map. There is
exactly one contributing cell even when the image is on a grid plane. -/
noncomputable section
open Set Function Filter Finset
open scoped Classical
namespace SG.Cubical
variable {V : Type}

def threshold (a : V → ℝ) (n : ℕ) (i : V) : ℤ := ⌈a i * (n+1:ℝ)⌉ - 1

theorem label_constant (a : V → ℝ) (n : ℕ) (i : V) (x : Node V) :
    label (fun _ => a) n i x = if threshold a n i < x.1 i then 1 else 0 := by
  unfold label point threshold
  have h : ⌈a i * (n+1:ℝ)⌉ - 1 < x.1 i ↔ ⌈a i * (n+1:ℝ)⌉ ≤ x.1 i := by omega
  simp only [h,Int.ceil_le,le_div_iff₀ (by positivity : (0:ℝ) < n+1)]

theorem constant_form (a : V → ℝ) (n : ℕ) (N : List V) (h : N.Nodup) (x : Node V) :
    form step (label (fun _ => a) n) N (N.map some) x =
      if ∀ i ∈ N, x.1 i = threshold a n i then 1 else 0 := by
  induction N generalizing x with
  | nil => simp [form]
  | cons i N ih =>
    have hh := List.nodup_cons.mp h
    have hz (j) (hj : j ∈ N) : (step (some i) x).1 j = x.1 j := by
      simp [step,axis,show j ≠ i from fun e => hh.1 (e ▸ hj)]
    have he : (∀ j ∈ N, (step (some i) x).1 j = threshold a n j) ↔
        ∀ j ∈ N, x.1 j = threshold a n j := by
      exact forall_congr' fun j => forall_congr' fun hj => by rw [hz _ hj]
    rw [List.map_cons,first_factor commute _ _ _ _ _ (by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      simp [label_constant,step,axis,show i ≠ k from fun e => hh.1 (e.symm ▸ hk)]),
      ih hh.2]
    simp only [he,label_constant]
    have hu : (step (some i) x).1 i = x.1 i + 1 := by simp [step,axis]
    simp only [hu,List.forall_mem_cons]
    by_cases h₁ : ∀ j ∈ N, x.1 j = threshold a n j
    · rcases lt_trichotomy (x.1 i) (threshold a n i) with h₂|h₂|h₂
      · simp [h₁,h₂.ne,not_lt.mpr (Int.add_one_le_iff.mpr h₂),h₂.le.not_lt,h₂.le]
      · simp [h₁,h₂]
      · simp [h₁,h₂.ne',h₂,show threshold a n i < x.1 i+1 by omega]
    simp [h₁]

theorem normalized [Fintype V] (a : V → ℝ) (n : ℕ) :
    total (fun _ => a) n (fun _ => 1) false = 1 := by
  apply HasSum.tsum_eq
  apply (hasSum_ite_eq (threshold a n) (1:ℝ)).congr_fun
  intro x
  have he : (∀ i ∈ order V, x i = threshold a n i) ↔ x = threshold a n :=
    ⟨fun h => funext fun i => h i (mem_order _),fun h i _ => congrFun h i⟩
  rw [density,factor,space,constant_form a n _ (nodup_order _),one_mul]
  simp only [he]

end SG.Cubical
end
end

/-! ## GameTheory.Index.Compact -/
section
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
end
end

/-! ## GameTheory.Index.Homotopy -/
section
/-! Additivity, homotopy invariance and normalization of the weighted
count. The weight may be discontinuous away from fixed points. -/
noncomputable section
open Set Filter Function Topology Metric
open scoped Classical
namespace SG.Embedding
open Cubical
variable {V X P : Type} [Fintype V] [TopologicalSpace X] [MetricSpace P]
  (e : SG.Embedding X V)

def images (f : X → X) (n : ℕ) (x : Node V) := e.put (f (e.get (Cubical.point n x.1)))
def weights (w : X → ℝ) (n : ℕ) (x : Node V) := w (e.get (Cubical.point n x.1))

def raw (f : X → X) (w : X → ℝ) : Counts :=
  ↑(fun n : ℕ => total (e.images f n) n (e.weights w n) false)

theorem raw_zero (f : X → X) : e.raw f (fun _ => 0) = 0 := by
  unfold raw
  change _ = ((fun _ : ℕ => (0:ℝ)) : Counts)
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => by simp [total,density,factor,weights]

theorem raw_one (x : X) : e.raw (fun _ => x) (fun _ => 1) = 1 := by
  unfold raw
  change _ = ((fun _ : ℕ => (1:ℝ)) : Counts)
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => normalized (e.put x) n

theorem raw_add (f : X → X) (w u : X → ℝ) :
    e.raw f (fun x => w x + u x) = e.raw f w + e.raw f u := by
  unfold raw
  rw [← Germ.coe_add]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro n
  have h : Bounded (e.images f n) := fun _ _ => e.bounds _ _
  have hh := (density_sum h n (e.weights w n) false).add (density_sum h n (e.weights u n) false)
  apply HasSum.tsum_eq
  apply hh.congr_fun
  intro x
  simp [density,factor,weights,add_mul]

variable {F : P → X → X} {w : P → X → ℝ}

theorem raw_close {d : ℝ}
    (h : ∀ p : P, ∀ y ∈ Icc (fun _ : V => (-1:ℝ)) (fun _ => 1), Cover e F w (ball (p,y) d))
    (p q : P) (hp : dist q p < d) : e.raw (F p) (w p) = e.raw (F q) (w q) := by
  have hd := dist_nonneg.trans_lt hp
  unfold raw
  apply Germ.coe_eq.mpr
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)]
    with n hn
  let b : Bool → P := fun t => if t then q else p
  let r := fun x : Node V => (b x.2,Cubical.point n x.1)
  let a := fun x : Node V => e.images (F (b x.2)) n x
  let u := fun x : Node V => e.weights (w (b x.2)) n x
  have ha : Bounded a := fun _ _ => e.bounds _ _
  refine (total_congr (a := e.images (F p) n) (b := a) (w := e.weights (w p) n)
    (u := u) (t := false) (t' := false) n (fun _ => rfl) (fun _ => rfl)).trans ?_
  refine (balance ha (n := n) (w := u) ?_).trans
    (total_congr (t' := false) n (fun _ => rfl) (fun _ => rfl))
  intro x
  by_cases hx : Range n x
  · have hy (y : Node V) (hc : Cube step (prism V) (x,false) y) :
        r y ∈ ball (p,Cubical.point n x) d := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      constructor
      · change dist (b y.2) p < d
        cases y.2 <;> simp [b,hp,hd]
      exact (hc.point_close n).trans_lt hn
    rcases h p _ (point_in hx) with ⟨c,hc⟩|⟨i,hi|hi⟩
    · exact Or.inl fun y h' => (hc (r y) (hy y h')).trans
        (hc (r (x,false)) (hy _ (Cube.base _ _ _))).symm
    · exact Or.inr ⟨i,mem_order _,1,fun y h' => if_pos (sub_pos.mp (hi _ (hy y h'))).le⟩
    exact Or.inr ⟨i,mem_order _,0,fun y h' => if_neg (sub_neg.mp (hi _ (hy y h'))).not_le⟩
  obtain ⟨i,c,hi⟩ := far_constant (x := (x,false)) ha hx (prism V)
  exact Or.inr ⟨i,mem_order _,c,hi⟩

theorem raw_homotopy [CompactSpace P] [PreconnectedSpace P]
    (hf : Continuous (fun z : P × X => F z.1 z.2)) (hw : Stable F w) (p q : P) :
    e.raw (F p) (w p) = e.raw (F q) (w q) := by
  obtain ⟨d,hd,h⟩ := cover_uniform e hf hw
  let U := {r : P | e.raw (F p) (w p) = e.raw (F r) (w r)}
  have hc : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      apply Metric.isOpen_iff.mpr
      intro r hr
      exact ⟨d,hd,fun t ht he => hr (he.trans (e.raw_close h r t ht).symm)⟩
    apply Metric.isOpen_iff.mpr
    intro r hr
    exact ⟨d,hd,fun t ht => Eq.trans (show e.raw (F p) (w p) = _ from hr)
      (e.raw_close h r t ht)⟩
  have hm : q ∈ U := (hc.eq_univ ⟨p,rfl⟩).symm ▸ mem_univ q
  exact hm

end SG.Embedding
end
end

/-! ## GameTheory.Index.Part -/
section
/-! A predicate cutting out a relatively open and closed part of a
closed set admits a real-valued weight constant near each point of
that set. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Part (q P : X → Prop) : Prop :=
  ∀ x, q x → ∀ᶠ y in 𝓝 x, q y → (P y ↔ P x)

def tag (p : Prop) : ℝ := if p then 1 else 0

def Codes (q P : X → Prop) (w : X → ℝ) : Prop :=
  ∀ x, q x → ∀ᶠ y in 𝓝 x, w y = tag (P x)

namespace Part
variable {q P Q : X → Prop}

theorem univ (q : X → Prop) : Part q (fun _ => True) :=
  fun _ _ => Eventually.of_forall fun _ _ => Iff.rfl

theorem empty (q : X → Prop) : Part q (fun _ => False) :=
  fun _ _ => Eventually.of_forall fun _ _ => Iff.rfl

theorem neg (h : Part q P) : Part q (fun x => ¬ P x) :=
  fun x hx => (h x hx).mono fun _ he hy => not_congr (he hy)

theorem union (h : Part q P) (h' : Part q Q) : Part q (fun x => P x ∨ Q x) :=
  fun x hx => ((h x hx).and (h' x hx)).mono fun _ he hy => or_congr (he.1 hy) (he.2 hy)

theorem inter (h : Part q P) (h' : Part q Q) : Part q (fun x => P x ∧ Q x) :=
  fun x hx => ((h x hx).and (h' x hx)).mono fun _ he hy => and_congr (he.1 hy) (he.2 hy)

theorem congr (h : Part q P) (hh : ∀ x, q x → (P x ↔ Q x)) : Part q Q :=
  fun x hx => (h x hx).mono fun y he hy => (hh y hy).symm.trans ((he hy).trans (hh x hx))

theorem localize (h : Part q P) (h' : Part (fun x => q x ∧ P x) Q) :
    Part q (fun x => P x ∧ Q x) := by
  intro x hx
  by_cases hp : P x
  · filter_upwards [h x hx,h' x ⟨hx,hp⟩] with y hy hy'
    intro hq
    exact and_congr (hy hq) (hy' ⟨hq,(hy hq).mpr hp⟩)
  filter_upwards [h x hx] with y hy
  intro hq
  simp only [hy hq,hp,false_and]

theorem pull (h : Part q P) {g : Y → X} (hg : Continuous g)
    {r : Y → Prop} (hr : ∀ y, r y → q (g y)) : Part r (fun y => P (g y)) := by
  intro y hy
  exact (hg.continuousAt.eventually (h (g y) (hr y hy))).mono fun _ hh h => hh (hr _ h)

theorem closed (h : Part q P) (hq : IsClosed {x | q x}) : IsClosed {x | q x ∧ P x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases h₁ : q x
  · filter_upwards [h x h₁] with y hy
    exact fun ⟨hq',hp⟩ => hx ⟨h₁,(hy hq').mp hp⟩
  filter_upwards [hq.isOpen_compl.mem_nhds h₁] with y hy
  exact fun h => hy h.1

theorem of_closed (h : IsClosed {x | q x ∧ P x}) (h' : IsClosed {x | q x ∧ ¬ P x}) :
    Part q P := by
  intro x hx
  by_cases hp : P x
  · have hh : x ∈ {x | q x ∧ ¬ P x}ᶜ := fun h => h.2 hp
    filter_upwards [h'.isOpen_compl.mem_nhds hh] with y hy
    intro hq
    exact iff_of_true (by by_contra hn; exact hy ⟨hq,hn⟩) hp
  have hh : x ∈ {x | q x ∧ P x}ᶜ := fun h => hp h.2
  filter_upwards [h.isOpen_compl.mem_nhds hh] with y hy
  intro hq
  exact iff_of_false (fun hn => hy ⟨hq,hn⟩) hp

theorem exists_codes [NormalSpace X] (h : Part q P) (hq : IsClosed {x | q x}) :
    ∃ w : X → ℝ, Codes q P w := by
  obtain ⟨U,V,hu,hv,hs,ht,hd⟩ := normal_separation (h.closed hq) (h.neg.closed hq)
    (disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2)
  refine ⟨fun x => tag (x ∈ U),?_⟩
  intro x hx
  by_cases h' : P x
  · filter_upwards [hu.mem_nhds (hs ⟨hx,h'⟩)] with y hy
    simp [tag,h',hy]
  filter_upwards [hv.mem_nhds (ht ⟨hx,h'⟩)] with y hy
  simp [tag,h',show y ∉ U from fun h => disjoint_left.mp hd h hy]

end Part

def weight (q P : X → Prop) (x : X) : ℝ :=
  if h : ∃ w, Codes q P w then Classical.choose h x else 0

theorem Part.codes [NormalSpace X] {q P : X → Prop} (h : Part q P)
    (hq : IsClosed {x | q x}) : Codes q P (weight q P) := by
  have he := h.exists_codes hq
  unfold weight
  simp only [dif_pos he]
  exact Classical.choose_spec he

end SG
end
end

/-! ## GameTheory.Index.Rules -/
section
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
end
end

/-! ## GameTheory.Index.Stability -/
section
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
end
end

/-! ## GameTheory.Index.Profile -/
section
/-! Counting finite partitions of an isolated part, and application
to the product of action simplices. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {V X B : Type} [Fintype V] [MetricSpace X] [CompactSpace X]
    {f : X → X}

theorem Embedding.index_sum (e : SG.Embedding X V) (hf : Continuous f)
    (A : B → X → Prop) (s : Finset B) (ha : ∀ i ∈ s, Part (fixed f) (A i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ x, f x = x → A i x → A j x → i = j) :
    Part (fixed f) (fun x => ∃ i ∈ s, A i x) ∧
    e.index f (fun x => ∃ i ∈ s, A i x) = ∑ i ∈ s, e.index f (A i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.not_mem_empty, false_and, exists_false, sum_empty]
    exact ⟨Part.empty _,e.index_zero hf fun _ _ => id⟩
  | @insert i s hi ih =>
    have hs : s ⊆ insert i s := Finset.subset_insert _ _
    obtain ⟨hp,hh⟩ := ih (fun j hj => ha j (hs hj))
      (fun j hj k hk => hd _ (hs hj) _ (hs hk))
    have he : (fun x => ∃ j ∈ insert i s, A j x) =
        (fun x => A i x ∨ ∃ j ∈ s, A j x) := by
      ext x; simp
    have h₁ := ha i (Finset.mem_insert_self i s)
    rw [he,sum_insert hi]
    refine ⟨h₁.union hp,?_⟩
    rw [← hh]
    apply e.index_add hf h₁ hp
    rintro x hx ha' ⟨j,hj,hj'⟩
    exact hi ((hd i (Finset.mem_insert_self i s) j (hs hj) x hx ha' hj') ▸ hj)

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]

def clamp (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_continuous : Continuous clamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

@[simp] theorem clamp_in (r : unitInterval) : clamp r.val = r := by
  apply Subtype.ext
  exact (congrArg (max (0:ℝ)) (min_eq_right r.property.2)).trans (max_eq_right r.property.1)

def profileChart (x₀ : Profile A) : SG.Embedding (Profile A) (Σ i, A i) where
  put x j := (x j.1).val j.2
  get u i := (x₀ i).retract (fun b => clamp (u ⟨i,b⟩))
  forward := continuous_pi fun j => (continuous_apply j.2).comp
    (continuous_subtype_val.comp (continuous_apply j.1))
  back := continuous_pi fun i => (Law.continuous_retract (x₀ i)).comp
    (continuous_pi fun b => clamp_continuous.comp (continuous_apply (Sigma.mk (β := A) i b)))
  inverse := by
    intro x
    funext i
    change (x₀ i).retract (fun b => clamp ((x i).embed b).val) = _
    simp only [clamp_in,Law.retract_embed]
  bounds := fun x i => ⟨(x i.1).nn _,(x i.1).le_one _⟩

variable [∀ i, Nonempty (A i)]
def playerChart (A : I → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :=
  profileChart (point (Classical.arbitrary (Joint A)))

theorem profile_fixed {f : Profile A → Profile A} (hf : Continuous f) : ∃ x, f x = x := by
  obtain ⟨x,hx,_⟩ := (playerChart A).index_exists (A := fun _ => True) hf
    (by rw [(playerChart A).index_full hf (point (Classical.arbitrary (Joint A)))]; exact one_ne_zero)
  exact ⟨x,hx⟩

namespace Game
variable {S Z : Type} [DecidableEq I] [Fintype S] (G : Game S A)

def stageMap (s : S) (z : S → I → ℝ) (x : Profile A) :=
  adjust x (G.compare s x z)

omit [∀ i, Nonempty (A i)] in
theorem stage_fixed {s : S} {z : S → I → ℝ} {x : Profile A} :
    G.stageMap s z x = x ↔ G.Nash s x z := ⟨nash_of_fixed,Nash.fixed⟩

omit [∀ i, Nonempty (A i)] in
theorem stage_continuous [TopologicalSpace Z] (s : S) {z : Z → S → I → ℝ}
    {x : Z → Profile A} (hz : Continuous z) (hx : Continuous x) :
    Continuous fun y => G.stageMap s (z y) (x y) := by
  apply continuous_adjust hx
  intro i b
  exact continuous_iff_continuousAt.mpr fun _ =>
    G.compare_limit s hx.continuousAt.tendsto hz.continuousAt.tendsto i b

omit [∀ i, Nonempty (A i)] in
theorem stage_map (s : S) (z : S → I → ℝ) : Continuous (G.stageMap s z) :=
  G.stage_continuous s continuous_const continuous_id

theorem nash_exists (s : S) (z : S → I → ℝ) : ∃ x, G.Nash s x z := by
  obtain ⟨x,hx⟩ := profile_fixed (G.stage_map s z)
  exact ⟨x,G.stage_fixed.mp hx⟩

end Game
end SG
end
end

/-! ## GameTheory.Components.Support -/
section
/-! Support inclusions for product strategies, including the exact
condition for a pure tuple to survive a unilateral replacement. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y z : Profile A} {a b : Joint A} {C : Set (Joint A)} {i : I}

def Extends (y x : Profile A) := ∀ i b, 0 < (x i).val b → 0 < (y i).val b

def Fits (C : Set (Joint A)) (x : Profile A) := ∀ a, 0 < (joint x).val a → a ∈ C

def blend (x y : Profile A) (t : unitInterval) : Profile A :=
  fun i => (x i).mix (y i) t.val t.property

omit [Fintype I] [DecidableEq I] in
@[simp] theorem blend_zero (x y : Profile A) : blend x y 0 = x := by
  funext i; apply Subtype.ext; ext b; simp [blend,Law.mix]
omit [Fintype I] [DecidableEq I] in
@[simp] theorem blend_one (x y : Profile A) : blend x y 1 = y := by
  funext i; apply Subtype.ext; ext b; simp [blend,Law.mix]
omit [Fintype I] [DecidableEq I] in
theorem blend_continuous {Z : Type} [TopologicalSpace Z]
    {u v : Z → Profile A} {t : Z → unitInterval}
    (hu : Continuous u) (hv : Continuous v) (ht : Continuous t) :
    Continuous fun z => blend (u z) (v z) (t z) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  apply continuous_pi
  intro b
  have hc := continuous_subtype_val.comp ht
  exact ((continuous_const.sub hc).mul ((continuous_apply b).comp
    (continuous_subtype_val.comp ((continuous_apply i).comp hu)))).add
    (hc.mul ((continuous_apply b).comp (continuous_subtype_val.comp ((continuous_apply i).comp hv))))

omit [Fintype I] [DecidableEq I] in
theorem extends_near (x : Profile A) [Fintype I] : ∀ᶠ y in 𝓝 x, Extends y x := by
  unfold Extends
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  by_cases hb : 0 < (x i).val b
  · have hc : Continuous (fun y : Profile A => (y i).val b) :=
      (continuous_apply b).comp (continuous_subtype_val.comp (continuous_apply i))
    exact (hc.continuousAt.eventually (lt_mem_nhds hb)).mono fun _ hh _ => hh
  exact Eventually.of_forall fun _ h => (hb h).elim

omit [Fintype I] [DecidableEq I] in
theorem Extends.trans (h : Extends z y) (h' : Extends y x) : Extends z x :=
  fun i b hb => h _ _ (h' i b hb)

omit [Fintype I] [DecidableEq I] in
theorem Extends.blend (h : Extends z x) (h' : Extends z y) (t : unitInterval) :
    Extends z (SG.blend x y t) := by
  intro i b hb
  by_contra hn
  have hx := le_antisymm (not_lt.mp (fun h₁ => hn (h i b h₁))) ((x i).nn b)
  have hy := le_antisymm (not_lt.mp (fun h₁ => hn (h' i b h₁))) ((y i).nn b)
  simp [SG.blend,Law.mix,hx,hy] at hb

omit [Fintype I] [DecidableEq I] in
theorem extends_self (x : Profile A) : Extends x x := fun _ _ h => h

theorem Extends.support (h : Extends y x) (ha : 0 < (joint x).val a) :
    0 < (joint y).val a := joint_pos_iff.mpr fun i => h i _ (joint_pos_iff.mp ha i)

theorem extend_point (ha : 0 < (joint x).val a) : Extends x (point a) := by
  intro i b hb
  by_cases he : b = a i
  · rw [he]; exact joint_pos_iff.mp ha i
  simp [point,Law.dirac_ne he] at hb

omit [Fintype I] in
theorem Extends.force (h : Extends y x) (i : I) (b : A i) :
    Extends (SG.force y i b) (SG.force x i b) := by
  intro j c hc
  by_cases he : j = i
  · subst j; simpa only [SG.force,update_self] using hc
  simp only [SG.force,update_of_ne he] at hc ⊢
  exact h j c hc

theorem Fits.sub (h : Fits C y) (he : Extends y x) : Fits C x :=
  fun _ ha => h _ (he.support ha)

theorem Fits.mono {D : Set (Joint A)} (h : Fits C x) (hc : C ⊆ D) : Fits D x :=
  fun _ ha => hc (h _ ha)

theorem fits_point : Fits C (point a) ↔ a ∈ C := by
  constructor
  · exact fun h => h a (by simp)
  intro h b hb
  by_cases he : b = a
  · exact he ▸ h
  simp [Law.dirac_ne he] at hb

theorem fits_closed (C : Set (Joint A)) : IsClosed {x | Fits C x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [extends_near x] with y hy
  exact fun he => hx (Fits.sub he hy)

theorem joint_force_pos (ha : 0 < (joint x).val a) (i : I) (b : A i) :
    0 < (joint (force x i b)).val (update a i b) := by
  apply joint_pos_iff.mpr
  intro j
  by_cases hj : j = i
  · subst j; simp [force]
  simpa only [force,update_of_ne hj] using joint_pos_iff.mp ha j

theorem supported_action {b : A i} (hb : 0 < (x i).val b) :
    ∃ a, 0 < (joint x).val a ∧ a i = b := by
  obtain ⟨a,ha⟩ := (joint (force x i b)).exists_pos
  have he := joint_dirac _ _ _ ha
  exact ⟨a,joint_pos_of_supported ha (he.symm ▸ hb),he⟩

namespace Game
variable [Fintype S] {G : Game S A} {D : Set S} {s : S}

def Pure (G : Game S A) (D : Set S) (s : S) (a : Joint A) :=
  ∀ t, 0 < (G.q s a).val t → t ∈ D

theorem stays_point : G.Stays D s (point a) ↔ G.Pure D s a := by
  constructor
  · intro h; exact h a (by simp)
  intro h b hb
  by_cases he : b = a
  · subst b; exact h
  simp [Law.dirac_ne he] at hb

theorem Stays.sub (h : G.Stays D s y) (he : Extends y x) : G.Stays D s x :=
  fun _ ha => h _ (he.support ha)

theorem stays_closed (G : Game S A) (D : Set S) (s : S) :
    IsClosed {x | G.Stays D s x} := fits_closed {a | G.Pure D s a}

theorem stays_force_iff {b : A i} : G.Stays D s (force x i b) ↔
    ∀ a, 0 < (joint x).val a → G.Pure D s (update a i b) := by
  refine ⟨fun h a ha => h _ (joint_force_pos ha i b),?_⟩
  intro h a ha
  obtain ⟨c,hc⟩ := (x i).exists_pos
  have he := joint_force_pos ha i c
  have hh : 0 < (joint x).val (update a i c) := by
    apply joint_pos_of_supported (u := Law.dirac c) (i := i)
    · simpa only [force,update_idem] using he
    simpa using hc
  have hx := h _ hh
  rw [update_idem,← joint_dirac _ _ _ ha,update_eq_self] at hx
  exact hx

end Game
end SG
end
end

/-! ## GameTheory.Components.Cell -/
section
/-! Finite components of the profiles staying in a designated set.
Equality of components is expressed by all relatively clopen tests.
Every profile is joined to each of its supported pure tuples by the
independent coordinatewise mixture. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG

theorem Part.path {X : Type} [TopologicalSpace X] {q P : X → Prop} (h : Part q P)
    {f : unitInterval → X} (hf : Continuous f) (hq : ∀ t, q (f t)) : P (f 0) ↔ P (f 1) := by
  let U := {t | P (f t)}
  have hp (t) : ∀ᶠ r in 𝓝 t, P (f r) ↔ P (f t) :=
    (hf.continuousAt.eventually (h _ (hq t))).mono fun _ hh => hh (hq _)
  have hc : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun t ht =>
        (hp t).mono fun _ hh hu => ht (hh.mp hu)
    exact isOpen_iff_mem_nhds.mpr fun t ht => (hp t).mono fun _ hh => hh.mpr ht
  exact ⟨fun h => (show (1:unitInterval) ∈ U by rw [hc.eq_univ ⟨0,h⟩]; trivial),
    fun h => (show (0:unitInterval) ∈ U by rw [hc.eq_univ ⟨1,h⟩]; trivial)⟩

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
   [Fintype S] {G : Game S A} {s : S} {D B : Set S} {x y z : Profile A}
   {a b : Joint A} {C K : Set (Joint A)}

def Same (G : Game S A) (D : Set S) (s : S) (x y : Profile A) :=
  ∀ P, Part (G.Stays D s) P → (P x ↔ P y)

def component (G : Game S A) (D : Set S) (s : S) (x : Profile A) :=
  {a : Joint A | G.Pure D s a ∧ G.Same D s x (point a)}

def Cell (G : Game S A) (D : Set S) (s : S) (C : Set (Joint A)) :=
  ∃ x, G.Stays D s x ∧ C = G.component D s x

theorem Same.symm (h : G.Same D s x y) : G.Same D s y x :=
  fun _ hp => (h _ hp).symm

theorem Same.trans (h : G.Same D s x y) (h' : G.Same D s y z) : G.Same D s x z :=
  fun _ hp => (h _ hp).trans (h' _ hp)

theorem Same.mono (h : G.Same D s x y) (hd : D ⊆ B) : G.Same B s x y := by
  intro P hp
  apply h
  intro u hu
  exact (hp u (hu.mono hd)).mono fun _ hh hv => hh (hv.mono hd)

theorem Stays.same (h : G.Stays D s x) (he : Extends x y) : G.Same D s x y := by
  intro P hp
  have hh := hp.path (f := blend x y) (blend_continuous continuous_const continuous_const continuous_id)
    (fun t => h.sub ((extends_self x).blend he t))
  simpa using hh

theorem Stays.component (h : G.Stays D s x) : G.Cell D s (G.component D s x) := ⟨x,h,rfl⟩

theorem Stays.fits (h : G.Stays D s x) : Fits (G.component D s x) x :=
  fun _ ha => ⟨h _ ha,h.same (extend_point ha)⟩

theorem Same.eq (h : G.Same D s x y) : G.component D s x = G.component D s y := by
  ext a
  exact and_congr Iff.rfl ⟨fun ha => h.symm.trans ha,fun ha => h.trans ha⟩

theorem Stays.subset (G : Game S A) (s : S) (x : Profile A) (h : D ⊆ B) :
    G.component D s x ⊆ G.component B s x :=
  fun _ ha => ⟨fun _ ht => h (ha.1 _ ht),ha.2.mono h⟩

theorem Cell.pure (h : G.Cell D s C) (ha : a ∈ C) : G.Pure D s a := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ha.1

theorem Cell.stays (h : G.Cell D s C) (hx : Fits C x) : G.Stays D s x :=
  fun _ ha => h.pure (hx _ ha)

theorem Cell.nonempty (h : G.Cell D s C) : C.Nonempty := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨a,ha⟩ := (joint x).exists_pos
  exact ⟨a,hx.fits _ ha⟩

theorem Cell.of_support (h : G.Cell D s C) (hx : G.Stays D s x)
    (ha : a ∈ C) (ha' : 0 < (joint x).val a) : C = G.component D s x := by
  obtain ⟨y,hy,rfl⟩ := h
  exact (ha.2.trans (hx.same (extend_point ha')).symm).eq

theorem Cell.eq (h : G.Cell D s C) (hx : Fits C x) : C = G.component D s x := by
  obtain ⟨a,ha⟩ := (joint x).exists_pos
  exact h.of_support (h.stays hx) (hx _ ha) ha

theorem Cell.whole (h : G.Cell D s C) (hx : G.Stays D s x)
    (ha : a ∈ C) (ha' : 0 < (joint x).val a) : Fits C x :=
  h.of_support hx ha ha' ▸ hx.fits

theorem Cell.connected (h : G.Cell D s C) (hx : Fits C x) (hy : Fits C y) :
    G.Same D s x y := by
  obtain ⟨a,ha⟩ := (joint y).exists_pos
  have h' := hy a ha
  rw [h.eq hx] at h'
  exact h'.2.trans ((h.stays hy).same (extend_point ha)).symm

theorem Cell.unique (h : G.Cell D s C) (h' : G.Cell D s K)
    (hx : Fits C x) (hx' : Fits K x) : C = K := (h.eq hx).trans (h'.eq hx').symm

theorem Cell.sub (h : G.Cell D s C) (h' : G.Cell B s K) (hd : D ⊆ B)
    (hx : Fits C x) (hx' : Fits K x) : C ⊆ K := by
  rw [h.eq hx,h'.eq hx']
  exact Stays.subset _ _ _ hd

theorem Cell.part (h : G.Cell D s C) : Part (G.Stays D s) (Fits C) := by
  intro x hx
  obtain ⟨a,ha⟩ := (joint x).exists_pos
  filter_upwards [extends_near x] with y hy
  intro hs
  exact ⟨fun hf => hf.sub hy,fun hf => h.whole hs (hf _ ha) (hy.support ha)⟩

end Game
end SG
end
end

/-! ## GameTheory.Components.Box -/
section
/-! Rectangular components and restrictions with at most one controller. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {C K : Set (Joint A)} {x y : Profile A} {a c : Joint A} {i : I} {b : A i}

def options (C : Set (Joint A)) (i : I) : Set (A i) := {b | ∃ a ∈ C, a i = b}

def Rectangular (C : Set (Joint A)) := ∀ a, (∀ i, a i ∈ options C i) → a ∈ C

def Controller (C : Set (Joint A)) (i : I) := ∃ a ∈ C, ∃ b ∈ C, a i ≠ b i

def Thin (C : Set (Joint A)) := ∀ i j, Controller C i → Controller C j → i = j

theorem Fits.option (hx : Fits C x) (hb : 0 < (x i).val b) : b ∈ options C i := by
  obtain ⟨a,ha,he⟩ := supported_action hb
  exact ⟨a,hx _ ha,he⟩

theorem Rectangular.fits (h : Rectangular C) (hx : ∀ i b, 0 < (x i).val b → b ∈ options C i) :
    Fits C x := fun a ha => h a fun i => hx i _ (joint_pos_iff.mp ha i)

theorem Rectangular.force (h : Rectangular C) (hx : Fits C x) (hb : b ∈ options C i) :
    Fits C (SG.force x i b) := by
  apply h.fits
  intro j d hd
  by_cases hj : j = i
  · subst j
    by_cases he : d = b
    · exact he ▸ hb
    simp [SG.force,Law.dirac_ne he] at hd
  exact hx.option (by simpa only [SG.force,update_of_ne hj] using hd)

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem Thin.sub (h : Thin C) (hk : K ⊆ C) : Thin K := by
  have hm {i} : Controller K i → Controller C i :=
    fun ⟨a,ha,c,hc,he⟩ => ⟨a,hk ha,c,hk hc,he⟩
  exact fun _ _ hi hj => h _ _ (hm hi) (hm hj)

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem Thin.fixed (h : Thin C) (hi : Controller C i) (ha : a ∈ C)
    (hc : c ∈ C) {j : I} (hj : j ≠ i) : a j = c j := by
  by_contra he
  exact hj (h j i ⟨a,ha,c,hc,he⟩ hi)

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem Thin.rect (h : Thin C) (hne : C.Nonempty) : Rectangular C := by
  obtain ⟨a,ha⟩ := hne
  intro c hc
  by_cases he : c = a
  · exact he ▸ ha
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  obtain ⟨d,hd,hdi⟩ := hc i
  have hu : Controller C i := ⟨d,hd,a,ha,hdi.symm ▸ hi⟩
  suffices c = d from this ▸ hd
  funext j
  by_cases hj : j = i
  · subst j; exact hdi.symm
  obtain ⟨b,hb,hbj⟩ := hc j
  exact hbj.symm.trans (h.fixed hu hb hd hj)

theorem fixed_action (hi : ¬Controller C i) (hx : Fits C x) (ha : a ∈ C) :
    x i = Law.dirac (a i) := by
  apply Law.eq_dirac_of_support
  intro b hb
  obtain ⟨d,hd,rfl⟩ := hx.option hb
  exact by_contra fun he => hi ⟨d,hd,a,ha,he⟩

theorem fixed_rivals (h : Thin C) (hi : Controller C i) (hx : Fits C x) (hy : Fits C y)
    (j : I) (hj : j ≠ i) : x j = y j := by
  obtain ⟨a,ha⟩ := (joint x).exists_pos
  have hn : ¬ Controller C j := fun hc => hj (h j i hc hi)
  exact (fixed_action hn hx (hx _ ha)).trans (fixed_action hn hy (hx _ ha)).symm

def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩

omit [Fintype I] [DecidableEq I] in
theorem half_extends (x y : Profile A) :
    Extends (blend x y half) x ∧ Extends (blend x y half) y := by
  constructor <;> intro i b hb <;> simp only [blend,half,Law.mix] <;>
    linarith [(x i).nn b,(y i).nn b]

omit [Fintype I] [DecidableEq I] in
theorem blend_pos {t : unitInterval} (hb : 0 < (blend x y t i).val b) :
    0 < (x i).val b ∨ 0 < (y i).val b := by
  by_contra! hn
  simp [blend,Law.mix,le_antisymm hn.1 ((x i).nn b),le_antisymm hn.2 ((y i).nn b)] at hb

namespace Game
variable [Fintype S] {G : Game S A} {D B : Set S} {s : S}

theorem Stays.adjacent (hx : G.Stays D s x) (hy : G.Stays D s y)
    (he : ∀ j, j ≠ i → x j = y j) : G.Same D s x y := by
  have hw : G.Stays D s (blend x y half) := by
    intro d hd
    have hh (j) (hj : j ≠ i) : 0 < (x j).val (d j) ∧ 0 < (y j).val (d j) := by
      have hp := blend_pos (joint_pos_iff.mp hd j)
      rw [he j hj] at hp ⊢
      exact ⟨or_self_iff.mp hp,or_self_iff.mp hp⟩
    rcases blend_pos (joint_pos_iff.mp hd i) with h|h
    · apply hx d (joint_pos_iff.mpr ?_)
      intro j
      by_cases hj : j = i
      · subst j; exact h
      exact (hh j hj).1
    apply hy d (joint_pos_iff.mpr ?_)
    intro j
    by_cases hj : j = i
    · subst j; exact h
    exact (hh j hj).2
  exact (hw.same (half_extends x y).1).symm.trans (hw.same (half_extends x y).2)

theorem Cell.force (h : G.Cell D s C) (hx : Fits C x) (hy : G.Stays D s (SG.force x i b)) :
    Fits C (SG.force x i b) := by
  have he := (h.stays hx).adjacent (i := i) hy
    (fun j hj => by simp only [SG.force,update_of_ne hj])
  rw [h.eq hx,he.eq]
  exact hy.fits

theorem Cell.force_option (h : G.Cell D s C) (hx : Fits C x) (hy : G.Stays D s (SG.force x i b)) :
    b ∈ options C i := (h.force hx hy).option (by simp [SG.force])

theorem Cell.force_iff (h : G.Cell D s C) (hr : Rectangular C) (hx : Fits C x) :
    G.Stays D s (SG.force x i b) ↔ b ∈ options C i :=
  ⟨h.force_option hx,fun hb => h.stays (hr.force hx hb)⟩

theorem thin_same (h : Thin C) (hx : Fits C x) (hy : Fits C y)
    (hs : G.Stays D s x) (ht : G.Stays D s y) : G.Same D s x y := by
  by_cases he : x = y
  · subst y; exact fun _ _ => Iff.rfl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hc : Controller C i := by
    by_contra hn
    obtain ⟨a,ha⟩ := (joint x).exists_pos
    exact hi ((fixed_action hn hx (hx _ ha)).trans (fixed_action hn hy (hx _ ha)).symm)
  exact hs.adjacent ht (fixed_rivals h hc hx hy)

theorem Cell.restrict (h : G.Cell D s C) (ht : Thin C) (hb : B ⊆ D)
    (hx : Fits C x) (hs : G.Stays B s x) :
    G.component B s x = {a ∈ C | G.Pure B s a} := by
  ext a
  constructor
  · intro ha
    have he := Stays.subset G s x hb ha
    rw [← h.eq hx] at he
    exact ⟨he,ha.1⟩
  intro ha
  exact ⟨ha.2,thin_same ht hx (fits_point.mpr ha.1) hs (stays_point.mpr ha.2)⟩

end Game
end SG
end
end

/-! ## GameTheory.Components.Rectangle -/
section
/-! Absence of minimal joint exits forces a product of action sets.
The argument uses the relative clopen definition of components. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {i : I} {b : A i} {a : Joint A} {J : Finset I}

omit [Fintype I] in
theorem Extends.supported_force (h : Extends y x) (hb : 0 < (y i).val b) :
    Extends y (SG.force x i b) := by
  intro j c hc
  by_cases hj : j = i
  · subst j
    by_cases he : c = b
    · exact he ▸ hb
    simp [SG.force,Law.dirac_ne he] at hc
  exact h j c (by simpa only [SG.force,update_of_ne hj] using hc)

omit [Fintype I] in
theorem replace_force (x : Profile A) (a : Joint A) (i : I) (J : Finset I) :
    replaceAt x a (insert i J) = force (replaceAt x a J) i (a i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceAt,force]
  simp [replaceAt,force,hj,update_of_ne]

theorem replace_univ (x : Profile A) (a : Joint A) :
    replaceAt x a Finset.univ = point a := by funext i; simp [replaceAt,point]

namespace Game
variable [Fintype S] {G : Game S A} {s : S} {D : Set S} {C : Set (Joint A)}

theorem Stays.exit_of (hx : G.Stays D s x) (hy : ¬ G.Stays D s (replaceAt x a J)) :
    ∃ K ⊆ J, G.Exit D s x K a := by
  let F := J.powerset.filter (fun K => ¬ G.Stays D s (replaceAt x a K))
  obtain ⟨K,hK,hmin⟩ := F.exists_min_image Finset.card
    ⟨J,mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),hy⟩⟩
  have hh := mem_filter.mp hK
  have hKJ := mem_powerset.mp hh.1
  refine ⟨K,hKJ,?_,hh.2,?_⟩
  · by_contra! he
    apply hh.2
    rw [Finset.not_nonempty_iff_eq_empty.mp he,replace_empty]; exact hx
  intro B hb
  by_contra hn
  exact (Finset.card_lt_card hb).not_le (hmin B
    (mem_filter.mpr ⟨mem_powerset.mpr (hb.1.trans hKJ),hn⟩))

def NoJoint (G : Game S A) (D : Set S) (s : S) (x : Profile A) :=
  ∀ J a, G.Exit D s x J a → ∃ i, J = {i}

theorem NoJoint.combine (h : G.NoJoint D s x) (hx : G.Stays D s x)
    (ha : ∀ i ∈ J, G.Stays D s (force x i (a i))) :
    G.Stays D s (replaceAt x a J) := by
  by_contra hn
  obtain ⟨K,hK,he⟩ := hx.exit_of hn
  obtain ⟨j,rfl⟩ := h K a he
  exact he.leaves (by rw [replace_single]; exact ha j (hK (mem_singleton_self _)))

theorem NoJoint.extend (h : G.NoJoint D s x) (hy : G.Stays D s y)
    (he : Extends y x) (hb : G.Stays D s (force x i b)) : G.Stays D s (force y i b) := by
  apply stays_force_iff.mpr
  intro d hd
  apply stays_point.mp
  rw [← replace_univ x]
  apply h.combine (hy.sub he)
  intro j _
  by_cases hj : j = i
  · subst j; simpa using hb
  rw [update_of_ne hj]
  exact hy.sub (he.supported_force (joint_pos_iff.mp hd j))

theorem Cell.staying (h : G.Cell D s C) (hn : ∀ x, Fits C x → G.NoJoint D s x)
    (hx : Fits C x) (hb : b ∈ options C i) : G.Stays D s (SG.force x i b) := by
  obtain ⟨a,ha,rfl⟩ := hb
  have he : Part (G.Stays D s) (fun y => Fits C y ∧ G.Stays D s (SG.force y i (a i))) := by
    apply h.part.localize
    intro u hu
    filter_upwards [extends_near u] with y hy
    intro h'
    exact ⟨fun hw => hw.sub (hy.force _ _), (hn u hu.2).extend h'.1 hy⟩
  have hp := fits_point.mpr ha
  exact ((h.connected hx hp _ he).mpr ⟨hp,by
    rw [SG.force,point_update,update_eq_self]; exact h.stays hp⟩).2

theorem Cell.rect (h : G.Cell D s C) (hn : ∀ x, Fits C x → G.NoJoint D s x) :
    Rectangular C := by
  intro a ha
  obtain ⟨d,hd⟩ := h.nonempty
  have hf (J : Finset I) : Fits C (replaceAt (point d) a J) := by
    induction J using Finset.induction_on with
    | empty => simpa using fits_point.mpr hd
    | @insert i J hi ih =>
      rw [replace_force]
      exact h.force ih (h.staying hn ih (ha i))
  exact fits_point.mp (by rw [← replace_univ (point d)]; exact hf _)

theorem Cell.noJoint (h : G.Cell D s C) (hr : Rectangular C) (hx : Fits C x) :
    G.NoJoint D s x := by
  intro J a e
  by_contra hn
  apply e.leaves
  apply h.stays
  apply hr.fits
  intro j b hb
  by_cases hj : j ∈ J
  · have hs := e.minimal {j} (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hj,fun he => hn ⟨j,he.symm⟩⟩)
    rw [replace_single] at hs
    by_cases he : b = a j
    · exact he ▸ h.force_option hx hs
    simp [replaceAt,hj,Law.dirac_ne he] at hb
  exact hx.option (by simpa only [replaceAt,if_neg hj] using hb)

end Game
end SG
end
end

/-! ## GameTheory.Selection.Feasible -/
section
/-! Comparison gains. The notation 'change' denotes H in the selection
section, and V uses the original limiting security vector. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] (G : Game S A) {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x : Profile A} {i : I} {b : A i} {q : Law S} {h η : ℝ} {l : Filter Z}

def change (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (x : Profile A) :=
  G.earn s x (fill D v z) - v

def V (s : S) (x : Profile A) := G.earn s x G.level - G.level s

structure Feasible (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (x : Profile A) : Prop where
  stays : G.Stays D s x
  best : ∀ i b, G.change D s v z (force x i b) i ≤ 0

structure Deter (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (x : Profile A) : Prop where
  stays : G.Stays D s x
  strict : ∀ i b, ¬G.Stays D s (force x i b) → G.change D s v z (force x i b) i < 0

def Eligible (D : Set S) (s : S) (x : Profile A) (i : I) :=
  (∀ b, G.V s (force x i b) i ≤ 0) ∧
    ∀ b, ¬ G.Stays D s (force x i b) → G.V s (force x i b) i < 0

def Guarded (s : S) (x : Profile A) (i : I) :=
  G.V s x i = 0 ∧ ∀ j, j ≠ i → ∀ b, 0 ≤ G.V s (force x j b) i

theorem leave_limit (D : Set S) (s : S) {y : Z → Profile A} (hx : Tendsto y l (𝓝 x)) :
    Tendsto (fun k => G.leave D s (y k)) l (𝓝 (G.leave D s x)) :=
  Law.tendsto_fixed (G.trans_limit s hx) _

theorem leave_unit (D : Set S) (s : S) (x : Profile A) : G.leave D s x ∈ Icc (0:ℝ) 1 :=
  (G.trans s x).rate_unit _

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem fill_limit (D : Set S) {w : Z → I → ℝ} {u : Z → S → I → ℝ}
    (hv : Tendsto w l (𝓝 v)) (hz : Tendsto u l (𝓝 z)) :
    Tendsto (fun k => fill D (w k) (u k)) l (𝓝 (fill D v z)) := by
  apply tendsto_pi_nhds.mpr
  intro t
  by_cases ht : t ∈ D
  · simpa only [fill_in ht] using hv
  simp only [fill_out ht]
  exact tendsto_pi_nhds.mp hz t

theorem change_limit (D : Set S) (s : S) {w : Z → I → ℝ} {u : Z → S → I → ℝ}
    {y : Z → Profile A} (hv : Tendsto w l (𝓝 v)) (hz : Tendsto u l (𝓝 z))
    (hx : Tendsto y l (𝓝 x)) :
    Tendsto (fun k => G.change D s (w k) (u k) (y k)) l (𝓝 (G.change D s v z x)) :=
  (G.earn_limit s hx (fill_limit _ hv hz)).sub hv

theorem V_limit (s : S) {y : Z → Profile A} (hx : Tendsto y l (𝓝 x)) :
    Tendsto (fun k => G.V s (y k)) l (𝓝 (G.V s x)) :=
  (G.earn_limit s hx tendsto_const_nhds).sub_const _

theorem change_avg (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (x : Profile A) (i j : I) :
    (x i).avg (fun b => G.change D s v z (force x i b) j) = G.change D s v z x j := by
  simp only [change,Pi.sub_apply,earn,Law.sub,Law.const]
  rw [← trans_expand]

theorem V_avg (s : S) (x : Profile A) (i j : I) :
    (x i).avg (fun b => G.V s (force x i b) j) = G.V s x j := by
  simp only [V,Pi.sub_apply,earn,Law.sub,Law.const]
  rw [← trans_expand]

variable {G}

theorem Stays.zero (hs : G.Stays D s x) (v : I → ℝ) (z : S → I → ℝ) :
    G.change D s v z x = 0 := sub_eq_zero.mpr (hs.earn (fun _ ht => fill_in ht))

theorem depart_change (hp : (G.trans s x).Depart D h q) (v : I → ℝ) (z : S → I → ℝ) :
    G.change D s v z x = h • (q.vector z - v) := by
  change (G.trans s x).vector (fill D v z) - v = _
  rw [hp.earn,add_sub_cancel_left]

theorem feasible_iff : G.Feasible D s v z x ↔ G.Stays D s x ∧ G.Nash s x (fill D v z) := by
  constructor
  · intro h
    refine ⟨h.stays, fun j a => ?_⟩
    rw [h.stays.earn (v := v) (fun _ ht => fill_in ht)]
    exact sub_nonpos.mp (h.best j a)
  rintro ⟨hs,hn⟩
  refine ⟨hs,fun j a => sub_nonpos.mpr ?_⟩
  exact (hn j a).trans_eq (congrFun (hs.earn (fun _ ht => fill_in ht)) j)

theorem Deter.feasible (h : G.Deter D s v z x) : G.Feasible D s v z x := by
  refine ⟨h.stays,fun j a => ?_⟩
  by_cases he : G.Stays D s (force x j a)
  · simp only [he.zero,Pi.zero_apply,le_refl]
  exact (h.strict j a he).le

theorem feasible_closed (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) :
    IsClosed {x | G.Feasible D s v z x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬G.Feasible D s v z x at hx
  by_cases hs : G.Stays D s x
  · have hh : ¬∀ i b, G.change D s v z (force x i b) i ≤ 0 := fun h => hx ⟨hs,h⟩
    push_neg at hh
    obtain ⟨i,b,hb⟩ := hh
    have ht := tendsto_pi_nhds.mp (G.change_limit D s (tendsto_const_nhds (x:=v))
      (tendsto_const_nhds (x:=z)) (force_limit (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)) i b)) i
    filter_upwards [ht.eventually (lt_mem_nhds hb)] with y hy
    exact fun hf => hy.not_le (hf.best i b)
  filter_upwards [(G.stays_closed D s).isOpen_compl.mem_nhds hs] with y hy
  exact fun hf => hy hf.stays

theorem Deter.near (h : G.Deter D s v z x) (hn : G.NoJoint D s x) :
    ∀ᶠ y in 𝓝 x, G.Stays D s y → G.Deter D s v z y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i b, ¬G.Stays D s (force x i b) →
      G.change D s v z (force y i b) i < 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro b
    by_cases hb : G.Stays D s (force x i b)
    · exact Eventually.of_forall fun _ hh => (hh hb).elim
    have ht := tendsto_pi_nhds.mp (G.change_limit D s (tendsto_const_nhds (x:=v))
      (tendsto_const_nhds (x:=z)) (force_limit (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)) i b)) i
    exact (ht.eventually (gt_mem_nhds (h.strict i b hb))).mono fun _ hh _ => hh
  filter_upwards [he,extends_near x] with y hy hyx
  exact fun hs => ⟨hs,fun i b hb => hy i b (fun hh => hb (hn.extend hs hyx hh))⟩

theorem feasible_part (he : ∀ x, G.Feasible D s v z x → G.Deter D s v z x ∧ G.NoJoint D s x) :
    Part (G.Stays D s) (G.Feasible D s v z) := by
  intro x _
  by_cases hf : G.Feasible D s v z x
  · obtain ⟨hd,hn⟩ := he _ hf
    exact (hd.near hn).mono fun _ hy hs => iff_of_true (hy hs).feasible hf
  filter_upwards [(G.feasible_closed D s v z).isOpen_compl.mem_nhds hf] with y hy
  exact fun _ => iff_of_false hy hf

end SG.Game
end
end

/-! ## GameTheory.Selection.Gap -/
section
/-! The price comparison at the lower boundary, including the uniform
strict gain per unit of departure at interior prices. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x : Profile A} {i : I} {η ε : ℝ}

def Floor (G : Game S A) (η : ℝ) (s : S) (v : I → ℝ) (i : I) :=
  v i = G.level s i - η/8

def Margin (G : Game S A) (D : Set S) (η : ℝ) (z : S → I → ℝ) :=
  ∀ t ∉ D, ∀ i, G.level t i - η/8 < z t i

def Cap (G : Game S A) (s : S) (η : ℝ) (v : I → ℝ) (x : Profile A) :=
  G.Test G.level s x v (η/8)

theorem Feasible.cap (h : G.Feasible D s v z x) (hη : 0 ≤ η) (hd : D ⊆ Tᶜ)
    (hv : G.InAll D η v) (hz : G.Prices T η z) : G.Cap s η v x := by
  have ht := (feasible_iff.mp h).2.test (hz.fill hd hv) hη
  rw [h.stays.earn (v := v) (fun _ ht => fill_in ht)] at ht
  exact ht

theorem Cap.test (h : G.Cap s η v x) (hη : 0 ≤ η) : G.Test G.level s x v (η/2) :=
  test_iff.mpr fun i b => (test_iff.mp h i b).trans (add_le_add le_rfl (by linarith))

theorem Margin.uniform (h : G.Margin D η z) : ∃ ε : ℝ, 0 < ε ∧
    ∀ t ∉ D, ∀ i, ε ≤ z t i - (G.level t i - η/8) := by
  obtain ⟨d,hd,_,he⟩ := small_positive (fun a : S × I => z a.1 a.2 -
    (G.level a.1 a.2 - η/8)) zero_lt_one
  exact ⟨d,hd,fun t ht i => (he (t,i) (sub_pos.mpr (h t ht i))).le⟩

theorem Floor.max (h : G.Floor η s v i) (hv : G.InAll D η v) (t : S) (ht : t ∈ D) :
    G.level t i ≤ G.level s i := by
  have he : G.level t i - η/8 ≤ v i := (hv t ht).1 i
  rw [h] at he
  linarith

theorem Floor.gap (h : G.Floor η s v i) (hv : G.InAll D η v)
    (he : ∀ t ∉ D, ε ≤ z t i - (G.level t i - η/8)) (x : Profile A) :
    G.V s x i + ε * G.leave D s x ≤ G.change D s v z x i := by
  let p := G.trans s x
  let f := fun t => G.level t i
  let g := fun t => fill D v z t i
  let r := fun t => if t ∉ D then (1:ℝ) else 0
  have hh : p.avg (fun t => f t - G.level s i + ε * r t) ≤ p.avg (fun t => g t - v i) := by
    apply p.mono
    intro t
    by_cases ht : t ∈ D
    · simp only [f,g,r,fill_in ht,if_neg (not_not.mpr ht),mul_zero,add_zero,sub_self]
      exact sub_nonpos.mpr (h.max hv t ht)
    simp only [f,g,r,fill_out ht,if_pos ht,mul_one]
    unfold Floor at h
    linarith [he t ht]
  rw [Law.add,Law.sub,Law.const,Law.mul,Law.sub,Law.const] at hh
  exact hh

theorem Floor.weak (h : G.Floor η s v i) (hv : G.InAll D η v)
    (hz : G.Prices T η z) (hη : 0 ≤ η) (x : Profile A) :
    G.V s x i ≤ G.change D s v z x i := by
  simpa only [zero_mul,add_zero] using h.gap hv (ε:=0) (z:=z)
    (fun t _ => by linarith [hz.floor hη t i]) x

theorem Floor.strong (h : G.Floor η s v i) (hv : G.InAll D η v)
    (hz : G.Margin D η z) (hx : ¬ G.Stays D s x) :
    G.V s x i < G.change D s v z x i := by
  obtain ⟨ε,hε,he⟩ := hz.uniform
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hε (leave_pos.mpr hx)))
    (h.gap hv (fun t ht => he t ht i) x)

theorem Floor.eligible (h : G.Floor η s v i) (hv : G.InAll D η v)
    (hz : G.Margin D η z) (hf : G.Feasible D s v z x) : G.Eligible D s x i := by
  have hn (b) (hb : ¬G.Stays D s (force x i b)) : G.V s (force x i b) i < 0 :=
    lt_of_lt_of_le (h.strong hv hz hb) (hf.best _ _)
  refine ⟨fun b => ?_,hn⟩
  by_cases hb : G.Stays D s (force x i b)
  · exact sub_nonpos.mpr ((G.trans s (force x i b)).upper_pos
      (fun t ht => h.max hv t (hb.support ht)))
  exact (hn b hb).le

variable [∀ i, Nonempty (A i)]

theorem V_nonneg (hg : G.Normal) (s : S) (x : Profile A) (i : I) :
    ∃ b, 0 ≤ G.V s (force x i b) i := by
  obtain ⟨b,hb⟩ := lower_level hg s x i
  refine ⟨b,sub_nonneg.mpr ?_⟩
  unfold earn
  rw [trans_avg]
  exact hb

theorem V_bound (hg : G.Normal) (s : S) (x : Profile A) (i : I) : |G.V s x i| ≤ 1 := by
  have h := (G.trans s x).range (fun t => level_within hg t i)
  change G.earn s x G.level i ∈ Icc (0:ℝ) 1 at h
  exact abs_sub_le_iff.mpr ⟨by linarith [h.2,(level_within hg s i).1],
    by linarith [h.1,(level_within hg s i).2]⟩

theorem change_bound (H : G.Obstruction T η) (hs : s ∈ D)
    (hv : G.InAll D η v) (hz : G.Prices T η z) (x : Profile A) (i : I) :
    |G.change D s v z x i| ≤ G.leave D s x := by
  by_cases he : G.Stays D s x
  · simp [he.zero,leave_zero.mpr he]
  have hp := Law.depart (leave_pos.mpr he)
  rw [depart_change hp,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp.pos]
  apply mul_le_of_le_one_right hp.pos.le
  let q := (G.trans s x).outside D
  have ha := q.range (fun t => show z t i ∈ Icc (0:ℝ) 1 from by
    by_cases ht : t ∈ T
    · rw [hz.final _ ht]; exact level_within H.bounded.normal t i
    exact (H.core_inside (hz.live t ht)).2 i)
  have hb := (H.core_inside (hv s hs)).2 i
  change |q.avg (fun t => z t i) - v i| ≤ 1
  exact abs_sub_le_iff.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩

end SG.Game
end
end

/-! ## GameTheory.Selection.Minimum -/
section
/-! Isolation of staying equilibria at a local minimum, and strict
descent for binding and joint exits. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x : Profile A} {i : I} {η w : ℝ} {C : Smoothing I η} {B : Set (Joint A)}

def LocalMin (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (v : I → ℝ) :=
  ∀ᶠ y in 𝓝 v, y ∈ G.innerBox s η → G.W T C s v ≤ G.W T C s y

def Critical (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (v : I → ℝ) :=
  Constrained (G.W T C s) (fun i => G.level s i - η/8) (fun _ => 7/8) v

structure Site (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (v : I → ℝ) (z : S → I → ℝ) : Prop where
  obs : G.Obstruction T η
  live : D ⊆ Tᶜ
  mem : s ∈ D
  box : G.InAll D η v
  prices : G.Prices T η z
  equal : ∀ t ∈ D, G.W T C t v = G.W T C s v
  cheap : ∀ t ∉ T, t ∉ D → G.W T C t (z t) < G.W T C s v

structure Pit (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (v : I → ℝ) (z : S → I → ℝ) : Prop extends G.Site T C D s v z where
  margin : G.Margin D η z
  least : G.LocalMin T C s v

theorem Bottom.pit (h : G.Bottom T C v w) (H : G.Obstruction T η) (hs : s ∉ T) :
    G.Pit T C Tᶜ s v (G.constant T v) := by
  refine ⟨⟨H,Set.Subset.rfl,hs,h.member,h.prices,
    fun t ht => (h.value t ht).trans (h.value s hs).symm,fun t ht h' => (h' ht).elim⟩,?_,?_⟩
  · intro t ht i
    have ht' : t ∈ T := by_contra ht
    rw [h.prices.final t ht']
    linarith [H.pos]
  exact Eventually.of_forall fun _ hy => (h.value s hs).trans_le (h.least s hs _ hy)

theorem Site.filled (h : G.Site T C D s v z) : G.Prices T η (fill D v z) :=
  h.prices.fill h.live h.box

theorem Site.cap (h : G.Site T C D s v z) (hf : G.Feasible D s v z x) : G.Cap s η v x :=
  hf.cap h.obs.pos.le h.live h.box h.prices

theorem Site.upper (h : G.Site T C D s v z) (t : S) (ht : t ∉ T) :
    G.W T C t (fill D v z t) ≤ G.W T C s v := by
  by_cases he : t ∈ D
  · rw [fill_in he,h.equal _ he]
  rw [fill_out he]
  exact (h.cheap t ht he).le

theorem Site.rigid (h : G.Site T C D s v z) (t : S) (ht : t ∉ T)
    (he : G.W T C t (fill D v z t) = G.W T C s v) : t ∈ D := by
  by_contra hn
  rw [fill_out hn] at he
  exact (h.cheap t ht hn).ne he

variable [∀ i, Nonempty (A i)]

theorem LocalMin.critical (h : G.LocalMin T C s v) (H : G.Obstruction T η)
    (hv : v ∈ G.innerBox s η) : G.Critical T C s v :=
  constrained ((H.regular C s).differentiable (by norm_num) v) hv h

theorem Pit.critical (h : G.Pit T C D s v z) : G.Critical T C s v :=
  h.least.critical h.obs (h.box s h.mem)

theorem Site.stays (h : G.Site T C D s v z) (hn : G.Nash s x (fill D v z))
    (he : G.W T C s v ≤ G.W T C s (G.earn s x (fill D v z))) : G.Stays D s x := by
  have ht := hn.transfer h.obs C (h.live h.mem) h.filled
  apply G.stays_iff.mpr
  intro t hp
  have hr := ht.rigid h.obs.pos (h.obs.lower C (h.live h.mem) (h.box s h.mem))
    (fun t _ hh => h.upper t hh) he hp
  exact h.rigid t hr.1 hr.2.2

theorem Pit.part (h : G.Pit T C D s v z) :
    Part (fixed (G.stageMap s (fill D v z))) (G.Stays D s) := by
  intro x _
  by_cases hs : G.Stays D s x
  · have ht : Tendsto (fun y => G.earn s y (fill D v z)) (𝓝 x) (𝓝 v) := by
      have he := G.earn_limit s (tendsto_id : Tendsto id (𝓝 x) (𝓝 x))
        (tendsto_const_nhds (x:=fill D v z))
      rw [hs.earn (v := v) (fun _ hh => fill_in hh)] at he
      exact he
    filter_upwards [ht.eventually h.least] with y hy
    intro hf
    have hn := G.stage_fixed.mp hf
    exact iff_of_true (h.stays hn (hy (hn.inner h.obs h.filled))) hs
  filter_upwards [(G.stays_closed D s).isOpen_compl.mem_nhds hs] with y hy
  exact fun _ => iff_of_false hy hs

theorem Pit.cell (h : G.Pit T C D s v z) (hb : G.Cell D s B) :
    Part (fixed (G.stageMap s (fill D v z))) (Fits B) :=
  (h.part.localize (fun x hx => hb.part x hx.2 |>.mono fun _ he hy => he hy.2)).congr
    (fun _ _ => ⟨And.right,fun hf => ⟨hb.stays hf,hf⟩⟩)

theorem Site.descent (h : G.Site T C D s v z) (hx : G.Cap s η v x)
    {J : Finset I} {a : Joint A} (he : G.Exit D s x J a)
    (hm : G.Matches s x J a (fill D v z) v) :
    fderiv ℝ (G.W T C s) v (G.change D s v z (replaceAt x a J)) < 0 := by
  have hd := he.at_inner he.departs h.obs C h.live h.mem (fun _ ht => fill_in ht)
    h.filled (hx.test h.obs.pos.le) hm h.equal
  have hh := hd.strict h.obs.pos (h.obs.lower C (h.live h.mem) (h.box s h.mem))
    (fun t _ ht => h.upper t ht) (by
      intro hall
      obtain ⟨t,ht⟩ := ((G.trans s (replaceAt x a J)).outside D).exists_pos
      exact he.departs.out t ht (h.rigid t (hall t ht).1 (hall t ht).2.2))
  rw [Law.vector_fill he.departs.out] at hh
  rw [depart_change he.departs,map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg he.departs.pos hh

end SG.Game
end
end

/-! ## GameTheory.Expansion.Multi -/
section
/-! Multi-affine functionals of independent profiles. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I B S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {F H : Profile A → ℝ}

def Multi (F : Profile A → ℝ) := ∀ (x : Profile A) (i : I) (u : Law (A i)),
  F (update x i u) = u.avg (fun b => F (force x i b))

namespace Multi

omit [Fintype I] in
theorem const (r : ℝ) : Multi (A:=A) (fun _ => r) :=
  fun _ _ _ => (Law.const _ _).symm

theorem joint (f : Joint A → ℝ) : Multi (fun x => (SG.joint x).avg f) :=
  fun _ _ _ => joint_update _ _ _ _

omit [Fintype I] in
theorem add (h : Multi F) (k : Multi H) : Multi (fun x => F x + H x) := by
  intro x i u
  dsimp only
  rw [h x i u,k x i u,Law.add]

omit [Fintype I] in
theorem sub (h : Multi F) (k : Multi H) : Multi (fun x => F x - H x) := by
  intro x i u
  dsimp only
  rw [h x i u,k x i u,Law.sub]

omit [Fintype I] in
theorem mul (c : ℝ) (h : Multi F) : Multi (fun x => c * F x) := by
  intro x i u
  dsimp only
  rw [h x i u,Law.mul]

omit [Fintype I] in
theorem sum (s : Finset B) {f : B → Profile A → ℝ} (h : ∀ b, Multi (f b)) :
    Multi (fun x => ∑ b ∈ s, f b x) := by
  intro x i u
  dsimp only
  rw [u.sum s (fun b d => f b (force x i d))]
  exact sum_congr rfl fun b _ => h b _ _ _

omit [Fintype I] in
theorem at_value (h : Multi F) (x : Profile A) (i : I) :
    F x = (x i).avg (fun b => F (force x i b)) := by
  simpa only [update_eq_self] using h x i (x i)

omit [Fintype I] in
theorem mix (h : Multi F) (x : Profile A) (i : I) (p q : Law (A i)) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) :
    F (update x i (p.mix q r hr)) = (1-r)*F (update x i p) + r*F (update x i q) := by
  rw [h x i _,Law.mix_avg,h x i p,h x i q]

omit [Fintype I] in
theorem at_update (h : Multi F) (i : I) (p : Law (A i)) :
    Multi (fun x => F (update x i p)) := by
  intro x j u
  dsimp only
  by_cases hj : j = i
  · subst j
    simp only [force,update_idem,Law.const]
  rw [update_comm hj,h (update x i p) j u]
  apply Law.cong
  intro b _
  rw [force,force,update_comm hj]

omit [Fintype I] in
theorem at_force (h : Multi F) (i : I) (b : A i) :
    Multi (fun x => F (force x i b)) := h.at_update _ _

omit [Fintype I] in
theorem bernstein (h : Multi F) (x : Profile A) (a : Joint A) (J : Finset I)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    F (pulse x a J r) =
      ∑ K ∈ J.powerset, r^K.card*(1-r)^(J.card-K.card)*F (replaceAt x a K) := by
  induction J using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i J hi ih =>
    have he : update (pulse x a J r) i (x i) = pulse x a J r := by
      conv_lhs => arg 3; rw [show x i = pulse x a J r i from (if_neg hi).symm]
      exact update_eq_self _ _
    rw [pulse_insert x a i J hr,h.mix,he]
    change (1-r)*F (pulse x a J r) + r*F (force (pulse x a J r) i (a i)) = _
    rw [force_pulse x a hi,ih x,ih (force x i (a i)),sum_powerset_insert hi,mul_sum,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro K hK
      have hk := card_le_card (mem_powerset.mp hK)
      rw [card_insert_of_not_mem hi,show J.card + 1 - K.card = J.card - K.card + 1 by omega,
        pow_succ]
      ring
    apply sum_congr rfl
    intro K hK
    have hk : i ∉ K := fun h => hi (mem_powerset.mp hK h)
    rw [card_insert_of_not_mem hi,card_insert_of_not_mem hk,Nat.add_sub_add_right,
      replace_insert,pow_succ]
    ring

end Multi

namespace Game
variable [Fintype S] (G : Game S A)
theorem multi_trans (s : S) (f : S → ℝ) : Multi (fun x => (G.trans s x).avg f) :=
  fun x i p => G.trans_update s x i p f

theorem multi_leave (D : Set S) (s : S) : Multi (G.leave D s) :=
  G.multi_trans s _

theorem multi_V (s : S) (i : I) : Multi (fun x => G.V s x i) :=
  (G.multi_trans s (fun t => G.level t i)).sub (Multi.const _)

theorem multi_change (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (i : I) :
    Multi (fun x => G.change D s v z x i) :=
  (G.multi_trans s (fun t => fill D v z t i)).sub (Multi.const _)

end Game
end SG
end
end

/-! ## GameTheory.Expansion.Spikes -/
section
/-! Every sufficiently close profile is a mixture over small
independent substitutions of its own supported pure tuples. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {F : Profile A → ℝ} {r : ℝ}

theorem Law.split_mix [Fintype S] (p q : Law S) (hr : r ∈ Ioc (0:ℝ) 1)
    (hh : ∀ b, (1-r)*p.val b ≤ q.val b) :
    ∃ u, q = p.mix u r (Ioc_subset_Icc_self hr) ∧ ∀ b, 0 < u.val b → 0 < q.val b := by
  have h := hr.1
  let u : Law S := ⟨fun b => (q.val b - (1-r)*p.val b)/r,
    fun b => div_nonneg (sub_nonneg.mpr (hh b)) h.le, by
      rw [← sum_div,sum_sub_distrib,← mul_sum,p.mass,q.mass]
      field_simp⟩
  refine ⟨u,?_,?_⟩
  · apply Subtype.ext
    funext b
    simp only [u,mix]
    field_simp
  intro b hb
  have hh' := sub_pos.mp ((lt_div_iff₀ h).mp hb |>.trans_eq' (zero_mul _).symm)
  exact lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hr.2) (p.nn b)) hh'

omit [DecidableEq I] in
theorem mix_near (x : Profile A) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ y in 𝓝 x, ∀ i b, (1-r)*(x i).val b ≤ (y i).val b := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  by_cases hb : 0 < (x i).val b
  · have hc : Continuous (fun y : Profile A => (y i).val b) :=
      (continuous_apply b).comp (continuous_subtype_val.comp (continuous_apply i))
    have ht : (1-r)*(x i).val b < (x i).val b := by linarith [mul_pos hr.1 hb]
    exact (hc.continuousAt.eventually (lt_mem_nhds ht)).mono fun _ hh => hh.le
  rw [le_antisymm (not_lt.mp hb) ((x i).nn b),mul_zero]
  exact Eventually.of_forall fun y => (y i).nn _

theorem Multi.spike (h : Multi F) (hr : r ∈ Ioc (0:ℝ) 1)
    (hh : ∀ i b, (1-r)*(x i).val b ≤ (y i).val b)
    (hp : ∀ a, 0 < (SG.joint y).val a → 0 ≤ F (pulse x a univ r)) : 0 ≤ F y := by
  have hr' := Ioc_subset_Icc_self hr
  let P (J : Finset I) (a : Joint A) : Profile A :=
    fun i => if i ∈ J then (x i).mix (Law.dirac (a i)) r hr' else y i
  suffices ∀ J, (∀ a, 0 < (SG.joint y).val a → 0 ≤ F (P J a)) → 0 ≤ F y by
    apply this univ
    intro a ha
    have he : P univ a = pulse x a univ r := by funext i; simp [P,pulse,hr']
    rw [he]; exact hp a ha
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro he
    obtain ⟨a,ha⟩ := (SG.joint y).exists_pos
    simpa [P] using he a ha
  | @insert i J hi ih =>
    intro he
    apply ih
    intro a ha
    obtain ⟨u,hu,hs⟩ := (x i).split_mix (y i) hr (hh i)
    let g (p : Law (A i)) := F (update (P J a) i p)
    have eq : F (P J a) = g (y i) := by
      have hh : y i = P J a i := (if_neg hi).symm
      unfold g
      rw [show update (P J a) i (y i) = P J a from
        (congrArg (update (P J a) i) hh).trans (update_eq_self _ _)]
    rw [eq,hu]
    unfold g
    rw [h.mix,h _ i u,← Law.mul,← u.const ((1-r)*F (update (P J a) i (x i))),← Law.add]
    apply Law.lower_pos
    intro b hb
    have hh : 0 < (SG.joint y).val (update a i b) :=
      ((extends_self y).supported_force (hs b hb)).support (joint_force_pos ha i b)
    have heq : P (insert i J) (update a i b) =
        update (P J a) i ((x i).mix (Law.dirac b) r hr') := by
      funext j
      by_cases hj : j = i
      · subst j; simp [P]
      simp [P,hj,update_of_ne]
    have hh' := he _ hh
    rw [heq,h.mix] at hh'
    exact hh'

theorem Multi.near (h : Multi F) (x : Profile A) (U : Joint A → Prop)
    (hp : ∀ a, U a → ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ F (pulse x a univ r)) :
    ∀ᶠ y in 𝓝 x, (∀ a, 0 < (SG.joint y).val a → U a) → 0 ≤ F y := by
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a, U a → 0 ≤ F (pulse x a univ r) := by
    apply eventually_all.mpr
    intro a
    by_cases ha : U a
    · exact (hp a ha).mono fun _ h _ => h
    exact Eventually.of_forall fun _ hh => (ha hh).elim
  obtain ⟨r,hr,hw⟩ := (hs.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact (mix_near x hw).mono fun _ hy hu => h.spike hw hy (fun a ha => hr _ (hu a ha))

end SG
end
end

/-! ## GameTheory.Expansion.Leading -/
section
/-! A sign test using the first nonzero terms of the substitution
polynomial. The same lemma applies to forced moves and weighted
departure tests. -/
noncomputable section
open Set Filter Topology Finset
open scoped Classical
namespace SG
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x : Profile A} {F : Profile A → ℝ} {U : Joint A → Prop}

omit [Fintype I] [DecidableEq I] in
theorem first_terms (J : Finset I) (f : Finset I → ℝ)
    (hf : ∀ K, (∀ B, B ⊂ K → f B = 0) → 0 ≤ f K) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ ∑ K ∈ J.powerset, r^K.card * (1-r)^(J.card-K.card) * f K := by
  let W := J.powerset.filter (fun K => f K ≠ 0)
  by_cases he : W.Nonempty
  · obtain ⟨M,hm,hle⟩ := W.exists_min_image Finset.card he
    have h₁ := mem_filter.mp hm
    have h₂ := mem_powerset.mp h₁.1
    have hzero (K) (hk : K ⊆ J) (hl : K.card < M.card) : f K = 0 := by
      by_contra hn
      exact hl.not_le (hle _ (mem_filter.mpr ⟨mem_powerset.mpr hk,hn⟩))
    have hpos (K) (hk : K ⊆ J) (hl : K.card ≤ M.card) : 0 ≤ f K :=
      hf K fun B hb => hzero B (hb.1.trans hk) ((Finset.card_lt_card hb).trans_le hl)
    let g (r : ℝ) := ∑ K ∈ J.powerset, r^(K.card-M.card)*(1-r)^(J.card-K.card)*f K
    have hc : Continuous g := by unfold g; fun_prop
    have hg : 0 < g 0 := by
      refine sum_pos' (fun K hk => ?_) ⟨M,h₁.1,?_⟩
      · by_cases hl : K.card ≤ M.card
        · exact mul_nonneg (mul_nonneg (by positivity) (by norm_num))
            (hpos K (mem_powerset.mp hk) hl)
        rw [zero_pow (Nat.sub_pos_of_lt (not_le.mp hl)).ne',zero_mul,zero_mul]
      simpa using (hpos M h₂ le_rfl).lt_of_ne h₁.2.symm
    have ht : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      hc.continuousAt.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds hg)] with r hr hh
    have heq : (∑ K ∈ J.powerset, r^K.card*(1-r)^(J.card-K.card)*f K) = r^M.card * g r := by
      unfold g
      rw [mul_sum]
      apply sum_congr rfl
      intro K hk
      by_cases hl : M.card ≤ K.card
      · rw [← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le hl]
      rw [hzero _ (mem_powerset.mp hk) (not_le.mp hl),mul_zero,mul_zero,mul_zero]
    rw [heq]
    exact (mul_pos (pow_pos (show 0 < r from hr) _) hh).le
  have hz (K) (hk : K ∈ J.powerset) : f K = 0 := by
    by_contra hn
    exact he ⟨K,mem_filter.mpr ⟨hk,hn⟩⟩
  exact Eventually.of_forall fun _ => le_of_eq (sum_eq_zero fun K hk => by rw [hz K hk,mul_zero]).symm

theorem Multi.first (h : Multi F)
    (hf : ∀ a, U a → ∀ J, (∀ K, K ⊂ J → F (replaceAt x a K) = 0) →
      0 ≤ F (replaceAt x a J)) :
    ∀ᶠ y in 𝓝 x, (∀ a, 0 < (SG.joint y).val a → U a) → 0 ≤ F y := by
  apply h.near
  intro a ha
  filter_upwards [first_terms univ (fun J => F (replaceAt x a J)) (hf a ha),
    Ioc_mem_nhdsGT zero_lt_one] with r hr hr'
  rw [h.bernstein x a univ (Ioc_subset_Icc_self hr')]
  exact hr

theorem Multi.first_event (h : Multi F) (E : Profile A → Prop)
    (hz : ∀ y, ¬ E y → F y = 0)
    (hf : ∀ a, U a → ∀ J, E (replaceAt x a J) →
      (∀ K, K ⊂ J → ¬E (replaceAt x a K)) → 0 < F (replaceAt x a J)) :
    ∀ᶠ y in 𝓝 x, (∀ a, 0 < (SG.joint y).val a → U a) → 0 ≤ F y := by
  apply h.first
  intro a ha J hJ
  by_cases he : E (replaceAt x a J)
  · let W := J.powerset.filter (fun K => E (replaceAt x a K))
    obtain ⟨K,hK,hmin⟩ := W.exists_min_image Finset.card
      ⟨J,mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),he⟩⟩
    obtain ⟨hk,hk'⟩ := mem_filter.mp hK
    have hs := mem_powerset.mp hk
    have hh := hf a ha K hk' (fun B hb hn => (Finset.card_lt_card hb).not_le
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hb.1.trans hs),hn⟩)))
    by_cases heq : K = J
    · subst K; exact hh.le
    exact (hh.ne' (hJ K (Finset.ssubset_iff_subset_ne.mpr ⟨hs,heq⟩))).elim
  exact (hz _ he).ge

end SG
end
end

/-! ## GameTheory.Expansion.Exit -/
section
/-! Quantitative inequalities near staying products. For the forced
version the error term is proportional to the unforced rate. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x : Profile A} {F P : Profile A → ℝ} {U : Joint A → Prop} {J : Finset I}
  {i : I} {b : A i} {a : Joint A}

theorem Multi.rate (h : Multi F) (hp : Multi P) (E : Profile A → Prop)
    (hu : ∀ y, P y ≤ 1) (hz : ∀ y, ¬ E y → F y = 0 ∧ P y = 0)
    (hf : ∀ a, U a → ∀ J, E (replaceAt x a J) →
      (∀ K, K ⊂ J → ¬E (replaceAt x a K)) → 0 < F (replaceAt x a J)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, (∀ a, 0 < (SG.joint y).val a → U a) →
      c * P y ≤ F y := by
  obtain ⟨c,hc,_,hh⟩ := small_positive (fun p : Joint A × Finset I =>
    F (replaceAt x p.1 p.2)) zero_lt_one
  refine ⟨c,hc,?_⟩
  have hf' := (h.sub (hp.mul c)).first_event (x:=x) (U:=U) E (by
    intro y hy
    simp only [(hz y hy).1,(hz y hy).2,mul_zero,sub_self]) (by
      intro a ha J he hJ
      exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hc.le (hu _))
        (hh (a,J) (hf a ha J he hJ))))
  exact hf'.mono fun _ hy ha => sub_nonneg.mp (hy ha)

omit [Fintype I] in
theorem replace_update_out (x : Profile A) (a : Joint A) (b : A i) (hi : i ∉ J) :
    replaceAt x (update a i b) J = replaceAt x a J := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceAt,hi]
  simp only [replaceAt,update_of_ne hj]

omit [Fintype I] in
theorem replace_update_in (x : Profile A) (a : Joint A) (b : A i) (J : Finset I) :
    replaceAt x (update a i b) (insert i J) = force (replaceAt x a J) i b := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceAt,force]
  simp [replaceAt,force,hj,update_of_ne]

namespace Game
variable [Fintype S] {G : Game S A} {D : Set S} {s : S}

theorem expand_exit (hx : G.Stays D s x) (h : Multi F)
    (hz : ∀ y, G.Stays D s y → F y = 0)
    (hf : ∀ a, U a → ∀ J, G.Exit D s x J a → 0 < F (replaceAt x a J)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, (∀ a, 0 < (joint y).val a → U a) →
      c * G.leave D s y ≤ F y := by
  apply h.rate (G.multi_leave D s) (fun y => ¬G.Stays D s y)
    (fun y => (G.leave_unit D s y).2)
    (fun y hy => ⟨hz y (not_not.mp hy),leave_zero.mpr (not_not.mp hy)⟩)
  intro a ha J he hm
  apply hf a ha J
  refine ⟨?_,he,fun K hk => not_not.mp (hm K hk)⟩
  by_contra hn
  exact he (by rw [Finset.not_nonempty_iff_eq_empty.mp hn,replace_empty]; exact hx)

theorem forced_exit (hs : G.Stays D s (force x i b))
    (hl : ¬G.Stays D s (force (replaceAt x a J) i b))
    (hu : ∀ K, K ⊆ J → G.Stays D s (replaceAt x a K))
    (hm : ∀ K, K ⊂ J → G.Stays D s (force (replaceAt x a K) i b)) :
    G.Exit D s x (insert i J) (update a i b) ∧ ∀ j, insert i J ≠ {j} := by
  have hh : G.Exit D s x (insert i J) (update a i b) := by
    refine ⟨insert_nonempty _ _,by rw [replace_update_in]; exact hl,?_⟩
    intro K hk
    by_cases hi : i ∈ K
    · have hsub : K.erase i ⊂ J := by
        constructor
        · intro j hj
          obtain ⟨h₁,h₂⟩ := mem_erase.mp hj
          exact (mem_insert.mp (hk.1 h₂)).resolve_left h₁
        intro h'
        exact hk.2 (Finset.insert_subset hi (h'.trans (erase_subset _ _)))
      have heq := replace_update_in x a b (K.erase i)
      rw [insert_erase hi] at heq
      rw [heq]
      exact hm _ hsub
    rw [replace_update_out _ _ _ hi]
    apply hu
    intro j hj
    exact (mem_insert.mp (hk.1 hj)).resolve_left (fun he => hi (he ▸ hj))
  refine ⟨hh,fun j hj => ?_⟩
  have he : i = j := mem_singleton.mp (hj ▸ mem_insert_self _ _)
  subst j
  apply hh.leaves
  rw [hj,replace_single,update_self]
  exact hs

theorem expand_forced (hs : G.Stays D s (force x i b)) (h : Multi F)
    (hz : ∀ y, G.Stays D s y → F y = 0)
    (hf : ∀ J a, G.Exit D s x J a → (∀ j, J ≠ {j}) → 0 < F (replaceAt x a J)) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ᶠ y in 𝓝 x,
      c * G.leave D s (force y i b) ≤ F (force y i b) + M * G.leave D s y := by
  obtain ⟨m,hm,hM⟩ := finite_bound (fun p : Joint A × Finset I =>
    let y := replaceAt x p.1 p.2;
    -F (force y i b) / G.leave D s y)
  let M := m + 1
  let E := fun y => ¬G.Stays D s y ∨ ¬G.Stays D s (force y i b)
  have hE (y) : ¬E y ↔ G.Stays D s y ∧ G.Stays D s (force y i b) := by simp [E]
  have H := ((h.at_force i b).add ((G.multi_leave D s).mul M)).rate (x:=x) (U:=fun _ => True)
    ((G.multi_leave D s).at_force i b) E (fun _ => (G.leave_unit _ _ _).2)
    (by
      intro y hy
      obtain ⟨hy,hf'⟩ := (hE _).mp hy
      simp only [leave_zero.mpr hy,hz _ hf',leave_zero.mpr hf',mul_zero,add_zero,and_self]) (by
      intro a _ J he hh
      by_cases hn : G.Stays D s (replaceAt x a J)
      · have hu (K) (hk : K ⊆ J) : G.Stays D s (replaceAt x a K) := by
          by_cases heq : K = J
          · subst K; exact hn
          exact ((hE _).mp (hh K (Finset.ssubset_iff_subset_ne.mpr ⟨hk,heq⟩))).1
        obtain ⟨hx,hj⟩ := forced_exit hs (Or.resolve_left he (not_not.mpr hn)) hu
          (fun K hk => ((hE _).mp (hh K hk)).2)
        rw [leave_zero.mpr hn,mul_zero,add_zero,← replace_update_in]
        exact hf _ _ hx hj
      have hp := leave_pos.mpr hn
      have hb := (div_le_iff₀ hp).mp (hM (a,J))
      dsimp only at hb
      unfold M
      linarith)
  obtain ⟨c,hc,he⟩ := H
  exact ⟨c,M,hc,by unfold M; linarith,he.mono fun _ hy => hy (fun _ _ => trivial)⟩

end Game
end SG
end
end

/-! ## GameTheory.Expansion.Gradient -/
section
/-! The departure estimate obtained by applying the expansion to the
negative directional derivative of the smooth cost. -/
noncomputable section
open Set Filter Topology Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y : Profile A} {i : I} {b : A i} {η w d : ℝ} {C : Smoothing I η}
  {a : Joint A} {J : Finset I}

def decrease (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (v : I → ℝ) (z : S → I → ℝ) (x : Profile A) :=
  -fderiv ℝ (G.W T C s) v (G.change D s v z x)

def scaleGrad (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (v : I → ℝ) :=
  ∑ i, |grad (G.W T C s) v i|

def Binds (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ)
    (x y : Profile A) :=
  ∀ i b, 0 < (y i).val b → G.change D s v z (force x i b) i = 0

theorem scaleGrad_nn : 0 ≤ G.scaleGrad T C s v :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem multi_decrease : Multi (G.decrease T C D s v z) := by
  have he : G.decrease T C D s v z = fun x =>
      ∑ i, (-grad (G.W T C s) v i) * G.change D s v z x i := by
    funext x
    simp only [decrease,deriv_axes,← sum_neg_distrib,neg_mul,mul_comm]
  rw [he]
  exact Multi.sum _ (fun i => (G.multi_change D s v z i).mul _)

theorem Stays.decrease_zero (h : G.Stays D s x) :
    G.decrease T C D s v z x = 0 := by rw [decrease,h.zero,map_zero,neg_zero]

theorem Exit.matches (e : G.Exit D s x J a) (hj : ∀ i, J ≠ {i}) :
    G.Matches s x J a (fill D v z) v := by
  intro i hi
  have hs := e.minimal {i} (Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr hi,(hj i).symm⟩)
  rw [replace_single] at hs
  exact congrFun (hs.earn (fun _ ht => fill_in ht)) i

theorem matches_of (h : ∀ i, G.change D s v z (force x i (a i)) i = 0) :
    G.Matches s x J a (fill D v z) v := fun i _ => sub_eq_zero.mp (h i)

theorem Critical.bound (hc : G.Critical T C s v) (hv : v ∈ G.innerBox s η)
    (hd : 0 ≤ d) {u : I → ℝ}
    (hl : ∀ i, G.Floor η s v i → -d ≤ u i) (hu : ∀ i, v i = 7/8 → u i ≤ 0) :
    -fderiv ℝ (G.W T C s) v u ≤ G.scaleGrad T C s v * d := by
  rw [deriv_axes,scaleGrad,← sum_neg_distrib,sum_mul]
  apply sum_le_sum
  intro i _
  have hm : G.level s i - η/8 ≤ v i := hv.1 i
  have hp : v i ≤ 7/8 := hv.2 i
  let g := grad (G.W T C s) v i
  change -(u i * g) ≤ |g| * d
  rcases lt_trichotomy 0 g with hg|hg|hg
  · have hi : G.Floor η s v i := (hm.eq_of_not_lt (fun h => hg.not_le (hc.minus i h))).symm
    rw [abs_of_pos hg]
    linarith [mul_le_mul_of_nonneg_right (hl i hi) hg.le]
  · rw [← hg,mul_zero,neg_zero,abs_zero,zero_mul]
  have hi := hp.eq_of_not_lt (fun h => hg.not_le (hc.plus i h))
  exact (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos (hu i hi) hg.le)).trans
    (mul_nonneg (abs_nonneg g) hd)

variable [∀ i, Nonempty (A i)]

theorem Site.bound (h : G.Site T C D s v z) (hc : G.Critical T C s v) (hd : 0 ≤ d)
    (hl : ∀ i, G.Floor η s v i → -d ≤ G.change D s v z y i) :
    G.decrease T C D s v z y ≤ G.scaleGrad T C s v * d := by
  apply hc.bound (h.box s h.mem) hd hl
  intro i hi
  exact sub_nonpos.mpr (((G.trans s y).upper fun t => h.filled.upper h.obs t i).trans_eq hi.symm)

theorem Site.loss (h : G.Site T C D s v z) (hc : G.Critical T C s v)
    (hx : G.Cap s η v x) (e : G.Exit D s x J a)
    (hm : G.Matches s x J a (fill D v z) v) :
    ∃ i, G.Floor η s v i ∧ G.change D s v z (replaceAt x a J) i < 0 := by
  by_contra! hn
  have hh := h.bound (y:=replaceAt x a J) hc le_rfl (by simpa only [neg_zero] using hn)
  rw [decrease,mul_zero,neg_nonpos] at hh
  exact (h.descent hx e hm).not_le hh

theorem Site.expansion (h : G.Site T C D s v z) (hx : G.Feasible D s v z x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, G.Binds D s v z x y →
      c * G.leave D s y ≤ G.decrease T C D s v z y := by
  let U := fun a : Joint A => ∀ i, G.change D s v z (force x i (a i)) i = 0
  obtain ⟨c,hc,he⟩ := expand_exit (U:=U) hx.stays (multi_decrease (C:=C) (T:=T) (v:=v) (z:=z)
    (D:=D) (s:=s) (G:=G)) (fun _ hy => hy.decrease_zero)
    (fun _ ha _ e => neg_pos.mpr (h.descent (h.cap hx) e (matches_of ha)))
  exact ⟨c,hc,he.mono fun _ hy hb => hy (fun _ ha i => hb i _ (joint_pos_iff.mp ha i))⟩

theorem Site.rate (h : G.Site T C D s v z) (hc : G.Critical T C s v)
    (hx : G.Feasible D s v z x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, G.Binds D s v z x y →
      ∀ d : ℝ, 0 ≤ d → (∀ i, G.Floor η s v i → -d ≤ G.change D s v z y i) →
      G.leave D s y ≤ M * d := by
  obtain ⟨c,hc',he⟩ := h.expansion hx
  refine ⟨G.scaleGrad T C s v / c,div_nonneg scaleGrad_nn hc'.le,?_⟩
  filter_upwards [he] with y hy
  intro hb d hd hl
  rw [div_mul_eq_mul_div,le_div_iff₀ hc',mul_comm (G.leave _ _ _)]
  exact (hy hb).trans (h.bound hc hd hl)

theorem Site.forced_rate (h : G.Site T C D s v z) (hc : G.Critical T C s v)
    (hx : G.Cap s η v x) (hs : G.Stays D s (force x i b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ∀ d : ℝ, 0 ≤ d →
      (∀ j, G.Floor η s v j → -d ≤ G.change D s v z (force y i b) j) →
      G.leave D s (force y i b) ≤ M * (d + G.leave D s y) := by
  obtain ⟨c,m,hc',hm,he⟩ := expand_forced hs (multi_decrease (C:=C) (T:=T) (v:=v) (z:=z)
    (D:=D) (s:=s) (G:=G)) (fun _ hy => hy.decrease_zero)
    (fun _ _ e hj => neg_pos.mpr (h.descent hx e (e.matches hj)))
  refine ⟨(G.scaleGrad T C s v + m)/c,div_nonneg (add_nonneg scaleGrad_nn hm) hc'.le,?_⟩
  filter_upwards [he] with y hy
  intro d hd hl
  rw [div_mul_eq_mul_div,le_div_iff₀ hc',mul_comm (G.leave _ _ _)]
  have hn := mul_nonneg (scaleGrad_nn (G:=G) (T:=T) (C:=C) (s:=s) (v:=v))
    (G.leave_unit D s y).1
  linarith [h.bound hc hd hl,mul_nonneg hm hd]

end SG.Game
end
end

/-! ## GameTheory.Selection.Guard -/
section
/-! A sequential variant of the protection against a single rival's
change. Each operation adds an unnormalized weight on one rival move.
At the candidate it subtracts precisely T times a squared shortfall.
The maximum of the modified comparison remains nonnegative because
the operation is a positive multiple of independent mixing by a rival. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
  {F : Profile A → ℝ} {i : I} {x : Profile A} {T : ℝ}

def Secures (i : I) (F : Profile A → ℝ) :=
  ∀ x, ∃ b, 0 ≤ F (force x i b)

namespace Shield

def weight (i : I) (x : Profile A) (T : ℝ) (e : Σ j, A j) (F : Profile A → ℝ) :=
  if e.1 = i then 0 else T * max 0 (-F (force x e.1 e.2))

def step (i : I) (x : Profile A) (T : ℝ) (e : Σ j, A j) (F : Profile A → ℝ)
    (y : Profile A) := F y + weight i x T e F * F (force y e.1 e.2)

def protect (i : I) (x : Profile A) (T : ℝ) (F : Profile A → ℝ) :
    List (Σ j, A j) → Profile A → ℝ
  | [] => F
  | e :: L => step i x T e (protect i x T F L)

variable {L : List (Σ j, A j)} {e : Σ j, A j}

theorem multi (i : I) (x : Profile A) (T : ℝ) (h : Multi F) (L : List (Σ j, A j)) :
    Multi (protect i x T F L) := by
  induction L with
  | nil => exact h
  | cons e L ih => exact ih.add ((ih.at_force _ _).mul _)

theorem weight_nn (ht : 0 ≤ T) : 0 ≤ weight i x T e F := by
  unfold weight
  split
  · exact le_rfl
  exact mul_nonneg ht (le_max_left _ _)

theorem step_secure (h : Multi F) (hs : Secures i F) (ht : 0 ≤ T) :
    Secures i (step i x T e F) := by
  by_cases he : e.1 = i
  · simpa only [Secures,step,weight,if_pos he,zero_mul,add_zero] using hs
  intro y
  let w := weight i x T e F
  have hw : 0 ≤ w := weight_nn ht
  have h₁ : 0 < 1+w := by linarith
  have hr : w/(1+w) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hw h₁.le,(div_le_iff₀ h₁).mpr (by linarith)⟩
  obtain ⟨b,hb⟩ := hs (update y e.1 ((y e.1).mix (Law.dirac e.2) _ hr))
  refine ⟨b,?_⟩
  rw [force,update_comm he,h.mix] at hb
  have heq : update (force y i b) e.1 (y e.1) = force y i b := by
    rw [force,update_comm (Ne.symm he),update_eq_self]
  change 0 ≤ (1-w/(1+w))*F (update (force y i b) e.1 (y e.1)) +
    w/(1+w)*F (force (force y i b) e.1 e.2) at hb
  rw [heq] at hb
  change 0 ≤ F (force y i b) + w * F (force (force y i b) e.1 e.2)
  field_simp at hb
  simpa only [zero_mul] using (le_div_iff₀ h₁).mp hb

theorem secure (x : Profile A) (ht : 0 ≤ T) (h : Multi F) (hs : Secures i F)
    (L : List (Σ j, A j)) : Secures i (protect i x T F L) := by
  induction L with
  | nil => exact hs
  | cons e L ih => exact step_secure (multi _ _ _ h L) ih ht

theorem continuous [TopologicalSpace Z] {u : Z → Profile A} {t : Z → ℝ}
    {f : Z → Profile A → ℝ} (i : I) (hu : Continuous u) (ht : Continuous t)
    (hf : ∀ y : Z → Profile A, Continuous y → Continuous fun k => f k (y k))
    (L : List (Σ j, A j)) (y : Z → Profile A) (hy : Continuous y) :
    Continuous fun k => protect i (u k) (t k) (f k) L (y k) := by
  induction L generalizing y with
  | nil => exact hf y hy
  | cons e L ih =>
    have hc {b : Z → Profile A} (hb : Continuous b) :
        Continuous fun k => force (b k) e.1 e.2 :=
      (continuous_update e.1).comp (hb.prodMk continuous_const)
    simp only [protect,step]
    apply (ih y hy).add
    apply Continuous.mul _ (ih _ (hc hy))
    by_cases he : e.1 = i
    · simp only [weight,if_pos he]; exact continuous_const
    simp only [weight,if_neg he]
    exact ht.mul (continuous_const.max (ih _ (hc hu)).neg)

theorem falls (ht : 0 ≤ T) : step i x T e F x ≤ F x := by
  unfold step
  apply add_le_of_nonpos_right
  by_cases hh : F (force x e.1 e.2) ≤ 0
  · exact mul_nonpos_of_nonneg_of_nonpos (weight_nn ht) hh
  simp only [weight,max_eq_left (neg_nonpos.mpr (not_le.mp hh).le),mul_zero,ite_self,
    zero_mul,le_refl]

theorem le (ht : 0 ≤ T) : protect i x T F L x ≤ F x := by
  induction L with
  | nil => exact le_rfl
  | cons e L ih => exact (falls ht).trans ih

theorem loss (he : e.1 ≠ i) :
    T * (max 0 (-F (force x e.1 e.2)))^2 ≤ F x - step i x T e F x := by
  unfold step weight
  rw [if_neg he]
  rcases le_total 0 (-F (force x e.1 e.2)) with h|h
  · rw [max_eq_right h]; exact le_of_eq (by ring)
  rw [max_eq_left h]; simp

end Shield
end SG
end
end

/-! ## GameTheory.Selection.Shortfall -/
section
/-! Uniform perturbation bounds for the sequential comparison. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Shield
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
  {F : Profile A → ℝ} {i : I} {x : Profile A} {T d : ℝ}
  {L : List (Σ j, A j)} {e : Σ j, A j}

theorem step_bound (i : I) (x y : Profile A) (e : Σ j, A j) (ht : 0 ≤ T)
    (hf : ∀ y, |F y| ≤ 2) : |step i x T e F y - F y| ≤ 4*T := by
  have hw : weight i x T e F ≤ 2*T := by
    unfold weight
    split
    · positivity
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (max_le (by norm_num)
      (le_trans (neg_le_abs _) (hf _))) ht
  rw [step,add_sub_cancel_left,abs_mul,abs_of_nonneg (weight_nn ht)]
  exact (mul_le_mul hw (hf _) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem difference (i : I) (x : Profile A) (ht : 0 ≤ T)
    (hf : ∀ y, |F y| ≤ 1) (hs : 4 * L.length * T ≤ 1) (y : Profile A) :
    |protect i x T F L y - F y| ≤ 4 * L.length * T := by
  induction L generalizing y with
  | nil => simp [protect]
  | cons e L ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hs ⊢
    have hl : 4 * L.length * T ≤ 1 := by linarith
    have hb (z) : |protect i x T F L z| ≤ 2 := by
      have hh := ih hl z
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).1,(abs_le.mp (hf z)).1],
        by linarith [(abs_le.mp hh).2,(abs_le.mp (hf z)).2]⟩
    refine (abs_sub_le _ (protect i x T F L y) _).trans ?_
    exact (add_le_add (step_bound i x y e ht hb) (ih hl y)).trans_eq (by ring)

theorem shortfall (ht : 0 < T) (hf : ∀ y, |F y| ≤ 1)
    (hs : 4 * L.length * T ≤ 1) (hd : 0 ≤ d)
    (hh : F x - protect i x T F L x ≤ T * d^2)
    (he : e ∈ L) (hne : e.1 ≠ i) :
    -d - 4 * L.length * T ≤ F (force x e.1 e.2) := by
  induction L with
  | nil => simp at he
  | cons a L ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hs ⊢
    have hl : 4 * L.length * T ≤ 1 := by linarith
    rcases List.mem_cons.mp he with rfl|he
    · let g := protect i x T F L
      have h₁ : T * (max 0 (-g (force x e.1 e.2)))^2 ≤ g x - step i x T e g x :=
        loss hne
      change F x - step i x T e g x ≤ _ at hh
      have h₂ : g x ≤ F x := le ht.le
      have h₃ : (max 0 (-g (force x e.1 e.2)))^2 ≤ d^2 :=
        le_of_mul_le_mul_left (by linarith : T * _ ≤ T * d^2) ht
      have h₄ : -g (force x e.1 e.2) ≤ d :=
        (le_max_right _ _).trans (by nlinarith [le_max_left 0 (-g (force x e.1 e.2))])
      have hb : g (force x e.1 e.2) - F (force x e.1 e.2) ≤ 4*L.length*T :=
        (abs_le.mp (difference i x ht.le hf hl _)).2
      linarith
    have hf' : protect i x T F (a::L) x ≤ protect i x T F L x := falls ht.le
    linarith [ih hl (by linarith) he]

variable [Fintype I]

def actions (A : I → Type) [∀ i, Fintype (A i)] := (Finset.univ : Finset (Σ i, A i)).toList

def size (A : I → Type) [∀ i, Fintype (A i)] : ℝ := 4 * (actions A).length

def compare (i : I) (x : Profile A) (T : ℝ) (F : Profile A → ℝ) :=
  protect i x T F (actions A)

omit [DecidableEq I] in
theorem size_nn (A : I → Type) [∀ i, Fintype (A i)] : 0 ≤ size A := by
  unfold size; positivity

theorem rival (ht : 0 < T) (hf : ∀ y, |F y| ≤ 1)
    (hs : size A * T ≤ 1) (hd : 0 ≤ d)
    (hh : F x - compare i x T F x ≤ T * d^2)
    {j : I} (hj : j ≠ i) (b : A j) :
    -d - size A * T ≤ F (force x j b) :=
  shortfall (e:=⟨j,b⟩) ht hf hs hd hh (by simp [actions]) hj

end SG.Shield
end
end

/-! ## GameTheory.Selection.Discount -/
section
/-! Discounted comparison, and a common upper bound on discounts at
each accuracy. The tolerance parameter is the fourth root of the
one used in the paper. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] (G : Game S A) {i : I} {s : S} {x : Profile A} {α t l : ℝ}

def reward (s : S) (x : Profile A) (i : I) := (joint x).avg (fun a => G.r s a i)

def adv (i : I) (α : ℝ) (s : S) (x : Profile A) :=
  (joint x).avg (fun a => α * G.r s a i + (1-α)*(G.q s a).avg (G.value i α)) -
    G.value i α s

theorem adv_eq (i : I) (α : ℝ) (s : S) (x : Profile A) :
    G.adv i α s x = α * G.reward s x i + (1-α)*(G.trans s x).avg (G.value i α) -
      G.value i α s := by
  rw [adv,Law.add,Law.mul,Law.mul,reward,trans_avg]

theorem multi_adv (i : I) (α : ℝ) (s : S) : Multi (G.adv i α s) :=
  (Multi.joint _).sub (Multi.const _)

theorem V_joint (s : S) (x : Profile A) (i : I) :
    G.V s x i = (joint x).avg (fun a => G.V s (point a) i) := by
  simp only [V,Pi.sub_apply,earn,trans_avg,joint_point,Law.dirac_avg,Law.sub,Law.const]

theorem adv_joint (i : I) (α : ℝ) (s : S) (x : Profile A) :
    G.adv i α s x = (joint x).avg (fun a => G.adv i α s (point a)) := by
  simp only [adv,joint_point,Law.dirac_avg,Law.sub,Law.const]

structure Tuning (t l : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 1
  disc : l ∈ Ioc (0:ℝ) t
  close : ∀ α ∈ Ioc (0:ℝ) l, ∀ i s (x : Profile A), |G.adv i α s x - G.V s x i| ≤ t^8
  levels : ∀ α ∈ Ioc (0:ℝ) l, ∀ i s, |G.value i α s - G.level s i| ≤ t^8

variable {G}

theorem Tuning.unit (h : G.Tuning t l) : l ∈ Ioc (0:ℝ) 1 :=
  ⟨h.disc.1,h.disc.2.trans h.small⟩

theorem Tuning.le (h : G.Tuning t l) (hα : α ∈ Ioc (0:ℝ) l) : α ∈ Ioc (0:ℝ) 1 :=
  ⟨hα.1,hα.2.trans h.unit.2⟩

theorem reward_range (hb : G.Normal) (s : S) (x : Profile A) (i : I) :
    G.reward s x i ∈ Icc (0:ℝ) 1 := (joint x).range (fun a => hb s a i)

variable [∀ i, Nonempty (A i)]

theorem adv_secure (hb : G.Normal) (hα : α ∈ Ioc (0:ℝ) 1) (i : I) (s : S) :
    Secures i (G.adv i α s) := by
  intro x
  obtain ⟨b,hh⟩ := ((value_spec hb i (Ioc_subset_Icc_self hα)).2 s).2 x
  exact ⟨b,sub_nonneg.mpr hh⟩

theorem adv_bound (hb : G.Normal) (hα : α ∈ Ioc (0:ℝ) 1) (i : I) (s : S) (x : Profile A) :
    |G.adv i α s x| ≤ 1 := by
  have hu := (value_spec hb i (Ioc_subset_Icc_self hα)).1
  have hr := reward_range hb s x i
  have ht := (G.trans s x).range hu
  have ha := hα.1.le
  have h₁ := sub_nonneg.mpr hα.2
  rw [adv_eq,abs_le]
  constructor
  · linarith [(hu s).2,mul_nonneg ha hr.1,mul_nonneg h₁ ht.1]
  linarith [(hu s).1,mul_le_mul_of_nonneg_left hr.2 ha,mul_le_mul_of_nonneg_left ht.2 h₁]

theorem adv_continuous [TopologicalSpace Z] (hb : G.Normal) (i : I) (s : S)
    {u : Z → ℝ} {y : Z → Profile A} (hu : Continuous u) (hy : Continuous y)
    (hu' : ∀ k, u k ∈ Ioc (0:ℝ) 1) :
    Continuous (fun k => G.adv i (u k) s (y k)) := by
  have hc (r) : Continuous (fun k => G.value i (u k) r) :=
    (value_continuous hb i r).comp_continuous hu hu'
  apply Continuous.sub _ (hc s)
  apply Law.continuous_avg (continuous_joint.comp hy)
  intro a
  exact (hu.mul continuous_const).add ((continuous_const.sub hu).mul
    (Law.continuous_avg continuous_const hc))

theorem adv_limit (hb : G.Normal) (i : I) (s : S) (x : Profile A) :
    Tendsto (fun a => G.adv i a s x) (𝓝[>] 0) (𝓝 (G.V s x i)) := by
  have hu := value_limit hb i
  have h : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := (G.trans s x).tendsto_avg (f:=G.value i) (g:=fun t => G.level t i) hu
  simp only [adv_eq]
  simpa only [zero_mul,sub_zero,one_mul,zero_add] using
    ((h.mul_const (G.reward s x i)).add ((tendsto_const_nhds (x:=(1:ℝ))).sub h |>.mul he)).sub
      (hu s)

theorem tuning (hb : G.Normal) (ht : t ∈ Ioc (0:ℝ) 1) : ∃ l, G.Tuning t l := by
  have hpos := pow_pos ht.1 8
  have hc : ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ i s a,
      |G.adv i α s (point a) - G.V s (point a) i| ≤ t^8 :=
    eventually_all.mpr fun i => eventually_all.mpr fun s => eventually_all.mpr fun a =>
      (Metric.tendsto_nhds.mp (adv_limit hb i s (point a)) _ hpos).mono fun _ hh =>
        (Real.dist_eq _ _ ▸ hh.le)
  have hl : ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ i s, |G.value i α s - G.level s i| ≤ t^8 :=
    eventually_all.mpr fun i => eventually_all.mpr fun s =>
      (Metric.tendsto_nhds.mp (value_limit hb i s) _ hpos).mono fun _ hh =>
        (Real.dist_eq _ _ ▸ hh.le)
  obtain ⟨d,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hc.and hl)
  change 0 < d at hd
  let l := min (d/2) t
  have he (a) (ha : a ∈ Ioc (0:ℝ) l) : a ∈ Ioo (0:ℝ) d :=
    ⟨ha.1,lt_of_le_of_lt (ha.2.trans (min_le_left _ _)) (by linarith)⟩
  refine ⟨l,ht.1,ht.2,⟨lt_min (half_pos hd) ht.1,min_le_right _ _⟩,?_,
    fun a ha => (hh (he a ha)).2⟩
  intro a ha i s x
  rw [adv_joint,V_joint,← Law.sub,abs_le]
  have hp := (hh (he a ha)).1 i s
  exact ⟨(joint x).lower (fun b => (abs_le.mp (hp b)).1),
    (joint x).upper (fun b => (abs_le.mp (hp b)).2)⟩

end SG.Game
end
end

/-! ## GameTheory.Selection.Compare -/
section
/-! The auxiliary comparisons used for selecting a representative.
At a floor add a fraction of H − V. Elsewhere turn the weight on H
on continuously as departure probability crosses [t, 2 t]. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG

def ramp (t p : ℝ) := min 1 (max 0 ((p-t)/t))

theorem ramp_unit (t p : ℝ) : ramp t p ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem ramp_zero {t p : ℝ} (ht : 0 < t) (hp : p ≤ t) : ramp t p = 0 := by
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) ht.le),
    min_eq_right zero_le_one]

theorem ramp_one {t p : ℝ} (ht : 0 < t) (hp : 2*t ≤ p) : ramp t p = 1 :=
  min_eq_left ((show (1:ℝ) ≤ (p-t)/t from (le_div_iff₀ ht).mpr (by linarith)).trans
    (le_max_right _ _))

namespace Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] (G : Game S A) [∀ i, Nonempty (A i)]
  {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y : Profile A} {i : I} {b : A i} {η α t l : ℝ} {C : Smoothing I η}

def peak (s : S) (x : Profile A) (i : I) := maximum (fun b => G.V s (force x i b) i)

def drive (η : ℝ) (s : S) (v : I → ℝ) (t : ℝ) (x : Profile A) (i : I) :=
  if G.Floor η s v i then t^4 else max (t^4) (Real.sqrt (G.peak s x i))

def guard (η : ℝ) (s : S) (v : I → ℝ) (t : ℝ) (x : Profile A) (i : I) (α : ℝ) :=
  Shield.compare i x (G.drive η s v t x i) (G.adv i α s)

def bonus (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η t : ℝ)
    (i : I) (y : Profile A) :=
  if G.Floor η s v i then (1-t)*(G.change D s v z y i - G.V s y i) else 0

def aux (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η t : ℝ) (x : Profile A)
    (i : I) (α : ℝ) (y : Profile A) :=
  G.guard η s v t x i α y + G.bonus D s v z η t i y

def key (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η t : ℝ) (x : Profile A)
    (i : I) (α : ℝ) (b : A i) :=
  let y := force x i b
  let r := if G.Floor η s v i then 0 else ramp t (G.leave D s y)
  let m := if G.Floor η s v i then 1 else t
  (1-r)*m*G.aux D s v z η t x i α y + r*G.change D s v z y i

def chooseMap (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η t : ℝ)
    (α : I → ℝ) (x : Profile A) :=
  adjust x (fun i b => G.key D s v z η t x i (α i) b + v i)

def Chooses (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η t : ℝ)
    (α : I → ℝ) (x : Profile A) :=
  ∀ i b, G.key D s v z η t x i (α i) b ≤ (x i).avg (G.key D s v z η t x i (α i))

theorem chooses_fixed {α : I → ℝ} :
    G.chooseMap D s v z η t α x = x ↔ G.Chooses D s v z η t α x := by
  simp only [chooseMap,adjust_fixed,Law.add,Law.const,add_le_add_iff_right,Chooses]

omit [∀ i, Nonempty (A i)] in
theorem multi_bonus : Multi (G.bonus D s v z η t i) := by
  unfold bonus
  by_cases hf : G.Floor η s v i
  · simp only [if_pos hf]
    exact ((G.multi_change D s v z i).sub (G.multi_V s i)).mul _
  simp only [if_neg hf]
  exact Multi.const _

theorem multi_aux : Multi (G.aux D s v z η t x i α) :=
  (Shield.multi _ _ _ (G.multi_adv i α s) _).add G.multi_bonus

theorem drive_ge : t^4 ≤ G.drive η s v t x i := by
  unfold drive; split
  · exact le_rfl
  exact le_max_left _ _

theorem V_peak (s : S) (x : Profile A) (i : I) : G.V s x i ≤ G.peak s x i := by
  rw [← V_avg _ _ _ i]
  exact (x i).upper (le_maximum _)

theorem peak_limit {L : Filter Z} {y : Z → Profile A} (s : S)
    (hy : Tendsto y L (𝓝 x)) (i : I) :
    Tendsto (fun k => G.peak s (y k) i) L (𝓝 (G.peak s x i)) :=
  continuous_maximum.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr
    fun b => tendsto_pi_nhds.mp (G.V_limit s (force_limit hy i b)) i)

theorem drive_limit {L : Filter Z} {y : Z → Profile A} {u : Z → ℝ} (s : S)
    (hy : Tendsto y L (𝓝 x)) (hu : Tendsto u L (𝓝 t)) (i : I) :
    Tendsto (fun k => G.drive η s v (u k) (y k) i) L (𝓝 (G.drive η s v t x i)) := by
  unfold drive
  split_ifs
  · exact hu.pow _
  exact (hu.pow 4).max (G.peak_limit s hy i).sqrt

variable {G}
theorem peak_nn (hb : G.Normal) (s : S) (x : Profile A) (i : I) : 0 ≤ G.peak s x i := by
  obtain ⟨b,hh⟩ := V_nonneg hb s x i
  exact hh.trans (le_maximum (fun b => G.V s (force x i b) i) b)

theorem Eligible.peak_zero (he : G.Eligible D s x i) (hb : G.Normal) :
    G.peak s x i = 0 := le_antisymm (maximum_le he.1) (peak_nn hb s x i)

theorem Eligible.drive_zero (he : G.Eligible D s x i) (hb : G.Normal) (η : ℝ) (v : I → ℝ) :
    G.drive η s v 0 x i = 0 := by simp [drive,he.peak_zero hb]

theorem drive_pos (ht : 0 < t) : 0 < G.drive η s v t x i :=
  (pow_pos ht 4).trans_le G.drive_ge

theorem Floor.key (h : G.Floor η s v i) :
    G.key D s v z η t x i α b = G.aux D s v z η t x i α (force x i b) := by
  simp [Game.key,h]

theorem key_low (h : ¬ G.Floor η s v i) (ht : 0 < t) (hp : G.leave D s (force x i b) ≤ t) :
    G.key D s v z η t x i α b = t * G.aux D s v z η t x i α (force x i b) := by
  simp [key,h,ramp_zero ht hp]

theorem key_high (h : ¬ G.Floor η s v i) (ht : 0 < t)
    (hp : 2*t ≤ G.leave D s (force x i b)) :
    G.key D s v z η t x i α b = G.change D s v z (force x i b) i := by
  simp [key,h,ramp_one ht hp]

omit [∀ i, Nonempty (A i)] in
theorem Site.bonus_nn (h : G.Site T C D s v z) (ht : t ≤ 1) (i : I) (y : Profile A) :
    0 ≤ G.bonus D s v z η t i y := by
  unfold bonus
  split
  next h' => exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (h'.weak h.box h.prices h.obs.pos.le y))
  exact le_rfl

end Game
end SG
end
end

/-! ## GameTheory.Selection.Parameters -/
section
/-! One-stage and limiting hypotheses on the parameters. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z Y : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y : Profile A} {i : I} {b : A i} {η t l : ℝ} {C : Smoothing I η} {α : I → ℝ}

def Parameters (G : Game S A) (t : ℝ) (α : I → ℝ) :=
  ∃ l, G.Tuning t l ∧ ∀ i, α i ∈ Ioc (0:ℝ) l

theorem Tuning.common (h : G.Tuning t l) : G.Parameters t (fun _ => l) :=
  ⟨l,h,fun _ => ⟨h.disc.1,le_rfl⟩⟩

theorem Parameters.small (h : G.Parameters t α) : t ∈ Ioc (0:ℝ) 1 :=
  let ⟨_,h,_⟩ := h
  ⟨h.pos,h.small⟩

theorem Parameters.unit (h : G.Parameters t α) (i : I) : α i ∈ Ioc (0:ℝ) 1 :=
  let ⟨_,h,ha⟩ := h
  h.le (ha i)

theorem Parameters.close (h : G.Parameters t α) (i : I) (s : S) (x : Profile A) :
    |G.adv i (α i) s x - G.V s x i| ≤ t^8 :=
  let ⟨_,h,ha⟩ := h
  h.close _ (ha i) i s x

structure Approach (G : Game S A) (L : Filter Z) (τ : Z → ℝ) (a : Z → I → ℝ) : Prop where
  zero : Tendsto τ L (𝓝 0)
  good : ∀ᶠ k in L, G.Parameters (τ k) (a k)

variable {L : Filter Z} {τ : Z → ℝ} {a : Z → I → ℝ} {u : Z → Profile A}

theorem Approach.comp (h : G.Approach L τ a) {l : Filter Y} {m : Y → Z} (hm : Tendsto m l L) :
    G.Approach l (τ ∘ m) (a ∘ m) := ⟨h.zero.comp hm,hm.eventually h.good⟩

theorem Approach.pos (h : G.Approach L τ a) : ∀ᶠ k in L, 0 < τ k :=
  h.good.mono fun _ hp => hp.small.1

theorem Approach.adv (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x)) (i : I) (s : S) :
    Tendsto (fun k => G.adv i (a k i) s (u k)) L (𝓝 (G.V s x i)) := by
  have hv := tendsto_pi_nhds.mp (G.V_limit s hu) i
  have ht : Tendsto (fun k => τ k ^ 8) L (𝓝 0) := by simpa using h.zero.pow 8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hv.sub ht : Tendsto (fun k => G.V s (u k) i - τ k^8) L _)
    (by simpa using hv.add ht : Tendsto (fun k => G.V s (u k) i + τ k^8) L _) ?_ ?_
  · exact h.good.mono fun k hp => by linarith [(abs_le.mp (hp.close i s (u k))).1]
  exact h.good.mono fun k hp => by linarith [(abs_le.mp (hp.close i s (u k))).2]

variable [∀ i, Nonempty (A i)]

def Chosen (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ)
    (η t : ℝ) (α : I → ℝ) (x : Profile A) (i : I) :=
  ∀ b, G.aux D s v z η t x i (α i) (force x i b) ≤ G.aux D s v z η t x i (α i) x

theorem Chooses.support (h : G.Chooses D s v z η t α x) (hb : 0 < (x i).val b) :
    G.key D s v z η t x i (α i) b = (x i).avg (G.key D s v z η t x i (α i)) :=
  (x i).on_support (h i) hb

theorem Chooses.floor (h : G.Chooses D s v z η t α x) (hf : G.Floor η s v i) :
    G.Chosen D s v z η t α x i := by
  intro b
  have he := h i b
  rw [show G.key D s v z η t x i (α i) = fun b => G.aux D s v z η t x i (α i) (force x i b) from funext fun _ => hf.key] at he
  rw [G.multi_aux.at_value x i]
  exact he

theorem Chosen.support (h : G.Chosen D s v z η t α x i) (hb : 0 < (x i).val b) :
    G.aux D s v z η t x i (α i) (force x i b) = G.aux D s v z η t x i (α i) x := by
  have he := (G.multi_aux (D:=D) (s:=s) (v:=v) (z:=z) (η:=η) (t:=t) (x:=x) (i:=i)
    (α:=α i)).at_value x i
  exact ((x i).on_support (fun b => (h b).trans_eq he) hb).trans he.symm

theorem Chosen.nonneg (h : G.Chosen D s v z η t α x i) (hs : G.Site T C D s v z)
    (hp : G.Parameters t α) : 0 ≤ G.aux D s v z η t x i (α i) x := by
  have hg : Secures i (G.guard η s v t x i (α i)) :=
    Shield.secure _ (drive_pos hp.small.1).le (G.multi_adv _ _ _)
      (adv_secure hs.obs.bounded.normal (hp.unit i) _ _) _
  obtain ⟨b,hb⟩ := hg x
  exact (add_nonneg hb (hs.bonus_nn hp.small.2 i _)).trans (h b)

theorem Chosen.discount (h : G.Chosen D s v z η t α x i) (hs : G.Site T C D s v z)
    (hp : G.Parameters t α) : 0 ≤ G.adv i (α i) s x + G.bonus D s v z η t i x :=
  (h.nonneg hs hp).trans (add_le_add (Shield.le (drive_pos hp.small.1).le) le_rfl)

theorem Chosen.shortfall (h : G.Chosen D s v z η t α x i) (hs : G.Site T C D s v z)
    (hp : G.Parameters t α) {d : ℝ} (hd : 0 ≤ d)
    (ht : Shield.size A * G.drive η s v t x i ≤ 1)
    (hu : G.adv i (α i) s x + G.bonus D s v z η t i x ≤ G.drive η s v t x i * d^2)
    {j : I} (hj : j ≠ i) (b : A j) :
    -d - Shield.size A * G.drive η s v t x i - t^8 ≤ G.V s (force x j b) i := by
  have hn := h.nonneg hs hp
  unfold aux guard at hn
  have he := Shield.rival (drive_pos (G:=G) hp.small.1)
    (adv_bound hs.obs.bounded.normal (hp.unit i) i s) ht hd
    (show G.adv i (α i) s x - G.guard η s v t x i (α i) x ≤ _ from by
      unfold guard; linarith) hj b
  linarith [(abs_le.mp (hp.close i s (force x j b))).2]

end SG.Game
end
end

/-! ## GameTheory.Selection.Limit -/
section
/-! Convergence of comparisons with the candidate varying at the same
time as the discounts. This also covers the switch at zero departure. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
  {L : Filter Z} {τ : Z → ℝ} {u w : Z → Profile A} {x y : Profile A} {r : ℝ}

theorem Shield.limit {f : Z → Profile A → ℝ} {F : Profile A → ℝ} (i : I)
    (hu : Tendsto u L (𝓝 x)) (ht : Tendsto τ L (𝓝 r))
    (hf : ∀ {w : Z → Profile A} {y : Profile A}, Tendsto w L (𝓝 y) →
      Tendsto (fun k => f k (w k)) L (𝓝 (F y)))
    (J : List (Σ i, A i)) (hw : Tendsto w L (𝓝 y)) :
    Tendsto (fun k => protect i (u k) (τ k) (f k) J (w k)) L (𝓝 (protect i x r F J y)) := by
  induction J generalizing w y with
  | nil => exact hf hw
  | cons e J ih =>
    simp only [protect,step]
    apply (ih hw).add
    apply Tendsto.mul _ (ih (force_limit hw _ _))
    by_cases he : e.1 = i
    · simp only [weight,if_pos he]; exact tendsto_const_nhds
    simp only [weight,if_neg he]
    exact ht.mul (tendsto_const_nhds.max (ih (force_limit hu _ _)).neg)

theorem Shield.zero (x : Profile A) (i : I) (F : Profile A → ℝ) (J : List (Σ j, A j)) :
    protect i x 0 F J = F := by
  induction J with
  | nil => rfl
  | cons e J ih => funext y; simp [protect,step,weight,ih]

omit [DecidableEq I] in
theorem ramp_limit {p f g : Z → ℝ} (hf : Tendsto f L (𝓝 0)) (hg : Tendsto g L (𝓝 0)) :
    Tendsto (fun k => (1-ramp (τ k) (p k))*f k + ramp (τ k) (p k)*g k) L (𝓝 0) := by
  refine (show Tendsto (fun k => min (f k) (g k)) L (𝓝 0) by simpa using hf.min hg).squeeze'
    (show Tendsto (fun k => max (f k) (g k)) L (𝓝 0) by simpa using hf.max hg) ?_ ?_
  · apply Eventually.of_forall
    intro k
    have hh := ramp_unit (τ k) (p k)
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (f k) (g k)) (sub_nonneg.mpr hh.2),
      mul_le_mul_of_nonneg_left (min_le_right (f k) (g k)) hh.1]
  apply Eventually.of_forall
  intro k
  have hh := ramp_unit (τ k) (p k)
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (f k) (g k)) (sub_nonneg.mpr hh.2),
    mul_le_mul_of_nonneg_left (le_max_right (f k) (g k)) hh.1]

namespace Game
variable [Fintype I] [Fintype S] [∀ i, Nonempty (A i)]
  {G : Game S A} {D : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {i : I} {η : ℝ} {a : Z → I → ℝ}

theorem Approach.guard (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x))
    (hw : Tendsto w L (𝓝 y)) (s : S) (i : I) :
    Tendsto (fun k => G.guard η s v (τ k) (u k) i (a k i) (w k)) L
      (𝓝 (Shield.compare i x (G.drive η s v 0 x i) (fun p => G.V s p i) y)) :=
  Shield.limit i hu (G.drive_limit s hu h.zero i) (fun he => h.adv he i s) _ hw

theorem Approach.guard_zero (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x))
    (hw : Tendsto w L (𝓝 y)) (hz : G.drive η s v 0 x i = 0) :
    Tendsto (fun k => G.guard η s v (τ k) (u k) i (a k i) (w k)) L (𝓝 (G.V s y i)) := by
  have he := h.guard (η:=η) (v:=v) hu hw s i
  rw [hz,Shield.compare,Shield.zero] at he
  exact he

theorem Approach.key (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x))
    (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η : ℝ) (i : I) (b : A i) :
    Tendsto (fun k => G.key D s v z η (τ k) (u k) i (a k i) b) L
      (𝓝 (G.change D s v z (force x i b) i)) := by
  have hw := force_limit hu i b
  have hc := tendsto_pi_nhds.mp (G.change_limit D s (tendsto_const_nhds (x:=v))
    (tendsto_const_nhds (x:=z)) hw) i
  by_cases hf : G.Floor η s v i
  · have hz : G.drive η s v 0 x i = 0 := by simp [drive,hf]
    have hh := (h.guard_zero hu hw hz).add ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub h.zero).mul
      (hc.sub (tendsto_pi_nhds.mp (G.V_limit s hw) i)))
    simp only [hf.key,aux,bonus,if_pos hf]
    simpa only [sub_zero,one_mul,add_sub_cancel] using hh
  by_cases hs : G.Stays D s (force x i b)
  · rw [hs.zero,Pi.zero_apply]
    rw [hs.zero,Pi.zero_apply] at hc
    have ht := h.zero.mul (h.guard (η:=η) (v:=v) hu hw s i)
    rw [zero_mul] at ht
    simp only [Game.key,if_neg hf,aux,bonus,add_zero,mul_assoc]
    exact ramp_limit ht hc
  have hh := h.zero.const_mul 2
  rw [mul_zero] at hh
  apply hc.congr'
  filter_upwards [h.pos,hh.eventually_lt (G.leave_limit D s hw) (leave_pos.mpr hs)] with k hk he
  exact (key_high hf hk he.le).symm

theorem Approach.map (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x))
    (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η : ℝ) :
    Tendsto (fun k => G.chooseMap D s v z η (τ k) (a k) (u k)) L
      (𝓝 (G.stageMap s (fill D v z) x)) := by
  let K := fun k i b => G.key D s v z η (τ k) (u k) i (a k i) b + v i
  have ht : Tendsto K L (𝓝 (G.compare s x (fill D v z))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro b
    simpa only [K,change,Pi.sub_apply,sub_add_cancel,compare] using
      (h.key hu D s v z η i b).add_const (v i)
  have hc : Continuous (fun w : Profile A × Score A => adjust w.1 w.2) :=
    continuous_adjust continuous_fst (fun i b => (continuous_apply b).comp
      ((continuous_apply i).comp continuous_snd))
  exact hc.continuousAt.tendsto.comp (hu.prodMk_nhds ht)

theorem Approach.perturb (h : G.Approach L τ a)
    (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η : ℝ) :
    Perturb (fun k => G.chooseMap D s v z η (τ k) (a k)) L (G.stageMap s (fill D v z)) :=
  fun _ => (h.comp tendsto_fst).map tendsto_snd D s v z η

end Game
end SG
end
end

/-! ## GameTheory.Selection.Candidate -/
section
/-! Fixed points of the continuous modified map, with common or
profile-dependent discounts. At a staying limit, every action that
remains in use has zero limiting comparison gain. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ}
  {z : S → I → ℝ} {x : Profile A} {i : I} {b : A i} {η t : ℝ} {C : Smoothing I η}

theorem choose_continuous [TopologicalSpace Z] (hb : G.Normal)
    (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η : ℝ)
    {u : Z → Profile A} {a : Z → I → ℝ} (hu : Continuous u)
    (ha : ∀ i, Continuous fun k => a k i) (ha' : ∀ k i, a k i ∈ Ioc (0:ℝ) 1) :
    Continuous fun k => G.chooseMap D s v z η t (a k) (u k) := by
  apply continuous_adjust hu
  intro i b
  apply Continuous.add _ continuous_const
  have hw : Continuous (fun k => force (u k) i b) :=
    (continuous_update i).comp (hu.prodMk continuous_const)
  have hc : Continuous (fun k => G.change D s v z (force (u k) i b) i) :=
    continuous_iff_continuousAt.mpr fun _ => tendsto_pi_nhds.mp
      (G.change_limit _ _ tendsto_const_nhds tendsto_const_nhds hw.continuousAt.tendsto) _
  have hd : Continuous (fun k => G.drive η s v t (u k) i) :=
    continuous_iff_continuousAt.mpr fun _ =>
      G.drive_limit _ hu.continuousAt.tendsto tendsto_const_nhds _
  have hg : Continuous (fun k => G.guard η s v t (u k) i (a k i) (force (u k) i b)) :=
    Shield.continuous i hu hd
      (fun _ hy => adv_continuous hb i s (ha i) hy (fun k => ha' k i)) _ _ hw
  have hv : Continuous (fun k => G.V s (force (u k) i b) i) :=
    continuous_iff_continuousAt.mpr fun _ => tendsto_pi_nhds.mp
      (G.V_limit _ hw.continuousAt.tendsto) _
  by_cases hf : G.Floor η s v i
  · simp only [hf.key,aux,bonus,if_pos hf]
    exact hg.add (continuous_const.mul (hc.sub hv))
  have hp : Continuous (fun k => G.leave D s (force (u k) i b)) :=
    continuous_iff_continuousAt.mpr fun _ => G.leave_limit D s hw.continuousAt.tendsto
  have hr : Continuous (fun k => ramp t (G.leave D s (force (u k) i b))) :=
    continuous_const.min (continuous_const.max ((hp.sub continuous_const).div_const t))
  simp only [key,if_neg hf,aux,bonus,add_zero]
  exact (((continuous_const.sub hr).mul continuous_const).mul hg).add (hr.mul hc)

variable {L : Filter Z} {τ : Z → ℝ} {a : Z → I → ℝ} {u : Z → Profile A}

structure Candidate (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (s : S) (v : I → ℝ) (z : S → I → ℝ) (L : Filter Z) (τ : Z → ℝ)
    (a : Z → I → ℝ) (u : Z → Profile A) (x : Profile A) : Prop where
  pit : G.Pit T C D s v z
  tune : G.Approach L τ a
  chosen : ∀ᶠ k in L, G.Chooses D s v z η (τ k) (a k) (u k)
  conv : Tendsto u L (𝓝 x)
  stays : G.Stays D s x

theorem Approach.nash [L.NeBot] (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x))
    (hc : ∀ᶠ k in L, G.Chooses D s v z η (τ k) (a k) (u k)) :
    G.Nash s x (fill D v z) := by
  apply G.stage_fixed.mp
  apply tendsto_nhds_unique (h.map hu D s v z η)
  exact hu.congr' (hc.mono fun _ he => (G.chooses_fixed.mpr he).symm)

namespace Candidate
variable (h : G.Candidate T C D s v z L τ a u x)
include h

theorem binds : ∀ᶠ k in L, G.Binds D s v z x (u k) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  by_cases hb : G.change D s v z (force x i b) i = 0
  · exact Eventually.of_forall fun _ _ => hb
  have hm := Law.tendsto (tendsto_pi_nhds.mp h.conv i) (h.tune.key h.conv D s v z η i)
  rw [change_avg,h.stays.zero,Pi.zero_apply] at hm
  filter_upwards [h.chosen,eventually_distinct (h.tune.key h.conv D s v z η i b) hm hb]
    with k hk hn
  exact fun hp => (hn (hk.support hp)).elim

variable [L.NeBot]
theorem feasible : G.Feasible D s v z x :=
  feasible_iff.mpr ⟨h.stays,h.tune.nash h.conv h.chosen⟩

theorem eligible (hf : G.Floor η s v i) : G.Eligible D s x i :=
  hf.eligible h.pit.box h.pit.margin h.feasible

end Candidate
end SG.Game
end
end

/-! ## GameTheory.Selection.Floor -/
section
/-! Quantitative protection for every player at the lower bound.
Along the selection the departure rate is O(t^8), and each rival's
forced comparison in V is bounded below by −O(t²). -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y : Profile A} {i : I} {b : A i} {η t : ℝ} {C : Smoothing I η} {α : I → ℝ}

theorem Floor.estimate (hf : G.Floor η s v i) (h : G.Site T C D s v z)
    (hp : G.Parameters t α) (y : Profile A) :
    G.adv i (α i) s y + G.bonus D s v z η t i y ≤ G.change D s v z y i + t^8 := by
  rw [bonus,if_pos hf]
  linarith [(abs_le.mp (hp.close i s y)).2,mul_le_mul_of_nonneg_left
    (hf.weak h.box h.prices h.obs.pos.le y) hp.small.1.le]

variable [∀ i, Nonempty (A i)]

theorem Floor.aux_bound (hf : G.Floor η s v i) (h : G.Site T C D s v z)
    (hp : G.Parameters t α) (ht : Shield.size A * t^4 ≤ 1) (y : Profile A) :
    G.aux D s v z η t x i (α i) y ≤
      t * G.V s y i + (1-t)*G.change D s v z y i + t^8 + Shield.size A * t^4 := by
  have hh : |G.guard η s v t x i (α i) y - G.adv i (α i) s y| ≤ Shield.size A * t^4 := by
    rw [guard,drive,if_pos hf]
    exact Shield.difference _ _ (pow_nonneg hp.small.1.le _)
      (adv_bound h.obs.bounded.normal (hp.unit i) i s) ht y
  rw [aux,bonus,if_pos hf]
  linarith [(abs_le.mp (hp.close i s y)).2,(abs_le.mp hh).2]

variable {L : Filter Z} {τ : Z → ℝ} {a : Z → I → ℝ} {u : Z → Profile A}

omit [∀ i, Nonempty (A i)] in
theorem Approach.four (h : G.Approach L τ a) : ∀ᶠ k in L, Shield.size A * τ k ^ 4 ≤ 1 := by
  have he := (h.zero.pow 4).const_mul (Shield.size A)
  simp only [zero_pow (by decide : 4 ≠ 0),mul_zero] at he
  exact (he.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hh => hh.le

namespace Candidate
variable [L.NeBot] (h : G.Candidate T C D s v z L τ a u x)
include h

theorem rare : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in L, G.leave D s (u k) ≤ M * τ k ^ 8 := by
  obtain ⟨M,hM,hh⟩ := h.pit.rate h.pit.critical h.feasible
  refine ⟨M,hM,?_⟩
  filter_upwards [h.conv.eventually hh,h.binds,h.tune.good,h.chosen] with k hk hb hp hc
  apply hk hb _ (pow_nonneg hp.small.1.le _)
  intro j hj
  have h₁ := (hc.floor hj).discount h.pit.toSite hp
  linarith [hj.estimate h.pit.toSite hp (u k)]

theorem rival_floor : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ k in L, ∀ i, G.Floor η s v i →
    ∀ j, j ≠ i → ∀ b, -R * τ k ^ 2 ≤ G.V s (force (u k) j b) i := by
  obtain ⟨M,hM,hp⟩ := h.rare
  refine ⟨M+1 + Shield.size A + 1,by have := Shield.size_nn A; positivity,?_⟩
  filter_upwards [hp,h.tune.good,h.chosen,h.tune.four] with k hk ht hc hh
  intro i hi j hj b
  have h₀ := ht.small.1.le
  have he : G.drive η s v (τ k) (u k) i = τ k ^ 4 := if_pos hi
  have hn := hi.estimate h.pit.toSite ht (u k)
  have hl := (abs_le.mp (change_bound h.pit.obs h.pit.mem h.pit.box h.pit.prices (u k) i)).2
  have hu : G.adv i (a k i) s (u k) + G.bonus D s v z η (τ k) i (u k) ≤
      G.drive η s v (τ k) (u k) i * ((M+1)*τ k ^ 2)^2 := by
    rw [he]
    have he' : M + 1 ≤ (M+1)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right he' (pow_nonneg h₀ 8)]
  have hr := (hc.floor hi).shortfall h.pit.toSite ht
    (mul_nonneg (by linarith : 0 ≤ M+1) (sq_nonneg _)) (he.symm ▸ hh) hu hj b
  rw [he] at hr
  have h₁ := pow_le_pow_of_le_one h₀ ht.small.2 (by decide : 2 ≤ 4)
  have h₂ := pow_le_pow_of_le_one h₀ ht.small.2 (by decide : 2 ≤ 8)
  linarith [mul_le_mul_of_nonneg_left h₁ (Shield.size_nn A)]

theorem floor_guard (hi : G.Floor η s v i) {j : I} (hj : j ≠ i) (b : A j) :
    0 ≤ G.V s (force x j b) i := by
  obtain ⟨R,_,he⟩ := h.rival_floor
  have ht := (h.tune.zero.pow 2).const_mul (-R)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  exact le_of_tendsto_of_tendsto ht (tendsto_pi_nhds.mp
    (G.V_limit s (force_limit h.conv j b)) i) (he.mono fun _ hh => hh i hi j hj b)

theorem deter : G.Deter D s v z x := by
  refine ⟨h.stays,fun i b hb => (h.feasible.best i b).lt_of_ne ?_⟩
  intro he
  obtain ⟨d,_⟩ := (joint x).exists_pos
  let a := update d i b
  have ha : a i = b := update_self _ _ _
  have hp := Law.depart (leave_pos.mpr hb)
  have e := unilateral h.stays hp a ha
  have hm : G.Matches s x {i} a (fill D v z) v := by
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    rw [ha]
    exact sub_eq_zero.mp he
  obtain ⟨j,hj,hl⟩ := h.pit.loss h.pit.critical (h.pit.cap h.feasible) e hm
  rw [replace_single,ha] at hl
  by_cases hi : i = j
  · subst j; exact hl.ne he
  exact hl.not_le ((h.floor_guard hj hi b).trans
    (hj.weak h.pit.box h.pit.prices h.pit.obs.pos.le _))

theorem supports : ∀ᶠ k in L, ∀ i b, 0 < (u k i).val b → G.Stays D s (force x i b) :=
  h.binds.mono fun _ hb i b he => by
    by_contra hn
    exact (h.deter.strict i b hn).ne (hb i b he)

end Candidate
end SG.Game
end
end

/-! ## GameTheory.Selection.Forced -/
section
/-! Forcing an action of limiting rate zero. The forced rate is O(t²)
when the owner is off the floor or still uses the action. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ}
  {z : S → I → ℝ} {x : Profile A} {i : I} {b : A i} {η t : ℝ}
  {C : Smoothing I η} {α : I → ℝ}

theorem Floor.used (hf : G.Floor η s v i) (h : G.Pit T C D s v z)
    (hp : G.Parameters t α) (ht : Shield.size A * t^4 ≤ 1)
    (hc : G.Chooses D s v z η t α x) (hb : 0 < (x i).val b) :
    -(1+Shield.size A)*t^2 ≤ t*G.V s (force x i b) i + (1-t)*G.change D s v z (force x i b) i := by
  have hn := (hc.floor hf).nonneg h.toSite hp
  rw [← (hc.floor hf).support hb] at hn
  have hh := hn.trans (hf.aux_bound h.toSite hp ht _)
  have h₁ := pow_le_pow_of_le_one hp.small.1.le hp.small.2 (by decide : 2 ≤ 4)
  have h₂ := pow_le_pow_of_le_one hp.small.1.le hp.small.2 (by decide : 2 ≤ 8)
  linarith [mul_le_mul_of_nonneg_left h₁ (Shield.size_nn A)]

variable {L : Filter Z} {τ : Z → ℝ} {a : Z → I → ℝ} {u : Z → Profile A}

namespace Candidate
variable [L.NeBot] (h : G.Candidate T C D s v z L τ a u x)
include h

theorem forced (hs : G.Stays D s (force x i b)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ᶠ k in L, (G.Floor η s v i → 0 < (u k i).val b) →
      G.leave D s (force (u k) i b) ≤ N * τ k ^ 2 := by
  obtain ⟨M,hM,hm⟩ := h.rare
  obtain ⟨R,hR,hr⟩ := h.rival_floor
  obtain ⟨c,hc,he⟩ := h.pit.forced_rate h.pit.critical (h.pit.cap h.feasible) hs
  let W := R + 1 + Shield.size A
  have hw := Shield.size_nn A
  have hw' : 0 ≤ W := by unfold W; positivity
  refine ⟨c*(W+M),by positivity,?_⟩
  filter_upwards [hm,hr,h.conv.eventually he,h.tune.good,h.chosen,h.tune.four]
    with k hk hk' hy hp hch ht
  intro hb
  apply (hy (W * τ k^2) (mul_nonneg hw' (sq_nonneg _)) ?_).trans
  · rw [mul_assoc,add_mul W M]
    apply mul_le_mul_of_nonneg_left _ hc
    exact add_le_add le_rfl (hk.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.small.1.le hp.small.2 (by decide : 2 ≤ 8)) hM))
  intro j hj
  have hl := hj.weak h.pit.box h.pit.prices h.pit.obs.pos.le (force (u k) i b)
  unfold W
  by_cases hh : i = j
  · subst j
    have h₁ := hj.used h.pit hp ht hch (hb hj)
    linarith [mul_le_mul_of_nonneg_left hl hp.small.1.le,mul_nonneg hR (sq_nonneg (τ k))]
  linarith [hk' j hj i hh b,mul_nonneg hw (sq_nonneg (τ k)),sq_nonneg (τ k)]

theorem off_floor (hi : ¬ G.Floor η s v i) :
    ∀ᶠ k in L, ∀ b, G.Stays D s (force x i b) → G.leave D s (force (u k) i b) ≤ τ k := by
  apply eventually_all.mpr
  intro b
  by_cases hs : G.Stays D s (force x i b)
  · obtain ⟨N,_,he⟩ := h.forced hs
    have hh := h.tune.zero.const_mul N
    rw [mul_zero] at hh
    filter_upwards [he,hh.eventually (gt_mem_nhds zero_lt_one),h.tune.pos] with k hk hc ht
    intro _
    exact (hk (fun he => (hi he).elim)).trans (by nlinarith)
  exact Eventually.of_forall fun _ he => (hs he).elim

theorem floor_support (hi : G.Floor η s v i) :
    ∀ᶠ k in L, ∀ b, 0 < (u k i).val b → G.V s (force x i b) i = 0 := by
  apply eventually_all.mpr
  intro b
  by_cases he : G.V s (force x i b) i = 0
  · exact Eventually.of_forall fun _ _ => he
  by_cases hs : G.Stays D s (force x i b)
  · obtain ⟨N,_,hn⟩ := h.forced hs
    have hl : G.V s (force x i b) i < 0 := ((h.eligible hi).1 b).lt_of_ne he
    have hc := h.tune.zero.const_mul (-(N+1+Shield.size A))
    rw [mul_zero] at hc
    have ht := (tendsto_pi_nhds.mp (G.V_limit s (force_limit h.conv i b)) i).eventually_lt hc hl
    filter_upwards [hn,ht,h.tune.good,h.chosen,h.tune.four] with k hk hk' hp hch htt
    intro hb
    have hh := hi.used h.pit hp htt hch hb
    have hy := (abs_le.mp (change_bound h.pit.obs h.pit.mem h.pit.box h.pit.prices
      (force (u k) i b) i)).2
    have hz := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp.small.2)
    have hu := mul_nonneg hp.small.1.le (G.leave_unit D s (force (u k) i b)).1
    exfalso
    linarith [hk (fun _ => hb),mul_lt_mul_of_pos_left hk' hp.small.1]
  exact h.supports.mono fun _ hh hb => (hs (hh i b hb)).elim

end Candidate
end SG.Game
end
end

/-! ## GameTheory.Selection.Eligible -/
section
/-! Finishing the selection estimates for players off the floor. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ}
  {z : S → I → ℝ} {x : Profile A} {i : I} {b : A i} {η t : ℝ}
  {C : Smoothing I η} {α : I → ℝ}

theorem Chooses.other (h : G.Chooses D s v z η t α x)
    (hs : G.Site T C D s v z) (hp : G.Parameters t α) (hi : ¬ G.Floor η s v i)
    (B : A i → Prop) (hb : ∀ b, 0 < (x i).val b → B b)
    (hl : ∀ b, B b → G.leave D s (force x i b) ≤ t)
    (hn : ∀ b, ¬B b → G.aux D s v z η t x i (α i) (force x i b) < 0) :
    G.Chosen D s v z η t α x i := by
  have he : (x i).avg (G.key D s v z η t x i (α i)) = t * G.aux D s v z η t x i (α i) x := by
    rw [G.multi_aux.at_value x i,← Law.mul]
    exact (x i).cong (fun b hh => key_low hi hp.small.1 (hl b (hb b hh)))
  have hh (b) (hh' : B b) : G.aux D s v z η t x i (α i) (force x i b) ≤
      G.aux D s v z η t x i (α i) x := by
    have hw := h i b
    rw [he,key_low hi hp.small.1 (hl b hh')] at hw
    exact le_of_mul_le_mul_left hw hp.small.1
  have hg : Secures i (G.guard η s v t x i (α i)) :=
    Shield.secure _ (drive_pos hp.small.1).le (G.multi_adv _ _ _)
      (adv_secure hs.obs.bounded.normal (hp.unit i) _ _) _
  obtain ⟨c,hc⟩ := hg x
  have hu : 0 ≤ G.aux D s v z η t x i (α i) (force x i c) :=
    add_nonneg hc (hs.bonus_nn hp.small.2 _ _)
  have ht := hu.trans (hh c (by_contra fun hx => (hn c hx).not_le hu))
  intro b
  by_cases h' : B b
  · exact hh b h'
  exact (hn b h').le.trans ht

variable {L : Filter Z} {τ : Z → ℝ} {a : Z → I → ℝ} {u : Z → Profile A}

namespace Candidate
variable [L.NeBot] (h : G.Candidate T C D s v z L τ a u x)
include h

omit [L.NeBot] in
theorem aux_limit (hi : ¬ G.Floor η s v i) (he : G.Eligible D s x i) (b : A i) :
    Tendsto (fun k => G.aux D s v z η (τ k) (u k) i (a k i) (force (u k) i b)) L
      (𝓝 (G.V s (force x i b) i)) := by
  simp only [aux,bonus,if_neg hi,add_zero]
  exact h.tune.guard_zero h.conv (force_limit h.conv _ _)
    (he.drive_zero h.pit.obs.bounded.normal η v)

theorem optimal (he : G.Eligible D s x i) :
    ∀ᶠ k in L, G.Chosen D s v z η (τ k) (a k) (u k) i := by
  by_cases hi : G.Floor η s v i
  · exact h.chosen.mono fun _ hc => hc.floor hi
  have hh : ∀ᶠ k in L, ∀ b, ¬G.Stays D s (force x i b) →
      G.aux D s v z η (τ k) (u k) i (a k i) (force (u k) i b) < 0 := by
    apply eventually_all.mpr
    intro b
    by_cases hs : G.Stays D s (force x i b)
    · exact Eventually.of_forall fun _ hn => (hn hs).elim
    exact ((h.aux_limit hi he b).eventually (gt_mem_nhds (he.2 b hs))).mono fun _ hh _ => hh
  filter_upwards [h.chosen,h.supports,h.off_floor hi,h.tune.good,hh] with k hc hs hl hp hn
  exact hc.other h.pit.toSite hp hi _ (hs i) hl hn

theorem support_zero (he : G.Eligible D s x i) :
    ∀ᶠ k in L, ∀ b, 0 < (u k i).val b → G.V s (force x i b) i = 0 := by
  by_cases hi : G.Floor η s v i
  · exact h.floor_support hi
  apply eventually_all.mpr
  intro b
  by_cases hz : G.V s (force x i b) i = 0
  · exact Eventually.of_forall fun _ _ => hz
  have hh := (h.aux_limit hi he b).eventually (gt_mem_nhds ((he.1 b).lt_of_ne hz))
  filter_upwards [hh,h.optimal he,h.tune.good] with k hk hc hp
  intro hb
  exact (hk.not_le ((hc.nonneg h.pit.toSite hp).trans_eq (hc.support hb).symm)).elim

theorem zero (he : G.Eligible D s x i) : G.V s x i = 0 := by
  obtain ⟨k,hk,hs⟩ := ((h.conv.eventually (extends_near x)).and (h.support_zero he)).exists
  rw [← G.V_avg s x i i]
  exact ((x i).cong (g:=fun _ => 0) (fun b hb => hs b (hk i b hb))).trans (Law.const _ _)

theorem discount (he : G.Eligible D s x i) : ∀ᶠ k in L,
    0 ≤ G.adv i (a k i) s (u k) + G.bonus D s v z η (τ k) i (u k) :=
  ((h.optimal he).and h.tune.good).mono fun _ hh => hh.1.discount h.pit.toSite hh.2

theorem guarded (he : G.Eligible D s x i) : G.Guarded s x i := by
  refine ⟨h.zero he,?_⟩
  by_cases hi : G.Floor η s v i
  · exact fun _ hj b => h.floor_guard hi hj b
  intro j hj b
  let r := fun k => G.drive η s v (τ k) (u k) i
  have ht : Tendsto r L (𝓝 0) := by
    have he' := G.drive_limit (η:=η) (v:=v) s h.conv h.tune.zero i
    rw [he.drive_zero h.pit.obs.bounded.normal η v] at he'
    exact he'
  have hr := ht.const_mul (Shield.size A)
  rw [mul_zero] at hr
  have hl : Tendsto (fun k => -Real.sqrt (2*r k) - Shield.size A * r k - τ k^8) L (𝓝 0) := by
    simpa using (((ht.const_mul 2).sqrt.neg.sub hr).sub (h.tune.zero.pow 8))
  apply le_of_tendsto_of_tendsto hl (tendsto_pi_nhds.mp (G.V_limit s (force_limit h.conv _ _)) i)
  filter_upwards [h.tune.good,h.optimal he,hr.eventually (gt_mem_nhds zero_lt_one)] with k hp hc hk
  apply hc.shortfall h.pit.toSite hp (Real.sqrt_nonneg _) hk.le _ hj b
  have hp' := peak_nn h.pit.obs.bounded.normal s (u k) i
  have h₁ : Real.sqrt (G.peak s (u k) i) ≤ r k := by
    rw [show r k = _ from (if_neg hi : G.drive η s v (τ k) (u k) i = _)]
    exact le_max_right _ _
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
  rw [Real.sq_sqrt hp'] at h₂
  have h₃ : τ k ^ 8 ≤ (r k)^2 := by
    rw [show 8 = 4 * 2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) G.drive_ge 2
  rw [bonus,if_neg hi,add_zero,Real.sq_sqrt (mul_nonneg (by norm_num)
    (show 0 ≤ r k from (drive_pos hp.small.1).le))]
  change _ ≤ r k * (2*r k)
  linarith [(abs_le.mp (hp.close i s (u k))).2,G.V_peak s (u k) i]

end Candidate
end SG.Game
end
end

/-! ## GameTheory.Selection.Choose -/
section
/-! A single ultrafilter refining t ↓ 0 serves throughout the finite
recursion. This keeps all previously taken limits intact. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG

theorem select_eventually {X Y : Type} [Nonempty Y] {L : Filter X} {P : X → Y → Prop}
    (h : ∀ᶠ x in L, ∃ y, P x y) : ∃ f : X → Y, ∀ᶠ x in L, P x (f x) := by
  let f (x : X) := if hh : ∃ y, P x y then hh.choose else Classical.arbitrary Y
  exact ⟨f,h.mono fun x hx => by rw [show f x = _ from dif_pos hx]; exact hx.choose_spec⟩

def vanish : Filter ℝ := (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ)
instance : vanish.NeBot := by unfold vanish; infer_instance

theorem vanish_small : ∀ᶠ t in vanish, t ∈ Ioc (0:ℝ) 1 :=
  (Ioc_mem_nhdsGT zero_lt_one : Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ)) |>
    fun h => Ultrafilter.of_le _ h

theorem vanish_tends : Tendsto id vanish (𝓝 (0:ℝ)) :=
  tendsto_id.mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)

theorem vanish_or {p q : ℝ → Prop} (h : ∀ᶠ t in vanish, p t ∨ q t) :
    (∀ᶠ t in vanish, p t) ∨ ∀ᶠ t in vanish, q t := Ultrafilter.eventually_or.mp h

theorem vanish_limit {X : Type} [TopologicalSpace X] [CompactSpace X] (f : ℝ → X) :
    ∃ x, Tendsto f vanish (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.ultrafilter_le_nhds'
    (Ultrafilter.map f (Ultrafilter.of (𝓝[>] (0:ℝ)))) (show Set.univ ∈ (Ultrafilter.map f (Ultrafilter.of (𝓝[>] (0:ℝ))) : Filter X) from univ_mem)
  exact ⟨x,hx⟩

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ}
  {z : S → I → ℝ} {η : ℝ} {C : Smoothing I η} {B : Set (Joint A)}

def schedule (G : Game S A) (t : ℝ) :=
  if h : ∃ l, G.Tuning t l then h.choose else 1

theorem scheduled (hb : G.Normal) : ∀ᶠ t in vanish, G.Tuning t (G.schedule t) := by
  filter_upwards [vanish_small] with t ht
  rw [schedule,dif_pos (tuning hb ht)]
  exact (tuning hb ht).choose_spec

theorem scheduled_common (hb : G.Normal) : G.Approach vanish id (fun t _ => G.schedule t) :=
  ⟨vanish_tends,(scheduled hb).mono fun _ hh => hh.common⟩

def count (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ)
    (B : Set (Joint A)) : Counts :=
  (playerChart A).index (G.stageMap s (fill D v z)) (Fits B)

def stayingCount (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) : Counts :=
  (playerChart A).index (G.stageMap s (fill D v z)) (G.Stays D s)

theorem Pit.choose (h : G.Pit T C D s v z) (hc : G.Cell D s B)
    (hn : G.count D s v z B ≠ 0) :
    ∃ x u, Fits B x ∧ G.Candidate T C D s v z vanish id (fun t _ => G.schedule t) u x := by
  let f := G.stageMap s (fill D v z)
  let a := fun t (_ : I) => G.schedule t
  let g (t) := G.chooseMap D s v z η t (a t)
  have hf : Continuous f := G.stage_map _ _
  have ht : G.Approach vanish id a := scheduled_common h.obs.bounded.normal
  obtain ⟨U,hU⟩ := (h.cell hc).fence hf
  have hg : ∀ᶠ t in vanish, Continuous (g t) := by
    filter_upwards [ht.good] with t hh
    exact choose_continuous (t:=t) (a:=fun _ => a t) h.obs.bounded.normal D s v z η
      continuous_id (fun _ => continuous_const) (fun _ => hh.unit)
  have he := (playerChart A).index_near hf (h.cell hc) hU (ht.perturb D s v z η) hg
  have hw : ∀ᶠ t in vanish, ∃ x, g t x = x ∧ U x := by
    filter_upwards [hg,he] with t hh hk
    apply (playerChart A).index_exists hh
    exact fun heq => hn (hk.2.symm.trans heq)
  letI : Nonempty (Profile A) := ⟨point (Classical.arbitrary (Joint A))⟩
  obtain ⟨u,hu⟩ := select_eventually hw
  obtain ⟨x,hx⟩ := vanish_limit u
  have hh : ∀ᶠ t in vanish, G.Chooses D s v z η t (a t) (u t) :=
    hu.mono fun _ h => G.chooses_fixed.mp h.1
  have hfx : f x = x := G.stage_fixed.mpr (ht.nash hx hh)
  obtain ⟨_,hh',hh''⟩ := (hu.and (hx.eventually (hU _ hfx))).exists
  have hB := hh''.mp hh'.2
  exact ⟨x,u,hB,h,ht,hh,hx,hc.stays hB⟩

end Game
end SG
end
end

/-! ## GameTheory.Selection.Global -/
section
/-! Simultaneous selection for a continuous rule choosing each
discount from the allowed interval, possibly using the full profile. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S X V : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I]
  [Fintype S] [∀ i, Nonempty (A i)]

def Embedding.family [TopologicalSpace X] (e : SG.Embedding X V) (S : Type) :
    SG.Embedding (S → X) (S × V) where
  put x j := e.put (x j.1) j.2
  get y s := e.get (fun i => y (s,i))
  forward := continuous_pi fun j => (continuous_apply j.2).comp
    (e.forward.comp (continuous_apply j.1))
  back := continuous_pi fun s => e.back.comp (continuous_pi fun i => continuous_apply (s,i))
  inverse := fun x => funext fun s => e.inverse (x s)
  bounds := fun x i => e.bounds (x i.1) i.2

theorem family_fixed {f : (S → Profile A) → S → Profile A} (hf : Continuous f) :
    ∃ x, f x = x := by
  let e := (playerChart A).family S
  obtain ⟨x,hx,_⟩ := e.index_exists (A:=fun _ => True) hf
    (by rw [e.index_full hf (fun _ => point (Classical.arbitrary (Joint A)))]; exact one_ne_zero)
  exact ⟨x,hx⟩

namespace Game
variable [DecidableEq I] {G : Game S A} {T : Set S} {v : I → ℝ} {η w : ℝ}
  {C : Smoothing I η} {a : ℝ → (S → Profile A) → S → I → ℝ}

def Coupled (G : Game S A) (a : ℝ → (S → Profile A) → S → I → ℝ) :=
  ∀ᶠ t in vanish, (∀ s i, Continuous (fun x => a t x s i)) ∧ ∀ x s, G.Parameters t (a t x s)

theorem Bottom.choose (h : G.Bottom T C v w) (H : G.Obstruction T η) (ha : G.Coupled a) :
    ∃ (x : S → Profile A) (u : ℝ → S → Profile A), ∀ s ∉ T,
      G.Candidate T C Tᶜ s v (G.constant T v) vanish id
        (fun t => a t (u t) s) (fun t => u t s) (x s) := by
  let z := G.constant T v
  let f := fun (t : ℝ) (x : S → Profile A) (s : S) =>
    G.chooseMap Tᶜ s v z η t (a t x s) (x s)
  have he : ∀ᶠ t in vanish, ∃ y, f t y = y := by
    filter_upwards [ha] with t ht
    apply family_fixed
    apply continuous_pi
    intro s
    exact choose_continuous (t:=t) (a:=fun x => a t x s) H.bounded.normal _ _ _ _ _
      (continuous_apply s) (ht.1 s) (fun y => (ht.2 y s).unit)
  letI : Nonempty (S → Profile A) := ⟨fun _ => point (Classical.arbitrary (Joint A))⟩
  obtain ⟨u,hu⟩ := select_eventually he
  obtain ⟨x,hx⟩ := vanish_limit u
  refine ⟨x,u,fun s hs => ?_⟩
  have ht : G.Approach vanish id (fun t => a t (u t) s) :=
    ⟨vanish_tends,ha.mono fun _ hh => hh.2 _ _⟩
  have hh : ∀ᶠ t in vanish, G.Chooses Tᶜ s v z η t (a t (u t) s) (u t s) :=
    hu.mono fun _ h' => G.chooses_fixed.mp (congrFun h' s)
  have hc := tendsto_pi_nhds.mp hx s
  have hn := ht.nash hc hh
  have hz : fill Tᶜ v z = z := by
    funext t
    by_cases hh : t ∈ T
    · rw [fill_out (show t ∉ Tᶜ from fun he => he hh)]
    rw [fill_in (show t ∈ Tᶜ from hh)]
    exact (if_neg hh).symm
  rw [hz] at hn
  exact ⟨h.pit H hs,ht,hh,hc,(h.nash H hs hn).1⟩

end Game
end SG
end
end

/-! ## GameTheory.Selection.Aim -/
section
/-! A direct homotopy of the Nash gain map to a constant target.
Every intervening fixed point does at least as well as a unilateral
switch to the target. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG

namespace Law
variable {B : Type} [Fintype B] {p q : Law B} {f : B → ℝ} {t : unitInterval}

theorem boost_mean (p : Law B) (f : B → ℝ) : p.avg f ≤ (p.boost f).avg f := by
  have h : 0 < ∑ a, (p.val a + p.gain f a) := by
    rw [sum_add_distrib,p.mass]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => le_max_left _ _)
  change _ ≤ ∑ b, (p.val b + p.gain f b)/(∑ a, (p.val a + p.gain f a))*f b
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [le_div_iff₀ h,sum_add_distrib,p.mass,mul_add,mul_one]
  simp only [add_mul,sum_add_distrib]
  rw [mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro a _
  by_cases he : f a ≤ p.avg f
  · simp [gain,max_eq_left (sub_nonpos.mpr he)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (not_le.mp he).le (le_max_left _ _)

theorem boost_le {b : B} (h : f b ≤ p.avg f) : (p.boost f).val b ≤ p.val b := by
  have hh : 0 ≤ ∑ a, p.gain f a := sum_nonneg fun _ _ => le_max_left _ _
  change (p.val b + p.gain f b)/(∑ a, (p.val a + p.gain f a)) ≤ _
  rw [sum_add_distrib,p.mass,div_le_iff₀ (by linarith : 0 < 1+∑ a, p.gain f a),
    show p.gain f b = 0 from max_eq_left (sub_nonpos.mpr h)]
  linarith [mul_nonneg (p.nn b) hh]

theorem aim_mean (h : (p.boost f).mix q t.val t.property = p) :
    q.avg f ≤ p.avg f := by
  by_cases ht : t.val = 0
  · have he : p.boost f = p := by
      exact (show p.boost f = (p.boost f).mix q t.val t.property by
        apply Subtype.ext; funext b; simp [mix,ht]).trans h
    exact q.upper ((boost_fixed p f).mp he)
  have hh := congrArg (fun u : Law B => u.avg f) h
  dsimp only at hh
  rw [mix_avg] at hh
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne t.property.1 (Ne.symm ht))
  linarith [mul_le_mul_of_nonneg_left (boost_mean p f) (sub_nonneg.mpr t.property.2)]

theorem aim_point (h : (p.boost f).mix q t.val t.property = p) (ht : 0 < t.val)
    {b : B} (hb : f b ≤ p.avg f) : p.val b ≤ q.val b := by
  have hh := congrArg (fun u : Law B => u.val b) h
  change (1-t.val)*(p.boost f).val b + t.val*q.val b = p.val b at hh
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_left (boost_le hb) (sub_nonneg.mpr t.property.2)]

theorem aim_support (h : (p.boost f).mix q t.val t.property = p)
    {b : B} (hq : q.val b = 0) (hb : 0 < p.val b) : p.avg f ≤ f b := by
  by_cases ht : 0 < t.val
  · exact le_of_not_gt fun hn => hb.not_le ((aim_point h ht hn.le).trans_eq hq)
  have ht' := le_antisymm (not_lt.mp ht) t.property.1
  have he : p.boost f = p := (show p.boost f = (p.boost f).mix q t.val t.property by
    apply Subtype.ext; funext b; simp [mix,ht']).trans h
  exact (p.on_support ((boost_fixed _ _).mp he) hb).ge

theorem le_equal (h : ∀ b, p.val b ≤ q.val b) : p = q := by
  apply Subtype.ext
  funext b
  refine (h b).eq_of_not_lt ?_
  intro hl
  exact (sum_lt_sum (s:=univ) (f:=p.val) (g:=q.val) (fun b _ => h b)
    ⟨b,mem_univ _,hl⟩).ne (p.mass.trans q.mass.symm)

end Law

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y r : Profile A} {B : Set (Joint A)} {t : unitInterval}

def aim (G : Game S A) (s : S) (z : S → I → ℝ) (r : Profile A)
    (t : unitInterval) (x : Profile A) := blend (G.stageMap s z x) r t

theorem aim_continuous (G : Game S A) (s : S) (z : S → I → ℝ) (r : Profile A) :
    Continuous (fun p : unitInterval × Profile A => G.aim s z r p.1 p.2) :=
  blend_continuous ((G.stage_map _ _).comp continuous_snd) continuous_const continuous_fst

theorem aim_compares (he : G.aim s (fill D v z) r t x = x) (i : I) :
    G.change D s v z (update x i (r i)) i ≤ G.change D s v z x i := by
  let f := G.compare s x (fill D v z) i
  have hh : ((x i).boost f).mix (r i) t.val t.property = x i := congrFun he i
  have ht := Law.aim_mean hh
  unfold f at ht
  rw [compare_avg] at ht
  apply sub_le_sub _ le_rfl
  unfold earn
  rw [trans_update]
  exact ht

theorem aim_feasible (hc : G.Cell D s B) (hr : Rectangular B)
    (hx : Fits B x) (hf : G.Feasible D s v z r) (he : G.aim s (fill D v z) r t x = x) :
    G.Feasible D s v z x := by
  by_cases ht : 0 < t.val
  · suffices x = r from this ▸ hf
    funext i
    apply Law.le_equal
    intro b
    by_cases hb : 0 < (x i).val b
    · have hs := hc.stays (hr.force hx (hx.option hb))
      have hk : G.compare s x (fill D v z) i b = (x i).avg (G.compare s x (fill D v z) i) := by
        rw [compare_avg,(hc.stays hx).earn (v:=v) (fun _ ht => fill_in ht)]
        exact congrFun (hs.earn (fun _ ht => fill_in ht)) i
      exact Law.aim_point (p:=x i) (q:=r i) (congrFun he i) ht hk.le
    exact (not_lt.mp hb).trans ((r i).nn _)
  have ht' : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
  rw [ht',aim,blend_zero] at he
  exact feasible_iff.mpr ⟨hc.stays hx,G.stage_fixed.mp he⟩

end Game
end SG
end
end

/-! ## GameTheory.Selection.AimCount -/
section
/-! An isolated rectangular component with strict inequalities
throughout has count one. We separate the local condition that is
also useful when only one representative is known to be strict. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y r : Profile A} {B : Set (Joint A)} {t : unitInterval}

theorem aim_binds (hc : G.Cell D s B) (hr : Rectangular B)
    (hx : Fits B x) (hf : G.Feasible D s v z x) (ht : Fits B r) :
    ∀ᶠ y in 𝓝 x, ∀ t, G.aim s (fill D v z) r t y = y → G.Binds D s v z x y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i b, G.change D s v z (force x i b) i ≠ 0 →
      G.compare s y (fill D v z) i b < G.earn s y (fill D v z) i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro b
    by_cases hb : G.change D s v z (force x i b) i = 0
    · exact Eventually.of_forall fun _ hn => (hn hb).elim
    have hj : G.compare s x (fill D v z) i b < G.earn s x (fill D v z) i := by
      rw [hf.stays.earn (v:=v) (fun _ ht => fill_in ht)]
      exact sub_neg.mp ((hf.best i b).lt_of_ne hb)
    have h₀ : Tendsto id (𝓝 x) (𝓝 x) := tendsto_id
    have hz := tendsto_const_nhds (x:=fill D v z) (f:=𝓝 x)
    exact ((G.compare_limit s h₀ hz i b).eventually_lt
      (tendsto_pi_nhds.mp (G.earn_limit s h₀ hz) i) hj).mono fun _ hh _ => hh
  filter_upwards [he] with y hy
  intro t hty i b hb
  by_contra hn
  have hz : (r i).val b = 0 := by
    refine le_antisymm (not_lt.mp ?_) ((r i).nn _)
    intro hp
    have hs := hc.stays (hr.force hx (ht.option hp))
    exact hn (congrFun (hs.zero v z) i)
  have hh : ((y i).boost (G.compare s y (fill D v z) i)).mix (r i) t.val t.property = y i :=
    congrFun hty i
  have ha := Law.aim_support hh hz hb
  rw [compare_avg] at ha
  exact (hy i b hn).not_le ha

def IsolatedAim (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ)
    (B : Set (Joint A)) (r : Profile A) := ∀ x, Fits B x → G.Feasible D s v z x →
  ∀ᶠ y in 𝓝 x, G.Binds D s v z x y →
    (∀ i, G.change D s v z (update y i (r i)) i ≤ G.change D s v z y i) → G.Stays D s y

theorem aim_part (hc : G.Cell D s B) (hr : Rectangular B) (ht : Fits B r)
    (hf : G.Feasible D s v z r) (hi : G.IsolatedAim D s v z B r) :
    Part (graphFix (G.aim s (fill D v z) r)) (fun p => Fits B p.2) := by
  rintro ⟨a,x⟩ he
  dsimp only
  by_cases hx : Fits B x
  · have hw := aim_feasible hc hr hx hf he
    have hh : ∀ᶠ y in 𝓝 x, ∀ t, G.aim s (fill D v z) r t y = y → Fits B y := by
      filter_upwards [aim_binds hc hr hx hw ht,hi x hx hw,hc.part x hw.stays] with y h₁ h₂ h₃
      intro t h
      exact (h₃ (h₂ (h₁ _ h) (aim_compares h))).mpr hx
    filter_upwards [continuous_snd.continuousAt.eventually hh] with q hq
    exact fun h => iff_of_true (hq _ h) hx
  have hn : {y | Fits B y}ᶜ ∈ 𝓝 x := (fits_closed B).isOpen_compl.mem_nhds hx
  filter_upwards [continuous_snd.continuousAt.eventually hn] with q hq
  exact fun _ => iff_of_false hq hx

variable [∀ i, Nonempty (A i)]

theorem count_aim (hc : G.Cell D s B) (hr : Rectangular B) (ht : Fits B r)
    (hf : G.Feasible D s v z r) (hi : G.IsolatedAim D s v z B r) :
    Part (fixed (G.stageMap s (fill D v z))) (Fits B) ∧ G.count D s v z B = 1 := by
  have hh := aim_part hc hr ht hf hi
  have he := (playerChart A).index_homotopy (G.aim_continuous _ _ _) hh 0 1
  rw [show G.aim s (fill D v z) r 0 = G.stageMap s (fill D v z) from funext fun _ => blend_zero _ _,
    show G.aim s (fill D v z) r 1 = (fun _ => r) from funext fun _ => blend_one _ _] at he
  refine ⟨?_,he.trans ((playerChart A).index_const r ht)⟩
  exact hh.pull (g:=fun y => (0,y)) (continuous_const.prodMk continuous_id)
    (fun y hy => by simpa only [graphFix,aim,blend_zero] using hy)

theorem count_strict (hc : G.Cell D s B) (hr : Rectangular B)
    (hf : ∀ x, Fits B x → G.Deter D s v z x) :
    Part (fixed (G.stageMap s (fill D v z))) (Fits B) ∧ G.count D s v z B = 1 := by
  obtain ⟨a,ha⟩ := hc.nonempty
  have hp := fits_point.mpr ha
  apply count_aim hc hr hp (hf _ hp).feasible
  intro x hx _
  apply Eventually.of_forall
  intro y hb _
  apply hc.stays
  apply hr.fits
  intro i b hy
  exact hc.force_option hx (by_contra fun hn => ((hf _ hx).strict i b hn).ne (hb i b hy))

end SG.Game
end
end

/-! ## GameTheory.Selection.One -/
section
/-! Local count of one when at most one player controls a staying
component. Only the selected representative needs strict inequalities
at the start of the deformation. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y r : Profile A} {B : Set (Joint A)} {t : unitInterval} {i : I}
  {η : ℝ} {C : Smoothing I η}

def Alone (G : Game S A) (D : Set S) (s : S) (x : Profile A) (i : I) :=
  ∀ b, G.Stays D s (force x i b) → x i = Law.dirac b

theorem Cell.alone (hc : G.Cell D s B) (hx : Fits B x) (hi : ¬Controller B i) :
    G.Alone D s x i := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := hc.force_option hx hb
  exact fixed_action hi hx ha

theorem Eligible.near (h : G.Eligible D s x i) :
    ∀ᶠ y in 𝓝 x, ∀ b, 0 ≤ G.V s (force y i b) i → G.Stays D s (force x i b) := by
  apply eventually_all.mpr
  intro b
  by_cases hb : G.Stays D s (force x i b)
  · exact Eventually.of_forall fun _ _ => hb
  have ht := tendsto_pi_nhds.mp (G.V_limit s (force_limit (tendsto_id : Tendsto id
    (𝓝 x) (𝓝 x)) i b)) i
  exact (ht.eventually (gt_mem_nhds (h.2 b hb))).mono fun _ hh he => (hh.not_le he).elim

theorem Pit.controlled (h : G.Pit T C D s v z) (hc : G.Cell D s B) (hr : Rectangular B)
    (ht : Fits B r) (hf : G.Floor η s v i) (hg : G.Guarded s r i) :
    ∀ᶠ y in 𝓝 r, (∀ a, 0 < (joint y).val a → a i ∈ options B i) →
      0 ≤ G.change D s v z y i := by
  let U := fun a : Joint A => a i ∈ options B i
  have hh : ∀ a, U a → ∀ J, G.Exit D s r J a → 0 < G.change D s v z (replaceAt r a J) i := by
    intro a ha J e
    obtain ⟨j,rfl⟩ := hc.noJoint hr ht J a e
    have he := e.leaves
    rw [replace_single] at he ⊢
    have hj : j ≠ i := by
      rintro rfl
      exact he (hc.stays (hr.force ht ha))
    exact (hg.2 j hj _).trans_lt (hf.strong h.box h.margin he)
  obtain ⟨c,hc',he⟩ := expand_exit (hc.stays ht) (G.multi_change D s v z i)
    (fun _ hs => congrFun (hs.zero v z) i) hh
  exact he.mono fun _ hy hu =>
    (mul_nonneg hc'.le (G.leave_unit _ _ _).1).trans (hy hu)

variable [∀ i, Nonempty (A i)]

theorem Alone.safe (h : G.Alone D s x i) (hg : G.Normal) (he : G.Eligible D s x i) :
    ∀ᶠ y in 𝓝 x, 0 ≤ G.V s (update y i (x i)) i := by
  filter_upwards [he.near] with y hy
  obtain ⟨b,hb⟩ := V_nonneg hg s y i
  rw [h _ (hy _ hb)]
  exact hb

theorem Pit.switch (h : G.Pit T C D s v z) (hc : G.Cell D s B) (hn : Thin B)
    (ht : Fits B r) (hx : Fits B x) (he : G.Feasible D s v z x)
    (hf : G.Floor η s v i) (hg : G.Guarded s r i) :
    ∀ᶠ y in 𝓝 x, 0 ≤ G.change D s v z (update y i (r i)) i := by
  by_cases hi : Controller B i
  · have eq : update x i (r i) = r := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      rw [update_of_ne hj]
      exact fixed_rivals hn hi hx ht j hj
    have hw := update_limit (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)) i (r i)
    rw [eq] at hw
    filter_upwards [hw.eventually (h.controlled hc (hn.rect hc.nonempty) ht hf hg)] with y hy
    apply hy
    intro a ha
    exact ht.option (by simpa only [update_self] using joint_pos_iff.mp ha i)
  have hh := (hc.alone hx hi).safe h.obs.bounded.normal (hf.eligible h.box h.margin he)
  obtain ⟨a,ha⟩ := hc.nonempty
  rw [(fixed_action hi hx ha).trans (fixed_action hi ht ha).symm] at hh
  exact hh.mono fun _ hy => hy.trans (hf.weak h.box h.prices h.obs.pos.le _)

theorem Pit.isolate (h : G.Pit T C D s v z) (hc : G.Cell D s B) (hn : Thin B)
    (ht : Fits B r) (hg : ∀ i, G.Floor η s v i → G.Guarded s r i) :
    G.IsolatedAim D s v z B r := by
  intro x hx he
  obtain ⟨M,_,hM⟩ := h.rate h.critical he
  have hh : ∀ᶠ y in 𝓝 x, ∀ i, G.Floor η s v i → 0 ≤ G.change D s v z (update y i (r i)) i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : G.Floor η s v i
    · exact (h.switch hc hn ht hx he hi (hg _ hi)).mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ hf => (hi hf).elim
  filter_upwards [hM,hh] with y hy hy'
  intro hb hr
  have hp := hy hb 0 le_rfl (fun i hi => by rw [neg_zero]; exact (hy' i hi).trans (hr i))
  rw [mul_zero] at hp
  exact leave_zero.mp (le_antisymm hp (G.leave_unit D s y).1)

theorem Pit.one (h : G.Pit T C D s v z) (hc : G.Cell D s B) (hn : Thin B)
    (hi : G.count D s v z B ≠ 0) : G.count D s v z B = 1 := by
  obtain ⟨x,u,hx,hs⟩ := h.choose hc hi
  exact (count_aim hc (hn.rect hc.nonempty) hx hs.feasible
    (h.isolate hc hn hx (fun _ hf => hs.guarded (hs.eligible hf)))).2

end SG.Game
end
end

/-! ## GameTheory.Occupation.Chain -/
section
/-! Finite stochastic matrices and their invariant laws. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Law
variable {S Z : Type} [Fintype S] {B : Set S} {p q : Law S} {P Q : S → Law S}

def chain (p : Law S) (P : S → Law S) : Law S :=
  ⟨fun t => p.avg (fun s => (P s).val t),fun t => p.lower (fun s => (P s).nn t), by
    rw [← p.sum univ (fun t s => (P s).val t)]
    simp⟩

theorem chain_avg (p : Law S) (P : S → Law S) (f : S → ℝ) :
    (p.chain P).avg f = p.avg (fun s => (P s).avg f) := by
  change (∑ t, p.avg (fun s => (P s).val t) * f t) = _
  simp only [← Law.mul_right,← p.sum univ (fun t s => (P s).val t * f t)]
  rfl

theorem chain_limit {l : Filter Z} {u : Z → Law S} {v : Z → S → Law S}
    (hu : Tendsto u l (𝓝 p)) (hv : ∀ s, Tendsto (fun k => v k s) l (𝓝 (P s))) :
    Tendsto (fun k => (u k).chain (v k)) l (𝓝 (p.chain P)) :=
  tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun t =>
    Law.tendsto hu (fun s => Law.tendsto_coord (hv s) t))

def On (p : Law S) (B : Set S) := ∀ s, 0 < p.val s → s ∈ B

theorem On.limit {l : Filter Z} [l.NeBot] {u : Z → Law S} (hu : Tendsto u l (𝓝 p))
    (h : ∀ᶠ k in l, (u k).On B) : p.On B := by
  intro s hs
  obtain ⟨k,hk,hp⟩ := (h.and ((tendsto_coord hu s).eventually (lt_mem_nhds hs))).exists
  exact hk s hp

theorem chain_on (p : Law S) (h : ∀ s, 0 < p.val s → (P s).On B) : (p.chain P).On B := by
  intro t ht
  obtain ⟨s,hs,hh⟩ := (positive_avg (fun s => (P s).nn t)).mp ht
  exact h s hs _ hh

theorem On.avg (h : p.On B) {f : S → ℝ} {c : ℝ} (hf : ∀ t ∈ B, f t = c) : p.avg f = c :=
  (p.cong (g:=fun _ => c) (fun t ht => hf t (h t ht))).trans (p.const c)

theorem On.mono (h : p.On B) {D : Set S} (hd : B ⊆ D) : p.On D :=
  fun _ ht => hd (h _ ht)

def chart (p : Law S) : SG.Embedding (Law S) S where
  put q := q.val
  get y := p.retract (fun i => clamp (y i))
  forward := continuous_subtype_val
  back := (continuous_retract p).comp (continuous_pi fun i => clamp_continuous.comp (continuous_apply i))
  inverse := by
    intro q
    change p.retract (fun i => clamp (q.embed i).val) = _
    simp only [clamp_in,retract_embed]
  bounds := fun q i => ⟨q.nn _,q.le_one _⟩

theorem invariant (p : Law S) (P : S → Law S) : ∃ q : Law S, q.chain P = q := by
  have hc : Continuous (fun q : Law S => q.chain P) :=
    continuous_iff_continuousAt.mpr fun _ => chain_limit tendsto_id (fun _ => tendsto_const_nhds)
  obtain ⟨x,hx,_⟩ := p.chart.index_exists (A:=fun _ => True) hc
    (by rw [p.chart.index_full hc p]; exact one_ne_zero)
  exact ⟨x,hx⟩

def uniformOn (B : Set S) (h : B.Nonempty) : Law S :=
  normalize (fun s => if s ∈ B then 1 else 0) (fun _ => by dsimp only; split <;> simp)
    (by
      obtain ⟨s,hs⟩ := h
      exact sum_pos' (fun _ _ => by split <;> simp) ⟨s,mem_univ _,by simp [hs]⟩)

theorem uniform_on (B : Set S) (h : B.Nonempty) : (uniformOn B h).On B := by
  intro s hs
  by_contra hn
  simp [uniformOn,normalize,hn] at hs

end SG.Law
end
end

/-! ## GameTheory.Occupation.Restart -/
section
/-! Restart chains, including uniqueness of the invariant law at a
strictly positive restart probability. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Law
variable {S Z : Type} [Fintype S] {B : Set S} {p q e : Law S} {P : S → Law S}
  {l : ℝ}

def reset (B : Set S) (e : Law S) (s : S) := if s ∈ B then dirac s else e

def renew (P : S → Law S) (B : Set S) (e : Law S) (l : ℝ)
    (hl : l ∈ Icc (0:ℝ) 1) (p : Law S) :=
  ((p.chain P).chain (reset B e)).mix e l hl

def Restarts (p : Law S) (P : S → Law S) (B : Set S) (e : Law S) (l : ℝ) :=
  ∀ f : S → ℝ, p.avg f = (1-l)*(p.chain P).avg (fun t => (reset B e t).avg f) + l*e.avg f

theorem mix_limit {L : Filter Z} {x y : Z → Law S} {u : Z → ℝ}
    (hu : Tendsto u L (𝓝 l)) (hu' : ∀ k, u k ∈ Icc (0:ℝ) 1) (hl : l ∈ Icc (0:ℝ) 1)
    (hx : Tendsto x L (𝓝 p)) (hy : Tendsto y L (𝓝 q)) :
    Tendsto (fun k => (x k).mix (y k) (u k) (hu' k)) L (𝓝 (p.mix q l hl)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro s
  exact (((tendsto_const_nhds (x:=(1:ℝ))).sub hu).mul (tendsto_coord hx s)).add
    (hu.mul (tendsto_coord hy s))

theorem renew_limit {L : Filter Z} {x : Z → Law S} {v : Z → S → Law S}
    (hl : l ∈ Icc (0:ℝ) 1) (B : Set S) (e : Law S)
    (hx : Tendsto x L (𝓝 p)) (hv : ∀ s, Tendsto (fun k => v k s) L (𝓝 (P s))) :
    Tendsto (fun k => renew (v k) B e l hl (x k)) L (𝓝 (renew P B e l hl p)) :=
  mix_limit tendsto_const_nhds (fun _ => hl) hl
    (chain_limit (chain_limit hx hv) (fun _ => tendsto_const_nhds)) tendsto_const_nhds

theorem renew_exists (P : S → Law S) (B : Set S) (e : Law S) (hl : l ∈ Icc (0:ℝ) 1) :
    ∃ p, renew P B e l hl p = p := by
  have hc : Continuous (renew P B e l hl) :=
    continuous_iff_continuousAt.mpr fun _ => renew_limit hl B e tendsto_id
      (fun _ => tendsto_const_nhds)
  obtain ⟨x,hx,_⟩ := e.chart.index_exists (A:=fun _ => True) hc
    (by rw [e.chart.index_full hc e]; exact one_ne_zero)
  exact ⟨x,hx⟩

theorem renew_restarts {hl : l ∈ Icc (0:ℝ) 1} (h : renew P B e l hl p = p) :
    p.Restarts P B e l := by
  intro f
  have hh := congrArg (fun q : Law S => q.avg f) h
  dsimp only [renew] at hh
  rw [mix_avg,chain_avg] at hh
  exact hh.symm

theorem Restarts.on (h : p.Restarts P B e l) (he : e.On B) : p.On B := by
  intro t ht
  by_contra hn
  let f := fun s : S => if s = t then (1:ℝ) else 0
  have hf : e.avg f = 0 := he.avg fun s hs => if_neg (fun (heq : s = t) => hn (heq ▸ hs))
  have hr (s) : (reset B e s).avg f = 0 := by
    by_cases hs : s ∈ B
    · rw [reset,if_pos hs,dirac_avg]
      exact if_neg (fun (heq : s = t) => hn (heq ▸ hs))
    rw [reset,if_neg hs,hf]
  have hp := h f
  simp only [hr,Law.const,hf,mul_zero,add_zero] at hp
  exact ht.ne' (by simpa [f,avg] using hp)

theorem Restarts.unique (h : p.Restarts P B e l) (h' : q.Restarts P B e l)
    (hl : l ∈ Ioc (0:ℝ) 1) : p = q := by
  let K := Icc (0:S → ℝ) 1
  let d := fun f : S → ℝ => p.avg f - q.avg f
  have hc : Continuous d := (continuous_avg continuous_const (fun b => continuous_apply b)).sub
    (continuous_avg continuous_const (fun b => continuous_apply b))
  obtain ⟨f,hf,hm⟩ := (show IsCompact K from isCompact_Icc).exists_isMaxOn
    ⟨0,le_rfl,fun _ => zero_le_one⟩ hc.continuousOn
  let g (s) := (P s).avg (fun t => (reset B e t).avg f)
  have hg : g ∈ K := by
    have hh (s) : g s ∈ Icc (0:ℝ) 1 :=
      (P s).range fun t => (reset B e t).range fun u => ⟨hf.1 u,hf.2 u⟩
    exact ⟨fun s => (hh s).1,fun s => (hh s).2⟩
  have he : d f = (1-l)*d g := by
    unfold d
    rw [h f,h' f,chain_avg,chain_avg]
    unfold g
    ring
  have hle : d f ≤ 0 := by
    have ht : d g ≤ d f := hm hg
    have h' := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hl.2)
    exact le_of_mul_le_mul_left (by linarith : l*d f ≤ l*0) hl.1
  apply le_equal
  intro t
  let k := fun s : S => if s = t then (1:ℝ) else 0
  have hk : k ∈ K := by
    constructor <;> intro s <;> simp [k] <;> split <;> norm_num
  have ht : d k ≤ 0 := (hm hk).trans hle
  simpa [d,k,avg,sub_nonpos] using ht

end SG.Law
end
end

/-! ## GameTheory.Occupation.Drift -/
section
/-! Continuity and an explicit error bound on the stationarity equation. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Law
variable {S Z : Type} [Fintype S] {B : Set S} {p q e : Law S} {P : S → Law S}
  {l ε : ℝ}

def occupation (P : S → Law S) (B : Set S) (e : Law S) (l : ℝ) :=
  if h : l ∈ Ioc (0:ℝ) 1 then (renew_exists P B e (Ioc_subset_Icc_self h)).choose else e

theorem occupation_fixed (P : S → Law S) (B : Set S) (e : Law S) (hl : l ∈ Ioc (0:ℝ) 1) :
    renew P B e l (Ioc_subset_Icc_self hl) (occupation P B e l) = occupation P B e l := by
  rw [occupation,dif_pos hl]
  exact (renew_exists P B e (Ioc_subset_Icc_self hl)).choose_spec

theorem occupation_restarts (P : S → Law S) (B : Set S) (e : Law S) (hl : l ∈ Ioc (0:ℝ) 1) :
    (occupation P B e l).Restarts P B e l := renew_restarts (occupation_fixed P B e hl)

theorem occupation_limit {L : Filter Z} {v : Z → S → Law S} (B : Set S) (e : Law S)
    (hl : l ∈ Ioc (0:ℝ) 1) (hv : ∀ s, Tendsto (fun k => v k s) L (𝓝 (P s))) :
    Tendsto (fun k => occupation (v k) B e l) L (𝓝 (occupation P B e l)) := by
  apply tendsto_def.mpr
  intro U hU
  have he : ∀ᶠ k in L, ∀ q : Law S, renew (v k) B e l (Ioc_subset_Icc_self hl) q = q → q ∈ U := by
    apply eventually_compact
    intro q
    by_cases hq : renew P B e l (Ioc_subset_Icc_self hl) q = q
    · have eq := (renew_restarts hq).unique (occupation_restarts P B e hl) hl
      subst q
      filter_upwards [tendsto_snd.eventually hU] with y hy
      exact fun _ => hy
    have hs : Tendsto Prod.snd (L ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
    have hh := renew_limit (v:=fun y : Z × Law S => v y.1) (Ioc_subset_Icc_self hl)
      B e hs (fun s => (hv s).comp tendsto_fst)
    exact (eventually_distinct hh hs hq).mono fun _ hn he => (hn he).elim
  exact he.mono fun _ hh => hh _ (occupation_fixed _ _ _ hl)

theorem bounded_gap (p q : Law S) {f : S → ℝ} (hf : ∀ s, |f s| ≤ ε) :
    |p.avg f - q.avg f| ≤ 2*ε := by
  have h : |p.avg f| ≤ ε := p.abs_le (fun s _ => hf s)
  have h' : |q.avg f| ≤ ε := q.abs_le (fun s _ => hf s)
  exact (abs_sub _ _).trans ((add_le_add h h').trans_eq (two_mul ε).symm)

theorem Restarts.drift (h : p.Restarts P B e l) (hl : 0 ≤ l)
    {f : S → ℝ} (hf : ∀ s, |f s| ≤ ε) :
    |(p.chain P).avg f - p.avg f| ≤ (l + (p.chain P).rate B) * (2*ε) := by
  let q := p.chain P
  let g (s) := (reset B e s).avg f
  have hb : |q.avg f - q.avg g| ≤ q.rate B * (2*ε) := by
    have hh (t) : |f t - g t| ≤ (if t ∉ B then 1 else 0) * (2*ε) := by
      by_cases ht : t ∈ B
      · simp [g,reset,ht]
      rw [if_pos ht,one_mul,← dirac_avg t f]
      exact bounded_gap _ _ hf
    rw [← Law.sub,rate,← Law.mul_right,_root_.abs_le]
    constructor
    · rw [← neg_one_mul,← q.mul (-1)]
      apply q.mono
      intro t
      rw [neg_one_mul]
      exact (_root_.abs_le.mp (hh t)).1
    exact q.mono fun t => (_root_.abs_le.mp (hh t)).2
  have ha : |q.avg g - e.avg f| ≤ 2*ε := by
    rw [show q.avg g = (q.chain (reset B e)).avg f from (chain_avg _ _ _).symm]
    exact bounded_gap _ _ hf
  have he : q.avg f - p.avg f = l*(q.avg g - e.avg f) + (q.avg f - q.avg g) := by
    rw [h f]
    unfold g q
    ring
  rw [he,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hl]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hl) hb

end SG.Law
end
end

/-! ## GameTheory.Occupation.Adaptive -/
section
/-! The discount chosen at a class depends continuously on the
candidate's live reward under its restart law. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {l m r : ℝ}

def adjustRate (l m r : ℝ) :=
  l^2 + (l-l^2)*min 1 (max 0 ((m-r)/Real.sqrt l))

theorem adjust_range (hl : l ∈ Ioc (0:ℝ) 1) (m r : ℝ) :
    adjustRate l m r ∈ Ioc (0:ℝ) l := by
  have he : 0 ≤ l - l^2 := by nlinarith [hl.1,hl.2]
  exact ⟨add_pos_of_pos_of_nonneg (pow_pos hl.1 _) (mul_nonneg he
    (le_min zero_le_one (le_max_left _ _))),
    (add_le_add le_rfl (mul_le_of_le_one_right he (min_le_left 1 _))).trans_eq
      (add_sub_cancel _ _)⟩

theorem adjust_surplus (hl : l ∈ Ioc (0:ℝ) 1) (hm : 0 ≤ m) (hr : r ≤ 1) :
    adjustRate l m r * (r-m) ≤ l^2 := by
  by_cases hh : m ≤ r
  · rw [adjustRate,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh)
      (Real.sqrt_nonneg l)),min_eq_right zero_le_one,mul_zero,add_zero]
    exact mul_le_of_le_one_right (sq_nonneg l) (by linarith)
  exact (mul_nonpos_of_nonneg_of_nonpos (adjust_range hl _ _).1.le
    (sub_nonpos.mpr (not_le.mp hh).le)).trans (sq_nonneg _)

theorem adjust_short (hl : 0 < l) (hh : r ≤ m - Real.sqrt l) :
    adjustRate l m r = l := by
  have hu : 1 ≤ (m-r) / Real.sqrt l := (le_div_iff₀ (Real.sqrt_pos.mpr hl)).mpr (by linarith)
  rw [adjustRate,min_eq_left (hu.trans (le_max_right _ _)),mul_one]
  ring

namespace Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] (G : Game S A) {D B T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x : S → Profile A} {η w t : ℝ} {C : Smoothing I η} {p : Law S}

def matrix (x : S → Profile A) (s : S) := G.trans s (x s)

def outflow (B : Set S) (x : S → Profile A) (p : Law S) := (p.chain (G.matrix x)).rate B

def occupation (B : Set S) (h : B.Nonempty) (l : ℝ) (x : S → Profile A) :=
  Law.occupation (G.matrix x) B (Law.uniformOn B h) l

theorem outflow_avg (B : Set S) (x : S → Profile A) (p : Law S) :
    G.outflow B x p = p.avg (fun s => G.leave B s (x s)) :=
  Law.chain_avg _ _ _

theorem outflow_unit (B : Set S) (x : S → Profile A) (p : Law S) :
    G.outflow B x p ∈ Icc (0:ℝ) 1 := Law.rate_unit _ _

theorem occupation_on (B : Set S) (h : B.Nonempty) (hl : l ∈ Ioc (0:ℝ) 1) (x : S → Profile A) :
    (G.occupation B h l x).On B :=
  (Law.occupation_restarts _ _ _ hl).on (Law.uniform_on _ _)

theorem occupation_continuous (B : Set S) (h : B.Nonempty) (hl : l ∈ Ioc (0:ℝ) 1) :
    Continuous (G.occupation B h l) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact Law.occupation_limit B (Law.uniformOn _ h) hl
    (fun s => G.trans_limit s (continuous_apply s).continuousAt.tendsto)

def adaptive (T : Set S) (t : ℝ) (x : S → Profile A) (s : S) (i : I) :=
  if h : s ∉ T then
    let p := G.occupation (G.cluster T s) (G.cluster_class h).nonempty (G.schedule t) x
    adjustRate (G.schedule t) (G.level s i) (G.income x p i)
  else G.schedule t

theorem adaptive_eq (h : B.Nonempty) (hs : s ∉ T) (hc : G.cluster T s = B)
    (t : ℝ) (x : S → Profile A) (i : I) :
    G.adaptive T t x s i = adjustRate (G.schedule t) (G.level s i)
      (G.income x (G.occupation B h (G.schedule t) x) i) := by
  subst B
  simp only [adaptive,dif_pos hs]

variable {G}
theorem adaptive_range (ht : G.Tuning t l) (he : l = G.schedule t)
    (T : Set S) (x : S → Profile A) (s : S) (i : I) :
    G.adaptive T t x s i ∈ Ioc (0:ℝ) l := by
  subst l
  unfold adaptive
  split
  · exact adjust_range ht.unit _ _
  exact ⟨ht.unit.1,le_rfl⟩

variable [∀ i, Nonempty (A i)]

theorem adaptive_coupled (hb : G.Normal) (T : Set S) : G.Coupled (G.adaptive T) := by
  filter_upwards [scheduled hb] with t ht
  refine ⟨?_,fun x s => ⟨_,ht,adaptive_range ht rfl T x s⟩⟩
  intro s i
  by_cases hs : s ∉ T
  · let p := G.occupation (G.cluster T s) (G.cluster_class hs).nonempty (G.schedule t)
    have hc : Continuous (fun x => G.income x (p x) i) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact tendsto_pi_nhds.mp (G.income_limit tendsto_id
        (G.occupation_continuous _ _ ht.unit).continuousAt.tendsto) i
    simp only [adaptive,dif_pos hs,adjustRate]
    exact continuous_const.add (continuous_const.mul (continuous_const.min
      (continuous_const.max ((continuous_const.sub hc).div_const _))))
  simp only [adaptive,dif_neg hs]; exact continuous_const

def Global (G : Game S A) (T : Set S) (C : Smoothing I η) (v : I → ℝ)
    (x : S → Profile A) (u : ℝ → S → Profile A) :=
  ∀ s ∉ T, G.Candidate T C Tᶜ s v (G.constant T v) vanish id
    (fun t => G.adaptive T t (u t) s) (fun t => u t s) (x s)

theorem Bottom.global (h : G.Bottom T C v w) (H : G.Obstruction T η) :
    ∃ x u, G.Global T C v x u := h.choose H (adaptive_coupled H.bounded.normal T)

end Game
end SG
end
end

/-! ## GameTheory.Occupation.Balance -/
section
/-! Averaging discounted advantages using the restart identity.
The error is explicit and uniform across all profiles. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] (G : Game S A) {B T : Set S} {s : S} {v : I → ℝ}
  {x : S → Profile A} {η t l α : ℝ} {C : Smoothing I η} {p : Law S} {i : I}

def extra (T : Set S) (η : ℝ) (v : I → ℝ) (s : S) (y : Profile A) (i : I) :=
  if G.Floor η s v i then η/8 * G.leave Tᶜ s y else 0

def net (T : Set S) (η : ℝ) (v : I → ℝ) (s : S) (y : Profile A) (i : I) :=
  G.V s y i + G.extra T η v s y i

theorem multi_net (T : Set S) (η : ℝ) (v : I → ℝ) (s : S) (i : I) :
    Multi (fun y => G.net T η v s y i) := by
  apply (G.multi_V s i).add
  by_cases h : G.Floor η s v i
  · simp only [extra,if_pos h]; exact (G.multi_leave _ _).mul _
  simp only [extra,if_neg h]
  exact Multi.const _

theorem adv_avg (i : I) (α : ℝ) (x : S → Profile A) (p : Law S) :
    p.avg (fun s => G.adv i α s (x s)) = α * G.income x p i +
      (1-α)*(p.chain (G.matrix x)).avg (G.value i α) - p.avg (G.value i α) := by
  simp only [adv_eq,Law.sub,Law.add,Law.mul,Law.chain_avg,matrix,income,reward]

theorem avg_V (i : I) (x : S → Profile A) (p : Law S) :
    p.avg (fun s => G.V s (x s) i) = (p.chain (G.matrix x)).avg (fun t => G.level t i) -
      p.avg (fun t => G.level t i) := by
  simp only [V,Pi.sub_apply,Law.sub,Law.chain_avg,matrix,earn]

variable {G}
theorem ClassSet.V_zero (h : G.ClassSet T B) (hs : s ∈ B) {y : Profile A}
    (hy : G.Stays B s y) : G.V s y = 0 :=
  sub_eq_zero.mpr (hy.earn (fun t ht => h.equal t ht s hs))

theorem ClassSet.net_zero (h : G.ClassSet T B) (hs : s ∈ B) {y : Profile A}
    (hy : G.Stays B s y) : G.net T η v s y i = 0 := by
  simp [net,h.V_zero hs hy,extra,leave_zero.mpr (hy.mono h.live)]

theorem Bottom.net_level [∀ i, Nonempty (A i)] (h : G.Bottom T C v t) (H : G.Obstruction T η) (hg : G.Generic T C)
    (hs : s ∉ T) (y : Profile A) (hf : G.Floor η s v i) :
    G.change Tᶜ s v (G.constant T v) y i = G.net T η v s y i := by
  let p := G.trans s y
  let r := fun t => if t ∉ Tᶜ then (1:ℝ) else 0
  have he (u) : fill Tᶜ v (G.constant T v) u i - v i =
      G.level u i - G.level s i + η/8 * r u := by
    by_cases hu : u ∉ T
    · rw [fill_in (show u ∈ Tᶜ from hu),h.floor H hg hs hu hf]
      simp [r,hu]
    rw [fill_out (show u ∉ Tᶜ from hu),h.prices.final u (not_not.mp hu)]
    simp only [r,if_pos (show u ∉ Tᶜ from hu),mul_one]
    rw [hf]
    ring
  have hp := congrArg p.avg (funext he)
  rw [Law.sub,Law.const,Law.add,Law.sub,Law.const,Law.mul] at hp
  rw [net,extra,if_pos hf]
  have er : p.rate Tᶜ = p.avg r := by
    apply p.cong
    intro u _
    by_cases he : u ∉ Tᶜ <;> simp only [r,he,if_true,if_false]
  rw [← er] at hp
  exact hp

variable [∀ i, Nonempty (A i)]

theorem ClassSet.V_abs (h : G.ClassSet T B) (hb : G.Normal) (hs : s ∈ B)
    (y : Profile A) (i : I) : |G.V s y i| ≤ G.leave B s y := by
  let p := G.trans s y
  have hf (t) : |G.level t i - G.level s i| ≤ (if t ∉ B then 1 else 0) := by
    by_cases ht : t ∈ B
    · simp [h.equal _ ht _ hs,ht]
    rw [if_pos ht]
    have ha := level_within hb t i
    have hc := level_within hb s i
    exact abs_sub_le_iff.mpr ⟨by linarith [ha.2,hc.1],by linarith [ha.1,hc.2]⟩
  change |p.avg (fun t => G.level t i) - G.level s i| ≤ p.rate B
  rw [← p.const (G.level s i),← Law.sub,abs_le,Law.rate]
  constructor
  · rw [← neg_one_mul,← p.mul (-1)]
    exact p.mono fun t => by rw [neg_one_mul]; exact (abs_le.mp (hf t)).1
  exact p.mono fun t => (abs_le.mp (hf t)).2

theorem ClassSet.avg_V_bound (h : G.ClassSet T B) (hb : G.Normal) (hp : p.On B)
    (x : S → Profile A) (i : I) :
    |p.avg (fun s => G.V s (x s) i)| ≤ G.outflow B x p := by
  rw [outflow_avg,abs_le]
  constructor
  · rw [← neg_one_mul,← p.mul (-1)]
    exact p.mono_pos fun s hs => by rw [neg_one_mul]; exact (abs_le.mp (h.V_abs hb (hp s hs) _ i)).1
  exact p.mono_pos fun s hs => (abs_le.mp (h.V_abs hb (hp s hs) _ i)).2

theorem ClassSet.adv_balance (h : G.ClassSet T B) (hb : G.Normal)
    (ht : G.Tuning t l) (ha : α ∈ Ioc (0:ℝ) l) (hs : s ∈ B)
    (hp : p.Restarts (G.matrix x) B (Law.uniformOn B h.nonempty) l) (i : I) :
    p.avg (fun s => G.adv i α s (x s)) ≤ p.avg (fun s => G.V s (x s) i) +
      α * (G.income x p i - G.level s i) + (l + G.outflow B x p) * (3*t^8 + l) := by
  let q := p.chain (G.matrix x)
  let m := fun t => G.level t i
  let d := fun s => G.value i α s - m s
  have hh := ht.levels α ha i
  have he : |q.avg d - p.avg d| ≤ (l + G.outflow B x p)*(2*t^8) :=
    hp.drift ht.unit.1.le hh
  have hd : |q.avg d| ≤ t^8 := q.abs_le fun s _ => hh s
  have hon := hp.on (Law.uniform_on _ _)
  have hm : p.avg m = G.level s i := hon.avg (fun u hu => congrFun (h.equal _ hu _ hs) _)
  have hv : |q.avg m - p.avg m| ≤ G.outflow B x p := by
    simpa only [avg_V] using h.avg_V_bound hb hon x i
  have eq (r : Law S) : r.avg (G.value i α) = r.avg d + r.avg m := by
    unfold d; rw [Law.sub,sub_add_cancel]
  have hl : α * (t^8 + G.outflow B x p) ≤ l * (t^8 + G.outflow B x p) :=
    mul_le_mul_of_nonneg_right ha.2 (add_nonneg (by positivity) (G.outflow_unit B x p).1)
  rw [adv_avg,avg_V,eq,eq]
  change α * G.income x p i + (1-α)*(q.avg d + q.avg m) - (p.avg d + p.avg m) ≤
    q.avg m - p.avg m + _ + _
  have hu : -(t^8 + G.outflow B x p) ≤ q.avg d + q.avg m - p.avg m := by
    linarith [(abs_le.mp hd).1,(abs_le.mp hv).1]
  rw [← hm]
  linarith [(abs_le.mp he).2,mul_le_mul_of_nonneg_left hu ha.1.le,
    mul_nonneg (G.outflow_unit B x p).1 (pow_nonneg ht.pos.le 8),sq_nonneg l]

end SG.Game
end
end

/-! ## GameTheory.Occupation.Pool -/
section
/-! The final communication class. For a class reached without a
merger the original global selection gives one balance per player. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T D : Set S} {s : S} {v : I → ℝ}
  {x : S → Profile A} {η w t : ℝ} {C : Smoothing I η} {i : I} {u : ℝ → S → Profile A}

structure Pool (G : Game S A) (T B : Set S) : Prop extends G.ClassSet T B where
  full : ∀ s ∈ B, G.cluster T s = B

structure Ready (G : Game S A) (B : Set S) (x : S → Profile A) : Prop where
  stays : ∀ s ∈ B, G.Stays B s (x s)
  eligible : ∀ s ∈ B, ∀ i, G.Eligible B s (x s) i

theorem Eligible.larger {y : Profile A} (h : G.Eligible B s y i) (hd : B ⊆ D) :
    G.Eligible D s y i := ⟨h.1,fun b hn => h.2 b (fun hs => hn (hs.mono hd))⟩

namespace Pool
variable (h : G.Pool T B)

def law (h : G.Pool T B) (t : ℝ) (x : S → Profile A) :=
  G.occupation B h.nonempty (G.schedule t) x

def pay (h : G.Pool T B) (t : ℝ) (x : S → Profile A) := G.income x (h.law t x)

def rate (h : G.Pool T B) (t : ℝ) (x : S → Profile A) := G.outflow B x (h.law t x)

def err (h : G.Pool T B) (t : ℝ) (x : S → Profile A) :=
  (G.schedule t + h.rate t x)*(3*t^8 + G.schedule t)

include h
theorem common (hs : s ∈ B) (t : ℝ) (x : S → Profile A) (i : I) (r : S) (hr : r ∈ B) :
    G.adaptive T t x r i = adjustRate (G.schedule t) (G.level s i) (h.pay t x i) := by
  rw [G.adaptive_eq h.nonempty (h.live hr) (h.full r hr),h.equal r hr s hs]; rfl

theorem support (ht : G.Tuning t (G.schedule t)) (x : S → Profile A) :
    (h.law t x).On B := G.occupation_on _ _ ht.unit _

theorem rate_nn (t : ℝ) (x : S → Profile A) : 0 ≤ h.rate t x := (G.outflow_unit _ _ _).1

theorem avg_rate (t : ℝ) (x : S → Profile A) :
    (h.law t x).avg (fun s => G.leave B s (x s)) = h.rate t x := (G.outflow_avg _ _ _).symm

theorem pay_unit (hb : G.Normal) (t : ℝ) (x : S → Profile A) (i : I) :
    h.pay t x i ∈ Icc (0:ℝ) 1 := (h.law t x).range (fun s => reward_range hb s (x s) i)

end Pool

variable [∀ i, Nonempty (A i)]

theorem Global.net_adv (g : G.Global T C v x u) (h : G.Bottom T C v w) (H : G.Obstruction T η)
    (hg : G.Generic T C) (hc : G.Pool T B) (hx : G.Ready B x) :
    ∀ᶠ t in vanish, ∀ s ∈ B, ∀ i, 0 ≤ G.adv i (G.adaptive T t (u t) s i) s (u t s) +
      G.extra T η v s (u t s) i := by
  apply eventually_all.mpr
  intro s
  by_cases hs : s ∈ B
  · have hl := hc.live hs
    have he : ∀ᶠ t in vanish, ∀ i, 0 ≤ G.adv i (G.adaptive T t (u t) s i) s (u t s) +
        G.extra T η v s (u t s) i := by
      apply eventually_all.mpr
      intro i
      filter_upwards [(g s hl).discount ((hx.eligible s hs i).larger hc.live),vanish_small]
        with t ht ht'
      change 0 ≤ G.adv i (G.adaptive T t (u t) s i) s (u t s) +
        G.bonus Tᶜ s v (G.constant T v) η t i (u t s) at ht
      by_cases hf : G.Floor η s v i
      · rw [bonus,if_pos hf,h.net_level H hg hl _ hf,net,add_sub_cancel_left] at ht
        apply ht.trans
        apply add_le_add le_rfl
        apply mul_le_of_le_one_left _ (sub_le_self _ ht'.1.le)
        rw [extra,if_pos hf]
        exact mul_nonneg (by linarith [H.pos]) (G.leave_unit _ _ _).1
      simpa only [extra,bonus,if_neg hf] using ht
    exact he.mono fun _ hh _ => hh
  exact Eventually.of_forall fun _ he => (hs he).elim

theorem Pool.balance (hc : G.Pool T B) (hs : s ∈ B)
    (g : G.Global T C v x u) (h : G.Bottom T C v w) (H : G.Obstruction T η)
    (hg : G.Generic T C) (hx : G.Ready B x) :
    ∀ᶠ t in vanish, ∀ i,
      -(hc.err t (u t)) ≤ (hc.law t (u t)).avg (fun y => G.net T η v y (u t y) i) +
        adjustRate (G.schedule t) (G.level s i) (hc.pay t (u t) i) *
          (hc.pay t (u t) i - G.level s i) := by
  filter_upwards [scheduled H.bounded.normal,g.net_adv h H hg hc hx] with t ht he
  intro i
  let α := adjustRate (G.schedule t) (G.level s i) (hc.pay t (u t) i)
  let p := hc.law t (u t)
  have ha : α ∈ Ioc (0:ℝ) (G.schedule t) := adjust_range ht.unit _ _
  have hh : 0 ≤ p.avg (fun r => G.adv i α r (u t r) + G.extra T η v r (u t r) i) := by
    apply p.lower_pos
    intro r hr
    have hb := hc.support ht (u t) r hr
    rw [show α = _ from (hc.common hs t _ i r hb).symm]
    exact he r hb i
  have hp : p.Restarts (G.matrix (u t)) B (Law.uniformOn B hc.nonempty) (G.schedule t) :=
    Law.occupation_restarts _ _ _ ht.unit
  have hu := hc.adv_balance H.bounded.normal ht ha hs hp i
  rw [Law.add] at hh
  simp only [net,Law.add]
  change -((G.schedule t + G.outflow B (u t) p)*(3*t^8 + G.schedule t)) ≤
    p.avg (fun y => G.V y (u t y) i) + p.avg (fun y => G.extra T η v y (u t y) i) +
      α * (G.income (u t) p i - G.level s i)
  linarith

end SG.Game
end
end

/-! ## GameTheory.Occupation.Ranking -/
section
/-! A finite weighted version of the last lexicographic argument.
Starting with the final class, carry the inequality backwards through
each restriction. It needs to hold only on minimal exits from that class. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T D E : Set S} {s : S} {x : S → Profile A} {i : I}

def Ranking (G : Game S A) (B D : Set S) (x : S → Profile A) :=
  ∃ (M : ℝ) (w : I → ℝ), 0 ≤ M ∧ (∀ i, 0 ≤ w i) ∧
    ∀ s ∈ B, ∀ J a, G.Exit B s (x s) J a →
      let y := replaceAt (x s) a J
      G.leave B s y + ∑ i, w i * G.V s y i ≤ M * G.leave D s y

def Highest (G : Game S A) (D E : Set S) (i : I) :=
  E ⊆ D ∧ ∀ s ∈ E, ∀ t ∈ D, G.level t i ≤ G.level s i ∧ (G.level t i = G.level s i → t ∈ E)

theorem rank_self (G : Game S A) (B : Set S) (x : S → Profile A) : G.Ranking B B x := by
  refine ⟨1,0,zero_le_one,fun _ => le_rfl,?_⟩
  simp

theorem Ranking.reach (h : G.Ranking B E x)
    (he : ∀ s ∈ B, ∀ J a, G.Exit B s (x s) J a →
      G.Stays D s (replaceAt (x s) a J) → G.Stays E s (replaceAt (x s) a J)) :
    G.Ranking B D x := by
  obtain ⟨M,w,hM,hw,hi⟩ := h
  obtain ⟨R,hR,hr⟩ := finite_bound (fun p : S × Finset I × Joint A =>
    let y := replaceAt (x p.1) p.2.2 p.2.1
    G.leave E p.1 y / G.leave D p.1 y)
  refine ⟨M*R,w,mul_nonneg hM hR,hw,?_⟩
  intro s hs J a ha
  dsimp only
  apply (hi s hs J a ha).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  by_cases hn : G.Stays D s (replaceAt (x s) a J)
  · rw [leave_zero.mpr hn,leave_zero.mpr (he s hs J a ha hn),mul_zero]
  exact (div_le_iff₀ (leave_pos.mpr hn)).mp (hr (s,J,a))

variable [∀ i, Nonempty (A i)]

theorem Highest.estimate (he : G.Highest D E i) (hb : G.Normal) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ E, ∀ y : Profile A,
      d * G.leave E s y + G.V s y i ≤ (1+d) * G.leave D s y := by
  obtain ⟨d,hd,_,hh⟩ := small_positive (fun p : S × S => G.level p.1 i - G.level p.2 i)
    zero_lt_one
  refine ⟨d,hd,fun s hs y => ?_⟩
  let p := G.trans s y
  let e := fun t => if t ∉ E then (1:ℝ) else 0
  let r := fun t => if t ∉ D then (1:ℝ) else 0
  have hu : p.avg (fun t => d*e t + (G.level t i - G.level s i)) ≤
      p.avg (fun t => (1+d)*r t) := by
    apply p.mono
    intro t
    by_cases ht : t ∈ D
    · have ha := he.2 s hs t ht
      by_cases ht' : t ∈ E
      · simp only [e,r,if_neg (not_not.mpr ht),if_neg (not_not.mpr ht'),mul_zero,zero_add]
        exact sub_nonpos.mpr ha.1
      have hl : G.level t i < G.level s i := ha.1.lt_of_ne (fun h => ht' (ha.2 h))
      have hm : d < G.level s i - G.level t i := hh (s,t) (sub_pos.mpr hl)
      simp only [e,r,if_neg (not_not.mpr ht),if_pos ht',mul_zero,mul_one]
      linarith
    have hn : t ∉ E := fun hu => ht (he.1 hu)
    simp only [e,r,if_pos ht,if_pos hn,mul_one]
    linarith [(level_within hb t i).2,(level_within hb s i).1]
  rw [Law.add,Law.mul,Law.sub,Law.const,Law.mul] at hu
  exact hu

theorem Ranking.highest (h : G.Ranking B E x) (hb : G.Normal)
    (he : G.Highest D E i) (hs : B ⊆ E) : G.Ranking B D x := by
  obtain ⟨M,w,hM,hw,hi⟩ := h
  obtain ⟨d,hd,hh⟩ := he.estimate hb
  let R := M/d
  have hr : 0 ≤ R := div_nonneg hM hd.le
  refine ⟨R*(1+d),fun j => w j + if j = i then R else 0,by positivity,?_,?_⟩
  · intro j
    exact add_nonneg (hw j) (by split; exact hr; exact le_rfl)
  intro s hs' J a ha
  let y := replaceAt (x s) a J
  have he' := mul_le_mul_of_nonneg_left (hh s (hs hs') y) hr
  rw [mul_add,← mul_assoc,show R*d = M from div_mul_cancel₀ _ hd.ne'] at he'
  have h₀ : G.leave B s y + ∑ i, w i * G.V s y i ≤ M * G.leave E s y := hi s hs' J a ha
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',Finset.mem_univ,if_true]
  change G.leave B s y + ((∑ j, w j * G.V s y j) + R * G.V s y i) ≤ R*(1+d)*G.leave D s y
  linarith

end SG.Game
end
end

/-! ## GameTheory.Occupation.Slope -/
section
/-! The positive part of the common gradient supplies a single
nonnegative penalty for all true-terminal departures. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T D : Set S} {s r : S} {x : S → Profile A} {i : I}
  {y : Profile A} {J : Finset I} {a : Joint A} {v : I → ℝ} {η w : ℝ} {C : Smoothing I η}
  {u : ℝ → S → Profile A}

theorem Exit.widen (e : G.Exit B s y J a) (hd : B ⊆ D)
    (hl : ¬ G.Stays D s (replaceAt y a J)) : G.Exit D s y J a :=
  ⟨e.nonempty,hl,fun K hK => (e.minimal K hK).mono hd⟩

def slopeWeight (G : Game S A) (T : Set S) (C : Smoothing I η) (v : I → ℝ) (r : S) (i : I) :=
  max 0 (grad (G.W T C r) v i)

def Tied (G : Game S A) (T : Set S) (v : I → ℝ) (x : S → Profile A) (s : S) (a : Joint A) :=
  ∀ i, G.change Tᶜ s v (G.constant T v) (force (x s) i (a i)) i = 0

variable [∀ i, Nonempty (A i)]

theorem Bottom.slope (h : G.Bottom T C v w) (H : G.Obstruction T η)
    (hg : G.Generic T C) (hr : r ∉ T) (hs : s ∉ T) (y : Profile A) :
    (∑ i, G.slopeWeight T C v r i * G.net T η v s y i) ≤
      fderiv ℝ (G.W T C s) v (G.change Tᶜ s v (G.constant T v) y) := by
  rw [deriv_axes]
  apply sum_le_sum
  intro i _
  have he : grad (G.W T C r) v i = grad (G.W T C s) v i :=
    congrArg (fun f : (I → ℝ) →L[ℝ] ℝ => f (axis i)) ((h.agree r hr s hs).fderiv_eq (𝕜:=ℝ))
  rw [slopeWeight,he]
  let g := grad (G.W T C s) v i
  have hc := h.signs H hs
  by_cases hp : 0 < g
  · have hf : G.Floor η s v i := (show G.level s i - η/8 ≤ v i from
      (h.member s hs).1 i).eq_of_not_lt (fun hl => hp.not_le (hc.minus i hl)) |>.symm
    rw [max_eq_right hp.le,h.net_level H hg hs _ hf,mul_comm]
  rw [max_eq_left (not_lt.mp hp),zero_mul]
  by_cases hn : g < 0
  · have hv := (show v i ≤ 7/8 from (h.member s hs).2 i).eq_of_not_lt
      (fun hh => hn.not_le (hc.plus i hh))
    apply mul_nonneg_of_nonpos_of_nonpos _ hn.le
    exact sub_nonpos.mpr (((G.trans s y).upper fun t =>
      (h.pit H hs).filled.upper H t i).trans_eq hv.symm)
  have hh : grad (G.W T C s) v i = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
  rw [hh,mul_zero]

theorem Global.penalty (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hb : G.Pool T B) (hr : r ∈ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ B, ∀ a, G.Tied T v x s a → ∀ J, G.Exit B s (x s) J a →
      let y := replaceAt (x s) a J
      G.leave Tᶜ s y ≤ K * (-(∑ i, G.slopeWeight T C v r i * G.net T η v s y i)) := by
  let F (s : S) (y : Profile A) :=
    -(∑ i, G.slopeWeight T C v r i * G.net T η v s y i)
  obtain ⟨K,hK,hh⟩ := finite_bound (fun p : S × Finset I × Joint A =>
    let y := replaceAt (x p.1) p.2.2 p.2.1
    G.leave Tᶜ p.1 y / F p.1 y)
  refine ⟨K,hK,?_⟩
  intro s hs a ha J he
  let y := replaceAt (x s) a J
  have hl := hb.live hs
  have hm := h.slope H hg (hb.live hr) hl y
  change G.leave Tᶜ s y ≤ K * F s y
  by_cases hr' : G.Stays Tᶜ s y
  · rw [leave_zero.mpr hr']
    rw [hr'.zero,map_zero] at hm
    exact mul_nonneg hK (neg_nonneg.mpr hm)
  have hw := g s hl
  have hd := hw.pit.descent (hw.pit.cap hw.feasible) (he.widen hb.live hr') (matches_of ha)
  have hp : 0 < F s y := neg_pos.mpr (hm.trans_lt hd)
  exact (div_le_iff₀ hp).mp (hh (s,J,a))

end SG.Game
end
end

/-! ## GameTheory.Occupation.Weights -/
section
/-! Combining the lexicographic weights with the gradient. The
resulting inequality holds before taking any conditional limits. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T : Set S} {s r : S} {x : S → Profile A}
  {y : Profile A} {J : Finset I} {a : Joint A} {v : I → ℝ} {η w : ℝ} {C : Smoothing I η}
  {u : ℝ → S → Profile A}

theorem Obstruction.weighted_extra (H : G.Obstruction T η)
    (s : S) (y : Profile A) (v : I → ℝ) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∑ i, d i * G.net T η v s y i ≤
      (∑ i, d i * G.V s y i) + (∑ i, d i) * G.leave Tᶜ s y := by
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [net,mul_add]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (hd i)
  unfold extra
  split
  · exact mul_le_of_le_one_left (G.leave_unit _ _ _).1 (by linarith [H.small])
  exact (G.leave_unit _ _ _).1

variable [∀ i, Nonempty (A i)]

theorem Global.weights (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hb : G.Pool T B)
    (hd : G.Ranking B Tᶜ x) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i) ∧ ∀ s ∈ B, ∀ a, G.Tied T v x s a → ∀ J,
      G.Exit B s (x s) J a →
      let y := replaceAt (x s) a J
      G.leave B s y + ∑ i, d i * G.net T η v s y i < 0 := by
  obtain ⟨r,hr⟩ := hb.nonempty
  obtain ⟨K,hK,hk⟩ := g.penalty h H hg hb hr
  obtain ⟨M,d,hM,hw,he⟩ := hd
  let R := M + ∑ i, d i
  have hR : 0 ≤ R := add_nonneg hM (sum_nonneg fun i _ => hw i)
  let z := G.slopeWeight T C v r
  have hz (i) : 0 ≤ z i := le_max_left _ _
  refine ⟨fun i => 2*(d i + R*K*z i),fun i => mul_nonneg (by norm_num)
    (add_nonneg (hw i) (mul_nonneg (mul_nonneg hR hK) (hz i))),?_⟩
  intro s hs a ha J e
  let y := replaceAt (x s) a J
  have h₁ : G.leave B s y + ∑ i, d i * G.V s y i ≤ M * G.leave Tᶜ s y := he s hs J a e
  have h₂ : G.leave Tᶜ s y ≤ K * (-(∑ i, z i * G.net T η v s y i)) := hk s hs a ha J e
  have h₃ := H.weighted_extra s y v hw
  have h₄ : G.leave B s y + ∑ i, d i * G.net T η v s y i ≤ R * G.leave Tᶜ s y := by
    unfold R
    linarith
  have h₅ : 0 < G.leave B s y := leave_pos.mpr e.leaves
  change G.leave B s y + ∑ i, 2*(d i + R*K*z i) * G.net T η v s y i < 0
  have eq : (∑ i, 2*(d i + R*K*z i) * G.net T η v s y i) =
      2*((∑ i, d i * G.net T η v s y i) + R*K*(∑ i, z i * G.net T η v s y i)) := by
    rw [mul_sum,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  linarith [mul_le_mul_of_nonneg_left h₂ hR]

theorem Global.departure_bound (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hb : G.Pool T B)
    (hx : G.Ready B x) (hd : G.Ranking B Tᶜ x) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i) ∧ ∀ᶠ t in vanish,
      hb.rate t (u t) + ∑ i, d i * (hb.law t (u t)).avg
        (fun s => G.net T η v s (u t s) i) ≤ 0 := by
  obtain ⟨d,hd',he⟩ := g.weights h H hg hb hd
  refine ⟨d,hd',?_⟩
  let F := fun s y => (0:ℝ) - (G.leave B s y + ∑ i, d i * G.net T η v s y i)
  have hm (s) : Multi (F s) := (Multi.const _).sub ((G.multi_leave _ _).add
    (Multi.sum _ (fun i => (G.multi_net T η v s i).mul (d i))))
  have hh : ∀ᶠ t in vanish, ∀ s ∈ B, 0 ≤ F s (u t s) := by
    apply eventually_all.mpr
    intro s
    by_cases hs : s ∈ B
    · have ha := g s (hb.live hs)
      have hu := expand_exit (U:=G.Tied T v x s) (hx.stays s hs) (hm s)
        (fun y hy => by
          simp only [F,leave_zero.mpr hy,hb.net_zero hs hy,mul_zero,sum_const_zero,add_zero,
            sub_zero]) (fun a ht J e => sub_pos.mpr (he s hs a ht J e))
      obtain ⟨c,hc,hc'⟩ := hu
      filter_upwards [ha.conv.eventually hc',ha.binds] with t ht ht'
      intro _
      exact (mul_nonneg hc.le (G.leave_unit _ _ _).1).trans
        (ht (fun _ h' i => ht' i _ (joint_pos_iff.mp h' i)))
    exact Eventually.of_forall fun _ he => (hs he).elim
  filter_upwards [hh,scheduled H.bounded.normal] with t ht hs
  let p := hb.law t (u t)
  have hu : p.avg (fun s => G.leave B s (u t s) + ∑ i, d i * G.net T η v s (u t s) i) ≤ 0 :=
    p.upper_pos fun s hp => sub_nonneg.mp (ht s (hb.support hs _ s hp))
  rw [Law.add,p.sum Finset.univ (fun i s => d i * G.net T η v s (u t s) i)] at hu
  simp only [Law.mul] at hu
  rw [← hb.avg_rate]
  exact hu

end SG.Game
end
end

/-! ## GameTheory.Occupation.Rare -/
section
/-! Quantitative rate of departure from a final class reached without
a merger. The same error bound works simultaneously for all players. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG

theorem rate_algebra {p l e d : ℝ} (hp : 0 ≤ p) (hl : 0 < l) (hd : 0 ≤ d)
    (he : d * (e+l) ≤ 1/2) (hh : p ≤ d*((l+p)*e+l^2)) :
    p ≤ l * (2*(d*(e+l))) := by
  linarith [mul_nonneg hd (mul_nonneg hl.le hp),mul_le_mul_of_nonneg_left he hp]

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {B T : Set S} {s : S}
  {x : S → Profile A} {v : I → ℝ} {η w : ℝ} {C : Smoothing I η} {u : ℝ → S → Profile A}

theorem schedule_limit (hb : G.Normal) : Tendsto G.schedule vanish (𝓝 0) :=
  tendsto_const_nhds.squeeze' vanish_tends ((scheduled hb).mono fun _ h => h.disc.1.le)
    ((scheduled hb).mono fun _ h => h.disc.2)

theorem Pool.net_upper (hc : G.Pool T B) (H : G.Obstruction T η)
    {t : ℝ} (ht : G.Tuning t (G.schedule t)) (x : S → Profile A) (v : I → ℝ) (i : I) :
    (hc.law t x).avg (fun s => G.net T η v s (x s) i) ≤ 2*hc.rate t x := by
  rw [← hc.avg_rate,← Law.mul]
  apply Law.mono_pos
  intro s hs
  have hh := (abs_le.mp (hc.V_abs H.bounded.normal (hc.support ht x s hs) (x s) i)).2
  have he : G.extra T η v s (x s) i ≤ G.leave B s (x s) := by
    have h₁ := (G.leave_unit B s (x s)).1
    unfold extra
    split
    · apply (mul_le_of_le_one_left (G.leave_unit _ _ _).1 (by linarith [H.small])).trans
      apply Law.mono
      intro t
      by_cases ht : t ∉ Tᶜ
      · have hb : t ∉ B := fun he => ht (hc.live he)
        rw [if_pos ht,if_pos hb]
      rw [if_neg ht]; split <;> simp
    exact h₁
  unfold net
  linarith

theorem Global.rare (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hc : G.Pool T B)
    (hx : G.Ready B x) (hd : G.Ranking B Tᶜ x) :
    ∃ e : ℝ → ℝ, Tendsto e vanish (𝓝 0) ∧ ∀ᶠ t in vanish,
      hc.rate t (u t) ≤ G.schedule t * e t := by
  obtain ⟨d,hd',he⟩ := g.departure_bound h H hg hc hx hd
  obtain ⟨s,hs⟩ := hc.nonempty
  let D := ∑ i, d i
  have hn : 0 ≤ D := sum_nonneg fun i _ => hd' i
  let b := fun t => 3*t^8 + G.schedule t
  let a := fun t => D * (b t + G.schedule t)
  have hl := schedule_limit H.bounded.normal
  have ht : Tendsto a vanish (𝓝 0) := by
    simpa only [id_eq,zero_pow (by decide : 8 ≠ 0),mul_zero,add_zero] using
      ((((vanish_tends.pow 8).const_mul 3).add hl).add hl).const_mul D
  refine ⟨fun t => 2*a t,by simpa using ht.const_mul 2,?_⟩
  filter_upwards [he,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    scheduled H.bounded.normal,hc.balance hs g h H hg hx] with t hw ha ht' hb
  apply rate_algebra (hc.rate_nn _ _) ht'.unit.1 hn ha.le
  let p := hc.law t (u t)
  have hh : (∑ i, d i * (-(hc.err t (u t) + G.schedule t ^ 2))) ≤
      ∑ i, d i * p.avg (fun r => G.net T η v r (u t r) i) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hd' i)
    have h₀ := adjust_surplus ht'.unit (level_within H.bounded.normal s i).1
      (hc.pay_unit H.bounded.normal t (u t) i).2
    unfold p
    linarith [hb i]
  rw [← sum_mul] at hh
  change hc.rate t (u t) ≤ D * (hc.err t (u t) + G.schedule t ^ 2)
  unfold p at hh
  unfold D
  linarith

theorem Global.earnings (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hc : G.Pool T B) (hs : s ∈ B)
    (hx : G.Ready B x) (hd : G.Ranking B Tᶜ x) :
    ∃ e : ℝ → ℝ, Tendsto e vanish (𝓝 0) ∧ ∀ᶠ t in vanish,
      ∀ i, G.level s i - e t ≤ hc.pay t (u t) i := by
  obtain ⟨e,he,hr⟩ := g.rare h H hg hc hx hd
  let b := fun t => 3*t^8 + G.schedule t
  have hl := schedule_limit H.bounded.normal
  have hb : Tendsto b vanish (𝓝 0) := by simpa using ((vanish_tends.pow 8).const_mul 3).add hl
  refine ⟨fun t => Real.sqrt (G.schedule t) + 2*b t + 2*e t,?_,?_⟩
  · simpa using (hl.sqrt.add (hb.const_mul 2)).add (he.const_mul 2)
  filter_upwards [hr,he.eventually (gt_mem_nhds zero_lt_one),scheduled H.bounded.normal,
    hc.balance hs g h H hg hx] with t hp ht ht' hh
  have h₁ := ht'.unit.1
  have h₂ := hc.rate_nn t (u t)
  have hu := hp.trans (mul_le_of_le_one_right h₁.le ht.le)
  have hn : 0 ≤ e t := nonneg_of_mul_nonneg_right (h₂.trans hp) h₁
  have h₀ : 0 ≤ b t := add_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht'.pos.le _)) h₁.le
  intro i
  by_cases hi : hc.pay t (u t) i ≤ G.level s i - Real.sqrt (G.schedule t)
  · have hw := hh i
    rw [adjust_short h₁ hi] at hw
    have hE : hc.err t (u t) ≤ 2*G.schedule t*b t :=
      mul_le_mul_of_nonneg_right (by linarith) h₀
    apply le_of_mul_le_mul_left _ h₁
    linarith [hc.net_upper H ht' (u t) v i,mul_nonneg h₁.le (Real.sqrt_nonneg (G.schedule t))]
  linarith

end Game
end SG
end
end

/-! ## GameTheory.Occupation.Collected -/
section
/-! A limiting invariant distribution from restart laws.
This closes the no-merger branch once the terminal class and the
restriction inequality have been supplied. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T : Set S} {s : S}
  {x : S → Profile A} {v : I → ℝ} {η w : ℝ} {C : Smoothing I η}
  {p e : Law S} {L : Filter Z} {u : Z → S → Profile A} {q : Z → Law S}

theorem matrix_limit (G : Game S A) (hu : Tendsto u L (𝓝 x)) (hq : Tendsto q L (𝓝 p)) :
    Tendsto (fun k => (q k).chain (G.matrix (u k))) L (𝓝 (p.chain (G.matrix x))) :=
  Law.chain_limit hq (fun s => G.trans_limit s (tendsto_pi_nhds.mp hu s))

theorem invariant_limit [L.NeBot] (hu : Tendsto u L (𝓝 x)) (hq : Tendsto q L (𝓝 p))
    (hi : ∀ᶠ k in L, G.Invariant (u k) (q k)) : G.Invariant x p := by
  intro f
  have hh := Law.tendsto_fixed (G.matrix_limit hu hq) f
  simp only [Law.chain_avg,matrix] at hh
  exact tendsto_nhds_unique hh ((Law.tendsto_fixed hq f).congr' (hi.mono fun _ he => (he f).symm))

theorem restart_limit [L.NeBot] (hu : Tendsto u L (𝓝 x)) (hq : Tendsto q L (𝓝 p))
    (hx : ∀ s ∈ B, G.Stays B s (x s)) (he : e.On B)
    {l : Z → ℝ} (hl : Tendsto l L (𝓝 0))
    (hr : ∀ᶠ k in L, (q k).Restarts (G.matrix (u k)) B e (l k)) :
    p.On B ∧ G.Invariant x p := by
  have hp := Law.On.limit hq (hr.mono fun _ h => h.on he)
  have hon : (p.chain (G.matrix x)).On B :=
    p.chain_on (fun s hs t ht => (hx s (hp s hs)).support ht)
  refine ⟨hp,fun f => ?_⟩
  let g := fun t => (Law.reset B e t).avg f
  have heq : (p.chain (G.matrix x)).avg g = (p.chain (G.matrix x)).avg f := by
    apply Law.cong
    intro t ht
    simp only [g,Law.reset,if_pos (hon t ht),Law.dirac_avg]
  have ht := ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub hl).mul
    (Law.tendsto_fixed (G.matrix_limit hu hq) g)).add (hl.mul_const (e.avg f))
  rw [sub_zero,one_mul,zero_mul,add_zero,heq,Law.chain_avg] at ht
  exact tendsto_nhds_unique (ht.congr' (hr.mono fun _ hh => (hh f).symm)) (Law.tendsto_fixed hq f)

def Collected (G : Game S A) (B : Set S) (x : S → Profile A) :=
  ∃ p : Law S, p.On B ∧ G.Invariant x p ∧ ∀ s ∈ B, ∀ i, G.level s i ≤ G.income x p i

theorem Collected.stays (h : G.Collected B x) (hb : G.ClassSet T B) (hx : G.Ready B x) :
    G.StaysSome T G.level := by
  obtain ⟨p,hp,hi,hr⟩ := h
  obtain ⟨s,hs⟩ := hb.nonempty
  refine ⟨B,hb.live,G.income x p,hb.nonempty,fun e he =>
    (hb.comm s hs e he).weaken (fun i => add_le_add (hr s hs i) le_rfl),
    x,p,hp,hi,fun t ht => ⟨hx.stays _ ht,test_iff.mpr ?_⟩,fun _ => rfl⟩
  intro i b
  rw [add_zero]
  exact (sub_nonpos.mp ((hx.eligible t ht i).1 b)).trans (hr t ht i)

variable [∀ i, Nonempty (A i)] {u : ℝ → S → Profile A}

theorem Global.collected (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hc : G.Pool T B)
    (hx : G.Ready B x) (hd : G.Ranking B Tᶜ x) : G.Collected B x := by
  let q := fun t => hc.law t (u t)
  obtain ⟨p,hp⟩ := vanish_limit q
  let Y := fun t s => if s ∈ B then u t s else x s
  have hy : Tendsto Y vanish (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro s
    by_cases hs : s ∈ B
    · simp only [Y,if_pos hs]
      exact (g _ (hc.live hs)).conv
    simp only [Y,if_neg hs]
    exact tendsto_const_nhds
  have hv : ∀ᶠ t in vanish, (q t).Restarts (G.matrix (Y t)) B (Law.uniformOn B hc.nonempty)
      (G.schedule t) := by
    filter_upwards [scheduled H.bounded.normal] with t ht
    have hr : (q t).Restarts (G.matrix (u t)) B (Law.uniformOn B hc.nonempty) (G.schedule t) :=
      Law.occupation_restarts _ _ _ ht.unit
    intro f
    rw [hr f,Law.chain_avg,Law.chain_avg]
    congr 2
    apply Law.cong
    intro s hs
    simp only [matrix,Y,if_pos (hc.support ht (u t) s hs)]
  obtain ⟨hon,hi⟩ := restart_limit hy hp hx.stays (Law.uniform_on _ _) (schedule_limit
    H.bounded.normal) hv
  refine ⟨p,hon,hi,fun s hs i => ?_⟩
  obtain ⟨e,he,he'⟩ := g.earnings h H hg hc hs hx hd
  have ht := tendsto_pi_nhds.mp (G.income_limit hy hp) i
  have hl := he.const_sub (G.level s i)
  rw [sub_zero] at hl
  apply le_of_tendsto_of_tendsto hl ht
  filter_upwards [he',scheduled H.bounded.normal] with t hh ht
  apply (hh i).trans_eq
  apply Law.cong
  intro y hy
  simp only [Y,if_pos (hc.support ht (u t) y hy)]

end SG.Game
end
end

/-! ## GameTheory.Occupation.Source -/
section
/-! Recording which discounts can be synchronized. A selected
representative only has to retain the common discount in coordinates
that still have a choice in its component. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T D E : Set S} {s : S}
  {x : Profile A} {v : I → ℝ} {z : S → I → ℝ} {η : ℝ} {C : Smoothing I η}
  {u : ℝ → Profile A} {δ π : ℝ → S → I → ℝ}

structure Rates (G : Game S A) (T : Set S) (δ : ℝ → S → I → ℝ) : Prop where
  range : ∀ᶠ t in vanish, ∀ s i, δ t s i ∈ Ioc (0:ℝ) (G.schedule t)
  common : ∀ t s r, r ∈ G.cluster T s → ∀ i, δ t r i = δ t s i

def switchRates (δ π : ℝ → S → I → ℝ) (P : I → Prop) : ℝ → S → I → ℝ :=
  fun t s i => if P i then δ t s i else π t s i

theorem Rates.switch (h : G.Rates T δ) (h' : G.Rates T π) (P : I → Prop) :
    G.Rates T (switchRates δ π P) := by
  constructor
  · filter_upwards [h.range,h'.range] with t ht ht'
    intro s i
    unfold switchRates
    split
    · exact ht _ _
    exact ht' _ _
  intro t s r hr i
  rw [switchRates,switchRates,h.common t s r hr,h'.common t s r hr]

variable [∀ i, Nonempty (A i)]
theorem Rates.standard (hb : G.Normal) (T : Set S) :
    G.Rates T (fun t _ _ => G.schedule t) :=
  ⟨(scheduled hb).mono fun _ ht _ _ => ⟨ht.unit.1,le_rfl⟩,fun _ _ _ _ _ => rfl⟩

theorem Rates.global (hb : G.Normal) (T : Set S) (U : ℝ → S → Profile A) :
    G.Rates T (fun t => G.adaptive T t (U t)) := by
  refine ⟨(scheduled hb).mono fun t ht => adaptive_range ht rfl _ _,?_⟩
  intro t s r hr i
  have hs : s ∉ T := by
    obtain ⟨_,h,hs,_⟩ := hr
    exact h.live hs
  have h₁ := G.adaptive_eq (G.cluster_class hs).nonempty (G.cluster_live T s hr)
    (cluster_eq hr) t (U t) i
  rw [h₁,G.adaptive_eq (G.cluster_class hs).nonempty hs rfl,cluster_level hr]

def Source (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (δ : ℝ → S → I → ℝ) (s : S) (x : Profile A) :=
  ∃ H v z u a, D ⊆ H ∧ G.Candidate T C H s v z vanish id a u x ∧
    ∀ i, Controller (G.component D s x) i → ∀ t, a t i = δ t s i

theorem Candidate.source (h : G.Candidate T C D s v z vanish id (fun t => δ t s) u x) :
    G.Source T C D δ s x :=
  ⟨D,v,z,u,_,Set.Subset.rfl,h,fun _ _ _ => rfl⟩

theorem Source.shrink (h : G.Source T C D δ s x) (he : E ⊆ D)
    (hh : ∀ i, Controller (G.component E s x) i → ∀ t, δ t s i = π t s i) :
    G.Source T C E π s x := by
  obtain ⟨H,v,z,u,a,hd,hc,hg⟩ := h
  refine ⟨H,v,z,u,a,he.trans hd,hc,?_⟩
  intro i hi t
  apply Eq.trans _ (hh i hi t)
  apply hg
  have hs := Stays.subset G s x he
  obtain ⟨b,hb,c,hc,hh⟩ := hi
  exact ⟨b,hs hb,c,hs hc,hh⟩

theorem Source.sub (h : G.Source T C D δ s x) (he : E ⊆ D) :
    G.Source T C E δ s x := h.shrink he (fun _ _ _ => rfl)

theorem Alone.discount (h : G.Alone B s x i) (he : G.Eligible B s x i)
    (hb : G.Normal) {a : ℝ → ℝ} {u : ℝ → Profile A}
    (hu : Tendsto u vanish (𝓝 x)) (ha : ∀ᶠ t in vanish, a t ∈ Ioc (0:ℝ) (G.schedule t)) :
    ∀ᶠ t in vanish, 0 ≤ G.adv i (a t) s (update (u t) i (x i)) := by
  have H : G.Approach vanish id (fun t _ => a t) :=
    ⟨vanish_tends,((scheduled hb).and ha).mono fun _ hh => ⟨_,hh.1,fun _ => hh.2⟩⟩
  have hh : ∀ᶠ t in vanish, ∀ b, 0 ≤ G.adv i (a t) s (force (u t) i b) →
      G.Stays B s (force x i b) := by
    apply eventually_all.mpr
    intro b
    by_cases hs : G.Stays B s (force x i b)
    · exact Eventually.of_forall fun _ _ => hs
    have hv := H.adv (force_limit hu i b) i s
    exact (hv.eventually (gt_mem_nhds (he.2 b hs))).mono fun _ hh hp => (hh.not_le hp).elim
  filter_upwards [hh,H.good] with t ht hp
  obtain ⟨b,hb⟩ := adv_secure hb (hp.unit i) i s (u t)
  rw [h b (ht b hb)]
  exact hb

end SG.Game
end
end

/-! ## GameTheory.Occupation.Synchronize -/
section
/-! At a thin final component, all sufficiently late approximants
stay inside it. Noncontrollers can use any available discount. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {B T D : Set S} {s : S}
  {x : Profile A} {v : I → ℝ} {z : S → I → ℝ} {η : ℝ} {C : Smoothing I η}
  {u : ℝ → Profile A} {δ : ℝ → S → I → ℝ} {a : ℝ → I → ℝ}

theorem Candidate.inside (h : G.Candidate T C D s v z vanish id a u x)
    (hs : G.Stays B s x) (he : ∀ i, G.Eligible B s x i)
    (ht : Thin (G.component B s x)) (hb : B ⊆ D) :
    ∀ᶠ t in vanish, Fits (G.component B s x) (u t) := by
  have hh := eventually_all.mpr fun i => h.support_zero ((he i).larger hb)
  filter_upwards [hh] with t hv
  apply (ht.rect hs.component.nonempty).fits
  intro i b hu
  exact hs.component.force_option hs.fits (by_contra fun hn =>
    ((he i).2 b hn).ne (hv i b hu))

theorem Source.synchronize (h : G.Source T C B δ s x) (hr : G.Rates T δ)
    (hc : G.Pool T B) (hs : s ∈ B) (hx : G.Stays B s x)
    (he : ∀ i, G.Eligible B s x i) (ht : Thin (G.component B s x)) :
    ∃ u : ℝ → Profile A, Tendsto u vanish (𝓝 x) ∧
      ∀ᶠ t in vanish, G.Stays B s (u t) ∧ ∀ i, 0 ≤ G.adv i (δ t s i) s (u t) := by
  obtain ⟨D,v,z,u,a,hb,hk,ha⟩ := h
  have hf := hk.inside hx he ht hb
  refine ⟨u,hk.conv,(hf.mono fun _ hh => hx.component.stays hh).and ?_⟩
  apply eventually_all.mpr
  intro i
  by_cases hi : Controller (G.component B s x) i
  · filter_upwards [hf,hk.discount ((he i).larger hb)] with t hh hd
    have h₁ := hx.component.stays hh
    have h₂ := hc.V_zero hs h₁
    have h₃ := (h₁.mono hb).zero v z
    simp only [ha i hi,bonus,h₂,h₃,Pi.zero_apply,sub_self,mul_zero,ite_self,add_zero] at hd
    exact hd
  have hn := (hx.component.alone hx.fits hi).discount (he i) hk.pit.obs.bounded.normal
    (a:=fun t => δ t s i) hk.conv (hr.range.mono fun _ hh => hh _ _)
  obtain ⟨b,hB⟩ := hx.component.nonempty
  filter_upwards [hf,hn] with t hh hd
  rw [(fixed_action hi hx.fits hB).trans (fixed_action hi hh hB).symm,update_eq_self] at hd
  exact hd

variable {X : S → Profile A}

structure Synced (G : Game S A) (B : Set S) (δ : ℝ → S → I → ℝ)
    (X : S → Profile A) (U : ℝ → S → Profile A) : Prop where
  conv : Tendsto U vanish (𝓝 X)
  holds : ∀ᶠ t in vanish, ∀ s ∈ B, G.Stays B s (U t s) ∧
    ∀ i, 0 ≤ G.adv i (δ t s i) s (U t s)

theorem Ready.synchronize (hx : G.Ready B X) (hr : G.Rates T δ)
    (hc : G.Pool T B) (hs : ∀ s ∈ B, G.Source T C B δ s (X s))
    (ht : ∀ s ∈ B, Thin (G.component B s (X s))) :
    ∃ U, G.Synced B δ X U := by
  have he (s) : ∃ u : ℝ → Profile A, Tendsto u vanish (𝓝 (X s)) ∧
      ∀ᶠ t in vanish, s ∈ B → G.Stays B s (u t) ∧ ∀ i, 0 ≤ G.adv i (δ t s i) s (u t) := by
    by_cases h : s ∈ B
    · obtain ⟨u,hu,hh⟩ := (hs s h).synchronize hr hc h (hx.stays s h) (hx.eligible s h) (ht s h)
      exact ⟨u,hu,hh.mono fun _ hy _ => hy⟩
    exact ⟨fun _ => X s,tendsto_const_nhds,Eventually.of_forall fun _ hh => (h hh).elim⟩
  choose u hu hh using he
  exact ⟨fun t s => u s t,tendsto_pi_nhds.mpr hu,eventually_all.mpr hh⟩

end SG.Game
end
end

/-! ## GameTheory.Occupation.Merged -/
section
/-! The invariant-law argument after a merger. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T : Set S} {s : S} {X : S → Profile A}
  {U : ℝ → S → Profile A} {δ : ℝ → S → I → ℝ} {p : Law S} {α t l : ℝ}

theorem invariant_exists (hb : B.Nonempty) (h : ∀ s ∈ B, G.Stays B s (X s)) :
    ∃ p : Law S, p.On B ∧ G.Invariant X p := by
  obtain ⟨p,hp⟩ := Law.renew_exists (G.matrix X) B (Law.uniformOn B hb) (left_mem_Icc.mpr zero_le_one)
  have he := Law.renew_restarts hp
  have hon := he.on (Law.uniform_on _ _)
  have hc : (p.chain (G.matrix X)).On B :=
    p.chain_on (fun s hs t ht => (h s (hon s hs)).support ht)
  refine ⟨p,hon,fun f => ?_⟩
  have hh := he f
  rw [sub_zero,one_mul,zero_mul,add_zero] at hh
  rw [hh]
  exact (Law.chain_avg p (G.matrix X) f).symm.trans (Law.cong _ (fun s hs => by
    simp only [Law.reset,if_pos (hc s hs),Law.dirac_avg]))

theorem Invariant.income (hi : G.Invariant X p) (ht : G.Tuning t l) (ha : α ∈ Ioc (0:ℝ) l)
    (hb : G.ClassSet T B) (hp : p.On B) (hs : s ∈ B) (i : I)
    (hd : ∀ s ∈ B, 0 ≤ G.adv i α s (X s)) :
    G.level s i - t^8 ≤ G.income X p i := by
  have he : 0 ≤ p.avg (fun s => G.adv i α s (X s)) :=
    p.lower_pos fun s hh => hd s (hp s hh)
  rw [adv_avg,Law.chain_avg] at he
  unfold matrix at he
  rw [hi] at he
  have hh : G.level s i - t^8 ≤ p.avg (G.value i α) := by
    apply p.lower_pos
    intro y hy
    rw [hb.equal _ hs y (hp y hy)]
    linarith [(abs_le.mp (ht.levels α ha i y)).1]
  apply hh.trans
  apply le_of_mul_le_mul_left _ ha.1
  linarith

variable [∀ i, Nonempty (A i)]

theorem Synced.collected (h : G.Synced B δ X U) (hn : G.Normal)
    (hb : G.Pool T B) (hr : G.Rates T δ) : G.Collected B X := by
  letI : Nonempty (Law S) := ⟨Law.uniformOn B hb.nonempty⟩
  obtain ⟨q,hq⟩ := select_eventually (h.holds.mono (fun _ hh =>
    invariant_exists hb.nonempty (fun s hs => (hh s hs).1)))
  obtain ⟨p,hp⟩ := vanish_limit q
  refine ⟨p,Law.On.limit hp (hq.mono fun _ hk => hk.1),
    invariant_limit h.conv hp (hq.mono fun _ hk => hk.2),fun s hs i => ?_⟩
  have hh : Tendsto (fun t : ℝ => G.level s i - t^8) vanish (𝓝 (G.level s i)) := by
    simpa using (vanish_tends.pow 8).const_sub (G.level s i)
  apply le_of_tendsto_of_tendsto hh (tendsto_pi_nhds.mp (G.income_limit h.conv hp) i)
  filter_upwards [h.holds,hq,scheduled hn,hr.range] with t ht hv hu hw
  apply hv.2.income hu (hw s i) hb.toClassSet hv.1 hs i
  intro r hr'
  rw [← hr.common t s r (by rw [hb.full s hs]; exact hr') i]
  exact (ht r hr').2 i

theorem Ready.merged {η : ℝ} {C : Smoothing I η} (hx : G.Ready B X)
    (hn : G.Normal) (hr : G.Rates T δ) (hc : G.Pool T B)
    (hs : ∀ s ∈ B, G.Source T C B δ s (X s))
    (ht : ∀ s ∈ B, Thin (G.component B s (X s))) : G.StaysSome T G.level := by
  obtain ⟨_,hu⟩ := hx.synchronize hr hc hs ht
  exact (hu.collected hn hc hr).stays hc.toClassSet hx

end SG.Game
end
end

/-! ## GameTheory.Occupation.Reduction -/
section
/-! Interface between the geometric continuation and the rest of
the general argument. All conditions of the remaining implication
are printed in the public audit. -/
noncomputable section
open Set
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {T : Set S}
  {x : S → Profile A} {u : ℝ → S → Profile A} {v : I → ℝ} {w η : ℝ}
  {C : Smoothing I η}

def FinalData (G : Game S A) (T : Set S) (C : Smoothing I η) (x : S → Profile A) :=
  (∃ B, G.Pool T B ∧ G.Ready B x ∧ G.Ranking B Tᶜ x) ∨
  (∃ B X δ, G.Pool T B ∧ G.Ready B X ∧ G.Rates T δ ∧
    (∀ s ∈ B, G.Source T C B δ s (X s)) ∧
    ∀ s ∈ B, Thin (G.component B s (X s)))

theorem FinalData.stays (h : G.FinalData T C x) (H : G.Obstruction T η)
    (hg : G.Generic T C) (hb : G.Bottom T C v w) (hx : G.Global T C v x u) :
    G.StaysSome T G.level := by
  rcases h with ⟨B,hc,hr,hd⟩ | ⟨B,X,δ,hc,hr,ha,hs,ht⟩
  · exact (hx.collected hb H hg hc hr hd).stays hc.toClassSet hr
  exact hr.merged H.bounded.normal ha hc hs ht

def Continuation (G : Game S A) :=
  ∀ (T : Set S) (η : ℝ) (C : Smoothing I η) (v : I → ℝ) (w : ℝ) (x : S → Profile A)
    (u : ℝ → S → Profile A), G.Obstruction T η → G.Generic T C →
    G.Bottom T C v w → G.Global T C v x u → G.FinalData T C x

theorem Continuation.stays (h : G.Continuation) (H : G.Obstruction T η) : G.StaysSome T G.level := by
  obtain ⟨C,hg⟩ := H.choose
  obtain ⟨v,w,hb⟩ := H.bottom C
  obtain ⟨x,u,hx⟩ := hb.global H
  exact (h T η C v w x u H hg hb hx).stays H hg hb hx

theorem uniform_of_continuation [Nonempty I] (G : Game S A)
    (h : ∀ H : Game S A, H.Continuation) : G.HasUniform :=
  G.uniform_of_obstruction fun H _ _ => (h H).stays

end SG.Game
end
end

/-! ## GameTheory.Graph.Domain -/
section
/-! Domains are unions of communication classes. A marked class uses
a fixed departure law, shared by all its states. Ordinary-state lists
are indexed by the components at the start of a continuation. -/
noncomputable section
open Set Function Filter Topology Relation
open scoped Classical
namespace SG
abbrev Labels {I : Type} (S : Type) (A : I → Type) := S → Set (Set (Joint A))
abbrev Reps {I : Type} (S : Type) (A : I → Type) [∀ i, Fintype (A i)] :=
  S → Set (Joint A) → Profile A

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s t : S} {L : Labels S A} {X : Reps S A}
  {B : Set (Joint A)} {η w : ℝ} {C : Smoothing I η} {v : I → ℝ}

def Marked (G : Game S A) (T : Set S) (s : S) := ∃ q, G.Mark T (G.cluster T s) q

def route (G : Game S A) (T : Set S) (s : S) : Law S :=
  if h : G.Marked T s then h.choose else Law.dirac s

theorem Marked.spec (h : G.Marked T s) : G.Mark T (G.cluster T s) (G.route T s) := by
  rw [route,dif_pos h]
  exact h.choose_spec

theorem marked_eq (ht : t ∈ G.cluster T s) : G.Marked T t ↔ G.Marked T s := by
  unfold Marked
  rw [cluster_eq ht]

theorem Marked.route_eq (h : G.Marked T s) (ht : t ∈ G.cluster T s) :
    G.route T t = G.route T s := by
  have h' := (marked_eq ht).mpr h
  rw [route,route,dif_pos h,dif_pos h']
  have hx : (fun q => G.Mark T (G.cluster T t) q) = (fun q => G.Mark T (G.cluster T s) q) := by rw [cluster_eq ht]
  exact (show ∀ {P Q : Law S → Prop} (h : ∃ x, P x) (h' : ∃ x, Q x), P = Q → h.choose = h'.choose from by
    intro P Q h h' hh; subst Q; rfl) h' h hx

structure Domain (G : Game S A) (T D : Set S) : Prop where
  nonempty : D.Nonempty
  live : D ⊆ Tᶜ
  whole : ∀ s ∈ D, G.cluster T s ⊆ D

structure Valid (G : Game S A) (T D : Set S) : Prop extends G.Domain T D where
  routes : ∀ s ∈ D, G.Marked T s → (G.route T s).On D

def Uses (G : Game S A) (T D : Set S) (L : Labels S A) (s : S) (B : Set (Joint A)) :=
  s ∈ D ∧ ¬G.Marked T s ∧ B ∈ L s

structure Listed (G : Game S A) (T D : Set S) (L : Labels S A) (X : Reps S A) : Prop
    extends G.Valid T D where
  list : ∀ s ∈ D, ¬G.Marked T s → (L s).Nonempty
  stays : ∀ s B, G.Uses T D L s B → G.Stays D s (X s B)

theorem Uses.mono (h : G.Uses T D L s B) (hd : D ⊆ E) : G.Uses T E L s B :=
  ⟨hd h.1,h.2⟩

theorem Domain.self (h : G.Domain T D) (hs : s ∈ D) : s ∈ G.cluster T s :=
  G.self_cluster (h.live hs)

theorem Domain.pool (h : G.Domain T D) (hc : G.ClassSet T D) : G.Pool T D :=
  ⟨hc,fun _ hs => Subset.antisymm (h.whole _ hs) (hc.sub hs)⟩

theorem Valid.ordinary (h : G.Valid T D) (hc : G.Pool T D) (hs : s ∈ D) :
    ¬ G.Marked T s := by
  intro hm
  obtain ⟨t,ht⟩ := (G.route T s).exists_pos
  have hh := h.routes s hs hm t ht
  exact hm.spec.out _ ht (by rw [hc.full s hs]; exact hh)

theorem Valid.global [∀ i, Nonempty (A i)] (H : G.Obstruction T η)
    (h : G.Bottom T C v w) : G.Valid T Tᶜ :=
  ⟨⟨H.live,Set.Subset.rfl,fun _ _ => G.cluster_live _ _⟩,
    fun _ _ hm _ ht => hm.spec.live H h ht⟩

theorem Domain.highest (h : G.Domain T D) {i : I} (he : G.Highest D E i)
    (hne : E.Nonempty) : G.Domain T E := by
  refine ⟨hne,he.1.trans h.live,fun s hs t ht => ?_⟩
  exact (he.2 s hs t (h.whole _ (he.1 hs) ht)).2 (congrFun (cluster_level ht) i)

theorem Valid.highest (h : G.Valid T D) {i : I} (he : G.Highest D E i)
    (hne : E.Nonempty) : G.Valid T E := by
  refine ⟨h.toDomain.highest he hne,fun s hs hm t ht => ?_⟩
  have hr := h.routes s (he.1 hs) hm
  exact (he.2 s hs t (hr t ht)).2 (Law.eq_upper (fun u hu => (he.2 s hs u (hr u hu)).1)
    (hm.spec.floor (h.self (he.1 hs)) i) ht)

end Game
end SG
end
end

/-! ## GameTheory.Graph.Enlarge -/
section
/-! Which action changes survive a restriction to a bottom component. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {a : Joint A} {J : Finset I} {i : I} {b : A i}

omit [Fintype I] in
theorem pulse_extends (x : Profile A) (a : Joint A) (J : Finset I)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : Extends (pulse x a J r) x ∧
      Extends (pulse x a J r) (replaceAt x a J) := by
  constructor
  · intro i b hb
    by_cases hi : i ∈ J
    · simp only [pulse,if_pos hi,dif_pos (Ioo_subset_Icc_self hr),Law.mix]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr.2) hb)
        (mul_nonneg hr.1.le ((Law.dirac (a i)).nn _))
    simpa only [pulse,if_neg hi] using hb
  intro i b hb
  by_cases hi : i ∈ J
  · simp only [pulse,replaceAt,if_pos hi,dif_pos (Ioo_subset_Icc_self hr),Law.mix] at hb ⊢
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2.le) ((x i).nn _))
      (mul_pos hr.1 hb)
  simpa only [pulse,replaceAt,if_neg hi] using hb

namespace Game
variable [Fintype S] {G : Game S A} {D E B : Set S} {s : S}

def Preserves (G : Game S A) (D E : Set S) (s : S) (x : Profile A) :=
  ∀ y, Extends y x → G.Stays D s y → G.Stays E s y

theorem Stays.pulse {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (h : ∀ K, K ⊆ J → G.Stays D s (replaceAt x a K)) :
    G.Stays D s (SG.pulse x a J r) := by
  apply leave_zero.mp
  have he := (G.multi_leave D s).bernstein x a J hr
  rw [he]
  exact sum_eq_zero fun K hk => by rw [leave_zero.mpr (h K (mem_powerset.mp hk)),mul_zero]

theorem Preserves.base (h : G.Preserves D E s x) (hx : G.Stays D s x) :
    G.Stays E s x := h x (extends_self x) hx

theorem Preserves.full (h : G.Preserves D E s x)
    (ha : ∀ K, K ⊆ J → G.Stays D s (replaceAt x a K)) : G.Stays E s (replaceAt x a J) := by
  have hr : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have he := pulse_extends x a J hr
  exact (h _ he.1 (Stays.pulse (Ioo_subset_Icc_self hr) ha)).sub he.2

theorem Preserves.unilateral (h : G.Preserves D E s x) (hx : G.Stays D s x)
    (hb : G.Stays D s (force x i b)) : G.Stays E s (force x i b) := by
  obtain ⟨a,_⟩ := (joint x).exists_pos
  have he : replaceAt x (update a i b) {i} = force x i b := by rw [replace_single,update_self]
  rw [← he]
  apply h.full
  intro K hk
  by_cases hh : K = {i}
  · rw [hh,he]; exact hb
  rw [Finset.ssubset_singleton_iff.mp (Finset.ssubset_iff_subset_ne.mpr ⟨hk,hh⟩),replace_empty]
  exact hx

theorem Preserves.exit (h : G.Preserves D E s x) (hb : B ⊆ D)
    (he : G.Exit B s x J a) (ha : G.Stays D s (replaceAt x a J)) :
    G.Stays E s (replaceAt x a J) := by
  apply h.full
  intro K hk
  by_cases hh : K = J
  · subst K; exact ha
  exact (he.minimal K (Finset.ssubset_iff_subset_ne.mpr ⟨hk,hh⟩)).mono hb

theorem Preserves.thin (h : G.Preserves D E s x) (hx : G.Stays D s x)
    (ht : Thin (G.component D s x)) (hy : Fits (G.component D s x) y) :
    G.Stays E s y := by
  let C := G.component D s x
  have hf : Fits C (blend x y half) := by
    apply (ht.rect hx.component.nonempty).fits
    intro j c hc
    rcases blend_pos hc with h'|h'
    · exact hx.fits.option h'
    exact hy.option h'
  exact (h _ (half_extends x y).1 (hx.component.stays hf)).sub (half_extends x y).2

theorem Preserves.eq (h : G.Preserves D E s x) (hd : E ⊆ D)
    (hx : G.Stays D s x) (ht : Thin (G.component D s x)) :
    G.component E s x = G.component D s x := by
  rw [hx.component.restrict ht hd hx.fits (h.base hx)]
  ext a
  exact ⟨And.left,fun ha => ⟨ha,stays_point.mp (h.thin hx ht (fits_point.mpr ha))⟩⟩

end Game
end SG
end
end

/-! ## GameTheory.Graph.Bottom -/
section
/-! Bottom strongly connected components of the retained graph.
Restricting the graph preserves all old edges starting in the component. -/
noncomputable section
open Set Function Filter Topology Relation
open scoped Classical
namespace SG
variable {S : Type} {R : S → S → Prop} {D E : Set S} {s t : S}

def Strong (R : S → S → Prop) (D : Set S) :=
  ∀ s ∈ D, ∀ t ∈ D, ReflTransGen R s t

def Sealed (R : S → S → Prop) (D : Set S) :=
  ∀ s ∈ D, ∀ t, R s t → t ∈ D

theorem sealed_reach (h : Sealed R D) (hs : s ∈ D) (hr : ReflTransGen R s t) : t ∈ D := by
  induction hr with
  | refl => exact hs
  | tail _ h' ih => exact h _ ih _ h'

theorem sink_exists [Fintype S] (h : Sealed R D) (hd : D.Nonempty) :
    ∃ E ⊆ D, E.Nonempty ∧ Sealed R E ∧ Strong R E := by
  let F := Finset.univ.filter (fun E : Set S => E ⊆ D ∧ E.Nonempty ∧ Sealed R E)
  obtain ⟨E,hE,hmin⟩ := F.exists_min_image Set.ncard
    ⟨D,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.Subset.rfl,hd,h⟩⟩
  obtain ⟨hs,hn,he⟩ := (Finset.mem_filter.mp hE).2
  refine ⟨E,hs,hn,he,?_⟩
  intro s h₁ t h₂
  let K := {a | ReflTransGen R s a}
  have hk : K ⊆ E := fun _ ha => sealed_reach he h₁ ha
  have hz : K ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.trans hs,
    ⟨s,ReflTransGen.refl⟩,fun _ hh _ hr => ReflTransGen.tail hh hr⟩
  have heq : K = E := Set.eq_of_subset_of_ncard_le hk (hmin K hz)
  exact (show t ∈ K by rw [heq]; exact h₂)

namespace Game
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T : Set S} {L : Labels S A} {X : Reps S A}
  {B : Set (Joint A)} {x : Profile A}

def Edge (G : Game S A) (T D : Set S) (L : Labels S A) (X : Reps S A) (s t : S) :=
  s ∈ D ∧ (t ∈ G.cluster T s ∨
    G.Marked T s ∧ 0 < (G.route T s).val t ∨
    ∃ B, G.Uses T D L s B ∧ ∃ y, Extends y (X s B) ∧ G.Stays D s y ∧
      0 < (G.trans s y).val t)

structure Web (G : Game S A) (T D : Set S) (L : Labels S A) (X : Reps S A) : Prop
    extends G.Listed T D L X where
  strong : Strong (G.Edge T D L X) D

structure Sink (G : Game S A) (T D : Set S) (L : Labels S A) (X : Reps S A) (E : Set S) : Prop where
  sub : E ⊆ D
  nonempty : E.Nonempty
  closed : Sealed (G.Edge T D L X) E
  reach : Strong (G.Edge T D L X) E

theorem Listed.closed (h : G.Listed T D L X) : Sealed (G.Edge T D L X) D := by
  rintro s hs t ⟨_,ht|⟨hm,ht⟩|⟨_,_,_,_,hy,ht⟩⟩
  · exact h.whole s hs ht
  · exact h.routes s hs hm _ ht
  exact hy.support ht

theorem Listed.sink (h : G.Listed T D L X) : ∃ E, G.Sink T D L X E := by
  obtain ⟨E,h₁,h₂,h₃,h₄⟩ := sink_exists h.closed h.nonempty
  exact ⟨E,h₁,h₂,h₃,h₄⟩

theorem Sink.preserves (h : G.Sink T D L X E) (hs : G.Uses T E L s B) :
    G.Preserves D E s (X s B) := by
  intro y he hy
  apply G.stays_iff.mpr
  intro t ht
  exact h.closed _ hs.1 _ ⟨h.sub hs.1,Or.inr (Or.inr ⟨B,hs.mono h.sub,y,he,hy,ht⟩)⟩

theorem Sink.edge (h : G.Sink T D L X E) (hs : s ∈ E) (he : G.Edge T D L X s t) :
    G.Edge T E L X s t := by
  refine ⟨hs,?_⟩
  rcases he.2 with ht|ht|⟨B,hb,y,hy,h₁,ht⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  have hu : G.Uses T E L s B := ⟨hs,hb.2⟩
  exact Or.inr (Or.inr ⟨B,hu,y,hy,h.preserves hu y hy h₁,ht⟩)

theorem Sink.strong (h : G.Sink T D L X E) : Strong (G.Edge T E L X) E := by
  intro s hs t ht
  have ha := h.reach s hs t ht
  clear ht
  induction ha with
  | refl => exact .refl
  | tail hh he ih => exact .tail ih (h.edge (sealed_reach h.closed hs hh) he)

theorem Sink.valid (h : G.Sink T D L X E) (hd : G.Valid T D) : G.Valid T E :=
  ⟨⟨h.nonempty,h.sub.trans hd.live,fun _ hs _ ht =>
    h.closed _ hs _ ⟨h.sub hs,Or.inl ht⟩⟩,fun _ hs hm _ ht =>
    h.closed _ hs _ ⟨h.sub hs,Or.inr (Or.inl ⟨hm,ht⟩)⟩⟩

theorem Sink.web (h : G.Sink T D L X E) (hd : G.Listed T D L X) : G.Web T E L X :=
  ⟨⟨h.valid hd.toValid,fun _ hs => hd.list _ (h.sub hs),fun _ _ hu =>
    (h.preserves hu).base (hd.stays _ _ (hu.mono h.sub))⟩,h.strong⟩

theorem Sink.ranking (h : G.Sink T D L X E) {B : Set S} {x : S → Profile A}
    (hb : B ⊆ E) (hr : G.Ranking B E x)
    (hx : ∀ s ∈ B, ∃ b, G.Uses T E L s b ∧ X s b = x s) : G.Ranking B D x := by
  apply hr.reach
  intro s hs J a e
  obtain ⟨b,hu,he⟩ := hx s hs
  have hp := h.preserves hu
  rw [he] at hp
  exact hp.exit (hb.trans h.sub) e

end Game
end SG
end
end

/-! ## GameTheory.Graph.Paths -/
section
/-! From support enlargement to communication at positive slack.
Edges of a marked class can be realized at its witness state. -/
noncomputable section
open Set Function Filter Topology Relation
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D B : Set S} {s t : S} {L : Labels S A} {X : Reps S A}
  {η e d : ℝ} {C : Smoothing I η} {v : I → ℝ} {x y : Profile A} {q : Law S}

theorem Test.near (h : G.Test G.level s x v d) (he : d < e) :
    ∀ᶠ y in 𝓝 x, G.Test G.level s y v e := by
  simp only [test_iff] at h ⊢
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  have ht := G.compare_limit s (tendsto_id : Tendsto id (𝓝 x) (𝓝 x))
    (tendsto_const_nhds (x:=G.level)) i b
  exact (ht.eventually (gt_mem_nhds ((h i b).trans_lt
    (add_lt_add_left he _)))).mono fun _ hh => hh.le

theorem Test.enlarge (h : G.Test G.level s x v d) (he : d < e)
    (hy : G.Stays D s y) (hx : Extends y x) :
    ∃ u, G.Legal D G.level v e s u ∧ Extends u y := by
  have hn := h.near he
  have hu : Tendsto (fun r => blend x y (clamp r)) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have hc := blend_continuous (continuous_const (y:=x)) (continuous_const (y:=y)) clamp_continuous
    have h₀ : clamp 0 = 0 := clamp_in 0
    simpa only [h₀,blend_zero] using (hc.continuousAt (x:=0)).continuousWithinAt.tendsto
      (s:=Ioi (0:ℝ))
  obtain ⟨r,hr,hh⟩ := ((hu.eventually hn).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨_,⟨hy.sub (hx.blend (extends_self y) _),hr⟩,?_⟩
  intro i b hb
  have h₁ : (clamp r).val = r :=
    congrArg Subtype.val (clamp_in (⟨r,Ioo_subset_Icc_self hh⟩ : unitInterval))
  simp only [blend,Law.mix,h₁]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hh.2.le) ((x i).nn _))
    (mul_pos hh.1 hb)

theorem Test.arrow (h : G.Test G.level s x v d) (he : d < e) (hs : s ∈ D)
    (hy : G.Stays D s y) (hx : Extends y x) (ht : 0 < (G.trans s y).val t) :
    G.Arrow D G.level v e s t := by
  obtain ⟨u,hu,he⟩ := h.enlarge he hy hx
  obtain ⟨a,ha,hh⟩ := G.trans_pos.mp ht
  exact ⟨hs,u,hu,G.trans_pos.mpr ⟨a,he.support ha,hh⟩⟩

theorem Mark.path (h : G.Mark T B q) (hb : B ⊆ D) (hq : q.On D) (hs : s ∈ B)
    (he : 0 < e) (hv : G.level s = v) (ht : 0 < q.val t) :
    ReflTransGen (G.Arrow D G.level v e) s t := by
  obtain ⟨hc,r,hr,x,hx,i,b,l,hp,_⟩ := h
  have hh := class_path hc hb hs hr he hv
  obtain ⟨a,_⟩ := (joint x).exists_pos
  have hₐ : update a i b i = b := update_self _ _ _
  have hu := unilateral hx.1 hp _ hₐ
  have hp' : (G.trans r (replaceAt x (update a i b) {i})).Depart B l q := by
    rw [replace_single,hₐ]; exact hp
  obtain ⟨α,hα,ha⟩ := (((pulse_zero x (update a i b) {i}).eventually
    (Test.near hx.2 he)).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  have hd := hu.pulse hp' ha
  have hs' : G.Stays D r (pulse x (update a i b) {i} α) := by
    apply G.stays_iff.mpr
    intro u htu
    by_cases h' : u ∈ B
    · exact hb h'
    exact hq u (hd.pull h' htu)
  rw [(hc.equal _ hr _ hs).trans hv] at hα
  exact .tail hh ⟨hb hr,_,⟨hs',hα⟩,hd.push ht⟩

theorem Web.communicates (h : G.Web T D L X)
    (hm : ∀ s ∈ D, G.level s = v) (hx : ∀ s B, G.Uses T D L s B →
      G.Test G.level s (X s B) v 0) (he : 0 < e) : G.Communicates D G.level v e := by
  intro s hs t ht
  have ho (a b) (ha : G.Edge T D L X a b) :
      ReflTransGen (G.Arrow D G.level v e) a b := by
    obtain ⟨hs,hh⟩ := ha
    rcases hh with hh|⟨hm',ht'⟩|⟨B,hb,y,hy,h₁,ht'⟩
    · exact class_path (G.cluster_class (h.live hs)) (h.whole a hs) (h.self hs) hh he (hm a hs)
    · exact hm'.spec.path (h.whole a hs) (h.routes a hs hm') (h.self hs) he (hm a hs) ht'
    exact .single ((hx _ _ hb).arrow he hs h₁ hy ht')
  have hh := h.strong s hs t ht
  clear ht
  induction hh with
  | refl => exact .refl
  | tail _ ha ih => exact ih.trans (ho _ _ ha)

theorem Web.agrees [∀ i, Nonempty (A i)] (h : G.Web T D L X) (H : G.Obstruction T η)
    (C : Smoothing I η) (hv : G.InAll D η v)
    (hx : ∀ s B, G.Uses T D L s B → G.Cap s η v (X s B)) : G.Agrees T C D v := by
  apply propagate_agree h.strong
  rintro s t ⟨hs,ht|⟨hm,ht⟩|⟨B,hb,y,hy,h₁,ht⟩⟩
  · have he := (G.cluster_class (h.live hs)).agrees H C (h.self hs) (hv s hs)
    exact (he t ht s (h.self hs)).mono fun _ hh _ => hh
  · exact hm.spec.propagates H C (h.self hs) (h.whole s hs) h.live (h.routes s hs hm) hv ht
  obtain ⟨_,u,hu,ht'⟩ := Test.arrow (hx _ _ hb) (by linarith [H.pos] : η/8 < η/2) hs h₁ hy ht
  exact hu.propagates H C h.live hs hv ht'

end SG.Game
end
end

/-! ## GameTheory.Graph.End -/
section
/-! Identifying the last group as a single unmarked class. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D B : Set S} {s : S} {L : Labels S A} {X : Reps S A}
  {x : Profile A} {i : I} {b : A i}

def Guard (G : Game S A) (s : S) (x : Profile A) (i : I) :=
  (∀ b, G.V s (force x i b) i ≤ 0) ∧ G.Guarded s x i

theorem guards_test (hg : ∀ i, G.Guard s x i) : G.Test G.level s x (G.level s) 0 :=
  test_iff.mpr (fun i b => by rw [add_zero]; exact sub_nonpos.mp ((hg i).1 b))

theorem Web.pool (h : G.Web T D L X) (hm : ∀ s ∈ D, ∀ t ∈ D, G.level s = G.level t)
    (hx : ∀ s B, G.Uses T D L s B → ∀ i, G.Guard s (X s B) i) : G.Pool T D := by
  apply h.toDomain.pool
  refine ⟨h.nonempty,h.live,hm,fun s hs e he =>
    h.communicates (fun t ht => hm t ht s hs) ?_ he⟩
  intro t B ht
  rw [hm s hs t ht.1]
  exact guards_test (hx _ _ ht)

theorem ClassSet.mark (h : G.ClassSet T B) (hs : s ∈ B) (hx : G.Stays B s x)
    (hg : ∀ i, G.Guard s x i) (hb : ¬G.Stays B s (force x i b))
    (he : 0 ≤ G.V s (force x i b) i) : ∃ q, G.Mark T B q := by
  let p := G.trans s (force x i b)
  have hp : p.Depart B (p.rate B) (p.outside B) := Law.depart (leave_pos.mpr hb)
  refine ⟨_,h,s,hs,x,⟨hx,guards_test hg⟩,i,b,_,hp,fun j => ?_⟩
  have hn : 0 ≤ G.V s (force x i b) j := by
    by_cases hj : i = j
    · subst j; exact he
    exact (hg j).2.2 i hj b
  have hh : G.level s j ≤ p.avg (fun t => G.level t j) := sub_nonneg.mp hn
  rw [hp.split (fun t => G.level t j) (G.level s j) (fun t ht => congrFun
    (h.equal t ht s hs) j)] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((le_add_iff_nonneg_right _).mp hh) hp.pos)

theorem Pool.eligible (h : G.Pool T B) (hv : G.Valid T B) (hs : s ∈ B)
    (hx : G.Stays B s x) (hg : ∀ i, G.Guard s x i) (i : I) : G.Eligible B s x i := by
  refine ⟨(hg i).1,fun b hb => lt_of_not_ge (fun he => hv.ordinary h hs ?_)⟩
  rw [Marked,h.full s hs]
  exact h.mark hs hx hg hb he

theorem Web.ready (h : G.Web T D L X) (hp : G.Pool T D)
    (hx : ∀ s B, G.Uses T D L s B → ∀ i, G.Guard s (X s B) i)
    {y : S → Profile A} (hy : ∀ s ∈ D, ∃ B ∈ L s, X s B = y s) : G.Ready D y := by
  have hh (s) (hs : s ∈ D) : G.Stays D s (y s) ∧ ∀ i, G.Guard s (y s) i := by
    obtain ⟨B,hb,he⟩ := hy s hs
    rw [← he]
    have hu : G.Uses T D L s B := ⟨hs,h.ordinary hp hs,hb⟩
    exact ⟨h.stays _ _ hu,hx _ _ hu⟩
  exact ⟨fun s hs => (hh s hs).1,fun s hs =>
    hp.eligible h.toValid hs (hh s hs).1 (hh s hs).2⟩

end SG.Game
end
end

/-! ## GameTheory.Curvature.Noise -/
section
/-! A consequence of the curvature inequality suited to both local
maxima and strict convexity. A local upper affine support on a line
forces every admissible centered perturbation on that line to vanish. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S B : Type} [Fintype I] [Fintype B] {v y : I → ℝ}

def Ceiling (f : (I → ℝ) → ℝ) (y v : I → ℝ) :=
  ∃ c : ℝ, ∀ᶠ t : ℝ in 𝓝 0, f (y + t • v) ≤ f y + c*t

def vary (y v : I → ℝ) (Z : B → ℝ) (r : ℝ) (b : B) := y + (r * Z b) • v

omit [Fintype I] [Fintype B] in
theorem vary_limit (y v : I → ℝ) (Z : B → ℝ) (b : B) :
    Tendsto (fun r => vary y v Z r b) (𝓝 0) (𝓝 y) := by
  have hc : Continuous (fun r => vary y v Z r b) := by unfold vary; fun_prop
  simpa only [ContinuousAt,vary,zero_mul,zero_smul,add_zero] using hc.continuousAt (x:=0)

omit [Fintype I] in
theorem vary_mean {Z : B → ℝ} {p : Law B} (hz : p.avg Z = 0)
    (y v : I → ℝ) (r : ℝ) : Moment.Mean p (vary y v Z r) y := by
  intro i
  simp only [vary,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Law.add,Law.const,
    Law.mul_right,Law.mul,hz,mul_zero,zero_mul,add_zero]

def Law.Deterministic (p : Law B) := ∀ a, 0 < p.val a → ∀ b, 0 < p.val b → a = b

theorem Law.deterministic_of_center {p : Law B}
    (h : ∀ Z : B → ℝ, p.avg Z = 0 → ∀ a, 0 < p.val a → Z a = 0) : p.Deterministic := by
  intro a ha b hb
  by_contra hn
  let f := fun u => if u = a then (1:ℝ) else 0
  have hh := h (fun u => f u - p.avg f) (by rw [Law.sub,Law.const,sub_self])
  have he := (sub_eq_zero.mp (hh a ha)).trans (sub_eq_zero.mp (hh b hb)).symm
  simp [f,Ne.symm hn] at he

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I] [Fintype S]
  {G : Game S A} {T D E : Set S} {η : ℝ} {s : S} {C : Smoothing I η}
  {p : Law B} {u : B → S} {Z : B → ℝ}

theorem Agrees.noise (h : G.Agrees T C D y) (hs : s ∈ D) (hd : D ⊆ Tᶜ)
    (hu : ∀ a, 0 < p.val a → u a ∈ D) (hz : p.avg Z = 0)
    (hv : v ≠ 0) (hc : Ceiling (G.W T C s) y v)
    (ht : ∀ᶠ r in 𝓝 0, G.Transfer T C s y p u (vary y v Z r)) :
    ∀ a, 0 < p.val a → Z a = 0 := by
  obtain ⟨c,hc⟩ := hc
  let w := G.W T C s y
  have h₁ : ∀ᶠ r : ℝ in 𝓝 0, ∀ a, 0 < p.val a →
      G.charge T C (u a) (vary y v Z r a) ≤ w + c * (r * Z a) := by
    apply eventually_all.mpr
    intro a
    by_cases ha : 0 < p.val a
    · have hr : Tendsto (fun r : ℝ => r * Z a) (𝓝 0) (𝓝 0) := by
        simpa only [ContinuousAt,id_eq,zero_mul] using (continuous_id.mul (continuous_const (y:=Z a))).continuousAt (x:=0)
      filter_upwards [(vary_limit y v Z a).eventually (h _ (hu a ha) _ hs),
        hr.eventually hc] with r he hh
      intro _
      rw [charge,if_neg (hd (hu a ha)),he]
      exact hh
    exact Eventually.of_forall fun _ hf => (ha hf).elim
  obtain ⟨r,⟨hh,hr⟩,hr'⟩ := ((ht.and h₁).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  let z := vary y v Z r
  let f := fun a => G.charge T C (u a) (z a) - C.β/2 * Moment.sq (z a - y) - c * (r * Z a)
  have hl : w ≤ p.avg f := by
    unfold f
    rw [Law.sub,Law.mul,Law.mul,hz,mul_zero,mul_zero,sub_zero]
    exact hh
  have he (a) (ha : 0 < p.val a) : f a ≤ w := by
    exact sub_le_iff_le_add.mpr ((sub_le_self _
      (mul_nonneg (half_pos C.pos).le (Moment.sq_nn _))).trans (hr a ha))
  intro a ha
  have hf := Law.eq_upper he hl ha
  unfold f at hf
  have hb : G.charge T C (u a) (z a) ≤ w + c * (r * Z a) := hr a ha
  have heq : z a = y := Moment.sq_zero (le_of_mul_le_mul_left (by linarith) (half_pos C.pos))
  have heq' : (r * Z a) • v = 0 := add_left_cancel (heq.trans (add_zero y).symm)
  exact (mul_eq_zero.mp ((smul_eq_zero.mp heq').resolve_right hv)).resolve_left
    (ne_of_gt (show 0 < r from hr'))

variable [∀ i, Nonempty (A i)]
theorem Mark.deterministic {q : Law S} (m : G.Mark T E q) (H : G.Obstruction T η)
    (hs : s ∈ E) (hb : E ⊆ D) (hd : D ⊆ Tᶜ) (hq : q.On D)
    (hy : G.InAll D η y) (h : G.Agrees T C D y) (hv : v ≠ 0)
    (hc : Ceiling (G.W T C s) y v) : q.Deterministic := by
  apply Law.deterministic_of_center
  intro Z hz
  refine h.noise (u:=id) (hb hs) hd hq hz hv hc ?_
  have hn : ∀ᶠ r in 𝓝 0, ∀ t, vary y v Z r t ∈ Metric.ball y (η/4) :=
    eventually_all.mpr fun t => (vary_limit y v Z t).eventually
      (Metric.ball_mem_nhds _ (by linarith [H.pos]))
  filter_upwards [hn] with r hr
  exact (m.near H C hs hb hd hq hy).self_of_nhds _ (funext (vary_mean hz y v r))
    (fun t _ => (Metric.mem_ball.mp (hr t)).le)

end Game
end SG
end
end

/-! ## GameTheory.Curvature.Offer -/
section
/-! Perturbations of live credits that leave every supported action
indifferent. On all actually reached outcomes the smoothing shift is
shared, so zero scores suffice. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
open Moment
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {x : Profile A}
  {η : ℝ} {C : Smoothing I η} {v y : I → ℝ} {Z : Joint A × S → ℝ}
  {z : Joint A × S → I → ℝ}

def Neutral (G : Game S A) (s : S) (x : Profile A) (Z : Joint A × S → ℝ) (v : I → ℝ) :=
  ∀ i b, 0 < (x i).val b → (G.outcome s (force x i b)).avg Z * v i = 0

def grant (G : Game S A) (T : Set S) (z : Joint A × S → I → ℝ) (d : I → ℝ)
    (o : Joint A × S) := if ended T o then G.level o.2 else z o + d

theorem Stays.reached (h : G.Stays D s x) {o : Joint A × S}
    (ho : 0 < (G.outcome s x).val o) : o.2 ∈ D :=
  let hp := G.outcome_pos.mp ho
  h _ hp.1 _ hp.2

theorem Stays.grant (h : G.Stays D s x) (hd : D ⊆ Tᶜ) (z : Joint A × S → I → ℝ)
    (d : I → ℝ) (i : I) :
    (G.outcome s x).avg (fun o => G.grant T z d o i) =
    (G.outcome s x).avg (fun o => z o i) + d i := by
  rw [← (G.outcome s x).const (d i),← Law.add]
  exact Law.cong _ fun _ ho => congrFun (if_neg (show ¬ ended T _ from hd (h.reached ho))) _

theorem Legal.gives (h : G.Legal D G.level y (η/2) s x) (hd : D ⊆ Tᶜ)
    (hp : 0 < η) (hm : Mean (G.outcome s x) z y)
    (hb : ∀ i b, 0 < (x i).val b → (G.outcome s (force x i b)).avg (fun o => z o i) = y i)
    {d : I → ℝ} (hh : ‖d‖ ≤ C.φ.rOut) :
    G.Offer T η s x (fun o => G.grant T z d o) (y+d) (fun _ _ => 0) := by
  refine ⟨fun _ ho => if_pos ho,?_,?_,fun i => (x i).const 0,fun _ _ _ => by
    rw [abs_zero]; exact hp.le,?_,?_⟩
  · intro i
    rw [h.1.grant hd z d i,hm i]; rfl
  · intro i b _
    rw [G.outcome_avg,Pi.add_apply]
    exact (h.2 i b).trans (by linarith [C.room,(abs_le.mp ((coordinate_norm d i).trans hh)).1])
  · intro i
    simp only [Law.const,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) ((prob_unit _ _).1.trans (mass_ge _ _ _ _))
  intro i b hi
  change (G.outcome s (force x i b)).avg (fun o => G.grant T z d o i) ≤ _
  rw [(h.1.force hi).grant hd z d i,hb i b hi,Pi.add_apply,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (add_nonneg (G.hazard_unit _ _ _).1 (G.hazard_unit _ _ _).1))

variable [∀ i, Nonempty (A i)]

theorem Legal.transfer (h : G.Legal D G.level y (η/2) s x) (H : G.Obstruction T η)
    (C : Smoothing I η) (hd : D ⊆ Tᶜ) (hs : s ∈ D) (hy : G.InAll D η y)
    (hm : Mean (G.outcome s x) z y)
    (hb : ∀ i b, 0 < (x i).val b → (G.outcome s (force x i b)).avg (fun o => z o i) = y i)
    (hz : ∀ o, dist (z o) y ≤ η/4) :
    G.Transfer T C s y (G.outcome s x) Prod.snd z := by
  have he (o) (ho : 0 < (G.outcome s x).val o) : o.2 ∉ T := hd (h.1.reached ho)
  apply H.transfer C (hd hs) _ _ _ hm (fun _ ho ht => (he _ ho ht).elim)
  intro d hh
  rw [prob_eq he,sub_zero,one_smul]
  have hu := h.gives (C:=C) hd H.pos hm hb hh
  refine (hu.cost_play (hd hs) ((inner_room (hy s hs) H.pos.le).shift H C hh) ?_).trans ?_
  · intro o ho hn
    rw [grant,if_neg hn]
    exact Room.shift H C ⟨y,hy _ (h.1.reached ho),hz o⟩ hh
  apply Law.mono_pos
  intro o ho
  simp only [keep,grant,ended,if_neg (he o ho),le_refl]

theorem Legal.neutral (h : G.Legal D G.level y (η/2) s x) (H : G.Obstruction T η)
    (hd : D ⊆ Tᶜ) (hs : s ∈ D) (hy : G.InAll D η y) (ha : G.Agrees T C D y)
    (hv : v ≠ 0) (hc : Ceiling (G.W T C s) y v)
    (hz : (G.outcome s x).avg Z = 0) (hn : G.Neutral s x Z v) :
    ∀ o, 0 < (G.outcome s x).val o → Z o = 0 := by
  refine ha.noise (u:=Prod.snd) hs hd (fun _ ho => h.1.reached ho) hz hv hc ?_
  have hh : ∀ᶠ r in 𝓝 0, ∀ o, vary y v Z r o ∈ Metric.ball y (η/4) :=
    eventually_all.mpr fun t => (vary_limit y v Z t).eventually
      (Metric.ball_mem_nhds _ (by linarith [H.pos]))
  filter_upwards [hh] with r hr
  apply h.transfer H C hd hs hy (vary_mean hz y v r) _ (fun o => (Metric.mem_ball.mp (hr o)).le)
  intro i b hb
  simp only [vary,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Law.add,Law.const,
    Law.mul_right,Law.mul,mul_assoc,hn i b hb,mul_zero,add_zero]

end SG.Game
end
end

/-! ## GameTheory.Curvature.Actions -/
section
/-! Centered successor indicators and the conditional variation of one
player's action. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {x : Profile A}
  {η : ℝ} {C : Smoothing I η} {v y : I → ℝ} {i : I}

structure UpperLine (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (s : S) (y v : I → ℝ) : Prop where
  obs : G.Obstruction T η
  live : D ⊆ Tᶜ
  mem : s ∈ D
  box : G.InAll D η y
  agree : G.Agrees T C D y
  nz : v ≠ 0
  line : Ceiling (G.W T C s) y v

variable [∀ i, Nonempty (A i)]

theorem UpperLine.successor (h : G.UpperLine T C D s y v)
    (hx : G.Stays D s x) (ht : G.Cap s η y x) {a : Joint A}
    (ha : 0 < (joint x).val a) : (G.q s a).Deterministic := by
  apply Law.deterministic_of_center
  intro f hf t ht'
  let Z := fun o : Joint A × S => if o.1 = a then f o.2 else 0
  have hz (u : Profile A) : (G.outcome s u).avg Z = 0 := by
    rw [outcome_avg,← (joint u).const 0]
    apply Law.cong
    intro b _
    by_cases hb : b = a
    · subst b; simpa only [Z,if_true] using hf
    simp [Z,hb]
  have hn : G.Neutral s x Z v := fun j b _ => by rw [hz,zero_mul]
  have hl : G.Legal D G.level y (η/2) s x := ⟨hx,ht.test h.obs.pos.le⟩
  have he := hl.neutral h.obs h.live h.mem h.box h.agree h.nz h.line (hz x) hn
    (a,t) (G.outcome_pos.mpr ⟨ha,ht'⟩)
  simpa only [Z,if_true] using he

theorem UpperLine.action (h : G.UpperLine T C D s y v)
    (hx : G.Legal D G.level y (η/2) s x) (hi : v i = 0) :
    (x i).Deterministic := by
  apply Law.deterministic_of_center
  intro f hf b hb
  let Z := fun o : Joint A × S => f (o.1 i)
  have hz : (G.outcome s x).avg Z = 0 := (G.outcome_marginal s x i f).trans hf
  have hn : G.Neutral s x Z v := by
    intro j c _
    by_cases he : i = j
    · subst j; rw [hi,mul_zero]
    unfold Z
    rw [G.outcome_marginal,force,update_of_ne he,hf,zero_mul]
  obtain ⟨a,ha,he⟩ := supported_action hb
  obtain ⟨t,ht⟩ := (G.q s a).exists_pos
  rw [← he]
  exact hx.neutral h.obs h.live h.mem h.box h.agree h.nz h.line hz hn
    (a,t) (G.outcome_pos.mpr ⟨ha,ht⟩)

theorem UpperLine.alone (h : G.UpperLine T C D s y v)
    (hx : G.Stays D s x) (ht : G.Cap s η y x) (hi : v i = 0) :
    G.Alone D s x i := by
  intro b hb
  obtain ⟨a,_⟩ := (joint x).exists_pos
  let c := update a i b
  have he : replaceAt x c {i} = force x i b := by rw [replace_single]; simp [c]
  obtain ⟨r,hr,hh⟩ := (((pulse_zero x c {i}).eventually
    (Test.near ht (by linarith [h.obs.pos] : η/8 < η/2))).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hl : G.Legal D G.level y (η/2) s (pulse x c {i} r) := by
    refine ⟨Stays.pulse (Ioo_subset_Icc_self hh) ?_,hr⟩
    intro K hk
    by_cases hh' : K = {i}
    · rw [hh',he]; exact hb
    rw [Finset.ssubset_singleton_iff.mp (Finset.ssubset_iff_subset_ne.mpr ⟨hk,hh'⟩),replace_empty]
    exact hx
  have hu := pulse_extends x c {i} hh
  rw [he] at hu
  apply Law.eq_dirac_of_support
  exact fun d hd => h.action hl hi d (hu.1 _ _ hd) b (hu.2 _ _ (by simp [force]))

end SG.Game
end
end

/-! ## GameTheory.Curvature.Independent -/
section
/-! Independence supplies a centered fluctuation invisible to all
one-player tests when two players mix. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {i j : I} {B : Set (Joint A)}

theorem Rectangular.blend (h : Rectangular B) (hx : Fits B x) (hy : Fits B y)
    (t : unitInterval) : Fits B (SG.blend x y t) :=
  h.fits fun _ _ hb => (blend_pos hb).elim hx.option hy.option

theorem Controller.mixed (h : Controller B i) (hr : Rectangular B) :
    ∃ x : Profile A, Fits B x ∧ ¬ (x i).Deterministic := by
  obtain ⟨a,ha,b,hb,hn⟩ := h
  refine ⟨_,hr.blend (fits_point.mpr ha) (fits_point.mpr hb) half,fun hd => hn ?_⟩
  have hh := half_extends (point a) (point b)
  exact hd _ (hh.1 i (a i) (by simp [point])) _ (hh.2 i (b i) (by simp [point]))

omit [Fintype I] [DecidableEq I] in
theorem Extends.deterministic (h : Extends y x) (hd : (y i).Deterministic) :
    (x i).Deterministic := fun a ha b hb => hd a (h _ _ ha) b (h _ _ hb)

namespace Game
variable [Fintype S] {G : Game S A} {T D : Set S} {s : S}
  {η : ℝ} {C : Smoothing I η} {v u : I → ℝ}

theorem outcome_product (G : Game S A) (s : S) (x : Profile A) (hij : i ≠ j)
    (f : A i → ℝ) (g : A j → ℝ) :
    (G.outcome s x).avg (fun o => f (o.1 i) * g (o.1 j)) =
      (x i).avg f * (x j).avg g := by
  rw [outcome_avg]
  simp only [Law.const]
  rw [joint_expand x i,← Law.mul_right]
  apply Law.cong
  intro b _
  rw [← update_of_ne hij.symm (Law.dirac b) x,← joint_marginal (update x i (Law.dirac b)) j g,← Law.mul _ (f b)]
  apply Law.cong
  intro a ha
  rw [joint_dirac _ _ _ ha]

variable [∀ i, Nonempty (A i)]
theorem UpperLine.mixed (h : G.UpperLine T C D s u v)
    (hx : G.Stays D s x) (ht : G.Cap s η u x)
    (hi : ¬ (x i).Deterministic) (hj : ¬ (x j).Deterministic) : i = j := by
  by_contra hij
  apply hi
  apply Law.deterministic_of_center
  intro f hf b hb
  by_contra hfb
  apply hj
  apply Law.deterministic_of_center
  intro g hg c hc
  let Z := fun o : Joint A × S => f (o.1 i) * g (o.1 j)
  have hz : (G.outcome s x).avg Z = 0 := by
    rw [G.outcome_product s x hij f g,hf,zero_mul]
  have hn : G.Neutral s x Z v := by
    intro k d _
    unfold Z
    rw [G.outcome_product _ _ hij f g]
    by_cases he : i = k
    · subst k; rw [force,update_of_ne (Ne.symm hij),hg,mul_zero,zero_mul]
    rw [force,update_of_ne he,hf,zero_mul,zero_mul]
  obtain ⟨a,ha,he⟩ := supported_action hb
  have ha' := joint_force_pos ha j c
  have hh : 0 < (joint x).val (update a j c) :=
    joint_pos_of_supported (u:=Law.dirac c) (i:=j) ha' (by simpa using hc)
  obtain ⟨t,ht'⟩ := (G.q s (update a j c)).exists_pos
  have hl : G.Legal D G.level u (η/2) s x := ⟨hx,ht.test h.obs.pos.le⟩
  have eq := hl.neutral h.obs h.live h.mem h.box h.agree h.nz h.line hz hn
    (update a j c,t) (G.outcome_pos.mpr ⟨hh,ht'⟩)
  simp only [Z,update_self,update_of_ne hij,he] at eq
  exact (mul_eq_zero.mp eq).resolve_left hfb

theorem UpperLine.thin (h : G.UpperLine T C D s u v)
    (hc : G.Cell D s B) (hr : Rectangular B)
    (ht : ∀ x, Fits B x → G.Cap s η u x) : Thin B := by
  intro i j hi hj
  obtain ⟨x,hx,hi⟩ := hi.mixed hr
  obtain ⟨y,hy,hj⟩ := hj.mixed hr
  have hz := hr.blend hx hy half
  have hh := half_extends x y
  exact h.mixed (hc.stays hz) (ht _ hz) (fun hd => hi (hh.1.deterministic hd))
    (fun hd => hj (hh.2.deterministic hd))

end Game
end SG
end
end

/-! ## GameTheory.Curvature.Exposed -/
section
/-! Binding and joint departures at a constrained stationary point
force a second individually staying action of a player on the floor.
Eligibility can be proved using a separate exterior price list per
player, while the loss test uses one list for the given departure. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {x : Profile A}
  {η : ℝ} {C : Smoothing I η} {v : I → ℝ} {i : I} {z : S → I → ℝ}
  {a : Joint A} {J : Finset I}

theorem Exit.unsupported (e : G.Exit D s x J a) (hi : i ∈ J) : ¬ 0 < (x i).val (a i) := by
  intro hp
  have he := e.minimal (J.erase i) (erase_ssubset hi)
  apply e.leaves
  rw [← insert_erase hi,replace_force]
  exact he.force (by simpa [replaceAt] using hp)

theorem Exit.not_alone (e : G.Exit D s x J a) (hi : i ∈ J) (hj : J ≠ {i}) :
    ¬G.Alone D s x i := by
  have hh := e.minimal {i} (Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr hi,Ne.symm hj⟩)
  rw [replace_single] at hh
  intro hn
  apply e.unsupported hi
  rw [hn _ hh]; simp

theorem Exit.gain (e : G.Exit D s x J a) (hi : i ∉ J)
    (h : ∀ᶠ y in 𝓝 x, 0 ≤ G.change D s v z (update y i (x i)) i) :
    0 ≤ G.change D s v z (replaceAt x a J) i := by
  obtain ⟨r,hr,hr'⟩ := (((pulse_zero x a J).eventually h).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  have he : update (SG.pulse x a J r) i (x i) = SG.pulse x a J r := by
    apply update_eq_self_iff.mpr
    simp [SG.pulse,hi]
  rw [he,depart_change (e.pulse e.departs hr'),Pi.smul_apply,smul_eq_mul] at hr
  rw [depart_change e.departs,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg e.departs.pos.le (nonneg_of_mul_nonneg_right hr (e.pulse e.departs hr').pos)

variable [∀ i, Nonempty (A i)]

theorem Site.exposes (h : G.Site T C D s v z) (hc : G.Critical T C s v)
    (hx : G.Cap s η v x) (e : G.Exit D s x J a)
    (hm : G.Matches s x J a (fill D v z) v)
    (he : ∀ i, G.Floor η s v i → G.Eligible D s x i) :
    ∃ i, G.Floor η s v i ∧ ¬G.Alone D s x i := by
  obtain ⟨i,hi,hl⟩ := h.loss hc hx e hm
  refine ⟨i,hi,?_⟩
  by_cases hj : i ∈ J
  · by_cases hh : J = {i}
    · subst J
      rw [replace_single] at hl
      exact ((sub_eq_zero.mpr (hm _ hj)).not_lt hl).elim
    exact e.not_alone hj hh
  intro ha
  apply hl.not_le
  apply e.gain hj
  filter_upwards [ha.safe h.obs.bounded.normal (he i hi)] with y hy
  exact hy.trans (hi.weak h.box h.prices h.obs.pos.le _)

theorem Site.binding {b : A i} (h : G.Site T C D s v z) (hc : G.Critical T C s v)
    (hs : G.Stays D s x) (hx : G.Cap s η v x) (hb : ¬G.Stays D s (force x i b))
    (hm : G.change D s v z (force x i b) i = 0)
    (he : ∀ j, G.Floor η s v j → G.Eligible D s x j) :
    ∃ j, G.Floor η s v j ∧ ¬G.Alone D s x j := by
  obtain ⟨c,_⟩ := (joint x).exists_pos
  have ha : update c i b i = b := update_self _ _ _
  refine h.exposes hc hx (unilateral hs (Law.depart (leave_pos.mpr hb)) _ ha) ?_ he
  intro j hj
  obtain rfl := mem_singleton.mp hj
  rw [ha]
  exact sub_eq_zero.mp hm

end SG.Game
end
end

/-! ## GameTheory.Curvature.Saddle -/
section
/-! Structure of all feasible components at a meeting. The geometric
inputs are constrained stationarity and an affine upper bound on a
nonzero line tangent to the active face. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {x : Profile A}
  {η : ℝ} {C : Smoothing I η} {v : I → ℝ} {i : I} {z : S → I → ℝ}
  {B : Set (Joint A)}

structure Saddle (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (v : I → ℝ) : Prop where
  critical : G.Critical T C s v
  tangent : ∃ d, G.UpperLine T C D s v d ∧ ∀ i, G.Floor η s v i → d i = 0

structure Simple (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ)
    (B : Set (Joint A)) : Prop where
  cell : G.Cell D s B
  thin : Thin B
  pure : ∀ a ∈ B, (G.q s a).Deterministic
  strict : ∀ x, Fits B x → G.Deter D s v z x

theorem Saddle.alone (h : G.Saddle T C D s v) (hs : G.Stays D s x)
    (hx : G.Cap s η v x) (hi : G.Floor η s v i) [∀ i, Nonempty (A i)] :
    G.Alone D s x i := by
  obtain ⟨_,hd,hf⟩ := h.tangent
  exact hd.alone hs hx (hf i hi)

variable [∀ i, Nonempty (A i)]

theorem Saddle.strict {b : A i} (h : G.Saddle T C D s v) (hs : G.Site T C D s v z)
    (ht : G.Stays D s x) (hx : G.Cap s η v x)
    (he : ∀ j, G.Floor η s v j → G.Eligible D s x j)
    (hb : ¬G.Stays D s (force x i b)) (hl : G.change D s v z (force x i b) i ≤ 0) :
    G.change D s v z (force x i b) i < 0 := by
  refine hl.lt_of_ne (fun hh => ?_)
  obtain ⟨j,hj,ha⟩ := hs.binding h.critical ht hx hb hh he
  exact ha (h.alone ht hx hj)

theorem Saddle.deter (h : G.Saddle T C D s v) (hs : G.Site T C D s v z)
    (hm : G.Margin D η z) (hx : G.Feasible D s v z x) :
    G.Deter D s v z x ∧ G.NoJoint D s x := by
  have he (j) (hj : G.Floor η s v j) := hj.eligible hs.box hm hx
  refine ⟨⟨hx.stays,fun i b hb => h.strict hs hx.stays (hs.cap hx) he hb (hx.best i b)⟩,?_⟩
  intro J a e
  by_contra! hn
  obtain ⟨j,hj,ha⟩ := hs.exposes h.critical (hs.cap hx) e (e.matches hn) he
  exact ha (h.alone hx.stays (hs.cap hx) hj)

theorem Saddle.simple (h : G.Saddle T C D s v) (hs : G.Site T C D s v z)
    (hm : G.Margin D η z) (hc : G.Cell D s B) (hx : Fits B x)
    (hf : G.Feasible D s v z x) : G.Simple D s v z B := by
  have hh := feasible_part (fun _ hu => h.deter hs hm hu)
  have he (y) (hy : Fits B y) := (hc.connected hx hy _ hh).mp hf
  have hr := hc.rect (fun y hy => (h.deter hs hm (he y hy)).2)
  obtain ⟨_,hd,_⟩ := h.tangent
  refine ⟨hc,hd.thin hc hr (fun y hy => hs.cap (he y hy)),?_,
    fun y hy => (h.deter hs hm (he y hy)).1⟩
  intro a ha
  have hp := he _ (fits_point.mpr ha)
  exact hd.successor hp.stays (hs.cap hp) (by simp)

theorem Simple.count (h : G.Simple D s v z B) :
    Part (fixed (G.stageMap s (fill D v z))) (Fits B) ∧ G.count D s v z B = 1 :=
  count_strict h.cell (h.thin.rect h.cell.nonempty) h.strict

end SG.Game
end
end

/-! ## GameTheory.Levels.Line -/
section
/-! One-dimensional estimates along straight lines. Two uses of the
real mean value theorem suffice for the local geometry of meetings. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] {x v : I → ℝ} {f : (I → ℝ) → ℝ} {t : ℝ}

def second (f : (I → ℝ) → ℝ) (x v : I → ℝ) := fderiv ℝ (fderiv ℝ f) x v v

theorem directional (hf : ContDiff ℝ 2 f) (v : I → ℝ) :
    ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

theorem directional_deriv (hf : ContDiff ℝ 2 f) (x u v : I → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ f y u) x v = fderiv ℝ (fderiv ℝ f) x v u := by
  have hd := (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable le_rfl x
  rw [fderiv_clm_apply hd (differentiableAt_const u)]
  simp

theorem continuous_second (hf : ContDiff ℝ 2 f) :
    Continuous (fun z : (I → ℝ) × (I → ℝ) => second f z.1 z.2) :=
  (((((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv
    le_rfl).comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)

omit [Fintype I] in
@[simp] theorem second_neg (f : (I → ℝ) → ℝ) (x v : I → ℝ) :
    second f x (-v) = second f x v := by simp [second]

theorem line_mvt (hf : Differentiable ℝ f) (x v : I → ℝ) (ht : 0 < t) :
    ∃ a ∈ Ioo (0:ℝ) t, f (x+t • v) - f x = fderiv ℝ f (x+a • v) v * t := by
  have hc : Continuous (fun a : ℝ => f (x + a • v)) := hf.continuous.comp (by fun_prop)
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope _ (fun a => fderiv ℝ f (x+a • v) v)
    ht hc.continuousOn (fun a _ => (hf _).hasFDerivAt.comp_hasDerivAt _ (line_hasDeriv x v a))
  simp only [zero_smul,add_zero,sub_zero] at he
  exact ⟨a,ha,((eq_div_iff ht.ne').mp he).symm⟩

theorem line_mvt₂ (hf : ContDiff ℝ 2 f) (x v : I → ℝ) (ht : 0 < t) :
    ∃ a ∈ Ioo (0:ℝ) t, ∃ b ∈ Ioo (0:ℝ) a,
      f (x+t • v) - f x = (fderiv ℝ f x v + second f (x+b • v) v * a) * t := by
  obtain ⟨a,ha,he⟩ := line_mvt (hf.differentiable (by norm_num)) x v ht
  obtain ⟨b,hb,he'⟩ := line_mvt ((directional hf v).differentiable le_rfl) x v ha.1
  rw [directional_deriv hf] at he'
  refine ⟨a,ha,b,hb,he.trans ?_⟩
  rw [second,← he',add_sub_cancel]

theorem line_fall (hf : ContDiff ℝ 2 f) (ht : 0 < t)
    (hd : ∀ a ∈ Ioo (0:ℝ) t, fderiv ℝ f (x+a • v) v < 0) : f (x+t • v) < f x := by
  obtain ⟨a,ha,he⟩ := line_mvt (hf.differentiable (by norm_num)) x v ht
  exact sub_neg.mp (he.trans_lt (mul_neg_of_neg_of_pos (hd a ha) ht))

theorem line_fall₂ (hf : ContDiff ℝ 2 f) (ht : 0 < t) (hd : fderiv ℝ f x v ≤ 0)
    (hh : ∀ a ∈ Ioo (0:ℝ) t, second f (x+a • v) v < 0) : f (x+t • v) < f x := by
  obtain ⟨a,ha,b,hb,he⟩ := line_mvt₂ hf x v ht
  exact sub_neg.mp (he.trans_lt (mul_neg_of_neg_of_pos
    (add_neg_of_nonpos_of_neg hd (mul_neg_of_neg_of_pos (hh b ⟨hb.1,hb.2.trans ha.2⟩) ha.1)) ht))

theorem line_rise (hf : ContDiff ℝ 2 f) (ht : 0 < t)
    (hd : ∀ a ∈ Ioo (0:ℝ) t, 0 < fderiv ℝ f (x+a • v) v) : f x < f (x+t • v) := by
  obtain ⟨a,ha,he⟩ := line_mvt (hf.differentiable (by norm_num)) x v ht
  exact sub_pos.mp (he.symm ▸ mul_pos (hd a ha) ht)

theorem line_rise₂ (hf : ContDiff ℝ 2 f) (ht : 0 < t) (hd : 0 ≤ fderiv ℝ f x v)
    (hh : ∀ a ∈ Ioo (0:ℝ) t, 0 < second f (x+a • v) v) : f x < f (x+t • v) := by
  obtain ⟨a,ha,b,hb,he⟩ := line_mvt₂ hf x v ht
  rw [← sub_pos,he]
  exact mul_pos (add_pos_of_nonneg_of_pos hd (mul_pos (hh b ⟨hb.1,hb.2.trans ha.2⟩) ha.1)) ht

end SG
end
end

/-! ## GameTheory.Levels.Tangent -/
section
/-! The tangent cone of a box and the symmetric quadratic form on
the face that contains a given point in its relative interior. -/
noncomputable section
open Set Filter Topology Function Finset
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {x v l u y : I → ℝ} {J : Set I}
  {f : (I → ℝ) → ℝ}

structure Inward (l u x v : I → ℝ) : Prop where
  lo : ∀ i, x i = l i → 0 ≤ v i
  hi : ∀ i, x i = u i → v i ≤ 0

omit [Fintype I] [DecidableEq I] in
theorem toward (hy : y ∈ Icc l u) : Inward l u x (y-x) :=
  ⟨fun i he => sub_nonneg.mpr (he.trans_le (hy.1 i)),
    fun i he => sub_nonpos.mpr ((hy.2 i).trans_eq he.symm)⟩

omit [Fintype I] [DecidableEq I] in
theorem Inward.scale (h : Inward l u x v) {r : ℝ} (hr : 0 ≤ r) : Inward l u x (r • v) :=
  ⟨fun i he => mul_nonneg hr (h.lo i he),fun i he => mul_nonpos_of_nonneg_of_nonpos hr (h.hi i he)⟩

omit [Fintype I] [DecidableEq I] in
theorem inward_closed (l u x : I → ℝ) : IsClosed {v | Inward l u x v} := by
  simp only [show ∀ v, Inward l u x v ↔ (∀ i, x i = l i → 0 ≤ v i) ∧
    (∀ i, x i = u i → v i ≤ 0) from fun _ => ⟨fun h => ⟨h.lo,h.hi⟩,fun h => ⟨h.1,h.2⟩⟩,
    setOf_and,setOf_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) continuous_const)

omit [Fintype I] in
theorem Constrained.term (hc : Constrained f l u x) (hx : x ∈ Icc l u)
    (hv : Inward l u x v) (i : I) : 0 ≤ v i * grad f x i := by
  rcases lt_trichotomy 0 (v i) with h|h|h
  · exact mul_nonneg h.le (hc.plus i ((hx.2 i).lt_of_ne fun he => h.not_le (hv.hi i he)))
  · rw [← h,zero_mul]
  exact mul_nonneg_of_nonpos_of_nonpos h.le
    (hc.minus i ((hx.1 i).lt_of_ne fun he => h.not_le (hv.lo i he.symm)))

theorem Constrained.derivative (hc : Constrained f l u x) (hx : x ∈ Icc l u)
    (hv : Inward l u x v) : 0 ≤ fderiv ℝ f x v := by
  rw [deriv_axes]; exact sum_nonneg fun i _ => hc.term hx hv i

theorem Constrained.free (hc : Constrained f l u x) (hx : x ∈ Icc l u)
    (ht : ∀ i ∉ freeAt l u x, grad f x i ≠ 0) (hv : Inward l u x v)
    (he : fderiv ℝ f x v = 0) : Tilt.Free (freeAt l u x) v := by
  intro i hi
  rw [deriv_axes] at he
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc.term hx hv j)).mp he i (mem_univ _)
  exact (mul_eq_zero.mp hh).resolve_right (ht i hi)

theorem Tilt.Nondegenerate.positive (hn : Tilt.Nondegenerate f J x)
    (hf : ContDiff ℝ 2 f) (hp : ∀ d, Tilt.Free J d → 0 ≤ second f x d)
    (hv : Tilt.Free J v) (h : v ≠ 0) : 0 < second f x v := by
  refine (hp v hv).lt_of_ne fun he => h (hn v hv ?_)
  intro i hi
  unfold grad
  rw [directional_deriv hf]
  let H := fderiv ℝ (fderiv ℝ f) x
  have hs : H (axis i) v = H v (axis i) :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have hvv : H v v = 0 := he.symm
  have hn' (t : ℝ) : 0 ≤ H (axis i) (axis i) + 2*t*H v (axis i) := by
    have hh : Tilt.Free J (axis i + t • v) := by
      intro j hj
      have he' : j ≠ i := by rintro rfl; exact hj hi
      simp [axis_apply,he',hv j hj]
    have he' : 0 ≤ H (axis i + t • v) (axis i + t • v) := hp _ hh
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,hvv,hs] at he'
    linarith
  by_contra he'
  change H v (axis i) ≠ 0 at he'
  have hh := hn' (-(H (axis i) (axis i)+1) / (2*H v (axis i)))
  rw [mul_comm 2,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero he')] at hh
  linarith

end SG
end
end

/-! ## GameTheory.Levels.Positive -/
section
/-! A constrained critical point with strict transverse signs that
is approached from below has a negative direction in its free face.
Compactness of the unit sphere makes the one-dimensional tests uniform. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG

theorem small_interval {X : Type} [MetricSpace X] {x : X} {P : ℝ → X → Prop}
    (h : ∀ᶠ z : ℝ × X in 𝓝 (0,x), P z.1 z.2) :
    ∀ᶠ z : ℝ × X in 𝓝 (0,x), ∀ a ∈ Ioo 0 z.1, P a z.2 := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,hδ,?_⟩
  rintro ⟨r,y⟩ hy a ha
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at hy
  apply hh (y:=(a,y))
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff,abs_of_pos ha.1]
  exact ⟨ha.2.trans ((le_abs_self r).trans_lt hy.1),hy.2⟩

variable {I : Type} [Fintype I] [DecidableEq I] {x v l u : I → ℝ}
  {f : (I → ℝ) → ℝ}

theorem Constrained.minimum (hc : Constrained f l u x) (hx : x ∈ Icc l u)
    (hf : ContDiff ℝ 2 f) (ht : ∀ i ∉ freeAt l u x, grad f x i ≠ 0)
    (hp : ∀ d, Tilt.Free (freeAt l u x) d → d ≠ 0 → 0 < second f x d) :
    ∀ᶠ y in 𝓝 x, y ∈ Icc l u → f x ≤ f y := by
  let U := Metric.sphere (0 : I → ℝ) 1
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let P := fun (r : ℝ) (d : U) => Inward l u x d.val → 0 < r → f x < f (x + r • d.val)
  have ha : ∀ᶠ r in 𝓝 0, ∀ d, P r d := by
    apply eventually_compact
    intro d
    rw [← nhds_prod_eq]
    have he : Continuous (fun z : ℝ × U => x + z.1 • z.2.val) := by fun_prop
    have hd : Continuous (fun z : ℝ × U => z.2.val) := continuous_subtype_val.comp continuous_snd
    by_cases hi : Inward l u x d.val
    · rcases (hc.derivative hx hi).eq_or_lt with h|h
      · have hn : d.val ≠ 0 := by
          intro he'
          have hm : dist d.val 0 = 1 := d.property
          simp [he'] at hm
        have hs := hp _ (hc.free hx ht hi h.symm) hn
        have hh : ∀ᶠ z : ℝ × U in 𝓝 (0,d), 0 < second f (x + z.1 • z.2.val) z.2.val :=
          ((continuous_second hf).comp (he.prodMk hd)).continuousAt.eventually
            (lt_mem_nhds (by simpa only [comp_apply,zero_smul,add_zero] using hs))
        filter_upwards [small_interval (P:=fun r (v : U) =>
          0 < second f (x + r • v.val) v.val) hh] with z hz
        exact fun hv hr => line_rise₂ hf hr (hc.derivative hx hv) hz
      have hh : ∀ᶠ z : ℝ × U in 𝓝 (0,d), 0 < fderiv ℝ f (x + z.1 • z.2.val) z.2.val :=
        (((hf.continuous_fderiv (by norm_num)).comp he).clm_apply hd).continuousAt.eventually
          (lt_mem_nhds (by simpa only [comp_apply,zero_smul,add_zero] using h))
      filter_upwards [small_interval (P:=fun r (v : U) =>
        0 < fderiv ℝ f (x + r • v.val) v.val) hh] with z hz
      exact fun _ hr => line_rise hf hr hz
    filter_upwards [hd.continuousAt.eventually ((inward_closed l u x).isOpen_compl.mem_nhds
      (show d.val ∈ {w | Inward l u x w}ᶜ from hi))] with z hz
    exact fun hv => (hz hv).elim
  have he : Tendsto (fun y => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt,sub_self,norm_zero] using
      (show Continuous (fun y => ‖y-x‖) by fun_prop).continuousAt (x:=x)
  filter_upwards [he.eventually ha] with y hy hy'
  by_cases he' : y = x
  · rw [he']
  have hp' := norm_pos_iff.mpr (sub_ne_zero.mpr he')
  let d : U := ⟨‖y-x‖⁻¹ • (y-x),by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr hp'),inv_mul_cancel₀ hp'.ne']⟩
  have hh := hy d ((toward (x:=x) hy').scale (inv_nonneg.mpr hp'.le)) hp'
  simpa only [d,smul_smul,mul_inv_cancel₀ hp'.ne',one_smul,add_sub_cancel] using hh.le

theorem Constrained.negative (hc : Constrained f l u x) (hx : x ∈ Icc l u)
    (hf : ContDiff ℝ 2 f) (ht : ∀ i ∉ freeAt l u x, grad f x i ≠ 0)
    (hn : Tilt.Nondegenerate f (freeAt l u x) x)
    (hl : ¬∀ᶠ y in 𝓝 x, y ∈ Icc l u → f x ≤ f y) :
    ∃ d, Tilt.Free (freeAt l u x) d ∧ second f x d < 0 := by
  by_contra! h
  exact hl (hc.minimum hx hf ht fun _ => hn.positive hf h)

end SG
end
end

/-! ## GameTheory.Descent -/
section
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
end
end

/-! ## GameTheory.Levels.Slide -/
section
/-! Local connections below a given level. A translated endpoint is
common up to a short path in a relatively open sublevel. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] {x v l u : I → ℝ} {C : Set (I → ℝ)}
  {f : (I → ℝ) → ℝ} {P : (I → ℝ) → Prop}

def Slide (C : Set (I → ℝ)) (f : (I → ℝ) → ℝ) (x v : I → ℝ) (P : (I → ℝ) → Prop) :=
  ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), z.2 ∈ C → P z.2 → 0 < z.1 →
    z.2 + z.1 • v ∈ C ∧ f (z.2 + z.1 • v) < f z.2

theorem Slide.local_path (h : Slide C f x v P) (hc : Convex ℝ C)
    (hf : Continuous f) (hx : x ∈ C) (hp : P x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, x+r • v ∈ sublevel C f (f x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ sublevel C f (f x) → P y →
        JoinedIn (sublevel C f (f x)) y (x+r • v) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have he : x+r • v ∈ sublevel C f (f x) := hh (y:=(r,x)) (by
    simp [Prod.dist_eq,Real.dist_eq,abs_of_pos hr.1,hδ,hr.2]) hx hp hr.1
  refine ⟨he,?_⟩
  have hu : Tendsto (fun y => y+r • v) (𝓝 x) (𝓝 (x+r • v)) :=
    (continuous_id.add continuous_const).continuousAt
  filter_upwards [Metric.ball_mem_nhds x hδ,hu.eventually (near_join hc hf he)] with y hy hj
  intro ht hp'
  have hs (a : ℝ) (ha : a ∈ Icc 0 r) : y+a • v ∈ sublevel C f (f x) := by
    rcases ha.1.eq_or_lt with h₀|h₀
    · simpa [← h₀] using ht
    have hm := hh (y:=(a,y)) (by
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨by simpa [Real.dist_eq,abs_of_pos h₀] using ha.2.trans_lt hr.2,hy⟩) ht.1 hp' h₀
    exact ⟨hm.1,hm.2.trans ht.2⟩
  refine JoinedIn.trans ?_ (hj (hs r ⟨hr.1.le,le_rfl⟩).1).symm
  refine ⟨Path.ofLine (f:=fun a => y + (a*r) • v) (by fun_prop) (by simp) (by simp),?_⟩
  exact fun a => hs _ ⟨mul_nonneg a.property.1 hr.1.le,
    mul_le_of_le_one_left hr.1.le a.property.2⟩

theorem Inward.near (h : Inward l u x v) (hx : x ∈ Icc l u) :
    ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), z.2 ∈ Icc l u → 0 < z.1 →
      z.2 + z.1 • v ∈ Icc l u := by
  have he (i : I) : Continuous (fun z : ℝ × (I → ℝ) => (z.2+z.1 • v) i) := by fun_prop
  have hh : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), ∀ i, z.2 ∈ Icc l u → 0 < z.1 →
      l i ≤ (z.2 + z.1 • v) i ∧ (z.2 + z.1 • v) i ≤ u i := by
    apply eventually_all.mpr
    intro i
    have hl : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), z.2 ∈ Icc l u → 0 < z.1 →
        l i ≤ (z.2 + z.1 • v) i := by
      rcases (hx.1 i).eq_or_lt with hi|hi
      · exact Eventually.of_forall fun _ hy ht =>
          (hy.1 i).trans (le_add_of_nonneg_right (mul_nonneg ht.le (h.lo i hi.symm)))
      filter_upwards [(he i).continuousAt.eventually
        (lt_mem_nhds (by simpa using hi : l i < (x+(0:ℝ) • v) i))]
        with z hz
      exact fun _ _ => hz.le
    rcases (hx.2 i).eq_or_lt with hi|hi
    · filter_upwards [hl] with z hz
      exact fun hy ht => ⟨hz hy ht,(add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos ht.le (h.hi i hi))).trans (hy.2 i)⟩
    filter_upwards [hl,(he i).continuousAt.eventually
      (gt_mem_nhds (by simpa using hi : (x+(0:ℝ) • v) i < u i))] with z hz h'
    exact fun hy ht => ⟨hz hy ht,h'.le⟩
  exact hh.mono fun _ hz hy ht => ⟨fun i => (hz i hy ht).1,fun i => (hz i hy ht).2⟩

theorem Inward.first (h : Inward l u x v) (hx : x ∈ Icc l u)
    (hf : ContDiff ℝ 2 f) (hd : fderiv ℝ f x v < 0) :
    Slide (Icc l u) f x v (fun _ => True) := by
  have he : Continuous (fun z : ℝ × (I → ℝ) => z.2 + z.1 • v) := by fun_prop
  have hh : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), fderiv ℝ f (z.2+z.1 • v) v < 0 :=
    ((directional hf v).continuous.comp he).continuousAt.eventually
      (gt_mem_nhds (by simpa only [comp_apply,zero_smul,add_zero] using hd))
  filter_upwards [h.near hx,small_interval (P:=fun r y => fderiv ℝ f (y+r • v) v < 0) hh]
    with z hz h'
  exact fun hy _ hr => ⟨hz hy hr,line_fall hf hr h'⟩

theorem Inward.second (h : Inward l u x v) (hx : x ∈ Icc l u)
    (hf : ContDiff ℝ 2 f) (hd : SG.second f x v < 0) :
    Slide (Icc l u) f x v (fun y => fderiv ℝ f y v ≤ 0) := by
  have he : Continuous (fun z : ℝ × (I → ℝ) => (z.2+z.1 • v,v)) := by fun_prop
  have hh : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), SG.second f (z.2+z.1 • v) v < 0 :=
    ((continuous_second hf).comp he).continuousAt.eventually
      (gt_mem_nhds (by simpa only [comp_apply,zero_smul,add_zero] using hd))
  filter_upwards [h.near hx,small_interval (P:=fun r y => SG.second f (y+r • v) v < 0) hh]
    with z hz h'
  exact fun hy ha hr => ⟨hz hy hr,line_fall₂ hf hr ha h'⟩

end SG
end
end

/-! ## GameTheory.Levels.Well -/
section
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
end
end

/-! ## GameTheory.Levels.Contact -/
section
/-! A feasible strict descent direction prevents distinct components
from having a common boundary point. This works on a smaller box as
long as the component approaches the point from inside that box. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {x v l u : I → ℝ} {a : ℝ}
  {B U V : Set (I → ℝ)} {f : (I → ℝ) → ℝ}

omit [DecidableEq I] in
theorem Well.step (h : Well B f a U) (hb : Icc l u ⊆ B) (hs : U ⊆ Icc l u)
    (hx : x ∈ closure U) (he : f x = a) (hf : ContDiff ℝ 2 f)
    (hv : Inward l u x v) (hd : fderiv ℝ f x v < 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), x + r • v ∈ U := by
  have hm := closure_minimal hs isClosed_Icc hx
  subst a
  filter_upwards [(hv.first hm hf hd).local_path (convex_Icc _ _) hf.continuous hm trivial]
    with r hr
  obtain ⟨y,hy,hj⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hr.2).exists
  exact h.contains hy ((hj ⟨hs hy,(h.sub hy).2⟩ trivial).mono
    (fun _ hz => ⟨hb hz.1,hz.2⟩))

omit [DecidableEq I] in
theorem Well.enters (h : Well (Icc l u) f a U) (hx : x ∈ closure U)
    (hf : ContDiff ℝ 2 f) (hv : Inward l u x v) (hd : fderiv ℝ f x v < 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), x + r • v ∈ U := by
  by_cases hm : x ∈ U
  · have hh := (hv.first (h.box hx) hf hd).local_path h.convex hf.continuous (h.box hx) trivial
    filter_upwards [hh,(line_tendsto x v).eventually (h.near hm)] with r hr hn
    exact hn hr.1.1
  exact h.step Subset.rfl (fun _ hy => (h.sub hy).1) hx (h.boundary hx hm) hf hv hd

omit [Fintype I] in
theorem axis_in (_hx : x ∈ Icc l u) {i : I} (hi : x i < u i) : Inward l u x (axis i) := by
  constructor
  · intro j _; rw [axis_apply]; split <;> norm_num
  intro j hj
  have he : j ≠ i := by rintro rfl; exact hi.ne hj
  simp [axis_apply,he]

omit [Fintype I] in
theorem neg_axis_in (_hx : x ∈ Icc l u) {i : I} (hi : l i < x i) :
    Inward l u x (-axis i) := by
  constructor
  · intro j hj
    have he : j ≠ i := by rintro rfl; exact hi.ne hj.symm
    simp [axis_apply,he]
  intro j _; rw [Pi.neg_apply,axis_apply]; split <;> norm_num

omit [Fintype I] in
theorem constrained_of_inward (hx : x ∈ Icc l u)
    (h : ∀ v, Inward l u x v → 0 ≤ fderiv ℝ f x v) : Constrained f l u x := by
  refine ⟨fun _ hi => h _ (axis_in hx hi),fun i hi => ?_⟩
  simpa only [grad,map_neg,neg_nonneg] using h _ (neg_axis_in hx hi)

structure Meeting (B : Set (I → ℝ)) (f : (I → ℝ) → ℝ) (a : ℝ)
    (U V : Set (I → ℝ)) (x : I → ℝ) : Prop where
  left : Well B f a U
  right : Well B f a V
  ne : U ≠ V
  here : x ∈ closure U
  there : x ∈ closure V

namespace Meeting
omit [DecidableEq I] in
theorem swap (h : Meeting B f a U V x) : Meeting B f a V U x :=
  ⟨h.right,h.left,h.ne.symm,h.there,h.here⟩

omit [DecidableEq I] in
theorem level (h : Meeting B f a U V x) : f x = a :=
  (h.left.bound _ h.here).eq_of_not_lt fun hl => h.ne
    (h.left.unique h.right (h.left.lower h.here hl) (h.right.lower h.there hl))

theorem critical (h : Meeting (Icc l u) f a U V x) (hf : ContDiff ℝ 2 f) :
    Constrained f l u x := by
  apply constrained_of_inward (h.left.box h.here)
  intro v hv
  by_contra! hd
  obtain ⟨_,hu,hv'⟩ := ((h.left.enters h.here hf hv hd).and
    (h.right.enters h.there hf hv hd)).exists
  exact h.ne (h.left.unique h.right hu hv')

omit [DecidableEq I] in
theorem below (h : Meeting B f a U V x) :
    ¬∀ᶠ y in 𝓝 x, y ∈ B → f x ≤ f y := by
  intro hh
  obtain ⟨y,hy,he⟩ := ((mem_closure_iff_frequently.mp h.here).and_eventually hh).exists
  exact (h.left.sub hy).2.not_le (h.level.symm.trans_le (he (h.left.sub hy).1))

end Meeting
end SG
end
end

/-! ## GameTheory.Levels.Rays -/
section
/-! A negative line supplies two rays in the lower sublevel. Every
sufficiently close lower point is joined to one of their endpoints.
This does not require a choice of Morse coordinates. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {x v l u : I → ℝ} {a : ℝ}
  {B U V : Set (I → ℝ)} {f : (I → ℝ) → ℝ}

def RayIn (U : Set (I → ℝ)) (x d : I → ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), x+r • d ∈ U

omit [DecidableEq I] in
theorem RayIn.limit (h : RayIn U x v) : x ∈ closure U := mem_closure_of_tendsto (line_tendsto x v) h

omit [DecidableEq I] in
theorem RayIn.well (h : RayIn (sublevel B f a) x v) (hc : Convex ℝ B) (hk : IsCompact B)
    (hf : Continuous f) : ∃ U, Well B f a U ∧ RayIn U x v := by
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  let g := fun t : ℝ => x+t • v
  have ha : g '' Ioo 0 r ⊆ sublevel B f a := by rintro _ ⟨t,ht,rfl⟩; exact hh ht
  obtain ⟨b,hb⟩ := nonempty_Ioo.mpr (show 0 < r from hr)
  have he : g b ∈ sublevel B f a := hh hb
  have hw : Well B f a (SG.well B f a (g b)) := ⟨hc,hk,hf,_,he,rfl⟩
  refine ⟨_,hw,?_⟩
  have hp := isPreconnected_Ioo (a:=(0:ℝ)) (b:=r) |>.image g
    (show Continuous g by unfold g; fun_prop).continuousOn
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r from hr)] with t ht
  exact hw.absorb hp ha (well_self he) ⟨_,hb,rfl⟩ ⟨_,ht,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem ray_ceiling (h : RayIn (sublevel B f (f x)) x v)
    (h' : RayIn (sublevel B f (f x)) x (-v)) : Ceiling f x v := by
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨s,hs,hh'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h'
  refine ⟨0,?_⟩
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos (show 0 < s from hs)) (show 0 < r from hr)] with t ht
  rw [zero_mul,add_zero]
  rcases lt_trichotomy 0 t with h|h|h
  · exact (hh (show t ∈ Ioo 0 r from ⟨h,ht.2⟩)).2.le
  · simp [← h]
  have he : f (x + (-t) • (-v)) < f x :=
    (hh' (show -t ∈ Ioo 0 s from ⟨neg_pos.mpr h,by linarith [ht.1]⟩)).2
  simpa only [neg_smul,smul_neg,neg_neg] using he.le

structure Downslope (l u : I → ℝ) (f : (I → ℝ) → ℝ) (x d : I → ℝ) : Prop where
  box : x ∈ Icc l u
  smooth : ContDiff ℝ 2 f
  critical : Constrained f l u x
  free : Tilt.Free (freeAt l u x) d
  drop : second f x d < 0

namespace Downslope

theorem nz (h : Downslope l u f x v) : v ≠ 0 := by
  rintro rfl
  simpa [second] using h.drop

theorem neg (h : Downslope l u f x v) : Downslope l u f x (-v) := by
  refine ⟨h.box,h.smooth,h.critical,?_,by rw [second_neg]; exact h.drop⟩
  intro i hi
  simp [h.free i hi]

theorem inward (h : Downslope l u f x v) : Inward l u x v :=
  ⟨fun i hi => le_of_eq (h.free i (fun he => he.1.ne hi.symm)).symm,
    fun i hi => le_of_eq (h.free i (fun he => he.2.ne hi))⟩

theorem path (h : Downslope l u f x v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), x+r • v ∈ sublevel (Icc l u) f (f x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ sublevel (Icc l u) f (f x) → fderiv ℝ f y v ≤ 0 →
        JoinedIn (sublevel (Icc l u) f (f x)) y (x+r • v) :=
  (h.inward.second h.box h.smooth h.drop).local_path (convex_Icc _ _)
    h.smooth.continuous h.box (h.critical.stationary.zero h.free).le

theorem ray (h : Downslope l u f x v) : RayIn (sublevel (Icc l u) f (f x)) x v :=
  h.path.mono fun _ hr => hr.1

theorem ceiling (h : Downslope l u f x v) : Ceiling f x v := ray_ceiling h.ray h.neg.ray

theorem cover (h : Downslope l u f x v) (hu : Well (Icc l u) f (f x) U)
    (hv : Well (Icc l u) f (f x) V) (hp : RayIn U x v) (hm : RayIn V x (-v)) :
    ∀ᶠ y in 𝓝 x, y ∈ sublevel (Icc l u) f (f x) → y ∈ U ∪ V := by
  obtain ⟨_,ha,hb⟩ := (h.path.and hp).exists
  obtain ⟨_,ha',hb'⟩ := (h.neg.path.and hm).exists
  filter_upwards [ha.2,ha'.2] with y hy hy'
  intro he
  rcases le_total (fderiv ℝ f y v) 0 with h₁|h₁
  · exact Or.inl (hu.contains hb (hy he h₁).symm)
  exact Or.inr (hv.contains hb' (hy' he (by simpa only [map_neg,neg_nonpos])).symm)

end Downslope
end SG
end
end

/-! ## GameTheory.Levels.Fork -/
section
/-! At most two components can touch a generic critical point from
below. If two do touch, a free descending line can be oriented to
enter the designated lower component along the positive ray. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {x v l u : I → ℝ} {a : ℝ}
  {B U V R : Set (I → ℝ)} {f : (I → ℝ) → ℝ}

omit [DecidableEq I] in
theorem Well.covered (h : Well B f a R) (hr : x ∈ closure R)
    (hu : Well B f a U) (hv : Well B f a V)
    (hc : ∀ᶠ y in 𝓝 x, y ∈ sublevel B f a → y ∈ U ∪ V) : R = U ∨ R = V := by
  obtain ⟨y,hy,he⟩ := ((mem_closure_iff_frequently.mp hr).and_eventually hc).exists
  exact (he (h.sub hy)).imp (h.unique hu hy) (h.unique hv hy)

theorem Meeting.orient (h : Meeting (Icc l u) f a U V x) (hd : Downslope l u f x v) :
    ∃ d, Downslope l u f x d ∧ RayIn U x d ∧ RayIn V x (-d) := by
  have hm := h.level
  subst a
  obtain ⟨P,hp,hp'⟩ := hd.ray.well h.left.convex h.left.compact h.left.cont
  obtain ⟨M,hm,hm'⟩ := hd.neg.ray.well h.left.convex h.left.compact h.left.cont
  have hc := hd.cover hp hm hp' hm'
  have ht := h.right.covered h.there hp hm hc
  rcases h.left.covered h.here hp hm hc with hu|hu
  · have hv := ht.resolve_left (fun he => h.ne (hu.trans he.symm))
    exact ⟨v,hd,hu.symm ▸ hp',hv.symm ▸ hm'⟩
  have hv := ht.resolve_right (fun he => h.ne (hu.trans he.symm))
  exact ⟨-v,hd.neg,hu.symm ▸ hm',by rw [neg_neg,hv]; exact hp'⟩

theorem Downslope.other (hd : Downslope l u f x v) (hu : Well (Icc l u) f a U)
    (he : f x = a) (hp : RayIn U x v) (hn : ∀ᶠ r in 𝓝[>] (0:ℝ), x+r • (-v) ∉ U) :
    ∃ V, Meeting (Icc l u) f a U V x ∧ RayIn V x (-v) := by
  subst a
  obtain ⟨V,hv,hv'⟩ := hd.neg.ray.well hu.convex hu.compact hu.cont
  refine ⟨V,⟨hu,hv,?_,hp.limit,hv'.limit⟩,hv'⟩
  obtain ⟨r,hr,hr'⟩ := (hn.and hv').exists
  exact fun h => hr (h.symm ▸ hr')

omit [DecidableEq I] in
theorem Meeting.opposite (h : Meeting B f a U V x) (hn : RayIn V x (-v)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), x+r • (-v) ∉ U :=
  hn.mono fun _ hr hh => h.ne (h.left.unique h.right hh hr)

omit [DecidableEq I] in
theorem second_eq {g : (I → ℝ) → ℝ} (he : f =ᶠ[𝓝 x] g) (v : I → ℝ) :
    second f x v = second g x v := by
  have hh : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := he.fderiv
  rw [second,second,hh.fderiv_eq]

end SG
end
end

/-! ## GameTheory.Levels.Boxes -/
section
/-! Sublevel notation in the stochastic game. At a point common to
several boxes, alignment means that every active lower face is shared. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s t : S}
  {η a : ℝ} {C : Smoothing I η} {x v : I → ℝ} {U V : Set (I → ℝ)}

structure Scene (G : Game S A) (T : Set S) (C : Smoothing I η) : Prop where
  obs : G.Obstruction T η
  generic : G.Generic T C

def low (G : Game S A) (s : S) (η : ℝ) (i : I) := G.level s i - η/8

abbrev below (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (a : ℝ) :=
  sublevel (G.innerBox s η) (G.W T C s) a

abbrev basin (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (a : ℝ) :=
  well (G.innerBox s η) (G.W T C s) a

abbrev Basin (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (a : ℝ) :=
  Well (G.innerBox s η) (G.W T C s) a

abbrev Meets (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (a : ℝ) :=
  Meeting (G.innerBox s η) (G.W T C s) a

abbrev Down (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) :=
  Downslope (G.low s η) (fun _ => 7/8) (G.W T C s)

def Aligned (G : Game S A) (D : Set S) (η : ℝ) (x : I → ℝ) :=
  ∀ s ∈ D, ∀ i, G.Floor η s x i → ∀ t ∈ D, G.level s i = G.level t i

theorem Aligned.sub (ha : G.Aligned D η x) (he : E ⊆ D) : G.Aligned E η x :=
  fun _ hs _ hi _ ht => ha _ (he hs) _ hi _ (he ht)

theorem Aligned.floor (ha : G.Aligned D η x) (hs : s ∈ D) (ht : t ∈ D) {i : I}
    (hi : G.Floor η s x i) : G.Floor η t x i := by
  unfold Floor at *
  rw [← ha _ hs i hi _ ht]; exact hi

theorem Aligned.slack (ha : G.Aligned D η x) (hx : G.InAll D η x)
    (hs : s ∈ D) (ht : t ∈ D) (i : I) (hi : G.low s η i < x i) : G.low t η i < x i :=
  (show G.low t η i ≤ x i from (hx t ht).1 i).lt_of_ne
    fun he => hi.ne (ha.floor ht hs (i:=i) he.symm).symm

theorem Aligned.one (ha : G.Aligned D η x) (hx : G.InAll D η x) (hs : s ∈ D) (ht : t ∈ D) :
    ∀ᶠ y in 𝓝 x, y ∈ G.innerBox s η → y ∈ G.innerBox t η := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ i, G.low s η i ≤ y i → G.low t η i ≤ y i := by
    apply eventually_all.mpr
    intro i
    rcases (show G.low t η i ≤ x i from (hx t ht).1 i).eq_or_lt with he|he
    · have h' := ha.floor ht hs (i:=i) he.symm
      exact Eventually.of_forall fun _ hy => he.trans_le ((show x i = G.low s η i from h').trans_le hy)
    exact ((continuous_apply i).continuousAt.eventually (lt_mem_nhds he)).mono fun _ hy _ => hy.le
  exact hh.mono fun _ hy hz => ⟨fun i => hy i (hz.1 i),hz.2⟩

theorem Aligned.boxes (ha : G.Aligned D η x) (hx : G.InAll D η x) (hs : s ∈ D) (ht : t ∈ D) :
    ∀ᶠ y in 𝓝 x, y ∈ G.innerBox s η ↔ y ∈ G.innerBox t η :=
  (ha.one hx hs ht).and (ha.one hx ht hs) |>.mono fun _ h => ⟨h.1,h.2⟩

theorem Aligned.critical (ha : G.Aligned D η x) (hx : G.InAll D η x) (hs : s ∈ D) (ht : t ∈ D)
    (he : G.Agrees T C D x) (hc : G.Critical T C s x) : G.Critical T C t x := by
  have hg (i) : grad (G.W T C t) x i = grad (G.W T C s) x i := by
    rw [grad,grad,(he t ht s hs).fderiv_eq]
  exact ⟨fun i hi => by rw [hg]; exact hc.plus i hi,
    fun i hi => by rw [hg]; exact hc.minus i (ha.slack hx ht hs i hi)⟩

variable [∀ i, Nonempty (A i)]

theorem Scene.regular (h : G.Scene T C) (s : S) : ContDiff ℝ 2 (G.W T C s) :=
  h.obs.regular C s

theorem Scene.basin (h : G.Scene T C) (hx : x ∈ G.below T C s a) :
    G.Basin T C s a (G.basin T C s a x) :=
  ⟨convex_Icc _ _,isCompact_Icc,(h.regular s).continuous,_,hx,rfl⟩

theorem Scene.negative (h : G.Scene T C) (hx : x ∈ G.innerBox s η)
    (hc : G.Critical T C s x) (hl : ¬G.LocalMin T C s x) : ∃ v, G.Down T C s x v := by
  have hg := inner_grid hx
  obtain ⟨b,hb⟩ := hg.exists
  have hn := (Tilt.Generic.good h.generic s _ b).nonsingular x hb
    (Constrained.stationary hc)
  obtain ⟨v,hv,hd⟩ := Constrained.negative hc hx (h.regular s)
    (h.generic.transverse hg (Constrained.stationary hc)) hn hl
  exact ⟨v,hx,h.regular s,hc,hv,hd⟩

theorem Scene.orient (h : G.Scene T C) (hm : G.Meets T C s a U V x) :
    ∃ v, G.Down T C s x v ∧ RayIn U x v ∧ RayIn V x (-v) := by
  obtain ⟨v,hv⟩ := h.negative (hm.left.box hm.here) (hm.critical (h.regular s)) hm.below
  exact hm.orient hv

end SG.Game
end
end

/-! ## GameTheory.Levels.Sides -/
section
/-! Simultaneous identification of the two sides at all retained
states. The line is oriented toward the original component. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s t : S}
  {η a : ℝ} {C : Smoothing I η} {p d : I → ℝ} {U W : Set (I → ℝ)}
  {V : S → Set (I → ℝ)}

structure Sides (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (a : ℝ) (U : Set (I → ℝ)) (V : S → Set (I → ℝ)) (p d : I → ℝ) : Prop where
  scene : G.Scene T C
  live : D ⊆ Tᶜ
  box : G.InAll D η p
  aligned : G.Aligned D η p
  agree : G.Agrees T C D p
  down : ∀ s ∈ D, G.Down T C s p d
  meet : ∀ s ∈ D, G.Meets T C s a U (V s) p
  lower : RayIn U p d
  upper : ∀ s ∈ D, RayIn (V s) p (-d)

variable [∀ i, Nonempty (A i)]

theorem Aligned.down (ha : G.Aligned D η p) (hx : G.InAll D η p) (hs : s ∈ D) (ht : t ∈ D)
    (he : G.Agrees T C D p) (h : G.Scene T C) (hd : G.Down T C s p d) :
    G.Down T C t p d := by
  refine ⟨hx _ ht,h.regular t,ha.critical hx hs ht he hd.critical,?_,?_⟩
  · intro i hi
    exact hd.free i (fun hh => hi ⟨ha.slack hx hs ht i hh.1,hh.2⟩)
  rw [second_eq (he t ht s hs)]
  exact hd.drop

theorem Scene.sides (h : G.Scene T C) (hl : D ⊆ Tᶜ) (hs : s ∈ D)
    (hb : ∀ t ∈ D, G.Basin T C t a U) (ha : G.Aligned D η p)
    (he : G.Agrees T C D p) (hm : G.Meets T C s a U W p) :
    ∃ V d, G.Sides T C D a U V p d := by
  obtain ⟨d,hd,hp,hn⟩ := h.orient hm
  have hx : G.InAll D η p := fun t ht => (hb t ht).box hm.here
  have hf (t) (ht : t ∈ D) := ha.down hx hs ht he h hd
  have hu (t : S) : ∃ V, t ∈ D → G.Meets T C t a U V p ∧ RayIn V p (-d) := by
    by_cases ht : t ∈ D
    · obtain ⟨V,hV⟩ := (hf t ht).other (hb t ht)
        ((he t ht s hs).eq_of_nhds.trans hm.level) hp (hm.opposite hn)
      exact ⟨V,fun _ => hV⟩
    exact ⟨∅,fun h' => (ht h').elim⟩
  choose V hv using hu
  exact ⟨V,d,h,hl,hx,ha,he,hf,fun t ht => (hv t ht).1,hp,fun t ht => (hv t ht).2⟩

namespace Sides
omit [∀ i, Nonempty (A i)] in
theorem line (h : G.Sides T C D a U V p d) (he : E ⊆ D) (hs : s ∈ E) :
    G.UpperLine T C E s p d :=
  ⟨h.scene.obs,he.trans h.live,hs,fun _ ht => h.box _ (he ht),
    fun _ ht _ hu => h.agree _ (he ht) _ (he hu),(h.down s (he hs)).nz,
    (h.down s (he hs)).ceiling⟩

omit [∀ i, Nonempty (A i)] in
theorem saddle (h : G.Sides T C D a U V p d) (he : E ⊆ D) (hs : s ∈ E) :
    G.Saddle T C E s p := by
  have hd := h.down s (he hs)
  exact ⟨hd.critical,d,h.line he hs,fun i hi => hd.free i (fun ha => ha.1.ne hi.symm)⟩

omit [∀ i, Nonempty (A i)] in
theorem cover (h : G.Sides T C D a U V p d) (hs : s ∈ D) :
    ∀ᶠ y in 𝓝 p, y ∈ G.below T C s a → y ∈ U ∪ V s := by
  have hm := h.meet s hs
  have hd := h.down s hs
  have hh := hm.level
  subst a
  exact hd.cover hm.left hm.right h.lower (h.upper s hs)

theorem deterministic (h : G.Sides T C D a U V p d) (hv : G.Valid T D)
    (hs : s ∈ D) (hm : G.Marked T s) : (G.route T s).Deterministic :=
  hm.spec.deterministic h.scene.obs (hv.self hs) (hv.whole s hs) h.live (hv.routes s hs hm)
    h.box h.agree (h.down s hs).nz (h.down s hs).ceiling

end Sides
end SG.Game
end
end

/-! ## GameTheory.Levels.Chord -/
section
/-! Absence of local upper affine supports forces a strict chord
inequality. Combined with the one-sided derivative at the endpoint,
this gives the coordinate separation needed at a meeting. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x d : I → ℝ} {a c : ℝ}

omit [Fintype I] in
theorem chord (hf : Continuous f) (ha : 0 < a)
    (he : f (x+a • d) ≤ f x + c*a)
    (hn : ∀ t ∈ Ioo 0 a, ¬Ceiling f (x+t • d) d) :
    ∀ t ∈ Ioo 0 a, f (x+t • d) < f x + c*t := by
  let F := fun t : ℝ => f (x+t • d) - c*t
  have hc : Continuous F := by unfold F; fun_prop
  have h₀ : F 0 = f x := by simp [F]
  have h₁ : F a ≤ f x := sub_le_iff_le_add.mpr he
  have hb (t) (ht : t ∈ Ioo 0 a) (hm : ∀ b ∈ Icc 0 a, F b ≤ F t) : False := by
    apply hn t ht
    refine ⟨c,?_⟩
    have hu : Tendsto (fun r : ℝ => t+r) (𝓝 0) (𝓝 t) := by
      simpa only [ContinuousAt,add_zero] using
        (show Continuous (fun r : ℝ => t+r) by fun_prop).continuousAt (x:=0)
    filter_upwards [hu.eventually (Ioo_mem_nhds ht.1 ht.2)] with r hr
    have h := hm _ (Ioo_subset_Icc_self hr)
    unfold F at h
    rw [add_smul,← add_assoc] at h
    linarith
  intro t ht
  by_contra! hh
  have hl : f x ≤ F t := le_sub_iff_add_le.mpr hh
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.le) hc.continuousOn
  rcases hu.1.eq_or_lt with h|h
  · subst u
    exact hb t ht fun b h' => (hm h').trans (h₀.trans_le hl)
  rcases hu.2.eq_or_lt with h'|h'
  · subst u
    exact hb t ht fun b h' => (hm h').trans (h₁.trans hl)
  exact hb u ⟨h,h'⟩ fun _ hx => hm hx

theorem chord_rise (hf : ContDiff ℝ 2 f) (hd : 0 ≤ fderiv ℝ f x d)
    (hn : ∀ t ∈ Ioo (0:ℝ) 1, ¬Ceiling f (x+t • d) d) :
    f x < f (x+d) := by
  by_contra! h
  have hb := chord hf.continuous zero_lt_one (c:=0)
    (by simpa only [one_smul,zero_mul,add_zero] using h) hn (1/2) (by constructor <;> norm_num)
  rw [zero_mul,add_zero] at hb
  let c := (f (x+((1:ℝ)/2) • d)-f x)*2
  have hc : c < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hb) (by norm_num)
  have hh := chord hf.continuous (half_pos zero_lt_one : (0:ℝ) < 1/2)
    (x:=x) (d:=d) (c:=c) (by unfold c; linarith)
    (fun t ht => hn t ⟨ht.1,ht.2.trans (half_lt_self zero_lt_one)⟩)
  obtain ⟨t,ht,he⟩ := (((slope_right x d (hf.differentiable (by norm_num) x)).eventually
    (lt_mem_nhds (hc.trans_le hd))).and (Ioo_mem_nhdsGT (half_pos zero_lt_one))).exists
  have hu := (lt_inv_mul_iff₀ he.1).mp ht
  linarith [hh t he]

end SG
end
end

/-! ## GameTheory.Levels.Slice -/
section
/-! Separation by a controller coordinate. Only the lower bound on
the side with larger coordinate and one point on the other side are
needed to choose the corresponding price list. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} [Fintype I] {U : Set (I → ℝ)} {p d : I → ℝ} {i : I}

omit [Fintype I] in
theorem RayIn.less (h : RayIn U p d) (hi : d i < 0) : ∃ x ∈ U, x i < p i := by
  obtain ⟨r,hr,hr'⟩ := (h.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  exact ⟨_,hr,add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hr' hi)⟩

omit [Fintype I] in
theorem RayIn.greater (h : RayIn U p d) (hi : 0 < d i) : ∃ x ∈ U, p i < x i := by
  obtain ⟨r,hr,hr'⟩ := (h.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  exact ⟨_,hr,lt_add_of_pos_right _ (mul_pos hr' hi)⟩

omit [Fintype I] in
theorem above_slice (h : IsPreconnected U) (hr : RayIn U p d) (hd : 0 < d i)
    (hn : ∀ x ∈ U, x i ≠ p i) : ∀ x ∈ closure U, p i ≤ x i := by
  obtain ⟨y,hy,hy'⟩ := hr.greater hd
  have hh : U ⊆ {x | p i ≤ x i} := by
    intro x hx
    change p i ≤ x i
    by_contra! he
    obtain ⟨z,hz,hz'⟩ := h.intermediate_value hx hy (continuous_apply i).continuousOn
      (show p i ∈ Icc (x i) (y i) from ⟨he.le,hy'.le⟩)
    exact hn z hz hz'
  exact fun _ hx => closure_minimal hh (isClosed_le continuous_const (continuous_apply i)) hx

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {L : Labels S A} {X : Reps S A}
  {η a : ℝ} {C : Smoothing I η} {y : I → ℝ} {B : Set (Joint A)}

structure Capped (G : Game S A) (T D : Set S) (L : Labels S A) (X : Reps S A)
    (η : ℝ) (p : I → ℝ) : Prop where
  box : G.InAll D η p
  cap : ∀ s B, G.Uses T D L s B → G.Cap s η p (X s B)

theorem Capped.segment (hp : G.Capped T D L X η p) (hy : G.Capped T D L X η y)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : G.Capped T D L X η (p+r • (y-p)) := by
  constructor
  · intro s hs
    have he : p + r • (y-p) = (1-r) • p + r • y := by
      rw [sub_smul,one_smul,smul_sub]; abel
    rw [he]
    exact convex_Icc _ _ (hp.box s hs) (hy.box s hs) (sub_nonneg.mpr hr.2) hr.1
      (sub_add_cancel _ _)
  intro s B hb i b
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  have h₁ := hp.cap s B hb i b
  have h₂ := hy.cap s B hb i b
  linarith [mul_le_mul_of_nonneg_left h₂ hr.1,mul_le_mul_of_nonneg_left h₁
    (sub_nonneg.mpr hr.2)]

variable [∀ i, Nonempty (A i)]

theorem Web.slice (h : G.Web T D L X) (H : G.Obstruction T η)
    (hb : G.Uses T D L s B) (hx : ¬G.Alone D s (X s B) i)
    (hp : G.Capped T D L X η p) (hy : G.Capped T D L X η y)
    (hc : G.Critical T C s p) (he : y i = p i) (hn : y ≠ p) :
    G.W T C s p < G.W T C s y := by
  have hd := Constrained.derivative hc (hp.box s hb.1) (toward (hy.box s hb.1))
  have hh : ∀ r ∈ Ioo (0:ℝ) 1, ¬Ceiling (G.W T C s) (p+r • (y-p)) (y-p) := by
    intro r hr hl
    have hk := hp.segment hy (Ioo_subset_Icc_self hr)
    have hu : G.UpperLine T C D s (p+r • (y-p)) (y-p) :=
      ⟨H,h.live,hb.1,hk.box,h.agrees H C hk.box hk.cap,sub_ne_zero.mpr hn,hl⟩
    exact hx (hu.alone (h.stays _ _ hb) (hk.cap _ _ hb) (sub_eq_zero.mpr he))
  simpa only [add_sub_cancel] using chord_rise (H.regular C s) hd hh

theorem Web.above (h : G.Web T D L X) (H : G.Obstruction T η)
    (hb : G.Uses T D L s B) (hx : ¬G.Alone D s (X s B) i)
    (hu : G.Basin T C s a U) (he : G.W T C s p = a)
    (hk : ∀ y ∈ closure U, G.Capped T D L X η y) (hc : G.Critical T C s p)
    (hr : RayIn U p d) (hd : 0 < d i) : ∀ y ∈ closure U, p i ≤ y i := by
  apply above_slice hu.conn hr hd
  intro y hy hh
  have hl := (hu.sub hy).2.trans_eq he.symm
  exact hl.not_le (h.slice H hb hx (hk _ hr.limit) (hk _ (subset_closure hy)) hc hh
    (fun e => hl.ne (congrArg (G.W T C s) e))).le

end Game
end SG
end
end

/-! ## GameTheory.Levels.Finite -/
section
/-! The finite set of stationary levels used for induction. The grid
allows a different state's floor on each fixed coordinate. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG

theorem finite_isolated {X : Type} [TopologicalSpace X] {K : Set X} (h : IsCompact K)
    (hi : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ K → y = x) : K.Finite := by
  obtain ⟨A,_,ha⟩ := h.elim_nhds_subcover (fun x => {y | y ∈ K → y = x}) hi
  apply A.finite_toSet.subset
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (ha hx)
  exact (show x = y from he hx).symm ▸ hy

namespace Tilt
variable {I : Type} [Fintype I] [DecidableEq I] {f : (I → ℝ) → ℝ}
  {J : Set I} {c : I → ℝ} {K : Set (I → ℝ)}

theorem Good.finite (h : Good f J c) (hf : ContDiff ℝ 2 f) (hk : IsCompact K) :
    (K ∩ {x | Fixed J c x} ∩ {x | Stationary f J x}).Finite := by
  have hc : IsClosed {x | Fixed J c x} := by
    simp only [Fixed,setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have hs : IsClosed {x | Stationary f J x} := by
    simp only [Stationary,setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (grad_reg hf i).continuous continuous_const
  apply finite_isolated ((hk.inter_right hc).inter_right hs)
  exact fun _ hx => (h.isolated _ hx.1.2 hx.2).mono fun _ hy he => hy he.1.2 he.2

end Tilt
namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T : Set S} {s t : S}
  {η a : ℝ} {C : Smoothing I η} {x y : I → ℝ} {U V : Set (I → ℝ)}

def Special (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (x : I → ℝ) :=
  ∃ J, G.OnGrid η J x ∧ Tilt.Stationary (G.W T C s) J x

def stops (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) :=
  G.innerBox s η ∩ {x | G.Special T C s x}

def levels (G : Game S A) (T : Set S) (C : Smoothing I η) :=
  ⋃ s, G.W T C s '' (G.stops T C s)

theorem Special.level (hx : G.Special T C s x) (hm : x ∈ G.innerBox s η)
    (he : G.W T C s x = a) : a ∈ G.levels T C :=
  mem_iUnion.mpr ⟨s,x,⟨hm,hx⟩,he⟩

theorem Critical.special (hc : G.Critical T C s x) (hx : x ∈ G.innerBox s η) :
    G.Special T C s x := ⟨_,inner_grid hx,Constrained.stationary hc⟩

theorem Scene.unique (h : G.Scene T C) (hx : G.Special T C s x) (hy : G.Special T C t y)
    (he : G.W T C s x = G.W T C t y) : x = y := by
  obtain ⟨_,hx,hx'⟩ := hx
  obtain ⟨_,hy,hy'⟩ := hy
  exact h.generic.distinct hx hy hx' hy' he

variable [∀ i, Nonempty (A i)]
theorem Scene.finite (h : G.Scene T C) (s : S) : (G.stops T C s).Finite := by
  have hh (J : Set I) (b : I → Option S) := (Tilt.Generic.good h.generic s J b).finite
    (h.regular s) (show IsCompact (G.innerBox s η) from isCompact_Icc)
  apply (Set.finite_iUnion fun J => Set.finite_iUnion (hh J)).subset
  rintro x ⟨hx,J,hg,hs⟩
  obtain ⟨b,hb⟩ := hg.exists
  exact mem_iUnion.mpr ⟨J,mem_iUnion.mpr ⟨b,⟨hx,hb⟩,hs⟩⟩

theorem Scene.levels (h : G.Scene T C) : (G.levels T C).Finite :=
  Set.finite_iUnion fun s => (h.finite s).image _

theorem Scene.meeting (h : G.Scene T C) (hm : G.Meets T C s a U V x) : G.Special T C s x :=
  Critical.special (hm.critical (h.regular s)) (hm.left.box hm.here)

theorem Scene.at_min (h : G.Scene T C) (hu : G.Basin T C s a U) (hx : x ∈ U)
    (hm : ∀ y ∈ U, G.W T C s x ≤ G.W T C s y) : G.Special T C s x := by
  have hl : G.LocalMin T C s x := (hu.near hx).mono fun _ hy hh => hm _ (hy hh)
  exact (hl.critical h.obs (hu.sub hx).1).special (hu.sub hx).1

end Game
end SG
end
end

/-! ## GameTheory.Levels.Isolate -/
section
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
end
end

/-! ## GameTheory.Levels.Spread -/
section
/-! Compactness and relative separation keep the growing component
in any prescribed neighborhood of its closed starting piece. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG

theorem eventually_on {Z X : Type} [MetricSpace X] {K : Set X} (hk : IsCompact K)
    {l : Filter Z} {P : Z → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) : ∀ᶠ z in l, ∀ x ∈ K, P z x := by
  have hh : {z : Z × X | P z.1 z.2} ∈ l ×ˢ 𝓝ˢ K :=
    hk.mem_prod_nhdsSet_of_forall h
  obtain ⟨U,hu,A,ha,he⟩ := mem_prod_iff.mp hh
  exact Eventually.mono hu fun z hz x hx => he (a := (z,x)) ⟨hz,subset_of_mem_nhdsSet ha hx⟩

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T : Set S} {s : S}
  {η a b : ℝ} {C : Smoothing I η} {x : I → ℝ} {K : Set (I → ℝ)}

theorem Island.part (h : G.Island T C s a K) :
    Part (fun y => y ∈ G.innerBox s η ∧ G.W T C s y ≤ a) (· ∈ K) := by
  intro y _
  by_cases he : y ∈ K
  · exact (h.near y he).mono fun _ hy hh => iff_of_true (hy hh.1 hh.2) he
  filter_upwards [h.compact.isClosed.isOpen_compl.mem_nhds he] with z hz
  exact fun _ => iff_of_false hz he

variable [∀ i, Nonempty (A i)]

theorem Island.larger (h : G.Island T C s a K) (hs : G.Scene T C)
    (hx : x ∈ K) (hb : a < b) :
    G.Basin T C s b (G.basin T C s b x) ∧ K ⊆ G.basin T C s b x := by
  have he : K ⊆ G.below T C s b :=
    fun y hy => ⟨h.box hy,(h.bound y hy).trans_lt hb⟩
  have hu := hs.basin (he hx)
  exact ⟨hu,hu.absorb h.conn he (well_self (he hx)) hx⟩

theorem Island.spread (h : G.Island T C s a K) (hs : G.Scene T C)
    (hx : x ∈ K) {P : (I → ℝ) → Prop} (hp : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, P z) :
    ∀ᶠ b in 𝓝[>] a, ∀ y ∈ closure (G.basin T C s b x),
      P y ∧ (G.W T C s y ≤ a → y ∈ K) := by
  let B := G.innerBox s η
  let f := G.W T C s
  have hc : Continuous f := (hs.regular s).continuous
  have hk : IsCompact B := isCompact_Icc
  obtain ⟨w,hw⟩ := h.part.exists_codes (hk.isClosed.inter (isClosed_le hc continuous_const))
  have hf : ∀ᶠ b in 𝓝 a, ∀ y ∈ B, f y ≤ b →
      (∀ᶠ z in 𝓝 y, w z = w y) ∧ (w y = 1 → P y) := by
    apply eventually_on hk
    intro y hy
    by_cases he : f y ≤ a
    · have hm := hw y ⟨hy,he⟩
      have hq : ∀ᶠ z in 𝓝 y, w z = 1 → P z := by
        by_cases hy' : y ∈ K
        · exact (hp y hy').mono fun _ hh _ => hh
        filter_upwards [hm] with z hz
        simp [hz,tag,hy']
      filter_upwards [tendsto_snd.eventually hm,tendsto_snd.eventually hq,
        tendsto_snd.eventually (eventually_eventually_nhds.mpr hm)] with z hz hz' h'
      exact fun _ => ⟨h'.mono fun _ hh => hh.trans hz.symm,hz'⟩
    rw [← nhds_prod_eq]
    have ho : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (a,y), z.1 < f z.2 :=
      (isOpen_lt continuous_fst (hc.comp continuous_snd)).mem_nhds (lt_of_not_ge he)
    exact ho.mono fun _ h' hq => (h'.not_le hq).elim
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with b hb hb'
  obtain ⟨hu,ht⟩ := h.larger hs hx hb'
  have hl : Part (fun y => y ∈ B ∧ f y ≤ b) (fun y => w y = 1) := by
    intro y hy
    exact (hb _ hy.1 hy.2).1.mono fun _ hh _ => by simp only [hh]
  have hx' : w x = 1 := by simpa [tag,hx] using (hw _ ⟨h.box hx,h.bound _ hx⟩).self_of_nhds
  intro y hy
  have he := hl.connected hu.conn.closure (fun _ hh => ⟨hu.box hh,hu.bound _ hh⟩)
    (subset_closure (ht hx)) hy hx'
  refine ⟨(hb _ (hu.box hy) (hu.bound _ hy)).2 he,fun hm => ?_⟩
  have h' := (hw _ ⟨hu.box hy,hm⟩).self_of_nhds
  by_cases hy' : y ∈ K
  · exact hy'
  simp [tag,hy',he] at h'

end Game
end SG
end
end

/-! ## GameTheory.Levels.Grow -/
section
/-! The common component immediately above a level. The property P
can encode any finite family of strict inequalities on the old piece. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s t : S}
  {η a b : ℝ} {C : Smoothing I η} {x : I → ℝ} {K U : Set (I → ℝ)}

structure Patch (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (a : ℝ)
    (K : Set (I → ℝ)) : Prop where
  island : ∀ s ∈ D, G.Island T C s a K
  aligned : ∀ x ∈ K, G.Aligned D η x
  agree : ∀ x ∈ K, G.Agrees T C D x

structure Grows (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (a b : ℝ) (K U : Set (I → ℝ)) : Prop where
  lt : a < b
  sub : K ⊆ U
  basin : ∀ s ∈ D, G.Basin T C s b U
  aligned : ∀ x ∈ closure U, G.Aligned D η x
  old : ∀ s ∈ D, ∀ x ∈ closure U, G.W T C s x ≤ a → x ∈ K

theorem Patch.sub (h : G.Patch T C D a K) (he : E ⊆ D) : G.Patch T C E a K :=
  ⟨fun _ hs => h.island _ (he hs),fun _ hx => (h.aligned _ hx).sub he,
    fun _ hx _ hs _ ht => h.agree _ hx _ (he hs) _ (he ht)⟩

theorem Patch.box (h : G.Patch T C D a K) (hx : x ∈ K) : G.InAll D η x :=
  fun _ hs => (h.island _ hs).box hx

theorem Aligned.near (ha : G.Aligned D η x) : ∀ᶠ y in 𝓝 x, G.Aligned D η y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ s i, G.Floor η s y i → G.Floor η s x i := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro i
    by_cases hi : G.Floor η s x i
    · exact Eventually.of_forall fun _ _ => hi
    filter_upwards [(isClosed_eq (continuous_apply i)
      (continuous_const : Continuous (fun _ : I → ℝ => G.low s η i))).isOpen_compl.mem_nhds hi] with y hy
    exact fun hf => (hy hf).elim
  exact he.mono fun _ hh _ hs _ hi => ha _ hs _ (hh _ _ hi)

theorem Patch.near (h : G.Patch T C D a K) (hx : x ∈ K) (hs : s ∈ D) :
    ∀ᶠ y in 𝓝 x, G.Aligned D η y ∧
      ∀ t ∈ D, y ∈ G.innerBox s η → y ∈ G.innerBox t η ∧ G.W T C t y = G.W T C s y := by
  apply ((h.aligned x hx).near).and
  apply eventually_all.mpr
  intro t
  by_cases ht : t ∈ D
  · filter_upwards [(h.aligned _ hx).one (h.box hx) hs ht,h.agree x hx t ht s hs] with y hy he
    exact fun _ hm => ⟨hy hm,he⟩
  exact Eventually.of_forall fun _ h' => (ht h').elim

variable [∀ i, Nonempty (A i)]

theorem Patch.grow (h : G.Patch T C D a K) (hd : D.Nonempty)
    (H : G.Scene T C) (hx : x ∈ K) {P : (I → ℝ) → Prop}
    (hp : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, P z) :
    ∀ᶠ b in 𝓝[>] a, ∃ U, G.Grows T C D a b K U ∧ ∀ y ∈ closure U, P y := by
  let Q := fun s y => P y ∧ G.Aligned D η y ∧
    ∀ t ∈ D, y ∈ G.innerBox s η → y ∈ G.innerBox t η ∧ G.W T C t y = G.W T C s y
  have hh : ∀ᶠ b in 𝓝[>] a, ∀ s ∈ D, ∀ y ∈ closure (G.basin T C s b x),
      Q s y ∧ (G.W T C s y ≤ a → y ∈ K) := by
    apply (Set.toFinite D).eventually_all.mpr
    intro s hs
    exact (h.island s hs).spread H hx (P:=Q s) fun y hy => (hp y hy).and (h.near hy hs)
  filter_upwards [hh,self_mem_nhdsWithin] with b hb he
  have hu (s) (hs : s ∈ D) := (h.island s hs).larger H hx (b:=b) he
  have hm (s) (hs : s ∈ D) (t) (ht : t ∈ D) :
      G.basin T C s b x ⊆ G.basin T C t b x := by
    have h₁ := hu s hs
    have h₂ := hu t ht
    apply h₂.1.absorb h₁.1.conn _ (h₂.2 hx) (h₁.2 hx)
    intro y hy
    obtain ⟨hy',hf⟩ := h₁.1.sub hy
    have hv := (hb s hs y (subset_closure hy)).1.2.2 _ ht hy'
    exact ⟨hv.1,hv.2.trans_lt hf⟩
  obtain ⟨s,hs⟩ := hd
  have ht (t) (ht : t ∈ D) : G.basin T C s b x = G.basin T C t b x :=
    Subset.antisymm (hm _ hs _ ht) (hm _ ht _ hs)
  refine ⟨G.basin T C s b x,⟨he,(hu s hs).2,?_,fun _ hy => (hb s hs _ hy).1.2.1,?_⟩,
    fun _ hy => (hb s hs _ hy).1.1⟩
  · intro t ht'
    rw [ht _ ht']; exact (hu _ ht').1
  intro t ht'
  rw [ht _ ht']
  exact fun _ hy => (hb t ht' _ hy).2

end SG.Game
end
end

/-! ## GameTheory.Frontier.Floor -/
section
/-! First contact with a floor. Since the open component is shared,
one can test a coordinate in a box attaining its maximal floor. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {x v l u : I → ℝ} {a : ℝ}
  {U : Set (I → ℝ)} {f : (I → ℝ) → ℝ} {i : I}

theorem Well.descend_axis (h : Well (Icc l u) f a U) (hf : ContDiff ℝ 2 f)
    (hx : x ∈ closure U) (hi : x i = l i) (hg : 0 < grad f x i) :
    ∃ y ∈ U, y i = l i := by
  let R := fun y : I → ℝ => y i - l i
  let v := -axis i
  have hv : fderiv ℝ f x v < 0 := by rw [show v = -axis i from rfl,map_neg]; exact neg_neg_of_pos hg
  have he : Continuous (fun z : ℝ × (I → ℝ) => z.2 + z.1 • v) := by fun_prop
  have hh : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), fderiv ℝ f (z.2+z.1 • v) v < 0 :=
    ((directional hf v).continuous.comp he).continuousAt.eventually
      (gt_mem_nhds (by simpa only [comp_apply,zero_smul,add_zero] using hv))
  have ht : Tendsto (fun y => (R y,y)) (𝓝 x) (𝓝 (0,x)) := by
    have hc : Continuous (fun y => (R y,y)) := by unfold R; fun_prop
    simpa only [ContinuousAt,R,hi,sub_self] using hc.continuousAt (x:=x)
  obtain ⟨y,hy,hd⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (ht.eventually (small_interval (P:=fun r y => fderiv ℝ f (y+r • v) v < 0) hh))).exists
  have hb := h.sub hy
  have hr : 0 ≤ R y := sub_nonneg.mpr (hb.1.1 i)
  have hs (t) (ht : t ∈ Icc 0 (R y)) : y+t • v ∈ sublevel (Icc l u) f a := by
    refine ⟨?_,?_⟩
    · constructor
      · intro j
        by_cases hj : j = i
        · subst j
          have hl : t ≤ y i - l i := ht.2
          simp only [v,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,axis_self,smul_eq_mul]
          linarith
        simpa [v,axis_apply,hj] using hb.1.1 j
      intro j
      by_cases hj : j = i
      · subst j
        simp only [v,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,axis_self,smul_eq_mul]
        linarith [hb.1.2 i,ht.1]
      simpa [v,axis_apply,hj] using hb.1.2 j
    rcases ht.1.eq_or_lt with hz|hz
    · simpa only [← hz,zero_smul,add_zero] using hb.2
    exact (line_fall hf hz (fun r h' => hd r ⟨h'.1,h'.2.trans_le ht.2⟩)).trans hb.2
  refine ⟨y+R y • v,h.contains hy ?_,by simp [R,v]⟩
  refine ⟨Path.ofLine (f:=fun t => y + (t * R y) • v) (by fun_prop) (by simp) (by simp),?_⟩
  exact fun t => hs _ ⟨mul_nonneg t.property.1 hr,mul_le_of_le_one_left hr t.property.2⟩

namespace Game
variable {S : Type} {A : I → Type} [∀ j, Fintype (A j)] [Fintype S]
  {G : Game S A} {T : Set S} {s : S} {η : ℝ} {C : Smoothing I η} {K : Set (I → ℝ)}

def Touched (G : Game S A) (η : ℝ) (s : S) (K : Set (I → ℝ)) (i : I) :=
  ∃ y ∈ K, G.Floor η s y i

structure First (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (a : ℝ)
    (U : Set (I → ℝ)) (x : I → ℝ) (i : I) : Prop where
  basin : G.Basin T C s a U
  here : x ∈ closure U
  floor : G.Floor η s x i
  fresh : ¬ G.Touched η s U i

theorem Touched.mono (h : G.Touched η s K i) (hk : K ⊆ U) : G.Touched η s U i :=
  let ⟨y,hy,he⟩ := h
  ⟨y,hk hy,he⟩

theorem First.level (h : G.First T C s a U x i) : G.W T C s x = a :=
  h.basin.boundary h.here (fun hx => h.fresh ⟨_,hx,h.floor⟩)

theorem Floor.below [∀ i, Nonempty (A i)] (h : G.Floor η s x i) (H : G.Obstruction T η) : x i < 7/8 := by
  unfold Floor at h
  linarith [H.pos,(H.bounded.level s i).2]

end Game
end SG
end
end

/-! ## GameTheory.Frontier.First -/
section
/-! Signs and uniqueness of a first floor contact, including exclusion
of a simultaneous meeting at a different retained state. -/
noncomputable section
open Set Filter Topology Function Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {T : Set S} {s t : S} {i j : I}
  {η a : ℝ} {C : Smoothing I η} {x y v : I → ℝ} {U V : Set (I → ℝ)}

namespace First
variable (h : G.First T C s a U x i) (H : G.Scene T C)
include h H

theorem nonnegative (hv : Inward (G.low s η) (fun _ => 7/8) x v) (hi : v i = 0) :
    0 ≤ fderiv ℝ (G.W T C s) x v := by
  by_contra! hd
  obtain ⟨r,hr⟩ := (h.basin.enters h.here (H.regular s) hv hd).exists
  exact h.fresh ⟨_,hr,by simpa only [Floor,Pi.add_apply,Pi.smul_apply,hi,smul_zero,add_zero]
    using h.floor⟩

theorem plus (hj : j ≠ i) (hu : x j < 7/8) : 0 ≤ grad (G.W T C s) x j :=
  h.nonnegative H (axis_in (h.basin.box h.here) hu) (by simp [axis_apply,Ne.symm hj])

theorem minus (hj : j ≠ i) (hl : G.low s η j < x j) : grad (G.W T C s) x j ≤ 0 := by
  have hh := h.nonnegative H (neg_axis_in (h.basin.box h.here) hl)
    (by simp [axis_apply,Ne.symm hj])
  simpa only [map_neg,neg_nonneg,grad] using hh

theorem stationary : Tilt.Stationary (G.W T C s) (G.face s η x) x := by
  intro j hj
  have hn : j ≠ i := by rintro rfl; exact (h.floor.symm).not_lt hj.1
  exact le_antisymm (h.minus H hn hj.1) (h.plus H hn hj.2)

theorem special : G.Special T C s x := ⟨_,inner_grid (h.basin.box h.here),h.stationary H⟩

theorem negative : grad (G.W T C s) x i < 0 := by
  have he := H.generic.transverse (inner_grid (h.basin.box h.here)) (h.stationary H) i
    (fun hi => h.floor.symm.not_lt hi.1)
  refine lt_of_not_ge (fun hn => ?_)
  exact h.fresh (h.basin.descend_axis (H.regular s) h.here h.floor (hn.lt_of_ne (Ne.symm he)))

theorem moves (hd : fderiv ℝ (G.W T C s) x v < 0)
    (hl : ∀ j, j ≠ i → G.Floor η s x j → 0 ≤ v j)
    (hu : ∀ j, x j = 7/8 → v j ≤ 0) : 0 < v i := by
  let w := v - (v i) • axis i
  have hi : w i = 0 := by simp [w]
  have he (j) (hj : j ≠ i) : w j = v j := by simp [w,axis_apply,hj]
  have hw : Inward (G.low s η) (fun _ => 7/8) x w := by
    constructor
    · intro j hj
      by_cases hn : j = i
      · subst j; exact hi.ge
      rw [he j hn]; exact hl _ hn hj
    intro j hj
    by_cases hn : j = i
    · subst j; exact hi.le
    rw [he j hn]; exact hu _ hj
  have ha := h.nonnegative H hw hi
  unfold w at ha
  rw [map_sub,map_smul,smul_eq_mul] at ha
  by_contra! hn
  exact hd.not_le ((mul_nonneg_of_nonpos_of_nonpos hn (h.negative H).le).trans (sub_nonneg.mp ha))

theorem unique (h' : G.First T C t a V y j)
    (he : G.W T C s =ᶠ[𝓝 x] G.W T C t) : x = y ∧ i = j := by
  have hh := H.unique (h.special H) (h'.special H) (h.level.trans h'.level.symm)
  subst y
  refine ⟨rfl,?_⟩
  by_contra hn
  have hd := h'.plus H hn (h.floor.below H.obs)
  rw [grad,← he.fderiv_eq] at hd
  exact (h.negative H).not_le hd

theorem excludes (hm : G.Special T C t y) (hl : G.W T C t y = a)
    (hc : G.Critical T C t y) (he : G.W T C s =ᶠ[𝓝 x] G.W T C t) : False := by
  have hh := H.unique (h.special H) hm (h.level.trans hl.symm)
  subst y
  have hd := hc.plus i (h.floor.below H.obs)
  rw [grad,← he.fderiv_eq] at hd
  exact (h.negative H).not_le hd

end First
end SG.Game
end
end

/-! ## GameTheory.Frontier.Compare -/
section
/-! Price comparisons without conditioning on departure. Changes in
the internal promise have slope equal to minus the departure rate. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i j : I} {b : A i}
  {η a : ℝ} {C : Smoothing I η} {p v : I → ℝ} {x : Profile A} {z w : S → I → ℝ}

theorem change_sub (G : Game S A) (D : Set S) (s : S) (v p : I → ℝ) (z : S → I → ℝ)
    (x : Profile A) (i : I) : G.change D s v z x i - G.change D s p z x i =
      G.leave D s x * (p i - v i) := by
  by_cases hh : G.Stays D s x
  · simp [hh.zero,leave_zero.mpr hh]
  have he := Law.depart (leave_pos.mpr hh)
  rw [depart_change he,depart_change he,leave]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

theorem change_same (G : Game S A) (D : Set S) (s : S) (z : S → I → ℝ)
    (x : Profile A) (h : v i = p i) : G.change D s v z x i = G.change D s p z x i :=
  sub_eq_zero.mp (by rw [G.change_sub,h,sub_self,mul_zero])

theorem change_le (G : Game S A) (D : Set S) (s : S) (z : S → I → ℝ)
    (x : Profile A) (h : p i ≤ v i) : G.change D s v z x i ≤ G.change D s p z x i :=
  sub_nonpos.mp (by rw [G.change_sub]
                    exact mul_nonpos_of_nonneg_of_nonpos (G.leave_unit _ _ _).1 (sub_nonpos.mpr h))

theorem change_lt (h : ¬ G.Stays D s x) (z : S → I → ℝ)
    (hi : p i < v i) : G.change D s v z x i < G.change D s p z x i :=
  sub_neg.mp (by rw [G.change_sub]; exact mul_neg_of_pos_of_neg (leave_pos.mpr h) (sub_neg.mpr hi))

theorem change_coord (hz : ∀ t ∉ D, z t i = w t i) (G : Game S A) (s : S)
    (p : I → ℝ) (x : Profile A) : G.change D s p z x i = G.change D s p w x i := by
  apply congrArg (· - p i)
  apply Law.cong
  intro t _
  by_cases ht : t ∈ D
  · rw [fill_in ht,fill_in ht]
  rw [fill_out ht,fill_out ht,hz t ht]

theorem change_continuous (G : Game S A) (D : Set S) (s : S)
    (z : S → I → ℝ) (x : Profile A) (i : I) : Continuous (fun v => G.change D s v z x i) :=
  continuous_iff_continuousAt.mpr fun v => tendsto_pi_nhds.mp
    (G.change_limit D s (tendsto_id : Tendsto id (𝓝 v) (𝓝 v)) tendsto_const_nhds
      tendsto_const_nhds) i

theorem Guard.rival (hg : G.Guard s x j) (hi : i ≠ j)
    (hf : G.Floor η s p j) (hv : G.InAll D η p)
    (hz : G.Prices T η z) (hη : 0 ≤ η) (b : A i) :
    0 ≤ G.change D s p z (force x i b) j :=
  (hg.2.2 i hi b).trans (hf.weak hv hz hη _)

theorem Guard.own (hg : G.Guard s x j) (hf : G.Floor η s p j) (hv : G.InAll D η p)
    (hz : G.Prices T η z) (hη : 0 ≤ η)
    (he : G.change D s p z (force x i b) i = 0) : 0 ≤ G.change D s p z (force x i b) j := by
  by_cases hj : i = j
  · subst j; exact he.ge
  exact hg.rival hj hf hv hz hη b

theorem mono_price (H : G.Obstruction T η) (hd : D ⊆ Tᶜ) (hv : G.InAll D η p)
    (hz : G.Prices T η z) (hi : p j = 7/8) (x : Profile A) [∀ i, Nonempty (A i)] :
    G.change D s p z x j ≤ 0 :=
  sub_nonpos.mpr (((G.trans s x).upper fun t => (hz.fill hd hv).upper H t j).trans_eq hi.symm)

theorem binding_exit (hx : G.Stays D s x) (hb : ¬G.Stays D s (force x i b))
    (he : G.change D s p z (force x i b) i = 0) :
    ∃ a, G.Exit D s x {i} a ∧ G.Matches s x {i} a (fill D p z) p ∧
      replaceAt x a {i} = force x i b := by
  obtain ⟨c,_⟩ := (joint x).exists_pos
  have ha : update c i b i = b := update_self _ _ _
  refine ⟨_,unilateral hx (Law.depart (leave_pos.mpr hb)) _ ha,?_,by rw [replace_single,ha]⟩
  intro j hj
  obtain rfl := Finset.mem_singleton.mp hj
  rw [ha]
  exact sub_eq_zero.mp he

end SG.Game
end
end

/-! ## GameTheory.Frontier.Strict -/
section
/-! No previously strict unilateral inequality becomes weak on taking
closure at the end of an interval with fixed data. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i j : I} {b : A i}
  {η a : ℝ} {C : Smoothing I η} {p : I → ℝ} {x : Profile A} {z : S → I → ℝ}
  {U : Set (I → ℝ)}

structure Front (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (a : ℝ) (U : Set (I → ℝ)) : Prop where
  scene : G.Scene T C
  live : D ⊆ Tᶜ
  mem : s ∈ D
  basin : G.Basin T C s a U
  box : ∀ p ∈ closure U, G.InAll D η p
  equal : ∀ p ∈ closure U, ∀ t ∈ D, G.W T C t p = G.W T C s p

def Cheaper (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (a : ℝ) (z : S → I → ℝ) := ∀ t ∉ T, t ∉ D → G.W T C t (z t) < a

namespace Front
variable (h : G.Front T C D s a U)
include h

theorem site (hp : p ∈ closure U) (he : G.W T C s p = a)
    (hz : G.Prices T η z) (hc : G.Cheaper T C D a z) :
    G.Site T C D s p z :=
  ⟨h.scene.obs,h.live,h.mem,h.box p hp,hz,h.equal p hp,
    fun t ht hd => (hc t ht hd).trans_eq he.symm⟩

variable [∀ i, Nonempty (A i)]

theorem enters (hp : p ∈ closure U) (hz : G.Prices T η z)
    (hg : ∀ j, G.Touched η s U j → G.Guard s x j)
    (he : G.change D s p z (force x i b) i = 0)
    (hd : fderiv ℝ (G.W T C s) p (G.change D s p z (force x i b)) < 0) :
    ∃ y ∈ U, y i = p i := by
  let v := G.change D s p z (force x i b)
  have hh (j) (hj : G.Floor η s p j) (ht : G.Touched η s U j) : 0 ≤ v j :=
    (hg _ ht).own hj (h.box p hp) hz h.scene.obs.pos.le he
  have hu (j) (hj : p j = 7/8) : v j ≤ 0 :=
    mono_price h.scene.obs h.live (h.box p hp) hz hj _
  have hv : Inward (G.low s η) (fun _ => 7/8) p v := by
    refine ⟨?_,hu⟩
    intro j hj
    by_cases ht : G.Touched η s U j
    · exact hh _ hj ht
    have hf : G.First T C s a U p j := ⟨h.basin,hp,hj,ht⟩
    refine (hf.moves h.scene hd ?_ hu).le
    intro k hk hk'
    exact hh k hk' (by_contra fun hn =>
      hk (hf.unique h.scene ⟨h.basin,hp,hk',hn⟩ EventuallyEq.rfl).2.symm)
  obtain ⟨r,hr⟩ := (h.basin.enters hp (h.scene.regular s) hv hd).exists
  exact ⟨_,hr,by simp [v,he]⟩

theorem strict (hx : G.Stays D s x) (hz : G.Prices T η z) (hc : G.Cheaper T C D a z)
    (hg : ∀ j, G.Touched η s U j → G.Guard s x j)
    (hb : ¬G.Stays D s (force x i b))
    (hl : ∀ p ∈ U, G.change D s p z (force x i b) i < 0)
    (hp : p ∈ closure U) (ht : G.Cap s η p x) : G.change D s p z (force x i b) i < 0 := by
  have hw : U ⊆ {p | G.change D s p z (force x i b) i ≤ 0} := fun _ hu => (hl _ hu).le
  have hh := closure_minimal hw
    (isClosed_le (G.change_continuous D s z (force x i b) i) continuous_const) hp
  refine (show G.change D s p z (force x i b) i ≤ 0 from hh).lt_of_ne (fun he => ?_)
  have ha := h.basin.boundary hp (fun hu => (hl p hu).ne he)
  obtain ⟨c,ec,hm,hc'⟩ := binding_exit hx hb he
  have hd := (h.site hp ha hz hc).descent ht ec hm
  rw [hc'] at hd
  obtain ⟨y,hy,hy'⟩ := h.enters hp hz hg he hd
  exact (hl y hy).ne ((G.change_same D s z (force x i b) hy').trans he)

theorem critical_strict (hp : p ∈ closure U) (ha : G.W T C s p = a)
    (hm : G.Critical T C s p) (hx : G.Stays D s x) (ht : G.Cap s η p x)
    (hz : G.Prices T η z) (hc : G.Cheaper T C D a z)
    (hg : ∀ j, G.Floor η s p j → G.Guard s x j)
    (hb : ¬G.Stays D s (force x i b)) (hl : G.change D s p z (force x i b) i ≤ 0) :
    G.change D s p z (force x i b) i < 0 := by
  refine hl.lt_of_ne (fun he => ?_)
  obtain ⟨c,ec,hm',he'⟩ := binding_exit hx hb he
  obtain ⟨j,hj,hg'⟩ := (h.site hp ha hz hc).loss hm ht ec hm'
  rw [he'] at hg'
  exact hg'.not_le ((hg j hj).own hj (h.box _ hp) hz h.scene.obs.pos.le he)

end Front
end SG.Game
end
end

/-! ## GameTheory.Frontier.Face -/
section
/-! For a player whose floor has not been reached, an exit inequality
on the open component is strict. At a reached floor, test a binding
inequality at a point of minimum cost on that floor. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {x l u : I → ℝ}
  {f : (I → ℝ) → ℝ} {U : Set (I → ℝ)} {a : ℝ}

theorem Well.lower_coordinate (h : Well (Icc l u) f a U) (hx : x ∈ U) (hi : l i < x i) :
    ∃ y ∈ U, y i < x i := by
  have he : Tendsto (fun r : ℝ => (r,x)) (𝓝[>] 0) (𝓝 (0,x)) :=
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  obtain ⟨r,⟨hr,hr'⟩,hr₀⟩ := (((he.eventually ((neg_axis_in (h.sub hx).1 hi).near
    (h.sub hx).1)).and ((line_tendsto x (-axis i)).eventually (h.near hx))).and
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  exact ⟨_,hr' (hr (h.sub hx).1 hr₀),by simpa using
    (mul_neg_of_pos_of_neg (show 0 < r from hr₀) (by norm_num : (-1:ℝ) < 0))⟩

namespace Game
variable {S : Type} {A : I → Type} [∀ j, Fintype (A j)] [Fintype S] [∀ j, Nonempty (A j)]
  {G : Game S A} {T D : Set S} {s t : S} {η : ℝ} {C : Smoothing I η}
  {p : I → ℝ} {r : Profile A} {b : A i} {z : S → I → ℝ}

omit [∀ j, Nonempty (A j)] in
theorem Touched.minimum (h : G.Touched η s U i) (hu : G.Basin T C s a U) :
    ∃ p ∈ U, G.Floor η s p i ∧
      ∀ y ∈ closure U, G.Floor η s y i → G.W T C s p ≤ G.W T C s y := by
  obtain ⟨x,hx,hi⟩ := h
  have hc : IsClosed {p | G.Floor η s p i} :=
    isClosed_eq (continuous_apply i) (continuous_const (y:=G.low s η i))
  obtain ⟨y,⟨hy,he⟩,hh⟩ := (hu.close.inter_right hc).exists_isMinOn
    ⟨x,subset_closure hx,hi⟩ hu.cont.continuousOn
  exact ⟨y,hu.lower hy ((hh ⟨subset_closure hx,hi⟩).trans_lt (hu.sub hx).2),he,
    fun _ hp hf => hh ⟨hp,hf⟩⟩

theorem Front.high (h : G.Front T C D s a U) (hn : ¬G.Touched η s U i)
    (hr : G.Stays D s r) (hz : G.Prices T η z) (hc : G.Cheaper T C D a z)
    (hg : ∀ j, G.Touched η s U j → G.Guard s r j)
    (hb : ¬G.Stays D s (force r i b))
    (hl : ∀ p ∈ U, G.change D s p z (force r i b) i ≤ 0)
    (hp : p ∈ closure U) (ht : G.Cap s η p r) : G.change D s p z (force r i b) i < 0 := by
  apply h.strict hr hz hc hg hb _ hp ht
  intro v hv
  obtain ⟨w,hw,hw'⟩ := h.basin.lower_coordinate hv
    (((h.basin.sub hv).1.1 i).lt_of_ne fun he => hn ⟨v,hv,he.symm⟩)
  exact (change_lt hb z hw').trans_le (hl w hw)

theorem Front.rigid (h : G.Front T C D s a U) (hp : p ∈ U) (hi : G.Floor η s p i)
    (hm : ∀ y ∈ closure U, G.Floor η s y i → G.W T C s p ≤ G.W T C s y)
    (hr : G.Stays D s r) (ht : G.Cap s η p r) (hz : G.Prices T η z)
    (hc : ∀ t ∉ T, t ∉ D → G.W T C t (z t) ≤ G.W T C s p)
    (hg : ∀ j, G.Touched η s U j → G.Guard s r j)
    (hb : ¬G.Stays D s (force r i b)) (he : G.change D s p z (force r i b) i = 0)
    (ho : t ∉ D) (ht' : 0 < (G.trans s (force r i b)).val t) :
    t ∉ T ∧ z t = p ∧ G.W T C t (z t) = G.W T C s p := by
  have hp' := subset_closure hp
  have H := h.scene.obs
  have hn : 0 ≤ fderiv ℝ (G.W T C s) p (G.change D s p z (force r i b)) := by
    have hv : Inward (G.low s η) (fun _ => 7/8) p (G.change D s p z (force r i b)) :=
      ⟨fun j hj => (hg j ⟨p,hp,hj⟩).own hj (h.box p hp') hz H.pos.le he,
        fun _ hj => mono_price H h.live (h.box p hp') hz hj _⟩
    by_contra! hd
    apply hd.not_le
    apply direction_min ((h.scene.regular s).differentiable (by norm_num) p)
    filter_upwards [h.basin.enters hp' (h.scene.regular s) hv hd] with w hw
    exact hm _ (subset_closure hw) (by simp [Floor,he,show p i = _ from hi])
  obtain ⟨c,ec,hm',he'⟩ := binding_exit hr hb he
  have ha := ec.departs
  rw [he'] at ha
  have hd := ec.at_inner ec.departs H C h.live h.mem (fun _ hh => fill_in hh)
    (hz.fill h.live (h.box p hp')) (ht.test H.pos.le) hm' (h.equal p hp')
  rw [he'] at hd
  rw [depart_change ha,map_smul,smul_eq_mul] at hn
  have hw := nonneg_of_mul_nonneg_right hn ha.pos
  have hl := H.lower C (h.live h.mem) (h.box p hp' s h.mem)
  by_contra hh
  have hf := hd.strict H.pos hl (fun u hu hu' => by
    rw [fill_out (ha.out _ hu)]; exact hc u hu' (ha.out _ hu)) (fun hall => hh (by
      simpa only [fill_out ho] using hall t (ha.pull ho ht')))
  rw [Law.vector_fill ha.out] at hf
  exact hf.not_le hw

end Game
end SG
end
end

/-! ## GameTheory.Prices.Lists -/
section
/-! Price lists are indexed by the deviating player. At a reached
floor, the cost bound is imposed at every contact. It is equivalent
to the bound at the minimum-cost contact. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG

abbrev Quotes (S I : Type) := I → S → I → ℝ
def diagonal {S I : Type} (Z : Quotes S I) (t : S) (i : I) := Z i t i

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i : I} {b : A i}
  {η : ℝ} {C : Smoothing I η} {p : I → ℝ} {x : Profile A} {z : S → I → ℝ}
  {Z : Quotes S I} {K U : Set (I → ℝ)}

def FitsPrices (G : Game S A) (T : Set S) (η : ℝ) (Z : Quotes S I) :=
  ∀ i, G.Prices T η (Z i)

def Credit (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (K : Set (I → ℝ)) (i : I) (z : S → I → ℝ) :=
  ∀ p ∈ K, G.Floor η s p i → ∀ t ∉ T, t ∉ D → G.W T C t (z t) ≤ G.W T C s p

def Costed (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (K : Set (I → ℝ)) (Z : Quotes S I) :=
  ∀ i, G.Credit T C D s K i (Z i)

def BestAt (G : Game S A) (D : Set S) (s : S) (p : I → ℝ) (Z : Quotes S I) (x : Profile A) :=
  ∀ i b, G.change D s p (Z i) (force x i b) i ≤ 0

def Strict (G : Game S A) (D : Set S) (s : S) (p : I → ℝ) (z : S → I → ℝ)
    (x : Profile A) (i : I) :=
  ∀ b, ¬G.Stays D s (force x i b) → G.change D s p z (force x i b) i < 0

structure Term (G : Game S A) (D : Set S) (η : ℝ) (s : S) (K : Set (I → ℝ))
    (i : I) (z : S → I → ℝ) (x : Profile A) : Prop where
  best : ∀ p ∈ K, ∀ b, G.change D s p z (force x i b) i ≤ 0
  high : ¬G.Touched η s K i → ∀ p ∈ K, G.Strict D s p z x i
  low : G.Touched η s K i → G.Guard s x i

def Holds (G : Game S A) (D : Set S) (η : ℝ) (s : S) (K : Set (I → ℝ))
    (Z : Quotes S I) (x : Profile A) :=
  ∀ i, G.Term D η s K i (Z i) x

theorem FitsPrices.diagonal (h : G.FitsPrices T η Z) : G.Prices T η (SG.diagonal Z) :=
  ⟨fun t ht => funext fun i => congrFun ((h i).final t ht) i,
    fun t ht => ⟨fun i => ((h i).live t ht).1 i,fun i => ((h i).live t ht).2 i⟩⟩

theorem BestAt.feasible (h : G.BestAt D s p Z x) (hx : G.Stays D s x) :
    G.Feasible D s p (diagonal Z) x := by
  refine ⟨hx,fun i b => ?_⟩
  rw [change_coord (i:=i) (z:=diagonal Z) (w:=Z i) (fun _ _ => rfl)]
  exact h i b

theorem BestAt.cap (h : G.BestAt D s p Z x) (hx : G.Stays D s x)
    (hη : 0 ≤ η) (hd : D ⊆ Tᶜ) (hp : G.InAll D η p) (hz : G.FitsPrices T η Z) :
    G.Cap s η p x := (h.feasible hx).cap hη hd hp hz.diagonal

theorem Strict.best (h : G.Strict D s p z x i) (b : A i) :
    G.change D s p z (force x i b) i ≤ 0 := by
  by_cases hb : G.Stays D s (force x i b)
  · simp [hb.zero]
  exact (h b hb).le

theorem Holds.best (h : G.Holds D η s K Z x) (hp : p ∈ K) :
    G.BestAt D s p Z x := fun i => (h i).best p hp

theorem Holds.guards (h : G.Holds D η s K Z x) (i : I) (hi : G.Touched η s K i) :
    G.Guard s x i := (h i).low hi

theorem Holds.same (h : G.Holds D η s K Z x) (hk : U ⊆ K)
    (ht : ∀ i, G.Touched η s K i → G.Touched η s U i) :
    G.Holds D η s U Z x :=
  fun i => ⟨fun _ hp => (h i).best _ (hk hp),fun hn _ hp =>
    (h i).high (fun h' => hn (ht i h')) _ (hk hp),fun hi => (h i).low (hi.mono hk)⟩

theorem BestAt.close (h : ∀ p ∈ U, G.BestAt D s p Z x) (hp : p ∈ closure U) : G.BestAt D s p Z x :=
  fun i b => closure_minimal (t:={p | G.change D s p (Z i) (force x i b) i ≤ 0})
    (fun _ hy => h _ hy i b)
    (isClosed_le (G.change_continuous D s _ _ _) continuous_const) hp

theorem BestAt.eligible (h : G.BestAt D s p Z x) (hf : G.Floor η s p i) (hp : G.InAll D η p)
    (hm : G.Margin D η (Z i)) : G.Eligible D s x i := by
  have hn (b) (hb : ¬G.Stays D s (force x i b)) := (hf.strong hp hm hb).trans_le (h i b)
  refine ⟨fun b => ?_,hn⟩
  by_cases hb : G.Stays D s (force x i b)
  · exact sub_nonpos.mpr ((G.trans s _).upper_pos (fun t ht => hf.max hp t (hb.support ht)))
  exact (hn b hb).le

theorem Strict.eligible (h : G.Strict D s p z x i) (hf : G.Floor η s p i) (hp : G.InAll D η p)
    (hz : G.Prices T η z) (hη : 0 ≤ η) : G.Eligible D s x i :=
  ⟨fun b => (hf.weak hp hz hη _).trans (h.best b),
    fun b hb => (hf.weak hp hz hη _).trans_lt (h b hb)⟩

end Game
end SG
end
end

/-! ## GameTheory.Prices.Family -/
section
/-! The additional mixtures to be tested after a meeting. They form a
compact family. If the staying component is thin, the set of actions
that amount to departures is constant on the family. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {B J : Set (Joint A)} {i : I} {b : A i}

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem Controller.mono (h : Controller J i) (he : J ⊆ B) : Controller B i :=
  let ⟨a,ha,c,hc,hn⟩ := h
  ⟨a,he ha,c,he hc,hn⟩

theorem Fits.diff (hx : Fits B x) (hy : Fits B y) (hi : x i ≠ y i) : Controller B i := by
  obtain ⟨a,ha⟩ := (joint x).exists_pos
  by_contra hn
  exact hi ((fixed_action hn hx (hx _ ha)).trans (fixed_action hn hy (hx _ ha)).symm)

namespace Game
variable [Fintype S] {G : Game S A} {T D E : Set S} {s : S} {η : ℝ}
  {K U : Set (I → ℝ)} {m : Prop}

def family (G : Game S A) (D : Set S) (s : S) (η : ℝ) (K : Set (I → ℝ))
    (x : Profile A) (m : Prop) : Set (Profile A) :=
  {y | y = x ∨ m ∧ (∃ i, Controller (G.component D s x) i ∧ ¬G.Touched η s K i) ∧
    Fits (G.component D s x) y}

theorem family_self : x ∈ G.family D s η K x m := Or.inl rfl

theorem family_fits (hx : G.Stays D s x) (hy : y ∈ G.family D s η K x m) :
    Fits (G.component D s x) y := by
  rcases hy with rfl|h
  · exact hx.fits
  exact h.2.2

theorem family_stays (hx : G.Stays D s x) (hy : y ∈ G.family D s η K x m) :
    G.Stays D s y := hx.component.stays (family_fits hx hy)

theorem family_compact (G : Game S A) (D : Set S) (s : S) (η : ℝ)
    (K : Set (I → ℝ)) (x : Profile A) (m : Prop) : IsCompact (G.family D s η K x m) := by
  let P := m ∧ (∃ i, Controller (G.component D s x) i ∧ ¬G.Touched η s K i)
  have he : G.family D s η K x m = {x} ∪ ({_y | P} ∩ {y | Fits (G.component D s x) y}) := by
    ext y
    simp only [family,mem_setOf_eq,mem_union,mem_singleton_iff,mem_inter_iff,P,and_assoc]
  rw [he]
  have hc : IsClosed {_y : Profile A | P} := by by_cases h : P <;> simp [h]
  exact isCompact_singleton.union (hc.inter (fits_closed _)).isCompact

theorem family_mono (he : E ⊆ D) (hh : ∀ i, G.Touched η s K i → G.Touched η s U i)
    (hy : y ∈ G.family E s η U x m) : y ∈ G.family D s η K x m := by
  rcases hy with h|⟨hm,⟨i,hi,hn⟩,hf⟩
  · exact Or.inl h
  have ht := Stays.subset G s x he
  exact Or.inr ⟨hm,⟨i,hi.mono ht,mt (hh i) hn⟩,hf.mono ht⟩

theorem family_force (hx : G.Stays D s x) (hm : m → Thin (G.component D s x))
    (hy : y ∈ G.family D s η K x m) :
    G.Stays D s (force y i b) ↔ G.Stays D s (force x i b) := by
  rcases hy with rfl|⟨ha,_,hf⟩
  · rfl
  have hr := (hm ha).rect hx.component.nonempty
  exact (hx.component.force_iff hr hf).trans (hx.component.force_iff hr hx.fits).symm

theorem Cell.not_alone (hc : G.Cell D s B) (hr : Rectangular B)
    (hx : Fits B x) (hi : Controller B i) : ¬G.Alone D s x i := by
  obtain ⟨a,ha,c,hc',hn⟩ := hi
  intro hh
  have he := hh _ (hc.stays (hr.force hx (i:=i) ⟨a,ha,rfl⟩))
  have he' := hh _ (hc.stays (hr.force hx (i:=i) ⟨c,hc',rfl⟩))
  have ht : 0 < (x i).val (a i) := by simp [he]
  simp [he',Law.dirac_ne hn] at ht

end Game
end SG
end
end

/-! ## GameTheory.Prices.Guards -/
section
/-! The guard from a selected product survives a restriction of
states. When only one action stays, the same inequalities follow by
a single rival's rare substitution. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D E T : Set S} {s : S} {i j : I}
  {η : ℝ} {C : Smoothing I η} {x y : Profile A} {δ : ℝ → S → I → ℝ}
  {K : Set (I → ℝ)}

theorem Eligible.mono (h : G.Eligible E s x i) (he : E ⊆ D) : G.Eligible D s x i :=
  ⟨h.1,fun _ hb => h.2 _ fun ht => hb fun _ ha _ hu => he (ht _ ha _ hu)⟩

theorem Eligible.upper (h : G.Eligible D s x i) : G.V s x i ≤ 0 := by
  rw [← G.V_avg s x i i]
  exact Law.upper _ h.1

theorem Guard.sub (h : G.Guard s x i) (he : G.Highest D E i) (hs : s ∈ E)
    (hx : G.Stays D s x) : G.Stays E s x := by
  apply G.stays_iff.mpr
  intro t ht
  have hv := sub_eq_zero.mp h.2.1
  exact (he.2 s hs t (hx.support ht)).2 (Law.eq_upper (f:=fun u => G.level u i)
    (fun u hu => (he.2 s hs u (hx.support hu)).1) hv.ge ht)

theorem Guard.keep (h : G.Guard s x i) (he : G.Highest D E i) (hs : s ∈ E)
    (hj : j ≠ i) {b : A j} (hb : G.Stays D s (force x j b)) : G.Stays E s (force x j b) := by
  apply G.stays_iff.mpr
  intro t ht
  exact (he.2 s hs t (hb.support ht)).2 (Law.eq_upper (f:=fun u => G.level u i)
    (fun u hu => (he.2 s hs u (hb.support hu)).1) (sub_nonneg.mp (h.2.2 j hj b)) ht)

theorem Eligible.highest (h : G.Eligible D s x i) (he : G.Highest D E i) (hs : s ∈ E) :
    G.Eligible E s x i := by
  refine ⟨h.1,fun b hb => ?_⟩
  by_cases ht : G.Stays D s (force x i b)
  · by_contra! hn
    apply hb
    apply G.stays_iff.mpr
    intro t hh
    exact (he.2 s hs _ (ht.support hh)).2 (Law.eq_upper (f:=fun u => G.level u i)
      (fun u hu => (he.2 s hs u (ht.support hu)).1) (sub_nonneg.mp hn) hh)
  exact h.2 _ ht

variable [∀ i, Nonempty (A i)]
theorem Source.guard (h : G.Source T C D δ s x) (he : G.Eligible D s x i) :
    G.Guard s x i := by
  obtain ⟨_,_,_,_,_,hd,hc,_⟩ := h
  exact ⟨he.1,hc.guarded (he.mono hd)⟩

theorem Alone.guard (h : G.Alone D s x i) (hg : G.Normal) (he : G.Eligible D s x i) :
    G.Guard s x i := by
  have hf := h.safe hg he
  have h₀ : G.V s x i = 0 :=
    le_antisymm he.upper (by simpa only [update_eq_self] using hf.self_of_nhds)
  refine ⟨he.1,h₀,?_⟩
  intro j hj b
  obtain ⟨a,_⟩ := (joint x).exists_pos
  obtain ⟨r,hr,hr'⟩ := (((pulse_zero x (update a j b) {j}).eventually hf).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  rw [show ({j} : Finset I) = insert j ∅ by simp,pulse_insert _ _ _ ∅ (Ioo_subset_Icc_self hr'),pulse_empty,update_self,
    update_comm hj,update_eq_self] at hr
  have hh := (G.multi_V s i).mix x j (x j) (Law.dirac b) (Ioo_subset_Icc_self hr')
  rw [update_eq_self,h₀,mul_zero,zero_add] at hh
  exact nonneg_of_mul_nonneg_right (hr.trans_eq hh) hr'.1

theorem Source.variation_guard (h : G.Source T C D δ s x) (hg : G.Normal) (hs : G.Stays D s x)
    {m : Prop} (hy : y ∈ G.family D s η K x m)
    (hi : Controller (G.component D s x) i → y = x) (he : G.Eligible D s y i) :
    G.Guard s y i := by
  by_cases hc : Controller (G.component D s x) i
  · rw [hi hc] at he ⊢
    exact h.guard he
  exact (hs.component.alone (family_fits hs hy) hc).guard hg he

end SG.Game
end
end

/-! ## GameTheory.Prices.Reprice -/
section
/-! Price a newly discarded state at a point minimizing the coordinate
on the retained compact piece, breaking ties by cost. All comparisons
are made before dividing by the departure probability. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s : S} {i : I} {b : A i}
  {η : ℝ} {C : Smoothing I η} {p y : I → ℝ} {x : Profile A} {z : S → I → ℝ}
  {K U : Set (I → ℝ)}

structure Anchor (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (K : Set (I → ℝ))
    (i : I) (p : I → ℝ) : Prop where
  mem : p ∈ K
  small : ∀ y ∈ K, p i ≤ y i
  cost : ∀ y ∈ K, p i = y i → G.W T C s p ≤ G.W T C s y

theorem anchor_exists (H : G.Scene T C) (hk : IsCompact K) (hn : K.Nonempty)
    (s : S) (i : I) [∀ j, Nonempty (A j)] :
    ∃ p, G.Anchor T C s K i p := by
  obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn hn (continuous_apply i).continuousOn
  have hc : IsClosed {y : I → ℝ | y i = x i} := isClosed_eq (continuous_apply i) continuous_const
  obtain ⟨p,⟨hp,he⟩,hl⟩ := (hk.inter_right hc).exists_isMinOn ⟨x,hx,rfl⟩
    (H.regular s).continuous.continuousOn
  change p i = x i at he
  exact ⟨p,hp,fun _ hy => he.trans_le (hm hy),fun _ hy hh => hl ⟨hy,hh.symm.trans he⟩⟩

theorem Anchor.floor (h : G.Anchor T C s K i p) (hp : p ∈ G.innerBox s η)
    (hy : y ∈ K) (hf : G.Floor η s y i) : G.Floor η s p i :=
  le_antisymm ((h.small y hy).trans_eq hf) (hp.1 i)

theorem Anchor.touched (h : G.Anchor T C s K i p) (hp : p ∈ G.innerBox s η)
    (hh : G.Touched η s K i) : G.Floor η s p i :=
  let ⟨_,hy,hf⟩ := hh
  h.floor hp hy hf

theorem Anchor.cost_le (h : G.Anchor T C s K i p) (hp : p ∈ G.innerBox s η)
    (hy : y ∈ K) (hf : G.Floor η s y i) : G.W T C s p ≤ G.W T C s y :=
  h.cost y hy ((h.floor hp hy hf).trans hf.symm)

theorem change_reprice (G : Game S A) (s : S) (x : Profile A) (z : S → I → ℝ)
    (p : I → ℝ) (he : E ⊆ D) : G.change E s p (fill D p z) x = G.change D s p z x := by
  have hh : fill E p (fill D p z) = fill D p z := by
    funext t
    by_cases ht : t ∈ E
    · rw [fill_in ht,fill_in (he ht)]
    exact fill_out ht
  rw [change,change,hh]

theorem change_reprice_eq (G : Game S A) (s : S) (x : Profile A) (z : S → I → ℝ)
    (he : E ⊆ D) (hi : y i = p i) :
    G.change E s y (fill D p z) x i = G.change D s y z x i := by
  rw [G.change_same E _ _ x hi,G.change_reprice _ _ _ _ he,G.change_same D _ _ x hi.symm]

theorem Anchor.credit (h : G.Anchor T C s K i p) (hp : p ∈ G.innerBox s η)
    (hu : p ∈ U) (hc : G.Credit T C D s U i z)
    (hw : ∀ t ∈ D, G.W T C t p = G.W T C s p) :
    G.Credit T C E s K i (fill D p z) := by
  intro y hy hf t ht _
  have hl := h.cost_le hp hy hf
  by_cases hd : t ∈ D
  · rw [fill_in hd,hw t hd]; exact hl
  rw [fill_out hd]; exact (hc p hu (h.floor hp hy hf) t ht hd).trans hl

theorem Anchor.term (h : G.Anchor T C s K i p) (hp : p ∈ G.innerBox s η)
    (hu : p ∈ U) (hk : U ⊆ K) (he : E ⊆ D) (ht : G.Term D η s U i z x)
    (hs : ¬G.Touched η s K i → ∀ b, G.Stays D s (force x i b) → G.Stays E s (force x i b)) :
    G.Term E η s K i (fill D p z) x := by
  constructor
  · intro y hy b
    apply (G.change_le E s (fill D p z) _ (h.small _ hy)).trans
    rw [G.change_reprice _ _ _ _ he]; exact ht.best p hu b
  · intro hn y hy b hb
    apply (G.change_le E s (fill D p z) _ (h.small _ hy)).trans_lt
    rw [G.change_reprice _ _ _ _ he]
    exact ht.high (fun hi => hn (hi.mono hk)) p hu b (fun hh => hb (hs hn b hh))
  exact fun hi => ht.low ⟨p,hu,h.touched hp hi⟩

end SG.Game
end
end

/-! ## GameTheory.Prices.Joint -/
section
/-! Before the first merger it suffices to remember a local property
of the current product. If every low player has one staying action,
there is no joint exit. We verify the key restriction step here. -/
noncomputable section
open Set Filter Topology Function Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D E : Set S} {s : S} {i j : I} {b : A i} {c : A j}
  {x : Profile A} {a : Joint A} {J : Finset I}

theorem NoJoint.pair (h : G.NoJoint D s x) (hx : G.Stays D s x) (hi : i ≠ j)
    (hb : G.Stays D s (force x i b)) (hc : G.Stays D s (force x j c)) :
    G.Stays D s (force (force x j c) i b) := by
  obtain ⟨d,_⟩ := (joint x).exists_pos
  let a := update (update d j c) i b
  have he : a i = b := update_self _ _ _
  have hf : a j = c := by simp [a,update_of_ne hi.symm]
  have hh : G.Stays D s (replaceAt x a {i,j}) := by
    apply h.combine hx
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro k (rfl|rfl)
    · rw [he]; exact hb
    rw [hf]; exact hc
  rw [replace_force,replace_single,he,hf] at hh
  exact hh

theorem Exit.stays_larger (e : G.Exit E s x J a) (hj : ∀ i, J ≠ {i})
    (he : E ⊆ D) (hn : G.NoJoint D s x) : G.Stays D s (replaceAt x a J) := by
  apply hn.combine (e.stays.mono he)
  intro k hk
  have hh := e.minimal {k} (Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr hk,Ne.symm (hj k)⟩)
  rw [replace_single] at hh
  exact hh.mono he

theorem Preserves.noJoint (h : G.Preserves D E s x) (he : E ⊆ D)
    (hn : G.NoJoint D s x) : G.NoJoint E s x := by
  intro J a e
  by_contra! hj
  exact e.leaves (h.exit he e (e.stays_larger hj he hn))

theorem Highest.change (h : G.Highest D E i) (hs : s ∈ E) (x : Profile A) :
    G.change E s (G.level s) G.level x i = G.V s x i := by
  apply congrArg (· - G.level s i)
  apply Law.cong
  intro t _
  by_cases ht : t ∈ E
  · rw [fill_in ht]
    exact le_antisymm (h.2 t ht s (h.1 hs)).1 (h.2 s hs t (h.1 ht)).1
  rw [fill_out ht]

theorem Highest.noJoint (h : G.Highest D E i) (hs : s ∈ E) (hg : G.Normal)
    (hn : G.NoJoint D s x) (ha : G.Alone E s x i) (he : G.Eligible E s x i)
    [∀ i, Nonempty (A i)] : G.NoJoint E s x := by
  intro J a e
  by_contra! hj
  have h₁ : i ∉ J := fun hi => e.not_alone hi (hj i) ha
  have hx := e.stays_larger hj h.1 hn
  have hh := e.gain (z:=G.level) (v:=G.level s) h₁ ((ha.safe hg he).mono
    fun _ hy => by rw [h.change hs]; exact hy)
  rw [h.change hs] at hh
  apply e.leaves
  apply G.stays_iff.mpr
  intro t ht
  exact (h.2 s hs t (hx.support ht)).2 (Law.eq_upper (f:=fun u => G.level u i)
    (fun u hu => (h.2 s hs u (hx.support hu)).1) (sub_nonneg.mp hh) ht)

end SG.Game
end
end

/-! ## GameTheory.Prices.Fresh -/
section
/-! Local invariants for a label up to the first meeting. The last
field records exactly the weak inequalities that can be exposed by
changing a high player's staying action. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s : S} {i j : I} {b : A i} {c : A j}
  {η : ℝ} {C : Smoothing I η} {x : Profile A} {p : I → ℝ}
  {K U : Set (I → ℝ)} {Z : Quotes S I}

def Solo (G : Game S A) (D : Set S) (η : ℝ) (s : S) (K : Set (I → ℝ)) (x : Profile A) :=
  ∀ i, G.Touched η s K i → G.Alone D s x i

structure Fresh (G : Game S A) (D : Set S) (η : ℝ) (s : S) (K : Set (I → ℝ))
    (Z : Quotes S I) (x : Profile A) : Prop where
  eligible : ∀ i, G.Touched η s K i → G.Eligible D s x i
  joint : G.Solo D η s K x → G.NoJoint D s x
  pair : G.Solo D η s K x → ∀ i, G.Touched η s K i →
    ∀ p, G.Floor η s p i → ∀ b, G.change D s p (Z i) (force x i b) i = 0 →
    ∀ j, ¬G.Touched η s K j → ∀ c, G.Stays D s (force x j c) →
      G.change D s p (Z i) (force (force x j c) i b) i ≤ 0

structure Trims (G : Game S A) (D E : Set S) (η : ℝ) (s : S)
    (K U : Set (I → ℝ)) (x : Profile A) : Prop where
  sub : E ⊆ D
  mono : ∀ i, G.Touched η s K i → G.Touched η s U i
  keep : ∀ i, G.Touched η s K i ∨ ¬ G.Touched η s U i →
    ∀ b, G.Stays D s (force x i b) → G.Stays E s (force x i b)
  eligible : ∀ i, G.Touched η s U i → G.Eligible D s x i → G.Eligible E s x i
  joint : G.Solo E η s U x → G.NoJoint D s x → G.NoJoint E s x

theorem Trims.solo (h : G.Trims D E η s K U x) (ha : G.Solo E η s U x) :
    G.Solo D η s K x :=
  fun i hi b hb => ha i (h.mono i hi) b (h.keep i (Or.inl hi) b hb)

theorem Preserves.trims (h : G.Preserves D E s x) (he : E ⊆ D) (hx : G.Stays D s x)
    (K : Set (I → ℝ)) (η : ℝ) : G.Trims D E η s K K x :=
  ⟨he,fun _ => id,fun _ _ _ hh => h.unilateral hx hh,
    fun _ _ hi => ⟨hi.1,fun b hb => hi.2 b (fun hf => hb (h.unilateral hx hf))⟩,
    fun _ hn => h.noJoint he hn⟩

theorem Highest.trims (h : G.Highest D E i) (hs : s ∈ E) (hg : G.Normal)
    (hi : G.Touched η s U i) (hn : ¬G.Touched η s K i) (hh : ∀ j, G.Touched η s K j →
      G.Touched η s U j) (ha : G.Guard s x i) (he : G.Eligible D s x i)
    [∀ i, Nonempty (A i)] : G.Trims D E η s K U x := by
  refine ⟨h.1,hh,?_,?_,fun hu hj => h.noJoint hs hg hj (hu i hi) (he.highest h hs)⟩
  · intro j hj b hb
    exact ha.keep h hs (fun e => by subst j; exact hj.elim hn (fun h => h hi)) hb
  intro j _ hj
  by_cases h' : j = i
  · subst j; exact he.highest h hs
  exact ⟨hj.1,fun b hb => hj.2 b (fun hf => hb (ha.keep h hs h' hf))⟩

theorem Fresh.same (h : G.Fresh D η s K Z x)
    (hh : ∀ i, G.Touched η s K i ↔ G.Touched η s U i) : G.Fresh D η s U Z x := by
  have he : G.Touched η s K = G.Touched η s U := funext fun i => propext (hh i)
  have ha : G.Solo D η s K x = G.Solo D η s U x := by unfold Solo; rw [he]
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [he] at h₁
  rw [ha] at h₂
  rw [he,ha] at h₃
  exact ⟨h₁,h₂,h₃⟩

variable [∀ i, Nonempty (A i)]
theorem Pit.fresh {z : S → I → ℝ} (h : G.Pit T C D s p z)
    (hx : G.Deter D s p z x) : G.Fresh D η s {p} (fun _ => z) x := by
  have hh (i) (hi : G.Touched η s {p} i) : G.Floor η s p i := by
    obtain ⟨q,hq,he⟩ := hi
    exact (mem_singleton_iff.mp hq) ▸ he
  have hf (i) (hi : G.Floor η s p i) := hi.eligible h.box h.margin hx.feasible
  have hj (ha : G.Solo D η s {p} x) : G.NoJoint D s x := by
    intro J a e
    by_contra! hn
    obtain ⟨i,hi,he⟩ := h.toSite.exposes h.critical (h.cap hx.feasible) e (e.matches hn) hf
    exact he (ha i ⟨p,mem_singleton p,hi⟩)
  refine ⟨fun i hi => hf i (hh i hi),hj,?_⟩
  intro ha i hi q hq b hb j hj' c hc
  have he : G.Stays D s (force x i b) := by
    by_contra hn
    exact (hx.strict i b hn).ne ((G.change_same D s z _ ((hh _ hi).trans hq.symm)).trans hb)
  have hh' := (hj ha).pair hx.stays (show i ≠ j from fun e => hj' (e ▸ hi)) he hc
  rw [hh'.zero]; exact le_rfl

end SG.Game
end
end

/-! ## GameTheory.Prices.Trim -/
section
/-! Stability of the pre-merger invariants under both kinds of
restriction. The coordinate prices of a newly discarded state need
only agree with the floor in a coordinate already touched. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I S : Type}

def reprice (D : Set S) (P : I → I → ℝ) (Z : Quotes S I) : Quotes S I :=
  fun i => fill D (P i) (Z i)

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s : S} {i : I}
  {η : ℝ} {C : Smoothing I η} {x : Profile A} {P : I → I → ℝ}
  {K U : Set (I → ℝ)} {Z : Quotes S I}

theorem Fresh.trim (h : G.Fresh D η s K Z x) (hx : G.Stays D s x)
    (he : G.Trims D E η s K U x) (hh : ∀ i, G.Touched η s U i → G.Floor η s (P i) i)
    (ha : ∀ i, G.Touched η s U i → G.Eligible D s x i)
    (hn : ∀ i, G.Touched η s U i → ¬G.Touched η s K i →
      G.Strict D s (P i) (Z i) x i) :
    G.Fresh E η s U (reprice D P Z) x := by
  refine ⟨fun i hi => he.eligible _ hi (ha _ hi),fun h' => he.joint h' (h.joint (he.solo h')),?_⟩
  intro hs i hi p hp b hb j hj c hc
  have hh' : p i = P i i := hp.trans (hh i hi).symm
  simp only [reprice,change_reprice_eq G s _ _ he.sub hh'] at hb ⊢
  have hj' := mt (he.mono j) hj
  by_cases h' : G.Touched η s K i
  · exact h.pair (he.solo hs) i h' p hp b hb j hj' c (hc.mono he.sub)
  have hb' : G.Stays D s (force x i b) := by
    by_contra hd
    exact (hn i hi h' b hd).ne ((G.change_same D s _ _ hh'.symm).trans hb)
  have h₀ := (h.joint (he.solo hs)).pair hx (show i ≠ j from fun e => hj (e ▸ hi))
    hb' (hc.mono he.sub)
  rw [h₀.zero]; exact le_rfl

theorem Fresh.bottom (h : G.Fresh D η s K Z x) (hx : G.Stays D s x)
    (hp : G.Preserves D E s x) (he : E ⊆ D)
    (hh : ∀ i, G.Touched η s K i → G.Floor η s (P i) i) :
    G.Fresh E η s K (reprice D P Z) x :=
  h.trim hx (hp.trims he hx K η) hh h.eligible fun _ hi hn => (hn hi).elim

theorem Fresh.first (h : G.Fresh D η s K Z x) (hx : G.Stays D s x)
    (he : G.Trims D E η s K U x) (hh : ∀ i, G.Touched η s U i → G.Floor η s (P i) i)
    (hp : ∀ i, G.Touched η s U i → G.InAll D η (P i))
    (hz : G.FitsPrices T η Z) (hη : 0 ≤ η)
    (hn : ∀ i, G.Touched η s U i → ¬G.Touched η s K i →
      G.Strict D s (P i) (Z i) x i) :
    G.Fresh E η s U (reprice D P Z) x := by
  refine h.trim hx he hh ?_ hn
  intro i hi
  by_cases hh' : G.Touched η s K i
  · exact h.eligible i hh'
  exact (hn i hi hh').eligible (hh i hi) (hp i hi) (hz i) hη

end Game
end SG
end
end

/-! ## GameTheory.Prices.Book -/
section
/-! Conditions at one ordinary label. The proposition m indicates
that a meeting has already been passed in this use of continuation.
Price membership in exterior reference components is kept separately. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s : S} {i : I}
  {η : ℝ} {C : Smoothing I η} {x y : Profile A} {P : I → I → ℝ}
  {K : Set (I → ℝ)} {Z : Quotes S I} {m : Prop} {p : I → ℝ}
  {δ : ℝ → S → I → ℝ}

structure Book (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (s : S) (K : Set (I → ℝ)) (x : Profile A) (Z : Quotes S I) (m : Prop) : Prop where
  stays : G.Stays D s x
  prices : G.FitsPrices T η Z
  cost : G.Costed T C D s K Z
  holds : ∀ y ∈ G.family D s η K x m, G.Holds D η s K Z y
  fresh : ¬m → G.Fresh D η s K Z x
  thin : m → Thin (G.component D s x)

theorem Book.base (h : G.Book T C D s K x Z m) : G.Holds D η s K Z x :=
  h.holds _ family_self

theorem Book.cap (h : G.Book T C D s K x Z m) (H : G.Obstruction T η)
    (hd : D ⊆ Tᶜ) (hp : p ∈ K) (hb : G.InAll D η p) : G.Cap s η p x :=
  (h.base.best hp).cap h.stays H.pos.le hd hb h.prices

theorem Book.test (h : G.Book T C D s K x Z m) (H : G.Obstruction T η)
    (hd : D ⊆ Tᶜ) (hp : p ∈ K) (hb : G.InAll D η p)
    (hy : y ∈ G.family D s η K x m) : G.Cap s η p y :=
  ((h.holds _ hy).best hp).cap (family_stays h.stays hy) H.pos.le hd hb h.prices

theorem Book.bottom (h : G.Book T C D s K x Z m)
    (hd : D ⊆ Tᶜ) (hs : s ∈ D) (hp : G.Preserves D E s x) (he : E ⊆ D)
    (hb : ∀ p ∈ K, G.InAll D η p)
    (hw : ∀ p ∈ K, ∀ t ∈ D, G.W T C t p = G.W T C s p)
    (ha : ∀ i, G.Anchor T C s K i (P i)) :
    G.Book T C E s K x (reprice D P Z) m := by
  have hh i := hb _ (ha i).mem
  refine ⟨hp.base h.stays,fun i => (h.prices i).fill hd (hh i),
    fun i => (ha i).credit (hh i _ hs) (ha i).mem (h.cost i) (hw _ (ha i).mem),?_,
    fun hn => (h.fresh hn).bottom h.stays hp he (fun i => (ha i).touched (hh i _ hs)),
    fun hm => (h.thin hm).sub (Stays.subset G s x he)⟩
  intro y hy i
  have hy' := family_mono he (fun _ => id) hy
  apply (ha i).term (hh i _ hs) (ha i).mem Subset.rfl he (h.holds y hy' i)
  intro _ b hb'
  have hx := hp.base h.stays
  exact (family_force hx (fun hm => (h.thin hm).sub (Stays.subset G s x he)) hy).mpr
    (hp.unilateral h.stays ((family_force h.stays h.thin hy').mp hb'))

variable [∀ i, Nonempty (A i)]

theorem Pit.book {z : S → I → ℝ} (h : G.Pit T C D s p z)
    (hx : G.Deter D s p z x) (hs : G.Source T C D δ s x) :
    G.Book T C D s {p} x (fun _ => z) False := by
  refine ⟨hx.stays,fun _ => h.prices,?_,?_,fun _ => h.fresh hx,fun hm => hm.elim⟩
  · intro i q hq _ t ht hd
    obtain rfl := mem_singleton_iff.mp hq
    exact (h.cheap t ht hd).le
  intro y hy i
  have hy' : y = x := hy.resolve_right (fun h => h.1)
  subst y
  constructor
  · intro v hv b
    obtain rfl := mem_singleton_iff.mp hv
    exact hx.feasible.best i b
  · intro _ v hv
    obtain rfl := mem_singleton_iff.mp hv
    exact hx.strict i
  intro hi
  exact hs.guard ((h.fresh hx).eligible i hi)

end SG.Game
end
end

/-! ## GameTheory.Prices.Near -/
section
/-! Uniform persistence of the comparisons in a neighborhood of
each point of a compact piece. The exit test can be made at the
representative because staying actions are constant on the family. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i : I} {b : A i}
  {η : ℝ} {C : Smoothing I η} {x y : Profile A}
  {K : Set (I → ℝ)} {Z : Quotes S I} {m : Prop} {p : I → ℝ}

def Tests (G : Game S A) (D : Set S) (η : ℝ) (s : S) (K : Set (I → ℝ))
    (x : Profile A) (Z : Quotes S I) (m : Prop) (p : I → ℝ) :=
  ∀ y ∈ G.family D s η K x m, G.BestAt D s p Z y

theorem touched_near (G : Game S A) (s : S) (η : ℝ) (hp : p ∈ K) :
    ∀ᶠ v in 𝓝 p, ∀ i, G.Floor η s v i → G.Touched η s K i := by
  apply eventually_all.mpr
  intro i
  by_cases hi : G.Floor η s p i
  · exact Eventually.of_forall fun _ _ => ⟨_,hp,hi⟩
  have hh : IsClosed {y | G.Floor η s y i} :=
    isClosed_eq (continuous_apply i) (continuous_const (y:=G.low s η i))
  filter_upwards [hh.isOpen_compl.mem_nhds hi] with v hv
  exact fun h => (hv h).elim

namespace Book
variable (h : G.Book T C D s K x Z m)
include h

theorem high_near (hp : p ∈ K) (hi : ¬G.Touched η s K i) (b : A i) :
    ∀ᶠ v in 𝓝 p, ∀ y ∈ G.family D s η K x m, G.change D s v (Z i) (force y i b) i ≤ 0 := by
  by_cases hb : G.Stays D s (force x i b)
  · apply Eventually.of_forall
    intro v y hy
    rw [((family_force h.stays h.thin hy).mpr hb).zero]
    exact le_rfl
  apply eventually_on (G.family_compact _ _ _ _ _ _)
  intro y hy
  have hh := (h.holds y hy i).high hi p hp b (mt (family_force h.stays h.thin hy).mp hb)
  have ht := tendsto_pi_nhds.mp (G.change_limit D s
    (tendsto_fst : Tendsto Prod.fst (𝓝 p ×ˢ 𝓝 y) (𝓝 p)) (tendsto_const_nhds (x:=Z i))
    (force_limit tendsto_snd i b)) i
  exact (ht.eventually (gt_mem_nhds hh)).mono fun _ hh => hh.le

theorem near (hp : p ∈ K) :
    ∀ᶠ v in 𝓝 p, v ∈ G.innerBox s η → G.Tests D η s K x Z m v := by
  have hh : ∀ᶠ v in 𝓝 p, ∀ i b, v ∈ G.innerBox s η →
      ∀ y ∈ G.family D s η K x m, G.change D s v (Z i) (force y i b) i ≤ 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro b
    by_cases hi : G.Touched η s K i
    · obtain ⟨w,hw,hf⟩ := hi
      apply Eventually.of_forall
      intro v hv y hy
      have he : w i ≤ v i := hf.trans_le (hv.1 i)
      exact (G.change_le D s _ _ he).trans ((h.holds _ hy i).best _ hw _)
    exact (h.high_near hp hi b).mono fun _ he _ => he
  exact hh.mono fun _ he hv _ hy i b => he _ b hv _ hy

end Book
end SG.Game
end
end

/-! ## GameTheory.Prices.Rim -/
section
/-! The data reaching a level from below. Low status here refers to
the open component. A player who first touches on the boundary still
has strict exit bounds and can thus be treated separately. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i : I}
  {η a c : ℝ} {C : Smoothing I η} {x y : Profile A}
  {K U : Set (I → ℝ)} {Z : Quotes S I} {m : Prop} {p : I → ℝ}

structure Rim (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (U : Set (I → ℝ)) (x : Profile A) (Z : Quotes S I) (m : Prop) : Prop where
  stays : G.Stays D s x
  prices : G.FitsPrices T η Z
  cost : G.Costed T C D s (closure U) Z
  best : ∀ y ∈ G.family D s η U x m, ∀ p ∈ closure U, G.BestAt D s p Z y
  high : ∀ y ∈ G.family D s η U x m, ∀ i, ¬G.Touched η s U i →
    ∀ p ∈ closure U, G.Strict D s p (Z i) y i
  guards : ∀ y ∈ G.family D s η U x m, ∀ i, G.Touched η s U i → G.Guard s y i
  fresh : ¬m → G.Fresh D η s U Z x
  thin : m → Thin (G.component D s x)

theorem Rim.close (h : G.Rim T C D s U x Z m)
    (hn : ∀ i, G.Touched η s (closure U) i → G.Touched η s U i) :
    G.Book T C D s (closure U) x Z m := by
  have he (i) : G.Touched η s U i ↔ G.Touched η s (closure U) i :=
    ⟨fun hi => hi.mono subset_closure,hn i⟩
  refine ⟨h.stays,h.prices,h.cost,?_,fun hm => (h.fresh hm).same he,h.thin⟩
  intro y hy i
  have hy' := family_mono Subset.rfl (fun j => (he j).mp) hy
  exact ⟨fun _ hp => h.best _ hy' _ hp i,fun hi => h.high _ hy' i (mt (he i).mp hi),
    fun hi => h.guards _ hy' i (hn i hi)⟩

theorem Rim.strict (h : G.Rim T C D s U x Z m) (hi : ¬G.Touched η s U i)
    (hp : p ∈ closure U) : G.Strict D s p (Z i) x i := h.high x family_self i hi p hp

theorem Rim.cap (h : G.Rim T C D s U x Z m) (hf : G.Front T C D s c U)
    (hp : p ∈ closure U) (hy : y ∈ G.family D s η U x m) : G.Cap s η p y :=
  (h.best y hy p hp).cap (family_stays h.stays hy) hf.scene.obs.pos.le hf.live
    (hf.box _ hp) h.prices

theorem Book.rim_cost (h : G.Book T C D s K x Z m) (hf : G.Front T C D s c U)
    (_hk : K ⊆ U) (ha : ∀ p ∈ K, G.W T C s p ≤ a)
    (hl : ∀ p ∈ U, G.W T C s p ≤ a → p ∈ K)
    (ht : ∀ i, G.Touched η s U i → G.Touched η s K i)
    (hz : ∀ i, G.Cheaper T C D c (Z i)) : G.Costed T C D s (closure U) Z := by
  intro i p hp hi t h' hd
  by_cases he : p ∈ U
  · by_cases hh : G.W T C s p ≤ a
    · exact h.cost i p (hl _ he hh) hi t h' hd
    obtain ⟨y,hy,hy'⟩ := ht i ⟨p,he,hi⟩
    exact (h.cost i y hy hy' t h' hd).trans ((ha _ hy).trans (le_of_not_ge hh))
  rw [hf.basin.boundary hp he]
  exact (hz i t h' hd).le

variable [∀ i, Nonempty (A i)]

theorem Book.rim (h : G.Book T C D s K x Z m) (hf : G.Front T C D s c U)
    (hk : K ⊆ U) (ha : ∀ p ∈ K, G.W T C s p ≤ a)
    (hl : ∀ p ∈ U, G.W T C s p ≤ a → p ∈ K)
    (ht : ∀ i, G.Touched η s U i → G.Touched η s K i)
    (hz : ∀ i, G.Cheaper T C D c (Z i))
    (hb : ∀ p ∈ U, G.Tests D η s K x Z m p) : G.Rim T C D s U x Z m := by
  have he (i) : G.Touched η s K i ↔ G.Touched η s U i :=
    ⟨fun hi => hi.mono hk,ht i⟩
  have hm {y} (hy : y ∈ G.family D s η U x m) :=
    family_mono Subset.rfl (fun j => (he j).mp) hy
  have hw (y) (hy : y ∈ G.family D s η U x m) (p) (hp : p ∈ closure U) :=
    BestAt.close (fun p hp => hb p hp y (hm hy)) hp
  have hg (y) (hy : y ∈ G.family D s η U x m) (i) (hi : G.Touched η s U i) :=
    (h.holds y (hm hy) i).low (ht i hi)
  refine ⟨h.stays,h.prices,h.rim_cost hf hk ha hl ht hz,hw,?_,hg,
    fun hh => (h.fresh hh).same he,h.thin⟩
  intro y hy i hi p hp b hh
  have hs := family_stays h.stays (hm hy)
  exact hf.high hi hs (h.prices i) (hz i) (hg y hy) hh
    (fun _ ht => hb _ ht _ (hm hy) i b) hp ((hw _ hy _ hp).cap hs
      hf.scene.obs.pos.le hf.live (hf.box _ hp) h.prices)

end SG.Game
end
end

/-! ## GameTheory.Prices.Promote -/
section
/-! A first contact promotes a coordinate to low status. If the
coordinate is a controller the extra tests stop for that controller.
Every other newly required guard holds by the unique-action test. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s : S} {i : I}
  {η a : ℝ} {C : Smoothing I η} {x y : Profile A} {P : I → I → ℝ}
  {U : Set (I → ℝ)} {Z : Quotes S I} {m : Prop} {p : I → ℝ}
  {δ : ℝ → S → I → ℝ}

namespace Rim
variable (h : G.Rim T C D s U x Z m) (hf : G.Front T C D s a U)
  (hs : G.Source T C D δ s x)
include h hf hs

theorem promote (he : E ⊆ D) (hy : y ∈ G.family E s η (closure U) x m) :
    G.Holds D η s (closure U) Z y := by
  have hy' := family_mono he (fun _ hi => hi.mono subset_closure) hy
  intro i
  refine ⟨fun _ hp => h.best _ hy' _ hp i,
    fun hi => h.high _ hy' i (fun ht => hi (ht.mono subset_closure)),?_⟩
  intro hi
  by_cases ht : G.Touched η s U i
  · exact h.guards _ hy' i ht
  obtain ⟨p,hp,hi'⟩ := hi
  have hh := (h.high _ hy' i ht _ hp).eligible hi' (hf.box _ hp)
    (h.prices i) hf.scene.obs.pos.le
  apply hs.variation_guard hf.scene.obs.bounded.normal h.stays hy' _ hh
  intro h₁
  rcases hy with hy|⟨hm,⟨j,hj,hn⟩,_⟩
  · exact hy
  have he' := h.thin hm i j h₁ (hj.mono (Stays.subset G s x he))
  subst j
  exact (hn ⟨_,hp,hi'⟩).elim

theorem reduce (he : G.Trims D E η s U (closure U) x) (hx : G.Stays E s x)
    (ha : ∀ i, G.Anchor T C s (closure U) i (P i)) :
    G.Book T C E s (closure U) x (reprice D P Z) m := by
  have hp i := hf.box _ (ha i).mem
  have ht (hm : m) := (h.thin hm).sub (Stays.subset G s x he.sub)
  refine ⟨hx,fun i => (h.prices i).fill hf.live (hp i),
    fun i => (ha i).credit (hp i _ hf.mem) (ha i).mem (h.cost i) (hf.equal _ (ha i).mem),?_,
    fun hm => (h.fresh hm).first h.stays he (fun i => (ha i).touched (hp i _ hf.mem))
      (fun i _ => hp i) h.prices hf.scene.obs.pos.le (fun i _ hi => h.strict hi (ha i).mem),ht⟩
  intro y hy i
  have hy' := family_mono he.sub he.mono hy
  apply (ha i).term (hp i _ hf.mem) (ha i).mem Subset.rfl he.sub (h.promote hf hs he.sub hy i)
  intro hi b hb
  exact (family_force hx ht hy).mpr
    (he.keep i (Or.inr hi) b ((family_force h.stays h.thin hy').mp hb))

theorem guard (hi : G.First T C s a U p i) : G.Guard s x i :=
  hs.guard ((h.strict hi.fresh hi.here).eligible hi.floor (hf.box _ hi.here)
    (h.prices i) hf.scene.obs.pos.le)

theorem highest (hi : G.First T C s a U p i) (he : G.Highest D E i) (ht : s ∈ E)
    (ha : ∀ j, G.Anchor T C s (closure U) j (P j)) :
    G.Book T C E s (closure U) x (reprice D P Z) m := by
  have hg := h.guard hf hs hi
  have hh := (h.strict hi.fresh hi.here).eligible hi.floor (hf.box _ hi.here)
    (h.prices i) hf.scene.obs.pos.le
  exact h.reduce hf hs (he.trims ht hf.scene.obs.bounded.normal
    ⟨_,hi.here,hi.floor⟩ hi.fresh (fun _ hi => hi.mono subset_closure) hg hh)
    (hg.sub he ht h.stays) ha

end Rim
end SG.Game
end
end

/-! ## GameTheory.Variation.Mix -/
section
/-! A one-coordinate variation of a product profile. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {i : I} {r : ℝ} {B : Set (Joint A)} {F : Profile A → ℝ}

def mixLine (x y : Profile A) (r : ℝ) := blend x y (clamp r)

omit [Fintype I] [DecidableEq I] in
theorem mixLine_continuous (x y : Profile A) : Continuous (mixLine x y) :=
  blend_continuous continuous_const continuous_const clamp_continuous

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mixLine_zero (x y : Profile A) : mixLine x y 0 = x := by
  rw [mixLine,show clamp 0 = 0 from clamp_in 0,blend_zero]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mixLine_one (x y : Profile A) : mixLine x y 1 = y := by
  rw [mixLine,show clamp 1 = 1 from clamp_in 1,blend_one]

omit [Fintype I] [DecidableEq I] in
theorem mixLine_extends (x y : Profile A) (hr : r ∈ Ico (0:ℝ) 1) :
    Extends (mixLine x y r) x := by
  intro i b hb
  rw [mixLine,show clamp r = ⟨r,Ico_subset_Icc_self hr⟩ from clamp_in ⟨r,Ico_subset_Icc_self hr⟩]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr.2) hb) (mul_nonneg hr.1 ((y i).nn _))

omit [Fintype I] in
theorem update_rivals (he : ∀ j, j ≠ i → x j = y j) : update x i (y i) = y := by
  funext j
  by_cases hj : j = i
  · subst j; rw [update_self]
  rw [update_of_ne hj,he j hj]

omit [Fintype I] in
theorem Multi.rivals (h : Multi F) (he : ∀ j, j ≠ i → x j = y j) :
    F y = (y i).avg (fun b => F (force x i b)) :=
  (congrArg F (update_rivals he)).symm.trans (h x i (y i))

omit [Fintype I] in
theorem Multi.line (h : Multi F) (he : ∀ j, j ≠ i → x j = y j) (hr : r ∈ Icc (0:ℝ) 1) :
    F (mixLine x y r) = (1-r)*F x + r*F y := by
  have hh : mixLine x y r = update x i ((x i).mix (y i) r hr) := by
    rw [mixLine,show clamp r = ⟨r,hr⟩ from clamp_in ⟨r,hr⟩]
    funext j
    by_cases hj : j = i
    · subst j; rw [update_self]; rfl
    rw [update_of_ne hj]
    apply Subtype.ext
    funext b
    simp only [blend,Law.mix,he j hj]
    ring
  rw [hh,h.mix,update_eq_self,update_rivals he]

namespace Game
variable [Fintype S] {G : Game S A} {D : Set S} {s : S}

theorem trans_extends (G : Game S A) (s : S) (he : Extends y x) {t : S}
    (ht : 0 < (G.trans s x).val t) : 0 < (G.trans s y).val t := by
  obtain ⟨a,ha,h⟩ := G.trans_pos.mp ht
  exact G.trans_pos.mpr ⟨_,he.support ha,h⟩

theorem Cell.equiv (h : G.Cell D s B) (ht : Thin B) (hx : Fits B x) (hy : Fits B y)
    {b : A i} : G.Stays D s (SG.force x i b) ↔ G.Stays D s (SG.force y i b) := by
  have hr := ht.rect h.nonempty
  exact (h.force_iff hr hx).trans (h.force_iff hr hy).symm

end Game
end SG
end
end

/-! ## GameTheory.Variation.Guard -/
section
/-! Low players' guards continue to hold whenever the varied product
satisfies the weak price bounds. Strictness of their original level
comparisons is used for all mixtures short of the endpoint. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i j : I}
  {η a : ℝ} {C : Smoothing I η} {x y : Profile A}
  {K U : Set (I → ℝ)} {Z : Quotes S I} {r : ℝ}

def Weak (G : Game S A) (D : Set S) (s : S) (K : Set (I → ℝ)) (Z : Quotes S I)
    (x : Profile A) := ∀ p ∈ K, G.BestAt D s p Z x

theorem weak_closed (G : Game S A) (D : Set S) (s : S) (K : Set (I → ℝ)) (Z : Quotes S I) :
    IsClosed {y | G.Weak D s K Z y} := by
  simp only [Weak,BestAt,setOf_forall]
  apply isClosed_iInter
  intro p
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro b
  apply isClosed_le _ continuous_const
  exact continuous_iff_continuousAt.mpr fun x => tendsto_pi_nhds.mp
    (G.change_limit D s tendsto_const_nhds tendsto_const_nhds
      (force_limit (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)) i b)) i

theorem Guard.limit {B : Type} {l : Filter B} [l.NeBot] {u : B → Profile A}
    (hu : Tendsto u l (𝓝 x)) (hh : ∀ᶠ t in l, G.Guard s (u t) i) : G.Guard s x i := by
  refine ⟨fun b => le_of_tendsto (tendsto_pi_nhds.mp (G.V_limit s (force_limit hu i b)) i)
      (hh.mono fun _ h => h.1 b),?_,fun j hj b =>
    ge_of_tendsto (tendsto_pi_nhds.mp (G.V_limit s (force_limit hu j b)) i)
      (hh.mono fun _ h => h.2.2 _ hj b)⟩
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp (G.V_limit s hu) i)
    (tendsto_const_nhds.congr' (hh.mono fun _ h => h.2.1.symm))

structure Variation (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (a : ℝ) (U : Set (I → ℝ)) (x : Profile A) (Z : Quotes S I) (j : I) : Prop where
  front : G.Front T C D s a U
  book : G.Book T C D s (closure U) x Z False
  cheap : ∀ i, G.Cheaper T C D a (Z i)
  touch : ∀ i, G.Touched η s (closure U) i → G.Touched η s U i
  thin : Thin (G.component D s x)
  control : Controller (G.component D s x) j
  high : ¬G.Touched η s (closure U) j

namespace Variation
variable (h : G.Variation T C D s a U x Z j)
include h

theorem other (hi : G.Touched η s (closure U) i) :
    ¬Controller (G.component D s x) i := fun hc => h.high (h.thin i j hc h.control ▸ hi)

theorem solo : G.Solo D η s (closure U) x :=
  fun _ hi => h.book.stays.component.alone h.book.stays.fits (h.other hi)

theorem mix (hy : Fits (G.component D s x) y) (r : ℝ) :
    Fits (G.component D s x) (mixLine x y r) :=
  (h.thin.rect h.book.stays.component.nonempty).blend h.book.stays.fits hy _

theorem eligible (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hi : G.Touched η s (closure U) i) (hr : r ∈ Ico (0:ℝ) 1) :
    G.Eligible D s (mixLine x y r) i := by
  have he := (h.book.fresh id).eligible _ hi
  obtain ⟨p,hp,hi⟩ := hi
  have hv (b : A i) : G.V s (force y i b) i ≤ 0 :=
    (hi.weak (h.front.box p hp) (h.book.prices i) h.front.scene.obs.pos.le _).trans
      (hw p hp i b)
  have hm (b : A i) := ((G.multi_V s i).at_force i b).line
    (fixed_rivals h.thin h.control h.book.stays.fits hy) (Ico_subset_Icc_self hr)
  refine ⟨fun b => ?_,fun b hb => ?_⟩
  · rw [hm b]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.2.le) (he.1 b))
      (mul_nonpos_of_nonneg_of_nonpos hr.1 (hv b))
  have hn := mt (h.book.stays.component.equiv h.thin h.book.stays.fits (h.mix hy r)).mp hb
  rw [hm b]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hr.2) (he.2 b hn))
    (mul_nonpos_of_nonneg_of_nonpos hr.1 (hv b))

variable [∀ i, Nonempty (A i)]
theorem guard (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hi : G.Touched η s (closure U) i) : G.Guard s y i := by
  have ht : Tendsto (mixLine x y) (𝓝[<] 1) (𝓝 y) := by
    simpa only [mixLine_one] using (mixLine_continuous x y).continuousAt (x:=1)
      |>.continuousWithinAt (s:=Iio 1) |>.tendsto
  apply Guard.limit ht
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  exact (h.book.stays.component.alone (h.mix hy r) (h.other hi)).guard
    h.front.scene.obs.bounded.normal (h.eligible hy hw hi hr)

end Variation
end SG.Game
end
end

/-! ## GameTheory.Variation.Binding -/
section
/-! A low-player comparison that was weak at the original product is
safe throughout the variation. An originally strict one cannot bind at
a product that still contains the original supports. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i j : I} {b : A i}
  {η a : ℝ} {C : Smoothing I η} {x y : Profile A}
  {U : Set (I → ℝ)} {Z : Quotes S I} {p : I → ℝ}

namespace Variation
variable (h : G.Variation T C D s a U x Z j)
include h

theorem stable (hy : Fits (G.component D s x) y) (hi : G.Touched η s (closure U) i)
    (hf : G.Floor η s p i) (he : G.change D s p (Z i) (force x i b) i = 0) :
    G.change D s p (Z i) (force y i b) i ≤ 0 := by
  have hh := ((G.multi_change D s p (Z i) i).at_force i b).rivals
    (fixed_rivals h.thin h.control h.book.stays.fits hy)
  rw [hh]
  apply Law.upper_pos
  intro c hc
  have hu := h.book.stays.component
  exact (h.book.fresh id).pair h.solo i hi _ hf _ he j h.high _
    ((hu.force_iff (h.thin.rect hu.nonempty) h.book.stays.fits).mpr (hy.option hc))

variable [∀ i, Nonempty (A i)]
theorem strict_high (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hi : ¬ G.Touched η s (closure U) i) (hp : p ∈ closure U) :
    G.Strict D s p (Z i) y i := by
  have hf := h.front
  have hs := h.book.stays.component.stays hy
  intro b hb
  exact hf.high (fun hh => hi (hh.mono subset_closure)) hs (h.book.prices i) (h.cheap i)
    (fun _ hh => h.guard hy hw (hh.mono subset_closure)) hb
    (fun q hq => hw q (subset_closure hq) i b) hp
    ((hw p hp).cap hs hf.scene.obs.pos.le hf.live (hf.box _ hp) h.book.prices)

theorem binding (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hex : Extends y x) (hi : G.Touched η s (closure U) i)
    (hb : ¬ G.Stays D s (force y i b)) (hp : G.Floor η s p i)
    (he : G.change D s p (Z i) (force y i b) i = 0) :
    G.change D s p (Z i) (force x i b) i = 0 := by
  have hf := h.front
  have hs := h.book.stays.component.stays hy
  obtain ⟨u,hu,hu',hm⟩ := (h.touch i hi).minimum hf.basin
  have ht := (hw u (subset_closure hu)).cap hs hf.scene.obs.pos.le hf.live
    (hf.box _ (subset_closure hu)) h.book.prices
  have he' := (G.change_same D s (Z i) (force y i b) (hu'.trans hp.symm)).trans he
  have hr (t : S) := hf.rigid (t:=t) hu hu' hm hs ht (h.book.prices i)
    (h.book.cost i _ (subset_closure hu) hu')
    (fun _ hh => h.guard hy hw (hh.mono subset_closure)) hb he'
  apply sub_eq_zero.mpr
  let q := G.trans s (force x i b)
  change q.avg (fun t => fill D p (Z i) t i) = p i
  refine (q.cong (g:=fun _ => p i) ?_).trans (q.const _)
  intro t ht'
  by_cases ho : t ∈ D
  · rw [fill_in ho]
  have hh := hr t ho (G.trans_extends s (hex.force i b) ht')
  rw [fill_out ho,hh.2.1]
  exact hu'.trans hp.symm

theorem holds (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y) :
    G.Holds D η s (closure U) Z y :=
  fun i => ⟨fun _ hp => hw _ hp i,fun hi _ hp => h.strict_high hy hw hi hp,h.guard hy hw⟩

end Variation
end SG.Game
end
end

/-! ## GameTheory.Variation.All -/
section
/-! First equality by relative clopenness on the half-open interval,
followed by the closed weak inequalities at the endpoint. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {T D : Set S} {s : S} {i j : I}
  {η a : ℝ} {C : Smoothing I η} {x y : Profile A}
  {U : Set (I → ℝ)} {Z : Quotes S I} {m : Prop}

namespace Variation
variable (h : G.Variation T C D s a U x Z j)
include h

theorem test_near (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hex : Extends y x) (i : I) (b : A i) :
    ∀ᶠ z in 𝓝 y, Fits (G.component D s x) z → ∀ p ∈ closure U,
      G.change D s p (Z i) (force z i b) i ≤ 0 := by
  by_cases hb : G.Stays D s (force y i b)
  · refine Eventually.of_forall fun z hz p _ => ?_
    have hh := (h.book.stays.component.equiv h.thin hy hz).mp hb
    rw [hh.zero]; exact le_rfl
  obtain ⟨v,hv⟩ := anchor_exists h.front.scene h.front.basin.close
    h.front.basin.nonempty.closure s i
  have hh : ∀ᶠ z in 𝓝 y, Fits (G.component D s x) z →
      G.change D s v (Z i) (force z i b) i ≤ 0 := by
    rcases (hw v hv.mem i b).eq_or_lt with he|he
    · have hi : G.Touched η s (closure U) i := by
        by_contra hn
        exact (h.strict_high hy hw hn hv.mem b hb).ne he
      have hf := hv.touched (h.front.basin.box hv.mem) hi
      exact Eventually.of_forall fun _ hz => h.stable hz hi hf (h.binding hy hw hex hi hb hf he)
    have ht := tendsto_pi_nhds.mp (G.change_limit D s (tendsto_const_nhds (x:=v))
      (tendsto_const_nhds (x:=Z i)) (force_limit
        (tendsto_id : Tendsto id (𝓝 y) (𝓝 y)) i b)) i
    exact (ht.eventually (gt_mem_nhds he)).mono fun _ hz _ => hz.le
  exact hh.mono fun _ hz h' _ hp => (G.change_le D s _ _ (hv.small _ hp)).trans (hz h')

theorem near (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hex : Extends y x) :
    ∀ᶠ z in 𝓝 y, Fits (G.component D s x) z → G.Weak D s (closure U) Z z := by
  have hh : ∀ᶠ z in 𝓝 y, ∀ i b, Fits (G.component D s x) z → ∀ p ∈ closure U,
      G.change D s p (Z i) (force z i b) i ≤ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr (h.test_near hy hw hex i)
  exact hh.mono fun _ he hz _ hp i b => he i b hz _ hp

theorem all (hy : Fits (G.component D s x) y) : G.Holds D η s (closure U) Z y := by
  let P := fun r => G.Weak D s (closure U) Z (mixLine x y r)
  have hc : IsClosed {r | P r} := (G.weak_closed D s (closure U) Z).preimage (mixLine_continuous x y)
  have ht : Part (· ∈ Ico (0:ℝ) 1) P := by
    intro r hr
    by_cases hp : P r
    · have hn := h.near (h.mix hy r) hp (mixLine_extends x y hr)
      filter_upwards [(mixLine_continuous x y).continuousAt.eventually hn] with t hh
      exact fun _ => iff_of_true (hh (h.mix hy t)) hp
    filter_upwards [hc.isOpen_compl.mem_nhds hp] with t hh
    exact fun _ => iff_of_false hh hp
  have h₀ : P 0 := by
    rw [show P 0 = G.Weak D s (closure U) Z x by simp [P]]
    exact fun _ hp => h.book.base.best hp
  have hp : Ico (0:ℝ) 1 ⊆ {r | P r} := fun _ hr => ht.connected isPreconnected_Ico
    (fun _ h => h) ⟨le_rfl,zero_lt_one⟩ hr h₀
  have h₁ : P 1 := closure_minimal hp hc (by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩)
  apply h.holds hy
  simpa only [P,mixLine_one] using h₁

end Variation

theorem Book.widen (h : G.Book T C D s (closure U) x Z m)
    (hf : G.Front T C D s a U) (hz : ∀ i, G.Cheaper T C D a (Z i))
    (hn : ∀ i, G.Touched η s (closure U) i → G.Touched η s U i)
    (ht : Thin (G.component D s x)) : G.Book T C D s (closure U) x Z True := by
  by_cases hm : m
  · rwa [← eq_true hm]
  rw [eq_false hm] at h
  refine ⟨h.stays,h.prices,h.cost,?_,fun h => (h trivial).elim,fun _ => ht⟩
  intro y hy
  rcases hy with rfl|⟨_,⟨j,hj,hh⟩,he⟩
  · exact h.base
  exact Variation.all ⟨hf,h,hz,hn,ht,hj,hh⟩ he

end SG.Game
end
end

/-! ## GameTheory.Track.Data -/
section
/-! A run of the sublevel argument has fixed reference points and labels.
A crew records the currently retained states, representatives, price
lists, and the discounts needed if a merger has occurred. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]

structure Run (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] where
  H : Set S
  u : I → ℝ
  w : ℝ
  top : ℝ
  r : S → I → ℝ
  L : Labels S A
  X : Reps S A
  δ : ℝ → S → I → ℝ

structure Crew (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] where
  D : Set S
  X : Reps S A
  δ : ℝ → S → I → ℝ
  Z : S → Set (Joint A) → Quotes S I
  merged : Prop

def Run.initial (R : Run S A) : Crew S A :=
  ⟨R.H,R.X,R.δ,fun _ _ _ => R.r,False⟩

def Crew.restrict (P : Crew S A) (E : Set S) (F : S → I → I → ℝ) : Crew S A :=
  ⟨E,P.X,P.δ,fun s B => reprice P.D (F s) (P.Z s B),P.merged⟩

namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

structure Seed (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A) : Prop where
  scene : G.Scene T C
  valid : G.Valid T R.H
  lt : R.w < R.top
  ref : ∀ s ∈ R.H, R.r s = R.u
  value : ∀ s ∈ R.H, G.W T C s R.u = R.w
  pit : ∀ s ∈ R.H, G.Pit T C R.H s R.u R.r
  min : ∀ s ∈ R.H, ∀ v ∈ G.basin T C s R.top R.u, R.w ≤ G.W T C s v
  endLevel : ∀ s ∈ R.H, (∀ v ∈ G.innerBox s η, G.W T C s v < R.top) ∨
    ∃ p ∈ G.innerBox s η, G.W T C s p = R.top ∧ G.Critical T C s p
  rates : G.Rates T R.δ
  list : ∀ s ∈ R.H, ¬G.Marked T s → (R.L s).Nonempty
  label : ∀ s B, G.Uses T R.H R.L s B → G.Cell R.H s B ∧ Fits B (R.X s B)
  source : ∀ s B, G.Uses T R.H R.L s B → G.Source T C R.H R.δ s (R.X s B)
  deter : ∀ s B, G.Uses T R.H R.L s B → G.Deter R.H s R.u R.r (R.X s B)

def Access (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (D : Set S) (a : ℝ) (z : S → I → ℝ) :=
  ∀ t ∈ Tᶜ, t ∉ D → z t ∈ G.basin T C t a (R.r t)

def HistoryRank (G : Game S A) (T : Set S) (R : Run S A) (P : Crew S A) :=
  ¬P.merged → (∀ s B, G.Uses T P.D R.L s B → P.X s B = R.X s B) ∧
    ∀ E ⊆ P.D, ∀ x, (∀ s ∈ E, ∃ B, G.Uses T P.D R.L s B ∧ P.X s B = x s) →
      G.Ranking E P.D x → G.Ranking E R.H x

structure Record (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) : Prop where
  sub : P.D ⊆ R.H
  listed : G.Listed T P.D R.L P.X
  rates : G.Rates T P.δ
  fits : ∀ s B, G.Uses T P.D R.L s B → Fits B (P.X s B)
  source : ∀ s B, G.Uses T P.D R.L s B → G.Source T C P.D P.δ s (P.X s B)
  rank : G.HistoryRank T R P

structure Packet (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (K : Set (I → ℝ)) : Prop extends G.Record T C R P where
  lt : a < R.top
  here : R.u ∈ K
  island : ∀ s ∈ P.D, G.Island T C s a K
  equal : ∀ v ∈ K, ∀ s ∈ P.D, ∀ t ∈ P.D, G.W T C s v = G.W T C t v
  book : ∀ s B, G.Uses T P.D R.L s B → G.Book T C P.D s K (P.X s B) (P.Z s B) P.merged
  access : ∀ s B, G.Uses T P.D R.L s B → ∀ i b, a < b → G.Access T C R P.D b (P.Z s B i)

structure Track (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (K : Set (I → ℝ)) : Prop extends G.Packet T C R P a K where
  web : G.Web T P.D R.L P.X
  aligned : ∀ v ∈ K, G.Aligned P.D η v

structure Band (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (U : Set (I → ℝ)) : Prop extends G.Record T C R P where
  le : a ≤ R.top
  here : R.u ∈ U
  web : G.Web T P.D R.L P.X
  front : ∀ s ∈ P.D, G.Front T C P.D s a U
  aligned : ∀ v ∈ closure U, G.Aligned P.D η v
  touched : ∀ s ∈ P.D, ∀ i, G.Touched η s (closure U) i → G.Touched η s U i
  book : ∀ s B, G.Uses T P.D R.L s B →
    G.Book T C P.D s (closure U) (P.X s B) (P.Z s B) P.merged
  access : ∀ s B, G.Uses T P.D R.L s B → ∀ i, G.Access T C R P.D a (P.Z s B i)

omit [∀ i, Nonempty (A i)] in
theorem Access.cheap (h : G.Access T C R D a z) : G.Cheaper T C D a z :=
  fun _ ht hn => (well_sub (h _ ht hn)).2

omit [∀ i, Nonempty (A i)] in
theorem Access.mono (h : G.Access T C R D a z) (ha : a ≤ b) : G.Access T C R D b z :=
  fun _ ht hn => well_mono ha (h _ ht hn)

theorem Packet.box (h : G.Packet T C R P a K) (hv : v ∈ K) : G.InAll P.D η v :=
  fun _ hs => (h.island _ hs).box hv

theorem Seed.refBound (h : G.Seed T C R) (ht : t ∈ Tᶜ) : G.W T C t (R.r t) ≤ R.w := by
  by_cases hh : t ∈ R.H
  · rw [h.ref _ hh,h.value _ hh]
  obtain ⟨s,hs⟩ := h.valid.nonempty
  exact ((h.pit s hs).cheap _ ht hh).le.trans_eq (h.value s hs)

end Game
end SG
end
end

/-! ## GameTheory.Track.Bottom -/
section
/-! Restriction to a bottom component and its effect on the selection history. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

omit [∀ i, Nonempty (A i)] in
theorem Access.fill (h : G.Access T C R D a z)
    (hv : ∀ t ∈ D, v ∈ G.basin T C t a (R.r t)) (E : Set S) :
    G.Access T C R E a (fill D v z) := by
  intro t ht _
  by_cases hd : t ∈ D
  · rw [fill_in hd]; exact hv _ hd
  rw [fill_out hd]; exact h _ ht hd

theorem Record.restrict (h : G.Record T C R P) {F : S → I → I → ℝ}
    (he : E ⊆ P.D) (hl : G.Listed T E R.L P.X)
    (hr : ∀ D ⊆ E, ∀ x, (∀ s ∈ D, ∃ B, G.Uses T E R.L s B ∧ P.X s B = x s) →
      G.Ranking D E x → G.Ranking D P.D x) : G.Record T C R (P.restrict E F) := by
  refine ⟨he.trans h.sub,hl,h.rates,fun _ _ hu => h.fits _ _ (hu.mono he),
    fun _ _ hu => (h.source _ _ (hu.mono he)).sub he,?_⟩
  intro hn
  obtain ⟨hx,hk⟩ := h.rank hn
  refine ⟨fun _ _ hu => hx _ _ (hu.mono he),?_⟩
  intro D hd x hs hh
  apply hk D (hd.trans he) x _ (hr D hd x hs hh)
  intro s hs'
  obtain ⟨B,hb,heq⟩ := hs s hs'
  exact ⟨B,hb.mono he,heq⟩

theorem Packet.bottom (h : G.Packet T C R P a K) (H : G.Seed T C R)
    (he : G.Sink T P.D R.L P.X E) {F : S → I → I → ℝ}
    (ha : ∀ s i, G.Anchor T C s K i (F s i)) :
    G.Packet T C R (P.restrict E F) a K := by
  have hr := h.toRecord.restrict (F:=F) he.sub (he.web h.listed).toListed
    (fun _ hd _ hs hh => he.ranking hd hh hs)
  refine ⟨hr,h.lt,h.here,fun _ hs => h.island _ (he.sub hs),
    fun _ hv _ hs _ ht => h.equal _ hv _ (he.sub hs) _ (he.sub ht),?_,?_⟩
  · intro s B hu
    exact (h.book _ _ (hu.mono he.sub)).bottom h.listed.live (he.sub hu.1)
      (he.preserves hu) he.sub (fun _ hv => h.box hv)
      (fun _ hv _ ht => h.equal _ hv _ ht _ (he.sub hu.1)) (ha s)
  intro s B hu i b hb
  apply (h.access _ _ (hu.mono he.sub) i b hb).fill
  intro t ht
  rw [H.ref t (h.sub ht)]
  exact ((h.island t ht).larger H.scene h.here hb).2 (ha s i).mem

theorem Packet.agree (h : G.Packet T C R P a K) (H : G.Seed T C R)
    (hw : G.Web T P.D R.L P.X) (hv : v ∈ K) : G.Agrees T C P.D v :=
  hw.agrees H.scene.obs C (h.box hv) fun _ _ hu =>
    (h.book _ _ hu).cap H.scene.obs hw.live hv (h.box hv)

theorem Packet.select (h : G.Packet T C R P a K) (H : G.Seed T C R)
    (ha : ∀ D ⊆ P.D, ∀ v ∈ K, G.Agrees T C D v → G.Aligned D η v) :
    ∃ Q, Q.D ⊆ P.D ∧ G.Track T C R Q a K := by
  obtain ⟨s,hs⟩ := h.listed.nonempty
  choose F hf using fun s i => anchor_exists H.scene (h.island _ hs).compact ⟨_,h.here⟩ s i
  obtain ⟨E,he⟩ := h.listed.sink
  have hh := h.bottom H he hf
  have hw := he.web h.listed
  exact ⟨_,he.sub,hh,hw,fun v hv => ha E he.sub v hv (hh.agree H hw hv)⟩

theorem Packet.trim (h : G.Packet T C R P a K) (H : G.Seed T C R)
    (ha : ∀ v ∈ K, G.Aligned P.D η v) : ∃ Q, Q.D ⊆ P.D ∧ G.Track T C R Q a K :=
  h.select H (fun _ hd _ hv _ => (ha _ hv).sub hd)

theorem Track.patch (h : G.Track T C R P a K) (H : G.Seed T C R) :
    G.Patch T C P.D a K :=
  ⟨h.island,h.aligned,fun _ hv => h.agree H h.web hv⟩

end Game
end SG
end
end

/-! ## GameTheory.Track.Start -/
section
/-! The first retained set. Only after restriction do we need the costs to agree near the initial point. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

namespace Seed
variable (h : G.Seed T C R)
include h

theorem prices : G.Prices T η R.r := by
  obtain ⟨s,hs⟩ := h.valid.nonempty
  exact (h.pit s hs).prices

theorem box (hs : s ∈ R.H) : R.u ∈ G.innerBox s η :=
  (h.pit s hs).box _ hs

theorem basin (hs : s ∈ R.H) (hl : R.w < a) :
    G.Basin T C s a (G.basin T C s a R.u) :=
  h.scene.basin ⟨h.box hs,(h.value _ hs).trans_lt hl⟩

theorem packet : G.Packet T C R R.initial R.w {R.u} := by
  have hr : G.Record T C R R.initial :=
    ⟨Subset.rfl,⟨h.valid,h.list,fun _ _ hu => (h.deter _ _ hu).stays⟩,h.rates,
      fun _ _ hu => (h.label _ _ hu).2,h.source,fun _ => ⟨fun _ _ _ => rfl,
        fun _ _ _ _ hh => hh⟩⟩
  refine ⟨hr,h.lt,mem_singleton _,?_,?_,?_,?_⟩
  · intro s hs
    rw [← h.value _ hs]
    exact h.scene.start (h.box hs) (h.pit _ hs).least
  · rintro y hy s hs t ht
    obtain rfl := mem_singleton_iff.mp hy
    exact (h.value s hs).trans (h.value t ht).symm
  · intro s B hu
    exact (h.pit _ hu.1).book (h.deter _ _ hu) (h.source _ _ hu)
  intro s B hu i b hb t ht _
  exact well_self ⟨h.prices.live t ht,(h.refBound ht).trans_lt hb⟩

theorem align (hd : D ⊆ R.H) (ha : G.Agrees T C D R.u) : G.Aligned D η R.u := by
  intro s hs i hi t ht
  have hc := (h.pit _ (hd ht)).critical
  have hg := h.scene.generic.transverse (inner_grid (h.box (hd hs)))
    (Constrained.stationary (h.pit s (hd hs)).critical) i (fun h' => hi.not_gt h'.1)
  have hl : G.level t i - η/8 ≤ R.u i := (h.box (hd ht)).1 i
  rcases hl.eq_or_lt with hl|hl
  · unfold Floor at hi; linarith
  apply (hg _).elim
  unfold grad
  rw [(ha _ hs _ ht).fderiv_eq]
  exact le_antisymm (hc.minus i hl) (hc.plus i (hi.below h.scene.obs))

theorem start : ∃ P, G.Track T C R P R.w {R.u} := by
  obtain ⟨P,_,hp⟩ := h.packet.select h (fun D hd v hv => by
    obtain rfl := mem_singleton_iff.mp hv
    exact h.align hd)
  exact ⟨P,hp⟩

theorem noFirst (hs : s ∈ R.H) (hf : G.First T C s a U p i) : a ≠ R.top := by
  rintro rfl
  rcases h.endLevel s hs with hl|⟨v,hv,hh,hc⟩
  · exact hf.level.not_lt (hl _ (hf.basin.box hf.here))
  exact hf.excludes h.scene (hc.special hv) hh hc EventuallyEq.rfl

end Seed

end Game
end SG
end
end

/-! ## GameTheory.Track.Accept -/
section
/-! An accepted level keeps the common component, all earlier points at low cost, the old face list and the same weak tests. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

def CheckAt (G : Game S A) (T : Set S) (η : ℝ) (R : Run S A) (P : Crew S A)
    (K : Set (I → ℝ)) (v : I → ℝ) :=
  (∀ s ∈ P.D, ∀ i, G.Floor η s v i → G.Touched η s K i) ∧
    (∀ s B, G.Uses T P.D R.L s B → v ∈ G.innerBox s η →
      G.Tests P.D η s K (P.X s B) (P.Z s B) P.merged v)

structure Accept (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (K : Set (I → ℝ)) (b : ℝ) (U : Set (I → ℝ)) : Prop where
  lt : a < b
  le : b ≤ R.top
  sub : K ⊆ U
  basin : ∀ s ∈ P.D, G.Basin T C s b U
  old : ∀ s ∈ P.D, ∀ v ∈ U, G.W T C s v ≤ a → v ∈ K
  check : ∀ v ∈ U, G.CheckAt T η R P K v

omit [∀ i, Nonempty (A i)] in
theorem check_near (hb : ∀ s B, G.Uses T P.D R.L s B →
    G.Book T C P.D s K (P.X s B) (P.Z s B) P.merged)
    (hv : v ∈ K) : ∀ᶠ y in 𝓝 v, G.CheckAt T η R P K y := by
  apply Eventually.and
  · exact (Set.toFinite P.D).eventually_all.mpr fun s _ => G.touched_near s η hv
  apply eventually_all.mpr
  intro s
  apply eventually_all.mpr
  intro B
  by_cases hu : G.Uses T P.D R.L s B
  · exact ((hb s B hu).near hv).mono fun _ hh _ => hh
  exact Eventually.of_forall fun _ h => (hu h).elim

theorem Track.extend (h : G.Track T C R P a K) (H : G.Seed T C R) :
    ∃ b U, G.Accept T C R P a K b U := by
  obtain ⟨b,⟨U,hu,hc⟩,hb⟩ := (((h.patch H).grow h.web.nonempty H.scene h.here
    (fun _ hv => check_near h.book hv)).and (Ioc_mem_nhdsGT h.lt)).exists
  exact ⟨b,U,hu.lt,hb.2,hu.sub,hu.basin,fun _ hs _ hv => hu.old _ hs _ (subset_closure hv),
    fun _ hv => hc _ (subset_closure hv)⟩

namespace Accept
variable (g : G.Accept T C R P a K b U)
include g

omit [∀ i, Nonempty (A i)] in
theorem box (hv : v ∈ closure U) : G.InAll P.D η v :=
  fun _ hs => (g.basin _ hs).box hv

omit [∀ i, Nonempty (A i)] in
theorem touched (hs : s ∈ P.D) (hi : G.Touched η s U i) : G.Touched η s K i := by
  obtain ⟨p,hp,hh⟩ := hi
  exact (g.check _ hp).1 _ hs _ hh

omit [∀ i, Nonempty (A i)] in
theorem tests (hu : G.Uses T P.D R.L s B) (hv : v ∈ U) :
    G.Tests P.D η s K (P.X s B) (P.Z s B) P.merged v :=
  (g.check _ hv).2 _ _ hu (g.basin s hu.1 |>.sub hv).1

variable (h : G.Track T C R P a K) (H : G.Seed T C R)
include h H

theorem agree (hv : v ∈ closure U) : G.Agrees T C P.D v := by
  apply h.web.agrees H.scene.obs C (g.box hv)
  intro s B hu
  have hh := h.book _ _ hu
  exact (BestAt.close (fun _ hy => g.tests hu hy _ family_self) hv).cap hh.stays
    H.scene.obs.pos.le h.web.live (g.box hv) hh.prices

theorem front (hs : s ∈ P.D) : G.Front T C P.D s b U :=
  ⟨H.scene,h.web.live,hs,g.basin _ hs,fun _ hv => g.box hv,
    fun _ hv _ ht => (g.agree h H hv _ ht _ hs).eq_of_nhds⟩

theorem rim (hu : G.Uses T P.D R.L s B) :
    G.Rim T C P.D s U (P.X s B) (P.Z s B) P.merged :=
  (h.book _ _ hu).rim (g.front h H hu.1) g.sub (h.island _ hu.1).bound (g.old _ hu.1)
    (fun _ => g.touched hu.1) (fun i => (h.access _ _ hu i b g.lt).cheap)
    (fun _ hv => g.tests hu hv)

end Accept

end Game
end SG
end
end

/-! ## GameTheory.Track.Sup -/
section
/-! Every point of the strict sublevel at the supremum already belongs to an accepted component. No monotonicity of the set of accepted levels is assumed. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

theorem Track.maximum (h : G.Track T C R P a K) (H : G.Seed T C R) :
    ∃ b U, G.Accept T C R P a K b U ∧
      ∀ c V, G.Accept T C R P a K c V → c ≤ b := by
  let W := {b | ∃ U, G.Accept T C R P a K b U}
  let b := sSup W
  obtain ⟨c,V,g⟩ := h.extend H
  have hc : c ∈ W := ⟨V,g⟩
  have hn : W.Nonempty := ⟨c,hc⟩
  have hu : ∀ r ∈ W, r ≤ R.top := by
    rintro _ ⟨_,hr⟩; exact hr.le
  have hb : BddAbove W := ⟨_,fun _ hr => hu _ hr⟩
  have hm (r Y) (hr : G.Accept T C R P a K r Y) : r ≤ b := le_csSup hb ⟨Y,hr⟩
  have hs (t) (ht : t ∈ P.D) (r Y) (hr : G.Accept T C R P a K r Y) :
      Y ⊆ G.basin T C t b R.u := by
    rw [(hr.basin t ht).eq (hr.sub h.here)]
    exact well_mono (hm _ _ hr)
  have hi (t) (ht : t ∈ P.D) : R.u ∈ G.below T C t b :=
    ⟨h.box h.here _ ht,((h.island _ ht).bound _ h.here).trans_lt (g.lt.trans_le (hm _ _ g))⟩
  have hh (t) (ht : t ∈ P.D) {v} (hv : v ∈ G.basin T C t b R.u) :
      ∃ r Y, G.Accept T C R P a K r Y ∧ v ∈ Y := by
    obtain ⟨l,hl,hv'⟩ := (H.scene.basin (hi _ ht)).smaller (well_self (hi _ ht)) hv
    obtain ⟨r,⟨Y,hr⟩,hh⟩ := exists_lt_of_lt_csSup hn hl
    refine ⟨r,Y,hr,?_⟩
    rw [(hr.basin t ht).eq (hr.sub h.here)]
    exact well_mono hh.le hv'
  obtain ⟨s,ht⟩ := h.web.nonempty
  let U := G.basin T C s b R.u
  have he (t) (ht' : t ∈ P.D) : U = G.basin T C t b R.u := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨r,Y,hr,hy⟩ := hh s ht hv
      exact hs t ht' _ _ hr hy
    intro v hv
    obtain ⟨r,Y,hr,hy⟩ := hh t ht' hv
    exact hs s ht _ _ hr hy
  refine ⟨b,U,⟨g.lt.trans_le (hm _ _ g),csSup_le hn hu,g.sub.trans (hs _ ht _ _ g),
    ?_,?_,?_⟩,hm⟩
  · intro t ht'
    rw [he t ht']; exact H.scene.basin (hi t ht')
  · intro t ht' v hv hv'
    obtain ⟨r,Y,hr,hy⟩ := hh s ht hv
    exact hr.old _ ht' _ hy hv'
  intro v hv
  obtain ⟨r,Y,hr,hy⟩ := hh s ht hv
  exact hr.check v hy

end Game
end SG
end
end

/-! ## GameTheory.Track.Band -/
section
/-! An interval ends at a new floor, a meeting, or the designated end level. In every other case a neighborhood of the closure would allow further growth. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

namespace Accept
variable (g : G.Accept T C R P a K b U) (h : G.Track T C R P a K) (H : G.Seed T C R)
include g h

theorem shared (hs : s ∈ P.D) (hi : G.Touched η s U i) (ht : t ∈ P.D) :
    G.level s i = G.level t i := by
  obtain ⟨x,hx,hf⟩ := g.touched hs hi
  exact h.aligned _ hx _ hs _ hf _ ht

include H

theorem band (hn : ∀ s ∈ P.D, ∀ p i, ¬G.First T C s b U p i) :
    G.Band T C R P b U := by
  have hd (s) (hs : s ∈ P.D) (i) (hi : G.Touched η s (closure U) i) :
      G.Touched η s U i := by
    obtain ⟨p,hp,hf⟩ := hi
    exact by_contra fun hh => hn s hs _ _ ⟨g.basin _ hs,hp,hf,hh⟩
  exact ⟨h.toRecord,g.le,g.sub h.here,h.web,fun _ hs => g.front h H hs,
    fun _ hv _ hs _ hf _ ht => g.shared h hs (hd _ hs _ ⟨_,hv,hf⟩) ht,hd,
    fun _ _ hu => (g.rim h H hu).close (hd _ hu.1),
    fun _ _ hu i => h.access _ _ hu i _ g.lt⟩

theorem beyond (hb : G.Band T C R P b U) (hl : b < R.top)
    (hn : ∀ s ∈ P.D, ∀ V p, ¬G.Meets T C s b U V p) :
    ∃ c V, b < c ∧ G.Accept T C R P a K c V := by
  have hp : G.Patch T C P.D b (closure U) :=
    ⟨fun _ hs => H.scene.single (g.basin _ hs) (hn _ hs),hb.aligned,
      fun _ hv => g.agree h H hv⟩
  obtain ⟨c,⟨V,hv,hc⟩,hc'⟩ := ((hp.grow h.web.nonempty H.scene (subset_closure hb.here)
    (fun _ hx => check_near hb.book hx)).and (Ioc_mem_nhdsGT hl)).exists
  have hm (s) (hs : s ∈ P.D) (i) (hi : G.Touched η s (closure U) i) :=
    g.touched hs (hb.touched _ hs _ hi)
  refine ⟨c,V,hv.lt,g.lt.trans hv.lt,hc'.2,(g.sub.trans subset_closure).trans hv.sub,
    hv.basin,?_,?_⟩
  · intro s hs x hx hw
    have hl' := hw.trans_lt g.lt
    have hh := hv.old _ hs _ (subset_closure hx) hl'.le
    exact g.old _ hs _ ((g.basin _ hs).lower hh hl') hw
  intro x hx
  have hh := hc _ (subset_closure hx)
  exact ⟨fun _ hs _ hf => hm _ hs _ (hh.1 _ hs _ hf),
    fun _ _ hu hy _ hz => hh.2 _ _ hu hy _ (family_mono Subset.rfl (hm _ hu.1) hz)⟩

end Accept

theorem Band.agree (h : G.Band T C R P b U) (hv : v ∈ closure U) :
    G.Agrees T C P.D v := by
  obtain ⟨s,hs⟩ := h.web.nonempty
  have hf := h.front s hs
  exact h.web.agrees hf.scene.obs C (hf.box _ hv)
    fun _ _ hu => (h.book _ _ hu).cap hf.scene.obs h.web.live hv (hf.box _ hv)

theorem Band.lower (h : G.Band T C R P b U) (H : G.Seed T C R) : R.w < b := by
  obtain ⟨s,hs⟩ := h.web.nonempty
  exact (H.value _ (h.sub hs)).symm.trans_lt ((h.front _ hs).basin.sub h.here).2

theorem Band.widen (h : G.Band T C R P b U) (hu : G.Uses T P.D R.L s B)
    (ht : Thin (G.component P.D s (P.X s B))) :
    G.Book T C P.D s (closure U) (P.X s B) (P.Z s B) True :=
  (h.book _ _ hu).widen (h.front _ hu.1) (fun i => (h.access _ _ hu i).cheap)
    (h.touched _ hu.1) ht

end Game
end SG
end
end

/-! ## GameTheory.Track.Cut -/
section
/-! When a new floor is reached retain precisely the states maximizing its level and then a bottom component. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

namespace Accept
variable (g : G.Accept T C R P a K b U)
include g

omit [∀ i, Nonempty (A i)] in
theorem highest (hs : s ∈ P.D) (hf : G.First T C s b U p i) :
    ∃ E, G.Highest P.D E i ∧ E.Nonempty ∧ ∀ t ∈ E, G.First T C t b U p i := by
  let E := {t ∈ P.D | G.level t i = G.level s i}
  refine ⟨E,⟨fun _ ht => ht.1,?_⟩,⟨s,hs,rfl⟩,?_⟩
  · rintro t ⟨ht,he⟩ r hr
    rw [he]
    refine ⟨?_,fun hh => ⟨hr,hh⟩⟩
    have hh : G.level r i - η/8 ≤ G.level s i - η/8 :=
      ((g.box hf.here _ hr).1 i).trans_eq hf.floor
    linarith
  rintro t ⟨ht,he⟩
  refine ⟨g.basin _ ht,hf.here,by rw [Floor,he]; exact hf.floor,?_⟩
  rintro ⟨y,hy,hh⟩
  exact hf.fresh ⟨y,hy,by rw [Floor,← he]; exact hh⟩

variable (h : G.Track T C R P a K) (H : G.Seed T C R)
include h H

theorem single (hs : s ∈ P.D) (hf : G.First T C s b U p i) (ht : t ∈ P.D) :
    G.Island T C t b (closure U) := by
  apply H.scene.single (g.basin _ ht)
  intro V v hm
  exact hf.excludes H.scene (H.scene.meeting hm) hm.level (hm.critical (H.scene.regular t))
    (g.agree h H hf.here s hs t ht)

theorem align (he : G.Highest P.D E i) (hf : ∀ s ∈ E, G.First T C s b U p i)
    (hv : v ∈ closure U) : G.Aligned E η v := by
  intro s hs j hj t ht
  by_cases hh : G.Touched η s U j
  · exact g.shared h (he.1 hs) hh (he.1 ht)
  have h' : G.First T C s b U v j := ⟨g.basin _ (he.1 hs),hv,hj,hh⟩
  have hi := (h'.unique H.scene (hf _ hs) EventuallyEq.rfl).2
  subst j
  exact le_antisymm (he.2 _ ht _ (he.1 hs)).1 (he.2 _ hs _ (he.1 ht)).1

theorem cut (he : G.Highest P.D E i) (hn : E.Nonempty)
    (hf : ∀ s ∈ E, G.First T C s b U p i) :
    ∃ Q, Q.D ⊆ E ∧ G.Track T C R Q b (closure U) := by
  obtain ⟨r,hr⟩ := hn
  have hr' := he.1 hr
  have hu := g.basin _ hr'
  choose F hF using fun s i => anchor_exists H.scene hu.close hu.nonempty.closure s i
  let Q := P.restrict E F
  have hd (s B) (hs : G.Uses T E R.L s B) :
      G.Book T C E s (closure U) (P.X s B) (Q.Z s B) P.merged := by
    have hh := hs.mono he.1
    exact (g.rim h H hh).highest (g.front h H hh.1) (h.source _ _ hh) (hf _ hs.1) he hs.1 (hF s)
  have hl : G.Listed T E R.L P.X :=
    ⟨h.web.toValid.highest he ⟨_,hr⟩,fun _ hs => h.web.list _ (he.1 hs),
      fun _ _ hs => (hd _ _ hs).stays⟩
  have hh : G.Record T C R Q := h.toRecord.restrict he.1 hl
    (fun _ ht _ _ hrk => hrk.highest H.scene.obs.bounded.normal he ht)
  have hi (t) (ht : t ∈ P.D) := g.single h H hr' (hf _ hr) ht
  have hc : G.Packet T C R Q b (closure U) := by
    refine ⟨hh,g.le.lt_of_ne (H.noFirst (h.sub hr') (hf _ hr)),subset_closure (g.sub h.here),
      fun _ hs => hi _ (he.1 hs),fun _ hv _ hs _ ht =>
        (g.agree h H hv _ (he.1 hs) _ (he.1 ht)).eq_of_nhds,hd,?_⟩
    intro s B hs j c hc
    apply (h.access _ _ (hs.mono he.1) j _ (g.lt.trans hc)).fill
    intro t ht
    rw [H.ref _ (h.sub ht)]
    exact ((hi _ ht).larger H.scene (subset_closure (g.sub h.here)) hc).2 (hF s j).mem
  exact hc.trim H (fun _ hv => g.align h H he hf hv)

end Accept

end Game
end SG
end
end

/-! ## GameTheory.Track.Advance -/
section
/-! First contacts consume distinct coordinates. Iterating them reaches the end or a meeting at a strictly higher stationary level. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

def untouched (G : Game S A) (D : Set S) (η : ℝ) (K : Set (I → ℝ)) :=
  {i | ∀ s ∈ D, ¬G.Touched η s K i}

theorem Accept.fewer (g : G.Accept T C R P a K b U) (h : G.Track T C R P a K)
    (he : G.Highest P.D E i) (hf : ∀ s ∈ E, G.First T C s b U p i)
    (hd : D ⊆ E) (hn : D.Nonempty) :
    (G.untouched D η (closure U)).ncard < (G.untouched P.D η K).ncard := by
  obtain ⟨s,hs⟩ := hn
  have hs' := he.1 (hd hs)
  have hh := hf s (hd hs)
  apply ncard_lt_ncard _ (Set.toFinite _)
  constructor
  · intro j hj t ht
    rintro ⟨y,hy,hy'⟩
    exact hj s hs ⟨y,subset_closure (g.sub hy),(h.aligned _ hy).floor ht hs' hy'⟩
  intro hl
  apply hl (a:=i) _ s hs ⟨p,hh.here,hh.floor⟩
  intro t ht
  rintro ⟨y,hy,hy'⟩
  exact hh.fresh ⟨y,g.sub hy,(h.aligned _ hy).floor ht hs' hy'⟩

def Finished (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A) :=
  ∃ P U, G.Band T C R P R.top U

theorem Track.advance {P : Crew S A} {a : ℝ} {K : Set (I → ℝ)} (h : G.Track T C R P a K) (H : G.Seed T C R) :
    G.Finished T C R ∨ ∃ Q b U Y p d,
      a < b ∧ b < R.top ∧ G.Band T C R Q b U ∧ G.Sides T C Q.D b U Y p d := by
  obtain ⟨b,U,g,hm⟩ := h.maximum H
  by_cases hn : ∀ s ∈ P.D, ∀ p i, ¬G.First T C s b U p i
  · have hb := g.band h H hn
    rcases g.le.eq_or_lt with he|he
    · exact Or.inl ⟨P,U,he ▸ hb⟩
    right
    by_cases ht : ∀ s ∈ P.D, ∀ V p, ¬G.Meets T C s b U V p
    · obtain ⟨c,V,hbc,hc⟩ := g.beyond h H hb he ht
      exact (hbc.not_le (hm c V hc)).elim
    push_neg at ht
    obtain ⟨s,hs,V,p,hp⟩ := ht
    obtain ⟨Y,d,hy⟩ := H.scene.sides h.web.live hs g.basin (hb.aligned p hp.here)
      (hb.agree hp.here) hp
    exact ⟨P,b,U,Y,p,d,g.lt,he,hb,hy⟩
  push_neg at hn
  obtain ⟨s,hs,p,i,hf⟩ := hn
  obtain ⟨E,he,hn,he'⟩ := g.highest hs hf
  obtain ⟨Q,hq,hh⟩ := g.cut h H he hn he'
  have hl := g.fewer h he he' hq hh.web.nonempty
  rcases Track.advance hh H with hf|⟨Q',c,V,Y,v,d,hl',hc,hb,hy⟩
  · exact Or.inl hf
  exact Or.inr ⟨Q',c,V,Y,v,d,g.lt.trans hl',hc,hb,hy⟩
termination_by (G.untouched P.D η K).ncard
decreasing_by exact hl

end Game
end SG
end
end

/-! ## GameTheory.Track.Induction -/
section
/-! Nested inductions. The recursive call has a smaller end level. After it returns the current run resumes at a strictly later stationary level. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

def Crossing (G : Game S A) (T : Set S) (C : Smoothing I η) :=
  ∀ R P a U Y p d, G.Seed T C R → G.Band T C R P a U →
    G.Sides T C P.D a U Y p d → a < R.top →
    (∀ R' : Run S A, G.Seed T C R' → R'.top = a → G.Finished T C R') →
    ∃ Q K, G.Track T C R Q a K

theorem Track.finish (H : G.Seed T C R) (hx : G.Crossing T C)
    (ih : ∀ R' : Run S A, G.Seed T C R' → R'.top ∈ G.levels T C → R'.top < R.top →
      G.Finished T C R') {P : Crew S A} {a : ℝ} {K : Set (I → ℝ)}
    (h : G.Track T C R P a K) : G.Finished T C R := by
  rcases h.advance H with hf|⟨Q,b,U,Y,p,d,hl,hb,hq,hy⟩
  · exact hf
  obtain ⟨s,hs⟩ := hq.web.nonempty
  have he := hy.meet s hs
  have hn := (H.scene.meeting he).level (hy.box _ hs) he.level
  obtain ⟨P',K',hp⟩ := hx R Q b U Y p d H hq hy hb
    (fun _ hr heq => ih _ hr (by rw [heq]; exact hn) (heq.trans_lt hb))
  have hlt : (G.levels T C ∩ Ioi b).ncard < (G.levels T C ∩ Ioi a).ncard := by
    apply ncard_lt_ncard _ (H.scene.levels.inter_of_left _)
    exact ⟨inter_subset_inter_right _ (Ioi_subset_Ioi hl.le),
      fun hh => lt_irrefl b (hh (show b ∈ G.levels T C ∩ Ioi a from ⟨hn,hl⟩)).2⟩
  exact Track.finish H hx ih hp
termination_by (G.levels T C ∩ Ioi a).ncard
decreasing_by exact hlt

theorem Seed.finish (hx : G.Crossing T C) {R : Run S A} (H : G.Seed T C R) :
    G.Finished T C R := by
  obtain ⟨P,hp⟩ := H.start
  apply Track.finish H hx _ hp
  intro R' hr hn hl
  have hlt : (G.levels T C ∩ Iio R'.top).ncard < (G.levels T C ∩ Iio R.top).ncard := by
    apply ncard_lt_ncard _ (H.scene.levels.inter_of_left _)
    exact ⟨inter_subset_inter_right _ (Iio_subset_Iio hl.le),
      fun hh => lt_irrefl R'.top (hh (show R'.top ∈ G.levels T C ∩ Iio R.top from ⟨hn,hl⟩)).2⟩
  exact Seed.finish hx hr
termination_by (G.levels T C ∩ Iio R.top).ncard
decreasing_by exact hlt

end Game
end SG
end
end

/-! ## GameTheory.Track.Global -/
section
/-! Application of the nested induction above the maximum of all costs. Every lower face is now attained. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {x : S → Profile A} {u : ℝ → S → Profile A} {w : ℝ}

theorem Band.final (h : G.Band T C R P R.top U)
    (hr : R.H = Tᶜ) (hx : ∀ s B, R.X s B = x s)
    (ha : ∀ s, ∀ v ∈ G.innerBox s η, G.W T C s v < R.top) :
    G.FinalData T C x := by
  have hl (s) (hs : s ∈ P.D) : G.low s η ∈ U := by
    have hu := (h.front s hs).basin
    have hh := (hu.sub h.here).1
    have hv : G.low s η ∈ G.innerBox s η := ⟨le_rfl,hh.1.trans hh.2⟩
    exact hu.absorb hu.convex.isPreconnected
      (fun v hv => ⟨hv,ha _ _ hv⟩) h.here hh hv
  have hm (s) (hs : s ∈ P.D) (t) (ht : t ∈ P.D) : G.level s = G.level t := by
    funext i
    exact h.aligned _ (subset_closure (hl s hs)) _ hs i rfl _ ht
  have hg (s B) (hu : G.Uses T P.D R.L s B) (i) : G.Guard s (P.X s B) i :=
    ((h.book _ _ hu).base i).low ⟨_,subset_closure (hl _ hu.1),rfl⟩
  have hp := h.web.pool hm hg
  have he (s) (hs : s ∈ P.D) : ∃ B, G.Uses T P.D R.L s B := by
    have hn := h.web.ordinary hp hs
    obtain ⟨B,hb⟩ := h.web.list s hs hn
    exact ⟨B,hs,hn,hb⟩
  choose! f hf using he
  by_cases hc : P.merged
  · right
    let y := fun s => P.X s (f s)
    exact ⟨P.D,y,P.δ,hp,h.web.ready hp hg (fun _ hs => ⟨_,(hf _ hs).2.2,rfl⟩),h.rates,
      fun _ hs => h.source _ _ (hf _ hs),fun _ hs => (h.book _ _ (hf _ hs)).thin hc⟩
  obtain ⟨hy,hk⟩ := h.rank hc
  have h' (s) (hs : s ∈ P.D) : P.X s (f s) = x s := (hy _ _ (hf _ hs)).trans (hx _ _)
  left
  refine ⟨P.D,hp,h.web.ready hp hg (fun _ hs => ⟨_,(hf _ hs).2.2,h' _ hs⟩),?_⟩
  rw [← hr]
  exact hk _ Subset.rfl x (fun _ hs => ⟨_,hf _ hs,h' _ hs⟩) (G.rank_self _ _)

theorem Scene.ceiling (h : G.Scene T C) (w : ℝ) :
    ∃ a, w < a ∧ ∀ s, ∀ v ∈ G.innerBox s η, G.W T C s v < a := by
  have he (s : S) := (show IsCompact (G.innerBox s η) from isCompact_Icc).exists_isMaxOn
    ⟨_,h.obs.inner_level s⟩ (h.regular s).continuous.continuousOn
  choose p _ hp using he
  obtain ⟨M,_,hm⟩ := finite_bound (fun s => G.W T C s (p s))
  exact ⟨max w M + 1,by linarith [le_max_left w M],fun s _ hv =>
    ((hp s hv).trans (hm s)).trans_lt (by linarith [le_max_right w M])⟩

def outset (G : Game S A) (T : Set S) (v : I → ℝ) (w a : ℝ)
    (x : S → Profile A) (u : ℝ → S → Profile A) : Run S A :=
  ⟨Tᶜ,v,w,a,G.constant T v,fun s => {G.component Tᶜ s (x s)},fun s _ => x s,
    fun t => G.adaptive T t (u t)⟩

theorem Global.seed (h : G.Global T C v x u) (H : G.Scene T C)
    (hb : G.Bottom T C v w) (hl : w < a)
    (ha : ∀ s, ∀ y ∈ G.innerBox s η, G.W T C s y < a) :
    G.Seed T C (G.outset T v w a x u) := by
  refine ⟨H,Valid.global H.obs hb,hl,fun _ hs => if_neg hs,hb.value,
    fun _ hs => hb.pit H.obs hs,fun _ hs _ hy => hb.least _ hs _ (well_sub hy).1,
    fun _ _ => Or.inl (ha _),Rates.global H.obs.bounded.normal T u,
    fun _ _ _ => singleton_nonempty _,?_,?_,?_⟩
  · intro s B hu
    have he : B = G.component Tᶜ s (x s) := hu.2.2
    rw [he]; exact ⟨(h _ hu.1).stays.component,(h _ hu.1).stays.fits⟩
  · intro s B hu; exact (h _ hu.1).source
  intro s B hu; exact (h _ hu.1).deter

theorem continuation_of_crossing (G : Game S A)
    (hc : ∀ (T : Set S) (η : ℝ) (C : Smoothing I η), G.Crossing T C) :
    G.Continuation := by
  intro T η C v w x u H hg hb hx
  have hs : G.Scene T C := ⟨H,hg⟩
  obtain ⟨a,hl,ha⟩ := hs.ceiling w
  obtain ⟨P,U,hp⟩ := Seed.finish (hc T η C) (hx.seed hs hb hl ha)
  exact hp.final rfl (fun _ _ => rfl) ha

theorem uniform_of_crossing [Nonempty I] (G : Game S A)
    (hc : ∀ (F : Game S A) (T : Set S) (η : ℝ) (C : Smoothing I η), F.Crossing T C) :
    G.HasUniform :=
  G.uniform_of_continuation fun F => F.continuation_of_crossing (hc F)

end Game
end SG
end
end

/-! ## GameTheory.Meeting.Move -/
section
/-! At a critical point the guards exclude exact binding, separately for each action, at every list of prices in the prescribed components. Hence price paths may include the boundary of a box. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

omit [DecidableEq I] [Fintype I] [Fintype S] in
theorem path_product {U : S → Set (I → ℝ)}
    (h : ∀ t, JoinedIn (U t) (z t) (w t)) :
    ∃ f : Path z w, ∀ r t, f r t ∈ U t := by
  choose f hf using h
  exact ⟨Path.pi f,fun r t => hf t r⟩

namespace Band
variable (h : G.Band T C R P a U)
include h

theorem join (H : G.Seed T C R)
    (hz : G.Prices T η z) (ha : G.Access T C R P.D a z)
    (hw : G.Prices T η w) (hb : G.Access T C R P.D a w) :
    ∃ f : Path z w, ∀ r, G.Prices T η (f r) ∧ G.Access T C R P.D a (f r) := by
  let V (t : S) := {v | (t ∈ T → v = G.level t) ∧ (t ∉ T → v ∈ G.innerBox t η) ∧
    (t ∈ Tᶜ → t ∉ P.D → v ∈ G.basin T C t a (R.r t))}
  have hh (t : S) : JoinedIn (V t) (z t) (w t) := by
    by_cases ht : t ∈ T
    · rw [hz.final _ ht,hw.final _ ht]
      exact JoinedIn.refl ⟨fun _ => rfl,fun hn => (hn ht).elim,fun hn => (hn ht).elim⟩
    by_cases hd : t ∈ P.D
    · exact (((show Convex ℝ (G.innerBox t η) from convex_Icc _ _).isPathConnected ⟨_,hz.live _ ht⟩).joinedIn
        _ (hz.live _ ht) _ (hw.live _ ht)).mono (fun _ hv =>
          ⟨fun hn => (ht hn).elim,fun _ => hv,fun _ hn => (hn hd).elim⟩)
    have hu := H.scene.basin (show R.r t ∈ G.below T C t a from
      ⟨H.prices.live _ ht,(H.refBound ht).trans_lt (h.lower H)⟩)
    exact (hu.path.joinedIn _ (ha _ ht hd) _ (hb _ ht hd)).mono (fun _ hv =>
      ⟨fun hn => (ht hn).elim,fun _ => (hu.sub hv).1,fun _ _ => hv⟩)
  obtain ⟨f,hf⟩ := path_product hh
  exact ⟨f,fun r => ⟨⟨fun t => (hf r t).1,fun t => (hf r t).2.1⟩,fun t => (hf r t).2.2⟩⟩

theorem capped (hp : p ∈ closure U) : G.Capped T P.D R.L P.X η p := by
  obtain ⟨s,hs⟩ := h.web.nonempty
  have hf := h.front s hs
  exact ⟨hf.box _ hp,fun _ _ hu => (h.book _ _ hu).cap hf.scene.obs h.web.live hp (hf.box _ hp)⟩

theorem move (H : G.Seed T C R) (hu : G.Uses T P.D R.L s B)
    (hp : p ∈ closure U) (he : G.W T C s p = a) (hc : G.Critical T C s p)
    (hz : G.Prices T η z) (ha : G.Access T C R P.D a z) : G.Deter P.D s p z (P.X s B) := by
  have hh := h.book _ _ hu
  have hf := h.front _ hu.1
  have hg (j) (hj : G.Floor η s p j) := (hh.base j).low ⟨_,hp,hj⟩
  have ht := (h.capped hp).cap _ _ hu
  refine ⟨hh.stays,?_⟩
  intro i b hb
  obtain ⟨f,hf'⟩ := h.join H (hh.prices i) (h.access _ _ hu i) hz ha
  let g := fun t => G.change P.D s p (f t) (force (P.X s B) i b) i
  have hd : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    tendsto_pi_nhds.mp (G.change_limit P.D s tendsto_const_nhds f.continuous.continuousAt
      tendsto_const_nhds) i
  have hl : g 0 ≤ 0 := by simpa only [g,Path.source] using hh.base.best hp i b
  by_contra! hn
  have hr : 0 ≤ g 1 := by simpa only [g,Path.target] using hn
  obtain ⟨r,_,hr'⟩ := isPreconnected_univ.intermediate_value (mem_univ _) (mem_univ _)
    hd.continuousOn (show (0:ℝ) ∈ Icc (g 0) (g 1) from ⟨hl,hr⟩)
  exact (hf.critical_strict hp he hc hh.stays ht (hf' r).1 (hf' r).2.cheap hg hb
    hr'.le).ne hr'

end Band

end Game
end SG
end
end

/-! ## GameTheory.Meeting.Peak -/
section
/-! The minima on the opposite sides lie strictly above the old minimum. The states where their values are greatest share a single minimizing point. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

structure Junction (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (U : Set (I → ℝ)) (Y : S → Set (I → ℝ)) (p d : I → ℝ) :
    Prop where
  seed : G.Seed T C R
  band : G.Band T C R P a U
  sides : G.Sides T C P.D a U Y p d
  lt : a < R.top

structure Peak (G : Game S A) (T : Set S) (C : Smoothing I η)
    (D : Set S) (Y : S → Set (I → ℝ)) (E : Set S) (v : I → ℝ) (b : ℝ) : Prop where
  sub : E ⊆ D
  nonempty : E.Nonempty
  mem : ∀ s ∈ E, v ∈ Y s
  value : ∀ s ∈ E, G.W T C s v = b
  min : ∀ s ∈ E, ∀ y ∈ Y s, b ≤ G.W T C s y
  smaller : ∀ t ∈ D, t ∉ E → ∃ y ∈ Y t, G.W T C t y < b

namespace Junction
variable (h : G.Junction T C R P a U Y p d)
include h

theorem later (hs : s ∈ P.D) (hc : a < c) :
    closure U ∪ closure (Y s) ⊆ G.basin T C s c (R.r s) := by
  rw [h.seed.ref _ (h.band.sub hs)]
  exact ((h.sides.island hs).larger h.seed.scene
    (Or.inl (subset_closure h.band.here)) hc).2

theorem earlier (hs : s ∈ P.D) (hv : v ∈ Y s) : R.w < G.W T C s v := by
  have hm := h.sides.meet s hs
  have hp := h.band.sub hs
  have hu := h.seed.basin hp h.seed.lt
  have ht : v ∈ G.basin T C s R.top R.u := by
    rw [← h.seed.ref _ hp]
    exact h.later hs h.lt (Or.inr (subset_closure hv))
  have hr : R.u ∈ G.basin T C s R.top R.u :=
    well_self ⟨h.seed.box hp,(h.seed.value _ hp).trans_lt h.seed.lt⟩
  apply (h.seed.min _ hp _ ht).lt_of_ne
  intro he
  have hh := h.seed.value _ hp
  have hf := h.seed.scene.at_min hu hr (fun _ hy => hh.trans_le (h.seed.min _ hp _ hy))
  have hg := h.seed.scene.at_min hu ht (fun _ hy => he.symm.trans_le (h.seed.min _ hp _ hy))
  have he' := h.seed.scene.unique hf hg (hh.trans he)
  exact hm.ne (hm.left.unique hm.right (he' ▸ h.band.here) hv)

theorem peak : ∃ E v b, G.Peak T C P.D Y E v b := by
  have hi (s) (hs : s ∈ P.D) := (h.sides.meet s hs).right.minimum
  choose! u hu hm using hi
  let F := fun s => G.W T C s (u s)
  letI : Nonempty P.D := h.band.web.nonempty.to_subtype
  obtain ⟨⟨s,hs⟩,hmx⟩ := maximum_attained (fun t : P.D => F t)
  have hh {t} (ht : t ∈ P.D) : F t ≤ F s := (le_maximum (fun t : P.D => F t) ⟨t,ht⟩).trans_eq hmx
  let E := {t ∈ P.D | F t = F s}
  have hd (t) (ht : t ∈ E) : u s = u t := by
    have hx (t) (ht : t ∈ P.D) := h.seed.scene.at_min (h.sides.meet t ht).right
      (hu _ ht) (hm _ ht)
    exact h.seed.scene.unique (hx s hs) (hx t ht.1) ht.2.symm
  refine ⟨E,u s,F s,fun _ ht => ht.1,⟨s,hs,rfl⟩,?_,?_,?_,?_⟩
  · intro t ht; rw [hd t ht]; exact hu t ht.1
  · intro t ht; rw [hd t ht]; exact ht.2
  · intro t ht y hy
    exact ht.2.symm.trans_le (hm _ ht.1 _ hy)
  intro t ht hn
  exact ⟨u t,hu t ht,(hh ht).lt_of_ne (fun he => hn ⟨ht,he⟩)⟩

theorem gap (k : G.Peak T C P.D Y E v b) : R.w < b ∧ b < a := by
  obtain ⟨s,hs⟩ := k.nonempty
  have hv := k.mem _ hs
  exact ⟨(h.earlier (k.sub hs) hv).trans_eq (k.value _ hs),
    (k.value _ hs).symm.trans_lt ((h.sides.meet _ (k.sub hs)).right.sub hv).2⟩

theorem base : -(η^2/8) ≤ R.w := by
  obtain ⟨s,hs⟩ := h.band.web.nonempty
  exact (h.seed.scene.obs.lower C (h.band.web.live hs) (h.seed.box (h.band.sub hs))).trans_eq
    (h.seed.value _ (h.band.sub hs))

end Junction

end Game
end SG
end
end

/-! ## GameTheory.Meeting.Marks -/
section
/-! At a meeting, every marked transition is deterministic. Its successor's entire opposite component lies in the opposite component at the source. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

namespace Junction
variable (h : G.Junction T C R P a U Y p d)
include h

theorem follow (hs : s ∈ P.D) (hm : G.Marked T s)
    (ht : 0 < (G.route T s).val t) {y} (hy : y ∈ G.innerBox t η) :
    y ∈ G.innerBox s η ∧ G.W T C s y ≤ G.W T C t y := by
  have hl : t ∉ T := h.band.web.live (h.band.web.routes s hs hm t ht)
  have hd := h.sides.deterministic h.band.web.toValid hs hm
  have hm' := hm.spec
  rw [Law.eq_dirac_of_support _ (fun u hu => hd u hu t ht)] at hm'
  let z := update G.level t y
  have hz : G.Prices T η z := by
    constructor
    · intro u hu
      exact update_of_ne (show u ≠ t from fun he => hl (he ▸ hu)) _ _
    intro u _
    by_cases he : u = t
    · subst u; simpa [z] using hy
    rw [show z u = G.level u from update_of_ne he _ _]
    exact h.seed.scene.obs.inner_level _
  have hv : (Law.dirac t).vector z = y := by ext i; simp [Law.vector,z]
  have hb := hm'.output h.seed.scene.obs hz (h.band.web.self hs)
  have hc := (hm'.transfer h.seed.scene.obs C (h.band.web.self hs) hz).bound
  rw [hv] at hb hc
  exact ⟨hb,by simpa [z,charge,hl] using hc⟩

theorem peak_stable (k : G.Peak T C P.D Y E v b) (hs : s ∈ E) (ht : t ∈ P.D)
    (hw : ∀ y ∈ G.innerBox t η, y ∈ G.innerBox s η ∧ G.W T C s y ≤ G.W T C t y) :
    t ∈ E := by
  have hr := h.sides.meet _ (k.sub hs)
  have hf := h.sides.meet _ ht
  obtain ⟨r,hr',hf'⟩ := ((h.sides.upper _ (k.sub hs)).and (h.sides.upper _ ht)).exists
  have he : Y t ⊆ Y s := by
    apply hr.right.absorb hf.right.conn _ hr' hf'
    intro y hy
    obtain ⟨hb,hl⟩ := hf.right.sub hy
    exact ⟨(hw y hb).1,(hw y hb).2.trans_lt hl⟩
  by_contra hn
  obtain ⟨y,hy,hl⟩ := k.smaller t ht hn
  exact hl.not_le ((k.min _ hs _ (he hy)).trans (hw _ (hf.right.sub hy).1).2)

theorem valid (k : G.Peak T C P.D Y E v b) : G.Valid T E := by
  refine ⟨⟨k.nonempty,k.sub.trans h.band.web.live,?_⟩,?_⟩
  · intro s hs t ht
    have hu := k.sub hs
    have hc := G.cluster_class (h.band.web.live hu)
    have hh := h.band.web.self hu
    apply h.peak_stable k hs (h.band.web.whole _ hu ht)
    intro y hy
    exact ⟨hc.in_all ht hy _ hh,(hc.agrees h.seed.scene.obs C ht hy _ hh _ ht).eq_of_nhds.le⟩
  intro s hs hm t ht
  exact h.peak_stable k hs (h.band.web.routes _ (k.sub hs) hm t ht)
    (fun _ hy => h.follow (k.sub hs) hm ht hy)

end Junction

end Game
end SG
end
end

/-! ## GameTheory.Meeting.Prices -/
section
/-! Common prices at a meeting. The count is needed only at the states attaining the largest upper minimum, so all exterior costs only have to lie strictly below that minimum. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

theorem Scene.slack (h : G.Scene T C) (hu : G.Basin T C s a U)
    (hv : v ∈ U) (hl : G.W T C s v < b) :
    ∃ y ∈ U, G.W T C s y < b ∧ ∀ i, G.low s η i < y i := by
  let f := fun r : ℝ => (1-r) • v + r • G.level s
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 v) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  obtain ⟨r,hr,hh,he⟩ := (Eventually.and (Ioc_mem_nhdsGT zero_lt_one : ∀ᶠ r in 𝓝[>] (0:ℝ),
    r ∈ Ioc (0:ℝ) 1) (hf.eventually ((hu.near hv).and
      (hu.cont.continuousAt.eventually (gt_mem_nhds hl))))).exists
  have hm := (hu.sub hv).1
  refine ⟨f r,hh (hu.convex hm (h.obs.inner_level s) (sub_nonneg.mpr hr.2) hr.1.le
    (sub_add_cancel _ _)),he,?_⟩
  intro i
  have hn : G.low s η i < G.level s i := sub_lt_self _ (by linarith [h.obs.pos])
  have ht : G.low s η i ≤ v i := hm.1 i
  simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith [mul_lt_mul_of_pos_left hn hr.1,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hr.2)]

structure Launch (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (U : Set (I → ℝ)) (Y : S → Set (I → ℝ)) (p d : I → ℝ)
    (E : Set S) (v : I → ℝ) (b : ℝ) (z : S → I → ℝ) : Prop
    extends G.Junction T C R P a U Y p d where
  peak : G.Peak T C P.D Y E v b
  prices : G.Prices T η z
  access : G.Access T C R P.D a z
  margin : G.Margin E η z
  cheaper : G.Cheaper T C E b z
  upper : ∀ s ∈ P.D, z s ∈ Y s
  ref : ∀ s ∈ E, z s = v

theorem Junction.launch (h : G.Junction T C R P a U Y p d) (k : G.Peak T C P.D Y E v b) :
    ∃ z, G.Launch T C R P a U Y p d E v b z := by
  have hg := h.gap k
  let M (s) := if s ∈ P.D then Y s else G.basin T C s a (R.r s)
  have hu (s) (hs : s ∈ Tᶜ) : G.Basin T C s a (M s) := by
    by_cases hd : s ∈ P.D
    · rw [show M s = Y s from if_pos hd]; exact (h.sides.meet s hd).right
    rw [show M s = _ from if_neg hd]
    exact h.seed.scene.basin ⟨h.seed.prices.live _ hs,(h.seed.refBound hs).trans_lt (hg.1.trans hg.2)⟩
  have hx (s) (hs : s ∈ Tᶜ) (he : s ∉ E) : ∃ y ∈ M s, G.W T C s y < b := by
    by_cases hd : s ∈ P.D
    · rw [show M s = Y s from if_pos hd]; exact k.smaller s hd he
    rw [show M s = _ from if_neg hd]
    have hh := (h.seed.refBound hs).trans_lt hg.1
    exact ⟨_,well_self ⟨h.seed.prices.live _ hs,hh.trans hg.2⟩,hh⟩
  have hz (s) : ∃ y, (s ∈ T → y = G.level s) ∧ (s ∉ T → y ∈ M s) ∧
      (s ∉ E → ∀ i, G.low s η i < y i) ∧ (s ∉ T → s ∉ E → G.W T C s y < b) ∧
      (s ∈ E → y = v) := by
    by_cases he : s ∈ E
    · exact ⟨v,fun ht => (h.band.web.live (k.sub he) ht).elim,
        fun _ => by rw [show M s = Y s from if_pos (k.sub he)]; exact k.mem _ he,
        fun hn => (hn he).elim,fun _ hn => (hn he).elim,fun _ => rfl⟩
    by_cases ht : s ∈ T
    · exact ⟨G.level s,fun _ => rfl,fun hn => (hn ht).elim,
        fun _ _ => sub_lt_self _ (by linarith [h.seed.scene.obs.pos]),
        fun hn => (hn ht).elim,fun hn => (he hn).elim⟩
    obtain ⟨x,hx',hc⟩ := hx s ht he
    obtain ⟨y,hy,hh,hl⟩ := h.seed.scene.slack (hu _ ht) hx' hc
    exact ⟨y,fun hn => (ht hn).elim,fun _ => hy,fun _ => hl,fun _ _ => hh,fun hn => (he hn).elim⟩
  choose z hf hm hl hw hr using hz
  refine ⟨z,h,k,⟨hf,fun _ ht => ((hu _ ht).sub (hm _ ht)).1⟩,?_,hl,hw,?_,hr⟩
  · intro s ht hd
    simpa only [M,if_neg hd] using hm _ ht
  intro s hs
  simpa only [M,if_pos hs] using hm _ (h.band.web.live hs)

end Game
end SG
end
end

/-! ## GameTheory.Meeting.Site -/
section
/-! One common price vector serves as exterior prices at the saddle and as the full input at the recursively selected minimum. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem filled : fill E v z = z := by
  funext s
  by_cases hs : s ∈ E
  · exact (fill_in hs).trans (h.ref _ hs).symm
  exact fill_out hs

theorem hole (hs : s ∈ P.D) : G.Site T C P.D s p z :=
  (h.band.front _ hs).site (h.sides.meet s hs).here (h.sides.meet s hs).level
    h.prices h.access.cheap

theorem room : G.Margin P.D η z :=
  fun _ hn => h.margin _ (fun he => hn (h.peak.sub he))

theorem pit (hs : s ∈ E) : G.Pit T C E s v z := by
  have hu := (h.sides.meet s (h.peak.sub hs)).right
  have hm := h.peak.mem s hs
  have hx : G.InAll E η v := fun t ht =>
    ((h.sides.meet t (h.peak.sub ht)).right.sub (h.peak.mem _ ht)).1
  exact ⟨⟨h.seed.scene.obs,h.peak.sub.trans h.band.web.live,hs,hx,h.prices,
    fun _ ht => (h.peak.value _ ht).trans (h.peak.value _ hs).symm,
    fun _ ht hn => (h.cheaper _ ht hn).trans_eq (h.peak.value _ hs).symm⟩,h.margin,
    (hu.near hm).mono fun _ hh hy => (h.peak.value _ hs).trans_le (h.peak.min _ hs _ (hh hy))⟩

theorem simple (hs : s ∈ P.D) (hx : G.Feasible P.D s p z x) :
    G.Simple P.D s p z (G.component P.D s x) :=
  (h.sides.saddle Subset.rfl hs).simple (h.hole hs) h.room hx.stays.component hx.stays.fits hx

theorem lower (hu : G.Uses T P.D R.L s B) : G.Feasible P.D s p z (P.X s B) := by
  have he := h.sides.meet s hu.1
  exact (h.band.move h.seed hu he.here he.level (he.critical (h.seed.scene.regular s))
    h.prices h.access).feasible

theorem above (hs : s ∈ E) : Y s = G.basin T C s a v :=
  (h.sides.meet s (h.peak.sub hs)).right.eq (h.peak.mem _ hs)

theorem outside (hs : s ∈ Tᶜ) (hd : s ∉ P.D) :
    G.basin T C s a (z s) = G.basin T C s a (R.r s) := by
  have hh := h.seed.scene.basin (show R.r s ∈ G.below T C s a from
    ⟨h.seed.prices.live _ hs,(h.seed.refBound hs).trans_lt (h.band.lower h.seed)⟩)
  exact (hh.eq (h.access s hs hd)).symm

theorem inside (hs : s ∈ P.D) : G.basin T C s a (z s) = Y s :=
  ((h.sides.meet s hs).right.eq (h.upper s hs)).symm

end Launch

end Game
end SG
end
end

/-! ## GameTheory.Count.Into -/
section
/-! Count the equilibria with outputs in one well. The count is invariant under independent motion of the live inputs through their strict sublevels. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

def intoCount (G : Game S A) (s : S) (U : Set (I → ℝ)) (z : S → I → ℝ) : Counts :=
  (playerChart A).index (G.stageMap s z) (fun x => G.earn s x z ∈ U)

omit [∀ i, Nonempty (A i)] in
theorem earn_cont {Z : Type} [TopologicalSpace Z] (G : Game S A) (s : S)
    {u : Z → S → I → ℝ} {y : Z → Profile A} (hu : Continuous u) (hy : Continuous y) :
    Continuous fun k => G.earn s (y k) (u k) :=
  continuous_iff_continuousAt.mpr fun _ => G.earn_limit s hy.continuousAt hu.continuousAt

theorem Nash.below (hx : G.Nash s x z) (H : G.Scene T C) (hs : s ∉ T)
    (ha : -(η^2/8) ≤ a) (hz : G.Prices T η z)
    (hl : ∀ t ∉ T, G.W T C t (z t) < a) : G.earn s x z ∈ G.below T C s a := by
  refine ⟨hx.inner H.obs hz,lt_of_not_ge (fun hh => ?_)⟩
  obtain ⟨t,ht⟩ := (G.trans s x).exists_pos
  have he := (hx.transfer H.obs C hs hz).rigid H.obs.pos ha
    (fun _ _ h' => (hl _ h').le) hh ht
  exact (hl t he.1).ne he.2.2

theorem into_path (H : G.Scene T C) (hs : s ∉ T) (ha : -(η^2/8) ≤ a)
    (hu : G.Basin T C s a U) (hz : G.Prices T η z) (hw : G.Prices T η w)
    (hj : ∀ t ∉ T, JoinedIn (G.below T C t a) (z t) (w t)) :
    G.intoCount s U z = G.intoCount s U w := by
  let V (t : S) := {y | (t ∈ T → y = G.level t) ∧ (t ∉ T → y ∈ G.below T C t a)}
  have he (t : S) : JoinedIn (V t) (z t) (w t) := by
    by_cases ht : t ∈ T
    · rw [hz.final _ ht,hw.final _ ht]; exact JoinedIn.refl ⟨fun _ => rfl,fun hh => (hh ht).elim⟩
    exact (hj _ ht).mono fun _ hy => ⟨fun hh => (ht hh).elim,fun _ => hy⟩
  obtain ⟨f,hf⟩ := path_product he
  let F := fun r => G.stageMap s (f r)
  let L := fun u : unitInterval × Profile A => G.earn s u.2 (f u.1) ∈ U
  have hc := f.continuous.comp (continuous_fst (Y:=Profile A))
  have hp : Part (graphFix F) L := by
    apply hu.part.pull (G.earn_cont s hc continuous_snd)
    intro u hx
    exact (G.stage_fixed.mp hx).below H hs ha
      ⟨fun t => (hf _ t).1,fun t ht => ((hf _ t).2 ht).1⟩
      (fun t ht => ((hf _ t).2 ht).2)
  have hh := (playerChart A).index_homotopy (F:=F)
    (G.stage_continuous s hc continuous_snd) hp 0 1
  simpa only [intoCount,F,L,Path.source,Path.target] using hh

end Game
end SG
end
end

/-! ## GameTheory.Count.Ends -/
section
/-! Value of the output count on the two products. At the upper input, only staying in the smaller domain can attain its minimum. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem outsideBelow (t) (ht : t ∉ T) (hd : t ∉ P.D) : z t ∈ G.below T C t a :=
  well_sub (h.access t ht hd)

theorem left_zero (hs : s ∈ E) : G.intoCount s (Y s) (fill P.D R.u z) = 0 := by
  have hg := h.gap h.peak
  apply (playerChart A).index_zero (G.stage_map _ _)
  intro x hx hy
  have hn := G.stage_fixed.mp hx
  have hw : G.Prices T η (fill P.D R.u z) := h.prices.fill h.band.web.live
    (fun _ ht => h.seed.box (h.band.sub ht))
  have hb := h.peak.min _ hs _ hy
  have he := hn.transfer h.seed.scene.obs C (h.band.web.live (h.peak.sub hs)) hw
  have hh (t) (ht : t ∉ T) : G.W T C t (fill P.D R.u z t) < b := by
    by_cases hd : t ∈ P.D
    · rw [fill_in hd,h.seed.value t (h.band.sub hd)]; exact hg.1
    rw [fill_out hd]; exact h.cheaper _ ht (fun he => hd (h.peak.sub he))
  obtain ⟨t,ht⟩ := (G.trans s x).exists_pos
  have hf := he.rigid h.seed.scene.obs.pos (h.base.trans hg.1.le)
    (fun _ _ ht => (hh _ ht).le) hb ht
  exact (hh t hf.1).ne hf.2.2

theorem left (hs : s ∈ E) {y} (hy : y ∈ U) :
    G.intoCount s (Y s) (fill P.D y z) = 0 := by
  have hh (t) (ht : t ∈ P.D) := (h.sides.meet _ ht).left
  rw [← h.left_zero hs]
  apply into_path h.seed.scene (h.band.web.live (h.peak.sub hs))
    (h.base.trans (h.band.lower h.seed).le) (h.sides.meet _ (h.peak.sub hs)).right
    (h.prices.fill h.band.web.live (fun _ ht => ((hh _ ht).sub hy).1))
    (h.prices.fill h.band.web.live (fun _ ht => ((hh _ ht).sub h.band.here).1))
  intro t ht
  by_cases hd : t ∈ P.D
  · rw [fill_in hd,fill_in hd]
    exact ((hh _ hd).path.joinedIn _ hy _ h.band.here).mono (hh _ hd).sub
  rw [fill_out hd,fill_out hd]
  exact JoinedIn.refl (h.outsideBelow t ht hd)

theorem right_value (hs : s ∈ E) :
    G.intoCount s (Y s) z = G.stayingCount E s v z := by
  unfold stayingCount intoCount
  have hp := h.pit hs
  have hm := hp.part
  rw [h.filled] at hm ⊢
  symm
  apply (playerChart A).index_congr (G.stage_map _ _) hm
  intro x hx
  constructor
  · intro ht
    rw [ht.earn h.ref]
    exact h.peak.mem _ hs
  intro hy
  have he := hp.toSite.stays (x:=x)
  rw [h.filled] at he
  exact he (G.stage_fixed.mp hx) ((h.peak.value _ hs).trans_le (h.peak.min _ hs _ hy))

theorem right (hs : s ∈ E) {y} (hy : ∀ t ∈ P.D, y ∈ Y t) :
    G.intoCount s (Y s) (fill P.D y z) = G.stayingCount E s v z := by
  have hh (t) (ht : t ∈ P.D) := (h.sides.meet _ ht).right
  rw [← h.right_value hs]
  apply into_path h.seed.scene (h.band.web.live (h.peak.sub hs))
    (h.base.trans (h.band.lower h.seed).le) (hh _ (h.peak.sub hs))
    (h.prices.fill h.band.web.live (fun _ ht => ((hh _ ht).sub (hy _ ht)).1)) h.prices
  intro t ht
  by_cases hd : t ∈ P.D
  · rw [fill_in hd]
    exact ((hh _ hd).path.joinedIn _ (hy _ hd) _ (h.upper t hd)).mono (hh _ hd).sub
  rw [fill_out hd]
  exact JoinedIn.refl (h.outsideBelow t ht hd)

end Launch

end Game
end SG
end
end

/-! ## GameTheory.Count.Moving -/
section
/-! A moving part of a fixed-point set has stable count when, near
each limiting fixed point, it selects exactly according to the limiting
part. The statement uses joint convergence in the parameter and profile. -/
noncomputable section
open Set Filter Function Topology
open scoped Classical
namespace SG
variable {V X Z : Type} [Fintype V] [MetricSpace X] [CompactSpace X]
  {l : Filter Z} {f : X → X} {A : X → Prop} {g : Z → X → X} {B : Z → X → Prop}

theorem Embedding.index_moving (e : SG.Embedding X V) (hf : Continuous f)
    (ha : Part (fixed f) A) (h : Perturb g l f) (hg : ∀ z, Continuous (g z))
    (hc : ∀ x, f x = x → ∀ᶠ y in l ×ˢ 𝓝 x, g y.1 y.2 = y.2 → (B y.1 y.2 ↔ A x)) :
    ∀ᶠ z in l, e.index (g z) (B z) = e.index f A := by
  obtain ⟨U,hu⟩ := ha.fence hf
  have hh : ∀ᶠ z in l, ∀ x, g z x = x → (U x ↔ B z x) := by
    apply eventually_compact
    intro x
    by_cases hx : f x = x
    · filter_upwards [hc x hx,tendsto_snd.eventually (hu x hx)] with z hz hl
      exact fun he => hl.trans (hz he).symm
    exact (eventually_distinct (h x) tendsto_snd hx).mono fun _ hn he => (hn he).elim
  filter_upwards [hh,e.index_near hf ha hu h (Eventually.of_forall hg)] with z hz he
  exact (e.index_congr (hg z) he.1 hz).symm.trans he.2

end SG
end
end

/-! ## GameTheory.Count.Limit -/
section
/-! A staying equilibrium at a meeting lies in a rectangular component with all outside options strictly worse. Every nearby equilibrium for nearby inputs stays in that component. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {Z : Type} {l : Filter Z} {f : Z → S → I → ℝ} {y : Z → Profile A}

omit [∀ i, Nonempty (A i)] in
theorem Simple.nearby (h : G.Simple D s v z B) (hx : Fits B x)
    (hf : Tendsto f l (𝓝 (fill D v z))) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ k in l, G.Nash s (y k) (f k) → Fits B (y k) := by
  have hr := h.thin.rect h.cell.nonempty
  have hh : ∀ᶠ k in l, ∀ i b, G.Nash s (y k) (f k) → 0 < (y k i).val b → b ∈ options B i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro b
    by_cases hb : b ∈ options B i
    · exact Eventually.of_forall fun _ _ _ => hb
    have he := (h.strict _ hx).strict i b (mt (h.cell.force_iff hr hx).mp hb)
    have hn : G.compare s x (fill D v z) i b < G.earn s x (fill D v z) i := by
      rw [(h.cell.stays hx).earn (v:=v) (fun _ ht => fill_in ht)]
      exact sub_neg.mp he
    have ht := (G.compare_limit s hy hf i b).eventually_lt
      (tendsto_pi_nhds.mp (G.earn_limit s hy hf) i) hn
    exact ht.mono fun k hl hm hp => (hl.ne (hm.support i hp)).elim
  exact hh.mono fun _ hk hn => hr.fits (fun i b => hk i b hn)

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem isolated (hs : s ∈ P.D) (hn : G.Nash s x (fill P.D p z))
    (hf : Tendsto f l (𝓝 (fill P.D p z))) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ k in l, G.Nash s (y k) (f k) → (G.Stays P.D s (y k) ↔ G.Stays P.D s x) := by
  by_cases hx : G.Stays P.D s x
  · have hc := h.simple hs (feasible_iff.mpr ⟨hx,hn⟩)
    exact (hc.nearby hx.fits hf hy).mono fun _ he hh => iff_of_true (hc.cell.stays (he hh)) hx
  exact (hy.eventually ((G.stays_closed P.D s).isOpen_compl.mem_nhds hx)).mono
    fun _ hh _ => iff_of_false hh hx

theorem part (hs : s ∈ P.D) :
    Part (fixed (G.stageMap s (fill P.D p z))) (G.Stays P.D s) := by
  intro x hx
  exact (h.isolated hs (G.stage_fixed.mp hx) tendsto_const_nhds
    (tendsto_id : Tendsto id (𝓝 x) (𝓝 x))).mono fun _ hh hy => hh (G.stage_fixed.mp hy)

theorem departure (hs : s ∈ P.D) (hn : G.Nash s x (fill P.D p z)) (hx : ¬ G.Stays P.D s x) :
    G.earn s x (fill P.D p z) ∈ G.below T C s a := by
  have hh := h.hole hs
  refine ⟨hn.inner hh.obs hh.filled,?_⟩
  rw [← (h.sides.meet s hs).level]
  exact lt_of_not_ge (fun he => hx (hh.stays hn he))

theorem leaving_part (hs : s ∈ P.D) :
    Part (fixed (G.stageMap s (fill P.D p z)))
      (fun x => ¬G.Stays P.D s x ∧ G.earn s x (fill P.D p z) ∈ Y s) :=
  (h.part hs).neg.localize ((h.sides.meet s hs).right.part.pull
    (G.earn_cont s continuous_const continuous_id)
    (fun _ hx => h.departure hs (G.stage_fixed.mp hx.1) hx.2))

end Launch

end Game
end SG
end
end

/-! ## GameTheory.Count.Turn -/
section
/-! Near the meeting the departure contribution is the same on either side. The staying contribution is added precisely when the common input is in the opposite well. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

def leavingCount (G : Game S A) (D : Set S) (s : S) (p : I → ℝ) (z : S → I → ℝ)
    (V : Set (I → ℝ)) : Counts :=
  (playerChart A).index (G.stageMap s (fill D p z))
    (fun x => ¬G.Stays D s x ∧ G.earn s x (fill D p z) ∈ V)

variable {Z : Type} {l : Filter Z} {f : Z → I → ℝ} {y : Z → Profile A} {k : Prop}

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem select_near (hs : s ∈ P.D) (hn : G.Nash s x (fill P.D p z))
    (hf : Tendsto f l (𝓝 p)) (hy : Tendsto y l (𝓝 x))
    (hb : ∀ᶠ r in l, G.InAll P.D η (f r)) (hk : ∀ᶠ r in l, f r ∈ Y s ↔ k) :
    ∀ᶠ r in l, G.Nash s (y r) (fill P.D (f r) z) →
      (G.earn s (y r) (fill P.D (f r) z) ∈ Y s ↔
        (G.Stays P.D s x ∧ k) ∨ (¬G.Stays P.D s x ∧ G.earn s x (fill P.D p z) ∈ Y s)) := by
  have hw := fill_limit P.D hf (tendsto_const_nhds (x:=z))
  have hi := h.isolated hs hn hw hy
  by_cases hx : G.Stays P.D s x
  · filter_upwards [hi,hk] with r hr hr'
    intro hh
    rw [((hr hh).mpr hx).earn (v:=f r) (fun _ ht => fill_in ht)]
    simpa only [hx,true_and,not_true_eq_false,false_and,or_false] using hr'
  have hd := h.departure hs hn hx
  have ht := G.earn_limit s hy hw
  have hl := ((h.seed.scene.regular s).continuous.continuousAt.tendsto.comp ht).eventually
    (gt_mem_nhds hd.2)
  filter_upwards [hl,hb,ht.eventually ((h.sides.meet _ hs).right.part _ hd)] with r hr ha he
  intro hh
  have hu := he ⟨hh.inner h.seed.scene.obs (h.prices.fill h.band.web.live ha),hr⟩
  simpa only [hx,false_and,not_false_eq_true,true_and,false_or] using hu

theorem turn (hs : s ∈ P.D) (hf : Tendsto f l (𝓝 p))
    (hb : ∀ᶠ r in l, G.InAll P.D η (f r)) (hk : ∀ᶠ r in l, f r ∈ Y s ↔ k) :
    ∀ᶠ r in l, G.intoCount s (Y s) (fill P.D (f r) z) =
      (if k then G.stayingCount P.D s p z else 0) + G.leavingCount P.D s p z (Y s) := by
  let F := G.stageMap s (fill P.D p z)
  let M := fun r => G.stageMap s (fill P.D (f r) z)
  let L := fun x => G.Stays P.D s x ∧ k
  let N := fun x => ¬G.Stays P.D s x ∧ G.earn s x (fill P.D p z) ∈ Y s
  have ha : Part (fixed F) L := (h.part hs).inter (fun _ _ => Eventually.of_forall fun _ _ => Iff.rfl)
  have hc := G.stage_map s (fill P.D p z)
  have he : (playerChart A).index F L = if k then G.stayingCount P.D s p z else 0 := by
    split
    next ht => exact (playerChart A).index_congr hc ha (fun _ _ => and_iff_left ht)
    next ht => exact (playerChart A).index_zero hc (fun _ _ hl => ht hl.2)
  have hm : Perturb M l F := by
    intro x
    have hu := fill_limit P.D (hf.comp (tendsto_fst (g:=𝓝 x))) (tendsto_const_nhds (x:=z))
    have hv := G.stage_continuous (Z:=(S → I → ℝ) × Profile A) s continuous_fst continuous_snd
    exact hv.continuousAt.tendsto.comp (hu.prodMk_nhds tendsto_snd)
  have ht : ∀ᶠ r in l, G.intoCount s (Y s) (fill P.D (f r) z) =
      (playerChart A).index F (fun x => L x ∨ N x) := by
    apply (playerChart A).index_moving (g:=M) hc (ha.union (h.leaving_part hs)) hm
      (fun _ => G.stage_map _ _)
    intro x hx
    have hs' : Tendsto Prod.fst (l ×ˢ 𝓝 x) l := tendsto_fst
    exact (h.select_near hs (G.stage_fixed.mp hx) (hf.comp hs') tendsto_snd
      (hs'.eventually hb) (hs'.eventually hk)).mono fun _ hh hy => hh (G.stage_fixed.mp hy)
  have hh := (playerChart A).index_add hc ha (h.leaving_part hs)
    (fun _ _ hl hn => hn.1 hl.1)
  exact ht.mono fun _ hu => hu.trans (hh.trans (congrArg (· + G.leavingCount P.D s p z (Y s)) he))

end Launch

end Game
end SG
end
end

/-! ## GameTheory.Count.Equal -/
section
/-! Evaluation on common inputs along the two opposite rays. The departure count vanishes on the original side, and the count on the other side is the staying count at the saddle. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem no_departures (hs : s ∈ E) :
    G.leavingCount P.D s p z (Y s) = 0 := by
  have he := h.sides.meet s (h.peak.sub hs)
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), G.InAll P.D η (p + r • d) :=
    h.sides.lower.mono fun _ hr _ ht => ((h.sides.meet _ ht).left.sub hr).1
  have hk : ∀ᶠ r in 𝓝[>] (0:ℝ), p + r • d ∈ Y s ↔ False :=
    h.sides.lower.mono fun _ hr => iff_false_intro fun hy =>
      he.ne (he.left.unique he.right hr hy)
  obtain ⟨r,hr,hh⟩ := (h.sides.lower.and
    (h.turn (h.peak.sub hs) (line_tendsto p d) hb hk)).exists
  rw [h.left hs hr,if_neg id,zero_add] at hh
  exact hh.symm

theorem count_eq (hs : s ∈ E) :
    G.stayingCount E s v z = G.stayingCount P.D s p z := by
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ P.D, p + r • (-d) ∈ Y t :=
    (Set.toFinite P.D).eventually_all.mpr h.sides.upper
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), G.InAll P.D η (p + r • (-d)) :=
    ht.mono fun _ hr _ hh => ((h.sides.meet _ hh).right.sub (hr _ hh)).1
  have hk : ∀ᶠ r in 𝓝[>] (0:ℝ), p + r • (-d) ∈ Y s ↔ True :=
    ht.mono fun _ hr => iff_true_intro (hr _ (h.peak.sub hs))
  obtain ⟨r,hr,hh⟩ := (ht.and (h.turn (h.peak.sub hs) (line_tendsto p (-d)) hb hk)).exists
  rw [h.right hs hr,if_pos trivial,h.no_departures hs,add_zero] at hh
  exact hh

end Launch

end Game
end SG
end
end

/-! ## GameTheory.Count.Cells -/
section
/-! Decomposition of the staying count over the nonzero components. Here every such component at the saddle contributes exactly one. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

def activeCells (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) :=
  Finset.univ.filter (fun B => G.Cell D s B ∧ G.count D s v z B ≠ 0)

theorem active_iff : B ∈ G.activeCells D s v z ↔ G.Cell D s B ∧ G.count D s v z B ≠ 0 := by
  simp [activeCells]

theorem count_sum (hp : Part (fixed (G.stageMap s (fill D v z))) (G.Stays D s)) :
    G.stayingCount D s v z = ∑ B ∈ G.activeCells D s v z, G.count D s v z B := by
  let F := G.stageMap s (fill D v z)
  let L := Finset.univ.filter (G.Cell D s)
  have hL (B) : B ∈ L ↔ G.Cell D s B := by simp [L]
  have ha (B) (hb : B ∈ L) : Part (fixed F) (Fits B) := by
    have hc := (hL _).mp hb
    exact (hp.localize (fun x hx => hc.part x hx.2 |>.mono fun _ he hy => he hy.2)).congr
      (fun _ _ => ⟨And.right,fun hf => ⟨hc.stays hf,hf⟩⟩)
  have hh := (playerChart A).index_sum (G.stage_map _ _) Fits L ha
    (fun _ hi _ hj _ _ hx hy => ((hL _).mp hi).unique ((hL _).mp hj) hx hy)
  have he (x) (_ : F x = x) : G.Stays D s x ↔ ∃ B ∈ L, Fits B x := by
    exact ⟨fun hx => ⟨_,(hL _).mpr hx.component,hx.fits⟩,fun ⟨_,hb,hx⟩ =>
      ((hL _).mp hb).stays hx⟩
  refine ((playerChart A).index_congr (G.stage_map _ _) hp he).trans (hh.2.trans ?_)
  symm
  apply Finset.sum_subset
  · exact fun _ hb => (hL _).mpr (active_iff.mp hb).1
  intro B hb hn
  exact by_contra fun h' => hn (active_iff.mpr ⟨(hL _).mp hb,h'⟩)

theorem count_card (hp : Part (fixed (G.stageMap s (fill D v z))) (G.Stays D s))
    (ho : ∀ B ∈ G.activeCells D s v z, G.count D s v z B = 1) :
    G.stayingCount D s v z = ↑(G.activeCells D s v z).card := by
  rw [count_sum hp]
  exact (Finset.sum_congr rfl ho).trans (by simp)

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem active (hs : s ∈ P.D) (hb : B ∈ G.activeCells P.D s p z) :
    G.Simple P.D s p z B := by
  obtain ⟨hc,hn⟩ := active_iff.mp hb
  obtain ⟨x,hx,hx'⟩ := (playerChart A).index_exists (G.stage_map _ _) hn
  have ht := hc.stays hx'
  rw [hc.eq hx']
  exact h.simple hs (feasible_iff.mpr ⟨ht,G.stage_fixed.mp hx⟩)

theorem represented (hu : G.Uses T P.D R.L s B) :
    G.component P.D s (P.X s B) ∈ G.activeCells P.D s p z := by
  have hh := h.simple hu.1 (h.lower hu)
  exact active_iff.mpr ⟨hh.cell,hh.count.2.trans_ne one_ne_zero⟩

theorem card (hs : s ∈ P.D) :
    G.stayingCount P.D s p z = ↑(G.activeCells P.D s p z).card :=
  count_card (h.part hs) (fun _ hb => (h.active hs hb).count.2)

theorem positive (hs : s ∈ E) (hn : ¬G.Marked T s) : (G.activeCells E s v z).Nonempty := by
  obtain ⟨B,hb⟩ := h.band.web.list _ (h.peak.sub hs) hn
  have hu : G.Uses T P.D R.L s B := ⟨h.peak.sub hs,hn,hb⟩
  have hv : 0 < (G.activeCells P.D s p z).card := Finset.card_pos.mpr ⟨_,h.represented hu⟩
  by_contra he
  have hh := h.count_eq hs
  rw [count_sum (h.pit hs).part,Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty,
    h.card (h.peak.sub hs)] at hh
  exact hv.ne' (counts_cast_injective (hh.symm.trans Nat.cast_zero.symm))

end Launch

end Game
end SG
end
end

/-! ## GameTheory.Count.Recurse -/
section
/-! Construct the recursive input with all nonzero components and the standard synchronized rate. The child returns a common opposite component for a nonempty subset. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {X : Reps S A}

def child (G : Game S A) (E : Set S) (v : I → ℝ) (b a : ℝ)
    (z : S → I → ℝ) (X : Reps S A) : Run S A :=
  ⟨E,v,b,a,z,fun s => ↑(G.activeCells E s v z),X,fun t _ _ => G.schedule t⟩

structure Return (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (U : Set (I → ℝ)) (Y : S → Set (I → ℝ)) (p d : I → ℝ)
    (E : Set S) (v : I → ℝ) (b : ℝ) (z : S → I → ℝ)
    (X : Reps S A) (Q : Crew S A) (V : Set (I → ℝ)) : Prop
    extends G.Launch T C R P a U Y p d E v b z where
  start : G.Seed T C (G.child E v b a z X)
  finish : G.Band T C (G.child E v b a z X) Q a V

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem recursive : ∃ X, G.Seed T C (G.child E v b a z X) := by
  have he (s) (hs : s ∈ E) (B) (hb : B ∈ G.activeCells E s v z) :=
    (h.pit hs).choose (active_iff.mp hb).1 (active_iff.mp hb).2
  letI : Nonempty (Profile A) := ⟨point (Classical.arbitrary (Joint A))⟩
  choose! X u hx hh using he
  refine ⟨X,h.seed.scene,h.valid h.peak,(h.gap h.peak).2,h.ref,h.peak.value,
    fun _ hs => h.pit hs,?_,?_,Rates.standard h.seed.scene.obs.bounded.normal T,
    fun _ hs hn => h.positive hs hn,?_,?_,?_⟩
  · intro s hs y hy
    apply h.peak.min s hs y
    rw [h.above hs]
    exact hy
  · intro s hs
    have hm := h.sides.meet s (h.peak.sub hs)
    exact Or.inr ⟨p,h.sides.box s (h.peak.sub hs),hm.level,hm.critical (h.seed.scene.regular s)⟩
  · intro s B hu
    exact ⟨(active_iff.mp hu.2.2).1,hx s hu.1 B hu.2.2⟩
  · intro s B hu
    exact (hh s hu.1 B hu.2.2).source
  intro s B hu
  exact (hh s hu.1 B hu.2.2).deter

theorem recurse (ih : ∀ R' : Run S A, G.Seed T C R' → R'.top = a → G.Finished T C R') :
    ∃ X Q V, G.Return T C R P a U Y p d E v b z X Q V := by
  obtain ⟨X,hx⟩ := h.recursive
  obtain ⟨Q,V,hv⟩ := ih _ hx rfl
  exact ⟨X,Q,V,h,hx,hv⟩

end Launch

namespace Return
variable (h : G.Return T C R P a U Y p d E v b z X Q V)
include h

theorem sub : Q.D ⊆ P.D := h.finish.sub.trans h.peak.sub

theorem same (hs : s ∈ Q.D) : V = Y s :=
  ((h.finish.front s hs).basin.eq h.finish.here).trans (h.above (h.finish.sub hs)).symm

theorem meet (hs : s ∈ Q.D) : G.Meets T C s a U V p := by
  rw [h.same hs]
  exact h.sides.meet s (h.sub hs)


end Return

end Game
end SG
end
end

/-! ## GameTheory.Match.Lift -/
section
/-! Approach the common credit along the opposite ray. All upper representatives become feasible on the old domain, with the same common exterior prices as the lower representatives. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {X : Reps S A} {J L : Set (Joint A)}

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem fill_again (hd : E ⊆ D) : fill E p (fill D p z) = fill D p z := by
  funext t
  by_cases ht : t ∈ E
  · rw [fill_in ht,fill_in (hd ht)]
  exact fill_out ht

namespace Return
variable (h : G.Return T C R P a U Y p d E v b z X Q V)
include h

theorem revalue (hu : G.Uses T Q.D (G.child E v b a z X).L s J)
    {y} (hy : ∀ t ∈ P.D, y ∈ Y t) :
    G.Deter Q.D s p (fill P.D y z) (Q.X s J) := by
  have hm := h.meet hu.1
  have hb : G.InAll P.D η y := fun _ ht => ((h.sides.meet _ ht).right.sub (hy _ ht)).1
  apply h.finish.move h.start hu hm.there hm.level (hm.critical (h.seed.scene.regular s))
    (h.prices.fill h.band.web.live hb)
  intro t ht _
  change fill P.D y z t ∈ G.basin T C t a (z t)
  by_cases hd : t ∈ P.D
  · rw [fill_in hd,h.inside hd]; exact hy t hd
  rw [fill_out hd,h.outside ht hd]
  exact h.access t ht hd

theorem nearUpper :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ P.D, p + r • (-d) ∈ Y t :=
  (Set.toFinite P.D).eventually_all.mpr h.sides.upper

theorem lift (hu : G.Uses T Q.D (G.child E v b a z X).L s J) :
    G.Feasible P.D s p z (Q.X s J) := by
  have hx := h.finish.web.stays s J hu
  have hf := fill_limit P.D (line_tendsto p (-d)) (tendsto_const_nhds (x:=z))
  have he := fill_limit Q.D (tendsto_const_nhds (x:=p)) hf
  rw [fill_again h.sub] at he
  refine feasible_iff.mpr ⟨hx.mono h.sub,?_⟩
  intro i c
  apply le_of_tendsto_of_tendsto
    (G.compare_limit s (tendsto_const_nhds (x:=Q.X s J)) he i c)
    (tendsto_pi_nhds.mp (G.earn_limit s (tendsto_const_nhds (x:=Q.X s J)) he) i)
  exact h.nearUpper.mono fun r hr => (feasible_iff.mp (h.revalue hu hr).feasible).2 i c

theorem raised (hu : G.Uses T Q.D (G.child E v b a z X).L s J) :
    G.Simple P.D s p z (G.component P.D s (Q.X s J)) :=
  h.simple (h.sub hu.1) (h.lift hu)

theorem original (hu : G.Uses T Q.D (G.child E v b a z X).L s J) :
    J = {c ∈ G.component P.D s (Q.X s J) | G.Pure E s c} := by
  have hh := h.raised hu
  have hc := (h.start.label _ _ (hu.mono h.finish.sub)).1
  exact (hc.eq (h.finish.fits _ _ hu)).trans (hh.cell.restrict hh.thin h.peak.sub
    (h.lift hu).stays.fits ((h.finish.web.stays _ _ hu).mono h.finish.sub))

theorem thin (hu : G.Uses T Q.D (G.child E v b a z X).L s J) : Thin J :=
  (h.raised hu).thin.sub (fun _ hc => (show _ ∈ {c ∈ G.component P.D s (Q.X s J) |
    G.Pure E s c} from (h.original hu) ▸ hc).1)

end Return

end Game
end SG
end
end

/-! ## GameTheory.Match.Labels -/
section
/-! The upper labels inject into the saddle components. Their counts all equal one after the lift, so the injection is onto. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {X : Reps S A} {J L : Set (Joint A)}

structure Pairing (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (U : Set (I → ℝ)) (Y : S → Set (I → ℝ)) (p d : I → ℝ)
    (E : Set S) (v : I → ℝ) (b : ℝ) (z : S → I → ℝ)
    (X : Reps S A) (Q : Crew S A) (V : Set (I → ℝ)) (s : S)
    (B J L : Set (Joint A)) : Prop extends G.Return T C R P a U Y p d E v b z X Q V where
  old : G.Uses T Q.D R.L s B
  new : G.Uses T Q.D (G.child E v b a z X).L s J
  shape : G.Simple P.D s p z L
  lowFits : Fits L (P.X s B)
  highFits : Fits L (Q.X s J)

namespace Return
variable (h : G.Return T C R P a U Y p d E v b z X Q V)
include h

theorem bijection (hs : s ∈ Q.D) (hn : ¬G.Marked T s) :
    (G.activeCells E s v z).image (fun J => G.component P.D s (Q.X s J)) =
      G.activeCells P.D s p z := by
  let f := fun J => G.component P.D s (Q.X s J)
  have hu (J) (hj : J ∈ G.activeCells E s v z) :
      G.Uses T Q.D (G.child E v b a z X).L s J := ⟨hs,hn,hj⟩
  have hi : Set.InjOn f ↑(G.activeCells E s v z) := by
    intro J hj L hl he
    have ha : J = {c ∈ f J | G.Pure E s c} := h.original (hu J hj)
    rw [he] at ha
    exact ha.trans (h.original (hu L hl)).symm
  have hh := h.pit (h.finish.sub hs)
  have hc : (G.activeCells E s v z).card = (G.activeCells P.D s p z).card := by
    apply counts_cast_injective
    have ho (J) (hj : J ∈ G.activeCells E s v z) :=
      hh.one (active_iff.mp hj).1 (h.thin (hu J hj)) (active_iff.mp hj).2
    exact (count_card hh.part ho).symm.trans
      ((h.count_eq (h.finish.sub hs)).trans (h.card (h.sub hs)))
  apply Finset.eq_of_subset_of_card_le
  · intro L hl
    obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp hl
    have ha := h.raised (hu J hj)
    exact active_iff.mpr ⟨ha.cell,ha.count.2.trans_ne one_ne_zero⟩
  exact (hc.symm.trans (Finset.card_image_of_injOn hi).symm).le

theorem pair (hu : G.Uses T Q.D R.L s B) :
    ∃ J L, G.Pairing T C R P a U Y p d E v b z X Q V s B J L := by
  have hh := h.represented (hu.mono h.sub)
  rw [← h.bijection hu.1 hu.2.1] at hh
  obtain ⟨J,hj,he⟩ := Finset.mem_image.mp hh
  have hm : G.Uses T Q.D (G.child E v b a z X).L s J := ⟨hu.1,hu.2.1,hj⟩
  refine ⟨J,_,h,hu,hm,h.raised hm,?_,(h.lift hm).stays.fits⟩
  rw [he]
  exact (h.lower (hu.mono h.sub)).stays.fits

end Return

end Game
end SG
end
end

/-! ## GameTheory.Match.Retention -/
section
/-! For an action staying in the old domain, moving all newly discarded states to a common opposite credit yields a direct comparison. A new exit can occur only in a positive controller direction. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {X : Reps S A} {J L : Set (Joint A)}

namespace Pairing
variable (h : G.Pairing T C R P a U Y p d E v b z X Q V s B J L)
include h

theorem oldUse : G.Uses T P.D R.L s B := h.old.mono h.sub

theorem lower_eq : G.component P.D s (P.X s B) = L := (h.shape.cell.eq h.lowFits).symm

theorem upper_eq : G.component P.D s (Q.X s J) = L := (h.shape.cell.eq h.highFits).symm

theorem upper_stays : G.Stays Q.D s (Q.X s J) := h.finish.web.stays _ _ h.new

theorem upper_sub : G.component Q.D s (Q.X s J) ⊆ L := by
  rw [← h.upper_eq]
  exact Stays.subset _ _ _ h.sub

theorem upper_force {c : A i} (hi : d i ≤ 0) (hf : G.Stays P.D s (force (Q.X s J) i c)) :
    G.Stays Q.D s (force (Q.X s J) i c) := by
  by_contra hn
  obtain ⟨r,hr,hr'⟩ := (h.nearUpper.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  let y := p + r • (-d)
  have hh : p i ≤ y i := le_add_of_nonneg_right (mul_nonneg (le_of_lt hr') (neg_nonneg.mpr hi))
  have ht := (h.revalue h.new hr).strict i c hn
  have he := (G.change_le Q.D s (fill P.D y z) (force (Q.X s J) i c) hh).trans_lt ht
  rw [G.change_reprice _ _ _ _ h.sub,hf.zero] at he
  exact (lt_irrefl (0:ℝ)) he

theorem members (hi : Controller L i) (hd : d i ≤ 0) :
    L ⊆ G.component Q.D s (Q.X s J) := by
  intro c hc
  have hh : force (Q.X s J) i (c i) = point c := by
    funext j
    by_cases hj : j = i
    · subst j; simp [force,point]
    rw [force,update_of_ne hj]
    exact fixed_rivals h.shape.thin hi h.highFits (fits_point.mpr hc) j hj
  have ht := h.upper_force (c:=c i) hd (by rw [hh]; exact h.shape.cell.stays (fits_point.mpr hc))
  have he := h.upper_stays.component.force h.upper_stays.fits ht
  rw [hh] at he
  exact fits_point.mp he

theorem keep_action (hx : Fits L x) (ht : G.Stays Q.D s x)
    (hd : Controller L i → d i ≤ 0) (c : A i) (hc : G.Stays P.D s (force x i c)) :
    G.Stays Q.D s (force x i c) := by
  by_cases hi : Controller L i
  · exact h.upper_stays.component.stays ((h.shape.cell.force hx hc).mono (h.members hi (hd hi)))
  have he : force x i c = x := by
    have hh := h.shape.cell.alone hx hi c hc
    rw [force,← hh,update_eq_self]
  rw [he]; exact ht

theorem nz (hi : Controller L i) : d i ≠ 0 := by
  have ht := h.shape.cell.not_alone (h.shape.thin.rect h.shape.cell.nonempty) h.lowFits hi
  have hb := h.sides.line Subset.rfl h.oldUse.1
  exact fun he => ht (hb.alone (h.shape.cell.stays h.lowFits)
    ((h.band.capped (h.meet h.old.1).here).cap _ _ h.oldUse) he)

end Pairing

end Game
end SG
end
end

/-! ## GameTheory.Match.Sign -/
section
/-! Controller coordinates separate the sides. The side with larger coordinate minimum does not touch the controller's floor and permits all needed mixtures. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {X : Reps S A} {J L : Set (Joint A)}

namespace Pairing
variable (h : G.Pairing T C R P a U Y p d E v b z X Q V s B J L)
include h

theorem ray : RayIn V p (-d) := by
  rw [h.same h.old.1]; exact h.sides.upper s h.oldUse.1

theorem free (hi : Controller L i) : G.low s η i < p i := by
  have ht := h.sides.down s h.oldUse.1
  exact (show i ∈ freeAt (G.low s η) (fun _ => 7/8) p from
    by_contra fun hn => h.nz hi (ht.free i hn)).1

theorem lower_side (hi : Controller L i) (hd : 0 < d i) :
    ∀ y ∈ closure U, p i ≤ y i := by
  have hm := h.meet h.old.1
  have hn := h.shape.cell.not_alone (h.shape.thin.rect h.shape.cell.nonempty) h.lowFits hi
  exact h.band.web.above h.seed.scene.obs h.oldUse hn hm.left hm.level
    (fun _ hy => h.band.capped hy) (hm.critical (h.seed.scene.regular s)) h.sides.lower hd

theorem upper_side (hi : Controller L i) (hd : d i < 0) :
    ∀ y ∈ closure V, p i ≤ y i := by
  have hm := h.meet h.old.1
  have hc := h.upper_stays.component
  have hh := hi.mono (h.members hi hd.le)
  have hn := hc.not_alone ((h.shape.thin.sub h.upper_sub).rect hc.nonempty) h.upper_stays.fits hh
  exact h.finish.web.above h.seed.scene.obs h.new hn hm.right hm.level
    (fun _ hy => h.finish.capped hy) (hm.critical (h.seed.scene.regular s))
    h.ray (neg_pos.mpr hd)

theorem anchor_side {y} (ha : G.Anchor T C s (closure U ∪ closure V) i y) (hy : y ∈ closure U)
    (hi : Controller L i) : d i ≤ 0 := by
  by_contra! hd
  obtain ⟨q,hq,hl⟩ := h.ray.less (i:=i) (neg_neg_of_pos hd)
  exact hl.not_le ((h.lower_side hi hd _ hy).trans (ha.small q (Or.inr (subset_closure hq))))

theorem lower_flexible (hi : Controller L i) (hd : 0 < d i) (hx : Fits L x) :
    x ∈ G.family P.D s η (closure U) (P.X s B) True := by
  right
  rw [h.lower_eq]
  refine ⟨trivial,⟨i,hi,?_⟩,hx⟩
  rintro ⟨y,hy,hh⟩
  exact ((h.free hi).trans_le (h.lower_side hi hd _ hy)).ne hh.symm

theorem upper_flexible (hi : Controller L i) (hd : d i < 0) (hx : Fits L x) :
    x ∈ G.family Q.D s η (closure V) (Q.X s J) True := by
  have ht := h.members hi hd.le
  refine Or.inr ⟨trivial,⟨i,hi.mono ht,?_⟩,hx.mono ht⟩
  rintro ⟨y,hy,hh⟩
  exact ((h.free hi).trans_le (h.upper_side hi hd _ hy)).ne hh.symm

end Pairing

end Game
end SG
end
end

/-! ## GameTheory.Match.Choose -/
section
/-! Choose from the lower side unless a controller points positively along the lower ray. The sign rule switches the common rate coordinate by coordinate, independently of the label and state. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {X : Reps S A} {J L : Set (Joint A)}

omit [∀ i, Nonempty (A i)] in
theorem family_trans {y r : Profile A} {m : Prop} (hs : G.Stays D s r)
    (hx : x ∈ G.family D s η K r m) (hy : y ∈ G.family D s η K x m) :
    y ∈ G.family D s η K r m := by
  rcases hy with rfl|⟨hm,hh,hf⟩
  · exact hx
  have he := hs.component.eq (family_fits hs hx)
  right
  rw [he]
  exact ⟨hm,hh,hf⟩

namespace Pairing
variable (h : G.Pairing T C R P a U Y p d E v b z X Q V s B J L)
include h

theorem old_label (hx : Fits L x) : Fits B x := by
  have hh := h.oldUse.mono h.band.sub
  exact hx.mono (h.shape.cell.sub (h.seed.label _ _ hh).1 h.band.sub
    h.lowFits (h.band.fits _ _ h.oldUse))

theorem choose : ∃ x, x ∈ G.family P.D s η (closure U) (P.X s B) True ∧
    x ∈ G.family Q.D s η (closure V) (Q.X s J) True ∧
    G.Source T C Q.D (switchRates Q.δ P.δ (fun i => 0 < d i)) s x := by
  by_cases he : ∃ i, Controller L i ∧ 0 < d i
  · obtain ⟨i,hi,hd⟩ := he
    refine ⟨_,h.lower_flexible hi hd h.highFits,family_self,?_⟩
    apply (h.finish.source _ _ h.new).shrink Subset.rfl
    intro j hj t
    have heq := h.shape.thin i j hi (hj.mono h.upper_sub)
    subst j
    exact (if_pos hd).symm
  refine ⟨P.X s B,family_self,?_,?_⟩
  · by_cases hh : P.X s B = Q.X s J
    · exact Or.inl hh
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
    have hc := h.lowFits.diff h.highFits hi
    exact h.upper_flexible hc (lt_of_le_of_ne (le_of_not_gt (fun h' => he ⟨i,hc,h'⟩))
      (h.nz hc)) h.lowFits
  apply (h.band.source _ _ h.oldUse).shrink h.sub
  intro i hi t
  have hh := hi.mono ((Stays.subset G s _ h.sub).trans h.lower_eq.subset)
  exact (if_neg (show ¬ 0 < d i from fun h' => he ⟨i,hh,h'⟩)).symm

theorem lower_book :
    G.Book T C P.D s (closure U) (P.X s B) (P.Z s B) True :=
  h.band.widen h.oldUse (by rw [h.lower_eq]; exact h.shape.thin)

theorem upper_book :
    G.Book T C Q.D s (closure V) (Q.X s J) (Q.Z s J) True :=
  h.finish.widen h.new (h.shape.thin.sub h.upper_sub)

theorem lower_family {y : Profile A} (hx : x ∈ G.family P.D s η (closure U) (P.X s B) True)
    (hy : y ∈ G.family Q.D s η (closure U ∪ closure V) x True) :
    y ∈ G.family P.D s η (closure U) (P.X s B) True :=
  family_trans h.lower_book.stays hx
    (family_mono h.sub (fun _ ht => ht.mono subset_union_left) hy)

theorem upper_family {y : Profile A} (hx : x ∈ G.family Q.D s η (closure V) (Q.X s J) True)
    (hy : y ∈ G.family Q.D s η (closure U ∪ closure V) x True) :
    y ∈ G.family Q.D s η (closure V) (Q.X s J) True :=
  family_trans h.upper_stays hx
    (family_mono Subset.rfl (fun _ ht => ht.mono subset_union_right) hy)

end Pairing

end Game
end SG
end
end

/-! ## GameTheory.Match.Quotes -/
section
/-! For each coordinate minimize over the union of the two closures, breaking ties by cost. Transport that side's prices and guards to the full piece. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {X : Reps S A} {J L : Set (Joint A)}

namespace Pairing
variable (h : G.Pairing T C R P a U Y p d E v b z X Q V s B J L)
include h

theorem return_access (i) (hc : a < c) : G.Access T C R Q.D c (Q.Z s J i) := by
  intro t ht hn
  have hu : Q.Z s J i t ∈ G.basin T C t a (z t) := h.finish.access _ _ h.new i t ht hn
  by_cases hd : t ∈ P.D
  · rw [h.inside hd] at hu
    exact h.later hd hc (Or.inr (subset_closure hu))
  rw [h.outside ht hd] at hu
  exact well_mono hc.le hu

theorem quote (hl : x ∈ G.family P.D s η (closure U) (P.X s B) True)
    (hr : x ∈ G.family Q.D s η (closure V) (Q.X s J) True) (i) :
    ∃ w, G.Prices T η w ∧ G.Credit T C Q.D s (closure U ∪ closure V) i w ∧
      (∀ y ∈ G.family Q.D s η (closure U ∪ closure V) x True,
        G.Term Q.D η s (closure U ∪ closure V) i w y) ∧
      ∀ c, a < c → G.Access T C R Q.D c w := by
  have hm := h.meet h.old.1
  obtain ⟨q,hq⟩ := anchor_exists h.seed.scene (hm.left.close.union hm.right.close)
    ⟨p,Or.inl hm.here⟩ s i
  rcases hq.mem with hu|hu
  · have hf := h.band.front s h.oldUse.1
    have hb := hf.box q hu
    have hp := hb _ h.oldUse.1
    have hk := h.lower_book
    refine ⟨_,(hk.prices i).fill hf.live hb,
      hq.credit hp hu (hk.cost i) (hf.equal q hu),?_,?_⟩
    · intro y hy
      have hy' := h.lower_family hl hy
      have ht := family_fits hk.stays hy'
      rw [h.lower_eq] at ht
      exact hq.term hp hu subset_union_left h.sub (hk.holds _ hy' i) (fun _ =>
        h.keep_action ht (family_stays h.upper_stays (h.upper_family hr hy)) (h.anchor_side hq hu))
    intro c hc
    exact ((h.band.access _ _ h.oldUse i).mono hc.le).fill
      (fun _ ht => h.later ht hc (Or.inl hu)) Q.D
  have hf := h.finish.front s h.old.1
  have hb := hf.box q hu
  have hp := hb _ h.old.1
  have hk := h.upper_book
  refine ⟨_,(hk.prices i).fill hf.live hb,
    hq.credit hp hu (hk.cost i) (hf.equal q hu),?_,?_⟩
  · exact fun _ hy => hq.term hp hu subset_union_right Subset.rfl
      (hk.holds _ (h.upper_family hr hy) i) (fun _ _ => id)
  intro c hc
  apply (h.return_access i hc).fill
  intro t ht
  apply h.later (h.sub ht) hc
  right
  rw [← h.same ht]; exact hu

theorem combine :
    ∃ x Z, Fits B x ∧ G.Source T C Q.D (switchRates Q.δ P.δ (fun i => 0 < d i)) s x ∧
      G.Book T C Q.D s (closure U ∪ closure V) x Z True ∧
      ∀ i c, a < c → G.Access T C R Q.D c (Z i) := by
  obtain ⟨x,hl,hr,hs⟩ := h.choose
  choose Z hp hc ht ha using h.quote hl hr
  have hx := family_fits h.lower_book.stays hl
  rw [h.lower_eq] at hx
  have he := family_stays h.upper_stays hr
  refine ⟨x,Z,h.old_label hx,hs,⟨he,hp,hc,fun _ hy i => ht i _ hy,
    fun hn => (hn trivial).elim,?_⟩,ha⟩
  intro _
  exact h.shape.thin.sub ((Stays.subset G s x h.sub).trans (h.shape.cell.eq hx).symm.subset)

end Pairing

end Game
end SG
end
end

/-! ## GameTheory.Match.Merge -/
section
/-! Reassemble all paired labels, take a bottom component and resume above the meeting. This discharges the crossing premise. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

variable {X : Reps S A} {J L : Set (Joint A)}

namespace Return
variable (h : G.Return T C R P a U Y p d E v b z X Q V)
include h

theorem combined (s B) (hu : G.Uses T Q.D R.L s B) :
    ∃ x Z, Fits B x ∧ G.Source T C Q.D (switchRates Q.δ P.δ (fun i => 0 < d i)) s x ∧
      G.Book T C Q.D s (closure U ∪ closure V) x Z True ∧
      ∀ i c, a < c → G.Access T C R Q.D c (Z i) := by
  obtain ⟨J,L,hj⟩ := h.pair hu
  exact hj.combine

theorem merge : ∃ W, G.Track T C R W a (closure U ∪ closure V) := by
  letI : Nonempty (Profile A) := ⟨point (Classical.arbitrary (Joint A))⟩
  choose! F Z hf hs hb ha using h.combined
  let N : Crew S A := ⟨Q.D,F,switchRates Q.δ P.δ (fun i => 0 < d i),Z,True⟩
  have hl : G.Listed T N.D R.L N.X :=
    ⟨h.finish.web.toValid,fun _ ht => h.band.web.list _ (h.sub ht),
      fun _ _ hu => (hb _ _ hu).stays⟩
  have hh : G.Record T C R N :=
    ⟨h.sub.trans h.band.sub,hl,h.finish.rates.switch h.band.rates _,hf,hs,
      fun hn => (hn trivial).elim⟩
  have hi (s) (ht : s ∈ N.D) : G.Island T C s a (closure U ∪ closure V) := by
    rw [h.same ht]; exact h.sides.island (h.sub ht)
  have hp : G.Packet T C R N a (closure U ∪ closure V) := by
    refine ⟨hh,h.lt,Or.inl (subset_closure h.band.here),hi,?_,hb,ha⟩
    intro y hy s hu t ht
    rcases hy with hy|hy
    · exact (h.band.agree hy _ (h.sub hu) _ (h.sub ht)).eq_of_nhds
    exact (h.finish.agree hy _ hu _ ht).eq_of_nhds
  have hd (y) (hy : y ∈ closure U ∪ closure V) : G.Aligned N.D η y :=
    hy.elim (fun hu => (h.band.aligned _ hu).sub h.sub) (h.finish.aligned _)
  obtain ⟨W,_,hw⟩ := hp.trim h.seed hd
  exact ⟨W,hw⟩

end Return

theorem crossing (G : Game S A) (T : Set S) {η : ℝ} (C : Smoothing I η) :
    G.Crossing T C := by
  intro R P a U Y p d h g hs hl ih
  have hj : G.Junction T C R P a U Y p d := ⟨h,g,hs,hl⟩
  obtain ⟨E,v,b,hb⟩ := hj.peak
  obtain ⟨z,hz⟩ := hj.launch hb
  obtain ⟨X,Q,V,hr⟩ := hz.recurse ih
  obtain ⟨W,hw⟩ := hr.merge
  exact ⟨W,_,hw⟩

end Game
end SG
end
end

/-! ## GameTheory.Uniform -/
section
/-!
# Uniform equilibrium payoff for a finite stochastic game

The only structural hypotheses are finiteness and nonempty action
sets. There are no hypotheses on the transition probabilities besides
being probability laws, and no bounds on the input payoffs. This file
does not import the independent quitting game result.
-/
noncomputable section
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)]

theorem uniform (G : Game S A) : G.HasUniform := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    refine ⟨fun _ _ => 0,fun _ _ => ⟨fun _ _ i => isEmptyElim i,1,?_⟩⟩
    exact fun _ _ _ i => isEmptyElim i
  | inr h => exact G.uniform_of_crossing (fun F T _ C => F.crossing T C)

/-- The conclusion with the order of all payoff quantifiers exposed.
The conjunction is uniform in the initial state, the player, the
horizon and the deviating behavior strategy. -/
theorem uniform_explicit (G : Game S A) :
    ∃ g : S → I → ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ (σ : History S A → S → (i : I) → Law (A i)) (K : ℕ),
        0 < K ∧ ∀ k : ℕ, K ≤ k → ∀ (z : S) (i : I),
          |G.total k z σ i / (k : ℝ) - g z i| ≤ ε ∧
          ∀ π : History S A → S → Law (A i),
            G.total k z (fun h s => Function.update (σ h s) i (π h s)) i /
              (k : ℝ) ≤ g z i + ε := by
  obtain ⟨g,hg⟩ := G.uniform
  refine ⟨g,fun ε hε => ?_⟩
  obtain ⟨σ,K,h⟩ := hg ε hε
  exact ⟨σ,K+1,Nat.succ_pos _,fun k hk => h k ((Nat.le_succ K).trans hk)⟩

end SG.Game
end
end

/-! ## GameTheory.Specification.General -/
section
/-! The trajectory formulation for arbitrary payoff and transition arrays. -/
noncomputable section
namespace PublicGame

theorem existence : Existence := by
  intro I S A _ _ _ _ _ r q hq
  let G : SG.Game S A := ⟨r,fun s a => ⟨q s a, hq s a⟩⟩
  obtain ⟨g,hg⟩ := G.uniform
  exact ⟨g,(same_payoff G g).mpr hg⟩

theorem uniform {I S : Type} {A : I → Type}
    [Fintype I] [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : S → Actions A → I → ℝ) (q : S → Actions A → S → ℝ) (hq : Transitions q) :
    ∃ g : S → I → ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Strategies S A) (K : ℕ), (∀ j, Allowed j (σ j)) ∧ 0 < K ∧
        ∀ k : ℕ, K ≤ k → ∀ (z : S) (i : I),
          |average r q k z σ i - g z i| ≤ ε ∧ ∀ π : Rule S A i, Allowed i π →
            average r q k z (Function.update σ i π) i ≤ g z i + ε :=
  existence I S A r q hq

end PublicGame
end
end

/-! ## Results -/

#check SG.Game.uniform
#print axioms SG.Game.uniform
#check SG.Game.uniform_explicit
#print axioms SG.Game.uniform_explicit
#check PublicGame.same_payoff
#print axioms PublicGame.same_payoff
#check PublicGame.uniform
#print axioms PublicGame.uniform
