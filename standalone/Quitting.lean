/-
Uniform equilibrium payoffs in finite stochastic games.
Quitting proof. Lean 4.19.0, mathlib v4.19.0.
Only mathlib is imported. For the target statements search for
GameTheory.Specification.Model and GameTheory.Specification.Quitting.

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
import Mathlib.Topology.Defs.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Ring.Nat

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

/-! ## GameTheory.Absorbing.Model -/
section
/-!
One live state is represented by none. Transition to some b gives the
permanent reward R b starting at the next stage. There is no restriction
on the reward at the stage of absorption.
-/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG

structure Absorbing (B : Type) {I : Type} (A : I → Type) [Fintype B] where
  r : Joint A → I → ℝ
  R : B → I → ℝ
  q : Joint A → Law (Option B)

variable {I B : Type} {A : I → Type} [Fintype B]

def Absorbing.game (G : Absorbing B A) : Game (Option B) A where
  r z a := z.elim (G.r a) G.R
  q z a := z.elim (G.q a) (fun b => Law.dirac (some b))

/-- This is precisely zero absorption at one pure profile and positive
absorption at every other pure profile. -/
def Absorbing.SingleSafe (G : Absorbing B A) : Prop :=
  ∃ c : Joint A, ∀ a, (G.q a).val none = 1 ↔ a = c

/-- A normalized instance. The existence theorem later removes both the
scale and the explicit lower bound on positive absorption probabilities. -/
structure Arena (B : Type) {I : Type} (A : I → Type) [Fintype B] extends Absorbing B A where
  c : Joint A
  κ : ℝ
  hκ : 0 < κ
  κ1 : κ ≤ 1
  safe : (q c).val none = 1
  risky : ∀ a, a ≠ c → κ ≤ 1 - (q a).val none
  stages : ∀ a i, r a i ∈ Icc (1/4:ℝ) (3/4)
  terminals : ∀ b i, R b i ∈ Icc (1/4:ℝ) (3/4)

namespace Arena
variable (G : Arena B A)

def surv (a : Joint A) := (G.q a).val none
def risk (a : Joint A) := 1 - G.surv a
def cash (a : Joint A) (i : I) := (G.q a).avg (fun z => z.elim 0 (fun b => G.R b i))

theorem surv_bounds (a : Joint A) : G.surv a ∈ Icc (0:ℝ) 1 :=
  ⟨(G.q a).nn _,(G.q a).le_one _⟩
theorem risk_bounds (a : Joint A) : G.risk a ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (G.surv_bounds a).2,sub_le_self _ (G.surv_bounds a).1⟩

@[simp] theorem risk_c : G.risk G.c = 0 := by simp [risk,surv,G.safe]

theorem next_avg (a : Joint A) (i : I) (k u : ℝ) :
    (G.q a).avg (fun z => z.elim u (fun b => k * G.R b i)) =
      k * G.cash a i + G.surv a * u := by
  let f : Option B → ℝ := fun z => k * z.elim 0 (fun b => G.R b i)
  let g : Option B → ℝ := fun z => if z = none then u else 0
  have e : (fun z : Option B => z.elim u (fun b => k * G.R b i)) = fun z => f z + g z := by
    funext z
    cases z <;> simp [f,g]
  rw [e,Law.add]
  unfold f g
  rw [Law.mul]
  simp [cash,surv,Law.avg]

theorem cash_bounds (a : Joint A) (i : I) :
    G.risk a * (1/4) ≤ G.cash a i ∧ G.cash a i ≤ G.risk a * (3/4) := by
  have e : G.risk a = (G.q a).avg (fun z => z.elim 0 (fun _ => (1:ℝ))) := by
    have hh : (fun z : Option B => z.elim 0 (fun _ => (1:ℝ))) =
        fun z => 1 - if z = none then 1 else 0 := by funext z; cases z <;> simp
    rw [hh,Law.sub,Law.const]
    simp [risk,surv,Law.avg]
  rw [e,← Law.mul_right,← Law.mul_right]
  constructor
  · apply Law.mono
    rintro (_|b)
    · simp
    · simpa using (G.terminals b i).1
  · apply Law.mono
    rintro (_|b)
    · simp
    · simpa using (G.terminals b i).2

theorem reward_bounds (z : Option B) (a : Joint A) (i : I) :
    G.game.r z a i ∈ Icc (0:ℝ) 1 := by
  cases z with
  | none =>
    change G.r a i ∈ _
    constructor <;> linarith [(G.stages a i).1,(G.stages a i).2]
  | some b =>
    change G.R b i ∈ _
    constructor <;> linarith [(G.terminals b i).1,(G.terminals b i).2]

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]

def p (x : Profile A) := (joint x).avg G.risk
def g (x : Profile A) (i : I) := (joint x).avg (fun a => G.cash a i)
def stage (x : Profile A) (i : I) := (joint x).avg (fun a => G.r a i)
def value (x : Profile A) (i : I) (u : ℝ) := G.g x i + (1-G.p x)*u
def H (x : Profile A) (y : I → ℝ) (i : I) := G.value x i (y i)

theorem avg_surv (x : Profile A) : (joint x).avg G.surv = 1 - G.p x := by
  unfold p risk
  rw [Law.sub,Law.const,sub_sub_cancel]

theorem p_bounds (x : Profile A) : G.p x ∈ Icc (0:ℝ) 1 :=
  ⟨Law.lower _ (fun a => (G.risk_bounds a).1),Law.upper _ (fun a => (G.risk_bounds a).2)⟩

theorem stage_bounds (x : Profile A) (i : I) : G.stage x i ∈ Icc (0:ℝ) 1 :=
  ⟨Law.lower _ (fun a => (G.reward_bounds none a i).1),
    Law.upper _ (fun a => (G.reward_bounds none a i).2)⟩

theorem g_bounds (x : Profile A) (i : I) :
    G.p x * (1/4) ≤ G.g x i ∧ G.g x i ≤ G.p x * (3/4) := by
  unfold p g
  rw [← Law.mul_right,← Law.mul_right]
  exact ⟨Law.mono _ (fun a => (G.cash_bounds a i).1),Law.mono _ (fun a => (G.cash_bounds a i).2)⟩

theorem value_bounds (x : Profile A) (i : I) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    G.value x i u ∈ Icc (0:ℝ) 1 := by
  have h0 := (G.p_bounds x).1
  have h1 := (G.p_bounds x).2
  unfold value
  constructor
  · nlinarith [(G.g_bounds x i).1,hu.1]
  · nlinarith [(G.g_bounds x i).2,hu.2]

@[simp] theorem p_point (a : Joint A) : G.p (point a) = G.risk a := by simp [p]
@[simp] theorem g_point (a : Joint A) (i : I) : G.g (point a) i = G.cash a i := by simp [g]
@[simp] theorem stage_point (a : Joint A) (i : I) : G.stage (point a) i = G.r a i := by simp [stage]

theorem value_avg (x : Profile A) (i : I) (u : ℝ) :
    G.value x i u = (joint x).avg (fun a => G.cash a i + G.surv a * u) := by
  rw [Law.add,Law.mul_right,G.avg_surv]
  rfl

theorem value_zero {x : Profile A} (hp : G.p x = 0) (i : I) (u : ℝ) :
    G.value x i u = u := by
  unfold value
  rw [hp]
  linarith [(G.g_bounds x i).1,(G.g_bounds x i).2]

@[simp] theorem value_c (i : I) (u : ℝ) : G.value (point G.c) i u = u :=
  G.value_zero (by simp) i u

theorem value_linear (x : Profile A) (i j : I) (u : ℝ) (w : Law (A j)) :
    G.value (update x j w) i u =
      w.avg (fun b => G.value (update x j (Law.dirac b)) i u) := by
  simp only [G.value_avg]
  exact joint_update _ _ _ _

theorem value_mix (x : Profile A) (i j : I) (u : ℝ) (w w' : Law (A j)) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    G.value (update x j (w.mix w' t ht)) i u =
      (1-t)*G.value (update x j w) i u + t*G.value (update x j w') i u := by
  simp only [G.value_avg]
  exact joint_mix _ _ _ _ _ _ _

theorem risky_update (x : Profile A) (i : I) {b : A i} (hb : b ≠ G.c i) :
    G.κ ≤ G.p (update x i (Law.dirac b)) := by
  let q := joint (update x i (Law.dirac b))
  have he : q.avg G.risk = q.avg (fun a => max G.κ (G.risk a)) := by
    apply Law.cong
    intro a ha
    have hn : a ≠ G.c := fun e => hb ((joint_dirac x i b ha).symm.trans (congrFun e i))
    exact (max_eq_right (G.risky a hn)).symm
  exact (q.lower (fun a => le_max_left _ (G.risk a))).trans_eq he.symm

theorem p_zero_iff (x : Profile A) : G.p x = 0 ↔ x = point G.c := by
  refine ⟨?_,fun h => by rw [h]; simp⟩
  intro hp
  funext i
  apply Law.eq_dirac_of_support
  intro b hb
  by_contra hn
  have he : G.p x = (x i).avg (fun a => G.p (update x i (Law.dirac a))) :=
    joint_expand x i G.risk
  have hh := (x i).pos_term (f := fun a => G.p (update x i (Law.dirac a)))
    (fun a => (G.p_bounds _).1) hb (G.hκ.trans_le (G.risky_update x i hn))
  rw [← he,hp] at hh
  exact lt_irrefl _ hh

theorem continuous_p : Continuous G.p :=
  Law.continuous_avg continuous_joint (fun _ => continuous_const)
theorem continuous_g (i : I) : Continuous (fun x => G.g x i) :=
  Law.continuous_avg continuous_joint (fun _ => continuous_const)
theorem continuous_value {Z : Type} [TopologicalSpace Z] {x : Z → Profile A} {u : Z → ℝ}
    (i : I) (hx : Continuous x) (hu : Continuous u) :
    Continuous (fun z => G.value (x z) i (u z)) :=
  ((G.continuous_g i).comp hx).add ((continuous_const.sub (G.continuous_p.comp hx)).mul hu)

theorem continuous_H : Continuous (fun w : (I → ℝ) × Profile A => G.H w.2 w.1) :=
  continuous_pi fun i => G.continuous_value i continuous_snd ((continuous_apply i).comp continuous_fst)

/-- Absorbing continuations have exactly their permanent payoff for all strategies. -/
theorem at_terminal (k : ℕ) (b : B) (σ : Behavior (Option B) A) (i : I) :
    G.game.total k (some b) σ i = k * G.R b i := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    rw [Game.total_step]
    change (joint (σ [] (some b))).avg (fun a => G.R b i + (Law.dirac (some b)).avg
      (fun z => G.game.total k z (after σ (some b) a) i)) = _
    simp only [Law.dirac_avg,ih,Law.const,Nat.cast_succ]
    ring

/-- This recursion retains the realized action in the continuation. -/
theorem at_live (k : ℕ) (σ : Behavior (Option B) A) (i : I) :
    G.game.total (k+1) none σ i =
      G.stage (σ [] none) i + k * G.g (σ [] none) i +
      (joint (σ [] none)).avg (fun a =>
        G.surv a * G.game.total k none (after σ none a) i) := by
  rw [Game.total_step]
  change (joint (σ [] none)).avg (fun a => G.r a i + (G.q a).avg
    (fun z => G.game.total k z (after σ none a) i)) = _
  have eq (a : Joint A) : (fun z => G.game.total k z (after σ none a) i) =
      fun z : Option B => z.elim (G.game.total k none (after σ none a) i)
        (fun b => k * G.R b i) := by
    funext z
    cases z with
    | none => rfl
    | some b => exact G.at_terminal k b _ i
  simp only [eq,G.next_avg,Law.add,Law.mul,stage,g,add_assoc]

end Arena
end SG
end
end

/-! ## GameTheory.Absorbing.Punishment -/
section
/-! Punishment levels, one-step comparisons, and the rival inequality of
Section 1. The infimum is over all upper bounds achieved by fixed rivals.
A zero-risk response must also pass the live-reward test. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG

namespace Arena
variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

def switch (i : I) (b : A i) : Profile A := update (point G.c) i (Law.dirac b)
omit [Fintype I] in
@[simp] theorem switch_c (i : I) : G.switch i (G.c i) = point G.c :=
  update_eq_self i (point G.c)

def ratio (i : I) (b : A i) : ℝ :=
  if b = G.c i then -1 else G.g (G.switch i b) i / G.p (G.switch i b)
def rho (i : I) : ℝ :=
  univ.sup' ⟨G.c i,mem_univ _⟩ (G.ratio i)

theorem rho_max (i : I) : ∃ b : A i, G.ratio i b = G.rho i :=
  let ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup' ⟨G.c i,mem_univ _⟩ (G.ratio i)
  ⟨b,hb.symm⟩

theorem ratio_le (i : I) (b : A i) : G.ratio i b ≤ G.rho i :=
  le_sup' (G.ratio i) (mem_univ b)

theorem switch_value (i : I) {b : A i} (hb : b ≠ G.c i) (u : ℝ) :
    G.value (G.switch i b) i u =
      u + G.p (G.switch i b) * (G.ratio i b - u) := by
  have hp : 0 < G.p (G.switch i b) := G.hκ.trans_le (G.risky_update _ _ hb)
  unfold value ratio
  rw [if_neg hb,mul_sub,mul_div_cancel₀ _ hp.ne']
  ring

theorem switch_cap (i : I) (b : A i) {u : ℝ} (hu : G.rho i ≤ u) :
    G.value (G.switch i b) i u ≤ u := by
  by_cases h : b = G.c i
  · simp [h]
  rw [G.switch_value i h]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (G.p_bounds _).1
    (sub_nonpos.mpr ((G.ratio_le _ _).trans hu)))

theorem switch_strict (i : I) {b : A i} (hb : b ≠ G.c i) {u : ℝ} (hu : G.rho i < u) :
    G.value (G.switch i b) i u < u := by
  rw [G.switch_value i hb]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg
    (G.hκ.trans_le (G.risky_update _ _ hb)) (sub_neg.mpr ((G.ratio_le _ _).trans_lt hu)))

def Cap (i : I) (u : ℝ) (x : Profile A) : Prop :=
  ∀ b : A i, let z := update x i (Law.dirac b)
             G.value z i u ≤ u ∧ (G.p z = 0 → G.stage z i ≤ u)

def levels (i : I) : Set ℝ := {u | 1/4 ≤ u ∧ ∃ x, G.Cap i u x}
def m (i : I) : ℝ := sInf (G.levels i)

theorem top_cap (i : I) : (3/4:ℝ) ∈ G.levels i := by
  refine ⟨by norm_num,point G.c,?_⟩
  intro b
  dsimp only
  constructor
  · unfold value
    linarith [(G.g_bounds (update (point G.c) i (Law.dirac b)) i).2]
  · intro hp
    rw [(G.p_zero_iff _).mp hp, G.stage_point]
    exact (G.stages _ _).2

theorem m_le {i : I} {u : ℝ} (h : u ∈ G.levels i) : G.m i ≤ u :=
  csInf_le ⟨1/4,fun _ hu => hu.1⟩ h

theorem m_bounds (i : I) : G.m i ∈ Icc (1/4:ℝ) (3/4) :=
  ⟨le_csInf ⟨_,G.top_cap i⟩ (fun _ h => h.1),G.m_le (G.top_cap i)⟩

theorem m_unit (i : I) : G.m i ∈ Icc (0:ℝ) 1 := by
  constructor <;> linarith [(G.m_bounds i).1,(G.m_bounds i).2]

theorem safe_cap (i : I) {u : ℝ} (hr : G.r G.c i ≤ u) (hu : G.rho i ≤ u) :
    G.Cap i u (point G.c) := by
  intro b
  refine ⟨G.switch_cap i b hu, ?_⟩
  intro hp
  rw [(G.p_zero_iff _).mp hp,G.stage_point]
  exact hr

theorem m_le_rho {i : I} (h : G.r G.c i < G.rho i) : G.m i ≤ G.rho i :=
  G.m_le ⟨(G.stages _ _).1.trans h.le,point G.c,G.safe_cap i h.le le_rfl⟩

/-- For any product of rivals some action secures the current level in
the game with that level as live continuation. -/
theorem compare (i : I) (x : Profile A) :
    ∃ b : A i, G.m i ≤ G.value (update x i (Law.dirac b)) i (G.m i) := by
  let z := fun b : A i => update x i (Law.dirac b)
  let v := fun b => G.value (z b) i (G.m i)
  by_contra! h
  obtain ⟨a,_,ha⟩ := univ.exists_max_image v ⟨G.c i,mem_univ _⟩
  have hh : v a < G.m i := h a
  have hlo : 1/4 ≤ v a := by
    unfold v value
    nlinarith [(G.g_bounds (z a) i).1,(G.m_bounds i).1,(G.p_bounds (z a)).2]
  apply hh.not_le
  apply G.m_le
  refine ⟨hlo,x,?_⟩
  intro b
  change G.value (z b) i (v a) ≤ v a ∧ (G.p (z b) = 0 → G.stage (z b) i ≤ v a)
  constructor
  · apply le_trans _ (ha b (mem_univ b))
    change _ ≤ G.value (z b) i (G.m i)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh.le (sub_nonneg.mpr (G.p_bounds _).2))
  · intro hp
    have h' : G.value (z b) i (G.m i) < G.m i := h b
    rw [G.value_zero hp] at h'
    exact False.elim (lt_irrefl _ h')

omit [Fintype I] in
def pulseX (i : I) (b : A i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Profile A :=
  update (point G.c) i (((point G.c) i).mix (Law.dirac b) t ht)

theorem pulse_value (i : I) (b : A i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (j : I) (u : ℝ) :
    G.value (G.pulseX i b t ht) j u =
      (1-t)*u + t*G.value (G.switch i b) j u := by
  unfold pulseX switch
  rw [G.value_mix,update_eq_self,G.value_c]

theorem pulse_rival (i : I) (b : A i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    {j : I} (hji : j ≠ i) (a : A j) (u : ℝ) :
    G.value (update (G.pulseX i b t ht) j (Law.dirac a)) j u =
      (1-t)*G.value (G.switch j a) j u +
        t*G.value (update (G.switch i b) j (Law.dirac a)) j u := by
  unfold pulseX switch
  rw [update_comm hji.symm,G.value_mix,update_comm hji,update_eq_self,
    update_comm hji]

theorem pulse_p (i : I) (b : A i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    G.p (G.pulseX i b t ht) = t*G.p (G.switch i b) := by
  unfold pulseX switch p
  rw [joint_mix,update_eq_self]
  simp

/-- A unilateral exit by a rival cannot lower a player's conditional credit
below m when all of the player's own exits are strictly worse than m. -/
theorem rival {i j : I} (hji : j ≠ i) (b : A i) (hj : G.rho j < G.m j) :
    G.m j ≤ G.value (G.switch i b) j (G.m j) := by
  let v := fun a => G.value (G.switch j a) j (G.m j)
  obtain ⟨t,ht,ht1,hgap⟩ := small_positive (fun a => G.m j - v a) zero_lt_one
  let ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.le,ht1⟩
  obtain ⟨a,ha⟩ := G.compare j (G.pulseX i b t ht')
  rw [G.pulse_rival i b t ht' hji] at ha
  by_cases e : a = G.c j
  · subst a
    have eq : update (G.switch i b) j (Law.dirac (G.c j)) = G.switch i b := by
      unfold switch
      rw [update_comm hji.symm]
      rw [show update (point G.c) j (Law.dirac (G.c j)) = point G.c from G.switch_c j]
    rw [eq,G.switch_c,G.value_c] at ha
    nlinarith
  · have hlt : v a < G.m j := G.switch_strict j e hj
    have h1 := hgap a (sub_pos.mpr hlt)
    have h2 := (G.value_bounds (update (G.switch i b) j (Law.dirac a)) j (G.m_unit j)).2
    have h3 : 0 ≤ v a := (G.value_bounds _ _ (G.m_unit j)).1
    change G.m j ≤ (1-t)*v a + _ at ha
    nlinarith

end Arena
end SG
end
end

/-! ## GameTheory.Absorbing.Stationary -/
section
/-! Stationary punishments, uniformly over unrestricted behavior replies. -/
noncomputable section
open Function Set Finset
namespace SG.Arena

variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

/-- A deviator can change its current action distribution without changing
the opponents' distributions. The identity remains valid off path. -/
theorem dev_step (σ : Behavior (Option B) A) (k : ℕ) (i : I) (π : Reply (Option B) A i) :
    G.game.total (k+1) none (deviate σ i π) i =
      (π [] none).avg (fun b =>
        let x := update (σ [] none) i (Law.dirac b)
        G.stage x i + k * G.g x i + (joint x).avg
          (fun a => G.surv a * G.game.total k none
            (deviate (after σ none a) i (tailReply π none a)) i)) := by
  rw [G.at_live]
  simp only [after_deviate,stage,g,Law.add,Law.mul]
  change (joint (update (σ [] none) i (π [] none))).avg _ + _ + _ = _
  unfold deviate
  rw [joint_update,joint_update (σ [] none) i (π [] none),
    joint_update (σ [] none) i (π [] none)]

/-- The same constant pays for live-stage rewards at every horizon even
when the response avoids all risk at some histories. -/
theorem cap_bias {i : I} {u : ℝ} {x : Profile A} (hc : G.Cap i u x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b : A i, let z := update x i (Law.dirac b)
                              G.stage z i ≤ u + G.p z * D := by
  let z := fun b : A i => update x i (Law.dirac b)
  obtain ⟨D,hD,h⟩ := finite_bound (fun b => (G.stage (z b) i - u) / G.p (z b))
  refine ⟨D,hD,?_⟩
  intro b
  change G.stage (z b) i ≤ u + G.p (z b) * D
  rcases (G.p_bounds (z b)).1.eq_or_lt with he|he
  · rw [← he,zero_mul,add_zero]
    exact (hc b).2 he.symm
  · linarith [(div_le_iff₀ he).mp (h b)]

theorem cap_total {i : I} {u : ℝ} {x : Profile A} (hc : G.Cap i u x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ∀ π : Reply (Option B) A i,
      G.game.total k none (deviate (constBehavior x) i π) i ≤ k*u + D := by
  obtain ⟨D,hD,h⟩ := G.cap_bias hc
  refine ⟨D,hD,?_⟩
  intro k
  induction k with
  | zero => intro π; simpa using hD
  | succ k ih =>
    intro π
    rw [G.dev_step,Nat.cast_succ]
    apply Law.upper
    intro b
    let z := update x i (Law.dirac b)
    have e : (joint z).avg (fun a => G.surv a *
        G.game.total k none (deviate (constBehavior x) i (tailReply π none a)) i) ≤
        (1-G.p z) * (k*u+D) := by
      rw [← G.avg_surv,← Law.mul_right]
      exact Law.mono _ fun a => mul_le_mul_of_nonneg_left (ih _) (G.surv_bounds a).1
    have hv : G.g z i + (1 - G.p z)*u ≤ u := (hc b).1
    have hr : G.stage z i ≤ u + G.p z * D := h b
    apply le_trans (add_le_add (le_refl _) e)
    change G.stage z i + k * G.g z i + _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) k)]

theorem punish (i : I) {d : ℝ} (hd : 0 < d) :
    ∃ (x : Profile A) (D : ℝ), 0 ≤ D ∧ ∀ k : ℕ, ∀ π : Reply (Option B) A i,
      G.game.total k none (deviate (constBehavior x) i π) i ≤ k*(G.m i + d) + D := by
  obtain ⟨u,⟨_,x,hx⟩,hu⟩ := exists_lt_of_csInf_lt
    (show (G.levels i).Nonempty from ⟨_,G.top_cap i⟩)
    (show G.m i < G.m i + d by linarith)
  obtain ⟨D,hD,h⟩ := G.cap_total hx
  exact ⟨x,D,hD,fun k π => (h k π).trans
    (add_le_add (mul_le_mul_of_nonneg_left hu.le (by positivity)) le_rfl)⟩

theorem forever_total (k : ℕ) (i : I) :
    G.game.total k none (constBehavior (point G.c)) i = k * G.r G.c i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [G.at_live]
    have he : G.g (point G.c) i = 0 := by
      have h := G.g_bounds (point G.c) i
      rw [G.p_point,G.risk_c,zero_mul,zero_mul] at h
      exact le_antisymm h.2 h.1
    change G.stage (point G.c) i + k * G.g (point G.c) i +
      (joint (point G.c)).avg (fun a => G.surv a *
        G.game.total k none (constBehavior (point G.c)) i) = _
    rw [G.stage_point,he,Law.mul_right,G.avg_surv,ih,Nat.cast_succ,G.p_point,G.risk_c]
    ring

theorem safe_solution (hc : ∀ i, G.rho i ≤ G.r G.c i) :
    G.game.Uniform (fun z i => z.elim (G.r G.c i) (fun b => G.R b i)) := by
  choose D hd hD using fun i => G.cap_total (G.safe_cap i (le_refl _) (hc i))
  obtain ⟨M,_,hM⟩ := finite_bound D
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (M/ε)
  refine ⟨constBehavior (point G.c),K+1,?_⟩
  intro k hk z i
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hKk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
  have hbound := (div_lt_iff₀ hε).mp (hK.trans_le hKk)
  cases z with
  | none =>
    constructor
    · simp [Game.gamma,G.forever_total,mul_div_cancel_left₀ _ hk0.ne',hε.le]
    · intro π
      apply (div_le_iff₀ hk0).mpr
      change _ ≤ (G.r G.c i + ε) * _
      linarith [hD i k π,hM i]
  | some b =>
    simp [Game.gamma,G.at_terminal,mul_div_cancel_left₀ _ hk0.ne', hε.le]

end SG.Arena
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

/-! ## GameTheory.Absorbing.Cost -/
section
/-! Section 2. Inductively generated finite plans, their true infimum,
and its Lipschitz and stage inequalities. -/
noncomputable section
open Function Set Finset
namespace SG

namespace Arena
variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

def lower (d : ℝ) (i : I) := G.m i - d
def box (d : ℝ) := Icc (G.lower d) (fun _ => (1:ℝ))

theorem lower_mem {d : ℝ} (hd : 0 ≤ d) : G.lower d ∈ G.box d :=
  ⟨le_rfl,fun i => (sub_le_self _ hd).trans (G.m_unit i).2⟩

theorem in_unit {d : ℝ} (hd : d ≤ 1/8) {y : I → ℝ} (hy : y ∈ G.box d) (i : I) :
    y i ∈ Icc (0:ℝ) 1 := by
  have hl : G.m i - d ≤ y i := hy.1 i
  exact ⟨by linarith [(G.m_bounds i).1], hy.2 i⟩

def Allowed (d τ : ℝ) (x : Profile A) (y : I → ℝ) : Prop :=
  G.H x y ∈ G.box d ∧ ∀ i (b : A i),
    G.value (update x i (Law.dirac b)) i (y i) ≤
      G.H x y i + τ * (G.p x + G.p (update x i (Law.dirac b)))

/-- A chain has exactly three constructors. Its cost and starting promise
are indices, so an existence proof has to supply the permitted operations. -/
inductive Plan (d τ : ℝ) : (I → ℝ) → ℝ → Prop where
  | leaf {v} (hv : v ∈ G.box d) : Plan d τ v 1
  | gap {v y c} (hv : v ∈ G.box d) (tail : Plan d τ y c) :
      Plan d τ v (dist v y + c)
  | stage {x y c} (h : G.Allowed d τ x y) (tail : Plan d τ y c) :
      Plan d τ (G.H x y) ((1-G.p x)*c)

variable {G} {d τ : ℝ} {y v : I → ℝ} {c : ℝ}
theorem Plan.mem (h : G.Plan d τ y c) : y ∈ G.box d := by
  cases h with
  | leaf hv => exact hv
  | gap hv _ => exact hv
  | stage ha _ => exact ha.1

theorem Plan.nonneg (h : G.Plan d τ y c) : 0 ≤ c := by
  induction h with
  | leaf => norm_num
  | gap _ _ ih => exact add_nonneg dist_nonneg ih
  | stage _ _ ih => exact mul_nonneg (sub_nonneg.mpr (G.p_bounds _).2) ih

variable (G) (d τ)

/-- The extra initial gap extends the infimum to the ambient space.
On the box it is just the infimum of realizable costs, as proved below. -/
def costs (v : I → ℝ) : Set ℝ :=
  {u | ∃ y c, G.Plan d τ y c ∧ u = dist v y + c}

def U (v : I → ℝ) : ℝ := sInf (G.costs d τ v)

theorem costs_nonneg (v : I → ℝ) : ∀ u ∈ G.costs d τ v, (0:ℝ) ≤ u := by
  rintro _ ⟨y,c,h,rfl⟩
  exact add_nonneg dist_nonneg h.nonneg

theorem costs_nonempty (hd : 0 ≤ d) (v : I → ℝ) : (G.costs d τ v).Nonempty :=
  ⟨_,G.lower d,1,Plan.leaf (G.lower_mem hd),rfl⟩

variable {G d τ}
theorem Plan.cost_le (h : G.Plan d τ y c) : G.U d τ y ≤ c :=
  csInf_le ⟨0,G.costs_nonneg _ _ _⟩ ⟨y,c,h,by simp⟩

theorem Plan.gap_cost_le (h : G.Plan d τ y c) (v : I → ℝ) :
    G.U d τ v ≤ dist v y + c :=
  csInf_le ⟨0,G.costs_nonneg _ _ _⟩ ⟨y,c,h,rfl⟩

theorem realize (hv : v ∈ G.box d) {u : ℝ} (hu : u ∈ G.costs d τ v) :
    G.Plan d τ v u := by
  obtain ⟨y,c,h,rfl⟩ := hu
  exact Plan.gap hv h

variable (G) (τ)
theorem U_nonneg (hd : 0 ≤ d) (y : I → ℝ) : 0 ≤ G.U d τ y :=
  le_csInf (G.costs_nonempty d τ hd y) (G.costs_nonneg _ _ _)

theorem U_le_one (hy : y ∈ G.box d) : G.U d τ y ≤ 1 :=
  (Plan.leaf hy).cost_le

theorem continuous_U (hd : 0 ≤ d) : Continuous (G.U d τ) := by
  apply continuous_one_lip
  intro x y
  rw [sub_le_comm]
  apply le_csInf (G.costs_nonempty d τ hd y)
  rintro _ ⟨z,c,hc,rfl⟩
  linarith [hc.gap_cost_le x,dist_triangle x y z]

variable {G τ}
theorem drop {x : Profile A} (hd : 0 ≤ d) (hy : y ∈ G.box d)
    (ha : G.Allowed d τ x y) :
    G.U d τ (G.H x y) ≤ (1-G.p x)*G.U d τ y := by
  rcases (G.p_bounds x).2.eq_or_lt with e|e
  · rw [e,sub_self,zero_mul]
    simpa only [e,sub_self,zero_mul] using (Plan.stage ha (Plan.leaf hy)).cost_le
  rw [mul_comm,← div_le_iff₀ (sub_pos.mpr e)]
  apply le_csInf (G.costs_nonempty d τ hd y)
  intro u hu
  rw [div_le_iff₀ (sub_pos.mpr e),mul_comm]
  exact (Plan.stage ha (realize hy hu)).cost_le

theorem cheap (hd : 0 ≤ d) (hy : y ∈ G.box d) {a : ℝ} (h : G.U d τ y < a) :
    ∃ c, G.Plan d τ y c ∧ c < a := by
  obtain ⟨c,hc,he⟩ := exists_lt_of_csInf_lt (G.costs_nonempty d τ hd y) h
  exact ⟨c,realize hy hc,he⟩

variable (G) [Nonempty I]

def slack (y : I → ℝ) : ℝ := Finset.univ.inf' univ_nonempty (fun i => y i - G.rho i)

theorem slack_le (y : I → ℝ) (i : I) : G.slack y ≤ y i - G.rho i :=
  inf'_le (fun j => y j - G.rho j) (mem_univ i)

theorem slack_min (y : I → ℝ) : ∃ i, G.slack y = y i - G.rho i :=
  let ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun i => y i - G.rho i)
  ⟨i,hi⟩

theorem le_slack {u : ℝ} (h : ∀ i, u ≤ y i - G.rho i) : u ≤ G.slack y :=
  le_inf' _ _ fun i _ => h i

theorem continuous_slack : Continuous G.slack := by
  apply continuous_one_lip
  intro y z
  obtain ⟨i,hi⟩ := G.slack_min z
  linarith [G.slack_le y i,(abs_le.mp (coordinate_dist y z i)).2]

end Arena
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

/-! ## GameTheory.Absorbing.Realization -/
section
/-! Implementation. We propagate total reward inequalities through an
actual prefix, with monitor weights chosen before the current draw. -/
noncomputable section
open Function Set Finset
open SG.Identify
namespace SG.Arena
variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

/-- F is an upper bound on honest failure, h and e are the two errors.
The same horizon-independent additive constant works at all positive
initial weights. No player receives access to anyone's random seed. -/
structure Implements (d : ℝ) (v : I → ℝ) (F h e : ℝ) : Prop where
  prob : 0 ≤ F
  honest : 0 ≤ h
  error : 0 ≤ e
  play : ∃ D : ℝ, 0 ≤ D ∧ ∀ w : I → ℝ, (∀ i, 0 < w i) →
    ∃ σ : Behavior (Option B) A, ∀ (k : ℕ) (i : I),
      k*(v i-h)-D ≤ G.game.total k none σ i ∧
      G.game.total k none σ i ≤ k*(v i+h)+D ∧
      ∀ π : Reply (Option B) A i, G.game.total k none (deviate σ i π) i ≤
        k*(v i+e+budget d F w i)+D

variable {G} {d τ F h e h' e' : ℝ} {v y : I → ℝ} {x : Profile A}

theorem Implements.change (H : G.Implements d y F h e)
    (hh : dist v y + h ≤ h') (he : dist v y + e ≤ e') :
    G.Implements d v F h' e' := by
  obtain ⟨D,hD,hplay⟩ := H.play
  refine ⟨H.prob,(add_nonneg dist_nonneg H.honest).trans hh,
    (add_nonneg dist_nonneg H.error).trans he,D,hD,?_⟩
  intro w hw
  obtain ⟨σ,hσ⟩ := hplay w hw
  refine ⟨σ,fun k i => ?_⟩
  obtain ⟨hl,hu,hd⟩ := hσ k i
  obtain ⟨ha,hb⟩ := abs_le.mp (coordinate_dist v y i)
  have hk := Nat.cast_nonneg (α := ℝ) k
  refine ⟨le_trans ?_ hl, hu.trans ?_, fun π => (hd π).trans ?_⟩
  · exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl

theorem Implements.weaken (H : G.Implements d y F h e) (hh : h ≤ h') (he : e ≤ e') :
    G.Implements d y F h' e' :=
  H.change (by simpa using hh) (by simpa using he)

/-- At failure choose the player of largest weight and switch to that
player's stationary punishment. The other players have budget at least one. -/
theorem failure [Nonempty I] (hd : 0 < d) (hd' : d ≤ 1/8) (hy : y ∈ G.box d) :
    G.Implements d y 1 1 (2*d) := by
  choose p D hD hp using fun i => G.punish i hd
  obtain ⟨M,hM,hM'⟩ := finite_bound D
  refine ⟨zero_le_one,zero_le_one,by positivity,M,hM,?_⟩
  intro w hw
  obtain ⟨j,_,hj⟩ := univ.exists_max_image w univ_nonempty
  refine ⟨constBehavior (p j),fun k i => ?_⟩
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hyi := G.in_unit hd' hy i
  have hn := G.game.total_range G.reward_bounds k none (constBehavior (p j)) i
  refine ⟨le_trans ?_ hn.1,hn.2.trans ?_,?_⟩
  · nlinarith [hyi.2]
  · nlinarith [hyi.1]
  intro π
  by_cases he : j = i
  · subst j
    have hl : G.m i - d ≤ y i := hy.1 _
    have h0 := Identify.nonneg hd.le zero_le_one hw i
    exact (hp i k π).trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk) (hM' i))
  · have hb := wrong hd hw he (hj i (mem_univ _))
    apply (G.game.total_range G.reward_bounds k none _ i).2.trans
    nlinarith [hyi.1]

/-- Propagation through a prescribed stage, before the stopping rule is chosen. -/
theorem Implements.step (H : G.Implements d y F h e) (hd : 0 < d)
    (hd' : d ≤ 1/8) (ha : G.Allowed d τ x y)
    (he' : 0 ≤ e')
    (he : ∀ i (b : A i), let z := update x i (Law.dirac b)
                         τ * (G.p x + G.p z) + (1-G.p z) * e ≤ e') :
    G.Implements d (G.H x y) ((1-G.p x)*F) ((1-G.p x)*h) e' := by
  obtain ⟨D,hD,hplay⟩ := H.play
  have hn := sub_nonneg.mpr (G.p_bounds x).2
  have hF := mul_nonneg hn H.prob
  have hh := mul_nonneg hn H.honest
  refine ⟨hF,hh,he',D+1,by positivity,?_⟩
  intro w hw
  let f := fun a => G.surv a * F
  let w' := Identify.next d x f w
  have hw' (a : Joint A) (i : I) : 0 < w' a i :=
    next_pos hd (fun a => mul_nonneg (G.surv_bounds a).1 H.prob) hw a i
  choose t ht using fun a => hplay (w' a) (hw' a)
  let σ := prepend (fun _ => x) (fun (_ : Option B) a => t a)
  refine ⟨σ,?_⟩
  intro k i
  have hi := G.in_unit hd' ha.1 i
  have hr := G.stage_bounds x i
  have hs : 1-G.p x ≤ 1 := sub_le_self _ (G.p_bounds x).1
  have hk := Nat.cast_nonneg (α := ℝ) k
  cases k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,Game.total_zero,zero_add,zero_sub]
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  | succ k =>
    have htot :
        G.game.total (k+1) none σ i =
        G.stage x i + k * G.g x i +
          (joint x).avg (fun a => G.surv a * G.game.total k none (t a) i) := G.at_live k σ i
    rw [htot,Nat.cast_succ]
    have hlow : (1-G.p x) * (k*(y i-h)-D) ≤
        (joint x).avg (fun a => G.surv a * G.game.total k none (t a) i) := by
      rw [← G.avg_surv,← Law.mul_right]
      exact Law.mono _ fun a => mul_le_mul_of_nonneg_left (ht a k i).1 (G.surv_bounds a).1
    have hhigh : (joint x).avg (fun a => G.surv a * G.game.total k none (t a) i) ≤
        (1-G.p x) * (k*(y i+h)+D) := by
      rw [← G.avg_surv,← Law.mul_right]
      exact Law.mono _ fun a => mul_le_mul_of_nonneg_left (ht a k i).2.1 (G.surv_bounds a).1
    have heq : G.H x y i = G.g x i + (1-G.p x)*y i := rfl
    have hD' := mul_le_of_le_one_left hD hs
    constructor
    · apply le_trans _ (add_le_add le_rfl hlow)
      rw [heq]
      have hv := hi.2
      rw [heq] at hv
      linarith [hr.1]
    constructor
    · apply le_trans (add_le_add le_rfl hhigh)
      rw [heq]
      have hv := hi.1
      rw [heq] at hv
      linarith [hr.2]
    intro π
    rw [G.dev_step]
    apply Law.upper
    intro b
    let z := update x i (Law.dirac b)
    let P := fun a => tailReply π none a
    let B' := fun a => budget d F (w' a) i
    let B0 := budget d ((1-G.p x)*F) w i
    have hB0 : 0 ≤ B0 := Identify.nonneg hd.le hF hw i
    have hB : (joint z).avg (fun a => G.surv a * B' a) ≤ B0 := by
      unfold B0
      rw [← G.avg_surv]
      exact survive hd G.surv_bounds H.prob hw x i (Law.dirac b)
    have tail : (joint z).avg (fun a => G.surv a *
        G.game.total k none (deviate (t a) i (P a)) i) ≤
        (1-G.p z)*(k*(y i+e)+D) + k*B0 := by
      calc
        _ ≤ (joint z).avg (fun a => G.surv a * (k*(y i+e)+D) + k*(G.surv a * B' a)) := by
          apply Law.mono
          intro a
          apply le_trans (mul_le_mul_of_nonneg_left ((ht a k i).2.2 (P a)) (G.surv_bounds a).1)
          unfold B'
          exact le_of_eq (by ring)
        _ ≤ _ := by
          rw [Law.add,Law.mul_right,G.avg_surv,Law.mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (by positivity))
    apply le_trans (add_le_add le_rfl tail)
    change G.stage z i + k * G.g z i + _ ≤ ((k:ℝ)+1)*(G.H x y i+e'+B0)+(D+1)
    have hest : G.g z i + (1-G.p z)*y i + (1-G.p z)*e ≤ G.H x y i + e' := by
      have h1 : G.g z i + (1-G.p z)*y i ≤ G.H x y i + τ*(G.p x + G.p z) := ha.2 i b
      have h2 : τ*(G.p x + G.p z) + (1-G.p z)*e ≤ e' := he i b
      linarith
    have hD'' := mul_le_of_le_one_left hD (sub_le_self _ (G.p_bounds z).1 : 1-G.p z ≤ 1)
    linarith [mul_le_mul_of_nonneg_left hest (Nat.cast_nonneg (α := ℝ) k),
      (G.stage_bounds z i).2,hi.1]

end SG.Arena
end
end

/-! ## GameTheory.Absorbing.OneStage -/
section
/-! Lemma 2 and the uniform isolation estimate in Section 4. -/
noncomputable section
open Function Set Finset
namespace SG.Arena

variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

def score (y : I → ℝ) (x : Profile A) : Score A :=
  fun i b => G.value (update x i (Law.dirac b)) i (y i)

def response (y : I → ℝ) (x : Profile A) : Profile A := adjust x (G.score y x)

theorem mean_score (y : I → ℝ) (x : Profile A) (i : I) :
    (x i).avg (G.score y x i) = G.H x y i := by
  simpa only [score,H,update_eq_self] using
    (G.value_linear x i i (y i) (x i)).symm

theorem response_eq (y : I → ℝ) (x : Profile A) :
    G.response y x = x ↔ ∀ i (b : A i), G.score y x i b ≤ G.H x y i := by
  rw [response,adjust_fixed]
  simp only [G.mean_score]

theorem continuous_score (i : I) (b : A i) :
    Continuous (fun w : (I → ℝ) × Profile A => G.score w.1 w.2 i b) :=
  G.continuous_value i (continuous_snd.update i continuous_const)
    ((continuous_apply i).comp continuous_fst)

theorem continuous_response :
    Continuous (fun w : (I → ℝ) × Profile A => G.response w.1 w.2) :=
  continuous_adjust continuous_snd (G.continuous_score)

variable {G} {y : I → ℝ} {x : Profile A} {d τ : ℝ}

theorem fixed_allowed (hd : 0 ≤ d) (hd' : d ≤ 1/8) (hτ : 0 ≤ τ)
    (hy : y ∈ G.box d) (hx : G.response y x = x) : G.Allowed d τ x y := by
  have br := (G.response_eq _ _).mp hx
  constructor
  · constructor
    · intro i
      obtain ⟨b,hb⟩ := G.compare i x
      apply le_trans _ (br i b)
      let z := update x i (Law.dirac b)
      have h : G.m i ≤ G.g z i + (1-G.p z)*G.m i := hb
      have hl : G.m i - d ≤ y i := hy.1 i
      change G.m i - d ≤ G.g z i + (1-G.p z)*y i
      nlinarith [(G.p_bounds z).1,(G.p_bounds z).2]
    · intro i
      exact (G.value_bounds x i (G.in_unit hd' hy i)).2
  · intro i b
    exact (br i b).trans (le_add_of_nonneg_right
      (mul_nonneg hτ (add_nonneg (G.p_bounds _).1 (G.p_bounds _).1)))

variable [Nonempty I]

theorem fixed_safe (hd' : d ≤ 1/8) (hy : y ∈ G.box d) (hx : G.response y x = x)
    (hp : G.p x = 0) : G.H x y = y ∧ 0 ≤ G.slack y := by
  have he := (G.p_zero_iff _).mp hp
  subst x
  have hH : G.H (point G.c) y = y := funext fun i => G.value_c i (y i)
  refine ⟨hH, G.le_slack ?_⟩
  intro i
  obtain ⟨b,hb⟩ := G.rho_max i
  by_cases e : b = G.c i
  · subst b
    have he : G.ratio i (G.c i) = -1 := if_pos rfl
    linarith [(G.in_unit hd' hy i).1]
  have h := (G.response_eq _ _).mp hx i b
  rw [hH] at h
  change G.value (G.switch i b) i (y i) ≤ y i at h
  rw [G.switch_value i e,hb] at h
  have hp' : 0 < G.p (G.switch i b) := G.hκ.trans_le (G.risky_update _ _ e)
  nlinarith

variable (G)

/-- Strict advantage over every action other than the safe one. -/
def StrictAt (y : I → ℝ) (x : Profile A) : Prop :=
  ∀ i (b : A i), b ≠ G.c i → G.score y x i b < G.H x y i

omit [Nonempty I] in
theorem strict_open : IsOpen {w : (I → ℝ) × Profile A | G.StrictAt w.1 w.2} := by
  simp only [StrictAt,Set.setOf_forall]
  refine isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun b =>
    isOpen_iInter_of_finite (fun _ => ?_)))
  exact isOpen_lt (G.continuous_score i b) ((continuous_apply i).comp G.continuous_H)

omit [Nonempty I] in
theorem strict_fixed (hx : G.response y x = x) (h : G.StrictAt y x) : x = point G.c := by
  funext i
  apply Law.eq_dirac_of_support
  intro b hb
  have hb' : G.score y x i b = (x i).avg (G.score y x i) := by
    apply Law.on_support _ _ hb
    rw [G.mean_score]
    exact (G.response_eq _ _).mp hx i
  rw [G.mean_score] at hb'
  by_contra hn
  exact (h i b hn).ne hb'

theorem strict_point (hy : 0 < G.slack y) : G.StrictAt y (point G.c) := by
  intro i b hb
  have h : G.rho i < y i := by linarith [G.slack_le y i]
  change G.value (G.switch i b) i (y i) < G.value (point G.c) i (y i)
  rw [G.value_c]
  exact G.switch_strict i hb h

theorem isolation (d : ℝ) (hτ : 0 < τ) :
    ∃ υ : ℝ, 0 < υ ∧ ∀ y ∈ G.box d, τ/2 ≤ G.slack y → ∀ x : Profile A,
      G.response y x = x → G.p x ≠ 0 → υ ≤ G.p x := by
  let K := (G.box d ×ˢ (Set.univ : Set (Profile A))) ∩
    {w | τ/2 ≤ G.slack w.1} ∩ {w | G.StrictAt w.1 w.2}ᶜ
  have hK : IsCompact K := by
    apply IsCompact.inter_right _ G.strict_open.isClosed_compl
    exact (isCompact_Icc.prod isCompact_univ).inter_right
      (isClosed_le continuous_const (G.continuous_slack.comp continuous_fst))
  have pos (w : (I → ℝ) × Profile A) (hw : w ∈ K) : 0 < G.p w.2 := by
    apply lt_of_le_of_ne (G.p_bounds _).1
    intro he
    apply hw.2
    change G.StrictAt w.1 w.2
    rw [(G.p_zero_iff _).mp he.symm]
    exact G.strict_point ((half_pos hτ).trans_le hw.1.2)
  have low : ∃ v : ℝ, 0 < v ∧ ∀ w ∈ K, v ≤ G.p w.2 := by
    by_cases h : K.Nonempty
    · obtain ⟨w,hw,hm⟩ := hK.exists_isMinOn h (G.continuous_p.comp continuous_snd).continuousOn
      exact ⟨_, pos w hw, fun _ h' => hm h'⟩
    · exact ⟨1,zero_lt_one,fun w hw => (h ⟨w,hw⟩).elim⟩
  obtain ⟨v,hv,hl⟩ := low
  refine ⟨v,hv,fun y hy hs x hx hne => hl (y,x) ⟨⟨⟨hy,mem_univ _⟩,hs⟩,?_⟩⟩
  exact fun h => hne ((G.p_zero_iff _).mpr (G.strict_fixed hx h))

end SG.Arena
end
end

/-! ## GameTheory.Absorbing.Pulse -/
section
/-! The small unilateral move of Lemma 3. This is a permitted approximate
step, not an exact Nash step. In particular the rival error must be charged
to the probability of absorption of the rival action. -/
noncomputable section
open Function Set Finset
namespace SG.Arena

variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

structure Accuracy (d τ : ℝ) : Prop where
  hd : 0 < d
  small : d ≤ 1/8
  ht : 0 < τ
  le : τ ≤ d
  margin : ∀ i, G.rho i < G.m i - d → τ < G.m i - d - G.rho i

def length (τ : ℝ) := G.κ * τ / 2

def line (y : I → ℝ) (i : I) (b : A i) (t : ℝ) (j : I) :=
  (1-t)*y j + t*G.value (G.switch i b) j (y j)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem length_pos {τ : ℝ} (ht : 0 < τ) : 0 < G.length τ :=
  half_pos (mul_pos G.hκ ht)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem length_le {τ : ℝ} (ht : 0 ≤ τ) : G.length τ ≤ τ / 2 :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_left ht G.κ1) (by norm_num)

theorem continuous_line (y : I → ℝ) (i : I) (b : A i) : Continuous (G.line y i b) := by
  apply continuous_pi
  intro j
  unfold line
  fun_prop

@[simp] theorem line_zero (y : I → ℝ) (i : I) (b : A i) : G.line y i b 0 = y := by
  funext j
  simp [line]

theorem pulse_line (y : I → ℝ) (i : I) (b : A i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    G.H (G.pulseX i b t ht) y = G.line y i b t :=
  funext fun _ => G.pulse_value _ _ _ _ _ _

theorem line_own (y : I → ℝ) (i : I) {b : A i} (hb : b ≠ G.c i) (t : ℝ) :
    G.line y i b t i = y i - t*G.p (G.switch i b)*(y i - G.ratio i b) := by
  unfold line
  rw [G.switch_value i hb]
  ring

variable {G} {d τ : ℝ} {y : I → ℝ} {i : I} {b : A i}

theorem line_lower (hd : d ≤ 1/8) (hy : y ∈ G.box d) (i : I) (b : A i)
    {t : ℝ} (ht : 0 ≤ t) (j : I) : y j - t ≤ G.line y i b t j := by
  unfold line
  nlinarith [(G.in_unit hd hy j).2,(G.value_bounds (G.switch i b) j (G.in_unit hd hy j)).1]

variable [Nonempty I]

theorem trigger (h : G.Accuracy d τ) (hy : y ∈ G.box d)
    (hs : G.slack y ≤ τ) :
    ∃ (i : I) (b : A i), b ≠ G.c i ∧ G.ratio i b = G.rho i ∧
      G.slack y = y i - G.rho i ∧ G.m i - d ≤ G.rho i := by
  obtain ⟨j,hj⟩ := G.slack_min y
  obtain ⟨a,ha⟩ := G.rho_max j
  have hl : G.m j - d ≤ y j := hy.1 _
  have hρ : G.m j - d ≤ G.rho j := by
    by_contra! hn
    linarith [h.margin _ hn]
  refine ⟨j,a,?_,ha,hj,hρ⟩
  intro e
  have hh : G.ratio j a = -1 := if_pos e
  linarith [h.small,(G.m_bounds j).1]

theorem line_mem (h : G.Accuracy d τ) (hy : y ∈ G.box d)
    (hs : 0 ≤ G.slack y) (hb : b ≠ G.c i) (hρ : G.ratio i b = G.rho i)
    (hm : G.m i - d ≤ G.rho i) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (htd : t ≤ d) :
    G.line y i b t ∈ G.box d := by
  constructor
  · intro j
    have hl : G.m j - d ≤ y j := hy.1 j
    change G.m j - d ≤ G.line y i b t j
    by_cases e : j = i
    · subst j
      rw [G.line_own _ _ hb,hρ]
      have hpi := G.p_bounds (G.switch i b)
      have hty := mul_le_one₀ ht.2 hpi.1 hpi.2
      nlinarith [G.slack_le y i]
    · rcases lt_or_ge (G.rho j) (G.m j) with hj|hj
      · have hu := G.rival e b hj
        have hv : G.m j - d ≤ G.value (G.switch i b) j (y j) := by
          unfold value at *
          have hp := G.p_bounds (G.switch i b)
          nlinarith [hp.1,hp.2,h.hd]
        unfold line
        nlinarith [ht.1,ht.2]
      · linarith [line_lower h.small hy i b ht.1 j,G.slack_le y j]
  · intro j
    change G.line y i b t j ≤ 1
    unfold line
    have hy1 : y j ≤ 1 := hy.2 _
    nlinarith [ht.1,ht.2,(G.value_bounds (G.switch i b) j (G.in_unit h.small hy j)).2]

theorem pulse_allowed (h : G.Accuracy d τ) (hy : y ∈ G.box d)
    (hs : G.slack y ∈ Icc (0:ℝ) τ) (hb : b ≠ G.c i) (hρ : G.ratio i b = G.rho i)
    (he : G.slack y = y i - G.rho i) (hm : G.m i - d ≤ G.rho i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (htl : t ≤ G.length τ) :
    G.Allowed d τ (G.pulseX i b t ht) y := by
  have htd : t ≤ d := by linarith [G.length_le h.ht.le,h.le,h.hd]
  unfold Allowed
  rw [G.pulse_line]
  refine ⟨line_mem h hy hs.1 hb hρ hm ht htd,?_⟩
  intro j a
  have hnn := (G.p_bounds (G.pulseX i b t ht)).1
  have hnn' := (G.p_bounds (update (G.pulseX i b t ht) j (Law.dirac a))).1
  have hρj : G.rho j ≤ y j := by linarith [hs.1,G.slack_le y j]
  by_cases e : j = i
  · subst j
    rw [show update (G.pulseX i b t ht) i (Law.dirac a) = G.switch i a from
      update_idem _ _ _,G.pulse_p,G.line_own y i hb,hρ,← he]
    have ht0 := mul_nonneg ht.1 (G.p_bounds (G.switch i b)).1
    have hp0 := (G.p_bounds (G.switch i a)).1
    nlinarith [G.switch_cap _ a hρj,mul_le_mul_of_nonneg_left hs.2 ht0,
      mul_nonneg h.ht.le hp0]
  · rw [G.pulse_rival i b t ht e]
    by_cases ea : a = G.c j
    · subst a
      have eq : update (G.switch i b) j (Law.dirac (G.c j)) = G.switch i b := by
        unfold switch
        rw [update_comm (Ne.symm e)]
        rw [show update (point G.c) j (Law.dirac (G.c j)) = point G.c from G.switch_c j]
      rw [eq,G.switch_c,G.value_c]
      exact le_add_of_nonneg_right (mul_nonneg h.ht.le (add_nonneg hnn hnn'))
    · have hp := G.risky_update (G.pulseX i b t ht) j ea
      have h1 := (G.value_bounds (update (G.switch i b) j (Law.dirac a)) j
        (G.in_unit h.small hy j)).2
      have h0 := (G.value_bounds (G.switch i b) j (G.in_unit h.small hy j)).1
      have htκ : t ≤ τ * G.κ := by
        unfold length at htl
        nlinarith [ht.1]
      unfold line
      nlinarith [mul_le_mul_of_nonneg_left (G.switch_cap _ a hρj) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hp h.ht.le, mul_nonneg ht.1 h0,
        mul_le_mul_of_nonneg_left h1 ht.1, mul_nonneg h.ht.le hnn]


/-- The entire path is needed. A cheaper endpoint alone would not show
that it belongs to the same component. -/
theorem pulse_path (h : G.Accuracy d τ) (hy : y ∈ G.box d)
    (hs : G.slack y ∈ Icc (0:ℝ) τ) :
    ∃ z, G.U d τ z ≤ (1 - G.length τ * G.κ) * G.U d τ y ∧ G.slack z ≤ τ ∧
      JoinedIn {w | w ∈ G.box d ∧ G.U d τ w ≤ G.U d τ y ∧
        G.slack y - τ/2 ≤ G.slack w} y z := by
  obtain ⟨i,b,hb,hρ,he,hm⟩ := trigger h hy hs.2
  have hl := G.length_pos h.ht
  have hu := G.length_le h.ht.le
  have hl1 : G.length τ ≤ 1 := by linarith [h.small,h.le]
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) (G.length τ)) :
      G.line y i b t ∈ G.box d ∧
      G.U d τ (G.line y i b t) ≤ (1 - t*G.κ) * G.U d τ y := by
    have h0 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hl1⟩
    have ha := pulse_allowed h hy hs hb hρ he hm h0 ht.2
    rw [← G.pulse_line _ _ _ _ h0]
    refine ⟨ha.1, (drop h.hd.le hy ha).trans ?_⟩
    rw [G.pulse_p]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (G.risky_update _ _ hb) ht.1) _)
      (G.U_nonneg τ h.hd.le y)
  refine ⟨G.line y i b (G.length τ),(hh _ ⟨hl.le,le_rfl⟩).2,?_,?_⟩
  · apply le_trans (G.slack_le _ i)
    rw [G.line_own y i hb,hρ,← he]
    have hn := mul_nonneg (mul_nonneg hl.le (G.p_bounds (G.switch i b)).1) hs.1
    linarith [hs.2]
  · let p := fun t : ℝ => G.line y i b (t*G.length τ)
    have hp : Continuous p :=
      (G.continuous_line _ _ _).comp (continuous_id.mul continuous_const)
    refine ⟨Path.ofLine hp.continuousOn (by simp [p]) (by simp [p]),?_⟩
    intro a
    let t := a.val * G.length τ
    have ht : t ∈ Icc (0:ℝ) (G.length τ) := ⟨mul_nonneg a.property.1 hl.le,
      mul_le_of_le_one_left hl.le a.property.2⟩
    have hm' := hh t ht
    refine ⟨hm'.1,hm'.2.trans ?_,G.le_slack ?_⟩
    · exact mul_le_of_le_one_left (G.U_nonneg τ h.hd.le y)
        (sub_le_self _ (mul_nonneg ht.1 G.hκ.le))
    · intro j
      change G.slack y - τ/2 ≤ G.line y i b t j - G.rho j
      linarith [G.slack_le y j,line_lower h.small hy i b ht.1 j,ht.2]

end SG.Arena
end
end

/-! ## GameTheory.Absorbing.Zero -/
section
/-! Proposition 4, the infimum of finite-plan costs is zero. -/
noncomputable section
open Set
namespace SG.Arena
variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [Nonempty I] (G : Arena B A)
  {d τ : ℝ}

/-- The stationary branch has already been dealt with when no such j exists. -/
theorem zero_cost (h : G.Accuracy d τ) (bad : ∃ j, G.r G.c j < G.rho j) :
    ∃ y ∈ G.box d, G.U d τ y = 0 := by
  have compact : IsCompact (G.box d) := isCompact_Icc
  have lm := G.lower_mem h.hd.le
  obtain ⟨v,hv,hmin⟩ := compact.exists_isMinOn ⟨_,lm⟩ (G.continuous_U τ h.hd.le).continuousOn
  refine ⟨v,hv,?_⟩
  by_contra hn
  let δ := G.U d τ v
  have hδ : 0 < δ := lt_of_le_of_ne (G.U_nonneg τ h.hd.le _) (Ne.symm hn)
  obtain ⟨υ,hυ,sep⟩ := G.isolation d h.ht
  let η := min υ (min (υ*δ) (G.length τ * G.κ * δ))
  have hη : 0 < η :=
    lt_min hυ (lt_min (mul_pos hυ hδ) (mul_pos (mul_pos (G.length_pos h.ht) G.hκ) hδ))
  have land (y) (hy : y ∈ G.box d) (x) (hx : G.response y x = x) :
      G.H x y ∈ G.box d ∧ G.U d τ (G.H x y) ≤ (1-G.p x) * G.U d τ y := by
    have ha := fixed_allowed h.hd.le h.small h.ht.le hy hx
    exact ⟨ha.1,drop h.hd.le hy ha⟩
  have bad' : ∃ u ∈ G.box d, G.slack u ≤ τ := by
    obtain ⟨j,hj⟩ := bad
    refine ⟨_,lm,(G.slack_le (G.lower d) j).trans ?_⟩
    unfold lower
    linarith [G.m_le_rho hj,h.ht,h.hd]
  let data : DescentData (I → ℝ) (Profile A) := {
    C := G.box d
    U := G.U d τ
    f := G.response
    H := fun y x => G.H x y
    p := G.p
    s := G.slack
    τ := τ
    η := η
    hτ := h.ht
    hη := hη
    convex := by
      intro y hy z hz a b ha hb hab
      constructor
      · intro i
        exact ((convex_Icc (𝕜 := ℝ) (G.lower d i) 1)
          (show y i ∈ Icc (G.lower d i) 1 from ⟨hy.1 _,hy.2 _⟩)
          (show z i ∈ Icc (G.lower d i) 1 from ⟨hz.1 _,hz.2 _⟩) ha hb hab).1
      · intro i
        exact ((convex_Icc (𝕜 := ℝ) (G.lower d i) 1)
          (show y i ∈ Icc (G.lower d i) 1 from ⟨hy.1 _,hy.2 _⟩)
          (show z i ∈ Icc (G.lower d i) 1 from ⟨hz.1 _,hz.2 _⟩) ha hb hab).2
    compact := compact
    cost := G.continuous_U τ h.hd.le
    fixed := G.continuous_response
    out := G.continuous_H
    prob := G.continuous_p
    slack := G.continuous_slack
    bounded := fun y hy => ⟨G.U_nonneg τ h.hd.le y,G.U_le_one τ hy⟩
    bad := bad'
    landing := fun y hy x hx => ⟨(land y hy x hx).1,(land y hy x hx).2.trans
      (mul_le_of_le_one_left (G.U_nonneg τ h.hd.le y) (sub_le_self _ (G.p_bounds x).1))⟩
    safe := fun _ hy _ hx => fixed_safe h.small hy hx
    strict := by
      intro y hy x hx hp
      have hpos : 0 < G.U d τ y := hδ.trans_le (hmin hy)
      have hp' : 0 < G.p x := lt_of_le_of_ne (G.p_bounds x).1 (Ne.symm hp)
      exact (land y hy x hx).2.trans_lt
        (mul_lt_of_lt_one_left hpos (sub_lt_self _ hp'))
    separate := by
      intro y hy hs x hx hp
      have hl := sep y hy hs x hx hp
      have hprod : η ≤ G.p x * G.U d τ y :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans
          (mul_le_mul hl (show δ ≤ G.U d τ y from hmin hy) hδ.le (G.p_bounds x).1)
      refine ⟨(min_le_left _ _).trans hl, (land y hy x hx).2.trans ?_⟩
      linarith
    pulse := by
      intro y hy hs ht
      obtain ⟨z,he,hz,hj⟩ := pulse_path h hy ⟨hs,ht⟩
      have hprod : η ≤ G.length τ * G.κ * G.U d τ y :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans
          (mul_le_mul_of_nonneg_left (show δ ≤ G.U d τ y from hmin hy)
            (mul_pos (G.length_pos h.ht) G.hκ).le)
      exact ⟨z,by linarith,hz,hj⟩ }
  exact data.impossible (cylinderFPP (point G.c))

theorem arbitrarily_cheap (h : G.Accuracy d τ) (bad : ∃ j, G.r G.c j < G.rho j)
    (e : ℝ) (he : 0 < e) : ∃ y c, G.Plan d τ y c ∧ c < e := by
  obtain ⟨y,hy,hu⟩ := G.zero_cost h bad
  exact ⟨y,cheap h.hd.le hy (hu.trans_lt he)⟩

end SG.Arena
end
end

/-! ## GameTheory.Absorbing.Cutoff -/
section
/-!
Stopping at the first small prescribed survival probability.
R is the prescribed probability of reaching this node divided by the
initial threshold. The elementary estimate on the cumulative error is
weaker than the logarithmic estimate in the manuscript, so τ is chosen
at most d².
-/
noncomputable section
open Set
namespace SG.Arena

private theorem account {R c d τ p q : ℝ} (hR : 1 ≤ R) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (ht : 0 ≤ τ) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    τ * (p + q) + (1-q)*(c*R + 2*d + τ*(R*(1-p)+1)) ≤
      c*R + 2*d + τ*(R+1) := by
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hn : 0 ≤ c*R + 2*d + τ*(R*(1-p)) :=
    add_nonneg (by positivity) (mul_nonneg ht (mul_nonneg hr (sub_nonneg.mpr hp.2)))
  have h1 := mul_nonneg hq.1 hn
  have h2 := mul_nonneg (mul_nonneg ht hp.1) (sub_nonneg.mpr hR)
  linarith

variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [Nonempty I] {G : Arena B A}
  {d τ R c : ℝ} {v : I → ℝ}

theorem Plan.cutoff (hp : G.Plan d τ v c) (h : G.Accuracy d τ) (hR : 1 ≤ R)
    (hc : c*R < 1) :
    ∃ F, F*R ≤ 1 ∧ G.Implements d v F (c*R+1/R) (c*R+2*d+τ*(R+1)) := by
  induction hp generalizing R with
  | leaf => linarith
  | @gap v y c hv tail ih =>
    have hdist := mul_le_mul_of_nonneg_left hR (dist_nonneg (x := v) (y := y))
    have hc' : c*R < 1 := by linarith [dist_nonneg (x := v) (y := y)]
    obtain ⟨F,hF,him⟩ := ih hR hc'
    exact ⟨F,hF,him.change (by linarith) (by linarith)⟩
  | @stage x y c ha tail ih =>
    let s := 1 - G.p x
    have hs : 0 ≤ s := sub_nonneg.mpr (G.p_bounds x).2
    have hs' : s ≤ 1 := sub_le_self _ (G.p_bounds x).1
    have hR' : 0 < R := zero_lt_one.trans_le hR
    have hcost : 0 ≤ s*c*R := mul_nonneg (mul_nonneg hs tail.nonneg) hR'.le
    have hdev : 0 ≤ s*c*R+2*d+τ*(R+1) :=
      add_nonneg (add_nonneg hcost (by linarith [h.hd])) (mul_nonneg h.ht.le (by linarith))
    have budget (i) (b : A i) :=
      account hR (mul_nonneg hs tail.nonneg) h.hd.le h.ht.le (G.p_bounds x)
        (G.p_bounds (Function.update x i (Law.dirac b)))
    by_cases ht : R*s ≤ 1
    · have hf := failure h.hd h.small tail.mem
      have he (i) (b : A i) :
          τ*(G.p x + G.p (Function.update x i (Law.dirac b))) +
            (1-G.p (Function.update x i (Law.dirac b)))*(2*d) ≤ s*c*R+2*d+τ*(R+1) := by
        apply le_trans _ (budget i b)
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (G.p_bounds _).2)
        have h0 := mul_nonneg h.ht.le (show 0 ≤ R*s+1 from
          add_nonneg (mul_nonneg hR'.le hs) zero_le_one)
        change 2*d ≤ s*c*R+2*d+τ*(R*s+1)
        linarith
      have hstep := hf.step h.hd h.small ha hdev he
      have hcoef : s ≤ 1/R := (le_div_iff₀ hR').mpr (by linarith)
      refine ⟨_,?_,hstep.weaken ?_ le_rfl⟩
      · change s*1*R ≤ 1
        linarith
      · change s*1 ≤ s*c*R+1/R
        rw [mul_one]
        exact hcoef.trans (le_add_of_nonneg_left hcost)
    · have hR2 := le_of_not_ge ht
      have hcost' : c*(R*s) < 1 := by
        change s*c*R < 1 at hc
        linarith
      obtain ⟨F,hF,hi⟩ := ih hR2 hcost'
      have he (i) (b : A i) :
          τ*(G.p x + G.p (Function.update x i (Law.dirac b))) +
            (1-G.p (Function.update x i (Law.dirac b)))*(c*(R*s)+2*d+τ*(R*s+1)) ≤
              s*c*R+2*d+τ*(R+1) := by
        rw [show c*(R*s) = s*c*R by ring]
        exact budget i b
      have hstep := hi.step h.hd h.small ha hdev he
      have hs0 : s ≠ 0 := by intro e; rw [e,mul_zero] at hR2; linarith
      have ht' : s*(1/(R*s)) = 1/R := by field_simp; ring
      refine ⟨_,?_,hstep.weaken ?_ le_rfl⟩
      · change s*F*R ≤ 1
        linarith
      · change s*(c*(R*s)+1/(R*s)) ≤ s*c*R+1/R
        rw [mul_add,ht']
        rw [show c*(R*s) = s*c*R by ring]
        exact add_le_add (mul_le_of_le_one_left hcost hs') le_rfl

/-- Start the post-plan weights at a common e. Take d=e², initially R=1/d,
and choose a plan of cost less than d². -/
theorem implement {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hd : d = e*e)
    (h : G.Accuracy d τ) (hτ : τ ≤ d*d)
    (hp : G.Plan d τ v c) (hc : c < d*d) :
    ∃ (σ : Behavior (Option B) A) (D : ℝ), 0 ≤ D ∧
      G.game.Bounds σ none v ((Fintype.card I + 7:ℝ)*e) D := by
  have hd0 := h.hd
  have hd1 : d ≤ 1 := by linarith [h.small]
  have hR : 1 ≤ 1/d := (le_div_iff₀ hd0).mpr (by linarith)
  have hcost : c*(1/d) < d := by
    rw [← mul_div_assoc,mul_one]
    exact (div_lt_iff₀ hd0).mpr hc
  obtain ⟨F,hF,hi⟩ := hp.cutoff h hR (hcost.trans_le hd1)
  have hFd : F ≤ d := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hd0,one_mul] at hF
    exact hF
  obtain ⟨D,hD,hplay⟩ := hi.play
  obtain ⟨σ,hσ⟩ := hplay (fun _ => e) (fun _ => he)
  refine ⟨σ,D,hD,?_⟩
  have hd' : d ≤ e := by nlinarith
  have h1 : 1/(1/d) = d := by simp
  have ht : τ*(1/d + 1) ≤ 2*d := by
    have ht' : τ/d ≤ d := (div_le_iff₀ hd0).mpr hτ
    rw [mul_add,← mul_div_assoc]
    simp only [mul_one]
    linarith [h.le]
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) he.le
  intro k i
  have hbudget : Identify.budget d F (fun _ => e) i ≤ (Fintype.card I + 2:ℝ)*e := by
    rw [hd]
    exact Identify.initial he (hFd.trans_eq hd) i
  obtain ⟨hl,hu,hdev⟩ := hσ k i
  have hk := Nat.cast_nonneg (α := ℝ) k
  refine ⟨le_trans ?_ hl,hu.trans ?_,fun π => (hdev π).trans ?_⟩
  · exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl

end SG.Arena
end
end

/-! ## GameTheory.Quitting -/
section
/-!
Unconditional theorem for the entire class of the short manuscript, and
an ordinary quitting-game corollary. The proof imports no multistate argument.
-/
noncomputable section
open Set Function
open scoped Classical
namespace SG
variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [Nonempty I]

namespace Arena

theorem normalized (G : Arena B A) : G.game.HasUniform := by
  by_cases h : ∀ i, G.rho i ≤ G.r G.c i
  · exact ⟨_,G.safe_solution h⟩
  push_neg at h
  apply G.game.hasUniform_of_bounds (fun _ _ => 0) (fun _ _ => 1)
  intro ε hε
  let C := (Fintype.card I+7:ℝ)
  have hC : 0 < C := by unfold C; positivity
  let e := min (1/8:ℝ) (ε/C)
  have he : 0 < e := lt_min (by norm_num) (div_pos hε hC)
  have he8 : e ≤ 1/8 := min_le_left _ _
  have he1 : e ≤ 1 := by linarith
  have heε : C*e ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  let d := e*e
  have hd : 0 < d := mul_pos he he
  have hd8 : d ≤ 1/8 := (mul_le_of_le_one_left he.le he1).trans he8
  obtain ⟨τ,hτ,hτd,hτm⟩ := small_positive (fun i => G.m i - d - G.rho i) (mul_pos hd hd)
  have acc : G.Accuracy d τ := ⟨hd,hd8,hτ,
    hτd.trans (mul_le_of_le_one_left hd.le (by linarith)),fun i hi => hτm i (sub_pos.mpr hi)⟩
  obtain ⟨y,c,hp,hc⟩ := G.arbitrarily_cheap acc h _ (mul_pos hd hd)
  obtain ⟨σ,D,hD,hs⟩ := implement he he1 rfl acc hτd hp hc
  let v : Option B → I → ℝ := fun z => z.elim y G.R
  have hv (z : Option B) (i : I) : v z i ∈ Icc (0:ℝ) 1 := by
    cases z with
    | none => exact G.in_unit hd8 hp.mem i
    | some b => exact G.reward_bounds (some b) G.c i
  refine ⟨v,⟨fun z i => (hv z i).1,fun z i => (hv z i).2⟩,σ,D,?_⟩
  intro z k i
  have hk := Nat.cast_nonneg (α := ℝ) k
  cases z with
  | none =>
    obtain ⟨l,u,b⟩ := hs k i
    change _ * (y i - _) - _ ≤ _ ∧ _ ≤ _ * (y i + _) + _ ∧
      ∀ π, _ ≤ _ * (y i + _) + _
    refine ⟨le_trans ?_ l,u.trans ?_,fun π => (b π).trans ?_⟩
    · exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_left heε _) hk) le_rfl
    · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl heε) hk) le_rfl
    · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl heε) hk) le_rfl
  | some b =>
    simp only [v,Option.elim_some,G.at_terminal]
    have hn := mul_nonneg hk hε.le
    refine ⟨by linarith,by linarith,fun _ => by linarith⟩

end Arena

namespace Absorbing

/-- All finite one-live-state games having exactly one pure profile with
zero absorption probability have a uniform equilibrium payoff. -/
theorem uniform_single_safe (G : Absorbing B A) (safe : G.SingleSafe) :
    G.game.HasUniform := by
  obtain ⟨c,hc⟩ := safe
  obtain ⟨κ,hκ,hκ1,hrisk⟩ :=
    small_positive (fun a => 1 - (G.q a).val none) zero_lt_one
  obtain ⟨M,hM,hbound⟩ := finite_bound
    (fun t : Option B × Joint A × I => |G.game.r t.1 t.2.1 t.2.2|)
  let a := 1/(4*(M+1))
  have ha : 0 < a := by unfold a; positivity
  have hm : a*(M+1) = 1/4 := by
    unfold a
    have : 0 < M+1 := by linarith
    field_simp
    ring
  have hb (z x i) : 1/2 + a*G.game.r z x i ∈ Icc (1/4:ℝ) (3/4) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hbound (z,x,i))
    change -M ≤ G.game.r z x i at hl
    change G.game.r z x i ≤ M at hu
    constructor <;> nlinarith
  let H : Arena B A := {
    r := fun x i => 1/2 + a*G.r x i
    R := fun b i => 1/2 + a*G.R b i
    q := G.q
    c := c
    κ := κ
    hκ := hκ
    κ1 := hκ1
    safe := (hc c).mpr rfl
    risky := fun x hx => (hrisk x (sub_pos.mpr
      (lt_of_le_of_ne ((G.q x).le_one _) (fun he => hx ((hc x).mp he))))).le
    stages := fun x i => hb none x i
    terminals := fun b i => hb (some b) c i }
  apply G.game.of_affine H.game a (1/2) ha rfl _ H.normalized
  intro z x i
  cases z <;> rfl

end Absorbing

namespace Quitting

/-- In the binary special case false means continue and true means quit.
The absorbing states are exactly the nonempty sets of quitters, encoded
as nonzero Boolean profiles. -/
abbrev Exit (I : Type) := {a : I → Bool // a ≠ fun _ => false}

def model (r R : (I → Bool) → I → ℝ) : Absorbing (Exit I) (fun _ : I => Bool) where
  r := r
  R b := R b.val
  q a := if h : a = (fun _ => false) then Law.dirac none else Law.dirac (some ⟨a,h⟩)

omit [Nonempty I] in
theorem single_safe (r R : (I → Bool) → I → ℝ) : (model r R).SingleSafe := by
  refine ⟨fun _ => false,?_⟩
  intro a
  by_cases h : a = (fun _ => false)
  · simp [model,h]
  · simp [model,h,Law.dirac]

/-- The actions, transition probabilities and rewards are specified above.
Only finiteness and nonemptiness of the player type are assumed. -/
theorem uniform (r R : (I → Bool) → I → ℝ) : (model r R).game.HasUniform :=
  (model r R).uniform_single_safe (single_safe r R)

end Quitting
end SG
end
end

/-! ## GameTheory.Specification.Quitting -/
section
/-!
# Independent quitting proof in the trajectory model

This file does not import either general existence theorem. The state
records the set of players who quit on the first quitting move.
-/
noncomputable section
open scoped Classical
namespace PublicGame.Quitting
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

abbrev Terminal (I : Type) := {a : I → Bool // a ≠ fun _ => false}
abbrev State (I : Type) := Option (Terminal I)

def next (s : State I) (a : I → Bool) : State I :=
  match s with
  | some b => some b
  | none => if h : a = (fun _ => false) then none else some ⟨a,h⟩

def q (s : State I) (a : I → Bool) (t : State I) : ℝ :=
  if t = next s a then 1 else 0

def reward (r R : (I → Bool) → I → ℝ) (s : State I) (a : I → Bool) :=
  s.elim (r a) (fun b => R b.val)

omit [DecidableEq I] [Nonempty I] in
theorem live (a : I → Bool) : next none a = none ↔ ∀ i, a i = false := by
  simp only [next]
  split
  next he => exact iff_of_true rfl (fun i => congrFun he i)
  next he => exact iff_of_false (by simp) (fun ha => he (funext ha))

omit [Nonempty I] in
theorem draws (r R : (I → Bool) → I → ℝ) :
    draw (SG.Quitting.model r R).game = q := by
  funext s a t
  cases s with
  | some b => simp [draw,SG.Absorbing.game,SG.Quitting.model,next,q,SG.Law.dirac]
  | none =>
    by_cases h : a = (fun _ => false) <;>
      simp [draw,SG.Absorbing.game,SG.Quitting.model,next,q,h,SG.Law.dirac]

theorem uniform (r R : (I → Bool) → I → ℝ) :
    ∃ g, UniformPayoff (A:=fun _ : I => Bool) (reward r R) q g := by
  obtain ⟨g,hg⟩ := SG.Quitting.uniform r R
  refine ⟨g,?_⟩
  rw [← draws r R]
  exact (same_payoff _ _).mpr hg

/-- Traditional convention with the permanent reward paid starting on
the first quitting move. The constant live payoff may be any vector. -/
theorem immediate (c : I → ℝ) (R : (I → Bool) → I → ℝ) :
    ∃ g, UniformPayoff (A:=fun _ : I => Bool)
      (reward (fun a => if a = (fun _ => false) then c else R a) R) q g :=
  uniform _ _

end PublicGame.Quitting
end
end

/-! ## GameTheory.Specification.OneLive -/
section
/-!
# One live state, with an explicit array of transition probabilities

For every action profile a and permanent state b, p a b is the
unconditional probability of a jump to b. The remaining mass stays
in the live state. The target at every permanent state is fixed.
Only the one-live-state proof is imported.
-/
noncomputable section
open Finset
open scoped Classical

namespace SG.Absorbing
variable {I B : Type} {A : I → Type} [Fintype I] [DecidableEq I] [Fintype B]
  [∀ i, Fintype (A i)] (G : Absorbing B A)

theorem permanent (b : B) (i : I) (k : ℕ) (σ : Behavior (Option B) A) :
    G.game.total k (some b) σ i = (k:ℝ) * G.R b i := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    rw [Game.total_step]
    change (joint (σ [] (some b))).avg (fun a => G.R b i + (Law.dirac (some b)).avg
      (fun z => G.game.total k z (after σ (some b) a) i)) = _
    simp only [Law.dirac_avg,ih,Law.const,Nat.cast_succ]
    ring

theorem at_exit {g : Option B → I → ℝ} (h : G.game.Uniform g) (b : B) : g (some b) = G.R b := by
  funext i
  symm
  apply eq_of_abs_sub_le_all
  intro ε hε
  obtain ⟨σ,K,hK⟩ := h ε hε
  have hu := (hK (K+1) (Nat.le_succ _) (some b) i).1
  rw [Game.gamma,G.permanent,mul_div_cancel_left₀ _ (by positivity)] at hu
  exact hu

end SG.Absorbing

namespace PublicGame.OneLive
variable {I B : Type} {A : I → Type} [Fintype B]

def reward (r : Actions A → I → ℝ) (R : B → I → ℝ) (s : Option B) (a : Actions A) :=
  s.elim (r a) R

def q (p : Actions A → B → ℝ) (s : Option B) (a : Actions A) (t : Option B) :=
  match s with
  | none => t.elim (1 - ∑ b, p a b) (p a)
  | some _ => if t = s then 1 else 0

theorem valid (p : Actions A → B → ℝ) (h₀ : ∀ a b, 0 ≤ p a b) (h₁ : ∀ a, ∑ b, p a b ≤ 1) :
    Transitions (q p) := by
  rintro (_|b) a
  · constructor
    · rintro (_|c)
      · exact sub_nonneg.mpr (h₁ a)
      · exact h₀ a c
    · rw [Fintype.sum_option]
      simp [q]
  · constructor
    · intro t
      simp only [q]
      split <;> norm_num
    · simp [q]

theorem uniform [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (A i)]
    (r : Actions A → I → ℝ) (R : B → I → ℝ) (p : Actions A → B → ℝ)
    (h₀ : ∀ a b, 0 ≤ p a b) (h₁ : ∀ a, ∑ b, p a b ≤ 1)
    (hs : ∃ c : Actions A, ∀ a, (∑ b, p a b) = 0 ↔ a = c) :
    ∃ v : I → ℝ, UniformPayoff (reward r R) (q p) (fun s => s.elim v R) := by
  let G : SG.Absorbing B A := ⟨r,R,fun a => ⟨q p none a, valid p h₀ h₁ none a⟩⟩
  have hs' : G.SingleSafe := by
    obtain ⟨c,hc⟩ := hs
    refine ⟨c,fun a => ?_⟩
    change 1 - (∑ b, p a b) = 1 ↔ a = c
    rw [← hc]
    constructor <;> intro h <;> linarith
  have eq : q p = draw G.game := by
    funext s a t
    cases s with
    | none => rfl
    | some b => simp [draw,G,SG.Absorbing.game,SG.Law.dirac,q]
  obtain ⟨g,hg⟩ := G.uniform_single_safe hs'
  have htarget : (fun s : Option B => s.elim (g none) R) = g := by
    funext s
    cases s with
    | none => rfl
    | some b => exact (G.at_exit hg b).symm
  refine ⟨g none,?_⟩
  rw [eq,htarget]
  exact (same_payoff G.game g).mpr hg

end PublicGame.OneLive
end
end

/-! ## Results -/

#check SG.Absorbing.uniform_single_safe
#print axioms SG.Absorbing.uniform_single_safe
#check SG.Quitting.uniform
#print axioms SG.Quitting.uniform
#check PublicGame.same_payoff
#print axioms PublicGame.same_payoff
#check PublicGame.OneLive.uniform
#print axioms PublicGame.OneLive.uniform
#check PublicGame.Quitting.uniform
#print axioms PublicGame.Quitting.uniform
#check PublicGame.Quitting.immediate
#print axioms PublicGame.Quitting.immediate
