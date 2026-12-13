import GameTheory.Specification.General
import GameTheory.Specification.Quitting

/-!
# Checking the trajectory probabilities using only conditional laws

A possible law gives a separate normalized distribution on each length
of play. It must be consistent under truncation. The action and transition
conditionals are imposed only when their denominators are positive.

The formula for the weight of a trajectory does not occur in the definition
of Matches. The characterization and uniqueness proof below derive it.
This file is a separate client. Neither existence proof uses it.
-/
noncomputable section
open Finset Function PublicGame
namespace Conditional
variable {I S : Type} {A : I → Type} {k : ℕ}

abbrev Laws (S : Type) {I : Type} (A : I → Type) :=
  (k : ℕ) → Play S A k → ℝ

def extend (h : Play S A k) (a : Actions A) (s : S) : Play S A (k+1) :=
  Fin.snoc (α:=fun _ => Actions A × S) h (a,s)

def now (z : S) (h : Play S A k) : S :=
  Fin.cons (α:=fun _ => S) z (fun t => (h t).2) (Fin.last k)

def history (z : S) (h : Play S A k) :=
  List.ofFn fun t => (current z h t,(h t).1)

def move [Fintype S] (P : Laws S A) (h : Play S A k) (a : Actions A) :=
  ∑ s, P (k+1) (extend h a s)

variable [Fintype I] [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]

structure Matches (q : S → Actions A → S → ℝ) (σ : Strategies S A)
    (z : S) (P : Laws S A) : Prop where
  probabilities : ∀ k, Probability (P k)
  consistent : ∀ k (h : Play S A k), ∑ a, move P h a = P k h
  actions : ∀ k (h : Play S A k), 0 < P k h → ∀ a,
    move P h a / P k h = ∏ i, σ i (history z h) (now z h) (a i)
  draw : ∀ k (h : Play S A k) a, 0 < move P h a → ∀ s,
    P (k+1) (extend h a s) / move P h a = q (now z h) a s

def payoff (r : S → Actions A → I → ℝ) (P : Laws S A) (k : ℕ) (z : S) (i : I) :=
  (∑ h : Play S A k, P k h * ∑ t, r (current z h t) (h t).1 i) / (k:ℝ)

/-- Both inequalities must hold for any laws with the specified conditionals. -/
def Uniform (r : S → Actions A → I → ℝ) (q : S → Actions A → S → ℝ)
    (g : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (σ : Strategies S A) (K : ℕ), (∀ j, Allowed j (σ j)) ∧ 0 < K ∧
    ∀ k : ℕ, K ≤ k → ∀ (z : S) (i : I),
      (∀ P, Matches q σ z P → |payoff r P k z i - g z i| ≤ ε) ∧
      ∀ π : Rule S A i, Allowed i π → ∀ P,
        Matches q (update σ i π) z P → payoff r P k z i ≤ g z i + ε

variable {q : S → Actions A → S → ℝ} {σ : Strategies S A} {z : S} {P : Laws S A}

section Observation
omit [Fintype I] [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]
variable (z : S) (h : Play S A k) (a : Actions A) (s : S)

theorem before (t : Fin k) : current z (extend h a s) t.castSucc = current z h t := by
  unfold current
  simp only [show t.castSucc.val = t.val from rfl]
  split
  · rfl
  let j : Fin k := ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  change (Fin.snoc (α:=fun _ => Actions A × S) h (a,s) j.castSucc).2 = (h j).2
  rw [Fin.snoc_castSucc]

theorem present : current z (extend h a s) (Fin.last k) = now z h := by
  cases k with
  | zero => rfl
  | succ k =>
    change (extend h a s (Fin.last k).castSucc).2 =
      Fin.cons (α:=fun _ => S) z (fun t => (h t).2) (Fin.last k).succ
    rw [Fin.cons_succ,extend,Fin.snoc_castSucc]

theorem past_before (t : Fin k) :
    past z (extend h a s) t.castSucc = past z h t := by
  change List.ofFn (fun j : Fin t.val =>
    let u := j.castLT (j.isLt.trans t.isLt)
    (current z (extend h a s) u.castSucc,(extend h a s u.castSucc).1)) = _
  simp only [past,before]
  simp only [extend,Fin.snoc_castSucc]

theorem past_present : past z (extend h a s) (Fin.last k) = history z h := by
  change List.ofFn (fun j : Fin k =>
    (current z (extend h a s) j.castSucc,(extend h a s j.castSucc).1)) = _
  simp only [before,history]
  simp only [extend,Fin.snoc_castSucc]

end Observation

omit [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)] in
theorem weight_step (q : S → Actions A → S → ℝ) (σ : Strategies S A)
    (z : S) (h : Play S A k) (a : Actions A) (s : S) :
    weight q σ z (extend h a s) = weight q σ z h *
      ((∏ i, σ i (history z h) (now z h) (a i)) * q (now z h) a s) := by
  unfold weight
  rw [Fin.prod_univ_castSucc]
  simp only [before,present,past_before,past_present]
  simp only [extend,Fin.snoc_last,Fin.snoc_castSucc]

def formula (q : S → Actions A → S → ℝ) (σ : Strategies S A) (z : S) :
    Laws S A := fun _ => weight q σ z

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem move_formula (hq : Transitions q) (σ : Strategies S A) (z : S)
    (h : Play S A k) (a : Actions A) :
    move (formula q σ z) h a =
      weight q σ z h * ∏ i, σ i (history z h) (now z h) (a i) := by
  simp only [move,formula,weight_step,← mul_sum,(hq _ _).2,mul_one]

theorem realizes (hq : Transitions q) (hs : ∀ j, Allowed j (σ j)) (z : S) :
    Matches q σ z (formula q σ z) := by
  constructor
  · exact fun n => ⟨weight_nn hq hs z,weights hq hs z n⟩
  · intro n h
    simp only [move_formula hq,← mul_sum]
    rw [← Fintype.prod_sum (fun i b => σ i (history z h) (now z h) b)]
    rw [prod_eq_one (fun i _ => (hs i _ _).2),mul_one]
    rfl
  · intro n h pos a
    rw [move_formula hq]
    exact mul_div_cancel_left₀ _ pos.ne'
  intro n h a pos s
  rw [move_formula hq] at pos ⊢
  rw [formula,weight_step,← mul_assoc]
  exact mul_div_cancel_left₀ _ pos.ne'

theorem moves_nn (hp : Matches q σ z P) (h : Play S A k) (a : Actions A) :
    0 ≤ move P h a :=
  sum_nonneg fun _ _ => (hp.probabilities _).1 _

theorem action_mass (hp : Matches q σ z P) (h : Play S A k) (a : Actions A) :
    move P h a = P k h * ∏ i, σ i (history z h) (now z h) (a i) := by
  rcases ((hp.probabilities k).1 h).eq_or_lt with he|pos
  · rw [← he,zero_mul]
    exact (sum_eq_zero_iff_of_nonneg (fun b _ => moves_nn hp h b)).mp
      ((hp.consistent k h).trans he.symm) a (mem_univ a)
  rw [mul_comm]
  exact (div_eq_iff pos.ne').mp (hp.actions k h pos a)

theorem outcome_mass (hp : Matches q σ z P) (h : Play S A k) (a : Actions A) (s : S) :
    P (k+1) (extend h a s) = move P h a * q (now z h) a s := by
  rcases (moves_nn hp h a).eq_or_lt with he|pos
  · rw [← he,zero_mul]
    exact (sum_eq_zero_iff_of_nonneg (fun t _ =>
      (hp.probabilities (k+1)).1 (extend h a t))).mp he.symm s (mem_univ s)
  rw [mul_comm]
  exact (div_eq_iff pos.ne').mp (hp.draw k h a pos s)

theorem determined (hp : Matches q σ z P) : P = formula q σ z := by
  funext n h
  induction n with
  | zero =>
    have he := (hp.probabilities 0).2
    rw [Fintype.sum_unique] at he
    rw [Subsingleton.elim h default]
    simpa [formula,weight] using he
  | succ n ih =>
    let u : Play S A n := Fin.init h
    let a := (h (Fin.last n)).1
    let s := (h (Fin.last n)).2
    have he : h = extend u a s := (Fin.snoc_init_self h).symm
    rw [he,outcome_mass hp,action_mass hp,ih]
    simp only [formula,weight_step,mul_assoc]

theorem unique (hq : Transitions q) (hs : ∀ i, Allowed i (σ i)) (z : S) :
    ∃! P : Laws S A, Matches q σ z P :=
  ⟨_,realizes hq hs z,fun _ hp => determined hp⟩

theorem value (hp : Matches q σ z P) (r : S → Actions A → I → ℝ) (k : ℕ) (i : I) :
    payoff r P k z i = average r q k z σ i := by
  rw [determined hp,average_eq]
  rfl

omit [Fintype I] [Fintype S] in
theorem allowed_update (hs : ∀ j, Allowed j (σ j)) (i : I)
    (π : Rule S A i) (hπ : Allowed i π) :
    ∀ j, Allowed j (update σ i π j) := by
  intro j
  by_cases h : j = i
  · subst j; simpa only [update_self] using hπ
  simpa only [update_of_ne h] using hs j

theorem same_target (hq : Transitions q) (r : S → Actions A → I → ℝ) (g : S → I → ℝ) :
    Uniform r q g ↔ UniformPayoff r q g := by
  constructor
  · intro h ε he
    obtain ⟨τ,K,hs,hK,b⟩ := h ε he
    refine ⟨τ,K,hs,hK,fun n hn s i => ⟨?_,?_⟩⟩
    · obtain ⟨R,hR,_⟩ := unique hq hs s
      rw [← value hR]
      exact (b n hn s i).1 R hR
    intro π hπ
    obtain ⟨R,hR,_⟩ := unique hq (allowed_update hs i π hπ) s
    rw [← value hR]
    exact (b n hn s i).2 π hπ R hR
  intro h ε he
  obtain ⟨τ,K,hs,hK,b⟩ := h ε he
  refine ⟨τ,K,hs,hK,fun n hn s i => ⟨?_,?_⟩⟩
  · intro R hR
    rw [value hR]
    exact (b n hn s i).1
  intro π hπ R hR
  rw [value hR]
  exact (b n hn s i).2 π hπ

theorem general [∀ i, Nonempty (A i)] (r : S → Actions A → I → ℝ)
    (q : S → Actions A → S → ℝ) (hq : Transitions q) :
    (∀ (σ : Strategies S A), (∀ i, Allowed i (σ i)) → ∀ z, ∃! P, Matches q σ z P) ∧
    ∃ g, Uniform r q g := by
  obtain ⟨g,hg⟩ := PublicGame.uniform r q hq
  exact ⟨fun _ hs s => unique hq hs s, g,(same_target hq r g).mpr hg⟩

theorem quitting [Nonempty I] (r R : (I → Bool) → I → ℝ) :
    (∀ (σ : Strategies (PublicGame.Quitting.State I) (fun _ : I => Bool)),
      (∀ i, Allowed i (σ i)) → ∀ z, ∃! P, Matches PublicGame.Quitting.q σ z P) ∧
    ∃ g, Uniform (A:=fun _ : I => Bool) (PublicGame.Quitting.reward r R)
      PublicGame.Quitting.q g := by
  have hq : Transitions (PublicGame.Quitting.q (I:=I)) := by
    rw [← PublicGame.Quitting.draws r R]
    exact PublicGame.valid _
  obtain ⟨g,hg⟩ := PublicGame.Quitting.uniform r R
  exact ⟨fun _ hs s => unique hq hs s, g,(same_target hq _ _).mpr hg⟩

end Conditional

#print Conditional.Laws
#print Conditional.extend
#print Conditional.now
#print Conditional.history
#print Conditional.move
#print Conditional.payoff
#print Conditional.Matches
#print Conditional.Uniform
#check Conditional.unique
#check Conditional.determined
#check Conditional.value
#check Conditional.same_target
#check Conditional.general
#check Conditional.quitting
#print axioms Conditional.unique
#print axioms Conditional.determined
#print axioms Conditional.value
#print axioms Conditional.same_target
#print axioms Conditional.general
#print axioms Conditional.quitting
