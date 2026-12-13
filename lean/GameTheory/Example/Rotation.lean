import GameTheory.Example.Step

/-!
# Cyclic play and its exact incentive bound

The designated player quits with probability one half. Everybody
else continues. The designated player advances every period.
-/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SG.FTV

def fair : Law Bool := (Law.dirac false).mix (Law.dirac true) (1/2) (by norm_num)
def design (j : I) : Profile A := fun i => if i = j then fair else Law.dirac false

def rotate (j : I) : Behavior S A := fun h _ => design (next^[h.length] j)

def amount (j i : I) : ℝ := if i = next j then 2 else 1
def target (j : I) (z : S) (i : I) : ℝ := z.elim (amount j i) (fun b => reward b.val i)

theorem probabilities (j i : I) : prob (design j) i = if i = j then 1/2 else 0 := by
  by_cases h : i = j <;> norm_num [prob,design,fair,Law.mix,Law.dirac,h]

@[simp] theorem first (j : I) : rotate j [] none = design j := rfl

@[simp] theorem advance (j : I) (a : Joint A) :
    after (rotate j) none a = rotate (next j) := by
  funext h s
  simp only [after,rotate,List.length_cons,Function.iterate_succ_apply]

theorem amount_bounds (j i : I) : amount j i ∈ Icc (0:ℝ) 2 := by
  unfold amount
  split <;> norm_num

@[simp] theorem ne_next (i : I) : i ≠ next i := (next_ne i).symm
@[simp] theorem ne_prev (i : I) : i ≠ prev i := (prev_ne i).symm

theorem balance (j i : I) : stop (design j) i = 1/2 ∧
    income (design j) i + (1/2) * amount (next j) i = amount j i := by
  rcases three j i with rfl | rfl | rfl <;>
    norm_num [income,stop,cash,hazard,survival,amount,probabilities]

theorem incentive (j i : I) (w : Law Bool) :
    income (update (design j) i w) i + (1-stop (update (design j) i w) i) * amount (next j) i
      ≤ amount j i := by
  simp only [income,stop,prob_off _ (prev_ne i),prob_off _ (next_ne i),prob_update]
  rcases three j i with rfl | rfl | rfl <;>
    norm_num [cash,hazard,survival,amount,probabilities] <;>
    linarith [w.nn true]

theorem error (k : ℕ) (j i : I) :
    k * amount j i - game.total k none (rotate j) i ∈ Icc (0:ℝ) 4 := by
  induction k generalizing j with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨hs,hb⟩ := balance j i
    rw [live,first,hs,advance,Nat.cast_succ]
    have ht := congrArg ((↑k : ℝ) * ·) hb
    have hl := ih (next j)
    have ha := amount_bounds j i
    constructor <;> linarith [hl.1,hl.2,ha.1,ha.2]

theorem replies (k : ℕ) (j i : I) (π : Reply S A i) :
    game.total k none (deviate (rotate j) i π) i ≤ k * amount j i := by
  induction k generalizing j π with
  | zero => simp
  | succ k ih =>
    rw [live,after_deviate,advance,Nat.cast_succ]
    let x := update (design j) i (π [] none)
    have hx : deviate (rotate j) i π [] none = x := rfl
    rw [hx]
    have hk := Nat.cast_nonneg (α:=ℝ) k
    have hb : income x i + (1-stop x i)*amount (next j) i ≤ amount j i :=
      incentive j i _
    linarith [mul_le_mul_of_nonneg_left hb hk,(amount_bounds j i).1,
      mul_le_mul_of_nonneg_left (ih (next j) (tailReply π none allC))
        (sub_nonneg.mpr (stop_bounds x i).2)]

theorem all_states (k : ℕ) (j : I) (z : S) (i : I) :
    |game.total k z (rotate j) i - k * target j z i| ≤ 4 ∧
    ∀ π : Reply S A i, game.total k z (deviate (rotate j) i π) i ≤ k * target j z i := by
  cases z with
  | some b => simp [terminal,target]
  | none =>
    rw [target,Option.elim_none,abs_sub_comm,abs_of_nonneg (error k j i).1]
    exact ⟨(error k j i).2,replies k j i⟩

/-- The same profile works at every precision. -/
theorem cyclic (j : I) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k → ∀ (z : S) (i : I),
      |game.gamma k z (rotate j) i - target j z i| ≤ ε ∧
      ∀ π : Reply S A i, game.gamma k z (deviate (rotate j) i π) i ≤ target j z i + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (4/ε)
  refine ⟨m+1,Nat.succ_pos _,fun k hk z i => ?_⟩
  have hk' : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h := (div_lt_iff₀ hε).mp (hm.trans_le hk')
  obtain ⟨ha,hd⟩ := all_states k j z i
  rw [abs_le] at ha
  constructor
  · rw [abs_le,Game.gamma,le_sub_iff_add_le,le_div_iff₀ hk0,sub_le_iff_le_add,div_le_iff₀ hk0]
    constructor <;> linarith
  · intro π
    rw [Game.gamma,div_le_iff₀ hk0]
    linarith [hd π]

theorem uniform (j : I) : game.Uniform (target j) := by
  intro ε hε
  obtain ⟨K,_,hK⟩ := cyclic j ε hε
  exact ⟨rotate j,K,hK⟩

theorem initial : target 0 none 0 = 1 ∧ target 0 none 1 = 2 ∧ target 0 none 2 = 1 := by
  norm_num [target,amount]
  decide

end SG.FTV
