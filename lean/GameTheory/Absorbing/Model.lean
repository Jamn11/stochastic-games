import GameTheory.Game
import GameTheory.Nash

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
