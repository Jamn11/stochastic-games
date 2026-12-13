import GameTheory.General.Common
import GameTheory.Identification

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
