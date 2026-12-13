import GameTheory.Specification.Bridge
import GameTheory.Quitting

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
