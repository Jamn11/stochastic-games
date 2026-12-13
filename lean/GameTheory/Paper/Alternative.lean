import GameTheory.Paper.Lists
import GameTheory.Paper.Best
import GameTheory.Match.Merge

/-!
# The finite-data alternative

An additional formulation of Theorem 4. The lists for part A have
length at most the cardinality of the state set B. The plans for
part B stop on entry to the terminal set and have a common finite
depth bound. Their deviation test uses only a finite recursion.
No equilibrium existence theorem is imported.
-/
noncomputable section
open Set Finset Function
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A} {T : Set S}

namespace Game
variable [∀ i, Nonempty (A i)]

def FiniteExits (G : Game S A) (T : Set S) (m : S → I → ℝ) :=
  ∀ e : ℝ, 0 < e → ∃ (n : ℕ) (P : S → Plan S A), ∀ s,
    Plan.Until T (P s) s n ∧ (P s).mean G s (failAt T) ≤ e ∧
    ∀ i, Plan.best G i (fun t => m t i) (P s) s ≤ (P s).credit G s m i + e

theorem finiteExits_iff (ht : G.AbsorbingOn T) {m : S → I → ℝ} :
    G.FiniteExits T m ↔ G.Exits T m := by
  constructor
  · intro h s e he
    obtain ⟨_,P,hP⟩ := h e he
    exact ⟨P s,(hP s).2.1,fun i => (Plan.best_iff _ _ _ _ _ _).mp ((hP s).2.2 i)⟩
  intro h e he
  choose P hf hc using fun s => h s e he
  choose k hk using fun s => Plan.bounded_stop T (P s) s
  refine ⟨∑ s, k s,fun s => Plan.stopAt T (P s) s,fun s => ⟨?_,?_,?_⟩⟩
  · exact (hk s).more (single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (mem_univ s))
  · rw [Plan.stop_mean ht]; exact hf s
  intro i
  rw [Plan.best_iff]
  intro π
  rw [Plan.stop_response ht,Plan.credit,Plan.stop_mean ht]
  exact hc s i π

theorem full_continuation (G : Game S A) : G.Continuation :=
  G.continuation_of_crossing (fun T _ C => G.crossing T C)

theorem full_alternative (G : Game S A) (hb : G.Normal) (T : Set S) (ht : G.AbsorbingOn T) :
    G.Alternative T G.level :=
  alternative_of_obstruction (fun H _ _ h => H.full_continuation.stays h) G hb T ht

theorem finite_alternative (G : Game S A) (hb : G.Normal) (T : Set S) (ht : G.AbsorbingOn T) :
    G.Terminals T G.level ∧ (G.FiniteLive T G.level ∨ G.FiniteExits T G.level) := by
  rw [finiteLive_iff,finiteExits_iff ht]
  exact ⟨levels_terminal hb ht,G.full_alternative hb T ht⟩

/-- Without any designated terminals, part A necessarily holds. -/
theorem finite_live [Nonempty S] (G : Game S A) (hb : G.Normal) : G.FiniteLive ∅ G.level := by
  apply finiteLive_iff.mpr
  rcases G.full_alternative hb ∅ (fun _ h => h.elim) with h|h
  · exact h
  let s := Classical.arbitrary S
  obtain ⟨P,hp,_⟩ := h s (1/2) (by norm_num)
  have he : failAt (∅ : Set S) = fun _ => 1 := by funext t; simp [failAt]
  rw [he,Plan.mean_const] at hp
  norm_num at hp

end Game
end SG
