import GameTheory.Alternative.PlanLaw

/-!
# Stopping a finite plan at first entry into the terminal set

The finite plan used by the main argument can formally continue in a
terminal state. Cutting it on first entry preserves every expected
credit against every public-history response. The depth bound is
simultaneous over all histories including impossible branches.
-/
noncomputable section
open Set Finset Function
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A} {T : Set S}

namespace Plan
def Until (T : Set S) : Plan S A → S → ℕ → Prop
  | stop,_,_ => True
  | play _ tail,s,n => s ∉ T ∧ ∃ k < n, ∀ a t, Until T (tail a t) t k

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem Until.more {P : Plan S A} {s : S} {m n : ℕ} (h : Until T P s m) (hm : m ≤ n) :
    Until T P s n := by
  cases P with
  | stop => trivial
  | play _ tail =>
    obtain ⟨hs,k,hk,h'⟩ := h
    exact ⟨hs,k,lt_of_lt_of_le hk hm,h'⟩

def stopAt (T : Set S) (P : Plan S A) (s : S) : Plan S A :=
  P.reopen T (fun _ => stop) s

theorem bounded_stop (T : Set S) (P : Plan S A) (s : S) : ∃ n, Until T (stopAt T P s) s n := by
  unfold stopAt
  induction P generalizing s with
  | stop => simp [reopen,Until]
  | play x tail ih =>
    rw [reopen]
    split
    · exact ⟨0,trivial⟩
    next hs =>
      choose k hk using fun (a : Joint A) (t : S) => ih a t t
      let n := ∑ a, ∑ t, k a t
      refine ⟨n+1,hs,n,Nat.lt_succ_self _,fun a t => (hk a t).more ?_⟩
      exact (single_le_sum (f:=k a) (fun _ _ => Nat.zero_le _) (mem_univ t)).trans
        (single_le_sum (f:=fun b => ∑ t, k b t) (fun _ _ => Nat.zero_le _) (mem_univ a))

theorem stop_mean (ht : G.AbsorbingOn T) (P : Plan S A) (s : S) (f : S → ℝ) :
    (stopAt T P s).mean G s f = P.mean G s f := by
  unfold stopAt
  induction P generalizing s with
  | stop => simp [reopen]
  | play x tail ih =>
    rw [reopen]
    split
    next hs =>
      obtain ⟨v,hv⟩ := ht s hs
      exact (mean_terminal G _ s hv f).symm
    next => simp only [mean_play,ih]

theorem stop_response (ht : G.AbsorbingOn T) (P : Plan S A) (s : S) (i : I)
    (π : Reply S A i) (f : S → ℝ) :
    (stopAt T P s).response G s i π f = P.response G s i π f := by
  unfold stopAt
  induction P generalizing s π with
  | stop => simp [reopen]
  | play x tail ih =>
    rw [reopen]
    split
    next hs =>
      obtain ⟨v,hv⟩ := ht s hs
      exact (response_terminal G _ s hv i π f).symm
    next => simp only [response_play,ih]

end Plan
end SG
