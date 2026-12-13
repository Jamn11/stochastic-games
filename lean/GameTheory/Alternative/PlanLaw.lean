import GameTheory.General.Plan
import GameTheory.General.Glue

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
