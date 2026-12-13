import GameTheory.Specification.Split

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
