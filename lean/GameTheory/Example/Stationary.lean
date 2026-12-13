import GameTheory.Example.Step

/-!
The necessary inequalities for a stationary solution. Only constancy
on the unique possible live history of each length is used.
-/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SG.FTV

def ConstantLive (σ : Behavior S A) (x : Profile A) :=
  ∀ m : ℕ, σ (List.replicate m (none,allC)) none = x

def Acceptable (σ : Behavior S A) (g : S → I → ℝ) (K : ℕ) (ε : ℝ) :=
  ∀ k : ℕ, K ≤ k → ∀ (z : S) (i : I),
    |game.gamma k z σ i - g z i| ≤ ε ∧
    ∀ π : Reply S A i, game.gamma k z (deviate σ i π) i ≤ g z i + ε

variable {σ : Behavior S A} {x : Profile A} {i : I}

theorem ConstantLive.tail (hs : ConstantLive σ x) :
    ConstantLive (after σ none allC) x := by
  intro m
  exact (List.replicate_succ (n:=m) (a:=(none,allC)) ▸ hs (m+1) :
    σ ((none,allC)::List.replicate m (none,allC)) none = x)

theorem ConstantLive.first (hs : ConstantLive σ x) : σ [] none = x := hs 0

theorem ConstantLive.replace (hs : ConstantLive σ x) (i : I) (w : Law Bool) :
    ConstantLive (deviate σ i (fun _ _ => w)) (update x i w) := by
  intro m
  simp only [deviate,hs m]

theorem ConstantLive.estimate (hs : ConstantLive σ x) (k : ℕ) (i : I) :
    k * income x i - stop x i * game.total k none σ i ∈ Icc (0:ℝ) 3 := by
  induction k generalizing σ with
  | zero => norm_num
  | succ k ih =>
    have hd := (stop_bounds x i).2
    have eq : (↑(k+1) : ℝ) * income x i - stop x i * game.total (k+1) none σ i =
        income x i + (1-stop x i) *
          (k * income x i - stop x i * game.total k none (after σ none allC) i) := by
      rw [live,hs.first,Nat.cast_succ]
      ring
    rw [eq]
    exact ⟨add_nonneg (income_bounds x i).1 (mul_nonneg (sub_nonneg.mpr hd) (ih hs.tail).1),
      by linarith [(income_bounds x i).2,
        mul_le_mul_of_nonneg_left (ih hs.tail).2 (sub_nonneg.mpr hd)]⟩

theorem ConstantLive.no_exit (hs : ConstantLive σ x) (hi : stop x i = 0) (k : ℕ) :
    game.total k none σ i = 0 := by
  have hv : income x i = 0 := by linarith [(income_bounds x i).1,(income_bounds x i).2]
  induction k generalizing σ with
  | zero => rfl
  | succ k ih => rw [live,hs.first,ih hs.tail,hv]; ring

theorem remove_constant (K : ℕ) (a b : ℝ)
    (h : ∀ k : ℕ, K ≤ k → 0 < (k : ℝ) → k * a ≤ k * b + 3) : a ≤ b := by
  by_contra! hba
  have hp := sub_pos.mpr hba
  obtain ⟨m,hm⟩ := exists_nat_gt (3 / (a-b))
  have hs := h (m+K+1) (by omega) (by positivity)
  have hk : (m:ℝ) ≤ ↑(m+K+1) := by exact_mod_cast (show m ≤ m+K+1 by omega)
  linarith [(div_lt_iff₀ hp).mp (hm.trans_le hk)]

theorem ConstantLive.below (hs : ConstantLive σ x) (K : ℕ) (v : ℝ)
    (h : ∀ k, K ≤ k → v ≤ game.gamma k none σ i) :
    stop x i * v ≤ income x i := by
  apply remove_constant K
  intro k hk hk0
  have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ hk0).mp (h k hk)) (stop_bounds x i).1
  linarith [(hs.estimate k i).1]

theorem ConstantLive.above (hs : ConstantLive σ x) (K : ℕ) (v : ℝ)
    (h : ∀ k, K ≤ k → game.gamma k none σ i ≤ v) :
    income x i ≤ stop x i * v := by
  apply remove_constant K
  intro k hk hk0
  have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ hk0).mp (h k hk)) (stop_bounds x i).1
  linarith [(hs.estimate k i).2]

def others (a b : ℝ) := a + b - a*b
def gap (a b : ℝ) := 2*a - b + a^2*(1-b)

variable {g : S → I → ℝ} {K : ℕ} {ε : ℝ}

theorem quit_test (hs : ConstantLive σ x) (he : Acceptable σ g K ε) (i : I) :
    1 - prob x (prev i) ≤ g none i + ε := by
  have hc := (hs.replace i (Law.dirac true)).above (i:=i) K (g none i + ε)
    (fun k hk => (he k hk none i).2 _)
  simpa [income,cash,stop,hazard,survival] using hc

theorem continue_test (hs : ConstantLive σ x) (he : Acceptable σ g K ε) (i : I) :
    prob x (prev i) * (3-2*prob x (next i)) ≤
      others (prob x (prev i)) (prob x (next i)) * (g none i + ε) := by
  have hc := (hs.replace i (Law.dirac false)).above (i:=i) K (g none i + ε)
    (fun k hk => (he k hk none i).2 _)
  simp [income,cash,stop,hazard,survival,Law.dirac] at hc
  unfold others
  linarith

theorem honest_test (hs : ConstantLive σ x) (he : Acceptable σ g K ε) (i : I) :
    stop x i * (g none i - ε) ≤ income x i := by
  apply hs.below K
  intro k hk
  linarith [(abs_le.mp (he k hk none i).1).1]

end SG.FTV
