import GameTheory.Example.Cyclic

/-! Conditioning on the first move in the example. -/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SG.FTV

theorem terminal (k : ℕ) (b : Quitting.Exit I) (σ : Behavior S A) (i : I) :
    game.total k (some b) σ i = k * reward b.val i := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    rw [Game.total_step]
    change (joint (σ [] (some b))).avg (fun a => reward b.val i + (Law.dirac (some b)).avg
      (fun z => game.total k z (after σ (some b) a) i)) = _
    simp only [Law.dirac_avg,ih,Law.const,Nat.cast_succ]
    ring

def income (x : Profile A) (i : I) :=
  cash (prob x (prev i)) (prob x (next i)) (prob x i)

def stop (x : Profile A) (i : I) :=
  hazard (prob x (prev i)) (prob x (next i)) (prob x i)

theorem live (k : ℕ) (σ : Behavior S A) (i : I) :
    game.total (k+1) none σ i = k * income (σ [] none) i +
      (1 - stop (σ [] none) i) * game.total k none (after σ none allC) i := by
  rw [Game.total_step]
  have h (a : Joint A) : game.r none a i +
      (game.q none a).avg (fun s => game.total k s (after σ none a) i) =
      k * reward a i + if a = allC then game.total k none (after σ none allC) i else 0 := by
    change 0 + (if e : a = allC then Law.dirac (none : S) else
      Law.dirac (some (⟨a,e⟩ : Quitting.Exit I))).avg _ = _
    by_cases ha : a = allC
    · subst a
      simp [reward,allC]
    · simp only [dif_neg ha,Law.dirac_avg,zero_add,if_neg ha,add_zero,terminal]
  simp only [h,Law.add,Law.mul,prize,income,stop,hazard,sub_sub_cancel]
  rw [← survives]
  simp [Law.avg]

theorem stop_bounds (x : Profile A) (i : I) : stop x i ∈ Icc (0:ℝ) 1 := by
  unfold stop hazard
  rw [← survives]
  exact ⟨sub_nonneg.mpr ((joint x).le_one _),sub_le_self _ ((joint x).nn _)⟩

theorem income_bounds (x : Profile A) (i : I) :
    0 ≤ income x i ∧ income x i ≤ 3 * stop x i := by
  unfold income stop hazard
  rw [← prize,← survives]
  have he : 1 - (joint x).val allC = (joint x).avg (fun a => if a = allC then 0 else 1) := by
    have hl : (fun a : Joint A => if a = allC then (0:ℝ) else 1) =
        fun a => 1 - if a = allC then 1 else 0 := by
      funext a
      split <;> norm_num
    rw [hl,Law.sub,Law.const]
    simp [Law.avg]
  rw [he,← Law.mul]
  constructor
  · apply Law.lower
    intro a
    unfold reward
    split_ifs <;> norm_num
  · apply Law.mono
    intro a
    by_cases h : a = allC
    · simp [h,allC,reward]
    rw [if_neg h]
    unfold reward
    split_ifs <;> norm_num

@[simp] theorem prob_update (x : Profile A) (i : I) (w : Law Bool) :
    prob (update x i w) i = w.val true := by simp [prob]

@[simp] theorem prob_off (x : Profile A) {i j : I} (h : j ≠ i) (w : Law Bool) :
    prob (update x i w) j = prob x j := by simp [prob,h]

end SG.FTV
