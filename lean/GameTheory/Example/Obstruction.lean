import GameTheory.Example.Stationary

/-!
# A quantitative obstruction

At tolerance 1/48 even a profile constant just on the possible live
histories cannot give the two inequalities for any choice of target
and threshold. The two tests use pure, constant deviations.
-/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SG.FTV

theorem scalar {a b c v e M : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (ham : a ≤ M) (hbm : b ≤ M) (hcm : c ≤ M)
    (he : e ≤ 1/48) (hq : 1-a ≤ v + e) (hw : a*(3-2*b) ≤ others a b * (v+e))
    (ht : hazard a b c * (v-e) ≤ cash a b c) :
    -(M/8) ≤ (1-c) * gap a b ∧ c * gap a b ≤ M*M/4 := by
  have ho : 0 ≤ others a b := by unfold others; nlinarith [ha.1,hb.1,hb.2]
  have ho' : others a b ≤ 2*M := by unfold others; nlinarith [ha.1,hb.1]
  have hid : hazard a b c = others a b + (1 - others a b)*c := by
    unfold hazard survival others
    ring
  have hd : 0 ≤ hazard a b c := by rw [hid]; nlinarith [hc.1,hc.2]
  have hd' : hazard a b c ≤ 3*M := by rw [hid]; nlinarith [hc.1]
  have l : (1-c)*gap a b = cash a b c - hazard a b c * (1-a) := by
    unfold cash gap hazard survival; ring
  have u : c * gap a b = hazard a b c * (a*(3-2*b)) - others a b * cash a b c := by
    unfold cash gap hazard survival others; ring
  constructor
  · rw [l]
    linarith [mul_le_mul_of_nonneg_left hq hd,mul_le_mul_of_nonneg_left he hd]
  · rw [u]
    have hm : others a b * hazard a b c ≤ (2*M)*(3*M) :=
      mul_le_mul ho' hd' hd (ho.trans ho')
    linarith [mul_le_mul_of_nonneg_left hw hd,mul_le_mul_of_nonneg_left ht ho,
      mul_le_mul_of_nonneg_left he (mul_nonneg ho hd)]

theorem impossible {a b M : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hm : M ∈ Icc (0:ℝ) 1) (hp : 0 < M) (ham : a ≤ M)
    (hi : M * gap a b ≤ M*M/4) (hn : b * gap M a ≤ M*M/4)
    (hr : -(M/8) ≤ (1-a)*gap b M) : False := by
  have lin (u v : ℝ) (hv : v ≤ 1) : 2*u - v ≤ gap u v := by
    unfold gap
    linarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hv)]
  have hb' : b ≤ M/4 := by
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_left (show M ≤ gap M a by linarith [lin M a ha.2]) hb.1]
  have ha' : a ≤ M/4 := by
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_left (show 2*a - M/4 ≤ gap a b by
      linarith [lin a b hb.2]) hp.le]
  have hgap : gap b M ≤ -(M/4) := by
    unfold gap
    nlinarith [hb.1,hb.2,mul_nonneg (sq_nonneg b) hp.le]
  have hna : 3/4 ≤ 1 - a := by linarith [hm.2]
  linarith [mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr ha.2),
    mul_le_mul_of_nonneg_right hna hp.le]

variable {σ : Behavior S A} {x : Profile A} {g : S → I → ℝ} {K : ℕ} {ε : ℝ}

theorem positive (hs : ConstantLive σ x) (he : Acceptable σ g K ε) (he' : ε ≤ 1/48) :
    0 < maximum (prob x) := by
  by_contra! hn
  have hz (i : I) : prob x i = 0 :=
    le_antisymm ((le_maximum (prob x) i).trans hn) (feasible x i).1
  have hd : stop x 0 = 0 := by simp [stop,hazard,survival,hz]
  have hl := (abs_le.mp (he K le_rfl none 0).1).1
  rw [Game.gamma,hs.no_exit hd,zero_div] at hl
  have hu := quit_test hs he 0
  rw [hz] at hu
  linarith

theorem obstruction (hs : ConstantLive σ x) (he' : ε ≤ 1/48) :
    ¬Acceptable σ g K ε := by
  intro he
  have hh (i : I) := scalar (feasible x (prev i)) (feasible x (next i)) (feasible x i)
    (le_maximum (prob x) (prev i)) (le_maximum (prob x) (next i))
    (le_maximum (prob x) i) he' (quit_test hs he i) (continue_test hs he i) (honest_test hs he i)
  obtain ⟨i,hi⟩ := maximum_attained (prob x)
  apply impossible (feasible x (prev i)) (feasible x (next i)) (feasible x i)
  · rw [← hi]; exact positive hs he he'
  · exact (le_maximum (prob x) _).trans_eq hi
  · simpa only [hi] using (hh i).2
  · simpa only [hi,prev_next,next_next] using (hh (next i)).2
  · simpa only [hi,prev_prev,next_prev] using (hh (prev i)).1

theorem no_stationary (σ : Behavior S A) (stationary : ∃ x, ∀ h, σ h none = x)
    (g : S → I → ℝ) (K : ℕ) (ε : ℝ) (hε : ε ≤ 1/48) :
    ¬Acceptable σ g K ε := by
  obtain ⟨x,hx⟩ := stationary
  exact obstruction (x:=x) (σ:=σ) (fun m => hx _) hε

end SG.FTV
