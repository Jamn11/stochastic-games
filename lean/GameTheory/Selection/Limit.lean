import GameTheory.Selection.Parameters

/-! Convergence of comparisons with the candidate varying at the same
time as the discounts. This also covers the switch at zero departure. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
  {L : Filter Z} {τ : Z → ℝ} {u w : Z → Profile A} {x y : Profile A} {r : ℝ}

theorem Shield.limit {f : Z → Profile A → ℝ} {F : Profile A → ℝ} (i : I)
    (hu : Tendsto u L (𝓝 x)) (ht : Tendsto τ L (𝓝 r))
    (hf : ∀ {w : Z → Profile A} {y : Profile A}, Tendsto w L (𝓝 y) →
      Tendsto (fun k => f k (w k)) L (𝓝 (F y)))
    (J : List (Σ i, A i)) (hw : Tendsto w L (𝓝 y)) :
    Tendsto (fun k => protect i (u k) (τ k) (f k) J (w k)) L (𝓝 (protect i x r F J y)) := by
  induction J generalizing w y with
  | nil => exact hf hw
  | cons e J ih =>
    simp only [protect,step]
    apply (ih hw).add
    apply Tendsto.mul _ (ih (force_limit hw _ _))
    by_cases he : e.1 = i
    · simp only [weight,if_pos he]; exact tendsto_const_nhds
    simp only [weight,if_neg he]
    exact ht.mul (tendsto_const_nhds.max (ih (force_limit hu _ _)).neg)

theorem Shield.zero (x : Profile A) (i : I) (F : Profile A → ℝ) (J : List (Σ j, A j)) :
    protect i x 0 F J = F := by
  induction J with
  | nil => rfl
  | cons e J ih => funext y; simp [protect,step,weight,ih]

omit [DecidableEq I] in
theorem ramp_limit {p f g : Z → ℝ} (hf : Tendsto f L (𝓝 0)) (hg : Tendsto g L (𝓝 0)) :
    Tendsto (fun k => (1-ramp (τ k) (p k))*f k + ramp (τ k) (p k)*g k) L (𝓝 0) := by
  refine (show Tendsto (fun k => min (f k) (g k)) L (𝓝 0) by simpa using hf.min hg).squeeze'
    (show Tendsto (fun k => max (f k) (g k)) L (𝓝 0) by simpa using hf.max hg) ?_ ?_
  · apply Eventually.of_forall
    intro k
    have hh := ramp_unit (τ k) (p k)
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (f k) (g k)) (sub_nonneg.mpr hh.2),
      mul_le_mul_of_nonneg_left (min_le_right (f k) (g k)) hh.1]
  apply Eventually.of_forall
  intro k
  have hh := ramp_unit (τ k) (p k)
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (f k) (g k)) (sub_nonneg.mpr hh.2),
    mul_le_mul_of_nonneg_left (le_max_right (f k) (g k)) hh.1]

namespace Game
variable [Fintype I] [Fintype S] [∀ i, Nonempty (A i)]
  {G : Game S A} {D : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {i : I} {η : ℝ} {a : Z → I → ℝ}

theorem Approach.guard (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x))
    (hw : Tendsto w L (𝓝 y)) (s : S) (i : I) :
    Tendsto (fun k => G.guard η s v (τ k) (u k) i (a k i) (w k)) L
      (𝓝 (Shield.compare i x (G.drive η s v 0 x i) (fun p => G.V s p i) y)) :=
  Shield.limit i hu (G.drive_limit s hu h.zero i) (fun he => h.adv he i s) _ hw

theorem Approach.guard_zero (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x))
    (hw : Tendsto w L (𝓝 y)) (hz : G.drive η s v 0 x i = 0) :
    Tendsto (fun k => G.guard η s v (τ k) (u k) i (a k i) (w k)) L (𝓝 (G.V s y i)) := by
  have he := h.guard (η:=η) (v:=v) hu hw s i
  rw [hz,Shield.compare,Shield.zero] at he
  exact he

theorem Approach.key (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x))
    (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η : ℝ) (i : I) (b : A i) :
    Tendsto (fun k => G.key D s v z η (τ k) (u k) i (a k i) b) L
      (𝓝 (G.change D s v z (force x i b) i)) := by
  have hw := force_limit hu i b
  have hc := tendsto_pi_nhds.mp (G.change_limit D s (tendsto_const_nhds (x:=v))
    (tendsto_const_nhds (x:=z)) hw) i
  by_cases hf : G.Floor η s v i
  · have hz : G.drive η s v 0 x i = 0 := by simp [drive,hf]
    have hh := (h.guard_zero hu hw hz).add ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub h.zero).mul
      (hc.sub (tendsto_pi_nhds.mp (G.V_limit s hw) i)))
    simp only [hf.key,aux,bonus,if_pos hf]
    simpa only [sub_zero,one_mul,add_sub_cancel] using hh
  by_cases hs : G.Stays D s (force x i b)
  · rw [hs.zero,Pi.zero_apply]
    rw [hs.zero,Pi.zero_apply] at hc
    have ht := h.zero.mul (h.guard (η:=η) (v:=v) hu hw s i)
    rw [zero_mul] at ht
    simp only [Game.key,if_neg hf,aux,bonus,add_zero,mul_assoc]
    exact ramp_limit ht hc
  have hh := h.zero.const_mul 2
  rw [mul_zero] at hh
  apply hc.congr'
  filter_upwards [h.pos,hh.eventually_lt (G.leave_limit D s hw) (leave_pos.mpr hs)] with k hk he
  exact (key_high hf hk he.le).symm

theorem Approach.map (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x))
    (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η : ℝ) :
    Tendsto (fun k => G.chooseMap D s v z η (τ k) (a k) (u k)) L
      (𝓝 (G.stageMap s (fill D v z) x)) := by
  let K := fun k i b => G.key D s v z η (τ k) (u k) i (a k i) b + v i
  have ht : Tendsto K L (𝓝 (G.compare s x (fill D v z))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro b
    simpa only [K,change,Pi.sub_apply,sub_add_cancel,compare] using
      (h.key hu D s v z η i b).add_const (v i)
  have hc : Continuous (fun w : Profile A × Score A => adjust w.1 w.2) :=
    continuous_adjust continuous_fst (fun i b => (continuous_apply b).comp
      ((continuous_apply i).comp continuous_snd))
  exact hc.continuousAt.tendsto.comp (hu.prodMk_nhds ht)

theorem Approach.perturb (h : G.Approach L τ a)
    (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η : ℝ) :
    Perturb (fun k => G.chooseMap D s v z η (τ k) (a k)) L (G.stageMap s (fill D v z)) :=
  fun _ => (h.comp tendsto_fst).map tendsto_snd D s v z η

end Game
end SG
