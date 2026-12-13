import GameTheory.Absorbing.Punishment

/-! Stationary punishments, uniformly over unrestricted behavior replies. -/
noncomputable section
open Function Set Finset
namespace SG.Arena

variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

/-- A deviator can change its current action distribution without changing
the opponents' distributions. The identity remains valid off path. -/
theorem dev_step (σ : Behavior (Option B) A) (k : ℕ) (i : I) (π : Reply (Option B) A i) :
    G.game.total (k+1) none (deviate σ i π) i =
      (π [] none).avg (fun b =>
        let x := update (σ [] none) i (Law.dirac b)
        G.stage x i + k * G.g x i + (joint x).avg
          (fun a => G.surv a * G.game.total k none
            (deviate (after σ none a) i (tailReply π none a)) i)) := by
  rw [G.at_live]
  simp only [after_deviate,stage,g,Law.add,Law.mul]
  change (joint (update (σ [] none) i (π [] none))).avg _ + _ + _ = _
  unfold deviate
  rw [joint_update,joint_update (σ [] none) i (π [] none),
    joint_update (σ [] none) i (π [] none)]

/-- The same constant pays for live-stage rewards at every horizon even
when the response avoids all risk at some histories. -/
theorem cap_bias {i : I} {u : ℝ} {x : Profile A} (hc : G.Cap i u x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b : A i, let z := update x i (Law.dirac b)
                              G.stage z i ≤ u + G.p z * D := by
  let z := fun b : A i => update x i (Law.dirac b)
  obtain ⟨D,hD,h⟩ := finite_bound (fun b => (G.stage (z b) i - u) / G.p (z b))
  refine ⟨D,hD,?_⟩
  intro b
  change G.stage (z b) i ≤ u + G.p (z b) * D
  rcases (G.p_bounds (z b)).1.eq_or_lt with he|he
  · rw [← he,zero_mul,add_zero]
    exact (hc b).2 he.symm
  · linarith [(div_le_iff₀ he).mp (h b)]

theorem cap_total {i : I} {u : ℝ} {x : Profile A} (hc : G.Cap i u x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ∀ π : Reply (Option B) A i,
      G.game.total k none (deviate (constBehavior x) i π) i ≤ k*u + D := by
  obtain ⟨D,hD,h⟩ := G.cap_bias hc
  refine ⟨D,hD,?_⟩
  intro k
  induction k with
  | zero => intro π; simpa using hD
  | succ k ih =>
    intro π
    rw [G.dev_step,Nat.cast_succ]
    apply Law.upper
    intro b
    let z := update x i (Law.dirac b)
    have e : (joint z).avg (fun a => G.surv a *
        G.game.total k none (deviate (constBehavior x) i (tailReply π none a)) i) ≤
        (1-G.p z) * (k*u+D) := by
      rw [← G.avg_surv,← Law.mul_right]
      exact Law.mono _ fun a => mul_le_mul_of_nonneg_left (ih _) (G.surv_bounds a).1
    have hv : G.g z i + (1 - G.p z)*u ≤ u := (hc b).1
    have hr : G.stage z i ≤ u + G.p z * D := h b
    apply le_trans (add_le_add (le_refl _) e)
    change G.stage z i + k * G.g z i + _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) k)]

theorem punish (i : I) {d : ℝ} (hd : 0 < d) :
    ∃ (x : Profile A) (D : ℝ), 0 ≤ D ∧ ∀ k : ℕ, ∀ π : Reply (Option B) A i,
      G.game.total k none (deviate (constBehavior x) i π) i ≤ k*(G.m i + d) + D := by
  obtain ⟨u,⟨_,x,hx⟩,hu⟩ := exists_lt_of_csInf_lt
    (show (G.levels i).Nonempty from ⟨_,G.top_cap i⟩)
    (show G.m i < G.m i + d by linarith)
  obtain ⟨D,hD,h⟩ := G.cap_total hx
  exact ⟨x,D,hD,fun k π => (h k π).trans
    (add_le_add (mul_le_mul_of_nonneg_left hu.le (by positivity)) le_rfl)⟩

theorem forever_total (k : ℕ) (i : I) :
    G.game.total k none (constBehavior (point G.c)) i = k * G.r G.c i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [G.at_live]
    have he : G.g (point G.c) i = 0 := by
      have h := G.g_bounds (point G.c) i
      rw [G.p_point,G.risk_c,zero_mul,zero_mul] at h
      exact le_antisymm h.2 h.1
    change G.stage (point G.c) i + k * G.g (point G.c) i +
      (joint (point G.c)).avg (fun a => G.surv a *
        G.game.total k none (constBehavior (point G.c)) i) = _
    rw [G.stage_point,he,Law.mul_right,G.avg_surv,ih,Nat.cast_succ,G.p_point,G.risk_c]
    ring

theorem safe_solution (hc : ∀ i, G.rho i ≤ G.r G.c i) :
    G.game.Uniform (fun z i => z.elim (G.r G.c i) (fun b => G.R b i)) := by
  choose D hd hD using fun i => G.cap_total (G.safe_cap i (le_refl _) (hc i))
  obtain ⟨M,_,hM⟩ := finite_bound D
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (M/ε)
  refine ⟨constBehavior (point G.c),K+1,?_⟩
  intro k hk z i
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hKk : (K:ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
  have hbound := (div_lt_iff₀ hε).mp (hK.trans_le hKk)
  cases z with
  | none =>
    constructor
    · simp [Game.gamma,G.forever_total,mul_div_cancel_left₀ _ hk0.ne',hε.le]
    · intro π
      apply (div_le_iff₀ hk0).mpr
      change _ ≤ (G.r G.c i + ε) * _
      linarith [hD i k π,hM i]
  | some b =>
    simp [Game.gamma,G.at_terminal,mul_div_cancel_left₀ _ hk0.ne', hε.le]

end SG.Arena
