import GameTheory.Punishment.Limit
import GameTheory.Punishment.Scale
import GameTheory.General.Machine

/-! Uniform punishment in multistate games. The opponents play a
stationary minimizing product for an approximate value curve, changing
the parameter as a function of the publicly realized rewards. One
finite-horizon induction bounds every behavioral response. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A} {i : I}

namespace Curve
variable (U : Curve G i) {e : ℝ} (W : Scale U.c U.L e U.K)

def gap (e : ℝ) (t : ℝ) (s : S) (a : Joint A) := G.r s a i - U.v t s - e

def Y (t : ℝ) (s : S) := U.v t s + t/W.κ

def next (t : ℝ) (s : S) (a : Joint A) := W.update t (U.gap e t s a)

def overflow (t : ℝ) (s : S) (a : Joint A) := W.excess t (U.gap e t s a)

def policy : Machine ℝ S A where
  act := U.x
  advance t s a _ := .inl (U.next W t s a)

theorem gap_bound (hb : G.Normal) (he : e ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (a : Joint A) : |U.gap e t s a| ≤ 2 := by
  obtain ⟨hl,hu⟩ := U.unit t ⟨ht.1,ht.2.trans W.unit⟩ s
  rw [gap,abs_le]
  constructor <;> linarith [W.error,(hb s a i).1,(hb s a i).2]

theorem next_mem (hb : G.Normal) (he : e ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (a : Joint A) : U.next W t s a ∈ Ioc 0 W.T :=
  W.next_mem ht (U.gap_bound W hb he ht s a)

theorem expected (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (s : S) (b : A i) :
    (joint (update (U.x t s) i (Law.dirac b))).avg (fun a =>
      (G.q s a).avg (U.v t) + (U.c*t^U.K)*(G.r s a i - U.v t s)) ≤ U.v t s := by
  have h := ((U.best t ht).actions s).1 b
  have h₀ := U.cp
  have h₁ := ht.1
  have hpos : 0 < 1+U.c*t^U.K := by positivity
  simp only [step,fromOdds,Law.add,Law.mul,Law.sub,Law.const] at h ⊢
  field_simp at h
  linarith [(div_le_iff₀ hpos).mp h]

theorem amortize (hb : G.Normal) (he : e ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (a : Joint A) :
    (G.q s a).avg (U.Y W (U.next W t s a)) + U.overflow W t s a ≤
      (G.q s a).avg (U.v t) + U.c*t^U.K*(G.r s a i - U.v t s) + t/W.κ := by
  let u := U.next W t s a
  have hu := U.next_mem W hb he ht s a
  have hd := U.gap_bound W hb he ht s a
  have hl : U.L*|u-t| ≤ e * (U.c*t^U.K) := by
    apply (mul_le_mul_of_nonneg_left (W.update_step ht hd) U.nonneg).trans
    have hp := mul_pos U.cp (pow_pos ht.1 U.K)
    linarith [mul_le_mul_of_nonneg_right W.slow hp.le]
  have h : (G.q s a).avg (U.v u) - (G.q s a).avg (U.v t) ≤ e * (U.c*t^U.K) := by
    rw [← Law.sub]
    exact Law.upper _ fun z => ((abs_le.mp
      (U.lip u ⟨hu.1,hu.2.trans W.unit⟩ t ⟨ht.1,ht.2.trans W.unit⟩ z)).2).trans hl
  have hx : (u-t)/W.κ = U.c*t^U.K * (G.r s a i - U.v t s - e) - U.overflow W t s a :=
    W.excess_eq ht.1 (U.gap e t s a)
  rw [sub_div] at hx
  change (G.q s a).avg (U.Y W u) + _ ≤ _
  unfold Y
  rw [Law.add,Law.const]
  linarith

theorem super (hb : G.Normal) (he : e ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (b : A i) :
    (joint (update (U.x t s) i (Law.dirac b))).avg (fun a =>
      (G.q s a).avg (U.Y W (U.next W t s a))) +
    (joint (update (U.x t s) i (Law.dirac b))).avg (U.overflow W t s) ≤ U.Y W t s := by
  rw [← Law.add]
  apply (Law.mono _ (U.amortize W hb he ht s)).trans
  rw [Law.add,Law.const]
  exact add_le_add (U.expected _ ⟨ht.1,ht.2.trans W.unit⟩ s b) le_rfl

theorem reward (hb : G.Normal) (he : e ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (a : Joint A) :
    G.r s a i + W.potential (U.next W t s a) ≤
      U.Y W t s + 2*e + W.potential t + U.overflow W t s a / W.rate := by
  have h := W.charge ht (U.gap_bound W hb he ht s a)
  unfold Y next overflow
  unfold gap at *
  linarith [div_pos ht.1 W.kp]

theorem response (hb : G.Normal) (he : e ≤ 1) (k : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 W.T)
    (s : S) (π : Reply S A i) :
    G.total k s (deviate ((U.policy W).policy t) i π) i ≤
      k*(U.Y W t s + 2*e) + W.potential t + U.Y W t s / W.rate := by
  induction k generalizing t s π with
  | zero =>
    simp only [total_zero,Nat.cast_zero,zero_mul,zero_add]
    exact add_nonneg (W.pot_nn ht.1) (div_nonneg
      (add_nonneg (U.unit _ ⟨ht.1,ht.2.trans W.unit⟩ _).1 (div_pos ht.1 W.kp).le)
      W.rate_pos.le)
  | succ k ih =>
    rw [Machine.dev_total,Nat.cast_succ,joint_update]
    apply Law.upper
    intro b
    let p := joint (update (U.x t s) i (Law.dirac b))
    let f := fun a => (G.q s a).avg (U.Y W (U.next W t s a))
    let Z := U.overflow W t s
    have h₁ : p.avg f + p.avg Z ≤ U.Y W t s := U.super W hb he ht s b
    have h₂ : 0 ≤ p.avg Z := Law.lower _ fun a => W.excess_nn ht.1 _
    apply le_trans (b := p.avg fun a =>
      U.Y W t s + 2*e + W.potential t + Z a/W.rate +
      k*(f a+2*e) + f a/W.rate)
    · apply Law.mono
      intro a
      let u := U.next W t s a
      have h₃ := (G.q s a).mono fun z => ih (U.next_mem W hb he ht s a) z (tailReply π s a)
      simp only [Law.add,Law.const,Law.mul,Law.div] at h₃
      have h₄ : G.r s a i + W.potential u ≤ U.Y W t s + 2*e + W.potential t + Z a/W.rate :=
        U.reward W hb he ht s a
      change G.r s a i + (G.q s a).avg (fun z =>
          G.total k z (deviate ((U.policy W).policy (U.next W t s a)) i (tailReply π s a)) i) ≤ _
      unfold f
      unfold u at h₄
      linarith
    · simp only [Law.add,Law.const,Law.mul,Law.div]
      have h₃ := mul_le_mul_of_nonneg_left (show p.avg f ≤ U.Y W t s by linarith)
        (Nat.cast_nonneg (α := ℝ) k)
      have h₄ := div_le_div_of_nonneg_right h₁ W.rate_pos.le
      rw [add_div] at h₄
      linarith

end Curve

variable [∀ i, Nonempty (A i)]

theorem punish_one (hb : G.Normal) (i : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ : Behavior S A) (D : ℝ), 0 ≤ D ∧ ∀ s k (π : Reply S A i),
      G.total k s (deviate σ i π) i ≤ k * (G.level s i + ε) + D := by
  let e := min 1 (ε/4)
  have he : 0 < e := lt_min one_pos (by linarith)
  obtain ⟨U,hU⟩ := (level_spec hb i).2.2 e he
  obtain ⟨W⟩ := Scale.exists_scale U.cp U.degree he U.nonneg
  have hD := W.pot_nn W.tp
  have hd := W.rate_pos
  refine ⟨(U.policy W).policy W.T,W.potential W.T + (1+e)/W.rate,by positivity,
    fun s k π => ?_⟩
  apply (U.response W hb (min_le_left _ _) k ⟨W.tp,le_rfl⟩ s π).trans
  have ht : W.T ∈ Ioc (0:ℝ) 1 := ⟨W.tp,W.unit⟩
  have hy : U.Y W W.T s ≤ 1+e := add_le_add (U.unit _ ht s).2 W.init
  have hv : U.Y W W.T s + 2*e ≤ G.level s i + ε := by
    unfold Curve.Y
    linarith [W.init,hU W.T ht s,show e ≤ ε/4 from min_le_right _ _]
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) k),
    div_le_div_of_nonneg_right hy hd.le]

/-- Uniform upper punishment for all players of a finite normalized
stochastic game, using independent behavioral randomization. -/
theorem upper_level (hb : G.Normal) : G.UpperPunishment G.level := by
  intro ε hε
  choose σ D _ h using fun i => punish_one hb i hε
  obtain ⟨M,hM,hD⟩ := finite_bound D
  exact ⟨σ,M,hM,fun s i k π => (h i s k π).trans (add_le_add le_rfl (hD i))⟩

end SG.Game
