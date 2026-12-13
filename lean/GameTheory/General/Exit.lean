import GameTheory.General.Plan

/-! Section "Finite plans leading to a terminal". The budget from
Identification.lean is propagated through arbitrary state transitions.
All estimates below hold at every finite horizon, with one additive
constant independent of the unilateral behavior strategy. -/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SG

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

theorem Identify.budget_avg (q : Law S) (d : ℝ) (F : S → ℝ) (w : I → ℝ) (i : I) :
    q.avg (fun s => Identify.budget d (F s) w i) =
      Identify.budget d (q.avg F) w i := by
  unfold Identify.budget
  rw [Law.add,Law.const,Law.div,Law.add,Law.const]

namespace Plan

variable (G : Game S A) {m : S → I → ℝ} {T : Set S}

/-- The two error accounts carried by a plan. Honest play pays the
failure probability itself. A deviator pays the budget for assigning an
incorrect punishment. -/
def Realizes (P : Plan S A) (s : S) (T : Set S) (m : S → I → ℝ) (d e : ℝ)
    (w : I → ℝ) (σ : Behavior S A) (D : ℝ) : Prop :=
  let F := P.mean G s (failAt T)
  ∀ (k : ℕ) i,
    k * (P.credit G s m i - F) - D ≤ G.total k s σ i ∧
    G.total k s σ i ≤ k * (P.credit G s m i + F) + D ∧
    ∀ π : Reply S A i, G.total k s (deviate σ i π) i ≤
      k * (P.response G s i π (fun t => m t i) + e + Identify.budget d F w i) + D

theorem stop_realizes [Nonempty I] (hb : G.Normal) (hm : Game.Within m)
    (ht : G.Terminals T m) (hp : G.UpperPunishment m) (s : S)
    {d e : ℝ} (hd : 0 < d) (he : 0 < e) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (σ : Behavior S A) (D : ℝ), Realizes G stop s T m d e w σ D := by
  obtain ⟨σ,D,hD,hσ⟩ := hp e he
  obtain ⟨j,_,hj⟩ := univ.exists_max_image w univ_nonempty
  refine ⟨σ j,D,fun k i => ?_⟩
  change k * (m s i - failAt T s) - D ≤ _ ∧
    _ ≤ k * (m s i + failAt T s) + D ∧
    ∀ π : Reply S A i, G.total k s (deviate (σ j) i π) i ≤
      k * (m s i + e + Identify.budget d (failAt T s) w i) + D
  have h0 := Identify.nonneg hd.le (failAt_range T s).1 hw i
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hbgt := mul_nonneg hk h0
  by_cases hs : s ∈ T
  · simp only [G.terminal_total (ht s hs),failAt,if_pos hs] at *
    exact ⟨by linarith,by linarith,fun _ => by linarith [mul_nonneg hk he.le]⟩
  · simp only [failAt,if_neg hs] at *
    obtain ⟨hl,hu⟩ := G.total_range hb k s (σ j) i
    obtain ⟨hm0,hm1⟩ := hm s i
    refine ⟨by nlinarith,by nlinarith,fun π => ?_⟩
    by_cases hne : j = i
    · subst j
      linarith [hσ s i k π]
    have hwrong := Identify.wrong hd hw hne (hj i (mem_univ i))
    have hx : 1 ≤ m s i + e + Identify.budget d 1 w i := by linarith
    linarith [mul_le_mul_of_nonneg_left hx hk,
      (G.total_range hb k s (deviate (σ j) i π) i).2]

theorem realizes [Nonempty I] (hb : G.Normal) (hm : Game.Within m)
    (ht : G.Terminals T m) (hp : G.UpperPunishment m) (P : Plan S A) (s : S)
    {d e : ℝ} (hd : 0 < d) (he : 0 < e) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (σ : Behavior S A) (D : ℝ), Realizes G P s T m d e w σ D := by
  induction P generalizing s w with
  | stop => exact stop_realizes G hb hm ht hp s hd he w hw
  | play x tail ih =>
    let F := fun a t => mean G (tail a t) t (failAt T)
    let f := fun a => (G.q s a).avg (F a)
    have hf (a) : 0 ≤ f a := Law.lower _ fun t => (fail_range G (tail a t) t T).1
    let w' := Identify.next d x f w
    have hw' (a i) : 0 < w' a i := Identify.next_pos hd hf hw a i
    choose σ D hσ using (fun a t => ih a t t (w' a) (hw' a))
    obtain ⟨M,hM,hmx⟩ := finite_bound (fun p : Joint A × S => D p.1 p.2)
    have hD (a t) : D a t ≤ M := hmx (a,t)
    let τ := prepend (fun _ => x) (fun _ a => start (σ a))
    refine ⟨τ,M+1,fun k i => ?_⟩
    cases k with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,zero_sub,zero_add,Game.total_zero]
      exact ⟨by linarith,by linarith,fun _ => by linarith⟩
    | succ k =>
      let v := fun a t => credit G (tail a t) t m i
      let V := credit G (play x tail) s m i
      let H := mean G (play x tail) s (failAt T)
      have hr : V ∈ Icc (0:ℝ) 1 := credit_range G _ _ hm i
      have hH : 0 ≤ H := (fail_range G _ _ T).1
      have hV : (joint x).avg (fun a => (G.q s a).avg (v a)) = V := rfl
      have hF : (joint x).avg (fun a => (G.q s a).avg (F a)) = H := rfl
      have eq : G.total (k+1) s τ i = (joint x).avg
          (fun a => G.r s a i + (G.q s a).avg fun t => G.total k t (σ a t) i) := by
        simp only [Game.total_step,τ,after_prepend,Game.total_start]
        rfl
      refine ⟨?_,?_,fun π => ?_⟩
      · rw [eq]
        apply le_trans (b := (joint x).avg (fun a =>
          (G.q s a).avg fun t => k * (v a t - F a t) - M))
        · simp only [Law.sub,Law.const,Law.mul,hV,hF,Nat.cast_succ]
          change (_:ℝ) * (V - H) - _ ≤ _
          linarith [hr.2]
        · apply Law.mono
          intro a
          apply le_add_of_nonneg_of_le (hb s a i).1
          apply Law.mono
          intro t
          exact (sub_le_sub_left (hD a t) _).trans (hσ a t k i).1
      · rw [eq]
        apply le_trans (b := (joint x).avg (fun a =>
          1 + (G.q s a).avg fun t => k * (v a t + F a t) + M))
        · apply Law.mono
          intro a
          apply add_le_add (hb s a i).2
          apply Law.mono
          intro t
          exact (hσ a t k i).2.1.trans (add_le_add le_rfl (hD a t))
        · simp only [Law.add,Law.const,Law.mul,hV,hF,Nat.cast_succ]
          change _ ≤ (_:ℝ) * (V + H) + _
          linarith [hr.1]
      · let q := joint (update x i (π [] s))
        let r := fun a t => response G (tail a t) t i (tailReply π s a) (fun z => m z i)
        let R := response G (play x tail) s i π (fun t => m t i)
        have hR : 0 ≤ R := (response_range G _ _ i π (fun t => hm t i)).1
        have hq : q.avg (fun a => (G.q s a).avg (r a)) = R := rfl
        have heq : G.total (k+1) s (deviate τ i π) i = q.avg
            (fun a => G.r s a i + (G.q s a).avg fun t =>
              G.total k t (deviate (σ a t) i (tailReply π s a)) i) := by
          simp only [Game.total_step,τ,after_deviate,after_prepend,Game.total_dev_start]
          rfl
        have hbudget : q.avg (fun a => (G.q s a).avg (fun t =>
            Identify.budget d (F a t) (w' a) i)) = Identify.budget d H w i := by
          simp only [Identify.budget_avg]
          exact Identify.mean_budget hd hf hw x i (π [] s)
        rw [heq]
        apply le_trans (b := q.avg (fun a => 1 + (G.q s a).avg fun t =>
          k * (r a t + e + Identify.budget d (F a t) (w' a) i) + M))
        · apply Law.mono
          intro a
          apply add_le_add (hb s a i).2
          apply Law.mono
          intro t
          exact ((hσ a t k i).2.2 (tailReply π s a)).trans (add_le_add le_rfl (hD a t))
        · simp only [Law.add,Law.const,Law.mul,hq,hbudget,Nat.cast_succ]
          change _ ≤ (_:ℝ) * (R + e + Identify.budget d H w i) + _
          linarith [Identify.nonneg hd.le hH hw i]

end Plan

namespace Game
variable [Nonempty I] (G : Game S A) {m : S → I → ℝ} {T : Set S}

/-- Part B implies a uniform equilibrium payoff. This theorem assumes
upper punishments but does not need the lower one-step property. -/
theorem uniform_of_exits (hb : G.Normal) (hm : Within m)
    (ht : G.Terminals T m) (hp : G.UpperPunishment m) (h : G.Exits T m) :
    G.HasUniform := by
  apply G.hasUniform_of_local
  intro ε hε s
  let c : ℝ := Fintype.card I + 4
  have hc : 0 < c := by unfold c; positivity
  let e := min 1 (ε/c)
  have he : 0 < e := lt_min zero_lt_one (div_pos hε hc)
  have hce : c * e ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (min_le_right _ _)
  have he1 : e * e ≤ e := mul_le_of_le_one_left he.le (min_le_left _ _)
  have heε : e ≤ ε := (le_mul_of_one_le_left he.le
    (show 1 ≤ c by unfold c; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)])).trans hce
  obtain ⟨P,hF,hr⟩ := h s (e*e) (mul_pos he he)
  obtain ⟨σ,D,hσ⟩ := P.realizes G hb hm ht hp s (mul_pos he he) he (fun _ => e) (fun _ => he)
  refine ⟨P.credit G s m,P.credit_range G s hm,σ,D,fun k i => ?_⟩
  obtain ⟨hl,hu,hd⟩ := hσ k i
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hle := (hF.trans he1).trans heε
  refine ⟨le_trans ?_ hl,hu.trans ?_,fun π => (hd π).trans ?_⟩
  · exact sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) hk) _
  · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) hk) le_rfl
  · apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ hk
    unfold c at hce
    linarith [hr i π,Identify.initial he hF i]

end Game
end SG
