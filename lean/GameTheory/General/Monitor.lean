import GameTheory.General.Control

/-! Verification against all behavior replies. The bias and the
deviator's reserve telescope. Costs for other players decrease in
conditional expectation. All arguments are finite-horizon inductions. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG.Control
variable {I S C : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {m : S → I → ℝ} {v : I → ℝ} {e : ℝ}
  (U : Control G m v e C)

variable (hb : G.Normal) (he : 0 < e) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
  (P : I → Behavior S A)

include hb he hv in
theorem honest (k : ℕ) {c : C} {s : S} (hc : U.valid c s) {r : I → ℝ}
    (hr : U.Ready r) (i : I) :
    G.total k s ((U.monitor P).policy (c,r)) i ∈
      Icc (k * (v i - e - U.cost univ r) + U.d c s i - U.M)
          (k * (v i + e + U.cost univ r) + U.d c s i) := by
  induction k generalizing c s r with
  | zero =>
    simp only [Game.total_zero,Nat.cast_zero,zero_mul,zero_add,Set.mem_Icc]
    exact ⟨sub_nonpos.mpr (U.bias _ _ hc i).2,(U.bias _ _ hc i).1⟩
  | succ k ih =>
    let q := joint (U.x c s)
    let f := fun a => U.cost univ (U.renew c s r a)
    let d := fun a t => U.d (U.move c s a t) t i
    let τ := fun a t => (U.monitor P).cont (c,r) s a t
    have hk := Nat.cast_nonneg (α := ℝ) k
    have step (a : Joint A) (ha : 0 < q.val a) (t : S) (ht : 0 < (G.q s a).val t) :
        G.total k t (τ a t) i ∈ Icc (k * (v i - e - f a) + d a t - U.M)
          (k * (v i + e + f a) + d a t) := by
      have hc' := U.stable _ _ hc _ ha t ht
      rcases U.supported P ha r t with ⟨hr',hτ⟩|⟨j,hj,_⟩
      · unfold τ
        rw [hτ]
        exact ih hc' hr'
      · have hh : 1 ≤ f a := Reserve.crossing univ (U.Lpos he) (U.renew_pos hb he hc hr ha)
          (mem_univ j) hj
        have hl : v i - e - f a ≤ 0 := by linarith [(hv i).2]
        have hu : 1 ≤ v i + e + f a := by linarith [(hv i).1]
        have hd : d a t ∈ Icc 0 U.M := U.bias _ _ hc' i
        obtain ⟨h₁,h₂⟩ := G.total_range hb k t (τ a t) i
        exact ⟨by linarith [hd.2,mul_nonpos_of_nonneg_of_nonpos hk hl],
          by linarith [hd.1,mul_le_mul_of_nonneg_left hu hk]⟩
    have hcost : q.avg f ≤ U.cost univ r :=
      U.expected_cost hb he hc hr univ _ (fun _ _ => rfl)
    have hmul := mul_le_mul_of_nonneg_left hcost hk
    have h0 := U.cost_nonneg he hr univ
    have hd : q.avg (U.forecast c s i) ∈ Icc (v i - e + U.d c s i) (v i + e + U.d c s i) :=
      U.drift c s hc i
    rw [Machine.total,Nat.cast_succ]
    change q.avg (fun a => G.r s a i + (G.q s a).avg fun t => G.total k t (τ a t) i) ∈ _
    constructor
    · apply le_trans (b := q.avg (fun a => U.forecast c s i a +
        k * (v i - e - f a) - U.M))
      · rw [Law.sub,Law.const,Law.add,Law.mul,Law.sub,Law.const]
        linarith [hd.1]
      · apply Law.mono_pos
        intro a ha
        have h := (G.q s a).mono_pos fun t ht => (step a ha t ht).1
        rw [Law.sub,Law.const,Law.add,Law.const] at h
        change G.r s a i + (G.q s a).avg (d a) + _ - _ ≤ _
        linarith
    · apply le_trans (b := q.avg (fun a => U.forecast c s i a +
        k * (v i + e + f a)))
      · apply Law.mono_pos
        intro a ha
        have h := (G.q s a).mono_pos fun t ht => (step a ha t ht).2
        rw [Law.add,Law.const] at h
        change _ ≤ G.r s a i + (G.q s a).avg (d a) + _
        linarith
      · rw [Law.add,Law.mul,Law.add,Law.const]
        linarith [hd.2]

variable (hl : G.LowerStep m) {D : ℝ} (hD : 0 ≤ D)
  (hp : ∀ s i k (π : Reply S A i), G.total k s (deviate (P i) i π) i ≤ k * (m s i + e) + D)

include hb he hv hl hD hp in
theorem reply (k : ℕ) {c : C} {s : S} (hc : U.valid c s) {r : I → ℝ}
    (hr : U.Ready r) (i : I) (π : Reply S A i) :
    G.total k s (deviate ((U.monitor P).policy (c,r)) i π) i ≤
      k * (v i + 2*e + U.cost (univ.erase i) r) + U.d c s i + r i + D + 1 := by
  induction k generalizing c s r π with
  | zero =>
    simp only [Game.total_zero,Nat.cast_zero,zero_mul,zero_add]
    linarith [(U.bias _ _ hc i).1,(U.Lpos he).trans_le (hr i)]
  | succ k ih =>
    let J := univ.erase i
    let f := fun a => U.cost J (U.renew c s r a)
    let d := fun a t => U.d (U.move c s a t) t i
    let τ := fun a t => (U.monitor P).cont (c,r) s a t
    let g := fun a t => G.total k t (deviate (τ a t) i (tailReply π s a)) i
    let u := v i + 2*e
    have hu : 0 ≤ u := add_nonneg (hv i).1 (by positivity)
    have hk := Nat.cast_nonneg (α := ℝ) k
    have h0 := U.cost_nonneg he hr J
    have hd0 := (U.bias _ _ hc i).1
    have hr0 := (U.Lpos he).trans_le (hr i)
    have step (a : Joint A) (ha : 0 < (joint (U.x c s)).val a)
        (t : S) (ht : 0 < (G.q s a).val t) :
        g a t ≤ k * (u + f a) + d a t + U.renew c s r a i + D + 1 := by
      have hc' := U.stable _ _ hc _ ha t ht
      rcases U.supported P ha r t with ⟨hr',hτ⟩|⟨j,hj,hτ⟩
      · unfold g τ
        rw [hτ]
        exact ih hc' hr' _
      · have hn := U.renew_pos hb he hc hr ha
        have hv' : 0 ≤ d a t := (U.bias _ _ hc' i).1
        by_cases hji : j = i
        · subst j
          have hf : 0 ≤ f a := Reserve.nonneg J (U.Lpos he).le hn
          have hmi : m t i + e ≤ u + f a := by unfold u; linarith [U.level hl hc' i]
          unfold g τ
          rw [hτ]
          linarith [hp t i k (tailReply π s a),mul_le_mul_of_nonneg_left hmi hk,hn i]
        · have hf : 1 ≤ f a := Reserve.crossing J (U.Lpos he) hn
            (mem_erase.mpr ⟨hji,mem_univ j⟩) hj
          have hhi : g a t ≤ k := (G.total_range hb _ _ _ _).2
          linarith [hn i,mul_le_mul_of_nonneg_left (show 1 ≤ u + f a by linarith) hk]
    rw [Machine.dev_total,Nat.cast_succ]
    change (joint (update (U.x c s) i (π [] s))).avg (fun a => G.r s a i +
        (G.q s a).avg (g a)) ≤ ((k:ℝ)+1)*(u + U.cost J r) + U.d c s i + r i + D + 1
    rw [joint_update]
    apply Law.upper
    intro b
    let y := update (U.x c s) i (Law.dirac b)
    let q := joint y
    by_cases hs : 0 < (U.x c s i).val b
    · have hcost : q.avg f ≤ U.cost J r :=
        U.expected_cost hb he hc hr J y (fun j hj => update_of_ne (mem_erase.mp hj).1 _ _)
      let R := r i + e - U.score c s i b
      apply le_trans (b := q.avg (fun a => U.forecast c s i a +
        k * (u + f a) + R + D + 1))
      · apply Law.mono_pos
        intro a ha
        have ha' := joint_pos_of_supported (x := U.x c s) (i := i) (u := Law.dirac b)
          ha (by rw [joint_dirac _ _ _ ha]; exact hs)
        have h := (G.q s a).mono_pos fun t ht => step a ha' t ht
        simp only [Law.add,Law.const] at h
        have hR : U.renew c s r a i = R := by
          unfold renew
          rw [joint_dirac (U.x c s) i b ha]
        rw [hR] at h
        change _ ≤ G.r s a i + (G.q s a).avg (d a) + _ + _ + _ + _
        linarith
      · simp only [Law.add,Law.const,Law.mul]
        have hd : (joint (U.x c s)).avg (U.forecast c s i) ≤ v i + e + U.d c s i :=
          (U.drift c s hc i).2
        have hR : R = r i + e - (q.avg (U.forecast c s i) -
            (joint (U.x c s)).avg (U.forecast c s i)) := rfl
        have heq : u = v i + 2*e := rfl
        linarith [mul_le_mul_of_nonneg_left hcost hk]
    · apply le_trans (b := q.avg (fun a =>
        1 + (G.q s a).avg fun t => k * (m t i + e) + D))
      · apply Law.mono_pos
        intro a ha
        apply add_le_add (hb s a i).2
        apply Law.mono
        intro t
        unfold g τ
        rw [U.unsupported P (c := c) (s := s) (a := a) (i := i) (b := b) ha hs]
        exact hp _ _ _ _
      · simp only [Law.add,Law.const,Law.mul]
        have ht : q.avg (fun a => (G.q s a).avg fun t => m t i) + e ≤ u := by
          unfold u
          exact (add_le_add (U.test c s hc i b) (le_refl e)).trans_eq (by ring)
        linarith [mul_le_mul_of_nonneg_left ht hk,mul_nonneg hk h0]

include hb he hv hl in
theorem implement (hP : G.UpperPunishment m) :
    ∃ (σ : C → Behavior S A) (D : ℝ), 0 ≤ D ∧ ∀ c s, U.valid c s →
      G.Bounds (σ c) s v (3*e) D := by
  obtain ⟨P,D,hD,hp⟩ := hP e he
  obtain ⟨R,hR,hsmall⟩ := Reserve.start_large (I := I) (U.Lpos he) he
  let r : I → ℝ := fun _ => R
  have hr : U.Ready r := fun _ => hR
  have hr0 := (U.Lpos he).trans_le hR
  have hM := U.bound
  refine ⟨fun c => (U.monitor P).policy (c,r),U.M+R+D+1,by linarith,
    fun c s hc k i => ?_⟩
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hcost (J : Finset I) : k * U.cost J r ≤ k * e :=
    mul_le_mul_of_nonneg_left (hsmall J) hk
  obtain ⟨h₁,h₂⟩ := U.honest hb he hv P k hc hr i
  obtain ⟨hd₁,hd₂⟩ := U.bias _ _ hc i
  have hk' := mul_nonneg hk he.le
  refine ⟨by linarith [hcost univ],by linarith [hcost univ],fun π => ?_⟩
  apply le_trans (U.reply hb he hv P hl hD hp k hc hr i π)
  rw [show r i = R from rfl]
  linarith [hcost (univ.erase i)]

end SG.Control
