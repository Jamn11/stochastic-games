import GameTheory.Selection.Minimum

/-! Multi-affine functionals of independent profiles. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I B S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {F H : Profile A → ℝ}

def Multi (F : Profile A → ℝ) := ∀ (x : Profile A) (i : I) (u : Law (A i)),
  F (update x i u) = u.avg (fun b => F (force x i b))

namespace Multi

omit [Fintype I] in
theorem const (r : ℝ) : Multi (A:=A) (fun _ => r) :=
  fun _ _ _ => (Law.const _ _).symm

theorem joint (f : Joint A → ℝ) : Multi (fun x => (SG.joint x).avg f) :=
  fun _ _ _ => joint_update _ _ _ _

omit [Fintype I] in
theorem add (h : Multi F) (k : Multi H) : Multi (fun x => F x + H x) := by
  intro x i u
  dsimp only
  rw [h x i u,k x i u,Law.add]

omit [Fintype I] in
theorem sub (h : Multi F) (k : Multi H) : Multi (fun x => F x - H x) := by
  intro x i u
  dsimp only
  rw [h x i u,k x i u,Law.sub]

omit [Fintype I] in
theorem mul (c : ℝ) (h : Multi F) : Multi (fun x => c * F x) := by
  intro x i u
  dsimp only
  rw [h x i u,Law.mul]

omit [Fintype I] in
theorem sum (s : Finset B) {f : B → Profile A → ℝ} (h : ∀ b, Multi (f b)) :
    Multi (fun x => ∑ b ∈ s, f b x) := by
  intro x i u
  dsimp only
  rw [u.sum s (fun b d => f b (force x i d))]
  exact sum_congr rfl fun b _ => h b _ _ _

omit [Fintype I] in
theorem at_value (h : Multi F) (x : Profile A) (i : I) :
    F x = (x i).avg (fun b => F (force x i b)) := by
  simpa only [update_eq_self] using h x i (x i)

omit [Fintype I] in
theorem mix (h : Multi F) (x : Profile A) (i : I) (p q : Law (A i)) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) :
    F (update x i (p.mix q r hr)) = (1-r)*F (update x i p) + r*F (update x i q) := by
  rw [h x i _,Law.mix_avg,h x i p,h x i q]

omit [Fintype I] in
theorem at_update (h : Multi F) (i : I) (p : Law (A i)) :
    Multi (fun x => F (update x i p)) := by
  intro x j u
  dsimp only
  by_cases hj : j = i
  · subst j
    simp only [force,update_idem,Law.const]
  rw [update_comm hj,h (update x i p) j u]
  apply Law.cong
  intro b _
  rw [force,force,update_comm hj]

omit [Fintype I] in
theorem at_force (h : Multi F) (i : I) (b : A i) :
    Multi (fun x => F (force x i b)) := h.at_update _ _

omit [Fintype I] in
theorem bernstein (h : Multi F) (x : Profile A) (a : Joint A) (J : Finset I)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    F (pulse x a J r) =
      ∑ K ∈ J.powerset, r^K.card*(1-r)^(J.card-K.card)*F (replaceAt x a K) := by
  induction J using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i J hi ih =>
    have he : update (pulse x a J r) i (x i) = pulse x a J r := by
      conv_lhs => arg 3; rw [show x i = pulse x a J r i from (if_neg hi).symm]
      exact update_eq_self _ _
    rw [pulse_insert x a i J hr,h.mix,he]
    change (1-r)*F (pulse x a J r) + r*F (force (pulse x a J r) i (a i)) = _
    rw [force_pulse x a hi,ih x,ih (force x i (a i)),sum_powerset_insert hi,mul_sum,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro K hK
      have hk := card_le_card (mem_powerset.mp hK)
      rw [card_insert_of_not_mem hi,show J.card + 1 - K.card = J.card - K.card + 1 by omega,
        pow_succ]
      ring
    apply sum_congr rfl
    intro K hK
    have hk : i ∉ K := fun h => hi (mem_powerset.mp hK h)
    rw [card_insert_of_not_mem hi,card_insert_of_not_mem hk,Nat.add_sub_add_right,
      replace_insert,pow_succ]
    ring

end Multi

namespace Game
variable [Fintype S] (G : Game S A)
theorem multi_trans (s : S) (f : S → ℝ) : Multi (fun x => (G.trans s x).avg f) :=
  fun x i p => G.trans_update s x i p f

theorem multi_leave (D : Set S) (s : S) : Multi (G.leave D s) :=
  G.multi_trans s _

theorem multi_V (s : S) (i : I) : Multi (fun x => G.V s x i) :=
  (G.multi_trans s (fun t => G.level t i)).sub (Multi.const _)

theorem multi_change (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (i : I) :
    Multi (fun x => G.change D s v z x i) :=
  (G.multi_trans s (fun t => fill D v z t i)).sub (Multi.const _)

end Game
end SG
