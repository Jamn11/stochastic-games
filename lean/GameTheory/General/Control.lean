import GameTheory.General.Machine
import GameTheory.General.Reserve

/-!
An implementation lemma for repeated safe play. A public controller
carries a bounded bias d. At every valid position the expectation of
stage payoff plus next bias, less current bias, is within e of v. In a
finite repeated block the bias will be the remaining honest forecast
minus the remaining benchmark, plus a constant.
-/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG
variable {I S C : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

structure Control (G : Game S A) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) (C : Type) where
  valid : C → S → Prop
  x : C → S → Profile A
  move : C → S → Joint A → S → C
  d : C → S → I → ℝ
  M : ℝ
  bound : 0 ≤ M
  bias : ∀ c s, valid c s → ∀ i, d c s i ∈ Icc 0 M
  stable : ∀ c s, valid c s → ∀ a, 0 < (joint (x c s)).val a →
    ∀ t, 0 < (G.q s a).val t → valid (move c s a t) t
  test : ∀ c s, valid c s → G.Test m s (x c s) v e
  drift : ∀ c s, valid c s → ∀ i, (joint (x c s)).avg
    (fun a => G.r s a i + (G.q s a).avg fun t => d (move c s a t) t i) ∈
      Icc (v i - e + d c s i) (v i + e + d c s i)

namespace Control
variable {G : Game S A} {m : S → I → ℝ} {v : I → ℝ} {e : ℝ} (U : Control G m v e C)

def forecast (c : C) (s : S) (i : I) (a : Joint A) : ℝ :=
  G.r s a i + (G.q s a).avg fun t => U.d (U.move c s a t) t i

def score (c : C) (s : S) (i : I) (b : A i) : ℝ :=
  (joint (update (U.x c s) i (Law.dirac b))).avg (U.forecast c s i) -
    (joint (U.x c s)).avg (U.forecast c s i)

theorem centered (c : C) (s : S) (i : I) : (U.x c s i).avg (U.score c s i) = 0 := by
  unfold score
  rw [Law.sub,Law.const,← joint_expand,sub_self]

theorem forecast_range (hb : G.Normal) {c : C} {s : S} (hc : U.valid c s)
    (i : I) {a : Joint A} (ha : 0 < (joint (U.x c s)).val a) :
    U.forecast c s i a ∈ Icc 0 (U.M+1) := by
  have h := (G.q s a).range_pos (fun t ht => U.bias _ t (U.stable _ _ hc _ ha t ht) i)
  unfold forecast
  constructor <;> linarith [h.1,h.2,(hb s a i).1,(hb s a i).2]

theorem score_bound (hb : G.Normal) {c : C} {s : S} (hc : U.valid c s)
    (i : I) (b : A i) (hs : 0 < (U.x c s i).val b) : |U.score c s i b| ≤ U.M+1 := by
  have h₁ := (joint (U.x c s)).range_pos (fun _ ha => U.forecast_range hb hc i ha)
  have h₂ := (joint (update (U.x c s) i (Law.dirac b))).range_pos
    (f := U.forecast c s i) (l := 0) (u := U.M+1) (fun a ha =>
      U.forecast_range hb hc i (joint_pos_of_supported ha (by rw [joint_dirac _ _ _ ha]; exact hs)))
  unfold score
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem level (hl : G.LowerStep m) {c : C} {s : S} (hc : U.valid c s) (i : I) :
    m s i ≤ v i + e := by
  obtain ⟨b,hb⟩ := hl s (U.x c s) i
  exact hb.trans (U.test _ _ hc i b)

def L := Reserve.limit (U.M+1) e
theorem Lpos (he : 0 < e) : 0 < U.L :=
  Reserve.positive (by linarith [U.bound]) he

def Ready (r : I → ℝ) : Prop := ∀ i, U.L ≤ r i
def renew (c : C) (s : S) (r : I → ℝ) (a : Joint A) (i : I) : ℝ :=
  r i + e - U.score c s i (a i)

theorem renew_pos (hb : G.Normal) (he : 0 < e) {c : C} {s : S} (hc : U.valid c s)
    {r : I → ℝ} (hr : U.Ready r) {a : Joint A} (ha : 0 < (joint (U.x c s)).val a)
    (i : I) : 0 < U.renew c s r a i :=
  Reserve.next_pos he (hr i) (U.score_bound hb hc i _ (joint_pos_iff.mp ha i))

abbrev cost (J : Finset I) (r : I → ℝ) := Reserve.cost J U.L r

theorem cost_nonneg (he : 0 < e) {r : I → ℝ} (hr : U.Ready r) (J : Finset I) :
    0 ≤ U.cost J r :=
  Reserve.nonneg J (U.Lpos he).le (fun i => (U.Lpos he).trans_le (hr i))

theorem expected_cost (hb : G.Normal) (he : 0 < e) {c : C} {s : S} (hc : U.valid c s)
    {r : I → ℝ} (hr : U.Ready r) (J : Finset I) (y : Profile A)
    (hy : ∀ i ∈ J, y i = U.x c s i) :
    (joint y).avg (fun a => U.cost J (U.renew c s r a)) ≤ U.cost J r := by
  unfold cost Reserve.cost
  rw [Law.sum _ _ (fun i a => Reserve.weight U.L (U.renew c s r a i))]
  apply sum_le_sum
  intro i hi
  change (joint y).avg (fun a => Reserve.weight U.L (r i + e - U.score c s i (a i))) ≤ _
  rw [joint_marginal y i (fun b => Reserve.weight U.L (r i + e - U.score c s i b)),hy i hi]
  exact Reserve.super (U.x c s i) (U.score c s i) (by linarith [U.bound]) he (hr i)
    (U.score_bound hb hc i) (U.centered c s i)

variable (P : I → Behavior S A)

/-- Unsupported moves have priority. Otherwise punish one crossing
player, or continue with updated public memory. -/
def monitor : Machine (C × (I → ℝ)) S A where
  act z s := U.x z.1 s
  advance z s a t :=
    if h : ∃ i, ¬ 0 < (U.x z.1 s i).val (a i) then Sum.inr (P h.choose)
    else if h' : ∃ i, U.renew z.1 s z.2 a i < U.L then Sum.inr (P h'.choose)
    else Sum.inl (U.move z.1 s a t,U.renew z.1 s z.2 a)

theorem unsupported {c : C} {s : S} {a : Joint A} {i : I} {b : A i}
    (ha : 0 < (joint (update (U.x c s) i (Law.dirac b))).val a)
    (hb : ¬ 0 < (U.x c s i).val b) (r : I → ℝ) (t : S) :
    (U.monitor P).cont (c,r) s a t = P i := by
  have h : ∃ j, ¬ 0 < (U.x c s j).val (a j) :=
    ⟨i,by rw [joint_dirac _ _ _ ha]; exact hb⟩
  have hi : h.choose = i := by
    by_contra hn
    apply h.choose_spec
    simpa only [update_of_ne hn] using joint_pos_iff.mp ha h.choose
  simp only [Machine.cont,monitor,dif_pos h,hi,Sum.elim_inr,id_eq]

theorem supported {c : C} {s : S} {a : Joint A}
    (ha : 0 < (joint (U.x c s)).val a) (r : I → ℝ) (t : S) :
    (U.Ready (U.renew c s r a) ∧ (U.monitor P).cont (c,r) s a t =
      (U.monitor P).policy (U.move c s a t,U.renew c s r a)) ∨
    (∃ j, U.renew c s r a j < U.L ∧ (U.monitor P).cont (c,r) s a t = P j) := by
  have h : ¬ ∃ i, ¬ 0 < (U.x c s i).val (a i) :=
    fun ⟨i,hi⟩ => hi (joint_pos_iff.mp ha i)
  simp only [Machine.cont,monitor,dif_neg h]
  by_cases h' : ∃ i, U.renew c s r a i < U.L
  · right
    rw [dif_pos h']
    exact ⟨_,h'.choose_spec,rfl⟩
  · left
    rw [dif_neg h']
    exact ⟨fun i => le_of_not_gt fun hn => h' ⟨i,hn⟩,rfl⟩

end Control
end SG
