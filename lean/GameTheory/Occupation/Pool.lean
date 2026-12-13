import GameTheory.Occupation.Balance

/-! The final communication class. For a class reached without a
merger the original global selection gives one balance per player. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T D : Set S} {s : S} {v : I → ℝ}
  {x : S → Profile A} {η w t : ℝ} {C : Smoothing I η} {i : I} {u : ℝ → S → Profile A}

structure Pool (G : Game S A) (T B : Set S) : Prop extends G.ClassSet T B where
  full : ∀ s ∈ B, G.cluster T s = B

structure Ready (G : Game S A) (B : Set S) (x : S → Profile A) : Prop where
  stays : ∀ s ∈ B, G.Stays B s (x s)
  eligible : ∀ s ∈ B, ∀ i, G.Eligible B s (x s) i

theorem Eligible.larger {y : Profile A} (h : G.Eligible B s y i) (hd : B ⊆ D) :
    G.Eligible D s y i := ⟨h.1,fun b hn => h.2 b (fun hs => hn (hs.mono hd))⟩

namespace Pool
variable (h : G.Pool T B)

def law (h : G.Pool T B) (t : ℝ) (x : S → Profile A) :=
  G.occupation B h.nonempty (G.schedule t) x

def pay (h : G.Pool T B) (t : ℝ) (x : S → Profile A) := G.income x (h.law t x)

def rate (h : G.Pool T B) (t : ℝ) (x : S → Profile A) := G.outflow B x (h.law t x)

def err (h : G.Pool T B) (t : ℝ) (x : S → Profile A) :=
  (G.schedule t + h.rate t x)*(3*t^8 + G.schedule t)

include h
theorem common (hs : s ∈ B) (t : ℝ) (x : S → Profile A) (i : I) (r : S) (hr : r ∈ B) :
    G.adaptive T t x r i = adjustRate (G.schedule t) (G.level s i) (h.pay t x i) := by
  rw [G.adaptive_eq h.nonempty (h.live hr) (h.full r hr),h.equal r hr s hs]; rfl

theorem support (ht : G.Tuning t (G.schedule t)) (x : S → Profile A) :
    (h.law t x).On B := G.occupation_on _ _ ht.unit _

theorem rate_nn (t : ℝ) (x : S → Profile A) : 0 ≤ h.rate t x := (G.outflow_unit _ _ _).1

theorem avg_rate (t : ℝ) (x : S → Profile A) :
    (h.law t x).avg (fun s => G.leave B s (x s)) = h.rate t x := (G.outflow_avg _ _ _).symm

theorem pay_unit (hb : G.Normal) (t : ℝ) (x : S → Profile A) (i : I) :
    h.pay t x i ∈ Icc (0:ℝ) 1 := (h.law t x).range (fun s => reward_range hb s (x s) i)

end Pool

variable [∀ i, Nonempty (A i)]

theorem Global.net_adv (g : G.Global T C v x u) (h : G.Bottom T C v w) (H : G.Obstruction T η)
    (hg : G.Generic T C) (hc : G.Pool T B) (hx : G.Ready B x) :
    ∀ᶠ t in vanish, ∀ s ∈ B, ∀ i, 0 ≤ G.adv i (G.adaptive T t (u t) s i) s (u t s) +
      G.extra T η v s (u t s) i := by
  apply eventually_all.mpr
  intro s
  by_cases hs : s ∈ B
  · have hl := hc.live hs
    have he : ∀ᶠ t in vanish, ∀ i, 0 ≤ G.adv i (G.adaptive T t (u t) s i) s (u t s) +
        G.extra T η v s (u t s) i := by
      apply eventually_all.mpr
      intro i
      filter_upwards [(g s hl).discount ((hx.eligible s hs i).larger hc.live),vanish_small]
        with t ht ht'
      change 0 ≤ G.adv i (G.adaptive T t (u t) s i) s (u t s) +
        G.bonus Tᶜ s v (G.constant T v) η t i (u t s) at ht
      by_cases hf : G.Floor η s v i
      · rw [bonus,if_pos hf,h.net_level H hg hl _ hf,net,add_sub_cancel_left] at ht
        apply ht.trans
        apply add_le_add le_rfl
        apply mul_le_of_le_one_left _ (sub_le_self _ ht'.1.le)
        rw [extra,if_pos hf]
        exact mul_nonneg (by linarith [H.pos]) (G.leave_unit _ _ _).1
      simpa only [extra,bonus,if_neg hf] using ht
    exact he.mono fun _ hh _ => hh
  exact Eventually.of_forall fun _ he => (hs he).elim

theorem Pool.balance (hc : G.Pool T B) (hs : s ∈ B)
    (g : G.Global T C v x u) (h : G.Bottom T C v w) (H : G.Obstruction T η)
    (hg : G.Generic T C) (hx : G.Ready B x) :
    ∀ᶠ t in vanish, ∀ i,
      -(hc.err t (u t)) ≤ (hc.law t (u t)).avg (fun y => G.net T η v y (u t y) i) +
        adjustRate (G.schedule t) (G.level s i) (hc.pay t (u t) i) *
          (hc.pay t (u t) i - G.level s i) := by
  filter_upwards [scheduled H.bounded.normal,g.net_adv h H hg hc hx] with t ht he
  intro i
  let α := adjustRate (G.schedule t) (G.level s i) (hc.pay t (u t) i)
  let p := hc.law t (u t)
  have ha : α ∈ Ioc (0:ℝ) (G.schedule t) := adjust_range ht.unit _ _
  have hh : 0 ≤ p.avg (fun r => G.adv i α r (u t r) + G.extra T η v r (u t r) i) := by
    apply p.lower_pos
    intro r hr
    have hb := hc.support ht (u t) r hr
    rw [show α = _ from (hc.common hs t _ i r hb).symm]
    exact he r hb i
  have hp : p.Restarts (G.matrix (u t)) B (Law.uniformOn B hc.nonempty) (G.schedule t) :=
    Law.occupation_restarts _ _ _ ht.unit
  have hu := hc.adv_balance H.bounded.normal ht ha hs hp i
  rw [Law.add] at hh
  simp only [net,Law.add]
  change -((G.schedule t + G.outflow B (u t) p)*(3*t^8 + G.schedule t)) ≤
    p.avg (fun y => G.V y (u t y) i) + p.avg (fun y => G.extra T η v y (u t y) i) +
      α * (G.income (u t) p i - G.level s i)
  linarith

end SG.Game
