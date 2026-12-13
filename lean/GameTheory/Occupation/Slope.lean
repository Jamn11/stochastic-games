import GameTheory.Occupation.Ranking

/-! The positive part of the common gradient supplies a single
nonnegative penalty for all true-terminal departures. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T D : Set S} {s r : S} {x : S → Profile A} {i : I}
  {y : Profile A} {J : Finset I} {a : Joint A} {v : I → ℝ} {η w : ℝ} {C : Smoothing I η}
  {u : ℝ → S → Profile A}

theorem Exit.widen (e : G.Exit B s y J a) (hd : B ⊆ D)
    (hl : ¬ G.Stays D s (replaceAt y a J)) : G.Exit D s y J a :=
  ⟨e.nonempty,hl,fun K hK => (e.minimal K hK).mono hd⟩

def slopeWeight (G : Game S A) (T : Set S) (C : Smoothing I η) (v : I → ℝ) (r : S) (i : I) :=
  max 0 (grad (G.W T C r) v i)

def Tied (G : Game S A) (T : Set S) (v : I → ℝ) (x : S → Profile A) (s : S) (a : Joint A) :=
  ∀ i, G.change Tᶜ s v (G.constant T v) (force (x s) i (a i)) i = 0

variable [∀ i, Nonempty (A i)]

theorem Bottom.slope (h : G.Bottom T C v w) (H : G.Obstruction T η)
    (hg : G.Generic T C) (hr : r ∉ T) (hs : s ∉ T) (y : Profile A) :
    (∑ i, G.slopeWeight T C v r i * G.net T η v s y i) ≤
      fderiv ℝ (G.W T C s) v (G.change Tᶜ s v (G.constant T v) y) := by
  rw [deriv_axes]
  apply sum_le_sum
  intro i _
  have he : grad (G.W T C r) v i = grad (G.W T C s) v i :=
    congrArg (fun f : (I → ℝ) →L[ℝ] ℝ => f (axis i)) ((h.agree r hr s hs).fderiv_eq (𝕜:=ℝ))
  rw [slopeWeight,he]
  let g := grad (G.W T C s) v i
  have hc := h.signs H hs
  by_cases hp : 0 < g
  · have hf : G.Floor η s v i := (show G.level s i - η/8 ≤ v i from
      (h.member s hs).1 i).eq_of_not_lt (fun hl => hp.not_le (hc.minus i hl)) |>.symm
    rw [max_eq_right hp.le,h.net_level H hg hs _ hf,mul_comm]
  rw [max_eq_left (not_lt.mp hp),zero_mul]
  by_cases hn : g < 0
  · have hv := (show v i ≤ 7/8 from (h.member s hs).2 i).eq_of_not_lt
      (fun hh => hn.not_le (hc.plus i hh))
    apply mul_nonneg_of_nonpos_of_nonpos _ hn.le
    exact sub_nonpos.mpr (((G.trans s y).upper fun t =>
      (h.pit H hs).filled.upper H t i).trans_eq hv.symm)
  have hh : grad (G.W T C s) v i = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
  rw [hh,mul_zero]

theorem Global.penalty (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hb : G.Pool T B) (hr : r ∈ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ B, ∀ a, G.Tied T v x s a → ∀ J, G.Exit B s (x s) J a →
      let y := replaceAt (x s) a J
      G.leave Tᶜ s y ≤ K * (-(∑ i, G.slopeWeight T C v r i * G.net T η v s y i)) := by
  let F (s : S) (y : Profile A) :=
    -(∑ i, G.slopeWeight T C v r i * G.net T η v s y i)
  obtain ⟨K,hK,hh⟩ := finite_bound (fun p : S × Finset I × Joint A =>
    let y := replaceAt (x p.1) p.2.2 p.2.1
    G.leave Tᶜ p.1 y / F p.1 y)
  refine ⟨K,hK,?_⟩
  intro s hs a ha J he
  let y := replaceAt (x s) a J
  have hl := hb.live hs
  have hm := h.slope H hg (hb.live hr) hl y
  change G.leave Tᶜ s y ≤ K * F s y
  by_cases hr' : G.Stays Tᶜ s y
  · rw [leave_zero.mpr hr']
    rw [hr'.zero,map_zero] at hm
    exact mul_nonneg hK (neg_nonneg.mpr hm)
  have hw := g s hl
  have hd := hw.pit.descent (hw.pit.cap hw.feasible) (he.widen hb.live hr') (matches_of ha)
  have hp : 0 < F s y := neg_pos.mpr (hm.trans_lt hd)
  exact (div_le_iff₀ hp).mp (hh (s,J,a))

end SG.Game
