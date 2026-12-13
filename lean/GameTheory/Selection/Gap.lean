import GameTheory.Selection.Feasible

/-! The price comparison at the lower boundary, including the uniform
strict gain per unit of departure at interior prices. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x : Profile A} {i : I} {η ε : ℝ}

def Floor (G : Game S A) (η : ℝ) (s : S) (v : I → ℝ) (i : I) :=
  v i = G.level s i - η/8

def Margin (G : Game S A) (D : Set S) (η : ℝ) (z : S → I → ℝ) :=
  ∀ t ∉ D, ∀ i, G.level t i - η/8 < z t i

def Cap (G : Game S A) (s : S) (η : ℝ) (v : I → ℝ) (x : Profile A) :=
  G.Test G.level s x v (η/8)

theorem Feasible.cap (h : G.Feasible D s v z x) (hη : 0 ≤ η) (hd : D ⊆ Tᶜ)
    (hv : G.InAll D η v) (hz : G.Prices T η z) : G.Cap s η v x := by
  have ht := (feasible_iff.mp h).2.test (hz.fill hd hv) hη
  rw [h.stays.earn (v := v) (fun _ ht => fill_in ht)] at ht
  exact ht

theorem Cap.test (h : G.Cap s η v x) (hη : 0 ≤ η) : G.Test G.level s x v (η/2) :=
  test_iff.mpr fun i b => (test_iff.mp h i b).trans (add_le_add le_rfl (by linarith))

theorem Margin.uniform (h : G.Margin D η z) : ∃ ε : ℝ, 0 < ε ∧
    ∀ t ∉ D, ∀ i, ε ≤ z t i - (G.level t i - η/8) := by
  obtain ⟨d,hd,_,he⟩ := small_positive (fun a : S × I => z a.1 a.2 -
    (G.level a.1 a.2 - η/8)) zero_lt_one
  exact ⟨d,hd,fun t ht i => (he (t,i) (sub_pos.mpr (h t ht i))).le⟩

theorem Floor.max (h : G.Floor η s v i) (hv : G.InAll D η v) (t : S) (ht : t ∈ D) :
    G.level t i ≤ G.level s i := by
  have he : G.level t i - η/8 ≤ v i := (hv t ht).1 i
  rw [h] at he
  linarith

theorem Floor.gap (h : G.Floor η s v i) (hv : G.InAll D η v)
    (he : ∀ t ∉ D, ε ≤ z t i - (G.level t i - η/8)) (x : Profile A) :
    G.V s x i + ε * G.leave D s x ≤ G.change D s v z x i := by
  let p := G.trans s x
  let f := fun t => G.level t i
  let g := fun t => fill D v z t i
  let r := fun t => if t ∉ D then (1:ℝ) else 0
  have hh : p.avg (fun t => f t - G.level s i + ε * r t) ≤ p.avg (fun t => g t - v i) := by
    apply p.mono
    intro t
    by_cases ht : t ∈ D
    · simp only [f,g,r,fill_in ht,if_neg (not_not.mpr ht),mul_zero,add_zero,sub_self]
      exact sub_nonpos.mpr (h.max hv t ht)
    simp only [f,g,r,fill_out ht,if_pos ht,mul_one]
    unfold Floor at h
    linarith [he t ht]
  rw [Law.add,Law.sub,Law.const,Law.mul,Law.sub,Law.const] at hh
  exact hh

theorem Floor.weak (h : G.Floor η s v i) (hv : G.InAll D η v)
    (hz : G.Prices T η z) (hη : 0 ≤ η) (x : Profile A) :
    G.V s x i ≤ G.change D s v z x i := by
  simpa only [zero_mul,add_zero] using h.gap hv (ε:=0) (z:=z)
    (fun t _ => by linarith [hz.floor hη t i]) x

theorem Floor.strong (h : G.Floor η s v i) (hv : G.InAll D η v)
    (hz : G.Margin D η z) (hx : ¬ G.Stays D s x) :
    G.V s x i < G.change D s v z x i := by
  obtain ⟨ε,hε,he⟩ := hz.uniform
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hε (leave_pos.mpr hx)))
    (h.gap hv (fun t ht => he t ht i) x)

theorem Floor.eligible (h : G.Floor η s v i) (hv : G.InAll D η v)
    (hz : G.Margin D η z) (hf : G.Feasible D s v z x) : G.Eligible D s x i := by
  have hn (b) (hb : ¬G.Stays D s (force x i b)) : G.V s (force x i b) i < 0 :=
    lt_of_lt_of_le (h.strong hv hz hb) (hf.best _ _)
  refine ⟨fun b => ?_,hn⟩
  by_cases hb : G.Stays D s (force x i b)
  · exact sub_nonpos.mpr ((G.trans s (force x i b)).upper_pos
      (fun t ht => h.max hv t (hb.support ht)))
  exact (hn b hb).le

variable [∀ i, Nonempty (A i)]

theorem V_nonneg (hg : G.Normal) (s : S) (x : Profile A) (i : I) :
    ∃ b, 0 ≤ G.V s (force x i b) i := by
  obtain ⟨b,hb⟩ := lower_level hg s x i
  refine ⟨b,sub_nonneg.mpr ?_⟩
  unfold earn
  rw [trans_avg]
  exact hb

theorem V_bound (hg : G.Normal) (s : S) (x : Profile A) (i : I) : |G.V s x i| ≤ 1 := by
  have h := (G.trans s x).range (fun t => level_within hg t i)
  change G.earn s x G.level i ∈ Icc (0:ℝ) 1 at h
  exact abs_sub_le_iff.mpr ⟨by linarith [h.2,(level_within hg s i).1],
    by linarith [h.1,(level_within hg s i).2]⟩

theorem change_bound (H : G.Obstruction T η) (hs : s ∈ D)
    (hv : G.InAll D η v) (hz : G.Prices T η z) (x : Profile A) (i : I) :
    |G.change D s v z x i| ≤ G.leave D s x := by
  by_cases he : G.Stays D s x
  · simp [he.zero,leave_zero.mpr he]
  have hp := Law.depart (leave_pos.mpr he)
  rw [depart_change hp,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp.pos]
  apply mul_le_of_le_one_right hp.pos.le
  let q := (G.trans s x).outside D
  have ha := q.range (fun t => show z t i ∈ Icc (0:ℝ) 1 from by
    by_cases ht : t ∈ T
    · rw [hz.final _ ht]; exact level_within H.bounded.normal t i
    exact (H.core_inside (hz.live t ht)).2 i)
  have hb := (H.core_inside (hv s hs)).2 i
  change |q.avg (fun t => z t i) - v i| ≤ 1
  exact abs_sub_le_iff.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩

end SG.Game
