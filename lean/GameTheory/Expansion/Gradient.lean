import GameTheory.Expansion.Exit

/-! The departure estimate obtained by applying the expansion to the
negative directional derivative of the smooth cost. -/
noncomputable section
open Set Filter Topology Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y : Profile A} {i : I} {b : A i} {η w d : ℝ} {C : Smoothing I η}
  {a : Joint A} {J : Finset I}

def decrease (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (v : I → ℝ) (z : S → I → ℝ) (x : Profile A) :=
  -fderiv ℝ (G.W T C s) v (G.change D s v z x)

def scaleGrad (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (v : I → ℝ) :=
  ∑ i, |grad (G.W T C s) v i|

def Binds (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ)
    (x y : Profile A) :=
  ∀ i b, 0 < (y i).val b → G.change D s v z (force x i b) i = 0

theorem scaleGrad_nn : 0 ≤ G.scaleGrad T C s v :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem multi_decrease : Multi (G.decrease T C D s v z) := by
  have he : G.decrease T C D s v z = fun x =>
      ∑ i, (-grad (G.W T C s) v i) * G.change D s v z x i := by
    funext x
    simp only [decrease,deriv_axes,← sum_neg_distrib,neg_mul,mul_comm]
  rw [he]
  exact Multi.sum _ (fun i => (G.multi_change D s v z i).mul _)

theorem Stays.decrease_zero (h : G.Stays D s x) :
    G.decrease T C D s v z x = 0 := by rw [decrease,h.zero,map_zero,neg_zero]

theorem Exit.matches (e : G.Exit D s x J a) (hj : ∀ i, J ≠ {i}) :
    G.Matches s x J a (fill D v z) v := by
  intro i hi
  have hs := e.minimal {i} (Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr hi,(hj i).symm⟩)
  rw [replace_single] at hs
  exact congrFun (hs.earn (fun _ ht => fill_in ht)) i

theorem matches_of (h : ∀ i, G.change D s v z (force x i (a i)) i = 0) :
    G.Matches s x J a (fill D v z) v := fun i _ => sub_eq_zero.mp (h i)

theorem Critical.bound (hc : G.Critical T C s v) (hv : v ∈ G.innerBox s η)
    (hd : 0 ≤ d) {u : I → ℝ}
    (hl : ∀ i, G.Floor η s v i → -d ≤ u i) (hu : ∀ i, v i = 7/8 → u i ≤ 0) :
    -fderiv ℝ (G.W T C s) v u ≤ G.scaleGrad T C s v * d := by
  rw [deriv_axes,scaleGrad,← sum_neg_distrib,sum_mul]
  apply sum_le_sum
  intro i _
  have hm : G.level s i - η/8 ≤ v i := hv.1 i
  have hp : v i ≤ 7/8 := hv.2 i
  let g := grad (G.W T C s) v i
  change -(u i * g) ≤ |g| * d
  rcases lt_trichotomy 0 g with hg|hg|hg
  · have hi : G.Floor η s v i := (hm.eq_of_not_lt (fun h => hg.not_le (hc.minus i h))).symm
    rw [abs_of_pos hg]
    linarith [mul_le_mul_of_nonneg_right (hl i hi) hg.le]
  · rw [← hg,mul_zero,neg_zero,abs_zero,zero_mul]
  have hi := hp.eq_of_not_lt (fun h => hg.not_le (hc.plus i h))
  exact (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos (hu i hi) hg.le)).trans
    (mul_nonneg (abs_nonneg g) hd)

variable [∀ i, Nonempty (A i)]

theorem Site.bound (h : G.Site T C D s v z) (hc : G.Critical T C s v) (hd : 0 ≤ d)
    (hl : ∀ i, G.Floor η s v i → -d ≤ G.change D s v z y i) :
    G.decrease T C D s v z y ≤ G.scaleGrad T C s v * d := by
  apply hc.bound (h.box s h.mem) hd hl
  intro i hi
  exact sub_nonpos.mpr (((G.trans s y).upper fun t => h.filled.upper h.obs t i).trans_eq hi.symm)

theorem Site.loss (h : G.Site T C D s v z) (hc : G.Critical T C s v)
    (hx : G.Cap s η v x) (e : G.Exit D s x J a)
    (hm : G.Matches s x J a (fill D v z) v) :
    ∃ i, G.Floor η s v i ∧ G.change D s v z (replaceAt x a J) i < 0 := by
  by_contra! hn
  have hh := h.bound (y:=replaceAt x a J) hc le_rfl (by simpa only [neg_zero] using hn)
  rw [decrease,mul_zero,neg_nonpos] at hh
  exact (h.descent hx e hm).not_le hh

theorem Site.expansion (h : G.Site T C D s v z) (hx : G.Feasible D s v z x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, G.Binds D s v z x y →
      c * G.leave D s y ≤ G.decrease T C D s v z y := by
  let U := fun a : Joint A => ∀ i, G.change D s v z (force x i (a i)) i = 0
  obtain ⟨c,hc,he⟩ := expand_exit (U:=U) hx.stays (multi_decrease (C:=C) (T:=T) (v:=v) (z:=z)
    (D:=D) (s:=s) (G:=G)) (fun _ hy => hy.decrease_zero)
    (fun _ ha _ e => neg_pos.mpr (h.descent (h.cap hx) e (matches_of ha)))
  exact ⟨c,hc,he.mono fun _ hy hb => hy (fun _ ha i => hb i _ (joint_pos_iff.mp ha i))⟩

theorem Site.rate (h : G.Site T C D s v z) (hc : G.Critical T C s v)
    (hx : G.Feasible D s v z x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, G.Binds D s v z x y →
      ∀ d : ℝ, 0 ≤ d → (∀ i, G.Floor η s v i → -d ≤ G.change D s v z y i) →
      G.leave D s y ≤ M * d := by
  obtain ⟨c,hc',he⟩ := h.expansion hx
  refine ⟨G.scaleGrad T C s v / c,div_nonneg scaleGrad_nn hc'.le,?_⟩
  filter_upwards [he] with y hy
  intro hb d hd hl
  rw [div_mul_eq_mul_div,le_div_iff₀ hc',mul_comm (G.leave _ _ _)]
  exact (hy hb).trans (h.bound hc hd hl)

theorem Site.forced_rate (h : G.Site T C D s v z) (hc : G.Critical T C s v)
    (hx : G.Cap s η v x) (hs : G.Stays D s (force x i b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, ∀ d : ℝ, 0 ≤ d →
      (∀ j, G.Floor η s v j → -d ≤ G.change D s v z (force y i b) j) →
      G.leave D s (force y i b) ≤ M * (d + G.leave D s y) := by
  obtain ⟨c,m,hc',hm,he⟩ := expand_forced hs (multi_decrease (C:=C) (T:=T) (v:=v) (z:=z)
    (D:=D) (s:=s) (G:=G)) (fun _ hy => hy.decrease_zero)
    (fun _ _ e hj => neg_pos.mpr (h.descent hx e (e.matches hj)))
  refine ⟨(G.scaleGrad T C s v + m)/c,div_nonneg (add_nonneg scaleGrad_nn hm) hc'.le,?_⟩
  filter_upwards [he] with y hy
  intro d hd hl
  rw [div_mul_eq_mul_div,le_div_iff₀ hc',mul_comm (G.leave _ _ _)]
  have hn := mul_nonneg (scaleGrad_nn (G:=G) (T:=T) (C:=C) (s:=s) (v:=v))
    (G.leave_unit D s y).1
  linarith [h.bound hc hd hl,mul_nonneg hm hd]

end SG.Game
