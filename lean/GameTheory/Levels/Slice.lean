import GameTheory.Levels.Chord

/-! Separation by a controller coordinate. Only the lower bound on
the side with larger coordinate and one point on the other side are
needed to choose the corresponding price list. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} [Fintype I] {U : Set (I → ℝ)} {p d : I → ℝ} {i : I}

omit [Fintype I] in
theorem RayIn.less (h : RayIn U p d) (hi : d i < 0) : ∃ x ∈ U, x i < p i := by
  obtain ⟨r,hr,hr'⟩ := (h.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  exact ⟨_,hr,add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hr' hi)⟩

omit [Fintype I] in
theorem RayIn.greater (h : RayIn U p d) (hi : 0 < d i) : ∃ x ∈ U, p i < x i := by
  obtain ⟨r,hr,hr'⟩ := (h.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  exact ⟨_,hr,lt_add_of_pos_right _ (mul_pos hr' hi)⟩

omit [Fintype I] in
theorem above_slice (h : IsPreconnected U) (hr : RayIn U p d) (hd : 0 < d i)
    (hn : ∀ x ∈ U, x i ≠ p i) : ∀ x ∈ closure U, p i ≤ x i := by
  obtain ⟨y,hy,hy'⟩ := hr.greater hd
  have hh : U ⊆ {x | p i ≤ x i} := by
    intro x hx
    change p i ≤ x i
    by_contra! he
    obtain ⟨z,hz,hz'⟩ := h.intermediate_value hx hy (continuous_apply i).continuousOn
      (show p i ∈ Icc (x i) (y i) from ⟨he.le,hy'.le⟩)
    exact hn z hz hz'
  exact fun _ hx => closure_minimal hh (isClosed_le continuous_const (continuous_apply i)) hx

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {L : Labels S A} {X : Reps S A}
  {η a : ℝ} {C : Smoothing I η} {y : I → ℝ} {B : Set (Joint A)}

structure Capped (G : Game S A) (T D : Set S) (L : Labels S A) (X : Reps S A)
    (η : ℝ) (p : I → ℝ) : Prop where
  box : G.InAll D η p
  cap : ∀ s B, G.Uses T D L s B → G.Cap s η p (X s B)

theorem Capped.segment (hp : G.Capped T D L X η p) (hy : G.Capped T D L X η y)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : G.Capped T D L X η (p+r • (y-p)) := by
  constructor
  · intro s hs
    have he : p + r • (y-p) = (1-r) • p + r • y := by
      rw [sub_smul,one_smul,smul_sub]; abel
    rw [he]
    exact convex_Icc _ _ (hp.box s hs) (hy.box s hs) (sub_nonneg.mpr hr.2) hr.1
      (sub_add_cancel _ _)
  intro s B hb i b
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  have h₁ := hp.cap s B hb i b
  have h₂ := hy.cap s B hb i b
  linarith [mul_le_mul_of_nonneg_left h₂ hr.1,mul_le_mul_of_nonneg_left h₁
    (sub_nonneg.mpr hr.2)]

variable [∀ i, Nonempty (A i)]

theorem Web.slice (h : G.Web T D L X) (H : G.Obstruction T η)
    (hb : G.Uses T D L s B) (hx : ¬G.Alone D s (X s B) i)
    (hp : G.Capped T D L X η p) (hy : G.Capped T D L X η y)
    (hc : G.Critical T C s p) (he : y i = p i) (hn : y ≠ p) :
    G.W T C s p < G.W T C s y := by
  have hd := Constrained.derivative hc (hp.box s hb.1) (toward (hy.box s hb.1))
  have hh : ∀ r ∈ Ioo (0:ℝ) 1, ¬Ceiling (G.W T C s) (p+r • (y-p)) (y-p) := by
    intro r hr hl
    have hk := hp.segment hy (Ioo_subset_Icc_self hr)
    have hu : G.UpperLine T C D s (p+r • (y-p)) (y-p) :=
      ⟨H,h.live,hb.1,hk.box,h.agrees H C hk.box hk.cap,sub_ne_zero.mpr hn,hl⟩
    exact hx (hu.alone (h.stays _ _ hb) (hk.cap _ _ hb) (sub_eq_zero.mpr he))
  simpa only [add_sub_cancel] using chord_rise (H.regular C s) hd hh

theorem Web.above (h : G.Web T D L X) (H : G.Obstruction T η)
    (hb : G.Uses T D L s B) (hx : ¬G.Alone D s (X s B) i)
    (hu : G.Basin T C s a U) (he : G.W T C s p = a)
    (hk : ∀ y ∈ closure U, G.Capped T D L X η y) (hc : G.Critical T C s p)
    (hr : RayIn U p d) (hd : 0 < d i) : ∀ y ∈ closure U, p i ≤ y i := by
  apply above_slice hu.conn hr hd
  intro y hy hh
  have hl := (hu.sub hy).2.trans_eq he.symm
  exact hl.not_le (h.slice H hb hx (hk _ hr.limit) (hk _ (subset_closure hy)) hc hh
    (fun e => hl.ne (congrArg (G.W T C s) e))).le

end Game
end SG
