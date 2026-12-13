import GameTheory.Meeting.Marks

/-! Common prices at a meeting. The count is needed only at the states attaining the largest upper minimum, so all exterior costs only have to lie strictly below that minimum. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

theorem Scene.slack (h : G.Scene T C) (hu : G.Basin T C s a U)
    (hv : v ∈ U) (hl : G.W T C s v < b) :
    ∃ y ∈ U, G.W T C s y < b ∧ ∀ i, G.low s η i < y i := by
  let f := fun r : ℝ => (1-r) • v + r • G.level s
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 v) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  obtain ⟨r,hr,hh,he⟩ := (Eventually.and (Ioc_mem_nhdsGT zero_lt_one : ∀ᶠ r in 𝓝[>] (0:ℝ),
    r ∈ Ioc (0:ℝ) 1) (hf.eventually ((hu.near hv).and
      (hu.cont.continuousAt.eventually (gt_mem_nhds hl))))).exists
  have hm := (hu.sub hv).1
  refine ⟨f r,hh (hu.convex hm (h.obs.inner_level s) (sub_nonneg.mpr hr.2) hr.1.le
    (sub_add_cancel _ _)),he,?_⟩
  intro i
  have hn : G.low s η i < G.level s i := sub_lt_self _ (by linarith [h.obs.pos])
  have ht : G.low s η i ≤ v i := hm.1 i
  simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith [mul_lt_mul_of_pos_left hn hr.1,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hr.2)]

structure Launch (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (U : Set (I → ℝ)) (Y : S → Set (I → ℝ)) (p d : I → ℝ)
    (E : Set S) (v : I → ℝ) (b : ℝ) (z : S → I → ℝ) : Prop
    extends G.Junction T C R P a U Y p d where
  peak : G.Peak T C P.D Y E v b
  prices : G.Prices T η z
  access : G.Access T C R P.D a z
  margin : G.Margin E η z
  cheaper : G.Cheaper T C E b z
  upper : ∀ s ∈ P.D, z s ∈ Y s
  ref : ∀ s ∈ E, z s = v

theorem Junction.launch (h : G.Junction T C R P a U Y p d) (k : G.Peak T C P.D Y E v b) :
    ∃ z, G.Launch T C R P a U Y p d E v b z := by
  have hg := h.gap k
  let M (s) := if s ∈ P.D then Y s else G.basin T C s a (R.r s)
  have hu (s) (hs : s ∈ Tᶜ) : G.Basin T C s a (M s) := by
    by_cases hd : s ∈ P.D
    · rw [show M s = Y s from if_pos hd]; exact (h.sides.meet s hd).right
    rw [show M s = _ from if_neg hd]
    exact h.seed.scene.basin ⟨h.seed.prices.live _ hs,(h.seed.refBound hs).trans_lt (hg.1.trans hg.2)⟩
  have hx (s) (hs : s ∈ Tᶜ) (he : s ∉ E) : ∃ y ∈ M s, G.W T C s y < b := by
    by_cases hd : s ∈ P.D
    · rw [show M s = Y s from if_pos hd]; exact k.smaller s hd he
    rw [show M s = _ from if_neg hd]
    have hh := (h.seed.refBound hs).trans_lt hg.1
    exact ⟨_,well_self ⟨h.seed.prices.live _ hs,hh.trans hg.2⟩,hh⟩
  have hz (s) : ∃ y, (s ∈ T → y = G.level s) ∧ (s ∉ T → y ∈ M s) ∧
      (s ∉ E → ∀ i, G.low s η i < y i) ∧ (s ∉ T → s ∉ E → G.W T C s y < b) ∧
      (s ∈ E → y = v) := by
    by_cases he : s ∈ E
    · exact ⟨v,fun ht => (h.band.web.live (k.sub he) ht).elim,
        fun _ => by rw [show M s = Y s from if_pos (k.sub he)]; exact k.mem _ he,
        fun hn => (hn he).elim,fun _ hn => (hn he).elim,fun _ => rfl⟩
    by_cases ht : s ∈ T
    · exact ⟨G.level s,fun _ => rfl,fun hn => (hn ht).elim,
        fun _ _ => sub_lt_self _ (by linarith [h.seed.scene.obs.pos]),
        fun hn => (hn ht).elim,fun hn => (he hn).elim⟩
    obtain ⟨x,hx',hc⟩ := hx s ht he
    obtain ⟨y,hy,hh,hl⟩ := h.seed.scene.slack (hu _ ht) hx' hc
    exact ⟨y,fun hn => (ht hn).elim,fun _ => hy,fun _ => hl,fun _ _ => hh,fun hn => (he hn).elim⟩
  choose z hf hm hl hw hr using hz
  refine ⟨z,h,k,⟨hf,fun _ ht => ((hu _ ht).sub (hm _ ht)).1⟩,?_,hl,hw,?_,hr⟩
  · intro s ht hd
    simpa only [M,if_neg hd] using hm _ ht
  intro s hs
  simpa only [M,if_pos hs] using hm _ (h.band.web.live hs)

end Game
end SG
