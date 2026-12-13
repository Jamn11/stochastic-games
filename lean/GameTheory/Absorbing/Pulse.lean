import GameTheory.Absorbing.OneStage

/-! The small unilateral move of Lemma 3. This is a permitted approximate
step, not an exact Nash step. In particular the rival error must be charged
to the probability of absorption of the rival action. -/
noncomputable section
open Function Set Finset
namespace SG.Arena

variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

structure Accuracy (d τ : ℝ) : Prop where
  hd : 0 < d
  small : d ≤ 1/8
  ht : 0 < τ
  le : τ ≤ d
  margin : ∀ i, G.rho i < G.m i - d → τ < G.m i - d - G.rho i

def length (τ : ℝ) := G.κ * τ / 2

def line (y : I → ℝ) (i : I) (b : A i) (t : ℝ) (j : I) :=
  (1-t)*y j + t*G.value (G.switch i b) j (y j)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem length_pos {τ : ℝ} (ht : 0 < τ) : 0 < G.length τ :=
  half_pos (mul_pos G.hκ ht)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem length_le {τ : ℝ} (ht : 0 ≤ τ) : G.length τ ≤ τ / 2 :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_left ht G.κ1) (by norm_num)

theorem continuous_line (y : I → ℝ) (i : I) (b : A i) : Continuous (G.line y i b) := by
  apply continuous_pi
  intro j
  unfold line
  fun_prop

@[simp] theorem line_zero (y : I → ℝ) (i : I) (b : A i) : G.line y i b 0 = y := by
  funext j
  simp [line]

theorem pulse_line (y : I → ℝ) (i : I) (b : A i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    G.H (G.pulseX i b t ht) y = G.line y i b t :=
  funext fun _ => G.pulse_value _ _ _ _ _ _

theorem line_own (y : I → ℝ) (i : I) {b : A i} (hb : b ≠ G.c i) (t : ℝ) :
    G.line y i b t i = y i - t*G.p (G.switch i b)*(y i - G.ratio i b) := by
  unfold line
  rw [G.switch_value i hb]
  ring

variable {G} {d τ : ℝ} {y : I → ℝ} {i : I} {b : A i}

theorem line_lower (hd : d ≤ 1/8) (hy : y ∈ G.box d) (i : I) (b : A i)
    {t : ℝ} (ht : 0 ≤ t) (j : I) : y j - t ≤ G.line y i b t j := by
  unfold line
  nlinarith [(G.in_unit hd hy j).2,(G.value_bounds (G.switch i b) j (G.in_unit hd hy j)).1]

variable [Nonempty I]

theorem trigger (h : G.Accuracy d τ) (hy : y ∈ G.box d)
    (hs : G.slack y ≤ τ) :
    ∃ (i : I) (b : A i), b ≠ G.c i ∧ G.ratio i b = G.rho i ∧
      G.slack y = y i - G.rho i ∧ G.m i - d ≤ G.rho i := by
  obtain ⟨j,hj⟩ := G.slack_min y
  obtain ⟨a,ha⟩ := G.rho_max j
  have hl : G.m j - d ≤ y j := hy.1 _
  have hρ : G.m j - d ≤ G.rho j := by
    by_contra! hn
    linarith [h.margin _ hn]
  refine ⟨j,a,?_,ha,hj,hρ⟩
  intro e
  have hh : G.ratio j a = -1 := if_pos e
  linarith [h.small,(G.m_bounds j).1]

theorem line_mem (h : G.Accuracy d τ) (hy : y ∈ G.box d)
    (hs : 0 ≤ G.slack y) (hb : b ≠ G.c i) (hρ : G.ratio i b = G.rho i)
    (hm : G.m i - d ≤ G.rho i) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (htd : t ≤ d) :
    G.line y i b t ∈ G.box d := by
  constructor
  · intro j
    have hl : G.m j - d ≤ y j := hy.1 j
    change G.m j - d ≤ G.line y i b t j
    by_cases e : j = i
    · subst j
      rw [G.line_own _ _ hb,hρ]
      have hpi := G.p_bounds (G.switch i b)
      have hty := mul_le_one₀ ht.2 hpi.1 hpi.2
      nlinarith [G.slack_le y i]
    · rcases lt_or_ge (G.rho j) (G.m j) with hj|hj
      · have hu := G.rival e b hj
        have hv : G.m j - d ≤ G.value (G.switch i b) j (y j) := by
          unfold value at *
          have hp := G.p_bounds (G.switch i b)
          nlinarith [hp.1,hp.2,h.hd]
        unfold line
        nlinarith [ht.1,ht.2]
      · linarith [line_lower h.small hy i b ht.1 j,G.slack_le y j]
  · intro j
    change G.line y i b t j ≤ 1
    unfold line
    have hy1 : y j ≤ 1 := hy.2 _
    nlinarith [ht.1,ht.2,(G.value_bounds (G.switch i b) j (G.in_unit h.small hy j)).2]

theorem pulse_allowed (h : G.Accuracy d τ) (hy : y ∈ G.box d)
    (hs : G.slack y ∈ Icc (0:ℝ) τ) (hb : b ≠ G.c i) (hρ : G.ratio i b = G.rho i)
    (he : G.slack y = y i - G.rho i) (hm : G.m i - d ≤ G.rho i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (htl : t ≤ G.length τ) :
    G.Allowed d τ (G.pulseX i b t ht) y := by
  have htd : t ≤ d := by linarith [G.length_le h.ht.le,h.le,h.hd]
  unfold Allowed
  rw [G.pulse_line]
  refine ⟨line_mem h hy hs.1 hb hρ hm ht htd,?_⟩
  intro j a
  have hnn := (G.p_bounds (G.pulseX i b t ht)).1
  have hnn' := (G.p_bounds (update (G.pulseX i b t ht) j (Law.dirac a))).1
  have hρj : G.rho j ≤ y j := by linarith [hs.1,G.slack_le y j]
  by_cases e : j = i
  · subst j
    rw [show update (G.pulseX i b t ht) i (Law.dirac a) = G.switch i a from
      update_idem _ _ _,G.pulse_p,G.line_own y i hb,hρ,← he]
    have ht0 := mul_nonneg ht.1 (G.p_bounds (G.switch i b)).1
    have hp0 := (G.p_bounds (G.switch i a)).1
    nlinarith [G.switch_cap _ a hρj,mul_le_mul_of_nonneg_left hs.2 ht0,
      mul_nonneg h.ht.le hp0]
  · rw [G.pulse_rival i b t ht e]
    by_cases ea : a = G.c j
    · subst a
      have eq : update (G.switch i b) j (Law.dirac (G.c j)) = G.switch i b := by
        unfold switch
        rw [update_comm (Ne.symm e)]
        rw [show update (point G.c) j (Law.dirac (G.c j)) = point G.c from G.switch_c j]
      rw [eq,G.switch_c,G.value_c]
      exact le_add_of_nonneg_right (mul_nonneg h.ht.le (add_nonneg hnn hnn'))
    · have hp := G.risky_update (G.pulseX i b t ht) j ea
      have h1 := (G.value_bounds (update (G.switch i b) j (Law.dirac a)) j
        (G.in_unit h.small hy j)).2
      have h0 := (G.value_bounds (G.switch i b) j (G.in_unit h.small hy j)).1
      have htκ : t ≤ τ * G.κ := by
        unfold length at htl
        nlinarith [ht.1]
      unfold line
      nlinarith [mul_le_mul_of_nonneg_left (G.switch_cap _ a hρj) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hp h.ht.le, mul_nonneg ht.1 h0,
        mul_le_mul_of_nonneg_left h1 ht.1, mul_nonneg h.ht.le hnn]


/-- The entire path is needed. A cheaper endpoint alone would not show
that it belongs to the same component. -/
theorem pulse_path (h : G.Accuracy d τ) (hy : y ∈ G.box d)
    (hs : G.slack y ∈ Icc (0:ℝ) τ) :
    ∃ z, G.U d τ z ≤ (1 - G.length τ * G.κ) * G.U d τ y ∧ G.slack z ≤ τ ∧
      JoinedIn {w | w ∈ G.box d ∧ G.U d τ w ≤ G.U d τ y ∧
        G.slack y - τ/2 ≤ G.slack w} y z := by
  obtain ⟨i,b,hb,hρ,he,hm⟩ := trigger h hy hs.2
  have hl := G.length_pos h.ht
  have hu := G.length_le h.ht.le
  have hl1 : G.length τ ≤ 1 := by linarith [h.small,h.le]
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) (G.length τ)) :
      G.line y i b t ∈ G.box d ∧
      G.U d τ (G.line y i b t) ≤ (1 - t*G.κ) * G.U d τ y := by
    have h0 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hl1⟩
    have ha := pulse_allowed h hy hs hb hρ he hm h0 ht.2
    rw [← G.pulse_line _ _ _ _ h0]
    refine ⟨ha.1, (drop h.hd.le hy ha).trans ?_⟩
    rw [G.pulse_p]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (G.risky_update _ _ hb) ht.1) _)
      (G.U_nonneg τ h.hd.le y)
  refine ⟨G.line y i b (G.length τ),(hh _ ⟨hl.le,le_rfl⟩).2,?_,?_⟩
  · apply le_trans (G.slack_le _ i)
    rw [G.line_own y i hb,hρ,← he]
    have hn := mul_nonneg (mul_nonneg hl.le (G.p_bounds (G.switch i b)).1) hs.1
    linarith [hs.2]
  · let p := fun t : ℝ => G.line y i b (t*G.length τ)
    have hp : Continuous p :=
      (G.continuous_line _ _ _).comp (continuous_id.mul continuous_const)
    refine ⟨Path.ofLine hp.continuousOn (by simp [p]) (by simp [p]),?_⟩
    intro a
    let t := a.val * G.length τ
    have ht : t ∈ Icc (0:ℝ) (G.length τ) := ⟨mul_nonneg a.property.1 hl.le,
      mul_le_of_le_one_left hl.le a.property.2⟩
    have hm' := hh t ht
    refine ⟨hm'.1,hm'.2.trans ?_,G.le_slack ?_⟩
    · exact mul_le_of_le_one_left (G.U_nonneg τ h.hd.le y)
        (sub_le_self _ (mul_nonneg ht.1 G.hκ.le))
    · intro j
      change G.slack y - τ/2 ≤ G.line y i b t j - G.rho j
      linarith [G.slack_le y j,line_lower h.small hy i b ht.1 j,ht.2]

end SG.Arena
