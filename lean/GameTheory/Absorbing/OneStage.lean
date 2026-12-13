import GameTheory.Absorbing.Cost

/-! Lemma 2 and the uniform isolation estimate in Section 4. -/
noncomputable section
open Function Set Finset
namespace SG.Arena

variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

def score (y : I → ℝ) (x : Profile A) : Score A :=
  fun i b => G.value (update x i (Law.dirac b)) i (y i)

def response (y : I → ℝ) (x : Profile A) : Profile A := adjust x (G.score y x)

theorem mean_score (y : I → ℝ) (x : Profile A) (i : I) :
    (x i).avg (G.score y x i) = G.H x y i := by
  simpa only [score,H,update_eq_self] using
    (G.value_linear x i i (y i) (x i)).symm

theorem response_eq (y : I → ℝ) (x : Profile A) :
    G.response y x = x ↔ ∀ i (b : A i), G.score y x i b ≤ G.H x y i := by
  rw [response,adjust_fixed]
  simp only [G.mean_score]

theorem continuous_score (i : I) (b : A i) :
    Continuous (fun w : (I → ℝ) × Profile A => G.score w.1 w.2 i b) :=
  G.continuous_value i (continuous_snd.update i continuous_const)
    ((continuous_apply i).comp continuous_fst)

theorem continuous_response :
    Continuous (fun w : (I → ℝ) × Profile A => G.response w.1 w.2) :=
  continuous_adjust continuous_snd (G.continuous_score)

variable {G} {y : I → ℝ} {x : Profile A} {d τ : ℝ}

theorem fixed_allowed (hd : 0 ≤ d) (hd' : d ≤ 1/8) (hτ : 0 ≤ τ)
    (hy : y ∈ G.box d) (hx : G.response y x = x) : G.Allowed d τ x y := by
  have br := (G.response_eq _ _).mp hx
  constructor
  · constructor
    · intro i
      obtain ⟨b,hb⟩ := G.compare i x
      apply le_trans _ (br i b)
      let z := update x i (Law.dirac b)
      have h : G.m i ≤ G.g z i + (1-G.p z)*G.m i := hb
      have hl : G.m i - d ≤ y i := hy.1 i
      change G.m i - d ≤ G.g z i + (1-G.p z)*y i
      nlinarith [(G.p_bounds z).1,(G.p_bounds z).2]
    · intro i
      exact (G.value_bounds x i (G.in_unit hd' hy i)).2
  · intro i b
    exact (br i b).trans (le_add_of_nonneg_right
      (mul_nonneg hτ (add_nonneg (G.p_bounds _).1 (G.p_bounds _).1)))

variable [Nonempty I]

theorem fixed_safe (hd' : d ≤ 1/8) (hy : y ∈ G.box d) (hx : G.response y x = x)
    (hp : G.p x = 0) : G.H x y = y ∧ 0 ≤ G.slack y := by
  have he := (G.p_zero_iff _).mp hp
  subst x
  have hH : G.H (point G.c) y = y := funext fun i => G.value_c i (y i)
  refine ⟨hH, G.le_slack ?_⟩
  intro i
  obtain ⟨b,hb⟩ := G.rho_max i
  by_cases e : b = G.c i
  · subst b
    have he : G.ratio i (G.c i) = -1 := if_pos rfl
    linarith [(G.in_unit hd' hy i).1]
  have h := (G.response_eq _ _).mp hx i b
  rw [hH] at h
  change G.value (G.switch i b) i (y i) ≤ y i at h
  rw [G.switch_value i e,hb] at h
  have hp' : 0 < G.p (G.switch i b) := G.hκ.trans_le (G.risky_update _ _ e)
  nlinarith

variable (G)

/-- Strict advantage over every action other than the safe one. -/
def StrictAt (y : I → ℝ) (x : Profile A) : Prop :=
  ∀ i (b : A i), b ≠ G.c i → G.score y x i b < G.H x y i

omit [Nonempty I] in
theorem strict_open : IsOpen {w : (I → ℝ) × Profile A | G.StrictAt w.1 w.2} := by
  simp only [StrictAt,Set.setOf_forall]
  refine isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun b =>
    isOpen_iInter_of_finite (fun _ => ?_)))
  exact isOpen_lt (G.continuous_score i b) ((continuous_apply i).comp G.continuous_H)

omit [Nonempty I] in
theorem strict_fixed (hx : G.response y x = x) (h : G.StrictAt y x) : x = point G.c := by
  funext i
  apply Law.eq_dirac_of_support
  intro b hb
  have hb' : G.score y x i b = (x i).avg (G.score y x i) := by
    apply Law.on_support _ _ hb
    rw [G.mean_score]
    exact (G.response_eq _ _).mp hx i
  rw [G.mean_score] at hb'
  by_contra hn
  exact (h i b hn).ne hb'

theorem strict_point (hy : 0 < G.slack y) : G.StrictAt y (point G.c) := by
  intro i b hb
  have h : G.rho i < y i := by linarith [G.slack_le y i]
  change G.value (G.switch i b) i (y i) < G.value (point G.c) i (y i)
  rw [G.value_c]
  exact G.switch_strict i hb h

theorem isolation (d : ℝ) (hτ : 0 < τ) :
    ∃ υ : ℝ, 0 < υ ∧ ∀ y ∈ G.box d, τ/2 ≤ G.slack y → ∀ x : Profile A,
      G.response y x = x → G.p x ≠ 0 → υ ≤ G.p x := by
  let K := (G.box d ×ˢ (Set.univ : Set (Profile A))) ∩
    {w | τ/2 ≤ G.slack w.1} ∩ {w | G.StrictAt w.1 w.2}ᶜ
  have hK : IsCompact K := by
    apply IsCompact.inter_right _ G.strict_open.isClosed_compl
    exact (isCompact_Icc.prod isCompact_univ).inter_right
      (isClosed_le continuous_const (G.continuous_slack.comp continuous_fst))
  have pos (w : (I → ℝ) × Profile A) (hw : w ∈ K) : 0 < G.p w.2 := by
    apply lt_of_le_of_ne (G.p_bounds _).1
    intro he
    apply hw.2
    change G.StrictAt w.1 w.2
    rw [(G.p_zero_iff _).mp he.symm]
    exact G.strict_point ((half_pos hτ).trans_le hw.1.2)
  have low : ∃ v : ℝ, 0 < v ∧ ∀ w ∈ K, v ≤ G.p w.2 := by
    by_cases h : K.Nonempty
    · obtain ⟨w,hw,hm⟩ := hK.exists_isMinOn h (G.continuous_p.comp continuous_snd).continuousOn
      exact ⟨_, pos w hw, fun _ h' => hm h'⟩
    · exact ⟨1,zero_lt_one,fun w hw => (h ⟨w,hw⟩).elim⟩
  obtain ⟨v,hv,hl⟩ := low
  refine ⟨v,hv,fun y hy hs x hx hne => hl (y,x) ⟨⟨⟨hy,mem_univ _⟩,hs⟩,?_⟩⟩
  exact fun h => hne ((G.p_zero_iff _).mpr (G.strict_fixed hx h))

end SG.Arena
