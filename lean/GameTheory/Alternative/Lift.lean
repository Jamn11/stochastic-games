import GameTheory.Alternative.Calls

/-! Implement a call by a genuine finite public plan. A continuation
may have a different credit z from the credit y used to obtain the
call. The deviation estimate charges this change in proportion to the
probability of not reaching the continuation. -/
noncomputable section
open Function Set
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  {T : Set S} {s t : S} {y z : I → ℝ} {p : Law S} {δ e τ ξ D : ℝ} {E : I → ℝ}

theorem Call.lift (h : G.Call T s t y p) (hb : G.Normal) (ht : G.AbsorbingOn T)
    (he : 0 ≤ e) (hy : ∀ i, G.level t i ≤ y i + e)
    (hz : ∀ i, |z i - y i| ≤ τ) {Q : Plan S A} (hQ : Q.Covers G t T z D E)
    (hE : ∀ i, e + τ ≤ E i) (hξ : 0 < ξ) :
    ∃ R : Plan S A, R.Covers G s T (G.output p t z) (p.val t*D+ξ)
      (fun i => E i + (1-p.val t)*τ + ξ) := by
  let H := G.closeAt t y
  let F := Q.mean G t (failAt T)
  let Z := Q.credit G t G.level
  let f : Option I → S → ℝ
    | none,u => if u = t then F else failAt T u
    | some i,u => G.price t Z u i
  obtain ⟨P,hP,hdev⟩ := h.2.2.approx f hξ
  let R := P.reopen {t} (fun _ => Q) s
  have hF : R.mean G s (failAt T) = P.mean H s (f none) := by
    unfold R H closeAt
    rw [Plan.reopen_mean _ _ _ _ (fun _ => y)]
    simp only [f,mem_singleton_iff,F]
    congr 1
    funext u
    split
    next hu => rw [hu]
    next => rfl
  have hcredit (i) : R.credit G s G.level i = P.mean H s (f (some i)) := by
    unfold R H closeAt Plan.credit
    rw [Plan.reopen_mean _ _ _ _ (fun _ => y)]
    congr 1
    funext u
    simp only [f,price,mem_singleton_iff,Z,Plan.credit]
    split
    next hu => rw [hu]; rfl
    next => rfl
  have hp : p.avg (f none) = p.val t * F := by
    have heq : p.avg (f none) = p.avg (fun u => if u = t then F else 0) := by
      apply Law.cong
      intro u hu
      by_cases he' : u = t
      · simp [he',f]
      have hu' := (h.2.2.1 u hu).resolve_right (by simpa using he')
      simp [f,he',failAt,hu']
    rw [heq]
    simp [Law.avg]
  refine ⟨R,?_,fun i => ?_,fun i π => ?_⟩
  · rw [hF]
    have hl := (abs_le.mp (hP none)).2
    rw [hp] at hl
    have hle : F ≤ D := hQ.1
    linarith [mul_le_mul_of_nonneg_left hle (p.nn t)]
  · rw [hcredit]
    have hc : |P.mean H s (f (some i)) - G.output p t Z i| ≤ ξ := hP (some i)
    have hle : |Z i - z i| ≤ D := hQ.2.1 i
    have hz' : |G.output p t Z i - G.output p t z i| ≤ p.val t * D := by
      rw [output_add G p t z Z i,add_sub_cancel_left,abs_mul,abs_of_nonneg (p.nn t)]
      exact mul_le_mul_of_nonneg_left hle (p.nn t)
    exact (abs_sub_le _ (G.output p t Z i) _).trans (by linarith)
  · let d := z i - y i
    let g := fun u => H.level u i + (d+E i)
    have hin (u) (hu : u ∈ ({t} : Set S)) (ρ : Reply S A i) :
        Q.response G u i ρ (fun v => G.level v i) ≤ g u := by
      rw [mem_singleton_iff.mp hu]
      unfold g H
      rw [close_value hb t h.2.1]
      unfold d
      linarith [hQ.2.2 i ρ]
    have hout (u) (_ : u ∉ ({t} : Set S)) : G.level u i ≤ g u := by
      have hle : G.level u i ≤ H.level u i + e := level_close hb h.2.1 he hy u i
      unfold g d
      linarith [hE i,(abs_le.mp (hz i)).1]
    have hr : R.response G s i π (fun v => G.level v i) ≤ P.response H s i π g :=
      P.reopen_bound G s {t} (fun _ => y) (fun _ => Q) i π hin hout
    have heq : P.response H s i π g = P.response H s i π (fun v => H.level v i) + (d+E i) := by
      unfold g
      rw [Plan.response_mean,Plan.mean_add,Plan.mean_const,← Plan.response_mean]
    have hl : P.response H s i π (fun v => H.level v i) ≤ G.output p t y i + ξ := by
      rw [← h.identity hb ht]
      exact hdev i π
    have hn := mul_le_mul_of_nonneg_left (abs_le.mp (hz i)).2 (sub_nonneg.mpr (p.le_one t))
    rw [heq] at hr
    rw [output_add G p t y z]
    unfold d at hr
    dsimp only
    linarith

/-- A sufficiently good plan at just one live state suffices at each
accuracy. The state may vary with the accuracy. -/
theorem Cuts.propagate (cut : G.Cuts T δ) (hδ : 0 < δ) (hb : G.Normal) (ht : G.AbsorbingOn T)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t ∉ T, ∃ P : Plan S A, P.mean G t (failAt T) ≤ ε ∧
      ∀ i (π : Reply S A i), P.response G t i π (fun u => G.level u i) ≤
        P.credit G t G.level i + ε) :
    G.Exits T G.level := by
  intro s ε hε
  let e := min δ (ε/4)
  have he : 0 < e := lt_min hδ (by linarith)
  have hsmall : e ≤ ε/4 := min_le_right _ _
  obtain ⟨t,ht',Q,hF,hq⟩ := h e he
  let y := Q.credit G t G.level
  have hy := Q.credit_range G t (level_within hb)
  have h₁ (i) : G.level t i ≤ y i + e := Q.credit_ge G t (lower_level hb) hq i
  obtain ⟨p,hp⟩ := cut.call ht' hy (fun i => (h₁ i).trans
    (add_le_add le_rfl (min_le_left _ _))) s
  have hQ : Q.Covers G t T y e (fun _ => e) := ⟨hF,fun i => by simp [y,he.le],hq⟩
  obtain ⟨R,hR,hc,hd⟩ := hp.lift hb ht he.le h₁ (τ := 0) (z := y)
    (fun i => by change |y i - y i| ≤ (0:ℝ); simp) hQ (fun _ => by simp) he
  have hle := mul_le_of_le_one_left he.le (p.le_one t)
  refine ⟨R,hR.trans (by linarith),fun i π => ?_⟩
  simp only [mul_zero,add_zero] at hd
  linarith [(abs_le.mp (hc i)).1,hd i π]

end SG.Game
