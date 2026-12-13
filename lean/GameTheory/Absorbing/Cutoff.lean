import GameTheory.Absorbing.Realization
import GameTheory.Absorbing.Zero

/-!
Stopping at the first small prescribed survival probability.
R is the prescribed probability of reaching this node divided by the
initial threshold. The elementary estimate on the cumulative error is
weaker than the logarithmic estimate in the manuscript, so τ is chosen
at most d².
-/
noncomputable section
open Set
namespace SG.Arena

private theorem account {R c d τ p q : ℝ} (hR : 1 ≤ R) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (ht : 0 ≤ τ) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    τ * (p + q) + (1-q)*(c*R + 2*d + τ*(R*(1-p)+1)) ≤
      c*R + 2*d + τ*(R+1) := by
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hn : 0 ≤ c*R + 2*d + τ*(R*(1-p)) :=
    add_nonneg (by positivity) (mul_nonneg ht (mul_nonneg hr (sub_nonneg.mpr hp.2)))
  have h1 := mul_nonneg hq.1 hn
  have h2 := mul_nonneg (mul_nonneg ht hp.1) (sub_nonneg.mpr hR)
  linarith

variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [Nonempty I] {G : Arena B A}
  {d τ R c : ℝ} {v : I → ℝ}

theorem Plan.cutoff (hp : G.Plan d τ v c) (h : G.Accuracy d τ) (hR : 1 ≤ R)
    (hc : c*R < 1) :
    ∃ F, F*R ≤ 1 ∧ G.Implements d v F (c*R+1/R) (c*R+2*d+τ*(R+1)) := by
  induction hp generalizing R with
  | leaf => linarith
  | @gap v y c hv tail ih =>
    have hdist := mul_le_mul_of_nonneg_left hR (dist_nonneg (x := v) (y := y))
    have hc' : c*R < 1 := by linarith [dist_nonneg (x := v) (y := y)]
    obtain ⟨F,hF,him⟩ := ih hR hc'
    exact ⟨F,hF,him.change (by linarith) (by linarith)⟩
  | @stage x y c ha tail ih =>
    let s := 1 - G.p x
    have hs : 0 ≤ s := sub_nonneg.mpr (G.p_bounds x).2
    have hs' : s ≤ 1 := sub_le_self _ (G.p_bounds x).1
    have hR' : 0 < R := zero_lt_one.trans_le hR
    have hcost : 0 ≤ s*c*R := mul_nonneg (mul_nonneg hs tail.nonneg) hR'.le
    have hdev : 0 ≤ s*c*R+2*d+τ*(R+1) :=
      add_nonneg (add_nonneg hcost (by linarith [h.hd])) (mul_nonneg h.ht.le (by linarith))
    have budget (i) (b : A i) :=
      account hR (mul_nonneg hs tail.nonneg) h.hd.le h.ht.le (G.p_bounds x)
        (G.p_bounds (Function.update x i (Law.dirac b)))
    by_cases ht : R*s ≤ 1
    · have hf := failure h.hd h.small tail.mem
      have he (i) (b : A i) :
          τ*(G.p x + G.p (Function.update x i (Law.dirac b))) +
            (1-G.p (Function.update x i (Law.dirac b)))*(2*d) ≤ s*c*R+2*d+τ*(R+1) := by
        apply le_trans _ (budget i b)
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (G.p_bounds _).2)
        have h0 := mul_nonneg h.ht.le (show 0 ≤ R*s+1 from
          add_nonneg (mul_nonneg hR'.le hs) zero_le_one)
        change 2*d ≤ s*c*R+2*d+τ*(R*s+1)
        linarith
      have hstep := hf.step h.hd h.small ha hdev he
      have hcoef : s ≤ 1/R := (le_div_iff₀ hR').mpr (by linarith)
      refine ⟨_,?_,hstep.weaken ?_ le_rfl⟩
      · change s*1*R ≤ 1
        linarith
      · change s*1 ≤ s*c*R+1/R
        rw [mul_one]
        exact hcoef.trans (le_add_of_nonneg_left hcost)
    · have hR2 := le_of_not_ge ht
      have hcost' : c*(R*s) < 1 := by
        change s*c*R < 1 at hc
        linarith
      obtain ⟨F,hF,hi⟩ := ih hR2 hcost'
      have he (i) (b : A i) :
          τ*(G.p x + G.p (Function.update x i (Law.dirac b))) +
            (1-G.p (Function.update x i (Law.dirac b)))*(c*(R*s)+2*d+τ*(R*s+1)) ≤
              s*c*R+2*d+τ*(R+1) := by
        rw [show c*(R*s) = s*c*R by ring]
        exact budget i b
      have hstep := hi.step h.hd h.small ha hdev he
      have hs0 : s ≠ 0 := by intro e; rw [e,mul_zero] at hR2; linarith
      have ht' : s*(1/(R*s)) = 1/R := by field_simp; ring
      refine ⟨_,?_,hstep.weaken ?_ le_rfl⟩
      · change s*F*R ≤ 1
        linarith
      · change s*(c*(R*s)+1/(R*s)) ≤ s*c*R+1/R
        rw [mul_add,ht']
        rw [show c*(R*s) = s*c*R by ring]
        exact add_le_add (mul_le_of_le_one_left hcost hs') le_rfl

/-- Start the post-plan weights at a common e. Take d=e², initially R=1/d,
and choose a plan of cost less than d². -/
theorem implement {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hd : d = e*e)
    (h : G.Accuracy d τ) (hτ : τ ≤ d*d)
    (hp : G.Plan d τ v c) (hc : c < d*d) :
    ∃ (σ : Behavior (Option B) A) (D : ℝ), 0 ≤ D ∧
      G.game.Bounds σ none v ((Fintype.card I + 7:ℝ)*e) D := by
  have hd0 := h.hd
  have hd1 : d ≤ 1 := by linarith [h.small]
  have hR : 1 ≤ 1/d := (le_div_iff₀ hd0).mpr (by linarith)
  have hcost : c*(1/d) < d := by
    rw [← mul_div_assoc,mul_one]
    exact (div_lt_iff₀ hd0).mpr hc
  obtain ⟨F,hF,hi⟩ := hp.cutoff h hR (hcost.trans_le hd1)
  have hFd : F ≤ d := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hd0,one_mul] at hF
    exact hF
  obtain ⟨D,hD,hplay⟩ := hi.play
  obtain ⟨σ,hσ⟩ := hplay (fun _ => e) (fun _ => he)
  refine ⟨σ,D,hD,?_⟩
  have hd' : d ≤ e := by nlinarith
  have h1 : 1/(1/d) = d := by simp
  have ht : τ*(1/d + 1) ≤ 2*d := by
    have ht' : τ/d ≤ d := (div_le_iff₀ hd0).mpr hτ
    rw [mul_add,← mul_div_assoc]
    simp only [mul_one]
    linarith [h.le]
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) he.le
  intro k i
  have hbudget : Identify.budget d F (fun _ => e) i ≤ (Fintype.card I + 2:ℝ)*e := by
    rw [hd]
    exact Identify.initial he (hFd.trans_eq hd) i
  obtain ⟨hl,hu,hdev⟩ := hσ k i
  have hk := Nat.cast_nonneg (α := ℝ) k
  refine ⟨le_trans ?_ hl,hu.trans ?_,fun π => (hdev π).trans ?_⟩
  · exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl

end SG.Arena
