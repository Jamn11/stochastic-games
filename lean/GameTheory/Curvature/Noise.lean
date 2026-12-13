import GameTheory.Graph.End

/-! A consequence of the curvature inequality suited to both local
maxima and strict convexity. A local upper affine support on a line
forces every admissible centered perturbation on that line to vanish. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S B : Type} [Fintype I] [Fintype B] {v y : I → ℝ}

def Ceiling (f : (I → ℝ) → ℝ) (y v : I → ℝ) :=
  ∃ c : ℝ, ∀ᶠ t : ℝ in 𝓝 0, f (y + t • v) ≤ f y + c*t

def vary (y v : I → ℝ) (Z : B → ℝ) (r : ℝ) (b : B) := y + (r * Z b) • v

omit [Fintype I] [Fintype B] in
theorem vary_limit (y v : I → ℝ) (Z : B → ℝ) (b : B) :
    Tendsto (fun r => vary y v Z r b) (𝓝 0) (𝓝 y) := by
  have hc : Continuous (fun r => vary y v Z r b) := by unfold vary; fun_prop
  simpa only [ContinuousAt,vary,zero_mul,zero_smul,add_zero] using hc.continuousAt (x:=0)

omit [Fintype I] in
theorem vary_mean {Z : B → ℝ} {p : Law B} (hz : p.avg Z = 0)
    (y v : I → ℝ) (r : ℝ) : Moment.Mean p (vary y v Z r) y := by
  intro i
  simp only [vary,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Law.add,Law.const,
    Law.mul_right,Law.mul,hz,mul_zero,zero_mul,add_zero]

def Law.Deterministic (p : Law B) := ∀ a, 0 < p.val a → ∀ b, 0 < p.val b → a = b

theorem Law.deterministic_of_center {p : Law B}
    (h : ∀ Z : B → ℝ, p.avg Z = 0 → ∀ a, 0 < p.val a → Z a = 0) : p.Deterministic := by
  intro a ha b hb
  by_contra hn
  let f := fun u => if u = a then (1:ℝ) else 0
  have hh := h (fun u => f u - p.avg f) (by rw [Law.sub,Law.const,sub_self])
  have he := (sub_eq_zero.mp (hh a ha)).trans (sub_eq_zero.mp (hh b hb)).symm
  simp [f,Ne.symm hn] at he

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I] [Fintype S]
  {G : Game S A} {T D E : Set S} {η : ℝ} {s : S} {C : Smoothing I η}
  {p : Law B} {u : B → S} {Z : B → ℝ}

theorem Agrees.noise (h : G.Agrees T C D y) (hs : s ∈ D) (hd : D ⊆ Tᶜ)
    (hu : ∀ a, 0 < p.val a → u a ∈ D) (hz : p.avg Z = 0)
    (hv : v ≠ 0) (hc : Ceiling (G.W T C s) y v)
    (ht : ∀ᶠ r in 𝓝 0, G.Transfer T C s y p u (vary y v Z r)) :
    ∀ a, 0 < p.val a → Z a = 0 := by
  obtain ⟨c,hc⟩ := hc
  let w := G.W T C s y
  have h₁ : ∀ᶠ r : ℝ in 𝓝 0, ∀ a, 0 < p.val a →
      G.charge T C (u a) (vary y v Z r a) ≤ w + c * (r * Z a) := by
    apply eventually_all.mpr
    intro a
    by_cases ha : 0 < p.val a
    · have hr : Tendsto (fun r : ℝ => r * Z a) (𝓝 0) (𝓝 0) := by
        simpa only [ContinuousAt,id_eq,zero_mul] using (continuous_id.mul (continuous_const (y:=Z a))).continuousAt (x:=0)
      filter_upwards [(vary_limit y v Z a).eventually (h _ (hu a ha) _ hs),
        hr.eventually hc] with r he hh
      intro _
      rw [charge,if_neg (hd (hu a ha)),he]
      exact hh
    exact Eventually.of_forall fun _ hf => (ha hf).elim
  obtain ⟨r,⟨hh,hr⟩,hr'⟩ := ((ht.and h₁).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  let z := vary y v Z r
  let f := fun a => G.charge T C (u a) (z a) - C.β/2 * Moment.sq (z a - y) - c * (r * Z a)
  have hl : w ≤ p.avg f := by
    unfold f
    rw [Law.sub,Law.mul,Law.mul,hz,mul_zero,mul_zero,sub_zero]
    exact hh
  have he (a) (ha : 0 < p.val a) : f a ≤ w := by
    exact sub_le_iff_le_add.mpr ((sub_le_self _
      (mul_nonneg (half_pos C.pos).le (Moment.sq_nn _))).trans (hr a ha))
  intro a ha
  have hf := Law.eq_upper he hl ha
  unfold f at hf
  have hb : G.charge T C (u a) (z a) ≤ w + c * (r * Z a) := hr a ha
  have heq : z a = y := Moment.sq_zero (le_of_mul_le_mul_left (by linarith) (half_pos C.pos))
  have heq' : (r * Z a) • v = 0 := add_left_cancel (heq.trans (add_zero y).symm)
  exact (mul_eq_zero.mp ((smul_eq_zero.mp heq').resolve_right hv)).resolve_left
    (ne_of_gt (show 0 < r from hr'))

variable [∀ i, Nonempty (A i)]
theorem Mark.deterministic {q : Law S} (m : G.Mark T E q) (H : G.Obstruction T η)
    (hs : s ∈ E) (hb : E ⊆ D) (hd : D ⊆ Tᶜ) (hq : q.On D)
    (hy : G.InAll D η y) (h : G.Agrees T C D y) (hv : v ≠ 0)
    (hc : Ceiling (G.W T C s) y v) : q.Deterministic := by
  apply Law.deterministic_of_center
  intro Z hz
  refine h.noise (u:=id) (hb hs) hd hq hz hv hc ?_
  have hn : ∀ᶠ r in 𝓝 0, ∀ t, vary y v Z r t ∈ Metric.ball y (η/4) :=
    eventually_all.mpr fun t => (vary_limit y v Z t).eventually
      (Metric.ball_mem_nhds _ (by linarith [H.pos]))
  filter_upwards [hn] with r hr
  exact (m.near H C hs hb hd hq hy).self_of_nhds _ (funext (vary_mean hz y v r))
    (fun t _ => (Metric.mem_ball.mp (hr t)).le)

end Game
end SG
