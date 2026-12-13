import GameTheory.Absorbing.Stationary
import GameTheory.Absorbing.Cost
import GameTheory.Identification

/-! Implementation. We propagate total reward inequalities through an
actual prefix, with monitor weights chosen before the current draw. -/
noncomputable section
open Function Set Finset
open SG.Identify
namespace SG.Arena
variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

/-- F is an upper bound on honest failure, h and e are the two errors.
The same horizon-independent additive constant works at all positive
initial weights. No player receives access to anyone's random seed. -/
structure Implements (d : ℝ) (v : I → ℝ) (F h e : ℝ) : Prop where
  prob : 0 ≤ F
  honest : 0 ≤ h
  error : 0 ≤ e
  play : ∃ D : ℝ, 0 ≤ D ∧ ∀ w : I → ℝ, (∀ i, 0 < w i) →
    ∃ σ : Behavior (Option B) A, ∀ (k : ℕ) (i : I),
      k*(v i-h)-D ≤ G.game.total k none σ i ∧
      G.game.total k none σ i ≤ k*(v i+h)+D ∧
      ∀ π : Reply (Option B) A i, G.game.total k none (deviate σ i π) i ≤
        k*(v i+e+budget d F w i)+D

variable {G} {d τ F h e h' e' : ℝ} {v y : I → ℝ} {x : Profile A}

theorem Implements.change (H : G.Implements d y F h e)
    (hh : dist v y + h ≤ h') (he : dist v y + e ≤ e') :
    G.Implements d v F h' e' := by
  obtain ⟨D,hD,hplay⟩ := H.play
  refine ⟨H.prob,(add_nonneg dist_nonneg H.honest).trans hh,
    (add_nonneg dist_nonneg H.error).trans he,D,hD,?_⟩
  intro w hw
  obtain ⟨σ,hσ⟩ := hplay w hw
  refine ⟨σ,fun k i => ?_⟩
  obtain ⟨hl,hu,hd⟩ := hσ k i
  obtain ⟨ha,hb⟩ := abs_le.mp (coordinate_dist v y i)
  have hk := Nat.cast_nonneg (α := ℝ) k
  refine ⟨le_trans ?_ hl, hu.trans ?_, fun π => (hd π).trans ?_⟩
  · exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk) le_rfl

theorem Implements.weaken (H : G.Implements d y F h e) (hh : h ≤ h') (he : e ≤ e') :
    G.Implements d y F h' e' :=
  H.change (by simpa using hh) (by simpa using he)

/-- At failure choose the player of largest weight and switch to that
player's stationary punishment. The other players have budget at least one. -/
theorem failure [Nonempty I] (hd : 0 < d) (hd' : d ≤ 1/8) (hy : y ∈ G.box d) :
    G.Implements d y 1 1 (2*d) := by
  choose p D hD hp using fun i => G.punish i hd
  obtain ⟨M,hM,hM'⟩ := finite_bound D
  refine ⟨zero_le_one,zero_le_one,by positivity,M,hM,?_⟩
  intro w hw
  obtain ⟨j,_,hj⟩ := univ.exists_max_image w univ_nonempty
  refine ⟨constBehavior (p j),fun k i => ?_⟩
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hyi := G.in_unit hd' hy i
  have hn := G.game.total_range G.reward_bounds k none (constBehavior (p j)) i
  refine ⟨le_trans ?_ hn.1,hn.2.trans ?_,?_⟩
  · nlinarith [hyi.2]
  · nlinarith [hyi.1]
  intro π
  by_cases he : j = i
  · subst j
    have hl : G.m i - d ≤ y i := hy.1 _
    have h0 := Identify.nonneg hd.le zero_le_one hw i
    exact (hp i k π).trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk) (hM' i))
  · have hb := wrong hd hw he (hj i (mem_univ _))
    apply (G.game.total_range G.reward_bounds k none _ i).2.trans
    nlinarith [hyi.1]

/-- Propagation through a prescribed stage, before the stopping rule is chosen. -/
theorem Implements.step (H : G.Implements d y F h e) (hd : 0 < d)
    (hd' : d ≤ 1/8) (ha : G.Allowed d τ x y)
    (he' : 0 ≤ e')
    (he : ∀ i (b : A i), let z := update x i (Law.dirac b)
                         τ * (G.p x + G.p z) + (1-G.p z) * e ≤ e') :
    G.Implements d (G.H x y) ((1-G.p x)*F) ((1-G.p x)*h) e' := by
  obtain ⟨D,hD,hplay⟩ := H.play
  have hn := sub_nonneg.mpr (G.p_bounds x).2
  have hF := mul_nonneg hn H.prob
  have hh := mul_nonneg hn H.honest
  refine ⟨hF,hh,he',D+1,by positivity,?_⟩
  intro w hw
  let f := fun a => G.surv a * F
  let w' := Identify.next d x f w
  have hw' (a : Joint A) (i : I) : 0 < w' a i :=
    next_pos hd (fun a => mul_nonneg (G.surv_bounds a).1 H.prob) hw a i
  choose t ht using fun a => hplay (w' a) (hw' a)
  let σ := prepend (fun _ => x) (fun (_ : Option B) a => t a)
  refine ⟨σ,?_⟩
  intro k i
  have hi := G.in_unit hd' ha.1 i
  have hr := G.stage_bounds x i
  have hs : 1-G.p x ≤ 1 := sub_le_self _ (G.p_bounds x).1
  have hk := Nat.cast_nonneg (α := ℝ) k
  cases k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,Game.total_zero,zero_add,zero_sub]
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  | succ k =>
    have htot :
        G.game.total (k+1) none σ i =
        G.stage x i + k * G.g x i +
          (joint x).avg (fun a => G.surv a * G.game.total k none (t a) i) := G.at_live k σ i
    rw [htot,Nat.cast_succ]
    have hlow : (1-G.p x) * (k*(y i-h)-D) ≤
        (joint x).avg (fun a => G.surv a * G.game.total k none (t a) i) := by
      rw [← G.avg_surv,← Law.mul_right]
      exact Law.mono _ fun a => mul_le_mul_of_nonneg_left (ht a k i).1 (G.surv_bounds a).1
    have hhigh : (joint x).avg (fun a => G.surv a * G.game.total k none (t a) i) ≤
        (1-G.p x) * (k*(y i+h)+D) := by
      rw [← G.avg_surv,← Law.mul_right]
      exact Law.mono _ fun a => mul_le_mul_of_nonneg_left (ht a k i).2.1 (G.surv_bounds a).1
    have heq : G.H x y i = G.g x i + (1-G.p x)*y i := rfl
    have hD' := mul_le_of_le_one_left hD hs
    constructor
    · apply le_trans _ (add_le_add le_rfl hlow)
      rw [heq]
      have hv := hi.2
      rw [heq] at hv
      linarith [hr.1]
    constructor
    · apply le_trans (add_le_add le_rfl hhigh)
      rw [heq]
      have hv := hi.1
      rw [heq] at hv
      linarith [hr.2]
    intro π
    rw [G.dev_step]
    apply Law.upper
    intro b
    let z := update x i (Law.dirac b)
    let P := fun a => tailReply π none a
    let B' := fun a => budget d F (w' a) i
    let B0 := budget d ((1-G.p x)*F) w i
    have hB0 : 0 ≤ B0 := Identify.nonneg hd.le hF hw i
    have hB : (joint z).avg (fun a => G.surv a * B' a) ≤ B0 := by
      unfold B0
      rw [← G.avg_surv]
      exact survive hd G.surv_bounds H.prob hw x i (Law.dirac b)
    have tail : (joint z).avg (fun a => G.surv a *
        G.game.total k none (deviate (t a) i (P a)) i) ≤
        (1-G.p z)*(k*(y i+e)+D) + k*B0 := by
      calc
        _ ≤ (joint z).avg (fun a => G.surv a * (k*(y i+e)+D) + k*(G.surv a * B' a)) := by
          apply Law.mono
          intro a
          apply le_trans (mul_le_mul_of_nonneg_left ((ht a k i).2.2 (P a)) (G.surv_bounds a).1)
          unfold B'
          exact le_of_eq (by ring)
        _ ≤ _ := by
          rw [Law.add,Law.mul_right,G.avg_surv,Law.mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (by positivity))
    apply le_trans (add_le_add le_rfl tail)
    change G.stage z i + k * G.g z i + _ ≤ ((k:ℝ)+1)*(G.H x y i+e'+B0)+(D+1)
    have hest : G.g z i + (1-G.p z)*y i + (1-G.p z)*e ≤ G.H x y i + e' := by
      have h1 : G.g z i + (1-G.p z)*y i ≤ G.H x y i + τ*(G.p x + G.p z) := ha.2 i b
      have h2 : τ*(G.p x + G.p z) + (1-G.p z)*e ≤ e' := he i b
      linarith
    have hD'' := mul_le_of_le_one_left hD (sub_le_self _ (G.p_bounds z).1 : 1-G.p z ≤ 1)
    linarith [mul_le_mul_of_nonneg_left hest (Nat.cast_nonneg (α := ℝ) k),
      (G.stage_bounds z i).2,hi.1]

end SG.Arena
