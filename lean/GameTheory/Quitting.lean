import GameTheory.Absorbing.Cutoff

/-!
Unconditional theorem for the entire class of the short manuscript, and
an ordinary quitting-game corollary. The proof imports no multistate argument.
-/
noncomputable section
open Set Function
open scoped Classical
namespace SG
variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [Nonempty I]

namespace Arena

theorem normalized (G : Arena B A) : G.game.HasUniform := by
  by_cases h : ∀ i, G.rho i ≤ G.r G.c i
  · exact ⟨_,G.safe_solution h⟩
  push_neg at h
  apply G.game.hasUniform_of_bounds (fun _ _ => 0) (fun _ _ => 1)
  intro ε hε
  let C := (Fintype.card I+7:ℝ)
  have hC : 0 < C := by unfold C; positivity
  let e := min (1/8:ℝ) (ε/C)
  have he : 0 < e := lt_min (by norm_num) (div_pos hε hC)
  have he8 : e ≤ 1/8 := min_le_left _ _
  have he1 : e ≤ 1 := by linarith
  have heε : C*e ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  let d := e*e
  have hd : 0 < d := mul_pos he he
  have hd8 : d ≤ 1/8 := (mul_le_of_le_one_left he.le he1).trans he8
  obtain ⟨τ,hτ,hτd,hτm⟩ := small_positive (fun i => G.m i - d - G.rho i) (mul_pos hd hd)
  have acc : G.Accuracy d τ := ⟨hd,hd8,hτ,
    hτd.trans (mul_le_of_le_one_left hd.le (by linarith)),fun i hi => hτm i (sub_pos.mpr hi)⟩
  obtain ⟨y,c,hp,hc⟩ := G.arbitrarily_cheap acc h _ (mul_pos hd hd)
  obtain ⟨σ,D,hD,hs⟩ := implement he he1 rfl acc hτd hp hc
  let v : Option B → I → ℝ := fun z => z.elim y G.R
  have hv (z : Option B) (i : I) : v z i ∈ Icc (0:ℝ) 1 := by
    cases z with
    | none => exact G.in_unit hd8 hp.mem i
    | some b => exact G.reward_bounds (some b) G.c i
  refine ⟨v,⟨fun z i => (hv z i).1,fun z i => (hv z i).2⟩,σ,D,?_⟩
  intro z k i
  have hk := Nat.cast_nonneg (α := ℝ) k
  cases z with
  | none =>
    obtain ⟨l,u,b⟩ := hs k i
    change _ * (y i - _) - _ ≤ _ ∧ _ ≤ _ * (y i + _) + _ ∧
      ∀ π, _ ≤ _ * (y i + _) + _
    refine ⟨le_trans ?_ l,u.trans ?_,fun π => (b π).trans ?_⟩
    · exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_left heε _) hk) le_rfl
    · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl heε) hk) le_rfl
    · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl heε) hk) le_rfl
  | some b =>
    simp only [v,Option.elim_some,G.at_terminal]
    have hn := mul_nonneg hk hε.le
    refine ⟨by linarith,by linarith,fun _ => by linarith⟩

end Arena

namespace Absorbing

/-- All finite one-live-state games having exactly one pure profile with
zero absorption probability have a uniform equilibrium payoff. -/
theorem uniform_single_safe (G : Absorbing B A) (safe : G.SingleSafe) :
    G.game.HasUniform := by
  obtain ⟨c,hc⟩ := safe
  obtain ⟨κ,hκ,hκ1,hrisk⟩ :=
    small_positive (fun a => 1 - (G.q a).val none) zero_lt_one
  obtain ⟨M,hM,hbound⟩ := finite_bound
    (fun t : Option B × Joint A × I => |G.game.r t.1 t.2.1 t.2.2|)
  let a := 1/(4*(M+1))
  have ha : 0 < a := by unfold a; positivity
  have hm : a*(M+1) = 1/4 := by
    unfold a
    have : 0 < M+1 := by linarith
    field_simp
    ring
  have hb (z x i) : 1/2 + a*G.game.r z x i ∈ Icc (1/4:ℝ) (3/4) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hbound (z,x,i))
    change -M ≤ G.game.r z x i at hl
    change G.game.r z x i ≤ M at hu
    constructor <;> nlinarith
  let H : Arena B A := {
    r := fun x i => 1/2 + a*G.r x i
    R := fun b i => 1/2 + a*G.R b i
    q := G.q
    c := c
    κ := κ
    hκ := hκ
    κ1 := hκ1
    safe := (hc c).mpr rfl
    risky := fun x hx => (hrisk x (sub_pos.mpr
      (lt_of_le_of_ne ((G.q x).le_one _) (fun he => hx ((hc x).mp he))))).le
    stages := fun x i => hb none x i
    terminals := fun b i => hb (some b) c i }
  apply G.game.of_affine H.game a (1/2) ha rfl _ H.normalized
  intro z x i
  cases z <;> rfl

end Absorbing

namespace Quitting

/-- In the binary special case false means continue and true means quit.
The absorbing states are exactly the nonempty sets of quitters, encoded
as nonzero Boolean profiles. -/
abbrev Exit (I : Type) := {a : I → Bool // a ≠ fun _ => false}

def model (r R : (I → Bool) → I → ℝ) : Absorbing (Exit I) (fun _ : I => Bool) where
  r := r
  R b := R b.val
  q a := if h : a = (fun _ => false) then Law.dirac none else Law.dirac (some ⟨a,h⟩)

omit [Nonempty I] in
theorem single_safe (r R : (I → Bool) → I → ℝ) : (model r R).SingleSafe := by
  refine ⟨fun _ => false,?_⟩
  intro a
  by_cases h : a = (fun _ => false)
  · simp [model,h]
  · simp [model,h,Law.dirac]

/-- The actions, transition probabilities and rewards are specified above.
Only finiteness and nonemptiness of the player type are assumed. -/
theorem uniform (r R : (I → Bool) → I → ℝ) : (model r R).game.HasUniform :=
  (model r R).uniform_single_safe (single_safe r R)

end Quitting
end SG
