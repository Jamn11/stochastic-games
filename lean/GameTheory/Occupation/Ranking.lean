import GameTheory.Occupation.Pool

/-! A finite weighted version of the last lexicographic argument.
Starting with the final class, carry the inequality backwards through
each restriction. It needs to hold only on minimal exits from that class. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T D E : Set S} {s : S} {x : S → Profile A} {i : I}

def Ranking (G : Game S A) (B D : Set S) (x : S → Profile A) :=
  ∃ (M : ℝ) (w : I → ℝ), 0 ≤ M ∧ (∀ i, 0 ≤ w i) ∧
    ∀ s ∈ B, ∀ J a, G.Exit B s (x s) J a →
      let y := replaceAt (x s) a J
      G.leave B s y + ∑ i, w i * G.V s y i ≤ M * G.leave D s y

def Highest (G : Game S A) (D E : Set S) (i : I) :=
  E ⊆ D ∧ ∀ s ∈ E, ∀ t ∈ D, G.level t i ≤ G.level s i ∧ (G.level t i = G.level s i → t ∈ E)

theorem rank_self (G : Game S A) (B : Set S) (x : S → Profile A) : G.Ranking B B x := by
  refine ⟨1,0,zero_le_one,fun _ => le_rfl,?_⟩
  simp

theorem Ranking.reach (h : G.Ranking B E x)
    (he : ∀ s ∈ B, ∀ J a, G.Exit B s (x s) J a →
      G.Stays D s (replaceAt (x s) a J) → G.Stays E s (replaceAt (x s) a J)) :
    G.Ranking B D x := by
  obtain ⟨M,w,hM,hw,hi⟩ := h
  obtain ⟨R,hR,hr⟩ := finite_bound (fun p : S × Finset I × Joint A =>
    let y := replaceAt (x p.1) p.2.2 p.2.1
    G.leave E p.1 y / G.leave D p.1 y)
  refine ⟨M*R,w,mul_nonneg hM hR,hw,?_⟩
  intro s hs J a ha
  dsimp only
  apply (hi s hs J a ha).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  by_cases hn : G.Stays D s (replaceAt (x s) a J)
  · rw [leave_zero.mpr hn,leave_zero.mpr (he s hs J a ha hn),mul_zero]
  exact (div_le_iff₀ (leave_pos.mpr hn)).mp (hr (s,J,a))

variable [∀ i, Nonempty (A i)]

theorem Highest.estimate (he : G.Highest D E i) (hb : G.Normal) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ E, ∀ y : Profile A,
      d * G.leave E s y + G.V s y i ≤ (1+d) * G.leave D s y := by
  obtain ⟨d,hd,_,hh⟩ := small_positive (fun p : S × S => G.level p.1 i - G.level p.2 i)
    zero_lt_one
  refine ⟨d,hd,fun s hs y => ?_⟩
  let p := G.trans s y
  let e := fun t => if t ∉ E then (1:ℝ) else 0
  let r := fun t => if t ∉ D then (1:ℝ) else 0
  have hu : p.avg (fun t => d*e t + (G.level t i - G.level s i)) ≤
      p.avg (fun t => (1+d)*r t) := by
    apply p.mono
    intro t
    by_cases ht : t ∈ D
    · have ha := he.2 s hs t ht
      by_cases ht' : t ∈ E
      · simp only [e,r,if_neg (not_not.mpr ht),if_neg (not_not.mpr ht'),mul_zero,zero_add]
        exact sub_nonpos.mpr ha.1
      have hl : G.level t i < G.level s i := ha.1.lt_of_ne (fun h => ht' (ha.2 h))
      have hm : d < G.level s i - G.level t i := hh (s,t) (sub_pos.mpr hl)
      simp only [e,r,if_neg (not_not.mpr ht),if_pos ht',mul_zero,mul_one]
      linarith
    have hn : t ∉ E := fun hu => ht (he.1 hu)
    simp only [e,r,if_pos ht,if_pos hn,mul_one]
    linarith [(level_within hb t i).2,(level_within hb s i).1]
  rw [Law.add,Law.mul,Law.sub,Law.const,Law.mul] at hu
  exact hu

theorem Ranking.highest (h : G.Ranking B E x) (hb : G.Normal)
    (he : G.Highest D E i) (hs : B ⊆ E) : G.Ranking B D x := by
  obtain ⟨M,w,hM,hw,hi⟩ := h
  obtain ⟨d,hd,hh⟩ := he.estimate hb
  let R := M/d
  have hr : 0 ≤ R := div_nonneg hM hd.le
  refine ⟨R*(1+d),fun j => w j + if j = i then R else 0,by positivity,?_,?_⟩
  · intro j
    exact add_nonneg (hw j) (by split; exact hr; exact le_rfl)
  intro s hs' J a ha
  let y := replaceAt (x s) a J
  have he' := mul_le_mul_of_nonneg_left (hh s (hs hs') y) hr
  rw [mul_add,← mul_assoc,show R*d = M from div_mul_cancel₀ _ hd.ne'] at he'
  have h₀ : G.leave B s y + ∑ i, w i * G.V s y i ≤ M * G.leave E s y := hi s hs' J a ha
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',Finset.mem_univ,if_true]
  change G.leave B s y + ((∑ j, w j * G.V s y j) + R * G.V s y i) ≤ R*(1+d)*G.leave D s y
  linarith

end SG.Game
