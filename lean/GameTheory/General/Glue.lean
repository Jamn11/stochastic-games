import GameTheory.General.Common

/-! Reduce the game by declaring a group of states terminal. Replace the
reduced play at its first entry to that group by a live continuation in
the original game. The history before the entry is discarded there. -/
noncomputable section
open Function Set
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]

def untilHit (B : Set S) (τ : Behavior S A) (σ : Behavior S A) : Behavior S A
  | [],s => if s ∈ B then τ [] s else σ [] s
  | (s,a)::h,t => if s ∈ B then τ ((s,a)::h) t else untilHit B τ (after σ s a) h t

theorem until_here {B : Set S} (τ σ : Behavior S A) {s : S} (hs : s ∈ B) :
    untilHit B τ σ [] s = τ [] s ∧
    ∀ a, after (untilHit B τ σ) s a = after τ s a := by
  refine ⟨by simp [untilHit,hs],fun a => ?_⟩
  funext h t
  simp only [after,untilHit,if_pos hs]

theorem until_out {B : Set S} (τ σ : Behavior S A) {s : S} (hs : s ∉ B) :
    untilHit B τ σ [] s = σ [] s ∧
    ∀ a, after (untilHit B τ σ) s a = untilHit B τ (after σ s a) := by
  refine ⟨by simp [untilHit,hs],fun a => ?_⟩
  funext h t
  simp only [after,untilHit,if_neg hs]

namespace Game
variable [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def freeze (B : Set S) (y : S → I → ℝ) : Game S A where
  r s a := if s ∈ B then y s else G.r s a
  q s a := if s ∈ B then Law.dirac s else G.q s a

variable {B T : Set S} {y : S → I → ℝ} {s : S}

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem freeze_in (hs : s ∈ B) : (G.freeze B y).Terminal s (y s) :=
  fun a => by simp [freeze,hs]

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem freeze_out (hs : s ∉ B) (a : Joint A) :
    (G.freeze B y).r s a = G.r s a ∧ (G.freeze B y).q s a = G.q s a := by
  simp [freeze,hs]

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem freeze_normal (hb : G.Normal) (hy : ∀ t ∈ B, ∀ i, y t i ∈ Icc (0:ℝ) 1) :
    (G.freeze B y).Normal := by
  intro t a i
  by_cases ht : t ∈ B
  · rw [(G.freeze_in ht a).2 i]
    exact hy t ht i
  · rw [(G.freeze_out ht a).1]
    exact hb t a i

def AbsorbingOn (T : Set S) : Prop := ∀ s ∈ T, ∃ v, G.Terminal s v

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem freeze_absorbing (h : G.AbsorbingOn T) (B : Set S) (y : S → I → ℝ) :
    (G.freeze B y).AbsorbingOn (T ∪ B) := by
  intro s hs
  by_cases hs' : s ∈ B
  · exact ⟨y s,G.freeze_in hs'⟩
  obtain ⟨v,hv⟩ := h s (hs.resolve_right hs')
  refine ⟨v,fun a => ?_⟩
  rw [(G.freeze_out hs' a).1,(G.freeze_out hs' a).2]
  exact hv a

variable {τ : Behavior S A} {e D : ℝ}

theorem splice (he : 0 ≤ e) (hD : 0 ≤ D)
    (h : ∀ t ∈ B, G.Bounds τ t (y t) e D) (k : ℕ) (s : S) (σ : Behavior S A) (i : I) :
    |G.total k s (untilHit B τ σ) i - (G.freeze B y).total k s σ i| ≤ k * e + D ∧
    ∀ π : Reply S A i,
      G.total k s (deviate (untilHit B τ σ) i π) i ≤
        (G.freeze B y).total k s (deviate σ i π) i + (k * e + D) := by
  induction k generalizing s σ with
  | zero => simp [hD]
  | succ k ih =>
    by_cases hs : s ∈ B
    · have h₀ : G.total (k+1) s (untilHit B τ σ) i = G.total (k+1) s τ i := by
        simp only [total_step,(until_here τ σ hs).1,(until_here τ σ hs).2]
      have h₁ (π : Reply S A i) : G.total (k+1) s (deviate (untilHit B τ σ) i π) i =
          G.total (k+1) s (deviate τ i π) i := by
        simp only [total_step,after_deviate,(until_here τ σ hs).2]
        simp only [deviate,(until_here τ σ hs).1]
      obtain ⟨hl,hu,hd⟩ := h s hs (k+1) i
      simp only [h₀,h₁,terminal_total _ (G.freeze_in hs),abs_le]
      exact ⟨⟨by linarith,by linarith⟩,fun π => by linarith [hd π]⟩
    · have he' : k * e + D ≤ ((k+1:ℕ):ℝ) * e + D := by rw [Nat.cast_succ]; linarith
      constructor
      · simp only [total_step,(until_out τ σ hs).1,(until_out τ σ hs).2,
          fun a => (G.freeze_out (y := y) hs a).1,fun a => (G.freeze_out (y := y) hs a).2,
          ← Law.sub,add_sub_add_left_eq_sub]
        apply le_trans _ he'
        exact Law.abs_le _ fun a _ => Law.abs_le _ fun t _ => (ih t (after σ s a)).1
      · intro π
        simp only [total_step,after_deviate,(until_out τ σ hs).2,
          fun a => (G.freeze_out (y := y) hs a).1,fun a => (G.freeze_out (y := y) hs a).2]
        rw [show (deviate (untilHit B τ σ) i π) [] s = (deviate σ i π) [] s by
          simp only [deviate,(until_out τ σ hs).1]]
        rw [← sub_le_iff_le_add',← Law.sub]
        apply le_trans _ he'
        apply Law.upper
        intro a
        rw [add_sub_add_left_eq_sub,← Law.sub]
        exact Law.upper _ fun t =>
          sub_le_iff_le_add'.mpr ((ih t (after σ s a)).2 (tailReply π s a))

theorem uniform_splice (h : (G.freeze B y).HasUniform)
    (hB : ∀ e : ℝ, 0 < e → ∃ (τ : Behavior S A) (D : ℝ), 0 ≤ D ∧
      ∀ s ∈ B, G.Bounds τ s (y s) e D) : G.HasUniform := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,fun ε hε => ?_⟩
  have he : 0 < ε/3 := by linarith
  obtain ⟨τ,D,hD,hτ⟩ := hB _ he
  obtain ⟨σ,K,hσ⟩ := hg _ he
  obtain ⟨N,hN⟩ := exists_nat_gt (D/(ε/3))
  refine ⟨untilHit B τ σ,K+N+1,fun k hk s i => ?_⟩
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hNk : (N:ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
  have hsmall := (div_lt_iff₀ he).mp (hN.trans_le hNk)
  have hdiv : ((k:ℝ)*(ε/3)+D) / k ≤ 2*(ε/3) := (div_le_iff₀ hk0).mpr (by linarith)
  obtain ⟨h₁,h₂⟩ := G.splice he.le hD hτ k s σ i
  obtain ⟨h₃,h₄⟩ := hσ k (by omega) s i
  constructor
  · apply le_trans (abs_sub_le _ ((G.freeze B y).gamma k s σ i) _)
    have hh := (div_le_div_of_nonneg_right h₁ hk0.le).trans hdiv
    rw [← abs_of_pos hk0,← abs_div,sub_div] at hh
    unfold gamma at *
    linarith
  · intro π
    have hh := div_le_div_of_nonneg_right (h₂ π) hk0.le
    rw [add_div] at hh
    specialize h₄ π
    unfold gamma at *
    linarith

end Game
end SG
