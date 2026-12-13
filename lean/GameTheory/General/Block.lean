import GameTheory.General.Common

/-! Finite live-play blocks and their deterministic concatenation. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]

def append (τ : Behavior S A) : ℕ → Behavior S A → Behavior S A
  | 0,_ => τ
  | k+1,σ => prepend (σ []) (fun s a => append τ k (after σ s a))

@[simp] theorem after_append (τ : Behavior S A) (k : ℕ) (σ : Behavior S A) (s : S)
    (a : Joint A) : after (append τ (k+1) σ) s a = append τ k (after σ s a) := rfl

@[simp] theorem first_append (τ : Behavior S A) (k : ℕ) (σ : Behavior S A) (s : S) :
    append τ (k+1) σ [] s = σ [] s := rfl

variable [Fintype I] [DecidableEq I] [Fintype S]

namespace Game
variable (G : Game S A)

/-- Safety and the public one-step test are required at every
honestly reachable history, including the start. -/
def Legal (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) (s : S) (x : Profile A) :=
  G.Stays B s x ∧ G.Test m s x v e

def Safe (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) :
    ℕ → S → Behavior S A → Prop
  | 0,s,_ => s ∈ B
  | n+1,s,σ => s ∈ B ∧ G.Legal B m v e s (σ [] s) ∧
    ∀ a, 0 < (joint (σ [] s)).val a → ∀ t, 0 < (G.q s a).val t →
      Safe B m v e n t (after σ s a)

def BlockAt (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) (n : ℕ) (s : S)
    (w : I → ℝ) (D : ℝ) : Prop :=
  ∃ σ, G.Safe B m v e n s σ ∧ ∀ i, |G.total n s σ i - w i| ≤ D

def Block (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) (n : ℕ)
    (w : I → ℝ) (D : ℝ) : Prop := ∀ s ∈ B, G.BlockAt B m v e n s w D

variable {G} {m : S → I → ℝ} {B : Set S} {v : I → ℝ} {e : ℝ}
  {n k : ℕ} {s : S} {σ τ : Behavior S A} {w u : I → ℝ} {D E : ℝ}

theorem Safe.mem (h : G.Safe B m v e n s σ) : s ∈ B := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Safe.start (ρ : S → Behavior S A) (h : G.Safe B m v e n s (ρ s)) :
    G.Safe B m v e n s (SG.start ρ) := by
  cases n <;> exact h

theorem Safe.append (h : G.Safe B m v e n s σ) (hτ : ∀ t ∈ B, G.Safe B m v e k t τ) :
    G.Safe B m v e (n+k) s (SG.append τ n σ) := by
  induction n generalizing s σ with
  | zero => rw [zero_add]; exact hτ s h
  | succ n ih =>
    rw [Nat.succ_add]
    exact ⟨h.1,h.2.1,fun a ha t ht => ih (h.2.2 a ha t ht)⟩

theorem Safe.append_total (h : G.Safe B m v e n s σ) (i : I) (b : ℝ)
    (hτ : ∀ t ∈ B, |G.total k t τ i - b| ≤ E) :
    |G.total (n+k) s (SG.append τ n σ) i - (G.total n s σ i + b)| ≤ E := by
  induction n generalizing s σ with
  | zero => rw [zero_add,total_zero,zero_add]; exact hτ s h
  | succ n ih =>
    rw [Nat.succ_add,total_step,total_step,first_append]
    have heq : (joint (σ [] s)).avg (fun a =>
        (G.q s a).avg fun t => G.total (n+k) t (SG.append τ n (after σ s a)) i -
          (G.total n t (after σ s a) i + b)) =
        (joint (σ [] s)).avg (fun a => G.r s a i +
          (G.q s a).avg fun t => G.total (n+k) t (after (SG.append τ (n+1) σ) s a) i) -
          ((joint (σ [] s)).avg (fun a => G.r s a i +
            (G.q s a).avg fun t => G.total n t (after σ s a) i) + b) := by
      simp only [after_append,Law.sub,Law.add,Law.const]
      ring
    rw [← heq]
    exact Law.abs_le _ fun a ha => Law.abs_le _ fun t ht => ih (h.2.2 a ha t ht)

theorem BlockAt.mono (h : G.BlockAt B m v e n s w D) (hle : D ≤ E) :
    G.BlockAt B m v e n s w E := by
  obtain ⟨σ,hσ,hh⟩ := h
  exact ⟨σ,hσ,fun i => (hh i).trans hle⟩

theorem BlockAt.append (h : G.BlockAt B m v e n s w D) (g : G.Block B m v e k u E) :
    G.BlockAt B m v e (n+k) s (w+u) (D+E) := by
  obtain ⟨σ,hσ,hh⟩ := h
  have ht (t : S) : ∃ τ : Behavior S A, t ∈ B → G.Safe B m v e k t τ ∧
      ∀ i, |G.total k t τ i - u i| ≤ E := by
    by_cases h : t ∈ B
    · obtain ⟨τ,hτ,hu⟩ := g t h
      exact ⟨τ,fun _ => ⟨hτ,hu⟩⟩
    · exact ⟨σ,fun ht => (h ht).elim⟩
  choose ρ hρ using ht
  refine ⟨SG.append (SG.start ρ) n σ,hσ.append (fun t ht =>
    Safe.start ρ (hρ t ht).1),fun i => ?_⟩
  have hp := hσ.append_total (k := k) (τ := SG.start ρ) (E := E) i (u i)
    (fun t ht => by rw [total_start]; exact (hρ t ht).2 i)
  simp only [Pi.add_apply]
  rw [abs_le] at hp ⊢
  obtain ⟨hl,hu⟩ := abs_le.mp (hh i)
  constructor <;> linarith

theorem Block.append (h : G.Block B m v e n w D) (g : G.Block B m v e k u E) :
    G.Block B m v e (n+k) (w+u) (D+E) :=
  fun s hs => (h s hs).append g

theorem Block.zero (x : Profile A) :
    G.Block B m v e 0 0 0 := by
  intro s hs
  exact ⟨constBehavior x,hs,fun i => by simp⟩

theorem Block.repeat (h : G.Block B m v e n w D) (x : Profile A) (k : ℕ) :
    G.Block B m v e (k*n) (fun i => k*w i) (k*D) := by
  induction k with
  | zero => simpa [Pi.zero_def] using (Block.zero (G := G) (B := B) (m := m) (v := v) (e := e) x)
  | succ k ih =>
    simpa only [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,Pi.add_def] using ih.append h

theorem Block.sum {J : Type} (x : Profile A) (F : Finset J) (l : J → ℕ)
    (w : J → I → ℝ) (D : J → ℝ) (h : ∀ j ∈ F, G.Block B m v e (l j) (w j) (D j)) :
    G.Block B m v e (∑ j ∈ F, l j) (fun i => ∑ j ∈ F, w j i) (∑ j ∈ F, D j) := by
  induction F using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using (Block.zero (G := G) (B := B) (m := m) (v := v) (e := e) x)
  | @insert j F hj ih =>
    simpa only [sum_insert hj,Pi.add_def] using
      (h j (mem_insert_self _ _)).append (ih (fun l hl => h l (mem_insert_of_mem hl)))

def stationary (x : S → Profile A) : Behavior S A := fun _ => x

theorem safe_stationary {x : S → Profile A} (hx : ∀ t ∈ B, G.Legal B m v e t (x t))
    (n : ℕ) (hs : s ∈ B) : G.Safe B m v e n s (stationary x) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    exact ⟨hs,hx _ hs,fun a ha t ht => ih ((hx _ hs).1 _ ha _ ht)⟩

theorem BlockAt.pad (h : G.BlockAt B m v e n s w D) (hb : G.Normal) {x : S → Profile A}
    (hx : ∀ t ∈ B, G.Legal B m v e t (x t)) (k : ℕ) :
    G.BlockAt B m v e (n+k) s w (D+k) := by
  have hf : G.Block B m v e k 0 k := by
    intro t ht
    refine ⟨stationary x,safe_stationary hx _ ht,fun i => ?_⟩
    obtain ⟨hl,hu⟩ := G.total_range hb k t (stationary x) i
    simp only [Pi.zero_apply,sub_zero,abs_of_nonneg hl,hu]
  simpa only [add_zero] using h.append hf

end Game
end SG
