import GameTheory.Game
import GameTheory.Finite

/-! General stochastic games. Public conditioning, terminal rewards, and
uniform upper punishments. All states, including absorbing states, are
actual states of the finite game. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG

namespace Law
variable {B : Type} [Fintype B] (p : Law B)

theorem mono_pos {f g : B → ℝ} (h : ∀ b, 0 < p.val b → f b ≤ g b) :
    p.avg f ≤ p.avg g := by
  apply sum_le_sum
  intro b _
  rcases (p.nn b).eq_or_lt with hb|hb
  · simp [← hb]
  exact mul_le_mul_of_nonneg_left (h b hb) hb.le

theorem upper_pos {f : B → ℝ} {c : ℝ} (h : ∀ b, 0 < p.val b → f b ≤ c) :
    p.avg f ≤ c := (p.mono_pos (g := fun _ => c) h).trans_eq (p.const c)

theorem lower_pos {f : B → ℝ} {c : ℝ} (h : ∀ b, 0 < p.val b → c ≤ f b) :
    c ≤ p.avg f := (p.const c).symm.trans_le (p.mono_pos h)

theorem exists_pos : ∃ b, 0 < p.val b := by
  by_contra! hn
  have h := sum_nonpos (s := univ) (fun b _ => hn b)
  rw [p.mass] at h
  norm_num at h

theorem range {f : B → ℝ} {l u : ℝ} (h : ∀ b, f b ∈ Icc l u) :
    p.avg f ∈ Icc l u := ⟨p.lower (fun b => (h b).1),p.upper (fun b => (h b).2)⟩

theorem range_pos {f : B → ℝ} {l u : ℝ} (h : ∀ b, 0 < p.val b → f b ∈ Icc l u) :
    p.avg f ∈ Icc l u :=
  ⟨p.lower_pos (fun b hb => (h b hb).1),p.upper_pos (fun b hb => (h b hb).2)⟩

theorem abs_le {f : B → ℝ} {c : ℝ} (h : ∀ b, 0 < p.val b → |f b| ≤ c) :
    |p.avg f| ≤ c :=
  _root_.abs_le.mpr (p.range_pos (fun b hb => _root_.abs_le.mp (h b hb)))

theorem swap {C : Type} [Fintype C] (q : Law C) (f : B → C → ℝ) :
    p.avg (fun b => q.avg (f b)) = q.avg (fun c => p.avg fun b => f b c) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

end Law

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]

/-- From a family indexed by initial state, use the member indexed
by the publicly observed first state throughout the play. -/
def start (σ : S → Behavior S A) : Behavior S A
  | [],s => σ s [] s
  | (s,a)::h,z => σ s ((s,a)::h) z

@[simp] theorem after_start (σ : S → Behavior S A) (s : S) (a : Joint A) :
    after (start σ) s a = after (σ s) s a := rfl

variable [Fintype I] [DecidableEq I]

theorem joint_pos_iff {x : Profile A} {a : Joint A} :
    0 < (joint x).val a ↔ ∀ i, 0 < (x i).val (a i) := by
  constructor
  · intro h i
    refine ((x i).nn _).lt_of_ne fun hn => h.ne' ?_
    exact prod_eq_zero (mem_univ i) hn.symm
  · exact fun h => prod_pos (fun i _ => h i)

theorem joint_pos_of_supported {x : Profile A} {a : Joint A} {i : I} {u : Law (A i)}
    (h : 0 < (joint (update x i u)).val a) (hi : 0 < (x i).val (a i)) :
    0 < (joint x).val a := by
  apply joint_pos_iff.mpr
  intro j
  by_cases e : j = i
  · subst j; exact hi
  · simpa only [update_of_ne e] using joint_pos_iff.mp h j

namespace Game
variable [Fintype S] (G : Game S A)

@[simp] theorem total_start (σ : S → Behavior S A) (k : ℕ) (s : S) (i : I) :
    G.total k s (start σ) i = G.total k s (σ s) i := by
  cases k <;> rfl

@[simp] theorem total_dev_start (σ : S → Behavior S A) (k : ℕ) (s : S)
    (i : I) (π : Reply S A i) :
    G.total k s (deviate (start σ) i π) i = G.total k s (deviate (σ s) i π) i := by
  cases k <;> rfl

def Normal : Prop := ∀ s a i, G.r s a i ∈ Icc (0:ℝ) 1

def Terminal (s : S) (v : I → ℝ) : Prop :=
  ∀ a, G.q s a = Law.dirac s ∧ ∀ i, G.r s a i = v i

def Terminals (T : Set S) (m : S → I → ℝ) : Prop :=
  ∀ s ∈ T, G.Terminal s (m s)

def Within (v : S → I → ℝ) : Prop := ∀ s i, v s i ∈ Icc (0:ℝ) 1

theorem terminal_total {s : S} {v : I → ℝ} (hs : G.Terminal s v)
    (k : ℕ) (σ : Behavior S A) (i : I) : G.total k s σ i = k * v i := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    rw [G.total_step,Nat.cast_succ]
    simp only [fun a => (hs a).1,fun a => (hs a).2 i,Law.dirac_avg,ih,Law.const]
    ring

/-- A common additive constant works simultaneously for all punished
players, starting states, response strategies and horizons. -/
def UpperPunishment (m : S → I → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ (σ : I → Behavior S A) (D : ℝ), 0 ≤ D ∧
    ∀ s i k (π : Reply S A i),
      G.total k s (deviate (σ i) i π) i ≤ k * (m s i + e) + D

/-- One-step lower property of the punishment level. -/
def LowerStep (m : S → I → ℝ) : Prop :=
  ∀ s (x : Profile A) i, ∃ b : A i,
    m s i ≤ (joint (update x i (Law.dirac b))).avg
      (fun a => (G.q s a).avg fun t => m t i)

def Test (m : S → I → ℝ) (s : S) (x : Profile A) (v : I → ℝ) (e : ℝ) : Prop :=
  ∀ i (b : A i), (joint (update x i (Law.dirac b))).avg
    (fun a => (G.q s a).avg fun t => m t i) ≤ v i + e

def Stays (B : Set S) (s : S) (x : Profile A) : Prop :=
  ∀ a, 0 < (joint x).val a → ∀ t, 0 < (G.q s a).val t → t ∈ B

def Approximable (v : S → I → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ (σ : Behavior S A) (D : ℝ), 0 ≤ D ∧
    ∀ s, G.Bounds σ s (v s) e D

theorem bounds_mono {σ : Behavior S A} {s : S} {v : I → ℝ} {e d D E : ℝ}
    (h : G.Bounds σ s v e D) (he : e ≤ d) (hD : D ≤ E) :
    G.Bounds σ s v d E := by
  intro k i
  obtain ⟨hl,hu,hd⟩ := h k i
  have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k)
  exact ⟨by linarith,by linarith,fun π => by linarith [hd π]⟩

theorem bounds_combine {v : S → I → ℝ} {e : ℝ}
    (h : ∀ s, ∃ (σ : Behavior S A) (D : ℝ), G.Bounds σ s (v s) e D) :
    ∃ (σ : Behavior S A) (D : ℝ), 0 ≤ D ∧ ∀ s, G.Bounds σ s (v s) e D := by
  choose σ D hσ using h
  obtain ⟨E,hE,hDE⟩ := finite_bound D
  refine ⟨start σ,E,hE,fun s k i => ?_⟩
  simpa only [total_start,total_dev_start] using
    G.bounds_mono (hσ s) (le_refl _) (hDE s) k i

theorem hasUniform_of_local (h : ∀ e : ℝ, 0 < e → ∀ s,
    ∃ (v : I → ℝ) (_ : ∀ i, v i ∈ Icc (0:ℝ) 1)
      (σ : Behavior S A) (D : ℝ), G.Bounds σ s v e D) :
    G.HasUniform := by
  apply G.hasUniform_of_bounds 0 1
  intro e he
  choose v hv σ D hσ using h e he
  obtain ⟨u,C,_,hu⟩ := G.bounds_combine (fun s => ⟨σ s,D s,hσ s⟩)
  exact ⟨v,⟨fun s i => (hv s i).1,fun s i => (hv s i).2⟩,u,C,hu⟩

end Game
end SG
