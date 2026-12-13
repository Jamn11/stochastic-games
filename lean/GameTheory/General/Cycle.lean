import GameTheory.General.Block
import GameTheory.General.Monitor

/-! The periodic controller. A cycle has fixed length N. Its benchmark
is the expected payoff of the whole cycle conditional on the initial
state. This permits a bounded bias even when forecasts from different
starting states differ slightly. -/
noncomputable section
open Function Set
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]

structure Phase (S : Type) {I : Type} (A : I → Type) [∀ i, Fintype (A i)] where
  n : ℕ
  σ : Behavior S A
  rate : I → ℝ

variable [Fintype I] [DecidableEq I] [Fintype S]

structure Cycle (G : Game S A) (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) where
  N : ℕ
  pos : 0 < N
  σ : S → Behavior S A
  rate : S → I → ℝ
  safe : ∀ s ∈ B, G.Safe B m v e N s (σ s)
  unit : ∀ s ∈ B, ∀ i, rate s i ∈ Icc (0:ℝ) 1
  close : ∀ s ∈ B, ∀ i, rate s i ∈ Icc (v i - e) (v i + e)
  exact_rate : ∀ s ∈ B, ∀ i, G.total N s (σ s) i = N * rate s i

namespace Cycle
variable {G : Game S A} {B : Set S} {m : S → I → ℝ} {v : I → ℝ} {e : ℝ}
  (F : Cycle G B m v e)

def ready (z : Phase S A) (s : S) : Prop :=
  z.n ≤ F.N ∧ G.Safe B m v e z.n s z.σ ∧
    (∀ i, z.rate i ∈ Icc (0:ℝ) 1) ∧ ∀ i, z.rate i ∈ Icc (v i - e) (v i + e)

def valid (z : Phase S A) (s : S) : Prop :=
  s ∈ B ∧ (z.n ≠ 0 → F.ready z s)

def fresh (s : S) : Phase S A := ⟨F.N,F.σ s,F.rate s⟩

def load (z : Phase S A) (s : S) : Phase S A :=
  if z.n = 0 then F.fresh s else z

def bias (z : Phase S A) (s : S) (i : I) : ℝ :=
  F.N + G.total z.n s z.σ i - z.n * z.rate i

theorem loaded {z : Phase S A} {s : S} (hz : F.valid z s) :
    0 < (F.load z s).n ∧ F.ready (F.load z s) s ∧
    ∀ i, F.bias (F.load z s) s i = F.bias z s i := by
  unfold load
  split
  next h =>
    exact ⟨F.pos,⟨le_rfl,F.safe _ hz.1,F.unit _ hz.1,F.close _ hz.1⟩,
      fun i => by simp [bias,fresh,F.exact_rate _ hz.1,h]⟩
  next h => exact ⟨Nat.pos_of_ne_zero h,hz.2 h,fun _ => rfl⟩

def advance (z : Phase S A) (s : S) (a : Joint A) : Phase S A :=
  ⟨z.n-1,after z.σ s a,z.rate⟩

theorem step {z : Phase S A} {s : S} (hn : 0 < z.n) (hz : F.ready z s) :
    G.Legal B m v e s (z.σ [] s) ∧
    (∀ a, 0 < (joint (z.σ [] s)).val a → ∀ t, 0 < (G.q s a).val t →
      F.valid (advance z s a) t) ∧
    ∀ i, (joint (z.σ [] s)).avg (fun a =>
      G.r s a i + (G.q s a).avg fun t => F.bias (advance z s a) t i) =
      z.rate i + F.bias z s i := by
  rcases z with ⟨_ | k,σ,r⟩
  · exact (lt_irrefl _ hn).elim
  obtain ⟨hl,hs,hu,hc⟩ := hz
  change k+1 ≤ F.N at hl
  change G.Safe B m v e (k+1) s σ at hs
  refine ⟨hs.2.1,fun a ha t ht => ⟨(hs.2.1.1 _ ha _ ht),fun _ =>
    ⟨(Nat.le_succ k).trans hl,hs.2.2 a ha t ht,hu,hc⟩⟩,fun i => ?_⟩
  simp only [bias,advance,Nat.succ_sub_one,Game.total_step,Nat.cast_succ,Law.add,Law.sub,Law.const]
  ring

theorem range (hb : G.Normal) {z : Phase S A} {s : S} (hz : F.valid z s)
    (i : I) : F.bias z s i ∈ Icc 0 (2*F.N:ℝ) := by
  obtain ⟨_,⟨hn,_,hu,_⟩,h⟩ := F.loaded hz
  rw [← h]
  have hk : ((F.load z s).n : ℝ) ≤ F.N := by exact_mod_cast hn
  obtain ⟨hl,hh⟩ := G.total_range hb (F.load z s).n s (F.load z s).σ i
  have hp := Nat.cast_nonneg (α := ℝ) (F.load z s).n
  unfold bias
  constructor
  · linarith [mul_le_of_le_one_right hp (hu i).2]
  · linarith [mul_nonneg hp (hu i).1]

def controller (hb : G.Normal) : Control G m v e (Phase S A) where
  valid := F.valid
  x z s := (F.load z s).σ [] s
  move z s a _ := advance (F.load z s) s a
  d := F.bias
  M := 2*F.N
  bound := by positivity
  bias _ _ hz := F.range hb hz
  stable _ _ hz := (F.step (F.loaded hz).1 (F.loaded hz).2.1).2.1
  test _ _ hz := (F.step (F.loaded hz).1 (F.loaded hz).2.1).1.2
  drift z s hz i := by
    obtain ⟨hn,hr,h⟩ := F.loaded hz
    rw [(F.step hn hr).2.2 i,h]
    exact ⟨add_le_add (hr.2.2.2 i).1 le_rfl,add_le_add (hr.2.2.2 i).2 le_rfl⟩

theorem of_block (hb : G.Normal) {N : ℕ} (hN : 0 < N)
    (h : G.Block B m v e N (fun i => N*v i) (N*e)) (x : Profile A) :
    Nonempty (Cycle G B m v e) := by
  have h' (s : S) : ∃ σ, s ∈ B → G.Safe B m v e N s σ ∧
      ∀ i, |G.total N s σ i - N*v i| ≤ N*e := by
    by_cases hs : s ∈ B
    · obtain ⟨σ,hσ,hh⟩ := h s hs
      exact ⟨σ,fun _ => ⟨hσ,hh⟩⟩
    · exact ⟨constBehavior x,fun ha => (hs ha).elim⟩
  choose σ hσ using h'
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨⟨N,hN,σ,fun s i => G.total N s (σ s) i / N,fun s hs => (hσ s hs).1,?_,?_,?_⟩⟩
  · intro s _ i
    exact ⟨div_nonneg (G.total_range hb _ _ _ _).1 hpos.le,
      (div_le_one hpos).mpr (G.total_range hb _ _ _ _).2⟩
  · intro s hs i
    obtain ⟨hl,hu⟩ := abs_le.mp ((hσ s hs).2 i)
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith),(div_le_iff₀ hpos).mpr (by linarith)⟩
  · exact fun _ _ _ => (mul_div_cancel₀ _ hpos.ne').symm

include F in
theorem implement (hb : G.Normal) (he : 0 < e) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hl : G.LowerStep m) (hp : G.UpperPunishment m) :
    ∃ (σ : Behavior S A) (D : ℝ), 0 ≤ D ∧ ∀ s ∈ B, G.Bounds σ s v (3*e) D := by
  obtain ⟨σ,D,hD,hσ⟩ := (F.controller hb).implement hb he hv hl hp
  refine ⟨SG.start (fun s => σ (F.fresh s)),D,hD,fun s hs k i => ?_⟩
  have hvd : F.valid (F.fresh s) s :=
    ⟨hs,fun _ => ⟨le_rfl,F.safe _ hs,F.unit _ hs,F.close _ hs⟩⟩
  simp only [Game.total_start,Game.total_dev_start]
  exact hσ _ _ hvd k i

end Cycle
end SG
