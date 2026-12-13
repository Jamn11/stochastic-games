import GameTheory.General.Cycle
import GameTheory.General.Travel
import GameTheory.General.Frequency

/-! Part A of the finite-data alternative. A single invariant law,
possibly mixing several recurrent classes, suffices. We approximate the
law by deterministic repetition counts of long finite runs, preceded
by travel. We use invariance, without an irreducibility assumption. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def Invariant (x : S → Profile A) (p : Law S) : Prop :=
  ∀ f : S → ℝ, p.avg (fun s => (G.trans s (x s)).avg f) = p.avg f

def Live (B : Set S) (m : S → I → ℝ) (v : I → ℝ) : Prop :=
  B.Nonempty ∧ (∀ e : ℝ, 0 < e → G.Communicates B m v e) ∧
  ∃ (x : S → Profile A) (p : Law S), (∀ s, 0 < p.val s → s ∈ B) ∧
    G.Invariant x p ∧ (∀ s ∈ B, G.Legal B m v 0 s (x s)) ∧
      ∀ i, p.avg (fun s => (joint (x s)).avg fun a => G.r s a i) = v i

def StaysSome (T : Set S) (m : S → I → ℝ) : Prop :=
  ∃ B : Set S, B ⊆ Tᶜ ∧ ∃ v : I → ℝ, G.Live B m v

variable {G} {B : Set S} {m : S → I → ℝ} {v : I → ℝ} {e : ℝ}
  {x : S → Profile A} {p : Law S}

theorem Invariant.total (h : G.Invariant x p)
    (hv : ∀ i, p.avg (fun s => (joint (x s)).avg fun a => G.r s a i) = v i) (L : ℕ) (i : I) :
    p.avg (fun s => G.total L s (stationary x) i) = L * v i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have eq (s : S) : G.total (L+1) s (stationary x) i =
        (joint (x s)).avg (fun a => G.r s a i) +
        (G.trans s (x s)).avg (fun t => G.total L t (stationary x) i) := by
      rw [total_step,Law.add,trans_avg]
      rfl
    simp only [eq,Law.add,h (fun t => G.total L t (stationary x) i),hv,ih,Nat.cast_succ]
    ring

theorem Live.unit (h : G.Live B m v) (hb : G.Normal) (i : I) : v i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨_,_,x,p,_,_,_,hv⟩ := h
  rw [← hv i]
  exact p.range fun s => Law.range _ fun a => hb _ _ _

theorem Block.recenter {n : ℕ} {w u : I → ℝ} {D E : ℝ}
    (h : G.Block B m v e n w D) (hw : ∀ i, |w i - u i| + D ≤ E) :
    G.Block B m v e n u E := by
  intro s hs
  obtain ⟨σ,hσ,hh⟩ := h s hs
  refine ⟨σ,hσ,fun i => ?_⟩
  apply le_trans _ (hw i)
  have ht := abs_sub_le (G.total n s σ i) (w i) (u i)
  linarith [hh i]

theorem Live.cycle (h : G.Live B m v) (hb : G.Normal) (he : 0 < e) :
    Nonempty (Cycle G B m v e) := by
  have hu := h.unit hb
  obtain ⟨hn,hconn,x,p,hp,hi,hx,hv⟩ := h
  obtain ⟨s₀,hs₀⟩ := hn
  let δ := e/4
  have hδ : 0 < δ := by unfold δ; linarith
  have hx' : ∀ s ∈ B, G.Legal B m v e s (x s) := by
    intro s hs
    exact ⟨(hx s hs).1,fun i b => ((hx s hs).2 i b).trans (add_le_add le_rfl he.le)⟩
  obtain ⟨M,hM⟩ := travel hb hx' ⟨_,hs₀⟩ (hconn e he) hδ
  obtain ⟨L,hL⟩ := exists_nat_gt ((M:ℝ)/δ)
  have hLδ := (div_lt_iff₀ hδ).mp hL
  have hL0 : 0 < L := by
    exact_mod_cast (div_nonneg (Nat.cast_nonneg M) hδ.le).trans_lt hL
  obtain ⟨c,hc,hR,hf⟩ := p.frequencies hδ
  let R := ∑ s, c s
  let W := fun i => ∑ t, (c t:ℝ)*G.total L t (stationary x) i
  have one (t : S) : G.Block B m v e (c t*(L+M))
      (fun i => (c t:ℝ)*G.total L t (stationary x) i) ((c t:ℝ)*(M+δ*L)) := by
    by_cases hct : c t = 0
    · simpa only [hct,Nat.cast_zero,zero_mul,Pi.zero_def] using
        (Block.zero (G := G) (B := B) (m := m) (v := v) (e := e) (x s₀))
    · exact (hM L t (hp t (hc t hct))).repeat (x s₀) (c t)
  have hall : G.Block B m v e (R*(L+M)) W (R*(M+δ*L)) := by
    have hh := Block.sum (G := G) (B := B) (m := m) (v := v) (e := e)
      (x s₀) univ (fun t => c t*(L+M)) (fun t i => (c t:ℝ)*G.total L t (stationary x) i)
      (fun t => (c t:ℝ)*(M+δ*L)) (fun t _ => one t)
    unfold R
    rw [sum_mul,Nat.cast_sum,sum_mul]
    exact hh
  have hn' : 0 < R*(L+M) := Nat.mul_pos hR (by omega)
  refine Cycle.of_block hb hn' (hall.recenter ?_) (x s₀)
  intro i
  have hfr := hf (fun t => G.total L t (stationary x) i) L (Nat.cast_nonneg _)
    (fun t => G.total_range hb _ _ _ _)
  rw [hi.total hv] at hfr
  change |W i - R * ((L:ℝ)*v i)| ≤ R * δ * (L:ℝ) at hfr
  have herr : |W i - ((R*(L+M):ℕ):ℝ) * v i| ≤ R*δ*(L:ℝ) + R*(M:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_add]
    obtain ⟨hl,hh⟩ := abs_le.mp hfr
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) M)
    have hv0 := mul_nonneg h0 (hu i).1
    have hv1 := mul_le_of_le_one_right h0 (hu i).2
    rw [abs_le]
    constructor <;> linarith
  have hl : δ*(L:ℝ) + M + (M+δ*L) ≤ ((L:ℝ)+M)*e := by
    unfold δ at *
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) he.le]
  apply (add_le_add herr le_rfl).trans
  rw [Nat.cast_mul,Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) R)]

/-- A live witness supplies an actual uniform strategy family on its
states, including responses to all unilateral history-dependent moves. -/
theorem Live.implement (h : G.Live B m v) (hb : G.Normal) (hl : G.LowerStep m)
    (hp : G.UpperPunishment m) (ε : ℝ) (hε : 0 < ε) :
    ∃ (σ : Behavior S A) (D : ℝ), 0 ≤ D ∧ ∀ s ∈ B, G.Bounds σ s v ε D := by
  have he : 0 < ε/3 := by linarith
  obtain ⟨F⟩ := h.cycle hb he
  simpa only [show 3*(ε/3) = ε by ring] using F.implement hb he (h.unit hb) hl hp

end SG.Game
