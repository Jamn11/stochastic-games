import GameTheory.Selection.One

/-! Finite stochastic matrices and their invariant laws. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Law
variable {S Z : Type} [Fintype S] {B : Set S} {p q : Law S} {P Q : S → Law S}

def chain (p : Law S) (P : S → Law S) : Law S :=
  ⟨fun t => p.avg (fun s => (P s).val t),fun t => p.lower (fun s => (P s).nn t), by
    rw [← p.sum univ (fun t s => (P s).val t)]
    simp⟩

theorem chain_avg (p : Law S) (P : S → Law S) (f : S → ℝ) :
    (p.chain P).avg f = p.avg (fun s => (P s).avg f) := by
  change (∑ t, p.avg (fun s => (P s).val t) * f t) = _
  simp only [← Law.mul_right,← p.sum univ (fun t s => (P s).val t * f t)]
  rfl

theorem chain_limit {l : Filter Z} {u : Z → Law S} {v : Z → S → Law S}
    (hu : Tendsto u l (𝓝 p)) (hv : ∀ s, Tendsto (fun k => v k s) l (𝓝 (P s))) :
    Tendsto (fun k => (u k).chain (v k)) l (𝓝 (p.chain P)) :=
  tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun t =>
    Law.tendsto hu (fun s => Law.tendsto_coord (hv s) t))

def On (p : Law S) (B : Set S) := ∀ s, 0 < p.val s → s ∈ B

theorem On.limit {l : Filter Z} [l.NeBot] {u : Z → Law S} (hu : Tendsto u l (𝓝 p))
    (h : ∀ᶠ k in l, (u k).On B) : p.On B := by
  intro s hs
  obtain ⟨k,hk,hp⟩ := (h.and ((tendsto_coord hu s).eventually (lt_mem_nhds hs))).exists
  exact hk s hp

theorem chain_on (p : Law S) (h : ∀ s, 0 < p.val s → (P s).On B) : (p.chain P).On B := by
  intro t ht
  obtain ⟨s,hs,hh⟩ := (positive_avg (fun s => (P s).nn t)).mp ht
  exact h s hs _ hh

theorem On.avg (h : p.On B) {f : S → ℝ} {c : ℝ} (hf : ∀ t ∈ B, f t = c) : p.avg f = c :=
  (p.cong (g:=fun _ => c) (fun t ht => hf t (h t ht))).trans (p.const c)

theorem On.mono (h : p.On B) {D : Set S} (hd : B ⊆ D) : p.On D :=
  fun _ ht => hd (h _ ht)

def chart (p : Law S) : SG.Embedding (Law S) S where
  put q := q.val
  get y := p.retract (fun i => clamp (y i))
  forward := continuous_subtype_val
  back := (continuous_retract p).comp (continuous_pi fun i => clamp_continuous.comp (continuous_apply i))
  inverse := by
    intro q
    change p.retract (fun i => clamp (q.embed i).val) = _
    simp only [clamp_in,retract_embed]
  bounds := fun q i => ⟨q.nn _,q.le_one _⟩

theorem invariant (p : Law S) (P : S → Law S) : ∃ q : Law S, q.chain P = q := by
  have hc : Continuous (fun q : Law S => q.chain P) :=
    continuous_iff_continuousAt.mpr fun _ => chain_limit tendsto_id (fun _ => tendsto_const_nhds)
  obtain ⟨x,hx,_⟩ := p.chart.index_exists (A:=fun _ => True) hc
    (by rw [p.chart.index_full hc p]; exact one_ne_zero)
  exact ⟨x,hx⟩

def uniformOn (B : Set S) (h : B.Nonempty) : Law S :=
  normalize (fun s => if s ∈ B then 1 else 0) (fun _ => by dsimp only; split <;> simp)
    (by
      obtain ⟨s,hs⟩ := h
      exact sum_pos' (fun _ _ => by split <;> simp) ⟨s,mem_univ _,by simp [hs]⟩)

theorem uniform_on (B : Set S) (h : B.Nonempty) : (uniformOn B h).On B := by
  intro s hs
  by_contra hn
  simp [uniformOn,normalize,hn] at hs

end SG.Law
