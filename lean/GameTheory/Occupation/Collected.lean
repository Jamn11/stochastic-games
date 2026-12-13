import GameTheory.Occupation.Rare

/-! A limiting invariant distribution from restart laws.
This closes the no-merger branch once the terminal class and the
restriction inequality have been supplied. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T : Set S} {s : S}
  {x : S → Profile A} {v : I → ℝ} {η w : ℝ} {C : Smoothing I η}
  {p e : Law S} {L : Filter Z} {u : Z → S → Profile A} {q : Z → Law S}

theorem matrix_limit (G : Game S A) (hu : Tendsto u L (𝓝 x)) (hq : Tendsto q L (𝓝 p)) :
    Tendsto (fun k => (q k).chain (G.matrix (u k))) L (𝓝 (p.chain (G.matrix x))) :=
  Law.chain_limit hq (fun s => G.trans_limit s (tendsto_pi_nhds.mp hu s))

theorem invariant_limit [L.NeBot] (hu : Tendsto u L (𝓝 x)) (hq : Tendsto q L (𝓝 p))
    (hi : ∀ᶠ k in L, G.Invariant (u k) (q k)) : G.Invariant x p := by
  intro f
  have hh := Law.tendsto_fixed (G.matrix_limit hu hq) f
  simp only [Law.chain_avg,matrix] at hh
  exact tendsto_nhds_unique hh ((Law.tendsto_fixed hq f).congr' (hi.mono fun _ he => (he f).symm))

theorem restart_limit [L.NeBot] (hu : Tendsto u L (𝓝 x)) (hq : Tendsto q L (𝓝 p))
    (hx : ∀ s ∈ B, G.Stays B s (x s)) (he : e.On B)
    {l : Z → ℝ} (hl : Tendsto l L (𝓝 0))
    (hr : ∀ᶠ k in L, (q k).Restarts (G.matrix (u k)) B e (l k)) :
    p.On B ∧ G.Invariant x p := by
  have hp := Law.On.limit hq (hr.mono fun _ h => h.on he)
  have hon : (p.chain (G.matrix x)).On B :=
    p.chain_on (fun s hs t ht => (hx s (hp s hs)).support ht)
  refine ⟨hp,fun f => ?_⟩
  let g := fun t => (Law.reset B e t).avg f
  have heq : (p.chain (G.matrix x)).avg g = (p.chain (G.matrix x)).avg f := by
    apply Law.cong
    intro t ht
    simp only [g,Law.reset,if_pos (hon t ht),Law.dirac_avg]
  have ht := ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub hl).mul
    (Law.tendsto_fixed (G.matrix_limit hu hq) g)).add (hl.mul_const (e.avg f))
  rw [sub_zero,one_mul,zero_mul,add_zero,heq,Law.chain_avg] at ht
  exact tendsto_nhds_unique (ht.congr' (hr.mono fun _ hh => (hh f).symm)) (Law.tendsto_fixed hq f)

def Collected (G : Game S A) (B : Set S) (x : S → Profile A) :=
  ∃ p : Law S, p.On B ∧ G.Invariant x p ∧ ∀ s ∈ B, ∀ i, G.level s i ≤ G.income x p i

theorem Collected.stays (h : G.Collected B x) (hb : G.ClassSet T B) (hx : G.Ready B x) :
    G.StaysSome T G.level := by
  obtain ⟨p,hp,hi,hr⟩ := h
  obtain ⟨s,hs⟩ := hb.nonempty
  refine ⟨B,hb.live,G.income x p,hb.nonempty,fun e he =>
    (hb.comm s hs e he).weaken (fun i => add_le_add (hr s hs i) le_rfl),
    x,p,hp,hi,fun t ht => ⟨hx.stays _ ht,test_iff.mpr ?_⟩,fun _ => rfl⟩
  intro i b
  rw [add_zero]
  exact (sub_nonpos.mp ((hx.eligible t ht i).1 b)).trans (hr t ht i)

variable [∀ i, Nonempty (A i)] {u : ℝ → S → Profile A}

theorem Global.collected (g : G.Global T C v x u) (h : G.Bottom T C v w)
    (H : G.Obstruction T η) (hg : G.Generic T C) (hc : G.Pool T B)
    (hx : G.Ready B x) (hd : G.Ranking B Tᶜ x) : G.Collected B x := by
  let q := fun t => hc.law t (u t)
  obtain ⟨p,hp⟩ := vanish_limit q
  let Y := fun t s => if s ∈ B then u t s else x s
  have hy : Tendsto Y vanish (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro s
    by_cases hs : s ∈ B
    · simp only [Y,if_pos hs]
      exact (g _ (hc.live hs)).conv
    simp only [Y,if_neg hs]
    exact tendsto_const_nhds
  have hv : ∀ᶠ t in vanish, (q t).Restarts (G.matrix (Y t)) B (Law.uniformOn B hc.nonempty)
      (G.schedule t) := by
    filter_upwards [scheduled H.bounded.normal] with t ht
    have hr : (q t).Restarts (G.matrix (u t)) B (Law.uniformOn B hc.nonempty) (G.schedule t) :=
      Law.occupation_restarts _ _ _ ht.unit
    intro f
    rw [hr f,Law.chain_avg,Law.chain_avg]
    congr 2
    apply Law.cong
    intro s hs
    simp only [matrix,Y,if_pos (hc.support ht (u t) s hs)]
  obtain ⟨hon,hi⟩ := restart_limit hy hp hx.stays (Law.uniform_on _ _) (schedule_limit
    H.bounded.normal) hv
  refine ⟨p,hon,hi,fun s hs i => ?_⟩
  obtain ⟨e,he,he'⟩ := g.earnings h H hg hc hs hx hd
  have ht := tendsto_pi_nhds.mp (G.income_limit hy hp) i
  have hl := he.const_sub (G.level s i)
  rw [sub_zero] at hl
  apply le_of_tendsto_of_tendsto hl ht
  filter_upwards [he',scheduled H.bounded.normal] with t hh ht
  apply (hh i).trans_eq
  apply Law.cong
  intro y hy
  simp only [Y,if_pos (hc.support ht (u t) y hy)]

end SG.Game
