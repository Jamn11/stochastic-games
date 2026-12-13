import GameTheory.Occupation.Chain

/-! Restart chains, including uniqueness of the invariant law at a
strictly positive restart probability. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG.Law
variable {S Z : Type} [Fintype S] {B : Set S} {p q e : Law S} {P : S → Law S}
  {l : ℝ}

def reset (B : Set S) (e : Law S) (s : S) := if s ∈ B then dirac s else e

def renew (P : S → Law S) (B : Set S) (e : Law S) (l : ℝ)
    (hl : l ∈ Icc (0:ℝ) 1) (p : Law S) :=
  ((p.chain P).chain (reset B e)).mix e l hl

def Restarts (p : Law S) (P : S → Law S) (B : Set S) (e : Law S) (l : ℝ) :=
  ∀ f : S → ℝ, p.avg f = (1-l)*(p.chain P).avg (fun t => (reset B e t).avg f) + l*e.avg f

theorem mix_limit {L : Filter Z} {x y : Z → Law S} {u : Z → ℝ}
    (hu : Tendsto u L (𝓝 l)) (hu' : ∀ k, u k ∈ Icc (0:ℝ) 1) (hl : l ∈ Icc (0:ℝ) 1)
    (hx : Tendsto x L (𝓝 p)) (hy : Tendsto y L (𝓝 q)) :
    Tendsto (fun k => (x k).mix (y k) (u k) (hu' k)) L (𝓝 (p.mix q l hl)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro s
  exact (((tendsto_const_nhds (x:=(1:ℝ))).sub hu).mul (tendsto_coord hx s)).add
    (hu.mul (tendsto_coord hy s))

theorem renew_limit {L : Filter Z} {x : Z → Law S} {v : Z → S → Law S}
    (hl : l ∈ Icc (0:ℝ) 1) (B : Set S) (e : Law S)
    (hx : Tendsto x L (𝓝 p)) (hv : ∀ s, Tendsto (fun k => v k s) L (𝓝 (P s))) :
    Tendsto (fun k => renew (v k) B e l hl (x k)) L (𝓝 (renew P B e l hl p)) :=
  mix_limit tendsto_const_nhds (fun _ => hl) hl
    (chain_limit (chain_limit hx hv) (fun _ => tendsto_const_nhds)) tendsto_const_nhds

theorem renew_exists (P : S → Law S) (B : Set S) (e : Law S) (hl : l ∈ Icc (0:ℝ) 1) :
    ∃ p, renew P B e l hl p = p := by
  have hc : Continuous (renew P B e l hl) :=
    continuous_iff_continuousAt.mpr fun _ => renew_limit hl B e tendsto_id
      (fun _ => tendsto_const_nhds)
  obtain ⟨x,hx,_⟩ := e.chart.index_exists (A:=fun _ => True) hc
    (by rw [e.chart.index_full hc e]; exact one_ne_zero)
  exact ⟨x,hx⟩

theorem renew_restarts {hl : l ∈ Icc (0:ℝ) 1} (h : renew P B e l hl p = p) :
    p.Restarts P B e l := by
  intro f
  have hh := congrArg (fun q : Law S => q.avg f) h
  dsimp only [renew] at hh
  rw [mix_avg,chain_avg] at hh
  exact hh.symm

theorem Restarts.on (h : p.Restarts P B e l) (he : e.On B) : p.On B := by
  intro t ht
  by_contra hn
  let f := fun s : S => if s = t then (1:ℝ) else 0
  have hf : e.avg f = 0 := he.avg fun s hs => if_neg (fun (heq : s = t) => hn (heq ▸ hs))
  have hr (s) : (reset B e s).avg f = 0 := by
    by_cases hs : s ∈ B
    · rw [reset,if_pos hs,dirac_avg]
      exact if_neg (fun (heq : s = t) => hn (heq ▸ hs))
    rw [reset,if_neg hs,hf]
  have hp := h f
  simp only [hr,Law.const,hf,mul_zero,add_zero] at hp
  exact ht.ne' (by simpa [f,avg] using hp)

theorem Restarts.unique (h : p.Restarts P B e l) (h' : q.Restarts P B e l)
    (hl : l ∈ Ioc (0:ℝ) 1) : p = q := by
  let K := Icc (0:S → ℝ) 1
  let d := fun f : S → ℝ => p.avg f - q.avg f
  have hc : Continuous d := (continuous_avg continuous_const (fun b => continuous_apply b)).sub
    (continuous_avg continuous_const (fun b => continuous_apply b))
  obtain ⟨f,hf,hm⟩ := (show IsCompact K from isCompact_Icc).exists_isMaxOn
    ⟨0,le_rfl,fun _ => zero_le_one⟩ hc.continuousOn
  let g (s) := (P s).avg (fun t => (reset B e t).avg f)
  have hg : g ∈ K := by
    have hh (s) : g s ∈ Icc (0:ℝ) 1 :=
      (P s).range fun t => (reset B e t).range fun u => ⟨hf.1 u,hf.2 u⟩
    exact ⟨fun s => (hh s).1,fun s => (hh s).2⟩
  have he : d f = (1-l)*d g := by
    unfold d
    rw [h f,h' f,chain_avg,chain_avg]
    unfold g
    ring
  have hle : d f ≤ 0 := by
    have ht : d g ≤ d f := hm hg
    have h' := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hl.2)
    exact le_of_mul_le_mul_left (by linarith : l*d f ≤ l*0) hl.1
  apply le_equal
  intro t
  let k := fun s : S => if s = t then (1:ℝ) else 0
  have hk : k ∈ K := by
    constructor <;> intro s <;> simp [k] <;> split <;> norm_num
  have ht : d k ≤ 0 := (hm hk).trans hle
  simpa [d,k,avg,sub_nonpos] using ht

end SG.Law
