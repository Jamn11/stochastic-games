import GameTheory.Index.Compact

/-! Additivity, homotopy invariance and normalization of the weighted
count. The weight may be discontinuous away from fixed points. -/
noncomputable section
open Set Filter Function Topology Metric
open scoped Classical
namespace SG.Embedding
open Cubical
variable {V X P : Type} [Fintype V] [TopologicalSpace X] [MetricSpace P]
  (e : SG.Embedding X V)

def images (f : X → X) (n : ℕ) (x : Node V) := e.put (f (e.get (Cubical.point n x.1)))
def weights (w : X → ℝ) (n : ℕ) (x : Node V) := w (e.get (Cubical.point n x.1))

def raw (f : X → X) (w : X → ℝ) : Counts :=
  ↑(fun n : ℕ => total (e.images f n) n (e.weights w n) false)

theorem raw_zero (f : X → X) : e.raw f (fun _ => 0) = 0 := by
  unfold raw
  change _ = ((fun _ : ℕ => (0:ℝ)) : Counts)
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => by simp [total,density,factor,weights]

theorem raw_one (x : X) : e.raw (fun _ => x) (fun _ => 1) = 1 := by
  unfold raw
  change _ = ((fun _ : ℕ => (1:ℝ)) : Counts)
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => normalized (e.put x) n

theorem raw_add (f : X → X) (w u : X → ℝ) :
    e.raw f (fun x => w x + u x) = e.raw f w + e.raw f u := by
  unfold raw
  rw [← Germ.coe_add]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro n
  have h : Bounded (e.images f n) := fun _ _ => e.bounds _ _
  have hh := (density_sum h n (e.weights w n) false).add (density_sum h n (e.weights u n) false)
  apply HasSum.tsum_eq
  apply hh.congr_fun
  intro x
  simp [density,factor,weights,add_mul]

variable {F : P → X → X} {w : P → X → ℝ}

theorem raw_close {d : ℝ}
    (h : ∀ p : P, ∀ y ∈ Icc (fun _ : V => (-1:ℝ)) (fun _ => 1), Cover e F w (ball (p,y) d))
    (p q : P) (hp : dist q p < d) : e.raw (F p) (w p) = e.raw (F q) (w q) := by
  have hd := dist_nonneg.trans_lt hp
  unfold raw
  apply Germ.coe_eq.mpr
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)]
    with n hn
  let b : Bool → P := fun t => if t then q else p
  let r := fun x : Node V => (b x.2,Cubical.point n x.1)
  let a := fun x : Node V => e.images (F (b x.2)) n x
  let u := fun x : Node V => e.weights (w (b x.2)) n x
  have ha : Bounded a := fun _ _ => e.bounds _ _
  refine (total_congr (a := e.images (F p) n) (b := a) (w := e.weights (w p) n)
    (u := u) (t := false) (t' := false) n (fun _ => rfl) (fun _ => rfl)).trans ?_
  refine (balance ha (n := n) (w := u) ?_).trans
    (total_congr (t' := false) n (fun _ => rfl) (fun _ => rfl))
  intro x
  by_cases hx : Range n x
  · have hy (y : Node V) (hc : Cube step (prism V) (x,false) y) :
        r y ∈ ball (p,Cubical.point n x) d := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      constructor
      · change dist (b y.2) p < d
        cases y.2 <;> simp [b,hp,hd]
      exact (hc.point_close n).trans_lt hn
    rcases h p _ (point_in hx) with ⟨c,hc⟩|⟨i,hi|hi⟩
    · exact Or.inl fun y h' => (hc (r y) (hy y h')).trans
        (hc (r (x,false)) (hy _ (Cube.base _ _ _))).symm
    · exact Or.inr ⟨i,mem_order _,1,fun y h' => if_pos (sub_pos.mp (hi _ (hy y h'))).le⟩
    exact Or.inr ⟨i,mem_order _,0,fun y h' => if_neg (sub_neg.mp (hi _ (hy y h'))).not_le⟩
  obtain ⟨i,c,hi⟩ := far_constant (x := (x,false)) ha hx (prism V)
  exact Or.inr ⟨i,mem_order _,c,hi⟩

theorem raw_homotopy [CompactSpace P] [PreconnectedSpace P]
    (hf : Continuous (fun z : P × X => F z.1 z.2)) (hw : Stable F w) (p q : P) :
    e.raw (F p) (w p) = e.raw (F q) (w q) := by
  obtain ⟨d,hd,h⟩ := cover_uniform e hf hw
  let U := {r : P | e.raw (F p) (w p) = e.raw (F r) (w r)}
  have hc : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      apply Metric.isOpen_iff.mpr
      intro r hr
      exact ⟨d,hd,fun t ht he => hr (he.trans (e.raw_close h r t ht).symm)⟩
    apply Metric.isOpen_iff.mpr
    intro r hr
    exact ⟨d,hd,fun t ht => Eq.trans (show e.raw (F p) (w p) = _ from hr)
      (e.raw_close h r t ht)⟩
  have hm : q ∈ U := (hc.eq_univ ⟨p,rfl⟩).symm ▸ mem_univ q
  exact hm

end SG.Embedding
