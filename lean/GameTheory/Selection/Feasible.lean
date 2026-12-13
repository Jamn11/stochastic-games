import GameTheory.Local.MarkNear
import GameTheory.Components.Rectangle

/-! Comparison gains. The notation 'change' denotes H in the selection
section, and V uses the original limiting security vector. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] (G : Game S A) {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x : Profile A} {i : I} {b : A i} {q : Law S} {h η : ℝ} {l : Filter Z}

def change (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (x : Profile A) :=
  G.earn s x (fill D v z) - v

def V (s : S) (x : Profile A) := G.earn s x G.level - G.level s

structure Feasible (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (x : Profile A) : Prop where
  stays : G.Stays D s x
  best : ∀ i b, G.change D s v z (force x i b) i ≤ 0

structure Deter (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (x : Profile A) : Prop where
  stays : G.Stays D s x
  strict : ∀ i b, ¬G.Stays D s (force x i b) → G.change D s v z (force x i b) i < 0

def Eligible (D : Set S) (s : S) (x : Profile A) (i : I) :=
  (∀ b, G.V s (force x i b) i ≤ 0) ∧
    ∀ b, ¬ G.Stays D s (force x i b) → G.V s (force x i b) i < 0

def Guarded (s : S) (x : Profile A) (i : I) :=
  G.V s x i = 0 ∧ ∀ j, j ≠ i → ∀ b, 0 ≤ G.V s (force x j b) i

theorem leave_limit (D : Set S) (s : S) {y : Z → Profile A} (hx : Tendsto y l (𝓝 x)) :
    Tendsto (fun k => G.leave D s (y k)) l (𝓝 (G.leave D s x)) :=
  Law.tendsto_fixed (G.trans_limit s hx) _

theorem leave_unit (D : Set S) (s : S) (x : Profile A) : G.leave D s x ∈ Icc (0:ℝ) 1 :=
  (G.trans s x).rate_unit _

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem fill_limit (D : Set S) {w : Z → I → ℝ} {u : Z → S → I → ℝ}
    (hv : Tendsto w l (𝓝 v)) (hz : Tendsto u l (𝓝 z)) :
    Tendsto (fun k => fill D (w k) (u k)) l (𝓝 (fill D v z)) := by
  apply tendsto_pi_nhds.mpr
  intro t
  by_cases ht : t ∈ D
  · simpa only [fill_in ht] using hv
  simp only [fill_out ht]
  exact tendsto_pi_nhds.mp hz t

theorem change_limit (D : Set S) (s : S) {w : Z → I → ℝ} {u : Z → S → I → ℝ}
    {y : Z → Profile A} (hv : Tendsto w l (𝓝 v)) (hz : Tendsto u l (𝓝 z))
    (hx : Tendsto y l (𝓝 x)) :
    Tendsto (fun k => G.change D s (w k) (u k) (y k)) l (𝓝 (G.change D s v z x)) :=
  (G.earn_limit s hx (fill_limit _ hv hz)).sub hv

theorem V_limit (s : S) {y : Z → Profile A} (hx : Tendsto y l (𝓝 x)) :
    Tendsto (fun k => G.V s (y k)) l (𝓝 (G.V s x)) :=
  (G.earn_limit s hx tendsto_const_nhds).sub_const _

theorem change_avg (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (x : Profile A) (i j : I) :
    (x i).avg (fun b => G.change D s v z (force x i b) j) = G.change D s v z x j := by
  simp only [change,Pi.sub_apply,earn,Law.sub,Law.const]
  rw [← trans_expand]

theorem V_avg (s : S) (x : Profile A) (i j : I) :
    (x i).avg (fun b => G.V s (force x i b) j) = G.V s x j := by
  simp only [V,Pi.sub_apply,earn,Law.sub,Law.const]
  rw [← trans_expand]

variable {G}

theorem Stays.zero (hs : G.Stays D s x) (v : I → ℝ) (z : S → I → ℝ) :
    G.change D s v z x = 0 := sub_eq_zero.mpr (hs.earn (fun _ ht => fill_in ht))

theorem depart_change (hp : (G.trans s x).Depart D h q) (v : I → ℝ) (z : S → I → ℝ) :
    G.change D s v z x = h • (q.vector z - v) := by
  change (G.trans s x).vector (fill D v z) - v = _
  rw [hp.earn,add_sub_cancel_left]

theorem feasible_iff : G.Feasible D s v z x ↔ G.Stays D s x ∧ G.Nash s x (fill D v z) := by
  constructor
  · intro h
    refine ⟨h.stays, fun j a => ?_⟩
    rw [h.stays.earn (v := v) (fun _ ht => fill_in ht)]
    exact sub_nonpos.mp (h.best j a)
  rintro ⟨hs,hn⟩
  refine ⟨hs,fun j a => sub_nonpos.mpr ?_⟩
  exact (hn j a).trans_eq (congrFun (hs.earn (fun _ ht => fill_in ht)) j)

theorem Deter.feasible (h : G.Deter D s v z x) : G.Feasible D s v z x := by
  refine ⟨h.stays,fun j a => ?_⟩
  by_cases he : G.Stays D s (force x j a)
  · simp only [he.zero,Pi.zero_apply,le_refl]
  exact (h.strict j a he).le

theorem feasible_closed (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) :
    IsClosed {x | G.Feasible D s v z x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬G.Feasible D s v z x at hx
  by_cases hs : G.Stays D s x
  · have hh : ¬∀ i b, G.change D s v z (force x i b) i ≤ 0 := fun h => hx ⟨hs,h⟩
    push_neg at hh
    obtain ⟨i,b,hb⟩ := hh
    have ht := tendsto_pi_nhds.mp (G.change_limit D s (tendsto_const_nhds (x:=v))
      (tendsto_const_nhds (x:=z)) (force_limit (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)) i b)) i
    filter_upwards [ht.eventually (lt_mem_nhds hb)] with y hy
    exact fun hf => hy.not_le (hf.best i b)
  filter_upwards [(G.stays_closed D s).isOpen_compl.mem_nhds hs] with y hy
  exact fun hf => hy hf.stays

theorem Deter.near (h : G.Deter D s v z x) (hn : G.NoJoint D s x) :
    ∀ᶠ y in 𝓝 x, G.Stays D s y → G.Deter D s v z y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i b, ¬G.Stays D s (force x i b) →
      G.change D s v z (force y i b) i < 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro b
    by_cases hb : G.Stays D s (force x i b)
    · exact Eventually.of_forall fun _ hh => (hh hb).elim
    have ht := tendsto_pi_nhds.mp (G.change_limit D s (tendsto_const_nhds (x:=v))
      (tendsto_const_nhds (x:=z)) (force_limit (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)) i b)) i
    exact (ht.eventually (gt_mem_nhds (h.strict i b hb))).mono fun _ hh _ => hh
  filter_upwards [he,extends_near x] with y hy hyx
  exact fun hs => ⟨hs,fun i b hb => hy i b (fun hh => hb (hn.extend hs hyx hh))⟩

theorem feasible_part (he : ∀ x, G.Feasible D s v z x → G.Deter D s v z x ∧ G.NoJoint D s x) :
    Part (G.Stays D s) (G.Feasible D s v z) := by
  intro x _
  by_cases hf : G.Feasible D s v z x
  · obtain ⟨hd,hn⟩ := he _ hf
    exact (hd.near hn).mono fun _ hy hs => iff_of_true (hy hs).feasible hf
  filter_upwards [(G.feasible_closed D s v z).isOpen_compl.mem_nhds hf] with y hy
  exact fun _ => iff_of_false hy hf

end SG.Game
