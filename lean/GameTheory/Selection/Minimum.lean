import GameTheory.Selection.Gap

/-! Isolation of staying equilibria at a local minimum, and strict
descent for binding and joint exits. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x : Profile A} {i : I} {η w : ℝ} {C : Smoothing I η} {B : Set (Joint A)}

def LocalMin (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (v : I → ℝ) :=
  ∀ᶠ y in 𝓝 v, y ∈ G.innerBox s η → G.W T C s v ≤ G.W T C s y

def Critical (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (v : I → ℝ) :=
  Constrained (G.W T C s) (fun i => G.level s i - η/8) (fun _ => 7/8) v

structure Site (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (v : I → ℝ) (z : S → I → ℝ) : Prop where
  obs : G.Obstruction T η
  live : D ⊆ Tᶜ
  mem : s ∈ D
  box : G.InAll D η v
  prices : G.Prices T η z
  equal : ∀ t ∈ D, G.W T C t v = G.W T C s v
  cheap : ∀ t ∉ T, t ∉ D → G.W T C t (z t) < G.W T C s v

structure Pit (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (v : I → ℝ) (z : S → I → ℝ) : Prop extends G.Site T C D s v z where
  margin : G.Margin D η z
  least : G.LocalMin T C s v

theorem Bottom.pit (h : G.Bottom T C v w) (H : G.Obstruction T η) (hs : s ∉ T) :
    G.Pit T C Tᶜ s v (G.constant T v) := by
  refine ⟨⟨H,Set.Subset.rfl,hs,h.member,h.prices,
    fun t ht => (h.value t ht).trans (h.value s hs).symm,fun t ht h' => (h' ht).elim⟩,?_,?_⟩
  · intro t ht i
    have ht' : t ∈ T := by_contra ht
    rw [h.prices.final t ht']
    linarith [H.pos]
  exact Eventually.of_forall fun _ hy => (h.value s hs).trans_le (h.least s hs _ hy)

theorem Site.filled (h : G.Site T C D s v z) : G.Prices T η (fill D v z) :=
  h.prices.fill h.live h.box

theorem Site.cap (h : G.Site T C D s v z) (hf : G.Feasible D s v z x) : G.Cap s η v x :=
  hf.cap h.obs.pos.le h.live h.box h.prices

theorem Site.upper (h : G.Site T C D s v z) (t : S) (ht : t ∉ T) :
    G.W T C t (fill D v z t) ≤ G.W T C s v := by
  by_cases he : t ∈ D
  · rw [fill_in he,h.equal _ he]
  rw [fill_out he]
  exact (h.cheap t ht he).le

theorem Site.rigid (h : G.Site T C D s v z) (t : S) (ht : t ∉ T)
    (he : G.W T C t (fill D v z t) = G.W T C s v) : t ∈ D := by
  by_contra hn
  rw [fill_out hn] at he
  exact (h.cheap t ht hn).ne he

variable [∀ i, Nonempty (A i)]

theorem LocalMin.critical (h : G.LocalMin T C s v) (H : G.Obstruction T η)
    (hv : v ∈ G.innerBox s η) : G.Critical T C s v :=
  constrained ((H.regular C s).differentiable (by norm_num) v) hv h

theorem Pit.critical (h : G.Pit T C D s v z) : G.Critical T C s v :=
  h.least.critical h.obs (h.box s h.mem)

theorem Site.stays (h : G.Site T C D s v z) (hn : G.Nash s x (fill D v z))
    (he : G.W T C s v ≤ G.W T C s (G.earn s x (fill D v z))) : G.Stays D s x := by
  have ht := hn.transfer h.obs C (h.live h.mem) h.filled
  apply G.stays_iff.mpr
  intro t hp
  have hr := ht.rigid h.obs.pos (h.obs.lower C (h.live h.mem) (h.box s h.mem))
    (fun t _ hh => h.upper t hh) he hp
  exact h.rigid t hr.1 hr.2.2

theorem Pit.part (h : G.Pit T C D s v z) :
    Part (fixed (G.stageMap s (fill D v z))) (G.Stays D s) := by
  intro x _
  by_cases hs : G.Stays D s x
  · have ht : Tendsto (fun y => G.earn s y (fill D v z)) (𝓝 x) (𝓝 v) := by
      have he := G.earn_limit s (tendsto_id : Tendsto id (𝓝 x) (𝓝 x))
        (tendsto_const_nhds (x:=fill D v z))
      rw [hs.earn (v := v) (fun _ hh => fill_in hh)] at he
      exact he
    filter_upwards [ht.eventually h.least] with y hy
    intro hf
    have hn := G.stage_fixed.mp hf
    exact iff_of_true (h.stays hn (hy (hn.inner h.obs h.filled))) hs
  filter_upwards [(G.stays_closed D s).isOpen_compl.mem_nhds hs] with y hy
  exact fun _ => iff_of_false hy hs

theorem Pit.cell (h : G.Pit T C D s v z) (hb : G.Cell D s B) :
    Part (fixed (G.stageMap s (fill D v z))) (Fits B) :=
  (h.part.localize (fun x hx => hb.part x hx.2 |>.mono fun _ he hy => he hy.2)).congr
    (fun _ _ => ⟨And.right,fun hf => ⟨hb.stays hf,hf⟩⟩)

theorem Site.descent (h : G.Site T C D s v z) (hx : G.Cap s η v x)
    {J : Finset I} {a : Joint A} (he : G.Exit D s x J a)
    (hm : G.Matches s x J a (fill D v z) v) :
    fderiv ℝ (G.W T C s) v (G.change D s v z (replaceAt x a J)) < 0 := by
  have hd := he.at_inner he.departs h.obs C h.live h.mem (fun _ ht => fill_in ht)
    h.filled (hx.test h.obs.pos.le) hm h.equal
  have hh := hd.strict h.obs.pos (h.obs.lower C (h.live h.mem) (h.box s h.mem))
    (fun t _ ht => h.upper t ht) (by
      intro hall
      obtain ⟨t,ht⟩ := ((G.trans s (replaceAt x a J)).outside D).exists_pos
      exact he.departs.out t ht (h.rigid t (hall t ht).1 (hall t ht).2.2))
  rw [Law.vector_fill he.departs.out] at hh
  rw [depart_change he.departs,map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg he.departs.pos hh

end SG.Game
