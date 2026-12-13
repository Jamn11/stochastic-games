import GameTheory.Curvature.Offer

/-! Centered successor indicators and the conditional variation of one
player's action. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {x : Profile A}
  {η : ℝ} {C : Smoothing I η} {v y : I → ℝ} {i : I}

structure UpperLine (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (s : S) (y v : I → ℝ) : Prop where
  obs : G.Obstruction T η
  live : D ⊆ Tᶜ
  mem : s ∈ D
  box : G.InAll D η y
  agree : G.Agrees T C D y
  nz : v ≠ 0
  line : Ceiling (G.W T C s) y v

variable [∀ i, Nonempty (A i)]

theorem UpperLine.successor (h : G.UpperLine T C D s y v)
    (hx : G.Stays D s x) (ht : G.Cap s η y x) {a : Joint A}
    (ha : 0 < (joint x).val a) : (G.q s a).Deterministic := by
  apply Law.deterministic_of_center
  intro f hf t ht'
  let Z := fun o : Joint A × S => if o.1 = a then f o.2 else 0
  have hz (u : Profile A) : (G.outcome s u).avg Z = 0 := by
    rw [outcome_avg,← (joint u).const 0]
    apply Law.cong
    intro b _
    by_cases hb : b = a
    · subst b; simpa only [Z,if_true] using hf
    simp [Z,hb]
  have hn : G.Neutral s x Z v := fun j b _ => by rw [hz,zero_mul]
  have hl : G.Legal D G.level y (η/2) s x := ⟨hx,ht.test h.obs.pos.le⟩
  have he := hl.neutral h.obs h.live h.mem h.box h.agree h.nz h.line (hz x) hn
    (a,t) (G.outcome_pos.mpr ⟨ha,ht'⟩)
  simpa only [Z,if_true] using he

theorem UpperLine.action (h : G.UpperLine T C D s y v)
    (hx : G.Legal D G.level y (η/2) s x) (hi : v i = 0) :
    (x i).Deterministic := by
  apply Law.deterministic_of_center
  intro f hf b hb
  let Z := fun o : Joint A × S => f (o.1 i)
  have hz : (G.outcome s x).avg Z = 0 := (G.outcome_marginal s x i f).trans hf
  have hn : G.Neutral s x Z v := by
    intro j c _
    by_cases he : i = j
    · subst j; rw [hi,mul_zero]
    unfold Z
    rw [G.outcome_marginal,force,update_of_ne he,hf,zero_mul]
  obtain ⟨a,ha,he⟩ := supported_action hb
  obtain ⟨t,ht⟩ := (G.q s a).exists_pos
  rw [← he]
  exact hx.neutral h.obs h.live h.mem h.box h.agree h.nz h.line hz hn
    (a,t) (G.outcome_pos.mpr ⟨ha,ht⟩)

theorem UpperLine.alone (h : G.UpperLine T C D s y v)
    (hx : G.Stays D s x) (ht : G.Cap s η y x) (hi : v i = 0) :
    G.Alone D s x i := by
  intro b hb
  obtain ⟨a,_⟩ := (joint x).exists_pos
  let c := update a i b
  have he : replaceAt x c {i} = force x i b := by rw [replace_single]; simp [c]
  obtain ⟨r,hr,hh⟩ := (((pulse_zero x c {i}).eventually
    (Test.near ht (by linarith [h.obs.pos] : η/8 < η/2))).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hl : G.Legal D G.level y (η/2) s (pulse x c {i} r) := by
    refine ⟨Stays.pulse (Ioo_subset_Icc_self hh) ?_,hr⟩
    intro K hk
    by_cases hh' : K = {i}
    · rw [hh',he]; exact hb
    rw [Finset.ssubset_singleton_iff.mp (Finset.ssubset_iff_subset_ne.mpr ⟨hk,hh'⟩),replace_empty]
    exact hx
  have hu := pulse_extends x c {i} hh
  rw [he] at hu
  apply Law.eq_dirac_of_support
  exact fun d hd => h.action hl hi d (hu.1 _ _ hd) b (hu.2 _ _ (by simp [force]))

end SG.Game
