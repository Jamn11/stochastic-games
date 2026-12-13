import GameTheory.Local.Shift

/-! One-stage Nash equilibria respect the smaller boxes. Their
smoothed costs decrease strictly in the presence of terminal mass or
a nonconstant vector of destination promises. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
open Moment
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {T D : Set S} {η w : ℝ} {s t : S} {x : Profile A}
  {z : S → I → ℝ} {v : I → ℝ} {C : Smoothing I η}

structure Prices (G : Game S A) (T : Set S) (η : ℝ) (z : S → I → ℝ) : Prop where
  final : ∀ t ∈ T, z t = G.level t
  live : ∀ t ∉ T, z t ∈ G.innerBox t η

def constant (G : Game S A) (T : Set S) (v : I → ℝ) (t : S) :=
  if t ∈ T then G.level t else v

theorem Bottom.prices (h : G.Bottom T C v w) : G.Prices T η (G.constant T v) := by
  exact ⟨fun _ ht => if_pos ht,fun t ht => by simp only [constant,if_neg ht,h.member t ht]⟩

theorem Prices.floor (h : G.Prices T η z) (hη : 0 ≤ η) (t : S) (i : I) :
    G.level t i ≤ z t i + η/8 := by
  by_cases ht : t ∈ T
  · rw [h.final t ht]; linarith
  exact Obstruction.inner_floor (h.live t ht) i

theorem Prices.compare (h : G.Prices T η z) (hη : 0 ≤ η) (s : S) (x : Profile A)
    (i : I) (b : A i) : G.compare s x G.level i b ≤ G.compare s x z i b + η/8 := by
  unfold Game.compare earn
  rw [← (G.trans s (force x i b)).const (η/8),← Law.add]
  exact Law.mono _ fun t => h.floor hη t i

theorem Nash.test (h : G.Nash s x z) (hz : G.Prices T η z) (hη : 0 ≤ η) :
    G.Test G.level s x (G.earn s x z) (η/8) :=
  test_iff.mpr fun i b => (hz.compare hη s x i b).trans (add_le_add (h i b) le_rfl)

variable [∀ i, Nonempty (A i)]

theorem Prices.upper (h : G.Prices T η z) (H : G.Obstruction T η) (t : S) (i : I) :
    z t i ≤ 7/8 := by
  by_cases ht : t ∈ T
  · rw [h.final _ ht]; exact (H.inner_level t).2 i
  exact (h.live t ht).2 i

theorem Nash.inner (h : G.Nash s x z) (H : G.Obstruction T η) (hz : G.Prices T η z) :
    G.earn s x z ∈ G.innerBox s η := by
  constructor
  · intro i
    obtain ⟨b,hb⟩ := lower_level H.bounded.normal s x i
    exact sub_le_iff_le_add.mpr (hb.trans (h.test hz H.pos.le i b))
  exact fun i => Law.upper _ fun t => hz.upper H t i

theorem Nash.funded (h : G.Nash s x z) (H : G.Obstruction T η) (hz : G.Prices T η z) :
    G.Funded T η s x z := by
  have h₀ (i) (b) (hb : 0 < (x i).val b) : G.scores s x z i b = 0 :=
    sub_eq_zero.mpr (h.support i hb)
  refine ⟨hz.final,fun t _ ht => inner_room (hz.live t ht) H.pos.le,
    inner_room (h.inner H hz) H.pos.le,?_,?_,?_⟩
  · exact fun i b => (h.test hz H.pos.le i b).trans
      (add_le_add le_rfl (by linarith [H.pos]))
  · intro i b hb
    rw [h₀ i b hb,abs_zero]; exact H.pos.le
  intro i
  apply (x i).upper_pos
  intro b hb
  rw [h₀ i b hb,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (G.energy_nn _ _ _ _)

theorem Nash.transfer (h : G.Nash s x z) (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∉ T) (hz : G.Prices T η z) :
    G.Transfer T C s (G.earn s x z) (G.trans s x) id z :=
  (h.funded H hz).transfer H C hs

theorem Bottom.nash (h : G.Bottom T C v w) (H : G.Obstruction T η)
    (hs : s ∉ T) (he : G.Nash s x (G.constant T v)) :
    G.Stays Tᶜ s x ∧ G.earn s x (G.constant T v) = v := by
  have hh := he.transfer H C hs h.prices
  have hu : G.Stays Tᶜ s x := G.stays_iff.mpr fun t ht =>
    (hh.rigid H.pos h.lower (fun a _ ha => by
      simp only [id_eq] at ha ⊢
      rw [constant,if_neg ha,h.value a ha])
      (h.least s hs _ (he.inner H h.prices)) ht).1
  exact ⟨hu,hu.earn (fun t ht => if_neg ht)⟩

end SG.Game
