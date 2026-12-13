import GameTheory.Selection.Discount

/-! The auxiliary comparisons used for selecting a representative.
At a floor add a fraction of H − V. Elsewhere turn the weight on H
on continuously as departure probability crosses [t, 2 t]. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG

def ramp (t p : ℝ) := min 1 (max 0 ((p-t)/t))

theorem ramp_unit (t p : ℝ) : ramp t p ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem ramp_zero {t p : ℝ} (ht : 0 < t) (hp : p ≤ t) : ramp t p = 0 := by
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) ht.le),
    min_eq_right zero_le_one]

theorem ramp_one {t p : ℝ} (ht : 0 < t) (hp : 2*t ≤ p) : ramp t p = 1 :=
  min_eq_left ((show (1:ℝ) ≤ (p-t)/t from (le_div_iff₀ ht).mpr (by linarith)).trans
    (le_max_right _ _))

namespace Game
variable {I S Z : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] (G : Game S A) [∀ i, Nonempty (A i)]
  {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y : Profile A} {i : I} {b : A i} {η α t l : ℝ} {C : Smoothing I η}

def peak (s : S) (x : Profile A) (i : I) := maximum (fun b => G.V s (force x i b) i)

def drive (η : ℝ) (s : S) (v : I → ℝ) (t : ℝ) (x : Profile A) (i : I) :=
  if G.Floor η s v i then t^4 else max (t^4) (Real.sqrt (G.peak s x i))

def guard (η : ℝ) (s : S) (v : I → ℝ) (t : ℝ) (x : Profile A) (i : I) (α : ℝ) :=
  Shield.compare i x (G.drive η s v t x i) (G.adv i α s)

def bonus (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η t : ℝ)
    (i : I) (y : Profile A) :=
  if G.Floor η s v i then (1-t)*(G.change D s v z y i - G.V s y i) else 0

def aux (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η t : ℝ) (x : Profile A)
    (i : I) (α : ℝ) (y : Profile A) :=
  G.guard η s v t x i α y + G.bonus D s v z η t i y

def key (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η t : ℝ) (x : Profile A)
    (i : I) (α : ℝ) (b : A i) :=
  let y := force x i b
  let r := if G.Floor η s v i then 0 else ramp t (G.leave D s y)
  let m := if G.Floor η s v i then 1 else t
  (1-r)*m*G.aux D s v z η t x i α y + r*G.change D s v z y i

def chooseMap (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η t : ℝ)
    (α : I → ℝ) (x : Profile A) :=
  adjust x (fun i b => G.key D s v z η t x i (α i) b + v i)

def Chooses (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ) (η t : ℝ)
    (α : I → ℝ) (x : Profile A) :=
  ∀ i b, G.key D s v z η t x i (α i) b ≤ (x i).avg (G.key D s v z η t x i (α i))

theorem chooses_fixed {α : I → ℝ} :
    G.chooseMap D s v z η t α x = x ↔ G.Chooses D s v z η t α x := by
  simp only [chooseMap,adjust_fixed,Law.add,Law.const,add_le_add_iff_right,Chooses]

omit [∀ i, Nonempty (A i)] in
theorem multi_bonus : Multi (G.bonus D s v z η t i) := by
  unfold bonus
  by_cases hf : G.Floor η s v i
  · simp only [if_pos hf]
    exact ((G.multi_change D s v z i).sub (G.multi_V s i)).mul _
  simp only [if_neg hf]
  exact Multi.const _

theorem multi_aux : Multi (G.aux D s v z η t x i α) :=
  (Shield.multi _ _ _ (G.multi_adv i α s) _).add G.multi_bonus

theorem drive_ge : t^4 ≤ G.drive η s v t x i := by
  unfold drive; split
  · exact le_rfl
  exact le_max_left _ _

theorem V_peak (s : S) (x : Profile A) (i : I) : G.V s x i ≤ G.peak s x i := by
  rw [← V_avg _ _ _ i]
  exact (x i).upper (le_maximum _)

theorem peak_limit {L : Filter Z} {y : Z → Profile A} (s : S)
    (hy : Tendsto y L (𝓝 x)) (i : I) :
    Tendsto (fun k => G.peak s (y k) i) L (𝓝 (G.peak s x i)) :=
  continuous_maximum.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr
    fun b => tendsto_pi_nhds.mp (G.V_limit s (force_limit hy i b)) i)

theorem drive_limit {L : Filter Z} {y : Z → Profile A} {u : Z → ℝ} (s : S)
    (hy : Tendsto y L (𝓝 x)) (hu : Tendsto u L (𝓝 t)) (i : I) :
    Tendsto (fun k => G.drive η s v (u k) (y k) i) L (𝓝 (G.drive η s v t x i)) := by
  unfold drive
  split_ifs
  · exact hu.pow _
  exact (hu.pow 4).max (G.peak_limit s hy i).sqrt

variable {G}
theorem peak_nn (hb : G.Normal) (s : S) (x : Profile A) (i : I) : 0 ≤ G.peak s x i := by
  obtain ⟨b,hh⟩ := V_nonneg hb s x i
  exact hh.trans (le_maximum (fun b => G.V s (force x i b) i) b)

theorem Eligible.peak_zero (he : G.Eligible D s x i) (hb : G.Normal) :
    G.peak s x i = 0 := le_antisymm (maximum_le he.1) (peak_nn hb s x i)

theorem Eligible.drive_zero (he : G.Eligible D s x i) (hb : G.Normal) (η : ℝ) (v : I → ℝ) :
    G.drive η s v 0 x i = 0 := by simp [drive,he.peak_zero hb]

theorem drive_pos (ht : 0 < t) : 0 < G.drive η s v t x i :=
  (pow_pos ht 4).trans_le G.drive_ge

theorem Floor.key (h : G.Floor η s v i) :
    G.key D s v z η t x i α b = G.aux D s v z η t x i α (force x i b) := by
  simp [Game.key,h]

theorem key_low (h : ¬ G.Floor η s v i) (ht : 0 < t) (hp : G.leave D s (force x i b) ≤ t) :
    G.key D s v z η t x i α b = t * G.aux D s v z η t x i α (force x i b) := by
  simp [key,h,ramp_zero ht hp]

theorem key_high (h : ¬ G.Floor η s v i) (ht : 0 < t)
    (hp : 2*t ≤ G.leave D s (force x i b)) :
    G.key D s v z η t x i α b = G.change D s v z (force x i b) i := by
  simp [key,h,ramp_one ht hp]

omit [∀ i, Nonempty (A i)] in
theorem Site.bonus_nn (h : G.Site T C D s v z) (ht : t ≤ 1) (i : I) (y : Profile A) :
    0 ≤ G.bonus D s v z η t i y := by
  unfold bonus
  split
  next h' => exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (h'.weak h.box h.prices h.obs.pos.le y))
  exact le_rfl

end Game
end SG
