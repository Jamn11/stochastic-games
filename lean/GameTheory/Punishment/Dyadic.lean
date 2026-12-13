import GameTheory.Punishment.Polynomial

/-! An elementary replacement for curve selection in the particular
positive polynomial ratios needed here. Sort finitely many integer
sequences on one subsequence, then take the differences of two dyadic
orders. Terms of strictly higher order along the resulting power curve
are negligible already at a sufficiently late sample. -/
noncomputable section
open Finset Filter Set Topology
open scoped Classical
namespace SG.Dyadic

theorem natural_subseq (f : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (StrictMono (f ∘ φ) ∨ ∀ n, f (φ n) = f (φ 0)) := by
  by_cases h : Tendsto f atTop atTop
  · obtain ⟨φ,hφ,hf⟩ := strictMono_subseq_of_tendsto_atTop h
    exact ⟨φ,hφ,Or.inl hf⟩
  have hf : ∃ y, ∃ᶠ n in atTop, f n = y := by
    by_contra hn
    apply h
    apply tendsto_atTop.mpr
    intro N
    have he : ∀ᶠ n in atTop, ∀ y ∈ Finset.range N, f n ≠ y :=
      (eventually_all_finite (Finset.range N).finite_toSet).mpr
        (fun y _ => not_frequently.mp (fun hy => hn ⟨y,hy⟩))
    exact he.mono fun n hh => le_of_not_gt (fun hs => hh _ (mem_range.mpr hs) rfl)
  obtain ⟨y,hy⟩ := hf
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop hy
  exact ⟨φ,hφ,Or.inr (fun n => (hf n).trans (hf 0).symm)⟩

theorem finite_subseq {B : Type} [Fintype B] (f : B → ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ b, StrictMono (f b ∘ φ) ∨ ∀ n, f b (φ n) = f b (φ 0) := by
  suffices ∀ F : Finset B, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ b ∈ F, StrictMono (f b ∘ φ) ∨ ∀ n, f b (φ n) = f b (φ 0) by
    obtain ⟨φ,hφ,h⟩ := this univ
    exact ⟨φ,hφ,fun b => h b (mem_univ _)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert b F _ ih =>
    obtain ⟨φ,hφ,h⟩ := ih
    obtain ⟨ψ,hψ,hb⟩ := natural_subseq (f b ∘ φ)
    refine ⟨φ ∘ ψ,hφ.comp hψ,fun c hc => ?_⟩
    rcases mem_insert.mp hc with rfl|hc
    · exact hb
    rcases h c hc with hm|hm
    · exact Or.inl (hm.comp hψ)
    exact Or.inr (fun n => (hm (ψ n)).trans (hm (ψ 0)).symm)

def half : ℝ := 1/2
theorem hp : 0 < half := by unfold half; norm_num
theorem h1 : half < 1 := by unfold half; norm_num

theorem dyadic_exists {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ n : ℕ, x ≤ half ^ n ∧ (0 < x → half ^ (n+1) ≤ x) := by
  rcases hx.1.eq_or_lt with h|h
  · exact ⟨0,by rw [← h,pow_zero]; exact zero_le_one,fun hp => (hp.ne h).elim⟩
  have hh := exists_pow_lt_of_lt_one h h1
  have hn := Nat.find_spec hh
  cases e : Nat.find hh with
  | zero => rw [e,pow_zero] at hn; exact (hn.not_le hx.2).elim
  | succ n =>
    rw [e] at hn
    exact ⟨n,le_of_not_gt (Nat.find_min hh (by omega)),fun _ => hn.le⟩

variable {J : Type} [Fintype J]

theorem order_add (k d a : J → ℕ) :
    order (fun j => k j + d j) a = order k a + order d a := by
  simp only [order,add_mul,sum_add_distrib]

theorem order_twice (k a : J → ℕ) : order (fun j => 2 * k j) a = 2 * order k a := by
  simp only [order,mul_assoc,mul_sum]

theorem direction {B : Type} [Fintype B] (d : ℕ → J → ℕ) (a : B → J → ℕ)
    (j₀ : J) (h₀ : Tendsto (fun n => d n j₀) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (k : J → ℕ), StrictMono φ ∧ 2 ≤ k j₀ ∧
      ∀ b c, order k (a c) < order k (a b) →
        ∀ n, 0 < n → n + order (d (φ n)) (a c) ≤ order (d (φ n)) (a b) := by
  let f : J ⊕ (B × B) → ℕ → ℕ := Sum.elim (fun j n => d n j)
    (fun z n => order (d n) (a z.1) - order (d n) (a z.2))
  obtain ⟨φ,hφ,hf⟩ := finite_subseq f
  have hm (b) : f b (φ 0) ≤ f b (φ 1) := by
    rcases hf b with h|h
    · exact (h Nat.zero_lt_one).le
    · exact (h 1).symm.le
  let g := fun j => d (φ 1) j - d (φ 0) j
  have hg (j) : g j + d (φ 0) j = d (φ 1) j := Nat.sub_add_cancel (hm (.inl j))
  have hpos : 0 < g j₀ := by
    rcases hf (.inl j₀) with h|h
    · exact Nat.sub_pos_of_lt (h Nat.zero_lt_one)
    obtain ⟨n,hn⟩ := ((h₀.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop (d (φ 0) j₀))).exists
    exact (hn.ne (h n).symm).elim
  refine ⟨φ,fun j => 2*g j,hφ,by dsimp only; omega,fun b c hbc n hn => ?_⟩
  rw [order_twice,order_twice] at hbc
  have heq (x) : order g (a x) + order (d (φ 0)) (a x) = order (d (φ 1)) (a x) := by
    rw [← order_add,show (fun j => g j + d (φ 0) j) = d (φ 1) from funext hg]
  have h' : order (d (φ 0)) (a c) - order (d (φ 0)) (a b) ≤
      order (d (φ 1)) (a c) - order (d (φ 1)) (a b) := hm (.inr (c,b))
  have hh : f (.inr (b,c)) (φ 0) < f (.inr (b,c)) (φ 1) := by
    change order (d (φ 0)) (a b) - order (d (φ 0)) (a c) <
      order (d (φ 1)) (a b) - order (d (φ 1)) (a c)
    have := heq b
    have := heq c
    omega
  rcases hf (.inr (b,c)) with h|h
  · have hle : n ≤ order (d (φ n)) (a b) - order (d (φ n)) (a c) := h.id_le n
    omega
  · exact (hh.ne (h 1).symm).elim

theorem upper {w : J → ℝ} {d : J → ℕ} (hw : ∀ j, 0 ≤ w j) (h : ∀ j, w j ≤ half ^ d j)
    (a : J → ℕ) : monomial w a ≤ half ^ order d a := by
  unfold monomial order
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun j _ => pow_nonneg (hw j) _)
  intro j _
  rw [pow_mul]
  exact pow_le_pow_left₀ (hw _) (h j) _

theorem lower {w : J → ℝ} {d : J → ℕ} (hw : ∀ j, 0 ≤ w j)
    (h : ∀ j, 0 < w j → half ^ (d j+1) ≤ w j) (a : J → ℕ) (ha : 0 < monomial w a) :
    half ^ order d a * half ^ (∑ j, a j) ≤ monomial w a := by
  unfold monomial order
  rw [← pow_add,← sum_add_distrib,← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun j _ => pow_nonneg hp.le _)
  intro j _
  rw [← Nat.succ_mul,pow_mul]
  rcases (hw j).eq_or_lt with he|he
  · by_cases he' : a j = 0
    · simp [he']
    · have hh : monomial w a = 0 := prod_eq_zero (mem_univ j) (by rw [← he,zero_pow he'])
      exact (ha.ne' hh).elim
  · exact pow_le_pow_left₀ (pow_nonneg hp.le _) (h j he) _

end SG.Dyadic
