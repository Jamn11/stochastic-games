import GameTheory.Graph.Domain

/-! Which action changes survive a restriction to a bottom component. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {a : Joint A} {J : Finset I} {i : I} {b : A i}

omit [Fintype I] in
theorem pulse_extends (x : Profile A) (a : Joint A) (J : Finset I)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : Extends (pulse x a J r) x ∧
      Extends (pulse x a J r) (replaceAt x a J) := by
  constructor
  · intro i b hb
    by_cases hi : i ∈ J
    · simp only [pulse,if_pos hi,dif_pos (Ioo_subset_Icc_self hr),Law.mix]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr.2) hb)
        (mul_nonneg hr.1.le ((Law.dirac (a i)).nn _))
    simpa only [pulse,if_neg hi] using hb
  intro i b hb
  by_cases hi : i ∈ J
  · simp only [pulse,replaceAt,if_pos hi,dif_pos (Ioo_subset_Icc_self hr),Law.mix] at hb ⊢
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2.le) ((x i).nn _))
      (mul_pos hr.1 hb)
  simpa only [pulse,replaceAt,if_neg hi] using hb

namespace Game
variable [Fintype S] {G : Game S A} {D E B : Set S} {s : S}

def Preserves (G : Game S A) (D E : Set S) (s : S) (x : Profile A) :=
  ∀ y, Extends y x → G.Stays D s y → G.Stays E s y

theorem Stays.pulse {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (h : ∀ K, K ⊆ J → G.Stays D s (replaceAt x a K)) :
    G.Stays D s (SG.pulse x a J r) := by
  apply leave_zero.mp
  have he := (G.multi_leave D s).bernstein x a J hr
  rw [he]
  exact sum_eq_zero fun K hk => by rw [leave_zero.mpr (h K (mem_powerset.mp hk)),mul_zero]

theorem Preserves.base (h : G.Preserves D E s x) (hx : G.Stays D s x) :
    G.Stays E s x := h x (extends_self x) hx

theorem Preserves.full (h : G.Preserves D E s x)
    (ha : ∀ K, K ⊆ J → G.Stays D s (replaceAt x a K)) : G.Stays E s (replaceAt x a J) := by
  have hr : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have he := pulse_extends x a J hr
  exact (h _ he.1 (Stays.pulse (Ioo_subset_Icc_self hr) ha)).sub he.2

theorem Preserves.unilateral (h : G.Preserves D E s x) (hx : G.Stays D s x)
    (hb : G.Stays D s (force x i b)) : G.Stays E s (force x i b) := by
  obtain ⟨a,_⟩ := (joint x).exists_pos
  have he : replaceAt x (update a i b) {i} = force x i b := by rw [replace_single,update_self]
  rw [← he]
  apply h.full
  intro K hk
  by_cases hh : K = {i}
  · rw [hh,he]; exact hb
  rw [Finset.ssubset_singleton_iff.mp (Finset.ssubset_iff_subset_ne.mpr ⟨hk,hh⟩),replace_empty]
  exact hx

theorem Preserves.exit (h : G.Preserves D E s x) (hb : B ⊆ D)
    (he : G.Exit B s x J a) (ha : G.Stays D s (replaceAt x a J)) :
    G.Stays E s (replaceAt x a J) := by
  apply h.full
  intro K hk
  by_cases hh : K = J
  · subst K; exact ha
  exact (he.minimal K (Finset.ssubset_iff_subset_ne.mpr ⟨hk,hh⟩)).mono hb

theorem Preserves.thin (h : G.Preserves D E s x) (hx : G.Stays D s x)
    (ht : Thin (G.component D s x)) (hy : Fits (G.component D s x) y) :
    G.Stays E s y := by
  let C := G.component D s x
  have hf : Fits C (blend x y half) := by
    apply (ht.rect hx.component.nonempty).fits
    intro j c hc
    rcases blend_pos hc with h'|h'
    · exact hx.fits.option h'
    exact hy.option h'
  exact (h _ (half_extends x y).1 (hx.component.stays hf)).sub (half_extends x y).2

theorem Preserves.eq (h : G.Preserves D E s x) (hd : E ⊆ D)
    (hx : G.Stays D s x) (ht : Thin (G.component D s x)) :
    G.component E s x = G.component D s x := by
  rw [hx.component.restrict ht hd hx.fits (h.base hx)]
  ext a
  exact ⟨And.left,fun ha => ⟨ha,stays_point.mp (h.thin hx ht (fits_point.mpr ha))⟩⟩

end Game
end SG
