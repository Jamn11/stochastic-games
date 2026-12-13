import GameTheory.Law

/-!
A constructive alternative to the minimax argument for assignment of a
rare failure. If F is honest conditional failure probability and w_i is
a positive public weight, the budget for a possible deviator i is

    (F + d) / w_i + ∑_{j ≠ i} w_j.

Update each player's weight using conditional failure given just that
player's move. Under a deviation by i the other weights keep their means.
The own fraction also keeps its mean. At failure a wrong assignment costs
at most the budget. The proof works without likelihood ratios of deviations.
-/
noncomputable section
open Finset Function
namespace SG.Identify

variable {I : Type} [Fintype I] [DecidableEq I]

def budget (d F : ℝ) (w : I → ℝ) (i : I) : ℝ :=
  (F + d) / w i + ∑ j ∈ univ.erase i, w j

theorem nonneg {d F : ℝ} (hd : 0 ≤ d) (hF : 0 ≤ F) {w : I → ℝ} (hw : ∀ i, 0 < w i) (i : I) :
    0 ≤ budget d F w i :=
  add_nonneg (div_nonneg (add_nonneg hF hd) (hw i).le) (sum_nonneg (fun j _ => (hw j).le))

theorem wrong {d : ℝ} (hd : 0 < d) {w : I → ℝ} (hw : ∀ i, 0 < w i)
    {i j : I} (hne : j ≠ i) (hmax : w i ≤ w j) : 1 ≤ budget d 1 w i := by
  unfold budget
  have hl : w j ≤ ∑ k ∈ univ.erase i, w k :=
    single_le_sum (fun k _ => (hw k).le) (mem_erase.mpr ⟨hne,mem_univ _⟩)
  rcases le_total (w i) 1 with h|h
  · have h' : (1:ℝ) ≤ (1+d) / w i := (le_div_iff₀ (hw i)).mpr (by linarith)
    linarith [hw j]
  · linarith [div_nonneg (show 0 ≤ 1+d by linarith) (hw i).le]

theorem initial {e F : ℝ} (he : 0 < e) (hF : F ≤ e*e) (i : I) :
    budget (e*e) F (fun _ => e) i ≤ (Fintype.card I + 2:ℝ) * e := by
  have hl : (F+e*e)/e ≤ 2*e := (div_le_iff₀ he).mpr (by nlinarith)
  have hc : ∑ _j ∈ (univ : Finset I).erase i, e ≤ ∑ _j : I, e :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => he.le)
  rw [show (∑ _j : I, e) = (Fintype.card I:ℝ) * e by simp] at hc
  unfold budget
  linarith

variable {A : I → Type} [∀ i, Fintype (A i)]

def conditional (x : Profile A) (f : Joint A → ℝ) (i : I) (b : A i) : ℝ :=
  (joint (update x i (Law.dirac b))).avg f

def next (d : ℝ) (x : Profile A) (f : Joint A → ℝ) (w : I → ℝ)
    (a : Joint A) (i : I) :=
  w i * (conditional x f i (a i) + d) / ((joint x).avg f + d)

variable {d : ℝ} {x : Profile A} {f : Joint A → ℝ} {w : I → ℝ}

theorem next_pos (hd : 0 < d) (hf : ∀ a, 0 ≤ f a) (hw : ∀ i, 0 < w i)
    (a : Joint A) (i : I) : 0 < next d x f w a i := by
  have h : 0 ≤ conditional x f i (a i) := Law.lower _ hf
  exact div_pos (mul_pos (hw i) (add_pos_of_nonneg_of_pos h hd))
    (add_pos_of_nonneg_of_pos (Law.lower _ hf) hd)

theorem mean_other (hd : 0 < d) (hf : ∀ a, 0 ≤ f a)
    (x : Profile A) (w : I → ℝ) (i : I) (u : Law (A i)) {j : I} (hne : j ≠ i) :
    (joint (update x i u)).avg (fun a => next d x f w a j) = w j := by
  let v := fun b => w j * (conditional x f j b + d) / ((joint x).avg f + d)
  change (joint (update x i u)).avg (fun a => v (a j)) = _
  rw [joint_marginal,update_of_ne hne]
  have h0 := add_pos_of_nonneg_of_pos (Law.lower (joint x) hf) hd
  have he : (x j).avg (conditional x f j) = (joint x).avg f := (joint_expand x j f).symm
  unfold v
  rw [Law.div,Law.mul,Law.add,Law.const,he,mul_div_cancel_right₀ _ h0.ne']

/-- Equality first for a fixed current action of i. This proof includes
actions having prescribed probability zero. -/
theorem mean_own (hd : 0 < d) (hf : ∀ a, 0 ≤ f a) (hw : ∀ i, 0 < w i)
    (x : Profile A) (i : I) (b : A i) :
    (joint (update x i (Law.dirac b))).avg (fun a => (f a + d) / next d x f w a i) =
      ((joint x).avg f + d) / w i := by
  let q := joint (update x i (Law.dirac b))
  let z := w i * (q.avg f + d) / ((joint x).avg f + d)
  have e : q.avg (fun a => (f a + d) / next d x f w a i) =
      q.avg (fun a => (f a + d)/z) := by
    apply Law.cong
    intro a ha
    unfold next
    rw [joint_dirac x i b ha]
    rfl
  have hq := add_pos_of_nonneg_of_pos (q.lower hf) hd
  have hp := add_pos_of_nonneg_of_pos ((joint x).lower hf) hd
  rw [e,Law.div,Law.add,Law.const]
  unfold z
  have hi := hw i
  field_simp
  ring

theorem mean_budget (hd : 0 < d) (hf : ∀ a, 0 ≤ f a) (hw : ∀ i, 0 < w i)
    (x : Profile A) (i : I) (u : Law (A i)) :
    (joint (update x i u)).avg (fun a => budget d (f a) (next d x f w a) i) =
      budget d ((joint x).avg f) w i := by
  unfold budget
  rw [Law.add, Law.sum _ _ (fun j a => next d x f w a j), joint_update x i u]
  congr 1
  · simp only [mean_own hd hf hw x i, Law.const]
  · exact sum_congr rfl (fun j hj => mean_other hd hf x w i u (mem_erase.mp hj).1)

/-- Specialization when survival with probability s(a) is followed by a
continuation with honest failure probability F. No bound on the deviator's
survival appears on the right. -/
theorem survive (hd : 0 < d) {s : Joint A → ℝ} (hs : ∀ a, s a ∈ Set.Icc (0:ℝ) 1)
    {F : ℝ} (hF : 0 ≤ F) (hw : ∀ i, 0 < w i)
    (x : Profile A) (i : I) (u : Law (A i)) :
    (joint (update x i u)).avg (fun a =>
      s a * budget d F (next d x (fun a => s a * F) w a) i) ≤
      budget d ((joint x).avg s * F) w i := by
  let f := fun a => s a * F
  have hf (a) : 0 ≤ f a := mul_nonneg (hs a).1 hF
  rw [← Law.mul_right,← mean_budget hd hf hw x i u]
  apply Law.mono
  intro a
  let v := next d x f w a
  have hv (j) : 0 < v j := next_pos hd hf hw a j
  change s a * budget d F v i ≤ budget d (s a * F) v i
  rw [budget,budget,mul_add,← mul_div_assoc]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (hv i).le
    nlinarith [(hs a).2]
  · exact mul_le_of_le_one_left (sum_nonneg fun j _ => (hv j).le) (hs a).2

end SG.Identify
