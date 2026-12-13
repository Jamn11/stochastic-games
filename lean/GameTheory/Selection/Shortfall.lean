import GameTheory.Selection.Guard

/-! Uniform perturbation bounds for the sequential comparison. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Shield
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
  {F : Profile A → ℝ} {i : I} {x : Profile A} {T d : ℝ}
  {L : List (Σ j, A j)} {e : Σ j, A j}

theorem step_bound (i : I) (x y : Profile A) (e : Σ j, A j) (ht : 0 ≤ T)
    (hf : ∀ y, |F y| ≤ 2) : |step i x T e F y - F y| ≤ 4*T := by
  have hw : weight i x T e F ≤ 2*T := by
    unfold weight
    split
    · positivity
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (max_le (by norm_num)
      (le_trans (neg_le_abs _) (hf _))) ht
  rw [step,add_sub_cancel_left,abs_mul,abs_of_nonneg (weight_nn ht)]
  exact (mul_le_mul hw (hf _) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem difference (i : I) (x : Profile A) (ht : 0 ≤ T)
    (hf : ∀ y, |F y| ≤ 1) (hs : 4 * L.length * T ≤ 1) (y : Profile A) :
    |protect i x T F L y - F y| ≤ 4 * L.length * T := by
  induction L generalizing y with
  | nil => simp [protect]
  | cons e L ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hs ⊢
    have hl : 4 * L.length * T ≤ 1 := by linarith
    have hb (z) : |protect i x T F L z| ≤ 2 := by
      have hh := ih hl z
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).1,(abs_le.mp (hf z)).1],
        by linarith [(abs_le.mp hh).2,(abs_le.mp (hf z)).2]⟩
    refine (abs_sub_le _ (protect i x T F L y) _).trans ?_
    exact (add_le_add (step_bound i x y e ht hb) (ih hl y)).trans_eq (by ring)

theorem shortfall (ht : 0 < T) (hf : ∀ y, |F y| ≤ 1)
    (hs : 4 * L.length * T ≤ 1) (hd : 0 ≤ d)
    (hh : F x - protect i x T F L x ≤ T * d^2)
    (he : e ∈ L) (hne : e.1 ≠ i) :
    -d - 4 * L.length * T ≤ F (force x e.1 e.2) := by
  induction L with
  | nil => simp at he
  | cons a L ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hs ⊢
    have hl : 4 * L.length * T ≤ 1 := by linarith
    rcases List.mem_cons.mp he with rfl|he
    · let g := protect i x T F L
      have h₁ : T * (max 0 (-g (force x e.1 e.2)))^2 ≤ g x - step i x T e g x :=
        loss hne
      change F x - step i x T e g x ≤ _ at hh
      have h₂ : g x ≤ F x := le ht.le
      have h₃ : (max 0 (-g (force x e.1 e.2)))^2 ≤ d^2 :=
        le_of_mul_le_mul_left (by linarith : T * _ ≤ T * d^2) ht
      have h₄ : -g (force x e.1 e.2) ≤ d :=
        (le_max_right _ _).trans (by nlinarith [le_max_left 0 (-g (force x e.1 e.2))])
      have hb : g (force x e.1 e.2) - F (force x e.1 e.2) ≤ 4*L.length*T :=
        (abs_le.mp (difference i x ht.le hf hl _)).2
      linarith
    have hf' : protect i x T F (a::L) x ≤ protect i x T F L x := falls ht.le
    linarith [ih hl (by linarith) he]

variable [Fintype I]

def actions (A : I → Type) [∀ i, Fintype (A i)] := (Finset.univ : Finset (Σ i, A i)).toList

def size (A : I → Type) [∀ i, Fintype (A i)] : ℝ := 4 * (actions A).length

def compare (i : I) (x : Profile A) (T : ℝ) (F : Profile A → ℝ) :=
  protect i x T F (actions A)

omit [DecidableEq I] in
theorem size_nn (A : I → Type) [∀ i, Fintype (A i)] : 0 ≤ size A := by
  unfold size; positivity

theorem rival (ht : 0 < T) (hf : ∀ y, |F y| ≤ 1)
    (hs : size A * T ≤ 1) (hd : 0 ≤ d)
    (hh : F x - compare i x T F x ≤ T * d^2)
    {j : I} (hj : j ≠ i) (b : A j) :
    -d - size A * T ≤ F (force x j b) :=
  shortfall (e:=⟨j,b⟩) ht hf hs hd hh (by simp [actions]) hj

end SG.Shield
