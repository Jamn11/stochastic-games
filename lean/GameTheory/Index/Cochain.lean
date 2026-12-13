import GameTheory.Imports

/-! Oriented cubical differences. An ordered list of coordinate
directions orients each face. The alternating boundary is recursive,
so no choice of an order on the coordinate type is needed. -/
noncomputable section
open Function
namespace SG.Cubical
variable {U V X : Type}
abbrev Cochain (U X : Type) := List U → X → ℝ

def diff (δ : U → X → X) (q : Cochain U X) : Cochain U X
  | [], _ => 0
  | i::L, x => q L (δ i x) - q L x - diff δ (fun M => q (i::M)) L x

def factor (f : X → ℝ) (q : Cochain U X) : Cochain U X := fun L x => f x * q L x

def form (δ : U → X → X) (f : V → X → ℝ) : List V → Cochain U X
  | [] => fun _ _ => 1
  | i::L => diff δ (factor (f i) (form δ f L))

variable {δ : U → X → X} {q r : Cochain U X} {f : V → X → ℝ}

theorem diff_sub (δ : U → X → X) (q r : Cochain U X) (L : List U) (x : X) :
    diff δ (fun M y => q M y - r M y) L x = diff δ q L x - diff δ r L x := by
  induction L generalizing q r with
  | nil => simp [diff]
  | cons i L ih =>
    simp only [diff]
    rw [ih (fun M => q (i::M)) (fun M => r (i::M))]
    ring

theorem diff_shift (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (q : Cochain U X) (L : List U) (x : X) (i : U) :
    diff δ (fun M y => q M (δ i y)) L x = diff δ q L (δ i x) := by
  induction L generalizing q with
  | nil => rfl
  | cons j L ih =>
    simp only [diff]
    rw [ih (fun M => q (j::M)),hc i j]

theorem diff_diff (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (q : Cochain U X) (L : List U) (x : X) : diff δ (diff δ q) L x = 0 := by
  induction L generalizing q with
  | nil => rfl
  | cons i L ih =>
    rw [diff]
    have he : (fun M => diff δ q (i::M)) = fun M y =>
        q M (δ i y) - q M y - diff δ (fun K => q (i::K)) M y := rfl
    rw [he,diff_sub,ih,diff_sub,diff_shift hc]
    ring

theorem diff_const (δ : U → X → X) (L : List U) (x : X) (c : ℝ) :
    diff δ (fun _ _ => c) L x = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [diff,ih]; ring

theorem closed (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (f : V → X → ℝ) (N : List V) (L : List U) (x : X) :
    diff δ (form δ f N) L x = 0 := by
  cases N with
  | nil => exact diff_const δ _ _ _
  | cons i N => exact diff_diff hc _ _ _

theorem diff_factor {g : X → ℝ} (q : Cochain U X) (L : List U) (x : X)
    (h : ∀ i ∈ L, g (δ i x) = g x) :
    diff δ (factor g q) L x = g x * diff δ q L x := by
  induction L generalizing q with
  | nil => simp [diff]
  | cons i L ih =>
    have he := ih (fun M => q (i::M)) (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [diff]
    unfold factor at *
    rw [he,h i List.mem_cons_self]
    ring

theorem first_factor (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x)) (j : V)
    (N : List V) (i : U) (L : List U) (x : X)
    (h : ∀ k ∈ L, f j (δ k x) = f j x) :
    form δ f (j::N) (i::L) x = (f j (δ i x) - f j x)*form δ f N L (δ i x) := by
  have he := diff_factor (fun M => form δ f N (i::M)) L x h
  have hh := closed hc f N (i::L) x
  rw [diff] at hh
  rw [form,diff]
  unfold factor at *
  rw [he]
  linear_combination f j x * hh

/-- Each summand of the oriented boundary uses one direction and a
sublist of the others. -/
theorem diff_zero (L : List U) (x : X) (hd : L.Nodup)
    (h : ∀ i ∈ L, ∀ M : List U, M ⊆ L → M.Nodup → i ∉ M → q M (δ i x) = q M x) :
    diff δ q L x = 0 := by
  induction L generalizing q with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hd
    rw [diff,h i List.mem_cons_self L (List.subset_cons_of_subset _ (List.Subset.refl _)) hL hi,
      sub_self]
    apply sub_eq_zero.mpr
    symm
    apply ih hL
    intro j hj M hm hM hn
    apply h j (List.mem_cons_of_mem _ hj) (i::M) (List.cons_subset_cons i hm) (List.nodup_cons.mpr ⟨fun h => hi (hm h),hM⟩)
    intro hh
    rcases List.mem_cons.mp hh with he|he
    · exact hi (he ▸ hj)
    exact hn he

def run (δ : U → X → X) : List U → X → X
  | [], x => x
  | i::L, x => run δ L (δ i x)

def Cube (δ : U → X → X) (L : List U) (x y : X) :=
  ∃ P : List U, P.Nodup ∧ P ⊆ L ∧ y = run δ P x

theorem Cube.base (δ : U → X → X) (L : List U) (x : X) : Cube δ L x x :=
  ⟨[],List.nodup_nil,List.nil_subset _,rfl⟩

theorem Cube.next {i : U} {L : List U} {x : X} (hi : i ∈ L) : Cube δ L x (δ i x) :=
  ⟨[i],by simp,by simpa using hi,rfl⟩

theorem Cube.sub {L M : List U} {x y : X} (h : Cube δ M x y) (hm : M ⊆ L) :
    Cube δ L x y := by
  obtain ⟨P,hp,hh,he⟩ := h
  exact ⟨P,hp,hh.trans hm,he⟩

theorem Cube.extend {i : U} {L M : List U} {x y : X}
    (h : Cube δ M (δ i x) y) (hi : i ∈ L) (hm : M ⊆ L) (hn : i ∉ M) :
    Cube δ L x y := by
  obtain ⟨P,hp,hh,he⟩ := h
  exact ⟨i::P,List.nodup_cons.mpr ⟨fun hi => hn (hh hi),hp⟩,
    List.cons_subset.mpr ⟨hi,hh.trans hm⟩,he⟩

theorem form_zero (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    {N : List V} {j : V} (hj : j ∈ N) {L : List U} (hl : L.Nodup) {x : X} {c : ℝ}
    (h : ∀ y, Cube δ L x y → f j y = c) : form δ f N L x = 0 := by
  induction N generalizing L x with
  | nil => simp at hj
  | cons i N ih =>
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [form,diff_factor _ _ _ (fun k hk => (h _ (Cube.next hk)).trans
        (h _ (Cube.base _ _ _)).symm),closed hc,mul_zero]
    rw [form]
    apply diff_zero L x hl
    intro k hk M hm hm' hn
    unfold factor
    rw [ih hj hm' (fun y hy => h y (hy.extend hk hm hn)),ih hj hm'
      (fun y hy => h y (hy.sub hm)),mul_zero,mul_zero]

end SG.Cubical
