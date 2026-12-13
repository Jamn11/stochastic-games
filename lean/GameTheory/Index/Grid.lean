import GameTheory.Index.Closed

/-! The spatial grid has one extra, two-valued time coordinate.
All weighted sums below have finite support. -/
noncomputable section
open Set Function Filter Finset
open scoped Classical
namespace SG.Cubical
variable {V : Type}
abbrev Grid (V : Type) := V → ℤ
abbrev Node (V : Type) := Grid V × Bool

def axis (i : V) : Grid V := fun j => if j = i then 1 else 0
def step : Option V → Node V → Node V
  | none, x => (x.1,true)
  | some i, x => (x.1 + axis i,x.2)

theorem commute (i j : Option V) (x : Node V) : step i (step j x) = step j (step i x) := by
  cases i <;> cases j <;> simp only [step,add_right_comm]

theorem run_space (L : List (Option V)) (x : Node V) (i : V) :
    (run step L x).1 i = x.1 i + (L.count (some i) : ℤ) := by
  induction L generalizing x with
  | nil => simp [run]
  | cons j L ih =>
    rw [run,ih,List.count_cons]
    cases j with
    | none => simp [step]
    | some j =>
      by_cases h : j = i
      · subst j; simp [step,axis]; ring
      simp [step,axis,h,Ne.symm h]

theorem Cube.space {L : List (Option V)} {x y : Node V} (h : Cube step L x y) (i : V) :
    y.1 i ∈ Set.Icc (x.1 i) (x.1 i + 1) := by
  obtain ⟨P,hp,hpl,rfl⟩ := h
  rw [run_space]
  have hh : List.count (some i) P ≤ 1 := by
    clear hpl
    induction P with
    | nil => simp
    | cons j P ih =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp hp
      by_cases he : j = some i
      · subst j
        simp [List.count_cons,List.count_eq_zero_of_not_mem hn]
      simpa [List.count_cons,he] using ih hd
  exact ⟨le_add_of_nonneg_right (Int.ofNat_nonneg _),add_le_add le_rfl (by exact_mod_cast hh)⟩

theorem run_time {L : List (Option V)} (hn : none ∉ L) (x : Node V) :
    (run step L x).2 = x.2 := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    cases j
    · simp at hn
    rw [run,ih (fun h => hn (List.mem_cons_of_mem _ h))]
    rfl

theorem Cube.time {N : List V} {x y : Node V} (h : Cube step (N.map some) x y) :
    y.2 = x.2 := by
  obtain ⟨P,_,hp,rfl⟩ := h
  exact run_time (fun h => (show none ∉ N.map some by simp) (hp h)) x

def point (n : ℕ) (x : Grid V) (i : V) : ℝ := x i / (n+1:ℝ)

theorem Cube.point_close {L : List (Option V)} {x y : Node V}
    (h : Cube step L x y) (n : ℕ) [Fintype V] :
    dist (point n y.1) (point n x.1) ≤ 1/(n+1:ℝ) := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ 1/(n+1:ℝ))).mpr
  intro i
  obtain ⟨hl,hu⟩ := h.space i
  have h₁ : (x.1 i : ℝ) ≤ (y.1 i : ℝ) := by exact_mod_cast hl
  have h₂ : (y.1 i : ℝ) ≤ x.1 i + (1:ℝ) := by exact_mod_cast hu
  rw [Real.dist_eq,point,point,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n+1:ℝ))]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (by positivity)

variable [Fintype V]

def order (V : Type) [Fintype V] := (Finset.univ : Finset V).toList
def space (V : Type) [Fintype V] := (order V).map some
def prism (V : Type) [Fintype V] := none :: space V

@[simp] theorem mem_order (i : V) : i ∈ order V := by simp [order]
theorem nodup_order (V : Type) [Fintype V] : (order V).Nodup := nodup_toList _
theorem nodup_space (V : Type) [Fintype V] : (space V).Nodup :=
  (nodup_order V).map (Option.some_injective _)
theorem nodup_prism (V : Type) [Fintype V] : (prism V).Nodup :=
  List.nodup_cons.mpr ⟨by simp [space],nodup_space V⟩

def label (a : Node V → V → ℝ) (n : ℕ) (i : V) (x : Node V) : ℝ :=
  if a x i ≤ point n x.1 i then 1 else 0

def Bounded (a : Node V → V → ℝ) := ∀ x i, a x i ∈ Set.Icc (0:ℝ) 1
def Range (n : ℕ) (x : Grid V) := ∀ i, x i ∈ Set.Icc (-1:ℤ) (n+1)

omit [Fintype V] in
theorem far_constant {a : Node V → V → ℝ} (ha : Bounded a) {n : ℕ} {x : Node V}
    (h : ¬ Range n x.1) (L : List (Option V)) :
    ∃ i c, ∀ y, Cube step L x y → label a n i y = c := by
  unfold Range at h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  by_cases hlo : x.1 i < -1
  · refine ⟨i,0,fun y hy => if_neg ?_⟩
    apply not_le.mpr
    apply lt_of_lt_of_le _ (ha y i).1
    have hl := (hy.space i).2
    have hh : y.1 i < 0 := by omega
    exact div_neg_of_neg_of_pos (by exact_mod_cast hh) (by positivity)
  refine ⟨i,1,fun y hy => if_pos ?_⟩
  apply (ha y i).2.trans
  have hl := (hy.space i).1
  have hh : (n:ℤ)+1 ≤ y.1 i := by simp only [Set.mem_Icc] at hi; omega
  unfold point
  exact (one_le_div (by positivity : 0 < (n+1:ℝ))).mpr (by exact_mod_cast hh)

theorem finite_range (V : Type) [Fintype V] (n : ℕ) : {x : Grid V | Range n x}.Finite := by
  refine (Set.Finite.pi (fun _ : V => finite_Icc (-1:ℤ) (n+1))).subset ?_
  exact fun _ hx i _ => hx i

theorem grid_summable {a : Node V → V → ℝ} (ha : Bounded a)
    (w : Node V → ℝ) (n : ℕ) {L : List (Option V)} (hd : L.Nodup) (t : Bool) :
    Summable (fun x : Grid V => factor w (form step (label a n) (order V)) L (x,t)) := by
  apply summable_of_ne_finset_zero (s := (finite_range V n).toFinset)
  intro x hx
  have he : ¬ Range n x := fun h => hx ((finite_range V n).mem_toFinset.mpr h)
  obtain ⟨i,c,hi⟩ := far_constant (x := (x,t)) ha he L
  rw [factor,form_zero commute (mem_order i) hd hi,mul_zero]

end SG.Cubical
