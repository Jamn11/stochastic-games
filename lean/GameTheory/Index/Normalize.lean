import GameTheory.Index.Balance

/-! Normalization of the signed count for a constant map. There is
exactly one contributing cell even when the image is on a grid plane. -/
noncomputable section
open Set Function Filter Finset
open scoped Classical
namespace SG.Cubical
variable {V : Type}

def threshold (a : V → ℝ) (n : ℕ) (i : V) : ℤ := ⌈a i * (n+1:ℝ)⌉ - 1

theorem label_constant (a : V → ℝ) (n : ℕ) (i : V) (x : Node V) :
    label (fun _ => a) n i x = if threshold a n i < x.1 i then 1 else 0 := by
  unfold label point threshold
  have h : ⌈a i * (n+1:ℝ)⌉ - 1 < x.1 i ↔ ⌈a i * (n+1:ℝ)⌉ ≤ x.1 i := by omega
  simp only [h,Int.ceil_le,le_div_iff₀ (by positivity : (0:ℝ) < n+1)]

theorem constant_form (a : V → ℝ) (n : ℕ) (N : List V) (h : N.Nodup) (x : Node V) :
    form step (label (fun _ => a) n) N (N.map some) x =
      if ∀ i ∈ N, x.1 i = threshold a n i then 1 else 0 := by
  induction N generalizing x with
  | nil => simp [form]
  | cons i N ih =>
    have hh := List.nodup_cons.mp h
    have hz (j) (hj : j ∈ N) : (step (some i) x).1 j = x.1 j := by
      simp [step,axis,show j ≠ i from fun e => hh.1 (e ▸ hj)]
    have he : (∀ j ∈ N, (step (some i) x).1 j = threshold a n j) ↔
        ∀ j ∈ N, x.1 j = threshold a n j := by
      exact forall_congr' fun j => forall_congr' fun hj => by rw [hz _ hj]
    rw [List.map_cons,first_factor commute _ _ _ _ _ (by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      simp [label_constant,step,axis,show i ≠ k from fun e => hh.1 (e.symm ▸ hk)]),
      ih hh.2]
    simp only [he,label_constant]
    have hu : (step (some i) x).1 i = x.1 i + 1 := by simp [step,axis]
    simp only [hu,List.forall_mem_cons]
    by_cases h₁ : ∀ j ∈ N, x.1 j = threshold a n j
    · rcases lt_trichotomy (x.1 i) (threshold a n i) with h₂|h₂|h₂
      · simp [h₁,h₂.ne,not_lt.mpr (Int.add_one_le_iff.mpr h₂),h₂.le.not_lt,h₂.le]
      · simp [h₁,h₂]
      · simp [h₁,h₂.ne',h₂,show threshold a n i < x.1 i+1 by omega]
    simp [h₁]

theorem normalized [Fintype V] (a : V → ℝ) (n : ℕ) :
    total (fun _ => a) n (fun _ => 1) false = 1 := by
  apply HasSum.tsum_eq
  apply (hasSum_ite_eq (threshold a n) (1:ℝ)).congr_fun
  intro x
  have he : (∀ i ∈ order V, x i = threshold a n i) ↔ x = threshold a n :=
    ⟨fun h => funext fun i => h i (mem_order _),fun h i _ => congrFun h i⟩
  rw [density,factor,space,constant_form a n _ (nodup_order _),one_mul]
  simp only [he]

end SG.Cubical
