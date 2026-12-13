import GameTheory.Index.Cochain

/-! A spatially varying weight preserves the zero-boundary identity
provided that it is locally constant wherever all labels can change. -/
noncomputable section
namespace SG.Cubical
variable {U V X : Type} {δ : U → X → X} {q r : Cochain U X}
    {f g : V → X → ℝ} {x : X} {L : List U}

theorem diff_congr (hd : L.Nodup)
    (h : ∀ M : List U, M ⊆ L → M.Nodup → ∀ y, Cube δ L x y → q M y = r M y) :
    diff δ q L x = diff δ r L x := by
  rw [← sub_eq_zero,← diff_sub]
  apply diff_zero _ _ hd
  intro i hi M hm hM _
  rw [h M hm hM _ (Cube.next hi),h M hm hM _ (Cube.base _ _ _),sub_self,sub_self]

theorem form_congr (hd : L.Nodup) (N : List V)
    (h : ∀ i ∈ N, ∀ y, Cube δ L x y → f i y = g i y) :
    form δ f N L x = form δ g N L x := by
  induction N generalizing x L with
  | nil => rfl
  | cons i N ih =>
    rw [form,form]
    rw [← sub_eq_zero,← diff_sub]
    apply diff_zero _ _ hd
    intro k hk M hm hM hn
    have h₁ := ih hM (x := δ k x)
      (fun j hj _ hy => h j (List.mem_cons_of_mem i hj) _ (hy.extend hk hm hn))
    have h₀ := ih hM (x := x)
      (fun j hj _ hy => h j (List.mem_cons_of_mem i hj) _ (hy.sub hm))
    unfold factor
    rw [h₁,h₀,h i List.mem_cons_self _ (Cube.next hk),
      h i List.mem_cons_self _ (Cube.base _ _ _),sub_self,sub_self]

def UniformWeight (δ : U → X → X) (f : V → X → ℝ) (N : List V)
    (w : X → ℝ) (L : List U) (x : X) : Prop :=
  (∀ y, Cube δ L x y → w y = w x) ∨
  ∃ j ∈ N, ∃ c, ∀ y, Cube δ L x y → f j y = c

theorem weighted_closed (hc : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    {N : List V} {w : X → ℝ} (hd : L.Nodup) (h : UniformWeight δ f N w L x) :
    diff δ (factor w (form δ f N)) L x = 0 := by
  rcases h with hh|⟨j,hj,c,hf⟩
  · rw [diff_factor _ _ _ (fun i hi => hh _ (Cube.next hi)),closed hc,mul_zero]
  apply diff_zero _ _ hd
  intro i hi M hm hM hn
  unfold factor
  rw [form_zero hc hj hM (fun y hy => hf y (hy.extend hi hm hn)),
    form_zero hc hj hM (fun y hy => hf y (hy.sub hm)),mul_zero,mul_zero]

end SG.Cubical
