import GameTheory.Expansion.Leading

/-! Quantitative inequalities near staying products. For the forced
version the error term is proportional to the unforced rate. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x : Profile A} {F P : Profile A → ℝ} {U : Joint A → Prop} {J : Finset I}
  {i : I} {b : A i} {a : Joint A}

theorem Multi.rate (h : Multi F) (hp : Multi P) (E : Profile A → Prop)
    (hu : ∀ y, P y ≤ 1) (hz : ∀ y, ¬ E y → F y = 0 ∧ P y = 0)
    (hf : ∀ a, U a → ∀ J, E (replaceAt x a J) →
      (∀ K, K ⊂ J → ¬E (replaceAt x a K)) → 0 < F (replaceAt x a J)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, (∀ a, 0 < (SG.joint y).val a → U a) →
      c * P y ≤ F y := by
  obtain ⟨c,hc,_,hh⟩ := small_positive (fun p : Joint A × Finset I =>
    F (replaceAt x p.1 p.2)) zero_lt_one
  refine ⟨c,hc,?_⟩
  have hf' := (h.sub (hp.mul c)).first_event (x:=x) (U:=U) E (by
    intro y hy
    simp only [(hz y hy).1,(hz y hy).2,mul_zero,sub_self]) (by
      intro a ha J he hJ
      exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hc.le (hu _))
        (hh (a,J) (hf a ha J he hJ))))
  exact hf'.mono fun _ hy ha => sub_nonneg.mp (hy ha)

omit [Fintype I] in
theorem replace_update_out (x : Profile A) (a : Joint A) (b : A i) (hi : i ∉ J) :
    replaceAt x (update a i b) J = replaceAt x a J := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceAt,hi]
  simp only [replaceAt,update_of_ne hj]

omit [Fintype I] in
theorem replace_update_in (x : Profile A) (a : Joint A) (b : A i) (J : Finset I) :
    replaceAt x (update a i b) (insert i J) = force (replaceAt x a J) i b := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceAt,force]
  simp [replaceAt,force,hj,update_of_ne]

namespace Game
variable [Fintype S] {G : Game S A} {D : Set S} {s : S}

theorem expand_exit (hx : G.Stays D s x) (h : Multi F)
    (hz : ∀ y, G.Stays D s y → F y = 0)
    (hf : ∀ a, U a → ∀ J, G.Exit D s x J a → 0 < F (replaceAt x a J)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, (∀ a, 0 < (joint y).val a → U a) →
      c * G.leave D s y ≤ F y := by
  apply h.rate (G.multi_leave D s) (fun y => ¬G.Stays D s y)
    (fun y => (G.leave_unit D s y).2)
    (fun y hy => ⟨hz y (not_not.mp hy),leave_zero.mpr (not_not.mp hy)⟩)
  intro a ha J he hm
  apply hf a ha J
  refine ⟨?_,he,fun K hk => not_not.mp (hm K hk)⟩
  by_contra hn
  exact he (by rw [Finset.not_nonempty_iff_eq_empty.mp hn,replace_empty]; exact hx)

theorem forced_exit (hs : G.Stays D s (force x i b))
    (hl : ¬G.Stays D s (force (replaceAt x a J) i b))
    (hu : ∀ K, K ⊆ J → G.Stays D s (replaceAt x a K))
    (hm : ∀ K, K ⊂ J → G.Stays D s (force (replaceAt x a K) i b)) :
    G.Exit D s x (insert i J) (update a i b) ∧ ∀ j, insert i J ≠ {j} := by
  have hh : G.Exit D s x (insert i J) (update a i b) := by
    refine ⟨insert_nonempty _ _,by rw [replace_update_in]; exact hl,?_⟩
    intro K hk
    by_cases hi : i ∈ K
    · have hsub : K.erase i ⊂ J := by
        constructor
        · intro j hj
          obtain ⟨h₁,h₂⟩ := mem_erase.mp hj
          exact (mem_insert.mp (hk.1 h₂)).resolve_left h₁
        intro h'
        exact hk.2 (Finset.insert_subset hi (h'.trans (erase_subset _ _)))
      have heq := replace_update_in x a b (K.erase i)
      rw [insert_erase hi] at heq
      rw [heq]
      exact hm _ hsub
    rw [replace_update_out _ _ _ hi]
    apply hu
    intro j hj
    exact (mem_insert.mp (hk.1 hj)).resolve_left (fun he => hi (he ▸ hj))
  refine ⟨hh,fun j hj => ?_⟩
  have he : i = j := mem_singleton.mp (hj ▸ mem_insert_self _ _)
  subst j
  apply hh.leaves
  rw [hj,replace_single,update_self]
  exact hs

theorem expand_forced (hs : G.Stays D s (force x i b)) (h : Multi F)
    (hz : ∀ y, G.Stays D s y → F y = 0)
    (hf : ∀ J a, G.Exit D s x J a → (∀ j, J ≠ {j}) → 0 < F (replaceAt x a J)) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ᶠ y in 𝓝 x,
      c * G.leave D s (force y i b) ≤ F (force y i b) + M * G.leave D s y := by
  obtain ⟨m,hm,hM⟩ := finite_bound (fun p : Joint A × Finset I =>
    let y := replaceAt x p.1 p.2;
    -F (force y i b) / G.leave D s y)
  let M := m + 1
  let E := fun y => ¬G.Stays D s y ∨ ¬G.Stays D s (force y i b)
  have hE (y) : ¬E y ↔ G.Stays D s y ∧ G.Stays D s (force y i b) := by simp [E]
  have H := ((h.at_force i b).add ((G.multi_leave D s).mul M)).rate (x:=x) (U:=fun _ => True)
    ((G.multi_leave D s).at_force i b) E (fun _ => (G.leave_unit _ _ _).2)
    (by
      intro y hy
      obtain ⟨hy,hf'⟩ := (hE _).mp hy
      simp only [leave_zero.mpr hy,hz _ hf',leave_zero.mpr hf',mul_zero,add_zero,and_self]) (by
      intro a _ J he hh
      by_cases hn : G.Stays D s (replaceAt x a J)
      · have hu (K) (hk : K ⊆ J) : G.Stays D s (replaceAt x a K) := by
          by_cases heq : K = J
          · subst K; exact hn
          exact ((hE _).mp (hh K (Finset.ssubset_iff_subset_ne.mpr ⟨hk,heq⟩))).1
        obtain ⟨hx,hj⟩ := forced_exit hs (Or.resolve_left he (not_not.mpr hn)) hu
          (fun K hk => ((hE _).mp (hh K hk)).2)
        rw [leave_zero.mpr hn,mul_zero,add_zero,← replace_update_in]
        exact hf _ _ hx hj
      have hp := leave_pos.mpr hn
      have hb := (div_le_iff₀ hp).mp (hM (a,J))
      dsimp only at hb
      unfold M
      linarith)
  obtain ⟨c,hc,he⟩ := H
  exact ⟨c,M,hc,by unfold M; linarith,he.mono fun _ hy => hy (fun _ _ => trivial)⟩

end Game
end SG
