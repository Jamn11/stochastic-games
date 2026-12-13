import GameTheory.Local.Stage

/-! Independent, small substitutions. A function with constant
expectation on every proper substitution has a single surviving
nonconstant term. This is the exact probability identity behind the
local exit calculation. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] {J K : Finset I} {i : I} {r : ℝ}

def replaceAt (x : Profile A) (a : Joint A) (J : Finset I) : Profile A :=
  fun i => if i ∈ J then Law.dirac (a i) else x i

def pulse (x : Profile A) (a : Joint A) (J : Finset I) (r : ℝ) : Profile A :=
  fun i => if i ∈ J then if h : r ∈ Icc (0:ℝ) 1 then (x i).mix (Law.dirac (a i)) r h
      else x i else x i

variable (x : Profile A) (a : Joint A)

omit [Fintype I] in
@[simp] theorem replace_empty : replaceAt x a ∅ = x := by ext i; simp [replaceAt]
omit [Fintype I] in
@[simp] theorem pulse_empty (r : ℝ) : pulse x a ∅ r = x := by ext i; simp [pulse]
omit [Fintype I] in
theorem replace_single (i : I) : replaceAt x a {i} = force x i (a i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceAt,force]
  simp [force,replaceAt,hj,update_of_ne]

omit [Fintype I] in
theorem replace_insert (i : I) (J : Finset I) :
    replaceAt x a (insert i J) = replaceAt (force x i (a i)) a J := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceAt,force]
  simp [replaceAt,force,hj,update_of_ne]

omit [Fintype I] in
theorem pulse_insert (i : I) (J : Finset I) (hr : r ∈ Icc (0:ℝ) 1) :
    pulse x a (insert i J) r =
      update (pulse x a J r) i ((x i).mix (Law.dirac (a i)) r hr) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [pulse,hr]
  simp [pulse,hj,update_of_ne]

omit [Fintype I] in
theorem force_pulse (hi : i ∉ J) (r : ℝ) :
    force (pulse x a J r) i (a i) = pulse (force x i (a i)) a J r := by
  funext j
  by_cases hj : j = i
  · subst j; simp [pulse,hi,force]
  simp [pulse,force,hj,update_of_ne]

omit [Fintype I] in
theorem pulse_zero (J : Finset I) :
    Tendsto (pulse x a J) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro b
  by_cases hi : i ∈ J
  · have ht : Tendsto (fun r : ℝ => (1-r)*(x i).val b + r*(Law.dirac (a i)).val b)
        (𝓝[>] 0) (𝓝 ((x i).val b)) := by
      simpa only [sub_zero,one_mul,zero_mul,add_zero] using
        (((tendsto_const_nhds (x := (1:ℝ))).sub h).mul_const ((x i).val b)).add
          (h.mul_const ((Law.dirac (a i)).val b))
    apply ht.congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    simp only [pulse,if_pos hi,dif_pos (Ioc_subset_Icc_self hr),Law.mix]
  simp only [pulse,if_neg hi]
  exact tendsto_const_nhds

omit [Fintype I] in
theorem pulse_pos {b : A i} (h : 0 < (pulse x a J r i).val b) :
    0 < (x i).val b ∨ i ∈ J ∧ b = a i := by
  by_cases hi : i ∈ J
  · by_cases hb : b = a i
    · exact Or.inr ⟨hi,hb⟩
    left
    by_cases hr : r ∈ Icc (0:ℝ) 1
    · simp only [pulse,if_pos hi,dif_pos hr,Law.mix,Law.dirac_ne hb,mul_zero,add_zero] at h
      exact pos_of_mul_pos_right h (sub_nonneg.mpr hr.2)
    simpa only [pulse,if_pos hi,dif_neg hr] using h
  exact Or.inl (by simpa only [pulse,if_neg hi] using h)

theorem pulse_avg (J : Finset I) (hr : r ∈ Icc (0:ℝ) 1) (f : Joint A → ℝ) (c : ℝ)
    (hh : ∀ K, K ⊂ J → (joint (replaceAt x a K)).avg f = c) :
    (joint (pulse x a J r)).avg f = c + r^J.card * ((joint (replaceAt x a J)).avg f - c) := by
  induction J using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i J hi ih =>
    have h₁ : (joint (pulse x a J r)).avg f = c := by
      rw [ih x (fun K hK => hh K (hK.trans (ssubset_insert hi))),
        hh J (ssubset_insert hi),sub_self,mul_zero,add_zero]
    have h₂ := ih (force x i (a i)) (fun K hK => by
      rw [← replace_insert]
      apply hh
      refine ⟨Finset.insert_subset_insert i hK.1,fun h => hK.2 ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hj)) with rfl|hj'
      · exact (hi hj).elim
      exact hj')
    have he : update (pulse x a J r) i (x i) = pulse x a J r := by
      conv_lhs => arg 3; rw [show x i = pulse x a J r i from (if_neg hi).symm]
      exact update_eq_self _ _
    rw [pulse_insert x a i J hr,joint_mix,he,h₁]
    change (1-r)*c + r * (joint (force (pulse x a J r) i (a i))).avg f = _
    rw [force_pulse x a hi,h₂,replace_insert,card_insert_of_not_mem hi,pow_succ]
    ring

end SG
