import GameTheory.Expansion.Multi

/-! Every sufficiently close profile is a mixture over small
independent substitutions of its own supported pure tuples. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {F : Profile A → ℝ} {r : ℝ}

theorem Law.split_mix [Fintype S] (p q : Law S) (hr : r ∈ Ioc (0:ℝ) 1)
    (hh : ∀ b, (1-r)*p.val b ≤ q.val b) :
    ∃ u, q = p.mix u r (Ioc_subset_Icc_self hr) ∧ ∀ b, 0 < u.val b → 0 < q.val b := by
  have h := hr.1
  let u : Law S := ⟨fun b => (q.val b - (1-r)*p.val b)/r,
    fun b => div_nonneg (sub_nonneg.mpr (hh b)) h.le, by
      rw [← sum_div,sum_sub_distrib,← mul_sum,p.mass,q.mass]
      field_simp⟩
  refine ⟨u,?_,?_⟩
  · apply Subtype.ext
    funext b
    simp only [u,mix]
    field_simp
  intro b hb
  have hh' := sub_pos.mp ((lt_div_iff₀ h).mp hb |>.trans_eq' (zero_mul _).symm)
  exact lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hr.2) (p.nn b)) hh'

omit [DecidableEq I] in
theorem mix_near (x : Profile A) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ y in 𝓝 x, ∀ i b, (1-r)*(x i).val b ≤ (y i).val b := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  by_cases hb : 0 < (x i).val b
  · have hc : Continuous (fun y : Profile A => (y i).val b) :=
      (continuous_apply b).comp (continuous_subtype_val.comp (continuous_apply i))
    have ht : (1-r)*(x i).val b < (x i).val b := by linarith [mul_pos hr.1 hb]
    exact (hc.continuousAt.eventually (lt_mem_nhds ht)).mono fun _ hh => hh.le
  rw [le_antisymm (not_lt.mp hb) ((x i).nn b),mul_zero]
  exact Eventually.of_forall fun y => (y i).nn _

theorem Multi.spike (h : Multi F) (hr : r ∈ Ioc (0:ℝ) 1)
    (hh : ∀ i b, (1-r)*(x i).val b ≤ (y i).val b)
    (hp : ∀ a, 0 < (SG.joint y).val a → 0 ≤ F (pulse x a univ r)) : 0 ≤ F y := by
  have hr' := Ioc_subset_Icc_self hr
  let P (J : Finset I) (a : Joint A) : Profile A :=
    fun i => if i ∈ J then (x i).mix (Law.dirac (a i)) r hr' else y i
  suffices ∀ J, (∀ a, 0 < (SG.joint y).val a → 0 ≤ F (P J a)) → 0 ≤ F y by
    apply this univ
    intro a ha
    have he : P univ a = pulse x a univ r := by funext i; simp [P,pulse,hr']
    rw [he]; exact hp a ha
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro he
    obtain ⟨a,ha⟩ := (SG.joint y).exists_pos
    simpa [P] using he a ha
  | @insert i J hi ih =>
    intro he
    apply ih
    intro a ha
    obtain ⟨u,hu,hs⟩ := (x i).split_mix (y i) hr (hh i)
    let g (p : Law (A i)) := F (update (P J a) i p)
    have eq : F (P J a) = g (y i) := by
      have hh : y i = P J a i := (if_neg hi).symm
      unfold g
      rw [show update (P J a) i (y i) = P J a from
        (congrArg (update (P J a) i) hh).trans (update_eq_self _ _)]
    rw [eq,hu]
    unfold g
    rw [h.mix,h _ i u,← Law.mul,← u.const ((1-r)*F (update (P J a) i (x i))),← Law.add]
    apply Law.lower_pos
    intro b hb
    have hh : 0 < (SG.joint y).val (update a i b) :=
      ((extends_self y).supported_force (hs b hb)).support (joint_force_pos ha i b)
    have heq : P (insert i J) (update a i b) =
        update (P J a) i ((x i).mix (Law.dirac b) r hr') := by
      funext j
      by_cases hj : j = i
      · subst j; simp [P]
      simp [P,hj,update_of_ne]
    have hh' := he _ hh
    rw [heq,h.mix] at hh'
    exact hh'

theorem Multi.near (h : Multi F) (x : Profile A) (U : Joint A → Prop)
    (hp : ∀ a, U a → ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ F (pulse x a univ r)) :
    ∀ᶠ y in 𝓝 x, (∀ a, 0 < (SG.joint y).val a → U a) → 0 ≤ F y := by
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a, U a → 0 ≤ F (pulse x a univ r) := by
    apply eventually_all.mpr
    intro a
    by_cases ha : U a
    · exact (hp a ha).mono fun _ h _ => h
    exact Eventually.of_forall fun _ hh => (ha hh).elim
  obtain ⟨r,hr,hw⟩ := (hs.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact (mix_near x hw).mono fun _ hy hu => h.spike hw hy (fun a ha => hr _ (hu a ha))

end SG
