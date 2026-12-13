import GameTheory.Prices.Family

/-! The guard from a selected product survives a restriction of
states. When only one action stays, the same inequalities follow by
a single rival's rare substitution. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D E T : Set S} {s : S} {i j : I}
  {η : ℝ} {C : Smoothing I η} {x y : Profile A} {δ : ℝ → S → I → ℝ}
  {K : Set (I → ℝ)}

theorem Eligible.mono (h : G.Eligible E s x i) (he : E ⊆ D) : G.Eligible D s x i :=
  ⟨h.1,fun _ hb => h.2 _ fun ht => hb fun _ ha _ hu => he (ht _ ha _ hu)⟩

theorem Eligible.upper (h : G.Eligible D s x i) : G.V s x i ≤ 0 := by
  rw [← G.V_avg s x i i]
  exact Law.upper _ h.1

theorem Guard.sub (h : G.Guard s x i) (he : G.Highest D E i) (hs : s ∈ E)
    (hx : G.Stays D s x) : G.Stays E s x := by
  apply G.stays_iff.mpr
  intro t ht
  have hv := sub_eq_zero.mp h.2.1
  exact (he.2 s hs t (hx.support ht)).2 (Law.eq_upper (f:=fun u => G.level u i)
    (fun u hu => (he.2 s hs u (hx.support hu)).1) hv.ge ht)

theorem Guard.keep (h : G.Guard s x i) (he : G.Highest D E i) (hs : s ∈ E)
    (hj : j ≠ i) {b : A j} (hb : G.Stays D s (force x j b)) : G.Stays E s (force x j b) := by
  apply G.stays_iff.mpr
  intro t ht
  exact (he.2 s hs t (hb.support ht)).2 (Law.eq_upper (f:=fun u => G.level u i)
    (fun u hu => (he.2 s hs u (hb.support hu)).1) (sub_nonneg.mp (h.2.2 j hj b)) ht)

theorem Eligible.highest (h : G.Eligible D s x i) (he : G.Highest D E i) (hs : s ∈ E) :
    G.Eligible E s x i := by
  refine ⟨h.1,fun b hb => ?_⟩
  by_cases ht : G.Stays D s (force x i b)
  · by_contra! hn
    apply hb
    apply G.stays_iff.mpr
    intro t hh
    exact (he.2 s hs _ (ht.support hh)).2 (Law.eq_upper (f:=fun u => G.level u i)
      (fun u hu => (he.2 s hs u (ht.support hu)).1) (sub_nonneg.mp hn) hh)
  exact h.2 _ ht

variable [∀ i, Nonempty (A i)]
theorem Source.guard (h : G.Source T C D δ s x) (he : G.Eligible D s x i) :
    G.Guard s x i := by
  obtain ⟨_,_,_,_,_,hd,hc,_⟩ := h
  exact ⟨he.1,hc.guarded (he.mono hd)⟩

theorem Alone.guard (h : G.Alone D s x i) (hg : G.Normal) (he : G.Eligible D s x i) :
    G.Guard s x i := by
  have hf := h.safe hg he
  have h₀ : G.V s x i = 0 :=
    le_antisymm he.upper (by simpa only [update_eq_self] using hf.self_of_nhds)
  refine ⟨he.1,h₀,?_⟩
  intro j hj b
  obtain ⟨a,_⟩ := (joint x).exists_pos
  obtain ⟨r,hr,hr'⟩ := (((pulse_zero x (update a j b) {j}).eventually hf).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  rw [show ({j} : Finset I) = insert j ∅ by simp,pulse_insert _ _ _ ∅ (Ioo_subset_Icc_self hr'),pulse_empty,update_self,
    update_comm hj,update_eq_self] at hr
  have hh := (G.multi_V s i).mix x j (x j) (Law.dirac b) (Ioo_subset_Icc_self hr')
  rw [update_eq_self,h₀,mul_zero,zero_add] at hh
  exact nonneg_of_mul_nonneg_right (hr.trans_eq hh) hr'.1

theorem Source.variation_guard (h : G.Source T C D δ s x) (hg : G.Normal) (hs : G.Stays D s x)
    {m : Prop} (hy : y ∈ G.family D s η K x m)
    (hi : Controller (G.component D s x) i → y = x) (he : G.Eligible D s y i) :
    G.Guard s y i := by
  by_cases hc : Controller (G.component D s x) i
  · rw [hi hc] at he ⊢
    exact h.guard he
  exact (hs.component.alone (family_fits hs hy) hc).guard hg he

end SG.Game
