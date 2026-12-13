import GameTheory.Frontier.First

/-! Price comparisons without conditioning on departure. Changes in
the internal promise have slope equal to minus the departure rate. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i j : I} {b : A i}
  {η a : ℝ} {C : Smoothing I η} {p v : I → ℝ} {x : Profile A} {z w : S → I → ℝ}

theorem change_sub (G : Game S A) (D : Set S) (s : S) (v p : I → ℝ) (z : S → I → ℝ)
    (x : Profile A) (i : I) : G.change D s v z x i - G.change D s p z x i =
      G.leave D s x * (p i - v i) := by
  by_cases hh : G.Stays D s x
  · simp [hh.zero,leave_zero.mpr hh]
  have he := Law.depart (leave_pos.mpr hh)
  rw [depart_change he,depart_change he,leave]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

theorem change_same (G : Game S A) (D : Set S) (s : S) (z : S → I → ℝ)
    (x : Profile A) (h : v i = p i) : G.change D s v z x i = G.change D s p z x i :=
  sub_eq_zero.mp (by rw [G.change_sub,h,sub_self,mul_zero])

theorem change_le (G : Game S A) (D : Set S) (s : S) (z : S → I → ℝ)
    (x : Profile A) (h : p i ≤ v i) : G.change D s v z x i ≤ G.change D s p z x i :=
  sub_nonpos.mp (by rw [G.change_sub]
                    exact mul_nonpos_of_nonneg_of_nonpos (G.leave_unit _ _ _).1 (sub_nonpos.mpr h))

theorem change_lt (h : ¬ G.Stays D s x) (z : S → I → ℝ)
    (hi : p i < v i) : G.change D s v z x i < G.change D s p z x i :=
  sub_neg.mp (by rw [G.change_sub]; exact mul_neg_of_pos_of_neg (leave_pos.mpr h) (sub_neg.mpr hi))

theorem change_coord (hz : ∀ t ∉ D, z t i = w t i) (G : Game S A) (s : S)
    (p : I → ℝ) (x : Profile A) : G.change D s p z x i = G.change D s p w x i := by
  apply congrArg (· - p i)
  apply Law.cong
  intro t _
  by_cases ht : t ∈ D
  · rw [fill_in ht,fill_in ht]
  rw [fill_out ht,fill_out ht,hz t ht]

theorem change_continuous (G : Game S A) (D : Set S) (s : S)
    (z : S → I → ℝ) (x : Profile A) (i : I) : Continuous (fun v => G.change D s v z x i) :=
  continuous_iff_continuousAt.mpr fun v => tendsto_pi_nhds.mp
    (G.change_limit D s (tendsto_id : Tendsto id (𝓝 v) (𝓝 v)) tendsto_const_nhds
      tendsto_const_nhds) i

theorem Guard.rival (hg : G.Guard s x j) (hi : i ≠ j)
    (hf : G.Floor η s p j) (hv : G.InAll D η p)
    (hz : G.Prices T η z) (hη : 0 ≤ η) (b : A i) :
    0 ≤ G.change D s p z (force x i b) j :=
  (hg.2.2 i hi b).trans (hf.weak hv hz hη _)

theorem Guard.own (hg : G.Guard s x j) (hf : G.Floor η s p j) (hv : G.InAll D η p)
    (hz : G.Prices T η z) (hη : 0 ≤ η)
    (he : G.change D s p z (force x i b) i = 0) : 0 ≤ G.change D s p z (force x i b) j := by
  by_cases hj : i = j
  · subst j; exact he.ge
  exact hg.rival hj hf hv hz hη b

theorem mono_price (H : G.Obstruction T η) (hd : D ⊆ Tᶜ) (hv : G.InAll D η p)
    (hz : G.Prices T η z) (hi : p j = 7/8) (x : Profile A) [∀ i, Nonempty (A i)] :
    G.change D s p z x j ≤ 0 :=
  sub_nonpos.mpr (((G.trans s x).upper fun t => (hz.fill hd hv).upper H t j).trans_eq hi.symm)

theorem binding_exit (hx : G.Stays D s x) (hb : ¬G.Stays D s (force x i b))
    (he : G.change D s p z (force x i b) i = 0) :
    ∃ a, G.Exit D s x {i} a ∧ G.Matches s x {i} a (fill D p z) p ∧
      replaceAt x a {i} = force x i b := by
  obtain ⟨c,_⟩ := (joint x).exists_pos
  have ha : update c i b i = b := update_self _ _ _
  refine ⟨_,unilateral hx (Law.depart (leave_pos.mpr hb)) _ ha,?_,by rw [replace_single,ha]⟩
  intro j hj
  obtain rfl := Finset.mem_singleton.mp hj
  rw [ha]
  exact sub_eq_zero.mp he

end SG.Game
