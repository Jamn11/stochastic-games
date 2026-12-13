import GameTheory.Prices.Reprice

/-! Before the first merger it suffices to remember a local property
of the current product. If every low player has one staying action,
there is no joint exit. We verify the key restriction step here. -/
noncomputable section
open Set Filter Topology Function Finset
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D E : Set S} {s : S} {i j : I} {b : A i} {c : A j}
  {x : Profile A} {a : Joint A} {J : Finset I}

theorem NoJoint.pair (h : G.NoJoint D s x) (hx : G.Stays D s x) (hi : i ≠ j)
    (hb : G.Stays D s (force x i b)) (hc : G.Stays D s (force x j c)) :
    G.Stays D s (force (force x j c) i b) := by
  obtain ⟨d,_⟩ := (joint x).exists_pos
  let a := update (update d j c) i b
  have he : a i = b := update_self _ _ _
  have hf : a j = c := by simp [a,update_of_ne hi.symm]
  have hh : G.Stays D s (replaceAt x a {i,j}) := by
    apply h.combine hx
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro k (rfl|rfl)
    · rw [he]; exact hb
    rw [hf]; exact hc
  rw [replace_force,replace_single,he,hf] at hh
  exact hh

theorem Exit.stays_larger (e : G.Exit E s x J a) (hj : ∀ i, J ≠ {i})
    (he : E ⊆ D) (hn : G.NoJoint D s x) : G.Stays D s (replaceAt x a J) := by
  apply hn.combine (e.stays.mono he)
  intro k hk
  have hh := e.minimal {k} (Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr hk,Ne.symm (hj k)⟩)
  rw [replace_single] at hh
  exact hh.mono he

theorem Preserves.noJoint (h : G.Preserves D E s x) (he : E ⊆ D)
    (hn : G.NoJoint D s x) : G.NoJoint E s x := by
  intro J a e
  by_contra! hj
  exact e.leaves (h.exit he e (e.stays_larger hj he hn))

theorem Highest.change (h : G.Highest D E i) (hs : s ∈ E) (x : Profile A) :
    G.change E s (G.level s) G.level x i = G.V s x i := by
  apply congrArg (· - G.level s i)
  apply Law.cong
  intro t _
  by_cases ht : t ∈ E
  · rw [fill_in ht]
    exact le_antisymm (h.2 t ht s (h.1 hs)).1 (h.2 s hs t (h.1 ht)).1
  rw [fill_out ht]

theorem Highest.noJoint (h : G.Highest D E i) (hs : s ∈ E) (hg : G.Normal)
    (hn : G.NoJoint D s x) (ha : G.Alone E s x i) (he : G.Eligible E s x i)
    [∀ i, Nonempty (A i)] : G.NoJoint E s x := by
  intro J a e
  by_contra! hj
  have h₁ : i ∉ J := fun hi => e.not_alone hi (hj i) ha
  have hx := e.stays_larger hj h.1 hn
  have hh := e.gain (z:=G.level) (v:=G.level s) h₁ ((ha.safe hg he).mono
    fun _ hy => by rw [h.change hs]; exact hy)
  rw [h.change hs] at hh
  apply e.leaves
  apply G.stays_iff.mpr
  intro t ht
  exact (h.2 s hs t (hx.support ht)).2 (Law.eq_upper (f:=fun u => G.level u i)
    (fun u hu => (h.2 s hs u (hx.support hu)).1) (sub_nonneg.mp hh) ht)

end SG.Game
