import GameTheory.Frontier.Compare

/-! No previously strict unilateral inequality becomes weak on taking
closure at the end of an interval with fixed data. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i j : I} {b : A i}
  {η a : ℝ} {C : Smoothing I η} {p : I → ℝ} {x : Profile A} {z : S → I → ℝ}
  {U : Set (I → ℝ)}

structure Front (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (a : ℝ) (U : Set (I → ℝ)) : Prop where
  scene : G.Scene T C
  live : D ⊆ Tᶜ
  mem : s ∈ D
  basin : G.Basin T C s a U
  box : ∀ p ∈ closure U, G.InAll D η p
  equal : ∀ p ∈ closure U, ∀ t ∈ D, G.W T C t p = G.W T C s p

def Cheaper (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (a : ℝ) (z : S → I → ℝ) := ∀ t ∉ T, t ∉ D → G.W T C t (z t) < a

namespace Front
variable (h : G.Front T C D s a U)
include h

theorem site (hp : p ∈ closure U) (he : G.W T C s p = a)
    (hz : G.Prices T η z) (hc : G.Cheaper T C D a z) :
    G.Site T C D s p z :=
  ⟨h.scene.obs,h.live,h.mem,h.box p hp,hz,h.equal p hp,
    fun t ht hd => (hc t ht hd).trans_eq he.symm⟩

variable [∀ i, Nonempty (A i)]

theorem enters (hp : p ∈ closure U) (hz : G.Prices T η z)
    (hg : ∀ j, G.Touched η s U j → G.Guard s x j)
    (he : G.change D s p z (force x i b) i = 0)
    (hd : fderiv ℝ (G.W T C s) p (G.change D s p z (force x i b)) < 0) :
    ∃ y ∈ U, y i = p i := by
  let v := G.change D s p z (force x i b)
  have hh (j) (hj : G.Floor η s p j) (ht : G.Touched η s U j) : 0 ≤ v j :=
    (hg _ ht).own hj (h.box p hp) hz h.scene.obs.pos.le he
  have hu (j) (hj : p j = 7/8) : v j ≤ 0 :=
    mono_price h.scene.obs h.live (h.box p hp) hz hj _
  have hv : Inward (G.low s η) (fun _ => 7/8) p v := by
    refine ⟨?_,hu⟩
    intro j hj
    by_cases ht : G.Touched η s U j
    · exact hh _ hj ht
    have hf : G.First T C s a U p j := ⟨h.basin,hp,hj,ht⟩
    refine (hf.moves h.scene hd ?_ hu).le
    intro k hk hk'
    exact hh k hk' (by_contra fun hn =>
      hk (hf.unique h.scene ⟨h.basin,hp,hk',hn⟩ EventuallyEq.rfl).2.symm)
  obtain ⟨r,hr⟩ := (h.basin.enters hp (h.scene.regular s) hv hd).exists
  exact ⟨_,hr,by simp [v,he]⟩

theorem strict (hx : G.Stays D s x) (hz : G.Prices T η z) (hc : G.Cheaper T C D a z)
    (hg : ∀ j, G.Touched η s U j → G.Guard s x j)
    (hb : ¬G.Stays D s (force x i b))
    (hl : ∀ p ∈ U, G.change D s p z (force x i b) i < 0)
    (hp : p ∈ closure U) (ht : G.Cap s η p x) : G.change D s p z (force x i b) i < 0 := by
  have hw : U ⊆ {p | G.change D s p z (force x i b) i ≤ 0} := fun _ hu => (hl _ hu).le
  have hh := closure_minimal hw
    (isClosed_le (G.change_continuous D s z (force x i b) i) continuous_const) hp
  refine (show G.change D s p z (force x i b) i ≤ 0 from hh).lt_of_ne (fun he => ?_)
  have ha := h.basin.boundary hp (fun hu => (hl p hu).ne he)
  obtain ⟨c,ec,hm,hc'⟩ := binding_exit hx hb he
  have hd := (h.site hp ha hz hc).descent ht ec hm
  rw [hc'] at hd
  obtain ⟨y,hy,hy'⟩ := h.enters hp hz hg he hd
  exact (hl y hy).ne ((G.change_same D s z (force x i b) hy').trans he)

theorem critical_strict (hp : p ∈ closure U) (ha : G.W T C s p = a)
    (hm : G.Critical T C s p) (hx : G.Stays D s x) (ht : G.Cap s η p x)
    (hz : G.Prices T η z) (hc : G.Cheaper T C D a z)
    (hg : ∀ j, G.Floor η s p j → G.Guard s x j)
    (hb : ¬G.Stays D s (force x i b)) (hl : G.change D s p z (force x i b) i ≤ 0) :
    G.change D s p z (force x i b) i < 0 := by
  refine hl.lt_of_ne (fun he => ?_)
  obtain ⟨c,ec,hm',he'⟩ := binding_exit hx hb he
  obtain ⟨j,hj,hg'⟩ := (h.site hp ha hz hc).loss hm ht ec hm'
  rw [he'] at hg'
  exact hg'.not_le ((hg j hj).own hj (h.box _ hp) hz h.scene.obs.pos.le he)

end Front
end SG.Game
