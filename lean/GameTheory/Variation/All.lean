import GameTheory.Variation.Binding

/-! First equality by relative clopenness on the half-open interval,
followed by the closed weak inequalities at the endpoint. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {T D : Set S} {s : S} {i j : I}
  {η a : ℝ} {C : Smoothing I η} {x y : Profile A}
  {U : Set (I → ℝ)} {Z : Quotes S I} {m : Prop}

namespace Variation
variable (h : G.Variation T C D s a U x Z j)
include h

theorem test_near (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hex : Extends y x) (i : I) (b : A i) :
    ∀ᶠ z in 𝓝 y, Fits (G.component D s x) z → ∀ p ∈ closure U,
      G.change D s p (Z i) (force z i b) i ≤ 0 := by
  by_cases hb : G.Stays D s (force y i b)
  · refine Eventually.of_forall fun z hz p _ => ?_
    have hh := (h.book.stays.component.equiv h.thin hy hz).mp hb
    rw [hh.zero]; exact le_rfl
  obtain ⟨v,hv⟩ := anchor_exists h.front.scene h.front.basin.close
    h.front.basin.nonempty.closure s i
  have hh : ∀ᶠ z in 𝓝 y, Fits (G.component D s x) z →
      G.change D s v (Z i) (force z i b) i ≤ 0 := by
    rcases (hw v hv.mem i b).eq_or_lt with he|he
    · have hi : G.Touched η s (closure U) i := by
        by_contra hn
        exact (h.strict_high hy hw hn hv.mem b hb).ne he
      have hf := hv.touched (h.front.basin.box hv.mem) hi
      exact Eventually.of_forall fun _ hz => h.stable hz hi hf (h.binding hy hw hex hi hb hf he)
    have ht := tendsto_pi_nhds.mp (G.change_limit D s (tendsto_const_nhds (x:=v))
      (tendsto_const_nhds (x:=Z i)) (force_limit
        (tendsto_id : Tendsto id (𝓝 y) (𝓝 y)) i b)) i
    exact (ht.eventually (gt_mem_nhds he)).mono fun _ hz _ => hz.le
  exact hh.mono fun _ hz h' _ hp => (G.change_le D s _ _ (hv.small _ hp)).trans (hz h')

theorem near (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hex : Extends y x) :
    ∀ᶠ z in 𝓝 y, Fits (G.component D s x) z → G.Weak D s (closure U) Z z := by
  have hh : ∀ᶠ z in 𝓝 y, ∀ i b, Fits (G.component D s x) z → ∀ p ∈ closure U,
      G.change D s p (Z i) (force z i b) i ≤ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr (h.test_near hy hw hex i)
  exact hh.mono fun _ he hz _ hp i b => he i b hz _ hp

theorem all (hy : Fits (G.component D s x) y) : G.Holds D η s (closure U) Z y := by
  let P := fun r => G.Weak D s (closure U) Z (mixLine x y r)
  have hc : IsClosed {r | P r} := (G.weak_closed D s (closure U) Z).preimage (mixLine_continuous x y)
  have ht : Part (· ∈ Ico (0:ℝ) 1) P := by
    intro r hr
    by_cases hp : P r
    · have hn := h.near (h.mix hy r) hp (mixLine_extends x y hr)
      filter_upwards [(mixLine_continuous x y).continuousAt.eventually hn] with t hh
      exact fun _ => iff_of_true (hh (h.mix hy t)) hp
    filter_upwards [hc.isOpen_compl.mem_nhds hp] with t hh
    exact fun _ => iff_of_false hh hp
  have h₀ : P 0 := by
    rw [show P 0 = G.Weak D s (closure U) Z x by simp [P]]
    exact fun _ hp => h.book.base.best hp
  have hp : Ico (0:ℝ) 1 ⊆ {r | P r} := fun _ hr => ht.connected isPreconnected_Ico
    (fun _ h => h) ⟨le_rfl,zero_lt_one⟩ hr h₀
  have h₁ : P 1 := closure_minimal hp hc (by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩)
  apply h.holds hy
  simpa only [P,mixLine_one] using h₁

end Variation

theorem Book.widen (h : G.Book T C D s (closure U) x Z m)
    (hf : G.Front T C D s a U) (hz : ∀ i, G.Cheaper T C D a (Z i))
    (hn : ∀ i, G.Touched η s (closure U) i → G.Touched η s U i)
    (ht : Thin (G.component D s x)) : G.Book T C D s (closure U) x Z True := by
  by_cases hm : m
  · rwa [← eq_true hm]
  rw [eq_false hm] at h
  refine ⟨h.stays,h.prices,h.cost,?_,fun h => (h trivial).elim,fun _ => ht⟩
  intro y hy
  rcases hy with rfl|⟨_,⟨j,hj,hh⟩,he⟩
  · exact h.base
  exact Variation.all ⟨hf,h,hz,hn,ht,hj,hh⟩ he

end SG.Game
