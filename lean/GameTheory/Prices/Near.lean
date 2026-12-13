import GameTheory.Prices.Book

/-! Uniform persistence of the comparisons in a neighborhood of
each point of a compact piece. The exit test can be made at the
representative because staying actions are constant on the family. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i : I} {b : A i}
  {η : ℝ} {C : Smoothing I η} {x y : Profile A}
  {K : Set (I → ℝ)} {Z : Quotes S I} {m : Prop} {p : I → ℝ}

def Tests (G : Game S A) (D : Set S) (η : ℝ) (s : S) (K : Set (I → ℝ))
    (x : Profile A) (Z : Quotes S I) (m : Prop) (p : I → ℝ) :=
  ∀ y ∈ G.family D s η K x m, G.BestAt D s p Z y

theorem touched_near (G : Game S A) (s : S) (η : ℝ) (hp : p ∈ K) :
    ∀ᶠ v in 𝓝 p, ∀ i, G.Floor η s v i → G.Touched η s K i := by
  apply eventually_all.mpr
  intro i
  by_cases hi : G.Floor η s p i
  · exact Eventually.of_forall fun _ _ => ⟨_,hp,hi⟩
  have hh : IsClosed {y | G.Floor η s y i} :=
    isClosed_eq (continuous_apply i) (continuous_const (y:=G.low s η i))
  filter_upwards [hh.isOpen_compl.mem_nhds hi] with v hv
  exact fun h => (hv h).elim

namespace Book
variable (h : G.Book T C D s K x Z m)
include h

theorem high_near (hp : p ∈ K) (hi : ¬G.Touched η s K i) (b : A i) :
    ∀ᶠ v in 𝓝 p, ∀ y ∈ G.family D s η K x m, G.change D s v (Z i) (force y i b) i ≤ 0 := by
  by_cases hb : G.Stays D s (force x i b)
  · apply Eventually.of_forall
    intro v y hy
    rw [((family_force h.stays h.thin hy).mpr hb).zero]
    exact le_rfl
  apply eventually_on (G.family_compact _ _ _ _ _ _)
  intro y hy
  have hh := (h.holds y hy i).high hi p hp b (mt (family_force h.stays h.thin hy).mp hb)
  have ht := tendsto_pi_nhds.mp (G.change_limit D s
    (tendsto_fst : Tendsto Prod.fst (𝓝 p ×ˢ 𝓝 y) (𝓝 p)) (tendsto_const_nhds (x:=Z i))
    (force_limit tendsto_snd i b)) i
  exact (ht.eventually (gt_mem_nhds hh)).mono fun _ hh => hh.le

theorem near (hp : p ∈ K) :
    ∀ᶠ v in 𝓝 p, v ∈ G.innerBox s η → G.Tests D η s K x Z m v := by
  have hh : ∀ᶠ v in 𝓝 p, ∀ i b, v ∈ G.innerBox s η →
      ∀ y ∈ G.family D s η K x m, G.change D s v (Z i) (force y i b) i ≤ 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro b
    by_cases hi : G.Touched η s K i
    · obtain ⟨w,hw,hf⟩ := hi
      apply Eventually.of_forall
      intro v hv y hy
      have he : w i ≤ v i := hf.trans_le (hv.1 i)
      exact (G.change_le D s _ _ he).trans ((h.holds _ hy i).best _ hw _)
    exact (h.high_near hp hi b).mono fun _ he _ => he
  exact hh.mono fun _ he hv _ hy i b => he _ b hv _ hy

end Book
end SG.Game
