import GameTheory.Frontier.Face

/-! Price lists are indexed by the deviating player. At a reached
floor, the cost bound is imposed at every contact. It is equivalent
to the bound at the minimum-cost contact. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG

abbrev Quotes (S I : Type) := I → S → I → ℝ
def diagonal {S I : Type} (Z : Quotes S I) (t : S) (i : I) := Z i t i

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i : I} {b : A i}
  {η : ℝ} {C : Smoothing I η} {p : I → ℝ} {x : Profile A} {z : S → I → ℝ}
  {Z : Quotes S I} {K U : Set (I → ℝ)}

def FitsPrices (G : Game S A) (T : Set S) (η : ℝ) (Z : Quotes S I) :=
  ∀ i, G.Prices T η (Z i)

def Credit (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (K : Set (I → ℝ)) (i : I) (z : S → I → ℝ) :=
  ∀ p ∈ K, G.Floor η s p i → ∀ t ∉ T, t ∉ D → G.W T C t (z t) ≤ G.W T C s p

def Costed (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (K : Set (I → ℝ)) (Z : Quotes S I) :=
  ∀ i, G.Credit T C D s K i (Z i)

def BestAt (G : Game S A) (D : Set S) (s : S) (p : I → ℝ) (Z : Quotes S I) (x : Profile A) :=
  ∀ i b, G.change D s p (Z i) (force x i b) i ≤ 0

def Strict (G : Game S A) (D : Set S) (s : S) (p : I → ℝ) (z : S → I → ℝ)
    (x : Profile A) (i : I) :=
  ∀ b, ¬G.Stays D s (force x i b) → G.change D s p z (force x i b) i < 0

structure Term (G : Game S A) (D : Set S) (η : ℝ) (s : S) (K : Set (I → ℝ))
    (i : I) (z : S → I → ℝ) (x : Profile A) : Prop where
  best : ∀ p ∈ K, ∀ b, G.change D s p z (force x i b) i ≤ 0
  high : ¬G.Touched η s K i → ∀ p ∈ K, G.Strict D s p z x i
  low : G.Touched η s K i → G.Guard s x i

def Holds (G : Game S A) (D : Set S) (η : ℝ) (s : S) (K : Set (I → ℝ))
    (Z : Quotes S I) (x : Profile A) :=
  ∀ i, G.Term D η s K i (Z i) x

theorem FitsPrices.diagonal (h : G.FitsPrices T η Z) : G.Prices T η (SG.diagonal Z) :=
  ⟨fun t ht => funext fun i => congrFun ((h i).final t ht) i,
    fun t ht => ⟨fun i => ((h i).live t ht).1 i,fun i => ((h i).live t ht).2 i⟩⟩

theorem BestAt.feasible (h : G.BestAt D s p Z x) (hx : G.Stays D s x) :
    G.Feasible D s p (diagonal Z) x := by
  refine ⟨hx,fun i b => ?_⟩
  rw [change_coord (i:=i) (z:=diagonal Z) (w:=Z i) (fun _ _ => rfl)]
  exact h i b

theorem BestAt.cap (h : G.BestAt D s p Z x) (hx : G.Stays D s x)
    (hη : 0 ≤ η) (hd : D ⊆ Tᶜ) (hp : G.InAll D η p) (hz : G.FitsPrices T η Z) :
    G.Cap s η p x := (h.feasible hx).cap hη hd hp hz.diagonal

theorem Strict.best (h : G.Strict D s p z x i) (b : A i) :
    G.change D s p z (force x i b) i ≤ 0 := by
  by_cases hb : G.Stays D s (force x i b)
  · simp [hb.zero]
  exact (h b hb).le

theorem Holds.best (h : G.Holds D η s K Z x) (hp : p ∈ K) :
    G.BestAt D s p Z x := fun i => (h i).best p hp

theorem Holds.guards (h : G.Holds D η s K Z x) (i : I) (hi : G.Touched η s K i) :
    G.Guard s x i := (h i).low hi

theorem Holds.same (h : G.Holds D η s K Z x) (hk : U ⊆ K)
    (ht : ∀ i, G.Touched η s K i → G.Touched η s U i) :
    G.Holds D η s U Z x :=
  fun i => ⟨fun _ hp => (h i).best _ (hk hp),fun hn _ hp =>
    (h i).high (fun h' => hn (ht i h')) _ (hk hp),fun hi => (h i).low (hi.mono hk)⟩

theorem BestAt.close (h : ∀ p ∈ U, G.BestAt D s p Z x) (hp : p ∈ closure U) : G.BestAt D s p Z x :=
  fun i b => closure_minimal (t:={p | G.change D s p (Z i) (force x i b) i ≤ 0})
    (fun _ hy => h _ hy i b)
    (isClosed_le (G.change_continuous D s _ _ _) continuous_const) hp

theorem BestAt.eligible (h : G.BestAt D s p Z x) (hf : G.Floor η s p i) (hp : G.InAll D η p)
    (hm : G.Margin D η (Z i)) : G.Eligible D s x i := by
  have hn (b) (hb : ¬G.Stays D s (force x i b)) := (hf.strong hp hm hb).trans_le (h i b)
  refine ⟨fun b => ?_,hn⟩
  by_cases hb : G.Stays D s (force x i b)
  · exact sub_nonpos.mpr ((G.trans s _).upper_pos (fun t ht => hf.max hp t (hb.support ht)))
  exact (hn b hb).le

theorem Strict.eligible (h : G.Strict D s p z x i) (hf : G.Floor η s p i) (hp : G.InAll D η p)
    (hz : G.Prices T η z) (hη : 0 ≤ η) : G.Eligible D s x i :=
  ⟨fun b => (hf.weak hp hz hη _).trans (h.best b),
    fun b hb => (hf.weak hp hz hη _).trans_lt (h b hb)⟩

end Game
end SG
