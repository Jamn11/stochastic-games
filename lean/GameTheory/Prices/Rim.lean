import GameTheory.Prices.Near

/-! The data reaching a level from below. Low status here refers to
the open component. A player who first touches on the boundary still
has strict exit bounds and can thus be treated separately. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i : I}
  {η a c : ℝ} {C : Smoothing I η} {x y : Profile A}
  {K U : Set (I → ℝ)} {Z : Quotes S I} {m : Prop} {p : I → ℝ}

structure Rim (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (U : Set (I → ℝ)) (x : Profile A) (Z : Quotes S I) (m : Prop) : Prop where
  stays : G.Stays D s x
  prices : G.FitsPrices T η Z
  cost : G.Costed T C D s (closure U) Z
  best : ∀ y ∈ G.family D s η U x m, ∀ p ∈ closure U, G.BestAt D s p Z y
  high : ∀ y ∈ G.family D s η U x m, ∀ i, ¬G.Touched η s U i →
    ∀ p ∈ closure U, G.Strict D s p (Z i) y i
  guards : ∀ y ∈ G.family D s η U x m, ∀ i, G.Touched η s U i → G.Guard s y i
  fresh : ¬m → G.Fresh D η s U Z x
  thin : m → Thin (G.component D s x)

theorem Rim.close (h : G.Rim T C D s U x Z m)
    (hn : ∀ i, G.Touched η s (closure U) i → G.Touched η s U i) :
    G.Book T C D s (closure U) x Z m := by
  have he (i) : G.Touched η s U i ↔ G.Touched η s (closure U) i :=
    ⟨fun hi => hi.mono subset_closure,hn i⟩
  refine ⟨h.stays,h.prices,h.cost,?_,fun hm => (h.fresh hm).same he,h.thin⟩
  intro y hy i
  have hy' := family_mono Subset.rfl (fun j => (he j).mp) hy
  exact ⟨fun _ hp => h.best _ hy' _ hp i,fun hi => h.high _ hy' i (mt (he i).mp hi),
    fun hi => h.guards _ hy' i (hn i hi)⟩

theorem Rim.strict (h : G.Rim T C D s U x Z m) (hi : ¬G.Touched η s U i)
    (hp : p ∈ closure U) : G.Strict D s p (Z i) x i := h.high x family_self i hi p hp

theorem Rim.cap (h : G.Rim T C D s U x Z m) (hf : G.Front T C D s c U)
    (hp : p ∈ closure U) (hy : y ∈ G.family D s η U x m) : G.Cap s η p y :=
  (h.best y hy p hp).cap (family_stays h.stays hy) hf.scene.obs.pos.le hf.live
    (hf.box _ hp) h.prices

theorem Book.rim_cost (h : G.Book T C D s K x Z m) (hf : G.Front T C D s c U)
    (_hk : K ⊆ U) (ha : ∀ p ∈ K, G.W T C s p ≤ a)
    (hl : ∀ p ∈ U, G.W T C s p ≤ a → p ∈ K)
    (ht : ∀ i, G.Touched η s U i → G.Touched η s K i)
    (hz : ∀ i, G.Cheaper T C D c (Z i)) : G.Costed T C D s (closure U) Z := by
  intro i p hp hi t h' hd
  by_cases he : p ∈ U
  · by_cases hh : G.W T C s p ≤ a
    · exact h.cost i p (hl _ he hh) hi t h' hd
    obtain ⟨y,hy,hy'⟩ := ht i ⟨p,he,hi⟩
    exact (h.cost i y hy hy' t h' hd).trans ((ha _ hy).trans (le_of_not_ge hh))
  rw [hf.basin.boundary hp he]
  exact (hz i t h' hd).le

variable [∀ i, Nonempty (A i)]

theorem Book.rim (h : G.Book T C D s K x Z m) (hf : G.Front T C D s c U)
    (hk : K ⊆ U) (ha : ∀ p ∈ K, G.W T C s p ≤ a)
    (hl : ∀ p ∈ U, G.W T C s p ≤ a → p ∈ K)
    (ht : ∀ i, G.Touched η s U i → G.Touched η s K i)
    (hz : ∀ i, G.Cheaper T C D c (Z i))
    (hb : ∀ p ∈ U, G.Tests D η s K x Z m p) : G.Rim T C D s U x Z m := by
  have he (i) : G.Touched η s K i ↔ G.Touched η s U i :=
    ⟨fun hi => hi.mono hk,ht i⟩
  have hm {y} (hy : y ∈ G.family D s η U x m) :=
    family_mono Subset.rfl (fun j => (he j).mp) hy
  have hw (y) (hy : y ∈ G.family D s η U x m) (p) (hp : p ∈ closure U) :=
    BestAt.close (fun p hp => hb p hp y (hm hy)) hp
  have hg (y) (hy : y ∈ G.family D s η U x m) (i) (hi : G.Touched η s U i) :=
    (h.holds y (hm hy) i).low (ht i hi)
  refine ⟨h.stays,h.prices,h.rim_cost hf hk ha hl ht hz,hw,?_,hg,
    fun hh => (h.fresh hh).same he,h.thin⟩
  intro y hy i hi p hp b hh
  have hs := family_stays h.stays (hm hy)
  exact hf.high hi hs (h.prices i) (hz i) (hg y hy) hh
    (fun _ ht => hb _ ht _ (hm hy) i b) hp ((hw _ hy _ hp).cap hs
      hf.scene.obs.pos.le hf.live (hf.box _ hp) h.prices)

end SG.Game
