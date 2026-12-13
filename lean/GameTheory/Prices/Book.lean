import GameTheory.Prices.Trim

/-! Conditions at one ordinary label. The proposition m indicates
that a meeting has already been passed in this use of continuation.
Price membership in exterior reference components is kept separately. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s : S} {i : I}
  {η : ℝ} {C : Smoothing I η} {x y : Profile A} {P : I → I → ℝ}
  {K : Set (I → ℝ)} {Z : Quotes S I} {m : Prop} {p : I → ℝ}
  {δ : ℝ → S → I → ℝ}

structure Book (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (s : S) (K : Set (I → ℝ)) (x : Profile A) (Z : Quotes S I) (m : Prop) : Prop where
  stays : G.Stays D s x
  prices : G.FitsPrices T η Z
  cost : G.Costed T C D s K Z
  holds : ∀ y ∈ G.family D s η K x m, G.Holds D η s K Z y
  fresh : ¬m → G.Fresh D η s K Z x
  thin : m → Thin (G.component D s x)

theorem Book.base (h : G.Book T C D s K x Z m) : G.Holds D η s K Z x :=
  h.holds _ family_self

theorem Book.cap (h : G.Book T C D s K x Z m) (H : G.Obstruction T η)
    (hd : D ⊆ Tᶜ) (hp : p ∈ K) (hb : G.InAll D η p) : G.Cap s η p x :=
  (h.base.best hp).cap h.stays H.pos.le hd hb h.prices

theorem Book.test (h : G.Book T C D s K x Z m) (H : G.Obstruction T η)
    (hd : D ⊆ Tᶜ) (hp : p ∈ K) (hb : G.InAll D η p)
    (hy : y ∈ G.family D s η K x m) : G.Cap s η p y :=
  ((h.holds _ hy).best hp).cap (family_stays h.stays hy) H.pos.le hd hb h.prices

theorem Book.bottom (h : G.Book T C D s K x Z m)
    (hd : D ⊆ Tᶜ) (hs : s ∈ D) (hp : G.Preserves D E s x) (he : E ⊆ D)
    (hb : ∀ p ∈ K, G.InAll D η p)
    (hw : ∀ p ∈ K, ∀ t ∈ D, G.W T C t p = G.W T C s p)
    (ha : ∀ i, G.Anchor T C s K i (P i)) :
    G.Book T C E s K x (reprice D P Z) m := by
  have hh i := hb _ (ha i).mem
  refine ⟨hp.base h.stays,fun i => (h.prices i).fill hd (hh i),
    fun i => (ha i).credit (hh i _ hs) (ha i).mem (h.cost i) (hw _ (ha i).mem),?_,
    fun hn => (h.fresh hn).bottom h.stays hp he (fun i => (ha i).touched (hh i _ hs)),
    fun hm => (h.thin hm).sub (Stays.subset G s x he)⟩
  intro y hy i
  have hy' := family_mono he (fun _ => id) hy
  apply (ha i).term (hh i _ hs) (ha i).mem Subset.rfl he (h.holds y hy' i)
  intro _ b hb'
  have hx := hp.base h.stays
  exact (family_force hx (fun hm => (h.thin hm).sub (Stays.subset G s x he)) hy).mpr
    (hp.unilateral h.stays ((family_force h.stays h.thin hy').mp hb'))

variable [∀ i, Nonempty (A i)]

theorem Pit.book {z : S → I → ℝ} (h : G.Pit T C D s p z)
    (hx : G.Deter D s p z x) (hs : G.Source T C D δ s x) :
    G.Book T C D s {p} x (fun _ => z) False := by
  refine ⟨hx.stays,fun _ => h.prices,?_,?_,fun _ => h.fresh hx,fun hm => hm.elim⟩
  · intro i q hq _ t ht hd
    obtain rfl := mem_singleton_iff.mp hq
    exact (h.cheap t ht hd).le
  intro y hy i
  have hy' : y = x := hy.resolve_right (fun h => h.1)
  subst y
  constructor
  · intro v hv b
    obtain rfl := mem_singleton_iff.mp hv
    exact hx.feasible.best i b
  · intro _ v hv
    obtain rfl := mem_singleton_iff.mp hv
    exact hx.strict i
  intro hi
  exact hs.guard ((h.fresh hx).eligible i hi)

end SG.Game
