import GameTheory.Prices.Rim

/-! A first contact promotes a coordinate to low status. If the
coordinate is a controller the extra tests stop for that controller.
Every other newly required guard holds by the unique-action test. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s : S} {i : I}
  {η a : ℝ} {C : Smoothing I η} {x y : Profile A} {P : I → I → ℝ}
  {U : Set (I → ℝ)} {Z : Quotes S I} {m : Prop} {p : I → ℝ}
  {δ : ℝ → S → I → ℝ}

namespace Rim
variable (h : G.Rim T C D s U x Z m) (hf : G.Front T C D s a U)
  (hs : G.Source T C D δ s x)
include h hf hs

theorem promote (he : E ⊆ D) (hy : y ∈ G.family E s η (closure U) x m) :
    G.Holds D η s (closure U) Z y := by
  have hy' := family_mono he (fun _ hi => hi.mono subset_closure) hy
  intro i
  refine ⟨fun _ hp => h.best _ hy' _ hp i,
    fun hi => h.high _ hy' i (fun ht => hi (ht.mono subset_closure)),?_⟩
  intro hi
  by_cases ht : G.Touched η s U i
  · exact h.guards _ hy' i ht
  obtain ⟨p,hp,hi'⟩ := hi
  have hh := (h.high _ hy' i ht _ hp).eligible hi' (hf.box _ hp)
    (h.prices i) hf.scene.obs.pos.le
  apply hs.variation_guard hf.scene.obs.bounded.normal h.stays hy' _ hh
  intro h₁
  rcases hy with hy|⟨hm,⟨j,hj,hn⟩,_⟩
  · exact hy
  have he' := h.thin hm i j h₁ (hj.mono (Stays.subset G s x he))
  subst j
  exact (hn ⟨_,hp,hi'⟩).elim

theorem reduce (he : G.Trims D E η s U (closure U) x) (hx : G.Stays E s x)
    (ha : ∀ i, G.Anchor T C s (closure U) i (P i)) :
    G.Book T C E s (closure U) x (reprice D P Z) m := by
  have hp i := hf.box _ (ha i).mem
  have ht (hm : m) := (h.thin hm).sub (Stays.subset G s x he.sub)
  refine ⟨hx,fun i => (h.prices i).fill hf.live (hp i),
    fun i => (ha i).credit (hp i _ hf.mem) (ha i).mem (h.cost i) (hf.equal _ (ha i).mem),?_,
    fun hm => (h.fresh hm).first h.stays he (fun i => (ha i).touched (hp i _ hf.mem))
      (fun i _ => hp i) h.prices hf.scene.obs.pos.le (fun i _ hi => h.strict hi (ha i).mem),ht⟩
  intro y hy i
  have hy' := family_mono he.sub he.mono hy
  apply (ha i).term (hp i _ hf.mem) (ha i).mem Subset.rfl he.sub (h.promote hf hs he.sub hy i)
  intro hi b hb
  exact (family_force hx ht hy).mpr
    (he.keep i (Or.inr hi) b ((family_force h.stays h.thin hy').mp hb))

theorem guard (hi : G.First T C s a U p i) : G.Guard s x i :=
  hs.guard ((h.strict hi.fresh hi.here).eligible hi.floor (hf.box _ hi.here)
    (h.prices i) hf.scene.obs.pos.le)

theorem highest (hi : G.First T C s a U p i) (he : G.Highest D E i) (ht : s ∈ E)
    (ha : ∀ j, G.Anchor T C s (closure U) j (P j)) :
    G.Book T C E s (closure U) x (reprice D P Z) m := by
  have hg := h.guard hf hs hi
  have hh := (h.strict hi.fresh hi.here).eligible hi.floor (hf.box _ hi.here)
    (h.prices i) hf.scene.obs.pos.le
  exact h.reduce hf hs (he.trims ht hf.scene.obs.bounded.normal
    ⟨_,hi.here,hi.floor⟩ hi.fresh (fun _ hi => hi.mono subset_closure) hg hh)
    (hg.sub he ht h.stays) ha

end Rim
end SG.Game
