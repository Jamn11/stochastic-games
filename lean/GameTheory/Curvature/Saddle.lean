import GameTheory.Curvature.Exposed

/-! Structure of all feasible components at a meeting. The geometric
inputs are constrained stationarity and an affine upper bound on a
nonzero line tangent to the active face. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {x : Profile A}
  {η : ℝ} {C : Smoothing I η} {v : I → ℝ} {i : I} {z : S → I → ℝ}
  {B : Set (Joint A)}

structure Saddle (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (v : I → ℝ) : Prop where
  critical : G.Critical T C s v
  tangent : ∃ d, G.UpperLine T C D s v d ∧ ∀ i, G.Floor η s v i → d i = 0

structure Simple (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ)
    (B : Set (Joint A)) : Prop where
  cell : G.Cell D s B
  thin : Thin B
  pure : ∀ a ∈ B, (G.q s a).Deterministic
  strict : ∀ x, Fits B x → G.Deter D s v z x

theorem Saddle.alone (h : G.Saddle T C D s v) (hs : G.Stays D s x)
    (hx : G.Cap s η v x) (hi : G.Floor η s v i) [∀ i, Nonempty (A i)] :
    G.Alone D s x i := by
  obtain ⟨_,hd,hf⟩ := h.tangent
  exact hd.alone hs hx (hf i hi)

variable [∀ i, Nonempty (A i)]

theorem Saddle.strict {b : A i} (h : G.Saddle T C D s v) (hs : G.Site T C D s v z)
    (ht : G.Stays D s x) (hx : G.Cap s η v x)
    (he : ∀ j, G.Floor η s v j → G.Eligible D s x j)
    (hb : ¬G.Stays D s (force x i b)) (hl : G.change D s v z (force x i b) i ≤ 0) :
    G.change D s v z (force x i b) i < 0 := by
  refine hl.lt_of_ne (fun hh => ?_)
  obtain ⟨j,hj,ha⟩ := hs.binding h.critical ht hx hb hh he
  exact ha (h.alone ht hx hj)

theorem Saddle.deter (h : G.Saddle T C D s v) (hs : G.Site T C D s v z)
    (hm : G.Margin D η z) (hx : G.Feasible D s v z x) :
    G.Deter D s v z x ∧ G.NoJoint D s x := by
  have he (j) (hj : G.Floor η s v j) := hj.eligible hs.box hm hx
  refine ⟨⟨hx.stays,fun i b hb => h.strict hs hx.stays (hs.cap hx) he hb (hx.best i b)⟩,?_⟩
  intro J a e
  by_contra! hn
  obtain ⟨j,hj,ha⟩ := hs.exposes h.critical (hs.cap hx) e (e.matches hn) he
  exact ha (h.alone hx.stays (hs.cap hx) hj)

theorem Saddle.simple (h : G.Saddle T C D s v) (hs : G.Site T C D s v z)
    (hm : G.Margin D η z) (hc : G.Cell D s B) (hx : Fits B x)
    (hf : G.Feasible D s v z x) : G.Simple D s v z B := by
  have hh := feasible_part (fun _ hu => h.deter hs hm hu)
  have he (y) (hy : Fits B y) := (hc.connected hx hy _ hh).mp hf
  have hr := hc.rect (fun y hy => (h.deter hs hm (he y hy)).2)
  obtain ⟨_,hd,_⟩ := h.tangent
  refine ⟨hc,hd.thin hc hr (fun y hy => hs.cap (he y hy)),?_,
    fun y hy => (h.deter hs hm (he y hy)).1⟩
  intro a ha
  have hp := he _ (fits_point.mpr ha)
  exact hd.successor hp.stays (hs.cap hp) (by simp)

theorem Simple.count (h : G.Simple D s v z B) :
    Part (fixed (G.stageMap s (fill D v z))) (Fits B) ∧ G.count D s v z B = 1 :=
  count_strict h.cell (h.thin.rect h.cell.nonempty) h.strict

end SG.Game
