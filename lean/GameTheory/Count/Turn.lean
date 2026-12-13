import GameTheory.Count.Limit

/-! Near the meeting the departure contribution is the same on either side. The staying contribution is added precisely when the common input is in the opposite well. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S]
namespace Game
variable [∀ i, Nonempty (A i)] {G : Game S A} {T D E : Set S} {s t : S} {i j : I}
  {η a b c : ℝ} {C : Smoothing I η} {p v : I → ℝ} {K U V : Set (I → ℝ)}
  {R : Run S A} {P : Crew S A} {B : Set (Joint A)} {z : S → I → ℝ}

variable {Y : S → Set (I → ℝ)} {d : I → ℝ} {x : Profile A}
  {w : S → I → ℝ} {Q : Crew S A} {R' : Run S A}

def leavingCount (G : Game S A) (D : Set S) (s : S) (p : I → ℝ) (z : S → I → ℝ)
    (V : Set (I → ℝ)) : Counts :=
  (playerChart A).index (G.stageMap s (fill D p z))
    (fun x => ¬G.Stays D s x ∧ G.earn s x (fill D p z) ∈ V)

variable {Z : Type} {l : Filter Z} {f : Z → I → ℝ} {y : Z → Profile A} {k : Prop}

namespace Launch
variable (h : G.Launch T C R P a U Y p d E v b z)
include h

theorem select_near (hs : s ∈ P.D) (hn : G.Nash s x (fill P.D p z))
    (hf : Tendsto f l (𝓝 p)) (hy : Tendsto y l (𝓝 x))
    (hb : ∀ᶠ r in l, G.InAll P.D η (f r)) (hk : ∀ᶠ r in l, f r ∈ Y s ↔ k) :
    ∀ᶠ r in l, G.Nash s (y r) (fill P.D (f r) z) →
      (G.earn s (y r) (fill P.D (f r) z) ∈ Y s ↔
        (G.Stays P.D s x ∧ k) ∨ (¬G.Stays P.D s x ∧ G.earn s x (fill P.D p z) ∈ Y s)) := by
  have hw := fill_limit P.D hf (tendsto_const_nhds (x:=z))
  have hi := h.isolated hs hn hw hy
  by_cases hx : G.Stays P.D s x
  · filter_upwards [hi,hk] with r hr hr'
    intro hh
    rw [((hr hh).mpr hx).earn (v:=f r) (fun _ ht => fill_in ht)]
    simpa only [hx,true_and,not_true_eq_false,false_and,or_false] using hr'
  have hd := h.departure hs hn hx
  have ht := G.earn_limit s hy hw
  have hl := ((h.seed.scene.regular s).continuous.continuousAt.tendsto.comp ht).eventually
    (gt_mem_nhds hd.2)
  filter_upwards [hl,hb,ht.eventually ((h.sides.meet _ hs).right.part _ hd)] with r hr ha he
  intro hh
  have hu := he ⟨hh.inner h.seed.scene.obs (h.prices.fill h.band.web.live ha),hr⟩
  simpa only [hx,false_and,not_false_eq_true,true_and,false_or] using hu

theorem turn (hs : s ∈ P.D) (hf : Tendsto f l (𝓝 p))
    (hb : ∀ᶠ r in l, G.InAll P.D η (f r)) (hk : ∀ᶠ r in l, f r ∈ Y s ↔ k) :
    ∀ᶠ r in l, G.intoCount s (Y s) (fill P.D (f r) z) =
      (if k then G.stayingCount P.D s p z else 0) + G.leavingCount P.D s p z (Y s) := by
  let F := G.stageMap s (fill P.D p z)
  let M := fun r => G.stageMap s (fill P.D (f r) z)
  let L := fun x => G.Stays P.D s x ∧ k
  let N := fun x => ¬G.Stays P.D s x ∧ G.earn s x (fill P.D p z) ∈ Y s
  have ha : Part (fixed F) L := (h.part hs).inter (fun _ _ => Eventually.of_forall fun _ _ => Iff.rfl)
  have hc := G.stage_map s (fill P.D p z)
  have he : (playerChart A).index F L = if k then G.stayingCount P.D s p z else 0 := by
    split
    next ht => exact (playerChart A).index_congr hc ha (fun _ _ => and_iff_left ht)
    next ht => exact (playerChart A).index_zero hc (fun _ _ hl => ht hl.2)
  have hm : Perturb M l F := by
    intro x
    have hu := fill_limit P.D (hf.comp (tendsto_fst (g:=𝓝 x))) (tendsto_const_nhds (x:=z))
    have hv := G.stage_continuous (Z:=(S → I → ℝ) × Profile A) s continuous_fst continuous_snd
    exact hv.continuousAt.tendsto.comp (hu.prodMk_nhds tendsto_snd)
  have ht : ∀ᶠ r in l, G.intoCount s (Y s) (fill P.D (f r) z) =
      (playerChart A).index F (fun x => L x ∨ N x) := by
    apply (playerChart A).index_moving (g:=M) hc (ha.union (h.leaving_part hs)) hm
      (fun _ => G.stage_map _ _)
    intro x hx
    have hs' : Tendsto Prod.fst (l ×ˢ 𝓝 x) l := tendsto_fst
    exact (h.select_near hs (G.stage_fixed.mp hx) (hf.comp hs') tendsto_snd
      (hs'.eventually hb) (hs'.eventually hk)).mono fun _ hh hy => hh (G.stage_fixed.mp hy)
  have hh := (playerChart A).index_add hc ha (h.leaving_part hs)
    (fun _ _ hl hn => hn.1 hl.1)
  exact ht.mono fun _ hu => hu.trans (hh.trans (congrArg (· + G.leavingCount P.D s p z (Y s)) he))

end Launch

end Game
end SG
