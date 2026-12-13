import GameTheory.Match.Retention

/-! Controller coordinates separate the sides. The side with larger coordinate minimum does not touch the controller's floor and permits all needed mixtures. -/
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

variable {X : Reps S A} {J L : Set (Joint A)}

namespace Pairing
variable (h : G.Pairing T C R P a U Y p d E v b z X Q V s B J L)
include h

theorem ray : RayIn V p (-d) := by
  rw [h.same h.old.1]; exact h.sides.upper s h.oldUse.1

theorem free (hi : Controller L i) : G.low s η i < p i := by
  have ht := h.sides.down s h.oldUse.1
  exact (show i ∈ freeAt (G.low s η) (fun _ => 7/8) p from
    by_contra fun hn => h.nz hi (ht.free i hn)).1

theorem lower_side (hi : Controller L i) (hd : 0 < d i) :
    ∀ y ∈ closure U, p i ≤ y i := by
  have hm := h.meet h.old.1
  have hn := h.shape.cell.not_alone (h.shape.thin.rect h.shape.cell.nonempty) h.lowFits hi
  exact h.band.web.above h.seed.scene.obs h.oldUse hn hm.left hm.level
    (fun _ hy => h.band.capped hy) (hm.critical (h.seed.scene.regular s)) h.sides.lower hd

theorem upper_side (hi : Controller L i) (hd : d i < 0) :
    ∀ y ∈ closure V, p i ≤ y i := by
  have hm := h.meet h.old.1
  have hc := h.upper_stays.component
  have hh := hi.mono (h.members hi hd.le)
  have hn := hc.not_alone ((h.shape.thin.sub h.upper_sub).rect hc.nonempty) h.upper_stays.fits hh
  exact h.finish.web.above h.seed.scene.obs h.new hn hm.right hm.level
    (fun _ hy => h.finish.capped hy) (hm.critical (h.seed.scene.regular s))
    h.ray (neg_pos.mpr hd)

theorem anchor_side {y} (ha : G.Anchor T C s (closure U ∪ closure V) i y) (hy : y ∈ closure U)
    (hi : Controller L i) : d i ≤ 0 := by
  by_contra! hd
  obtain ⟨q,hq,hl⟩ := h.ray.less (i:=i) (neg_neg_of_pos hd)
  exact hl.not_le ((h.lower_side hi hd _ hy).trans (ha.small q (Or.inr (subset_closure hq))))

theorem lower_flexible (hi : Controller L i) (hd : 0 < d i) (hx : Fits L x) :
    x ∈ G.family P.D s η (closure U) (P.X s B) True := by
  right
  rw [h.lower_eq]
  refine ⟨trivial,⟨i,hi,?_⟩,hx⟩
  rintro ⟨y,hy,hh⟩
  exact ((h.free hi).trans_le (h.lower_side hi hd _ hy)).ne hh.symm

theorem upper_flexible (hi : Controller L i) (hd : d i < 0) (hx : Fits L x) :
    x ∈ G.family Q.D s η (closure V) (Q.X s J) True := by
  have ht := h.members hi hd.le
  refine Or.inr ⟨trivial,⟨i,hi.mono ht,?_⟩,hx.mono ht⟩
  rintro ⟨y,hy,hh⟩
  exact ((h.free hi).trans_le (h.upper_side hi hd _ hy)).ne hh.symm

end Pairing

end Game
end SG
