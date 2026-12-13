import GameTheory.Meeting.Peak

/-! At a meeting, every marked transition is deterministic. Its successor's entire opposite component lies in the opposite component at the source. -/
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

namespace Junction
variable (h : G.Junction T C R P a U Y p d)
include h

theorem follow (hs : s ∈ P.D) (hm : G.Marked T s)
    (ht : 0 < (G.route T s).val t) {y} (hy : y ∈ G.innerBox t η) :
    y ∈ G.innerBox s η ∧ G.W T C s y ≤ G.W T C t y := by
  have hl : t ∉ T := h.band.web.live (h.band.web.routes s hs hm t ht)
  have hd := h.sides.deterministic h.band.web.toValid hs hm
  have hm' := hm.spec
  rw [Law.eq_dirac_of_support _ (fun u hu => hd u hu t ht)] at hm'
  let z := update G.level t y
  have hz : G.Prices T η z := by
    constructor
    · intro u hu
      exact update_of_ne (show u ≠ t from fun he => hl (he ▸ hu)) _ _
    intro u _
    by_cases he : u = t
    · subst u; simpa [z] using hy
    rw [show z u = G.level u from update_of_ne he _ _]
    exact h.seed.scene.obs.inner_level _
  have hv : (Law.dirac t).vector z = y := by ext i; simp [Law.vector,z]
  have hb := hm'.output h.seed.scene.obs hz (h.band.web.self hs)
  have hc := (hm'.transfer h.seed.scene.obs C (h.band.web.self hs) hz).bound
  rw [hv] at hb hc
  exact ⟨hb,by simpa [z,charge,hl] using hc⟩

theorem peak_stable (k : G.Peak T C P.D Y E v b) (hs : s ∈ E) (ht : t ∈ P.D)
    (hw : ∀ y ∈ G.innerBox t η, y ∈ G.innerBox s η ∧ G.W T C s y ≤ G.W T C t y) :
    t ∈ E := by
  have hr := h.sides.meet _ (k.sub hs)
  have hf := h.sides.meet _ ht
  obtain ⟨r,hr',hf'⟩ := ((h.sides.upper _ (k.sub hs)).and (h.sides.upper _ ht)).exists
  have he : Y t ⊆ Y s := by
    apply hr.right.absorb hf.right.conn _ hr' hf'
    intro y hy
    obtain ⟨hb,hl⟩ := hf.right.sub hy
    exact ⟨(hw y hb).1,(hw y hb).2.trans_lt hl⟩
  by_contra hn
  obtain ⟨y,hy,hl⟩ := k.smaller t ht hn
  exact hl.not_le ((k.min _ hs _ (he hy)).trans (hw _ (hf.right.sub hy).1).2)

theorem valid (k : G.Peak T C P.D Y E v b) : G.Valid T E := by
  refine ⟨⟨k.nonempty,k.sub.trans h.band.web.live,?_⟩,?_⟩
  · intro s hs t ht
    have hu := k.sub hs
    have hc := G.cluster_class (h.band.web.live hu)
    have hh := h.band.web.self hu
    apply h.peak_stable k hs (h.band.web.whole _ hu ht)
    intro y hy
    exact ⟨hc.in_all ht hy _ hh,(hc.agrees h.seed.scene.obs C ht hy _ hh _ ht).eq_of_nhds.le⟩
  intro s hs hm t ht
  exact h.peak_stable k hs (h.band.web.routes _ (k.sub hs) hm t ht)
    (fun _ hy => h.follow (k.sub hs) hm ht hy)

end Junction

end Game
end SG
