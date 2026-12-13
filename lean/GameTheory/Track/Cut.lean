import GameTheory.Track.Band

/-! When a new floor is reached retain precisely the states maximizing its level and then a bottom component. -/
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

namespace Accept
variable (g : G.Accept T C R P a K b U)
include g

omit [∀ i, Nonempty (A i)] in
theorem highest (hs : s ∈ P.D) (hf : G.First T C s b U p i) :
    ∃ E, G.Highest P.D E i ∧ E.Nonempty ∧ ∀ t ∈ E, G.First T C t b U p i := by
  let E := {t ∈ P.D | G.level t i = G.level s i}
  refine ⟨E,⟨fun _ ht => ht.1,?_⟩,⟨s,hs,rfl⟩,?_⟩
  · rintro t ⟨ht,he⟩ r hr
    rw [he]
    refine ⟨?_,fun hh => ⟨hr,hh⟩⟩
    have hh : G.level r i - η/8 ≤ G.level s i - η/8 :=
      ((g.box hf.here _ hr).1 i).trans_eq hf.floor
    linarith
  rintro t ⟨ht,he⟩
  refine ⟨g.basin _ ht,hf.here,by rw [Floor,he]; exact hf.floor,?_⟩
  rintro ⟨y,hy,hh⟩
  exact hf.fresh ⟨y,hy,by rw [Floor,← he]; exact hh⟩

variable (h : G.Track T C R P a K) (H : G.Seed T C R)
include h H

theorem single (hs : s ∈ P.D) (hf : G.First T C s b U p i) (ht : t ∈ P.D) :
    G.Island T C t b (closure U) := by
  apply H.scene.single (g.basin _ ht)
  intro V v hm
  exact hf.excludes H.scene (H.scene.meeting hm) hm.level (hm.critical (H.scene.regular t))
    (g.agree h H hf.here s hs t ht)

theorem align (he : G.Highest P.D E i) (hf : ∀ s ∈ E, G.First T C s b U p i)
    (hv : v ∈ closure U) : G.Aligned E η v := by
  intro s hs j hj t ht
  by_cases hh : G.Touched η s U j
  · exact g.shared h (he.1 hs) hh (he.1 ht)
  have h' : G.First T C s b U v j := ⟨g.basin _ (he.1 hs),hv,hj,hh⟩
  have hi := (h'.unique H.scene (hf _ hs) EventuallyEq.rfl).2
  subst j
  exact le_antisymm (he.2 _ ht _ (he.1 hs)).1 (he.2 _ hs _ (he.1 ht)).1

theorem cut (he : G.Highest P.D E i) (hn : E.Nonempty)
    (hf : ∀ s ∈ E, G.First T C s b U p i) :
    ∃ Q, Q.D ⊆ E ∧ G.Track T C R Q b (closure U) := by
  obtain ⟨r,hr⟩ := hn
  have hr' := he.1 hr
  have hu := g.basin _ hr'
  choose F hF using fun s i => anchor_exists H.scene hu.close hu.nonempty.closure s i
  let Q := P.restrict E F
  have hd (s B) (hs : G.Uses T E R.L s B) :
      G.Book T C E s (closure U) (P.X s B) (Q.Z s B) P.merged := by
    have hh := hs.mono he.1
    exact (g.rim h H hh).highest (g.front h H hh.1) (h.source _ _ hh) (hf _ hs.1) he hs.1 (hF s)
  have hl : G.Listed T E R.L P.X :=
    ⟨h.web.toValid.highest he ⟨_,hr⟩,fun _ hs => h.web.list _ (he.1 hs),
      fun _ _ hs => (hd _ _ hs).stays⟩
  have hh : G.Record T C R Q := h.toRecord.restrict he.1 hl
    (fun _ ht _ _ hrk => hrk.highest H.scene.obs.bounded.normal he ht)
  have hi (t) (ht : t ∈ P.D) := g.single h H hr' (hf _ hr) ht
  have hc : G.Packet T C R Q b (closure U) := by
    refine ⟨hh,g.le.lt_of_ne (H.noFirst (h.sub hr') (hf _ hr)),subset_closure (g.sub h.here),
      fun _ hs => hi _ (he.1 hs),fun _ hv _ hs _ ht =>
        (g.agree h H hv _ (he.1 hs) _ (he.1 ht)).eq_of_nhds,hd,?_⟩
    intro s B hs j c hc
    apply (h.access _ _ (hs.mono he.1) j _ (g.lt.trans hc)).fill
    intro t ht
    rw [H.ref _ (h.sub ht)]
    exact ((hi _ ht).larger H.scene (subset_closure (g.sub h.here)) hc).2 (hF s j).mem
  exact hc.trim H (fun _ hv => g.align h H he hf hv)

end Accept

end Game
end SG
