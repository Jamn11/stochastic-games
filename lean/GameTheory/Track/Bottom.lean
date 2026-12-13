import GameTheory.Track.Data

/-! Restriction to a bottom component and its effect on the selection history. -/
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

omit [∀ i, Nonempty (A i)] in
theorem Access.fill (h : G.Access T C R D a z)
    (hv : ∀ t ∈ D, v ∈ G.basin T C t a (R.r t)) (E : Set S) :
    G.Access T C R E a (fill D v z) := by
  intro t ht _
  by_cases hd : t ∈ D
  · rw [fill_in hd]; exact hv _ hd
  rw [fill_out hd]; exact h _ ht hd

theorem Record.restrict (h : G.Record T C R P) {F : S → I → I → ℝ}
    (he : E ⊆ P.D) (hl : G.Listed T E R.L P.X)
    (hr : ∀ D ⊆ E, ∀ x, (∀ s ∈ D, ∃ B, G.Uses T E R.L s B ∧ P.X s B = x s) →
      G.Ranking D E x → G.Ranking D P.D x) : G.Record T C R (P.restrict E F) := by
  refine ⟨he.trans h.sub,hl,h.rates,fun _ _ hu => h.fits _ _ (hu.mono he),
    fun _ _ hu => (h.source _ _ (hu.mono he)).sub he,?_⟩
  intro hn
  obtain ⟨hx,hk⟩ := h.rank hn
  refine ⟨fun _ _ hu => hx _ _ (hu.mono he),?_⟩
  intro D hd x hs hh
  apply hk D (hd.trans he) x _ (hr D hd x hs hh)
  intro s hs'
  obtain ⟨B,hb,heq⟩ := hs s hs'
  exact ⟨B,hb.mono he,heq⟩

theorem Packet.bottom (h : G.Packet T C R P a K) (H : G.Seed T C R)
    (he : G.Sink T P.D R.L P.X E) {F : S → I → I → ℝ}
    (ha : ∀ s i, G.Anchor T C s K i (F s i)) :
    G.Packet T C R (P.restrict E F) a K := by
  have hr := h.toRecord.restrict (F:=F) he.sub (he.web h.listed).toListed
    (fun _ hd _ hs hh => he.ranking hd hh hs)
  refine ⟨hr,h.lt,h.here,fun _ hs => h.island _ (he.sub hs),
    fun _ hv _ hs _ ht => h.equal _ hv _ (he.sub hs) _ (he.sub ht),?_,?_⟩
  · intro s B hu
    exact (h.book _ _ (hu.mono he.sub)).bottom h.listed.live (he.sub hu.1)
      (he.preserves hu) he.sub (fun _ hv => h.box hv)
      (fun _ hv _ ht => h.equal _ hv _ ht _ (he.sub hu.1)) (ha s)
  intro s B hu i b hb
  apply (h.access _ _ (hu.mono he.sub) i b hb).fill
  intro t ht
  rw [H.ref t (h.sub ht)]
  exact ((h.island t ht).larger H.scene h.here hb).2 (ha s i).mem

theorem Packet.agree (h : G.Packet T C R P a K) (H : G.Seed T C R)
    (hw : G.Web T P.D R.L P.X) (hv : v ∈ K) : G.Agrees T C P.D v :=
  hw.agrees H.scene.obs C (h.box hv) fun _ _ hu =>
    (h.book _ _ hu).cap H.scene.obs hw.live hv (h.box hv)

theorem Packet.select (h : G.Packet T C R P a K) (H : G.Seed T C R)
    (ha : ∀ D ⊆ P.D, ∀ v ∈ K, G.Agrees T C D v → G.Aligned D η v) :
    ∃ Q, Q.D ⊆ P.D ∧ G.Track T C R Q a K := by
  obtain ⟨s,hs⟩ := h.listed.nonempty
  choose F hf using fun s i => anchor_exists H.scene (h.island _ hs).compact ⟨_,h.here⟩ s i
  obtain ⟨E,he⟩ := h.listed.sink
  have hh := h.bottom H he hf
  have hw := he.web h.listed
  exact ⟨_,he.sub,hh,hw,fun v hv => ha E he.sub v hv (hh.agree H hw hv)⟩

theorem Packet.trim (h : G.Packet T C R P a K) (H : G.Seed T C R)
    (ha : ∀ v ∈ K, G.Aligned P.D η v) : ∃ Q, Q.D ⊆ P.D ∧ G.Track T C R Q a K :=
  h.select H (fun _ hd _ hv _ => (ha _ hv).sub hd)

theorem Track.patch (h : G.Track T C R P a K) (H : G.Seed T C R) :
    G.Patch T C P.D a K :=
  ⟨h.island,h.aligned,fun _ hv => h.agree H h.web hv⟩

end Game
end SG
