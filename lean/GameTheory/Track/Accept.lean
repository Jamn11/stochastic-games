import GameTheory.Track.Start

/-! An accepted level keeps the common component, all earlier points at low cost, the old face list and the same weak tests. -/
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

def CheckAt (G : Game S A) (T : Set S) (η : ℝ) (R : Run S A) (P : Crew S A)
    (K : Set (I → ℝ)) (v : I → ℝ) :=
  (∀ s ∈ P.D, ∀ i, G.Floor η s v i → G.Touched η s K i) ∧
    (∀ s B, G.Uses T P.D R.L s B → v ∈ G.innerBox s η →
      G.Tests P.D η s K (P.X s B) (P.Z s B) P.merged v)

structure Accept (G : Game S A) (T : Set S) (C : Smoothing I η) (R : Run S A)
    (P : Crew S A) (a : ℝ) (K : Set (I → ℝ)) (b : ℝ) (U : Set (I → ℝ)) : Prop where
  lt : a < b
  le : b ≤ R.top
  sub : K ⊆ U
  basin : ∀ s ∈ P.D, G.Basin T C s b U
  old : ∀ s ∈ P.D, ∀ v ∈ U, G.W T C s v ≤ a → v ∈ K
  check : ∀ v ∈ U, G.CheckAt T η R P K v

omit [∀ i, Nonempty (A i)] in
theorem check_near (hb : ∀ s B, G.Uses T P.D R.L s B →
    G.Book T C P.D s K (P.X s B) (P.Z s B) P.merged)
    (hv : v ∈ K) : ∀ᶠ y in 𝓝 v, G.CheckAt T η R P K y := by
  apply Eventually.and
  · exact (Set.toFinite P.D).eventually_all.mpr fun s _ => G.touched_near s η hv
  apply eventually_all.mpr
  intro s
  apply eventually_all.mpr
  intro B
  by_cases hu : G.Uses T P.D R.L s B
  · exact ((hb s B hu).near hv).mono fun _ hh _ => hh
  exact Eventually.of_forall fun _ h => (hu h).elim

theorem Track.extend (h : G.Track T C R P a K) (H : G.Seed T C R) :
    ∃ b U, G.Accept T C R P a K b U := by
  obtain ⟨b,⟨U,hu,hc⟩,hb⟩ := (((h.patch H).grow h.web.nonempty H.scene h.here
    (fun _ hv => check_near h.book hv)).and (Ioc_mem_nhdsGT h.lt)).exists
  exact ⟨b,U,hu.lt,hb.2,hu.sub,hu.basin,fun _ hs _ hv => hu.old _ hs _ (subset_closure hv),
    fun _ hv => hc _ (subset_closure hv)⟩

namespace Accept
variable (g : G.Accept T C R P a K b U)
include g

omit [∀ i, Nonempty (A i)] in
theorem box (hv : v ∈ closure U) : G.InAll P.D η v :=
  fun _ hs => (g.basin _ hs).box hv

omit [∀ i, Nonempty (A i)] in
theorem touched (hs : s ∈ P.D) (hi : G.Touched η s U i) : G.Touched η s K i := by
  obtain ⟨p,hp,hh⟩ := hi
  exact (g.check _ hp).1 _ hs _ hh

omit [∀ i, Nonempty (A i)] in
theorem tests (hu : G.Uses T P.D R.L s B) (hv : v ∈ U) :
    G.Tests P.D η s K (P.X s B) (P.Z s B) P.merged v :=
  (g.check _ hv).2 _ _ hu (g.basin s hu.1 |>.sub hv).1

variable (h : G.Track T C R P a K) (H : G.Seed T C R)
include h H

theorem agree (hv : v ∈ closure U) : G.Agrees T C P.D v := by
  apply h.web.agrees H.scene.obs C (g.box hv)
  intro s B hu
  have hh := h.book _ _ hu
  exact (BestAt.close (fun _ hy => g.tests hu hy _ family_self) hv).cap hh.stays
    H.scene.obs.pos.le h.web.live (g.box hv) hh.prices

theorem front (hs : s ∈ P.D) : G.Front T C P.D s b U :=
  ⟨H.scene,h.web.live,hs,g.basin _ hs,fun _ hv => g.box hv,
    fun _ hv _ ht => (g.agree h H hv _ ht _ hs).eq_of_nhds⟩

theorem rim (hu : G.Uses T P.D R.L s B) :
    G.Rim T C P.D s U (P.X s B) (P.Z s B) P.merged :=
  (h.book _ _ hu).rim (g.front h H hu.1) g.sub (h.island _ hu.1).bound (g.old _ hu.1)
    (fun _ => g.touched hu.1) (fun i => (h.access _ _ hu i b g.lt).cheap)
    (fun _ hv => g.tests hu hv)

end Accept

end Game
end SG
