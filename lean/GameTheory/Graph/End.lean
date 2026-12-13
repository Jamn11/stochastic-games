import GameTheory.Graph.Paths

/-! Identifying the last group as a single unmarked class. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D B : Set S} {s : S} {L : Labels S A} {X : Reps S A}
  {x : Profile A} {i : I} {b : A i}

def Guard (G : Game S A) (s : S) (x : Profile A) (i : I) :=
  (∀ b, G.V s (force x i b) i ≤ 0) ∧ G.Guarded s x i

theorem guards_test (hg : ∀ i, G.Guard s x i) : G.Test G.level s x (G.level s) 0 :=
  test_iff.mpr (fun i b => by rw [add_zero]; exact sub_nonpos.mp ((hg i).1 b))

theorem Web.pool (h : G.Web T D L X) (hm : ∀ s ∈ D, ∀ t ∈ D, G.level s = G.level t)
    (hx : ∀ s B, G.Uses T D L s B → ∀ i, G.Guard s (X s B) i) : G.Pool T D := by
  apply h.toDomain.pool
  refine ⟨h.nonempty,h.live,hm,fun s hs e he =>
    h.communicates (fun t ht => hm t ht s hs) ?_ he⟩
  intro t B ht
  rw [hm s hs t ht.1]
  exact guards_test (hx _ _ ht)

theorem ClassSet.mark (h : G.ClassSet T B) (hs : s ∈ B) (hx : G.Stays B s x)
    (hg : ∀ i, G.Guard s x i) (hb : ¬G.Stays B s (force x i b))
    (he : 0 ≤ G.V s (force x i b) i) : ∃ q, G.Mark T B q := by
  let p := G.trans s (force x i b)
  have hp : p.Depart B (p.rate B) (p.outside B) := Law.depart (leave_pos.mpr hb)
  refine ⟨_,h,s,hs,x,⟨hx,guards_test hg⟩,i,b,_,hp,fun j => ?_⟩
  have hn : 0 ≤ G.V s (force x i b) j := by
    by_cases hj : i = j
    · subst j; exact he
    exact (hg j).2.2 i hj b
  have hh : G.level s j ≤ p.avg (fun t => G.level t j) := sub_nonneg.mp hn
  rw [hp.split (fun t => G.level t j) (G.level s j) (fun t ht => congrFun
    (h.equal t ht s hs) j)] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((le_add_iff_nonneg_right _).mp hh) hp.pos)

theorem Pool.eligible (h : G.Pool T B) (hv : G.Valid T B) (hs : s ∈ B)
    (hx : G.Stays B s x) (hg : ∀ i, G.Guard s x i) (i : I) : G.Eligible B s x i := by
  refine ⟨(hg i).1,fun b hb => lt_of_not_ge (fun he => hv.ordinary h hs ?_)⟩
  rw [Marked,h.full s hs]
  exact h.mark hs hx hg hb he

theorem Web.ready (h : G.Web T D L X) (hp : G.Pool T D)
    (hx : ∀ s B, G.Uses T D L s B → ∀ i, G.Guard s (X s B) i)
    {y : S → Profile A} (hy : ∀ s ∈ D, ∃ B ∈ L s, X s B = y s) : G.Ready D y := by
  have hh (s) (hs : s ∈ D) : G.Stays D s (y s) ∧ ∀ i, G.Guard s (y s) i := by
    obtain ⟨B,hb,he⟩ := hy s hs
    rw [← he]
    have hu : G.Uses T D L s B := ⟨hs,h.ordinary hp hs,hb⟩
    exact ⟨h.stays _ _ hu,hx _ _ hu⟩
  exact ⟨fun s hs => (hh s hs).1,fun s hs =>
    hp.eligible h.toValid hs (hh s hs).1 (hh s hs).2⟩

end SG.Game
