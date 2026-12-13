import GameTheory.Variation.Mix

/-! Low players' guards continue to hold whenever the varied product
satisfies the weak price bounds. Strictness of their original level
comparisons is used for all mixtures short of the endpoint. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D : Set S} {s : S} {i j : I}
  {η a : ℝ} {C : Smoothing I η} {x y : Profile A}
  {K U : Set (I → ℝ)} {Z : Quotes S I} {r : ℝ}

def Weak (G : Game S A) (D : Set S) (s : S) (K : Set (I → ℝ)) (Z : Quotes S I)
    (x : Profile A) := ∀ p ∈ K, G.BestAt D s p Z x

theorem weak_closed (G : Game S A) (D : Set S) (s : S) (K : Set (I → ℝ)) (Z : Quotes S I) :
    IsClosed {y | G.Weak D s K Z y} := by
  simp only [Weak,BestAt,setOf_forall]
  apply isClosed_iInter
  intro p
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro b
  apply isClosed_le _ continuous_const
  exact continuous_iff_continuousAt.mpr fun x => tendsto_pi_nhds.mp
    (G.change_limit D s tendsto_const_nhds tendsto_const_nhds
      (force_limit (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)) i b)) i

theorem Guard.limit {B : Type} {l : Filter B} [l.NeBot] {u : B → Profile A}
    (hu : Tendsto u l (𝓝 x)) (hh : ∀ᶠ t in l, G.Guard s (u t) i) : G.Guard s x i := by
  refine ⟨fun b => le_of_tendsto (tendsto_pi_nhds.mp (G.V_limit s (force_limit hu i b)) i)
      (hh.mono fun _ h => h.1 b),?_,fun j hj b =>
    ge_of_tendsto (tendsto_pi_nhds.mp (G.V_limit s (force_limit hu j b)) i)
      (hh.mono fun _ h => h.2.2 _ hj b)⟩
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp (G.V_limit s hu) i)
    (tendsto_const_nhds.congr' (hh.mono fun _ h => h.2.1.symm))

structure Variation (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (s : S)
    (a : ℝ) (U : Set (I → ℝ)) (x : Profile A) (Z : Quotes S I) (j : I) : Prop where
  front : G.Front T C D s a U
  book : G.Book T C D s (closure U) x Z False
  cheap : ∀ i, G.Cheaper T C D a (Z i)
  touch : ∀ i, G.Touched η s (closure U) i → G.Touched η s U i
  thin : Thin (G.component D s x)
  control : Controller (G.component D s x) j
  high : ¬G.Touched η s (closure U) j

namespace Variation
variable (h : G.Variation T C D s a U x Z j)
include h

theorem other (hi : G.Touched η s (closure U) i) :
    ¬Controller (G.component D s x) i := fun hc => h.high (h.thin i j hc h.control ▸ hi)

theorem solo : G.Solo D η s (closure U) x :=
  fun _ hi => h.book.stays.component.alone h.book.stays.fits (h.other hi)

theorem mix (hy : Fits (G.component D s x) y) (r : ℝ) :
    Fits (G.component D s x) (mixLine x y r) :=
  (h.thin.rect h.book.stays.component.nonempty).blend h.book.stays.fits hy _

theorem eligible (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hi : G.Touched η s (closure U) i) (hr : r ∈ Ico (0:ℝ) 1) :
    G.Eligible D s (mixLine x y r) i := by
  have he := (h.book.fresh id).eligible _ hi
  obtain ⟨p,hp,hi⟩ := hi
  have hv (b : A i) : G.V s (force y i b) i ≤ 0 :=
    (hi.weak (h.front.box p hp) (h.book.prices i) h.front.scene.obs.pos.le _).trans
      (hw p hp i b)
  have hm (b : A i) := ((G.multi_V s i).at_force i b).line
    (fixed_rivals h.thin h.control h.book.stays.fits hy) (Ico_subset_Icc_self hr)
  refine ⟨fun b => ?_,fun b hb => ?_⟩
  · rw [hm b]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.2.le) (he.1 b))
      (mul_nonpos_of_nonneg_of_nonpos hr.1 (hv b))
  have hn := mt (h.book.stays.component.equiv h.thin h.book.stays.fits (h.mix hy r)).mp hb
  rw [hm b]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hr.2) (he.2 b hn))
    (mul_nonpos_of_nonneg_of_nonpos hr.1 (hv b))

variable [∀ i, Nonempty (A i)]
theorem guard (hy : Fits (G.component D s x) y) (hw : G.Weak D s (closure U) Z y)
    (hi : G.Touched η s (closure U) i) : G.Guard s y i := by
  have ht : Tendsto (mixLine x y) (𝓝[<] 1) (𝓝 y) := by
    simpa only [mixLine_one] using (mixLine_continuous x y).continuousAt (x:=1)
      |>.continuousWithinAt (s:=Iio 1) |>.tendsto
  apply Guard.limit ht
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  exact (h.book.stays.component.alone (h.mix hy r) (h.other hi)).guard
    h.front.scene.obs.bounded.normal (h.eligible hy hw hi hr)

end Variation
end SG.Game
