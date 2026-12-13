import GameTheory.Track.Induction

/-! Application of the nested induction above the maximum of all costs. Every lower face is now attained. -/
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

variable {x : S → Profile A} {u : ℝ → S → Profile A} {w : ℝ}

theorem Band.final (h : G.Band T C R P R.top U)
    (hr : R.H = Tᶜ) (hx : ∀ s B, R.X s B = x s)
    (ha : ∀ s, ∀ v ∈ G.innerBox s η, G.W T C s v < R.top) :
    G.FinalData T C x := by
  have hl (s) (hs : s ∈ P.D) : G.low s η ∈ U := by
    have hu := (h.front s hs).basin
    have hh := (hu.sub h.here).1
    have hv : G.low s η ∈ G.innerBox s η := ⟨le_rfl,hh.1.trans hh.2⟩
    exact hu.absorb hu.convex.isPreconnected
      (fun v hv => ⟨hv,ha _ _ hv⟩) h.here hh hv
  have hm (s) (hs : s ∈ P.D) (t) (ht : t ∈ P.D) : G.level s = G.level t := by
    funext i
    exact h.aligned _ (subset_closure (hl s hs)) _ hs i rfl _ ht
  have hg (s B) (hu : G.Uses T P.D R.L s B) (i) : G.Guard s (P.X s B) i :=
    ((h.book _ _ hu).base i).low ⟨_,subset_closure (hl _ hu.1),rfl⟩
  have hp := h.web.pool hm hg
  have he (s) (hs : s ∈ P.D) : ∃ B, G.Uses T P.D R.L s B := by
    have hn := h.web.ordinary hp hs
    obtain ⟨B,hb⟩ := h.web.list s hs hn
    exact ⟨B,hs,hn,hb⟩
  choose! f hf using he
  by_cases hc : P.merged
  · right
    let y := fun s => P.X s (f s)
    exact ⟨P.D,y,P.δ,hp,h.web.ready hp hg (fun _ hs => ⟨_,(hf _ hs).2.2,rfl⟩),h.rates,
      fun _ hs => h.source _ _ (hf _ hs),fun _ hs => (h.book _ _ (hf _ hs)).thin hc⟩
  obtain ⟨hy,hk⟩ := h.rank hc
  have h' (s) (hs : s ∈ P.D) : P.X s (f s) = x s := (hy _ _ (hf _ hs)).trans (hx _ _)
  left
  refine ⟨P.D,hp,h.web.ready hp hg (fun _ hs => ⟨_,(hf _ hs).2.2,h' _ hs⟩),?_⟩
  rw [← hr]
  exact hk _ Subset.rfl x (fun _ hs => ⟨_,hf _ hs,h' _ hs⟩) (G.rank_self _ _)

theorem Scene.ceiling (h : G.Scene T C) (w : ℝ) :
    ∃ a, w < a ∧ ∀ s, ∀ v ∈ G.innerBox s η, G.W T C s v < a := by
  have he (s : S) := (show IsCompact (G.innerBox s η) from isCompact_Icc).exists_isMaxOn
    ⟨_,h.obs.inner_level s⟩ (h.regular s).continuous.continuousOn
  choose p _ hp using he
  obtain ⟨M,_,hm⟩ := finite_bound (fun s => G.W T C s (p s))
  exact ⟨max w M + 1,by linarith [le_max_left w M],fun s _ hv =>
    ((hp s hv).trans (hm s)).trans_lt (by linarith [le_max_right w M])⟩

def outset (G : Game S A) (T : Set S) (v : I → ℝ) (w a : ℝ)
    (x : S → Profile A) (u : ℝ → S → Profile A) : Run S A :=
  ⟨Tᶜ,v,w,a,G.constant T v,fun s => {G.component Tᶜ s (x s)},fun s _ => x s,
    fun t => G.adaptive T t (u t)⟩

theorem Global.seed (h : G.Global T C v x u) (H : G.Scene T C)
    (hb : G.Bottom T C v w) (hl : w < a)
    (ha : ∀ s, ∀ y ∈ G.innerBox s η, G.W T C s y < a) :
    G.Seed T C (G.outset T v w a x u) := by
  refine ⟨H,Valid.global H.obs hb,hl,fun _ hs => if_neg hs,hb.value,
    fun _ hs => hb.pit H.obs hs,fun _ hs _ hy => hb.least _ hs _ (well_sub hy).1,
    fun _ _ => Or.inl (ha _),Rates.global H.obs.bounded.normal T u,
    fun _ _ _ => singleton_nonempty _,?_,?_,?_⟩
  · intro s B hu
    have he : B = G.component Tᶜ s (x s) := hu.2.2
    rw [he]; exact ⟨(h _ hu.1).stays.component,(h _ hu.1).stays.fits⟩
  · intro s B hu; exact (h _ hu.1).source
  intro s B hu; exact (h _ hu.1).deter

theorem continuation_of_crossing (G : Game S A)
    (hc : ∀ (T : Set S) (η : ℝ) (C : Smoothing I η), G.Crossing T C) :
    G.Continuation := by
  intro T η C v w x u H hg hb hx
  have hs : G.Scene T C := ⟨H,hg⟩
  obtain ⟨a,hl,ha⟩ := hs.ceiling w
  obtain ⟨P,U,hp⟩ := Seed.finish (hc T η C) (hx.seed hs hb hl ha)
  exact hp.final rfl (fun _ _ => rfl) ha

theorem uniform_of_crossing [Nonempty I] (G : Game S A)
    (hc : ∀ (F : Game S A) (T : Set S) (η : ℝ) (C : Smoothing I η), F.Crossing T C) :
    G.HasUniform :=
  G.uniform_of_continuation fun F => F.continuation_of_crossing (hc F)

end Game
end SG
