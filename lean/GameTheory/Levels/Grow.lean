import GameTheory.Levels.Spread

/-! The common component immediately above a level. The property P
can encode any finite family of strict inequalities on the old piece. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s t : S}
  {η a b : ℝ} {C : Smoothing I η} {x : I → ℝ} {K U : Set (I → ℝ)}

structure Patch (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (a : ℝ)
    (K : Set (I → ℝ)) : Prop where
  island : ∀ s ∈ D, G.Island T C s a K
  aligned : ∀ x ∈ K, G.Aligned D η x
  agree : ∀ x ∈ K, G.Agrees T C D x

structure Grows (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (a b : ℝ) (K U : Set (I → ℝ)) : Prop where
  lt : a < b
  sub : K ⊆ U
  basin : ∀ s ∈ D, G.Basin T C s b U
  aligned : ∀ x ∈ closure U, G.Aligned D η x
  old : ∀ s ∈ D, ∀ x ∈ closure U, G.W T C s x ≤ a → x ∈ K

theorem Patch.sub (h : G.Patch T C D a K) (he : E ⊆ D) : G.Patch T C E a K :=
  ⟨fun _ hs => h.island _ (he hs),fun _ hx => (h.aligned _ hx).sub he,
    fun _ hx _ hs _ ht => h.agree _ hx _ (he hs) _ (he ht)⟩

theorem Patch.box (h : G.Patch T C D a K) (hx : x ∈ K) : G.InAll D η x :=
  fun _ hs => (h.island _ hs).box hx

theorem Aligned.near (ha : G.Aligned D η x) : ∀ᶠ y in 𝓝 x, G.Aligned D η y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ s i, G.Floor η s y i → G.Floor η s x i := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro i
    by_cases hi : G.Floor η s x i
    · exact Eventually.of_forall fun _ _ => hi
    filter_upwards [(isClosed_eq (continuous_apply i)
      (continuous_const : Continuous (fun _ : I → ℝ => G.low s η i))).isOpen_compl.mem_nhds hi] with y hy
    exact fun hf => (hy hf).elim
  exact he.mono fun _ hh _ hs _ hi => ha _ hs _ (hh _ _ hi)

theorem Patch.near (h : G.Patch T C D a K) (hx : x ∈ K) (hs : s ∈ D) :
    ∀ᶠ y in 𝓝 x, G.Aligned D η y ∧
      ∀ t ∈ D, y ∈ G.innerBox s η → y ∈ G.innerBox t η ∧ G.W T C t y = G.W T C s y := by
  apply ((h.aligned x hx).near).and
  apply eventually_all.mpr
  intro t
  by_cases ht : t ∈ D
  · filter_upwards [(h.aligned _ hx).one (h.box hx) hs ht,h.agree x hx t ht s hs] with y hy he
    exact fun _ hm => ⟨hy hm,he⟩
  exact Eventually.of_forall fun _ h' => (ht h').elim

variable [∀ i, Nonempty (A i)]

theorem Patch.grow (h : G.Patch T C D a K) (hd : D.Nonempty)
    (H : G.Scene T C) (hx : x ∈ K) {P : (I → ℝ) → Prop}
    (hp : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, P z) :
    ∀ᶠ b in 𝓝[>] a, ∃ U, G.Grows T C D a b K U ∧ ∀ y ∈ closure U, P y := by
  let Q := fun s y => P y ∧ G.Aligned D η y ∧
    ∀ t ∈ D, y ∈ G.innerBox s η → y ∈ G.innerBox t η ∧ G.W T C t y = G.W T C s y
  have hh : ∀ᶠ b in 𝓝[>] a, ∀ s ∈ D, ∀ y ∈ closure (G.basin T C s b x),
      Q s y ∧ (G.W T C s y ≤ a → y ∈ K) := by
    apply (Set.toFinite D).eventually_all.mpr
    intro s hs
    exact (h.island s hs).spread H hx (P:=Q s) fun y hy => (hp y hy).and (h.near hy hs)
  filter_upwards [hh,self_mem_nhdsWithin] with b hb he
  have hu (s) (hs : s ∈ D) := (h.island s hs).larger H hx (b:=b) he
  have hm (s) (hs : s ∈ D) (t) (ht : t ∈ D) :
      G.basin T C s b x ⊆ G.basin T C t b x := by
    have h₁ := hu s hs
    have h₂ := hu t ht
    apply h₂.1.absorb h₁.1.conn _ (h₂.2 hx) (h₁.2 hx)
    intro y hy
    obtain ⟨hy',hf⟩ := h₁.1.sub hy
    have hv := (hb s hs y (subset_closure hy)).1.2.2 _ ht hy'
    exact ⟨hv.1,hv.2.trans_lt hf⟩
  obtain ⟨s,hs⟩ := hd
  have ht (t) (ht : t ∈ D) : G.basin T C s b x = G.basin T C t b x :=
    Subset.antisymm (hm _ hs _ ht) (hm _ ht _ hs)
  refine ⟨G.basin T C s b x,⟨he,(hu s hs).2,?_,fun _ hy => (hb s hs _ hy).1.2.1,?_⟩,
    fun _ hy => (hb s hs _ hy).1.1⟩
  · intro t ht'
    rw [ht _ ht']; exact (hu _ ht').1
  intro t ht'
  rw [ht _ ht']
  exact fun _ hy => (hb t ht' _ hy).2

end SG.Game
