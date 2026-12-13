import GameTheory.Occupation.Collected

/-! Recording which discounts can be synchronized. A selected
representative only has to retain the common discount in coordinates
that still have a choice in its component. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T D E : Set S} {s : S}
  {x : Profile A} {v : I → ℝ} {z : S → I → ℝ} {η : ℝ} {C : Smoothing I η}
  {u : ℝ → Profile A} {δ π : ℝ → S → I → ℝ}

structure Rates (G : Game S A) (T : Set S) (δ : ℝ → S → I → ℝ) : Prop where
  range : ∀ᶠ t in vanish, ∀ s i, δ t s i ∈ Ioc (0:ℝ) (G.schedule t)
  common : ∀ t s r, r ∈ G.cluster T s → ∀ i, δ t r i = δ t s i

def switchRates (δ π : ℝ → S → I → ℝ) (P : I → Prop) : ℝ → S → I → ℝ :=
  fun t s i => if P i then δ t s i else π t s i

theorem Rates.switch (h : G.Rates T δ) (h' : G.Rates T π) (P : I → Prop) :
    G.Rates T (switchRates δ π P) := by
  constructor
  · filter_upwards [h.range,h'.range] with t ht ht'
    intro s i
    unfold switchRates
    split
    · exact ht _ _
    exact ht' _ _
  intro t s r hr i
  rw [switchRates,switchRates,h.common t s r hr,h'.common t s r hr]

variable [∀ i, Nonempty (A i)]
theorem Rates.standard (hb : G.Normal) (T : Set S) :
    G.Rates T (fun t _ _ => G.schedule t) :=
  ⟨(scheduled hb).mono fun _ ht _ _ => ⟨ht.unit.1,le_rfl⟩,fun _ _ _ _ _ => rfl⟩

theorem Rates.global (hb : G.Normal) (T : Set S) (U : ℝ → S → Profile A) :
    G.Rates T (fun t => G.adaptive T t (U t)) := by
  refine ⟨(scheduled hb).mono fun t ht => adaptive_range ht rfl _ _,?_⟩
  intro t s r hr i
  have hs : s ∉ T := by
    obtain ⟨_,h,hs,_⟩ := hr
    exact h.live hs
  have h₁ := G.adaptive_eq (G.cluster_class hs).nonempty (G.cluster_live T s hr)
    (cluster_eq hr) t (U t) i
  rw [h₁,G.adaptive_eq (G.cluster_class hs).nonempty hs rfl,cluster_level hr]

def Source (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S)
    (δ : ℝ → S → I → ℝ) (s : S) (x : Profile A) :=
  ∃ H v z u a, D ⊆ H ∧ G.Candidate T C H s v z vanish id a u x ∧
    ∀ i, Controller (G.component D s x) i → ∀ t, a t i = δ t s i

theorem Candidate.source (h : G.Candidate T C D s v z vanish id (fun t => δ t s) u x) :
    G.Source T C D δ s x :=
  ⟨D,v,z,u,_,Set.Subset.rfl,h,fun _ _ _ => rfl⟩

theorem Source.shrink (h : G.Source T C D δ s x) (he : E ⊆ D)
    (hh : ∀ i, Controller (G.component E s x) i → ∀ t, δ t s i = π t s i) :
    G.Source T C E π s x := by
  obtain ⟨H,v,z,u,a,hd,hc,hg⟩ := h
  refine ⟨H,v,z,u,a,he.trans hd,hc,?_⟩
  intro i hi t
  apply Eq.trans _ (hh i hi t)
  apply hg
  have hs := Stays.subset G s x he
  obtain ⟨b,hb,c,hc,hh⟩ := hi
  exact ⟨b,hs hb,c,hs hc,hh⟩

theorem Source.sub (h : G.Source T C D δ s x) (he : E ⊆ D) :
    G.Source T C E δ s x := h.shrink he (fun _ _ _ => rfl)

theorem Alone.discount (h : G.Alone B s x i) (he : G.Eligible B s x i)
    (hb : G.Normal) {a : ℝ → ℝ} {u : ℝ → Profile A}
    (hu : Tendsto u vanish (𝓝 x)) (ha : ∀ᶠ t in vanish, a t ∈ Ioc (0:ℝ) (G.schedule t)) :
    ∀ᶠ t in vanish, 0 ≤ G.adv i (a t) s (update (u t) i (x i)) := by
  have H : G.Approach vanish id (fun t _ => a t) :=
    ⟨vanish_tends,((scheduled hb).and ha).mono fun _ hh => ⟨_,hh.1,fun _ => hh.2⟩⟩
  have hh : ∀ᶠ t in vanish, ∀ b, 0 ≤ G.adv i (a t) s (force (u t) i b) →
      G.Stays B s (force x i b) := by
    apply eventually_all.mpr
    intro b
    by_cases hs : G.Stays B s (force x i b)
    · exact Eventually.of_forall fun _ _ => hs
    have hv := H.adv (force_limit hu i b) i s
    exact (hv.eventually (gt_mem_nhds (he.2 b hs))).mono fun _ hh hp => (hh.not_le hp).elim
  filter_upwards [hh,H.good] with t ht hp
  obtain ⟨b,hb⟩ := adv_secure hb (hp.unit i) i s (u t)
  rw [h b (ht b hb)]
  exact hb

end SG.Game
