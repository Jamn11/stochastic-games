import GameTheory.Local.Nash

/-! Propagation of a maximum through communication arrows. -/
noncomputable section
open Set Function Filter Topology Finset Relation
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {T D : Set S} {η : ℝ} {s t : S} {x : Profile A}
  {v y : I → ℝ} {C : Smoothing I η}

def InAll (G : Game S A) (D : Set S) (η : ℝ) (v : I → ℝ) :=
  ∀ t ∈ D, v ∈ G.innerBox t η

def Agrees (G : Game S A) (T : Set S) (C : Smoothing I η) (D : Set S) (v : I → ℝ) :=
  ∀ s ∈ D, ∀ t ∈ D, G.W T C s =ᶠ[𝓝 v] G.W T C t

def Propagates (G : Game S A) (T : Set S) (C : Smoothing I η)
    (D : Set S) (v : I → ℝ) (s t : S) :=
  ∀ᶠ y in 𝓝 v, (∀ u ∈ D, G.W T C u y ≤ G.W T C s y) → G.W T C t y = G.W T C s y

theorem propagate_avg {p : Law S} (hp : ∀ u, 0 < p.val u → u ∈ D)
    (ht : 0 < p.val t)
    (h : ∀ᶠ y in 𝓝 v, G.W T C s y ≤ p.avg fun u => G.W T C u y) :
    G.Propagates T C D v s t := by
  filter_upwards [h] with y hy
  intro hh
  exact Law.eq_upper (fun u hu => hh u (hp u hu)) hy ht

theorem propagate_agree {R : S → S → Prop}
    (hc : ∀ s ∈ D, ∀ t ∈ D, ReflTransGen R s t)
    (h : ∀ s t, R s t → G.Propagates T C D v s t) :
    G.Agrees T C D v := by
  have hh : ∀ᶠ y in 𝓝 v, ∀ s t, R s t → (∀ u ∈ D, G.W T C u y ≤ G.W T C s y) →
      G.W T C t y = G.W T C s y := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases he : R a b
    · exact (h a b he).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hr => (he hr).elim
  intro s hs t ht
  filter_upwards [hh] with y hy
  let q := fun a => G.W T C a y
  obtain ⟨u,hu,hm⟩ := exists_max_image (univ.filter fun a => a ∈ D) q
    ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have hu' := (mem_filter.mp hu).2
  have he {a : S} (ha : ReflTransGen R u a) : q a = q u := by
    induction ha with
    | refl => rfl
    | tail _ h' ih =>
      exact (hy _ _ h' (fun z hz => (hm z (mem_filter.mpr ⟨mem_univ _,hz⟩)).trans_eq
        ih.symm)).trans ih
  exact (he (hc u hu' s hs)).trans (he (hc u hu' t ht)).symm

theorem Legal.flat {d : ℝ} (h : G.Legal D G.level v d s x) (hη : 0 < η)
    (hd : ∀ i, v i+d ≤ y i+η) (hD : D ⊆ Tᶜ) (hs : s ∈ D)
    (hy : ∀ u ∈ D, G.Room u η y) :
    G.Funded T η s x (G.constant T y) := by
  have hz (t) (ht : t ∈ D) : G.constant T y t = y := if_neg (hD ht)
  have he := h.1.earn hz
  have h₀ (i) (b) (hb : 0 < (x i).val b) : G.scores s x (G.constant T y) i b = 0 := by
    rw [scores,compare,(h.1.force hb).earn hz,he,sub_self]
  refine ⟨fun _ ht => if_pos ht,?_,he.symm ▸ hy s hs,?_,?_,?_⟩
  · intro t ht _
    rw [hz t (h.1.support ht)]
    exact hy t (h.1.support ht)
  · rw [he]; exact (h.weaken hd).2
  · intro i b hb
    rw [h₀ i b hb,abs_zero]; exact hη.le
  intro i
  apply Law.upper_pos
  intro b hb
  rw [h₀ i b hb,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (energy_nn _ _ _ _ _)

variable [∀ i, Nonempty (A i)]

theorem Legal.propagates (h : G.Legal D G.level v (η/2) s x) (H : G.Obstruction T η)
    (C : Smoothing I η) (hD : D ⊆ Tᶜ) (hs : s ∈ D)
    (hv : G.InAll D η v) (ht : 0 < (G.trans s x).val t) :
    G.Propagates T C D v s t := by
  apply propagate_avg (fun _ hu => h.1.support hu) ht
  filter_upwards [Metric.ball_mem_nhds v (by linarith [H.pos] : 0 < η/4)] with y hy
  have hd := (Metric.mem_ball.mp hy).le
  have he := h.flat H.pos (y := y) (fun i => by
    linarith [(abs_le.mp ((coordinate_dist y v i).trans hd)).1,H.pos])
    hD hs (fun u hu => ⟨v,hv u hu,hd⟩)
  have hb := (he.transfer H C (hD hs)).bound
  have hz (u) (hu : u ∈ D) : G.constant T y u = y := if_neg (hD hu)
  rw [h.1.earn hz] at hb
  apply hb.trans_eq
  apply Law.cong
  intro u hu
  simp only [id_eq,hz u (h.1.support hu),charge,if_neg (hD (h.1.support hu))]

theorem Communicates.agrees (h : G.Communicates D G.level v (η/2)) (H : G.Obstruction T η)
    (C : Smoothing I η) (hD : D ⊆ Tᶜ) (hv : G.InAll D η v) : G.Agrees T C D v := by
  apply propagate_agree h
  rintro s t ⟨hs,x,hx,ht⟩
  exact hx.propagates H C hD hs hv ht

end SG.Game
