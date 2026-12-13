import GameTheory.Alternative.Cut

/-! Limiting calls to a live state. Although the limiting law is useful
for algebra, implementation always chooses an ordinary finite plan and
runs its public prescriptions. No limiting lottery is available. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

namespace Plan
variable (G : Game S A) (P : Plan S A) (s : S)

theorem mean_sum {B : Type} [Fintype B] (f : B → S → ℝ) :
    P.mean G s (fun t => ∑ b, f b t) = ∑ b, P.mean G s (f b) := by
  induction P generalizing s with
  | stop => rfl
  | play x tail ih =>
    simp only [mean_play,ih]
    rw [← Law.sum (joint x) univ (fun b a => (G.q s a).avg
      (fun t => (tail a t).mean G t (f b)))]
    apply Law.cong
    intro a _
    exact Law.sum _ _ (fun b t => (tail a t).mean G t (f b))

def endpoint : Law S :=
  ⟨fun z => P.mean G s (fun t => (Law.dirac t).val z),by
    intro z
    exact (P.mean_range G s (u := fun t => (Law.dirac t).val z)
      (l := 0) (h := 1) (fun t => ⟨(Law.dirac t).nn z,(Law.dirac t).le_one z⟩)).1, by
    rw [← mean_sum G P s (fun z t => (Law.dirac t).val z)]
    simp only [Law.mass,mean_const]⟩

theorem endpoint_avg (f : S → ℝ) : (P.endpoint G s).avg f = P.mean G s f := by
  have hh (t) : ∑ z, f z * (Law.dirac t).val z = f t := by simp [Law.dirac]
  change (∑ z, P.mean G s (fun t => (Law.dirac t).val z) * f z) = _
  simp only [mul_comm _ (f _),← mean_mul]
  rw [← mean_sum G P s (fun z t => f z * (Law.dirac t).val z)]
  simp only [hh]

def Covers (T : Set S) (v : I → ℝ) (D : ℝ) (E : I → ℝ) : Prop :=
  P.mean G s (failAt T) ≤ D ∧
  (∀ i, |P.credit G s G.level i - v i| ≤ D) ∧
  ∀ i (π : Reply S A i), P.response G s i π (fun t => G.level t i) ≤ v i + E i

end Plan

namespace Game
variable (G : Game S A)

/-- A limiting distribution of accurate public plans. -/
def EndLaw (T : Set S) (s : S) (p : Law S) : Prop :=
  (∀ t, 0 < p.val t → t ∈ T) ∧
  ∃ (P : ℕ → Plan S A) (d : ℕ → ℝ),
    Tendsto (fun n => (P n).endpoint G s) atTop (𝓝 p) ∧ Tendsto d atTop (𝓝 0) ∧
    ∀ n i (π : Reply S A i), (P n).response G s i π (fun t => G.level t i) ≤
      (P n).credit G s G.level i + d n

variable {G} {T : Set S} {s t : S} {y : I → ℝ} {p : Law S} {δ e : ℝ}

theorem ExitsAt.endLaw (h : G.ExitsAt T G.level s) : ∃ p, G.EndLaw T s p := by
  let d := fun n : ℕ => (1:ℝ)/(n+1:ℝ)
  choose P hf hd using fun n => h _ (halfSequence n).1
  obtain ⟨p,_,φ,hφ,hl⟩ := isCompact_univ.isSeqCompact
    (fun n => mem_univ ((P n).endpoint G s))
  have h₀ : Tendsto (d ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨p,?_,P ∘ φ,d ∘ φ,hl,h₀,fun n => hd (φ n)⟩
  have hzero : p.avg (failAt T) ≤ 0 := by
    apply le_of_tendsto_of_tendsto (Law.tendsto_fixed hl (failAt T)) h₀
    apply Eventually.of_forall
    intro n
    change ((P (φ n)).endpoint G s).avg _ ≤ _
    rw [Plan.endpoint_avg]
    exact hf _
  intro t ht
  by_contra hn
  exact hzero.not_lt (p.pos_term (f := failAt T) (fun z => (failAt_range T z).1)
    ht (by simp [failAt,hn]))

theorem EndLaw.approx (h : G.EndLaw T s p) {Z : Type} [Fintype Z]
    (f : Z → S → ℝ) (he : 0 < e) :
    ∃ P : Plan S A, (∀ z, |P.mean G s (f z) - p.avg (f z)| ≤ e) ∧
      ∀ i (π : Reply S A i), P.response G s i π (fun t => G.level t i) ≤
        p.avg (fun t => G.level t i) + e := by
  obtain ⟨_,P,d,hl,hd,hr⟩ := h
  have hc (g : S → ℝ) : Tendsto (fun n => (P n).mean G s g) atTop (𝓝 (p.avg g)) := by
    simpa only [Plan.endpoint_avg] using Law.tendsto_fixed hl g
  have hh : ∀ᶠ n in atTop, ∀ z, |(P n).mean G s (f z) - p.avg (f z)| ≤ e := by
    apply eventually_all.mpr
    intro z
    filter_upwards [Metric.tendsto_nhds.mp (hc (f z)) e he] with _ hn
    rw [Real.dist_eq] at hn; exact hn.le
  have hv : ∀ᶠ n in atTop, ∀ i, (P n).credit G s G.level i + d n ≤
      p.avg (fun t => G.level t i) + e := by
    apply eventually_all.mpr
    intro i
    have ht := (hc (fun t => G.level t i)).add hd
    rw [add_zero] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ he))
  obtain ⟨n,hn,hn'⟩ := (hh.and hv).exists
  exact ⟨P n,hn,fun i π => (hr n i π).trans (hn' i)⟩

theorem EndLaw.lower [∀ i, Nonempty (A i)] (hb : G.Normal) (h : G.EndLaw T s p) (i : I) :
    G.level s i ≤ p.avg (fun t => G.level t i) := by
  obtain ⟨_,P,d,hl,hd,hr⟩ := h
  have hc := (Law.tendsto_fixed hl (fun t => G.level t i)).add hd
  rw [add_zero] at hc
  apply ge_of_tendsto hc
  exact Eventually.of_forall fun n => by
    rw [Plan.endpoint_avg]
    exact (P n).credit_ge G s (lower_level hb) (hr n) i

def Call (G : Game S A) (T : Set S) (s t : S) (y : I → ℝ) (p : Law S) :=
  t ∉ T ∧ (∀ i, y i ∈ Icc (0:ℝ) 1) ∧ (G.closeAt t y).EndLaw (T ∪ {t}) s p

def price (G : Game S A) (t : S) (z : I → ℝ) (u : S) :=
  if u = t then z else G.level u

def output (G : Game S A) (p : Law S) (t : S) (z : I → ℝ) (i : I) :=
  p.avg fun u => G.price t z u i

theorem Cuts.call (h : G.Cuts T δ) (ht : t ∉ T) (hy : ∀ i, y i ∈ Icc (0:ℝ) 1)
    (hd : ∀ i, G.level t i ≤ y i + δ) (s : S) : ∃ p, G.Call T s t y p := by
  obtain ⟨p,hp⟩ := (h t ht y hy hd s).endLaw
  exact ⟨p,ht,hy,hp⟩

theorem output_add (G : Game S A) (p : Law S) (t : S) (y z : I → ℝ) (i : I) :
    G.output p t z i = G.output p t y i + p.val t * (z i - y i) := by
  rw [← sub_eq_iff_eq_add',output,output,← Law.sub]
  unfold Law.avg
  rw [Fintype.sum_eq_single t]
  · simp [price]
  · exact fun u hu => by simp [price,hu]

variable [∀ i, Nonempty (A i)]

theorem Call.identity (h : G.Call T s t y p) (hb : G.Normal) (ht : G.AbsorbingOn T) (i : I) :
    p.avg (fun u => (G.closeAt t y).level u i) = G.output p t y i := by
  apply Law.cong
  intro u hu
  obtain ⟨hn,hy,hp⟩ := h
  by_cases he : u = t
  · subst u; simp only [close_value hb t hy,price,ite_true]
  obtain ⟨v,hv⟩ := ht u ((hp.1 u hu).resolve_right (by simpa using he))
  have h' : (G.closeAt t y).Terminal u v := by
    intro a
    simp only [closeAt,freeze,mem_singleton_iff,if_neg he]
    exact hv a
  simp only [terminal_level (close_normal hb t hy) h',price,if_neg he,terminal_level hb hv]

theorem Call.floor (h : G.Call T s t y p) (hb : G.Normal) (ht : G.AbsorbingOn T)
    (he : 0 ≤ e) (hy : ∀ i, G.level t i ≤ y i + e) (i : I) :
    G.level s i ≤ G.output p t y i + e := by
  rw [← h.identity hb ht]
  exact (level_close hb h.2.1 he hy s i).trans (add_le_add
    (h.2.2.lower (close_normal hb t h.2.1) i) le_rfl)

end Game
end SG
