import GameTheory.Punishment.Approach
import GameTheory.Punishment.Raw

/-! Power-curve approximation for discounted min-max values. Against a
stationary rival profile a best response attains the largest of finitely
many positive polynomial ratios, one per pure stationary policy. The
dyadic argument controls all of them on the same power curve. -/
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}

theorem Best.actions {i : I} {l : ℝ} {x : S → Profile A} {v : S → ℝ}
    (h : G.Best i l x v) (s : S) :
    (∀ b, G.step i l v s (x s) b ≤ v s) ∧ ∃ b, G.step i l v s (x s) b = v s := by
  obtain ⟨_,hh⟩ := (h s).1
  obtain ⟨b,hb⟩ := (h s).2 ()
  exact ⟨hh,_,le_antisymm (hh b) hb⟩

theorem Bellman.rivals {i : I} {l : ℝ} {u : S → ℝ} (hu : G.Bellman i l u) :
    ∃ x, G.Best i l x u := by
  choose x hx using fun s => (hu s).1
  exact ⟨x,fun s => ⟨⟨(),hx s⟩,fun _ => (hu s).2 (x s)⟩⟩

variable [∀ i, Nonempty (A i)]

theorem best_formula (hb : G.Normal) (i : I) :
    ∃ P : ((S → A i) × S) → Bundle (Param S A), ∀ w x, Raw.Represents w x →
      (∀ z, 0 < (P z).mass w) ∧ ∀ v, G.Best i (fromOdds (w none)) x v →
        ∀ s, v s = maximum (fun f => (P (f,s)).ratio w) := by
  choose H hH using fun f => (Raw.system hb i f).formula
  refine ⟨fun z => H z.1 z.2,fun w x hw => ?_⟩
  have hf (f) := hH f w hw.nn (fun s => (Raw.system_spec hb hw i f s).1)
  refine ⟨fun z => (hf z.1).1 z.2,fun v hv s => ?_⟩
  choose g hg using fun t => (hv.actions t).2
  have h₀ (t) : (Raw.system hb i g).residual w v t = 0 := by
    obtain ⟨C,_,hC⟩ := (Raw.system_spec hb hw i g t).2
    rw [hC,hg t,sub_self,mul_zero]
  apply le_antisymm
  · exact (((hf g).2 v).2 h₀ s).symm.trans_le
      (le_maximum (fun f => (H f s).ratio w) g)
  · apply maximum_le
    intro f
    apply ((hf f).2 v).1 _ s
    intro t
    obtain ⟨C,hp,hC⟩ := (Raw.system_spec hb hw i f t).2
    rw [hC]
    exact mul_nonneg hp.le (sub_nonneg.mpr ((hv.actions t).1 _))

structure Curve (G : Game S A) (i : I) where
  c : ℝ
  K : ℕ
  cp : 0 < c
  degree : 2 ≤ K
  x : ℝ → S → Profile A
  v : ℝ → S → ℝ
  unit : ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, v t s ∈ Icc (0:ℝ) 1
  best : ∀ t ∈ Ioc (0:ℝ) 1, G.Best i (fromOdds (c*t^K)) (x t) (v t)
  L : ℝ
  nonneg : 0 ≤ L
  lip : ∀ t ∈ Ioc (0:ℝ) 1, ∀ u ∈ Ioc (0:ℝ) 1, ∀ s,
    |v t s - v u s| ≤ L*|t-u|

theorem curve_approx (hb : G.Normal) (i : I) (a : ℕ → ℝ)
    (ha : ∀ n, a n ∈ Ioc (0:ℝ) 1) (ht : Tendsto a atTop (𝓝 0))
    {e : ℝ} (he : 0 < e) (N : ℕ) :
    ∃ (n : ℕ) (U : Curve G i), N ≤ n ∧
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, U.v t s ≤ G.value i (fromOdds (a n)) s + e := by
  choose x hx using fun n =>
    (value_spec hb i (Ioc_subset_Icc_self (fromOdds_mem (ha n).1))).2.rivals
  let w := fun n => Raw.base (a n) (x n)
  have hw (n) : Raw.Represents (w n) (x n) := Raw.base_rep (ha n).1 _
  obtain ⟨P,hP⟩ := best_formula hb i
  have h₁ (n j) : w n j ∈ Icc (0:ℝ) 1 := Raw.base_unit (Ioc_subset_Icc_self (ha n)) _ _
  have h₂ (n) := (hP _ _ (hw n)).1
  obtain ⟨n,k,hn,hk,hclose⟩ := Dyadic.approach P w h₁ none ht (fun n => (ha n).1) h₂ he N
  let V := fun (t : ℝ) (s : S) => maximum (fun f => (P (f,s)).ratio (ray (w n) k t))
  have hchoice (t : ℝ) : ∃ y, t ∈ Ioc (0:ℝ) 1 →
      (∀ s, V t s ∈ Icc (0:ℝ) 1) ∧ G.Best i (fromOdds (a n*t^k none)) y (V t) := by
    by_cases ht' : t ∈ Ioc (0:ℝ) 1
    · obtain ⟨y,hy⟩ := (hw n).along k ht'.1
      obtain ⟨v,hv,hv'⟩ := best_exists hb i (Ioc_subset_Icc_self (fromOdds_mem hy.1)) y
      have heq : v = V t := funext ((hP _ _ hy).2 v hv')
      subst v
      exact ⟨y,fun _ => ⟨hv,hv'⟩⟩
    · exact ⟨x n,fun ht'' => (ht' ht'').elim⟩
  choose y hy using hchoice
  choose D _ hD using fun z => (P z).ray_lipschitz (w n) k (hw n).nn (h₂ n z)
  obtain ⟨L,hL,hDL⟩ := finite_bound D
  have hdiff (t) (ht' : t ∈ Ioc (0:ℝ) 1) (u) (hu : u ∈ Ioc (0:ℝ) 1) (s) :
      V t s - V u s ≤ L*|t-u| := by
    obtain ⟨f,hf⟩ := maximum_attained (fun f => (P (f,s)).ratio (ray (w n) k t))
    have hle := le_maximum (fun f => (P (f,s)).ratio (ray (w n) k u)) f
    unfold V
    rw [hf]
    apply le_trans (sub_le_sub_left hle _)
    exact ((abs_le.mp (hD (f,s) t ht' u hu)).2).trans
      (mul_le_mul_of_nonneg_right (hDL _) (abs_nonneg _))
  refine ⟨n,⟨a n,k none,(ha n).1,hk,y,V,fun t h => (hy t h).1,
    fun t h => (hy t h).2,L,hL,?_⟩,hn,?_⟩
  · intro t ht' u hu s
    rw [abs_sub_le_iff]
    exact ⟨hdiff _ ht' _ hu s,by rw [abs_sub_comm t u]; exact hdiff _ hu _ ht' s⟩
  · intro t ht' s
    have heq : G.value i (fromOdds (a n)) s = maximum (fun f => (P (f,s)).ratio (w n)) :=
      (hP _ _ (hw n)).2 _ (hx n) s
    rw [heq]
    apply maximum_le
    intro f
    have h' := (abs_le.mp (hclose (f,s) t ht')).1
    have hle := le_maximum (fun f => (P (f,s)).ratio (w n)) f
    linarith

end SG.Game
