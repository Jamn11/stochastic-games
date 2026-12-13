import GameTheory.Tree.Promise

/-! The unsmoothed tree cost and the inequalities obtained by adjoining
nodes. The infimum is taken over actual finite trees only. -/
noncomputable section
open Set Function
open scoped Classical
namespace SG.Game
open Moment

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I]
  [DecidableEq I] [Fintype S] {G : Game S A} {T : Set S} {s t : S}
  {η : ℝ} {y z v : I → ℝ} {p : Law S}

theorem cost_call (hs : s ∉ T) (h : G.Call T s t y p)
    (hy : ∀ i, G.level t i ≤ y i + η) (hz : ∀ i, |z i - y i| ≤ η^3)
    (hv : G.Inside s η (G.output p t z)) (hchild : G.Inside t η z) :
    G.cost T η s (G.output p t z) ≤ p.val t * G.cost T η t z := by
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨c,hc,ht⟩ := cost_lt_tree hchild h.1 (lt_add_of_pos_right _ he)
  apply (Tree.call hs h hy hz hv ht).cost_le.trans
  apply (mul_le_mul_of_nonneg_left hc.le (p.nn _)).trans
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left he.le (p.le_one _))

theorem Offer.cost_play {x : Profile A} {u : Joint A × S → I → ℝ} {Z : Score A}
    (h : G.Offer T η s x u v Z) (hs : s ∉ T) (hv : G.Inside s η v)
    (hz : ∀ o, 0 < (G.outcome s x).val o → ¬ ended T o → G.Inside o.2 η (u o)) :
    G.cost T η s v ≤ (G.outcome s x).avg (keep (ended T) fun o => G.cost T η o.2 (u o)) := by
  apply le_of_forall_pos_le_add
  intro e he
  have hh (o) : ∃ c, 0 < (G.outcome s x).val o → ¬ ended T o →
      G.Tree T η o.2 (u o) c ∧ c < G.cost T η o.2 (u o) + e := by
    by_cases h₀ : 0 < (G.outcome s x).val o ∧ ¬ ended T o
    · obtain ⟨c,hc,ht⟩ := cost_lt_tree (hz _ h₀.1 h₀.2) h₀.2 (lt_add_of_pos_right _ he)
      exact ⟨c,fun _ _ => ⟨ht,hc⟩⟩
    · exact ⟨0,fun h₁ h₂ => (h₀ ⟨h₁,h₂⟩).elim⟩
  choose c hc using hh
  apply (Tree.play hs hv h c (fun o ho hn => (hc o ho hn).1)).cost_le.trans
  rw [← (G.outcome s x).const e,← Law.add]
  apply Law.mono_pos
  intro o ho
  unfold keep
  split
  · exact le_add_of_nonneg_right he.le
  next h' => exact (hc o ho h').2.le

variable [∀ i, Nonempty (A i)]

theorem inside_level (hb : G.Normal) (s : S) (hη : 0 ≤ η) : G.Inside s η (G.level s) :=
  ⟨⟨fun _ => sub_le_self _ hη,fun i => (level_within hb s i).2⟩,level_within hb s⟩

theorem costs_nonempty (hb : G.Normal) (hs : s ∉ T) (hη : 0 ≤ η) (v : I → ℝ) :
    (G.costs T η s v).Nonempty :=
  ⟨_,G.level s,1,Tree.leaf hs (inside_level hb s hη),rfl⟩

theorem cost_lip (hb : G.Normal) (hs : s ∉ T) (hη : 0 ≤ η) (v w : I → ℝ) :
    G.cost T η s v - G.cost T η s w ≤ dist v w := by
  rw [sub_le_comm]
  apply le_csInf (costs_nonempty hb hs hη _)
  rintro _ ⟨z,c,ht,rfl⟩
  linarith [ht.gap_cost v,dist_triangle v w z]

theorem cost_continuous (hb : G.Normal) (hs : s ∉ T) (hη : 0 ≤ η) :
    Continuous (G.cost T η s) := continuous_one_lip _ (cost_lip hb hs hη)

end SG.Game
