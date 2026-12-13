import GameTheory.Local.Mark

/-! The marked transition inequality is local in the ambient space,
including at a boundary point. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {D B T : Set S} {s t : S} {q : Law S}
  {η : ℝ} {v : I → ℝ} {z : S → I → ℝ}

theorem Mark.near (m : G.Mark T B q) (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∈ B) (hb : B ⊆ D) (hd : D ⊆ Tᶜ) (hq : ∀ t, 0 < q.val t → t ∈ D)
    (hv : G.InAll D η v) :
    ∀ᶠ y in 𝓝 v, ∀ z : S → I → ℝ, q.vector z = y →
      (∀ t ∈ D, dist (z t) v ≤ η/4) → G.Transfer T C s y q id z := by
  have ha := m.1.agrees H C hs (hv s (hb hs))
  have hh : ∀ᶠ y in 𝓝 v, ∀ t ∈ B, G.W T C t y = G.W T C s y := by
    apply eventually_all.mpr
    intro t
    by_cases ht : t ∈ B
    · exact (ha t ht s hs).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (ht h).elim
  filter_upwards [hh,Metric.ball_mem_nhds v (by linarith [H.pos] : 0 < η/4)]
    with y hy hd'
  intro z he hz
  let z' := fun t => if t ∈ D then z t else G.level t
  have ho (t) (ht : t ∈ D) : z' t = z t := if_pos ht
  have hc : q.vector z' = y := by
    rw [← he]
    exact funext fun i => q.cong fun t ht => congrFun (ho t (hq t ht)) i
  have hu (t) : G.Room t η (z' t) := by
    by_cases ht : t ∈ D
    · rw [ho t ht]; exact ⟨v,hv _ ht,hz _ ht⟩
    simp only [z',if_neg ht]
    exact inner_room (H.inner_level t) H.pos.le
  have h₁ (t) : ∀ i, z' t i ∈ Icc (0:ℝ) 1 := by
    obtain ⟨w,hw,hw'⟩ := hu t
    exact (H.core_shift hw (by linarith [H.pos] : dist (z' t) w ≤ η/2)).2
  have h₂ (t) (ht : t ∈ B) : ∀ᶠ u in 𝓝 y, G.Room t η u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hd'] with u hu'
    exact ⟨v,hv t (hb ht),(Metric.mem_ball.mp hu').le⟩
  have h₃ (i) : G.level s i ≤ y i + η/2 := by
    linarith [Obstruction.inner_floor (hv _ (hb hs)) i,
      (abs_le.mp ((coordinate_dist y v i).trans (Metric.mem_ball.mp hd').le)).1,H.pos]
  have ht := m.raw H C hs hc h₁ (fun _ ht => if_neg fun h => hd h ht) (fun t _ => hu t) h₂ h₃ hy
  apply LE.le.trans ht
  apply Law.mono_pos
  intro t ht'
  rw [ho t (hq t ht')]

theorem Mark.propagates (m : G.Mark T B q) (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∈ B) (hb : B ⊆ D) (hd : D ⊆ Tᶜ) (hq : ∀ t, 0 < q.val t → t ∈ D)
    (hv : G.InAll D η v) (ht : 0 < q.val t) : G.Propagates T C D v s t := by
  apply propagate_avg hq ht
  filter_upwards [m.near H C hs hb hd hq hv,Metric.ball_mem_nhds v
    (by linarith [H.pos] : 0 < η/4)] with y hy hd'
  apply (hy (fun _ => y) (funext fun i => q.const (y i)) (fun _ _ =>
    (Metric.mem_ball.mp hd').le)).bound.trans_eq
  exact q.cong fun u hu => if_neg (hd (hq u hu))

end SG.Game
