import GameTheory.Selection.AimCount

/-! Local count of one when at most one player controls a staying
component. Only the selected representative needs strict inequalities
at the start of the deformation. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y r : Profile A} {B : Set (Joint A)} {t : unitInterval} {i : I}
  {η : ℝ} {C : Smoothing I η}

def Alone (G : Game S A) (D : Set S) (s : S) (x : Profile A) (i : I) :=
  ∀ b, G.Stays D s (force x i b) → x i = Law.dirac b

theorem Cell.alone (hc : G.Cell D s B) (hx : Fits B x) (hi : ¬Controller B i) :
    G.Alone D s x i := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := hc.force_option hx hb
  exact fixed_action hi hx ha

theorem Eligible.near (h : G.Eligible D s x i) :
    ∀ᶠ y in 𝓝 x, ∀ b, 0 ≤ G.V s (force y i b) i → G.Stays D s (force x i b) := by
  apply eventually_all.mpr
  intro b
  by_cases hb : G.Stays D s (force x i b)
  · exact Eventually.of_forall fun _ _ => hb
  have ht := tendsto_pi_nhds.mp (G.V_limit s (force_limit (tendsto_id : Tendsto id
    (𝓝 x) (𝓝 x)) i b)) i
  exact (ht.eventually (gt_mem_nhds (h.2 b hb))).mono fun _ hh he => (hh.not_le he).elim

theorem Pit.controlled (h : G.Pit T C D s v z) (hc : G.Cell D s B) (hr : Rectangular B)
    (ht : Fits B r) (hf : G.Floor η s v i) (hg : G.Guarded s r i) :
    ∀ᶠ y in 𝓝 r, (∀ a, 0 < (joint y).val a → a i ∈ options B i) →
      0 ≤ G.change D s v z y i := by
  let U := fun a : Joint A => a i ∈ options B i
  have hh : ∀ a, U a → ∀ J, G.Exit D s r J a → 0 < G.change D s v z (replaceAt r a J) i := by
    intro a ha J e
    obtain ⟨j,rfl⟩ := hc.noJoint hr ht J a e
    have he := e.leaves
    rw [replace_single] at he ⊢
    have hj : j ≠ i := by
      rintro rfl
      exact he (hc.stays (hr.force ht ha))
    exact (hg.2 j hj _).trans_lt (hf.strong h.box h.margin he)
  obtain ⟨c,hc',he⟩ := expand_exit (hc.stays ht) (G.multi_change D s v z i)
    (fun _ hs => congrFun (hs.zero v z) i) hh
  exact he.mono fun _ hy hu =>
    (mul_nonneg hc'.le (G.leave_unit _ _ _).1).trans (hy hu)

variable [∀ i, Nonempty (A i)]

theorem Alone.safe (h : G.Alone D s x i) (hg : G.Normal) (he : G.Eligible D s x i) :
    ∀ᶠ y in 𝓝 x, 0 ≤ G.V s (update y i (x i)) i := by
  filter_upwards [he.near] with y hy
  obtain ⟨b,hb⟩ := V_nonneg hg s y i
  rw [h _ (hy _ hb)]
  exact hb

theorem Pit.switch (h : G.Pit T C D s v z) (hc : G.Cell D s B) (hn : Thin B)
    (ht : Fits B r) (hx : Fits B x) (he : G.Feasible D s v z x)
    (hf : G.Floor η s v i) (hg : G.Guarded s r i) :
    ∀ᶠ y in 𝓝 x, 0 ≤ G.change D s v z (update y i (r i)) i := by
  by_cases hi : Controller B i
  · have eq : update x i (r i) = r := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      rw [update_of_ne hj]
      exact fixed_rivals hn hi hx ht j hj
    have hw := update_limit (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)) i (r i)
    rw [eq] at hw
    filter_upwards [hw.eventually (h.controlled hc (hn.rect hc.nonempty) ht hf hg)] with y hy
    apply hy
    intro a ha
    exact ht.option (by simpa only [update_self] using joint_pos_iff.mp ha i)
  have hh := (hc.alone hx hi).safe h.obs.bounded.normal (hf.eligible h.box h.margin he)
  obtain ⟨a,ha⟩ := hc.nonempty
  rw [(fixed_action hi hx ha).trans (fixed_action hi ht ha).symm] at hh
  exact hh.mono fun _ hy => hy.trans (hf.weak h.box h.prices h.obs.pos.le _)

theorem Pit.isolate (h : G.Pit T C D s v z) (hc : G.Cell D s B) (hn : Thin B)
    (ht : Fits B r) (hg : ∀ i, G.Floor η s v i → G.Guarded s r i) :
    G.IsolatedAim D s v z B r := by
  intro x hx he
  obtain ⟨M,_,hM⟩ := h.rate h.critical he
  have hh : ∀ᶠ y in 𝓝 x, ∀ i, G.Floor η s v i → 0 ≤ G.change D s v z (update y i (r i)) i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : G.Floor η s v i
    · exact (h.switch hc hn ht hx he hi (hg _ hi)).mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ hf => (hi hf).elim
  filter_upwards [hM,hh] with y hy hy'
  intro hb hr
  have hp := hy hb 0 le_rfl (fun i hi => by rw [neg_zero]; exact (hy' i hi).trans (hr i))
  rw [mul_zero] at hp
  exact leave_zero.mp (le_antisymm hp (G.leave_unit D s y).1)

theorem Pit.one (h : G.Pit T C D s v z) (hc : G.Cell D s B) (hn : Thin B)
    (hi : G.count D s v z B ≠ 0) : G.count D s v z B = 1 := by
  obtain ⟨x,u,hx,hs⟩ := h.choose hc hi
  exact (count_aim hc (hn.rect hc.nonempty) hx hs.feasible
    (h.isolate hc hn hx (fun _ hf => hs.guarded (hs.eligible hf)))).2

end SG.Game
