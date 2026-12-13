import GameTheory.Selection.Aim

/-! An isolated rectangular component with strict inequalities
throughout has count one. We separate the local condition that is
also useful when only one representative is known to be strict. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y r : Profile A} {B : Set (Joint A)} {t : unitInterval}

theorem aim_binds (hc : G.Cell D s B) (hr : Rectangular B)
    (hx : Fits B x) (hf : G.Feasible D s v z x) (ht : Fits B r) :
    ∀ᶠ y in 𝓝 x, ∀ t, G.aim s (fill D v z) r t y = y → G.Binds D s v z x y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i b, G.change D s v z (force x i b) i ≠ 0 →
      G.compare s y (fill D v z) i b < G.earn s y (fill D v z) i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro b
    by_cases hb : G.change D s v z (force x i b) i = 0
    · exact Eventually.of_forall fun _ hn => (hn hb).elim
    have hj : G.compare s x (fill D v z) i b < G.earn s x (fill D v z) i := by
      rw [hf.stays.earn (v:=v) (fun _ ht => fill_in ht)]
      exact sub_neg.mp ((hf.best i b).lt_of_ne hb)
    have h₀ : Tendsto id (𝓝 x) (𝓝 x) := tendsto_id
    have hz := tendsto_const_nhds (x:=fill D v z) (f:=𝓝 x)
    exact ((G.compare_limit s h₀ hz i b).eventually_lt
      (tendsto_pi_nhds.mp (G.earn_limit s h₀ hz) i) hj).mono fun _ hh _ => hh
  filter_upwards [he] with y hy
  intro t hty i b hb
  by_contra hn
  have hz : (r i).val b = 0 := by
    refine le_antisymm (not_lt.mp ?_) ((r i).nn _)
    intro hp
    have hs := hc.stays (hr.force hx (ht.option hp))
    exact hn (congrFun (hs.zero v z) i)
  have hh : ((y i).boost (G.compare s y (fill D v z) i)).mix (r i) t.val t.property = y i :=
    congrFun hty i
  have ha := Law.aim_support hh hz hb
  rw [compare_avg] at ha
  exact (hy i b hn).not_le ha

def IsolatedAim (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ)
    (B : Set (Joint A)) (r : Profile A) := ∀ x, Fits B x → G.Feasible D s v z x →
  ∀ᶠ y in 𝓝 x, G.Binds D s v z x y →
    (∀ i, G.change D s v z (update y i (r i)) i ≤ G.change D s v z y i) → G.Stays D s y

theorem aim_part (hc : G.Cell D s B) (hr : Rectangular B) (ht : Fits B r)
    (hf : G.Feasible D s v z r) (hi : G.IsolatedAim D s v z B r) :
    Part (graphFix (G.aim s (fill D v z) r)) (fun p => Fits B p.2) := by
  rintro ⟨a,x⟩ he
  dsimp only
  by_cases hx : Fits B x
  · have hw := aim_feasible hc hr hx hf he
    have hh : ∀ᶠ y in 𝓝 x, ∀ t, G.aim s (fill D v z) r t y = y → Fits B y := by
      filter_upwards [aim_binds hc hr hx hw ht,hi x hx hw,hc.part x hw.stays] with y h₁ h₂ h₃
      intro t h
      exact (h₃ (h₂ (h₁ _ h) (aim_compares h))).mpr hx
    filter_upwards [continuous_snd.continuousAt.eventually hh] with q hq
    exact fun h => iff_of_true (hq _ h) hx
  have hn : {y | Fits B y}ᶜ ∈ 𝓝 x := (fits_closed B).isOpen_compl.mem_nhds hx
  filter_upwards [continuous_snd.continuousAt.eventually hn] with q hq
  exact fun _ => iff_of_false hq hx

variable [∀ i, Nonempty (A i)]

theorem count_aim (hc : G.Cell D s B) (hr : Rectangular B) (ht : Fits B r)
    (hf : G.Feasible D s v z r) (hi : G.IsolatedAim D s v z B r) :
    Part (fixed (G.stageMap s (fill D v z))) (Fits B) ∧ G.count D s v z B = 1 := by
  have hh := aim_part hc hr ht hf hi
  have he := (playerChart A).index_homotopy (G.aim_continuous _ _ _) hh 0 1
  rw [show G.aim s (fill D v z) r 0 = G.stageMap s (fill D v z) from funext fun _ => blend_zero _ _,
    show G.aim s (fill D v z) r 1 = (fun _ => r) from funext fun _ => blend_one _ _] at he
  refine ⟨?_,he.trans ((playerChart A).index_const r ht)⟩
  exact hh.pull (g:=fun y => (0,y)) (continuous_const.prodMk continuous_id)
    (fun y hy => by simpa only [graphFix,aim,blend_zero] using hy)

theorem count_strict (hc : G.Cell D s B) (hr : Rectangular B)
    (hf : ∀ x, Fits B x → G.Deter D s v z x) :
    Part (fixed (G.stageMap s (fill D v z))) (Fits B) ∧ G.count D s v z B = 1 := by
  obtain ⟨a,ha⟩ := hc.nonempty
  have hp := fits_point.mpr ha
  apply count_aim hc hr hp (hf _ hp).feasible
  intro x hx _
  apply Eventually.of_forall
  intro y hb _
  apply hc.stays
  apply hr.fits
  intro i b hy
  exact hc.force_option hx (by_contra fun hn => ((hf _ hx).strict i b hn).ne (hb i b hy))

end SG.Game
