import GameTheory.Absorbing.Pulse

/-! Proposition 4, the infimum of finite-plan costs is zero. -/
noncomputable section
open Set
namespace SG.Arena
variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [Nonempty I] (G : Arena B A)
  {d τ : ℝ}

/-- The stationary branch has already been dealt with when no such j exists. -/
theorem zero_cost (h : G.Accuracy d τ) (bad : ∃ j, G.r G.c j < G.rho j) :
    ∃ y ∈ G.box d, G.U d τ y = 0 := by
  have compact : IsCompact (G.box d) := isCompact_Icc
  have lm := G.lower_mem h.hd.le
  obtain ⟨v,hv,hmin⟩ := compact.exists_isMinOn ⟨_,lm⟩ (G.continuous_U τ h.hd.le).continuousOn
  refine ⟨v,hv,?_⟩
  by_contra hn
  let δ := G.U d τ v
  have hδ : 0 < δ := lt_of_le_of_ne (G.U_nonneg τ h.hd.le _) (Ne.symm hn)
  obtain ⟨υ,hυ,sep⟩ := G.isolation d h.ht
  let η := min υ (min (υ*δ) (G.length τ * G.κ * δ))
  have hη : 0 < η :=
    lt_min hυ (lt_min (mul_pos hυ hδ) (mul_pos (mul_pos (G.length_pos h.ht) G.hκ) hδ))
  have land (y) (hy : y ∈ G.box d) (x) (hx : G.response y x = x) :
      G.H x y ∈ G.box d ∧ G.U d τ (G.H x y) ≤ (1-G.p x) * G.U d τ y := by
    have ha := fixed_allowed h.hd.le h.small h.ht.le hy hx
    exact ⟨ha.1,drop h.hd.le hy ha⟩
  have bad' : ∃ u ∈ G.box d, G.slack u ≤ τ := by
    obtain ⟨j,hj⟩ := bad
    refine ⟨_,lm,(G.slack_le (G.lower d) j).trans ?_⟩
    unfold lower
    linarith [G.m_le_rho hj,h.ht,h.hd]
  let data : DescentData (I → ℝ) (Profile A) := {
    C := G.box d
    U := G.U d τ
    f := G.response
    H := fun y x => G.H x y
    p := G.p
    s := G.slack
    τ := τ
    η := η
    hτ := h.ht
    hη := hη
    convex := by
      intro y hy z hz a b ha hb hab
      constructor
      · intro i
        exact ((convex_Icc (𝕜 := ℝ) (G.lower d i) 1)
          (show y i ∈ Icc (G.lower d i) 1 from ⟨hy.1 _,hy.2 _⟩)
          (show z i ∈ Icc (G.lower d i) 1 from ⟨hz.1 _,hz.2 _⟩) ha hb hab).1
      · intro i
        exact ((convex_Icc (𝕜 := ℝ) (G.lower d i) 1)
          (show y i ∈ Icc (G.lower d i) 1 from ⟨hy.1 _,hy.2 _⟩)
          (show z i ∈ Icc (G.lower d i) 1 from ⟨hz.1 _,hz.2 _⟩) ha hb hab).2
    compact := compact
    cost := G.continuous_U τ h.hd.le
    fixed := G.continuous_response
    out := G.continuous_H
    prob := G.continuous_p
    slack := G.continuous_slack
    bounded := fun y hy => ⟨G.U_nonneg τ h.hd.le y,G.U_le_one τ hy⟩
    bad := bad'
    landing := fun y hy x hx => ⟨(land y hy x hx).1,(land y hy x hx).2.trans
      (mul_le_of_le_one_left (G.U_nonneg τ h.hd.le y) (sub_le_self _ (G.p_bounds x).1))⟩
    safe := fun _ hy _ hx => fixed_safe h.small hy hx
    strict := by
      intro y hy x hx hp
      have hpos : 0 < G.U d τ y := hδ.trans_le (hmin hy)
      have hp' : 0 < G.p x := lt_of_le_of_ne (G.p_bounds x).1 (Ne.symm hp)
      exact (land y hy x hx).2.trans_lt
        (mul_lt_of_lt_one_left hpos (sub_lt_self _ hp'))
    separate := by
      intro y hy hs x hx hp
      have hl := sep y hy hs x hx hp
      have hprod : η ≤ G.p x * G.U d τ y :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans
          (mul_le_mul hl (show δ ≤ G.U d τ y from hmin hy) hδ.le (G.p_bounds x).1)
      refine ⟨(min_le_left _ _).trans hl, (land y hy x hx).2.trans ?_⟩
      linarith
    pulse := by
      intro y hy hs ht
      obtain ⟨z,he,hz,hj⟩ := pulse_path h hy ⟨hs,ht⟩
      have hprod : η ≤ G.length τ * G.κ * G.U d τ y :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans
          (mul_le_mul_of_nonneg_left (show δ ≤ G.U d τ y from hmin hy)
            (mul_pos (G.length_pos h.ht) G.hκ).le)
      exact ⟨z,by linarith,hz,hj⟩ }
  exact data.impossible (cylinderFPP (point G.c))

theorem arbitrarily_cheap (h : G.Accuracy d τ) (bad : ∃ j, G.r G.c j < G.rho j)
    (e : ℝ) (he : 0 < e) : ∃ y c, G.Plan d τ y c ∧ c < e := by
  obtain ⟨y,hy,hu⟩ := G.zero_cost h bad
  exact ⟨y,cheap h.hd.le hy (hu.trans_lt he)⟩

end SG.Arena
