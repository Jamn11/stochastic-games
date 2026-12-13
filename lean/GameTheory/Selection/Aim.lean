import GameTheory.Selection.Global

/-! A direct homotopy of the Nash gain map to a constant target.
Every intervening fixed point does at least as well as a unilateral
switch to the target. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG

namespace Law
variable {B : Type} [Fintype B] {p q : Law B} {f : B → ℝ} {t : unitInterval}

theorem boost_mean (p : Law B) (f : B → ℝ) : p.avg f ≤ (p.boost f).avg f := by
  have h : 0 < ∑ a, (p.val a + p.gain f a) := by
    rw [sum_add_distrib,p.mass]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => le_max_left _ _)
  change _ ≤ ∑ b, (p.val b + p.gain f b)/(∑ a, (p.val a + p.gain f a))*f b
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [le_div_iff₀ h,sum_add_distrib,p.mass,mul_add,mul_one]
  simp only [add_mul,sum_add_distrib]
  rw [mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro a _
  by_cases he : f a ≤ p.avg f
  · simp [gain,max_eq_left (sub_nonpos.mpr he)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (not_le.mp he).le (le_max_left _ _)

theorem boost_le {b : B} (h : f b ≤ p.avg f) : (p.boost f).val b ≤ p.val b := by
  have hh : 0 ≤ ∑ a, p.gain f a := sum_nonneg fun _ _ => le_max_left _ _
  change (p.val b + p.gain f b)/(∑ a, (p.val a + p.gain f a)) ≤ _
  rw [sum_add_distrib,p.mass,div_le_iff₀ (by linarith : 0 < 1+∑ a, p.gain f a),
    show p.gain f b = 0 from max_eq_left (sub_nonpos.mpr h)]
  linarith [mul_nonneg (p.nn b) hh]

theorem aim_mean (h : (p.boost f).mix q t.val t.property = p) :
    q.avg f ≤ p.avg f := by
  by_cases ht : t.val = 0
  · have he : p.boost f = p := by
      exact (show p.boost f = (p.boost f).mix q t.val t.property by
        apply Subtype.ext; funext b; simp [mix,ht]).trans h
    exact q.upper ((boost_fixed p f).mp he)
  have hh := congrArg (fun u : Law B => u.avg f) h
  dsimp only at hh
  rw [mix_avg] at hh
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne t.property.1 (Ne.symm ht))
  linarith [mul_le_mul_of_nonneg_left (boost_mean p f) (sub_nonneg.mpr t.property.2)]

theorem aim_point (h : (p.boost f).mix q t.val t.property = p) (ht : 0 < t.val)
    {b : B} (hb : f b ≤ p.avg f) : p.val b ≤ q.val b := by
  have hh := congrArg (fun u : Law B => u.val b) h
  change (1-t.val)*(p.boost f).val b + t.val*q.val b = p.val b at hh
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_left (boost_le hb) (sub_nonneg.mpr t.property.2)]

theorem aim_support (h : (p.boost f).mix q t.val t.property = p)
    {b : B} (hq : q.val b = 0) (hb : 0 < p.val b) : p.avg f ≤ f b := by
  by_cases ht : 0 < t.val
  · exact le_of_not_gt fun hn => hb.not_le ((aim_point h ht hn.le).trans_eq hq)
  have ht' := le_antisymm (not_lt.mp ht) t.property.1
  have he : p.boost f = p := (show p.boost f = (p.boost f).mix q t.val t.property by
    apply Subtype.ext; funext b; simp [mix,ht']).trans h
  exact (p.on_support ((boost_fixed _ _).mp he) hb).ge

theorem le_equal (h : ∀ b, p.val b ≤ q.val b) : p = q := by
  apply Subtype.ext
  funext b
  refine (h b).eq_of_not_lt ?_
  intro hl
  exact (sum_lt_sum (s:=univ) (f:=p.val) (g:=q.val) (fun b _ => h b)
    ⟨b,mem_univ _,hl⟩).ne (p.mass.trans q.mass.symm)

end Law

namespace Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y r : Profile A} {B : Set (Joint A)} {t : unitInterval}

def aim (G : Game S A) (s : S) (z : S → I → ℝ) (r : Profile A)
    (t : unitInterval) (x : Profile A) := blend (G.stageMap s z x) r t

theorem aim_continuous (G : Game S A) (s : S) (z : S → I → ℝ) (r : Profile A) :
    Continuous (fun p : unitInterval × Profile A => G.aim s z r p.1 p.2) :=
  blend_continuous ((G.stage_map _ _).comp continuous_snd) continuous_const continuous_fst

theorem aim_compares (he : G.aim s (fill D v z) r t x = x) (i : I) :
    G.change D s v z (update x i (r i)) i ≤ G.change D s v z x i := by
  let f := G.compare s x (fill D v z) i
  have hh : ((x i).boost f).mix (r i) t.val t.property = x i := congrFun he i
  have ht := Law.aim_mean hh
  unfold f at ht
  rw [compare_avg] at ht
  apply sub_le_sub _ le_rfl
  unfold earn
  rw [trans_update]
  exact ht

theorem aim_feasible (hc : G.Cell D s B) (hr : Rectangular B)
    (hx : Fits B x) (hf : G.Feasible D s v z r) (he : G.aim s (fill D v z) r t x = x) :
    G.Feasible D s v z x := by
  by_cases ht : 0 < t.val
  · suffices x = r from this ▸ hf
    funext i
    apply Law.le_equal
    intro b
    by_cases hb : 0 < (x i).val b
    · have hs := hc.stays (hr.force hx (hx.option hb))
      have hk : G.compare s x (fill D v z) i b = (x i).avg (G.compare s x (fill D v z) i) := by
        rw [compare_avg,(hc.stays hx).earn (v:=v) (fun _ ht => fill_in ht)]
        exact congrFun (hs.earn (fun _ ht => fill_in ht)) i
      exact Law.aim_point (p:=x i) (q:=r i) (congrFun he i) ht hk.le
    exact (not_lt.mp hb).trans ((r i).nn _)
  have ht' : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
  rw [ht',aim,blend_zero] at he
  exact feasible_iff.mpr ⟨hc.stays hx,G.stage_fixed.mp he⟩

end Game
end SG
