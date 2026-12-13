import GameTheory.Tree.Step

/-! Implementation of an arbitrary finite promise tree, with explicit
balances at every node and arbitrarily accurate calls. -/
noncomputable section
open Set Function Finset
open scoped Classical
namespace SG.Game
open Moment Account
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  {T : Set S} {s t : S} {η l c ξ : ℝ} {v C : I → ℝ}

theorem stop_cover (hη : 0 < η) (hv : G.Inside s η v)
    (hm : Within G.level) (h : Valid η l C) (hd : 1 ≤ D η l C v c) (hξ : 0 ≤ ξ) :
    Plan.Covers G .stop s T v (D η l C v c+ξ) (fun i => E η l C i+ξ) := by
  refine ⟨(failAt_range T s).2.trans (by linarith),fun i => ?_,fun i π => ?_⟩
  · change |G.level s i - v i| ≤ _
    rw [abs_le]
    constructor <;> linarith [(hm s i).1,(hm s i).2,(hv.2 i).1,(hv.2 i).2]
  · change G.level s i ≤ v i + (E η l C i + ξ)
    linarith [inside_unit hv i,valid_E hη h i]

theorem Offer.realize (hη : η ∈ Ioc (0:ℝ) 1) (hm : Within G.level)
    {x : Profile A} {z : Joint A × S → I → ℝ} {Z : Score A}
    (h : G.Offer T η s x z v Z) (b : Joint A × S → ℝ)
    (hz : ∀ o, 0 < (G.outcome s x).val o → ¬ ended T o → G.Inside o.2 η (z o))
    (ha : Active η l C ((G.outcome s x).avg (keep (ended T) b))) (hξ : 0 < ξ)
    (ih : ∀ o, 0 < (G.outcome s x).val o → ¬ ended T o →
      ∀ {l' C'}, Valid η l' C' → ∃ P : Plan S A, P.Covers G o.2 T (z o)
        (D η l' C' (z o) (b o)+ξ) (fun i => E η l' C' i+ξ)) :
    ∃ P : Plan S A, P.Covers G s T v
      (D η l C v ((G.outcome s x).avg (keep (ended T) b))+ξ) (fun i => E η l C i+ξ) := by
  let p := G.outcome s x
  let l' := l+η^2*G.hazard T s x
  let C' := addScore C Z (S := S)
  let d := fun o => D η l' (C' o) (z o) (b o)
  have hplans (o) : ∃ Q : Plan S A, (¬ 0 < p.val o → Q = .stop) ∧ (ended T o → Q = .stop) ∧
      (0 < p.val o → ¬ ended T o → Q.Covers G o.2 T (z o) (d o+ξ)
        (fun i => E η l' (C' o) i+ξ)) := by
    by_cases hp : 0 < p.val o
    · by_cases he : ended T o
      · exact ⟨.stop,fun _ => rfl,fun _ => rfl,fun _ hn => (hn he).elim⟩
      obtain ⟨Q,hQ⟩ := ih o hp he (h.next_valid hη ha hp)
      exact ⟨Q,fun hn => (hn hp).elim,fun hn => (he hn).elim,fun _ _ => hQ⟩
    · exact ⟨.stop,fun _ => rfl,fun _ => rfl,fun h' => (hp h').elim⟩
  choose Q h₀ ht hh using hplans
  let P := Plan.play x fun a t => Q (a,t)
  have hu (o) (ho : 0 < p.val o) (i) : z o i ∈ Icc (0:ℝ) 1 := by
    by_cases he : ended T o
    · rw [h.terminal o he]; exact hm _ _
    · exact (hz _ ho he).2 i
  have hd : p.avg (fun o => keep (ended T) d o + ξ) ≤
      D η l C v (p.avg (keep (ended T) b))+ξ := by
    rw [Law.add,Law.const]
    exact add_le_add (h.honest ha.nn C b hu) le_rfl
  have heq (f : S → ℝ) : P.mean G s f = p.avg (fun o => (Q o).mean G o.2 f) :=
    (G.outcome_avg s x (fun o => (Q o).mean G o.2 f)).symm
  refine ⟨P,?_,fun i => ?_,h.reply hη ha ξ hξ.le Q h₀ ht (fun o ho hn => (hh o ho hn).2.2)⟩
  · rw [heq]
    apply le_trans _ hd
    apply Law.mono_pos
    intro o ho
    by_cases he : ended T o
    · simp only [ht _ he,Plan.mean_stop,failAt,if_pos (show o.2 ∈ T from he),
        keep,if_pos he,zero_add]
      exact hξ.le
    · rw [keep,if_neg he]
      exact (hh o ho he).1
  · rw [Plan.credit,heq,← h.mean i,← Law.sub]
    apply le_trans _ hd
    let hb := fun o => (Q o).credit G o.2 G.level i - z o i
    change |p.avg _| ≤ _
    have hh' (o) (ho : 0 < p.val o) : |hb o| ≤ keep (ended T) d o + ξ := by
      by_cases he : ended T o
      · simp only [hb,h.terminal _ he,ht _ he,Plan.credit,Plan.mean_stop,sub_self,abs_zero,
          keep,if_pos he,zero_add]
        exact hξ.le
      · rw [keep,if_neg he]
        exact (hh o ho he).2.1 i
    rw [abs_le]
    constructor
    · rw [← zero_sub,← p.const 0,← Law.sub]
      apply Law.mono_pos
      intro o ho
      rw [zero_sub]
      exact (abs_le.mp (hh' o ho)).1
    · exact p.mono_pos fun o ho => (abs_le.mp (hh' o ho)).2

variable [∀ i, Nonempty (A i)]

theorem output_slack (hb : G.Normal) (p : Law S) (t : S) {z : I → ℝ}
    (_hz : ∀ i, z i ∈ Icc (0:ℝ) 1) :
    p.val t * slack z + (1-p.val t) ≤ slack (G.output p t z) := by
  let f := G.price t z
  have hmean : Mean p f (G.output p t z) := fun _ => rfl
  have hs := slack_id hmean
  have hl := variance_nn p f (G.output p t z)
  have hh : p.avg (fun u => (if u = t then slack z else 1)) ≤
      p.avg (fun u => slack (f u)) := by
    apply Law.mono
    intro u
    by_cases e : u = t
    · simp [e,f,price]
    · simp only [f,price,if_neg e]
      exact slack_one (level_within hb u)
  have heq : p.avg (fun u => if u = t then slack z else 1) = p.val t*slack z + (1-p.val t) := by
    have h₀ : (fun u => if u = t then slack z else 1) =
        (fun u => (if u = t then slack z - 1 else 0) + 1) := by
      funext u; split <;> ring
    rw [h₀,Law.add,Law.const]
    simp [Law.avg]
    ring
  linarith

theorem Tree.realize (hb : G.Normal) (ht : G.AbsorbingOn T) (hη : η ∈ Ioc (0:ℝ) 1)
    (h : G.Tree T η s v c) (hvalid : Valid η l C) (hξ : 0 < ξ) :
    ∃ P : Plan S A, P.Covers G s T v (D η l C v c+ξ) (fun i => E η l C i+ξ) := by
  have hm := level_within hb
  induction h generalizing l C ξ with
  | leaf hs hv =>
    refine ⟨.stop,stop_cover hη.1 hv hm hvalid ?_ hξ.le⟩
    by_contra! hn
    exact (active hη.1 hvalid hv.2 zero_le_one hn).budget.not_le hη.2
  | @gap s v z c hv tail ih =>
    by_cases ha : 1 ≤ D η l C v (dist v z+c)
    · exact ⟨.stop,stop_cover hη.1 hv hm hvalid ha hξ.le⟩
    have h₀ := active hη.1 hvalid hv.2 (add_nonneg dist_nonneg tail.nn) (lt_of_not_ge ha)
    obtain ⟨P,hp,hc,hd⟩ := ih (h₀.gap hη.1 dist_nonneg (le_add_of_nonneg_right tail.nn)) hξ
    have hh := gap_honest hη.1 hv.2 tail.mem.2 C l c
    refine ⟨P,hp.trans (by linarith [dist_nonneg (x := v) (y := z)]),fun i => ?_,fun i π => ?_⟩
    · apply (abs_sub_le _ (z i) _).trans
      linarith [hc i,coordinate_dist z v i,dist_comm v z]
    · apply (hd i π).trans
      simp only [E,mul_add,mul_div_cancel₀ _ hη.1.ne']
      linarith [(abs_le.mp (coordinate_dist v z i)).1]
  | @call s t y p z c hs h hy hz hv tail ih =>
    by_cases ha : 1 ≤ D η l C (G.output p t z) (p.val t*c)
    · exact ⟨.stop,stop_cover hη.1 hv hm hvalid ha hξ.le⟩
    have h₀ := active hη.1 hvalid hv.2 (mul_nonneg (p.nn _) tail.nn) (lt_of_not_ge ha)
    have hp : 1-p.val t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (p.le_one _),
      sub_le_self _ (p.nn _)⟩
    have hl : Valid η (l+η^2*(1-p.val t)) C := by
      simpa only [add_zero] using h₀.advance hη hp (Z := 0) (fun _ => hη.1.le)
    obtain ⟨Q,hQ⟩ := ih hl (half_pos hξ)
    have hE (i) : η + η^3 ≤ E η (l+η^2*(1-p.val t)) C i + ξ/2 := by
      linarith [valid_E hη.1 hl i,pow_le_of_le_one hη.1.le hη.2 (show 3 ≠ 0 by decide),hη.1]
    obtain ⟨R,hf,hc,hd⟩ := h.lift hb ht hη.1.le hy hz hQ hE (half_pos hξ)
    have hh := call_honest hη.1 ⟨p.nn t,p.le_one t⟩ (output_slack hb p t tail.mem.2) C c h₀.nn
    have hg := mul_le_of_le_one_left (half_pos hξ).le (p.le_one t)
    refine ⟨R,hf.trans (by linarith),fun i => (hc i).trans (by linarith),fun i π => ?_⟩
    apply (hd i π).trans
    simp only [E]
    linarith
  | @play s v x z Z hs hv h c tail ih =>
    by_cases ha : 1 ≤ D η l C v ((G.outcome s x).avg (keep (ended T) c))
    · exact ⟨.stop,stop_cover hη.1 hv hm hvalid ha hξ.le⟩
    exact h.realize hη hm c (fun o ho he => (tail o ho he).mem)
      (active hη.1 hvalid hv.2 (Tree.play hs hv h c tail).nn (lt_of_not_ge ha)) hξ
      (fun o ho he _ _ h' => ih o ho he h' hξ)

end SG.Game
