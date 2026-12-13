import GameTheory.Alternative.Stability
import GameTheory.Alternative.PlanLaw

/-! Terminal reductions in the induction proving the alternative. If a
live witness is impossible, the reduced games have exit plans uniformly
over all sufficiently accurate replacement credits. -/
noncomputable section
open Function Set
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A}
  {T B D : Set S} {y : S → I → ℝ} {e : ℝ}

theorem trans_freeze {s : S} (hs : s ∉ D) (x : Profile A) :
    (G.freeze D y).trans s x = G.trans s x := by
  apply Subtype.ext
  funext t
  simp only [trans,fun a => (G.freeze_out (y := y) hs a).2]

theorem freeze_legal {s : S} {v : I → ℝ} {m m' : S → I → ℝ} {x : Profile A} {d : ℝ}
    (hs : s ∉ D) (hm : ∀ t i, m t i ≤ m' t i + e)
    (h : (G.freeze D y).Legal B m' v d s x) : G.Legal B m v (d+e) s x := by
  constructor
  · intro a ha t ht
    exact h.1 a ha t (by rw [(G.freeze_out hs a).2]; exact ht)
  · intro i b
    apply le_trans (b := (joint (update x i (Law.dirac b))).avg
      (fun a => ((G.freeze D y).q s a).avg fun t => m' t i + e))
    · apply Law.mono
      intro a
      rw [(G.freeze_out hs a).2]
      exact Law.mono _ fun t => hm _ _
    simp only [Law.add,Law.const,← add_assoc]
    exact add_le_add (h.2 i b) le_rfl

variable [∀ i, Nonempty (A i)]

theorem approximate_of_freeze (hb : G.Normal) (hy : (G.freeze D y).Normal)
    (he : 0 ≤ e) (hh : ∀ t ∈ D, ∀ i, G.level t i ≤ y t i + e) (hB : B ⊆ Dᶜ)
    {v : I → ℝ} (hv : (G.freeze D y).Live B (G.freeze D y).level v) {δ : ℝ} (hδ : e < δ) :
    G.ApproxLive B G.level δ := by
  let H := G.freeze D y
  obtain ⟨_,hconn,x,p,hp,hi,hl,hr⟩ := hv
  have hcmp := level_freeze_le hb hy he hh
  have heq : G.income x p = v := by
    funext i
    rw [← hr i]
    apply Law.cong
    intro s hs
    simp only [fun a => (G.freeze_out (y := y) (hB (hp s hs)) a).1]
  refine ⟨x,p,hp,?_,?_,?_⟩
  · intro f
    rw [← hi f]
    apply Law.cong
    intro s hs
    rw [trans_freeze (hB (hp s hs))]
  · intro s hs
    rw [heq]
    exact (freeze_legal (hB hs) hcmp (hl s hs)).weaken (fun i => by linarith)
  · rw [heq]
    intro s hs t ht
    apply Relation.ReflTransGen.mono _ (hconn (δ-e) (sub_pos.mpr hδ) s hs t ht)
    rintro u z ⟨hu,w,hw,hz⟩
    rw [trans_freeze (hB hu)] at hz
    exact ⟨hu,w,(freeze_legal (hB hu) hcmp hw).weaken (fun i => by linarith),hz⟩

def closeAt (G : Game S A) (t : S) (y : I → ℝ) : Game S A := G.freeze {t} (fun _ => y)

omit [∀ i, Nonempty (A i)] [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem close_normal (hb : G.Normal) (t : S) {y : I → ℝ} (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) :
    (G.closeAt t y).Normal := G.freeze_normal hb (fun _ _ => hy)

theorem level_close (hb : G.Normal) {t : S} {y : I → ℝ} (hy : ∀ i, y i ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ e) (hd : ∀ i, G.level t i ≤ y i + e) (s : S) (i : I) :
    G.level s i ≤ (G.closeAt t y).level s i + e :=
  level_freeze_le hb (close_normal hb t hy) he
    (by intro s hs; rw [Set.mem_singleton_iff.mp hs]; exact hd) s i

theorem close_value (hb : G.Normal) (t : S) {y : I → ℝ} (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) :
    (G.closeAt t y).level t = y :=
  terminal_level (close_normal hb t hy) (G.freeze_in (mem_singleton t))

def Cuts (G : Game S A) (T : Set S) (δ : ℝ) : Prop :=
  ∀ t ∉ T, ∀ y : I → ℝ, (∀ i, y i ∈ Icc (0:ℝ) 1) → (∀ i, G.level t i ≤ y i + δ) →
    (G.closeAt t y).Exits (T ∪ {t}) (G.closeAt t y).level

def Smaller (G : Game S A) (T : Set S) : Prop :=
  ∀ t ∉ T, ∀ y : I → ℝ, (∀ i, y i ∈ Icc (0:ℝ) 1) →
    (G.closeAt t y).Alternative (T ∪ {t}) (G.closeAt t y).level

theorem cuts (hb : G.Normal) (no : ¬ G.StaysSome T G.level) (ih : G.Smaller T) :
    ∃ δ : ℝ, 0 < δ ∧ G.Cuts T δ := by
  obtain ⟨a,ha,hh⟩ := no_live_gap no
  refine ⟨a/2,half_pos ha,fun t ht y hy hd => ?_⟩
  rcases ih t ht y hy with ⟨B,hB,v,hv⟩|h
  · have hn : B ⊆ ({t} : Set S)ᶜ := fun z hz h => hB hz (Or.inr h)
    have h' : B ⊆ Tᶜ := fun z hz h => hB hz (Or.inl h)
    apply (hh B h' _).elim
    exact approximate_of_freeze hb (close_normal hb t hy) (half_pos ha).le
      (by intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hd) hn hv (by linarith)
  · exact h

end SG.Game
