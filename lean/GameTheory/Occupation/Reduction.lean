import GameTheory.Occupation.Merged

/-! Interface between the geometric continuation and the rest of
the general argument. All conditions of the remaining implication
are printed in the public audit. -/
noncomputable section
open Set
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] [∀ i, Nonempty (A i)] {G : Game S A} {T : Set S}
  {x : S → Profile A} {u : ℝ → S → Profile A} {v : I → ℝ} {w η : ℝ}
  {C : Smoothing I η}

def FinalData (G : Game S A) (T : Set S) (C : Smoothing I η) (x : S → Profile A) :=
  (∃ B, G.Pool T B ∧ G.Ready B x ∧ G.Ranking B Tᶜ x) ∨
  (∃ B X δ, G.Pool T B ∧ G.Ready B X ∧ G.Rates T δ ∧
    (∀ s ∈ B, G.Source T C B δ s (X s)) ∧
    ∀ s ∈ B, Thin (G.component B s (X s)))

theorem FinalData.stays (h : G.FinalData T C x) (H : G.Obstruction T η)
    (hg : G.Generic T C) (hb : G.Bottom T C v w) (hx : G.Global T C v x u) :
    G.StaysSome T G.level := by
  rcases h with ⟨B,hc,hr,hd⟩ | ⟨B,X,δ,hc,hr,ha,hs,ht⟩
  · exact (hx.collected hb H hg hc hr hd).stays hc.toClassSet hr
  exact hr.merged H.bounded.normal ha hc hs ht

def Continuation (G : Game S A) :=
  ∀ (T : Set S) (η : ℝ) (C : Smoothing I η) (v : I → ℝ) (w : ℝ) (x : S → Profile A)
    (u : ℝ → S → Profile A), G.Obstruction T η → G.Generic T C →
    G.Bottom T C v w → G.Global T C v x u → G.FinalData T C x

theorem Continuation.stays (h : G.Continuation) (H : G.Obstruction T η) : G.StaysSome T G.level := by
  obtain ⟨C,hg⟩ := H.choose
  obtain ⟨v,w,hb⟩ := H.bottom C
  obtain ⟨x,u,hx⟩ := hb.global H
  exact (h T η C v w x u H hg hb hx).stays H hg hb hx

theorem uniform_of_continuation [Nonempty I] (G : Game S A)
    (h : ∀ H : Game S A, H.Continuation) : G.HasUniform :=
  G.uniform_of_obstruction fun H _ _ => (h H).stays

end SG.Game
