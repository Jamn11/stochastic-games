import GameTheory.General.Exit
import GameTheory.General.Live
import GameTheory.General.Glue

/-! The implementation theorem of the multistate paper. The hypotheses
are explicit. This file proves the implication from the alternative and
upper punishments to uniform equilibrium, including induction on the
number of live states and rescaling of rewards. -/
noncomputable section
open Set
open scoped Classical
namespace SG.Game

variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def Alternative (T : Set S) (m : S → I → ℝ) : Prop :=
  G.StaysSome T m ∨ G.Exits T m

/-- This predicate has no equilibrium hypothesis. It separates the
structural assertions to be proved about normalized games. -/
def LocalData (T : Set S) : Prop :=
  ∃ m : S → I → ℝ, Within m ∧ G.Terminals T m ∧ G.LowerStep m ∧
    G.UpperPunishment m ∧ G.Alternative T m

omit [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I] in
theorem fewer_live {T B : Set S} (hne : B.Nonempty) (hB : B ⊆ Tᶜ) :
    (T ∪ B)ᶜ.ncard < Tᶜ.ncard := by
  refine ncard_lt_ncard ?_ (Set.toFinite _)
  apply (ssubset_iff_of_subset (compl_subset_compl.mpr (subset_union_left : T ⊆ T ∪ B))).mpr
  obtain ⟨s,hs⟩ := hne
  exact ⟨s,hB hs,fun hn => hn (Or.inr hs)⟩

theorem normalization :
    ∃ (G' : Game S A) (a b : ℝ), 0 < a ∧ G'.q = G.q ∧
      (∀ s x i, G'.r s x i = b + a * G.r s x i) ∧
      ∀ s x i, G'.r s x i ∈ Icc (1/4:ℝ) (3/4) := by
  obtain ⟨M,hM,h⟩ := finite_bound (fun z : S × Joint A × I => |G.r z.1 z.2.1 z.2.2|)
  have hc : 0 < 4*(M+1) := by linarith
  let a := 1/(4*(M+1))
  have ha : 0 < a := div_pos one_pos hc
  refine ⟨⟨fun s x i => 1/2+a*G.r s x i,G.q⟩,a,1/2,ha,rfl,fun _ _ _ => rfl,?_⟩
  intro s x i
  have hr : |G.r s x i| ≤ M := h (s,x,i)
  have ham : a * M ≤ 1/4 := by
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ hc]
    linarith
  change (1/2+a*G.r s x i:ℝ) ∈ _
  constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp hr).1 ha.le,
    mul_le_mul_of_nonneg_left (abs_le.mp hr).2 ha.le]

variable [Nonempty I]

theorem uniform_normal_of_data (G : Game S A)
    (data : ∀ H : Game S A, H.Normal → ∀ T, H.AbsorbingOn T → H.LocalData T)
    (hb : G.Normal) (T : Set S) (ht : G.AbsorbingOn T) : G.HasUniform := by
  obtain ⟨m,hm,hT,hl,hp,h⟩ := data G hb T ht
  rcases h with ⟨B,hB,v,hv⟩|h
  · have hred := uniform_normal_of_data (G.freeze B (fun _ => v)) data
      (G.freeze_normal hb (fun _ _ => hv.unit hb)) (T ∪ B)
      (G.freeze_absorbing ht B (fun _ => v))
    exact G.uniform_splice hred (hv.implement hb hl hp)
  · exact G.uniform_of_exits hb hm hT hp h
termination_by Tᶜ.ncard
decreasing_by exact fewer_live hv.1 hB

theorem uniform_of_data
    (data : ∀ H : Game S A, H.Normal → ∀ T, H.AbsorbingOn T → H.LocalData T) :
    G.HasUniform := by
  obtain ⟨H,a,b,ha,hq,hr,hb⟩ := G.normalization
  apply G.of_affine H a b ha hq hr
  have hh : H.Normal := by
    intro s x i
    constructor <;> linarith [(hb s x i).1,(hb s x i).2]
  exact H.uniform_normal_of_data data hh ∅ (fun _ hs => hs.elim)

end SG.Game
