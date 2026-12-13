import GameTheory.Paper.Stop

/-!
# Exact optimal response on a public plan

At a leaf the credit is supplied by f. At a decision the best
response is a finite maximum over individual actions, with the
continuation chosen separately for each public observation.
-/
noncomputable section
open Set Finset Function
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] {G : Game S A} {T : Set S}

namespace Plan
variable {i : I}

def Pure (π : Reply S A i) := ∀ h s, ∃ b, π h s = Law.dirac b

def atStart (ρ : S → Reply S A i) : Reply S A i
  | [],s => ρ s [] s
  | (t,a)::h,s => ρ t ((t,a)::h) s

theorem atStart_response (P : Plan S A) (G : Game S A) (s : S) (ρ : S → Reply S A i)
    (f : S → ℝ) : P.response G s i (atStart ρ) f = P.response G s i (ρ s) f := by
  cases P <;> rfl

def joinReply (b : A i) (ρ : Joint A → S → Reply S A i) : Reply S A i
  | [],_ => Law.dirac b
  | (_,a)::h,s => atStart (ρ a) h s

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem pure_join (b : A i) (ρ : Joint A → S → Reply S A i) (h : ∀ a s, Pure (ρ a s)) :
    Pure (joinReply b ρ) := by
  rintro (_|⟨⟨_,a⟩, l⟩) s
  · exact ⟨b,rfl⟩
  cases l with
  | nil => exact h a s [] s
  | cons z l => exact h a z.1 (z::l) s

variable [∀ j, Nonempty (A j)]

def best (G : Game S A) (i : I) (f : S → ℝ) : Plan S A → S → ℝ
  | stop,s => f s
  | play x tail,s => maximum fun b : A i =>
    (joint (update x i (Law.dirac b))).avg fun a =>
      (G.q s a).avg fun t => best G i f (tail a t) t

theorem best_upper (G : Game S A) (i : I) (f : S → ℝ) (P : Plan S A) (s : S)
    (π : Reply S A i) : P.response G s i π f ≤ best G i f P s := by
  induction P generalizing s π with
  | stop => exact le_rfl
  | play x tail ih =>
    rw [response_play,best,joint_update]
    apply Law.upper
    intro b
    apply le_trans _ (le_maximum _ b)
    apply Law.mono
    intro a
    apply Law.mono
    intro t
    exact ih a t t _

theorem best_pure (G : Game S A) (i : I) (f : S → ℝ) (P : Plan S A) (s : S) :
    ∃ π : Reply S A i, Pure π ∧ P.response G s i π f = best G i f P s := by
  induction P generalizing s with
  | stop => exact ⟨fun _ _ => Law.dirac (Classical.arbitrary _),fun _ _ => ⟨_,rfl⟩,rfl⟩
  | play x tail ih =>
    choose ρ hp he using fun a t => ih a t t
    let v := fun b : A i => (joint (update x i (Law.dirac b))).avg fun a =>
      (G.q s a).avg fun t => best G i f (tail a t) t
    obtain ⟨b,hb⟩ := maximum_attained v
    refine ⟨joinReply b ρ,pure_join b ρ hp,?_⟩
    rw [response_play,best]
    have htail (a : Joint A) : tailReply (joinReply b ρ) s a = atStart (ρ a) := rfl
    simp only [htail,atStart_response,he]
    exact hb.symm

theorem best_iff (G : Game S A) (i : I) (f : S → ℝ) (P : Plan S A) (s : S) (w : ℝ) :
    best G i f P s ≤ w ↔ ∀ π : Reply S A i, P.response G s i π f ≤ w := by
  refine ⟨fun h π => (best_upper G i f P s π).trans h,fun h => ?_⟩
  obtain ⟨π,_,hπ⟩ := best_pure G i f P s
  exact hπ.ge.trans (h π)

end Plan
end SG
