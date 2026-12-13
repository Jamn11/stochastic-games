import GameTheory.Specification.General
import GameTheory.Specification.Quitting

/-!
# A second way to specify the original question

The declarations down through Payoff use no definitions from the project.
Here a strategy takes a time, all the observed states through that time,
and the strictly preceding actions. There is a separate sum over each of
the state draws and the simultaneous action sequences. Time starts at 0.
This is an additional check. Neither existence proof imports this file.
-/
noncomputable section
open Finset Function
namespace Dated
variable {I S : Type} {A : I → Type}

abbrev Move {I : Type} (A : I → Type) := (i : I) → A i
abbrev Rule (S : Type) {I : Type} (A : I → Type) (i : I) :=
  (t : ℕ) → (Fin (t+1) → S) → (Fin t → Move A) → A i → ℝ
abbrev Profile (S : Type) {I : Type} (A : I → Type) := (i : I) → Rule S A i

def Legal [∀ i, Fintype (A i)] (i : I) (π : Rule S A i) : Prop :=
  ∀ t states actions, (∀ b, 0 ≤ π t states actions b) ∧ ∑ b, π t states actions b = 1

def states {k : ℕ} (z : S) (y : Fin k → S) : Fin (k+1) → S := Fin.cons (α:=fun _ => S) z y

def chance [Fintype I] (q : S → Move A → S → ℝ) (σ : Profile S A)
    {k : ℕ} (z : S) (y : Fin k → S) (a : Fin k → Move A) : ℝ :=
  ∏ t : Fin k, q (states z y t.castSucc) (a t) (y t) *
    ∏ i, σ i t.val (fun j => states z y (j.castLE (Nat.succ_le_succ t.isLt.le)))
                     (fun j => a (j.castLE t.isLt.le)) (a t i)

def gamma [Fintype I] [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]
    (r : S → Move A → I → ℝ) (q : S → Move A → S → ℝ)
    (k : ℕ) (z : S) (σ : Profile S A) (i : I) : ℝ :=
  (∑ y : Fin k → S, ∑ a : Fin k → Move A,
    chance q σ z y a * ∑ t, r (states z y t.castSucc) (a t) i) / (k:ℝ)

def Payoff [Fintype I] [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]
    (r : S → Move A → I → ℝ) (q : S → Move A → S → ℝ)
    (g : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (σ : Profile S A) (K : ℕ), 0 < K ∧ (∀ i, Legal i (σ i)) ∧
    ∀ (z : S) (i : I) (k : ℕ), K ≤ k →
      |gamma r q k z σ i - g z i| ≤ ε ∧
      ∀ π : Rule S A i, Legal i π → gamma r q k z (update σ i π) i ≤ g z i + ε

/-! The two presentations of a public history are in bijection at every
length, without a reachability condition. -/

abbrev Observation (S : Type) {I : Type} (A : I → Type) :=
  Σ t : ℕ, (Fin (t+1) → S) × (Fin t → Move A)

def encode : Observation S A → List (S × Move A) × S
  | ⟨t,Z,a⟩ => (List.ofFn (fun j : Fin t => (Z j.castSucc, a j)), Z (Fin.last t))

theorem bijective : Bijective (encode (S:=S) (A:=A)) := by
  constructor
  · rintro ⟨t,Z,a⟩ ⟨u,Y,b⟩ h
    have htu := congrArg (fun x => x.1.length) h
    simp only [encode,List.length_ofFn] at htu
    subst u
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have h3 := List.ofFn_injective h₁
    have hZ : Z = Y := by
      funext j
      refine Fin.lastCases h₂ (fun l => ?_) j
      exact congrArg Prod.fst (congrFun h3 l)
    have ha : a = b := by
      funext j
      exact congrArg Prod.snd (congrFun h3 j)
    rw [hZ,ha]
  rintro ⟨h,s⟩
  refine ⟨⟨h.length,Fin.snoc (α:=fun _ => S) (fun j => (h.get j).1) s,fun j => (h.get j).2⟩,?_⟩
  simp only [encode,Fin.snoc_castSucc,Fin.snoc_last,Prod.mk.eta,List.ofFn_get]

def histories : Observation S A ≃ List (S × Move A) × S := Equiv.ofBijective encode bijective

def timed {i : I} (π : PublicGame.Rule S A i) : Rule S A i :=
  fun t Z a => π (encode ⟨t,Z,a⟩).1 (Z (Fin.last t))

def listed {i : I} (π : Rule S A i) : PublicGame.Rule S A i := fun h s =>
  let w := histories.symm (h,s)
  π w.1 w.2.1 w.2.2

@[simp] theorem timed_listed {i : I} (π : Rule S A i) : timed (listed π) = π := by
  funext t Z a
  let f := fun w : Observation S A => π w.1 w.2.1 w.2.2
  exact congrArg f (histories.symm_apply_apply ⟨t,Z,a⟩)

@[simp] theorem listed_timed {i : I} (π : PublicGame.Rule S A i) : listed (timed π) = π := by
  funext h s
  let f := fun w : List (S × Move A) × S => π w.1 w.2
  exact congrArg f (histories.apply_symm_apply (h,s))

theorem legal_timed [∀ i, Fintype (A i)] {i : I} {π : PublicGame.Rule S A i}
    (h : PublicGame.Allowed i π) : Legal i (timed π) := fun _ _ _ => h _ _

theorem legal_listed [∀ i, Fintype (A i)] {i : I} {π : Rule S A i}
    (h : Legal i π) : PublicGame.Allowed i (listed π) := fun _ _ => h _ _ _

def convert (σ : PublicGame.Strategies S A) : Profile S A := fun i => timed (σ i)
def back (σ : Profile S A) : PublicGame.Strategies S A := fun i => listed (σ i)

@[simp] theorem convert_back (σ : Profile S A) : convert (back σ) = σ := by
  funext i
  exact timed_listed _

theorem convert_update [DecidableEq I] (σ : PublicGame.Strategies S A)
    (i : I) (π : PublicGame.Rule S A i) :
    convert (update σ i π) = update (convert σ) i (timed π) := by
  funext j
  by_cases h : j = i
  · subst j; simp [convert]
  simp [convert,h]

def paths (S : Type) {I : Type} (A : I → Type) (k : ℕ) :
    ((Fin k → S) × (Fin k → Move A)) ≃ PublicGame.Play S A k where
  toFun w t := (w.2 t,w.1 t)
  invFun ω := (fun j => (ω j).2,fun j => (ω j).1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {k : ℕ}

theorem state_at (z : S) (y : Fin k → S) (a : Fin k → Move A) (t : Fin k) :
    PublicGame.current z (paths S A k (y,a)) t = states z y t.castSucc := by
  rcases t with ⟨n,h⟩
  cases n <;> rfl

theorem time_at {i : I} (π : PublicGame.Rule S A i)
    (z : S) (y : Fin k → S) (a : Fin k → Move A) (t : Fin k) :
    π (PublicGame.past z (paths S A k (y,a)) t) (PublicGame.current z (paths S A k (y,a)) t) =
      timed π t.val (fun j => states z y (j.castLE (Nat.succ_le_succ t.isLt.le)))
                    (fun j => a (j.castLE t.isLt.le)) := by
  simp only [PublicGame.past,state_at]
  rfl

theorem same_mass [Fintype I] (q : S → Move A → S → ℝ) (σ : PublicGame.Strategies S A)
    (z : S) (y : Fin k → S) (a : Fin k → Move A) :
    PublicGame.weight q σ z (paths S A k (y,a)) = chance q (convert σ) z y a := by
  unfold PublicGame.weight chance
  apply prod_congr rfl
  intro t _
  rw [mul_comm]
  apply congrArg₂ (· * ·)
  · exact congrArg (fun s => q s (a t) (y t)) (state_at z y a t)
  apply prod_congr rfl
  intro i _
  exact congrFun (time_at (σ i) z y a t) (a t i)

variable [Fintype I] [DecidableEq I] [Fintype S] [∀ i, Fintype (A i)]

theorem same_average (r : S → Move A → I → ℝ) (q : S → Move A → S → ℝ)
    (k : ℕ) (z : S) (σ : PublicGame.Strategies S A) (i : I) :
    PublicGame.average r q k z σ i = gamma r q k z (convert σ) i := by
  rw [PublicGame.average_eq,PublicGame.expected,← Equiv.sum_comp (paths S A k),
    Fintype.sum_prod_type,gamma]
  simp only [same_mass,PublicGame.rewards,state_at]
  rfl

theorem same_deviation (r : S → Move A → I → ℝ) (q : S → Move A → S → ℝ)
    (k : ℕ) (z : S) (σ : PublicGame.Strategies S A) (i : I) (π : PublicGame.Rule S A i) :
    PublicGame.average r q k z (update σ i π) i =
      gamma r q k z (update (convert σ) i (timed π)) i := by
  rw [same_average,convert_update]

theorem same_target (r : S → Move A → I → ℝ) (q : S → Move A → S → ℝ) (g : S → I → ℝ) :
    PublicGame.UniformPayoff r q g ↔ Payoff r q g := by
  constructor
  · intro h ε he
    obtain ⟨σ,K,hs,hK,hπ⟩ := h ε he
    refine ⟨convert σ,K,hK,fun j => legal_timed (hs j), fun z i k hk => ?_⟩
    obtain ⟨hl,hu⟩ := hπ k hk z i
    rw [← same_average]
    refine ⟨hl,fun ρ hρ => ?_⟩
    have h := hu _ (legal_listed hρ)
    rw [same_deviation,timed_listed] at h
    exact h
  intro h ε he
  obtain ⟨σ,K,hK,hs,hπ⟩ := h ε he
  refine ⟨back σ,K,fun j => legal_listed (hs j),hK,fun k hk z i => ?_⟩
  obtain ⟨hl,hu⟩ := hπ z i k hk
  rw [same_average,convert_back]
  refine ⟨hl,fun π hp => ?_⟩
  rw [same_deviation,convert_back]
  exact hu _ (legal_timed hp)

/-- The initial request, with n players labelled 0 through n−1 and
the hypotheses on q written without any defined predicates. -/
theorem general (n : ℕ) (_hn : 3 ≤ n) (Z : Type) [Fintype Z] (B : Fin n → Type)
    [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)]
    (r : Z → ((j : Fin n) → B j) → Fin n → ℝ) (q : Z → ((j : Fin n) → B j) → Z → ℝ)
    (hq : ∀ s a, (∀ u, 0 ≤ q s a u) ∧ ∑ u, q s a u = 1) :
    ∃ g : Z → Fin n → ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile Z B) (K : ℕ), 0 < K ∧ (∀ j, Legal j (σ j)) ∧
        ∀ (z : Z) (i : Fin n) (k : ℕ), K ≤ k →
          |gamma r q k z σ i - g z i| ≤ ε ∧
          ∀ π : Rule Z B i, Legal i π →
            gamma r q k z (update σ i π) i ≤ g z i + ε := by
  obtain ⟨g,hg⟩ := PublicGame.existence (Fin n) Z B r q hq
  exact ⟨g,(same_target r q g).mp hg⟩

theorem quitting [Nonempty I] (r R : (I → Bool) → I → ℝ) :
    ∃ g, Payoff (A:=fun _ : I => Bool) (PublicGame.Quitting.reward r R)
      PublicGame.Quitting.q g := by
  obtain ⟨g,hg⟩ := PublicGame.Quitting.uniform r R
  exact ⟨g,(same_target _ _ _).mp hg⟩

end Dated

#print Dated.Rule
#print Dated.Legal
#print Dated.states
#print Dated.chance
#print Dated.gamma
#print Dated.Payoff
#check Dated.bijective
#check Dated.same_mass
#check Dated.same_average
#check Dated.same_deviation
#check Dated.same_target
#check Dated.general
#check Dated.quitting
#print axioms Dated.same_target
#print axioms Dated.general
#print axioms Dated.quitting
