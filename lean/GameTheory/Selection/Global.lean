import GameTheory.Selection.Choose

/-! Simultaneous selection for a continuous rule choosing each
discount from the allowed interval, possibly using the full profile. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S X V : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I]
  [Fintype S] [∀ i, Nonempty (A i)]

def Embedding.family [TopologicalSpace X] (e : SG.Embedding X V) (S : Type) :
    SG.Embedding (S → X) (S × V) where
  put x j := e.put (x j.1) j.2
  get y s := e.get (fun i => y (s,i))
  forward := continuous_pi fun j => (continuous_apply j.2).comp
    (e.forward.comp (continuous_apply j.1))
  back := continuous_pi fun s => e.back.comp (continuous_pi fun i => continuous_apply (s,i))
  inverse := fun x => funext fun s => e.inverse (x s)
  bounds := fun x i => e.bounds (x i.1) i.2

theorem family_fixed {f : (S → Profile A) → S → Profile A} (hf : Continuous f) :
    ∃ x, f x = x := by
  let e := (playerChart A).family S
  obtain ⟨x,hx,_⟩ := e.index_exists (A:=fun _ => True) hf
    (by rw [e.index_full hf (fun _ => point (Classical.arbitrary (Joint A)))]; exact one_ne_zero)
  exact ⟨x,hx⟩

namespace Game
variable [DecidableEq I] {G : Game S A} {T : Set S} {v : I → ℝ} {η w : ℝ}
  {C : Smoothing I η} {a : ℝ → (S → Profile A) → S → I → ℝ}

def Coupled (G : Game S A) (a : ℝ → (S → Profile A) → S → I → ℝ) :=
  ∀ᶠ t in vanish, (∀ s i, Continuous (fun x => a t x s i)) ∧ ∀ x s, G.Parameters t (a t x s)

theorem Bottom.choose (h : G.Bottom T C v w) (H : G.Obstruction T η) (ha : G.Coupled a) :
    ∃ (x : S → Profile A) (u : ℝ → S → Profile A), ∀ s ∉ T,
      G.Candidate T C Tᶜ s v (G.constant T v) vanish id
        (fun t => a t (u t) s) (fun t => u t s) (x s) := by
  let z := G.constant T v
  let f := fun (t : ℝ) (x : S → Profile A) (s : S) =>
    G.chooseMap Tᶜ s v z η t (a t x s) (x s)
  have he : ∀ᶠ t in vanish, ∃ y, f t y = y := by
    filter_upwards [ha] with t ht
    apply family_fixed
    apply continuous_pi
    intro s
    exact choose_continuous (t:=t) (a:=fun x => a t x s) H.bounded.normal _ _ _ _ _
      (continuous_apply s) (ht.1 s) (fun y => (ht.2 y s).unit)
  letI : Nonempty (S → Profile A) := ⟨fun _ => point (Classical.arbitrary (Joint A))⟩
  obtain ⟨u,hu⟩ := select_eventually he
  obtain ⟨x,hx⟩ := vanish_limit u
  refine ⟨x,u,fun s hs => ?_⟩
  have ht : G.Approach vanish id (fun t => a t (u t) s) :=
    ⟨vanish_tends,ha.mono fun _ hh => hh.2 _ _⟩
  have hh : ∀ᶠ t in vanish, G.Chooses Tᶜ s v z η t (a t (u t) s) (u t s) :=
    hu.mono fun _ h' => G.chooses_fixed.mp (congrFun h' s)
  have hc := tendsto_pi_nhds.mp hx s
  have hn := ht.nash hc hh
  have hz : fill Tᶜ v z = z := by
    funext t
    by_cases hh : t ∈ T
    · rw [fill_out (show t ∉ Tᶜ from fun he => he hh)]
    rw [fill_in (show t ∈ Tᶜ from hh)]
    exact (if_neg hh).symm
  rw [hz] at hn
  exact ⟨h.pit H hs,ht,hh,hc,(h.nash H hs hn).1⟩

end Game
end SG
