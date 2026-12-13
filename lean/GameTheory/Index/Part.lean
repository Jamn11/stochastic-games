import GameTheory.Index.Homotopy

/-! A predicate cutting out a relatively open and closed part of a
closed set admits a real-valued weight constant near each point of
that set. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Part (q P : X → Prop) : Prop :=
  ∀ x, q x → ∀ᶠ y in 𝓝 x, q y → (P y ↔ P x)

def tag (p : Prop) : ℝ := if p then 1 else 0

def Codes (q P : X → Prop) (w : X → ℝ) : Prop :=
  ∀ x, q x → ∀ᶠ y in 𝓝 x, w y = tag (P x)

namespace Part
variable {q P Q : X → Prop}

theorem univ (q : X → Prop) : Part q (fun _ => True) :=
  fun _ _ => Eventually.of_forall fun _ _ => Iff.rfl

theorem empty (q : X → Prop) : Part q (fun _ => False) :=
  fun _ _ => Eventually.of_forall fun _ _ => Iff.rfl

theorem neg (h : Part q P) : Part q (fun x => ¬ P x) :=
  fun x hx => (h x hx).mono fun _ he hy => not_congr (he hy)

theorem union (h : Part q P) (h' : Part q Q) : Part q (fun x => P x ∨ Q x) :=
  fun x hx => ((h x hx).and (h' x hx)).mono fun _ he hy => or_congr (he.1 hy) (he.2 hy)

theorem inter (h : Part q P) (h' : Part q Q) : Part q (fun x => P x ∧ Q x) :=
  fun x hx => ((h x hx).and (h' x hx)).mono fun _ he hy => and_congr (he.1 hy) (he.2 hy)

theorem congr (h : Part q P) (hh : ∀ x, q x → (P x ↔ Q x)) : Part q Q :=
  fun x hx => (h x hx).mono fun y he hy => (hh y hy).symm.trans ((he hy).trans (hh x hx))

theorem localize (h : Part q P) (h' : Part (fun x => q x ∧ P x) Q) :
    Part q (fun x => P x ∧ Q x) := by
  intro x hx
  by_cases hp : P x
  · filter_upwards [h x hx,h' x ⟨hx,hp⟩] with y hy hy'
    intro hq
    exact and_congr (hy hq) (hy' ⟨hq,(hy hq).mpr hp⟩)
  filter_upwards [h x hx] with y hy
  intro hq
  simp only [hy hq,hp,false_and]

theorem pull (h : Part q P) {g : Y → X} (hg : Continuous g)
    {r : Y → Prop} (hr : ∀ y, r y → q (g y)) : Part r (fun y => P (g y)) := by
  intro y hy
  exact (hg.continuousAt.eventually (h (g y) (hr y hy))).mono fun _ hh h => hh (hr _ h)

theorem closed (h : Part q P) (hq : IsClosed {x | q x}) : IsClosed {x | q x ∧ P x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases h₁ : q x
  · filter_upwards [h x h₁] with y hy
    exact fun ⟨hq',hp⟩ => hx ⟨h₁,(hy hq').mp hp⟩
  filter_upwards [hq.isOpen_compl.mem_nhds h₁] with y hy
  exact fun h => hy h.1

theorem of_closed (h : IsClosed {x | q x ∧ P x}) (h' : IsClosed {x | q x ∧ ¬ P x}) :
    Part q P := by
  intro x hx
  by_cases hp : P x
  · have hh : x ∈ {x | q x ∧ ¬ P x}ᶜ := fun h => h.2 hp
    filter_upwards [h'.isOpen_compl.mem_nhds hh] with y hy
    intro hq
    exact iff_of_true (by by_contra hn; exact hy ⟨hq,hn⟩) hp
  have hh : x ∈ {x | q x ∧ P x}ᶜ := fun h => hp h.2
  filter_upwards [h.isOpen_compl.mem_nhds hh] with y hy
  intro hq
  exact iff_of_false (fun hn => hy ⟨hq,hn⟩) hp

theorem exists_codes [NormalSpace X] (h : Part q P) (hq : IsClosed {x | q x}) :
    ∃ w : X → ℝ, Codes q P w := by
  obtain ⟨U,V,hu,hv,hs,ht,hd⟩ := normal_separation (h.closed hq) (h.neg.closed hq)
    (disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2)
  refine ⟨fun x => tag (x ∈ U),?_⟩
  intro x hx
  by_cases h' : P x
  · filter_upwards [hu.mem_nhds (hs ⟨hx,h'⟩)] with y hy
    simp [tag,h',hy]
  filter_upwards [hv.mem_nhds (ht ⟨hx,h'⟩)] with y hy
  simp [tag,h',show y ∉ U from fun h => disjoint_left.mp hd h hy]

end Part

def weight (q P : X → Prop) (x : X) : ℝ :=
  if h : ∃ w, Codes q P w then Classical.choose h x else 0

theorem Part.codes [NormalSpace X] {q P : X → Prop} (h : Part q P)
    (hq : IsClosed {x | q x}) : Codes q P (weight q P) := by
  have he := h.exists_codes hq
  unfold weight
  simp only [dif_pos he]
  exact Classical.choose_spec he

end SG
