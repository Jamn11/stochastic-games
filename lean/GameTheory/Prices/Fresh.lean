import GameTheory.Prices.Joint

/-! Local invariants for a label up to the first meeting. The last
field records exactly the weak inequalities that can be exposed by
changing a high player's staying action. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D E : Set S} {s : S} {i j : I} {b : A i} {c : A j}
  {η : ℝ} {C : Smoothing I η} {x : Profile A} {p : I → ℝ}
  {K U : Set (I → ℝ)} {Z : Quotes S I}

def Solo (G : Game S A) (D : Set S) (η : ℝ) (s : S) (K : Set (I → ℝ)) (x : Profile A) :=
  ∀ i, G.Touched η s K i → G.Alone D s x i

structure Fresh (G : Game S A) (D : Set S) (η : ℝ) (s : S) (K : Set (I → ℝ))
    (Z : Quotes S I) (x : Profile A) : Prop where
  eligible : ∀ i, G.Touched η s K i → G.Eligible D s x i
  joint : G.Solo D η s K x → G.NoJoint D s x
  pair : G.Solo D η s K x → ∀ i, G.Touched η s K i →
    ∀ p, G.Floor η s p i → ∀ b, G.change D s p (Z i) (force x i b) i = 0 →
    ∀ j, ¬G.Touched η s K j → ∀ c, G.Stays D s (force x j c) →
      G.change D s p (Z i) (force (force x j c) i b) i ≤ 0

structure Trims (G : Game S A) (D E : Set S) (η : ℝ) (s : S)
    (K U : Set (I → ℝ)) (x : Profile A) : Prop where
  sub : E ⊆ D
  mono : ∀ i, G.Touched η s K i → G.Touched η s U i
  keep : ∀ i, G.Touched η s K i ∨ ¬ G.Touched η s U i →
    ∀ b, G.Stays D s (force x i b) → G.Stays E s (force x i b)
  eligible : ∀ i, G.Touched η s U i → G.Eligible D s x i → G.Eligible E s x i
  joint : G.Solo E η s U x → G.NoJoint D s x → G.NoJoint E s x

theorem Trims.solo (h : G.Trims D E η s K U x) (ha : G.Solo E η s U x) :
    G.Solo D η s K x :=
  fun i hi b hb => ha i (h.mono i hi) b (h.keep i (Or.inl hi) b hb)

theorem Preserves.trims (h : G.Preserves D E s x) (he : E ⊆ D) (hx : G.Stays D s x)
    (K : Set (I → ℝ)) (η : ℝ) : G.Trims D E η s K K x :=
  ⟨he,fun _ => id,fun _ _ _ hh => h.unilateral hx hh,
    fun _ _ hi => ⟨hi.1,fun b hb => hi.2 b (fun hf => hb (h.unilateral hx hf))⟩,
    fun _ hn => h.noJoint he hn⟩

theorem Highest.trims (h : G.Highest D E i) (hs : s ∈ E) (hg : G.Normal)
    (hi : G.Touched η s U i) (hn : ¬G.Touched η s K i) (hh : ∀ j, G.Touched η s K j →
      G.Touched η s U j) (ha : G.Guard s x i) (he : G.Eligible D s x i)
    [∀ i, Nonempty (A i)] : G.Trims D E η s K U x := by
  refine ⟨h.1,hh,?_,?_,fun hu hj => h.noJoint hs hg hj (hu i hi) (he.highest h hs)⟩
  · intro j hj b hb
    exact ha.keep h hs (fun e => by subst j; exact hj.elim hn (fun h => h hi)) hb
  intro j _ hj
  by_cases h' : j = i
  · subst j; exact he.highest h hs
  exact ⟨hj.1,fun b hb => hj.2 b (fun hf => hb (ha.keep h hs h' hf))⟩

theorem Fresh.same (h : G.Fresh D η s K Z x)
    (hh : ∀ i, G.Touched η s K i ↔ G.Touched η s U i) : G.Fresh D η s U Z x := by
  have he : G.Touched η s K = G.Touched η s U := funext fun i => propext (hh i)
  have ha : G.Solo D η s K x = G.Solo D η s U x := by unfold Solo; rw [he]
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [he] at h₁
  rw [ha] at h₂
  rw [he,ha] at h₃
  exact ⟨h₁,h₂,h₃⟩

variable [∀ i, Nonempty (A i)]
theorem Pit.fresh {z : S → I → ℝ} (h : G.Pit T C D s p z)
    (hx : G.Deter D s p z x) : G.Fresh D η s {p} (fun _ => z) x := by
  have hh (i) (hi : G.Touched η s {p} i) : G.Floor η s p i := by
    obtain ⟨q,hq,he⟩ := hi
    exact (mem_singleton_iff.mp hq) ▸ he
  have hf (i) (hi : G.Floor η s p i) := hi.eligible h.box h.margin hx.feasible
  have hj (ha : G.Solo D η s {p} x) : G.NoJoint D s x := by
    intro J a e
    by_contra! hn
    obtain ⟨i,hi,he⟩ := h.toSite.exposes h.critical (h.cap hx.feasible) e (e.matches hn) hf
    exact he (ha i ⟨p,mem_singleton p,hi⟩)
  refine ⟨fun i hi => hf i (hh i hi),hj,?_⟩
  intro ha i hi q hq b hb j hj' c hc
  have he : G.Stays D s (force x i b) := by
    by_contra hn
    exact (hx.strict i b hn).ne ((G.change_same D s z _ ((hh _ hi).trans hq.symm)).trans hb)
  have hh' := (hj ha).pair hx.stays (show i ≠ j from fun e => hj' (e ▸ hi)) he hc
  rw [hh'.zero]; exact le_rfl

end SG.Game
