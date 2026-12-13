import GameTheory.Curvature.Actions

/-! Independence supplies a centered fluctuation invisible to all
one-player tests when two players mix. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {x y : Profile A} {i j : I} {B : Set (Joint A)}

theorem Rectangular.blend (h : Rectangular B) (hx : Fits B x) (hy : Fits B y)
    (t : unitInterval) : Fits B (SG.blend x y t) :=
  h.fits fun _ _ hb => (blend_pos hb).elim hx.option hy.option

theorem Controller.mixed (h : Controller B i) (hr : Rectangular B) :
    ∃ x : Profile A, Fits B x ∧ ¬ (x i).Deterministic := by
  obtain ⟨a,ha,b,hb,hn⟩ := h
  refine ⟨_,hr.blend (fits_point.mpr ha) (fits_point.mpr hb) half,fun hd => hn ?_⟩
  have hh := half_extends (point a) (point b)
  exact hd _ (hh.1 i (a i) (by simp [point])) _ (hh.2 i (b i) (by simp [point]))

omit [Fintype I] [DecidableEq I] in
theorem Extends.deterministic (h : Extends y x) (hd : (y i).Deterministic) :
    (x i).Deterministic := fun a ha b hb => hd a (h _ _ ha) b (h _ _ hb)

namespace Game
variable [Fintype S] {G : Game S A} {T D : Set S} {s : S}
  {η : ℝ} {C : Smoothing I η} {v u : I → ℝ}

theorem outcome_product (G : Game S A) (s : S) (x : Profile A) (hij : i ≠ j)
    (f : A i → ℝ) (g : A j → ℝ) :
    (G.outcome s x).avg (fun o => f (o.1 i) * g (o.1 j)) =
      (x i).avg f * (x j).avg g := by
  rw [outcome_avg]
  simp only [Law.const]
  rw [joint_expand x i,← Law.mul_right]
  apply Law.cong
  intro b _
  rw [← update_of_ne hij.symm (Law.dirac b) x,← joint_marginal (update x i (Law.dirac b)) j g,← Law.mul _ (f b)]
  apply Law.cong
  intro a ha
  rw [joint_dirac _ _ _ ha]

variable [∀ i, Nonempty (A i)]
theorem UpperLine.mixed (h : G.UpperLine T C D s u v)
    (hx : G.Stays D s x) (ht : G.Cap s η u x)
    (hi : ¬ (x i).Deterministic) (hj : ¬ (x j).Deterministic) : i = j := by
  by_contra hij
  apply hi
  apply Law.deterministic_of_center
  intro f hf b hb
  by_contra hfb
  apply hj
  apply Law.deterministic_of_center
  intro g hg c hc
  let Z := fun o : Joint A × S => f (o.1 i) * g (o.1 j)
  have hz : (G.outcome s x).avg Z = 0 := by
    rw [G.outcome_product s x hij f g,hf,zero_mul]
  have hn : G.Neutral s x Z v := by
    intro k d _
    unfold Z
    rw [G.outcome_product _ _ hij f g]
    by_cases he : i = k
    · subst k; rw [force,update_of_ne (Ne.symm hij),hg,mul_zero,zero_mul]
    rw [force,update_of_ne he,hf,zero_mul,zero_mul]
  obtain ⟨a,ha,he⟩ := supported_action hb
  have ha' := joint_force_pos ha j c
  have hh : 0 < (joint x).val (update a j c) :=
    joint_pos_of_supported (u:=Law.dirac c) (i:=j) ha' (by simpa using hc)
  obtain ⟨t,ht'⟩ := (G.q s (update a j c)).exists_pos
  have hl : G.Legal D G.level u (η/2) s x := ⟨hx,ht.test h.obs.pos.le⟩
  have eq := hl.neutral h.obs h.live h.mem h.box h.agree h.nz h.line hz hn
    (update a j c,t) (G.outcome_pos.mpr ⟨hh,ht'⟩)
  simp only [Z,update_self,update_of_ne hij,he] at eq
  exact (mul_eq_zero.mp eq).resolve_left hfb

theorem UpperLine.thin (h : G.UpperLine T C D s u v)
    (hc : G.Cell D s B) (hr : Rectangular B)
    (ht : ∀ x, Fits B x → G.Cap s η u x) : Thin B := by
  intro i j hi hj
  obtain ⟨x,hx,hi⟩ := hi.mixed hr
  obtain ⟨y,hy,hj⟩ := hj.mixed hr
  have hz := hr.blend hx hy half
  have hh := half_extends x y
  exact h.mixed (hc.stays hz) (ht _ hz) (fun hd => hi (hh.1.deterministic hd))
    (fun hd => hj (hh.2.deterministic hd))

end Game
end SG
