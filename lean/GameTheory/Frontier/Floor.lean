import GameTheory.Levels.Grow

/-! First contact with a floor. Since the open component is shared,
one can test a coordinate in a box attaining its maximal floor. -/
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace SG
variable {I : Type} [Fintype I] [DecidableEq I] {x v l u : I → ℝ} {a : ℝ}
  {U : Set (I → ℝ)} {f : (I → ℝ) → ℝ} {i : I}

theorem Well.descend_axis (h : Well (Icc l u) f a U) (hf : ContDiff ℝ 2 f)
    (hx : x ∈ closure U) (hi : x i = l i) (hg : 0 < grad f x i) :
    ∃ y ∈ U, y i = l i := by
  let R := fun y : I → ℝ => y i - l i
  let v := -axis i
  have hv : fderiv ℝ f x v < 0 := by rw [show v = -axis i from rfl,map_neg]; exact neg_neg_of_pos hg
  have he : Continuous (fun z : ℝ × (I → ℝ) => z.2 + z.1 • v) := by fun_prop
  have hh : ∀ᶠ z : ℝ × (I → ℝ) in 𝓝 (0,x), fderiv ℝ f (z.2+z.1 • v) v < 0 :=
    ((directional hf v).continuous.comp he).continuousAt.eventually
      (gt_mem_nhds (by simpa only [comp_apply,zero_smul,add_zero] using hv))
  have ht : Tendsto (fun y => (R y,y)) (𝓝 x) (𝓝 (0,x)) := by
    have hc : Continuous (fun y => (R y,y)) := by unfold R; fun_prop
    simpa only [ContinuousAt,R,hi,sub_self] using hc.continuousAt (x:=x)
  obtain ⟨y,hy,hd⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (ht.eventually (small_interval (P:=fun r y => fderiv ℝ f (y+r • v) v < 0) hh))).exists
  have hb := h.sub hy
  have hr : 0 ≤ R y := sub_nonneg.mpr (hb.1.1 i)
  have hs (t) (ht : t ∈ Icc 0 (R y)) : y+t • v ∈ sublevel (Icc l u) f a := by
    refine ⟨?_,?_⟩
    · constructor
      · intro j
        by_cases hj : j = i
        · subst j
          have hl : t ≤ y i - l i := ht.2
          simp only [v,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,axis_self,smul_eq_mul]
          linarith
        simpa [v,axis_apply,hj] using hb.1.1 j
      intro j
      by_cases hj : j = i
      · subst j
        simp only [v,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,axis_self,smul_eq_mul]
        linarith [hb.1.2 i,ht.1]
      simpa [v,axis_apply,hj] using hb.1.2 j
    rcases ht.1.eq_or_lt with hz|hz
    · simpa only [← hz,zero_smul,add_zero] using hb.2
    exact (line_fall hf hz (fun r h' => hd r ⟨h'.1,h'.2.trans_le ht.2⟩)).trans hb.2
  refine ⟨y+R y • v,h.contains hy ?_,by simp [R,v]⟩
  refine ⟨Path.ofLine (f:=fun t => y + (t * R y) • v) (by fun_prop) (by simp) (by simp),?_⟩
  exact fun t => hs _ ⟨mul_nonneg t.property.1 hr,mul_le_of_le_one_left hr t.property.2⟩

namespace Game
variable {S : Type} {A : I → Type} [∀ j, Fintype (A j)] [Fintype S]
  {G : Game S A} {T : Set S} {s : S} {η : ℝ} {C : Smoothing I η} {K : Set (I → ℝ)}

def Touched (G : Game S A) (η : ℝ) (s : S) (K : Set (I → ℝ)) (i : I) :=
  ∃ y ∈ K, G.Floor η s y i

structure First (G : Game S A) (T : Set S) (C : Smoothing I η) (s : S) (a : ℝ)
    (U : Set (I → ℝ)) (x : I → ℝ) (i : I) : Prop where
  basin : G.Basin T C s a U
  here : x ∈ closure U
  floor : G.Floor η s x i
  fresh : ¬ G.Touched η s U i

theorem Touched.mono (h : G.Touched η s K i) (hk : K ⊆ U) : G.Touched η s U i :=
  let ⟨y,hy,he⟩ := h
  ⟨y,hk hy,he⟩

theorem First.level (h : G.First T C s a U x i) : G.W T C s x = a :=
  h.basin.boundary h.here (fun hx => h.fresh ⟨_,hx,h.floor⟩)

theorem Floor.below [∀ i, Nonempty (A i)] (h : G.Floor η s x i) (H : G.Obstruction T η) : x i < 7/8 := by
  unfold Floor at h
  linarith [H.pos,(H.bounded.level s i).2]

end Game
end SG
