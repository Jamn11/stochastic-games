import GameTheory.Index.Grid

/-! The cubical conservation law. Summing the zero boundary over
space cancels each spatial contribution with its translate, leaving
the difference between the final and initial counts. -/
noncomputable section
open Set Function Filter
open scoped Classical
namespace SG.Cubical
variable {V : Type}

theorem spatial_cancel (q : Cochain (Option V) (Node V)) (N : List V) (hd : N.Nodup)
    (h : ∀ M : List (Option V), M.Nodup → M ⊆ N.map some →
      Summable (fun x : Grid V => q M (x,false))) :
    HasSum (fun x : Grid V => diff step q (N.map some) (x,false)) 0 := by
  induction N generalizing q with
  | nil => exact hasSum_zero
  | cons i N ih =>
    have hi := List.nodup_cons.mp hd
    have hn : some i ∉ N.map some := by simpa using hi.1
    have hs := h _ (hi.2.map (Option.some_injective _))
      (List.subset_cons_of_subset _ (List.Subset.refl _))
    have ht := (Equiv.addRight (axis i)).hasSum_iff.mpr hs.hasSum
    have hz := ih (fun M => q (some i::M)) hi.2 (by
      intro M hm hM
      apply h
      · exact List.nodup_cons.mpr ⟨fun he => hn (hM he),hm⟩
      · exact List.cons_subset_cons _ hM)
    have hh := (ht.sub hs.hasSum).sub hz
    rw [sub_self,sub_zero] at hh
    exact hh

variable [Fintype V]

def density (a : Node V → V → ℝ) (n : ℕ) (w : Node V → ℝ) (t : Bool) (x : Grid V) :=
  factor w (form step (label a n) (order V)) (space V) (x,t)

def total (a : Node V → V → ℝ) (n : ℕ) (w : Node V → ℝ) (t : Bool) :=
  ∑' x, density a n w t x

theorem density_sum {a : Node V → V → ℝ} (ha : Bounded a)
    (n : ℕ) (w : Node V → ℝ) (t : Bool) :
    HasSum (density a n w t) (total a n w t) :=
  (grid_summable ha w n (nodup_space V) t).hasSum

theorem balance {a : Node V → V → ℝ} (ha : Bounded a) {n : ℕ} {w : Node V → ℝ}
    (h : ∀ x : Grid V, UniformWeight step (label a n) (order V) w (prism V) (x,false)) :
    total a n w false = total a n w true := by
  let q := factor w (form step (label a n) (order V))
  have ht := spatial_cancel (fun M => q (none::M)) (order V) (nodup_order _) (by
    intro M hm hM
    have hn : none ∉ M := fun h => (show none ∉ space V by simp [space]) (hM h)
    exact grid_summable ha w n (List.nodup_cons.mpr ⟨hn,hm⟩) false)
  have hs := ((density_sum ha n w true).sub (density_sum ha n w false)).sub ht
  have hz : HasSum (fun x : Grid V => diff step q (prism V) (x,false)) 0 :=
    hasSum_zero.congr_fun fun x => weighted_closed commute (nodup_prism V) (h x)
  rw [sub_zero] at hs
  exact (sub_eq_zero.mp (hs.unique hz)).symm

theorem total_congr {a b : Node V → V → ℝ} {w u : Node V → ℝ} {t t' : Bool} (n : ℕ)
    (ha : ∀ x, a (x,t) = b (x,t')) (hw : ∀ x, w (x,t) = u (x,t')) :
    total a n w t = total b n u t' := by
  apply tsum_congr
  intro x
  let swap := fun y : Node V => (y.1,t')
  have hh (M : List (Option V)) (hm : none ∉ M) (hd : M.Nodup) (y : Node V)
      (hy : y.2 = t) (N : List V) :
      form step (label a n) N M y = form step (label b n) N M (swap y) := by
    induction N generalizing M y with
    | nil => rfl
    | cons i N ih =>
      suffices ∀ (L : List (Option V)) (k : List (Option V) → List (Option V)),
          none ∉ L → L.Nodup → (∀ P, P.Nodup → P ⊆ L → none ∉ k P ∧ (k P).Nodup) →
          diff step (fun P => factor (label a n i) (form step (label a n) N) (k P)) L y =
          diff step (fun P => factor (label b n i) (form step (label b n) N) (k P)) L (swap y) by
        exact this M id hm hd fun P hp hP => ⟨fun hn => hm (hP hn),hp⟩
      intro L
      induction L with
      | nil => intros; rfl
      | cons j L ihL =>
        intro k hn hl hk
        have hh := List.nodup_cons.mp hl
        have hne : none ∉ L := fun h => hn (List.mem_cons_of_mem _ h)
        have hq := hk L hh.2 (List.subset_cons_of_subset _ (List.Subset.refl _))
        have hE (m : Node V) (h : m.2 = t) :
            factor (label a n i) (form step (label a n) N) (k L) m =
            factor (label b n i) (form step (label b n) N) (k L) (swap m) := by
          rcases m with ⟨z,r⟩
          change r = t at h
          subst r
          rw [factor,factor,ih _ hq.1 hq.2 _ rfl]
          simp only [label,swap,ha]
        cases j with
        | none => exact (hn List.mem_cons_self).elim
        | some j =>
          have ht := ihL (fun P => k (some j::P)) hne hh.2 (by
            intro P hp hP
            exact hk _ (List.nodup_cons.mpr ⟨fun h => hh.1 (hP h),hp⟩) (List.cons_subset_cons _ hP))
          rw [diff,diff,hE y hy,hE (step (some j) y) hy,ht]
          rfl
  rw [density,density,factor,factor,hw]
  exact congrArg _ (hh _ (by simp [space]) (nodup_space V) _ rfl (order V))

end SG.Cubical
