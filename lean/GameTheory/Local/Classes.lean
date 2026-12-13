import GameTheory.Local.Agreement

/-! Maximal classes for communication at a constant vector of
punishment levels. Classes are defined before any profile selection. -/
noncomputable section
open Set Function Filter Topology Relation
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]
  {G : Game S A} {T B D : Set S} {s t u : S}
  {v : I → ℝ} {η e : ℝ}

structure ClassSet (G : Game S A) (T B : Set S) : Prop where
  nonempty : B.Nonempty
  live : B ⊆ Tᶜ
  equal : ∀ s ∈ B, ∀ t ∈ B, G.level s = G.level t
  comm : ∀ s ∈ B, ∀ e, 0 < e → G.Communicates B G.level (G.level s) e

def cluster (G : Game S A) (T : Set S) (s : S) :=
  {t | ∃ B, G.ClassSet T B ∧ s ∈ B ∧ t ∈ B}

theorem ClassSet.single (G : Game S A) (hs : s ∉ T) : G.ClassSet T {s} := by
  refine ⟨singleton_nonempty s,singleton_subset_iff.mpr hs,?_,?_⟩
  · rintro _ rfl _ rfl; rfl
  rintro _ _ _ _ _ rfl _ rfl
  exact .refl

theorem ClassSet.sub (h : G.ClassSet T B) (hs : s ∈ B) : B ⊆ G.cluster T s :=
  fun _ ht => ⟨B,h,hs,ht⟩

theorem self_cluster (G : Game S A) (hs : s ∉ T) : s ∈ G.cluster T s :=
  (ClassSet.single G hs).sub (mem_singleton _) (mem_singleton _)

theorem cluster_level (ht : t ∈ G.cluster T s) : G.level t = G.level s := by
  obtain ⟨_,h,h₁,h₂⟩ := ht
  exact h.equal _ h₂ _ h₁

theorem cluster_live (G : Game S A) (T : Set S) (s : S) : G.cluster T s ⊆ Tᶜ := by
  rintro t ⟨_,h,_,ht⟩
  exact h.live ht

theorem class_path (h : G.ClassSet T B) (hd : B ⊆ D) (hs : s ∈ B) (ht : t ∈ B)
    (he : 0 < e) (hv : G.level s = v) :
    ReflTransGen (G.Arrow D G.level v e) s t := by
  subst v
  apply ReflTransGen.mono _ (h.comm s hs e he s hs t ht)
  rintro u z ⟨hu,x,hx,hz⟩
  exact ⟨hd hu,x,⟨hx.1.mono hd,hx.2⟩,hz⟩

theorem cluster_class (G : Game S A) (hs : s ∉ T) : G.ClassSet T (G.cluster T s) := by
  refine ⟨⟨s,G.self_cluster hs⟩,G.cluster_live _ _,
    fun _ ha _ hb => (cluster_level ha).trans (cluster_level hb).symm,?_⟩
  intro a ha e he u hu t ht
  rw [cluster_level ha]
  obtain ⟨B,hb,hsb,hu⟩ := hu
  obtain ⟨D,hd,hsd,ht⟩ := ht
  exact (class_path hb (hb.sub hsb) hu hsb he (hb.equal _ hu _ hsb)).trans
    (class_path hd (hd.sub hsd) hsd ht he rfl)

theorem cluster_eq (ht : t ∈ G.cluster T s) : G.cluster T t = G.cluster T s := by
  have hs : s ∉ T := by
    obtain ⟨_,h,h',_⟩ := ht
    exact h.live h'
  have hc := G.cluster_class hs
  have hd := hc.sub ht
  exact Subset.antisymm ((G.cluster_class (hc.live ht)).sub (hd (G.self_cluster hs))) hd

theorem ClassSet.same_box (h : G.ClassSet T B) (hs : s ∈ B) (ht : t ∈ B) :
    G.innerBox s η = G.innerBox t η := by rw [innerBox,innerBox,h.equal _ hs _ ht]

theorem ClassSet.in_all (h : G.ClassSet T B) (hs : s ∈ B) (hv : v ∈ G.innerBox s η) :
    G.InAll B η v := fun _ ht => (h.same_box hs ht).symm ▸ hv

theorem ClassSet.agrees [∀ i, Nonempty (A i)] (h : G.ClassSet T B)
    (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∈ B) (hv : v ∈ G.innerBox s η) : G.Agrees T C B v := by
  have hh : G.Communicates B G.level v (η/2) :=
    (h.comm s hs _ (by linarith [H.pos] : 0 < η/8)).weaken fun i =>
      by linarith [Obstruction.inner_floor hv i,H.pos]
  exact hh.agrees H C h.live (h.in_all hs hv)

end SG.Game
