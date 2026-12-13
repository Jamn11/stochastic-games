import GameTheory.Local.Classes
import GameTheory.Local.Direction

/-! A marked transition replaces the local game by a fixed law on
departures. The law itself is obtained from a unilateral substitution. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} [Fintype S] {p q : Law S} {D B T : Set S}
  {h : ℝ} {z : S → I → ℝ} {v : I → ℝ}

def fill (D : Set S) (v : I → ℝ) (z : S → I → ℝ) (t : S) :=
  if t ∈ D then v else z t

omit [Fintype S] in
theorem fill_in {t : S} (ht : t ∈ D) : fill D v z t = v := if_pos ht
omit [Fintype S] in
theorem fill_out {t : S} (ht : t ∉ D) : fill D v z t = z t := if_neg ht

theorem Law.vector_fill (hq : ∀ t, 0 < q.val t → t ∉ D) (v : I → ℝ) (z : S → I → ℝ) :
    q.vector (fill D v z) = q.vector z :=
  funext fun _ => q.cong (fun t ht => congrFun (fill_out (hq t ht)) _)

theorem Law.Depart.earn (hp : p.Depart D h q) (v : I → ℝ) (z : S → I → ℝ) :
    p.vector (fill D v z) = v + h • (q.vector z - v) := by
  rw [hp.mean (v := v) (fun _ ht => fill_in ht),vector_fill hp.out]

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {G : Game S A} {s t : S} {x : Profile A} {a : Joint A}
  {η w : ℝ} {C : Smoothing I η}

def Mark (G : Game S A) (T B : Set S) (q : Law S) :=
  G.ClassSet T B ∧ ∃ s ∈ B, ∃ x : Profile A, G.Legal B G.level (G.level s) 0 s x ∧
    ∃ (i : I) (b : A i) (h : ℝ), (G.trans s (force x i b)).Depart B h q ∧
      ∀ j, G.level s j ≤ q.vector G.level j

theorem Mark.out (m : G.Mark T B q) : ∀ t, 0 < q.val t → t ∉ B := by
  obtain ⟨_,_,_,_,_,_,_,_,hp,_⟩ := m
  exact hp.out

theorem Mark.floor (m : G.Mark T B q) (hs : s ∈ B) (i : I) : G.level s i ≤ q.vector G.level i := by
  obtain ⟨hc,t,ht,_,_,_,_,_,_,hm⟩ := m
  rw [hc.equal _ hs _ ht]
  exact hm i

theorem Prices.fill (hz : G.Prices T η z) (hd : D ⊆ Tᶜ) (hv : G.InAll D η v) :
    G.Prices T η (SG.fill D v z) := by
  constructor
  · intro t ht
    rw [fill_out (show t ∉ D from fun h => hd h ht),hz.final t ht]
  intro t ht
  by_cases he : t ∈ D
  · rw [fill_in he]; exact hv t he
  rw [fill_out he]; exact hz.live _ ht

theorem unilateral {i : I} {b : A i} (hs : G.Stays D s x)
    (hp : (G.trans s (force x i b)).Depart D h q)
    (a : Joint A) (ha : a i = b) : G.Exit D s x {i} a := by
  refine ⟨singleton_nonempty i,?_,?_⟩
  · rw [replace_single,ha,← leave_pos,leave,hp.rate_eq]
    exact hp.pos
  intro K hk
  have he := Finset.ssubset_singleton_iff.mp hk
  rw [he,replace_empty]
  exact hs

theorem Mark.output (m : G.Mark T B q) (H : G.Obstruction T η)
    [∀ i, Nonempty (A i)] (hz : G.Prices T η z) (hs : s ∈ B) :
    q.vector z ∈ G.innerBox s η := by
  constructor
  · intro i
    have hh : q.vector G.level i ≤ q.vector z i + η/8 := by
      unfold Law.vector
      rw [← q.const (η/8),← Law.add]
      exact q.mono fun t => hz.floor H.pos.le t i
    exact sub_le_iff_le_add.mpr ((m.floor hs i).trans hh)
  exact fun i => q.upper fun t => hz.upper H t i

variable [∀ i, Nonempty (A i)]

theorem Mark.raw (m : G.Mark T B q) (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∈ B) (he : q.vector z = v)
    (hz : ∀ t i, z t i ∈ Icc (0:ℝ) 1)
    (hf : ∀ t ∈ T, z t = G.level t) (hc : ∀ t ∉ T, G.Room t η (z t))
    (hv : ∀ t ∈ B, ∀ᶠ u in 𝓝 v, G.Room t η u)
    (ht : ∀ i, G.level s i ≤ v i + η/2)
    (hw : ∀ t ∈ B, G.W T C t v = G.W T C s v) :
    G.Transfer T C s v q id z := by
  obtain ⟨hB,u,hu,x,hx,i,b,h,hp,_⟩ := m
  let a : Joint A := update (Classical.arbitrary (Joint A)) i b
  have ha : a i = b := update_self _ _ _
  have e := unilateral hx.1 hp a ha
  have hp' : (G.trans u (replaceAt x a {i})).Depart B h q := by
    rw [replace_single,ha]; exact hp
  have hy : q.vector (fill B v z) = v := (q.vector_fill hp.out _ _).trans he
  have hm : G.Matches u x {i} a (fill B v z) v := by
    intro j hj
    rw [Finset.mem_singleton.mp hj,ha,compare]
    change (G.trans u (force x i b)).vector (fill B v z) i = v i
    rw [hp.earn,he,sub_self,smul_zero,add_zero]
  have hh : G.Test G.level u x v (η/2) := (hx.weaken (w := v) (d := η/2)
    (fun j => by rw [add_zero,hB.equal _ hu _ hs]; exact ht j)).2
  have h₁ (t) (j) : fill B v z t j ∈ Icc (0:ℝ) 1 := by
    by_cases h' : t ∈ B
    · rw [fill_in h',← he]; exact q.range fun t => hz t j
    rw [fill_out h']; exact hz t j
  have h₂ (t) (htt : t ∈ T) : fill B v z t = G.level t := by
    rw [fill_out (show t ∉ B from fun h' => hB.live h' htt),hf _ htt]
  have h₃ (t) (htt : t ∉ T) : G.Room t η (fill B v z t) := by
    by_cases h' : t ∈ B
    · rw [fill_in h']; exact (hv t h').self_of_nhds
    rw [fill_out h']; exact hc _ htt
  have hh' := (e.direction hp' H C hB.live hu (fun _ h' => fill_in h') h₁ h₂ h₃
    (hv u hu) hh hm (fun t h' => (hw t h').trans (hw u hu).symm)).transfer hy
  unfold Transfer at *
  rw [← hw u hu]
  apply hh'.trans_eq
  apply Law.cong
  intro t ht'
  simp only [fill_out (hp.out t ht')]

theorem Mark.transfer (m : G.Mark T B q) (H : G.Obstruction T η) (C : Smoothing I η)
    (hs : s ∈ B) (hz : G.Prices T η z) :
    G.Transfer T C s (q.vector z) q id z := by
  have hb := m.1
  have hy := m.output H hz hs
  refine m.raw H C hs rfl ?_ hz.final (fun t ht => inner_room (hz.live _ ht) H.pos.le)
    ?_ ?_ (fun t ht => (hb.agrees H C hs hy _ ht _ hs).eq_of_nhds)
  · intro t
    by_cases ht : t ∈ T
    · rw [hz.final t ht]; exact level_within H.bounded.normal _
    exact (H.core_inside (hz.live t ht)).2
  · intro t ht
    filter_upwards [Metric.ball_mem_nhds _ (by linarith [H.pos] : 0 < η/4)] with u hu
    exact ⟨_,hb.in_all hs hy t ht,(Metric.mem_ball.mp hu).le⟩
  intro i
  linarith [Obstruction.inner_floor hy i,H.pos]

theorem Mark.live (m : G.Mark T B q) (H : G.Obstruction T η)
    (bottom : G.Bottom T C v w) {t : S} (ht : 0 < q.val t) : t ∉ T := by
  obtain ⟨s,hs⟩ := m.1.nonempty
  have hh := m.transfer H C hs bottom.prices
  exact (hh.rigid H.pos bottom.lower (fun a _ ha => by
    simp only [id_eq] at ha ⊢
    rw [constant,if_neg ha,bottom.value a ha])
    (bottom.least s (m.1.live hs) _ (m.output H bottom.prices hs)) ht).1

end Game
end SG
