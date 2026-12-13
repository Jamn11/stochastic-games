import GameTheory.Local.Substitute

/-! Conditional departure laws, including exact identities under a
minimal simultaneous substitution. -/
noncomputable section
open Set Function Filter Topology Finset
open scoped Classical
namespace SG
variable {I S : Type} [Fintype S] {p q : Law S} {D : Set S} {h : ℝ}

namespace Law
def rate (p : Law S) (D : Set S) := p.avg (fun t => if t ∉ D then 1 else 0)
def vector (p : Law S) (z : S → I → ℝ) (i : I) := p.avg (fun t => z t i)

theorem rate_unit (p : Law S) (D : Set S) : p.rate D ∈ Icc (0:ℝ) 1 :=
  p.range fun _ => by split <;> simp

theorem rate_pos : 0 < p.rate D ↔ ∃ t, 0 < p.val t ∧ t ∉ D := by
  rw [rate,Law.positive_avg (by intro t; split <;> simp)]
  apply exists_congr
  intro t
  by_cases ht : t ∈ D <;> simp [ht]

def outside (p : Law S) (D : Set S) : Law S :=
  if h : 0 < p.rate D then
    ⟨fun t => (if t ∉ D then p.val t else 0) / p.rate D,
      fun t => div_nonneg (by split; exact p.nn t; exact le_rfl) h.le,by
        simp only [div_eq_mul_inv,← sum_mul]
        have he : (∑ t, if t ∉ D then p.val t else 0) = p.rate D := by
          simp only [rate,avg,mul_ite,mul_one,mul_zero]
        rw [he,mul_inv_cancel₀ h.ne']⟩
  else p

structure Depart (p : Law S) (D : Set S) (h : ℝ) (q : Law S) : Prop where
  pos : 0 < h
  out : ∀ t, 0 < q.val t → t ∉ D
  split : ∀ (f : S → ℝ) c, (∀ t ∈ D, f t = c) → p.avg f = c + h * (q.avg f - c)

theorem depart (hp : 0 < p.rate D) : p.Depart D (p.rate D) (p.outside D) := by
  refine ⟨hp,?_,?_⟩
  · intro t ht hi
    simp [outside,hp,hi] at ht
  intro f c hc
  rw [← sub_eq_iff_eq_add',← p.const c,← Law.sub]
  simp only [Law.const]
  rw [← (p.outside D).const c,← Law.sub]
  simp only [Law.const]
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases ht : t ∈ D
  · simp only [hc t ht,sub_self,mul_zero]
  simp only [outside,dif_pos hp,if_pos ht]
  field_simp

theorem Depart.val (hp : p.Depart D h q) {t : S} (ht : t ∉ D) :
    p.val t = h * q.val t := by
  have he := hp.split (fun u => if u = t then 1 else 0) 0
    (fun u hu => if_neg (fun he : u = t => ht (he ▸ hu)))
  simpa [avg] using he

theorem Depart.rate_eq (hp : p.Depart D h q) : p.rate D = h := by
  have hh : q.rate D = 1 := by
    rw [rate,← q.const 1]
    exact q.cong fun t ht => by simp only [if_pos (hp.out _ ht),Law.const]
  have he := hp.split (fun t => if t ∉ D then 1 else 0) 0
    (fun _ ht => if_neg (not_not.mpr ht))
  change p.rate D = 0 + h * (q.rate D - 0) at he
  simpa only [hh,sub_zero,mul_one,zero_add] using he

theorem Depart.mean (hp : p.Depart D h q) {z : S → I → ℝ} {v : I → ℝ}
    (hz : ∀ t ∈ D, z t = v) :
    p.vector z = v + h • (q.vector z - v) := by
  ext i
  exact hp.split (fun t => z t i) (v i) (fun t ht => congrFun (hz t ht) i)

theorem Depart.pull (hp : p.Depart D h q) {t : S} (ht : t ∉ D) (ha : 0 < p.val t) :
    0 < q.val t := pos_of_mul_pos_right ((hp.val ht) ▸ ha) hp.pos.le

theorem Depart.push (hp : p.Depart D h q) {t : S} (ht : 0 < q.val t) : 0 < p.val t := by
  rw [hp.val (hp.out _ ht)]
  exact mul_pos hp.pos ht

end Law

namespace Game
variable {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  {G : Game S A} {s : S} {x : Profile A} {a : Joint A} {J : Finset I} {r : ℝ}

def leave (G : Game S A) (D : Set S) (s : S) (x : Profile A) := (G.trans s x).rate D

theorem leave_pos : 0 < G.leave D s x ↔ ¬ G.Stays D s x := by
  rw [leave,Law.rate_pos,G.stays_iff]; push_neg; rfl

theorem leave_zero : G.leave D s x = 0 ↔ G.Stays D s x := by
  rw [← not_iff_not,← leave_pos]
  exact ne_iff_lt_or_gt.trans (or_iff_right (G.trans s x |>.rate_unit D).1.not_lt)

theorem Stays.avg (h : G.Stays D s x) {f : S → ℝ} {c : ℝ} (hz : ∀ t ∈ D, f t = c) :
    (G.trans s x).avg f = c :=
  (Law.cong _ (g := fun _ => c) (fun t ht => hz t (h.support ht))).trans (Law.const _ _)

structure Exit (G : Game S A) (D : Set S) (s : S) (x : Profile A) (J : Finset I)
    (a : Joint A) : Prop where
  nonempty : J.Nonempty
  leaves : ¬ G.Stays D s (replaceAt x a J)
  minimal : ∀ K, K ⊂ J → G.Stays D s (replaceAt x a K)

theorem Exit.stays (e : G.Exit D s x J a) : G.Stays D s x := by
  simpa only [replace_empty] using e.minimal ∅ (empty_ssubset.mpr e.nonempty)

theorem Exit.pulse (e : G.Exit D s x J a)
    (hp : (G.trans s (replaceAt x a J)).Depart D h q) (hr : r ∈ Ioc (0:ℝ) 1) :
    (G.trans s (SG.pulse x a J r)).Depart D (r^J.card * h) q := by
  refine ⟨mul_pos (pow_pos hr.1 _) hp.pos,hp.out,?_⟩
  intro f c hf
  rw [trans_avg,pulse_avg x a J (Ioc_subset_Icc_self hr) _ c]
  · rw [← trans_avg,hp.split f c hf]
    ring
  intro K hk
  rw [← trans_avg]
  exact (e.minimal K hk).avg hf

theorem Exit.departs (e : G.Exit D s x J a) :
    (G.trans s (replaceAt x a J)).Depart D (G.leave D s (replaceAt x a J))
      ((G.trans s (replaceAt x a J)).outside D) := Law.depart (leave_pos.mpr e.leaves)

theorem Exit.tends (e : G.Exit D s x J a) (hhp : 0 < h) :
    Tendsto (fun r : ℝ => r^J.card*h) (𝓝[>] 0) (𝓝[>] 0) := by
  have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [zero_pow (card_pos.mpr e.nonempty).ne',zero_mul] using
      (hh.pow J.card).mul_const h
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_pos (pow_pos (show 0 < r from hr) _) hhp

end Game
end SG
