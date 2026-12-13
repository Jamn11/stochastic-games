import GameTheory.Occupation.Adaptive

/-! Averaging discounted advantages using the restart identity.
The error is explicit and uniform across all profiles. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] (G : Game S A) {B T : Set S} {s : S} {v : I → ℝ}
  {x : S → Profile A} {η t l α : ℝ} {C : Smoothing I η} {p : Law S} {i : I}

def extra (T : Set S) (η : ℝ) (v : I → ℝ) (s : S) (y : Profile A) (i : I) :=
  if G.Floor η s v i then η/8 * G.leave Tᶜ s y else 0

def net (T : Set S) (η : ℝ) (v : I → ℝ) (s : S) (y : Profile A) (i : I) :=
  G.V s y i + G.extra T η v s y i

theorem multi_net (T : Set S) (η : ℝ) (v : I → ℝ) (s : S) (i : I) :
    Multi (fun y => G.net T η v s y i) := by
  apply (G.multi_V s i).add
  by_cases h : G.Floor η s v i
  · simp only [extra,if_pos h]; exact (G.multi_leave _ _).mul _
  simp only [extra,if_neg h]
  exact Multi.const _

theorem adv_avg (i : I) (α : ℝ) (x : S → Profile A) (p : Law S) :
    p.avg (fun s => G.adv i α s (x s)) = α * G.income x p i +
      (1-α)*(p.chain (G.matrix x)).avg (G.value i α) - p.avg (G.value i α) := by
  simp only [adv_eq,Law.sub,Law.add,Law.mul,Law.chain_avg,matrix,income,reward]

theorem avg_V (i : I) (x : S → Profile A) (p : Law S) :
    p.avg (fun s => G.V s (x s) i) = (p.chain (G.matrix x)).avg (fun t => G.level t i) -
      p.avg (fun t => G.level t i) := by
  simp only [V,Pi.sub_apply,Law.sub,Law.chain_avg,matrix,earn]

variable {G}
theorem ClassSet.V_zero (h : G.ClassSet T B) (hs : s ∈ B) {y : Profile A}
    (hy : G.Stays B s y) : G.V s y = 0 :=
  sub_eq_zero.mpr (hy.earn (fun t ht => h.equal t ht s hs))

theorem ClassSet.net_zero (h : G.ClassSet T B) (hs : s ∈ B) {y : Profile A}
    (hy : G.Stays B s y) : G.net T η v s y i = 0 := by
  simp [net,h.V_zero hs hy,extra,leave_zero.mpr (hy.mono h.live)]

theorem Bottom.net_level [∀ i, Nonempty (A i)] (h : G.Bottom T C v t) (H : G.Obstruction T η) (hg : G.Generic T C)
    (hs : s ∉ T) (y : Profile A) (hf : G.Floor η s v i) :
    G.change Tᶜ s v (G.constant T v) y i = G.net T η v s y i := by
  let p := G.trans s y
  let r := fun t => if t ∉ Tᶜ then (1:ℝ) else 0
  have he (u) : fill Tᶜ v (G.constant T v) u i - v i =
      G.level u i - G.level s i + η/8 * r u := by
    by_cases hu : u ∉ T
    · rw [fill_in (show u ∈ Tᶜ from hu),h.floor H hg hs hu hf]
      simp [r,hu]
    rw [fill_out (show u ∉ Tᶜ from hu),h.prices.final u (not_not.mp hu)]
    simp only [r,if_pos (show u ∉ Tᶜ from hu),mul_one]
    rw [hf]
    ring
  have hp := congrArg p.avg (funext he)
  rw [Law.sub,Law.const,Law.add,Law.sub,Law.const,Law.mul] at hp
  rw [net,extra,if_pos hf]
  have er : p.rate Tᶜ = p.avg r := by
    apply p.cong
    intro u _
    by_cases he : u ∉ Tᶜ <;> simp only [r,he,if_true,if_false]
  rw [← er] at hp
  exact hp

variable [∀ i, Nonempty (A i)]

theorem ClassSet.V_abs (h : G.ClassSet T B) (hb : G.Normal) (hs : s ∈ B)
    (y : Profile A) (i : I) : |G.V s y i| ≤ G.leave B s y := by
  let p := G.trans s y
  have hf (t) : |G.level t i - G.level s i| ≤ (if t ∉ B then 1 else 0) := by
    by_cases ht : t ∈ B
    · simp [h.equal _ ht _ hs,ht]
    rw [if_pos ht]
    have ha := level_within hb t i
    have hc := level_within hb s i
    exact abs_sub_le_iff.mpr ⟨by linarith [ha.2,hc.1],by linarith [ha.1,hc.2]⟩
  change |p.avg (fun t => G.level t i) - G.level s i| ≤ p.rate B
  rw [← p.const (G.level s i),← Law.sub,abs_le,Law.rate]
  constructor
  · rw [← neg_one_mul,← p.mul (-1)]
    exact p.mono fun t => by rw [neg_one_mul]; exact (abs_le.mp (hf t)).1
  exact p.mono fun t => (abs_le.mp (hf t)).2

theorem ClassSet.avg_V_bound (h : G.ClassSet T B) (hb : G.Normal) (hp : p.On B)
    (x : S → Profile A) (i : I) :
    |p.avg (fun s => G.V s (x s) i)| ≤ G.outflow B x p := by
  rw [outflow_avg,abs_le]
  constructor
  · rw [← neg_one_mul,← p.mul (-1)]
    exact p.mono_pos fun s hs => by rw [neg_one_mul]; exact (abs_le.mp (h.V_abs hb (hp s hs) _ i)).1
  exact p.mono_pos fun s hs => (abs_le.mp (h.V_abs hb (hp s hs) _ i)).2

theorem ClassSet.adv_balance (h : G.ClassSet T B) (hb : G.Normal)
    (ht : G.Tuning t l) (ha : α ∈ Ioc (0:ℝ) l) (hs : s ∈ B)
    (hp : p.Restarts (G.matrix x) B (Law.uniformOn B h.nonempty) l) (i : I) :
    p.avg (fun s => G.adv i α s (x s)) ≤ p.avg (fun s => G.V s (x s) i) +
      α * (G.income x p i - G.level s i) + (l + G.outflow B x p) * (3*t^8 + l) := by
  let q := p.chain (G.matrix x)
  let m := fun t => G.level t i
  let d := fun s => G.value i α s - m s
  have hh := ht.levels α ha i
  have he : |q.avg d - p.avg d| ≤ (l + G.outflow B x p)*(2*t^8) :=
    hp.drift ht.unit.1.le hh
  have hd : |q.avg d| ≤ t^8 := q.abs_le fun s _ => hh s
  have hon := hp.on (Law.uniform_on _ _)
  have hm : p.avg m = G.level s i := hon.avg (fun u hu => congrFun (h.equal _ hu _ hs) _)
  have hv : |q.avg m - p.avg m| ≤ G.outflow B x p := by
    simpa only [avg_V] using h.avg_V_bound hb hon x i
  have eq (r : Law S) : r.avg (G.value i α) = r.avg d + r.avg m := by
    unfold d; rw [Law.sub,sub_add_cancel]
  have hl : α * (t^8 + G.outflow B x p) ≤ l * (t^8 + G.outflow B x p) :=
    mul_le_mul_of_nonneg_right ha.2 (add_nonneg (by positivity) (G.outflow_unit B x p).1)
  rw [adv_avg,avg_V,eq,eq]
  change α * G.income x p i + (1-α)*(q.avg d + q.avg m) - (p.avg d + p.avg m) ≤
    q.avg m - p.avg m + _ + _
  have hu : -(t^8 + G.outflow B x p) ≤ q.avg d + q.avg m - p.avg m := by
    linarith [(abs_le.mp hd).1,(abs_le.mp hv).1]
  rw [← hm]
  linarith [(abs_le.mp he).2,mul_le_mul_of_nonneg_left hu ha.1.le,
    mul_nonneg (G.outflow_unit B x p).1 (pow_nonneg ht.pos.le 8),sq_nonneg l]

end SG.Game
