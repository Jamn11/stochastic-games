import GameTheory.Punishment.Eliminate
import GameTheory.Punishment.Discount
import GameTheory.Nash

/-! Encode the discount odds and the individual mixed actions as
nonnegative weights. Multiplying a discounted response equation by a
positive row factor yields a polynomial chain. -/
noncomputable section
open Function Finset Set
open scoped Classical
namespace SG

abbrev Param (S : Type) {I : Type} (A : I → Type) := Option (S × ((j : I) × A j))

def fromOdds (a : ℝ) : ℝ := a/(1+a)

theorem fromOdds_mem {a : ℝ} (ha : 0 < a) : fromOdds a ∈ Ioc (0:ℝ) 1 := by
  unfold fromOdds
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

namespace Raw
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S]

def base (a : ℝ) (x : S → Profile A) : Param S A → ℝ
  | none => a
  | some (s,⟨j,b⟩) => (x s j).val b

def Represents (w : Param S A → ℝ) (x : S → Profile A) : Prop :=
  0 < w none ∧ ∀ s j, ∃ z : ℝ, 0 < z ∧ ∀ b, w (some (s,⟨j,b⟩)) = z * (x s j).val b

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem base_rep {a : ℝ} (ha : 0 < a) (x : S → Profile A) : Represents (base a x) x :=
  ⟨ha,fun _ _ => ⟨1,one_pos,fun _ => (one_mul _).symm⟩⟩

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem base_unit {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (x : S → Profile A) (j : Param S A) :
    base a x j ∈ Icc (0:ℝ) 1 := by
  rcases j with _|⟨s,i,b⟩
  · exact ha
  · exact ⟨(x s i).nn b,(x s i).le_one b⟩

variable {w : Param S A → ℝ} {x : S → Profile A}

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem Represents.nn (h : Represents w x) (j : Param S A) : 0 ≤ w j := by
  rcases j with _|⟨s,i,b⟩
  · exact h.1.le
  · obtain ⟨z,hz,hh⟩ := h.2 s i
    rw [hh]
    exact mul_nonneg hz.le ((x s i).nn _)

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem Represents.along (h : Represents w x) (k : Param S A → ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ y : S → Profile A, Represents (ray w k t) y := by
  let u := fun s i b => ray w k t (some (s,⟨i,b⟩))
  have hn (s i b) : 0 ≤ u s i b := mul_nonneg (h.nn _) (pow_nonneg ht.le _)
  have hp (s i) : 0 < ∑ b, u s i b := by
    obtain ⟨b,hb⟩ := (x s i).exists_pos
    obtain ⟨z,hz,hh⟩ := h.2 s i
    apply sum_pos' (fun a _ => hn s i a)
    refine ⟨b,mem_univ _,?_⟩
    unfold u ray
    rw [hh]
    exact mul_pos (mul_pos hz hb) (pow_pos ht _)
  refine ⟨fun s i => Law.normalize (u s i) (hn s i) (hp s i),
    mul_pos h.1 (pow_pos ht _),fun s i => ⟨_,hp s i,fun b => ?_⟩⟩
  exact (mul_div_cancel₀ _ (hp s i).ne').symm

def exp (i : I) (s : S) (a : Joint A) (j : Param S A) : ℕ :=
  ∑ l, if l = i then 0 else ind (some (s,⟨l,a l⟩)) j

theorem mono_exp (w : Param S A → ℝ) (i : I) (s : S) (a : Joint A) :
    monomial w (exp i s a) = ∏ l ∈ univ.erase i, w (some (s,⟨l,a l⟩)) := by
  let d := fun l j => if l = i then 0 else ind (some (s,⟨l,a l⟩)) (j : Param S A)
  change monomial w (fun j => ∑ l, d l j) = _
  rw [monomial_sum,← mul_prod_erase _ _ (mem_univ i)]
  have hi : monomial w (d i) = 1 := by simp [monomial,d]
  rw [hi,one_mul]
  apply prod_congr rfl
  intro l hl
  simpa only [d,if_neg (mem_erase.mp hl).1] using
    (monomial_ind w (some (s,⟨l,a l⟩)))

theorem Represents.row (h : Represents w x) (i : I) (s : S) (b : A i) :
    ∃ z : ℝ, 0 < z ∧ ∀ a : Joint A,
      (Law.dirac b).val (a i) * monomial w (exp i s a) =
        z * (joint (update (x s) i (Law.dirac b))).val a := by
  choose c hc he using h.2 s
  refine ⟨∏ l ∈ univ.erase i, c l,prod_pos fun l _ => hc l,fun a => ?_⟩
  rw [mono_exp,joint_update_mass]
  simp only [he,prod_mul_distrib]
  ring

variable {G : Game S A}

def system (hb : G.Normal) (i : I) (f : S → A i) : Chain S (Param S A) where
  final s := Bundle.total fun a : Joint A =>
    Bundle.single ((Law.dirac (f s)).val (a i)) ((Law.dirac _).nn _)
      (ind none + exp i s a) (G.r s a i) (hb s a i)
  rate s t := Bundle.total fun a : Joint A =>
    Bundle.single ((Law.dirac (f s)).val (a i) * (G.q s a).val t)
      (mul_nonneg ((Law.dirac _).nn _) ((G.q _ _).nn _)) (exp i s a) 0 ⟨le_rfl,zero_le_one⟩

theorem row_eval (hb : G.Normal) (i : I) (f : S → A i) (s : S) (z : ℝ)
    (law : Law (Joint A)) (h : ∀ a : Joint A, (Law.dirac (f s)).val (a i) *
      monomial w (exp i s a) = z * law.val a) :
    ((system hb i f).final s).mass w = w none * z ∧
    ((system hb i f).final s).paid w = w none * z * law.avg (fun a => G.r s a i) ∧
    ∀ t, ((system hb i f).rate s t).mass w = z * law.avg (fun a => (G.q s a).val t) := by
  have he (a : Joint A) : (Law.dirac (f s)).val (a i) *
      monomial w (ind none + exp i s a) = w none * z * law.val a := by
    rw [monomial_add,monomial_ind,mul_left_comm,h]
    ring
  simp only [system,Bundle.total_mass,Bundle.total_paid,Bundle.single_mass,
    Bundle.single_paid,he,← mul_sum,Law.mass,mul_one]
  refine ⟨trivial,?_,fun t => ?_⟩
  · simp only [Law.avg,mul_sum,mul_assoc]
  · rw [Law.avg,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_right_comm,h,mul_assoc]

theorem system_spec (hb : G.Normal) (hw : Represents w x) (i : I) (f : S → A i)
    (s : S) :
    0 < ((system hb i f).final s).mass w ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v, (system hb i f).residual w v s = C *
        (v s - G.step i (fromOdds (w none)) v s (x s) (f s)) := by
  let p := joint (update (x s) i (Law.dirac (f s)))
  obtain ⟨z,hz,hh⟩ := hw.row i s (f s)
  obtain ⟨h₁,h₂,h₃⟩ := row_eval hb i f s z p hh
  have ha := hw.1
  refine ⟨h₁.symm ▸ mul_pos ha hz,(1+w none)*z,by positivity,fun v => ?_⟩
  let g := fun a t => (G.q s a).val t * (v s - v t)
  have hsum : ∑ t, ((system hb i f).rate s t).mass w * (v s - v t) =
      z * (v s - p.avg (fun a => (G.q s a).avg v)) := by
    simp only [h₃,mul_assoc,← mul_sum,← Law.mul_right]
    rw [← Law.sum p univ (fun t a => g a t)]
    have hg (a) : ∑ t, g a t = v s - (G.q s a).avg v := by
      change (G.q s a).avg (fun t => v s - v t) = _
      rw [Law.sub,Law.const]
    simp only [hg,Law.sub,Law.const]
  rw [Chain.residual,h₁,h₂,hsum,Game.step,Law.add,Law.mul,Law.mul,fromOdds]
  unfold p
  have hx : 1 + w none ≠ 0 := by positivity
  field_simp
  ring

end Raw
end SG
