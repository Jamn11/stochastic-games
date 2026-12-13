import GameTheory.Finite
import GameTheory.Absorbing.Model

/-! Punishment levels, one-step comparisons, and the rival inequality of
Section 1. The infimum is over all upper bounds achieved by fixed rivals.
A zero-risk response must also pass the live-reward test. -/
noncomputable section
open Function Set Finset
open scoped Classical
namespace SG

namespace Arena
variable {I B : Type} {A : I → Type} [Fintype B]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] (G : Arena B A)

def switch (i : I) (b : A i) : Profile A := update (point G.c) i (Law.dirac b)
omit [Fintype I] in
@[simp] theorem switch_c (i : I) : G.switch i (G.c i) = point G.c :=
  update_eq_self i (point G.c)

def ratio (i : I) (b : A i) : ℝ :=
  if b = G.c i then -1 else G.g (G.switch i b) i / G.p (G.switch i b)
def rho (i : I) : ℝ :=
  univ.sup' ⟨G.c i,mem_univ _⟩ (G.ratio i)

theorem rho_max (i : I) : ∃ b : A i, G.ratio i b = G.rho i :=
  let ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup' ⟨G.c i,mem_univ _⟩ (G.ratio i)
  ⟨b,hb.symm⟩

theorem ratio_le (i : I) (b : A i) : G.ratio i b ≤ G.rho i :=
  le_sup' (G.ratio i) (mem_univ b)

theorem switch_value (i : I) {b : A i} (hb : b ≠ G.c i) (u : ℝ) :
    G.value (G.switch i b) i u =
      u + G.p (G.switch i b) * (G.ratio i b - u) := by
  have hp : 0 < G.p (G.switch i b) := G.hκ.trans_le (G.risky_update _ _ hb)
  unfold value ratio
  rw [if_neg hb,mul_sub,mul_div_cancel₀ _ hp.ne']
  ring

theorem switch_cap (i : I) (b : A i) {u : ℝ} (hu : G.rho i ≤ u) :
    G.value (G.switch i b) i u ≤ u := by
  by_cases h : b = G.c i
  · simp [h]
  rw [G.switch_value i h]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (G.p_bounds _).1
    (sub_nonpos.mpr ((G.ratio_le _ _).trans hu)))

theorem switch_strict (i : I) {b : A i} (hb : b ≠ G.c i) {u : ℝ} (hu : G.rho i < u) :
    G.value (G.switch i b) i u < u := by
  rw [G.switch_value i hb]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg
    (G.hκ.trans_le (G.risky_update _ _ hb)) (sub_neg.mpr ((G.ratio_le _ _).trans_lt hu)))

def Cap (i : I) (u : ℝ) (x : Profile A) : Prop :=
  ∀ b : A i, let z := update x i (Law.dirac b)
             G.value z i u ≤ u ∧ (G.p z = 0 → G.stage z i ≤ u)

def levels (i : I) : Set ℝ := {u | 1/4 ≤ u ∧ ∃ x, G.Cap i u x}
def m (i : I) : ℝ := sInf (G.levels i)

theorem top_cap (i : I) : (3/4:ℝ) ∈ G.levels i := by
  refine ⟨by norm_num,point G.c,?_⟩
  intro b
  dsimp only
  constructor
  · unfold value
    linarith [(G.g_bounds (update (point G.c) i (Law.dirac b)) i).2]
  · intro hp
    rw [(G.p_zero_iff _).mp hp, G.stage_point]
    exact (G.stages _ _).2

theorem m_le {i : I} {u : ℝ} (h : u ∈ G.levels i) : G.m i ≤ u :=
  csInf_le ⟨1/4,fun _ hu => hu.1⟩ h

theorem m_bounds (i : I) : G.m i ∈ Icc (1/4:ℝ) (3/4) :=
  ⟨le_csInf ⟨_,G.top_cap i⟩ (fun _ h => h.1),G.m_le (G.top_cap i)⟩

theorem m_unit (i : I) : G.m i ∈ Icc (0:ℝ) 1 := by
  constructor <;> linarith [(G.m_bounds i).1,(G.m_bounds i).2]

theorem safe_cap (i : I) {u : ℝ} (hr : G.r G.c i ≤ u) (hu : G.rho i ≤ u) :
    G.Cap i u (point G.c) := by
  intro b
  refine ⟨G.switch_cap i b hu, ?_⟩
  intro hp
  rw [(G.p_zero_iff _).mp hp,G.stage_point]
  exact hr

theorem m_le_rho {i : I} (h : G.r G.c i < G.rho i) : G.m i ≤ G.rho i :=
  G.m_le ⟨(G.stages _ _).1.trans h.le,point G.c,G.safe_cap i h.le le_rfl⟩

/-- For any product of rivals some action secures the current level in
the game with that level as live continuation. -/
theorem compare (i : I) (x : Profile A) :
    ∃ b : A i, G.m i ≤ G.value (update x i (Law.dirac b)) i (G.m i) := by
  let z := fun b : A i => update x i (Law.dirac b)
  let v := fun b => G.value (z b) i (G.m i)
  by_contra! h
  obtain ⟨a,_,ha⟩ := univ.exists_max_image v ⟨G.c i,mem_univ _⟩
  have hh : v a < G.m i := h a
  have hlo : 1/4 ≤ v a := by
    unfold v value
    nlinarith [(G.g_bounds (z a) i).1,(G.m_bounds i).1,(G.p_bounds (z a)).2]
  apply hh.not_le
  apply G.m_le
  refine ⟨hlo,x,?_⟩
  intro b
  change G.value (z b) i (v a) ≤ v a ∧ (G.p (z b) = 0 → G.stage (z b) i ≤ v a)
  constructor
  · apply le_trans _ (ha b (mem_univ b))
    change _ ≤ G.value (z b) i (G.m i)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh.le (sub_nonneg.mpr (G.p_bounds _).2))
  · intro hp
    have h' : G.value (z b) i (G.m i) < G.m i := h b
    rw [G.value_zero hp] at h'
    exact False.elim (lt_irrefl _ h')

omit [Fintype I] in
def pulseX (i : I) (b : A i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Profile A :=
  update (point G.c) i (((point G.c) i).mix (Law.dirac b) t ht)

theorem pulse_value (i : I) (b : A i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (j : I) (u : ℝ) :
    G.value (G.pulseX i b t ht) j u =
      (1-t)*u + t*G.value (G.switch i b) j u := by
  unfold pulseX switch
  rw [G.value_mix,update_eq_self,G.value_c]

theorem pulse_rival (i : I) (b : A i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    {j : I} (hji : j ≠ i) (a : A j) (u : ℝ) :
    G.value (update (G.pulseX i b t ht) j (Law.dirac a)) j u =
      (1-t)*G.value (G.switch j a) j u +
        t*G.value (update (G.switch i b) j (Law.dirac a)) j u := by
  unfold pulseX switch
  rw [update_comm hji.symm,G.value_mix,update_comm hji,update_eq_self,
    update_comm hji]

theorem pulse_p (i : I) (b : A i) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    G.p (G.pulseX i b t ht) = t*G.p (G.switch i b) := by
  unfold pulseX switch p
  rw [joint_mix,update_eq_self]
  simp

/-- A unilateral exit by a rival cannot lower a player's conditional credit
below m when all of the player's own exits are strictly worse than m. -/
theorem rival {i j : I} (hji : j ≠ i) (b : A i) (hj : G.rho j < G.m j) :
    G.m j ≤ G.value (G.switch i b) j (G.m j) := by
  let v := fun a => G.value (G.switch j a) j (G.m j)
  obtain ⟨t,ht,ht1,hgap⟩ := small_positive (fun a => G.m j - v a) zero_lt_one
  let ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.le,ht1⟩
  obtain ⟨a,ha⟩ := G.compare j (G.pulseX i b t ht')
  rw [G.pulse_rival i b t ht' hji] at ha
  by_cases e : a = G.c j
  · subst a
    have eq : update (G.switch i b) j (Law.dirac (G.c j)) = G.switch i b := by
      unfold switch
      rw [update_comm hji.symm]
      rw [show update (point G.c) j (Law.dirac (G.c j)) = point G.c from G.switch_c j]
    rw [eq,G.switch_c,G.value_c] at ha
    nlinarith
  · have hlt : v a < G.m j := G.switch_strict j e hj
    have h1 := hgap a (sub_pos.mpr hlt)
    have h2 := (G.value_bounds (update (G.switch i b) j (Law.dirac a)) j (G.m_unit j)).2
    have h3 : 0 ≤ v a := (G.value_bounds _ _ (G.m_unit j)).1
    change G.m j ≤ (1-t)*v a + _ at ha
    nlinarith

end Arena
end SG
