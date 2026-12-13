import GameTheory.General.Common

/-! Approximate a finite distribution by deterministic repetition
counts. The estimate is simultaneous for every bounded payoff function. -/
noncomputable section
open Finset Set
namespace SG.Law

theorem frequencies {S : Type} [Fintype S] (p : Law S) {e : ℝ} (he : 0 < e) :
    ∃ c : S → ℕ, (∀ s, c s ≠ 0 → 0 < p.val s) ∧ 0 < ∑ s, c s ∧
      ∀ (f : S → ℝ) (D : ℝ), 0 ≤ D → (∀ s, f s ∈ Icc 0 D) →
        |(∑ s, (c s:ℝ) * f s) - (∑ s, c s : ℕ) * p.avg f| ≤
          (∑ s, c s : ℕ) * e * D := by
  let z : ℝ := Fintype.card S
  have hz : 0 ≤ z := Nat.cast_nonneg _
  obtain ⟨K,hK⟩ := exists_nat_gt (z + z/e)
  let c : S → ℕ := fun s => ⌊(K:ℝ) * p.val s⌋₊
  let R := (∑ s, c s : ℕ)
  let g := fun s => K*p.val s - c s
  have hl (s) : (c s:ℝ) ≤ K*p.val s :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (p.nn s))
  have hn (s) : 0 ≤ g s := sub_nonneg.mpr (hl s)
  have hu (s) : g s ≤ 1 := sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hg : (∑ s, g s) = (K:ℝ) - R := by
    simp only [g,R,sum_sub_distrib,← mul_sum,p.mass,mul_one,Nat.cast_sum]
  have hgap : (K:ℝ) - R ≤ z := by
    rw [← hg]
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := univ) (fun s _ => hu s)
  have hR : z/e < R := by linarith
  have hR' : (0:ℝ) < R := (div_nonneg hz he.le).trans_lt hR
  have hsmall := hgap.trans ((div_lt_iff₀ he).mp hR).le
  refine ⟨c,fun s hs => ?_,by exact_mod_cast hR',fun f D hD hf => ?_⟩
  · have hc : (0:ℝ) < c s := by exact_mod_cast Nat.pos_of_ne_zero hs
    exact pos_of_mul_pos_right (hc.trans_le (hl s)) (Nat.cast_nonneg _)
  · have hmean := p.range hf
    have hlow : 0 ≤ ∑ s, g s * f s :=
      sum_nonneg fun s _ => mul_nonneg (hn s) (hf s).1
    have hhigh : (∑ s, g s * f s) ≤ ((K:ℝ) - R)*D := by
      rw [← hg,sum_mul]
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hf s).2 (hn s)
    have heq : (∑ s, g s * f s) = K * p.avg f - ∑ s, (c s:ℝ) * f s := by
      simp only [g,avg,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
    have hKR : 0 ≤ (K:ℝ) - R := hg ▸ sum_nonneg (s := univ) (fun s _ => hn s)
    have h1 := mul_nonneg hKR hmean.1
    have h2 := mul_le_mul_of_nonneg_left hmean.2 hKR
    have h3 := mul_le_mul_of_nonneg_right hsmall hD
    change |(∑ s, (c s:ℝ) * f s) - R * p.avg f| ≤ R * e * D
    rw [_root_.abs_le]
    constructor <;> linarith

end SG.Law
