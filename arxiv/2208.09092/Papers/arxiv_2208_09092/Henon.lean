module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman and Alexandra Rodkina, "On Target-Oriented Control of Hénon and Lozi maps",
arXiv:2208.09092 (v1), https://arxiv.org/abs/2208.09092 (DOI: 10.1080/10236198.2022.2088286).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2208_09092.Deterministic
public import Papers.arxiv_2208_09092.MatrixNorms
public import Papers.arxiv_2208_09092.Stochastic

/-!
# Hénon Map Target-Oriented Control and Stabilization

Formalization of the Hénon map definitions, equilibria, constant and variable diagonal Vector
Modified Target-Oriented Control (VMTOC) stabilization theorems, concrete `a = 1.4, b = 0.3`
parameter instances, and bounded-noise stabilization in Sections 1, 2.2.1, 2.3.1, and 3.2 of
Elena Braverman and Alexandra Rodkina, *On Target-Oriented Control of Hénon and Lozi maps*
(`arXiv:2208.09092v1`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2208_09092`:
- **Hénon map and equilibria**:
  `henonMap`, `henonEqPos`, `henonEqNeg`, `henonMap_fixed_iff`, `henonEqPos_fixed`,
  `henonEqNeg_fixed`, `henonEqPos_zero_pos`, `henonEqNeg_zero_neg`, `henonEqPos_14_03_bounds`.
- **Algebraic linearization and componentwise Lipschitz bound**:
  `henonMap_sub_eq_mulVec`, `henon_controlled_sub_eq_mulVec`, `henon_componentwise_lipschitz`.
- **Constant VMTOC for Hénon**:
  `henonJacobian`, `henon_const_schurCohn_iff`,
  `henon_const_vmtoc_locally_asymptoticallyStable`, and concrete `a = 7/5, b = 3/10` stabilization
  theorems for `β = 0` and `β = 9/10`.
- **Variable VMTOC for Hénon in `ℓ_∞`, `ℓ_1`, `ℓ_2`, and arbitrary norms**:
  `henon_var_linfty_asymptoticallyStable`, `henon_var_l1_asymptoticallyStable`,
  `henon_var_l2_asymptoticallyStable`, `henonLipConst`, `henon_arbitrary_norm_lipschitz`,
  `henonVarThreshold`, `henonVarThreshold_mem`, `prop_henon_threshold`, `prop_henon`, and concrete
  `a = 7/5, b = 3/10` examples for `R = 1/100` and `R = 36/100`.
- **Bounded-noise stochastic VMTOC**:
  `prop_henon_stoch`.

## Source correspondence

- `GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`
  (`arXiv:2208.09092v1`):
  - Section 1 (, lines 114–127, 229–232): `henonMap`, `henonEqPos`, `henonEqNeg`,
    `henonMap_fixed_iff`, `henonEqPos_fixed`, `henonEqNeg_fixed`, `henonEqPos_14_03_bounds`.
  - Section 2.2.1 (, lines 435–482): `henonJacobian`,
    `henon_const_schurCohn_iff`, `henon_const_vmtoc_locally_asymptoticallyStable`,
    `henon_const_14_03_beta_zero_threshold`, `henon_const_14_03_beta_zero_stable`,
    `henon_const_14_03_beta_09_threshold`, `henon_const_14_03_beta_09_stable`.
  - Section 2.3.1 (, , ,
    , lines 569–663): `henonMap_sub_eq_mulVec`,
    `henon_controlled_sub_eq_mulVec`, `henon_componentwise_lipschitz`,
    `henon_var_linfty_asymptoticallyStable`, `henon_var_l1_asymptoticallyStable`,
    `henon_var_l2_asymptoticallyStable`, `henonVarThreshold`, `prop_henon_threshold`,
    `prop_henon`, and the `a = 7/5, b = 3/10` examples for `R = 1/100` and `R = 36/100`.
  - Section 3.2 (, lines 885–890): `prop_henon_stoch`.

Note on generality: `henonEqPos_zero_pos` and `henonEqNeg_zero_neg` hold for all `b : ℝ` when
`0 < a`, `henon_componentwise_lipschitz` and the variable-control theorems hold for all `R : ℝ`
(without needing `R < |xStar 0|`), and `prop_henon_stoch` holds for arbitrary noise spaces `Ω`
without measurability or measure hypotheses since convergence holds deterministically for every `ω`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09092

open scoped Matrix

noncomputable section Henon

/-! ### 1. Hénon Map and Equilibria -/

section MapAndEquilibria

/-- Two-dimensional Hénon map `(x, y) ↦ (y + 1 - a x ^ 2, b x)` on `Fin 2 → ℝ`. -/
def henonMap (a b : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 1 + 1 - a * (p 0) ^ 2, b * p 0]

/-- Definitional expansion of `henonMap`. -/
theorem henonMap_def (a b : ℝ) (p : Fin 2 → ℝ) :
    henonMap a b p = ![p 1 + 1 - a * (p 0) ^ 2, b * p 0] :=
  rfl

@[simp, grind =]
theorem henonMap_apply_zero (a b : ℝ) (p : Fin 2 → ℝ) :
    henonMap a b p 0 = p 1 + 1 - a * (p 0) ^ 2 :=
  rfl

@[simp, grind =]
theorem henonMap_apply_one (a b : ℝ) (p : Fin 2 → ℝ) :
    henonMap a b p 1 = b * p 0 :=
  rfl

/-- Positive-branch equilibrium `(x*, b x*)` of the Hénon map, where
`x* = (b - 1 + √(4 a + (b - 1) ^ 2)) / (2 a)`. -/
def henonEqPos (a b : ℝ) : Fin 2 → ℝ :=
  let x := (b - 1 + Real.sqrt (4 * a + (b - 1) ^ 2)) / (2 * a)
  ![x, b * x]

/-- Definitional expansion of `henonEqPos`. -/
theorem henonEqPos_def (a b : ℝ) :
    henonEqPos a b =
      let x := (b - 1 + Real.sqrt (4 * a + (b - 1) ^ 2)) / (2 * a)
      ![x, b * x] :=
  rfl

@[simp, grind =]
theorem henonEqPos_apply_zero (a b : ℝ) :
    henonEqPos a b 0 = (b - 1 + Real.sqrt (4 * a + (b - 1) ^ 2)) / (2 * a) :=
  rfl

@[simp, grind =]
theorem henonEqPos_apply_one (a b : ℝ) :
    henonEqPos a b 1 = b * ((b - 1 + Real.sqrt (4 * a + (b - 1) ^ 2)) / (2 * a)) :=
  rfl

/-- Second coordinate identity `henonEqPos a b 1 = b * henonEqPos a b 0`. -/
theorem henonEqPos_one_eq (a b : ℝ) : henonEqPos a b 1 = b * henonEqPos a b 0 :=
  rfl

/-- Negative-branch equilibrium `(x*, b x*)` of the Hénon map, where
`x* = (b - 1 - √(4 a + (b - 1) ^ 2)) / (2 a)`. -/
def henonEqNeg (a b : ℝ) : Fin 2 → ℝ :=
  let x := (b - 1 - Real.sqrt (4 * a + (b - 1) ^ 2)) / (2 * a)
  ![x, b * x]

/-- Definitional expansion of `henonEqNeg`. -/
theorem henonEqNeg_def (a b : ℝ) :
    henonEqNeg a b =
      let x := (b - 1 - Real.sqrt (4 * a + (b - 1) ^ 2)) / (2 * a)
      ![x, b * x] :=
  rfl

@[simp, grind =]
theorem henonEqNeg_apply_zero (a b : ℝ) :
    henonEqNeg a b 0 = (b - 1 - Real.sqrt (4 * a + (b - 1) ^ 2)) / (2 * a) :=
  rfl

@[simp, grind =]
theorem henonEqNeg_apply_one (a b : ℝ) :
    henonEqNeg a b 1 = b * ((b - 1 - Real.sqrt (4 * a + (b - 1) ^ 2)) / (2 * a)) :=
  rfl

/-- Second coordinate identity `henonEqNeg a b 1 = b * henonEqNeg a b 0`. -/
theorem henonEqNeg_one_eq (a b : ℝ) : henonEqNeg a b 1 = b * henonEqNeg a b 0 :=
  rfl

/-- Characterization of fixed points of `henonMap a b`: for `a ≠ 0` and `0 ≤ 4 a + (b - 1) ^ 2`,
`p` is fixed if and only if `p = henonEqPos a b` or `p = henonEqNeg a b`. -/
theorem henonMap_fixed_iff {a b : ℝ} (ha : a ≠ 0) (hΔ : 0 ≤ 4 * a + (b - 1) ^ 2)
    (p : Fin 2 → ℝ) :
    henonMap a b p = p ↔ p = henonEqPos a b ∨ p = henonEqNeg a b := by
  set s : ℝ := Real.sqrt (4 * a + (b - 1) ^ 2)
  have hs_sq : s ^ 2 = 4 * a + (b - 1) ^ 2 := Real.sq_sqrt hΔ
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hcoord :
      (p 1 + 1 - a * (p 0) ^ 2 = p 0 ∧ b * p 0 = p 1) ↔
        p 0 = (b - 1 + s) / (2 * a) ∧ b * p 0 = p 1 ∨
          p 0 = (b - 1 - s) / (2 * a) ∧ b * p 0 = p 1 := by
    constructor
    · rintro ⟨h0, h1⟩
      have hsq : (2 * a * p 0 - (b - 1)) ^ 2 = s ^ 2 := by
        rw [hs_sq]
        linear_combination -4 * a * h0 - 4 * a * h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left
        refine ⟨?_, h1⟩
        apply eq_div_of_mul_eq h2a
        linarith
      · right
        refine ⟨?_, h1⟩
        apply eq_div_of_mul_eq h2a
        linarith
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · have hm : 2 * a * p 0 = b - 1 + s := by rw [h0, mul_div_cancel₀ _ h2a]
        have hquad : 4 * a * (p 1 + 1 - a * (p 0) ^ 2 - p 0) = 0 := by
          calc 4 * a * (p 1 + 1 - a * (p 0) ^ 2 - p 0)
              = 4 * a * (b * p 0 + 1 - a * (p 0) ^ 2 - p 0) := by rw [h1]
            _ = (4 * a + (b - 1) ^ 2) - (2 * a * p 0 - (b - 1)) ^ 2 := by ring
            _ = s ^ 2 - (2 * a * p 0 - (b - 1)) ^ 2 := by rw [hs_sq]
            _ = 0 := by rw [hm]; ring
        have h0eq : p 1 + 1 - a * (p 0) ^ 2 - p 0 = 0 :=
          (mul_eq_zero.mp hquad).resolve_left (mul_ne_zero (by norm_num) ha)
        exact ⟨by linarith, h1⟩
      · have hm : 2 * a * p 0 = b - 1 - s := by rw [h0, mul_div_cancel₀ _ h2a]
        have hquad : 4 * a * (p 1 + 1 - a * (p 0) ^ 2 - p 0) = 0 := by
          calc 4 * a * (p 1 + 1 - a * (p 0) ^ 2 - p 0)
              = 4 * a * (b * p 0 + 1 - a * (p 0) ^ 2 - p 0) := by rw [h1]
            _ = (4 * a + (b - 1) ^ 2) - (2 * a * p 0 - (b - 1)) ^ 2 := by ring
            _ = s ^ 2 - (2 * a * p 0 - (b - 1)) ^ 2 := by rw [hs_sq]
            _ = 0 := by rw [hm]; ring
        have h0eq : p 1 + 1 - a * (p 0) ^ 2 - p 0 = 0 :=
          (mul_eq_zero.mp hquad).resolve_left (mul_ne_zero (by norm_num) ha)
        exact ⟨by linarith, h1⟩
  have hpi : henonMap a b p = p ↔ p 1 + 1 - a * (p 0) ^ 2 = p 0 ∧ b * p 0 = p 1 := by
    rw [funext_iff, Fin.forall_fin_two]
    simp [henonMap_apply_zero, henonMap_apply_one]
  have heqPos_iff :
      p = henonEqPos a b ↔ p 0 = (b - 1 + s) / (2 * a) ∧ b * p 0 = p 1 := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [henonEqPos_apply_zero, henonEqPos_apply_one, s]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by rw [h0, h1]⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by rw [← h0, h1]⟩⟩
  have heqNeg_iff :
      p = henonEqNeg a b ↔ p 0 = (b - 1 - s) / (2 * a) ∧ b * p 0 = p 1 := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [henonEqNeg_apply_zero, henonEqNeg_apply_one, s]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by rw [h0, h1]⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by rw [← h0, h1]⟩⟩
  rw [hpi, heqPos_iff, heqNeg_iff]
  exact hcoord

/-- `henonEqPos a b` is a fixed point of `henonMap a b` whenever `a ≠ 0` and
`0 ≤ 4 a + (b - 1) ^ 2`. -/
theorem henonEqPos_fixed {a b : ℝ} (ha : a ≠ 0) (hΔ : 0 ≤ 4 * a + (b - 1) ^ 2) :
    henonMap a b (henonEqPos a b) = henonEqPos a b :=
  (henonMap_fixed_iff ha hΔ _).mpr (Or.inl rfl)

/-- `henonEqNeg a b` is a fixed point of `henonMap a b` whenever `a ≠ 0` and
`0 ≤ 4 a + (b - 1) ^ 2`. -/
theorem henonEqNeg_fixed {a b : ℝ} (ha : a ≠ 0) (hΔ : 0 ≤ 4 * a + (b - 1) ^ 2) :
    henonMap a b (henonEqNeg a b) = henonEqNeg a b :=
  (henonMap_fixed_iff ha hΔ _).mpr (Or.inr rfl)

/-- For `a > 0`, the first coordinate of `henonEqPos a b` is strictly positive. -/
theorem henonEqPos_zero_pos {a b : ℝ} (ha : 0 < a) : 0 < henonEqPos a b 0 := by
  rw [henonEqPos_apply_zero]
  have hsq : (b - 1) ^ 2 < 4 * a + (b - 1) ^ 2 := by linarith
  have hsqrt : |b - 1| < Real.sqrt (4 * a + (b - 1) ^ 2) :=
    (Real.sqrt_sq_eq_abs (b - 1)).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hnum : 0 < b - 1 + Real.sqrt (4 * a + (b - 1) ^ 2) := by
    linarith [neg_abs_le (b - 1)]
  exact div_pos hnum (by linarith)

/-- For `a > 0` and `b > 0`, the second coordinate of `henonEqPos a b` is strictly positive. -/
theorem henonEqPos_one_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < henonEqPos a b 1 := by
  rw [henonEqPos_one_eq]
  exact mul_pos hb (henonEqPos_zero_pos ha)

/-- For `a > 0`, the first coordinate of `henonEqNeg a b` is strictly negative. -/
theorem henonEqNeg_zero_neg {a b : ℝ} (ha : 0 < a) : henonEqNeg a b 0 < 0 := by
  rw [henonEqNeg_apply_zero]
  have hsq : (b - 1) ^ 2 < 4 * a + (b - 1) ^ 2 := by linarith
  have hsqrt : |b - 1| < Real.sqrt (4 * a + (b - 1) ^ 2) :=
    (Real.sqrt_sq_eq_abs (b - 1)).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hnum : b - 1 - Real.sqrt (4 * a + (b - 1) ^ 2) < 0 := by
    linarith [le_abs_self (b - 1)]
  exact div_neg_of_neg_of_pos hnum (by linarith)

/-- For `a > 0` and `b > 0`, the second coordinate of `henonEqNeg a b` is strictly negative. -/
theorem henonEqNeg_one_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : henonEqNeg a b 1 < 0 := by
  rw [henonEqNeg_one_eq]
  exact mul_neg_of_pos_of_neg hb (henonEqNeg_zero_neg ha)

/-- Sharp rational bounds `63135 / 100000 < x* < 63136 / 100000` on the positive Hénon
equilibrium coordinate for `a = 7 / 5` and `b = 3 / 10`. -/
theorem henonEqPos_14_03_bounds :
    (63135 / 100000 : ℝ) < henonEqPos (7 / 5) (3 / 10) 0 ∧
      henonEqPos (7 / 5) (3 / 10) 0 < (63136 / 100000 : ℝ) := by
  rw [henonEqPos_apply_zero]
  have hdisc : (4 : ℝ) * (7 / 5) + (3 / 10 - 1) ^ 2 = 609 / 100 := by norm_num
  have hlo : (246778 / 100000 : ℝ) < Real.sqrt (609 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt (609 / 100 : ℝ) < 2467808 / 1000000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [hdisc]
  have hden : (2 : ℝ) * (7 / 5) = 14 / 5 := by norm_num
  have hsub : (3 / 10 : ℝ) - 1 = -7 / 10 := by norm_num
  rw [hden, hsub]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

end MapAndEquilibria

/-! ### 2. Algebraic Linearization Factorization and Componentwise Lipschitz Bound -/

section Linearization

/-- Exact algebraic factorization of `henonMap a b p - xStar` around any equilibrium `xStar`
(`henonMap a b xStar = xStar`):
`henonMap a b p - xStar = ctrlMatrix (-a * (p 0 + xStar 0)) 1 b *ᵥ (p - xStar)`. -/
theorem henonMap_sub_eq_mulVec {a b : ℝ} {xStar : Fin 2 → ℝ}
    (hxStar : henonMap a b xStar = xStar) (p : Fin 2 → ℝ) :
    henonMap a b p - xStar = ctrlMatrix (-a * (p 0 + xStar 0)) 1 b *ᵥ (p - xStar) := by
  have h0 : xStar 1 + 1 - a * (xStar 0) ^ 2 = xStar 0 := by
    simpa [henonMap_apply_zero] using congrFun hxStar 0
  have h1 : b * xStar 0 = xStar 1 := by
    simpa [henonMap_apply_one] using congrFun hxStar 1
  ext i
  fin_cases i
  · change henonMap a b p 0 - xStar 0 =
      (ctrlMatrix (-a * (p 0 + xStar 0)) 1 b *ᵥ (p - xStar)) 0
    simp only [henonMap_apply_zero, ctrlMatrix_mulVec, Matrix.cons_val_zero, Pi.sub_apply]
    nth_rw 1 [← h0]
    ring
  · change henonMap a b p 1 - xStar 1 =
      (ctrlMatrix (-a * (p 0 + xStar 0)) 1 b *ᵥ (p - xStar)) 1
    simp only [henonMap_apply_one, ctrlMatrix_mulVec, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.sub_apply]
    rw [← h1]
    ring

/-- Exact controlled difference factorization for diagonal VMTOC control `![α, β]` around an
equilibrium `xStar` of `henonMap a b`. -/
theorem henon_controlled_sub_eq_mulVec {a b : ℝ} {xStar : Fin 2 → ℝ}
    (hxStar : henonMap a b xStar = xStar) (α β : ℝ) (p : Fin 2 → ℝ) :
    Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) (1 - Matrix.diagonal ![α, β])
        (henonMap a b p - xStar) =
      ctrlMatrix (-a * (1 - α) * (p 0 + xStar 0)) (1 - α) ((1 - β) * b) *ᵥ (p - xStar) := by
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply, henonMap_sub_eq_mulVec hxStar p]
  ext i
  fin_cases i <;>
    simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, ctrlMatrix_mulVec] <;>
    ring

private lemma henon_sum_abs_le_on_ball {xStar : Fin 2 → ℝ} {R : ℝ} {p : Fin 2 → ℝ}
    (hp : p ∈ Metric.ball xStar R) :
    |p 0 + xStar 0| ≤ 2 * |xStar 0| + R := by
  have hp0 : |p 0 - xStar 0| < R := by
    have hnorm : |p 0 - xStar 0| ≤ ‖p - xStar‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (p - xStar) 0
    exact hnorm.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hp)
  have h2 : |2 * xStar 0| = 2 * |xStar 0| := by simp [abs_mul]
  calc |p 0 + xStar 0|
      = |(p 0 - xStar 0) + 2 * xStar 0| := by ring_nf
    _ ≤ |p 0 - xStar 0| + |2 * xStar 0| := abs_add_le _ _
    _ = |p 0 - xStar 0| + 2 * |xStar 0| := by rw [h2]
    _ ≤ R + 2 * |xStar 0| := by linarith
    _ = 2 * |xStar 0| + R := by ring

/-- Componentwise matrix-Lipschitz bound for `henonMap a b` on `Metric.ball xStar R` when `a ≥ 0`
and `b ≥ 0`: `|henonMap a b p i - xStar i| ≤ ∑ j, A i j * |p j - xStar j|` where
`A = ctrlMatrix (a * (2 * |xStar 0| + R)) 1 b`. -/
theorem henon_componentwise_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : henonMap a b xStar = xStar) {R : ℝ} {p : Fin 2 → ℝ}
    (hp : p ∈ Metric.ball xStar R) (i : Fin 2) :
    |henonMap a b p i - xStar i| ≤
      ∑ j : Fin 2, ctrlMatrix (a * (2 * |xStar 0| + R)) 1 b i j * |p j - xStar j| := by
  have hsub := congrFun (henonMap_sub_eq_mulVec hxStar p) i
  have hsum_bd := henon_sum_abs_le_on_ball hp
  fin_cases i
  · change |henonMap a b p 0 - xStar 0| ≤
      ∑ j : Fin 2, ctrlMatrix (a * (2 * |xStar 0| + R)) 1 b 0 j * |p j - xStar j|
    rw [Fin.sum_univ_two, ctrlMatrix_00, ctrlMatrix_01, one_mul]
    calc |henonMap a b p 0 - xStar 0|
        = |-a * (p 0 + xStar 0) * (p 0 - xStar 0) + (p 1 - xStar 1)| := by
          simpa [ctrlMatrix_mulVec] using congrArg abs hsub
      _ ≤ |-a * (p 0 + xStar 0) * (p 0 - xStar 0)| + |p 1 - xStar 1| := abs_add_le _ _
      _ = a * |p 0 + xStar 0| * |p 0 - xStar 0| + |p 1 - xStar 1| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha]
      _ ≤ a * (2 * |xStar 0| + R) * |p 0 - xStar 0| + |p 1 - xStar 1| :=
          add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_bd ha) (abs_nonneg _))
            le_rfl
  · change |henonMap a b p 1 - xStar 1| ≤
      ∑ j : Fin 2, ctrlMatrix (a * (2 * |xStar 0| + R)) 1 b 1 j * |p j - xStar j|
    rw [Fin.sum_univ_two, ctrlMatrix_10, ctrlMatrix_11, zero_mul, add_zero]
    calc |henonMap a b p 1 - xStar 1|
        = |b * (p 0 - xStar 0)| := by
          simpa [ctrlMatrix_mulVec] using congrArg abs hsub
      _ = b * |p 0 - xStar 0| := by rw [abs_mul, abs_of_nonneg hb]
      _ ≤ b * |p 0 - xStar 0| := le_rfl

end Linearization

/-! ### 3. Section 2.2.1 — Constant VMTOC for Hénon -/

section ConstantVMTOC

/-- Jacobian matrix `(I - U) DF(x*)` of the constant diagonal VMTOC Hénon system around an
equilibrium with first coordinate `xStar₀` and control diagonal `(α, β)`. -/
def henonJacobian (a b xStar₀ α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ctrlMatrix (-2 * (1 - α) * a * xStar₀) (1 - α) ((1 - β) * b)

/-- Definitional expansion of `henonJacobian`. -/
theorem henonJacobian_def (a b xStar₀ α β : ℝ) :
    henonJacobian a b xStar₀ α β =
      ctrlMatrix (-2 * (1 - α) * a * xStar₀) (1 - α) ((1 - β) * b) :=
  rfl

@[simp]
theorem henonJacobian_trace (a b xStar₀ α β : ℝ) :
    (henonJacobian a b xStar₀ α β).trace = -2 * (1 - α) * a * xStar₀ := by
  rw [henonJacobian_def, ctrlMatrix_trace]

@[simp]
theorem henonJacobian_det (a b xStar₀ α β : ℝ) :
    (henonJacobian a b xStar₀ α β).det = -((1 - α) * ((1 - β) * b)) := by
  rw [henonJacobian_def, ctrlMatrix_det]

/-- Schur–Cohn spectral-radius criterion for constant VMTOC of the Hénon map: for `a > 0`,
`b > 0`, `xStar₀ > 0`, `α < 1`, and `β ≤ 1`, all complex eigenvalues of
`henonJacobian a b xStar₀ α β` lie strictly inside the open unit disk if and only if
`1 - α < 1 / (2 * a * xStar₀ + (1 - β) * b)`. -/
theorem henon_const_schurCohn_iff {a b xStar₀ α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < xStar₀) (hα : α < 1) (hβ : β ≤ 1) :
    (∀ μ : ℂ,
      Polynomial.aeval μ
        ((henonJacobian a b xStar₀ α β).map (algebraMap ℝ ℂ)).charpoly = 0 → ‖μ‖ < 1) ↔
      1 - α < 1 / (2 * a * xStar₀ + (1 - β) * b) := by
  rw [abs_eigenvalue_lt_one_iff_trace_det, henonJacobian_trace, henonJacobian_det]
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have h1βb : 0 ≤ (1 - β) * b := mul_nonneg (sub_nonneg.mpr hβ) hb.le
  have hden : 0 < 2 * a * xStar₀ + (1 - β) * b := by positivity
  have htr_abs : |-2 * (1 - α) * a * xStar₀| = 2 * (1 - α) * a * xStar₀ := by
    have hnn : 0 ≤ 2 * (1 - α) * a * xStar₀ := by positivity
    rw [show -2 * (1 - α) * a * xStar₀ = -(2 * (1 - α) * a * xStar₀) by ring, abs_neg,
      abs_of_nonneg hnn]
  have hdet_lt : 1 + -((1 - α) * ((1 - β) * b)) < 2 := by
    have hprod : 0 ≤ (1 - α) * ((1 - β) * b) := mul_nonneg h1α.le h1βb
    linarith
  rw [htr_abs]
  constructor
  · intro ⟨h1, _⟩
    rw [lt_div_iff₀ hden]
    linarith
  · intro h
    have hmul : (1 - α) * (2 * a * xStar₀ + (1 - β) * b) < 1 := (lt_div_iff₀ hden).mp h
    exact ⟨by linarith, hdet_lt⟩

private lemma l2_norm_le_two_mul_pi_norm (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ 2 * ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hterm : ∀ i : Fin 2, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := fun i ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
  calc ∑ i : Fin 2, ‖v i‖ ^ 2
      ≤ ∑ _i : Fin 2, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * ‖v‖ ^ 2 := by simp
    _ ≤ (2 * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]

private lemma pi_norm_le_l2_norm (v : Fin 2 → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  simpa using PiLp.norm_apply_le (WithLp.toLp 2 v) i

private lemma toLp_mulVec_eq_toEuclideanLin (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    WithLp.toLp 2 (M *ᵥ v) = M.toEuclideanLin (WithLp.toLp 2 v) :=
  rfl

private lemma isAsymptoticallyStableInBall_of_adapted_quad_contraction
    {step : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {orb : (Fin 2 → ℝ) → ℕ → (Fin 2 → ℝ)}
    (horb_zero : ∀ p₀, orb p₀ 0 = p₀) (horb_succ : ∀ p₀ n, orb p₀ (n + 1) = step (orb p₀ n))
    {xStar : Fin 2 → ℝ} {N : (Fin 2 → ℝ) → ℝ} (hN_nonneg : ∀ v, 0 ≤ N v)
    {C_hi C_lo ν K : ℝ} (hC_hi : 0 < C_hi) (hC_lo : 0 < C_lo)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 ≤ K)
    (hN_le : ∀ v, N v ≤ C_hi * ‖v‖) (hpi_le : ∀ v, ‖v‖ ≤ C_lo * N v)
    (hstep : ∀ p, N (step p - xStar) ≤ ν * N (p - xStar) + K * (N (p - xStar)) ^ 2) :
    ∃ R > 0, IsAsymptoticallyStableInBall orb xStar R := by
  let μ : ℝ := (1 + ν) / 2
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith [hν.1]
  have hμ_lt : μ < 1 := by dsimp only [μ]; linarith [hν.2]
  let r : ℝ := (1 - ν) / (2 * (K + 1))
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hν.2) (by positivity)
  have hKr_le : K * r ≤ (1 - ν) / 2 := by
    have hdiv : K / (K + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hKr_eq : K * r = ((1 - ν) / 2) * (K / (K + 1)) := by dsimp only [r]; field_simp
    rw [hKr_eq]
    calc ((1 - ν) / 2) * (K / (K + 1))
        ≤ ((1 - ν) / 2) * 1 := mul_le_mul_of_nonneg_left hdiv (by linarith [hν.2])
      _ = (1 - ν) / 2 := by ring
  have hcontr_r : ∀ p, N (p - xStar) < r → N (step p - xStar) ≤ μ * N (p - xStar) := by
    intro p hp
    have h1 : ν + K * N (p - xStar) ≤ μ := by
      have h2 := mul_le_mul_of_nonneg_left hp.le hK
      dsimp only [μ]; linarith
    calc N (step p - xStar) ≤ ν * N (p - xStar) + K * (N (p - xStar)) ^ 2 := hstep p
      _ = (ν + K * N (p - xStar)) * N (p - xStar) := by ring
      _ ≤ μ * N (p - xStar) := mul_le_mul_of_nonneg_right h1 (hN_nonneg _)
  have horb_N : ∀ p₀, N (p₀ - xStar) < r →
      ∀ n, N (orb p₀ n - xStar) ≤ μ ^ n * N (p₀ - xStar) ∧ N (orb p₀ n - xStar) < r := by
    intro p₀ hp₀ n
    induction n with
    | zero => simpa [horb_zero] using hp₀
    | succ n ih =>
      have h1 : N (orb p₀ (n + 1) - xStar) ≤ μ ^ (n + 1) * N (p₀ - xStar) := by
        rw [horb_succ]
        calc N (step (orb p₀ n) - xStar)
            ≤ μ * N (orb p₀ n - xStar) := hcontr_r (orb p₀ n) ih.2
          _ ≤ μ * (μ ^ n * N (p₀ - xStar)) := mul_le_mul_of_nonneg_left ih.1 hμ_pos.le
          _ = μ ^ (n + 1) * N (p₀ - xStar) := by rw [pow_succ', mul_assoc]
      have hpow_le : μ ^ (n + 1) ≤ 1 := pow_le_one₀ hμ_pos.le hμ_lt.le
      refine ⟨h1, h1.trans_lt ?_⟩
      calc μ ^ (n + 1) * N (p₀ - xStar)
          ≤ 1 * N (p₀ - xStar) := mul_le_mul_of_nonneg_right hpow_le (hN_nonneg _)
        _ < r := by simpa only [one_mul] using hp₀
  let R : ℝ := r / C_hi
  have hball_N : ∀ p₀ ∈ Metric.ball xStar R, N (p₀ - xStar) < r := fun p₀ hp₀ ↦ by
    have hnorm : ‖p₀ - xStar‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hp₀
    calc N (p₀ - xStar) ≤ C_hi * ‖p₀ - xStar‖ := hN_le _
      _ < C_hi * R := mul_lt_mul_of_pos_left hnorm hC_hi
      _ = r := by dsimp only [R]; exact mul_div_cancel₀ r hC_hi.ne'
  refine ⟨R, div_pos hr_pos hC_hi, (isAsymptoticallyStableInBall_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  · intro ε hε
    refine ⟨ε / (C_lo * C_hi), div_pos hε (mul_pos hC_lo hC_hi), fun x₀ hx₀ hx₀_lt n ↦ ?_⟩
    have hpow_le : μ ^ n ≤ 1 := pow_le_one₀ hμ_pos.le hμ_lt.le
    calc ‖orb x₀ n - xStar‖ ≤ C_lo * N (orb x₀ n - xStar) := hpi_le _
      _ ≤ C_lo * (μ ^ n * N (x₀ - xStar)) :=
          mul_le_mul_of_nonneg_left (horb_N x₀ (hball_N x₀ hx₀) n).1 hC_lo.le
      _ ≤ C_lo * (1 * (C_hi * ‖x₀ - xStar‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_le (hN_le _) (hN_nonneg _) zero_le_one) hC_lo.le
      _ = C_lo * C_hi * ‖x₀ - xStar‖ := by ring
      _ < C_lo * C_hi * (ε / (C_lo * C_hi)) :=
          mul_lt_mul_of_pos_left hx₀_lt (mul_pos hC_lo hC_hi)
      _ = ε := mul_div_cancel₀ ε (mul_pos hC_lo hC_hi).ne'
  · intro x₀ hx₀
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ μ ^ n * (C_lo * N (x₀ - xStar)))
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hμ_pos.le hμ_lt).mul_const
          (C_lo * N (x₀ - xStar))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    calc ‖orb x₀ n - xStar‖ ≤ C_lo * N (orb x₀ n - xStar) := hpi_le _
      _ ≤ C_lo * (μ ^ n * N (x₀ - xStar)) :=
          mul_le_mul_of_nonneg_left (horb_N x₀ (hball_N x₀ hx₀) n).1 hC_lo.le
      _ = μ ^ n * (C_lo * N (x₀ - xStar)) := by ring

/-- Local asymptotic stability of constant diagonal VMTOC for the Hénon map around an equilibrium
`xStar` with `0 < xStar 0`: whenever `a, b > 0`, `α, β ∈ [0, 1)`, and
`1 - α < 1 / (2 * a * xStar 0 + (1 - β) * b)`, there exists `R > 0` such that `xStar` is
asymptotically stable in `Metric.ball xStar R`. -/
theorem henon_const_vmtoc_locally_asymptoticallyStable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {xStar : Fin 2 → ℝ} (hxStar : henonMap a b xStar = xStar) (hxStar0 : 0 < xStar 0)
    {α β : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hcond : 1 - α < 1 / (2 * a * xStar 0 + (1 - β) * b)) :
    ∃ R > 0, IsAsymptoticallyStableInBall
      (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap a b) xStar (fun _ ↦ Matrix.diagonal ![α, β]))
      xStar R := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := henonJacobian a b (xStar 0) α β
  have heig :
      ∀ μ : ℂ, Polynomial.aeval μ (M.map (algebraMap ℝ ℂ)).charpoly = 0 → ‖μ‖ < 1 :=
    (henon_const_schurCohn_iff ha hb hxStar0 hα.2 hβ.2.le).mpr hcond
  obtain ⟨htr, hdet⟩ := (abs_eigenvalue_lt_one_iff_trace_det M).mp heig
  obtain ⟨P, hP, ν, hν, hP_contr⟩ := exists_adapted_norm_contraction_of_trace_det htr hdet
  let N : (Fin 2 → ℝ) → ℝ := fun v ↦ ‖P.toEuclideanLin (WithLp.toLp 2 v)‖
  let P_lin := P.toEuclideanLin.toContinuousLinearMap
  let Pinv_lin := P⁻¹.toEuclideanLin.toContinuousLinearMap
  let C_hi : ℝ := max (‖P_lin‖ * 2) 1
  let C_lo : ℝ := max ‖Pinv_lin‖ 1
  have hC_hi_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_lo_pos : 0 < C_lo := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hN_le : ∀ v : Fin 2 → ℝ, N v ≤ C_hi * ‖v‖ := fun v ↦ by
    calc N v
        = ‖P_lin (WithLp.toLp 2 v)‖ := rfl
      _ ≤ ‖P_lin‖ * ‖WithLp.toLp 2 v‖ := P_lin.le_opNorm _
      _ ≤ ‖P_lin‖ * (2 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (l2_norm_le_two_mul_pi_norm v) (norm_nonneg _)
      _ = (‖P_lin‖ * 2) * ‖v‖ := by ring
      _ ≤ C_hi * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hpi_le_N : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ C_lo * N v := fun v ↦ by
    have hinv_id : Pinv_lin (P.toEuclideanLin (WithLp.toLp 2 v)) = WithLp.toLp 2 v := by
      change P⁻¹.toEuclideanLin (P.toEuclideanLin (WithLp.toLp 2 v)) = WithLp.toLp 2 v
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul P hP,
        Matrix.toLpLin_one, LinearMap.id_apply]
    calc ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := pi_norm_le_l2_norm v
      _ = ‖Pinv_lin (P.toEuclideanLin (WithLp.toLp 2 v))‖ := by rw [hinv_id]
      _ ≤ ‖Pinv_lin‖ * N v := Pinv_lin.le_opNorm _
      _ ≤ C_lo * N v := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
  let K : ℝ := C_hi * a * (1 - α) * C_lo ^ 2
  refine isAsymptoticallyStableInBall_of_adapted_quad_contraction (K := K)
    (fun _ ↦ vmtocOrbit_zero _ _ _ _ _) (fun _ _ ↦ vmtocOrbit_succ _ _ _ _ _ _)
    (fun _ ↦ norm_nonneg _) hC_hi_pos hC_lo_pos hν (by positivity)
    hN_le hpi_le_N fun p ↦ ?_
  let rem : Fin 2 → ℝ := ![-a * (1 - α) * (p 0 - xStar 0) ^ 2, 0]
  have hdecomp :
      vmtocStep (Pi.basisFun ℝ (Fin 2)) (henonMap a b) xStar (Matrix.diagonal ![α, β]) p - xStar =
        M *ᵥ (p - xStar) + rem := by
    rw [vmtocStep_sub_eq, henon_controlled_sub_eq_mulVec hxStar α β p]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.sub_apply, ctrlMatrix_mulVec,
        Matrix.cons_val_zero, rem, M, henonJacobian_def]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.sub_apply, ctrlMatrix_mulVec,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, rem, M, henonJacobian_def]
      ring
  have hlin_N : N (M *ᵥ (p - xStar)) ≤ ν * N (p - xStar) := by
    change ‖P.toEuclideanLin (WithLp.toLp 2 (M *ᵥ (p - xStar)))‖ ≤ _
    rw [toLp_mulVec_eq_toEuclideanLin]
    exact hP_contr (WithLp.toLp 2 (p - xStar))
  have hrem_norm : ‖rem‖ ≤ a * (1 - α) * ‖p - xStar‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i
    · have hp0 : |p 0 - xStar 0| ≤ ‖p - xStar‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (p - xStar) 0
      have hsq : (p 0 - xStar 0) ^ 2 ≤ ‖p - xStar‖ ^ 2 := by
        rw [← sq_abs (p 0 - xStar 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hp0 2
      change |rem 0| ≤ a * (1 - α) * ‖p - xStar‖ ^ 2
      simp only [rem, Matrix.cons_val_zero, abs_mul, abs_neg, abs_of_pos ha,
        abs_of_nonneg h1α, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg ha.le h1α)
    · change |rem 1| ≤ a * (1 - α) * ‖p - xStar‖ ^ 2
      simp only [rem, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero]
      positivity
  have hrem_N : N rem ≤ K * (N (p - xStar)) ^ 2 := by
    have hsq : ‖p - xStar‖ ^ 2 ≤ (C_lo * N (p - xStar)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hpi_le_N (p - xStar)) 2
    calc N rem ≤ C_hi * ‖rem‖ := hN_le rem
      _ ≤ C_hi * (a * (1 - α) * ‖p - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrem_norm hC_hi_pos.le
      _ ≤ C_hi * (a * (1 - α) * (C_lo * N (p - xStar)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (mul_nonneg ha.le h1α))
            hC_hi_pos.le
      _ = K * (N (p - xStar)) ^ 2 := by dsimp only [K]; ring
  have hN_add : N (M *ᵥ (p - xStar) + rem) ≤ N (M *ᵥ (p - xStar)) + N rem := by
    change ‖P.toEuclideanLin (WithLp.toLp 2 (M *ᵥ (p - xStar)) + WithLp.toLp 2 rem)‖ ≤ _
    rw [map_add]
    exact norm_add_le _ _
  rw [hdecomp]
  exact hN_add.trans (add_le_add hlin_N hrem_N)

/-- Concrete constant-control threshold bounds for `a = 7 / 5`, `b = 3 / 10`, and `β = 0`:
`5163 / 10000 < 1 - 1 / (2 * (7 / 5) * x* + 3 / 10) < 5164 / 10000`. -/
theorem henon_const_14_03_beta_zero_threshold :
    let xStar := henonEqPos (7 / 5) (3 / 10)
    let αStar : ℝ := 1 - 1 / (2 * (7 / 5) * xStar 0 + 3 / 10)
    (5163 / 10000 : ℝ) < αStar ∧ αStar < (5164 / 10000 : ℝ) := by
  dsimp only
  obtain ⟨hx_lo, hx_hi⟩ := henonEqPos_14_03_bounds
  have hden_lo :
      (206778 / 100000 : ℝ) < 2 * (7 / 5) * henonEqPos (7 / 5) (3 / 10) 0 + 3 / 10 := by
    linarith
  have hden_hi :
      2 * (7 / 5) * henonEqPos (7 / 5) (3 / 10) 0 + 3 / 10 < (2067808 / 1000000 : ℝ) := by
    linarith
  have hinv_hi :
      1 / (2 * (7 / 5) * henonEqPos (7 / 5) (3 / 10) 0 + 3 / 10) < (100000 / 206778 : ℝ) := by
    rw [one_div]
    exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr hden_lo |>.trans_eq (by norm_num)
  have hinv_lo :
      (1000000 / 2067808 : ℝ) < 1 / (2 * (7 / 5) * henonEqPos (7 / 5) (3 / 10) 0 + 3 / 10) := by
    rw [one_div]
    exact (inv_lt_inv₀ (by norm_num) (by linarith)).mpr hden_hi |>.trans_eq' (by norm_num)
  constructor <;> linarith

/-- Local asymptotic stability of `henonEqPos (7 / 5) (3 / 10)` under constant control `β = 0`
and any `α ∈ (5164 / 10000, 1)`. -/
theorem henon_const_14_03_beta_zero_stable {α : ℝ} (hα : α ∈ Set.Ioo (5164 / 10000 : ℝ) 1) :
    ∃ R > 0, IsAsymptoticallyStableInBall
      (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap (7 / 5) (3 / 10))
        (henonEqPos (7 / 5) (3 / 10)) (fun _ ↦ Matrix.diagonal ![α, 0]))
      (henonEqPos (7 / 5) (3 / 10)) R := by
  have hxStar := henonEqPos_fixed (a := 7 / 5) (b := 3 / 10) (by norm_num) (by norm_num)
  have hx0 := henonEqPos_zero_pos (a := 7 / 5) (b := 3 / 10) (by norm_num)
  have hthr := henon_const_14_03_beta_zero_threshold.2
  have hcond : 1 - α < 1 / (2 * (7 / 5) * henonEqPos (7 / 5) (3 / 10) 0 + (1 - 0) * (3 / 10)) := by
    linarith [hα.1]
  exact henon_const_vmtoc_locally_asymptoticallyStable (by norm_num) (by norm_num) hxStar hx0
    ⟨by linarith [hα.1], hα.2⟩ ⟨le_rfl, zero_lt_one⟩ hcond

/-- Concrete constant-control threshold bounds for `a = 7 / 5`, `b = 3 / 10`, and `β = 9 / 10`:
`4437 / 10000 < 1 - 1 / (2 * (7 / 5) * x* + (1 / 10) * (3 / 10)) < 4438 / 10000`. -/
theorem henon_const_14_03_beta_09_threshold :
    let xStar := henonEqPos (7 / 5) (3 / 10)
    let αStar : ℝ := 1 - 1 / (2 * (7 / 5) * xStar 0 + (1 / 10) * (3 / 10))
    (4437 / 10000 : ℝ) < αStar ∧ αStar < (4438 / 10000 : ℝ) := by
  dsimp only
  obtain ⟨hx_lo, hx_hi⟩ := henonEqPos_14_03_bounds
  have hden_lo :
      (179778 / 100000 : ℝ) <
        2 * (7 / 5) * henonEqPos (7 / 5) (3 / 10) 0 + (1 / 10) * (3 / 10) := by
    linarith
  have hden_hi :
      2 * (7 / 5) * henonEqPos (7 / 5) (3 / 10) 0 + (1 / 10) * (3 / 10) <
        (1797808 / 1000000 : ℝ) := by
    linarith
  have hinv_hi :
      1 / (2 * (7 / 5) * henonEqPos (7 / 5) (3 / 10) 0 + (1 / 10) * (3 / 10)) <
        (100000 / 179778 : ℝ) := by
    rw [one_div]
    exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr hden_lo |>.trans_eq (by norm_num)
  have hinv_lo :
      (1000000 / 1797808 : ℝ) <
        1 / (2 * (7 / 5) * henonEqPos (7 / 5) (3 / 10) 0 + (1 / 10) * (3 / 10)) := by
    rw [one_div]
    exact (inv_lt_inv₀ (by norm_num) (by linarith)).mpr hden_hi |>.trans_eq' (by norm_num)
  constructor <;> linarith

/-- Local asymptotic stability of `henonEqPos (7 / 5) (3 / 10)` under constant control
`β = 9 / 10` and any `α ∈ (4438 / 10000, 1)`. -/
theorem henon_const_14_03_beta_09_stable {α : ℝ} (hα : α ∈ Set.Ioo (4438 / 10000 : ℝ) 1) :
    ∃ R > 0, IsAsymptoticallyStableInBall
      (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap (7 / 5) (3 / 10))
        (henonEqPos (7 / 5) (3 / 10)) (fun _ ↦ Matrix.diagonal ![α, 9 / 10]))
      (henonEqPos (7 / 5) (3 / 10)) R := by
  have hxStar := henonEqPos_fixed (a := 7 / 5) (b := 3 / 10) (by norm_num) (by norm_num)
  have hx0 := henonEqPos_zero_pos (a := 7 / 5) (b := 3 / 10) (by norm_num)
  have hthr := henon_const_14_03_beta_09_threshold.2
  have hcond :
      1 - α <
        1 / (2 * (7 / 5) * henonEqPos (7 / 5) (3 / 10) 0 + (1 - 9 / 10) * (3 / 10)) := by
    linarith [hα.1]
  exact henon_const_vmtoc_locally_asymptoticallyStable (by norm_num) (by norm_num) hxStar hx0
    ⟨by linarith [hα.1], hα.2⟩ ⟨by norm_num, by norm_num⟩ hcond

end ConstantVMTOC

/-! ### 4. Section 2.3.1 — Variable VMTOC for Hénon -/

section VariableVMTOC

/-- Variable-control VMTOC stabilization for `henonMap a b` in the `ℓ_∞` norm (`Fin 2 → ℝ`):
if `(1 - αStar) * (a * (2 * |xStar 0| + R) + 1) ≤ νStar` and `(1 - βStar) * b ≤ νStar` with
`νStar ∈ (0, 1)`, then every diagonal control sequence `α n ∈ [αStar, 1)`, `β n ∈ [βStar, 1)`
makes `xStar` asymptotically stable in `Metric.ball xStar R`. -/
theorem henon_var_linfty_asymptoticallyStable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : henonMap a b xStar = xStar) {R αStar βStar νStar : ℝ}
    (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : (1 - αStar) * (a * (2 * |xStar 0| + R) + 1) ≤ νStar)
    (h2 : (1 - βStar) * b ≤ νStar)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ico αStar 1) (hβ : ∀ n, β n ∈ Set.Ico βStar 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap a b) xStar
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      xStar R := by
  refine isAsymptoticallyStableInBall_vmtoc hν fun n _ p hp ↦ ?_
  rw [henon_controlled_sub_eq_mulVec hxStar (α n) (β n) p]
  have hlin := linfty_mulVec_ctrlMatrix_le
    (-a * (1 - α n) * (p 0 + xStar 0)) (1 - α n) ((1 - β n) * b) (p - xStar)
  have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hα n).2.le
  have h1α_le : 1 - α n ≤ 1 - αStar := sub_le_sub_left (hα n).1 1
  have h1β : 0 ≤ 1 - β n := sub_nonneg.mpr (hβ n).2.le
  have h1β_le : 1 - β n ≤ 1 - βStar := sub_le_sub_left (hβ n).1 1
  have hsum_bd := henon_sum_abs_le_on_ball hp
  have hrow0 :
      |-a * (1 - α n) * (p 0 + xStar 0)| + |1 - α n| ≤ νStar := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_nonneg h1α]
    calc a * (1 - α n) * |p 0 + xStar 0| + (1 - α n)
        = (1 - α n) * (a * |p 0 + xStar 0| + 1) := by ring
      _ ≤ (1 - αStar) * (a * (2 * |xStar 0| + R) + 1) :=
          mul_le_mul h1α_le (by linarith [mul_le_mul_of_nonneg_left hsum_bd ha])
            (by positivity) (le_trans h1α h1α_le)
      _ ≤ νStar := h1
  have hrow1 : |(1 - β n) * b| ≤ νStar := by
    rw [abs_mul, abs_of_nonneg h1β, abs_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_right h1β_le hb).trans h2
  exact hlin.trans (mul_le_mul_of_nonneg_right (max_le hrow0 hrow1) (norm_nonneg _))

private lemma toLin_piLp_basisFun (p : ENNReal) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : PiLp p (fun _ : Fin 2 ↦ ℝ)) :
    Matrix.toLin (PiLp.basisFun p ℝ (Fin 2)) (PiLp.basisFun p ℝ (Fin 2)) M v =
      WithLp.toLp p (M *ᵥ v.ofLp) := by
  rw [Matrix.toLin_apply]
  apply (WithLp.equiv p (Fin 2 → ℝ)).injective
  ext i
  fin_cases i <;> simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]

private lemma piLp_ball_zero_sum_le {p : ENNReal} [Fact (1 ≤ p)] {xStar : Fin 2 → ℝ} {R : ℝ}
    {x : PiLp p (fun _ : Fin 2 ↦ ℝ)} (hx : x ∈ Metric.ball (WithLp.toLp p xStar) R) :
    |x.ofLp 0 + xStar 0| ≤ 2 * |xStar 0| + R := by
  have hx0 : |x.ofLp 0 - xStar 0| < R := by
    have hnorm : |x.ofLp 0 - xStar 0| ≤ ‖x - WithLp.toLp p xStar‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le (x - WithLp.toLp p xStar) 0
    exact hnorm.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  have h2 : |2 * xStar 0| = 2 * |xStar 0| := by simp [abs_mul]
  calc |x.ofLp 0 + xStar 0|
      = |(x.ofLp 0 - xStar 0) + 2 * xStar 0| := by ring_nf
    _ ≤ |x.ofLp 0 - xStar 0| + |2 * xStar 0| := abs_add_le _ _
    _ = |x.ofLp 0 - xStar 0| + 2 * |xStar 0| := by rw [h2]
    _ ≤ R + 2 * |xStar 0| := by linarith
    _ = 2 * |xStar 0| + R := by ring

/-- Variable-control VMTOC stabilization for `henonMap a b` in the `ℓ_1` norm
(`PiLp 1 (fun _ : Fin 2 ↦ ℝ)`): if `(1 - αStar) * a * (2 * |xStar 0| + R) + (1 - βStar) * b ≤ νStar`
and `1 - αStar ≤ νStar` with `νStar ∈ (0, 1)`, then every diagonal control sequence
`α n ∈ [αStar, 1)`, `β n ∈ [βStar, 1)` makes `WithLp.toLp 1 xStar` asymptotically stable in
`Metric.ball (WithLp.toLp 1 xStar) R`. -/
theorem henon_var_l1_asymptoticallyStable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : henonMap a b xStar = xStar) {R αStar βStar νStar : ℝ}
    (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : (1 - αStar) * a * (2 * |xStar 0| + R) + (1 - βStar) * b ≤ νStar)
    (h2 : 1 - αStar ≤ νStar)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ico αStar 1) (hβ : ∀ n, β n ∈ Set.Ico βStar 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x ↦ WithLp.toLp 1 (henonMap a b x.ofLp)) (WithLp.toLp 1 xStar)
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 1 xStar) R := by
  refine isAsymptoticallyStableInBall_vmtoc hν fun n _ x hx ↦ ?_
  rw [toLin_piLp_basisFun]
  have hmul :
      (1 - Matrix.diagonal ![α n, β n]) *ᵥ (henonMap a b x.ofLp - xStar) =
        ctrlMatrix (-a * (1 - α n) * (x.ofLp 0 + xStar 0)) (1 - α n) ((1 - β n) * b) *ᵥ
          (x - WithLp.toLp 1 xStar).ofLp := by
    have hc := henon_controlled_sub_eq_mulVec hxStar (α n) (β n) x.ofLp
    rwa [Matrix.toLin_eq_toLin', Matrix.toLin'_apply] at hc
  change ‖WithLp.toLp 1 ((1 - Matrix.diagonal ![α n, β n]) *ᵥ (henonMap a b x.ofLp - xStar))‖ ≤ _
  rw [hmul]
  have hlin := l1_mulVec_ctrlMatrix_le
    (-a * (1 - α n) * (x.ofLp 0 + xStar 0)) (1 - α n) ((1 - β n) * b) (x - WithLp.toLp 1 xStar)
  have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hα n).2.le
  have h1α_le : 1 - α n ≤ 1 - αStar := sub_le_sub_left (hα n).1 1
  have h1β : 0 ≤ 1 - β n := sub_nonneg.mpr (hβ n).2.le
  have h1β_le : 1 - β n ≤ 1 - βStar := sub_le_sub_left (hβ n).1 1
  have hsum_bd := piLp_ball_zero_sum_le hx
  have hcol0 :
      |-a * (1 - α n) * (x.ofLp 0 + xStar 0)| + |(1 - β n) * b| ≤ νStar := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_nonneg h1α,
      abs_mul, abs_of_nonneg h1β, abs_of_nonneg hb]
    have ht1 :
        a * (1 - α n) * |x.ofLp 0 + xStar 0| ≤ (1 - αStar) * a * (2 * |xStar 0| + R) := by
      calc a * (1 - α n) * |x.ofLp 0 + xStar 0|
          = (1 - α n) * a * |x.ofLp 0 + xStar 0| := by ring
        _ ≤ (1 - αStar) * a * (2 * |xStar 0| + R) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1α_le ha) hsum_bd (abs_nonneg _)
              (mul_nonneg (le_trans h1α h1α_le) ha)
    have ht2 : (1 - β n) * b ≤ (1 - βStar) * b := mul_le_mul_of_nonneg_right h1β_le hb
    linarith
  have hcol1 : |1 - α n| ≤ νStar := by
    rw [abs_of_nonneg h1α]
    exact h1α_le.trans h2
  exact hlin.trans (mul_le_mul_of_nonneg_right (max_le hcol0 hcol1) (norm_nonneg _))

/-- Variable-control VMTOC stabilization for `henonMap a b` in the `ℓ_2` spectral norm
(`EuclideanSpace ℝ (Fin 2)`): if `((1 - βStar) * b) ^ 2 < 1` and
`(1 - αStar) ^ 2 * ((a * (2 * |xStar 0| + R)) ^ 2 + 1 - ((1 - βStar) * b) ^ 2) <
  1 - ((1 - βStar) * b) ^ 2`, then every diagonal control sequence `α n ∈ [αStar, 1)`,
`β n ∈ [βStar, 1)` makes `WithLp.toLp 2 xStar` asymptotically stable in
`Metric.ball (WithLp.toLp 2 xStar) R`. -/
theorem henon_var_l2_asymptoticallyStable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : henonMap a b xStar = xStar) {R αStar βStar : ℝ}
    (hb_lt : ((1 - βStar) * b) ^ 2 < 1)
    (hα_lt :
      (1 - αStar) ^ 2 * ((a * (2 * |xStar 0| + R)) ^ 2 + 1 - ((1 - βStar) * b) ^ 2) <
        1 - ((1 - βStar) * b) ^ 2)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ico αStar 1) (hβ : ∀ n, β n ∈ Set.Ico βStar 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun x ↦ WithLp.toLp 2 (henonMap a b x.ofLp)) (WithLp.toLp 2 xStar)
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 2 xStar) R := by
  let C : ℝ := a * (2 * |xStar 0| + R)
  obtain ⟨ν, hν, hop⟩ := exists_l2_opNorm_ctrlMatrix_lt_one (c := C) hb_lt hα_lt
  let BStar : Matrix (Fin 2) (Fin 2) ℝ := ctrlMatrix (C * (1 - αStar)) (1 - αStar) ((1 - βStar) * b)
  refine isAsymptoticallyStableInBall_vmtoc hν fun n _ x hx ↦ ?_
  rw [EuclideanSpace.basisFun_toBasis, toLin_piLp_basisFun]
  have hmul :
      (1 - Matrix.diagonal ![α n, β n]) *ᵥ (henonMap a b x.ofLp - xStar) =
        ctrlMatrix (-a * (1 - α n) * (x.ofLp 0 + xStar 0)) (1 - α n) ((1 - β n) * b) *ᵥ
          (x - WithLp.toLp 2 xStar).ofLp := by
    have hc := henon_controlled_sub_eq_mulVec hxStar (α n) (β n) x.ofLp
    rwa [Matrix.toLin_eq_toLin', Matrix.toLin'_apply] at hc
  change ‖WithLp.toLp 2 ((1 - Matrix.diagonal ![α n, β n]) *ᵥ (henonMap a b x.ofLp - xStar))‖ ≤ _
  rw [hmul]
  set v : EuclideanSpace ℝ (Fin 2) := x - WithLp.toLp 2 xStar
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![|v 0|, |v 1|]
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [w, Real.norm_eq_abs]
    nlinarith [norm_nonneg w, norm_nonneg v]
  let u : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (ctrlMatrix (-a * (1 - α n) * (x.ofLp 0 + xStar 0)) (1 - α n)
      ((1 - β n) * b) *ᵥ v.ofLp)
  have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hα n).2.le
  have h1α_le : 1 - α n ≤ 1 - αStar := sub_le_sub_left (hα n).1 1
  have h1β : 0 ≤ 1 - β n := sub_nonneg.mpr (hβ n).2.le
  have h1β_le : 1 - β n ≤ 1 - βStar := sub_le_sub_left (hβ n).1 1
  have hsum_bd := piLp_ball_zero_sum_le hx
  have hu0 : |u 0| ≤ BStar.toEuclideanLin w 0 := by
    have hval : BStar.toEuclideanLin w 0 =
        C * (1 - αStar) * |v 0| + (1 - αStar) * |v 1| := by
      simp [BStar, w, Matrix.toLpLin_apply, ctrlMatrix_mulVec]
    rw [hval]
    have habs : |u 0| = |-a * (1 - α n) * (x.ofLp 0 + xStar 0) * v 0 + (1 - α n) * v 1| := by
      simp [u, ctrlMatrix_mulVec]
    rw [habs]
    calc |-a * (1 - α n) * (x.ofLp 0 + xStar 0) * v 0 + (1 - α n) * v 1|
        ≤ |-a * (1 - α n) * (x.ofLp 0 + xStar 0) * v 0| + |(1 - α n) * v 1| := abs_add_le _ _
      _ = a * |x.ofLp 0 + xStar 0| * (1 - α n) * |v 0| + (1 - α n) * |v 1| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_nonneg h1α,
            abs_mul, abs_of_nonneg h1α]
          ring
      _ ≤ C * (1 - αStar) * |v 0| + (1 - αStar) * |v 1| := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right h1α_le (abs_nonneg _))
          have h1 : a * |x.ofLp 0 + xStar 0| * (1 - α n) ≤ C * (1 - αStar) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum_bd ha) h1α_le h1α
              (mul_nonneg ha (le_trans (abs_nonneg _) hsum_bd))
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hu1 : |u 1| ≤ BStar.toEuclideanLin w 1 := by
    have hval : BStar.toEuclideanLin w 1 = (1 - βStar) * b * |v 0| := by
      simp [BStar, w, Matrix.toLpLin_apply, ctrlMatrix_mulVec]
    rw [hval]
    have habs : |u 1| = |(1 - β n) * b * v 0| := by
      simp [u, ctrlMatrix_mulVec]
    rw [habs, abs_mul, abs_mul, abs_of_nonneg h1β, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1β_le hb) (abs_nonneg _)
  have hu_le : ‖u‖ ≤ ‖BStar.toEuclideanLin w‖ := by
    have hsq : ‖u‖ ^ 2 ≤ ‖BStar.toEuclideanLin w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0sq : (u 0) ^ 2 ≤ (BStar.toEuclideanLin w 0) ^ 2 := by
        rw [← sq_abs (u 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hu0 2
      have h1sq : (u 1) ^ 2 ≤ (BStar.toEuclideanLin w 1) ^ 2 := by
        rw [← sq_abs (u 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hu1 2
      linarith
    nlinarith [norm_nonneg u, norm_nonneg (BStar.toEuclideanLin w)]
  have hB_op : ‖BStar.toEuclideanLin w‖ ≤ ν * ‖w‖ := by
    open scoped Matrix.Norms.L2Operator in
    have h1 : ‖BStar.toEuclideanLin w‖ ≤ ‖BStar‖ * ‖w‖ := by
      change ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (BStar *ᵥ w.ofLp)‖ ≤ ‖BStar‖ * ‖w‖
      exact Matrix.l2_opNorm_mulVec BStar w
    exact h1.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg w))
  calc ‖u‖ ≤ ‖BStar.toEuclideanLin w‖ := hu_le
    _ ≤ ν * ‖w‖ := hB_op
    _ = ν * ‖v‖ := by rw [hw_norm]

/-- Lipschitz constant on `Metric.ball (b.equivFun.symm xStar) R` for `henonMap a bParam`
transferred to an arbitrary 2-dimensional real normed space `E` via basis `b`. -/
def henonLipConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) (a bParam : ℝ) (xStar : Fin 2 → ℝ) (R : ℝ) : ℝ :=
  (∑ i : Fin 2, ‖b i‖) *
    max (|a| * (2 * |xStar 0| + ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖ * max R 0) + 1) |bParam| *
    ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖

/-- Definitional expansion of `henonLipConst`. -/
theorem henonLipConst_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) (a bParam : ℝ) (xStar : Fin 2 → ℝ) (R : ℝ) :
    henonLipConst b a bParam xStar R =
      (∑ i : Fin 2, ‖b i‖) *
        max (|a| * (2 * |xStar 0| + ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖ * max R 0) + 1)
          |bParam| *
        ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖ :=
  rfl

/-- Local Lipschitz bound for the Hénon map in an arbitrary norm on `E` with basis `b`. -/
theorem henon_arbitrary_norm_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) {a bParam : ℝ} {xStar : Fin 2 → ℝ}
    (hxStar : henonMap a bParam xStar = xStar) (R : ℝ) :
    let F : E → E := fun x ↦ b.equivFun.symm (henonMap a bParam (b.equivFun x))
    let xStarE : E := b.equivFun.symm xStar
    ∀ x ∈ Metric.ball xStarE R,
      ‖F x - xStarE‖ ≤ henonLipConst b a bParam xStar R * ‖x - xStarE‖ := by
  intro F xStarE x hx
  let C_fwd : ℝ := ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖
  let C_bwd : ℝ := ∑ i : Fin 2, ‖b i‖
  let p : Fin 2 → ℝ := b.equivFun x
  have hsub_eq : p - xStar = b.equivFunL (x - xStarE) := by
    rw [map_sub]
    change p - xStar = b.equivFun x - b.equivFun (b.equivFun.symm xStar)
    rw [b.equivFun.apply_symm_apply]
  have hp_norm : ‖p - xStar‖ ≤ C_fwd * ‖x - xStarE‖ := by
    rw [hsub_eq]
    exact ContinuousLinearMap.le_opNorm (b.equivFunL : E →L[ℝ] Fin 2 → ℝ) (x - xStarE)
  have hx_lt : ‖x - xStarE‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hp0_bd : |p 0 + xStar 0| ≤ 2 * |xStar 0| + C_fwd * max R 0 := by
    have h0 : |p 0 - xStar 0| ≤ ‖p - xStar‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (p - xStar) 0
    have h1 : |p 0 - xStar 0| ≤ C_fwd * max R 0 :=
      h0.trans (hp_norm.trans (mul_le_mul_of_nonneg_left (hx_lt.le.trans (le_max_left R 0))
        (norm_nonneg _)))
    have h2 : |2 * xStar 0| = 2 * |xStar 0| := by simp [abs_mul]
    calc |p 0 + xStar 0|
        = |(p 0 - xStar 0) + 2 * xStar 0| := by ring_nf
      _ ≤ |p 0 - xStar 0| + |2 * xStar 0| := abs_add_le _ _
      _ = |p 0 - xStar 0| + 2 * |xStar 0| := by rw [h2]
      _ ≤ C_fwd * max R 0 + 2 * |xStar 0| := by linarith
      _ = 2 * |xStar 0| + C_fwd * max R 0 := by ring
  have hctrl := linfty_mulVec_ctrlMatrix_le (-a * (p 0 + xStar 0)) 1 bParam (p - xStar)
  have hrow0 : |-a * (p 0 + xStar 0)| + |(1 : ℝ)| ≤
      |a| * (2 * |xStar 0| + C_fwd * max R 0) + 1 := by
    rw [abs_mul, abs_neg, abs_one]
    linarith [mul_le_mul_of_nonneg_left hp0_bd (abs_nonneg a)]
  have hmat_le :
      max (|-a * (p 0 + xStar 0)| + |(1 : ℝ)|) |bParam| ≤
        max (|a| * (2 * |xStar 0| + C_fwd * max R 0) + 1) |bParam| :=
    max_le_max hrow0 le_rfl
  have hpi_map :
      ‖henonMap a bParam p - xStar‖ ≤
        max (|a| * (2 * |xStar 0| + C_fwd * max R 0) + 1) |bParam| * (C_fwd * ‖x - xStarE‖) := by
    rw [henonMap_sub_eq_mulVec hxStar p]
    refine hctrl.trans ?_
    exact mul_le_mul hmat_le hp_norm (norm_nonneg _)
      (le_max_of_le_right (abs_nonneg bParam))
  have hbwd_le : ∀ u : Fin 2 → ℝ, ‖b.equivFun.symm u‖ ≤ C_bwd * ‖u‖ := fun u ↦ by
    rw [Module.Basis.equivFun_symm_apply]
    calc ‖∑ i : Fin 2, u i • b i‖
        ≤ ∑ i : Fin 2, ‖u i • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 2, |u i| * ‖b i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin 2, ‖u‖ * ‖b i‖ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i)
              (norm_nonneg _)
      _ = C_bwd * ‖u‖ := by
          rw [← Finset.mul_sum]
          ring
  calc ‖F x - xStarE‖
      = ‖b.equivFun.symm (henonMap a bParam p - xStar)‖ := by
        dsimp only [F, p, xStarE]
        rw [← map_sub]
    _ ≤ C_bwd * ‖henonMap a bParam p - xStar‖ := hbwd_le _
    _ ≤ C_bwd * (max (|a| * (2 * |xStar 0| + C_fwd * max R 0) + 1) |bParam| *
          (C_fwd * ‖x - xStarE‖)) :=
        mul_le_mul_of_nonneg_left hpi_map (Finset.sum_nonneg fun i _ ↦ norm_nonneg (b i))
    _ = henonLipConst b a bParam xStar R * ‖x - xStarE‖ := by
        rw [henonLipConst_def]
        dsimp only [C_bwd, C_fwd]
        ring

/-- Explicit variable-control threshold `α* ∈ [0, 1)` for the Hénon map in an arbitrary
normed 2D space `(E, b)` using the basis-uniform diagonal bound from
`exists_pos_norm_toLin_diagonal_le`. -/
def henonVarThreshold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) (a bParam : ℝ) (xStar : Fin 2 → ℝ) (R : ℝ) : ℝ :=
  let C := (exists_pos_norm_toLin_diagonal_le b).choose
  1 - (1 / 2 : ℝ) / max 1 (C * henonLipConst b a bParam xStar R)

/-- Definitional formula for `henonVarThreshold`. -/
theorem henonVarThreshold_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) (a bParam : ℝ) (xStar : Fin 2 → ℝ) (R : ℝ) :
    henonVarThreshold b a bParam xStar R =
      let C := (exists_pos_norm_toLin_diagonal_le b).choose
      1 - (1 / 2 : ℝ) / max 1 (C * henonLipConst b a bParam xStar R) :=
  rfl

/-- `henonVarThreshold b a bParam xStar R` lies in `[0, 1)`. -/
theorem henonVarThreshold_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) (a bParam : ℝ) (xStar : Fin 2 → ℝ) (R : ℝ) :
    henonVarThreshold b a bParam xStar R ∈ Set.Ico (0 : ℝ) 1 := by
  rw [henonVarThreshold_def]
  dsimp only
  set C := (exists_pos_norm_toLin_diagonal_le b).choose
  set M := max 1 (C * henonLipConst b a bParam xStar R)
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  have hdiv_pos : 0 < (1 / 2 : ℝ) / M := div_pos (by norm_num) hM_pos
  have hdiv_le : (1 / 2 : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
  exact ⟨sub_nonneg.mpr hdiv_le, sub_lt_self 1 hdiv_pos⟩

/-- Explicit-threshold variable VMTOC stabilization for the Hénon map in an arbitrary 2D norm:
for any `α n, β n ∈ [henonVarThreshold b a bParam xStar R, 1)`, `b.equivFun.symm xStar` is
asymptotically stable in `Metric.ball (b.equivFun.symm xStar) R`. -/
theorem prop_henon_threshold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) {a bParam : ℝ} {xStar : Fin 2 → ℝ}
    (hxStar : henonMap a bParam xStar = xStar) (R : ℝ)
    (α β : ℕ → ℝ)
    (hα : ∀ n, α n ∈ Set.Ico (henonVarThreshold b a bParam xStar R) 1)
    (hβ : ∀ n, β n ∈ Set.Ico (henonVarThreshold b a bParam xStar R) 1) :
    let F : E → E := fun x ↦ b.equivFun.symm (henonMap a bParam (b.equivFun x))
    let xStarE : E := b.equivFun.symm xStar
    IsAsymptoticallyStableInBall
      (vmtocOrbit b F xStarE (fun n ↦ Matrix.diagonal ![α n, β n])) xStarE R := by
  dsimp only
  let C := (exists_pos_norm_toLin_diagonal_le b).choose
  obtain ⟨hC_pos, hC_le⟩ := (exists_pos_norm_toLin_diagonal_le b).choose_spec
  let L := henonLipConst b a bParam xStar R
  have hL_nonneg : 0 ≤ L := by
    dsimp only [L]
    rw [henonLipConst_def]
    have hsum : 0 ≤ ∑ i : Fin 2, ‖b i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (b i)
    have hmax : 0 ≤ max (|a| * (2 * |xStar 0| + ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖ * max R 0) + 1)
        |bParam| := le_max_of_le_right (abs_nonneg bParam)
    exact mul_nonneg (mul_nonneg hsum hmax) (norm_nonneg _)
  let M : ℝ := max 1 (C * L)
  have hM_ge : 1 ≤ M := le_max_left 1 (C * L)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  have hgap_eq : 1 - henonVarThreshold b a bParam xStar R = (1 / 2 : ℝ) / M := by
    rw [henonVarThreshold_def]
    dsimp only
    ring
  have hLip := henon_arbitrary_norm_lipschitz b hxStar R
  have hν : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  refine isAsymptoticallyStableInBall_vmtoc hν fun n _ x hx ↦ ?_
  have hd_eq :
      (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal ![α n, β n] =
        Matrix.diagonal fun i ↦ 1 - ![α n, β n] i := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  rw [hd_eq]
  have hd_bd : ∀ i : Fin 2, |1 - ![α n, β n] i| ≤ (1 / 2 : ℝ) / M := fun i ↦ by
    fin_cases i
    · have h0 := hα n
      change |1 - α n| ≤ (1 / 2 : ℝ) / M
      rw [abs_of_nonneg (sub_nonneg.mpr h0.2.le), ← hgap_eq]
      exact sub_le_sub_left h0.1 1
    · have h1 := hβ n
      change |1 - β n| ≤ (1 / 2 : ℝ) / M
      rw [abs_of_nonneg (sub_nonneg.mpr h1.2.le), ← hgap_eq]
      exact sub_le_sub_left h1.1 1
  have hdiag := hC_le (fun i ↦ 1 - ![α n, β n] i) ((1 / 2 : ℝ) / M) (by positivity) hd_bd
    (b.equivFun.symm (henonMap a bParam (b.equivFun x)) - b.equivFun.symm xStar)
  have hCLM : C * L / M ≤ 1 := (div_le_one hM_pos).mpr (le_max_right 1 (C * L))
  calc ‖Matrix.toLin b b (Matrix.diagonal fun i ↦ 1 - ![α n, β n] i)
          (b.equivFun.symm (henonMap a bParam (b.equivFun x)) - b.equivFun.symm xStar)‖
      ≤ C * ((1 / 2 : ℝ) / M) *
          ‖b.equivFun.symm (henonMap a bParam (b.equivFun x)) - b.equivFun.symm xStar‖ := hdiag
    _ ≤ C * ((1 / 2 : ℝ) / M) * (L * ‖x - b.equivFun.symm xStar‖) :=
        mul_le_mul_of_nonneg_left (hLip x hx) (by positivity)
    _ = (1 / 2 : ℝ) * (C * L / M) * ‖x - b.equivFun.symm xStar‖ := by ring
    _ ≤ (1 / 2 : ℝ) * 1 * ‖x - b.equivFun.symm xStar‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCLM (by norm_num)) (norm_nonneg _)
    _ = (1 / 2 : ℝ) * ‖x - b.equivFun.symm xStar‖ := by ring

/-- Variable-control stabilization of the Hénon map in an arbitrary norm on a 2D real normed space
`(E, b)`: for any equilibrium `xStar` and any radius `R`, there exist thresholds
`αStar, βStar ∈ [0, 1)` such that for all `α n ∈ (αStar, 1)` and `β n ∈ (βStar, 1)`, the
controlled orbit is asymptotically stable in `Metric.ball (b.equivFun.symm xStar) R` and
converges to `b.equivFun.symm xStar`. -/
theorem prop_henon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) {a bParam : ℝ} {xStar : Fin 2 → ℝ}
    (hxStar : henonMap a bParam xStar = xStar) (R : ℝ) :
    let F : E → E := fun x ↦ b.equivFun.symm (henonMap a bParam (b.equivFun x))
    let xStarE : E := b.equivFun.symm xStar
    ∃ αStar ∈ Set.Ico (0 : ℝ) 1, ∃ βStar ∈ Set.Ico (0 : ℝ) 1,
      ∀ (α β : ℕ → ℝ), (∀ n, α n ∈ Set.Ioo αStar 1) → (∀ n, β n ∈ Set.Ioo βStar 1) →
        IsAsymptoticallyStableInBall
          (vmtocOrbit b F xStarE (fun n ↦ Matrix.diagonal ![α n, β n])) xStarE R ∧
        ∀ x₀ ∈ Metric.ball xStarE R,
          Filter.Tendsto
            (vmtocOrbit b F xStarE (fun n ↦ Matrix.diagonal ![α n, β n]) x₀)
            Filter.atTop (nhds xStarE) := by
  let t := henonVarThreshold b a bParam xStar R
  have ht := henonVarThreshold_mem b a bParam xStar R
  refine ⟨t, ht, t, ht, fun α β hα hβ ↦ ?_⟩
  have hstab := prop_henon_threshold b hxStar R α β
    (fun n ↦ Set.Ioo_subset_Ico_self (hα n)) (fun n ↦ Set.Ioo_subset_Ico_self (hβ n))
  exact ⟨hstab, ((isAsymptoticallyStableInBall_iff _ _ _).mp hstab).2⟩

private lemma henon_14_03_linfty_aux {αStar νStar R : ℝ}
    (h1 : (1 - αStar) * ((7 / 5 : ℝ) * (2 * (63136 / 100000 : ℝ) + R) + 1) ≤ νStar)
    (h2 : (1 - (0 : ℝ)) * (3 / 10 : ℝ) ≤ νStar) (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ico αStar 1) (hβ : ∀ n, β n ∈ Set.Ico (0 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap (7 / 5) (3 / 10))
        (henonEqPos (7 / 5) (3 / 10)) (fun n ↦ Matrix.diagonal ![α n, β n]))
      (henonEqPos (7 / 5) (3 / 10)) R := by
  have hxStar := henonEqPos_fixed (a := 7 / 5) (b := 3 / 10) (by norm_num) (by norm_num)
  have hx0_pos := henonEqPos_zero_pos (a := 7 / 5) (b := 3 / 10) (by norm_num)
  have hx0_hi := henonEqPos_14_03_bounds.2
  have h1α : 0 ≤ 1 - αStar := sub_nonneg.mpr ((hα 0).1.trans_lt (hα 0).2).le
  have h1' :
      (1 - αStar) * ((7 / 5 : ℝ) * (2 * |henonEqPos (7 / 5) (3 / 10) 0| + R) + 1) ≤ νStar := by
    rw [abs_of_pos hx0_pos]
    calc (1 - αStar) * ((7 / 5 : ℝ) * (2 * henonEqPos (7 / 5) (3 / 10) 0 + R) + 1)
        ≤ (1 - αStar) * ((7 / 5 : ℝ) * (2 * (63136 / 100000 : ℝ) + R) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ h1α
          linarith
      _ ≤ νStar := h1
  exact henon_var_linfty_asymptoticallyStable (by norm_num) (by norm_num) hxStar hν h1' h2 hα hβ

/-- Concrete `ℓ_∞` variable-control stabilization for `a = 7 / 5`, `b = 3 / 10`, `R = 1 / 100`
with `α n ∈ [641 / 1000, 1)` and arbitrary `β n ∈ [0, 1)`. -/
theorem henon_var_14_03_linfty_R001 {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ico (641 / 1000 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Ico (0 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap (7 / 5) (3 / 10))
        (henonEqPos (7 / 5) (3 / 10)) (fun n ↦ Matrix.diagonal ![α n, β n]))
      (henonEqPos (7 / 5) (3 / 10)) (1 / 100) :=
  henon_14_03_linfty_aux (νStar := 999 / 1000) (by norm_num) (by norm_num) (by norm_num) hα hβ

/-- Concrete `ℓ_∞` variable-control stabilization for `a = 7 / 5`, `b = 3 / 10`, `R = 36 / 100`
with `α n ∈ [695 / 1000, 1)` and arbitrary `β n ∈ [0, 1)`. -/
theorem henon_var_14_03_linfty_R036 {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ico (695 / 1000 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Ico (0 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (henonMap (7 / 5) (3 / 10))
        (henonEqPos (7 / 5) (3 / 10)) (fun n ↦ Matrix.diagonal ![α n, β n]))
      (henonEqPos (7 / 5) (3 / 10)) (36 / 100) :=
  henon_14_03_linfty_aux (νStar := 999 / 1000) (by norm_num) (by norm_num) (by norm_num) hα hβ

private lemma henon_14_03_l1_aux {αStar βStar νStar R : ℝ}
    (h1 : (1 - αStar) * (7 / 5 : ℝ) * (2 * (63136 / 100000 : ℝ) + R) +
      (1 - βStar) * (3 / 10 : ℝ) ≤ νStar)
    (h2 : 1 - αStar ≤ νStar) (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ico αStar 1) (hβ : ∀ n, β n ∈ Set.Ico βStar 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x ↦ WithLp.toLp 1 (henonMap (7 / 5) (3 / 10) x.ofLp))
        (WithLp.toLp 1 (henonEqPos (7 / 5) (3 / 10)))
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 1 (henonEqPos (7 / 5) (3 / 10))) R := by
  have hxStar := henonEqPos_fixed (a := 7 / 5) (b := 3 / 10) (by norm_num) (by norm_num)
  have hx0_pos := henonEqPos_zero_pos (a := 7 / 5) (b := 3 / 10) (by norm_num)
  have hx0_hi := henonEqPos_14_03_bounds.2
  have h1α : 0 ≤ 1 - αStar := sub_nonneg.mpr ((hα 0).1.trans_lt (hα 0).2).le
  have h1' :
      (1 - αStar) * (7 / 5 : ℝ) * (2 * |henonEqPos (7 / 5) (3 / 10) 0| + R) +
        (1 - βStar) * (3 / 10 : ℝ) ≤ νStar := by
    rw [abs_of_pos hx0_pos]
    calc (1 - αStar) * (7 / 5 : ℝ) * (2 * henonEqPos (7 / 5) (3 / 10) 0 + R) +
          (1 - βStar) * (3 / 10 : ℝ)
        ≤ (1 - αStar) * (7 / 5 : ℝ) * (2 * (63136 / 100000 : ℝ) + R) +
            (1 - βStar) * (3 / 10 : ℝ) := by
          have hle :
              (1 - αStar) * (7 / 5 : ℝ) * (2 * henonEqPos (7 / 5) (3 / 10) 0 + R) ≤
                (1 - αStar) * (7 / 5 : ℝ) * (2 * (63136 / 100000 : ℝ) + R) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h1α (by norm_num))
          linarith
      _ ≤ νStar := h1
  exact henon_var_l1_asymptoticallyStable (by norm_num) (by norm_num) hxStar hν h1' h2 hα hβ

/-- Concrete `ℓ_1` variable-control stabilization for `a = 7 / 5`, `b = 3 / 10`, `R = 1 / 100`,
`α n ∈ [608 / 1000, 1)`, and `β n ∈ [0, 1)`. -/
theorem henon_var_14_03_l1_R001_beta0 {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ico (608 / 1000 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Ico (0 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x ↦ WithLp.toLp 1 (henonMap (7 / 5) (3 / 10) x.ofLp))
        (WithLp.toLp 1 (henonEqPos (7 / 5) (3 / 10)))
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 1 (henonEqPos (7 / 5) (3 / 10))) (1 / 100) :=
  henon_14_03_l1_aux (νStar := 999 / 1000) (by norm_num) (by norm_num) (by norm_num) hα hβ

/-- Concrete `ℓ_1` variable-control stabilization for `a = 7 / 5`, `b = 3 / 10`, `R = 1 / 100`,
`α n ∈ [456 / 1000, 1)`, and `β n ∈ [9 / 10, 1)`. -/
theorem henon_var_14_03_l1_R001_beta09 {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ico (456 / 1000 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Ico (9 / 10 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x ↦ WithLp.toLp 1 (henonMap (7 / 5) (3 / 10) x.ofLp))
        (WithLp.toLp 1 (henonEqPos (7 / 5) (3 / 10)))
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 1 (henonEqPos (7 / 5) (3 / 10))) (1 / 100) :=
  henon_14_03_l1_aux (νStar := 9995 / 10000) (by norm_num) (by norm_num) (by norm_num) hα hβ

/-- Concrete `ℓ_1` variable-control stabilization for `a = 7 / 5`, `b = 3 / 10`, `R = 36 / 100`,
`α n ∈ [692 / 1000, 1)`, and `β n ∈ [0, 1)`. -/
theorem henon_var_14_03_l1_R036_beta0 {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ico (692 / 1000 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Ico (0 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x ↦ WithLp.toLp 1 (henonMap (7 / 5) (3 / 10) x.ofLp))
        (WithLp.toLp 1 (henonEqPos (7 / 5) (3 / 10)))
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 1 (henonEqPos (7 / 5) (3 / 10))) (36 / 100) :=
  henon_14_03_l1_aux (νStar := 9998 / 10000) (by norm_num) (by norm_num) (by norm_num) hα hβ

/-- Concrete `ℓ_1` variable-control stabilization for `a = 7 / 5`, `b = 3 / 10`, `R = 36 / 100`,
`α n ∈ [574 / 1000, 1)`, and `β n ∈ [9 / 10, 1)`. -/
theorem henon_var_14_03_l1_R036_beta09 {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ico (574 / 1000 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Ico (9 / 10 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x ↦ WithLp.toLp 1 (henonMap (7 / 5) (3 / 10) x.ofLp))
        (WithLp.toLp 1 (henonEqPos (7 / 5) (3 / 10)))
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 1 (henonEqPos (7 / 5) (3 / 10))) (36 / 100) :=
  henon_14_03_l1_aux (νStar := 999 / 1000) (by norm_num) (by norm_num) (by norm_num) hα hβ

private lemma henon_14_03_l2_aux {αStar βStar R : ℝ} (hR : 0 ≤ R)
    (hb_lt : ((1 - βStar) * (3 / 10 : ℝ)) ^ 2 < 1)
    (hα_lt :
      (1 - αStar) ^ 2 *
          (((7 / 5 : ℝ) * (2 * (63136 / 100000 : ℝ) + R)) ^ 2 + 1 -
            ((1 - βStar) * (3 / 10 : ℝ)) ^ 2) <
        1 - ((1 - βStar) * (3 / 10 : ℝ)) ^ 2)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ico αStar 1) (hβ : ∀ n, β n ∈ Set.Ico βStar 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun x ↦ WithLp.toLp 2 (henonMap (7 / 5) (3 / 10) x.ofLp))
        (WithLp.toLp 2 (henonEqPos (7 / 5) (3 / 10)))
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 2 (henonEqPos (7 / 5) (3 / 10))) R := by
  have hxStar := henonEqPos_fixed (a := 7 / 5) (b := 3 / 10) (by norm_num) (by norm_num)
  have hx0_pos := henonEqPos_zero_pos (a := 7 / 5) (b := 3 / 10) (by norm_num)
  have hx0_hi := henonEqPos_14_03_bounds.2
  have hlin_le :
      (7 / 5 : ℝ) * (2 * |henonEqPos (7 / 5) (3 / 10) 0| + R) ≤
        (7 / 5 : ℝ) * (2 * (63136 / 100000 : ℝ) + R) := by
    rw [abs_of_pos hx0_pos]
    linarith
  have hsq_le :
      ((7 / 5 : ℝ) * (2 * |henonEqPos (7 / 5) (3 / 10) 0| + R)) ^ 2 ≤
        ((7 / 5 : ℝ) * (2 * (63136 / 100000 : ℝ) + R)) ^ 2 :=
    pow_le_pow_left₀ (by rw [abs_of_pos hx0_pos]; positivity) hlin_le 2
  have hα_lt' :
      (1 - αStar) ^ 2 *
          (((7 / 5 : ℝ) * (2 * |henonEqPos (7 / 5) (3 / 10) 0| + R)) ^ 2 + 1 -
            ((1 - βStar) * (3 / 10 : ℝ)) ^ 2) <
        1 - ((1 - βStar) * (3 / 10 : ℝ)) ^ 2 := by
    have hmul :
        (1 - αStar) ^ 2 *
            (((7 / 5 : ℝ) * (2 * |henonEqPos (7 / 5) (3 / 10) 0| + R)) ^ 2 + 1 -
              ((1 - βStar) * (3 / 10 : ℝ)) ^ 2) ≤
          (1 - αStar) ^ 2 *
            (((7 / 5 : ℝ) * (2 * (63136 / 100000 : ℝ) + R)) ^ 2 + 1 -
              ((1 - βStar) * (3 / 10 : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hsq_le]) (sq_nonneg _)
    exact hmul.trans_lt hα_lt
  exact henon_var_l2_asymptoticallyStable (by norm_num) (by norm_num) hxStar hb_lt hα_lt' hα hβ

/-- Concrete `ℓ_2` spectral-norm stabilization for `a = 7 / 5`, `b = 3 / 10`, `R = 1 / 100`,
`α n ∈ [53 / 100, 1)`, and `β n ∈ [0, 1)`. -/
theorem henon_var_14_03_l2_R001_beta0 {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ico (53 / 100 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Ico (0 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun x ↦ WithLp.toLp 2 (henonMap (7 / 5) (3 / 10) x.ofLp))
        (WithLp.toLp 2 (henonEqPos (7 / 5) (3 / 10)))
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 2 (henonEqPos (7 / 5) (3 / 10))) (1 / 100) :=
  henon_14_03_l2_aux (by norm_num) (by norm_num) (by norm_num) hα hβ

/-- Concrete `ℓ_2` spectral-norm stabilization for `a = 7 / 5`, `b = 3 / 10`, `R = 1 / 100`,
`α n ∈ [512 / 1000, 1)`, and `β n ∈ [9 / 10, 1)`. -/
theorem henon_var_14_03_l2_R001_beta09 {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ico (512 / 1000 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Ico (9 / 10 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun x ↦ WithLp.toLp 2 (henonMap (7 / 5) (3 / 10) x.ofLp))
        (WithLp.toLp 2 (henonEqPos (7 / 5) (3 / 10)))
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 2 (henonEqPos (7 / 5) (3 / 10))) (1 / 100) :=
  henon_14_03_l2_aux (by norm_num) (by norm_num) (by norm_num) hα hβ

/-- Concrete `ℓ_2` spectral-norm stabilization for `a = 7 / 5`, `b = 3 / 10`, `R = 36 / 100`,
`α n ∈ [613 / 1000, 1)`, and `β n ∈ [0, 1)`. -/
theorem henon_var_14_03_l2_R036_beta0 {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ico (613 / 1000 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Ico (0 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun x ↦ WithLp.toLp 2 (henonMap (7 / 5) (3 / 10) x.ofLp))
        (WithLp.toLp 2 (henonEqPos (7 / 5) (3 / 10)))
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 2 (henonEqPos (7 / 5) (3 / 10))) (36 / 100) :=
  henon_14_03_l2_aux (by norm_num) (by norm_num) (by norm_num) hα hβ

/-- Concrete `ℓ_2` spectral-norm stabilization for `a = 7 / 5`, `b = 3 / 10`, `R = 36 / 100`,
`α n ∈ [6 / 10, 1)`, and `β n ∈ [9 / 10, 1)`. -/
theorem henon_var_14_03_l2_R036_beta09 {α β : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Ico (6 / 10 : ℝ) 1) (hβ : ∀ n, β n ∈ Set.Ico (9 / 10 : ℝ) 1) :
    IsAsymptoticallyStableInBall
      (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun x ↦ WithLp.toLp 2 (henonMap (7 / 5) (3 / 10) x.ofLp))
        (WithLp.toLp 2 (henonEqPos (7 / 5) (3 / 10)))
        (fun n ↦ Matrix.diagonal ![α n, β n]))
      (WithLp.toLp 2 (henonEqPos (7 / 5) (3 / 10))) (36 / 100) :=
  henon_14_03_l2_aux (by norm_num) (by norm_num) (by norm_num) hα hβ

end VariableVMTOC

/-! ### 5. Section 3.2 — Bounded-Noise Stabilization of the Hénon Map -/

section BoundedNoiseStochastic

private lemma stochControl_mem_Ico_threshold {Ω : Type*} {t : ℝ} (α ℓ : Fin 2 → ℝ)
    (χ : Fin 2 → ℕ → Ω → ℝ) {i : Fin 2} {n : ℕ} {ω : Ω}
    (hα : α i ∈ Set.Ioo t 1) (hℓ : ℓ i ∈ Set.Ico (0 : ℝ) (min (α i - t) (1 - α i)))
    (hχ : |χ i n ω| ≤ 1) :
    stochControl α ℓ χ n ω i ∈ Set.Ico t 1 := by
  have hmin : ℓ i < α i - t ∧ ℓ i < 1 - α i := lt_min_iff.mp hℓ.2
  by_cases h0 : ℓ i = 0
  · rw [stochControl_apply, h0, zero_mul, add_zero]
    exact Set.Ioo_subset_Ico_self hα
  · have hmem := stochControl_mem_Icc (α := α) hℓ.1 hχ
    exact ⟨by linarith [hmem.1, hmin.1], by linarith [hmem.2, hmin.2]⟩

/-- Bounded-noise stabilization of the Hénon map in an arbitrary 2D normed space `(E, b)`:
with `αStar := henonVarThreshold b a bParam xStar R`, if `α₁, α₂ ∈ (αStar, 1)`,
`ℓ₁ ∈ [0, min (α₁ - αStar) (1 - α₁))`, `ℓ₂ ∈ [0, min (α₂ - αStar) (1 - α₂))`, and
`|χ i n ω| ≤ 1` for all `i, n, ω`, then for every realization `ω : Ω` and every initial value
`x₀ ∈ Metric.ball (b.equivFun.symm xStar) R`, the stochastically controlled Hénon orbit is
asymptotically stable in `Metric.ball (b.equivFun.symm xStar) R` and converges to
`b.equivFun.symm xStar`. -/
theorem prop_henon_stoch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) {a bParam : ℝ} {xStar : Fin 2 → ℝ}
    (hxStar : henonMap a bParam xStar = xStar) (R : ℝ) {α₁ α₂ ℓ₁ ℓ₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ioo (henonVarThreshold b a bParam xStar R) 1)
    (hα₂ : α₂ ∈ Set.Ioo (henonVarThreshold b a bParam xStar R) 1)
    (hℓ₁ : ℓ₁ ∈ Set.Ico (0 : ℝ) (min (α₁ - henonVarThreshold b a bParam xStar R) (1 - α₁)))
    (hℓ₂ : ℓ₂ ∈ Set.Ico (0 : ℝ) (min (α₂ - henonVarThreshold b a bParam xStar R) (1 - α₂)))
    {Ω : Type*} (χ : Fin 2 → ℕ → Ω → ℝ) (hbdd : ∀ i n ω, |χ i n ω| ≤ 1) :
    let α : Fin 2 → ℝ := ![α₁, α₂]
    let ℓ : Fin 2 → ℝ := ![ℓ₁, ℓ₂]
    let F : E → E := fun x ↦ b.equivFun.symm (henonMap a bParam (b.equivFun x))
    let xStarE : E := b.equivFun.symm xStar
    ∀ ω : Ω,
      IsAsymptoticallyStableInBall
        (vmtocOrbit b F xStarE (fun n ↦ Matrix.diagonal (stochControl α ℓ χ n ω))) xStarE R ∧
      ∀ x₀ ∈ Metric.ball xStarE R,
        Filter.Tendsto
          (vmtocOrbit b F xStarE (fun n ↦ Matrix.diagonal (stochControl α ℓ χ n ω)) x₀)
          Filter.atTop (nhds xStarE) := by
  intro α ℓ F xStarE ω
  let d₁ : ℕ → ℝ := fun n ↦ stochControl α ℓ χ n ω 0
  let d₂ : ℕ → ℝ := fun n ↦ stochControl α ℓ χ n ω 1
  have hd₁ : ∀ n, d₁ n ∈ Set.Ico (henonVarThreshold b a bParam xStar R) 1 := fun n ↦
    stochControl_mem_Ico_threshold α ℓ χ hα₁ hℓ₁ (hbdd 0 n ω)
  have hd₂ : ∀ n, d₂ n ∈ Set.Ico (henonVarThreshold b a bParam xStar R) 1 := fun n ↦
    stochControl_mem_Ico_threshold α ℓ χ hα₂ hℓ₂ (hbdd 1 n ω)
  have hstab := prop_henon_threshold b hxStar R d₁ d₂ hd₁ hd₂
  have hseq :
      (fun n ↦ Matrix.diagonal (stochControl α ℓ χ n ω)) =
        (fun n ↦ Matrix.diagonal ![d₁ n, d₂ n]) := by
    funext n
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [hseq]
  exact ⟨hstab, ((isAsymptoticallyStableInBall_iff _ _ _).mp hstab).2⟩

end BoundedNoiseStochastic

end Henon

end Papers.arxiv_2208_09092
