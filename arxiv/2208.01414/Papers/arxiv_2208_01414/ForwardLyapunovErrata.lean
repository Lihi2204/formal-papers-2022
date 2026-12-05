module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianliang Zhang, Feiqi Deng, Peng Shi,
   "Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems",
   arXiv:2208.01414v1 (2022-08-02), https://arxiv.org/abs/2208.01414. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01414.NormalizedSTM

import Mathlib.Probability.Independence.Integration

/-!
# Verbatim Forward Lyapunov Equations, Printed LMI, and Counterexamples

This module formalizes the verbatim forward Lyapunov operator `forwardLyapOp`, the constrained
forward Lyapunov predicates `IsForwardLyapEqFeasible` and `IsForwardLyapIneqFeasible`, and the
verbatim seven-block LMI `printedLMI` (`IsPrintedLMIFeasible`) from Section 4 of Tianliang Zhang,
Feiqi Deng, and Peng Shi, *Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic
Systems* (`ss.tex`, `arXiv:2208.01414v1`), with counterexamples on
genuine `Plant` and `productNoise` instances.

## Main declarations

- `Papers.arxiv_2208_01414.forwardLyapOp`, `Papers.arxiv_2208_01414.forwardLyapOp_def`,
  `Papers.arxiv_2208_01414.forwardLyapOp_eq_sum`,
  `Papers.arxiv_2208_01414.IsForwardLyapEqFeasible`,
  `Papers.arxiv_2208_01414.IsForwardLyapIneqFeasible`,
  `Papers.arxiv_2208_01414.isForwardLyapIneqFeasible_of_eq`
- `Papers.arxiv_2208_01414.exists_fts_not_forwardLyap`,
  `Papers.arxiv_2208_01414.exists_forwardLyap_not_fts`
- `Papers.arxiv_2208_01414.blockTwoByFour`, `Papers.arxiv_2208_01414.stackFourCols`,
  `Papers.arxiv_2208_01414.stackTwoCols`, `Papers.arxiv_2208_01414.midRightBlocks`,
  `Papers.arxiv_2208_01414.botDiagTwo`, `Papers.arxiv_2208_01414.printedPi1`,
  `Papers.arxiv_2208_01414.printedPi2`, `Papers.arxiv_2208_01414.printedPi3`,
  `Papers.arxiv_2208_01414.printedPi4`, `Papers.arxiv_2208_01414.printedPi5`,
  `Papers.arxiv_2208_01414.printedLMI`, `Papers.arxiv_2208_01414.printedLMI_isSymm`,
  `Papers.arxiv_2208_01414.IsPrintedLMIFeasible`
- `Papers.arxiv_2208_01414.exists_printedLMI_not_fts_zero_uncertainty`,
  `Papers.arxiv_2208_01414.exists_printedLMI_not_fts_omitted_D`

## Source correspondence

- Section 4: `forwardLyapOp`, `IsForwardLyapEqFeasible`,
  `IsForwardLyapIneqFeasible`.
- Section 4: `printedPi1`–`printedPi5`,
  `printedLMI`, `IsPrintedLMIFeasible`.

## Formalization Notes

- Theorems 4.1–4.2 (`\label{2019finite-th5}`, Eqs. (22)–(23)) fail in
  both directions (`exists_fts_not_forwardLyap`, `exists_forwardLyap_not_fts`).
- Theorem 4.3 (`\label{theorem4.3}`, Eq. (24)) fails even with zero uncertainty
  (`exists_printedLMI_not_fts_zero_uncertainty`) and with omitted `D ΔK` terms in `Π₂`
  (`exists_printedLMI_not_fts_omitted_D`).
-/

@[expose] public section

namespace Papers.arxiv_2208_01414

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder Kronecker

private lemma sqrtRbar_const_one {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR1 : ∀ k, R k = 1) (k : Fin (T + 1)) : sqrtRbar R k = 1 := by
  have h1 : Rbar R k = 1 := by
    rw [Rbar_def, hR1 k]; ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [sqrtRbar_def, h1]
  exact CFC.sqrt_unique (a := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) (b := 1)
    (Matrix.one_mul 1) Matrix.PosSemidef.one.nonneg

private lemma invSqrtRbar_const_one {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (hR1 : ∀ k, R k = 1) (k : Fin (T + 1)) : invSqrtRbar hR k = 1 := by
  rw [invSqrtRbar_def, PosDef.invSqrt_def, ← sqrtRbar_def, sqrtRbar_const_one hR1 k, inv_one]

private lemma norm_const_one {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ)
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (hR1 : ∀ k, R k = 1) (k : Fin T) :
    normA₁ plant ctrl F αBar hR k = augA₁ plant ctrl F αBar k ∧
      normA₂ plant F hR k = augA₂ plant F k ∧
      normC₁ plant ctrl hR k = augC₁ plant ctrl ∧
      normC₂ plant F hR k = augC₂ plant F k := by
  simp only [normA₁_def, normA₂_def, normC₁_def, normC₂_def,
    sqrtRbar_const_one hR1, invSqrtRbar_const_one hR hR1, Matrix.one_mul, Matrix.mul_one, and_self]

/-! ### Verbatim forward Lyapunov operator, equation, and inequality -/

/-- Verbatim forward Lyapunov-type operator:
`A₁ P A₁ᵀ + αBar (A₁ P A₂ᵀ + A₂ P A₁ᵀ + A₂ P A₂ᵀ)` plus the corresponding `(C₁, C₂)` terms. -/
def forwardLyapOp {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    (αBar : ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A₁ * P * A₁ᵀ + αBar • (A₁ * P * A₂ᵀ) + αBar • (A₂ * P * A₁ᵀ) + αBar • (A₂ * P * A₂ᵀ) +
    C₁ * P * C₁ᵀ + αBar • (C₁ * P * C₂ᵀ) + αBar • (C₂ * P * C₁ᵀ) + αBar • (C₂ * P * C₂ᵀ)

/-- Definitional equation for `forwardLyapOp`. -/
theorem forwardLyapOp_def {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    (αBar : ℝ) (P : Matrix ι ι ℝ) :
    forwardLyapOp A₁ A₂ C₁ C₂ αBar P =
      A₁ * P * A₁ᵀ + αBar • (A₁ * P * A₂ᵀ) + αBar • (A₂ * P * A₁ᵀ) + αBar • (A₂ * P * A₂ᵀ) +
        C₁ * P * C₁ᵀ + αBar • (C₁ * P * C₂ᵀ) + αBar • (C₂ * P * C₁ᵀ) + αBar • (C₂ * P * C₂ᵀ) :=
  rfl

/-- Convex-combination rewrite of `forwardLyapOp` in terms of `A₁ + A₂`, `A₁`, `C₁ + C₂`,
and `C₁`. -/
theorem forwardLyapOp_eq_sum {ι : Type*} [Fintype ι] (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ)
    (αBar : ℝ) (P : Matrix ι ι ℝ) :
    forwardLyapOp A₁ A₂ C₁ C₂ αBar P =
      αBar • ((A₁ + A₂) * P * (A₁ + A₂)ᵀ) + (1 - αBar) • (A₁ * P * A₁ᵀ) +
        αBar • ((C₁ + C₂) * P * (C₁ + C₂)ᵀ) + (1 - αBar) • (C₁ * P * C₁ᵀ) := by
  rw [forwardLyapOp_def]; simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, smul_add]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

section ForwardLyapFeasibility

variable {n m p q T : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
  (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar ε₁ ε₂ : ℝ)
  (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (hR : ∀ k, (R k).PosDef)

/-- Verbatim constrained forward Lyapunov equation condition: positive definite `P_k` with
`P_0 = 1`, `forwardLyapOp ... (P_k) = P_{k+1}`, and `P_k ≤ (ε₂ / ε₁) • 1`. -/
def IsForwardLyapEqFeasible : Prop :=
  ∃ P : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
    (∀ k, (P k).PosDef) ∧ P 0 = 1 ∧
      (∀ k : Fin T, forwardLyapOp (normA₁ plant ctrl F αBar hR k) (normA₂ plant F hR k)
        (normC₁ plant ctrl hR k) (normC₂ plant F hR k) αBar (P k.castSucc) = P k.succ) ∧
      (∀ k : Fin (T + 1), P k ≤ (ε₂ / ε₁) • 1)

/-- Definitional equation for `IsForwardLyapEqFeasible`. -/
theorem isForwardLyapEqFeasible_def :
    IsForwardLyapEqFeasible plant ctrl F αBar ε₁ ε₂ R hR =
      ∃ P : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        (∀ k, (P k).PosDef) ∧ P 0 = 1 ∧
          (∀ k : Fin T, forwardLyapOp (normA₁ plant ctrl F αBar hR k)
            (normA₂ plant F hR k) (normC₁ plant ctrl hR k)
            (normC₂ plant F hR k) αBar (P k.castSucc) = P k.succ) ∧
          (∀ k : Fin (T + 1), P k ≤ (ε₂ / ε₁) • 1) := rfl

/-- Verbatim constrained forward Lyapunov inequality condition: positive definite `P_k` with
`1 ≤ P_0`, `forwardLyapOp ... (P_k) ≤ P_{k+1}`, and `P_k ≤ (ε₂ / ε₁) • 1`. -/
def IsForwardLyapIneqFeasible : Prop :=
  ∃ P : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
    (∀ k, (P k).PosDef) ∧ 1 ≤ P 0 ∧
      (∀ k : Fin T, forwardLyapOp (normA₁ plant ctrl F αBar hR k) (normA₂ plant F hR k)
        (normC₁ plant ctrl hR k) (normC₂ plant F hR k) αBar (P k.castSucc) ≤ P k.succ) ∧
      (∀ k : Fin (T + 1), P k ≤ (ε₂ / ε₁) • 1)

/-- Definitional equation for `IsForwardLyapIneqFeasible`. -/
theorem isForwardLyapIneqFeasible_def :
    IsForwardLyapIneqFeasible plant ctrl F αBar ε₁ ε₂ R hR =
      ∃ P : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        (∀ k, (P k).PosDef) ∧ 1 ≤ P 0 ∧
          (∀ k : Fin T, forwardLyapOp (normA₁ plant ctrl F αBar hR k)
            (normA₂ plant F hR k) (normC₁ plant ctrl hR k)
            (normC₂ plant F hR k) αBar (P k.castSucc) ≤ P k.succ) ∧
          (∀ k : Fin (T + 1), P k ≤ (ε₂ / ε₁) • 1) := rfl

end ForwardLyapFeasibility

/-- Every solution to `IsForwardLyapEqFeasible` solves `IsForwardLyapIneqFeasible`. -/
theorem isForwardLyapIneqFeasible_of_eq {n m p q T : ℕ} {plant : Plant n m p q}
    {ctrl : Controller m n} {F : Fin T → Matrix (Fin p) (Fin q) ℝ} {αBar ε₁ ε₂ : ℝ}
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} {hR : ∀ k, (R k).PosDef}
    (h : IsForwardLyapEqFeasible plant ctrl F αBar ε₁ ε₂ R hR) :
    IsForwardLyapIneqFeasible plant ctrl F αBar ε₁ ε₂ R hR := by
  rcases h with ⟨P, hpos, h0, hstep, hbound⟩
  exact ⟨P, hpos, le_of_eq h0.symm, fun k ↦ le_of_eq (hstep k), hbound⟩

/-! ### Counterexamples refuting both directions of the forward Lyapunov criteria -/

private def ftsNotForwardLyapPlant : Plant 1 1 1 1 := ⟨1, -1, 0, 1, 0, 0, 0, 0, 0⟩
private def forwardLyapNotFtsPlant : Plant 1 1 1 1 := ⟨0, 1, 0, 1, 0, 0, 0, 0, 0⟩

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

private lemma one_sub_le_dotProduct_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (h : A ≤ B) (v : ι → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  classical
  have hnonneg : 0 ≤ v ⬝ᵥ ((B - A) *ᵥ v) := by
    simpa using (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub] at hnonneg; linarith

private lemma diag_le_of_le {A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (h : A ≤ B) (i : Fin 1 ⊕ Fin 1) : A i i ≤ B i i := by
  classical
  simpa [dotProduct, mulVec] using one_sub_le_dotProduct_nonneg h (fun j ↦ if j = i then 1 else 0)

private lemma integral_sq_one_add_w {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ} (noise : BernoulliWhiteNoise Ω P T) (k : Fin T) :
    ∫ ω, (1 + noise.w k ω) ^ 2 ∂P = 2 := by
  have hexp : ∀ ω, (1 + noise.w k ω) ^ 2 = 1 + 2 * noise.w k ω + (noise.w k ω) ^ 2 := fun ω ↦ by
    ring
  have hint12 : Integrable (fun ω ↦ 1 + 2 * noise.w k ω) P :=
    (integrable_const 1).add ((noise.w_integrable k).const_mul 2)
  simp_rw [hexp]
  rw [integral_add hint12 (noise.w_sq_integrable k),
    integral_add (integrable_const 1) ((noise.w_integrable k).const_mul 2),
    integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
    noise.w_integral_zero k, noise.w_sq_integral_one k]
  norm_num

private lemma not_fts_of_one_step_gt {m p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (plant : Plant 1 m p q) (ctrl : Controller m 1)
    (F : Fin 1 → Matrix (Fin p) (Fin q) ℝ) (noise : BernoulliWhiteNoise Ω P 1) (ε₂ : ℝ)
    (hgt : ε₂ < ∫ ω, state plant ctrl F noise (fun _ ↦ 1) 1 ω ⬝ᵥ
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ state plant ctrl F noise (fun _ ↦ 1) 1 ω) ∂P) :
    ¬ IsFiniteTimeStable P plant ctrl F noise 1 ε₂ (fun _ ↦ 1) := by
  intro hstab
  have hξ : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ ↦ 1) ≤ 1 := by
    simp [dotProduct, one_mulVec]
  have h1 := hstab (fun _ ↦ 1) hξ 1
  rw [show ((1 : Fin 2) : ℕ) = 1 from rfl] at h1; linarith

/-- **Counterexample (`(⇒)` fails)**: there exist `T > 0`, `0 < ε₁ ≤ ε₂`, `αBar ∈ [0, 1]`,
positive definite weights `R`, and a genuine `Plant 1 1 1 1` that is finite-time stabilizable (and
finite-time stable for every controller and uncertainty) on `productNoise`, yet fails both
`IsForwardLyapEqFeasible` and `IsForwardLyapIneqFeasible` for every controller and uncertainty. -/
theorem exists_fts_not_forwardLyap :
    ∃ (T : ℕ) (ε₁ ε₂ αBar : ℝ) (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1)
      (plant : Plant 1 1 1 1) (R : Fin (T + 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (hR : ∀ k, (R k).PosDef),
      0 < T ∧ 0 < ε₁ ∧ ε₁ ≤ ε₂ ∧
        IsFiniteTimeStabilizable (productNoiseMeasure T αBar h0 h1) plant
          (productNoise T αBar h0 h1) ε₁ ε₂ R ∧
        ∀ (ctrl : Controller 1 1) (F : Fin T → Matrix (Fin 1) (Fin 1) ℝ),
          IsFiniteTimeStable (productNoiseMeasure T αBar h0 h1) plant ctrl F
            (productNoise T αBar h0 h1) ε₁ ε₂ R ∧
          ¬ IsForwardLyapEqFeasible plant ctrl F αBar ε₁ ε₂ R hR ∧
          ¬ IsForwardLyapIneqFeasible plant ctrl F αBar ε₁ ε₂ R hR := by
  let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hR : ∀ k : Fin 2, (R k).PosDef := fun _ ↦ PosDef.one
  let Pmeas := productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num)
  let noise := productNoise 1 (1 / 2) (by norm_num) (by norm_num)
  let pl := ftsNotForwardLyapPlant
  have hstable : ∀ (ctrl : Controller 1 1) (F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
      IsFiniteTimeStable Pmeas pl ctrl F noise 1 1 R := by
    intro ctrl F ξ hξ k
    rcases fin2_cases k with rfl | rfl
    · dsimp only [R] at hξ ⊢; simpa [one_mulVec, probReal_univ] using hξ
    · rw [show ((1 : Fin 2) : ℕ) = 1 from rfl]
      have hx1 : ∀ ω, state pl ctrl F noise ξ 1 ω = noise.w 0 ω • ξ := fun ω ↦ by
        rw [state_succ_of_lt pl ctrl F noise ξ (by omega) ω, meanState_zero, state_zero]
        ext i; fin_cases i; simp [pl, ftsNotForwardLyapPlant, mulVec, dotProduct]
      have hquad : ∀ ω, state pl ctrl F noise ξ 1 ω ⬝ᵥ (R 1 *ᵥ state pl ctrl F noise ξ 1 ω) =
          (noise.w 0 ω) ^ 2 * (ξ ⬝ᵥ ξ) := fun ω ↦ by
        simp only [hx1 ω, R, one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      simp_rw [hquad]; rw [integral_mul_const, noise.w_sq_integral_one 0, one_mul]
      dsimp only [R] at hξ; rwa [one_mulVec] at hξ
  have hnotIneq : ∀ (ctrl : Controller 1 1) (F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
      ¬ IsForwardLyapIneqFeasible pl ctrl F (1 / 2) 1 1 R hR := by
    intro ctrl F ⟨Q, _, hQ0, hQstep, hQbound⟩
    have hnorm := norm_const_one pl ctrl F (1 / 2) hR (fun _ ↦ rfl) 0
    have hstep0 := hQstep 0
    rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2] at hstep0
    have hMats : augA₂ pl F 0 = 0 ∧ augC₂ pl F 0 = 0 ∧
        augA₁ pl ctrl F (1 / 2) 0 = fromBlocks 0 0 0 1 ∧ augC₁ pl ctrl = fromBlocks 0 0 1 0 := by
      simp [augA₂_def, augC₂_def, augA₁_def, augC₁_def, pl, ftsNotForwardLyapPlant]
    rw [hMats.1, hMats.2.1, hMats.2.2.1, hMats.2.2.2, forwardLyapOp_def] at hstep0
    simp only [Fin.castSucc_zero, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero,
      add_zero] at hstep0
    have hd0 := diag_le_of_le hstep0 (Sum.inr 0)
    simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, Matrix.zero_apply,
      Matrix.one_apply_eq, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at hd0
    rw [show (Fin.succ 0 : Fin 2) = 1 from rfl] at hd0
    have hq1 : 1 ≤ Q 0 (Sum.inl 0) (Sum.inl 0) := by
      simpa [Matrix.one_apply] using diag_le_of_le hQ0 (Sum.inl 0)
    have hq2 : 1 ≤ Q 0 (Sum.inr 0) (Sum.inr 0) := by
      simpa [Matrix.one_apply] using diag_le_of_le hQ0 (Sum.inr 0)
    have hqu : Q 1 (Sum.inr 0) (Sum.inr 0) ≤ 1 := by
      simpa [Matrix.one_apply] using diag_le_of_le (hQbound 1) (Sum.inr 0)
    linarith
  refine ⟨1, 1, 1, 1 / 2, by norm_num, by norm_num, pl, R, hR,
    by omega, by norm_num, by norm_num,
    ⟨⟨0, 0⟩, fun F _ ↦ hstable ⟨0, 0⟩ F⟩, fun ctrl F ↦ ⟨hstable ctrl F, ?_, hnotIneq ctrl F⟩⟩
  exact fun heq ↦ hnotIneq ctrl F (isForwardLyapIneqFeasible_of_eq heq)

/-- **Counterexample (`(⇐)` fails)**: there exist `T > 0`, `0 < ε₁ ≤ ε₂`, `αBar ∈ [0, 1]`,
positive definite weights `R`, and a genuine `Plant 1 1 1 1` satisfying both
`IsForwardLyapEqFeasible` and `IsForwardLyapIneqFeasible` with `P k = 1` for every controller and
uncertainty, yet failing `IsFiniteTimeStabilizable` (and `IsFiniteTimeStable` for every
controller and uncertainty) on `productNoise`. -/
theorem exists_forwardLyap_not_fts :
    ∃ (T : ℕ) (ε₁ ε₂ αBar : ℝ) (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1)
      (plant : Plant 1 1 1 1) (R : Fin (T + 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (hR : ∀ k, (R k).PosDef),
      0 < T ∧ 0 < ε₁ ∧ ε₁ ≤ ε₂ ∧
        ¬ IsFiniteTimeStabilizable (productNoiseMeasure T αBar h0 h1) plant
            (productNoise T αBar h0 h1) ε₁ ε₂ R ∧
        ∀ (ctrl : Controller 1 1) (F : Fin T → Matrix (Fin 1) (Fin 1) ℝ),
          IsForwardLyapEqFeasible plant ctrl F αBar ε₁ ε₂ R hR ∧
          IsForwardLyapIneqFeasible plant ctrl F αBar ε₁ ε₂ R hR ∧
          ¬ IsFiniteTimeStable (productNoiseMeasure T αBar h0 h1) plant ctrl F
            (productNoise T αBar h0 h1) ε₁ ε₂ R := by
  let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hR : ∀ k : Fin 2, (R k).PosDef := fun _ ↦ PosDef.one
  let Pmeas := productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num)
  let noise := productNoise 1 (1 / 2) (by norm_num) (by norm_num)
  let pl := forwardLyapNotFtsPlant
  have heq : ∀ (ctrl : Controller 1 1) (F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
      IsForwardLyapEqFeasible pl ctrl F (1 / 2) 1 1 R hR := by
    intro ctrl F
    refine ⟨fun _ ↦ 1, fun _ ↦ PosDef.one, rfl, fun k ↦ ?_, fun _ ↦ by norm_num⟩
    have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
    have hnorm := norm_const_one pl ctrl F (1 / 2) hR (fun _ ↦ rfl) 0
    rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2]
    have hMats : augA₂ pl F 0 = 0 ∧ augC₂ pl F 0 = 0 ∧
        augA₁ pl ctrl F (1 / 2) 0 = fromBlocks 1 0 0 0 ∧ augC₁ pl ctrl = fromBlocks 0 0 1 0 := by
      simp [augA₂_def, augC₂_def, augA₁_def, augC₁_def, pl, forwardLyapNotFtsPlant]
    rw [hMats.1, hMats.2.1, hMats.2.2.1, hMats.2.2.2, forwardLyapOp_def]
    simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero,
      Matrix.mul_one, fromBlocks_transpose, transpose_one]
    ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [fromBlocks, Matrix.mul_apply,
      Matrix.one_apply])
  have hnotStab : ∀ (ctrl : Controller 1 1) (F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
      ¬ IsFiniteTimeStable Pmeas pl ctrl F noise 1 1 R := by
    intro ctrl F
    refine not_fts_of_one_step_gt Pmeas pl ctrl F noise 1 ?_
    have hx1 : ∀ ω, state pl ctrl F noise (fun _ ↦ 1) 1 ω = fun _ ↦ 1 + noise.w 0 ω := fun ω ↦ by
      rw [state_succ_of_lt pl ctrl F noise (fun _ ↦ 1) (by omega) ω, meanState_zero, state_zero]
      ext i; simp [pl, forwardLyapNotFtsPlant, one_mulVec]
    have hquad : ∀ ω, state pl ctrl F noise (fun _ ↦ 1) 1 ω ⬝ᵥ
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ state pl ctrl F noise (fun _ ↦ 1) 1 ω) =
        (1 + noise.w 0 ω) ^ 2 := fun ω ↦ by
      simp only [hx1 ω, one_mulVec, dotProduct, Fin.sum_univ_one]; ring
    simp_rw [hquad]; rw [integral_sq_one_add_w noise 0]; norm_num
  refine ⟨1, 1, 1, 1 / 2, by norm_num, by norm_num, pl, R, hR,
    by omega, by norm_num, by norm_num, ?_, fun ctrl F ↦ ⟨heq ctrl F,
      isForwardLyapIneqFeasible_of_eq (heq ctrl F), hnotStab ctrl F⟩⟩
  rintro ⟨ctrl, hF⟩; exact hnotStab ctrl 0 (hF 0 fun _ ↦ by simp)

/-! ### Verbatim seven-block LMI and counterexamples -/

/-- Assemble eight `n × n` blocks into a `2 × 4` block matrix of type
`Matrix (Fin n ⊕ Fin n) (Fin 2 × (Fin n ⊕ Fin n)) ℝ`. -/
def blockTwoByFour {n : ℕ} (M₁₁ M₁₂ M₁₃ M₁₄ M₂₁ M₂₂ M₂₃ M₂₄ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin 2 × (Fin n ⊕ Fin n)) ℝ :=
  of fun r (c, s) ↦
    if c = 0 then fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ r s else fromBlocks M₁₃ M₁₄ M₂₃ M₂₄ r s

/-- Definitional equation for `blockTwoByFour`. -/
theorem blockTwoByFour_def {n : ℕ} (M₁₁ M₁₂ M₁₃ M₁₄ M₂₁ M₂₂ M₂₃ M₂₄ : Matrix (Fin n) (Fin n) ℝ) :
    blockTwoByFour M₁₁ M₁₂ M₁₃ M₁₄ M₂₁ M₂₂ M₂₃ M₂₄ = of fun r (c, s) ↦
      if c = 0 then fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ r s else fromBlocks M₁₃ M₁₄ M₂₃ M₂₄ r s := rfl

private lemma blockTwoByFour_zero {n : ℕ} : blockTwoByFour (n := n) 0 0 0 0 0 0 0 0 = 0 := by
  ext r ⟨c, s⟩; rw [blockTwoByFour_def, of_apply]; dsimp only
  split_ifs <;> rcases r with r | r <;> rcases s with s | s <;> simp

private lemma kronecker_one_invSqrt_one {n T : ℕ} {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ k, (R k).PosDef) (hR1 : ∀ k, R k = 1) (k : Fin (T + 1)) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ invSqrtRbar hR k) = 1 := by
  rw [invSqrtRbar_const_one hR hR1 k]; ext ⟨a, r⟩ ⟨b, c⟩
  by_cases hab : a = b <;> by_cases hrc : r = c <;> simp [hab, hrc, Matrix.one_apply]

/-- Horizontally stack four conformable blocks indexed by `Fin 4 × β`. -/
def stackFourCols {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ) : Matrix α (Fin 4 × β) ℝ :=
  of fun r (i, c) ↦
    if i = 0 then M₀ r c else if i = 1 then M₁ r c else if i = 2 then M₂ r c else M₃ r c

@[simp] private lemma stackFourCols_0 {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ) (r : α) (c : β) :
    stackFourCols M₀ M₁ M₂ M₃ r (0, c) = M₀ r c := rfl
@[simp] private lemma stackFourCols_1 {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ) (r : α) (c : β) :
    stackFourCols M₀ M₁ M₂ M₃ r (1, c) = M₁ r c := by
  simp [stackFourCols, show (1 : Fin 4) ≠ 0 by decide]
@[simp] private lemma stackFourCols_2 {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ) (r : α) (c : β) :
    stackFourCols M₀ M₁ M₂ M₃ r (2, c) = M₂ r c := by
  simp [stackFourCols, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]
@[simp] private lemma stackFourCols_3 {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ) (r : α) (c : β) :
    stackFourCols M₀ M₁ M₂ M₃ r (3, c) = M₃ r c := by
  simp [stackFourCols, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide]
@[simp] private lemma stackFourCols_zero {α β : Type*} :
    stackFourCols (0 : Matrix α β ℝ) 0 0 0 = 0 := by ext r ⟨i, c⟩; simp [stackFourCols]

/-- Horizontally stack two conformable blocks indexed by `Fin 2 × β`. -/
def stackTwoCols {α β : Type*} (M₀ M₁ : Matrix α β ℝ) : Matrix α (Fin 2 × β) ℝ :=
  of fun r (a, c) ↦ if a = 0 then M₀ r c else M₁ r c

@[simp] private lemma stackTwoCols_zero {α β : Type*} :
    stackTwoCols (0 : Matrix α β ℝ) 0 = 0 := by ext r ⟨a, c⟩; simp [stackTwoCols]

/-- Coupling block between blocks `2..5` and `6..7` in the printed LMI. -/
def midRightBlocks {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ) :
    Matrix (Fin 4 × α) (Fin 2 × β) ℝ :=
  of fun (i, r) (a, c) ↦
    if a = 1 then
      (if i = 0 then M₀ r c else if i = 1 then M₁ r c else if i = 2 then M₂ r c else M₃ r c)
    else 0

@[simp] private lemma midRightBlocks_col0 {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ)
    (i : Fin 4) (r : α) (c : β) : midRightBlocks M₀ M₁ M₂ M₃ (i, r) (0, c) = 0 := by
  simp [midRightBlocks]
@[simp] private lemma midRightBlocks_01 {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ) (r : α) (c : β) :
    midRightBlocks M₀ M₁ M₂ M₃ (0, r) (1, c) = M₀ r c := by simp [midRightBlocks]
@[simp] private lemma midRightBlocks_11 {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ) (r : α) (c : β) :
    midRightBlocks M₀ M₁ M₂ M₃ (1, r) (1, c) = M₁ r c := by simp [midRightBlocks]
@[simp] private lemma midRightBlocks_21 {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ) (r : α) (c : β) :
    midRightBlocks M₀ M₁ M₂ M₃ (2, r) (1, c) = M₂ r c := by
  simp [midRightBlocks, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]
@[simp] private lemma midRightBlocks_31 {α β : Type*} (M₀ M₁ M₂ M₃ : Matrix α β ℝ) (r : α) (c : β) :
    midRightBlocks M₀ M₁ M₂ M₃ (3, r) (1, c) = M₃ r c := by
  simp [midRightBlocks, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide]
@[simp] private lemma midRightBlocks_zero {α β : Type*} :
    midRightBlocks (0 : Matrix α β ℝ) 0 0 0 = 0 := by ext ⟨i, r⟩ ⟨a, c⟩; simp [midRightBlocks]

/-- Block-diagonal `(2 × 2)` assembly of `D₀` and `D₁` indexed by `Fin 2 × α`. -/
def botDiagTwo {α : Type*} (D₀ D₁ : Matrix α α ℝ) : Matrix (Fin 2 × α) (Fin 2 × α) ℝ :=
  of fun (a, r) (b, c) ↦ if a = b then (if a = 0 then D₀ r c else D₁ r c) else 0

section PrintedPi12

variable {n T : ℕ} (plant : Plant n n n n)

/-- Verbatim block `Π₁ = Rbar_{k+1}^{1/2} diag(A₁ + A₂ + B(K₁ + K₂), A₁ + B K₁) Rbar_k^{-1/2}`. -/
noncomputable def printedPi1 (ctrl : Controller n n) (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ k, (R k).PosDef) (k : Fin T) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  sqrtRbar R k.succ *
    fromBlocks (plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂)) 0 0
      (plant.A₁ + plant.B * ctrl.K₁) * invSqrtRbar hR k.castSucc

/-- Definitional equation for `printedPi1`. -/
theorem printedPi1_def (ctrl : Controller n n) (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    printedPi1 plant ctrl R hR k = sqrtRbar R k.succ *
      fromBlocks (plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂)) 0 0
        (plant.A₁ + plant.B * ctrl.K₁) * invSqrtRbar hR k.castSucc := rfl

/-- Verbatim block `Π₂` from the seven-block LMI (with `B M` blocks only, omitting `D M`). -/
noncomputable def printedPi2 (αBar : ℝ) (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    Matrix (Fin n ⊕ Fin n) (Fin 2 × (Fin n ⊕ Fin n)) ℝ :=
  let BM := plant.B * plant.M; let sα := Real.sqrt αBar; let s1α := Real.sqrt (1 - αBar)
  sqrtRbar R k.succ * blockTwoByFour ((αBar * sα) • BM) 0 ((αBar * s1α) • BM) 0
    ((sα - αBar) • BM) (sα • BM) ((-(αBar * s1α)) • BM) (αBar • BM) *
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ invSqrtRbar hR k.castSucc)

/-- Definitional equation for `printedPi2`. -/
theorem printedPi2_def (αBar : ℝ) (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ k, (R k).PosDef) (k : Fin T) :
    printedPi2 plant αBar R hR k =
      let BM := plant.B * plant.M; let sα := Real.sqrt αBar; let s1α := Real.sqrt (1 - αBar)
      sqrtRbar R k.succ * blockTwoByFour ((αBar * sα) • BM) 0 ((αBar * s1α) • BM) 0
        ((sα - αBar) • BM) (sα • BM) ((-(αBar * s1α)) • BM) (αBar • BM) *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ invSqrtRbar hR k.castSucc) := rfl

end PrintedPi12

section PrintedPi345

variable {n T : ℕ} (plant : Plant n n n n) (γ : ℝ)
  (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (hR : ∀ k, (R k).PosDef) (k : Fin T)

/-- Verbatim block `Π₃` from the seven-block LMI. -/
noncomputable def printedPi3 : Matrix (Fin n ⊕ Fin n) (Fin 2 × (Fin n ⊕ Fin n)) ℝ :=
  let sγ := Real.sqrt γ; sqrtRbar R k.succ *
    blockTwoByFour (sγ • plant.N₁ᵀ + sγ • plant.N₂ᵀ) 0 0 0 0 (sγ • plant.N₁ᵀ) 0 0 *
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ invSqrtRbar hR k.castSucc)

/-- Definitional equation for `printedPi3`. -/
theorem printedPi3_def : printedPi3 plant γ R hR k =
    let sγ := Real.sqrt γ; sqrtRbar R k.succ *
      blockTwoByFour (sγ • plant.N₁ᵀ + sγ • plant.N₂ᵀ) 0 0 0 0 (sγ • plant.N₁ᵀ) 0 0 *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ invSqrtRbar hR k.castSucc) := rfl

/-- Verbatim block `Π₄` from the seven-block LMI. -/
noncomputable def printedPi4 : Matrix (Fin n ⊕ Fin n) (Fin 2 × (Fin n ⊕ Fin n)) ℝ :=
  let sγ := Real.sqrt γ; sqrtRbar R k.succ *
    blockTwoByFour 0 0 (sγ • plant.N₁ᵀ + sγ • plant.N₂ᵀ) 0 0 0 0 0 *
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ invSqrtRbar hR k.castSucc)

/-- Definitional equation for `printedPi4`. -/
theorem printedPi4_def : printedPi4 plant γ R hR k =
    let sγ := Real.sqrt γ; sqrtRbar R k.succ *
      blockTwoByFour 0 0 (sγ • plant.N₁ᵀ + sγ • plant.N₂ᵀ) 0 0 0 0 0 *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ invSqrtRbar hR k.castSucc) := rfl

/-- Verbatim block `Π₅` from the seven-block LMI. -/
noncomputable def printedPi5 : Matrix (Fin n ⊕ Fin n) (Fin 2 × (Fin n ⊕ Fin n)) ℝ :=
  let sγ := Real.sqrt γ; sqrtRbar R k.succ *
    blockTwoByFour 0 0 0 (sγ • plant.N₁ᵀ + sγ • plant.N₂ᵀ) 0 0 0 (sγ • plant.N₁ᵀ) *
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ invSqrtRbar hR k.castSucc)

/-- Definitional equation for `printedPi5`. -/
theorem printedPi5_def : printedPi5 plant γ R hR k =
    let sγ := Real.sqrt γ; sqrtRbar R k.succ *
      blockTwoByFour 0 0 0 (sγ • plant.N₁ᵀ + sγ • plant.N₂ᵀ) 0 0 0 (sγ • plant.N₁ᵀ) *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ invSqrtRbar hR k.castSucc) := rfl

end PrintedPi345

section PrintedLMI

variable {n T : ℕ} (plant : Plant n n n n) (ctrl : Controller n n) (αBar ε₁ ε₂ : ℝ)
  (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (hR : ∀ k, (R k).PosDef) (γ : ℝ)
  (P : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (k : Fin T)

/-- Verbatim seven-block symmetric matrix on
`(Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n)) ⊕ (Fin 2 × (Fin 2 × (Fin n ⊕ Fin n)))`
representing the printed LMI condition. -/
noncomputable def printedLMI :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n)) ⊕ (Fin 2 × (Fin 2 × (Fin n ⊕ Fin n))))
      ((Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n)) ⊕ (Fin 2 × (Fin 2 × (Fin n ⊕ Fin n)))) ℝ :=
  let pi1 := printedPi1 plant ctrl R hR k; let c1 := normC₁ plant ctrl hR k
  let sα := Real.sqrt αBar; let s1α := Real.sqrt (1 - αBar)
  let topOff := fromCols (stackFourCols (sα • pi1) (s1α • pi1) (sα • c1) (s1α • c1))
    (stackTwoCols (printedPi2 plant αBar R hR k) 0)
  let diagBlk : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (ε₁ / ε₂) • 1
  let diag2Blk := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ diagBlk
  let midMid := (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (-diagBlk)
  let midRight := midRightBlocks (printedPi3 plant γ R hR k) (printedPi4 plant γ R hR k)
    (printedPi5 plant γ R hR k) 0
  let botRight := botDiagTwo (-(γ • diag2Blk)) (-diag2Blk)
  fromBlocks (-(P k.succ)) topOff topOffᵀ (fromBlocks midMid midRight midRightᵀ botRight)

/-- Definitional equation for `printedLMI`. -/
theorem printedLMI_def : printedLMI plant ctrl αBar ε₁ ε₂ R hR γ P k =
    let pi1 := printedPi1 plant ctrl R hR k; let c1 := normC₁ plant ctrl hR k
    let sα := Real.sqrt αBar; let s1α := Real.sqrt (1 - αBar)
    let topOff := fromCols (stackFourCols (sα • pi1) (s1α • pi1) (sα • c1) (s1α • c1))
      (stackTwoCols (printedPi2 plant αBar R hR k) 0)
    let diagBlk : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (ε₁ / ε₂) • 1
    let diag2Blk := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ diagBlk
    let midMid := (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (-diagBlk)
    let midRight := midRightBlocks (printedPi3 plant γ R hR k) (printedPi4 plant γ R hR k)
      (printedPi5 plant γ R hR k) 0
    let botRight := botDiagTwo (-(γ • diag2Blk)) (-diag2Blk)
    fromBlocks (-(P k.succ)) topOff topOffᵀ (fromBlocks midMid midRight midRightᵀ botRight) := rfl

/-- `printedLMI` is symmetric whenever `P (k + 1)` is symmetric. -/
theorem printedLMI_isSymm (hP : (P k.succ).IsSymm) :
    (printedLMI plant ctrl αBar ε₁ ε₂ R hR γ P k).IsSymm := by
  rw [printedLMI_def]; dsimp only
  rw [IsSymm, fromBlocks_transpose, transpose_neg, hP.eq, transpose_transpose,
    fromBlocks_transpose, transpose_transpose]
  congr 1; congr 1
  · ext ⟨i, r⟩ ⟨j, c⟩
    simp only [transpose_apply, kronecker_apply, Matrix.one_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j <;> by_cases hrc : r = c <;> simp [hij, hrc, Ne.symm]
  · ext ⟨a, r⟩ ⟨b, c⟩; simp only [botDiagTwo, transpose_apply, of_apply]
    by_cases hab : a = b
    · subst hab; fin_cases a <;> (by_cases h1 : r.1 = c.1 <;> by_cases h2 : r.2 = c.2 <;>
        simp [Matrix.one_apply, h1, h2, Ne.symm])
    · simp [hab, Ne.symm hab]

end PrintedLMI

section PrintedLMIFeasibility

variable {n T : ℕ} (plant : Plant n n n n) (αBar ε₁ ε₂ : ℝ)
  (R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ) (hR : ∀ k, (R k).PosDef)

/-- Verbatim LMI feasibility predicate: existence of `γ > 0`, a nominal controller `ctrl`, and
positive definite matrices `P_k` satisfying `1 ≤ P_0`, `P_k ≤ (ε₂ / ε₁) • 1`, and
`(-printedLMI ... k).PosDef` for all `k : Fin T`. -/
def IsPrintedLMIFeasible : Prop :=
  ∃ γ > 0, ∃ ctrl : Controller n n,
    ∃ P : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      (∀ k, (P k).PosDef) ∧ 1 ≤ P 0 ∧ (∀ k, P k ≤ (ε₂ / ε₁) • 1) ∧
        ∀ k : Fin T, (-printedLMI plant ctrl αBar ε₁ ε₂ R hR γ P k).PosDef

/-- Definitional equation for `IsPrintedLMIFeasible`. -/
theorem isPrintedLMIFeasible_def :
    IsPrintedLMIFeasible plant αBar ε₁ ε₂ R hR =
      ∃ γ > 0, ∃ ctrl : Controller n n,
        ∃ P : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
          (∀ k, (P k).PosDef) ∧ 1 ≤ P 0 ∧ (∀ k, P k ≤ (ε₂ / ε₁) • 1) ∧
            ∀ k : Fin T, (-printedLMI plant ctrl αBar ε₁ ε₂ R hR γ P k).PosDef := rfl

end PrintedLMIFeasibility

private lemma dotProduct_neg_printedLMI_mulVec {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α α ℝ) (B₁ : Matrix α β ℝ) (B₂ : Matrix α γ ℝ)
    (M₁₁ : Matrix β β ℝ) (M₁₂ : Matrix β γ ℝ) (M₂₂ : Matrix γ γ ℝ) (v : α ⊕ β ⊕ γ → ℝ) :
    let topOff := fromCols B₁ B₂
    let L := fromBlocks A topOff topOffᵀ (fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂)
    let v₁ := v ∘ Sum.inl; let v₂ := v ∘ Sum.inr ∘ Sum.inl; let v₃ := v ∘ Sum.inr ∘ Sum.inr
    v ⬝ᵥ ((-L) *ᵥ v) =
      v₁ ⬝ᵥ ((-A) *ᵥ v₁) - 2 * (v₁ ⬝ᵥ (B₁ *ᵥ v₂)) - 2 * (v₁ ⬝ᵥ (B₂ *ᵥ v₃)) +
        v₂ ⬝ᵥ ((-M₁₁) *ᵥ v₂) - 2 * (v₂ ⬝ᵥ (M₁₂ *ᵥ v₃)) + v₃ ⬝ᵥ ((-M₂₂) *ᵥ v₃) := by
  dsimp only
  let v₁ := v ∘ Sum.inl; let v₂ := v ∘ Sum.inr ∘ Sum.inl; let v₃ := v ∘ Sum.inr ∘ Sum.inr
  conv_lhs => rw [show v = Sum.elim v₁ (Sum.elim v₂ v₃) from by ext (i | (j | k)) <;> rfl]
  simp only [neg_mulVec, dotProduct_neg, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    fromCols_mulVec_sumElim, sumElim_dotProduct_sumElim, transpose_fromCols, dotProduct_add]
  have h12 : Sum.elim v₂ v₃ ⬝ᵥ (fromRows B₁ᵀ B₂ᵀ *ᵥ v₁) =
      v₁ ⬝ᵥ (B₁ *ᵥ v₂) + v₁ ⬝ᵥ (B₂ *ᵥ v₃) := by
    rw [show fromRows B₁ᵀ B₂ᵀ *ᵥ v₁ = Sum.elim (B₁ᵀ *ᵥ v₁) (B₂ᵀ *ᵥ v₁) from by
        ext (i | j) <;> simp [mulVec],
      sumElim_dotProduct_sumElim, ← dotProduct_transpose_mulVec B₁ᵀ, transpose_transpose,
      ← dotProduct_transpose_mulVec B₂ᵀ, transpose_transpose]
  have h23 : v₃ ⬝ᵥ (M₁₂ᵀ *ᵥ v₂) = v₂ ⬝ᵥ (M₁₂ *ᵥ v₃) := by
    rw [← dotProduct_transpose_mulVec M₁₂ᵀ, transpose_transpose, dotProduct_comm]
  rw [h12, h23]; ring

private lemma sq2_zero_of_add {c a b r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (h : c * (a ^ 2 + b ^ 2) + r ≤ 0) : (a = 0 ∧ b = 0) ∧ r ≤ 0 := by
  have hsum : a ^ 2 + b ^ 2 ≤ 0 := le_of_mul_le_mul_left (by linarith) hc
  exact ⟨⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg a)),
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b))⟩,
    by linarith [mul_nonneg hc.le (add_nonneg (sq_nonneg a) (sq_nonneg b))]⟩

private lemma sq4_zero_of_add {c a b d e r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (h : c * (a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2) + r ≤ 0) :
    (a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0) ∧ r ≤ 0 := by
  have h1 : c * (a ^ 2 + b ^ 2) + (c * (d ^ 2 + e ^ 2) + r) ≤ 0 := by linarith
  have ⟨⟨ha, hb⟩, h2⟩ := sq2_zero_of_add hc (by positivity) h1
  have ⟨⟨hd, he⟩, hr2⟩ := sq2_zero_of_add hc hr h2
  exact ⟨⟨ha, hb, hd, he⟩, hr2⟩

private lemma sq4_eq_zero {c a b d e : ℝ} (hc : 0 < c)
    (h : c * (a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2) ≤ 0) : a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0 :=
  (sq4_zero_of_add hc le_rfl (by simpa using h)).1

private lemma block18_ne_zero
    (v : (Fin 1 ⊕ Fin 1) ⊕ (Fin 4 × (Fin 1 ⊕ Fin 1)) ⊕ (Fin 2 × (Fin 2 × (Fin 1 ⊕ Fin 1))) → ℝ)
    (hv : v ≠ 0) :
    let v₁ := v ∘ Sum.inl; let v₂ := v ∘ Sum.inr ∘ Sum.inl; let v₃ := v ∘ Sum.inr ∘ Sum.inr
    v₁ (Sum.inl 0) ≠ 0 ∨ v₁ (Sum.inr 0) ≠ 0 ∨ v₂ (0, Sum.inl 0) ≠ 0 ∨ v₂ (0, Sum.inr 0) ≠ 0 ∨
      v₂ (1, Sum.inl 0) ≠ 0 ∨ v₂ (1, Sum.inr 0) ≠ 0 ∨ v₂ (2, Sum.inl 0) ≠ 0 ∨
      v₂ (2, Sum.inr 0) ≠ 0 ∨ v₂ (3, Sum.inl 0) ≠ 0 ∨ v₂ (3, Sum.inr 0) ≠ 0 ∨
      v₃ (0, (0, Sum.inl 0)) ≠ 0 ∨ v₃ (0, (0, Sum.inr 0)) ≠ 0 ∨ v₃ (0, (1, Sum.inl 0)) ≠ 0 ∨
      v₃ (0, (1, Sum.inr 0)) ≠ 0 ∨ v₃ (1, (0, Sum.inl 0)) ≠ 0 ∨ v₃ (1, (0, Sum.inr 0)) ≠ 0 ∨
      v₃ (1, (1, Sum.inl 0)) ≠ 0 ∨ v₃ (1, (1, Sum.inr 0)) ≠ 0 := by
  dsimp only; by_contra h; push Not at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  apply hv; ext x; rcases x with (i | i) | (⟨i, j⟩ | ⟨a, b, j⟩)
  · fin_cases i; exact h0
  · fin_cases i; exact h1
  · fin_cases i <;> rcases j with j | j <;> (fin_cases j; assumption)
  · fin_cases a <;> fin_cases b <;> rcases j with j | j <;> (fin_cases j; assumption)

private lemma zero_unc_quad_pos {s x₀ x₁ y₀₀ y₀₁ y₁₀ y₁₁ y₂₀ y₂₁ y₃₀ y₃₁
    z₀ z₁ z₂ z₃ w₀ w₁ w₂ w₃ : ℝ} (hs : s * s = 1 / 2)
    (hne : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ y₀₀ ≠ 0 ∨ y₀₁ ≠ 0 ∨ y₁₀ ≠ 0 ∨ y₁₁ ≠ 0 ∨ y₂₀ ≠ 0 ∨ y₂₁ ≠ 0 ∨
      y₃₀ ≠ 0 ∨ y₃₁ ≠ 0 ∨ z₀ ≠ 0 ∨ z₁ ≠ 0 ∨ z₂ ≠ 0 ∨ z₃ ≠ 0 ∨ w₀ ≠ 0 ∨ w₁ ≠ 0 ∨ w₂ ≠ 0 ∨
      w₃ ≠ 0) :
    0 < (7 / 5 : ℝ) * (x₀ ^ 2 + x₁ ^ 2) -
        2 * ((9 / 10 : ℝ) * s * (x₀ * y₀₀ + x₀ * y₁₀ + x₁ * y₂₀ + x₁ * y₃₀)) +
        (2 / 3 : ℝ) * (y₀₀ ^ 2 + y₀₁ ^ 2 + y₁₀ ^ 2 + y₁₁ ^ 2 + y₂₀ ^ 2 + y₂₁ ^ 2 + y₃₀ ^ 2 +
          y₃₁ ^ 2) +
        (2 / 3 : ℝ) * (z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 + w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) := by
  suffices h : 0 < (37 / 200 : ℝ) * (x₀ ^ 2 + x₁ ^ 2) +
      ((2 / 3 : ℝ) * ((y₀₀ - (27 / 20 : ℝ) * s * x₀) ^ 2 + (y₁₀ - (27 / 20 : ℝ) * s * x₀) ^ 2 +
        (y₂₀ - (27 / 20 : ℝ) * s * x₁) ^ 2 + (y₃₀ - (27 / 20 : ℝ) * s * x₁) ^ 2) +
      ((2 / 3 : ℝ) * (y₀₁ ^ 2 + y₁₁ ^ 2 + y₂₁ ^ 2 + y₃₁ ^ 2) +
      ((2 / 3 : ℝ) * (z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2) +
      (2 / 3 : ℝ) * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2)))) from
    lt_of_lt_of_eq h (by linear_combination (243 / 100 * (x₀ ^ 2 + x₁ ^ 2)) * hs)
  by_contra hle; push Not at hle
  obtain ⟨⟨hx0, hx1⟩, hr1⟩ := sq2_zero_of_add (by norm_num) (by positivity) hle
  rw [hx0, hx1] at hr1; simp only [mul_zero, sub_zero] at hr1
  obtain ⟨⟨hy00, hy10, hy20, hy30⟩, hr2⟩ := sq4_zero_of_add (by norm_num) (by positivity) hr1
  obtain ⟨⟨hy01, hy11, hy21, hy31⟩, hr3⟩ := sq4_zero_of_add (by norm_num) (by positivity) hr2
  obtain ⟨⟨hz0, hz1, hz2, hz3⟩, hr4⟩ := sq4_zero_of_add (by norm_num) (by positivity) hr3
  obtain ⟨hw0, hw1, hw2, hw3⟩ := sq4_eq_zero (by norm_num) hr4
  simp_all

private lemma omitted_D_quad_pos {x₀ x₁ y₀₀ y₀₁ y₁₀ y₁₁ y₂₀ y₂₁ y₃₀ y₃₁
    z₀ z₁ z₂ z₃ w₀ w₁ w₂ w₃ : ℝ}
    (hne : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ y₀₀ ≠ 0 ∨ y₀₁ ≠ 0 ∨ y₁₀ ≠ 0 ∨ y₁₁ ≠ 0 ∨ y₂₀ ≠ 0 ∨ y₂₁ ≠ 0 ∨
      y₃₀ ≠ 0 ∨ y₃₁ ≠ 0 ∨ z₀ ≠ 0 ∨ z₁ ≠ 0 ∨ z₂ ≠ 0 ∨ z₃ ≠ 0 ∨ w₀ ≠ 0 ∨ w₁ ≠ 0 ∨ w₂ ≠ 0 ∨
      w₃ ≠ 0) :
    0 < x₀ ^ 2 + x₁ ^ 2 +
        (1 / 2 : ℝ) * (y₀₀ ^ 2 + y₀₁ ^ 2 + y₁₀ ^ 2 + y₁₁ ^ 2 + y₂₀ ^ 2 + y₂₁ ^ 2 + y₃₀ ^ 2 +
          y₃₁ ^ 2) -
        2 * ((1 / 100 : ℝ) * (y₀₀ * w₀ + y₀₁ * w₁ + y₁₀ * w₂ + y₂₀ * w₃ + y₂₁ * w₃)) +
        (1 / 2 : ℝ) * (z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 + w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) := by
  suffices h : 0 < (1 : ℝ) * (x₀ ^ 2 + x₁ ^ 2) +
      ((1 / 2 : ℝ) * (y₁₁ ^ 2 + y₃₀ ^ 2 + y₃₁ ^ 2 + z₀ ^ 2) +
      ((1 / 2 : ℝ) * (z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 + (y₀₀ - (1 / 50 : ℝ) * w₀) ^ 2) +
      ((1 / 2 : ℝ) * ((y₀₁ - (1 / 50 : ℝ) * w₁) ^ 2 + (y₁₀ - (1 / 50 : ℝ) * w₂) ^ 2 +
        (y₂₀ - (1 / 50 : ℝ) * w₃) ^ 2 + (y₂₁ - (1 / 50 : ℝ) * w₃) ^ 2) +
      ((1249 / 2500 : ℝ) * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) +
      (1 / 5000 : ℝ) * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2))))) from lt_of_lt_of_eq h (by ring)
  by_contra hle; push Not at hle
  obtain ⟨⟨hx0, hx1⟩, hr1⟩ := sq2_zero_of_add one_pos (by positivity) hle
  obtain ⟨⟨hy11, hy30, hy31, hz0⟩, hr2⟩ := sq4_zero_of_add (by norm_num) (by positivity) hr1
  obtain ⟨⟨hz1, hz2, hz3, hy00w⟩, hr3⟩ := sq4_zero_of_add (by norm_num) (by positivity) hr2
  obtain ⟨⟨hy01w, hy10w, hy20w, hy21w⟩, hw⟩ := sq4_zero_of_add (by norm_num) (by positivity) hr3
  obtain ⟨⟨hw0, hw1, hw2, hw3⟩, _⟩ := sq4_zero_of_add (by norm_num) (by positivity) hw
  have hy : y₀₀ = 0 ∧ y₀₁ = 0 ∧ y₁₀ = 0 ∧ y₂₀ = 0 ∧ y₂₁ = 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  simp_all

private lemma quad_midMid_one_fin4 (c : ℝ) (v₂ : Fin 4 × (Fin 1 ⊕ Fin 1) → ℝ) :
    v₂ ⬝ᵥ ((-((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (-(c • 1)))) *ᵥ v₂) =
      c * (v₂ (0, Sum.inl 0) ^ 2 + v₂ (0, Sum.inr 0) ^ 2 + v₂ (1, Sum.inl 0) ^ 2 +
        v₂ (1, Sum.inr 0) ^ 2 + v₂ (2, Sum.inl 0) ^ 2 + v₂ (2, Sum.inr 0) ^ 2 +
        v₂ (3, Sum.inl 0) ^ 2 + v₂ (3, Sum.inr 0) ^ 2) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_sum_type,
    Fin.sum_univ_one, Matrix.neg_apply, kronecker_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.isValue, Fin.ext_iff, reduceCtorEq]
  norm_num; ring

private lemma quad_botDiagTwo_one (c : ℝ) (v₃ : Fin 2 × Fin 2 × (Fin 1 ⊕ Fin 1) → ℝ) :
    v₃ ⬝ᵥ ((-botDiagTwo (-((1 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (c • 1))))
        (-((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (c • 1)))) *ᵥ v₃) =
      c * (v₃ (0, (0, Sum.inl 0)) ^ 2 + v₃ (0, (0, Sum.inr 0)) ^ 2 +
        v₃ (0, (1, Sum.inl 0)) ^ 2 + v₃ (0, (1, Sum.inr 0)) ^ 2 +
        v₃ (1, (0, Sum.inl 0)) ^ 2 + v₃ (1, (0, Sum.inr 0)) ^ 2 +
        v₃ (1, (1, Sum.inl 0)) ^ 2 + v₃ (1, (1, Sum.inr 0)) ^ 2) := by
  simp only [botDiagTwo, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.neg_apply, of_apply, kronecker_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue, Fin.ext_iff, reduceCtorEq]
  norm_num; ring

private lemma neg_printedLMI_posDef_of {T : ℕ} {plant : Plant 1 1 1 1} {ctrl : Controller 1 1}
    {αBar ε₁ ε₂ γ : ℝ} {R : Fin (T + 1) → Matrix (Fin 1) (Fin 1) ℝ} {hR : ∀ k, (R k).PosDef}
    {P : Fin (T + 1) → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (k : Fin T)
    (hP : (P k.succ).PosDef)
    (hquad : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ ((-printedLMI plant ctrl αBar ε₁ ε₂ R hR γ P k) *ᵥ v)) :
    (-printedLMI plant ctrl αBar ε₁ ε₂ R hR γ P k).PosDef := by
  have hsymm := printedLMI_isSymm plant ctrl αBar ε₁ ε₂ R hR γ P k
    (isHermitian_iff_isSymm.mp hP.isHermitian)
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rwa [isHermitian_iff_isSymm, IsSymm, transpose_neg, neg_inj], fun v hv ↦ ?_⟩
  simpa only [star_trivial] using hquad v hv

private noncomputable def printedLMIZeroUncPlant : Plant 1 1 1 1 :=
  ⟨0, (9 / 10 : ℝ) • 1, 0, (9 / 10 : ℝ) • 1, 0, 0, 0, 0, 0⟩
private noncomputable def printedLMIOmittedDPlant : Plant 1 1 1 1 :=
  ⟨0, 0, 0, 0, 0, (10 ^ 5 : ℝ) • 1, (1 / 100 : ℝ) • 1, (1 / 100 : ℝ) • 1, 0⟩

private lemma printedLMIZeroUncPlant_not_fts (ctrl : Controller 1 1) :
    ¬ IsFiniteTimeStable (productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num))
        printedLMIZeroUncPlant ctrl 0 (productNoise 1 (1 / 2) (by norm_num) (by norm_num))
        1 (3 / 2) (fun _ ↦ 1) := by
  let Pmeas := productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num)
  let noise := productNoise 1 (1 / 2) (by norm_num) (by norm_num); let pl := printedLMIZeroUncPlant
  refine not_fts_of_one_step_gt Pmeas pl ctrl 0 noise (3 / 2) ?_
  have hx1 : ∀ ω, state pl ctrl 0 noise (fun _ ↦ 1) 1 ω =
      fun _ ↦ (9 / 10 : ℝ) * (1 + noise.w 0 ω) := fun ω ↦ by
    rw [state_succ_of_lt pl ctrl 0 noise (fun _ ↦ 1) (by omega) ω, meanState_zero, state_zero]
    ext i; simp [pl, printedLMIZeroUncPlant, smul_mulVec, one_mulVec]; ring
  have hquad : ∀ ω, state pl ctrl 0 noise (fun _ ↦ 1) 1 ω ⬝ᵥ
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ state pl ctrl 0 noise (fun _ ↦ 1) 1 ω) =
      (81 / 100 : ℝ) * (1 + noise.w 0 ω) ^ 2 := fun ω ↦ by
    simp only [hx1 ω, one_mulVec, dotProduct, Fin.sum_univ_one]; ring
  simp_rw [hquad]; rw [integral_const_mul, integral_sq_one_add_w noise 0]; norm_num

private lemma printedLMIOmittedDPlant_not_fts (ctrl : Controller 1 1) :
    ¬ IsFiniteTimeStable (productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num))
        printedLMIOmittedDPlant ctrl (fun _ ↦ 1)
        (productNoise 1 (1 / 2) (by norm_num) (by norm_num)) 1 2 (fun _ ↦ 1) := by
  let Pmeas := productNoiseMeasure 1 (1 / 2) (by norm_num) (by norm_num)
  let noise := productNoise 1 (1 / 2) (by norm_num) (by norm_num)
  let F : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1; let pl := printedLMIOmittedDPlant
  refine not_fts_of_one_step_gt Pmeas pl ctrl F noise 2 ?_
  let c : ℝ := 10 ^ 5 * (ctrl.K₁ 0 0 + ctrl.K₂ 0 0)
  have hx1 : ∀ ω, state pl ctrl F noise (fun _ ↦ 1) 1 ω =
      fun _ ↦ noise.w 0 ω * (c + 10 * noise.α 0 ω) := fun ω ↦ by
    rw [state_succ_of_lt pl ctrl F noise (fun _ ↦ 1) (by omega) ω, meanState_zero, state_zero]
    ext i; fin_cases i
    simp [pl, printedLMIOmittedDPlant, deltaK₁_def, deltaK₂_def, F, mulVec, dotProduct, c]; ring
  have hquad : ∀ ω, state pl ctrl F noise (fun _ ↦ 1) 1 ω ⬝ᵥ
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ state pl ctrl F noise (fun _ ↦ 1) 1 ω) =
      (noise.w 0 ω) ^ 2 * (c ^ 2 + (20 * c + 100) * noise.α 0 ω) := fun ω ↦ by
    simp only [hx1 ω, one_mulVec, dotProduct, Fin.sum_univ_one]
    linear_combination (noise.w 0 ω) ^ 2 * 100 * noise.α_sq_eq 0 ω
  have hind : IndepFun (fun ω ↦ (noise.w 0 ω) ^ 2)
      (fun ω ↦ c ^ 2 + (20 * c + 100) * noise.α 0 ω) Pmeas :=
    (noise.w_indepFun_α 0 0).comp (φ := fun t : ℝ ↦ t ^ 2)
      (ψ := fun a : ℝ ↦ c ^ 2 + (20 * c + 100) * a) (by fun_prop) (by fun_prop)
  simp_rw [hquad]
  rw [hind.integral_fun_mul_eq_mul_integral
      ((noise.w_measurable 0).pow_const 2).aestronglyMeasurable
      (measurable_const.add (measurable_const.mul (noise.α_measurable 0))).aestronglyMeasurable,
    noise.w_sq_integral_one 0, one_mul,
    integral_add (integrable_const _) ((noise.α_integrable 0).const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    noise.α_integral_eq 0, productNoise_αBar 1 (1 / 2) (by norm_num) (by norm_num)]
  linarith [sq_nonneg (c + 5)]

/-- **Counterexample 1 for printed LMI (zero uncertainty)**: even when `D = M = N₁ = N₂ = 0`,
there exist `T > 0`, `0 < ε₁ ≤ ε₂`, `αBar ∈ [0, 1]`, positive definite weights `R`, and a
`Plant 1 1 1 1` satisfying `IsPrintedLMIFeasible`, yet failing `IsFiniteTimeStabilizable` on
`productNoise`. -/
theorem exists_printedLMI_not_fts_zero_uncertainty :
    ∃ (T : ℕ) (ε₁ ε₂ αBar : ℝ) (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1)
      (plant : Plant 1 1 1 1) (R : Fin (T + 1) → Matrix (Fin 1) (Fin 1) ℝ) (hR : ∀ k, (R k).PosDef),
      0 < T ∧ 0 < ε₁ ∧ ε₁ ≤ ε₂ ∧ IsPrintedLMIFeasible plant αBar ε₁ ε₂ R hR ∧
        ¬ IsFiniteTimeStabilizable (productNoiseMeasure T αBar h0 h1) plant
            (productNoise T αBar h0 h1) ε₁ ε₂ R := by
  let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hR : ∀ k : Fin 2, (R k).PosDef := fun _ ↦ PosDef.one
  have hR1 : ∀ k : Fin 2, R k = 1 := fun _ ↦ rfl
  let ctrl : Controller 1 1 := ⟨0, 0⟩; let pl := printedLMIZeroUncPlant
  let Pmat : Fin 2 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    fun k ↦ if k = 0 then 1 else (7 / 5 : ℝ) • 1
  have hP_pos : ∀ k : Fin 2, (Pmat k).PosDef := fun k ↦ by
    rcases fin2_cases k with rfl | rfl
    · simpa [Pmat] using (PosDef.one : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).PosDef)
    · simpa [Pmat] using
        (PosDef.one : (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).PosDef).smul (by norm_num)
  have hPbound : ∀ k : Fin 2, Pmat k ≤ ((3 / 2 : ℝ) / 1) • 1 := fun k ↦ by
    rcases fin2_cases k with rfl | rfl <;> (simp [Pmat]; norm_num)
  have hLMI : ∀ k : Fin 1, (-printedLMI pl ctrl (1 / 2) 1 (3 / 2) R hR 1 Pmat k).PosDef := by
    intro k; have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
    refine neg_printedLMI_posDef_of 0 (hP_pos 1) fun v hv ↦ ?_
    have hcs := sqrtRbar_const_one hR1 1; have his := invSqrtRbar_const_one hR hR1 0
    have hPi0 : printedPi1 pl ctrl R hR 0 = fromBlocks ((9 / 10 : ℝ) • 1) 0 0 0 ∧
        normC₁ pl ctrl hR 0 = fromBlocks 0 0 ((9 / 10 : ℝ) • 1) 0 ∧
        printedPi2 pl (1 / 2) R hR 0 = 0 ∧ printedPi3 pl 1 R hR 0 = 0 ∧
        printedPi4 pl 1 R hR 0 = 0 ∧ printedPi5 pl 1 R hR 0 = 0 := by
      simp [printedPi1_def, normC₁_def, augC₁_def, printedPi2_def, printedPi3_def,
        printedPi4_def, printedPi5_def, hcs, his, pl, printedLMIZeroUncPlant, ctrl,
        blockTwoByFour_zero]
    rw [printedLMI_def]; dsimp only
    rw [dotProduct_neg_printedLMI_mulVec, hPi0.1, hPi0.2.1, hPi0.2.2.1, hPi0.2.2.2.1,
      hPi0.2.2.2.2.1, hPi0.2.2.2.2.2]
    set s := Real.sqrt (1 / 2 : ℝ); have hs : s * s = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    set v₁ := v ∘ Sum.inl; set v₂ := v ∘ Sum.inr ∘ Sum.inl; set v₃ := v ∘ Sum.inr ∘ Sum.inr
    have hq_v1 : v₁ ⬝ᵥ (-(-(Pmat (0 : Fin 1).succ)) *ᵥ v₁) =
        (7 / 5 : ℝ) * (v₁ (Sum.inl 0) ^ 2 + v₁ (Sum.inr 0) ^ 2) := by
      rw [show (0 : Fin 1).succ = 1 from rfl]; simp [Pmat, dotProduct, mulVec, Fintype.sum_sum_type]
      ring
    have hq_B1 : v₁ ⬝ᵥ (stackFourCols (s • fromBlocks ((9 / 10 : ℝ) • 1) 0 0 0)
          (Real.sqrt (1 - 1 / 2 : ℝ) • fromBlocks ((9 / 10 : ℝ) • 1) 0 0 0)
          (s • fromBlocks 0 0 ((9 / 10 : ℝ) • 1) 0)
          (Real.sqrt (1 - 1 / 2 : ℝ) • fromBlocks 0 0 ((9 / 10 : ℝ) • 1) 0) *ᵥ v₂) =
        (9 / 10 : ℝ) * s * (v₁ (Sum.inl 0) * v₂ (0, Sum.inl 0) + v₁ (Sum.inl 0) *
          v₂ (1, Sum.inl 0) + v₁ (Sum.inr 0) * v₂ (2, Sum.inl 0) + v₁ (Sum.inr 0) *
          v₂ (3, Sum.inl 0)) := by
      rw [show Real.sqrt (1 - 1 / 2 : ℝ) = s by norm_num [s]]
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_four,
        Fintype.sum_sum_type, Fin.sum_univ_one, stackFourCols_0, stackFourCols_1,
        stackFourCols_2, stackFourCols_3, Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.one_apply_eq, mul_one, mul_zero, zero_mul, add_zero, zero_add]; ring
    rw [hq_v1, hq_B1, quad_midMid_one_fin4 (1 / (3 / 2 : ℝ)) v₂,
      quad_botDiagTwo_one (1 / (3 / 2 : ℝ)) v₃, show (1 / (3 / 2 : ℝ)) = 2 / 3 by norm_num]
    simp only [stackTwoCols_zero, midRightBlocks_zero, zero_mulVec, dotProduct_zero, mul_zero,
      sub_zero]
    exact zero_unc_quad_pos hs (block18_ne_zero v hv)
  refine ⟨1, 1, 3 / 2, 1 / 2, by norm_num, by norm_num, pl, R, hR, by omega, by norm_num,
    by norm_num, ⟨1, by norm_num, ctrl, Pmat, hP_pos, by simp [Pmat], hPbound, hLMI⟩, ?_⟩
  rintro ⟨ctrl', hF⟩; exact printedLMIZeroUncPlant_not_fts ctrl' (hF 0 fun _ ↦ by simp)

/-- **Counterexample 2 for printed LMI (omitted `D ΔK` terms)**: there exist `T > 0`,
`0 < ε₁ ≤ ε₂`, `αBar ∈ [0, 1]`, positive definite weights `R`, and a `Plant 1 1 1 1` with `B = 0`
and nonzero `(D, M, N₁)` satisfying `IsPrintedLMIFeasible`, yet failing `IsFiniteTimeStabilizable`
on `productNoise` (for `F = 1`, every controller yields `E[x₁²] ≥ 25 > 2 = ε₂`). -/
theorem exists_printedLMI_not_fts_omitted_D :
    ∃ (T : ℕ) (ε₁ ε₂ αBar : ℝ) (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1)
      (plant : Plant 1 1 1 1) (R : Fin (T + 1) → Matrix (Fin 1) (Fin 1) ℝ) (hR : ∀ k, (R k).PosDef),
      0 < T ∧ 0 < ε₁ ∧ ε₁ ≤ ε₂ ∧ IsPrintedLMIFeasible plant αBar ε₁ ε₂ R hR ∧
        ¬ IsFiniteTimeStabilizable (productNoiseMeasure T αBar h0 h1) plant
            (productNoise T αBar h0 h1) ε₁ ε₂ R := by
  let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hR : ∀ k : Fin 2, (R k).PosDef := fun _ ↦ PosDef.one
  have hR1 : ∀ k : Fin 2, R k = 1 := fun _ ↦ rfl
  let ctrl : Controller 1 1 := ⟨0, 0⟩; let pl := printedLMIOmittedDPlant
  let Pmat : Fin 2 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun _ ↦ 1
  have hP_pos : ∀ k : Fin 2, (Pmat k).PosDef := fun _ ↦ PosDef.one
  have hLMI : ∀ k : Fin 1, (-printedLMI pl ctrl (1 / 2) 1 2 R hR 1 Pmat k).PosDef := by
    intro k; have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
    refine neg_printedLMI_posDef_of 0 (hP_pos 1) fun v hv ↦ ?_
    have hcs := sqrtRbar_const_one hR1 1; have hk1 := kronecker_one_invSqrt_one hR hR1 0
    have hPi0 : printedPi1 pl ctrl R hR 0 = 0 ∧ normC₁ pl ctrl hR 0 = 0 ∧
        printedPi2 pl (1 / 2) R hR 0 = 0 ∧
        printedPi3 pl 1 R hR 0 =
          blockTwoByFour ((1 / 100 : ℝ) • 1) 0 0 0 0 ((1 / 100 : ℝ) • 1) 0 0 ∧
        printedPi4 pl 1 R hR 0 = blockTwoByFour 0 0 ((1 / 100 : ℝ) • 1) 0 0 0 0 0 ∧
        printedPi5 pl 1 R hR 0 =
          blockTwoByFour 0 0 0 ((1 / 100 : ℝ) • 1) 0 0 0 ((1 / 100 : ℝ) • 1) := by
      simp [printedPi1_def, normC₁_def, augC₁_def, printedPi2_def, printedPi3_def,
        printedPi4_def, printedPi5_def, hcs, hk1, pl, printedLMIOmittedDPlant, ctrl,
        blockTwoByFour_zero]
    rw [printedLMI_def]; dsimp only
    rw [dotProduct_neg_printedLMI_mulVec, hPi0.1, hPi0.2.1, hPi0.2.2.1, hPi0.2.2.2.1,
      hPi0.2.2.2.2.1, hPi0.2.2.2.2.2]
    set v₁ := v ∘ Sum.inl; set v₂ := v ∘ Sum.inr ∘ Sum.inl; set v₃ := v ∘ Sum.inr ∘ Sum.inr
    have hq_v1 : v₁ ⬝ᵥ (-(-(Pmat (0 : Fin 1).succ)) *ᵥ v₁) =
        v₁ (Sum.inl 0) ^ 2 + v₁ (Sum.inr 0) ^ 2 := by
      simp [Pmat, dotProduct, mulVec, Fintype.sum_sum_type]; ring
    have hq_M12 : v₂ ⬝ᵥ (midRightBlocks
          (blockTwoByFour ((1 / 100 : ℝ) • 1) 0 0 0 0 ((1 / 100 : ℝ) • 1) 0 0)
          (blockTwoByFour 0 0 ((1 / 100 : ℝ) • 1) 0 0 0 0 0)
          (blockTwoByFour 0 0 0 ((1 / 100 : ℝ) • 1) 0 0 0 ((1 / 100 : ℝ) • 1)) 0 *ᵥ v₃) =
        (1 / 100 : ℝ) * (v₂ (0, Sum.inl 0) * v₃ (1, (0, Sum.inl 0)) + v₂ (0, Sum.inr 0) *
          v₃ (1, (0, Sum.inr 0)) + v₂ (1, Sum.inl 0) * v₃ (1, (1, Sum.inl 0)) +
          v₂ (2, Sum.inl 0) * v₃ (1, (1, Sum.inr 0)) +
          v₂ (2, Sum.inr 0) * v₃ (1, (1, Sum.inr 0))) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two,
        Fintype.sum_sum_type, Fin.sum_univ_one, midRightBlocks_col0, midRightBlocks_01,
        midRightBlocks_11, midRightBlocks_21, midRightBlocks_31, blockTwoByFour_def, of_apply,
        Fin.isValue, Matrix.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
      norm_num [fromBlocks]; ring
    rw [hq_v1, quad_midMid_one_fin4 (1 / 2 : ℝ) v₂, hq_M12,
      quad_botDiagTwo_one (1 / 2 : ℝ) v₃, show (1 / (2 : ℝ)) = 1 / 2 by norm_num]
    simp only [smul_zero, stackFourCols_zero, stackTwoCols_zero, zero_mulVec, dotProduct_zero,
      mul_zero, sub_zero]
    exact omitted_D_quad_pos (block18_ne_zero v hv)
  refine ⟨1, 1, 2, 1 / 2, by norm_num, by norm_num, pl, R, hR, by omega, by norm_num,
    by norm_num, ⟨1, by norm_num, ctrl, Pmat, hP_pos, le_rfl, fun _ ↦ by simp [Pmat], hLMI⟩, ?_⟩
  rintro ⟨ctrl', hF⟩
  exact printedLMIOmittedDPlant_not_fts ctrl' (hF (fun _ ↦ 1) fun _ ↦ by simp)

end Papers.arxiv_2208_01414
