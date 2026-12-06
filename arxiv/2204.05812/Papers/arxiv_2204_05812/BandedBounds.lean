module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "On the banded Toeplitz structured distance to symmetric
positive semidefiniteness", arXiv:2204.05812 (https://arxiv.org/abs/2204.05812), Electron. J.
Linear Algebra 38 (2022), pp. 260-273 (DOI: 10.13001/ela.2022.6571). Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Analysis.Toeplitz.Normal
public import PaperLib.Analysis.Toeplitz.PosSemidef
public import PaperLib.Analysis.Toeplitz.Symbol
public import PaperLib.Analysis.Toeplitz.Tridiagonal

import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Structured Distance to Positive Semidefiniteness and Banded Bounds

This module formalizes Section 3 of Silvia Noschese and Lothar Reichel,
*On the banded Toeplitz structured distance to symmetric positive semidefiniteness*
(`arXiv:2204.05812v1`, *Electron. J. Linear Algebra* 38 (2022), pp. 260–273):

- **Unstructured distance and symmetric/skew-symmetric projections (Eq. (5))**: exact
  formula for `δ_F^+(T_{(k)})²`, best symmetric and skew-symmetric Frobenius approximations
  `T_{1,(k)}^*` and `T_{2,(k)}^* - δ I`, and exact existence and uniqueness of `T_{(k)}^+`.
- **Trigonometric symbols and Szegő distribution (Proposition 3.1, Remark 1)**:
  equidistribution of eigenvalues along `g(h π / (n + 2))` and symbol nonnegativity /
  isolated-zero criteria for `PosSemidef` and `PosDef`.
- **Cheap identity shift (Eq. (6)) and Bhatia spectral bound (Proposition 3.2, Eq. (7))**:
  `T̃_{(k)}^+ = T_{1,(k)}^* + γ I` with `γ = max 0 (∑ |σ_j + τ_j| - δ)` lies in
  `Matrix.bandedToeplitzPsdSet n k`, Bhatia's inequality `‖λ(A) - λ(B)‖ ≤ ‖A - B‖_F`, and
  exact equality `‖λ(T_{1,(k)}^*) - λ(T̃_{(k)}^+)‖ = √n γ = ‖T_{1,(k)}^* - T̃_{(k)}^+‖_F`.
- **General lower/upper bounds (Remark 2, Eq. (8), Theorem 3.3)**:
  explicit `O(k)` upper bounds for `Δ_F^+(T_{(k)})²` when `δ > 0` and when `δ ≤ 0`, plus
  equality collapse when `T_{1,(k)}^*` has nonpositive spectrum.
- **Example 2**: pentadiagonal family
  `T_{(2)}(p) = (100; 2; [0.05, p], 0.1, [0.05, p])` and the exact crossover between `d₂ < d₁`
  (`0.04 ≤ p ≤ 0.0492`) and `d₁ < d₂` (`0.0493 ≤ p ≤ 0.06`).

## Main declarations

- `Papers.arxiv_2204_05812.bandedToeplitz_unstructuredPsdDist_sq`,
  `Papers.arxiv_2204_05812.bandedToeplitzSymPart_closest_isSymm`,
  `Papers.arxiv_2204_05812.bandedToeplitzSkewPart_sub_diag_closest_isSkew`,
  `Papers.arxiv_2204_05812.bandedToeplitzSkewPart_sub_diag_norm_sq`,
  `Papers.arxiv_2204_05812.exists_unique_closest_bandedToeplitzPsd`.
- `Papers.arxiv_2204_05812.szego_bandedToeplitz_equidistribution`,
  `Papers.arxiv_2204_05812.posSemidef_of_symbol_nonneg`,
  `Papers.arxiv_2204_05812.posDef_of_symbol_nonneg_of_isolated_zeros`.
- `Papers.arxiv_2204_05812.shiftGamma`, `Papers.arxiv_2204_05812.approxPsdBandedToeplitz`,
  `Papers.arxiv_2204_05812.approxPsdBandedToeplitz_mem_psdSet`,
  `Papers.arxiv_2204_05812.bhatia_spectral_dist_le`,
  `Papers.arxiv_2204_05812.approxPsdBandedToeplitz_spectral_dist_eq`.
- `Papers.arxiv_2204_05812.smul_one_mem_bandedToeplitz`,
  `Papers.arxiv_2204_05812.smul_one_posSemidef_iff`,
  `Papers.arxiv_2204_05812.bandedToeplitzSymPart_psdDist_bounds`,
  `Papers.arxiv_2204_05812.bandedToeplitz_psdDist_bounds`,
  `Papers.arxiv_2204_05812.bandedToeplitz_psdDist_eq_norm_of_eigenvalues_nonpos`,
  `Papers.arxiv_2204_05812.bandedToeplitz_psdDist_sq_upper_of_pos`,
  `Papers.arxiv_2204_05812.bandedToeplitz_psdDist_sq_upper_of_nonpos`.
- `Papers.arxiv_2204_05812.ex1Param`, `Papers.arxiv_2204_05812.ex1Matrix`,
  `Papers.arxiv_2204_05812.ex1D1`, `Papers.arxiv_2204_05812.ex1D2`,
  `Papers.arxiv_2204_05812.ex1D3`,
  `Papers.arxiv_2204_05812.ex1_upper_bound`,
  `Papers.arxiv_2204_05812.ex1_d2_lt_d1`, `Papers.arxiv_2204_05812.ex1_d1_lt_d2`.

## Source correspondence

Corresponds to Section 3 of `arXiv:2204.05812v1`:
- Eq. (5) and symmetric/skew-symmetric projections:
  `Papers.arxiv_2204_05812.bandedToeplitz_unstructuredPsdDist_sq`,
  `Papers.arxiv_2204_05812.bandedToeplitzSymPart_closest_isSymm`,
  `Papers.arxiv_2204_05812.bandedToeplitzSkewPart_sub_diag_closest_isSkew`,
  `Papers.arxiv_2204_05812.bandedToeplitzSkewPart_sub_diag_norm_sq`,
  `Papers.arxiv_2204_05812.exists_unique_closest_bandedToeplitzPsd`.
- Proposition 3.1 and Remark 1:
  `Papers.arxiv_2204_05812.szego_bandedToeplitz_equidistribution`,
  `Papers.arxiv_2204_05812.posSemidef_of_symbol_nonneg`,
  `Papers.arxiv_2204_05812.posDef_of_symbol_nonneg_of_isolated_zeros`.
- Eq. (6): `Papers.arxiv_2204_05812.shiftGamma`,
  `Papers.arxiv_2204_05812.approxPsdBandedToeplitz`,
  `Papers.arxiv_2204_05812.approxPsdBandedToeplitz_mem_psdSet`.
- Proposition 3.2 and Eq. (7):
  `Papers.arxiv_2204_05812.bhatia_spectral_dist_le`,
  `Papers.arxiv_2204_05812.approxPsdBandedToeplitz_spectral_dist_eq`.
- Remark 2: `Papers.arxiv_2204_05812.smul_one_mem_bandedToeplitz`,
  `Papers.arxiv_2204_05812.smul_one_posSemidef_iff`.
- Eq. (8):
  `Papers.arxiv_2204_05812.bandedToeplitzSymPart_psdDist_bounds`,
  `Papers.arxiv_2204_05812.bandedToeplitz_psdDist_bounds`,
  `Papers.arxiv_2204_05812.bandedToeplitz_psdDist_eq_norm_of_eigenvalues_nonpos`.
- Theorem 3.3:
  `Papers.arxiv_2204_05812.bandedToeplitz_psdDist_sq_upper_of_pos`,
  `Papers.arxiv_2204_05812.bandedToeplitz_psdDist_sq_upper_of_nonpos`.
- Example 2:
  `Papers.arxiv_2204_05812.ex1Param`, `Papers.arxiv_2204_05812.ex1Matrix`,
  `Papers.arxiv_2204_05812.ex1D1`, `Papers.arxiv_2204_05812.ex1D2`,
  `Papers.arxiv_2204_05812.ex1D3`,
  `Papers.arxiv_2204_05812.ex1_upper_bound`,
  `Papers.arxiv_2204_05812.ex1_d2_lt_d1`, `Papers.arxiv_2204_05812.ex1_d1_lt_d2`.

## Formalization Notes

- Remark 1 (`posDef_of_symbol_nonneg_of_isolated_zeros`) explicitly records symbol
  nonnegativity on `(-π, π)` from Proposition 3.1 (`paperfinal.tex:309, 313-316`).
- Remark 2 (`smul_one_posSemidef_iff`), Eq. (8) (`bandedToeplitzSymPart_psdDist_bounds`,
  `bandedToeplitz_psdDist_eq_norm_of_eigenvalues_nonpos`), and Theorem 3.3
  (`bandedToeplitz_psdDist_sq_upper_of_pos`, `bandedToeplitz_psdDist_sq_upper_of_nonpos`)
  explicitly include the standing dimension/bandwidth guards `1 ≤ n` and `k ≤ n`
  (`k ≤ ⌊n / 2⌋` at `paperfinal.tex:137-138`) to prevent `0 × 0` vacuity and
  natural-number subtraction underflow. The prose `O(k)` flop-count remark in Theorem 3.3
  (`paperfinal.tex:419-420`) is noted in `README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05812

open Filter Matrix
open scoped Matrix.Norms.Frobenius Topology

/-! ### 1. Unstructured PSD Distance and Symmetric/Skew-Symmetric Projections -/

section UnstructuredAndCones

/-- Squared unstructured PSD distance of a `(2k + 1)`-banded Toeplitz matrix
`T_{(k)} = (n; k; σ, δ, τ)` when `k ≤ n`. -/
theorem bandedToeplitz_unstructuredPsdDist_sq {n k : ℕ} (hk : k ≤ n) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    psdDist (bandedToeplitz n k σ δ τ) ^ 2 =
      (∑ j ∈ Finset.univ.filter
          (fun j : Fin n ↦
            (isHermitian_bandedToeplitzSymPart σ δ τ).eigenvalues j < 0),
          (isHermitian_bandedToeplitzSymPart σ δ τ).eigenvalues j ^ 2) +
        ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j - τ j) ^ 2 :=
  psdDist_bandedToeplitz_sq hk σ δ τ

/-- `T_{1,(k)}^*` is the closest symmetric matrix to `T_{(k)}` in the Frobenius norm. -/
theorem bandedToeplitzSymPart_closest_isSymm {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ ≤
      ‖bandedToeplitz n k σ δ τ - X‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 := frobenius_norm_sq_bandedToeplitz_sub_isSymm (n := n) σ δ τ
    (isSymm_bandedToeplitzSymPart (n := n) σ δ τ)
  have h2 := frobenius_norm_sq_bandedToeplitz_sub_isSymm (n := n) σ δ τ hX
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h1
  linarith [sq_nonneg ‖bandedToeplitzSymPart n k σ δ τ - X‖]

/-- `T_{2,(k)}^* - δ I` is the closest skew-symmetric matrix to `T_{(k)}` in the Frobenius norm. -/
theorem bandedToeplitzSkewPart_sub_diag_closest_isSkew {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = -K) :
    ‖bandedToeplitz n k σ δ τ -
        (bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ))‖ ≤
      ‖bandedToeplitz n k σ δ τ - K‖ := by
  set T := bandedToeplitz n k σ δ τ
  set B := bandedToeplitzSymPart n k σ δ τ
  set C := bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hB_eq : B = symPart T := (symPart_bandedToeplitz σ δ τ).symm
  have hC_eq : C = skewPart T := (skewPart_bandedToeplitz σ δ τ).symm
  have hsplit : T = B + C := by
    rw [hB_eq, hC_eq, symPart_add_skewPart]
  have hB : Bᵀ = B := (isSymm_bandedToeplitzSymPart σ δ τ).eq
  have hC : Cᵀ = -C := by
    rw [hC_eq]
    exact skewPart_transpose T
  have hCK : (C - K)ᵀ = -(C - K) := by
    rw [transpose_sub, hC, hK]
    abel
  have h1 : ‖T - C‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [hsplit, add_sub_cancel_right]
  have h2 : ‖T - K‖ ^ 2 = ‖B‖ ^ 2 + ‖C - K‖ ^ 2 := by
    rw [hsplit, show B + C - K = B + (C - K) by abel]
    exact frobenius_norm_sq_add_eq_of_isSymm_of_skew hB hCK
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [sq_nonneg ‖C - K‖]

/-- Squared Frobenius norm of `T_{2,(k)}^* - δ I` when `k ≤ n`. -/
theorem bandedToeplitzSkewPart_sub_diag_norm_sq {n k : ℕ} (hk : k ≤ n) (σ : Fin k → ℝ)
    (δ : ℝ) (τ : Fin k → ℝ) :
    ‖bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 =
      ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j - τ j) ^ 2 := by
  rw [bandedToeplitzSkewPart_def, bandedToeplitz_sub_smul_one, sub_self,
    frobenius_norm_sq_bandedToeplitz hk, zero_pow two_ne_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Unique existence of the closest symmetric PSD `(2k + 1)`-banded Toeplitz matrix `T_{(k)}^+`. -/
theorem exists_unique_closest_bandedToeplitzPsd (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃! X : Matrix (Fin n) (Fin n) ℝ,
      X ∈ bandedToeplitzPsdSet n k ∧ ‖A - X‖ = bandedToeplitzPsdDist n k A :=
  Matrix.exists_unique_closest_bandedToeplitzPsd n k A

end UnstructuredAndCones

/-! ### 2. Symbol Positivity Criteria and Szegő Equidistribution -/

section SymbolAndSzego

/-- Szegő eigenvalue equidistribution for symmetric banded Toeplitz matrices: for any continuous
`F : ℝ → ℝ`, both the empirical eigenvalue averages and the symbol sample averages
`(1 / n) ∑_{h=1}^n F(g(h π / (n + 2)))` converge to `(1 / π) ∫_0^π F(g(θ)) dθ`, so their
difference converges to `0`. -/
theorem szego_bandedToeplitz_equidistribution {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    {F : ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ h : Fin (Fintype.card (Fin n)),
        F ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h))
      atTop (𝓝 ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, F (bandedToeplitzSymbol σ δ θ))) ∧
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ h : Fin n,
        F (bandedToeplitzSymbol σ δ (((h.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 2))))
      atTop (𝓝 ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, F (bandedToeplitzSymbol σ δ θ))) ∧
    Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ)) * ∑ h : Fin (Fintype.card (Fin n)),
            F ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h) -
          (1 / (n : ℝ)) * ∑ h : Fin n,
            F (bandedToeplitzSymbol σ δ (((h.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 2))))
      atTop (𝓝 0) :=
  ⟨tendsto_mean_eval_eigenvalues₀_bandedToeplitz σ δ hF,
    tendsto_mean_symbol_grid σ δ hF,
    tendsto_mean_eval_eigenvalues₀_sub_symbol_grid σ δ hF⟩

/-- Symbol nonnegativity criterion: if `g(θ) ≥ 0` on `(-π, π)`, then `(n; k; σ, δ, σ)` is
positive semidefinite. -/
theorem posSemidef_of_symbol_nonneg {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    (hnonneg : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, 0 ≤ bandedToeplitzSymbol σ δ θ) :
    (bandedToeplitz n k σ δ σ).PosSemidef :=
  posSemidef_bandedToeplitz_of_symbol_nonneg σ δ hnonneg

/-- Isolated-zeros positivity criterion: if `g(θ) ≥ 0` on `(-π, π)` and `g` has only isolated
zeros on `(-π, π)`, then `(n; k; σ, δ, σ)` is positive definite. -/
theorem posDef_of_symbol_nonneg_of_isolated_zeros {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    (hnonneg : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, 0 ≤ bandedToeplitzSymbol σ δ θ)
    (hiso : ∀ θ₀ ∈ Set.Ioo (-Real.pi) Real.pi, bandedToeplitzSymbol σ δ θ₀ = 0 →
      ∃ r > 0, ∀ θ ∈ Set.Ioo (θ₀ - r) (θ₀ + r), θ ≠ θ₀ → bandedToeplitzSymbol σ δ θ ≠ 0) :
    (bandedToeplitz n k σ δ σ).PosDef :=
  posDef_bandedToeplitz_of_symbol_nonneg_of_isolated_zeros σ δ hnonneg hiso

end SymbolAndSzego

/-! ### 3. Diagonal Shift and Bhatia Spectral Distance -/

section ShiftAndBhatia

/-- Nonnegative diagonal shift `γ = max 0 (∑ |σ_j + τ_j| - δ)`. -/
@[expose] def shiftGamma {k : ℕ} (σ τ : Fin k → ℝ) (δ : ℝ) : ℝ :=
  max 0 ((∑ j : Fin k, |σ j + τ j|) - δ)

theorem shiftGamma_def {k : ℕ} (σ τ : Fin k → ℝ) (δ : ℝ) :
    shiftGamma σ τ δ = max 0 ((∑ j : Fin k, |σ j + τ j|) - δ) := rfl

theorem shiftGamma_nonneg {k : ℕ} (σ τ : Fin k → ℝ) (δ : ℝ) : 0 ≤ shiftGamma σ τ δ :=
  le_max_left 0 _

/-- Cheap symmetric PSD banded Toeplitz approximation `T̃_{(k)}^+ = T_{1,(k)}^* + γ I`. -/
@[expose] def approxPsdBandedToeplitz (n k : ℕ) (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  bandedToeplitzSymPart n k σ δ τ + shiftGamma σ τ δ • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem approxPsdBandedToeplitz_def (n k : ℕ) (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    approxPsdBandedToeplitz n k σ δ τ =
      bandedToeplitzSymPart n k σ δ τ + shiftGamma σ τ δ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Explicit `bandedToeplitz` representation of `approxPsdBandedToeplitz n k σ δ τ`. -/
theorem approxPsdBandedToeplitz_eq_bandedToeplitz (n k : ℕ) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    approxPsdBandedToeplitz n k σ δ τ =
      bandedToeplitz n k (fun j ↦ (σ j + τ j) / 2) (δ + shiftGamma σ τ δ)
        (fun j ↦ (σ j + τ j) / 2) := by
  rw [approxPsdBandedToeplitz_def, bandedToeplitzSymPart_def, bandedToeplitz_add_smul_one]

/-- Real Hermitian certificate for `approxPsdBandedToeplitz n k σ δ τ`. -/
theorem isHermitian_approxPsdBandedToeplitz (n k : ℕ) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    (approxPsdBandedToeplitz n k σ δ τ).IsHermitian := by
  rw [approxPsdBandedToeplitz_eq_bandedToeplitz]
  exact isHermitian_bandedToeplitz_symm _ _

/-- The shifted symmetric banded Toeplitz matrix `T̃_{(k)}^+` belongs to `𝒫_{n, k}`. -/
theorem approxPsdBandedToeplitz_mem_psdSet (n k : ℕ) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    approxPsdBandedToeplitz n k σ δ τ ∈ bandedToeplitzPsdSet n k := by
  rw [mem_bandedToeplitzPsdSet_iff, approxPsdBandedToeplitz_eq_bandedToeplitz]
  refine ⟨isToeplitz_bandedToeplitz _ _ _, isBanded_bandedToeplitz _ _ _, ?_⟩
  refine posSemidef_bandedToeplitz_of_symbol_nonneg _ _ fun θ _ ↦ ?_
  rw [bandedToeplitzSymbol_def]
  have hsum : -(∑ j : Fin k, |σ j + τ j|) ≤
      2 * ∑ j : Fin k, ((σ j + τ j) / 2) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) := by
    have hrew :
        2 * ∑ j : Fin k, ((σ j + τ j) / 2) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) =
          ∑ j : Fin k, (σ j + τ j) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcos : |Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    have habs : -|(σ j + τ j) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ)| ≤
        (σ j + τ j) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) := neg_abs_le _
    have hmul : |(σ j + τ j) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ)| ≤ |σ j + τ j| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hcos
    linarith
  have hgamma : ∑ j : Fin k, |σ j + τ j| ≤ δ + shiftGamma σ τ δ := by
    rw [shiftGamma_def]
    linarith [le_max_right (0 : ℝ) ((∑ j : Fin k, |σ j + τ j|) - δ)]
  linarith

/-- Spectral distance inequality for real symmetric matrices `A` and `B`: the Euclidean distance
between decreasingly ordered eigenvalues satisfies `‖λ(A) - λ(B)‖ ≤ ‖A - B‖_F`. -/
theorem bhatia_spectral_dist_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    √(∑ i : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2) ≤
      ‖A - B‖ := by
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hB⟩

/-- Spectral-distance equality for `T_{1,(k)}^*` and `T̃_{(k)}^+ = T_{1,(k)}^* + γ I`:
`‖T_{1,(k)}^* - T̃_{(k)}^+‖_F = √n γ = ‖λ(T_{1,(k)}^*) - λ(T̃_{(k)}^+)‖`. -/
theorem approxPsdBandedToeplitz_spectral_dist_eq (n k : ℕ) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    let T₁ := bandedToeplitzSymPart n k σ δ τ
    let Tapprox := approxPsdBandedToeplitz n k σ δ τ
    let hT₁ := isHermitian_bandedToeplitzSymPart (n := n) σ δ τ
    let hTapprox := isHermitian_approxPsdBandedToeplitz n k σ δ τ
    ‖T₁ - Tapprox‖ = √(n : ℝ) * shiftGamma σ τ δ ∧
      √(∑ i : Fin (Fintype.card (Fin n)), (hT₁.eigenvalues₀ i - hTapprox.eigenvalues₀ i) ^ 2) =
        √(n : ℝ) * shiftGamma σ τ δ := by
  intro T₁ Tapprox hT₁ hTapprox
  set γ := shiftGamma σ τ δ
  have hγ : 0 ≤ γ := shiftGamma_nonneg σ τ δ
  have hdiff : T₁ - Tapprox = -(γ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    dsimp [T₁, Tapprox]
    rw [approxPsdBandedToeplitz_def, sub_add_cancel_left]
  have hnorm : ‖T₁ - Tapprox‖ = √(n : ℝ) * γ := by
    rw [hdiff, norm_neg, ← bandedToeplitz_zero_k n (0 : Fin 0 → ℝ) γ 0]
    have hsq : ‖bandedToeplitz n 0 (0 : Fin 0 → ℝ) γ 0‖ ^ 2 = (n : ℝ) * γ ^ 2 := by
      rw [frobenius_norm_sq_bandedToeplitz (Nat.zero_le n)]
      simp
    refine le_antisymm ?_ ?_
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have heig : ∀ i : Fin (Fintype.card (Fin n)),
      hTapprox.eigenvalues₀ i = hT₁.eigenvalues₀ i + γ := by
    let U : Matrix (Fin n) (Fin n) ℝ := hT₁.eigenvectorUnitary
    have hUstar : star U * U = 1 := Unitary.coe_star_mul_self hT₁.eigenvectorUnitary
    have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hT₁.eigenvectorUnitary
    have hspec : T₁ = U * diagonal hT₁.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def] using
        hT₁.spectral_theorem
    have hspec_app : Tapprox = U * diagonal (fun j : Fin n ↦ hT₁.eigenvalues j + γ) * star U := by
      have hTapp_eq : Tapprox = T₁ + γ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl
      have hI : γ • (1 : Matrix (Fin n) (Fin n) ℝ) =
          U * diagonal (fun _ : Fin n ↦ γ) * star U := by
        have hD : diagonal (fun _ : Fin n ↦ γ) = γ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext a b; by_cases hab : a = b <;> simp [hab]
        rw [hD, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hUUstar]
      rw [hTapp_eq, hspec, hI, ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
    have hchar : Tapprox.charpoly =
        ∏ j : Fin n, (Polynomial.X - Polynomial.C (hT₁.eigenvalues j + γ)) := by
      rw [hspec_app, charpoly_mul_comm, ← Matrix.mul_assoc, hUstar, Matrix.one_mul,
        charpoly_diagonal]
    let f : Fin (Fintype.card (Fin n)) → ℝ := fun k ↦ hT₁.eigenvalues₀ k + γ
    have hanti : Antitone f := fun a b hab ↦ by
      dsimp [f]
      linarith [hT₁.eigenvalues₀_antitone hab]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have hroots : Tapprox.charpoly.roots = Multiset.map f Finset.univ.val := by
      rw [hchar, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have hfun : (fun j : Fin n ↦ hT₁.eigenvalues j + γ) = f ∘ e.symm := by
        funext j; simp [f, e, IsHermitian.eigenvalues]
      have hmap : Multiset.map e.symm (Finset.univ : Finset (Fin n)).val =
          (Finset.univ.map e.symm.toEmbedding).val := rfl
      rw [hfun, ← Multiset.map_map, hmap, Finset.map_univ_equiv]
    have hlist : List.ofFn hTapprox.eigenvalues₀ = List.ofFn f := by
      have hsort := hTapprox.sort_roots_charpoly_eq_eigenvalues₀
      rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort] at hsort
      simp only [Function.comp_def, RCLike.re_to_real] at hsort
      rw [← hsort]
      apply List.mergeSort_of_pairwise
      simp only [decide_eq_true_eq]
      exact List.sortedGE_iff_pairwise.mp hanti.sortedGE_ofFn
    exact congrFun (List.ofFn_injective hlist)
  have hspec_dist :
      √(∑ i : Fin (Fintype.card (Fin n)), (hT₁.eigenvalues₀ i - hTapprox.eigenvalues₀ i) ^ 2) =
        √(n : ℝ) * γ := by
    have hsum :
        ∑ i : Fin (Fintype.card (Fin n)), (hT₁.eigenvalues₀ i - hTapprox.eigenvalues₀ i) ^ 2 =
          (n : ℝ) * γ ^ 2 := by
      have hterm : ∀ i : Fin (Fintype.card (Fin n)),
          (hT₁.eigenvalues₀ i - hTapprox.eigenvalues₀ i) ^ 2 = γ ^ 2 := fun i ↦ by
        rw [heig i]; ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hγ]
  exact ⟨hnorm, hspec_dist⟩

end ShiftAndBhatia

/-! ### 4. Scalar Shifts, General Bounds, and Explicit Banded Upper Bounds -/

section BoundsAndTheorem34

/-- `δ I_n` is `(2k + 1)`-banded Toeplitz for any `n, k : ℕ`. -/
theorem smul_one_mem_bandedToeplitz (n k : ℕ) (δ : ℝ) :
    (δ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsToeplitz ∧
      (δ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsBanded k :=
  ⟨isToeplitz_smul_one δ, isBanded_smul_one k δ⟩

/-- For `1 ≤ n`, `δ I_n` is positive semidefinite iff `0 ≤ δ`. -/
theorem smul_one_posSemidef_iff {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) :
    (δ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ↔ 0 ≤ δ := by
  constructor
  · intro hpsd
    have hdiag := hpsd.diag_nonneg (i := ⟨0, hn⟩)
    simpa [Matrix.smul_apply, Matrix.one_apply_eq] using hdiag
  · intro hδ
    exact PosSemidef.one.smul hδ

/-- `max 0 δ • 1` belongs to `Matrix.bandedToeplitzPsdSet n k`. -/
theorem max_zero_smul_one_mem_psdSet (n k : ℕ) (δ : ℝ) :
    (max 0 δ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∈ bandedToeplitzPsdSet n k :=
  ⟨isToeplitz_smul_one _, isBanded_smul_one k _, PosSemidef.one.smul (le_max_left 0 δ)⟩

/-- Symmetric-part nearness bounds for `k ≤ n`:
`δ_F^+(T_{1,(k)}^*)² ≤ ‖T_{1,(k)}^*‖_F² = ∑ ((n - i)/2)(σ_i + τ_i)² + n δ²` and
`δ_F^+(T_{1,(k)}^*) ≤ Δ_F^+(T_{1,(k)}^*) ≤`
`min ‖T_{1,(k)}^* - max 0 δ I‖ ‖T_{1,(k)}^* - T̃_{(k)}^+‖`,
with `max 0 δ = 0` and `(T_{1,(k)}^*)_+ = 0` when `1 ≤ n` and all eigenvalues of `T_{1,(k)}^*`
are `≤ 0`. -/
theorem bandedToeplitzSymPart_psdDist_bounds {n k : ℕ} (hk : k ≤ n) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    let T₁ := bandedToeplitzSymPart n k σ δ τ
    psdDist T₁ ^ 2 ≤ ‖T₁‖ ^ 2 ∧
      ‖T₁‖ ^ 2 =
        (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j + τ j) ^ 2) + (n : ℝ) * δ ^ 2 ∧
      psdDist T₁ ≤ bandedToeplitzPsdDist n k T₁ ∧
      bandedToeplitzPsdDist n k T₁ ≤
        min ‖T₁ - max 0 δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖
            ‖T₁ - approxPsdBandedToeplitz n k σ δ τ‖ ∧
      ((1 ≤ n ∧ ∀ j : Fin n, (isHermitian_bandedToeplitzSymPart σ δ τ).eigenvalues j ≤ 0) →
        max 0 δ = 0 ∧ (isHermitian_symPart T₁).posSemidefPart = 0) := by
  intro T₁
  have h1 : psdDist T₁ ^ 2 ≤ ‖T₁‖ ^ 2 := by
    have hle : psdDist T₁ ≤ ‖T₁‖ := by
      simpa only [sub_zero] using psdDist_le_of_posSemidef
        (PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
    nlinarith [psdDist_nonneg T₁]
  have h2 : ‖T₁‖ ^ 2 =
      (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j + τ j) ^ 2) + (n : ℝ) * δ ^ 2 := by
    rw [show T₁ = bandedToeplitzSymPart n k σ δ τ from rfl, bandedToeplitzSymPart_def,
      frobenius_norm_sq_bandedToeplitz hk]
    have hsum : ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) *
          (((σ j + τ j) / 2) ^ 2 + ((σ j + τ j) / 2) ^ 2) =
        ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j + τ j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, add_comm]
  have h3 : psdDist T₁ ≤ bandedToeplitzPsdDist n k T₁ := psdDist_le_bandedToeplitzPsdDist n k T₁
  have h4 : bandedToeplitzPsdDist n k T₁ ≤
      min ‖T₁ - max 0 δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖
          ‖T₁ - approxPsdBandedToeplitz n k σ δ τ‖ :=
    le_min
      (bandedToeplitzPsdDist_le_of_mem (max_zero_smul_one_mem_psdSet n k δ))
      (bandedToeplitzPsdDist_le_of_mem (approxPsdBandedToeplitz_mem_psdSet n k σ δ τ))
  refine ⟨h1, h2, h3, h4, ?_⟩
  rintro ⟨hn, heig⟩
  have htr : T₁.trace = (n : ℝ) * δ := by
    simp [trace, T₁, bandedToeplitzSymPart_def]
  have hT₁ : T₁.IsHermitian := isHermitian_bandedToeplitzSymPart σ δ τ
  have hnd : (n : ℝ) * δ ≤ 0 := by
    rw [← htr, hT₁.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonpos fun j _ ↦ heig j
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ : δ ≤ 0 := nonpos_of_mul_nonpos_right hnd hn_pos
  have hsym : symPart (bandedToeplitz n k σ δ τ) = T₁ := symPart_bandedToeplitz σ δ τ
  have hcol := psdDist_eq_bandedToeplitzPsdDist_eq_norm_of_eigenvalues_nonpos hn σ δ τ heig
  refine ⟨max_eq_left hδ, ?_⟩
  have hmat_eq : symPart T₁ = symPart (bandedToeplitz n k σ δ τ) := by
    rw [hsym, symPart_def, (isSymm_bandedToeplitzSymPart (n := n) σ δ τ).eq,
      ← two_smul ℝ T₁, smul_smul]
    norm_num
  calc (isHermitian_symPart T₁).posSemidefPart
      = (isHermitian_symPart (bandedToeplitz n k σ δ τ)).posSemidefPart := by
        simp_rw [IsHermitian.posSemidefPart_eq_cfc, hmat_eq]
    _ = 0 := hcol.2.1

/-- General lower and upper bounds for the squared `(2k + 1)`-banded Toeplitz PSD distance:
`δ_F^+(T_{(k)})² ≤ Δ_F^+(T_{(k)})² ≤`
`min ‖T_{1,(k)}^* - max 0 δ I‖ ‖T_{1,(k)}^* - T̃_{(k)}^+‖² + ‖T_{2,(k)}^* - δ I‖²`. -/
theorem bandedToeplitz_psdDist_bounds (n k : ℕ) (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    psdDist (bandedToeplitz n k σ δ τ) ^ 2 ≤
        bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) ^ 2 ∧
      bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) ^ 2 ≤
        min ‖bandedToeplitzSymPart n k σ δ τ - max 0 δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖
            ‖bandedToeplitzSymPart n k σ δ τ - approxPsdBandedToeplitz n k σ δ τ‖ ^ 2 +
          ‖bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
  set T := bandedToeplitz n k σ δ τ
  set T₁ := bandedToeplitzSymPart n k σ δ τ
  have hlo : psdDist T ^ 2 ≤ bandedToeplitzPsdDist n k T ^ 2 := by
    have hle := psdDist_le_bandedToeplitzPsdDist n k T
    nlinarith [psdDist_nonneg T]
  have h1 := bandedToeplitzPsdDist_sq_le_symPart_add_skewPart σ δ τ
    (max_zero_smul_one_mem_psdSet n k δ)
  have h2 := bandedToeplitzPsdDist_sq_le_symPart_add_skewPart σ δ τ
    (approxPsdBandedToeplitz_mem_psdSet n k σ δ τ)
  refine ⟨hlo, ?_⟩
  rcases le_total ‖T₁ - max 0 δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖
      ‖T₁ - approxPsdBandedToeplitz n k σ δ τ‖ with hle | hge
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hge]

/-- Equality collapse when `1 ≤ n` and all eigenvalues of `T_{1,(k)}^*` are nonpositive:
`δ ≤ 0` and `δ_F^+(T_{(k)}) = Δ_F^+(T_{(k)}) = ‖T_{(k)}‖_F`. -/
theorem bandedToeplitz_psdDist_eq_norm_of_eigenvalues_nonpos {n k : ℕ} (hn : 1 ≤ n)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ)
    (heig : ∀ j : Fin n, (isHermitian_bandedToeplitzSymPart σ δ τ).eigenvalues j ≤ 0) :
    δ ≤ 0 ∧
      psdDist (bandedToeplitz n k σ δ τ) = bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) ∧
      bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) = ‖bandedToeplitz n k σ δ τ‖ := by
  have h := psdDist_eq_bandedToeplitzPsdDist_eq_norm_of_eigenvalues_nonpos hn σ δ τ heig
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma bandedToeplitz_sum_add_sub_sq (n k : ℕ) (σ τ : Fin k → ℝ) :
    (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j + τ j) ^ 2) +
        (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j - τ j) ^ 2) =
      ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j ^ 2 + τ j ^ 2) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Upper bound for the squared `(2k + 1)`-banded Toeplitz structured PSD distance when `k ≤ n`
and `0 < δ`:
`Δ_F^+(T_{(k)})² ≤`
`min (∑ (n - i)(σ_i² + τ_i²)) (n max(0, ∑ |σ_i + τ_i| - δ)² + ∑ ((n - i)/2)(σ_i - τ_i)²)`. -/
theorem bandedToeplitz_psdDist_sq_upper_of_pos {n k : ℕ} (hk : k ≤ n) (σ : Fin k → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (τ : Fin k → ℝ) :
    bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) ^ 2 ≤
      min (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j ^ 2 + τ j ^ 2))
        ((n : ℝ) * max 0 ((∑ j : Fin k, |σ j + τ j|) - δ) ^ 2 +
          ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j - τ j) ^ 2) := by
  have hmax : max 0 δ = δ := max_eq_right hδ.le
  have hterm1 :
      ‖bandedToeplitzSymPart n k σ δ τ - max 0 δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 +
          ‖bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 =
        ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j ^ 2 + τ j ^ 2) := by
    have hsym_sq :
        ‖bandedToeplitzSymPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 =
          ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j + τ j) ^ 2 := by
      rw [bandedToeplitzSymPart_def, bandedToeplitz_sub_smul_one, sub_self,
        frobenius_norm_sq_bandedToeplitz hk, zero_pow two_ne_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmax, hsym_sq, bandedToeplitzSkewPart_sub_diag_norm_sq hk,
      bandedToeplitz_sum_add_sub_sq]
  have hterm2 :
      ‖bandedToeplitzSymPart n k σ δ τ - approxPsdBandedToeplitz n k σ δ τ‖ ^ 2 +
          ‖bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 =
        (n : ℝ) * max 0 ((∑ j : Fin k, |σ j + τ j|) - δ) ^ 2 +
          ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j - τ j) ^ 2 := by
    have hspec := (approxPsdBandedToeplitz_spectral_dist_eq n k σ δ τ).1
    rw [hspec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), shiftGamma_def,
      bandedToeplitzSkewPart_sub_diag_norm_sq hk]
  have hbd1 := bandedToeplitzPsdDist_sq_le_symPart_add_skewPart σ δ τ
    (max_zero_smul_one_mem_psdSet n k δ)
  have hbd2 := bandedToeplitzPsdDist_sq_le_symPart_add_skewPart σ δ τ
    (approxPsdBandedToeplitz_mem_psdSet n k σ δ τ)
  rw [hterm1] at hbd1
  rw [hterm2] at hbd2
  exact le_min hbd1 hbd2

/-- Upper bound for the squared `(2k + 1)`-banded Toeplitz structured PSD distance when `k ≤ n`
and `δ ≤ 0`:
`Δ_F^+(T_{(k)})² ≤`
`min (∑ (n - i)(σ_i² + τ_i²) + n δ²) (n (∑ |σ_i + τ_i| - δ)² + ∑ ((n - i)/2)(σ_i - τ_i)²)`. -/
theorem bandedToeplitz_psdDist_sq_upper_of_nonpos {n k : ℕ} (hk : k ≤ n) (σ : Fin k → ℝ)
    {δ : ℝ} (hδ : δ ≤ 0) (τ : Fin k → ℝ) :
    bandedToeplitzPsdDist n k (bandedToeplitz n k σ δ τ) ^ 2 ≤
      min ((∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j ^ 2 + τ j ^ 2)) + (n : ℝ) * δ ^ 2)
        ((n : ℝ) * ((∑ j : Fin k, |σ j + τ j|) - δ) ^ 2 +
          ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j - τ j) ^ 2) := by
  have hmax : max 0 δ = 0 := max_eq_left hδ
  have hterm1 :
      ‖bandedToeplitzSymPart n k σ δ τ - max 0 δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 +
          ‖bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 =
        (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j ^ 2 + τ j ^ 2)) + (n : ℝ) * δ ^ 2 := by
    have hsym_sq :
        ‖bandedToeplitzSymPart n k σ δ τ‖ ^ 2 =
          (n : ℝ) * δ ^ 2 + ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j + τ j) ^ 2 := by
      rw [bandedToeplitzSymPart_def, frobenius_norm_sq_bandedToeplitz hk]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmax, zero_smul, sub_zero, hsym_sq, bandedToeplitzSkewPart_sub_diag_norm_sq hk]
    linarith [bandedToeplitz_sum_add_sub_sq n k σ τ]
  have hterm2 :
      ‖bandedToeplitzSymPart n k σ δ τ - approxPsdBandedToeplitz n k σ δ τ‖ ^ 2 +
          ‖bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 =
        (n : ℝ) * ((∑ j : Fin k, |σ j + τ j|) - δ) ^ 2 +
          ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) / 2 * (σ j - τ j) ^ 2 := by
    have hspec := (approxPsdBandedToeplitz_spectral_dist_eq n k σ δ τ).1
    have hnn : 0 ≤ (∑ j : Fin k, |σ j + τ j|) - δ := by
      have hs : 0 ≤ ∑ j : Fin k, |σ j + τ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    rw [hspec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), shiftGamma_def, max_eq_right hnn,
      bandedToeplitzSkewPart_sub_diag_norm_sq hk]
  have hbd1 := bandedToeplitzPsdDist_sq_le_symPart_add_skewPart σ δ τ
    (max_zero_smul_one_mem_psdSet n k δ)
  have hbd2 := bandedToeplitzPsdDist_sq_le_symPart_add_skewPart σ δ τ
    (approxPsdBandedToeplitz_mem_psdSet n k σ δ τ)
  rw [hterm1] at hbd1
  rw [hterm2] at hbd2
  exact le_min hbd1 hbd2

end BoundsAndTheorem34

/-! ### 5. Pentadiagonal Crossover at `n = 100` -/

section Example2

/-- Sub/superdiagonal parameter vector `[0.05, p]` of `T_{(2)}(p)`. -/
@[expose] def ex1Param (p : ℝ) : Fin 2 → ℝ := fun j ↦ if j.1 = 0 then 1 / 20 else p

theorem ex1Param_def (p : ℝ) :
    ex1Param p = fun j : Fin 2 ↦ if j.1 = 0 then 1 / 20 else p := rfl

/-- Symmetric pentadiagonal Toeplitz matrix `T_{(2)}(p) = (100; 2; [0.05, p], 0.1, [0.05, p])`. -/
def ex1Matrix (p : ℝ) : Matrix (Fin 100) (Fin 100) ℝ :=
  bandedToeplitz 100 2 (ex1Param p) (1 / 10) (ex1Param p)

/-- Upper-bound quantity `d₁(p) = ∑_{i=1}^2 ((100 - i) / 2)(σ_i + τ_i)²`. -/
def ex1D1 (p : ℝ) : ℝ :=
  ∑ i : Fin 2, ((100 - (i.1 + 1) : ℕ) : ℝ) / 2 * (ex1Param p i + ex1Param p i) ^ 2

/-- Upper-bound quantity `d₂(p) = 100 max(0, ∑_{i=1}^2 |σ_i + τ_i| - 0.1)²`. -/
def ex1D2 (p : ℝ) : ℝ :=
  (100 : ℝ) * max 0 ((∑ i : Fin 2, |ex1Param p i + ex1Param p i|) - (1 / 10 : ℝ)) ^ 2

/-- Skew-part energy `d₃(p) = ∑_{i=1}^2 ((100 - i) / 2)(σ_i - τ_i)²`. -/
def ex1D3 (p : ℝ) : ℝ :=
  ∑ i : Fin 2, ((100 - (i.1 + 1) : ℕ) : ℝ) / 2 * (ex1Param p i - ex1Param p i) ^ 2

theorem ex1D1_eq (p : ℝ) : ex1D1 p = 99 / 200 + 196 * p ^ 2 := by
  simp only [ex1D1, ex1Param_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  norm_num
  ring

theorem ex1D2_eq (p : ℝ) : ex1D2 p = 400 * p ^ 2 := by
  simp only [ex1D2, ex1Param_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  norm_num
  ring

@[simp] theorem ex1D3_eq_zero (p : ℝ) : ex1D3 p = 0 := by
  simp [ex1D3]

/-- Banded structured PSD distance upper bound applied to `ex1Matrix p`:
`Δ_F^+(T_{(2)}(p))² ≤ min { d₁(p), d₂(p) } + d₃(p)` for every `p : ℝ`. -/
theorem ex1_upper_bound (p : ℝ) :
    bandedToeplitzPsdDist 100 2 (ex1Matrix p) ^ 2 ≤ min (ex1D1 p) (ex1D2 p) + ex1D3 p := by
  have h := bandedToeplitz_psdDist_sq_upper_of_pos (n := 100) (k := 2) (by norm_num)
    (ex1Param p) (by norm_num : (0 : ℝ) < 1 / 10) (ex1Param p)
  have hd1 : ∑ j : Fin 2, ((100 - (j.1 + 1) : ℕ) : ℝ) * (ex1Param p j ^ 2 + ex1Param p j ^ 2) =
      ex1D1 p := by
    simp only [ex1D1, Fin.sum_univ_two]
    ring
  have hd2 : ((100 : ℕ) : ℝ) *
        max 0 ((∑ j : Fin 2, |ex1Param p j + ex1Param p j|) - (1 / 10 : ℝ)) ^ 2 +
      ∑ j : Fin 2, ((100 - (j.1 + 1) : ℕ) : ℝ) / 2 * (ex1Param p j - ex1Param p j) ^ 2 =
      ex1D2 p + ex1D3 p := by
    simp only [ex1D2, ex1D3, Fin.sum_univ_two]
    norm_num
  change bandedToeplitzPsdDist 100 2 (ex1Matrix p) ^ 2 ≤
      min (∑ j : Fin 2, ((100 - (j.1 + 1) : ℕ) : ℝ) * (ex1Param p j ^ 2 + ex1Param p j ^ 2))
        (((100 : ℕ) : ℝ) *
            max 0 ((∑ j : Fin 2, |ex1Param p j + ex1Param p j|) - (1 / 10 : ℝ)) ^ 2 +
          ∑ j : Fin 2, ((100 - (j.1 + 1) : ℕ) : ℝ) / 2 * (ex1Param p j - ex1Param p j) ^ 2) at h
  rw [hd1, hd2, ex1D3_eq_zero, add_zero] at h
  simpa only [ex1D3_eq_zero, add_zero] using h

/-- Crossover (`0.04 ≤ p ≤ 0.0492`): `d₂(p) < d₁(p)`, so `min { d₁(p), d₂(p) } + d₃(p) = d₂(p)`. -/
theorem ex1_d2_lt_d1 {p : ℝ} (hp : p ∈ Set.Icc (0.04 : ℝ) 0.0492) :
    ex1D2 p < ex1D1 p ∧ min (ex1D1 p) (ex1D2 p) + ex1D3 p = ex1D2 p := by
  have hlt : ex1D2 p < ex1D1 p := by
    rw [ex1D1_eq, ex1D2_eq]
    nlinarith [hp.1, hp.2]
  exact ⟨hlt, by rw [min_eq_right hlt.le, ex1D3_eq_zero, add_zero]⟩

/-- Crossover (`0.0493 ≤ p ≤ 0.06`): `d₁(p) < d₂(p)`, so `min { d₁(p), d₂(p) } + d₃(p) = d₁(p)`. -/
theorem ex1_d1_lt_d2 {p : ℝ} (hp : p ∈ Set.Icc (0.0493 : ℝ) 0.06) :
    ex1D1 p < ex1D2 p ∧ min (ex1D1 p) (ex1D2 p) + ex1D3 p = ex1D1 p := by
  have hlt : ex1D1 p < ex1D2 p := by
    rw [ex1D1_eq, ex1D2_eq]
    nlinarith [hp.1, hp.2]
  exact ⟨hlt, by rw [min_eq_left hlt.le, ex1D3_eq_zero, add_zero]⟩

end Example2

end Papers.arxiv_2204_05812
