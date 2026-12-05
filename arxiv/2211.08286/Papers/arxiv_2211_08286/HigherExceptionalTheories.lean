module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Sun, "U-duality and Courant Algebroid
   in Exceptional Field Theory", arXiv:2211.08286 (v1), https://arxiv.org/abs/2211.08286.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.CourantAlgebroid.HigherCourant
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2211_08286.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis

/-!
# Higher Exceptional Field Theories (`E₆`, `E₇`), `E_d` Extended Bundles, and Table 1

Formalization of Section 6 and Table 1 of Rui Sun, *U-duality and Courant Algebroid in
Exceptional Field Theory* (`arXiv:2211.08286v1`), under standard Lean axioms:

1. **`E₆` Exceptional Field Theory**: `27`-dimensional extended index `E6Index` (`6 + 15 + 6`),
   6D Levi-Civita dualizations `e6DualTrivector`, `e6DualScalar`, and printed `e6DualScalarPaper`,
   `27 × 27` upper-triangular generalized vielbein `e6Vielbein`, unit-determinant theorem,
   symmetry and `Matrix.PosDef` of `e6GenMetric`, the `3`-term `E₆` Lagrangian density
   `e6LagrangianDensity`, vanishing of internal alternating `7`-forms on `ℝ⁶` (non-dynamical
   6-form field strength), and degree-`2` higher Courant Jacobiator closure.
2. **`E₇` Exceptional Field Theory**: `56`-dimensional extended index `E7Index`
   (`7 + 21 + 21 + 7`), 7D dualizations `e7DualFourVector`, `e7DualVector`, and `e7MixedTensor`,
   `56 × 56` `4 × 4` block upper-triangular generalized vielbein `e7Vielbein`, unit-determinant
   theorem, symmetry and `Matrix.PosDef` of `e7GenMetric`, the `3`-term `E₇` Lagrangian density
   `e7LagrangianDensity`, the coupled `7`-form field strength `e7SevenFormStrength` with
   skew-symmetry, and degree-`5` higher Courant bracket and exact Jacobiator closure.
3. **`E_d` Extended Bundles, Duality, Anchor Reduction, Table 1, and Doubled Dimensions**:
   coordinate-free extended fiber `ExtendedFiber V` and U-dual fiber `DualExtendedFiber V`,
   canonical bilinear pairing `extendedFiberPairing` with nondegeneracy on `Fin d → ℝ`, weak-
   constraint anchor reduction `tildeG`, Table 1 coset scalar counts and fiber dimensions for
   `d = 2..7`, and doubled M-theory total dimensions `15, 16, 17, 18, 19` for `d = 4..8`.

## Main declarations

- `Papers.«arxiv-2211.08286».E6Index`, `Papers.«arxiv-2211.08286».card_e6Index`,
  `Papers.«arxiv-2211.08286».e6DualTrivector`, `Papers.«arxiv-2211.08286».e6DualTrivector_swap`,
  `Papers.«arxiv-2211.08286».e6DualScalar`, `Papers.«arxiv-2211.08286».e6Vielbein`,
  `Papers.«arxiv-2211.08286».isUnit_det_e6Vielbein`, `Papers.«arxiv-2211.08286».e6GenMetric`,
  `Papers.«arxiv-2211.08286».posDef_e6GenMetric`, `Papers.«arxiv-2211.08286».e6LagrangianDensity`,
  `Papers.«arxiv-2211.08286».e6LagrangianDensity_invariant`,
  `Papers.«arxiv-2211.08286».alternatingMap_seven_finSix_eq_zero`,
  `Papers.«arxiv-2211.08286».e6_courant_jacobiator_isClosed`.
- `Papers.«arxiv-2211.08286».E7Index`, `Papers.«arxiv-2211.08286».card_e7Index`,
  `Papers.«arxiv-2211.08286».e7DualFourVector`, `Papers.«arxiv-2211.08286».e7DualFourVector_swap`,
  `Papers.«arxiv-2211.08286».e7DualVector`, `Papers.«arxiv-2211.08286».e7MixedTensor`,
  `Papers.«arxiv-2211.08286».e7SymplecticForm`, `Papers.«arxiv-2211.08286».e7Vielbein`,
  `Papers.«arxiv-2211.08286».e7Vielbein_symplectic_zeroVU`,
  `Papers.«arxiv-2211.08286».isUnit_det_e7Vielbein`, `Papers.«arxiv-2211.08286».e7GenMetric`,
  `Papers.«arxiv-2211.08286».posDef_e7GenMetric`,
  `Papers.«arxiv-2211.08286».e7LagrangianDensity`,
  `Papers.«arxiv-2211.08286».e7LagrangianDensity_invariant`,
  `Papers.«arxiv-2211.08286».e7SevenFormStrength`,
  `Papers.«arxiv-2211.08286».e7_fiveForm_courant_jacobiator_isClosed`.
- `Papers.«arxiv-2211.08286».ExtendedFiber`, `Papers.«arxiv-2211.08286».DualExtendedFiber`,
  `Papers.«arxiv-2211.08286».extendedFiberPairing`,
  `Papers.«arxiv-2211.08286».extendedFiberPairing_nondegenerate_fin`,
  `Papers.«arxiv-2211.08286».tildeG`, `Papers.«arxiv-2211.08286».tableOneCosetDim`,
  `Papers.«arxiv-2211.08286».doubledMTheoryDim`,
  `Papers.«arxiv-2211.08286».doubledMTheoryDim_values`.

## Source correspondence

- `main-M.tex`: Table 1 (`\label{tab1}`, lines 191–208),
  Introduction (`lines 210–215`), Section 6 (`\label{sec:e67}`, lines 1138–1245), including
  `\label{bein6}` and `\label{(E6lag)}` (lines 1149–1180), `\label{bein7}` (lines 1185–1229),
  and `$E_d$` extended bundles and doubled dimensions (lines 1230–1245).

## Formalization notes

- Discrepancies in Table 1 (`d = 6` bundle dimension), eq. `(6.2)` (`1 / 6` vs. `1 / 6!`), and
  eq. `(6.4)` (`E₇` vielbein `(3, 4)` block) are documented and refuted in
  `README.md#formalization-notes` and `Papers/arxiv-2211.08286/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08286

open Matrix BigOperators Finset Bundle Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Internal Matrix, Dual-Basis, and Alternating-Pairing Helpers -/

private lemma isSymm_of_posDef {n : Type*} {P : Matrix n n ℝ} (hP : P.PosDef) : P.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hP.isHermitian

private lemma isUnit_det_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A.det) : IsUnit A⁻¹.det :=
  isUnit_iff_exists_inv.mpr ⟨A.det, by rw [← det_mul, nonsing_inv_mul A hA, det_one]⟩

private lemma isUnit_det_smul_real {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ}
    (hc : c ≠ 0) {A : Matrix n n ℝ} (hA : IsUnit A.det) : IsUnit (c • A).det := by
  rw [det_smul]
  exact IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hc)) hA

private lemma posDef_gram_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : IsUnit E.det) : (E * Eᵀ).IsSymm ∧ (E * Eᵀ).PosDef := by
  have hpos : (E * Eᵀ).PosDef := posDef_mul_transpose_self hE
  exact ⟨isSymm_of_posDef hpos, hpos⟩

private lemma sum_swap22_gen {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h1 : ∀ g : ι → ι → ι → ℝ, (∑ b, ∑ c, ∑ d, g b c d) = ∑ c, ∑ d, ∑ b, g b c d :=
    fun g ↦ by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact Eq.trans (Finset.sum_congr rfl fun a _ ↦ h1 (f a)) (h1 fun a c d ↦ ∑ b, f a b c d)

private lemma sandwich_mul_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U X Y Z : Matrix ι ι ℝ} (hU : IsUnit U.det) :
    (U⁻¹ * X * (U⁻¹)ᵀ) * (Uᵀ * Y * U) * (U⁻¹ * Z * (U⁻¹)ᵀ) = U⁻¹ * (X * Y * Z) * (U⁻¹)ᵀ := by
  have hUtU : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv U hU, transpose_one]
  calc (U⁻¹ * X * (U⁻¹)ᵀ) * (Uᵀ * Y * U) * (U⁻¹ * Z * (U⁻¹)ᵀ)
      = U⁻¹ * X * ((U⁻¹)ᵀ * Uᵀ) * Y * (U * U⁻¹) * Z * (U⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
    _ = U⁻¹ * (X * Y * Z) * (U⁻¹)ᵀ := by
        rw [hUtU, mul_nonsing_inv U hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma sum_congr_pair_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A B : Matrix ι ι ℝ} (hU : IsUnit U.det) :
    (∑ K, ∑ L, (U⁻¹ * A * (U⁻¹)ᵀ) K L * (Uᵀ * B * U) K L) = ∑ K, ∑ L, A K L * B K L := by
  have hUtU : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv U hU, transpose_one]
  have htr : ∀ X Y : Matrix ι ι ℝ, (∑ K, ∑ L, X K L * Y K L) = (Xᵀ * Y).trace :=
    fun X Y ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
  rw [htr, htr, show (U⁻¹ * A * (U⁻¹)ᵀ)ᵀ * (Uᵀ * B * U) = U⁻¹ * (Aᵀ * B) * U by
    calc (U⁻¹ * A * (U⁻¹)ᵀ)ᵀ * (Uᵀ * B * U)
        = U⁻¹ * Aᵀ * ((U⁻¹)ᵀ * Uᵀ) * B * U := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = U⁻¹ * (Aᵀ * B) * U := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]]
  rw [trace_mul_cycle, mul_nonsing_inv U hU, Matrix.one_mul]

private lemma sum_congr_outer_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℝ} (hU : IsUnit U.det) (P Q : ι) :
    (∑ M', ∑ N', U P M' * U Q N' * (U⁻¹ * A * (U⁻¹)ᵀ) M' N') = A P Q := by
  have h1 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv U hU, transpose_one]
  calc (∑ M', ∑ N', U P M' * U Q N' * (U⁻¹ * A * (U⁻¹)ᵀ) M' N')
      = (U * (U⁻¹ * A * (U⁻¹)ᵀ) * Uᵀ) P Q := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ((U * U⁻¹) * A * ((U⁻¹)ᵀ * Uᵀ)) P Q := by simp only [Matrix.mul_assoc]
    _ = A P Q := by rw [mul_nonsing_inv U hU, h1, Matrix.one_mul, Matrix.mul_one]

private lemma lagrangianDensity3_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c₁ c₂ c₃ : ℝ) (M : Matrix ι ι ℝ) (dM : ι → Matrix ι ι ℝ)
    {U : Matrix ι ι ℝ} (hU : IsUnit U.det) :
    let M₁ := Uᵀ * M * U
    let dM₁ : ι → Matrix ι ι ℝ := fun N ↦ ∑ P : ι, U P N • (Uᵀ * dM P * U)
    c₁ * ∑ M', ∑ N', ∑ K, ∑ L, M₁⁻¹ M' N' * (-(M₁⁻¹ * dM₁ M' * M₁⁻¹)) K L * dM₁ N' K L -
      c₂ * ∑ M', ∑ N', ∑ K, ∑ L, M₁⁻¹ M' N' * (-(M₁⁻¹ * dM₁ N' * M₁⁻¹)) K L * dM₁ L M' K +
      c₃ * ∑ M', ∑ N', M₁⁻¹ M' N' *
        (∑ K, ∑ L, M₁⁻¹ K L * dM₁ M' K L) * (∑ K, ∑ L, M₁⁻¹ K L * dM₁ N' K L) =
    c₁ * ∑ M', ∑ N', ∑ K, ∑ L, M⁻¹ M' N' * (-(M⁻¹ * dM M' * M⁻¹)) K L * dM N' K L -
      c₂ * ∑ M', ∑ N', ∑ K, ∑ L, M⁻¹ M' N' * (-(M⁻¹ * dM N' * M⁻¹)) K L * dM L M' K +
      c₃ * ∑ M', ∑ N', M⁻¹ M' N' *
        (∑ K, ∑ L, M⁻¹ K L * dM M' K L) * (∑ K, ∑ L, M⁻¹ K L * dM N' K L) := by
  dsimp only
  have hMinv : (Uᵀ * M * U)⁻¹ = U⁻¹ * M⁻¹ * (U⁻¹)ᵀ := by
    have hUt : (Uᵀ)⁻¹ = (U⁻¹)ᵀ := Matrix.inv_eq_right_inv
      (by rw [← transpose_mul, nonsing_inv_mul U hU, transpose_one])
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hUt, Matrix.mul_assoc]
  let dM₁ : ι → Matrix ι ι ℝ := fun N ↦ ∑ P : ι, U P N • (Uᵀ * dM P * U)
  let dMInv := fun P ↦ -(M⁻¹ * dM P * M⁻¹)
  let dLog := fun P ↦ ∑ K : ι, ∑ L : ι, M⁻¹ K L * dM P K L
  have htr : ∀ X Y : Matrix ι ι ℝ, (∑ K, ∑ L, X K L * Y K L) = (Xᵀ * Y).trace :=
    fun X Y ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
  have hc_pair : ∀ (c : ℝ) (X Y : Matrix ι ι ℝ),
      (∑ K, ∑ L, c * X K L * Y K L) = c * (Xᵀ * Y).trace := fun c X Y ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, htr]
  have htrM : ((U⁻¹ * M⁻¹ * (U⁻¹)ᵀ))ᵀ = U⁻¹ * (M⁻¹)ᵀ * (U⁻¹)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hdMInv : ∀ N', -((Uᵀ * M * U)⁻¹ * dM₁ N' * (Uᵀ * M * U)⁻¹) =
      ∑ P, U P N' • (U⁻¹ * dMInv P * (U⁻¹)ᵀ) := fun N' ↦ by
    rw [hMinv]; dsimp only [dM₁]
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, sandwich_mul_gen hU]
    simp only [dMInv, Matrix.mul_neg, Matrix.neg_mul]
  have hdLog : ∀ N', (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * dM₁ N' K L) =
      ∑ P, U P N' * dLog P := fun N' ↦ by
    rw [htr, hMinv]; dsimp only [dM₁]; rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← htr, sum_congr_pair_gen hU]
  have ht1 : (∑ M', ∑ N', ∑ K, ∑ L, (Uᵀ * M * U)⁻¹ M' N' *
        (-((Uᵀ * M * U)⁻¹ * dM₁ M' * (Uᵀ * M * U)⁻¹)) K L * dM₁ N' K L) =
      ∑ P, ∑ Q, ∑ K, ∑ L, M⁻¹ P Q * dMInv P K L * dM Q K L := by
    have hinner : ∀ M' N', (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ M' N' *
        (-((Uᵀ * M * U)⁻¹ * dM₁ M' * (Uᵀ * M * U)⁻¹)) K L * dM₁ N' K L) =
        ∑ P, ∑ Q, (U P M' * U Q N' * (Uᵀ * M * U)⁻¹ M' N') *
          (∑ K, ∑ L, dMInv P K L * dM Q K L) := fun M' N' ↦ by
      rw [hc_pair, hdMInv M']; dsimp only [dM₁]
      rw [transpose_sum, Matrix.sum_mul, trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Matrix.mul_sum, trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul,
        ← htr, sum_congr_pair_gen hU]; ring
    simp_rw [hinner]; rw [sum_swap22_gen]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    simp_rw [← Finset.sum_mul, hMinv, sum_congr_outer_gen hU, Finset.mul_sum, mul_assoc]
  have ht2 : (∑ M', ∑ N', ∑ K, ∑ L, (Uᵀ * M * U)⁻¹ M' N' *
        (-((Uᵀ * M * U)⁻¹ * dM₁ N' * (Uᵀ * M * U)⁻¹)) K L * dM₁ L M' K) =
      ∑ M', ∑ N', ∑ K, ∑ L, M⁻¹ M' N' * dMInv N' K L * dM L M' K := by
    have hreord : ∀ (f : ι → ι → ι → ι → ℝ),
        (∑ M', ∑ N', ∑ K, ∑ L, f M' N' K L) = ∑ N', ∑ L, ∑ M', ∑ K, f M' N' K L := fun f ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      exact Eq.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm) Finset.sum_comm
    have hmat : ∀ N' L, (∑ M', ∑ K, (Uᵀ * M * U)⁻¹ M' N' *
        (-((Uᵀ * M * U)⁻¹ * dM₁ N' * (Uᵀ * M * U)⁻¹)) K L * dM₁ L M' K) =
        ∑ P, ∑ Q, U P N' * U Q L * (U⁻¹ * ((M⁻¹)ᵀ * dM Q * dMInv P) * (U⁻¹)ᵀ) N' L :=
      fun N' L ↦ by
        have hm1 : (∑ M', ∑ K, (Uᵀ * M * U)⁻¹ M' N' *
            (-((Uᵀ * M * U)⁻¹ * dM₁ N' * (Uᵀ * M * U)⁻¹)) K L * dM₁ L M' K) =
            (((Uᵀ * M * U)⁻¹)ᵀ * dM₁ L * (-((Uᵀ * M * U)⁻¹ * dM₁ N' * (Uᵀ * M * U)⁻¹))) N' L := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hm1, hdMInv N']; dsimp only [dM₁]; rw [hMinv, htrM, Matrix.mul_sum, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.smul_apply,
          smul_eq_mul, sandwich_mul_gen hU]
    conv_lhs => rw [hreord]
    conv_rhs => rw [hreord]
    rw [Finset.sum_congr rfl fun N' _ ↦ Finset.sum_congr rfl fun L _ ↦ hmat N' L, sum_swap22_gen]
    refine Finset.sum_congr rfl fun N' _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
    rw [sum_congr_outer_gen hU]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht3 : (∑ M', ∑ N', (Uᵀ * M * U)⁻¹ M' N' *
        (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * dM₁ M' K L) *
        (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * dM₁ N' K L)) =
      ∑ P, ∑ Q, M⁻¹ P Q * dLog P * dLog Q := by
    have hinner : ∀ M' N', (Uᵀ * M * U)⁻¹ M' N' *
        (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * dM₁ M' K L) *
        (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * dM₁ N' K L) =
        ∑ P, ∑ Q, (U P M' * U Q N' * (Uᵀ * M * U)⁻¹ M' N') * (dLog P * dLog Q) := fun M' N' ↦ by
      rw [hdLog M', hdLog N']
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner]; rw [sum_swap22_gen]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    simp_rw [← Finset.sum_mul, hMinv, sum_congr_outer_gen hU]; ring
  change c₁ * _ - c₂ * _ + c₃ * _ = c₁ * _ - c₂ * _ + c₃ * _
  rw [ht1, ht2, ht3]

/-! ### 1. `E₆` Exceptional Field Theory (Subsection 6.1) -/

/-- Extended `27`-dimensional index carrier `Fin 6 ⊕ (AntisymmPair 6 ⊕ Fin 6)` for `E₆`
exceptional field theory (`6 + 15 + 6 = 27`). -/
abbrev E6Index : Type := Fin 6 ⊕ (AntisymmPair 6 ⊕ Fin 6)

/-- The `E₆` extended index carrier `E6Index` has cardinality `27` (`6 + 15 + 6`). -/
theorem card_e6Index : Fintype.card E6Index = 27 := by
  rw [Fintype.card_sum, Fintype.card_sum, card_antisymmPair]
  decide

/-- Assemble a `3 × 3` block matrix on `E6Index` along the `6 + 15 + 6` splitting. -/
def e6FromBlocks (B₁₁ : Matrix (Fin 6) (Fin 6) ℝ) (B₁₂ : Matrix (Fin 6) (AntisymmPair 6) ℝ)
    (B₁₃ : Matrix (Fin 6) (Fin 6) ℝ) (B₂₁ : Matrix (AntisymmPair 6) (Fin 6) ℝ)
    (B₂₂ : Matrix (AntisymmPair 6) (AntisymmPair 6) ℝ) (B₂₃ : Matrix (AntisymmPair 6) (Fin 6) ℝ)
    (B₃₁ : Matrix (Fin 6) (Fin 6) ℝ) (B₃₂ : Matrix (Fin 6) (AntisymmPair 6) ℝ)
    (B₃₃ : Matrix (Fin 6) (Fin 6) ℝ) : Matrix E6Index E6Index ℝ :=
  fromBlocks B₁₁ (fromCols B₁₂ B₁₃) (fromRows B₂₁ B₃₁) (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃)

/-- Definitional formula for `e6FromBlocks`. -/
theorem e6FromBlocks_def (B₁₁ : Matrix (Fin 6) (Fin 6) ℝ)
    (B₁₂ : Matrix (Fin 6) (AntisymmPair 6) ℝ) (B₁₃ : Matrix (Fin 6) (Fin 6) ℝ)
    (B₂₁ : Matrix (AntisymmPair 6) (Fin 6) ℝ)
    (B₂₂ : Matrix (AntisymmPair 6) (AntisymmPair 6) ℝ) (B₂₃ : Matrix (AntisymmPair 6) (Fin 6) ℝ)
    (B₃₁ : Matrix (Fin 6) (Fin 6) ℝ) (B₃₂ : Matrix (Fin 6) (AntisymmPair 6) ℝ)
    (B₃₃ : Matrix (Fin 6) (Fin 6) ℝ) :
    e6FromBlocks B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      fromBlocks B₁₁ (fromCols B₁₂ B₁₃) (fromRows B₂₁ B₃₁) (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃) := by
  rfl

/-- Six-dimensional dualized trivector
`V^{ikl} = (1 / 6) (√|det g|)⁻¹ ∑_{m,n,j} ε^{iklmnj} C_{mnj}` of an internal 3-form `C₃`. -/
def e6DualTrivector (g : Matrix (Fin 6) (Fin 6) ℝ) (C3 : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (i k l : Fin 6) : ℝ :=
  (6⁻¹ : ℝ) * (Real.sqrt |g.det|)⁻¹ *
    ∑ m : Fin 6, ∑ n : Fin 6, ∑ j : Fin 6, leviCivita ![i, k, l, m, n, j] * C3 m n j

/-- Pointwise evaluation formula for `e6DualTrivector`. -/
@[simp, grind =] theorem e6DualTrivector_apply (g : Matrix (Fin 6) (Fin 6) ℝ)
    (C3 : Fin 6 → Fin 6 → Fin 6 → ℝ) (i k l : Fin 6) :
    e6DualTrivector g C3 i k l = (6⁻¹ : ℝ) * (Real.sqrt |g.det|)⁻¹ *
      ∑ m : Fin 6, ∑ n : Fin 6, ∑ j : Fin 6, leviCivita ![i, k, l, m, n, j] * C3 m n j := by
  rfl

/-- Skew-symmetry `V^{kil} = -V^{ikl}` of `e6DualTrivector` in its first two indices. -/
theorem e6DualTrivector_swap (g : Matrix (Fin 6) (Fin 6) ℝ) (C3 : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (i k l : Fin 6) : e6DualTrivector g C3 k i l = -e6DualTrivector g C3 i k l := by
  simp only [e6DualTrivector_apply, ← mul_neg]
  congr 2
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (![k, i, l, m, n, j] : Fin 6 → Fin 6) =
      ![i, k, l, m, n, j] ∘ Equiv.swap (0 : Fin 6) 1 := by ext r; fin_cases r <;> rfl
  rw [hidx, leviCivita_swap _ (by decide : (0 : Fin 6) ≠ 1), neg_mul]

/-- Six-dimensional dual scalar `U = (1 / 720) (√|det g|)⁻¹ ∑_{i₁..i₆} ε^{i₁..i₆} C_{i₁..i₆}`
using the standard `1 / 6!` exterior-form normalization. -/
def e6DualScalar (g : Matrix (Fin 6) (Fin 6) ℝ)
    (C6 : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  (720⁻¹ : ℝ) * (Real.sqrt |g.det|)⁻¹ *
    ∑ i₁ : Fin 6, ∑ i₂ : Fin 6, ∑ i₃ : Fin 6, ∑ i₄ : Fin 6, ∑ i₅ : Fin 6, ∑ i₆ : Fin 6,
      leviCivita ![i₁, i₂, i₃, i₄, i₅, i₆] * C6 i₁ i₂ i₃ i₄ i₅ i₆

/-- Definitional formula for `e6DualScalar`. -/
theorem e6DualScalar_def (g : Matrix (Fin 6) (Fin 6) ℝ)
    (C6 : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) :
    e6DualScalar g C6 = (720⁻¹ : ℝ) * (Real.sqrt |g.det|)⁻¹ *
      ∑ i₁ : Fin 6, ∑ i₂ : Fin 6, ∑ i₃ : Fin 6, ∑ i₄ : Fin 6, ∑ i₅ : Fin 6, ∑ i₆ : Fin 6,
        leviCivita ![i₁, i₂, i₃, i₄, i₅, i₆] * C6 i₁ i₂ i₃ i₄ i₅ i₆ := by rfl

/-- Six-dimensional dual scalar with the `(1 / 6)` prefactor appearing in the source text,
recording the `1 / 6` vs. `1 / 6!` convention alongside `e6DualScalar`. -/
def e6DualScalarPaper (g : Matrix (Fin 6) (Fin 6) ℝ)
    (C6 : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  (6⁻¹ : ℝ) * (Real.sqrt |g.det|)⁻¹ *
    ∑ i₁ : Fin 6, ∑ i₂ : Fin 6, ∑ i₃ : Fin 6, ∑ i₄ : Fin 6, ∑ i₅ : Fin 6, ∑ i₆ : Fin 6,
      leviCivita ![i₁, i₂, i₃, i₄, i₅, i₆] * C6 i₁ i₂ i₃ i₄ i₅ i₆

/-- Comparison `e6DualScalarPaper = 120 * e6DualScalar` between the printed `(1 / 6)` and
standard `(1 / 6!)` conventions. -/
theorem e6DualScalarPaper_eq_mul_e6DualScalar (g : Matrix (Fin 6) (Fin 6) ℝ)
    (C6 : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) :
    e6DualScalarPaper g C6 = 120 * e6DualScalar g C6 := by
  dsimp only [e6DualScalarPaper, e6DualScalar]
  ring

/-- `27 × 27` block upper-triangular generalized vielbein `E_M{}^N` of `E₆` exceptional field
theory on `E6Index`, with inverse-vielbein `e⁻¹ᵀ` on the `15 × 15` 2-form sector. -/
def e6Vielbein (e : Matrix (Fin 6) (Fin 6) ℝ) (C3 V : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (U_sc : ℝ) : Matrix E6Index E6Index ℝ :=
  let s := (Real.sqrt |e.det|)⁻¹
  let eInvT := e⁻¹ᵀ
  e6FromBlocks
    (s • e)
    (of fun μ p ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j : Fin 6, e μ j * C3 j p.1.1 p.1.2)
    (of fun μ i₃ ↦
      s * ((2⁻¹ : ℝ) * U_sc * e μ i₃ +
        (4⁻¹ : ℝ) * ∑ ν : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, e ν i₃ * C3 μ j k * V ν j k))
    0
    (s • wedgeTwoMatrix eInvT)
    (of fun p i₃ ↦ -(Real.sqrt 2)⁻¹ * s *
      ∑ j₁ : Fin 6, ∑ j₂ : Fin 6, eInvT p.1.1 j₁ * eInvT p.1.2 j₂ * V j₁ j₂ i₃)
    0
    0
    ((s * (e.det)⁻¹) • e)

/-- Determinant formula for `e6Vielbein` via block upper-triangularity. -/
theorem det_e6Vielbein (e : Matrix (Fin 6) (Fin 6) ℝ) (C3 V : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (U_sc : ℝ) :
    (e6Vielbein e C3 V U_sc).det =
      ((Real.sqrt |e.det|)⁻¹ • e).det *
        (((Real.sqrt |e.det|)⁻¹ • wedgeTwoMatrix e⁻¹ᵀ).det *
          (((Real.sqrt |e.det|)⁻¹ * (e.det)⁻¹) • e).det) := by
  have hz : fromRows (0 : Matrix (AntisymmPair 6) (Fin 6) ℝ) (0 : Matrix (Fin 6) (Fin 6) ℝ) = 0 :=
    fromRows_zero
  rw [e6Vielbein, e6FromBlocks, hz, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]

/-- Whenever `IsUnit e.det`, the `27 × 27` `E₆` generalized vielbein `e6Vielbein e C3 V U_sc`
has invertible determinant. -/
theorem isUnit_det_e6Vielbein {e : Matrix (Fin 6) (Fin 6) ℝ} (he : IsUnit e.det)
    (C3 V : Fin 6 → Fin 6 → Fin 6 → ℝ) (U_sc : ℝ) :
    IsUnit (e6Vielbein e C3 V U_sc).det := by
  have hdet : e.det ≠ 0 := isUnit_iff_ne_zero.mp he
  have hs : (Real.sqrt |e.det|)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr hdet)).ne'
  have h11 : IsUnit ((Real.sqrt |e.det|)⁻¹ • e).det := isUnit_det_smul_real hs he
  have heInvT : IsUnit e⁻¹ᵀ.det := by
    rw [det_transpose]
    exact isUnit_det_inv he
  have h22 : IsUnit ((Real.sqrt |e.det|)⁻¹ • wedgeTwoMatrix e⁻¹ᵀ).det :=
    isUnit_det_smul_real hs (isUnit_det_wedgeTwoMatrix heInvT)
  have h33 : IsUnit (((Real.sqrt |e.det|)⁻¹ * (e.det)⁻¹) • e).det :=
    isUnit_det_smul_real (mul_ne_zero hs (inv_ne_zero hdet)) he
  rw [det_e6Vielbein]
  exact h11.mul (h22.mul h33)

/-- `27 × 27` `E₆` generalized metric `M_{MN} = E_M{}^K δ_{KL} E^L{}_N = E * Eᵀ`. -/
def e6GenMetric (e : Matrix (Fin 6) (Fin 6) ℝ) (C3 V : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (U_sc : ℝ) : Matrix E6Index E6Index ℝ :=
  e6Vielbein e C3 V U_sc * (e6Vielbein e C3 V U_sc)ᵀ

/-- Definitional formula for `e6GenMetric`. -/
theorem e6GenMetric_def (e : Matrix (Fin 6) (Fin 6) ℝ) (C3 V : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (U_sc : ℝ) :
    e6GenMetric e C3 V U_sc = e6Vielbein e C3 V U_sc * (e6Vielbein e C3 V U_sc)ᵀ := by
  rfl

/-- Symmetry and strict positive definiteness of `e6GenMetric` whenever `IsUnit e.det`. -/
theorem posDef_e6GenMetric {e : Matrix (Fin 6) (Fin 6) ℝ} (he : IsUnit e.det)
    (C3 V : Fin 6 → Fin 6 → Fin 6 → ℝ) (U_sc : ℝ) :
    (e6GenMetric e C3 V U_sc).IsSymm ∧ (e6GenMetric e C3 V U_sc).PosDef :=
  posDef_gram_of_isUnit (isUnit_det_e6Vielbein he C3 V U_sc)

/-- Three-term `E₆` exceptional field theory scalar Lagrangian density parametrized by the
generalized metric `M` (`27 × 27`) and its extended derivatives `dM`. -/
def e6LagrangianDensity (M : Matrix E6Index E6Index ℝ)
    (dM : E6Index → Matrix E6Index E6Index ℝ) : ℝ :=
  let MInv := M⁻¹
  let dMInv := fun N ↦ -(MInv * dM N * MInv)
  let dLog := fun P ↦ ∑ K : E6Index, ∑ L : E6Index, MInv K L * dM P K L
  (24⁻¹ : ℝ) * ∑ M', ∑ N', ∑ K, ∑ L, MInv M' N' * dMInv M' K L * dM N' K L -
    (2⁻¹ : ℝ) * ∑ M', ∑ N', ∑ K, ∑ L, MInv M' N' * dMInv N' K L * dM L M' K +
    (19 / 9720 : ℝ) * ∑ M', ∑ N', MInv M' N' * dLog M' * dLog N'

/-- Induced global linear transformation on `E₆` extended derivatives `∂_N M_{KL}`. -/
def e6TransformDeriv (U : Matrix E6Index E6Index ℝ)
    (dM : E6Index → Matrix E6Index E6Index ℝ) (N : E6Index) :
    Matrix E6Index E6Index ℝ := ∑ P : E6Index, U P N • (Uᵀ * dM P * U)

/-- Global congruence invariance of `e6LagrangianDensity` under any invertible `27 × 27` `U`. -/
theorem e6LagrangianDensity_invariant (M : Matrix E6Index E6Index ℝ)
    (dM : E6Index → Matrix E6Index E6Index ℝ) {U : Matrix E6Index E6Index ℝ}
    (hU : IsUnit U.det) :
    e6LagrangianDensity (Uᵀ * M * U) (e6TransformDeriv U dM) = e6LagrangianDensity M dM := by
  unfold e6LagrangianDensity e6TransformDeriv
  dsimp only
  exact lagrangianDensity3_invariant (24⁻¹ : ℝ) (2⁻¹ : ℝ) (19 / 9720 : ℝ) M dM hU

/-- On a 6-dimensional internal space `Fin 6 → ℝ`, every alternating `7`-form vanishes identically
(by the pigeonhole principle `Fintype.card (Fin 6) < Fintype.card (Fin 7)`), explaining why
the 6-form gauge potential carries no dynamical 7-form internal field strength in `E₆`. -/
theorem alternatingMap_seven_finSix_eq_zero (f : (Fin 6 → ℝ) [⋀^Fin 7]→ₗ[ℝ] ℝ) :
    f = 0 := by
  let b := Pi.basisFun ℝ (Fin 6)
  refine b.ext_alternating fun v hv ↦ ?_
  obtain ⟨a, b', hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt v (by decide)
  exact absurd heq (hv.ne hab)

/-- Degree-`2` higher Courant Jacobiator closure for `TM ⊕ Λ² T*M` sections in `E₆`
exceptional field theory (`d(J(e₁, e₂, e₃).2) = 0`), governing 3-form gauge invariance. -/
theorem e6_courant_jacobiator_isClosed {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (e₁ e₂ e₃ : HigherCourant.Section I M 2) :
    mextDerivₗ I 2 (HigherCourant.jacobiator e₁ e₂ e₃).2 = 0 :=
  HigherCourant.jacobiator_isClosed e₁ e₂ e₃

/-! ### 2. `E₇` Exceptional Field Theory (Subsection 6.2) -/

/-- Extended `56`-dimensional index carrier `(Fin 7 ⊕ AntisymmPair 7) ⊕ (AntisymmPair 7 ⊕ Fin 7)`
for `E₇` exceptional field theory (`7 + 21 + 21 + 7 = 56`). -/
abbrev E7Index : Type := (Fin 7 ⊕ AntisymmPair 7) ⊕ (AntisymmPair 7 ⊕ Fin 7)

/-- The `E₇` extended index carrier `E7Index` has cardinality `56` (`7 + 21 + 21 + 7`). -/
theorem card_e7Index : Fintype.card E7Index = 56 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, card_antisymmPair]
  decide

/-- Assemble a `4 × 4` block matrix on `E7Index` along `(7 + 21) + (21 + 7)`. -/
def e7FromBlocks
    (B₁₁ : Matrix (Fin 7) (Fin 7) ℝ) (B₁₂ : Matrix (Fin 7) (AntisymmPair 7) ℝ)
    (B₁₃ : Matrix (Fin 7) (AntisymmPair 7) ℝ) (B₁₄ : Matrix (Fin 7) (Fin 7) ℝ)
    (B₂₁ : Matrix (AntisymmPair 7) (Fin 7) ℝ) (B₂₂ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ)
    (B₂₃ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ) (B₂₄ : Matrix (AntisymmPair 7) (Fin 7) ℝ)
    (B₃₁ : Matrix (AntisymmPair 7) (Fin 7) ℝ) (B₃₂ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ)
    (B₃₃ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ) (B₃₄ : Matrix (AntisymmPair 7) (Fin 7) ℝ)
    (B₄₁ : Matrix (Fin 7) (Fin 7) ℝ) (B₄₂ : Matrix (Fin 7) (AntisymmPair 7) ℝ)
    (B₄₃ : Matrix (Fin 7) (AntisymmPair 7) ℝ) (B₄₄ : Matrix (Fin 7) (Fin 7) ℝ) :
    Matrix E7Index E7Index ℝ :=
  fromBlocks
    (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) (fromBlocks B₁₃ B₁₄ B₂₃ B₂₄)
    (fromBlocks B₃₁ B₃₂ B₄₁ B₄₂) (fromBlocks B₃₃ B₃₄ B₄₃ B₄₄)

/-- Definitional formula for `e7FromBlocks`. -/
theorem e7FromBlocks_def
    (B₁₁ : Matrix (Fin 7) (Fin 7) ℝ) (B₁₂ : Matrix (Fin 7) (AntisymmPair 7) ℝ)
    (B₁₃ : Matrix (Fin 7) (AntisymmPair 7) ℝ) (B₁₄ : Matrix (Fin 7) (Fin 7) ℝ)
    (B₂₁ : Matrix (AntisymmPair 7) (Fin 7) ℝ) (B₂₂ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ)
    (B₂₃ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ) (B₂₄ : Matrix (AntisymmPair 7) (Fin 7) ℝ)
    (B₃₁ : Matrix (AntisymmPair 7) (Fin 7) ℝ) (B₃₂ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ)
    (B₃₃ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ) (B₃₄ : Matrix (AntisymmPair 7) (Fin 7) ℝ)
    (B₄₁ : Matrix (Fin 7) (Fin 7) ℝ) (B₄₂ : Matrix (Fin 7) (AntisymmPair 7) ℝ)
    (B₄₃ : Matrix (Fin 7) (AntisymmPair 7) ℝ) (B₄₄ : Matrix (Fin 7) (Fin 7) ℝ) :
    e7FromBlocks B₁₁ B₁₂ B₁₃ B₁₄ B₂₁ B₂₂ B₂₃ B₂₄ B₃₁ B₃₂ B₃₃ B₃₄ B₄₁ B₄₂ B₄₃ B₄₄ =
      fromBlocks
        (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) (fromBlocks B₁₃ B₁₄ B₂₃ B₂₄)
        (fromBlocks B₃₁ B₃₂ B₄₁ B₄₂) (fromBlocks B₃₃ B₃₄ B₄₃ B₄₄) := by rfl

/-- Seven-dimensional dual 4-vector `V^{i₁..i₄} = (1 / 6) ∑_{j₁..j₃} ε^{i₁..i₄ j₁..j₃} C_{j₁..j₃}`
of an internal 3-form `C₃`. -/
def e7DualFourVector (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ) (i₁ i₂ i₃ i₄ : Fin 7) : ℝ :=
  (6⁻¹ : ℝ) * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7, ∑ j₃ : Fin 7,
    leviCivita ![i₁, i₂, i₃, i₄, j₁, j₂, j₃] * C3 j₁ j₂ j₃

/-- Pointwise evaluation formula for `e7DualFourVector`. -/
@[simp, grind =] theorem e7DualFourVector_apply (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (i₁ i₂ i₃ i₄ : Fin 7) :
    e7DualFourVector C3 i₁ i₂ i₃ i₄ = (6⁻¹ : ℝ) *
      ∑ j₁ : Fin 7, ∑ j₂ : Fin 7, ∑ j₃ : Fin 7,
        leviCivita ![i₁, i₂, i₃, i₄, j₁, j₂, j₃] * C3 j₁ j₂ j₃ := by
  rfl

/-- Skew-symmetry `V^{i₂ i₁ i₃ i₄} = -V^{i₁ i₂ i₃ i₄}` of `e7DualFourVector` in its first
two indices. -/
theorem e7DualFourVector_swap (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ) (i₁ i₂ i₃ i₄ : Fin 7) :
    e7DualFourVector C3 i₂ i₁ i₃ i₄ = -e7DualFourVector C3 i₁ i₂ i₃ i₄ := by
  simp only [e7DualFourVector_apply, ← mul_neg]
  congr 2
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
  have hidx : (![i₂, i₁, i₃, i₄, j₁, j₂, j₃] : Fin 7 → Fin 7) =
      ![i₁, i₂, i₃, i₄, j₁, j₂, j₃] ∘ Equiv.swap (0 : Fin 7) 1 := by
    ext r; fin_cases r <;> rfl
  rw [hidx, leviCivita_swap _ (by decide : (0 : Fin 7) ≠ 1), neg_mul]

/-- Seven-dimensional dual vector
`U^i = (1 / 720) ∑_{j₁..j₆} ε^{i j₁..j₆} C_{j₁..j₆}` of an internal 6-form `C₆`. -/
def e7DualVector (C6 : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  (720⁻¹ : ℝ) *
    ∑ j₁ : Fin 7, ∑ j₂ : Fin 7, ∑ j₃ : Fin 7, ∑ j₄ : Fin 7, ∑ j₅ : Fin 7, ∑ j₆ : Fin 7,
      leviCivita ![i, j₁, j₂, j₃, j₄, j₅, j₆] * C6 j₁ j₂ j₃ j₄ j₅ j₆

/-- Mixed `E₇` tensor `X_i{}^{jk} = ∑_{l,m} C_{ilm} V^{jklm}` contracting `C₃` and `V`. -/
def e7MixedTensor (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (V : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (i j k : Fin 7) : ℝ :=
  ∑ l : Fin 7, ∑ m : Fin 7, C3 i l m * V j k l m

/-- Pointwise evaluation formula for `e7MixedTensor`. -/
@[simp, grind =] theorem e7MixedTensor_apply (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (V : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (i j k : Fin 7) :
    e7MixedTensor C3 V i j k = ∑ l : Fin 7, ∑ m : Fin 7, C3 i l m * V j k l m := by
  rfl

/-- Canonical `56 × 56` skew-symmetric symplectic form `Ω` on `E7Index` pairing blocks `(1, 4)`
with `+1` and `(2, 3)` with `-1`. -/
def e7SymplecticForm : Matrix E7Index E7Index ℝ :=
  e7FromBlocks 0 0 0 1 0 0 (-1) 0 0 1 0 0 (-1) 0 0 0

/-- Definitional formula for `e7SymplecticForm`. -/
theorem e7SymplecticForm_def :
    e7SymplecticForm = e7FromBlocks 0 0 0 1 0 0 (-1) 0 0 1 0 0 (-1) 0 0 0 := by rfl

/-- Skew-symmetry `e7SymplecticFormᵀ = -e7SymplecticForm`. -/
theorem e7SymplecticForm_transpose : e7SymplecticFormᵀ = -e7SymplecticForm := by
  rw [e7SymplecticForm_def, e7FromBlocks]
  simp only [fromBlocks_transpose, transpose_zero, transpose_one, transpose_neg]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp

/-- Symplectic involution `e7SymplecticForm * e7SymplecticForm = -1`. -/
theorem e7SymplecticForm_sq : e7SymplecticForm * e7SymplecticForm = -1 := by
  rw [e7SymplecticForm_def, e7FromBlocks]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [Matrix.one_apply]

/-- `56 × 56` `4 × 4` block upper-triangular generalized vielbein `E_M{}^N` of `E₇` exceptional
field theory on `E7Index`, with `U` denoting the dual 6-form vector and `V` the dual 4-vector. -/
def e7Vielbein (e : Matrix (Fin 7) (Fin 7) ℝ) (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (V : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (U : Fin 7 → ℝ) : Matrix E7Index E7Index ℝ :=
  let s := (Real.sqrt |e.det|)⁻¹
  let eInvT := e⁻¹ᵀ
  let X := e7MixedTensor C3 V
  e7FromBlocks
    (s • e)
    (of fun μ p ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j : Fin 7, e μ j * C3 j p.1.1 p.1.2)
    (of fun μ p ↦ s * ((2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ * (e μ p.1.1 * U p.1.2 - e μ p.1.2 * U p.1.1) +
      (4 * Real.sqrt 2)⁻¹ * ∑ j : Fin 7, e μ j * X j p.1.1 p.1.2))
    (of fun μ i₅ ↦ s * ((2⁻¹ : ℝ) * ∑ j : Fin 7, ∑ k : Fin 7, e μ j * C3 j i₅ k * U k -
      (24⁻¹ : ℝ) * ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7, e μ j * X j k l * C3 k l i₅))
    0
    (s • wedgeTwoMatrix eInvT)
    (of fun p q ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
      eInvT p.1.1 j₁ * eInvT p.1.2 j₂ * V j₁ j₂ q.1.1 q.1.2)
    (of fun p i₅ ↦ s * ((2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ * ∑ j : Fin 7,
        (eInvT p.1.1 j * eInvT p.1.2 i₅ - eInvT p.1.1 i₅ * eInvT p.1.2 j) * U j +
      (4 * Real.sqrt 2)⁻¹ * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
        eInvT p.1.1 j₁ * eInvT p.1.2 j₂ * X i₅ j₁ j₂))
    0
    0
    ((s * (e.det)⁻¹) • wedgeTwoMatrix e)
    (of fun p i₅ ↦ -(Real.sqrt 2)⁻¹ * (s * (e.det)⁻¹) * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
      e p.1.1 j₁ * e p.1.2 j₂ * C3 j₁ j₂ i₅)
    0
    0
    0
    ((s * (e.det)⁻¹) • eInvT)

/-- Definitional formula for `e7Vielbein`. -/
theorem e7Vielbein_def (e : Matrix (Fin 7) (Fin 7) ℝ) (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (V : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (U : Fin 7 → ℝ) :
    e7Vielbein e C3 V U =
      let s := (Real.sqrt |e.det|)⁻¹
      let eInvT := e⁻¹ᵀ
      let X := e7MixedTensor C3 V
      e7FromBlocks (s • e)
        (of fun μ p ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j : Fin 7, e μ j * C3 j p.1.1 p.1.2)
        (of fun μ p ↦ s * ((2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ *
            (e μ p.1.1 * U p.1.2 - e μ p.1.2 * U p.1.1) +
          (4 * Real.sqrt 2)⁻¹ * ∑ j : Fin 7, e μ j * X j p.1.1 p.1.2))
        (of fun μ i₅ ↦ s * ((2⁻¹ : ℝ) * ∑ j : Fin 7, ∑ k : Fin 7, e μ j * C3 j i₅ k * U k -
          (24⁻¹ : ℝ) * ∑ j : Fin 7, ∑ k : Fin 7, ∑ l : Fin 7, e μ j * X j k l * C3 k l i₅))
        0 (s • wedgeTwoMatrix eInvT)
        (of fun p q ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
          eInvT p.1.1 j₁ * eInvT p.1.2 j₂ * V j₁ j₂ q.1.1 q.1.2)
        (of fun p i₅ ↦ s * ((2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ * ∑ j : Fin 7,
            (eInvT p.1.1 j * eInvT p.1.2 i₅ - eInvT p.1.1 i₅ * eInvT p.1.2 j) * U j +
          (4 * Real.sqrt 2)⁻¹ * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
            eInvT p.1.1 j₁ * eInvT p.1.2 j₂ * X i₅ j₁ j₂))
        0 0 ((s * (e.det)⁻¹) • wedgeTwoMatrix e)
        (of fun p i₅ ↦ -(Real.sqrt 2)⁻¹ * (s * (e.det)⁻¹) * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
          e p.1.1 j₁ * e p.1.2 j₂ * C3 j₁ j₂ i₅)
        0 0 0 ((s * (e.det)⁻¹) • eInvT) := by rfl

/-- Determinant formula for `e7Vielbein` via `4 × 4` block upper-triangularity. -/
theorem det_e7Vielbein (e : Matrix (Fin 7) (Fin 7) ℝ) (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (V : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (U : Fin 7 → ℝ) :
    (e7Vielbein e C3 V U).det =
      (((Real.sqrt |e.det|)⁻¹ • e).det *
          ((Real.sqrt |e.det|)⁻¹ • wedgeTwoMatrix e⁻¹ᵀ).det) *
        ((((Real.sqrt |e.det|)⁻¹ * (e.det)⁻¹) • wedgeTwoMatrix e).det *
          (((Real.sqrt |e.det|)⁻¹ * (e.det)⁻¹) • e⁻¹ᵀ).det) := by
  have hz : fromBlocks (0 : Matrix (AntisymmPair 7) (Fin 7) ℝ) 0 0
      (0 : Matrix (Fin 7) (AntisymmPair 7) ℝ) = 0 := fromBlocks_zero
  rw [e7Vielbein, e7FromBlocks, hz, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₂₁]

/-- Whenever `IsUnit e.det`, the `56 × 56` `E₇` generalized vielbein `e7Vielbein e C3 V U` has
invertible determinant. -/
theorem isUnit_det_e7Vielbein {e : Matrix (Fin 7) (Fin 7) ℝ} (he : IsUnit e.det)
    (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ) (V : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (U : Fin 7 → ℝ) :
    IsUnit (e7Vielbein e C3 V U).det := by
  have hdet : e.det ≠ 0 := isUnit_iff_ne_zero.mp he
  have hs : (Real.sqrt |e.det|)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr hdet)).ne'
  have heInvT : IsUnit e⁻¹ᵀ.det := by
    rw [det_transpose]
    exact isUnit_det_inv he
  have h11 : IsUnit ((Real.sqrt |e.det|)⁻¹ • e).det := isUnit_det_smul_real hs he
  have h22 : IsUnit ((Real.sqrt |e.det|)⁻¹ • wedgeTwoMatrix e⁻¹ᵀ).det :=
    isUnit_det_smul_real hs (isUnit_det_wedgeTwoMatrix heInvT)
  have h33 : IsUnit (((Real.sqrt |e.det|)⁻¹ * (e.det)⁻¹) • wedgeTwoMatrix e).det :=
    isUnit_det_smul_real (mul_ne_zero hs (inv_ne_zero hdet)) (isUnit_det_wedgeTwoMatrix he)
  have h44 : IsUnit (((Real.sqrt |e.det|)⁻¹ * (e.det)⁻¹) • e⁻¹ᵀ).det :=
    isUnit_det_smul_real (mul_ne_zero hs (inv_ne_zero hdet)) heInvT
  rw [det_e7Vielbein]
  exact (h11.mul h22).mul (h33.mul h44)

/-- Conformal symplectic identity `E * Ω * Eᵀ = (|det e|⁻¹ * (det e)⁻¹) • Ω` for the repaired
`E₇` vielbein `e7Vielbein e C3 0 0` whenever `IsUnit e.det` and `C3` is antisymmetric, relying
essentially on the `(e.det)⁻¹` factor in block `(3, 4)`. -/
theorem e7Vielbein_symplectic_zeroVU {e : Matrix (Fin 7) (Fin 7) ℝ} (he : IsUnit e.det)
    {C3 : Fin 7 → Fin 7 → Fin 7 → ℝ}
    (hC₁₂ : ∀ i j k, C3 j i k = -C3 i j k) (hC₂₃ : ∀ i j k, C3 i k j = -C3 i j k) :
    e7Vielbein e C3 0 0 * e7SymplecticForm * (e7Vielbein e C3 0 0)ᵀ =
      (|e.det|⁻¹ * (e.det)⁻¹) • e7SymplecticForm := by
  let s : ℝ := (Real.sqrt |e.det|)⁻¹
  have hs_sq : s * s = |e.det|⁻¹ := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg _)]
  have hcyc : ∀ j a b, C3 a b j = C3 j a b := fun j a b ↦ by
    calc C3 a b j = -C3 a j b := by rw [hC₂₃ a j b]
      _ = C3 j a b := by rw [hC₁₂ j a b]; ring
  let B₁₁ : Matrix (Fin 7) (Fin 7) ℝ := s • e
  let B₁₂ : Matrix (Fin 7) (AntisymmPair 7) ℝ :=
    of fun μ p ↦ -(Real.sqrt 2)⁻¹ * s * ∑ j : Fin 7, e μ j * C3 j p.1.1 p.1.2
  let B₂₂ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ := s • wedgeTwoMatrix e⁻¹ᵀ
  let B₃₃ : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ := (s * (e.det)⁻¹) • wedgeTwoMatrix e
  let B₃₄ : Matrix (AntisymmPair 7) (Fin 7) ℝ :=
    of fun p i₅ ↦ -(Real.sqrt 2)⁻¹ * (s * (e.det)⁻¹) * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
      e p.1.1 j₁ * e p.1.2 j₂ * C3 j₁ j₂ i₅
  let B₄₄ : Matrix (Fin 7) (Fin 7) ℝ := (s * (e.det)⁻¹) • e⁻¹ᵀ
  have hcancel : -(B₁₂ * B₃₃ᵀ) + B₁₁ * B₃₄ᵀ = 0 := by
    have hprod : B₁₂ * B₃₃ᵀ = B₁₁ * B₃₄ᵀ := by
      ext μ q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B₁₁, B₁₂, B₃₃, B₃₄, Matrix.smul_apply,
        Matrix.of_apply, wedgeTwoMatrix_apply, smul_eq_mul]
      have hpair : (∑ p : AntisymmPair 7, (-(Real.sqrt 2)⁻¹ * s * ∑ j : Fin 7,
            e μ j * C3 j p.1.1 p.1.2) * (s * (e.det)⁻¹ * (e q.1.1 p.1.1 * e q.1.2 p.1.2 -
            e q.1.1 p.1.2 * e q.1.2 p.1.1))) =
          -(Real.sqrt 2)⁻¹ * (s * (s * (e.det)⁻¹)) * ∑ a : Fin 7, ∑ b : Fin 7,
            (∑ j : Fin 7, e μ j * C3 j a b) * (e q.1.1 a * e q.1.2 b) := by
        let F : Fin 7 → Fin 7 → ℝ := fun a b ↦
          (∑ j : Fin 7, e μ j * C3 j a b) * (e q.1.1 a * e q.1.2 b - e q.1.1 b * e q.1.2 a)
        have hFsym : ∀ a b, F a b = F b a := fun a b ↦ by
          dsimp only [F]
          rw [show (∑ j, e μ j * C3 j b a) = -(∑ j, e μ j * C3 j a b) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [hC₂₃ j a b, mul_neg]]
          ring
        have hFdiag : ∀ a, F a a = 0 := fun a ↦ by dsimp only [F]; ring
        have hsum_F := sum_antisymmPair_eq_half_sum F hFsym hFdiag
        have hre : (∑ p : AntisymmPair 7, (-(Real.sqrt 2)⁻¹ * s * ∑ j : Fin 7,
              e μ j * C3 j p.1.1 p.1.2) * (s * (e.det)⁻¹ * (e q.1.1 p.1.1 * e q.1.2 p.1.2 -
              e q.1.1 p.1.2 * e q.1.2 p.1.1))) =
            (-(Real.sqrt 2)⁻¹ * (s * (s * (e.det)⁻¹))) * ∑ p : AntisymmPair 7, F p.1.1 p.1.2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [F]; ring
        rw [hre, hsum_F]
        congr 1
        have hswap_ab : (∑ a : Fin 7, ∑ b : Fin 7, (∑ j : Fin 7, e μ j * C3 j a b) *
              (e q.1.1 b * e q.1.2 a)) =
            -(∑ a : Fin 7, ∑ b : Fin 7, (∑ j : Fin 7, e μ j * C3 j a b) *
              (e q.1.1 a * e q.1.2 b)) := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [show (∑ j, e μ j * C3 j b a) = -(∑ j, e μ j * C3 j a b) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [hC₂₃ j a b, mul_neg]]
          ring
        calc (2⁻¹ : ℝ) * ∑ a : Fin 7, ∑ b : Fin 7, F a b
            = (2⁻¹ : ℝ) * (∑ a : Fin 7, ∑ b : Fin 7, ((∑ j, e μ j * C3 j a b) *
                (e q.1.1 a * e q.1.2 b) - (∑ j, e μ j * C3 j a b) *
                (e q.1.1 b * e q.1.2 a))) := by
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                dsimp only [F]; ring
          _ = (2⁻¹ : ℝ) * ((∑ a, ∑ b, (∑ j, e μ j * C3 j a b) * (e q.1.1 a * e q.1.2 b)) -
                (∑ a, ∑ b, (∑ j, e μ j * C3 j a b) * (e q.1.1 b * e q.1.2 a))) := by
              congr 1; simp_rw [Finset.sum_sub_distrib]
          _ = ∑ a : Fin 7, ∑ b : Fin 7, (∑ j : Fin 7, e μ j * C3 j a b) *
                (e q.1.1 a * e q.1.2 b) := by rw [hswap_ab]; ring
      have hrhs : (∑ x : Fin 7, s * e μ x * (-(Real.sqrt 2)⁻¹ * (s * (e.det)⁻¹) *
            ∑ j₁ : Fin 7, ∑ j₂ : Fin 7, e q.1.1 j₁ * e q.1.2 j₂ * C3 j₁ j₂ x)) =
          -(Real.sqrt 2)⁻¹ * (s * (s * (e.det)⁻¹)) * ∑ j₁ : Fin 7, ∑ j₂ : Fin 7,
            (∑ x : Fin 7, e μ x * C3 x j₁ j₂) * (e q.1.1 j₁ * e q.1.2 j₂) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hcyc x j₁ j₂]; ring
      rw [hpair, hrhs]
    rw [hprod, neg_add_cancel]
  have h14 : B₁₁ * B₄₄ᵀ = (|e.det|⁻¹ * (e.det)⁻¹) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    rw [show B₄₄ᵀ = (s * (e.det)⁻¹) • e⁻¹ by simp [B₄₄, transpose_smul, transpose_transpose]]
    dsimp only [B₁₁]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv e he,
      show s * (s * (e.det)⁻¹) = |e.det|⁻¹ * (e.det)⁻¹ by rw [← mul_assoc, hs_sq]]
  have h23 : B₂₂ * B₃₃ᵀ = (|e.det|⁻¹ * (e.det)⁻¹) • (1 : Matrix (AntisymmPair 7)
      (AntisymmPair 7) ℝ) := by
    rw [show B₃₃ᵀ = (s * (e.det)⁻¹) • wedgeTwoMatrix eᵀ by
      simp [B₃₃, transpose_smul, wedgeTwoMatrix_transpose]]
    dsimp only [B₂₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← wedgeTwoMatrix_mul, ← transpose_mul,
      mul_nonsing_inv e he, transpose_one, wedgeTwoMatrix_one,
      show s * (s * (e.det)⁻¹) = |e.det|⁻¹ * (e.det)⁻¹ by rw [← mul_assoc, hs_sq]]
  have hE : e7Vielbein e C3 0 0 =
      fromBlocks (fromBlocks B₁₁ B₁₂ 0 B₂₂) 0 0 (fromBlocks B₃₃ B₃₄ 0 B₄₄) := by
    rw [e7Vielbein_def]; dsimp only
    rw [e7FromBlocks]; congr 1
    · ext (i | i) (j | j) <;> simp [e7MixedTensor_apply]
    · ext (i | i) (j | j) <;> simp
  have hJ : e7SymplecticForm =
      fromBlocks 0 (fromBlocks 0 (1 : Matrix (Fin 7) (Fin 7) ℝ) (-1) 0)
        (fromBlocks 0 (1 : Matrix (AntisymmPair 7) (AntisymmPair 7) ℝ) (-1) 0) 0 := by
    simp only [e7SymplecticForm_def, e7FromBlocks, fromBlocks_zero]
  rw [hE, hJ]
  simp only [fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, transpose_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    hcancel, h14, h23]
  have h41 : B₄₄ * B₁₁ᵀ = (|e.det|⁻¹ * (e.det)⁻¹) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    simpa [transpose_mul, transpose_transpose, transpose_smul] using congrArg Matrix.transpose h14
  have h32 : B₃₃ * B₂₂ᵀ = (|e.det|⁻¹ * (e.det)⁻¹) • (1 : Matrix (AntisymmPair 7)
      (AntisymmPair 7) ℝ) := by
    simpa [transpose_mul, transpose_transpose, transpose_smul] using congrArg Matrix.transpose h23
  have hcancel' : -(B₃₄ * B₁₁ᵀ) + B₃₃ * B₁₂ᵀ = 0 := by
    have ht := congrArg (fun M ↦ -Mᵀ) hcancel
    simpa [add_comm] using ht
  rw [h41, h32, hcancel', fromBlocks_smul, fromBlocks_smul, fromBlocks_smul]
  simp only [smul_zero, smul_neg]

/-- `56 × 56` `E₇` generalized metric `M_{MN} = E_M{}^K δ_{KL} E^L{}_N = E * Eᵀ`. -/
def e7GenMetric (e : Matrix (Fin 7) (Fin 7) ℝ) (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (V : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (U : Fin 7 → ℝ) : Matrix E7Index E7Index ℝ :=
  e7Vielbein e C3 V U * (e7Vielbein e C3 V U)ᵀ

/-- Definitional formula for `e7GenMetric`. -/
theorem e7GenMetric_def (e : Matrix (Fin 7) (Fin 7) ℝ) (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (V : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (U : Fin 7 → ℝ) :
    e7GenMetric e C3 V U = e7Vielbein e C3 V U * (e7Vielbein e C3 V U)ᵀ := by
  rfl

/-- Symmetry and strict positive definiteness of `e7GenMetric` whenever `IsUnit e.det`. -/
theorem posDef_e7GenMetric {e : Matrix (Fin 7) (Fin 7) ℝ} (he : IsUnit e.det)
    (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ) (V : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (U : Fin 7 → ℝ) :
    (e7GenMetric e C3 V U).IsSymm ∧ (e7GenMetric e C3 V U).PosDef :=
  posDef_gram_of_isUnit (isUnit_det_e7Vielbein he C3 V U)

/-- Three-term `E₇` exceptional field theory scalar Lagrangian density parametrized by the
generalized metric `M` (`56 × 56`) and its extended derivatives `dM`. -/
def e7LagrangianDensity (M : Matrix E7Index E7Index ℝ)
    (dM : E7Index → Matrix E7Index E7Index ℝ) : ℝ :=
  let MInv := M⁻¹
  let dMInv := fun N ↦ -(MInv * dM N * MInv)
  let dLog := fun P ↦ ∑ K : E7Index, ∑ L : E7Index, MInv K L * dM P K L
  (48⁻¹ : ℝ) * ∑ M', ∑ N', ∑ K, ∑ L, MInv M' N' * dMInv M' K L * dM N' K L -
    (2⁻¹ : ℝ) * ∑ M', ∑ N', ∑ K, ∑ L, MInv M' N' * dMInv N' K L * dM L M' K +
    (17 / 37632 : ℝ) * ∑ M', ∑ N', MInv M' N' * dLog M' * dLog N'

/-- Induced global linear transformation on `E₇` extended derivatives `∂_N M_{KL}`. -/
def e7TransformDeriv (U : Matrix E7Index E7Index ℝ)
    (dM : E7Index → Matrix E7Index E7Index ℝ) (N : E7Index) :
    Matrix E7Index E7Index ℝ := ∑ P : E7Index, U P N • (Uᵀ * dM P * U)

/-- Global congruence invariance of `e7LagrangianDensity` under any invertible `56 × 56` `U`. -/
theorem e7LagrangianDensity_invariant (M : Matrix E7Index E7Index ℝ)
    (dM : E7Index → Matrix E7Index E7Index ℝ) {U : Matrix E7Index E7Index ℝ}
    (hU : IsUnit U.det) :
    e7LagrangianDensity (Uᵀ * M * U) (e7TransformDeriv U dM) = e7LagrangianDensity M dM := by
  unfold e7LagrangianDensity e7TransformDeriv
  dsimp only
  exact lagrangianDensity3_invariant (48⁻¹ : ℝ) (2⁻¹ : ℝ) (17 / 37632 : ℝ) M dM hU

/-- Coupled `7`-form field strength `7 ∂_{[μ₁} C^{(6)}_{μ₂..μ₇]} +
140 C^{(3)}_{[μ₁..μ₃} ∂_{μ₄} C^{(3)}_{μ₅..μ₇]}` via explicit antisymmetrization over
`Equiv.Perm (Fin 7)` (`7 / 7! = 1 / 720` and `140 / 7! = 1 / 36`). -/
def e7SevenFormStrength
    (dC6 : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ)
    (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (dC3 : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) (μ : Fin 7 → Fin 7) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 7),
    (Equiv.Perm.sign σ : ℝ) *
      ((720⁻¹ : ℝ) *
          dC6 (μ (σ 0)) (μ (σ 1)) (μ (σ 2)) (μ (σ 3)) (μ (σ 4)) (μ (σ 5)) (μ (σ 6)) +
        (36⁻¹ : ℝ) *
          C3 (μ (σ 0)) (μ (σ 1)) (μ (σ 2)) *
          dC3 (μ (σ 3)) (μ (σ 4)) (μ (σ 5)) (μ (σ 6)))

/-- `e7SevenFormStrength` is totally alternating under swapping any two argument slots. -/
theorem e7SevenFormStrength_swap
    (dC6 : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ)
    (C3 : Fin 7 → Fin 7 → Fin 7 → ℝ) (dC3 : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ)
    (μ : Fin 7 → Fin 7) {a b : Fin 7} (hab : a ≠ b) :
    e7SevenFormStrength dC6 C3 dC3 (μ ∘ Equiv.swap a b) =
      -e7SevenFormStrength dC6 C3 dC3 μ := by
  rw [e7SevenFormStrength, e7SevenFormStrength, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b : Equiv.Perm (Fin 7)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hs : (Equiv.Perm.sign ((Equiv.swap a b : Equiv.Perm (Fin 7)) * σ) : ℝ) =
      -(Equiv.Perm.sign σ : ℝ) := by
    rw [map_mul, Equiv.Perm.sign_swap hab]
    simp
  simp only [Equiv.coe_mulLeft, Function.comp_apply, Equiv.Perm.coe_mul, hs]
  simp only [Equiv.swap_apply_self]
  ring

/-- Degree-`5` higher Courant Jacobiator closure for `TM ⊕ Λ⁵ T*M` sections in `E₇`
exceptional field theory (`d(J(e₁, e₂, e₃).2) = 0`), corresponding to 6-form gauge
transformations `δ C^{(6)} = dλ^{(5)}`. -/
theorem e7_fiveForm_courant_jacobiator_isClosed {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (e₁ e₂ e₃ : HigherCourant.Section I M 5) :
    mextDerivₗ I 5 (HigherCourant.jacobiator e₁ e₂ e₃).2 = 0 :=
  HigherCourant.jacobiator_isClosed (p := 4) e₁ e₂ e₃

/-! ### 3. `E_d` Extended Bundles, Duality `E ↔ E*`, Table 1, and Doubled Dimensions -/

/-- Extended generalized fiber `TM ⊕ Λ² T*M ⊕ Λ⁵ T*M ⊕ Λ⁶ TM` over a real vector space `V`. -/
abbrev ExtendedFiber (V : Type*) [AddCommGroup V] [Module ℝ V] : Type _ :=
  V × ((V [⋀^Fin 2]→ₗ[ℝ] ℝ) × ((V [⋀^Fin 5]→ₗ[ℝ] ℝ) ×
    ((Module.Dual ℝ V) [⋀^Fin 6]→ₗ[ℝ] ℝ)))

/-- U-dual extended generalized fiber `T*M ⊕ Λ² TM ⊕ Λ⁵ TM ⊕ Λ⁶ T*M` over a real vector
space `V`. -/
abbrev DualExtendedFiber (V : Type*) [AddCommGroup V] [Module ℝ V] : Type _ :=
  Module.Dual ℝ V × (((Module.Dual ℝ V) [⋀^Fin 2]→ₗ[ℝ] ℝ) ×
    (((Module.Dual ℝ V) [⋀^Fin 5]→ₗ[ℝ] ℝ) × (V [⋀^Fin 6]→ₗ[ℝ] ℝ)))

private def dualBasisVec {d : ℕ} (i : Fin d) : Module.Dual ℝ (Fin d → ℝ) :=
  (Pi.basisFun ℝ (Fin d)).dualBasis i

private lemma dualBasisVec_single {d : ℕ} (i j : Fin d) :
    dualBasisVec i (Pi.single j 1) = if i = j then 1 else 0 := by
  have h1 : dualBasisVec i (Pi.basisFun ℝ (Fin d) j) = (Pi.basisFun ℝ (Fin d)).repr
      (Pi.basisFun ℝ (Fin d) j) i :=
    Module.Basis.dualBasis_apply (Pi.basisFun ℝ (Fin d)) i (Pi.basisFun ℝ (Fin d) j)
  rw [Module.Basis.repr_self_apply, Pi.basisFun_apply] at h1
  simpa [eq_comm] using h1

private def evalAltForm {k d : ℕ} (α : (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ)
    (v : Module.Dual ℝ (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ) : ℝ :=
  ∑ idx : Fin k → Fin d,
    α (fun r ↦ Pi.single (idx r) 1) * v (fun r ↦ dualBasisVec (idx r))

private lemma evalAltForm_smul_left {k d : ℕ} (c : ℝ) (α : (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ)
    (v : Module.Dual ℝ (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ) :
    evalAltForm (c • α) v = c * evalAltForm α v := by
  simp only [evalAltForm, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  ring

private lemma evalAltForm_smul_right {k d : ℕ} (c : ℝ) (α : (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ)
    (v : Module.Dual ℝ (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ) :
    evalAltForm α (c • v) = c * evalAltForm α v := by
  simp only [evalAltForm, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  ring

private lemma sum_sq_eq_zero_imp {k d : ℕ} {f : (Fin k → Fin d) → ℝ}
    (hs : ∑ idx : Fin k → Fin d, f idx ^ 2 = 0) (idx : Fin k → Fin d) : f idx = 0 :=
  sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs idx
    (Finset.mem_univ idx))

/-- Canonical `ℝ`-bilinear duality pairing between `ExtendedFiber (Fin d → ℝ)` and
`DualExtendedFiber (Fin d → ℝ)`, contracting each `Λ^k` factor with its dual `Λ^k` factor. -/
def extendedFiberPairing (d : ℕ) :
    ExtendedFiber (Fin d → ℝ) →ₗ[ℝ] DualExtendedFiber (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun e f ↦ f.1 e.1 + evalAltForm e.2.1 f.2.1 + evalAltForm e.2.2.1 f.2.2.1 +
      evalAltForm f.2.2.2 e.2.2.2)
    (fun e₁ e₂ f ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, evalAltForm, add_apply, add_mul, mul_add,
        Finset.sum_add_distrib]
      ring)
    (fun c e f ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, evalAltForm_smul_left,
        evalAltForm_smul_right]
      ring)
    (fun e f₁ f₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, evalAltForm, add_apply, mul_add,
        add_mul, Finset.sum_add_distrib]
      ring)
    (fun c e f ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_eq_mul,
        evalAltForm_smul_left, evalAltForm_smul_right]
      ring)

/-- Bilinear nondegeneracy of `extendedFiberPairing d`: both left and right kernels are trivial
for every dimension `d`. -/
theorem extendedFiberPairing_nondegenerate_fin (d : ℕ) :
    (∀ e : ExtendedFiber (Fin d → ℝ),
        (∀ f : DualExtendedFiber (Fin d → ℝ), extendedFiberPairing d e f = 0) → e = 0) ∧
      (∀ f : DualExtendedFiber (Fin d → ℝ),
        (∀ e : ExtendedFiber (Fin d → ℝ), extendedFiberPairing d e f = 0) → f = 0) := by
  let b := Pi.basisFun ℝ (Fin d)
  let bd := b.dualBasis
  let toDualLin : Module.Dual ℝ (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun φ i ↦ φ (Pi.single i 1)
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
  let fromDualLin : (Fin d → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin d → ℝ) :=
    { toFun := fun x ↦ ∑ i : Fin d, x i • dualBasisVec i
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let toDualAlt : ∀ {k : ℕ} (a : (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ),
      (Module.Dual ℝ (Fin d → ℝ)) [⋀^Fin k]→ₗ[ℝ] ℝ := fun a ↦ a.compLinearMap toDualLin
  let fromDualAlt : ∀ {k : ℕ} (a : (Module.Dual ℝ (Fin d → ℝ)) [⋀^Fin k]→ₗ[ℝ] ℝ),
      (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ := fun a ↦ a.compLinearMap fromDualLin
  have hto_self : ∀ {k : ℕ} (α : (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ) (idx : Fin k → Fin d),
      toDualAlt α (fun r ↦ dualBasisVec (idx r)) = α (fun r ↦ Pi.single (idx r) 1) := by
    intro k α idx
    simp only [toDualAlt, AlternatingMap.compLinearMap_apply]
    congr 1; funext r j
    simp [toDualLin, dualBasisVec_single, Pi.single_apply, eq_comm]
  have hfrom_self : ∀ {k : ℕ} (η : (Module.Dual ℝ (Fin d → ℝ)) [⋀^Fin k]→ₗ[ℝ] ℝ)
      (idx : Fin k → Fin d),
      fromDualAlt η (fun r ↦ Pi.single (idx r) 1) = η (fun r ↦ dualBasisVec (idx r)) := by
    intro k η idx
    simp only [fromDualAlt, AlternatingMap.compLinearMap_apply]
    congr 1; funext r
    change (∑ i : Fin d, (Pi.single (idx r) (1 : ℝ) : Fin d → ℝ) i • dualBasisVec i) =
      dualBasisVec (idx r)
    rw [Finset.sum_eq_single (idx r)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hzero_alt : ∀ {k : ℕ} (α : (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ),
      evalAltForm α (toDualAlt α) = 0 → α = 0 := by
    intro k α hev
    have hsum : ∑ idx : Fin k → Fin d, α (fun r ↦ Pi.single (idx r) 1) ^ 2 = 0 := by
      simpa [evalAltForm, hto_self, sq] using hev
    refine b.ext_alternating fun idx _ ↦ ?_
    simpa [b, Pi.basisFun_apply] using sum_sq_eq_zero_imp hsum idx
  have hzero_dualAlt : ∀ {k : ℕ} (η : (Module.Dual ℝ (Fin d → ℝ)) [⋀^Fin k]→ₗ[ℝ] ℝ),
      evalAltForm (fromDualAlt η) η = 0 → η = 0 := by
    intro k η hev
    have hsum : ∑ idx : Fin k → Fin d, η (fun r ↦ dualBasisVec (idx r)) ^ 2 = 0 := by
      simpa [evalAltForm, hfrom_self, sq] using hev
    exact bd.ext_alternating fun idx _ ↦ sum_sq_eq_zero_imp hsum idx
  constructor
  · rintro ⟨v, ω₂, ω₅, ω₆⟩ h
    have hv : v = 0 := by
      funext i
      have h1 := h (dualBasisVec i, 0, 0, 0)
      have hv_exp : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
        funext k; simp [Pi.single_apply]
      have hdual : dualBasisVec i v = v i := by
        conv_lhs => rw [hv_exp, map_sum]
        rw [Finset.sum_eq_single i]
        · simp [dualBasisVec_single]
        · intro j _ hj; simp [dualBasisVec_single, hj.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simpa [extendedFiberPairing, evalAltForm, hdual] using h1
    have hω₂ : ω₂ = 0 := hzero_alt ω₂ <| by
      have h1 := h (0, toDualAlt ω₂, 0, 0)
      simpa [extendedFiberPairing, evalAltForm] using h1
    have hω₅ : ω₅ = 0 := hzero_alt ω₅ <| by
      have h1 := h (0, 0, toDualAlt ω₅, 0)
      simpa [extendedFiberPairing, evalAltForm] using h1
    have hω₆ : ω₆ = 0 := hzero_dualAlt ω₆ <| by
      have h1 := h (0, 0, 0, fromDualAlt ω₆)
      simpa [extendedFiberPairing, evalAltForm] using h1
    simp [hv, hω₂, hω₅, hω₆]
  · rintro ⟨φ, η₂, η₅, η₆⟩ h
    have hφ : φ = 0 := by
      refine LinearMap.ext fun w ↦ ?_
      have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
        funext k; simp [Pi.single_apply]
      have hi : ∀ i : Fin d, φ (Pi.single i 1) = 0 := fun i ↦ by
        simpa [extendedFiberPairing, evalAltForm] using h (Pi.single i 1, 0, 0, 0)
      rw [hw, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hi i]
    have hη₂ : η₂ = 0 := hzero_dualAlt η₂ <| by
      have h1 := h (0, fromDualAlt η₂, 0, 0)
      simpa [extendedFiberPairing, evalAltForm] using h1
    have hη₅ : η₅ = 0 := hzero_dualAlt η₅ <| by
      have h1 := h (0, 0, fromDualAlt η₅, 0)
      simpa [extendedFiberPairing, evalAltForm] using h1
    have hη₆ : η₆ = 0 := hzero_alt η₆ <| by
      have h1 := h (0, 0, 0, toDualAlt η₆)
      simpa [extendedFiberPairing, evalAltForm] using h1
    simp [hφ, hη₂, hη₅, hη₆]

/-- Anchor-transformed dual metric `g_tilde = ρᵀ * g * ρ + δ` with bundle-mixing remainder `δ`. -/
def tildeG {d : ℕ} (ρ g δ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ρᵀ * g * ρ + δ

/-- Weak-constraint specialization: when `δ = 0`, `tildeG ρ g 0` reduces to `ρᵀ * g * ρ`, which
is symmetric and positive definite whenever `g.PosDef` and `IsUnit ρ.det`. -/
theorem tildeG_weakConstraint {d : ℕ} {ρ g : Matrix (Fin d) (Fin d) ℝ} (hg : g.PosDef)
    (hρ : IsUnit ρ.det) :
    tildeG ρ g 0 = ρᵀ * g * ρ ∧ (tildeG ρ g 0).IsSymm ∧ (tildeG ρ g 0).PosDef := by
  have hpos : (ρᵀ * g * ρ).PosDef := posDef_transpose_mul_mul hg hρ
  have htilde : tildeG ρ g 0 = ρᵀ * g * ρ := by rw [tildeG, add_zero]
  exact ⟨htilde, htilde ▸ isSymm_of_posDef hpos, htilde ▸ hpos⟩

/-- Table 1 scalar moduli dimension `dim(E_d / H_d)` for `d = 2..7`. -/
def tableOneCosetDim : ℕ → ℕ
  | 2 => (2 ^ 2 - 1 + 1) - 1
  | 3 => (3 ^ 2 - 1) + (2 ^ 2 - 1) - (Nat.choose 3 2 + Nat.choose 2 2)
  | 4 => (5 ^ 2 - 1) - Nat.choose 5 2
  | 5 => Nat.choose 10 2 - 2 * Nat.choose 5 2
  | 6 => 78 - 36
  | 7 => 133 - 63
  | _ => 0

/-- Table 1 extended bundle fiber dimension `dim(E)` for `d = 2..7` (`6 + 15 + 6 = 27` for `E₆`
since `Λ⁶ T` has trivial internal 7-form dynamics and the `E₆` representation is `27`-dimensional,
while `7 + 21 + 21 + 7 = 56` for `E₇`). -/
def tableOneFiberDim : ℕ → ℕ
  | 2 => 2 + Nat.choose 2 2
  | 3 => 3 + Nat.choose 3 2
  | 4 => 4 + Nat.choose 4 2
  | 5 => 5 + Nat.choose 5 2 + Nat.choose 5 5
  | 6 => 6 + Nat.choose 6 2 + Nat.choose 6 5
  | 7 => 7 + Nat.choose 7 2 + Nat.choose 7 5 + Nat.choose 7 6
  | _ => 0

/-- Repaired `d = 6` entry of `tableOneFiberDim`: `6 + C(6, 2) + C(6, 5) = 27`. -/
@[simp] theorem tableOneFiberDim_six :
    tableOneFiberDim 6 = 6 + Nat.choose 6 2 + Nat.choose 6 5 := by rfl

/-- Exact Table 1 scalar moduli counts `[3, 7, 14, 25, 42, 70]` and extended representation
dimensions `[3, 6, 10, 16, 27, 56]` for `d ∈ [2, 3, 4, 5, 6, 7]`. -/
theorem tableOne_coset_and_fiber_dims :
    ([2, 3, 4, 5, 6, 7] : List ℕ).map tableOneCosetDim = [3, 7, 14, 25, 42, 70] ∧
      ([2, 3, 4, 5, 6, 7] : List ℕ).map tableOneFiberDim = [3, 6, 10, 16, 27, 56] ∧
      (4 + Nat.choose 4 2 = 10 ∧ 5 ^ 2 - 1 - Nat.choose 5 2 = 14) ∧
      (5 + Nat.choose 5 2 + Nat.choose 5 5 = 16 ∧ Nat.choose 10 2 - 2 * Nat.choose 5 2 = 25) ∧
      (78 - 36 = 42 ∧ 133 - 63 = 70) := by
  decide

/-- Doubled M-theory total spacetime dimension `(11 - d) + d + d` combining `11 - d` external
dimensions and `2d` doubled internal dimensions from `E ⊕ E*`. -/
def doubledMTheoryDim (d : ℕ) : ℕ :=
  (11 - d) + d + d

/-- Definitional formula for `doubledMTheoryDim`. -/
theorem doubledMTheoryDim_def (d : ℕ) : doubledMTheoryDim d = (11 - d) + d + d := by rfl

/-- For `d ≤ 11`, `doubledMTheoryDim d = 11 + d`. -/
theorem doubledMTheoryDim_eq_add {d : ℕ} (hd : d ≤ 11) : doubledMTheoryDim d = 11 + d := by
  rw [doubledMTheoryDim_def]
  omega

/-- Doubled M-theory total dimensions `[15, 16, 17, 18, 19]` for `E₄, E₅, E₆, E₇, E₈`
(`d ∈ [4, 5, 6, 7, 8]`). -/
theorem doubledMTheoryDim_values :
    ([4, 5, 6, 7, 8] : List ℕ).map doubledMTheoryDim = [15, 16, 17, 18, 19] := by
  decide

end Papers.arxiv_2211_08286

end
