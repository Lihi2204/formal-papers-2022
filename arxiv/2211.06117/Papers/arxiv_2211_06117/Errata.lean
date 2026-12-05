module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces",
arXiv:2211.06117 (v1), https://arxiv.org/abs/2211.06117. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06117.SingleUserMimo
import PaperLib.Analysis.Matrix.TakagiFactorization.RealOrthogonal
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Counterexamples and Sharp Repairs (`arXiv:2211.06117v1`)

This module formalizes exact Lean 4 counterexamples and sharp repairs for the mathematical
divergences identified in `main.tex` (`arXiv:2211.06117v1`):

1. **Cayley reactance parameterization image and `+1` eigenvalue singularity (L313,
   `\eqref{eq:P-GC-c1}`–`\eqref{eq:P-GC-c2}` vs `\eqref{eq:T(X)}`)**:
   The paper states that the blockwise complex symmetric unitary constraints `\eqref{eq:P-GC-c1}`–
   `\eqref{eq:P-GC-c2}` are equivalent to `\eqref{eq:T(X)}` and `\eqref{eq:X group}` (for
   reference impedance `Z0 ≠ 0`, in particular `Z0 = 50 Ω`). However, for any finite real
   symmetric reactance `X_I` and `Z0 ≠ 0`, `Θ = (j X_I + Z0 I)⁻¹ (j X_I - Z0 I)` never has
   `+1` as an eigenvalue (`(I - Θ)` is invertible), so `I` (and any complex symmetric or
   block-diagonal complex symmetric unitary matrix with eigenvalue `+1`, e.g. `diagonal ![1, -1]`)
   satisfies `\eqref{eq:P-GC-c1}`–`\eqref{eq:P-GC-c2}` yet lies outside the image of
   `\eqref{eq:T(X)}`. We prove:
   * Counterexamples for both fully-connected and group-connected BD-RIS
     (`one_not_mem_range_reactanceScattering`, `signedDiag_not_mem_range_reactanceScattering`,
     `one_not_mem_range_reactanceScattering_blockDiagonal`).
   * The exact sharp characterizations via `PaperLib.Analysis.Matrix.TakagiFactorization`
     (`mem_range_reactanceScattering_iff` and `mem_range_reactanceScattering_blockDiagonal_iff`):
     for `Z0 ≠ 0`, a complex matrix `Θ` lies in the Cayley image iff it satisfies the unitary
     symmetry constraint and `IsUnit (1 - Θ).det`.
   * The unconditional orthogonal spectral decomposition (`exists_orthogonalPhaseScattering_eq` of
     `\label{eq:T-dec}`): **every** complex symmetric unitary matrix `Θ` factors as
     `orthogonalPhaseScattering V d = V * diagonal (exp (I * d)) * Vᵀ` for some
     `V ∈ orthogonalGroup n ℝ` and `d : n → ℝ`.

2. **`ℂ`-linear independence vs `ℝ`-linear independence in `\label{pro:NI23}` and
   `\label{pro:NI4}` (L405–408, L473–477, L1137–1144)**:
   Propositions 1 and 2 assume only linear independence of the complex vectors `h_RI` and `h_IT`
   (over `ℂ`). Because `A = A_RI - A_IT` uses real outer products of `{Re(h_RI), Im(h_RI)}` minus
   `{Re(h_IT), Im(h_IT)}`, `ℂ`-linearly independent unit vectors with all nonzero entries can yield
   a strictly smaller rank (even `0` for any `N_I ≥ 2` when `h_IT = star h_RI`, and `≤ 2` for real
   unit channels with `N_I = 3` or any `N_I ≥ 4`):
   * All `N_I ≥ 2` (`risDiffMatrix_star_right`,
     `exists_linearIndependent_unit_risDiffMatrix_eq_zero_of_two_le`): `h_IT = star h_RI` cancels
     `A` identically to `0` (`rank = 0 < min 4 N_I`), refuting both `\label{pro:NI23}` and
     `\label{pro:NI4}`.
   * Real unit counterexamples (`exists_linearIndependent_unit_rank_risDiffMatrix_lt_fin_three`,
     `exists_linearIndependent_unit_rank_risDiffMatrix_le_two_of_four_le`): `rank(A) ≤ 2`.
   * Sharp repairs in `QuadraticForm.lean` and `AlgorithmOne.lean`: for `N_I ≥ 4`, `ℝ`-linear
     independence of `{Re(h_RI), Im(h_RI), Re(h_IT), Im(h_IT)}` gives exact rank `4` and `(2, 2)`
     inertia (`rank_risDiffMatrix_eq_four_of_linearIndependent`,
     `risEigenvalues_two_pos_two_neg_of_linearIndependent`,
     `det_risDiffMatrix_pos_of_linearIndependent`); for equal-norm channels with `N_I = 2`,
     `rank(A) = 2` holds iff `A ≠ 0`; for `N_I = 3`, `rank(A) = 3` holds iff `A.det ≠ 0`; and
     Algorithm 1 remains unconditionally globally optimal for every channel realization via Weyl's
     inequalities.

3. **Sign error in the complex factorization `\label{eq:lin-comb}` (Appendix A, L1139–1141)**:
   Appendix A claims `A = (1/2) R_RI + (1/2) R_RI^T - (1/2) R_IT - (1/2) R_IT^T = B * B^H` with
   `B = 1/√2 [h_RI^H, h_RI^T, j h_IT, j h_IT^*]`. Since `B * B^H` sums the Hermitian outer
   products of all columns with positive sign, `B * B^H` equals `A_RI + A_IT` rather than
   `A_RI - A_IT` whenever `h_IT ≠ 0`. The exact indefinite factorization is
   `B₁ * B₁^H - B₂ * B₂^H` (`appendixA_factor_eq_add_ne_sub`,
   `appendixA_signed_factor_eq_risDiffMatrix`).

## Main declarations

* `Papers.arxiv_2211_06117.one_sub_reactanceScattering_mul`,
  `Papers.arxiv_2211_06117.isUnit_det_one_sub_reactanceScattering`,
  `Papers.arxiv_2211_06117.one_not_mem_range_reactanceScattering`,
  `Papers.arxiv_2211_06117.signedDiag_not_mem_range_reactanceScattering`,
  `Papers.arxiv_2211_06117.mem_range_reactanceScattering_iff`,
  `Papers.arxiv_2211_06117.mem_range_reactanceScattering_blockDiagonal_iff`,
  `Papers.arxiv_2211_06117.one_not_mem_range_reactanceScattering_blockDiagonal`,
  `Papers.arxiv_2211_06117.exists_orthogonalPhaseScattering_eq`.
* `Papers.arxiv_2211_06117.risDiffMatrix_star_right`,
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_risDiffMatrix_eq_zero_fin_two`,
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_risDiffMatrix_eq_zero_of_two_le`,
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_rank_risDiffMatrix_lt_fin_three`,
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_rank_risDiffMatrix_le_two_fin_four`,
  `Papers.arxiv_2211_06117.exists_linearIndependent_unit_rank_risDiffMatrix_le_two_of_four_le`.
* `Papers.arxiv_2211_06117.appendixAB`,
  `Papers.arxiv_2211_06117.appendixA_factor_eq_add_ne_sub`,
  `Papers.arxiv_2211_06117.appendixA_signed_factor_eq_risDiffMatrix`.

## Source correspondence

* L313 (`\eqref{eq:P-GC-c1}`–`\eqref{eq:P-GC-c2}` vs `\eqref{eq:T(X)}`) and `\label{eq:T-dec}`:
  `one_sub_reactanceScattering_mul`, `isUnit_det_one_sub_reactanceScattering`,
  `one_not_mem_range_reactanceScattering`, `signedDiag_not_mem_range_reactanceScattering`,
  `mem_range_reactanceScattering_iff`, `mem_range_reactanceScattering_blockDiagonal_iff`,
  `one_not_mem_range_reactanceScattering_blockDiagonal`, `exists_orthogonalPhaseScattering_eq`.
* `\label{pro:NI23}`, `\label{pro:NI4}`: `risDiffMatrix_star_right`,
  `exists_linearIndependent_unit_risDiffMatrix_eq_zero_fin_two`,
  `exists_linearIndependent_unit_risDiffMatrix_eq_zero_of_two_le`,
  `exists_linearIndependent_unit_rank_risDiffMatrix_lt_fin_three`,
  `exists_linearIndependent_unit_rank_risDiffMatrix_le_two_fin_four`,
  `exists_linearIndependent_unit_rank_risDiffMatrix_le_two_of_four_le`.
* `\label{eq:lin-comb}`: `appendixAB`, `appendixA_factor_eq_add_ne_sub`,
  `appendixA_signed_factor_eq_risDiffMatrix`.

## Formalization notes

All results in this file formalize statement divergences in `arXiv:2211.06117v1` and their sharp
repairs documented in `Papers/arxiv_2211_06117/README.md`.
-/

public section

namespace Papers.arxiv_2211_06117

open Complex Matrix

/-! ### Note 1: Cayley Image `+1` Singularity and Unconditional `\label{eq:T-dec}` -/

section CayleyErratum

variable {n g m : Type*}

/-- For any real symmetric reactance matrix `XI` and nonzero reference impedance `Z0 ≠ 0`,
`(1 - reactanceScattering Z0 XI) * (I • XI + Z0 • 1) = (2 * Z0) • 1`. -/
theorem one_sub_reactanceScattering_mul [Fintype n] [DecidableEq n] {Z0 : ℝ} (hZ0 : Z0 ≠ 0)
    {XI : Matrix n n ℝ} (hX : XI.IsSymm) :
    (1 - reactanceScattering Z0 XI) *
        (Complex.I • XI.map Complex.ofReal + (Z0 : ℂ) • (1 : Matrix n n ℂ)) =
      ((2 * Z0 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  set Xc : Matrix n n ℂ := XI.map Complex.ofReal
  set A : Matrix n n ℂ := Complex.I • Xc + (Z0 : ℂ) • 1
  set B : Matrix n n ℂ := Complex.I • Xc - (Z0 : ℂ) • 1
  have hAdet : IsUnit A.det := isUnit_det_reactanceScattering_denom hZ0 hX
  have hAinv_mul : A⁻¹ * A = 1 := nonsing_inv_mul A hAdet
  have hmul_Ainv : A * A⁻¹ = 1 := mul_nonsing_inv A hAdet
  have hAB : A * B = B * A := by
    ext i j
    simp [A, B, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    ring
  have hcomm : A⁻¹ * B = B * A⁻¹ := by
    calc A⁻¹ * B = A⁻¹ * (B * (A * A⁻¹)) := by rw [hmul_Ainv, Matrix.mul_one]
      _ = A⁻¹ * ((B * A) * A⁻¹) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ * ((A * B) * A⁻¹) := by rw [hAB]
      _ = (A⁻¹ * A) * (B * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B * A⁻¹ := by rw [hAinv_mul, Matrix.one_mul]
  rw [reactanceScattering_def]
  change (1 - A⁻¹ * B) * A = ((2 * Z0 : ℝ) : ℂ) • 1
  rw [Matrix.sub_mul, Matrix.one_mul, hcomm, Matrix.mul_assoc, hAinv_mul, Matrix.mul_one]
  ext i j
  by_cases h : i = j
  · subst h; simp [A, B]; ring
  · simp [A, B, Matrix.one_apply_ne h]

/-- For any real symmetric reactance matrix `XI` and nonzero `Z0 ≠ 0`,
`1 - reactanceScattering Z0 XI` has invertible determinant. -/
theorem isUnit_det_one_sub_reactanceScattering [Fintype n] [DecidableEq n] {Z0 : ℝ}
    (hZ0 : Z0 ≠ 0) {XI : Matrix n n ℝ} (hX : XI.IsSymm) :
    IsUnit (1 - reactanceScattering Z0 XI).det := by
  rw [reactanceScattering_eq_neg_cayley hZ0]
  refine Matrix.isUnit_det_one_sub_neg_cayley ?_
  ext i j
  rw [conjTranspose_apply, map_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal ((hX.smul (-Z0⁻¹)).apply i j)

/-- For any nonempty port index type `[Nonempty n]` and `Z0 ≠ 0`, the identity scattering matrix
`1 : Matrix n n ℂ` satisfies `IsFullyConnectedScattering` yet never equals
`reactanceScattering Z0 XI` for any finite real symmetric reactance matrix `XI`. -/
theorem one_not_mem_range_reactanceScattering [Fintype n] [DecidableEq n] [Nonempty n]
    {Z0 : ℝ} (hZ0 : Z0 ≠ 0) :
    IsFullyConnectedScattering (1 : Matrix n n ℂ) ∧
      ∀ XI : Matrix n n ℝ, XI.IsSymm → reactanceScattering Z0 XI ≠ 1 := by
  have hfc : IsFullyConnectedScattering (1 : Matrix n n ℂ) := by
    rw [isFullyConnectedScattering_iff]
    exact ⟨Matrix.isSymm_one, OneMemClass.one_mem _⟩
  refine ⟨hfc, fun XI hX heq ↦ ?_⟩
  have hunit : IsUnit (1 - reactanceScattering Z0 XI).det :=
    isUnit_det_one_sub_reactanceScattering hZ0 hX
  rw [heq, sub_self, Matrix.det_zero] at hunit
  exact zero_ne_one (isUnit_zero_iff.mp hunit)

/-- For `n = Fin 2`, `diagonal ![1, -1]` satisfies `IsFullyConnectedScattering` yet lies outside
the Cayley image of finite real symmetric reactance matrices for any `Z0 ≠ 0`. -/
theorem signedDiag_not_mem_range_reactanceScattering {Z0 : ℝ} (hZ0 : Z0 ≠ 0) :
    IsFullyConnectedScattering (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∀ XI : Matrix (Fin 2) (Fin 2) ℝ, XI.IsSymm →
        reactanceScattering Z0 XI ≠ diagonal ![1, -1] := by
  have hfc : IsFullyConnectedScattering (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [isFullyConnectedScattering_iff]
    refine ⟨Matrix.isSymm_diagonal _, ?_⟩
    rw [mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  refine ⟨hfc, fun XI hX heq ↦ ?_⟩
  have hunit : IsUnit (1 - reactanceScattering Z0 XI).det :=
    isUnit_det_one_sub_reactanceScattering hZ0 hX
  rw [heq] at hunit
  have hdet0 : (1 - (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp
  rw [hdet0] at hunit
  exact zero_ne_one (isUnit_zero_iff.mp hunit)

/-- Sharp Cayley range characterization (`L313`): for `Z0 ≠ 0`, a matrix `Θ : Matrix n n ℂ` equals
`reactanceScattering Z0 XI` for some real symmetric reactance matrix `XI` if and only if
`IsFullyConnectedScattering Θ ∧ IsUnit (1 - Θ).det`. -/
theorem mem_range_reactanceScattering_iff [Fintype n] [DecidableEq n] {Z0 : ℝ} (hZ0 : Z0 ≠ 0)
    (Θ : Matrix n n ℂ) :
    (∃ XI : Matrix n n ℝ, XI.IsSymm ∧ reactanceScattering Z0 XI = Θ) ↔
      IsFullyConnectedScattering Θ ∧ IsUnit (1 - Θ).det := by
  have heq : (∃ XI : Matrix n n ℝ, XI.IsSymm ∧ reactanceScattering Z0 XI = Θ) ↔
      (∃ Y : Matrix n n ℝ, Y.IsSymm ∧ -Matrix.cayley (Y.map Complex.ofReal) = Θ) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨XI, hX, hΘ⟩
      refine ⟨(-Z0⁻¹ : ℝ) • XI, hX.smul _, ?_⟩
      rwa [← reactanceScattering_eq_neg_cayley hZ0]
    · rintro ⟨Y, hY, hΘ⟩
      refine ⟨(-Z0 : ℝ) • Y, hY.smul _, ?_⟩
      rw [reactanceScattering_eq_neg_cayley hZ0, smul_smul, neg_mul_neg, inv_mul_cancel₀ hZ0,
        one_smul]
      exact hΘ
  rw [heq]
  exact Matrix.mem_range_neg_cayley_ofReal_isSymm_iff Θ

/-- Group-connected sharp Cayley range characterization (`L313`, `\eqref{eq:P-GC-c1}`–
`\eqref{eq:P-GC-c2}` vs `\eqref{eq:T(X)}` and `\eqref{eq:X group}`): for `Z0 ≠ 0`, a matrix
`Θ : Matrix (m × g) (m × g) ℂ` equals `reactanceScattering Z0 (blockDiagonal X)` for a family of
real symmetric reactance blocks `X` if and only if `IsGroupConnectedScattering Θ` and
`IsUnit (1 - Θ).det`. -/
theorem mem_range_reactanceScattering_blockDiagonal_iff [Fintype g] [DecidableEq g] [Fintype m]
    [DecidableEq m] {Z0 : ℝ} (hZ0 : Z0 ≠ 0) (Θ : Matrix (m × g) (m × g) ℂ) :
    (∃ X : g → Matrix m m ℝ, (∀ k, (X k).IsSymm) ∧
        reactanceScattering Z0 (blockDiagonal X) = Θ) ↔
      IsGroupConnectedScattering Θ ∧ IsUnit (1 - Θ).det := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨isGroupConnectedScattering_reactanceScattering hZ0 hX, ?_⟩
    rw [reactanceScattering_blockDiagonal hZ0 hX,
      show (1 : Matrix (m × g) (m × g) ℂ) = blockDiagonal (1 : g → Matrix m m ℂ) from
        blockDiagonal_one.symm,
      ← blockDiagonal_sub, det_blockDiagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦
      isUnit_iff_ne_zero.mp (isUnit_det_one_sub_reactanceScattering hZ0 (hX k)))
  · rintro ⟨hgc, hdet⟩
    rw [isGroupConnectedScattering_iff] at hgc
    rcases hgc with ⟨B, rfl, hB⟩
    rw [show (1 : Matrix (m × g) (m × g) ℂ) = blockDiagonal (1 : g → Matrix m m ℂ) from
        blockDiagonal_one.symm,
      ← blockDiagonal_sub, det_blockDiagonal] at hdet
    have hdetk : ∀ k : g, IsUnit (1 - B k).det := fun k ↦
      isUnit_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mp (isUnit_iff_ne_zero.mp hdet) k (Finset.mem_univ k))
    have hchoice : ∀ k : g, ∃ Xk : Matrix m m ℝ,
        Xk.IsSymm ∧ reactanceScattering Z0 Xk = B k :=
      fun k ↦ (mem_range_reactanceScattering_iff hZ0 (B k)).mpr ⟨hB k, hdetk k⟩
    choose X hXsymm hXeq using hchoice
    refine ⟨X, hXsymm, ?_⟩
    rw [reactanceScattering_blockDiagonal hZ0 hXsymm]
    exact congrArg blockDiagonal (funext hXeq)

/-- Group-connected Cayley exclusion counterexample (`L313`): for nonempty group and block types
and `Z0 ≠ 0`, `1 : Matrix (m × g) (m × g) ℂ` satisfies `IsGroupConnectedScattering` yet never
equals `reactanceScattering Z0 (blockDiagonal X)` for any symmetric reactance blocks `X`. -/
theorem one_not_mem_range_reactanceScattering_blockDiagonal [Fintype g] [DecidableEq g]
    [Fintype m] [DecidableEq m] [Nonempty g] [Nonempty m] {Z0 : ℝ} (hZ0 : Z0 ≠ 0) :
    IsGroupConnectedScattering (1 : Matrix (m × g) (m × g) ℂ) ∧
      ∀ X : g → Matrix m m ℝ, (∀ k, (X k).IsSymm) →
        reactanceScattering Z0 (blockDiagonal X) ≠ 1 := by
  refine ⟨?_, fun X hX heq ↦ ?_⟩
  · rw [show (1 : Matrix (m × g) (m × g) ℂ) = blockDiagonal (1 : g → Matrix m m ℂ) from
        blockDiagonal_one.symm,
      isGroupConnectedScattering_blockDiagonal_iff]
    intro k
    rw [isFullyConnectedScattering_iff]
    exact ⟨Matrix.isSymm_one, OneMemClass.one_mem _⟩
  · have hmem := (mem_range_reactanceScattering_blockDiagonal_iff hZ0 1).mp ⟨X, hX, heq⟩
    rw [sub_self, Matrix.det_zero] at hmem
    exact zero_ne_one (isUnit_zero_iff.mp hmem.2)

/-- Unconditional spectral decomposition `\label{eq:T-dec}`: **every** complex symmetric unitary
matrix `Θ : Matrix n n ℂ` (including matrices with `+1` as an eigenvalue) admits a factorization
`Θ = orthogonalPhaseScattering V d` for some `V ∈ orthogonalGroup n ℝ` and `d : n → ℝ`. -/
theorem exists_orthogonalPhaseScattering_eq [Fintype n] [DecidableEq n] {Θ : Matrix n n ℂ}
    (hΘ : IsFullyConnectedScattering Θ) :
    ∃ (V : Matrix n n ℝ) (d : n → ℝ),
      V ∈ orthogonalGroup n ℝ ∧ Θ = orthogonalPhaseScattering V d := by
  obtain ⟨V, d, hV, hΘeq⟩ :=
    Matrix.exists_orthogonal_diagonal_exp_of_mem_complexSymmetricUnitarySet hΘ
  exact ⟨V, d, hV, hΘeq.trans (orthogonalPhaseScattering_def V d).symm⟩

end CayleyErratum

/-! ### Note 2: `ℂ`-Linear Independence Counterexamples for Propositions 1 and 2 -/

section LinearIndependenceErratum

open Complex Matrix

private lemma rank_risDiffMatrix_le_two_of_vecMulVec {n : Type*} [Fintype n]
    {hRI hIT : n → ℂ} {u₁ v₁ u₂ v₂ : n → ℝ}
    (hRI_eq : risSymmRI hRI = vecMulVec u₁ v₁)
    (hIT_eq : risSymmIT hIT = vecMulVec u₂ v₂) :
    (risDiffMatrix hRI hIT).rank ≤ 2 := by
  have hr1 : (risSymmRI hRI).rank ≤ 1 := by
    rw [hRI_eq]
    exact Matrix.rank_vecMulVec_le _ _
  have hr2 : (risSymmIT hIT).rank ≤ 1 := by
    rw [hIT_eq]
    exact Matrix.rank_vecMulVec_le _ _
  rw [risDiffMatrix_def, sub_eq_add_neg]
  calc (risSymmRI hRI + -risSymmIT hIT).rank
      ≤ (risSymmRI hRI).rank + (-risSymmIT hIT).rank := Matrix.rank_add_le _ _
    _ = (risSymmRI hRI).rank + (risSymmIT hIT).rank := by rw [Matrix.rank_neg]
    _ ≤ 1 + 1 := Nat.add_le_add hr1 hr2

/-- Counterexample to `\label{pro:NI23}` for `N_I = 2`: `ℂ`-linearly independent unit vectors
with all entries nonzero can produce `risDiffMatrix hRI hIT = 0` (`rank = 0 < 2`). -/
theorem exists_linearIndependent_unit_risDiffMatrix_eq_zero_fin_two :
    ∃ hRI hIT : Fin 2 → ℂ,
      LinearIndependent ℂ ![hRI, hIT] ∧
        ‖WithLp.toLp 2 hRI‖ = 1 ∧ ‖WithLp.toLp 2 hIT‖ = 1 ∧
        (∀ i, hRI i ≠ 0) ∧ (∀ i, hIT i ≠ 0) ∧
        risDiffMatrix hRI hIT = 0 ∧ (risDiffMatrix hRI hIT).rank = 0 := by
  let s : ℝ := 1 / Real.sqrt 2
  have hs_ne : s ≠ 0 := div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs_sq : s ^ 2 = 1 / 2 := by
    simp only [s, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let hRI : Fin 2 → ℂ := ![(s : ℂ), Complex.I * (s : ℂ)]
  let hIT : Fin 2 → ℂ := ![(s : ℂ), -(Complex.I * (s : ℂ))]
  have hzero : risDiffMatrix hRI hIT = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [risDiffMatrix_apply, risSymmRI_apply, risSymmIT_apply, hRI, hIT]
  refine ⟨hRI, hIT, ?_, ?_, ?_, ?_, ?_, hzero, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 * (s : ℂ) + c 1 * (s : ℂ) = 0 := by
      simpa [Fin.sum_univ_two, hRI, hIT] using congrFun hc 0
    have h1 : c 0 * (Complex.I * (s : ℂ)) - c 1 * (Complex.I * (s : ℂ)) = 0 := by
      have h' := congrFun hc 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hRI, hIT,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h'
      linear_combination h'
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    have hIs_c : Complex.I * (s : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hs_c
    have hc0 : c 0 = 0 := by
      have hadd : (2 : ℂ) * (Complex.I * (s : ℂ)) * c 0 = 0 := by
        linear_combination Complex.I * h0 + h1
      exact (mul_eq_zero.mp hadd).resolve_left (mul_ne_zero two_ne_zero hIs_c)
    have hc1 : c 1 = 0 := by
      have hsub : (2 : ℂ) * (Complex.I * (s : ℂ)) * c 1 = 0 := by
        linear_combination Complex.I * h0 - h1
      exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero hIs_c)
    fin_cases i <;> assumption
  · have hsq : ‖WithLp.toLp 2 hRI‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [hRI, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 hRI)]
  · have hsq : ‖WithLp.toLp 2 hIT‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [hIT, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 hIT)]
  · intro i; fin_cases i <;> simp [hRI, hs_ne]
  · intro i; fin_cases i <;> simp [hIT, hs_ne]
  · rw [hzero, Matrix.rank_zero]

/-- Counterexample to `\label{pro:NI23}` for `N_I = 3`: `ℂ`-linearly independent unit vectors
with all entries nonzero can yield `(risDiffMatrix hRI hIT).rank ≤ 2 < 3`. -/
theorem exists_linearIndependent_unit_rank_risDiffMatrix_lt_fin_three :
    ∃ hRI hIT : Fin 3 → ℂ,
      LinearIndependent ℂ ![hRI, hIT] ∧
        ‖WithLp.toLp 2 hRI‖ = 1 ∧ ‖WithLp.toLp 2 hIT‖ = 1 ∧
        (∀ i, hRI i ≠ 0) ∧ (∀ i, hIT i ≠ 0) ∧
        (risDiffMatrix hRI hIT).rank ≤ 2 := by
  let a : ℝ := 1 / Real.sqrt 3
  let b : ℝ := 1 / Real.sqrt 6
  have ha_ne : a ≠ 0 := div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hb_ne : b ≠ 0 := div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have ha_sq : a ^ 2 = 1 / 3 := by
    simp only [a, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hb_sq : b ^ 2 = 1 / 6 := by
    simp only [b, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  let hRI : Fin 3 → ℂ := ![(a : ℂ), (a : ℂ), (a : ℂ)]
  let hIT : Fin 3 → ℂ := ![(b : ℂ), (b : ℂ), -((2 * b : ℝ) : ℂ)]
  refine ⟨hRI, hIT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 * (a : ℂ) + c 1 * (b : ℂ) = 0 := by
      simpa [Fin.sum_univ_two, hRI, hIT] using congrFun hc 0
    have h2 : c 0 * (a : ℂ) - 2 * c 1 * (b : ℂ) = 0 := by
      have h' := congrFun hc 2
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hRI, hIT,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h'
      change c 0 * (a : ℂ) + c 1 * -((2 * b : ℝ) : ℂ) = 0 at h'
      push_cast at h'
      linear_combination h'
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
    have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_ne
    have hc0 : c 0 = 0 := by
      have h : (3 : ℂ) * (a : ℂ) * c 0 = 0 := by linear_combination 2 * h0 + h2
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ha_c)
    have hc1 : c 1 = 0 := by
      have h : (3 : ℂ) * (b : ℂ) * c 1 = 0 := by linear_combination h0 - h2
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hb_c)
    fin_cases i <;> assumption
  · have hsq : ‖WithLp.toLp 2 hRI‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      change ‖(a : ℂ)‖ ^ 2 + ‖(a : ℂ)‖ ^ 2 + ‖(a : ℂ)‖ ^ 2 = 1
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 hRI)]
  · have hsq : ‖WithLp.toLp 2 hIT‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      change ‖(b : ℂ)‖ ^ 2 + ‖(b : ℂ)‖ ^ 2 + ‖-((2 * b : ℝ) : ℂ)‖ ^ 2 = 1
      simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 hIT)]
  · intro i; fin_cases i <;> simp [hRI, ha_ne]
  · intro i; fin_cases i <;> simp [hIT, hb_ne]
  · have hRI_real : risSymmRI hRI = vecMulVec ![a, a, a] ![a, a, a] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [risSymmRI_apply, hRI, vecMulVec_apply]
    have hIT_real : risSymmIT hIT = vecMulVec ![b, b, -(2 * b)] ![b, b, -(2 * b)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [risSymmIT_apply, hIT, vecMulVec_apply]
    exact rank_risDiffMatrix_le_two_of_vecMulVec hRI_real hIT_real

/-- Counterexample to `\label{pro:NI4}` for `N_I = 4`: `ℂ`-linearly independent unit vectors
with all entries nonzero can yield `(risDiffMatrix hRI hIT).rank ≤ 2 < 4`. -/
theorem exists_linearIndependent_unit_rank_risDiffMatrix_le_two_fin_four :
    ∃ hRI hIT : Fin 4 → ℂ,
      LinearIndependent ℂ ![hRI, hIT] ∧
        ‖WithLp.toLp 2 hRI‖ = 1 ∧ ‖WithLp.toLp 2 hIT‖ = 1 ∧
        (∀ i, hRI i ≠ 0) ∧ (∀ i, hIT i ≠ 0) ∧
        (risDiffMatrix hRI hIT).rank ≤ 2 := by
  let hRI : Fin 4 → ℂ := ![(1 / 2 : ℂ), (1 / 2 : ℂ), (1 / 2 : ℂ), (1 / 2 : ℂ)]
  let hIT : Fin 4 → ℂ := ![(1 / 2 : ℂ), (1 / 2 : ℂ), -(1 / 2 : ℂ), -(1 / 2 : ℂ)]
  refine ⟨hRI, hIT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 * (1 / 2 : ℂ) + c 1 * (1 / 2 : ℂ) = 0 := by
      simpa [Fin.sum_univ_two, hRI, hIT] using congrFun hc 0
    have h2 : c 0 * (1 / 2 : ℂ) - c 1 * (1 / 2 : ℂ) = 0 := by
      have h' := congrFun hc 2
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hRI, hIT,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h'
      change c 0 * (1 / 2 : ℂ) + c 1 * -(1 / 2 : ℂ) = 0 at h'
      linear_combination h'
    have hc0 : c 0 = 0 := by linear_combination h0 + h2
    have hc1 : c 1 = 0 := by linear_combination h0 - h2
    fin_cases i <;> assumption
  · have hsq : ‖WithLp.toLp 2 hRI‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      norm_num [hRI]
    nlinarith [norm_nonneg (WithLp.toLp 2 hRI)]
  · have hsq : ‖WithLp.toLp 2 hIT‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      norm_num [hIT]
    nlinarith [norm_nonneg (WithLp.toLp 2 hIT)]
  · intro i; fin_cases i <;> norm_num [hRI]
  · intro i; fin_cases i <;> norm_num [hIT]
  · have hRI_real : risSymmRI hRI =
        vecMulVec ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2] ![1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [risSymmRI_apply, hRI, vecMulVec_apply]
    have hIT_real : risSymmIT hIT =
        vecMulVec ![(1 / 2 : ℝ), 1 / 2, -(1 / 2), -(1 / 2)]
          ![(1 / 2 : ℝ), 1 / 2, -(1 / 2), -(1 / 2)] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [risSymmIT_apply, hIT, vecMulVec_apply]
    exact rank_risDiffMatrix_le_two_of_vecMulVec hRI_real hIT_real

/-- For any channel vector `v : n → ℂ`, setting `hIT = star v` yields
`risDiffMatrix v (star v) = 0` identically, because `risSymmIT (star v) = risSymmRI v`. -/
theorem risDiffMatrix_star_right {n : Type*} (v : n → ℂ) :
    risDiffMatrix v (star v) = 0 := by
  ext i j
  simp [risDiffMatrix_apply, risSymmRI_apply, risSymmIT_apply]

/-- General `N ≥ 2` complex-conjugate counterexample to `\label{pro:NI23}` and `\label{pro:NI4}`:
for every `N ≥ 2`, there exist `ℂ`-linearly independent unit vectors `hRI, hIT : Fin N → ℂ` with
all entries nonzero such that `risDiffMatrix hRI hIT = 0` (`rank = 0`). -/
theorem exists_linearIndependent_unit_risDiffMatrix_eq_zero_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    ∃ hRI hIT : Fin N → ℂ,
      LinearIndependent ℂ ![hRI, hIT] ∧
        ‖WithLp.toLp 2 hRI‖ = 1 ∧ ‖WithLp.toLp 2 hIT‖ = 1 ∧
        (∀ i, hRI i ≠ 0) ∧ (∀ i, hIT i ≠ 0) ∧
        risDiffMatrix hRI hIT = 0 ∧ (risDiffMatrix hRI hIT).rank = 0 := by
  let a : ℝ := 1 / Real.sqrt N
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hN
  have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have ha_ne : a ≠ 0 := div_ne_zero one_ne_zero hsqrt_ne
  have ha_sq : a ^ 2 = 1 / (N : ℝ) := by
    simp only [a, div_pow, one_pow, Real.sq_sqrt hN_pos.le]
  let hRI : Fin N → ℂ := fun i ↦ if i.val = 0 then (a : ℂ) else Complex.I * (a : ℂ)
  let hIT : Fin N → ℂ := star hRI
  have hzero : risDiffMatrix hRI hIT = 0 := risDiffMatrix_star_right hRI
  refine ⟨hRI, hIT, ?_, ?_, ?_, ?_, ?_, hzero, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0_raw := congrFun hc ⟨0, by omega⟩
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0_raw
    have h0 : c 0 * (a : ℂ) + c 1 * (a : ℂ) = 0 := by
      simpa [hRI, hIT] using h0_raw
    have h1_raw := congrFun hc ⟨1, by omega⟩
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h1_raw
    have h1 : c 0 * (Complex.I * (a : ℂ)) - c 1 * (Complex.I * (a : ℂ)) = 0 := by
      have h1' : c 0 * (Complex.I * (a : ℂ)) + c 1 * (-(Complex.I * (a : ℂ))) = 0 := by
        simpa [hRI, hIT] using h1_raw
      linear_combination h1'
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
    have hIa_c : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero ha_c
    have hc0 : c 0 = 0 := by
      have hadd : (2 : ℂ) * (Complex.I * (a : ℂ)) * c 0 = 0 := by
        linear_combination Complex.I * h0 + h1
      exact (mul_eq_zero.mp hadd).resolve_left (mul_ne_zero two_ne_zero hIa_c)
    have hc1 : c 1 = 0 := by
      have hsub : (2 : ℂ) * (Complex.I * (a : ℂ)) * c 1 = 0 := by
        linear_combination Complex.I * h0 - h1
      exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero hIa_c)
    fin_cases i <;> assumption
  · have hnorm_sq : ‖WithLp.toLp 2 hRI‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin N, ‖WithLp.toLp 2 hRI i‖ ^ 2 = a ^ 2 := by
        intro i
        change ‖hRI i‖ ^ 2 = a ^ 2
        dsimp only [hRI]
        split_ifs
        · simp [Complex.norm_real, Real.norm_eq_abs]
        · simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ha_sq]
      exact mul_one_div_cancel hN_pos.ne'
    nlinarith [norm_nonneg (WithLp.toLp 2 hRI)]
  · have hnorm_sq : ‖WithLp.toLp 2 hRI‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin N, ‖WithLp.toLp 2 hRI i‖ ^ 2 = a ^ 2 := by
        intro i
        change ‖hRI i‖ ^ 2 = a ^ 2
        dsimp only [hRI]
        split_ifs
        · simp [Complex.norm_real, Real.norm_eq_abs]
        · simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ha_sq]
      exact mul_one_div_cancel hN_pos.ne'
    have hstar_norm : ‖WithLp.toLp 2 hIT‖ = ‖WithLp.toLp 2 hRI‖ := by
      simpa [hIT] using norm_toLp_star hRI
    rw [hstar_norm]
    nlinarith [norm_nonneg (WithLp.toLp 2 hRI)]
  · intro i
    dsimp only [hRI]
    split_ifs
    · exact Complex.ofReal_ne_zero.mpr ha_ne
    · exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha_ne)
  · intro i
    have hRI_ne : hRI i ≠ 0 := by
      dsimp only [hRI]
      split_ifs
      · exact Complex.ofReal_ne_zero.mpr ha_ne
      · exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha_ne)
    exact fun h ↦ hRI_ne (by simpa [hIT] using congrArg star h)
  · rw [hzero, Matrix.rank_zero]

/-- General `N ≥ 4` real unit counterexample to `\label{pro:NI4}`: for every `N ≥ 4`, there exist
`ℂ`-linearly independent unit real vectors `hRI, hIT : Fin N → ℂ` with all entries nonzero such
that `(risDiffMatrix hRI hIT).rank ≤ 2 < 4`. -/
theorem exists_linearIndependent_unit_rank_risDiffMatrix_le_two_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    ∃ hRI hIT : Fin N → ℂ,
      LinearIndependent ℂ ![hRI, hIT] ∧
        ‖WithLp.toLp 2 hRI‖ = 1 ∧ ‖WithLp.toLp 2 hIT‖ = 1 ∧
        (∀ i, hRI i ≠ 0) ∧ (∀ i, hIT i ≠ 0) ∧
        (risDiffMatrix hRI hIT).rank ≤ 2 := by
  let a : ℝ := 1 / Real.sqrt N
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hN
  have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have ha_ne : a ≠ 0 := div_ne_zero one_ne_zero hsqrt_ne
  have ha_sq : a ^ 2 = 1 / (N : ℝ) := by
    simp only [a, div_pow, one_pow, Real.sq_sqrt hN_pos.le]
  let hRI : Fin N → ℂ := fun _ ↦ (a : ℂ)
  let hIT : Fin N → ℂ := fun i ↦ if i.val = 0 then (a : ℂ) else -(a : ℂ)
  refine ⟨hRI, hIT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0_raw := congrFun hc ⟨0, by omega⟩
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0_raw
    have h0 : c 0 * (a : ℂ) + c 1 * (a : ℂ) = 0 := by
      simpa [hRI, hIT] using h0_raw
    have h1_raw := congrFun hc ⟨1, by omega⟩
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h1_raw
    have h1 : c 0 * (a : ℂ) - c 1 * (a : ℂ) = 0 := by
      have h1' : c 0 * (a : ℂ) + c 1 * (-(a : ℂ)) = 0 := by
        simpa [hRI, hIT] using h1_raw
      linear_combination h1'
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
    have hc0 : c 0 = 0 := by
      have hadd : (2 : ℂ) * (a : ℂ) * c 0 = 0 := by linear_combination h0 + h1
      exact (mul_eq_zero.mp hadd).resolve_left (mul_ne_zero two_ne_zero ha_c)
    have hc1 : c 1 = 0 := by
      have hsub : (2 : ℂ) * (a : ℂ) * c 1 = 0 := by linear_combination h0 - h1
      exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero ha_c)
    fin_cases i <;> assumption
  · have hnorm_sq : ‖WithLp.toLp 2 hRI‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin N, ‖WithLp.toLp 2 hRI i‖ ^ 2 = a ^ 2 := by
        intro i
        change ‖(a : ℂ)‖ ^ 2 = a ^ 2
        simp [Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ha_sq]
      exact mul_one_div_cancel hN_pos.ne'
    nlinarith [norm_nonneg (WithLp.toLp 2 hRI)]
  · have hnorm_sq : ‖WithLp.toLp 2 hIT‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin N, ‖WithLp.toLp 2 hIT i‖ ^ 2 = a ^ 2 := by
        intro i
        change ‖hIT i‖ ^ 2 = a ^ 2
        dsimp only [hIT]
        split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ha_sq]
      exact mul_one_div_cancel hN_pos.ne'
    nlinarith [norm_nonneg (WithLp.toLp 2 hIT)]
  · intro _; exact Complex.ofReal_ne_zero.mpr ha_ne
  · intro i
    dsimp only [hIT]
    split_ifs
    · exact Complex.ofReal_ne_zero.mpr ha_ne
    · exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha_ne)
  · have hRI_real : risSymmRI hRI = vecMulVec (fun _ ↦ a) (fun _ ↦ a) := by
      ext i j; simp [risSymmRI_apply, hRI, vecMulVec_apply]
    have hIT_real : risSymmIT hIT =
        vecMulVec (fun i ↦ (hIT i).re) (fun i ↦ (hIT i).re) := by
      ext i j
      have him : ∀ x, (hIT x).im = 0 := fun x ↦ by
        dsimp only [hIT]; split_ifs <;> simp
      simp [risSymmIT_apply, him, vecMulVec_apply]
    exact rank_risDiffMatrix_le_two_of_vecMulVec hRI_real hIT_real

end LinearIndependenceErratum

/-! ### Note 3: Appendix A Factorization Sign in `\label{eq:lin-comb}` -/

section AppendixAFactorizationErratum

open Complex Matrix

/-- Complex factor `B = 1/√2 [h_RI^H, h_RI^T, j h_IT, j h_IT^*]` from `\label{eq:lin-comb}`. -/
noncomputable def appendixAB {n : Type*} (hRI hIT : n → ℂ) : Matrix n (Fin 4) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    Matrix.of fun i k ↦
      ![star (hRI i), hRI i, Complex.I * hIT i, Complex.I * star (hIT i)] k

theorem appendixAB_def {n : Type*} (hRI hIT : n → ℂ) :
    appendixAB hRI hIT =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        Matrix.of fun i k ↦
          ![star (hRI i), hRI i, Complex.I * hIT i, Complex.I * star (hIT i)] k := by
  rfl

@[simp]
theorem appendixAB_apply {n : Type*} (hRI hIT : n → ℂ) (i : n) (k : Fin 4) :
    appendixAB hRI hIT i k =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ![star (hRI i), hRI i, Complex.I * hIT i, Complex.I * star (hIT i)] k := by
  rfl

private lemma conj_pair_add_eq (z w : ℂ) :
    star z * w + z * star w = ((2 * (z.re * w.re + z.im * w.im) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp <;> ring

private lemma I_pair_add_eq (z w : ℂ) :
    (Complex.I * z) * star (Complex.I * w) +
        (Complex.I * star z) * star (Complex.I * star w) =
      ((2 * (z.re * w.re + z.im * w.im) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp <;> ring

/-- Appendix A factor `B * Bᴴ` (`\label{eq:lin-comb}`, L1139–1141) equals the positive sum
`risSymmRI hRI + risSymmIT hIT` rather than the difference `risDiffMatrix hRI hIT`, and strictly
differs from `risDiffMatrix hRI hIT` whenever `hIT ≠ 0`. -/
theorem appendixA_factor_eq_add_ne_sub {n : Type*} [Finite n] (hRI hIT : n → ℂ) :
    appendixAB hRI hIT * (appendixAB hRI hIT)ᴴ =
        (risSymmRI hRI + risSymmIT hIT).map Complex.ofReal ∧
      (hIT ≠ 0 → appendixAB hRI hIT * (appendixAB hRI hIT)ᴴ ≠
        (risDiffMatrix hRI hIT).map Complex.ofReal) := by
  have := Fintype.ofFinite n
  have hmul : appendixAB hRI hIT * (appendixAB hRI hIT)ᴴ =
      (risSymmRI hRI + risSymmIT hIT).map Complex.ofReal := by
    have hre_sq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (2⁻¹ : ℝ) := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    ext i j
    have h0 : appendixAB hRI hIT i 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (hRI i) := rfl
    have h1 : appendixAB hRI hIT i 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * hRI i := rfl
    have h2 : appendixAB hRI hIT i 2 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * hIT i) := rfl
    have h3 : appendixAB hRI hIT i 3 =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * star (hIT i)) := rfl
    have hj0 : appendixAB hRI hIT j 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (hRI j) := rfl
    have hj1 : appendixAB hRI hIT j 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * hRI j := rfl
    have hj2 : appendixAB hRI hIT j 2 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * hIT j) := rfl
    have hj3 : appendixAB hRI hIT j 3 =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * star (hIT j)) := rfl
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [conjTranspose_apply, h0, h1, h2, h3, hj0, hj1, hj2, hj3, map_apply,
      Matrix.add_apply, risSymmRI_apply, risSymmIT_apply]
    set s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hs_star : star s = s := Complex.conj_ofReal _
    have hs_sq : s * s = (2⁻¹ : ℂ) := by
      dsimp only [s]
      rw [← Complex.ofReal_mul, hre_sq, Complex.ofReal_inv, Complex.ofReal_ofNat]
    have hfactor :
        s * star (hRI i) * star (s * star (hRI j)) + s * hRI i * star (s * hRI j) +
          s * (Complex.I * hIT i) * star (s * (Complex.I * hIT j)) +
          s * (Complex.I * star (hIT i)) * star (s * (Complex.I * star (hIT j))) =
        (s * s) * ((star (hRI i) * hRI j + hRI i * star (hRI j)) +
          ((Complex.I * hIT i) * star (Complex.I * hIT j) +
            (Complex.I * star (hIT i)) * star (Complex.I * star (hIT j)))) := by
      simp only [star_mul', star_star, hs_star]
      ring
    rw [hfactor, hs_sq, conj_pair_add_eq, I_pair_add_eq]
    apply Complex.ext
    · simp; ring
    · simp
  refine ⟨hmul, fun hne heq ↦ hne ?_⟩
  have htr := congrArg Matrix.trace (hmul.symm.trans heq)
  simp only [Matrix.trace, Matrix.diag_apply, map_apply, Matrix.add_apply,
    risDiffMatrix_apply] at htr
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum] at htr
  have hr : ∑ i : n, (risSymmRI hRI i i + risSymmIT hIT i i) =
      ∑ i : n, (risSymmRI hRI i i - risSymmIT hIT i i) := Complex.ofReal_injective htr
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hr
  have hr0 : ∑ i : n, Complex.normSq (hIT i) = 0 := by
    have h0 : ∑ i : n, risSymmIT hIT i i = 0 := by linarith
    simpa [risSymmIT_apply, Complex.normSq_apply, sq] using h0
  exact funext fun i ↦ Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg (hIT j)).mp hr0 i
      (Finset.mem_univ i))

/-- Corrected indefinite factorization for `\label{eq:lin-comb}`: splitting the `hRI` and `hIT`
columns into `B₁` and `B₂` satisfies `B₁ * B₁ᴴ - B₂ * B₂ᴴ = (risDiffMatrix hRI hIT).map ofReal`. -/
theorem appendixA_signed_factor_eq_risDiffMatrix {n : Type*} (hRI hIT : n → ℂ) :
    let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let B₁ : Matrix n (Fin 2) ℂ := s • Matrix.of fun i k ↦ ![star (hRI i), hRI i] k
    let B₂ : Matrix n (Fin 2) ℂ :=
      s • Matrix.of fun i k ↦ ![Complex.I * hIT i, Complex.I * star (hIT i)] k
    B₁ * B₁ᴴ - B₂ * B₂ᴴ = (risDiffMatrix hRI hIT).map Complex.ofReal := by
  intro s B₁ B₂
  have hre_sq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (2⁻¹ : ℝ) := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hs_star : star s = s := Complex.conj_ofReal _
  have hs_sq : s * s = (2⁻¹ : ℂ) := by
    dsimp only [s]
    rw [← Complex.ofReal_mul, hre_sq, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ext i j
  have hB1_0 : ∀ x, B₁ x 0 = s * star (hRI x) := fun _ ↦ rfl
  have hB1_1 : ∀ x, B₁ x 1 = s * hRI x := fun _ ↦ rfl
  have hB2_0 : ∀ x, B₂ x 0 = s * (Complex.I * hIT x) := fun _ ↦ rfl
  have hB2_1 : ∀ x, B₂ x 1 = s * (Complex.I * star (hIT x)) := fun _ ↦ rfl
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
    hB1_0, hB1_1, hB2_0, hB2_1, map_apply, risDiffMatrix_apply, risSymmRI_apply, risSymmIT_apply]
  have hfactor :
      s * star (hRI i) * star (s * star (hRI j)) + s * hRI i * star (s * hRI j) -
        (s * (Complex.I * hIT i) * star (s * (Complex.I * hIT j)) +
          s * (Complex.I * star (hIT i)) * star (s * (Complex.I * star (hIT j)))) =
      (s * s) * ((star (hRI i) * hRI j + hRI i * star (hRI j)) -
        ((Complex.I * hIT i) * star (Complex.I * hIT j) +
          (Complex.I * star (hIT i)) * star (Complex.I * star (hIT j)))) := by
    simp only [star_mul', star_star, hs_star]
    ring
  rw [hfactor, hs_sq, conj_pair_add_eq, I_pair_add_eq]
  apply Complex.ext
  · simp; ring
  · simp

end AppendixAFactorizationErratum

end Papers.arxiv_2211_06117
