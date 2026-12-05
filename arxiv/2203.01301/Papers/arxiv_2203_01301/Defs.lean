module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Cabrelli, Ursula Molter, Daniel
   Suárez, "Frames of iterations and vector-valued model spaces", arXiv:2203.01301,
   https://arxiv.org/abs/2203.01301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.CompressedShift
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezInterpolation
public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
public import PaperLib.Analysis.Complex.WeightedComposition.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Definitions and Carriers for `arxiv-2203.01301`

This module defines the shared objects and operators for *Frames of iterations and vector-valued
model spaces* by Carlos Cabrelli, Ursula Molter, and Daniel Suárez (`arXiv:2203.01301v1`), built on
canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Unilateral and bilateral operator orbits**: `unilateralOrbit`, `bilateralOrbit`, and the
   multiplicity-`J` vector-valued spaces $H^2(\mathbb{T}, \ell^2(J)) = \ell^2(J, H^2(\mathbb{T}))$
   (`VecHardySpace J`) and $L^2(\mathbb{T}, \ell^2(J)) = \ell^2(J, L^2(\mathbb{T}))$
   (`VecL2Space J`), together with their shifts (`vecUnilateralShift`, `vecBilateralShift`),
   standard basis embeddings (`vecHardyStdBasis`, `vecL2StdBasis`), compressions
   (`compressedVecShift`), and coinvariant / doubly invariant subspace predicates
   (`IsVecShiftCoinvariant`, `IsVecBilateralDoublyInvariant`).
2. **Finite-multiplicity vector and matrix spaces**: $(H^2)^m$ (`FinHardySpace m`), $(L^2)^m$
   (`FinL2Space m`), $(H^\infty)^{m \times k}$ (`HInftyMatrix m k`), $(L^\infty)^{m \times k}$
   (`LInftyMatrix m k`), the canonical algebra equivalence `hardyMultiplierToHInfty` between
   boundary multipliers `TauCeti.hardyMultiplierAlgebra` and disk functions
   `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`, disk and Gelfand evaluations
   (`evalHInftyMatrixDisk`, `evalHInftyMatrixChar`), matrix Toeplitz and multiplication operators
   (`matrixToeplitz`, `matrixToeplitzStar`, `matrixMulOp`, `matrixMulOpStar`), rigid and inner
   matrices (`IsRigidMatrix`, `IsInnerMatrix`), vector model spaces $K_\Theta$ (`vecModelSpace`),
   and model operators $S_\Theta$ (`vecCompressedShift`).
3. **Unilateral and bilateral frame numbers and range functions**: `HasUnilateralOrbitFrameOfCard`,
   `unilateralFrameNumberNat`, `unilateralFrameNumber`, `HasBilateralOrbitFrameOfCard`,
   `bilateralFrameNumberNat`, `bilateralFrameNumber`, `UnilateralFrameNumberConjectureFor`,
   `UnilateralFrameNumberConjecture`, and measurable range functions `IsMeasurableRangeFunction`.
-/

public section

namespace Papers.arxiv_2203_01301

open MeasureTheory Complex TauCeti InnerProductSpace
open scoped ENNReal ComplexConjugate Matrix

/-! ### Section 1: Orbits and Multiplicity-`J` Vector-Valued Spaces -/

/-- The family of unilateral iterations $\{T^n f_j : n \in \mathbb{N}, j \in J\}$ indexed by
$\mathbb{N} \times J$. -/
def unilateralOrbit {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (f : J → H) (p : ℕ × J) : H :=
  (T ^ p.1) (f p.2)

theorem unilateralOrbit_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (f : J → H) :
    unilateralOrbit T f = fun p : ℕ × J ↦ (T ^ p.1) (f p.2) := by rfl

@[simp]
theorem unilateralOrbit_apply {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (f : J → H) (n : ℕ) (j : J) :
    unilateralOrbit T f (n, j) = (T ^ n) (f j) := by rfl

/-- The integer power $T^n : H \toL[\mathbb{C}] H$ ($n \in \mathbb{Z}$) of an invertible continuous
linear operator $T : H \simeqL[\mathbb{C}] H$. -/
def clmZPow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) : ℤ → (H →L[ℂ] H)
  | Int.ofNat n => (T : H →L[ℂ] H) ^ n
  | Int.negSucc n => (T.symm : H →L[ℂ] H) ^ (n + 1)

@[simp]
theorem clmZPow_natCast {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) (n : ℕ) :
    clmZPow T (n : ℤ) = (T : H →L[ℂ] H) ^ n := by rfl

theorem clmZPow_ofNat {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) (n : ℕ) :
    clmZPow T (Int.ofNat n) = (T : H →L[ℂ] H) ^ n := by rfl

@[simp]
theorem clmZPow_negSucc {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) (n : ℕ) :
    clmZPow T (Int.negSucc n) = (T.symm : H →L[ℂ] H) ^ (n + 1) := by rfl

@[simp]
theorem clmZPow_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) :
    clmZPow T 0 = ContinuousLinearMap.id ℂ H := by rfl

@[simp]
theorem clmZPow_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) :
    clmZPow T 1 = (T : H →L[ℂ] H) := by
  change (T : H →L[ℂ] H) ^ 1 = (T : H →L[ℂ] H)
  exact pow_one _

@[simp]
theorem clmZPow_neg_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H ≃L[ℂ] H) :
    clmZPow T (-1) = (T.symm : H →L[ℂ] H) := by
  change (T.symm : H →L[ℂ] H) ^ 1 = (T.symm : H →L[ℂ] H)
  exact pow_one _

/-- The family of bilateral iterations $\{T^n f_j : n \in \mathbb{Z}, j \in J\}$ of an invertible
operator $T : H \simeqL[\mathbb{C}] H$ indexed by $\mathbb{Z} \times J$. -/
def bilateralOrbit {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H ≃L[ℂ] H) (f : J → H) (p : ℤ × J) : H :=
  clmZPow T p.1 (f p.2)

theorem bilateralOrbit_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H ≃L[ℂ] H) (f : J → H) :
    bilateralOrbit T f = fun p : ℤ × J ↦ clmZPow T p.1 (f p.2) := by rfl

@[simp]
theorem bilateralOrbit_apply {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H ≃L[ℂ] H) (f : J → H) (n : ℤ) (j : J) :
    bilateralOrbit T f (n, j) = clmZPow T n (f j) := by rfl

/-- The vector-valued Hardy space $H^2(\mathbb{T}, \ell^2(J)) = \ell^2(J, H^2(\mathbb{T}))$. -/
abbrev VecHardySpace (J : Type*) : Type _ :=
  lp (fun _ : J ↦ TauCeti.HardySpace) 2

/-- The $n$-th scalar Taylor/Fourier coefficient functional on `TauCeti.HardySpace`. -/
noncomputable def scalarHardyCoeffCLM (n : ℕ) : TauCeti.HardySpace →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).comp
    TauCeti.hardyBasis.repr.toLinearIsometry.toContinuousLinearMap

@[simp]
theorem scalarHardyCoeffCLM_apply (n : ℕ) (f : TauCeti.HardySpace) :
    scalarHardyCoeffCLM n f = TauCeti.hardyBasis.repr f n := by rfl

/-- The $n$-th Taylor/Fourier coefficient sequence $a_n \in \ell^2(J)$ of
$g \in H^2(\mathbb{T}, \ell^2(J))$ in the representation $g(z) = \sum_{n \ge 0} a_n z^n$
(equation `(2.1)` of `arXiv:2203.01301v1`). -/
noncomputable def vecHardyTaylorCoeff {J : Type*} (g : VecHardySpace J) (n : ℕ) :
    lp (fun _ : J ↦ ℂ) 2 :=
  lp.ampliation J 2 (scalarHardyCoeffCLM n) g

@[simp]
theorem vecHardyTaylorCoeff_apply {J : Type*} (g : VecHardySpace J) (n : ℕ) (j : J) :
    vecHardyTaylorCoeff g n j = TauCeti.hardyBasis.repr (g j) n := by
  change lp.ampliation J 2 (scalarHardyCoeffCLM n) g j = _
  rw [lp.ampliation_apply_apply, scalarHardyCoeffCLM_apply]

/-- The unilateral shift $S$ of multiplicity $\#J$ on $H^2(\mathbb{T}, \ell^2(J))$. -/
noncomputable def vecUnilateralShift (J : Type*) :
    VecHardySpace J →L[ℂ] VecHardySpace J :=
  lp.ampliation J 2 TauCeti.hardyShift

theorem vecUnilateralShift_def (J : Type*) :
    vecUnilateralShift J = lp.ampliation J 2 TauCeti.hardyShift := by rfl

@[simp]
theorem vecUnilateralShift_apply {J : Type*} (g : VecHardySpace J) (j : J) :
    vecUnilateralShift J g j = TauCeti.hardyShift (g j) := by
  change lp.ampliation J 2 TauCeti.hardyShift g j = _
  exact lp.ampliation_apply_apply TauCeti.hardyShift g j

/-- The standard basis vector $e_j \in \ell^2(J) \subset H^2(\mathbb{T}, \ell^2(J))$. -/
noncomputable def vecHardyStdBasis {J : Type*} [DecidableEq J] (j : J) : VecHardySpace J :=
  lp.single 2 j (TauCeti.hardyBasis 0)

theorem vecHardyStdBasis_def {J : Type*} [DecidableEq J] (j : J) :
    vecHardyStdBasis j = lp.single 2 j (TauCeti.hardyBasis 0) := by rfl

/-- The compression $S_E := P_E S|_E : E \toL[\mathbb{C}] E$ of the unilateral shift $S$ to a
closed subspace $E \subset H^2(\mathbb{T}, \ell^2(J))$. -/
noncomputable def compressedVecShift {J : Type*} (E : Submodule ℂ (VecHardySpace J))
    [E.HasOrthogonalProjection] : E →L[ℂ] E :=
  E.orthogonalProjectionOnto.comp ((vecUnilateralShift J).comp E.subtypeL)

theorem compressedVecShift_def {J : Type*} (E : Submodule ℂ (VecHardySpace J))
    [E.HasOrthogonalProjection] :
    compressedVecShift E =
      E.orthogonalProjectionOnto.comp ((vecUnilateralShift J).comp E.subtypeL) := by rfl

@[simp]
theorem coe_compressedVecShift_apply {J : Type*} (E : Submodule ℂ (VecHardySpace J))
    [E.HasOrthogonalProjection] (x : E) :
    (compressedVecShift E x : VecHardySpace J) =
      E.starProjection (vecUnilateralShift J (x : VecHardySpace J)) := by rfl

/-- A closed subspace $E \subset H^2(\mathbb{T}, \ell^2(J))$ is coinvariant for $S$ (a model space)
if $E^\perp$ is $S$-invariant. -/
def IsVecShiftCoinvariant {J : Type*} (E : Submodule ℂ (VecHardySpace J)) : Prop :=
  IsClosed (E : Set (VecHardySpace J)) ∧ ∀ x ∈ Eᗮ, vecUnilateralShift J x ∈ Eᗮ

theorem isVecShiftCoinvariant_def {J : Type*} (E : Submodule ℂ (VecHardySpace J)) :
    IsVecShiftCoinvariant E =
      (IsClosed (E : Set (VecHardySpace J)) ∧ ∀ x ∈ Eᗮ, vecUnilateralShift J x ∈ Eᗮ) := by rfl

@[simp]
theorem isVecShiftCoinvariant_iff {J : Type*} {E : Submodule ℂ (VecHardySpace J)} :
    IsVecShiftCoinvariant E ↔
      IsClosed (E : Set (VecHardySpace J)) ∧ ∀ x ∈ Eᗮ, vecUnilateralShift J x ∈ Eᗮ := by rfl

/-- Scalar $L^2(\mathbb{T})$ on the unit circle with normalized Haar measure. -/
abbrev CircleL2 : Type :=
  Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))

/-- Scalar $L^\infty(\mathbb{T})$ on the unit circle with normalized Haar measure. -/
abbrev CircleLInfty : Type :=
  Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))

/-- The vector-valued Lebesgue space $L^2(\mathbb{T}, \ell^2(J)) = \ell^2(J, L^2(\mathbb{T}))$. -/
abbrev VecL2Space (J : Type*) : Type _ :=
  lp (fun _ : J ↦ CircleL2) 2

private lemma fourierLp_zero_eq_one : fourierLp (T := 1) ∞ 0 = (1 : CircleLInfty) := Lp.ext <| by
  filter_upwards [coeFn_fourierLp (T := 1) ∞ 0,
    Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1))] with t h0 h1
  rw [h0, h1, fourier_zero, Pi.one_apply]

private lemma fourierLp_add_eq_mul (m n : ℤ) :
    fourierLp (T := 1) ∞ (m + n) = fourierLp (T := 1) ∞ m * fourierLp (T := 1) ∞ n :=
  Lp.ext <| by
    filter_upwards [coeFn_fourierLp (T := 1) ∞ (m + n),
      Lp.coeFn_mul (fourierLp (T := 1) ∞ m) (fourierLp (T := 1) ∞ n),
      coeFn_fourierLp (T := 1) ∞ m, coeFn_fourierLp (T := 1) ∞ n] with t hmn hmul hm hn
    rw [hmn, hmul, Pi.mul_apply, hm, hn, fourier_add]

/-- The scalar bilateral shift $U : L^2(\mathbb{T}) \simeqL[\mathbb{C}] L^2(\mathbb{T})$ given by
multiplication by $z = e^{2\pi i t}$. -/
noncomputable def scalarBilateralShift : CircleL2 ≃L[ℂ] CircleL2 :=
  ContinuousLinearEquiv.equivOfInverse
    (MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ (1 : ℤ)))
    (MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1 : ℤ)))
    (fun f ↦ by
      change (MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1 : ℤ)) ∘L
        MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ (1 : ℤ))) f = f
      rw [MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator,
        ← fourierLp_add_eq_mul, neg_add_cancel, fourierLp_zero_eq_one,
        ← map_one (algebraMap ℂ CircleLInfty),
        MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]
      rfl)
    (fun f ↦ by
      change (MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ (1 : ℤ)) ∘L
        MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1 : ℤ))) f = f
      rw [MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator,
        ← fourierLp_add_eq_mul, add_neg_cancel, fourierLp_zero_eq_one,
        ← map_one (algebraMap ℂ CircleLInfty),
        MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]
      rfl)

@[simp]
theorem coe_scalarBilateralShift :
    (scalarBilateralShift : CircleL2 →L[ℂ] CircleL2) =
      MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ (1 : ℤ)) := by rfl

@[simp]
theorem coe_scalarBilateralShift_symm :
    (scalarBilateralShift.symm : CircleL2 →L[ℂ] CircleL2) =
      MeasureTheory.Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1 : ℤ)) := by rfl

/-- The bilateral shift $U$ of multiplicity $\#J$ on $L^2(\mathbb{T}, \ell^2(J))$. -/
noncomputable def vecBilateralShift (J : Type*) :
    VecL2Space J ≃L[ℂ] VecL2Space J :=
  ContinuousLinearEquiv.equivOfInverse
    (lp.ampliation J 2 (scalarBilateralShift : CircleL2 →L[ℂ] CircleL2))
    (lp.ampliation J 2 (scalarBilateralShift.symm : CircleL2 →L[ℂ] CircleL2))
    (fun f ↦ by
      ext1; ext1 j
      change lp.ampliation J 2 (scalarBilateralShift.symm : CircleL2 →L[ℂ] CircleL2)
        (lp.ampliation J 2 (scalarBilateralShift : CircleL2 →L[ℂ] CircleL2) f) j = f j
      rw [lp.ampliation_apply_apply, lp.ampliation_apply_apply]
      exact ContinuousLinearEquiv.symm_apply_apply scalarBilateralShift (f j))
    (fun f ↦ by
      ext1; ext1 j
      change lp.ampliation J 2 (scalarBilateralShift : CircleL2 →L[ℂ] CircleL2)
        (lp.ampliation J 2 (scalarBilateralShift.symm : CircleL2 →L[ℂ] CircleL2) f) j = f j
      rw [lp.ampliation_apply_apply, lp.ampliation_apply_apply]
      exact ContinuousLinearEquiv.apply_symm_apply scalarBilateralShift (f j))

@[simp]
theorem vecBilateralShift_apply {J : Type*} (g : VecL2Space J) (j : J) :
    vecBilateralShift J g j = scalarBilateralShift (g j) := by
  change lp.ampliation J 2 (scalarBilateralShift : CircleL2 →L[ℂ] CircleL2) g j = _
  exact lp.ampliation_apply_apply _ g j

@[simp]
theorem vecBilateralShift_symm_apply {J : Type*} (g : VecL2Space J) (j : J) :
    (vecBilateralShift J).symm g j = scalarBilateralShift.symm (g j) := by
  change lp.ampliation J 2 (scalarBilateralShift.symm : CircleL2 →L[ℂ] CircleL2) g j = _
  exact lp.ampliation_apply_apply _ g j

theorem coe_vecBilateralShift (J : Type*) :
    (vecBilateralShift J : VecL2Space J →L[ℂ] VecL2Space J) =
      lp.ampliation J 2 (scalarBilateralShift : CircleL2 →L[ℂ] CircleL2) := by rfl

theorem coe_vecBilateralShift_symm (J : Type*) :
    ((vecBilateralShift J).symm : VecL2Space J →L[ℂ] VecL2Space J) =
      lp.ampliation J 2 (scalarBilateralShift.symm : CircleL2 →L[ℂ] CircleL2) := by rfl

/-- The standard basis vector $e_j \in \ell^2(J) \subset L^2(\mathbb{T}, \ell^2(J))$. -/
noncomputable def vecL2StdBasis {J : Type*} [DecidableEq J] (j : J) : VecL2Space J :=
  lp.single 2 j (fourierBasis (T := 1) 0)

theorem vecL2StdBasis_def {J : Type*} [DecidableEq J] (j : J) :
    vecL2StdBasis j = lp.single 2 j (fourierBasis (T := 1) 0) := by rfl

/-- A closed subspace $E \subset L^2(\mathbb{T}, \ell^2(J))$ is doubly invariant for $U$ if both
$E$ and $E^\perp$ are $U$-invariant. -/
def IsVecBilateralDoublyInvariant {J : Type*} (E : Submodule ℂ (VecL2Space J)) : Prop :=
  IsClosed (E : Set (VecL2Space J)) ∧
    (∀ x ∈ E, vecBilateralShift J x ∈ E) ∧
    (∀ x ∈ Eᗮ, vecBilateralShift J x ∈ Eᗮ)

theorem isVecBilateralDoublyInvariant_def {J : Type*} (E : Submodule ℂ (VecL2Space J)) :
    IsVecBilateralDoublyInvariant E =
      (IsClosed (E : Set (VecL2Space J)) ∧
        (∀ x ∈ E, vecBilateralShift J x ∈ E) ∧
        (∀ x ∈ Eᗮ, vecBilateralShift J x ∈ Eᗮ)) := by rfl

@[simp]
theorem isVecBilateralDoublyInvariant_iff {J : Type*} {E : Submodule ℂ (VecL2Space J)} :
    IsVecBilateralDoublyInvariant E ↔
      IsClosed (E : Set (VecL2Space J)) ∧
        (∀ x ∈ E, vecBilateralShift J x ∈ E) ∧
        (∀ x ∈ Eᗮ, vecBilateralShift J x ∈ Eᗮ) := by rfl

/-! ### Section 2: Finite-Multiplicity Hardy/Lebesgue Spaces, Toeplitz Operators & Model Spaces -/

/-- The finite-multiplicity vector Hardy space
$(H^2)^m = H^2(\mathbb{T}, \ell^2(\mathrm{Fin}\, m))$. -/
abbrev FinHardySpace (m : ℕ) : Type :=
  VecHardySpace (Fin m)

/-- The finite-multiplicity vector Lebesgue space
$(L^2)^m = L^2(\mathbb{T}, \ell^2(\mathrm{Fin}\, m))$. -/
abbrev FinL2Space (m : ℕ) : Type :=
  VecL2Space (Fin m)

/-- An $m \times k$ matrix of analytic multipliers $(H^\infty)^{m \times k}$. -/
abbrev HInftyMatrix (m k : ℕ) : Type :=
  Matrix (Fin m) (Fin k) TauCeti.hardyMultiplierAlgebra

/-- An $m \times k$ matrix of bounded measurable symbols $(L^\infty)^{m \times k}$. -/
abbrev LInftyMatrix (m k : ℕ) : Type :=
  Matrix (Fin m) (Fin k) CircleLInfty

/-- An $m \times k$ matrix of square-integrable symbols $(L^2)^{m \times k}$. -/
abbrev L2Matrix (m k : ℕ) : Type :=
  Matrix (Fin m) (Fin k) CircleL2

/-- An $m \times k$ matrix of Hardy functions $(H^2)^{m \times k}$. -/
abbrev H2Matrix (m k : ℕ) : Type :=
  Matrix (Fin m) (Fin k) TauCeti.HardySpace

/-- Mapping a boundary analytic multiplier $a \in H^\infty(\mathbb{T})$ to its bounded holomorphic
extension in $H^\infty(\mathbb{D}) = \mathrm{HInftyBanachAlg}(B(0, 1))$. -/
noncomputable def hardyMultiplierToHInftyFun (a : TauCeti.hardyMultiplierAlgebra) :
    Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  Complex.toHInftyBanachAlg
    (PaperLib.HardySpace.isBoundedHolomorphicOn_diskFunction_toeplitz a.2)

@[simp]
theorem coe_hardyMultiplierToHInftyFun_apply (a : TauCeti.hardyMultiplierAlgebra)
    (z : Metric.ball (0 : ℂ) 1) :
    (hardyMultiplierToHInftyFun a).1 z =
      (TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0)).diskFunction z.1 :=
  Complex.coe_toHInftyBanachAlg_apply _ z

/-- Mapping a disk function $f \in H^\infty(\mathbb{D})$ to its unique boundary analytic multiplier
in `TauCeti.hardyMultiplierAlgebra`. -/
noncomputable def hInftyToHardyMultiplierFun
    (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    TauCeti.hardyMultiplierAlgebra :=
  Classical.choose
    (PaperLib.HardySpace.existsUnique_hardyMultiplierAlgebra_toeplitz_eq_analyticToeplitz
      (Complex.isBoundedHolomorphicOn_bcfZeroExtend f)).exists

theorem toeplitz_hInftyToHardyMultiplierFun
    (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    TauCeti.toeplitz (hInftyToHardyMultiplierFun f).1 =
      PaperLib.HardySpace.analyticToeplitz (Complex.bcfZeroExtend f.1)
        (Complex.isBoundedHolomorphicOn_bcfZeroExtend f) :=
  Classical.choose_spec
    (PaperLib.HardySpace.existsUnique_hardyMultiplierAlgebra_toeplitz_eq_analyticToeplitz
      (Complex.isBoundedHolomorphicOn_bcfZeroExtend f)).exists

@[simp]
theorem diskFunction_toeplitz_hInftyToHardyMultiplierFun
    (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (z : Metric.ball (0 : ℂ) 1) :
    (TauCeti.toeplitz (hInftyToHardyMultiplierFun f).1 (TauCeti.hardyBasis 0)).diskFunction z.1 =
      f.1 z := by
  have h1 := congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦
    (T (TauCeti.hardyBasis 0)).diskFunction z.1) (toeplitz_hInftyToHardyMultiplierFun f)
  rw [h1, PaperLib.HardySpace.diskFunction_analyticToeplitz _ _ z.2,
    Complex.bcfZeroExtend_of_mem f.1 z.2]
  have h0 : (TauCeti.hardyBasis 0).diskFunction z.1 = 1 := by simp
  rw [h0, mul_one]

/-- The canonical $\mathbb{C}$-algebra isomorphism between `TauCeti.hardyMultiplierAlgebra` and
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
noncomputable def hardyMultiplierToHInfty :
    TauCeti.hardyMultiplierAlgebra ≃ₐ[ℂ] Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) where
  toFun := hardyMultiplierToHInftyFun
  invFun := hInftyToHardyMultiplierFun
  left_inv a := by
    apply Subtype.ext
    apply TauCeti.eq_of_eqOn_diskFunction_toeplitz
      (hInftyToHardyMultiplierFun (hardyMultiplierToHInftyFun a)).2 a.2
    intro z hz
    simpa using diskFunction_toeplitz_hInftyToHardyMultiplierFun
      (hardyMultiplierToHInftyFun a) ⟨z, hz⟩
  right_inv f := by
    apply Subtype.ext; ext z
    simp
  map_mul' a b := by
    apply Subtype.ext; ext z
    change (hardyMultiplierToHInftyFun (a * b)).1 z =
      (hardyMultiplierToHInftyFun a).1 z * (hardyMultiplierToHInftyFun b).1 z
    rw [coe_hardyMultiplierToHInftyFun_apply, coe_hardyMultiplierToHInftyFun_apply,
      coe_hardyMultiplierToHInftyFun_apply]
    have hmul : TauCeti.toeplitz (a * b).1 (TauCeti.hardyBasis 0) =
        TauCeti.toeplitz a.1 (TauCeti.toeplitz b.1 (TauCeti.hardyBasis 0)) := by
      have h1 : TauCeti.hardyMultiplierHom (a * b) =
          TauCeti.hardyMultiplierHom a * TauCeti.hardyMultiplierHom b :=
        map_mul TauCeti.hardyMultiplierHom a b
      rw [TauCeti.hardyMultiplierHom_apply, TauCeti.hardyMultiplierHom_apply,
        TauCeti.hardyMultiplierHom_apply] at h1
      exact DFunLike.congr_fun h1 (TauCeti.hardyBasis 0)
    have hz : ‖z.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using z.2
    rw [hmul, TauCeti.diskFunction_toeplitz_apply a.2 _ hz]
  map_add' a b := by
    apply Subtype.ext; ext z
    change (hardyMultiplierToHInftyFun (a + b)).1 z =
      (hardyMultiplierToHInftyFun a).1 z + (hardyMultiplierToHInftyFun b).1 z
    have hz : ‖z.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using z.2
    rw [coe_hardyMultiplierToHInftyFun_apply, coe_hardyMultiplierToHInftyFun_apply,
      coe_hardyMultiplierToHInftyFun_apply, Subalgebra.coe_add, map_add,
      add_apply, TauCeti.HardySpace.diskFunction_add _ _ hz]
  commutes' c := by
    apply Subtype.ext; ext z
    change (hardyMultiplierToHInftyFun (algebraMap ℂ TauCeti.hardyMultiplierAlgebra c)).1 z = c
    rw [coe_hardyMultiplierToHInftyFun_apply]
    change (TauCeti.toeplitz (algebraMap ℂ CircleLInfty c) (TauCeti.hardyBasis 0)).diskFunction
      z.1 = c
    rw [TauCeti.toeplitz_algebraMap]
    change (c • TauCeti.hardyBasis 0).diskFunction z.1 = c
    rw [TauCeti.HardySpace.diskFunction_smul]
    have h0 : (TauCeti.hardyBasis 0).diskFunction z.1 = 1 := by simp
    rw [h0, mul_one]

/-- Pointwise evaluation of a boundary analytic multiplier $a \in H^\infty(\mathbb{T})$ on the
complex plane (via its Poisson/Taylor extension in $\mathbb{D}$). -/
noncomputable def evalHInftyDisk (a : TauCeti.hardyMultiplierAlgebra) (z : ℂ) : ℂ :=
  (TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0)).diskFunction z

theorem evalHInftyDisk_def (a : TauCeti.hardyMultiplierAlgebra) (z : ℂ) :
    evalHInftyDisk a z = (TauCeti.toeplitz a.1 (TauCeti.hardyBasis 0)).diskFunction z := by rfl

@[simp]
theorem evalHInftyDisk_mem_ball (a : TauCeti.hardyMultiplierAlgebra)
    (z : Metric.ball (0 : ℂ) 1) :
    evalHInftyDisk a z.1 = (hardyMultiplierToHInfty a).1 z := by rfl

/-- Pointwise evaluation $F(z) \in \mathbb{C}^{m \times k}$ of an analytic multiplier matrix
$F \in (H^\infty)^{m \times k}$ at $z \in \mathbb{C}$. -/
noncomputable def evalHInftyMatrixDisk {m k : ℕ} (F : HInftyMatrix m k) (z : ℂ) :
    Matrix (Fin m) (Fin k) ℂ :=
  Matrix.of fun i j ↦ evalHInftyDisk (F i j) z

@[simp]
theorem evalHInftyMatrixDisk_apply {m k : ℕ} (F : HInftyMatrix m k) (z : ℂ)
    (i : Fin m) (j : Fin k) :
    evalHInftyMatrixDisk F z i j = evalHInftyDisk (F i j) z := by rfl

/-- The maximal ideal space $\mathcal{M}(H^\infty)$ of $H^\infty(\mathbb{D})$. -/
abbrev HInftyCharacterSpace : Type :=
  WeakDual.characterSpace ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))

/-- Gelfand evaluation of $a \in H^\infty(\mathbb{T})$ at a character
$x \in \mathcal{M}(H^\infty)$. -/
noncomputable def evalHInftyChar (a : TauCeti.hardyMultiplierAlgebra)
    (x : HInftyCharacterSpace) : ℂ :=
  x (hardyMultiplierToHInfty a)

theorem evalHInftyChar_def (a : TauCeti.hardyMultiplierAlgebra)
    (x : HInftyCharacterSpace) :
    evalHInftyChar a x = x (hardyMultiplierToHInfty a) := by rfl

@[simp]
theorem evalHInftyChar_evalCharacter (a : TauCeti.hardyMultiplierAlgebra)
    (z : Metric.ball (0 : ℂ) 1) :
    evalHInftyChar a (Complex.evalCharacter z) = evalHInftyDisk a z.1 := by rfl

/-- Gelfand evaluation $F(x) \in \mathbb{C}^{m \times k}$ of $F \in (H^\infty)^{m \times k}$ at
$x \in \mathcal{M}(H^\infty)$. -/
noncomputable def evalHInftyMatrixChar {m k : ℕ} (F : HInftyMatrix m k)
    (x : HInftyCharacterSpace) : Matrix (Fin m) (Fin k) ℂ :=
  Matrix.of fun i j ↦ evalHInftyChar (F i j) x

@[simp]
theorem evalHInftyMatrixChar_apply {m k : ℕ} (F : HInftyMatrix m k)
    (x : HInftyCharacterSpace) (i : Fin m) (j : Fin k) :
    evalHInftyMatrixChar F x i j = evalHInftyChar (F i j) x := by rfl

@[simp]
theorem evalHInftyMatrixChar_evalCharacter {m k : ℕ} (F : HInftyMatrix m k)
    (z : Metric.ball (0 : ℂ) 1) :
    evalHInftyMatrixChar F (Complex.evalCharacter z) = evalHInftyMatrixDisk F z.1 := by
  ext i j
  rfl

/-- The bounded matrix Toeplitz operator $T_G : (H^2)^k \toL[\mathbb{C}] (H^2)^m$ with symbol
$G \in (L^\infty)^{m \times k}$. -/
noncomputable def lInftyMatrixToeplitz {m k : ℕ} (G : LInftyMatrix m k) :
    FinHardySpace k →L[ℂ] FinHardySpace m :=
  ∑ i : Fin m, ∑ j : Fin k,
    (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i).comp
      ((TauCeti.toeplitz (G i j)).comp
        (lp.evalCLM ℂ (fun _ : Fin k ↦ TauCeti.HardySpace) 2 j))

@[simp]
theorem lInftyMatrixToeplitz_apply {m k : ℕ} (G : LInftyMatrix m k)
    (h : FinHardySpace k) (i : Fin m) :
    lInftyMatrixToeplitz G h i = ∑ j : Fin k, TauCeti.toeplitz (G i j) (h j) := by
  change (lp.evalCLM ℂ (fun _ : Fin m ↦ TauCeti.HardySpace) 2 i) (lInftyMatrixToeplitz G h) = _
  simp only [lInftyMatrixToeplitz, sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact lp.single_apply_self (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i _
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact lp.single_apply_ne (E := fun _ : Fin m ↦ TauCeti.HardySpace) 2 i' _ hi'.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Embedding an analytic multiplier matrix $F \in (H^\infty)^{m \times k}$ into
$(L^\infty)^{m \times k}$. -/
def hInftyMatrixToLInfty {m k : ℕ} (F : HInftyMatrix m k) : LInftyMatrix m k :=
  Matrix.of fun i j ↦ (F i j).1

@[simp]
theorem hInftyMatrixToLInfty_apply {m k : ℕ} (F : HInftyMatrix m k) (i : Fin m) (j : Fin k) :
    hInftyMatrixToLInfty F i j = (F i j).1 := by rfl

/-- The bounded analytic matrix Toeplitz operator $T_F : (H^2)^k \toL[\mathbb{C}] (H^2)^m$ for
$F \in (H^\infty)^{m \times k}$. -/
noncomputable def matrixToeplitz {m k : ℕ} (F : HInftyMatrix m k) :
    FinHardySpace k →L[ℂ] FinHardySpace m :=
  lInftyMatrixToeplitz (hInftyMatrixToLInfty F)

theorem matrixToeplitz_def {m k : ℕ} (F : HInftyMatrix m k) :
    matrixToeplitz F = lInftyMatrixToeplitz (hInftyMatrixToLInfty F) := by rfl

@[simp]
theorem matrixToeplitz_apply {m k : ℕ} (F : HInftyMatrix m k)
    (h : FinHardySpace k) (i : Fin m) :
    matrixToeplitz F h i = ∑ j : Fin k, TauCeti.toeplitz (F i j).1 (h j) :=
  lInftyMatrixToeplitz_apply (hInftyMatrixToLInfty F) h i

/-- The adjoint Toeplitz operator $T_{F^*} = (T_F)^* : (H^2)^m \toL[\mathbb{C}] (H^2)^k$ for
$F \in (H^\infty)^{m \times k}$. -/
noncomputable def matrixToeplitzStar {m k : ℕ} (F : HInftyMatrix m k) :
    FinHardySpace m →L[ℂ] FinHardySpace k :=
  (matrixToeplitz F).adjoint

theorem matrixToeplitzStar_def {m k : ℕ} (F : HInftyMatrix m k) :
    matrixToeplitzStar F = (matrixToeplitz F).adjoint := by rfl

/-- The unilateral shift $S$ of finite multiplicity $m$ on $(H^2)^m$. -/
noncomputable abbrev finHardyShift (m : ℕ) : FinHardySpace m →L[ℂ] FinHardySpace m :=
  vecUnilateralShift (Fin m)

/-- Pointwise evaluation on $\mathbb{T}$ of a matrix $G \in (L^\infty)^{m \times k}$. -/
noncomputable def evalLInftyMatrixCircle {m k : ℕ} (G : LInftyMatrix m k) (t : UnitAddCircle) :
    Matrix (Fin m) (Fin k) ℂ :=
  Matrix.of fun i j ↦ (G i j : UnitAddCircle → ℂ) t

@[simp]
theorem evalLInftyMatrixCircle_apply {m k : ℕ} (G : LInftyMatrix m k) (t : UnitAddCircle)
    (i : Fin m) (j : Fin k) :
    evalLInftyMatrixCircle G t i j = (G i j : UnitAddCircle → ℂ) t := by rfl

/-- Pointwise boundary evaluation on $\mathbb{T}$ of an analytic matrix
$F \in (H^\infty)^{m \times k}$. -/
noncomputable def evalHInftyMatrixCircle {m k : ℕ} (F : HInftyMatrix m k) (t : UnitAddCircle) :
    Matrix (Fin m) (Fin k) ℂ :=
  evalLInftyMatrixCircle (hInftyMatrixToLInfty F) t

@[simp]
theorem evalHInftyMatrixCircle_apply {m k : ℕ} (F : HInftyMatrix m k) (t : UnitAddCircle)
    (i : Fin m) (j : Fin k) :
    evalHInftyMatrixCircle F t i j = ((F i j).1 : UnitAddCircle → ℂ) t := by rfl

/-- A matrix $\Theta \in (H^\infty)^{m \times m}$ is **rigid** if its boundary values $\Theta(t)$
are partial isometries on $\mathbb{C}^m$ with a common initial space for almost every
$t \in \mathbb{T}$ (equivalently, $\Theta(t)^* \Theta(t) = P$ a.e. for a fixed orthogonal
projection matrix $P \in \mathbb{C}^{m \times m}$). -/
def IsRigidMatrix {m : ℕ} (Θ : HInftyMatrix m m) : Prop :=
  ∃ P : Matrix (Fin m) (Fin m) ℂ,
    P * P = P ∧ Pᴴ = P ∧
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (evalHInftyMatrixCircle Θ t)ᴴ * evalHInftyMatrixCircle Θ t = P

theorem isRigidMatrix_def {m : ℕ} (Θ : HInftyMatrix m m) :
    IsRigidMatrix Θ =
      (∃ P : Matrix (Fin m) (Fin m) ℂ,
        P * P = P ∧ Pᴴ = P ∧
          ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            (evalHInftyMatrixCircle Θ t)ᴴ * evalHInftyMatrixCircle Θ t = P) := by rfl

@[simp]
theorem isRigidMatrix_iff {m : ℕ} {Θ : HInftyMatrix m m} :
    IsRigidMatrix Θ ↔
      ∃ P : Matrix (Fin m) (Fin m) ℂ,
        P * P = P ∧ Pᴴ = P ∧
          ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            (evalHInftyMatrixCircle Θ t)ᴴ * evalHInftyMatrixCircle Θ t = P := by rfl

/-- A matrix $\Theta \in (H^\infty)^{m \times m}$ is **inner** if its boundary values $\Theta(t)$
are isometries (hence unitary) on $\mathbb{C}^m$ for almost every $t \in \mathbb{T}$. -/
def IsInnerMatrix {m : ℕ} (Θ : HInftyMatrix m m) : Prop :=
  ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
    (evalHInftyMatrixCircle Θ t)ᴴ * evalHInftyMatrixCircle Θ t = 1

theorem isInnerMatrix_def {m : ℕ} (Θ : HInftyMatrix m m) :
    IsInnerMatrix Θ =
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (evalHInftyMatrixCircle Θ t)ᴴ * evalHInftyMatrixCircle Θ t = 1) := by rfl

@[simp]
theorem isInnerMatrix_iff {m : ℕ} {Θ : HInftyMatrix m m} :
    IsInnerMatrix Θ ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (evalHInftyMatrixCircle Θ t)ᴴ * evalHInftyMatrixCircle Θ t = 1 := by rfl

theorem IsInnerMatrix.isRigidMatrix {m : ℕ} {Θ : HInftyMatrix m m} (hΘ : IsInnerMatrix Θ) :
    IsRigidMatrix Θ :=
  ⟨1, mul_one 1, Matrix.conjTranspose_one, hΘ⟩

/-- The vector-valued model space $K_\Theta := (H^2)^m \ominus T_\Theta (H^2)^m$. -/
noncomputable def vecModelSpace {m : ℕ} (Θ : HInftyMatrix m m) :
    Submodule ℂ (FinHardySpace m) :=
  (LinearMap.range (matrixToeplitz Θ).toLinearMap)ᗮ

theorem vecModelSpace_def {m : ℕ} (Θ : HInftyMatrix m m) :
    vecModelSpace Θ = (LinearMap.range (matrixToeplitz Θ).toLinearMap)ᗮ := by rfl

instance instIsClosedVecModelSpace {m : ℕ} (Θ : HInftyMatrix m m) :
    IsClosed (vecModelSpace Θ : Set (FinHardySpace m)) :=
  Submodule.isClosed_orthogonal _

instance instCompleteSpaceVecModelSpace {m : ℕ} (Θ : HInftyMatrix m m) :
    CompleteSpace (vecModelSpace Θ) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

/-- The vector-valued model operator
$S_\Theta := P_{K_\Theta} S|_{K_\Theta} : K_\Theta \toL[\mathbb{C}] K_\Theta$. -/
noncomputable def vecCompressedShift {m : ℕ} (Θ : HInftyMatrix m m) :
    vecModelSpace Θ →L[ℂ] vecModelSpace Θ :=
  compressedVecShift (vecModelSpace Θ)

theorem vecCompressedShift_def {m : ℕ} (Θ : HInftyMatrix m m) :
    vecCompressedShift Θ = compressedVecShift (vecModelSpace Θ) := by rfl

@[simp]
theorem coe_vecCompressedShift_apply {m : ℕ} (Θ : HInftyMatrix m m) (x : vecModelSpace Θ) :
    (vecCompressedShift Θ x : FinHardySpace m) =
      (vecModelSpace Θ).starProjection (finHardyShift m (x : FinHardySpace m)) := by rfl

/-- The bounded matrix multiplication operator $M_G : (L^2)^k \toL[\mathbb{C}] (L^2)^m$ with symbol
$G \in (L^\infty)^{m \times k}$. -/
noncomputable def matrixMulOp {m k : ℕ} (G : LInftyMatrix m k) :
    FinL2Space k →L[ℂ] FinL2Space m :=
  ∑ i : Fin m, ∑ j : Fin k,
    (lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ CircleL2) 2 i).comp
      ((MeasureTheory.Lp.multiplicationOperator (G i j)).comp
        (lp.evalCLM ℂ (fun _ : Fin k ↦ CircleL2) 2 j))

@[simp]
theorem matrixMulOp_apply {m k : ℕ} (G : LInftyMatrix m k)
    (h : FinL2Space k) (i : Fin m) :
    matrixMulOp G h i = ∑ j : Fin k, MeasureTheory.Lp.multiplicationOperator (G i j) (h j) := by
  change (lp.evalCLM ℂ (fun _ : Fin m ↦ CircleL2) 2 i) (matrixMulOp G h) = _
  simp only [matrixMulOp, sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact lp.single_apply_self (E := fun _ : Fin m ↦ CircleL2) 2 i _
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact lp.single_apply_ne (E := fun _ : Fin m ↦ CircleL2) 2 i' _ hi'.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The adjoint multiplication operator $M_{G^*} = (M_G)^* : (L^2)^m \toL[\mathbb{C}] (L^2)^k$. -/
noncomputable def matrixMulOpStar {m k : ℕ} (G : LInftyMatrix m k) :
    FinL2Space m →L[ℂ] FinL2Space k :=
  (matrixMulOp G).adjoint

theorem matrixMulOpStar_def {m k : ℕ} (G : LInftyMatrix m k) :
    matrixMulOpStar G = (matrixMulOp G).adjoint := by rfl

/-- The bilateral shift $U$ of finite multiplicity $m$ on $(L^2)^m$. -/
noncomputable abbrev finBilateralShift (m : ℕ) : FinL2Space m ≃L[ℂ] FinL2Space m :=
  vecBilateralShift (Fin m)

/-- A closed subspace $\mathfrak{M} \subset (L^2)^m$ is doubly invariant if both $\mathfrak{M}$
and $\mathfrak{M}^\perp$ are invariant under `finBilateralShift m`. -/
abbrev IsFinDoublyInvariant {m : ℕ} (M : Submodule ℂ (FinL2Space m)) : Prop :=
  IsVecBilateralDoublyInvariant M

/-! ### Section 3: Unilateral and Bilateral Frame Numbers & Range Functions -/

/-- The operator $T : H \toL[\mathbb{C}] H$ admits a frame of $k$ unilateral orbits
$\{T^n f_j : n \in \mathbb{N}, j \in \mathrm{Fin}\, k\}$. -/
def HasUnilateralOrbitFrameOfCard {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (k : ℕ) : Prop :=
  ∃ (f : Fin k → H) (A B : ℝ), InnerProductSpace.IsHilbertFrame ℂ (unilateralOrbit T f) A B

theorem hasUnilateralOrbitFrameOfCard_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (k : ℕ) :
    HasUnilateralOrbitFrameOfCard T k =
      (∃ (f : Fin k → H) (A B : ℝ),
        InnerProductSpace.IsHilbertFrame ℂ (unilateralOrbit T f) A B) := by rfl

@[simp]
theorem hasUnilateralOrbitFrameOfCard_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {k : ℕ} :
    HasUnilateralOrbitFrameOfCard T k ↔
      ∃ (f : Fin k → H) (A B : ℝ),
        InnerProductSpace.IsHilbertFrame ℂ (unilateralOrbit T f) A B := by rfl

/-- The operator $T : H \toL[\mathbb{C}] H$ admits a frame formed by a countable collection of
unilateral orbits. -/
def HasCountableUnilateralOrbitFrame {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Prop :=
  ∃ (f : ℕ → H) (A B : ℝ), InnerProductSpace.IsHilbertFrame ℂ (unilateralOrbit T f) A B

theorem hasCountableUnilateralOrbitFrame_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) :
    HasCountableUnilateralOrbitFrame T =
      (∃ (f : ℕ → H) (A B : ℝ),
        InnerProductSpace.IsHilbertFrame ℂ (unilateralOrbit T f) A B) := by rfl

@[simp]
theorem hasCountableUnilateralOrbitFrame_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} :
    HasCountableUnilateralOrbitFrame T ↔
      ∃ (f : ℕ → H) (A B : ℝ),
        InnerProductSpace.IsHilbertFrame ℂ (unilateralOrbit T f) A B := by rfl

/-- The finite unilateral frame number $\vartheta_+(T) \in \mathbb{N}$, defined as the minimum
$k \in \mathbb{N}$ such that $T$ admits a frame of $k$ unilateral orbits. -/
noncomputable def unilateralFrameNumberNat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : ℕ :=
  sInf {k : ℕ | HasUnilateralOrbitFrameOfCard T k}

theorem unilateralFrameNumberNat_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) :
    unilateralFrameNumberNat T = sInf {k : ℕ | HasUnilateralOrbitFrameOfCard T k} := by rfl

/-- The full unilateral frame number $\vartheta_+(T) \in \mathrm{Option}\, \mathbb{N}_\infty$,
taking `some (k : ℕ∞)` when $k$ is the minimum finite number of orbits forming a frame, `some ⊤`
when a countably infinite orbit frame exists but no finite one does, and `none` when $T$ has no
unilateral frame number (Section 2.2 Definition in `arXiv:2203.01301v1`). -/
noncomputable def unilateralFrameNumber {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : Option ℕ∞ :=
  by
    classical
    exact if hfin : ∃ k : ℕ, HasUnilateralOrbitFrameOfCard T k then
      some (unilateralFrameNumberNat T : ℕ∞)
    else if HasCountableUnilateralOrbitFrame T then
      some ⊤
    else
      none

theorem unilateralFrameNumber_eq_some_nat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (hfin : ∃ k : ℕ, HasUnilateralOrbitFrameOfCard T k) :
    unilateralFrameNumber T = some (unilateralFrameNumberNat T : ℕ∞) := by
  simp only [unilateralFrameNumber, hfin, ↓reduceDIte]

theorem unilateralFrameNumber_eq_some_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
    (hfin : ¬ ∃ k : ℕ, HasUnilateralOrbitFrameOfCard T k)
    (hcnt : HasCountableUnilateralOrbitFrame T) :
    unilateralFrameNumber T = some ⊤ := by
  simp only [unilateralFrameNumber, hfin, ↓reduceDIte, hcnt, ↓reduceIte]

theorem unilateralFrameNumber_eq_none {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
    (hfin : ¬ ∃ k : ℕ, HasUnilateralOrbitFrameOfCard T k)
    (hcnt : ¬ HasCountableUnilateralOrbitFrame T) :
    unilateralFrameNumber T = none := by
  simp only [unilateralFrameNumber, hfin, ↓reduceDIte, hcnt, ↓reduceIte]

/-- The invertible operator $T : H \simeqL[\mathbb{C}] H$ admits a frame of $k$ bilateral orbits
$\{T^n f_j : n \in \mathbb{Z}, j \in \mathrm{Fin}\, k\}$. -/
def HasBilateralOrbitFrameOfCard {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H ≃L[ℂ] H) (k : ℕ) : Prop :=
  ∃ (f : Fin k → H) (A B : ℝ), InnerProductSpace.IsHilbertFrame ℂ (bilateralOrbit T f) A B

theorem hasBilateralOrbitFrameOfCard_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H ≃L[ℂ] H) (k : ℕ) :
    HasBilateralOrbitFrameOfCard T k =
      (∃ (f : Fin k → H) (A B : ℝ),
        InnerProductSpace.IsHilbertFrame ℂ (bilateralOrbit T f) A B) := by rfl

@[simp]
theorem hasBilateralOrbitFrameOfCard_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H ≃L[ℂ] H} {k : ℕ} :
    HasBilateralOrbitFrameOfCard T k ↔
      ∃ (f : Fin k → H) (A B : ℝ),
        InnerProductSpace.IsHilbertFrame ℂ (bilateralOrbit T f) A B := by rfl

/-- The invertible operator $T : H \simeqL[\mathbb{C}] H$ admits a frame formed by a countable
collection of bilateral orbits. -/
def HasCountableBilateralOrbitFrame {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H ≃L[ℂ] H) : Prop :=
  ∃ (f : ℕ → H) (A B : ℝ), InnerProductSpace.IsHilbertFrame ℂ (bilateralOrbit T f) A B

theorem hasCountableBilateralOrbitFrame_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H ≃L[ℂ] H) :
    HasCountableBilateralOrbitFrame T =
      (∃ (f : ℕ → H) (A B : ℝ),
        InnerProductSpace.IsHilbertFrame ℂ (bilateralOrbit T f) A B) := by rfl

@[simp]
theorem hasCountableBilateralOrbitFrame_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H ≃L[ℂ] H} :
    HasCountableBilateralOrbitFrame T ↔
      ∃ (f : ℕ → H) (A B : ℝ),
        InnerProductSpace.IsHilbertFrame ℂ (bilateralOrbit T f) A B := by rfl

/-- The finite bilateral frame number $\vartheta_-(T) \in \mathbb{N}$, defined as the minimum
$k \in \mathbb{N}$ such that $T$ admits a frame of $k$ bilateral orbits. -/
noncomputable def bilateralFrameNumberNat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H ≃L[ℂ] H) : ℕ :=
  sInf {k : ℕ | HasBilateralOrbitFrameOfCard T k}

theorem bilateralFrameNumberNat_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H ≃L[ℂ] H) :
    bilateralFrameNumberNat T = sInf {k : ℕ | HasBilateralOrbitFrameOfCard T k} := by rfl

/-- The full bilateral frame number $\vartheta_-(T) \in \mathrm{Option}\, \mathbb{N}_\infty$. -/
noncomputable def bilateralFrameNumber {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H ≃L[ℂ] H) : Option ℕ∞ :=
  by
    classical
    exact if hfin : ∃ k : ℕ, HasBilateralOrbitFrameOfCard T k then
      some (bilateralFrameNumberNat T : ℕ∞)
    else if HasCountableBilateralOrbitFrame T then
      some ⊤
    else
      none

theorem bilateralFrameNumber_eq_some_nat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H ≃L[ℂ] H} (hfin : ∃ k : ℕ, HasBilateralOrbitFrameOfCard T k) :
    bilateralFrameNumber T = some (bilateralFrameNumberNat T : ℕ∞) := by
  simp only [bilateralFrameNumber, hfin, ↓reduceDIte]

theorem bilateralFrameNumber_eq_some_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H ≃L[ℂ] H}
    (hfin : ¬ ∃ k : ℕ, HasBilateralOrbitFrameOfCard T k)
    (hcnt : HasCountableBilateralOrbitFrame T) :
    bilateralFrameNumber T = some ⊤ := by
  simp only [bilateralFrameNumber, hfin, ↓reduceDIte, hcnt, ↓reduceIte]

theorem bilateralFrameNumber_eq_none {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H ≃L[ℂ] H}
    (hfin : ¬ ∃ k : ℕ, HasBilateralOrbitFrameOfCard T k)
    (hcnt : ¬ HasCountableBilateralOrbitFrame T) :
    bilateralFrameNumber T = none := by
  simp only [bilateralFrameNumber, hfin, ↓reduceDIte, hcnt, ↓reduceIte]

/-- The kernel dimension $\dim \ker A$ of an $m \times m$ complex matrix $A$ acting on
$\mathbb{C}^m$. -/
noncomputable def matrixKerDim {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A))

theorem matrixKerDim_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    matrixKerDim A = Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) := by rfl

/-- **Conjecture 2.13 (`unifn`)** for a specific rigid matrix $\Theta \in (H^\infty)^{m \times m}$:
$$\vartheta_+(S_\Theta) = \sup_{x \in \mathcal{M}(H^\infty)} \dim \ker \Theta(x).$$ -/
def UnilateralFrameNumberConjectureFor {m : ℕ} (Θ : HInftyMatrix m m) : Prop :=
  unilateralFrameNumberNat (vecCompressedShift Θ) =
    sSup (Set.range fun x : HInftyCharacterSpace ↦ matrixKerDim (evalHInftyMatrixChar Θ x))

theorem unilateralFrameNumberConjectureFor_def {m : ℕ} (Θ : HInftyMatrix m m) :
    UnilateralFrameNumberConjectureFor Θ =
      (unilateralFrameNumberNat (vecCompressedShift Θ) =
        sSup (Set.range fun x : HInftyCharacterSpace ↦
          matrixKerDim (evalHInftyMatrixChar Θ x))) := by rfl

/-- **Conjecture 2.13 (`unifn`, The unilateral frame number)**: for every $m \ge 1$ and every
rigid matrix $\Theta \in (H^\infty)^{m \times m}$ with $K_\Theta \ne 0$,
$\vartheta_+(S_\Theta) = \sup_{x \in \mathcal{M}(H^\infty)} \dim \ker \Theta(x)$. -/
def UnilateralFrameNumberConjecture : Prop :=
  ∀ (m : ℕ) (Θ : HInftyMatrix m m),
    IsRigidMatrix Θ → vecModelSpace Θ ≠ ⊥ → UnilateralFrameNumberConjectureFor Θ

theorem unilateralFrameNumberConjecture_def :
    UnilateralFrameNumberConjecture =
      (∀ (m : ℕ) (Θ : HInftyMatrix m m),
        IsRigidMatrix Θ → vecModelSpace Θ ≠ ⊥ → UnilateralFrameNumberConjectureFor Θ) := by rfl

/-- A **measurable range function** (Section 3 Definition in `arXiv:2203.01301v1`) is a map
$\mathcal{J} : \mathbb{T} \to \{\text{closed subspaces of }\mathcal{H}\}$ such that
$z \mapsto \langle P_{\mathcal{J}(z)} a, b \rangle_{\mathbb{C}}$ is measurable for all
$a, b \in \mathcal{H}$. -/
def IsMeasurableRangeFunction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : UnitAddCircle → Submodule ℂ H) : Prop :=
  (∀ t : UnitAddCircle, IsClosed (J t : Set H)) ∧
    ∀ a b : H, Measurable fun t : UnitAddCircle ↦ ⟪(J t).topologicalClosure.starProjection a, b⟫_ℂ

theorem isMeasurableRangeFunction_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : UnitAddCircle → Submodule ℂ H) :
    IsMeasurableRangeFunction J =
      ((∀ t : UnitAddCircle, IsClosed (J t : Set H)) ∧
        ∀ a b : H,
          Measurable fun t : UnitAddCircle ↦ ⟪(J t).topologicalClosure.starProjection a, b⟫_ℂ) := by
  rfl

end Papers.arxiv_2203_01301
