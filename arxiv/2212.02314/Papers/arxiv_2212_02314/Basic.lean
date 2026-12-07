module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Finitely Repeated
   Adversarial Quantum Hypothesis Testing", arXiv:2212.02314 (v1),
   https://arxiv.org/abs/2212.02314. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.PosSemidefProjection
import PaperLib.Analysis.Matrix.SchattenDuhamel
public import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
public import PaperLib.InformationTheory.QuantumChannel.Channel
import PaperLib.InformationTheory.QuantumChannel.Tensor
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.InformationTheory.QuantumEntropy.HolevoHelstrom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Foundations for Finitely Repeated Adversarial Quantum Hypothesis Testing

Core quantum measurement operators, multi-copy tensor states, error rates, Kraus channel spaces,
trace-norm duality, and finite-dimensional diamond norms for the formalization of Yinan Hu and
Quanyan Zhu, *Finitely Repeated Adversarial Quantum Hypothesis Testing* (`arXiv:2212.02314v1`),
proved under standard Lean axioms.

## Main declarations

- `IsEffect` (alias for `Matrix.IsEffect`), `pureDecisionRule`, `tensorState`, `detectionRate`,
  `falseAlarmRate`.
- `isTracePreservingKraus`, `krausAction`, `krausChannelLM` (alias via `Matrix.krausChannel`),
  `replacementKraus`, `toQuantumChannel`, `diamondNorm` (via `Matrix.idTensorMap`),
  `schattenNorm_one_sub_le_diamondNorm`.
- Trace-norm duality and monotonicity estimates: `schattenNorm_one_of_posSemidef`,
  `norm_trace_mul_le_l2OpNorm_mul_schattenNorm_one`,
  `abs_re_trace_mul_le_schattenNorm_one_of_effect`,
  `re_trace_posProj_sub_negProj_eq_schattenNorm_one`.

## Source correspondence

- Section 1.1 (`MAIN_IFAC_draft.tex`, lines 186–191): finite-dimensional Hilbert space,
  POVM effects `IsEffect` (`Matrix.IsEffect`), $n$-fold tensor products `tensorState`.
- Section 2, Eqs. (3), (4), (8) (`MAIN_IFAC_draft.tex`, lines 194–215, 238–241): pure-state Born
  decision rule `pureDecisionRule`, detection rate `detectionRate`, and false-alarm rate
  `falseAlarmRate`.
- Section 2, Eq. (9) (`MAIN_IFAC_draft.tex`, lines 242–249): attacker noisy Kraus operations
  `isTracePreservingKraus`, `krausAction`, `krausChannelLM`, and bridge `toQuantumChannel` to
  `QuantumInformation.QuantumChannel`.
- Section 3, Assumption 1 and Eq. (19) (`MAIN_IFAC_draft.tex`, lines 435–445): diamond norm
  `diamondNorm` defined via `Matrix.idTensorMap`.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder Kronecker InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_02314

/-! ### POVM Effects, Born Decision Rules, $n$-Fold Tensor States, and Error Rates -/

section QuantumDetection

/-- A binary POVM effect `P : Matrix m m 𝕜` satisfies `P.PosSemidef ∧ (1 - P).PosSemidef`
(reusing `Matrix.IsEffect`). -/
abbrev IsEffect := @Matrix.IsEffect

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- Definitional unfolding of `IsEffect`. -/
theorem isEffect_def [DecidableEq m] (P : Matrix m m 𝕜) :
    IsEffect P = (P.PosSemidef ∧ (1 - P).PosSemidef) :=
  Matrix.isEffect_def P

/-- Characterization of `IsEffect` via positive semidefiniteness of `P` and `1 - P`. -/
theorem isEffect_iff_posSemidef [DecidableEq m] {P : Matrix m m 𝕜} :
    IsEffect P ↔ P.PosSemidef ∧ (1 - P).PosSemidef :=
  Matrix.isEffect_iff

/-- Every POVM effect `P` is Hermitian. -/
theorem IsEffect.isHermitian [DecidableEq m] {P : Matrix m m 𝕜} (hP : IsEffect P) :
    P.IsHermitian :=
  Matrix.IsEffect.isHermitian hP

/-- If `P` is a POVM effect (`0 ≤ P ≤ 1`), then its complement `1 - P` is also a POVM effect. -/
theorem IsEffect.compl [DecidableEq m] {P : Matrix m m 𝕜} (hP : IsEffect P) :
    IsEffect (1 - P) :=
  Matrix.IsEffect.one_sub hP

/-- The zero matrix is a POVM effect. -/
theorem isEffect_zero [DecidableEq m] : IsEffect (0 : Matrix m m 𝕜) :=
  Matrix.isEffect_zero

/-- The identity matrix is a POVM effect. -/
theorem isEffect_one [DecidableEq m] : IsEffect (1 : Matrix m m 𝕜) :=
  Matrix.isEffect_one

/-- Any spectral orthogonal projection `cfc (S.indicator 1) A` of a matrix `A` is a POVM effect. -/
theorem isEffect_cfc_indicator [Fintype m] [DecidableEq m] (A : Matrix m m 𝕜) (S : Set ℝ) :
    IsEffect (cfc (S.indicator (1 : ℝ → ℝ)) A) := by
  have hind01 (t : ℝ) : S.indicator (1 : ℝ → ℝ) t ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases ht : t ∈ S <;> simp [ht]
  refine Matrix.isEffect_iff.mpr ⟨Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ (hind01 t).1, ?_⟩
  by_cases hA : A.IsHermitian
  · have hsub : 1 - cfc (S.indicator (1 : ℝ → ℝ)) A =
        cfc (fun t : ℝ ↦ 1 - S.indicator (1 : ℝ → ℝ) t) A := by
      have hfin := A.finite_real_spectrum
      have h1 : (1 : Matrix m m 𝕜) = cfc (fun _ : ℝ ↦ (1 : ℝ)) A := by
        rw [cfc_const (1 : ℝ) A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul]
      rw [h1, ← cfc_sub (fun _ ↦ (1 : ℝ)) (S.indicator (1 : ℝ → ℝ)) A
        (hfin.continuousOn _) (hfin.continuousOn _)]
    rw [hsub]
    exact Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ sub_nonneg.mpr (hind01 t).2
  · rw [cfc_apply_of_not_predicate A (by rwa [← Matrix.isHermitian_iff_isSelfAdjoint]), sub_zero]
    exact Matrix.PosSemidef.one

/-- Pure-state Born-rule acceptance probability `Re ⟪φ, P.toEuclideanLin φ⟫` for a vector
`φ : EuclideanSpace 𝕜 m` under a measurement operator `P : Matrix m m 𝕜`. -/
def pureDecisionRule [Fintype m] [DecidableEq m]
    (P : Matrix m m 𝕜) (φ : EuclideanSpace 𝕜 m) : ℝ :=
  RCLike.re (inner 𝕜 φ (P.toEuclideanLin φ))

/-- Definitional unfolding of `pureDecisionRule`. -/
theorem pureDecisionRule_def [Fintype m] [DecidableEq m]
    (P : Matrix m m 𝕜) (φ : EuclideanSpace 𝕜 m) :
    pureDecisionRule P φ = RCLike.re (inner 𝕜 φ (P.toEuclideanLin φ)) := by rfl

/-- For any POVM effect `P` and unit vector `φ` (`‖φ‖ = 1`), `pureDecisionRule P φ ∈ [0, 1]`. -/
theorem pureDecisionRule_mem_Icc [Fintype m] [DecidableEq m] {P : Matrix m m 𝕜}
    (hP : IsEffect P) {φ : EuclideanSpace 𝕜 m} (hφ : ‖φ‖ = 1) :
    pureDecisionRule P φ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pureDecisionRule_def]
  obtain ⟨hP1, hP2⟩ := Matrix.isEffect_iff.mp hP
  have hpsd {Q : Matrix m m 𝕜} (hQ : Q.PosSemidef) :
      0 ≤ RCLike.re (inner 𝕜 φ (Q.toEuclideanLin φ)) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm] using (RCLike.le_iff_re_im.mp (hQ.dotProduct_mulVec_nonneg φ.ofLp)).1
  have h0 := hpsd hP1
  have h1 := hpsd hP2
  have hsub : RCLike.re (inner 𝕜 φ ((1 - P).toEuclideanLin φ)) =
      1 - RCLike.re (inner 𝕜 φ (P.toEuclideanLin φ)) := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub]
    have hone : (1 : Matrix m m 𝕜).toEuclideanLin φ = φ := by
      ext i
      simp [Matrix.toEuclideanLin]
    rw [hone, inner_self_eq_norm_sq_to_K, hφ]
    simp
  rw [hsub] at h1
  exact ⟨h0, by linarith⟩

/-- The $n$-fold tensor product state `ρ^{⊗ n}` on `Fin n → m`. -/
def tensorState (n : ℕ) (ρ : Matrix m m 𝕜) :
    Matrix (Fin n → m) (Fin n → m) 𝕜 :=
  Matrix.piKronecker (fun _ : Fin n ↦ ρ)

/-- Definitional unfolding of `tensorState`. -/
theorem tensorState_def (n : ℕ) (ρ : Matrix m m 𝕜) :
    tensorState n ρ = Matrix.piKronecker (fun _ : Fin n ↦ ρ) := by rfl

/-- If `ρ` is a density matrix, then `tensorState n ρ` is a density matrix. -/
theorem IsDensityMatrix.tensorState (n : ℕ) [Fintype m] {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) : (tensorState n ρ).IsDensityMatrix := by
  classical
  refine (Matrix.isDensityMatrix_iff).mpr ⟨Matrix.PosSemidef.piKronecker fun _ ↦ hρ.posSemidef, ?_⟩
  rw [tensorState_def, Matrix.trace_piKronecker, Finset.prod_congr rfl fun _ _ ↦ hρ.trace,
    Finset.prod_const_one]

/-- If `ρ` is positive definite, then `tensorState n ρ` is positive definite. -/
theorem PosDef.tensorState (n : ℕ) [Finite m] {ρ : Matrix m m 𝕜} (hρ : ρ.PosDef) :
    (tensorState n ρ).PosDef := by
  rw [tensorState_def]
  exact Matrix.PosDef.piKronecker fun _ ↦ hρ

/-- Detection rate `Re Tr(P * σ₁)` for measurement effect `P` and alternative state `σ₁`. -/
def detectionRate [Fintype m] (P σ₁ : Matrix m m 𝕜) : ℝ :=
  RCLike.re (P * σ₁).trace

/-- False-alarm rate `Re Tr(P * σ₀)` for measurement effect `P` and null state `σ₀`. -/
def falseAlarmRate [Fintype m] (P σ₀ : Matrix m m 𝕜) : ℝ :=
  RCLike.re (P * σ₀).trace

/-- Definitional unfolding of `detectionRate`. -/
theorem detectionRate_def [Fintype m] (P σ₁ : Matrix m m 𝕜) :
    detectionRate P σ₁ = RCLike.re (P * σ₁).trace := by rfl

/-- Definitional unfolding of `falseAlarmRate`. -/
theorem falseAlarmRate_def [Fintype m] (P σ₀ : Matrix m m 𝕜) :
    falseAlarmRate P σ₀ = RCLike.re (P * σ₀).trace := by rfl

/-- Miss rate `1 - detectionRate P σ₁` equals `Re Tr((1 - P) * σ₁)` for a density matrix `σ₁`. -/
theorem one_sub_detectionRate_eq [Fintype m] [DecidableEq m] {P σ₁ : Matrix m m 𝕜}
    (hσ₁ : σ₁.IsDensityMatrix) :
    1 - detectionRate P σ₁ = RCLike.re ((1 - P) * σ₁).trace := by
  rw [detectionRate_def, sub_mul, one_mul, Matrix.trace_sub, map_sub, hσ₁.re_trace]

/-- If `P` is a POVM effect and `σ` is a density matrix, then `0 ≤ Re Tr(P * σ) ≤ 1`. -/
theorem re_trace_effect_mul_mem_Icc [Fintype m] [DecidableEq m] {P σ : Matrix m m 𝕜}
    (hP : IsEffect P) (hσ : σ.IsDensityMatrix) :
    RCLike.re (P * σ).trace ∈ Set.Icc (0 : ℝ) 1 :=
  Matrix.IsEffect.re_trace_mul_mem_Icc hP hσ

/-- For any POVM effect `P` and density matrix `σ₁`, `detectionRate P σ₁ ∈ [0, 1]`. -/
theorem detectionRate_mem_Icc [Fintype m] [DecidableEq m] {P σ₁ : Matrix m m 𝕜}
    (hP : IsEffect P) (hσ₁ : σ₁.IsDensityMatrix) :
    detectionRate P σ₁ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [detectionRate_def]
  exact Matrix.IsEffect.re_trace_mul_mem_Icc hP hσ₁

/-- For any POVM effect `P` and density matrix `σ₀`, `falseAlarmRate P σ₀ ∈ [0, 1]`. -/
theorem falseAlarmRate_mem_Icc [Fintype m] [DecidableEq m] {P σ₀ : Matrix m m 𝕜}
    (hP : IsEffect P) (hσ₀ : σ₀.IsDensityMatrix) :
    falseAlarmRate P σ₀ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [falseAlarmRate_def]
  exact Matrix.IsEffect.re_trace_mul_mem_Icc hP hσ₀

end QuantumDetection

/-! ### Trace-Norm Duality and Positive-Semidefinite Simplifications -/

section TraceNorm

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- For positive semidefinite `A`, `schattenNorm 1 A = RCLike.re A.trace`. -/
theorem schattenNorm_one_of_posSemidef {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    Matrix.schattenNorm 1 A = RCLike.re A.trace := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow 1 A, Matrix.abs_of_posSemidef hA,
    CFC.rpow_one A hA.nonneg, div_self one_ne_zero, Real.rpow_one]

/-- Trace–Schatten duality: `‖(A * B).trace‖ ≤ ‖A‖ * schattenNorm 1 B`. -/
theorem norm_trace_mul_le_l2OpNorm_mul_schattenNorm_one (A B : Matrix m m 𝕜) :
    ‖(A * B).trace‖ ≤ ‖A‖ * Matrix.schattenNorm 1 B :=
  (Matrix.norm_trace_le_schattenNorm_one (A * B)).trans
    (Matrix.schattenNorm_mul_le_l2_opNorm_mul zero_lt_one A B)

/-- If `0 ≤ P ≤ 1` (`IsEffect P`), then `|RCLike.re (P * X).trace| ≤ schattenNorm 1 X`. -/
theorem abs_re_trace_mul_le_schattenNorm_one_of_effect {P X : Matrix m m 𝕜}
    (hP : IsEffect P) :
    |RCLike.re (P * X).trace| ≤ Matrix.schattenNorm 1 X := by
  let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal (n := m) (𝕜 := 𝕜)
  have hP' := Matrix.isEffect_iff.mp hP
  have hPn : (0 : Matrix m m 𝕜) ≤ P := Matrix.nonneg_iff_posSemidef.mpr hP'.1
  have hP1 : P ≤ algebraMap ℝ (Matrix m m 𝕜) 1 := by
    rw [Algebra.algebraMap_eq_smul_one, one_smul, Matrix.le_iff]
    exact hP'.2
  have hspec : ∀ t ∈ spectrum ℝ P, |t| ≤ 1 := fun t ht ↦ by
    have ht0 : 0 ≤ t :=
      (StarOrderedRing.nonneg_iff_spectrum_nonneg _ hP'.1.isHermitian.isSelfAdjoint).mp hPn t ht
    have ht1 : t ≤ 1 :=
      (le_algebraMap_iff_spectrum_le (ha := hP'.1.isHermitian.isSelfAdjoint)).mp hP1 t ht
    rw [abs_of_nonneg ht0]
    exact ht1
  have hnorm : ‖P‖ ≤ 1 := by
    rw [← cfc_id' ℝ P hP'.1.isHermitian.isSelfAdjoint]
    exact norm_cfc_le zero_le_one fun t ht ↦ by simpa [Real.norm_eq_abs] using hspec t ht
  calc |RCLike.re (P * X).trace|
      ≤ ‖(P * X).trace‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖P‖ * Matrix.schattenNorm 1 X := norm_trace_mul_le_l2OpNorm_mul_schattenNorm_one P X
    _ ≤ 1 * Matrix.schattenNorm 1 X :=
        mul_le_mul_of_nonneg_right hnorm (Matrix.schattenNorm_nonneg 1 X)
    _ = Matrix.schattenNorm 1 X := one_mul _

/-- For positive semidefinite matrices `A, B` with `A ≤ B`,
`schattenNorm 1 A ≤ schattenNorm 1 B`. -/
theorem schattenNorm_one_le_of_posSemidef_le {A B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) :
    Matrix.schattenNorm 1 A ≤ Matrix.schattenNorm 1 B := by
  rw [schattenNorm_one_of_posSemidef hA, schattenNorm_one_of_posSemidef hB]
  have hdiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have htr : 0 ≤ RCLike.re (B - A).trace := by
    simpa using (RCLike.le_iff_re_im.mp hdiff.trace_nonneg).1
  rw [Matrix.trace_sub, map_sub] at htr
  linarith

/-- Variational trace-norm identity for Hermitian `X` via its nonnegative spectral projector
`P = cfc (Set.Ici 0 |>.indicator 1) X`: `Re Tr(P * X) - Re Tr((1 - P) * X) = schattenNorm 1 X`. -/
theorem re_trace_posProj_sub_negProj_eq_schattenNorm_one {X : Matrix m m 𝕜}
    (hX : X.IsHermitian) :
    RCLike.re (cfc (Set.Ici (0 : ℝ) |>.indicator 1) X * X).trace -
      RCLike.re ((1 - cfc (Set.Ici (0 : ℝ) |>.indicator 1) X) * X).trace =
        Matrix.schattenNorm 1 X := by
  have hfin := X.finite_real_spectrum
  have hP1 : cfc (Set.Ici (0 : ℝ) |>.indicator 1) X * X =
      cfc (fun t : ℝ ↦ (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) t * t) X :=
    hX.cfc_mul _
  have hP2 : (1 - cfc (Set.Ici (0 : ℝ) |>.indicator 1) X) * X =
      cfc (fun t : ℝ ↦ (1 - (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) t) * t) X := by
    rw [sub_mul, one_mul, hP1]
    conv_lhs =>
      lhs
      rw [← cfc_id' ℝ X hX.isSelfAdjoint]
    rw [← cfc_sub (fun x : ℝ ↦ x) (fun t ↦ (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) t * t) X
      (hfin.continuousOn _) (hfin.continuousOn _)]
    exact cfc_congr fun t _ ↦ by ring
  have hcfc_abs : CFC.abs X = cfc (abs : ℝ → ℝ) X := by
    have hsq_psd : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
    have hXX : Xᴴ * X = cfc (fun t : ℝ ↦ t ^ 2) X := by
      rw [hX.eq, ← sq, cfc_pow_id X 2 hX.isSelfAdjoint]
    rw [CFC.abs, Matrix.star_eq_conjTranspose, CFC.sqrt_eq_real_sqrt _ hsq_psd.nonneg,
      cfcₙ_eq_cfc, hXX, ← cfc_comp Real.sqrt (fun t : ℝ ↦ t ^ 2) X]
    exact cfc_congr fun t _ ↦ Real.sqrt_sq_eq_abs t
  have hdiff : cfc (fun t : ℝ ↦ (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) t * t) X -
      cfc (fun t : ℝ ↦ (1 - (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) t) * t) X =
        CFC.abs X := by
    rw [← cfc_sub _ _ X (hfin.continuousOn _) (hfin.continuousOn _), hcfc_abs]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : 0 ≤ t
    · simp [ht, abs_of_nonneg ht]
    · simp [ht, abs_of_neg (lt_of_not_ge ht)]
  rw [← map_sub, ← Matrix.trace_sub, hP1, hP2, hdiff,
    Matrix.schattenNorm_eq_re_trace_rpow 1 X, CFC.rpow_one _ (Matrix.posSemidef_abs X).nonneg]
  simp

end TraceNorm

/-! ### Kraus Channels, Bridged `QuantumChannel`, and Diamond Norm -/

section QuantumChannelDiamond

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- A Kraus family `K : ι → Matrix m m 𝕜` satisfies trace preservation when
`∑ k, K k * (K k)ᴴ = 1`. -/
def isTracePreservingKraus [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι]
    (K : ι → Matrix m m 𝕜) : Prop :=
  ∑ k : ι, K k * (K k)ᴴ = 1

/-- Definitional unfolding of `isTracePreservingKraus`. -/
theorem isTracePreservingKraus_def [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι]
    (K : ι → Matrix m m 𝕜) :
    isTracePreservingKraus K = (∑ k : ι, K k * (K k)ᴴ = 1) := by rfl

/-- The Schrödinger-picture Kraus action `X ↦ ∑ k, (K k)ᴴ * X * K k`, dual to the condition
`∑ k, K k * (K k)ᴴ = 1` so that trace and positive semidefiniteness are preserved. -/
def krausAction [Fintype m] {ι : Type*} [Fintype ι]
    (K : ι → Matrix m m 𝕜) (X : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  ∑ k : ι, (K k)ᴴ * X * K k

/-- Definitional unfolding of `krausAction`. -/
theorem krausAction_def [Fintype m] {ι : Type*} [Fintype ι]
    (K : ι → Matrix m m 𝕜) (X : Matrix m m 𝕜) :
    krausAction K X = ∑ k : ι, (K k)ᴴ * X * K k := by rfl

/-- The Kraus action bundled as a `𝕜`-linear map `Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜`,
reusing `Matrix.krausChannel` on the adjoint Kraus operators `(K k)ᴴ`. -/
abbrev krausChannelLM [Fintype m] {ι : Type*} [Fintype ι] (K : ι → Matrix m m 𝕜) :
    Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜 :=
  Matrix.krausChannel fun k ↦ (K k)ᴴ

/-- Evaluation of `krausChannelLM` agrees with `krausAction`. -/
theorem krausChannelLM_apply [Fintype m] {ι : Type*} [Fintype ι] (K : ι → Matrix m m 𝕜)
    (X : Matrix m m 𝕜) :
    krausChannelLM K X = krausAction K X := by
  simp [krausChannelLM, Matrix.krausChannel_apply, krausAction_def]

/-- A trace-preserving Kraus channel maps every density matrix to a density matrix. -/
theorem IsDensityMatrix.krausAction [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι]
    {K : ι → Matrix m m 𝕜} (hK : isTracePreservingKraus K) {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    (krausAction K ρ).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [krausAction_def, ← Matrix.nonneg_iff_posSemidef]
    exact Finset.sum_nonneg fun k _ ↦
      Matrix.nonneg_iff_posSemidef.mpr (hρ.posSemidef.conjTranspose_mul_mul_same (K k))
  · rw [krausAction_def, Matrix.trace_sum]
    have hcyc : ∀ k : ι, ((K k)ᴴ * ρ * K k).trace = ((K k * (K k)ᴴ) * ρ).trace := fun k ↦ by
      rw [Matrix.trace_mul_comm ((K k)ᴴ * ρ) (K k), Matrix.mul_assoc]
    simp_rw [hcyc]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, one_mul, hρ.trace]

/-- Canonical state-preparation Kraus family `(a, b) ↦ Matrix.single a b 1 * cfc Real.sqrt σ`
implementing the replacement quantum operation `X ↦ X.trace • σ`. -/
def replacementKraus [Fintype m] [DecidableEq m] (σ : Matrix m m 𝕜) :
    (m × m) → Matrix m m 𝕜 :=
  fun p ↦ Matrix.single p.1 p.2 (1 : 𝕜) * cfc Real.sqrt σ

/-- Definitional unfolding of `replacementKraus`. -/
theorem replacementKraus_def [Fintype m] [DecidableEq m] (σ : Matrix m m 𝕜) :
    replacementKraus σ =
      fun p : m × m ↦ Matrix.single p.1 p.2 (1 : 𝕜) * cfc Real.sqrt σ := by rfl

private lemma cfc_sqrt_mul_self_of_posSemidef [Fintype m] [DecidableEq m] {σ : Matrix m m 𝕜}
    (hσ : σ.PosSemidef) :
    (cfc Real.sqrt σ).IsHermitian ∧ cfc Real.sqrt σ * cfc Real.sqrt σ = σ := by
  have hS : (cfc Real.sqrt σ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  refine ⟨hS, ?_⟩
  rw [← cfc_mul Real.sqrt Real.sqrt σ (σ.finite_real_spectrum.continuousOn _)
    (σ.finite_real_spectrum.continuousOn _),
    show cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) σ = cfc (fun t : ℝ ↦ t) σ from
      cfc_congr fun t ht ↦ Real.mul_self_sqrt
        ((StarOrderedRing.nonneg_iff_spectrum_nonneg _ hσ.isHermitian.isSelfAdjoint).mp
          hσ.nonneg t ht),
    cfc_id' ℝ σ hσ.isHermitian.isSelfAdjoint]

private lemma sum_single_mul_single [Fintype m] [DecidableEq m] (A : Matrix m m 𝕜) :
    ∑ p : m × m, Matrix.single p.1 p.2 (1 : 𝕜) * A * Matrix.single p.2 p.1 (1 : 𝕜) =
      A.trace • (1 : Matrix m m 𝕜) := by
  have hsingle (a b : m) :
      Matrix.single a b (1 : 𝕜) * A * Matrix.single b a (1 : 𝕜) = Matrix.single a a (A b b) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc.symm])
      (fun h ↦ absurd (Finset.mem_univ b) h)]
    rw [Finset.sum_eq_single b (fun d _ hd ↦ by simp [hd.symm])
      (fun h ↦ absurd (Finset.mem_univ b) h)]
    by_cases hai : a = i <;> by_cases haj : a = j <;> simp [hai, haj]
  simp_rw [hsingle]
  ext i j
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.single_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [Matrix.trace]
  · simp only [hij, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases hai : a = i
    · subst hai; simp [hij]
    · simp [hai]

/-- For every density matrix `σ`, `replacementKraus σ` is trace-preserving. -/
theorem isTracePreservingKraus_replacementKraus [Fintype m] [DecidableEq m]
    {σ : Matrix m m 𝕜} (hσ : σ.IsDensityMatrix) :
    isTracePreservingKraus (replacementKraus σ) := by
  obtain ⟨hS_herm, hSS⟩ := cfc_sqrt_mul_self_of_posSemidef hσ.posSemidef
  rw [isTracePreservingKraus_def]
  have hterm (p : m × m) : replacementKraus σ p * (replacementKraus σ p)ᴴ =
      Matrix.single p.1 p.2 (1 : 𝕜) * σ * Matrix.single p.2 p.1 (1 : 𝕜) := by
    rw [replacementKraus_def, Matrix.conjTranspose_mul, hS_herm.eq, Matrix.conjTranspose_single,
      star_one]
    calc Matrix.single p.1 p.2 (1 : 𝕜) * cfc Real.sqrt σ *
            (cfc Real.sqrt σ * Matrix.single p.2 p.1 (1 : 𝕜))
        = Matrix.single p.1 p.2 (1 : 𝕜) * (cfc Real.sqrt σ * cfc Real.sqrt σ) *
            Matrix.single p.2 p.1 (1 : 𝕜) := by simp only [Matrix.mul_assoc]
      _ = Matrix.single p.1 p.2 (1 : 𝕜) * σ * Matrix.single p.2 p.1 (1 : 𝕜) := by rw [hSS]
  simp_rw [hterm]
  rw [sum_single_mul_single, hσ.trace, one_smul]

/-- Applying `replacementKraus σ` (`σ` positive semidefinite) to any matrix `X` yields
`X.trace • σ` (and hence `σ` whenever `X.trace = 1`). -/
theorem krausAction_replacementKraus [Fintype m] [DecidableEq m]
    {σ : Matrix m m 𝕜} (hσ : σ.PosSemidef) (X : Matrix m m 𝕜) :
    krausAction (replacementKraus σ) X = X.trace • σ := by
  obtain ⟨hS_herm, hSS⟩ := cfc_sqrt_mul_self_of_posSemidef hσ
  have hmid : ∑ p : m × m, Matrix.single p.2 p.1 (1 : 𝕜) * X * Matrix.single p.1 p.2 (1 : 𝕜) =
      X.trace • (1 : Matrix m m 𝕜) := by
    rw [← Equiv.sum_comp (Equiv.prodComm m m)]
    exact sum_single_mul_single X
  have hterm (p : m × m) : (replacementKraus σ p)ᴴ * X * replacementKraus σ p =
      cfc Real.sqrt σ *
        (Matrix.single p.2 p.1 (1 : 𝕜) * X * Matrix.single p.1 p.2 (1 : 𝕜)) *
        cfc Real.sqrt σ := by
    rw [replacementKraus_def, Matrix.conjTranspose_mul, hS_herm.eq, Matrix.conjTranspose_single,
      star_one]
    simp only [Matrix.mul_assoc]
  rw [krausAction_def]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hmid, Matrix.mul_smul, Matrix.mul_one,
    smul_mul_assoc, hSS]

/-- Convert a complex trace-preserving Kraus family into a `QuantumInformation.QuantumChannel`. -/
def toQuantumChannel [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι]
    (K : ι → Matrix m m ℂ) (hK : isTracePreservingKraus K) :
    QuantumInformation.QuantumChannel m m :=
  QuantumInformation.QuantumChannel.ofSchrodingerKraus
    (fun k ↦ CStarMatrix.ofMatrix (K k)ᴴ)
    (by
      ext i j
      have hterm : ∀ s : ι,
          ((CStarMatrix.ofMatrix (K s)ᴴ).conjTranspose *
            CStarMatrix.ofMatrix (K s)ᴴ) i j =
          (K s * (K s)ᴴ) i j := fun s ↦ by
        simp [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, Matrix.mul_apply]
      simp_rw [CStarMatrix.sum_apply, hterm]
      have h1 : (1 : CStarMatrix m m ℂ) i j = (1 : Matrix m m ℂ) i j := rfl
      rw [h1, ← hK, Matrix.sum_apply])

/-- Applying `toQuantumChannel K hK` to `CStarMatrix.ofMatrix X` evaluates to `krausAction K X`. -/
theorem toQuantumChannel_apply [Fintype m] [DecidableEq m] {ι : Type*} [Fintype ι]
    (K : ι → Matrix m m ℂ) (hK : isTracePreservingKraus K) (X : Matrix m m ℂ) :
    CStarMatrix.ofMatrix.symm (toQuantumChannel K hK (CStarMatrix.ofMatrix X)) =
      krausAction K X := by
  ext i j
  change (∑ s : ι, CStarMatrix.ofMatrix (K s)ᴴ * CStarMatrix.ofMatrix X *
      (CStarMatrix.ofMatrix (K s)ᴴ).conjTranspose) i j =
    (∑ s : ι, (K s)ᴴ * X * K s) i j
  simp only [CStarMatrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, Matrix.mul_apply]

/-- Ancilla-extended action `(Φ ⊗ id)(X)` of a linear map `Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜`
on bipartite matrices `Matrix (m × m) (m × m) 𝕜`. -/
def channelTensorId (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜)
    (X : Matrix (m × m) (m × m) 𝕜) : Matrix (m × m) (m × m) 𝕜 :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) ↦
    Φ (Matrix.of fun a b ↦ X (a, i₂) (b, j₂)) i₁ j₁

/-- Definitional unfolding of `channelTensorId`. -/
theorem channelTensorId_def (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜)
    (X : Matrix (m × m) (m × m) 𝕜) :
    channelTensorId Φ X =
      Matrix.of fun (i₁, i₂) (j₁, j₂) ↦
        Φ (Matrix.of fun a b ↦ X (a, i₂) (b, j₂)) i₁ j₁ := by rfl

/-- `channelTensorId` acts linearly under subtraction in `Φ`. -/
theorem channelTensorId_sub (Φ Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜)
    (X : Matrix (m × m) (m × m) 𝕜) :
    channelTensorId (Φ - Ψ) X = channelTensorId Φ X - channelTensorId Ψ X := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [channelTensorId]

/-- Product-state evaluation `(Φ ⊗ id)(σ ⊗ₖ τ) = (Φ σ) ⊗ₖ τ`. -/
theorem channelTensorId_kronecker (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜)
    (σ τ : Matrix m m 𝕜) :
    channelTensorId Φ (σ ⊗ₖ τ) = (Φ σ) ⊗ₖ τ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hslice : (Matrix.of fun a b ↦ (σ ⊗ₖ τ) (a, i₂) (b, j₂)) = τ i₂ j₂ • σ := by
    ext a b
    simp [mul_comm]
  change Φ (Matrix.of fun a b ↦ (σ ⊗ₖ τ) (a, i₂) (b, j₂)) i₁ j₁ = (Φ σ) i₁ j₁ * τ i₂ j₂
  rw [hslice, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

private lemma idTensorMap_kronecker (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜)
    (τ σ : Matrix m m 𝕜) :
    Matrix.idTensorMap m Φ (τ ⊗ₖ σ) = τ ⊗ₖ Φ σ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hslice : (τ ⊗ₖ σ).submatrix (i₁, ·) (j₁, ·) = τ i₁ j₁ • σ := by
    ext a b
    simp [Matrix.kroneckerMap_apply]
  rw [Matrix.idTensorMap_apply, hslice, map_smul, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul]

/-- Trace norm `schattenNorm 1` of a Kronecker product with a rank-one projector
`Matrix.single i₀ i₀ 1`. -/
theorem schattenNorm_one_kronecker_single [Fintype m] [DecidableEq m]
    (i₀ : m) (A : Matrix m m 𝕜) :
    Matrix.schattenNorm 1 (A ⊗ₖ Matrix.single i₀ i₀ (1 : 𝕜)) = Matrix.schattenNorm 1 A := by
  let P : Matrix m m 𝕜 := Matrix.single i₀ i₀ (1 : 𝕜)
  have hP_herm : P.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, P, Matrix.single_apply]
    by_cases ha : i₀ = a <;> by_cases hb : i₀ = b <;> simp [ha, hb]
  have hP_sq : P * P = P := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.single_apply]
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
    · subst ha hb; simp
    · subst ha; simp [Ne.symm hb]
    · subst hb; simp [Ne.symm ha]
    · simp [Ne.symm ha]
  have hP_psd : P.PosSemidef := by
    have hmul : P = Pᴴ * P := by rw [hP_herm.eq, hP_sq]
    rw [hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  have habs : CFC.abs (A ⊗ₖ P) = CFC.abs A ⊗ₖ P := by
    have hnonneg : 0 ≤ CFC.abs A ⊗ₖ P :=
      Matrix.nonneg_iff_posSemidef.mpr ((Matrix.posSemidef_abs A).kronecker hP_psd)
    have hsq : (CFC.abs A ⊗ₖ P) * (CFC.abs A ⊗ₖ P) =
        star (A ⊗ₖ P) * (A ⊗ₖ P) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        hP_herm.eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP_sq,
        ← Matrix.star_eq_conjTranspose, CFC.abs_mul_abs]
    rw [CFC.abs]
    exact (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg (A ⊗ₖ P)) hnonneg).mpr hsq
  rw [Matrix.schattenNorm_eq_re_trace_rpow 1 (A ⊗ₖ P), Matrix.schattenNorm_eq_re_trace_rpow 1 A,
    habs, CFC.rpow_one _ ((Matrix.posSemidef_abs A).kronecker hP_psd).nonneg,
    CFC.rpow_one _ (Matrix.posSemidef_abs A).nonneg]
  simp [Matrix.trace_kronecker, P]

private lemma schattenNorm_one_single_kronecker [Fintype m] [DecidableEq m]
    (i₀ : m) (A : Matrix m m 𝕜) :
    Matrix.schattenNorm 1 (Matrix.single i₀ i₀ (1 : 𝕜) ⊗ₖ A) = Matrix.schattenNorm 1 A := by
  let P : Matrix m m 𝕜 := Matrix.single i₀ i₀ (1 : 𝕜)
  have hP_herm : P.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, P, Matrix.single_apply]
    by_cases ha : i₀ = a <;> by_cases hb : i₀ = b <;> simp [ha, hb]
  have hP_sq : P * P = P := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.single_apply]
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
    · subst ha hb; simp
    · subst ha; simp [Ne.symm hb]
    · subst hb; simp [Ne.symm ha]
    · simp [Ne.symm ha]
  have hP_psd : P.PosSemidef := by
    have hmul : P = Pᴴ * P := by rw [hP_herm.eq, hP_sq]
    rw [hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  have habs : CFC.abs (P ⊗ₖ A) = P ⊗ₖ CFC.abs A := by
    have hnonneg : 0 ≤ P ⊗ₖ CFC.abs A :=
      Matrix.nonneg_iff_posSemidef.mpr (hP_psd.kronecker (Matrix.posSemidef_abs A))
    have hsq : (P ⊗ₖ CFC.abs A) * (P ⊗ₖ CFC.abs A) =
        star (P ⊗ₖ A) * (P ⊗ₖ A) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        hP_herm.eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP_sq,
        ← Matrix.star_eq_conjTranspose, CFC.abs_mul_abs]
    rw [CFC.abs]
    exact (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg (P ⊗ₖ A)) hnonneg).mpr hsq
  rw [Matrix.schattenNorm_eq_re_trace_rpow 1 (P ⊗ₖ A), Matrix.schattenNorm_eq_re_trace_rpow 1 A,
    habs, CFC.rpow_one _ (hP_psd.kronecker (Matrix.posSemidef_abs A)).nonneg,
    CFC.rpow_one _ (Matrix.posSemidef_abs A).nonneg]
  simp [Matrix.trace_kronecker, P]

/-- The finite-dimensional diamond norm `sup {‖(id ⊗ Φ)(X)‖₁ : ‖X‖₁ ≤ 1}` for linear maps
`Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜`, built on `Matrix.idTensorMap`. -/
def diamondNorm [Fintype m] [DecidableEq m] (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix (m × m) (m × m) 𝕜,
    Matrix.schattenNorm 1 X ≤ 1 ∧ r = Matrix.schattenNorm 1 (Matrix.idTensorMap m Φ X)}

/-- Definitional unfolding of `diamondNorm`. -/
theorem diamondNorm_def [Fintype m] [DecidableEq m] (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    diamondNorm Φ = sSup {r : ℝ | ∃ X : Matrix (m × m) (m × m) 𝕜,
      Matrix.schattenNorm 1 X ≤ 1 ∧ r = Matrix.schattenNorm 1 (Matrix.idTensorMap m Φ X)} := by
  rfl

private lemma entry_norm_le_schattenNorm_one {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n 𝕜) (i j : n) : ‖X i j‖ ≤ Matrix.schattenNorm 1 X := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  have h1 : ‖X i j‖ ≤ ‖X‖ := by
    let e : EuclideanSpace 𝕜 n := EuclideanSpace.single j (1 : 𝕜)
    have he : ‖e‖ = 1 := by simp [e]
    have hmul : ‖X.toEuclideanLin e‖ ≤ ‖X‖ * ‖e‖ := X.l2_opNorm_mulVec e
    rw [he, mul_one] at hmul
    have hcoord : ‖(X.toEuclideanLin e) i‖ ≤ ‖X.toEuclideanLin e‖ :=
      PiLp.norm_apply_le (X.toEuclideanLin e) i
    have hval : (X.toEuclideanLin e) i = X i j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, e]
    rw [hval] at hcoord
    exact hcoord.trans hmul
  exact h1.trans (Matrix.l2_opNorm_le_schattenNorm zero_lt_one X)

private lemma schattenNorm_one_sum {ι : Type*} (s : Finset ι)
    {n : Type*} [Fintype n] [DecidableEq n] (f : ι → Matrix n n 𝕜) :
    Matrix.schattenNorm 1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Matrix.schattenNorm 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.schattenNorm_zero zero_lt_one]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.schattenNorm_add_le le_rfl (f a) (∑ i ∈ s, f i)).trans
        (add_le_add le_rfl ih)

/-- Boundedness of the diamond-norm candidate set via finite-dimensional matrix-unit expansion. -/
theorem bddAbove_diamondNorm [Fintype m] [DecidableEq m]
    (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    BddAbove {r : ℝ | ∃ X : Matrix (m × m) (m × m) 𝕜,
      Matrix.schattenNorm 1 X ≤ 1 ∧ r = Matrix.schattenNorm 1 (Matrix.idTensorMap m Φ X)} := by
  let B : ℝ := ∑ i₁ : m, ∑ j₁ : m, ∑ a : m, ∑ b : m,
    Matrix.schattenNorm 1 (Matrix.single i₁ j₁ (1 : 𝕜) ⊗ₖ Φ (Matrix.single a b (1 : 𝕜)))
  refine ⟨B, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  have hexpand : Matrix.idTensorMap m Φ X =
      ∑ i₁ : m, ∑ j₁ : m, ∑ a : m, ∑ b : m,
        X (i₁, a) (j₁, b) • (Matrix.single i₁ j₁ (1 : 𝕜) ⊗ₖ Φ (Matrix.single a b (1 : 𝕜))) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hslice : X.submatrix (i₁, ·) (j₁, ·) =
        ∑ a : m, ∑ b : m, X (i₁, a) (j₁, b) • Matrix.single a b (1 : 𝕜) := by
      ext a' b'
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply]
      rw [Finset.sum_eq_single a' (fun a'' _ ha'' ↦ by simp [ha''])
        (fun h ↦ absurd (Finset.mem_univ a') h)]
      rw [Finset.sum_eq_single b' (fun b'' _ hb'' ↦ by simp [hb''])
        (fun h ↦ absurd (Finset.mem_univ b') h)]
      simp
    rw [Matrix.idTensorMap_apply, hslice, map_sum]
    simp_rw [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kronecker_apply, Matrix.single_apply]
    have houter : ∀ i₁' : m, i₁' ≠ i₁ →
        (∑ j₁' : m, ∑ a : m, ∑ b : m,
          X (i₁', a) (j₁', b) * ((if i₁' = i₁ ∧ j₁' = j₁ then 1 else 0) *
            Φ (Matrix.single a b 1) i₂ j₂)) = 0 := by
      intro i₁' hi₁'
      simp [hi₁']
    rw [Finset.sum_eq_single i₁ (fun i₁' _ hi ↦ houter i₁' hi)
      (fun h ↦ absurd (Finset.mem_univ i₁) h)]
    have hinner : ∀ j₁' : m, j₁' ≠ j₁ →
        (∑ a : m, ∑ b : m,
          X (i₁, a) (j₁', b) * ((if i₁ = i₁ ∧ j₁' = j₁ then 1 else 0) *
            Φ (Matrix.single a b 1) i₂ j₂)) = 0 := by
      intro j₁' hj₁'
      simp [hj₁']
    rw [Finset.sum_eq_single j₁ (fun j₁' _ hj ↦ hinner j₁' hj)
      (fun h ↦ absurd (Finset.mem_univ j₁) h)]
    simp
  rw [hexpand]
  calc Matrix.schattenNorm 1
        (∑ i₁ : m, ∑ j₁ : m, ∑ a : m, ∑ b : m,
          X (i₁, a) (j₁, b) • (Matrix.single i₁ j₁ (1 : 𝕜) ⊗ₖ Φ (Matrix.single a b (1 : 𝕜))))
      ≤ ∑ i₁ : m, Matrix.schattenNorm 1
          (∑ j₁ : m, ∑ a : m, ∑ b : m,
            X (i₁, a) (j₁, b) •
              (Matrix.single i₁ j₁ (1 : 𝕜) ⊗ₖ Φ (Matrix.single a b (1 : 𝕜)))) :=
        schattenNorm_one_sum Finset.univ _
    _ ≤ ∑ i₁ : m, ∑ j₁ : m, Matrix.schattenNorm 1
          (∑ a : m, ∑ b : m,
            X (i₁, a) (j₁, b) •
              (Matrix.single i₁ j₁ (1 : 𝕜) ⊗ₖ Φ (Matrix.single a b (1 : 𝕜)))) :=
        Finset.sum_le_sum fun _ _ ↦ schattenNorm_one_sum Finset.univ _
    _ ≤ ∑ i₁ : m, ∑ j₁ : m, ∑ a : m, Matrix.schattenNorm 1
          (∑ b : m,
            X (i₁, a) (j₁, b) •
              (Matrix.single i₁ j₁ (1 : 𝕜) ⊗ₖ Φ (Matrix.single a b (1 : 𝕜)))) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ schattenNorm_one_sum Finset.univ _
    _ ≤ ∑ i₁ : m, ∑ j₁ : m, ∑ a : m, ∑ b : m,
          Matrix.schattenNorm 1
            (X (i₁, a) (j₁, b) •
              (Matrix.single i₁ j₁ (1 : 𝕜) ⊗ₖ Φ (Matrix.single a b (1 : 𝕜)))) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ schattenNorm_one_sum Finset.univ _
    _ ≤ B := by
        refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun j₁ _ ↦
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [Matrix.schattenNorm_smul zero_lt_one]
        have hle : ‖X (i₁, a) (j₁, b)‖ ≤ 1 :=
          (entry_norm_le_schattenNorm_one X (i₁, a) (j₁, b)).trans hX
        exact mul_le_of_le_one_left (Matrix.schattenNorm_nonneg 1 _) hle

/-- Nonnegativity of `diamondNorm Φ`. -/
theorem diamondNorm_nonneg [Fintype m] [DecidableEq m]
    (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    0 ≤ diamondNorm Φ := by
  have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ X : Matrix (m × m) (m × m) 𝕜,
      Matrix.schattenNorm 1 X ≤ 1 ∧ r = Matrix.schattenNorm 1 (Matrix.idTensorMap m Φ X)} := by
    refine ⟨0, by simp [Matrix.schattenNorm_zero zero_lt_one], ?_⟩
    rw [map_zero, Matrix.schattenNorm_zero zero_lt_one]
  exact le_csSup (bddAbove_diamondNorm Φ) hmem

/-- `diamondNorm 0 = 0`. -/
@[simp]
theorem diamondNorm_zero [Fintype m] [DecidableEq m] :
    diamondNorm (0 : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) = 0 := by
  refine le_antisymm ?_ (diamondNorm_nonneg 0)
  refine csSup_le ⟨0, 0, by simp [Matrix.schattenNorm_zero zero_lt_one], ?_⟩ ?_
  · rw [map_zero, Matrix.schattenNorm_zero zero_lt_one]
  · rintro r ⟨X, _, rfl⟩
    have h0 : Matrix.idTensorMap m (0 : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) X = 0 := by
      ext p q; simp
    rw [h0, Matrix.schattenNorm_zero zero_lt_one]

/-- For any matrix `σ : Matrix m m 𝕜` with `schattenNorm 1 σ ≤ 1`,
`schattenNorm 1 (Φ σ) ≤ diamondNorm Φ`. -/
theorem schattenNorm_one_apply_le_diamondNorm [Fintype m] [DecidableEq m] [Nonempty m]
    (Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) {σ : Matrix m m 𝕜}
    (hσ : Matrix.schattenNorm 1 σ ≤ 1) :
    Matrix.schattenNorm 1 (Φ σ) ≤ diamondNorm Φ := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let P : Matrix m m 𝕜 := Matrix.single i₀ i₀ (1 : 𝕜)
  have hX_norm : Matrix.schattenNorm 1 (P ⊗ₖ σ) ≤ 1 := by
    rwa [schattenNorm_one_single_kronecker i₀ σ]
  have hmem : Matrix.schattenNorm 1 (Φ σ) ∈
      {r : ℝ | ∃ X : Matrix (m × m) (m × m) 𝕜,
        Matrix.schattenNorm 1 X ≤ 1 ∧ r = Matrix.schattenNorm 1 (Matrix.idTensorMap m Φ X)} := by
    refine ⟨P ⊗ₖ σ, hX_norm, ?_⟩
    rw [idTensorMap_kronecker, schattenNorm_one_single_kronecker i₀ (Φ σ)]
  exact le_csSup (bddAbove_diamondNorm Φ) hmem

/-- For any density matrix `σ` and linear maps `Φ, Ψ`,
`schattenNorm 1 (Φ σ - Ψ σ) ≤ diamondNorm (Φ - Ψ)`. -/
theorem schattenNorm_one_sub_le_diamondNorm [Fintype m] [DecidableEq m] [Nonempty m]
    (Φ Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) {σ : Matrix m m 𝕜}
    (hσ : σ.IsDensityMatrix) :
    Matrix.schattenNorm 1 (Φ σ - Ψ σ) ≤ diamondNorm (Φ - Ψ) := by
  have h1 : Matrix.schattenNorm 1 σ ≤ 1 := by
    rw [schattenNorm_one_of_posSemidef hσ.posSemidef, hσ.re_trace]
  simpa only [LinearMap.sub_apply] using schattenNorm_one_apply_le_diamondNorm (Φ - Ψ) h1

end QuantumChannelDiamond

end Papers.arxiv_2212_02314
