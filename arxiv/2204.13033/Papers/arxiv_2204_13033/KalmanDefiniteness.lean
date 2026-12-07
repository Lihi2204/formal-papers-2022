module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v3), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2204_13033.Defs

import PaperLib.Optimization.Control.Controllability.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Discrete-Time Definitions and the Universal Kalman-Gramian-PBH Definiteness Engine

Core discrete-time stability, singular-value, (semi-)contractivity, and (scaled) hypocontractivity
definitions together with the universal Kalman rank / finite-horizon Gramian /
Popov-Belevitch-Hautus (PBH) definiteness engine for `arXiv:2204.13033v3`
(`AAM-2022-HCIndex_rev.tex`), proved under standard Lean axioms.

## Main declarations

- Discrete-time linear systems, singular values, contractivity, and hypocontractivity:
  `IsLyapunovStableDDE`, `isLyapunovStableDDE_iff_exists_norm_pow_le`,
  `IsAsymptoticallyStableDDE`, `isAsymptoticallyStableDDE_iff_tendsto_pow_zero`,
  `maxSingularValue`, `minSingularValue`, `maxSingularValue_eq_l2_opNorm`,
  `l2_opNorm_eq_sqrt_l2_opNorm_conjTranspose_mul_self`,
  `l2_opNorm_eq_sqrt_maxEigenvalue_conjTranspose_mul_self`,
  `minSingularValue_eq_sqrt_minEigenvalue_conjTranspose_mul_self`, `IsContractive`,
  `isContractive_iff_posDef_one_sub_conjTranspose_mul_self`, `IsSemiContractive`,
  `isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self`,
  `IsSemiContractive.isLyapunovStableDDE`, `IsHypocontractive`, `IsContractive.isHypocontractive`,
  `hypocontractivityGram`, `hypocontractivityGram_eq_one_sub`,
  `posDef_hypocontractivityGram_iff_isContractive_pow`, `hypocontractivityIndex`,
  `scaledMatrix`, `isSemiContractive_scaledMatrix`, `norm_scaledMatrix_eq_one`,
  `scaledHypocontractivityIndex`.
- Universal Kalman/Gramian/PBH engine and filtration kernel equivalences:
  `pbhBlockMatrix`, `kalmanBlockMatrix`, `kalmanGramianSum`,
  `rank_kalmanBlockMatrix_eq_card_iff_of_isHermitian`, `posSemidef_kalmanGramianSum`,
  `posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero`,
  `rank_kalmanBlockMatrix_eq_card_iff_posDef_kalmanGramianSum`, `lem_definiteness`,
  `rank_pbhBlockMatrix_eq_card_iff_of_isHermitian`,
  `rank_pbhBlockMatrix_eq_card_of_notMem_spectrum`,
  `exists_posDef_kalmanGramianSum_iff_card_sub_one`,
  `sInf_posDef_kalmanGramianSum_le_card_sub_one`, `kalman_gramian_pbh_tfae`,
  `forall_le_mulVec_pow_imp_of_mulVec_eq`,
  `forall_le_selfAdjointPart_mulVec_skewAdjointPart_pow_eq_zero_iff`,
  `posDef_hypocoercivityGram_iff_forall_skewAdjointPart`,
  `posDef_hypocoercivityGram_iff_forall_pow`, `posDef_hypocontractivityGram_iff_forall_pow`,
  `card_le_succ_mul_rank_of_posDef_kalmanGramianSum`.

## Source correspondence

- `arXiv:2204.13033v3`, `\eqref{DDE:B}`, `\eqref{DS:A}`, `\eqref{Dm:A}`, `\eqref{mA:scale}`,
  `\label{def-SdHC-index}`:
  `IsLyapunovStableDDE`, `IsAsymptoticallyStableDDE`, `maxSingularValue`, `minSingularValue`,
  `l2_opNorm_eq_sqrt_l2_opNorm_conjTranspose_mul_self`, `IsContractive`, `IsSemiContractive`,
  `IsHypocontractive`, `hypocontractivityGram`, `hypocontractivityIndex`, `scaledMatrix`,
  `scaledHypocontractivityIndex`.
- `\label{lem:Definiteness}`, `\eqref{condition:KalmanRank-App}`, `\eqref{index-App}`:
  `kalmanBlockMatrix`, `pbhBlockMatrix`, `kalmanGramianSum`,
  `rank_kalmanBlockMatrix_eq_card_iff_posDef_kalmanGramianSum`, `lem_definiteness`,
  `kalman_gramian_pbh_tfae`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Topology

private lemma sInf_nat_eq_iff {P : ℕ → Prop} (h : ∃ k, P k) {m : ℕ} :
    sInf {k | P k} = m ↔ P m ∧ ∀ j < m, ¬ P j := by
  let ⟨k, hk⟩ := h
  have hmem : P (sInf {k | P k}) := Nat.sInf_mem (s := {k | P k}) ⟨k, hk⟩
  exact ⟨fun hm ↦ ⟨hm ▸ hmem, fun _ hj hjm ↦ hj.not_ge (hm ▸ Nat.sInf_le hjm)⟩,
    fun ⟨hm, hlt⟩ ↦ le_antisymm (Nat.sInf_le hm) (not_lt.mp fun hc ↦ hlt _ hc hmem)⟩

/-! ### 1. Discrete-Time Stability, Singular Values, Contractivity & Hypocontractivity -/

section DiscreteTimeDefs
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The discrete-time system $x_{k+1} = A_d x_k$ is (Lyapunov) stable if every orbit
`{toEuclideanCLM (Ad ^ k) x₀ | k : ℕ}` is bounded. -/
def IsLyapunovStableDDE (Ad : Matrix n n ℂ) : Prop :=
  ∀ x₀ : EuclideanSpace ℂ n,
    Bornology.IsBounded (Set.range fun k : ℕ ↦ toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) x₀)

theorem isLyapunovStableDDE_def (Ad : Matrix n n ℂ) : IsLyapunovStableDDE Ad =
    ∀ x₀ : EuclideanSpace ℂ n,
      Bornology.IsBounded (Set.range fun k : ℕ ↦ toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) x₀) := rfl

@[simp, grind =] theorem isLyapunovStableDDE_iff {Ad : Matrix n n ℂ} : IsLyapunovStableDDE Ad ↔
    ∀ x₀ : EuclideanSpace ℂ n,
      Bornology.IsBounded (Set.range fun k : ℕ ↦ toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) x₀) := Iff.rfl

/-- `Ad` is Lyapunov stable in discrete time iff `∃ C : ℝ, ∀ k : ℕ, ‖Ad ^ k‖ ≤ C`. -/
theorem isLyapunovStableDDE_iff_exists_norm_pow_le {Ad : Matrix n n ℂ} :
    IsLyapunovStableDDE Ad ↔ ∃ C : ℝ, ∀ k : ℕ, ‖Ad ^ k‖ ≤ C :=
  (exists_l2_opNorm_le_iff_forall_isBounded fun k : ℕ ↦ Ad ^ k).symm

/-- The discrete-time system $x_{k+1} = A_d x_k$ is asymptotically stable if it is Lyapunov stable
and every trajectory `toEuclideanCLM (Ad ^ k) x₀` tends to `0` as `k → ∞`. -/
def IsAsymptoticallyStableDDE (Ad : Matrix n n ℂ) : Prop :=
  IsLyapunovStableDDE Ad ∧ ∀ x₀ : EuclideanSpace ℂ n,
    Filter.Tendsto (fun k : ℕ ↦ toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) x₀) Filter.atTop (nhds 0)

theorem isAsymptoticallyStableDDE_def (Ad : Matrix n n ℂ) :
    IsAsymptoticallyStableDDE Ad = (IsLyapunovStableDDE Ad ∧ ∀ x₀ : EuclideanSpace ℂ n,
      Filter.Tendsto (fun k : ℕ ↦ toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) x₀)
        Filter.atTop (nhds 0)) := rfl

@[simp, grind =] theorem isAsymptoticallyStableDDE_iff {Ad : Matrix n n ℂ} :
    IsAsymptoticallyStableDDE Ad ↔ IsLyapunovStableDDE Ad ∧ ∀ x₀ : EuclideanSpace ℂ n,
      Filter.Tendsto (fun k : ℕ ↦ toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) x₀)
        Filter.atTop (nhds 0) := Iff.rfl

/-- `Ad` is asymptotically stable in discrete time iff `Ad ^ k → 0` as `k → ∞`. -/
theorem isAsymptoticallyStableDDE_iff_tendsto_pow_zero {Ad : Matrix n n ℂ} :
    IsAsymptoticallyStableDDE Ad ↔ Filter.Tendsto (fun k : ℕ ↦ Ad ^ k) Filter.atTop (nhds 0) := by
  refine ⟨fun ⟨_, hlim⟩ ↦ (tendsto_zero_iff_forall_tendsto_toEuclideanCLM_zero _).mpr hlim,
    fun hlim ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_zero_iff_norm_tendsto_zero.mp hlim) 1 zero_lt_one
  refine ⟨isLyapunovStableDDE_iff_exists_norm_pow_le.mpr
    ⟨max (∑ j ∈ Finset.range N, ‖Ad ^ j‖) 1, fun k ↦ ?_⟩,
    (tendsto_zero_iff_forall_tendsto_toEuclideanCLM_zero _).mp hlim⟩
  by_cases hk : k < N
  · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (Ad ^ j))
      (Finset.mem_range.mpr hk)).trans (le_max_left _ _)
  · have hdist := hN k (le_of_not_gt hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact hdist.le.trans (le_max_right _ _)

omit [DecidableEq n] in
private lemma isSymmetric_eigenvalues_congr
    {T₁ T₂ : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n} (h : T₁ = T₂)
    (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric) :
    h₁.eigenvalues finrank_euclideanSpace = h₂.eigenvalues finrank_euclideanSpace := by
  subst h; rfl

/-- Squared singular values of `toEuclideanLin Ad` match the decreasing eigenvalues of
`Adᴴ * Ad`. -/
theorem sq_singularValues_toEuclideanLin_eq_eigenvalues₀ (Ad : Matrix n n ℂ)
    (i : Fin (Fintype.card n)) :
    (toEuclideanLin Ad).singularValues i ^ 2 =
      (isHermitian_conjTranspose_mul_self Ad).eigenvalues₀ i := by
  have hT : toEuclideanLin (Adᴴ * Ad) =
      LinearMap.adjoint (toEuclideanLin Ad) ∘ₗ toEuclideanLin Ad := by
    ext x; simp [← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin, mulVec_mulVec]
  rw [(toEuclideanLin Ad).sq_singularValues_fin finrank_euclideanSpace i]
  exact (congrFun (isSymmetric_eigenvalues_congr hT
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self Ad))
    (toEuclideanLin Ad).isSymmetric_adjoint_comp_self) i).symm

/-- The largest singular value $\sigma_{\max}(A_d) = \sigma_0(A_d)$ of `Ad`. -/
def maxSingularValue (Ad : Matrix n n ℂ) : ℝ := (toEuclideanLin Ad).singularValues 0

theorem maxSingularValue_def (Ad : Matrix n n ℂ) :
    maxSingularValue Ad = (toEuclideanLin Ad).singularValues 0 := rfl

/-- `maxSingularValue Ad` is non-negative. -/
theorem maxSingularValue_nonneg (Ad : Matrix n n ℂ) : 0 ≤ maxSingularValue Ad :=
  (toEuclideanLin Ad).singularValues_nonneg 0

/-- The smallest singular value $\sigma_{\min}(A_d) = \sigma_{|n|-1}(A_d)$ of `Ad`. -/
def minSingularValue (Ad : Matrix n n ℂ) : ℝ :=
  (toEuclideanLin Ad).singularValues (Fintype.card n - 1)

theorem minSingularValue_def (Ad : Matrix n n ℂ) :
    minSingularValue Ad = (toEuclideanLin Ad).singularValues (Fintype.card n - 1) := rfl

/-- `minSingularValue Ad` is non-negative. -/
theorem minSingularValue_nonneg (Ad : Matrix n n ℂ) : 0 ≤ minSingularValue Ad :=
  (toEuclideanLin Ad).singularValues_nonneg _

/-- `maxSingularValue Ad` equals the Euclidean spectral norm `‖Ad‖`. -/
theorem maxSingularValue_eq_l2_opNorm (Ad : Matrix n n ℂ) : maxSingularValue Ad = ‖Ad‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [maxSingularValue_def,
      (toEuclideanLin Ad).singularValues_of_finrank_le (by simp [finrank_euclideanSpace]),
      Subsingleton.elim Ad 0, norm_zero]
  · refine (sq_eq_sq₀ (maxSingularValue_nonneg Ad) (norm_nonneg Ad)).mp ?_
    rw [maxSingularValue_def, l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self]
    exact sq_singularValues_toEuclideanLin_eq_eigenvalues₀ Ad ⟨0, Fintype.card_pos⟩

/-- Spectral norm C*-identity `‖Ad‖ = √‖Adᴴ * Ad‖`. -/
theorem l2_opNorm_eq_sqrt_l2_opNorm_conjTranspose_mul_self (Ad : Matrix n n ℂ) :
    ‖Ad‖ = Real.sqrt ‖Adᴴ * Ad‖ := by
  rw [l2_opNorm_conjTranspose_mul_self, ← sq, Real.sqrt_sq (norm_nonneg Ad)]

variable [Nonempty n] in
/-- On a nonempty index type, `‖Ad‖ = √(λ_max(Adᴴ * Ad))`. -/
theorem l2_opNorm_eq_sqrt_maxEigenvalue_conjTranspose_mul_self (Ad : Matrix n n ℂ) :
    ‖Ad‖ = Real.sqrt (isHermitian_conjTranspose_mul_self Ad).maxEigenvalue := by
  rw [l2_opNorm_eq_sqrt_l2_opNorm_conjTranspose_mul_self,
    (posSemidef_conjTranspose_mul_self Ad).l2_opNorm_eq_maxEigenvalue]

variable [Nonempty n] in
/-- On a nonempty index type, `minSingularValue Ad = √(λ_min(Adᴴ * Ad))`. -/
theorem minSingularValue_eq_sqrt_minEigenvalue_conjTranspose_mul_self (Ad : Matrix n n ℂ) :
    minSingularValue Ad = Real.sqrt (isHermitian_conjTranspose_mul_self Ad).minEigenvalue := by
  refine (sq_eq_sq₀ (minSingularValue_nonneg Ad) (Real.sqrt_nonneg _)).mp ?_
  have hmin_nonneg : 0 ≤ (isHermitian_conjTranspose_mul_self Ad).minEigenvalue :=
    (isHermitian_conjTranspose_mul_self Ad).posSemidef_iff_minEigenvalue_nonneg.mp
      (posSemidef_conjTranspose_mul_self Ad)
  rw [Real.sq_sqrt hmin_nonneg, minSingularValue_def,
    IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  exact sq_singularValues_toEuclideanLin_eq_eigenvalues₀ Ad
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- `Ad` is contractive if `maxSingularValue Ad < 1`. -/
def IsContractive (Ad : Matrix n n ℂ) : Prop := maxSingularValue Ad < 1

theorem isContractive_def (Ad : Matrix n n ℂ) : IsContractive Ad = (maxSingularValue Ad < 1) := rfl

@[simp, grind =] theorem isContractive_iff {Ad : Matrix n n ℂ} :
    IsContractive Ad ↔ maxSingularValue Ad < 1 := Iff.rfl

/-- `Ad` is contractive iff `‖Ad‖ < 1`. -/
theorem isContractive_iff_l2_opNorm_lt_one {Ad : Matrix n n ℂ} :
    IsContractive Ad ↔ ‖Ad‖ < 1 := by rw [isContractive_iff, maxSingularValue_eq_l2_opNorm]

/-- `Ad` is contractive if and only if `1 - Adᴴ * Ad` is positive definite. -/
theorem isContractive_iff_posDef_one_sub_conjTranspose_mul_self {Ad : Matrix n n ℂ} :
    IsContractive Ad ↔ (1 - Adᴴ * Ad).PosDef := by
  have h1 := (isHermitian_conjTranspose_mul_self Ad).posDef_one_sub_smul_iff 1
  simp only [one_smul, one_mul] at h1
  have hsq : ‖Ad‖ < 1 ↔ ‖Adᴴ * Ad‖ < 1 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg Ad], fun h ↦ by nlinarith [norm_nonneg Ad]⟩
  rw [isContractive_iff_l2_opNorm_lt_one, hsq,
    (isHermitian_conjTranspose_mul_self Ad).l2_opNorm_eq_norm_eigenvalues,
    pi_norm_lt_iff zero_lt_one, h1]
  exact forall_congr' fun j ↦ by
    rw [Real.norm_of_nonneg ((posSemidef_conjTranspose_mul_self Ad).eigenvalues_nonneg j)]

/-- `Ad` is semi-contractive if `maxSingularValue Ad ≤ 1`. -/
def IsSemiContractive (Ad : Matrix n n ℂ) : Prop := maxSingularValue Ad ≤ 1

theorem isSemiContractive_def (Ad : Matrix n n ℂ) :
    IsSemiContractive Ad = (maxSingularValue Ad ≤ 1) := rfl

@[simp, grind =] theorem isSemiContractive_iff {Ad : Matrix n n ℂ} :
    IsSemiContractive Ad ↔ maxSingularValue Ad ≤ 1 := Iff.rfl

/-- Every contractive matrix is semi-contractive. -/
theorem IsContractive.isSemiContractive {Ad : Matrix n n ℂ} (hAd : IsContractive Ad) :
    IsSemiContractive Ad := hAd.le

/-- `Ad` is semi-contractive iff `‖Ad‖ ≤ 1`. -/
theorem isSemiContractive_iff_l2_opNorm_le_one {Ad : Matrix n n ℂ} :
    IsSemiContractive Ad ↔ ‖Ad‖ ≤ 1 := by rw [isSemiContractive_iff, maxSingularValue_eq_l2_opNorm]

/-- `Ad` is semi-contractive if and only if `1 - Adᴴ * Ad` is positive semidefinite. -/
theorem isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self {Ad : Matrix n n ℂ} :
    IsSemiContractive Ad ↔ (1 - Adᴴ * Ad).PosSemidef := by
  have hH : IsSelfAdjoint (1 - Adᴴ * Ad) :=
    isSelfAdjoint_iff.mpr (isHermitian_one.sub (isHermitian_conjTranspose_mul_self Ad))
  rw [isSemiContractive_iff_l2_opNorm_le_one, ← hH.coe_selfAdjointPart_apply ℝ,
    ← isAccretive_iff_posSemidef_selfAdjointPart, isAccretive_iff]
  have hquad (x : EuclideanSpace ℂ n) :
      RCLike.re ⟪x, (1 - Adᴴ * Ad).toEuclideanLin x⟫_ℂ = ‖x‖ ^ 2 - ‖Ad.toEuclideanLin x‖ ^ 2 := by
    have hAA : ⟪x, (Adᴴ * Ad).toEuclideanLin x⟫_ℂ = ⟪Ad.toEuclideanLin x, Ad.toEuclideanLin x⟫_ℂ :=
      by simpa using (Ad.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℂ) x).symm
    rw [map_sub, toEuclideanLin, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply,
      inner_sub_right, ← toEuclideanLin, hAA, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K]
    change (((‖x‖ : ℂ) ^ 2 - (‖Ad.toEuclideanLin x‖ : ℂ) ^ 2)).re = _
    simp [← Complex.ofReal_pow]
  simp_rw [hquad]
  refine ⟨fun hnorm x ↦ ?_, fun hpos ↦ ?_⟩
  · have hle : ‖Ad.toEuclideanLin x‖ ≤ ‖x‖ :=
      (((toEuclideanCLM (𝕜 := ℂ) Ad).le_opNorm x).trans_eq
        (by rw [l2_opNorm_toEuclideanCLM])).trans (mul_le_of_le_one_left (norm_nonneg x) hnorm)
    nlinarith [norm_nonneg (Ad.toEuclideanLin x)]
  · rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; change ‖Ad.toEuclideanLin x‖ ≤ ‖x‖
    nlinarith [hpos x, norm_nonneg x, norm_nonneg (Ad.toEuclideanLin x)]

/-- Every semi-contractive discrete-time system is Lyapunov stable. -/
theorem IsSemiContractive.isLyapunovStableDDE {Ad : Matrix n n ℂ} (hAd : IsSemiContractive Ad) :
    IsLyapunovStableDDE Ad := by
  have h1 : ‖Ad‖ ≤ 1 := isSemiContractive_iff_l2_opNorm_le_one.mp hAd
  refine isLyapunovStableDDE_iff_exists_norm_pow_le.mpr ⟨1, fun k ↦ ?_⟩
  rcases k with _ | k
  · simpa using l2_opNorm_one_le (n := n) (𝕜 := ℂ)
  · exact (norm_pow_le' Ad k.succ_pos).trans (pow_le_one₀ (norm_nonneg Ad) h1)

/-- `Ad` is hypocontractive (Schur stable) if every `μ ∈ spectrum ℂ Ad` satisfies `‖μ‖ < 1`. -/
def IsHypocontractive (Ad : Matrix n n ℂ) : Prop := ∀ μ ∈ spectrum ℂ Ad, ‖μ‖ < 1

theorem isHypocontractive_def (Ad : Matrix n n ℂ) :
    IsHypocontractive Ad = ∀ μ ∈ spectrum ℂ Ad, ‖μ‖ < 1 := rfl

@[simp, grind =] theorem isHypocontractive_iff {Ad : Matrix n n ℂ} :
    IsHypocontractive Ad ↔ ∀ μ ∈ spectrum ℂ Ad, ‖μ‖ < 1 := Iff.rfl

/-- Every contractive matrix is hypocontractive. -/
theorem IsContractive.isHypocontractive {Ad : Matrix n n ℂ} (hAd : IsContractive Ad) :
    IsHypocontractive Ad := fun μ hμ ↦ by
  obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact (norm_le_l2_opNorm_of_mem_numericalRange
    (mem_numericalRange_of_mulVec_eq_smul hAv hv)).trans_lt
      (isContractive_iff_l2_opNorm_lt_one.mp hAd)

/-- The $m$-th hypocontractivity Gramian sum
$D_m(A_d) = \sum_{j=0}^m (A_d^{\mathsf{H}})^j (I - A_d^{\mathsf{H}} A_d) A_d^j$. -/
def hypocontractivityGram (Ad : Matrix n n ℂ) (m : ℕ) : Matrix n n ℂ :=
  ∑ j ∈ Finset.range (m + 1), (Adᴴ) ^ j * (1 - Adᴴ * Ad) * Ad ^ j

theorem hypocontractivityGram_def (Ad : Matrix n n ℂ) (m : ℕ) : hypocontractivityGram Ad m =
    ∑ j ∈ Finset.range (m + 1), (Adᴴ) ^ j * (1 - Adᴴ * Ad) * Ad ^ j := rfl

@[simp, grind =] theorem hypocontractivityGram_zero (Ad : Matrix n n ℂ) :
    hypocontractivityGram Ad 0 = 1 - Adᴴ * Ad := by simp [hypocontractivityGram]

/-- Telescoping identity `hypocontractivityGram Ad m = 1 - (Adᴴ) ^ (m + 1) * Ad ^ (m + 1)`. -/
theorem hypocontractivityGram_eq_one_sub (Ad : Matrix n n ℂ) (m : ℕ) :
    hypocontractivityGram Ad m = 1 - (Adᴴ) ^ (m + 1) * Ad ^ (m + 1) := by
  induction m with
  | zero => simp [hypocontractivityGram]
  | succ m ih =>
    rw [hypocontractivityGram_def, Finset.sum_range_succ, ← hypocontractivityGram_def, ih]
    have hstep : (Adᴴ) ^ (m + 1) * (1 - Adᴴ * Ad) * Ad ^ (m + 1) =
        (Adᴴ) ^ (m + 1) * Ad ^ (m + 1) - (Adᴴ) ^ (m + 2) * Ad ^ (m + 2) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, pow_succ (Adᴴ) (m + 1),
        pow_succ' Ad (m + 1)]; simp only [Matrix.mul_assoc]
    rw [hstep]; abel

/-- `(hypocontractivityGram Ad m).PosDef` holds if and only if `Ad ^ (m + 1)` is contractive. -/
theorem posDef_hypocontractivityGram_iff_isContractive_pow {Ad : Matrix n n ℂ} {m : ℕ} :
    (hypocontractivityGram Ad m).PosDef ↔ IsContractive (Ad ^ (m + 1)) := by
  rw [hypocontractivityGram_eq_one_sub, ← conjTranspose_pow,
    isContractive_iff_posDef_one_sub_conjTranspose_mul_self]

/-- The hypocontractivity index `sInf {m : ℕ | (hypocontractivityGram Ad m).PosDef}` (returning the
least positive-definite horizon when one exists, and `0` otherwise). -/
def hypocontractivityIndex (Ad : Matrix n n ℂ) : ℕ :=
  sInf {m : ℕ | (hypocontractivityGram Ad m).PosDef}

theorem hypocontractivityIndex_def (Ad : Matrix n n ℂ) :
    hypocontractivityIndex Ad = sInf {m : ℕ | (hypocontractivityGram Ad m).PosDef} := rfl

/-- When `Ad` has a positive-definite hypocontractivity Gramian at some horizon, the Gramian at
`hypocontractivityIndex Ad` is positive definite. -/
theorem hypocontractivityGram_hypocontractivityIndex_posDef {Ad : Matrix n n ℂ}
    (h : ∃ m : ℕ, (hypocontractivityGram Ad m).PosDef) :
    (hypocontractivityGram Ad (hypocontractivityIndex Ad)).PosDef := ((sInf_nat_eq_iff h).mp rfl).1

/-- Minimality of `hypocontractivityIndex Ad` below any positive-definite horizon `m`. -/
theorem hypocontractivityIndex_le {Ad : Matrix n n ℂ} {m : ℕ}
    (hm : (hypocontractivityGram Ad m).PosDef) : hypocontractivityIndex Ad ≤ m := Nat.sInf_le hm

/-- Characterization of `hypocontractivityIndex Ad = m` when a positive-definite horizon exists. -/
theorem hypocontractivityIndex_eq_iff {Ad : Matrix n n ℂ}
    (h : ∃ k : ℕ, (hypocontractivityGram Ad k).PosDef) {m : ℕ} :
    hypocontractivityIndex Ad = m ↔
      (hypocontractivityGram Ad m).PosDef ∧ ∀ j < m, ¬ (hypocontractivityGram Ad j).PosDef :=
  sInf_nat_eq_iff h

/-- The scaled matrix $\widetilde{A}_d = \sigma_{\max}(A_d)^{-1} A_d$ (equal to `0` at `Ad = 0` via
`0⁻¹ = 0`). -/
def scaledMatrix (Ad : Matrix n n ℂ) : Matrix n n ℂ := ((maxSingularValue Ad : ℂ)⁻¹) • Ad

theorem scaledMatrix_def (Ad : Matrix n n ℂ) :
    scaledMatrix Ad = ((maxSingularValue Ad : ℂ)⁻¹) • Ad := rfl

/-- `scaledMatrix Ad` is always semi-contractive. -/
theorem isSemiContractive_scaledMatrix (Ad : Matrix n n ℂ) :
    IsSemiContractive (scaledMatrix Ad) := by
  rw [isSemiContractive_iff_l2_opNorm_le_one, scaledMatrix_def, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (maxSingularValue_nonneg Ad),
    maxSingularValue_eq_l2_opNorm]
  by_cases h0 : ‖Ad‖ = 0 <;> simp [h0]

/-- For nonzero `Ad`, `‖scaledMatrix Ad‖ = 1`. -/
theorem norm_scaledMatrix_eq_one {Ad : Matrix n n ℂ} (hAd : Ad ≠ 0) : ‖scaledMatrix Ad‖ = 1 := by
  rw [scaledMatrix_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (maxSingularValue_nonneg Ad), maxSingularValue_eq_l2_opNorm]
  exact inv_mul_cancel₀ (norm_pos_iff.mpr hAd).ne'

/-- The scaled hypocontractivity index `hypocontractivityIndex (scaledMatrix Ad)` of `Ad` (used for
nonzero `Ad ≠ 0` whose `scaledMatrix Ad` is hypocontractive, defaulting to `0` otherwise). -/
def scaledHypocontractivityIndex (Ad : Matrix n n ℂ) : ℕ :=
  hypocontractivityIndex (scaledMatrix Ad)

theorem scaledHypocontractivityIndex_def (Ad : Matrix n n ℂ) :
    scaledHypocontractivityIndex Ad = hypocontractivityIndex (scaledMatrix Ad) := rfl

end DiscreteTimeDefs

/-! ### 2. Universal Kalman/Gramian/PBH Engine and Filtration Kernel Identity -/

section PBHBlockDef
variable {n : Type*} [DecidableEq n]

/-- Horizontal PBH block matrix $[\lambda I - C, D]$ of `(C, D)` at `lam : ℂ`. -/
def pbhBlockMatrix (C D : Matrix n n ℂ) (lam : ℂ) : Matrix n (Bool × n) ℂ :=
  fun i bq ↦ if bq.1 then D i bq.2 else (lam • (1 : Matrix n n ℂ) - C) i bq.2

theorem pbhBlockMatrix_def (C D : Matrix n n ℂ) (lam : ℂ) : pbhBlockMatrix C D lam =
    fun i bq ↦ if bq.1 then D i bq.2 else (lam • (1 : Matrix n n ℂ) - C) i bq.2 := rfl

@[simp, grind =] theorem pbhBlockMatrix_apply (C D : Matrix n n ℂ) (lam : ℂ) (i : n)
    (bq : Bool × n) : pbhBlockMatrix C D lam i bq =
      if bq.1 then D i bq.2 else (lam • (1 : Matrix n n ℂ) - C) i bq.2 := rfl

end PBHBlockDef

section RankLeftKerHelper
variable {n κ : Type*} [Fintype n] [Fintype κ]

private lemma rank_eq_card_iff_conjTranspose_mulVec_eq_zero (M : Matrix n κ ℂ) :
    M.rank = Fintype.card n ↔ ∀ v : n → ℂ, Mᴴ *ᵥ v = 0 → v = 0 := by
  rw [← rank_conjTranspose_of_field, rank_eq_card_iff_mulVec_injective, ← coe_mulVecLin,
    ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rfl

end RankLeftKerHelper

section KalmanGramianPBH
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Horizontal $m$-step Kalman block matrix $[D, C D, \dots, C^m D]$ of `(C, D)`. -/
def kalmanBlockMatrix (C D : Matrix n n ℂ) (m : ℕ) : Matrix n (Fin (m + 1) × n) ℂ :=
  fun i jq ↦ (C ^ (jq.1 : ℕ) * D) i jq.2

theorem kalmanBlockMatrix_def (C D : Matrix n n ℂ) (m : ℕ) :
    kalmanBlockMatrix C D m = fun i jq ↦ (C ^ (jq.1 : ℕ) * D) i jq.2 := rfl

@[simp, grind =] theorem kalmanBlockMatrix_apply (C D : Matrix n n ℂ) (m : ℕ) (i : n)
    (jq : Fin (m + 1) × n) : kalmanBlockMatrix C D m i jq = (C ^ (jq.1 : ℕ) * D) i jq.2 := rfl

/-- Finite-horizon Gramian sum $\sum_{j=0}^m C^j D (C^{\mathsf{H}})^j$ of `(C, D)`. -/
def kalmanGramianSum (C D : Matrix n n ℂ) (m : ℕ) : Matrix n n ℂ :=
  ∑ j ∈ Finset.range (m + 1), C ^ j * D * (Cᴴ) ^ j

theorem kalmanGramianSum_def (C D : Matrix n n ℂ) (m : ℕ) :
    kalmanGramianSum C D m = ∑ j ∈ Finset.range (m + 1), C ^ j * D * (Cᴴ) ^ j := rfl

@[simp, grind =] theorem kalmanGramianSum_zero (C D : Matrix n n ℂ) :
    kalmanGramianSum C D 0 = D := by simp [kalmanGramianSum]

/-- `hypocoercivityGram B m` is `kalmanGramianSum` for `(B_S, B_H)`. -/
theorem hypocoercivityGram_eq_kalmanGramianSum (B : Matrix n n ℂ) (m : ℕ) :
    hypocoercivityGram B m = kalmanGramianSum (skewAdjointPart ℝ B : Matrix n n ℂ)
      (selfAdjointPart ℝ B : Matrix n n ℂ) m := rfl

/-- `hypocontractivityGram Ad m` is `kalmanGramianSum` for `(Adᴴ, 1 - Adᴴ * Ad)`. -/
theorem hypocontractivityGram_eq_kalmanGramianSum (Ad : Matrix n n ℂ) (m : ℕ) :
    hypocontractivityGram Ad m = kalmanGramianSum Adᴴ (1 - Adᴴ * Ad) m := by
  simp [hypocontractivityGram_def, kalmanGramianSum_def]

private lemma conjTranspose_kalmanBlockMatrix_mulVec_eq_zero_iff (C D : Matrix n n ℂ) (m : ℕ)
    (v : n → ℂ) :
    (kalmanBlockMatrix C D m)ᴴ *ᵥ v = 0 ↔ ∀ j ≤ m, Dᴴ *ᵥ (((Cᴴ) ^ j) *ᵥ v) = 0 := by
  have happ (jq : Fin (m + 1) × n) :
      ((kalmanBlockMatrix C D m)ᴴ *ᵥ v) jq = (Dᴴ *ᵥ (((Cᴴ) ^ (jq.1 : ℕ)) *ᵥ v)) jq.2 := by
    rw [mulVec_mulVec, ← conjTranspose_pow, ← conjTranspose_mul]; rfl
  refine ⟨fun hv j hj ↦ ?_, fun hv ↦ ?_⟩
  · ext q; simpa [happ] using congrFun hv (⟨j, Nat.lt_succ_of_le hj⟩, q)
  · ext ⟨k, q⟩; rw [happ, hv k (Nat.le_of_lt_succ k.isLt)]; rfl

/-- Full-row-rank characterization of `kalmanBlockMatrix C D m` for Hermitian `D`. -/
theorem rank_kalmanBlockMatrix_eq_card_iff_of_isHermitian {C D : Matrix n n ℂ}
    (hD : D.IsHermitian) (m : ℕ) :
    (kalmanBlockMatrix C D m).rank = Fintype.card n ↔
      ∀ v : n → ℂ, (∀ j ≤ m, D *ᵥ (((Cᴴ) ^ j) *ᵥ v) = 0) → v = 0 := by
  rw [rank_eq_card_iff_conjTranspose_mulVec_eq_zero]
  simp_rw [conjTranspose_kalmanBlockMatrix_mulVec_eq_zero_iff, hD.eq]

/-- If `D` is positive semidefinite, then `kalmanGramianSum C D m` is positive semidefinite. -/
theorem posSemidef_kalmanGramianSum {C D : Matrix n n ℂ} (hD : D.PosSemidef) (m : ℕ) :
    (kalmanGramianSum C D m).PosSemidef := by
  induction m with
  | zero => simpa using hD
  | succ m ih =>
    rw [kalmanGramianSum_def, Finset.sum_range_succ, ← kalmanGramianSum_def, ← conjTranspose_pow]
    exact ih.add (hD.mul_mul_conjTranspose_same (C ^ (m + 1)))

/-- Kernel characterization of `(kalmanGramianSum C D m).PosDef` when `D` is positive
semidefinite. -/
theorem posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero {C D : Matrix n n ℂ}
    (hD : D.PosSemidef) (m : ℕ) :
    (kalmanGramianSum C D m).PosDef ↔
      ∀ v : n → ℂ, (∀ j ≤ m, D *ᵥ (((Cᴴ) ^ j) *ᵥ v) = 0) → v = 0 := by
  have hpsd := posSemidef_kalmanGramianSum (C := C) hD m
  have hsum_quad (v : n → ℂ) : star v ⬝ᵥ kalmanGramianSum C D m *ᵥ v =
      ∑ j ∈ Finset.range (m + 1), star (((Cᴴ) ^ j) *ᵥ v) ⬝ᵥ D *ᵥ (((Cᴴ) ^ j) *ᵥ v) := by
    rw [kalmanGramianSum_def, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    simp [conjTranspose_pow]
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v hv ↦ ?_, fun hker ↦ ⟨hpsd.isHermitian, fun v hv ↦ ?_⟩⟩
  · by_contra hv0; have hlt := hpos hv0
    rw [hsum_quad, Finset.sum_eq_zero fun j hj ↦ ?_] at hlt
    · exact lt_irrefl 0 hlt
    · rw [hv j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), dotProduct_zero]
  · refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg v) fun h0 ↦ hv (hker v fun j hj ↦ ?_)
    have hsum0 : ∑ k ∈ Finset.range (m + 1),
        star (((Cᴴ) ^ k) *ᵥ v) ⬝ᵥ D *ᵥ (((Cᴴ) ^ k) *ᵥ v) = 0 := by rw [← hsum_quad, h0]
    exact hD.dotProduct_mulVec_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ hD.dotProduct_mulVec_nonneg _)).mp hsum0 j
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Pointwise Kalman-Gramian equivalence: when `D` is positive semidefinite,
`(kalmanBlockMatrix C D m).rank = Fintype.card n ↔ (kalmanGramianSum C D m).PosDef`. -/
theorem rank_kalmanBlockMatrix_eq_card_iff_posDef_kalmanGramianSum {C D : Matrix n n ℂ}
    (hD : D.PosSemidef) (m : ℕ) :
    (kalmanBlockMatrix C D m).rank = Fintype.card n ↔ (kalmanGramianSum C D m).PosDef := by
  rw [rank_kalmanBlockMatrix_eq_card_iff_of_isHermitian hD.isHermitian,
    posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero hD]

/-- Equivalence of existence and equality of minimal horizons for the Kalman rank condition and
Gramian positive definiteness when `D` is positive semidefinite. -/
theorem lem_definiteness {C D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((∃ m : ℕ, (kalmanBlockMatrix C D m).rank = Fintype.card n) ↔
      (∃ m : ℕ, (kalmanGramianSum C D m).PosDef)) ∧
      sInf {m : ℕ | (kalmanBlockMatrix C D m).rank = Fintype.card n} =
        sInf {m : ℕ | (kalmanGramianSum C D m).PosDef} := by
  have hset : {m : ℕ | (kalmanBlockMatrix C D m).rank = Fintype.card n} =
      {m : ℕ | (kalmanGramianSum C D m).PosDef} :=
    Set.ext fun m ↦ rank_kalmanBlockMatrix_eq_card_iff_posDef_kalmanGramianSum hD m
  exact ⟨exists_congr fun m ↦ rank_kalmanBlockMatrix_eq_card_iff_posDef_kalmanGramianSum hD m,
    congrArg sInf hset⟩

private lemma conjTranspose_pbhBlockMatrix_mulVec_eq_zero_iff (C D : Matrix n n ℂ) (lam : ℂ)
    (v : n → ℂ) :
    (pbhBlockMatrix C D lam)ᴴ *ᵥ v = 0 ↔ Dᴴ *ᵥ v = 0 ∧ Cᴴ *ᵥ v = star lam • v := by
  have htrue (q : n) : ((pbhBlockMatrix C D lam)ᴴ *ᵥ v) (true, q) = (Dᴴ *ᵥ v) q := rfl
  have hfalse (q : n) : ((pbhBlockMatrix C D lam)ᴴ *ᵥ v) (false, q) =
      (((lam • (1 : Matrix n n ℂ) - C)ᴴ) *ᵥ v) q := rfl
  have hsub : ((lam • (1 : Matrix n n ℂ) - C)ᴴ) *ᵥ v = star lam • v - Cᴴ *ᵥ v := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mulVec, smul_mulVec,
      one_mulVec]
  refine ⟨fun hv ↦ ?_, fun ⟨hd, hc⟩ ↦ ?_⟩
  · have hd : Dᴴ *ᵥ v = 0 := by ext q; simpa [htrue] using congrFun hv (true, q)
    have hc : star lam • v - Cᴴ *ᵥ v = 0 := by
      rw [← hsub]; ext q; simpa [hfalse] using congrFun hv (false, q)
    exact ⟨hd, (sub_eq_zero.mp hc).symm⟩
  · ext ⟨b, q⟩; cases b
    · rw [hfalse, congrFun hsub q, Pi.sub_apply, hc, sub_self]; rfl
    · rw [htrue, hd]; rfl

/-- Full-row-rank characterization of `pbhBlockMatrix C D lam` for Hermitian `D`. -/
theorem rank_pbhBlockMatrix_eq_card_iff_of_isHermitian {C D : Matrix n n ℂ}
    (hD : D.IsHermitian) (lam : ℂ) :
    (pbhBlockMatrix C D lam).rank = Fintype.card n ↔
      ∀ v : n → ℂ, D *ᵥ v = 0 → Cᴴ *ᵥ v = star lam • v → v = 0 := by
  rw [rank_eq_card_iff_conjTranspose_mulVec_eq_zero]
  simp_rw [conjTranspose_pbhBlockMatrix_mulVec_eq_zero_iff, hD.eq, and_imp]

/-- Outside `spectrum ℂ C`, `pbhBlockMatrix C D lam` automatically has full row rank. -/
theorem rank_pbhBlockMatrix_eq_card_of_notMem_spectrum {C : Matrix n n ℂ} (D : Matrix n n ℂ)
    {lam : ℂ} (hlam : lam ∉ spectrum ℂ C) :
    (pbhBlockMatrix C D lam).rank = Fintype.card n := by
  rw [rank_eq_card_iff_conjTranspose_mulVec_eq_zero]; intro v hv
  obtain ⟨_, hc⟩ := (conjTranspose_pbhBlockMatrix_mulVec_eq_zero_iff C D lam v).mp hv
  have hunit : IsUnit (lam • (1 : Matrix n n ℂ) - C) := by
    rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hlam
  apply mulVec_injective_of_isUnit hunit.star
  rw [mulVec_zero, Matrix.star_eq_conjTranspose, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_one, sub_mulVec, smul_mulVec, one_mulVec, hc, sub_self]

/-- Cayley-Hamilton horizon reduction for positive-semidefinite `D`. -/
theorem exists_posDef_kalmanGramianSum_iff_card_sub_one {C D : Matrix n n ℂ}
    (hD : D.PosSemidef) :
    (∃ m : ℕ, (kalmanGramianSum C D m).PosDef) ↔
      (kalmanGramianSum C D (Fintype.card n - 1)).PosDef := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ⟨Fintype.card n - 1, h⟩⟩
  rw [posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero hD] at hm ⊢
  intro v hv
  have hu : v ∈ unobservableSubmoduleUpTo (Cᴴ) D (Fintype.card n - 1 + 1) :=
    mem_unobservableSubmoduleUpTo_iff.mpr fun k hk ↦ by
      rw [← mulVec_mulVec]; exact hv k (Nat.le_of_lt_succ hk)
  rw [unobservableSubmoduleUpTo_eq_of_card_le (by omega), mem_unobservableSubmodule_iff] at hu
  exact hm v fun j _ ↦ by simpa [← mulVec_mulVec] using hu j

/-- Universal Cayley-Hamilton bound `sInf {m | (kalmanGramianSum C D m).PosDef} ≤ |n| - 1`. -/
theorem sInf_posDef_kalmanGramianSum_le_card_sub_one {C D : Matrix n n ℂ} (hD : D.PosSemidef) :
    sInf {m : ℕ | (kalmanGramianSum C D m).PosDef} ≤ Fintype.card n - 1 := by
  by_cases h : ∃ m : ℕ, (kalmanGramianSum C D m).PosDef
  · exact Nat.sInf_le ((exists_posDef_kalmanGramianSum_iff_card_sub_one hD).mp h)
  · have hemp : {m : ℕ | (kalmanGramianSum C D m).PosDef} = ∅ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hm ↦ h ⟨m, hm⟩
    simp [hemp]

/-- Five-way Kalman / Gramian / PBH equivalence for `(C, D)` with `D.PosSemidef`:
1. `∃ m : ℕ, (kalmanBlockMatrix C D m).rank = Fintype.card n`;
2. `∃ m : ℕ, (kalmanGramianSum C D m).PosDef`;
3. `¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧ Cᴴ *ᵥ v = lam • v ∧ D *ᵥ v = 0`;
4. `∀ lam : ℂ, (pbhBlockMatrix C D lam).rank = Fintype.card n`;
5. `∀ lam ∈ spectrum ℂ C, (pbhBlockMatrix C D lam).rank = Fintype.card n`. -/
theorem kalman_gramian_pbh_tfae {C D : Matrix n n ℂ} (hD : D.PosSemidef) :
    List.TFAE
      [∃ m : ℕ, (kalmanBlockMatrix C D m).rank = Fintype.card n,
       ∃ m : ℕ, (kalmanGramianSum C D m).PosDef,
       ¬ ∃ (lam : ℂ) (v : n → ℂ), v ≠ 0 ∧ Cᴴ *ᵥ v = lam • v ∧ D *ᵥ v = 0,
       ∀ lam : ℂ, (pbhBlockMatrix C D lam).rank = Fintype.card n,
       ∀ lam ∈ spectrum ℂ C, (pbhBlockMatrix C D lam).rank = Fintype.card n] := by
  classical
  tfae_have 1 ↔ 2 := (lem_definiteness hD).1
  tfae_have 2 ↔ 3 := by
    rw [exists_posDef_kalmanGramianSum_iff_card_sub_one hD,
      posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero hD]
    have hbot : (∀ v : n → ℂ,
          (∀ j ≤ Fintype.card n - 1, D *ᵥ (((Cᴴ) ^ j) *ᵥ v) = 0) → v = 0) ↔
        unobservableSubmodule (Cᴴ) D = ⊥ := by
      have hcard : Fintype.card n ≤ Fintype.card n - 1 + 1 := by omega
      rw [← unobservableSubmoduleUpTo_eq_of_card_le hcard, Submodule.eq_bot_iff]
      refine ⟨fun h v hv ↦ h v fun j hj ↦ ?_, fun h v hv ↦ h v ?_⟩
      · simpa [← mulVec_mulVec] using
          mem_unobservableSubmoduleUpTo_iff.mp hv j (Nat.lt_succ_of_le hj)
      · exact mem_unobservableSubmoduleUpTo_iff.mpr fun j hj ↦ by
          simpa [← mulVec_mulVec] using hv j (Nat.le_of_lt_succ hj)
    rw [hbot]
    refine ⟨fun hbot ⟨lam, v, hv_ne, hCv, hDv⟩ ↦ hv_ne ?_, fun hno ↦ ?_⟩
    · have hv_mem : v ∈ unobservableSubmodule (Cᴴ) D :=
        mem_unobservableSubmodule_iff.mpr fun k ↦ by
          have hpow : ((Cᴴ) ^ k) *ᵥ v = (lam ^ k) • v := by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hCv, smul_smul, pow_succ]
          rw [← mulVec_mulVec, hpow, mulVec_smul, hDv, smul_zero]
      rwa [hbot, Submodule.mem_bot] at hv_mem
    · by_contra hne_bot
      let U := unobservableSubmodule (Cᴴ) D
      have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hne_bot
      let T : Module.End ℂ U := Cᴴ.mulVecLin.restrict fun x hx ↦
        map_mulVecLin_unobservableSubmodule_le (Cᴴ) D ⟨x, hx, rfl⟩
      obtain ⟨lam, hlam⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ T
      obtain ⟨u, hu⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hlam).exists_hasEigenvector
      exact hno ⟨lam, u, fun h0 ↦ hu.2 (Subtype.ext h0),
        by simpa [T] using congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu.1),
        by simpa using (mem_unobservableSubmodule_iff.mp u.2) 0⟩
  tfae_have 3 ↔ 4 := by
    simp_rw [rank_pbhBlockMatrix_eq_card_iff_of_isHermitian hD.isHermitian]
    exact ⟨fun hno lam v hDv hCv ↦ by by_contra hv; exact hno ⟨star lam, v, hv, hCv, hDv⟩,
      fun hall ⟨lam, v, hv_ne, hCv, hDv⟩ ↦ hv_ne (hall (star lam) v hDv (by simpa using hCv))⟩
  tfae_have 4 ↔ 5 :=
    ⟨fun h lam _ ↦ h lam, fun h lam ↦
      if hmem : lam ∈ spectrum ℂ C then h lam hmem
      else rank_pbhBlockMatrix_eq_card_of_notMem_spectrum D hmem⟩
  tfae_finish

/-- General filtration transfer: if `Y *ᵥ w = X *ᵥ w` whenever `D *ᵥ w = 0`, then `X`-power
annihilation under `D` up to horizon `m` implies `Y`-power annihilation up to horizon `m`. -/
theorem forall_le_mulVec_pow_imp_of_mulVec_eq {X Y D : Matrix n n ℂ}
    (hXY : ∀ w : n → ℂ, D *ᵥ w = 0 → Y *ᵥ w = X *ᵥ w) {m : ℕ} {v : n → ℂ}
    (hv : ∀ j ≤ m, D *ᵥ ((X ^ j) *ᵥ v) = 0) : ∀ j ≤ m, D *ᵥ ((Y ^ j) *ᵥ v) = 0 := by
  have heq : ∀ j ≤ m, (Y ^ j) *ᵥ v = (X ^ j) *ᵥ v := fun j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; have hj' : j ≤ m := Nat.le_of_succ_le hj
      rw [pow_succ', ← mulVec_mulVec, ih hj', hXY _ (hv j hj'), mulVec_mulVec, ← pow_succ']
  intro j hj; rw [heq j hj]; exact hv j hj

/-- Filtration kernel equivalence: `B_H (B_S^j v) = 0` for all `j ≤ m` iff `B_H (B^j v) = 0` for
all `j ≤ m`. -/
theorem forall_le_selfAdjointPart_mulVec_skewAdjointPart_pow_eq_zero_iff
    (B : Matrix n n ℂ) (m : ℕ) (v : n → ℂ) :
    (∀ j ≤ m, (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ
        (((skewAdjointPart ℝ B : Matrix n n ℂ) ^ j) *ᵥ v) = 0) ↔
      (∀ j ≤ m, (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ ((B ^ j) *ᵥ v) = 0) := by
  have hadd := StarModule.selfAdjointPart_add_skewAdjointPart ℝ B
  refine ⟨forall_le_mulVec_pow_imp_of_mulVec_eq fun w hw ↦ ?_,
    forall_le_mulVec_pow_imp_of_mulVec_eq fun w hw ↦ ?_⟩
  · conv_lhs => rw [← hadd]
    rw [add_mulVec, hw, zero_add]
  · rw [eq_sub_of_add_eq' hadd, sub_mulVec, hw, sub_zero]

/-- For accretive `B`, `(hypocoercivityGram B m).PosDef` iff no nonzero `v` satisfies
`B_H (B_S^j v) = 0` for all `j ≤ m`. -/
theorem posDef_hypocoercivityGram_iff_forall_skewAdjointPart {B : Matrix n n ℂ}
    (hB : B.IsAccretive) (m : ℕ) :
    (hypocoercivityGram B m).PosDef ↔ ∀ v : n → ℂ,
      (∀ j ≤ m, (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ
        (((skewAdjointPart ℝ B : Matrix n n ℂ) ^ j) *ᵥ v) = 0) → v = 0 := by
  rw [hypocoercivityGram_eq_kalmanGramianSum,
    posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero
      (isAccretive_iff_posSemidef_selfAdjointPart.mp hB)]
  have hsign (j : ℕ) (v : n → ℂ) :
      (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ
          ((((skewAdjointPart ℝ B : Matrix n n ℂ)ᴴ) ^ j) *ᵥ v) = 0 ↔
        (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ
          (((skewAdjointPart ℝ B : Matrix n n ℂ) ^ j) *ᵥ v) = 0 := by
    have hneg : -(skewAdjointPart ℝ B : Matrix n n ℂ) =
        (-1 : ℂ) • (skewAdjointPart ℝ B : Matrix n n ℂ) := by simp
    rw [conjTranspose_skewAdjointPart, hneg, smul_pow, smul_mulVec, mulVec_smul,
      smul_eq_zero_iff_right (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero))]
  simp_rw [hsign]

/-- For accretive `B`, `(hypocoercivityGram B m).PosDef` iff no nonzero `v` satisfies
`B_H (B^j v) = 0` for all `j ≤ m`. -/
theorem posDef_hypocoercivityGram_iff_forall_pow {B : Matrix n n ℂ}
    (hB : B.IsAccretive) (m : ℕ) :
    (hypocoercivityGram B m).PosDef ↔ ∀ v : n → ℂ,
      (∀ j ≤ m, (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ ((B ^ j) *ᵥ v) = 0) → v = 0 := by
  rw [posDef_hypocoercivityGram_iff_forall_skewAdjointPart hB]
  simp_rw [forall_le_selfAdjointPart_mulVec_skewAdjointPart_pow_eq_zero_iff]

/-- For semi-contractive `Ad`, `(hypocontractivityGram Ad m).PosDef` iff no nonzero `v` satisfies
`(1 - Adᴴ * Ad) *ᵥ (Ad ^ j *ᵥ v) = 0` for all `j ≤ m`. -/
theorem posDef_hypocontractivityGram_iff_forall_pow {Ad : Matrix n n ℂ}
    (hAd : IsSemiContractive Ad) (m : ℕ) :
    (hypocontractivityGram Ad m).PosDef ↔
      ∀ v : n → ℂ, (∀ j ≤ m, (1 - Adᴴ * Ad) *ᵥ ((Ad ^ j) *ᵥ v) = 0) → v = 0 := by
  rw [hypocontractivityGram_eq_kalmanGramianSum,
    posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero
      (isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hAd),
    conjTranspose_conjTranspose]

private lemma rank_pow_mul_le {C D : Matrix n n ℂ} (k : ℕ) : (C ^ k * D).rank ≤ D.rank :=
  Matrix.rank_mul_le_right (C ^ k) D

/-- If `(kalmanGramianSum C D m).PosDef` with `D.PosSemidef`, then `|n| ≤ (m + 1) * D.rank` (and
when `[Nonempty n]`, `0 < D.rank` and `(n - D.rank) / D.rank ≤ m`). -/
theorem card_le_succ_mul_rank_of_posDef_kalmanGramianSum {C D : Matrix n n ℂ}
    (hD : D.PosSemidef) {m : ℕ} (hpos : (kalmanGramianSum C D m).PosDef) :
    Fintype.card n ≤ (m + 1) * D.rank := by
  have hfull : (kalmanBlockMatrix C D m).rank = Fintype.card n :=
    (rank_kalmanBlockMatrix_eq_card_iff_posDef_kalmanGramianSum hD m).mpr hpos
  let f := (kalmanBlockMatrix C D m).mulVecLin
  have hrange : LinearMap.range f =
      ⨆ j ∈ (Finset.univ : Finset (Fin (m + 1))),
        LinearMap.range ((C ^ (j : ℕ) * D).mulVecLin) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hx : f x = ∑ j : Fin (m + 1), (C ^ (j : ℕ) * D).mulVecLin (fun q ↦ x (j, q)) := by
        ext i
        change (kalmanBlockMatrix C D m *ᵥ x) i =
          (∑ j : Fin (m + 1), (C ^ (j : ℕ) * D) *ᵥ fun q ↦ x (j, q)) i
        simp only [mulVec, dotProduct, Fintype.sum_prod_type, kalmanBlockMatrix_apply,
          Finset.sum_apply]
      rw [hx]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_univ j)
          ⟨fun q ↦ x (j, q), rfl⟩)
    · refine iSup₂_le fun j _ ↦ ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨fun jq ↦ if jq.1 = j then x jq.2 else 0, ?_⟩
      ext i
      change (kalmanBlockMatrix C D m *ᵥ fun jq ↦ if jq.1 = j then x jq.2 else 0) i =
        ((C ^ (j : ℕ) * D) *ᵥ x) i
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, kalmanBlockMatrix_apply, mul_ite,
        mul_zero]
      simp
  have hfin_range : Module.finrank ℂ (LinearMap.range f) = Fintype.card n := by
    change (kalmanBlockMatrix C D m).rank = Fintype.card n; exact hfull
  have hfin_biSup : ∀ (s : Finset (Fin (m + 1))) (F : Fin (m + 1) → Submodule ℂ (n → ℂ)),
      Module.finrank ℂ (↥(⨆ j ∈ s, F j : Submodule ℂ (n → ℂ))) ≤
        ∑ j ∈ s, Module.finrank ℂ (F j) := by
    intro s F
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hsup : Module.finrank ℂ (↥(F a ⊔ ⨆ j ∈ s, F j)) ≤
          Module.finrank ℂ (F a) + Module.finrank ℂ (↥(⨆ j ∈ s, F j)) := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (F a) (⨆ j ∈ s, F j)
        omega
      exact hsup.trans (Nat.add_le_add_left ih _)
  have hle_sum : Module.finrank ℂ (LinearMap.range f) ≤
      ∑ j : Fin (m + 1), Module.finrank ℂ (LinearMap.range ((C ^ (j : ℕ) * D).mulVecLin)) := by
    rw [hrange]
    exact hfin_biSup Finset.univ _
  have hterm : ∀ j : Fin (m + 1),
      Module.finrank ℂ (LinearMap.range ((C ^ (j : ℕ) * D).mulVecLin)) ≤ D.rank := fun j ↦
    rank_pow_mul_le (j : ℕ)
  calc Fintype.card n = Module.finrank ℂ (LinearMap.range f) := hfin_range.symm
    _ ≤ ∑ _j : Fin (m + 1), D.rank := hle_sum.trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = (m + 1) * D.rank := by simp

end KalmanGramianPBH

end Papers.arxiv_2204_13033

end
