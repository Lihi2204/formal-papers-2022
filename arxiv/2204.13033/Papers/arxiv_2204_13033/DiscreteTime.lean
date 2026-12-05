module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v2), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2204_13033.PolarDecomposition

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Discrete-Time Dynamical Stability, Spectral Radius, Singular-Value Bounds, and Stein Theory

Discrete-time linear dynamical stability, spectral radius characterizations, discrete-time Lyapunov
(Stein) infinite-series theory, singular-value bounds on eigenvalues, and the `2 × 2` parameter
family separating Lyapunov stability from semi-contractivity from Section 3 of `arXiv:2204.13033v2`
(`AAM-2022-HCIndex_rev.tex`), proved under standard Lean axioms (and re-exporting
`Papers.arxiv_2204_13033.PolarDecomposition` for the full Section 3 polar decomposition,
Kalman/PBH, and transient power-norm theory):

1. **Discrete-time stability, spectral radius, and the Stein equation**: real spectral radius
   `matrixSpectralRadius`, equivalence of asymptotic stability with hypocontractivity and
   `matrixSpectralRadius Ad < 1`, spectral characterization of Lyapunov stability via modulus-one
   semisimplicity, and the discrete-time Lyapunov (Stein) infinite series `discreteLyapunovSeries`
   with positive-definite solvability and uniqueness equivalences.
2. **Stability vs. semi-contractivity and extremal singular-value bounds**: the `2 × 2` parameter
   family `exampleDiscreteMatrix` separating Lyapunov stability from semi-contractivity, and two-
   sided singular-value bounds on the eigenvalues of `Ad` (`prop_ev_sv`).

## Main declarations

- Stability, spectral radius, and Stein equation:
  `matrixSpectralRadius`, `isGreatest_image_norm_spectrum_matrixSpectralRadius`,
  `ennreal_ofReal_matrixSpectralRadius_eq_spectralRadius`,
  `isHypocontractive_iff_spectralRadius_lt_one`, `isAsymptoticallyStableDDE_iff_isHypocontractive`,
  `isHypocontractive_iff_matrixSpectralRadius_lt_one`,
  `isAsymptoticallyStableDDE_iff_matrixSpectralRadius_lt_one`,
  `norm_le_one_of_isLyapunovStableDDE`, `isLyapunovStableDDE_iff_norm_le_one_and_semisimple`,
  `discreteLyapunovSeries`, `IsHypocontractive.summable_discreteLyapunovSeries`,
  `IsHypocontractive.hasSum_discreteLyapunovSeries`,
  `IsHypocontractive.posDef_discreteLyapunovSeries`, `IsHypocontractive.discreteLyapunov_equation`,
  `IsHypocontractive.eq_discreteLyapunovSeries_of_eq`,
  `isAsymptoticallyStableDDE_iff_forall_posDef_discreteLyapunov`,
  `isAsymptoticallyStableDDE_iff_exists_posDef_discreteLyapunov`.
- Stability vs. semi-contractivity example and extremal singular-value eigenvalue bounds:
  `exampleDiscreteMatrix`, `spectrum_exampleDiscreteMatrix`,
  `isLyapunovStableDDE_exampleDiscreteMatrix_iff`, `maxSingularValue_exampleDiscreteMatrix`,
  `inv_sqrt_three_add_sqrt_eight_lt_half`, `isSemiContractive_exampleDiscreteMatrix_iff`,
  `prop_ev_sv`.

## Source correspondence

- `arXiv:2204.13033v2`, `\eqref{DS:A}`, `\eqref{discrete:Lyapunov}`,
  `\eqref{discrete:Lyapunov:solution}`:
  `matrixSpectralRadius`, `isAsymptoticallyStableDDE_iff_isHypocontractive`,
  `isLyapunovStableDDE_iff_norm_le_one_and_semisimple`, `discreteLyapunovSeries`,
  `isAsymptoticallyStableDDE_iff_forall_posDef_discreteLyapunov`.
- `\eqref{mAd:lambda}`, `\label{prop:EV+SV}`:
  `exampleDiscreteMatrix`, `isLyapunovStableDDE_exampleDiscreteMatrix_iff`,
  `maxSingularValue_exampleDiscreteMatrix`, `isSemiContractive_exampleDiscreteMatrix_iff`,
  `prop_ev_sv`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Topology MatrixOrder

/-! ### 1. Discrete-Time Stability, Spectral Radius, and the Stein Equation -/

section DiscreteStabilityAndStein
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real-valued spectral radius `sup {‖λ‖ | λ ∈ spectrum ℂ Ad}` of a square complex matrix. -/
def matrixSpectralRadius (Ad : Matrix n n ℂ) : ℝ := sSup (norm '' spectrum ℂ Ad)

theorem matrixSpectralRadius_def (Ad : Matrix n n ℂ) :
    matrixSpectralRadius Ad = sSup (norm '' spectrum ℂ Ad) := rfl

/-- `matrixSpectralRadius Ad` is always non-negative. -/
theorem matrixSpectralRadius_nonneg (Ad : Matrix n n ℂ) : 0 ≤ matrixSpectralRadius Ad := by
  rw [matrixSpectralRadius_def]
  exact Real.sSup_nonneg <| by rintro _ ⟨μ, _, rfl⟩; exact norm_nonneg μ

/-- On a nonempty index type, `matrixSpectralRadius Ad` is the greatest modulus in
`spectrum ℂ Ad`. -/
theorem isGreatest_image_norm_spectrum_matrixSpectralRadius [Nonempty n] (Ad : Matrix n n ℂ) :
    IsGreatest (norm '' spectrum ℂ Ad) (matrixSpectralRadius Ad) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hK : IsCompact (norm '' spectrum ℂ Ad) := (spectrum.isCompact Ad).image continuous_norm
  have hne : (norm '' spectrum ℂ Ad).Nonempty :=
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ Ad).image norm
  exact ⟨hK.sSup_mem hne, fun _ hx ↦ le_csSup hK.bddAbove hx⟩

/-- On a nonempty index type, `ENNReal.ofReal (matrixSpectralRadius Ad)` agrees with
`spectralRadius ℂ Ad`. -/
theorem ennreal_ofReal_matrixSpectralRadius_eq_spectralRadius [Nonempty n] (Ad : Matrix n n ℂ) :
    ENNReal.ofReal (matrixSpectralRadius Ad) = spectralRadius ℂ Ad := by
  obtain ⟨⟨μ₀, hμ₀, hmax⟩, hle⟩ := isGreatest_image_norm_spectrum_matrixSpectralRadius Ad
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm ?_ (iSup₂_le fun μ hμ ↦ ?_)
  · rw [← hmax, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ Ad) ↦ (‖k‖₊ : ENNReal)) μ₀ hμ₀
  · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (hle ⟨μ, hμ, rfl⟩)

/-- `Ad` is hypocontractive if and only if `spectralRadius ℂ Ad < 1`. -/
theorem isHypocontractive_iff_spectralRadius_lt_one {Ad : Matrix n n ℂ} :
    IsHypocontractive Ad ↔ spectralRadius ℂ Ad < 1 := by
  rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one, isHypocontractive_iff]
  simp_rw [mem_spectrum_iff_exists_mulVec_eq_smul]
  exact ⟨fun h μ v hv hAv ↦ h μ ⟨v, hv, hAv⟩, fun h μ ⟨v, hv, hAv⟩ ↦ h μ v hv hAv⟩

/-- A discrete-time system `x_{k+1} = Ad x_k` is asymptotically stable iff `Ad` is
hypocontractive. -/
theorem isAsymptoticallyStableDDE_iff_isHypocontractive {Ad : Matrix n n ℂ} :
    IsAsymptoticallyStableDDE Ad ↔ IsHypocontractive Ad := by
  rw [isAsymptoticallyStableDDE_iff_tendsto_pow_zero,
    tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one,
    isHypocontractive_iff_spectralRadius_lt_one]

/-- On a nonempty index type, `Ad` is hypocontractive iff `matrixSpectralRadius Ad < 1`. -/
theorem isHypocontractive_iff_matrixSpectralRadius_lt_one [Nonempty n] {Ad : Matrix n n ℂ} :
    IsHypocontractive Ad ↔ matrixSpectralRadius Ad < 1 := by
  rw [isHypocontractive_iff_spectralRadius_lt_one,
    ← ennreal_ofReal_matrixSpectralRadius_eq_spectralRadius, ENNReal.ofReal_lt_one]

/-- On a nonempty index type, the discrete-time system `x_{k+1} = Ad x_k` is asymptotically stable
iff `matrixSpectralRadius Ad < 1`. -/
theorem isAsymptoticallyStableDDE_iff_matrixSpectralRadius_lt_one [Nonempty n]
    {Ad : Matrix n n ℂ} :
    IsAsymptoticallyStableDDE Ad ↔ matrixSpectralRadius Ad < 1 :=
  isAsymptoticallyStableDDE_iff_isHypocontractive.trans
    isHypocontractive_iff_matrixSpectralRadius_lt_one

private lemma pow_mulVec_of_mulVec_eq_smul {Ad : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ}
    (hAv : Ad *ᵥ v = μ • v) (k : ℕ) : (Ad ^ k) *ᵥ v = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, pow_succ]

/-- Every eigenvalue of a discrete-time Lyapunov-stable matrix has modulus at most `1`. -/
theorem norm_le_one_of_isLyapunovStableDDE {Ad : Matrix n n ℂ} (hAd : IsLyapunovStableDDE Ad)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ Ad) : ‖μ‖ ≤ 1 := by
  obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let x₀ : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx₀ : 0 < ‖x₀‖ := norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (hAd x₀)
  by_contra! hgt
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt hgt) (B / ‖x₀‖ + 1)).exists
  have hnorm : ‖toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) x₀‖ = ‖μ‖ ^ k * ‖x₀‖ := by
    have heq : toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) x₀ = (μ ^ k) • x₀ := by
      apply WithLp.ofLp_injective 2; exact pow_mulVec_of_mulVec_eq_smul hAv k
    rw [heq, norm_smul, norm_pow]
  have hle : ‖μ‖ ^ k * ‖x₀‖ ≤ B := hnorm ▸ hB _ ⟨k, rfl⟩
  have hlt : B / ‖x₀‖ < ‖μ‖ ^ k := by linarith
  linarith [(div_lt_iff₀ hx₀).mp hlt]

private lemma mulVec_sub_smul_one_eq_zero_iff {Ad : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} :
    (Ad - μ • (1 : Matrix n n ℂ)) *ᵥ v = 0 ↔ Ad *ᵥ v = μ • v := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

private lemma ker_pow_sub_smul_le_of_sq_eq {Ad : Matrix n n ℂ} {μ : ℂ}
    (hsq : LinearMap.ker (((Ad - μ • (1 : Matrix n n ℂ)) ^ 2).mulVecLin) =
      LinearMap.ker ((Ad - μ • (1 : Matrix n n ℂ)).mulVecLin)) :
    ∀ r : ℕ, 1 ≤ r → LinearMap.ker (((Ad - μ • (1 : Matrix n n ℂ)) ^ r).mulVecLin) ≤
      LinearMap.ker ((Ad - μ • (1 : Matrix n n ℂ)).mulVecLin)
  | 0, hr => absurd hr (Nat.not_succ_le_zero 0)
  | 1, _ => by rw [pow_one]
  | r + 2, _ => fun v hv ↦ by
    have h1 : (Ad - μ • (1 : Matrix n n ℂ)) *ᵥ v ∈
        LinearMap.ker (((Ad - μ • (1 : Matrix n n ℂ)) ^ (r + 1)).mulVecLin) := by
      change ((Ad - μ • 1) ^ (r + 1)) *ᵥ ((Ad - μ • 1) *ᵥ v) = 0
      rwa [mulVec_mulVec, ← pow_succ]
    have h2 : v ∈ LinearMap.ker (((Ad - μ • (1 : Matrix n n ℂ)) ^ 2).mulVecLin) := by
      have hw := ker_pow_sub_smul_le_of_sq_eq hsq (r + 1) (Nat.succ_pos r) h1
      change ((Ad - μ • 1) ^ 2) *ᵥ v = 0
      rwa [sq, ← mulVec_mulVec]
    exact hsq ▸ h2

private lemma exists_orbit_bound_of_norm_lt_one {Ad : Matrix n n ℂ} {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ∀ (r : ℕ) (v : n → ℂ), ((Ad - μ • (1 : Matrix n n ℂ)) ^ r) *ᵥ v = 0 →
      ∃ B : ℝ, ∀ k : ℕ, ‖toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) (WithLp.toLp 2 v)‖ ≤ B
  | 0, v, hv => ⟨0, fun k ↦ by
    have hv0 : v = 0 := by simpa using hv
    simp [hv0]⟩
  | r + 1, v, hv => by
    let w : n → ℂ := (Ad - μ • (1 : Matrix n n ℂ)) *ᵥ v
    have hw : ((Ad - μ • (1 : Matrix n n ℂ)) ^ r) *ᵥ w = 0 := by
      dsimp only [w]; rwa [mulVec_mulVec, ← pow_succ]
    obtain ⟨M₀, hM₀⟩ := exists_orbit_bound_of_norm_lt_one hμ r w hw
    let M : ℝ := max 0 M₀
    let x : ℕ → EuclideanSpace ℂ n := fun k ↦ toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) (WithLp.toLp 2 v)
    let y : ℕ → EuclideanSpace ℂ n := fun k ↦ toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) (WithLp.toLp 2 w)
    have hstep (k : ℕ) : x (k + 1) = μ • x k + y k := by
      apply WithLp.ofLp_injective 2
      change (Ad ^ (k + 1)) *ᵥ v = μ • ((Ad ^ k) *ᵥ v) + (Ad ^ k) *ᵥ ((Ad - μ • 1) *ᵥ v)
      rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_succ, sub_mulVec,
        smul_mulVec, add_sub_cancel]
    have hpos : 0 < 1 - ‖μ‖ := sub_pos.mpr hμ
    let B : ℝ := max ‖x 0‖ (M / (1 - ‖μ‖))
    have hM_le : M ≤ B * (1 - ‖μ‖) := (div_le_iff₀ hpos).mp (le_max_right _ _)
    refine ⟨B, fun k ↦ ?_⟩
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      have hy : ‖y k‖ ≤ M := (hM₀ k).trans (le_max_right 0 M₀)
      calc ‖x (k + 1)‖ = ‖μ • x k + y k‖ := by rw [hstep k]
        _ ≤ ‖μ • x k‖ + ‖y k‖ := norm_add_le _ _
        _ = ‖μ‖ * ‖x k‖ + ‖y k‖ := by rw [norm_smul]
        _ ≤ ‖μ‖ * B + B * (1 - ‖μ‖) :=
            add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg μ)) (hy.trans hM_le)
        _ = B := by ring

/-- Spectral characterization of discrete-time Lyapunov stability: `Ad` is Lyapunov stable iff all
eigenvalues have modulus at most `1` and all eigenvalues of modulus `1` are semisimple. -/
theorem isLyapunovStableDDE_iff_norm_le_one_and_semisimple {Ad : Matrix n n ℂ} :
    IsLyapunovStableDDE Ad ↔ (∀ μ ∈ spectrum ℂ Ad, ‖μ‖ ≤ 1) ∧
      (∀ μ ∈ spectrum ℂ Ad, ‖μ‖ = 1 →
        LinearMap.ker (((Ad - μ • (1 : Matrix n n ℂ)) ^ 2).mulVecLin) =
          LinearMap.ker ((Ad - μ • (1 : Matrix n n ℂ)).mulVecLin)) := by
  refine ⟨fun hAd ↦ ⟨fun _ hμ ↦ norm_le_one_of_isLyapunovStableDDE hAd hμ, fun μ _ hμ1 ↦ ?_⟩,
    fun ⟨hle, hsemi⟩ ↦ ?_⟩
  · refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_
    · let w : n → ℂ := (Ad - μ • (1 : Matrix n n ℂ)) *ᵥ v
      change w = 0
      have hw_ker : (Ad - μ • (1 : Matrix n n ℂ)) *ᵥ w = 0 := by
        dsimp only [w]; rwa [mulVec_mulVec, ← sq]
      have hAw : Ad *ᵥ w = μ • w := mulVec_sub_smul_one_eq_zero_iff.mp hw_ker
      have hAv : Ad *ᵥ v = μ • v + w := by
        dsimp only [w]; rw [sub_mulVec, smul_mulVec, one_mulVec, add_sub_cancel]
      have hpow : ∀ k : ℕ, (Ad ^ (k + 1)) *ᵥ v =
          (μ ^ (k + 1)) • v + (((k + 1 : ℕ) : ℂ) * μ ^ k) • w := fun k ↦ by
        induction k with
        | zero => simpa using hAv
        | succ k ih =>
          rw [pow_succ' Ad (k + 1), ← mulVec_mulVec, ih, mulVec_add, mulVec_smul, mulVec_smul,
            hAv, hAw, smul_add, smul_smul, smul_smul, pow_succ μ (k + 1), add_assoc]
          congr 1; rw [← add_smul]; congr 1; push_cast; ring
      let vE : EuclideanSpace ℂ n := WithLp.toLp 2 v
      let wE : EuclideanSpace ℂ n := WithLp.toLp 2 w
      obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (hAd vE)
      by_contra hw_ne
      have hw_pos : 0 < ‖wE‖ := norm_pos_iff.mpr fun h0 ↦ hw_ne (congrArg WithLp.ofLp h0)
      obtain ⟨k, hk⟩ := exists_nat_gt ((B + ‖vE‖) / ‖wE‖)
      have hident : (((k + 1 : ℕ) : ℂ) * μ ^ k) • wE =
          toEuclideanCLM (𝕜 := ℂ) (Ad ^ (k + 1)) vE - (μ ^ (k + 1)) • vE := by
        apply WithLp.ofLp_injective 2
        change (((k + 1 : ℕ) : ℂ) * μ ^ k) • w = (Ad ^ (k + 1)) *ᵥ v - (μ ^ (k + 1)) • v
        rw [hpow k, add_sub_cancel_left]
      have hnorm_lhs : ‖(((k + 1 : ℕ) : ℂ) * μ ^ k) • wE‖ = (k + 1 : ℝ) * ‖wE‖ := by
        rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, hμ1, one_pow, mul_one]; push_cast
        rfl
      have hnorm_rhs : ‖toEuclideanCLM (𝕜 := ℂ) (Ad ^ (k + 1)) vE - (μ ^ (k + 1)) • vE‖ ≤
          B + ‖vE‖ :=
        (norm_sub_le _ _).trans <| add_le_add (hB _ ⟨k + 1, rfl⟩)
          (by rw [norm_smul, norm_pow, hμ1, one_pow, one_mul])
      have hbound : (k + 1 : ℝ) * ‖wE‖ ≤ B + ‖vE‖ := by rw [← hnorm_lhs, hident]; exact hnorm_rhs
      linarith [(div_lt_iff₀ hw_pos).mp hk]
    · change ((Ad - μ • 1) ^ 2) *ᵥ v = 0
      have hv0 : (Ad - μ • 1) *ᵥ v = 0 := hv
      rw [sq, ← mulVec_mulVec, hv0, mulVec_zero]
  · let P : (n → ℂ) → Prop := fun v ↦ Bornology.IsBounded
      (Set.range fun k : ℕ ↦ toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) (WithLp.toLp 2 v))
    let S : Submodule ℂ (n → ℂ) :=
      { carrier := {v | P v}
        zero_mem' := by
          change P 0
          exact isBounded_iff_forall_norm_le.mpr ⟨0, by rintro _ ⟨k, rfl⟩; simp⟩
        add_mem' := fun {u v} hu hv ↦ by
          change P u at hu; change P v at hv; change P (u + v)
          obtain ⟨Cu, hCu⟩ := isBounded_iff_forall_norm_le.mp hu
          obtain ⟨Cv, hCv⟩ := isBounded_iff_forall_norm_le.mp hv
          refine isBounded_iff_forall_norm_le.mpr ⟨Cu + Cv, ?_⟩
          rintro _ ⟨k, rfl⟩
          dsimp only
          have hadd : WithLp.toLp 2 (u + v) = WithLp.toLp 2 u + WithLp.toLp 2 v := rfl
          rw [hadd, map_add]
          exact (norm_add_le _ _).trans (add_le_add (hCu _ ⟨k, rfl⟩) (hCv _ ⟨k, rfl⟩))
        smul_mem' := fun c {v} hv ↦ by
          change P v at hv; change P (c • v)
          obtain ⟨Cv, hCv⟩ := isBounded_iff_forall_norm_le.mp hv
          refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ * max 0 Cv, ?_⟩
          rintro _ ⟨k, rfl⟩
          dsimp only
          have hsmul : WithLp.toLp 2 (c • v) = c • WithLp.toLp 2 v := rfl
          rw [hsmul, map_smul, norm_smul]
          exact mul_le_mul_of_nonneg_left ((hCv _ ⟨k, rfl⟩).trans (le_max_right 0 Cv))
            (norm_nonneg c) }
    have htop : S = ⊤ := top_unique <| by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top Ad.mulVecLin, iSup_le_iff]
      intro μ v hv
      rw [Module.End.mem_maxGenEigenspace] at hv
      obtain ⟨r, hr⟩ := hv
      have hmat : ((Ad - μ • (1 : Matrix n n ℂ)) ^ r) *ᵥ v = 0 := by
        have h1 : Ad.mulVecLin - algebraMap ℂ (Module.End ℂ (n → ℂ)) μ =
            (Ad - μ • (1 : Matrix n n ℂ)).mulVecLin := by
          ext w i; simp [Algebra.algebraMap_eq_smul_one]
        have hlin : ∀ j : ℕ, ((Ad - μ • (1 : Matrix n n ℂ)) ^ j).mulVecLin =
            (Ad.mulVecLin - algebraMap ℂ (Module.End ℂ (n → ℂ)) μ) ^ j := fun j ↦ by
          induction j with
          | zero => ext w i; simp
          | succ j ih =>
            rw [pow_succ', pow_succ', ← ih, h1]
            ext w i; simp
        simpa only [mulVecLin_apply] using (LinearMap.congr_fun (hlin r) v).trans hr
      rcases eq_or_ne v 0 with rfl | hv_ne
      · exact S.zero_mem
      · have hμ_mem : μ ∈ spectrum ℂ Ad := by
          rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
          intro hunit
          have hsub : Ad - μ • (1 : Matrix n n ℂ) = -(μ • (1 : Matrix n n ℂ) - Ad) :=
            (neg_sub _ _).symm
          have hunit' : IsUnit ((Ad - μ • (1 : Matrix n n ℂ)) ^ r) :=
            (hsub ▸ hunit.neg).pow r
          exact hv_ne (mulVec_injective_of_isUnit hunit' (by simp [hmat]))
        change P v
        rcases lt_or_eq_of_le (hle μ hμ_mem) with hlt | heq
        · obtain ⟨B, hB⟩ := exists_orbit_bound_of_norm_lt_one hlt r v hmat
          exact isBounded_iff_forall_norm_le.mpr ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k⟩
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ hv_ne (by simpa [hr0] using hmat)
          have hv1 : (Ad - μ • (1 : Matrix n n ℂ)) *ᵥ v = 0 :=
            ker_pow_sub_smul_le_of_sq_eq (hsemi μ hμ_mem heq) r hr1 hmat
          have hAv : Ad *ᵥ v = μ • v := mulVec_sub_smul_one_eq_zero_iff.mp hv1
          refine isBounded_iff_forall_norm_le.mpr ⟨‖WithLp.toLp 2 v‖, ?_⟩
          rintro _ ⟨k, rfl⟩
          dsimp only
          have heq_pow : toEuclideanCLM (𝕜 := ℂ) (Ad ^ k) (WithLp.toLp 2 v) =
              (μ ^ k) • WithLp.toLp 2 v := by
            apply WithLp.ofLp_injective 2; exact pow_mulVec_of_mulVec_eq_smul hAv k
          rw [heq_pow, norm_smul, norm_pow, heq, one_pow, one_mul]
    intro x₀
    have hx₀ : x₀.ofLp ∈ S := htop ▸ Submodule.mem_top
    exact hx₀

/-- Infinite discrete-time Lyapunov (Stein) series $\sum_{j=0}^\infty (A_d^{\mathsf{H}})^j Q A_d^j$
associated with `Ad` and `Q`. -/
def discreteLyapunovSeries (Ad Q : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑' j : ℕ, (Adᴴ) ^ j * Q * Ad ^ j

theorem discreteLyapunovSeries_def (Ad Q : Matrix n n ℂ) :
    discreteLyapunovSeries Ad Q = ∑' j : ℕ, (Adᴴ) ^ j * Q * Ad ^ j := rfl

/-- When `Ad` is hypocontractive, the Stein series summands `(Adᴴ) ^ j * Q * Ad ^ j` are summable
for every `Q`. -/
theorem IsHypocontractive.summable_discreteLyapunovSeries {Ad : Matrix n n ℂ}
    (hAd : IsHypocontractive Ad) (Q : Matrix n n ℂ) :
    Summable (fun j : ℕ ↦ (Adᴴ) ^ j * Q * Ad ^ j) := by
  have hpow0 : Filter.Tendsto (fun k : ℕ ↦ Ad ^ k) Filter.atTop (nhds 0) :=
    isAsymptoticallyStableDDE_iff_tendsto_pow_zero.mp
      (isAsymptoticallyStableDDE_iff_isHypocontractive.mpr hAd)
  obtain ⟨S, hS_unit, hB_lt⟩ :=
    (tendsto_pow_atTop_nhds_zero_iff_exists_isUnit_l2_opNorm_conj_lt_one Ad).mp hpow0
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  let B : Matrix n n ℂ := S * Ad * S⁻¹
  have hconj (j : ℕ) : Ad ^ j = S⁻¹ * B ^ j * S := by
    have hBj : B ^ j = S * Ad ^ j * S⁻¹ := by
      induction j with
      | zero => simp [mul_nonsing_inv S hdetS]
      | succ j ih =>
        rw [pow_succ, ih, pow_succ]
        calc S * Ad ^ j * S⁻¹ * (S * Ad * S⁻¹)
            = S * Ad ^ j * (S⁻¹ * S) * Ad * S⁻¹ := by simp only [Matrix.mul_assoc]
          _ = S * (Ad ^ j * Ad) * S⁻¹ := by
              rw [nonsing_inv_mul S hdetS, Matrix.mul_one, Matrix.mul_assoc S (Ad ^ j) Ad]
    rw [hBj]
    calc Ad ^ j = (S⁻¹ * S) * Ad ^ j * (S⁻¹ * S) := by
          rw [nonsing_inv_mul S hdetS, Matrix.one_mul, Matrix.mul_one]
      _ = S⁻¹ * (S * Ad ^ j * S⁻¹) * S := by simp only [Matrix.mul_assoc]
  let C : ℝ := max 1 (‖S⁻¹‖ * ‖S‖)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_Ad (j : ℕ) : ‖Ad ^ j‖ ≤ C * ‖B‖ ^ j := by
    rcases j with _ | j
    · rw [pow_zero, pow_zero, mul_one]
      exact (l2_opNorm_one_le (n := n) (𝕜 := ℂ)).trans (le_max_left _ _)
    · rw [hconj (j + 1)]
      have h1 : ‖S⁻¹ * B ^ (j + 1) * S‖ ≤ ‖S⁻¹‖ * ‖B ^ (j + 1)‖ * ‖S‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have h2 : ‖S⁻¹‖ * ‖B ^ (j + 1)‖ * ‖S‖ ≤ (‖S⁻¹‖ * ‖S‖) * ‖B‖ ^ (j + 1) :=
        calc ‖S⁻¹‖ * ‖B ^ (j + 1)‖ * ‖S‖
            ≤ ‖S⁻¹‖ * ‖B‖ ^ (j + 1) * ‖S‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_pow_le' B j.succ_pos) (norm_nonneg _))
                (norm_nonneg _)
          _ = (‖S⁻¹‖ * ‖S‖) * ‖B‖ ^ (j + 1) := by ring
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg (norm_nonneg B) _))
  have hg : Summable (fun j : ℕ ↦ (C ^ 2 * ‖Q‖) * (‖B‖ ^ 2) ^ j) :=
    (summable_geometric_of_lt_one (sq_nonneg ‖B‖) (by nlinarith [norm_nonneg B])).mul_left _
  refine Summable.of_norm_bounded hg fun j ↦ ?_
  have hstar : ‖(Adᴴ) ^ j‖ = ‖Ad ^ j‖ := by
    rw [← conjTranspose_pow, ← star_eq_conjTranspose, norm_star]
  calc ‖(Adᴴ) ^ j * Q * Ad ^ j‖
      ≤ ‖(Adᴴ) ^ j‖ * ‖Q‖ * ‖Ad ^ j‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖Ad ^ j‖ * ‖Q‖ * ‖Ad ^ j‖ := by rw [hstar]
    _ ≤ (C * ‖B‖ ^ j) * ‖Q‖ * (C * ‖B‖ ^ j) := by
        have hCj : 0 ≤ C * ‖B‖ ^ j := mul_nonneg hC_pos.le (pow_nonneg (norm_nonneg B) j)
        gcongr <;> exact hnorm_Ad j
    _ = (C ^ 2 * ‖Q‖) * (‖B‖ ^ 2) ^ j := by ring

/-- `HasSum` convergence to `discreteLyapunovSeries Ad Q` for hypocontractive `Ad`. -/
theorem IsHypocontractive.hasSum_discreteLyapunovSeries {Ad : Matrix n n ℂ}
    (hAd : IsHypocontractive Ad) (Q : Matrix n n ℂ) :
    HasSum (fun j : ℕ ↦ (Adᴴ) ^ j * Q * Ad ^ j) (discreteLyapunovSeries Ad Q) :=
  (hAd.summable_discreteLyapunovSeries Q).hasSum

private lemma IsHypocontractive.tendsto_conj_pow_zero {Ad : Matrix n n ℂ}
    (hAd : IsHypocontractive Ad) (M : Matrix n n ℂ) :
    Filter.Tendsto (fun N : ℕ ↦ (Adᴴ) ^ N * M * Ad ^ N) Filter.atTop (nhds 0) := by
  have hpow0 : Filter.Tendsto (fun N : ℕ ↦ Ad ^ N) Filter.atTop (nhds 0) :=
    isAsymptoticallyStableDDE_iff_tendsto_pow_zero.mp
      (isAsymptoticallyStableDDE_iff_isHypocontractive.mpr hAd)
  have hstar0 : Filter.Tendsto (fun N : ℕ ↦ (Adᴴ) ^ N) Filter.atTop (nhds 0) := by
    have hs : Filter.Tendsto (fun N : ℕ ↦ star (Ad ^ N)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, star_zero] using
        (continuous_star.tendsto (0 : Matrix n n ℂ)).comp hpow0
    exact hs.congr fun N ↦ by rw [star_eq_conjTranspose, conjTranspose_pow]
  simpa using (hstar0.mul_const M).mul hpow0

/-- `discreteLyapunovSeries Ad Q` solves `Adᴴ * P * Ad - P = -Q` when `Ad` is hypocontractive. -/
theorem IsHypocontractive.discreteLyapunov_equation {Ad : Matrix n n ℂ}
    (hAd : IsHypocontractive Ad) (Q : Matrix n n ℂ) :
    Adᴴ * discreteLyapunovSeries Ad Q * Ad - discreteLyapunovSeries Ad Q = -Q := by
  let L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun P ↦ Adᴴ * P * Ad - P
      map_add' := fun P₁ P₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c P ↦ by simp [smul_sub] }
  have hcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hL := (hcont.tendsto _).comp (hAd.hasSum_discreteLyapunovSeries Q).tendsto_sum_nat
  have htele (N : ℕ) :
      L (∑ j ∈ Finset.range N, (Adᴴ) ^ j * Q * Ad ^ j) = (Adᴴ) ^ N * Q * Ad ^ N - Q := by
    rw [map_sum]
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      change ((Adᴴ) ^ N * Q * Ad ^ N - Q) +
        (Adᴴ * ((Adᴴ) ^ N * Q * Ad ^ N) * Ad - (Adᴴ) ^ N * Q * Ad ^ N) = _
      rw [show Adᴴ * ((Adᴴ) ^ N * Q * Ad ^ N) * Ad = (Adᴴ) ^ (N + 1) * Q * Ad ^ (N + 1) by
        rw [pow_succ' (Adᴴ) N, pow_succ Ad N]; simp only [Matrix.mul_assoc]]
      abel
  have hrhs : Filter.Tendsto (fun N : ℕ ↦ (Adᴴ) ^ N * Q * Ad ^ N - Q) Filter.atTop (nhds (-Q)) := by
    simpa using (hAd.tendsto_conj_pow_zero Q).sub tendsto_const_nhds
  exact tendsto_nhds_unique (hL.congr htele) hrhs

/-- Uniqueness of solutions to `Adᴴ * P * Ad - P = -Q` when `Ad` is hypocontractive. -/
theorem IsHypocontractive.eq_discreteLyapunovSeries_of_eq {Ad P Q : Matrix n n ℂ}
    (hAd : IsHypocontractive Ad) (hPQ : Adᴴ * P * Ad - P = -Q) :
    P = discreteLyapunovSeries Ad Q := by
  have hQ : Q = P - Adᴴ * P * Ad := by
    calc Q = -(-Q) := (neg_neg Q).symm
      _ = -(Adᴴ * P * Ad - P) := by rw [hPQ]
      _ = P - Adᴴ * P * Ad := neg_sub _ _
  have htele (N : ℕ) :
      (∑ j ∈ Finset.range N, (Adᴴ) ^ j * Q * Ad ^ j) = P - (Adᴴ) ^ N * P * Ad ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hQ, Matrix.mul_sub, Matrix.sub_mul,
        show (Adᴴ) ^ N * (Adᴴ * P * Ad) * Ad ^ N = (Adᴴ) ^ (N + 1) * P * Ad ^ (N + 1) by
          rw [pow_succ (Adᴴ) N, pow_succ' Ad N]; simp only [Matrix.mul_assoc]]
      abel
  have hrhs : Filter.Tendsto (fun N : ℕ ↦ P - (Adᴴ) ^ N * P * Ad ^ N) Filter.atTop (nhds P) := by
    simpa using tendsto_const_nhds.sub (hAd.tendsto_conj_pow_zero P)
  exact tendsto_nhds_unique hrhs ((hAd.hasSum_discreteLyapunovSeries Q).tendsto_sum_nat.congr htele)

/-- When `Ad` is hypocontractive and `Q` is positive definite, `discreteLyapunovSeries Ad Q` is
positive definite. -/
theorem IsHypocontractive.posDef_discreteLyapunovSeries {Ad Q : Matrix n n ℂ}
    (hAd : IsHypocontractive Ad) (hQ : Q.PosDef) :
    (discreteLyapunovSeries Ad Q).PosDef := by
  have hsum := hAd.summable_discreteLyapunovSeries Q
  have hsplit : discreteLyapunovSeries Ad Q =
      Q + ∑' j : ℕ, (Adᴴ) ^ (j + 1) * Q * Ad ^ (j + 1) := by
    rw [discreteLyapunovSeries_def, hsum.tsum_eq_zero_add]; simp
  rw [hsplit]
  refine hQ.add_posSemidef ?_
  have htail : HasSum (fun j : ℕ ↦ (Adᴴ) ^ (j + 1) * Q * Ad ^ (j + 1))
      (∑' j : ℕ, (Adᴴ) ^ (j + 1) * Q * Ad ^ (j + 1)) :=
    ((_root_.summable_nat_add_iff 1).mpr hsum).hasSum
  have hH : (∑' j : ℕ, (Adᴴ) ^ (j + 1) * Q * Ad ^ (j + 1)).IsHermitian := by
    have hsa : IsSelfAdjoint (∑' j : ℕ, (Adᴴ) ^ (j + 1) * Q * Ad ^ (j + 1)) :=
      htail.isSelfAdjoint fun j ↦ by
        rw [_root_.isSelfAdjoint_iff, star_eq_conjTranspose, ← conjTranspose_pow]
        exact (isHermitian_conjTranspose_mul_mul _ hQ.isHermitian).eq
    rw [IsHermitian, ← star_eq_conjTranspose, ← _root_.isSelfAdjoint_iff]
    exact hsa
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v ↦ ?_⟩
  have hpsd (N : ℕ) : (∑ j ∈ Finset.range N, (Adᴴ) ^ (j + 1) * Q * Ad ^ (j + 1)).PosSemidef :=
    posSemidef_sum _ fun j _ ↦ by
      rw [← conjTranspose_pow]; exact hQ.posSemidef.conjTranspose_mul_mul_same _
  have hquad_cont : Continuous (fun M : Matrix n n ℂ ↦ star v ⬝ᵥ (M *ᵥ v)) := by
    simp only [dotProduct, mulVec]; fun_prop
  have hlim := (hquad_cont.tendsto _).comp htail.tendsto_sum_nat
  have hre : 0 ≤ (star v ⬝ᵥ ((∑' j : ℕ, (Adᴴ) ^ (j + 1) * Q * Ad ^ (j + 1)) *ᵥ v)).re :=
    ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hlim) fun N ↦
      (Complex.nonneg_iff.mp ((hpsd N).dotProduct_mulVec_nonneg v)).1
  have him : 0 = (star v ⬝ᵥ ((∑' j : ℕ, (Adᴴ) ^ (j + 1) * Q * Ad ^ (j + 1)) *ᵥ v)).im :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun N ↦
      (Complex.nonneg_iff.mp ((hpsd N).dotProduct_mulVec_nonneg v)).2)
      ((Complex.continuous_im.tendsto _).comp hlim)
  exact Complex.nonneg_iff.mpr ⟨hre, him⟩

private lemma isHypocontractive_of_exists_posDef_discreteLyapunov {Ad : Matrix n n ℂ}
    (h : ∃ P Q : Matrix n n ℂ, P.PosDef ∧ Q.PosDef ∧ Adᴴ * P * Ad - P = -Q) :
    IsHypocontractive Ad := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := h
  intro μ hμ
  obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hlhs : star v ⬝ᵥ ((Adᴴ * P * Ad - P) *ᵥ v) =
      ((‖μ‖ ^ 2 - 1 : ℝ) : ℂ) * (star v ⬝ᵥ (P *ᵥ v)) := by
    rw [sub_mulVec, dotProduct_sub, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_conjTranspose, star_star, hAv, star_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow]
    have hsub : ((‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (P *ᵥ v)) - star v ⬝ᵥ (P *ᵥ v) =
        (((‖μ‖ ^ 2 - 1 : ℝ) : ℂ)) * (star v ⬝ᵥ (P *ᵥ v)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    exact hsub
  have hre_P : 0 < (star v ⬝ᵥ (P *ᵥ v)).re :=
    (Complex.pos_iff.mp (hP.dotProduct_mulVec_pos hv)).1
  have hre_Q : 0 < (star v ⬝ᵥ (Q *ᵥ v)).re :=
    (Complex.pos_iff.mp (hQ.dotProduct_mulVec_pos hv)).1
  have hre_eq : (‖μ‖ ^ 2 - 1) * (star v ⬝ᵥ (P *ᵥ v)).re = -(star v ⬝ᵥ (Q *ᵥ v)).re := by
    have h1 := congrArg Complex.re (hlhs.symm.trans (by rw [hPQ, neg_mulVec, dotProduct_neg]))
    rwa [Complex.re_ofReal_mul, Complex.neg_re] at h1
  have hsq : ‖μ‖ ^ 2 < 1 := by nlinarith
  nlinarith [norm_nonneg μ]

/-- Discrete-time Lyapunov (Stein) characterization of asymptotic stability: `Ad` is asymptotically
stable iff for every positive-definite `Q` there exists a positive-definite `P` solving
`Adᴴ * P * Ad - P = -Q`. -/
theorem isAsymptoticallyStableDDE_iff_forall_posDef_discreteLyapunov {Ad : Matrix n n ℂ} :
    IsAsymptoticallyStableDDE Ad ↔
      ∀ Q : Matrix n n ℂ, Q.PosDef → ∃ P : Matrix n n ℂ, P.PosDef ∧ Adᴴ * P * Ad - P = -Q := by
  rw [isAsymptoticallyStableDDE_iff_isHypocontractive]
  refine ⟨fun hAd Q hQ ↦ ⟨discreteLyapunovSeries Ad Q, hAd.posDef_discreteLyapunovSeries hQ,
    hAd.discreteLyapunov_equation Q⟩, fun hall ↦ ?_⟩
  obtain ⟨P, hP, hP1⟩ := hall 1 PosDef.one
  exact isHypocontractive_of_exists_posDef_discreteLyapunov ⟨P, 1, hP, PosDef.one, hP1⟩

/-- Existential discrete-time Lyapunov (Stein) characterization of asymptotic stability. -/
theorem isAsymptoticallyStableDDE_iff_exists_posDef_discreteLyapunov {Ad : Matrix n n ℂ} :
    IsAsymptoticallyStableDDE Ad ↔
      ∃ P Q : Matrix n n ℂ, P.PosDef ∧ Q.PosDef ∧ Adᴴ * P * Ad - P = -Q := by
  rw [isAsymptoticallyStableDDE_iff_isHypocontractive]
  exact ⟨fun hAd ↦ ⟨discreteLyapunovSeries Ad 1, 1, hAd.posDef_discreteLyapunovSeries PosDef.one,
    PosDef.one, hAd.discreteLyapunov_equation 1⟩,
    isHypocontractive_of_exists_posDef_discreteLyapunov⟩

end DiscreteStabilityAndStein

/-! ### 2. Stability vs. Semi-Contractivity and Extremal Singular-Value Bounds -/

section ExampleStabilityVsSemiContractivity

/-- The `2 × 2` parameter family `Ad(α) = α • ![![1, -2], ![0, -1]]` separating discrete-time
Lyapunov stability from semi-contractivity. -/
def exampleDiscreteMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (α : ℂ) • Matrix.of ![![1, -2], ![0, -1]]

theorem exampleDiscreteMatrix_def (α : ℝ) :
    exampleDiscreteMatrix α = (α : ℂ) • Matrix.of ![![1, -2], ![0, -1]] := rfl

private lemma exampleBase_sq : (Matrix.of ![![(1 : ℂ), -2], ![0, -1]]) ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The complex spectrum of `exampleDiscreteMatrix α` is `{α, -α}`. -/
theorem spectrum_exampleDiscreteMatrix (α : ℝ) :
    spectrum ℂ (exampleDiscreteMatrix α) = {(α : ℂ), -(α : ℂ)} := by
  ext μ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - exampleDiscreteMatrix α).det =
      (μ - (α : ℂ)) * (μ + (α : ℂ)) := by
    simp [exampleDiscreteMatrix_def, Matrix.det_fin_two]
  rw [hdet, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- `exampleDiscreteMatrix α` is discrete-time Lyapunov stable iff `α ∈ [-1, 1]`. -/
theorem isLyapunovStableDDE_exampleDiscreteMatrix_iff (α : ℝ) :
    IsLyapunovStableDDE (exampleDiscreteMatrix α) ↔ α ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hnorm := norm_le_one_of_isLyapunovStableDDE h
      (by rw [spectrum_exampleDiscreteMatrix]; simp : (α : ℂ) ∈ _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at hnorm; exact hnorm
  · have habs : |α| ≤ 1 := abs_le.mpr h
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -2], ![0, -1]]
    refine isLyapunovStableDDE_iff_exists_norm_pow_le.mpr ⟨max 1 ‖J‖, fun k ↦ ?_⟩
    have hJk : ‖J ^ k‖ ≤ max 1 ‖J‖ := by
      rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
      · rw [pow_mul, exampleBase_sq, one_pow]
        exact (l2_opNorm_one_le (n := Fin 2) (𝕜 := ℂ)).trans (le_max_left _ _)
      · rw [pow_succ, pow_mul, exampleBase_sq, one_pow, Matrix.one_mul]
        exact le_max_right _ _
    rw [exampleDiscreteMatrix_def, smul_pow, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg α) habs)).trans hJk

/-- Largest singular value formula
`maxSingularValue (exampleDiscreteMatrix α) = |α| * √(3 + √8)`. -/
theorem maxSingularValue_exampleDiscreteMatrix (α : ℝ) :
    maxSingularValue (exampleDiscreteMatrix α) = |α| * Real.sqrt (3 + Real.sqrt 8) := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -2], ![0, -1]]
  have hGJ : Jᴴ * J = Matrix.of ![![(1 : ℂ), -2], ![-2, 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
  have htr : RCLike.re (Jᴴ * J).trace = 6 := by rw [hGJ]; simp [Matrix.trace_fin_two]; norm_num
  have hdet : RCLike.re (Jᴴ * J).det = 1 := by rw [hGJ]; simp [Matrix.det_fin_two]; norm_num
  have hmax : (isHermitian_conjTranspose_mul_self J).maxEigenvalue = 3 + Real.sqrt 8 := by
    rw [(isHermitian_conjTranspose_mul_self J).maxEigenvalue_fin_two, htr, hdet]
    have h32 : (6 : ℝ) ^ 2 - 4 * 1 = 4 * 8 := by norm_num
    rw [h32, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [maxSingularValue_eq_l2_opNorm, exampleDiscreteMatrix_def, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, l2_opNorm_eq_sqrt_maxEigenvalue_conjTranspose_mul_self J, hmax]

/-- Strict upper bound `(√(3 + √8))⁻¹ < 1 / 2`. -/
theorem inv_sqrt_three_add_sqrt_eight_lt_half :
    (Real.sqrt (3 + Real.sqrt 8))⁻¹ < 1 / 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 8 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) < Real.sqrt (3 + Real.sqrt 8) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [one_div]; exact inv_strictAnti₀ (by norm_num) h2

/-- `exampleDiscreteMatrix α` is semi-contractive iff `|α| ≤ (√(3 + √8))⁻¹`. -/
theorem isSemiContractive_exampleDiscreteMatrix_iff (α : ℝ) :
    IsSemiContractive (exampleDiscreteMatrix α) ↔ |α| ≤ (Real.sqrt (3 + Real.sqrt 8))⁻¹ := by
  have hpos : 0 < Real.sqrt (3 + Real.sqrt 8) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [isSemiContractive_iff, maxSingularValue_exampleDiscreteMatrix, ← le_div_iff₀ hpos, one_div]

end ExampleStabilityVsSemiContractivity

section ExtremalSingularValueBounds
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Extremal singular-value bounds on the eigenvalues of `Ad`: on a nonempty index type,
`matrixSpectralRadius Ad ≤ maxSingularValue Ad` (so `‖μ‖ ≤ maxSingularValue Ad` for every
`μ ∈ spectrum ℂ Ad`), and if `Ad` is nonsingular then `0 < minSingularValue Ad` and
`minSingularValue Ad ≤ ‖μ‖` for every `μ ∈ spectrum ℂ Ad` (hence
`minSingularValue Ad ≤ sInf (norm '' spectrum ℂ Ad)`). -/
theorem prop_ev_sv [Nonempty n] (Ad : Matrix n n ℂ) :
    (∀ μ ∈ spectrum ℂ Ad, ‖μ‖ ≤ maxSingularValue Ad) ∧
      matrixSpectralRadius Ad ≤ maxSingularValue Ad ∧
      (IsUnit Ad → 0 < minSingularValue Ad ∧
        (∀ μ ∈ spectrum ℂ Ad, minSingularValue Ad ≤ ‖μ‖) ∧
        minSingularValue Ad ≤ sInf (norm '' spectrum ℂ Ad)) := by
  refine ⟨fun _ hμ ↦ norm_le_maxSingularValue_of_mem_spectrum hμ, ?_, fun hAd ↦ ?_⟩
  · obtain ⟨⟨μ₀, hμ₀, hmax⟩, -⟩ := isGreatest_image_norm_spectrum_matrixSpectralRadius Ad
    exact hmax ▸ norm_le_maxSingularValue_of_mem_spectrum hμ₀
  · have hpd : (Adᴴ * Ad).PosDef := by
      rw [posDef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_conjTranspose_mul_self Ad, fun v hv ↦ ?_⟩
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
      exact dotProduct_star_self_pos_iff.mpr fun h0 ↦
        hv (mulVec_injective_of_isUnit hAd (by simpa using h0))
    have hpos : 0 < minSingularValue Ad := by
      rw [minSingularValue_eq_sqrt_minEigenvalue_conjTranspose_mul_self]
      exact Real.sqrt_pos.mpr hpd.minEigenvalue_pos
    have hmin_le : ∀ μ ∈ spectrum ℂ Ad, minSingularValue Ad ≤ ‖μ‖ := fun μ hμ ↦ by
      obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
      have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos
        (norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0))
      have hquad : RCLike.re ⟪x, (Adᴴ * Ad).toEuclideanLin x⟫_ℂ = ‖μ‖ ^ 2 * ‖x‖ ^ 2 := by
        have hAA : ⟪x, (Adᴴ * Ad).toEuclideanLin x⟫_ℂ =
            ⟪Ad.toEuclideanLin x, Ad.toEuclideanLin x⟫_ℂ := by
          simpa using (Ad.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℂ) x).symm
        have hAx : Ad.toEuclideanLin x = μ • x := by apply WithLp.ofLp_injective 2; exact hAv
        rw [hAA, hAx, inner_self_eq_norm_sq_to_K, norm_smul, ← RCLike.ofReal_pow,
          RCLike.ofReal_re, mul_pow]
      have hle := (isHermitian_conjTranspose_mul_self Ad).minEigenvalue_mul_norm_sq_le_re_inner x
      rw [hquad] at hle
      have heig_le : (isHermitian_conjTranspose_mul_self Ad).minEigenvalue ≤ ‖μ‖ ^ 2 :=
        le_of_mul_le_mul_right hle hx_pos
      rw [minSingularValue_eq_sqrt_minEigenvalue_conjTranspose_mul_self,
        ← Real.sqrt_sq (norm_nonneg μ)]
      exact Real.sqrt_le_sqrt heig_le
    refine ⟨hpos, hmin_le, le_csInf
      ((spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ Ad).image norm) ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩; exact hmin_le μ hμ

end ExtremalSingularValueBounds

end Papers.arxiv_2204_13033
