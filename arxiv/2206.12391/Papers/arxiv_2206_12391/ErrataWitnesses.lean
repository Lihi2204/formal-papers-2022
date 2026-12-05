module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao, Michele Ducceschi, Fabiana
   Zama, "Explicit Exactly Energy-conserving Methods for Hamiltonian Systems", arXiv:2206.12391,
   https://arxiv.org/abs/2206.12391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12391.ExplicitIntegrator
public import Papers.arxiv_2206_12391.SplitAndClassical
public import Papers.arxiv_2206_12391.FpuAndString
public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Discrete-Time Errata Witnesses and Sharp Repairs

This module formalizes compiling counterexamples and sharp repairs for three
discrete-time statement discrepancies in Stefan Bilbao, Michele Ducceschi, and Fabiana Zama,
*Explicit Exactly Energy-conserving Methods for Hamiltonian Systems* (`arXiv:2206.12391v1`,
`bilbao_submission_arxiv.tex`):

1. **Missing square root in the split-scheme stability condition `\eqref{stabcond}` (Section 3.4,
   line 387)**: `\eqref{stabcond}` writes `k ≤ 2 / λ_max(M^{-1/2} K M^{-T/2})`, omitting the
   square root from `k ≤ 2 / √(λ_max(M^{-1/2} K M^{-T/2}))` required by eq. (37)
   (`M⁻¹ - (k² / 4) M⁻¹ K M⁻¹ ≥ 0`). Taking `M = I₂`, `K = (1 / 4) I₂`, and `k = 5` gives
   `λ_max(S) = 1 / 4` and `0 < k ≤ 2 / λ_max(S) = 8`, yet `splitStabilityMatrix M K k` is not
   positive semidefinite and `splitDiscreteEnergy M K qCur qNext pNext ψNext = -9 / 32 < 0` at
   `qCur = (-5 / 2, 0)`, `pNext = (1, 0)`, `ψNext = 0`. Under the corrected square-root bound
   `k ≤ 2 / √(λ_max(S))` (`= 4`), `splitDiscreteEnergy` is unconditionally non-negative.
2. **Non-symmetry and non-positive-definiteness of `A^n` for non-scalar `M > 0` (Section 3.3,
   line 313)**: line 313 states that `A^n = I + α^n (β^n)ᵀ` is positive definite because `M` is
   positive definite. Taking `M = diag(1, 100) > 0`, `k = 10`, and `g = quadGrad V 0 = (1, 1)` for
   the strictly positive potential `V(q) = (1 / 2) (q₀ + q₁ + 1)²` yields
   `(A^n)₀₁ = 25 ≠ 1 / 4 = (A^n)₁₀` (so `A^n` is neither symmetric nor positive definite) and
   `vᵀ A^n v = -39 / 2 < 0` for `v = (1, -2)`, while `IsUnit A^n` still holds unconditionally.
3. **Time-level index misprint `2 q^{n+1}` on the right-hand side of `\eqref{eq:SVstring}` and
   `\eqref{eq:NTstring}` (Section 4.2.2, lines 570 and 574)**: both display equations print
   `q^{n+1} = 2 q^{n+1} - q^{n-1} + ...` instead of `q^{n+1} = 2 q^n - q^{n-1} + ...`. Even for
   the tensionless zero-stiffness string (`E = 0`, `T₀ = 0`, `m = 1`) starting from `q⁰ = 0` and
   `q¹ = (1, 0)`, the literal update forces `q² = 2 q² - q⁰`, i.e., `q² = 0`, whereas the
   intended Störmer–Verlet / discrete-gradient step advances linearly to `q² = 2 q¹ - q⁰ = (2, 0)`.

## Main declarations

* `exists_splitStability_counterexample_to_missing_sqrt`
* `splitDiscreteEnergy_nonneg_of_sqrt_inv_maxEigenvalue`
* `exists_explicitStepMatrix_not_symm_not_posDef`
* `exists_svString_typo_witness`

## Source correspondence

All declarations below reside in `namespace Papers.arxiv_2206_12391`:

* `\label{split_sec}` (`\eqref{stabcond}`, Section 3.4, line 387):
  `exists_splitStability_counterexample_to_missing_sqrt`,
  `splitDiscreteEnergy_nonneg_of_sqrt_inv_maxEigenvalue`.
* `\label{numsec}` (`\eqref{Abdef}`, Section 3.3, line 313):
  `exists_explicitStepMatrix_not_symm_not_posDef`.
* `\label{stringsec}` (`\eqref{eq:SVstring}`, `\eqref{eq:NTstring}`, Section 4.2.2, lines 570,
  574): `exists_svString_typo_witness`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2206_12391

/-! ### 1. Missing Square Root in Split-Scheme Stability Condition `\eqref{stabcond}` -/

section SplitStabilityErratum

private lemma cfcSqrt_one_conj (K : Matrix (Fin 2) (Fin 2) ℝ) :
    (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * K *
      ((CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹)ᵀ = K := by
  rw [CFC.sqrt_one, inv_one, Matrix.transpose_one, one_mul, mul_one]

private lemma maxEigenvalue_quarter_eye
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (hS_eq : S = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    hS.maxEigenvalue = 1 / 4 := by
  apply le_antisymm
  · refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
    rw [hS_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  · have hray := hS.dotProduct_mulVec_le_maxEigenvalue_mul (![1, 0] : Fin 2 → ℝ)
    have hlhs : dotProduct (![1, 0] : Fin 2 → ℝ) (S *ᵥ (![1, 0] : Fin 2 → ℝ)) = 1 / 4 := by
      rw [hS_eq]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hrhs : dotProduct (![1, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) = 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [hlhs, hrhs, mul_one] at hray
    exact hray

/-- Counterexample to the literal split-scheme stability bound
`k ≤ 2 / λ_max(M^{-1/2} K M^{-T/2})` in `\eqref{stabcond}` (Section 3.4, line 387):
taking `M = I₂`, `K = (1 / 4) I₂`, and `k = 5` gives `λ_max(S) = 1 / 4` and
`0 < k ≤ 2 / λ_max(S) = 8`, yet the stability matrix `M⁻¹ - (k² / 4) M⁻¹ K M⁻¹` fails to be
positive semidefinite and the discrete split energy `splitDiscreteEnergy` takes the strictly
negative value `-9 / 32 < 0` at `qCur = (-5 / 2, 0)`, `pNext = (1, 0)`, `ψNext = 0`. -/
theorem exists_splitStability_counterexample_to_missing_sqrt :
    ∃ (M K : Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ)
      (qCur qNext pNext : EuclideanSpace ℝ (Fin 2)) (ψNext : ℝ)
      (hS_symm : ((CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ).IsSymm),
      M.PosDef ∧ K.PosSemidef ∧
      0 < k ∧
      qNext = qCur + k • M⁻¹.toEuclideanLin pNext ∧
      hS_symm.maxEigenvalue = 1 / 4 ∧
      k ≤ 2 / hS_symm.maxEigenvalue ∧
      ¬ (splitStabilityMatrix M K k).PosSemidef ∧
      splitDiscreteEnergy M K qCur qNext pNext ψNext = -9 / 32 ∧
      splitDiscreteEnergy M K qCur qNext pNext ψNext < 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let k : ℝ := 5
  let qCur : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-5 / 2, 0]
  let pNext : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let qNext : EuclideanSpace ℝ (Fin 2) := qCur + k • M⁻¹.toEuclideanLin pNext
  let ψNext : ℝ := 0
  have hM : M.PosDef := Matrix.PosDef.one
  have hK : K.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hS_eq : (CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ = K := cfcSqrt_one_conj K
  have hS_symm : ((CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ).IsSymm := by
    rw [hS_eq]
    exact hK.isHermitian.isSymm
  have hmax_eq : hS_symm.maxEigenvalue = 1 / 4 :=
    maxEigenvalue_quarter_eye hS_symm hS_eq
  have hk_lit : k ≤ 2 / hS_symm.maxEigenvalue := by
    rw [hmax_eq]
    norm_num [k]
  have hnot_psd : ¬ (splitStabilityMatrix M K k).PosSemidef := by
    intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg (![1, 0] : Fin 2 → ℝ)
    rw [star_trivial] at hnn
    have hval : dotProduct (![1, 0] : Fin 2 → ℝ)
        (splitStabilityMatrix M K k *ᵥ (![1, 0] : Fin 2 → ℝ)) = -9 / 16 := by
      simp [splitStabilityMatrix_def, M, K, k, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    linarith
  have hqNext_eq : qNext = WithLp.toLp 2 ![5 / 2, 0] := by
    ext i
    fin_cases i <;> simp [qNext, qCur, pNext, M, k]; norm_num
  have henergy : splitDiscreteEnergy M K qCur qNext pNext ψNext = -9 / 32 := by
    rw [splitDiscreteEnergy_def, kineticEnergy_def, hqNext_eq]
    simp only [M, K, qCur, pNext, ψNext, inv_one, PiLp.inner_apply, RCLike.inner_apply',
      RCLike.conj_to_real, Fin.sum_univ_two]
    simp [Matrix.toEuclideanLin]
    norm_num
  refine ⟨M, K, k, qCur, qNext, pNext, ψNext, hS_symm, hM, hK, by norm_num [k], rfl,
    hmax_eq, hk_lit, hnot_psd, henergy, by linarith⟩

/-- Sharp square-root repair of `\eqref{stabcond}` (Section 3.4, line 387): when `M.PosDef`,
`K.PosSemidef`, and `0 ≤ k ≤ 2 / √(λ_max(M^{-1/2} K M^{-T/2}))`, we have
`k² λ_max(M^{-1/2} K M^{-T/2}) ≤ 4` and hence `0 ≤ splitDiscreteEnergy M K qCur qNext pNext ψNext`
along every split step `qNext = qCur + k M⁻¹ pNext`. -/
theorem splitDiscreteEnergy_nonneg_of_sqrt_inv_maxEigenvalue
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosSemidef)
    {k : ℝ} (hk_nonneg : 0 ≤ k)
    {qCur qNext pNext : EuclideanSpace ℝ ι} (ψNext : ℝ)
    (hq : qNext = qCur + k • M⁻¹.toEuclideanLin pNext)
    (hS_symm : ((CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ).IsSymm)
    (hSqrtBound : k ≤ 2 / Real.sqrt hS_symm.maxEigenvalue) :
    0 ≤ splitDiscreteEnergy M K qCur qNext pNext ψNext := by
  have hS_posSemidef : ((CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hS_symm) fun x ↦ ?_
    rw [star_trivial]
    have hRinv_symm : ((CFC.sqrt M)⁻¹).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv]
      congr 1
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq]
    have hquad : dotProduct x (((CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ) *ᵥ x) =
        dotProduct ((CFC.sqrt M)⁻¹ *ᵥ x) (K *ᵥ ((CFC.sqrt M)⁻¹ *ᵥ x)) := by
      calc dotProduct x (((CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ) *ᵥ x)
          = dotProduct x ((CFC.sqrt M)⁻¹ *ᵥ ((K * ((CFC.sqrt M)⁻¹)ᵀ) *ᵥ x)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = dotProduct (x ᵥ* (CFC.sqrt M)⁻¹) ((K * ((CFC.sqrt M)⁻¹)ᵀ) *ᵥ x) :=
            Matrix.dotProduct_mulVec x (CFC.sqrt M)⁻¹ _
        _ = dotProduct (((CFC.sqrt M)⁻¹)ᵀ *ᵥ x) (K *ᵥ (((CFC.sqrt M)⁻¹)ᵀ *ᵥ x)) := by
            rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
        _ = dotProduct ((CFC.sqrt M)⁻¹ *ᵥ x) (K *ᵥ ((CFC.sqrt M)⁻¹ *ᵥ x)) := by
            rw [hRinv_symm.eq]
    rw [hquad]
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg ((CFC.sqrt M)⁻¹ *ᵥ x)
  have hlam_nonneg : 0 ≤ hS_symm.maxEigenvalue := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let e : ι → ℝ := Pi.single i₀ 1
    have hray := hS_symm.dotProduct_mulVec_le_maxEigenvalue_mul e
    have hlhs : 0 ≤ dotProduct e (((CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ) *ᵥ e) := by
      simpa only [star_trivial] using hS_posSemidef.dotProduct_mulVec_nonneg e
    have hrhs : dotProduct e e = 1 := by simp [e]
    rw [hrhs, mul_one] at hray
    exact hlhs.trans hray
  have hSpec : k ^ 2 * hS_symm.maxEigenvalue ≤ 4 := by
    rcases eq_or_lt_of_le hlam_nonneg with hzero | hpos
    · rw [← hzero, mul_zero]; norm_num
    · have hrt_pos : 0 < Real.sqrt hS_symm.maxEigenvalue := Real.sqrt_pos.mpr hpos
      have hmul : k * Real.sqrt hS_symm.maxEigenvalue ≤ 2 :=
        (le_div_iff₀ hrt_pos).mp hSqrtBound
      have hsq : (k * Real.sqrt hS_symm.maxEigenvalue) ^ 2 ≤ 2 ^ 2 := by
        nlinarith [mul_nonneg hk_nonneg hrt_pos.le]
      calc k ^ 2 * hS_symm.maxEigenvalue
          = k ^ 2 * Real.sqrt hS_symm.maxEigenvalue ^ 2 := by
            rw [Real.sq_sqrt hlam_nonneg]
        _ = (k * Real.sqrt hS_symm.maxEigenvalue) ^ 2 := by ring
        _ ≤ 4 := by linarith
  exact splitDiscreteEnergy_nonneg_of_rayleigh_bound hM hK ψNext hq
    (rayleigh_bound_of_sqrt_inv_maxEigenvalue hM hS_symm hSpec)

end SplitStabilityErratum

/-! ### 2. Non-Symmetry and Non-Positive-Definiteness of `A^n` (Section 3.3, line 313) -/

section StepMatrixSymmetryErratum

private noncomputable def errataQuadPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp 0 + x.ofLp 1 + 1) ^ 2

private lemma errataQuadPotential_zero : errataQuadPotential 0 = 1 / 2 := by
  simp [errataQuadPotential]

private lemma hasGradientAt_errataQuadPotential_zero :
    HasGradientAt errataQuadPotential (WithLp.toLp 2 ![1, 1]) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  refine squeeze_zero (g := fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * ‖w‖)
    (fun _ ↦ by positivity) (fun w ↦ ?_) ?_
  · simp only [sub_zero, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply', RCLike.conj_to_real, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, errataQuadPotential,
      PiLp.zero_apply, zero_add, one_pow, mul_one, Real.norm_eq_abs]
    have hrem : (1 / 2 : ℝ) * (w.ofLp 0 + w.ofLp 1 + 1) ^ 2 - 1 / 2 -
        (w.ofLp 0 + w.ofLp 1) = (1 / 2 : ℝ) * (w.ofLp 0 + w.ofLp 1) ^ 2 := by ring
    rw [hrem, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_sq]
    have h0 : |w.ofLp 0| ≤ ‖w‖ := by
      simpa using PiLp.norm_apply_le (p := 2) w 0
    have h1 : |w.ofLp 1| ≤ ‖w‖ := by
      simpa using PiLp.norm_apply_le (p := 2) w 1
    have hsum : |w.ofLp 0 + w.ofLp 1| ≤ 2 * ‖w‖ :=
      (abs_add_le _ _).trans (by linarith)
    have hsq : |w.ofLp 0 + w.ofLp 1| ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
      nlinarith [abs_nonneg (w.ofLp 0 + w.ofLp 1), norm_nonneg w]
    have hdiv : ‖w‖⁻¹ * ((1 / 2 : ℝ) * |w.ofLp 0 + w.ofLp 1| ^ 2) ≤
        ‖w‖⁻¹ * ((1 / 2 : ℝ) * (2 * ‖w‖) ^ 2) := by
      gcongr
    have hsimpl : ‖w‖⁻¹ * ((1 / 2 : ℝ) * (2 * ‖w‖) ^ 2) = 2 * ‖w‖ := by
      rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
      · simp [← hw0]
      · have hne : ‖w‖ ≠ 0 := hwpos.ne'
        field_simp [hne]
    rw [← sq_abs (w.ofLp 0 + w.ofLp 1)]
    linarith
  · simpa using tendsto_norm_zero.const_mul (2 : ℝ)

private lemma quadGrad_errataQuadPotential_zero :
    quadGrad errataQuadPotential 0 = WithLp.toLp 2 ![1, 1] := by
  rw [quadGrad_def, hasGradientAt_errataQuadPotential_zero.gradient, errataQuadPotential_zero]
  norm_num

private lemma posDef_diag_one_hundred :
    (Matrix.diagonal (![1, 100] : Fin 2 → ℝ)).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Counterexample to the claim on line 313 (Section 3.3) that `A^n = I + α^n (β^n)ᵀ` is
positive definite whenever `M` is positive definite: taking `M = diag(1, 100) > 0`, `k = 10`,
and `g = quadGrad V 0 = (1, 1)` for the strictly positive potential
`V(q) = (1 / 2) (q₀ + q₁ + 1)²` gives `(A^n)₀₁ = 25 ≠ 1 / 4 = (A^n)₁₀` (so `A^n` is neither
symmetric nor positive definite) and `vᵀ A^n v = -39 / 2 < 0` for `v = (1, -2)`, whereas
`IsUnit (explicitStepMatrix M k g)` still holds unconditionally. -/
theorem exists_explicitStepMatrix_not_symm_not_posDef :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
      (k : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (v : Fin 2 → ℝ),
      M.PosDef ∧ 0 < k ∧ 0 < V q ∧
      ¬ (explicitStepMatrix M k (quadGrad V q)).IsSymm ∧
      ¬ (explicitStepMatrix M k (quadGrad V q)).PosDef ∧
      dotProduct v (explicitStepMatrix M k (quadGrad V q) *ᵥ v) < 0 ∧
      IsUnit (explicitStepMatrix M k (quadGrad V q)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![1, 100] : Fin 2 → ℝ)
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := errataQuadPotential
  let k : ℝ := 10
  let q : EuclideanSpace ℝ (Fin 2) := 0
  let v : Fin 2 → ℝ := ![1, -2]
  have hM : M.PosDef := posDef_diag_one_hundred
  have hk : 0 < k := by norm_num [k]
  have hVq : 0 < V q := by
    change 0 < errataQuadPotential 0
    rw [errataQuadPotential_zero]
    norm_num
  have hg : quadGrad V q = WithLp.toLp 2 ![1, 1] := quadGrad_errataQuadPotential_zero
  have hMinv : M⁻¹ = Matrix.diagonal (![1, 1 / 100] : Fin 2 → ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hnot_symm : ¬ (explicitStepMatrix M k (quadGrad V q)).IsSymm := by
    intro hsymm
    have h01 := congr_fun (congr_fun hsymm 0) 1
    rw [Matrix.transpose_apply, explicitStepMatrix_apply, explicitStepMatrix_apply,
      explicitStepAlpha_def, explicitStepBeta_def, hg, hMinv] at h01
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_toLp, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, k] at h01
  have hnot_posDef : ¬ (explicitStepMatrix M k (quadGrad V q)).PosDef :=
    fun hpd ↦ hnot_symm hpd.isHermitian.isSymm
  have hquad_neg : dotProduct v (explicitStepMatrix M k (quadGrad V q) *ᵥ v) < 0 := by
    have hval : dotProduct v (explicitStepMatrix M k (quadGrad V q) *ᵥ v) = -39 / 2 := by
      rw [explicitStepMatrix_mulVec, explicitStepAlpha_def, explicitStepBeta_def, hg, hMinv]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_toLp, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, k, v]
      norm_num
    linarith
  exact ⟨M, V, k, q, v, hM, hk, hVq, hnot_symm, hnot_posDef, hquad_neg,
    isUnit_explicitStepMatrix hM k (quadGrad V q)⟩

end StepMatrixSymmetryErratum

/-! ### 3. Time-Level Index Misprint `2 q^{n+1}` in `\eqref{eq:SVstring}` and
`\eqref{eq:NTstring}` -/

section SvStringTypoErratum

/-- Counterexample to the literal RHS `2 q^{n+1}` printed in `\eqref{eq:SVstring}` (line 570) and
`\eqref{eq:NTstring}` (line 574): even for a tensionless free string (`E = 0`, `T₀ = 0`, `m = 1`,
`ρ = 1`, `A = 1`, `h = 1`, `k = 1`) with `q⁰ = 0` and `q¹ = (1, 0)`, the literal equation
`q² = 2 q² - q⁰ + 0` forces `q² = 0`, whereas the intended discrete-gradient /
Störmer–Verlet recurrence `q² = 2 q¹ - q⁰ + 0` advances to `q² = (2, 0)`. -/
theorem exists_svString_typo_witness :
    ∃ (qPrev qCurr qNext_lit qNext_rep : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      qPrev = 0 ∧
      qCurr = WithLp.toLp 2 (Sum.elim ![1] ![0]) ∧
      qNext_lit = (2 : ℝ) • qNext_lit - qPrev ∧
      qNext_rep = (2 : ℝ) • qCurr - qPrev ∧
      qNext_lit = 0 ∧
      qNext_rep.ofLp (Sum.inl 0) = 2 ∧
      qNext_lit ≠ qNext_rep := by
  let qPrev : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0
  let qCurr : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![1] ![0])
  let qNext_lit : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0
  let qNext_rep : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := (2 : ℝ) • qCurr - qPrev
  have hlit : qNext_lit = (2 : ℝ) • qNext_lit - qPrev := by simp [qNext_lit, qPrev]
  have hrep_val : qNext_rep.ofLp (Sum.inl 0) = 2 := by
    simp [qNext_rep, qCurr, qPrev]
  have hne : qNext_lit ≠ qNext_rep := by
    intro heq
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ x.ofLp (Sum.inl 0)) heq
    simp [qNext_lit, hrep_val] at h0
  exact ⟨qPrev, qCurr, qNext_lit, qNext_rep, rfl, rfl, hlit, rfl, rfl, hrep_val, hne⟩

end SvStringTypoErratum

end Papers.arxiv_2206_12391
