module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea L. Miller, Peter J. Smith, Pawel A.
   Dmochowski, "Optimal Phase Design for RIS Channel Estimation", arXiv:2210.09605 (v1),
   https://arxiv.org/abs/2210.09605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2210_09605.ErrorVarianceAnalysis
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Optimal MDFT Training Phase Design and Theorem 1

This module formalizes Section V (MDFT training phase design) and Appendix A (Theorem 1 / Result 1)
of Chelsea L. Miller, Peter J. Smith, and Pawel A. Dmochowski, *Optimal Phase Design for RIS
Channel Estimation* (`arXiv:2210.09605v1`), building on `ErrorVarianceAnalysis`,
`PaperLib.Analysis.Matrix.HermitianInverse`, and `Mathlib.Analysis.Matrix.Spectrum`. All
declarations and proofs hold under standard Lean axioms.

## Main declarations

* `sum_root_of_unity_eq_zero`, `mdftMatrix`, `isUnitModulusMatrix_mdftMatrix`,
  `mdftMatrix_col_zero`, `phaseSumVec_mdftMatrix`, `phaseCorrMatrix_mdftMatrix`,
  `schurScalar_mdftMatrix`, `blockA_mdftMatrix`, `blockC_mdftMatrix`, and
  `isUnit_estObsGram_mdftMatrix`: discrete Fourier orthogonality, the $N \times (N + 1)$ modified
  DFT (MDFT) training phase matrix $\boldsymbol{\Phi}^{\mathrm{MD}}$, exact identities
  $\boldsymbol{\Omega}^{\mathrm{MD}} = (N + 1)\mathbf{I}_N$,
  $\boldsymbol{\omega}^{\mathrm{MD}} = \mathbf{0}^{N \times 1}$, $\alpha^{\mathrm{MD}} = N + 1$,
  $\mathbf{A}^{\mathrm{MD}}$, and $\mathbf{C}^{\mathrm{MD}} = \mathbf{0}$, and invertibility of the
  MDFT Stage 1 LoS Gram matrix $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$.
* `eigenvalue_cauchy_schwarz`, `eigenvalue_cauchy_schwarz_sqrt`,
  `posDef_sq_card_le_re_trace_mul_re_trace_inv`, `re_trace_inv_phaseCorrMatrix_ge`,
  `trace_noiseInvX11`, `trace_noiseInvX22`, `traceNoiseX11`, `traceNoiseX22`,
  `re_trace_noiseInvX11_ge_mdft`, `re_trace_noiseInvX22_ge_mdft`,
  `mdft_optimal_total_error_variance`, and `mdft_optimal_lmmse_total_error_covariance_trace`:
  Appendix A Cauchy-Schwarz trace bound $\mathrm{tr}(\mathbf{P}^{-1}) \ge N^2 /
  \mathrm{tr}(\mathbf{P})$ proved directly on any positive-definite matrix $\mathbf{P} \succ 0$,
  exact trace derivations for $\mathrm{tr}(\mathbf{X}_{11})$ and $\mathrm{tr}(\mathbf{X}_{22})$,
  and Theorem 1 (`Result 1`, ) both at the deterministic matrix level and
  end-to-end on the probabilistic Stage 1 LMMSE total error covariance
  $\mathrm{tr}(\mathbb{E}[(\boldsymbol{\epsilon}_1 + \boldsymbol{\epsilon}_2)
  (\boldsymbol{\epsilon}_1 + \boldsymbol{\epsilon}_2)^\dagger])$.

## Source correspondence

* Section V, Theorem 1 / Result 1, Eqs. (32)–(33): `mdftMatrix`, `phaseSumVec_mdftMatrix`,
  `phaseCorrMatrix_mdftMatrix`, `schurScalar_mdftMatrix`, `blockA_mdftMatrix`, `blockC_mdftMatrix`,
  `isUnit_estObsGram_mdftMatrix`, `mdft_optimal_total_error_variance`,
  `mdft_optimal_lmmse_total_error_covariance_trace`.
* Appendix A, Eqs. (45)–(46):
  `eigenvalue_cauchy_schwarz`, `eigenvalue_cauchy_schwarz_sqrt`,
  `posDef_sq_card_le_re_trace_mul_re_trace_inv`, `re_trace_inv_phaseCorrMatrix_ge`,
  `trace_noiseInvX11`, `trace_noiseInvX22`, `re_trace_noiseInvX11_ge_mdft`,
  `re_trace_noiseInvX22_ge_mdft`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2210_09605

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Roots-of-Unity Geometric Sum Infrastructure -/

private theorem norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

private theorem star_exp_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp

private theorem star_exp_I_mul_exp_I (x y : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) * Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * ((y - x : ℝ) : ℂ)) := by
  rw [star_exp_I_mul_ofReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private theorem exp_two_pi_int_div_ne_one {m : ℕ} {q : ℤ} (hq0 : q ≠ 0) (hqm : |q| < (m : ℤ)) :
    Complex.exp (Complex.I * ↑(2 * Real.pi * (q : ℝ) / (m : ℝ))) ≠ 1 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := lt_of_le_of_lt (abs_nonneg q) hqm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm0
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have hpiI : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
    have hpi : (↑Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hqn : (q : ℂ) = (n : ℂ) * (m : ℂ) := by
    apply mul_right_cancel₀ hpiI
    calc
      (q : ℂ) * (2 * ↑Real.pi * Complex.I) =
          (m : ℂ) * (Complex.I * ↑(2 * Real.pi * (q : ℝ) / (m : ℝ))) := by
        push_cast; field_simp [hmC]
      _ = (m : ℂ) * ((n : ℂ) * (2 * ↑Real.pi * Complex.I)) := by rw [hn]
      _ = ((n : ℂ) * (m : ℂ)) * (2 * ↑Real.pi * Complex.I) := by ring
  have hqnZ : q = n * (m : ℤ) := by exact_mod_cast hqn
  have hn0 : n ≠ 0 := fun h ↦ hq0 (by rw [hqnZ, h, zero_mul])
  have habs : (m : ℤ) ≤ |q| := by
    rw [hqnZ, abs_mul, abs_of_pos hm0]
    have hn1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    nlinarith
  exact not_lt_of_ge habs hqm

/-- Discrete Fourier orthogonality sum: for any nonzero integer $q$ with $|q| < m$,
$\sum_{t=0}^{m-1} \exp(j 2\pi q t / m) = 0$. -/
theorem sum_root_of_unity_eq_zero {m : ℕ} {q : ℤ} (hq0 : q ≠ 0) (hqm : |q| < (m : ℤ)) :
    (∑ t : Fin m, Complex.exp (Complex.I * ↑(2 * Real.pi * (q : ℝ) * (t.1 : ℝ) / (m : ℝ)))) =
      0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := lt_of_le_of_lt (abs_nonneg q) hqm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm0
  let z : ℂ := Complex.exp (Complex.I * ↑(2 * Real.pi * (q : ℝ) / (m : ℝ)))
  have hpow : ∀ t : ℕ,
      Complex.exp (Complex.I * ↑(2 * Real.pi * (q : ℝ) * (t : ℝ) / (m : ℝ))) = z ^ t := by
    intro t
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hzm : z ^ m = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (Complex.I * ↑(2 * Real.pi * (q : ℝ) / (m : ℝ))) =
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp [hmC]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I q
  have hzne : z - 1 ≠ 0 := sub_ne_zero.mpr (exp_two_pi_int_div_ne_one hq0 hqm)
  have hsum :
      (∑ t : Fin m, Complex.exp (Complex.I * ↑(2 * Real.pi * (q : ℝ) * (t.1 : ℝ) / (m : ℝ)))) =
        ∑ t ∈ Finset.range m, z ^ t := by
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦ z ^ t) m]
    exact Finset.sum_congr rfl fun t _ ↦ hpow t.1
  rw [hsum]
  apply mul_right_cancel₀ hzne
  rw [geom_sum_mul, hzm, sub_self, zero_mul]

/-! ### Section V: Modified DFT (MDFT) Training Phase Matrix and Correlation Identities -/

/-- The $N \times (N + 1)$ modified discrete Fourier transform (MDFT) training phase matrix
$\boldsymbol{\Phi}^{\mathrm{MD}}$ constructed from the last $N$ rows of an $(N + 1) \times (N + 1)$
DFT matrix with $(i, t)$-entry $\exp(j 2\pi (i + 1) t / (N + 1))$. -/
noncomputable def mdftMatrix (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℂ :=
  Matrix.of fun i t ↦
    Complex.exp (Complex.I * ↑(2 * Real.pi * ((i.1 : ℝ) + 1) * (t.1 : ℝ) / ((N : ℝ) + 1)))

/-- Definitional unfolding of `mdftMatrix`. -/
theorem mdftMatrix_def (N : ℕ) :
    mdftMatrix N = Matrix.of fun i t ↦
      Complex.exp (Complex.I * ↑(2 * Real.pi * ((i.1 : ℝ) + 1) * (t.1 : ℝ) / ((N : ℝ) + 1))) := by
  rfl

/-- Entry evaluation of `mdftMatrix`. -/
@[simp] theorem mdftMatrix_apply (N : ℕ) (i : Fin N) (t : Fin (N + 1)) :
    mdftMatrix N i t =
      Complex.exp (Complex.I * ↑(2 * Real.pi * ((i.1 : ℝ) + 1) * (t.1 : ℝ) / ((N : ℝ) + 1))) := by
  rfl

/-- Every entry of the MDFT training phase matrix $\boldsymbol{\Phi}^{\mathrm{MD}}$ has unit
modulus. -/
theorem isUnitModulusMatrix_mdftMatrix (N : ℕ) : IsUnitModulusMatrix (mdftMatrix N) :=
  (isUnitModulusMatrix_iff _).mpr fun _ _ ↦ norm_exp_I_mul_ofReal _

/-- Every entry in the initial ($t = 0$) column of $\boldsymbol{\Phi}^{\mathrm{MD}}$ equals $1$. -/
theorem mdftMatrix_col_zero (N : ℕ) (i : Fin N) : mdftMatrix N i 0 = 1 := by
  simp [mdftMatrix]

/-- Trace of the MDFT phase correlation matrix $\mathrm{tr}(\boldsymbol{\Omega}^{\mathrm{MD}}) =
(N + 1) N$. -/
theorem trace_phaseCorrMatrix_mdftMatrix (N : ℕ) :
    Matrix.trace (phaseCorrMatrix (mdftMatrix N)) = ((N : ℂ) + 1) * (N : ℂ) := by
  have h := trace_phaseCorrMatrix (isUnitModulusMatrix_mdftMatrix N)
  push_cast at h
  exact h

/-- Conjugate row-sum vector identity (Section V, Eq. ):
$\boldsymbol{\omega}^{\mathrm{MD}} = \mathbf{0}^{N \times 1}$. -/
@[simp] theorem phaseSumVec_mdftMatrix (N : ℕ) : phaseSumVec (mdftMatrix N) = 0 := by
  ext i
  rw [phaseSumVec_apply, Pi.zero_apply]
  let q : ℤ := -((i.1 : ℤ) + 1)
  have hq0 : q ≠ 0 := by dsimp [q]; omega
  have hqm : |q| < ((N + 1 : ℕ) : ℤ) := by
    have hi : i.1 < N := i.2
    dsimp [q]; rw [abs_neg, abs_of_pos (by omega)]; omega
  have hrewrite :
      (∑ t : Fin (N + 1), star (mdftMatrix N i t)) =
        ∑ t : Fin (N + 1),
          Complex.exp
            (Complex.I * ↑(2 * Real.pi * (q : ℝ) * (t.1 : ℝ) / ((N + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mdftMatrix_apply, star_exp_I_mul_ofReal]
    congr 2; dsimp [q]; push_cast; ring
  rw [hrewrite]
  exact sum_root_of_unity_eq_zero hq0 hqm

/-- Phase correlation matrix identity (Section V, Eq. ):
$\boldsymbol{\Omega}^{\mathrm{MD}} = (N + 1)\mathbf{I}_N$. -/
@[simp] theorem phaseCorrMatrix_mdftMatrix (N : ℕ) :
    phaseCorrMatrix (mdftMatrix N) = ((N : ℂ) + 1) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i k
  by_cases hik : i = k
  · subst hik
    rw [phaseCorrMatrix_diag_of_isUnitModulusMatrix (isUnitModulusMatrix_mdftMatrix N) i]
    simp
  · rw [phaseCorrMatrix_apply]
    have hne : (1 : Matrix (Fin N) (Fin N) ℂ) i k = 0 := Matrix.one_apply_ne hik
    rw [Matrix.smul_apply, hne, smul_zero]
    let q : ℤ := (k.1 : ℤ) - (i.1 : ℤ)
    have hq0 : q ≠ 0 := by dsimp [q]; intro h; apply hik; ext; omega
    have hqm : |q| < ((N + 1 : ℕ) : ℤ) := by
      have hi : i.1 < N := i.2; have hk : k.1 < N := k.2
      dsimp [q]; rw [abs_lt]; omega
    have hrewrite :
        (∑ t : Fin (N + 1), star (mdftMatrix N i t) * mdftMatrix N k t) =
          ∑ t : Fin (N + 1),
            Complex.exp
              (Complex.I * ↑(2 * Real.pi * (q : ℝ) * (t.1 : ℝ) / ((N + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mdftMatrix_apply, mdftMatrix_apply, star_exp_I_mul_exp_I]
      congr 2; dsimp [q]; push_cast; ring
    rw [hrewrite]
    exact sum_root_of_unity_eq_zero hq0 hqm

/-- Explicit inverse $(\boldsymbol{\Omega}^{\mathrm{MD}})^{-1} = (N + 1)^{-1} \mathbf{I}_N$. -/
theorem inv_phaseCorrMatrix_mdftMatrix (N : ℕ) :
    (phaseCorrMatrix (mdftMatrix N))⁻¹ = ((N : ℂ) + 1)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  apply Matrix.inv_eq_right_inv
  rw [phaseCorrMatrix_mdftMatrix, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ hN1, one_smul]

/-- Under the MDFT training phase design, the Schur scalar $\alpha^{\mathrm{MD}}$ equals
$N + 1$. -/
theorem schurScalar_mdftMatrix (N : ℕ) (OmegaInv : Matrix (Fin N) (Fin N) ℂ) :
    schurScalar (N + 1) (phaseSumVec (mdftMatrix N)) OmegaInv = ((N : ℂ) + 1) := by
  rw [phaseSumVec_mdftMatrix, schurScalar_zero_omega]
  push_cast; rfl

/-- Upper-left Gram block under MDFT (Section V, Eq. ):
$\mathbf{A}^{\mathrm{MD}} = M \bar{\beta}^{\mathrm{BR}}(N + 1)\mathbf{I}_N$. -/
theorem blockA_mdftMatrix {M N : ℕ} {betaBarBR : ℝ} (hbeta : 0 ≤ betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) :
    gramBlockA (losChannelBR betaBarBR aB aR) (mdftMatrix N) =
      ((M : ℂ) * ↑betaBarBR * ((N : ℂ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [gramBlockA_losChannelBR hbeta haB, phaseCorrMatrix_mdftMatrix, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, risSteeringDiag_mul_conjTranspose haR, smul_smul]

/-- Cross-block under MDFT (Section V, Eq. ):
$\mathbf{C}^{\mathrm{MD}} = \mathbf{0}^{M \times N}$. -/
@[simp] theorem blockC_mdftMatrix {M N : ℕ} (betaBarBR : ℝ) (aB : Fin M → ℂ) (aR : Fin N → ℂ) :
    gramBlockC (losChannelBR betaBarBR aB aR) (mdftMatrix N) = 0 := by
  rw [gramBlockC_losChannelBR, phaseSumVec_mdftMatrix, star_zero]
  ext m n
  simp

/-! ### Stage 1 LoS Gram Invertibility Criterion and MDFT Invertibility -/

/-- General invertibility criterion for the Stage 1 LoS Gram matrix $\hat{\mathbf{V}}^\dagger
\hat{\mathbf{V}}$ whenever $\boldsymbol{\Omega}$ has explicit two-sided Hermitian inverse
`OmegaInv` and nonzero Schur scalar $\alpha = \tau_1 - \boldsymbol{\omega}^\dagger
\boldsymbol{\Omega}^{-1} \boldsymbol{\omega} \ne 0$. -/
theorem isUnit_estObsGram_of_omegaInv {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {Phi : Matrix (Fin N) (Fin tau1) ℂ} {OmegaInv : Matrix (Fin N) (Fin N) ℂ}
    (hOmegaL : OmegaInv * phaseCorrMatrix Phi = 1)
    (hOmegaR : phaseCorrMatrix Phi * OmegaInv = 1)
    (hHerm : OmegaInv.conjTranspose = OmegaInv)
    (halpha : schurScalar tau1 (phaseSumVec Phi) OmegaInv ≠ 0) :
    IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi) := by
  have hrhoC : (rho : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hrho
  let Hbar := losChannelBR betaBarBR aB aR
  let G := Matrix.fromBlocks (gramBlockA Hbar Phi) (gramBlockC Hbar Phi).conjTranspose
    (gramBlockC Hbar Phi) (gramBlockD M tau1)
  let X := noiseInvMatrix tau1 betaBarBR aB aR OmegaInv (phaseSumVec Phi)
    (schurScalar tau1 (phaseSumVec Phi) OmegaInv)
  have hGX : G * X = 1 :=
    gramBlocks_mul_noiseInvMatrix hM htau1 hbeta haB haR Phi hOmegaR hHerm halpha
  have hXG : X * G = 1 :=
    noiseInvMatrix_mul_gramBlocks hM htau1 hbeta haB haR Phi hOmegaL hHerm halpha
  rw [conjTranspose_mul_estObsMatrix (le_of_lt hrho)]
  exact ⟨⟨(rho : ℂ) • G, (rho : ℂ)⁻¹ • X,
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hrhoC, one_smul, hGX],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hrhoC, one_smul, hXG]⟩,
    rfl⟩

/-- The Stage 1 LoS Gram matrix $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ under the MDFT
training phase design $\boldsymbol{\Phi}^{\mathrm{MD}}$ is always invertible whenever $M \ne 0$,
$\rho > 0$, $\bar{\beta}^{\mathrm{BR}} > 0$, and steering vectors have unit modulus. -/
theorem isUnit_estObsGram_mdftMatrix {M N : ℕ} (hM : M ≠ 0) {rho betaBarBR : ℝ} (hrho : 0 < rho)
    (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) :
    IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) (mdftMatrix N)).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) (mdftMatrix N)) := by
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  let OmegaInv : Matrix (Fin N) (Fin N) ℂ :=
    ((N : ℂ) + 1)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hOmegaL : OmegaInv * phaseCorrMatrix (mdftMatrix N) = 1 := by
    dsimp [OmegaInv]
    rw [phaseCorrMatrix_mdftMatrix, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hN1, one_smul]
  have hOmegaR : phaseCorrMatrix (mdftMatrix N) * OmegaInv = 1 := by
    dsimp [OmegaInv]
    rw [phaseCorrMatrix_mdftMatrix, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hN1, one_smul]
  have hHerm : OmegaInv.conjTranspose = OmegaInv := by
    dsimp [OmegaInv]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    congr 1; simp only [star_inv₀, star_add, star_natCast, star_one]
  have halpha : schurScalar (N + 1) (phaseSumVec (mdftMatrix N)) OmegaInv ≠ 0 := by
    rw [schurScalar_mdftMatrix]; exact hN1
  exact isUnit_estObsGram_of_omegaInv hM (Nat.succ_ne_zero N) hrho hbeta haB haR
    hOmegaL hOmegaR hHerm halpha

/-! ### Appendix A: Spectral Cauchy-Schwarz Inequality and Genuine Matrix-Level Theorem 1 -/

/-- Cauchy-Schwarz inequality on positive eigenvalues $\lambda_1, \dots, \lambda_N > 0$
(Appendix A, Eq. ):
$N^2 \le (\sum_{i=1}^N \lambda_i) (\sum_{i=1}^N \lambda_i^{-1})$. -/
theorem eigenvalue_cauchy_schwarz {N : ℕ} (lam : Fin N → ℝ) (hlam : ∀ i : Fin N, 0 < lam i) :
    (N : ℝ) ^ 2 ≤ (∑ i : Fin N, lam i) * (∑ i : Fin N, (lam i)⁻¹) := by
  let f : Fin N → ℝ := fun i ↦ Real.sqrt (lam i)
  let g : Fin N → ℝ := fun i ↦ Real.sqrt (lam i)⁻¹
  have hfg : (∑ i : Fin N, f i * g i) = (N : ℝ) := by
    calc
      (∑ i : Fin N, f i * g i) = ∑ _i : Fin N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : 0 < lam i := hlam i
        dsimp [f, g]
        rw [← Real.sqrt_mul (le_of_lt hi), mul_inv_cancel₀ (ne_of_gt hi), Real.sqrt_one]
      _ = (N : ℝ) := by simp
  have hf2 : (∑ i : Fin N, f i ^ 2) = ∑ i : Fin N, lam i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (le_of_lt (hlam i))
  have hg2 : (∑ i : Fin N, g i ^ 2) = ∑ i : Fin N, (lam i)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (inv_nonneg.mpr (le_of_lt (hlam i)))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) f g
  rw [hfg, hf2, hg2] at hcs
  exact hcs

/-- Square-root form of Appendix A Eq. :
$N = \sum_{i=1}^N \sqrt{\lambda_i}\sqrt{\lambda_i^{-1}} \le
\sqrt{(\sum_{i=1}^N \lambda_i)(\sum_{i=1}^N \lambda_i^{-1})}$. -/
theorem eigenvalue_cauchy_schwarz_sqrt {N : ℕ} (lam : Fin N → ℝ)
    (hlam : ∀ i : Fin N, 0 < lam i) :
    (N : ℝ) ≤ Real.sqrt ((∑ i : Fin N, lam i) * (∑ i : Fin N, (lam i)⁻¹)) := by
  rw [← Real.sqrt_sq (Nat.cast_nonneg N)]
  exact Real.sqrt_le_sqrt (eigenvalue_cauchy_schwarz lam hlam)

/-- Genuine matrix-level Cauchy-Schwarz trace inequality: for any positive-definite $N \times N$
complex matrix $\mathbf{P} \succ 0$, $N^2 \le \mathrm{Re}(\mathrm{tr}(\mathbf{P})) \cdot
\mathrm{Re}(\mathrm{tr}(\mathbf{P}^{-1}))$. -/
theorem posDef_sq_card_le_re_trace_mul_re_trace_inv {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.PosDef) :
    (N : ℝ) ^ 2 ≤ (Matrix.trace P).re * (Matrix.trace P⁻¹).re := by
  let lam : Fin N → ℝ := fun i ↦ hP.isHermitian.eigenvalues i
  have hlam_pos : ∀ i : Fin N, 0 < lam i := fun i ↦ hP.eigenvalues_pos i
  have hcs := eigenvalue_cauchy_schwarz lam hlam_pos
  have htrP : (Matrix.trace P).re = ∑ i : Fin N, lam i := by
    rw [hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [lam]
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heig_P : ∀ i : Fin N, lam i = hP.isHermitian.eigenvaluesInc (e.symm i).rev := fun i ↦ by
    dsimp [lam]
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
      ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hP.isHermitian (e.symm i)]
    exact congrArg hP.isHermitian.eigenvalues (Equiv.apply_symm_apply e i).symm
  have htrPInv : (Matrix.trace P⁻¹).re = ∑ i : Fin N, (lam i)⁻¹ := by
    rw [hP.inv.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    have hre : (∑ i : Fin N, ((RCLike.ofReal (K := ℂ) (hP.inv.isHermitian.eigenvalues i))).re) =
        ∑ i : Fin N, hP.inv.isHermitian.eigenvalues i :=
      Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
    rw [hre]
    have hsum_eig : (∑ i : Fin N, hP.inv.isHermitian.eigenvalues i) =
        ∑ j : Fin (Fintype.card (Fin N)), hP.inv.isHermitian.eigenvalues₀ j := by
      refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
      rw [← hP.inv.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm i),
        Equiv.apply_symm_apply e i]
    have hsum_inv : (∑ i : Fin N, (lam i)⁻¹) =
        ∑ j : Fin (Fintype.card (Fin N)), (hP.isHermitian.eigenvaluesInc j)⁻¹ := by
      refine Fintype.sum_equiv (e.symm.trans Fin.revPerm) _ _ fun i ↦ ?_
      rw [heig_P i]
      rfl
    rw [hsum_eig, hsum_inv]
    exact Finset.sum_congr rfl fun j _ ↦ hP.eigenvalues₀_inv j
  rw [htrP, htrPInv]
  exact hcs

/-- Appendix A Eq.  matrix trace lower bound: for any unit-modulus training
phase matrix $\boldsymbol{\Phi} \in \mathbb{C}^{N \times \tau_1}$ with $\tau_1 > 0$ whose phase
correlation matrix $\boldsymbol{\Omega}$ is positive definite,
$N / \tau_1 \le \mathrm{Re}(\mathrm{tr}(\boldsymbol{\Omega}^{-1}))$. -/
theorem re_trace_inv_phaseCorrMatrix_ge {N tau1 : ℕ} (htau1 : 0 < tau1)
    {Phi : Matrix (Fin N) (Fin tau1) ℂ} (hPhi : IsUnitModulusMatrix Phi)
    (hPD : (phaseCorrMatrix Phi).PosDef) :
    (N : ℝ) / (tau1 : ℝ) ≤ (Matrix.trace (phaseCorrMatrix Phi)⁻¹).re := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have htau1R : (0 : ℝ) < (tau1 : ℝ) := Nat.cast_pos.mpr htau1
    have hcs := posDef_sq_card_le_re_trace_mul_re_trace_inv hPD
    have htr : (Matrix.trace (phaseCorrMatrix Phi)).re = (tau1 : ℝ) * (N : ℝ) := by
      rw [trace_phaseCorrMatrix hPhi]
      have hcast : ((tau1 : ℂ) * (N : ℂ)) = (((tau1 : ℝ) * (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [htr] at hcs
    rw [div_le_iff₀ htau1R]
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    nlinarith [sq_nonneg (N : ℝ)]

/-! ### Appendix A: Exact Block Trace Formulae and Genuine Matrix-Level Theorem 1 -/

private theorem trace_conj_risSteeringDiag {N : ℕ} {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (P : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (risSteeringDiag aR * P * (risSteeringDiag aR).conjTranspose) =
      Matrix.trace P := by
  rw [Matrix.trace_mul_cycle, conjTranspose_mul_risSteeringDiag haR, Matrix.one_mul]

private theorem trace_mul_vecOuterSelf_mul {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (omega : Fin N → ℂ) :
    Matrix.trace (P * Matrix.vecMulVec omega (star omega) * P) = quadFormVec (P * P) omega := by
  rw [Matrix.trace, quadFormVec_def]
  calc
    (∑ i : Fin N, Matrix.diag (P * Matrix.vecMulVec omega (star omega) * P) i) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, star (omega j) * (P j i * P i k) * omega k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.vecMulVec_apply, Pi.star_apply]; ring
    _ = ∑ j : Fin N, ∑ k : Fin N, star (omega j) * (P * P) j k * omega k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]

/-- Exact complex trace identity for the upper-left noise covariance block $\mathbf{X}_{11}$
(Appendix A): $\mathrm{tr}(\mathbf{X}_{11}) = (M \bar{\beta}^{\mathrm{BR}})^{-1}
[\mathrm{tr}(\boldsymbol{\Omega}^{-1}) + \alpha^{-1} \boldsymbol{\omega}^\dagger
\boldsymbol{\Omega}^{-2} \boldsymbol{\omega}]$. -/
theorem trace_noiseInvX11 {M N : ℕ} (hM : M ≠ 0) {betaBarBR : ℝ} (hbeta : betaBarBR ≠ 0)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (omega : Fin N → ℂ)
    {alpha : ℂ} (halpha : alpha ≠ 0) :
    Matrix.trace (noiseInvX11 M betaBarBR aR OmegaInv omega alpha) =
      ((M : ℂ) * ↑betaBarBR)⁻¹ *
        (Matrix.trace OmegaInv + alpha⁻¹ * quadFormVec (OmegaInv * OmegaInv) omega) := by
  have hMbeta : (M : ℂ) * ↑betaBarBR ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hM) (Complex.ofReal_ne_zero.mpr hbeta)
  have hfactor :
      ((M : ℂ) * ↑betaBarBR)⁻¹ *
          (Matrix.trace OmegaInv + alpha⁻¹ * quadFormVec (OmegaInv * OmegaInv) omega) =
        (((M : ℂ) * ↑betaBarBR) / ((M : ℂ) * ↑betaBarBR) * ((M : ℂ) * ↑betaBarBR)⁻¹) *
          (Matrix.trace OmegaInv +
            (alpha / alpha * alpha⁻¹) * quadFormVec (OmegaInv * OmegaInv) omega) := by
    rw [div_self hMbeta, div_self halpha, one_mul, one_mul]
  rw [hfactor, div_self hMbeta, div_self halpha, one_mul, one_mul,
    noiseInvX11_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, trace_conj_risSteeringDiag haR]
  have hassoc :
      risSteeringDiag aR * OmegaInv * Matrix.vecMulVec omega (star omega) * OmegaInv *
          (risSteeringDiag aR).conjTranspose =
        risSteeringDiag aR * (OmegaInv * Matrix.vecMulVec omega (star omega) * OmegaInv) *
          (risSteeringDiag aR).conjTranspose := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, trace_conj_risSteeringDiag haR, trace_mul_vecOuterSelf_mul]

/-- Exact complex trace identity for the lower-right noise covariance block $\mathbf{X}_{22}$
(Appendix A): $\mathrm{tr}(\mathbf{X}_{22}) = \tau_1^{-1} [M + \alpha^{-1}
\boldsymbol{\omega}^\dagger \boldsymbol{\Omega}^{-1} \boldsymbol{\omega}]$. -/
theorem trace_noiseInvX22 {M N : ℕ} (hM : M ≠ 0) {tau1 : ℕ} (htau1 : tau1 ≠ 0) {aB : Fin M → ℂ}
    (haB : IsUnitModulusVec aB) (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (omega : Fin N → ℂ)
    {alpha : ℂ} (halpha : alpha ≠ 0) :
    Matrix.trace (noiseInvX22 tau1 aB OmegaInv omega alpha) =
      (tau1 : ℂ)⁻¹ * ((M : ℂ) + alpha⁻¹ * quadFormVec OmegaInv omega) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
  have htr_outer : Matrix.trace (Matrix.vecMulVec aB (star aB)) = (M : ℂ) := by
    rw [Matrix.trace]
    simpa [Matrix.vecMulVec_apply] using sum_mul_star_self_of_isUnitModulusVec haB
  rw [noiseInvX22_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_fin, Matrix.trace_smul, smul_eq_mul, htr_outer]
  field_simp [hMC, htau1C, halpha]

/-- Real trace functional $\mathrm{tr}(\mathbf{X}_{11}) = (M \bar{\beta}^{\mathrm{BR}})^{-1}
(\mathrm{tr}(\boldsymbol{\Omega}^{-1}) + \alpha^{-1} \boldsymbol{\omega}^\dagger
\boldsymbol{\Omega}^{-2} \boldsymbol{\omega})$. -/
noncomputable def traceNoiseX11 (M : ℕ) (betaBarBR traceOmegaInv alpha quadOmegaSq : ℝ) : ℝ :=
  ((M : ℝ) * betaBarBR)⁻¹ * (traceOmegaInv + alpha⁻¹ * quadOmegaSq)

/-- Definitional unfolding of `traceNoiseX11`. -/
theorem traceNoiseX11_def (M : ℕ) (betaBarBR traceOmegaInv alpha quadOmegaSq : ℝ) :
    traceNoiseX11 M betaBarBR traceOmegaInv alpha quadOmegaSq =
      ((M : ℝ) * betaBarBR)⁻¹ * (traceOmegaInv + alpha⁻¹ * quadOmegaSq) := by rfl

/-- Real trace functional $\mathrm{tr}(\mathbf{X}_{22}) = \tau_1^{-1}(M + \alpha^{-1}
\boldsymbol{\omega}^\dagger \boldsymbol{\Omega}^{-1} \boldsymbol{\omega})$. -/
noncomputable def traceNoiseX22 (M tau1 : ℕ) (alpha quadOmega : ℝ) : ℝ :=
  (tau1 : ℝ)⁻¹ * ((M : ℝ) + alpha⁻¹ * quadOmega)

/-- Definitional unfolding of `traceNoiseX22`. -/
theorem traceNoiseX22_def (M tau1 : ℕ) (alpha quadOmega : ℝ) :
    traceNoiseX22 M tau1 alpha quadOmega =
      (tau1 : ℝ)⁻¹ * ((M : ℝ) + alpha⁻¹ * quadOmega) := by rfl

/-- Exact MDFT value $\mathrm{Re}(\mathrm{tr}(\mathbf{X}_{11}^{\mathrm{MD}})) =
\frac{N}{M \bar{\beta}^{\mathrm{BR}}(N + 1)}$. -/
theorem re_trace_noiseInvX11_mdftMatrix {M N : ℕ} (hM : M ≠ 0) {betaBarBR : ℝ}
    (hbeta : betaBarBR ≠ 0) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) :
    (Matrix.trace (noiseInvX11 M betaBarBR aR (phaseCorrMatrix (mdftMatrix N))⁻¹
      (phaseSumVec (mdftMatrix N))
      (schurScalar (N + 1) (phaseSumVec (mdftMatrix N))
        (phaseCorrMatrix (mdftMatrix N))⁻¹))).re =
      traceNoiseX11 M betaBarBR ((N : ℝ) / ((N : ℝ) + 1)) ((N : ℝ) + 1) 0 := by
  have halpha : schurScalar (N + 1) (phaseSumVec (mdftMatrix N))
      (phaseCorrMatrix (mdftMatrix N))⁻¹ ≠ 0 := by
    rw [phaseSumVec_mdftMatrix, schurScalar_zero_omega]
    exact_mod_cast Nat.succ_ne_zero N
  rw [trace_noiseInvX11 hM hbeta haR _ _ halpha, phaseSumVec_mdftMatrix, quadFormVec_zero,
    mul_zero, add_zero, inv_phaseCorrMatrix_mdftMatrix, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin]
  have hcast :
      ((M : ℂ) * ↑betaBarBR)⁻¹ * (((N : ℂ) + 1)⁻¹ * (N : ℂ)) =
        (((traceNoiseX11 M betaBarBR ((N : ℝ) / ((N : ℝ) + 1)) ((N : ℝ) + 1) 0) : ℝ) : ℂ) := by
    rw [traceNoiseX11_def, mul_zero, add_zero, div_eq_inv_mul]
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- Exact MDFT value $\mathrm{Re}(\mathrm{tr}(\mathbf{X}_{22}^{\mathrm{MD}})) =
\frac{M}{N + 1}$. -/
theorem re_trace_noiseInvX22_mdftMatrix {M N : ℕ} (hM : M ≠ 0) {aB : Fin M → ℂ}
    (haB : IsUnitModulusVec aB) :
    (Matrix.trace (noiseInvX22 (N + 1) aB (phaseCorrMatrix (mdftMatrix N))⁻¹
      (phaseSumVec (mdftMatrix N))
      (schurScalar (N + 1) (phaseSumVec (mdftMatrix N))
        (phaseCorrMatrix (mdftMatrix N))⁻¹))).re =
      traceNoiseX22 M (N + 1) ((N : ℝ) + 1) 0 := by
  have halpha : schurScalar (N + 1) (phaseSumVec (mdftMatrix N))
      (phaseCorrMatrix (mdftMatrix N))⁻¹ ≠ 0 := by
    rw [phaseSumVec_mdftMatrix, schurScalar_zero_omega]
    exact_mod_cast Nat.succ_ne_zero N
  rw [trace_noiseInvX22 hM (Nat.succ_ne_zero N) haB _ _ halpha, phaseSumVec_mdftMatrix,
    quadFormVec_zero, mul_zero, add_zero]
  have hcast :
      ((N + 1 : ℕ) : ℂ)⁻¹ * (M : ℂ) =
        (((traceNoiseX22 M (N + 1) ((N : ℝ) + 1) 0) : ℝ) : ℂ) := by
    rw [traceNoiseX22_def]; push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- Closed-form MDFT trace value $\mathrm{tr}(\mathbf{X}_{11}^{\mathrm{MD}}) =
N (M \bar{\beta}^{\mathrm{BR}} (N + 1))^{-1}$. -/
theorem traceNoiseX11_mdft {M : ℕ} (hM : M ≠ 0) (N : ℕ) {betaBarBR : ℝ} (hbeta : betaBarBR ≠ 0) :
    traceNoiseX11 M betaBarBR ((N : ℝ) / ((N : ℝ) + 1)) ((N : ℝ) + 1) 0 =
      (N : ℝ) / ((M : ℝ) * betaBarBR * ((N : ℝ) + 1)) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [traceNoiseX11_def, mul_zero, add_zero]
  field_simp [hMR, hbeta, hN1]

/-- Closed-form MDFT trace value $\mathrm{tr}(\mathbf{X}_{22}^{\mathrm{MD}}) = M (N + 1)^{-1}$. -/
theorem traceNoiseX22_mdft (M N : ℕ) :
    traceNoiseX22 M (N + 1) ((N : ℝ) + 1) 0 = (M : ℝ) / ((N : ℝ) + 1) := by
  rw [traceNoiseX22_def]; push_cast; ring

/-- Matrix-level optimality on $\mathbf{X}_{11}$: for any unit-modulus training phase matrix
$\boldsymbol{\Phi} \in \mathbb{C}^{N \times (N + 1)}$ with invertible Stage 1 LoS Gram matrix
$\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$,
$\mathrm{Re}(\mathrm{tr}(\mathbf{X}_{11}^{\mathrm{MD}})) \le
\mathrm{Re}(\mathrm{tr}(\mathbf{X}_{11}(\boldsymbol{\Phi})))$. -/
theorem re_trace_noiseInvX11_ge_mdft {M N : ℕ} (hM : M ≠ 0) {rho betaBarBR : ℝ} (hrho : 0 < rho)
    (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {Phi : Matrix (Fin N) (Fin (N + 1)) ℂ} (hPhi : IsUnitModulusMatrix Phi)
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    let X11_md := noiseInvX11 M betaBarBR aR (phaseCorrMatrix (mdftMatrix N))⁻¹
      (phaseSumVec (mdftMatrix N))
      (schurScalar (N + 1) (phaseSumVec (mdftMatrix N)) (phaseCorrMatrix (mdftMatrix N))⁻¹)
    let X11_Phi := noiseInvX11 M betaBarBR aR (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)
      (schurScalar (N + 1) (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹)
    (Matrix.trace X11_md).re ≤ (Matrix.trace X11_Phi).re := by
  intro X11_md X11_Phi
  have hPD := posDef_phaseCorrMatrix_of_isUnit_estObsGram hM (Nat.succ_ne_zero N) hrho hbeta haB haR
    hUnit
  have halpha := schurScalar_pos_of_isUnit_estObsGram hM (Nat.succ_ne_zero N) hrho hbeta haB haR
    hUnit (Phi := Phi)
  have hq2 := quadFormVec_sq_inv_phaseCorrMatrix_nonneg Phi
  have hOmegaInvPD := posDef_inv_phaseCorrMatrix_of_isUnit_estObsGram hM (Nat.succ_ne_zero N)
    hrho hbeta haB haR hUnit (Phi := Phi)
  have htr_re : (Matrix.trace (phaseCorrMatrix Phi)⁻¹).im = 0 := by
    have htr := hOmegaInvPD.isHermitian.trace_eq_sum_eigenvalues
    rw [htr, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ ↦ Complex.ofReal_im _
  set alpha := schurScalar (N + 1) (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹
  have halpha_ne : alpha ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; rw [Complex.zero_re] at hre; linarith [halpha.1]
  set trInv := Matrix.trace (phaseCorrMatrix Phi)⁻¹
  set q2 := quadFormVec ((phaseCorrMatrix Phi)⁻¹ * (phaseCorrMatrix Phi)⁻¹) (phaseSumVec Phi)
  have hre_Phi : (Matrix.trace X11_Phi).re =
      ((M : ℝ) * betaBarBR)⁻¹ * (trInv.re + (alpha.re)⁻¹ * q2.re) := by
    dsimp [X11_Phi]
    rw [trace_noiseInvX11 hM (ne_of_gt hbeta) haR _ _ halpha_ne]
    have hMbeta : (((M : ℂ) * ↑betaBarBR)⁻¹) = ((((M : ℝ) * betaBarBR)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    have halpha_eq : alpha = (alpha.re : ℂ) := Complex.ext rfl halpha.2
    have halpha_cast : alpha⁻¹ = ((alpha.re⁻¹ : ℝ) : ℂ) := by
      rw [halpha_eq]; push_cast; rfl
    have htr_cast : trInv = (trInv.re : ℂ) := Complex.ext rfl htr_re
    have hq2_cast : q2 = (q2.re : ℂ) := Complex.ext rfl hq2.2
    have hprod : ((M : ℂ) * ↑betaBarBR)⁻¹ * (trInv + alpha⁻¹ * q2) =
        ((((M : ℝ) * betaBarBR)⁻¹ * (trInv.re + alpha.re⁻¹ * q2.re) : ℝ) : ℂ) := by
      rw [hMbeta, halpha_cast, htr_cast, hq2_cast]
      push_cast; rfl
    exact (congrArg Complex.re hprod).trans (Complex.ofReal_re _)
  rw [re_trace_noiseInvX11_mdftMatrix hM (ne_of_gt hbeta) haR, traceNoiseX11_def, mul_zero,
    add_zero, hre_Phi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlb := re_trace_inv_phaseCorrMatrix_ge (Nat.succ_pos N) hPhi hPD
  push_cast at hlb
  have hqterm : 0 ≤ alpha.re⁻¹ * q2.re := mul_nonneg (inv_nonneg.mpr (le_of_lt halpha.1)) hq2.1
  linarith

/-- Matrix-level optimality on $\mathbf{X}_{22}$: for any unit-modulus training phase matrix
$\boldsymbol{\Phi} \in \mathbb{C}^{N \times (N + 1)}$ with invertible Stage 1 LoS Gram matrix
$\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$,
$\mathrm{Re}(\mathrm{tr}(\mathbf{X}_{22}^{\mathrm{MD}})) \le
\mathrm{Re}(\mathrm{tr}(\mathbf{X}_{22}(\boldsymbol{\Phi})))$. -/
theorem re_trace_noiseInvX22_ge_mdft {M N : ℕ} (hM : M ≠ 0) {rho betaBarBR : ℝ} (hrho : 0 < rho)
    (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) {Phi : Matrix (Fin N) (Fin (N + 1)) ℂ}
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    let X22_md := noiseInvX22 (N + 1) aB (phaseCorrMatrix (mdftMatrix N))⁻¹
      (phaseSumVec (mdftMatrix N))
      (schurScalar (N + 1) (phaseSumVec (mdftMatrix N)) (phaseCorrMatrix (mdftMatrix N))⁻¹)
    let X22_Phi := noiseInvX22 (N + 1) aB (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)
      (schurScalar (N + 1) (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹)
    (Matrix.trace X22_md).re ≤ (Matrix.trace X22_Phi).re := by
  intro X22_md X22_Phi
  have halpha := schurScalar_pos_of_isUnit_estObsGram hM (Nat.succ_ne_zero N) hrho hbeta haB haR
    hUnit (Phi := Phi)
  have hq1 := quadFormVec_inv_phaseCorrMatrix_nonneg Phi
  set alpha := schurScalar (N + 1) (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹
  have halpha_ne : alpha ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; rw [Complex.zero_re] at hre; linarith [halpha.1]
  set q1 := quadFormVec (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)
  have hre_Phi : (Matrix.trace X22_Phi).re =
      ((N : ℝ) + 1)⁻¹ * ((M : ℝ) + (alpha.re)⁻¹ * q1.re) := by
    dsimp [X22_Phi]
    rw [trace_noiseInvX22 hM (Nat.succ_ne_zero N) haB _ _ halpha_ne]
    have htau : (((N + 1 : ℕ) : ℂ)⁻¹) = ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have halpha_eq : alpha = (alpha.re : ℂ) := Complex.ext rfl halpha.2
    have halpha_cast : alpha⁻¹ = ((alpha.re⁻¹ : ℝ) : ℂ) := by
      rw [halpha_eq]; push_cast; rfl
    have hq1_cast : q1 = (q1.re : ℂ) := Complex.ext rfl hq1.2
    have hprod : ((N + 1 : ℕ) : ℂ)⁻¹ * ((M : ℂ) + alpha⁻¹ * q1) =
        ((((N : ℝ) + 1)⁻¹ * ((M : ℝ) + alpha.re⁻¹ * q1.re) : ℝ) : ℂ) := by
      rw [htau, halpha_cast, hq1_cast]
      push_cast; rfl
    exact (congrArg Complex.re hprod).trans (Complex.ofReal_re _)
  rw [re_trace_noiseInvX22_mdftMatrix hM haB, traceNoiseX22_def, mul_zero, add_zero, hre_Phi]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hqterm : 0 ≤ alpha.re⁻¹ * q1.re := mul_nonneg (inv_nonneg.mpr (le_of_lt halpha.1)) hq1.1
  linarith

private theorem re_trace_vecMulVec_self_star_nonneg {K : ℕ} (y : Fin K → ℂ) :
    0 ≤ (Matrix.trace (Matrix.vecMulVec y (star y))).re := by
  have htr : (Matrix.trace (Matrix.vecMulVec y (star y))).re = ∑ k : Fin K, ‖y k‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- **Theorem 1** (`Result 1`, ): Global optimality of the MDFT training phase
matrix $\boldsymbol{\Phi}^{\mathrm{MD}}$ over all $N \times (N + 1)$ unit-modulus training phase
matrices $\boldsymbol{\Phi}$ with invertible Stage 1 LoS Gram matrix $\hat{\mathbf{V}}^\dagger
\hat{\mathbf{V}}$. Because $\mathrm{tr}(\mathbf{Y}_{11}\mathbf{Y}_{11}^\dagger)$ is invariant across
all valid training phase designs, $\mathrm{tr}(\mathbf{Y}_{22}^{\mathrm{MD}}
\mathbf{Y}_{22}^{\mathrm{MD}\dagger}) = 0 \le \mathrm{tr}(\mathbf{Y}_{22}\mathbf{Y}_{22}^\dagger)$,
and $\boldsymbol{\Phi}^{\mathrm{MD}}$ minimizes both $\mathrm{tr}(\mathbf{X}_{11})$ and
$\mathrm{tr}(\mathbf{X}_{22})$, MDFT minimizes the total Stage 1 channel estimation error variance
$\mathrm{tr}(\mathbf{X}_{11} + \mathbf{X}_{22} + \mathbf{Y}_{11}\mathbf{Y}_{11}^\dagger +
\mathbf{Y}_{22}\mathbf{Y}_{22}^\dagger)$. -/
theorem mdft_optimal_total_error_variance {M N : ℕ} (hM : M ≠ 0) {rho betaBarBR : ℝ}
    (hrho : 0 < rho) (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (HtildeBR : Matrix (Fin M) (Fin N) ℂ)
    (hRU : Fin N → ℂ) {Phi : Matrix (Fin N) (Fin (N + 1)) ℂ} (hPhi : IsUnitModulusMatrix Phi)
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi)) :
    let Hbar := losChannelBR betaBarBR aB aR
    let PhiMD := mdftMatrix N
    let X11_md := noiseInvX11 M betaBarBR aR (phaseCorrMatrix PhiMD)⁻¹ (phaseSumVec PhiMD)
      (schurScalar (N + 1) (phaseSumVec PhiMD) (phaseCorrMatrix PhiMD)⁻¹)
    let X21_md := noiseInvX21 betaBarBR aB aR (phaseCorrMatrix PhiMD)⁻¹ (phaseSumVec PhiMD)
      (schurScalar (N + 1) (phaseSumVec PhiMD) (phaseCorrMatrix PhiMD)⁻¹)
    let X22_md := noiseInvX22 (N + 1) aB (phaseCorrMatrix PhiMD)⁻¹ (phaseSumVec PhiMD)
      (schurScalar (N + 1) (phaseSumVec PhiMD) (phaseCorrMatrix PhiMD)⁻¹)
    let Y11_md := scatterErrorY11 X11_md X21_md (scatterBlockAtilde Hbar HtildeBR PhiMD)
      (scatterBlockCtilde HtildeBR PhiMD) hRU
    let Y22_md := scatterErrorY22 X21_md X22_md (scatterBlockAtilde Hbar HtildeBR PhiMD)
      (scatterBlockCtilde HtildeBR PhiMD) hRU
    let X11_Phi := noiseInvX11 M betaBarBR aR (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)
      (schurScalar (N + 1) (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹)
    let X21_Phi := noiseInvX21 betaBarBR aB aR (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)
      (schurScalar (N + 1) (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹)
    let X22_Phi := noiseInvX22 (N + 1) aB (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)
      (schurScalar (N + 1) (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹)
    let Y11_Phi := scatterErrorY11 X11_Phi X21_Phi (scatterBlockAtilde Hbar HtildeBR Phi)
      (scatterBlockCtilde HtildeBR Phi) hRU
    let Y22_Phi := scatterErrorY22 X21_Phi X22_Phi (scatterBlockAtilde Hbar HtildeBR Phi)
      (scatterBlockCtilde HtildeBR Phi) hRU
    (Matrix.trace X11_md).re + (Matrix.trace X22_md).re +
        (Matrix.trace (Matrix.vecMulVec Y11_md (star Y11_md))).re +
        (Matrix.trace (Matrix.vecMulVec Y22_md (star Y22_md))).re ≤
      (Matrix.trace X11_Phi).re + (Matrix.trace X22_Phi).re +
        (Matrix.trace (Matrix.vecMulVec Y11_Phi (star Y11_Phi))).re +
        (Matrix.trace (Matrix.vecMulVec Y22_Phi (star Y22_Phi))).re := by
  intro Hbar PhiMD X11_md X21_md X22_md Y11_md Y22_md X11_Phi X21_Phi X22_Phi Y11_Phi Y22_Phi
  have hUnitMD : IsUnit ((estObsMatrix rho Hbar PhiMD).conjTranspose *
      estObsMatrix rho Hbar PhiMD) :=
    isUnit_estObsGram_mdftMatrix hM hrho hbeta haB haR
  have hY11 : Y11_md = Y11_Phi :=
    scatterErrorY11_invariant_of_isUnit_estObsGram hM (Nat.succ_ne_zero N) (Nat.succ_ne_zero N)
      hrho hbeta haB haR HtildeBR hUnitMD hUnit hRU
  have hY22_md : Y22_md = 0 :=
    scatterErrorY22_eq_zero_of_phaseSumVec_eq_zero betaBarBR aB aR HtildeBR PhiMD
      (phaseSumVec_mdftMatrix N) (phaseCorrMatrix PhiMD)⁻¹
      (schurScalar (N + 1) (phaseSumVec PhiMD) (phaseCorrMatrix PhiMD)⁻¹) hRU
  have htrY22_md : (Matrix.trace (Matrix.vecMulVec Y22_md (star Y22_md))).re = 0 := by
    rw [hY22_md, star_zero, Matrix.vecMulVec_zero, Matrix.trace_zero, Complex.zero_re]
  have htrY22_Phi : 0 ≤ (Matrix.trace (Matrix.vecMulVec Y22_Phi (star Y22_Phi))).re :=
    re_trace_vecMulVec_self_star_nonneg Y22_Phi
  have hX11 := re_trace_noiseInvX11_ge_mdft hM hrho hbeta haB haR hPhi hUnit
  have hX22 := re_trace_noiseInvX22_ge_mdft hM hrho hbeta haB haR hUnit
  rw [hY11, htrY22_md]
  linarith

private theorem re_trace_smul_noiseInvMatrix {M N tau1 : ℕ} (rho : ℝ) (betaBarBR : ℝ)
    (aB : Fin M → ℂ) (aR : Fin N → ℂ) (OmegaInv : Matrix (Fin N) (Fin N) ℂ)
    (omega : Fin N → ℂ) (alpha : ℂ) :
    (Matrix.trace ((rho : ℂ)⁻¹ • noiseInvMatrix tau1 betaBarBR aB aR OmegaInv omega alpha)).re =
      rho⁻¹ * ((Matrix.trace (noiseInvX11 M betaBarBR aR OmegaInv omega alpha)).re +
        (Matrix.trace (noiseInvX22 tau1 aB OmegaInv omega alpha)).re) := by
  have htr_blocks :
      Matrix.trace (noiseInvMatrix tau1 betaBarBR aB aR OmegaInv omega alpha) =
        Matrix.trace (noiseInvX11 M betaBarBR aR OmegaInv omega alpha) +
          Matrix.trace (noiseInvX22 tau1 aB OmegaInv omega alpha) := by
    rw [noiseInvMatrix_def, Matrix.trace, Fintype.sum_sum_type]
    rfl
  rw [Matrix.trace_smul, smul_eq_mul, htr_blocks]
  have hcast : ((rho : ℂ))⁻¹ = ((rho⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.add_re]

/-- **Theorem 1 (end-to-end LMMSE covariance form)**: over any probability space of random unknown
scattering and user channels $(\tilde{\mathbf{H}}^{\mathrm{BR}}, \mathbf{h}^{\mathrm{RU}},
\mathbf{h}^{\mathrm{BU}})$ independent of the BS AWGN $\mathbf{n} \sim \mathcal{CN}(0,
\mathbf{I}_{M(N+1)})$, the MDFT training phase matrix $\boldsymbol{\Phi}^{\mathrm{MD}}$ minimizes
the trace of the full Stage 1 LMMSE total error covariance matrix
$\mathrm{tr}(\mathbb{E}[(\boldsymbol{\epsilon}_1 + \boldsymbol{\epsilon}_2)
(\boldsymbol{\epsilon}_1 + \boldsymbol{\epsilon}_2)^\dagger])$ among all $N \times (N + 1)$
unit-modulus training phase matrices $\boldsymbol{\Phi}$ with invertible Stage 1 LoS Gram matrix
$\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$. -/
theorem mdft_optimal_lmmse_total_error_covariance_trace {M N : ℕ} (hM : M ≠ 0)
    {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ}
    (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) {ΩCh : Type*}
    [MeasurableSpace ΩCh] (muCh : MeasureTheory.Measure ΩCh)
    [MeasureTheory.IsProbabilityMeasure muCh] (HtildeBR : ΩCh → Matrix (Fin M) (Fin N) ℂ)
    (hRU : ΩCh → Fin N → ℂ) (hBU : ΩCh → Fin M → ℂ) {Phi : Matrix (Fin N) (Fin (N + 1)) ℂ}
    (hPhi : IsUnitModulusMatrix Phi)
    (hUnit : IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi))
    (he1_int : ∀ i : Fin N ⊕ Fin M,
      let VhatPhi := estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi
      let LPhi := lmmseEstimatorMatrix VhatPhi (VhatPhi.conjTranspose * VhatPhi)⁻¹
      MeasureTheory.Integrable (fun w ↦
        scatteringError LPhi (errObsMatrix rho (HtildeBR w) Phi)
          (stackedChannelVec (hRU w) (hBU w)) i) muCh)
    (he1_sq : ∀ i j : Fin N ⊕ Fin M,
      let VhatPhi := estObsMatrix rho (losChannelBR betaBarBR aB aR) Phi
      let LPhi := lmmseEstimatorMatrix VhatPhi (VhatPhi.conjTranspose * VhatPhi)⁻¹
      MeasureTheory.Integrable (fun w ↦
        scatteringError LPhi (errObsMatrix rho (HtildeBR w) Phi)
          (stackedChannelVec (hRU w) (hBU w)) i *
        star (scatteringError LPhi (errObsMatrix rho (HtildeBR w) Phi)
          (stackedChannelVec (hRU w) (hBU w)) j)) muCh) :
    let Hbar := losChannelBR betaBarBR aB aR
    let PhiMD := mdftMatrix N
    let VhatMD := estObsMatrix rho Hbar PhiMD
    let VhatPhi := estObsMatrix rho Hbar Phi
    let LMD := lmmseEstimatorMatrix VhatMD (VhatMD.conjTranspose * VhatMD)⁻¹
    let LPhi := lmmseEstimatorMatrix VhatPhi (VhatPhi.conjTranspose * VhatPhi)⁻¹
    let epsMD := fun w ↦
      scatteringError LMD (errObsMatrix rho (HtildeBR w) PhiMD) (stackedChannelVec (hRU w) (hBU w))
    let epsPhi := fun w ↦
      scatteringError LPhi (errObsMatrix rho (HtildeBR w) Phi) (stackedChannelVec (hRU w) (hBU w))
    let noiseMD := fun n ↦ noiseError LMD n
    let noisePhi := fun n ↦ noiseError LPhi n
    (Matrix.trace (Matrix.matrixExpectation (muCh.prod (bsNoiseMeasure (N + 1) M))
      (fun p ↦ Matrix.vecMulVec (epsMD p.1 + noiseMD p.2)
        (star (epsMD p.1 + noiseMD p.2))))).re ≤
      (Matrix.trace (Matrix.matrixExpectation (muCh.prod (bsNoiseMeasure (N + 1) M))
        (fun p ↦ Matrix.vecMulVec (epsPhi p.1 + noisePhi p.2)
          (star (epsPhi p.1 + noisePhi p.2))))).re := by
  intro Hbar PhiMD VhatMD VhatPhi LMD LPhi epsMD epsPhi noiseMD noisePhi
  have hUnitMD : IsUnit (VhatMD.conjTranspose * VhatMD) :=
    isUnit_estObsGram_mdftMatrix hM hrho hbeta haB haR
  have heps_inl : ∀ w (n : Fin N), epsMD w (Sum.inl n) = epsPhi w (Sum.inl n) := by
    intro w n
    have hMD := scatteringError_lmmse_eq_stacked_Y11_Y22 hM (Nat.succ_ne_zero N) hrho hbeta haB haR
      (HtildeBR w) hUnitMD (hRU w) (hBU w)
    have hPh := scatteringError_lmmse_eq_stacked_Y11_Y22 hM (Nat.succ_ne_zero N) hrho hbeta haB haR
      (HtildeBR w) hUnit (hRU w) (hBU w)
    have hY11 := scatterErrorY11_invariant_of_isUnit_estObsGram hM (Nat.succ_ne_zero N)
      (Nat.succ_ne_zero N) hrho hbeta haB haR (HtildeBR w) hUnitMD hUnit (hRU w)
    change scatteringError LMD (errObsMatrix rho (HtildeBR w) PhiMD)
        (stackedChannelVec (hRU w) (hBU w)) (Sum.inl n) =
      scatteringError LPhi (errObsMatrix rho (HtildeBR w) Phi)
        (stackedChannelVec (hRU w) (hBU w)) (Sum.inl n)
    rw [hMD, hPh, stackedChannelVec_inl, stackedChannelVec_inl, hY11]
  have heps_inr : ∀ w (m : Fin M), epsMD w (Sum.inr m) = 0 := by
    intro w m
    have hMD := scatteringError_lmmse_eq_stacked_Y11_Y22 hM (Nat.succ_ne_zero N) hrho hbeta haB haR
      (HtildeBR w) hUnitMD (hRU w) (hBU w)
    have hY22 := scatterErrorY22_eq_zero_of_phaseSumVec_eq_zero betaBarBR aB aR (HtildeBR w) PhiMD
      (phaseSumVec_mdftMatrix N) (phaseCorrMatrix PhiMD)⁻¹
      (schurScalar (N + 1) (phaseSumVec PhiMD) (phaseCorrMatrix PhiMD)⁻¹) (hRU w)
    change scatteringError LMD (errObsMatrix rho (HtildeBR w) PhiMD)
      (stackedChannelVec (hRU w) (hBU w)) (Sum.inr m) = 0
    rw [hMD, stackedChannelVec_inr, hY22, Pi.zero_apply]
  have heMD_int : ∀ i : Fin N ⊕ Fin M, MeasureTheory.Integrable (fun w ↦ epsMD w i) muCh := by
    rintro (n | m)
    · simpa only [heps_inl] using he1_int (Sum.inl n)
    · simp_rw [heps_inr]; exact MeasureTheory.integrable_zero _ _ _
  have heMD_sq : ∀ i j : Fin N ⊕ Fin M,
      MeasureTheory.Integrable (fun w ↦ epsMD w i * star (epsMD w j)) muCh := by
    rintro (n1 | m1) (n2 | m2)
    · simpa only [heps_inl] using he1_sq (Sum.inl n1) (Sum.inl n2)
    · simp_rw [heps_inr, star_zero, mul_zero]; exact MeasureTheory.integrable_zero _ _ _
    · simp_rw [heps_inr, zero_mul]; exact MeasureTheory.integrable_zero _ _ _
    · simp_rw [heps_inr, zero_mul]; exact MeasureTheory.integrable_zero _ _ _
  rw [matrixExpect_totalError_outer_eq_add muCh epsMD heMD_int heMD_sq LMD,
    matrixExpect_totalError_outer_eq_add muCh epsPhi he1_int he1_sq LPhi,
    Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
  have hscat :
      (Matrix.trace (Matrix.matrixExpectation muCh
          (fun w ↦ Matrix.vecMulVec (epsMD w) (star (epsMD w))))).re ≤
        (Matrix.trace (Matrix.matrixExpectation muCh
          (fun w ↦ Matrix.vecMulVec (epsPhi w) (star (epsPhi w))))).re := by
    have hsplit : ∀ e : ΩCh → Fin N ⊕ Fin M → ℂ,
        (Matrix.trace (Matrix.matrixExpectation muCh
            (fun w ↦ Matrix.vecMulVec (e w) (star (e w))))).re =
          (∑ n : Fin N, (∫ w, e w (Sum.inl n) * star (e w (Sum.inl n)) ∂muCh).re) +
            (∑ m : Fin M, (∫ w, e w (Sum.inr m) * star (e w (Sum.inr m)) ∂muCh).re) := by
      intro e
      rw [Matrix.trace, Fintype.sum_sum_type, Complex.add_re, Complex.re_sum, Complex.re_sum]
      simp [Matrix.diag_apply, Matrix.matrixExpectation_apply, Matrix.vecMulVec_apply]
    rw [hsplit epsMD, hsplit epsPhi]
    have hleft :
        (∑ n : Fin N, (∫ w, epsMD w (Sum.inl n) * star (epsMD w (Sum.inl n)) ∂muCh).re) =
          ∑ n : Fin N, (∫ w, epsPhi w (Sum.inl n) * star (epsPhi w (Sum.inl n)) ∂muCh).re := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp_rw [heps_inl]
    have hzeroM :
        (∑ m : Fin M, (∫ w, epsMD w (Sum.inr m) * star (epsMD w (Sum.inr m)) ∂muCh).re) = 0 := by
      simp [heps_inr]
    have hnonnegM :
        0 ≤ ∑ m : Fin M, (∫ w, epsPhi w (Sum.inr m) * star (epsPhi w (Sum.inr m)) ∂muCh).re := by
      refine Finset.sum_nonneg fun m _ ↦ ?_
      have hcomm :
          (∫ w, epsPhi w (Sum.inr m) * star (epsPhi w (Sum.inr m)) ∂muCh).re =
            ∫ w, (epsPhi w (Sum.inr m) * star (epsPhi w (Sum.inr m))).re ∂muCh :=
        (Complex.reCLM.integral_comp_comm (he1_sq (Sum.inr m) (Sum.inr m))).symm
      rw [hcomm]
      refine MeasureTheory.integral_nonneg fun w ↦ ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
    rw [hleft, hzeroM, add_zero]
    linarith
  have hnoise :
      (Matrix.trace (Matrix.matrixExpectation (bsNoiseMeasure (N + 1) M)
          (fun n ↦ Matrix.vecMulVec (noiseMD n) (star (noiseMD n))))).re ≤
        (Matrix.trace (Matrix.matrixExpectation (bsNoiseMeasure (N + 1) M)
          (fun n ↦ Matrix.vecMulVec (noisePhi n) (star (noisePhi n))))).re := by
    rw [matrixExpect_noiseError_eq_smul_noiseInvMatrix hM (Nat.succ_ne_zero N) hrho hbeta haB haR
        hUnitMD,
      matrixExpect_noiseError_eq_smul_noiseInvMatrix hM (Nat.succ_ne_zero N) hrho hbeta haB haR
        hUnit,
      re_trace_smul_noiseInvMatrix, re_trace_smul_noiseInvMatrix]
    have hX11 := re_trace_noiseInvX11_ge_mdft hM hrho hbeta haB haR hPhi hUnit
    have hX22 := re_trace_noiseInvX22_ge_mdft hM hrho hbeta haB haR hUnit
    exact mul_le_mul_of_nonneg_left (add_le_add hX11 hX22) (inv_nonneg.mpr (le_of_lt hrho))
  exact add_le_add hscat hnoise

end Papers.arxiv_2210_09605
