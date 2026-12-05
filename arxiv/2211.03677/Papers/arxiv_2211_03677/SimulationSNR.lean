module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Wu, "Impedance Variation Detection
   at MISO Receivers", arXiv:2211.03677 (v1), https://arxiv.org/abs/2211.03677v1, DOI:
   https://doi.org/10.1109/LCOMM.2022.3208875. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03677.GLRTDetector
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Post-Detection Symbol SNR, Clarke Correlation Model, and Section IV Parameters

This module formalizes Section IV of Shaohan Wu,
*"Impedance Variation Detection at MISO Receivers"* (`arXiv:2211.03677v1`).

## Main declarations

- `trace_channel_training_quadForm_eq`, `integrable_trace_channel_training_quadForm`,
  `integral_trace_channel_training_quadForm_eq`,
  `integral_trace_channel_training_quadForm_div_eq_postDetectionSymbolSNR`,
  `expected_postDetectionSymbolSNR_eq`, `postDetectionSymbolSNR_eq_div_effectiveNoiseVar`:
  deterministic quadratic-form trace identity and Bochner expectation derivation of the
  post-detection symbol SNR
  $\rho = \frac{\mathbb{E}[\mathrm{Tr}(\mathbf{h}^T\mathbf{X}\mathbf{X}^H\mathbf{h}^*)]}
  {T \sigma_L^2} = \frac{P \sigma_{h,i}^2}{\sigma_L^2}$ (Equation (28)).
- `Papers.arxiv_2211_03677.clarkeCorrelationMatrix_isHermitian`,
  `Papers.arxiv_2211_03677.clarkeCorrelationMatrix_posSemidef`,
  `Papers.arxiv_2211_03677.clarkeCorrelationMatrix_diag_eq_one`,
  `Papers.arxiv_2211_03677.norm_clarkeCorrelationMatrix_le_one`,
  `Papers.arxiv_2211_03677.trace_re_clarkeCorrelationMatrix_eq`,
  `Papers.arxiv_2211_03677.exists_isUnitaryEigenDecomp_clarkeCorrelationMatrix`: positive
  semidefiniteness, unit diagonal, unit entry bound, and unitary eigendecomposition of Clarke's
  temporal Bessel correlation matrix $C_{i,j} = J_0(2\pi f_d T_s |i - j|)$.
- `Papers.arxiv_2211_03677.maxDopplerFreq_strictMono`,
  `Papers.arxiv_2211_03677.postDetectionSymbolSNR_txDiv_invariant`,
  `Papers.arxiv_2211_03677.sectionIV_dipole_vs_loaded_verification`: Doppler ordering across
  $v \in \{20, 50, 300\}\,\mathrm{km/h}$, transmit-diversity $N \in \{4, 16, 64\}$ invariance of
  $\rho$ under fixed total power $P$, and concrete dipole ($Z_{A,1} = 72 + 42j\,\Omega$) vs.
  loaded ($Z_{A,2} = 72 + 100j\,\Omega$) impedance verification with $Z_L = 50\,\Omega$, $N = 4$,
  $T = 64$, and $L = 20$.

## Source correspondence

- `\label{eq_symbolSNR}` (`MISOdet_v10_11_7_2022.tex:535-539`):
  `trace_channel_training_quadForm_eq`, `integrable_trace_channel_training_quadForm`,
  `integral_trace_channel_training_quadForm_eq`,
  `integral_trace_channel_training_quadForm_div_eq_postDetectionSymbolSNR`,
  `expected_postDetectionSymbolSNR_eq`, `postDetectionSymbolSNR_eq_div_effectiveNoiseVar`.
- Clarke correlation & Section IV simulations (`MISOdet_v10_11_7_2022.tex:529-563`):
  `clarkeCorrelationMatrix_isHermitian`, `clarkeCorrelationMatrix_posSemidef`,
  `clarkeCorrelationMatrix_diag_eq_one`, `norm_clarkeCorrelationMatrix_le_one`,
  `trace_re_clarkeCorrelationMatrix_eq`, `exists_isUnitaryEigenDecomp_clarkeCorrelationMatrix`,
  `maxDopplerFreq_strictMono`, `postDetectionSymbolSNR_txDiv_invariant`,
  `sectionIV_dipole_vs_loaded_verification`.

## Formalization Notes

None in Section IV.
-/

public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2211_03677

/-! ### Section IV: Post-Detection Symbol SNR (Equation (28)) -/

section PostDetectionSNR

variable {N T : ℕ}

private lemma posSemidef_ofReal_smul_one_snr {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (((a : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  have h : a • (1 : Matrix (Fin n) (Fin n) ℂ) = ((a : ℂ) • 1) := by
    ext i j
    simp [Complex.real_smul]
  rw [← h]
  exact (Matrix.PosSemidef.one (n := Fin n) (R := ℂ)).smul ha

/-- Deterministic quadratic-form trace identity underlying Equation (28):
for $\mathbf{X} \mathbf{X}^H = \frac{P T}{N} \mathbf{I}_N$ and any channel vector
$\mathbf{h} \in \mathbb{C}^N$,
$\mathrm{Tr}[\mathbf{h}^T \mathbf{X} \mathbf{X}^H \mathbf{h}^*] = \frac{P T}{N}
\sum_{m=1}^N |h_m|^2$. -/
theorem trace_channel_training_quadForm_eq {P : ℝ} {X : Matrix (Fin N) (Fin T) ℂ}
    (hX : IsOrthogonalEqualEnergy X P) (h : Fin N → ℂ) :
    let hCol : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun m _ ↦ h m
    ((hColᵀ * X * Xᴴ * hCol.map star).trace).re =
      (P * (T : ℝ) / (N : ℝ)) * ∑ m : Fin N, ‖h m‖ ^ 2 := by
  intro hCol
  have hassoc :
      hColᵀ * X * Xᴴ * hCol.map star = hColᵀ * (X * Xᴴ) * hCol.map star := by
    simp [Matrix.mul_assoc]
  rw [hassoc, (isOrthogonalEqualEnergy_iff X P).mp hX]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul]
  have htr :
      (hColᵀ * hCol.map star).trace =
        (((∑ m : Fin N, ‖h m‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
      transpose_apply, Matrix.map_apply, hCol, of_apply]
    push_cast
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [htr, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Integrability of $\mathrm{Re}(\mathrm{Tr}[\mathbf{h}^T \mathbf{X} \mathbf{X}^H \mathbf{h}^*])$
when $\mathbf{h} \sim \mathcal{CN}(\mathbf{0}_N, \sigma_h^2 \mathbf{I}_N)$ and $\mathbf{X}$
is orthogonal equal-energy. -/
theorem integrable_trace_channel_training_quadForm
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : Ω → Fin N → ℂ} {P σ_h_sq : ℝ} {X : Matrix (Fin N) (Fin T) ℂ}
    (hX : IsOrthogonalEqualEnergy X P)
    (hh : HasLaw h (properComplexGaussianMeasure 0 ((σ_h_sq : ℂ) • 1)) Pr) :
    Integrable
      (fun ω ↦
        let hCol : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun m _ ↦ h ω m
        ((hColᵀ * X * Xᴴ * hCol.map star).trace).re)
      Pr := by
  have heq :
      (fun ω ↦
        let hCol : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun m _ ↦ h ω m
        ((hColᵀ * X * Xᴴ * hCol.map star).trace).re) =
      fun ω ↦ (P * (T : ℝ) / (N : ℝ)) * ∑ m : Fin N, ‖h ω m‖ ^ 2 := by
    ext ω
    exact trace_channel_training_quadForm_eq hX (h ω)
  rw [heq]
  refine Integrable.const_mul (integrable_finsetSum _ fun m _ ↦ ?_) _
  have hint := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ)
    ((σ_h_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) m
  simpa only [Function.comp_def, Pi.zero_apply, sub_zero] using hh.integrable_comp hint

/-- Bochner expectation of $\mathrm{Re}(\mathrm{Tr}[\mathbf{h}^T \mathbf{X} \mathbf{X}^H
\mathbf{h}^*])$ for $\mathbf{h} \sim \mathcal{CN}(\mathbf{0}_N, \sigma_h^2 \mathbf{I}_N)$ and
orthogonal equal-energy $\mathbf{X}$:
$\mathbb{E}[\mathrm{Tr}[\mathbf{h}^T \mathbf{X} \mathbf{X}^H \mathbf{h}^*]] =
\frac{P T}{N} (N \sigma_h^2)$. -/
theorem integral_trace_channel_training_quadForm_eq
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : Ω → Fin N → ℂ} {P σ_h_sq : ℝ} {X : Matrix (Fin N) (Fin T) ℂ}
    (hX : IsOrthogonalEqualEnergy X P)
    (hh : HasLaw h (properComplexGaussianMeasure 0 ((σ_h_sq : ℂ) • 1)) Pr)
    (hσh : 0 ≤ σ_h_sq) :
    ∫ ω,
      (let hCol : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun m _ ↦ h ω m
      ((hColᵀ * X * Xᴴ * hCol.map star).trace).re) ∂Pr =
      (P * (T : ℝ) / (N : ℝ)) * ((N : ℝ) * σ_h_sq) := by
  have heq :
      (fun ω ↦
        let hCol : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun m _ ↦ h ω m
        ((hColᵀ * X * Xᴴ * hCol.map star).trace).re) =
      fun ω ↦ (P * (T : ℝ) / (N : ℝ)) * ∑ m : Fin N, ‖h ω m‖ ^ 2 := by
    ext ω
    exact trace_channel_training_quadForm_eq hX (h ω)
  rw [heq, integral_const_mul]
  have hint_m : ∀ m : Fin N, Integrable (fun ω ↦ ‖h ω m‖ ^ 2) Pr := fun m ↦ by
    have hint := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((σ_h_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) m
    simpa only [Function.comp_def, Pi.zero_apply, sub_zero] using hh.integrable_comp hint
  rw [integral_finsetSum _ fun m _ ↦ hint_m m]
  have hterm : ∀ m : Fin N, (∫ ω, ‖h ω m‖ ^ 2 ∂Pr) = σ_h_sq := fun m ↦ by
    have hint := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((σ_h_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) m
    have hcomp := hh.integral_comp hint.aestronglyMeasurable
    have hmom := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ)
      (posSemidef_ofReal_smul_one_snr hσh) m
    have hcomp' :
        (∫ ω, ‖h ω m‖ ^ 2 ∂Pr) =
          ∫ z, ‖z m - (0 : Fin N → ℂ) m‖ ^ 2 ∂properComplexGaussianMeasure 0
            ((σ_h_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      simpa only [Function.comp_def, Pi.zero_apply, sub_zero] using hcomp
    rw [hcomp', hmom]
    simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Algebraic simplification of Equation (28):
$\frac{\frac{P T}{N}(N \sigma_{h,i}^2)}{T \sigma_L^2} = \frac{P \sigma_{h,i}^2}{\sigma_L^2}$. -/
theorem expected_postDetectionSymbolSNR_eq {P σ_h_sq σ_L_sq : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hσL : 0 < σ_L_sq) :
    ((P * (T : ℝ) / (N : ℝ)) * ((N : ℝ) * σ_h_sq)) / ((T : ℝ) * σ_L_sq) =
      postDetectionSymbolSNR P σ_h_sq σ_L_sq := by
  rw [postDetectionSymbolSNR_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  field_simp [hN_ne, hT_ne, ne_of_gt hσL]

/-- Measure-theoretic Bochner derivation of Equation (28):
$$\rho = \frac{\mathbb{E}\left[\mathrm{Tr}\left[\mathbf{h}^T \mathbf{X} \mathbf{X}^H
  \mathbf{h}^*\right]\right]}{T \sigma_L^2} = \frac{P \sigma_{h,i}^2}{\sigma_L^2} .$$ -/
theorem integral_trace_channel_training_quadForm_div_eq_postDetectionSymbolSNR
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : Ω → Fin N → ℂ} {P σ_h_sq σ_L_sq : ℝ} {X : Matrix (Fin N) (Fin T) ℂ}
    (hX : IsOrthogonalEqualEnergy X P)
    (hh : HasLaw h (properComplexGaussianMeasure 0 ((σ_h_sq : ℂ) • 1)) Pr)
    (hσh : 0 ≤ σ_h_sq) (hN : 0 < N) (hT : 0 < T) (hσL : 0 < σ_L_sq) :
    (∫ ω,
      (let hCol : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun m _ ↦ h ω m
      ((hColᵀ * X * Xᴴ * hCol.map star).trace).re) ∂Pr) / ((T : ℝ) * σ_L_sq) =
      postDetectionSymbolSNR P σ_h_sq σ_L_sq := by
  rw [integral_trace_channel_training_quadForm_eq hX hh hσh,
    expected_postDetectionSymbolSNR_eq hN hT hσL]

/-- Relation between $\rho = \frac{P \sigma_{h,i}^2}{\sigma_L^2}$ and the matched-filter effective
noise variance $\sigma_n^2 = \frac{N \sigma_L^2}{T P}$:
$\frac{N}{T} \cdot \frac{\sigma_{h,i}^2}{\sigma_n^2} = \rho$. -/
theorem postDetectionSymbolSNR_eq_div_effectiveNoiseVar {P σ_h_sq σ_L_sq : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hP : P ≠ 0) (hσL : 0 < σ_L_sq) :
    ((N : ℝ) / (T : ℝ)) * (σ_h_sq / effectiveNoiseVar N T P σ_L_sq) =
      postDetectionSymbolSNR P σ_h_sq σ_L_sq := by
  rw [postDetectionSymbolSNR_def, effectiveNoiseVar_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  field_simp [hN_ne, hT_ne, hP, ne_of_gt hσL]

end PostDetectionSNR

/-! ### Section IV: Clarke Temporal Correlation Model and Simulation Verification -/

section ClarkeAndSimulation

/-- Clarke's temporal correlation matrix is Hermitian. -/
theorem clarkeCorrelationMatrix_isHermitian (L : ℕ) (v lam T_s : ℝ) :
    (clarkeCorrelationMatrix L v lam T_s).IsHermitian := by
  rw [clarkeCorrelationMatrix_def]
  ext i j
  simp only [conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  congr 1
  have hsymm := Real.isSymm_besselZeroKernelMatrix
    (2 * Real.pi * maxDopplerFreq v lam * T_s) (fun k : Fin L ↦ (k.val : ℝ))
  exact (hsymm.apply j i).symm

/-- Clarke's temporal correlation matrix is positive semidefinite for all $L, v, \lambda, T_s$. -/
theorem clarkeCorrelationMatrix_posSemidef (L : ℕ) (v lam T_s : ℝ) :
    (clarkeCorrelationMatrix L v lam T_s).PosSemidef := by
  rw [clarkeCorrelationMatrix_def]
  exact Complex.posSemidef_map_ofReal_besselZeroKernelMatrix
    (2 * Real.pi * maxDopplerFreq v lam * T_s) (fun k : Fin L ↦ (k.val : ℝ))

/-- Every diagonal entry of Clarke's temporal correlation matrix equals $1$ (since $J_0(0) = 1$). -/
theorem clarkeCorrelationMatrix_diag_eq_one (L : ℕ) (v lam T_s : ℝ) (i : Fin L) :
    clarkeCorrelationMatrix L v lam T_s i i = 1 := by
  rw [clarkeCorrelationMatrix_def, Matrix.map_apply, Real.besselZeroKernelMatrix_diag,
    Complex.ofReal_one]

/-- Every entry of Clarke's temporal correlation matrix has norm at most $1$. -/
theorem norm_clarkeCorrelationMatrix_le_one (L : ℕ) (v lam T_s : ℝ) (i j : Fin L) :
    ‖clarkeCorrelationMatrix L v lam T_s i j‖ ≤ 1 := by
  rw [clarkeCorrelationMatrix_def, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_besselZeroKernelMatrix_le_one
    (2 * Real.pi * maxDopplerFreq v lam * T_s) (fun k : Fin L ↦ (k.val : ℝ)) i j

/-- The real trace of Clarke's $L \times L$ correlation matrix equals $L$. -/
theorem trace_re_clarkeCorrelationMatrix_eq (L : ℕ) (v lam T_s : ℝ) :
    (clarkeCorrelationMatrix L v lam T_s).trace.re = (L : ℝ) := by
  rw [Matrix.trace, Complex.re_sum]
  simp_rw [Matrix.diag_apply, clarkeCorrelationMatrix_diag_eq_one, Complex.one_re]
  simp

/-- Clarke's correlation matrix admits a unitary eigendecomposition
$\mathbf{C} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^H$ with non-negative eigenvalues summing to $L$.
-/
theorem exists_isUnitaryEigenDecomp_clarkeCorrelationMatrix (L : ℕ) (v lam T_s : ℝ) :
    ∃ (Q : Matrix (Fin L) (Fin L) ℂ) (ev : Fin L → ℝ),
      IsUnitaryEigenDecomp (clarkeCorrelationMatrix L v lam T_s) Q ev ∧
        (∀ k : Fin L, 0 ≤ ev k) ∧
        (∑ k : Fin L, ev k : ℝ) = (L : ℝ) := by
  obtain ⟨Q, ev, hdecomp, hnonneg, htr⟩ :=
    exists_isUnitaryEigenDecomp_of_posSemidef (clarkeCorrelationMatrix_posSemidef L v lam T_s)
  rw [trace_re_clarkeCorrelationMatrix_eq] at htr
  exact ⟨Q, ev, hdecomp, hnonneg, htr⟩

/-- Maximum Doppler frequency $f_d = v / \lambda$ is strictly increasing in scatterer speed $v$
for positive carrier wavelength $\lambda > 0$. -/
theorem maxDopplerFreq_strictMono {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (fun v ↦ maxDopplerFreq v lam) := by
  intro v₁ v₂ hv
  dsimp only
  rw [maxDopplerFreq_def, maxDopplerFreq_def]
  exact div_lt_div_of_pos_right hv hlam

/-- Under fixed total transmit power $P > 0$ and training length $T = 64$, the $N \times 64$
normalized DFT submatrices for transmit diversity orders $N \in \{4, 16, 64\}$ are all orthogonal
equal-energy and yield the identical Bochner-expected post-detection symbol SNR
$\rho = P \sigma_{h,i}^2 / \sigma_L^2$. -/
theorem postDetectionSymbolSNR_txDiv_invariant
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h₄ : Ω → Fin 4 → ℂ} {h₁₆ : Ω → Fin 16 → ℂ} {h₆₄ : Ω → Fin 64 → ℂ}
    {P σ_h_sq σ_L_sq : ℝ} (hP : 0 < P) (hσh : 0 ≤ σ_h_sq) (hσL : 0 < σ_L_sq)
    (hh₄ : HasLaw h₄ (properComplexGaussianMeasure 0 ((σ_h_sq : ℂ) • 1)) Pr)
    (hh₁₆ : HasLaw h₁₆ (properComplexGaussianMeasure 0 ((σ_h_sq : ℂ) • 1)) Pr)
    (hh₆₄ : HasLaw h₆₄ (properComplexGaussianMeasure 0 ((σ_h_sq : ℂ) • 1)) Pr) :
    let X₄ := dftTrainingMatrix 4 64 P
    let X₁₆ := dftTrainingMatrix 16 64 P
    let X₆₄ := dftTrainingMatrix 64 64 P
    IsOrthogonalEqualEnergy X₄ P ∧
      IsOrthogonalEqualEnergy X₁₆ P ∧
      IsOrthogonalEqualEnergy X₆₄ P ∧
      ((∫ ω, (let hCol : Matrix (Fin 4) (Fin 1) ℂ := Matrix.of fun m _ ↦ h₄ ω m
        ((hColᵀ * X₄ * X₄ᴴ * hCol.map star).trace).re) ∂Pr) / ((64 : ℝ) * σ_L_sq) =
        postDetectionSymbolSNR P σ_h_sq σ_L_sq) ∧
      ((∫ ω, (let hCol : Matrix (Fin 16) (Fin 1) ℂ := Matrix.of fun m _ ↦ h₁₆ ω m
        ((hColᵀ * X₁₆ * X₁₆ᴴ * hCol.map star).trace).re) ∂Pr) / ((64 : ℝ) * σ_L_sq) =
        postDetectionSymbolSNR P σ_h_sq σ_L_sq) ∧
      ((∫ ω, (let hCol : Matrix (Fin 64) (Fin 1) ℂ := Matrix.of fun m _ ↦ h₆₄ ω m
        ((hColᵀ * X₆₄ * X₆₄ᴴ * hCol.map star).trace).re) ∂Pr) / ((64 : ℝ) * σ_L_sq) =
        postDetectionSymbolSNR P σ_h_sq σ_L_sq) := by
  intro X₄ X₁₆ X₆₄
  have hX₄ : IsOrthogonalEqualEnergy X₄ P :=
    isOrthogonalEqualEnergy_dftTrainingMatrix (by decide) (le_of_lt hP)
  have hX₁₆ : IsOrthogonalEqualEnergy X₁₆ P :=
    isOrthogonalEqualEnergy_dftTrainingMatrix (by decide) (le_of_lt hP)
  have hX₆₄ : IsOrthogonalEqualEnergy X₆₄ P :=
    isOrthogonalEqualEnergy_dftTrainingMatrix (by decide) (le_of_lt hP)
  exact ⟨hX₄, hX₁₆, hX₆₄,
    integral_trace_channel_training_quadForm_div_eq_postDetectionSymbolSNR
      hX₄ hh₄ hσh (by decide) (by decide) hσL,
    integral_trace_channel_training_quadForm_div_eq_postDetectionSymbolSNR
      hX₁₆ hh₁₆ hσh (by decide) (by decide) hσL,
    integral_trace_channel_training_quadForm_div_eq_postDetectionSymbolSNR
      hX₆₄ hh₆₄ hσh (by decide) (by decide) hσL⟩

/-- Concrete verification of the Section IV dipole vs. near-field loaded antenna impedance model
($N = 4$, $T = 64$, $L = 20$, $Z_{A,1} = 72 + 42j\,\Omega$, $Z_{A,2} = 72 + 100j\,\Omega$,
$Z_L = 50\,\Omega$, velocities $20 < 50 < 300\,\mathrm{km/h}$):
1. The $4 \times 64$ normalized DFT submatrix `dftTrainingMatrix 4 64 P` is orthogonal equal-energy.
2. The squared voltage-divider magnitudes are $2500 / 16648$ and $2500 / 24884$.
3. Under equal impedance $Z_{A,1}$, `NullHypothesis` holds; under $Z_{A,1} \to Z_{A,2}$,
   $\sigma_{h,1}^2 > \sigma_{h,2}^2 > 0$, `AlternativeHypothesis` holds, and $\rho$ strictly
   decreases.
4. For $L = 20$ and any $T_s, \lambda > 0$, Clarke's correlation matrix is positive semidefinite
   with unit diagonal and maximum Doppler frequencies satisfy $f_d(20) < f_d(50) < f_d(300)$. -/
theorem sectionIV_dipole_vs_loaded_verification {P σ_L_sq σ_g_sq v lam T_s : ℝ}
    (hP : 0 < P) (hσL : 0 < σ_L_sq) (hσg : 0 < σ_g_sq) (hlam : 0 < lam) :
    let Z_A1 : ℂ := ⟨72, 42⟩
    let Z_A2 : ℂ := ⟨72, 100⟩
    let Z_L : ℂ := ⟨50, 0⟩
    let σ_h1_sq := channelVarFromImpedance Z_A1 Z_L σ_g_sq
    let σ_h2_sq := channelVarFromImpedance Z_A2 Z_L σ_g_sq
    IsOrthogonalEqualEnergy (dftTrainingMatrix 4 64 P) P ∧
      Complex.normSq (voltageDividerFactor Z_A1 Z_L) = 2500 / 16648 ∧
      Complex.normSq (voltageDividerFactor Z_A2 Z_L) = 2500 / 24884 ∧
      NullHypothesis ⟨σ_h1_sq, σ_h1_sq⟩ ∧
      0 < σ_h2_sq ∧
      σ_h2_sq < σ_h1_sq ∧
      AlternativeHypothesis ⟨σ_h1_sq, σ_h2_sq⟩ ∧
      postDetectionSymbolSNR P σ_h2_sq σ_L_sq < postDetectionSymbolSNR P σ_h1_sq σ_L_sq ∧
      (clarkeCorrelationMatrix 20 v lam T_s).PosSemidef ∧
      (∀ i : Fin 20, clarkeCorrelationMatrix 20 v lam T_s i i = 1) ∧
      maxDopplerFreq 20 lam < maxDopplerFreq 50 lam ∧
      maxDopplerFreq 50 lam < maxDopplerFreq 300 lam := by
  intro Z_A1 Z_A2 Z_L σ_h1_sq σ_h2_sq
  have horth : IsOrthogonalEqualEnergy (dftTrainingMatrix 4 64 P) P :=
    isOrthogonalEqualEnergy_dftTrainingMatrix (by decide) (le_of_lt hP)
  have hvd1 : Complex.normSq (voltageDividerFactor Z_A1 Z_L) = 2500 / 16648 := by
    simp [voltageDividerFactor_def, Z_A1, Z_L, Complex.normSq_add, Complex.normSq_mk]
    norm_num
  have hvd2 : Complex.normSq (voltageDividerFactor Z_A2 Z_L) = 2500 / 24884 := by
    simp [voltageDividerFactor_def, Z_A2, Z_L, Complex.normSq_add, Complex.normSq_mk]
    norm_num
  have hσ2_pos : 0 < σ_h2_sq := by
    dsimp [σ_h2_sq]
    rw [channelVarFromImpedance_def, ← voltageDividerFactor_def, ← Complex.normSq_eq_norm_sq, hvd2]
    positivity
  have hσ_lt : σ_h2_sq < σ_h1_sq := by
    dsimp [σ_h1_sq, σ_h2_sq]
    rw [channelVarFromImpedance_def, channelVarFromImpedance_def, ← voltageDividerFactor_def,
      ← voltageDividerFactor_def, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      hvd1, hvd2]
    nlinarith
  have halt : AlternativeHypothesis ⟨σ_h1_sq, σ_h2_sq⟩ := by
    rw [alternativeHypothesis_iff]
    exact ne_of_gt hσ_lt
  have hsnr_lt :
      postDetectionSymbolSNR P σ_h2_sq σ_L_sq < postDetectionSymbolSNR P σ_h1_sq σ_L_sq := by
    rw [postDetectionSymbolSNR_def, postDetectionSymbolSNR_def]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hσ_lt hP) hσL
  exact ⟨horth, hvd1, hvd2, (nullHypothesis_iff _).mpr rfl, hσ2_pos, hσ_lt, halt, hsnr_lt,
    clarkeCorrelationMatrix_posSemidef 20 v lam T_s,
    clarkeCorrelationMatrix_diag_eq_one 20 v lam T_s,
    maxDopplerFreq_strictMono hlam (by norm_num),
    maxDopplerFreq_strictMono hlam (by norm_num)⟩

end ClarkeAndSimulation

end Papers.arxiv_2211_03677
