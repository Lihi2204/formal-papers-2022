module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinsong Hu, Xiaoqiang Shi, Youjia Chen,
   Tiesong Zhao, Feng Shu, "Hybrid Relay-Reflecting Intelligent Surface-Aided Covert
   Communications", arXiv:2203.12223 (v2), https://arxiv.org/abs/2203.12223, DOI:
   https://doi.org/10.1051/sands/2023015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# System Model for HR-RIS-Aided Covert Communications

This file formalizes Section II of Jinsong Hu, Xiaoqiang Shi, Youjia Chen, Tiesong Zhao, and
Feng Shu, *"Hybrid Relay-Reflecting Intelligent Surface-Aided Covert Communications"*,
arXiv:2203.12223 (v2), under standard Lean axioms.

## Main declarations

* `det_isHermitian_eq_ofReal_prod_eigenvalues`, `re_det_isHermitian_eq_prod_eigenvalues`,
  `im_det_isHermitian`, `det_isHermitian_eq_ofReal_re`, `re_det_posSemidef_nonneg`,
  `posDef_one_add_posSemidef`, `isHermitian_one_add_posSemidef`, `isUnit_one_add_posSemidef`,
  `isUnit_det_one_add_posSemidef`, `det_one_add_posSemidef_eq_prod_eigenvalues`,
  `re_det_one_add_posSemidef_eq_prod_eigenvalues`, `im_det_one_add_posSemidef`,
  `det_one_add_posSemidef_eq_ofReal_re`, `one_le_re_det_one_add_posSemidef`,
  `re_det_one_add_posSemidef_pos`, `posDef_one_add_mul_conjTranspose`,
  `isHermitian_one_add_mul_conjTranspose`, `isUnit_one_add_mul_conjTranspose`,
  `isUnit_det_one_add_mul_conjTranspose`, `one_le_re_det_one_add_mul_conjTranspose`,
  `re_det_one_add_mul_conjTranspose_pos`, `det_one_add_mul_conjTranspose_eq_ofReal_re`, and
  `logb_re_det_one_add_mul_conjTranspose_nonneg`: positive definiteness, spectral determinant
  product formula, and determinant lower bound $\det(\mathbf{I} + \mathbf{A}) \ge 1$ for positive
  semidefinite complex matrices $\mathbf{A}$ and $\mathbf{B}\mathbf{B}^H$.
* `thetaCoeff`, `phiCoeff`, `psiCoeff`, `thetaMatrix`, `phiMatrix`, and `psiMatrix`: elementwise
  and diagonal matrix reflection/relay coefficients $\mathbf{\Theta} = \mathbf{\Phi} +
  \mathbf{\Psi}$ of the hybrid relay-reflecting intelligent surface (HR-RIS).
* `HasUnitPassiveModulus`: unit-modulus constraint $|\beta_n| = 1$ for passive reflecting elements
  $n \notin \mathbb{Q}$.
* `effectiveBobChannel`, `bobEffectiveNoise`, `bobReceivedSignalExpanded`, and
  `bobReceivedSignal`: Alice-to-Bob MIMO signal model and equivalence between expanded and compact
  received signal representations.
* `relayTransmitPower`, `bobSignalCov`, `bobNoiseCov`, `bobOmegaMatrix`, and `bobCovertRate`:
  active relay transmit power $P_r$, Bob's signal and noise covariance matrices $\mathbf{U}_b$ and
  $\mathbf{R}$, and Bob's covert rate
  $f(\mathbf{\Theta}, P_a) = \log_2 |\mathbf{I}_{N_b} + \mathbf{\Omega}_b|$.
* `effectiveWillieChannel`, `willieEffectiveNoise`, `willieSignalCov`, `willieNoiseCov`,
  `exists_evd_willieSignalCov`, `exists_evd_willieNoiseCov`, `willieSINR`, `klDivergenceD01`,
  and `willieKLDivergence`: Willie's binary hypothesis testing channel model, explicit EVD
  diagonalizations $\mathbf{U}_w = \mathbf{G}\mathbf{\Xi}\mathbf{G}^{-1}$ and
  $\mathbf{M} = \mathbf{J}\mathbf{\Lambda}\mathbf{J}^{-1}$ and eigenvalue product determinant
  formulas $|\mathbf{U}_w| = \prod_i \omega_i$ and $|\mathbf{M}| = \prod_i \kappa_i$, SINR
  $\gamma_w$, and Kullback-Leibler divergence $\mathcal{D}_{01}$.
* `normalizePhaseTwoPi`, `normalizePhaseTwoPi_mem_Ico`, and `phaseFactor_normalizePhaseTwoPi`:
  $2\pi$-periodicity and $[0, 2\pi)$ principal-angle normalization for phase shifts $\mu_n$.
* `IsFeasibleP1` and `IsFeasibleP1WithRelayBudget`: feasibility predicates for Problem
  $\mathrm{(P1)}$ (Equation (11)) and its extension incorporating the active relay power budget
  $P_r \le P_r^{\mathrm{max}}$ (line 157).

## Source correspondence

* Section II-A, lines 98–141, Equations (1)–(3): `activeCount`, `passiveCount`,
  `passiveCount_add_activeCount`, `phaseFactor`, `normalizePhaseTwoPi`,
  `normalizePhaseTwoPi_mem_Ico`, `thetaCoeff`, `phiCoeff`, `psiCoeff`, `thetaMatrix`, `phiMatrix`,
  `psiMatrix`, `thetaMatrix_eq_phiMatrix_add_psiMatrix`, `HasUnitPassiveModulus`,
  `psiMatrix_empty`, `phiMatrix_univ`.
* Section II-B, lines 142–164, Equations (4)–(6): `effectiveBobChannel`, `bobEffectiveNoise`,
  `bobReceivedSignalExpanded`, `bobReceivedSignal`,
  `bobReceivedSignalExpanded_eq_bobReceivedSignal`, `relayTransmitPower`,
  `im_trace_relayTransmitPower_eq_zero`, `bobSignalCov`, `bobNoiseCov`, `bobOmegaMatrix`,
  `bobCovertRate`.
* Section II-C, lines 165–196, Equations (7)–(10): `effectiveWillieChannel`,
  `willieEffectiveNoise`, `willieReceivedH0`, `willieReceivedH1`, `willieSignalCov`,
  `willieNoiseCov`, `willieCovH0`, `willieCovH1`, `exists_evd_willieSignalCov`,
  `exists_evd_willieNoiseCov`, `det_willieSignalCov_eq_prod_eigenvalues`,
  `det_willieNoiseCov_eq_prod_eigenvalues`, `willieSINR`, `klDivergenceD01`,
  `willieKLDivergence`.
* Section II-D, lines 198–206, Equation (11) (with line 157): `IsFeasibleP1`,
  `isFeasibleP1_zero_power`, `IsFeasibleP1WithRelayBudget`, `exists_isFeasibleP1WithRelayBudget`.

## Formalization notes

* Equation (5), line 154 writes $P_r = \mathrm{trace}(\mathbf{\Psi}(\mathbf{H}_{rb}
  \mathbf{H}_{rb}^H P_a + \sigma_b^2)\mathbf{\Psi}^H)$ with $\mathbf{H}_{rb} \in
  \mathbb{C}^{N_b \times N}$ and $\mathbf{\Psi} \in \mathbb{C}^{N \times N}$; for the product
  with the $N \times N$ matrix $\mathbf{\Psi}$ to be conformable across arbitrary antenna counts
  $(N_b, N)$, the $N \times N$ Gram matrix $\mathbf{H}_{rb}^H \mathbf{H}_{rb}$ and explicit
  identity $\sigma_b^2 \mathbf{I}_N$ are used in `relayTransmitPower`.
-/

@[expose] public section

namespace Papers.arxiv_2203_12223

open Matrix Complex
open scoped Matrix ComplexOrder

variable {m n N N_a N_b N_w : ℕ}

/-! ### Positive-Definite Perturbations of the Identity -/

private theorem det_isHermitian_eq_ofReal_prod_eigenvalues {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) : A.det = ((∏ i : Fin m, hA.eigenvalues i : ℝ) : ℂ) := by
  simp [hA.det_eq_prod_eigenvalues]

/-- The real part of the determinant of a Hermitian matrix is the product of its eigenvalues. -/
theorem re_det_isHermitian_eq_prod_eigenvalues {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) : A.det.re = ∏ i : Fin m, hA.eigenvalues i := by
  rw [det_isHermitian_eq_ofReal_prod_eigenvalues hA, Complex.ofReal_re]

private theorem im_det_isHermitian {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    A.det.im = 0 := by rw [det_isHermitian_eq_ofReal_prod_eigenvalues hA, Complex.ofReal_im]

/-- The determinant of a Hermitian complex matrix coincides with its real part coerced to `ℂ`. -/
theorem det_isHermitian_eq_ofReal_re {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    A.det = (A.det.re : ℂ) := by
  rw [re_det_isHermitian_eq_prod_eigenvalues hA, det_isHermitian_eq_ofReal_prod_eigenvalues hA]

/-- The real part of the determinant of a positive semidefinite complex matrix is nonnegative. -/
theorem re_det_posSemidef_nonneg {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    0 ≤ A.det.re := by
  rw [re_det_isHermitian_eq_prod_eigenvalues hA.isHermitian]
  exact Finset.prod_nonneg fun i _ ↦ hA.eigenvalues_nonneg i

/-- Perturbing the identity by a positive semidefinite matrix yields a positive definite matrix. -/
theorem posDef_one_add_posSemidef {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    (1 + A).PosDef := Matrix.PosDef.one.add_posSemidef hA

private theorem isHermitian_one_add_posSemidef {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    (1 + A).IsHermitian := (posDef_one_add_posSemidef hA).isHermitian

private theorem isUnit_one_add_posSemidef {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    IsUnit (1 + A) := (posDef_one_add_posSemidef hA).isUnit

private theorem isUnit_det_one_add_posSemidef {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    IsUnit (1 + A).det :=
  (Matrix.isUnit_iff_isUnit_det (1 + A)).mp (isUnit_one_add_posSemidef hA)

/-- The determinant of `1 + A` for a positive semidefinite matrix `A` equals the product of
`1 + λ_i` over the eigenvalues `λ_i` of `A`. -/
theorem det_one_add_posSemidef_eq_prod_eigenvalues {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) :
    (1 + A).det = ∏ i : Fin m, ((1 + hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
  let U := hA.isHermitian.eigenvectorUnitary
  have h1 : (Matrix.diagonal fun _ : Fin m ↦ (1 : ℂ)) = (1 : Matrix (Fin m) (Fin m) ℂ) :=
    Matrix.diagonal_one
  have hspec : (1 : Matrix (Fin m) (Fin m) ℂ) + A =
      Unitary.conjStarAlgAut ℂ (Matrix (Fin m) (Fin m) ℂ) U
        (Matrix.diagonal fun i : Fin m ↦
          (1 : ℂ) + (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) i) := by
    rw [← Matrix.diagonal_add, h1, map_add, map_one, ← hA.isHermitian.spectral_theorem]
  have hU : (U : Matrix (Fin m) (Fin m) ℂ) * star (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    (Unitary.mem_iff.mp U.2).2
  rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, hU, Matrix.det_one, one_mul, Matrix.det_diagonal]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

private theorem re_det_one_add_posSemidef_eq_prod_eigenvalues {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) : (1 + A).det.re = ∏ i : Fin m, (1 + hA.isHermitian.eigenvalues i) := by
  rw [det_one_add_posSemidef_eq_prod_eigenvalues hA, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- The determinant of `1 + A` for positive semidefinite `A` equals its real part coerced to `ℂ`. -/
theorem det_one_add_posSemidef_eq_ofReal_re {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    (1 + A).det = ((1 + A).det.re : ℂ) :=
  det_isHermitian_eq_ofReal_re (isHermitian_one_add_posSemidef hA)

/-- For a positive semidefinite matrix `A`, the real part of `det (1 + A)` is at least `1`. -/
theorem one_le_re_det_one_add_posSemidef {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    1 ≤ (1 + A).det.re := by
  rw [re_det_one_add_posSemidef_eq_prod_eigenvalues hA]
  exact Finset.prod_induction _ (1 ≤ ·)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    (fun i _ ↦ le_add_of_nonneg_right (hA.eigenvalues_nonneg i))

private theorem re_det_one_add_posSemidef_pos {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) :
    0 < (1 + A).det.re := lt_of_lt_of_le zero_lt_one (one_le_re_det_one_add_posSemidef hA)

private theorem posDef_one_add_mul_conjTranspose (B : Matrix (Fin m) (Fin n) ℂ) :
    (1 + B * Bᴴ).PosDef :=
  posDef_one_add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose B)

private theorem isHermitian_one_add_mul_conjTranspose (B : Matrix (Fin m) (Fin n) ℂ) :
    (1 + B * Bᴴ).IsHermitian :=
  isHermitian_one_add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose B)

private theorem isUnit_one_add_mul_conjTranspose (B : Matrix (Fin m) (Fin n) ℂ) :
    IsUnit (1 + B * Bᴴ) :=
  isUnit_one_add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose B)

private theorem isUnit_det_one_add_mul_conjTranspose (B : Matrix (Fin m) (Fin n) ℂ) :
    IsUnit (1 + B * Bᴴ).det :=
  isUnit_det_one_add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose B)

private theorem one_le_re_det_one_add_mul_conjTranspose (B : Matrix (Fin m) (Fin n) ℂ) :
    1 ≤ (1 + B * Bᴴ).det.re :=
  one_le_re_det_one_add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose B)

private theorem re_det_one_add_mul_conjTranspose_pos (B : Matrix (Fin m) (Fin n) ℂ) :
    0 < (1 + B * Bᴴ).det.re :=
  re_det_one_add_posSemidef_pos (Matrix.posSemidef_self_mul_conjTranspose B)

private theorem det_one_add_mul_conjTranspose_eq_ofReal_re (B : Matrix (Fin m) (Fin n) ℂ) :
    (1 + B * Bᴴ).det = ((1 + B * Bᴴ).det.re : ℂ) :=
  det_one_add_posSemidef_eq_ofReal_re (Matrix.posSemidef_self_mul_conjTranspose B)

private theorem logb_re_det_one_add_mul_conjTranspose_nonneg (B : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ Real.logb 2 (1 + B * Bᴴ).det.re :=
  Real.logb_nonneg one_lt_two (one_le_re_det_one_add_mul_conjTranspose B)

/-! ### HR-RIS Configuration and Reflection/Relay Coefficient Matrices -/

/-- Number of active relaying elements $K = |\mathbb{Q}|$ of the HR-RIS. -/
def activeCount (Q : Finset (Fin N)) : ℕ := Q.card

/-- Number of passive reflecting elements $M = N - |\mathbb{Q}|$ of the HR-RIS. -/
def passiveCount (Q : Finset (Fin N)) : ℕ := N - Q.card

theorem activeCount_def (Q : Finset (Fin N)) : activeCount Q = Q.card := rfl
theorem passiveCount_def (Q : Finset (Fin N)) : passiveCount Q = N - Q.card := rfl

/-- The number of active elements does not exceed $N$. -/
theorem activeCount_le (Q : Finset (Fin N)) : activeCount Q ≤ N := by
  simpa [activeCount] using Q.card_le_univ

/-- The passive and active element counts sum to $N$: $M + K = N$. -/
@[simp] theorem passiveCount_add_activeCount (Q : Finset (Fin N)) :
    passiveCount Q + activeCount Q = N := Nat.sub_add_cancel (activeCount_le Q)

/-- The active and passive element counts sum to $N$: $K + M = N$. -/
@[simp] theorem activeCount_add_passiveCount (Q : Finset (Fin N)) :
    activeCount Q + passiveCount Q = N := Nat.add_sub_of_le (activeCount_le Q)

@[simp] theorem activeCount_empty : activeCount (∅ : Finset (Fin N)) = 0 := rfl
@[simp] theorem passiveCount_empty : passiveCount (∅ : Finset (Fin N)) = N := Nat.sub_zero N
@[simp] theorem activeCount_univ : activeCount (Finset.univ : Finset (Fin N)) = N := by
  simp [activeCount]
@[simp] theorem passiveCount_univ : passiveCount (Finset.univ : Finset (Fin N)) = 0 := by
  simp [passiveCount]

/-- Unit-modulus complex phase shift factor $e^{j\mu}$ for a real phase angle $\mu$. -/
noncomputable def phaseFactor (μ : ℝ) : ℂ := Complex.exp (Complex.I * (μ : ℂ))

theorem phaseFactor_def (μ : ℝ) : phaseFactor μ = Complex.exp (Complex.I * (μ : ℂ)) := rfl
@[simp] theorem phaseFactor_zero : phaseFactor 0 = 1 := by simp [phaseFactor]

/-- The complex phase shift factor $e^{j\mu}$ has unit norm. -/
@[simp] theorem norm_phaseFactor (μ : ℝ) : ‖phaseFactor μ‖ = 1 := by
  rw [phaseFactor, mul_comm]; exact Complex.norm_exp_ofReal_mul_I μ

theorem phaseFactor_ne_zero (μ : ℝ) : phaseFactor μ ≠ 0 := Complex.exp_ne_zero _

/-- Complex conjugate of the phase shift factor: $(e^{j\mu})^* = e^{-j\mu}$. -/
theorem star_phaseFactor (μ : ℝ) :
    star (phaseFactor μ) = Complex.exp (-Complex.I * (μ : ℂ)) := by
  rw [phaseFactor, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]

/-- Product of a phase shift factor with its complex conjugate is `1`. -/
theorem phaseFactor_mul_star (μ : ℝ) : phaseFactor μ * star (phaseFactor μ) = 1 := by
  rw [star_phaseFactor, phaseFactor, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero

/-- Product of a conjugate phase shift factor with the phase shift factor is `1`. -/
theorem star_mul_phaseFactor (μ : ℝ) : star (phaseFactor μ) * phaseFactor μ = 1 := by
  rw [mul_comm, phaseFactor_mul_star]

theorem phaseFactor_add (μ₁ μ₂ : ℝ) :
    phaseFactor (μ₁ + μ₂) = phaseFactor μ₁ * phaseFactor μ₂ := by
  rw [phaseFactor, phaseFactor, phaseFactor, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phaseFactor_add_two_pi (μ : ℝ) : phaseFactor (μ + 2 * Real.pi) = phaseFactor μ := by
  rw [phaseFactor_add, phaseFactor_def (2 * Real.pi), mul_comm Complex.I]
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

theorem phaseFactor_sub_two_pi (μ : ℝ) : phaseFactor (μ - 2 * Real.pi) = phaseFactor μ := by
  simpa [sub_add_cancel] using (phaseFactor_add_two_pi (μ - 2 * Real.pi)).symm

theorem phaseFactor_add_zsmul_two_pi (μ : ℝ) (k : ℤ) :
    phaseFactor (μ + (k : ℝ) * (2 * Real.pi)) = phaseFactor μ := by
  rw [phaseFactor_add, phaseFactor_def ((k : ℝ) * (2 * Real.pi))]
  have h1 : Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Principal phase angle representative in $[0, 2\pi)$ for `phaseFactor` (line 135). -/
noncomputable def normalizePhaseTwoPi (μ : ℝ) : ℝ := μ - ⌊μ / (2 * Real.pi)⌋ * (2 * Real.pi)

theorem normalizePhaseTwoPi_def (μ : ℝ) :
    normalizePhaseTwoPi μ = μ - ⌊μ / (2 * Real.pi)⌋ * (2 * Real.pi) := rfl

theorem normalizePhaseTwoPi_mem_Ico (μ : ℝ) :
    normalizePhaseTwoPi μ ∈ Set.Ico 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hle : (⌊μ / (2 * Real.pi)⌋ : ℝ) ≤ μ / (2 * Real.pi) := Int.floor_le _
  have hlt : μ / (2 * Real.pi) < (⌊μ / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [normalizePhaseTwoPi_def, Set.mem_Ico]
  constructor
  · have hmul := (mul_le_mul_iff_left₀ h2pi).mpr hle
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith
  · have hmul := (mul_lt_mul_iff_left₀ h2pi).mpr hlt
    rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
    linarith

theorem phaseFactor_normalizePhaseTwoPi (μ : ℝ) :
    phaseFactor (normalizePhaseTwoPi μ) = phaseFactor μ := by
  rw [normalizePhaseTwoPi_def, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
  exact phaseFactor_add_zsmul_two_pi μ (-⌊μ / (2 * Real.pi)⌋)

/-- Every real phase $\mu$ admits a normalized angle $\mu' \in [0, 2\pi)$ realizing the same
complex phase factor $e^{j\mu'} = e^{j\mu}$. -/
theorem exists_mem_Ico_two_pi_phaseFactor_eq (μ : ℝ) :
    ∃ μ' ∈ Set.Ico 0 (2 * Real.pi), phaseFactor μ' = phaseFactor μ :=
  ⟨normalizePhaseTwoPi μ, normalizePhaseTwoPi_mem_Ico μ, phaseFactor_normalizePhaseTwoPi μ⟩

/-- Total HR-RIS reflection/relay coefficient $\theta_n$ of the $n$-th element, equal to
$|\beta_n| e^{j\mu_n}$ if $n \in \mathbb{Q}$ and $e^{j\mu_n}$ otherwise. -/
noncomputable def thetaCoeff (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) : ℂ :=
  if n ∈ Q then (‖β n‖ : ℂ) * phaseFactor (μ n) else phaseFactor (μ n)

/-- Passive reflection coefficient $\phi_n$ of the $n$-th HR-RIS element, equal to $0$ if
$n \in \mathbb{Q}$ and $e^{j\mu_n}$ otherwise. -/
noncomputable def phiCoeff (Q : Finset (Fin N)) (μ : Fin N → ℝ) (n : Fin N) : ℂ :=
  if n ∈ Q then 0 else phaseFactor (μ n)

/-- Active relay coefficient $\psi_n$ of the $n$-th HR-RIS element, equal to
$|\beta_n| e^{j\mu_n}$ if $n \in \mathbb{Q}$ and $0$ otherwise. -/
noncomputable def psiCoeff (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) : ℂ :=
  if n ∈ Q then (‖β n‖ : ℂ) * phaseFactor (μ n) else 0

theorem thetaCoeff_def (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ) (n : Fin N) :
    thetaCoeff Q β μ n =
      if n ∈ Q then (‖β n‖ : ℂ) * phaseFactor (μ n) else phaseFactor (μ n) := rfl
theorem phiCoeff_def (Q : Finset (Fin N)) (μ : Fin N → ℝ) (n : Fin N) :
    phiCoeff Q μ n = if n ∈ Q then 0 else phaseFactor (μ n) := rfl
theorem psiCoeff_def (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ) (n : Fin N) :
    psiCoeff Q β μ n = if n ∈ Q then (‖β n‖ : ℂ) * phaseFactor (μ n) else 0 := rfl

@[simp] theorem thetaCoeff_of_mem {Q : Finset (Fin N)} (β : Fin N → ℂ) (μ : Fin N → ℝ)
    {n : Fin N} (hn : n ∈ Q) : thetaCoeff Q β μ n = (‖β n‖ : ℂ) * phaseFactor (μ n) := by
  simp [thetaCoeff, hn]
@[simp] theorem thetaCoeff_of_notMem {Q : Finset (Fin N)} (β : Fin N → ℂ) (μ : Fin N → ℝ)
    {n : Fin N} (hn : n ∉ Q) : thetaCoeff Q β μ n = phaseFactor (μ n) := by
  simp [thetaCoeff, hn]
@[simp] theorem phiCoeff_of_mem {Q : Finset (Fin N)} (μ : Fin N → ℝ) {n : Fin N} (hn : n ∈ Q) :
    phiCoeff Q μ n = 0 := by simp [phiCoeff, hn]
@[simp] theorem phiCoeff_of_notMem {Q : Finset (Fin N)} (μ : Fin N → ℝ) {n : Fin N} (hn : n ∉ Q) :
    phiCoeff Q μ n = phaseFactor (μ n) := by simp [phiCoeff, hn]
@[simp] theorem psiCoeff_of_mem {Q : Finset (Fin N)} (β : Fin N → ℂ) (μ : Fin N → ℝ)
    {n : Fin N} (hn : n ∈ Q) : psiCoeff Q β μ n = (‖β n‖ : ℂ) * phaseFactor (μ n) := by
  simp [psiCoeff, hn]
@[simp] theorem psiCoeff_of_notMem {Q : Finset (Fin N)} (β : Fin N → ℂ) (μ : Fin N → ℝ)
    {n : Fin N} (hn : n ∉ Q) : psiCoeff Q β μ n = 0 := by simp [psiCoeff, hn]

theorem norm_thetaCoeff_of_mem {Q : Finset (Fin N)} (β : Fin N → ℂ) (μ : Fin N → ℝ)
    {n : Fin N} (hn : n ∈ Q) : ‖thetaCoeff Q β μ n‖ = ‖β n‖ := by simp [hn]
theorem norm_thetaCoeff_of_notMem {Q : Finset (Fin N)} (β : Fin N → ℂ) (μ : Fin N → ℝ)
    {n : Fin N} (hn : n ∉ Q) : ‖thetaCoeff Q β μ n‖ = 1 := by simp [hn]
theorem norm_phiCoeff_of_mem {Q : Finset (Fin N)} (μ : Fin N → ℝ) {n : Fin N} (hn : n ∈ Q) :
    ‖phiCoeff Q μ n‖ = 0 := by simp [hn]
theorem norm_phiCoeff_of_notMem {Q : Finset (Fin N)} (μ : Fin N → ℝ)
    {n : Fin N} (hn : n ∉ Q) : ‖phiCoeff Q μ n‖ = 1 := by simp [hn]
theorem norm_psiCoeff_of_mem {Q : Finset (Fin N)} (β : Fin N → ℂ) (μ : Fin N → ℝ)
    {n : Fin N} (hn : n ∈ Q) : ‖psiCoeff Q β μ n‖ = ‖β n‖ := by simp [hn]
theorem norm_psiCoeff_of_notMem {Q : Finset (Fin N)} (β : Fin N → ℂ) (μ : Fin N → ℝ)
    {n : Fin N} (hn : n ∉ Q) : ‖psiCoeff Q β μ n‖ = 0 := by simp [hn]

/-- Elementwise additive decomposition $\theta_n = \phi_n + \psi_n$. -/
theorem thetaCoeff_eq_phiCoeff_add_psiCoeff (Q : Finset (Fin N)) (β : Fin N → ℂ)
    (μ : Fin N → ℝ) (n : Fin N) :
    thetaCoeff Q β μ n = phiCoeff Q μ n + psiCoeff Q β μ n := by
  by_cases hn : n ∈ Q <;> simp [hn]

/-- Disjoint support of passive and active coefficients: $\phi_n \psi_n = 0$. -/
@[simp] theorem phiCoeff_mul_psiCoeff (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) : phiCoeff Q μ n * psiCoeff Q β μ n = 0 := by
  by_cases hn : n ∈ Q <;> simp [hn]

/-- Disjoint support of active and passive coefficients: $\psi_n \phi_n = 0$. -/
@[simp] theorem psiCoeff_mul_phiCoeff (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) : psiCoeff Q β μ n * phiCoeff Q μ n = 0 := by
  by_cases hn : n ∈ Q <;> simp [hn]

/-- Disjoint support under conjugation: $\phi_n \psi_n^* = 0$. -/
theorem phiCoeff_mul_star_psiCoeff (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) : phiCoeff Q μ n * star (psiCoeff Q β μ n) = 0 := by
  by_cases hn : n ∈ Q <;> simp [hn]

/-- Disjoint support under conjugation: $\psi_n \phi_n^* = 0$. -/
theorem psiCoeff_mul_star_phiCoeff (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) : psiCoeff Q β μ n * star (phiCoeff Q μ n) = 0 := by
  by_cases hn : n ∈ Q <;> simp [hn]

/-- Magnitude-squared identity for passive coefficients:
$\phi_n \phi_n^* = \mathbf{1}_{n \notin \mathbb{Q}}$. -/
theorem phiCoeff_mul_star_phiCoeff (Q : Finset (Fin N)) (μ : Fin N → ℝ) (n : Fin N) :
    phiCoeff Q μ n * star (phiCoeff Q μ n) = if n ∈ Q then 0 else 1 := by
  by_cases hn : n ∈ Q
  · simp [hn]
  · simp only [hn, ↓reduceIte]; rw [phiCoeff_of_notMem μ hn, phaseFactor_mul_star]

/-- Magnitude-squared identity for active relay coefficients:
$\psi_n \psi_n^* = |\beta_n|^2$ for $n \in \mathbb{Q}$ and $0$ otherwise. -/
theorem psiCoeff_mul_star_psiCoeff (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) :
    psiCoeff Q β μ n * star (psiCoeff Q β μ n) =
      if n ∈ Q then ((‖β n‖ ^ 2 : ℝ) : ℂ) else 0 := by
  by_cases hn : n ∈ Q
  · rw [RCLike.star_def, Complex.mul_conj', norm_psiCoeff_of_mem β μ hn, Complex.ofReal_pow]
    simp [hn]
  · simp [hn]

/-- Magnitude-squared identity for total coefficients: $\theta_n \theta_n^* = |\theta_n|^2$. -/
theorem thetaCoeff_mul_star_thetaCoeff (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) :
    thetaCoeff Q β μ n * star (thetaCoeff Q β μ n) = ((‖thetaCoeff Q β μ n‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- On active elements $n \in \mathbb{Q}$, $\psi_n \psi_n^* = \theta_n \theta_n^*$. -/
theorem psiCoeff_mul_star_psiCoeff_eq_ite_thetaCoeff (Q : Finset (Fin N)) (β : Fin N → ℂ)
    (μ : Fin N → ℝ) (n : Fin N) :
    psiCoeff Q β μ n * star (psiCoeff Q β μ n) =
      if n ∈ Q then thetaCoeff Q β μ n * star (thetaCoeff Q β μ n) else 0 := by
  by_cases hn : n ∈ Q <;> simp [hn]

/-- Unit-modulus constraint $|\beta_n| = 1$ for all passive elements $n \notin \mathbb{Q}$. -/
def HasUnitPassiveModulus (Q : Finset (Fin N)) (β : Fin N → ℂ) : Prop :=
  ∀ n : Fin N, n ∉ Q → ‖β n‖ = 1

theorem HasUnitPassiveModulus_def (Q : Finset (Fin N)) (β : Fin N → ℂ) :
    HasUnitPassiveModulus Q β = (∀ n : Fin N, n ∉ Q → ‖β n‖ = 1) := rfl
@[simp] theorem hasUnitPassiveModulus_iff (Q : Finset (Fin N)) (β : Fin N → ℂ) :
    HasUnitPassiveModulus Q β ↔ ∀ n : Fin N, n ∉ Q → ‖β n‖ = 1 := Iff.rfl

/-- Under `HasUnitPassiveModulus Q β`, $\theta_n = |\beta_n| e^{j\mu_n}$ holds for all $n$. -/
theorem HasUnitPassiveModulus.thetaCoeff_eq {Q : Finset (Fin N)} {β : Fin N → ℂ}
    (h : HasUnitPassiveModulus Q β) (μ : Fin N → ℝ) (n : Fin N) :
    thetaCoeff Q β μ n = (‖β n‖ : ℂ) * phaseFactor (μ n) := by
  by_cases hn : n ∈ Q <;> simp [hn, h n]

/-- Under `HasUnitPassiveModulus Q β`, $|\theta_n| = |\beta_n|$ holds for all $n$. -/
theorem HasUnitPassiveModulus.norm_thetaCoeff {Q : Finset (Fin N)} {β : Fin N → ℂ}
    (h : HasUnitPassiveModulus Q β) (μ : Fin N → ℝ) (n : Fin N) :
    ‖thetaCoeff Q β μ n‖ = ‖β n‖ := by
  rw [h.thetaCoeff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    norm_phaseFactor, mul_one]

/-- When all elements are active ($\mathbb{Q} = \mathrm{univ}$), `HasUnitPassiveModulus` holds. -/
theorem hasUnitPassiveModulus_univ (β : Fin N → ℂ) : HasUnitPassiveModulus Finset.univ β :=
  fun _ hn ↦ (hn (Finset.mem_univ _)).elim

/-- Any unit-modulus vector satisfies `HasUnitPassiveModulus`. -/
theorem hasUnitPassiveModulus_of_norm_eq_one (Q : Finset (Fin N)) {β : Fin N → ℂ}
    (hβ : ∀ n, ‖β n‖ = 1) : HasUnitPassiveModulus Q β := fun n _ ↦ hβ n

/-- Total diagonal reflection/relay matrix
$\mathbf{\Theta} = \mathrm{diag}\{\theta_1, \dots, \theta_N\} \in \mathbb{C}^{N \times N}$. -/
noncomputable def thetaMatrix (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (thetaCoeff Q β μ)

/-- Passive diagonal reflection matrix
$\mathbf{\Phi} = \mathrm{diag}\{\phi_1, \dots, \phi_N\} \in \mathbb{C}^{N \times N}$. -/
noncomputable def phiMatrix (Q : Finset (Fin N)) (μ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (phiCoeff Q μ)

/-- Active diagonal relay matrix
$\mathbf{\Psi} = \mathrm{diag}\{\psi_1, \dots, \psi_N\} \in \mathbb{C}^{N \times N}$. -/
noncomputable def psiMatrix (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (psiCoeff Q β μ)

theorem thetaMatrix_def (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    thetaMatrix Q β μ = Matrix.diagonal (thetaCoeff Q β μ) := rfl
theorem phiMatrix_def (Q : Finset (Fin N)) (μ : Fin N → ℝ) :
    phiMatrix Q μ = Matrix.diagonal (phiCoeff Q μ) := rfl
theorem psiMatrix_def (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    psiMatrix Q β μ = Matrix.diagonal (psiCoeff Q β μ) := rfl

@[simp] theorem thetaMatrix_apply_self (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) : thetaMatrix Q β μ n n = thetaCoeff Q β μ n := Matrix.diagonal_apply_eq _ n
@[simp] theorem phiMatrix_apply_self (Q : Finset (Fin N)) (μ : Fin N → ℝ) (n : Fin N) :
    phiMatrix Q μ n n = phiCoeff Q μ n := Matrix.diagonal_apply_eq _ n
@[simp] theorem psiMatrix_apply_self (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (n : Fin N) : psiMatrix Q β μ n n = psiCoeff Q β μ n := Matrix.diagonal_apply_eq _ n

theorem thetaMatrix_apply_ne (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) : thetaMatrix Q β μ i j = 0 := Matrix.diagonal_apply_ne _ hij
theorem phiMatrix_apply_ne (Q : Finset (Fin N)) (μ : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    phiMatrix Q μ i j = 0 := Matrix.diagonal_apply_ne _ hij
theorem psiMatrix_apply_ne (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) : psiMatrix Q β μ i j = 0 := Matrix.diagonal_apply_ne _ hij

/-- Matrix decomposition $\mathbf{\Theta} = \mathbf{\Phi} + \mathbf{\Psi}$. -/
theorem thetaMatrix_eq_phiMatrix_add_psiMatrix (Q : Finset (Fin N)) (β : Fin N → ℂ)
    (μ : Fin N → ℝ) : thetaMatrix Q β μ = phiMatrix Q μ + psiMatrix Q β μ := by
  have h : thetaCoeff Q β μ = fun n ↦ phiCoeff Q μ n + psiCoeff Q β μ n :=
    funext (thetaCoeff_eq_phiCoeff_add_psiCoeff Q β μ)
  rw [thetaMatrix, phiMatrix, psiMatrix, h, Matrix.diagonal_add]

/-- Orthogonality of passive and active coefficient matrices:
$\mathbf{\Phi} \mathbf{\Psi}^H = \mathbf{0}$. -/
@[simp] theorem phiMatrix_mul_conjTranspose_psiMatrix (Q : Finset (Fin N)) (β : Fin N → ℂ)
    (μ : Fin N → ℝ) : phiMatrix Q μ * (psiMatrix Q β μ)ᴴ = 0 := by
  simp only [phiMatrix, psiMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_eq_zero]
  ext n; exact phiCoeff_mul_star_psiCoeff Q β μ n

/-- Orthogonality of active and passive coefficient matrices:
$\mathbf{\Psi} \mathbf{\Phi}^H = \mathbf{0}$. -/
@[simp] theorem psiMatrix_mul_conjTranspose_phiMatrix (Q : Finset (Fin N)) (β : Fin N → ℂ)
    (μ : Fin N → ℝ) : psiMatrix Q β μ * (phiMatrix Q μ)ᴴ = 0 := by
  simp only [phiMatrix, psiMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_eq_zero]
  ext n; exact psiCoeff_mul_star_phiCoeff Q β μ n

/-- Diagonal Gram matrix of active relay coefficients:
$\mathbf{\Psi} \mathbf{\Psi}^H = \mathrm{diag}(\mathbf{1}_{n \in \mathbb{Q}} |\beta_n|^2)$. -/
theorem psiMatrix_mul_conjTranspose_psiMatrix (Q : Finset (Fin N)) (β : Fin N → ℂ)
    (μ : Fin N → ℝ) :
    psiMatrix Q β μ * (psiMatrix Q β μ)ᴴ =
      Matrix.diagonal (fun n : Fin N ↦ if n ∈ Q then ((‖β n‖ ^ 2 : ℝ) : ℂ) else 0) := by
  rw [psiMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext (psiCoeff_mul_star_psiCoeff Q β μ))

/-- Diagonal Gram matrix of passive reflection coefficients:
$\mathbf{\Phi} \mathbf{\Phi}^H = \mathrm{diag}(\mathbf{1}_{n \notin \mathbb{Q}})$. -/
theorem phiMatrix_mul_conjTranspose_phiMatrix (Q : Finset (Fin N)) (μ : Fin N → ℝ) :
    phiMatrix Q μ * (phiMatrix Q μ)ᴴ =
      Matrix.diagonal (fun n : Fin N ↦ if n ∈ Q then 0 else 1) := by
  rw [phiMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext (phiCoeff_mul_star_phiCoeff Q μ))

/-- Conventional passive RIS boundary case ($K = 0$, $\mathbb{Q} = \emptyset$):
$\mathbf{\Psi} = \mathbf{0}$. -/
@[simp] theorem psiMatrix_empty (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    psiMatrix (∅ : Finset (Fin N)) β μ = 0 := by
  simp only [psiMatrix, Matrix.diagonal_eq_zero]; ext n; simp

/-- Conventional passive RIS boundary case ($K = 0$, $\mathbb{Q} = \emptyset$):
$\mathbf{\Theta} = \mathbf{\Phi}$. -/
@[simp] theorem thetaMatrix_empty (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    thetaMatrix (∅ : Finset (Fin N)) β μ = phiMatrix ∅ μ := by
  rw [thetaMatrix_eq_phiMatrix_add_psiMatrix, psiMatrix_empty, add_zero]

/-- Full AF relay station boundary case ($K = N$, $\mathbb{Q} = \mathrm{univ}$):
$\mathbf{\Phi} = \mathbf{0}$. -/
@[simp] theorem phiMatrix_univ (μ : Fin N → ℝ) :
    phiMatrix (Finset.univ : Finset (Fin N)) μ = 0 := by
  simp only [phiMatrix, Matrix.diagonal_eq_zero]; ext n; simp

/-- Full AF relay station boundary case ($K = N$, $\mathbb{Q} = \mathrm{univ}$):
$\mathbf{\Theta} = \mathbf{\Psi}$. -/
@[simp] theorem thetaMatrix_univ (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    thetaMatrix (Finset.univ : Finset (Fin N)) β μ = psiMatrix Finset.univ β μ := by
  rw [thetaMatrix_eq_phiMatrix_add_psiMatrix, phiMatrix_univ, zero_add]

/-! ### Transmission from Alice to Bob, Active Relay Power, and Bob's Covert Rate -/

/-- Effective combined Alice-to-Bob channel matrix
$\mathbf{H}_{rb} \mathbf{\Theta} \mathbf{H}_{ar} + \mathbf{H}_{ab} \in
\mathbb{C}^{N_b \times N_a}$. -/
def effectiveBobChannel (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    Matrix (Fin N_b) (Fin N_a) ℂ := H_rb * Θ * H_ar + H_ab

theorem effectiveBobChannel_def (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    effectiveBobChannel H_rb Θ H_ar H_ab = H_rb * Θ * H_ar + H_ab := rfl

/-- Total effective noise vector at Bob $\mathbf{n}_{bt} = \mathbf{H}_{rb} \mathbf{\Psi}
\mathbf{n}_r + \mathbf{n}_b \in \mathbb{C}^{N_b}$. -/
def bobEffectiveNoise (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ)
    (n_r : Fin N → ℂ) (n_b : Fin N_b → ℂ) : Fin N_b → ℂ := (H_rb * Ψ) *ᵥ n_r + n_b

theorem bobEffectiveNoise_def (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (n_r : Fin N → ℂ) (n_b : Fin N_b → ℂ) :
    bobEffectiveNoise H_rb Ψ n_r n_b = (H_rb * Ψ) *ᵥ n_r + n_b := rfl

/-- Expanded received signal vector at Bob separating active relay, passive reflection, direct
link, and noise terms. -/
noncomputable def bobReceivedSignalExpanded (P_a : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Φ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (x : Fin N_a → ℂ) (n_r : Fin N → ℂ)
    (n_b : Fin N_b → ℂ) : Fin N_b → ℂ :=
  (Real.sqrt P_a : ℂ) • ((H_rb * Ψ * H_ar) *ᵥ x) +
    (Real.sqrt P_a : ℂ) • ((H_rb * Φ * H_ar) *ᵥ x) +
    (Real.sqrt P_a : ℂ) • (H_ab *ᵥ x) + (H_rb * Ψ) *ᵥ n_r + n_b

/-- Compact received signal vector at Bob:
$\mathbf{y}_b = \sqrt{P_a}(\mathbf{H}_{rb}\mathbf{\Theta}\mathbf{H}_{ar} +
\mathbf{H}_{ab})\mathbf{x} + \mathbf{n}_{bt}$. -/
noncomputable def bobReceivedSignal (P_a : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (x : Fin N_a → ℂ) (n_r : Fin N → ℂ)
    (n_b : Fin N_b → ℂ) : Fin N_b → ℂ :=
  (Real.sqrt P_a : ℂ) • (effectiveBobChannel H_rb Θ H_ar H_ab *ᵥ x) +
    bobEffectiveNoise H_rb Ψ n_r n_b

/-- Equivalence of the expanded and compact forms of Bob's received signal $\mathbf{y}_b$ whenever
$\mathbf{\Theta} = \mathbf{\Phi} + \mathbf{\Psi}$. -/
theorem bobReceivedSignalExpanded_eq_bobReceivedSignal (P_a : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) {Θ Φ Ψ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : Θ = Φ + Ψ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) (x : Fin N_a → ℂ) (n_r : Fin N → ℂ)
    (n_b : Fin N_b → ℂ) :
    bobReceivedSignalExpanded P_a H_rb Φ Ψ H_ar H_ab x n_r n_b =
      bobReceivedSignal P_a H_rb Θ Ψ H_ar H_ab x n_r n_b := by
  subst hΘ
  simp only [bobReceivedSignalExpanded, bobReceivedSignal, effectiveBobChannel, bobEffectiveNoise,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec, smul_add]
  abel

/-- Equivalence of the expanded and compact forms of Bob's received signal for `thetaMatrix`,
`phiMatrix`, and `psiMatrix`. -/
theorem bobReceivedSignalExpanded_thetaMatrix_eq (P_a : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Q : Finset (Fin N)) (β : Fin N → ℂ) (μ : Fin N → ℝ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ)
    (x : Fin N_a → ℂ) (n_r : Fin N → ℂ) (n_b : Fin N_b → ℂ) :
    bobReceivedSignalExpanded P_a H_rb (phiMatrix Q μ) (psiMatrix Q β μ) H_ar H_ab x n_r n_b =
      bobReceivedSignal P_a H_rb (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_ab x n_r n_b :=
  bobReceivedSignalExpanded_eq_bobReceivedSignal P_a H_rb
    (thetaMatrix_eq_phiMatrix_add_psiMatrix Q β μ) H_ar H_ab x n_r n_b

/-- Active relay transmit power at the HR-RIS:
$P_r = \mathrm{Re}\,\mathrm{trace}(\mathbf{\Psi}(P_a \mathbf{H}_{rb}^H \mathbf{H}_{rb} +
\sigma_b^2 \mathbf{I}_N)\mathbf{\Psi}^H)$. -/
def relayTransmitPower (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Matrix.trace (Ψ * ((P_a : ℂ) • (H_rbᴴ * H_rb) +
    (σ_b_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * Ψᴴ)).re

theorem relayTransmitPower_def (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    relayTransmitPower P_a σ_b_sq H_rb Ψ =
      (Matrix.trace (Ψ * ((P_a : ℂ) • (H_rbᴴ * H_rb) +
        (σ_b_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * Ψᴴ)).re := rfl

@[simp] theorem relayTransmitPower_zero_right (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ) :
    relayTransmitPower P_a σ_b_sq H_rb 0 = 0 := by simp [relayTransmitPower]
theorem relayTransmitPower_psiMatrix_empty (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) :
    relayTransmitPower P_a σ_b_sq H_rb (psiMatrix ∅ β μ) = 0 := by simp

/-- The active relay transmit power $P_r$ is nonnegative whenever $P_a \ge 0$ and
$\sigma_b^2 \ge 0$. -/
theorem relayTransmitPower_nonneg {P_a σ_b_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 ≤ σ_b_sq)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ relayTransmitPower P_a σ_b_sq H_rb Ψ := by
  have h1 : ((P_a : ℂ) • (H_rbᴴ * H_rb)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self H_rb).smul (by exact_mod_cast hPa)
  have h2 : ((σ_b_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast hσ)
  have hM := (h1.add h2).mul_mul_conjTranspose_same Ψ
  exact (RCLike.nonneg_iff.mp hM.trace_nonneg).1

/-- The inner trace defining `relayTransmitPower` has zero imaginary part for all real
$P_a, \sigma_b^2$, so taking `.re` is lossless. -/
theorem im_trace_relayTransmitPower_eq_zero (P_a σ_b_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace (Ψ * ((P_a : ℂ) • (H_rbᴴ * H_rb) +
      (σ_b_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * Ψᴴ)).im = 0 := by
  set M : Matrix (Fin N) (Fin N) ℂ :=
    (P_a : ℂ) • (H_rbᴴ * H_rb) + (σ_b_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hM : M.IsHermitian := by
    have h1 : ((P_a : ℂ) • (H_rbᴴ * H_rb)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (Matrix.posSemidef_conjTranspose_mul_self H_rb).isHermitian.eq]
    have h2 : ((σ_b_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
    exact h1.add h2
  have hconj : (Ψ * M * Ψᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
  have htr : star (Matrix.trace (Ψ * M * Ψᴴ)) = Matrix.trace (Ψ * M * Ψᴴ) := by
    calc star (Matrix.trace (Ψ * M * Ψᴴ))
        = Matrix.trace (Ψ * M * Ψᴴ)ᴴ := (Matrix.trace_conjTranspose _).symm
      _ = Matrix.trace (Ψ * M * Ψᴴ) := by rw [hconj.eq]
  exact Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using htr)

/-- Bob's signal covariance matrix
$\mathbf{U}_b = (\mathbf{H}_{rb}\mathbf{\Theta}\mathbf{H}_{ar} + \mathbf{H}_{ab})
(\mathbf{H}_{rb}\mathbf{\Theta}\mathbf{H}_{ar} + \mathbf{H}_{ab})^H$. -/
def bobSignalCov (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    Matrix (Fin N_b) (Fin N_b) ℂ :=
  effectiveBobChannel H_rb Θ H_ar H_ab * (effectiveBobChannel H_rb Θ H_ar H_ab)ᴴ

/-- Bob's aggregate normalized noise covariance matrix
$\mathbf{R} = \mathbf{I}_{N_b} + (\mathbf{H}_{rb}\mathbf{\Psi})(\mathbf{H}_{rb}\mathbf{\Psi})^H$. -/
def bobNoiseCov (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N_b) (Fin N_b) ℂ := 1 + (H_rb * Ψ) * (H_rb * Ψ)ᴴ

theorem bobSignalCov_def (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    bobSignalCov H_rb Θ H_ar H_ab =
      effectiveBobChannel H_rb Θ H_ar H_ab * (effectiveBobChannel H_rb Θ H_ar H_ab)ᴴ := rfl
theorem bobNoiseCov_def (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    bobNoiseCov H_rb Ψ = 1 + (H_rb * Ψ) * (H_rb * Ψ)ᴴ := rfl

/-- Expanded product form $\mathbf{R} = \mathbf{I}_{N_b} + \mathbf{H}_{rb}\mathbf{\Psi}
\mathbf{\Psi}^H\mathbf{H}_{rb}^H$. -/
theorem bobNoiseCov_eq (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    bobNoiseCov H_rb Ψ = 1 + H_rb * Ψ * Ψᴴ * H_rbᴴ := by
  simp [bobNoiseCov, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Bob's signal covariance matrix $\mathbf{U}_b$ is positive semidefinite. -/
theorem posSemidef_bobSignalCov (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) : (bobSignalCov H_rb Θ H_ar H_ab).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- Bob's signal covariance matrix $\mathbf{U}_b$ is Hermitian. -/
theorem isHermitian_bobSignalCov (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) : (bobSignalCov H_rb Θ H_ar H_ab).IsHermitian :=
  (posSemidef_bobSignalCov H_rb Θ H_ar H_ab).isHermitian

/-- The real part of the determinant of Bob's signal covariance matrix $\mathbf{U}_b$ is
nonnegative. -/
theorem re_det_bobSignalCov_nonneg (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) : 0 ≤ (bobSignalCov H_rb Θ H_ar H_ab).det.re :=
  re_det_posSemidef_nonneg (posSemidef_bobSignalCov H_rb Θ H_ar H_ab)

/-- Bob's noise covariance matrix $\mathbf{R}$ is positive definite. -/
theorem posDef_bobNoiseCov (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    (bobNoiseCov H_rb Ψ).PosDef := posDef_one_add_mul_conjTranspose (H_rb * Ψ)

/-- Bob's noise covariance matrix $\mathbf{R}$ is Hermitian. -/
theorem isHermitian_bobNoiseCov (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : (bobNoiseCov H_rb Ψ).IsHermitian :=
  isHermitian_one_add_mul_conjTranspose (H_rb * Ψ)

/-- Bob's noise covariance matrix $\mathbf{R}$ is invertible. -/
theorem isUnit_bobNoiseCov (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    IsUnit (bobNoiseCov H_rb Ψ) := isUnit_one_add_mul_conjTranspose (H_rb * Ψ)

/-- The determinant of Bob's noise covariance matrix $\mathbf{R}$ is a unit. -/
theorem isUnit_det_bobNoiseCov (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : IsUnit (bobNoiseCov H_rb Ψ).det :=
  isUnit_det_one_add_mul_conjTranspose (H_rb * Ψ)

/-- The determinant of Bob's noise covariance matrix satisfies $1 \le \mathrm{Re}\det\mathbf{R}$. -/
theorem one_le_re_det_bobNoiseCov (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : 1 ≤ (bobNoiseCov H_rb Ψ).det.re :=
  one_le_re_det_one_add_mul_conjTranspose (H_rb * Ψ)

/-- The determinant of Bob's noise covariance matrix has strictly positive real part. -/
theorem re_det_bobNoiseCov_pos (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : 0 < (bobNoiseCov H_rb Ψ).det.re :=
  re_det_one_add_mul_conjTranspose_pos (H_rb * Ψ)

/-- The determinant of Bob's noise covariance matrix equals its real part coerced to `ℂ`. -/
theorem det_bobNoiseCov_eq_ofReal_re (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    (bobNoiseCov H_rb Ψ).det = ((bobNoiseCov H_rb Ψ).det.re : ℂ) :=
  det_one_add_mul_conjTranspose_eq_ofReal_re (H_rb * Ψ)

/-- The base-2 logarithm of $\det\mathbf{R}$ is nonnegative: $\log_2 |\mathbf{R}| \ge 0$. -/
theorem logb_re_det_bobNoiseCov_nonneg (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ Real.logb 2 (bobNoiseCov H_rb Ψ).det.re :=
  logb_re_det_one_add_mul_conjTranspose_nonneg (H_rb * Ψ)

/-- When $\mathbf{\Psi} = \mathbf{0}$, Bob's noise covariance matrix reduces to
$\mathbf{I}_{N_b}$. -/
@[simp] theorem bobNoiseCov_zero_right (H_rb : Matrix (Fin N_b) (Fin N) ℂ) :
    bobNoiseCov H_rb 0 = 1 := by simp [bobNoiseCov]

/-- For a purely passive RIS ($\mathbb{Q} = \emptyset$), $\mathbf{R} = \mathbf{I}_{N_b}$. -/
theorem bobNoiseCov_psiMatrix_empty (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (β : Fin N → ℂ) (μ : Fin N → ℝ) : bobNoiseCov H_rb (psiMatrix ∅ β μ) = 1 := by simp

/-- For a purely passive RIS ($\mathbb{Q} = \emptyset$), $\det\mathbf{R} = 1$. -/
theorem det_bobNoiseCov_psiMatrix_empty (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (β : Fin N → ℂ) (μ : Fin N → ℝ) : (bobNoiseCov H_rb (psiMatrix ∅ β μ)).det = 1 := by simp

/-- Bob's signal-to-noise matrix $\mathbf{\Omega}_b = P_a \mathbf{U}_b \mathbf{R}^{-1} /
\sigma_b^2 \in \mathbb{C}^{N_b \times N_b}$. -/
noncomputable def bobOmegaMatrix (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) : Matrix (Fin N_b) (Fin N_b) ℂ :=
  ((P_a / σ_b_sq : ℝ) : ℂ) • (bobSignalCov H_rb Θ H_ar H_ab * (bobNoiseCov H_rb Ψ)⁻¹)

theorem bobOmegaMatrix_def (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab =
      ((P_a / σ_b_sq : ℝ) : ℂ) •
        (bobSignalCov H_rb Θ H_ar H_ab * (bobNoiseCov H_rb Ψ)⁻¹) := rfl

@[simp] theorem bobOmegaMatrix_zero_power (σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) : bobOmegaMatrix 0 σ_b_sq H_rb Θ Ψ H_ar H_ab = 0 := by
  simp [bobOmegaMatrix]

/-- Bob's achievable covert rate
$f(\mathbf{\Theta}, P_a) = \log_2 |\mathbf{I}_{N_b} + \mathbf{\Omega}_b|$. -/
noncomputable def bobCovertRate (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) : ℝ :=
  Real.logb 2 ((1 + bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re)

theorem bobCovertRate_def (P_a σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) :
    bobCovertRate P_a σ_b_sq H_rb Θ Ψ H_ar H_ab =
      Real.logb 2 ((1 + bobOmegaMatrix P_a σ_b_sq H_rb Θ Ψ H_ar H_ab).det.re) := rfl

@[simp] theorem bobCovertRate_zero_power (σ_b_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_ab : Matrix (Fin N_b) (Fin N_a) ℂ) : bobCovertRate 0 σ_b_sq H_rb Θ Ψ H_ar H_ab = 0 := by
  simp [bobCovertRate]

/-! ### Binary Hypothesis Testing at Willie and Problem (P1) -/

/-- Effective combined Alice-to-Willie channel matrix
$\mathbf{H}_{rw} \mathbf{\Theta} \mathbf{H}_{ar} + \mathbf{H}_{aw} \in
\mathbb{C}^{N_w \times N_a}$. -/
def effectiveWillieChannel (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    Matrix (Fin N_w) (Fin N_a) ℂ := H_rw * Θ * H_ar + H_aw

theorem effectiveWillieChannel_def (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    effectiveWillieChannel H_rw Θ H_ar H_aw = H_rw * Θ * H_ar + H_aw := rfl

/-- Total effective noise vector at Willie under $\mathcal{H}_1$:
$\mathbf{n}_{wt} = \mathbf{H}_{rw} \mathbf{\Psi} \mathbf{n}_r + \mathbf{n}_w \in
\mathbb{C}^{N_w}$. -/
def willieEffectiveNoise (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ)
    (n_r : Fin N → ℂ) (n_w : Fin N_w → ℂ) : Fin N_w → ℂ := (H_rw * Ψ) *ᵥ n_r + n_w

theorem willieEffectiveNoise_def (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (n_r : Fin N → ℂ) (n_w : Fin N_w → ℂ) :
    willieEffectiveNoise H_rw Ψ n_r n_w = (H_rw * Ψ) *ᵥ n_r + n_w := rfl

/-- Willie's received signal vector under the null hypothesis $\mathcal{H}_0$ (Alice silent):
$\mathbf{y}_w = \mathbf{n}_w$. -/
def willieReceivedH0 (n_w : Fin N_w → ℂ) : Fin N_w → ℂ := n_w

@[simp] theorem willieReceivedH0_def (n_w : Fin N_w → ℂ) : willieReceivedH0 n_w = n_w := rfl

/-- Willie's received signal vector under the alternative hypothesis $\mathcal{H}_1$ (Alice
transmitting):
$\mathbf{y}_w = \sqrt{P_a}(\mathbf{H}_{rw}\mathbf{\Theta}\mathbf{H}_{ar} +
\mathbf{H}_{aw})\mathbf{x} + \mathbf{H}_{rw}\mathbf{\Psi}\mathbf{n}_r + \mathbf{n}_w$. -/
noncomputable def willieReceivedH1 (P_a : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (x : Fin N_a → ℂ) (n_r : Fin N → ℂ)
    (n_w : Fin N_w → ℂ) : Fin N_w → ℂ :=
  (Real.sqrt P_a : ℂ) • (effectiveWillieChannel H_rw Θ H_ar H_aw *ᵥ x) +
    willieEffectiveNoise H_rw Ψ n_r n_w

theorem willieReceivedH1_def (P_a : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (x : Fin N_a → ℂ) (n_r : Fin N → ℂ)
    (n_w : Fin N_w → ℂ) :
    willieReceivedH1 P_a H_rw Θ Ψ H_ar H_aw x n_r n_w =
      (Real.sqrt P_a : ℂ) • (effectiveWillieChannel H_rw Θ H_ar H_aw *ᵥ x) +
        willieEffectiveNoise H_rw Ψ n_r n_w := rfl

/-- When $P_a = 0$ and $\mathbf{\Psi} = \mathbf{0}$, Willie's received signal under
$\mathcal{H}_1$ coincides with $\mathcal{H}_0$. -/
@[simp] theorem willieReceivedH1_zero_power_zero_psi (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (x : Fin N_a → ℂ) (n_r : Fin N → ℂ)
    (n_w : Fin N_w → ℂ) :
    willieReceivedH1 0 H_rw Θ 0 H_ar H_aw x n_r n_w = willieReceivedH0 n_w := by
  simp [willieReceivedH1, willieEffectiveNoise, willieReceivedH0]

/-- Willie's signal covariance matrix
$\mathbf{U}_w = (\mathbf{H}_{rw}\mathbf{\Theta}\mathbf{H}_{ar} + \mathbf{H}_{aw})
(\mathbf{H}_{rw}\mathbf{\Theta}\mathbf{H}_{ar} + \mathbf{H}_{aw})^H$. -/
def willieSignalCov (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    Matrix (Fin N_w) (Fin N_w) ℂ :=
  effectiveWillieChannel H_rw Θ H_ar H_aw * (effectiveWillieChannel H_rw Θ H_ar H_aw)ᴴ

/-- Willie's normalized aggregate noise covariance matrix
$\mathbf{M} = \mathbf{I}_{N_w} + (\mathbf{H}_{rw}\mathbf{\Psi})(\mathbf{H}_{rw}\mathbf{\Psi})^H$. -/
def willieNoiseCov (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N_w) (Fin N_w) ℂ := 1 + (H_rw * Ψ) * (H_rw * Ψ)ᴴ

theorem willieSignalCov_def (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieSignalCov H_rw Θ H_ar H_aw =
      effectiveWillieChannel H_rw Θ H_ar H_aw * (effectiveWillieChannel H_rw Θ H_ar H_aw)ᴴ := rfl
theorem willieNoiseCov_def (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    willieNoiseCov H_rw Ψ = 1 + (H_rw * Ψ) * (H_rw * Ψ)ᴴ := rfl

/-- Expanded product form $\mathbf{M} = \mathbf{I}_{N_w} + \mathbf{H}_{rw}\mathbf{\Psi}
\mathbf{\Psi}^H\mathbf{H}_{rw}^H$. -/
theorem willieNoiseCov_eq (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    willieNoiseCov H_rw Ψ = 1 + H_rw * Ψ * Ψᴴ * H_rwᴴ := by
  simp [willieNoiseCov, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Covariance matrix $\sigma_w^2 \mathbf{I}_{N_w}$ of Willie's observation under
$\mathcal{H}_0$. -/
def willieCovH0 (σ_w_sq : ℝ) : Matrix (Fin N_w) (Fin N_w) ℂ :=
  (σ_w_sq : ℂ) • (1 : Matrix (Fin N_w) (Fin N_w) ℂ)

/-- Covariance matrix $P_a \mathbf{U}_w + \sigma_w^2 \mathbf{M}$ of Willie's observation under
$\mathcal{H}_1$. -/
def willieCovH1 (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : Matrix (Fin N_w) (Fin N_w) ℂ :=
  (P_a : ℂ) • willieSignalCov H_rw Θ H_ar H_aw + (σ_w_sq : ℂ) • willieNoiseCov H_rw Ψ

theorem willieCovH0_def (σ_w_sq : ℝ) :
    willieCovH0 (N_w := N_w) σ_w_sq = (σ_w_sq : ℂ) • (1 : Matrix (Fin N_w) (Fin N_w) ℂ) := rfl
theorem willieCovH1_def (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieCovH1 P_a σ_w_sq H_rw Θ Ψ H_ar H_aw =
      (P_a : ℂ) • willieSignalCov H_rw Θ H_ar H_aw +
        (σ_w_sq : ℂ) • willieNoiseCov H_rw Ψ := rfl

/-- Willie's signal covariance matrix $\mathbf{U}_w$ is positive semidefinite. -/
theorem posSemidef_willieSignalCov (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : (willieSignalCov H_rw Θ H_ar H_aw).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- Willie's signal covariance matrix $\mathbf{U}_w$ is Hermitian. -/
theorem isHermitian_willieSignalCov (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : (willieSignalCov H_rw Θ H_ar H_aw).IsHermitian :=
  (posSemidef_willieSignalCov H_rw Θ H_ar H_aw).isHermitian

/-- The real part of the determinant of Willie's signal covariance matrix $\mathbf{U}_w$ is
nonnegative. -/
theorem re_det_willieSignalCov_nonneg (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : 0 ≤ (willieSignalCov H_rw Θ H_ar H_aw).det.re :=
  re_det_posSemidef_nonneg (posSemidef_willieSignalCov H_rw Θ H_ar H_aw)

/-- The imaginary part of $\det \mathbf{U}_w$ is zero. -/
@[simp] theorem im_det_willieSignalCov_eq_zero (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : (willieSignalCov H_rw Θ H_ar H_aw).det.im = 0 :=
  im_det_isHermitian (isHermitian_willieSignalCov H_rw Θ H_ar H_aw)

/-- The determinant $\det \mathbf{U}_w$ coincides with its real part coerced to `ℂ`. -/
theorem det_willieSignalCov_eq_ofReal_re (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    (willieSignalCov H_rw Θ H_ar H_aw).det = ((willieSignalCov H_rw Θ H_ar H_aw).det.re : ℂ) :=
  det_isHermitian_eq_ofReal_re (isHermitian_willieSignalCov H_rw Θ H_ar H_aw)

/-- Eigenvalue decomposition determinant identity for Willie's signal covariance matrix:
$|\mathbf{U}_w| = \prod_{i=1}^{N_w} \omega_i$ in `ℂ`. -/
theorem det_willieSignalCov_eq_prod_eigenvalues (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    (willieSignalCov H_rw Θ H_ar H_aw).det =
      ∏ i : Fin N_w, ((isHermitian_willieSignalCov H_rw Θ H_ar H_aw).eigenvalues i : ℂ) :=
  (isHermitian_willieSignalCov H_rw Θ H_ar H_aw).det_eq_prod_eigenvalues

/-- Real-valued eigenvalue decomposition determinant identity for Willie's signal covariance
matrix: $\mathrm{Re}|\mathbf{U}_w| = \prod_{i=1}^{N_w} \omega_i$. -/
theorem re_det_willieSignalCov_eq_prod_eigenvalues (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    (willieSignalCov H_rw Θ H_ar H_aw).det.re =
      ∏ i : Fin N_w, (isHermitian_willieSignalCov H_rw Θ H_ar H_aw).eigenvalues i :=
  re_det_isHermitian_eq_prod_eigenvalues (isHermitian_willieSignalCov H_rw Θ H_ar H_aw)

private theorem exists_evd_of_isHermitian {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    ∃ G : Matrix (Fin m) (Fin m) ℂ, IsUnit G ∧
      A = G * Matrix.diagonal (fun i : Fin m ↦ (hA.eigenvalues i : ℂ)) * G⁻¹ := by
  let U := hA.eigenvectorUnitary
  let G : Matrix (Fin m) (Fin m) ℂ := U
  have hU1 : G * star G = 1 := (Unitary.mem_iff.mp U.2).2
  have hU2 : star G * G = 1 := (Unitary.mem_iff.mp U.2).1
  have hG_inv : G⁻¹ = star G := Matrix.inv_eq_right_inv hU1
  have hG_unit : IsUnit G := ⟨⟨G, star G, hU1, hU2⟩, rfl⟩
  have hspec := hA.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hspec
  refine ⟨G, hG_unit, ?_⟩
  rw [hG_inv]
  change A = (U : Matrix (Fin m) (Fin m) ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star (U : Matrix (Fin m) (Fin m) ℂ)
  exact hspec

/-- Explicit eigenvalue decomposition $\mathbf{U}_w = \mathbf{G}\mathbf{\Xi}\mathbf{G}^{-1}$
with invertible eigenvector matrix $\mathbf{G}$ (Section II-C, lines 189–190). -/
theorem exists_evd_willieSignalCov (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    ∃ G : Matrix (Fin N_w) (Fin N_w) ℂ, IsUnit G ∧
      willieSignalCov H_rw Θ H_ar H_aw =
        G * Matrix.diagonal (fun i : Fin N_w ↦
          ((isHermitian_willieSignalCov H_rw Θ H_ar H_aw).eigenvalues i : ℂ)) * G⁻¹ :=
  exists_evd_of_isHermitian (isHermitian_willieSignalCov H_rw Θ H_ar H_aw)

/-- Willie's noise covariance matrix $\mathbf{M}$ is positive definite. -/
theorem posDef_willieNoiseCov (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    (willieNoiseCov H_rw Ψ).PosDef := posDef_one_add_mul_conjTranspose (H_rw * Ψ)

/-- Willie's noise covariance matrix $\mathbf{M}$ is Hermitian. -/
theorem isHermitian_willieNoiseCov (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : (willieNoiseCov H_rw Ψ).IsHermitian :=
  isHermitian_one_add_mul_conjTranspose (H_rw * Ψ)

/-- The imaginary part of $\det \mathbf{M}$ is zero. -/
@[simp] theorem im_det_willieNoiseCov_eq_zero (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : (willieNoiseCov H_rw Ψ).det.im = 0 :=
  im_det_isHermitian (isHermitian_willieNoiseCov H_rw Ψ)

/-- The determinant $\det \mathbf{M}$ coincides with its real part coerced to `ℂ`. -/
theorem det_willieNoiseCov_eq_ofReal_re (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    (willieNoiseCov H_rw Ψ).det = ((willieNoiseCov H_rw Ψ).det.re : ℂ) :=
  det_isHermitian_eq_ofReal_re (isHermitian_willieNoiseCov H_rw Ψ)

/-- Willie's noise covariance matrix $\mathbf{M}$ is invertible. -/
theorem isUnit_willieNoiseCov (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    IsUnit (willieNoiseCov H_rw Ψ) := isUnit_one_add_mul_conjTranspose (H_rw * Ψ)

/-- The determinant of Willie's noise covariance matrix satisfies
$1 \le \mathrm{Re}\det\mathbf{M}$. -/
theorem one_le_re_det_willieNoiseCov (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : 1 ≤ (willieNoiseCov H_rw Ψ).det.re :=
  one_le_re_det_one_add_mul_conjTranspose (H_rw * Ψ)

/-- The determinant of Willie's noise covariance matrix has strictly positive real part. -/
theorem re_det_willieNoiseCov_pos (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) : 0 < (willieNoiseCov H_rw Ψ).det.re :=
  re_det_one_add_mul_conjTranspose_pos (H_rw * Ψ)

/-- Eigenvalue decomposition determinant identity for Willie's noise covariance matrix:
$|\mathbf{M}| = \prod_{i=1}^{N_w} \kappa_i$ in `ℂ`. -/
theorem det_willieNoiseCov_eq_prod_eigenvalues (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    (willieNoiseCov H_rw Ψ).det =
      ∏ i : Fin N_w, ((isHermitian_willieNoiseCov H_rw Ψ).eigenvalues i : ℂ) :=
  (isHermitian_willieNoiseCov H_rw Ψ).det_eq_prod_eigenvalues

/-- Real-valued eigenvalue decomposition determinant identity for Willie's noise covariance
matrix: $\mathrm{Re}|\mathbf{M}| = \prod_{i=1}^{N_w} \kappa_i$. -/
theorem re_det_willieNoiseCov_eq_prod_eigenvalues (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    (willieNoiseCov H_rw Ψ).det.re =
      ∏ i : Fin N_w, (isHermitian_willieNoiseCov H_rw Ψ).eigenvalues i :=
  re_det_isHermitian_eq_prod_eigenvalues (isHermitian_willieNoiseCov H_rw Ψ)

/-- Explicit eigenvalue decomposition $\mathbf{M} = \mathbf{J}\mathbf{\Lambda}\mathbf{J}^{-1}$
with invertible eigenvector matrix $\mathbf{J}$ (Section II-C, lines 189–190). -/
theorem exists_evd_willieNoiseCov (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    ∃ J : Matrix (Fin N_w) (Fin N_w) ℂ, IsUnit J ∧
      willieNoiseCov H_rw Ψ =
        J * Matrix.diagonal (fun i : Fin N_w ↦
          ((isHermitian_willieNoiseCov H_rw Ψ).eigenvalues i : ℂ)) * J⁻¹ :=
  exists_evd_of_isHermitian (isHermitian_willieNoiseCov H_rw Ψ)

/-- Willie's signal-to-interference-plus-noise ratio (SINR) under $\mathcal{H}_1$:
$\gamma_w = \frac{|\mathbf{U}_w| P_a}{|\mathbf{M}| \sigma_w^2}$. -/
noncomputable def willieSINR (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : ℝ :=
  (willieSignalCov H_rw Θ H_ar H_aw).det.re * P_a /
    ((willieNoiseCov H_rw Ψ).det.re * σ_w_sq)

theorem willieSINR_def (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieSINR P_a σ_w_sq H_rw Θ Ψ H_ar H_aw =
      (willieSignalCov H_rw Θ H_ar H_aw).det.re * P_a /
        ((willieNoiseCov H_rw Ψ).det.re * σ_w_sq) := rfl

@[simp] theorem willieSINR_zero_power (σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : willieSINR 0 σ_w_sq H_rw Θ Ψ H_ar H_aw = 0 := by
  simp [willieSINR]

/-- Willie's SINR $\gamma_w$ expressed in terms of the eigenvalue products of $\mathbf{U}_w$ and
$\mathbf{M}$. -/
theorem willieSINR_eq_prod_eigenvalues (P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieSINR P_a σ_w_sq H_rw Θ Ψ H_ar H_aw =
      (∏ i : Fin N_w, (isHermitian_willieSignalCov H_rw Θ H_ar H_aw).eigenvalues i) * P_a /
        ((∏ i : Fin N_w, (isHermitian_willieNoiseCov H_rw Ψ).eigenvalues i) * σ_w_sq) := by
  rw [willieSINR, re_det_willieSignalCov_eq_prod_eigenvalues,
    re_det_willieNoiseCov_eq_prod_eigenvalues]

/-- Willie's SINR $\gamma_w$ is nonnegative whenever $P_a \ge 0$ and $\sigma_w^2 > 0$. -/
theorem willieSINR_nonneg {P_a σ_w_sq : ℝ} (hPa : 0 ≤ P_a) (hσ : 0 < σ_w_sq)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (Θ Ψ : Matrix (Fin N) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    0 ≤ willieSINR P_a σ_w_sq H_rw Θ Ψ H_ar H_aw :=
  div_nonneg (mul_nonneg (re_det_willieSignalCov_nonneg H_rw Θ H_ar H_aw) hPa)
    (mul_pos (re_det_willieNoiseCov_pos H_rw Ψ) hσ).le

/-- Kullback-Leibler divergence formula
$\mathcal{D}_{01}(L, \gamma_w) = L \left[\ln(1 + \gamma_w) - \frac{\gamma_w}{1 + \gamma_w}\right]$
over $L$ channel uses as a function of Willie's SINR $\gamma_w$. -/
noncomputable def klDivergenceD01 (L γ_w : ℝ) : ℝ :=
  L * (Real.log (1 + γ_w) - γ_w / (1 + γ_w))

theorem klDivergenceD01_def (L γ_w : ℝ) :
    klDivergenceD01 L γ_w = L * (Real.log (1 + γ_w) - γ_w / (1 + γ_w)) := rfl
@[simp] theorem klDivergenceD01_zero (L : ℝ) : klDivergenceD01 L 0 = 0 := by simp [klDivergenceD01]
@[simp] theorem klDivergenceD01_zero_left (γ_w : ℝ) : klDivergenceD01 0 γ_w = 0 := by
  simp [klDivergenceD01]

/-- For $L \ge 0$ and $\gamma_w \ge 0$, the KL divergence $\mathcal{D}_{01}(L, \gamma_w)$ is
nonnegative. -/
theorem klDivergenceD01_nonneg {L γ_w : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ_w) :
    0 ≤ klDivergenceD01 L γ_w := by
  rw [klDivergenceD01]
  refine mul_nonneg hL (sub_nonneg.mpr ?_)
  have h1 : 0 < 1 + γ_w := by linarith
  have h2 : γ_w / (1 + γ_w) = 1 - (1 + γ_w)⁻¹ := by field_simp [h1.ne']; ring
  rw [h2]
  exact Real.one_sub_inv_le_log_of_pos h1

/-- Willie's Kullback-Leibler divergence $\mathcal{D}_{01}$ evaluated at Willie's SINR
$\gamma_w$. -/
noncomputable def willieKLDivergence (L P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) : ℝ :=
  klDivergenceD01 L (willieSINR P_a σ_w_sq H_rw Θ Ψ H_ar H_aw)

theorem willieKLDivergence_def (L P_a σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieKLDivergence L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw =
      klDivergenceD01 L (willieSINR P_a σ_w_sq H_rw Θ Ψ H_ar H_aw) := rfl

@[simp] theorem willieKLDivergence_zero_power (L σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    willieKLDivergence L 0 σ_w_sq H_rw Θ Ψ H_ar H_aw = 0 := by simp [willieKLDivergence]

/-- Willie's KL divergence $\mathcal{D}_{01}$ is nonnegative whenever $L \ge 0$, $P_a \ge 0$, and
$\sigma_w^2 > 0$. -/
theorem willieKLDivergence_nonneg {L P_a σ_w_sq : ℝ} (hL : 0 ≤ L) (hPa : 0 ≤ P_a)
    (hσ : 0 < σ_w_sq) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (Θ Ψ : Matrix (Fin N) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    0 ≤ willieKLDivergence L P_a σ_w_sq H_rw Θ Ψ H_ar H_aw :=
  klDivergenceD01_nonneg hL (willieSINR_nonneg hPa hσ H_rw Θ Ψ H_ar H_aw)

/-- Feasibility predicate for optimization problem $\mathrm{(P1)}$: covertness constraint
$\mathcal{D}_{01} \le 2\epsilon^2$, passive unit-modulus constraint $|\beta_n| = 1$ for
$n \notin \mathbb{Q}$, and Alice's transmit power constraint $0 \le P_a \le P_a^{\mathrm{max}}$. -/
def IsFeasibleP1 (Q : Finset (Fin N)) (ε P_a_max L σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) (P_a : ℝ) : Prop :=
  willieKLDivergence L P_a σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw ≤
      2 * ε ^ 2 ∧
    HasUnitPassiveModulus Q β ∧
    0 ≤ P_a ∧
    P_a ≤ P_a_max

theorem IsFeasibleP1_def (Q : Finset (Fin N)) (ε P_a_max L σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) (P_a : ℝ) :
    IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a =
      (willieKLDivergence L P_a σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw ≤
          2 * ε ^ 2 ∧
        HasUnitPassiveModulus Q β ∧
        0 ≤ P_a ∧
        P_a ≤ P_a_max) := rfl

@[simp] theorem isFeasibleP1_iff (Q : Finset (Fin N)) (ε P_a_max L σ_w_sq : ℝ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) (P_a : ℝ) :
    IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a ↔
      willieKLDivergence L P_a σ_w_sq H_rw (thetaMatrix Q β μ) (psiMatrix Q β μ) H_ar H_aw ≤
          2 * ε ^ 2 ∧
        HasUnitPassiveModulus Q β ∧
        0 ≤ P_a ∧
        P_a ≤ P_a_max := Iff.rfl

/-- Zero transmit power $P_a = 0$ is always feasible for Problem $\mathrm{(P1)}$ whenever
$P_a^{\mathrm{max}} \ge 0$ and $\beta$ satisfies the passive unit-modulus constraint. -/
theorem isFeasibleP1_zero_power (Q : Finset (Fin N)) (ε : ℝ) {P_a_max : ℝ}
    (hPmax : 0 ≤ P_a_max) (L σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    {β : Fin N → ℂ} (hβ : HasUnitPassiveModulus Q β) (μ : Fin N → ℝ) :
    IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ 0 := by
  refine ⟨?_, hβ, le_rfl, hPmax⟩
  rw [willieKLDivergence_zero_power]
  positivity

/-- The feasible set of Problem $\mathrm{(P1)}$ is nonempty whenever $P_a^{\mathrm{max}} \ge 0$. -/
theorem exists_isFeasibleP1 (Q : Finset (Fin N)) (ε : ℝ) {P_a_max : ℝ}
    (hPmax : 0 ≤ P_a_max) (L σ_w_sq : ℝ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    ∃ (β : Fin N → ℂ) (μ : Fin N → ℝ) (P_a : ℝ),
      IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, 0,
    isFeasibleP1_zero_power Q ε hPmax L σ_w_sq H_rw H_ar H_aw
      (hasUnitPassiveModulus_of_norm_eq_one Q fun _ ↦ norm_one) (fun _ ↦ 0)⟩

/-- Full feasibility predicate combining Problem $\mathrm{(P1)}$ (Equation (11)) with the active
relay transmit power budget $P_r \le P_r^{\mathrm{max}}$ from Section II-B (line 157). -/
def IsFeasibleP1WithRelayBudget (Q : Finset (Fin N)) (ε P_a_max P_r_max L σ_b_sq σ_w_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ)
    (β : Fin N → ℂ) (μ : Fin N → ℝ) (P_a : ℝ) : Prop :=
  IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a ∧
    relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ≤ P_r_max

theorem IsFeasibleP1WithRelayBudget_def (Q : Finset (Fin N))
    (ε P_a_max P_r_max L σ_b_sq σ_w_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) (P_a : ℝ) :
    IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw β μ P_a =
      (IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a ∧
        relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ≤ P_r_max) := rfl

@[simp] theorem isFeasibleP1WithRelayBudget_iff (Q : Finset (Fin N))
    (ε P_a_max P_r_max L σ_b_sq σ_w_sq : ℝ) (H_rb : Matrix (Fin N_b) (Fin N) ℂ)
    (H_rw : Matrix (Fin N_w) (Fin N) ℂ) (H_ar : Matrix (Fin N) (Fin N_a) ℂ)
    (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) (β : Fin N → ℂ) (μ : Fin N → ℝ) (P_a : ℝ) :
    IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw β μ P_a ↔
      IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a ∧
        relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ≤ P_r_max := Iff.rfl

theorem IsFeasibleP1WithRelayBudget.isFeasibleP1 {Q : Finset (Fin N)}
    {ε P_a_max P_r_max L σ_b_sq σ_w_sq : ℝ} {H_rb : Matrix (Fin N_b) (Fin N) ℂ}
    {H_rw : Matrix (Fin N_w) (Fin N) ℂ} {H_ar : Matrix (Fin N) (Fin N_a) ℂ}
    {H_aw : Matrix (Fin N_w) (Fin N_a) ℂ} {β : Fin N → ℂ} {μ : Fin N → ℝ} {P_a : ℝ}
    (h : IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw β μ
      P_a) : IsFeasibleP1 Q ε P_a_max L σ_w_sq H_rw H_ar H_aw β μ P_a := h.1

theorem IsFeasibleP1WithRelayBudget.relayPower_le {Q : Finset (Fin N)}
    {ε P_a_max P_r_max L σ_b_sq σ_w_sq : ℝ} {H_rb : Matrix (Fin N_b) (Fin N) ℂ}
    {H_rw : Matrix (Fin N_w) (Fin N) ℂ} {H_ar : Matrix (Fin N) (Fin N_a) ℂ}
    {H_aw : Matrix (Fin N_w) (Fin N_a) ℂ} {β : Fin N → ℂ} {μ : Fin N → ℝ} {P_a : ℝ}
    (h : IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw β μ
      P_a) : relayTransmitPower P_a σ_b_sq H_rb (psiMatrix Q β μ) ≤ P_r_max := h.2

/-- The combined Problem $\mathrm{(P1)}$ and relay power budget feasible set is nonempty whenever
$P_a^{\mathrm{max}} \ge 0$ and $P_r^{\mathrm{max}} \ge 0$. -/
theorem exists_isFeasibleP1WithRelayBudget (Q : Finset (Fin N)) (ε : ℝ) {P_a_max P_r_max : ℝ}
    (hPa : 0 ≤ P_a_max) (hPr : 0 ≤ P_r_max) (L σ_b_sq σ_w_sq : ℝ)
    (H_rb : Matrix (Fin N_b) (Fin N) ℂ) (H_rw : Matrix (Fin N_w) (Fin N) ℂ)
    (H_ar : Matrix (Fin N) (Fin N_a) ℂ) (H_aw : Matrix (Fin N_w) (Fin N_a) ℂ) :
    ∃ (β : Fin N → ℂ) (μ : Fin N → ℝ) (P_a : ℝ),
      IsFeasibleP1WithRelayBudget Q ε P_a_max P_r_max L σ_b_sq σ_w_sq H_rb H_rw H_ar H_aw β μ
        P_a := by
  let β0 : Fin N → ℂ := fun n ↦ if n ∈ Q then 0 else 1
  have hβ0 : HasUnitPassiveModulus Q β0 := fun n hn ↦ by simp [β0, hn]
  have hΨ0 : psiMatrix Q β0 (fun _ ↦ 0) = 0 := by
    rw [psiMatrix_def, Matrix.diagonal_eq_zero]; ext n
    by_cases hn : n ∈ Q <;> simp [β0, hn]
  refine ⟨β0, fun _ ↦ 0, 0,
    isFeasibleP1_zero_power Q ε hPa L σ_w_sq H_rw H_ar H_aw hβ0 (fun _ ↦ 0), ?_⟩
  simpa [hΨ0] using hPr

end Papers.arxiv_2203_12223
