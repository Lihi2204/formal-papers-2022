module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikun Liao, Feng Wang, Vincent K. N. Lau,
   "Optimized Design for IRS-Assisted Integrated Sensing and Communication Systems in Clutter
   Environments", arXiv:2208.03970 (v1), https://arxiv.org/abs/2208.03970v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Channel Model and Hermitian Quadratic Forms for IRS-Assisted ISAC

Foundational channel parameters, uniform linear array (ULA) steering vectors, diagonal IRS phase
matrices, effective communication/sensing/clutter channels, Hermitian quadratic and sesquilinear
forms, rank-one outer-product decompositions, and Cauchy–Schwarz rank-one projection inequalities
for IRS-assisted integrated sensing and communication (ISAC) systems in clutter environments,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03970.IrsIsacChannel` and
  `Papers.arxiv_2208_03970.IrsIsacChannel.IsPhysical`: complex channel matrices, ULA geometric
  parameters, AWGN variances, BS power budget, and QoS/interference thresholds.
- `Papers.arxiv_2208_03970.phaseMatrix` and
  `Papers.arxiv_2208_03970.unitModulus_iff_exists_angle_Ioc`: unit-modulus diagonal IRS
  phase-shift matrix $\boldsymbol{\Phi} = \mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_N})$ and
  $(0, 2\pi]$ phase-angle characterization.
- `Papers.arxiv_2208_03970.steeringVec`, `Papers.arxiv_2208_03970.effectiveCuChannel`,
  `Papers.arxiv_2208_03970.effectiveTargetChannel`, and
  `Papers.arxiv_2208_03970.effectiveClutterChannel`: ULA array steering vector
  $\boldsymbol{\alpha}(\theta_l)$ and effective BS-to-CU, BS-to-target, and BS-to-clutter channel
  vectors.
- `Papers.arxiv_2208_03970.quadForm`, `Papers.arxiv_2208_03970.quadFormRe`,
  `Papers.arxiv_2208_03970.bilinearForm`: Hermitian quadratic and sesquilinear forms.
- `Papers.arxiv_2208_03970.posSemidef_sub_rankOne_of_posSemidef`: Cauchy–Schwarz rank-one
  subtraction lemma proving $\boldsymbol{W} - \tilde{\boldsymbol{w}}\tilde{\boldsymbol{w}}^H
  \succeq \boldsymbol{0}$ for $\tilde{\boldsymbol{w}} = (\boldsymbol{h}^H \boldsymbol{W}
  \boldsymbol{h})^{-1/2} \boldsymbol{W}\boldsymbol{h}$.
- `Papers.arxiv_2208_03970.exists_vecMulVec_of_posSemidef_rank_le_one` and
  `Papers.arxiv_2208_03970.exists_eigen_vecMulVec_of_posSemidef_rank_le_one`: rank-one
  outer-product and maximal-eigenvalue decompositions for positive-semidefinite matrices of rank
  at most `1`.

## Source correspondence

- `arXiv:2208.03970v1`, Section II (`main.tex`, lines 91–158): channel links,
  $\boldsymbol{\Phi}$, $\boldsymbol{\alpha}(\theta_l)$, $\boldsymbol{h}_{\mathrm{CU},k}$,
  $\boldsymbol{h}_{\mathrm{target},l}$, and $\boldsymbol{g}_{\mathrm{clutter},q}$.
- `arXiv:2208.03970v1`, Section III.A (`main.tex`, lines 206–208) & Appendix A (`main.tex`,
  lines 486–498): EVD rank-one factorization and positive-semidefinite rank-one subtraction.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for compiled source discrepancies in
later sections.
-/

@[expose] public section

namespace Papers.arxiv_2208_03970

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Channel Parameters and Physical Conditions -/

/-- Channel matrices, ULA geometry, noise variances, power budget, and QoS/interference thresholds
for an IRS-assisted ISAC system with `M` BS antennas, `N` IRS elements, `K` communication users,
`Q` clutter scatterers, and `L` sensing targets. -/
@[ext]
structure IrsIsacChannel (M N K Q L : ℕ) where
  /-- Base station to IRS channel matrix $\boldsymbol{G} \in \mathbb{C}^{N \times M}$. -/
  bsToIrs : Matrix (Fin N) (Fin M) ℂ
  /-- Direct BS-to-CU channel vectors $\boldsymbol{h}_{bu,k} \in \mathbb{C}^{M \times 1}$. -/
  bsToCu : Fin K → (Fin M → ℂ)
  /-- IRS-to-CU channel vectors $\boldsymbol{h}_{iu,k} \in \mathbb{C}^{N \times 1}$. -/
  irsToCu : Fin K → (Fin N → ℂ)
  /-- Direct BS-to-clutter channel vectors $\boldsymbol{g}_{bc,q} \in \mathbb{C}^{M \times 1}$. -/
  bsToClutter : Fin Q → (Fin M → ℂ)
  /-- IRS-to-clutter channel vectors $\boldsymbol{g}_{ic,q} \in \mathbb{C}^{N \times 1}$. -/
  irsToClutter : Fin Q → (Fin N → ℂ)
  /-- Target angles $\theta_l \in (-\pi/2, \pi/2)$ with respect to the IRS. -/
  targetAngle : Fin L → ℝ
  /-- Inter-element spacing $d_{\mathrm{IRS}}$ of the IRS uniform linear array. -/
  elementSpacing : ℝ
  /-- RF carrier wavelength $\lambda$. -/
  wavelength : ℝ
  /-- Receiver AWGN variances $\sigma_k^2$ at the CUs. -/
  noiseVar : Fin K → ℝ
  /-- Maximum BS transmit power budget $P_0$. -/
  maxPower : ℝ
  /-- Minimum required SINR thresholds $\Gamma_k$ for the CUs. -/
  sinrThresh : Fin K → ℝ
  /-- Maximum tolerable interference power thresholds $\eta_q$ for the clutters. -/
  clutterThresh : Fin Q → ℝ
  /-- Maximum tolerable cross-correlation pattern threshold $\xi$. -/
  crossThresh : ℝ

/-- Standing physical dimension, angle-domain, and positivity conditions on an `IrsIsacChannel`:
$M > 1$ BS antennas, $N > 1$ IRS elements, nonempty CU and clutter sets ($K, Q \ge 1$), at least
two targets ($L > 1$ for pairwise cross-correlation), $\theta_l \in (-\pi/2, \pi/2)$, and
strictly positive spacing, wavelength, noise variances, power budget, SINR thresholds, and clutter
thresholds. -/
structure IrsIsacChannel.IsPhysical {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L) : Prop where
  /-- Multi-antenna BS ($M > 1$). -/
  one_lt_M : 1 < M
  /-- Multi-element IRS ULA ($N > 1$). -/
  one_lt_N : 1 < N
  /-- At least one communication user ($K \ge 1$). -/
  zero_lt_K : 0 < K
  /-- At least one clutter scatterer ($Q \ge 1$). -/
  zero_lt_Q : 0 < Q
  /-- At least two sensing targets ($L > 1$). -/
  one_lt_L : 1 < L
  /-- Target angles lie in $(-\pi/2, \pi/2)$. -/
  targetAngle_mem : ∀ l : Fin L, ch.targetAngle l ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  /-- Positive IRS element spacing $d_{\mathrm{IRS}} > 0$. -/
  elementSpacing_pos : 0 < ch.elementSpacing
  /-- Positive RF wavelength $\lambda > 0$. -/
  wavelength_pos : 0 < ch.wavelength
  /-- Positive AWGN variance $\sigma_k^2 > 0$ at each CU. -/
  noiseVar_pos : ∀ k : Fin K, 0 < ch.noiseVar k
  /-- Positive BS transmit power budget $P_0 > 0$. -/
  maxPower_pos : 0 < ch.maxPower
  /-- Positive SINR threshold $\Gamma_k > 0$ for each CU. -/
  sinrThresh_pos : ∀ k : Fin K, 0 < ch.sinrThresh k
  /-- Positive clutter interference threshold $\eta_q > 0$ for each clutter. -/
  clutterThresh_pos : ∀ q : Fin Q, 0 < ch.clutterThresh q

namespace IrsIsacChannel.IsPhysical

variable {M N K Q L : ℕ} {ch : IrsIsacChannel M N K Q L}

/-- Positivity of BS antenna count $M$ for a physical channel. -/
theorem zero_lt_M (h : ch.IsPhysical) : 0 < M := Nat.zero_lt_of_lt h.one_lt_M

/-- Positivity of IRS element count $N$ for a physical channel. -/
theorem zero_lt_N (h : ch.IsPhysical) : 0 < N := Nat.zero_lt_of_lt h.one_lt_N

/-- Positivity of sensing target count $L$ for a physical channel. -/
theorem zero_lt_L (h : ch.IsPhysical) : 0 < L := Nat.zero_lt_of_lt h.one_lt_L

end IrsIsacChannel.IsPhysical

/-! ### IRS Phase-Shifting Matrix and ULA Steering Vectors -/

/-- Diagonal IRS phase-shifting matrix $\boldsymbol{\Phi}(\boldsymbol{\phi}) =
\mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_N})$. -/
noncomputable def phaseMatrix {N : ℕ} (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I)

lemma phaseMatrix_def {N : ℕ} (φ : Fin N → ℝ) :
    phaseMatrix φ = Matrix.diagonal fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I) := rfl

@[simp, grind =]
lemma phaseMatrix_apply_same {N : ℕ} (φ : Fin N → ℝ) (n : Fin N) :
    phaseMatrix φ n n = Complex.exp ((φ n : ℂ) * Complex.I) := by
  simp [phaseMatrix_def]

@[simp, grind =]
lemma phaseMatrix_apply_ne {N : ℕ} (φ : Fin N → ℝ) {m n : Fin N} (h : m ≠ n) :
    phaseMatrix φ m n = 0 := by
  simp [phaseMatrix_def, h]

@[simp]
lemma phaseMatrix_zero {N : ℕ} : phaseMatrix (fun _ : Fin N ↦ (0 : ℝ)) = 1 := by
  ext m n
  by_cases h : m = n
  · subst h; simp
  · simp [h]

lemma conjTranspose_phaseMatrix {N : ℕ} (φ : Fin N → ℝ) :
    (phaseMatrix φ)ᴴ = Matrix.diagonal fun n ↦ Complex.exp (-((φ n : ℂ) * Complex.I)) := by
  ext m n
  by_cases h : m = n
  · subst h
    simp [phaseMatrix_def, ← Complex.exp_conj]
  · simp [phaseMatrix_def, h, Ne.symm h]

/-- Unitarity of `phaseMatrix φ`: $\boldsymbol{\Phi}^H \boldsymbol{\Phi} = \boldsymbol{I}_N$. -/
@[simp]
theorem conjTranspose_phaseMatrix_mul_self {N : ℕ} (φ : Fin N → ℝ) :
    (phaseMatrix φ)ᴴ * phaseMatrix φ = 1 := by
  ext m n
  by_cases h : m = n
  · subst h
    simp [conjTranspose_phaseMatrix, ← Complex.exp_add]
  · simp [conjTranspose_phaseMatrix, h]

/-- Unitarity of `phaseMatrix φ`: $\boldsymbol{\Phi} \boldsymbol{\Phi}^H = \boldsymbol{I}_N$. -/
@[simp]
theorem phaseMatrix_mul_conjTranspose_self {N : ℕ} (φ : Fin N → ℝ) :
    phaseMatrix φ * (phaseMatrix φ)ᴴ = 1 := by
  ext m n
  by_cases h : m = n
  · subst h
    simp [conjTranspose_phaseMatrix, ← Complex.exp_add]
  · simp [conjTranspose_phaseMatrix, h]

/-- Each diagonal entry of `phaseMatrix φ` has unit modulus. -/
theorem norm_phaseMatrix_diag {N : ℕ} (φ : Fin N → ℝ) (n : Fin N) :
    ‖phaseMatrix φ n n‖ = 1 := by
  simp

/-- Every unit-modulus complex scalar is realized as $e^{j\phi}$ for an angle
$\phi \in (0, 2\pi]$. -/
theorem unitModulus_iff_exists_angle_Ioc (z : ℂ) :
    ‖z‖ = 1 ↔ ∃ φ ∈ Set.Ioc 0 (2 * Real.pi), Complex.exp ((φ : ℂ) * Complex.I) = z := by
  refine ⟨fun hz ↦ ?_, fun ⟨φ, _, hφ⟩ ↦ hφ ▸ Complex.norm_exp_ofReal_mul_I φ⟩
  have hre : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  by_cases hpos : 0 < Complex.arg z
  · exact ⟨Complex.arg z, ⟨hpos, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩, hre⟩
  · refine ⟨Complex.arg z + 2 * Real.pi,
      ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hre]

/-- ULA array steering vector $\boldsymbol{\alpha}(\theta_l) \in \mathbb{C}^{N \times 1}$ with
$n$-th entry $e^{j \frac{2\pi n d_{\mathrm{IRS}}}{\lambda} \sin \theta_l}$ (`0`-indexed). -/
noncomputable def steeringVec {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (l : Fin L) : Fin N → ℂ :=
  fun n : Fin N ↦ Complex.exp
    (((2 * Real.pi * (n : ℝ) * ch.elementSpacing / ch.wavelength) *
      Real.sin (ch.targetAngle l) : ℝ) * Complex.I)

lemma steeringVec_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L) (l : Fin L) :
    steeringVec ch l = fun n : Fin N ↦ Complex.exp
      (((2 * Real.pi * (n : ℝ) * ch.elementSpacing / ch.wavelength) *
        Real.sin (ch.targetAngle l) : ℝ) * Complex.I) := rfl

@[grind =]
lemma steeringVec_apply {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (l : Fin L) (n : Fin N) :
    steeringVec ch l n = Complex.exp
      (((2 * Real.pi * (n : ℝ) * ch.elementSpacing / ch.wavelength) *
        Real.sin (ch.targetAngle l) : ℝ) * Complex.I) := rfl

/-- Every entry of `steeringVec ch l` has unit modulus. -/
@[simp]
theorem norm_steeringVec_apply {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (l : Fin L) (n : Fin N) :
    ‖steeringVec ch l n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Squared Euclidean norm $\boldsymbol{\alpha}(\theta_l)^H \boldsymbol{\alpha}(\theta_l) = N$. -/
@[simp]
theorem dotProduct_star_steeringVec_self {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (l : Fin L) :
    star (steeringVec ch l) ⬝ᵥ steeringVec ch l = (N : ℂ) := by
  have hsum : star (steeringVec ch l) ⬝ᵥ steeringVec ch l = ∑ _ : Fin N, (1 : ℂ) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Pi.star_apply, steeringVec_apply, ← starRingEnd_apply, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have hzero :
        ((2 * Real.pi * (n : ℝ) * ch.elementSpacing / ch.wavelength *
          Real.sin (ch.targetAngle l) : ℝ) : ℂ) * (-Complex.I) +
        ((2 * Real.pi * (n : ℝ) * ch.elementSpacing / ch.wavelength *
          Real.sin (ch.targetAngle l) : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero]
  simp [hsum]

/-! ### Effective Channels -/

/-- Effective BS-to-CU channel vector
$\boldsymbol{h}_{\mathrm{CU},k}(\boldsymbol{\Phi}) = \boldsymbol{G}^H \boldsymbol{\Phi}^H
\boldsymbol{h}_{iu,k} + \boldsymbol{h}_{bu,k}$. -/
noncomputable def effectiveCuChannel {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : Fin M → ℂ :=
  (ch.bsToIrsᴴ * Φᴴ) *ᵥ ch.irsToCu k + ch.bsToCu k

lemma effectiveCuChannel_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    effectiveCuChannel ch Φ k = (ch.bsToIrsᴴ * Φᴴ) *ᵥ ch.irsToCu k + ch.bsToCu k := rfl

@[simp]
lemma effectiveCuChannel_zero {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L) (k : Fin K) :
    effectiveCuChannel ch 0 k = ch.bsToCu k := by
  simp [effectiveCuChannel_def]

/-- Effective BS-to-target LoS channel vector
$\boldsymbol{h}_{\mathrm{target},l}(\boldsymbol{\Phi}) = \boldsymbol{G}^H \boldsymbol{\Phi}^H
\boldsymbol{\alpha}(\theta_l)$, with no direct BS-to-target link due to clutter blockage. -/
noncomputable def effectiveTargetChannel {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (l : Fin L) : Fin M → ℂ :=
  (ch.bsToIrsᴴ * Φᴴ) *ᵥ steeringVec ch l

lemma effectiveTargetChannel_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (l : Fin L) :
    effectiveTargetChannel ch Φ l = (ch.bsToIrsᴴ * Φᴴ) *ᵥ steeringVec ch l := rfl

@[simp]
lemma effectiveTargetChannel_zero {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L) (l : Fin L) :
    effectiveTargetChannel ch 0 l = 0 := by
  simp [effectiveTargetChannel_def]

/-- Effective BS-to-clutter channel vector
$\boldsymbol{g}_{\mathrm{clutter},q}(\boldsymbol{\Phi}) = \boldsymbol{G}^H \boldsymbol{\Phi}^H
\boldsymbol{g}_{ic,q} + \boldsymbol{g}_{bc,q}$. -/
noncomputable def effectiveClutterChannel {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (q : Fin Q) : Fin M → ℂ :=
  (ch.bsToIrsᴴ * Φᴴ) *ᵥ ch.irsToClutter q + ch.bsToClutter q

lemma effectiveClutterChannel_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (q : Fin Q) :
    effectiveClutterChannel ch Φ q =
      (ch.bsToIrsᴴ * Φᴴ) *ᵥ ch.irsToClutter q + ch.bsToClutter q := rfl

@[simp]
lemma effectiveClutterChannel_zero {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L) (q : Fin Q) :
    effectiveClutterChannel ch 0 q = ch.bsToClutter q := by
  simp [effectiveClutterChannel_def]

/-! ### Hermitian Quadratic and Sesquilinear Forms -/

/-- Complex sesquilinear form $\boldsymbol{x}^H \boldsymbol{A} \boldsymbol{y}$. -/
def bilinearForm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (x y : Fin M → ℂ) : ℂ :=
  star x ⬝ᵥ A *ᵥ y

lemma bilinearForm_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (x y : Fin M → ℂ) :
    bilinearForm A x y = star x ⬝ᵥ A *ᵥ y := rfl

/-- Complex quadratic form $\boldsymbol{x}^H \boldsymbol{A} \boldsymbol{x}$. -/
def quadForm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) : ℂ :=
  star x ⬝ᵥ A *ᵥ x

lemma quadForm_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    quadForm A x = star x ⬝ᵥ A *ᵥ x := rfl

/-- Real part $\mathrm{Re}(\boldsymbol{x}^H \boldsymbol{A} \boldsymbol{x})$ of the quadratic form,
equal to $\boldsymbol{x}^H \boldsymbol{A} \boldsymbol{x}$ whenever $\boldsymbol{A}$ is
Hermitian. -/
def quadFormRe {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) : ℝ :=
  (quadForm A x).re

lemma quadFormRe_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    quadFormRe A x = (quadForm A x).re := rfl

@[simp]
lemma bilinearForm_self {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    bilinearForm A x x = quadForm A x := rfl

@[simp]
lemma bilinearForm_zero_matrix {M : ℕ} (x y : Fin M → ℂ) :
    bilinearForm (0 : Matrix (Fin M) (Fin M) ℂ) x y = 0 := by
  simp [bilinearForm_def]

@[simp]
lemma quadForm_zero_matrix {M : ℕ} (x : Fin M → ℂ) :
    quadForm (0 : Matrix (Fin M) (Fin M) ℂ) x = 0 := by
  simp [quadForm_def]

@[simp]
lemma quadFormRe_zero_matrix {M : ℕ} (x : Fin M → ℂ) :
    quadFormRe (0 : Matrix (Fin M) (Fin M) ℂ) x = 0 := by
  simp [quadFormRe_def]

@[simp]
lemma quadForm_zero_vec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    quadForm A 0 = 0 := by
  simp [quadForm_def]

@[simp]
lemma quadFormRe_zero_vec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    quadFormRe A 0 = 0 := by
  simp [quadFormRe_def]

@[simp]
lemma bilinearForm_add_matrix {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (x y : Fin M → ℂ) :
    bilinearForm (A + B) x y = bilinearForm A x y + bilinearForm B x y := by
  simp [bilinearForm_def, Matrix.add_mulVec, dotProduct_add]

@[simp]
lemma bilinearForm_sub_matrix {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (x y : Fin M → ℂ) :
    bilinearForm (A - B) x y = bilinearForm A x y - bilinearForm B x y := by
  simp [bilinearForm_def, Matrix.sub_mulVec, dotProduct_sub]

@[simp]
lemma bilinearForm_smul_matrix {M : ℕ} (c : ℂ) (A : Matrix (Fin M) (Fin M) ℂ) (x y : Fin M → ℂ) :
    bilinearForm (c • A) x y = c * bilinearForm A x y := by
  simp [bilinearForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma bilinearForm_sum_matrix {M : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin M) (Fin M) ℂ) (x y : Fin M → ℂ) :
    bilinearForm (∑ i ∈ s, A i) x y = ∑ i ∈ s, bilinearForm (A i) x y := by
  simp only [bilinearForm_def, Matrix.sum_mulVec, dotProduct_sum]

@[simp]
lemma quadForm_add_matrix {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    quadForm (A + B) x = quadForm A x + quadForm B x :=
  bilinearForm_add_matrix A B x x

@[simp]
lemma quadForm_sub_matrix {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    quadForm (A - B) x = quadForm A x - quadForm B x :=
  bilinearForm_sub_matrix A B x x

@[simp]
lemma quadForm_smul_matrix {M : ℕ} (c : ℂ) (A : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    quadForm (c • A) x = c * quadForm A x :=
  bilinearForm_smul_matrix c A x x

@[simp]
lemma quadFormRe_add_matrix {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    quadFormRe (A + B) x = quadFormRe A x + quadFormRe B x := by
  simp [quadFormRe_def]

@[simp]
lemma quadFormRe_sub_matrix {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    quadFormRe (A - B) x = quadFormRe A x - quadFormRe B x := by
  simp [quadFormRe_def]

@[simp]
lemma quadFormRe_realSmul_matrix {M : ℕ} (r : ℝ) (A : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    quadFormRe ((r : ℝ) • A) x = r * quadFormRe A x := by
  simp [quadFormRe_def, quadForm_def, Matrix.smul_mulVec, Complex.real_smul]

lemma quadFormRe_sum_matrix {M : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    quadFormRe (∑ i ∈ s, A i) x = ∑ i ∈ s, quadFormRe (A i) x := by
  simp [quadFormRe_def, ← bilinearForm_self, bilinearForm_sum_matrix]

/-- Rank-one sesquilinear identity: $\boldsymbol{x}^H (\boldsymbol{w}\boldsymbol{w}^H)
\boldsymbol{y} = (\boldsymbol{x}^H \boldsymbol{w})(\boldsymbol{w}^H \boldsymbol{y})$. -/
@[simp]
theorem bilinearForm_vecMulVec {M : ℕ} (w x y : Fin M → ℂ) :
    bilinearForm (Matrix.vecMulVec w (star w)) x y = (star x ⬝ᵥ w) * (star w ⬝ᵥ y) := by
  simp only [bilinearForm_def, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Rank-one quadratic identity: $\boldsymbol{x}^H (\boldsymbol{w}\boldsymbol{w}^H) \boldsymbol{x} =
\|\boldsymbol{x}^H \boldsymbol{w}\|^2$. -/
@[simp]
theorem quadForm_vecMulVec {M : ℕ} (w x : Fin M → ℂ) :
    quadForm (Matrix.vecMulVec w (star w)) x = (Complex.normSq (star x ⬝ᵥ w) : ℂ) := by
  rw [← bilinearForm_self, bilinearForm_vecMulVec]
  have hconj : star w ⬝ᵥ x = starRingEnd ℂ (star x ⬝ᵥ w) := by
    simp [dotProduct, mul_comm]
  rw [hconj, Complex.mul_conj]

/-- Real rank-one quadratic identity: $\mathrm{Re}(\boldsymbol{x}^H (\boldsymbol{w}\boldsymbol{w}^H)
\boldsymbol{x}) = \|\boldsymbol{x}^H \boldsymbol{w}\|^2 = \|\boldsymbol{w}^H \boldsymbol{x}\|^2$. -/
@[simp]
theorem quadFormRe_vecMulVec {M : ℕ} (w x : Fin M → ℂ) :
    quadFormRe (Matrix.vecMulVec w (star w)) x = Complex.normSq (star x ⬝ᵥ w) := by
  simp [quadFormRe_def]

/-- Trace of a rank-one outer product $\mathrm{tr}(\boldsymbol{w}\boldsymbol{w}^H) =
\|\boldsymbol{w}\|^2$. -/
theorem trace_vecMulVec_self {M : ℕ} (w : Fin M → ℂ) :
    (Matrix.vecMulVec w (star w)).trace = ((star w ⬝ᵥ w).re : ℂ) := by
  have h1 : (Matrix.vecMulVec w (star w)).trace = ∑ i : Fin M, (Complex.normSq (w i) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← starRingEnd_apply, Complex.mul_conj]
  have h2 : star w ⬝ᵥ w = ∑ i : Fin M, (Complex.normSq (w i) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul',
      Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [h1, h2]
  simp

/-- Cyclic trace identity $\mathrm{tr}((\boldsymbol{x}\boldsymbol{x}^H)\boldsymbol{A}) =
\boldsymbol{x}^H \boldsymbol{A} \boldsymbol{x}$. -/
theorem trace_vecMulVec_mul {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    (Matrix.vecMulVec x (star x) * A).trace = quadForm A x := by
  simp only [quadForm_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Real Frobenius trace inner product with $\boldsymbol{x}\boldsymbol{x}^H$ equals
`quadFormRe A x`. -/
theorem hermTraceInner_vecMulVec_left {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (x : Fin M → ℂ) :
    Matrix.hermTraceInner (Matrix.vecMulVec x (star x)) A = quadFormRe A x := by
  rw [Matrix.hermTraceInner_def, trace_vecMulVec_mul, quadFormRe_def]

/-- Quadratic form of a positive-semidefinite matrix is real and nonnegative. -/
theorem quadForm_posSemidef_nonneg {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (x : Fin M → ℂ) : 0 ≤ quadForm A x :=
  hA.dotProduct_mulVec_nonneg x

/-- Real part of the quadratic form of a positive-semidefinite matrix is nonnegative. -/
theorem quadFormRe_posSemidef_nonneg {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (x : Fin M → ℂ) : 0 ≤ quadFormRe A x :=
  (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1

/-- For a Hermitian matrix $\boldsymbol{A}$, $(\boldsymbol{x}^H \boldsymbol{A}
\boldsymbol{x}).\mathrm{re}$ embeds back to $\boldsymbol{x}^H \boldsymbol{A} \boldsymbol{x}$. -/
theorem ofReal_quadFormRe_of_isHermitian {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (x : Fin M → ℂ) :
    ((quadFormRe A x : ℝ) : ℂ) = quadForm A x := by
  have him : (quadForm A x).im = 0 :=
    RCLike.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm x x)
  exact Complex.ext rfl him.symm

/-- For a positive-semidefinite matrix $\boldsymbol{A} \succeq \boldsymbol{0}$, the complex modulus
$|\boldsymbol{x}^H \boldsymbol{A} \boldsymbol{x}|$ equals `quadFormRe A x`. -/
theorem norm_quadForm_of_posSemidef {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (x : Fin M → ℂ) :
    ‖quadForm A x‖ = quadFormRe A x := by
  rw [← ofReal_quadFormRe_of_isHermitian hA.isHermitian x, Complex.norm_real,
    Real.norm_of_nonneg (quadFormRe_posSemidef_nonneg hA x)]

/-- Conjugate-transpose congruence identity for quadratic forms:
$\boldsymbol{x}^H (\boldsymbol{B}^H \boldsymbol{A} \boldsymbol{B}) \boldsymbol{x} =
(\boldsymbol{B}\boldsymbol{x})^H \boldsymbol{A} (\boldsymbol{B}\boldsymbol{x})$. -/
theorem quadForm_conjTranspose_mul_mul {M N : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (B : Matrix (Fin M) (Fin N) ℂ) (x : Fin N → ℂ) :
    quadForm (Bᴴ * A * B) x = quadForm A (B *ᵥ x) := by
  simp only [quadForm_def, Matrix.mul_assoc]
  have h1 : (Bᴴ * (A * B)) *ᵥ x = Bᴴ *ᵥ ((A * B) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.mulVec_mulVec]

/-- Conjugate-transpose congruence identity for `quadFormRe`. -/
theorem quadFormRe_conjTranspose_mul_mul {M N : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (B : Matrix (Fin M) (Fin N) ℂ) (x : Fin N → ℂ) :
    quadFormRe (Bᴴ * A * B) x = quadFormRe A (B *ᵥ x) := by
  simp [quadFormRe_def, quadForm_conjTranspose_mul_mul]

/-! ### Rank-One Reconstruction & Factorization Lemmas -/

/-- Exact signal-power preservation for the rank-one beamformer
$\tilde{\boldsymbol{w}} = (\boldsymbol{h}^H \boldsymbol{W} \boldsymbol{h})^{-1/2}
\boldsymbol{W}\boldsymbol{h}$ when $\boldsymbol{W} \succeq \boldsymbol{0}$. -/
theorem quadFormRe_rankOne_projection_eq {M : ℕ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosSemidef) (h : Fin M → ℂ) :
    let w : Fin M → ℂ := (((Real.sqrt (quadFormRe W h))⁻¹ : ℝ) : ℂ) • (W *ᵥ h)
    quadFormRe (Matrix.vecMulVec w (star w)) h = quadFormRe W h := by
  intro w
  rw [quadFormRe_vecMulVec]
  have hdot : star h ⬝ᵥ w = (((Real.sqrt (quadFormRe W h))⁻¹ : ℝ) : ℂ) * quadForm W h := by
    simp [w, dotProduct_smul, quadForm_def]
  rw [hdot, Complex.normSq_mul, Complex.normSq_ofReal]
  have hof : quadForm W h = (quadFormRe W h : ℂ) :=
    (ofReal_quadFormRe_of_isHermitian hW.isHermitian h).symm
  rw [hof, Complex.normSq_ofReal]
  rcases eq_or_ne (quadFormRe W h) 0 with h0 | hne
  · simp [h0]
  · have hpos : 0 < quadFormRe W h := lt_of_le_of_ne (quadFormRe_posSemidef_nonneg hW h) hne.symm
    calc ((Real.sqrt (quadFormRe W h))⁻¹ * (Real.sqrt (quadFormRe W h))⁻¹) *
          (quadFormRe W h * quadFormRe W h)
        = (Real.sqrt (quadFormRe W h) * Real.sqrt (quadFormRe W h))⁻¹ *
            (quadFormRe W h * quadFormRe W h) := by ring
      _ = (quadFormRe W h)⁻¹ * (quadFormRe W h * quadFormRe W h) := by
            rw [Real.mul_self_sqrt hpos.le]
      _ = quadFormRe W h := by field_simp [hne]

/-- For any positive-semidefinite matrix $\boldsymbol{W} \succeq \boldsymbol{0}$ and any channel
vector $\boldsymbol{h} \in \mathbb{C}^M$, setting
$\tilde{\boldsymbol{w}} = (\boldsymbol{h}^H \boldsymbol{W} \boldsymbol{h})^{-1/2}
\boldsymbol{W}\boldsymbol{h}$ satisfies
$\boldsymbol{W} - \tilde{\boldsymbol{w}}\tilde{\boldsymbol{w}}^H \succeq \boldsymbol{0}$. -/
theorem posSemidef_sub_rankOne_of_posSemidef {M : ℕ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosSemidef) (h : Fin M → ℂ) :
    let w : Fin M → ℂ := (((Real.sqrt (quadFormRe W h))⁻¹ : ℝ) : ℂ) • (W *ᵥ h)
    (W - Matrix.vecMulVec w (star w)).PosSemidef := by
  intro w
  have hHerm : (W - Matrix.vecMulVec w (star w)).IsHermitian := by
    refine hW.isHermitian.sub ?_
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun y ↦ ?_
  rw [← Complex.re_nonneg_iff_nonneg (hHerm.star_dotProduct_mulVec_comm y y)]
  change 0 ≤ quadFormRe (W - Matrix.vecMulVec w (star w)) y
  rw [quadFormRe_sub_matrix, sub_nonneg, quadFormRe_vecMulVec]
  let U : Matrix (Fin M) (Fin 2) ℂ := Matrix.of fun m i ↦ ![y, h] i m
  have hB : (Uᴴ * W * U).PosSemidef := hW.conjTranspose_mul_mul_same U
  have hcs := hB.normSq_le 0 1
  have h00 : (Uᴴ * W * U) 0 0 = quadForm W y := by
    have hu0 : U *ᵥ Pi.single 0 (1 : ℂ) = y := by
      ext m
      simp [U, Matrix.mulVec, dotProduct]
    have hq := quadForm_conjTranspose_mul_mul W U (Pi.single 0 (1 : ℂ))
    rw [hu0] at hq
    simpa [quadForm_def, dotProduct, Matrix.mulVec] using hq
  have h11 : (Uᴴ * W * U) 1 1 = quadForm W h := by
    have hu1 : U *ᵥ Pi.single 1 (1 : ℂ) = h := by
      ext m
      simp [U, Matrix.mulVec, dotProduct]
    have hq := quadForm_conjTranspose_mul_mul W U (Pi.single 1 (1 : ℂ))
    rw [hu1] at hq
    simpa [quadForm_def, dotProduct, Matrix.mulVec] using hq
  have h01 : (Uᴴ * W * U) 0 1 = star y ⬝ᵥ W *ᵥ h := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Matrix.mulVec, Pi.star_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hcs' : Complex.normSq (star y ⬝ᵥ W *ᵥ h) ≤ quadFormRe W y * quadFormRe W h := by
    simpa [h00, h11, h01, quadFormRe_def] using hcs
  have hdot :
      star y ⬝ᵥ w = (((Real.sqrt (quadFormRe W h))⁻¹ : ℝ) : ℂ) * (star y ⬝ᵥ W *ᵥ h) := by
    simp [w, dotProduct_smul]
  rw [hdot, Complex.normSq_mul, Complex.normSq_ofReal]
  rcases eq_or_ne (quadFormRe W h) 0 with h0 | hne
  · simp [h0, quadFormRe_posSemidef_nonneg hW y]
  · have hpos : 0 < quadFormRe W h := lt_of_le_of_ne (quadFormRe_posSemidef_nonneg hW h) hne.symm
    have hsq : ((Real.sqrt (quadFormRe W h))⁻¹ : ℝ) * (Real.sqrt (quadFormRe W h))⁻¹ =
        (quadFormRe W h)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le]
    rw [hsq]
    calc (quadFormRe W h)⁻¹ * Complex.normSq (star y ⬝ᵥ W *ᵥ h)
        ≤ (quadFormRe W h)⁻¹ * (quadFormRe W y * quadFormRe W h) :=
          mul_le_mul_of_nonneg_left hcs' (inv_nonneg.mpr hpos.le)
      _ = quadFormRe W y := by field_simp [hne]

/-- Monotonicity of quadratic forms under rank-one projection:
$(\boldsymbol{y}^H \tilde{\boldsymbol{w}}\tilde{\boldsymbol{w}}^H \boldsymbol{y}).\mathrm{re} \le
(\boldsymbol{y}^H \boldsymbol{W} \boldsymbol{y}).\mathrm{re}$ for all
$\boldsymbol{y} \in \mathbb{C}^M$. -/
theorem quadFormRe_rankOne_projection_le {M : ℕ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosSemidef) (h y : Fin M → ℂ) :
    let w : Fin M → ℂ := (((Real.sqrt (quadFormRe W h))⁻¹ : ℝ) : ℂ) • (W *ᵥ h)
    quadFormRe (Matrix.vecMulVec w (star w)) y ≤ quadFormRe W y := by
  intro w
  have hsub := quadFormRe_posSemidef_nonneg (posSemidef_sub_rankOne_of_posSemidef hW h) y
  rw [quadFormRe_sub_matrix, sub_nonneg] at hsub
  exact hsub

/-- Every positive-semidefinite matrix $\boldsymbol{W} \succeq \boldsymbol{0}$ of rank at most `1`
factors as an outer product $\boldsymbol{W} = \boldsymbol{w}\boldsymbol{w}^H$. -/
theorem exists_vecMulVec_of_posSemidef_rank_le_one {M : ℕ}
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosSemidef) (hrank : W.rank ≤ 1) :
    ∃ w : Fin M → ℂ, W = Matrix.vecMulVec w (star w) := by
  have hrank' : W.rank ≤ Fintype.card (Fin 1) := by simpa using hrank
  obtain ⟨A, rfl⟩ := hW.exists_eq_conjTranspose_mul_self_of_rank_le hrank'
  refine ⟨star (A 0), ?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]

/-- Rank-one outer-product matrices have rank at most `1`. -/
theorem rank_vecMulVec_le_one {M : ℕ} (w : Fin M → ℂ) :
    (Matrix.vecMulVec w (star w)).rank ≤ 1 := by
  have h : (Matrix.vecMulVec w (star w)).PosSemidef ∧
      (Matrix.vecMulVec w (star w)).rank ≤ Fintype.card (Fin 1) := by
    rw [Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self]
    refine ⟨Matrix.of (fun _ : Fin 1 ↦ star w), ?_⟩
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]
  simpa using h.2

/-- Maximal-eigenvalue decomposition for a positive-semidefinite matrix of rank at most `1`:
$\boldsymbol{W} = \lambda \boldsymbol{v}\boldsymbol{v}^H$ with $\lambda \ge 0$,
$\|\boldsymbol{v}\| = 1$, every real eigenvalue $\mu$ of $\boldsymbol{W}$ satisfying
$\mu \le \lambda$, and $\lambda > 0$, $\boldsymbol{W}\boldsymbol{v} = \lambda \boldsymbol{v}$
whenever $\boldsymbol{W} \ne \boldsymbol{0}$. -/
theorem exists_eigen_vecMulVec_of_posSemidef_rank_le_one {M : ℕ} (hM : 0 < M)
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosSemidef) (hrank : W.rank ≤ 1) :
    ∃ (lam : ℝ) (v : Fin M → ℂ),
      0 ≤ lam ∧ (star v ⬝ᵥ v).re = 1 ∧
      W = (lam : ℂ) • Matrix.vecMulVec v (star v) ∧
      (∀ (μ : ℝ) (u : Fin M → ℂ), u ≠ 0 → W *ᵥ u = (μ : ℂ) • u → μ ≤ lam) ∧
      (W ≠ 0 → 0 < lam ∧ W *ᵥ v = (lam : ℂ) • v) := by
  obtain ⟨w, rfl⟩ := exists_vecMulVec_of_posSemidef_rank_le_one hW hrank
  by_cases hw : w = 0
  · subst hw
    refine ⟨0, Pi.single ⟨0, hM⟩ (1 : ℂ), le_rfl, ?_, ?_, ?_, fun hne ↦ False.elim (hne ?_)⟩
    · simp [dotProduct, Pi.single_apply]
    · ext i j; simp
    · intro μ u hu hμ
      have h0 : (μ : ℂ) • u = 0 := by simpa using hμ.symm
      rcases smul_eq_zero.mp h0 with hμ0 | hu0
      · exact (Complex.ofReal_eq_zero.mp hμ0).le
      · exact False.elim (hu hu0)
    · ext i j; simp
  · set lam : ℝ := (star w ⬝ᵥ w).re
    have hnormSq : star w ⬝ᵥ w = ∑ i : Fin M, (Complex.normSq (w i) : ℂ) := by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self]
    have hlam_nonneg : 0 ≤ lam := by
      simp only [lam, hnormSq, Complex.re_sum, Complex.ofReal_re]
      exact Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
    have hlam_ne : lam ≠ 0 := by
      intro h0
      apply hw
      ext i
      have hsum : ∑ j : Fin M, Complex.normSq (w j) = 0 := by
        simpa [lam, hnormSq] using h0
      have hi : Complex.normSq (w i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg (w j)).mp
          hsum i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp hi
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg hlam_ne.symm
    have hdot_w : star w ⬝ᵥ w = (lam : ℂ) := by
      rw [hnormSq]
      simp [lam, hnormSq]
    set v : Fin M → ℂ := (Real.sqrt lam)⁻¹ • w
    have hv_norm : star v ⬝ᵥ v = 1 := by
      simp only [v, star_smul, star_trivial, dotProduct_smul, smul_dotProduct,
        Complex.real_smul, hdot_w]
      norm_cast
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hlam_pos.le, inv_mul_cancel₀ hlam_ne]
    have hW_eq : Matrix.vecMulVec w (star w) = (lam : ℂ) • Matrix.vecMulVec v (star v) := by
      ext i j
      simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, v, Pi.smul_apply,
        Pi.star_apply, star_smul, star_trivial, Complex.real_smul]
      have hmul : (lam : ℂ) * ((Real.sqrt lam)⁻¹ : ℂ) * ((Real.sqrt lam)⁻¹ : ℂ) = 1 := by
        norm_cast
        rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hlam_pos.le, mul_inv_cancel₀ hlam_ne]
      push_cast
      calc w i * star (w j)
          = ((lam : ℂ) * ((Real.sqrt lam)⁻¹ : ℂ) * ((Real.sqrt lam)⁻¹ : ℂ)) *
              (w i * star (w j)) := by rw [hmul, one_mul]
        _ = (lam : ℂ) * (((Real.sqrt lam)⁻¹ : ℂ) * w i *
              (((Real.sqrt lam)⁻¹ : ℂ) * star (w j))) := by ring
    have hmul_vec : ∀ u : Fin M → ℂ,
        Matrix.vecMulVec v (star v) *ᵥ u = (star v ⬝ᵥ u) • v := fun u ↦ by
      ext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hmax : ∀ (μ : ℝ) (u : Fin M → ℂ), u ≠ 0 →
        Matrix.vecMulVec w (star w) *ᵥ u = (μ : ℂ) • u → μ ≤ lam := by
      intro μ u hu hμ
      rw [hW_eq, Matrix.smul_mulVec, hmul_vec, smul_smul] at hμ
      by_cases hvu : star v ⬝ᵥ u = 0
      · simp only [hvu, mul_zero, zero_smul] at hμ
        rcases smul_eq_zero.mp hμ.symm with hμ0 | hu0
        · exact (Complex.ofReal_eq_zero.mp hμ0).le.trans hlam_nonneg
        · exact False.elim (hu hu0)
      · have hd := congrArg (star v ⬝ᵥ ·) hμ
        simp only [dotProduct_smul, hv_norm, smul_eq_mul, mul_one] at hd
        have heq_c : (lam : ℂ) = (μ : ℂ) := mul_right_cancel₀ hvu hd
        exact (Complex.ofReal_inj.mp heq_c).ge
    refine ⟨lam, v, hlam_nonneg, by simp [hv_norm], hW_eq, hmax, fun _ ↦ ⟨hlam_pos, ?_⟩⟩
    rw [hW_eq, Matrix.smul_mulVec, hmul_vec, hv_norm, one_smul]

end Papers.arxiv_2208_03970
