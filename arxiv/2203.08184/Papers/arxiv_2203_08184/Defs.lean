module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Ibrahim
   Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, Bruno Clerckx, Lajos Hanzo, "Reconfigurable
   Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices", arXiv:2203.08184 (v1),
   https://arxiv.org/abs/2203.08184. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# System Model, RIS Architectures, and Complexity (`arXiv:2203.08184v1`)

This module formalizes the wireless channel model, conventional diagonal and proposed non-diagonal
reconfigurable intelligent surface (RIS) phase shift matrix architectures, and hardware/control
complexity formulas of Qingchao Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman Shojaeifard,
Alain A. M. Mourad, Bruno Clerckx, and Lajos Hanzo, *Reconfigurable Intelligent Surfaces
Relying on Non-Diagonal Phase Shift Matrices* (`arXiv:2203.08184v1`).

## Main declarations

* `Papers.arxiv_2203_08184.pathLoss`: distance-dependent path loss $\varrho = C_0 d^{-\alpha}$.
* `Papers.arxiv_2203_08184.bsULADepartureRow`, `Papers.arxiv_2203_08184.risURPAArrival`,
  `Papers.arxiv_2203_08184.risURPAArrivalFlat`, `Papers.arxiv_2203_08184.risURPADepartureRow`,
  `Papers.arxiv_2203_08184.bsRisLoSMatrix`: base-station uniform linear array (ULA) and RIS
  uniform rectangular planar array (URPA) line-of-sight steering responses and outer-product
  matrix.
* `Papers.arxiv_2203_08184.ricianChannelCombine`,
  `Papers.arxiv_2203_08184.bsRisNLoSMeasure`, `Papers.arxiv_2203_08184.risUserNLoSMeasure`,
  `Papers.arxiv_2203_08184.sisoRicianChannelMeasure`,
  `Papers.arxiv_2203_08184.bsRisNLoSMeasure_eq_map_conjTranspose_complexGaussianMatrix`: Rician
  channel combination and circularly symmetric complex Gaussian non-line-of-sight and Rician
  channel laws.
* `Papers.arxiv_2203_08184.powerDiagMatrix`, `Papers.arxiv_2203_08184.sqrtPowerDiagMatrix`,
  `Papers.arxiv_2203_08184.receivedSignal`, `Papers.arxiv_2203_08184.IsUnitTBFColumns`,
  `Papers.arxiv_2203_08184.IsSimplexPowerAlloc`: multi-user MIMO downlink signal model and
  transmit power normalization predicates.
* `Papers.arxiv_2203_08184.diagPhaseMatrix`, `Papers.arxiv_2203_08184.nonDiagPhaseMatrix`,
  `Papers.arxiv_2203_08184.sortLeftPermMatrix`, `Papers.arxiv_2203_08184.sortRightPermMatrix`,
  `Papers.arxiv_2203_08184.fig2a2Perm`, `Papers.arxiv_2203_08184.fig2b2Perm`: conventional
  diagonal and proposed permutation-routed non-diagonal RIS phase shift matrices, unitarity,
  single-nonzero-per-row/column sparsity, sorting factorization, and $4$- and $6$-element
  examples.
* `Papers.arxiv_2203_08184.conventionalImpedances`,
  `Papers.arxiv_2203_08184.proposedImpedances`,
  `Papers.arxiv_2203_08184.fullyConnectedImpedances`,
  `Papers.arxiv_2203_08184.groupConnectedImpedances`,
  `Papers.arxiv_2203_08184.conventionalControlLoad`,
  `Papers.arxiv_2203_08184.proposedControlLoad`,
  `Papers.arxiv_2203_08184.fullyConnectedControlLoad`,
  `Papers.arxiv_2203_08184.groupConnectedControlLoad`: configurable-impedance counts and BS-RIS
  control-link loads across RIS architectures with strict dominance comparisons.

## Source correspondence

* Section II-A (`Section_System_Model`, `TAMS.tex:161–233`):
  * Path loss and LoS array steering (`Rician_model_2`, `Rician_model_3`, `Rician_model_4`,
    `Rician_model_7`, `Rician_model_8`) → `pathLoss`, `bsULADepartureRow`, `risURPAArrival`,
    `risURPAArrivalFlat`, `risURPADepartureRow`, `bsRisLoSMatrix`.
  * Rician and Rayleigh/NLoS channel laws (`Rician_model_1`, `Rician_model_5`, `Rician_model_6`,
    `Rician_model_9`, `channel_gain_1`, `channel_gain_2`) → `ricianChannelCombine`,
    `bsRisNLoSMeasure`, `risUserNLoSMeasure`, `sisoRicianChannelMeasure`,
    `bsRisNLoSMeasure_eq_map_conjTranspose_complexGaussianMatrix`,
    `map_ricianChannelCombine_risUserNLoSMeasure`.
  * Multi-user MIMO signal model (`channel_model_7`) → `powerDiagMatrix`, `sqrtPowerDiagMatrix`,
    `receivedSignal`, `IsUnitTBFColumns`, `IsSimplexPowerAlloc`.
* Section II-B and Section III-A (`TAMS.tex:250–324, 386–434`):
  * Conventional diagonal RIS (`channel_model_3`, `channel_model_4`, `channel_model_4_1`) →
    `diagPhaseMatrix`, `dotProduct_diagPhaseMatrix_mulVec`,
    `dotProduct_diagPhaseMatrix_mulVec_polar`.
  * Proposed non-diagonal RIS (`channel_model_5`, `channel_model_6`, `channel_model_6_1`,
    `beamforming_design_10`, `permutation_matrix_J`, `Theta_example`) → `nonDiagPhaseMatrix`,
    `nonDiagPhaseMatrix_mem_unitaryGroup`, `existsUnique_col_nonDiagPhaseMatrix_ne_zero`,
    `existsUnique_row_nonDiagPhaseMatrix_ne_zero`, `card_support_nonDiagPhaseMatrix`,
    `sortLeftPermMatrix`, `sortRightPermMatrix`,
    `sortRightPermMatrix_mul_diagPhaseMatrix_mul_sortLeftPermMatrix`, `fig2a2Perm`, `fig2b2Perm`.
* Section IV-E Complexity Analysis (`TAMS.tex:850–856`) → `conventionalImpedances`,
  `proposedImpedances`, `fullyConnectedImpedances`, `groupConnectedImpedances`,
  `conventionalControlLoad`, `proposedControlLoad`, `fullyConnectedControlLoad`,
  `groupConnectedControlLoad`, and strict comparison theorems.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_08184

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder Matrix

/-! ### Section II-A: Path Loss and Array Steering Vectors -/

/-- Distance-dependent far-field path loss $\varrho = C_0 d^{-\alpha}$, where $C_0$ is the path
loss at the unit reference distance, $d$ is the link distance, and $\alpha$ is the path loss
exponent. -/
noncomputable def pathLoss (C₀ d α : ℝ) : ℝ :=
  C₀ * d ^ (-α)

theorem pathLoss_def (C₀ d α : ℝ) : pathLoss C₀ d α = C₀ * d ^ (-α) := by rfl

@[simp]
theorem pathLoss_one (C₀ α : ℝ) : pathLoss C₀ 1 α = C₀ := by
  simp [pathLoss]

/-- Distance-dependent path loss is strictly positive for positive reference gain $C_0 > 0$ and
positive link distance $d > 0$. -/
theorem pathLoss_pos {C₀ d : ℝ} (hC₀ : 0 < C₀) (hd : 0 < d) (α : ℝ) :
    0 < pathLoss C₀ d α :=
  mul_pos hC₀ (Real.rpow_pos_of_pos hd (-α))

/-- Distance-dependent path loss is nonnegative when $C_0 \ge 0$ and $d \ge 0$. -/
theorem pathLoss_nonneg {C₀ d : ℝ} (hC₀ : 0 ≤ C₀) (hd : 0 ≤ d) (α : ℝ) :
    0 ≤ pathLoss C₀ d α :=
  mul_nonneg hC₀ (Real.rpow_nonneg hd (-α))

/-- For positive reference gain $C_0 > 0$ and positive path-loss exponent $\alpha > 0$, `pathLoss`
is strictly decreasing in distance on $(0, \infty)$. -/
theorem strictAntiOn_pathLoss {C₀ α : ℝ} (hC₀ : 0 < C₀) (hα : 0 < α) :
    StrictAntiOn (fun d ↦ pathLoss C₀ d α) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hd
  dsimp only [pathLoss]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hd₁ hd (neg_lt_zero.mpr hα)) hC₀

/-- Pointwise strict monotonicity of `pathLoss` in distance: $0 < d_1 < d_2$ implies
$\mathrm{pathLoss}(C_0, d_2, \alpha) < \mathrm{pathLoss}(C_0, d_1, \alpha)$ when
$C_0, \alpha > 0$. -/
theorem pathLoss_lt_pathLoss {C₀ d₁ d₂ α : ℝ} (hC₀ : 0 < C₀) (hα : 0 < α)
    (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    pathLoss C₀ d₂ α < pathLoss C₀ d₁ α :=
  strictAntiOn_pathLoss hC₀ hα hd₁ (lt_trans hd₁ hd) hd

private lemma norm_exp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-x)

private lemma norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

/-- Base-station ULA departure row response
${\mathbf{f}_{\mathrm{BS}}^{\mathrm{D}}}^{\mathrm{H}}(\psi^{\mathrm{D}})$ for an $M$-antenna
array with antenna spacing $\delta_a$, carrier wavelength $\mathrm{lam}$, and angle of departure
$\psi^{\mathrm{D}}$. -/
noncomputable def bsULADepartureRow (M : ℕ) (δ_a lam ψD : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (-Complex.I * ((2 * Real.pi * (δ_a / lam) * (m : ℝ) * Real.sin ψD : ℝ) : ℂ))

theorem bsULADepartureRow_def (M : ℕ) (δ_a lam ψD : ℝ) :
    bsULADepartureRow M δ_a lam ψD =
      fun m : Fin M ↦ Complex.exp
        (-Complex.I * ((2 * Real.pi * (δ_a / lam) * (m : ℝ) * Real.sin ψD : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem bsULADepartureRow_apply (M : ℕ) (δ_a lam ψD : ℝ) (m : Fin M) :
    bsULADepartureRow M δ_a lam ψD m =
      Complex.exp
        (-Complex.I * ((2 * Real.pi * (δ_a / lam) * (m : ℝ) * Real.sin ψD : ℝ) : ℂ)) := by
  rfl

theorem norm_bsULADepartureRow_apply (M : ℕ) (δ_a lam ψD : ℝ) (m : Fin M) :
    ‖bsULADepartureRow M δ_a lam ψD m‖ = 1 :=
  norm_exp_neg_I_mul_ofReal _

theorem bsULADepartureRow_zero (M : ℕ) [NeZero M] (δ_a lam ψD : ℝ) :
    bsULADepartureRow M δ_a lam ψD 0 = 1 := by
  simp [bsULADepartureRow]

/-- Two-dimensional arrival steering response
$\mathbf{f}_{\mathrm{RIS}}^{\mathrm{A}}(\phi^{\mathrm{A}}, \varphi^{\mathrm{A}})$ of an
$N_x \times N_y$ uniform rectangular planar array (URPA) at the RIS with element spacing
$\delta_0$, wavelength $\mathrm{lam}$, elevation AoA $\phi^{\mathrm{A}}$, and azimuth AoA
$\varphi^{\mathrm{A}}$. -/
noncomputable def risURPAArrival (Nx Ny : ℕ) (δ₀ lam φA φAz : ℝ) : Fin Nx × Fin Ny → ℂ :=
  fun p ↦ Complex.exp (-Complex.I *
    ((2 * Real.pi * (δ₀ / lam) *
      ((p.1 : ℝ) * Real.sin φA * Real.cos φAz + (p.2 : ℝ) * Real.cos φA) : ℝ) : ℂ))

theorem risURPAArrival_def (Nx Ny : ℕ) (δ₀ lam φA φAz : ℝ) :
    risURPAArrival Nx Ny δ₀ lam φA φAz =
      fun p ↦ Complex.exp (-Complex.I *
        ((2 * Real.pi * (δ₀ / lam) *
          ((p.1 : ℝ) * Real.sin φA * Real.cos φAz + (p.2 : ℝ) * Real.cos φA) : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem risURPAArrival_apply (Nx Ny : ℕ) (δ₀ lam φA φAz : ℝ) (p : Fin Nx × Fin Ny) :
    risURPAArrival Nx Ny δ₀ lam φA φAz p =
      Complex.exp (-Complex.I *
        ((2 * Real.pi * (δ₀ / lam) *
          ((p.1 : ℝ) * Real.sin φA * Real.cos φAz + (p.2 : ℝ) * Real.cos φA) : ℝ) : ℂ)) := by
  rfl

theorem norm_risURPAArrival_apply (Nx Ny : ℕ) (δ₀ lam φA φAz : ℝ) (p : Fin Nx × Fin Ny) :
    ‖risURPAArrival Nx Ny δ₀ lam φA φAz p‖ = 1 :=
  norm_exp_neg_I_mul_ofReal _

theorem risURPAArrival_zero (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (δ₀ lam φA φAz : ℝ) :
    risURPAArrival Nx Ny δ₀ lam φA φAz (0, 0) = 1 := by
  simp [risURPAArrival]

/-- Flattened $N = N_x N_y$ arrival steering vector of the RIS URPA indexed by `Fin (Nx * Ny)` via
`finProdFinEquiv.symm`. -/
noncomputable def risURPAArrivalFlat (Nx Ny : ℕ) (δ₀ lam φA φAz : ℝ) : Fin (Nx * Ny) → ℂ :=
  fun i ↦ risURPAArrival Nx Ny δ₀ lam φA φAz (finProdFinEquiv.symm i)

theorem risURPAArrivalFlat_def (Nx Ny : ℕ) (δ₀ lam φA φAz : ℝ) :
    risURPAArrivalFlat Nx Ny δ₀ lam φA φAz =
      fun i ↦ risURPAArrival Nx Ny δ₀ lam φA φAz (finProdFinEquiv.symm i) := by
  rfl

@[simp]
theorem risURPAArrivalFlat_apply (Nx Ny : ℕ) (δ₀ lam φA φAz : ℝ) (i : Fin (Nx * Ny)) :
    risURPAArrivalFlat Nx Ny δ₀ lam φA φAz i =
      risURPAArrival Nx Ny δ₀ lam φA φAz (finProdFinEquiv.symm i) := by
  rfl

theorem norm_risURPAArrivalFlat_apply (Nx Ny : ℕ) (δ₀ lam φA φAz : ℝ) (i : Fin (Nx * Ny)) :
    ‖risURPAArrivalFlat Nx Ny δ₀ lam φA φAz i‖ = 1 := by
  rw [risURPAArrivalFlat_apply, norm_risURPAArrival_apply]

/-- Departure LoS channel row $\overline{\mathbf{h}}_k^{\mathrm{H}} =
{\mathbf{f}_{\mathrm{RIS}}^{\mathrm{D},k}}^{\mathrm{H}}
(\phi^{\mathrm{D},k}, \varphi^{\mathrm{D},k})$ from the $N_x \times N_y$ RIS URPA to a user with
path loss $\varrho_r$, element spacing $\delta_0$, wavelength $\mathrm{lam}$, and
elevation/azimuth AoDs $(\phi^{\mathrm{D}}, \varphi^{\mathrm{D}})$. -/
noncomputable def risURPADepartureRow (Nx Ny : ℕ) (ϱ_r δ₀ lam φD φDz : ℝ) : Fin (Nx * Ny) → ℂ :=
  fun i ↦ (Real.sqrt ϱ_r : ℂ) * risURPAArrivalFlat Nx Ny δ₀ lam φD φDz i

theorem risURPADepartureRow_def (Nx Ny : ℕ) (ϱ_r δ₀ lam φD φDz : ℝ) :
    risURPADepartureRow Nx Ny ϱ_r δ₀ lam φD φDz =
      fun i ↦ (Real.sqrt ϱ_r : ℂ) * risURPAArrivalFlat Nx Ny δ₀ lam φD φDz i := by
  rfl

@[simp]
theorem risURPADepartureRow_apply (Nx Ny : ℕ) (ϱ_r δ₀ lam φD φDz : ℝ) (i : Fin (Nx * Ny)) :
    risURPADepartureRow Nx Ny ϱ_r δ₀ lam φD φDz i =
      (Real.sqrt ϱ_r : ℂ) * risURPAArrivalFlat Nx Ny δ₀ lam φD φDz i := by
  rfl

/-- Every entry of `risURPADepartureRow` has modulus $\sqrt{\varrho_r}$. -/
theorem norm_risURPADepartureRow_apply (Nx Ny : ℕ) (ϱ_r δ₀ lam φD φDz : ℝ) (i : Fin (Nx * Ny)) :
    ‖risURPADepartureRow Nx Ny ϱ_r δ₀ lam φD φDz i‖ = Real.sqrt ϱ_r := by
  rw [risURPADepartureRow_apply, norm_mul, norm_risURPAArrivalFlat_apply, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ϱ_r)]

/-- Every entry of `risURPADepartureRow` has squared modulus $\varrho_r$ when
$\varrho_r \ge 0$. -/
theorem norm_sq_risURPADepartureRow_apply (Nx Ny : ℕ) {ϱ_r : ℝ} (hϱ : 0 ≤ ϱ_r)
    (δ₀ lam φD φDz : ℝ) (i : Fin (Nx * Ny)) :
    ‖risURPADepartureRow Nx Ny ϱ_r δ₀ lam φD φDz i‖ ^ 2 = ϱ_r := by
  rw [norm_risURPADepartureRow_apply, Real.sq_sqrt hϱ]

/-- Line-of-sight BS-RIS channel matrix
$\overline{\mathbf{G}} = \sqrt{\varrho_t}\,
\mathbf{f}_{\mathrm{RIS}}^{\mathrm{A}}(\phi^{\mathrm{A}}, \varphi^{\mathrm{A}})
{\mathbf{f}_{\mathrm{BS}}^{\mathrm{D}}}^{\mathrm{H}}(\psi^{\mathrm{D}})$ in
$\mathbb{C}^{(N_x N_y) \times M}$. -/
noncomputable def bsRisLoSMatrix (Nx Ny M : ℕ) (ϱ_t δ_a δ₀ lam ψD φA φAz : ℝ) :
    Matrix (Fin (Nx * Ny)) (Fin M) ℂ :=
  (Real.sqrt ϱ_t : ℂ) •
    Matrix.vecMulVec (risURPAArrivalFlat Nx Ny δ₀ lam φA φAz) (bsULADepartureRow M δ_a lam ψD)

theorem bsRisLoSMatrix_def (Nx Ny M : ℕ) (ϱ_t δ_a δ₀ lam ψD φA φAz : ℝ) :
    bsRisLoSMatrix Nx Ny M ϱ_t δ_a δ₀ lam ψD φA φAz =
      (Real.sqrt ϱ_t : ℂ) • Matrix.vecMulVec
        (risURPAArrivalFlat Nx Ny δ₀ lam φA φAz) (bsULADepartureRow M δ_a lam ψD) := by
  rfl

@[simp]
theorem bsRisLoSMatrix_apply (Nx Ny M : ℕ) (ϱ_t δ_a δ₀ lam ψD φA φAz : ℝ)
    (i : Fin (Nx * Ny)) (m : Fin M) :
    bsRisLoSMatrix Nx Ny M ϱ_t δ_a δ₀ lam ψD φA φAz i m =
      (Real.sqrt ϱ_t : ℂ) *
        (risURPAArrivalFlat Nx Ny δ₀ lam φA φAz i * bsULADepartureRow M δ_a lam ψD m) := by
  simp [bsRisLoSMatrix, Matrix.vecMulVec_apply]

/-- Every entry of the BS-RIS LoS matrix has modulus $\sqrt{\varrho_t}$. -/
theorem norm_bsRisLoSMatrix_apply (Nx Ny M : ℕ)
    (ϱ_t δ_a δ₀ lam ψD φA φAz : ℝ) (i : Fin (Nx * Ny)) (m : Fin M) :
    ‖bsRisLoSMatrix Nx Ny M ϱ_t δ_a δ₀ lam ψD φA φAz i m‖ = Real.sqrt ϱ_t := by
  rw [bsRisLoSMatrix_apply, norm_mul, norm_mul, norm_risURPAArrivalFlat_apply,
    norm_bsULADepartureRow_apply, mul_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg ϱ_t)]

/-- Every entry of the BS-RIS LoS matrix has squared modulus $\varrho_t$ when
$\varrho_t \ge 0$. -/
theorem norm_sq_bsRisLoSMatrix_apply (Nx Ny M : ℕ) {ϱ_t : ℝ} (hϱ : 0 ≤ ϱ_t)
    (δ_a δ₀ lam ψD φA φAz : ℝ) (i : Fin (Nx * Ny)) (m : Fin M) :
    ‖bsRisLoSMatrix Nx Ny M ϱ_t δ_a δ₀ lam ψD φA φAz i m‖ ^ 2 = ϱ_t := by
  rw [norm_bsRisLoSMatrix_apply, Real.sq_sqrt hϱ]

/-- The BS-RIS LoS channel matrix is an outer product and therefore has matrix rank at most
$1$. -/
theorem rank_bsRisLoSMatrix_le_one (Nx Ny M : ℕ) (ϱ_t δ_a δ₀ lam ψD φA φAz : ℝ) :
    (bsRisLoSMatrix Nx Ny M ϱ_t δ_a δ₀ lam ψD φA φAz).rank ≤ 1 := by
  have hEq :
      bsRisLoSMatrix Nx Ny M ϱ_t δ_a δ₀ lam ψD φA φAz =
        Matrix.vecMulVec
          ((Real.sqrt ϱ_t : ℂ) • risURPAArrivalFlat Nx Ny δ₀ lam φA φAz)
          (bsULADepartureRow M δ_a lam ψD) := by
    ext i m
    simp [bsRisLoSMatrix, Matrix.vecMulVec_apply, mul_assoc]
  rw [hEq]
  exact Matrix.rank_vecMulVec_le _ _

/-! ### Section II-A: Rician Channel Combination and Gaussian Channel Laws -/

/-- Rician small-scale fading combination
$\sqrt{\frac{\kappa}{1 + \kappa}}\,\overline{c} + \sqrt{\frac{1}{1 + \kappa}}\,\widetilde{c}$
combining a deterministic LoS component `los` and random NLoS component `nlos` at Rician factor
$\kappa$. Polymorphic over any real-scaled additive carrier (matrices, vectors, or scalars). -/
noncomputable def ricianChannelCombine {α : Type*} [SMul ℝ α] [Add α]
    (κ : ℝ) (los nlos : α) : α :=
  Real.sqrt (κ / (1 + κ)) • los + Real.sqrt (1 / (1 + κ)) • nlos

theorem ricianChannelCombine_def {α : Type*} [SMul ℝ α] [Add α] (κ : ℝ) (los nlos : α) :
    ricianChannelCombine κ los nlos =
      Real.sqrt (κ / (1 + κ)) • los + Real.sqrt (1 / (1 + κ)) • nlos := by
  rfl

@[simp]
theorem ricianChannelCombine_pi_apply {ι α : Type*} [SMul ℝ α] [Add α]
    (κ : ℝ) (los nlos : ι → α) (i : ι) :
    ricianChannelCombine κ los nlos i = ricianChannelCombine κ (los i) (nlos i) := by
  rfl

@[simp]
theorem ricianChannelCombine_zero {α : Type*} [AddCommMonoid α] [Module ℝ α] (los nlos : α) :
    ricianChannelCombine 0 los nlos = nlos := by
  simp [ricianChannelCombine]

/-- For $\kappa \ge 0$, the squared LoS and NLoS Rician weights sum to $1$:
$\left(\sqrt{\frac{\kappa}{1+\kappa}}\right)^2 + \left(\sqrt{\frac{1}{1+\kappa}}\right)^2 = 1$. -/
theorem ricianChannelCombine_coeff_sq_sum {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.sqrt (κ / (1 + κ)) ^ 2 + Real.sqrt (1 / (1 + κ)) ^ 2 = 1 := by
  have h1 : 0 < 1 + κ := by linarith
  rw [Real.sq_sqrt (div_nonneg hκ h1.le), Real.sq_sqrt (div_nonneg zero_le_one h1.le), ← add_div,
    add_comm κ 1, div_self h1.ne']

/-- Probability distribution of the $N \times M$ BS-RIS NLoS channel matrix
$\widetilde{\mathbf{G}} = [\widetilde{\mathbf{g}}_1, \dots, \widetilde{\mathbf{g}}_M]$ whose
columns are independent and identically distributed as
$\mathcal{CN}(\mathbf{0}, \varrho_t \mathbf{I}_N)$. -/
noncomputable def bsRisNLoSMeasure (N M : ℕ) (ϱ_t : ℝ) : Measure (Matrix (Fin N) (Fin M) ℂ) :=
  (Measure.pi fun _ : Fin M ↦
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱ_t : ℂ) • 1)).map
    (fun cols : Fin M → Fin N → ℂ ↦ Matrix.of fun i m ↦ cols m i)

theorem bsRisNLoSMeasure_def (N M : ℕ) (ϱ_t : ℝ) :
    bsRisNLoSMeasure N M ϱ_t =
      (Measure.pi fun _ : Fin M ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱ_t : ℂ) • 1)).map
        (fun cols : Fin M → Fin N → ℂ ↦ Matrix.of fun i m ↦ cols m i) := by
  rfl

/-- `bsRisNLoSMeasure` is a probability measure on $\mathbb{C}^{N \times M}$. -/
instance isProbabilityMeasure_bsRisNLoSMeasure (N M : ℕ) (ϱ_t : ℝ) :
    IsProbabilityMeasure (bsRisNLoSMeasure N M ϱ_t) := by
  rw [bsRisNLoSMeasure_def]
  have hm : Measurable (fun cols : Fin M → Fin N → ℂ ↦ Matrix.of fun i m ↦ cols m i) := by
    fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- `bsRisNLoSMeasure N M ϱ_t` coincides with the conjugate-transpose pushforward of the
$M \times N$ complex Gaussian matrix `complexGaussianMatrix M N 0 ((ϱ_t : ℂ) • 1)`. -/
theorem bsRisNLoSMeasure_eq_map_conjTranspose_complexGaussianMatrix (N M : ℕ) (ϱ_t : ℝ) :
    bsRisNLoSMeasure N M ϱ_t =
      (ProbabilityTheory.complexGaussianMatrix M N 0
        ((ϱ_t : ℂ) • 1)).map Matrix.conjTranspose := by
  rw [bsRisNLoSMeasure_def, ProbabilityTheory.complexGaussianMatrix_def, Measure.map_map]
  · congr 1
    ext cols i m
    simp [Matrix.conjTranspose_apply]
  · fun_prop
  · fun_prop

/-- Each column $\widetilde{\mathbf{g}}_m$ of $\widetilde{\mathbf{G}}$ under `bsRisNLoSMeasure`
has law $\mathcal{CN}(\mathbf{0}, \varrho_t \mathbf{I}_N)$. -/
theorem map_col_bsRisNLoSMeasure (N M : ℕ) (ϱ_t : ℝ) (m : Fin M) :
    (bsRisNLoSMeasure N M ϱ_t).map (fun G : Matrix (Fin N) (Fin M) ℂ ↦ fun i : Fin N ↦ G i m) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱ_t : ℂ) • 1) := by
  rw [bsRisNLoSMeasure_def, Measure.map_map]
  · change (Measure.pi fun _ : Fin M ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱ_t : ℂ) • 1)).map
        (fun cols : Fin M → Fin N → ℂ ↦ cols m) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱ_t : ℂ) • 1)
    exact (MeasureTheory.measurePreserving_eval _ m).map_eq
  · fun_prop
  · fun_prop

/-- Probability distribution $\mathcal{CN}(\mathbf{0}, \varrho_r \mathbf{I}_N)$ of an $N$-element
NLoS channel vector $\widetilde{\mathbf{h}}_k$ (or SISO NLoS vector). -/
noncomputable def risUserNLoSMeasure (N : ℕ) (ϱ_r : ℝ) : Measure (Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱ_r : ℂ) • 1)

theorem risUserNLoSMeasure_def (N : ℕ) (ϱ_r : ℝ) :
    risUserNLoSMeasure N ϱ_r =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) ((ϱ_r : ℂ) • 1) := by
  rfl

/-- `risUserNLoSMeasure` is a probability measure on $\mathbb{C}^N$. -/
instance isProbabilityMeasure_risUserNLoSMeasure (N : ℕ) (ϱ_r : ℝ) :
    IsProbabilityMeasure (risUserNLoSMeasure N ϱ_r) := by
  rw [risUserNLoSMeasure_def]
  infer_instance

/-- Probability distribution $\mathcal{CN}\!\left(\sqrt{\frac{\kappa}{1+\kappa}}\,\mathrm{los},\,
\frac{\varrho}{1+\kappa}\mathbf{I}_N\right)$ of an $N$-element Rician channel vector with Rician
factor $\kappa$, path loss $\varrho$, and deterministic LoS vector `los`. -/
noncomputable def sisoRicianChannelMeasure (N : ℕ) (κ ϱ : ℝ) (los : Fin N → ℂ) :
    Measure (Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure
    (fun i ↦ (Real.sqrt (κ / (1 + κ)) : ℂ) * los i)
    (((ϱ / (1 + κ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))

theorem sisoRicianChannelMeasure_def (N : ℕ) (κ ϱ : ℝ) (los : Fin N → ℂ) :
    sisoRicianChannelMeasure N κ ϱ los =
      TauCeti.Probability.properComplexGaussianMeasure
        (fun i ↦ (Real.sqrt (κ / (1 + κ)) : ℂ) * los i)
        (((ϱ / (1 + κ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  rfl

/-- `sisoRicianChannelMeasure` is a probability measure on $\mathbb{C}^N$. -/
instance isProbabilityMeasure_sisoRicianChannelMeasure (N : ℕ) (κ ϱ : ℝ) (los : Fin N → ℂ) :
    IsProbabilityMeasure (sisoRicianChannelMeasure N κ ϱ los) := by
  rw [sisoRicianChannelMeasure_def]
  infer_instance

@[simp]
theorem sisoRicianChannelMeasure_zero_rician (N : ℕ) (ϱ : ℝ) (los : Fin N → ℂ) :
    sisoRicianChannelMeasure N 0 ϱ los = risUserNLoSMeasure N ϱ := by
  simp [sisoRicianChannelMeasure_def, risUserNLoSMeasure_def]
  rfl

/-- Pushing `risUserNLoSMeasure N ϱ` forward along `ricianChannelCombine κ los` produces
`sisoRicianChannelMeasure N κ ϱ los` whenever $\kappa \ge 0$ and $\varrho \ge 0$. -/
theorem map_ricianChannelCombine_risUserNLoSMeasure (N : ℕ) {κ ϱ : ℝ}
    (hκ : 0 ≤ κ) (hϱ : 0 ≤ ϱ) (los : Fin N → ℂ) :
    (risUserNLoSMeasure N ϱ).map (fun nlos ↦ ricianChannelCombine κ los nlos) =
      sisoRicianChannelMeasure N κ ϱ los := by
  have h1 : 0 < 1 + κ := by linarith
  have hPSD : (((ϱ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).PosSemidef := by
    have hEq :
        ((ϱ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = ϱ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hEq]
    exact Matrix.PosSemidef.one.smul hϱ
  let a : ℝ := Real.sqrt (1 / (1 + κ))
  let L : Matrix (Fin N) (Fin N) ℂ := (a : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let c : Fin N → ℂ := fun i ↦ (Real.sqrt (κ / (1 + κ)) : ℂ) * los i
  have hfun : (fun nlos : Fin N → ℂ ↦ ricianChannelCombine κ los nlos) =
      (fun z : Fin N → ℂ ↦ L *ᵥ z + c) := by
    ext z i
    rw [ricianChannelCombine_def]
    simp [L, c, a, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.real_smul, add_comm]
  rw [risUserNLoSMeasure_def, hfun,
    TauCeti.Probability.map_affine_properComplexGaussianMeasure _ hPSD L c,
    sisoRicianChannelMeasure_def]
  congr 1
  · simp [c]
  · have ha_sq : a ^ 2 = 1 / (1 + κ) := Real.sq_sqrt (div_nonneg zero_le_one h1.le)
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [L, Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        smul_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        RCLike.star_def, Complex.conj_ofReal]
      norm_cast
      calc a * (ϱ * a) = ϱ * a ^ 2 := by ring
        _ = ϱ * (1 / (1 + κ)) := by rw [ha_sq]
        _ = ϱ / (1 + κ) := by ring
    · simp [L, hij]

/-! ### Section II-A: Multi-User MIMO Downlink Signal Model -/

/-- Diagonal user power allocation matrix $\mathbf{\Lambda} = \mathrm{diag}\{\lambda_1, \dots,
\lambda_K\} \in \mathbb{C}^{K \times K}$. -/
def powerDiagMatrix {K : ℕ} (lam : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ (lam k : ℂ)

theorem powerDiagMatrix_def {K : ℕ} (lam : Fin K → ℝ) :
    powerDiagMatrix lam = Matrix.diagonal fun k ↦ (lam k : ℂ) := by
  rfl

@[simp]
theorem powerDiagMatrix_apply_same {K : ℕ} (lam : Fin K → ℝ) (k : Fin K) :
    powerDiagMatrix lam k k = (lam k : ℂ) := by
  simp [powerDiagMatrix]

theorem powerDiagMatrix_apply_of_ne {K : ℕ} (lam : Fin K → ℝ) {j k : Fin K} (h : j ≠ k) :
    powerDiagMatrix lam j k = 0 := by
  simp [powerDiagMatrix, h]

@[simp]
theorem conjTranspose_powerDiagMatrix {K : ℕ} (lam : Fin K → ℝ) :
    (powerDiagMatrix lam)ᴴ = powerDiagMatrix lam := by
  ext j k
  by_cases h : j = k
  · subst h; simp [powerDiagMatrix]
  · simp [powerDiagMatrix, h, Ne.symm h]

/-- Amplitude square-root diagonal power allocation matrix
$\sqrt{\mathbf{\Lambda}} = \mathrm{diag}\{\sqrt{\lambda_1}, \dots, \sqrt{\lambda_K}\}$. -/
noncomputable def sqrtPowerDiagMatrix {K : ℕ} (lam : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ (Real.sqrt (lam k) : ℂ)

theorem sqrtPowerDiagMatrix_def {K : ℕ} (lam : Fin K → ℝ) :
    sqrtPowerDiagMatrix lam = Matrix.diagonal fun k ↦ (Real.sqrt (lam k) : ℂ) := by
  rfl

@[simp]
theorem sqrtPowerDiagMatrix_apply_same {K : ℕ} (lam : Fin K → ℝ) (k : Fin K) :
    sqrtPowerDiagMatrix lam k k = (Real.sqrt (lam k) : ℂ) := by
  simp [sqrtPowerDiagMatrix]

theorem sqrtPowerDiagMatrix_apply_of_ne {K : ℕ} (lam : Fin K → ℝ) {j k : Fin K} (h : j ≠ k) :
    sqrtPowerDiagMatrix lam j k = 0 := by
  simp [sqrtPowerDiagMatrix, h]

@[simp]
theorem conjTranspose_sqrtPowerDiagMatrix {K : ℕ} (lam : Fin K → ℝ) :
    (sqrtPowerDiagMatrix lam)ᴴ = sqrtPowerDiagMatrix lam := by
  ext j k
  by_cases h : j = k
  · subst h; simp [sqrtPowerDiagMatrix]
  · simp [sqrtPowerDiagMatrix, h, Ne.symm h]

/-- For nonnegative user power allocations $\lambda_k \ge 0$,
$\sqrt{\mathbf{\Lambda}}\,(\sqrt{\mathbf{\Lambda}})^{\mathrm{H}} = \mathbf{\Lambda}$. -/
theorem sqrtPowerDiagMatrix_mul_conjTranspose {K : ℕ} {lam : Fin K → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) :
    sqrtPowerDiagMatrix lam * (sqrtPowerDiagMatrix lam)ᴴ = powerDiagMatrix lam := by
  rw [conjTranspose_sqrtPowerDiagMatrix]
  ext j k
  simp only [sqrtPowerDiagMatrix, powerDiagMatrix, Matrix.diagonal_mul_diagonal]
  by_cases h : j = k
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    norm_cast
    rw [← sq, Real.sq_sqrt (hlam j)]
  · simp [h]

/-- Multi-user MIMO downlink received signal vector
$\mathbf{y} = \sqrt{P_t}\,\mathbf{H}\mathbf{\Theta}\mathbf{G}\mathbf{W}\sqrt{\mathbf{\Lambda}}
\mathbf{x} + \mathbf{n}$ at the $K$ single-antenna receivers. -/
noncomputable def receivedSignal {N M K : ℕ} (P_t : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (lam : Fin K → ℝ) (x n : Fin K → ℂ) : Fin K → ℂ :=
  (Real.sqrt P_t : ℂ) • ((H * Θ * G * W * sqrtPowerDiagMatrix lam) *ᵥ x) + n

theorem receivedSignal_def {N M K : ℕ} (P_t : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (lam : Fin K → ℝ) (x n : Fin K → ℂ) :
    receivedSignal P_t H Θ G W lam x n =
      (Real.sqrt P_t : ℂ) • ((H * Θ * G * W * sqrtPowerDiagMatrix lam) *ᵥ x) + n := by
  rfl

@[simp]
theorem receivedSignal_apply {N M K : ℕ} (P_t : ℝ)
    (H : Matrix (Fin K) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (lam : Fin K → ℝ) (x n : Fin K → ℂ) (k : Fin K) :
    receivedSignal P_t H Θ G W lam x n k =
      (Real.sqrt P_t : ℂ) * ((H * Θ * G * W * sqrtPowerDiagMatrix lam) *ᵥ x) k + n k := by
  rfl

/-- Unit-norm column constraint $\|\mathbf{w}_k\|_2^2 = \sum_{m} |W_{m,k}|^2 = 1$ on the active
transmit beamforming matrix $\mathbf{W} \in \mathbb{C}^{M \times K}$. -/
def IsUnitTBFColumns {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) : Prop :=
  ∀ k : Fin K, ∑ m : Fin M, ‖W m k‖ ^ 2 = 1

theorem isUnitTBFColumns_def {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) :
    IsUnitTBFColumns W = (∀ k : Fin K, ∑ m : Fin M, ‖W m k‖ ^ 2 = 1) := by
  rfl

@[simp]
theorem isUnitTBFColumns_iff {M K : ℕ} {W : Matrix (Fin M) (Fin K) ℂ} :
    IsUnitTBFColumns W ↔ ∀ k : Fin K, ∑ m : Fin M, ‖W m k‖ ^ 2 = 1 := by
  exact Iff.rfl

/-- Probability-simplex power normalization $\lambda_k \ge 0$ and
$\sum_{k=1}^{K} \lambda_k = 1$ on the user power allocation vector $\lambda$. -/
def IsSimplexPowerAlloc {K : ℕ} (lam : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ lam k) ∧ ∑ k : Fin K, lam k = 1

theorem isSimplexPowerAlloc_def {K : ℕ} (lam : Fin K → ℝ) :
    IsSimplexPowerAlloc lam = ((∀ k : Fin K, 0 ≤ lam k) ∧ ∑ k : Fin K, lam k = 1) := by
  rfl

@[simp]
theorem isSimplexPowerAlloc_iff {K : ℕ} {lam : Fin K → ℝ} :
    IsSimplexPowerAlloc lam ↔ (∀ k : Fin K, 0 ≤ lam k) ∧ ∑ k : Fin K, lam k = 1 := by
  exact Iff.rfl

theorem IsSimplexPowerAlloc.nonneg {K : ℕ} {lam : Fin K → ℝ}
    (h : IsSimplexPowerAlloc lam) (k : Fin K) : 0 ≤ lam k :=
  h.1 k

theorem IsSimplexPowerAlloc.sum_eq_one {K : ℕ} {lam : Fin K → ℝ}
    (h : IsSimplexPowerAlloc lam) : ∑ k : Fin K, lam k = 1 :=
  h.2

/-- Under simplex power allocation, every individual user share satisfies $\lambda_k \le 1$. -/
theorem IsSimplexPowerAlloc.le_one {K : ℕ} {lam : Fin K → ℝ}
    (h : IsSimplexPowerAlloc lam) (k : Fin K) : lam k ≤ 1 := by
  rw [← h.2]
  exact Finset.single_le_sum (fun j _ ↦ h.1 j) (Finset.mem_univ k)

/-- Under simplex power allocation, $\mathrm{Tr}(\mathbf{\Lambda}) = 1$. -/
theorem IsSimplexPowerAlloc.trace_powerDiagMatrix {K : ℕ} {lam : Fin K → ℝ}
    (h : IsSimplexPowerAlloc lam) : (powerDiagMatrix lam).trace = 1 := by
  simp [Matrix.trace, powerDiagMatrix, ← Complex.ofReal_sum, h.2]

/-! ### Section II-B: Conventional Diagonal vs. Proposed Non-Diagonal RIS Matrices -/

/-- Conventional single-connected RIS diagonal phase shift matrix
$\overline{\mathbf{\Theta}} = \mathrm{diag}\{e^{j\theta_1}, \dots, e^{j\theta_N}\}$. -/
noncomputable def diagPhaseMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))

theorem diagPhaseMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    diagPhaseMatrix θ = Matrix.diagonal fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)) := by
  rfl

theorem diagPhaseMatrix_apply {N : ℕ} (θ : Fin N → ℝ) (i j : Fin N) :
    diagPhaseMatrix θ i j = if i = j then Complex.exp (Complex.I * (θ i : ℂ)) else 0 := by
  simp [diagPhaseMatrix, Matrix.diagonal_apply]

@[simp]
theorem diagPhaseMatrix_apply_same {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    diagPhaseMatrix θ i i = Complex.exp (Complex.I * (θ i : ℂ)) := by
  simp [diagPhaseMatrix]

theorem diagPhaseMatrix_apply_of_ne {N : ℕ} (θ : Fin N → ℝ) {i j : Fin N} (h : i ≠ j) :
    diagPhaseMatrix θ i j = 0 := by
  simp [diagPhaseMatrix, h]

@[simp]
theorem diagPhaseMatrix_zero {N : ℕ} :
    diagPhaseMatrix (0 : Fin N → ℝ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [diagPhaseMatrix]
  · simp [diagPhaseMatrix, h]

@[simp]
theorem diagPhaseMatrix_mulVec_apply {N : ℕ} (θ : Fin N → ℝ) (x : Fin N → ℂ) (i : Fin N) :
    (diagPhaseMatrix θ *ᵥ x) i = Complex.exp (Complex.I * (θ i : ℂ)) * x i := by
  rw [diagPhaseMatrix_def, Matrix.mulVec_diagonal]

theorem conjTranspose_diagPhaseMatrix {N : ℕ} (θ : Fin N → ℝ) :
    (diagPhaseMatrix θ)ᴴ = diagPhaseMatrix (-θ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [diagPhaseMatrix, ← Complex.exp_conj]
  · simp [diagPhaseMatrix, h, Ne.symm h]

/-- Every conventional diagonal phase shift matrix is unitary:
$\overline{\mathbf{\Theta}}^{\mathrm{H}}\overline{\mathbf{\Theta}} = \mathbf{I}_N$ and
$\overline{\mathbf{\Theta}}\,\overline{\mathbf{\Theta}}^{\mathrm{H}} = \mathbf{I}_N$. -/
theorem diagPhaseMatrix_mem_unitaryGroup {N : ℕ} (θ : Fin N → ℝ) :
    diagPhaseMatrix θ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_diagPhaseMatrix]
  ext i j
  simp only [diagPhaseMatrix, Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h
    simp [← Complex.exp_add]
  · simp [h]

/-- Coordinate expansion of the conventional RIS cascaded channel
$\mathbf{h}_k^{\mathrm{H}} \overline{\mathbf{\Theta}} \mathbf{g}_m =
\sum_{i=1}^{N} [\mathbf{h}_k^{\mathrm{H}}]_i\, e^{j\theta_i}\, [\mathbf{g}_m]_i$. -/
theorem dotProduct_diagPhaseMatrix_mulVec {N : ℕ} (h_row g_col : Fin N → ℂ) (θ : Fin N → ℝ) :
    h_row ⬝ᵥ (diagPhaseMatrix θ *ᵥ g_col) =
      ∑ i : Fin N, h_row i * Complex.exp (Complex.I * (θ i : ℂ)) * g_col i := by
  simp [dotProduct, mul_assoc]

/-- Polar magnitude-and-phase expansion of the conventional RIS cascaded channel:
$\mathbf{h}_k^{\mathrm{H}} \overline{\mathbf{\Theta}} \mathbf{g}_m =
\sum_{i=1}^{N} |[\mathbf{h}_k^{\mathrm{H}}]_i|\cdot |[\mathbf{g}_m]_i|\cdot
e^{j(\theta_i + \angle[\mathbf{h}_k^{\mathrm{H}}]_i + \angle[\mathbf{g}_m]_i)}$. -/
theorem dotProduct_diagPhaseMatrix_mulVec_polar {N : ℕ}
    (h_row g_col : Fin N → ℂ) (θ : Fin N → ℝ) :
    h_row ⬝ᵥ (diagPhaseMatrix θ *ᵥ g_col) =
      ∑ i : Fin N, (‖h_row i‖ : ℂ) * (‖g_col i‖ : ℂ) *
        Complex.exp (Complex.I *
          ((θ i + Complex.arg (h_row i) + Complex.arg (g_col i) : ℝ) : ℂ)) := by
  rw [dotProduct_diagPhaseMatrix_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh :
      h_row i = (‖h_row i‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg (h_row i) : ℂ)) := by
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  have hg :
      g_col i = (‖g_col i‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg (g_col i) : ℂ)) := by
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => rw [hh, hg]
  have hexp :
      Complex.exp (Complex.I * ((θ i + Complex.arg (h_row i) + Complex.arg (g_col i) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ i : ℂ)) *
          Complex.exp (Complex.I * (Complex.arg (h_row i) : ℂ)) *
          Complex.exp (Complex.I * (Complex.arg (g_col i) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Proposed non-diagonal RIS phase shift matrix $\widetilde{\mathbf{\Theta}}$ associated with a
bijection $\sigma : \mathrm{Fin}\,N \simeq \mathrm{Fin}\,N$ ($\mathcal{M} : I \to I'$) and
incident element phase shifts $\theta_i = \theta_{\mathcal{M}(i), i}$, routing incident element
$i$ to reflected element $\sigma(i)$ with phase factor $e^{j\theta_i}$. -/
noncomputable def nonDiagPhaseMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (σ⁻¹).permMatrix ℂ * diagPhaseMatrix θ

theorem nonDiagPhaseMatrix_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) :
    nonDiagPhaseMatrix σ θ = (σ⁻¹).permMatrix ℂ * diagPhaseMatrix θ := by
  rfl

@[simp]
theorem nonDiagPhaseMatrix_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ)
    (r c : Fin N) :
    nonDiagPhaseMatrix σ θ r c =
      if r = σ c then Complex.exp (Complex.I * (θ c : ℂ)) else 0 := by
  rw [nonDiagPhaseMatrix_def, diagPhaseMatrix_def, Matrix.mul_diagonal]
  have hperm : ((σ⁻¹).permMatrix ℂ) r c = if r = σ c then 1 else 0 := by
    change PEquiv.toMatrix (Equiv.toPEquiv σ⁻¹) r c = _
    rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp [eq_comm, σ.eq_symm_apply]
  rw [hperm]
  split_ifs <;> simp

/-- Input-output element reflection law $y_{\sigma(i)} = x_i e^{j\theta_{\sigma(i), i}}$ of the
proposed non-diagonal RIS phase shift matrix. -/
@[simp]
theorem nonDiagPhaseMatrix_mulVec_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ)
    (x : Fin N → ℂ) (i : Fin N) :
    (nonDiagPhaseMatrix σ θ *ᵥ x) (σ i) = x i * Complex.exp (Complex.I * (θ i : ℂ)) := by
  rw [nonDiagPhaseMatrix_def, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  simp [mul_comm]

theorem nonDiagPhaseMatrix_mulVec_apply_symm {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ)
    (x : Fin N → ℂ) (r : Fin N) :
    (nonDiagPhaseMatrix σ θ *ᵥ x) r =
      x (σ.symm r) * Complex.exp (Complex.I * (θ (σ.symm r) : ℂ)) := by
  simpa using nonDiagPhaseMatrix_mulVec_apply σ θ x (σ.symm r)

/-- Cascaded SISO channel expansion under the proposed non-diagonal RIS phase shift matrix:
$\mathbf{h}^{\mathrm{H}}\widetilde{\mathbf{\Theta}}\mathbf{g} =
\sum_{i=1}^{N} [\mathbf{h}^{\mathrm{H}}]_{\sigma(i)} [\mathbf{g}]_i
e^{j\theta_{\sigma(i), i}}$. -/
theorem dotProduct_nonDiagPhaseMatrix_mulVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ)
    (h_row g_col : Fin N → ℂ) :
    h_row ⬝ᵥ (nonDiagPhaseMatrix σ θ *ᵥ g_col) =
      ∑ i : Fin N, h_row (σ i) * g_col i * Complex.exp (Complex.I * (θ i : ℂ)) := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nonDiagPhaseMatrix_mulVec_apply]
  ring

@[simp]
theorem nonDiagPhaseMatrix_one {N : ℕ} (θ : Fin N → ℝ) :
    nonDiagPhaseMatrix (1 : Equiv.Perm (Fin N)) θ = diagPhaseMatrix θ := by
  simp [nonDiagPhaseMatrix_def]

/-- Every proposed non-diagonal RIS phase shift matrix is unitary:
$\widetilde{\mathbf{\Theta}} \in \mathrm{U}(N)$. -/
theorem nonDiagPhaseMatrix_mem_unitaryGroup {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) :
    nonDiagPhaseMatrix σ θ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [nonDiagPhaseMatrix_def]
  exact Submonoid.mul_mem _ (Matrix.permMatrix_mem_unitary σ⁻¹)
    (diagPhaseMatrix_mem_unitaryGroup θ)

@[simp]
theorem conjTranspose_mul_nonDiagPhaseMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) :
    (nonDiagPhaseMatrix σ θ)ᴴ * nonDiagPhaseMatrix σ θ = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp (nonDiagPhaseMatrix_mem_unitaryGroup σ θ))

@[simp]
theorem mul_conjTranspose_nonDiagPhaseMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) :
    nonDiagPhaseMatrix σ θ * (nonDiagPhaseMatrix σ θ)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp (nonDiagPhaseMatrix_mem_unitaryGroup σ θ))

/-- Each row $r$ of `nonDiagPhaseMatrix σ θ` has a unique nonzero column index, namely
$c = \sigma^{-1}(r)$. -/
theorem existsUnique_col_nonDiagPhaseMatrix_ne_zero {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) (r : Fin N) :
    ∃! c : Fin N, nonDiagPhaseMatrix σ θ r c ≠ 0 := by
  refine ⟨σ.symm r, ?_, fun c hc ↦ ?_⟩
  · simp [Complex.exp_ne_zero]
  · dsimp only at hc
    rw [nonDiagPhaseMatrix_apply] at hc
    split_ifs at hc with hrc
    · exact σ.eq_symm_apply.mpr hrc.symm
    · exact absurd rfl hc

/-- Each column $c$ of `nonDiagPhaseMatrix σ θ` has a unique nonzero row index, namely
$r = \sigma(c)$. -/
theorem existsUnique_row_nonDiagPhaseMatrix_ne_zero {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) (c : Fin N) :
    ∃! r : Fin N, nonDiagPhaseMatrix σ θ r c ≠ 0 := by
  refine ⟨σ c, ?_, fun r hr ↦ ?_⟩
  · simp [Complex.exp_ne_zero]
  · dsimp only at hr
    rw [nonDiagPhaseMatrix_apply] at hr
    split_ifs at hr with hrc
    · exact hrc
    · exact absurd rfl hr

/-- An $N \times N$ non-diagonal RIS phase shift matrix has exactly $N$ nonzero entries. -/
theorem card_support_nonDiagPhaseMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) (θ : Fin N → ℝ) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p ↦ nonDiagPhaseMatrix σ θ p.1 p.2 ≠ 0)).card = N := by
  have hEq :
      (Finset.univ : Finset (Fin N × Fin N)).filter
        (fun p ↦ nonDiagPhaseMatrix σ θ p.1 p.2 ≠ 0) =
      Finset.univ.image (fun c : Fin N ↦ (σ c, c)) := by
    ext ⟨r, c⟩
    simp [nonDiagPhaseMatrix_apply, Complex.exp_ne_zero, eq_comm]
  rw [hEq, Finset.card_image_of_injective _ (fun c₁ c₂ h ↦ (Prod.mk.inj h).2), Finset.card_fin]

/-- Left column-permuting matrix $\mathbf{J}_t = \sigma_t.\mathrm{permMatrix}\ \mathbb{C}$
satisfying $(\mathbf{J}_t \mathbf{g})_i = g_{\sigma_t(i)}$. -/
def sortLeftPermMatrix {N : ℕ} (σ_t : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  σ_t.permMatrix ℂ

theorem sortLeftPermMatrix_def {N : ℕ} (σ_t : Equiv.Perm (Fin N)) :
    sortLeftPermMatrix σ_t = σ_t.permMatrix ℂ := by
  rfl

@[simp]
theorem sortLeftPermMatrix_mulVec {N : ℕ} (σ_t : Equiv.Perm (Fin N)) (g : Fin N → ℂ) :
    sortLeftPermMatrix σ_t *ᵥ g = g ∘ σ_t := by
  rw [sortLeftPermMatrix_def, Matrix.permMatrix_mulVec]

/-- Right row-permuting matrix $\mathbf{J}_r = (\sigma_r^{-1}).\mathrm{permMatrix}\ \mathbb{C}$
satisfying
$(\mathbf{h}^{\mathrm{H}} \mathbf{J}_r)_i = [\mathbf{h}^{\mathrm{H}}]_{\sigma_r(i)}$. -/
def sortRightPermMatrix {N : ℕ} (σ_r : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  (σ_r⁻¹).permMatrix ℂ

theorem sortRightPermMatrix_def {N : ℕ} (σ_r : Equiv.Perm (Fin N)) :
    sortRightPermMatrix σ_r = (σ_r⁻¹).permMatrix ℂ := by
  rfl

@[simp]
theorem vecMul_sortRightPermMatrix {N : ℕ} (σ_r : Equiv.Perm (Fin N)) (h_row : Fin N → ℂ) :
    h_row ᵥ* sortRightPermMatrix σ_r = h_row ∘ σ_r := by
  rw [sortRightPermMatrix_def, Matrix.vecMul_permMatrix]
  rfl

/-- Applying `sortLeftPermMatrix` with `Tuple.sort` of channel moduli sorts the entries in
ascending modulus order matching `TauCeti.orderStatistic`. -/
theorem norm_sortLeftPermMatrix_tupleSort_apply {N : ℕ} (g : Fin N → ℂ) (k : Fin N) :
    ‖(sortLeftPermMatrix (Tuple.sort fun i ↦ ‖g i‖) *ᵥ g) k‖ =
      TauCeti.orderStatistic k (fun i ↦ ‖g i‖) := by
  rw [sortLeftPermMatrix_mulVec, TauCeti.orderStatistic_def]
  rfl

/-- Applying `sortRightPermMatrix` with `Tuple.sort` of channel moduli sorts the row entries in
ascending modulus order matching `TauCeti.orderStatistic`. -/
theorem norm_vecMul_sortRightPermMatrix_tupleSort_apply {N : ℕ} (h_row : Fin N → ℂ) (k : Fin N) :
    ‖(h_row ᵥ* sortRightPermMatrix (Tuple.sort fun i ↦ ‖h_row i‖)) k‖ =
      TauCeti.orderStatistic k (fun i ↦ ‖h_row i‖) := by
  rw [vecMul_sortRightPermMatrix, TauCeti.orderStatistic_def]
  rfl

/-- Factorized permutation-diagonal-permutation decomposition
$\mathbf{J}_r \overline{\mathbf{\Theta}} \mathbf{J}_t =
\widetilde{\mathbf{\Theta}}(\sigma_r \sigma_t^{-1}, d \circ \sigma_t^{-1})$. -/
theorem sortRightPermMatrix_mul_diagPhaseMatrix_mul_sortLeftPermMatrix {N : ℕ}
    (σ_r σ_t : Equiv.Perm (Fin N)) (d : Fin N → ℝ) :
    sortRightPermMatrix σ_r * diagPhaseMatrix d * sortLeftPermMatrix σ_t =
      nonDiagPhaseMatrix (σ_r * σ_t⁻¹) (d ∘ ⇑σ_t⁻¹) := by
  ext r c
  rw [sortRightPermMatrix_def, sortLeftPermMatrix_def, nonDiagPhaseMatrix_apply,
    Matrix.mul_assoc]
  have hright :
      (diagPhaseMatrix d * σ_t.permMatrix ℂ) =
        Matrix.of fun k j ↦
          if σ_t k = j then Complex.exp (Complex.I * (d k : ℂ)) else 0 := by
    ext k j
    rw [diagPhaseMatrix_def, Matrix.diagonal_mul]
    have hp : (σ_t.permMatrix ℂ) k j = if σ_t k = j then 1 else 0 := by
      change PEquiv.toMatrix (Equiv.toPEquiv σ_t) k j = _
      rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      simp [eq_comm]
    rw [hp]
    simp only [Matrix.of_apply]
    by_cases h : σ_t k = j <;> simp [h]
  rw [hright, Matrix.mul_apply]
  have hleft : ∀ k : Fin N, ((σ_r⁻¹).permMatrix ℂ) r k = if k = σ_r⁻¹ r then 1 else 0 := by
    intro k
    change PEquiv.toMatrix (Equiv.toPEquiv σ_r⁻¹) r k = _
    rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp [eq_comm]
  simp_rw [hleft]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.of_apply, Function.comp_apply]
  have hiff : σ_t (σ_r⁻¹ r) = c ↔ r = (σ_r * σ_t⁻¹) c := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
    constructor
    · intro h
      rw [← h, σ_t.symm_apply_apply, σ_r.apply_symm_apply]
    · intro h
      rw [h, σ_r.symm_apply_apply, σ_t.apply_symm_apply]
  split_ifs with h1 h2 h3
  · have hr : σ_r⁻¹ r = σ_t⁻¹ c := by
      have h' := congrArg (fun x ↦ σ_t⁻¹ x) h1
      simpa using h'
    rw [hr]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

/-! ### Concrete $4$-Element and $6$-Element Routing Examples -/

/-- The $4$-element RIS routing bijection $\mathcal{M} : \{1,2,3,4\} \to \{2,4,3,1\}$ (in
$0$-based indices `Fin 4`: $0 \mapsto 1$, $1 \mapsto 3$, $2 \mapsto 2$, $3 \mapsto 0$). -/
def fig2a2Perm : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 2, 0]
  invFun := ![3, 0, 2, 1]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

@[simp] theorem fig2a2Perm_zero : fig2a2Perm 0 = 1 := by rfl
@[simp] theorem fig2a2Perm_one : fig2a2Perm 1 = 3 := by rfl
@[simp] theorem fig2a2Perm_two : fig2a2Perm 2 = 2 := by rfl
@[simp] theorem fig2a2Perm_three : fig2a2Perm 3 = 0 := by rfl

/-- Explicit $4 \times 4$ non-diagonal phase shift matrix structure for `fig2a2Perm`, placing
$e^{j\theta_3}$ at $(0,3)$, $e^{j\theta_0}$ at $(1,0)$, $e^{j\theta_2}$ at $(2,2)$, and
$e^{j\theta_1}$ at $(3,1)$. -/
theorem nonDiagPhaseMatrix_fig2a2Perm (θ : Fin 4 → ℝ) :
    nonDiagPhaseMatrix fig2a2Perm θ =
      Matrix.of
        ![![0, 0, 0, Complex.exp (Complex.I * (θ 3 : ℂ))],
          ![Complex.exp (Complex.I * (θ 0 : ℂ)), 0, 0, 0],
          ![0, 0, Complex.exp (Complex.I * (θ 2 : ℂ)), 0],
          ![0, Complex.exp (Complex.I * (θ 1 : ℂ)), 0, 0]] := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp

/-- Non-reciprocal routing yields non-symmetric phase shift matrices: `nonDiagPhaseMatrix` for
`fig2a2Perm` at zero phases is not symmetric. -/
theorem not_isSymm_nonDiagPhaseMatrix_fig2a2Perm :
    ¬ (nonDiagPhaseMatrix fig2a2Perm 0).IsSymm := by
  intro hSymm
  have h01 := congr_fun (congr_fun hSymm 0) 1
  simp [Matrix.transpose_apply] at h01

/-- The $6$-element RIS routing bijection $\mathcal{M} : \{1,2,3,4,5,6\} \to \{3,4,1,5,2,6\}$ (in
$0$-based indices `Fin 6`: $0 \mapsto 2$, $1 \mapsto 3$, $2 \mapsto 0$, $3 \mapsto 4$,
$4 \mapsto 1$, $5 \mapsto 5$). -/
def fig2b2Perm : Equiv.Perm (Fin 6) where
  toFun := ![2, 3, 0, 4, 1, 5]
  invFun := ![2, 4, 0, 1, 3, 5]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

@[simp] theorem fig2b2Perm_zero : fig2b2Perm 0 = 2 := by rfl
@[simp] theorem fig2b2Perm_one : fig2b2Perm 1 = 3 := by rfl
@[simp] theorem fig2b2Perm_two : fig2b2Perm 2 = 0 := by rfl
@[simp] theorem fig2b2Perm_three : fig2b2Perm 3 = 4 := by rfl
@[simp] theorem fig2b2Perm_four : fig2b2Perm 4 = 1 := by rfl
@[simp] theorem fig2b2Perm_five : fig2b2Perm 5 = 5 := by rfl

/-- Explicit $6 \times 6$ non-diagonal phase shift matrix structure for `fig2b2Perm`, placing
nonzero phase shifts at $(0,2)$, $(1,4)$, $(2,0)$, $(3,1)$, $(4,3)$, and $(5,5)$. -/
theorem nonDiagPhaseMatrix_fig2b2Perm (θ : Fin 6 → ℝ) :
    nonDiagPhaseMatrix fig2b2Perm θ =
      Matrix.of
        ![![0, 0, Complex.exp (Complex.I * (θ 2 : ℂ)), 0, 0, 0],
          ![0, 0, 0, 0, Complex.exp (Complex.I * (θ 4 : ℂ)), 0],
          ![Complex.exp (Complex.I * (θ 0 : ℂ)), 0, 0, 0, 0, 0],
          ![0, Complex.exp (Complex.I * (θ 1 : ℂ)), 0, 0, 0, 0],
          ![0, 0, 0, Complex.exp (Complex.I * (θ 3 : ℂ)), 0, 0],
          ![0, 0, 0, 0, 0, Complex.exp (Complex.I * (θ 5 : ℂ))]] := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp

/-! ### Section IV-E: Hardware Impedance Count and BS-RIS Control Load Complexity -/

/-- Number of configurable impedances $N$ required by the conventional single-connected RIS
architecture, expressed in $\mathbb{R}$. -/
def conventionalImpedances (N : ℕ) : ℝ :=
  (N : ℝ)

theorem conventionalImpedances_def (N : ℕ) : conventionalImpedances N = (N : ℝ) := by rfl

/-- Number of configurable impedances $N$ required by the proposed non-diagonal RIS architecture,
expressed in $\mathbb{R}$. -/
def proposedImpedances (N : ℕ) : ℝ :=
  (N : ℝ)

theorem proposedImpedances_def (N : ℕ) : proposedImpedances N = (N : ℝ) := by rfl

/-- Number of configurable impedances $\frac{N(N+1)}{2}$ required by the reciprocal
fully-connected RIS architecture, expressed in $\mathbb{R}$ without floor-division truncation. -/
noncomputable def fullyConnectedImpedances (N : ℕ) : ℝ :=
  (N : ℝ) * ((N : ℝ) + 1) / 2

theorem fullyConnectedImpedances_def (N : ℕ) :
    fullyConnectedImpedances N = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  rfl

/-- Number of configurable impedances $\frac{N(G+1)}{2}$ required by the reciprocal
group-connected RIS architecture with group size $G$, expressed in $\mathbb{R}$ without
floor-division truncation. -/
noncomputable def groupConnectedImpedances (N G : ℕ) : ℝ :=
  (N : ℝ) * ((G : ℝ) + 1) / 2

theorem groupConnectedImpedances_def (N G : ℕ) :
    groupConnectedImpedances N G = (N : ℝ) * ((G : ℝ) + 1) / 2 := by
  rfl

/-- Number of real/position values $N$ transmitted over the BS-RIS control link per coherence
interval in the conventional diagonal RIS architecture. -/
def conventionalControlLoad (N : ℕ) : ℝ :=
  (N : ℝ)

theorem conventionalControlLoad_def (N : ℕ) : conventionalControlLoad N = (N : ℝ) := by rfl

/-- Number of real/position values $2N$ transmitted over the BS-RIS control link per coherence
interval in the proposed non-diagonal RIS architecture ($N$ phase shifts plus $N$ routing
indices). -/
def proposedControlLoad (N : ℕ) : ℝ :=
  2 * (N : ℝ)

theorem proposedControlLoad_def (N : ℕ) : proposedControlLoad N = 2 * (N : ℝ) := by rfl

/-- BS-RIS control-link load $\frac{N(N+1)}{2}$ of the fully-connected RIS architecture. -/
noncomputable def fullyConnectedControlLoad (N : ℕ) : ℝ :=
  (N : ℝ) * ((N : ℝ) + 1) / 2

theorem fullyConnectedControlLoad_def (N : ℕ) :
    fullyConnectedControlLoad N = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  rfl

/-- BS-RIS control-link load $\frac{N(G+1)}{2}$ of the group-connected RIS architecture with group
size $G$. -/
noncomputable def groupConnectedControlLoad (N G : ℕ) : ℝ :=
  (N : ℝ) * ((G : ℝ) + 1) / 2

theorem groupConnectedControlLoad_def (N G : ℕ) :
    groupConnectedControlLoad N G = (N : ℝ) * ((G : ℝ) + 1) / 2 := by
  rfl

/-- When $N$ is partitioned into groups of size $G$ ($G \mid N$), `groupConnectedImpedances N G`
is an exact natural number. -/
theorem exists_nat_groupConnectedImpedances {N G : ℕ} (hdiv : G ∣ N) :
    ∃ m : ℕ, groupConnectedImpedances N G = (m : ℝ) := by
  obtain ⟨L, rfl⟩ := hdiv
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self G
  refine ⟨L * k, ?_⟩
  have hk' : (G : ℝ) * ((G : ℝ) + 1) = 2 * (k : ℝ) := by
    exact_mod_cast (by omega : G * (G + 1) = 2 * k)
  rw [groupConnectedImpedances_def]
  push_cast
  linarith [congrArg ((L : ℝ) * ·) hk']

/-- The proposed non-diagonal RIS requires the exact same number of configurable impedances $N$ as
the conventional RIS. -/
@[simp]
theorem proposedImpedances_eq_conventionalImpedances (N : ℕ) :
    proposedImpedances N = conventionalImpedances N := by
  rfl

/-- For every multi-element RIS ($N \ge 2$), the proposed RIS requires strictly fewer configurable
impedances than the fully-connected RIS. -/
theorem proposedImpedances_lt_fullyConnectedImpedances {N : ℕ} (hN : 2 ≤ N) :
    proposedImpedances N < fullyConnectedImpedances N := by
  rw [proposedImpedances_def, fullyConnectedImpedances_def]
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-- For $N \ge 1$ and nontrivial group size $G \ge 2$, the proposed RIS requires strictly fewer
configurable impedances than the group-connected RIS. -/
theorem proposedImpedances_lt_groupConnectedImpedances {N G : ℕ} (hN : 1 ≤ N) (hG : 2 ≤ G) :
    proposedImpedances N < groupConnectedImpedances N G := by
  rw [proposedImpedances_def, groupConnectedImpedances_def]
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hG' : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  nlinarith

/-- For $N \ge 4$, the BS-RIS control-link load $2N$ of the proposed RIS is strictly smaller than
the control-link load $\frac{N(N+1)}{2}$ of the fully-connected RIS. -/
theorem proposedControlLoad_lt_fullyConnectedControlLoad {N : ℕ} (hN : 4 ≤ N) :
    proposedControlLoad N < fullyConnectedControlLoad N := by
  rw [proposedControlLoad_def, fullyConnectedControlLoad_def]
  have hN' : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-- At $G = 3$, the BS-RIS control-link load of the proposed RIS equals that of the
group-connected RIS ($2N = \frac{N(3+1)}{2}$). -/
theorem proposedControlLoad_eq_groupConnectedControlLoad_three (N : ℕ) :
    proposedControlLoad N = groupConnectedControlLoad N 3 := by
  rw [proposedControlLoad_def, groupConnectedControlLoad_def]
  norm_num
  ring

/-- For $N \ge 1$ and group size $G \ge 4$, the BS-RIS control-link load $2N$ of the proposed RIS
is strictly smaller than the control-link load $\frac{N(G+1)}{2}$ of the group-connected RIS. -/
theorem proposedControlLoad_lt_groupConnectedControlLoad {N G : ℕ} (hN : 1 ≤ N) (hG : 4 ≤ G) :
    proposedControlLoad N < groupConnectedControlLoad N G := by
  rw [proposedControlLoad_def, groupConnectedControlLoad_def]
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hG' : (4 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  nlinarith

end Papers.arxiv_2203_08184
