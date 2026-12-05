module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavan Reddy M., SaiDhiraj Amuru, Kiran
   Kuchi, "Optimizing the Placement and Beamforming of RIS in Cellular Networks: A System-Level
   Modeling Perspective", arXiv:2210.03948 (v1), https://arxiv.org/abs/2210.03948. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic

/-!
# RIS-Assisted Cellular Network System Model and 3D Far-Field Channel Formulation

This module formalizes the system model and three-dimensional far-field channel model of a
reconfigurable intelligent surface (RIS)-assisted cellular network from
`arXiv:2210.03948v1`:

1. **Passive RIS Phase-Shift Constraints and Diagonal Reflection Matrices**:
   - The ideal continuous phase-shift set $\mathcal{F} = \{\theta \in \mathbb{R} \mid
     \|e^{j\theta}\| \le 1\}$ (`phaseShiftSet`), which coincides with $\mathbb{R}$ since every
     unit-modulus phase factor satisfies $\|e^{j\theta}\| = 1 \le 1$, together with the passive
     complex reflection disk $\{z \in \mathbb{C} \mid \|z\| \le 1\}$ (`passiveReflectionSet`).
   - The $D$-level discrete phase-shifter codebook
     $\mathcal{F}_D = \{0, \frac{2\pi}{D}, \dots, \frac{2\pi(D-1)}{D}\}$ (`discretePhaseFinset`,
     `discretePhaseSet`), its cardinality $|\mathcal{F}_D| = D$, inclusion in $[0, 2\pi)$, and the
     nearest-grid modulo-$2\pi$ quantization theorem showing that every target angle
     $\theta \in \mathbb{R}$ admits a discrete phase in $\mathcal{F}_D$ whose modulo-$2\pi$
     quantization error lies in $[-\frac{\pi}{D}, \frac{\pi}{D}]$
     (`exists_discretePhase_quantization_error`).
   - The $N \times N$ diagonal RIS phase-shift matrix
     $\mathbf{\Theta}(\theta) = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$
     (`phaseShiftMatrix`), its unitarity $\mathbf{\Theta}(\theta)^H \mathbf{\Theta}(\theta) = I_N$,
     and its Hadamard-product additivity
     $\mathbf{\Theta}(\theta_1) \odot \mathbf{\Theta}(\theta_2)
     = \mathbf{\Theta}(\theta_1 + \theta_2)$.

2. **Equivalent Cascaded MIMO Downlink Channel and Received Signal Model**:
   - The equivalent downlink channel matrix
     $\mathbf{h}_k^H = \mathbf{H}_k^H + \mathbf{F}_k^H \mathbf{\Theta} \mathbf{G}
     \in \mathbb{C}^{U \times M}$ (`equivChannel`) between an $M$-antenna base station (BS), an
     $N$-element RIS, and a $U$-antenna user $k$.
   - The downlink transmitted signal $\mathbf{x}_k = \sqrt{P_t}\, s_k$ (`transmittedSignal`),
     received signal vector
     $\mathbf{y}_k = (\mathbf{H}_k^H + \mathbf{F}_k^H \mathbf{\Theta} \mathbf{G})\mathbf{x}_k
     + \mathbf{z}_k$ (`receivedSignal`), and noise covariance matrix
     $\mathbf{\Xi}_k = \sigma^2 \mathbf{I}_U$ (`noiseCovariance`).

3. **Three-Dimensional Far-Field Channel and Spherical Unit Wavevectors**:
   - The 3D spherical unit direction vector
     $\mathbf{r}(\theta, \phi) = (\sin\theta \cos\phi, \sin\theta \sin\phi, \cos\theta)^T
     \in \mathbb{R}^3$ (`sphericalUnitVec`) for elevation/zenith angle $\theta$ and azimuth angle
     $\phi$, together with the proof that $\|\mathbf{r}(\theta, \phi)\|_2 = 1$
     (`norm_sphericalUnitVec`).
   - The spatial propagation phase factor $\exp(j \frac{2\pi (\mathbf{r}\cdot\mathbf{d})}{\lambda})$
     (`spatialPhaseFactor`), Doppler phase factor
     $\exp(j \frac{2\pi (\mathbf{r}\cdot\boldsymbol{\nu}) t}{\lambda})$ (`dopplerPhaseFactor`),
     and the 3D far-field channel matrices for the BS-to-user direct link (`directChannel3D`),
     stationary BS-to-RIS link (`bsToRisChannel3D`), and RIS-to-user reflected link
     (`risToUserChannel3D`).

## Main declarations

- `Papers.arxiv_2210_03948.phaseShiftFactor`
- `Papers.arxiv_2210_03948.phaseShiftSet`
- `Papers.arxiv_2210_03948.passiveReflectionSet`
- `Papers.arxiv_2210_03948.discretePhaseFinset`
- `Papers.arxiv_2210_03948.discretePhaseSet`
- `Papers.arxiv_2210_03948.exists_discretePhase_quantization_error`
- `Papers.arxiv_2210_03948.phaseShiftMatrix`
- `Papers.arxiv_2210_03948.hadamardProd`
- `Papers.arxiv_2210_03948.phaseShiftMatrix_hadamardProd`
- `Papers.arxiv_2210_03948.equivChannel`
- `Papers.arxiv_2210_03948.transmittedSignal`
- `Papers.arxiv_2210_03948.receivedSignal`
- `Papers.arxiv_2210_03948.noiseCovariance`
- `Papers.arxiv_2210_03948.sphericalUnitVec`
- `Papers.arxiv_2210_03948.norm_sphericalUnitVec`
- `Papers.arxiv_2210_03948.spatialPhaseFactor`
- `Papers.arxiv_2210_03948.dopplerPhaseFactor`
- `Papers.arxiv_2210_03948.directChannel3D`
- `Papers.arxiv_2210_03948.bsToRisChannel3D`
- `Papers.arxiv_2210_03948.risToUserChannel3D`
- `Papers.arxiv_2210_03948.SimulationParams`
- `Papers.arxiv_2210_03948.table1SimulationParams`

## Source correspondence

- `main_let.tex`:
  - Section II (`\label{sec:SysModel}`): `phaseShiftSet`, `phaseShiftMatrix`, `discretePhaseSet`
    (`\label{eqn:FD}`), `equivChannel` (`\label{eqn:heq}`), `transmittedSignal`,
    `receivedSignal` (`\label{eqn:hsmpl}`), `noiseCovariance`.
  - Equations (1)–(3) (`\label{eqn:HFD1}`, `\label{eqn:HFDH3}`, `\label{eqn:H3}`) and Equation (7)
    (`\label{eqn:rm}`): `sphericalUnitVec`, `norm_sphericalUnitVec`, `spatialPhaseFactor`,
    `dopplerPhaseFactor`, `directChannel3D`, `bsToRisChannel3D`, `risToUserChannel3D`.
  - Table I (`\label{tab:simp}`): `SimulationParams`, `table1SimulationParams`.
-/

@[expose] public section

namespace Papers.arxiv_2210_03948

open Complex Matrix
open scoped Real InnerProductSpace Matrix

/-! ### Section II-A: Passive RIS Phase Shifters and Discrete Phase Codebooks -/

/-- The unit-modulus complex phase-shift factor $e^{j\theta} = \exp(i\theta)$ applied by a
passive RIS element at phase angle $\theta \in \mathbb{R}$. -/
noncomputable def phaseShiftFactor (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

lemma phaseShiftFactor_def (θ : ℝ) :
    phaseShiftFactor θ = Complex.exp (Complex.I * (θ : ℂ)) := rfl

@[simp]
lemma phaseShiftFactor_zero : phaseShiftFactor 0 = 1 := by
  simp [phaseShiftFactor]

lemma phaseShiftFactor_add (θ₁ θ₂ : ℝ) :
    phaseShiftFactor (θ₁ + θ₂) = phaseShiftFactor θ₁ * phaseShiftFactor θ₂ := by
  simp only [phaseShiftFactor, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma phaseShiftFactor_neg (θ : ℝ) :
    phaseShiftFactor (-θ) = star (phaseShiftFactor θ) := by
  simp only [phaseShiftFactor, Complex.ofReal_neg, mul_neg, RCLike.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- Every passive RIS phase-shift factor $e^{j\theta}$ has unit complex modulus. -/
@[simp]
theorem norm_phaseShiftFactor (θ : ℝ) : ‖phaseShiftFactor θ‖ = 1 := by
  rw [phaseShiftFactor, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

lemma star_mul_phaseShiftFactor (θ : ℝ) :
    star (phaseShiftFactor θ) * phaseShiftFactor θ = 1 := by
  rw [← phaseShiftFactor_neg, ← phaseShiftFactor_add, neg_add_cancel, phaseShiftFactor_zero]

lemma phaseShiftFactor_mul_star (θ : ℝ) :
    phaseShiftFactor θ * star (phaseShiftFactor θ) = 1 := by
  rw [mul_comm, star_mul_phaseShiftFactor]

lemma phaseShiftFactor_eq_cos_add_sin (θ : ℝ) :
    phaseShiftFactor θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [phaseShiftFactor, mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The continuous feasible phase-shift set
$\mathcal{F} \triangleq \{\theta \in \mathbb{R} \mid |e^{j\theta}| \le 1\}$ for passive RIS
elements. -/
def phaseShiftSet : Set ℝ :=
  {θ : ℝ | ‖phaseShiftFactor θ‖ ≤ 1}

lemma phaseShiftSet_def : phaseShiftSet = {θ : ℝ | ‖phaseShiftFactor θ‖ ≤ 1} := rfl

lemma mem_phaseShiftSet (θ : ℝ) : θ ∈ phaseShiftSet := by
  simp [phaseShiftSet]

/-- Because $\|e^{j\theta}\| = 1 \le 1$ for every real angle $\theta$, the feasible phase-shift set
$\mathcal{F}$ equals $\mathbb{R}$. -/
@[simp]
theorem phaseShiftSet_eq_univ : phaseShiftSet = Set.univ :=
  Set.eq_univ_of_forall mem_phaseShiftSet

/-- The passive complex reflection disk $\{z \in \mathbb{C} \mid \|z\| \le 1\}$ modeling passive
RIS reflections with no active power amplification. -/
def passiveReflectionSet : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ 1}

lemma passiveReflectionSet_def : passiveReflectionSet = {z : ℂ | ‖z‖ ≤ 1} := rfl

@[simp]
lemma mem_passiveReflectionSet_iff {z : ℂ} : z ∈ passiveReflectionSet ↔ ‖z‖ ≤ 1 := Iff.rfl

theorem phaseShiftFactor_mem_passiveReflectionSet (θ : ℝ) :
    phaseShiftFactor θ ∈ passiveReflectionSet := by
  simp [passiveReflectionSet]

/-- The $m$-th discrete phase shift $\frac{2\pi m}{D}$ in a $D$-level discrete RIS phase shifter. -/
noncomputable def discretePhaseAngle (D m : ℕ) : ℝ :=
  2 * Real.pi * (m : ℝ) / (D : ℝ)

lemma discretePhaseAngle_def (D m : ℕ) :
    discretePhaseAngle D m = 2 * Real.pi * (m : ℝ) / (D : ℝ) := rfl

@[simp]
lemma discretePhaseAngle_zero (D : ℕ) : discretePhaseAngle D 0 = 0 := by
  simp [discretePhaseAngle]

/-- The finite codebook $\mathcal{F}_D = \{0, \frac{2\pi}{D}, \dots, \frac{2\pi(D-1)}{D}\}$ of
$D$-level discrete phase shifts at the RIS (`\label{eqn:FD}`). -/
noncomputable def discretePhaseFinset (D : ℕ) : Finset ℝ :=
  (Finset.range D).image (discretePhaseAngle D)

lemma discretePhaseFinset_def (D : ℕ) :
    discretePhaseFinset D = (Finset.range D).image (discretePhaseAngle D) := rfl

/-- The set $\mathcal{F}_D \subseteq \mathbb{R}$ of $D$-level discrete phase shifts at the RIS
(`\label{eqn:FD}`). -/
noncomputable def discretePhaseSet (D : ℕ) : Set ℝ :=
  {θ : ℝ | ∃ m < D, θ = discretePhaseAngle D m}

lemma discretePhaseSet_def (D : ℕ) :
    discretePhaseSet D = {θ : ℝ | ∃ m < D, θ = discretePhaseAngle D m} := rfl

@[simp]
lemma coe_discretePhaseFinset (D : ℕ) :
    (discretePhaseFinset D : Set ℝ) = discretePhaseSet D := by
  ext θ
  simp [discretePhaseFinset, discretePhaseSet, eq_comm]

@[simp]
lemma mem_discretePhaseSet_iff {D : ℕ} {θ : ℝ} :
    θ ∈ discretePhaseSet D ↔ ∃ m < D, θ = discretePhaseAngle D m := Iff.rfl

lemma zero_mem_discretePhaseSet {D : ℕ} (hD : 0 < D) : (0 : ℝ) ∈ discretePhaseSet D :=
  ⟨0, hD, (discretePhaseAngle_zero D).symm⟩

/-- Every $D$-level discrete phase shift lies in $[0, 2\pi)$ and in the feasible passive set
$\mathcal{F}$. -/
theorem discretePhaseAngle_mem_Ico {D m : ℕ} (hm : m < D) :
    discretePhaseAngle D m ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  have hD : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  have hm_lt : (m : ℝ) < (D : ℝ) := Nat.cast_lt.mpr hm
  rw [discretePhaseAngle]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hD]
  exact mul_lt_mul_of_pos_left hm_lt (by positivity)

theorem discretePhaseSet_subset_Ico (D : ℕ) :
    discretePhaseSet D ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  rintro θ ⟨m, hm, rfl⟩
  exact discretePhaseAngle_mem_Ico hm

theorem discretePhaseSet_subset_phaseShiftSet (D : ℕ) :
    discretePhaseSet D ⊆ phaseShiftSet := by
  intro θ _
  exact mem_phaseShiftSet θ

/-- The $D$-level discrete phase codebook $\mathcal{F}_D$ has exactly $D$ distinct phase levels. -/
@[simp]
theorem card_discretePhaseFinset (D : ℕ) : (discretePhaseFinset D).card = D := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp [discretePhaseFinset]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  have h_inj : Set.InjOn (discretePhaseAngle D) (Finset.range D) := by
    intro m₁ hm₁ m₂ hm₂ h_eq
    simp only [discretePhaseAngle] at h_eq
    have h1 : 2 * Real.pi * (m₁ : ℝ) = 2 * Real.pi * (m₂ : ℝ) :=
      (div_left_inj₀ hD_pos.ne').mp h_eq
    have h2 : (m₁ : ℝ) = (m₂ : ℝ) := mul_left_cancel₀ (by positivity) h1
    exact Nat.cast_injective h2
  rw [discretePhaseFinset, Finset.card_image_of_injOn h_inj, Finset.card_range]

/-- Nearest-grid quantization for the $D$-level discrete phase codebook $\mathcal{F}_D$: for any
$D \ge 1$ and any continuous target phase $\theta \in \mathbb{R}$, there exist a discrete phase
$\theta_D \in \mathcal{F}_D$ and an integer $k \in \mathbb{Z}$ such that the modulo-$2\pi$
quantization error $\theta^e = (\theta_D + 2\pi k) - \theta$ lies in
$[-\frac{\pi}{D}, \frac{\pi}{D}]$. -/
theorem exists_discretePhase_quantization_error {D : ℕ} (hD : 0 < D) (θ : ℝ) :
    ∃ θ_D ∈ discretePhaseSet D, ∃ k : ℤ,
      (θ_D + 2 * Real.pi * (k : ℝ)) - θ ∈
        Set.Icc (-(Real.pi / (D : ℝ))) (Real.pi / (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let u : ℝ := θ * (D : ℝ) / (2 * Real.pi)
  let n : ℤ := ⌊u + 1 / 2⌋
  have hn_le : (n : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have h_lt_n : u + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  have hD_int_ne : (D : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hD_int_pos : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
  let m_int : ℤ := n % (D : ℤ)
  let k : ℤ := n / (D : ℤ)
  have hm_nonneg : 0 ≤ m_int := Int.emod_nonneg n hD_int_ne
  have hm_lt_int : m_int < (D : ℤ) := Int.emod_lt_of_pos n hD_int_pos
  let m : ℕ := m_int.toNat
  have hm_cast_int : (m : ℤ) = m_int := Int.toNat_of_nonneg hm_nonneg
  have hm_lt : m < D := by
    rw [← Int.ofNat_lt, hm_cast_int]
    exact hm_lt_int
  have hn_decomp : (m : ℝ) + (D : ℝ) * (k : ℝ) = (n : ℝ) := by
    have h_int : m_int + (D : ℤ) * k = n := Int.emod_add_mul_ediv n (D : ℤ)
    have h_real : ((m_int + (D : ℤ) * k : ℤ) : ℝ) = (n : ℝ) := by exact_mod_cast h_int
    rw [← hm_cast_int] at h_real
    push_cast at h_real
    exact h_real
  refine ⟨discretePhaseAngle D m, ⟨m, hm_lt, rfl⟩, k, ?_⟩
  have h_rewrite :
      (discretePhaseAngle D m + 2 * Real.pi * (k : ℝ)) - θ =
        (2 * Real.pi / (D : ℝ)) * ((n : ℝ) - u) := by
    rw [discretePhaseAngle, ← hn_decomp]
    have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
    dsimp [u]
    field_simp [hD_ne, h2pi_ne]
  rw [h_rewrite]
  have h_step_pos : 0 ≤ 2 * Real.pi / (D : ℝ) := by positivity
  constructor
  · have h_low : -(1 / 2 : ℝ) ≤ (n : ℝ) - u := by linarith
    calc
      -(Real.pi / (D : ℝ)) = (2 * Real.pi / (D : ℝ)) * (-(1 / 2 : ℝ)) := by ring
      _ ≤ (2 * Real.pi / (D : ℝ)) * ((n : ℝ) - u) :=
        mul_le_mul_of_nonneg_left h_low h_step_pos
  · have h_high : (n : ℝ) - u ≤ (1 / 2 : ℝ) := by linarith
    calc
      (2 * Real.pi / (D : ℝ)) * ((n : ℝ) - u) ≤ (2 * Real.pi / (D : ℝ)) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left h_high h_step_pos
      _ = Real.pi / (D : ℝ) := by ring

/-! ### Diagonal RIS Reflection Matrix and Hadamard Product -/

/-- The $N \times N$ diagonal RIS phase-shift matrix
$\mathbf{\Theta}(\theta) = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})
\in \mathbb{C}^{N \times N}$. -/
noncomputable def phaseShiftMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ phaseShiftFactor (θ n))

lemma phaseShiftMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    phaseShiftMatrix θ = Matrix.diagonal (fun n ↦ phaseShiftFactor (θ n)) := rfl

@[simp]
lemma phaseShiftMatrix_apply_same {N : ℕ} (θ : Fin N → ℝ) (n : Fin N) :
    phaseShiftMatrix θ n n = phaseShiftFactor (θ n) := by
  simp [phaseShiftMatrix]

@[simp]
lemma phaseShiftMatrix_apply_ne {N : ℕ} (θ : Fin N → ℝ) {m n : Fin N} (h : m ≠ n) :
    phaseShiftMatrix θ m n = 0 := by
  simp [phaseShiftMatrix, h]

@[simp]
lemma phaseShiftMatrix_zero (N : ℕ) :
    phaseShiftMatrix (0 : Fin N → ℝ) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [phaseShiftMatrix]
  · simp [phaseShiftMatrix, h, Matrix.one_apply_ne h]

@[simp]
lemma phaseShiftMatrix_conjTranspose {N : ℕ} (θ : Fin N → ℝ) :
    (phaseShiftMatrix θ)ᴴ = phaseShiftMatrix (-θ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [phaseShiftMatrix, phaseShiftFactor_neg]
  · have hji : j ≠ i := Ne.symm h
    simp [phaseShiftMatrix, h, hji]

@[simp]
lemma phaseShiftMatrix_mul {N : ℕ} (θ₁ θ₂ : Fin N → ℝ) :
    phaseShiftMatrix θ₁ * phaseShiftMatrix θ₂ = phaseShiftMatrix (θ₁ + θ₂) := by
  simp [phaseShiftMatrix, Matrix.diagonal_mul_diagonal, phaseShiftFactor_add]

/-- The RIS diagonal phase-shift matrix $\mathbf{\Theta}(\theta)$ is unitary:
$\mathbf{\Theta}(\theta)^H \mathbf{\Theta}(\theta) = \mathbf{I}_N$. -/
theorem phaseShiftMatrix_conjTranspose_mul_self {N : ℕ} (θ : Fin N → ℝ) :
    (phaseShiftMatrix θ)ᴴ * phaseShiftMatrix θ = 1 := by
  rw [phaseShiftMatrix_conjTranspose, phaseShiftMatrix_mul, neg_add_cancel, phaseShiftMatrix_zero]

/-- The RIS diagonal phase-shift matrix $\mathbf{\Theta}(\theta)$ satisfies
$\mathbf{\Theta}(\theta) \mathbf{\Theta}(\theta)^H = \mathbf{I}_N$. -/
theorem phaseShiftMatrix_mul_conjTranspose_self {N : ℕ} (θ : Fin N → ℝ) :
    phaseShiftMatrix θ * (phaseShiftMatrix θ)ᴴ = 1 := by
  rw [phaseShiftMatrix_conjTranspose, phaseShiftMatrix_mul, add_neg_cancel, phaseShiftMatrix_zero]

/-- Elementwise (Hadamard) product $\mathbf{A} \odot \mathbf{B}$ of two matrices of the same
dimensions, used in `\label{eqn:thetaD}` to factor discrete phase quantization error. -/
def hadamardProd {m n α : Type*} [Mul α] (A B : Matrix m n α) : Matrix m n α :=
  Matrix.of (fun i j ↦ A i j * B i j)

lemma hadamardProd_def {m n α : Type*} [Mul α] (A B : Matrix m n α) :
    hadamardProd A B = Matrix.of (fun i j ↦ A i j * B i j) := rfl

@[simp]
lemma hadamardProd_apply {m n α : Type*} [Mul α] (A B : Matrix m n α) (i : m) (j : n) :
    hadamardProd A B i j = A i j * B i j := rfl

/-- For diagonal matrices, the Hadamard product coincides with the ordinary matrix product and
with the diagonal matrix of the pointwise products. -/
@[simp]
theorem diagonal_hadamardProd_diagonal {n α : Type*} [DecidableEq n] [MulZeroClass α]
    (d₁ d₂ : n → α) :
    hadamardProd (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      Matrix.diagonal (fun i ↦ d₁ i * d₂ i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Hadamard factorization of RIS phase-shift matrices (`\label{eqn:thetaD}`):
$\mathbf{\Theta}(\theta_1) \odot \mathbf{\Theta}(\theta_2)
= \mathbf{\Theta}(\theta_1 + \theta_2)$. -/
@[simp]
theorem phaseShiftMatrix_hadamardProd {N : ℕ} (θ₁ θ₂ : Fin N → ℝ) :
    hadamardProd (phaseShiftMatrix θ₁) (phaseShiftMatrix θ₂) = phaseShiftMatrix (θ₁ + θ₂) := by
  simp only [phaseShiftMatrix, diagonal_hadamardProd_diagonal, ← phaseShiftFactor_add,
    Pi.add_apply]

/-! ### Equivalent Cascaded Channel and Downlink Signal Model -/

/-- The equivalent downlink channel matrix
$\mathbf{h}_k^H = \mathbf{H}_k^H + \mathbf{F}_k^H \mathbf{\Theta} \mathbf{G}
\in \mathbb{C}^{U \times M}$ between an $M$-antenna BS and a $U$-antenna user $k$ via an
$N$-element RIS (`\label{eqn:heq}`). Here `H_herm` represents
$\mathbf{H}_k^H \in \mathbb{C}^{U \times M}$, `F_herm` represents
$\mathbf{F}_k^H \in \mathbb{C}^{U \times N}$, `Θ` represents
$\mathbf{\Theta} \in \mathbb{C}^{N \times N}$, and `G` represents
$\mathbf{G} \in \mathbb{C}^{N \times M}$. -/
def equivChannel {U N M : ℕ}
    (H_herm : Matrix (Fin U) (Fin M) ℂ)
    (F_herm : Matrix (Fin U) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin U) (Fin M) ℂ :=
  H_herm + F_herm * Θ * G

lemma equivChannel_def {U N M : ℕ}
    (H_herm : Matrix (Fin U) (Fin M) ℂ)
    (F_herm : Matrix (Fin U) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) :
    equivChannel H_herm F_herm Θ G = H_herm + F_herm * Θ * G := rfl

/-- When the RIS reflection matrix is zero (no RIS), the equivalent channel reduces to the direct
BS-to-user channel $\mathbf{H}_k^H$. -/
@[simp]
theorem equivChannel_zero_ris {U N M : ℕ}
    (H_herm : Matrix (Fin U) (Fin M) ℂ)
    (F_herm : Matrix (Fin U) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) :
    equivChannel H_herm F_herm 0 G = H_herm := by
  simp [equivChannel]

/-- Entrywise expansion of the equivalent channel matrix when $\mathbf{\Theta} =
\mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$:
$(\mathbf{h}_k^H)_{u,m} = (\mathbf{H}_k^H)_{u,m} + \sum_{n=1}^N (\mathbf{F}_k^H)_{u,n}
e^{j\theta_n} \mathbf{G}_{n,m}$. -/
theorem equivChannel_phaseShiftMatrix_apply {U N M : ℕ}
    (H_herm : Matrix (Fin U) (Fin M) ℂ)
    (F_herm : Matrix (Fin U) (Fin N) ℂ)
    (θ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (u : Fin U) (m : Fin M) :
    equivChannel H_herm F_herm (phaseShiftMatrix θ) G u m =
      H_herm u m + ∑ n : Fin N, F_herm u n * phaseShiftFactor (θ n) * G n m := by
  simp [equivChannel, phaseShiftMatrix, Matrix.mul_apply, Matrix.diagonal_apply]

/-- The downlink transmitted signal vector $\mathbf{x}_k = \sqrt{P_t}\, s_k \in \mathbb{C}^M$ for
user $k$, where $P_t$ is the BS transmit power and $s_k \in \mathbb{C}^M$ is the unit-power
symbol vector. -/
noncomputable def transmittedSignal {M : ℕ} (P_t : ℝ) (s_k : Fin M → ℂ) : Fin M → ℂ :=
  (Real.sqrt P_t : ℂ) • s_k

lemma transmittedSignal_def {M : ℕ} (P_t : ℝ) (s_k : Fin M → ℂ) :
    transmittedSignal P_t s_k = (Real.sqrt P_t : ℂ) • s_k := rfl

@[simp]
lemma transmittedSignal_apply {M : ℕ} (P_t : ℝ) (s_k : Fin M → ℂ) (m : Fin M) :
    transmittedSignal P_t s_k m = (Real.sqrt P_t : ℂ) * s_k m := rfl

/-- The received downlink signal vector
$\mathbf{y}_k = \mathbf{h}_k^H \mathbf{x}_k + \mathbf{z}_k =
(\mathbf{H}_k^H + \mathbf{F}_k^H \mathbf{\Theta} \mathbf{G})\mathbf{x}_k + \mathbf{z}_k
\in \mathbb{C}^U$ at user $k$ (`\label{eqn:hsmpl}`). -/
def receivedSignal {U N M : ℕ}
    (H_herm : Matrix (Fin U) (Fin M) ℂ)
    (F_herm : Matrix (Fin U) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ)
    (x_k : Fin M → ℂ) (z_k : Fin U → ℂ) : Fin U → ℂ :=
  (equivChannel H_herm F_herm Θ G).mulVec x_k + z_k

lemma receivedSignal_def {U N M : ℕ}
    (H_herm : Matrix (Fin U) (Fin M) ℂ)
    (F_herm : Matrix (Fin U) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ)
    (x_k : Fin M → ℂ) (z_k : Fin U → ℂ) :
    receivedSignal H_herm F_herm Θ G x_k z_k =
      (equivChannel H_herm F_herm Θ G).mulVec x_k + z_k := rfl

/-- Decomposition of the received signal (`\label{eqn:hsmpl}`) into the direct BS-to-user signal,
the RIS-reflected signal, and the additive noise vector $\mathbf{z}_k$. -/
theorem receivedSignal_eq_direct_add_reflected_add_noise {U N M : ℕ}
    (H_herm : Matrix (Fin U) (Fin M) ℂ)
    (F_herm : Matrix (Fin U) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ)
    (x_k : Fin M → ℂ) (z_k : Fin U → ℂ) :
    receivedSignal H_herm F_herm Θ G x_k z_k =
      H_herm.mulVec x_k + (F_herm * Θ * G).mulVec x_k + z_k := by
  rw [receivedSignal, equivChannel, Matrix.add_mulVec]

/-- The additive white Gaussian noise covariance matrix
$\mathbf{\Xi}_k = \sigma^2 \mathbf{I}_U \in \mathbb{C}^{U \times U}$ at user $k$. -/
def noiseCovariance (U : ℕ) (σ : ℝ) : Matrix (Fin U) (Fin U) ℂ :=
  ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin U) (Fin U) ℂ)

lemma noiseCovariance_def (U : ℕ) (σ : ℝ) :
    noiseCovariance U σ = ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin U) (Fin U) ℂ) := rfl

@[simp]
lemma noiseCovariance_apply_same {U : ℕ} (σ : ℝ) (u : Fin U) :
    noiseCovariance U σ u u = ((σ ^ 2 : ℝ) : ℂ) := by
  simp [noiseCovariance]

@[simp]
lemma noiseCovariance_apply_ne {U : ℕ} (σ : ℝ) {u₁ u₂ : Fin U} (h : u₁ ≠ u₂) :
    noiseCovariance U σ u₁ u₂ = 0 := by
  simp [noiseCovariance, Matrix.one_apply_ne h]

/-! ### Section II-B: 3-Dimensional Channel Model and Spherical Unit Vectors -/

/-- The 3D spherical unit vector
$\mathbf{r}(\theta, \phi) = (\sin\theta \cos\phi, \sin\theta \sin\phi, \cos\theta)^T
\in \mathbb{R}^3$ (`\label{eqn:rm}`) corresponding to zenith/elevation angle $\theta$ and azimuth
angle $\phi$ for the planar antenna array in Fig. 1b. -/
noncomputable def sphericalUnitVec (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

lemma sphericalUnitVec_def (θ φ : ℝ) :
    sphericalUnitVec θ φ =
      WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := rfl

@[simp]
lemma sphericalUnitVec_zero (θ φ : ℝ) :
    sphericalUnitVec θ φ 0 = Real.sin θ * Real.cos φ := rfl

@[simp]
lemma sphericalUnitVec_one (θ φ : ℝ) :
    sphericalUnitVec θ φ 1 = Real.sin θ * Real.sin φ := rfl

@[simp]
lemma sphericalUnitVec_two (θ φ : ℝ) :
    sphericalUnitVec θ φ 2 = Real.cos θ := rfl

/-- The spherical direction vector $\mathbf{r}(\theta, \phi)$ in `\label{eqn:rm}` has Euclidean
norm equal to $1$ for all elevation and azimuth angles $\theta, \phi \in \mathbb{R}$. -/
@[simp]
theorem norm_sphericalUnitVec (θ φ : ℝ) : ‖sphericalUnitVec θ φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h_sum :
      ∑ i : Fin 3, ‖sphericalUnitVec θ φ i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    simp only [sphericalUnitVec_zero, sphericalUnitVec_one, sphericalUnitVec_two,
      Real.norm_eq_abs, sq_abs]
    have hφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    calc
      (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
        = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = Real.sin θ ^ 2 * 1 + Real.cos θ ^ 2 := by rw [hφ]
      _ = 1 := by linarith
  rw [h_sum, Real.sqrt_one]

theorem inner_sphericalUnitVec_self (θ φ : ℝ) :
    ⟪sphericalUnitVec θ φ, sphericalUnitVec θ φ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sphericalUnitVec, one_pow]

/-- The 3D far-field spatial phase factor
$\exp\left(j \frac{2\pi (\mathbf{r}\cdot\mathbf{d})}{\lambda}\right)$ associated with wavevector
direction $\mathbf{r} \in \mathbb{R}^3$, antenna element location vector
$\mathbf{d} \in \mathbb{R}^3$, and carrier wavelength $\lambda$. -/
noncomputable def spatialPhaseFactor
    (r d : EuclideanSpace ℝ (Fin 3)) (wavelength : ℝ) : ℂ :=
  phaseShiftFactor (2 * Real.pi * ⟪r, d⟫_ℝ / wavelength)

lemma spatialPhaseFactor_def (r d : EuclideanSpace ℝ (Fin 3)) (wavelength : ℝ) :
    spatialPhaseFactor r d wavelength =
      phaseShiftFactor (2 * Real.pi * ⟪r, d⟫_ℝ / wavelength) := rfl

@[simp]
theorem norm_spatialPhaseFactor (r d : EuclideanSpace ℝ (Fin 3)) (wavelength : ℝ) :
    ‖spatialPhaseFactor r d wavelength‖ = 1 :=
  norm_phaseShiftFactor _

/-- The 3D far-field Doppler phase factor
$\exp\left(j \frac{2\pi (\mathbf{r}\cdot\boldsymbol{\nu}) t}{\lambda}\right)$ associated with
wavevector direction $\mathbf{r} \in \mathbb{R}^3$, receiver velocity vector
$\boldsymbol{\nu} \in \mathbb{R}^3$, time $t$, and carrier wavelength $\lambda$. -/
noncomputable def dopplerPhaseFactor
    (r ν : EuclideanSpace ℝ (Fin 3)) (wavelength t : ℝ) : ℂ :=
  phaseShiftFactor (2 * Real.pi * ⟪r, ν⟫_ℝ * t / wavelength)

lemma dopplerPhaseFactor_def (r ν : EuclideanSpace ℝ (Fin 3)) (wavelength t : ℝ) :
    dopplerPhaseFactor r ν wavelength t =
      phaseShiftFactor (2 * Real.pi * ⟪r, ν⟫_ℝ * t / wavelength) := rfl

@[simp]
theorem norm_dopplerPhaseFactor (r ν : EuclideanSpace ℝ (Fin 3)) (wavelength t : ℝ) :
    ‖dopplerPhaseFactor r ν wavelength t‖ = 1 :=
  norm_phaseShiftFactor _

/-- For a stationary node ($\boldsymbol{\nu} = 0$, such as the RIS in `\label{eqn:HFDH3}`), the
Doppler phase factor equals $1$. -/
@[simp]
theorem dopplerPhaseFactor_zero_velocity
    (r : EuclideanSpace ℝ (Fin 3)) (wavelength t : ℝ) :
    dopplerPhaseFactor r 0 wavelength t = 1 := by
  simp [dopplerPhaseFactor]

/-- Three-dimensional far-field channel coefficient with Doppler shift, modeling the BS-to-user
direct link $\mathbf{H}_k^H$ (`\label{eqn:HFD1}`) and the RIS-to-user link $\mathbf{F}_k^H$
(`\label{eqn:H3}`):
$a_{\mathrm{rx}}(\theta_{\mathrm{AOA}}, \phi_{\mathrm{AOA}})^T \boldsymbol{\chi}
a_{\mathrm{tx}}(\theta_{\mathrm{AOD}}, \phi_{\mathrm{AOD}})
\exp(j \frac{2\pi (\mathbf{r}_{\mathrm{tx}}\cdot\mathbf{d}_{\mathrm{tx}})}{\lambda})
\exp(j \frac{2\pi (\mathbf{r}_{\mathrm{rx}}\cdot\mathbf{d}_{\mathrm{rx}})}{\lambda})
\exp(j \frac{2\pi (\mathbf{r}_{\mathrm{tx}}\cdot\boldsymbol{\nu}) t}{\lambda})$. -/
noncomputable def directChannel3D {P : ℕ}
    (a_rx a_tx : Fin P → ℂ)
    (χ : Matrix (Fin P) (Fin P) ℂ)
    (r_tx d_tx r_rx d_rx ν : EuclideanSpace ℝ (Fin 3))
    (wavelength t : ℝ) : ℂ :=
  (dotProduct a_rx (χ.mulVec a_tx)) *
    spatialPhaseFactor r_tx d_tx wavelength *
    spatialPhaseFactor r_rx d_rx wavelength *
    dopplerPhaseFactor r_tx ν wavelength t

lemma directChannel3D_def {P : ℕ}
    (a_rx a_tx : Fin P → ℂ)
    (χ : Matrix (Fin P) (Fin P) ℂ)
    (r_tx d_tx r_rx d_rx ν : EuclideanSpace ℝ (Fin 3))
    (wavelength t : ℝ) :
    directChannel3D a_rx a_tx χ r_tx d_tx r_rx d_rx ν wavelength t =
      (dotProduct a_rx (χ.mulVec a_tx)) *
        spatialPhaseFactor r_tx d_tx wavelength *
        spatialPhaseFactor r_rx d_rx wavelength *
        dopplerPhaseFactor r_tx ν wavelength t := rfl

/-- Three-dimensional far-field BS-to-RIS channel coefficient $\mathbf{G}$ (`\label{eqn:HFDH3}`),
which omits the Doppler factor because both the base station and the RIS are stationary:
$a_R(\theta_{\mathrm{AOA}}^{B,R}, \phi_{\mathrm{AOA}}^{B,R})^T \boldsymbol{\chi}_{B,R}
a_B(\theta_{\mathrm{AOD}}^{B,R}, \phi_{\mathrm{AOD}}^{B,R})
\exp(j \frac{2\pi (\mathbf{r}_{B,R}\cdot\mathbf{d}_{B,R})}{\lambda})
\exp(j \frac{2\pi (\mathbf{r}_{R,B}\cdot\mathbf{d}_{R,B})}{\lambda})$. -/
noncomputable def bsToRisChannel3D {P : ℕ}
    (a_R a_B : Fin P → ℂ)
    (χ_BR : Matrix (Fin P) (Fin P) ℂ)
    (r_BR d_BR r_RB d_RB : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ) : ℂ :=
  (dotProduct a_R (χ_BR.mulVec a_B)) *
    spatialPhaseFactor r_BR d_BR wavelength *
    spatialPhaseFactor r_RB d_RB wavelength

lemma bsToRisChannel3D_def {P : ℕ}
    (a_R a_B : Fin P → ℂ)
    (χ_BR : Matrix (Fin P) (Fin P) ℂ)
    (r_BR d_BR r_RB d_RB : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ) :
    bsToRisChannel3D a_R a_B χ_BR r_BR d_BR r_RB d_RB wavelength =
      (dotProduct a_R (χ_BR.mulVec a_B)) *
        spatialPhaseFactor r_BR d_BR wavelength *
        spatialPhaseFactor r_RB d_RB wavelength := rfl

/-- Three-dimensional far-field RIS-to-user channel coefficient $\mathbf{F}_k^H$
(`\label{eqn:H3}`). -/
noncomputable def risToUserChannel3D {P : ℕ}
    (a_u a_R : Fin P → ℂ)
    (χ_Rk : Matrix (Fin P) (Fin P) ℂ)
    (r_Rk d_Rk r_kR d_kR ν_Rk : EuclideanSpace ℝ (Fin 3))
    (wavelength t : ℝ) : ℂ :=
  directChannel3D a_u a_R χ_Rk r_Rk d_Rk r_kR d_kR ν_Rk wavelength t

lemma risToUserChannel3D_def {P : ℕ}
    (a_u a_R : Fin P → ℂ)
    (χ_Rk : Matrix (Fin P) (Fin P) ℂ)
    (r_Rk d_Rk r_kR d_kR ν_Rk : EuclideanSpace ℝ (Fin 3))
    (wavelength t : ℝ) :
    risToUserChannel3D a_u a_R χ_Rk r_Rk d_Rk r_kR d_kR ν_Rk wavelength t =
      directChannel3D a_u a_R χ_Rk r_Rk d_Rk r_kR d_kR ν_Rk wavelength t := rfl

/-- The stationary BS-to-RIS channel (`\label{eqn:HFDH3}`) coincides with the general 3D Doppler
channel model (`\label{eqn:HFD1}`) evaluated at zero velocity $\boldsymbol{\nu} = 0$. -/
@[simp]
theorem directChannel3D_zero_velocity {P : ℕ}
    (a_R a_B : Fin P → ℂ)
    (χ_BR : Matrix (Fin P) (Fin P) ℂ)
    (r_BR d_BR r_RB d_RB : EuclideanSpace ℝ (Fin 3))
    (wavelength t : ℝ) :
    directChannel3D a_R a_B χ_BR r_BR d_BR r_RB d_RB 0 wavelength t =
      bsToRisChannel3D a_R a_B χ_BR r_BR d_BR r_RB d_RB wavelength := by
  simp [directChannel3D, bsToRisChannel3D]

/-- Spatial and Doppler propagation phases preserve the complex modulus of the 3D far-field
channel coefficient (`\label{eqn:HFD1}`, `\label{eqn:H3}`). -/
@[simp]
theorem norm_directChannel3D {P : ℕ}
    (a_rx a_tx : Fin P → ℂ)
    (χ : Matrix (Fin P) (Fin P) ℂ)
    (r_tx d_tx r_rx d_rx ν : EuclideanSpace ℝ (Fin 3))
    (wavelength t : ℝ) :
    ‖directChannel3D a_rx a_tx χ r_tx d_tx r_rx d_rx ν wavelength t‖ =
      ‖dotProduct a_rx (χ.mulVec a_tx)‖ := by
  simp [directChannel3D]

/-- Spatial propagation phases preserve the complex modulus of the stationary BS-to-RIS channel
coefficient (`\label{eqn:HFDH3}`). -/
@[simp]
theorem norm_bsToRisChannel3D {P : ℕ}
    (a_R a_B : Fin P → ℂ)
    (χ_BR : Matrix (Fin P) (Fin P) ℂ)
    (r_BR d_BR r_RB d_RB : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ) :
    ‖bsToRisChannel3D a_R a_B χ_BR r_BR d_BR r_RB d_RB wavelength‖ =
      ‖dotProduct a_R (χ_BR.mulVec a_B)‖ := by
  simp [bsToRisChannel3D]

/-- Under the passive RIS element constraint $\|a_R\| \le 1$ (zero additional antenna gain,
Section II-B) on a single-polarization ray ($P = 1$), the magnitude of the BS-to-RIS channel
coefficient is bounded above by $\|\chi_{B,R}\| \|a_B\|$. -/
theorem norm_bsToRisChannel3D_le_of_passive
    (a_R a_B : Fin 1 → ℂ)
    (χ_BR : Matrix (Fin 1) (Fin 1) ℂ)
    (r_BR d_BR r_RB d_RB : EuclideanSpace ℝ (Fin 3))
    (wavelength : ℝ)
    (h_passive : ‖a_R 0‖ ≤ 1) :
    ‖bsToRisChannel3D a_R a_B χ_BR r_BR d_BR r_RB d_RB wavelength‖ ≤
      ‖χ_BR 0 0‖ * ‖a_B 0‖ := by
  rw [norm_bsToRisChannel3D]
  simp only [dotProduct, mulVec, Fin.sum_univ_one, norm_mul]
  calc
    ‖a_R 0‖ * (‖χ_BR 0 0‖ * ‖a_B 0‖) ≤ 1 * (‖χ_BR 0 0‖ * ‖a_B 0‖) :=
      mul_le_mul_of_nonneg_right h_passive (by positivity)
    _ = ‖χ_BR 0 0‖ * ‖a_B 0‖ := one_mul _

/-! ### Section IV Table I: 3GPP Urban Macro Simulation Calibration Parameters -/

/-- System-level simulation parameters for the 3GPP Urban Macro (UMa) RIS-assisted cellular
network evaluation from Table I (`\label{tab:simp}`). -/
structure SimulationParams where
  /-- Carrier frequency in Hz. -/
  carrierFreqHz : ℝ
  /-- System bandwidth in Hz. -/
  bandwidthHz : ℝ
  /-- Number of users dropped per sector. -/
  usersPerSector : ℕ
  /-- Base station transmit power $P_t$ in dBm. -/
  bsTransmitPowerDbm : ℝ
  /-- Number of RIS units deployed per sector. -/
  risPerSector : ℕ
  /-- Number of BS antenna elements $M$. -/
  bsAntennaElements : ℕ
  /-- Number of user antenna elements $U$. -/
  userAntennaElements : ℕ
  /-- Number of RIS antenna elements $N$. -/
  risAntennaElements : ℕ
  /-- Thermal noise power spectral density in dBm/Hz. -/
  thermalNoiseDbmPerHz : ℝ

/-- Concrete instantiation of `SimulationParams` with the exact numerical values from Table I
(`\label{tab:simp}`): 2 GHz carrier, 10 MHz bandwidth, 10 users/sector, $P_t = 43$ dBm,
1 RIS/sector, $M = 10 \times 2 \times 2 = 40$ BS antenna elements, $U = 1$ user antenna element,
$N = 16 \times 16 = 256$ RIS antenna elements, and $-174$ dBm/Hz thermal noise density. -/
def table1SimulationParams : SimulationParams where
  carrierFreqHz := 2e9
  bandwidthHz := 1e7
  usersPerSector := 10
  bsTransmitPowerDbm := 43
  risPerSector := 1
  bsAntennaElements := 40
  userAntennaElements := 1
  risAntennaElements := 256
  thermalNoiseDbmPerHz := -174

@[simp]
lemma table1SimulationParams_bsAntennaElements :
    table1SimulationParams.bsAntennaElements = 10 * 2 * 2 := rfl

@[simp]
lemma table1SimulationParams_risAntennaElements :
    table1SimulationParams.risAntennaElements = 16 * 16 := rfl

@[simp]
lemma table1SimulationParams_userAntennaElements :
    table1SimulationParams.userAntennaElements = 1 := rfl

@[simp]
lemma table1SimulationParams_risPerSector :
    table1SimulationParams.risPerSector = 1 := rfl

end Papers.arxiv_2210_03948
