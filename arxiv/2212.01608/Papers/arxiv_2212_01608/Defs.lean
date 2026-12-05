module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, Sauvik Sen,
   "Refractive index profiles for a $\mathcal{PT}$-symmetric optical structure",
   arXiv:2212.01608 (v1), https://arxiv.org/abs/2212.01608, DOI:
   https://doi.org/10.1142/S0217732324500822. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Definitions for $\mathcal{PT}$-Symmetric Supersymmetric Optical Refractive Index Profiles

Core differential operators, supersymmetric quantum-mechanical structures, and optical refractive
index profiles for Bijan Bagchi, Rahul Ghosh, and Sauvik Sen, *Refractive index profiles for a
$\mathcal{PT}$-symmetric optical structure* (`arXiv:2212.01608v1`).

## Main declarations

* `Papers.arxiv_2212_01608.scalarHelmholtz2DOp`,
  `Papers.arxiv_2212_01608.oneWayHelmholtzModeOp`,
  `Papers.arxiv_2212_01608.binomialSqrtQuadPoly`, `Papers.arxiv_2212_01608.momentumOpX`,
  `Papers.arxiv_2212_01608.nonparaxialEnvelopeRhs`,
  `Papers.arxiv_2212_01608.gupSchrodingerRhs`,
  `Papers.arxiv_2212_01608.dimensionlessGupTau0`: Section 1 two-dimensional Helmholtz,
  fourth-order non-paraxial envelope, and generalized-uncertainty-principle (GUP) operators.
* `Papers.arxiv_2212_01608.parityOp`, `Papers.arxiv_2212_01608.timeReversalOp`,
  `Papers.arxiv_2212_01608.ptOp`, `Papers.arxiv_2212_01608.IsPTSymmetric`: parity $\mathcal{P}$,
  time-reversal $\mathcal{T}$, and optical $\mathcal{PT}$-symmetry $n(z) = \overline{n(-z)}$.
* `Papers.arxiv_2212_01608.helmholtz1DOp`, `Papers.arxiv_2212_01608.schrodinger1DOp`,
  `Papers.arxiv_2212_01608.opticalPotential`: Section 2 longitudinal scalar Helmholtz and
  stationary Schrödinger operators linked by $V^{(+)}(z) = \varepsilon - k^2 (n(z)/n_0)^2$.
* `Papers.arxiv_2212_01608.susyOp`, `Papers.arxiv_2212_01608.susyPartnerOp`,
  `Papers.arxiv_2212_01608.superchargeQ`, `Papers.arxiv_2212_01608.superchargeQPartner`,
  `Papers.arxiv_2212_01608.susyGradedHamiltonian`,
  `Papers.arxiv_2212_01608.partnerPotentialPlus`,
  `Papers.arxiv_2212_01608.partnerPotentialMinus`,
  `Papers.arxiv_2212_01608.partnerHamiltonianPlus`,
  `Papers.arxiv_2212_01608.partnerHamiltonianMinus`, `Papers.arxiv_2212_01608.susyGroundState`,
  `Papers.arxiv_2212_01608.complexSuperpotential`: Section 2–3 supersymmetric algebra, Riccati
  partner potentials, ground state, and complex superpotential decomposition $W = f + ig$.
* `Papers.arxiv_2212_01608.planeWaveIndexPlus`,
  `Papers.arxiv_2212_01608.planeWaveSuperpotential`,
  `Papers.arxiv_2212_01608.planeWavePotentialMinusRepaired`,
  `Papers.arxiv_2212_01608.planeWaveIndexMinus`,
  `Papers.arxiv_2212_01608.bichromaticIndexPlus`,
  `Papers.arxiv_2212_01608.bichromaticSuperpotential`,
  `Papers.arxiv_2212_01608.bichromaticIndexMinus`: Section 3.1 and Section 3.2 periodic
  $\mathcal{PT}$-symmetric refractive index distributions and supersymmetric partners.

## Source correspondence

* Section 1 (`Main.tex:103-170`): , , ,
  , , , , ,
  , , and $\mathcal{P}$, $\mathcal{T}$ actions (`Main.tex:168`).
* Section 2 (`Main.tex:172-230`): , ,
  , , , supercharges (`Main.tex:196-206`),
  ground state (`Main.tex:222-225`), and intertwining relations (`Main.tex:226-227`).
* Section 3 (`Main.tex:233-392`): , , ,
  , , , ,
  , , , and superpartner profiles
  (`Main.tex:303, 389`).

## Formalization Notes

Two minor equation-level typographical discrepancies in `arXiv:2212.01608v1` are recorded alongside
both their literal forms (for counterexample verification) and their repaired forms:
1. In  (`Main.tex:300-301`), the printed formula for $V^{(-)}$ includes an
   extraneous $+1$ inside the prefactor $\gamma(\cdots)$, shifting $V^{(-)}$ by $+\gamma =
   \beta^2 v_0^2 / 4$ relative to $W^2 - W' + \lambda$; downstream $n^{(-)}(z)$ (`Main.tex:303`)
   and  (`Main.tex:305`) are unaffected.
2. In  (`Main.tex:366`), the printed right-hand side writes
   $\varepsilon - \lambda - (W^2 - W')$ instead of the upper-partner sign
   $\varepsilon - \lambda - (W^2 + W')$, whereas the immediately following real/imaginary system
   (`Main.tex:371-376`) and superpartner derivation (`Main.tex:380-391`) use $W^2 + W'$.
-/

public section

namespace Papers.arxiv_2212_01608

/-! ### Section 1: 2D Scalar Helmholtz, Non-Paraxial Envelope, and GUP Operators -/

/-- Partial derivative with respect to the first (transverse $x$) coordinate of a complex field on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def partialX (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun x ↦ F (x, p.2)) p.1

@[simp]
theorem partialX_apply (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX F p = deriv (fun x ↦ F (x, p.2)) p.1 := by rfl

/-- Partial derivative with respect to the second (longitudinal $z$ or temporal $t$) coordinate of
a complex field on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def partialZ (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun z ↦ F (p.1, z)) p.2

@[simp]
theorem partialZ_apply (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialZ F p = deriv (fun z ↦ F (p.1, z)) p.2 := by rfl

/-- Temporal partial derivative $\partial_t \phi(x, t)$ for an envelope field $\phi(x, t)$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def partialT (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun t ↦ φ (p.1, t)) p.2

@[simp]
theorem partialT_apply (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialT φ p = deriv (fun t ↦ φ (p.1, t)) p.2 := by rfl

/-- Two-dimensional scalar Helmholtz operator $(\partial_z^2 + \partial_x^2 + k^2)\mathcal{E}(x, z)$
with wave number $k \in \mathbb{R}$. -/
noncomputable def scalarHelmholtz2DOp (k : ℝ) (E : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialZ (partialZ E) p + partialX (partialX E) p + (k : ℂ) ^ 2 * E p

@[simp]
theorem scalarHelmholtz2DOp_apply (k : ℝ) (E : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    scalarHelmholtz2DOp k E p =
      partialZ (partialZ E) p + partialX (partialX E) p + (k : ℂ) ^ 2 * E p := by rfl

/-- Longitudinal Helmholtz wave-number symbol $\sqrt{k^2 - k_x^2}$ on a transverse Fourier mode
$e^{i k_x x}$. -/
noncomputable def transverseHelmholtzSymbol (k kx : ℝ) : ℝ :=
  Real.sqrt (k ^ 2 - kx ^ 2)

@[simp]
theorem transverseHelmholtzSymbol_apply (k kx : ℝ) :
    transverseHelmholtzSymbol k kx = Real.sqrt (k ^ 2 - kx ^ 2) := by rfl

/-- Factorized one-way Helmholtz mode operator $(i \partial_z + \sqrt{k^2 - k_x^2}) w(z)$ acting on
the longitudinal profile $w : \mathbb{R} \to \mathbb{C}$ of a transverse mode $e^{i k_x x} w(z)$. -/
noncomputable def oneWayHelmholtzModeOp (k kx : ℝ) (w : ℝ → ℂ) (z : ℝ) : ℂ :=
  Complex.I * deriv w z + (transverseHelmholtzSymbol k kx : ℂ) * w z

@[simp]
theorem oneWayHelmholtzModeOp_apply (k kx : ℝ) (w : ℝ → ℂ) (z : ℝ) :
    oneWayHelmholtzModeOp k kx w z =
      Complex.I * deriv w z + (transverseHelmholtzSymbol k kx : ℂ) * w z := by rfl

/-- Complementary one-way Helmholtz mode factor $(i \partial_z - \sqrt{k^2 - k_x^2}) w(z)$ whose
composition with `oneWayHelmholtzModeOp` yields $-(\partial_z^2 + k^2 - k_x^2) w(z)$. -/
noncomputable def oneWayHelmholtzConjModeOp (k kx : ℝ) (w : ℝ → ℂ) (z : ℝ) : ℂ :=
  Complex.I * deriv w z - (transverseHelmholtzSymbol k kx : ℂ) * w z

@[simp]
theorem oneWayHelmholtzConjModeOp_apply (k kx : ℝ) (w : ℝ → ℂ) (z : ℝ) :
    oneWayHelmholtzConjModeOp k kx w z =
      Complex.I * deriv w z - (transverseHelmholtzSymbol k kx : ℂ) * w z := by rfl

/-- Second-degree binomial Taylor polynomial $1 + \frac{1}{2} u - \frac{1}{8} u^2$ for
$(1 + u)^{1/2}$ around $u = 0$. -/
noncomputable def binomialSqrtQuadPoly (u : ℝ) : ℝ :=
  1 + u / 2 - u ^ 2 / 8

@[simp]
theorem binomialSqrtQuadPoly_apply (u : ℝ) :
    binomialSqrtQuadPoly u = 1 + u / 2 - u ^ 2 / 8 := by rfl

/-- Right-hand side $-\frac{1}{2k}\partial_x^2 \phi + \frac{1}{8k^3}\partial_x^4 \phi$ of the
fourth-order truncated non-paraxial envelope equation $\frac{i}{c}\partial_t \phi = \cdots$. -/
noncomputable def nonparaxialEnvelopeRhs (k : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -(1 / (2 * (k : ℂ))) * partialX (partialX φ) p +
    (1 / (8 * (k : ℂ) ^ 3)) * (partialX^[4] φ) p

@[simp]
theorem nonparaxialEnvelopeRhs_apply (k : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    nonparaxialEnvelopeRhs k φ p =
      -(1 / (2 * (k : ℂ))) * partialX (partialX φ) p +
        (1 / (8 * (k : ℂ) ^ 3)) * (partialX^[4] φ) p := by rfl

/-- Transverse quantum momentum operator $\hat{p} \phi = -i \hbar \partial_x \phi$ acting on
two-variable wavefunctions $\phi(x, t)$. -/
noncomputable def momentumOpX (ħ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -Complex.I * (ħ : ℂ) * partialX φ p

@[simp]
theorem momentumOpX_apply (ħ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    momentumOpX ħ φ p = -Complex.I * (ħ : ℂ) * partialX φ p := by rfl

/-- Right-hand side
$\frac{c}{2k}\frac{\hat{p}^2}{\hbar}\phi + \frac{c}{8k^3}\frac{\hat{p}^4}{\hbar^3}\phi$ of the
momentum-space fourth-order non-paraxial envelope equation. -/
noncomputable def nonparaxialMomentumRhs (c k ħ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((c : ℂ) / (2 * (k : ℂ))) * (((momentumOpX ħ)^[2] φ) p / (ħ : ℂ)) +
    ((c : ℂ) / (8 * (k : ℂ) ^ 3)) * (((momentumOpX ħ)^[4] φ) p / (ħ : ℂ) ^ 3)

@[simp]
theorem nonparaxialMomentumRhs_apply (c k ħ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    nonparaxialMomentumRhs c k ħ φ p =
      ((c : ℂ) / (2 * (k : ℂ))) * (((momentumOpX ħ)^[2] φ) p / (ħ : ℂ)) +
        ((c : ℂ) / (8 * (k : ℂ) ^ 3)) * (((momentumOpX ħ)^[4] φ) p / (ħ : ℂ) ^ 3) := by rfl

/-- Right-hand side $\frac{\hat{p}^2}{2m}\psi + \frac{\tau \hat{p}^4}{3m}\psi$ of the fourth-order
generalized-uncertainty-principle (GUP) Schrödinger equation $i\hbar\partial_t \psi = \cdots$. -/
noncomputable def gupSchrodingerRhs (m τ ħ : ℝ) (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (((momentumOpX ħ)^[2] ψ) p) / (2 * (m : ℂ)) +
    ((τ : ℂ) * (((momentumOpX ħ)^[4] ψ) p)) / (3 * (m : ℂ))

@[simp]
theorem gupSchrodingerRhs_apply (m τ ħ : ℝ) (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    gupSchrodingerRhs m τ ħ ψ p =
      (((momentumOpX ħ)^[2] ψ) p) / (2 * (m : ℂ)) +
        ((τ : ℂ) * (((momentumOpX ħ)^[4] ψ) p)) / (3 * (m : ℂ)) := by rfl

/-- Reduced wavelength $\bar{\lambda} = \lambda / (2\pi)$ associated to wavelength $\lambda$. -/
noncomputable def reducedWavelength (lam : ℝ) : ℝ :=
  lam / (2 * Real.pi)

@[simp]
theorem reducedWavelength_apply (lam : ℝ) :
    reducedWavelength lam = lam / (2 * Real.pi) := by rfl

/-- Dimensionless GUP deformation parameter $\tau_0 = \frac{\hbar c^3}{G}\tau$. -/
noncomputable def dimensionlessGupTau0 (ħ c G τ : ℝ) : ℝ :=
  (ħ * c ^ 3 / G) * τ

@[simp]
theorem dimensionlessGupTau0_apply (ħ c G τ : ℝ) :
    dimensionlessGupTau0 ħ c G τ = (ħ * c ^ 3 / G) * τ := by rfl

/-- One-dimensional momentum operator $\hat{p}\psi(x) = -i\hbar \psi'(x)$ on functions
$\mathbb{R} \to \mathbb{C}$. -/
noncomputable def momentumOp1D (ħ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * (ħ : ℂ) * deriv ψ x

@[simp]
theorem momentumOp1D_apply (ħ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    momentumOp1D ħ ψ x = -Complex.I * (ħ : ℂ) * deriv ψ x := by rfl

/-- Spatial parity reflection operator $(\mathcal{P}\psi)(x) = \psi(-x)$ on one-dimensional complex
profiles. -/
def parityOp (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ψ (-x)

@[simp]
theorem parityOp_apply (ψ : ℝ → ℂ) (x : ℝ) :
    parityOp ψ x = ψ (-x) := by rfl

/-- Antiunitary time-reversal operator $(\mathcal{T}\psi)(x) = \overline{\psi(x)}$ on
one-dimensional complex profiles. -/
def timeReversalOp (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  starRingEnd ℂ (ψ x)

@[simp]
theorem timeReversalOp_apply (ψ : ℝ → ℂ) (x : ℝ) :
    timeReversalOp ψ x = starRingEnd ℂ (ψ x) := by rfl

/-- Combined parity-time operator $(\mathcal{PT}\psi)(z) = \overline{\psi(-z)}$ on one-dimensional
complex profiles. -/
def ptOp (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  starRingEnd ℂ (ψ (-z))

@[simp]
theorem ptOp_apply (ψ : ℝ → ℂ) (z : ℝ) :
    ptOp ψ z = starRingEnd ℂ (ψ (-z)) := by rfl

/-- Optical $\mathcal{PT}$-symmetry condition $n(z) = \overline{n(-z)}$ for a complex refractive
index distribution $n : \mathbb{R} \to \mathbb{C}$. -/
def IsPTSymmetric (n : ℝ → ℂ) : Prop :=
  ∀ z : ℝ, n z = starRingEnd ℂ (n (-z))

@[simp]
theorem isPTSymmetric_iff (n : ℝ → ℂ) :
    IsPTSymmetric n ↔ ∀ z : ℝ, n z = starRingEnd ℂ (n (-z)) := by rfl

/-! ### Section 2 & 3.0: Longitudinal Helmholtz, Stationary Schrödinger, and SUSY Operators -/

/-- One-dimensional non-paraxial longitudinal scalar Helmholtz operator
$\frac{d^2\mathcal{E}}{dz^2} + k^2 \left(\frac{n(z)}{n_0}\right)^2 \mathcal{E}(z)$. -/
noncomputable def helmholtz1DOp (k n₀ : ℝ) (n E : ℝ → ℂ) (z : ℝ) : ℂ :=
  deriv (deriv E) z + (k : ℂ) ^ 2 * (n z / (n₀ : ℂ)) ^ 2 * E z

@[simp]
theorem helmholtz1DOp_apply (k n₀ : ℝ) (n E : ℝ → ℂ) (z : ℝ) :
    helmholtz1DOp k n₀ n E z =
      deriv (deriv E) z + (k : ℂ) ^ 2 * (n z / (n₀ : ℂ)) ^ 2 * E z := by rfl

/-- Dimensionless stationary one-dimensional Schrödinger operator
$-\frac{d^2\psi}{dz^2} + (V(z) - \varepsilon)\psi(z)$ at incident energy scale $\varepsilon \in
\mathbb{R}$. -/
noncomputable def schrodinger1DOp (ε : ℝ) (V ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  -deriv (deriv ψ) z + (V z - (ε : ℂ)) * ψ z

@[simp]
theorem schrodinger1DOp_apply (ε : ℝ) (V ψ : ℝ → ℂ) (z : ℝ) :
    schrodinger1DOp ε V ψ z = -deriv (deriv ψ) z + (V z - (ε : ℂ)) * ψ z := by rfl

/-- Complex optical Schrödinger potential
$V(z) = \varepsilon - k^2 \left(\frac{n(z)}{n_0}\right)^2$ associated to a longitudinal refractive
index profile $n(z)$ with background index $n_0$. -/
noncomputable def opticalPotential (ε k n₀ : ℝ) (n : ℝ → ℂ) (z : ℝ) : ℂ :=
  (ε : ℂ) - (k : ℂ) ^ 2 * (n z / (n₀ : ℂ)) ^ 2

@[simp]
theorem opticalPotential_apply (ε k n₀ : ℝ) (n : ℝ → ℂ) (z : ℝ) :
    opticalPotential ε k n₀ n z = (ε : ℂ) - (k : ℂ) ^ 2 * (n z / (n₀ : ℂ)) ^ 2 := by rfl

/-- First Pauli matrix $\sigma_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ constructed from
the canonical `TauCeti.pauli` map. -/
noncomputable def pauliSigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

theorem pauliSigma1_def : pauliSigma1 = TauCeti.pauli ![1, 0, 0] := by rfl

/-- Second Pauli matrix $\sigma_2 = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ constructed from
the canonical `TauCeti.pauli` map. -/
noncomputable def pauliSigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

theorem pauliSigma2_def : pauliSigma2 = TauCeti.pauli ![0, 1, 0] := by rfl

/-- Raising Pauli ladder matrix $\sigma_+ = \frac{1}{2}(\sigma_1 + i\sigma_2)$. -/
noncomputable def pauliSigmaPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • (pauliSigma1 + Complex.I • pauliSigma2)

theorem pauliSigmaPlus_def :
    pauliSigmaPlus = (2⁻¹ : ℂ) • (pauliSigma1 + Complex.I • pauliSigma2) := by rfl

/-- Lowering Pauli ladder matrix $\sigma_- = \frac{1}{2}(\sigma_1 - i\sigma_2)$. -/
noncomputable def pauliSigmaMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • (pauliSigma1 - Complex.I • pauliSigma2)

theorem pauliSigmaMinus_def :
    pauliSigmaMinus = (2⁻¹ : ℂ) • (pauliSigma1 - Complex.I • pauliSigma2) := by rfl

/-- First-order supersymmetric intertwining operator $\mathcal{O}\psi(z) = \psi'(z) + W(z)\psi(z)$
associated to a complex superpotential $W : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def susyOp (W ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  deriv ψ z + W z * ψ z

@[simp]
theorem susyOp_apply (W ψ : ℝ → ℂ) (z : ℝ) :
    susyOp W ψ z = deriv ψ z + W z * ψ z := by rfl

/-- Partner first-order supersymmetric operator $\mathcal{O}^\dagger \psi(z) = -\psi'(z) +
W(z)\psi(z)$ associated to a complex superpotential $W : \mathbb{R} \to \mathbb{C}$ (without
complex conjugation of $W$ in the non-Hermitian analytic continuation). -/
noncomputable def susyPartnerOp (W ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  -deriv ψ z + W z * ψ z

@[simp]
theorem susyPartnerOp_apply (W ψ : ℝ → ℂ) (z : ℝ) :
    susyPartnerOp W ψ z = -deriv ψ z + W z * ψ z := by rfl

/-- Action $(A \otimes M)\Psi$ of a scalar operator $A : (\mathbb{R} \to \mathbb{C}) \to
(\mathbb{R} \to \mathbb{C})$ tensored with a $2 \times 2$ complex matrix $M$ on two-component
spinor wavefunctions $\Psi : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$. -/
def tensorScalarMatrixOp (A : (ℝ → ℂ) → (ℝ → ℂ)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (Ψ : ℝ → Fin 2 → ℂ) (z : ℝ) (i : Fin 2) : ℂ :=
  ∑ j : Fin 2, M i j * A (fun z' ↦ Ψ z' j) z

@[simp]
theorem tensorScalarMatrixOp_apply (A : (ℝ → ℂ) → (ℝ → ℂ)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (Ψ : ℝ → Fin 2 → ℂ) (z : ℝ) (i : Fin 2) :
    tensorScalarMatrixOp A M Ψ z i = ∑ j : Fin 2, M i j * A (fun z' ↦ Ψ z' j) z := by rfl

/-- Odd supercharge $Q = \mathcal{O} \otimes \sigma_-$ acting on two-component spinor wavefunctions
$\Psi : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$. -/
noncomputable def superchargeQ (W : ℝ → ℂ) : (ℝ → Fin 2 → ℂ) → (ℝ → Fin 2 → ℂ) :=
  tensorScalarMatrixOp (susyOp W) pauliSigmaMinus

@[simp]
theorem superchargeQ_apply (W : ℝ → ℂ) (Ψ : ℝ → Fin 2 → ℂ) (z : ℝ) (i : Fin 2) :
    superchargeQ W Ψ z i = tensorScalarMatrixOp (susyOp W) pauliSigmaMinus Ψ z i := by rfl

/-- Partner odd supercharge $Q^\dagger = \mathcal{O}^\dagger \otimes \sigma_+$ acting on
two-component spinor wavefunctions $\Psi : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$. -/
noncomputable def superchargeQPartner (W : ℝ → ℂ) : (ℝ → Fin 2 → ℂ) → (ℝ → Fin 2 → ℂ) :=
  tensorScalarMatrixOp (susyPartnerOp W) pauliSigmaPlus

@[simp]
theorem superchargeQPartner_apply (W : ℝ → ℂ) (Ψ : ℝ → Fin 2 → ℂ) (z : ℝ) (i : Fin 2) :
    superchargeQPartner W Ψ z i =
      tensorScalarMatrixOp (susyPartnerOp W) pauliSigmaPlus Ψ z i := by rfl

/-- Supersymmetric graded Hamiltonian $\mathcal{H} = \{Q, Q^\dagger\} = Q Q^\dagger + Q^\dagger Q$
acting on two-component spinor wavefunctions. -/
noncomputable def susyGradedHamiltonian (W : ℝ → ℂ) (Ψ : ℝ → Fin 2 → ℂ)
    (z : ℝ) (i : Fin 2) : ℂ :=
  superchargeQ W (superchargeQPartner W Ψ) z i +
    superchargeQPartner W (superchargeQ W Ψ) z i

@[simp]
theorem susyGradedHamiltonian_apply (W : ℝ → ℂ) (Ψ : ℝ → Fin 2 → ℂ) (z : ℝ) (i : Fin 2) :
    susyGradedHamiltonian W Ψ z i =
      superchargeQ W (superchargeQPartner W Ψ) z i +
        superchargeQPartner W (superchargeQ W Ψ) z i := by rfl

/-- Positive supersymmetric Riccati partner potential $V^{(+)}(z) = W(z)^2 + W'(z) + \Lambda$ at
cutoff energy $\Lambda \in \mathbb{R}$. -/
noncomputable def partnerPotentialPlus (Λ : ℝ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  W z ^ 2 + deriv W z + (Λ : ℂ)

@[simp]
theorem partnerPotentialPlus_apply (Λ : ℝ) (W : ℝ → ℂ) (z : ℝ) :
    partnerPotentialPlus Λ W z = W z ^ 2 + deriv W z + (Λ : ℂ) := by rfl

/-- Negative supersymmetric Riccati partner potential $V^{(-)}(z) = W(z)^2 - W'(z) + \Lambda$ at
cutoff energy $\Lambda \in \mathbb{R}$. -/
noncomputable def partnerPotentialMinus (Λ : ℝ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  W z ^ 2 - deriv W z + (Λ : ℂ)

@[simp]
theorem partnerPotentialMinus_apply (Λ : ℝ) (W : ℝ → ℂ) (z : ℝ) :
    partnerPotentialMinus Λ W z = W z ^ 2 - deriv W z + (Λ : ℂ) := by rfl

/-- Positive partner Schrödinger Hamiltonian $\mathcal{H}^{(+)} = -\partial_z^2 + V^{(+)}(z) -
\Lambda$. -/
noncomputable def partnerHamiltonianPlus (Λ : ℝ) (W ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  -deriv (deriv ψ) z + (partnerPotentialPlus Λ W z - (Λ : ℂ)) * ψ z

@[simp]
theorem partnerHamiltonianPlus_apply (Λ : ℝ) (W ψ : ℝ → ℂ) (z : ℝ) :
    partnerHamiltonianPlus Λ W ψ z =
      -deriv (deriv ψ) z + (partnerPotentialPlus Λ W z - (Λ : ℂ)) * ψ z := by rfl

/-- Negative partner Schrödinger Hamiltonian $\mathcal{H}^{(-)} = -\partial_z^2 + V^{(-)}(z) -
\Lambda$. -/
noncomputable def partnerHamiltonianMinus (Λ : ℝ) (W ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  -deriv (deriv ψ) z + (partnerPotentialMinus Λ W z - (Λ : ℂ)) * ψ z

@[simp]
theorem partnerHamiltonianMinus_apply (Λ : ℝ) (W ψ : ℝ → ℂ) (z : ℝ) :
    partnerHamiltonianMinus Λ W ψ z =
      -deriv (deriv ψ) z + (partnerPotentialMinus Λ W z - (Λ : ℂ)) * ψ z := by rfl

/-- Zero-mode ground-state wavefunction $\psi_0(z) = c_0 \exp\left(-\int_0^z W(t)\,dt\right)$
annihilated by $\mathcal{O} = \partial_z + W(z)$. -/
noncomputable def susyGroundState (W : ℝ → ℂ) (c₀ : ℂ) (z : ℝ) : ℂ :=
  c₀ * Complex.exp (-∫ t in (0 : ℝ)..z, W t)

@[simp]
theorem susyGroundState_apply (W : ℝ → ℂ) (c₀ : ℂ) (z : ℝ) :
    susyGroundState W c₀ z = c₀ * Complex.exp (-∫ t in (0 : ℝ)..z, W t) := by rfl

/-- Complex decomposition $W(z) = f(z) + i g(z)$ of a superpotential into real-valued components
$f, g : \mathbb{R} \to \mathbb{R}$. -/
def complexSuperpotential (f g : ℝ → ℝ) (z : ℝ) : ℂ :=
  (f z : ℂ) + Complex.I * (g z : ℂ)

@[simp]
theorem complexSuperpotential_apply (f g : ℝ → ℝ) (z : ℝ) :
    complexSuperpotential f g z = (f z : ℂ) + Complex.I * (g z : ℂ) := by rfl

/-! ### Section 3.1 & 3.2: Periodic $\mathcal{PT}$-Symmetric Refractive Index Profiles -/

/-- Perturbed longitudinal refractive index distribution $n(z) = n_0 (1 + v(z))$ around background
index $n_0 \in \mathbb{R}$. -/
def perturbedIndex (n₀ : ℝ) (v : ℝ → ℂ) (z : ℝ) : ℂ :=
  (n₀ : ℂ) * (1 + v z)

@[simp]
theorem perturbedIndex_apply (n₀ : ℝ) (v : ℝ → ℂ) (z : ℝ) :
    perturbedIndex n₀ v z = (n₀ : ℂ) * (1 + v z) := by rfl

/-- Complex plane-wave refractive-index perturbation $v(z) = v_0 e^{i \beta z}$ of Section 3.1. -/
noncomputable def planeWavePerturbation (v₀ β : ℝ) (z : ℝ) : ℂ :=
  (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ))

@[simp]
theorem planeWavePerturbation_apply (v₀ β : ℝ) (z : ℝ) :
    planeWavePerturbation v₀ β z = (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) := by rfl

/-- Positive-partner plane-wave refractive index profile $n^{(+)}(z) = n_0 (1 + v_0 e^{i \beta z})$
of Section 3.1. -/
noncomputable def planeWaveIndexPlus (n₀ v₀ β : ℝ) (z : ℝ) : ℂ :=
  (n₀ : ℂ) * (1 + (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)))

@[simp]
theorem planeWaveIndexPlus_apply (n₀ v₀ β : ℝ) (z : ℝ) :
    planeWaveIndexPlus n₀ v₀ β z =
      (n₀ : ℂ) * (1 + (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ))) := by rfl

/-- Real part $f(z) = -\beta \frac{v_0}{2} \sin(\beta z)$ of the plane-wave superpotential in
Section 3.1. -/
noncomputable def planeWaveF (v₀ β : ℝ) (z : ℝ) : ℝ :=
  -β * (v₀ / 2) * Real.sin (β * z)

@[simp]
theorem planeWaveF_apply (v₀ β : ℝ) (z : ℝ) :
    planeWaveF v₀ β z = -β * (v₀ / 2) * Real.sin (β * z) := by rfl

/-- Imaginary part $g(z) = \beta \frac{v_0}{2} \cos(\beta z)$ of the plane-wave superpotential in
Section 3.1. -/
noncomputable def planeWaveG (v₀ β : ℝ) (z : ℝ) : ℝ :=
  β * (v₀ / 2) * Real.cos (β * z)

@[simp]
theorem planeWaveG_apply (v₀ β : ℝ) (z : ℝ) :
    planeWaveG v₀ β z = β * (v₀ / 2) * Real.cos (β * z) := by rfl

/-- Plane-wave superpotential $W(z) = -\frac{\beta v_0}{2}(\sin(\beta z) - i \cos(\beta z))$ of
Section 3.1. -/
noncomputable def planeWaveSuperpotential (v₀ β : ℝ) (z : ℝ) : ℂ :=
  -((β : ℂ) * (v₀ : ℂ) / 2) *
    ((Real.sin (β * z) : ℂ) - Complex.I * (Real.cos (β * z) : ℂ))

@[simp]
theorem planeWaveSuperpotential_apply (v₀ β : ℝ) (z : ℝ) :
    planeWaveSuperpotential v₀ β z =
      -((β : ℂ) * (v₀ : ℂ) / 2) *
        ((Real.sin (β * z) : ℂ) - Complex.I * (Real.cos (β * z) : ℂ)) := by rfl

/-- Prefactor $\gamma = \frac{\beta^2 v_0^2}{4}$ in the partner potential $V^{(-)}$ of
Section 3.1. -/
noncomputable def planeWaveGamma (v₀ β : ℝ) : ℝ :=
  β ^ 2 * v₀ ^ 2 / 4

@[simp]
theorem planeWaveGamma_apply (v₀ β : ℝ) :
    planeWaveGamma v₀ β = β ^ 2 * v₀ ^ 2 / 4 := by rfl

/-- Literal printed expression
$\gamma \left(1 - (\cos 2\beta z - \frac{2}{v_0}\cos\beta z) -
i(\sin 2\beta z - \frac{2}{v_0}\sin\beta z)\right) + \lambda$ from
(`Main.tex:300-301`), retaining the extraneous $+1$ term inside $\gamma(\cdots)$. -/
noncomputable def planeWavePotentialMinusPrinted (lam v₀ β : ℝ) (z : ℝ) : ℂ :=
  (planeWaveGamma v₀ β : ℂ) *
    (1 - ((Real.cos (2 * β * z) : ℂ) - (2 / (v₀ : ℂ)) * (Real.cos (β * z) : ℂ)) -
      Complex.I * ((Real.sin (2 * β * z) : ℂ) - (2 / (v₀ : ℂ)) * (Real.sin (β * z) : ℂ))) +
    (lam : ℂ)

@[simp]
theorem planeWavePotentialMinusPrinted_apply (lam v₀ β : ℝ) (z : ℝ) :
    planeWavePotentialMinusPrinted lam v₀ β z =
      (planeWaveGamma v₀ β : ℂ) *
        (1 - ((Real.cos (2 * β * z) : ℂ) - (2 / (v₀ : ℂ)) * (Real.cos (β * z) : ℂ)) -
          Complex.I *
            ((Real.sin (2 * β * z) : ℂ) - (2 / (v₀ : ℂ)) * (Real.sin (β * z) : ℂ))) +
        (lam : ℂ) := by rfl

/-- Repaired trigonometric expression
$\gamma \left(-(\cos 2\beta z - \frac{2}{v_0}\cos\beta z) -
i(\sin 2\beta z - \frac{2}{v_0}\sin\beta z)\right) + \lambda$ for the negative supersymmetric
partner potential $V^{(-)}(z) = W(z)^2 - W'(z) + \lambda$ of Section 3.1. -/
noncomputable def planeWavePotentialMinusRepaired (lam v₀ β : ℝ) (z : ℝ) : ℂ :=
  (planeWaveGamma v₀ β : ℂ) *
    (-((Real.cos (2 * β * z) : ℂ) - (2 / (v₀ : ℂ)) * (Real.cos (β * z) : ℂ)) -
      Complex.I * ((Real.sin (2 * β * z) : ℂ) - (2 / (v₀ : ℂ)) * (Real.sin (β * z) : ℂ))) +
    (lam : ℂ)

@[simp]
theorem planeWavePotentialMinusRepaired_apply (lam v₀ β : ℝ) (z : ℝ) :
    planeWavePotentialMinusRepaired lam v₀ β z =
      (planeWaveGamma v₀ β : ℂ) *
        (-((Real.cos (2 * β * z) : ℂ) - (2 / (v₀ : ℂ)) * (Real.cos (β * z) : ℂ)) -
          Complex.I *
            ((Real.sin (2 * β * z) : ℂ) - (2 / (v₀ : ℂ)) * (Real.sin (β * z) : ℂ))) +
        (lam : ℂ) := by rfl

/-- Negative-partner plane-wave refractive index profile $n^{(-)}(z) = n_0 (1 - v_0 e^{i \beta z})$
of Section 3.1. -/
noncomputable def planeWaveIndexMinus (n₀ v₀ β : ℝ) (z : ℝ) : ℂ :=
  (n₀ : ℂ) * (1 - (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)))

@[simp]
theorem planeWaveIndexMinus_apply (n₀ v₀ β : ℝ) (z : ℝ) :
    planeWaveIndexMinus n₀ v₀ β z =
      (n₀ : ℂ) * (1 - (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ))) := by rfl

/-- Sinusoidal $\mathcal{PT}$-symmetric refractive-index perturbation
$v(z) = \nu_1 \cos(2\beta z) + i \nu_2 \sin(2\beta z)$ of Section 3.2. -/
noncomputable def bichromaticPerturbation (ν₁ ν₂ β : ℝ) (z : ℝ) : ℂ :=
  (ν₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) +
    Complex.I * (ν₂ : ℂ) * (Real.sin (2 * β * z) : ℂ)

@[simp]
theorem bichromaticPerturbation_apply (ν₁ ν₂ β : ℝ) (z : ℝ) :
    bichromaticPerturbation ν₁ ν₂ β z =
      (ν₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) +
        Complex.I * (ν₂ : ℂ) * (Real.sin (2 * β * z) : ℂ) := by rfl

/-- Positive-partner sinusoidal $\mathcal{PT}$-symmetric refractive index profile
$n^{(+)}(z) = \eta_0 + \eta_1 \cos(2\beta z) + i \eta_2 \sin(2\beta z)$ of Section 3.2. -/
noncomputable def bichromaticIndexPlus (η₀ η₁ η₂ β : ℝ) (z : ℝ) : ℂ :=
  (η₀ : ℂ) + (η₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) +
    Complex.I * (η₂ : ℂ) * (Real.sin (2 * β * z) : ℂ)

@[simp]
theorem bichromaticIndexPlus_apply (η₀ η₁ η₂ β : ℝ) (z : ℝ) :
    bichromaticIndexPlus η₀ η₁ η₂ β z =
      (η₀ : ℂ) + (η₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) +
        Complex.I * (η₂ : ℂ) * (Real.sin (2 * β * z) : ℂ) := by rfl

/-- Real part $f(z) = -\nu_1 \beta \sin(2\beta z)$ of the sinusoidal superpotential in
Section 3.2. -/
noncomputable def bichromaticF (ν₁ β : ℝ) (z : ℝ) : ℝ :=
  -ν₁ * β * Real.sin (2 * β * z)

@[simp]
theorem bichromaticF_apply (ν₁ β : ℝ) (z : ℝ) :
    bichromaticF ν₁ β z = -ν₁ * β * Real.sin (2 * β * z) := by rfl

/-- Imaginary part $g(z) = \nu_2 \beta \cos(2\beta z)$ of the sinusoidal superpotential in
Section 3.2. -/
noncomputable def bichromaticG (ν₂ β : ℝ) (z : ℝ) : ℝ :=
  ν₂ * β * Real.cos (2 * β * z)

@[simp]
theorem bichromaticG_apply (ν₂ β : ℝ) (z : ℝ) :
    bichromaticG ν₂ β z = ν₂ * β * Real.cos (2 * β * z) := by rfl

/-- Sinusoidal superpotential $W(z) = -\nu_1 \beta \sin(2\beta z) + i \nu_2 \beta \cos(2\beta z)$
of Section 3.2. -/
noncomputable def bichromaticSuperpotential (ν₁ ν₂ β : ℝ) (z : ℝ) : ℂ :=
  complexSuperpotential (bichromaticF ν₁ β) (bichromaticG ν₂ β) z

@[simp]
theorem bichromaticSuperpotential_apply (ν₁ ν₂ β : ℝ) (z : ℝ) :
    bichromaticSuperpotential ν₁ ν₂ β z =
      complexSuperpotential (bichromaticF ν₁ β) (bichromaticG ν₂ β) z := by rfl

/-- Negative-partner sinusoidal $\mathcal{PT}$-symmetric refractive index profile
$n^{(-)}(z) = \eta_0 (1 - \nu_1 \cos(2\beta z) - i \nu_2 \sin(2\beta z))$ of Section 3.2. -/
noncomputable def bichromaticIndexMinus (η₀ ν₁ ν₂ β : ℝ) (z : ℝ) : ℂ :=
  (η₀ : ℂ) * (1 - (ν₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) -
    Complex.I * (ν₂ : ℂ) * (Real.sin (2 * β * z) : ℂ))

@[simp]
theorem bichromaticIndexMinus_apply (η₀ ν₁ ν₂ β : ℝ) (z : ℝ) :
    bichromaticIndexMinus η₀ ν₁ ν₂ β z =
      (η₀ : ℂ) * (1 - (ν₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) -
        Complex.I * (ν₂ : ℂ) * (Real.sin (2 * β * z) : ℂ)) := by rfl

end Papers.arxiv_2212_01608
