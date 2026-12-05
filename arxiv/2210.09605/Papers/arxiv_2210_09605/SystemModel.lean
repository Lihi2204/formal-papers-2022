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

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# System Model, Array Steering Vectors, and Clustered Ray-Based Channels

This module formalizes the physical cell geometry, large-scale pathloss, uniform linear array
(ULA) and vertical uniform rectangular array (VURA) steering vectors, clustered ray-based
wireless channels (including exponential cluster power decay and uniform-phase second-moment
identities), Rician RIS-BS channel decomposition, and global end-to-end uplink channel from
Chelsea L. Miller, Peter J. Smith, and Pawel A. Dmochowski, *Optimal Phase Design for RIS
Channel Estimation* (`arXiv:2210.09605v1`). All declarations and proofs hold under standard Lean
axioms.

## Main declarations

* `CellGeometry`, `CellGeometry.InValidZone`, and `benchmarkCellGeometry`: circular cell and
  exclusion-zone geometry for the base station (BS), reconfigurable intelligent surface (RIS),
  and single-antenna user equipment (UE), instantiated on the Section VII benchmark layout.
* `pathloss` and `logShadowFadingDB`: large-scale pathloss and lognormal shadow fading model.
* `IsUnitModulusVec`, `bsSteeringVec`, `risSteeringVecY`, `risSteeringVecZ`, `risSteeringVec`,
  `risSteeringVecFlat`, and `risSteeringDiag`: ULA and VURA steering vectors and the unitary
  diagonal RIS steering matrix $\mathbf{A}^{\mathrm{R}} = \mathrm{diag}(\mathbf{a}^{\mathrm{R}})$.
* `rayGain`, `rayAngle`, `clusterPower`, `subrayPower`, `clusteredChannelVec`,
  `uniformRayPhaseMeasure`, and `integral_norm_sq_clusteredChannelVec`: clustered ray-based
  channel model, exponential cluster power decay with ratio $\eta = \beta_C / \beta_1$ summing
  to $\beta$, and exact second-moment expectation $\mathbb{E}[\|\mathbf{h}\|_2^2] = K \beta$
  under independent uniform ray phases on $[0, 2\pi]$.
* `losChannelBR`, `scatteredChannelBR`, `channelBR`, `losPathloss`, `scatteredPathloss`, and
  `totalChannel`: specular and scattered RIS-BS channel components, Gram identity
  $\bar{\mathbf{H}}^{\mathrm{BR}\dagger}\bar{\mathbf{H}}^{\mathrm{BR}} =
  M \bar{\beta}^{\mathrm{BR}} \mathbf{a}^{\mathrm{R}} \mathbf{a}^{\mathrm{R}\dagger}$, Rician
  $K$-factor power split, and global end-to-end uplink channel $\mathbf{h}^{\mathrm{TOT}}$.

## Source correspondence

* Section II, Fig. 1, Eq. (1): `CellGeometry`, `benchmarkCellGeometry`, `pathloss`,
  `logShadowFadingDB`.
* Section II, Eq. (2) and Eq. (3): `bsSteeringVec`, `risSteeringVecY`,
  `risSteeringVecZ`, `risSteeringVec`, `risSteeringVecFlat`, `rayGain`, `rayAngle`,
  `clusterPower`, `subrayPower`, `clusteredChannelVec`, `integral_norm_sq_clusteredChannelVec`.
* Section II, Eqs. (4)–(7): `losChannelBR`, `scatteredChannelBR`, `channelBR`, `losPathloss`,
  `scatteredPathloss`, `totalChannel`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2210_09605

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate ENNReal

/-! ### Section II: Cell Geometry and Large-Scale Pathloss Model -/

/-- Horizontal cell and exclusion-zone distances for a single-user RIS-assisted cell. -/
@[ext]
structure CellGeometry where
  /-- Outer radius $r$ of the circular cell. -/
  r : ℝ
  /-- Radius $r_0$ of the circular exclusion zone containing the BS and RIS. -/
  r0 : ℝ
  /-- Separation distance $D^{\mathrm{BR}}$ between the BS and the RIS on the $y$-axis. -/
  dBR : ℝ
  /-- Distance $D^{\mathrm{U}}$ of the UE from the origin on the $x$-axis. -/
  dU : ℝ
  /-- Propagation distance $D^{\mathrm{BU}}$ from the UE to the BS. -/
  dBU : ℝ
  /-- Propagation distance $D^{\mathrm{RU}}$ from the UE to the RIS. -/
  dRU : ℝ

/-- Validity condition requiring a positive exclusion radius $0 < r_0$, UE radial distance
$r_0 < D^{\mathrm{U}} < r$ outside the exclusion zone and inside the cell, and positive pairwise
link distances $D^{\mathrm{BR}}, D^{\mathrm{BU}}, D^{\mathrm{RU}} > 0$. -/
def CellGeometry.InValidZone (g : CellGeometry) : Prop :=
  0 < g.r0 ∧ g.r0 < g.dU ∧ g.dU < g.r ∧ 0 < g.dBR ∧ 0 < g.dBU ∧ 0 < g.dRU

@[simp] theorem CellGeometry.inValidZone_iff (g : CellGeometry) :
    g.InValidZone ↔
      0 < g.r0 ∧ g.r0 < g.dU ∧ g.dU < g.r ∧ 0 < g.dBR ∧ 0 < g.dBU ∧ 0 < g.dRU := by rfl

/-- Concrete cell geometry with cell radius $r = 100\text{ m}$, exclusion zone radius
$r_0 = 15\text{ m}$, BS at $(0, 5)$, RIS at $(0, -5)$ ($D^{\mathrm{BR}} = 10\text{ m}$), and UE at
$(d_{\mathrm{U}}, 0)$ with Euclidean link distances $\sqrt{d_{\mathrm{U}}^2 + 25}$. -/
noncomputable def benchmarkCellGeometry (dU : ℝ) : CellGeometry where
  r := 100
  r0 := 15
  dBR := 10
  dU := dU
  dBU := Real.sqrt (dU ^ 2 + 25)
  dRU := Real.sqrt (dU ^ 2 + 25)

/-- The benchmark cell geometry satisfies `CellGeometry.InValidZone` whenever the UE radial
position lies strictly between the exclusion radius $15\text{ m}$ and the cell radius
$100\text{ m}$. -/
theorem benchmarkCellGeometry_inValidZone {dU : ℝ} (hd1 : 15 < dU) (hd2 : dU < 100) :
    (benchmarkCellGeometry dU).InValidZone := by
  have hsq : 0 < dU ^ 2 + 25 := by positivity
  refine ⟨by norm_num [benchmarkCellGeometry], hd1, hd2,
    by norm_num [benchmarkCellGeometry], Real.sqrt_pos.mpr hsq, Real.sqrt_pos.mpr hsq⟩

/-- Large-scale fading pathloss $\beta = A L (D / D_0)^{-\Gamma}$ as a function of the reference
attenuation $A$, shadow fading factor $L$, link distance $D$, reference distance $D_0$, and
pathloss exponent $\Gamma$. -/
noncomputable def pathloss (A L D D0 Gamma : ℝ) : ℝ :=
  A * L * (D / D0) ^ (-Gamma)

/-- Definitional unfolding of `pathloss`. -/
theorem pathloss_def (A L D D0 Gamma : ℝ) :
    pathloss A L D D0 Gamma = A * L * (D / D0) ^ (-Gamma) := by rfl

/-- The large-scale pathloss is strictly positive whenever the attenuation $A$, shadow fading $L$,
distance $D$, and reference distance $D_0$ are strictly positive. -/
theorem pathloss_pos {A L D D0 : ℝ} (hA : 0 < A) (hL : 0 < L) (hD : 0 < D) (hD0 : 0 < D0)
    (Gamma : ℝ) : 0 < pathloss A L D D0 Gamma := by
  rw [pathloss_def]
  exact mul_pos (mul_pos hA hL) (Real.rpow_pos_of_pos (div_pos hD hD0) (-Gamma))

/-- The large-scale pathloss is nonnegative whenever $A, L, D, D_0 \ge 0$. -/
theorem pathloss_nonneg {A L D D0 : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D) (hD0 : 0 ≤ D0)
    (Gamma : ℝ) : 0 ≤ pathloss A L D D0 Gamma := by
  rw [pathloss_def]
  exact mul_nonneg (mul_nonneg hA hL) (Real.rpow_nonneg (div_nonneg hD hD0) (-Gamma))

/-- At the reference distance $D = D_0 > 0$, the pathloss simplifies to $A L$. -/
@[simp] theorem pathloss_at_ref {D0 : ℝ} (hD0 : 0 < D0) (A L Gamma : ℝ) :
    pathloss A L D0 D0 Gamma = A * L := by
  rw [pathloss_def, div_self (ne_of_gt hD0), Real.one_rpow, mul_one]

/-- When the pathloss exponent $\Gamma = 0$, the pathloss equals $A L$. -/
@[simp] theorem pathloss_exponent_zero (A L D D0 : ℝ) :
    pathloss A L D D0 0 = A * L := by
  rw [pathloss_def, neg_zero, Real.rpow_zero, mul_one]

/-- Decibel representation $10 \log_{10}(L)$ of the shadow fading variable $L$. -/
noncomputable def logShadowFadingDB (L : ℝ) : ℝ :=
  10 * Real.logb 10 L

/-- Definitional unfolding of `logShadowFadingDB`. -/
theorem logShadowFadingDB_def (L : ℝ) :
    logShadowFadingDB L = 10 * Real.logb 10 L := by rfl

/-- Absence of shadow fading ($L = 1$) corresponds to $0\text{ dB}$. -/
@[simp] theorem logShadowFadingDB_one : logShadowFadingDB 1 = 0 := by
  rw [logShadowFadingDB_def, Real.logb_one, mul_zero]

/-! ### Section II: Unit-Modulus Vectors and ULA / VURA Array Steering Vectors -/

/-- Predicate asserting that every entry of a complex vector $v \in \mathbb{C}^n$ has unit modulus
$\|v_i\| = 1$. -/
def IsUnitModulusVec {n : ℕ} (v : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, ‖v i‖ = 1

@[simp] theorem isUnitModulusVec_iff {n : ℕ} (v : Fin n → ℂ) :
    IsUnitModulusVec v ↔ ∀ i : Fin n, ‖v i‖ = 1 := by rfl

/-- Every entry of a unit-modulus vector has norm $1$. -/
theorem norm_eq_one_of_isUnitModulusVec {n : ℕ} {v : Fin n → ℂ} (hv : IsUnitModulusVec v)
    (i : Fin n) : ‖v i‖ = 1 :=
  hv i

/-- Every entry of a unit-modulus vector is nonzero. -/
theorem ne_zero_of_isUnitModulusVec {n : ℕ} {v : Fin n → ℂ} (hv : IsUnitModulusVec v)
    (i : Fin n) : v i ≠ 0 := by
  intro h
  have h1 := hv i
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- Every unit-modulus complex number $z$ with $\|z\| = 1$ satisfies $z^* z = 1$. -/
theorem star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', hz]
  norm_num

private theorem mul_star_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm, star_mul_self_of_norm_eq_one hz]

/-- Every entry of a unit-modulus vector satisfies $v_i^* v_i = 1$. -/
theorem star_mul_self_of_isUnitModulusVec {n : ℕ} {v : Fin n → ℂ} (hv : IsUnitModulusVec v)
    (i : Fin n) : star (v i) * v i = 1 :=
  star_mul_self_of_norm_eq_one (hv i)

/-- Every entry of a unit-modulus vector satisfies $v_i v_i^* = 1$. -/
theorem mul_star_self_of_isUnitModulusVec {n : ℕ} {v : Fin n → ℂ} (hv : IsUnitModulusVec v)
    (i : Fin n) : v i * star (v i) = 1 :=
  mul_star_self_of_norm_eq_one (hv i)

/-- The Euclidean inner product $\mathbf{v}^\dagger \mathbf{v} = \sum_{i=0}^{n-1} v_i^* v_i$ of a
unit-modulus vector $v \in \mathbb{C}^n$ with itself equals $n$. -/
theorem sum_star_mul_self_of_isUnitModulusVec {n : ℕ} {v : Fin n → ℂ} (hv : IsUnitModulusVec v) :
    (∑ i : Fin n, star (v i) * v i) = (n : ℂ) := by
  calc
    (∑ i : Fin n, star (v i) * v i) = ∑ _i : Fin n, (1 : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ star_mul_self_of_isUnitModulusVec hv i
    _ = (n : ℂ) := by simp

/-- The sum $\sum_{i=0}^{n-1} v_i v_i^*$ of a unit-modulus vector $v \in \mathbb{C}^n$ equals
$n$. -/
theorem sum_mul_star_self_of_isUnitModulusVec {n : ℕ} {v : Fin n → ℂ} (hv : IsUnitModulusVec v) :
    (∑ i : Fin n, v i * star (v i)) = (n : ℂ) := by
  calc
    (∑ i : Fin n, v i * star (v i)) = ∑ _i : Fin n, (1 : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ mul_star_self_of_isUnitModulusVec hv i
    _ = (n : ℂ) := by simp

private theorem norm_exp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-x)

/-- Base station $M$-antenna uniform linear array (ULA) steering vector
$\mathbf{a}^{\mathrm{B}}(\phi, \theta)_m = \exp(-j 2\pi d^{\mathrm{B}} m \sin\theta \sin\phi)$
for $m \in \{0, \dots, M-1\}$. -/
noncomputable def bsSteeringVec (M : ℕ) (dB phi theta : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (-Complex.I * ↑(2 * Real.pi * dB * (m.1 : ℝ) * Real.sin theta * Real.sin phi))

@[simp] theorem bsSteeringVec_apply (M : ℕ) (dB phi theta : ℝ) (m : Fin M) :
    bsSteeringVec M dB phi theta m =
      Complex.exp (-Complex.I * ↑(2 * Real.pi * dB * (m.1 : ℝ) * Real.sin theta * Real.sin phi)) :=
  by rfl

/-- Horizontal ($y$-axis) $N_y$-element steering vector $\mathbf{a}_y(\phi, \theta)_k =
\exp(-j 2\pi d^{\mathrm{R}} k \sin\theta \sin\phi)$ of the VURA RIS. -/
noncomputable def risSteeringVecY (Ny : ℕ) (dR phi theta : ℝ) : Fin Ny → ℂ :=
  fun k ↦ Complex.exp (-Complex.I * ↑(2 * Real.pi * dR * (k.1 : ℝ) * Real.sin theta * Real.sin phi))

@[simp] theorem risSteeringVecY_apply (Ny : ℕ) (dR phi theta : ℝ) (k : Fin Ny) :
    risSteeringVecY Ny dR phi theta k =
      Complex.exp (-Complex.I * ↑(2 * Real.pi * dR * (k.1 : ℝ) * Real.sin theta * Real.sin phi)) :=
  by rfl

/-- Vertical ($z$-axis) $N_z$-element steering vector $\mathbf{a}_z(\theta)_l =
\exp(-j 2\pi d^{\mathrm{R}} l \cos\theta)$ of the VURA RIS. -/
noncomputable def risSteeringVecZ (Nz : ℕ) (dR theta : ℝ) : Fin Nz → ℂ :=
  fun l ↦ Complex.exp (-Complex.I * ↑(2 * Real.pi * dR * (l.1 : ℝ) * Real.cos theta))

@[simp] theorem risSteeringVecZ_apply (Nz : ℕ) (dR theta : ℝ) (l : Fin Nz) :
    risSteeringVecZ Nz dR theta l =
      Complex.exp (-Complex.I * ↑(2 * Real.pi * dR * (l.1 : ℝ) * Real.cos theta)) := by rfl

/-- Two-dimensional VURA RIS steering vector $\mathbf{a}^{\mathrm{R}}(\phi, \theta) =
\mathbf{a}_y(\phi, \theta) \otimes \mathbf{a}_z(\theta)$ indexed by $(k, l) \in \mathrm{Fin}\,N_y
\times \mathrm{Fin}\,N_z$. -/
noncomputable def risSteeringVec (Ny Nz : ℕ) (dR phi theta : ℝ) : Fin Ny × Fin Nz → ℂ :=
  fun p ↦ risSteeringVecY Ny dR phi theta p.1 * risSteeringVecZ Nz dR theta p.2

@[simp] theorem risSteeringVec_apply (Ny Nz : ℕ) (dR phi theta : ℝ) (p : Fin Ny × Fin Nz) :
    risSteeringVec Ny Nz dR phi theta p =
      risSteeringVecY Ny dR phi theta p.1 * risSteeringVecZ Nz dR theta p.2 := by rfl

/-- Flattened $N = N_y N_z$-element VURA RIS steering vector
$\mathbf{a}^{\mathrm{R}}(\phi, \theta) \in \mathbb{C}^{N_y N_z}$ obtained via the canonical
Kronecker index equivalence `finProdFinEquiv`. -/
noncomputable def risSteeringVecFlat (Ny Nz : ℕ) (dR phi theta : ℝ) : Fin (Ny * Nz) → ℂ :=
  fun i ↦ risSteeringVec Ny Nz dR phi theta (finProdFinEquiv.symm i)

@[simp] theorem risSteeringVecFlat_apply (Ny Nz : ℕ) (dR phi theta : ℝ) (i : Fin (Ny * Nz)) :
    risSteeringVecFlat Ny Nz dR phi theta i =
      risSteeringVec Ny Nz dR phi theta (finProdFinEquiv.symm i) := by rfl

/-- The BS ULA steering vector has unit-modulus entries. -/
theorem isUnitModulusVec_bsSteeringVec (M : ℕ) (dB phi theta : ℝ) :
    IsUnitModulusVec (bsSteeringVec M dB phi theta) :=
  fun _ ↦ norm_exp_neg_I_mul_ofReal _

/-- The horizontal RIS steering vector $\mathbf{a}_y(\phi, \theta)$ has unit-modulus entries. -/
theorem isUnitModulusVec_risSteeringVecY (Ny : ℕ) (dR phi theta : ℝ) :
    IsUnitModulusVec (risSteeringVecY Ny dR phi theta) :=
  fun _ ↦ norm_exp_neg_I_mul_ofReal _

/-- The vertical RIS steering vector $\mathbf{a}_z(\theta)$ has unit-modulus entries. -/
theorem isUnitModulusVec_risSteeringVecZ (Nz : ℕ) (dR theta : ℝ) :
    IsUnitModulusVec (risSteeringVecZ Nz dR theta) :=
  fun _ ↦ norm_exp_neg_I_mul_ofReal _

/-- Every entry of the 2D Kronecker RIS steering vector $\mathbf{a}^{\mathrm{R}}(\phi, \theta)$ has
unit modulus. -/
theorem norm_risSteeringVec (Ny Nz : ℕ) (dR phi theta : ℝ) (p : Fin Ny × Fin Nz) :
    ‖risSteeringVec Ny Nz dR phi theta p‖ = 1 := by
  rw [risSteeringVec_apply, norm_mul,
    isUnitModulusVec_risSteeringVecY Ny dR phi theta p.1,
    isUnitModulusVec_risSteeringVecZ Nz dR theta p.2, mul_one]

/-- The flattened VURA RIS steering vector $\mathbf{a}^{\mathrm{R}}(\phi, \theta)$ has unit-modulus
entries. -/
theorem isUnitModulusVec_risSteeringVecFlat (Ny Nz : ℕ) (dR phi theta : ℝ) :
    IsUnitModulusVec (risSteeringVecFlat Ny Nz dR phi theta) :=
  fun i ↦ norm_risSteeringVec Ny Nz dR phi theta (finProdFinEquiv.symm i)

/-- The initial ($m = 0$) entry of `bsSteeringVec` equals $1$. -/
theorem bsSteeringVec_zero {M : ℕ} (hM : 0 < M) (dB phi theta : ℝ) :
    bsSteeringVec M dB phi theta ⟨0, hM⟩ = 1 := by
  simp [bsSteeringVec_apply]

/-- The initial $(0, 0)$ entry of `risSteeringVec` equals $1$. -/
theorem risSteeringVec_zero {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz) (dR phi theta : ℝ) :
    risSteeringVec Ny Nz dR phi theta (⟨0, hNy⟩, ⟨0, hNz⟩) = 1 := by
  simp [risSteeringVec_apply]

/-- The initial ($i = 0$) entry of the flattened VURA steering vector `risSteeringVecFlat` equals
$1$. -/
theorem risSteeringVecFlat_zero {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz) (dR phi theta : ℝ) :
    risSteeringVecFlat Ny Nz dR phi theta ⟨0, Nat.mul_pos hNy hNz⟩ = 1 := by
  have h0 : finProdFinEquiv.symm ⟨0, Nat.mul_pos hNy hNz⟩ = (⟨0, hNy⟩, ⟨0, hNz⟩) := by
    apply finProdFinEquiv.injective
    ext
    simp
  rw [risSteeringVecFlat_apply, h0, risSteeringVec_zero]

/-- Diagonal RIS steering matrix $\mathbf{A}^{\mathrm{R}} = \mathrm{diag}(\mathbf{a}^{\mathrm{R}})$
formed from a steering vector $\mathbf{a}^{\mathrm{R}} \in \mathbb{C}^N$. -/
def risSteeringDiag {N : ℕ} (aR : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal aR

/-- Unfolding identity for `risSteeringDiag`. -/
theorem risSteeringDiag_def {N : ℕ} (aR : Fin N → ℂ) :
    risSteeringDiag aR = Matrix.diagonal aR := by rfl

@[simp] theorem risSteeringDiag_apply {N : ℕ} (aR : Fin N → ℂ) (i j : Fin N) :
    risSteeringDiag aR i j = if i = j then aR i else 0 := by
  exact Matrix.diagonal_apply aR i j

@[simp] theorem conjTranspose_risSteeringDiag {N : ℕ} (aR : Fin N → ℂ) :
    (risSteeringDiag aR).conjTranspose = Matrix.diagonal (star aR) := by
  rw [risSteeringDiag_def, Matrix.diagonal_conjTranspose]

/-- For any unit-modulus RIS steering vector $\mathbf{a}^{\mathrm{R}}$, the diagonal matrix
$\mathbf{A}^{\mathrm{R}} = \mathrm{diag}(\mathbf{a}^{\mathrm{R}})$ satisfies
$\mathbf{A}^{\mathrm{R}} \mathbf{A}^{\mathrm{R}\dagger} = \mathbf{I}_N$. -/
theorem risSteeringDiag_mul_conjTranspose {N : ℕ} {aR : Fin N → ℂ} (ha : IsUnitModulusVec aR) :
    risSteeringDiag aR * (risSteeringDiag aR).conjTranspose = 1 := by
  rw [conjTranspose_risSteeringDiag, risSteeringDiag_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  exact mul_star_self_of_isUnitModulusVec ha i

/-- For any unit-modulus RIS steering vector $\mathbf{a}^{\mathrm{R}}$, the diagonal matrix
$\mathbf{A}^{\mathrm{R}} = \mathrm{diag}(\mathbf{a}^{\mathrm{R}})$ satisfies
$\mathbf{A}^{\mathrm{R}\dagger} \mathbf{A}^{\mathrm{R}} = \mathbf{I}_N$. -/
theorem conjTranspose_mul_risSteeringDiag {N : ℕ} {aR : Fin N → ℂ} (ha : IsUnitModulusVec aR) :
    (risSteeringDiag aR).conjTranspose * risSteeringDiag aR = 1 := by
  rw [conjTranspose_risSteeringDiag, risSteeringDiag_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  exact star_mul_self_of_isUnitModulusVec ha i

/-! ### Section II: Clustered Ray-Based Channels and Exponential Cluster Power Decay -/

/-- Complex subray gain $\gamma_{c,s} = \sqrt{\beta_{c,s}} \exp(-j \Theta_{c,s})$ incorporating ray
power $\beta_{c,s}$ and phase offset $\Theta_{c,s}$. -/
noncomputable def rayGain (betaCS thetaCS : ℝ) : ℂ :=
  ↑(Real.sqrt betaCS) * Complex.exp (-Complex.I * ↑thetaCS)

/-- Definitional unfolding of `rayGain`. -/
theorem rayGain_def (betaCS thetaCS : ℝ) :
    rayGain betaCS thetaCS = ↑(Real.sqrt betaCS) * Complex.exp (-Complex.I * ↑thetaCS) := by rfl

/-- The complex modulus of `rayGain` equals $\sqrt{\beta_{c,s}}$. -/
@[simp] theorem norm_rayGain (betaCS thetaCS : ℝ) :
    ‖rayGain betaCS thetaCS‖ = Real.sqrt betaCS := by
  rw [rayGain_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg betaCS),
    norm_exp_neg_I_mul_ofReal, mul_one]

/-- The squared modulus $\|\gamma_{c,s}\|^2$ of `rayGain` equals the ray power $\beta_{c,s}$
whenever $\beta_{c,s} \ge 0$. -/
theorem norm_sq_rayGain {betaCS : ℝ} (h : 0 ≤ betaCS) (thetaCS : ℝ) :
    ‖rayGain betaCS thetaCS‖ ^ 2 = betaCS := by
  rw [norm_rayGain, Real.sq_sqrt h]

/-- The product $\gamma_{c,s}^* \gamma_{c,s}$ equals the real ray power $\beta_{c,s}$ viewed in
$\mathbb{C}$ whenever $\beta_{c,s} \ge 0$. -/
theorem star_rayGain_mul_self {betaCS : ℝ} (h : 0 ≤ betaCS) (thetaCS : ℝ) :
    star (rayGain betaCS thetaCS) * rayGain betaCS thetaCS = (betaCS : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj']
  exact_mod_cast norm_sq_rayGain h thetaCS

/-- Subray angle $\phi_{c,s} = \phi_c + \Delta_{c,s}$ (or elevation $\theta_{c,s} = \theta_c +
\delta_{c,s}$) decomposed into cluster central angle and subray offset. -/
def rayAngle (central offset : ℝ) : ℝ :=
  central + offset

@[simp] theorem rayAngle_apply (central offset : ℝ) :
    rayAngle central offset = central + offset := by rfl

/-- Exponentially decaying scattering cluster power $\beta_c$ across $C$ clusters summing to total
link pathloss $\beta$ with weakest-to-strongest power ratio $\eta = \beta_{C-1} / \beta_0$
(for $C \ge 2$, common geometric decay factor $q = \eta^{1 / (C - 1)}$). -/
noncomputable def clusterPower (beta eta : ℝ) {C : ℕ} (c : Fin C) : ℝ :=
  if C ≤ 1 then beta
  else
    let q := eta ^ ((1 : ℝ) / ((C - 1 : ℕ) : ℝ))
    beta * q ^ c.1 / ∑ k : Fin C, q ^ k.1

/-- Definitional unfolding of `clusterPower`. -/
theorem clusterPower_def (beta eta : ℝ) {C : ℕ} (c : Fin C) :
    clusterPower beta eta c =
      if C ≤ 1 then beta
      else
        let q := eta ^ ((1 : ℝ) / ((C - 1 : ℕ) : ℝ))
        beta * q ^ c.1 / ∑ k : Fin C, q ^ k.1 := by rfl

/-- Each cluster power $\beta_c$ is nonnegative whenever $\beta \ge 0$ and $\eta \ge 0$. -/
theorem clusterPower_nonneg {beta eta : ℝ} (hbeta : 0 ≤ beta) (heta : 0 ≤ eta) {C : ℕ}
    (c : Fin C) : 0 ≤ clusterPower beta eta c := by
  rw [clusterPower_def]
  split_ifs
  · exact hbeta
  · have hq : 0 ≤ eta ^ ((1 : ℝ) / ((C - 1 : ℕ) : ℝ)) := Real.rpow_nonneg heta _
    exact div_nonneg (mul_nonneg hbeta (pow_nonneg hq c.1))
      (Finset.sum_nonneg fun k _ ↦ pow_nonneg hq k.1)

/-- For $C \ge 1$ and $\eta > 0$, the exponentially decaying cluster powers sum to $\beta$:
$\sum_{c=1}^C \beta_c = \beta$. -/
theorem sum_clusterPower {C : ℕ} (hC : 0 < C) {eta : ℝ} (heta : 0 < eta) (beta : ℝ) :
    (∑ c : Fin C, clusterPower beta eta c) = beta := by
  by_cases hC1 : C ≤ 1
  · have hCeq : C = 1 := Nat.le_antisymm hC1 hC
    subst hCeq
    simp [clusterPower]
  · simp only [clusterPower, hC1, ↓reduceIte]
    set q := eta ^ ((1 : ℝ) / ((C - 1 : ℕ) : ℝ))
    have hqpos : 0 < q := Real.rpow_pos_of_pos heta _
    have hne_univ : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
    have hsumpos : 0 < ∑ k : Fin C, q ^ k.1 :=
      Finset.sum_pos (fun k _ ↦ pow_pos hqpos k.1) hne_univ
    calc
      (∑ c : Fin C, beta * q ^ c.1 / ∑ k : Fin C, q ^ k.1) =
          beta * (∑ c : Fin C, q ^ c.1) / ∑ k : Fin C, q ^ k.1 := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = beta := mul_div_cancel_right₀ beta (ne_of_gt hsumpos)

/-- For $C \ge 2$, $\beta \ne 0$, and $\eta > 0$, the ratio of weakest to strongest cluster power
equals $\eta = \beta_{C-1} / \beta_0$. -/
theorem clusterPower_ratio {C : ℕ} (hC : 2 ≤ C) {beta : ℝ} (hbeta : beta ≠ 0) {eta : ℝ}
    (heta : 0 < eta) :
    clusterPower beta eta ⟨C - 1, Nat.sub_lt (Nat.zero_lt_of_lt hC) Nat.one_pos⟩ /
        clusterPower beta eta ⟨0, Nat.zero_lt_of_lt hC⟩ = eta := by
  have hnot1 : ¬C ≤ 1 := by omega
  simp only [clusterPower, hnot1, ↓reduceIte, pow_zero, mul_one]
  set q := eta ^ ((1 : ℝ) / ((C - 1 : ℕ) : ℝ))
  have hqpos : 0 < q := Real.rpow_pos_of_pos heta _
  have hne_univ : (Finset.univ : Finset (Fin C)).Nonempty :=
    ⟨⟨0, Nat.zero_lt_of_lt hC⟩, Finset.mem_univ _⟩
  have hsum_ne : (∑ k : Fin C, q ^ k.1) ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun k _ ↦ pow_pos hqpos k.1) hne_univ)
  rw [div_div_div_cancel_right₀ hsum_ne, mul_div_cancel_left₀ _ hbeta]
  have hCm1 : ((C - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [q]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt heta), one_div_mul_cancel hCm1,
    Real.rpow_one]

/-- Uniform subray power allocation $\beta_{c,s} = \beta_c / S$ dividing cluster power $\beta_c$
equally among $S$ subrays. -/
noncomputable def subrayPower (betaC : ℝ) (S : ℕ) : ℝ :=
  betaC / (S : ℝ)

/-- Definitional unfolding of `subrayPower`. -/
theorem subrayPower_def (betaC : ℝ) (S : ℕ) :
    subrayPower betaC S = betaC / (S : ℝ) := by rfl

/-- The subray powers $\beta_{c,s} = \beta_c / S$ are nonnegative whenever $\beta_c \ge 0$. -/
theorem subrayPower_nonneg {betaC : ℝ} (h : 0 ≤ betaC) (S : ℕ) :
    0 ≤ subrayPower betaC S :=
  div_nonneg h (Nat.cast_nonneg S)

/-- Summing the subray powers $\beta_{c,s} = \beta_c / S$ over all $S > 0$ subrays recovers the
cluster power $\beta_c$. -/
theorem sum_subrayPower {S : ℕ} (hS : S ≠ 0) (betaC : ℝ) :
    (∑ _s : Fin S, subrayPower betaC S) = betaC := by
  have hSR : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
  simp [subrayPower_def, mul_div_cancel₀ _ hSR]

/-- Clustered ray-based channel vector $\mathbf{h} = \sum_{c=1}^C \sum_{s=1}^S \gamma_{c,s}
\mathbf{a}(\phi_{c,s}, \theta_{c,s}) \in \mathbb{C}^K$ for the UE-BS or UE-RIS links. -/
def clusteredChannelVec {C S K : ℕ} (gamma : Fin C → Fin S → ℂ)
    (steering : Fin C → Fin S → Fin K → ℂ) : Fin K → ℂ :=
  fun k ↦ ∑ c : Fin C, ∑ s : Fin S, gamma c s * steering c s k

@[simp] theorem clusteredChannelVec_apply {C S K : ℕ} (gamma : Fin C → Fin S → ℂ)
    (steering : Fin C → Fin S → Fin K → ℂ) (k : Fin K) :
    clusteredChannelVec gamma steering k =
      ∑ c : Fin C, ∑ s : Fin S, gamma c s * steering c s k := by rfl

/-- Uniform probability measure $\mathcal{U}[0, 2\pi]$ on a single subray phase offset
$\Theta \in \mathbb{R}$. -/
noncomputable def uniformPhaseSingle : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

instance instIsProbabilityMeasureUniformPhaseSingle :
    IsProbabilityMeasure uniformPhaseSingle := by
  constructor
  rw [uniformPhaseSingle, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

/-- Product probability measure $\mathcal{U}[0, 2\pi]^{C \times S}$ for independent uniform subray
phase offsets $\Theta_{c,s} \sim \mathcal{U}[0, 2\pi]$. -/
noncomputable def uniformRayPhaseMeasure (C S : ℕ) : Measure ((Fin C × Fin S) → ℝ) :=
  Measure.pi fun _ : Fin C × Fin S ↦ uniformPhaseSingle

instance instIsProbabilityMeasureUniformRayPhase (C S : ℕ) :
    IsProbabilityMeasure (uniformRayPhaseMeasure C S) := by
  unfold uniformRayPhaseMeasure
  infer_instance

/-- Under $\Theta \sim \mathcal{U}[0, 2\pi]$, the circular phase factor $\exp(-j \Theta)$ has zero
mean: $\mathbb{E}[\exp(-j \Theta)] = 0$. -/
theorem integral_exp_neg_I_uniformPhaseSingle :
    ∫ theta : ℝ, Complex.exp (-Complex.I * ↑theta) ∂uniformPhaseSingle = 0 := by
  rw [uniformPhaseSingle, integral_smul_measure, ← intervalIntegral.integral_of_le
    (le_of_lt Real.two_pi_pos)]
  let F : ℝ → ℂ := fun x ↦ Complex.I * Complex.exp (-Complex.I * ↑x)
  have hderiv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt F (Complex.exp (-Complex.I * ↑x)) x := by
    intro x _
    have hinner : HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ)) (-Complex.I) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (-Complex.I)
    have hexp := HasDerivAt.cexp hinner
    have hmul := hexp.const_mul Complex.I
    convert hmul using 1
    calc
      Complex.exp (-Complex.I * ↑x) = -(Complex.I * Complex.I) *
          Complex.exp (-Complex.I * ↑x) := by simp [Complex.I_mul_I]
      _ = Complex.I * (Complex.exp (-Complex.I * ↑x) * -Complex.I) := by ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (-Complex.I * ↑x)) volume 0
      (2 * Real.pi) := by
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * ↑x) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF : F (2 * Real.pi) = F 0 := by
    dsimp [F]
    congr 1
    have harg : -Complex.I * ↑(2 * Real.pi) = ((-1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp
  rw [hF, sub_self, smul_zero]

private theorem integrable_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) mu) :
    Integrable (fun w ↦ ∑ i ∈ s, f i w) mu := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun w ↦ ∑ i ∈ Finset.cons a s ha, f i w) =
        fun w ↦ f a w + ∑ i ∈ s, f i w := funext fun _ ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) mu) :
    (∫ w, (∑ i ∈ s, f i w) ∂mu) = ∑ i ∈ s, ∫ w, f i w ∂mu := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun w ↦ ∑ i ∈ s, f i w) mu :=
      integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun w ↦ ∑ i ∈ Finset.cons a s ha, f i w) =
        fun w ↦ f a w + ∑ i ∈ s, f i w := funext fun _ ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem integral_rayGain_cross_eq_zero {C S : ℕ} (beta : Fin C → Fin S → ℝ)
    {p q : Fin C × Fin S} (hpq : p ≠ q) :
    ∫ Theta : (Fin C × Fin S) → ℝ,
      star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q)
      ∂uniformRayPhaseMeasure C S = 0 := by
  classical
  let f : (Fin C × Fin S) → ℝ → ℂ := fun idx th ↦
    if idx = p then star (rayGain (beta p.1 p.2) th)
    else if idx = q then rayGain (beta q.1 q.2) th
    else 1
  have hprod_eq : ∀ Theta : (Fin C × Fin S) → ℝ,
      star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q) =
        ∏ idx : Fin C × Fin S, f idx (Theta idx) := by
    intro Theta
    have hmemp : p ∈ (Finset.univ : Finset (Fin C × Fin S)) := Finset.mem_univ p
    rw [← Finset.mul_prod_erase Finset.univ (fun idx ↦ f idx (Theta idx)) hmemp]
    have hmemq : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase p) (fun idx ↦ f idx (Theta idx)) hmemq]
    have hrest : (∏ idx ∈ (Finset.univ.erase p).erase q, f idx (Theta idx)) = 1 := by
      refine Finset.prod_eq_one fun idx hidx ↦ ?_
      have hneq_q : idx ≠ q := (Finset.mem_erase.mp hidx).1
      have hneq_p : idx ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
      simp [f, hneq_p, hneq_q]
    rw [hrest, mul_one]
    simp [f, hpq.symm]
  simp_rw [hprod_eq]
  rw [uniformRayPhaseMeasure, integral_fintype_prod_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  simp only [f, hpq.symm, ↓reduceIte, rayGain_def]
  rw [integral_const_mul, integral_exp_neg_I_uniformPhaseSingle, mul_zero]

private theorem norm_sq_clusteredChannelVec_expand {C S K : ℕ}
    (beta : Fin C → Fin S → ℝ) (steering : Fin C → Fin S → Fin K → ℂ)
    (k : Fin K) (Theta : (Fin C × Fin S) → ℝ) :
    ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering k‖ ^ 2 =
      ∑ p : Fin C × Fin S, ∑ q : Fin C × Fin S,
        (star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q) *
          (star (steering p.1 p.2 k) * steering q.1 q.2 k)).re := by
  have hsum_prod :
      clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering k =
        ∑ p : Fin C × Fin S, rayGain (beta p.1 p.2) (Theta p) * steering p.1 p.2 k := by
    rw [clusteredChannelVec_apply]
    exact (Fintype.sum_prod_type
      (fun p : Fin C × Fin S ↦ rayGain (beta p.1 p.2) (Theta p) * steering p.1 p.2 k)).symm
  rw [hsum_prod]
  let z := ∑ p : Fin C × Fin S, rayGain (beta p.1 p.2) (Theta p) * steering p.1 p.2 k
  have hz : ‖z‖ ^ 2 = (star z * z).re := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  change ‖z‖ ^ 2 = _
  rw [hz]
  have hmul : star z * z =
      ∑ p : Fin C × Fin S, ∑ q : Fin C × Fin S,
        star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q) *
          (star (steering p.1 p.2 k) * steering q.1 q.2 k) := by
    change star (∑ p : Fin C × Fin S, rayGain (beta p.1 p.2) (Theta p) * steering p.1 p.2 k) *
      (∑ q : Fin C × Fin S, rayGain (beta q.1 q.2) (Theta q) * steering q.1 q.2 k) = _
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [star_mul']
    ring
  rw [hmul, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.re_sum]

/-- Exact second-moment identity for a clustered ray-based channel vector under independent uniform
ray phases $\Theta_{c,s} \sim \mathcal{U}[0, 2\pi]$ and unit-modulus steering vectors:
$\mathbb{E}[\|\mathbf{h}\|_2^2] = K \sum_{c=1}^C \sum_{s=1}^S \beta_{c,s}$. -/
theorem integral_norm_sq_clusteredChannelVec {C S K : ℕ}
    {beta : Fin C → Fin S → ℝ} (hbeta : ∀ c s, 0 ≤ beta c s)
    {steering : Fin C → Fin S → Fin K → ℂ}
    (hsteer : ∀ c s, IsUnitModulusVec (steering c s)) :
    (∫ Theta : (Fin C × Fin S) → ℝ,
      (∑ k : Fin K,
        ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering k‖ ^ 2)
      ∂uniformRayPhaseMeasure C S) =
      (K : ℝ) * ∑ c : Fin C, ∑ s : Fin S, beta c s := by
  have hcont : ∀ p : Fin C × Fin S, Continuous fun Theta : (Fin C × Fin S) → ℝ ↦
      rayGain (beta p.1 p.2) (Theta p) := fun p ↦
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply p))))
  have hterm_int : ∀ (k : Fin K) (p q : Fin C × Fin S),
      Integrable (fun Theta : (Fin C × Fin S) → ℝ ↦
        (star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q) *
          (star (steering p.1 p.2 k) * steering q.1 q.2 k)).re)
        (uniformRayPhaseMeasure C S) := by
    intro k p q
    refine Integrable.of_bound
      ((Complex.continuous_re.comp
        (((continuous_star.comp (hcont p)).mul (hcont q)).mul
          continuous_const)).aestronglyMeasurable)
      (Real.sqrt (beta p.1 p.2) * Real.sqrt (beta q.1 q.2) *
        ‖star (steering p.1 p.2 k) * steering q.1 q.2 k‖) ?_
    filter_upwards with Theta
    calc
      ‖(star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q) *
          (star (steering p.1 p.2 k) * steering q.1 q.2 k)).re‖ ≤
          ‖star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q) *
            (star (steering p.1 p.2 k) * steering q.1 q.2 k)‖ := Complex.abs_re_le_norm _
      _ = Real.sqrt (beta p.1 p.2) * Real.sqrt (beta q.1 q.2) *
            ‖star (steering p.1 p.2 k) * steering q.1 q.2 k‖ := by
          rw [norm_mul, norm_mul, norm_star, norm_rayGain, norm_rayGain]
  have hk_int : ∀ k : Fin K,
      Integrable (fun Theta : (Fin C × Fin S) → ℝ ↦
        ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering k‖ ^ 2)
        (uniformRayPhaseMeasure C S) := by
    intro k
    simp_rw [norm_sq_clusteredChannelVec_expand]
    exact integrable_sum_finset _ fun p _ ↦ integrable_sum_finset _ fun q _ ↦ hterm_int k p q
  have hk_eq : ∀ k : Fin K,
      (∫ Theta : (Fin C × Fin S) → ℝ,
        ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering k‖ ^ 2
        ∂uniformRayPhaseMeasure C S) =
      ∑ c : Fin C, ∑ s : Fin S, beta c s := by
    intro k
    simp_rw [norm_sq_clusteredChannelVec_expand]
    rw [integral_sum_finset _ fun p _ ↦ integrable_sum_finset _ fun q _ ↦ hterm_int k p q]
    calc
      (∑ p : Fin C × Fin S, ∫ Theta, ∑ q : Fin C × Fin S,
          (star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q) *
            (star (steering p.1 p.2 k) * steering q.1 q.2 k)).re ∂uniformRayPhaseMeasure C S) =
        ∑ p : Fin C × Fin S, beta p.1 p.2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [integral_sum_finset _ fun q _ ↦ hterm_int k p q, Finset.sum_eq_single p]
        · have hdiag : ∀ Theta : (Fin C × Fin S) → ℝ,
              (star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta p.1 p.2) (Theta p) *
                (star (steering p.1 p.2 k) * steering p.1 p.2 k)).re = beta p.1 p.2 := by
            intro Theta
            rw [star_rayGain_mul_self (hbeta p.1 p.2),
              star_mul_self_of_isUnitModulusVec (hsteer p.1 p.2) k, mul_one, Complex.ofReal_re]
          simp_rw [hdiag]
          simp
        · intro q _ hqp
          have hc_int : Integrable (fun Theta : (Fin C × Fin S) → ℝ ↦
              star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q))
              (uniformRayPhaseMeasure C S) := by
            refine Integrable.of_bound
              (((continuous_star.comp (hcont p)).mul (hcont q)).aestronglyMeasurable)
              (Real.sqrt (beta p.1 p.2) * Real.sqrt (beta q.1 q.2)) ?_
            filter_upwards with Theta
            rw [norm_mul, norm_star, norm_rayGain, norm_rayGain]
          have hre_int :
              (∫ Theta,
                (star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q) *
                  (star (steering p.1 p.2 k) * steering q.1 q.2 k)).re
                ∂uniformRayPhaseMeasure C S) =
              ((∫ Theta,
                star (rayGain (beta p.1 p.2) (Theta p)) * rayGain (beta q.1 q.2) (Theta q)
                ∂uniformRayPhaseMeasure C S) *
                (star (steering p.1 p.2 k) * steering q.1 q.2 k)).re := by
            rw [← integral_mul_const]
            simpa using Complex.reCLM.integral_comp_comm
              (hc_int.mul_const (star (steering p.1 p.2 k) * steering q.1 q.2 k))
          rw [hre_int, integral_rayGain_cross_eq_zero beta hqp.symm, zero_mul, Complex.zero_re]
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      _ = ∑ c : Fin C, ∑ s : Fin S, beta c s := Fintype.sum_prod_type _
  rw [integral_sum_finset _ fun k _ ↦ hk_int k]
  simp_rw [hk_eq]
  simp

/-! ### Section II: Rician RIS-BS Channel Decomposition and Global End-to-End Channel -/

/-- Known specular line-of-sight (LoS) RIS-BS channel matrix
$\bar{\mathbf{H}}^{\mathrm{BR}} = \sqrt{\bar{\beta}^{\mathrm{BR}}}\,\mathbf{a}^{\mathrm{B}}
(\bar{\phi}^{\mathrm{B}}, \bar{\theta}^{\mathrm{B}})\,\mathbf{a}^{\mathrm{R}\dagger}
(\bar{\phi}^{\mathrm{R}}, \bar{\theta}^{\mathrm{R}}) \in \mathbb{C}^{M \times N}$. -/
noncomputable def losChannelBR {M N : ℕ} (betaBarBR : ℝ) (aB : Fin M → ℂ) (aR : Fin N → ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  (↑(Real.sqrt betaBarBR) : ℂ) • Matrix.vecMulVec aB (star aR)

@[simp] theorem losChannelBR_apply {M N : ℕ} (betaBarBR : ℝ) (aB : Fin M → ℂ) (aR : Fin N → ℂ)
    (m : Fin M) (n : Fin N) :
    losChannelBR betaBarBR aB aR m n = ↑(Real.sqrt betaBarBR) * aB m * star (aR n) := by
  simp only [losChannelBR, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  ring

/-- Entry evaluation of the Hermitian transpose $\bar{\mathbf{H}}^{\mathrm{BR}\dagger}$. -/
theorem conjTranspose_losChannelBR_apply {M N : ℕ} (betaBarBR : ℝ) (aB : Fin M → ℂ)
    (aR : Fin N → ℂ) (n : Fin N) (m : Fin M) :
    (losChannelBR betaBarBR aB aR).conjTranspose n m =
      ↑(Real.sqrt betaBarBR) * aR n * star (aB m) := by
  rw [Matrix.conjTranspose_apply, losChannelBR_apply]
  simp only [star_mul', star_star]
  rw [Complex.star_def, Complex.conj_ofReal]
  ring

/-- Gram matrix identity for the specular RIS-BS channel:
$(\bar{\mathbf{H}}^{\mathrm{BR}\dagger} \bar{\mathbf{H}}^{\mathrm{BR}})_{i,k} =
M \bar{\beta}^{\mathrm{BR}} a^{\mathrm{R}}_i (a^{\mathrm{R}}_k)^*$ whenever
$\bar{\beta}^{\mathrm{BR}} \ge 0$ and $\mathbf{a}^{\mathrm{B}}$ has unit-modulus entries. -/
theorem conjTranspose_mul_losChannelBR {M N : ℕ} {betaBarBR : ℝ} (hbeta : 0 ≤ betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) (aR : Fin N → ℂ) (i k : Fin N) :
    ((losChannelBR betaBarBR aB aR).conjTranspose * losChannelBR betaBarBR aB aR) i k =
      (M : ℂ) * ↑betaBarBR * aR i * star (aR k) := by
  rw [Matrix.mul_apply]
  have hsqrt : (↑(Real.sqrt betaBarBR) : ℂ) * ↑(Real.sqrt betaBarBR) = ↑betaBarBR := by
    exact_mod_cast Real.mul_self_sqrt hbeta
  calc
    (∑ m : Fin M,
        (losChannelBR betaBarBR aB aR).conjTranspose i m * losChannelBR betaBarBR aB aR m k)
      = ∑ _m : Fin M, ↑betaBarBR * aR i * star (aR k) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [conjTranspose_losChannelBR_apply, losChannelBR_apply]
        have hterm :
            ↑(Real.sqrt betaBarBR) * aR i * star (aB m) *
                (↑(Real.sqrt betaBarBR) * aB m * star (aR k)) =
              (↑(Real.sqrt betaBarBR) * ↑(Real.sqrt betaBarBR)) * aR i * star (aR k) *
                (star (aB m) * aB m) := by ring
        rw [hterm, hsqrt, star_mul_self_of_isUnitModulusVec haB m, mul_one]
    _ = (M : ℂ) * ↑betaBarBR * aR i * star (aR k) := by
        simp; ring

/-- Unknown scattered RIS-BS channel matrix
$\tilde{\mathbf{H}}^{\mathrm{BR}} = \sum_{c=1}^{C^{\mathrm{BR}}} \sum_{s=1}^{S^{\mathrm{BR}}}
\gamma^{\mathrm{BR}}_{c,s} \mathbf{a}^{\mathrm{B}}(\phi^{\mathrm{B}}_{c,s},
\theta^{\mathrm{B}}_{c,s}) \mathbf{a}^{\mathrm{R}\dagger}(\phi^{\mathrm{R}}_{c,s},
\theta^{\mathrm{R}}_{c,s}) \in \mathbb{C}^{M \times N}$. -/
def scatteredChannelBR {C S M N : ℕ} (gamma : Fin C → Fin S → ℂ)
    (aB : Fin C → Fin S → Fin M → ℂ) (aR : Fin C → Fin S → Fin N → ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  ∑ c : Fin C, ∑ s : Fin S, gamma c s • Matrix.vecMulVec (aB c s) (star (aR c s))

@[simp] theorem scatteredChannelBR_apply {C S M N : ℕ} (gamma : Fin C → Fin S → ℂ)
    (aB : Fin C → Fin S → Fin M → ℂ) (aR : Fin C → Fin S → Fin N → ℂ) (m : Fin M) (n : Fin N) :
    scatteredChannelBR gamma aB aR m n =
      ∑ c : Fin C, ∑ s : Fin S, gamma c s * aB c s m * star (aR c s n) := by
  simp only [scatteredChannelBR, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, mul_assoc]

/-- Full RIS-BS channel matrix $\mathbf{H}^{\mathrm{BR}} = \tilde{\mathbf{H}}^{\mathrm{BR}} +
\bar{\mathbf{H}}^{\mathrm{BR}}$ combining unknown scattered and known specular LoS components. -/
def channelBR {M N : ℕ} (Htilde Hbar : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  Htilde + Hbar

/-- Definitional unfolding of `channelBR`. -/
theorem channelBR_def {M N : ℕ} (Htilde Hbar : Matrix (Fin M) (Fin N) ℂ) :
    channelBR Htilde Hbar = Htilde + Hbar := by rfl

@[simp] theorem channelBR_apply {M N : ℕ} (Htilde Hbar : Matrix (Fin M) (Fin N) ℂ)
    (m : Fin M) (n : Fin N) :
    channelBR Htilde Hbar m n = Htilde m n + Hbar m n := by rfl

/-- Specular LoS RIS-BS pathloss component $\bar{\beta}^{\mathrm{BR}} =
K \beta^{\mathrm{BR}} / (K + 1)$ for Rician factor $K$. -/
noncomputable def losPathloss (K betaBR : ℝ) : ℝ :=
  K * betaBR / (K + 1)

/-- Definitional unfolding of `losPathloss`. -/
theorem losPathloss_def (K betaBR : ℝ) :
    losPathloss K betaBR = K * betaBR / (K + 1) := by rfl

/-- Scattered RIS-BS pathloss component $\tilde{\beta}^{\mathrm{BR}} =
\beta^{\mathrm{BR}} / (K + 1)$ for Rician factor $K$. -/
noncomputable def scatteredPathloss (K betaBR : ℝ) : ℝ :=
  betaBR / (K + 1)

/-- Definitional unfolding of `scatteredPathloss`. -/
theorem scatteredPathloss_def (K betaBR : ℝ) :
    scatteredPathloss K betaBR = betaBR / (K + 1) := by rfl

/-- The specular and scattered RIS-BS pathloss components sum to the total pathloss
$\bar{\beta}^{\mathrm{BR}} + \tilde{\beta}^{\mathrm{BR}} = \beta^{\mathrm{BR}}$ whenever
$K + 1 \ne 0$. -/
theorem losPathloss_add_scatteredPathloss {K : ℝ} (hK : K + 1 ≠ 0) (betaBR : ℝ) :
    losPathloss K betaBR + scatteredPathloss K betaBR = betaBR := by
  rw [losPathloss_def, scatteredPathloss_def, ← add_div]
  have hnum : K * betaBR + betaBR = (K + 1) * betaBR := by ring
  rw [hnum, mul_div_cancel_left₀ betaBR hK]

/-- The ratio of specular to scattered RIS-BS pathloss equals the Rician $K$-factor
$\bar{\beta}^{\mathrm{BR}} / \tilde{\beta}^{\mathrm{BR}} = K$ whenever $K + 1 \ne 0$ and
$\beta^{\mathrm{BR}} \ne 0$. -/
theorem losPathloss_div_scatteredPathloss {K betaBR : ℝ} (hK : K + 1 ≠ 0) (hb : betaBR ≠ 0) :
    losPathloss K betaBR / scatteredPathloss K betaBR = K := by
  rw [losPathloss_def, scatteredPathloss_def, div_div_div_cancel_right₀ hK,
    mul_div_cancel_right₀ K hb]

/-- The specular LoS pathloss $\bar{\beta}^{\mathrm{BR}}$ is nonnegative for $K \ge 0$ and
$\beta^{\mathrm{BR}} \ge 0$. -/
theorem losPathloss_nonneg {K betaBR : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ betaBR) :
    0 ≤ losPathloss K betaBR := by
  rw [losPathloss_def]
  exact div_nonneg (mul_nonneg hK hb) (by linarith)

/-- The scattered pathloss $\tilde{\beta}^{\mathrm{BR}}$ is nonnegative for $K \ge 0$ and
$\beta^{\mathrm{BR}} \ge 0$. -/
theorem scatteredPathloss_nonneg {K betaBR : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ betaBR) :
    0 ≤ scatteredPathloss K betaBR := by
  rw [scatteredPathloss_def]
  exact div_nonneg hb (by linarith)

/-- Global end-to-end uplink channel $\mathbf{h}^{\mathrm{TOT}} =
\mathbf{H}^{\mathrm{BR}} \bar{\boldsymbol{\Phi}} \mathbf{h}^{\mathrm{RU}} +
\mathbf{h}^{\mathrm{BU}} \in \mathbb{C}^M$ for transmission RIS phase matrix
$\bar{\boldsymbol{\Phi}}$. -/
def totalChannel {M N : ℕ} (HBR : Matrix (Fin M) (Fin N) ℂ) (PhiBar : Matrix (Fin N) (Fin N) ℂ)
    (hRU : Fin N → ℂ) (hBU : Fin M → ℂ) : Fin M → ℂ :=
  (HBR * PhiBar).mulVec hRU + hBU

/-- Definitional unfolding of `totalChannel`. -/
theorem totalChannel_def {M N : ℕ} (HBR : Matrix (Fin M) (Fin N) ℂ)
    (PhiBar : Matrix (Fin N) (Fin N) ℂ) (hRU : Fin N → ℂ) (hBU : Fin M → ℂ) :
    totalChannel HBR PhiBar hRU hBU = (HBR * PhiBar).mulVec hRU + hBU := by rfl

/-- Decomposition of the global channel $\mathbf{h}^{\mathrm{TOT}}$ under the Rician split
$\mathbf{H}^{\mathrm{BR}} = \tilde{\mathbf{H}}^{\mathrm{BR}} + \bar{\mathbf{H}}^{\mathrm{BR}}$. -/
theorem totalChannel_channelBR {M N : ℕ} (Htilde Hbar : Matrix (Fin M) (Fin N) ℂ)
    (PhiBar : Matrix (Fin N) (Fin N) ℂ) (hRU : Fin N → ℂ) (hBU : Fin M → ℂ) :
    totalChannel (channelBR Htilde Hbar) PhiBar hRU hBU =
      (Htilde * PhiBar).mulVec hRU + (Hbar * PhiBar).mulVec hRU + hBU := by
  rw [totalChannel_def, channelBR_def, Matrix.add_mul, Matrix.add_mulVec, add_assoc]

end Papers.arxiv_2210_09605
