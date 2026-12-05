module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Kariminezhad, Soheil Gherekhloo,
Aydin Sezgin, "Contact-less Material Probing with Distributed Sensors: Joint Sensing and
Communication Optimization", arXiv:2205.08263 (v1), https://arxiv.org/abs/2205.08263.
Original paper copyright (c) 2022 Ali Kariminezhad, Soheil Gherekhloo, Aydin Sezgin,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Contact-less Material Probing with Distributed Sensors: System Model and Pre-Processing

Formalization of Sections II and III of
Ali Kariminezhad, Soheil Gherekhloo, and Aydin Sezgin, *Contact-less Material Probing with
Distributed Sensors: Joint Sensing and Communication Optimization* (`arXiv:2205.08263v1`) in
`namespace Papers.arxiv_2205_08263`.

## Main declarations

- **Distance Path Loss and 2D Uniform Planar Antenna Array (Section II, Eq. (1))**:
  - `pathLoss`: distance-dependent path loss $\nu_j = r_j^{-\gamma}$ with positivity, nonnegativity,
    reference-distance identity $\nu_j = 1$ at $r_j = 1$, attenuation bound $\nu_j \le 1$ for
    $r_j \ge 1$ and $\gamma \ge 0$, and free-space specialization $\gamma = 2$.
  - `unitPlanarSteeringVec`, `planarSteeringVec`: unit-modulus and path-loss-weighted 2D uniform
    planar antenna array steering vectors $\mathbf{a}_i \in \mathbb{C}^{M \times M'}$ (Eq. (1)),
    with component evaluations and closed-form squared $\ell_2$-norm
    $\|\mathbf{a}_i\|_2^2 = M M' \nu_i$.
- **Transmit, Backscattered, Sensor, and Virtual MAC with Interference (VMACI) Signals
  (Section II, Eqs. (2)–(9))**:
  - `transmitSignal` (Eq. (2)), `reflectedSignal` (Eq. (3)), `sensorSignal` (Eq. (4)),
    `fcSlotSignal` (Eq. (5)).
  - `stackSpaceTime`, `vmaciChannelVec` (Eq. (7), `\eqref{wi}`), `sensorStackedNoise`,
    `vmaciNoise` (Eq. (8), `\eqref{nPrime}`), `vmaciPostProcessed` (Eq. (6),
    `\eqref{fusionCenter}`), and `virtualSymbolPower` (Eq. (9)).
  - `stackSpaceTime_fcSlotSignal_eq`: algebraic equivalence between the time-stacked TDMA
    fusion-center received signals over $K$ time slots and the virtual multiple access channel with
    interference (VMACI) representation.
- **Maximum-Ratio Transmission (MRT) Pre-Processing and Incident Power Models
  (Section III, Eqs. (10)–(12))**:
  - `mrtBeamVec`: maximum-ratio transmission beamforming vector
    $\mathbf{u}_j = \mathbf{a}_j / \|\mathbf{a}_j\|_2$ (Eq. (10), `\eqref{Mrt1}`).
  - `coherentIncidentPower` ($\delta_i = |\mathbf{a}_i^H \mathbf{s}|^2$),
    `mrtIncidentPower` (incoherent multi-beam MRT power
    $\sum_{i=1}^{N^t} p_i |\mathbf{a}_j^H \mathbf{u}_i|^2$),
    `paperIncidentPower` (literal Eqs. (11)–(12), `\eqref{pPrime1}` and `\eqref{pPrime2}`), and
    `paperPowerGain` (linear coefficient matrix expressing $\delta_j$ as a positive linear
    combination of transmit powers $p_i$).
  - `paperIncidentPower_eq_mrtIncidentPower_of_nu_eq_one`,
    `coherentIncidentPower_eq_mrtIncidentPower_of_subsingleton`, and
    `exists_clutter_paperIncidentPower_ne_coherentIncidentPower`.

## Source correspondence

- Section II, Eq. (1): `unitPlanarSteeringVec`, `planarSteeringVec`,
  `pathLoss`.
- Section II, Eqs. (2)–(5): `transmitSignal`, `reflectedSignal`,
  `sensorSignal`, `fcSlotSignal`.
- Section II, Eqs. (6)–(9) (`\eqref{fusionCenter}`, `\eqref{wi}`,
  `\eqref{nPrime}`): `vmaciPostProcessed`, `vmaciChannelVec`, `sensorStackedNoise`, `vmaciNoise`,
  `stackSpaceTime_fcSlotSignal_eq`, `virtualSymbolPower`.
- Section III, Eqs. (10)–(12) (`\eqref{Mrt1}`, `\eqref{pPrime1}`,
  `\eqref{pPrime2}`): `mrtBeamVec`, `coherentIncidentPower`, `mrtIncidentPower`,
  `paperIncidentPower`, `paperPowerGain`.

## Formalization notes

In Section II, Eq. (1), the steering vector $\mathbf{a}_j \in \mathbb{C}^{M M'}$ is defined with
the path-loss amplitude factor $\sqrt{\nu_j}$ already included, so
$\|\mathbf{a}_j\|_2^2 = M M' \nu_j$ and
$\mathbf{u}_j = \mathbf{a}_j / \|\mathbf{a}_j\|_2 = (M M' \nu_j)^{-1/2} \mathbf{a}_j$ (Eq. (10)).
In Section III, Eqs. (11)–(12) (`\eqref{pPrime1}`–`\eqref{pPrime2}`), the paper writes an
additional outer factor $\nu_j$ in front of
$M M' p_j + \sum_{i \neq j} p_i \mathbf{a}_j^H \mathbf{u}_i \mathbf{u}_i^H \mathbf{a}_j$ and
$\sum_i p_i \mathbf{a}_j^H \mathbf{u}_i \mathbf{u}_i^H \mathbf{a}_j$, which double-counts $\nu_j$
on the cross-beam and clutter leakage terms whenever $\mathbf{a}_j$ inside
$\mathbf{a}_j^H \mathbf{u}_i$ already carries $\sqrt{\nu_j}$ (and also drops cross-beam phase
coherence from $|\mathbf{a}_j^H \sum_i \sqrt{p_i} \mathbf{u}_i|^2$ when $N^t > 1$). We formalize
both the physical multi-beam MRT power `mrtIncidentPower` (together with its exact factorizations in
`mrtIncidentPower_target_eq` and `mrtIncidentPower_target_eq_mul_nu`) and the paper's literal
display `paperIncidentPower`, prove their agreement at unit path loss $\nu_j = 1$
(`paperIncidentPower_eq_mrtIncidentPower_of_nu_eq_one`), and provide a concrete
$N^t = 1, N^c = 1, M = M' = 2$ discrepancy witness at $r_2 = 2, \gamma = 2$
(`exists_clutter_paperIncidentPower_ne_coherentIncidentPower`).
-/

@[expose] public section

namespace Papers.arxiv_2205_08263

open scoped InnerProductSpace

/-! ### Section II: Distance Path Loss -/

/-- Distance-dependent path loss $\nu_j = r_j^{-\gamma}$ towards an object at distance $r_j$ with
path-loss exponent $\gamma$ (Section II, line 152 of `arXiv:2205.08263v1`). -/
noncomputable def pathLoss (r γ : ℝ) : ℝ :=
  r ^ (-γ)

/-- Definitional expansion of `pathLoss`. -/
theorem pathLoss_def (r γ : ℝ) : pathLoss r γ = r ^ (-γ) := rfl

/-- The path loss $\nu = r^{-\gamma}$ is strictly positive for any positive distance $r > 0$. -/
theorem pathLoss_pos {r : ℝ} (hr : 0 < r) (γ : ℝ) : 0 < pathLoss r γ :=
  Real.rpow_pos_of_pos hr (-γ)

/-- The path loss $\nu = r^{-\gamma}$ is nonnegative for any nonnegative distance $r \ge 0$. -/
theorem pathLoss_nonneg {r : ℝ} (hr : 0 ≤ r) (γ : ℝ) : 0 ≤ pathLoss r γ :=
  Real.rpow_nonneg hr (-γ)

/-- An object at the unit reference distance $r = 1$ suffers no path loss ($\nu = 1$,
Section II, line 154). -/
@[simp, grind =]
theorem pathLoss_one (γ : ℝ) : pathLoss 1 γ = 1 := by
  simp [pathLoss]

/-- For objects at distance $r \ge 1$ and nonnegative path-loss exponent $\gamma \ge 0$, the path
loss satisfies $\nu = r^{-\gamma} \le 1$ (Section II, line 152). -/
theorem pathLoss_le_one {r γ : ℝ} (hr : 1 ≤ r) (hγ : 0 ≤ γ) : pathLoss r γ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.mpr hγ)

/-- Free-space line-of-sight path loss with $\gamma = 2$ (Section II, line 154). -/
theorem pathLoss_freeSpace (r : ℝ) : pathLoss r 2 = r ^ (-2 : ℝ) := rfl

/-! ### Section II: 2D Uniform Planar Antenna Array Steering Vector (Eq. (1)) -/

/-- Unit-modulus 2D uniform planar antenna array response vector in $\mathbb{C}^{M \times M'}$
with half-wavelength inter-element spacing at azimuth angle $\theta$ and elevation angle $\phi$
(the bracketed vector in Eq. (1) of `arXiv:2205.08263v1`). -/
noncomputable def unitPlanarSteeringVec {M M' : ℕ} (θ φ : ℝ) :
    EuclideanSpace ℂ (Fin M × Fin M') :=
  WithLp.toLp 2 fun m ↦
    Complex.exp (Complex.I * Real.pi *
      ((m.1 : ℝ) * Real.sin θ * Real.sin φ + (m.2 : ℝ) * Real.cos φ))

/-- Steering vector $\mathbf{a}_i \in \mathbb{C}^{M \times M'}$ of an $M \times M'$ uniform planar
antenna array including path loss $\nu_i$ at azimuth angle $\theta_i$ and elevation angle $\phi_i$
(Eq. (1) of `arXiv:2205.08263v1`). -/
noncomputable def planarSteeringVec {M M' : ℕ} (ν θ φ : ℝ) :
    EuclideanSpace ℂ (Fin M × Fin M') :=
  (Real.sqrt ν : ℂ) • unitPlanarSteeringVec θ φ

/-- Component evaluation of `unitPlanarSteeringVec` at antenna index $(m, m')$. -/
@[simp, grind =]
theorem unitPlanarSteeringVec_apply {M M' : ℕ} (θ φ : ℝ) (m : Fin M × Fin M') :
    unitPlanarSteeringVec θ φ m =
      Complex.exp (Complex.I * Real.pi *
        ((m.1 : ℝ) * Real.sin θ * Real.sin φ + (m.2 : ℝ) * Real.cos φ)) :=
  rfl

/-- Component evaluation of `planarSteeringVec` at antenna index $(m, m')$, matching Eq. (1). -/
@[simp, grind =]
theorem planarSteeringVec_apply {M M' : ℕ} (ν θ φ : ℝ) (m : Fin M × Fin M') :
    planarSteeringVec ν θ φ m =
      (Real.sqrt ν : ℂ) *
        Complex.exp (Complex.I * Real.pi *
          ((m.1 : ℝ) * Real.sin θ * Real.sin φ + (m.2 : ℝ) * Real.cos φ)) :=
  rfl

/-- Every antenna entry of `unitPlanarSteeringVec` has unit complex modulus. -/
theorem norm_unitPlanarSteeringVec_apply {M M' : ℕ} (θ φ : ℝ) (m : Fin M × Fin M') :
    ‖unitPlanarSteeringVec θ φ m‖ = 1 := by
  rw [unitPlanarSteeringVec_apply]
  have h :
      Complex.I * Real.pi * ((m.1 : ℝ) * Real.sin θ * Real.sin φ + (m.2 : ℝ) * Real.cos φ) =
        ((Real.pi * ((m.1 : ℝ) * Real.sin θ * Real.sin φ + (m.2 : ℝ) * Real.cos φ) : ℝ) : ℂ) *
          Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The squared $\ell_2$-norm of `unitPlanarSteeringVec` on an $M \times M'$ array equals the
number of antenna elements $M M'$. -/
@[simp, grind =]
theorem norm_sq_unitPlanarSteeringVec {M M' : ℕ} (θ φ : ℝ) :
    ‖unitPlanarSteeringVec (M := M) (M' := M') θ φ‖ ^ 2 = (M * M' : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [norm_unitPlanarSteeringVec_apply, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_one]

/-- The squared $\ell_2$-norm of `planarSteeringVec` with path loss $\nu \ge 0$ equals $M M' \nu$
(used in Eq. (10), `\eqref{Mrt1}`). -/
@[simp, grind =]
theorem norm_sq_planarSteeringVec {M M' : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (θ φ : ℝ) :
    ‖planarSteeringVec (M := M) (M' := M') ν θ φ‖ ^ 2 = (M * M' : ℝ) * ν := by
  rw [planarSteeringVec, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg ν), Real.sq_sqrt hν, norm_sq_unitPlanarSteeringVec,
    mul_comm]

/-- The $\ell_2$-norm of `planarSteeringVec` with path loss $\nu \ge 0$ is $\sqrt{M M' \nu}$
(Eq. (10), `\eqref{Mrt1}`). -/
theorem norm_planarSteeringVec {M M' : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (θ φ : ℝ) :
    ‖planarSteeringVec (M := M) (M' := M') ν θ φ‖ = Real.sqrt ((M * M' : ℝ) * ν) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planarSteeringVec hν]

/-- For a nonempty array ($M > 0, M' > 0$) and positive path loss ($\nu > 0$), the steering vector
`planarSteeringVec` is nonzero. -/
theorem planarSteeringVec_ne_zero {M M' : ℕ} {ν : ℝ} (hM : 0 < M) (hM' : 0 < M') (hν : 0 < ν)
    (θ φ : ℝ) : planarSteeringVec (M := M) (M' := M') ν θ φ ≠ 0 := by
  intro h
  have hsq := norm_sq_planarSteeringVec (M := M) (M' := M') (le_of_lt hν) θ φ
  rw [h, norm_zero, sq, mul_zero] at hsq
  have hpos : (0 : ℝ) < (M * M' : ℝ) * ν := by positivity
  linarith

/-! ### Section II: Transmit, Backscattered, Sensor, and VMACI Signals (Eqs. (2)–(9)) -/

/-- Multi-antenna transmit signal $\mathbf{s} = \sum_{j=1}^{N^t} \sqrt{p_j}\,\mathbf{u}_j$ formed
from beamforming vectors $\mathbf{u}_j$ and power allocations $p_j$ (Eq. (2) of
`arXiv:2205.08263v1`). -/
noncomputable def transmitSignal {M M' N_t : ℕ}
    (u : Fin N_t → EuclideanSpace ℂ (Fin M × Fin M')) (p : Fin N_t → ℝ) :
    EuclideanSpace ℂ (Fin M × Fin M') :=
  ∑ j, (Real.sqrt (p j) : ℂ) • u j

/-- Definitional expansion of `transmitSignal`. -/
theorem transmitSignal_def {M M' N_t : ℕ}
    (u : Fin N_t → EuclideanSpace ℂ (Fin M × Fin M')) (p : Fin N_t → ℝ) :
    transmitSignal u p = ∑ j, (Real.sqrt (p j) : ℂ) • u j :=
  rfl

/-- Component evaluation of `transmitSignal` at antenna index $m$. -/
@[simp, grind =]
theorem transmitSignal_apply {M M' N_t : ℕ}
    (u : Fin N_t → EuclideanSpace ℂ (Fin M × Fin M')) (p : Fin N_t → ℝ)
    (m : Fin M × Fin M') :
    transmitSignal u p m = ∑ j, (Real.sqrt (p j) : ℂ) * u j m := by
  simp [transmitSignal]

/-- Reflected (or radiated) signal $x_i = \mathbf{a}_i^H \mathbf{s} l_i$ from object $i$ with
steering vector $\mathbf{a}_i$, transmit signal $\mathbf{s}$, and random reflection coefficient
$l_i \in \mathbb{C}$ (Eq. (3) of `arXiv:2205.08263v1`). -/
noncomputable def reflectedSignal {ι : Type*} [Fintype ι]
    (a s : EuclideanSpace ℂ ι) (l : ℂ) : ℂ :=
  ⟪a, s⟫_ℂ * l

/-- Definitional expansion of `reflectedSignal`. -/
theorem reflectedSignal_def {ι : Type*} [Fintype ι]
    (a s : EuclideanSpace ℂ ι) (l : ℂ) :
    reflectedSignal a s l = ⟪a, s⟫_ℂ * l :=
  rfl

/-- Signal $y_k = \sum_{i=1}^N g_{i k} x_i + n_k$ received at sensor $k$ from all $N$ objects
with object-to-sensor channels $g_{i k}$ and additive sensor noise $n_k$ (Eq. (4) of
`arXiv:2205.08263v1`). -/
def sensorSignal {N : ℕ} (g_k : Fin N → ℂ) (x : Fin N → ℂ) (n_k : ℂ) : ℂ :=
  (∑ i, g_k i * x i) + n_k

/-- Definitional expansion of `sensorSignal`. -/
theorem sensorSignal_def {N : ℕ} (g_k : Fin N → ℂ) (x : Fin N → ℂ) (n_k : ℂ) :
    sensorSignal g_k x n_k = (∑ i, g_k i * x i) + n_k :=
  rfl

/-- Signal $\mathbf{y}_{\mathrm{fc}, k} = \sqrt{\alpha_k} \mathbf{f}_k (\sum_{i=1}^N g_{i k} x_i +
n_k) + \mathbf{n}_{\mathrm{fc}, k}$ received at the $R$-antenna fusion center in TDMA time slot $k$
(Eq. (5) of `arXiv:2205.08263v1`). -/
noncomputable def fcSlotSignal {N R : ℕ} (α_k : ℝ) (f_k : EuclideanSpace ℂ (Fin R))
    (g_k : Fin N → ℂ) (x : Fin N → ℂ) (n_k : ℂ) (n_fc_k : EuclideanSpace ℂ (Fin R)) :
    EuclideanSpace ℂ (Fin R) :=
  ((Real.sqrt α_k : ℂ) * sensorSignal g_k x n_k) • f_k + n_fc_k

/-- Definitional expansion of `fcSlotSignal`. -/
theorem fcSlotSignal_def {N R : ℕ} (α_k : ℝ) (f_k : EuclideanSpace ℂ (Fin R))
    (g_k : Fin N → ℂ) (x : Fin N → ℂ) (n_k : ℂ) (n_fc_k : EuclideanSpace ℂ (Fin R)) :
    fcSlotSignal α_k f_k g_k x n_k n_fc_k =
      ((Real.sqrt α_k : ℂ) * sensorSignal g_k x n_k) • f_k + n_fc_k :=
  rfl

/-- Component evaluation of `fcSlotSignal` at receive antenna $r$. -/
@[simp, grind =]
theorem fcSlotSignal_apply {N R : ℕ} (α_k : ℝ) (f_k : EuclideanSpace ℂ (Fin R))
    (g_k : Fin N → ℂ) (x : Fin N → ℂ) (n_k : ℂ) (n_fc_k : EuclideanSpace ℂ (Fin R))
    (r : Fin R) :
    fcSlotSignal α_k f_k g_k x n_k n_fc_k r =
      (Real.sqrt α_k : ℂ) * sensorSignal g_k x n_k * f_k r + n_fc_k r :=
  rfl

/-- Space-time stacking $[\mathbf{y}_1^T, \dots, \mathbf{y}_K^T]^T \in \mathbb{C}^{K \times R}$
of $K$ time-slot vectors in $\mathbb{C}^R$ into a single virtual array observation vector
(Section II, lines 181 and 197–198 of `arXiv:2205.08263v1`). -/
def stackSpaceTime {K R : ℕ} (y : Fin K → EuclideanSpace ℂ (Fin R)) :
    EuclideanSpace ℂ (Fin K × Fin R) :=
  WithLp.toLp 2 fun kr ↦ y kr.1 kr.2

/-- Component evaluation of `stackSpaceTime` at time-slot and antenna pair $(k, r)$. -/
@[simp, grind =]
theorem stackSpaceTime_apply {K R : ℕ} (y : Fin K → EuclideanSpace ℂ (Fin R))
    (kr : Fin K × Fin R) :
    stackSpaceTime y kr = y kr.1 kr.2 :=
  rfl

/-- Equivalent virtual MAC channel vector
$\mathbf{w}_i = [\sqrt{\alpha_1} g_{i 1} \mathbf{f}_1^T, \dots,
\sqrt{\alpha_K} g_{i K} \mathbf{f}_K^T]^T \in \mathbb{C}^{K \times R}$ for object $i$
(Eq. (7), `\eqref{wi}` of `arXiv:2205.08263v1`). -/
noncomputable def vmaciChannelVec {K R : ℕ} (α : Fin K → ℝ) (g_i : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) : EuclideanSpace ℂ (Fin K × Fin R) :=
  WithLp.toLp 2 fun kr ↦ (Real.sqrt (α kr.1) : ℂ) * g_i kr.1 * f kr.1 kr.2

/-- Component evaluation of `vmaciChannelVec` at $(k, r)$. -/
@[simp, grind =]
theorem vmaciChannelVec_apply {K R : ℕ} (α : Fin K → ℝ) (g_i : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (kr : Fin K × Fin R) :
    vmaciChannelVec α g_i f kr = (Real.sqrt (α kr.1) : ℂ) * g_i kr.1 * f kr.1 kr.2 :=
  rfl

/-- Inner product $\mathbf{w}_j^H \mathbf{w}_i = \sum_{k=1}^K \alpha_k \overline{g_{j k}} g_{i k}
\|\mathbf{f}_k\|_2^2$ between two VMACI channel vectors when $\alpha_k \ge 0$. -/
theorem inner_vmaciChannelVec {K R : ℕ} {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (g_j g_i : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    ⟪vmaciChannelVec α g_j f, vmaciChannelVec α g_i f⟫_ℂ =
      ∑ k : Fin K, (α k : ℂ) * star (g_j k) * g_i k * (‖f k‖ ^ 2 : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfk : (‖f k‖ : ℂ) ^ 2 = ∑ r : Fin R, f k r * star (f k r) := by
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.mul_conj']
    rfl
  rw [hfk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (Real.sqrt (α k) : ℂ) * g_i k * f k r *
      star ((Real.sqrt (α k) : ℂ) * g_j k * f k r) =
    (α k : ℂ) * star (g_j k) * g_i k * (f k r * star (f k r))
  have hstar : star (Real.sqrt (α k) : ℂ) = (Real.sqrt (α k) : ℂ) :=
    Complex.conj_ofReal _
  rw [star_mul, star_mul, hstar]
  have hsqrt : (Real.sqrt (α k) : ℂ) * (Real.sqrt (α k) : ℂ) = (α k : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (hα k)
  calc
    (Real.sqrt (α k) : ℂ) * g_i k * f k r *
        (star (f k r) * (star (g_j k) * (Real.sqrt (α k) : ℂ)))
      = ((Real.sqrt (α k) : ℂ) * (Real.sqrt (α k) : ℂ)) *
          star (g_j k) * g_i k * (f k r * star (f k r)) := by ring
    _ = (α k : ℂ) * star (g_j k) * g_i k * (f k r * star (f k r)) := by
      rw [hsqrt]

/-- Squared $\ell_2$-norm $\|\mathbf{w}_i\|_2^2 = \sum_{k=1}^K \alpha_k |g_{i k}|^2
\|\mathbf{f}_k\|_2^2$ of the VMACI channel vector when $\alpha_k \ge 0$. -/
theorem norm_sq_vmaciChannelVec {K R : ℕ} {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (g_i : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    ‖vmaciChannelVec α g_i f‖ ^ 2 =
      ∑ k : Fin K, α k * ‖g_i k‖ ^ 2 * ‖f k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [vmaciChannelVec_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg (α k)), Real.sq_sqrt (hα k)]

/-- Amplified and forwarded sensor noise vector
$\mathbf{n}_{\mathrm{s}} = [\sqrt{\alpha_1} n_1 \mathbf{f}_1^T, \dots,
\sqrt{\alpha_K} n_K \mathbf{f}_K^T]^T \in \mathbb{C}^{K \times R}$ across the $K$ TDMA slots
(first term of Eq. (8), `\eqref{nPrime}` of `arXiv:2205.08263v1`). -/
noncomputable def sensorStackedNoise {K R : ℕ} (α : Fin K → ℝ) (n_s : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) : EuclideanSpace ℂ (Fin K × Fin R) :=
  WithLp.toLp 2 fun kr ↦ (Real.sqrt (α kr.1) : ℂ) * n_s kr.1 * f kr.1 kr.2

/-- Component evaluation of `sensorStackedNoise` at $(k, r)$. -/
@[simp, grind =]
theorem sensorStackedNoise_apply {K R : ℕ} (α : Fin K → ℝ) (n_s : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (kr : Fin K × Fin R) :
    sensorStackedNoise α n_s f kr = (Real.sqrt (α kr.1) : ℂ) * n_s kr.1 * f kr.1 kr.2 :=
  rfl

/-- Total effective noise vector $\mathbf{n}' = \mathbf{n}_{\mathrm{s}} + \mathbf{n}_{\mathrm{fc}}
\in \mathbb{C}^{K \times R}$ at the fusion center over $K$ time slots (Eq. (8), `\eqref{nPrime}`
of `arXiv:2205.08263v1`). -/
noncomputable def vmaciNoise {K R : ℕ} (α : Fin K → ℝ) (n_s : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (n_fc : Fin K → EuclideanSpace ℂ (Fin R)) :
    EuclideanSpace ℂ (Fin K × Fin R) :=
  sensorStackedNoise α n_s f + stackSpaceTime n_fc

/-- Component evaluation of `vmaciNoise` at $(k, r)$. -/
@[simp, grind =]
theorem vmaciNoise_apply {K R : ℕ} (α : Fin K → ℝ) (n_s : Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (n_fc : Fin K → EuclideanSpace ℂ (Fin R))
    (kr : Fin K × Fin R) :
    vmaciNoise α n_s f n_fc kr =
      (Real.sqrt (α kr.1) : ℂ) * n_s kr.1 * f kr.1 kr.2 + n_fc kr.1 kr.2 :=
  rfl

/-- Stacking the $K$ TDMA time-slot received vectors $\mathbf{y}_{\mathrm{fc}, k}$ (Eq. (5)) yields
the virtual multiple access channel with interference (VMACI) superposition
$\sum_{i=1}^N (\mathbf{a}_i^H \mathbf{s}) l_i \mathbf{w}_i + \mathbf{n}'$ (Section II, lines
181–198 of `arXiv:2205.08263v1`). -/
theorem stackSpaceTime_fcSlotSignal_eq {M M' K R N : ℕ}
    (α : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (g : Fin N → Fin K → ℂ)
    (a : Fin N → EuclideanSpace ℂ (Fin M × Fin M'))
    (s : EuclideanSpace ℂ (Fin M × Fin M'))
    (l : Fin N → ℂ) (n_s : Fin K → ℂ)
    (n_fc : Fin K → EuclideanSpace ℂ (Fin R)) :
    stackSpaceTime (fun k ↦
      fcSlotSignal (α k) (f k) (fun i ↦ g i k)
        (fun i ↦ reflectedSignal (a i) s (l i)) (n_s k) (n_fc k)) =
      (∑ i : Fin N, (⟪a i, s⟫_ℂ * l i) • vmaciChannelVec α (g i) f) +
        vmaciNoise α n_s f n_fc := by
  ext ⟨k, r⟩
  simp only [stackSpaceTime_apply, fcSlotSignal_apply, sensorSignal, reflectedSignal,
    PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    vmaciChannelVec_apply, smul_eq_mul, vmaciNoise_apply, add_mul, mul_add, Finset.mul_sum,
    Finset.sum_mul, ← add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Post-processed output $z_j = \mathbf{v}_j^H (\sum_{i=1}^N \sqrt{\delta_i} l_i \mathbf{w}_i +
\mathbf{n}')$ for the $j$th target object at the fusion center (Eq. (6), `\eqref{fusionCenter}` of
`arXiv:2205.08263v1`). -/
noncomputable def vmaciPostProcessed {K R N N_t : ℕ}
    (V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R))
    (δ : Fin N → ℝ) (l : Fin N → ℂ)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (n' : EuclideanSpace ℂ (Fin K × Fin R)) (j : Fin N_t) : ℂ :=
  ⟪V j, (∑ i : Fin N, ((Real.sqrt (δ i) : ℂ) * l i) • w i) + n'⟫_ℂ

/-- Definitional expansion of `vmaciPostProcessed`. -/
theorem vmaciPostProcessed_def {K R N N_t : ℕ}
    (V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R))
    (δ : Fin N → ℝ) (l : Fin N → ℂ)
    (w : Fin N → EuclideanSpace ℂ (Fin K × Fin R))
    (n' : EuclideanSpace ℂ (Fin K × Fin R)) (j : Fin N_t) :
    vmaciPostProcessed V δ l w n' j =
      ⟪V j, (∑ i : Fin N, ((Real.sqrt (δ i) : ℂ) * l i) • w i) + n'⟫_ℂ :=
  rfl

/-- Power $e_i = \mathbb{E}\{|m_i|^2\} = \delta_i Q_i$ of the $i$th virtual symbol $m_i$ in the
VMACI representation, where $\delta_i$ is the received incident RF power at object $i$ and
$Q_i = \mathbb{E}\{|l_i|^2\}$ is the second-order moment of its reflection coefficient (Eq. (9) of
`arXiv:2205.08263v1`). -/
def virtualSymbolPower (δ_i Q_i : ℝ) : ℝ :=
  δ_i * Q_i

/-- Definitional expansion of `virtualSymbolPower`. -/
theorem virtualSymbolPower_def (δ_i Q_i : ℝ) :
    virtualSymbolPower δ_i Q_i = δ_i * Q_i :=
  rfl

/-! ### Section III: Pre-Processing — Maximum-Ratio Transmission and Incident Power -/

/-- Maximum-ratio transmission (MRT) beamforming vector $\mathbf{u}_j = \mathbf{a}_j /
\|\mathbf{a}_j\|_2$ aligned with steering vector $\mathbf{a}_j$ (Eq. (10), `\eqref{Mrt1}` of
`arXiv:2205.08263v1`). -/
noncomputable def mrtBeamVec {ι : Type*} [Fintype ι] (a : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  (‖a‖⁻¹ : ℝ) • a

/-- Definitional expansion of `mrtBeamVec`. -/
theorem mrtBeamVec_def {ι : Type*} [Fintype ι] (a : EuclideanSpace ℂ ι) :
    mrtBeamVec a = (‖a‖⁻¹ : ℝ) • a :=
  rfl

/-- Closed-form expression $\mathbf{u}_j = (M M' \nu_j)^{-1/2} \mathbf{a}_j$ for the MRT
beamforming vector of a 2D planar array steering vector with $\nu_j \ge 0$ (right-hand side of
Eq. (10), `\eqref{Mrt1}` of `arXiv:2205.08263v1`). -/
theorem mrtBeamVec_planarSteeringVec {M M' : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (θ φ : ℝ) :
    mrtBeamVec (planarSteeringVec (M := M) (M' := M') ν θ φ) =
      ((Real.sqrt ((M * M' : ℝ) * ν))⁻¹ : ℝ) •
        planarSteeringVec (M := M) (M' := M') ν θ φ := by
  rw [mrtBeamVec, norm_planarSteeringVec hν]

/-- When $\nu > 0$, the path-loss factor $\sqrt{\nu}$ cancels out of the MRT beamforming vector
$\mathbf{u}_j$, leaving $(M M')^{-1/2}$ times the unit-modulus steering vector
`unitPlanarSteeringVec`. -/
theorem mrtBeamVec_planarSteeringVec_eq_unit {M M' : ℕ} {ν : ℝ} (hν : 0 < ν) (θ φ : ℝ) :
    mrtBeamVec (planarSteeringVec (M := M) (M' := M') ν θ φ) =
      ((Real.sqrt (M * M' : ℝ))⁻¹ : ℝ) •
        unitPlanarSteeringVec (M := M) (M' := M') θ φ := by
  rw [mrtBeamVec_planarSteeringVec (le_of_lt hν), planarSteeringVec,
    Real.sqrt_mul (by positivity), mul_inv]
  ext m
  simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
  have hsqrt : (Real.sqrt ν : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hν).ne'
  push_cast
  calc
    ((Real.sqrt (M * M' : ℝ) : ℂ)⁻¹ * (Real.sqrt ν : ℂ)⁻¹) *
        ((Real.sqrt ν : ℂ) * unitPlanarSteeringVec θ φ m)
      = (Real.sqrt (M * M' : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt ν : ℂ)⁻¹ * (Real.sqrt ν : ℂ)) *
          unitPlanarSteeringVec θ φ m := by ring
    _ = (Real.sqrt (M * M' : ℝ) : ℂ)⁻¹ * unitPlanarSteeringVec θ φ m := by
      rw [inv_mul_cancel₀ hsqrt, mul_one]

/-- Any nonzero steering vector $\mathbf{a} \neq 0$ produces a unit-norm MRT beamforming vector
$\|\mathbf{u}\|_2 = 1$. -/
@[simp, grind =]
theorem norm_mrtBeamVec {ι : Type*} [Fintype ι] {a : EuclideanSpace ℂ ι} (ha : a ≠ 0) :
    ‖mrtBeamVec a‖ = 1 := by
  rw [mrtBeamVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

/-- For any steering vector $\mathbf{a}$, the squared self-projection onto its MRT beam satisfies
$|\mathbf{a}^H \mathbf{u}|^2 = \|\mathbf{a}\|_2^2$. -/
@[simp, grind =]
theorem norm_sq_inner_self_mrtBeamVec {ι : Type*} [Fintype ι] (a : EuclideanSpace ℂ ι) :
    ‖⟪a, mrtBeamVec a⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2 := by
  by_cases ha : a = 0
  · simp [ha, mrtBeamVec]
  · rw [mrtBeamVec, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_mul, norm_pow, Complex.norm_real, RCLike.norm_ofReal,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)), abs_of_nonneg (norm_nonneg a),
      sq (‖a‖), ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul, ← sq]

/-- Coherent incident RF power $\delta_i = |\mathbf{a}_i^H \mathbf{s}|^2$ received at object $i$
from transmit waveform $\mathbf{s}$ (Section II, line 188 of `arXiv:2205.08263v1`). -/
noncomputable def coherentIncidentPower {ι : Type*} [Fintype ι]
    (a s : EuclideanSpace ℂ ι) : ℝ :=
  ‖⟪a, s⟫_ℂ‖ ^ 2

/-- Definitional expansion of `coherentIncidentPower`. -/
theorem coherentIncidentPower_def {ι : Type*} [Fintype ι]
    (a s : EuclideanSpace ℂ ι) :
    coherentIncidentPower a s = ‖⟪a, s⟫_ℂ‖ ^ 2 :=
  rfl

/-- Incoherent multi-beam MRT incident power
$\sum_{i=1}^{N^t} p_i |\mathbf{a}_j^H \mathbf{u}_i|^2 = \sum_{i=1}^{N^t} p_i
\mathbf{a}_j^H \mathbf{u}_i \mathbf{u}_i^H \mathbf{a}_j$ at object $j \in \mathcal{N} =
\mathcal{N}^t \cup \mathcal{N}^c$ under MRT beamforming $\mathbf{u}_i =
\mathrm{mrtBeamVec}(\mathbf{a}_i)$ (Section III of `arXiv:2205.08263v1`). -/
noncomputable def mrtIncidentPower {M M' N_t N_c : ℕ}
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (p : Fin N_t → ℝ) (j : Fin (N_t + N_c)) : ℝ :=
  ∑ i : Fin N_t, p i * ‖⟪a j, mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2

/-- Definitional expansion of `mrtIncidentPower`. -/
theorem mrtIncidentPower_def {M M' N_t N_c : ℕ}
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (p : Fin N_t → ℝ) (j : Fin (N_t + N_c)) :
    mrtIncidentPower a p j =
      ∑ i : Fin N_t, p i * ‖⟪a j, mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2 :=
  rfl

/-- Decomposition of `mrtIncidentPower` at target $j \in \mathcal{N}^t$ into its direct MRT array
gain term $\nu_j M M' p_j$ and multi-beam interference $\sum_{i \neq j} p_i
|\mathbf{a}_j^H \mathbf{u}_i|^2$ when $\mathbf{a}_k$ are planar array steering vectors with
$\nu_j \ge 0$. -/
theorem mrtIncidentPower_target_eq {M M' N_t N_c : ℕ}
    (ν θ φ : Fin (N_t + N_c) → ℝ) (p : Fin N_t → ℝ) (j : Fin N_t)
    (hν : 0 ≤ ν (Fin.castAdd N_c j)) :
    let a := fun k ↦ planarSteeringVec (M := M) (M' := M') (ν k) (θ k) (φ k)
    mrtIncidentPower a p (Fin.castAdd N_c j) =
      ν (Fin.castAdd N_c j) * ((M * M' : ℝ) * p j) +
        ∑ i ∈ Finset.univ.erase j,
          p i * ‖⟪a (Fin.castAdd N_c j), mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2 := by
  intro a
  rw [mrtIncidentPower, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  rw [norm_sq_inner_self_mrtBeamVec, norm_sq_planarSteeringVec hν]
  ring

/-- Factorization of `mrtIncidentPower` at target $j \in \mathcal{N}^t$ pulling out the path loss
$\nu_j$ across both the direct gain $M M' p_j$ and the unit-steering-vector cross-beam terms. -/
theorem mrtIncidentPower_target_eq_mul_nu {M M' N_t N_c : ℕ}
    (ν θ φ : Fin (N_t + N_c) → ℝ) (p : Fin N_t → ℝ) (j : Fin N_t)
    (hν : 0 ≤ ν (Fin.castAdd N_c j)) :
    let a := fun k ↦ planarSteeringVec (M := M) (M' := M') (ν k) (θ k) (φ k)
    mrtIncidentPower a p (Fin.castAdd N_c j) =
      ν (Fin.castAdd N_c j) *
        ((M * M' : ℝ) * p j +
          ∑ i ∈ Finset.univ.erase j,
            p i *
              ‖⟪unitPlanarSteeringVec (θ (Fin.castAdd N_c j)) (φ (Fin.castAdd N_c j)),
                mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2) := by
  intro a
  rw [mrtIncidentPower_target_eq ν θ φ p j hν, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [a]
  rw [planarSteeringVec, inner_smul_left, Complex.conj_ofReal, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hν]
  ring

/-- Incident signal power $\delta_j$ at object $j \in \mathcal{N} = \mathcal{N}^t \cup
\mathcal{N}^c$ as written literally in Eqs. (11)–(12) (`\eqref{pPrime1}`–`\eqref{pPrime2}`) of
`arXiv:2205.08263v1`, with an explicit outer factor $\nu_j$ multiplying both target and clutter
expressions. -/
noncomputable def paperIncidentPower {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (p : Fin N_t → ℝ) : Fin (N_t + N_c) → ℝ :=
  Fin.addCases
    (fun j ↦
      ν (Fin.castAdd N_c j) *
        ((M * M' : ℝ) * p j +
          ∑ i ∈ Finset.univ.erase j,
            p i * ‖⟪a (Fin.castAdd N_c j), mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2))
    (fun c ↦
      ν (Fin.natAdd N_t c) *
        ∑ i : Fin N_t,
          p i * ‖⟪a (Fin.natAdd N_t c), mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2)

/-- Evaluation of `paperIncidentPower` at a target object $j \in \mathcal{N}^t$, matching
Eq. (11) (`\eqref{pPrime1}`) of `arXiv:2205.08263v1`. -/
@[simp, grind =]
theorem paperIncidentPower_castAdd {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (p : Fin N_t → ℝ) (j : Fin N_t) :
    paperIncidentPower ν a p (Fin.castAdd N_c j) =
      ν (Fin.castAdd N_c j) *
        ((M * M' : ℝ) * p j +
          ∑ i ∈ Finset.univ.erase j,
            p i * ‖⟪a (Fin.castAdd N_c j), mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2) := by
  simp [paperIncidentPower]

/-- Evaluation of `paperIncidentPower` at a clutter object $c \in \mathcal{N}^c$, matching
Eq. (12) (`\eqref{pPrime2}`) of `arXiv:2205.08263v1`. -/
@[simp, grind =]
theorem paperIncidentPower_natAdd {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (p : Fin N_t → ℝ) (c : Fin N_c) :
    paperIncidentPower ν a p (Fin.natAdd N_t c) =
      ν (Fin.natAdd N_t c) *
        ∑ i : Fin N_t,
          p i * ‖⟪a (Fin.natAdd N_t c), mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2 := by
  simp [paperIncidentPower]

/-- Effective beam-to-object power gain coefficient $G_{j, i}$ from transmit beam $i \in
\mathcal{N}^t$ to object $j \in \mathcal{N}$ in Eqs. (11)–(12) (`\eqref{pPrime1}`–`\eqref{pPrime2}`)
so that $\delta_j = \sum_{i=1}^{N^t} G_{j, i} p_i$. -/
noncomputable def paperPowerGain {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (j : Fin (N_t + N_c)) (i : Fin N_t) : ℝ :=
  Fin.addCases
    (fun j' ↦
      if i = j' then
        ν (Fin.castAdd N_c j') * (M * M' : ℝ)
      else
        ν (Fin.castAdd N_c j') *
          ‖⟪a (Fin.castAdd N_c j'), mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2)
    (fun c ↦
      ν (Fin.natAdd N_t c) *
        ‖⟪a (Fin.natAdd N_t c), mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2)
    j

/-- Evaluation of `paperPowerGain` at a target object $j \in \mathcal{N}^t$. -/
@[simp, grind =]
theorem paperPowerGain_castAdd {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (j i : Fin N_t) :
    paperPowerGain ν a (Fin.castAdd N_c j) i =
      if i = j then
        ν (Fin.castAdd N_c j) * (M * M' : ℝ)
      else
        ν (Fin.castAdd N_c j) *
          ‖⟪a (Fin.castAdd N_c j), mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2 := by
  simp [paperPowerGain]

/-- Evaluation of `paperPowerGain` at a clutter object $c \in \mathcal{N}^c$. -/
@[simp, grind =]
theorem paperPowerGain_natAdd {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (c : Fin N_c) (i : Fin N_t) :
    paperPowerGain ν a (Fin.natAdd N_t c) i =
      ν (Fin.natAdd N_t c) *
        ‖⟪a (Fin.natAdd N_t c), mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2 := by
  simp [paperPowerGain]

/-- The incident power `paperIncidentPower` is a linear combination $\delta_j =
\sum_{i=1}^{N^t} G_{j, i} p_i$ of the transmit powers $p_i$ with coefficients `paperPowerGain`. -/
theorem paperIncidentPower_eq_sum_paperPowerGain {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (p : Fin N_t → ℝ) (j : Fin (N_t + N_c)) :
    paperIncidentPower ν a p j = ∑ i : Fin N_t, paperPowerGain ν a j i * p i := by
  refine Fin.addCases (fun j' ↦ ?_) (fun c ↦ ?_) j
  · rw [paperIncidentPower_castAdd, ← Finset.add_sum_erase _ _ (Finset.mem_univ j')]
    simp only [paperPowerGain_castAdd, ↓reduceIte, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j' := Finset.ne_of_mem_erase hi
      simp only [hij, ↓reduceIte]
      ring
  · rw [paperIncidentPower_natAdd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [paperPowerGain_natAdd]
    ring

/-- Every gain coefficient `paperPowerGain` is nonnegative when the path loss $\nu_j \ge 0$. -/
theorem paperPowerGain_nonneg {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    {j : Fin (N_t + N_c)} (hν : 0 ≤ ν j) (i : Fin N_t) :
    0 ≤ paperPowerGain ν a j i := by
  revert hν
  refine Fin.addCases (fun j' hν ↦ ?_) (fun c hν ↦ ?_) j
  · rw [paperPowerGain_castAdd]
    split_ifs <;> positivity
  · rw [paperPowerGain_natAdd]
    positivity

/-- The direct MRT gain coefficient $G_{j, j} = \nu_j M M'$ for target $j \in \mathcal{N}^t$ is
strictly positive when $M > 0, M' > 0,$ and $\nu_j > 0$. -/
theorem paperPowerGain_self_pos {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (j : Fin N_t) (hM : 0 < M) (hM' : 0 < M') (hν : 0 < ν (Fin.castAdd N_c j)) :
    0 < paperPowerGain ν a (Fin.castAdd N_c j) j := by
  simp only [paperPowerGain_castAdd, ↓reduceIte]
  positivity

/-- The incident power `paperIncidentPower` is nonnegative whenever $\nu_j \ge 0$ and all transmit
powers satisfy $p_i \ge 0$. -/
theorem paperIncidentPower_nonneg {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (p : Fin N_t → ℝ) {j : Fin (N_t + N_c)}
    (hν : 0 ≤ ν j) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ paperIncidentPower ν a p j := by
  rw [paperIncidentPower_eq_sum_paperPowerGain]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (paperPowerGain_nonneg ν a hν i) (hp i)

/-- At any target $j \in \mathcal{N}^t$ with positive array dimensions $M, M' > 0$, positive path
loss $\nu_j > 0$, nonnegative transmit powers $p_i \ge 0$, and positive target power $p_j > 0$,
the incident power $\delta_j$ in Eq. (11) is strictly positive. -/
theorem paperIncidentPower_pos_of_pos {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ)
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (p : Fin N_t → ℝ) (j : Fin N_t)
    (hM : 0 < M) (hM' : 0 < M') (hν : 0 < ν (Fin.castAdd N_c j))
    (hp : ∀ i, 0 ≤ p i) (hpj : 0 < p j) :
    0 < paperIncidentPower ν a p (Fin.castAdd N_c j) := by
  rw [paperIncidentPower_eq_sum_paperPowerGain, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  refine add_pos_of_pos_of_nonneg
    (mul_pos (paperPowerGain_self_pos ν a j hM hM' hν) hpj) ?_
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (paperPowerGain_nonneg ν a (le_of_lt hν) i) (hp i)

/-- When $\nu_j = 1$ (unit reference distance $r_j = 1$) and $\mathbf{a}_k$ are the planar steering
vectors of Eq. (1), the paper's formula `paperIncidentPower` in Eqs. (11)–(12) coincides with the
incoherent multi-beam MRT power `mrtIncidentPower`. -/
theorem paperIncidentPower_eq_mrtIncidentPower_of_nu_eq_one {M M' N_t N_c : ℕ}
    (ν θ φ : Fin (N_t + N_c) → ℝ) (p : Fin N_t → ℝ)
    (j : Fin (N_t + N_c)) (hν : ν j = 1) :
    let a := fun k ↦ planarSteeringVec (M := M) (M' := M') (ν k) (θ k) (φ k)
    paperIncidentPower ν a p j = mrtIncidentPower a p j := by
  intro a
  revert hν
  refine Fin.addCases (fun j' hν ↦ ?_) (fun c hν ↦ ?_) j
  · have hν0 : 0 ≤ ν (Fin.castAdd N_c j') := by linarith
    rw [mrtIncidentPower_target_eq ν θ φ p j' hν0, paperIncidentPower_castAdd, hν, one_mul,
      one_mul]
  · rw [paperIncidentPower_natAdd, mrtIncidentPower, hν, one_mul]

/-- For a single target object ($N^t = 1$) with nonnegative transmit power $p_0 \ge 0$, the
coherent incident power $|\mathbf{a}_j^H \mathbf{s}|^2$ under MRT transmission coincides with
`mrtIncidentPower`. -/
theorem coherentIncidentPower_eq_mrtIncidentPower_of_subsingleton {M M' N_c : ℕ}
    (a : Fin (1 + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (p : Fin 1 → ℝ) (hp : 0 ≤ p 0) (j : Fin (1 + N_c)) :
    coherentIncidentPower (a j)
        (transmitSignal (fun i : Fin 1 ↦ mrtBeamVec (a (Fin.castAdd N_c i))) p) =
      mrtIncidentPower a p j := by
  rw [coherentIncidentPower, transmitSignal, mrtIncidentPower, Fin.sum_univ_one,
    Fin.sum_univ_one, inner_smul_right, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]

/-- Concrete witness for the double-counted path-loss factor $\nu_j$ in Eq. (12)
(`\eqref{pPrime2}`): for $N^t = 1, N^c = 1$, a $2 \times 2$ planar array ($M = M' = 2$), free-space
path-loss exponent $\gamma = 2$, target distance $r_1 = 1$ ($\nu_1 = 1$), clutter distance $r_2 = 2$
($\nu_2 = 1/4$), collocated angles $\theta = \phi = 0$, and unit transmit power $p_1 = 1$, Eq. (12)
gives `paperIncidentPower = 1/4` whereas the physical coherent incident power
$|\mathbf{a}_2^H \mathbf{s}|^2$ (and `mrtIncidentPower`) equals $1$. -/
theorem exists_clutter_paperIncidentPower_ne_coherentIncidentPower :
    let ν : Fin (1 + 1) → ℝ := Fin.addCases (fun _ ↦ pathLoss 1 2) (fun _ ↦ pathLoss 2 2)
    let a : Fin (1 + 1) → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
      fun k ↦ planarSteeringVec (ν k) 0 0
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let c : Fin (1 + 1) := Fin.natAdd 1 0
    paperIncidentPower ν a p c ≠
      coherentIncidentPower (a c)
        (transmitSignal (fun i : Fin 1 ↦ mrtBeamVec (a (Fin.castAdd 1 i))) p) := by
  intro ν a p c
  have hcoh :
      coherentIncidentPower (a c)
        (transmitSignal (fun i : Fin 1 ↦ mrtBeamVec (a (Fin.castAdd 1 i))) p) =
      mrtIncidentPower a p c :=
    coherentIncidentPower_eq_mrtIncidentPower_of_subsingleton a p (by norm_num [p]) c
  rw [hcoh]
  have hνc : ν c = 1 / 4 := by
    change pathLoss 2 2 = 1 / 4
    rw [pathLoss]
    norm_num
  have hν0 : ν (Fin.castAdd 1 0) = 1 := by
    change pathLoss 1 2 = 1
    exact pathLoss_one 2
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha_eq : a c = ((1 / 2 : ℝ) : ℂ) • a (Fin.castAdd 1 0) := by
    ext m
    simp only [a, planarSteeringVec_apply, hνc, hν0, hsqrt, Real.sqrt_one, Complex.ofReal_one,
      one_mul, PiLp.smul_apply, smul_eq_mul]
  have hmrt : mrtIncidentPower a p c = 1 := by
    rw [mrtIncidentPower, Fin.sum_univ_one]
    simp only [p, one_mul, ha_eq, inner_smul_left, Complex.conj_ofReal, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      norm_sq_inner_self_mrtBeamVec]
    have hν0_nonneg : 0 ≤ ν (Fin.castAdd 1 0) := by linarith
    have hnorm : ‖a (Fin.castAdd 1 0)‖ ^ 2 = 4 := by
      change ‖planarSteeringVec (ν (Fin.castAdd 1 0)) 0 0‖ ^ 2 = 4
      rw [norm_sq_planarSteeringVec hν0_nonneg, hν0]
      norm_num
    rw [hnorm]
    norm_num
  have hpaper : paperIncidentPower ν a p c = 1 / 4 := by
    change paperIncidentPower ν a p (Fin.natAdd 1 0) = 1 / 4
    rw [paperIncidentPower_natAdd]
    change ν c * mrtIncidentPower a p c = 1 / 4
    rw [hmrt, hνc, mul_one]
  rw [hpaper, hmrt]
  norm_num

/-- **Phase-Absorption Bridge Between Eq. (5) and Eq. (6)** (`\eqref{fusionCenter}`): absorbing the
phase of each complex incident amplitude $\mathbf{a}_i^H \mathbf{s}$ into the reflection
coefficient $l_i$ produces phase-rotated coefficients $\tilde{l}_i$ with $|\tilde{l}_i| = |l_i|$
(hence identical second-order moments for circularly symmetric $l_i$) such that post-processing the
stacked TDMA fusion-center signal equals `vmaciPostProcessed` with
$\delta_i = |\mathbf{a}_i^H \mathbf{s}|^2$ (`coherentIncidentPower`). -/
theorem exists_phaseAbsorbed_vmaciPostProcessed_eq {M M' K R N N_t : ℕ}
    (V : Fin N_t → EuclideanSpace ℂ (Fin K × Fin R))
    (α : Fin K → ℝ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (g : Fin N → Fin K → ℂ)
    (a : Fin N → EuclideanSpace ℂ (Fin M × Fin M'))
    (s : EuclideanSpace ℂ (Fin M × Fin M'))
    (l : Fin N → ℂ) (n_s : Fin K → ℂ)
    (n_fc : Fin K → EuclideanSpace ℂ (Fin R)) :
    ∃ l' : Fin N → ℂ, (∀ i, ‖l' i‖ = ‖l i‖) ∧
      ∀ j : Fin N_t,
        ⟪V j, stackSpaceTime (fun k ↦
          fcSlotSignal (α k) (f k) (fun i ↦ g i k)
            (fun i ↦ reflectedSignal (a i) s (l i)) (n_s k) (n_fc k))⟫_ℂ =
        vmaciPostProcessed V (fun i ↦ coherentIncidentPower (a i) s) l'
          (fun i ↦ vmaciChannelVec α (g i) f) (vmaciNoise α n_s f n_fc) j := by
  refine ⟨fun i ↦ if ⟪a i, s⟫_ℂ = 0 then l i else (⟪a i, s⟫_ℂ / (‖⟪a i, s⟫_ℂ‖ : ℂ)) * l i,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · rfl
    · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h), one_mul]
  · rw [stackSpaceTime_fcSlotSignal_eq, vmaciPostProcessed_def]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [coherentIncidentPower_def, Real.sqrt_sq (norm_nonneg _)]
    split_ifs with h
    · simp [h]
    · have hnorm : (‖⟪a i, s⟫_ℂ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      field_simp [hnorm]

end Papers.arxiv_2205_08263
