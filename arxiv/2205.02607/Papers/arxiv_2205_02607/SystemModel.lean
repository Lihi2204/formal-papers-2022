module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Tataria, "RF Interference in
   Lens-Based Massive MIMO Systems -- An Application Note", arXiv:2205.02607 (v1),
   https://arxiv.org/abs/2205.02607. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# System Model for Lens-Based Massive MIMO Uplink

Formalizes Section I (System Model, equations (1)–(2)) of Harsh Tataria,
*RF Interference in Lens-Based Massive MIMO Systems --- An Application Note*
(`arXiv:2205.02607v1`).

## Main definitions

* `Papers.arxiv_2205_02607.antennaIndices`: symmetric antenna index set
  $\mathcal{M} = \{0, \pm 1, \dots, \pm (M - 1)/2\}$ for odd $M$.
* `Papers.arxiv_2205_02607.elementCount`: element count $M = 1 + \lfloor 2\tilde{D} \rfloor$.
* `Papers.arxiv_2205_02607.elementSpatialAngle`: focal-arc element spatial angle
  $\tilde{\theta}_m = m / \tilde{D}$.
* `Papers.arxiv_2205_02607.elementPosition`: focal-arc coordinates
  $B_m = (F\cos\theta_m, -F\sin\theta_m, 0)$.
* `Papers.arxiv_2205_02607.spatialFreq`: spatial frequency $\tilde{\phi}_\ell = \sin(\phi_\ell)$.
* `Papers.arxiv_2205_02607.arrayFactor`: lens array response
  $a_m(\phi) = e^{-j\Phi_0}\sqrt{A}\,\mathrm{sinc}(m - \tilde{D}\tilde{\phi})$.
* `Papers.arxiv_2205_02607.losChannelVector`, `Papers.arxiv_2205_02607.mrcVector`:
  LOS propagation channel vector $\mathbf{h}_\ell^{\mathrm{LOS}}$ and MRC combining vector
  $\mathbf{g}_\ell^{\mathrm{LOS}}$.
-/

public section

namespace Papers.arxiv_2205_02607

noncomputable section

/-- Symmetric index set $\mathcal{M} = \{0, \pm 1, \dots, \pm (M-1)/2\}$ of lens antenna
elements (Section I, footnote 2 assumes $M$ is an odd integer). -/
@[nolint defsWithUnderscore]
def antennaIndices (M : ℕ) : Finset ℤ :=
  Finset.Icc (-(((M : ℤ) - 1) / 2)) (((M : ℤ) - 1) / 2)

theorem antennaIndices_def (M : ℕ) :
    antennaIndices M = Finset.Icc (-(((M : ℤ) - 1) / 2)) (((M : ℤ) - 1) / 2) := by
  rw [antennaIndices]

@[simp]
theorem mem_antennaIndices_iff {M : ℕ} {m : ℤ} :
    m ∈ antennaIndices M ↔ -(((M : ℤ) - 1) / 2) ≤ m ∧ m ≤ ((M : ℤ) - 1) / 2 := by
  simp [antennaIndices]

theorem zero_mem_antennaIndices {M : ℕ} (hM : 1 ≤ M) : (0 : ℤ) ∈ antennaIndices M := by
  rw [mem_antennaIndices_iff]
  have h1 : (0 : ℤ) ≤ ((M : ℤ) - 1) / 2 := by omega
  exact ⟨by omega, h1⟩

theorem neg_mem_antennaIndices_iff {M : ℕ} {m : ℤ} :
    -m ∈ antennaIndices M ↔ m ∈ antennaIndices M := by
  simp only [mem_antennaIndices_iff]
  omega

theorem card_antennaIndices_of_odd {M : ℕ} (hM : Odd M) :
    (antennaIndices M).card = M := by
  obtain ⟨k, rfl⟩ := hM
  rw [antennaIndices, Int.card_Icc]
  have h1 : (((2 * k + 1 : ℕ) : ℤ) - 1) / 2 = (k : ℤ) := by omega
  rw [h1]
  omega

/-- Normalized azimuth lens dimension $\tilde{D} = D_y / \lambda$ (Section I, eq. (1)). -/
@[nolint defsWithUnderscore]
def normalizedAzimuthDim (D_y wavelength : ℝ) : ℝ :=
  D_y / wavelength

theorem normalizedAzimuthDim_def (D_y wavelength : ℝ) :
    normalizedAzimuthDim D_y wavelength = D_y / wavelength := by
  rw [normalizedAzimuthDim]

/-- Normalized electromagnetic lens aperture $A = D_y D_z / \lambda^2$ (Section I, eq. (2)). -/
@[nolint defsWithUnderscore]
def normalizedAperture (D_y D_z wavelength : ℝ) : ℝ :=
  D_y * D_z / wavelength ^ 2

theorem normalizedAperture_def (D_y D_z wavelength : ℝ) :
    normalizedAperture D_y D_z wavelength = D_y * D_z / wavelength ^ 2 := by
  rw [normalizedAperture]

/-- Number of antenna elements $M = 1 + \lfloor 2\tilde{D} \rfloor$ on the focal arc
(Section I, text following eq. (1)). -/
@[nolint defsWithUnderscore]
def elementCount (Dtilde : ℝ) : ℕ :=
  1 + Nat.floor (2 * Dtilde)

theorem elementCount_def (Dtilde : ℝ) :
    elementCount Dtilde = 1 + Nat.floor (2 * Dtilde) := by
  rw [elementCount]

theorem elementCount_odd_iff {Dtilde : ℝ} :
    Odd (elementCount Dtilde) ↔ Even (Nat.floor (2 * Dtilde)) := by
  rw [elementCount_def, Nat.odd_iff, Nat.even_iff]
  omega

theorem bounds_of_elementCount_odd {Dtilde : ℝ} (hD : 0 ≤ Dtilde)
    (hodd : Odd (elementCount Dtilde)) :
    ((((elementCount Dtilde : ℤ) - 1) / 2 : ℤ) : ℝ) ≤ Dtilde ∧
      Dtilde < ((((elementCount Dtilde : ℤ) + 1) / 2 : ℤ) : ℝ) := by
  obtain ⟨k, hk⟩ := elementCount_odd_iff.mp hodd
  have hfl : Nat.floor (2 * Dtilde) = 2 * k := by omega
  have hM : elementCount Dtilde = 2 * k + 1 := by
    rw [elementCount_def, hfl]
    omega
  have hlo : ((2 * k : ℕ) : ℝ) ≤ 2 * Dtilde := by
    rw [← hfl]
    exact Nat.floor_le (by linarith)
  have hhi : 2 * Dtilde < (Nat.floor (2 * Dtilde) : ℝ) + 1 :=
    Nat.lt_floor_add_one (2 * Dtilde)
  rw [hfl] at hhi
  have h1 : (((elementCount Dtilde : ℤ) - 1) / 2) = (k : ℤ) := by omega
  have h2 : (((elementCount Dtilde : ℤ) + 1) / 2) = (k : ℤ) + 1 := by omega
  rw [h1, h2]
  push_cast at hlo hhi ⊢
  constructor <;> linarith

/-- Spatial angle $\tilde{\theta}_m = m / \tilde{D}$ of the $m$-th antenna element on the
focal arc (Section I, eq. (1)). -/
@[nolint defsWithUnderscore]
def elementSpatialAngle (Dtilde : ℝ) (m : ℤ) : ℝ :=
  (m : ℝ) / Dtilde

theorem elementSpatialAngle_def (Dtilde : ℝ) (m : ℤ) :
    elementSpatialAngle Dtilde m = (m : ℝ) / Dtilde := by
  rw [elementSpatialAngle]

/-- Every element in $\mathcal{M}$ satisfies $|\tilde{\theta}_m| \le 1$ when
$M = 1 + \lfloor 2\tilde{D} \rfloor$ is odd and $\tilde{D} > 0$. -/
theorem abs_elementSpatialAngle_le_one {Dtilde : ℝ} (hD : 0 < Dtilde)
    (hodd : Odd (elementCount Dtilde)) {m : ℤ}
    (hm : m ∈ antennaIndices (elementCount Dtilde)) :
    |elementSpatialAngle Dtilde m| ≤ 1 := by
  rw [elementSpatialAngle_def, abs_div, abs_of_pos hD, div_le_one hD]
  rw [mem_antennaIndices_iff] at hm
  have hb := (bounds_of_elementCount_odd hD.le hodd).1
  have hm_int : |m| ≤ ((elementCount Dtilde : ℤ) - 1) / 2 := abs_le.mpr hm
  have hm_abs : |(m : ℝ)| ≤ ((((elementCount Dtilde : ℤ) - 1) / 2 : ℤ) : ℝ) := by
    exact_mod_cast hm_int
  exact hm_abs.trans hb

/-- Cartesian coordinates $B_m = (F\cos\theta_m, -F\sin\theta_m, 0)$ of the $m$-th antenna
element on the focal arc of radius $F$ in the azimuth ($x$–$y$) plane (Section I). -/
@[nolint defsWithUnderscore]
def elementPosition (F theta_m : ℝ) : ℝ × ℝ × ℝ :=
  (F * Real.cos theta_m, -F * Real.sin theta_m, 0)

theorem elementPosition_def (F theta_m : ℝ) :
    elementPosition F theta_m = (F * Real.cos theta_m, -F * Real.sin theta_m, 0) := by
  rw [elementPosition]

theorem elementPosition_norm_sq (F theta_m : ℝ) :
    let p := elementPosition F theta_m
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = F ^ 2 := by
  dsimp [elementPosition]
  calc
    (F * Real.cos theta_m) ^ 2 + (-F * Real.sin theta_m) ^ 2 + 0 ^ 2
        = F ^ 2 * (Real.sin theta_m ^ 2 + Real.cos theta_m ^ 2) := by ring
    _ = F ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
    _ = F ^ 2 := mul_one _

/-- Spatial frequency $\tilde{\phi}_\ell = \sin(\phi_\ell) \in [-1, 1]$ corresponding to
azimuth direction-of-arrival $\phi_\ell$ (Section I, text following eq. (2)). -/
@[nolint defsWithUnderscore]
def spatialFreq (phi : ℝ) : ℝ :=
  Real.sin phi

theorem spatialFreq_def (phi : ℝ) :
    spatialFreq phi = Real.sin phi := by
  rw [spatialFreq]

theorem abs_spatialFreq_le_one (phi : ℝ) :
    |spatialFreq phi| ≤ 1 := by
  rw [spatialFreq_def]
  exact Real.abs_sin_le_one phi

/-- Uplink array response
$a_m(\phi) = e^{-j\Phi_0}\sqrt{A}\,\mathrm{sinc}(m - \tilde{D}\tilde{\phi})$
at element $m$ (Section I, eq. (2)), using the unnormalized $\mathrm{sinc}(x) = \sin(x)/x$
(`Real.sinc`). -/
@[nolint defsWithUnderscore]
def arrayFactor (A Dtilde Phi0 phi : ℝ) (m : ℤ) : ℂ :=
  Complex.exp (-Complex.I * (Phi0 : ℂ)) *
    ((Real.sqrt A * Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi) : ℝ) : ℂ)

theorem arrayFactor_def (A Dtilde Phi0 phi : ℝ) (m : ℤ) :
    arrayFactor A Dtilde Phi0 phi m =
      Complex.exp (-Complex.I * (Phi0 : ℂ)) *
        ((Real.sqrt A * Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi) : ℝ) : ℂ) := by
  rw [arrayFactor]

/-- Line-of-sight propagation channel vector $\mathbf{h}_\ell^{\mathrm{LOS}}$ indexed by
$m \in \mathcal{M}$ (Section I, text following eq. (2)). -/
@[nolint defsWithUnderscore]
def losChannelVector (A Dtilde Phi0 phi : ℝ) (m : ℤ) : ℂ :=
  arrayFactor A Dtilde Phi0 phi m

theorem losChannelVector_def (A Dtilde Phi0 phi : ℝ) (m : ℤ) :
    losChannelVector A Dtilde Phi0 phi m = arrayFactor A Dtilde Phi0 phi m := by
  rw [losChannelVector]

/-- Maximum-ratio combining (MRC) vector $(\mathbf{h}_\ell^{\mathrm{LOS}})^{\mathrm{H}}$ for
desired terminal $\ell$ (Section II, eq. (4)). -/
@[nolint defsWithUnderscore]
def mrcVector (A Dtilde Phi0 phi : ℝ) (m : ℤ) : ℂ :=
  star (losChannelVector A Dtilde Phi0 phi m)

theorem mrcVector_def (A Dtilde Phi0 phi : ℝ) (m : ℤ) :
    mrcVector A Dtilde Phi0 phi m = star (losChannelVector A Dtilde Phi0 phi m) := by
  rw [mrcVector]

/-- Cancellation of the common aperture phase factor $e^{-j\Phi_0}$ in the Hermitian product
of two array responses when $A \ge 0$. -/
theorem mrc_mul_losChannel_apply {A : ℝ} (hA : 0 ≤ A) (Dtilde Phi0 phi_l phi_k : ℝ) (m : ℤ) :
    mrcVector A Dtilde Phi0 phi_l m * losChannelVector A Dtilde Phi0 phi_k m =
      ((A * Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
          Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k) : ℝ) : ℂ) := by
  rw [mrcVector_def, losChannelVector_def, losChannelVector_def, arrayFactor_def, arrayFactor_def]
  have hstar : star (Complex.exp (-Complex.I * (Phi0 : ℂ))) =
      Complex.exp (Complex.I * (Phi0 : ℂ)) := by
    change starRingEnd ℂ (Complex.exp (-Complex.I * (Phi0 : ℂ))) = _
    rw [← Complex.exp_conj]
    simp
  have hreal : star ((Real.sqrt A * Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) : ℝ) : ℂ) =
      ((Real.sqrt A * Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [star_mul, hstar, hreal]
  have hexp :
      Complex.exp (Complex.I * (Phi0 : ℂ)) * Complex.exp (-Complex.I * (Phi0 : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    ((Real.sqrt A * Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Phi0 : ℂ)) *
        (Complex.exp (-Complex.I * (Phi0 : ℂ)) *
          ((Real.sqrt A * Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k) : ℝ) : ℂ))
      = (Complex.exp (Complex.I * (Phi0 : ℂ)) * Complex.exp (-Complex.I * (Phi0 : ℂ))) *
          (((Real.sqrt A * Real.sqrt A) *
            Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
            Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k) : ℝ) : ℂ) := by
          push_cast
          ring
    _ = ((A * Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
          Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k) : ℝ) : ℂ) := by
          rw [hexp, one_mul, Real.mul_self_sqrt hA]

/-- Hermitian inner product
$(\mathbf{h}_\ell^{\mathrm{LOS}})^{\mathrm{H}} \mathbf{h}_k^{\mathrm{LOS}}$
summed over $m \in \mathcal{M}$. -/
theorem mrcInnerProduct_eq {A : ℝ} (hA : 0 ≤ A) (M : ℕ) (Dtilde Phi0 phi_l phi_k : ℝ) :
    (∑ m ∈ antennaIndices M,
      mrcVector A Dtilde Phi0 phi_l m * losChannelVector A Dtilde Phi0 phi_k m) =
    ((A * ∑ m ∈ antennaIndices M,
      Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
        Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k) : ℝ) : ℂ) := by
  simp_rw [mrc_mul_losChannel_apply hA]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-! ### Non-vacuity checks on Figure 1 array sizes ($M \in \{9, 31, 127\}$) -/

theorem fig1_M9_elementCount :
    elementCount 4 = 9 ∧ Odd (elementCount 4) ∧ (antennaIndices 9).card = 9 := by
  have hfl : Nat.floor (2 * (4 : ℝ)) = 8 := by norm_num
  have hcnt : elementCount 4 = 9 := by rw [elementCount_def, hfl]
  refine ⟨hcnt, ?_, ?_⟩
  · rw [hcnt]
    exact ⟨4, rfl⟩
  · exact card_antennaIndices_of_odd ⟨4, rfl⟩

theorem fig1_M31_elementCount :
    elementCount 15 = 31 ∧ Odd (elementCount 15) ∧ (antennaIndices 31).card = 31 := by
  have hfl : Nat.floor (2 * (15 : ℝ)) = 30 := by norm_num
  have hcnt : elementCount 15 = 31 := by rw [elementCount_def, hfl]
  refine ⟨hcnt, ?_, ?_⟩
  · rw [hcnt]
    exact ⟨15, rfl⟩
  · exact card_antennaIndices_of_odd ⟨15, rfl⟩

theorem fig1_M127_elementCount :
    elementCount 63 = 127 ∧ Odd (elementCount 63) ∧ (antennaIndices 127).card = 127 := by
  have hfl : Nat.floor (2 * (63 : ℝ)) = 126 := by norm_num
  have hcnt : elementCount 63 = 127 := by rw [elementCount_def, hfl]
  refine ⟨hcnt, ?_, ?_⟩
  · rw [hcnt]
    exact ⟨63, rfl⟩
  · exact card_antennaIndices_of_odd ⟨63, rfl⟩

end

end Papers.arxiv_2205_02607
