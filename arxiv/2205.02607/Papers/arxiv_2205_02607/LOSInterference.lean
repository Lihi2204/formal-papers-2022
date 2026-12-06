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

public import Papers.arxiv_2205_02607.SystemModel
public import Papers.arxiv_2205_02607.EffectiveInterfererProbability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Line-of-Sight RF Interference Characteristics at the BS

Formalizes Section II, including Theorem 1,
Remarks 1–2, Approximation 1, and counterexamples to compiled typographical slips, of Harsh
Tataria, *RF Interference in Lens-Based Massive MIMO Systems --- An Application Note*
(`arXiv:2205.02607v1`), proved under standard Lean axioms.

## Main definitions & results

* `Papers.arxiv_2205_02607.pairwiseLOSInterference`,
  `Papers.arxiv_2205_02607.pairwiseLOSInterferenceIco`,
  `Papers.arxiv_2205_02607.userLOSInterference`, `Papers.arxiv_2205_02607.totalLOSInterference`:
  pairwise, per-user, and total multiuser LOS interference power.
* `Papers.arxiv_2205_02607.spatialFreqDiff`, `Papers.arxiv_2205_02607.spatialFreqSum`,
  `Papers.arxiv_2205_02607.losNumerator`, `Papers.arxiv_2205_02607.losDenominator`:
  angular separations $\Delta_{\ell,k}$, $\tilde{\Delta}_{\ell,k}$ and repaired trigonometric
  numerator $N_\ell^{\mathrm{LOS}}$ and denominator $D_\ell^{\mathrm{LOS}}$.
* `Papers.arxiv_2205_02607.theorem1_pairwiseLOSInterference_eq` and
  `Papers.arxiv_2205_02607.theorem1_pairwiseLOSInterferenceIco_eq`: closed-form trigonometric
  representation of pairwise LOS interference power.
* `Papers.arxiv_2205_02607.pairwiseLOSInterference_symm`,
  `Papers.arxiv_2205_02607.pairwiseLOSInterference_nonneg`,
  `Papers.arxiv_2205_02607.pairwiseLOSInterference_le`,
  `Papers.arxiv_2205_02607.pairwiseLOSInterference_zero_at_integer_sep`,
  `Papers.arxiv_2205_02607.pairwiseLOSInterference_pos_at_unit_sep`,
  `Papers.arxiv_2205_02607.normalizedSinc_sum_zero_at_integer_sep`: symmetry, nonnegativity,
  peak bound $I_{\ell,k}^{\mathrm{LOS}} \le M A^2$, and exact vanishing at integer beam nulls.
* `Papers.arxiv_2205_02607.normAngularSep`, `Papers.arxiv_2205_02607.normAngularSum`,
  `Papers.arxiv_2205_02607.mainlobeInterference`,
  `Papers.arxiv_2205_02607.approxMainlobeInterference`,
  `Papers.arxiv_2205_02607.approxMainlobeInterference_eq_of_mem_mainlobe`: mainlobe effective
  interference approximation $J_\ell^{\mathrm{LOS}} \cdot \mathbf{1}(|\Theta_{\ell,k}| \le 1)$.
* `Papers.arxiv_2205_02607.errata_theorem1_numerator_counterexample`,
  `Papers.arxiv_2205_02607.errata_theorem1_denominator_counterexample`,
  `Papers.arxiv_2205_02607.errata_theorem1_index_shift_counterexample`,
  `Papers.arxiv_2205_02607.errata_prop1_density_exponent_counterexample`: concrete counterexamples
  supporting `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_02607

noncomputable section

/-! ### Pairwise, Per-User, and Total LOS Interference Power -/

/-- Pairwise LOS interference power
$I_{\ell,k}^{\mathrm{LOS}} = \frac{1}{M}\left\|\sum_{m \in \mathcal{M}}
g_{\ell,m}^{\mathrm{LOS}} h_{k,m}^{\mathrm{LOS}}\right\|^2$
over the symmetric focal-arc index set $\mathcal{M}$. -/
@[nolint defsWithUnderscore]
def pairwiseLOSInterference (M : ℕ) (A Dtilde Phi0 phi_l phi_k : ℝ) : ℝ :=
  (1 / (M : ℝ)) *
    ‖∑ m ∈ antennaIndices M,
      mrcVector A Dtilde Phi0 phi_l m * losChannelVector A Dtilde Phi0 phi_k m‖ ^ 2

theorem pairwiseLOSInterference_def (M : ℕ) (A Dtilde Phi0 phi_l phi_k : ℝ) :
    pairwiseLOSInterference M A Dtilde Phi0 phi_l phi_k =
      (1 / (M : ℝ)) * ‖∑ m ∈ antennaIndices M,
        mrcVector A Dtilde Phi0 phi_l m * losChannelVector A Dtilde Phi0 phi_k m‖ ^ 2 := by
  rw [pairwiseLOSInterference]

/-- Pairwise LOS interference power summed over $\{0, \dots, M - 1\}$. -/
@[nolint defsWithUnderscore]
def pairwiseLOSInterferenceIco (M : ℕ) (A Dtilde Phi0 phi_l phi_k : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ‖∑ m ∈ Finset.range M,
    mrcVector A Dtilde Phi0 phi_l (m : ℤ) * losChannelVector A Dtilde Phi0 phi_k (m : ℤ)‖ ^ 2

theorem pairwiseLOSInterferenceIco_def (M : ℕ) (A Dtilde Phi0 phi_l phi_k : ℝ) :
    pairwiseLOSInterferenceIco M A Dtilde Phi0 phi_l phi_k =
      (1 / (M : ℝ)) * ‖∑ m ∈ Finset.range M,
        mrcVector A Dtilde Phi0 phi_l (m : ℤ) *
          losChannelVector A Dtilde Phi0 phi_k (m : ℤ)‖ ^ 2 := by rw [pairwiseLOSInterferenceIco]

/-- Aggregate LOS interference power exerted by the $L - 1$ interfering terminals $k \ne \ell$
onto desired terminal $\ell$. -/
@[nolint defsWithUnderscore]
def userLOSInterference {L : ℕ} (M : ℕ) (A Dtilde Phi0 : ℝ) (phi : Fin L → ℝ) (l : Fin L) : ℝ :=
  ∑ k ∈ Finset.univ.erase l, pairwiseLOSInterference M A Dtilde Phi0 (phi l) (phi k)

theorem userLOSInterference_def {L : ℕ} (M : ℕ) (A Dtilde Phi0 : ℝ) (phi : Fin L → ℝ)
    (l : Fin L) :
    userLOSInterference M A Dtilde Phi0 phi l =
      ∑ k ∈ Finset.univ.erase l, pairwiseLOSInterference M A Dtilde Phi0 (phi l) (phi k) := by
  rw [userLOSInterference]

/-- Total multiuser LOS interference power
$I^{\mathrm{LOS}} = \sum_{\ell=1}^L I_\ell^{\mathrm{LOS}}$ across all $L$ terminals at the BS. -/
@[nolint defsWithUnderscore]
def totalLOSInterference {L : ℕ} (M : ℕ) (A Dtilde Phi0 : ℝ) (phi : Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, userLOSInterference M A Dtilde Phi0 phi l

theorem totalLOSInterference_def {L : ℕ} (M : ℕ) (A Dtilde Phi0 : ℝ) (phi : Fin L → ℝ) :
    totalLOSInterference M A Dtilde Phi0 phi =
      ∑ l : Fin L, userLOSInterference M A Dtilde Phi0 phi l := by rw [totalLOSInterference]

private theorem norm_ofReal_sq (x : ℝ) : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Real `sinc`-sum representation of `pairwiseLOSInterference` for $A \ge 0$. -/
theorem pairwiseLOSInterference_eq_sinc_sq {A : ℝ} (hA : 0 ≤ A)
    (M : ℕ) (Dtilde Phi0 phi_l phi_k : ℝ) :
    pairwiseLOSInterference M A Dtilde Phi0 phi_l phi_k =
      (1 / (M : ℝ)) * (A * ∑ m ∈ antennaIndices M,
        Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
          Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k)) ^ 2 := by
  rw [pairwiseLOSInterference_def, mrcInnerProduct_eq hA, norm_ofReal_sq]

/-- Real `sinc`-sum representation of `pairwiseLOSInterferenceIco` for $A \ge 0$. -/
theorem pairwiseLOSInterferenceIco_eq_sinc_sq {A : ℝ} (hA : 0 ≤ A)
    (M : ℕ) (Dtilde Phi0 phi_l phi_k : ℝ) :
    pairwiseLOSInterferenceIco M A Dtilde Phi0 phi_l phi_k =
      (1 / (M : ℝ)) * (A * ∑ m ∈ Finset.range M,
        Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
          Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k)) ^ 2 := by
  rw [pairwiseLOSInterferenceIco_def]
  have hsum : (∑ m ∈ Finset.range M,
      mrcVector A Dtilde Phi0 phi_l (m : ℤ) * losChannelVector A Dtilde Phi0 phi_k (m : ℤ)) =
      ((A * ∑ m ∈ Finset.range M, Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
        Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k) : ℝ) : ℂ) := by
    simp_rw [mrc_mul_losChannel_apply hA, Int.cast_natCast]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum, norm_ofReal_sq]

/-! ### Angular Separations and Closed-Form Trigonometric Identity -/

/-- Spatial-frequency difference (angular separation)
$\Delta_{\ell,k} = \tilde{\phi}_\ell - \tilde{\phi}_k$. -/
@[nolint defsWithUnderscore]
def spatialFreqDiff (phi_l phi_k : ℝ) : ℝ := spatialFreq phi_l - spatialFreq phi_k

theorem spatialFreqDiff_def (phi_l phi_k : ℝ) :
    spatialFreqDiff phi_l phi_k = spatialFreq phi_l - spatialFreq phi_k := by rw [spatialFreqDiff]

@[simp]
theorem spatialFreqDiff_self (phi : ℝ) : spatialFreqDiff phi phi = 0 := by
  rw [spatialFreqDiff_def, sub_self]

theorem spatialFreqDiff_anticomm (phi_l phi_k : ℝ) :
    spatialFreqDiff phi_k phi_l = -spatialFreqDiff phi_l phi_k := by
  rw [spatialFreqDiff_def, spatialFreqDiff_def]; ring

/-- Spatial-frequency sum
$\tilde{\Delta}_{\ell,k} = \tilde{\phi}_\ell - (-\tilde{\phi}_k) =
\tilde{\phi}_\ell + \tilde{\phi}_k$. -/
@[nolint defsWithUnderscore]
def spatialFreqSum (phi_l phi_k : ℝ) : ℝ := spatialFreq phi_l + spatialFreq phi_k

theorem spatialFreqSum_def (phi_l phi_k : ℝ) :
    spatialFreqSum phi_l phi_k = spatialFreq phi_l + spatialFreq phi_k := by rw [spatialFreqSum]

theorem spatialFreqSum_comm (phi_l phi_k : ℝ) :
    spatialFreqSum phi_k phi_l = spatialFreqSum phi_l phi_k := by
  rw [spatialFreqSum_def, spatialFreqSum_def, add_comm]

/-- Repaired numerator
$N_\ell^{\mathrm{LOS}} = \frac{A}{2}\left[\cos(\tilde{D}\Delta_{\ell,k}) -
\cos(2m - \tilde{D}\tilde{\Delta}_{\ell,k})\right]$
from $\sin x \sin y = \frac{1}{2}[\cos(x - y) - \cos(x + y)]$. -/
@[nolint defsWithUnderscore]
def losNumerator (A Dtilde phi_l phi_k : ℝ) (m : ℤ) : ℝ :=
  (A / 2) * (Real.cos (Dtilde * spatialFreqDiff phi_l phi_k) -
    Real.cos (2 * (m : ℝ) - Dtilde * spatialFreqSum phi_l phi_k))

theorem losNumerator_def (A Dtilde phi_l phi_k : ℝ) (m : ℤ) :
    losNumerator A Dtilde phi_l phi_k m =
      (A / 2) * (Real.cos (Dtilde * spatialFreqDiff phi_l phi_k) -
        Real.cos (2 * (m : ℝ) - Dtilde * spatialFreqSum phi_l phi_k)) := by
  rw [losNumerator]

/-- Repaired denominator
$D_\ell^{\mathrm{LOS}} = m(m - \tilde{D}\tilde{\Delta}_{\ell,k}) +
\tilde{D}^2(\tilde{\phi}_\ell \tilde{\phi}_k)$
expanding $(m - \tilde{D}\tilde{\phi}_\ell)(m - \tilde{D}\tilde{\phi}_k)$. -/
@[nolint defsWithUnderscore]
def losDenominator (Dtilde phi_l phi_k : ℝ) (m : ℤ) : ℝ :=
  (m : ℝ) * ((m : ℝ) - Dtilde * spatialFreqSum phi_l phi_k) +
    Dtilde ^ 2 * (spatialFreq phi_l * spatialFreq phi_k)

theorem losDenominator_def (Dtilde phi_l phi_k : ℝ) (m : ℤ) :
    losDenominator Dtilde phi_l phi_k m =
      (m : ℝ) * ((m : ℝ) - Dtilde * spatialFreqSum phi_l phi_k) +
        Dtilde ^ 2 * (spatialFreq phi_l * spatialFreq phi_k) := by
  rw [losDenominator]

private theorem sin_mul_sin_eq (x y : ℝ) :
    Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
  linarith [Real.cos_sub x y, Real.cos_add x y]

/-- Product-to-sum trigonometric simplification of the numerator $N_\ell^{\mathrm{LOS}}$. -/
theorem losNumerator_eq {A : ℝ} (hA : 0 ≤ A) (Dtilde phi_l phi_k : ℝ) (m : ℤ) :
    Real.sqrt A * Real.sin ((m : ℝ) - Dtilde * spatialFreq phi_l) *
        (Real.sqrt A * Real.sin ((m : ℝ) - Dtilde * spatialFreq phi_k)) =
      losNumerator A Dtilde phi_l phi_k m := by
  rw [losNumerator_def, spatialFreqDiff_def, spatialFreqSum_def]
  have hprod : Real.sqrt A * Real.sin ((m : ℝ) - Dtilde * spatialFreq phi_l) *
      (Real.sqrt A * Real.sin ((m : ℝ) - Dtilde * spatialFreq phi_k)) =
      (Real.sqrt A * Real.sqrt A) * (Real.sin ((m : ℝ) - Dtilde * spatialFreq phi_l) *
        Real.sin ((m : ℝ) - Dtilde * spatialFreq phi_k)) := by ring
  have hdiff : ((m : ℝ) - Dtilde * spatialFreq phi_l) - ((m : ℝ) - Dtilde * spatialFreq phi_k) =
      -(Dtilde * (spatialFreq phi_l - spatialFreq phi_k)) := by ring
  have hsum : ((m : ℝ) - Dtilde * spatialFreq phi_l) + ((m : ℝ) - Dtilde * spatialFreq phi_k) =
      2 * (m : ℝ) - Dtilde * (spatialFreq phi_l + spatialFreq phi_k) := by ring
  rw [hprod, Real.mul_self_sqrt hA, sin_mul_sin_eq, hdiff, Real.cos_neg, hsum]; ring

/-- Algebraic expansion of the denominator $D_\ell^{\mathrm{LOS}}$. -/
theorem losDenominator_eq (Dtilde phi_l phi_k : ℝ) (m : ℤ) :
    ((m : ℝ) - Dtilde * spatialFreq phi_l) * ((m : ℝ) - Dtilde * spatialFreq phi_k) =
      losDenominator Dtilde phi_l phi_k m := by
  rw [losDenominator_def, spatialFreqSum_def]; ring

/-- Elementwise identity rewriting the product of `Real.sinc` array factors as
$N_\ell^{\mathrm{LOS}} / D_\ell^{\mathrm{LOS}}$ away from removable coordinate singularities. -/
theorem sinc_mul_sinc_eq_losRatio {A : ℝ} (hA : 0 ≤ A) (Dtilde phi_l phi_k : ℝ) (m : ℤ)
    (hl : (m : ℝ) ≠ Dtilde * spatialFreq phi_l)
    (hk : (m : ℝ) ≠ Dtilde * spatialFreq phi_k) :
    A * Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
        Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k) =
      losNumerator A Dtilde phi_l phi_k m / losDenominator Dtilde phi_l phi_k m := by
  rw [Real.sinc_of_ne_zero (sub_ne_zero.mpr hl), Real.sinc_of_ne_zero (sub_ne_zero.mpr hk),
    ← losNumerator_eq hA, ← losDenominator_eq]
  field_simp
  rw [Real.sq_sqrt hA]; ring

/-- Closed-form trigonometric expression for pairwise LOS interference over $\mathcal{M}$
away from removable coordinate singularities. -/
theorem theorem1_pairwiseLOSInterference_eq {A : ℝ} (hA : 0 ≤ A)
    (M : ℕ) (Dtilde Phi0 phi_l phi_k : ℝ)
    (hnonnull : ∀ m ∈ antennaIndices M,
      (m : ℝ) ≠ Dtilde * spatialFreq phi_l ∧ (m : ℝ) ≠ Dtilde * spatialFreq phi_k) :
    pairwiseLOSInterference M A Dtilde Phi0 phi_l phi_k =
      (1 / (M : ℝ)) *
        (∑ m ∈ antennaIndices M,
          losNumerator A Dtilde phi_l phi_k m / losDenominator Dtilde phi_l phi_k m) ^ 2 := by
  rw [pairwiseLOSInterference_eq_sinc_sq hA, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← mul_assoc, sinc_mul_sinc_eq_losRatio hA Dtilde phi_l phi_k m
    (hnonnull m hm).1 (hnonnull m hm).2]

/-- Closed-form trigonometric expression for pairwise LOS interference summed over
$\{0, \dots, M - 1\}$ away from removable coordinate singularities. -/
theorem theorem1_pairwiseLOSInterferenceIco_eq {A : ℝ} (hA : 0 ≤ A)
    (M : ℕ) (Dtilde Phi0 phi_l phi_k : ℝ)
    (hnonnull : ∀ m ∈ Finset.range M,
      (m : ℝ) ≠ Dtilde * spatialFreq phi_l ∧ (m : ℝ) ≠ Dtilde * spatialFreq phi_k) :
    pairwiseLOSInterferenceIco M A Dtilde Phi0 phi_l phi_k =
      (1 / (M : ℝ)) *
        (∑ m ∈ Finset.range M,
          losNumerator A Dtilde phi_l phi_k (m : ℤ) /
            losDenominator Dtilde phi_l phi_k (m : ℤ)) ^ 2 := by
  rw [pairwiseLOSInterferenceIco_eq_sinc_sq hA, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun m hm => ?_
  have hl : ((m : ℤ) : ℝ) ≠ Dtilde * spatialFreq phi_l := by simpa using (hnonnull m hm).1
  have hk : ((m : ℤ) : ℝ) ≠ Dtilde * spatialFreq phi_k := by simpa using (hnonnull m hm).2
  simpa [Int.cast_natCast, mul_assoc] using
    sinc_mul_sinc_eq_losRatio hA Dtilde phi_l phi_k (m : ℤ) hl hk

/-! ### Qualitative Properties of LOS Interference -/

/-- Symmetry $I_{\ell,k}^{\mathrm{LOS}} = I_{k,\ell}^{\mathrm{LOS}}$ in desired and interfering
terminals. -/
theorem pairwiseLOSInterference_symm (M : ℕ) (A Dtilde Phi0 phi_l phi_k : ℝ) :
    pairwiseLOSInterference M A Dtilde Phi0 phi_l phi_k =
      pairwiseLOSInterference M A Dtilde Phi0 phi_k phi_l := by
  rw [pairwiseLOSInterference_def, pairwiseLOSInterference_def]; congr 2
  have hconj : (∑ m ∈ antennaIndices M,
      mrcVector A Dtilde Phi0 phi_k m * losChannelVector A Dtilde Phi0 phi_l m) =
      star (∑ m ∈ antennaIndices M,
        mrcVector A Dtilde Phi0 phi_l m * losChannelVector A Dtilde Phi0 phi_k m) := by
    rw [star_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [mrcVector_def, mrcVector_def, star_mul, star_star, mul_comm]
  rw [hconj, norm_star]

/-- Nonnegativity $I_{\ell,k}^{\mathrm{LOS}} \ge 0$ of pairwise LOS interference power. -/
theorem pairwiseLOSInterference_nonneg (M : ℕ) (A Dtilde Phi0 phi_l phi_k : ℝ) :
    0 ≤ pairwiseLOSInterference M A Dtilde Phi0 phi_l phi_k := by
  rw [pairwiseLOSInterference_def]; positivity

/-- Nonnegativity of aggregate per-user LOS interference power $I_\ell^{\mathrm{LOS}} \ge 0$. -/
theorem userLOSInterference_nonneg {L : ℕ} (M : ℕ) (A Dtilde Phi0 : ℝ) (phi : Fin L → ℝ)
    (l : Fin L) : 0 ≤ userLOSInterference M A Dtilde Phi0 phi l := by
  rw [userLOSInterference_def]
  exact Finset.sum_nonneg fun k _ => pairwiseLOSInterference_nonneg M A Dtilde Phi0 (phi l) (phi k)

/-- Nonnegativity of total multiuser LOS interference power $I^{\mathrm{LOS}} \ge 0$. -/
theorem totalLOSInterference_nonneg {L : ℕ} (M : ℕ) (A Dtilde Phi0 : ℝ) (phi : Fin L → ℝ) :
    0 ≤ totalLOSInterference M A Dtilde Phi0 phi := by
  rw [totalLOSInterference_def]
  exact Finset.sum_nonneg fun l _ => userLOSInterference_nonneg M A Dtilde Phi0 phi l

/-- Upper bound $I_{\ell,k}^{\mathrm{LOS}} \le M A^2$ for odd $M$ and $A \ge 0$, corresponding to
constructive alignment across all $M$ focal-arc elements. -/
theorem pairwiseLOSInterference_le {M : ℕ} (hM : Odd M) {A : ℝ} (hA : 0 ≤ A)
    (Dtilde Phi0 phi_l phi_k : ℝ) :
    pairwiseLOSInterference M A Dtilde Phi0 phi_l phi_k ≤ (M : ℝ) * A ^ 2 := by
  rw [pairwiseLOSInterference_eq_sinc_sq hA]
  have hsum_abs : |∑ m ∈ antennaIndices M,
      Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
        Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k)| ≤ (M : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard : ∑ _m ∈ antennaIndices M, (1 : ℝ) = (M : ℝ) := by
      simp [card_antennaIndices_of_odd hM]
    refine (Finset.sum_le_sum fun m _ => ?_).trans_eq hcard; rw [abs_mul]
    nlinarith [Real.abs_sinc_le_one ((m : ℝ) - Dtilde * spatialFreq phi_l),
      Real.abs_sinc_le_one ((m : ℝ) - Dtilde * spatialFreq phi_k),
      abs_nonneg (Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l))]
  have hprod_abs : |A * ∑ m ∈ antennaIndices M,
      Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
        Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k)| ≤ A * (M : ℝ) := by
    rw [abs_mul, abs_of_nonneg hA]; exact mul_le_mul_of_nonneg_left hsum_abs hA
  have hsq : (A * ∑ m ∈ antennaIndices M,
      Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_l) *
        Real.sinc ((m : ℝ) - Dtilde * spatialFreq phi_k)) ^ 2 ≤ (A * (M : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hprod_abs 2
  have hMpos : (0 : ℝ) < (M : ℝ) := by obtain ⟨r, rfl⟩ := hM; positivity
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp)

private theorem antennaIndices_one : antennaIndices 1 = {0} := by
  ext m; rw [mem_antennaIndices_iff, Finset.mem_singleton]; omega

/-- At broadside alignment ($\tilde{\phi}_\ell = \tilde{\phi}_k = 0$) for $M = 1$, the peak bound
$M A^2 = A^2$ is achieved with equality. -/
theorem pairwiseLOSInterference_broadside_M1 {A : ℝ} (hA : 0 ≤ A)
    (Dtilde Phi0 phi_l phi_k : ℝ)
    (hl : spatialFreq phi_l = 0) (hk : spatialFreq phi_k = 0) :
    pairwiseLOSInterference 1 A Dtilde Phi0 phi_l phi_k = A ^ 2 := by
  rw [pairwiseLOSInterference_eq_sinc_sq hA, hl, hk, antennaIndices_one]; simp

/-- Vanishing of `Real.sinc` at nonzero integer multiples of $\pi$. -/
theorem sinc_int_mul_pi_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    Real.sinc ((n : ℝ) * Real.pi) = 0 := by
  rw [Real.sinc_of_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.pi_ne_zero),
    Real.sin_int_mul_pi, zero_div]

/-- Exact single-beam null property for `pairwiseLOSInterference`: for $M = 1$ (treated as a
standalone algebraic identity independent of the Section I relation $M = 1 + \lfloor 2\tilde{D}
\rfloor$), when $\tilde{\phi}_\ell = 0$ and $\Delta_{\ell,k} = n\pi / \tilde{D}$ for $n \in
\mathbb{Z} \setminus \{0\}$, the pairwise LOS interference vanishes under `Real.sinc`. -/
theorem pairwiseLOSInterference_zero_at_integer_sep {A Dtilde : ℝ} (hA : 0 ≤ A) (hD : Dtilde ≠ 0)
    (Phi0 phi_l phi_k : ℝ) (hl : spatialFreq phi_l = 0)
    {n : ℤ} (hn : n ≠ 0) (hsep : spatialFreqDiff phi_l phi_k = (n : ℝ) * Real.pi / Dtilde) :
    pairwiseLOSInterference 1 A Dtilde Phi0 phi_l phi_k = 0 := by
  rw [pairwiseLOSInterference_eq_sinc_sq hA]
  have hfk : Dtilde * spatialFreq phi_k = -((n : ℝ) * Real.pi) := by
    rw [spatialFreqDiff_def, hl, zero_sub] at hsep
    have h1 : Dtilde * (-spatialFreq phi_k) = (n : ℝ) * Real.pi := by rw [hsep]; field_simp
    linarith
  rw [antennaIndices_one, Finset.sum_singleton, Int.cast_zero, hl, mul_zero, sub_zero,
    Real.sinc_zero, one_mul, hfk, sub_neg_eq_add, zero_add, sinc_int_mul_pi_of_ne_zero hn]
  ring

/-- Under the paper's unnormalized $\mathrm{sinc}(x) = \sin(x)/x$ (`Real.sinc`), the interference
at the Section I element count $M = 1 + \lfloor 2\tilde{D} \rfloor = 5$ for $\tilde{D} = 2$,
$A = 1$, $\tilde{\phi}_\ell = 0$, and $\phi_k = -\arcsin(1/2)$—where
$\Delta_{\ell,k} = 1/\tilde{D}$—is strictly positive rather than a mainlobe null
(cf. Remark 2, item 3). -/
theorem pairwiseLOSInterference_pos_at_unit_sep :
    elementCount 2 = 5 ∧ spatialFreqDiff 0 (-Real.arcsin (1 / 2)) = 1 / 2 ∧
      0 < pairwiseLOSInterference 5 1 2 0 0 (-Real.arcsin (1 / 2)) := by
  have hcnt : elementCount 2 = 5 := by
    rw [elementCount_def]
    have hfl : Nat.floor (2 * (2 : ℝ)) = 4 := by norm_num
    rw [hfl]
  have hsin : spatialFreq (-Real.arcsin (1 / 2)) = -(1 / 2) := by
    rw [spatialFreq_def, Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)]
  have hdiff : spatialFreqDiff 0 (-Real.arcsin (1 / 2)) = 1 / 2 := by
    rw [spatialFreqDiff_def, spatialFreq_def, Real.sin_zero, hsin]
    ring
  refine ⟨hcnt, hdiff, ?_⟩
  rw [pairwiseLOSInterference_eq_sinc_sq (by norm_num), spatialFreq_def, Real.sin_zero, hsin]
  have hsum_pos :
      0 < ∑ m ∈ antennaIndices 5,
        Real.sinc ((m : ℝ) - 2 * 0) * Real.sinc ((m : ℝ) - 2 * -(1 / 2)) := by
    refine Finset.sum_pos (fun m hm => ?_) ⟨0, zero_mem_antennaIndices (by norm_num)⟩
    rw [mem_antennaIndices_iff] at hm
    have hm_lo : (-2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (-2 : ℤ) ≤ m)
    have hm_hi : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hs1 : 0 < Real.sinc ((m : ℝ) - 2 * 0) :=
      Real.sinc_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hs2 : 0 < Real.sinc ((m : ℝ) - 2 * -(1 / 2)) :=
      Real.sinc_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)
    exact mul_pos hs1 hs2
  have hsq_pos :
      0 < (1 * ∑ m ∈ antennaIndices 5,
        Real.sinc ((m : ℝ) - 2 * 0) * Real.sinc ((m : ℝ) - 2 * -(1 / 2))) ^ 2 := by
    rw [one_mul]
    exact sq_pos_of_pos hsum_pos
  positivity

/-- Exact multi-element null property under the normalized sinc convention
$\mathrm{sinc}_{\pi}(x) = \mathrm{sinc}(\pi x)$: for any array size $M$, when
$\tilde{\phi}_\ell = 0$ and $\Delta_{\ell,k} = n / \tilde{D}$ for
$n \in \mathbb{Z} \setminus \{0\}$, every term vanishes across all $m \in \mathcal{M}$, yielding
first nulls at $\Delta_{\ell,k} = \pm 1 / \tilde{D}$ and mainlobe width $2 / \tilde{D}$
(Remark 2, item 3, with normalized aperture $\tilde{D}$ in place of $Md$). -/
theorem normalizedSinc_sum_zero_at_integer_sep (M : ℕ) {Dtilde : ℝ} (hD : Dtilde ≠ 0)
    (phi_l phi_k : ℝ) (hl : spatialFreq phi_l = 0)
    {n : ℤ} (hn : n ≠ 0) (hsep : spatialFreqDiff phi_l phi_k = (n : ℝ) / Dtilde) :
    (∑ m ∈ antennaIndices M,
      Real.sinc (Real.pi * ((m : ℝ) - Dtilde * spatialFreq phi_l)) *
        Real.sinc (Real.pi * ((m : ℝ) - Dtilde * spatialFreq phi_k))) = 0 := by
  have hfk : Dtilde * spatialFreq phi_k = -(n : ℝ) := by
    rw [spatialFreqDiff_def, hl, zero_sub] at hsep
    have h1 : Dtilde * (-spatialFreq phi_k) = (n : ℝ) := by rw [hsep]; field_simp
    linarith
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m = 0
  · subst hm
    rw [Int.cast_zero, hfk, sub_neg_eq_add, zero_add]
    have harg : Real.pi * (n : ℝ) = (n : ℝ) * Real.pi := mul_comm _ _
    rw [harg, sinc_int_mul_pi_of_ne_zero hn, mul_zero]
  · rw [hl, mul_zero, sub_zero]
    have harg : Real.pi * (m : ℝ) = (m : ℝ) * Real.pi := mul_comm _ _
    rw [harg, sinc_int_mul_pi_of_ne_zero hm, zero_mul]

/-! ### Mainlobe Effective Interference Approximation -/

/-- Normalized angular separation
$\Theta_{\ell,k} = \tilde{D}(\tilde{\phi}_\ell - \tilde{\phi}_k)$ over half the mainlobe width. -/
@[nolint defsWithUnderscore]
def normAngularSep (Dtilde phi_l phi_k : ℝ) : ℝ := Dtilde * (spatialFreq phi_l - spatialFreq phi_k)

theorem normAngularSep_def (Dtilde phi_l phi_k : ℝ) :
    normAngularSep Dtilde phi_l phi_k = Dtilde * (spatialFreq phi_l - spatialFreq phi_k) := by
  rw [normAngularSep]

theorem normAngularSep_eq_mul_diff (Dtilde phi_l phi_k : ℝ) :
    normAngularSep Dtilde phi_l phi_k = Dtilde * spatialFreqDiff phi_l phi_k := by
  rw [normAngularSep_def, spatialFreqDiff_def]

/-- Normalized spatial-frequency sum
$\tilde{\Theta}_{\ell,k} = \tilde{D}(\tilde{\phi}_\ell - \tilde{\phi}_k / (-1))
= \tilde{D}(\tilde{\phi}_\ell + \tilde{\phi}_k)$. -/
@[nolint defsWithUnderscore]
def normAngularSum (Dtilde phi_l phi_k : ℝ) : ℝ := Dtilde * (spatialFreq phi_l + spatialFreq phi_k)

theorem normAngularSum_def (Dtilde phi_l phi_k : ℝ) :
    normAngularSum Dtilde phi_l phi_k = Dtilde * (spatialFreq phi_l + spatialFreq phi_k) := by
  rw [normAngularSum]

theorem normAngularSum_eq_mul_sum (Dtilde phi_l phi_k : ℝ) :
    normAngularSum Dtilde phi_l phi_k = Dtilde * spatialFreqSum phi_l phi_k := by
  rw [normAngularSum_def, spatialFreqSum_def]

/-- Mainlobe interference expression $J_{\ell,k}^{\mathrm{LOS}}$ over $\mathcal{M}$ written in
terms of $\Theta_{\ell,k}$ and $\tilde{\Theta}_{\ell,k}$ (repaired trigonometric form). -/
@[nolint defsWithUnderscore]
def mainlobeInterference (M : ℕ) (A Dtilde phi_l phi_k : ℝ) : ℝ :=
  (1 / (M : ℝ)) * (∑ m ∈ antennaIndices M,
    ((A / 2) * (Real.cos (normAngularSep Dtilde phi_l phi_k) -
      Real.cos (2 * (m : ℝ) - normAngularSum Dtilde phi_l phi_k))) /
      ((m : ℝ) * ((m : ℝ) - normAngularSum Dtilde phi_l phi_k) +
        Dtilde ^ 2 * (spatialFreq phi_l * spatialFreq phi_k))) ^ 2

theorem mainlobeInterference_def (M : ℕ) (A Dtilde phi_l phi_k : ℝ) :
    mainlobeInterference M A Dtilde phi_l phi_k =
      (1 / (M : ℝ)) * (∑ m ∈ antennaIndices M,
        ((A / 2) * (Real.cos (normAngularSep Dtilde phi_l phi_k) -
          Real.cos (2 * (m : ℝ) - normAngularSum Dtilde phi_l phi_k))) /
          ((m : ℝ) * ((m : ℝ) - normAngularSum Dtilde phi_l phi_k) +
            Dtilde ^ 2 * (spatialFreq phi_l * spatialFreq phi_k))) ^ 2 := by
  rw [mainlobeInterference]

/-- Mainlobe effective interference approximation
$J_{\ell,k}^{\mathrm{LOS}} \cdot \mathbf{1}(|\Theta_{\ell,k}| \le 1)$
truncating sidelobe contributions outside $|\Theta_{\ell,k}| \le 1$. -/
@[nolint defsWithUnderscore]
def approxMainlobeInterference (M : ℕ) (A Dtilde phi_l phi_k : ℝ) : ℝ :=
  if |normAngularSep Dtilde phi_l phi_k| ≤ 1 then mainlobeInterference M A Dtilde phi_l phi_k else 0

theorem approxMainlobeInterference_def (M : ℕ) (A Dtilde phi_l phi_k : ℝ) :
    approxMainlobeInterference M A Dtilde phi_l phi_k =
      if |normAngularSep Dtilde phi_l phi_k| ≤ 1 then
        mainlobeInterference M A Dtilde phi_l phi_k else 0 := by
  rw [approxMainlobeInterference]

@[simp]
theorem approxMainlobeInterference_of_gt_one (M : ℕ) (A Dtilde phi_l phi_k : ℝ)
    (h : 1 < |normAngularSep Dtilde phi_l phi_k|) :
    approxMainlobeInterference M A Dtilde phi_l phi_k = 0 := by
  rw [approxMainlobeInterference_def]; split_ifs with hle <;> [linarith; rfl]

/-- Away from coordinate singularities, `mainlobeInterference` coincides identically with
`pairwiseLOSInterference`. -/
theorem mainlobeInterference_eq_pairwiseLOSInterference {A : ℝ} (hA : 0 ≤ A)
    (M : ℕ) (Dtilde Phi0 phi_l phi_k : ℝ)
    (hnonnull : ∀ m ∈ antennaIndices M,
      (m : ℝ) ≠ Dtilde * spatialFreq phi_l ∧ (m : ℝ) ≠ Dtilde * spatialFreq phi_k) :
    mainlobeInterference M A Dtilde phi_l phi_k =
      pairwiseLOSInterference M A Dtilde Phi0 phi_l phi_k := by
  rw [theorem1_pairwiseLOSInterference_eq hA M Dtilde Phi0 phi_l phi_k hnonnull,
    mainlobeInterference_def]
  have hsum : (∑ m ∈ antennaIndices M,
      ((A / 2) * (Real.cos (normAngularSep Dtilde phi_l phi_k) -
        Real.cos (2 * (m : ℝ) - normAngularSum Dtilde phi_l phi_k))) /
        ((m : ℝ) * ((m : ℝ) - normAngularSum Dtilde phi_l phi_k) +
          Dtilde ^ 2 * (spatialFreq phi_l * spatialFreq phi_k))) =
      (∑ m ∈ antennaIndices M,
        losNumerator A Dtilde phi_l phi_k m / losDenominator Dtilde phi_l phi_k m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [losNumerator_def, losDenominator_def, normAngularSep_eq_mul_diff, normAngularSum_eq_mul_sum]
  rw [hsum]

/-- Within the mainlobe $|\Theta_{\ell,k}| \le 1$ (away from coordinate singularities),
`approxMainlobeInterference` equals the exact `pairwiseLOSInterference`. -/
theorem approxMainlobeInterference_eq_of_mem_mainlobe {A : ℝ} (hA : 0 ≤ A)
    (M : ℕ) (Dtilde Phi0 phi_l phi_k : ℝ)
    (hmain : |normAngularSep Dtilde phi_l phi_k| ≤ 1)
    (hnonnull : ∀ m ∈ antennaIndices M,
      (m : ℝ) ≠ Dtilde * spatialFreq phi_l ∧ (m : ℝ) ≠ Dtilde * spatialFreq phi_k) :
    approxMainlobeInterference M A Dtilde phi_l phi_k =
      pairwiseLOSInterference M A Dtilde Phi0 phi_l phi_k := by
  rw [approxMainlobeInterference_def]; split_ifs
  exact mainlobeInterference_eq_pairwiseLOSInterference hA M Dtilde Phi0 phi_l phi_k hnonnull

/-! ### Compiling Counterexamples for `README.md#formalization-notes` -/

/-- Counterexample to the un-repaired numerator formula
$\frac{A}{2}[\cos(m - \tilde{D}\Delta_{\ell,k}) - \cos(m - \tilde{D}\tilde{\Delta}_{\ell,k})]$:
at $m = 1$, $A = 1$, $\tilde{D} = 1$, $\phi_\ell = \phi_k = 0$, the printed numerator evaluates to
$0$ whereas $\sqrt{A}\sin(m - \tilde{D}\sin\phi_\ell)\sqrt{A}\sin(m - \tilde{D}\sin\phi_k) =
\sin(1)^2 > 0$. -/
theorem errata_theorem1_numerator_counterexample :
    let m : ℤ := 1; let A : ℝ := 1; let Dtilde : ℝ := 1; let phi_l : ℝ := 0; let phi_k : ℝ := 0
    (A / 2) * (Real.cos ((m : ℝ) - Dtilde * spatialFreqDiff phi_l phi_k) -
        Real.cos ((m : ℝ) - Dtilde * spatialFreqSum phi_l phi_k)) = 0 ∧
      0 < Real.sqrt A * Real.sin ((m : ℝ) - Dtilde * spatialFreq phi_l) *
          (Real.sqrt A * Real.sin ((m : ℝ) - Dtilde * spatialFreq phi_k)) ∧
      (A / 2) * (Real.cos ((m : ℝ) - Dtilde * spatialFreqDiff phi_l phi_k) -
          Real.cos ((m : ℝ) - Dtilde * spatialFreqSum phi_l phi_k)) ≠
        Real.sqrt A * Real.sin ((m : ℝ) - Dtilde * spatialFreq phi_l) *
          (Real.sqrt A * Real.sin ((m : ℝ) - Dtilde * spatialFreq phi_k)) := by
  dsimp; rw [spatialFreqDiff_def, spatialFreqSum_def, spatialFreq_def]
  simp only [Int.cast_one, Real.sin_zero, sub_self, add_zero, mul_zero, sub_zero,
    Real.sqrt_one, one_mul]
  have hpos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hsq : 0 < Real.sin 1 * Real.sin 1 := mul_pos hpos hpos
  exact ⟨trivial, hsq, hsq.ne⟩

/-- Counterexample to the un-repaired denominator formula
$m(m - \tilde{D}\Delta_{\ell,k}) + \tilde{D}^2(\tilde{\phi}_\ell \tilde{\phi}_k)$: at $m = 1$,
$\tilde{D} = 1$, $\phi_\ell = \phi_k = \arcsin(1/2)$, the printed denominator evaluates to $5/4$
whereas $(m - \tilde{D}\sin\phi_\ell)(m - \tilde{D}\sin\phi_k) = 1/4$. -/
theorem errata_theorem1_denominator_counterexample :
    let m : ℤ := 1; let Dtilde : ℝ := 1
    let phi_l : ℝ := Real.arcsin (1 / 2); let phi_k : ℝ := Real.arcsin (1 / 2)
    (m : ℝ) * ((m : ℝ) - Dtilde * spatialFreqDiff phi_l phi_k) +
        Dtilde ^ 2 * (spatialFreq phi_l * spatialFreq phi_k) = 5 / 4 ∧
      ((m : ℝ) - Dtilde * spatialFreq phi_l) * ((m : ℝ) - Dtilde * spatialFreq phi_k) = 1 / 4 ∧
      (m : ℝ) * ((m : ℝ) - Dtilde * spatialFreqDiff phi_l phi_k) +
          Dtilde ^ 2 * (spatialFreq phi_l * spatialFreq phi_k) ≠
        ((m : ℝ) - Dtilde * spatialFreq phi_l) * ((m : ℝ) - Dtilde * spatialFreq phi_k) := by
  dsimp
  rw [spatialFreqDiff_def, spatialFreq_def, Real.sin_arcsin (by norm_num) (by norm_num)]
  norm_num

private theorem antennaIndices_three : antennaIndices 3 = {-1, 0, 1} := by
  ext m; simp only [mem_antennaIndices_iff, Finset.mem_insert, Finset.mem_singleton]; omega

/-- Counterexample showing that shifting the summation index set from the symmetric focal-arc set
$\mathcal{M} = \{-1, 0, 1\}$ to $\{0, 1, 2\}$ changes the interference power: for $M = 3$, $A = 1$,
$\tilde{D} = 1$, $\Phi_0 = 0$, and $\phi_\ell = \phi_k = \arcsin(1/4)$, one has
`pairwiseLOSInterferenceIco 3 1 1 0 phi phi < pairwiseLOSInterference 3 1 1 0 phi phi`. -/
theorem errata_theorem1_index_shift_counterexample :
    let phi : ℝ := Real.arcsin (1 / 4)
    pairwiseLOSInterferenceIco 3 1 1 0 phi phi < pairwiseLOSInterference 3 1 1 0 phi phi ∧
      pairwiseLOSInterference 3 1 1 0 phi phi ≠ pairwiseLOSInterferenceIco 3 1 1 0 phi phi := by
  intro phi
  have hsin : spatialFreq phi = 1 / 4 := by
    rw [spatialFreq_def]; exact Real.sin_arcsin (by norm_num) (by norm_num)
  rw [pairwiseLOSInterference_eq_sinc_sq (by norm_num),
    pairwiseLOSInterferenceIco_eq_sinc_sq (by norm_num), hsin]
  have hsumM : (∑ m ∈ antennaIndices 3,
      Real.sinc ((m : ℝ) - 1 * (1 / 4 : ℝ)) * Real.sinc ((m : ℝ) - 1 * (1 / 4 : ℝ))) =
      Real.sinc (5 / 4) ^ 2 + Real.sinc (1 / 4) ^ 2 + Real.sinc (3 / 4) ^ 2 := by
    rw [antennaIndices_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have hn1 : ((-1 : ℤ) : ℝ) - 1 * (1 / 4 : ℝ) = -(5 / 4 : ℝ) := by norm_num
    have hn0 : ((0 : ℤ) : ℝ) - 1 * (1 / 4 : ℝ) = -(1 / 4 : ℝ) := by norm_num
    have hp1 : ((1 : ℤ) : ℝ) - 1 * (1 / 4 : ℝ) = 3 / 4 := by norm_num
    rw [hn1, hn0, hp1, Real.sinc_neg, Real.sinc_neg]; ring
  have hsumR : (∑ m ∈ Finset.range 3,
      Real.sinc ((m : ℝ) - 1 * (1 / 4 : ℝ)) * Real.sinc ((m : ℝ) - 1 * (1 / 4 : ℝ))) =
      Real.sinc (7 / 4) ^ 2 + Real.sinc (1 / 4) ^ 2 + Real.sinc (3 / 4) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hp0 : ((0 : ℕ) : ℝ) - 1 * (1 / 4 : ℝ) = -(1 / 4 : ℝ) := by norm_num
    have hp1 : ((1 : ℕ) : ℝ) - 1 * (1 / 4 : ℝ) = 3 / 4 := by norm_num
    have hp2 : ((2 : ℕ) : ℝ) - 1 * (1 / 4 : ℝ) = 7 / 4 := by norm_num
    rw [hp0, hp1, hp2, Real.sinc_neg]; ring
  rw [hsumM, hsumR]
  have hs14 : 0 < Real.sinc (1 / 4) :=
    Real.sinc_pos (by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three])
  have hs34 : 0 < Real.sinc (3 / 4) :=
    Real.sinc_pos (by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three])
  have hs54 : (3 / 5 : ℝ) < Real.sinc (5 / 4) := by
    rw [Real.sinc_of_ne_zero (by norm_num)]
    linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 5 / 4 by norm_num)]
  have hs74_le : Real.sinc (7 / 4) ≤ 4 / 7 := by
    have hle := Real.sinc_le_inv_abs (show (7 / 4 : ℝ) ≠ 0 by norm_num)
    rw [abs_of_pos (by norm_num)] at hle; linarith
  have hs74_pos : 0 < Real.sinc (7 / 4) :=
    Real.sinc_pos (by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three])
  have hsq_lt : Real.sinc (7 / 4) ^ 2 < Real.sinc (5 / 4) ^ 2 := by nlinarith
  have hlt :
      (1 / (3 : ℝ)) *
          (1 * (Real.sinc (7 / 4) ^ 2 + Real.sinc (1 / 4) ^ 2 + Real.sinc (3 / 4) ^ 2)) ^ 2 <
        (1 / (3 : ℝ)) *
          (1 * (Real.sinc (5 / 4) ^ 2 + Real.sinc (1 / 4) ^ 2 + Real.sinc (3 / 4) ^ 2)) ^ 2 := by
    nlinarith [sq_pos_of_pos hs14, sq_pos_of_pos hs34]
  exact ⟨hlt, hlt.ne'⟩

/-- Counterexample to the misplaced exponent in the density integrand, where
$\sqrt{1 - (z/\tilde{D} + y^2)}$ is printed instead of $\sqrt{1 - (z/\tilde{D} + y)^2}$: at
$\tilde{D} = 1$, $z = 1$, $y = -1/2$, the point lies in the eq. (12) integration domain
($|z| \le \sqrt{3}\tilde{D}$ and $y \in [y_L, y_U]$), and the true radicand
$1 - (z/\tilde{D} + y)^2 = 3/4 > 0$ whereas the printed radicand
$1 - (z/\tilde{D} + y^2) = -1/4 < 0$. -/
theorem errata_prop1_density_exponent_counterexample :
    let Dtilde : ℝ := 1; let z : ℝ := 1; let y : ℝ := -1 / 2
    |z| ≤ Real.sqrt 3 * Dtilde ∧
      densityLowerBound Dtilde z ≤ y ∧ y ≤ densityUpperBound Dtilde z ∧
      1 - (z / Dtilde + y) ^ 2 = 3 / 4 ∧ 1 - (z / Dtilde + y ^ 2) = -(1 / 4) ∧
      1 - (z / Dtilde + y) ^ 2 ≠ 1 - (z / Dtilde + y ^ 2) := by
  dsimp only
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [abs_of_pos (by norm_num), mul_one]
    exact hsqrt.le
  · rw [densityLowerBound_def, max_le_iff]
    constructor <;> linarith
  · rw [densityUpperBound_def, le_min_iff]
    constructor <;> linarith

end

end Papers.arxiv_2205_02607
