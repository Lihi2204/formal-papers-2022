module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. Christian, "Initial Orbit
   Determination from Only Heading Measurements", arXiv:2210.10120,
   https://arxiv.org/abs/2210.10120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10120.OrbitalPlane
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Heading-Only Iterative IOD Scheme (`arXiv:2210.10120`, Section 3.2.2)

Formalizes Section 3.2.2 (*"Developing the Iterative Scheme"*, Equations 33–42b) of John A.
Christian, *"Initial Orbit Determination from Only Heading Measurements"* (`arXiv:2210.10120v2`):

1. **Low-eccentricity regularization and numeric eccentric anomaly (Equations 33–34)**:
   - `paramCenterPrime`, `defaultRefDir`, `regularizedRefDir`: Equation (33) defining the reference
     direction $\mathbf{d}' = \mathbf{c}'$ when $e = \|\mathbf{c}'\| / R > e_{\min}$ and
     $[1, 0, 0]^T$ otherwise, together with non-vanishing $\mathbf{d}' \neq 0$ for all
     $e_{\min} \ge 0$ (`regularizedRefDir_ne_zero`).
   - `eccAnomalyNumeric`, `eccAnomalyNumeric_eq_hodograph_of_gt`,
     `eccAnomalyNumeric_initialGuess`, `eccAnomalyNumeric_toIntermediateFrame_eq_true`:
     Equation (34), circular initial-guess
     well-posedness, and exact reduction to `eccAnomalyHodograph` and `eccAnomalyFromTrue`
     whenever $e > e_{\min}$.

2. **Predicted mean anomaly $g(\mathbf{x}, \mathbf{s}'_i)$, time-of-flight
   $f(\mathbf{x}, \mathbf{s}'_i, \mathbf{s}'_j)$, and single-period periapsis wrap $k \in \{0, 1\}$
   (Equations 35–36)**:
   - `predictedMeanAnomaly`, `printedPredictedMeanAnomaly`: Equation (35) for $g(\mathbf{x},
     \mathbf{s}'_i)$.
   - `timeOfFlightGeneral`, `predictedTimeOfFlight`, `printedPredictedTimeOfFlight`,
     `timeOfFlight_eq_div_meanMotion`: Equation (36) expressing $\Delta t_{ij} = (2\pi k + M_j -
     M_i) / n = f(\mathbf{x}, \mathbf{s}'_i, \mathbf{s}'_j)$.
   - `singlePeriodWrapCount`, `singlePeriodTimeOfFlight`, `singlePeriodTimeOfFlight_pos`,
     `singlePeriodTimeOfFlight_eq_exact`: the single-period periapsis wrap rule $k \in \{0, 1\}$
     (`main.tex:383–384`) and proof that it recovers $\Delta t_{ij} = t_j - t_i > 0$ whenever
     $0 < \Delta t_{ij} < P = 2\pi / n$.

3. **Taylor linearization ($C^2$ smoothness and $\mathcal{O}(\|\delta\mathbf{x}\|^2)$ remainder),
   $\binom{4}{2}$ and $\binom{m}{2}$ Jacobian residual systems, Levenberg–Marquardt existence and
   uniqueness, and exact zero-noise recovery (Equations 37–42b)**:
   - `tofLinearApprox`, `tofTaylorRemainder_isLittleO`, `tofTaylorRemainder_isBigO`,
     `contDiffAt_eccAnomalyNumeric`, `contDiffAt_predictedMeanAnomaly`,
     `contDiffAt_predictedTimeOfFlight`, `predictedTimeOfFlight_taylorRemainder_isBigO`:
     $C^\infty$/$C^2$ smoothness of `predictedTimeOfFlight` on the regular elliptic domain and
     first-order Taylor expansion of $\Delta t_{ij}$ about $\mathbf{x}^{(m)}$ with
     $\mathcal{O}(\|\delta\mathbf{x}\|^2)$ remainder (Equations 37–38).
   - `fourObsPairs`, `tofResidualVec6`, `tofJacobianMatrix6`, `IsLevenbergMarquardtStep`,
     `isLevenbergMarquardtStep_unique`, `existsUnique_isLevenbergMarquardtStep`, `OrderedPair`,
     `tofResidualVec`, `tofJacobianMatrix`, `IsLevenbergMarquardtStepGen`,
     `isLevenbergMarquardtStepGen_unique`, `existsUnique_isLevenbergMarquardtStepGen`,
     `hodographIterateUpdate`: the $\binom{4}{2} = 6$-pair and general $\binom{m}{2}$-pair residual
     systems (Equation 39, `main.tex:394–411`), existence and uniqueness of the damped
     Levenberg–Marquardt step for $\lambda > 0$, and iterate update
     $\mathbf{x}^{(m+1)} = \mathbf{x}^{(m)} + \delta\mathbf{x}^{(m)}$ (Equation 40).
   - `recoveredHodographRadius`, `recoveredHodographCenter`, `recoveredPerifocalQ`,
     `recoveredPerifocalP`, `recoveredPerifocal_isRightHandedFrame3`,
     `exactZeroNoise_iod_recovery_general`, `exactZeroNoise_iod_recovery`: Equations (41) and
     (42a)–(42b) recovering $(R, \mathbf{c}, \hat{\mathbf{p}}, \hat{\mathbf{q}}, h, e, a)$ with
     identically zero time-of-flight residual at the true hodograph parameter vector $\mathbf{x}^*$.
-/

public section

namespace Papers.arxiv_2210_10120

open Asymptotics InnerProductGeometry Matrix Real Set
open scoped InnerProductSpace Matrix Real

/-! ### Section 3.2.2: Low-Eccentricity Regularization and Numeric Eccentric Anomaly
(Equations 33–34) -/

/-- In-plane hodograph center vector $\mathbf{c}'(\mathbf{x}) = [x_2, x_3, 0]^T = [c'_1, c'_2, 0]^T$
extracted from the parameter vector $\mathbf{x} = [R, c'_1, c'_2]^T$ (`main.tex:302–305, 340–341`,
Equations 25 and 31). -/
noncomputable def paramCenterPrime (x : Vec3) : Vec3 :=
  !₂[x 1, x 2, 0]

/-- Unfolding lemma for `paramCenterPrime`. -/
theorem paramCenterPrime_def (x : Vec3) :
    paramCenterPrime x = !₂[x 1, x 2, 0] := by
  rfl

/-- Component evaluations of `paramCenterPrime`. -/
@[simp, grind =]
theorem paramCenterPrime_zero (x : Vec3) : paramCenterPrime x 0 = x 1 := by
  rfl

@[simp, grind =]
theorem paramCenterPrime_one (x : Vec3) : paramCenterPrime x 1 = x 2 := by
  rfl

@[simp, grind =]
theorem paramCenterPrime_two (x : Vec3) : paramCenterPrime x 2 = 0 := by
  rfl

/-- Extracting `paramCenterPrime` from `hodographParamVec R (c' 0) (c' 1)` recovers any in-plane
center vector $\mathbf{c}' = [c'_1, c'_2, 0]^T$ (`main.tex:302–305, 340–341`). -/
theorem paramCenterPrime_hodographParamVec {a b w c : Vec3} (hc : ⟪w, c⟫_ℝ = 0) (R : ℝ) :
    let c' := toIntermediateFrame a b w c
    paramCenterPrime (hodographParamVec R (c' 0) (c' 1)) = c' := by
  dsimp
  rw [paramCenterPrime_def, hodographParamVec_one, hodographParamVec_two,
    toIntermediateFrame_eq_inPlane hc]
  rfl

/-- Default unit reference direction $[1, 0, 0]^T$ used when $e = \|\mathbf{c}'\| / R \le e_{\min}$
(`main.tex:353–356`, Equation 33). -/
noncomputable def defaultRefDir : Vec3 :=
  !₂[1, 0, 0]

/-- `defaultRefDir` is a unit vector, hence non-zero. -/
theorem norm_defaultRefDir : ‖defaultRefDir‖ = 1 := by
  have hsq : ‖defaultRefDir‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, defaultRefDir, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three]
    simp
  nlinarith [norm_nonneg defaultRefDir]

/-- Regularized reference direction $\mathbf{d}'$ (`main.tex:352–357`, Equation 33):
$$\mathbf{d}' = \begin{cases}
  \mathbf{c}' & \text{if } e = \|\mathbf{c}'\| / R > e_{\min}, \\
  [1, 0, 0]^T & \text{otherwise.}
\end{cases}$$ -/
noncomputable def regularizedRefDir (eMin R : ℝ) (c' : Vec3) : Vec3 :=
  if eMin < ‖c'‖ / R then c' else defaultRefDir

/-- Unfolding lemma for `regularizedRefDir`. -/
theorem regularizedRefDir_def (eMin R : ℝ) (c' : Vec3) :
    regularizedRefDir eMin R c' = if eMin < ‖c'‖ / R then c' else defaultRefDir := by
  rfl

/-- Above the threshold $e = \|\mathbf{c}'\| / R > e_{\min}$, $\mathbf{d}' = \mathbf{c}'$
(`main.tex:354`, Equation 33 first branch). -/
theorem regularizedRefDir_of_gt {eMin R : ℝ} {c' : Vec3} (h : eMin < ‖c'‖ / R) :
    regularizedRefDir eMin R c' = c' := by
  rw [regularizedRefDir_def]
  split_ifs
  rfl

/-- At or below the threshold $e = \|\mathbf{c}'\| / R \le e_{\min}$,
$\mathbf{d}' = [1, 0, 0]^T$ (`main.tex:355`, Equation 33 second branch). -/
theorem regularizedRefDir_of_le {eMin R : ℝ} {c' : Vec3} (h : ‖c'‖ / R ≤ eMin) :
    regularizedRefDir eMin R c' = defaultRefDir := by
  rw [regularizedRefDir_def]
  split_ifs with hlt
  · exfalso
    linarith
  · rfl

/-- At the circular-orbit initial guess $\mathbf{c}' = \mathbf{0}$ with $e_{\min} \ge 0$,
$\mathbf{d}' = [1, 0, 0]^T$ (`main.tex:351–357`). -/
theorem regularizedRefDir_zero {eMin : ℝ} (heMin : 0 ≤ eMin) (R : ℝ) :
    regularizedRefDir eMin R 0 = defaultRefDir := by
  apply regularizedRefDir_of_le
  simpa using heMin

/-- For any non-negative eccentricity threshold $e_{\min} \ge 0$, the regularized reference
direction $\mathbf{d}'$ is always non-zero (`main.tex:351–358`). -/
theorem regularizedRefDir_ne_zero {eMin : ℝ} (heMin : 0 ≤ eMin) (R : ℝ) (c' : Vec3) :
    regularizedRefDir eMin R c' ≠ 0 := by
  rw [regularizedRefDir_def]
  split_ifs with h
  · intro hc0
    rw [hc0, norm_zero, zero_div] at h
    linarith
  · intro hd0
    have hnorm := norm_defaultRefDir
    rw [hd0, norm_zero] at hnorm
    norm_num at hnorm

/-- Regularized numeric estimate of eccentric anomaly $E_i$ (`main.tex:359–362`, Equation 34,
):
$$E_i = \mathrm{atan2}\left(\sqrt{R^2 - \mathbf{c}'^T\mathbf{c}'}\,
  \left[\hat{\mathbf{w}}^T(\mathbf{d}' \times \mathbf{s}'_i)\right], \,
  R\,\mathbf{d}'^T\mathbf{s}'_i\right).$$ -/
noncomputable def eccAnomalyNumeric (eMin : ℝ) (w x s' : Vec3) : ℝ :=
  let R := x 0
  let c' := paramCenterPrime x
  let d' := regularizedRefDir eMin R c'
  Real.arctan2 (Real.sqrt (R ^ 2 - ⟪c', c'⟫_ℝ) * ⟪w, cross3 d' s'⟫_ℝ) (R * ⟪d', s'⟫_ℝ)

/-- Unfolding lemma for `eccAnomalyNumeric`. -/
theorem eccAnomalyNumeric_def (eMin : ℝ) (w x s' : Vec3) :
    eccAnomalyNumeric eMin w x s' =
      Real.arctan2
        (Real.sqrt (x 0 ^ 2 - ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ) *
          ⟪w, cross3 (regularizedRefDir eMin (x 0) (paramCenterPrime x)) s'⟫_ℝ)
        (x 0 * ⟪regularizedRefDir eMin (x 0) (paramCenterPrime x), s'⟫_ℝ) := by
  rfl

/-- Whenever $e = \|\mathbf{c}'\| / R > e_{\min}$, Equation (34) (`eccAnomalyNumeric`) agrees
identically with the unregularized hodograph eccentric anomaly formula Equation (21)
(`eccAnomalyHodograph`) (`main.tex:259, 354, 361`). -/
theorem eccAnomalyNumeric_eq_hodograph_of_gt {eMin : ℝ} (w x s' : Vec3)
    (he : eMin < ‖paramCenterPrime x‖ / x 0) :
    eccAnomalyNumeric eMin w x s' =
      eccAnomalyHodograph (x 0) (paramCenterPrime x) w s' := by
  rw [eccAnomalyNumeric_def, regularizedRefDir_of_gt he, eccAnomalyHodograph_def]

/-- At the circular-orbit initial guess $\mathbf{x}^{(0)} = [R_0, 0, 0]^T$ ($R_0 > 0$,
$e_{\min} \ge 0$), the regularized reference direction $\mathbf{d}' = [1, 0, 0]^T$ resolves the
$\mathrm{atan2}(0, 0)$ singularity and evaluates Equation (34) to the polar angle
$\mathrm{atan2}(s'_2, s'_1)$ of $\mathbf{s}'$ in the intermediate plane (`main.tex:351–363`). -/
theorem eccAnomalyNumeric_initialGuess {eMin R₀ : ℝ} (heMin : 0 ≤ eMin) (hR₀ : 0 < R₀)
    (s' : Vec3) :
    eccAnomalyNumeric eMin intermediateNormal (initialGuessParamVec R₀) s' =
      Real.arctan2 (s' 1) (s' 0) := by
  have hcp0 : paramCenterPrime (initialGuessParamVec R₀) = 0 := by
    ext k
    fin_cases k <;> simp [paramCenterPrime_def, initialGuessParamVec_def]
  have hx0 : initialGuessParamVec R₀ 0 = R₀ := by
    simp [initialGuessParamVec_def]
  have hcross : ⟪intermediateNormal, cross3 defaultRefDir s'⟫_ℝ = s' 1 := by
    rw [intermediateNormal_def, defaultRefDir, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    simp
  have hdot : ⟪defaultRefDir, s'⟫_ℝ = s' 0 := by
    simp [defaultRefDir, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  rw [eccAnomalyNumeric_def, hcp0, hx0, regularizedRefDir_zero heMin R₀, inner_zero_left,
    sub_zero, Real.sqrt_sq (le_of_lt hR₀), hcross, hdot, Real.arctan2_def, Real.arctan2_def]
  have hz :
      (((R₀ * s' 0 : ℝ) : ℂ) + ((R₀ * s' 1 : ℝ) : ℂ) * Complex.I) =
        (R₀ : ℂ) * (((s' 0 : ℝ) : ℂ) + ((s' 1 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hz, Complex.arg_real_mul _ hR₀]

/-- Frame invariance and exactness of Equation (34) (`main.tex:359–362`): for an orbit with
eccentricity $e > e_{\min}$ and intermediate frame $\{\hat{\mathbf{a}}, \hat{\mathbf{b}},
\hat{\mathbf{w}}\}$, evaluating `eccAnomalyNumeric` on the intermediate-frame parameter vector
$\mathbf{x}^* = [R, c'_1, c'_2]^T$ and transformed heading $\mathbf{s}'_i = \mathbf{T}\mathbf{s}_i$
recovers the exact eccentric anomaly `eccAnomalyFromTrue e θᵢ`. -/
theorem eccAnomalyNumeric_toIntermediateFrame_eq_true {μ h e eMin : ℝ} (hμ : 0 < μ) (hh : 0 < h)
    (heMin : 0 ≤ eMin) (he : eMin < e) {p q w a b s : Vec3}
    (hfp : IsRightHandedFrame3 p q w) (hfa : IsRightHandedFrame3 a b w) (θ : ℝ)
    (hs : IsHeadingVector s (perifocalVelocity μ h e p q θ)) :
    let R := hodographRadius μ h
    let c := hodographCenter μ h e q
    let c' := toIntermediateFrame a b w c
    let x := hodographParamVec R (c' 0) (c' 1)
    eccAnomalyNumeric eMin intermediateNormal x (toIntermediateFrame a b w s) =
      eccAnomalyFromTrue e θ := by
  dsimp
  set R := hodographRadius μ h
  set c := hodographCenter μ h e q
  set c' := toIntermediateFrame a b w c
  set x := hodographParamVec R (c' 0) (c' 1)
  have he0 : 0 < e := lt_of_le_of_lt heMin he
  have hR_pos : 0 < R := by
    rw [show R = hodographRadius μ h from rfl, hodographRadius_apply]
    exact div_pos hμ hh
  have hc_orth : ⟪w, c⟫_ℝ = 0 := (inner_w_hodographCenter_and_velocity hfp θ).1
  have hcp : paramCenterPrime x = c' := paramCenterPrime_hodographParamVec hc_orth R
  have hnorm_c' : ‖c'‖ / R = e := by
    rw [norm_toIntermediateFrame hfa, norm_hodographCenter hfp.norm_n (le_of_lt hR_pos)
      (le_of_lt he0), mul_div_cancel_left₀ e (ne_of_gt hR_pos)]
  have hgt : eMin < ‖paramCenterPrime x‖ / x 0 := by
    simpa [x, hcp, hnorm_c'] using he
  rw [eccAnomalyNumeric_eq_hodograph_of_gt _ _ _ hgt, hcp, hodographParamVec_zero]
  rw [eccAnomalyHodograph_def, inner_toIntermediateFrame hfa c c,
    inner_intermediateNormal_cross3_toIntermediateFrame hfa c s,
    inner_toIntermediateFrame hfa c s, ← eccAnomalyHodograph_def]
  exact eccAnomalyHodograph_eq_eccAnomalyFromTrue hμ hh he0 hfp θ hs

/-! ### Predicted Mean Anomaly $g$, Time-of-Flight $f$, and Single-Period Wrap $k \in \{0, 1\}$
(Equations 35–36) -/

/-- Predicted mean anomaly function $M_i = g(\mathbf{x}, \mathbf{s}'_i) =
E_i - (\|\mathbf{c}'\| / R)\sin E_i$ using the classical Kepler equation (`main.tex:365–373`,
Equation 35 with classical Kepler sign; see `README.md#formalization-notes`). -/
noncomputable def predictedMeanAnomaly (eMin : ℝ) (w x s' : Vec3) : ℝ :=
  let R := x 0
  let c' := paramCenterPrime x
  let E := eccAnomalyNumeric eMin w x s'
  keplerMeanAnomaly (‖c'‖ / R) E

/-- Unfolding lemma for `predictedMeanAnomaly`. -/
theorem predictedMeanAnomaly_def (eMin : ℝ) (w x s' : Vec3) :
    predictedMeanAnomaly eMin w x s' =
      eccAnomalyNumeric eMin w x s' -
        (‖paramCenterPrime x‖ / x 0) * Real.sin (eccAnomalyNumeric eMin w x s') := by
  rw [predictedMeanAnomaly, keplerMeanAnomaly_apply]

/-- Printed display formula for $g(\mathbf{x}, \mathbf{s}'_i) = E_i + (\|\mathbf{c}'\| / R)\sin E_i$
in Equation (35) (`main.tex:368–372`). -/
noncomputable def printedPredictedMeanAnomaly (eMin : ℝ) (w x s' : Vec3) : ℝ :=
  let R := x 0
  let c' := paramCenterPrime x
  let E := eccAnomalyNumeric eMin w x s'
  printedMeanAnomaly (‖c'‖ / R) E

/-- Unfolding lemma for `printedPredictedMeanAnomaly`. -/
theorem printedPredictedMeanAnomaly_def (eMin : ℝ) (w x s' : Vec3) :
    printedPredictedMeanAnomaly eMin w x s' =
      eccAnomalyNumeric eMin w x s' +
        (‖paramCenterPrime x‖ / x 0) * Real.sin (eccAnomalyNumeric eMin w x s') := by
  rw [printedPredictedMeanAnomaly, printedMeanAnomaly_apply]

/-- At the true hodograph parameter vector $\mathbf{x}^* = [R, c'_1, c'_2]^T$ of an orbit with
$e > e_{\min}$, `predictedMeanAnomaly` recovers the exact Kepler mean anomaly
$M_i = E_i - e\sin E_i$ (`main.tex:365–373`, Equation 35). -/
theorem predictedMeanAnomaly_eq_true {μ h e eMin : ℝ} (hμ : 0 < μ) (hh : 0 < h)
    (heMin : 0 ≤ eMin) (he : eMin < e) {p q w a b s : Vec3}
    (hfp : IsRightHandedFrame3 p q w) (hfa : IsRightHandedFrame3 a b w) (θ : ℝ)
    (hs : IsHeadingVector s (perifocalVelocity μ h e p q θ)) :
    let R := hodographRadius μ h
    let c := hodographCenter μ h e q
    let c' := toIntermediateFrame a b w c
    let x := hodographParamVec R (c' 0) (c' 1)
    predictedMeanAnomaly eMin intermediateNormal x (toIntermediateFrame a b w s) =
      keplerMeanAnomaly e (eccAnomalyFromTrue e θ) := by
  dsimp
  set R := hodographRadius μ h
  set c := hodographCenter μ h e q
  set c' := toIntermediateFrame a b w c
  set x := hodographParamVec R (c' 0) (c' 1)
  have he0 : 0 < e := lt_of_le_of_lt heMin he
  have hR_pos : 0 < R := by
    rw [show R = hodographRadius μ h from rfl, hodographRadius_apply]
    exact div_pos hμ hh
  have hc_orth : ⟪w, c⟫_ℝ = 0 := (inner_w_hodographCenter_and_velocity hfp θ).1
  have hcp : paramCenterPrime x = c' := paramCenterPrime_hodographParamVec hc_orth R
  have hnorm_c' : ‖c'‖ / R = e := by
    rw [norm_toIntermediateFrame hfa, norm_hodographCenter hfp.norm_n (le_of_lt hR_pos)
      (le_of_lt he0), mul_div_cancel_left₀ e (ne_of_gt hR_pos)]
  have hE := eccAnomalyNumeric_toIntermediateFrame_eq_true hμ hh heMin he hfp hfa θ hs
  rw [predictedMeanAnomaly_def, hcp, hodographParamVec_zero, hnorm_c', hE, keplerMeanAnomaly_apply]

/-- General predicted time-of-flight function $f(\mathbf{x}, \mathbf{s}'_i, \mathbf{s}'_j)$ for a
given mean-anomaly predictor $g$ and periapsis-passage integer $k \in \mathbb{Z}$
(`main.tex:375–382`, Equation 36):
$$f(\mathbf{x}, \mathbf{s}'_i, \mathbf{s}'_j) =
  \frac{\mu}{(R^2 - \mathbf{c}'^T\mathbf{c}')^{3/2}}
  \left[2\pi k + g(\mathbf{x}, \mathbf{s}'_j) - g(\mathbf{x}, \mathbf{s}'_i)\right].$$ -/
noncomputable def timeOfFlightGeneral (gFn : Vec3 → Vec3 → ℝ) (μ : ℝ)
    (x s'ᵢ s'ⱼ : Vec3) (k : ℤ) : ℝ :=
  let R := x 0
  let c' := paramCenterPrime x
  (μ / (R ^ 2 - ⟪c', c'⟫_ℝ) ^ ((3 : ℝ) / 2)) * (2 * Real.pi * (k : ℝ) + gFn x s'ⱼ - gFn x s'ᵢ)

/-- Unfolding lemma for `timeOfFlightGeneral`. -/
theorem timeOfFlightGeneral_def (gFn : Vec3 → Vec3 → ℝ) (μ : ℝ)
    (x s'ᵢ s'ⱼ : Vec3) (k : ℤ) :
    timeOfFlightGeneral gFn μ x s'ᵢ s'ⱼ k =
      (μ / (x 0 ^ 2 - ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ) ^ ((3 : ℝ) / 2)) *
        (2 * Real.pi * (k : ℝ) + gFn x s'ⱼ - gFn x s'ᵢ) := by
  rfl

/-- Predicted time-of-flight function $f(\mathbf{x}, \mathbf{s}'_i, \mathbf{s}'_j)$ using the
classical Kepler mean anomaly predictor `predictedMeanAnomaly` (`main.tex:375–382`, Equation 36). -/
noncomputable def predictedTimeOfFlight (eMin μ : ℝ) (w x s'ᵢ s'ⱼ : Vec3) (k : ℤ) : ℝ :=
  timeOfFlightGeneral (predictedMeanAnomaly eMin w) μ x s'ᵢ s'ⱼ k

/-- Predicted time-of-flight function using the printed mean anomaly predictor
`printedPredictedMeanAnomaly` (`main.tex:368–381`, Equations 35–36). -/
noncomputable def printedPredictedTimeOfFlight (eMin μ : ℝ) (w x s'ᵢ s'ⱼ : Vec3) (k : ℤ) : ℝ :=
  timeOfFlightGeneral (printedPredictedMeanAnomaly eMin w) μ x s'ᵢ s'ⱼ k

/-- **Equation (36) Chain of Equalities** (`main.tex:375–381`): substituting the hodograph mean
motion $n = (R^2 - \mathbf{c}'^T\mathbf{c}')^{3/2} / \mu$ (Equation 14) into
$\frac{1}{n}(2\pi k + M_j - M_i)$ yields Equation (36):
$$\frac{1}{n}\left(2\pi k + g(\mathbf{x}, \mathbf{s}'_j) - g(\mathbf{x}, \mathbf{s}'_i)\right) =
  \frac{\mu}{(R^2 - \mathbf{c}'^T\mathbf{c}')^{3/2}}
  \left[2\pi k + g(\mathbf{x}, \mathbf{s}'_j) - g(\mathbf{x}, \mathbf{s}'_i)\right].$$ -/
theorem timeOfFlight_eq_div_meanMotion (gFn : Vec3 → Vec3 → ℝ) (μ : ℝ)
    (x s'ᵢ s'ⱼ : Vec3) (k : ℤ) :
    (1 / meanMotionFromHodograph μ (x 0) (paramCenterPrime x)) *
        (2 * Real.pi * (k : ℝ) + gFn x s'ⱼ - gFn x s'ᵢ) =
      timeOfFlightGeneral gFn μ x s'ᵢ s'ⱼ k := by
  rw [meanMotionFromHodograph_def, timeOfFlightGeneral_def, one_div_div]

/-- Single-period periapsis-passage integer selection $k \in \{0, 1\}$ (`main.tex:383–384`:
*"In such a situation, set $k = 0$ and compute $f(\mathbf{x}, \mathbf{s}'_i, \mathbf{s}'_j)$. If
$f < 0$, set $k = 1$ and recompute $f$."*). -/
noncomputable def singlePeriodWrapCount (gFn : Vec3 → Vec3 → ℝ) (μ : ℝ)
    (x s'ᵢ s'ⱼ : Vec3) : ℤ :=
  if 0 ≤ timeOfFlightGeneral gFn μ x s'ᵢ s'ⱼ 0 then 0 else 1

/-- Single-period predicted time-of-flight $f(\mathbf{x}, \mathbf{s}'_i, \mathbf{s}'_j)$ evaluated
at $k = \text{singlePeriodWrapCount } g\ \mu\ \mathbf{x}\ \mathbf{s}'_i\ \mathbf{s}'_j \in \{0, 1\}$
(`main.tex:375–384`, Equation 36). -/
noncomputable def singlePeriodTimeOfFlight (gFn : Vec3 → Vec3 → ℝ) (μ : ℝ)
    (x s'ᵢ s'ⱼ : Vec3) : ℝ :=
  timeOfFlightGeneral gFn μ x s'ᵢ s'ⱼ (singlePeriodWrapCount gFn μ x s'ᵢ s'ⱼ)

/-- For an elliptic parameter estimate ($\mu > 0$ and $\|\mathbf{c}'\|^2 < R^2$) and any pair of
headings satisfying $-2\pi < g(\mathbf{x}, \mathbf{s}'_j) - g(\mathbf{x}, \mathbf{s}'_i)$ and
$g(\mathbf{x}, \mathbf{s}'_j) \neq g(\mathbf{x}, \mathbf{s}'_i)$, the single-period time-of-flight
with $k \in \{0, 1\}$ is strictly positive (`main.tex:383–384`:
*"This check works since $\Delta t_{ij} > 0$ by construction"*). -/
theorem singlePeriodTimeOfFlight_pos (gFn : Vec3 → Vec3 → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {x : Vec3} (hRc : ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ < x 0 ^ 2)
    {s'ᵢ s'ⱼ : Vec3} (hgt : -2 * Real.pi < gFn x s'ⱼ - gFn x s'ᵢ)
    (hne : gFn x s'ᵢ ≠ gFn x s'ⱼ) :
    0 < singlePeriodTimeOfFlight gFn μ x s'ᵢ s'ⱼ := by
  have hfac : 0 < μ / (x 0 ^ 2 - ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ) ^ ((3 : ℝ) / 2) :=
    div_pos hμ (Real.rpow_pos_of_pos (sub_pos.mpr hRc) _)
  rw [singlePeriodTimeOfFlight, singlePeriodWrapCount]
  split_ifs with h0
  · rw [timeOfFlightGeneral_def] at h0 ⊢
    simp only [Int.cast_zero, mul_zero, zero_add] at h0 ⊢
    have hdiff_nonneg : 0 ≤ gFn x s'ⱼ - gFn x s'ᵢ :=
      nonneg_of_mul_nonneg_right h0 hfac
    have hdiff_pos : 0 < gFn x s'ⱼ - gFn x s'ᵢ :=
      lt_of_le_of_ne hdiff_nonneg (sub_ne_zero.mpr hne.symm).symm
    exact mul_pos hfac hdiff_pos
  · rw [timeOfFlightGeneral_def]
    simp only [Int.cast_one, mul_one]
    exact mul_pos hfac (by linarith)

/-- **Single-Period Time-of-Flight Exact Recovery** (`main.tex:375–384`, Equation 36): if two
observations at times $t_i < t_j$ occur within a single orbital period ($0 < t_j - t_i < 2\pi / n$)
and satisfy $n(t_j - t_i) = 2\pi k + M_j - M_i$ with principal mean anomalies $M_i = g(\mathbf{x},
\mathbf{s}'_i) \in (-\pi, \pi]$ and $M_j = g(\mathbf{x}, \mathbf{s}'_j) \in (-\pi, \pi]$ and integer
periapsis passage count $k \in \mathbb{Z}$, then the $k \in \{0, 1\}$ rule selects the exact
periapsis wrap count $k$ and recovers $\Delta t_{ij} = t_j - t_i$. -/
theorem singlePeriodTimeOfFlight_eq_exact (gFn : Vec3 → Vec3 → ℝ) {μ tᵢ tⱼ : ℝ} (hμ : 0 < μ)
    {x s'ᵢ s'ⱼ : Vec3} (hRc : ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ < x 0 ^ 2)
    (hMᵢ : gFn x s'ᵢ ∈ Ioc (-Real.pi) Real.pi)
    (hMⱼ : gFn x s'ⱼ ∈ Ioc (-Real.pi) Real.pi)
    {k : ℤ} (ht₀ : tᵢ < tⱼ)
    (htP : tⱼ - tᵢ < 2 * Real.pi / meanMotionFromHodograph μ (x 0) (paramCenterPrime x))
    (hkepler : meanMotionFromHodograph μ (x 0) (paramCenterPrime x) * (tⱼ - tᵢ) =
      2 * Real.pi * (k : ℝ) + gFn x s'ⱼ - gFn x s'ᵢ) :
    singlePeriodWrapCount gFn μ x s'ᵢ s'ⱼ = k ∧
      singlePeriodTimeOfFlight gFn μ x s'ᵢ s'ⱼ = tⱼ - tᵢ := by
  set n := meanMotionFromHodograph μ (x 0) (paramCenterPrime x)
  have hn_pos : 0 < n := meanMotionFromHodograph_pos hμ hRc
  have hfac_pos :
      0 < μ / (x 0 ^ 2 - ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ) ^ ((3 : ℝ) / 2) :=
    div_pos hμ (Real.rpow_pos_of_pos (sub_pos.mpr hRc) _)
  have hnt_pos : 0 < n * (tⱼ - tᵢ) := mul_pos hn_pos (sub_pos.mpr ht₀)
  have hnt_lt : n * (tⱼ - tᵢ) < 2 * Real.pi := by
    rwa [lt_div_iff₀' hn_pos] at htP
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by
    have h1 : 0 < 2 * Real.pi * (k : ℝ) + (gFn x s'ⱼ - gFn x s'ᵢ) := by linarith
    have h2 : gFn x s'ⱼ - gFn x s'ᵢ < 2 * Real.pi := by linarith [hMᵢ.1, hMⱼ.2]
    nlinarith
  have hk_lt : (k : ℝ) < 2 := by
    have h1 : 2 * Real.pi * (k : ℝ) + (gFn x s'ⱼ - gFn x s'ᵢ) < 2 * Real.pi := by linarith
    have h2 : -2 * Real.pi < gFn x s'ⱼ - gFn x s'ᵢ := by linarith [hMᵢ.2, hMⱼ.1]
    nlinarith
  have hk01 : k = 0 ∨ k = 1 := by
    have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt' : k < (2 : ℤ) := by exact_mod_cast hk_lt
    omega
  have hk_eq : singlePeriodWrapCount gFn μ x s'ᵢ s'ⱼ = k := by
    rw [singlePeriodWrapCount, timeOfFlightGeneral_def]
    simp only [Int.cast_zero, mul_zero, zero_add]
    split_ifs with h0
    · have hdiff : 0 ≤ gFn x s'ⱼ - gFn x s'ᵢ := nonneg_of_mul_nonneg_right h0 hfac_pos
      rcases hk01 with rfl | rfl
      · rfl
      · exfalso
        push_cast at hkepler
        linarith
    · have hdiff : gFn x s'ⱼ - gFn x s'ᵢ < 0 := by
        by_contra hge
        exact h0 (mul_nonneg (le_of_lt hfac_pos) (not_lt.mp hge))
      rcases hk01 with rfl | rfl
      · exfalso
        push_cast at hkepler
        linarith
      · rfl
  refine ⟨hk_eq, ?_⟩
  rw [singlePeriodTimeOfFlight, hk_eq, ← timeOfFlight_eq_div_meanMotion, ← hkepler,
    one_div, inv_mul_cancel_left₀ (ne_of_gt hn_pos)]

/-! ### Taylor Linearization, 6-Pair Jacobian System, and Parameter Recovery (Equations 37–42b) -/

/-- First-order Taylor approximation of a pair time-of-flight function $f_{ij}$ about iterate
$\mathbf{x}^{(m)}$ (`main.tex:386–393`, Equations 37–38):
$$\Delta t_{ij}^{(m)} + \frac{\partial f_{ij}}{\partial\mathbf{x}}(\mathbf{x}^{(m)})\,
  \delta\mathbf{x}^{(m)}.$$ -/
noncomputable def tofLinearApprox (fᵢⱼ : Vec3 → ℝ) (xₘ δx : Vec3) : ℝ :=
  fᵢⱼ xₘ + fderiv ℝ fᵢⱼ xₘ δx

/-- First-order Fréchet remainder corollary for any function differentiable at $\mathbf{x}^{(m)}$
(see `tofTaylorRemainder_isBigO` and `predictedTimeOfFlight_taylorRemainder_isBigO` for the
$\mathcal{O}(\|\delta\mathbf{x}\|^2)$ remainder of Equation 37 on $C^2$ functions and on the
concrete `predictedTimeOfFlight` map). -/
theorem tofTaylorRemainder_isLittleO {fᵢⱼ : Vec3 → ℝ} {xₘ : Vec3}
    (hf : DifferentiableAt ℝ fᵢⱼ xₘ) :
    (fun δx : Vec3 ↦ fᵢⱼ (xₘ + δx) - tofLinearApprox fᵢⱼ xₘ δx) =o[nhds 0]
      (fun δx : Vec3 ↦ δx) := by
  have h1 := hf.hasFDerivAt.isLittleO
  have hcont : Continuous (fun δx : Vec3 ↦ xₘ + δx) := by fun_prop
  have htend : Filter.Tendsto (fun δx : Vec3 ↦ xₘ + δx) (nhds 0) (nhds xₘ) := by
    simpa using hcont.tendsto 0
  have h2 := h1.comp_tendsto htend
  convert h2 using 1
  · ext δx
    simp [tofLinearApprox, sub_add_eq_sub_sub]
  · ext δx
    simp

/-- Helper: `Real.arctan2` is $C^\infty$ at every $(y, x)$ off the non-positive real axis
$\{(y, x) \mid y = 0 \wedge x \le 0\}$ (i.e., whenever $x > 0$ or $y \neq 0$). -/
private lemma contDiffAt_arctan2 {y x : ℝ} {n : WithTop ℕ∞} (h : 0 < x ∨ y ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ Real.arctan2 p.1 p.2) (y, x) := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) + (p.1 : ℂ) * Complex.I
  have hφ_cont : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hr2_pos : 0 < x ^ 2 + y ^ 2 := by
    rcases h with hx | hy
    · positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_iff.mpr hy)
  have hsqrt_cd : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 ^ 2 + p.1 ^ 2)) (y, x) := by
    refine (contDiffAt_sqrt hr2_pos.ne').comp (y, x) ?_
    exact ((contDiffAt_snd.pow 2).add (contDiffAt_fst.pow 2))
  have hnorm_eq : ∀ p : ℝ × ℝ, ‖φ p‖ = Real.sqrt (p.2 ^ 2 + p.1 ^ 2) := fun p ↦ by
    rw [Complex.norm_def, Complex.normSq_add_mul_I]
  have hsqrt_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hr2_pos
  rcases h with hx | hy
  · have harg_ev := Complex.arg_eq_nhds_of_re_pos (x := φ (y, x)) (by simpa [φ] using hx)
    have hev : (fun p : ℝ × ℝ ↦ Real.arctan2 p.1 p.2) =ᶠ[nhds (y, x)]
        fun p : ℝ × ℝ ↦ Real.arcsin (p.1 / Real.sqrt (p.2 ^ 2 + p.1 ^ 2)) := by
      filter_upwards [hφ_cont.continuousAt.tendsto.eventually harg_ev] with p hp
      rw [Real.arctan2_def]
      simpa [φ, hnorm_eq] using hp
    have hrat_sq : (y / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 < 1 := by
      rw [div_pow, Real.sq_sqrt hr2_pos.le, div_lt_one hr2_pos]
      linarith [sq_pos_iff.mpr hx.ne']
    have hrat_ne1 : y / Real.sqrt (x ^ 2 + y ^ 2) ≠ 1 := by
      intro heq
      rw [heq, one_pow] at hrat_sq
      exact lt_irrefl 1 hrat_sq
    have hrat_ne_neg1 : y / Real.sqrt (x ^ 2 + y ^ 2) ≠ -1 := by
      intro heq
      rw [heq, neg_one_sq] at hrat_sq
      exact lt_irrefl 1 hrat_sq
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact ContDiffAt.comp (g := Real.arcsin) (y, x)
      (Real.contDiffAt_arcsin hrat_ne_neg1 hrat_ne1) (contDiffAt_fst.div hsqrt_cd hsqrt_ne)
  · have hrat_sq : (x / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 < 1 := by
      rw [div_pow, Real.sq_sqrt hr2_pos.le, div_lt_one hr2_pos]
      linarith [sq_pos_iff.mpr hy]
    have hrat_ne1 : x / Real.sqrt (x ^ 2 + y ^ 2) ≠ 1 := by
      intro heq
      rw [heq, one_pow] at hrat_sq
      exact lt_irrefl 1 hrat_sq
    have hrat_ne_neg1 : x / Real.sqrt (x ^ 2 + y ^ 2) ≠ -1 := by
      intro heq
      rw [heq, neg_one_sq] at hrat_sq
      exact lt_irrefl 1 hrat_sq
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · have harg_ev := Complex.arg_eq_nhds_of_im_neg (z := φ (y, x)) (by simpa [φ] using hy_neg)
      have hev : (fun p : ℝ × ℝ ↦ Real.arctan2 p.1 p.2) =ᶠ[nhds (y, x)]
          fun p : ℝ × ℝ ↦ -Real.arccos (p.2 / Real.sqrt (p.2 ^ 2 + p.1 ^ 2)) := by
        filter_upwards [hφ_cont.continuousAt.tendsto.eventually harg_ev] with p hp
        rw [Real.arctan2_def]
        simpa [φ, hnorm_eq] using hp
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact (ContDiffAt.comp (g := Real.arccos) (y, x)
        (Real.contDiffAt_arccos hrat_ne_neg1 hrat_ne1)
        (contDiffAt_snd.div hsqrt_cd hsqrt_ne)).neg
    · have harg_ev := Complex.arg_eq_nhds_of_im_pos (z := φ (y, x)) (by simpa [φ] using hy_pos)
      have hev : (fun p : ℝ × ℝ ↦ Real.arctan2 p.1 p.2) =ᶠ[nhds (y, x)]
          fun p : ℝ × ℝ ↦ Real.arccos (p.2 / Real.sqrt (p.2 ^ 2 + p.1 ^ 2)) := by
        filter_upwards [hφ_cont.continuousAt.tendsto.eventually harg_ev] with p hp
        rw [Real.arctan2_def]
        simpa [φ, hnorm_eq] using hp
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact ContDiffAt.comp (g := Real.arccos) (y, x)
        (Real.contDiffAt_arccos hrat_ne_neg1 hrat_ne1) (contDiffAt_snd.div hsqrt_cd hsqrt_ne)

/-- General $C^2$ first-order Taylor remainder bound: if $f$ is $C^2$ at $\mathbf{x}_m$, then
$f(\mathbf{x}_m + \delta\mathbf{x}) - (f(\mathbf{x}_m) + Df(\mathbf{x}_m)\,\delta\mathbf{x}) =
\mathcal{O}(\|\delta\mathbf{x}\|^2)$ as $\delta\mathbf{x} \to 0$. -/
private lemma contDiffAt_two_taylor_isBigO {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {xₘ : E}
    (hf : ContDiffAt ℝ 2 f xₘ) :
    (fun δx : E ↦ f (xₘ + δx) - (f xₘ + fderiv ℝ f xₘ δx)) =O[nhds 0]
      fun δx : E ↦ ‖δx‖ ^ 2 := by
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) xₘ := hf.fderiv_right (m := 1) (by norm_num)
  rcases hf'.exists_lipschitzOnWith with ⟨K, t, ht_mem, hK⟩
  have hcd_ev : ∀ᶠ y in nhds xₘ, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hball_mem : t ∩ {y | ContDiffAt ℝ 2 f y} ∈ nhds xₘ := Filter.inter_mem ht_mem hcd_ev
  rcases Metric.nhds_basis_ball.mem_iff.mp hball_mem with ⟨r, hr_pos, hr_sub⟩
  refine Asymptotics.IsBigO.of_bound (K : ℝ) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr_pos] with δx hδx
  have hδx_norm : ‖δx‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hδx
  have hx_ball : xₘ ∈ Metric.ball xₘ r := Metric.mem_ball_self hr_pos
  have hxd_ball : xₘ + δx ∈ Metric.ball xₘ r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hδx_norm
  have hseg_sub : segment ℝ xₘ (xₘ + δx) ⊆ Metric.ball xₘ r :=
    (convex_ball xₘ r).segment_subset hx_ball hxd_ball
  have hdiff : ∀ y ∈ segment ℝ xₘ (xₘ + δx), DifferentiableAt ℝ f y := fun y hy ↦ by
    have hy_cd : ContDiffAt ℝ 2 f y := (hr_sub (hseg_sub hy)).2
    exact hy_cd.differentiableAt (by simp)
  have hbound : ∀ y ∈ segment ℝ xₘ (xₘ + δx), ‖fderiv ℝ f y - fderiv ℝ f xₘ‖ ≤ K * ‖δx‖ := by
    intro y hy
    have hyt : y ∈ t := (hr_sub (hseg_sub hy)).1
    have hxt : xₘ ∈ t := (hr_sub hx_ball).1
    have hlip := hK.norm_sub_le hyt hxt
    have hy_dist : ‖y - xₘ‖ ≤ ‖δx‖ := by
      rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
      have hsub : a • xₘ + b • (xₘ + δx) - xₘ = b • δx := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      have hb1 : b ≤ 1 := by linarith
      exact mul_le_of_le_one_left (norm_nonneg δx) hb1
    exact hlip.trans (mul_le_mul_of_nonneg_left hy_dist K.coe_nonneg)
  have hmvt := (convex_segment xₘ (xₘ + δx)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y hy ↦ (hdiff y hy).hasFDerivAt.hasFDerivWithinAt) hbound
    (left_mem_segment ℝ xₘ (xₘ + δx)) (right_mem_segment ℝ xₘ (xₘ + δx))
  have hmvt' : ‖f (xₘ + δx) - (f xₘ + fderiv ℝ f xₘ δx)‖ ≤ (K : ℝ) * ‖δx‖ * ‖δx‖ := by
    simpa [sub_add_eq_sub_sub, add_sub_cancel_left] using hmvt
  calc
    ‖f (xₘ + δx) - (f xₘ + fderiv ℝ f xₘ δx)‖ ≤ (K : ℝ) * ‖δx‖ * ‖δx‖ := hmvt'
    _ = (K : ℝ) * ‖‖δx‖ ^ 2‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖δx‖)]
      ring

/-- **Equations (37)–(38) for $C^2$ Time-of-Flight Functions** (`main.tex:386–393`): if $f_{ij}$ is
$C^2$ at $\mathbf{x}^{(m)}$, then the first-order Taylor remainder
$f_{ij}(\mathbf{x}^{(m)} + \delta\mathbf{x}) - (f_{ij}(\mathbf{x}^{(m)}) +
Df_{ij}(\mathbf{x}^{(m)})\,\delta\mathbf{x})$ is $\mathcal{O}(\|\delta\mathbf{x}\|^2)$ as
$\delta\mathbf{x} \to 0$. -/
theorem tofTaylorRemainder_isBigO {fᵢⱼ : Vec3 → ℝ} {xₘ : Vec3}
    (hf : ContDiffAt ℝ 2 fᵢⱼ xₘ) :
    (fun δx : Vec3 ↦ fᵢⱼ (xₘ + δx) - tofLinearApprox fᵢⱼ xₘ δx) =O[nhds 0]
      (fun δx : Vec3 ↦ ‖δx‖ ^ 2) := by
  simpa [tofLinearApprox] using contDiffAt_two_taylor_isBigO hf

private lemma contDiff_coord {n : WithTop ℕ∞} (i : Fin 3) :
    ContDiff ℝ n (fun x : Vec3 ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_paramCenterPrime {n : WithTop ℕ∞} :
    ContDiff ℝ n paramCenterPrime := by
  have hL : ContDiff ℝ n (fun x : Vec3 ↦ x 1 • (!₂[1, 0, 0] : Vec3) +
      x 2 • (!₂[0, 1, 0] : Vec3)) :=
    ((contDiff_coord 1).smul contDiff_const).add ((contDiff_coord 2).smul contDiff_const)
  have heq : (fun x : Vec3 ↦ x 1 • (!₂[1, 0, 0] : Vec3) +
      x 2 • (!₂[0, 1, 0] : Vec3)) = paramCenterPrime := by
    ext x i
    fin_cases i <;> simp [paramCenterPrime]
  rwa [← heq]

private lemma contDiffAt_regularizedRefDir {eMin : ℝ} {xₘ : Vec3} (hx₀ : 0 < xₘ 0)
    (he_ne : ‖paramCenterPrime xₘ‖ / xₘ 0 ≠ eMin) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun x ↦ regularizedRefDir eMin (x 0) (paramCenterPrime x)) xₘ := by
  have hcont_c' : Continuous paramCenterPrime := contDiff_paramCenterPrime (n := 0) |>.continuous
  have hcont_0 : Continuous (fun x : Vec3 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hcont_ratio : ContinuousAt (fun x : Vec3 ↦ ‖paramCenterPrime x‖ / x 0) xₘ :=
    (continuous_norm.comp hcont_c').continuousAt.div hcont_0.continuousAt hx₀.ne'
  rcases lt_or_gt_of_ne he_ne with hlt | hgt
  · have hev : (fun x ↦ regularizedRefDir eMin (x 0) (paramCenterPrime x)) =ᶠ[nhds xₘ]
        fun _ ↦ defaultRefDir := by
      filter_upwards [hcont_ratio.eventually (Iio_mem_nhds hlt)] with x hx
      exact regularizedRefDir_of_le (le_of_lt hx)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : (fun x ↦ regularizedRefDir eMin (x 0) (paramCenterPrime x)) =ᶠ[nhds xₘ]
        paramCenterPrime := by
      filter_upwards [hcont_ratio.eventually (Ioi_mem_nhds hgt)] with x hx
      exact regularizedRefDir_of_gt hx
    exact contDiff_paramCenterPrime.contDiffAt.congr_of_eventuallyEq hev

/-- **$C^\infty$ Smoothness of Numeric Eccentric Anomaly** (`main.tex:352–362, 386–389`,
Equations 33–34 and 37): on the regular elliptic domain ($x_1 = R > 0$,
$\|\mathbf{c}'\|^2 < R^2$, $\mathbf{c}' \neq 0$, $\|\mathbf{c}'\| / R \neq e_{\min}$) and away
from the $\mathrm{atan2}$ branch cut ($\mathbf{d}'^T\mathbf{s}' > 0$ or
$\hat{\mathbf{w}}^T(\mathbf{d}' \times \mathbf{s}') \neq 0$), `eccAnomalyNumeric` is $C^\infty$
(in particular $C^2$) in $\mathbf{x}$ at $\mathbf{x}_m$. -/
theorem contDiffAt_eccAnomalyNumeric {eMin : ℝ} {w xₘ s' : Vec3} {n : WithTop ℕ∞}
    (hx₀ : 0 < xₘ 0)
    (hRc : ⟪paramCenterPrime xₘ, paramCenterPrime xₘ⟫_ℝ < xₘ 0 ^ 2)
    (he_ne : ‖paramCenterPrime xₘ‖ / xₘ 0 ≠ eMin)
    (hs : 0 < ⟪regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ), s'⟫_ℝ ∨
      ⟪w, cross3 (regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ)) s'⟫_ℝ ≠ 0) :
    ContDiffAt ℝ n (fun x ↦ eccAnomalyNumeric eMin w x s') xₘ := by
  have hR_cd : ContDiffAt ℝ n (fun x : Vec3 ↦ x 0) xₘ := (contDiff_coord 0).contDiffAt
  have hc'_cd : ContDiffAt ℝ n paramCenterPrime xₘ := contDiff_paramCenterPrime.contDiffAt
  have hd'_cd : ContDiffAt ℝ n (fun x ↦ regularizedRefDir eMin (x 0) (paramCenterPrime x)) xₘ :=
    contDiffAt_regularizedRefDir hx₀ he_ne
  have hdiff_pos : 0 < xₘ 0 ^ 2 - ⟪paramCenterPrime xₘ, paramCenterPrime xₘ⟫_ℝ := sub_pos.mpr hRc
  have hdiff_cd :
      ContDiffAt ℝ n (fun x : Vec3 ↦ x 0 ^ 2 - ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ) xₘ :=
    (hR_cd.pow 2).sub (hc'_cd.inner ℝ hc'_cd)
  have hsqrt_cd : ContDiffAt ℝ n
      (fun x : Vec3 ↦ Real.sqrt (x 0 ^ 2 - ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ)) xₘ :=
    (contDiffAt_sqrt hdiff_pos.ne').comp xₘ hdiff_cd
  have hcross_cd : ContDiffAt ℝ n
      (fun x : Vec3 ↦ ⟪w, cross3 (regularizedRefDir eMin (x 0) (paramCenterPrime x)) s'⟫_ℝ) xₘ := by
    let g : Vec3 → ℝ := fun d ↦
      w 0 * (d 1 * s' 2 - d 2 * s' 1) +
        w 1 * (d 2 * s' 0 - d 0 * s' 2) +
        w 2 * (d 0 * s' 1 - d 1 * s' 0)
    have hg_cd : ContDiff ℝ n g := by
      have h0 : ContDiff ℝ n (fun d : Vec3 ↦ d 0) := contDiff_coord 0
      have h1 : ContDiff ℝ n (fun d : Vec3 ↦ d 1) := contDiff_coord 1
      have h2 : ContDiff ℝ n (fun d : Vec3 ↦ d 2) := contDiff_coord 2
      exact ((contDiff_const.mul ((h1.mul contDiff_const).sub (h2.mul contDiff_const))).add
        (contDiff_const.mul ((h2.mul contDiff_const).sub (h0.mul contDiff_const)))).add
        (contDiff_const.mul ((h0.mul contDiff_const).sub (h1.mul contDiff_const)))
    have heq : (fun x : Vec3 ↦
        ⟪w, cross3 (regularizedRefDir eMin (x 0) (paramCenterPrime x)) s'⟫_ℝ) =
        fun x ↦ g (regularizedRefDir eMin (x 0) (paramCenterPrime x)) := by
      ext x
      simp only [g, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        star_trivial, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
      ring
    rw [heq]
    exact hg_cd.contDiffAt.comp xₘ hd'_cd
  have hy_cd : ContDiffAt ℝ n (fun x : Vec3 ↦
      Real.sqrt (x 0 ^ 2 - ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ) *
        ⟪w, cross3 (regularizedRefDir eMin (x 0) (paramCenterPrime x)) s'⟫_ℝ) xₘ :=
    hsqrt_cd.mul hcross_cd
  have hx_cd : ContDiffAt ℝ n (fun x : Vec3 ↦
      x 0 * ⟪regularizedRefDir eMin (x 0) (paramCenterPrime x), s'⟫_ℝ) xₘ :=
    hR_cd.mul (hd'_cd.inner ℝ contDiffAt_const)
  have harg : 0 < xₘ 0 * ⟪regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ), s'⟫_ℝ ∨
      Real.sqrt (xₘ 0 ^ 2 - ⟪paramCenterPrime xₘ, paramCenterPrime xₘ⟫_ℝ) *
        ⟪w, cross3 (regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ)) s'⟫_ℝ ≠ 0 := by
    rcases hs with hpos | hne
    · exact Or.inl (mul_pos hx₀ hpos)
    · exact Or.inr (mul_ne_zero (Real.sqrt_ne_zero'.mpr hdiff_pos) hne)
  exact (contDiffAt_arctan2 harg).comp xₘ (hy_cd.prodMk hx_cd)

/-- **$C^\infty$ Smoothness of Predicted Mean Anomaly $g(\mathbf{x}, \mathbf{s}'_i)$**
(`main.tex:365–373, 386–389`, Equations 35 and 37): on the regular elliptic domain ($R > 0$,
$\|\mathbf{c}'\|^2 < R^2$, $\mathbf{c}' \neq 0$, $\|\mathbf{c}'\| / R \neq e_{\min}$) and away
from the $\mathrm{atan2}$ branch cut for $\mathbf{s}'_i$, `predictedMeanAnomaly` is $C^\infty$
(in particular $C^2$) in $\mathbf{x}$ at $\mathbf{x}_m$. -/
theorem contDiffAt_predictedMeanAnomaly {eMin : ℝ} {w xₘ s' : Vec3} {n : WithTop ℕ∞}
    (hx₀ : 0 < xₘ 0)
    (hRc : ⟪paramCenterPrime xₘ, paramCenterPrime xₘ⟫_ℝ < xₘ 0 ^ 2)
    (hc_ne : paramCenterPrime xₘ ≠ 0)
    (he_ne : ‖paramCenterPrime xₘ‖ / xₘ 0 ≠ eMin)
    (hs : 0 < ⟪regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ), s'⟫_ℝ ∨
      ⟪w, cross3 (regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ)) s'⟫_ℝ ≠ 0) :
    ContDiffAt ℝ n (fun x ↦ predictedMeanAnomaly eMin w x s') xₘ := by
  have hE_cd : ContDiffAt ℝ n (fun x ↦ eccAnomalyNumeric eMin w x s') xₘ :=
    contDiffAt_eccAnomalyNumeric hx₀ hRc he_ne hs
  have hR_cd : ContDiffAt ℝ n (fun x : Vec3 ↦ x 0) xₘ := (contDiff_coord 0).contDiffAt
  have hnorm_cd : ContDiffAt ℝ n (fun x : Vec3 ↦ ‖paramCenterPrime x‖) xₘ :=
    (contDiffAt_norm ℝ hc_ne).comp xₘ contDiff_paramCenterPrime.contDiffAt
  have hecc_cd : ContDiffAt ℝ n (fun x : Vec3 ↦ ‖paramCenterPrime x‖ / x 0) xₘ :=
    hnorm_cd.div hR_cd hx₀.ne'
  have hsin_cd : ContDiffAt ℝ n (fun x : Vec3 ↦ Real.sin (eccAnomalyNumeric eMin w x s')) xₘ :=
    Real.contDiff_sin.contDiffAt.comp xₘ hE_cd
  simpa [predictedMeanAnomaly_def] using hE_cd.sub (hecc_cd.mul hsin_cd)

/-- **$C^\infty$ Smoothness of Predicted Time-of-Flight $f(\mathbf{x}, \mathbf{s}'_i,
\mathbf{s}'_j)$** (`main.tex:375–389`, Equations 36–37): on the regular elliptic domain ($R > 0$,
$\|\mathbf{c}'\|^2 < R^2$, $\mathbf{c}' \neq 0$, $\|\mathbf{c}'\| / R \neq e_{\min}$) and away
from the $\mathrm{atan2}$ branch cuts for $\mathbf{s}'_i$ and $\mathbf{s}'_j$, the concrete map
$\mathbf{x} \mapsto \text{predictedTimeOfFlight}\ e_{\min}\ \mu\ \hat{\mathbf{w}}\ \mathbf{x}\
\mathbf{s}'_i\ \mathbf{s}'_j\ k$ is $C^\infty$ (in particular $C^2$) at $\mathbf{x}_m$. -/
theorem contDiffAt_predictedTimeOfFlight {eMin μ : ℝ} {w xₘ s'ᵢ s'ⱼ : Vec3} {k : ℤ}
    {n : WithTop ℕ∞} (hx₀ : 0 < xₘ 0)
    (hRc : ⟪paramCenterPrime xₘ, paramCenterPrime xₘ⟫_ℝ < xₘ 0 ^ 2)
    (hc_ne : paramCenterPrime xₘ ≠ 0)
    (he_ne : ‖paramCenterPrime xₘ‖ / xₘ 0 ≠ eMin)
    (hsᵢ : 0 < ⟪regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ), s'ᵢ⟫_ℝ ∨
      ⟪w, cross3 (regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ)) s'ᵢ⟫_ℝ ≠ 0)
    (hsⱼ : 0 < ⟪regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ), s'ⱼ⟫_ℝ ∨
      ⟪w, cross3 (regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ)) s'ⱼ⟫_ℝ ≠ 0) :
    ContDiffAt ℝ n (fun x ↦ predictedTimeOfFlight eMin μ w x s'ᵢ s'ⱼ k) xₘ := by
  have hR_cd : ContDiffAt ℝ n (fun x : Vec3 ↦ x 0) xₘ := (contDiff_coord 0).contDiffAt
  have hc'_cd : ContDiffAt ℝ n paramCenterPrime xₘ := contDiff_paramCenterPrime.contDiffAt
  have hdiff_pos : 0 < xₘ 0 ^ 2 - ⟪paramCenterPrime xₘ, paramCenterPrime xₘ⟫_ℝ := sub_pos.mpr hRc
  have hdiff_cd :
      ContDiffAt ℝ n (fun x : Vec3 ↦ x 0 ^ 2 - ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ) xₘ :=
    (hR_cd.pow 2).sub (hc'_cd.inner ℝ hc'_cd)
  have hrpow_cd : ContDiffAt ℝ n
      (fun x : Vec3 ↦ (x 0 ^ 2 - ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ) ^ ((3 : ℝ) / 2)) xₘ :=
    hdiff_cd.rpow_const_of_ne hdiff_pos.ne'
  have hrpow_ne :
      (xₘ 0 ^ 2 - ⟪paramCenterPrime xₘ, paramCenterPrime xₘ⟫_ℝ) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hdiff_pos _).ne'
  have hpref_cd : ContDiffAt ℝ n (fun x : Vec3 ↦
      μ / (x 0 ^ 2 - ⟪paramCenterPrime x, paramCenterPrime x⟫_ℝ) ^ ((3 : ℝ) / 2)) xₘ :=
    contDiffAt_const.div hrpow_cd hrpow_ne
  have hMᵢ_cd := contDiffAt_predictedMeanAnomaly (n := n) hx₀ hRc hc_ne he_ne hsᵢ
  have hMⱼ_cd := contDiffAt_predictedMeanAnomaly (n := n) hx₀ hRc hc_ne he_ne hsⱼ
  simpa [predictedTimeOfFlight, timeOfFlightGeneral_def] using
    hpref_cd.mul ((contDiffAt_const.add hMⱼ_cd).sub hMᵢ_cd)

/-- **Equation (37) Concrete Taylor Remainder $\mathcal{O}(\|\delta\mathbf{x}\|^2)$**
(`main.tex:386–389`): on the regular elliptic domain away from the $\mathrm{atan2}$ branch cuts, the
first-order Taylor remainder of the concrete predicted time-of-flight map
$f_{ij}(\mathbf{x}) = \text{predictedTimeOfFlight}\ e_{\min}\ \mu\ \hat{\mathbf{w}}\ \mathbf{x}\
\mathbf{s}'_i\ \mathbf{s}'_j\ k$ about $\mathbf{x}^{(m)}$ satisfies
$$f_{ij}(\mathbf{x}^{(m)} + \delta\mathbf{x}) - \left(f_{ij}(\mathbf{x}^{(m)}) +
  \frac{\partial f_{ij}}{\partial\mathbf{x}}(\mathbf{x}^{(m)})\,\delta\mathbf{x}\right)
  = \mathcal{O}(\|\delta\mathbf{x}\|^2) \quad (\delta\mathbf{x} \to 0).$$ -/
theorem predictedTimeOfFlight_taylorRemainder_isBigO {eMin μ : ℝ} {w xₘ s'ᵢ s'ⱼ : Vec3} {k : ℤ}
    (hx₀ : 0 < xₘ 0)
    (hRc : ⟪paramCenterPrime xₘ, paramCenterPrime xₘ⟫_ℝ < xₘ 0 ^ 2)
    (hc_ne : paramCenterPrime xₘ ≠ 0)
    (he_ne : ‖paramCenterPrime xₘ‖ / xₘ 0 ≠ eMin)
    (hsᵢ : 0 < ⟪regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ), s'ᵢ⟫_ℝ ∨
      ⟪w, cross3 (regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ)) s'ᵢ⟫_ℝ ≠ 0)
    (hsⱼ : 0 < ⟪regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ), s'ⱼ⟫_ℝ ∨
      ⟪w, cross3 (regularizedRefDir eMin (xₘ 0) (paramCenterPrime xₘ)) s'ⱼ⟫_ℝ ≠ 0) :
    (fun δx : Vec3 ↦
        predictedTimeOfFlight eMin μ w (xₘ + δx) s'ᵢ s'ⱼ k -
          tofLinearApprox (fun x ↦ predictedTimeOfFlight eMin μ w x s'ᵢ s'ⱼ k) xₘ δx)
      =O[nhds 0] (fun δx : Vec3 ↦ ‖δx‖ ^ 2) :=
  tofTaylorRemainder_isBigO
    (contDiffAt_predictedTimeOfFlight hx₀ hRc hc_ne he_ne hsᵢ hsⱼ)

/-- The $\binom{4}{2} = 6$ ordered observation index pairs
$((1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4))$ (0-indexed in `Fin 4 × Fin 4`) stacked in
Equation (39) (`main.tex:394–410`). -/
def fourObsPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Every pair $(i, j)$ in `fourObsPairs` satisfies $i < j$ (so $t_j - t_i > 0$ whenever $t$ is
strictly increasing) (`main.tex:374, 384, 394`). -/
theorem fourObsPairs_fst_lt_snd (p : Fin 6) :
    (fourObsPairs p).1 < (fourObsPairs p).2 := by
  fin_cases p <;> decide

/-- Stacked 6-element time-of-flight residual vector
$$\mathbf{r}(\mathbf{x}^{(m)}) = \begin{bmatrix}
  \Delta t_{12} - \Delta t_{12}^{(m)} \\
  \Delta t_{13} - \Delta t_{13}^{(m)} \\
  \vdots \\
  \Delta t_{34} - \Delta t_{34}^{(m)}
\end{bmatrix} \in \mathbb{R}^6$$
of Equation (39) (`main.tex:395–401`). -/
noncomputable def tofResidualVec6 (tofPred : Vec3 → Vec3 → Vec3 → ℝ)
    (t : Fin 4 → ℝ) (s' : Fin 4 → Vec3) (xₘ : Vec3) : Fin 6 → ℝ :=
  fun p ↦
    let i := (fourObsPairs p).1
    let j := (fourObsPairs p).2
    (t j - t i) - tofPred xₘ (s' i) (s' j)

/-- Unfolding lemma for `tofResidualVec6`. -/
@[simp, grind =]
theorem tofResidualVec6_apply (tofPred : Vec3 → Vec3 → Vec3 → ℝ)
    (t : Fin 4 → ℝ) (s' : Fin 4 → Vec3) (xₘ : Vec3) (p : Fin 6) :
    tofResidualVec6 tofPred t s' xₘ p =
      (t (fourObsPairs p).2 - t (fourObsPairs p).1) -
        tofPred xₘ (s' (fourObsPairs p).1) (s' (fourObsPairs p).2) := by
  rfl

/-- Stacked $6 \times 3$ Jacobian matrix
$$\mathbf{J}(\mathbf{x}^{(m)}) = \begin{bmatrix}
  \partial f_{12} / \partial\mathbf{x} \\
  \partial f_{13} / \partial\mathbf{x} \\
  \vdots \\
  \partial f_{34} / \partial\mathbf{x}
\end{bmatrix} \in \mathbb{R}^{6 \times 3}$$
of Equation (39) (`main.tex:403–409`). -/
noncomputable def tofJacobianMatrix6 (tofPred : Vec3 → Vec3 → Vec3 → ℝ)
    (s' : Fin 4 → Vec3) (xₘ : Vec3) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun p j ↦
    let i₁ := (fourObsPairs p).1
    let i₂ := (fourObsPairs p).2
    fderiv ℝ (fun x ↦ tofPred x (s' i₁) (s' i₂)) xₘ (EuclideanSpace.single j 1)

/-- Matrix-vector multiplication of the $6 \times 3$ Jacobian matrix `tofJacobianMatrix6` with a
perturbation $\delta\mathbf{x} \in \mathbb{R}^3$ evaluates the Fréchet derivative
$\frac{\partial f_{ij}}{\partial\mathbf{x}}\delta\mathbf{x}$ on each of the 6 observation pairs
(`main.tex:395–410`, Equation 39). -/
theorem tofJacobianMatrix6_mulVec_apply (tofPred : Vec3 → Vec3 → Vec3 → ℝ)
    (s' : Fin 4 → Vec3) (xₘ δx : Vec3) (p : Fin 6) :
    (tofJacobianMatrix6 tofPred s' xₘ *ᵥ δx.ofLp) p =
      fderiv ℝ (fun x ↦ tofPred x (s' (fourObsPairs p).1) (s' (fourObsPairs p).2)) xₘ δx := by
  set L := fderiv ℝ (fun x ↦ tofPred x (s' (fourObsPairs p).1) (s' (fourObsPairs p).2)) xₘ
  have hdecomp : δx = ∑ j : Fin 3, δx j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp only [PiLp.add_apply, Fin.sum_univ_three, PiLp.smul_apply, EuclideanSpace.single,
      smul_eq_mul]
    fin_cases k <;> simp
  conv_rhs => rw [hdecomp, map_sum]
  simp only [tofJacobianMatrix6, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Levenberg–Marquardt damped normal equations $(\mathbf{J}^T\mathbf{J} + \lambda\mathbf{I})\,
\delta\mathbf{x}^{(m)} = \mathbf{J}^T\mathbf{r}(\mathbf{x}^{(m)})$ for the 6-pair system of
Equation (39) (`main.tex:395–411`). -/
def IsLevenbergMarquardtStep (J : Matrix (Fin 6) (Fin 3) ℝ) (r : Fin 6 → ℝ)
    (damping : ℝ) (δx : Vec3) : Prop :=
  (Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ δx.ofLp = Jᵀ *ᵥ r

/-- Positive-definiteness uniqueness helper for damped normal equations
$(\mathbf{J}^T\mathbf{J} + \lambda\mathbf{I})\,\mathbf{v} = \mathbf{0}$ with $\lambda > 0$. -/
private lemma eq_zero_of_normalEq_mulVec_eq_zero {ι : Type*} [Fintype ι]
    (J : Matrix ι (Fin 3) ℝ) {damping : ℝ} (hd : 0 < damping) {v : Vec3}
    (hv : (Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v.ofLp = 0) :
    v = 0 := by
  have hquad : v.ofLp ⬝ᵥ ((Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v.ofLp) = 0 := by
    rw [hv, dotProduct_zero]
  have hexpand :
      v.ofLp ⬝ᵥ ((Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v.ofLp) =
        (J *ᵥ v.ofLp) ⬝ᵥ (J *ᵥ v.ofLp) + damping * (v.ofLp ⬝ᵥ v.ofLp) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have hJ_nonneg : 0 ≤ (J *ᵥ v.ofLp) ⬝ᵥ (J *ᵥ v.ofLp) := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _
  have hv_nonneg : 0 ≤ v.ofLp ⬝ᵥ v.ofLp := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 0 := by nlinarith
  ext j
  have hsum : ∑ k : Fin 3, v.ofLp k * v.ofLp k = 0 := hv_dot
  have hterm : v.ofLp j * v.ofLp j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (v.ofLp k)).mp hsum j
      (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hterm

/-- When the residual vector $\mathbf{r}(\mathbf{x}^*) = 0$ vanishes at a converged solution
$\mathbf{x}^*$, $\delta\mathbf{x} = \mathbf{0}$ is an exact solution of the Levenberg–Marquardt
normal equations (`main.tex:411–415`). -/
theorem isLevenbergMarquardtStep_zero_of_residual_eq_zero
    (J : Matrix (Fin 6) (Fin 3) ℝ) (damping : ℝ) :
    IsLevenbergMarquardtStep J 0 damping 0 := by
  simp [IsLevenbergMarquardtStep]

/-- For every strictly positive damping parameter $\lambda > 0$, the Levenberg–Marquardt normal
equations $(\mathbf{J}^T\mathbf{J} + \lambda\mathbf{I})\,\delta\mathbf{x} = \mathbf{J}^T\mathbf{r}$
have at most one solution (`main.tex:411`). -/
theorem isLevenbergMarquardtStep_unique (J : Matrix (Fin 6) (Fin 3) ℝ) (r : Fin 6 → ℝ)
    {damping : ℝ} (hd : 0 < damping) {δx₁ δx₂ : Vec3}
    (h₁ : IsLevenbergMarquardtStep J r damping δx₁)
    (h₂ : IsLevenbergMarquardtStep J r damping δx₂) :
    δx₁ = δx₂ := by
  have hsub :
      (Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ (δx₁ - δx₂).ofLp = 0 := by
    change (Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ (δx₁.ofLp - δx₂.ofLp) = 0
    rw [Matrix.mulVec_sub, h₁, h₂, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_normalEq_mulVec_eq_zero J hd hsub)

/-- Existence of a solution to the damped normal equations
$(\mathbf{J}^T\mathbf{J} + \lambda\mathbf{I})\,\delta\mathbf{x} = \mathbf{J}^T\mathbf{r}$
for any $\lambda > 0$, since $\mathbf{J}^T\mathbf{J} + \lambda\mathbf{I}$ is injective on
$\mathbb{R}^3$. -/
private lemma exists_normalEq_sol {ι : Type*} [Fintype ι]
    (J : Matrix ι (Fin 3) ℝ) (r : ι → ℝ) {damping : ℝ} (hd : 0 < damping) :
    ∃ δx : Vec3, (Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ δx.ofLp = Jᵀ *ᵥ r := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : WithLp.toLp 2 v = 0 := by
      rw [Matrix.mulVecLin_apply] at hv
      exact eq_zero_of_normalEq_mulVec_eq_zero J hd (by simpa [A] using hv)
    simpa using congrArg WithLp.ofLp hv'
  have hsurj : Function.Surjective A.mulVecLin := LinearMap.surjective_of_injective hinj
  rcases hsurj (Jᵀ *ᵥ r) with ⟨v, hv⟩
  rw [Matrix.mulVecLin_apply] at hv
  exact ⟨WithLp.toLp 2 v, by simpa [A] using hv⟩

/-- For every strictly positive damping parameter $\lambda > 0$ and every residual vector
$\mathbf{r} \in \mathbb{R}^6$, the Levenberg–Marquardt normal equations have a unique solution
$\delta\mathbf{x} \in \mathbb{R}^3$ (`main.tex:411`). -/
theorem existsUnique_isLevenbergMarquardtStep (J : Matrix (Fin 6) (Fin 3) ℝ) (r : Fin 6 → ℝ)
    {damping : ℝ} (hd : 0 < damping) :
    ∃! δx : Vec3, IsLevenbergMarquardtStep J r damping δx := by
  rcases exists_normalEq_sol J r hd with ⟨δx, hδx⟩
  exact ⟨δx, hδx, fun y hy ↦ isLevenbergMarquardtStep_unique J r hd hy hδx⟩

/-- For $\lambda > 0$ and vanishing residual $\mathbf{r} = 0$, $\delta\mathbf{x} = \mathbf{0}$ is
the unique Levenberg–Marquardt step (`main.tex:411–415`). -/
theorem isLevenbergMarquardtStep_eq_zero_of_residual_eq_zero
    (J : Matrix (Fin 6) (Fin 3) ℝ) {damping : ℝ} (hd : 0 < damping) {δx : Vec3}
    (h : IsLevenbergMarquardtStep J 0 damping δx) :
    δx = 0 :=
  isLevenbergMarquardtStep_unique J 0 hd h (isLevenbergMarquardtStep_zero_of_residual_eq_zero J _)

/-- Ordered observation index pairs $\{(i, j) \in \mathrm{Fin}\,m \times \mathrm{Fin}\,m \mid
i < j\}$ indexing the $\binom{m}{2} \times 3$ generalization of Equation (39) (`main.tex:411`:
*"This same concept may be extended without modification to accommodate $m$ heading observations
within a $\binom{m}{2} \times 3$ linear system"*). -/
abbrev OrderedPair (m : ℕ) : Type :=
  { p : Fin m × Fin m // p.1 < p.2 }

/-- Stacked $\binom{m}{2}$-element time-of-flight residual vector for $m$ heading observations
(`main.tex:411`). -/
noncomputable def tofResidualVec {m : ℕ} (tofPred : Vec3 → Vec3 → Vec3 → ℝ)
    (t : Fin m → ℝ) (s' : Fin m → Vec3) (xₘ : Vec3) : OrderedPair m → ℝ :=
  fun p ↦ (t p.1.2 - t p.1.1) - tofPred xₘ (s' p.1.1) (s' p.1.2)

/-- Unfolding lemma for `tofResidualVec`. -/
@[simp, grind =]
theorem tofResidualVec_apply {m : ℕ} (tofPred : Vec3 → Vec3 → Vec3 → ℝ)
    (t : Fin m → ℝ) (s' : Fin m → Vec3) (xₘ : Vec3) (p : OrderedPair m) :
    tofResidualVec tofPred t s' xₘ p =
      (t p.1.2 - t p.1.1) - tofPred xₘ (s' p.1.1) (s' p.1.2) := by
  rfl

/-- Stacked $\binom{m}{2} \times 3$ Jacobian matrix for $m$ heading observations
(`main.tex:411`). -/
noncomputable def tofJacobianMatrix {m : ℕ} (tofPred : Vec3 → Vec3 → Vec3 → ℝ)
    (s' : Fin m → Vec3) (xₘ : Vec3) : Matrix (OrderedPair m) (Fin 3) ℝ :=
  Matrix.of fun p j ↦
    fderiv ℝ (fun x ↦ tofPred x (s' p.1.1) (s' p.1.2)) xₘ (EuclideanSpace.single j 1)

/-- Matrix-vector multiplication of `tofJacobianMatrix` with $\delta\mathbf{x}$ evaluates the
Fréchet derivative $\frac{\partial f_{ij}}{\partial\mathbf{x}}\delta\mathbf{x}$ on every ordered
pair $(i, j)$ with $i < j$ (`main.tex:411`). -/
theorem tofJacobianMatrix_mulVec_apply {m : ℕ} (tofPred : Vec3 → Vec3 → Vec3 → ℝ)
    (s' : Fin m → Vec3) (xₘ δx : Vec3) (p : OrderedPair m) :
    (tofJacobianMatrix tofPred s' xₘ *ᵥ δx.ofLp) p =
      fderiv ℝ (fun x ↦ tofPred x (s' p.1.1) (s' p.1.2)) xₘ δx := by
  have hdecomp : δx = ∑ j : Fin 3, δx j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp only [PiLp.add_apply, Fin.sum_univ_three, PiLp.smul_apply, EuclideanSpace.single,
      smul_eq_mul]
    fin_cases k <;> simp
  conv_rhs => rw [hdecomp, map_sum]
  simp only [tofJacobianMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- General $m$-observation Levenberg–Marquardt damped normal equations
$(\mathbf{J}^T\mathbf{J} + \lambda\mathbf{I})\,\delta\mathbf{x} = \mathbf{J}^T\mathbf{r}$
(`main.tex:411`). -/
def IsLevenbergMarquardtStepGen {m : ℕ} (J : Matrix (OrderedPair m) (Fin 3) ℝ)
    (r : OrderedPair m → ℝ) (damping : ℝ) (δx : Vec3) : Prop :=
  (Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ δx.ofLp = Jᵀ *ᵥ r

/-- Uniqueness of the general $m$-observation Levenberg–Marquardt step for $\lambda > 0$
(`main.tex:411`). -/
theorem isLevenbergMarquardtStepGen_unique {m : ℕ} (J : Matrix (OrderedPair m) (Fin 3) ℝ)
    (r : OrderedPair m → ℝ) {damping : ℝ} (hd : 0 < damping) {δx₁ δx₂ : Vec3}
    (h₁ : IsLevenbergMarquardtStepGen J r damping δx₁)
    (h₂ : IsLevenbergMarquardtStepGen J r damping δx₂) :
    δx₁ = δx₂ := by
  have hsub :
      (Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ (δx₁ - δx₂).ofLp = 0 := by
    change (Jᵀ * J + damping • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ (δx₁.ofLp - δx₂.ofLp) = 0
    rw [Matrix.mulVec_sub, h₁, h₂, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_normalEq_mulVec_eq_zero J hd hsub)

/-- Existence and uniqueness of the general $m$-observation Levenberg–Marquardt step for every
$\lambda > 0$ and every residual vector $\mathbf{r}$ (`main.tex:411`). -/
theorem existsUnique_isLevenbergMarquardtStepGen {m : ℕ} (J : Matrix (OrderedPair m) (Fin 3) ℝ)
    (r : OrderedPair m → ℝ) {damping : ℝ} (hd : 0 < damping) :
    ∃! δx : Vec3, IsLevenbergMarquardtStepGen J r damping δx := by
  rcases exists_normalEq_sol J r hd with ⟨δx, hδx⟩
  exact ⟨δx, hδx, fun y hy ↦ isLevenbergMarquardtStepGen_unique J r hd hy hδx⟩

/-- Parameter iterate update $\mathbf{x}^{(m+1)} = \mathbf{x}^{(m)} + \delta\mathbf{x}^{(m)}$
(`main.tex:412–414`, Equation 40). -/
noncomputable def hodographIterateUpdate (xₘ δxₘ : Vec3) : Vec3 :=
  xₘ + δxₘ

/-- Unfolding lemma for `hodographIterateUpdate`. -/
@[simp, grind =]
theorem hodographIterateUpdate_apply (xₘ δxₘ : Vec3) :
    hodographIterateUpdate xₘ δxₘ = xₘ + δxₘ := by
  rfl

/-- Recovered hodograph radius $R = x^*_1$ from a converged parameter vector $\mathbf{x}^*$
(`main.tex:416–418`, Equation 41 first line). -/
noncomputable def recoveredHodographRadius (xStar : Vec3) : ℝ :=
  xStar 0

/-- Unfolding lemma for `recoveredHodographRadius`. -/
@[simp, grind =]
theorem recoveredHodographRadius_apply (xStar : Vec3) :
    recoveredHodographRadius xStar = xStar 0 := by
  rfl

/-- Recovered inertial-frame hodograph center
$\mathbf{c} = c'_1\hat{\mathbf{a}} + c'_2\hat{\mathbf{b}} = x^*_2\hat{\mathbf{a}} +
x^*_3\hat{\mathbf{b}}$ from a converged parameter vector $\mathbf{x}^*$ and the intermediate plane
basis $\{\hat{\mathbf{a}}, \hat{\mathbf{b}}\}$ (`main.tex:416–422`, Equation 41 second line). -/
noncomputable def recoveredHodographCenter (a b xStar : Vec3) : Vec3 :=
  xStar 1 • a + xStar 2 • b

/-- Unfolding lemma for `recoveredHodographCenter`. -/
theorem recoveredHodographCenter_def (a b xStar : Vec3) :
    recoveredHodographCenter a b xStar = xStar 1 • a + xStar 2 • b := by
  rfl

/-- Recovered perifocal basis vector $\hat{\mathbf{q}} = \mathbf{c} / \|\mathbf{c}\|$ for a
non-circular orbit ($\mathbf{c} \neq 0$) (`main.tex:423–427`, Equation 42a). -/
noncomputable def recoveredPerifocalQ (c : Vec3) : Vec3 :=
  ‖c‖⁻¹ • c

/-- Unfolding lemma for `recoveredPerifocalQ`. -/
theorem recoveredPerifocalQ_def (c : Vec3) :
    recoveredPerifocalQ c = ‖c‖⁻¹ • c := by
  rfl

/-- Recovered perifocal periapsis basis vector $\hat{\mathbf{p}} = \hat{\mathbf{q}} \times
\hat{\mathbf{w}}$ for a non-circular orbit (`main.tex:423–430`, Equation 42b). -/
noncomputable def recoveredPerifocalP (c w : Vec3) : Vec3 :=
  cross3 (recoveredPerifocalQ c) w

/-- Unfolding lemma for `recoveredPerifocalP`. -/
theorem recoveredPerifocalP_def (c w : Vec3) :
    recoveredPerifocalP c w = cross3 (recoveredPerifocalQ c) w := by
  rfl

/-- **Equations (42a)–(42b) Right-Handed Frame Theorem** (`main.tex:423–431`): for any non-zero
hodograph center $\mathbf{c} \neq 0$ in the orbital plane ($\langle \hat{\mathbf{w}}, \mathbf{c}
\rangle = 0$) and unit orbit normal $\hat{\mathbf{w}}$ ($\|\hat{\mathbf{w}}\| = 1$), the vectors
$\hat{\mathbf{p}} = \hat{\mathbf{q}} \times \hat{\mathbf{w}}$ and
$\hat{\mathbf{q}} = \mathbf{c} / \|\mathbf{c}\|$ defined by Equations (42a)–(42b) form a
right-handed orthonormal perifocal frame $\{\hat{\mathbf{p}}, \hat{\mathbf{q}},
\hat{\mathbf{w}}\}$. -/
theorem recoveredPerifocal_isRightHandedFrame3 {c w : Vec3} (hw : ‖w‖ = 1)
    (hcw : ⟪w, c⟫_ℝ = 0) (hc : c ≠ 0) :
    IsRightHandedFrame3 (recoveredPerifocalP c w) (recoveredPerifocalQ c) w := by
  have hnorm_c : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hcw' : ⟪c, w⟫_ℝ = 0 := by rw [real_inner_comm, hcw]
  have hnorm_q : ‖recoveredPerifocalQ c‖ = 1 := by
    rw [recoveredPerifocalQ_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hc)), inv_mul_cancel₀ hnorm_c]
  have hqw : ⟪recoveredPerifocalQ c, w⟫_ℝ = 0 := by
    rw [recoveredPerifocalQ_def, inner_smul_left, hcw', mul_zero]
  have hnorm_p : ‖recoveredPerifocalP c w‖ = 1 := by
    rw [recoveredPerifocalP_def, norm_cross3_of_inner_eq_zero hqw, hnorm_q, hw, mul_one]
  have hpq : ⟪recoveredPerifocalP c w, recoveredPerifocalQ c⟫_ℝ = 0 := by
    rw [recoveredPerifocalP_def, inner_cross3_left_self]
  have hcross_pq : w = cross3 (recoveredPerifocalP c w) (recoveredPerifocalQ c) := by
    rw [recoveredPerifocalP_def, cross3_anticomm, cross3_cross3_right, hqw,
      real_inner_self_eq_norm_sq, hnorm_q, one_pow, zero_smul, one_smul, zero_sub, neg_neg]
  rw [isRightHandedFrame3_iff]
  exact ⟨hnorm_p, hnorm_q, hpq, hcross_pq⟩

/-- **Exact Recovery of Perifocal Basis from Hodograph Center** (`main.tex:161, 423–432`,
Equations 7b and 42a–42b): for any non-circular orbit ($\mu > 0, h > 0, e > 0$) with perifocal
frame $\{\hat{\mathbf{p}}, \hat{\mathbf{q}}, \hat{\mathbf{w}}\}$ and hodograph center
$\mathbf{c} = (\mu e / h)\hat{\mathbf{q}}$, Equations (42a)–(42b) recover $\hat{\mathbf{q}}$ and
$\hat{\mathbf{p}}$ identically. -/
theorem recoveredPerifocal_eq_original {μ h e : ℝ} (hμ : 0 < μ) (hh : 0 < h) (he : 0 < e)
    {p q w : Vec3} (hf : IsRightHandedFrame3 p q w) :
    recoveredPerifocalQ (hodographCenter μ h e q) = q ∧
      recoveredPerifocalP (hodographCenter μ h e q) w = p := by
  have hR_pos : 0 < hodographRadius μ h := by
    rw [hodographRadius_apply]
    exact div_pos hμ hh
  have hRe_pos : 0 < hodographRadius μ h * e := mul_pos hR_pos he
  have hq : recoveredPerifocalQ (hodographCenter μ h e q) = q := by
    rw [recoveredPerifocalQ_def, norm_hodographCenter hf.norm_n (le_of_lt hR_pos) (le_of_lt he),
      hodographCenter_eq_radius_mul_ecc_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hRe_pos),
      one_smul]
  refine ⟨hq, ?_⟩
  rw [recoveredPerifocalP_def, hq, hf.cross3_n_b]

/-- **General $m$-Observation Zero-Noise Heading-Only IOD Recovery Theorem** (`main.tex:375–432`,
Equations 10–12, 26, 36, 39, 41, 42a–42b): for any Keplerian elliptic orbit ($\mu > 0, h > 0,
e_{\min} < e < 1$ with $e_{\min} \ge 0$) and $m$ positive-scale heading observations
$\{\mathbf{s}_i\}_{i=1}^m$ collected at strictly increasing times within a single orbital period:
1. At $\mathbf{x}^* = [R, \langle\hat{\mathbf{a}}, \mathbf{c}\rangle,
   \langle\hat{\mathbf{b}}, \mathbf{c}\rangle]^T$, the $\binom{m}{2}$-pair time-of-flight residual
   vector `tofResidualVec` vanishes identically (`= 0`).
2. Equations (41), (42a)–(42b), and (10)–(12) recover $(R, \mathbf{c}, \hat{\mathbf{p}},
   \hat{\mathbf{q}}, h, e, a)$ exactly. -/
theorem exactZeroNoise_iod_recovery_general {m : ℕ} {μ h e eMin : ℝ} (hμ : 0 < μ) (hh : 0 < h)
    (heMin : 0 ≤ eMin) (he0 : eMin < e) (he1 : e < 1)
    {p q w a b : Vec3} (hfp : IsRightHandedFrame3 p q w) (hfa : IsRightHandedFrame3 a b w)
    (θ t : Fin m → ℝ) (s : Fin m → Vec3) (k : Fin m → Fin m → ℤ)
    (hs : ∀ i, IsHeadingVector (s i) (perifocalVelocity μ h e p q (θ i)))
    (ht_mono : StrictMono t)
    (ht_period : ∀ i j : Fin m, i < j →
      t j - t i <
        2 * Real.pi / meanMotionFromHodograph μ (hodographRadius μ h) (hodographCenter μ h e q))
    (hkepler : ∀ i j : Fin m, i < j →
      meanMotionFromHodograph μ (hodographRadius μ h) (hodographCenter μ h e q) * (t j - t i) =
        2 * Real.pi * (k i j : ℝ) +
          keplerMeanAnomaly e (eccAnomalyFromTrue e (θ j)) -
          keplerMeanAnomaly e (eccAnomalyFromTrue e (θ i))) :
    let R := hodographRadius μ h
    let c := hodographCenter μ h e q
    let c' := toIntermediateFrame a b w c
    let xStar := hodographParamVec R (c' 0) (c' 1)
    let s' := fun i ↦ toIntermediateFrame a b w (s i)
    tofResidualVec (singlePeriodTimeOfFlight (predictedMeanAnomaly eMin intermediateNormal) μ)
        t s' xStar = 0 ∧
      recoveredHodographRadius xStar = R ∧
      recoveredHodographCenter a b xStar = c ∧
      recoveredPerifocalQ (recoveredHodographCenter a b xStar) = q ∧
      recoveredPerifocalP (recoveredHodographCenter a b xStar) w = p ∧
      angMomFromHodograph μ (recoveredHodographRadius xStar) = h ∧
      eccFromHodograph (recoveredHodographRadius xStar) (recoveredHodographCenter a b xStar) = e ∧
      semiMajorAxisFromHodograph μ (recoveredHodographRadius xStar)
        (recoveredHodographCenter a b xStar) = semiMajorAxisFromElements μ h e := by
  dsimp
  set R := hodographRadius μ h
  set c := hodographCenter μ h e q
  set c' := toIntermediateFrame a b w c
  set xStar := hodographParamVec R (c' 0) (c' 1)
  set s' := fun i ↦ toIntermediateFrame a b w (s i)
  have he_pos : 0 < e := lt_of_le_of_lt heMin he0
  have he_abs : |e| < 1 := abs_lt.mpr ⟨by linarith, he1⟩
  have hR_pos : 0 < R := by
    rw [show R = hodographRadius μ h from rfl, hodographRadius_apply]
    exact div_pos hμ hh
  have hc_orth : ⟪w, c⟫_ℝ = 0 := (inner_w_hodographCenter_and_velocity hfp 0).1
  have hcp : paramCenterPrime xStar = c' := paramCenterPrime_hodographParamVec hc_orth R
  have hcc : ⟪c, c⟫_ℝ = (R * e) ^ 2 := by
    rw [real_inner_self_eq_norm_sq,
      norm_hodographCenter hfp.norm_n (le_of_lt hR_pos) (le_of_lt he_pos)]
  have hRc : ⟪paramCenterPrime xStar, paramCenterPrime xStar⟫_ℝ < xStar 0 ^ 2 := by
    rw [hcp, hodographParamVec_zero, inner_toIntermediateFrame hfa, hcc]
    have he_sq : e ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one]
      exact he_abs
    nlinarith [sq_pos_of_pos hR_pos]
  have hn_eq :
      meanMotionFromHodograph μ (xStar 0) (paramCenterPrime xStar) =
        meanMotionFromHodograph μ R c := by
    rw [hcp, hodographParamVec_zero, meanMotionFromHodograph_def, meanMotionFromHodograph_def,
      inner_toIntermediateFrame hfa]
  have hM_pred : ∀ i : Fin m,
      predictedMeanAnomaly eMin intermediateNormal xStar (s' i) =
        keplerMeanAnomaly e (eccAnomalyFromTrue e (θ i)) := fun i ↦
    predictedMeanAnomaly_eq_true hμ hh heMin he0 hfp hfa (θ i) (hs i)
  have hM_range : ∀ i : Fin m,
      keplerMeanAnomaly e (eccAnomalyFromTrue e (θ i)) ∈ Ioc (-Real.pi) Real.pi := fun i ↦
    keplerMeanAnomaly_mem_Ioc he_abs
      (by rw [eccAnomalyFromTrue_def]; exact Real.arctan2_mem_Ioc _ _)
  have hres :
      tofResidualVec (singlePeriodTimeOfFlight (predictedMeanAnomaly eMin intermediateNormal) μ)
        t s' xStar = 0 := by
    ext p
    rw [Pi.zero_apply, tofResidualVec_apply, sub_eq_zero]
    set i := p.1.1
    set j := p.1.2
    have hij : i < j := p.2
    have htof :=
      (singlePeriodTimeOfFlight_eq_exact (predictedMeanAnomaly eMin intermediateNormal) hμ hRc
        (by rw [hM_pred i]; exact hM_range i)
        (by rw [hM_pred j]; exact hM_range j)
        (k := k i j) (ht_mono hij)
        (by rw [hn_eq]; exact ht_period i j hij)
        (by rw [hn_eq, hM_pred i, hM_pred j]; exact hkepler i j hij)).2
    exact htof.symm
  have hrec_R : recoveredHodographRadius xStar = R := by
    rw [recoveredHodographRadius_apply, hodographParamVec_zero]
  have hrec_c : recoveredHodographCenter a b xStar = c := by
    rw [recoveredHodographCenter_def, hodographParamVec_one, hodographParamVec_two]
    have hinv := centerInverseMapping hfa hc_orth
    rw [← hinv.2, ← hinv.1]
  have hrec_pq := recoveredPerifocal_eq_original hμ hh he_pos hfp
  have hrec_he := hodographToElements_left_inv hμ hh (le_of_lt he_pos) hfp.norm_n
  have hrec_a : semiMajorAxisFromHodograph μ R c = semiMajorAxisFromElements μ h e := by
    have hchain := semiMajorAxis_chain (ne_of_gt hμ) (ne_of_gt hR_pos) c
    rw [← hchain.2, ← hchain.1, hrec_he.1, hrec_he.2]
  refine ⟨hres, hrec_R, hrec_c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrec_c, hrec_pq.1]
  · rw [hrec_c, hrec_pq.2]
  · rw [hrec_R, hrec_he.1]
  · rw [hrec_R, hrec_c, hrec_he.2]
  · rw [hrec_R, hrec_c, hrec_a]

/-- **End-to-End Four-Observation Zero-Noise Heading-Only IOD Recovery Theorem**
(`main.tex:375–432, 544`, Equations 10–12, 26, 36, 39, 41, 42a–42b): specialization of
`exactZeroNoise_iod_recovery_general` to the minimal four-heading problem, showing that the
6-pair residual vector `tofResidualVec6` vanishes identically at $\mathbf{x}^*$ and that
Equations (41), (42a)–(42b), and (10)–(12) recover $(R, \mathbf{c}, \hat{\mathbf{p}},
\hat{\mathbf{q}}, h, e, a)$ exactly. -/
theorem exactZeroNoise_iod_recovery {μ h e eMin : ℝ} (hμ : 0 < μ) (hh : 0 < h)
    (heMin : 0 ≤ eMin) (he0 : eMin < e) (he1 : e < 1)
    {p q w a b : Vec3} (hfp : IsRightHandedFrame3 p q w) (hfa : IsRightHandedFrame3 a b w)
    (θ t : Fin 4 → ℝ) (s : Fin 4 → Vec3) (k : Fin 4 → Fin 4 → ℤ)
    (hs : ∀ i, IsHeadingVector (s i) (perifocalVelocity μ h e p q (θ i)))
    (ht_mono : StrictMono t)
    (ht_period : ∀ i j : Fin 4, i < j →
      t j - t i <
        2 * Real.pi / meanMotionFromHodograph μ (hodographRadius μ h) (hodographCenter μ h e q))
    (hkepler : ∀ i j : Fin 4, i < j →
      meanMotionFromHodograph μ (hodographRadius μ h) (hodographCenter μ h e q) * (t j - t i) =
        2 * Real.pi * (k i j : ℝ) +
          keplerMeanAnomaly e (eccAnomalyFromTrue e (θ j)) -
          keplerMeanAnomaly e (eccAnomalyFromTrue e (θ i))) :
    let R := hodographRadius μ h
    let c := hodographCenter μ h e q
    let c' := toIntermediateFrame a b w c
    let xStar := hodographParamVec R (c' 0) (c' 1)
    let s' := fun i ↦ toIntermediateFrame a b w (s i)
    tofResidualVec6 (singlePeriodTimeOfFlight (predictedMeanAnomaly eMin intermediateNormal) μ)
        t s' xStar = 0 ∧
      recoveredHodographRadius xStar = R ∧
      recoveredHodographCenter a b xStar = c ∧
      recoveredPerifocalQ (recoveredHodographCenter a b xStar) = q ∧
      recoveredPerifocalP (recoveredHodographCenter a b xStar) w = p ∧
      angMomFromHodograph μ (recoveredHodographRadius xStar) = h ∧
      eccFromHodograph (recoveredHodographRadius xStar) (recoveredHodographCenter a b xStar) = e ∧
      semiMajorAxisFromHodograph μ (recoveredHodographRadius xStar)
        (recoveredHodographCenter a b xStar) = semiMajorAxisFromElements μ h e := by
  have hgen := exactZeroNoise_iod_recovery_general hμ hh heMin he0 he1 hfp hfa θ t s k hs
    ht_mono ht_period hkepler
  rcases hgen with ⟨hres, hR, hc, hq, hp, hh_rec, he_rec, ha_rec⟩
  refine ⟨?_, hR, hc, hq, hp, hh_rec, he_rec, ha_rec⟩
  ext p
  exact congrFun hres ⟨fourObsPairs p, fourObsPairs_fst_lt_snd p⟩

end Papers.arxiv_2210_10120
