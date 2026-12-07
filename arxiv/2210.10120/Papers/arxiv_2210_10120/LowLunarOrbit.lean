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

public import Papers.arxiv_2210_10120.OrbitDetermination

/-!
# Low Lunar Orbit Example and Joint Intended-Domain Non-Vacuity (`arXiv:2210.10120`, Section 4)

Formalizes Section 4 (*"Numerical Example"*, Tables 1–4, `main.tex:434–545`) of John A. Christian,
*"Initial Orbit Determination from Only Heading Measurements"* (`arXiv:2210.10120v2`), together with
joint intended-domain non-vacuity of the complete heading-only IOD pipeline and two-body dynamics:

1. **3-1-3 Euler-angle perifocal frame (Table 1, `main.tex:447–452`)**:
   - `eulerPerifocalP`, `eulerPerifocalQ`, `eulerPerifocalW`, `eulerPerifocal_isRightHandedFrame3`:
     right-handed orthonormal perifocal frame $\{\hat{\mathbf{p}}, \hat{\mathbf{q}},
     \hat{\mathbf{w}}\}$ parameterized by $(\Omega, i, \omega) \in \mathbb{R}^3$.

2. **Low Lunar Orbit (LLO) parameters, unwrapped Kepler times, and Table 4 reconstruction
   (Tables 1–4, `main.tex:435–544`)**:
   - `lloSemiMajorAxis`, `lloEccentricity`, `lloInclination`, `lloRAAN`, `lloArgPeriapsis`,
     `lunarGravParam`, `defaultEccMin`, `lloAngularMomentum`, `lloTrueAnomalies`,
     `lloMeanAnomalyUnwrapped`, `lloTimes`: Table 1–3 orbital elements and exact observation times
     $t_i - t_0$ derived from the classical Kepler equation.
   - `table4_center_reconstruction`: numerical verification of $\mathbf{c} = c'_1\hat{\mathbf{a}}
     + c'_2\hat{\mathbf{b}}$ from Table 4 (`main.tex:521–544`).

3. **Joint intended-domain non-vacuity (`main.tex:132–545`)**:
   - `circularOrbit_isTwoBodySolution3D`: exact differentiable circular trajectory witnessing joint
     satisfiability of `isTwoBodySolution3D_perifocal`.
   - `lowLunarOrbit_iod_nonvacuity`: full instantiation of `fourHeadingMatrix_mulVec_orbitNormal`,
     `unit_mem_nullSpace_headingObservationMatrix_iff`, `intermediateBasis_isRightHandedFrame3`,
     `frameRotationMatrix_mem_SO3`, and `exactZeroNoise_iod_recovery` (including
     `tofResidualVec6 ... xStar = 0` and exact element/frame recovery) on the Section 4 Low Lunar
     Orbit.
   - `lowLunarOrbit_tof_contDiff_and_taylor`: instantiation of `contDiffAt_predictedTimeOfFlight`,
     `predictedTimeOfFlight_taylorRemainder_isBigO`, and `existsUnique_isLevenbergMarquardtStep`
     on the Section 4 Low Lunar Orbit, confirming joint satisfiability of the $C^\infty$ /
     $\mathcal{O}(\|\delta\mathbf{x}\|^2)$ Taylor remainder hypotheses of Equation (37).
-/

public section

namespace Papers.arxiv_2210_10120

open InnerProductGeometry Matrix Real Set
open scoped InnerProductSpace Matrix Real

/-! ### 3-1-3 Euler-Angle Perifocal Frame (Table 1) -/

/-- Perifocal periapsis unit vector $\hat{\mathbf{p}}(\Omega, i, \omega)$ from the standard 3-1-3
Euler angles (right ascension of ascending node $\Omega$, inclination $i$, argument of periapsis
$\omega$) (`main.tex:447–452`, Table 1):
$$\hat{\mathbf{p}} = \begin{bmatrix}
  \cos\Omega\cos\omega - \sin\Omega\sin\omega\cos i \\
  \sin\Omega\cos\omega + \cos\Omega\sin\omega\cos i \\
  \sin\omega\sin i
\end{bmatrix}.$$ -/
noncomputable def eulerPerifocalP (Ω inc ω : ℝ) : Vec3 :=
  !₂[Real.cos Ω * Real.cos ω - Real.sin Ω * Real.sin ω * Real.cos inc,
     Real.sin Ω * Real.cos ω + Real.cos Ω * Real.sin ω * Real.cos inc,
     Real.sin ω * Real.sin inc]

/-- Perifocal semi-latus rectum unit vector $\hat{\mathbf{q}}(\Omega, i, \omega)$ from the standard
3-1-3 Euler angles (`main.tex:447–452`, Table 1):
$$\hat{\mathbf{q}} = \begin{bmatrix}
  -\cos\Omega\sin\omega - \sin\Omega\cos\omega\cos i \\
  -\sin\Omega\sin\omega + \cos\Omega\cos\omega\cos i \\
  \cos\omega\sin i
\end{bmatrix}.$$ -/
noncomputable def eulerPerifocalQ (Ω inc ω : ℝ) : Vec3 :=
  !₂[-Real.cos Ω * Real.sin ω - Real.sin Ω * Real.cos ω * Real.cos inc,
     -Real.sin Ω * Real.sin ω + Real.cos Ω * Real.cos ω * Real.cos inc,
     Real.cos ω * Real.sin inc]

/-- Perifocal orbit-normal unit vector $\hat{\mathbf{w}}(\Omega, i)$ from the standard 3-1-3 Euler
angles (`main.tex:447–452`, Table 1):
$$\hat{\mathbf{w}} = \begin{bmatrix}
  \sin\Omega\sin i \\
  -\cos\Omega\sin i \\
  \cos i
\end{bmatrix}.$$ -/
noncomputable def eulerPerifocalW (Ω inc : ℝ) : Vec3 :=
  !₂[Real.sin Ω * Real.sin inc,
     -Real.cos Ω * Real.sin inc,
     Real.cos inc]

/-- For every choice of Euler angles $(\Omega, i, \omega) \in \mathbb{R}^3$,
$\{\hat{\mathbf{p}}(\Omega, i, \omega), \hat{\mathbf{q}}(\Omega, i, \omega),
\hat{\mathbf{w}}(\Omega, i)\}$ is a right-handed orthonormal perifocal frame (`main.tex:141,
447–452`, Table 1). -/
theorem eulerPerifocal_isRightHandedFrame3 (Ω inc ω : ℝ) :
    IsRightHandedFrame3 (eulerPerifocalP Ω inc ω) (eulerPerifocalQ Ω inc ω)
      (eulerPerifocalW Ω inc) := by
  have hΩ : Real.cos Ω ^ 2 + Real.sin Ω ^ 2 = 1 := Real.cos_sq_add_sin_sq Ω
  have hinc : Real.cos inc ^ 2 + Real.sin inc ^ 2 = 1 := Real.cos_sq_add_sin_sq inc
  have hω : Real.cos ω ^ 2 + Real.sin ω ^ 2 = 1 := Real.cos_sq_add_sin_sq ω
  have hnorm_p : ‖eulerPerifocalP Ω inc ω‖ = 1 := by
    have hsq : ‖eulerPerifocalP Ω inc ω‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, eulerPerifocalP,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, star_trivial]
      linear_combination
        Real.cos ω ^ 2 * hΩ + Real.sin ω ^ 2 * Real.cos inc ^ 2 * hΩ +
          Real.sin ω ^ 2 * hinc + hω
    nlinarith [norm_nonneg (eulerPerifocalP Ω inc ω)]
  have hnorm_q : ‖eulerPerifocalQ Ω inc ω‖ = 1 := by
    have hsq : ‖eulerPerifocalQ Ω inc ω‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, eulerPerifocalQ,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, star_trivial]
      linear_combination
        Real.sin ω ^ 2 * hΩ + Real.cos ω ^ 2 * Real.cos inc ^ 2 * hΩ +
          Real.cos ω ^ 2 * hinc + hω
    nlinarith [norm_nonneg (eulerPerifocalQ Ω inc ω)]
  have hpq : ⟪eulerPerifocalP Ω inc ω, eulerPerifocalQ Ω inc ω⟫_ℝ = 0 := by
    rw [eulerPerifocalP, eulerPerifocalQ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.star_apply, star_trivial]
    linear_combination
      (Real.cos ω * Real.sin ω * Real.cos inc ^ 2 - Real.cos ω * Real.sin ω) * hΩ +
        (Real.cos ω * Real.sin ω) * hinc
  have hcross : eulerPerifocalW Ω inc =
      cross3 (eulerPerifocalP Ω inc ω) (eulerPerifocalQ Ω inc ω) := by
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero, eulerPerifocalP, eulerPerifocalQ,
        eulerPerifocalW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination -(Real.sin Ω * Real.sin inc) * hω
    · simp only [Fin.mk_one, Fin.isValue, cross3_apply_one, eulerPerifocalP, eulerPerifocalQ,
        eulerPerifocalW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination (Real.cos Ω * Real.sin inc) * hω
    · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two, eulerPerifocalP, eulerPerifocalQ,
        eulerPerifocalW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination
        -(Real.cos inc * Real.cos ω ^ 2 + Real.cos inc * Real.sin ω ^ 2) * hΩ -
          Real.cos inc * hω
  rw [isRightHandedFrame3_iff]
  exact ⟨hnorm_p, hnorm_q, hpq, hcross⟩

/-! ### Section 4 Low Lunar Orbit (LLO) Parameters and Observation Times (Tables 1–4) -/

/-- Low Lunar Orbit semi-major axis $a = 2173.4\text{ km}$ from Table 1 (`main.tex:447`). -/
noncomputable def lloSemiMajorAxis : ℝ := 21734 / 10

/-- Low Lunar Orbit eccentricity $e = 0.15$ from Table 1 (`main.tex:448`). -/
noncomputable def lloEccentricity : ℝ := 15 / 100

/-- Low Lunar Orbit inclination $i = 65^\circ$ (in radians) from Table 1 (`main.tex:449`). -/
noncomputable def lloInclination : ℝ := 65 * Real.pi / 180

/-- Low Lunar Orbit right ascension of ascending node $\Omega = 70^\circ$ (in radians) from Table 1
(`main.tex:450`). -/
noncomputable def lloRAAN : ℝ := 70 * Real.pi / 180

/-- Low Lunar Orbit argument of periapsis $\omega = 20^\circ$ (in radians) from Table 1
(`main.tex:451`). -/
noncomputable def lloArgPeriapsis : ℝ := 20 * Real.pi / 180

/-- Lunar gravitational parameter $\mu_{\mathrm{Moon}} = 4902.800066\text{ km}^3/\text{s}^2$
(`main.tex:135, 435`). -/
noncomputable def lunarGravParam : ℝ := 4902800066 / 1000000

/-- Default circular-orbit regularization threshold $e_{\min} = 0.001$ (`main.tex:358`). -/
noncomputable def defaultEccMin : ℝ := 1 / 1000

/-- Specific angular momentum $h = \sqrt{\mu a(1 - e^2)}$ of the Low Lunar Orbit of Table 1
(`main.tex:196, 447–448`). -/
noncomputable def lloAngularMomentum : ℝ :=
  Real.sqrt (lunarGravParam * lloSemiMajorAxis * (1 - lloEccentricity ^ 2))

/-- The four true anomalies $\theta_1 = 5^\circ, \theta_2 = 70^\circ, \theta_3 = 140^\circ,
\theta_4 = 235^\circ$ (in radians) of the four heading observations in Table 3
(`main.tex:478–495`). -/
noncomputable def lloTrueAnomalies : Fin 4 → ℝ :=
  ![5 * Real.pi / 180, 70 * Real.pi / 180, 140 * Real.pi / 180, 235 * Real.pi / 180]

private lemma lloTrueAnomalies_0 : lloTrueAnomalies 0 = 5 * Real.pi / 180 := rfl
private lemma lloTrueAnomalies_1 : lloTrueAnomalies 1 = 70 * Real.pi / 180 := rfl
private lemma lloTrueAnomalies_2 : lloTrueAnomalies 2 = 140 * Real.pi / 180 := rfl
private lemma lloTrueAnomalies_3 : lloTrueAnomalies 3 = 235 * Real.pi / 180 := rfl

/-- Unwrapped mean anomaly $M_i^{\mathrm{unwrapped}} \in (0, 2\pi)$ measured from periapsis for the
four Table 3 observations (`main.tex:488–491`): observations $1, 2, 3$ have $\theta_i \in (0, \pi)$
and principal mean anomaly $M_i \in (0, \pi)$, while observation $4$ ($\theta_4 = 235^\circ \in
(\pi, 2\pi)$) lies past apoapsis with unwrapped mean anomaly $2\pi + M_4 \in (\pi, 2\pi)$. -/
noncomputable def lloMeanAnomalyUnwrapped (i : Fin 4) : ℝ :=
  let M :=
    keplerMeanAnomaly lloEccentricity (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies i))
  if i = 3 then 2 * Real.pi + M else M

/-- Exact observation times $t_i - t_0 = M_i^{\mathrm{unwrapped}} / n$ (in seconds from periapsis)
for the four Table 3 Low Lunar Orbit observations (`main.tex:488–491`). -/
noncomputable def lloTimes (i : Fin 4) : ℝ :=
  lloMeanAnomalyUnwrapped i / meanMotionFromSemiMajorAxis lunarGravParam lloSemiMajorAxis

/-- Table 4 intermediate-frame hodograph center reconstruction (`main.tex:514, 521–544`):
evaluating $\mathbf{c} = c'_1\hat{\mathbf{a}} + c'_2\hat{\mathbf{b}}$ on the 4-decimal Table 4
values $c'_1 = -0.2272$, $c'_2 = 0.0173$, $\hat{\mathbf{a}} = [0.5028, 0.2557, -0.8257]^T$, and
$\hat{\mathbf{b}} = [0.1479, 0.9157, 0.3737]^T$ matches $[-0.1117, -0.0423, 0.1941]^T$ within
$5 \times 10^{-5}$ in every component. -/
theorem table4_center_reconstruction :
    let aTab : Vec3 := !₂[5028 / 10000, 2557 / 10000, -8257 / 10000]
    let bTab : Vec3 := !₂[1479 / 10000, 9157 / 10000, 3737 / 10000]
    let xTab : Vec3 := !₂[15191 / 10000, -2272 / 10000, 173 / 10000]
    let cRec := recoveredHodographCenter aTab bTab xTab
    |cRec 0 - (-1117 / 10000)| < 5 / 100000 ∧
      |cRec 1 - (-423 / 10000)| < 5 / 100000 ∧
      |cRec 2 - (1941 / 10000)| < 5 / 100000 := by
  dsimp only
  rw [recoveredHodographCenter_def]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Exact differentiable circular orbit $\theta(t) = n t$ with $n = \sqrt{\mu / r_0^3}$ and
$h = \sqrt{\mu r_0}$ witnessing joint satisfiability of `isTwoBodySolution3D_perifocal`
(`main.tex:132–149, 319–327`). -/
theorem circularOrbit_isTwoBodySolution3D {μ r₀ : ℝ} (hμ : 0 < μ) (hr₀ : 0 < r₀)
    {p q w : Vec3} (hf : IsRightHandedFrame3 p q w) :
    let h := Real.sqrt (μ * r₀)
    let n := meanMotionFromSemiMajorAxis μ r₀
    IsTwoBodySolution3D μ
      (fun t ↦ perifocalPosition μ h 0 p q (n * t))
      (fun t ↦ perifocalVelocity μ h 0 p q (n * t)) Set.univ := by
  dsimp
  set h := Real.sqrt (μ * r₀)
  set n := meanMotionFromSemiMajorAxis μ r₀
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (mul_pos hμ hr₀)
  have hr_eq : ∀ θ : ℝ, conicRadius μ h 0 θ = r₀ := by
    intro θ
    rw [conicRadius_apply, zero_mul, add_zero, div_one, Real.sq_sqrt (le_of_lt (mul_pos hμ hr₀)),
      mul_div_cancel_left₀ r₀ (ne_of_gt hμ)]
  have hrate : h / r₀ ^ 2 = n := by
    rw [show n = meanMotionFromSemiMajorAxis μ r₀ from rfl, meanMotionFromSemiMajorAxis_def]
    have hpos : 0 ≤ h / r₀ ^ 2 := by positivity
    have hsq : (h / r₀ ^ 2) ^ 2 = μ / r₀ ^ 3 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt (mul_pos hμ hr₀))]
      field_simp [ne_of_gt hr₀]
    rw [← Real.sqrt_sq hpos, hsq]
  apply isTwoBodySolution3D_perifocal hμ (ne_of_gt hh_pos) hf
  · intro t _
    simp
  · intro t _
    rw [hr_eq, hrate]
    simpa [mul_one] using (hasDerivAt_id t).const_mul n

/-- Strict monotonicity, single-period bound, and Kepler wrap equations for the four Table 3
Low Lunar Orbit observation times `lloTimes` (`main.tex:488–491`). -/
private lemma lloTimes_properties :
    let n := meanMotionFromSemiMajorAxis lunarGravParam lloSemiMajorAxis
    let k : Fin 4 → Fin 4 → ℤ := fun _ j ↦ if j = 3 then 1 else 0
    0 < n ∧
      StrictMono lloTimes ∧
      (∀ i j : Fin 4, i < j → lloTimes j - lloTimes i < 2 * Real.pi / n) ∧
      (∀ i j : Fin 4, i < j →
        n * (lloTimes j - lloTimes i) =
          2 * Real.pi * (k i j : ℝ) +
            keplerMeanAnomaly lloEccentricity
              (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies j)) -
            keplerMeanAnomaly lloEccentricity
              (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies i))) := by
  dsimp
  set n := meanMotionFromSemiMajorAxis lunarGravParam lloSemiMajorAxis
  have hμ : 0 < lunarGravParam := by unfold lunarGravParam; norm_num
  have ha : 0 < lloSemiMajorAxis := by unfold lloSemiMajorAxis; norm_num
  have he0 : 0 < lloEccentricity := by unfold lloEccentricity; norm_num
  have he1 : lloEccentricity < 1 := by unfold lloEccentricity; norm_num
  have habs : |lloEccentricity| < 1 := abs_lt.mpr ⟨by linarith, he1⟩
  have h1e : 0 < 1 - lloEccentricity ^ 2 := by unfold lloEccentricity; norm_num
  have hn_pos : 0 < n := by
    rw [show n = meanMotionFromSemiMajorAxis lunarGravParam lloSemiMajorAxis from rfl,
      meanMotionFromSemiMajorAxis_def]
    exact Real.sqrt_pos.mpr (div_pos hμ (pow_pos ha 3))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hE_mono := eccAnomalyFromTrue_strictMonoOn_Ioo habs
  have hM_mono := keplerMeanAnomaly_strictMono habs
  have hE0_pos : 0 < eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies 0) := by
    have h0_mem : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith, hpi⟩
    have hθ0_mem : lloTrueAnomalies 0 ∈ Ioo (-Real.pi) Real.pi := by
      rw [lloTrueAnomalies_0]
      exact ⟨by linarith, by linarith⟩
    have hlt := hE_mono h0_mem hθ0_mem (by rw [lloTrueAnomalies_0]; linarith)
    have hE0 : eccAnomalyFromTrue lloEccentricity 0 = 0 := by
      rw [eccAnomalyFromTrue_def, Real.sin_zero, mul_zero, Real.cos_zero,
        Real.arctan2_eq_zero_iff]
      exact ⟨by linarith, rfl⟩
    rwa [hE0] at hlt
  have hM0_pos :
      0 < keplerMeanAnomaly lloEccentricity
        (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies 0)) := by
    have h0 : keplerMeanAnomaly lloEccentricity 0 = 0 := by simp [keplerMeanAnomaly_apply]
    rw [← h0]
    exact hM_mono hE0_pos
  have hM01 :
      keplerMeanAnomaly lloEccentricity (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies 0)) <
        keplerMeanAnomaly lloEccentricity
          (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies 1)) := by
    apply hM_mono
    apply hE_mono
    · rw [lloTrueAnomalies_0]; exact ⟨by linarith, by linarith⟩
    · rw [lloTrueAnomalies_1]; exact ⟨by linarith, by linarith⟩
    · rw [lloTrueAnomalies_0, lloTrueAnomalies_1]; linarith
  have hM12 :
      keplerMeanAnomaly lloEccentricity (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies 1)) <
        keplerMeanAnomaly lloEccentricity
          (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies 2)) := by
    apply hM_mono
    apply hE_mono
    · rw [lloTrueAnomalies_1]; exact ⟨by linarith, by linarith⟩
    · rw [lloTrueAnomalies_2]; exact ⟨by linarith, by linarith⟩
    · rw [lloTrueAnomalies_1, lloTrueAnomalies_2]; linarith
  have hM2_le :
      keplerMeanAnomaly lloEccentricity
          (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies 2)) ≤
        Real.pi :=
    (keplerMeanAnomaly_mem_Ioc habs
      (by rw [eccAnomalyFromTrue_def]; exact Real.arctan2_mem_Ioc _ _)).2
  have hM3_mem :
      keplerMeanAnomaly lloEccentricity
          (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies 3)) ∈
        Ioo (-Real.pi) 0 := by
    have hE3_neg : eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies 3) < 0 := by
      rw [eccAnomalyFromTrue_def, ← not_le, Real.arctan2_nonneg_iff]
      have hsin_neg : Real.sin (lloTrueAnomalies 3) < 0 := by
        have hval : lloTrueAnomalies 3 = 55 * Real.pi / 180 + Real.pi := by
          rw [lloTrueAnomalies_3]
          ring
        rw [hval, Real.sin_add_pi]
        have hpos : 0 < Real.sin (55 * Real.pi / 180) :=
          Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        linarith
      have hprod : Real.sqrt (1 - lloEccentricity ^ 2) * Real.sin (lloTrueAnomalies 3) < 0 :=
        mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr h1e) hsin_neg
      linarith
    have hM3_neg :
        keplerMeanAnomaly lloEccentricity
            (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies 3)) < 0 := by
      have h0 : keplerMeanAnomaly lloEccentricity 0 = 0 := by simp [keplerMeanAnomaly_apply]
      rw [← h0]
      exact hM_mono hE3_neg
    exact ⟨(keplerMeanAnomaly_mem_Ioc habs
      (by rw [eccAnomalyFromTrue_def]; exact Real.arctan2_mem_Ioc _ _)).1, hM3_neg⟩
  have hU_mono : StrictMono lloMeanAnomalyUnwrapped := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk, Nat.reduceLT] at hij
    · simp only [lloMeanAnomalyUnwrapped, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      exact hM01
    · simp only [lloMeanAnomalyUnwrapped, Fin.zero_eta, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      exact lt_trans hM01 hM12
    · simp only [lloMeanAnomalyUnwrapped, Fin.zero_eta, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      linarith [hM3_mem.1]
    · simp only [lloMeanAnomalyUnwrapped, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      exact hM12
    · simp only [lloMeanAnomalyUnwrapped, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      linarith [hM3_mem.1]
    · simp only [lloMeanAnomalyUnwrapped, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      linarith [hM3_mem.1]
  have ht_mono : StrictMono lloTimes := fun i j hij ↦
    div_lt_div_of_pos_right (hU_mono hij) hn_pos
  have ht_period : ∀ i j : Fin 4, i < j → lloTimes j - lloTimes i < 2 * Real.pi / n := by
    intro i j hij
    rw [lloTimes, lloTimes, ← sub_div]
    apply div_lt_div_of_pos_right _ hn_pos
    have hUi_pos : 0 < lloMeanAnomalyUnwrapped i := by
      fin_cases i
      · simpa [lloMeanAnomalyUnwrapped] using hM0_pos
      · simpa [lloMeanAnomalyUnwrapped] using lt_trans hM0_pos hM01
      · simpa [lloMeanAnomalyUnwrapped] using lt_trans (lt_trans hM0_pos hM01) hM12
      · simp only [lloMeanAnomalyUnwrapped, Fin.reduceFinMk, ↓reduceIte]
        linarith [hM3_mem.1]
    have hUj_lt : lloMeanAnomalyUnwrapped j < 2 * Real.pi := by
      fin_cases j
      · simpa [lloMeanAnomalyUnwrapped] using lt_of_lt_of_le (lt_trans hM01 hM12)
          (by linarith [hM2_le])
      · simpa [lloMeanAnomalyUnwrapped] using lt_of_lt_of_le hM12 (by linarith [hM2_le])
      · simpa [lloMeanAnomalyUnwrapped] using lt_of_le_of_lt hM2_le (by linarith)
      · simp only [lloMeanAnomalyUnwrapped, Fin.reduceFinMk, ↓reduceIte]
        linarith [hM3_mem.2]
    linarith
  have hkepler : ∀ i j : Fin 4, i < j →
      n * (lloTimes j - lloTimes i) =
        2 * Real.pi * ((if j = 3 then (1 : ℤ) else 0 : ℤ) : ℝ) +
          keplerMeanAnomaly lloEccentricity
            (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies j)) -
          keplerMeanAnomaly lloEccentricity
            (eccAnomalyFromTrue lloEccentricity (lloTrueAnomalies i)) := by
    intro i j hij
    rw [lloTimes, lloTimes, ← sub_div, mul_div_cancel₀ _ (ne_of_gt hn_pos)]
    have hi_ne3 : i ≠ 3 := by
      intro h3
      subst h3
      exact absurd hij (by omega)
    fin_cases j
    · exact absurd hij (Fin.not_lt_zero i)
    · simp [lloMeanAnomalyUnwrapped, hi_ne3]
    · simp [lloMeanAnomalyUnwrapped, hi_ne3]
    · simp [lloMeanAnomalyUnwrapped, hi_ne3]
  exact ⟨hn_pos, ht_mono, ht_period, hkepler⟩

/-- **Intended-Domain Joint Non-Vacuity Theorem on the Section 4 Low Lunar Orbit**
(`main.tex:434–545`, Tables 1–4): the Low Lunar Orbit of Table 1 ($a = 2173.4\text{ km}$,
$e = 0.15 > e_{\min} = 0.001$, $i = 65^\circ$, $\Omega = 70^\circ$, $\omega = 20^\circ$) with its
four unit heading observations $\{\mathbf{s}_i\}_{i=1}^4$ at true anomalies
$(5^\circ, 70^\circ, 140^\circ, 235^\circ)$ and exact Kepler times `lloTimes` from Table 3 jointly
satisfies every hypothesis of the orbital hodograph, 1D orbital-plane null-space uniqueness,
intermediate $\mathrm{SO}(3)$ basis, and end-to-end zero-noise IOD recovery theorems
(`exactZeroNoise_iod_recovery`), yielding `tofResidualVec6 ... xStar = 0` and exact recovery of
$(R, \mathbf{c}, \hat{\mathbf{p}}, \hat{\mathbf{q}}, h, e, a)$. -/
theorem lowLunarOrbit_iod_nonvacuity :
    let p := eulerPerifocalP lloRAAN lloInclination lloArgPeriapsis
    let q := eulerPerifocalQ lloRAAN lloInclination lloArgPeriapsis
    let w := eulerPerifocalW lloRAAN lloInclination
    let v := fun i : Fin 4 ↦
      perifocalVelocity lunarGravParam lloAngularMomentum lloEccentricity p q (lloTrueAnomalies i)
    let s := fun i : Fin 4 ↦ ‖v i‖⁻¹ • v i
    let a := intermediateBasisA (s 0) w
    let b := intermediateBasisB (s 0) w
    let R := hodographRadius lunarGravParam lloAngularMomentum
    let c := hodographCenter lunarGravParam lloAngularMomentum lloEccentricity q
    let c' := toIntermediateFrame a b w c
    let xStar := hodographParamVec R (c' 0) (c' 1)
    let s' := fun i : Fin 4 ↦ toIntermediateFrame a b w (s i)
    0 < lunarGravParam ∧
      0 < lloAngularMomentum ∧
      0 ≤ defaultEccMin ∧
      defaultEccMin < lloEccentricity ∧
      lloEccentricity < 1 ∧
      IsRightHandedFrame3 p q w ∧
      (∀ i : Fin 4, IsHeadingVector (s i) (v i)) ∧
      fourHeadingMatrix s *ᵥ w = 0 ∧
      (∀ u : Vec3, ‖u‖ = 1 → (fourHeadingMatrix s *ᵥ u = 0 ↔ u = w ∨ u = -w)) ∧
      IsRightHandedFrame3 a b w ∧
      frameRotationMatrix a b w ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      StrictMono lloTimes ∧
      tofResidualVec6 (singlePeriodTimeOfFlight (predictedMeanAnomaly defaultEccMin
          intermediateNormal) lunarGravParam) lloTimes s' xStar = 0 ∧
      recoveredHodographRadius xStar = R ∧
      recoveredHodographCenter a b xStar = c ∧
      recoveredPerifocalQ (recoveredHodographCenter a b xStar) = q ∧
      recoveredPerifocalP (recoveredHodographCenter a b xStar) w = p ∧
      angMomFromHodograph lunarGravParam (recoveredHodographRadius xStar) = lloAngularMomentum ∧
      eccFromHodograph (recoveredHodographRadius xStar)
        (recoveredHodographCenter a b xStar) = lloEccentricity ∧
      semiMajorAxisFromHodograph lunarGravParam (recoveredHodographRadius xStar)
        (recoveredHodographCenter a b xStar) = lloSemiMajorAxis := by
  dsimp
  set p := eulerPerifocalP lloRAAN lloInclination lloArgPeriapsis
  set q := eulerPerifocalQ lloRAAN lloInclination lloArgPeriapsis
  set w := eulerPerifocalW lloRAAN lloInclination
  set v := fun i : Fin 4 ↦
    perifocalVelocity lunarGravParam lloAngularMomentum lloEccentricity p q (lloTrueAnomalies i)
  set s := fun i : Fin 4 ↦ ‖v i‖⁻¹ • v i
  set a := intermediateBasisA (s 0) w
  set b := intermediateBasisB (s 0) w
  set R := hodographRadius lunarGravParam lloAngularMomentum
  set c := hodographCenter lunarGravParam lloAngularMomentum lloEccentricity q
  set c' := toIntermediateFrame a b w c
  set xStar := hodographParamVec R (c' 0) (c' 1)
  set s' := fun i : Fin 4 ↦ toIntermediateFrame a b w (s i)
  have hμ : 0 < lunarGravParam := by unfold lunarGravParam; norm_num
  have ha_pos : 0 < lloSemiMajorAxis := by unfold lloSemiMajorAxis; norm_num
  have heMin : 0 ≤ defaultEccMin := by unfold defaultEccMin; norm_num
  have he0 : defaultEccMin < lloEccentricity := by
    unfold defaultEccMin lloEccentricity; norm_num
  have he_pos : 0 < lloEccentricity := lt_of_le_of_lt heMin he0
  have he1 : lloEccentricity < 1 := by unfold lloEccentricity; norm_num
  have h1e : 0 < 1 - lloEccentricity ^ 2 := by unfold lloEccentricity; norm_num
  have hh : 0 < lloAngularMomentum := by
    unfold lloAngularMomentum
    exact Real.sqrt_pos.mpr (mul_pos (mul_pos hμ ha_pos) h1e)
  have hfp : IsRightHandedFrame3 p q w :=
    eulerPerifocal_isRightHandedFrame3 lloRAAN lloInclination lloArgPeriapsis
  have hR_pos : 0 < R := by
    rw [show R = hodographRadius lunarGravParam lloAngularMomentum from rfl, hodographRadius_apply]
    exact div_pos hμ hh
  have hv_ne : ∀ i : Fin 4, v i ≠ 0 := by
    intro i
    have hdist := norm_perifocalVelocity_sub_hodographCenter (e := lloEccentricity) hfp
      (le_of_lt hR_pos) (lloTrueAnomalies i)
    have hnorm_c : ‖c‖ = R * lloEccentricity :=
      norm_hodographCenter hfp.norm_n (le_of_lt hR_pos) (le_of_lt he_pos)
    intro hv0
    have h1 : ‖v i - c‖ = ‖c‖ := by rw [hv0, zero_sub, norm_neg]
    rw [hdist, hnorm_c] at h1
    nlinarith
  have hs : ∀ i : Fin 4, IsHeadingVector (s i) (v i) := fun i ↦
    isHeadingVector_unit (v i) (hv_ne i)
  have hs_scale : ∀ i : Fin 4, IsScaleProportional (s i) (v i) := fun i ↦
    (hs i).isScaleProportional
  have hnull : fourHeadingMatrix s *ᵥ w = 0 :=
    fourHeadingMatrix_mulVec_orbitNormal hfp lloTrueAnomalies s hs_scale
  have hs_plane : ∀ i : Fin 4, ⟪w, s i⟫_ℝ = 0 := fun i ↦ by
    rw [real_inner_comm]
    exact inner_heading_orbitNormal_eq_zero hfp (lloTrueAnomalies i) (hs_scale i)
  have hnc : ∃ i j : Fin 4, cross3 (s i) (s j) ≠ 0 := by
    refine ⟨0, 1, ?_⟩
    have hR_eq : lunarGravParam / lloAngularMomentum = R := (hodographRadius_apply _ _).symm
    have hcross_v :
        cross3 (v 0) (v 1) =
          (R ^ 2 * (Real.sin (lloTrueAnomalies 1 - lloTrueAnomalies 0) +
            lloEccentricity * (Real.sin (lloTrueAnomalies 1) -
              Real.sin (lloTrueAnomalies 0)))) • w := by
      simp only [v, perifocalVelocity_def, hR_eq]
      simp only [cross3_smul_left, cross3_smul_right, cross3_add_left, cross3_add_right,
        cross3_self, hfp.cross3_t_n, hfp.cross3_n_t, smul_zero, add_zero, zero_add, smul_neg,
        smul_smul, ← neg_smul, ← add_smul]
      congr 1
      rw [Real.sin_sub]
      ring
    have hsin_diff : 0 < Real.sin (lloTrueAnomalies 1 - lloTrueAnomalies 0) := by
      have hsub : lloTrueAnomalies 1 - lloTrueAnomalies 0 = 65 * Real.pi / 180 := by
        rw [lloTrueAnomalies_0, lloTrueAnomalies_1]
        ring
      rw [hsub]
      exact Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_inc : Real.sin (lloTrueAnomalies 0) < Real.sin (lloTrueAnomalies 1) := by
      apply Real.strictMonoOn_sin
      · rw [lloTrueAnomalies_0]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [lloTrueAnomalies_1]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [lloTrueAnomalies_0, lloTrueAnomalies_1]; linarith [Real.pi_pos]
    have hcoef_pos :
        0 < R ^ 2 * (Real.sin (lloTrueAnomalies 1 - lloTrueAnomalies 0) +
          lloEccentricity * (Real.sin (lloTrueAnomalies 1) - Real.sin (lloTrueAnomalies 0))) := by
      have h2 : 0 < lloEccentricity * (Real.sin (lloTrueAnomalies 1) -
          Real.sin (lloTrueAnomalies 0)) := mul_pos he_pos (sub_pos.mpr hsin_inc)
      exact mul_pos (sq_pos_of_pos hR_pos) (by linarith)
    have hcv_ne : cross3 (v 0) (v 1) ≠ 0 := by
      rw [hcross_v]
      intro h0
      have hw0 : w = 0 := (smul_eq_zero.mp h0).resolve_left (ne_of_gt hcoef_pos)
      have hwn := hfp.norm_b
      rw [hw0, norm_zero] at hwn
      norm_num at hwn
    simp only [s, cross3_smul_left, cross3_smul_right]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hv_ne 1)))
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hv_ne 0))) hcv_ne)
  have huniq : ∀ u : Vec3, ‖u‖ = 1 → (fourHeadingMatrix s *ᵥ u = 0 ↔ u = w ∨ u = -w) :=
    fun u hu ↦ unit_mem_nullSpace_headingObservationMatrix_iff hfp hs_plane hnc hu
  have hs0_ne : s 0 ≠ 0 :=
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hv_ne 0))) (hv_ne 0)
  have hs0_orth : ⟪s 0, w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hs_plane 0
  have hfa : IsRightHandedFrame3 a b w :=
    intermediateBasis_isRightHandedFrame3 hfp.norm_b hs0_orth hs0_ne
  have hSO3 : frameRotationMatrix a b w ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    frameRotationMatrix_mem_SO3 hfa
  have ha_eq : semiMajorAxisFromElements lunarGravParam lloAngularMomentum lloEccentricity =
      lloSemiMajorAxis := by
    rw [semiMajorAxisFromElements_def, lloAngularMomentum,
      Real.sq_sqrt (le_of_lt (mul_pos (mul_pos hμ ha_pos) h1e))]
    field_simp [ne_of_gt hμ, ne_of_gt h1e]
  have hn_eq :
      meanMotionFromHodograph lunarGravParam R c =
        meanMotionFromSemiMajorAxis lunarGravParam lloSemiMajorAxis := by
    have hrec_he := hodographToElements_left_inv hμ hh (le_of_lt he_pos) hfp.norm_n
    have hrec_a : semiMajorAxisFromHodograph lunarGravParam R c = lloSemiMajorAxis := by
      have hchain := semiMajorAxis_chain (ne_of_gt hμ) (ne_of_gt hR_pos) c
      rw [← hchain.2, ← hchain.1, hrec_he.1, hrec_he.2, ha_eq]
    have hRc_nonneg : 0 ≤ R ^ 2 - ⟪c, c⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq,
        norm_hodographCenter hfp.norm_n (le_of_lt hR_pos) (le_of_lt he_pos)]
      nlinarith [sq_pos_of_pos hR_pos]
    rw [← meanMotion_eq_hodograph hμ hRc_nonneg, hrec_a]
  obtain ⟨_, ht_mono, ht_period, hkepler⟩ := lloTimes_properties
  have hiod := exactZeroNoise_iod_recovery hμ hh heMin he0 he1 hfp hfa lloTrueAnomalies lloTimes s
    (fun _ j ↦ if j = 3 then 1 else 0) hs ht_mono
    (fun i j hij ↦ by rw [hn_eq]; exact ht_period i j hij)
    (fun i j hij ↦ by rw [hn_eq]; exact hkepler i j hij)
  rcases hiod with ⟨hres, hrec_R, hrec_c, hrec_q, hrec_p, hrec_h, hrec_e, hrec_a⟩
  rw [ha_eq] at hrec_a
  exact ⟨hμ, hh, heMin, he0, he1, hfp, hs, hnull, huniq, hfa, hSO3, ht_mono, hres, hrec_R, hrec_c,
    hrec_q, hrec_p, hrec_h, hrec_e, hrec_a⟩

/-- **Joint Non-Vacuity of $C^\infty$ Time-of-Flight Smoothness and
$\mathcal{O}(\|\delta\mathbf{x}\|^2)$ Taylor Remainder on the Section 4 Low Lunar Orbit**
(`main.tex:386–411, 434–545`, Equations 37 and 39, Tables 1–4): at the true Low Lunar Orbit
hodograph parameter vector $\mathbf{x}^*$ and the four Table 2–3 heading observations
$(5^\circ, 70^\circ, 140^\circ, 235^\circ)$, `predictedTimeOfFlight` is $C^\infty$ (in
particular $C^2$), satisfies the $\mathcal{O}(\|\delta\mathbf{x}\|^2)$ Taylor remainder bound of
Equation (37) for every pair $(i, j)$ and wrap count $k \in \mathbb{Z}$, and the 6-pair
Levenberg–Marquardt normal equations admit a unique step for every damping $\lambda > 0$. -/
theorem lowLunarOrbit_tof_contDiff_and_taylor :
    let p := eulerPerifocalP lloRAAN lloInclination lloArgPeriapsis
    let q := eulerPerifocalQ lloRAAN lloInclination lloArgPeriapsis
    let w := eulerPerifocalW lloRAAN lloInclination
    let v := fun i : Fin 4 ↦
      perifocalVelocity lunarGravParam lloAngularMomentum lloEccentricity p q (lloTrueAnomalies i)
    let s := fun i : Fin 4 ↦ ‖v i‖⁻¹ • v i
    let a := intermediateBasisA (s 0) w
    let b := intermediateBasisB (s 0) w
    let R := hodographRadius lunarGravParam lloAngularMomentum
    let c := hodographCenter lunarGravParam lloAngularMomentum lloEccentricity q
    let c' := toIntermediateFrame a b w c
    let xStar := hodographParamVec R (c' 0) (c' 1)
    let s' := fun i : Fin 4 ↦ toIntermediateFrame a b w (s i)
    (∀ i j : Fin 4, ∀ k : ℤ, ∀ n : WithTop ℕ∞,
        ContDiffAt ℝ n
          (fun x ↦ predictedTimeOfFlight defaultEccMin lunarGravParam intermediateNormal x
            (s' i) (s' j) k) xStar) ∧
      (∀ i j : Fin 4, ∀ k : ℤ,
        (fun δx : Vec3 ↦
            predictedTimeOfFlight defaultEccMin lunarGravParam intermediateNormal (xStar + δx)
              (s' i) (s' j) k -
            tofLinearApprox
              (fun x ↦ predictedTimeOfFlight defaultEccMin lunarGravParam intermediateNormal x
                (s' i) (s' j) k) xStar δx)
          =O[nhds 0] (fun δx : Vec3 ↦ ‖δx‖ ^ 2)) ∧
      (∀ (damping : ℝ), 0 < damping →
        ∃! δx : Vec3, IsLevenbergMarquardtStep
          (tofJacobianMatrix6
            (singlePeriodTimeOfFlight (predictedMeanAnomaly defaultEccMin intermediateNormal)
              lunarGravParam) s' xStar)
          (tofResidualVec6
            (singlePeriodTimeOfFlight (predictedMeanAnomaly defaultEccMin intermediateNormal)
              lunarGravParam) lloTimes s' xStar)
          damping δx) := by
  dsimp
  set p := eulerPerifocalP lloRAAN lloInclination lloArgPeriapsis
  set q := eulerPerifocalQ lloRAAN lloInclination lloArgPeriapsis
  set w := eulerPerifocalW lloRAAN lloInclination
  set v := fun i : Fin 4 ↦
    perifocalVelocity lunarGravParam lloAngularMomentum lloEccentricity p q (lloTrueAnomalies i)
  set s := fun i : Fin 4 ↦ ‖v i‖⁻¹ • v i
  set a := intermediateBasisA (s 0) w
  set b := intermediateBasisB (s 0) w
  set R := hodographRadius lunarGravParam lloAngularMomentum
  set c := hodographCenter lunarGravParam lloAngularMomentum lloEccentricity q
  set c' := toIntermediateFrame a b w c
  set xStar := hodographParamVec R (c' 0) (c' 1)
  set s' := fun i : Fin 4 ↦ toIntermediateFrame a b w (s i)
  have hμ : 0 < lunarGravParam := by unfold lunarGravParam; norm_num
  have ha_pos : 0 < lloSemiMajorAxis := by unfold lloSemiMajorAxis; norm_num
  have heMin : 0 ≤ defaultEccMin := by unfold defaultEccMin; norm_num
  have he0 : defaultEccMin < lloEccentricity := by
    unfold defaultEccMin lloEccentricity; norm_num
  have he_pos : 0 < lloEccentricity := lt_of_le_of_lt heMin he0
  have he1 : lloEccentricity < 1 := by unfold lloEccentricity; norm_num
  have h1e : 0 < 1 - lloEccentricity ^ 2 := by unfold lloEccentricity; norm_num
  have hh : 0 < lloAngularMomentum := by
    unfold lloAngularMomentum
    exact Real.sqrt_pos.mpr (mul_pos (mul_pos hμ ha_pos) h1e)
  have hfp : IsRightHandedFrame3 p q w :=
    eulerPerifocal_isRightHandedFrame3 lloRAAN lloInclination lloArgPeriapsis
  have hR_pos : 0 < R := by
    rw [show R = hodographRadius lunarGravParam lloAngularMomentum from rfl, hodographRadius_apply]
    exact div_pos hμ hh
  have hv_ne : ∀ i : Fin 4, v i ≠ 0 := by
    intro i
    have hdist := norm_perifocalVelocity_sub_hodographCenter (e := lloEccentricity) hfp
      (le_of_lt hR_pos) (lloTrueAnomalies i)
    have hnorm_c : ‖c‖ = R * lloEccentricity :=
      norm_hodographCenter hfp.norm_n (le_of_lt hR_pos) (le_of_lt he_pos)
    intro hv0
    have h1 : ‖v i - c‖ = ‖c‖ := by rw [hv0, zero_sub, norm_neg]
    rw [hdist, hnorm_c] at h1
    nlinarith
  have hs : ∀ i : Fin 4, IsHeadingVector (s i) (v i) := fun i ↦
    isHeadingVector_unit (v i) (hv_ne i)
  have hs_plane : ∀ i : Fin 4, ⟪w, s i⟫_ℝ = 0 := fun i ↦ by
    rw [real_inner_comm]
    exact inner_heading_orbitNormal_eq_zero hfp (lloTrueAnomalies i) (hs i).isScaleProportional
  have hs0_ne : s 0 ≠ 0 :=
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hv_ne 0))) (hv_ne 0)
  have hs0_orth : ⟪s 0, w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hs_plane 0
  have hfa : IsRightHandedFrame3 a b w :=
    intermediateBasis_isRightHandedFrame3 hfp.norm_b hs0_orth hs0_ne
  have hx₀ : 0 < xStar 0 := by simpa [xStar] using hR_pos
  have hc_orth : ⟪w, c⟫_ℝ = 0 := (inner_w_hodographCenter_and_velocity hfp 0).1
  have hcp : paramCenterPrime xStar = c' := paramCenterPrime_hodographParamVec hc_orth R
  have hnorm_c' : ‖c'‖ = R * lloEccentricity := by
    rw [norm_toIntermediateFrame hfa, norm_hodographCenter hfp.norm_n (le_of_lt hR_pos)
      (le_of_lt he_pos)]
  have hRc : ⟪paramCenterPrime xStar, paramCenterPrime xStar⟫_ℝ < xStar 0 ^ 2 := by
    rw [hcp, real_inner_self_eq_norm_sq, hnorm_c', hodographParamVec_zero]
    nlinarith [sq_pos_of_pos hR_pos]
  have hc_ne : paramCenterPrime xStar ≠ 0 := by
    rw [hcp, ← norm_ne_zero_iff, hnorm_c']
    exact (mul_pos hR_pos he_pos).ne'
  have he_ne : ‖paramCenterPrime xStar‖ / xStar 0 ≠ defaultEccMin := by
    rw [hcp, hnorm_c', hodographParamVec_zero, mul_div_cancel_left₀ _ hR_pos.ne']
    exact he0.ne'
  have hd'_eq : regularizedRefDir defaultEccMin (xStar 0) (paramCenterPrime xStar) = c' := by
    rw [hcp]
    apply regularizedRefDir_of_gt
    rw [hnorm_c', hodographParamVec_zero, mul_div_cancel_left₀ _ hR_pos.ne']
    exact he0
  have hsin_ne : ∀ i : Fin 4, Real.sin (lloTrueAnomalies i) ≠ 0 := by
    intro i
    fin_cases i
    · change Real.sin (lloTrueAnomalies 0) ≠ 0
      rw [lloTrueAnomalies_0]
      exact (Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    · change Real.sin (lloTrueAnomalies 1) ≠ 0
      rw [lloTrueAnomalies_1]
      exact (Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    · change Real.sin (lloTrueAnomalies 2) ≠ 0
      rw [lloTrueAnomalies_2]
      exact (Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    · change Real.sin (lloTrueAnomalies 3) ≠ 0
      rw [lloTrueAnomalies_3]
      have harg : 235 * Real.pi / 180 = 55 * Real.pi / 180 + Real.pi := by ring
      rw [harg, Real.sin_add_pi]
      have hpos : 0 < Real.sin (55 * Real.pi / 180) :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      linarith
  have hs_ok : ∀ i : Fin 4,
      0 < ⟪regularizedRefDir defaultEccMin (xStar 0) (paramCenterPrime xStar), s' i⟫_ℝ ∨
        ⟪intermediateNormal, cross3
          (regularizedRefDir defaultEccMin (xStar 0) (paramCenterPrime xStar)) (s' i)⟫_ℝ ≠ 0 := by
    intro i
    right
    rw [hd'_eq, inner_intermediateNormal_cross3_toIntermediateFrame hfa c (s i)]
    have hc_eq : c = (R * lloEccentricity) • q := hodographCenter_eq_radius_mul_ecc_smul _ _ _ _
    have hv_eq : v i = R • ((-Real.sin (lloTrueAnomalies i)) • p +
        (lloEccentricity + Real.cos (lloTrueAnomalies i)) • q) := by
      simp only [v, perifocalVelocity_def, R, hodographRadius_apply]
    have hcross_v : ⟪w, cross3 c (v i)⟫_ℝ =
        R ^ 2 * lloEccentricity * Real.sin (lloTrueAnomalies i) := by
      rw [hc_eq, hv_eq]
      simp only [cross3_smul_left, cross3_smul_right, cross3_add_right, hfp.cross3_n_t, cross3_self,
        smul_zero, add_zero, smul_neg, inner_smul_right, inner_neg_right, hfp.inner_b_b]
      ring
    have hcross_s : ⟪w, cross3 c (s i)⟫_ℝ =
        ‖v i‖⁻¹ * (R ^ 2 * lloEccentricity * Real.sin (lloTrueAnomalies i)) := by
      simp only [s, cross3_smul_right, inner_smul_right, hcross_v]
    rw [hcross_s]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hv_ne i)))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hR_pos.ne') he_pos.ne') (hsin_ne i))
  refine ⟨?_, ?_, ?_⟩
  · intro i j k n
    exact contDiffAt_predictedTimeOfFlight hx₀ hRc hc_ne he_ne (hs_ok i) (hs_ok j)
  · intro i j k
    exact predictedTimeOfFlight_taylorRemainder_isBigO hx₀ hRc hc_ne he_ne (hs_ok i) (hs_ok j)
  · intro damping hdamping
    exact existsUnique_isLevenbergMarquardtStep _ _ hdamping

end Papers.arxiv_2210_10120
