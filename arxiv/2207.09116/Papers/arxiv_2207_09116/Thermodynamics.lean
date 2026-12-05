module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.Isentropic

/-!
# Thermodynamics, Characteristic Eigenstructure, and Riemann Invariants

Foundational thermodynamic relations, eigenstructure, Riemann-invariant bijection, and
characteristic matrices for one-dimensional nonhomogeneous isentropic compressible Euler flow
(`arXiv:2207.09116v1`).

## Main declarations

- **Thermodynamics, characteristic speeds, and eigenvectors**:
  `Papers.arxiv_2207_09116.isenSoundSpeed_eq_sqrt_mul_rpow`,
  `Papers.arxiv_2207_09116.isenSoundSpeed_eq_sqrt_isenSoundSpeedSq`,
  `Papers.arxiv_2207_09116.eulerLambda1`,
  `Papers.arxiv_2207_09116.eulerLambda2`,
  `Papers.arxiv_2207_09116.primitiveEulerMatrix`,
  `Papers.arxiv_2207_09116.eulerRightEigenvector1`,
  `Papers.arxiv_2207_09116.eulerRightEigenvector2`,
  `Papers.arxiv_2207_09116.primitiveEulerMatrix_mulVec_rightEigenvector1`,
  `Papers.arxiv_2207_09116.primitiveEulerMatrix_mulVec_rightEigenvector2`,
  `Papers.arxiv_2207_09116.eulerRightEigenvector1_sq_sum`,
  `Papers.arxiv_2207_09116.eulerRightEigenvector2_sq_sum`.
- **Riemann invariants and characteristic matrices**:
  `Papers.arxiv_2207_09116.riemannInvariantR`,
  `Papers.arxiv_2207_09116.riemannInvariantS`,
  `Papers.arxiv_2207_09116.velocityOfRiemann`,
  `Papers.arxiv_2207_09116.soundSpeedOfRiemann`,
  `Papers.arxiv_2207_09116.densityOfRiemann`,
  `Papers.arxiv_2207_09116.riemannInvariantEquiv`,
  `Papers.arxiv_2207_09116.lambda1OfRiemann`,
  `Papers.arxiv_2207_09116.lambda2OfRiemann`,
  `Papers.arxiv_2207_09116.invCharMatrix`,
  `Papers.arxiv_2207_09116.onesMatrix2`,
  `Papers.arxiv_2207_09116.tildeCharMatrix`.

## Source correspondence

Corresponds to Sections 1–2 and the characteristic matrix notation of Sections 3–4 of
`Manuscript1.tex` (`arXiv:2207.09116v1`):
- Pressure law `(1.2)` and supersonic condition `(1.7)`:
  `isenSoundSpeed_eq_sqrt_mul_rpow`, `eulerLambda1`, `eulerLambda2`.
- Section 2, eigenvalues/eigenvectors `(2.1)`, and Riemann invariants `(2.2)`:
  `primitiveEulerMatrix`, `eulerRightEigenvector1`, `eulerRightEigenvector2`,
  `riemannInvariantR`, `riemannInvariantS`, `riemannInvariantEquiv`, `lambda1OfRiemann`,
  `lambda2OfRiemann`.
- Characteristic matrices in `(3.2)` and `(4.3)`:
  `invCharMatrix`, `onesMatrix2`, `tildeCharMatrix`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open CompressibleEuler

/-! ### 1. Thermodynamics, Characteristic Speeds, and Eigenvectors -/

section ThermodynamicsAndEigenstructure

/-- Explicit power-law formula $\sqrt{a\gamma}\,\rho^{(\gamma - 1)/2}$ for `isenSoundSpeed`. -/
theorem isenSoundSpeed_eq_sqrt_mul_rpow (a γ ρ : ℝ) :
    isenSoundSpeed a γ ρ = Real.sqrt (a * γ) * ρ ^ ((γ - 1) / 2) :=
  isenSoundSpeed_def a γ ρ

/-- For nonnegative $a, \gamma, \rho$, `isenSoundSpeed` agrees with $\sqrt{c^2}$. -/
theorem isenSoundSpeed_eq_sqrt_isenSoundSpeedSq {a γ ρ : ℝ}
    (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) :
    isenSoundSpeed a γ ρ = Real.sqrt (isenSoundSpeedSq a γ ρ) := by
  have hnn : 0 ≤ isenSoundSpeed a γ ρ := by
    rw [isenSoundSpeed_def]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hρ _)
  rw [← isenSoundSpeed_sq (mul_nonneg ha hγ) hρ, Real.sqrt_sq hnn]

/-- Slow acoustic characteristic speed $\lambda_1 = u - c(\rho)$. -/
def eulerLambda1 (a γ ρ u : ℝ) : ℝ := u - isenSoundSpeed a γ ρ

theorem eulerLambda1_def (a γ ρ u : ℝ) : eulerLambda1 a γ ρ u = u - isenSoundSpeed a γ ρ := rfl

/-- Fast acoustic characteristic speed $\lambda_2 = u + c(\rho)$. -/
def eulerLambda2 (a γ ρ u : ℝ) : ℝ := u + isenSoundSpeed a γ ρ

theorem eulerLambda2_def (a γ ρ u : ℝ) : eulerLambda2 a γ ρ u = u + isenSoundSpeed a γ ρ := rfl

@[simp, grind =]
theorem eulerLambda1_add_eulerLambda2 (a γ ρ u : ℝ) :
    eulerLambda1 a γ ρ u + eulerLambda2 a γ ρ u = 2 * u := by
  rw [eulerLambda1_def, eulerLambda2_def]; ring

@[simp, grind =]
theorem eulerLambda2_sub_eulerLambda1 (a γ ρ u : ℝ) :
    eulerLambda2 a γ ρ u - eulerLambda1 a γ ρ u = 2 * isenSoundSpeed a γ ρ := by
  rw [eulerLambda1_def, eulerLambda2_def]; ring

/-- Strict hyperbolicity $\lambda_1 < \lambda_2$ for $a > 0$, $\gamma > 0$, and $\rho > 0$. -/
theorem eulerLambda1_lt_eulerLambda2 {a γ ρ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hρ : 0 < ρ) (u : ℝ) :
    eulerLambda1 a γ ρ u < eulerLambda2 a γ ρ u := by
  have hc := isenSoundSpeed_pos ha hγ hρ
  rw [eulerLambda1_def, eulerLambda2_def]; linarith

@[simp, grind =]
theorem eulerLambda1_pos_iff (a γ ρ u : ℝ) :
    0 < eulerLambda1 a γ ρ u ↔ isenSoundSpeed a γ ρ < u := by
  rw [eulerLambda1_def, sub_pos]

/-- The $2 \times 2$ quasilinear matrix of the 1D isentropic Euler system in $(\rho, u)$. -/
def primitiveEulerMatrix (a γ ρ u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then u else ρ)
    else (if j = 0 then isenSoundSpeed a γ ρ ^ 2 / ρ else u)

theorem primitiveEulerMatrix_def (a γ ρ u : ℝ) :
    primitiveEulerMatrix a γ ρ u =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then u else ρ)
        else (if j = 0 then isenSoundSpeed a γ ρ ^ 2 / ρ else u) := rfl

@[simp, grind =]
theorem primitiveEulerMatrix_zero_zero (a γ ρ u : ℝ) : primitiveEulerMatrix a γ ρ u 0 0 = u := rfl

@[simp, grind =]
theorem primitiveEulerMatrix_zero_one (a γ ρ u : ℝ) : primitiveEulerMatrix a γ ρ u 0 1 = ρ := rfl

@[simp, grind =]
theorem primitiveEulerMatrix_one_zero (a γ ρ u : ℝ) :
    primitiveEulerMatrix a γ ρ u 1 0 = isenSoundSpeed a γ ρ ^ 2 / ρ := rfl

@[simp, grind =]
theorem primitiveEulerMatrix_one_one (a γ ρ u : ℝ) : primitiveEulerMatrix a γ ρ u 1 1 = u := rfl

/-- Normalized right eigenvector $(\rho^2 + c^2)^{-1/2}(\rho, -c)^T$ for $\lambda_1$. -/
def eulerRightEigenvector1 (a γ ρ : ℝ) : Fin 2 → ℝ :=
  fun i ↦ (1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) *
    if i = 0 then ρ else -isenSoundSpeed a γ ρ

theorem eulerRightEigenvector1_def (a γ ρ : ℝ) (i : Fin 2) :
    eulerRightEigenvector1 a γ ρ i =
      (1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) *
        if i = 0 then ρ else -isenSoundSpeed a γ ρ := rfl

@[simp, grind =]
theorem eulerRightEigenvector1_zero (a γ ρ : ℝ) :
    eulerRightEigenvector1 a γ ρ 0 =
      (1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) * ρ := rfl

@[simp, grind =]
theorem eulerRightEigenvector1_one (a γ ρ : ℝ) :
    eulerRightEigenvector1 a γ ρ 1 =
      (1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) * (-isenSoundSpeed a γ ρ) := rfl

/-- Normalized right eigenvector $(\rho^2 + c^2)^{-1/2}(\rho, c)^T$ for $\lambda_2$. -/
def eulerRightEigenvector2 (a γ ρ : ℝ) : Fin 2 → ℝ :=
  fun i ↦ (1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) *
    if i = 0 then ρ else isenSoundSpeed a γ ρ

theorem eulerRightEigenvector2_def (a γ ρ : ℝ) (i : Fin 2) :
    eulerRightEigenvector2 a γ ρ i =
      (1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) *
        if i = 0 then ρ else isenSoundSpeed a γ ρ := rfl

@[simp, grind =]
theorem eulerRightEigenvector2_zero (a γ ρ : ℝ) :
    eulerRightEigenvector2 a γ ρ 0 =
      (1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) * ρ := rfl

@[simp, grind =]
theorem eulerRightEigenvector2_one (a γ ρ : ℝ) :
    eulerRightEigenvector2 a γ ρ 1 =
      (1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) * isenSoundSpeed a γ ρ := rfl

/-- Right eigenpair identity $B(\rho, u)\vec{r}_1 = \lambda_1 \vec{r}_1$ for $\rho > 0$. -/
theorem primitiveEulerMatrix_mulVec_rightEigenvector1 {a γ ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    (primitiveEulerMatrix a γ ρ u).mulVec (eulerRightEigenvector1 a γ ρ) =
      eulerLambda1 a γ ρ u • eulerRightEigenvector1 a γ ρ := by
  ext i; fin_cases i
  · simp [Matrix.mulVec, eulerLambda1_def]; ring
  · simp [Matrix.mulVec, eulerLambda1_def]; field_simp [hρ.ne']; ring

/-- Right eigenpair identity $B(\rho, u)\vec{r}_2 = \lambda_2 \vec{r}_2$ for $\rho > 0$. -/
theorem primitiveEulerMatrix_mulVec_rightEigenvector2 {a γ ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    (primitiveEulerMatrix a γ ρ u).mulVec (eulerRightEigenvector2 a γ ρ) =
      eulerLambda2 a γ ρ u • eulerRightEigenvector2 a γ ρ := by
  ext i; fin_cases i
  · simp [Matrix.mulVec, eulerLambda2_def]; ring
  · simp [Matrix.mulVec, eulerLambda2_def]; field_simp [hρ.ne']; ring

/-- Unit Euclidean norm $\sum_i (\vec{r}_1)_i^2 = 1$ for $\rho > 0$. -/
theorem eulerRightEigenvector1_sq_sum {a γ ρ : ℝ} (hρ : 0 < ρ) :
    ∑ i : Fin 2, eulerRightEigenvector1 a γ ρ i ^ 2 = 1 := by
  have hpos : 0 < ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hρ) (sq_nonneg _)
  have hsqrt : Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [Fin.sum_univ_two, eulerRightEigenvector1_zero, eulerRightEigenvector1_one]
  have hcalc :
      ((1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) * ρ) ^ 2 +
        ((1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) * (-isenSoundSpeed a γ ρ)) ^ 2 =
      (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2) / (Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) ^ 2 := by
    field_simp [hsqrt]
  rw [hcalc, Real.sq_sqrt hpos.le, div_self hpos.ne']

/-- Unit Euclidean norm $\sum_i (\vec{r}_2)_i^2 = 1$ for $\rho > 0$. -/
theorem eulerRightEigenvector2_sq_sum {a γ ρ : ℝ} (hρ : 0 < ρ) :
    ∑ i : Fin 2, eulerRightEigenvector2 a γ ρ i ^ 2 = 1 := by
  have h1 := eulerRightEigenvector1_sq_sum (a := a) (γ := γ) hρ
  rw [Fin.sum_univ_two] at h1 ⊢
  rw [eulerRightEigenvector2_zero, eulerRightEigenvector2_one]
  rw [eulerRightEigenvector1_zero, eulerRightEigenvector1_one] at h1
  linarith [show
    ((1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) * (-isenSoundSpeed a γ ρ)) ^ 2 =
    ((1 / Real.sqrt (ρ ^ 2 + isenSoundSpeed a γ ρ ^ 2)) * isenSoundSpeed a γ ρ) ^ 2 by ring]

end ThermodynamicsAndEigenstructure

/-! ### 2. Riemann Invariants and Characteristic Matrices -/

section RiemannInvariants

/-- First Riemann invariant $r = \frac{1}{2}\bigl(u - \frac{2}{\gamma - 1}c(\rho)\bigr)$. -/
def riemannInvariantR (a γ ρ u : ℝ) : ℝ :=
  (1 / 2) * (u - (2 / (γ - 1)) * isenSoundSpeed a γ ρ)

theorem riemannInvariantR_def (a γ ρ u : ℝ) :
    riemannInvariantR a γ ρ u = (1 / 2) * (u - (2 / (γ - 1)) * isenSoundSpeed a γ ρ) := rfl

/-- Second Riemann invariant $s = \frac{1}{2}\bigl(u + \frac{2}{\gamma - 1}c(\rho)\bigr)$. -/
def riemannInvariantS (a γ ρ u : ℝ) : ℝ :=
  (1 / 2) * (u + (2 / (γ - 1)) * isenSoundSpeed a γ ρ)

theorem riemannInvariantS_def (a γ ρ u : ℝ) :
    riemannInvariantS a γ ρ u = (1 / 2) * (u + (2 / (γ - 1)) * isenSoundSpeed a γ ρ) := rfl

/-- Expanded half-difference form of `riemannInvariantR`. -/
theorem riemannInvariantR_eq_half_sub (a γ ρ u : ℝ) :
    riemannInvariantR a γ ρ u = (1 / 2) * u - (1 / (γ - 1)) * isenSoundSpeed a γ ρ := by
  rw [riemannInvariantR_def]; ring

/-- Expanded half-sum form of `riemannInvariantS`. -/
theorem riemannInvariantS_eq_half_add (a γ ρ u : ℝ) :
    riemannInvariantS a γ ρ u = (1 / 2) * u + (1 / (γ - 1)) * isenSoundSpeed a γ ρ := by
  rw [riemannInvariantS_def]; ring

@[simp, grind =]
theorem riemannInvariantR_add_riemannInvariantS (a γ ρ u : ℝ) :
    riemannInvariantR a γ ρ u + riemannInvariantS a γ ρ u = u := by
  rw [riemannInvariantR_def, riemannInvariantS_def]; ring

@[simp, grind =]
theorem riemannInvariantS_sub_riemannInvariantR (a γ ρ u : ℝ) :
    riemannInvariantS a γ ρ u - riemannInvariantR a γ ρ u =
      (2 / (γ - 1)) * isenSoundSpeed a γ ρ := by
  rw [riemannInvariantR_def, riemannInvariantS_def]; ring

/-- For $a > 0$, $\gamma > 1$, and $\rho > 0$, the Riemann invariants satisfy $r < s$. -/
theorem riemannInvariantR_lt_riemannInvariantS {a γ ρ : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hρ : 0 < ρ) (u : ℝ) :
    riemannInvariantR a γ ρ u < riemannInvariantS a γ ρ u := by
  have hc : 0 < isenSoundSpeed a γ ρ := isenSoundSpeed_pos ha (by linarith) hρ
  have hdiff : 0 < riemannInvariantS a γ ρ u - riemannInvariantR a γ ρ u := by
    rw [riemannInvariantS_sub_riemannInvariantR]
    exact mul_pos (div_pos two_pos (sub_pos.mpr hγ)) hc
  linarith

/-- Fluid velocity $u = r + s$ recovered from Riemann invariants $(r, s)$. -/
def velocityOfRiemann (r s : ℝ) : ℝ := r + s

theorem velocityOfRiemann_def (r s : ℝ) : velocityOfRiemann r s = r + s := rfl

@[simp, grind =]
theorem velocityOfRiemann_riemannInvariant (a γ ρ u : ℝ) :
    velocityOfRiemann (riemannInvariantR a γ ρ u) (riemannInvariantS a γ ρ u) = u := by
  rw [velocityOfRiemann_def, riemannInvariantR_add_riemannInvariantS]

/-- Sound speed $c = \frac{\gamma - 1}{2}(s - r)$ recovered from Riemann invariants $(r, s)$. -/
def soundSpeedOfRiemann (γ r s : ℝ) : ℝ := ((γ - 1) / 2) * (s - r)

theorem soundSpeedOfRiemann_def (γ r s : ℝ) :
    soundSpeedOfRiemann γ r s = ((γ - 1) / 2) * (s - r) := rfl

/-- Positivity of `soundSpeedOfRiemann` for $\gamma > 1$ and $r < s$. -/
theorem soundSpeedOfRiemann_pos {γ r s : ℝ} (hγ : 1 < γ) (hrs : r < s) :
    0 < soundSpeedOfRiemann γ r s := by
  rw [soundSpeedOfRiemann_def]; exact mul_pos (div_pos (sub_pos.mpr hγ) two_pos) (sub_pos.mpr hrs)

@[simp, grind =]
theorem soundSpeedOfRiemann_riemannInvariant {a γ ρ u : ℝ} (hγ : γ ≠ 1) :
    soundSpeedOfRiemann γ (riemannInvariantR a γ ρ u) (riemannInvariantS a γ ρ u) =
      isenSoundSpeed a γ ρ := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [soundSpeedOfRiemann_def, riemannInvariantS_sub_riemannInvariantR]; field_simp [hγ1]

/-- Fluid density $\rho = (c(r, s) / \sqrt{a\gamma})^{2/(\gamma - 1)}$ recovered from $(r, s)$. -/
def densityOfRiemann (a γ r s : ℝ) : ℝ :=
  (soundSpeedOfRiemann γ r s / Real.sqrt (a * γ)) ^ (2 / (γ - 1))

theorem densityOfRiemann_def (a γ r s : ℝ) :
    densityOfRiemann a γ r s =
      (soundSpeedOfRiemann γ r s / Real.sqrt (a * γ)) ^ (2 / (γ - 1)) := rfl

/-- Positivity of `densityOfRiemann` for $a > 0$, $\gamma > 1$, and $r < s$. -/
theorem densityOfRiemann_pos {a γ r s : ℝ} (ha : 0 < a) (hγ : 1 < γ) (hrs : r < s) :
    0 < densityOfRiemann a γ r s := by
  rw [densityOfRiemann_def]
  exact Real.rpow_pos_of_pos
    (div_pos (soundSpeedOfRiemann_pos hγ hrs) (Real.sqrt_pos.mpr (mul_pos ha (by linarith)))) _

/-- Round-trip recovery of $\rho \ge 0$ from Riemann invariants for $a > 0$ and $\gamma > 1$. -/
theorem densityOfRiemann_riemannInvariant {a γ ρ : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hρ : 0 ≤ ρ) (u : ℝ) :
    densityOfRiemann a γ (riemannInvariantR a γ ρ u) (riemannInvariantS a γ ρ u) = ρ := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hsqrt : Real.sqrt (a * γ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha (by linarith))).ne'
  rw [densityOfRiemann_def, soundSpeedOfRiemann_riemannInvariant hγ.ne', isenSoundSpeed_def,
    mul_div_cancel_left₀ _ hsqrt, ← Real.rpow_mul hρ]
  have hexp : (γ - 1) / 2 * (2 / (γ - 1)) = 1 := by field_simp [hγ1]
  rw [hexp, Real.rpow_one]

/-- Sound speed at `densityOfRiemann` recovers `soundSpeedOfRiemann` for $a > 0, \gamma > 1, r < s$.
-/
theorem isenSoundSpeed_densityOfRiemann {a γ r s : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hrs : r < s) :
    isenSoundSpeed a γ (densityOfRiemann a γ r s) = soundSpeedOfRiemann γ r s := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hsqrt_pos : 0 < Real.sqrt (a * γ) := Real.sqrt_pos.mpr (mul_pos ha (by linarith))
  have hbase : 0 ≤ soundSpeedOfRiemann γ r s / Real.sqrt (a * γ) :=
    (div_pos (soundSpeedOfRiemann_pos hγ hrs) hsqrt_pos).le
  rw [isenSoundSpeed_def, densityOfRiemann_def, ← Real.rpow_mul hbase]
  have hexp : 2 / (γ - 1) * ((γ - 1) / 2) = 1 := by field_simp [hγ1]
  rw [hexp, Real.rpow_one, mul_div_cancel₀ _ hsqrt_pos.ne']

/-- Round-trip recovery of $r$ from `densityOfRiemann` and `velocityOfRiemann`. -/
theorem riemannInvariantR_density_velocity {a γ r s : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hrs : r < s) :
    riemannInvariantR a γ (densityOfRiemann a γ r s) (velocityOfRiemann r s) = r := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [riemannInvariantR_def, isenSoundSpeed_densityOfRiemann ha hγ hrs,
    velocityOfRiemann_def, soundSpeedOfRiemann_def]; field_simp [hγ1]; ring

/-- Round-trip recovery of $s$ from `densityOfRiemann` and `velocityOfRiemann`. -/
theorem riemannInvariantS_density_velocity {a γ r s : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hrs : r < s) :
    riemannInvariantS a γ (densityOfRiemann a γ r s) (velocityOfRiemann r s) = s := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [riemannInvariantS_def, isenSoundSpeed_densityOfRiemann ha hγ hrs,
    velocityOfRiemann_def, soundSpeedOfRiemann_def]; field_simp [hγ1]; ring

/-- Bijection between $\{(\rho, u) : \rho > 0\}$ and $\{(r, s) : r < s\}$ for $a > 0, \gamma > 1$.
-/
def riemannInvariantEquiv {a γ : ℝ} (ha : 0 < a) (hγ : 1 < γ) :
    {p : ℝ × ℝ // 0 < p.1} ≃ {q : ℝ × ℝ // q.1 < q.2} where
  toFun p := ⟨(riemannInvariantR a γ p.1.1 p.1.2, riemannInvariantS a γ p.1.1 p.1.2),
    riemannInvariantR_lt_riemannInvariantS ha hγ p.2 p.1.2⟩
  invFun q := ⟨(densityOfRiemann a γ q.1.1 q.1.2, velocityOfRiemann q.1.1 q.1.2),
    densityOfRiemann_pos ha hγ q.2⟩
  left_inv p := by
    ext
    · exact densityOfRiemann_riemannInvariant ha hγ p.2.le p.1.2
    · exact velocityOfRiemann_riemannInvariant a γ p.1.1 p.1.2
  right_inv q := by
    ext
    · exact riemannInvariantR_density_velocity ha hγ q.2
    · exact riemannInvariantS_density_velocity ha hγ q.2

@[simp, grind =]
theorem riemannInvariantEquiv_apply {a γ : ℝ} (ha : 0 < a) (hγ : 1 < γ)
    (p : {p : ℝ × ℝ // 0 < p.1}) :
    (riemannInvariantEquiv ha hγ p).1 =
      (riemannInvariantR a γ p.1.1 p.1.2, riemannInvariantS a γ p.1.1 p.1.2) := rfl

@[simp, grind =]
theorem riemannInvariantEquiv_symm_apply {a γ : ℝ} (ha : 0 < a) (hγ : 1 < γ)
    (q : {q : ℝ × ℝ // q.1 < q.2}) :
    ((riemannInvariantEquiv ha hγ).symm q).1 =
      (densityOfRiemann a γ q.1.1 q.1.2, velocityOfRiemann q.1.1 q.1.2) := rfl

/-- First characteristic speed $\lambda_1(r, s) = \frac{\gamma + 1}{2}r - \frac{\gamma - 3}{2}s$.
-/
def lambda1OfRiemann (γ r s : ℝ) : ℝ := ((γ + 1) / 2) * r - ((γ - 3) / 2) * s

theorem lambda1OfRiemann_def (γ r s : ℝ) :
    lambda1OfRiemann γ r s = ((γ + 1) / 2) * r - ((γ - 3) / 2) * s := rfl

/-- Second characteristic speed $\lambda_2(r, s) = \frac{3 - \gamma}{2}r + \frac{\gamma + 1}{2}s$.
-/
def lambda2OfRiemann (γ r s : ℝ) : ℝ := ((3 - γ) / 2) * r + ((γ + 1) / 2) * s

theorem lambda2OfRiemann_def (γ r s : ℝ) :
    lambda2OfRiemann γ r s = ((3 - γ) / 2) * r + ((γ + 1) / 2) * s := rfl

/-- Decomposition $\lambda_1(r, s) = u(r, s) - c(r, s)$ in Riemann invariants. -/
theorem lambda1OfRiemann_eq_velocity_sub_soundSpeed (γ r s : ℝ) :
    lambda1OfRiemann γ r s = velocityOfRiemann r s - soundSpeedOfRiemann γ r s := by
  rw [lambda1OfRiemann_def, velocityOfRiemann_def, soundSpeedOfRiemann_def]; ring

/-- Decomposition $\lambda_2(r, s) = u(r, s) + c(r, s)$ in Riemann invariants. -/
theorem lambda2OfRiemann_eq_velocity_add_soundSpeed (γ r s : ℝ) :
    lambda2OfRiemann γ r s = velocityOfRiemann r s + soundSpeedOfRiemann γ r s := by
  rw [lambda2OfRiemann_def, velocityOfRiemann_def, soundSpeedOfRiemann_def]; ring

/-- Additivity of `lambda1OfRiemann` in $(r, s)$. -/
theorem lambda1OfRiemann_add (γ r₁ s₁ r₂ s₂ : ℝ) :
    lambda1OfRiemann γ (r₁ + r₂) (s₁ + s₂) =
      lambda1OfRiemann γ r₁ s₁ + lambda1OfRiemann γ r₂ s₂ := by
  rw [lambda1OfRiemann_def, lambda1OfRiemann_def, lambda1OfRiemann_def]; ring

/-- Additivity of `lambda2OfRiemann` in $(r, s)$. -/
theorem lambda2OfRiemann_add (γ r₁ s₁ r₂ s₂ : ℝ) :
    lambda2OfRiemann γ (r₁ + r₂) (s₁ + s₂) =
      lambda2OfRiemann γ r₁ s₁ + lambda2OfRiemann γ r₂ s₂ := by
  rw [lambda2OfRiemann_def, lambda2OfRiemann_def, lambda2OfRiemann_def]; ring

@[simp, grind =]
theorem lambda1OfRiemann_riemannInvariant {a γ ρ u : ℝ} (hγ : γ ≠ 1) :
    lambda1OfRiemann γ (riemannInvariantR a γ ρ u) (riemannInvariantS a γ ρ u) =
      eulerLambda1 a γ ρ u := by
  rw [lambda1OfRiemann_eq_velocity_sub_soundSpeed, velocityOfRiemann_riemannInvariant,
    soundSpeedOfRiemann_riemannInvariant hγ, eulerLambda1_def]

@[simp, grind =]
theorem lambda2OfRiemann_riemannInvariant {a γ ρ u : ℝ} (hγ : γ ≠ 1) :
    lambda2OfRiemann γ (riemannInvariantR a γ ρ u) (riemannInvariantS a γ ρ u) =
      eulerLambda2 a γ ρ u := by
  rw [lambda2OfRiemann_eq_velocity_add_soundSpeed, velocityOfRiemann_riemannInvariant,
    soundSpeedOfRiemann_riemannInvariant hγ, eulerLambda2_def]

@[simp, grind =]
theorem lambda2OfRiemann_sub_lambda1OfRiemann (γ r s : ℝ) :
    lambda2OfRiemann γ r s - lambda1OfRiemann γ r s = (γ - 1) * (s - r) := by
  rw [lambda1OfRiemann_def, lambda2OfRiemann_def]; ring

/-- Strict ordering $\lambda_1(r, s) < \lambda_2(r, s)$ for $\gamma > 1$ and $r < s$. -/
theorem lambda1OfRiemann_lt_lambda2OfRiemann {γ r s : ℝ} (hγ : 1 < γ) (hrs : r < s) :
    lambda1OfRiemann γ r s < lambda2OfRiemann γ r s := by
  have hpos : 0 < lambda2OfRiemann γ r s - lambda1OfRiemann γ r s := by
    rw [lambda2OfRiemann_sub_lambda1OfRiemann]; exact mul_pos (sub_pos.mpr hγ) (sub_pos.mpr hrs)
  linarith

/-- Diagonal matrix $\Lambda(r, s) = \mathrm{diag}(\lambda_1(r, s)^{-1}, \lambda_2(r, s)^{-1})$. -/
def invCharMatrix (γ r s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦
    if i = 0 then 1 / lambda1OfRiemann γ r s else 1 / lambda2OfRiemann γ r s

theorem invCharMatrix_def (γ r s : ℝ) :
    invCharMatrix γ r s =
      Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then 1 / lambda1OfRiemann γ r s else 1 / lambda2OfRiemann γ r s := rfl

@[simp, grind =]
theorem invCharMatrix_zero_zero (γ r s : ℝ) :
    invCharMatrix γ r s 0 0 = 1 / lambda1OfRiemann γ r s := by simp [invCharMatrix_def]

@[simp, grind =]
theorem invCharMatrix_one_one (γ r s : ℝ) :
    invCharMatrix γ r s 1 1 = 1 / lambda2OfRiemann γ r s := by simp [invCharMatrix_def]

@[simp, grind =]
theorem invCharMatrix_zero_one (γ r s : ℝ) : invCharMatrix γ r s 0 1 = 0 := by
  simp [invCharMatrix_def]

@[simp, grind =]
theorem invCharMatrix_one_zero (γ r s : ℝ) : invCharMatrix γ r s 1 0 = 0 := by
  simp [invCharMatrix_def]

/-- The $2 \times 2$ all-ones coupling matrix $A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$. -/
def onesMatrix2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

theorem onesMatrix2_def : onesMatrix2 = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem onesMatrix2_apply (i j : Fin 2) : onesMatrix2 i j = 1 := rfl

/-- Coupled characteristic matrix $\tilde{\Lambda}(r, s) = \Lambda(r, s) A$. -/
def tildeCharMatrix (γ r s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := invCharMatrix γ r s * onesMatrix2

theorem tildeCharMatrix_def (γ r s : ℝ) :
    tildeCharMatrix γ r s = invCharMatrix γ r s * onesMatrix2 := rfl

@[simp, grind =]
theorem tildeCharMatrix_zero_apply (γ r s : ℝ) (j : Fin 2) :
    tildeCharMatrix γ r s 0 j = 1 / lambda1OfRiemann γ r s := by
  simp [tildeCharMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem tildeCharMatrix_one_apply (γ r s : ℝ) (j : Fin 2) :
    tildeCharMatrix γ r s 1 j = 1 / lambda2OfRiemann γ r s := by
  simp [tildeCharMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

end RiemannInvariants

end Papers.arxiv_2207_09116

end
