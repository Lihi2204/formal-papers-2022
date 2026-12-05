module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhang, "Finite-time enclosing control
   for multiple moving targets: a continuous estimator approach", arXiv:2202.00347,
   https://arxiv.org/abs/2202.00347. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2202_00347.Controller
public import Papers.arxiv_2202_00347.ControllerModel
public import Papers.arxiv_2202_00347.Estimator
public import Papers.arxiv_2202_00347.SystemModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Real Tracking Error Bounds, Theorem 5 Repairs, and Problem 1 Enclosing

Formalizes Section V.B (`Bounded error`, `contineous_main.tex:607–705`) and **Problem 1**
(`contineous_main.tex:327`) of Liang Zhang, *"Finite-time enclosing control for multiple moving
targets: a continuous estimator approach"* (`arXiv:2202.00347`):

1. **Real tracking errors (eq. 21)**: `realRadius`, `realRelAngle`, `realIncludedAngle`,
   `realRadiusErr`, and `realAngleErr` measured relative to the true leader average position
   `leaderAveragePos`.
2. **Exact geometric perturbation bounds**:
   - `abs_realRadiusErr_le_of_estRadius_eq`: once $\rho'_i = \rho_d$,
     $|e_{\rho,i}| = |\rho_i - \rho'_i| \le \lVert \mathbf{r}_i - \bar{\mathbf{p}}^t \rVert_2$.
   - `abs_arg_one_add_le_arcsin`, `arctan_lt_arcsin_of_pos_lt_one`, and
     `realIncludedAngle_perturbation_bound`: exact angular deviation bound
     $|\gamma_i| \le \arcsin(\varepsilon / \rho_d)$ and wrapped included-angle bound
     $|e_{\delta,i}| \le 2 \arcsin(\varepsilon / \rho_d) / a_i$ under the wrap-avoidance condition
     $\varepsilon < \rho_d \sin(\min(a_i, 2\pi - a_i) / 2)$.
3. **Case-1 counterexamples (`theorem5_arctan_bound_counterexample`,
   `theorem5_wrap_counterexample`)**: explicit $n = 4$ and $n = 3$ configurations showing that
   $|\gamma_i|$ reaches $\arcsin(\varepsilon / \rho_d) > \arctan(\varepsilon / \rho_d)$ and that
   $2\pi$ wrap-around breaks the $2\arcsin(\varepsilon / \rho_d)/a_i$ bound even when
   $\varepsilon < \rho_d$.
4. **Repaired Theorem 5 and Problem 1**:
   `realErrors_finiteTime_bounded_sharp` (with `_equal_init_radii` and `_hetero_margin` variants),
   unconditional `realErrors_finiteTime_bounded`, `problem1_finiteTime_enclosing`,
   `continuousEstimator_tunable_enclosing_bounds`, and `problem1_finiteTime_enclosing_tunable`.

## Source correspondence

* `contineous_main.tex` (`arXiv:2202.00347`, Section V.B):
  - Equation (21) (`contineous_main.tex:610–616`): `realRadius`, `realRelAngle`,
    `realIncludedAngle`, `realRadiusErr`, `realAngleErr`.
  - Theorem 5 (, `contineous_main.tex:671–705`):
    `realErrors_finiteTime_bounded_sharp`, `realErrors_finiteTime_bounded`.
  - Problem 1 (`contineous_main.tex:327`): `problem1_finiteTime_enclosing`,
    `problem1_finiteTime_enclosing_tunable`.

## Source note

* In `contineous_main.tex:697–702` and Fig. 2 (`errorRealandEstimator.eps`), the paper draws the
  right angle at $\Delta \mathbf{p}'_i \perp (\mathbf{r}_i - \bar{\mathbf{p}}^t)$ and writes
  $\tan(\gamma_i) = \varepsilon / \rho_d$, concluding $|e_{\delta,i}| < 2 \arctan(\varepsilon /
  \rho_d) / a_i$. Since the controller stabilizes $\lVert \Delta \mathbf{p}'_i \rVert_2 = \rho_d$
  (not $\lVert \Delta \mathbf{p}_i \rVert_2 = \rho_d$), the vector $\Delta \mathbf{p}_i =
  \Delta \mathbf{p}'_i + (\mathbf{r}_i - \bar{\mathbf{p}}^t)$ lies in a disk of radius
  $\varepsilon$ around $\Delta \mathbf{p}'_i$; the tangent configuration has
  $\Delta \mathbf{p}_i \perp (\mathbf{r}_i - \bar{\mathbf{p}}^t)$, yielding the strictly larger
  sharp bound $\arcsin(\varepsilon / \rho_d) > \arctan(\varepsilon / \rho_d)$
  (`theorem5_arctan_bound_counterexample`).
* On `contineous_main.tex:693`, the proof prints $|e_{\rho,i}| < |\rho_i - \rho'_i| < \varepsilon$;
  at $t \ge T_2$ we have $z_i = 0$ and Theorem 3 gives $\lVert \mathbf{r}_i - \bar{\mathbf{p}}^t
  \rVert_2 \le \varepsilon$, so only the non-strict bound $|e_{\rho,i}| = |\rho_i - \rho'_i| \le
  \varepsilon$ holds in general. Setting $\varepsilon_\rho = 2 \varepsilon$ and $\varepsilon_\delta
  = 2 \cdot (2 \arcsin(\varepsilon / \rho_d) / \min_i a_i)$ gives strict `<` bounds in eq. (22).
* The sharp bound $2 \arcsin(\varepsilon / \rho_d) / a_i$ also requires the wrap-avoidance threshold
  $\varepsilon < \rho_d \sin(\min_i \min(a_i, 2\pi - a_i) / 2)$ so that the wrapped included
  angle $\bar{\theta}_i$ does not jump by $\pm 2\pi$ relative to $\bar{\theta}'_i = a_i$
  (`theorem5_wrap_counterexample`); without this threshold, only the unconditional worst-case
  bound $|e_{\delta,i}| < 2\pi / a_i$ holds (`realErrors_finiteTime_bounded`).
-/

public section

namespace Papers.arxiv_2202_00347

open Filter Set Topology

/-! ### 1. Real Tracking Errors -/

/-- Real radial distance $\rho_i = \lVert \mathbf{p}_i - \bar{\mathbf{p}}^t \rVert_2$ of follower
`i` from the true leader average position. -/
noncomputable def realRadius {n m : ℕ} (pF : Fin n → Vec2) (pL : Fin m → Vec2) (i : Fin n) : ℝ :=
  ‖relPos pF pL i‖

theorem realRadius_def {n m : ℕ} (pF : Fin n → Vec2) (pL : Fin m → Vec2) :
    realRadius pF pL = fun i ↦ ‖relPos pF pL i‖ := by rfl

@[simp]
theorem realRadius_apply {n m : ℕ} (pF : Fin n → Vec2) (pL : Fin m → Vec2) (i : Fin n) :
    realRadius pF pL i = ‖relPos pF pL i‖ := by rfl

theorem realRadius_nonneg {n m : ℕ} (pF : Fin n → Vec2) (pL : Fin m → Vec2) (i : Fin n) :
    0 ≤ realRadius pF pL i :=
  norm_nonneg _

theorem realRadius_pos_iff {n m : ℕ} (pF : Fin n → Vec2) (pL : Fin m → Vec2) (i : Fin n) :
    0 < realRadius pF pL i ↔ relPos pF pL i ≠ 0 := by
  rw [realRadius_apply, norm_pos_iff]

/-- Real polar angle $\theta_i = \mathrm{atan2}(\Delta p_i^y, \Delta p_i^x)$ of follower `i`
relative to the true leader average position. -/
noncomputable def realRelAngle {n m : ℕ} (pF : Fin n → Vec2) (pL : Fin m → Vec2)
    (i : Fin n) : ℝ :=
  planarAngle (relPos pF pL i)

theorem realRelAngle_def {n m : ℕ} (pF : Fin n → Vec2) (pL : Fin m → Vec2) :
    realRelAngle pF pL = fun i ↦ planarAngle (relPos pF pL i) := by rfl

@[simp]
theorem realRelAngle_apply {n m : ℕ} (pF : Fin n → Vec2) (pL : Fin m → Vec2) (i : Fin n) :
    realRelAngle pF pL i = planarAngle (relPos pF pL i) := by rfl

/-- Real wrapped included angle $\bar{\theta}_i$ from follower `i` to `cyclicNext i`. -/
noncomputable def realIncludedAngle {n m : ℕ} [NeZero n] (pF : Fin n → Vec2) (pL : Fin m → Vec2)
    (i : Fin n) : ℝ :=
  includedAngle (realRelAngle pF pL) i

theorem realIncludedAngle_def {n m : ℕ} [NeZero n] (pF : Fin n → Vec2) (pL : Fin m → Vec2) :
    realIncludedAngle pF pL = fun i ↦ includedAngle (realRelAngle pF pL) i := by rfl

@[simp]
theorem realIncludedAngle_apply {n m : ℕ} [NeZero n] (pF : Fin n → Vec2) (pL : Fin m → Vec2)
    (i : Fin n) :
    realIncludedAngle pF pL i = includedAngle (realRelAngle pF pL) i := by rfl

/-- Real radial tracking error $e_{\rho,i} = \rho_i - \rho_d$. -/
noncomputable def realRadiusErr {n m : ℕ} (P : SpacingPattern n) (pF : Fin n → Vec2)
    (pL : Fin m → Vec2) (i : Fin n) : ℝ :=
  realRadius pF pL i - P.desiredRadius

theorem realRadiusErr_def {n m : ℕ} (P : SpacingPattern n) (pF : Fin n → Vec2)
    (pL : Fin m → Vec2) :
    realRadiusErr P pF pL = fun i ↦ realRadius pF pL i - P.desiredRadius := by rfl

@[simp]
theorem realRadiusErr_apply {n m : ℕ} (P : SpacingPattern n) (pF : Fin n → Vec2)
    (pL : Fin m → Vec2) (i : Fin n) :
    realRadiusErr P pF pL i = realRadius pF pL i - P.desiredRadius := by rfl

/-- Real included-angle tracking error $e_{\delta,i} = \bar{\theta}_i / a_i - 1$. -/
noncomputable def realAngleErr {n m : ℕ} [NeZero n] (P : SpacingPattern n) (pF : Fin n → Vec2)
    (pL : Fin m → Vec2) (i : Fin n) : ℝ :=
  realIncludedAngle pF pL i / P.desiredAngles i - 1

theorem realAngleErr_def {n m : ℕ} [NeZero n] (P : SpacingPattern n) (pF : Fin n → Vec2)
    (pL : Fin m → Vec2) :
    realAngleErr P pF pL = fun i ↦ realIncludedAngle pF pL i / P.desiredAngles i - 1 := by rfl

@[simp]
theorem realAngleErr_apply {n m : ℕ} [NeZero n] (P : SpacingPattern n) (pF : Fin n → Vec2)
    (pL : Fin m → Vec2) (i : Fin n) :
    realAngleErr P pF pL i = realIncludedAngle pF pL i / P.desiredAngles i - 1 := by rfl

/-! ### 2. Exact Geometric Perturbation Bounds -/

/-- When the estimated radius has settled to $\rho_d$, the real radial error is bounded by the
estimator error `‖r i - leaderAveragePos pL‖`. -/
theorem abs_realRadiusErr_le_of_estRadius_eq {n m : ℕ} (P : SpacingPattern n)
    (pF : Fin n → Vec2) (pL : Fin m → Vec2) (r : Fin n → Vec2) (i : Fin n)
    (hρ : estRadius pF r i = P.desiredRadius) :
    |realRadiusErr P pF pL i| ≤ ‖r i - leaderAveragePos pL‖ := by
  rw [realRadiusErr_apply, realRadius_apply, ← hρ, estRadius_apply, relPos_def, estRelPos_apply]
  have hsub : (pF i - leaderAveragePos pL) - (pF i - r i) = r i - leaderAveragePos pL := by abel
  simpa only [hsub] using abs_norm_sub_norm_le (pF i - leaderAveragePos pL) (pF i - r i)

/-- Sharp complex argument perturbation bound: for `w : ℂ` with `‖w‖ ≤ s` and `s < 1`,
`(1 + w).re > 0` and `|(1 + w).arg| ≤ Real.arcsin s`. -/
theorem abs_arg_one_add_le_arcsin {w : ℂ} {s : ℝ} (hw : ‖w‖ ≤ s) (hs : s < 1) :
    0 < (1 + w).re ∧ |(1 + w).arg| ≤ Real.arcsin s := by
  have hs₀ : 0 ≤ s := (norm_nonneg w).trans hw
  let x : ℝ := w.re
  let y : ℝ := w.im
  have hx_abs : |x| ≤ s := (Complex.abs_re_le_norm w).trans hw
  have hx_gt : -1 < x := by linarith [(abs_le.mp hx_abs).1]
  have hre_pos : 0 < (1 + w).re := by simp; linarith
  have hnorm_sq_w : x ^ 2 + y ^ 2 ≤ s ^ 2 := by
    have hsq : ‖w‖ ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hsq
  let z : ℂ := 1 + w
  have hz_re : 0 < z.re := hre_pos
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hz_norm_sq : ‖z‖ ^ 2 = (1 + x) ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [z, x, y, sq]
  have h_one_sub : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hquad : 0 ≤ s ^ 2 * ‖z‖ ^ 2 - y ^ 2 := by
    rw [hz_norm_sq]
    have hmul : (1 - s ^ 2) * y ^ 2 ≤ (1 - s ^ 2) * (s ^ 2 - x ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) h_one_sub
    have h_alg : s ^ 2 * ((1 + x) ^ 2 + y ^ 2) - y ^ 2 =
        s ^ 2 * (1 + x) ^ 2 - (1 - s ^ 2) * y ^ 2 := by ring
    have h_sq : s ^ 2 * (1 + x) ^ 2 - (1 - s ^ 2) * (s ^ 2 - x ^ 2) = (x + s ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (x + s ^ 2)]
  have hy_sq : y ^ 2 ≤ (s * ‖z‖) ^ 2 := by nlinarith
  have hy_abs : |y| ≤ s * ‖z‖ :=
    abs_le.mpr (abs_le_of_sq_le_sq' hy_sq (mul_nonneg hs₀ hz_norm_pos.le))
  have hzim : z.im = y := by simp [z, y]
  have hdiv_abs : |z.im / ‖z‖| ≤ s := by
    rw [hzim, abs_div, abs_of_pos hz_norm_pos, div_le_iff₀ hz_norm_pos]
    exact hy_abs
  have harg : z.arg = Real.arcsin (z.im / ‖z‖) := Complex.arg_of_re_nonneg hz_re.le
  refine ⟨hre_pos, ?_⟩
  change |z.arg| ≤ Real.arcsin s
  rw [harg, abs_le]
  refine ⟨?_, Real.arcsin_le_arcsin (abs_le.mp hdiv_abs).2⟩
  rw [← Real.arcsin_neg]
  exact Real.arcsin_le_arcsin (abs_le.mp hdiv_abs).1

/-- For `0 < s < 1`, the paper's `arctan s` bound is strictly smaller than `arcsin s`. -/
theorem arctan_lt_arcsin_of_pos_lt_one (s : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1) :
    Real.arctan s < Real.arcsin s := by
  rw [Real.arctan_eq_arcsin]
  have hden_gt : 1 < Real.sqrt (1 + s ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hs₀])
  have hdiv_lt : s / Real.sqrt (1 + s ^ 2) < s := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  exact Real.arcsin_lt_arcsin
    (by linarith [div_nonneg hs₀.le (Real.sqrt_nonneg (1 + s ^ 2))]) hdiv_lt hs₁.le

private noncomputable def vecToComplex (v : Vec2) : ℂ :=
  ⟨v 0, v 1⟩

private lemma norm_vecToComplex (v : Vec2) : ‖vecToComplex v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, norm_sq_vec2]
  dsimp [vecToComplex]
  ring

private lemma relPos_eq_norm_smul_cos_sin_add_arg {u w : Vec2} {ρ ε : ℝ}
    (hρ : 0 < ρ) (hu : ‖u‖ = ρ) (hw : ‖w‖ ≤ ε) (hs : ε / ρ < 1) :
    ∃ γ : ℝ, |γ| ≤ Real.arcsin (ε / ρ) ∧ u + w ≠ 0 ∧
      u + w = ‖u + w‖ • mkVec2 (Real.cos (planarAngle u + γ)) (Real.sin (planarAngle u + γ)) := by
  let uc : ℂ := vecToComplex u
  let wc : ℂ := vecToComplex w
  have hu_norm : ‖uc‖ = ρ := (norm_vecToComplex u).trans hu
  have hu_ne : uc ≠ 0 := norm_pos_iff.mp (by rw [hu_norm]; exact hρ)
  have hdiv_le : ‖wc / uc‖ ≤ ε / ρ := by
    rw [norm_div, norm_vecToComplex w, hu_norm]
    exact div_le_div_of_nonneg_right hw hρ.le
  obtain ⟨hre_pos, hγ_le⟩ := abs_arg_one_add_le_arcsin hdiv_le hs
  let q : ℂ := 1 + wc / uc
  let γ : ℝ := q.arg
  have hq_ne : q ≠ 0 := fun h ↦ by simp [q, h] at hre_pos
  have hz_eq : vecToComplex (u + w) = uc * q := by
    have hadd : vecToComplex (u + w) = uc + wc := Complex.ext rfl rfl
    rw [hadd]
    dsimp [q]
    field_simp [hu_ne]
  have hz_ne : vecToComplex (u + w) ≠ 0 := by rw [hz_eq]; exact mul_ne_zero hu_ne hq_ne
  have huw_ne : u + w ≠ 0 := fun h ↦ hz_ne (by rw [h]; exact Complex.ext rfl rfl)
  have hpol_u : uc = (‖uc‖ : ℂ) * Complex.exp ((uc.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I uc).symm
  have hpol_q : q = (‖q‖ : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I q).symm
  have hz_pol : vecToComplex (u + w) =
      (‖u + w‖ : ℂ) * Complex.exp (((planarAngle u + γ : ℝ) : ℂ) * Complex.I) := by
    have hnorm_prod : ‖uc‖ * ‖q‖ = ‖u + w‖ := by rw [← norm_mul, ← hz_eq, norm_vecToComplex]
    have harg_u : uc.arg = planarAngle u := rfl
    rw [hz_eq]
    conv_lhs => rw [hpol_u, hpol_q]
    rw [show (↑‖uc‖ * Complex.exp (↑uc.arg * Complex.I)) *
          (↑‖q‖ * Complex.exp (↑γ * Complex.I)) =
        ↑(‖uc‖ * ‖q‖) * Complex.exp ((↑(uc.arg + γ) : ℂ) * Complex.I) by
      push_cast; rw [add_mul, Complex.exp_add]; ring]
    rw [hnorm_prod, harg_u]
  refine ⟨γ, hγ_le, huw_ne, ?_⟩
  have hre := congrArg Complex.re hz_pol
  have him := congrArg Complex.im hz_pol
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re] at hre
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im] at him
  ext k
  fin_cases k
  · simpa [vecToComplex, mkVec2_apply_zero] using hre
  · simpa [vecToComplex, mkVec2_apply_one] using him

private lemma desiredAngles_lt_two_pi {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha_pos : ∀ i : Fin n, 0 < a i) (ha_sum : ∑ i : Fin n, a i = 2 * Real.pi) (i : Fin n) :
    a i < 2 * Real.pi := by
  let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [j] at hv
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv; omega
  have hpair : a i + a j ≤ ∑ k : Fin n, a k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
      fun k _ _ ↦ (ha_pos k).le
  linarith [ha_pos j]

/-- Exact sharp perturbation bound for a follower's real included angle once estimated radii have
settled to $\rho_d$ and estimated included-angle error has settled to zero, provided $\varepsilon$
avoids the $2\pi$ wrap-around threshold. -/
theorem realIncludedAngle_perturbation_bound {n m : ℕ} [NeZero n]
    (P : SpacingPattern n) (pF : Fin n → Vec2) (pL : Fin m → Vec2) (r : Fin n → Vec2)
    (i : Fin n) {ε : ℝ}
    (hρd : 0 < P.desiredRadius) (ha_pos : 0 < P.desiredAngles i)
    (ha_lt : P.desiredAngles i < 2 * Real.pi)
    (hρi : estRadius pF r i = P.desiredRadius)
    (hρn : estRadius pF r (cyclicNext i) = P.desiredRadius)
    (hδi : estAngleErr P pF r i = 0)
    (hri : ‖r i - leaderAveragePos pL‖ ≤ ε)
    (hrn : ‖r (cyclicNext i) - leaderAveragePos pL‖ ≤ ε)
    (hsmall : ε < P.desiredRadius *
      Real.sin (min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2)) :
    realIncludedAngle pF pL i - estIncludedAngle pF r i ∈
        Set.Icc (-2 * Real.arcsin (ε / P.desiredRadius))
          (2 * Real.arcsin (ε / P.desiredRadius)) ∧
      |realAngleErr P pF pL i| ≤
        2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i := by
  let ai : ℝ := P.desiredAngles i
  let mθ : ℝ := min ai (2 * Real.pi - ai)
  have hmθ_pos : 0 < mθ := lt_min ha_pos (sub_pos.mpr ha_lt)
  have hmθ_le_pi : mθ ≤ Real.pi := by
    linarith [min_le_left ai (2 * Real.pi - ai), min_le_right ai (2 * Real.pi - ai)]
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hri
  have hdiv_lt_sin : ε / P.desiredRadius < Real.sin (mθ / 2) :=
    (div_lt_iff₀ hρd).mpr (by rw [mul_comm]; exact hsmall)
  have hdiv_lt_one : ε / P.desiredRadius < 1 :=
    lt_of_lt_of_le hdiv_lt_sin (Real.sin_le_one _)
  have harcsin_lt : Real.arcsin (ε / P.desiredRadius) < mθ / 2 := by
    have hlt := Real.arcsin_lt_arcsin (by linarith [div_nonneg hε₀ hρd.le]) hdiv_lt_sin
      (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos, hmθ_pos]) (by linarith)] at hlt
  have h2arcsin_lt : 2 * Real.arcsin (ε / P.desiredRadius) < mθ := by linarith
  have hrel_add : ∀ j : Fin n, relPos pF pL j =
      estRelPos pF r j + (r j - leaderAveragePos pL) := fun j ↦ by
    rw [relPos_def, estRelPos_apply]; abel
  have hρi' : ‖estRelPos pF r i‖ = P.desiredRadius := by rwa [← estRadius_apply]
  have hρn' : ‖estRelPos pF r (cyclicNext i)‖ = P.desiredRadius := by rwa [← estRadius_apply]
  obtain ⟨γi, hγi_le, hnei, hrepi⟩ := relPos_eq_norm_smul_cos_sin_add_arg hρd hρi' hri hdiv_lt_one
  obtain ⟨γn, hγn_le, hnen, hrepn⟩ :=
    relPos_eq_norm_smul_cos_sin_add_arg hρd hρn' hrn hdiv_lt_one
  rw [← hrel_add i] at hnei hrepi
  rw [← hrel_add (cyclicNext i)] at hnen hrepn
  have hest_eq : estIncludedAngle pF r i = ai := by
    rw [estAngleErr_apply, sub_eq_zero, div_eq_one_iff_eq ha_pos.ne'] at hδi
    exact hδi
  let k : ℤ := if 0 ≤ estRelAngle pF r (cyclicNext i) - estRelAngle pF r i then 0 else 1
  have hk_eq : estRelAngle pF r (cyclicNext i) - estRelAngle pF r i +
      (k : ℝ) * (2 * Real.pi) = ai := by
    have hwrap : angleWrapOffset (estRelAngle pF r (cyclicNext i) - estRelAngle pF r i) =
        (k : ℝ) * (2 * Real.pi) := by
      rw [angleWrapOffset_def]; dsimp [k]; split_ifs <;> simp
    rw [← hwrap, ← includedAngle_def, ← estIncludedAngle_apply]
    exact hest_eq
  have hgap_abs : |γn - γi| ≤ 2 * Real.arcsin (ε / P.desiredRadius) := by
    calc |γn - γi| ≤ |γn| + |γi| := abs_sub _ _
      _ ≤ Real.arcsin (ε / P.desiredRadius) + Real.arcsin (ε / P.desiredRadius) :=
        add_le_add hγn_le hγi_le
      _ = 2 * Real.arcsin (ε / P.desiredRadius) := by ring
  have hdiff_mem : (estRelAngle pF r (cyclicNext i) + γn) - (estRelAngle pF r i + γi) +
      (k : ℝ) * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi) := by
    rw [show (estRelAngle pF r (cyclicNext i) + γn) - (estRelAngle pF r i + γi) +
        (k : ℝ) * (2 * Real.pi) = ai + (γn - γi) by linarith]
    have hm1 : mθ ≤ ai := min_le_left _ _
    have hm2 : mθ ≤ 2 * Real.pi - ai := min_le_right _ _
    have h1 := (abs_lt.mp (hgap_abs.trans_lt h2arcsin_lt)).1
    have h2 := (abs_lt.mp (hgap_abs.trans_lt h2arcsin_lt)).2
    exact ⟨by linarith, by linarith⟩
  have hreal_inc : realIncludedAngle pF pL i = ai + (γn - γi) := by
    have hlift := includedAngle_eq_lift_diff_of_mem_Ico (relPos pF pL) i hnei hnen
      (by simpa [estRelAngle_apply] using hrepi)
      (by simpa [estRelAngle_apply] using hrepn) hdiff_mem
    rw [realIncludedAngle_apply]
    change includedAngle (fun j ↦ planarAngle (relPos pF pL j)) i = ai + (γn - γi)
    rw [hlift]
    linarith
  have hgap_Icc : realIncludedAngle pF pL i - estIncludedAngle pF r i ∈
      Set.Icc (-2 * Real.arcsin (ε / P.desiredRadius))
        (2 * Real.arcsin (ε / P.desiredRadius)) := by
    rw [hreal_inc, hest_eq, add_sub_cancel_left]
    have h1 := (abs_le.mp hgap_abs).1
    have h2 := (abs_le.mp hgap_abs).2
    exact ⟨by linarith, by linarith⟩
  refine ⟨hgap_Icc, ?_⟩
  rw [realAngleErr_apply, hreal_inc,
    show (ai + (γn - γi)) / ai - 1 = (γn - γi) / ai by
      rw [add_div, div_self ha_pos.ne', add_sub_cancel_left],
    abs_div, abs_of_pos ha_pos]
  exact div_le_div_of_nonneg_right hgap_abs ha_pos.le

/-! ### 3. Case-1 Counterexamples to Fig. 2 / Eq. (23) `arctan` and Wrap-Around -/

private lemma planarAngle_eq_of_mem_Ioc {v : Vec2} (hv : v ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hrep : v = ‖v‖ • mkVec2 (Real.cos θ) (Real.sin θ)) :
    planarAngle v = θ := by
  obtain ⟨k, hk⟩ := exists_int_eq_add_of_cos_sin_eq hv hrep
  have hv_lo : -Real.pi < planarAngle v := neg_pi_lt_planarAngle v
  have hv_hi : planarAngle v ≤ Real.pi := planarAngle_le_pi v
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lt : k < 1 := by exact_mod_cast (by nlinarith [hθ.2, hv_lo] : (k : ℝ) < 1)
  have hk_gt : -1 < k := by exact_mod_cast (by nlinarith [hθ.1, hv_hi] : (-1 : ℝ) < k)
  have hk0 : k = 0 := by omega
  rw [hk, hk0, Int.cast_zero, zero_mul, add_zero]

private lemma arcsin_half_eq_pi_div_six : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma estPolar_mkVec2_8 (v : Vec2) (θ : ℝ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hv : v = (8 : ℝ) • mkVec2 (Real.cos θ) (Real.sin θ)) :
    v ≠ 0 ∧ ‖v‖ = 8 ∧ planarAngle v = θ := by
  have hnorm1 : ‖mkVec2 (Real.cos θ) (Real.sin θ)‖ = 1 := by
    rw [norm_vec2_eq_sqrt, mkVec2_apply_zero, mkVec2_apply_one, Real.cos_sq_add_sin_sq,
      Real.sqrt_one]
  have hnorm : ‖v‖ = 8 := by
    rw [hv, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm1, mul_one]
  have hne : v ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; norm_num)
  exact ⟨hne, hnorm, planarAngle_eq_of_mem_Ioc hne hθ (hnorm.symm ▸ hv)⟩

/-- **Case-1 counterexample to Fig. 2 / eq. (23) `arctan` bound**: for $n = 4$, $\rho_d = 8$,
$\mathbf{a} = [\pi/2, \pi/2, \pi/2, \pi/2]^T$, $\varepsilon = 4$, and zero-mean estimator offsets
of norm $4$ with $z_i = 0$ and $\delta_i = 0$, the real included-angle error reaches
$|e_{\delta,0}| = 2/3 = 2 \arcsin(4/8) / (\pi/2) > 2 \arctan(4/8) / (\pi/2)$. -/
theorem theorem5_arctan_bound_counterexample :
    let P : SpacingPattern 4 :=
      ⟨1, 8, ![Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2]⟩
    let pL : Fin 1 → Vec2 := fun _ ↦ 0
    let r : Fin 4 → Vec2 :=
      ![mkVec2 (-2) (-2 * Real.sqrt 3), mkVec2 (-2 * Real.sqrt 3) (-2),
        mkVec2 2 (2 * Real.sqrt 3), mkVec2 (2 * Real.sqrt 3) 2]
    let pF : Fin 4 → Vec2 :=
      ![mkVec2 6 (-2 * Real.sqrt 3), mkVec2 (-2 * Real.sqrt 3) 6,
        mkVec2 (-6) (2 * Real.sqrt 3), mkVec2 (2 * Real.sqrt 3) (-6)]
    IsAdmissiblePattern P pL ∧
      ((4 : ℝ)⁻¹ • ∑ i : Fin 4, r i = leaderAveragePos pL) ∧
      (∀ i : Fin 4, ‖r i - leaderAveragePos pL‖ = 4) ∧
      (∀ i : Fin 4, estRadiusErr P pF r i = 0) ∧
      (∀ i : Fin 4, estAngleErr P pF r i = 0) ∧
      realRelAngle pF pL 0 = -(Real.pi / 6) ∧
      realRelAngle pF pL 1 = 2 * Real.pi / 3 ∧
      realIncludedAngle pF pL 0 = 5 * Real.pi / 6 ∧
      |realAngleErr P pF pL 0| = 2 / 3 ∧
      2 * Real.arcsin (4 / 8) / (Real.pi / 2) = 2 / 3 ∧
      2 * Real.arctan (4 / 8) / (Real.pi / 2) < |realAngleErr P pF pL 0| := by
  intro P pL r pF
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlap : leaderAveragePos pL = 0 := by simp [leaderAveragePos_def, pL]
  have hP : IsAdmissiblePattern P pL := by
    refine ⟨zero_lt_one, by norm_num [P], fun i ↦ by fin_cases i <;> (dsimp [P]; positivity),
      by simp [P, Fin.sum_univ_four]; ring, fun _ ↦ by rw [hlap]; simp [pL, P]⟩
  have hsum_r : (4 : ℝ)⁻¹ • ∑ i : Fin 4, r i = leaderAveragePos pL := by
    rw [hlap]; ext k
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Fin.sum_univ_four]
    change (4 : ℝ)⁻¹ * (r 0 k + r 1 k + r 2 k + r 3 k) = 0
    fin_cases k <;> (dsimp [r]; ring)
  have hr_norm : ∀ i : Fin 4, ‖r i - leaderAveragePos pL‖ = 4 := by
    intro i; rw [hlap, sub_zero, norm_vec2_eq_sqrt]
    fin_cases i <;>
      · dsimp [r]
        rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        congr 1; nlinarith [hsqrt3_sq]
  have hest_diff : estRelPos pF r 0 = mkVec2 8 0 ∧ estRelPos pF r 1 = mkVec2 0 8 ∧
      estRelPos pF r 2 = mkVec2 (-8) 0 ∧ estRelPos pF r 3 = mkVec2 0 (-8) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · ext k; fin_cases k <;> simp [estRelPos_apply, pF, r]; ring
  have hθ_est : estRelAngle pF r 0 = 0 ∧ estRelAngle pF r 1 = Real.pi / 2 ∧
      estRelAngle pF r 2 = Real.pi ∧ estRelAngle pF r 3 = -(Real.pi / 2) := by
    have h0 := (estPolar_mkVec2_8 (estRelPos pF r 0) 0 ⟨by linarith, hpi.le⟩
      (by rw [hest_diff.1]; ext k; fin_cases k <;> simp)).2.2
    have h1 := (estPolar_mkVec2_8 (estRelPos pF r 1) (Real.pi / 2) ⟨by linarith, by linarith⟩
      (by rw [hest_diff.2.1]; ext k; fin_cases k <;> simp)).2.2
    have h2 := (estPolar_mkVec2_8 (estRelPos pF r 2) Real.pi ⟨by linarith, le_rfl⟩
      (by rw [hest_diff.2.2.1]; ext k; fin_cases k <;> simp)).2.2
    have h3 := (estPolar_mkVec2_8 (estRelPos pF r 3) (-(Real.pi / 2)) ⟨by linarith, by linarith⟩
      (by rw [hest_diff.2.2.2]; ext k; fin_cases k <;> simp)).2.2
    exact ⟨by simpa [estRelAngle_apply] using h0, by simpa [estRelAngle_apply] using h1,
      by simpa [estRelAngle_apply] using h2, by simpa [estRelAngle_apply] using h3⟩
  have hest_rad : ∀ i : Fin 4, estRadiusErr P pF r i = 0 := by
    intro i; rw [estRadiusErr_apply, estRadius_apply]
    fin_cases i
    · dsimp; rw [hest_diff.1, norm_vec2_eq_sqrt]; simp [P]
    · dsimp; rw [hest_diff.2.1, norm_vec2_eq_sqrt]; simp [P]
    · dsimp; rw [hest_diff.2.2.1, norm_vec2_eq_sqrt]; simp [P]
    · dsimp; rw [hest_diff.2.2.2, norm_vec2_eq_sqrt]; simp [P]
  have hest_ang : ∀ i : Fin 4, estAngleErr P pF r i = 0 := by
    intro i; rw [estAngleErr_apply, estIncludedAngle_apply, includedAngle_def]
    fin_cases i
    · dsimp; rw [hθ_est.1, hθ_est.2.1, sub_zero, angleWrapOffset_of_nonneg (by positivity),
        add_zero]; simp [P, hpi.ne']
    · dsimp; rw [hθ_est.2.1, hθ_est.2.2.1, angleWrapOffset_of_nonneg (by linarith), add_zero,
        show P.desiredAngles 1 = Real.pi / 2 by rfl, sub_eq_zero,
        div_eq_one_iff_eq (by positivity)]; ring
    · dsimp; rw [hθ_est.2.2.1, hθ_est.2.2.2, angleWrapOffset_of_neg (by linarith),
        show P.desiredAngles 2 = Real.pi / 2 by rfl, sub_eq_zero,
        div_eq_one_iff_eq (by positivity)]; ring
    · dsimp; rw [hθ_est.2.2.2, hθ_est.1, sub_neg_eq_add, zero_add,
        angleWrapOffset_of_nonneg (by positivity), add_zero]
      simp [P, hpi.ne']
  have hnorm_pF0 : ‖relPos pF pL 0‖ = 4 * Real.sqrt 3 := by
    rw [relPos_def, hlap, sub_zero, norm_vec2_eq_sqrt]
    simp only [pF, Matrix.cons_val_zero, mkVec2_apply_zero, mkVec2_apply_one]
    rw [show (6 : ℝ) ^ 2 + (-2 * Real.sqrt 3) ^ 2 = (4 * Real.sqrt 3) ^ 2 by nlinarith [hsqrt3_sq],
      Real.sqrt_sq (by positivity)]
  have hnorm_pF1 : ‖relPos pF pL 1‖ = 4 * Real.sqrt 3 := by
    rw [relPos_def, hlap, sub_zero, norm_vec2_eq_sqrt]
    simp only [pF, Matrix.cons_val_one, Matrix.cons_val_zero, mkVec2_apply_zero, mkVec2_apply_one]
    rw [show (-2 * Real.sqrt 3 : ℝ) ^ 2 + 6 ^ 2 = (4 * Real.sqrt 3) ^ 2 by nlinarith [hsqrt3_sq],
      Real.sqrt_sq (by positivity)]
  have hrel0 : realRelAngle pF pL 0 = -(Real.pi / 6) := by
    rw [realRelAngle_apply]
    refine planarAngle_eq_of_mem_Ioc (norm_pos_iff.mp (by rw [hnorm_pF0]; positivity))
      ⟨by linarith, by linarith⟩ ?_
    rw [hnorm_pF0, relPos_def, hlap, sub_zero]; ext k
    fin_cases k
    · simp [pF, Real.cos_neg, Real.cos_pi_div_six]; nlinarith [hsqrt3_sq]
    · simp [pF, Real.sin_neg, Real.sin_pi_div_six]; ring
  have hrel1 : realRelAngle pF pL 1 = 2 * Real.pi / 3 := by
    rw [realRelAngle_apply]
    refine planarAngle_eq_of_mem_Ioc (norm_pos_iff.mp (by rw [hnorm_pF1]; positivity))
      ⟨by linarith, by linarith⟩ ?_
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi / 2 + Real.pi / 6 by ring, Real.cos_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_pi_div_six]; ring
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi / 2 + Real.pi / 6 by ring, Real.sin_add,
        Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_pi_div_six]; ring
    rw [hnorm_pF1, relPos_def, hlap, sub_zero]; ext k
    fin_cases k
    · simp [pF, hcos]; ring
    · simp [pF, hsin]; nlinarith [hsqrt3_sq]
  have hinc0 : realIncludedAngle pF pL 0 = 5 * Real.pi / 6 := by
    rw [realIncludedAngle_apply, includedAngle_def, show cyclicNext (0 : Fin 4) = 1 by decide,
      hrel0, hrel1, angleWrapOffset_of_nonneg (by linarith), add_zero]; ring
  have herr0 : |realAngleErr P pF pL 0| = 2 / 3 := by
    rw [realAngleErr_apply, hinc0, show P.desiredAngles 0 = Real.pi / 2 by rfl,
      show (5 * Real.pi / 6) / (Real.pi / 2) - 1 = 2 / 3 by field_simp [hpi.ne']; ring,
      abs_of_pos (by norm_num)]
  have harcsin_eq : 2 * Real.arcsin (4 / 8) / (Real.pi / 2) = 2 / 3 := by
    rw [show (4 / 8 : ℝ) = 1 / 2 by norm_num, arcsin_half_eq_pi_div_six]
    field_simp [hpi.ne']; ring
  have harctan_lt : 2 * Real.arctan (4 / 8) / (Real.pi / 2) < |realAngleErr P pF pL 0| := by
    rw [herr0, ← harcsin_eq]
    have hlt := arctan_lt_arcsin_of_pos_lt_one (4 / 8) (by norm_num) (by norm_num)
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  exact ⟨hP, hsum_r, hr_norm, hest_rad, hest_ang, hrel0, hrel1, hinc0, herr0, harcsin_eq,
    harctan_lt⟩

/-- **Case-1 counterexample to `ε < ρ_d` without wrap-avoidance**: for $n = 3$, $\rho_d = 8$,
$\mathbf{a} = [\pi/6, \pi/6, 5\pi/3]^T$, and $\varepsilon = 4 < \rho_d$ with zero-mean estimator
offsets of norm $\le 4$, $z_i = 0$, and $\delta_i = 0$, follower `1`'s real angle crosses behind
follower `0`'s real angle so `realIncludedAngle` wraps by $2\pi$ to $11\pi/6$, giving
$|e_{\delta,0}| = 10 > 2 = 2 \arcsin(4/8) / (\pi/6)$. -/
theorem theorem5_wrap_counterexample :
    let P : SpacingPattern 3 := ⟨1, 8, ![Real.pi / 6, Real.pi / 6, 5 * Real.pi / 3]⟩
    let pL : Fin 1 → Vec2 := fun _ ↦ 0
    let r : Fin 3 → Vec2 :=
      ![mkVec2 (-2) (2 * Real.sqrt 3), mkVec2 0 (-4), mkVec2 2 (4 - 2 * Real.sqrt 3)]
    let pF : Fin 3 → Vec2 :=
      ![r 0 + mkVec2 8 0, r 1 + mkVec2 (4 * Real.sqrt 3) 4, r 2 + mkVec2 4 (4 * Real.sqrt 3)]
    IsAdmissiblePattern P pL ∧
      ((3 : ℝ)⁻¹ • ∑ i : Fin 3, r i = leaderAveragePos pL) ∧
      (∀ i : Fin 3, ‖r i - leaderAveragePos pL‖ ≤ 4) ∧
      (4 : ℝ) < P.desiredRadius ∧
      (∀ i : Fin 3, estRadiusErr P pF r i = 0) ∧
      (∀ i : Fin 3, estAngleErr P pF r i = 0) ∧
      realRelAngle pF pL 0 = Real.pi / 6 ∧
      realRelAngle pF pL 1 = 0 ∧
      realIncludedAngle pF pL 0 = 11 * Real.pi / 6 ∧
      |realAngleErr P pF pL 0| = 10 ∧
      2 * Real.arcsin (4 / 8) / (Real.pi / 6) = 2 ∧
      2 * Real.arcsin (4 / 8) / (Real.pi / 6) < |realAngleErr P pF pL 0| := by
  intro P pL r pF
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlap : leaderAveragePos pL = 0 := by simp [leaderAveragePos_def, pL]
  have hP : IsAdmissiblePattern P pL := by
    refine ⟨zero_lt_one, by norm_num [P], fun i ↦ by fin_cases i <;> (dsimp [P]; positivity),
      by simp [P, Fin.sum_univ_three]; ring, fun _ ↦ by rw [hlap]; simp [pL, P]⟩
  have hsum_r : (3 : ℝ)⁻¹ • ∑ i : Fin 3, r i = leaderAveragePos pL := by
    rw [hlap]; ext k
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Fin.sum_univ_three]
    change (3 : ℝ)⁻¹ * (r 0 k + r 1 k + r 2 k) = 0
    fin_cases k <;> (dsimp [r]; ring)
  have hr_norm : ∀ i : Fin 3, ‖r i - leaderAveragePos pL‖ ≤ 4 := by
    intro i; rw [hlap, sub_zero, norm_vec2_eq_sqrt]
    fin_cases i
    · dsimp [r]; rw [show (-2 : ℝ) ^ 2 + (2 * Real.sqrt 3) ^ 2 = 4 ^ 2 by nlinarith [hsqrt3_sq],
        Real.sqrt_sq (by norm_num)]
    · dsimp [r]; rw [show (0 : ℝ) ^ 2 + (-4) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · dsimp [r]
      have hle : (2 : ℝ) ^ 2 + (4 - 2 * Real.sqrt 3) ^ 2 ≤ 4 ^ 2 := by
        nlinarith [hsqrt3_sq, hsqrt3_gt]
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
  have hest_diff : estRelPos pF r 0 = mkVec2 8 0 ∧
      estRelPos pF r 1 = mkVec2 (4 * Real.sqrt 3) 4 ∧
      estRelPos pF r 2 = mkVec2 4 (4 * Real.sqrt 3) := by
    refine ⟨?_, ?_, ?_⟩ <;> · ext k; fin_cases k <;> simp [estRelPos_apply, pF, r]
  have hθ_est : estRelAngle pF r 0 = 0 ∧ estRelAngle pF r 1 = Real.pi / 6 ∧
      estRelAngle pF r 2 = Real.pi / 3 := by
    have h0 := (estPolar_mkVec2_8 (estRelPos pF r 0) 0 ⟨by linarith, hpi.le⟩
      (by rw [hest_diff.1]; ext k; fin_cases k <;> simp)).2.2
    have h1 := (estPolar_mkVec2_8 (estRelPos pF r 1) (Real.pi / 6) ⟨by linarith, by linarith⟩
      (by rw [hest_diff.2.1]; ext k; fin_cases k
          · simp [Real.cos_pi_div_six]; ring
          · simp [Real.sin_pi_div_six]; ring)).2.2
    have h2 := (estPolar_mkVec2_8 (estRelPos pF r 2) (Real.pi / 3) ⟨by linarith, by linarith⟩
      (by rw [hest_diff.2.2]; ext k; fin_cases k
          · simp [Real.cos_pi_div_three]; ring
          · simp [Real.sin_pi_div_three]; ring)).2.2
    exact ⟨by simpa [estRelAngle_apply] using h0, by simpa [estRelAngle_apply] using h1,
      by simpa [estRelAngle_apply] using h2⟩
  have hest_rad : ∀ i : Fin 3, estRadiusErr P pF r i = 0 := by
    intro i; rw [estRadiusErr_apply, estRadius_apply]
    fin_cases i
    · dsimp; rw [hest_diff.1, norm_vec2_eq_sqrt]; simp [P]
    · dsimp; rw [hest_diff.2.1, norm_vec2_eq_sqrt]
      simp only [mkVec2_apply_zero, mkVec2_apply_one, P]
      rw [show (4 * Real.sqrt 3) ^ 2 + 4 ^ 2 = 8 ^ 2 by nlinarith [hsqrt3_sq],
        Real.sqrt_sq (by norm_num), sub_self]
    · dsimp; rw [hest_diff.2.2, norm_vec2_eq_sqrt]
      simp only [mkVec2_apply_zero, mkVec2_apply_one, P]
      rw [show (4 : ℝ) ^ 2 + (4 * Real.sqrt 3) ^ 2 = 8 ^ 2 by nlinarith [hsqrt3_sq],
        Real.sqrt_sq (by norm_num), sub_self]
  have hest_ang : ∀ i : Fin 3, estAngleErr P pF r i = 0 := by
    intro i; rw [estAngleErr_apply, estIncludedAngle_apply, includedAngle_def]
    fin_cases i
    · dsimp; rw [hθ_est.1, hθ_est.2.1, sub_zero, angleWrapOffset_of_nonneg (by positivity),
        add_zero]; simp [P, hpi.ne']
    · dsimp; rw [hθ_est.2.1, hθ_est.2.2, angleWrapOffset_of_nonneg (by linarith), add_zero,
        show P.desiredAngles 1 = Real.pi / 6 by rfl, sub_eq_zero,
        div_eq_one_iff_eq (by positivity)]; ring
    · dsimp; rw [hθ_est.2.2, hθ_est.1, angleWrapOffset_of_neg (by linarith),
        show P.desiredAngles 2 = 5 * Real.pi / 3 by rfl, sub_eq_zero,
        div_eq_one_iff_eq (by positivity)]; ring
  have hnorm_pF0 : ‖relPos pF pL 0‖ = 4 * Real.sqrt 3 := by
    rw [relPos_def, hlap, sub_zero, norm_vec2_eq_sqrt]
    simp only [pF, r, Matrix.cons_val_zero, PiLp.add_apply, mkVec2_apply_zero, mkVec2_apply_one]
    rw [show (-2 + 8 : ℝ) ^ 2 + (2 * Real.sqrt 3 + 0) ^ 2 = (4 * Real.sqrt 3) ^ 2 by
      nlinarith [hsqrt3_sq], Real.sqrt_sq (by positivity)]
  have hnorm_pF1 : ‖relPos pF pL 1‖ = 4 * Real.sqrt 3 := by
    rw [relPos_def, hlap, sub_zero, norm_vec2_eq_sqrt]
    simp only [pF, r, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply, mkVec2_apply_zero,
      mkVec2_apply_one]
    rw [show (0 + 4 * Real.sqrt 3 : ℝ) ^ 2 + (-4 + 4) ^ 2 = (4 * Real.sqrt 3) ^ 2 by
      nlinarith [hsqrt3_sq], Real.sqrt_sq (by positivity)]
  have hrel0 : realRelAngle pF pL 0 = Real.pi / 6 := by
    rw [realRelAngle_apply]
    refine planarAngle_eq_of_mem_Ioc (norm_pos_iff.mp (by rw [hnorm_pF0]; positivity))
      ⟨by linarith, by linarith⟩ ?_
    rw [hnorm_pF0, relPos_def, hlap, sub_zero]; ext k
    fin_cases k
    · simp [pF, r, Real.cos_pi_div_six]; nlinarith [hsqrt3_sq]
    · simp [pF, r, Real.sin_pi_div_six]; ring
  have hrel1 : realRelAngle pF pL 1 = 0 := by
    rw [realRelAngle_apply]
    refine planarAngle_eq_of_mem_Ioc (norm_pos_iff.mp (by rw [hnorm_pF1]; positivity))
      ⟨by linarith, hpi.le⟩ ?_
    rw [hnorm_pF1, relPos_def, hlap, sub_zero]; ext k
    fin_cases k <;> simp [pF, r]
  have hinc0 : realIncludedAngle pF pL 0 = 11 * Real.pi / 6 := by
    rw [realIncludedAngle_apply, includedAngle_def, show cyclicNext (0 : Fin 3) = 1 by decide,
      hrel0, hrel1, angleWrapOffset_of_neg (by linarith)]; ring
  have herr0 : |realAngleErr P pF pL 0| = 10 := by
    rw [realAngleErr_apply, hinc0, show P.desiredAngles 0 = Real.pi / 6 by rfl,
      show (11 * Real.pi / 6) / (Real.pi / 6) - 1 = 10 by field_simp [hpi.ne']; ring,
      abs_of_pos (by norm_num)]
  have harcsin_eq : 2 * Real.arcsin (4 / 8) / (Real.pi / 6) = 2 := by
    rw [show (4 / 8 : ℝ) = 1 / 2 by norm_num, arcsin_half_eq_pi_div_six]
    field_simp [hpi.ne']
  exact ⟨hP, hsum_r, hr_norm, by norm_num [P], hest_rad, hest_ang, hrel0, hrel1, hinc0, herr0,
    harcsin_eq, by linarith⟩

/-! ### 4. Repaired Theorem 5 and Problem 1 -/

private lemma sharp_bounds_of_settled {n m : ℕ} [NeZero n] (hn : 2 ≤ n)
    {P : SpacingPattern n} (hρd : 0 < P.desiredRadius) (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {pF : Fin n → Vec2} {pL : Fin m → Vec2} {r : Fin n → Vec2} {ε : ℝ}
    (hε_pos : 0 < ε) (hest : ∀ j : Fin n, ‖r j - leaderAveragePos pL‖ ≤ ε)
    (hz : ∀ j : Fin n, estRadiusErr P pF r j = 0)
    (hδ : ∀ j : Fin n, estAngleErr P pF r j = 0)
    (hsmall : ∀ i : Fin n, ε < P.desiredRadius *
      Real.sin (min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2))
    (i : Fin n) :
    let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty P.desiredAngles
    let ε_ρ : ℝ := 2 * ε
    let ε_δ : ℝ := 2 * (2 * Real.arcsin (ε / P.desiredRadius) / a_min)
    0 < ε_ρ ∧ 0 < ε_δ ∧
      |realRadiusErr P pF pL i| ≤ ε ∧
      |realAngleErr P pF pL i| ≤ 2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i ∧
      |realRadiusErr P pF pL i| < ε_ρ ∧
      |realAngleErr P pF pL i| < ε_δ := by
  intro a_min ε_ρ ε_δ
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ ha_pos j
  have hε_lt_ρd : ε < P.desiredRadius :=
    (hsmall ⟨0, NeZero.pos n⟩).trans_le (mul_le_of_le_one_right hρd.le (Real.sin_le_one _))
  have harcsin_pos : 0 < Real.arcsin (ε / P.desiredRadius) := by
    simpa [Real.arcsin_zero] using Real.arcsin_lt_arcsin (by norm_num) (div_pos hε_pos hρd)
      ((div_le_one hρd).mpr hε_lt_ρd.le)
  have hrad_eq : ∀ j : Fin n, estRadius pF r j = P.desiredRadius := fun j ↦ by
    have hzj := hz j; rw [estRadiusErr_apply] at hzj; linarith
  have hrad_real : |realRadiusErr P pF pL i| ≤ ε :=
    (abs_realRadiusErr_le_of_estRadius_eq P pF pL r i (hrad_eq i)).trans (hest i)
  have hang_real : |realAngleErr P pF pL i| ≤
      2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i :=
    (realIncludedAngle_perturbation_bound P pF pL r i hρd (ha_pos i)
      (desiredAngles_lt_two_pi hn ha_pos ha_sum i) (hrad_eq i) (hrad_eq (cyclicNext i)) (hδ i)
      (hest i) (hest (cyclicNext i)) (hsmall i)).2
  have hdiv_le : 2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i ≤
      2 * Real.arcsin (ε / P.desiredRadius) / a_min :=
    div_le_div_of_nonneg_left (by positivity) ha_min_pos (Finset.inf'_le _ (Finset.mem_univ i))
  have hlt_εδ : 2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i < ε_δ := by
    have hpos_min : 0 < 2 * Real.arcsin (ε / P.desiredRadius) / a_min := by positivity
    dsimp [ε_δ]; linarith
  exact ⟨by dsimp [ε_ρ]; positivity, by dsimp [ε_δ]; positivity, hrad_real, hang_real,
    hrad_real.trans_lt (by dsimp [ε_ρ]; linarith), hang_real.trans_lt hlt_εδ⟩

private lemma estRadiusLyapunov_t2_nonneg {n : ℕ} (P : SpacingPattern n) (pF₀ r₀ : Fin n → Vec2)
    {k_z α₂ : ℝ} (hk_z : 0 < k_z) (hα₂ : 1 < α₂) :
    0 ≤ (2 * α₂ / (k_z * (α₂ - 1))) *
      (estRadiusLyapunov P pF₀ r₀) ^ ((α₂ - 1) / (2 * α₂)) := by
  have hV := estRadiusLyapunov_nonneg P pF₀ r₀
  have h1 : 0 < α₂ := by linarith
  have h2 : 0 < α₂ - 1 := by linarith
  positivity

/-- **Repaired Theorem 5 (, sharp post-$T_2$ form)**:
under Assumptions 1–3, continuous estimator stability, closed-loop enclosing control, cyclic
CCW ordering at $T_2$, and the wrap-avoidance condition
$\varepsilon < \rho_d \sin(\min(a_i, 2\pi - a_i) / 2)$, both real tracking errors satisfy the sharp
bounds $|e_{\rho,i}| \le \varepsilon < \varepsilon_\rho$ and
$|e_{\delta,i}| \le 2 \arcsin(\varepsilon / \rho_d) / a_i < \varepsilon_\delta$ for all
$t \ge \max(T_1, T_3)$ and hence all $t > T_1 + T_2 + T_3$. -/
theorem realErrors_finiteTime_bounded_sharp {n m : ℕ} [NeZero n] [NeZero m] (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : UndirectedConnectedTopology G)
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] (hobs : LeastObservation obs)
    {pL vL : ℝ → Fin m → Vec2} {β : ℝ} (hv : BoundedLeaderVelocity m vL β)
    (hp : IsLeaderTrajectory m pL vL)
    {P : SpacingPattern n} (hρd : 0 < P.desiredRadius)
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {k_e α₁ η k_z α₂ k_δ α₃ : ℝ} (hk_e : 0 < k_e) (hα₁ : 1 < α₁) (hη : 0 < η)
    (hk_z : 0 < k_z) (hα₂ : 1 < α₂) (hk_δ : 0 < k_δ) (hα₃ : 1 < α₃)
    {Φ r pF rDot : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r)
    (hinit : ∑ i : Fin n, Φ 0 i = 0)
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    (hord :
      let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
      let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
      IsStrictCyclicCCWOrder (estRelAngle (pF T₂) (r T₂)))
    (hsmall :
      let ε : ℝ := estimatorAccuracyBound n β k_e α₁ η
      ∀ i : Fin n, ε < P.desiredRadius *
        Real.sin (min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2)) :
    let T₁ : ℝ := 2 * Real.sqrt (max (estimatorLyapunov (r 0) -
      estimatorSublevelBound n β k_e α₁ η) 0) / η
    let ε : ℝ := estimatorAccuracyBound n β k_e α₁ η
    let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
    let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
    let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty P.desiredAngles
    let ε_ρ : ℝ := 2 * ε
    let ε_δ : ℝ := 2 * (2 * Real.arcsin (ε / P.desiredRadius) / a_min)
    0 ≤ T₁ ∧ 0 ≤ T₂ ∧ 0 < ε ∧ 0 < ε_ρ ∧ 0 < ε_δ ∧
      ∃ T₃ ≥ T₂,
        (∀ t ≥ max T₁ T₃, ∀ i : Fin n,
          ‖r t i - leaderAveragePos (pL t)‖ ≤ ε ∧
          estRadiusErr P (pF t) (r t) i = 0 ∧
          estAngleErr P (pF t) (r t) i = 0 ∧
          |realRadiusErr P (pF t) (pL t) i| ≤ ε ∧
          |realAngleErr P (pF t) (pL t) i| ≤
            2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i ∧
          |realRadiusErr P (pF t) (pL t) i| < ε_ρ ∧
          |realAngleErr P (pF t) (pL t) i| < ε_δ) ∧
        (∀ t > T₁ + T₂ + T₃, ∀ i : Fin n,
          |realRadiusErr P (pF t) (pL t) i| < ε_ρ ∧
          |realAngleErr P (pF t) (pL t) i| < ε_δ) := by
  intro T₁ ε V_z T₂ a_min ε_ρ ε_δ
  have hT₁_nn : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hT₂_nn : 0 ≤ T₂ := estRadiusLyapunov_t2_nonneg P (pF 0) (r 0) hk_z hα₂
  have hε_pos : 0 < ε := estimatorAccuracyBound_pos hv.1.le hk_e hη
  obtain ⟨hz_zero, _, T₃, hT₃_ge, hδ_zero⟩ := enclosingController_finiteTime_postT2 hn hρd ha_pos
    ha_sum hk_z hα₂ hk_δ hα₃ hcl hord
  have hT₃_nn : 0 ≤ T₃ := hT₂_nn.trans hT₃_ge
  have hest_of : ∀ t ≥ T₁, ∀ j : Fin n, ‖r t j - leaderAveragePos (pL t)‖ ≤ ε := fun t ht j ↦ by
    have hgen := continuousEstimator_bounded_of_general_init hG hobs hv hp hk_e hα₁ hη htraj
      t ht j
    rwa [hinit, smul_zero, norm_zero, add_zero] at hgen
  have h0 : Fin n := ⟨0, NeZero.pos n⟩
  have hb0 := sharp_bounds_of_settled hn hρd ha_pos ha_sum hε_pos
    (hest_of (max T₁ T₃) (le_max_left _ _)) (hz_zero (max T₁ T₃) (hT₃_ge.trans (le_max_right _ _)))
    (hδ_zero (max T₁ T₃) (le_max_right _ _)) hsmall h0
  refine ⟨hT₁_nn, hT₂_nn, hε_pos, hb0.1, hb0.2.1, T₃, hT₃_ge, fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
  · have ht₁ : T₁ ≤ t := (le_max_left T₁ T₃).trans ht
    have ht₃ : T₃ ≤ t := (le_max_right T₁ T₃).trans ht
    have ht₂ : T₂ ≤ t := hT₃_ge.trans ht₃
    have hbs := sharp_bounds_of_settled hn hρd ha_pos ha_sum hε_pos (hest_of t ht₁)
      (hz_zero t ht₂) (hδ_zero t ht₃) hsmall i
    exact ⟨hest_of t ht₁ i, hz_zero t ht₂ i, hδ_zero t ht₃ i, hbs.2.2.1, hbs.2.2.2.1,
      hbs.2.2.2.2.1, hbs.2.2.2.2.2⟩
  · have hmax_le : max T₁ T₃ ≤ t := by
      have : max T₁ T₃ ≤ T₁ + T₂ + T₃ := max_le (by linarith) (by linarith)
      linarith
    have ht₁ : T₁ ≤ t := (le_max_left T₁ T₃).trans hmax_le
    have ht₃ : T₃ ≤ t := (le_max_right T₁ T₃).trans hmax_le
    have ht₂ : T₂ ≤ t := hT₃_ge.trans ht₃
    have hbs := sharp_bounds_of_settled hn hρd ha_pos ha_sum hε_pos (hest_of t ht₁)
      (hz_zero t ht₂) (hδ_zero t ht₃) hsmall i
    exact ⟨hbs.2.2.2.2.1, hbs.2.2.2.2.2⟩

/-- Equal-initial-radii variant of `realErrors_finiteTime_bounded_sharp` where cyclic CCW ordering
at $t = 0$ propagates automatically to all $t \ge 0$. -/
theorem realErrors_finiteTime_bounded_sharp_equal_init_radii {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : UndirectedConnectedTopology G)
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] (hobs : LeastObservation obs)
    {pL vL : ℝ → Fin m → Vec2} {β : ℝ} (hv : BoundedLeaderVelocity m vL β)
    (hp : IsLeaderTrajectory m pL vL)
    {P : SpacingPattern n} (hρd : 0 < P.desiredRadius)
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {k_e α₁ η k_z α₂ k_δ α₃ : ℝ} (hk_e : 0 < k_e) (hα₁ : 1 < α₁) (hη : 0 < η)
    (hk_z : 0 < k_z) (hα₂ : 1 < α₂) (hk_δ : 0 < k_δ) (hα₃ : 1 < α₃)
    {Φ r pF rDot : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r)
    (hinit : ∑ i : Fin n, Φ 0 i = 0)
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_eq : ∀ i : Fin n, estRadius (pF 0) (r 0) i = ρ₀)
    (hord₀ : IsStrictCyclicCCWOrder (estRelAngle (pF 0) (r 0)))
    (hsmall : ∀ i : Fin n, estimatorAccuracyBound n β k_e α₁ η < P.desiredRadius *
      Real.sin (min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2)) :
    (∀ t ≥ 0, IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t))) ∧
      ∃ T₁ ≥ 0, ∃ T₂ ≥ 0, ∃ T₃ ≥ T₂,
        let ε : ℝ := estimatorAccuracyBound n β k_e α₁ η
        ∀ t ≥ max T₁ T₃, ∀ i : Fin n,
          |realRadiusErr P (pF t) (pL t) i| ≤ ε ∧
          |realAngleErr P (pF t) (pL t) i| ≤
            2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i := by
  have hord_all := (enclosingController_finiteTime_equal_init_radii hn hρd ha_pos ha_sum hk_z hα₂
    hk_δ hα₃ hcl hρ₀_pos hρ₀_eq hord₀).1
  have hT₂_nn := estRadiusLyapunov_t2_nonneg P (pF 0) (r 0) hk_z hα₂
  obtain ⟨hT₁_nn, _, _, _, _, T₃, hT₃_ge, hsharp, _⟩ := realErrors_finiteTime_bounded_sharp hn hG
    hobs hv hp hρd ha_pos ha_sum hk_e hα₁ hη hk_z hα₂ hk_δ hα₃ htraj hinit hcl
    (hord_all _ hT₂_nn) hsmall
  refine ⟨hord_all, _, hT₁_nn, _, hT₂_nn, T₃, hT₃_ge, fun t ht i ↦ ?_⟩
  exact ⟨(hsharp t ht i).2.2.2.1, (hsharp t ht i).2.2.2.2.1⟩

/-- Heterogeneous-initial-radii variant of `realErrors_finiteTime_bounded_sharp` using the
$[0, T_2]$ angular-drift margin to preserve cyclic CCW ordering. -/
theorem realErrors_finiteTime_bounded_sharp_hetero_margin {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : UndirectedConnectedTopology G)
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] (hobs : LeastObservation obs)
    {pL vL : ℝ → Fin m → Vec2} {β : ℝ} (hv : BoundedLeaderVelocity m vL β)
    (hp : IsLeaderTrajectory m pL vL)
    {P : SpacingPattern n} (hρd : 0 < P.desiredRadius)
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {k_e α₁ η k_z α₂ k_δ α₃ : ℝ} (hk_e : 0 < k_e) (hα₁ : 1 < α₁) (hη : 0 < η)
    (hk_z : 0 < k_z) (hα₂ : 1 < α₂) (hk_δ : 0 < k_δ) (hα₃ : 1 < α₃)
    {Φ r pF rDot : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r)
    (hinit : ∑ i : Fin n, Φ 0 i = 0)
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot)
    (hord₀ : IsStrictCyclicCCWOrder (estRelAngle (pF 0) (r 0)))
    (hmargin :
      let V_z : ℝ := estRadiusLyapunov P (pF 0) (r 0)
      let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) * V_z ^ ((α₂ - 1) / (2 * α₂))
      let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty P.desiredAngles
      let M_δ : ℝ := 2 * Real.pi / a_min - 1
      let ρ_min : ℝ := min P.desiredRadius
        (Finset.univ.inf' Finset.univ_nonempty (estRadius (pF 0) (r 0)))
      let ρ_max : ℝ := max P.desiredRadius
        (Finset.univ.sup' Finset.univ_nonempty (estRadius (pF 0) (r 0)))
      let θ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (estIncludedAngle (pF 0) (r 0))
      T₂ * (2 * k_δ * M_δ ^ (1 / α₃) / ρ_min +
        |P.desiredAngularVel| * (ρ_max - ρ_min) / ρ_min ^ 2) < θ_min)
    (hsmall : ∀ i : Fin n, estimatorAccuracyBound n β k_e α₁ η < P.desiredRadius *
      Real.sin (min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2)) :
    (∀ t ≥ 0, IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t))) ∧
      ∃ T₁ ≥ 0, ∃ T₂ ≥ 0, ∃ T₃ ≥ T₂,
        let ε : ℝ := estimatorAccuracyBound n β k_e α₁ η
        ∀ t ≥ max T₁ T₃, ∀ i : Fin n,
          |realRadiusErr P (pF t) (pL t) i| ≤ ε ∧
          |realAngleErr P (pF t) (pL t) i| ≤
            2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i := by
  have hord_all := (enclosingController_finiteTime_hetero_margin hn hρd ha_pos ha_sum hk_z hα₂
    hk_δ hα₃ hcl hord₀ hmargin).1
  have hT₂_nn := estRadiusLyapunov_t2_nonneg P (pF 0) (r 0) hk_z hα₂
  obtain ⟨hT₁_nn, _, _, _, _, T₃, hT₃_ge, hsharp, _⟩ := realErrors_finiteTime_bounded_sharp hn hG
    hobs hv hp hρd ha_pos ha_sum hk_e hα₁ hη hk_z hα₂ hk_δ hα₃ htraj hinit hcl
    (hord_all _ hT₂_nn) hsmall
  refine ⟨hord_all, _, hT₁_nn, _, hT₂_nn, T₃, hT₃_ge, fun t ht i ↦ ?_⟩
  exact ⟨(hsharp t ht i).2.2.2.1, (hsharp t ht i).2.2.2.2.1⟩

/-- **Unconditional Theorem 5**: without assuming small
estimator accuracy $\varepsilon < \rho_d$ or cyclic ordering, the real radial tracking error still
settles inside $[-\varepsilon, \varepsilon] \subset (-2\varepsilon, 2\varepsilon)$ in finite time
and the wrapped included-angle error is always bounded by $2\pi / a_i$. -/
theorem realErrors_finiteTime_bounded {n m : ℕ} [NeZero n] [NeZero m] (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : UndirectedConnectedTopology G)
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] (hobs : LeastObservation obs)
    {pL vL : ℝ → Fin m → Vec2} {β : ℝ} (hv : BoundedLeaderVelocity m vL β)
    (hp : IsLeaderTrajectory m pL vL)
    {P : SpacingPattern n} (_hρd : 0 < P.desiredRadius)
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {k_e α₁ η k_z α₂ k_δ α₃ : ℝ} (hk_e : 0 < k_e) (hα₁ : 1 < α₁) (hη : 0 < η)
    (hk_z : 0 < k_z) (hα₂ : 1 < α₂) (_hk_δ : 0 < k_δ) (_hα₃ : 1 < α₃)
    {Φ r pF rDot : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e α₁ Φ r)
    (hinit : ∑ i : Fin n, Φ 0 i = 0)
    (hcl : IsEnclosingClosedLoop P k_z α₂ k_δ α₃ pF r rDot) :
    ∃ T₁ ≥ 0, ∃ T₂ ≥ 0, ∃ T₃ ≥ 0, ∃ ε_ρ > 0, ∃ ε_δ > 0,
      ∀ t > T₁ + T₂ + T₃, ∀ i : Fin n,
        |realRadiusErr P (pF t) (pL t) i| < ε_ρ ∧
        |realAngleErr P (pF t) (pL t) i| < 2 * Real.pi / P.desiredAngles i ∧
        |realAngleErr P (pF t) (pL t) i| < ε_δ := by
  let T₁ : ℝ := 2 * Real.sqrt (max (estimatorLyapunov (r 0) -
    estimatorSublevelBound n β k_e α₁ η) 0) / η
  let ε : ℝ := estimatorAccuracyBound n β k_e α₁ η
  let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) *
    (estRadiusLyapunov P (pF 0) (r 0)) ^ ((α₂ - 1) / (2 * α₂))
  let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty P.desiredAngles
  have hT₁_nn : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hT₂_nn : 0 ≤ T₂ := estRadiusLyapunov_t2_nonneg P (pF 0) (r 0) hk_z hα₂
  have hε_pos : 0 < ε := estimatorAccuracyBound_pos hv.1.le hk_e hη
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha_pos i
  have hpi : 0 < Real.pi := Real.pi_pos
  have hz := estRadiusErr_finiteTime_zero hcl hk_z hα₂
  refine ⟨T₁, hT₁_nn, T₂, hT₂_nn, 0, le_rfl, 2 * ε, by positivity,
    2 * Real.pi / a_min + 1, by positivity, fun t ht i ↦ ?_⟩
  have ht₁ : T₁ ≤ t := by linarith
  have ht₂ : T₂ ≤ t := by linarith
  have hest : ‖r t i - leaderAveragePos (pL t)‖ ≤ ε := by
    have hgen := continuousEstimator_bounded_of_general_init hG hobs hv hp hk_e hα₁ hη htraj
      t ht₁ i
    rwa [hinit, smul_zero, norm_zero, add_zero] at hgen
  have hrad : estRadius (pF t) (r t) i = P.desiredRadius := by
    have hzi := hz t ht₂ i; rw [estRadiusErr_apply] at hzi; linarith
  have hrad_err : |realRadiusErr P (pF t) (pL t) i| < 2 * ε := by
    have hle := (abs_realRadiusErr_le_of_estRadius_eq P (pF t) (pL t) (r t) i hrad).trans hest
    linarith
  have hmem := includedAngle_planarAngle_mem_Ico (relPos (pF t) (pL t)) i
  have hinc_nn : 0 ≤ realIncludedAngle (pF t) (pL t) i := by
    rw [realIncludedAngle_apply]; exact hmem.1
  have hinc_lt : realIncludedAngle (pF t) (pL t) i < 2 * Real.pi := by
    rw [realIncludedAngle_apply]; exact hmem.2
  have hai_lt : P.desiredAngles i < 2 * Real.pi := desiredAngles_lt_two_pi hn ha_pos ha_sum i
  have hratio_gt : 1 < 2 * Real.pi / P.desiredAngles i := (one_lt_div (ha_pos i)).mpr hai_lt
  have herr_lo : -(2 * Real.pi / P.desiredAngles i) < realAngleErr P (pF t) (pL t) i := by
    rw [realAngleErr_apply]
    have h0 : 0 ≤ realIncludedAngle (pF t) (pL t) i / P.desiredAngles i :=
      div_nonneg hinc_nn (ha_pos i).le
    linarith
  have herr_hi : realAngleErr P (pF t) (pL t) i < 2 * Real.pi / P.desiredAngles i := by
    rw [realAngleErr_apply]
    have hdiv : realIncludedAngle (pF t) (pL t) i / P.desiredAngles i <
        2 * Real.pi / P.desiredAngles i := div_lt_div_of_pos_right hinc_lt (ha_pos i)
    linarith
  have herr_abs : |realAngleErr P (pF t) (pL t) i| < 2 * Real.pi / P.desiredAngles i :=
    abs_lt.mpr ⟨herr_lo, herr_hi⟩
  have hdiv_le : 2 * Real.pi / P.desiredAngles i ≤ 2 * Real.pi / a_min :=
    div_le_div_of_nonneg_left (by positivity) ha_min_pos (Finset.inf'_le _ (Finset.mem_univ i))
  exact ⟨hrad_err, herr_abs, lt_trans (lt_of_lt_of_le herr_abs hdiv_le) (by linarith)⟩

/-- **Problem 1 (fixed-gain distributed finite-time enclosing)**: combines Theorem 3
(`continuousEstimator_finiteTime_bound`), the enclosing control law (eq. 14 via
`isEnclosingClosedLoop_of_estimator`), Theorem 4
(`enclosingController_finiteTime_equal_init_radii`), and repaired Theorem 5
(`realErrors_finiteTime_bounded_sharp`) to guarantee persistent cyclic CCW ordering and sharp
finite-time real tracking error bounds for all $t \ge \max(T_1, T_3)$. -/
theorem problem1_finiteTime_enclosing {n m : ℕ} [NeZero n] [NeZero m] (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : UndirectedConnectedTopology G)
    {obs : Fin n → Fin m → Prop} [DecidableRel obs] (hobs : LeastObservation obs)
    {pL vL : ℝ → Fin m → Vec2} {β : ℝ} (hv : BoundedLeaderVelocity m vL β)
    (hp : IsLeaderTrajectory m pL vL)
    {P : SpacingPattern n} (hP : IsAdmissiblePattern P (pL 0))
    {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
    (hp₁ : Odd p₁) (hq₁ : Odd q₁) (hq₁_pos : 0 < q₁) (hqp₁ : q₁ < p₁)
    (_hp₂ : Odd p₂) (_hq₂ : Odd q₂) (hq₂_pos : 0 < q₂) (hqp₂ : q₂ < p₂)
    (_hp₃ : Odd p₃) (_hq₃ : Odd q₃) (hq₃_pos : 0 < q₃) (hqp₃ : q₃ < p₃)
    {k_e η k_z k_δ : ℝ} (hk_e : 0 < k_e) (hη : 0 < η) (hk_z : 0 < k_z) (hk_δ : 0 < k_δ)
    {Φ r pF : ℝ → Fin n → Vec2}
    (htraj : IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r)
    (hinit : ∑ i : Fin n, Φ 0 i = 0)
    (hfol : IsFollowerTrajectory n pF
      (fun t ↦ enclosingCtrl P k_z ((p₂ : ℝ) / q₂) k_δ ((p₃ : ℝ) / q₃) (pF t) (r t)
        (estimatorStateDeriv G obs vL k_e ((p₁ : ℝ) / q₁) r t)))
    (hne : ∀ i : Fin n, ∀ t ≥ 0, estRelPos (pF t) (r t) i ≠ 0)
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_eq : ∀ i : Fin n, estRadius (pF 0) (r 0) i = ρ₀)
    (hord₀ : IsStrictCyclicCCWOrder (estRelAngle (pF 0) (r 0)))
    (hsmall : ∀ i : Fin n, estimatorAccuracyBound n β k_e ((p₁ : ℝ) / q₁) η < P.desiredRadius *
      Real.sin (min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2)) :
    let α₁ : ℝ := (p₁ : ℝ) / q₁
    let α₂ : ℝ := (p₂ : ℝ) / q₂
    let T₁ : ℝ := 2 * Real.sqrt (max (estimatorLyapunov (r 0) -
      estimatorSublevelBound n β k_e α₁ η) 0) / η
    let ε : ℝ := estimatorAccuracyBound n β k_e α₁ η
    let T₂ : ℝ := (2 * α₂ / (k_z * (α₂ - 1))) *
      (estRadiusLyapunov P (pF 0) (r 0)) ^ ((α₂ - 1) / (2 * α₂))
    let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty P.desiredAngles
    let ε_ρ : ℝ := 2 * ε
    let ε_δ : ℝ := 2 * (2 * Real.arcsin (ε / P.desiredRadius) / a_min)
    0 ≤ T₁ ∧ 0 ≤ T₂ ∧ 0 < ε ∧
      (∀ t ≥ 0, IsStrictCyclicCCWOrder (estRelAngle (pF t) (r t))) ∧
      ∃ T₃ ≥ T₂,
        (∀ t ≥ max T₁ T₃, ∀ i : Fin n,
          ‖r t i - leaderAveragePos (pL t)‖ ≤ ε ∧
          estRadiusErr P (pF t) (r t) i = 0 ∧
          estAngleErr P (pF t) (r t) i = 0 ∧
          |realRadiusErr P (pF t) (pL t) i| ≤ ε ∧
          |realAngleErr P (pF t) (pL t) i| ≤
            2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i) ∧
        (∀ t > T₁ + T₂ + T₃, ∀ i : Fin n,
          |realRadiusErr P (pF t) (pL t) i| < ε_ρ ∧
          |realAngleErr P (pF t) (pL t) i| < ε_δ) := by
  have hP' := (isAdmissiblePattern_iff).mp hP
  have hρd : 0 < P.desiredRadius := hP'.2.1
  have ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i := hP'.2.2.1
  have ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi := hP'.2.2.2.1
  have hα₁ : 1 < (p₁ : ℝ) / q₁ :=
    (one_lt_div (by exact_mod_cast hq₁_pos)).mpr (by exact_mod_cast hqp₁)
  have hα₂ : 1 < (p₂ : ℝ) / q₂ :=
    (one_lt_div (by exact_mod_cast hq₂_pos)).mpr (by exact_mod_cast hqp₂)
  have hα₃ : 1 < (p₃ : ℝ) / q₃ :=
    (one_lt_div (by exact_mod_cast hq₃_pos)).mpr (by exact_mod_cast hqp₃)
  have hcl := isEnclosingClosedLoop_of_estimator htraj hp hfol hne
  have hest_bd := continuousEstimator_finiteTime_bound hG hobs hv hp hp₁ hq₁ hq₁_pos hqp₁ hk_e hη
    htraj hinit
  have hord_all := (enclosingController_finiteTime_equal_init_radii hn hρd ha_pos ha_sum hk_z hα₂
    hk_δ hα₃ hcl hρ₀_pos hρ₀_eq hord₀).1
  obtain ⟨_, hT₂_nn, hε_pos, _, _, T₃, hT₃_ge, hsharp, hstrict⟩ :=
    realErrors_finiteTime_bounded_sharp hn hG hobs hv hp hρd ha_pos ha_sum hk_e hα₁ hη hk_z hα₂
      hk_δ hα₃ htraj hinit hcl (hord_all _ (estRadiusLyapunov_t2_nonneg P (pF 0) (r 0) hk_z hα₂))
      hsmall
  refine ⟨hest_bd.1, hT₂_nn, hε_pos, hord_all, T₃, hT₃_ge, fun t ht i ↦ ?_, hstrict⟩
  have hb := hsharp t ht i
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩

/-- Parameter tunability for Problem 1: choosing `k_e` sufficiently large guarantees the
wrap-avoidance condition and enforces any prescribed positive tolerances `(ε_ρ, ε_δ)` on the
sharp radial and angular error bounds. -/
theorem continuousEstimator_tunable_enclosing_bounds {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {P : SpacingPattern n} (hρd : 0 < P.desiredRadius)
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {β α₁ η ε_ρ ε_δ : ℝ} (hβ : 0 ≤ β) (hα₁ : 0 < α₁) (hη : 0 < η)
    (hερ : 0 < ε_ρ) (hεδ : 0 < ε_δ) :
    ∃ K_e > 0, ∀ k_e ≥ K_e,
      let ε : ℝ := estimatorAccuracyBound n β k_e α₁ η
      (∀ i : Fin n, ε < P.desiredRadius *
        Real.sin (min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2)) ∧
      ε < ε_ρ ∧
      ∀ i : Fin n, 2 * Real.arcsin (ε / P.desiredRadius) / P.desiredAngles i < ε_δ := by
  let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty P.desiredAngles
  let m_min : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun i ↦ min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i)
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha_pos i
  have hm_pos : 0 < m_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    lt_min (ha_pos i) (sub_pos.mpr (desiredAngles_lt_two_pi hn ha_pos ha_sum i))
  have hm_le_pi : m_min ≤ Real.pi := by
    have hm0 := Finset.inf'_le (fun i ↦ min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i))
      (Finset.mem_univ (⟨0, NeZero.pos n⟩ : Fin n))
    linarith [min_le_left (P.desiredAngles ⟨0, NeZero.pos n⟩)
      (2 * Real.pi - P.desiredAngles ⟨0, NeZero.pos n⟩),
      min_le_right (P.desiredAngles ⟨0, NeZero.pos n⟩)
      (2 * Real.pi - P.desiredAngles ⟨0, NeZero.pos n⟩)]
  have hsin_wrap : 0 < Real.sin (m_min / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  let θ_ang : ℝ := min (a_min * ε_δ / 4) (Real.pi / 2)
  have hθ_pos : 0 < θ_ang := lt_min (by positivity) (by positivity)
  have hθ_le : θ_ang ≤ Real.pi / 2 := min_le_right _ _
  have hsin_ang : 0 < Real.sin θ_ang :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos]))
  let ε_target : ℝ := min (ε_ρ / 2)
    (min (P.desiredRadius * Real.sin (m_min / 2) / 2) (P.desiredRadius * Real.sin θ_ang))
  have hεt_pos : 0 < ε_target := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨K_e, hKe_pos, hKe⟩ := continuousEstimator_tunable_accuracy (n := n) hβ hα₁ hη hεt_pos
  refine ⟨K_e, hKe_pos, fun k_e hk_ge ↦ ?_⟩
  have hε_le : estimatorAccuracyBound n β k_e α₁ η ≤ ε_target := hKe k_e hk_ge
  have hε_nn : 0 ≤ estimatorAccuracyBound n β k_e α₁ η := by
    rw [estimatorAccuracyBound_apply]; exact Real.sqrt_nonneg _
  refine ⟨fun i ↦ ?_, hε_le.trans_lt ((min_le_left _ _).trans_lt (by linarith)), fun i ↦ ?_⟩
  · have hm_le_i : m_min / 2 ≤ min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2 :=
      div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (by norm_num)
    have hi_le_pi2 :
        min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2 ≤ Real.pi / 2 := by
      linarith [min_le_left (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i),
        min_le_right (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i)]
    have hsin_le : Real.sin (m_min / 2) ≤
        Real.sin (min (P.desiredAngles i) (2 * Real.pi - P.desiredAngles i) / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hi_le_pi2 hm_le_i
    have h1 : estimatorAccuracyBound n β k_e α₁ η ≤ P.desiredRadius * Real.sin (m_min / 2) / 2 :=
      hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : P.desiredRadius * Real.sin (m_min / 2) / 2 < P.desiredRadius * Real.sin (m_min / 2) :=
      by linarith [mul_pos hρd hsin_wrap]
    exact lt_of_lt_of_le (h1.trans_lt h2) (mul_le_mul_of_nonneg_left hsin_le hρd.le)
  · have h3 : estimatorAccuracyBound n β k_e α₁ η ≤ P.desiredRadius * Real.sin θ_ang :=
      hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hdiv_le : estimatorAccuracyBound n β k_e α₁ η / P.desiredRadius ≤ Real.sin θ_ang :=
      (div_le_iff₀ hρd).mpr (by linarith)
    have harc : Real.arcsin (estimatorAccuracyBound n β k_e α₁ η / P.desiredRadius) ≤ θ_ang := by
      have h := Real.arcsin_le_arcsin hdiv_le
      rwa [Real.arcsin_sin (by linarith [Real.pi_pos, hθ_pos]) hθ_le] at h
    have harc_le : 2 * Real.arcsin (estimatorAccuracyBound n β k_e α₁ η / P.desiredRadius) ≤
        a_min * ε_δ / 2 := by
      linarith [harc.trans (min_le_left (a_min * ε_δ / 4) (Real.pi / 2))]
    have hdiv_ang : 2 * Real.arcsin (estimatorAccuracyBound n β k_e α₁ η / P.desiredRadius) /
        P.desiredAngles i ≤ (a_min * ε_δ / 2) / a_min :=
      div_le_div₀ (by positivity) harc_le ha_min_pos (Finset.inf'_le _ (Finset.mem_univ i))
    have heq : (a_min * ε_δ / 2) / a_min = ε_δ / 2 := by field_simp [ha_min_pos.ne']
    linarith [hdiv_ang.trans_eq heq]

/-- Tunable **Problem 1** corollary: for any prescribed positive real tolerances `(ε_ρ, ε_δ)`,
choosing the estimator gain `k_e ≥ K_e` guarantees both `|realRadiusErr| < ε_ρ` and
`|realAngleErr| < ε_δ` in finite time. -/
theorem problem1_finiteTime_enclosing_tunable {n m : ℕ} [NeZero n] [NeZero m] (hn : 2 ≤ n)
    {P : SpacingPattern n} (hρd : 0 < P.desiredRadius)
    (ha_pos : ∀ i : Fin n, 0 < P.desiredAngles i)
    (ha_sum : ∑ i : Fin n, P.desiredAngles i = 2 * Real.pi)
    {β : ℝ} (hβ : 0 < β) {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
    (hp₁ : Odd p₁) (hq₁ : Odd q₁) (hq₁_pos : 0 < q₁) (hqp₁ : q₁ < p₁)
    (hp₂ : Odd p₂) (hq₂ : Odd q₂) (hq₂_pos : 0 < q₂) (hqp₂ : q₂ < p₂)
    (hp₃ : Odd p₃) (hq₃ : Odd q₃) (hq₃_pos : 0 < q₃) (hqp₃ : q₃ < p₃)
    {η k_z k_δ ε_ρ ε_δ : ℝ} (hη : 0 < η) (hk_z : 0 < k_z) (hk_δ : 0 < k_δ)
    (hερ : 0 < ε_ρ) (hεδ : 0 < ε_δ) :
    ∃ K_e > 0, ∀ k_e ≥ K_e,
      ∀ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
        {obs : Fin n → Fin m → Prop} [DecidableRel obs]
        {pL vL : ℝ → Fin m → Vec2} {Φ r pF : ℝ → Fin n → Vec2},
        UndirectedConnectedTopology G → LeastObservation obs →
        BoundedLeaderVelocity m vL β → IsLeaderTrajectory m pL vL →
        IsAdmissiblePattern P (pL 0) →
        IsContinuousEstimatorTraj G obs pL k_e ((p₁ : ℝ) / q₁) Φ r →
        ∑ i : Fin n, Φ 0 i = 0 →
        IsFollowerTrajectory n pF
          (fun t ↦ enclosingCtrl P k_z ((p₂ : ℝ) / q₂) k_δ ((p₃ : ℝ) / q₃) (pF t) (r t)
            (estimatorStateDeriv G obs vL k_e ((p₁ : ℝ) / q₁) r t)) →
        (∀ i : Fin n, ∀ t ≥ 0, estRelPos (pF t) (r t) i ≠ 0) →
        (∃ ρ₀ > 0, ∀ i : Fin n, estRadius (pF 0) (r 0) i = ρ₀) →
        IsStrictCyclicCCWOrder (estRelAngle (pF 0) (r 0)) →
        ∃ T ≥ 0, ∀ t ≥ T, ∀ i : Fin n,
          |realRadiusErr P (pF t) (pL t) i| < ε_ρ ∧
          |realAngleErr P (pF t) (pL t) i| < ε_δ := by
  have hα₁ : 0 < (p₁ : ℝ) / q₁ :=
    div_pos (by exact_mod_cast lt_trans hq₁_pos hqp₁) (by exact_mod_cast hq₁_pos)
  obtain ⟨K_e, hKe_pos, hKe⟩ := continuousEstimator_tunable_enclosing_bounds hn hρd ha_pos ha_sum
    hβ.le hα₁ hη hερ hεδ
  refine ⟨K_e, hKe_pos, fun k_e hk_ge G _ obs _ pL vL Φ r pF hG hobs hv hp hP htraj hinit
    hfol hne ⟨ρ₀, hρ₀_pos, hρ₀_eq⟩ hord₀ ↦ ?_⟩
  have hk_e : 0 < k_e := hKe_pos.trans_le hk_ge
  obtain ⟨hsmall, hlt_ρ, hlt_δ⟩ := hKe k_e hk_ge
  obtain ⟨hT₁, _, _, _, T₃, _, hsharp, _⟩ := problem1_finiteTime_enclosing hn hG hobs hv hp hP
    hp₁ hq₁ hq₁_pos hqp₁ hp₂ hq₂ hq₂_pos hqp₂ hp₃ hq₃ hq₃_pos hqp₃ hk_e hη hk_z hk_δ htraj hinit
    hfol hne hρ₀_pos hρ₀_eq hord₀ hsmall
  refine ⟨max _ T₃, le_max_of_le_left hT₁, fun t ht i ↦ ?_⟩
  have hb := hsharp t ht i
  exact ⟨hb.2.2.2.1.trans_lt hlt_ρ, hb.2.2.2.2.trans_lt (hlt_δ i)⟩

end Papers.arxiv_2202_00347
