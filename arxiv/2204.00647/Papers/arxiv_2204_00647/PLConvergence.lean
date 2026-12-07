module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Abbaszadehpeivasti, Etienne de Klerk,
   Moslem Zamani, "Conditions for linear convergence of the gradient method for non-convex
   optimization", arXiv:2204.00647, https://arxiv.org/abs/2204.00647. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.CurvatureSmoothness
public import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczExtra
public import Papers.arxiv_2204_00647.Defs

/-!
# Linear Convergence Rates under the Polyak–Łojasiewicz Inequality

This module formalizes Theorems 1–3 in Sections 1–2 of `arXiv:2204.00647v1` under standard Lean
axioms:

- Classical Polyak one-step linear convergence rate for the gradient method on $L$-smooth
  functions satisfying the Polyak–Łojasiewicz (PŁ) inequality (`polyak_pl_convergence`,
  `polyak_pl_convergence_unit_step`).
- Specialization of the smooth hypoconvex interpolation theorem to $\mathbb{R}^n$
  (`curvature_interpolation_rn`) and descent / parameter bounds on sublevel sets.
- Threshold step-length localization (`plThresholdStep_mem_Ico`) and sharpened
  performance-estimation worst-case contraction bounds across all three step-length regimes
  $t_1 \in (0, 1/L)$, $t_1 \in [1/L, t_{\mathrm{thresh}}]$, and
  $t_1 \in (t_{\mathrm{thresh}}, 2/L)$, together with the $\mu = -L, t_1 = 1/L$ specialization
  $\frac{2L - 2\mu_p}{2L + \mu_p}$ (`pl_pep_bound_left`, `pl_pep_bound_mid`, `pl_pep_bound_right`,
  `pl_pep_bound`, `pl_pep_bound_ratio`, `pl_pep_bound_special`).

## Main declarations

- `Papers.arxiv_2204_00647.polyak_pl_convergence`,
  `Papers.arxiv_2204_00647.polyak_pl_convergence_unit_step`: classical Polyak convergence rate.
- `Papers.arxiv_2204_00647.curvature_interpolation_rn`: smooth hypoconvex interpolation on
  $\mathbb{R}^n$.
- `Papers.arxiv_2204_00647.curvatureBounds_gradStep_le`,
  `Papers.arxiv_2204_00647.gradientDescent_step_mem_sublevelSet`,
  `Papers.arxiv_2204_00647.curvatureBounds_norm_grad_sq_le`,
  `Papers.arxiv_2204_00647.plConst_le_upperCurvature`: sublevel-set descent and curvature bounds.
- `Papers.arxiv_2204_00647.plThresholdStep_mem_Ico`: threshold step-length interval localization.
- `Papers.arxiv_2204_00647.pl_pep_bound_left`, `Papers.arxiv_2204_00647.pl_pep_bound_mid`,
  `Papers.arxiv_2204_00647.pl_pep_bound_right`, `Papers.arxiv_2204_00647.pl_pep_bound`,
  `Papers.arxiv_2204_00647.pl_pep_bound_ratio`,
  `Papers.arxiv_2204_00647.pl_pep_bound_special`: sharpened PŁ convergence bounds.

## Source correspondence

Formalizes Theorems 1–3 of `arXiv:2204.00647v1`
(`Linear_convergence_of_first_order_methods_for_non-convex_optimization_v5.tex`):
- Theorem 1: `polyak_pl_convergence`, `polyak_pl_convergence_unit_step`.
- Theorem 2: `curvature_interpolation_rn`.
- Theorem 3 (, `\eqref{bound.1}`): `pl_pep_bound_left`, `pl_pep_bound_mid`,
  `pl_pep_bound_right`, `pl_pep_bound`, `pl_pep_bound_ratio`, `pl_pep_bound_special`.

## Formalization Notes

- In  (line 217), the display contains a typographical subscript $L_1$ in
  $(2 - t_1 L_1)$ where the theorem hypothesis states $f$ is $L$-smooth and the specialization at
  $t_1 = 1/L$ uses $L$; `polyak_pl_convergence` uses the intended parameter $L$.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00647

/-! ### Classical Polyak Convergence Rate and Hypoconvex Interpolation -/

/-- **Classical Polyak convergence theorem:** if $f : \mathbb{R}^n \to \mathbb{R}$ is
$L$-smooth ($L > 0$) and satisfies the Polyak–Łojasiewicz inequality with constant $\mu_p$ on
$\{x : f(x) \le f(x_1)\}$, then one gradient step with step length $t_1 \in (0, 2/L)$ satisfies
$f(x_2) - f^\star \le (1 - t_1 L (2 - t_1 L) \frac{\mu_p}{L})(f(x_1) - f^\star)$. -/
theorem polyak_pl_convergence {n : ℕ} {L μp fStar t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hpl : Optimization.SatisfiesPolyakLojasiewiczOn μp (Optimization.sublevelSet f x1) f
      (gradient f) fStar)
    (ht0 : 0 < t1) (ht2 : t1 < 2 / L) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ t1) x1 1) - fStar ≤
      (1 - t1 * L * (2 - t1 * L) * (μp / L)) * (f x1 - fStar) := by
  rw [gdIter_one]
  exact hpl.gradStep_sub_le hsmooth hL ht0 ht2 (Optimization.self_mem_sublevelSet f x1)

/-- Specialization of `polyak_pl_convergence` to the standard step length $t_1 = 1 / L$, yielding
$f(x_2) - f^\star \le (1 - \mu_p / L)(f(x_1) - f^\star)$. -/
theorem polyak_pl_convergence_unit_step {n : ℕ} {L μp fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hpl : Optimization.SatisfiesPolyakLojasiewiczOn μp (Optimization.sublevelSet f x1) f
      (gradient f) fStar) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 1) - fStar ≤
      (1 - μp / L) * (f x1 - fStar) := by
  have ht0 : 0 < 1 / L := one_div_pos.mpr hL
  have ht2 : 1 / L < 2 / L := div_lt_div_of_pos_right one_lt_two hL
  have h := polyak_pl_convergence hsmooth hL hpl ht0 ht2
  have hLne : L ≠ 0 := hL.ne'
  have hcoeff : 1 - (1 / L) * L * (2 - (1 / L) * L) * (μp / L) = 1 - μp / L := by
    field_simp [hLne]
    ring
  rwa [hcoeff] at h

/-- **Smooth hypoconvex interpolation on $\mathbb{R}^n$:** for $L > 0$ and $\mu < L$, an indexed
dataset $\{(x_i, g_i, v_i)\}_{i \in \iota}$ admits a global potential $f \in \mathcal{F}_{\mu, L}$
with $f(x_i) = v_i$ and $\nabla f(x_i) = g_i$ if and only if the pairwise curvature interpolation
inequalities hold. -/
theorem curvature_interpolation_rn {n : ℕ} {μ L : ℝ} (hL : 0 < L) (hμL : μ < L)
    {ι : Type*} (x g : ι → EuclideanSpace ℝ (Fin n)) (v : ι → ℝ) :
    Optimization.SatisfiesCurvatureInterpolation μ L x g v ↔
      ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        Optimization.HasCurvatureBounds μ L f (gradient f) ∧
          ∀ i : ι, f (x i) = v i ∧ gradient f (x i) = g i :=
  Optimization.hasCurvatureBounds_iff_exists_interpolant hL hμL x g v

/-! ### Descent Lemma and Parameter Bounds on Sublevel Sets -/

/-- Sufficient decrease inequality for one gradient step under `HasCurvatureBounds μ L f g`
whenever $0 \le t_1$: $f(x - t_1 g(x)) \le f(x) - t_1(1 - t_1 L / 2)\|g(x)\|^2$. -/
theorem curvatureBounds_gradStep_le {n : ℕ} {μ L t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f g) (ht0 : 0 ≤ t1)
    (x : EuclideanSpace ℝ (Fin n)) :
    f (x - t1 • g x) ≤ f x - t1 * (1 - t1 * L / 2) * ‖g x‖ ^ 2 := by
  have hub := hf.apply_le_add_inner_add_div_norm_sq x (x - t1 • g x)
  have hsub : (x - t1 • g x) - x = -(t1 • g x) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg ht0] at hub
  have hquad : L / 2 * (t1 * ‖g x‖) ^ 2 = (t1 ^ 2 * L / 2) * ‖g x‖ ^ 2 := by ring
  linarith

/-- For $f \in \mathcal{F}_{\mu, L}$ and step length $t_1 \in [0, 2/L]$, the next gradient iterate
stays in the sublevel set $\{x : f(x) \le f(x_1)\}$. -/
theorem gradientDescent_step_mem_sublevelSet {n : ℕ} {μ L t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (ht0 : 0 ≤ t1) (ht2 : t1 ≤ 2 / L) :
    Optimization.gdIter (gradient f) (fun _ ↦ t1) x1 1 ∈ Optimization.sublevelSet f x1 := by
  rw [Optimization.mem_sublevelSet_iff, gdIter_one]
  have hstep := curvatureBounds_gradStep_le hf ht0 x1
  have htL : t1 * L ≤ 2 := (le_div_iff₀ hf.pos_upper).mp ht2
  have hnonneg : 0 ≤ t1 * (1 - t1 * L / 2) * ‖gradient f x1‖ ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
  linarith

/-- For $f \in \mathcal{F}_{\mu, L}$ with global lower bound $f^\star$, the quadratic upper bound
implies $\|\nabla f(x)\|^2 \le 2 L (f(x) - f^\star)$ at every $x \in \mathbb{R}^n$. -/
theorem curvatureBounds_norm_grad_sq_le {n : ℕ} {μ L fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (hmin : ∀ x, fStar ≤ f x) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  have hL := hf.pos_upper
  have hLne : L ≠ 0 := hL.ne'
  have hstep := curvatureBounds_gradStep_le hf (one_div_nonneg.mpr hL.le) x
  have hlow := hmin (x - (1 / L) • gradient f x)
  have halg : 1 / (2 * L) * ‖gradient f x‖ ^ 2 =
      (1 / L) * (1 - (1 / L) * L / 2) * ‖gradient f x‖ ^ 2 := by
    field_simp [hLne]
    ring
  have h1 : 1 / (2 * L) * ‖gradient f x‖ ^ 2 ≤ f x - fStar := by linarith
  have hmul : 2 * L * (1 / (2 * L) * ‖gradient f x‖ ^ 2) ≤ 2 * L * (f x - fStar) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hcancel : 2 * L * (1 / (2 * L) * ‖gradient f x‖ ^ 2) = ‖gradient f x‖ ^ 2 := by
    field_simp [hLne]
  linarith

/-- Any Polyak–Łojasiewicz constant $\mu_p$ on a sublevel set containing a non-optimal point
($f^\star < f(x_1)$) satisfies $\mu_p \le L$ whenever $f \in \mathcal{F}_{\mu, L}$. -/
theorem plConst_le_upperCurvature {n : ℕ} {μ L μp fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (hpl : Optimization.SatisfiesPolyakLojasiewiczOn μp (Optimization.sublevelSet f x1) f
      (gradient f) fStar)
    (hmin : ∀ x, fStar ≤ f x) (hstrict : fStar < f x1) :
    μp ≤ L := by
  have h1 := hpl.bound (Optimization.self_mem_sublevelSet f x1)
  have h2 := curvatureBounds_norm_grad_sq_le hf hmin x1
  have hμp := hpl.pos
  have hμpne : μp ≠ 0 := hμp.ne'
  have hmul : 2 * μp * (f x1 - fStar) ≤ 2 * μp * (1 / (2 * μp) * ‖gradient f x1‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hcancel : 2 * μp * (1 / (2 * μp) * ‖gradient f x1‖ ^ 2) = ‖gradient f x1‖ ^ 2 := by
    field_simp [hμpne]
  have hgap : 0 < 2 * (f x1 - fStar) := by linarith
  nlinarith

/-! ### Threshold Step Length and Quadratic Regime Helpers -/

private noncomputable def thresholdDiscr (μ L : ℝ) : ℝ :=
  Real.sqrt (μ ^ 2 - L * μ + L ^ 2)

private lemma thresholdDiscr_sq (μ L : ℝ) :
    thresholdDiscr μ L ^ 2 = μ ^ 2 - L * μ + L ^ 2 := by
  refine Real.sq_sqrt ?_
  nlinarith [sq_nonneg (μ - L / 2), sq_nonneg L]

private lemma thresholdDenom_pos {μ L : ℝ} (hL : 0 < L) (hμ : μ ≤ 0) :
    0 < μ + L + thresholdDiscr μ L := by
  have hdisc_sq := thresholdDiscr_sq μ L
  have hdisc_nn : 0 ≤ thresholdDiscr μ L := Real.sqrt_nonneg _
  rcases lt_or_eq_of_le hμ with hμ_neg | rfl
  · have hstrict : (μ + L) ^ 2 < thresholdDiscr μ L ^ 2 := by
      nlinarith [mul_neg_of_neg_of_pos hμ_neg hL]
    have habs_lt : |μ + L| < thresholdDiscr μ L := by
      nlinarith [abs_mul_abs_self (μ + L)]
    linarith [neg_abs_le (μ + L)]
  · simp [thresholdDiscr, Real.sqrt_sq hL.le]
    linarith

/-- For every $L > 0$ and $\mu \le 0$, the threshold step length
$t_{\mathrm{thresh}} = \frac{3}{\mu + L + \sqrt{\mu^2 - L\mu + L^2}}$ lies in $[1/L, 2/L)$. -/
theorem plThresholdStep_mem_Ico {μ L : ℝ} (hL : 0 < L) (hμ : μ ≤ 0) :
    plThresholdStep μ L ∈ Set.Ico (1 / L) (2 / L) := by
  have hden := thresholdDenom_pos hL hμ
  have hdisc_sq := thresholdDiscr_sq μ L
  have hdisc_nn : 0 ≤ thresholdDiscr μ L := Real.sqrt_nonneg _
  rw [plThresholdStep_def]
  refine ⟨(div_le_div_iff₀ hL hden).mpr ?_, (div_lt_div_iff₀ hden hL).mpr ?_⟩
  · rw [one_mul]
    have hupper_nn : 0 ≤ 2 * L - μ := by linarith
    have hsq : thresholdDiscr μ L ^ 2 ≤ (2 * L - μ) ^ 2 := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hμ hL.le]
    have hle : thresholdDiscr μ L ≤ 2 * L - μ := by nlinarith
    linarith
  · have hlower_pos : 0 < L - 2 * μ := by linarith
    have hsq : (L - 2 * μ) ^ 2 < (2 * thresholdDiscr μ L) ^ 2 := by nlinarith
    have hlt : L - 2 * μ < 2 * thresholdDiscr μ L := by nlinarith
    linarith

private lemma regimeQuadratic_nonneg_of_le_threshold {μ L t : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (ht0 : 0 ≤ t) (ht : t ≤ plThresholdStep μ L) :
    0 ≤ (L * t - 2) * (μ * t - 2) - 1 := by
  have hden := thresholdDenom_pos hL hμ
  have hdisc_sq := thresholdDiscr_sq μ L
  have hdisc_nn : 0 ≤ thresholdDiscr μ L := Real.sqrt_nonneg _
  rw [plThresholdStep_def] at ht
  have ht_mul : t * (μ + L + thresholdDiscr μ L) ≤ 3 := (le_div_iff₀ hden).mp ht
  have h1 : t * thresholdDiscr μ L ≤ 3 - t * (μ + L) := by linarith
  have hsq : (t * thresholdDiscr μ L) ^ 2 ≤ (3 - t * (μ + L)) ^ 2 := by
    nlinarith [mul_nonneg ht0 hdisc_nn]
  have hid : (3 - t * (μ + L)) ^ 2 - (t * thresholdDiscr μ L) ^ 2 =
      3 * ((L * t - 2) * (μ * t - 2) - 1) := by
    calc (3 - t * (μ + L)) ^ 2 - (t * thresholdDiscr μ L) ^ 2
        = (3 - t * (μ + L)) ^ 2 - t ^ 2 * thresholdDiscr μ L ^ 2 := by ring
      _ = (3 - t * (μ + L)) ^ 2 - t ^ 2 * (μ ^ 2 - L * μ + L ^ 2) := by rw [hdisc_sq]
      _ = 3 * ((L * t - 2) * (μ * t - 2) - 1) := by ring
  linarith

private lemma regimeQuadratic_neg_of_threshold_lt {μ L t : ℝ}
    (hL : 0 < L) (hμ : μ ≤ 0) (ht : plThresholdStep μ L < t) :
    (L * t - 2) * (μ * t - 2) - 1 < 0 := by
  have hden := thresholdDenom_pos hL hμ
  have hdisc_sq := thresholdDiscr_sq μ L
  have hdisc_nn : 0 ≤ thresholdDiscr μ L := Real.sqrt_nonneg _
  rw [plThresholdStep_def] at ht
  have ht_mul : 3 < t * (μ + L + thresholdDiscr μ L) := (div_lt_iff₀ hden).mp ht
  have ht0 : 0 < t := pos_of_mul_pos_left (lt_trans zero_lt_three ht_mul) hden.le
  by_cases hsign : 0 ≤ 3 - t * (μ + L)
  · have h1 : 3 - t * (μ + L) < t * thresholdDiscr μ L := by linarith
    have hsq : (3 - t * (μ + L)) ^ 2 < (t * thresholdDiscr μ L) ^ 2 := by nlinarith
    have hid : (3 - t * (μ + L)) ^ 2 - (t * thresholdDiscr μ L) ^ 2 =
        3 * ((L * t - 2) * (μ * t - 2) - 1) := by
      calc (3 - t * (μ + L)) ^ 2 - (t * thresholdDiscr μ L) ^ 2
          = (3 - t * (μ + L)) ^ 2 - t ^ 2 * thresholdDiscr μ L ^ 2 := by ring
        _ = (3 - t * (μ + L)) ^ 2 - t ^ 2 * (μ ^ 2 - L * μ + L ^ 2) := by rw [hdisc_sq]
        _ = 3 * ((L * t - 2) * (μ * t - 2) - 1) := by ring
    linarith
  · push Not at hsign
    have hLt : 3 < L * t := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hμ ht0.le]
    have hμt : μ * t - 2 < 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hμ ht0.le]
    nlinarith

/-! ### Sharpened Performance-Estimation Bounds under the PŁ Inequality -/

private lemma pep_interp_x2_x1 {n : ℕ} {μ L t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (x1 : EuclideanSpace ℝ (Fin n)) :
    (1 / (2 * (L - μ))) *
        (‖gradient f (x1 - t1 • gradient f x1)‖ ^ 2 +
          (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖gradient f x1‖ ^ 2 +
          2 * (μ * t1 - 1) * ⟪gradient f x1, gradient f (x1 - t1 • gradient f x1)⟫_ℝ) -
      f (x1 - t1 • gradient f x1) + f x1 -
      ⟪gradient f x1, t1 • gradient f x1⟫_ℝ ≤ 0 := by
  set g1 := gradient f x1
  set x2 := x1 - t1 • g1
  set g2 := gradient f x2
  have hsat := (Optimization.satisfiesCurvatureInterpolation_iff.mp
    (hf.satisfiesCurvatureInterpolation (![x1, x2]))) 1 0
  simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hsat
  have hL := hf.pos_upper
  have hμL := hf.lt
  have hLne : L ≠ 0 := hL.ne'
  have hLμne : L - μ ≠ 0 := (sub_pos.mpr hμL).ne'
  have hx21 : x2 - x1 = -(t1 • g1) := by
    dsimp only [x2]
    abel
  have hx12 : x1 - x2 = t1 • g1 := by
    dsimp only [x2]
    abel
  have hnorm_x : ‖x2 - x1‖ ^ 2 = t1 ^ 2 * ‖g1‖ ^ 2 := by
    rw [hx21, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_g : ‖g2 - g1‖ ^ 2 = ‖g2‖ ^ 2 - 2 * ⟪g1, g2⟫_ℝ + ‖g1‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm g2 g1]
  have hin_gg : ⟪g1 - g2, x1 - x2⟫_ℝ = t1 * ‖g1‖ ^ 2 - t1 * ⟪g1, g2⟫_ℝ := by
    rw [hx12, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm g2 g1]
  have hin_g1 : ⟪g1, x2 - x1⟫_ℝ = -⟪g1, t1 • g1⟫_ℝ := by
    rw [hx21, inner_neg_right]
  rw [hnorm_g, hnorm_x, hin_gg, hin_g1] at hsat
  have hid :
      (1 / (2 * (1 - μ / L))) *
        ((1 / L) * (‖g2‖ ^ 2 - 2 * ⟪g1, g2⟫_ℝ + ‖g1‖ ^ 2) +
          μ * (t1 ^ 2 * ‖g1‖ ^ 2) - (2 * μ / L) * (t1 * ‖g1‖ ^ 2 - t1 * ⟪g1, g2⟫_ℝ)) =
      (1 / (2 * (L - μ))) *
        (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
          2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) := by
    have h1μL : 1 - μ / L = (L - μ) / L := by field_simp [hLne]
    rw [h1μL]
    field_simp [hLne, hLμne]
    ring
  rw [hid] at hsat
  linarith

private lemma pep_interp_x1_x2 {n : ℕ} {μ L t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (x1 : EuclideanSpace ℝ (Fin n)) :
    (1 / (2 * (L - μ))) *
        (‖gradient f (x1 - t1 • gradient f x1)‖ ^ 2 +
          (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖gradient f x1‖ ^ 2 +
          2 * (μ * t1 - 1) * ⟪gradient f x1, gradient f (x1 - t1 • gradient f x1)⟫_ℝ) -
      f x1 + f (x1 - t1 • gradient f x1) +
      ⟪gradient f (x1 - t1 • gradient f x1), t1 • gradient f x1⟫_ℝ ≤ 0 := by
  set g1 := gradient f x1
  set x2 := x1 - t1 • g1
  set g2 := gradient f x2
  have hsat := (Optimization.satisfiesCurvatureInterpolation_iff.mp
    (hf.satisfiesCurvatureInterpolation (![x1, x2]))) 0 1
  simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hsat
  have hL := hf.pos_upper
  have hμL := hf.lt
  have hLne : L ≠ 0 := hL.ne'
  have hLμne : L - μ ≠ 0 := (sub_pos.mpr hμL).ne'
  have hx12 : x1 - x2 = t1 • g1 := by
    dsimp only [x2]
    abel
  have hx21 : x2 - x1 = -(t1 • g1) := by
    dsimp only [x2]
    abel
  have hnorm_x : ‖x1 - x2‖ ^ 2 = t1 ^ 2 * ‖g1‖ ^ 2 := by
    rw [hx12, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_g : ‖g1 - g2‖ ^ 2 = ‖g2‖ ^ 2 - 2 * ⟪g1, g2⟫_ℝ + ‖g1‖ ^ 2 := by
    rw [norm_sub_sq_real]
    ring
  have hin_gg : ⟪g2 - g1, x2 - x1⟫_ℝ = t1 * ‖g1‖ ^ 2 - t1 * ⟪g1, g2⟫_ℝ := by
    rw [hx21, inner_sub_left, inner_neg_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm g2 g1]
    ring
  rw [hnorm_g, hnorm_x, hin_gg, hx12] at hsat
  have hid :
      (1 / (2 * (1 - μ / L))) *
        ((1 / L) * (‖g2‖ ^ 2 - 2 * ⟪g1, g2⟫_ℝ + ‖g1‖ ^ 2) +
          μ * (t1 ^ 2 * ‖g1‖ ^ 2) - (2 * μ / L) * (t1 * ‖g1‖ ^ 2 - t1 * ⟪g1, g2⟫_ℝ)) =
      (1 / (2 * (L - μ))) *
        (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
          2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) := by
    have h1μL : 1 - μ / L = (L - μ) / L := by field_simp [hLne]
    rw [h1μL]
    field_simp [hLne, hLμne]
    ring
  rw [hid] at hsat
  linarith

private lemma pep_left_g1_coeff {μ L μp t1 α : ℝ}
    (hαne : α ≠ 0) (hDne : L - μ + μp ≠ 0) (hLμne : L - μ ≠ 0) (hμpne : μp ≠ 0)
    (hα_sq : α ^ 2 = (L - μ) * (μp * t1 * (μp - μ) * (L * t1 - 2) + (L - μ))) :
    let D := L - μ + μp
    let c := (α + μp * (1 - L * t1)) / D
    let b1 := (L - μ) * c / α
    let b2 := b1 - c ^ 2
    b2 * (1 / (2 * μp)) - b1 * (1 / (2 * (L - μ)) * (1 + μ * L * t1 ^ 2 - 2 * μ * t1)) =
      -((1 - L * t1) / (2 * α) * c ^ 2) := by
  intro D c b1 b2
  have hpoly :
      α ^ 2 - μp ^ 2 * (1 - L * t1) ^ 2 =
        D * ((L - μ) - μp * (1 + μ * L * t1 ^ 2 - 2 * μ * t1)) := by
    dsimp only [D]
    rw [hα_sq]
    ring
  have hdiff_c :
      c ^ 2 * ((α - μp * (1 - L * t1)) / (2 * α * μp)) =
        b1 * (1 / (2 * μp) - (1 + μ * L * t1 ^ 2 - 2 * μ * t1) / (2 * (L - μ))) := by
    dsimp only [b1]
    rw [sq, mul_assoc c c ((α - μp * (1 - L * t1)) / (2 * α * μp))]
    conv_lhs =>
      rhs
      dsimp only [c]
      rw [div_mul_div_comm, mul_comm (α + μp * (1 - L * t1)) (α - μp * (1 - L * t1))]
    have hsq_diff : (α - μp * (1 - L * t1)) * (α + μp * (1 - L * t1)) =
        α ^ 2 - μp ^ 2 * (1 - L * t1) ^ 2 := by ring
    rw [hsq_diff, hpoly]
    dsimp only [c, D]
    field_simp [hαne, hDne, hLμne, hμpne]
  have hrhs_c :
      c ^ 2 * (1 / (2 * μp) - (1 - L * t1) / (2 * α)) =
        c ^ 2 * ((α - μp * (1 - L * t1)) / (2 * α * μp)) := by
    field_simp [hαne, hμpne]
  have hleft :
      b2 * (1 / (2 * μp)) - b1 * (1 / (2 * (L - μ)) * (1 + μ * L * t1 ^ 2 - 2 * μ * t1)) =
        b1 * (1 / (2 * μp) - (1 + μ * L * t1 ^ 2 - 2 * μ * t1) / (2 * (L - μ))) -
          c ^ 2 * (1 / (2 * μp)) := by
    dsimp only [b2]
    ring
  rw [hleft, ← hdiff_c, ← hrhs_c]
  ring

private lemma gradStep_sub_le_of_eq_min {n : ℕ} {μ L fStar t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f))
    (hmin : ∀ x, fStar ≤ f x) (ht0 : 0 ≤ t1) (ht2 : t1 ≤ 2 / L)
    (hfeq : fStar = f x1) (rate : ℝ) :
    f (x1 - t1 • gradient f x1) - fStar ≤ rate * (f x1 - fStar) := by
  have hx2_mem := gradientDescent_step_mem_sublevelSet hf ht0 ht2 (x1 := x1)
  rw [gdIter_one, Optimization.mem_sublevelSet_iff] at hx2_mem
  have hx2_eq : f (x1 - t1 • gradient f x1) = fStar :=
    le_antisymm (hx2_mem.trans hfeq.symm.le) (hmin _)
  rw [hx2_eq, ← hfeq]
  simp

/-- **Sharpened PŁ convergence bound (lower regime $t_1 \in (0, 1/L)$):**
for $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ with $L > 0$, $\mu \le 0$, and PŁ constant $\mu_p$,
one step of Algorithm 1 with $t_1 \in (0, 1/L)$ satisfies
$f(x_2) - f^\star \le \mathrm{plBoundLeft}(\mu, L, \mu_p, t_1)(f(x_1) - f^\star)$. -/
theorem pl_pep_bound_left {n : ℕ} {μ L μp fStar t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f)) (hμ : μ ≤ 0)
    (hpl : Optimization.SatisfiesPolyakLojasiewiczOn μp (Optimization.sublevelSet f x1) f
      (gradient f) fStar)
    (hmin : ∀ x, fStar ≤ f x) (ht0 : 0 < t1) (ht1 : t1 < 1 / L) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ t1) x1 1) - fStar ≤
      plBoundLeft μ L μp t1 * (f x1 - fStar) := by
  have hL := hf.pos_upper
  have ht2 : t1 < 2 / L := ht1.trans (div_lt_div_of_pos_right one_lt_two hL)
  rw [gdIter_one]
  rcases (hmin x1).eq_or_lt with hfeq | hstrict
  · exact gradStep_sub_le_of_eq_min hf hmin ht0.le ht2.le hfeq (plBoundLeft μ L μp t1)
  set x2 := x1 - t1 • gradient f x1
  have hμp := hpl.pos
  have hμpL : μp ≤ L := plConst_le_upperCurvature hf hpl hmin hstrict
  have htL : t1 * L < 1 := (lt_div_iff₀ hL).mp ht1
  have hLμ : 0 < L - μ := sub_pos.mpr hf.lt
  have hrad_pos :
      0 < (L - μ) * (μp * t1 * (μp - μ) * (L * t1 - 2) + (L - μ)) := by
    refine mul_pos hLμ ?_
    have h2 : μp - μ ≤ L - μ := by linarith
    have h3 : μp * t1 * (2 - L * t1) < 1 := by
      have hlt1 : L * t1 * (2 - L * t1) < 1 := by
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (by linarith : L * t1 ≠ 1))]
      have hdiv : μp / L ≤ 1 := (div_le_one hL).mpr hμpL
      have hprod : (μp / L) * (L * t1 * (2 - L * t1)) ≤ 1 * (L * t1 * (2 - L * t1)) :=
        mul_le_mul_of_nonneg_right hdiv (mul_nonneg (mul_nonneg hL.le ht0.le) (by linarith))
      have hLne : L ≠ 0 := hL.ne'
      have heq : (μp / L) * (L * t1 * (2 - L * t1)) = μp * t1 * (2 - L * t1) := by
        field_simp [hLne]
      linarith
    have hmul : (μp - μ) * (μp * t1 * (2 - L * t1)) ≤ (L - μ) * (μp * t1 * (2 - L * t1)) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg hμp.le ht0.le) (by linarith))
    have hmul2 : (L - μ) * (μp * t1 * (2 - L * t1)) < (L - μ) * 1 :=
      mul_lt_mul_of_pos_left h3 hLμ
    linarith
  set α : ℝ := Real.sqrt ((L - μ) * (μp * t1 * (μp - μ) * (L * t1 - 2) + (L - μ)))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hrad_pos
  have hα_sq : α ^ 2 = (L - μ) * (μp * t1 * (μp - μ) * (L * t1 - 2) + (L - μ)) :=
    Real.sq_sqrt hrad_pos.le
  set D : ℝ := L - μ + μp
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  set c_sos : ℝ := (α + μp * (1 - L * t1)) / D
  set b1 : ℝ := (L - μ) * c_sos / α
  set b2 : ℝ := b1 - c_sos ^ 2
  have hc_pos : 0 < c_sos :=
    div_pos (by nlinarith) hD_pos
  have hb1_nn : 0 ≤ b1 := by
    dsimp only [b1]
    exact div_nonneg (mul_nonneg hLμ.le hc_pos.le) hα_pos.le
  have hb1_le1 : b1 ≤ 1 := by
    dsimp only [b1, c_sos, D]
    rw [div_le_one hα_pos, mul_div_assoc', div_le_iff₀ hD_pos]
    have hsq1 : ((L - μ) * (1 - L * t1)) ^ 2 ≤ α ^ 2 := by
      rw [hα_sq]
      have hterm : μp * t1 * (2 - L * t1) * (μp - μ) ≤ (L - μ) * (L * t1 * (2 - L * t1)) := by
        have h1 : μp * t1 * (2 - L * t1) ≤ L * t1 * (2 - L * t1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμpL ht0.le) (by linarith)
        have h2 : μp - μ ≤ L - μ := by linarith
        nlinarith [mul_nonneg (mul_nonneg hL.le ht0.le) (by linarith : 0 ≤ 2 - L * t1)]
      nlinarith [sq_nonneg (L - μ)]
    have hle_α : (L - μ) * (1 - L * t1) ≤ α := by
      nlinarith [mul_nonneg hLμ.le (by linarith : 0 ≤ 1 - L * t1)]
    nlinarith
  have hb2_nn : 0 ≤ b2 := by
    dsimp only [b2, b1]
    have hfactor : (L - μ) * c_sos / α - c_sos ^ 2 = c_sos * ((L - μ) / α - c_sos) := by ring
    rw [hfactor]
    refine mul_nonneg hc_pos.le ?_
    rw [sub_nonneg]
    dsimp only [c_sos, D]
    rw [div_le_div_iff₀ hD_pos hα_pos]
    have hα_le : α ≤ L - μ := by
      have hsq : α ^ 2 ≤ (L - μ) ^ 2 := by
        rw [hα_sq]
        have hneg : μp * t1 * (μp - μ) * (L * t1 - 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg hμp.le ht0.le) (by linarith)) (by linarith)
        nlinarith
      nlinarith
    have hsq_diff : α ^ 2 ≤ (L - μ) ^ 2 + (L - μ) * (μp - μ) * μp * t1 * (2 - L * t1) := by
      rw [hα_sq]
      nlinarith [mul_nonneg (mul_nonneg hLμ.le (by linarith : 0 ≤ μp - μ))
        (mul_nonneg (mul_nonneg hμp.le ht0.le) (by linarith : 0 ≤ 2 - L * t1))]
    have h1_le : 1 - L * t1 ≤ 1 := by linarith [mul_nonneg hL.le ht0.le]
    nlinarith [mul_nonneg hμp.le hα_pos.le]
  have hrate_eq : b1 - b2 = plBoundLeft μ L μp t1 := by
    rw [plBoundLeft_def]
    dsimp only [b2, c_sos, D, α]
    have hrad_eq :
        (L - μ) * (μ - μp) * (2 - L * t1) * μp * t1 + (L - μ) ^ 2 =
          (L - μ) * (μp * t1 * (μp - μ) * (L * t1 - 2) + (L - μ)) := by ring
    rw [hrad_eq]
    ring
  set g1 := gradient f x1
  set g2 := gradient f x2
  have hc_pl1 : -(1 / (2 * μp)) * ‖g1‖ ^ 2 + (f x1 - fStar) ≤ 0 := by
    have := hpl.bound (Optimization.self_mem_sublevelSet f x1)
    linarith
  have hx2_mem : x2 ∈ Optimization.sublevelSet f x1 := by
    have hm := gradientDescent_step_mem_sublevelSet hf ht0.le ht2.le (x1 := x1)
    rwa [gdIter_one] at hm
  have hc_pl2 : -(1 / (2 * μp)) * ‖g2‖ ^ 2 + (f x2 - fStar) ≤ 0 := by
    have := hpl.bound hx2_mem
    linarith
  have hc_int :
      (1 / (2 * (L - μ))) *
          (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
            2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) -
        f x1 + f x2 + ⟪g2, t1 • g1⟫_ℝ ≤ 0 :=
    pep_interp_x1_x2 hf x1
  have hsos_nn :
      0 ≤ (1 - L * t1) / (2 * α) * ‖c_sos • g1 - g2‖ ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have hnorm_sos :
      ‖c_sos • g1 - g2‖ ^ 2 = c_sos ^ 2 * ‖g1‖ ^ 2 - 2 * c_sos * ⟪g1, g2⟫_ℝ + ‖g2‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left, mul_pow, sq_abs]
    ring
  have hid_f :
      (f x2 - fStar) - (b1 - b2) * (f x1 - fStar) -
        b2 * (-(1 / (2 * μp)) * ‖g1‖ ^ 2 + (f x1 - fStar)) -
        (1 - b1) * (-(1 / (2 * μp)) * ‖g2‖ ^ 2 + (f x2 - fStar)) -
        b1 * ((1 / (2 * (L - μ))) *
          (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
            2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) - f x1 + f x2 + ⟪g2, t1 • g1⟫_ℝ) =
      -((1 - L * t1) / (2 * α) * ‖c_sos • g1 - g2‖ ^ 2) := by
    have hin_g21 : ⟪g2, t1 • g1⟫_ℝ = t1 * ⟪g1, g2⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm g2 g1]
    rw [hin_g21, hnorm_sos]
    have hαne : α ≠ 0 := hα_pos.ne'
    have hDne : D ≠ 0 := hD_pos.ne'
    have hLμne : L - μ ≠ 0 := hLμ.ne'
    have hμpne : μp ≠ 0 := hμp.ne'
    have hg1_coeff := pep_left_g1_coeff (μ := μ) (L := L) (μp := μp) (t1 := t1)
      hαne hDne hLμne hμpne hα_sq
    have hg2_coeff :
        (1 - b1) * (1 / (2 * μp)) - b1 * (1 / (2 * (L - μ))) =
        -((1 - L * t1) / (2 * α)) := by
      dsimp only [b1, c_sos, D]
      field_simp [hαne, hDne, hLμne, hμpne]
      ring
    have hg12_coeff :
        -(b1 * (1 / (2 * (L - μ)) * (2 * (μ * t1 - 1)) + t1)) =
        -((1 - L * t1) / (2 * α) * (-2 * c_sos)) := by
      dsimp only [b1]
      field_simp [hαne, hLμne]
      ring
    linear_combination
      ‖g1‖ ^ 2 * hg1_coeff + ‖g2‖ ^ 2 * hg2_coeff + ⟪g1, g2⟫_ℝ * hg12_coeff
  have h1 : b2 * (-(1 / (2 * μp)) * ‖g1‖ ^ 2 + (f x1 - fStar)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb2_nn hc_pl1
  have h2 : (1 - b1) * (-(1 / (2 * μp)) * ‖g2‖ ^ 2 + (f x2 - fStar)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hc_pl2
  have h3 :
      b1 * ((1 / (2 * (L - μ))) *
        (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
          2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) - f x1 + f x2 + ⟪g2, t1 • g1⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb1_nn hc_int
  rw [← hrate_eq]
  linarith

/-- **Sharpened PŁ convergence bound (middle regime $t_1 \in [1/L, t_{\mathrm{thresh}}]$):**
for $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ with $L > 0$, $\mu \le 0$, and PŁ constant $\mu_p$,
one step of Algorithm 1 with $t_1 \in [1/L, \mathrm{plThresholdStep}(\mu, L)]$ satisfies
$f(x_2) - f^\star \le \mathrm{plBoundMid}(\mu, L, \mu_p, t_1)(f(x_1) - f^\star)$. -/
theorem pl_pep_bound_mid {n : ℕ} {μ L μp fStar t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f)) (hμ : μ ≤ 0)
    (hpl : Optimization.SatisfiesPolyakLojasiewiczOn μp (Optimization.sublevelSet f x1) f
      (gradient f) fStar)
    (hmin : ∀ x, fStar ≤ f x) (ht1 : 1 / L ≤ t1) (ht2 : t1 ≤ plThresholdStep μ L) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ t1) x1 1) - fStar ≤
      plBoundMid μ L μp t1 * (f x1 - fStar) := by
  have hL := hf.pos_upper
  have hthresh := plThresholdStep_mem_Ico hL hμ
  have ht0 : 0 < t1 := lt_of_lt_of_le (one_div_pos.mpr hL) ht1
  have ht_upper : t1 < 2 / L := lt_of_le_of_lt ht2 hthresh.2
  rw [gdIter_one]
  rcases (hmin x1).eq_or_lt with hfeq | hstrict
  · exact gradStep_sub_le_of_eq_min hf hmin ht0.le ht_upper.le hfeq (plBoundMid μ L μp t1)
  set x2 := x1 - t1 • gradient f x1
  have hμp := hpl.pos
  have hLμ : 0 < L - μ := sub_pos.mpr hf.lt
  have htL_ge1 : 1 ≤ L * t1 := by linarith [(div_le_iff₀ hL).mp ht1]
  have htL_lt2 : L * t1 < 2 := by linarith [(lt_div_iff₀ hL).mp ht_upper]
  set denom : ℝ := (L + μ - μp) * t1 - 2
  have hdenom_neg : denom < 0 := by
    dsimp only [denom]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show μ - μp ≤ 0 by linarith) ht0.le]
  set a1 : ℝ := (μ * t1 - 1) / denom
  set a2 : ℝ := (1 - L * t1) / denom
  set a3 : ℝ := -(((L * t1 - 2) * (μ * t1 - 2) - 1) * μp * t1) / denom
  set a4 : ℝ := -(μp * t1) / denom
  have ha1_nn : 0 ≤ a1 :=
    div_nonneg_of_nonpos (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hμ ht0.le]) hdenom_neg.le
  have ha2_nn : 0 ≤ a2 :=
    div_nonneg_of_nonpos (by linarith) hdenom_neg.le
  have hreg := regimeQuadratic_nonneg_of_le_threshold hL hμ ht0.le ht2
  have ha3_nn : 0 ≤ a3 :=
    div_nonneg_of_nonpos (by nlinarith [mul_nonneg hμp.le ht0.le]) hdenom_neg.le
  have ha4_nn : 0 ≤ a4 :=
    div_nonneg_of_nonpos (by nlinarith [mul_nonneg hμp.le ht0.le]) hdenom_neg.le
  have hrate_eq : 1 - a3 - a4 = plBoundMid μ L μp t1 := by
    rw [plBoundMid_def]
    dsimp only [a3, a4, denom]
    have hdne : (L + μ - μp) * t1 - 2 ≠ 0 := hdenom_neg.ne
    field_simp [hdne]
    ring
  set g1 := gradient f x1
  set g2 := gradient f x2
  have hc_pl1 : -(1 / (2 * μp)) * ‖g1‖ ^ 2 + (f x1 - fStar) ≤ 0 := by
    have := hpl.bound (Optimization.self_mem_sublevelSet f x1)
    linarith
  have hx2_mem : x2 ∈ Optimization.sublevelSet f x1 := by
    have hm := gradientDescent_step_mem_sublevelSet hf ht0.le ht_upper.le (x1 := x1)
    rwa [gdIter_one] at hm
  have hc_pl2 : -(1 / (2 * μp)) * ‖g2‖ ^ 2 + (f x2 - fStar) ≤ 0 := by
    have := hpl.bound hx2_mem
    linarith
  have hc_int1 := pep_interp_x1_x2 (t1 := t1) hf x1
  have hc_int2 := pep_interp_x2_x1 (t1 := t1) hf x1
  have hid_f :
      (f x2 - fStar) - (1 - a3 - a4) * (f x1 - fStar) -
        a3 * (-(1 / (2 * μp)) * ‖g1‖ ^ 2 + (f x1 - fStar)) -
        a4 * (-(1 / (2 * μp)) * ‖g2‖ ^ 2 + (f x2 - fStar)) -
        a1 * ((1 / (2 * (L - μ))) *
          (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
            2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) - f x1 + f x2 + ⟪g2, t1 • g1⟫_ℝ) -
        a2 * ((1 / (2 * (L - μ))) *
          (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
            2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) - f x2 + f x1 - ⟪g1, t1 • g1⟫_ℝ) = 0 := by
    have hin_g21 : ⟪g2, t1 • g1⟫_ℝ = t1 * ⟪g1, g2⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm g2 g1]
    have hin_g11 : ⟪g1, t1 • g1⟫_ℝ = t1 * ‖g1‖ ^ 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hin_g21, hin_g11]
    have hdenom_ne : denom ≠ 0 := hdenom_neg.ne
    have hLμne : L - μ ≠ 0 := hLμ.ne'
    have hμpne : μp ≠ 0 := hμp.ne'
    have hg1_coeff :
        a3 * (1 / (2 * μp)) -
          (a1 + a2) * (1 / (2 * (L - μ)) * (1 + μ * L * t1 ^ 2 - 2 * μ * t1)) +
          a2 * t1 = 0 := by
      dsimp only [a1, a2, a3]
      field_simp [hdenom_ne, hLμne, hμpne]
      dsimp only [denom]
      ring
    have hg2_coeff :
        a4 * (1 / (2 * μp)) - (a1 + a2) * (1 / (2 * (L - μ))) = 0 := by
      dsimp only [a1, a2, a4]
      field_simp [hdenom_ne, hLμne, hμpne]
      dsimp only [denom]
      ring
    have hg12_coeff :
        -((a1 + a2) * (1 / (2 * (L - μ)) * (2 * (μ * t1 - 1))) + a1 * t1) = 0 := by
      dsimp only [a1, a2]
      field_simp [hdenom_ne, hLμne]
      dsimp only [denom]
      ring
    have hf1_coeff : -(1 - a3 - a4) - a3 + a1 - a2 = 0 := by
      dsimp only [a1, a2, a3, a4]
      field_simp [hdenom_ne]
      dsimp only [denom]
      ring
    have hf2_coeff : 1 - a4 - a1 + a2 = 0 := by
      dsimp only [a1, a2, a4]
      field_simp [hdenom_ne]
      dsimp only [denom]
      ring
    linear_combination
      ‖g1‖ ^ 2 * hg1_coeff + ‖g2‖ ^ 2 * hg2_coeff + ⟪g1, g2⟫_ℝ * hg12_coeff +
        (f x1 - fStar) * hf1_coeff + (f x2 - fStar) * hf2_coeff
  have h1 : a3 * (-(1 / (2 * μp)) * ‖g1‖ ^ 2 + (f x1 - fStar)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha3_nn hc_pl1
  have h2 : a4 * (-(1 / (2 * μp)) * ‖g2‖ ^ 2 + (f x2 - fStar)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha4_nn hc_pl2
  have h3 :
      a1 * ((1 / (2 * (L - μ))) *
        (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
          2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) - f x1 + f x2 + ⟪g2, t1 • g1⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha1_nn hc_int1
  have h4 :
      a2 * ((1 / (2 * (L - μ))) *
        (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
          2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) - f x2 + f x1 - ⟪g1, t1 • g1⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha2_nn hc_int2
  rw [← hrate_eq]
  linarith

/-- **Sharpened PŁ convergence bound (upper regime $t_1 \in (t_{\mathrm{thresh}}, 2/L)$):**
for $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ with $L > 0$, $\mu \le 0$, and PŁ constant $\mu_p$,
one step of Algorithm 1 with $t_1 \in (\mathrm{plThresholdStep}(\mu, L), 2/L)$ satisfies
$f(x_2) - f^\star \le \mathrm{plBoundRight}(L, \mu_p, t_1)(f(x_1) - f^\star)$. -/
theorem pl_pep_bound_right {n : ℕ} {μ L μp fStar t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f)) (hμ : μ ≤ 0)
    (hpl : Optimization.SatisfiesPolyakLojasiewiczOn μp (Optimization.sublevelSet f x1) f
      (gradient f) fStar)
    (hmin : ∀ x, fStar ≤ f x) (ht1 : plThresholdStep μ L < t1) (ht2 : t1 < 2 / L) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ t1) x1 1) - fStar ≤
      plBoundRight L μp t1 * (f x1 - fStar) := by
  have hL := hf.pos_upper
  have hthresh := plThresholdStep_mem_Ico hL hμ
  have ht_gt1 : 1 / L < t1 := lt_of_le_of_lt hthresh.1 ht1
  have ht0 : 0 < t1 := lt_trans (one_div_pos.mpr hL) ht_gt1
  rw [gdIter_one]
  rcases (hmin x1).eq_or_lt with hfeq | hstrict
  · exact gradStep_sub_le_of_eq_min hf hmin ht0.le ht2.le hfeq (plBoundRight L μp t1)
  set x2 := x1 - t1 • gradient f x1
  have hμp := hpl.pos
  have hLμ : 0 < L - μ := sub_pos.mpr hf.lt
  have htL_gt1 : 1 < L * t1 := by linarith [(div_lt_iff₀ hL).mp ht_gt1]
  have htL_lt2 : L * t1 < 2 := by linarith [(lt_div_iff₀ hL).mp ht2]
  set β : ℝ := (L * t1 - 1) ^ 2 + μp * t1 * (2 - L * t1)
  have hβ_pos : 0 < β := by
    dsimp only [β]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (by linarith : L * t1 ≠ 1)),
      mul_nonneg (mul_nonneg hμp.le ht0.le) (by linarith : 0 ≤ 2 - L * t1)]
  have hreg := regimeQuadratic_neg_of_threshold_lt hL hμ ht1
  set s : ℝ := Real.sqrt (L * t1 - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = L * t1 - 1 := Real.sq_sqrt (by linarith)
  set g1 := gradient f x1
  set g2 := gradient f x2
  have hx2_mem : x2 ∈ Optimization.sublevelSet f x1 := by
    have hm := gradientDescent_step_mem_sublevelSet hf ht0.le ht2.le (x1 := x1)
    rwa [gdIter_one] at hm
  have hc_pl2 : -(1 / (2 * μp)) * ‖g2‖ ^ 2 + (f x2 - fStar) ≤ 0 := by
    have := hpl.bound hx2_mem
    linarith
  have hc_int1 := pep_interp_x1_x2 (t1 := t1) hf x1
  have hc_int2 := pep_interp_x2_x1 (t1 := t1) hf x1
  have h1Lt : 1 - L * t1 ≤ 0 := by linarith
  have hcoeff_sos :
      0 ≤ (1 - L * t1) * ((L * t1 - 2) * (μ * t1 - 2) - 1) / (2 * β * (L - μ)) :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos h1Lt hreg.le) (by positivity)
  have hnorm_sos :
      ‖s • g1 + (1 / s) • g2‖ ^ 2 =
        s ^ 2 * ‖g1‖ ^ 2 + 2 * (s * (1 / s)) * ⟪g1, g2⟫_ℝ + (1 / s) ^ 2 * ‖g2‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
      Real.norm_of_nonneg (one_div_nonneg.mpr hs_pos.le), real_inner_smul_left,
      real_inner_smul_right, mul_pow, mul_pow]
    ring
  have hsos_nn :
      0 ≤ (1 - L * t1) * ((L * t1 - 2) * (μ * t1 - 2) - 1) / (2 * β * (L - μ)) *
        ‖s • g1 + (1 / s) • g2‖ ^ 2 :=
    mul_nonneg hcoeff_sos (sq_nonneg _)
  have hid_f :
      (f x2 - fStar) - plBoundRight L μp t1 * (f x1 - fStar) -
        (μp * t1 * (2 - L * t1) / β) * (-(1 / (2 * μp)) * ‖g2‖ ^ 2 + (f x2 - fStar)) -
        ((L * t1 - 1) * (2 - L * t1) / β) *
          ((1 / (2 * (L - μ))) *
            (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
              2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) - f x2 + f x1 - ⟪g1, t1 • g1⟫_ℝ) -
        ((L * t1 - 1) / β) *
          ((1 / (2 * (L - μ))) *
            (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
              2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) - f x1 + f x2 + ⟪g2, t1 • g1⟫_ℝ) =
      -((1 - L * t1) * ((L * t1 - 2) * (μ * t1 - 2) - 1) / (2 * β * (L - μ)) *
        ‖s • g1 + (1 / s) • g2‖ ^ 2) := by
    have hin_g21 : ⟪g2, t1 • g1⟫_ℝ = t1 * ⟪g1, g2⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm g2 g1]
    have hin_g11 : ⟪g1, t1 • g1⟫_ℝ = t1 * ‖g1‖ ^ 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hin_g21, hin_g11, hnorm_sos]
    have hβne : β ≠ 0 := hβ_pos.ne'
    have hLμne : L - μ ≠ 0 := hLμ.ne'
    have hμpne : μp ≠ 0 := hμp.ne'
    have hsne : s ≠ 0 := hs_pos.ne'
    have hg1_coeff :
        -(((L * t1 - 1) * (2 - L * t1) / β) *
            (1 / (2 * (L - μ)) * (1 + μ * L * t1 ^ 2 - 2 * μ * t1) - t1) +
          ((L * t1 - 1) / β) *
            (1 / (2 * (L - μ)) * (1 + μ * L * t1 ^ 2 - 2 * μ * t1))) =
        -((1 - L * t1) * ((L * t1 - 2) * (μ * t1 - 2) - 1) / (2 * β * (L - μ)) * s ^ 2) := by
      rw [hs_sq]
      field_simp [hβne, hLμne]
      ring
    have hg2_coeff :
        (μp * t1 * (2 - L * t1) / β) * (1 / (2 * μp)) -
          ((L * t1 - 1) * (2 - L * t1) / β + (L * t1 - 1) / β) * (1 / (2 * (L - μ))) =
        -((1 - L * t1) * ((L * t1 - 2) * (μ * t1 - 2) - 1) / (2 * β * (L - μ)) *
          (1 / s) ^ 2) := by
      have hs_inv_sq : (1 / s) ^ 2 = 1 / (L * t1 - 1) := by
        rw [one_div_pow, hs_sq]
      have hLt1_ne : L * t1 - 1 ≠ 0 := by linarith
      have hcancel :
          (1 - L * t1) * ((L * t1 - 2) * (μ * t1 - 2) - 1) / (2 * β * (L - μ)) *
            (1 / (L * t1 - 1)) =
          -(((L * t1 - 2) * (μ * t1 - 2) - 1) / (2 * β * (L - μ))) := by
        field_simp [hLt1_ne, hβne, hLμne]
        ring
      rw [hs_inv_sq, hcancel]
      field_simp [hβne, hLμne, hμpne]
      ring
    have hg12_coeff :
        -(((L * t1 - 1) * (2 - L * t1) / β + (L * t1 - 1) / β) *
            (1 / (2 * (L - μ)) * (2 * (μ * t1 - 1))) +
          ((L * t1 - 1) / β) * t1) =
        -((1 - L * t1) * ((L * t1 - 2) * (μ * t1 - 2) - 1) / (2 * β * (L - μ)) *
          (2 * (s * (1 / s)))) := by
      have hss : s * (1 / s) = 1 := mul_one_div_cancel hsne
      rw [hss]
      field_simp [hβne, hLμne]
      ring
    have hf1_coeff :
        -plBoundRight L μp t1 - (L * t1 - 1) * (2 - L * t1) / β + (L * t1 - 1) / β = 0 := by
      rw [plBoundRight_def]
      change -((L * t1 - 1) ^ 2 / β) - (L * t1 - 1) * (2 - L * t1) / β + (L * t1 - 1) / β = 0
      field_simp [hβne]
      ring
    have hf2_coeff :
        1 - (μp * t1 * (2 - L * t1) / β) + (L * t1 - 1) * (2 - L * t1) / β -
          (L * t1 - 1) / β = 0 := by
      field_simp [hβne]
      dsimp only [β]
      ring
    linear_combination
      ‖g1‖ ^ 2 * hg1_coeff + ‖g2‖ ^ 2 * hg2_coeff + ⟪g1, g2⟫_ℝ * hg12_coeff +
        (f x1 - fStar) * hf1_coeff + (f x2 - fStar) * hf2_coeff
  have h1 : (μp * t1 * (2 - L * t1) / β) * (-(1 / (2 * μp)) * ‖g2‖ ^ 2 + (f x2 - fStar)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg (mul_nonneg hμp.le ht0.le) (by linarith)) hβ_pos.le) hc_pl2
  have h2 :
      ((L * t1 - 1) * (2 - L * t1) / β) *
        ((1 / (2 * (L - μ))) *
          (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
            2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) - f x2 + f x1 - ⟪g1, t1 • g1⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) hβ_pos.le) hc_int2
  have h3 :
      ((L * t1 - 1) / β) *
        ((1 / (2 * (L - μ))) *
          (‖g2‖ ^ 2 + (1 + μ * L * t1 ^ 2 - 2 * μ * t1) * ‖g1‖ ^ 2 +
            2 * (μ * t1 - 1) * ⟪g1, g2⟫_ℝ) - f x1 + f x2 + ⟪g2, t1 • g1⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hβ_pos.le) hc_int1
  linarith

/-- **Unified sharpened PŁ convergence theorem:** for $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$
with $L > 0$, $\mu \le 0$, and PŁ constant $\mu_p$, one gradient step with any $t_1 \in (0, 2/L)$
satisfies $f(x_2) - f^\star \le \mathrm{plWorstCaseRate}(\mu, L, \mu_p, t_1)(f(x_1) - f^\star)$. -/
theorem pl_pep_bound {n : ℕ} {μ L μp fStar t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f)) (hμ : μ ≤ 0)
    (hpl : Optimization.SatisfiesPolyakLojasiewiczOn μp (Optimization.sublevelSet f x1) f
      (gradient f) fStar)
    (hmin : ∀ x, fStar ≤ f x) (ht0 : 0 < t1) (ht2 : t1 < 2 / L) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ t1) x1 1) - fStar ≤
      plWorstCaseRate μ L μp t1 * (f x1 - fStar) := by
  by_cases hlt : t1 < 1 / L
  · rw [plWorstCaseRate_of_lt hlt]
    exact pl_pep_bound_left hf hμ hpl hmin ht0 hlt
  push Not at hlt
  by_cases hle : t1 ≤ plThresholdStep μ L
  · rw [plWorstCaseRate_of_mem_Icc hlt hle]
    exact pl_pep_bound_mid hf hμ hpl hmin hlt hle
  push Not at hle
  rw [plWorstCaseRate_of_gt hlt hle]
  exact pl_pep_bound_right hf hμ hpl hmin hle ht2

/-- Ratio form of `pl_pep_bound` when $f^\star < f(x_1)$:
$\frac{f(x_2) - f^\star}{f(x_1) - f^\star} \le \mathrm{plWorstCaseRate}(\mu, L, \mu_p, t_1)$. -/
theorem pl_pep_bound_ratio {n : ℕ} {μ L μp fStar t1 : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds μ L f (gradient f)) (hμ : μ ≤ 0)
    (hpl : Optimization.SatisfiesPolyakLojasiewiczOn μp (Optimization.sublevelSet f x1) f
      (gradient f) fStar)
    (hmin : ∀ x, fStar ≤ f x) (ht0 : 0 < t1) (ht2 : t1 < 2 / L) (hstrict : fStar < f x1) :
    (f (Optimization.gdIter (gradient f) (fun _ ↦ t1) x1 1) - fStar) / (f x1 - fStar) ≤
      plWorstCaseRate μ L μp t1 :=
  (div_le_iff₀ (sub_pos.mpr hstrict)).mpr (pl_pep_bound hf hμ hpl hmin ht0 ht2)

/-- **Special case $\mu = -L$ and $t_1 = 1/L$:** for $f \in \mathcal{F}_{-L, L}(\mathbb{R}^n)$
satisfying the PŁ inequality with constant $\mu_p$, one step with $t_1 = 1/L$ satisfies
$f(x_2) - f^\star \le \frac{2L - 2\mu_p}{2L + \mu_p}(f(x_1) - f^\star)$. -/
theorem pl_pep_bound_special {n : ℕ} {L μp fStar : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x1 : EuclideanSpace ℝ (Fin n)}
    (hf : Optimization.HasCurvatureBounds (-L) L f (gradient f))
    (hpl : Optimization.SatisfiesPolyakLojasiewiczOn μp (Optimization.sublevelSet f x1) f
      (gradient f) fStar)
    (hmin : ∀ x, fStar ≤ f x) :
    f (Optimization.gdIter (gradient f) (fun _ ↦ 1 / L) x1 1) - fStar ≤
      ((2 * L - 2 * μp) / (2 * L + μp)) * (f x1 - fStar) := by
  have hL := hf.pos_upper
  have hthresh := plThresholdStep_mem_Ico hL (by linarith : -L ≤ 0)
  have hmid := pl_pep_bound_mid hf (by linarith : -L ≤ 0) hpl hmin le_rfl hthresh.1
  have hdenom : 2 * L + μp ≠ 0 := by
    have := hpl.pos
    linarith
  rwa [plBoundMid_special hL hdenom] at hmid

end Papers.arxiv_2204_00647

end
