module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2205_04084.ExtensionEnergy

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Poisson Half-Plane Extension, Half-Laplacian DtN Equivalence, and Peierls–Nabarro Witness

Formalization of the Poisson half-plane representation and Dirichlet-to-Neumann equivalence in
Section 2.1 (`\label{equivalent_boiled_down_prob}`, lines 141–146) of Debajyoti Choudhuri,
*A quick sneak-peek at the $s$-fractional Laplacian operator* (`arXiv:2205.04084`), together with a
concrete Peierls–Nabarro kink witness separating the true signs from the source's boundary and 1D
signs.

## Main declarations

* `Papers.arxiv_2205_04084.poissonHalfPlane`,
  `Papers.arxiv_2205_04084.poissonHalfPlane_eq_csPoissonExtension`,
  `Papers.arxiv_2205_04084.partialY_poissonHalfPlane_eq`,
  `Papers.arxiv_2205_04084.poissonHalfPlane_harmonic`,
  `Papers.arxiv_2205_04084.tendsto_poissonHalfPlane_boundary`,
  `Papers.arxiv_2205_04084.tendsto_poissonHalfPlane_vertical`,
  `Papers.arxiv_2205_04084.tendsto_sub_poissonHalfPlane_div_eq_fracLaplacian1D`,
  `Papers.arxiv_2205_04084.tendsto_neg_partialY_poissonHalfPlane_eq_fracLaplacian1D`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_add_deriv_potential_eq_zero_of_neumann`: Poisson
  half-plane
  extension, compatibility with `TauCeti.RealFracSobolev.csPoissonExtension (E := ℝ) (1 / 2)`,
  harmonicity, boundary trace recovery, Dirichlet-to-Neumann convergence to
  `FractionalEvolution.fracLaplacian1D (1 / 2)`, and repaired 1D equation
  `(-Δ)^{1/2} v + W'(v) = 0`.
* `Papers.arxiv_2205_04084.peierlsNabarroPotential`,
  `Papers.arxiv_2205_04084.peierlsNabarroProfile`,
  `Papers.arxiv_2205_04084.peierlsNabarroExtension`,
  `Papers.arxiv_2205_04084.peierlsNabarroExtension_eq_poissonHalfPlane`,
  `Papers.arxiv_2205_04084.peierlsNabarroExtension_harmonic`,
  `Papers.arxiv_2205_04084.partialY_peierlsNabarroExtension_zero_eq_deriv_potential`,
  `Papers.arxiv_2205_04084.halfPlaneEnergyDeriv_peierlsNabarro_eq_zero`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_peierlsNabarroProfile`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_peierlsNabarroProfile_eq_neg_deriv_potential`,
  `Papers.arxiv_2205_04084.partialY_peierlsNabarroExtension_one_ne_neg_deriv_potential`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_peierlsNabarroProfile_one_ne_deriv_potential`: explicit
  Peierls–Nabarro kink witness and strict refutations at `x = 1`.

## Source correspondence

* `notes_on_fractional_Laplacian.tex` (Section 2.1):
  - `\label{equivalent_boiled_down_prob}` (lines 141–145):
    `Papers.arxiv_2205_04084.poissonHalfPlane`,
    `Papers.arxiv_2205_04084.poissonHalfPlane_eq_csPoissonExtension`,
    `Papers.arxiv_2205_04084.partialY_poissonHalfPlane_eq`,
    `Papers.arxiv_2205_04084.poissonHalfPlane_harmonic`,
    `Papers.arxiv_2205_04084.tendsto_poissonHalfPlane_boundary`,
    `Papers.arxiv_2205_04084.tendsto_poissonHalfPlane_vertical`,
    `Papers.arxiv_2205_04084.tendsto_sub_poissonHalfPlane_div_eq_fracLaplacian1D`,
    `Papers.arxiv_2205_04084.tendsto_neg_partialY_poissonHalfPlane_eq_fracLaplacian1D`,
    `Papers.arxiv_2205_04084.fracLaplacian1D_add_deriv_potential_eq_zero_of_neumann`.

## Formalization Notes

* Display `\eqref{equivalent_boiled_down_prob}` (line 144) writes `(-Δ)^{1/2} V = W'(v)` in `ℝ`
  (applying `(-Δ)^{1/2}` to `V` and flipping the sign of `W'(v)`); combining the true Neumann
  condition `∂_y V(x, 0) = +W'(v(x))` with the Dirichlet-to-Neumann relation
  `(-Δ)^{1/2} v(x) = -lim_{y → 0⁺} ∂_y V(x, y)` gives `(-Δ)^{1/2} v + W'(v) = 0`.
* `peierlsNabarroExtension` and `peierlsNabarroProfile` with `peierlsNabarroPotential` give a
  concrete critical kink refuting both line 138 (`∂_y V(1, 0) ≠ -W'(v(1))`) and line 144
  (`(-Δ)^{1/2} v(1) ≠ W'(v(1))`).
-/

@[expose] public section

noncomputable section


namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped ContDiff Real Topology

/-! ### Poisson half-plane extension and Dirichlet-to-Neumann equivalence -/

section PoissonHalfPlane

/-- Poisson half-plane extension of boundary data `v : ℝ → ℝ`:
`P[v](x, y) = π⁻¹ * ∫ z : ℝ, (y / ((x - z)² + y²)) * v z`. -/
def poissonHalfPlane (v : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ z : ℝ, (y / ((x - z) ^ 2 + y ^ 2)) * v z

/-- Definitional formula for `poissonHalfPlane`. -/
theorem poissonHalfPlane_def (v : ℝ → ℝ) (x y : ℝ) :
    poissonHalfPlane v x y = Real.pi⁻¹ * ∫ z : ℝ, (y / ((x - z) ^ 2 + y ^ 2)) * v z := rfl

@[simp] theorem poissonHalfPlane_zero (x y : ℝ) : poissonHalfPlane 0 x y = 0 := by
  simp [poissonHalfPlane_def]

@[simp] theorem poissonHalfPlane_zero_right (v : ℝ → ℝ) (x : ℝ) : poissonHalfPlane v x 0 = 0 := by
  simp [poissonHalfPlane_def]

private lemma fracPoissonKernel_half_eq (y w : ℝ) :
    TauCeti.RealFracSobolev.fracPoissonKernel (1 / 2) y w = Real.pi⁻¹ * y / (w ^ 2 + y ^ 2) := by
  rw [TauCeti.RealFracSobolev.fracPoissonKernel_def, Module.finrank_self, Nat.cast_one,
    show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    TauCeti.RealFracSobolev.fracPoissonConst_one_half_one,
    show (2 * (2 : ℝ)⁻¹ : ℝ) = 1 by norm_num, Real.rpow_one,
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one, Real.norm_eq_abs, sq_abs]

/-- Exact agreement between `poissonHalfPlane v x y` and
`TauCeti.RealFracSobolev.csPoissonExtension (E := ℝ) (1 / 2) v x y` for all `x y : ℝ`. -/
theorem poissonHalfPlane_eq_csPoissonExtension (v : ℝ → ℝ) (x y : ℝ) :
    poissonHalfPlane v x y =
      TauCeti.RealFracSobolev.csPoissonExtension (E := ℝ) (1 / 2) v x y := by
  rw [poissonHalfPlane_def, TauCeti.RealFracSobolev.csPoissonExtension_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; rw [fracPoissonKernel_half_eq]; ring

/-- Constant boundary data extend constantly into `ℝ × (0, ∞)` under `poissonHalfPlane`. -/
theorem poissonHalfPlane_const (c x : ℝ) {y : ℝ} (hy : 0 < y) :
    poissonHalfPlane (fun _ ↦ c) x y = c := by
  rw [poissonHalfPlane_eq_csPoissonExtension (fun _ ↦ c) x y,
    TauCeti.RealFracSobolev.csPoissonExtension_def, integral_mul_const,
    integral_sub_left_eq_self (fun w : ℝ ↦ TauCeti.RealFracSobolev.fracPoissonKernel (1 / 2) y w)
      volume x,
    TauCeti.RealFracSobolev.integral_fracPoissonKernel (E := ℝ) (by norm_num) hy, one_mul]

private lemma integrable_poissonKernel_1D {y : ℝ} (hy : 0 < y) :
    Integrable (fun u : ℝ ↦ y / (u ^ 2 + y ^ 2)) volume := by
  refine ((TauCeti.RealFracSobolev.integrable_fracPoissonKernel (s := 1 / 2) (E := ℝ)
    (by norm_num) hy).const_mul Real.pi).congr (.of_forall fun u ↦ ?_)
  dsimp only; rw [fracPoissonKernel_half_eq]; field_simp [Real.pi_ne_zero]

private lemma integrable_inv_add_sq {y : ℝ} (hy : 0 < y) :
    Integrable (fun u : ℝ ↦ (u ^ 2 + y ^ 2)⁻¹) volume := by
  refine ((integrable_poissonKernel_1D hy).const_mul y⁻¹).congr (.of_forall fun u ↦ ?_)
  dsimp only; field_simp [hy.ne']

private lemma integrable_poissonKernel_mul_weighted_1D {v : ℝ → ℝ}
    (hv : TauCeti.RealFracSobolev.MemWeightedLs (1 / 2) v) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z : ℝ ↦ (y / ((x - z) ^ 2 + y ^ 2)) * v z) volume := by
  refine ((TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul (s := 1 / 2) (E := ℝ)
    (by norm_num) hy hv x).const_mul Real.pi).congr (.of_forall fun z ↦ ?_)
  dsimp only; rw [fracPoissonKernel_half_eq]; field_simp [Real.pi_ne_zero]

private lemma inv_sub_sq_add_sq_le_weighted {x₀ R a x y z : ℝ} (hx : |x - x₀| ≤ R)
    (hy : a ≤ y) (ha : 0 < a) :
    ((x - z) ^ 2 + y ^ 2)⁻¹ ≤
      ((2 + 2 * x₀ ^ 2) * max 2 ((2 * R ^ 2 + 1) / a ^ 2)) / (1 + z ^ 2) := by
  have hden : 0 < (x - z) ^ 2 + y ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (ha.trans_le hy))
  have hz_pos : 0 < 1 + z ^ 2 := by positivity
  rw [inv_eq_one_div, div_le_div_iff₀ hden hz_pos, one_mul]
  have htri : |z - x₀| ≤ |x - z| + R := by
    calc |z - x₀| = |(z - x) + (x - x₀)| := by ring_nf
      _ ≤ |z - x| + |x - x₀| := abs_add_le _ _
      _ = |x - z| + |x - x₀| := by rw [abs_sub_comm]
      _ ≤ |x - z| + R := by gcongr
  have hzx₀ : (z - x₀) ^ 2 ≤ 2 * (x - z) ^ 2 + 2 * R ^ 2 := by
    have hsq := sq_le_sq' (by linarith [abs_nonneg (z - x₀), abs_nonneg (x - z),
      (abs_nonneg (x - x₀)).trans hx]) htri
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (|x - z| - R), sq_abs (x - z)]
  have hy_ge : 1 ≤ y ^ 2 / a ^ 2 := (one_le_div (sq_pos_of_pos ha)).mpr (sq_le_sq' (by linarith) hy)
  set M : ℝ := max 2 ((2 * R ^ 2 + 1) / a ^ 2)
  have hmid : 1 + (z - x₀) ^ 2 ≤ M * ((x - z) ^ 2 + y ^ 2) := by
    calc 1 + (z - x₀) ^ 2 ≤ 2 * (x - z) ^ 2 + (2 * R ^ 2 + 1) := by linarith
      _ ≤ 2 * (x - z) ^ 2 + (2 * R ^ 2 + 1) * (y ^ 2 / a ^ 2) := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hy_ge
      _ = 2 * (x - z) ^ 2 + ((2 * R ^ 2 + 1) / a ^ 2) * y ^ 2 := by ring
      _ ≤ M * (x - z) ^ 2 + M * y ^ 2 := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = M * ((x - z) ^ 2 + y ^ 2) := by ring
  have hz_le : 1 + z ^ 2 ≤ (2 + 2 * x₀ ^ 2) * (1 + (z - x₀) ^ 2) := by
    have hzsq : z ^ 2 ≤ 2 * (z - x₀) ^ 2 + 2 * x₀ ^ 2 := by
      nlinarith [sq_nonneg (z - x₀ - x₀), show z ^ 2 = ((z - x₀) + x₀) ^ 2 by ring]
    nlinarith [sq_nonneg x₀, sq_nonneg (z - x₀)]
  calc 1 + z ^ 2 ≤ (2 + 2 * x₀ ^ 2) * (1 + (z - x₀) ^ 2) := hz_le
    _ ≤ (2 + 2 * x₀ ^ 2) * (M * ((x - z) ^ 2 + y ^ 2)) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
    _ = (2 + 2 * x₀ ^ 2) * M * ((x - z) ^ 2 + y ^ 2) := by ring

private lemma integrable_weighted_of_memWeightedLs_half {v : ℝ → ℝ}
    (hv : TauCeti.RealFracSobolev.MemWeightedLs (1 / 2) v) :
    Integrable (fun z : ℝ ↦ |v z| / (1 + z ^ 2)) volume := by
  refine hv.abs.integrable_weighted.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [Module.finrank_self, Nat.cast_one, show (1 : ℝ) + 2 * (1 / 2 : ℝ) = 2 by norm_num,
    Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma integrable_kernel_mul_of_weighted_bound {v : ℝ → ℝ}
    (hv : TauCeti.RealFracSobolev.MemWeightedLs (1 / 2) v) {C : ℝ} {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_bdd : ∀ z : ℝ, |K z| ≤ C / (1 + z ^ 2)) :
    Integrable (fun z : ℝ ↦ K z * v z) volume := by
  refine ((integrable_weighted_of_memWeightedLs_half hv).const_mul (max C 0)).mono'
    (hK_meas.aestronglyMeasurable.mul hv.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |K z| * |v z| ≤ (C / (1 + z ^ 2)) * |v z| :=
        mul_le_mul_of_nonneg_right (hK_bdd z) (abs_nonneg _)
    _ ≤ (max C 0 / (1 + z ^ 2)) * |v z| := by
        gcongr
        exact le_max_left C 0
    _ = max C 0 * (|v z| / (1 + z ^ 2)) := by ring

private lemma continuous_poisson_quot {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    Continuous (fun z : ℝ ↦ y / ((x - z) ^ 2 + a ^ 2)) :=
  Continuous.div continuous_const (by fun_prop) fun z ↦ by positivity

private lemma continuous_poisson_derivX_kernel (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun z : ℝ ↦ -2 * (x - z) * y / ((x - z) ^ 2 + y ^ 2) ^ 2) :=
  Continuous.div (by fun_prop) (by fun_prop) fun z ↦ by positivity

private lemma continuous_poisson_derivY_kernel (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun z : ℝ ↦ ((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) :=
  Continuous.div (by fun_prop) (by fun_prop) fun z ↦ by positivity

private lemma partialX_poissonHalfPlane_hasDerivAt {v : ℝ → ℝ}
    (hv : TauCeti.RealFracSobolev.MemWeightedLs (1 / 2) v) (x₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ poissonHalfPlane v x y)
      (Real.pi⁻¹ * ∫ z : ℝ, (-2 * (x₀ - z) * y / ((x₀ - z) ^ 2 + y ^ 2) ^ 2) * v z) x₀ := by
  set C : ℝ := (2 + 2 * x₀ ^ 2) * max 2 ((2 * 1 ^ 2 + 1) / y ^ 2)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x z ↦ (y / ((x - z) ^ 2 + y ^ 2)) * v z)
    (F' := fun x z ↦ (-2 * (x - z) * y / ((x - z) ^ 2 + y ^ 2) ^ 2) * v z)
    (x₀ := x₀) (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦
      (continuous_poisson_quot hy x y).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (integrable_poissonKernel_mul_weighted_1D hv x₀ hy)
    ((continuous_poisson_derivX_kernel x₀ hy).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (Eventually.of_forall fun z x hx ↦ by
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hx
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_sq]
      have hden_pos : 0 < (x - z) ^ 2 + y ^ 2 := by positivity
      have hnum : |-2 * (x - z) * y| ≤ (x - z) ^ 2 + y ^ 2 := by
        rw [show -2 * (x - z) * y = -(2 * (x - z) * y) by ring, abs_neg, abs_mul, abs_mul,
          abs_of_pos zero_lt_two, abs_of_pos hy]
        nlinarith [sq_nonneg (|x - z| - y), sq_abs (x - z)]
      have hk_bd : |-2 * (x - z) * y| / ((x - z) ^ 2 + y ^ 2) ^ 2 ≤ ((x - z) ^ 2 + y ^ 2)⁻¹ := by
        rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
        calc |-2 * (x - z) * y| ≤ (x - z) ^ 2 + y ^ 2 := hnum
          _ = ((x - z) ^ 2 + y ^ 2)⁻¹ * ((x - z) ^ 2 + y ^ 2) ^ 2 := by
              field_simp [hden_pos.ne']
      calc |-2 * (x - z) * y| / ((x - z) ^ 2 + y ^ 2) ^ 2 * |v z|
          ≤ ((x - z) ^ 2 + y ^ 2)⁻¹ * |v z| := mul_le_mul_of_nonneg_right hk_bd (abs_nonneg _)
        _ ≤ (C / (1 + z ^ 2)) * |v z| :=
            mul_le_mul_of_nonneg_right
              (inv_sub_sq_add_sq_le_weighted hx.le le_rfl hy) (abs_nonneg _)
        _ = C * (|v z| / (1 + z ^ 2)) := by ring)
    ((integrable_weighted_of_memWeightedLs_half hv).const_mul C)
    (Eventually.of_forall fun z x _ ↦ by
      have hden : (x - z) ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hd : HasDerivAt (fun t : ℝ ↦ (t - z) ^ 2 + y ^ 2) (2 * (x - z)) x := by
        simpa using (((hasDerivAt_id x).sub_const z).pow 2).add_const (y ^ 2)
      exact (((hasDerivAt_const x y).div hd hden).mul_const (v z)).congr_deriv (by ring))
  simpa only [poissonHalfPlane_def] using hderiv.2.const_mul Real.pi⁻¹

private lemma partialY_poissonHalfPlane_hasDerivAt {v : ℝ → ℝ}
    (hv : TauCeti.RealFracSobolev.MemWeightedLs (1 / 2) v) (x : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun y : ℝ ↦ poissonHalfPlane v x y)
      (Real.pi⁻¹ * ∫ z : ℝ, (((x - z) ^ 2 - y₀ ^ 2) / ((x - z) ^ 2 + y₀ ^ 2) ^ 2) * v z) y₀ := by
  set a : ℝ := y₀ / 2
  have ha : 0 < a := by positivity
  set C : ℝ := (2 + 2 * x ^ 2) * max 2 ((2 * 0 ^ 2 + 1) / a ^ 2)
  have hmeas_ball : ∀ᶠ y : ℝ in 𝓝 y₀, AEStronglyMeasurable
      (fun z : ℝ ↦ (y / ((x - z) ^ 2 + y ^ 2)) * v z) volume := by
    filter_upwards [Ioi_mem_nhds hy₀] with y (hy : 0 < y)
    exact (continuous_poisson_quot hy x y).aestronglyMeasurable.mul hv.aestronglyMeasurable
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y z ↦ (y / ((x - z) ^ 2 + y ^ 2)) * v z)
    (F' := fun y z ↦ (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * v z)
    (x₀ := y₀) (s := Metric.ball y₀ a) (Metric.ball_mem_nhds y₀ ha)
    hmeas_ball (integrable_poissonKernel_mul_weighted_1D hv x hy₀)
    ((continuous_poisson_derivY_kernel x hy₀).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (Eventually.of_forall fun z y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hy
      have hy_ge : a ≤ y := by have := (abs_sub_le_iff.mp hy.le).2; dsimp only [a] at *; linarith
      have hden_pos : 0 < (x - z) ^ 2 + y ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (ha.trans_le hy_ge))
      have hnum : |(x - z) ^ 2 - y ^ 2| ≤ (x - z) ^ 2 + y ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - z), sq_nonneg y]
      have hk_bd : |(x - z) ^ 2 - y ^ 2| / ((x - z) ^ 2 + y ^ 2) ^ 2 ≤ ((x - z) ^ 2 + y ^ 2)⁻¹ := by
        rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
        calc |(x - z) ^ 2 - y ^ 2| ≤ (x - z) ^ 2 + y ^ 2 := hnum
          _ = ((x - z) ^ 2 + y ^ 2)⁻¹ * ((x - z) ^ 2 + y ^ 2) ^ 2 := by
              field_simp [hden_pos.ne']
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_sq]
      calc |(x - z) ^ 2 - y ^ 2| / ((x - z) ^ 2 + y ^ 2) ^ 2 * |v z|
          ≤ ((x - z) ^ 2 + y ^ 2)⁻¹ * |v z| := mul_le_mul_of_nonneg_right hk_bd (abs_nonneg _)
        _ ≤ (C / (1 + z ^ 2)) * |v z| := mul_le_mul_of_nonneg_right
            (inv_sub_sq_add_sq_le_weighted (by simp) hy_ge ha) (abs_nonneg _)
        _ = C * (|v z| / (1 + z ^ 2)) := by ring)
    ((integrable_weighted_of_memWeightedLs_half hv).const_mul C)
    (Eventually.of_forall fun z y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hy
      have hy_ge : a ≤ y := by have := (abs_sub_le_iff.mp hy.le).2; dsimp only [a] at *; linarith
      have hden : (x - z) ^ 2 + y ^ 2 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (ha.trans_le hy_ge))).ne'
      have hd : HasDerivAt (fun t : ℝ ↦ (x - z) ^ 2 + t ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y).const_add ((x - z) ^ 2)
      exact (((hasDerivAt_id y).div hd hden).mul_const (v z)).congr_deriv
        (by simp only [id_eq]; ring))
  simpa only [poissonHalfPlane_def] using hderiv.2.const_mul Real.pi⁻¹

/-- Exact vertical partial derivative formula for `poissonHalfPlane v` in `ℝ × (0, ∞)`. -/
theorem partialY_poissonHalfPlane_eq {v : ℝ → ℝ}
    (hv : TauCeti.RealFracSobolev.MemWeightedLs (1 / 2) v) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    partialY (fun p : ℝ × ℝ ↦ poissonHalfPlane v p.1 p.2) x y =
      Real.pi⁻¹ * ∫ z : ℝ, (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * v z :=
  (partialY_poissonHalfPlane_hasDerivAt hv x hy).deriv

/-- **Harmonicity of the Poisson half-plane extension:** for every `v ∈ L_{1/2}(ℝ)` (and in
particular every bounded measurable `v`), `poissonHalfPlane v` is twice differentiable in both
`x` and `y` on `ℝ × (0, ∞)` and satisfies `∂_xx V + ∂_yy V = 0`. -/
theorem poissonHalfPlane_harmonic {v : ℝ → ℝ}
    (hv : TauCeti.RealFracSobolev.MemWeightedLs (1 / 2) v) {x y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (fun t : ℝ ↦ poissonHalfPlane v t y) x ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ partialX (fun p : ℝ × ℝ ↦ poissonHalfPlane v p.1 p.2) t y)
        x ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ poissonHalfPlane v x t) y ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ partialY (fun p : ℝ × ℝ ↦ poissonHalfPlane v p.1 p.2) x t)
        y ∧
      partialX (fun p : ℝ × ℝ ↦ partialX (fun q : ℝ × ℝ ↦ poissonHalfPlane v q.1 q.2) p.1 p.2)
          x y +
        partialY (fun p : ℝ × ℝ ↦ partialY (fun q : ℝ × ℝ ↦ poissonHalfPlane v q.1 q.2) p.1 p.2)
          x y = 0 := by
  have hd1x : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ poissonHalfPlane v s y)
      (Real.pi⁻¹ * ∫ z : ℝ, (-2 * (t - z) * y / ((t - z) ^ 2 + y ^ 2) ^ 2) * v z) t :=
    fun t ↦ partialX_poissonHalfPlane_hasDerivAt hv t hy
  have hd1y : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ poissonHalfPlane v x s)
      (Real.pi⁻¹ * ∫ z : ℝ, (((x - z) ^ 2 - t ^ 2) / ((x - z) ^ 2 + t ^ 2) ^ 2) * v z) t :=
    fun t ht ↦ partialY_poissonHalfPlane_hasDerivAt hv x ht
  set Cx : ℝ := (2 + 2 * x ^ 2) * max 2 ((2 * 1 ^ 2 + 1) / y ^ 2)
  have hint_px : Integrable
      (fun z : ℝ ↦ (-2 * (x - z) * y / ((x - z) ^ 2 + y ^ 2) ^ 2) * v z) volume :=
    integrable_kernel_mul_of_weighted_bound hv (continuous_poisson_derivX_kernel x hy).measurable
      fun z ↦ by
        have hden_pos : 0 < (x - z) ^ 2 + y ^ 2 := by positivity
        have hnum : |-2 * (x - z) * y| ≤ (x - z) ^ 2 + y ^ 2 := by
          rw [show -2 * (x - z) * y = -(2 * (x - z) * y) by ring, abs_neg, abs_mul, abs_mul,
            abs_of_pos zero_lt_two, abs_of_pos hy]
          nlinarith [sq_nonneg (|x - z| - y), sq_abs (x - z)]
        rw [abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos hden_pos)]
        have hinv := inv_sub_sq_add_sq_le_weighted (x₀ := x) (R := 1) (a := y) (x := x)
          (y := y) (z := z) (by simp) le_rfl hy
        have hsq_bd : (x - z) ^ 2 + y ^ 2 ≤ Cx / (1 + z ^ 2) * ((x - z) ^ 2 + y ^ 2) ^ 2 := by
          have hmul : ((x - z) ^ 2 + y ^ 2) ^ 2 * ((x - z) ^ 2 + y ^ 2)⁻¹ ≤
              ((x - z) ^ 2 + y ^ 2) ^ 2 * (Cx / (1 + z ^ 2)) := by gcongr
          calc (x - z) ^ 2 + y ^ 2 = ((x - z) ^ 2 + y ^ 2) ^ 2 * ((x - z) ^ 2 + y ^ 2)⁻¹ := by
                field_simp [hden_pos.ne']
            _ ≤ ((x - z) ^ 2 + y ^ 2) ^ 2 * (Cx / (1 + z ^ 2)) := hmul
            _ = Cx / (1 + z ^ 2) * ((x - z) ^ 2 + y ^ 2) ^ 2 := by ring
        exact hnum.trans hsq_bd
  have hcont_d2x : ∀ t : ℝ,
      Continuous (fun z : ℝ ↦ 2 * y * (3 * (t - z) ^ 2 - y ^ 2) / ((t - z) ^ 2 + y ^ 2) ^ 3) :=
    fun t ↦ Continuous.div (by fun_prop) (by fun_prop) fun z ↦ by positivity
  have hd2x_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t z ↦ (-2 * (t - z) * y / ((t - z) ^ 2 + y ^ 2) ^ 2) * v z)
    (F' := fun t z ↦ (2 * y * (3 * (t - z) ^ 2 - y ^ 2) / ((t - z) ^ 2 + y ^ 2) ^ 3) * v z)
    (x₀ := x) (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun t ↦
      (continuous_poisson_derivX_kernel t hy).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    hint_px ((hcont_d2x x).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (Eventually.of_forall fun z t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at ht
      have hden_pos : 0 < (t - z) ^ 2 + y ^ 2 := by positivity
      have hnum : |2 * y * (3 * (t - z) ^ 2 - y ^ 2)| ≤ 6 * y * ((t - z) ^ 2 + y ^ 2) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hinner : |3 * (t - z) ^ 2 - y ^ 2| ≤ 3 * ((t - z) ^ 2 + y ^ 2) :=
          abs_le.mpr ⟨by nlinarith [sq_nonneg (t - z), sq_nonneg y],
            by nlinarith [sq_nonneg (t - z), sq_nonneg y]⟩
        exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
      have hk_bd : |2 * y * (3 * (t - z) ^ 2 - y ^ 2)| / ((t - z) ^ 2 + y ^ 2) ^ 3 ≤
          (6 / y) * ((t - z) ^ 2 + y ^ 2)⁻¹ := by
        have hsq : y ^ 2 ≤ (t - z) ^ 2 + y ^ 2 := by linarith [sq_nonneg (t - z)]
        rw [div_le_iff₀ (pow_pos hden_pos 3)]
        calc |2 * y * (3 * (t - z) ^ 2 - y ^ 2)| ≤ 6 * y * ((t - z) ^ 2 + y ^ 2) := hnum
          _ = (6 / y) * y ^ 2 * ((t - z) ^ 2 + y ^ 2) := by field_simp [hy.ne']
          _ ≤ (6 / y) * ((t - z) ^ 2 + y ^ 2) * ((t - z) ^ 2 + y ^ 2) := by gcongr
          _ = (6 / y) * ((t - z) ^ 2 + y ^ 2)⁻¹ * ((t - z) ^ 2 + y ^ 2) ^ 3 := by
              field_simp [hden_pos.ne']
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos hden_pos 3)]
      calc |2 * y * (3 * (t - z) ^ 2 - y ^ 2)| / ((t - z) ^ 2 + y ^ 2) ^ 3 * |v z|
          ≤ (6 / y) * ((t - z) ^ 2 + y ^ 2)⁻¹ * |v z| :=
            mul_le_mul_of_nonneg_right hk_bd (abs_nonneg _)
        _ ≤ (6 / y) * (Cx / (1 + z ^ 2)) * |v z| := by
            gcongr; exact inv_sub_sq_add_sq_le_weighted ht.le le_rfl hy
        _ = (6 / y * Cx) * (|v z| / (1 + z ^ 2)) := by ring)
    ((integrable_weighted_of_memWeightedLs_half hv).const_mul (6 / y * Cx))
    (Eventually.of_forall fun z t _ ↦ by
      have hden1 : (t - z) ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun s : ℝ ↦ -2 * (s - z) * y) (-2 * y) t := by
        simpa using (((hasDerivAt_id t).sub_const z).const_mul (-2)).mul_const y
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((s - z) ^ 2 + y ^ 2) ^ 2)
          (2 * ((t - z) ^ 2 + y ^ 2) * (2 * (t - z))) t :=
        (((((hasDerivAt_id t).sub_const z).pow 2).add_const (y ^ 2)).pow 2).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
      exact ((hd1.div hd2 (pow_ne_zero 2 hden1)).mul_const (v z)).congr_deriv
        (by field_simp [hden1]; ring))
  set a : ℝ := y / 2
  have ha : 0 < a := by positivity
  set Cy : ℝ := (2 + 2 * x ^ 2) * max 2 ((2 * 0 ^ 2 + 1) / a ^ 2)
  have hint_py : Integrable
      (fun z : ℝ ↦ (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * v z) volume :=
    integrable_kernel_mul_of_weighted_bound hv (continuous_poisson_derivY_kernel x hy).measurable
      fun z ↦ by
        have hden_pos : 0 < (x - z) ^ 2 + y ^ 2 := by positivity
        have hnum : |(x - z) ^ 2 - y ^ 2| ≤ (x - z) ^ 2 + y ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - z), sq_nonneg y]
        rw [abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos hden_pos)]
        have hinv := inv_sub_sq_add_sq_le_weighted (x₀ := x) (R := 0) (a := a) (x := x)
          (y := y) (z := z) (by simp) (by dsimp only [a]; linarith) ha
        have hsq_bd : (x - z) ^ 2 + y ^ 2 ≤ Cy / (1 + z ^ 2) * ((x - z) ^ 2 + y ^ 2) ^ 2 := by
          have hmul : ((x - z) ^ 2 + y ^ 2) ^ 2 * ((x - z) ^ 2 + y ^ 2)⁻¹ ≤
              ((x - z) ^ 2 + y ^ 2) ^ 2 * (Cy / (1 + z ^ 2)) := by gcongr
          calc (x - z) ^ 2 + y ^ 2 = ((x - z) ^ 2 + y ^ 2) ^ 2 * ((x - z) ^ 2 + y ^ 2)⁻¹ := by
                field_simp [hden_pos.ne']
            _ ≤ ((x - z) ^ 2 + y ^ 2) ^ 2 * (Cy / (1 + z ^ 2)) := hmul
            _ = Cy / (1 + z ^ 2) * ((x - z) ^ 2 + y ^ 2) ^ 2 := by ring
        exact hnum.trans hsq_bd
  have hcont_d2y : ∀ {t : ℝ}, 0 < t →
      Continuous (fun z : ℝ ↦ -2 * t * (3 * (x - z) ^ 2 - t ^ 2) / ((x - z) ^ 2 + t ^ 2) ^ 3) :=
    fun ht ↦ Continuous.div (by fun_prop) (by fun_prop) fun z ↦
      pow_ne_zero 3 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)).ne'
  have hmeas_d2y : ∀ᶠ t : ℝ in 𝓝 y, AEStronglyMeasurable
      (fun z : ℝ ↦ (((x - z) ^ 2 - t ^ 2) / ((x - z) ^ 2 + t ^ 2) ^ 2) * v z) volume := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact (continuous_poisson_derivY_kernel x ht).aestronglyMeasurable.mul hv.aestronglyMeasurable
  have hd2y_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t z ↦ (((x - z) ^ 2 - t ^ 2) / ((x - z) ^ 2 + t ^ 2) ^ 2) * v z)
    (F' := fun t z ↦ (-2 * t * (3 * (x - z) ^ 2 - t ^ 2) / ((x - z) ^ 2 + t ^ 2) ^ 3) * v z)
    (x₀ := y) (s := Metric.ball y a) (Metric.ball_mem_nhds y ha)
    hmeas_d2y hint_py ((hcont_d2y hy).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (Eventually.of_forall fun z t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at ht
      have ht_ge : a ≤ t := by have := (abs_sub_le_iff.mp ht.le).2; dsimp only [a] at *; linarith
      have ht_pos : 0 < t := ha.trans_le ht_ge
      have hden_pos : 0 < (x - z) ^ 2 + t ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht_pos)
      have hnum : |-2 * t * (3 * (x - z) ^ 2 - t ^ 2)| ≤ 6 * t * ((x - z) ^ 2 + t ^ 2) := by
        rw [show -2 * t * (3 * (x - z) ^ 2 - t ^ 2) = -(2 * t * (3 * (x - z) ^ 2 - t ^ 2)) by ring,
          abs_neg, abs_mul, abs_of_pos (by positivity)]
        have hinner : |3 * (x - z) ^ 2 - t ^ 2| ≤ 3 * ((x - z) ^ 2 + t ^ 2) :=
          abs_le.mpr ⟨by nlinarith [sq_nonneg (x - z), sq_nonneg t],
            by nlinarith [sq_nonneg (x - z), sq_nonneg t]⟩
        exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
      have hk_bd : |-2 * t * (3 * (x - z) ^ 2 - t ^ 2)| / ((x - z) ^ 2 + t ^ 2) ^ 3 ≤
          (6 / a) * ((x - z) ^ 2 + t ^ 2)⁻¹ := by
        have hsq : t ^ 2 ≤ (x - z) ^ 2 + t ^ 2 := by linarith [sq_nonneg (x - z)]
        rw [div_le_iff₀ (pow_pos hden_pos 3)]
        calc |-2 * t * (3 * (x - z) ^ 2 - t ^ 2)| ≤ 6 * t * ((x - z) ^ 2 + t ^ 2) := hnum
          _ = (6 / t) * t ^ 2 * ((x - z) ^ 2 + t ^ 2) := by field_simp [ht_pos.ne']
          _ ≤ (6 / a) * ((x - z) ^ 2 + t ^ 2) * ((x - z) ^ 2 + t ^ 2) := by
              have h6a : 6 / t ≤ 6 / a := div_le_div_of_nonneg_left (by norm_num) ha ht_ge
              gcongr
          _ = (6 / a) * ((x - z) ^ 2 + t ^ 2)⁻¹ * ((x - z) ^ 2 + t ^ 2) ^ 3 := by
              field_simp [hden_pos.ne']
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos hden_pos 3)]
      calc |-2 * t * (3 * (x - z) ^ 2 - t ^ 2)| / ((x - z) ^ 2 + t ^ 2) ^ 3 * |v z|
          ≤ (6 / a) * ((x - z) ^ 2 + t ^ 2)⁻¹ * |v z| :=
            mul_le_mul_of_nonneg_right hk_bd (abs_nonneg _)
        _ ≤ (6 / a) * (Cy / (1 + z ^ 2)) * |v z| := by
            gcongr; exact inv_sub_sq_add_sq_le_weighted (by simp) ht_ge ha
        _ = (6 / a * Cy) * (|v z| / (1 + z ^ 2)) := by ring)
    ((integrable_weighted_of_memWeightedLs_half hv).const_mul (6 / a * Cy))
    (Eventually.of_forall fun z t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at ht
      have ht_ge : a ≤ t := by have := (abs_sub_le_iff.mp ht.le).2; dsimp only [a] at *; linarith
      have hden1 : (x - z) ^ 2 + t ^ 2 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (ha.trans_le ht_ge))).ne'
      have hd1 : HasDerivAt (fun s : ℝ ↦ (x - z) ^ 2 - s ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub ((x - z) ^ 2)
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((x - z) ^ 2 + s ^ 2) ^ 2)
          (2 * ((x - z) ^ 2 + t ^ 2) * (2 * t)) t :=
        (((hasDerivAt_pow 2 t).const_add ((x - z) ^ 2)).pow 2).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
      exact ((hd1.div hd2 (pow_ne_zero 2 hden1)).mul_const (v z)).congr_deriv
        (by field_simp [hden1]; ring))
  have hd2x : HasDerivAt (fun t : ℝ ↦ partialX (fun p : ℝ × ℝ ↦ poissonHalfPlane v p.1 p.2) t y)
      (Real.pi⁻¹ * ∫ z : ℝ, (2 * y * (3 * (x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 3) * v z)
      x := by
    rw [show (fun t : ℝ ↦ partialX (fun p : ℝ × ℝ ↦ poissonHalfPlane v p.1 p.2) t y) = _ from
      funext fun t ↦ (hd1x t).deriv]
    exact hd2x_int.2.const_mul Real.pi⁻¹
  have hd2y : HasDerivAt (fun t : ℝ ↦ partialY (fun p : ℝ × ℝ ↦ poissonHalfPlane v p.1 p.2) x t)
      (Real.pi⁻¹ * ∫ z : ℝ, (-2 * y * (3 * (x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 3) * v z)
      y := by
    refine (hd2y_int.2.const_mul Real.pi⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with t ht; exact (hd1y t ht).deriv
  refine ⟨(hd1x x).differentiableAt, hd2x.differentiableAt, (hd1y y hy).differentiableAt,
    hd2y.differentiableAt, ?_⟩
  have hxx_eq : partialX (fun p : ℝ × ℝ ↦ partialX (fun q : ℝ × ℝ ↦ poissonHalfPlane v q.1 q.2)
      p.1 p.2) x y =
      Real.pi⁻¹ * ∫ z : ℝ, (2 * y * (3 * (x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 3) * v z :=
    hd2x.deriv
  have hyy_eq : partialY (fun p : ℝ × ℝ ↦ partialY (fun q : ℝ × ℝ ↦ poissonHalfPlane v q.1 q.2)
      p.1 p.2) x y =
      Real.pi⁻¹ * ∫ z : ℝ, (-2 * y * (3 * (x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 3) * v z :=
    hd2y.deriv
  rw [hxx_eq, hyy_eq, ← mul_add, ← integral_add hd2x_int.1 hd2y_int.1]
  have hzero : (fun z : ℝ ↦
      (2 * y * (3 * (x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 3) * v z +
        (-2 * y * (3 * (x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 3) * v z) = fun _ ↦ 0 := by
    ext z; ring
  rw [hzero, integral_zero, mul_zero]

private lemma integrable_inv_sq_compl_closedBall {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (closedBall (0 : ℝ) r)ᶜ volume := by
  have htail : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Ioi r) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hr.trans hu).le,
      Real.rpow_natCast]
  have hpre : Neg.neg ⁻¹' Ioi r = Iio (-r) := by
    ext u; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  have hneg_int : IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Iio (-r)) volume := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi r) (f := fun u : ℝ ↦ (u ^ 2)⁻¹)
    rw [hpre] at hmp
    exact (hmp.mpr htail).congr_fun (fun u _ ↦ by simp) measurableSet_Iio
  have heq : (closedBall (0 : ℝ) r)ᶜ = Iio (-r) ∪ Ioi r := by
    ext u
    simp only [mem_compl_iff, mem_closedBall_zero_iff, Real.norm_eq_abs, not_le, mem_union,
      mem_Iio, mem_Ioi]
    rw [lt_abs, lt_neg, or_comm]
  exact heq ▸ hneg_int.union htail

/-- **Boundary limit of the Poisson half-plane extension:** if `v : ℝ → ℝ` is bounded, a.e.
strongly measurable, and continuous at `x₀`, then `poissonHalfPlane v x y → v x₀` as
`(x, y) → (x₀, 0)` with `y > 0`. -/
theorem tendsto_poissonHalfPlane_boundary {M : ℝ} {v : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bdd : ∀ z : ℝ, |v z| ≤ M)
    {x₀ : ℝ} (hv_cont : ContinuousAt v x₀) :
    Tendsto (fun p : ℝ × ℝ ↦ poissonHalfPlane v p.1 p.2) (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 (v x₀)) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (v x₀)).trans (hv_bdd x₀)
  have hv_Ls := TauCeti.RealFracSobolev.MemWeightedLs.of_bounded (s := 1 / 2) (E := ℝ)
    (by norm_num) hv_meas (.of_forall hv_bdd)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hv_cont (ε / 2) (by positivity)
  have htail := integrable_inv_sq_compl_closedBall (r := δ / 2) (by positivity)
  let C : ℝ := 2 * M * Real.pi⁻¹ * ∫ u in (closedBall (0 : ℝ) (δ / 2))ᶜ, (u ^ 2)⁻¹
  have hy_small : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ C * y < ε / 2 := by
    have hC_nn : 0 ≤ C := mul_nonneg (by positivity)
      (setIntegral_nonneg isClosed_closedBall.isOpen_compl.measurableSet fun _ _ ↦ by positivity)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
      (show (0 : ℝ) < (ε / 2) / (C + 1) by positivity))] with y (hy0 : 0 < y) hy1
    refine ⟨hy0, lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hy0.le) ?_⟩
    exact (mul_lt_mul_of_pos_left (mem_Iio.mp hy1) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos hC_nn zero_lt_one).ne')
  filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds x₀ (half_pos hδ_pos)) hy_small]
    with p ⟨hx, hy0, hyC⟩
  change dist (poissonHalfPlane v p.1 p.2) (v x₀) < ε
  rw [Real.dist_eq]
  have hint_v := integrable_poissonKernel_mul_weighted_1D hv_Ls p.1 hy0
  have hint_c := integrable_poissonKernel_mul_weighted_1D
    (TauCeti.RealFracSobolev.memWeightedLs_const (by norm_num) (v x₀)) p.1 hy0
  have hdiff_eq : poissonHalfPlane v p.1 p.2 - v x₀ =
      Real.pi⁻¹ * ∫ u : ℝ, (p.2 / (u ^ 2 + p.2 ^ 2)) * (v (p.1 + u) - v x₀) := by
    conv_lhs => rhs; rw [← poissonHalfPlane_const (v x₀) p.1 hy0]
    rw [poissonHalfPlane_def, poissonHalfPlane_def, ← mul_sub, ← integral_sub hint_v hint_c]
    congr 1
    rw [← integral_add_left_eq_self
      (fun z : ℝ ↦ (p.2 / ((p.1 - z) ^ 2 + p.2 ^ 2)) * v z -
        (p.2 / ((p.1 - z) ^ 2 + p.2 ^ 2)) * v x₀) p.1]
    exact integral_congr_ae (.of_forall fun u ↦ by
      dsimp only [Pi.sub_apply]; rw [show p.1 - (p.1 + u) = -u by ring, neg_sq]; ring)
  have hint_u : Integrable
      (fun u : ℝ ↦ (p.2 / (u ^ 2 + p.2 ^ 2)) * (v (p.1 + u) - v x₀)) volume := by
    refine ((hint_v.sub hint_c).comp_add_left p.1).congr (.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply, Pi.sub_apply]
    rw [show p.1 - (p.1 + u) = -u by ring, neg_sq]; ring
  let A : Set ℝ := closedBall (0 : ℝ) (δ / 2)
  have hA_meas : MeasurableSet A := isClosed_closedBall.measurableSet
  have hk_int := integrable_poissonKernel_1D hy0
  have hk_mass : Real.pi⁻¹ * ∫ u : ℝ, p.2 / (u ^ 2 + p.2 ^ 2) = 1 := by
    have := poissonHalfPlane_const 1 0 hy0; simpa [poissonHalfPlane_def] using this
  have hin_bd :
      |Real.pi⁻¹ * ∫ u in A, (p.2 / (u ^ 2 + p.2 ^ 2)) * (v (p.1 + u) - v x₀)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    have hnorm : ‖∫ u in A, (p.2 / (u ^ 2 + p.2 ^ 2)) * (v (p.1 + u) - v x₀)‖ ≤
        ∫ u in A, (p.2 / (u ^ 2 + p.2 ^ 2)) * (ε / 2) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hint_u.integrableOn.norm (hk_int.mul_const (ε / 2)).integrableOn
        hA_meas fun u hu ↦ ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hu
      have hx' : |p.1 - x₀| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      have hdist : dist (p.1 + u) x₀ < δ := by
        rw [Real.dist_eq]
        calc |p.1 + u - x₀| = |(p.1 - x₀) + u| := by ring_nf
          _ ≤ |p.1 - x₀| + |u| := abs_add_le _ _
          _ < δ := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hδ (by simpa [Real.dist_eq] using hdist)).le (by positivity)
    rw [Real.norm_eq_abs] at hnorm
    have hfull := setIntegral_le_integral (s := A) (hk_int.mul_const (ε / 2))
      (.of_forall fun _ ↦ mul_nonneg (by positivity) (by positivity))
    calc Real.pi⁻¹ * |∫ u in A, (p.2 / (u ^ 2 + p.2 ^ 2)) * (v (p.1 + u) - v x₀)|
        ≤ Real.pi⁻¹ * ∫ u : ℝ, (p.2 / (u ^ 2 + p.2 ^ 2)) * (ε / 2) :=
          mul_le_mul_of_nonneg_left (hnorm.trans hfull) (by positivity)
      _ = (Real.pi⁻¹ * ∫ u : ℝ, p.2 / (u ^ 2 + p.2 ^ 2)) * (ε / 2) := by
          rw [integral_mul_const]; ring
      _ = ε / 2 := by rw [hk_mass, one_mul]
  have hout_bd : |Real.pi⁻¹ * ∫ u in Aᶜ, (p.2 / (u ^ 2 + p.2 ^ 2)) * (v (p.1 + u) - v x₀)| ≤
      C * p.2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    have hnorm : ‖∫ u in Aᶜ, (p.2 / (u ^ 2 + p.2 ^ 2)) * (v (p.1 + u) - v x₀)‖ ≤
        (2 * M * p.2) * ∫ u in Aᶜ, (u ^ 2)⁻¹ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_u.integrableOn.norm (htail.const_mul (2 * M * p.2))
        hA_meas.compl fun u hu ↦ ?_
      have hu_gt : δ / 2 < |u| := by simpa [A, mem_closedBall_zero_iff, Real.norm_eq_abs] using hu
      have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hu_gt; linarith
      have hk_le : p.2 / (u ^ 2 + p.2 ^ 2) ≤ p.2 * (u ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (sq_abs u ▸ sq_pos_of_pos (abs_pos.mpr hu_ne)) (by linarith [sq_nonneg p.2]))
          hy0.le
      have hdv : |v (p.1 + u) - v x₀| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hv_bdd (p.1 + u), hv_bdd x₀])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul hk_le hdv (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [Real.norm_eq_abs] at hnorm
    calc Real.pi⁻¹ * |∫ u in Aᶜ, (p.2 / (u ^ 2 + p.2 ^ 2)) * (v (p.1 + u) - v x₀)|
        ≤ Real.pi⁻¹ * ((2 * M * p.2) * ∫ u in Aᶜ, (u ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = C * p.2 := by dsimp only [C]; ring
  rw [hdiff_eq, ← integral_add_compl hA_meas hint_u, mul_add]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Vertical boundary limit `poissonHalfPlane v x₀ y → v x₀` as `y → 0⁺`. -/
theorem tendsto_poissonHalfPlane_vertical {M : ℝ} {v : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bdd : ∀ z : ℝ, |v z| ≤ M)
    {x₀ : ℝ} (hv_cont : ContinuousAt v x₀) :
    Tendsto (fun y : ℝ ↦ poissonHalfPlane v x₀ y) (𝓝[>] 0) (𝓝 (v x₀)) :=
  (tendsto_poissonHalfPlane_boundary hv_meas hv_bdd hv_cont).comp
    (tendsto_const_nhds.prodMk tendsto_id)

private lemma exists_second_diff_bound_1D {v : ℝ → ℝ} {x : ℝ} (hv : ContDiffAt ℝ 2 v x) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| ≤ δ → |2 * v x - v (x + h) - v (x - h)| ≤ C * h ^ 2 := by
  obtain ⟨f', ⟨u₁, hu₁, hf'⟩, hu_f'⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hv
  obtain ⟨f'', u₂, hu₂, hf''_cont, hf''⟩ := contDiffAt_one_iff.mp hu_f'
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu₁ hu₂)
  set δ : ℝ := r / 2
  have hδ_pos : 0 < δ := by positivity
  have hcb_sub : closedBall x δ ⊆ u₁ ∩ u₂ :=
    (closedBall_subset_ball (by dsimp only [δ]; linarith)).trans hr_sub
  obtain ⟨K, hK⟩ := (isCompact_closedBall x δ).exists_bound_of_continuousOn
    (hf''_cont.mono (hcb_sub.trans inter_subset_right))
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hK x (mem_closedBall_self hδ_pos.le))
  refine ⟨2 * K, δ, hδ_pos, fun h hh ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ v (x + t * h) + v (x - t * h) - 2 * v x
  let g' : ℝ → ℝ := fun t ↦ (f' (x + t * h) - f' (x - t * h)) h
  have hmem_add : ∀ t ∈ Icc (0 : ℝ) 1, x + t * h ∈ closedBall x δ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg h) ht.2).trans hh
  have hmem_sub : ∀ t ∈ Icc (0 : ℝ) 1, x - t * h ∈ closedBall x δ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg h) ht.2).trans hh
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hl1 : HasDerivAt (fun s : ℝ ↦ x + s * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add x
    have hl2 : HasDerivAt (fun s : ℝ ↦ x - s * h) (-h) t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_sub x
    have hv1 := (hf' _ (hcb_sub (hmem_add t ht)).1).comp_hasDerivAt t hl1
    have hv2 := ((hf' _ (hcb_sub (hmem_sub t ht)).1).comp_hasDerivAt t hl2).congr_deriv
      (map_neg (f' (x - t * h)) h)
    exact ((hv1.add hv2).sub_const (2 * v x)).congr_deriv (by simp [g', sub_eq_add_neg])
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * K * h ^ 2 := fun t ht ↦ by
    have hmv := (convex_closedBall x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hf'' y (hcb_sub hy).2).hasFDerivWithinAt)
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using hK y hy)
      (hmem_sub t ht) (hmem_add t ht)
    have hdist : ‖(x + t * h) - (x - t * h)‖ ≤ 2 * |h| := by
      rw [show (x + t * h) - (x - t * h) = 2 * t * h by ring, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos zero_lt_two, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg h]
    calc ‖g' t‖ ≤ ‖f' (x + t * h) - f' (x - t * h)‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
      _ ≤ (K * ‖(x + t * h) - (x - t * h)‖) * |h| := by
          rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hmv (abs_nonneg h)
      _ ≤ (K * (2 * |h|)) * |h| := by gcongr
      _ = 2 * K * h ^ 2 := by rw [mul_assoc, mul_assoc, abs_mul_abs_self h]; ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = v (x + h) + v (x - h) - 2 * v x := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs] at hmvt
  calc |2 * v x - v (x + h) - v (x - h)| = |v (x + h) + v (x - h) - 2 * v x| := by
        rw [show 2 * v x - v (x + h) - v (x - h) = -(v (x + h) + v (x - h) - 2 * v x) by ring,
          abs_neg]
    _ ≤ 2 * K * h ^ 2 := by simpa using hmvt

private lemma integral_even_kernel_sub_symm {K : ℝ → ℝ} (hK_even : ∀ h : ℝ, K (-h) = K h)
    (hK_int : Integrable K volume) {M : ℝ} {v : ℝ → ℝ} (hv_meas : AEStronglyMeasurable v volume)
    (hv_bdd : ∀ z : ℝ, |v z| ≤ M) (x : ℝ) :
    (∫ z : ℝ, K (x - z) * (v x - v z)) =
      (1 / 2 : ℝ) * ∫ h : ℝ, K h * (2 * v x - v (x + h) - v (x - h)) := by
  have hint_pos : Integrable (fun h : ℝ ↦ K h * (v x - v (x + h))) volume := by
    refine (hK_int.norm.const_mul (2 * M)).mono'
      (hK_int.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub
        (hv_meas.comp_measurePreserving (measurePreserving_add_left volume x))))
      (.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hbd : |v x - v (x + h)| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hv_bdd x, hv_bdd (x + h)])
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_eq (by rw [Real.norm_eq_abs]; ring)
  have hint_neg : Integrable (fun h : ℝ ↦ K h * (v x - v (x - h))) volume := by
    refine hint_pos.comp_neg.congr (.of_forall fun h ↦ ?_)
    dsimp only [Function.comp_apply]; rw [hK_even h, ← sub_eq_add_neg]
  have h1 : (∫ z : ℝ, K (x - z) * (v x - v z)) = ∫ h : ℝ, K h * (v x - v (x + h)) := by
    rw [← integral_add_left_eq_self (fun z : ℝ ↦ K (x - z) * (v x - v z)) x]
    exact integral_congr_ae (.of_forall fun h ↦ by
      dsimp only; rw [show x - (x + h) = -h by ring, hK_even])
  have h2 : (∫ h : ℝ, K h * (v x - v (x + h))) = ∫ h : ℝ, K h * (v x - v (x - h)) := by
    rw [← integral_neg_eq_self (fun h : ℝ ↦ K h * (v x - v (x + h)))]
    exact integral_congr_ae (.of_forall fun h ↦ by dsimp only; rw [hK_even, ← sub_eq_add_neg])
  have hsum : 2 * (∫ z : ℝ, K (x - z) * (v x - v z)) =
      ∫ h : ℝ, K h * (2 * v x - v (x + h) - v (x - h)) := by
    calc 2 * (∫ z : ℝ, K (x - z) * (v x - v z))
        = (∫ h : ℝ, K h * (v x - v (x + h))) + ∫ h : ℝ, K h * (v x - v (x - h)) := by
          rw [h1, ← h2]; ring
      _ = ∫ h : ℝ, (K h * (v x - v (x + h)) + K h * (v x - v (x - h))) :=
          (integral_add hint_pos hint_neg).symm
      _ = ∫ h : ℝ, K h * (2 * v x - v (x + h) - v (x - h)) :=
          integral_congr_ae (.of_forall fun h ↦ by dsimp only; ring)
  linarith

private lemma integrable_halfLaplacian_secondDiff {M : ℝ} {v : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bdd : ∀ z : ℝ, |v z| ≤ M)
    {x : ℝ} (hv_diff : ContDiffAt ℝ 2 v x) :
    Integrable (fun h : ℝ ↦ (2 * v x - v (x + h) - v (x - h)) / h ^ 2) volume := by
  refine (FractionalEvolution.integrable_fracLaplacian1D_integrand (α := 1 / 2)
    (by norm_num) (by norm_num) hv_meas hv_bdd (exists_second_diff_bound_1D hv_diff)).congr
    (.of_forall fun h ↦ ?_)
  dsimp only; rw [show (1 : ℝ) + 2 * (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two, sq_abs]

private lemma fracLaplacian1D_half_eq_pi_inv_mul (v : ℝ → ℝ) (x : ℝ) :
    FractionalEvolution.fracLaplacian1D (1 / 2) v x =
      (Real.pi⁻¹ / 2) * ∫ h : ℝ, (2 * v x - v (x + h) - v (x - h)) / h ^ 2 := by
  rw [FractionalEvolution.fracLaplacian1D_def, FractionalEvolution.fracLaplacianConst1D_half]
  congr 1; exact integral_congr_ae (.of_forall fun h ↦ by
    dsimp only; rw [show (1 : ℝ) + 2 * (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two, sq_abs])

private lemma integrable_poisson_derivY_kernel {y : ℝ} (hy : 0 < y) :
    Integrable (fun h : ℝ ↦ (h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2) volume := by
  refine (integrable_inv_add_sq hy).mono'
    (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
    (.of_forall fun h ↦ ?_)
  have hden_pos : 0 < h ^ 2 + y ^ 2 := by positivity
  have hnum : |h ^ 2 - y ^ 2| ≤ h ^ 2 + y ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg h, sq_nonneg y]
  rw [Real.norm_eq_abs, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos hden_pos)]
  calc |h ^ 2 - y ^ 2| ≤ h ^ 2 + y ^ 2 := hnum
    _ = (h ^ 2 + y ^ 2)⁻¹ * (h ^ 2 + y ^ 2) ^ 2 := by field_simp [hden_pos.ne']

private lemma integral_poisson_derivY_kernel_eq_zero {y : ℝ} (hy : 0 < y) :
    ∫ h : ℝ, (h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2 = 0 := by
  have hderiv : ∀ h : ℝ,
      HasDerivAt (fun t : ℝ ↦ -t / (t ^ 2 + y ^ 2)) ((h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2) h :=
    fun h ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * h) h := by
        simpa using (hasDerivAt_pow 2 h).add_const (y ^ 2)
      exact ((hasDerivAt_id h).neg.div hd (by positivity)).congr_deriv
        (by simp [Pi.neg_apply]; ring)
  have htop : Tendsto (fun t : ℝ ↦ -t / (t ^ 2 + y ^ 2)) atTop (𝓝 0) := by
    have hrat : Tendsto (fun t : ℝ ↦ -t⁻¹ / (1 + (y * t⁻¹) ^ 2)) atTop (𝓝 0) := by
      convert (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg.div
        (((tendsto_inv_atTop_zero.const_mul y).pow 2).const_add 1) (by norm_num) using 1
      norm_num
    refine hrat.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp [ht.ne']
  have hbot : Tendsto (fun t : ℝ ↦ -t / (t ^ 2 + y ^ 2)) atBot (𝓝 0) := by
    refine (by simpa using (htop.comp tendsto_neg_atBot_atTop).neg :
      Tendsto (fun t : ℝ ↦ -((-(-t)) / ((-t) ^ 2 + y ^ 2))) atBot (𝓝 0)).congr fun t ↦ by ring
  simpa using integral_of_hasDerivAt_of_tendsto
    hderiv (integrable_poisson_derivY_kernel hy) hbot htop

/-- **Difference-quotient Dirichlet-to-Neumann convergence:** for bounded measurable `v` that is
`C²` at `x`, `(v x - poissonHalfPlane v x y) / y → FractionalEvolution.fracLaplacian1D (1 / 2) v x`
as `y → 0⁺`. -/
theorem tendsto_sub_poissonHalfPlane_div_eq_fracLaplacian1D {M : ℝ} {v : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bdd : ∀ z : ℝ, |v z| ≤ M)
    {x : ℝ} (hv_diff : ContDiffAt ℝ 2 v x) :
    Tendsto (fun y : ℝ ↦ (v x - poissonHalfPlane v x y) / y) (𝓝[>] 0)
      (𝓝 (FractionalEvolution.fracLaplacian1D (1 / 2) v x)) := by
  have hv_Ls := TauCeti.RealFracSobolev.MemWeightedLs.of_bounded (s := 1 / 2) (E := ℝ)
    (by norm_num) hv_meas (.of_forall hv_bdd)
  have hker_int := integrable_halfLaplacian_secondDiff hv_meas hv_bdd hv_diff
  have hrep : ∀ y : ℝ, 0 < y → (v x - poissonHalfPlane v x y) / y =
      (Real.pi⁻¹ / 2) * ∫ h : ℝ, (2 * v x - v (x + h) - v (x - h)) / (h ^ 2 + y ^ 2) :=
    fun y hy ↦ by
      have hint_v := integrable_poissonKernel_mul_weighted_1D hv_Ls x hy
      have hint_c := integrable_poissonKernel_mul_weighted_1D
        (TauCeti.RealFracSobolev.memWeightedLs_const (by norm_num) (v x)) x hy
      have hdiff : v x - poissonHalfPlane v x y =
          Real.pi⁻¹ * ∫ z : ℝ, (y / ((x - z) ^ 2 + y ^ 2)) * (v x - v z) := by
        conv_lhs => lhs; rw [← poissonHalfPlane_const (v x) x hy]
        rw [poissonHalfPlane_def, poissonHalfPlane_def, ← mul_sub, ← integral_sub hint_c hint_v]
        congr 1; exact integral_congr_ae (.of_forall fun z ↦ by ring)
      have hdiv : (v x - poissonHalfPlane v x y) / y =
          Real.pi⁻¹ * ∫ z : ℝ, ((x - z) ^ 2 + y ^ 2)⁻¹ * (v x - v z) := by
        rw [hdiff, mul_div_assoc, ← integral_div]
        congr 1; exact integral_congr_ae (.of_forall fun z ↦ by
          dsimp only; field_simp [hy.ne'])
      rw [hdiv, integral_even_kernel_sub_symm (K := fun h : ℝ ↦ (h ^ 2 + y ^ 2)⁻¹)
        (fun h ↦ by simp) (integrable_inv_add_sq hy) hv_meas hv_bdd x]
      have heq : (∫ h : ℝ, (h ^ 2 + y ^ 2)⁻¹ * (2 * v x - v (x + h) - v (x - h))) =
          ∫ h : ℝ, (2 * v x - v (x + h) - v (x - h)) / (h ^ 2 + y ^ 2) :=
        integral_congr_ae (.of_forall fun h ↦ by dsimp only; rw [div_eq_mul_inv, mul_comm])
      rw [heq]; ring
  have hmeas : ∀ᶠ y : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (fun h : ℝ ↦ (2 * v x - v (x + h) - v (x - h)) / (h ^ 2 + y ^ 2)) volume := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hc : Continuous (fun h : ℝ ↦ (h ^ 2 + y ^ 2)⁻¹) :=
      (by fun_prop : Continuous fun h : ℝ ↦ h ^ 2 + y ^ 2).inv₀ fun h ↦ by positivity
    have hdiff_m : AEStronglyMeasurable
        (fun h : ℝ ↦ 2 * v x - v (x + h) - v (x - h)) volume :=
      ((aestronglyMeasurable_const (b := 2 * v x)).sub
        (hv_meas.comp_measurePreserving (measurePreserving_add_left volume x))).sub
        (hv_meas.comp_measurePreserving (volume.measurePreserving_sub_left x))
    exact (hdiff_m.mul hc.aestronglyMeasurable).congr
      (.of_forall fun h ↦ by dsimp only [Pi.mul_apply]; rw [div_eq_mul_inv])
  have htend_int : Tendsto
      (fun y : ℝ ↦ ∫ h : ℝ, (2 * v x - v (x + h) - v (x - h)) / (h ^ 2 + y ^ 2))
      (𝓝[>] 0) (𝓝 (∫ h : ℝ, (2 * v x - v (x + h) - v (x - h)) / h ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun h : ℝ ↦ |(2 * v x - v (x + h) - v (x - h)) / h ^ 2|) hmeas ?_ hker_int.abs ?_
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ h : ℝ ∂volume, h ≠ 0)] with h hh
      rw [Real.norm_eq_abs, abs_div, abs_div,
        abs_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)), abs_sq]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_abs h ▸ sq_pos_of_pos (abs_pos.mpr hh))
        (by linarith [sq_nonneg y])
    · filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ h : ℝ ∂volume, h ≠ 0)] with h hh
      have hc : ContinuousAt (fun y : ℝ ↦ (h ^ 2 + y ^ 2)⁻¹) 0 :=
        ((continuous_const.add (continuous_pow 2)).continuousAt).inv₀ (by simp [hh])
      have hmul := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul
        (2 * v x - v (x + h) - v (x - h))
      simpa [div_eq_mul_inv] using hmul
  rw [fracLaplacian1D_half_eq_pi_inv_mul]
  refine (htend_int.const_mul (Real.pi⁻¹ / 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy; exact (hrep y hy).symm

/-- **Dirichlet-to-Neumann convergence:** for bounded measurable `v` that is `C²` at `x`,
`-∂_y (poissonHalfPlane v)(x, y) → FractionalEvolution.fracLaplacian1D (1 / 2) v x` as `y → 0⁺`. -/
theorem tendsto_neg_partialY_poissonHalfPlane_eq_fracLaplacian1D {M : ℝ} {v : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bdd : ∀ z : ℝ, |v z| ≤ M)
    {x : ℝ} (hv_diff : ContDiffAt ℝ 2 v x) :
    Tendsto (fun y : ℝ ↦ -partialY (fun p : ℝ × ℝ ↦ poissonHalfPlane v p.1 p.2) x y) (𝓝[>] 0)
      (𝓝 (FractionalEvolution.fracLaplacian1D (1 / 2) v x)) := by
  have hv_Ls := TauCeti.RealFracSobolev.MemWeightedLs.of_bounded (s := 1 / 2) (E := ℝ)
    (by norm_num) hv_meas (.of_forall hv_bdd)
  have hker_int := integrable_halfLaplacian_secondDiff hv_meas hv_bdd hv_diff
  have hrep : ∀ y : ℝ, 0 < y →
      -partialY (fun p : ℝ × ℝ ↦ poissonHalfPlane v p.1 p.2) x y =
        (Real.pi⁻¹ / 2) * ∫ h : ℝ, ((h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2) *
          (2 * v x - v (x + h) - v (x - h)) := fun y hy ↦ by
    rw [partialY_poissonHalfPlane_eq hv_Ls x hy]
    have hk_int := integrable_poisson_derivY_kernel hy
    have hint_c : Integrable (fun z : ℝ ↦
        (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * v x) volume :=
      (hk_int.comp_sub_left x).mul_const (v x)
    have hzero_c : (∫ z : ℝ, (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * v x) = 0 := by
      rw [integral_mul_const, integral_sub_left_eq_self
        (fun h : ℝ ↦ (h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2) volume x,
        integral_poisson_derivY_kernel_eq_zero hy, zero_mul]
    have hint_v : Integrable (fun z : ℝ ↦
        (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * v z) volume := by
      refine ((hk_int.comp_sub_left x).norm.const_mul M).mono'
        ((continuous_poisson_derivY_kernel x hy).aestronglyMeasurable.mul hv_meas)
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hv_bdd z) (abs_nonneg _)).trans_eq
        (by rw [Real.norm_eq_abs]; ring)
    have hneg_eq :
        -(Real.pi⁻¹ * ∫ z : ℝ, (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * v z) =
        Real.pi⁻¹ * ∫ z : ℝ, (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * (v x - v z) := by
      rw [← mul_neg]; congr 1
      calc -(∫ z : ℝ, (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * v z)
          = (∫ z : ℝ, (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * v x) -
              ∫ z : ℝ, (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * v z := by
            rw [hzero_c, zero_sub]
        _ = ∫ z : ℝ, (((x - z) ^ 2 - y ^ 2) / ((x - z) ^ 2 + y ^ 2) ^ 2) * (v x - v z) := by
            rw [← integral_sub hint_c hint_v]; exact integral_congr_ae (.of_forall fun z ↦ by ring)
    rw [hneg_eq, integral_even_kernel_sub_symm
      (K := fun h : ℝ ↦ (h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2)
      (fun h ↦ by simp) hk_int hv_meas hv_bdd x]
    ring
  have hmeas : ∀ᶠ y : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (fun h : ℝ ↦ ((h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2) *
        (2 * v x - v (x + h) - v (x - h))) volume := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hc : Continuous (fun h : ℝ ↦ (h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
    exact hc.aestronglyMeasurable.mul ((aestronglyMeasurable_const.sub
      (hv_meas.comp_measurePreserving (measurePreserving_add_left volume x))).sub
      (hv_meas.comp_measurePreserving (volume.measurePreserving_sub_left x)))
  have htend_int : Tendsto
      (fun y : ℝ ↦ ∫ h : ℝ, ((h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2) *
        (2 * v x - v (x + h) - v (x - h)))
      (𝓝[>] 0) (𝓝 (∫ h : ℝ, (2 * v x - v (x + h) - v (x - h)) / h ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun h : ℝ ↦ |(2 * v x - v (x + h) - v (x - h)) / h ^ 2|) hmeas ?_ hker_int.abs ?_
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ h : ℝ ∂volume, h ≠ 0)] with h hh
      have hden_pos : 0 < h ^ 2 + y ^ 2 := by positivity
      have hk_bd : |h ^ 2 - y ^ 2| / (h ^ 2 + y ^ 2) ^ 2 ≤ (h ^ 2)⁻¹ := by
        have hnum : |h ^ 2 - y ^ 2| ≤ h ^ 2 + y ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg h, sq_nonneg y]
        calc |h ^ 2 - y ^ 2| / (h ^ 2 + y ^ 2) ^ 2
            ≤ (h ^ 2 + y ^ 2) / (h ^ 2 + y ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = (h ^ 2 + y ^ 2)⁻¹ := by field_simp [hden_pos.ne']
          _ ≤ (h ^ 2)⁻¹ := inv_anti₀ (sq_abs h ▸ sq_pos_of_pos (abs_pos.mpr hh))
              (by linarith [sq_nonneg y])
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_sq, abs_div, abs_sq, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left hk_bd (abs_nonneg _)
    · filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ h : ℝ ∂volume, h ≠ 0)] with h hh
      have hc : ContinuousAt (fun y : ℝ ↦ (h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hh])
      have hlim : Tendsto (fun y : ℝ ↦ (h ^ 2 - y ^ 2) / (h ^ 2 + y ^ 2) ^ 2)
          (𝓝[>] 0) (𝓝 ((h ^ 2)⁻¹)) := by
        rw [show ((h ^ 2)⁻¹ : ℝ) = (h ^ 2 - 0 ^ 2) / (h ^ 2 + 0 ^ 2) ^ 2 by
          field_simp [hh]; ring]
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa [div_eq_mul_inv, mul_comm] using hlim.mul_const (2 * v x - v (x + h) - v (x - h))
  rw [fracLaplacian1D_half_eq_pi_inv_mul]
  refine (htend_int.const_mul (Real.pi⁻¹ / 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy; exact (hrep y hy).symm

/-- **Repaired 1D equation (`\eqref{equivalent_boiled_down_prob}`):** if `v` is bounded, a.e.
strongly measurable, `C²` at `x`, and its Poisson half-plane extension satisfies the true Neumann
boundary limit `∂_y P[v](x, y) → W'(v x)` as `y → 0⁺`, then
`FractionalEvolution.fracLaplacian1D (1 / 2) v x + deriv W (v x) = 0`. -/
theorem fracLaplacian1D_add_deriv_potential_eq_zero_of_neumann {M : ℝ} {v W : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bdd : ∀ z : ℝ, |v z| ≤ M)
    {x : ℝ} (hv_diff : ContDiffAt ℝ 2 v x)
    (hneumann : Tendsto (fun y : ℝ ↦ partialY (fun p : ℝ × ℝ ↦ poissonHalfPlane v p.1 p.2) x y)
      (𝓝[>] 0) (𝓝 (deriv W (v x)))) :
    FractionalEvolution.fracLaplacian1D (1 / 2) v x + deriv W (v x) = 0 := by
  have heq := tendsto_nhds_unique
    (tendsto_neg_partialY_poissonHalfPlane_eq_fracLaplacian1D hv_meas hv_bdd hv_diff) hneumann.neg
  linarith

end PoissonHalfPlane

/-! ### Concrete Peierls–Nabarro kink witness and sign-errata refutations -/

section PeierlsNabarro

/-- Double-well cosine Peierls–Nabarro potential `W(u) = (1 / 2) cos²(u)`, attaining minima at
`±π / 2`. -/
def peierlsNabarroPotential (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.cos u ^ 2

/-- Definitional formula for `peierlsNabarroPotential`. -/
theorem peierlsNabarroPotential_def (u : ℝ) :
    peierlsNabarroPotential u = (1 / 2 : ℝ) * Real.cos u ^ 2 := rfl

/-- Nonnegativity of `peierlsNabarroPotential`. -/
theorem peierlsNabarroPotential_nonneg (u : ℝ) : 0 ≤ peierlsNabarroPotential u := by
  rw [peierlsNabarroPotential_def]; positivity

/-- Smoothness of `peierlsNabarroPotential`. -/
theorem contDiff_peierlsNabarroPotential {n : WithTop ℕ∞} :
    ContDiff ℝ n peierlsNabarroPotential :=
  contDiff_const.mul (Real.contDiff_cos.pow 2)

/-- Exact derivative `W'(u) = -cos u * sin u` of `peierlsNabarroPotential`. -/
theorem deriv_peierlsNabarroPotential (u : ℝ) :
    deriv peierlsNabarroPotential u = -(Real.cos u * Real.sin u) := by
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos t ^ 2)
      ((1 / 2 : ℝ) * (2 * Real.cos u ^ 1 * (-Real.sin u))) u :=
    ((Real.hasDerivAt_cos u).pow 2).const_mul (1 / 2 : ℝ)
  rw [show peierlsNabarroPotential = fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos t ^ 2 from rfl, hsq.deriv]
  ring

/-- Exact evaluation `W'(arctan x) = -x / (1 + x²)` of `deriv peierlsNabarroPotential` along the
Peierls–Nabarro kink profile. -/
theorem deriv_peierlsNabarroPotential_arctan (x : ℝ) :
    deriv peierlsNabarroPotential (Real.arctan x) = -x / (1 + x ^ 2) := by
  rw [deriv_peierlsNabarroPotential, Real.cos_arctan, Real.sin_arctan]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [div_mul_div_comm, ← Real.sqrt_mul hpos.le, Real.sqrt_mul_self hpos.le]; ring

/-- Peierls–Nabarro 1D kink profile `v_PN(x) = arctan x`. -/
def peierlsNabarroProfile (x : ℝ) : ℝ :=
  Real.arctan x

/-- Definitional formula for `peierlsNabarroProfile`. -/
theorem peierlsNabarroProfile_def (x : ℝ) : peierlsNabarroProfile x = Real.arctan x := rfl

/-- Harmonic half-plane extension `V_PN(x, y) = arctan(x / (1 + y))` of the Peierls–Nabarro kink
profile. -/
def peierlsNabarroExtension (p : ℝ × ℝ) : ℝ :=
  Real.arctan (p.1 / (1 + p.2))

/-- Definitional formula for `peierlsNabarroExtension`. -/
theorem peierlsNabarroExtension_def (p : ℝ × ℝ) :
    peierlsNabarroExtension p = Real.arctan (p.1 / (1 + p.2)) := rfl

@[simp] theorem peierlsNabarroExtension_boundary (x : ℝ) :
    peierlsNabarroExtension (x, 0) = peierlsNabarroProfile x := by
  simp [peierlsNabarroExtension_def, peierlsNabarroProfile_def]

/-- Smoothness of `peierlsNabarroExtension` on `ℝ × (-1, ∞)`. -/
theorem contDiffOn_peierlsNabarroExtension {n : WithTop ℕ∞} :
    ContDiffOn ℝ n peierlsNabarroExtension ((univ : Set ℝ) ×ˢ Ioi (-1 : ℝ)) :=
  Real.contDiff_arctan.comp_contDiffOn
    (contDiff_fst.contDiffOn.div (contDiff_const.add contDiff_snd).contDiffOn
      fun p hp ↦ by have : -1 < p.2 := hp.2; linarith)

/-- Exact horizontal partial derivative `∂_x V_PN(x, y) = (1 + y) / (x² + (1 + y)²)` on
`ℝ × (-1, ∞)`. -/
theorem partialX_peierlsNabarroExtension {x y : ℝ} (hy : -1 < y) :
    partialX peierlsNabarroExtension x y = (1 + y) / (x ^ 2 + (1 + y) ^ 2) := by
  have hy1 : 1 + y ≠ 0 := by linarith
  have hlin : HasDerivAt (fun t : ℝ ↦ t / (1 + y)) (1 + y)⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (1 + y)⁻¹
  have hd : HasDerivAt (fun t : ℝ ↦ peierlsNabarroExtension (t, y))
      ((1 + y) / (x ^ 2 + (1 + y) ^ 2)) x :=
    ((Real.hasDerivAt_arctan _).comp x hlin).congr_deriv (by field_simp [hy1]; ring)
  exact hd.deriv

/-- Exact vertical partial derivative `∂_y V_PN(x, y) = -x / (x² + (1 + y)²)` on
`ℝ × (-1, ∞)`. -/
theorem partialY_peierlsNabarroExtension {x y : ℝ} (hy : -1 < y) :
    partialY peierlsNabarroExtension x y = -x / (x ^ 2 + (1 + y) ^ 2) := by
  have hy1 : 1 + y ≠ 0 := by linarith
  have hlin : HasDerivAt (fun t : ℝ ↦ x / (1 + t)) (-x / (1 + y) ^ 2) y := by
    convert (hasDerivAt_const y x).div
      (by simpa using (hasDerivAt_id y).const_add 1) hy1 using 1; ring
  have hd : HasDerivAt (fun t : ℝ ↦ peierlsNabarroExtension (x, t))
      (-x / (x ^ 2 + (1 + y) ^ 2)) y :=
    ((Real.hasDerivAt_arctan _).comp y hlin).congr_deriv (by field_simp [hy1]; ring)
  exact hd.deriv

/-- Harmonicity `∂_xx V_PN + ∂_yy V_PN = 0` on `ℝ × (-1, ∞)`. -/
theorem peierlsNabarroExtension_harmonic {x y : ℝ} (hy : -1 < y) :
    partialX (fun p : ℝ × ℝ ↦ partialX peierlsNabarroExtension p.1 p.2) x y +
      partialY (fun p : ℝ × ℝ ↦ partialY peierlsNabarroExtension p.1 p.2) x y = 0 := by
  have hy1_pos : 0 < 1 + y := by linarith
  have hden_pos : 0 < x ^ 2 + (1 + y) ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x)
    (sq_pos_of_pos hy1_pos)
  have hxx : partialX (fun p : ℝ × ℝ ↦ partialX peierlsNabarroExtension p.1 p.2) x y =
      -2 * x * (1 + y) / (x ^ 2 + (1 + y) ^ 2) ^ 2 := by
    rw [partialX_def, show (fun t : ℝ ↦ partialX peierlsNabarroExtension t y) =
      fun t : ℝ ↦ (1 + y) / (t ^ 2 + (1 + y) ^ 2) from
      funext fun t ↦ partialX_peierlsNabarroExtension hy]
    exact ((hasDerivAt_const x (1 + y)).div
      (by simpa using (hasDerivAt_pow 2 x).add_const ((1 + y) ^ 2)) hden_pos.ne').deriv.trans
      (by ring)
  have hy_eq : (fun t : ℝ ↦ partialY peierlsNabarroExtension x t) =ᶠ[𝓝 y]
      fun t : ℝ ↦ -x / (x ^ 2 + (1 + t) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht; exact partialY_peierlsNabarroExtension ht
  have hyy : partialY (fun p : ℝ × ℝ ↦ partialY peierlsNabarroExtension p.1 p.2) x y =
      2 * x * (1 + y) / (x ^ 2 + (1 + y) ^ 2) ^ 2 := by
    rw [partialY_def, hy_eq.deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 y := by simpa using (hasDerivAt_id y).const_add 1
    exact ((hasDerivAt_const y (-x)).div (by simpa using (h1.pow 2).const_add (x ^ 2))
      hden_pos.ne').deriv.trans (by ring)
  rw [hxx, hyy]; ring

/-- True Neumann boundary law for the Peierls–Nabarro kink:
`∂_y V_PN(x, 0) = +W'(v_PN(x))` for all `x : ℝ`. -/
theorem partialY_peierlsNabarroExtension_zero_eq_deriv_potential (x : ℝ) :
    partialY peierlsNabarroExtension x 0 =
      deriv peierlsNabarroPotential (peierlsNabarroProfile x) := by
  rw [partialY_peierlsNabarroExtension (by norm_num), peierlsNabarroProfile_def,
    deriv_peierlsNabarroPotential_arctan]
  ring_nf

/-- Criticality of `peierlsNabarroExtension` for `halfPlaneEnergyDeriv peierlsNabarroPotential`
against all `Φ ∈ C_c^∞(ℝ²)`. -/
theorem halfPlaneEnergyDeriv_peierlsNabarro_eq_zero {Φ : ℝ × ℝ → ℝ}
    (hΦ_diff : ContDiff ℝ ∞ Φ) (hΦ_supp : HasCompactSupport Φ) :
    halfPlaneEnergyDeriv peierlsNabarroPotential peierlsNabarroExtension Φ = 0 := by
  have hsub : (univ : Set ℝ) ×ˢ Ici (0 : ℝ) ⊆ (univ : Set ℝ) ×ˢ Ioi (-1 : ℝ) :=
    prod_mono Subset.rfl fun y hy ↦ lt_of_lt_of_le (by norm_num) hy
  rw [halfPlaneEnergyDeriv_eq_boundary_of_harmonic (isOpen_univ.prod isOpen_Ioi) hsub
      contDiff_peierlsNabarroPotential contDiffOn_peierlsNabarroExtension
      (fun x y hy ↦ peierlsNabarroExtension_harmonic (by linarith)) hΦ_diff hΦ_supp]
  refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [peierlsNabarroExtension_boundary, partialY_peierlsNabarroExtension_zero_eq_deriv_potential x]
  ring

private lemma tendsto_log_quad_ratio_zero {x y : ℝ} (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log (t ^ 2 + y ^ 2) -
        Real.log ((t - x) ^ 2 + 1))) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log (t ^ 2 + y ^ 2) -
        Real.log ((t - x) ^ 2 + 1))) atBot (𝓝 0) := by
  have hlog_eq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log (t ^ 2 + y ^ 2) -
      Real.log ((t - x) ^ 2 + 1))) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log ((t ^ 2 + y ^ 2) / ((t - x) ^ 2 + 1)) := by
    ext t; rw [Real.log_div (by positivity) (by positivity)]
  have hlim_top : Tendsto (fun t : ℝ ↦ (t ^ 2 + y ^ 2) / ((t - x) ^ 2 + 1)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun t : ℝ ↦ (1 + (y * t⁻¹) ^ 2) / ((1 - x * t⁻¹) ^ 2 + t⁻¹ ^ 2))
        atTop (𝓝 1) := by
      convert ((((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul y).pow 2).const_add 1).div
        ((((tendsto_inv_atTop_zero.const_mul x).const_sub 1).pow 2).add
          (tendsto_inv_atTop_zero.pow 2)) (by norm_num) using 1
      norm_num
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hden1 : (1 - x * t⁻¹) ^ 2 + t⁻¹ ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (inv_pos.mpr ht))).ne'
    field_simp [ht.ne', show (t - x) ^ 2 + 1 ≠ 0 by positivity, hden1]
  have hlim_bot : Tendsto (fun t : ℝ ↦ (t ^ 2 + y ^ 2) / ((t - x) ^ 2 + 1)) atBot (𝓝 1) := by
    have hdiv : Tendsto (fun t : ℝ ↦ (1 + (y * t⁻¹) ^ 2) / ((1 - x * t⁻¹) ^ 2 + t⁻¹ ^ 2))
        atBot (𝓝 1) := by
      convert ((((tendsto_inv_atBot_zero (𝕜 := ℝ)).const_mul y).pow 2).const_add 1).div
        ((((tendsto_inv_atBot_zero.const_mul x).const_sub 1).pow 2).add
          (tendsto_inv_atBot_zero.pow 2)) (by norm_num) using 1
      norm_num
    refine hdiv.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t (ht : t < 0)
    have ht_inv_sq : 0 < t⁻¹ ^ 2 := sq_abs t⁻¹ ▸ sq_pos_of_pos (abs_pos.mpr (inv_ne_zero ht.ne))
    have hden1 : (1 - x * t⁻¹) ^ 2 + t⁻¹ ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) ht_inv_sq).ne'
    field_simp [ht.ne, show (t - x) ^ 2 + 1 ≠ 0 by positivity, hden1]
  rw [hlog_eq]
  exact ⟨by simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim_top).const_mul _,
    by simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim_bot).const_mul _⟩

private lemma integral_rational_convolution {x y : ℝ} (hy : 0 < y) :
    ∫ u : ℝ, (y / (u ^ 2 + y ^ 2)) * (1 + (x - u) ^ 2)⁻¹ =
      Real.pi * (1 + y) / (x ^ 2 + (1 + y) ^ 2) := by
  have hint : Integrable (fun u : ℝ ↦ (y / (u ^ 2 + y ^ 2)) * (1 + (x - u) ^ 2)⁻¹) volume := by
    have hc : Continuous (fun u : ℝ ↦ (y / (u ^ 2 + y ^ 2)) * (1 + (x - u) ^ 2)⁻¹) :=
      (Continuous.div continuous_const (by fun_prop) fun _ ↦ by positivity).mul
        (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)
    refine (integrable_poissonKernel_1D hy).mono' hc.aestronglyMeasurable (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x - u)]))
  by_cases hxy : x = 0 ∧ y = 1
  · rcases hxy with ⟨rfl, rfl⟩
    have hderiv : ∀ u : ℝ,
        HasDerivAt (fun t : ℝ ↦ t / (2 * (1 + t ^ 2)) + Real.arctan t / 2)
          ((1 / (u ^ 2 + 1)) * (1 + (0 - u) ^ 2)⁻¹) u := fun u ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t ^ 2)) (4 * u) u :=
        (((hasDerivAt_pow 2 u).const_add 1).const_mul 2).congr_deriv (by ring)
      exact (((hasDerivAt_id u).div hd1 (by positivity)).add
        ((Real.hasDerivAt_arctan u).div_const 2)).congr_deriv
        (by simp only [id_eq]; field_simp; ring)
    have htop : Tendsto (fun t : ℝ ↦ t / (2 * (1 + t ^ 2)) + Real.arctan t / 2) atTop
        (𝓝 (Real.pi / 4)) := by
      have h2t : Tendsto (fun t : ℝ ↦ 2 * (t⁻¹ ^ 2 + 1)) atTop (𝓝 2) := by
        simpa using ((((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const 1).const_mul 2)
      have h1' : Tendsto (fun t : ℝ ↦ t / (2 * (1 + t ^ 2))) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun t : ℝ ↦ t⁻¹ / (2 * (t⁻¹ ^ 2 + 1))) atTop (𝓝 0) := by
          convert (tendsto_inv_atTop_zero (𝕜 := ℝ)).div h2t two_ne_zero using 1
          norm_num
        refine hdiv.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']
      simpa [show (0 : ℝ) + Real.pi / 2 / 2 = Real.pi / 4 by ring] using
        h1'.add ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).div_const 2)
    have hbot : Tendsto (fun t : ℝ ↦ t / (2 * (1 + t ^ 2)) + Real.arctan t / 2) atBot
        (𝓝 (-(Real.pi / 4))) := by
      have h2b : Tendsto (fun t : ℝ ↦ 2 * (t⁻¹ ^ 2 + 1)) atBot (𝓝 2) := by
        simpa using ((((tendsto_inv_atBot_zero (𝕜 := ℝ)).pow 2).add_const 1).const_mul 2)
      have h1' : Tendsto (fun t : ℝ ↦ t / (2 * (1 + t ^ 2))) atBot (𝓝 0) := by
        have hdiv : Tendsto (fun t : ℝ ↦ t⁻¹ / (2 * (t⁻¹ ^ 2 + 1))) atBot (𝓝 0) := by
          convert (tendsto_inv_atBot_zero (𝕜 := ℝ)).div h2b two_ne_zero using 1
          norm_num
        refine hdiv.congr' ?_
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
        field_simp [ht.ne]
      simpa [show (0 : ℝ) + -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring] using
        h1'.add ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).div_const 2)
    have hval := integral_of_hasDerivAt_of_tendsto hderiv
      (hint.congr (.of_forall fun u ↦ by ring_nf)) hbot htop
    simpa [show Real.pi / 4 - -(Real.pi / 4) = Real.pi * (1 + 1) / (0 ^ 2 + (1 + 1) ^ 2) by ring]
      using hval
  · have hΔ_pos : 0 < (x ^ 2 + (1 + y) ^ 2) * (x ^ 2 + (1 - y) ^ 2) := by
      refine mul_pos (by positivity) ?_
      by_contra hle; push Not at hle
      exact hxy ⟨by nlinarith [sq_nonneg x, sq_nonneg (1 - y)],
        by nlinarith [sq_nonneg x, sq_nonneg (1 - y)]⟩
    set Δ : ℝ := (x ^ 2 + 1 - y ^ 2) ^ 2 + 4 * x ^ 2 * y ^ 2
    have hΔ_eq : Δ = (x ^ 2 + (1 + y) ^ 2) * (x ^ 2 + (1 - y) ^ 2) := by dsimp only [Δ]; ring
    have hΔ_ne : Δ ≠ 0 := (hΔ_eq ▸ hΔ_pos).ne'
    set A : ℝ := 2 * x / Δ
    set B : ℝ := (x ^ 2 + 1 - y ^ 2) / Δ
    set D : ℝ := (x ^ 2 + y ^ 2 - 1) / Δ
    let fA : ℝ → ℝ := fun u ↦ u / (u ^ 2 + y ^ 2) - (u - x) / ((u - x) ^ 2 + 1)
    let fB : ℝ → ℝ := fun u ↦ (u ^ 2 + y ^ 2)⁻¹
    let fD : ℝ → ℝ := fun u ↦ ((u - x) ^ 2 + 1)⁻¹
    have hfB_int := integrable_inv_add_sq hy
    have hfB_val : ∫ u : ℝ, fB u = Real.pi / y := by
      have heq : fB = fun u : ℝ ↦ (y ^ 2)⁻¹ * (1 + (y⁻¹ * u) ^ 2)⁻¹ := by
        ext u; dsimp only [fB]; field_simp [hy.ne']; ring
      rw [heq, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hy)]
      field_simp [hy.ne']
    have hfD_int : Integrable fD volume :=
      (integrable_inv_one_add_sq.comp_sub_right x).congr (.of_forall fun u ↦ by
        dsimp only [Function.comp_apply, fD]; ring_nf)
    have hfD_val : ∫ u : ℝ, fD u = Real.pi := by
      have heq : fD = fun u : ℝ ↦ (1 + (u - x) ^ 2)⁻¹ := by ext u; dsimp only [fD]; ring_nf
      rw [heq, integral_sub_right_eq_self (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) x,
        integral_univ_inv_one_add_sq]
    have hdecomp : (fun u : ℝ ↦ (y / (u ^ 2 + y ^ 2)) * (1 + (x - u) ^ 2)⁻¹) =
        fun u : ℝ ↦ (y * A) * fA u + (y * B) * fB u + (y * D) * fD u := by
      ext u; dsimp only [fA, fB, fD, A, B, D]
      have h1 : u ^ 2 + y ^ 2 ≠ 0 := by positivity
      have h2 : (u - x) ^ 2 + 1 ≠ 0 := by positivity
      have h3 : 1 + (x - u) ^ 2 ≠ 0 := by positivity
      field_simp [h1, h2, h3, hΔ_ne]; ring
    have hfA_int : Integrable fA volume := by
      by_cases hx0 : x = 0
      · subst hx0
        have heq0 : fA = fun u : ℝ ↦ (1 - y ^ 2) * (u / ((u ^ 2 + y ^ 2) * (u ^ 2 + 1))) := by
          ext u; dsimp only [fA]; field_simp [show u ^ 2 + y ^ 2 ≠ 0 by positivity,
            show u ^ 2 + 1 ≠ 0 by positivity]; ring
        have hd_int : Integrable (fun u : ℝ ↦ u / ((u ^ 2 + y ^ 2) * (u ^ 2 + 1))) volume := by
          have hc : Continuous (fun u : ℝ ↦ u / ((u ^ 2 + y ^ 2) * (u ^ 2 + 1))) :=
            Continuous.div continuous_id (by fun_prop) fun u ↦ by positivity
          refine hfB_int.mono' hc.aestronglyMeasurable (.of_forall fun u ↦ ?_)
          have hden_pos : 0 < (u ^ 2 + y ^ 2) * (u ^ 2 + 1) :=
            mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hy)) (by positivity)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
          have h1 : |u| ≤ u ^ 2 + 1 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
          calc |u| ≤ u ^ 2 + 1 := h1
            _ = (u ^ 2 + y ^ 2)⁻¹ * ((u ^ 2 + y ^ 2) * (u ^ 2 + 1)) := by
                field_simp [show u ^ 2 + y ^ 2 ≠ 0 by positivity]
        simpa [heq0] using hd_int.const_mul (1 - y ^ 2)
      · have hyA : y * A ≠ 0 := mul_ne_zero hy.ne' (div_ne_zero (mul_ne_zero two_ne_zero hx0) hΔ_ne)
        have hfA_eq : fA = fun u : ℝ ↦ (y * A)⁻¹ *
            ((y / (u ^ 2 + y ^ 2)) * (1 + (x - u) ^ 2)⁻¹ - ((y * B) * fB u + (y * D) * fD u)) := by
          ext u; have hu := congrFun hdecomp u; rw [hu]
          have hsub : (y * A) * fA u + (y * B) * fB u + (y * D) * fD u -
              ((y * B) * fB u + (y * D) * fD u) = (y * A) * fA u := by ring
          rw [hsub, inv_mul_cancel_left₀ hyA]
        rw [hfA_eq]; exact (hint.sub ((hfB_int.const_mul _).add (hfD_int.const_mul _))).const_mul _
    have hfA_val : ∫ u : ℝ, fA u = 0 := by
      have hderiv : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log (t ^ 2 + y ^ 2) -
            Real.log ((t - x) ^ 2 + 1))) (fA u) u := fun u ↦ by
        have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2 + y ^ 2))
            (2 * u / (u ^ 2 + y ^ 2)) u := by
          simpa using ((hasDerivAt_pow 2 u).add_const (y ^ 2)).log (by positivity)
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log ((t - x) ^ 2 + 1))
            (2 * (u - x) / ((u - x) ^ 2 + 1)) u := by
          simpa using ((((hasDerivAt_id u).sub_const x).pow 2).add_const 1).log
            (by positivity : (u - x) ^ 2 + 1 ≠ 0)
        exact ((hd1.sub hd2).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp only [fA]; ring)
      have hlim := tendsto_log_quad_ratio_zero (x := x) hy
      simpa using integral_of_hasDerivAt_of_tendsto hderiv hfA_int hlim.2 hlim.1
    have hfB_int' : Integrable fB volume := hfB_int
    have hfD_int' : Integrable fD volume := hfD_int
    have hdecomp_int : (∫ u : ℝ, (y / (u ^ 2 + y ^ 2)) * (1 + (x - u) ^ 2)⁻¹) =
        ∫ u : ℝ, (y * A) * fA u + ((y * B) * fB u + (y * D) * fD u) :=
      integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [congrFun hdecomp u]; ring)
    have hfA_m : Integrable (fun u : ℝ ↦ (y * A) * fA u) volume := hfA_int.const_mul (y * A)
    have hfB_m : Integrable (fun u : ℝ ↦ (y * B) * fB u) volume := hfB_int'.const_mul (y * B)
    have hfD_m : Integrable (fun u : ℝ ↦ (y * D) * fD u) volume := hfD_int'.const_mul (y * D)
    have hfBD_m : Integrable (fun u : ℝ ↦ (y * B) * fB u + (y * D) * fD u) volume :=
      (hfB_m.add hfD_m).congr (.of_forall fun _ ↦ rfl)
    rw [hdecomp_int, integral_add hfA_m hfBD_m, integral_add hfB_m hfD_m,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hfA_val, hfB_val, hfD_val, mul_zero, zero_add]
    have hfac : B + y * D = (1 + y) / (x ^ 2 + (1 + y) ^ 2) := by
      dsimp only [B, D]
      have h1 : x ^ 2 + (1 + y) ^ 2 ≠ 0 := by positivity
      have h2 : x ^ 2 + (1 - y) ^ 2 ≠ 0 := fun hz ↦ hΔ_pos.ne' (by rw [hz, mul_zero])
      rw [mul_div_assoc', ← add_div, hΔ_eq]; field_simp [h1, h2]; ring
    calc y * B * (Real.pi / y) + y * D * Real.pi = Real.pi * (B + y * D) := by field_simp [hy.ne']
      _ = Real.pi * (1 + y) / (x ^ 2 + (1 + y) ^ 2) := by rw [hfac]; ring

/-- Exact identity between `poissonHalfPlane peierlsNabarroProfile x y` and
`peierlsNabarroExtension (x, y)` for all `x : ℝ` and `y > 0`. -/
theorem peierlsNabarroExtension_eq_poissonHalfPlane (x : ℝ) {y : ℝ} (hy : 0 < y) :
    poissonHalfPlane peierlsNabarroProfile x y = peierlsNabarroExtension (x, y) := by
  have hint : ∀ t : ℝ, Integrable
      (fun u : ℝ ↦ (y / (u ^ 2 + y ^ 2)) * Real.arctan (t - u)) volume := fun t ↦ by
    have hc : Continuous (fun u : ℝ ↦ (y / (u ^ 2 + y ^ 2)) * Real.arctan (t - u)) :=
      (Continuous.div continuous_const (by fun_prop) fun _ ↦ by positivity).mul
        (Real.continuous_arctan.comp (by fun_prop))
    refine ((integrable_poissonKernel_1D hy).const_mul (Real.pi / 2)).mono'
      hc.aestronglyMeasurable (.of_forall fun u ↦ ?_)
    have harctan : |Real.arctan (t - u)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left harctan (by positivity)).trans_eq (by ring)
  have hshift : ∀ t : ℝ, poissonHalfPlane peierlsNabarroProfile t y =
      Real.pi⁻¹ * ∫ u : ℝ, (y / (u ^ 2 + y ^ 2)) * Real.arctan (t - u) := fun t ↦ by
    rw [poissonHalfPlane_def, show peierlsNabarroProfile = Real.arctan from rfl,
      ← integral_sub_left_eq_self
        (fun z : ℝ ↦ (y / ((t - z) ^ 2 + y ^ 2)) * Real.arctan z) volume t]
    congr 1; refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only; rw [sub_sub_cancel]
  have h0 : poissonHalfPlane peierlsNabarroProfile 0 y = peierlsNabarroExtension (0, y) := by
    rw [hshift 0]
    have hodd : (∫ u : ℝ, (y / (u ^ 2 + y ^ 2)) * Real.arctan (0 - u)) = 0 := by
      have h1 : (∫ u : ℝ, (y / (u ^ 2 + y ^ 2)) * Real.arctan (0 - u)) =
          -(∫ u : ℝ, (y / (u ^ 2 + y ^ 2)) * Real.arctan (0 - u)) := by
        conv_lhs => rw [← integral_neg_eq_self
          (fun u : ℝ ↦ (y / (u ^ 2 + y ^ 2)) * Real.arctan (0 - u))]
        rw [← integral_neg]
        exact integral_congr_ae (.of_forall fun u ↦ by
          dsimp only; rw [neg_sq, show (0 : ℝ) - -u = -(0 - u) by ring, Real.arctan_neg]; ring)
      linarith
    rw [hodd, mul_zero, peierlsNabarroExtension_def, zero_div, Real.arctan_zero]
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ poissonHalfPlane peierlsNabarroProfile s y -
      peierlsNabarroExtension (s, y)) 0 t := fun t ↦ by
    have hF_meas : ∀ s : ℝ, AEStronglyMeasurable
        (fun u : ℝ ↦ (y / (u ^ 2 + y ^ 2)) * Real.arctan (s - u)) volume := fun s ↦
      ((Continuous.div continuous_const (by fun_prop) fun _ ↦ by positivity).mul
        (Real.continuous_arctan.comp (by fun_prop))).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable
        (fun u : ℝ ↦ (y / (u ^ 2 + y ^ 2)) * (1 + (t - u) ^ 2)⁻¹) volume :=
      ((Continuous.div continuous_const (by fun_prop) fun _ ↦ by positivity).mul
        (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)).aestronglyMeasurable
    have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s u ↦ (y / (u ^ 2 + y ^ 2)) * Real.arctan (s - u))
      (F' := fun s u ↦ (y / (u ^ 2 + y ^ 2)) * (1 + (s - u) ^ 2)⁻¹)
      (x₀ := t) (s := univ) univ_mem (Eventually.of_forall hF_meas) (hint t) hF'_meas
      (Eventually.of_forall fun u s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity)
          (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (s - u)])))
      (integrable_poissonKernel_1D hy)
      (Eventually.of_forall fun u s _ ↦ by
        have ha : HasDerivAt (fun r : ℝ ↦ Real.arctan (r - u)) (1 + (s - u) ^ 2)⁻¹ s := by
          simpa [one_div, Function.comp_def] using
            (Real.hasDerivAt_arctan (s - u)).comp s ((hasDerivAt_id s).sub_const u)
        exact ha.const_mul _)
    have hdF : HasDerivAt (fun s : ℝ ↦ poissonHalfPlane peierlsNabarroProfile s y)
        ((1 + y) / (t ^ 2 + (1 + y) ^ 2)) t := by
      rw [funext hshift]
      refine (hd_int.2.const_mul Real.pi⁻¹).congr_deriv ?_
      rw [integral_rational_convolution hy]; field_simp [Real.pi_ne_zero]
    have hdG : HasDerivAt (fun s : ℝ ↦ peierlsNabarroExtension (s, y))
        ((1 + y) / (t ^ 2 + (1 + y) ^ 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s / (1 + y)) (1 + y)⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (1 + y)⁻¹
      exact ((Real.hasDerivAt_arctan _).comp t hlin).congr_deriv
        (by field_simp [show 1 + y ≠ 0 by linarith]; ring)
    exact (hdF.sub hdG).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) x 0
  linarith [h0]

/-- Exact 1D half-Laplacian of the Peierls–Nabarro kink profile:
`FractionalEvolution.fracLaplacian1D (1 / 2) peierlsNabarroProfile x = x / (1 + x²)`. -/
theorem fracLaplacian1D_peierlsNabarroProfile (x : ℝ) :
    FractionalEvolution.fracLaplacian1D (1 / 2) peierlsNabarroProfile x = x / (1 + x ^ 2) := by
  have hint := (FractionalEvolution.integrable_secondDiffKernel1D_iff_integrableOn_Ioi
    peierlsNabarroProfile x).mpr (FractionalEvolution.integrableOn_secondDiffKernel1D_arctan x)
  have hbridge := FractionalEvolution.halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hint
  rw [show peierlsNabarroProfile = Real.arctan from rfl,
    FractionalEvolution.halfLaplacian1D_arctan] at hbridge
  apply mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero)
  rw [show peierlsNabarroProfile = Real.arctan from rfl, ← hbridge]; ring

/-- True 1D Peierls–Nabarro equation:
`FractionalEvolution.fracLaplacian1D (1 / 2) peierlsNabarroProfile x` equals
`-deriv peierlsNabarroPotential (peierlsNabarroProfile x)`. -/
theorem fracLaplacian1D_peierlsNabarroProfile_eq_neg_deriv_potential (x : ℝ) :
    FractionalEvolution.fracLaplacian1D (1 / 2) peierlsNabarroProfile x =
      -deriv peierlsNabarroPotential (peierlsNabarroProfile x) := by
  rw [fracLaplacian1D_peierlsNabarroProfile, peierlsNabarroProfile_def,
    deriv_peierlsNabarroPotential_arctan]
  ring

/-- Strict disproof at `x = 1` of the paper's Neumann sign `\frac{∂V}{∂y}(x, 0) = -W'(v(x))`
(line 138): `∂_y V_PN(1, 0) = -1 / 2 ≠ +1 / 2 = -W'(v_PN(1))`. -/
theorem partialY_peierlsNabarroExtension_one_ne_neg_deriv_potential :
    partialY peierlsNabarroExtension 1 0 ≠
      -deriv peierlsNabarroPotential (peierlsNabarroProfile 1) := by
  rw [partialY_peierlsNabarroExtension (by norm_num), peierlsNabarroProfile_def,
    deriv_peierlsNabarroPotential_arctan]
  norm_num

/-- Strict disproof at `x = 1` of the paper's 1D equation `(-Δ)^{1/2} V = W'(v)` (line 144):
`(-Δ)^{1/2} v_PN(1) = +1 / 2 ≠ -1 / 2 = W'(v_PN(1))`. -/
theorem fracLaplacian1D_peierlsNabarroProfile_one_ne_deriv_potential :
    FractionalEvolution.fracLaplacian1D (1 / 2) peierlsNabarroProfile 1 ≠
      deriv peierlsNabarroPotential (peierlsNabarroProfile 1) := by
  rw [fracLaplacian1D_peierlsNabarroProfile, peierlsNabarroProfile_def,
    deriv_peierlsNabarroPotential_arctan]
  norm_num

end PeierlsNabarro

end Papers.arxiv_2205_04084
