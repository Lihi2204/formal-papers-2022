module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanz Martin Cheng, Jan ten Thije Boonkkamp,
   "Complete flux scheme for variable velocity fields: coupling between the advection-diffusion
   equation and the Poisson equation for the velocity field", arXiv:2204.03425,
   https://arxiv.org/abs/2204.03425. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03425.IntegralFlux1D

/-!
# Piecewise-Constant Velocity Approximation in One Dimension

This module formalizes Section 3.2 of Cheng and ten Thije Boonkkamp (`arXiv:2204.03425`),
defining the Bernoulli function $B(z)$, the inhomogeneous weight function $W(z)$, the standard
interface Péclet number $\mathrm{Pe}_{j+1/2}$, and the discrete homogeneous and inhomogeneous
complete fluxes for piecewise-constant velocity approximations, together with their exact
derivation from the integral representation and key analytical properties (positivity, strict
monotonicity of $B$, and limits at $z = 0$).

## Main declarations
- `bernoulliB`, `bernoulliB_pos`, `strictAnti_bernoulliB`, `tendsto_bernoulliB_zero`
- `bernoulliB_neg_eq_exp_mul`, `bernoulliB_neg_sub_self`
- `weightW`, `weightW_pos`, `tendsto_weightW_zero`
- `pecletStd`, `homFluxStd1D`, `inhomFluxStd1D`, `completeFluxStd1D`
- `exactHomFlux1D_const_velocity`, `exactInhomFlux1D_const_velocity`,
  `exactCompleteFlux1D_const_velocity`

## Source correspondence
- `CF_vel_final.tex` Section 3.2 (`sec:pwc`): Eqs. `(8a)`–`(11)`
- `CF_vel_final.tex` Section 3.3.1 (line 348): strict antitonicity of $B(z)$
- `CF_vel_final.tex` Section 3.3.2 (line 388): limit $\lim_{z \to 0} W(z) = 1/8$
-/

@[expose] public section

namespace Papers.arxiv_2204_03425

open Filter MeasureTheory intervalIntegral

/-! ### Bernoulli Function $B(z)$ and Inhomogeneous Weight $W(z)$ -/

/-- The Bernoulli function $B(z) = \frac{z}{e^z - 1}$ (`\eqref{eq:Bern}`), extended continuously
by $B(0) = 1$. -/
noncomputable def bernoulliB (z : ℝ) : ℝ :=
  if z = 0 then 1 else z / (Real.exp z - 1)

theorem bernoulliB_def (z : ℝ) :
    bernoulliB z = if z = 0 then 1 else z / (Real.exp z - 1) :=
  rfl

@[simp]
theorem bernoulliB_zero : bernoulliB 0 = 1 := by
  simp [bernoulliB_def]

@[simp]
theorem bernoulliB_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    bernoulliB z = z / (Real.exp z - 1) := by
  simp [bernoulliB_def, hz]

private lemma exp_sub_one_ne_zero {z : ℝ} (hz : z ≠ 0) : Real.exp z - 1 ≠ 0 := by
  intro h
  have heq : Real.exp z = Real.exp 0 := by linarith [Real.exp_zero]
  exact hz (Real.exp_injective heq)

/-- Integral reciprocal identity $B(z) = \left(\int_0^1 e^{z\eta}\,\mathrm{d}\eta\right)^{-1}$
valid for all $z \in \mathbb{R}$. -/
theorem bernoulliB_eq_inv_integral (z : ℝ) :
    bernoulliB z = (∫ η in (0 : ℝ)..1, Real.exp (z * η))⁻¹ := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [bernoulliB_of_ne_zero hz]
    have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.exp (z * t) / z) (Real.exp (z * η)) η := by
      intro η _
      have hd : HasDerivAt (fun t : ℝ ↦ z * t) z η := by
        simpa [id_def] using (hasDerivAt_id η).const_mul z
      have hexp : HasDerivAt (fun t ↦ Real.exp (z * t)) (Real.exp (z * η) * z) η :=
        (Real.hasDerivAt_exp _).comp η hd
      convert hexp.div_const z using 1
      field_simp
    have hint : IntervalIntegrable (fun η ↦ Real.exp (z * η)) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_one, mul_zero, Real.exp_zero]
    have hsub : Real.exp z / z - 1 / z = (Real.exp z - 1) / z := by ring
    rw [hsub, inv_div]

/-- Positivity of the Bernoulli function: $0 < B(z)$ for all $z \in \mathbb{R}$. -/
theorem bernoulliB_pos (z : ℝ) : 0 < bernoulliB z := by
  rw [bernoulliB_eq_inv_integral]
  refine inv_pos.mpr (integral_pos (by norm_num) ?_ (fun η _ ↦ (Real.exp_pos _).le) ?_)
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, Real.exp_pos _⟩

/-- Symmetry relation $B(-z) = e^z B(z)$ for all $z \in \mathbb{R}$. -/
theorem bernoulliB_neg_eq_exp_mul (z : ℝ) :
    bernoulliB (-z) = Real.exp z * bernoulliB z := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [bernoulliB_of_ne_zero hnz, bernoulliB_of_ne_zero hz, Real.exp_neg]
    have hexp_ne : Real.exp z - 1 ≠ 0 := exp_sub_one_ne_zero hz
    have h1_sub : 1 - Real.exp z ≠ 0 := by
      intro h
      exact hexp_ne (by linarith)
    have hexp_pos : Real.exp z ≠ 0 := Real.exp_ne_zero z
    field_simp
    rw [← neg_sub (Real.exp z) 1]

/-- Difference identity $B(-z) - B(z) = z$ for all $z \in \mathbb{R}$. -/
theorem bernoulliB_neg_sub_self (z : ℝ) :
    bernoulliB (-z) - bernoulliB z = z := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [bernoulliB_neg_eq_exp_mul, bernoulliB_of_ne_zero hz]
    have hexp_ne : Real.exp z - 1 ≠ 0 := exp_sub_one_ne_zero hz
    calc
      Real.exp z * (z / (Real.exp z - 1)) - z / (Real.exp z - 1) =
          (Real.exp z - 1) * z / (Real.exp z - 1) := by ring
      _ = z := mul_div_cancel_left₀ z hexp_ne

/-- Strict antitonicity of the Bernoulli function: $z_1 < z_2 \implies B(z_2) < B(z_1)$. -/
theorem strictAnti_bernoulliB : StrictAnti bernoulliB := by
  intro z₁ z₂ hz
  rw [bernoulliB_eq_inv_integral z₂, bernoulliB_eq_inv_integral z₁]
  have hpos₁ : 0 < ∫ η in (0 : ℝ)..1, Real.exp (z₁ * η) := by
    rw [← inv_pos, ← bernoulliB_eq_inv_integral]
    exact bernoulliB_pos z₁
  refine inv_strictAnti₀ hpos₁ ?_
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num) ?_ ?_ ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  · intro η hη
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz.le hη.1.le)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hz (by norm_num))

private lemma continuous_parametric_exp_integral (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    Continuous (fun z ↦ ∫ η in a..b, g η * Real.exp (z * (η - 1 / 2))) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨M_g, hMg⟩ : ∃ M : ℝ, ∀ η ∈ Set.uIcc a b, |g η| ≤ M := by
    obtain ⟨x, _, hx⟩ := isCompact_uIcc.exists_isMaxOn (Set.nonempty_uIcc) hg.norm.continuousOn
    exact ⟨‖g x‖, fun η hη ↦ hx hη⟩
  set R : ℝ := max (|a - 1 / 2|) (|b - 1 / 2|) + 1
  set C : ℝ := (|M_g| + 1) * Real.exp ((|z₀| + 1) * R) * R * (|b - a| + 1)
  have hC : 0 < C := by positivity
  refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  intro z hz
  rw [Real.dist_eq] at hz ⊢
  have hz1 : |z - z₀| < 1 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : |z - z₀| < ε / (2 * C) := lt_of_lt_of_le hz (min_le_right _ _)
  have hsub : (∫ η in a..b, g η * Real.exp (z * (η - 1 / 2))) -
      (∫ η in a..b, g η * Real.exp (z₀ * (η - 1 / 2))) =
      ∫ η in a..b, g η * (Real.exp (z * (η - 1 / 2)) - Real.exp (z₀ * (η - 1 / 2))) := by
    have h1 : IntervalIntegrable (fun η ↦ g η * Real.exp (z * (η - 1 / 2))) volume a b :=
      (hg.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun η ↦ g η * Real.exp (z₀ * (η - 1 / 2))) volume a b :=
      (hg.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a b
    rw [← integral_sub h1 h2]
    refine integral_congr fun η _ ↦ ?_
    ring
  rw [hsub]
  have hbound : ∀ η ∈ Set.uIcc a b,
      ‖g η * (Real.exp (z * (η - 1 / 2)) - Real.exp (z₀ * (η - 1 / 2)))‖ ≤
        (|M_g| + 1) * Real.exp ((|z₀| + 1) * R) * R * |z - z₀| := by
    intro η hη
    rw [Real.norm_eq_abs, abs_mul]
    have hη_bound : |η - 1 / 2| ≤ R := by
      rw [Set.mem_uIcc] at hη
      have h1 : |η - 1 / 2| ≤ max (|a - 1 / 2|) (|b - 1 / 2|) := by
        rw [abs_le]
        rcases hη with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · constructor
          · exact le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (a - 1 / 2)])
          · exact le_trans (by linarith [le_abs_self (b - 1 / 2)]) (le_max_right _ _)
        · constructor
          · exact le_trans (neg_le_neg (le_max_right _ _)) (by linarith [neg_abs_le (b - 1 / 2)])
          · exact le_trans (by linarith [le_abs_self (a - 1 / 2)]) (le_max_left _ _)
      linarith
    have hu_bound : |z * (η - 1 / 2)| ≤ (|z₀| + 1) * R := by
      rw [abs_mul]
      have hz_abs : |z| ≤ |z₀| + 1 := by
        have := abs_sub_abs_le_abs_sub z z₀
        linarith
      exact mul_le_mul hz_abs hη_bound (abs_nonneg _) (by positivity)
    have hv_bound : |z₀ * (η - 1 / 2)| ≤ (|z₀| + 1) * R := by
      rw [abs_mul]
      exact mul_le_mul (by linarith [abs_nonneg z₀]) hη_bound (abs_nonneg _) (by positivity)
    have hexp_diff : |Real.exp (z * (η - 1 / 2)) - Real.exp (z₀ * (η - 1 / 2))| ≤
        Real.exp ((|z₀| + 1) * R) * (|z - z₀| * |η - 1 / 2|) := by
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.exp) (f' := Real.exp)
        (s := Set.Icc (-((|z₀| + 1) * R)) ((|z₀| + 1) * R))
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
          exact Real.exp_le_exp.mpr hx.2)
        (convex_Icc _ _)
        ⟨neg_le_of_abs_le hv_bound, le_of_abs_le hv_bound⟩
        ⟨neg_le_of_abs_le hu_bound, le_of_abs_le hu_bound⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
      have hfactor : z * (η - 1 / 2) - z₀ * (η - 1 / 2) = (z - z₀) * (η - 1 / 2) := by ring
      rw [hfactor, abs_mul] at hlip
      exact hlip
    have hgη : |g η| ≤ |M_g| + 1 := le_trans (hMg η hη) (le_trans (le_abs_self _) (by linarith))
    calc
      |g η| * |Real.exp (z * (η - 1 / 2)) - Real.exp (z₀ * (η - 1 / 2))| ≤
          (|M_g| + 1) * (Real.exp ((|z₀| + 1) * R) * (|z - z₀| * |η - 1 / 2|)) :=
        mul_le_mul hgη hexp_diff (abs_nonneg _) (by positivity)
      _ ≤ (|M_g| + 1) * (Real.exp ((|z₀| + 1) * R) * (|z - z₀| * R)) := by
        gcongr
      _ = (|M_g| + 1) * Real.exp ((|z₀| + 1) * R) * R * |z - z₀| := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
    fun η hη ↦ hbound η (Set.uIoc_subset_uIcc hη)
  rw [Real.norm_eq_abs] at hint_le
  have hA : 0 ≤ (|M_g| + 1) * Real.exp ((|z₀| + 1) * R) * R := by positivity
  have hprod : (|M_g| + 1) * Real.exp ((|z₀| + 1) * R) * R * |z - z₀| * |b - a| ≤
      C * |z - z₀| := by
    dsimp only [C]
    have hba : |b - a| ≤ |b - a| + 1 := by linarith
    calc
      (|M_g| + 1) * Real.exp ((|z₀| + 1) * R) * R * |z - z₀| * |b - a| =
          ((|M_g| + 1) * Real.exp ((|z₀| + 1) * R) * R * |z - z₀|) * |b - a| := rfl
      _ ≤ ((|M_g| + 1) * Real.exp ((|z₀| + 1) * R) * R * |z - z₀|) * (|b - a| + 1) :=
          mul_le_mul_of_nonneg_left hba (mul_nonneg hA (abs_nonneg _))
      _ = (|M_g| + 1) * Real.exp ((|z₀| + 1) * R) * R * (|b - a| + 1) * |z - z₀| := by ring
  have hlt : C * |z - z₀| < ε := by
    have : |z - z₀| * (2 * C) < ε := (lt_div_iff₀ (by positivity)).mp hz2
    linarith [abs_nonneg (z - z₀)]
  linarith

/-- Continuity of the Bernoulli function $B(z)$ across $\mathbb{R}$. -/
theorem continuous_bernoulliB : Continuous bernoulliB := by
  have hfn : bernoulliB = fun z ↦ (∫ η in (0 : ℝ)..1, Real.exp (z * η))⁻¹ :=
    funext bernoulliB_eq_inv_integral
  rw [hfn]
  refine Continuous.inv₀ ?_ (fun z ↦ ?_)
  · have heq : (fun z ↦ ∫ η in (0 : ℝ)..1, Real.exp (z * η)) =
        fun z ↦ Real.exp (z * (1 / 2)) * ∫ η in (0 : ℝ)..1, 1 * Real.exp (z * (η - 1 / 2)) := by
      ext z
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun η _ ↦ ?_
      rw [one_mul, ← Real.exp_add]
      ring_nf
    rw [heq]
    exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
      (continuous_parametric_exp_integral (fun _ ↦ 1) continuous_const 0 1)
  · intro h0
    have hpos : 0 < bernoulliB z := bernoulliB_pos z
    rw [bernoulliB_eq_inv_integral, h0, inv_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Limit of the Bernoulli function at zero: $\lim_{z \to 0} B(z) = 1$. -/
theorem tendsto_bernoulliB_zero : Tendsto bernoulliB (nhds 0) (nhds 1) := by
  simpa using continuous_bernoulliB.tendsto 0

/-- The inhomogeneous flux weight function
$W(z) = \frac{e^{z/2} - 1 - \frac{1}{2}z}{z(e^z - 1)}$ (`\eqref{eq:W}`), extended continuously by
$W(0) = 1/8$. -/
noncomputable def weightW (z : ℝ) : ℝ :=
  if z = 0 then 1 / 8 else (Real.exp (z / 2) - 1 - z / 2) / (z * (Real.exp z - 1))

theorem weightW_def (z : ℝ) :
    weightW z =
      if z = 0 then 1 / 8 else (Real.exp (z / 2) - 1 - z / 2) / (z * (Real.exp z - 1)) :=
  rfl

@[simp]
theorem weightW_zero : weightW 0 = 1 / 8 := by
  simp [weightW_def]

@[simp]
theorem weightW_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    weightW z = (Real.exp (z / 2) - 1 - z / 2) / (z * (Real.exp z - 1)) := by
  simp [weightW_def, hz]

/-! ### Exact Evaluation for Piecewise-Constant Velocity -/

/-- Standard Péclet number $\mathrm{Pe}_{j+1/2} = \frac{\mu}{D} V_{j+1/2} \Delta x$
(`\eqref{eq:Pec_std}`). -/
noncomputable def pecletStd (μ D Δx V_half : ℝ) : ℝ :=
  (μ / D) * V_half * Δx

theorem pecletStd_def (μ D Δx V_half : ℝ) :
    pecletStd μ D Δx V_half = (μ / D) * V_half * Δx :=
  rfl

/-- For a constant velocity $V(\zeta) = V_{j+1/2}$, the local Péclet function is
$\Lambda(\eta) = \mathrm{Pe}_{j+1/2}(\eta - 1/2)$. -/
theorem localPeclet_const_velocity (μ D Δx V_half η : ℝ) :
    localPeclet μ D Δx (fun _ ↦ V_half) η = pecletStd μ D Δx V_half * (η - 1 / 2) := by
  rw [localPeclet_def, intervalIntegral.integral_const, smul_eq_mul, pecletStd_def]
  ring

/-- Discrete homogeneous flux for piecewise-constant velocity (`\eqref{eq:HF_std}`):
$f_{j+1/2}^{\mathrm{h}} = -\frac{D}{\Delta x}\big(B(\mathrm{Pe}_{j+1/2}) c_{j+1}
- B(-\mathrm{Pe}_{j+1/2}) c_j\big)$. -/
noncomputable def homFluxStd1D (D Δx Pe c_j c_j1 : ℝ) : ℝ :=
  -(D / Δx) * (bernoulliB Pe * c_j1 - bernoulliB (-Pe) * c_j)

theorem homFluxStd1D_def (D Δx Pe c_j c_j1 : ℝ) :
    homFluxStd1D D Δx Pe c_j c_j1 =
      -(D / Δx) * (bernoulliB Pe * c_j1 - bernoulliB (-Pe) * c_j) :=
  rfl

/-- Discrete inhomogeneous flux for piecewise-constant velocity (`\eqref{eq:IF_std}`):
$f_{j+1/2}^{\mathrm{i}} = -\Delta x\big(W(\mathrm{Pe}_{j+1/2}) s_{j+1}
- W(-\mathrm{Pe}_{j+1/2}) s_j\big)$. -/
noncomputable def inhomFluxStd1D (Δx Pe s_j s_j1 : ℝ) : ℝ :=
  -Δx * (weightW Pe * s_j1 - weightW (-Pe) * s_j)

theorem inhomFluxStd1D_def (Δx Pe s_j s_j1 : ℝ) :
    inhomFluxStd1D Δx Pe s_j s_j1 =
      -Δx * (weightW Pe * s_j1 - weightW (-Pe) * s_j) :=
  rfl

/-- Total discrete complete flux for piecewise-constant velocity (`\eqref{eq:fluxes_std}`). -/
noncomputable def completeFluxStd1D (D Δx Pe c_j c_j1 s_j s_j1 : ℝ) : ℝ :=
  homFluxStd1D D Δx Pe c_j c_j1 + inhomFluxStd1D Δx Pe s_j s_j1

private lemma integral_exp_neg_linear_centered (Pe : ℝ) :
    (∫ η in (0 : ℝ)..1, Real.exp (-(Pe * (η - 1 / 2)))) =
      (∫ η in (0 : ℝ)..1, Real.exp (Pe * η)) * Real.exp (-(Pe / 2)) := by
  have hrefl : (∫ η in (0 : ℝ)..1, Real.exp (-(Pe * (η - 1 / 2)))) =
      ∫ η in (0 : ℝ)..1, Real.exp (-(Pe * ((1 - η) - 1 / 2))) := by
    have := integral_comp_sub_left (fun η ↦ Real.exp (-(Pe * (η - 1 / 2)))) 1 (a := 0) (b := 1)
    simpa using this.symm
  rw [hrefl, ← intervalIntegral.integral_mul_const]
  refine integral_congr fun η _ ↦ ?_
  rw [← Real.exp_add]
  ring_nf

private lemma integral_exp_neg_linear_centered_pos (Pe : ℝ) :
    0 < ∫ η in (0 : ℝ)..1, Real.exp (-(Pe * (η - 1 / 2))) := by
  rw [integral_exp_neg_linear_centered]
  refine mul_pos ?_ (Real.exp_pos _)
  rw [← inv_pos, ← bernoulliB_eq_inv_integral]
  exact bernoulliB_pos Pe

/-- Exact evaluation of the homogeneous flux integral (`\eqref{eq:HF_std}`) for a constant
velocity field with Péclet number $\mathrm{Pe}$. -/
theorem exactHomFlux1D_const_velocity (D Δx Pe c_j c_j1 : ℝ) :
    exactHomFlux1D D Δx (fun η ↦ Pe * (η - 1 / 2)) c_j c_j1 =
      homFluxStd1D D Δx Pe c_j c_j1 := by
  rw [exactHomFlux1D_def, homFluxStd1D_def, integral_exp_neg_linear_centered]
  have hB : (∫ η in (0 : ℝ)..1, Real.exp (Pe * η))⁻¹ = bernoulliB Pe :=
    (bernoulliB_eq_inv_integral Pe).symm
  have hexp1 : Real.exp (-(Pe * (1 - 1 / 2))) = Real.exp (-(Pe / 2)) := by ring_nf
  have hexp0 : Real.exp (-(Pe * (0 - 1 / 2))) = Real.exp (Pe / 2) := by ring_nf
  rw [hexp1, hexp0, bernoulliB_neg_eq_exp_mul]
  have hden_ne : (∫ η in (0 : ℝ)..1, Real.exp (Pe * η)) * Real.exp (-(Pe / 2)) ≠ 0 := by
    rw [← integral_exp_neg_linear_centered]
    exact (integral_exp_neg_linear_centered_pos Pe).ne'
  have hexp_half : Real.exp (Pe / 2) / Real.exp (-(Pe / 2)) = Real.exp Pe := by
    rw [← Real.exp_sub]
    ring_nf
  congr 1
  calc
    (c_j1 * Real.exp (-(Pe / 2)) - c_j * Real.exp (Pe / 2)) /
        ((∫ η in (0 : ℝ)..1, Real.exp (Pe * η)) * Real.exp (-(Pe / 2))) =
        (∫ η in (0 : ℝ)..1, Real.exp (Pe * η))⁻¹ *
          (c_j1 * (Real.exp (-(Pe / 2)) / Real.exp (-(Pe / 2))) -
            c_j * (Real.exp (Pe / 2) / Real.exp (-(Pe / 2)))) := by
      field_simp
    _ = bernoulliB Pe * (c_j1 * 1 - c_j * Real.exp Pe) := by
      rw [hB, div_self (Real.exp_ne_zero _), hexp_half]
    _ = bernoulliB Pe * c_j1 - Real.exp Pe * bernoulliB Pe * c_j := by ring

private lemma integral_right_half_linear_centered (Pe : ℝ) :
    (∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-(Pe * (η - 1 / 2)))) /
      (∫ η in (0 : ℝ)..1, Real.exp (-(Pe * (η - 1 / 2)))) = weightW Pe := by
  by_cases hPe : Pe = 0
  · subst hPe
    rw [weightW_zero]
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
    have hderiv : ∀ η ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun t ↦ (t - 1 / 2) * (t - 1 / 2) / 2) (η - 1 / 2) η := by
      intro η _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 η := by
        simpa [id_def] using (hasDerivAt_id η).sub_const (1 / 2 : ℝ)
      refine (hsub.mul hsub |>.div_const 2).congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun η : ℝ ↦ η - 1 / 2) volume (1 / 2) 1 :=
      (continuous_id.sub continuous_const).intervalIntegrable (1 / 2) 1
    rw [integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  · rw [weightW_of_ne_zero hPe]
    have hderiv : ∀ η ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt
          (fun t ↦ -((t - 1 / 2) / Pe + 1 / Pe ^ 2) * Real.exp (-(Pe * (t - 1 / 2))))
          ((η - 1 / 2) * Real.exp (-(Pe * (η - 1 / 2)))) η := by
      intro η _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 η := by
        simpa [id_def] using (hasDerivAt_id η).sub_const (1 / 2 : ℝ)
      have h1 : HasDerivAt (fun t ↦ -((t - 1 / 2) / Pe + 1 / Pe ^ 2)) (-(1 / Pe)) η :=
        ((hsub.div_const Pe).add_const (1 / Pe ^ 2)).neg
      have hd : HasDerivAt (fun t ↦ -(Pe * (t - 1 / 2))) (-Pe) η := by
        convert hsub.const_mul (-Pe) using 1
        · ext t; ring
        · ring
      have h2 : HasDerivAt (fun t ↦ Real.exp (-(Pe * (t - 1 / 2))))
          (Real.exp (-(Pe * (η - 1 / 2))) * (-Pe)) η :=
        (Real.hasDerivAt_exp _).comp η hd
      refine (h1.mul h2).congr_deriv ?_
      field_simp
      ring
    have hint : IntervalIntegrable
        (fun η ↦ (η - 1 / 2) * Real.exp (-(Pe * (η - 1 / 2)))) volume (1 / 2) 1 := by
      have hcont : Continuous (fun η : ℝ ↦ (η - 1 / 2) * Real.exp (-(Pe * (η - 1 / 2)))) :=
        (continuous_id.sub continuous_const).mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_id.sub continuous_const)).neg))
      exact hcont.intervalIntegrable (1 / 2) 1
    rw [integral_eq_sub_of_hasDerivAt hderiv hint]
    have hden_deriv : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ -Real.exp (-(Pe * (t - 1 / 2))) / Pe)
          (Real.exp (-(Pe * (η - 1 / 2)))) η := by
      intro η _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 η := by
        simpa [id_def] using (hasDerivAt_id η).sub_const (1 / 2 : ℝ)
      have hd : HasDerivAt (fun t ↦ -(Pe * (t - 1 / 2))) (-Pe) η := by
        convert hsub.const_mul (-Pe) using 1
        · ext t; ring
        · ring
      have hexp : HasDerivAt (fun t ↦ Real.exp (-(Pe * (t - 1 / 2))))
          (Real.exp (-(Pe * (η - 1 / 2))) * (-Pe)) η :=
        (Real.hasDerivAt_exp _).comp η hd
      refine (hexp.neg.div_const Pe).congr_deriv ?_
      field_simp
    have hden_int : IntervalIntegrable
        (fun η ↦ Real.exp (-(Pe * (η - 1 / 2)))) volume 0 1 := by
      have hcont : Continuous (fun η : ℝ ↦ Real.exp (-(Pe * (η - 1 / 2)))) :=
        Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).neg)
      exact hcont.intervalIntegrable 0 1
    rw [integral_eq_sub_of_hasDerivAt hden_deriv hden_int]
    have hexp_half : Real.exp (-(Pe / 2)) * Real.exp (Pe / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_full : Real.exp (Pe / 2) * Real.exp (Pe / 2) = Real.exp Pe := by
      rw [← Real.exp_add]
      ring_nf
    have hden_ne : Real.exp Pe - 1 ≠ 0 := exp_sub_one_ne_zero hPe
    have hexp_pos : Real.exp (Pe / 2) ≠ 0 := Real.exp_ne_zero _
    have hnum_simp : -((1 - 1 / 2) / Pe + 1 / Pe ^ 2) * Real.exp (-(Pe * (1 - 1 / 2))) -
        -((1 / 2 - 1 / 2) / Pe + 1 / Pe ^ 2) * Real.exp (-(Pe * (1 / 2 - 1 / 2))) =
        (Real.exp (Pe / 2) - 1 - Pe / 2) * Real.exp (-(Pe / 2)) / Pe ^ 2 := by
      have h1 : -(Pe * (1 - 1 / 2)) = -(Pe / 2) := by ring
      have h2 : -(Pe * (1 / 2 - 1 / 2)) = 0 := by ring
      rw [h1, h2, Real.exp_zero]
      have halg : -((1 - 1 / 2) / Pe + 1 / Pe ^ 2) * Real.exp (-(Pe / 2)) -
          -((1 / 2 - 1 / 2) / Pe + 1 / Pe ^ 2) * 1 =
          ((1 - (1 + Pe / 2) * Real.exp (-(Pe / 2))) / Pe ^ 2) := by
        field_simp
        ring
      rw [halg]
      congr 1
      calc
        1 - (1 + Pe / 2) * Real.exp (-(Pe / 2)) =
            Real.exp (-(Pe / 2)) * Real.exp (Pe / 2) - (1 + Pe / 2) * Real.exp (-(Pe / 2)) := by
          rw [hexp_half]
        _ = (Real.exp (Pe / 2) - 1 - Pe / 2) * Real.exp (-(Pe / 2)) := by ring
    have hden_simp : -Real.exp (-(Pe * (1 - 1 / 2))) / Pe -
        -Real.exp (-(Pe * (0 - 1 / 2))) / Pe =
        (Real.exp Pe - 1) * Real.exp (-(Pe / 2)) / Pe := by
      have h1 : -(Pe * (1 - 1 / 2)) = -(Pe / 2) := by ring
      have h2 : -(Pe * (0 - 1 / 2)) = Pe / 2 := by ring
      rw [h1, h2, ← sub_div]
      congr 1
      calc
        -Real.exp (-(Pe / 2)) - -Real.exp (Pe / 2) =
            Real.exp (Pe / 2) * (Real.exp (-(Pe / 2)) * Real.exp (Pe / 2)) -
              Real.exp (-(Pe / 2)) := by
          rw [hexp_half]
          ring
        _ = (Real.exp (Pe / 2) * Real.exp (Pe / 2) - 1) * Real.exp (-(Pe / 2)) := by ring
        _ = (Real.exp Pe - 1) * Real.exp (-(Pe / 2)) := by rw [hexp_full]
    rw [hnum_simp, hden_simp]
    have hexp_neg_ne : Real.exp (-(Pe / 2)) ≠ 0 := Real.exp_ne_zero _
    field_simp

private lemma integral_left_half_linear_centered (Pe : ℝ) :
    (∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-(Pe * (η - 1 / 2)))) /
      (∫ η in (0 : ℝ)..1, Real.exp (-(Pe * (η - 1 / 2)))) = -weightW (-Pe) := by
  have hnum : (∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-(Pe * (η - 1 / 2)))) =
      -(∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-((-Pe) * (η - 1 / 2)))) := by
    have hsub := integral_comp_sub_left
      (fun η ↦ (η - 1 / 2) * Real.exp (-((-Pe) * (η - 1 / 2)))) 1 (a := 0) (b := 1 / 2)
    have hbound1 : (1 : ℝ) - 0 = 1 := by norm_num
    have hbound2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hbound1, hbound2] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine integral_congr fun η _ ↦ ?_
    have h1 : 1 - η - 1 / 2 = -(η - 1 / 2) := by ring
    have h2 : -((-Pe) * (1 - η - 1 / 2)) = -(Pe * (η - 1 / 2)) := by ring
    rw [h2, h1]
    ring
  have hden : (∫ η in (0 : ℝ)..1, Real.exp (-(Pe * (η - 1 / 2)))) =
      ∫ η in (0 : ℝ)..1, Real.exp (-((-Pe) * (η - 1 / 2))) := by
    have hsub := integral_comp_sub_left
      (fun η ↦ Real.exp (-((-Pe) * (η - 1 / 2)))) 1 (a := 0) (b := 1)
    have hbound1 : (1 : ℝ) - 0 = 1 := by norm_num
    have hbound2 : (1 : ℝ) - 1 = 0 := by norm_num
    rw [hbound1, hbound2] at hsub
    rw [← hsub]
    refine integral_congr fun η _ ↦ ?_
    have h2 : -((-Pe) * (1 - η - 1 / 2)) = -(Pe * (η - 1 / 2)) := by ring
    rw [h2]
  rw [hnum, hden, neg_div, integral_right_half_linear_centered (-Pe)]

/-- Integral representation of $W(z)$ for all $z \in \mathbb{R}$, used to deduce positivity and
continuity at $z = 0$. -/
theorem weightW_eq_integral_ratio (z : ℝ) :
    weightW z =
      (∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-(z * (η - 1 / 2)))) /
        (∫ η in (0 : ℝ)..1, Real.exp (-(z * (η - 1 / 2)))) :=
  (integral_right_half_linear_centered z).symm

/-- Positivity of the inhomogeneous weight function: $0 < W(z)$ for all $z \in \mathbb{R}$. -/
theorem weightW_pos (z : ℝ) : 0 < weightW z := by
  rw [weightW_eq_integral_ratio]
  refine div_pos ?_ (integral_exp_neg_linear_centered_pos z)
  refine integral_pos (by norm_num) ?_ ?_ ?_
  · exact ((continuous_id.sub continuous_const).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).neg))).continuousOn
  · intro η hη
    exact (mul_pos (sub_pos.mpr hη.1) (Real.exp_pos _)).le
  · refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact mul_pos (by norm_num) (Real.exp_pos _)

/-- Continuity of the inhomogeneous weight function $W(z)$ across $\mathbb{R}$. -/
theorem continuous_weightW : Continuous weightW := by
  have hfn : weightW = fun z ↦
      (∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp ((-z) * (η - 1 / 2))) /
        (∫ η in (0 : ℝ)..1, 1 * Real.exp ((-z) * (η - 1 / 2))) := by
    ext z
    rw [weightW_eq_integral_ratio]
    congr 1
    · refine integral_congr fun η _ ↦ ?_
      ring_nf
    · refine integral_congr fun η _ ↦ ?_
      rw [one_mul]
      ring_nf
  rw [hfn]
  refine Continuous.div ?_ ?_ (fun z ↦ ?_)
  · exact (continuous_parametric_exp_integral (fun η ↦ η - 1 / 2)
      (continuous_id.sub continuous_const) (1 / 2) 1).comp continuous_neg
  · exact (continuous_parametric_exp_integral (fun _ ↦ 1)
      continuous_const 0 1).comp continuous_neg
  · have heq : (∫ η in (0 : ℝ)..1, 1 * Real.exp ((-z) * (η - 1 / 2))) =
        ∫ η in (0 : ℝ)..1, Real.exp (-(z * (η - 1 / 2))) := by
      refine integral_congr fun η _ ↦ ?_
      rw [one_mul]
      ring_nf
    rw [heq]
    exact (integral_exp_neg_linear_centered_pos z).ne'

/-- Limit of the inhomogeneous weight function at zero: $\lim_{z \to 0} W(z) = 1/8$
(line 388 of `CF_vel_final.tex`). -/
theorem tendsto_weightW_zero : Tendsto weightW (nhds 0) (nhds (1 / 8)) := by
  simpa using continuous_weightW.tendsto 0

/-- Exact evaluation of the inhomogeneous flux integral (`\eqref{eq:IF_std}`) for a constant
velocity field with Péclet number $\mathrm{Pe}$. -/
theorem exactInhomFlux1D_const_velocity (Δx Pe s_j s_j1 : ℝ) :
    exactInhomFlux1D Δx (fun η ↦ Pe * (η - 1 / 2)) s_j s_j1 =
      inhomFluxStd1D Δx Pe s_j s_j1 := by
  rw [exactInhomFlux1D_def, inhomFluxStd1D_def]
  set I₀ : ℝ := ∫ η in (0 : ℝ)..1, Real.exp (-(Pe * (η - 1 / 2)))
  set I₁ : ℝ := ∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) * Real.exp (-(Pe * (η - 1 / 2)))
  set I₂ : ℝ := ∫ η in (1 / 2 : ℝ)..1, (η - 1 / 2) * Real.exp (-(Pe * (η - 1 / 2)))
  have hsplit : (s_j * I₁ + s_j1 * I₂) / I₀ = s_j * (I₁ / I₀) + s_j1 * (I₂ / I₀) := by ring
  rw [hsplit]
  have hL : I₁ / I₀ = -weightW (-Pe) := integral_left_half_linear_centered Pe
  have hR : I₂ / I₀ = weightW Pe := integral_right_half_linear_centered Pe
  rw [hL, hR]
  ring

/-- Total exact flux evaluation (`\eqref{eq:fluxes_std}`) for a constant velocity field. -/
theorem exactCompleteFlux1D_const_velocity (D Δx Pe c_j c_j1 s_j s_j1 : ℝ) :
    exactCompleteFlux1D D Δx (fun η ↦ Pe * (η - 1 / 2)) c_j c_j1 s_j s_j1 =
      completeFluxStd1D D Δx Pe c_j c_j1 s_j s_j1 := by
  rw [exactCompleteFlux1D_def, completeFluxStd1D,
    exactHomFlux1D_const_velocity, exactInhomFlux1D_const_velocity]

end Papers.arxiv_2204_03425
