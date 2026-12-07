module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v2), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.GaussianCodebook

/-!
# User 2 SIC Phase 1 Effective Channel, Radon–Nikodym Bound, and Outage/Confusion Bounds

This module formalizes the effective AWGN channel, Radon–Nikodym bound, and Berry–Esseen outage
and confusion bounds for User 2's first successive interference cancellation (SIC) step (early
decoding of User 1's message `m₁` from `n₂` received symbols while treating User 2's i.i.d.
Gaussian codeword as noise) in Appendix C.1 (, `main.tex:549–620`)
of Marcel Mross, Pin-Hsun Lin, and Eduard A. Jorswieck, *New Inner and Outer Bounds for Gaussian
Broadcast Channels with Heterogeneous Blocklength Constraints* (`arXiv:2202.02110v2`).

## Main declarations

- `sic1EffGain`, `sic1Normalize`, `measurable_sic1Normalize`, `sic1Normalize_interference_law`.
- `sic1RnConst`, `one_le_sic1RnConst`, `sic1_eff_rn_bound`.
- `sic1OutageConst`, `sic1ConfusionConst`, `sic1_outage_confusion_bounds`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v2`):
- Appendix C.1 (lines 557–599): `sic1EffGain`, `sic1Normalize`, `sic1_eff_rn_bound`,
  `sic1_outage_confusion_bounds`.

## Formalization Notes

1. `main.tex:596` writes $n\mathsf{C}(g_2\mathsf{P}_1)$ instead of $n_2\mathsf{C}(g_2\mathsf{P}_1)$,
   and `main.tex:601–602` writes $\mathsf{V}(\mathsf{P}_1)$ / $\mathsf{B}(\mathsf{P}_1)$ as typos
   for $\mathsf{V}(g_2\mathsf{P}_1)$ / $\mathsf{B}(g_2\mathsf{P}_1)$. `main.tex:559` writes
   "subtracts $x_1^{n_2}(\hat{m}_1)$" (omitting the gain factor $\sqrt{h_2}$ from
   `\eqref{eq:system_model}` needed to obtain $\sqrt{h_2} x_2^{n_2} + z_2^{n_2}$). See
   `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### User 2 SIC Phase 1: early decoding of `m₁` treating `X₂` as Gaussian noise -/

/-- Effective gain `g₂ = h₂ / (1 + h₂ * P_bar)` at User 2's first SIC step (`main.tex:582`). -/
@[expose] def sic1EffGain (h₂ P_bar : ℝ) : ℝ :=
  h₂ / (1 + h₂ * P_bar)

/-- Defining formula for `sic1EffGain`. -/
theorem sic1EffGain_def (h₂ P_bar : ℝ) :
    sic1EffGain h₂ P_bar = h₂ / (1 + h₂ * P_bar) := rfl

/-- Noise-normalizing scaling `y₂ / √(1 + h₂ * P_bar)` at User 2's first SIC step
(`main.tex:576–579`). -/
@[expose] def sic1Normalize (h₂ P_bar : ℝ) {n₂ : ℕ} (y₂ : EuclideanSpace ℝ (Fin n₂)) :
    EuclideanSpace ℝ (Fin n₂) :=
  WithLp.toLp 2 fun j : Fin n₂ ↦ y₂ j / Real.sqrt (1 + h₂ * P_bar)

/-- Defining formula for `sic1Normalize`. -/
theorem sic1Normalize_def (h₂ P_bar : ℝ) {n₂ : ℕ} (y₂ : EuclideanSpace ℝ (Fin n₂)) :
    sic1Normalize h₂ P_bar y₂ =
      WithLp.toLp 2 fun j : Fin n₂ ↦ y₂ j / Real.sqrt (1 + h₂ * P_bar) := rfl

/-- Measurability of `sic1Normalize h₂ P_bar`. -/
theorem measurable_sic1Normalize (h₂ P_bar : ℝ) (n₂ : ℕ) :
    Measurable (sic1Normalize h₂ P_bar (n₂ := n₂)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).div_const _)

/-- Law equivalence for SIC Phase 1: for `X₂ ~ iidGaussianCodebook n₂ P_bar` and
`Z₂ ~ N(0, I_n₂)` independently, `sic1Normalize h₂ P_bar (√h₂ x₁^{n₂} + √h₂ X₂ + Z₂)` has exact
distribution `p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id x₁^{n₂}`. -/
theorem sic1Normalize_interference_law {n₂ : ℕ} {h₂ P_bar : ℝ}
    (hh₂ : 0 ≤ h₂) (hP : 0 ≤ P_bar) (x₁_pref : EuclideanSpace ℝ (Fin n₂)) :
    ((iidGaussianCodebook n₂ P_bar).prod (stdGaussian (EuclideanSpace ℝ (Fin n₂)))).map
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
        sic1Normalize h₂ P_bar
          (WithLp.toLp 2 fun j : Fin n₂ ↦
            Real.sqrt h₂ * x₁_pref j + Real.sqrt h₂ * p.1 j + p.2 j)) =
      p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id x₁_pref := by
  have hraw_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
        WithLp.toLp 2 fun j : Fin n₂ ↦
          Real.sqrt h₂ * x₁_pref j + Real.sqrt h₂ * p.1 j + p.2 j) := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ ?_)
    have hp1 : Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
        p.1 j) := ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).comp measurable_fst
    have hp2 : Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
        p.2 j) := ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).comp measurable_snd
    exact (measurable_const.add (measurable_const.mul hp1)).add hp2
  have hcomp :
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
        sic1Normalize h₂ P_bar
          (WithLp.toLp 2 fun j : Fin n₂ ↦
            Real.sqrt h₂ * x₁_pref j + Real.sqrt h₂ * p.1 j + p.2 j)) =
        sic1Normalize h₂ P_bar ∘
          (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
            WithLp.toLp 2 fun j : Fin n₂ ↦
              Real.sqrt h₂ * x₁_pref j + Real.sqrt h₂ * p.1 j + p.2 j) := rfl
  have hzero : (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₂) ↦
      WithLp.toLp 2 fun j : Fin n₂ ↦
        Real.sqrt h₂ * x₁_pref j + Real.sqrt h₂ * p.1 j + p.2 j) =
      fun p ↦ WithLp.toLp 2 fun j : Fin n₂ ↦
        Real.sqrt h₂ * x₁_pref j + Real.sqrt h₂ * zeroPadRight (le_refl n₂) p.1 j + p.2 j := by
    ext p j
    have hj : zeroPadRight (le_refl n₂) p.1 j = p.1 j := by
      simpa using zeroPadRight_castLE (le_refl n₂) p.1 j
    simp [hj]
  rw [hcomp, ← Measure.map_map (measurable_sic1Normalize h₂ P_bar n₂) hraw_meas,
    hzero, awgn_gaussian_interference_law (le_refl n₂) hh₂ hP x₁_pref,
    Measure.map_map (measurable_sic1Normalize h₂ P_bar n₂) (WithLp.measurable_toLp 2 _)]
  have hcomp2 : (sic1Normalize h₂ P_bar ∘ (WithLp.toLp 2)) =
      (WithLp.toLp 2) ∘ (fun w : Fin n₂ → ℝ ↦
        fun j : Fin n₂ ↦ w j / Real.sqrt (1 + h₂ * P_bar)) := by
    ext w j; rfl
  have hscale_meas : Measurable (fun w : Fin n₂ → ℝ ↦
      fun j : Fin n₂ ↦ w j / Real.sqrt (1 + h₂ * P_bar)) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).div_const _
  let g_scale : ℝ → ℝ := fun y ↦ y / Real.sqrt (1 + h₂ * P_bar)
  have hscale_eq : (fun w : Fin n₂ → ℝ ↦ fun j : Fin n₂ ↦
      w j / Real.sqrt (1 + h₂ * P_bar)) = fun w j ↦ g_scale (w j) := rfl
  have hpi_map :
      (Measure.pi fun j : Fin n₂ ↦
        gaussianReal (Real.sqrt h₂ * x₁_pref j)
          (Real.toNNReal (if (j : ℕ) < n₂ then 1 + h₂ * P_bar else 1))).map
          (fun w j ↦ g_scale (w j)) =
        Measure.pi fun j : Fin n₂ ↦
          (gaussianReal (Real.sqrt h₂ * x₁_pref j)
            (Real.toNNReal (if (j : ℕ) < n₂ then 1 + h₂ * P_bar else 1))).map g_scale :=
    Measure.pi_map_pi (f := fun _ ↦ g_scale) fun _ ↦
      (measurable_id.div_const (Real.sqrt (1 + h₂ * P_bar))).aemeasurable
  rw [hcomp2, ← Measure.map_map (WithLp.measurable_toLp 2 _) hscale_meas, hscale_eq,
    hpi_map, p2pChannelKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _), kernelPi_apply]
  congr 1
  refine congrArg Measure.pi (funext fun j ↦ ?_)
  rw [Kernel.comap_apply, awgnSingleKernel_apply]
  simp only [j.isLt, ↓reduceIte]
  have hvar_pos : 0 < 1 + h₂ * P_bar := by positivity
  have hdiv_eq : g_scale = fun y ↦ (Real.sqrt (1 + h₂ * P_bar))⁻¹ * y := by
    ext y; dsimp only [g_scale]; ring
  rw [hdiv_eq, gaussianReal_map_const_mul]
  have hmean : (Real.sqrt (1 + h₂ * P_bar))⁻¹ * (Real.sqrt h₂ * x₁_pref j) =
      Real.sqrt (sic1EffGain h₂ P_bar) * x₁_pref j := by
    dsimp only [sic1EffGain]
    rw [Real.sqrt_div hh₂, div_eq_inv_mul, mul_assoc]
  have hvar : NNReal.mk (((Real.sqrt (1 + h₂ * P_bar))⁻¹) ^ 2) (sq_nonneg _) *
      Real.toNNReal (1 + h₂ * P_bar) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hvar_pos.le, Real.coe_toNNReal _ hvar_pos.le]
    exact inv_mul_cancel₀ hvar_pos.ne'
  rw [hmean, hvar]
  rfl

/-- Composite-shell Radon–Nikodym constant for SIC Phase 1 (`\tilde{\mathsf{K}}` evaluated at SNR
`g₂ * P₁`, `main.tex:530, 584`). -/
@[expose] def sic1RnConst (h₂ P_bar P₁ : ℝ) : ℝ :=
  (729 * Real.pi / 8) * ((1 + sic1EffGain h₂ P_bar * P₁) ^ 2 /
    (1 + 2 * (sic1EffGain h₂ P_bar * P₁)))

/-- Defining formula for `sic1RnConst`. -/
theorem sic1RnConst_def (h₂ P_bar P₁ : ℝ) :
    sic1RnConst h₂ P_bar P₁ =
      (729 * Real.pi / 8) * ((1 + sic1EffGain h₂ P_bar * P₁) ^ 2 /
        (1 + 2 * (sic1EffGain h₂ P_bar * P₁))) := rfl

/-- Nonnegativity and lower bound `1 ≤ sic1RnConst` (`0 ≤ h₂`, `0 ≤ P_bar`, `0 ≤ P₁`). -/
theorem one_le_sic1RnConst {h₂ P_bar P₁ : ℝ} (hh₂ : 0 ≤ h₂) (hP : 0 ≤ P_bar) (hP₁ : 0 ≤ P₁) :
    1 ≤ sic1RnConst h₂ P_bar P₁ := by
  have hg₂ : 0 ≤ sic1EffGain h₂ P_bar := by rw [sic1EffGain_def]; positivity
  have hc_sq : (729 * Real.pi / 8) = shellOutConstant ^ 2 := by
    rw [shellOutConstant_def, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h1 : 1 ≤ shellOutConstant := by linarith [twelve_le_shellOutConstant]
  have hpi : 1 ≤ 729 * Real.pi / 8 := by rw [hc_sq]; exact one_le_pow₀ h1
  have hr : 1 ≤ (1 + sic1EffGain h₂ P_bar * P₁) ^ 2 / (1 + 2 * (sic1EffGain h₂ P_bar * P₁)) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith [mul_nonneg hg₂ hP₁]
  exact one_le_mul_of_one_le_of_one_le hpi hr

/-- Prefix Radon–Nikodym bound for SIC Phase 1 (`1 ≤ n₂ ≤ n₁`, `0 < h₂`, `0 ≤ P_bar`, `0 ≤ P₁`):
the induced prefix output density under `compositeShellMeasure n₂ n₁ hn P₁` is everywhere at most
`sic1RnConst h₂ P_bar P₁ * blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁ y₂`. -/
theorem sic1_eff_rn_bound {n₂ n₁ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁) {h₂ P_bar P₁ : ℝ}
    (hh₂ : 0 < h₂) (hP : 0 ≤ P_bar) (hP₁ : 0 ≤ P₁) (y₂ : EuclideanSpace ℝ (Fin n₂)) :
    (∫ x₁, blockAwgnDensity n₂ (sic1EffGain h₂ P_bar) (prefixVec hn x₁) y₂
        ∂compositeShellMeasure n₂ n₁ hn P₁) ≤
      sic1RnConst h₂ P_bar P₁ * blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁ y₂ := by
  have hg₂ : 0 < sic1EffGain h₂ P_bar := by rw [sic1EffGain_def]; positivity
  have hcont : Continuous (fun x_pref : EuclideanSpace ℝ (Fin n₂) ↦
      blockAwgnDensity n₂ (sic1EffGain h₂ P_bar) x_pref y₂) := by
    simp_rw [blockAwgnDensity_def, awgnDensity_def, gaussianPDFReal_def]
    fun_prop
  have hpref_meas : Measurable (prefixVec hn) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (Fin.castLE hn j)).comp (WithLp.measurable_ofLp 2 _))
  have hint :
      (∫ x₁, blockAwgnDensity n₂ (sic1EffGain h₂ P_bar) (prefixVec hn x₁) y₂
          ∂compositeShellMeasure n₂ n₁ hn P₁) =
        compositeShellOutputDensity n₂ n₂ (le_refl n₂) (sic1EffGain h₂ P_bar) P₁ y₂ := by
    rw [compositeShellOutputDensity_eq_self hn₂ hg₂.le y₂, shellOutputDensity_def,
      ← compositeShellMeasure_map_prefixVec hn₂ hn P₁,
      ← integral_map hpref_meas.aemeasurable hcont.aestronglyMeasurable]
  rw [hint]
  exact composite_shell_rn_bound hn₂ (le_refl n₂) hg₂ hP₁ y₂

/-- Berry–Esseen CDF error constant for SIC Phase 1 (`6 B₁(g₂ P₁)`). -/
@[expose] def sic1OutageConst (h₂ P_bar P₁ : ℝ) : ℝ :=
  let g₂ := sic1EffGain h₂ P_bar
  27 * (4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + g₂ * P₁))) ^ 3 *
      (32 * (g₂ * P₁) ^ ((3 : ℝ) / 2) + 16 * g₂ ^ 3 * P₁ ^ 3)) /
    (Real.sqrt (shellDisp (g₂ * P₁))) ^ 3

/-- Defining formula for `sic1OutageConst`. -/
theorem sic1OutageConst_def (h₂ P_bar P₁ : ℝ) :
    sic1OutageConst h₂ P_bar P₁ =
      27 * (4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + sic1EffGain h₂ P_bar * P₁))) ^ 3 *
          (32 * (sic1EffGain h₂ P_bar * P₁) ^ ((3 : ℝ) / 2) +
            16 * (sic1EffGain h₂ P_bar) ^ 3 * P₁ ^ 3)) /
        (Real.sqrt (shellDisp (sic1EffGain h₂ P_bar * P₁))) ^ 3 := rfl

/-- Nonnegativity of `sic1OutageConst`. -/
theorem sic1OutageConst_nonneg {h₂ P_bar P₁ : ℝ} (hh₂ : 0 ≤ h₂) (hP : 0 ≤ P_bar) (hP₁ : 0 ≤ P₁) :
    0 ≤ sic1OutageConst h₂ P_bar P₁ := by
  have hlog : 0 ≤ Real.logb 2 (Real.exp 1) :=
    (Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)).le
  rw [sic1OutageConst_def, sic1EffGain_def]
  positivity

/-- Exponential-tail confusion constant `B₂(g₂ P₁)` for SIC Phase 1 (`main.tex:597`). -/
@[expose] def sic1ConfusionConst (h₂ P_bar P₁ : ℝ) : ℝ :=
  let g₂ := sic1EffGain h₂ P_bar
  2 / (Real.sqrt (2 * Real.pi) * Real.sqrt (shellDisp (g₂ * P₁))) + 4 * sic1OutageConst h₂ P_bar P₁

/-- Defining formula for `sic1ConfusionConst`. -/
theorem sic1ConfusionConst_def (h₂ P_bar P₁ : ℝ) :
    sic1ConfusionConst h₂ P_bar P₁ =
      2 / (Real.sqrt (2 * Real.pi) * Real.sqrt (shellDisp (sic1EffGain h₂ P_bar * P₁))) +
        4 * sic1OutageConst h₂ P_bar P₁ := rfl

/-- Nonnegativity of `sic1ConfusionConst`. -/
theorem sic1ConfusionConst_nonneg {h₂ P_bar P₁ : ℝ} (hh₂ : 0 ≤ h₂) (hP : 0 ≤ P_bar)
    (hP₁ : 0 ≤ P₁) :
    0 ≤ sic1ConfusionConst h₂ P_bar P₁ := by
  have hc := sic1OutageConst_nonneg hh₂ hP hP₁
  dsimp only [sic1ConfusionConst]
  positivity

/-- Uniform Berry–Esseen outage and confusion bounds for User 2 SIC Phase 1 (`main.tex:589–597`)
on every composite shell codeword `x₁ ∈ compositeShellSet n₂ n₁ hn P₁`:
1. `V(g₂ P₁) > 0`;
2. outage probability is at most
   `Q((n₂ C(g₂ P₁) - log₂ γ) / √(n₂ V(g₂ P₁))) + sic1OutageConst / √n₂`;
3. confusion probability under `blockAwgnRefMeasure n₂ g₂ P₁` is at most
   `sic1ConfusionConst / (γ √n₂)`. -/
theorem sic1_outage_confusion_bounds {n₂ n₁ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    {h₂ P_bar P₁ : ℝ} (hh₂ : 0 < h₂) (hP : 0 ≤ P_bar) (hP₁ : 0 < P₁)
    {x₁ : EuclideanSpace ℝ (Fin n₁)} (hx₁ : x₁ ∈ compositeShellSet n₂ n₁ hn P₁)
    (γ : ℝ) (hγ : 0 < γ) :
    let g₂ := sic1EffGain h₂ P_bar
    let x₁_pref := prefixVec hn x₁
    0 < shellDisp (g₂ * P₁) ∧
      (p2pChannelKernel (awgnSingleKernel g₂) id x₁_pref).real
        {y₂ | infoDensityBase2 (blockAwgnDensity n₂ g₂) (blockAwgnRefDensity n₂ g₂ P₁)
          x₁_pref y₂ ≤ Real.logb 2 γ} ≤
        gaussianQ (((n₂ : ℝ) * gaussianCap (g₂ * P₁) - Real.logb 2 γ) /
          Real.sqrt ((n₂ : ℝ) * shellDisp (g₂ * P₁))) +
          sic1OutageConst h₂ P_bar P₁ / Real.sqrt n₂ ∧
      (blockAwgnRefMeasure n₂ g₂ P₁).real
        {y₂ | Real.logb 2 γ < infoDensityBase2 (blockAwgnDensity n₂ g₂)
          (blockAwgnRefDensity n₂ g₂ P₁) x₁_pref y₂} ≤
        sic1ConfusionConst h₂ P_bar P₁ / (γ * Real.sqrt n₂) := by
  dsimp only
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hg₂ : 0 < sic1EffGain h₂ P_bar := by dsimp only [sic1EffGain]; positivity
  have hV_pos : 0 < shellDisp (sic1EffGain h₂ P_bar * P₁) := shellDisp_pos (mul_pos hg₂ hP₁)
  have hnorm_pref : ‖prefixVec hn x₁‖ ^ 2 = (n₂ : ℝ) * P₁ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (mem_compositeShellSet_iff.mp hx₁).1
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
  have h1gP : 0 < 1 + sic1EffGain h₂ P_bar * P₁ := by positivity
  have hCDF : ∀ u_thr : ℝ,
      |(p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id (prefixVec hn x₁)).real
          {y₂ | infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
            (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂ ≤ u_thr} -
        gaussianQ (((n₂ : ℝ) * gaussianCap (sic1EffGain h₂ P_bar * P₁) - u_thr) /
          Real.sqrt ((n₂ : ℝ) * shellDisp (sic1EffGain h₂ P_bar * P₁)))| ≤
      sic1OutageConst h₂ P_bar P₁ / Real.sqrt n₂ := by
    intro u_thr
    rcases exists_linearIsometryEquiv_const_coord hn₂ (prefixVec hn x₁) with
      ⟨O, u, hOx, hu_coord⟩
    have hu_sq : ∀ j : Fin n₂, u j ^ 2 = P₁ := fun j ↦ by
      rw [hu_coord j, hnorm_pref, mul_div_cancel_left₀ _ hn₂_pos.ne']
    have hlaw : p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id (prefixVec hn x₁) =
        (stdGaussian (EuclideanSpace ℝ (Fin n₂))).map
          (fun z : EuclideanSpace ℝ (Fin n₂) ↦
            WithLp.toLp 2 fun j : Fin n₂ ↦
              Real.sqrt (sic1EffGain h₂ P_bar) * prefixVec hn x₁ j + z j) := by
      rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
      have hprod_map : (Measure.pi fun j : Fin n₂ ↦
          (awgnSingleKernel (sic1EffGain h₂ P_bar)).comap
            (fun x' : EuclideanSpace ℝ (Fin n₂) ↦ x' (id j))
            ((measurable_pi_apply (id j)).comp (WithLp.measurable_ofLp 2 _))
            (prefixVec hn x₁)) =
          (Measure.pi fun _ : Fin n₂ ↦ gaussianReal 0 1).map
            (fun w : Fin n₂ → ℝ ↦ fun j : Fin n₂ ↦
              Real.sqrt (sic1EffGain h₂ P_bar) * prefixVec hn x₁ j + w j) := by
        refine Measure.pi_eq fun t ht ↦ ?_
        have hmeas_shift : Measurable (fun w : Fin n₂ → ℝ ↦ fun j : Fin n₂ ↦
            Real.sqrt (sic1EffGain h₂ P_bar) * prefixVec hn x₁ j + w j) :=
          measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
        rw [Measure.map_apply hmeas_shift (MeasurableSet.univ_pi ht)]
        have hpre_pi : (fun w : Fin n₂ → ℝ ↦ fun j : Fin n₂ ↦
            Real.sqrt (sic1EffGain h₂ P_bar) * prefixVec hn x₁ j + w j) ⁻¹' Set.pi Set.univ t =
            Set.pi Set.univ (fun j : Fin n₂ ↦
              (fun z ↦ Real.sqrt (sic1EffGain h₂ P_bar) * prefixVec hn x₁ j + z) ⁻¹' t j) := by
          ext w; simp [Set.mem_pi]
        rw [hpre_pi, Measure.pi_pi]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Kernel.comap_apply, awgnSingleKernel_apply,
          ← Measure.map_apply (measurable_const_add _) (ht j),
          gaussianReal_map_const_add, zero_add]
        rfl
      have hshift_meas : Measurable (fun w : Fin n₂ → ℝ ↦ fun j : Fin n₂ ↦
          Real.sqrt (sic1EffGain h₂ P_bar) * prefixVec hn x₁ j + w j) :=
        measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
      rw [p2pChannelKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
        kernelPi_apply, hprod_map, Measure.map_map (WithLp.measurable_toLp 2 _) hshift_meas]
      rfl
    have hsum_inv : ∀ z : EuclideanSpace ℝ (Fin n₂),
        (∑ j : Fin n₂, awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁
          (prefixVec hn x₁ j) (Real.sqrt (sic1EffGain h₂ P_bar) * prefixVec hn x₁ j + z j)) =
        ∑ j : Fin n₂, awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u j)
          (Real.sqrt (sic1EffGain h₂ P_bar) * u j + (O z) j) := by
      intro z
      simp_rw [awgnSingleInfoDensity_eq hg₂.le hP₁.le]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hn1 : ∑ j : Fin n₂, u j ^ 2 = ∑ j : Fin n₂, (prefixVec hn x₁ j) ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, ← hOx, O.norm_map]
      have hn2 : ∑ j : Fin n₂, (O z j) ^ 2 = ∑ j : Fin n₂, z j ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, O.norm_map]
      have hinn : ∑ j : Fin n₂, u j * (O z j) = ∑ j : Fin n₂, (prefixVec hn x₁ j) * z j := by
        have hi := O.inner_map_map (prefixVec hn x₁) z
        rw [hOx, PiLp.inner_apply, PiLp.inner_apply] at hi
        simpa [mul_comm] using hi
      have h1 : ∑ j : Fin n₂, sic1EffGain h₂ P_bar * u j ^ 2 =
          ∑ j : Fin n₂, sic1EffGain h₂ P_bar * (prefixVec hn x₁ j) ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hn1]
      have h2 : ∑ j : Fin n₂, 2 * Real.sqrt (sic1EffGain h₂ P_bar) * u j * O z j =
          ∑ j : Fin n₂, 2 * Real.sqrt (sic1EffGain h₂ P_bar) * prefixVec hn x₁ j * z j := by
        have factor : ∀ (v w : EuclideanSpace ℝ (Fin n₂)),
            ∑ j : Fin n₂, 2 * Real.sqrt (sic1EffGain h₂ P_bar) * v j * w j =
              (2 * Real.sqrt (sic1EffGain h₂ P_bar)) * ∑ j : Fin n₂, v j * w j :=
          fun v w ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [factor u (O z), factor (prefixVec hn x₁) z, hinn]
      have h3 : ∑ j : Fin n₂, sic1EffGain h₂ P_bar * P₁ * (O z j) ^ 2 =
          ∑ j : Fin n₂, sic1EffGain h₂ P_bar * P₁ * z j ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hn2]
      rw [h1, h2, h3]
    have hmeas_sum_u : Measurable (fun z : EuclideanSpace ℝ (Fin n₂) ↦
        ∑ j : Fin n₂, awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u j)
          (Real.sqrt (sic1EffGain h₂ P_bar) * u j + z j)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_awgnSingleInfoDensity _ P₁ (u j)).comp
          ((measurable_const_add _).comp
            ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)))
    have hmeas_block : Measurable (fun y₂ : EuclideanSpace ℝ (Fin n₂) ↦
        infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
          (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂) := by
      have heq : (fun y₂ : EuclideanSpace ℝ (Fin n₂) ↦
          infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
            (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂) =
          fun y₂ ↦ ∑ j : Fin n₂,
            awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (prefixVec hn x₁ j) (y₂ j) := by
        ext y₂; exact blockAwgn_infoDensity_eq_sum n₂ hg₂.le hP₁.le (prefixVec hn x₁) y₂
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_awgnSingleInfoDensity _ P₁ (prefixVec hn x₁ j)).comp
          ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _))
    let μ_Pi : Measure (Fin n₂ → ℝ) := Measure.pi (fun _ : Fin n₂ ↦ gaussianReal 0 1)
    let Z : ℕ → (Fin n₂ → ℝ) → ℝ := fun j w ↦
      if hj : j < n₂ then
        awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u ⟨j, hj⟩)
          (Real.sqrt (sic1EffGain h₂ P_bar) * u ⟨j, hj⟩ + w ⟨j, hj⟩)
      else 0
    have hmeas_Z : ∀ j, Measurable (Z j) := fun j ↦ by
      dsimp only [Z]
      split_ifs with hj
      · exact (measurable_awgnSingleInfoDensity _ P₁ _).comp
          ((measurable_const_add _).comp (measurable_pi_apply (⟨j, hj⟩ : Fin n₂)))
      · exact measurable_const
    have hprob_eq :
        (p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id (prefixVec hn x₁)).real
          {y₂ | infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
            (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂ ≤ u_thr} =
        μ_Pi.real {w : Fin n₂ → ℝ | (∑ j ∈ Finset.range n₂, Z j w) ≤ u_thr} := by
      have h1 :
          (p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id (prefixVec hn x₁)).real
            {y₂ | infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
              (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂ ≤ u_thr} =
          (stdGaussian (EuclideanSpace ℝ (Fin n₂))).real
            {z | (∑ j : Fin n₂, awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u j)
              (Real.sqrt (sic1EffGain h₂ P_bar) * u j + z j)) ≤ u_thr} := by
        rw [hlaw, measureReal_def,
          Measure.map_apply (by fun_prop) (measurableSet_le hmeas_block measurable_const)]
        have hpre : (fun z : EuclideanSpace ℝ (Fin n₂) ↦
            WithLp.toLp 2 fun j : Fin n₂ ↦
              Real.sqrt (sic1EffGain h₂ P_bar) * prefixVec hn x₁ j + z j) ⁻¹'
            {y₂ | infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
              (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂ ≤ u_thr} =
            O ⁻¹' {z | (∑ j : Fin n₂, awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u j)
              (Real.sqrt (sic1EffGain h₂ P_bar) * u j + z j)) ≤ u_thr} := by
          ext z
          simp only [Set.mem_preimage, Set.mem_ofPred_eq,
            blockAwgn_infoDensity_eq_sum n₂ hg₂.le hP₁.le, hsum_inv z]
        rw [hpre, ← Measure.map_apply O.continuous.measurable
          (measurableSet_le hmeas_sum_u measurable_const), stdGaussian_map O, measureReal_def]
      rw [h1, ← map_pi_eq_stdGaussian, measureReal_def,
        Measure.map_apply (WithLp.measurable_toLp 2 _)
          (measurableSet_le hmeas_sum_u measurable_const), measureReal_def]
      congr 2
      refine Set.ext fun w ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hsum_eq : (∑ j : Fin n₂, awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u j)
          (Real.sqrt (sic1EffGain h₂ P_bar) * u j + w j)) =
          ∑ j ∈ Finset.range n₂, Z j w := by
        rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Z j w) n₂]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Z, j.isLt]
      rw [hsum_eq]
    have hindZ : iIndepFun ((Finset.range n₂).restrict Z) μ_Pi := by
      have hcoord : iIndepFun (fun i : Fin n₂ ↦ fun w : Fin n₂ → ℝ ↦ w i) μ_Pi :=
        iIndepFun_pi fun _ ↦ aemeasurable_id
      let emb : Finset.range n₂ ↪ Fin n₂ :=
        ⟨fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩, fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩
      have hsub := hcoord.precomp emb.injective
      have heq : (Finset.range n₂).restrict Z =
          fun j : Finset.range n₂ ↦
            (fun z : ℝ ↦
              awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u (emb j))
                (Real.sqrt (sic1EffGain h₂ P_bar) * u (emb j) + z)) ∘
              (fun w : Fin n₂ → ℝ ↦ w (emb j)) := by
        ext j w
        have hj : j.1 < n₂ := Finset.mem_range.mp j.2
        have hemb : emb j = ⟨j.1, hj⟩ := rfl
        change Z j.1 w = awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u (emb j))
          (Real.sqrt (sic1EffGain h₂ P_bar) * u (emb j) + w (emb j))
        rw [hemb]; simp [Z, hj]
      rw [heq]
      exact hsub.comp _ fun j ↦
        (measurable_awgnSingleInfoDensity _ P₁ _).comp (measurable_const_add _)
    have hmean_j : ∀ j (hj : j < n₂), ∫ w, Z j w ∂μ_Pi =
        gaussianCap (sic1EffGain h₂ P_bar * P₁) := fun j hj ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n₂ ↦ gaussianReal 0 1) ⟨j, hj⟩
      let f₁ : ℝ → ℝ := fun z ↦
        awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u ⟨j, hj⟩)
          (Real.sqrt (sic1EffGain h₂ P_bar) * u ⟨j, hj⟩ + z)
      have hcomp_eq : Z j = f₁ ∘ Function.eval ⟨j, hj⟩ := by ext w; simp [Z, hj, f₁]
      have hmap_int : ∫ z, f₁ z ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
          ∫ w, (f₁ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
        integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact ((measurable_awgnSingleInfoDensity _ P₁ _).comp
            (measurable_const_add _)).aestronglyMeasurable)
      rw [hcomp_eq, ← hmap_int, hmp.map_eq, awgnSingleInfoDensity_mean hg₂.le hP₁.le _,
        hu_sq ⟨j, hj⟩, sub_self, mul_zero, add_zero]
    have hvar_j : ∀ j (hj : j < n₂), ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi =
        shellDisp (sic1EffGain h₂ P_bar * P₁) := fun j hj ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n₂ ↦ gaussianReal 0 1) ⟨j, hj⟩
      rw [hmean_j j hj]
      let f₂ : ℝ → ℝ := fun z ↦
        (awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u ⟨j, hj⟩)
          (Real.sqrt (sic1EffGain h₂ P_bar) * u ⟨j, hj⟩ + z) -
          (∫ z', awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u ⟨j, hj⟩)
            (Real.sqrt (sic1EffGain h₂ P_bar) * u ⟨j, hj⟩ + z') ∂gaussianReal 0 1)) ^ 2
      have hcomp_eq : (fun w : Fin n₂ → ℝ ↦
          (Z j w - gaussianCap (sic1EffGain h₂ P_bar * P₁)) ^ 2) =
          f₂ ∘ Function.eval ⟨j, hj⟩ := by
        ext w
        simp only [f₂, Z, hj, ↓reduceDIte, Function.comp_apply, Function.eval,
          awgnSingleInfoDensity_mean hg₂.le hP₁.le, hu_sq ⟨j, hj⟩, sub_self, mul_zero, add_zero]
      have hmap_int : ∫ x, f₂ x ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
          ∫ w, (f₂ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
        integral_map hmp.measurable.aemeasurable
          (by
            rw [hmp.map_eq]
            exact (((measurable_awgnSingleInfoDensity _ P₁ _).comp
              (measurable_const_add _)).sub_const _).pow_const 2 |>.aestronglyMeasurable)
      rw [hcomp_eq, ← hmap_int, hmp.map_eq, awgnSingleInfoDensity_variance hg₂.le hP₁.le _,
        hu_sq ⟨j, hj⟩, shellDisp_def]
      field_simp [h1gP.ne']
      ring
    let C₃ : ℝ := 4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + sic1EffGain h₂ P_bar * P₁))) ^ 3 *
      (32 * (sic1EffGain h₂ P_bar * P₁) ^ ((3 : ℝ) / 2) +
        16 * (sic1EffGain h₂ P_bar) ^ 3 * P₁ ^ 3)
    have h3_j : ∀ j < n₂, Integrable (fun w ↦ |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3) μ_Pi ∧
        (∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) ≤ C₃ := fun j hj ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n₂ ↦ gaussianReal 0 1) ⟨j, hj⟩
      rw [hmean_j j hj]
      let g₁ : ℝ → ℝ := fun z ↦
        |awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u ⟨j, hj⟩)
          (Real.sqrt (sic1EffGain h₂ P_bar) * u ⟨j, hj⟩ + z) -
          (∫ z', awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (u ⟨j, hj⟩)
            (Real.sqrt (sic1EffGain h₂ P_bar) * u ⟨j, hj⟩ + z') ∂gaussianReal 0 1)| ^ 3
      have hg₁_int : Integrable g₁ (gaussianReal 0 1) :=
        integrable_awgnSingleInfoDensity_centered_cube hg₂.le hP₁.le hP₁.le (hu_sq ⟨j, hj⟩).le
      have hcomp_eq : (fun w : Fin n₂ → ℝ ↦
          |Z j w - gaussianCap (sic1EffGain h₂ P_bar * P₁)| ^ 3) =
          g₁ ∘ Function.eval ⟨j, hj⟩ := by
        ext w
        simp only [g₁, Z, hj, ↓reduceDIte, Function.comp_apply, Function.eval,
          awgnSingleInfoDensity_mean hg₂.le hP₁.le, hu_sq ⟨j, hj⟩, sub_self, mul_zero, add_zero]
      have hmap_int : ∫ x, g₁ x ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
          ∫ w, (g₁ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
        integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hg₁_int.aestronglyMeasurable)
      refine ⟨?_, ?_⟩
      · rw [hcomp_eq]; exact hmp.integrable_comp_of_integrable hg₁_int
      · rw [hcomp_eq, ← hmap_int, hmp.map_eq]
        exact awgnSingleInfoDensity_third_moment_le hg₂.le hP₁.le hP₁.le (hu_sq ⟨j, hj⟩).le
    have hμ_eq : (∑ j ∈ Finset.range n₂, ∫ w, Z j w ∂μ_Pi) =
        (n₂ : ℝ) * gaussianCap (sic1EffGain h₂ P_bar * P₁) := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [fun j : Fin n₂ ↦ hmean_j j.1 j.2]
      simp
    have hV_eq : (∑ j ∈ Finset.range n₂, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi) =
        (n₂ : ℝ) * shellDisp (sic1EffGain h₂ P_bar * P₁) := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [fun j : Fin n₂ ↦ hvar_j j.1 j.2]
      simp
    have hV_pos' : 0 < ∑ j ∈ Finset.range n₂, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi := by
      rw [hV_eq]; exact mul_pos hn₂_pos hV_pos
    have hBE := berryEsseen_sum_le_bounds Z (fun j _ ↦ hmeas_Z j)
      hindZ (fun j hj ↦ (h3_j j hj).1) hV_pos' u_thr
    have hBE_rhs :
        27 * (∑ j ∈ Finset.range n₂, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) /
          (Real.sqrt (∑ j ∈ Finset.range n₂,
            ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3 ≤
        sic1OutageConst h₂ P_bar P₁ / Real.sqrt n₂ := by
      have hsum3 : (∑ j ∈ Finset.range n₂, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) ≤
          (n₂ : ℝ) * C₃ := by
        calc ∑ j ∈ Finset.range n₂, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi
            ≤ ∑ _j ∈ Finset.range n₂, C₃ := Finset.sum_le_sum fun j hj ↦
              (h3_j j (Finset.mem_range.mp hj)).2
          _ = (n₂ : ℝ) * C₃ := by simp
      have hden_eq : (Real.sqrt ((n₂ : ℝ) * shellDisp (sic1EffGain h₂ P_bar * P₁))) ^ 3 =
          ((n₂ : ℝ) * Real.sqrt n₂) *
            (Real.sqrt (shellDisp (sic1EffGain h₂ P_bar * P₁))) ^ 3 := by
        rw [Real.sqrt_mul hn₂_pos.le, mul_pow,
          show (Real.sqrt n₂) ^ 3 = (n₂ : ℝ) * Real.sqrt n₂ by
            rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hn₂_pos.le]]
      rw [hV_eq]
      calc 27 * (∑ j ∈ Finset.range n₂, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) /
            (Real.sqrt ((n₂ : ℝ) * shellDisp (sic1EffGain h₂ P_bar * P₁))) ^ 3
          ≤ 27 * ((n₂ : ℝ) * C₃) /
              (Real.sqrt ((n₂ : ℝ) * shellDisp (sic1EffGain h₂ P_bar * P₁))) ^ 3 := by gcongr
        _ = sic1OutageConst h₂ P_bar P₁ / Real.sqrt n₂ := by
            rw [hden_eq]; dsimp only [sic1OutageConst, C₃]
            field_simp [hn₂_pos.ne', (Real.sqrt_pos.mpr hn₂_pos).ne',
              (Real.sqrt_pos.mpr hV_pos).ne']
    rw [hprob_eq]
    have hle := hBE.trans hBE_rhs
    rwa [hμ_eq, hV_eq] at hle
  refine ⟨hV_pos, ?_, ?_⟩
  · have h1 := (abs_sub_le_iff.mp (hCDF (Real.logb 2 γ))).1
    linarith
  · have : IsProbabilityMeasure
        (p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id (prefixVec hn x₁)) :=
      inferInstance
    have : IsProbabilityMeasure (blockAwgnRefMeasure n₂ (sic1EffGain h₂ P_bar) P₁) :=
      inferInstance
    have hmeas_block : Measurable (fun y₂ : EuclideanSpace ℝ (Fin n₂) ↦
        infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
          (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂) := by
      have heq : (fun y₂ : EuclideanSpace ℝ (Fin n₂) ↦
          infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
            (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂) =
          fun y₂ ↦ ∑ j : Fin n₂,
            awgnSingleInfoDensity (sic1EffGain h₂ P_bar) P₁ (prefixVec hn x₁ j) (y₂ j) := by
        ext y₂; exact blockAwgn_infoDensity_eq_sum n₂ hg₂.le hP₁.le (prefixVec hn x₁) y₂
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_awgnSingleInfoDensity _ P₁ (prefixVec hn x₁ j)).comp
          ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _))
    have hv_ne : Real.toNNReal (1 + sic1EffGain h₂ P_bar * P₁) ≠ 0 :=
      (Real.toNNReal_pos.mpr h1gP).ne'
    have hE_meas : MeasurableSet
        {y₂ : EuclideanSpace ℝ (Fin n₂) | Real.logb 2 γ <
          infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
            (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂} :=
      measurableSet_lt measurable_const hmeas_block
    have hQ_eq : (blockAwgnRefMeasure n₂ (sic1EffGain h₂ P_bar) P₁).real
        {y₂ | Real.logb 2 γ < infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
          (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂} =
        ∫ y₂ in {y₂ | Real.logb 2 γ < infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
          (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂},
          (2 : ℝ) ^ (-infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
            (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂)
          ∂(p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id (prefixVec hn x₁)) := by
      symm
      exact setIntegral_two_rpow_neg_infoDensityBase2
        (p := blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
        (q := blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁)
        (fun x' ↦ Finset.measurable_prod Finset.univ fun j _ ↦
          (measurable_gaussianPDFReal _ _).comp
            ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)))
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (measurable_gaussianPDFReal _ _).comp
            ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)))
        (fun x' y₂ ↦ Finset.prod_pos fun j _ ↦ gaussianPDFReal_pos _ _ _ one_ne_zero)
        (fun y₂ ↦ Finset.prod_pos fun j _ ↦ gaussianPDFReal_pos _ _ _ hv_ne)
        (p2pChannelKernel_awgn_eq_withDensity n₂ (sic1EffGain h₂ P_bar))
        (blockAwgnRefMeasure_eq_withDensity n₂ hg₂.le hP₁.le)
        (prefixVec hn x₁) hE_meas
    let μ := (n₂ : ℝ) * gaussianCap (sic1EffGain h₂ P_bar * P₁)
    let V := (n₂ : ℝ) * shellDisp (sic1EffGain h₂ P_bar * P₁)
    have hCDF' : ∀ u_thr : ℝ,
        |(p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id (prefixVec hn x₁)).real
            {y₂ | infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
              (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂ ≤ u_thr} -
          (1 - gaussianQ ((u_thr - μ) / Real.sqrt V))| ≤
        sic1OutageConst h₂ P_bar P₁ / Real.sqrt n₂ := fun u_thr ↦ by
      have hsym : 1 - gaussianQ ((u_thr - μ) / Real.sqrt V) =
          gaussianQ ((μ - u_thr) / Real.sqrt V) := by
        rw [show (u_thr - μ) / Real.sqrt V = -((μ - u_thr) / Real.sqrt V) by ring, gaussianQ_neg]
        ring
      rw [hsym]
      exact hCDF u_thr
    have hBE_tail := berryEsseen_exponential_tail_bound
      (P := p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id (prefixVec hn x₁))
      hmeas_block (Real.sqrt_pos.mpr (mul_pos hn₂_pos hV_pos))
      (div_nonneg (sic1OutageConst_nonneg hh₂.le hP hP₁.le) (Real.sqrt_nonneg _))
      hCDF' (Real.logb 2 γ)
    have hrpow_t : (2 : ℝ) ^ (-Real.logb 2 γ) = 1 / γ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hγ, one_div]
    have hsqrt_V : Real.sqrt V = Real.sqrt n₂ * Real.sqrt (shellDisp (sic1EffGain h₂ P_bar * P₁)) :=
      Real.sqrt_mul hn₂_pos.le _
    rw [hQ_eq]
    calc ∫ y₂ in {y₂ | Real.logb 2 γ <
            infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
              (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂},
            (2 : ℝ) ^ (-infoDensityBase2 (blockAwgnDensity n₂ (sic1EffGain h₂ P_bar))
              (blockAwgnRefDensity n₂ (sic1EffGain h₂ P_bar) P₁) (prefixVec hn x₁) y₂)
            ∂(p2pChannelKernel (awgnSingleKernel (sic1EffGain h₂ P_bar)) id (prefixVec hn x₁))
        ≤ (2 : ℝ) ^ (-Real.logb 2 γ) *
            (2 / (Real.sqrt (2 * Real.pi) * Real.sqrt V) +
              4 * (sic1OutageConst h₂ P_bar P₁ / Real.sqrt n₂)) := hBE_tail
      _ = sic1ConfusionConst h₂ P_bar P₁ / (γ * Real.sqrt n₂) := by
          rw [hrpow_t, hsqrt_V]
          dsimp only [sic1ConfusionConst]
          field_simp [hγ.ne', (Real.sqrt_pos.mpr hn₂_pos).ne',
            (Real.sqrt_pos.mpr hV_pos).ne', Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)]

end Papers.arxiv_2202_02110
