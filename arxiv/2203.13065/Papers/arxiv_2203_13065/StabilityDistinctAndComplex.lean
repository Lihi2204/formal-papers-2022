module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam stability for differential systems with $2\times 2$ constant coefficient matrix",
   arXiv:2203.13065, https://arxiv.org/abs/2203.13065. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2203_13065.StabilityRealDistinct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hyers-Ulam Stability for Distinct Nonzero Real Eigenvalues and Complex Eigenvalues

Proofs of Theorem 3.2 (all distinct nonzero real eigenvalues $\lambda_1 > \lambda_2$,
$\lambda_1, \lambda_2 \ne 0$, via spectral projector decomposition) and Theorem 3.3
($\lambda = \alpha \pm i\beta$ with $\alpha \ne 0$, $\beta > 0$) of `arXiv:2203.13065`.

## Main declarations

- `Papers.«arxiv-2203.13065».isHUSWithConstant_distinct_opposite_sign`: sharper rowwise-max
  bound in Theorem 3.2 when $\lambda_1 > 0 > \lambda_2$.
- `Papers.«arxiv-2203.13065».isHUSWithConstant_distinct_nonzero_real`: Theorem 3.2 for all
  distinct nonzero real eigenvalues $\lambda_1 > \lambda_2$ ($\lambda_1, \lambda_2 \ne 0$).
- `Papers.«arxiv-2203.13065».isHUSWithConstant_complex`: Theorem 3.3 for complex conjugate
  eigenvalues $\alpha \pm i\beta$ with $\alpha \ne 0$ and $\beta > 0$.

## Source correspondence

- `main.tex` (`arXiv:2203.13065`):
  Theorem `\ref{thm-distinct-Nonzero}` and Theorem `\ref{thm-complex}`.
-/

public section

namespace Papers.arxiv_2203_13065

open MeasureTheory Filter Set

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Spectral projector semigroup laws for distinct eigenvalues $l_1 \ne l_2$:
$e^{tA} A_1 = e^{l_1 t} A_1$ and $e^{tA} A_2 = e^{l_2 t} A_2$. -/
private lemma exp_smul_mul_proj_distinct {a b c l₁ l₂ : ℝ} (hne : l₁ ≠ l₂)
    (hbc : b * c = (l₁ - a) * (a - l₂)) (t : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, l₁ + l₂ - a]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / (l₁ - l₂)) • !![a - l₂, b; c, l₁ - a]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / (l₁ - l₂)) • !![l₁ - a, -b; -c, a - l₂]
    NormedSpace.exp (t • A) * A₁ = Real.exp (l₁ * t) • A₁ ∧
      NormedSpace.exp (t • A) * A₂ = Real.exp (l₂ * t) • A₂ := by
  intro A A₁ A₂
  have hsub : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hne
  have hexp : NormedSpace.exp (t • A) =
      Real.exp (l₁ * t) • A₁ + Real.exp (l₂ * t) • A₂ :=
    exp_smul_distinct_real_split hne hbc t
  have h11 : A₁ * A₁ = A₁ := by
    have hscale : ((l₁ - l₂) ^ 2) • (A₁ * A₁) = ((l₁ - l₂) ^ 2) • A₁ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A₁] <;> field_simp [hsub] <;>
        simp only [hsub, or_false] <;> grind
    exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℝ) (pow_ne_zero 2 hsub) hscale
  have h12 : A₁ * A₂ = 0 := by
    have hscale : ((l₁ - l₂) ^ 2) • (A₁ * A₂) =
        ((l₁ - l₂) ^ 2) • (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A₁, A₂] <;> field_simp [hsub] <;>
        simp only [hsub, false_or] <;> grind
    exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℝ) (pow_ne_zero 2 hsub) hscale
  have h21 : A₂ * A₁ = 0 := by
    have hscale : ((l₁ - l₂) ^ 2) • (A₂ * A₁) =
        ((l₁ - l₂) ^ 2) • (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A₁, A₂] <;> field_simp [hsub] <;>
        simp only [hsub, false_or] <;> grind
    exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℝ) (pow_ne_zero 2 hsub) hscale
  have h22 : A₂ * A₂ = A₂ := by
    have hscale : ((l₁ - l₂) ^ 2) • (A₂ * A₂) = ((l₁ - l₂) ^ 2) • A₂ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A₂] <;> field_simp [hsub] <;> grind
    exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℝ) (pow_ne_zero 2 hsub) hscale
  constructor
  · rw [hexp, add_mul, smul_mul_assoc (Real.exp (l₁ * t)), smul_mul_assoc (Real.exp (l₂ * t)),
      h11, h21, smul_zero, add_zero]
  · rw [hexp, add_mul, smul_mul_assoc (Real.exp (l₁ * t)), smul_mul_assoc (Real.exp (l₂ * t)),
      h12, h22, smul_zero, zero_add]

/-- Theorem 3.2 (distinct nonzero real eigenvalues of opposite signs $\lambda_1 > 0 > \lambda_2$):
$\mathbf{x}'(t) = A\mathbf{x}(t)$ is Hyers-Ulam stable on $\mathbb{R}$ with constant
$K = \frac{1}{\lambda_1 - \lambda_2}\max\left\{\frac{|a-\lambda_2|+|b|}{\lambda_1} +
\frac{|\lambda_1-a|+|b|}{-\lambda_2},\;
\frac{|c|+|\lambda_1-a|}{\lambda_1} + \frac{|c|+|a-\lambda_2|}{-\lambda_2}\right\}$. -/
theorem isHUSWithConstant_distinct_opposite_sign {a b c l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : l₂ < 0)
    (hbc : b * c = (l₁ - a) * (a - l₂)) :
    IsHUSWithConstant !![a, b; c, l₁ + l₂ - a]
      ((1 / (l₁ - l₂)) *
        max ((|a - l₂| + |b|) / l₁ + (|l₁ - a| + |b|) / (-l₂))
          ((|c| + |l₁ - a|) / l₁ + (|c| + |a - l₂|) / (-l₂))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, l₁ + l₂ - a]
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / (l₁ - l₂)) • !![a - l₂, b; c, l₁ - a]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / (l₁ - l₂)) • !![l₁ - a, -b; -c, a - l₂]
  have hne : l₁ ≠ l₂ := (hl₂.trans hl₁).ne'
  have hsub_pos : 0 < l₁ - l₂ := sub_pos.mpr (hl₂.trans hl₁)
  rw [isHUSWithConstant_def]
  intro ε hε φ hφ
  rw [isPerturbedSolution_def] at hφ
  obtain ⟨hdiff, hbound⟩ := hφ
  let q : ℝ → (Fin 2 → ℝ) := fun s ↦ deriv φ s - A.mulVec (φ s)
  let f₁ : ℝ → (Fin 2 → ℝ) := fun s ↦ Real.exp (-l₁ * s) • (A₁.mulVec (q s))
  let f₂ : ℝ → (Fin 2 → ℝ) := fun s ↦ Real.exp (-l₂ * s) • (A₂.mulVec (q s))
  have hq_meas : Measurable q :=
    (measurable_deriv φ).sub
      ((Matrix.mulVecLin A).toContinuousLinearMap.continuous.measurable.comp
        hdiff.continuous.measurable)
  have hf₁_meas : Measurable f₁ :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).smul
      ((Matrix.mulVecLin A₁).toContinuousLinearMap.continuous.measurable.comp hq_meas)
  have hf₂_meas : Measurable f₂ :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).smul
      ((Matrix.mulVecLin A₂).toContinuousLinearMap.continuous.measurable.comp hq_meas)
  have hf₁_int : ∀ u : ℝ, IntegrableOn f₁ (Ioi u) := by
    intro u
    have hdom : IntegrableOn (fun s : ℝ ↦ (‖A₁‖ * ε) * Real.exp ((-l₁) * s)) (Ioi u) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hl₁) u).const_mul (‖A₁‖ * ε)
    refine hdom.mono' hf₁_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    calc
      ‖f₁ s‖ = Real.exp (-l₁ * s) * ‖A₁.mulVec (q s)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp (-l₁ * s) * (‖A₁‖ * ‖q s‖) :=
        mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (Real.exp_nonneg _)
      _ ≤ Real.exp (-l₁ * s) * (‖A₁‖ * ε) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hbound s) (norm_nonneg _)) (Real.exp_nonneg _)
      _ = (‖A₁‖ * ε) * Real.exp ((-l₁) * s) := by ring
  have hf₂_int : ∀ u : ℝ, IntegrableOn f₂ (Iic u) := by
    intro u
    have hdom : IntegrableOn (fun s : ℝ ↦ (‖A₂‖ * ε) * Real.exp ((-l₂) * s)) (Iic u) :=
      (integrableOn_exp_mul_Iic (neg_pos.mpr hl₂) u).const_mul (‖A₂‖ * ε)
    refine hdom.mono' hf₂_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s _
    calc
      ‖f₂ s‖ = Real.exp (-l₂ * s) * ‖A₂.mulVec (q s)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp (-l₂ * s) * (‖A₂‖ * ‖q s‖) :=
        mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (Real.exp_nonneg _)
      _ ≤ Real.exp (-l₂ * s) * (‖A₂‖ * ε) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hbound s) (norm_nonneg _)) (Real.exp_nonneg _)
      _ = (‖A₂‖ * ε) * Real.exp ((-l₂) * s) := by ring
  let x₀ : Fin 2 → ℝ :=
    φ 0 + (∫ s in Ioi (0 : ℝ), f₁ s) - (∫ s in Iic (0 : ℝ), f₂ s)
  refine ⟨fun t ↦ (NormedSpace.exp (t • A)).mulVec x₀, exp_smul_isSystemSolution A x₀, ?_⟩
  intro t
  let g₁ : ℝ → (Fin 2 → ℝ) := fun s ↦ Real.exp (l₁ * (t - s)) • (A₁.mulVec (q s))
  let g₂ : ℝ → (Fin 2 → ℝ) := fun s ↦ Real.exp (l₂ * (t - s)) • (A₂.mulVec (q s))
  have hg₁_eq : g₁ = fun s ↦ Real.exp (l₁ * t) • f₁ s := by
    funext s
    dsimp [g₁, f₁]
    rw [smul_smul, ← Real.exp_add]
    congr 2; ring
  have hg₂_eq : g₂ = fun s ↦ Real.exp (l₂ * t) • f₂ s := by
    funext s
    dsimp [g₂, f₂]
    rw [smul_smul, ← Real.exp_add]
    congr 2; ring
  have hg₁_int : ∀ u : ℝ, IntegrableOn g₁ (Ioi u) := fun u ↦ by
    rw [hg₁_eq]; exact (hf₁_int u).smul (Real.exp (l₁ * t))
  have hg₂_int : ∀ u : ℝ, IntegrableOn g₂ (Iic u) := fun u ↦ by
    rw [hg₂_eq]; exact (hf₂_int u).smul (Real.exp (l₂ * t))
  have hproj := exp_smul_mul_proj_distinct hne hbc t
  have hExp1 : (NormedSpace.exp (t • A)).mulVec (∫ s in Ioi (0 : ℝ), f₁ s) =
      ∫ s in Ioi (0 : ℝ), g₁ s := by
    have hlin :=
      ((Matrix.mulVecLin (NormedSpace.exp (t • A))).toContinuousLinearMap.integral_comp_comm
        (hf₁_int 0)).symm
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at hlin
    rw [hlin, hg₁_eq]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp [f₁]
    have h1 : (NormedSpace.exp (t • A)).mulVec (A₁.mulVec (q s)) =
        (NormedSpace.exp (t • A) * A₁).mulVec (q s) :=
      Matrix.mulVec_mulVec (q s) (NormedSpace.exp (t • A)) A₁
    rw [Matrix.mulVec_smul, h1, hproj.1, Matrix.smul_mulVec, smul_comm]
  have hExp2 : (NormedSpace.exp (t • A)).mulVec (∫ s in Iic (0 : ℝ), f₂ s) =
      ∫ s in Iic (0 : ℝ), g₂ s := by
    have hlin :=
      ((Matrix.mulVecLin (NormedSpace.exp (t • A))).toContinuousLinearMap.integral_comp_comm
        (hf₂_int 0)).symm
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at hlin
    rw [hlin, hg₂_eq]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    dsimp [f₂]
    have h2 : (NormedSpace.exp (t • A)).mulVec (A₂.mulVec (q s)) =
        (NormedSpace.exp (t • A) * A₂).mulVec (q s) :=
      Matrix.mulVec_mulVec (q s) (NormedSpace.exp (t • A)) A₂
    rw [Matrix.mulVec_smul, h2, hproj.2, Matrix.smul_mulVec, smul_comm]
  have hvop_split : (∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).mulVec (q s)) =
      (∫ s in (0 : ℝ)..t, g₁ s) + (∫ s in (0 : ℝ)..t, g₂ s) := by
    have hfun : (fun s : ℝ ↦ (NormedSpace.exp ((t - s) • A)).mulVec (q s)) =
        fun s ↦ g₁ s + g₂ s := by
      funext s
      change (NormedSpace.exp ((t - s) • !![a, b; c, l₁ + l₂ - a])).mulVec (q s) =
        Real.exp (l₁ * (t - s)) • ((1 / (l₁ - l₂)) • !![a - l₂, b; c, l₁ - a]).mulVec (q s) +
          Real.exp (l₂ * (t - s)) • ((1 / (l₁ - l₂)) • !![l₁ - a, -b; -c, a - l₂]).mulVec (q s)
      rw [exp_smul_distinct_real_split hne hbc (t - s)]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hfun]
    have hi1 : IntervalIntegrable g₁ volume 0 t := by
      rcases le_total 0 t with h0t | ht0
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h0t).mpr
          ((hg₁_int 0).mono_set Ioc_subset_Ioi_self)
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr
          ((hg₁_int t).mono_set Ioc_subset_Ioi_self)).symm
    have hi2 : IntervalIntegrable g₂ volume 0 t := by
      rcases le_total 0 t with h0t | ht0
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h0t).mpr
          ((hg₂_int t).mono_set fun _ hx ↦ hx.2)
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr
          ((hg₂_int 0).mono_set fun _ hx ↦ hx.2)).symm
    exact intervalIntegral.integral_add hi1 hi2
  have hsplit1 : (∫ s in Ioi (0 : ℝ), g₁ s) =
      (∫ s in (0 : ℝ)..t, g₁ s) + (∫ s in Ioi t, g₁ s) := by
    rcases le_total 0 t with h0t | ht0
    · rw [intervalIntegral.integral_of_le h0t, ← setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi ((hg₁_int 0).mono_set Ioc_subset_Ioi_self) (hg₁_int t),
        Ioc_union_Ioi_eq_Ioi h0t]
    · have hunion : (∫ s in Ioc t 0, g₁ s) + (∫ s in Ioi 0, g₁ s) = ∫ s in Ioi t, g₁ s := by
        rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((hg₁_int t).mono_set Ioc_subset_Ioi_self) (hg₁_int 0), Ioc_union_Ioi_eq_Ioi ht0]
      rw [intervalIntegral.integral_of_ge ht0, ← hunion]
      abel
  have hsplit2 : (∫ s in Iic t, g₂ s) =
      (∫ s in Iic (0 : ℝ), g₂ s) + (∫ s in (0 : ℝ)..t, g₂ s) := by
    have hdisj : ∀ u v : ℝ, Disjoint (Iic u) (Ioc u v) := fun u _ ↦
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1 hx2.1
    rcases le_total 0 t with h0t | ht0
    · rw [intervalIntegral.integral_of_le h0t, ← setIntegral_union (hdisj 0 t)
        measurableSet_Ioc (hg₂_int 0) ((hg₂_int t).mono_set fun _ hx ↦ hx.2),
        Iic_union_Ioc_eq_Iic h0t]
    · have hunion : (∫ s in Ioc t 0, g₂ s) + (∫ s in Iic t, g₂ s) = ∫ s in Iic 0, g₂ s := by
        rw [add_comm, ← setIntegral_union (hdisj t 0) measurableSet_Ioc
          (hg₂_int t) ((hg₂_int 0).mono_set fun _ hx ↦ hx.2), Iic_union_Ioc_eq_Iic ht0]
      rw [intervalIntegral.integral_of_ge ht0, ← hunion]
      abel
  have hdiff_eq : φ t - (NormedSpace.exp (t • A)).mulVec x₀ =
      (∫ s in Iic t, g₂ s) - (∫ s in Ioi t, g₁ s) := by
    have hvop := variation_of_parameters ((isPerturbedSolution_def A ε φ).mpr ⟨hdiff, hbound⟩) t
    have hx0_mul : (NormedSpace.exp (t • A)).mulVec x₀ =
        (NormedSpace.exp (t • A)).mulVec (φ 0) + (∫ s in Ioi (0 : ℝ), g₁ s) -
          (∫ s in Iic (0 : ℝ), g₂ s) := by
      dsimp [x₀]
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, hExp1, hExp2]
    rw [hvop, hvop_split, hx0_mul, hsplit1, hsplit2]
    abel
  have hq0 : ∀ s : ℝ, |q s 0| ≤ ε := fun s ↦ by
    have := hbound s; rw [norm_vec2_eq] at this; exact le_trans (le_max_left _ _) this
  have hq1 : ∀ s : ℝ, |q s 1| ≤ ε := fun s ↦ by
    have := hbound s; rw [norm_vec2_eq] at this; exact le_trans (le_max_right _ _) this
  have hbound_row : ∀ i : Fin 2,
      |(∫ s in Iic t, g₂ s) i - (∫ s in Ioi t, g₁ s) i| ≤
        (1 / (l₁ - l₂)) *
          ((|A₁ i 0 * (l₁ - l₂)| + |A₁ i 1 * (l₁ - l₂)|) / l₁ +
           (|A₂ i 0 * (l₁ - l₂)| + |A₂ i 1 * (l₁ - l₂)|) / (-l₂)) * ε := by
    intro i
    have hcomp1 : (∫ s in Ioi t, g₁ s) i = ∫ s in Ioi t, g₁ s i :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).integral_comp_comm
        (hg₁_int t)).symm
    have hcomp2 : (∫ s in Iic t, g₂ s) i = ∫ s in Iic t, g₂ s i :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).integral_comp_comm
        (hg₂_int t)).symm
    rw [hcomp1, hcomp2]
    have h1_int : ∫ s in Ioi t, |g₁ s i| ≤
        (1 / (l₁ - l₂)) * ((|A₁ i 0 * (l₁ - l₂)| + |A₁ i 1 * (l₁ - l₂)|) / l₁) * ε := by
      have hdom1 : IntegrableOn (fun s : ℝ ↦
          ((1 / (l₁ - l₂)) * (|A₁ i 0 * (l₁ - l₂)| + |A₁ i 1 * (l₁ - l₂)|) * ε) *
            Real.exp (l₁ * (t - s))) (Ioi t) :=
        (integrableOn_exp_sub_Ioi hl₁ t).const_mul _
      calc
        ∫ s in Ioi t, |g₁ s i|
          ≤ ∫ s in Ioi t,
              ((1 / (l₁ - l₂)) * (|A₁ i 0 * (l₁ - l₂)| + |A₁ i 1 * (l₁ - l₂)|) * ε) *
                Real.exp (l₁ * (t - s)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun s ↦ abs_nonneg _) hdom1 ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
            simp only [g₁, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
            have hA10 : A₁ i 0 = (1 / (l₁ - l₂)) * (A₁ i 0 * (l₁ - l₂)) := by
              field_simp [hsub_pos.ne']
            have hA11 : A₁ i 1 = (1 / (l₁ - l₂)) * (A₁ i 1 * (l₁ - l₂)) := by
              field_simp [hsub_pos.ne']
            have h10_abs : |A₁ i 0| = (1 / (l₁ - l₂)) * |A₁ i 0 * (l₁ - l₂)| := by
              conv_lhs => rw [hA10]
              rw [abs_mul, abs_of_pos (one_div_pos.mpr hsub_pos)]
            have h11_abs : |A₁ i 1| = (1 / (l₁ - l₂)) * |A₁ i 1 * (l₁ - l₂)| := by
              conv_lhs => rw [hA11]
              rw [abs_mul, abs_of_pos (one_div_pos.mpr hsub_pos)]
            calc
              |Real.exp (l₁ * (t - s)) * (A₁ i 0 * q s 0 + A₁ i 1 * q s 1)|
                = Real.exp (l₁ * (t - s)) * |A₁ i 0 * q s 0 + A₁ i 1 * q s 1| := by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              _ ≤ Real.exp (l₁ * (t - s)) * (|A₁ i 0| * |q s 0| + |A₁ i 1| * |q s 1|) := by
                  gcongr
                  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
              _ ≤ Real.exp (l₁ * (t - s)) * (|A₁ i 0| * ε + |A₁ i 1| * ε) := by
                  have := hq0 s; have := hq1 s; gcongr
              _ = ((1 / (l₁ - l₂)) * (|A₁ i 0 * (l₁ - l₂)| + |A₁ i 1 * (l₁ - l₂)|) * ε) *
                    Real.exp (l₁ * (t - s)) := by
                  rw [h10_abs, h11_abs]
                  ring
        _ = (1 / (l₁ - l₂)) * ((|A₁ i 0 * (l₁ - l₂)| + |A₁ i 1 * (l₁ - l₂)|) / l₁) * ε := by
            rw [integral_const_mul, integral_exp_sub_Ioi hl₁ t]; ring
    have h2_int : ∫ s in Iic t, |g₂ s i| ≤
        (1 / (l₁ - l₂)) * ((|A₂ i 0 * (l₁ - l₂)| + |A₂ i 1 * (l₁ - l₂)|) / (-l₂)) * ε := by
      have hdom2 : IntegrableOn (fun s : ℝ ↦
          ((1 / (l₁ - l₂)) * (|A₂ i 0 * (l₁ - l₂)| + |A₂ i 1 * (l₁ - l₂)|) * ε) *
            Real.exp (l₂ * (t - s))) (Iic t) :=
        (integrableOn_exp_sub_Iic hl₂ t).const_mul _
      calc
        ∫ s in Iic t, |g₂ s i|
          ≤ ∫ s in Iic t,
              ((1 / (l₁ - l₂)) * (|A₂ i 0 * (l₁ - l₂)| + |A₂ i 1 * (l₁ - l₂)|) * ε) *
                Real.exp (l₂ * (t - s)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun s ↦ abs_nonneg _) hdom2 ?_
            filter_upwards [ae_restrict_mem measurableSet_Iic] with s _
            simp only [g₂, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
            have hA20 : A₂ i 0 = (1 / (l₁ - l₂)) * (A₂ i 0 * (l₁ - l₂)) := by
              field_simp [hsub_pos.ne']
            have hA21 : A₂ i 1 = (1 / (l₁ - l₂)) * (A₂ i 1 * (l₁ - l₂)) := by
              field_simp [hsub_pos.ne']
            have h20_abs : |A₂ i 0| = (1 / (l₁ - l₂)) * |A₂ i 0 * (l₁ - l₂)| := by
              conv_lhs => rw [hA20]
              rw [abs_mul, abs_of_pos (one_div_pos.mpr hsub_pos)]
            have h21_abs : |A₂ i 1| = (1 / (l₁ - l₂)) * |A₂ i 1 * (l₁ - l₂)| := by
              conv_lhs => rw [hA21]
              rw [abs_mul, abs_of_pos (one_div_pos.mpr hsub_pos)]
            calc
              |Real.exp (l₂ * (t - s)) * (A₂ i 0 * q s 0 + A₂ i 1 * q s 1)|
                = Real.exp (l₂ * (t - s)) * |A₂ i 0 * q s 0 + A₂ i 1 * q s 1| := by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              _ ≤ Real.exp (l₂ * (t - s)) * (|A₂ i 0| * |q s 0| + |A₂ i 1| * |q s 1|) := by
                  gcongr
                  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
              _ ≤ Real.exp (l₂ * (t - s)) * (|A₂ i 0| * ε + |A₂ i 1| * ε) := by
                  have := hq0 s; have := hq1 s; gcongr
              _ = ((1 / (l₁ - l₂)) * (|A₂ i 0 * (l₁ - l₂)| + |A₂ i 1 * (l₁ - l₂)|) * ε) *
                    Real.exp (l₂ * (t - s)) := by
                  rw [h20_abs, h21_abs]
                  ring
        _ = (1 / (l₁ - l₂)) * ((|A₂ i 0 * (l₁ - l₂)| + |A₂ i 1 * (l₁ - l₂)|) / (-l₂)) * ε := by
            rw [integral_const_mul, integral_exp_sub_Iic hl₂ t]; ring
    calc
      |(∫ s in Iic t, g₂ s i) - (∫ s in Ioi t, g₁ s i)|
        ≤ |∫ s in Iic t, g₂ s i| + |∫ s in Ioi t, g₁ s i| := abs_sub _ _
      _ ≤ (∫ s in Iic t, |g₂ s i|) + (∫ s in Ioi t, |g₁ s i|) :=
        add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
      _ ≤ (1 / (l₁ - l₂)) * ((|A₂ i 0 * (l₁ - l₂)| + |A₂ i 1 * (l₁ - l₂)|) / (-l₂)) * ε +
            (1 / (l₁ - l₂)) * ((|A₁ i 0 * (l₁ - l₂)| + |A₁ i 1 * (l₁ - l₂)|) / l₁) * ε :=
        add_le_add h2_int h1_int
      _ = (1 / (l₁ - l₂)) *
            ((|A₁ i 0 * (l₁ - l₂)| + |A₁ i 1 * (l₁ - l₂)|) / l₁ +
             (|A₂ i 0 * (l₁ - l₂)| + |A₂ i 1 * (l₁ - l₂)|) / (-l₂)) * ε := by ring
  rw [hdiff_eq, norm_vec2_eq]
  refine max_le ?_ ?_
  · have hb0 := hbound_row 0
    have h00 : A₁ 0 0 * (l₁ - l₂) = a - l₂ := by
      simp [A₁]; field_simp [hsub_pos.ne']
    have h01 : A₁ 0 1 * (l₁ - l₂) = b := by
      simp [A₁]; field_simp [hsub_pos.ne']
    have h20 : A₂ 0 0 * (l₁ - l₂) = l₁ - a := by
      simp [A₂]; field_simp [hsub_pos.ne']
    have h21 : A₂ 0 1 * (l₁ - l₂) = -b := by
      simp [A₂]; field_simp [hsub_pos.ne']
    rw [h00, h01, h20, h21, abs_neg] at hb0
    exact hb0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (one_div_nonneg.mpr hsub_pos.le)) hε.le)
  · have hb1 := hbound_row 1
    have h10 : A₁ 1 0 * (l₁ - l₂) = c := by
      simp [A₁]; field_simp [hsub_pos.ne']
    have h11 : A₁ 1 1 * (l₁ - l₂) = l₁ - a := by
      simp [A₁]; field_simp [hsub_pos.ne']
    have h20 : A₂ 1 0 * (l₁ - l₂) = -c := by
      simp [A₂]; field_simp [hsub_pos.ne']
    have h21 : A₂ 1 1 * (l₁ - l₂) = a - l₂ := by
      simp [A₂]; field_simp [hsub_pos.ne']
    rw [h10, h11, h20, h21, abs_neg] at hb1
    exact hb1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (one_div_nonneg.mpr hsub_pos.le)) hε.le)

/-- Uniform Theorem 3.2 bound in the positive regime $\lambda_1 > \lambda_2 > 0$. -/
private lemma isHUSWithConstant_distinct_pos_uniform {a b c l₁ l₂ : ℝ}
    (h12 : l₂ < l₁) (hl₂ : 0 < l₂) (hbc : b * c = (l₁ - a) * (a - l₂)) :
    IsHUSWithConstant !![a, b; c, l₁ + l₂ - a]
      ((|l₂| * max (|a - l₂| + |b|) (|c| + |l₁ - a|) +
        |l₁| * max (|l₁ - a| + |b|) (|c| + |a - l₂|)) /
       (|l₁ * l₂| * (l₁ - l₂))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, l₁ + l₂ - a]
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / (l₁ - l₂)) • !![a - l₂, b; c, l₁ - a]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / (l₁ - l₂)) • !![l₁ - a, -b; -c, a - l₂]
  have hl₁ : 0 < l₁ := hl₂.trans h12
  have hsub : 0 < l₁ - l₂ := sub_pos.mpr h12
  have hA₁_norm : ‖A₁‖ = (1 / (l₁ - l₂)) * max (|a - l₂| + |b|) (|c| + |l₁ - a|) := by
    rw [linfty_norm_mat2_eq]
    simp only [A₁, Matrix.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (one_div_pos.mpr hsub), ← mul_add]
    exact (mul_max_of_nonneg _ _ (one_div_nonneg.mpr hsub.le)).symm
  have hA₂_norm : ‖A₂‖ = (1 / (l₁ - l₂)) * max (|l₁ - a| + |b|) (|c| + |a - l₂|) := by
    rw [linfty_norm_mat2_eq]
    simp only [A₂, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsub),
      abs_neg, ← mul_add]
    exact (mul_max_of_nonneg _ _ (one_div_nonneg.mpr hsub.le)).symm
  have hdecay : ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp ((-s) • A)‖ ≤ (‖A₁‖ + ‖A₂‖ + 1) * Real.exp (-l₂ * s) := by
    intro s hs
    have hsplit : NormedSpace.exp ((-s) • A) =
        Real.exp (l₁ * (-s)) • A₁ + Real.exp (l₂ * (-s)) • A₂ :=
      exp_smul_distinct_real_split h12.ne' hbc (-s)
    have hexp_le : Real.exp (l₁ * (-s)) ≤ Real.exp (-l₂ * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_eq : Real.exp (l₂ * (-s)) = Real.exp (-l₂ * s) := by ring_nf
    calc
      ‖NormedSpace.exp ((-s) • A)‖
        ≤ ‖Real.exp (l₁ * (-s)) • A₁‖ + ‖Real.exp (l₂ * (-s)) • A₂‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = Real.exp (l₁ * (-s)) * ‖A₁‖ + Real.exp (l₂ * (-s)) * ‖A₂‖ := by
          rw [norm_smul (Real.exp (l₁ * -s)) A₁, norm_smul (Real.exp (l₂ * -s)) A₂,
            Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp (-l₂ * s) * ‖A₁‖ + Real.exp (-l₂ * s) * ‖A₂‖ := by
          rw [hexp_eq]; gcongr
      _ ≤ (‖A₁‖ + ‖A₂‖ + 1) * Real.exp (-l₂ * s) := by
          nlinarith [Real.exp_pos (-l₂ * s)]
  rw [← max_self ((|l₂| * max (|a - l₂| + |b|) (|c| + |l₁ - a|) +
      |l₁| * max (|l₁ - a| + |b|) (|c| + |a - l₂|)) / (|l₁ * l₂| * (l₁ - l₂)))]
  refine isHUSWithConstant_of_Ioi_bound (by positivity) hl₂ hdecay fun t q hq ↦ ?_
  let g : ℝ → ℝ := fun s ↦
    ‖A₁‖ * Real.exp (l₁ * (t - s)) + ‖A₂‖ * Real.exp (l₂ * (t - s))
  have hg_int : IntegrableOn g (Ioi t) :=
    ((integrableOn_exp_sub_Ioi hl₁ t).const_mul _).add
      ((integrableOn_exp_sub_Ioi hl₂ t).const_mul _)
  have hg_val : (∫ s in Ioi t, g s) =
      (|l₂| * max (|a - l₂| + |b|) (|c| + |l₁ - a|) +
        |l₁| * max (|l₁ - a| + |b|) (|c| + |a - l₂|)) /
       (|l₁ * l₂| * (l₁ - l₂)) := by
    dsimp [g]
    rw [integral_add ((integrableOn_exp_sub_Ioi hl₁ t).const_mul _)
        ((integrableOn_exp_sub_Ioi hl₂ t).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_exp_sub_Ioi hl₁ t, integral_exp_sub_Ioi hl₂ t,
      hA₁_norm, hA₂_norm,
      abs_of_pos hl₁, abs_of_pos hl₂, abs_of_pos (mul_pos hl₁ hl₂)]
    field_simp [hsub.ne', hl₁.ne', hl₂.ne']
  have hcomp : ∀ i : Fin 2, ∃ gi : ℝ → ℝ, IntegrableOn gi (Ioi t) ∧
      (∫ s in Ioi t, gi s) =
        (|l₂| * max (|a - l₂| + |b|) (|c| + |l₁ - a|) +
          |l₁| * max (|l₁ - a| + |b|) (|c| + |a - l₂|)) /
         (|l₁ * l₂| * (l₁ - l₂)) ∧
      ∀ s ∈ Ioi t, |((NormedSpace.exp ((t - s) • A)).mulVec (q s)) i| ≤ gi s := by
    intro i
    refine ⟨g, hg_int, hg_val, fun s _ ↦ ?_⟩
    have hsplit : NormedSpace.exp ((t - s) • A) =
        Real.exp (l₁ * (t - s)) • A₁ + Real.exp (l₂ * (t - s)) • A₂ :=
      exp_smul_distinct_real_split h12.ne' hbc (t - s)
    calc
      |((NormedSpace.exp ((t - s) • A)).mulVec (q s)) i|
        = |Real.exp (l₁ * (t - s)) * (A₁.mulVec (q s)) i +
            Real.exp (l₂ * (t - s)) * (A₂.mulVec (q s)) i| := by
          rw [hsplit]
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
      _ ≤ |Real.exp (l₁ * (t - s)) * (A₁.mulVec (q s)) i| +
            |Real.exp (l₂ * (t - s)) * (A₂.mulVec (q s)) i| := abs_add_le _ _
      _ = Real.exp (l₁ * (t - s)) * |(A₁.mulVec (q s)) i| +
            Real.exp (l₂ * (t - s)) * |(A₂.mulVec (q s)) i| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (l₁ * (t - s)) * (‖A₁‖ * 1) + Real.exp (l₂ * (t - s)) * (‖A₂‖ * 1) := by
          have hb1 : |(A₁.mulVec (q s)) i| ≤ ‖A₁‖ * 1 :=
            (norm_le_pi_norm (A₁.mulVec (q s)) i).trans
              ((Matrix.linfty_opNorm_mulVec A₁ (q s)).trans
                (mul_le_mul_of_nonneg_left (hq s) (norm_nonneg _)))
          have hb2 : |(A₂.mulVec (q s)) i| ≤ ‖A₂‖ * 1 :=
            (norm_le_pi_norm (A₂.mulVec (q s)) i).trans
              ((Matrix.linfty_opNorm_mulVec A₂ (q s)).trans
                (mul_le_mul_of_nonneg_left (hq s) (norm_nonneg _)))
          gcongr
      _ = g s := by dsimp [g]; ring
  exact ⟨hcomp 0, hcomp 1⟩

/-- Uniform Theorem 3.2 bound in the opposite-sign regime $\lambda_1 > 0 > \lambda_2$. -/
private lemma isHUSWithConstant_distinct_opp_uniform {a b c l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : l₂ < 0) (hbc : b * c = (l₁ - a) * (a - l₂)) :
    IsHUSWithConstant !![a, b; c, l₁ + l₂ - a]
      ((|l₂| * max (|a - l₂| + |b|) (|c| + |l₁ - a|) +
        |l₁| * max (|l₁ - a| + |b|) (|c| + |a - l₂|)) /
       (|l₁ * l₂| * (l₁ - l₂))) := by
  have hsub : 0 < l₁ - l₂ := sub_pos.mpr (hl₂.trans hl₁)
  have hneg_l₂ : 0 < -l₂ := neg_pos.mpr hl₂
  refine (isHUSWithConstant_distinct_opposite_sign hl₁ hl₂ hbc).mono ?_
  have hmax_le :
      max ((|a - l₂| + |b|) / l₁ + (|l₁ - a| + |b|) / (-l₂))
        ((|c| + |l₁ - a|) / l₁ + (|c| + |a - l₂|) / (-l₂)) ≤
      max ((|a - l₂| + |b|) / l₁) ((|c| + |l₁ - a|) / l₁) +
        max ((|l₁ - a| + |b|) / (-l₂)) ((|c| + |a - l₂|) / (-l₂)) :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  have hrewrite :
      (1 / (l₁ - l₂)) *
        (max ((|a - l₂| + |b|) / l₁) ((|c| + |l₁ - a|) / l₁) +
          max ((|l₁ - a| + |b|) / (-l₂)) ((|c| + |a - l₂|) / (-l₂))) =
      (|l₂| * max (|a - l₂| + |b|) (|c| + |l₁ - a|) +
        |l₁| * max (|l₁ - a| + |b|) (|c| + |a - l₂|)) /
       (|l₁ * l₂| * (l₁ - l₂)) := by
    rw [max_div_div_right hl₁.le, max_div_div_right hneg_l₂.le,
      abs_of_pos hl₁, abs_of_neg hl₂, abs_of_neg (mul_neg_of_pos_of_neg hl₁ hl₂)]
    field_simp [hsub.ne', hl₁.ne', hl₂.ne]
    ring
  calc
    (1 / (l₁ - l₂)) *
        max ((|a - l₂| + |b|) / l₁ + (|l₁ - a| + |b|) / (-l₂))
          ((|c| + |l₁ - a|) / l₁ + (|c| + |a - l₂|) / (-l₂))
      ≤ (1 / (l₁ - l₂)) *
          (max ((|a - l₂| + |b|) / l₁) ((|c| + |l₁ - a|) / l₁) +
            max ((|l₁ - a| + |b|) / (-l₂)) ((|c| + |a - l₂|) / (-l₂))) :=
        mul_le_mul_of_nonneg_left hmax_le (one_div_nonneg.mpr hsub.le)
    _ = (|l₂| * max (|a - l₂| + |b|) (|c| + |l₁ - a|) +
          |l₁| * max (|l₁ - a| + |b|) (|c| + |a - l₂|)) /
         (|l₁ * l₂| * (l₁ - l₂)) := hrewrite

/-- Theorem 3.2 (distinct nonzero real eigenvalues $\lambda_1 > \lambda_2$, $\lambda_1 \ne 0$,
$\lambda_2 \ne 0$): $\mathbf{x}'(t) = A\mathbf{x}(t)$ is Hyers-Ulam stable on $\mathbb{R}$ with
constant $K = (|\lambda_2|\max\{|a-\lambda_2|+|b|, |c|+|\lambda_1-a|\} +
|\lambda_1|\max\{|\lambda_1-a|+|b|, |c|+|a-\lambda_2|\}) /
(|\lambda_1\lambda_2|(\lambda_1-\lambda_2))$. -/
theorem isHUSWithConstant_distinct_nonzero_real {a b c l₁ l₂ : ℝ}
    (h12 : l₂ < l₁) (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    (hbc : b * c = (l₁ - a) * (a - l₂)) :
    IsHUSWithConstant !![a, b; c, l₁ + l₂ - a]
      ((|l₂| * max (|a - l₂| + |b|) (|c| + |l₁ - a|) +
        |l₁| * max (|l₁ - a| + |b|) (|c| + |a - l₂|)) /
       (|l₁ * l₂| * (l₁ - l₂))) := by
  rcases lt_or_gt_of_ne hl₁ with hl₁_neg | hl₁_pos
  · have hl₂_neg : l₂ < 0 := h12.trans hl₁_neg
    refine (isHUSWithConstant_neg_iff _ _).mp ?_
    have hmat : -(!![a, b; c, l₁ + l₂ - a] : Matrix (Fin 2) (Fin 2) ℝ) =
        !![-a, -b; -c, (-l₂) + (-l₁) - (-a)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    have hconst :
        (|l₂| * max (|a - l₂| + |b|) (|c| + |l₁ - a|) +
          |l₁| * max (|l₁ - a| + |b|) (|c| + |a - l₂|)) /
         (|l₁ * l₂| * (l₁ - l₂)) =
        (|-l₁| * max (|-a - (-l₁)| + |-b|) (|-c| + |-l₂ - (-a)|) +
          |-l₂| * max (|-l₂ - (-a)| + |-b|) (|-c| + |-a - (-l₁)|)) /
         (|(-l₂) * (-l₁)| * (-l₂ - (-l₁))) := by
      have ha1 : |-a - (-l₁)| = |l₁ - a| := by rw [neg_sub_neg, abs_sub_comm]
      have ha2 : |-l₂ - (-a)| = |a - l₂| := by rw [neg_sub_neg, abs_sub_comm]
      have hmul : |-l₂ * -l₁| = |l₁ * l₂| := by
        rw [abs_mul, abs_neg, abs_neg, ← abs_mul, mul_comm]
      simp only [abs_neg, ha1, ha2, hmul]
      ring
    rw [hmat, hconst]
    exact isHUSWithConstant_distinct_pos_uniform (neg_lt_neg h12) (neg_pos.mpr hl₁_neg)
      (by linear_combination hbc)
  · rcases lt_or_gt_of_ne hl₂ with hl₂_neg | hl₂_pos
    · exact isHUSWithConstant_distinct_opp_uniform hl₁_pos hl₂_neg hbc
    · exact isHUSWithConstant_distinct_pos_uniform h12 hl₂_pos hbc

/-- Two-dimensional trigonometric Cauchy-Schwarz bound:
$|u \cos\theta + v \sin\theta| \le \sqrt{u^2 + v^2}$. -/
private lemma abs_mul_cos_add_mul_sin_le_sqrt (u v θ : ℝ) :
    |u * Real.cos θ + v * Real.sin θ| ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := sq_nonneg (u * Real.sin θ - v * Real.cos θ)
  nlinarith

/-- Exponential decay bound $\|e^{-sA}\|_\infty \le C e^{-\alpha s}$ for $s \ge 0$
when $A$ has complex conjugate eigenvalues $\alpha \pm i\beta$ with $\alpha > 0$ and $\beta > 0$. -/
private lemma exp_neg_smul_bound_complex_pos {a b c α β : ℝ}
    (hβ : 0 < β) (hbc : (α - a) ^ 2 + b * c + β ^ 2 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp ((-s) • !![a, b; c, 2 * α - a])‖ ≤ C * Real.exp (-α * s) := by
  let M : ℝ := max (1 + (|a - α| + |b|) / β) (|c| / β + (1 + |α - a| / β)) + 1
  refine ⟨M, by positivity, fun s _ ↦ ?_⟩
  rw [exp_smul_complex hβ.ne' hbc (-s), linfty_norm_mat2_eq]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos (α * -s))]
  rw [← mul_add, ← mul_add, ← mul_max_of_nonneg _ _ (Real.exp_nonneg _)]
  have hcos : |Real.cos (β * -s)| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |Real.sin (β * -s)| ≤ 1 := Real.abs_sin_le_one _
  have hr1 : |Real.cos (β * -s) + (a - α) / β * Real.sin (β * -s)| +
      |b / β * Real.sin (β * -s)| ≤ 1 + (|a - α| + |b|) / β := by
    have h1 : |Real.cos (β * -s) + (a - α) / β * Real.sin (β * -s)| ≤ 1 + |a - α| / β := by
      calc
        |Real.cos (β * -s) + (a - α) / β * Real.sin (β * -s)|
          ≤ |Real.cos (β * -s)| + |(a - α) / β| * |Real.sin (β * -s)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ 1 + (|a - α| / β) * 1 := by
            rw [abs_div, abs_of_pos hβ]; gcongr
        _ = 1 + |a - α| / β := by ring
    have h2 : |b / β * Real.sin (β * -s)| ≤ |b| / β := by
      rw [abs_mul, abs_div, abs_of_pos hβ]
      exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hβ.le) hsin
    linarith [add_div |a - α| |b| β]
  have hr2 : |c / β * Real.sin (β * -s)| +
      |Real.cos (β * -s) + (α - a) / β * Real.sin (β * -s)| ≤
      |c| / β + (1 + |α - a| / β) := by
    have h1 : |Real.cos (β * -s) + (α - a) / β * Real.sin (β * -s)| ≤ 1 + |α - a| / β := by
      calc
        |Real.cos (β * -s) + (α - a) / β * Real.sin (β * -s)|
          ≤ |Real.cos (β * -s)| + |(α - a) / β| * |Real.sin (β * -s)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ 1 + (|α - a| / β) * 1 := by
            rw [abs_div, abs_of_pos hβ]; gcongr
        _ = 1 + |α - a| / β := by ring
    have h2 : |c / β * Real.sin (β * -s)| ≤ |c| / β := by
      rw [abs_mul, abs_div, abs_of_pos hβ]
      exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hβ.le) hsin
    linarith
  have hexpeq : Real.exp (α * -s) = Real.exp (-α * s) := by ring_nf
  rw [hexpeq]
  have hmax : max (|Real.cos (β * -s) + (a - α) / β * Real.sin (β * -s)| +
        |b / β * Real.sin (β * -s)|)
      (|c / β * Real.sin (β * -s)| +
        |Real.cos (β * -s) + (α - a) / β * Real.sin (β * -s)|) ≤ M := by
    dsimp [M]
    exact le_trans
      (max_le (hr1.trans (le_max_left _ _)) (hr2.trans (le_max_right _ _))) (by linarith)
  simp only [abs_mul] at hmax
  rw [mul_comm (Real.exp (-α * s))]
  exact mul_le_mul_of_nonneg_right hmax (Real.exp_nonneg _)

/-- Theorem 3.3 ($\alpha > 0$ case): complex conjugate eigenvalues $\alpha \pm i\beta$ with
$\alpha > 0$ and $\beta > 0$. -/
private theorem isHUSWithConstant_complex_pos {a b c α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hbc : (α - a) ^ 2 + b * c + β ^ 2 = 0) :
    IsHUSWithConstant !![a, b; c, 2 * α - a]
      (Real.sqrt (β ^ 2 + (|a - α| + max |b| |c|) ^ 2) / (α * β)) := by
  obtain ⟨C, hC, hdecay⟩ := exp_neg_smul_bound_complex_pos hβ hbc
  have hmax_eq :
      max (Real.sqrt (β ^ 2 + (|a - α| + |b|) ^ 2) / (α * β))
        (Real.sqrt (β ^ 2 + (|a - α| + |c|) ^ 2) / (α * β)) =
      Real.sqrt (β ^ 2 + (|a - α| + max |b| |c|) ^ 2) / (α * β) := by
    rw [max_div_div_right (mul_pos hα hβ).le]
    congr 1
    rcases le_total |b| |c| with hbc_le | hcb_le
    · rw [max_eq_right hbc_le, max_eq_right]
      exact Real.sqrt_le_sqrt (by gcongr)
    · rw [max_eq_left hcb_le, max_eq_left]
      exact Real.sqrt_le_sqrt (by gcongr)
  rw [← hmax_eq]
  refine isHUSWithConstant_of_Ioi_bound hC hα hdecay fun t q hq ↦ ⟨?_, ?_⟩
  · let g₀ : ℝ → ℝ := fun s ↦
      (Real.sqrt (β ^ 2 + (|a - α| + |b|) ^ 2) / β) * Real.exp (α * (t - s))
    refine ⟨g₀, (integrableOn_exp_sub_Ioi hα t).const_mul _, ?_, fun s _ ↦ ?_⟩
    · simp only [g₀, integral_const_mul, integral_exp_sub_Ioi hα t]
      field_simp [hα.ne', hβ.ne']
    · have hq0 : |q s 0| ≤ 1 := by
        have := hq s; rw [norm_vec2_eq] at this; exact le_trans (le_max_left _ _) this
      have hq1 : |q s 1| ≤ 1 := by
        have := hq s; rw [norm_vec2_eq] at this; exact le_trans (le_max_right _ _) this
      rw [exp_smul_complex hβ.ne' hbc (t - s)]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      have hlin : Real.exp (α * (t - s)) *
            ((Real.cos (β * (t - s)) + (a - α) / β * Real.sin (β * (t - s))) * q s 0) +
          Real.exp (α * (t - s)) * (b / β * Real.sin (β * (t - s)) * q s 1) =
          (Real.exp (α * (t - s)) / β) *
            ((β * q s 0) * Real.cos (β * (t - s)) +
              ((a - α) * q s 0 + b * q s 1) * Real.sin (β * (t - s))) := by
        field_simp [hβ.ne']; ring
      rw [mul_assoc, mul_assoc, hlin, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hβ]
      have hcs := abs_mul_cos_add_mul_sin_le_sqrt (β * q s 0) ((a - α) * q s 0 + b * q s 1)
        (β * (t - s))
      have hsq1 : (β * q s 0) ^ 2 ≤ β ^ 2 := by
        have h1 : |β * q s 0| ≤ β := by
          rw [abs_mul, abs_of_pos hβ]
          exact mul_le_of_le_one_right hβ.le hq0
        have h2 : |β * q s 0| ^ 2 ≤ β ^ 2 := by nlinarith [abs_nonneg (β * q s 0)]
        rwa [sq_abs] at h2
      have hsq2 : ((a - α) * q s 0 + b * q s 1) ^ 2 ≤ (|a - α| + |b|) ^ 2 := by
        have habs : |(a - α) * q s 0 + b * q s 1| ≤ |a - α| + |b| := by
          calc
            |(a - α) * q s 0 + b * q s 1|
              ≤ |(a - α) * q s 0| + |b * q s 1| := abs_add_le _ _
            _ = |a - α| * |q s 0| + |b| * |q s 1| := by rw [abs_mul, abs_mul]
            _ ≤ |a - α| * 1 + |b| * 1 := by gcongr
            _ = |a - α| + |b| := by ring
        have h2 : |(a - α) * q s 0 + b * q s 1| ^ 2 ≤ (|a - α| + |b|) ^ 2 := by
          nlinarith [abs_nonneg ((a - α) * q s 0 + b * q s 1), abs_nonneg (a - α), abs_nonneg b]
        rwa [sq_abs] at h2
      have hsqrt : Real.sqrt ((β * q s 0) ^ 2 + ((a - α) * q s 0 + b * q s 1) ^ 2) ≤
          Real.sqrt (β ^ 2 + (|a - α| + |b|) ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add hsq1 hsq2)
      dsimp [g₀]
      calc
        Real.exp (α * (t - s)) / β *
            |(β * q s 0) * Real.cos (β * (t - s)) +
              ((a - α) * q s 0 + b * q s 1) * Real.sin (β * (t - s))|
          ≤ Real.exp (α * (t - s)) / β * Real.sqrt (β ^ 2 + (|a - α| + |b|) ^ 2) :=
            mul_le_mul_of_nonneg_left (hcs.trans hsqrt) (div_nonneg (Real.exp_nonneg _) hβ.le)
        _ = Real.sqrt (β ^ 2 + (|a - α| + |b|) ^ 2) / β * Real.exp (α * (t - s)) := by ring
  · let g₁ : ℝ → ℝ := fun s ↦
      (Real.sqrt (β ^ 2 + (|a - α| + |c|) ^ 2) / β) * Real.exp (α * (t - s))
    refine ⟨g₁, (integrableOn_exp_sub_Ioi hα t).const_mul _, ?_, fun s _ ↦ ?_⟩
    · simp only [g₁, integral_const_mul, integral_exp_sub_Ioi hα t]
      field_simp [hα.ne', hβ.ne']
    · have hq0 : |q s 0| ≤ 1 := by
        have := hq s; rw [norm_vec2_eq] at this; exact le_trans (le_max_left _ _) this
      have hq1 : |q s 1| ≤ 1 := by
        have := hq s; rw [norm_vec2_eq] at this; exact le_trans (le_max_right _ _) this
      rw [exp_smul_complex hβ.ne' hbc (t - s)]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      have hlin : Real.exp (α * (t - s)) * (c / β * Real.sin (β * (t - s)) * q s 0) +
          Real.exp (α * (t - s)) *
            ((Real.cos (β * (t - s)) + (α - a) / β * Real.sin (β * (t - s))) * q s 1) =
          (Real.exp (α * (t - s)) / β) *
            ((β * q s 1) * Real.cos (β * (t - s)) +
              ((α - a) * q s 1 + c * q s 0) * Real.sin (β * (t - s))) := by
        field_simp [hβ.ne']; ring
      rw [mul_assoc (Real.exp (α * (t - s))), mul_assoc (Real.exp (α * (t - s))), hlin,
        abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hβ]
      have hcs := abs_mul_cos_add_mul_sin_le_sqrt (β * q s 1) ((α - a) * q s 1 + c * q s 0)
        (β * (t - s))
      have hsq1 : (β * q s 1) ^ 2 ≤ β ^ 2 := by
        have h1 : |β * q s 1| ≤ β := by
          rw [abs_mul, abs_of_pos hβ]
          exact mul_le_of_le_one_right hβ.le hq1
        have h2 : |β * q s 1| ^ 2 ≤ β ^ 2 := by nlinarith [abs_nonneg (β * q s 1)]
        rwa [sq_abs] at h2
      have hsq2 : ((α - a) * q s 1 + c * q s 0) ^ 2 ≤ (|a - α| + |c|) ^ 2 := by
        have habs : |(α - a) * q s 1 + c * q s 0| ≤ |a - α| + |c| := by
          calc
            |(α - a) * q s 1 + c * q s 0|
              ≤ |(α - a) * q s 1| + |c * q s 0| := abs_add_le _ _
            _ = |α - a| * |q s 1| + |c| * |q s 0| := by rw [abs_mul, abs_mul]
            _ ≤ |a - α| * 1 + |c| * 1 := by rw [abs_sub_comm]; gcongr
            _ = |a - α| + |c| := by ring
        have h2 : |(α - a) * q s 1 + c * q s 0| ^ 2 ≤ (|a - α| + |c|) ^ 2 := by
          nlinarith [abs_nonneg ((α - a) * q s 1 + c * q s 0), abs_nonneg (a - α), abs_nonneg c]
        rwa [sq_abs] at h2
      have hsqrt : Real.sqrt ((β * q s 1) ^ 2 + ((α - a) * q s 1 + c * q s 0) ^ 2) ≤
          Real.sqrt (β ^ 2 + (|a - α| + |c|) ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add hsq1 hsq2)
      dsimp [g₁]
      calc
        Real.exp (α * (t - s)) / β *
            |(β * q s 1) * Real.cos (β * (t - s)) +
              ((α - a) * q s 1 + c * q s 0) * Real.sin (β * (t - s))|
          ≤ Real.exp (α * (t - s)) / β * Real.sqrt (β ^ 2 + (|a - α| + |c|) ^ 2) :=
            mul_le_mul_of_nonneg_left (hcs.trans hsqrt) (div_nonneg (Real.exp_nonneg _) hβ.le)
        _ = Real.sqrt (β ^ 2 + (|a - α| + |c|) ^ 2) / β * Real.exp (α * (t - s)) := by ring

private lemma neg_mat_complex_eq (a b c α : ℝ) :
    -(!![a, b; c, 2 * α - a] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-a, -b; -c, 2 * (-α) - (-a)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Theorem 3.3 (complex conjugate eigenvalues $\alpha \pm i\beta$ with $\alpha \ne 0$ and
$\beta > 0$): $\mathbf{x}'(t) = A\mathbf{x}(t)$ is Hyers-Ulam stable on $\mathbb{R}$ with constant
$K = \frac{\sqrt{\beta^2 + (|a - \alpha| + \max\{|b|, |c|\})^2}}{|\alpha|\beta}$. -/
theorem isHUSWithConstant_complex {a b c α β : ℝ}
    (hα : α ≠ 0) (hβ : 0 < β) (hbc : (α - a) ^ 2 + b * c + β ^ 2 = 0) :
    IsHUSWithConstant !![a, b; c, 2 * α - a]
      (Real.sqrt (β ^ 2 + (|a - α| + max |b| |c|) ^ 2) / (|α| * β)) := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · have hbc' : ((-α) - (-a)) ^ 2 + (-b) * (-c) + β ^ 2 = 0 := by linear_combination hbc
    have hst := isHUSWithConstant_complex_pos (neg_pos.mpr hneg) hβ hbc'
    rw [← isHUSWithConstant_neg_iff, neg_mat_complex_eq]
    convert hst using 2
    · have hsub : -a - -α = -(a - α) := by ring
      rw [hsub, abs_neg, abs_neg, abs_neg]
    · rw [abs_of_neg hneg]
  · exact False.elim (hα rfl)
  · simpa [abs_of_pos hpos] using isHUSWithConstant_complex_pos hpos hβ hbc

end Papers.arxiv_2203_13065

end
