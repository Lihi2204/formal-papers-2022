module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.SpacetimeFourier

import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Smoothness and PDE Solvability for the Homogeneous Mass-Shell Layer

Formalizes infinite differentiability and homogeneous ultrahyperbolic PDE solvability
$(\Delta_t - \Delta_x + m^2) u^a = 0$ for mass-shell densities
$a \in \mathcal{S}(\Sigma_m)$ from Section 2 of M. N. Demchenko, *Asymptotic properties of
solutions to a certain ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `contDiff_homogeneousSolution`: $u^a \in C^\infty(\mathbb{R}^d \times \mathbb{R}^n)$ for
  $a \in \mathcal{S}(\Sigma_m)$.
- `ultrahyperbolicOp_homogeneousSolution`: $(\Delta_t - \Delta_x + m^2) u^a = 0$ on
  $\mathbb{R}^d \times \mathbb{R}^n$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 194–209.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Laplacian RealInnerProductSpace SchwartzMap

section HomogeneousSolution

private instance instIsFiniteMeasureUnitSphereMeasure (n : ℕ) :
    IsFiniteMeasure (unitSphereMeasure n) := by
  rw [unitSphereMeasure_def]; infer_instance

private lemma continuous_inner_fst {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun q : E × F ↦ (innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ E F)) :=
  ((ContinuousLinearMap.compL ℝ (E × F) E ℝ).flip
    (ContinuousLinearMap.fst ℝ E F)).continuous.comp
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp continuous_fst)

private lemma continuous_inner_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Continuous (fun q : E × F ↦ (innerSL ℝ q.2).comp (ContinuousLinearMap.snd ℝ E F)) :=
  ((ContinuousLinearMap.compL ℝ (E × F) F ℝ).flip
    (ContinuousLinearMap.snd ℝ E F)).continuous.comp
    ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).continuous.comp continuous_snd)

private noncomputable def shellPhaseForm {d n : ℕ} (m : ℝ)
    (q : SpaceVec d × (sphere (0 : TimeVec n) 1)) : SpacetimeVec d n →L[ℝ] ℝ :=
  ((innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))) -
    ((Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) • (innerSL ℝ (q.2 : TimeVec n))).comp
      (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n)))

private lemma shellPhaseForm_apply {d n : ℕ} (m : ℝ)
    (q : SpaceVec d × (sphere (0 : TimeVec n) 1)) (p : SpacetimeVec d n) :
    shellPhaseForm m q p =
      ⟪p.1, q.1⟫_ℝ - ⟪p.2, (q.2 : TimeVec n)⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) := by
  simp [shellPhaseForm, real_inner_comm]; ring

private lemma continuous_shellPhaseForm {d n : ℕ} (m : ℝ) :
    Continuous (shellPhaseForm (d := d) (n := n) m) := by
  have heq : shellPhaseForm (d := d) (n := n) m =
      fun q : SpaceVec d × (sphere (0 : TimeVec n) 1) ↦
        ((innerSL ℝ (q.1, (q.2 : TimeVec n)).1).comp
          (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))) -
        Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) •
          ((innerSL ℝ (q.1, (q.2 : TimeVec n)).2).comp
            (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n))) := by
    ext q : 1; exact ContinuousLinearMap.ext fun p ↦ by simp [shellPhaseForm]
  rw [heq]
  have hmap : Continuous (fun q : SpaceVec d × (sphere (0 : TimeVec n) 1) ↦
      (q.1, (q.2 : TimeVec n))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hsqrt : Continuous (fun q : SpaceVec d × (sphere (0 : TimeVec n) 1) ↦
      Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) :=
    ((continuous_norm.comp continuous_fst).pow 2 |>.add continuous_const).sqrt
  exact (continuous_inner_fst.comp hmap).sub (hsqrt.smul (continuous_inner_snd.comp hmap))

private lemma norm_shellPhaseForm_le {d n : ℕ} (m : ℝ)
    (q : SpaceVec d × (sphere (0 : TimeVec n) 1)) :
    ‖shellPhaseForm m q‖ ≤ 2 * ‖q.1‖ + |m| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
  rw [shellPhaseForm_apply]
  have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _; have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  have hsqrt : Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) ≤ ‖q.1‖ + |m| :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg q.1, abs_nonneg m, sq_abs m]⟩
  calc |⟪p.1, q.1⟫_ℝ - ⟪p.2, (q.2 : TimeVec n)⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)|
      ≤ ‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖(q.2 : TimeVec n)‖ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) := by
        grw [abs_sub, abs_mul, abs_real_inner_le_norm, abs_real_inner_le_norm,
          abs_of_nonneg (Real.sqrt_nonneg _)]
    _ = ‖p.1‖ * ‖q.1‖ + ‖p.2‖ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) := by simp [norm_eq_of_mem_sphere]
    _ ≤ ‖p‖ * ‖q.1‖ + ‖p‖ * (‖q.1‖ + |m|) := by gcongr
    _ = (2 * ‖q.1‖ + |m|) * ‖p‖ := by ring

private lemma integrable_shellPhaseForm_mul_schwartz {d n : ℕ} (m : ℝ)
    (A : 𝓢(SpacetimeVec d n, ℂ)) (k : ℕ) :
    Integrable
      (fun q : SpaceVec d × (sphere (0 : TimeVec n) 1) ↦
        ‖shellPhaseForm m q‖ ^ k * ‖A (q.1, (q.2 : TimeVec n))‖)
      ((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)) := by
  set p₀ := Module.finrank ℝ (SpaceVec d) + 1
  let C : ℝ := (2 + |m|) ^ k * schwartzFunctional 0 (p₀ + k) A
  refine (((integrable_one_add_norm_rpow_neg (SpaceVec d)).const_mul C).mul_prod
    (integrable_const (1 : ℝ))).mono' ?_ (ae_of_all _ fun q ↦ ?_)
  · exact ((continuous_shellPhaseForm m).norm.pow k).aestronglyMeasurable.mul
      (A.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).norm.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), mul_one]
    have hL : ‖shellPhaseForm m q‖ ^ k ≤ (2 + |m|) ^ k * (1 + ‖q.1‖) ^ k := by
      have h1 : ‖shellPhaseForm m q‖ ≤ (2 + |m|) * (1 + ‖q.1‖) :=
        (norm_shellPhaseForm_le m q).trans (by nlinarith [norm_nonneg q.1, abs_nonneg m])
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 k).trans_eq (mul_pow _ _ _)
    have hA : ‖A (q.1, (q.2 : TimeVec n))‖ ≤
        schwartzFunctional 0 (p₀ + k) A * (1 + ‖q.1‖) ^ (-((p₀ + k : ℕ) : ℝ)) := by
      rw [mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
        Real.rpow_natCast]
      have h1 : (1 + ‖q.1‖) ^ (p₀ + k) ≤ (1 + ‖(q.1, (q.2 : TimeVec n))‖) ^ (p₀ + k) := by
        gcongr; exact le_max_left _ _
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
        (norm_apply_le_schwartzFunctional A 0 (p₀ + k) (q.1, (q.2 : TimeVec n)))
    have hsf := schwartzFunctional_nonneg 0 (p₀ + k) A
    calc ‖shellPhaseForm m q‖ ^ k * ‖A (q.1, (q.2 : TimeVec n))‖
        ≤ ((2 + |m|) ^ k * (1 + ‖q.1‖) ^ k) *
            (schwartzFunctional 0 (p₀ + k) A * (1 + ‖q.1‖) ^ (-((p₀ + k : ℕ) : ℝ))) := by gcongr
      _ = C * ((1 + ‖q.1‖) ^ (k : ℝ) * (1 + ‖q.1‖) ^ (-((p₀ + k : ℕ) : ℝ))) := by
          dsimp only [C]; rw [Real.rpow_natCast]; ring
      _ = C * (1 + ‖q.1‖) ^ (-(p₀ : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; push_cast; ring

private lemma homogeneousSolution_eq_integral {d n : ℕ} (m : ℝ)
    {a : SpacetimeVec d n → ℂ} {A : 𝓢(SpacetimeVec d n, ℂ)}
    (hA : ∀ (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1),
      A (ξ, (σ : TimeVec n)) = sphericalDensity m a ξ σ)
    (p : SpacetimeVec d n) :
    homogeneousSolution m a p =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
        ∫ q : SpaceVec d × (sphere (0 : TimeVec n) 1),
          Complex.exp (Complex.I * ((shellPhaseForm m q p : ℝ) : ℂ)) *
            A (q.1, (q.2 : TimeVec n)) ∂(volume.prod (unitSphereMeasure n)) := by
  rw [homogeneousSolution_def]; congr 1
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only; rw [shellPhaseForm_apply, hA q.1 q.2]

private lemma contDiff_shellIntegral {d n : ℕ} (m : ℝ) (A : 𝓢(SpacetimeVec d n, ℂ)) :
    ContDiff ℝ ∞
      (fun y : SpacetimeVec d n ↦
        ∫ q : SpaceVec d × (sphere (0 : TimeVec n) 1),
          Complex.exp (Complex.I * ((shellPhaseForm m q y : ℝ) : ℂ)) *
            A (q.1, (q.2 : TimeVec n)) ∂(volume.prod (unitSphereMeasure n))) :=
  contDiff_integral_cexp_linear
    ((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)) (shellPhaseForm m)
    (fun q : SpaceVec d × (sphere (0 : TimeVec n) 1) ↦ A (q.1, (q.2 : TimeVec n)))
    (continuous_shellPhaseForm m).aestronglyMeasurable
    (A.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
    (integrable_shellPhaseForm_mul_schwartz m A)

/-- Smoothness (`ContDiff ℝ ∞`) of the homogeneous mass-shell layer solution $u^a$
for any $a \in \mathcal{S}(\Sigma_m)$. -/
theorem contDiff_homogeneousSolution {d n : ℕ} (_hd : 1 ≤ d) (_hn : 1 ≤ n)
    {m : ℝ} (_hm : 0 < m) {a : SpacetimeVec d n → ℂ} (ha : IsSchwartzOnMassShell m a) :
    ContDiff ℝ ∞ (homogeneousSolution m a) := by
  obtain ⟨A, hA⟩ := ha
  rw [show homogeneousSolution m a = _ from funext (homogeneousSolution_eq_integral m hA)]
  exact contDiff_const.mul (contDiff_shellIntegral m A)

/-- The mass-shell layer $u^a$ satisfies the homogeneous ultrahyperbolic
equation $(\Delta_t - \Delta_x + m^2) u^a = 0$ for every
$a \in \mathcal{S}(\Sigma_m)$. -/
theorem ultrahyperbolicOp_homogeneousSolution {d n : ℕ} (_hd : 1 ≤ d) (_hn : 1 ≤ n)
    {m : ℝ} (_hm : 0 < m) {a : SpacetimeVec d n → ℂ} (ha : IsSchwartzOnMassShell m a)
    (p : SpacetimeVec d n) :
    ultrahyperbolicOp m (homogeneousSolution m a) p = 0 := by
  obtain ⟨A, hA⟩ := ha
  have hfun : homogeneousSolution m a =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) •
        fun y : SpacetimeVec d n ↦
          ∫ q : SpaceVec d × (sphere (0 : TimeVec n) 1),
            Complex.exp (Complex.I * ((shellPhaseForm m q y : ℝ) : ℂ)) *
              A (q.1, (q.2 : TimeVec n)) ∂(volume.prod (unitSphereMeasure n)) := by
    ext y; rw [homogeneousSolution_eq_integral m hA y, Pi.smul_apply, smul_eq_mul]
  rw [hfun, ultrahyperbolicOp_smul m _ ((contDiff_shellIntegral m A).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)),
    ultrahyperbolicOp_integral_cexp_linear m
      ((volume : Measure (SpaceVec d)).prod (unitSphereMeasure n)) (shellPhaseForm m)
      (fun q : SpaceVec d × (sphere (0 : TimeVec n) 1) ↦ A (q.1, (q.2 : TimeVec n)))
      (continuous_shellPhaseForm m).aestronglyMeasurable
      (A.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
      (integrable_shellPhaseForm_mul_schwartz m A) p]
  have hzero : ∀ q : SpaceVec d × (sphere (0 : TimeVec n) 1),
      ultrahyperbolicOp m
        (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((shellPhaseForm m q y : ℝ) : ℂ))) p *
        A (q.1, (q.2 : TimeVec n)) = 0 := fun q ↦ by
    have hplane :
        (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((shellPhaseForm m q y : ℝ) : ℂ))) =
        fun y : SpacetimeVec d n ↦
          Complex.exp (Complex.I *
            ((⟪y.1, (shellPoint m q.1 q.2).1⟫_ℝ - ⟪y.2, (shellPoint m q.1 q.2).2⟫_ℝ : ℝ) : ℂ)) := by
      ext y; rw [shellPhaseForm_apply]; simp only [shellPoint_def, inner_smul_right, mul_comm]
    rw [hplane, ultrahyperbolicOp_cexp_planeWave]
    have hmem := shellPoint_mem_massShell m q.1 q.2
    rw [mem_massShell_iff] at hmem; rw [hmem]; simp
  simp_rw [hzero, integral_zero, mul_zero]

end HomogeneousSolution

end Papers.arxiv_2210_17413
