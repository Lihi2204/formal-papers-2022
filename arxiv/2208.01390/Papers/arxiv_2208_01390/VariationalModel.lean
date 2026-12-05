module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue-Cheng Tai, Ragnar Winther, Xiaodi
   Zhang, Weiying Zheng, "A Uniform Preconditioner for a Newton Algorithm for Total Variation
   Minimization and Minimum-Surface Problems", arXiv:2208.01390,
   https://arxiv.org/abs/2208.01390, DOI: https://doi.org/10.1137/22m1512776. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01390.Flux
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Regularized ROF and Minimum-Surface Variational Models on `W^{1,2}(Ω)`

This module formalizes the continuous Rudin--Osher--Fatemi (ROF), $\beta$-regularized ROF, and
minimum-surface ($\beta = 1$) energy functionals on `TauCeti.W1p volume Ω 2`, their strict
convexity and uniqueness of minimizers, the Bochner $L^2(\Omega)$ regularized flux, and the weak
Euler--Lagrange optimality characterization from Section 1 of Xue-Cheng Tai, Ragnar Winther,
Xiaodi Zhang, and Weiying Zheng, *A Uniform Preconditioner for a Newton Algorithm for
Total-Variation Minimization and Minimum-surface Problems* (`arXiv:2208.01390v1`).

## Main declarations

* `Papers.arxiv_2208_01390.rofEnergy`, `Papers.arxiv_2208_01390.regROFEnergy`, and
  `Papers.arxiv_2208_01390.minSurfaceEnergy`: the ROF, $\beta$-regularized ROF, and
  minimum-surface ($\beta = 1$) variational functionals on `TauCeti.W1p volume Ω 2`.
* `Papers.arxiv_2208_01390.strictConvexOn_regROFEnergy` and
  `Papers.arxiv_2208_01390.regROFEnergy_minimizer_unique`: strict convexity of $E_\beta$ for
  $\alpha > 0$, $\beta > 0$ on finite-measure domains $\Omega$ and uniqueness of its minimizer.
* `Papers.arxiv_2208_01390.regFluxLp`, `Papers.arxiv_2208_01390.hasDerivAt_tvIntegral`,
  `Papers.arxiv_2208_01390.tvIntegral_sub_ge_inner`, and
  `Papers.arxiv_2208_01390.minimizes_regROFEnergy_iff_weakEulerLagrange`: Bochner $L^2$ flux,
  directional differentiability and subgradient inequality for the regularized total-variation
  integral, and weak Euler--Lagrange equivalence for minimizers of $E_\beta$.

## Source correspondence

* Section 1:
  * `\eqref{eq:rof}` (`ROF20211230.tex`, line 86): `rofEnergy`.
  * `\eqref{eq:rofp}` (`ROF20211230.tex`, lines 104--107): `regROFEnergy`,
    `strictConvexOn_regROFEnergy`, `regROFEnergy_minimizer_unique`.
  * Minimum-surface specialization ($\beta = 1$, `ROF20211230.tex`, line 113): `minSurfaceEnergy`.
  * `\eqref{eq:rofpmodelu}` weak variational form (`ROF20211230.tex`, lines 115--122):
    `minimizes_regROFEnergy_iff_weakEulerLagrange`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01390

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

section VariationalModel

/-- The unregularized Rudin--Osher--Fatemi total-variation energy functional on `W^{1,2}(Ω)`. -/
noncomputable def rofEnergy {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * ‖TauCeti.W1p.gradient v x‖) +
    (1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x - f x) ^ 2)

/-- Definitional formula for `rofEnergy`. -/
theorem rofEnergy_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    rofEnergy Ω α f v =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * ‖TauCeti.W1p.gradient v x‖) +
        (1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value v x - f x) ^ 2) :=
  by rfl

/-- The $\beta$-regularized ROF energy functional on `W^{1,2}(Ω)`. -/
noncomputable def regROFEnergy {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (TauCeti.W1p.gradient v x)) +
    (1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x - f x) ^ 2)

/-- Definitional formula for `regROFEnergy`. -/
theorem regROFEnergy_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    regROFEnergy Ω α β f v =
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (TauCeti.W1p.gradient v x)) +
        (1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value v x - f x) ^ 2) :=
  by rfl

/-- The minimum-surface variational energy functional ($\beta = 1$ specialization of
`regROFEnergy`). -/
noncomputable def minSurfaceEnergy {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  regROFEnergy Ω α 1 f v

/-- Definitional formula for `minSurfaceEnergy`. -/
theorem minSurfaceEnergy_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    minSurfaceEnergy Ω α f v = regROFEnergy Ω α 1 f v :=
  by rfl

/-- Integrability of $x \mapsto |q(x)|_\beta$ on a finite-measure domain for
$q \in \mathbf{L}^2(\Omega)$ and $\beta \ge 0$. -/
theorem integrable_regNorm_lp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {β : ℝ} (hβ : 0 ≤ β)
    (q : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ regNorm β (q x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ regNorm β (q x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (lipschitzWith_regNorm hβ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable q)
  have hnorm :
      Integrable (fun x ↦ ‖q x‖) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp q).integrable one_le_two).norm
  refine (hnorm.add (integrable_const (Real.sqrt β))).mono' hmeas
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by rw [regNorm_def]; exact Real.sqrt_nonneg _)]
  exact regNorm_le_norm_add_sqrt hβ (q x)

/-- Integrability of $x \mapsto |\nabla v(x)|_\beta$ on a finite-measure domain for
$v \in W^{1,2}(\Omega)$ and $\beta \ge 0$. -/
theorem integrable_regNorm_gradient {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {β : ℝ} (hβ : 0 ≤ β) (v : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ regNorm β (TauCeti.W1p.gradient v x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  integrable_regNorm_lp Ω hβ (TauCeti.W1p.gradient v)

/-- Identification of the data-fidelity integral with the squared $L^2(\Omega)$ norm. -/
theorem integral_sub_sq_eq_norm_sq {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x - f x) ^ 2 =
      ‖TauCeti.W1p.value v - f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value v - f)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value v) f] with x hx
  rw [hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma regROFEnergy_eq_add_norm_sq {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (α β : ℝ) (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    regROFEnergy Ω α β f v =
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (TauCeti.W1p.gradient v x)) +
        (1 / 2) * ‖TauCeti.W1p.value v - f‖ ^ 2 := by
  rw [regROFEnergy_def, integral_sub_sq_eq_norm_sq]

private lemma norm_sq_convex_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (hab : a + b = 1) :
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    norm_sub_sq_real]
  have ha1 : a - a ^ 2 = a * b := by
    calc
      a - a ^ 2 = a * (1 - a) := by ring
      _ = a * ((a + b) - a) := by rw [hab]
      _ = a * b := by ring
  have hb1 : b - b ^ 2 = a * b := by
    calc
      b - b ^ 2 = b * (1 - b) := by ring
      _ = b * ((a + b) - b) := by rw [hab]
      _ = a * b := by ring
  calc
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
        (a ^ 2 * ‖x‖ ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + b ^ 2 * ‖y‖ ^ 2)
      = (a - a ^ 2) * ‖x‖ ^ 2 - 2 * (a * b) * ⟪x, y⟫_ℝ + (b - b ^ 2) * ‖y‖ ^ 2 := by ring
    _ = (a * b) * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by rw [ha1, hb1]; ring

/-- Strict convexity of the $\beta$-regularized ROF functional on $W^{1,2}(\Omega)$ for
$\alpha > 0$, $\beta > 0$, and finite-measure $\Omega$. -/
theorem strictConvexOn_regROFEnergy {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrictConvexOn ℝ Set.univ (regROFEnergy Ω α β f) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hval_ne : TauCeti.W1p.value u ≠ TauCeti.W1p.value v := fun heq ↦
    huv (TauCeti.W1p.ext_value heq)
  have hdiff_pos : 0 < a * b * ‖TauCeti.W1p.value u - TauCeti.W1p.value v‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr hval_ne))
  have hfid_strict :
      (1 / 2 : ℝ) * ‖TauCeti.W1p.value (a • u + b • v) - f‖ ^ 2 <
        a * ((1 / 2 : ℝ) * ‖TauCeti.W1p.value u - f‖ ^ 2) +
          b * ((1 / 2 : ℝ) * ‖TauCeti.W1p.value v - f‖ ^ 2) := by
    have hval_comb :
        TauCeti.W1p.value (a • u + b • v) - f =
          a • (TauCeti.W1p.value u - f) + b • (TauCeti.W1p.value v - f) := by
      rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
      calc
        a • TauCeti.W1p.value u + b • TauCeti.W1p.value v - f
          = a • TauCeti.W1p.value u + b • TauCeti.W1p.value v - (a + b) • f := by rw [hab, one_smul]
        _ = a • (TauCeti.W1p.value u - f) + b • (TauCeti.W1p.value v - f) := by module
    have hid := norm_sq_convex_diff (TauCeti.W1p.value u - f) (TauCeti.W1p.value v - f) hab
    have hsub_eq :
        (TauCeti.W1p.value u - f) - (TauCeti.W1p.value v - f) =
          TauCeti.W1p.value u - TauCeti.W1p.value v := by abel
    rw [hval_comb]
    rw [hsub_eq] at hid
    linarith
  have hgrad_comb :
      TauCeti.W1p.gradient (a • u + b • v) =
        a • TauCeti.W1p.gradient u + b • TauCeti.W1p.gradient v := by
    rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply]
  have hae_grad :
      (fun x ↦ regNorm β (TauCeti.W1p.gradient (a • u + b • v) x)) ≤ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ a * regNorm β (TauCeti.W1p.gradient u x) +
        b * regNorm β (TauCeti.W1p.gradient v x) := by
    filter_upwards [Lp.coeFn_add (a • TauCeti.W1p.gradient u) (b • TauCeti.W1p.gradient v),
      Lp.coeFn_smul a (TauCeti.W1p.gradient u),
      Lp.coeFn_smul b (TauCeti.W1p.gradient v)] with x hadd hsu hsv
    rw [hgrad_comb, hadd, Pi.add_apply, hsu, hsv, Pi.smul_apply, Pi.smul_apply]
    exact (convexOn_regNorm hβ.le).2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab
  have hint_comb :
      Integrable (fun x ↦ regNorm β (TauCeti.W1p.gradient (a • u + b • v) x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_regNorm_gradient Ω hβ.le (a • u + b • v)
  have hint_rhs :
      Integrable (fun x ↦ a * regNorm β (TauCeti.W1p.gradient u x) +
        b * regNorm β (TauCeti.W1p.gradient v x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((integrable_regNorm_gradient Ω hβ.le u).const_mul a).add
      ((integrable_regNorm_gradient Ω hβ.le v).const_mul b)
  have htv_conv :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient (a • u + b • v) x)) ≤
        a * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (TauCeti.W1p.gradient u x)) +
          b * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient v x)) := by
    calc
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient (a • u + b • v) x))
        ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (a * regNorm β (TauCeti.W1p.gradient u x) +
              b * regNorm β (TauCeti.W1p.gradient v x)) :=
          integral_mono_ae hint_comb hint_rhs hae_grad
      _ = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            a * regNorm β (TauCeti.W1p.gradient u x)) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            b * regNorm β (TauCeti.W1p.gradient v x)) :=
          integral_add ((integrable_regNorm_gradient Ω hβ.le u).const_mul a)
            ((integrable_regNorm_gradient Ω hβ.le v).const_mul b)
      _ = a * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient u x)) +
          b * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient v x)) := by
          rw [integral_const_mul, integral_const_mul]
  rw [regROFEnergy_eq_add_norm_sq, regROFEnergy_eq_add_norm_sq, regROFEnergy_eq_add_norm_sq]
  have htv_scaled :
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient (a • u + b • v) x)) ≤
        a * (α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient u x)) +
          b * (α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient v x)) := by
    calc
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient (a • u + b • v) x))
        ≤ α * (a * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient u x)) +
            b * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient v x))) :=
          mul_le_mul_of_nonneg_left htv_conv hα.le
      _ = a * (α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient u x)) +
            b * (α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              regNorm β (TauCeti.W1p.gradient v x)) := by ring
  have hlt := add_lt_add_of_le_of_lt htv_scaled hfid_strict
  simpa only [smul_eq_mul, mul_add] using by linarith

/-- Uniqueness of the minimizer of `regROFEnergy` when $\alpha > 0$, $\beta > 0$, and $\Omega$ has
finite measure. -/
theorem regROFEnergy_minimizer_unique {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {u₁ u₂ : TauCeti.W1p volume Ω 2}
    (hu₁ : ∀ w : TauCeti.W1p volume Ω 2, regROFEnergy Ω α β f u₁ ≤ regROFEnergy Ω α β f w)
    (hu₂ : ∀ w : TauCeti.W1p volume Ω 2, regROFEnergy Ω α β f u₂ ≤ regROFEnergy Ω α β f w) :
    u₁ = u₂ := by
  by_contra hne
  have hmid :
      regROFEnergy Ω α β f ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) <
        (1 / 2 : ℝ) * regROFEnergy Ω α β f u₁ + (1 / 2 : ℝ) * regROFEnergy Ω α β f u₂ :=
    (strictConvexOn_regROFEnergy Ω hα hβ f).2 (Set.mem_univ _) (Set.mem_univ _) hne
      one_half_pos one_half_pos (by norm_num)
  have hle₁ := hu₁ ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂)
  have hle₂ : regROFEnergy Ω α β f u₂ ≤ regROFEnergy Ω α β f u₁ := hu₂ u₁
  have hle₃ : regROFEnergy Ω α β f u₁ ≤ regROFEnergy Ω α β f u₂ := hu₁ u₂
  linarith

private lemma continuous_regUnitFlux {d : ℕ} {β : ℝ} (hβ : 0 < β) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ regUnitFlux β x) := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (regNorm β x)⁻¹) :=
    (lipschitzWith_regNorm hβ.le).continuous.inv₀ (regNorm_ne_zero hβ)
  simp_rw [regUnitFlux_def]
  exact hc.smul continuous_id

/-- The Bochner $L^2(\Omega)$ regularized flux $p \mapsto \alpha p / |p|_\beta$ for a
finite-measure open domain $\Omega$ and $\beta > 0$. -/
noncomputable def regFluxLp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β)
    (p : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  MemLp.toLp (fun x ↦ regFlux α β (p x)) <| by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ regFlux α β x) := by
      simp_rw [regFlux_def]
      exact (continuous_regUnitFlux hβ).const_smul α
    refine MemLp.of_bound (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable p)) |α| ?_
    exact Filter.Eventually.of_forall fun x ↦ norm_regFlux_le α hβ.le (p x)

/-- Almost-everywhere evaluation formula for `regFluxLp`. -/
theorem regFluxLp_ae {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (α β : ℝ) (hβ : 0 < β)
    (p : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      regFluxLp Ω α β hβ p x = regFlux α β (p x) := by
  exact MemLp.coeFn_toLp _

private lemma l2_inner_eq_setIntegral {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g h : Lp E 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪g, h⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪g x, h x⟫_ℝ :=
  by rfl

private lemma hasDerivAt_regNorm_along {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (p q : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ regNorm β (p + s • q))
      ⟪regUnitFlux β (p + t • q), q⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • q) q t := by
    have h := (hasDerivAt_const t p).fun_add ((hasDerivAt_id' t).smul_const q)
    simpa only [zero_add, one_smul] using h
  have hcomp := (hasFDerivAt_regNorm hβ (p + t • q)).comp_hasDerivAt t hline
  simpa only [Function.comp_def, smul_apply, smul_eq_mul, innerSL_apply_apply, regUnitFlux_def,
    inner_smul_left, starRingEnd_apply, star_trivial] using hcomp

/-- Directional derivative at $t = 0$ of the regularized total-variation integral
$t \mapsto \int_\Omega |p(x) + t q(x)|_\beta \,dx$ for $p, q \in \mathbf{L}^2(\Omega)$ and
$\beta > 0$. -/
theorem hasDerivAt_tvIntegral {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {β : ℝ} (hβ : 0 < β)
    (p q : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    HasDerivAt (fun t : ℝ ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (p x + t • q x))
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪regUnitFlux β (p x), q x⟫_ℝ) 0 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun x ↦ regNorm β (p x + t • q x)) μ := fun t ↦
    (lipschitzWith_regNorm hβ.le).continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable p).add ((Lp.aestronglyMeasurable q).const_smul t))
  have hF_int : Integrable (fun x ↦ regNorm β (p x + (0 : ℝ) • q x)) μ := by
    simpa using integrable_regNorm_lp Ω hβ.le p
  have hF'_meas : AEStronglyMeasurable (fun x ↦ ⟪regUnitFlux β (p x), q x⟫_ℝ) μ :=
    ((continuous_regUnitFlux hβ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable p)).inner
      (Lp.aestronglyMeasurable q)
  have h_lipsch : ∀ᵐ x ∂μ,
      LipschitzOnWith (Real.nnabs ‖q x‖) (fun t : ℝ ↦ regNorm β (p x + t • q x)) Set.univ := by
    refine Filter.Eventually.of_forall fun x ↦ LipschitzOnWith.of_dist_le_mul fun t _ s _ ↦ ?_
    rw [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (norm_nonneg _), Real.dist_eq]
    have hsub : (p x + t • q x) - (p x + s • q x) = (t - s) • q x := by module
    calc
      |regNorm β (p x + t • q x) - regNorm β (p x + s • q x)|
        ≤ ‖(p x + t • q x) - (p x + s • q x)‖ := abs_regNorm_sub_le hβ.le _ _
      _ = |t - s| * ‖q x‖ := by rw [hsub, norm_smul, Real.norm_eq_abs]
      _ = ‖q x‖ * |t - s| := mul_comm _ _
  have h_bound_int : Integrable (fun x ↦ ‖q x‖) μ := ((Lp.memLp q).integrable one_le_two).norm
  have h_diff : ∀ᵐ x ∂μ,
      HasDerivAt (fun t : ℝ ↦ regNorm β (p x + t • q x)) ⟪regUnitFlux β (p x), q x⟫_ℝ 0 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simpa using hasDerivAt_regNorm_along hβ (p x) (q x) 0
  exact (hasDerivAt_integral_of_dominated_loc_of_lip Filter.univ_mem
    (Filter.Eventually.of_forall hmeas) hF_int hF'_meas h_lipsch h_bound_int h_diff).2

private lemma hasDerivAt_regROFEnergy_along {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : TauCeti.W1p volume Ω 2) :
    HasDerivAt (fun t : ℝ ↦ regROFEnergy Ω α β f (u + t • v))
      (⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ +
        ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ) 0 := by
  have htv_eq :
      (fun t : ℝ ↦
        α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient (u + t • v) x)) =
      fun t : ℝ ↦
        α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          regNorm β (TauCeti.W1p.gradient u x + t • TauCeti.W1p.gradient v x) := by
    ext t
    congr 1
    refine integral_congr_ae ?_
    have hgrad : TauCeti.W1p.gradient (u + t • v) =
        TauCeti.W1p.gradient u + t • TauCeti.W1p.gradient v := by
      rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply]
    rw [hgrad]
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u) (t • TauCeti.W1p.gradient v),
      Lp.coeFn_smul t (TauCeti.W1p.gradient v)] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
  have htv_deriv_val :
      α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪regUnitFlux β (TauCeti.W1p.gradient u x), TauCeti.W1p.gradient v x⟫_ℝ =
        ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ := by
    rw [l2_inner_eq_setIntegral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [regFluxLp_ae Ω α β hβ (TauCeti.W1p.gradient u)] with x hx
    rw [hx, regFlux_def, inner_smul_left, starRingEnd_apply, star_trivial]
  have htv_deriv :
      HasDerivAt (fun t : ℝ ↦
          α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient (u + t • v) x))
        ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ 0 := by
    rw [htv_eq, ← htv_deriv_val]
    exact (hasDerivAt_tvIntegral Ω hβ (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)).const_mul α
  have hfid_eq :
      (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖TauCeti.W1p.value (u + t • v) - f‖ ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (‖TauCeti.W1p.value u - f‖ ^ 2 +
        2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ * t +
        ‖TauCeti.W1p.value v‖ ^ 2 * t ^ 2) := by
    ext t
    have hval :
        TauCeti.W1p.value (u + t • v) - f =
          (TauCeti.W1p.value u - f) + t • TauCeti.W1p.value v := by
      rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
      abel
    rw [hval, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    ring
  have hfid_deriv :
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖TauCeti.W1p.value (u + t • v) - f‖ ^ 2)
        ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ 0 := by
    rw [hfid_eq]
    have hlin : HasDerivAt
        (fun t : ℝ ↦ ‖TauCeti.W1p.value u - f‖ ^ 2 +
          2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ * t)
        (2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (‖TauCeti.W1p.value u - f‖ ^ 2)).fun_add
        ((hasDerivAt_id' 0).const_mul (2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ))
      simpa only [zero_add, mul_one] using h
    have hquad : HasDerivAt (fun t : ℝ ↦ ‖TauCeti.W1p.value v‖ ^ 2 * t ^ 2) 0 0 := by
      have h := ((hasDerivAt_id' 0).pow 2).const_mul (‖TauCeti.W1p.value v‖ ^ 2)
      have h' : HasDerivAt (fun t : ℝ ↦ ‖TauCeti.W1p.value v‖ ^ 2 * t ^ 2)
          (‖TauCeti.W1p.value v‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1)) 0 := by
        simpa only [Pi.pow_apply] using h
      convert h' using 1
      ring
    have hsum := hlin.fun_add hquad
    have hhalf := hsum.const_mul (1 / 2 : ℝ)
    convert hhalf using 1
    ring
  have hreg_eq :
      (fun t : ℝ ↦ regROFEnergy Ω α β f (u + t • v)) =
      fun t : ℝ ↦
        α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            regNorm β (TauCeti.W1p.gradient (u + t • v) x)) +
          (1 / 2 : ℝ) * ‖TauCeti.W1p.value (u + t • v) - f‖ ^ 2 := by
    ext t
    exact regROFEnergy_eq_add_norm_sq Ω α β f (u + t • v)
  rw [hreg_eq]
  exact htv_deriv.fun_add hfid_deriv

/-- Convex subgradient inequality for the $\beta$-regularized total-variation integral on
$\mathbf{L}^2(\Omega)$ when $\alpha \ge 0$ and $\beta > 0$. -/
theorem tvIntegral_sub_ge_inner {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (p q : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪regFluxLp Ω α β hβ p, q - p⟫_ℝ ≤
      α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (q x)) -
        α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (p x)) := by
  have hae :
      (fun x ↦ ⟪regFluxLp Ω α β hβ p x, (q - p) x⟫_ℝ) ≤ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ α * regNorm β (q x) - α * regNorm β (p x) := by
    filter_upwards [regFluxLp_ae Ω α β hβ p, Lp.coeFn_sub q p] with x hfx hsub
    rw [hfx, hsub, Pi.sub_apply, regFlux_def, inner_smul_left, regUnitFlux_def, inner_smul_left,
      inner_sub_right, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial,
      starRingEnd_apply, star_trivial]
    have hrx : 0 < regNorm β (p x) := regNorm_pos hβ (p x)
    have hprod_le : ⟪p x, q x⟫_ℝ + β ≤ regNorm β (p x) * regNorm β (q x) := by
      have hsq : (⟪p x, q x⟫_ℝ + β) ^ 2 ≤ (regNorm β (p x) * regNorm β (q x)) ^ 2 := by
        rw [mul_pow, regNorm_sq hβ.le, regNorm_sq hβ.le]
        exact norm_inner_add_sq_le_regNorm_mul hβ.le (p x) (q x)
      exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans
        (abs_of_nonneg (mul_nonneg hrx.le (regNorm_pos hβ (q x)).le)).le)
    have hdiv_le : (regNorm β (p x))⁻¹ * (⟪p x, q x⟫_ℝ - ‖p x‖ ^ 2) ≤
        regNorm β (q x) - regNorm β (p x) := by
      rw [← sub_nonneg]
      have h_eq :
          regNorm β (q x) - regNorm β (p x) - (regNorm β (p x))⁻¹ * (⟪p x, q x⟫_ℝ - ‖p x‖ ^ 2) =
            (regNorm β (p x))⁻¹ * (regNorm β (p x) * regNorm β (q x) - (⟪p x, q x⟫_ℝ + β)) := by
        have hsqp : regNorm β (p x) * regNorm β (p x) = ‖p x‖ ^ 2 + β := by
          rw [← sq, regNorm_sq hβ.le]
        field_simp [hrx.ne']
        linarith
      rw [h_eq]
      exact mul_nonneg (inv_nonneg.mpr hrx.le) (sub_nonneg.mpr hprod_le)
    nlinarith
  have hint_lhs : Integrable (fun x ↦ ⟪regFluxLp Ω α β hβ p x, (q - p) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    L2.integrable_inner (regFluxLp Ω α β hβ p) (q - p)
  have hint_rhs : Integrable (fun x ↦ α * regNorm β (q x) - α * regNorm β (p x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((integrable_regNorm_lp Ω hβ.le q).const_mul α).sub
      ((integrable_regNorm_lp Ω hβ.le p).const_mul α)
  calc
    ⟪regFluxLp Ω α β hβ p, q - p⟫_ℝ
      = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪regFluxLp Ω α β hβ p x, (q - p) x⟫_ℝ := rfl
    _ ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (α * regNorm β (q x) - α * regNorm β (p x)) :=
        integral_mono_ae hint_lhs hint_rhs hae
    _ = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (q x)) -
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (p x)) :=
        integral_sub ((integrable_regNorm_lp Ω hβ.le q).const_mul α)
          ((integrable_regNorm_lp Ω hβ.le p).const_mul α)
    _ = α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (q x)) -
          α * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (p x)) := by
        rw [integral_const_mul, integral_const_mul]

/-- Weak Euler--Lagrange characterization of minimizers of the $\beta$-regularized ROF energy:
$u \in W^{1,2}(\Omega)$ minimizes `regROFEnergy Ω α β f` if and only if
$\langle \alpha \nabla u / |\nabla u|_\beta, \nabla v \rangle + \langle u - f, v \rangle = 0$
for all $v \in W^{1,2}(\Omega)$. -/
theorem minimizes_regROFEnergy_iff_weakEulerLagrange {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Ω 2) :
    (∀ w : TauCeti.W1p volume Ω 2, regROFEnergy Ω α β f u ≤ regROFEnergy Ω α β f w) ↔
      ∀ v : TauCeti.W1p volume Ω 2,
        ⟪regFluxLp Ω α β hβ (TauCeti.W1p.gradient u), TauCeti.W1p.gradient v⟫_ℝ +
          ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ = 0 := by
  constructor
  · intro hmin v
    have hloc : IsLocalMin (fun t : ℝ ↦ regROFEnergy Ω α β f (u + t • v)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hmin (u + t • v)
    rw [← (hasDerivAt_regROFEnergy_along Ω hβ f u v).deriv]
    exact hloc.deriv_eq_zero
  · intro hwel w
    have htv := tvIntegral_sub_ge_inner Ω hα.le hβ (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient w)
    have hfid :
        ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value w - TauCeti.W1p.value u⟫_ℝ ≤
          (1 / 2 : ℝ) * ‖TauCeti.W1p.value w - f‖ ^ 2 -
            (1 / 2 : ℝ) * ‖TauCeti.W1p.value u - f‖ ^ 2 := by
      have hid :
          ‖TauCeti.W1p.value w - f‖ ^ 2 - ‖TauCeti.W1p.value u - f‖ ^ 2 =
            2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value w - TauCeti.W1p.value u⟫_ℝ +
              ‖TauCeti.W1p.value w - TauCeti.W1p.value u‖ ^ 2 := by
        have hsplit : TauCeti.W1p.value w - f =
            (TauCeti.W1p.value u - f) + (TauCeti.W1p.value w - TauCeti.W1p.value u) := by abel
        rw [hsplit, norm_add_sq_real]
        ring
      linarith [sq_nonneg ‖TauCeti.W1p.value w - TauCeti.W1p.value u‖]
    have hdiff_grad :
        TauCeti.W1p.gradient (w - u) = TauCeti.W1p.gradient w - TauCeti.W1p.gradient u := by
      rw [TauCeti.W1p.gradient_sub]
    have hdiff_val :
        TauCeti.W1p.value (w - u) = TauCeti.W1p.value w - TauCeti.W1p.value u := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    have h0 := hwel (w - u)
    rw [hdiff_grad, hdiff_val] at h0
    rw [regROFEnergy_eq_add_norm_sq, regROFEnergy_eq_add_norm_sq]
    linarith

end VariationalModel

end Papers.arxiv_2208_01390
