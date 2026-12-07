module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11223.PreliminariesFeynmanKac

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Finance.SimpleStrategy.Basic

/-!
# Stochastic Feynman–Kac Verification of Majda's Linear Shear Moment PDE

This module constructs the explicit Brownian and Itô-integral solutions to the backward SDE
(Equations (6)–(7)) and Feynman–Kac formula (Equation (4)) for Majda's 2D linear shear flow
$\mathbf{v}(x, y) = (y, 0)$ on canonical product Wiener space `MultiWienerSpace`, and verifies
that their $N$-point correlation functions solve Equation (8) and Majda's $N$-point Equation (9)
(`majdaShearMomentOp`) from Section 3 of `arXiv:2202.11223v1`.

## Main declarations

- `Papers.arxiv_2202_11223.linearShearBackwardSDE`,
  `Papers.arxiv_2202_11223.linearShearBackwardSDE_zero_time`,
  `Papers.arxiv_2202_11223.integral_linearShearBackwardSDE_fst`,
  `Papers.arxiv_2202_11223.integral_sq_linearShearBackwardSDE_fst`,
  `Papers.arxiv_2202_11223.majda_pde_integral_sq_linearShearBackwardSDE`: exact 3-channel Wiener
  space solution to the backward SDE for $\mathbf{v}(x, y) = (y, 0)$ with nonzero molecular
  diffusivity $\kappa \ge 0$, cross-Brownian Itô second-moment calculation, and verification of
  Equation (8) / Equation (9) for quadratic initial data $T_I(x, y) = x^2$.
- `Papers.arxiv_2202_11223.linearShearFeynmanKacLinearX`,
  `Papers.arxiv_2202_11223.condExp_linearShearBackwardSDE_fst_eq_feynmanKacLinearX`,
  `Papers.arxiv_2202_11223.linearShearCorrelatorLinearX`,
  `Papers.arxiv_2202_11223.linearShearCorrelatorLinearX_eq_even_sum`,
  `Papers.arxiv_2202_11223.linearShearCorrelatorLinearX_two`,
  `Papers.arxiv_2202_11223.solvesSpatialEvolution_linearShearCorrelatorReal`,
  `Papers.arxiv_2202_11223.majda_pde_linearShearCorrelatorLinearX`: exact all-$N$ Feynman–Kac
  correlator for linear initial datum $T_I(x, y) = x$ and proof that it solves Majda's $N$-point
  Equation (9) for every $N \in \mathbb{N}$.

## Source correspondence

- Section 3 (Equations (4)–(9)):
  `linearShearBackwardSDE`, `integral_sq_linearShearBackwardSDE_fst`,
  `majda_pde_integral_sq_linearShearBackwardSDE`, `linearShearFeynmanKacLinearX`,
  `condExp_linearShearBackwardSDE_fst_eq_feynmanKacLinearX`, `linearShearCorrelatorLinearX`,
  `linearShearCorrelatorLinearX_two`, `majda_pde_linearShearCorrelatorLinearX`.

## Formalization Notes

None in this module (see `PreliminariesFeynmanKac.lean` for the Equation (7) Itô drift factor
$1/2$ erratum).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11223

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set
open TauCeti PaperLib.Analysis.PDE TauCeti.Probability
open scoped ContDiff ENNReal Matrix NNReal Nat RealInnerProductSpace Topology

section MajdaStochasticVerification

/-! ### Exact Backward SDE for Linear Shear with Nonzero Molecular Diffusivity -/

/-- Exact backward SDE trajectory $\mathbf{X}^{(\mathbf{z})}(s) = \bigl(x - g y \tilde{B}_s -
g \sqrt{2\kappa} \int_0^s B_{2, r}\,\mathrm{d}\tilde{B}_r + \sqrt{2\kappa} B_{1, s},\;
y + \sqrt{2\kappa} B_{2, s}\bigr)$ solving Equations (6)–(7) on canonical 3-channel Wiener space
`MultiWienerSpace (Fin 3)` (`0` = white-noise channel $\tilde{B}$, `1, 2` = molecular Brownian
channels $B_1, B_2$). -/
@[expose] def linearShearBackwardSDE (κ g : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (s : ℝ≥0) (ω_ : MultiWienerSpace (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  vec2
    (z 0 - g * z 1 * multiWienerCoord 0 s ω_ -
      g * Real.sqrt (2 * κ) *
        (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) 0).itoIntegral
          (multiWienerCoord 2) s ω_ +
      Real.sqrt (2 * κ) * multiWienerCoord 1 s ω_)
    (z 1 + Real.sqrt (2 * κ) * multiWienerCoord 2 s ω_)

private lemma brownianIntegrable_multiWienerCoord {ι : Type*} [Fintype ι] {k : ι} :
    TauCeti.BrownianIntegrable (multiWienerFiltration ι)
      (multiWienerMeasure ι) (multiWienerCoord k) :=
  (isFilteredPreBrownianReal_multiWienerCoord (κ := ι) k).brownianIntegrable_self
    ((adapted_multiWienerCoord k).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord k))

@[simp]
theorem linearShearBackwardSDE_zero_time (κ g : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    linearShearBackwardSDE κ g z 0 =ᵐ[multiWienerMeasure (Fin 3)] fun _ ↦ z := by
  have hbi2 : TauCeti.BrownianIntegrable (multiWienerFiltration (Fin 3))
      (multiWienerMeasure (Fin 3)) (multiWienerCoord 2) :=
    brownianIntegrable_multiWienerCoord
  have hito0 := (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) 0).itoIntegral_zero_ae_eq
    (.of_forall (continuous_multiWienerCoord 0)) hbi2
  filter_upwards [hito0] with ω_ hω
  ext i
  fin_cases i
  · change (linearShearBackwardSDE κ g z 0 ω_) 0 = z 0
    simp [linearShearBackwardSDE, hω]
  · change (linearShearBackwardSDE κ g z 0 ω_) 1 = z 1
    simp [linearShearBackwardSDE]

/-- Mean of the first coordinate of `linearShearBackwardSDE`: $\mathbb{E}[X_1(s)] = x$. -/
theorem integral_linearShearBackwardSDE_fst (κ g : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ≥0) :
    (∫ ω_, linearShearBackwardSDE κ g z s ω_ 0 ∂(multiWienerMeasure (Fin 3))) = z 0 := by
  let P := multiWienerMeasure (Fin 3)
  let hW₀ := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) 0
  let hW₁ := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) 1
  have hbi2 : BrownianIntegrable (multiWienerFiltration (Fin 3)) P (multiWienerCoord 2) :=
    brownianIntegrable_multiWienerCoord
  have hc0 : ∀ᵐ ω_ ∂P, Continuous (fun r ↦ multiWienerCoord (κ := Fin 3) 0 r ω_) :=
    .of_forall (continuous_multiWienerCoord 0)
  have hi0 : Integrable (multiWienerCoord 0 s) P := hW₀.toIsPreBrownianReal.integrable_eval s
  have hi1 : Integrable (multiWienerCoord 1 s) P := hW₁.toIsPreBrownianReal.integrable_eval s
  have hito : Integrable (hW₀.itoIntegral (multiWienerCoord 2) s) P :=
    (hW₀.memLp_itoIntegral hc0 hbi2 s).integrable one_le_two
  have hm0 : (∫ ω_, multiWienerCoord 0 s ω_ ∂P) = 0 :=
    hW₀.toIsPreBrownianReal.integral_eval s
  have hm1 : (∫ ω_, multiWienerCoord 1 s ω_ ∂P) = 0 :=
    hW₁.toIsPreBrownianReal.integral_eval s
  have hmito : (∫ ω_, hW₀.itoIntegral (multiWienerCoord 2) s ω_ ∂P) = 0 :=
    hW₀.integral_itoIntegral_eq_zero hc0 hbi2 s
  change ∫ ω_, (z 0 - g * z 1 * multiWienerCoord 0 s ω_ -
      g * Real.sqrt (2 * κ) * hW₀.itoIntegral (multiWienerCoord 2) s ω_ +
      Real.sqrt (2 * κ) * multiWienerCoord 1 s ω_) ∂P = z 0
  have hs1 : Integrable (fun ω_ ↦ z 0 - g * z 1 * multiWienerCoord 0 s ω_) P :=
    (integrable_const (z 0)).sub (hi0.const_mul _)
  have hs2 : Integrable (fun ω_ ↦ z 0 - g * z 1 * multiWienerCoord 0 s ω_ -
      g * Real.sqrt (2 * κ) * hW₀.itoIntegral (multiWienerCoord 2) s ω_) P :=
    hs1.sub (hito.const_mul _)
  rw [integral_add hs2 (hi1.const_mul _), integral_sub hs1 (hito.const_mul _),
    integral_sub (integrable_const (z 0)) (hi0.const_mul _),
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, hm0, hm1, hmito]
  ring

/-- **Exact Feynman–Kac Second-Moment Evaluation on `MultiWienerSpace (Fin 3)`**: for $\kappa \ge 0$
and quadratic initial profile $T_I(x, y) = x^2$ in Majda's 2D linear shear flow, the joint
expectation $\Psi(x, y, t) = \mathbb{E}[(X^{(x, y)}_1(t))^2]$ of the backward SDE solution equals
$x^2 + (2\kappa + g^2 y^2) t + g^2 \kappa t^2$. -/
theorem integral_sq_linearShearBackwardSDE_fst {κ : ℝ} (hκ : 0 ≤ κ) (g : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    (∫ ω_, (linearShearBackwardSDE κ g z t ω_ 0) ^ 2 ∂(multiWienerMeasure (Fin 3))) =
      (z 0) ^ 2 + (2 * κ + g ^ 2 * (z 1) ^ 2) * (t : ℝ) + g ^ 2 * κ * (t : ℝ) ^ 2 := by
  let P := multiWienerMeasure (Fin 3)
  let ℱ := multiWienerFiltration (Fin 3)
  let hW : ∀ k : Fin 3, IsFilteredPreBrownianReal ℱ (multiWienerCoord k) P :=
    fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k
  have hcW : ∀ k : Fin 3, ∀ᵐ ω_ ∂P, Continuous (fun r ↦ multiWienerCoord k r ω_) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hcross : IsCrossOrthogonalBrownian ℱ multiWienerCoord P hW :=
    isCrossOrthogonalBrownian_multiWienerCoord
  have hbi2 : BrownianIntegrable ℱ P (multiWienerCoord 2) :=
    brownianIntegrable_multiWienerCoord
  have hbi_one : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  let M₀ := (hW 0).itoIntegral 1 t
  let M_ito := (hW 0).itoIntegral (multiWienerCoord 2) t
  let M₁ := (hW 1).itoIntegral 1 t
  have hW0_ae : multiWienerCoord 0 t =ᵐ[P] M₀ := by
    have h1 := ((hW 0).itoIntegral_one_indist (hcW 0)).ae_eq_eval t
    filter_upwards [h1] with ω_ hω
    simpa [M₀, multiWienerCoord_zero] using hω.symm
  have hW1_ae : multiWienerCoord 1 t =ᵐ[P] M₁ := by
    have h1 := ((hW 1).itoIntegral_one_indist (hcW 1)).ae_eq_eval t
    filter_upwards [h1] with ω_ hω
    simpa [M₁, multiWienerCoord_zero] using hω.symm
  have hL2_0 : MemLp M₀ 2 P := (hW 0).memLp_itoIntegral (hcW 0) hbi_one t
  have hL2_ito : MemLp M_ito 2 P := (hW 0).memLp_itoIntegral (hcW 0) hbi2 t
  have hL2_1 : MemLp M₁ 2 P := (hW 1).memLp_itoIntegral (hcW 1) hbi_one t
  have hmean0 : (∫ ω_, M₀ ω_ ∂P) = 0 :=
    (hW 0).integral_itoIntegral_eq_zero (hcW 0) hbi_one t
  have hmean_ito : (∫ ω_, M_ito ω_ ∂P) = 0 :=
    (hW 0).integral_itoIntegral_eq_zero (hcW 0) hbi2 t
  have hmean1 : (∫ ω_, M₁ ω_ ∂P) = 0 :=
    (hW 1).integral_itoIntegral_eq_zero (hcW 1) hbi_one t
  have hsq0 : (∫ ω_, (M₀ ω_) ^ 2 ∂P) = (t : ℝ) := by
    rw [(hW 0).integral_sq_itoIntegral (hcW 0) hbi_one t]
    simp [Measure.real, ← univ_prod_univ, Measure.prod_prod]
  have hsq1 : (∫ ω_, (M₁ ω_) ^ 2 ∂P) = (t : ℝ) := by
    rw [(hW 1).integral_sq_itoIntegral (hcW 1) hbi_one t]
    simp [Measure.real, ← univ_prod_univ, Measure.prod_prod]
  have hsq_ito : (∫ ω_, (M_ito ω_) ^ 2 ∂P) = (t : ℝ) ^ 2 / 2 := by
    have hi_prod : Integrable
        (fun p : ℝ≥0 × MultiWienerSpace (Fin 3) ↦ (multiWienerCoord 2 p.1 p.2) ^ 2)
        ((timeMeasure t).prod P) :=
      (hbi2.memLp_timeMeasure t).integrable_sq
    rw [(hW 0).integral_sq_itoIntegral (hcW 0) hbi2 t, integral_prod _ hi_prod]
    have hsec : ∀ s : ℝ≥0, (∫ ω_, (multiWienerCoord (κ := Fin 3) 2 s ω_) ^ 2 ∂P) = (s : ℝ) := by
      intro s
      have h := integral_pow_two_mul_sub_multiWienerCoord (κ := Fin 3) 2
        (zero_le : (0 : ℝ≥0) ≤ s) 1
      simpa [multiWienerCoord_zero, Nat.doubleFactorial] using h
    simp_rw [hsec, timeMeasure_eq_nnvolume_restrict]
    simpa using setIntegral_Ioc_coe_pow_nnvolume t 1
  have horth_0_ito : (∫ ω_, M₀ ω_ * M_ito ω_ ∂P) = 0 := by
    have hi_mul : Integrable (fun p : ℝ≥0 × MultiWienerSpace (Fin 3) ↦
        (1 : ℝ≥0 → MultiWienerSpace (Fin 3) → ℝ) p.1 p.2 * multiWienerCoord 2 p.1 p.2)
        ((timeMeasure t).prod P) :=
      (hbi_one.memLp_timeMeasure t).integrable_mul (hbi2.memLp_timeMeasure t)
    rw [(hW 0).integral_mul_itoIntegral (hcW 0) hbi_one hbi2 t, integral_prod _ hi_mul]
    have hsec : ∀ s : ℝ≥0,
        (∫ ω_, (1 : ℝ≥0 → MultiWienerSpace (Fin 3) → ℝ) s ω_ *
          multiWienerCoord (κ := Fin 3) 2 s ω_ ∂P) = 0 := by
      intro s; simp [(hW 2).toIsPreBrownianReal.integral_eval s]
    simp_rw [hsec, integral_zero]
  have horth_0_1 : (∫ ω_, M₀ ω_ * M₁ ω_ ∂P) = 0 :=
    isCrossOrthogonalBrownian_iff.mp hcross 0 1 (by decide) _ _ hbi_one hbi_one t
  have horth_ito_1 : (∫ ω_, M_ito ω_ * M₁ ω_ ∂P) = 0 :=
    isCrossOrthogonalBrownian_iff.mp hcross 0 1 (by decide) _ _ hbi2 hbi_one t
  let c₀ : ℝ := z 0
  let a₀ : ℝ := -(g * z 1)
  let a_ito : ℝ := -(g * Real.sqrt (2 * κ))
  let a₁ : ℝ := Real.sqrt (2 * κ)
  have hae_sq : (fun ω_ ↦ (linearShearBackwardSDE κ g z t ω_ 0) ^ 2) =ᵐ[P]
      fun ω_ ↦ (c₀ + a₀ * M₀ ω_ + a_ito * M_ito ω_ + a₁ * M₁ ω_) ^ 2 := by
    filter_upwards [hW0_ae, hW1_ae] with ω_ h0 h1
    change (z 0 - g * z 1 * multiWienerCoord 0 t ω_ -
        g * Real.sqrt (2 * κ) * M_ito ω_ + Real.sqrt (2 * κ) * multiWienerCoord 1 t ω_) ^ 2 = _
    rw [h0, h1]
    dsimp [c₀, a₀, a_ito, a₁]
    ring
  rw [integral_congr_ae hae_sq]
  let U : MultiWienerSpace (Fin 3) → ℝ := fun ω_ ↦ a₀ * M₀ ω_ + a_ito * M_ito ω_ + a₁ * M₁ ω_
  have hU_L2 : MemLp U 2 P := ((hL2_0.const_mul a₀).add (hL2_ito.const_mul a_ito)).add
    (hL2_1.const_mul a₁)
  have hU_mean : (∫ ω_, U ω_ ∂P) = 0 := by
    dsimp [U]
    have hu12 : Integrable (fun ω_ ↦ a₀ * M₀ ω_ + a_ito * M_ito ω_) P :=
      ((hL2_0.const_mul a₀).integrable one_le_two).add
        ((hL2_ito.const_mul a_ito).integrable one_le_two)
    rw [integral_add hu12 ((hL2_1.const_mul a₁).integrable one_le_two),
      integral_add ((hL2_0.const_mul a₀).integrable one_le_two)
        ((hL2_ito.const_mul a_ito).integrable one_le_two),
      integral_const_mul, integral_const_mul, integral_const_mul, hmean0, hmean_ito, hmean1]
    ring
  have hU_sq : (∫ ω_, (U ω_) ^ 2 ∂P) =
      a₀ ^ 2 * (t : ℝ) + a_ito ^ 2 * ((t : ℝ) ^ 2 / 2) + a₁ ^ 2 * (t : ℝ) := by
    have hexpU : (fun ω_ ↦ (U ω_) ^ 2) = fun ω_ ↦
        (a₀ ^ 2 * (M₀ ω_) ^ 2 + a_ito ^ 2 * (M_ito ω_) ^ 2 + a₁ ^ 2 * (M₁ ω_) ^ 2) +
          (2 * a₀ * a_ito * (M₀ ω_ * M_ito ω_) + 2 * a₀ * a₁ * (M₀ ω_ * M₁ ω_) +
            2 * a_ito * a₁ * (M_ito ω_ * M₁ ω_)) := by
      ext ω_; dsimp [U]; ring
    have hsq12 : Integrable (fun ω_ ↦ a₀ ^ 2 * (M₀ ω_) ^ 2 + a_ito ^ 2 * (M_ito ω_) ^ 2) P :=
      (hL2_0.integrable_sq.const_mul _).add (hL2_ito.integrable_sq.const_mul _)
    have hi_sq : Integrable (fun ω_ ↦ a₀ ^ 2 * (M₀ ω_) ^ 2 + a_ito ^ 2 * (M_ito ω_) ^ 2 +
        a₁ ^ 2 * (M₁ ω_) ^ 2) P :=
      hsq12.add (hL2_1.integrable_sq.const_mul _)
    have hm0i : Integrable (fun ω_ ↦ 2 * a₀ * a_ito * (M₀ ω_ * M_ito ω_)) P :=
      (hL2_0.integrable_mul hL2_ito).const_mul _
    have hm01 : Integrable (fun ω_ ↦ 2 * a₀ * a₁ * (M₀ ω_ * M₁ ω_)) P :=
      (hL2_0.integrable_mul hL2_1).const_mul _
    have hmi1 : Integrable (fun ω_ ↦ 2 * a_ito * a₁ * (M_ito ω_ * M₁ ω_)) P :=
      (hL2_ito.integrable_mul hL2_1).const_mul _
    have hcr12 : Integrable (fun ω_ ↦ 2 * a₀ * a_ito * (M₀ ω_ * M_ito ω_) +
        2 * a₀ * a₁ * (M₀ ω_ * M₁ ω_)) P :=
      hm0i.add hm01
    have hi_cr : Integrable (fun ω_ ↦ 2 * a₀ * a_ito * (M₀ ω_ * M_ito ω_) +
        2 * a₀ * a₁ * (M₀ ω_ * M₁ ω_) + 2 * a_ito * a₁ * (M_ito ω_ * M₁ ω_)) P :=
      hcr12.add hmi1
    rw [hexpU, integral_add hi_sq hi_cr,
      integral_add hsq12 (hL2_1.integrable_sq.const_mul _),
      integral_add (hL2_0.integrable_sq.const_mul _) (hL2_ito.integrable_sq.const_mul _),
      integral_add hcr12 hmi1, integral_add hm0i hm01]
    simp only [integral_const_mul, hsq0, hsq_ito, hsq1, horth_0_ito, horth_0_1, horth_ito_1]
    ring
  have htot : (fun ω_ ↦ (c₀ + a₀ * M₀ ω_ + a_ito * M_ito ω_ + a₁ * M₁ ω_) ^ 2) =
      fun ω_ ↦ c₀ ^ 2 + 2 * c₀ * U ω_ + (U ω_) ^ 2 := by
    ext ω_; dsimp [U]; ring
  have ht12 : Integrable (fun ω_ ↦ c₀ ^ 2 + 2 * c₀ * U ω_) P :=
    (integrable_const _).add ((hU_L2.integrable one_le_two).const_mul _)
  rw [htot, integral_add ht12 hU_L2.integrable_sq,
    integral_add (integrable_const _) ((hU_L2.integrable one_le_two).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hU_mean, hU_sq]
  dsimp [c₀, a₀, a_ito, a₁]
  have hsqrt_sq : Real.sqrt (2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  calc (z 0) ^ 2 + 2 * z 0 * 0 +
        ((-(g * z 1)) ^ 2 * (t : ℝ) + (-(g * Real.sqrt (2 * κ))) ^ 2 * ((t : ℝ) ^ 2 / 2) +
          Real.sqrt (2 * κ) ^ 2 * (t : ℝ))
      = (z 0) ^ 2 + g ^ 2 * (z 1) ^ 2 * (t : ℝ) +
          g ^ 2 * (Real.sqrt (2 * κ) ^ 2) * ((t : ℝ) ^ 2 / 2) +
          (Real.sqrt (2 * κ) ^ 2) * (t : ℝ) := by ring
    _ = (z 0) ^ 2 + (2 * κ + g ^ 2 * (z 1) ^ 2) * (t : ℝ) + g ^ 2 * κ * (t : ℝ) ^ 2 := by
        rw [hsqrt_sq]; ring

private lemma partialDeriv_fst_sq' (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2) z =
      if i = 0 then 2 * z 0 else 0 := by
  have hproj : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2)
      ((2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z := by
    simpa [nsmul_eq_mul] using hproj.pow 2
  rw [partialDeriv_apply, hsq.fderiv, smul_apply, smul_eq_mul]
  fin_cases i <;> simp

/-- **Feynman–Kac PDE Verification for Quadratic Initial Data with Nonzero Diffusivity**: the
ensemble average $\Psi(x, y, t) = \mathbb{E}[(X^{(x, y)}_1(t))^2]$ of `linearShearBackwardSDE`
solves Equation (8) (`whiteNoiseMomentOp`) and Majda's $N = 1$ Equation (9) (`majdaShearMomentOp 1`)
for all $\kappa \ge 0$, $g \in \mathbb{R}$, and $t \ge 0$. -/
theorem majda_pde_integral_sq_linearShearBackwardSDE {κ : ℝ} (hκ : 0 ≤ κ) (g : ℝ) :
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun z t ↦ (z 0) ^ 2 + (2 * κ + g ^ 2 * (z 1) ^ 2) * t + g ^ 2 * κ * t ^ 2
    (∀ (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0),
      (∫ ω_, (linearShearBackwardSDE κ g z t ω_ 0) ^ 2 ∂(multiWienerMeasure (Fin 3))) =
        Ψ z (t : ℝ)) ∧
    SolvesSpatialEvolution (fun _ ↦ whiteNoiseMomentOp κ g linearShearFlow)
      Ψ (fun z ↦ (z 0) ^ 2) := by
  intro Ψ
  refine ⟨fun z t ↦ integral_sq_linearShearBackwardSDE_fst hκ g z t, ?_⟩
  refine ⟨fun z t ↦ ?_, fun z t ↦ ?_, fun z ↦ by simp [Ψ]⟩
  · dsimp [Ψ]; fun_prop
  · have hd_t : HasDerivAt (fun s ↦ Ψ z s) ((2 * κ + g ^ 2 * (z 1) ^ 2) + 2 * g ^ 2 * κ * t) t := by
      dsimp [Ψ]
      have h1 : HasDerivAt (fun s : ℝ ↦ (z 0) ^ 2 + (2 * κ + g ^ 2 * (z 1) ^ 2) * s)
          (2 * κ + g ^ 2 * (z 1) ^ 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * κ + g ^ 2 * (z 1) ^ 2)).const_add ((z 0) ^ 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ g ^ 2 * κ * s ^ 2) (2 * g ^ 2 * κ * t) t :=
        ((hasDerivAt_pow 2 t).const_mul (g ^ 2 * κ)).congr_deriv (by ring)
      exact h1.add h2
    rw [hd_t.deriv]
    have hΨ_cd : ContDiff ℝ 2 (fun w ↦ Ψ w t) := by
      dsimp [Ψ]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((contDiff_const.add
          (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))).mul
          contDiff_const)).add contDiff_const
    have hp0 : partialDeriv 0 (fun w ↦ Ψ w t) = fun w ↦ 2 * w 0 := by
      ext w
      have hsub : (fun u : EuclideanSpace ℝ (Fin 2) ↦ Ψ u t) =
          fun u ↦ (u 0) ^ 2 + ((2 * κ + g ^ 2 * (u 1) ^ 2) * t + g ^ 2 * κ * t ^ 2) := by
        ext u; dsimp [Ψ]; ring
      have hc1 : DifferentiableAt ℝ
          (fun u : EuclideanSpace ℝ (Fin 2) ↦
            (2 * κ + g ^ 2 * (u 1) ^ 2) * t + g ^ 2 * κ * t ^ 2) w := by
        refine DifferentiableAt.add (DifferentiableAt.mul_const ?_ _) (differentiableAt_const _)
        exact (differentiableAt_const _).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.pow 2).const_mul _)
      have hp1_0 : partialDeriv 0
          (fun u : EuclideanSpace ℝ (Fin 2) ↦
            (2 * κ + g ^ 2 * (u 1) ^ 2) * t + g ^ 2 * κ * t ^ 2) w = 0 := by
        have hd : HasFDerivAt
            (fun u : EuclideanSpace ℝ (Fin 2) ↦
              (2 * κ + g ^ 2 * (u 1) ^ 2) * t + g ^ 2 * κ * t ^ 2)
            ((2 * g ^ 2 * t * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
          have hp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1)
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w :=
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
          have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 1) ^ 2)
              ((2 * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
            simpa [nsmul_eq_mul] using hp.pow 2
          have hm := (((hsq.const_mul (g ^ 2)).const_add (2 * κ)).mul_const t).add_const
            (g ^ 2 * κ * t ^ 2)
          refine hm.congr_fderiv ?_
          ext v; simp [smul_eq_mul]; ring
        rw [partialDeriv_apply, hd.fderiv]
        simp
      have hd0_sq : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0) ^ 2) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.pow 2
      rw [hsub, partialDeriv_add 0 hd0_sq hc1, partialDeriv_fst_sq' 0 w, hp1_0]
      simp
    have hp1 : partialDeriv 1 (fun w ↦ Ψ w t) = fun w ↦ 2 * g ^ 2 * t * w 1 := by
      ext w
      have hd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ Ψ u t)
          ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (2 * g ^ 2 * t * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
        have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0) ^ 2)
            ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w := by
          simpa [nsmul_eq_mul] using
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.pow 2
        have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦
            (2 * κ + g ^ 2 * (u 1) ^ 2) * t + g ^ 2 * κ * t ^ 2)
            ((2 * g ^ 2 * t * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
          have hp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := w)
          have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 1) ^ 2)
              ((2 * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
            simpa [nsmul_eq_mul] using hp.pow 2
          refine ((((hsq.const_mul (g ^ 2)).const_add (2 * κ)).mul_const t).add_const
            (g ^ 2 * κ * t ^ 2)).congr_fderiv ?_
          ext v; simp [smul_eq_mul]; ring
        have hsum : (fun u : EuclideanSpace ℝ (Fin 2) ↦ Ψ u t) =
            fun u ↦ (u 0) ^ 2 + ((2 * κ + g ^ 2 * (u 1) ^ 2) * t + g ^ 2 * κ * t ^ 2) := by
          ext u; dsimp [Ψ]; ring
        rw [hsum]
        exact h0.add h1
      rw [partialDeriv_apply, hd.fderiv]
      simp
    have hp00 : partialDeriv 0 (partialDeriv 0 (fun w ↦ Ψ w t)) z = 2 := by
      rw [hp0]
      have hsm : (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * w 0) =
          fun w ↦ (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) w) := rfl
      rw [hsm, partialDeriv_const_smul 0 2
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt,
        partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 z]
      simp
    have hp11 : partialDeriv 1 (partialDeriv 1 (fun w ↦ Ψ w t)) z = 2 * g ^ 2 * t := by
      rw [hp1]
      have hsm : (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * g ^ 2 * t * w 1) =
          fun w ↦ (2 * g ^ 2 * t) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) w) := rfl
      rw [hsm, partialDeriv_const_smul 1 (2 * g ^ 2 * t)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt,
        partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 1 z]
      simp
    have hadv1 : advectionOp linearShearFlow (fun w ↦ Ψ w t) = fun w ↦ 2 * w 1 * w 0 := by
      ext w
      rw [advectionOp_eq_sum_partialDeriv, Fin.sum_univ_two, hp0, hp1]
      simp; ring
    have hadv2 : advectionOp linearShearFlow
        (advectionOp linearShearFlow (fun w ↦ Ψ w t)) z = 2 * (z 1) ^ 2 := by
      rw [hadv1, advectionOp_eq_sum_partialDeriv, Fin.sum_univ_two]
      have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * w 1 * w 0)
          ((2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
            (2 * z 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z := by
        have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)).const_mul
          2).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z))
        refine h1.congr_fderiv ?_
        ext v; simp [smul_eq_mul]; ring
      rw [partialDeriv_apply, hd0.fderiv]
      simp; ring
    rw [whiteNoiseMomentOp_apply, laplacian_eq_sum_partialDeriv_of_contDiffAt hΨ_cd.contDiffAt,
      Fin.sum_univ_two, hp00, hp11, hadv2]
    ring

/-! ### All-$N$ Brownian Ensemble Realization of Majda's Equation (9) for Linear Initial Data -/

/-- Pathwise random scalar field $T_\omega(x, y, t) = x - g y \tilde{B}_t(\omega)$ obtained from
Equation (4) $T(\mathbf{x}, t) = \mathbb{E}_{\mathbf{B}}[T_I(\mathbf{X}(t))]$ for linear initial
datum $T_I(x, y) = x$ in the 2D linear shear flow $\mathbf{v}(x, y) = (y, 0)$ (holding the white-
noise Brownian motion $\tilde{B}$ fixed and averaging out the independent molecular Brownian motions
$B_1, B_2$). -/
@[expose] def linearShearFeynmanKacLinearX {Ω : Type*} (Btilde : ℝ≥0 → Ω → ℝ) (g : ℝ)
    (ω_ : Ω) (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) : ℝ :=
  z 0 - g * z 1 * Btilde t ω_

@[instance_reducible]
private def coordSigma (k : Fin 3) : MeasurableSpace (MultiWienerSpace (Fin 3)) :=
  MeasurableSpace.comap (fun ω_ : MultiWienerSpace (Fin 3) ↦ ω_ k) inferInstance

private lemma coordSigma_le (k : Fin 3) :
    coordSigma k ≤ (inferInstance : MeasurableSpace (MultiWienerSpace (Fin 3))) :=
  (measurable_pi_apply k).comap_le

private lemma indep_comap_multiWienerCoord {κ : Type*} [Fintype κ] {i j : κ} (hij : i ≠ j) :
    Indep (MeasurableSpace.comap (fun ω_ : MultiWienerSpace κ ↦ ω_ i) inferInstance)
      (MeasurableSpace.comap (fun ω_ : MultiWienerSpace κ ↦ ω_ j) inferInstance)
      (multiWienerMeasure κ) := by
  have hind := iIndepFun_pi (μ := fun _ : κ ↦ stdWienerInfinitePi)
    (X := fun _ (x : SingleWienerSpace) ↦ x) fun _ ↦ measurable_id.aemeasurable
  rw [multiWienerMeasure_def]
  exact hind.iIndep.indep hij

private lemma stronglyMeasurable_comap_multiWienerCoord {κ : Type*} (k : κ) (s : ℝ≥0) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω_ : MultiWienerSpace κ ↦ ω_ k) inferInstance]
      (multiWienerCoord k s) :=
  ((measurable_gluedWienerProcess s).comp
    (comap_measurable (fun ω_ : MultiWienerSpace κ ↦ ω_ k))).stronglyMeasurable

private lemma condExp_finsetSum_eq_zero {Ω ι : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf_int : ∀ i ∈ s, Integrable (f i) μ) (hf_ce : ∀ i ∈ s, μ[f i | m] =ᵐ[μ] 0) :
    μ[fun ω_ ↦ ∑ i ∈ s, f i ω_ | m] =ᵐ[μ] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change μ[0 | m] =ᵐ[μ] 0
    rw [condExp_zero]
  | insert a t ha ih =>
    have hEq : (fun ω_ ↦ ∑ i ∈ insert a t, f i ω_) = f a + fun ω_ ↦ ∑ i ∈ t, f i ω_ := by
      ext ω_; exact Finset.sum_insert ha
    have ht_int : Integrable (fun ω_ ↦ ∑ i ∈ t, f i ω_) μ :=
      integrable_finsetSum t fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi)
    rw [hEq]
    refine (condExp_add (hf_int a (Finset.mem_insert_self a t)) ht_int m).trans ?_
    filter_upwards [hf_ce a (Finset.mem_insert_self a t),
      ih (fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_ce i (Finset.mem_insert_of_mem hi))] with ω_ ha0 ht0
    rw [Pi.add_apply, ha0, ht0, Pi.zero_apply, add_zero]

/-- Conditional expectation identity for Equation (4): averaging the first coordinate of
`linearShearBackwardSDE` over the independent molecular Brownian coordinates `(ω 1, ω 2)` given
the white-noise channel `ω 0` yields `linearShearFeynmanKacLinearX (multiWienerCoord 0)`. -/
theorem condExp_linearShearBackwardSDE_fst_eq_feynmanKacLinearX (κ g : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    (multiWienerMeasure (Fin 3))[fun ω_ ↦ linearShearBackwardSDE κ g z t ω_ 0 |
        MeasurableSpace.comap (fun ω_ : MultiWienerSpace (Fin 3) ↦ ω_ 0) inferInstance] =ᵐ[
      multiWienerMeasure (Fin 3)]
      fun ω_ ↦ linearShearFeynmanKacLinearX (multiWienerCoord 0) g ω_ z t := by
  let P := multiWienerMeasure (Fin 3)
  let ℱ := multiWienerFiltration (Fin 3)
  let hW₀ := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) 0
  let hW₁ := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) 1
  have hind₂₀ : Indep (coordSigma 2) (coordSigma 0) P :=
    indep_comap_multiWienerCoord (by decide : (2 : Fin 3) ≠ 0)
  have hind₁₀ : Indep (coordSigma 1) (coordSigma 0) P :=
    indep_comap_multiWienerCoord (by decide : (1 : Fin 3) ≠ 0)
  let M_ito : MultiWienerSpace (Fin 3) → ℝ := hW₀.itoIntegral (multiWienerCoord 2) t
  have hbi2 : BrownianIntegrable ℱ P (multiWienerCoord 2) := brownianIntegrable_multiWienerCoord
  have hc0 : ∀ᵐ ω_ ∂P, Continuous (fun r ↦ multiWienerCoord (κ := Fin 3) 0 r ω_) :=
    .of_forall (continuous_multiWienerCoord 0)
  have hito_int : Integrable M_ito P := (hW₀.memLp_itoIntegral hc0 hbi2 t).integrable one_le_two
  let n : ℕ → ℕ := fun m ↦ m + 1
  let τ : ℕ → ℕ → ℝ≥0 := fun m j ↦ (j : ℝ≥0) * t / ((m : ℝ≥0) + 1)
  let a : ℕ → ℕ → MultiWienerSpace (Fin 3) → ℝ := fun m j ω_ ↦ multiWienerCoord 2 (τ m j) ω_
  have hτ_mono : ∀ m, Monotone (τ m) := fun m _ _ hij ↦ by dsimp [τ]; gcongr
  have hτ : ∀ m, MonotoneOn (τ m) (Set.Iic (n m)) := fun m ↦ (hτ_mono m).monotoneOn _
  have ha : ∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j) := fun m j _ ↦
    (adapted_multiWienerCoord (κ := Fin 3) 2 (τ m j)).stronglyMeasurable
  have ha₂ : ∀ m j, j < n m → MemLp (a m j) 2 P := fun m j _ ↦ by
    have heq : a m j = fun ω_ ↦ multiWienerCoord (κ := Fin 3) 2 (τ m j) ω_ -
        multiWienerCoord (κ := Fin 3) 2 0 ω_ := by ext ω_; simp [a]
    rw [heq]; exact memLp_sub_multiWienerCoord (κ := Fin 3) 2 (zero_le : (0 : ℝ≥0) ≤ τ m j) 2
  have herr_simple : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ TauCeti.Finance.simpleHolding (τ m) (n m) (a m) p.1 p.2 -
        multiWienerCoord 2 p.1 p.2) 2 ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    let μ := (timeMeasure t).prod P
    have hnorm_le : ∀ m : ℕ, eLpNorm
        (fun p ↦ TauCeti.Finance.simpleHolding (τ m) (n m) (a m) p.1 p.2 -
          multiWienerCoord 2 p.1 p.2) 2 μ ≤
        ENNReal.ofReal (Real.sqrt ((t : ℝ) ^ 2 / ((m : ℝ) + 1))) := by
      intro m
      let f : ℝ≥0 × MultiWienerSpace (Fin 3) → ℝ :=
        fun p ↦ TauCeti.Finance.simpleHolding (τ m) (n m) (a m) p.1 p.2 -
          multiWienerCoord 2 p.1 p.2
      have hsh_mem : MemLp (Function.uncurry (TauCeti.Finance.simpleHolding (τ m) (n m) (a m)))
          2 μ := TauCeti.Finance.memLp_simpleHolding (τ m) (fun j hj ↦ ha₂ m j hj) t
      have hf_mem : MemLp f 2 μ := hsh_mem.sub (hbi2.memLp_timeMeasure t)
      have hsq_nonneg : 0 ≤ ∫ p, (f p) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq_eq : eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ p, (f p) ^ 2 ∂μ) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
          RCLike.ofReal_real_eq_id, id_eq, Real.eNorm_eq_ofReal hsq_nonneg] using
          hf_mem.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) two_ne_zero ENNReal.ofNat_ne_top
      have hτ_zero : τ m 0 = 0 := by simp [τ]
      have hτ_last : τ m (n m) = t := by
        dsimp [τ, n]; have hm0 : (m : ℝ≥0) + 1 ≠ 0 := by positivity
        push_cast; exact mul_div_cancel_left₀ t hm0
      have hint_u : ∀ u ∈ Set.Ioc (0 : ℝ≥0) t,
          (∫ ω_, (f (u, ω_)) ^ 2 ∂P) ≤ (t : ℝ) / ((m : ℝ) + 1) := by
        intro u hu
        have hu' : u ∈ Set.Ioc (τ m 0) (τ m (n m)) := by rwa [hτ_zero, hτ_last]
        obtain ⟨j, hj, hum⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hu'
        have hcongr : (fun ω_ ↦ (f (u, ω_)) ^ 2) = fun ω_ ↦ (multiWienerCoord (κ := Fin 3) 2 u ω_ -
            multiWienerCoord (κ := Fin 3) 2 (τ m j) ω_) ^ 2 := by
          ext ω_; dsimp [f]; rw [TauCeti.Finance.simpleHolding_of_mem_Ioc (hτ m) hj hum]; dsimp [a]
          ring
        rw [hcongr]
        have hsec := integral_pow_two_mul_sub_multiWienerCoord (κ := Fin 3) 2 hum.1.le 1
        simp only [mul_one, pow_one] at hsec
        have hdf : (2 - 1 : ℕ)‼ = 1 := by decide
        rw [hsec, hdf, Nat.cast_one, mul_one]
        have hle1 : (u : ℝ) - (τ m j : ℝ) ≤ (τ m (j + 1) : ℝ) - (τ m j : ℝ) := by
          gcongr; exact hum.2
        have hstep_eq : (τ m (j + 1) : ℝ) - (τ m j : ℝ) = (t : ℝ) / ((m : ℝ) + 1) := by
          dsimp [τ]; push_cast; ring
        linarith
      have hae_Ioc : ∀ᵐ u ∂(timeMeasure t), u ∈ Set.Ioc (0 : ℝ≥0) t := by
        rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
      have hprod_le : ∫ p, (f p) ^ 2 ∂μ ≤ (t : ℝ) ^ 2 / ((m : ℝ) + 1) := by
        rw [integral_prod _ hf_mem.integrable_sq]
        have hmono : (∫ u, (∫ ω_, (f (u, ω_)) ^ 2 ∂P) ∂(timeMeasure t)) ≤
            ∫ _ : ℝ≥0, (t : ℝ) / ((m : ℝ) + 1) ∂(timeMeasure t) := by
          refine integral_mono_ae hf_mem.integrable_sq.integral_prod_left (integrable_const _) ?_
          filter_upwards [hae_Ioc] with u hu; exact hint_u u hu
        have hconst_int : (∫ _ : ℝ≥0, (t : ℝ) / ((m : ℝ) + 1) ∂(timeMeasure t)) =
            (t : ℝ) ^ 2 / ((m : ℝ) + 1) := by
          rw [integral_const, smul_eq_mul, Measure.real_def, timeMeasure_univ, ENNReal.coe_toReal]
          ring
        exact hmono.trans_eq hconst_int
      calc eLpNorm f 2 μ
          = (eLpNorm f 2 μ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
        _ = (ENNReal.ofReal (∫ p, (f p) ^ 2 ∂μ)) ^ (2 : ℝ)⁻¹ := by rw [hsq_eq]
        _ ≤ (ENNReal.ofReal ((t : ℝ) ^ 2 / ((m : ℝ) + 1))) ^ (2 : ℝ)⁻¹ := by gcongr
        _ = ENNReal.ofReal (((t : ℝ) ^ 2 / ((m : ℝ) + 1)) ^ (2 : ℝ)⁻¹) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt ((t : ℝ) ^ 2 / ((m : ℝ) + 1))) := by
            rw [Real.sqrt_eq_rpow, one_div]
    have ht_real : Tendsto (fun m : ℕ ↦ Real.sqrt ((t : ℝ) ^ 2 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (t : ℝ) ^ 2 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
    have ht_enn : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (Real.sqrt ((t : ℝ) ^ 2 / ((m : ℝ) + 1))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp ht_real
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_enn (fun _ ↦ zero_le)
      hnorm_le
  have ht_gains := (hW₀.isBrownianItoIntegral_itoIntegral hc0 hbi2).tendsto_simpleGains
    t n τ a hτ ha ha₂ herr_simple
  have hsg_ce : ∀ m : ℕ, P[TauCeti.Finance.simpleGains (τ m) (n m) (a m) (multiWienerCoord 0) t |
      coordSigma 0] =ᵐ[P] 0 := by
    intro m
    have hsg_eq : TauCeti.Finance.simpleGains (τ m) (n m) (a m) (multiWienerCoord 0) t =
        fun ω_ ↦ ∑ j ∈ Finset.range (n m), a m j ω_ *
          (multiWienerCoord 0 (min (τ m (j + 1)) t) ω_ -
            multiWienerCoord 0 (min (τ m j) t) ω_) := by
      ext ω_; exact TauCeti.Finance.simpleGains_def _ _ _ _ _ _
    have hterm_int : ∀ j ∈ Finset.range (n m), Integrable (fun ω_ ↦ a m j ω_ *
        (multiWienerCoord 0 (min (τ m (j + 1)) t) ω_ -
          multiWienerCoord 0 (min (τ m j) t) ω_)) P := fun j hj ↦
      (ha₂ m j (Finset.mem_range.mp hj)).integrable_mul (show MemLp _ 2 P from
        memLp_sub_multiWienerCoord (κ := Fin 3) 0 (min_le_min_right t (hτ_mono m (Nat.le_succ j)))
          2)
    have hterm_ce : ∀ j ∈ Finset.range (n m), P[fun ω_ ↦ a m j ω_ *
        (multiWienerCoord 0 (min (τ m (j + 1)) t) ω_ -
          multiWienerCoord 0 (min (τ m j) t) ω_) | coordSigma 0] =ᵐ[P] 0 := by
      intro j hj
      have ha_L2 : MemLp (a m j) 2 P := ha₂ m j (Finset.mem_range.mp hj)
      have hg_L2 : MemLp (fun ω_ ↦ multiWienerCoord 0 (min (τ m (j + 1)) t) ω_ -
          multiWienerCoord 0 (min (τ m j) t) ω_) 2 P := memLp_sub_multiWienerCoord (κ := Fin 3) 0
          (min_le_min_right t (hτ_mono m (Nat.le_succ j))) 2
      have hg_sm : StronglyMeasurable[coordSigma 0] (fun ω_ ↦
          multiWienerCoord 0 (min (τ m (j + 1)) t) ω_ -
            multiWienerCoord 0 (min (τ m j) t) ω_) :=
        (stronglyMeasurable_comap_multiWienerCoord 0 _).sub
          (stronglyMeasurable_comap_multiWienerCoord 0 _)
      have ha_ce : P[a m j | coordSigma 0] =ᵐ[P] fun _ ↦ ∫ ω_, a m j ω_ ∂P :=
        condExp_indep_eq (coordSigma_le 2) (coordSigma_le 0)
          (stronglyMeasurable_comap_multiWienerCoord 2 _) hind₂₀
      have ha_mean : (∫ ω_, a m j ω_ ∂P) = 0 :=
        IsPreBrownianReal.integral_eval
          (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) 2).toIsPreBrownianReal (τ m j)
      refine (condExp_mul_of_stronglyMeasurable_right hg_sm (ha_L2.integrable_mul hg_L2)
        (ha_L2.integrable one_le_two)).trans ?_
      filter_upwards [ha_ce] with ω_ hω_; simp [hω_, ha_mean]
    rw [hsg_eq]; exact condExp_finsetSum_eq_zero _ _ hterm_int hterm_ce
  have hito_ce : P[M_ito | coordSigma 0] =ᵐ[P] 0 := by
    have hnorm_le : ∀ m : ℕ, eLpNorm (P[M_ito | coordSigma 0]) 2 P ≤
        eLpNorm (TauCeti.Finance.simpleGains (τ m) (n m) (a m) (multiWienerCoord 0) t - M_ito) 2
          P := by
      intro m
      have hsg_int : Integrable
          (TauCeti.Finance.simpleGains (τ m) (n m) (a m) (multiWienerCoord 0) t) P :=
        (hW₀.memLp_simpleGains (hτ m) (ha m) (ha₂ m) t).integrable one_le_two
      have hsub_ae : P[M_ito | coordSigma 0] =ᵐ[P] P[M_ito -
          TauCeti.Finance.simpleGains (τ m) (n m) (a m) (multiWienerCoord 0) t |
            coordSigma 0] := by
        filter_upwards [(condExp_sub hito_int hsg_int (coordSigma 0)).symm, hsg_ce m] with ω_ h1 h2
        simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2; linarith
      rw [eLpNorm_congr_ae hsub_ae,
        eLpNorm_sub_comm (TauCeti.Finance.simpleGains (τ m) (n m) (a m) (multiWienerCoord 0) t)]
      exact eLpNorm_condExp_le_eLpNorm _ one_le_two
    have hnorm_zero : eLpNorm (P[M_ito | coordSigma 0]) 2 P = 0 :=
      le_antisymm
        (le_of_tendsto_of_tendsto tendsto_const_nhds ht_gains (Eventually.of_forall hnorm_le))
        zero_le
    exact (eLpNorm_eq_zero_iff (by norm_num)).mp hnorm_zero
  have hi0 : Integrable (multiWienerCoord (κ := Fin 3) 0 t) P :=
    hW₀.toIsPreBrownianReal.integrable_eval t
  have hi1 : Integrable (multiWienerCoord (κ := Fin 3) 1 t) P :=
    hW₁.toIsPreBrownianReal.integrable_eval t
  have hbase_sm : StronglyMeasurable[coordSigma 0]
      (fun ω_ ↦ z 0 - g * z 1 * multiWienerCoord 0 t ω_) := stronglyMeasurable_const.sub
      (stronglyMeasurable_const.mul (stronglyMeasurable_comap_multiWienerCoord 0 t))
  have hbase_int : Integrable (fun ω_ ↦ z 0 - g * z 1 * multiWienerCoord 0 t ω_) P :=
    (integrable_const (z 0)).sub (hi0.const_mul _)
  have hbase_ce : P[fun ω_ ↦ z 0 - g * z 1 * multiWienerCoord 0 t ω_ | coordSigma 0] =ᵐ[P]
      fun ω_ ↦ linearShearFeynmanKacLinearX (multiWienerCoord 0) g ω_ z t := by
    rw [condExp_of_stronglyMeasurable (coordSigma_le 0) hbase_sm hbase_int]; rfl
  have hito_scaled_ce : P[fun ω_ ↦ g * Real.sqrt (2 * κ) * M_ito ω_ | coordSigma 0] =ᵐ[P] 0 := by
    refine (condExp_smul (g * Real.sqrt (2 * κ)) M_ito (coordSigma 0)).trans ?_
    filter_upwards [hito_ce] with ω_ hω_; simp [hω_]
  have hm1_ce : P[multiWienerCoord (κ := Fin 3) 1 t | coordSigma 0] =ᵐ[P] 0 := by
    have h1 := condExp_indep_eq (coordSigma_le 1) (coordSigma_le 0)
      (stronglyMeasurable_comap_multiWienerCoord 1 t) hind₁₀
    have hm1_mean : (∫ ω_, multiWienerCoord (κ := Fin 3) 1 t ω_ ∂P) = 0 :=
      hW₁.toIsPreBrownianReal.integral_eval t
    filter_upwards [h1] with ω_ hω_; rw [hω_, hm1_mean, Pi.zero_apply]
  have hw1_scaled_ce :
      P[fun ω_ ↦ Real.sqrt (2 * κ) * multiWienerCoord (κ := Fin 3) 1 t ω_ |
        coordSigma 0] =ᵐ[P] 0 := by
    refine (condExp_smul (Real.sqrt (2 * κ)) (multiWienerCoord (κ := Fin 3) 1 t)
      (coordSigma 0)).trans ?_
    filter_upwards [hm1_ce] with ω_ hω_; simp [hω_]
  have hsub1_ce : P[(fun ω_ ↦ z 0 - g * z 1 * multiWienerCoord 0 t ω_) -
      fun ω_ ↦ g * Real.sqrt (2 * κ) * M_ito ω_ | coordSigma 0] =ᵐ[P]
      fun ω_ ↦ linearShearFeynmanKacLinearX (multiWienerCoord 0) g ω_ z t := by
    refine (condExp_sub hbase_int (hito_int.const_mul _) (coordSigma 0)).trans ?_
    filter_upwards [hbase_ce, hito_scaled_ce] with ω_ hb hi
    rw [Pi.sub_apply, hb, hi, Pi.zero_apply, sub_zero]
  have hsde_eq : (fun ω_ ↦ linearShearBackwardSDE κ g z t ω_ 0) =
      ((fun ω_ ↦ z 0 - g * z 1 * multiWienerCoord 0 t ω_) -
        fun ω_ ↦ g * Real.sqrt (2 * κ) * M_ito ω_) +
        fun ω_ ↦ Real.sqrt (2 * κ) * multiWienerCoord (κ := Fin 3) 1 t ω_ := rfl
  rw [hsde_eq]
  change P[_ | coordSigma 0] =ᵐ[P] _
  refine (condExp_add (hbase_int.sub (hito_int.const_mul _)) (hi1.const_mul _)
    (coordSigma 0)).trans ?_
  filter_upwards [hsub1_ce, hw1_scaled_ce] with ω_ h1 h2
  rw [Pi.add_apply, h1, h2, Pi.zero_apply, add_zero]

/-- Genuine Brownian ensemble $N$-point correlation function
$\Psi_N(\mathbf{z}_1, \dots, \mathbf{z}_N, t) = \int_\Omega \prod_{j=1}^N (x_j - g y_j \tilde{B}_t
(\omega))\,\mathrm{d}P(\omega)$ on any probability space carrying a real Brownian motion
`IsPreBrownianReal Btilde P`. -/
@[expose] def linearShearCorrelatorLinearX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Btilde : ℝ≥0 → Ω → ℝ) (N : ℕ) (g : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) : ℝ :=
  ∫ ω_, ∏ j : Fin N, linearShearFeynmanKacLinearX Btilde g ω_ (zs j) t ∂P

/-- Elementary multilinear shear monomial $\bigl(\prod_{j \notin S} x_j\bigr)
\bigl(\prod_{j \in S} (-g y_j)\bigr)$ in the expansion of $\prod_{j=1}^N (x_j - g y_j w)$. -/
@[expose] def shearPolyTerm {N : ℕ} (g : ℝ) (zs : Fin N → EuclideanSpace ℝ (Fin 2))
    (S : Finset (Fin N)) : ℝ :=
  (∏ j ∈ Sᶜ, zs j 0) * (∏ j ∈ S, (-g * zs j 1))

private lemma prod_linearShear_eq_sum_pow {N : ℕ} (g : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    (∏ j : Fin N, (zs j 0 - g * zs j 1 * w)) =
      ∑ S : Finset (Fin N), shearPolyTerm g zs S * w ^ S.card := by
  have hsub : (∏ j : Fin N, (zs j 0 - g * zs j 1 * w)) =
      ∏ j ∈ (Finset.univ : Finset (Fin N)), (-g * zs j 1 * w + zs j 0) := by
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hsub, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hw : (∏ j ∈ S, (-g * zs j 1 * w)) = (∏ j ∈ S, (-g * zs j 1)) * w ^ S.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hcompl : (Finset.univ : Finset (Fin N)) \ S = Sᶜ := by ext j; simp
  rw [hw, hcompl, shearPolyTerm]
  ring

private lemma integrable_pow_nat {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {X : Ω' → ℝ} {k : ℕ} (h : MemLp X (k : ℝ≥0) μ) :
    Integrable (fun ω_ ↦ (X ω_) ^ k) μ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hnorm := h.integrable_norm_rpow (by exact_mod_cast hk) ENNReal.coe_ne_top
    refine hnorm.mono' (h.aestronglyMeasurable.pow k) (ae_of_all _ fun ω_ ↦ ?_)
    have hcoe : ENNReal.toReal ((k : ℝ≥0) : ℝ≥0∞) = ((k : ℕ) : ℝ) := by simp
    rw [hcoe, Real.rpow_natCast, norm_pow]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum' t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Closed-form polynomial expansion of `linearShearCorrelatorLinearX` for any `IsPreBrownianReal
Btilde P` and any $N \in \mathbb{N}$ via even Gaussian double-factorial moments. -/
theorem linearShearCorrelatorLinearX_eq_even_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Btilde : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal Btilde P)
    (N : ℕ) (g : ℝ) (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    linearShearCorrelatorLinearX P Btilde N g zs t =
      ∑ S : Finset (Fin N),
        if Even S.card then
          shearPolyTerm g zs S * ((t : ℝ) ^ (S.card / 2) * ((S.card - 1 : ℕ)‼ : ℝ))
        else 0 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hlaw := hB.hasLaw_eval t
  have hexp : (fun ω_ ↦ ∏ j : Fin N, linearShearFeynmanKacLinearX Btilde g ω_ (zs j) t) =
      fun ω_ ↦ ∑ S : Finset (Fin N), shearPolyTerm g zs S * (Btilde t ω_) ^ S.card := by
    ext ω_; exact prod_linearShear_eq_sum_pow g zs (Btilde t ω_)
  rw [linearShearCorrelatorLinearX, hexp, integral_finset_sum' _ _ fun S _ ↦ ?_]
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_const_mul]
    have hmom_map : (∫ ω_, (Btilde t ω_) ^ S.card ∂P) =
        ∫ w, w ^ S.card ∂(gaussianReal 0 t) :=
      hlaw.integral_comp (f := fun w : ℝ ↦ w ^ S.card) (by fun_prop)
    rw [hmom_map]
    rcases Nat.even_or_odd S.card with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hev : Even S.card := ⟨m, hm⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
      have h2m : S.card = 2 * m := by omega
      have hdiv : S.card / 2 = m := by omega
      rw [hdiv, h2m]
      have hm_even := integral_sub_pow_two_mul_gaussianReal 0 t m
      simp only [sub_zero] at hm_even
      rw [hm_even]
    · have hnot : ¬ Even S.card := by rw [Nat.not_even_iff_odd]; exact ⟨m, hm⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hm]
      have hm_odd := centralMoment_id_two_mul_add_one_gaussianReal 0 t m
      simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
        sub_zero] at hm_odd
      rw [hm_odd, mul_zero]
  · exact (integrable_pow_nat (hlaw.memLp (memLp_id_gaussianReal' (S.card : ℝ≥0)
      (by simp)))).const_mul _

/-- Explicit $N = 2$ two-point correlation function $\Psi_2((x_1, y_1), (x_2, y_2), t) =
x_1 x_2 + g^2 y_1 y_2 t$ on any probability space with `IsPreBrownianReal Btilde P`. -/
theorem linearShearCorrelatorLinearX_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Btilde : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal Btilde P)
    (g : ℝ) (zs : Fin 2 → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    linearShearCorrelatorLinearX P Btilde 2 g zs t =
      zs 0 0 * zs 1 0 + g ^ 2 * zs 0 1 * zs 1 1 * (t : ℝ) := by
  rw [linearShearCorrelatorLinearX_eq_even_sum hB]
  let s0 : Finset (Fin 2) := {0}
  let s1 : Finset (Fin 2) := {1}
  let s01 : Finset (Fin 2) := {0, 1}
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, s0, s1, s01} := by decide
  rw [huniv,
    Finset.sum_insert (by decide : (∅ : Finset (Fin 2)) ∉ ({s0, s1, s01} : Finset _)),
    Finset.sum_insert (by decide : s0 ∉ ({s1, s01} : Finset _)),
    Finset.sum_insert (by decide : s1 ∉ ({s01} : Finset _)),
    Finset.sum_singleton]
  have hc0 : (∅ : Finset (Fin 2)).card = 0 := rfl
  have hc1 : s0.card = 1 := rfl
  have hc2 : s1.card = 1 := rfl
  have hc12 : s01.card = 2 := by decide
  rw [hc0, hc1, hc2, hc12]
  have h_emp : shearPolyTerm g zs ∅ = zs 0 0 * zs 1 0 := by
    simp [shearPolyTerm, Fin.prod_univ_two]
  have h_full : shearPolyTerm g zs s01 = g ^ 2 * zs 0 1 * zs 1 1 := by
    have hc : s01ᶜ = ∅ := by decide
    rw [shearPolyTerm, hc, Finset.prod_empty, one_mul,
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    ring
  simp only [Nat.even_iff, h_emp, h_full]
  norm_num

private lemma majdaShearAdvectionOp_prod_linear (N : ℕ) (g w : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) :
    majdaShearAdvectionOp N (fun us ↦ ∏ k : Fin N, (us k 0 - g * us k 1 * w)) zs =
      ∑ j : Fin N, zs j 1 * ∏ k ∈ Finset.univ.erase j, (zs k 0 - g * zs k 1 * w) := by
  classical
  rw [majdaShearAdvectionOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hsmul : ∀ c : ℝ,
      partialDeriv 0 (fun u : EuclideanSpace ℝ (Fin 2) ↦ c * (u 0 - g * u 1 * w)) (zs j) =
        c * partialDeriv 0 (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 - g * u 1 * w) (zs j) := by
    intro c
    have hd : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 - g * u 1 * w) (zs j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.sub
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.const_mul g).mul_const w)
    have hmul : (fun u : EuclideanSpace ℝ (Fin 2) ↦ c * (u 0 - g * u 1 * w)) =
        fun u ↦ c • (u 0 - g * u 1 * w) := rfl
    rw [hmul, partialDeriv_const_smul 0 c hd, smul_eq_mul]
  rw [slotLiftOp_prod j (fun _ u ↦ u 0 - g * u 1 * w) zs hsmul]
  have hp0 : partialDeriv 0 (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 - g * u 1 * w) (zs j) = 1 := by
    have hd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 - g * u 1 * w)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
          (g * w) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (zs j) := by
      have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := zs j)
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
        (x := zs j).const_mul g).mul_const w
      refine (h0.sub h1).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    rw [partialDeriv_apply, hd.fderiv]
    simp
  rw [hp0, one_mul]

private lemma deriv_prod_linear_eq_neg_g_majdaAdvection (N : ℕ) (g w : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun r ↦ ∏ k : Fin N, (zs k 0 - g * zs k 1 * r))
      ((-g) * majdaShearAdvectionOp N
        (fun us ↦ ∏ k : Fin N, (us k 0 - g * us k 1 * w)) zs) w := by
  classical
  have hd : HasDerivAt (fun r ↦ ∏ k : Fin N, (zs k 0 - g * zs k 1 * r))
      (∑ j : Fin N, (∏ k ∈ Finset.univ.erase j, (zs k 0 - g * zs k 1 * w)) *
        (-g * zs j 1)) w := by
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun k r ↦ zs k 0 - g * zs k 1 * r)
      (fun k _ ↦ show HasDerivAt (fun r ↦ zs k 0 - g * zs k 1 * r) (-g * zs k 1) w from by
        have hlin : HasDerivAt (fun r ↦ g * zs k 1 * r) (g * zs k 1) w := by
          simpa using (hasDerivAt_id w).const_mul (g * zs k 1)
        exact (hlin.const_sub (zs k 0)).congr_deriv (by ring))
  refine hd.congr_deriv ?_
  rw [majdaShearAdvectionOp_prod_linear, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma nPointLaplacian_shearPolyTerm {N : ℕ} (g : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (S : Finset (Fin N)) :
    nPointSumOp N (fun f ↦ Δ f) (fun us ↦ shearPolyTerm g us S) zs = 0 := by
  classical
  rw [nPointSumOp_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [slotLiftOp_apply]
  by_cases hj : j ∈ Sᶜ
  · let c : ℝ := (∏ l ∈ Sᶜ.erase j, zs l 0) * (∏ l ∈ S, (-g * zs l 1))
    have hfn : (fun u : EuclideanSpace ℝ (Fin 2) ↦
        shearPolyTerm g (Function.update zs j u) S) = fun u ↦ c • u 0 := by
      ext u; dsimp [shearPolyTerm, c]
      rw [← Finset.mul_prod_erase Sᶜ _ hj, Function.update_self]
      have h1 : (∏ l ∈ Sᶜ.erase j, Function.update zs j u l 0) = ∏ l ∈ Sᶜ.erase j, zs l 0 :=
        Finset.prod_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      have h2 : (∏ l ∈ S, -g * Function.update zs j u l 1) = ∏ l ∈ S, (-g * zs l 1) :=
        Finset.prod_congr rfl fun l hl ↦ by
          have hlj : l ≠ j := fun h ↦ Finset.mem_compl.mp hj (h ▸ hl)
          rw [Function.update_of_ne hlj]
      rw [h1, h2]; ring
    have hcd : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ c • u 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.const_smul c
    rw [hfn, laplacian_eq_sum_partialDeriv_of_contDiffAt hcd.contDiffAt]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hp1 : partialDeriv i (fun u : EuclideanSpace ℝ (Fin 2) ↦ c • u 0) =
        fun _ ↦ c * (EuclideanSpace.single i (1 : ℝ) 0) := by
      ext u
      have hsm : (fun u : EuclideanSpace ℝ (Fin 2) ↦ c • u 0) =
          fun u ↦ c • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) u) := rfl
      rw [hsm, partialDeriv_const_smul i c
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt,
        partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) i u]
      rfl
    rw [hp1, partialDeriv_const]
  · have hjS : j ∈ S := by simpa using hj
    let c : ℝ := (∏ l ∈ Sᶜ, zs l 0) * (∏ l ∈ S.erase j, (-g * zs l 1)) * (-g)
    have hfn : (fun u : EuclideanSpace ℝ (Fin 2) ↦
        shearPolyTerm g (Function.update zs j u) S) = fun u ↦ c • u 1 := by
      ext u; dsimp [shearPolyTerm, c]
      have h1 : (∏ l ∈ Sᶜ, Function.update zs j u l 0) = ∏ l ∈ Sᶜ, zs l 0 :=
        Finset.prod_congr rfl fun l hl ↦ by
          have hlj : l ≠ j := fun h ↦ (Finset.mem_compl.mp hl) (h ▸ hjS)
          rw [Function.update_of_ne hlj]
      rw [h1, ← Finset.mul_prod_erase S _ hjS, Function.update_self]
      have h2 : (∏ l ∈ S.erase j, -g * Function.update zs j u l 1) =
          ∏ l ∈ S.erase j, (-g * zs l 1) :=
        Finset.prod_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [h2]; ring
    have hcd : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ c • u 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.const_smul c
    rw [hfn, laplacian_eq_sum_partialDeriv_of_contDiffAt hcd.contDiffAt]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hp1 : partialDeriv i (fun u : EuclideanSpace ℝ (Fin 2) ↦ c • u 1) =
        fun _ ↦ c * (EuclideanSpace.single i (1 : ℝ) 1) := by
      ext u
      have hsm : (fun u : EuclideanSpace ℝ (Fin 2) ↦ c • u 1) =
          fun u ↦ c • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) u) := rfl
      rw [hsm, partialDeriv_const_smul i c
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt,
        partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) i u]
      rfl
    rw [hp1, partialDeriv_const]

/-- Smooth real-time extension of `linearShearCorrelatorLinearX` matching the Brownian ensemble
average at every $t \in \mathbb{R}_{\ge 0}$. -/
@[expose] def linearShearCorrelatorReal (N : ℕ) (g : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∑ S : Finset (Fin N),
    if Even S.card then
      shearPolyTerm g zs S * (t ^ (S.card / 2) * ((S.card - 1 : ℕ)‼ : ℝ))
    else 0

theorem linearShearCorrelatorLinearX_eq_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Btilde : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal Btilde P)
    (N : ℕ) (g : ℝ) (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    linearShearCorrelatorLinearX P Btilde N g zs t =
      linearShearCorrelatorReal N g zs (t : ℝ) :=
  linearShearCorrelatorLinearX_eq_even_sum hB N g zs t

/-- Derivative in $w$ of `majdaShearAdvectionOp N` applied to the factorized shear product
$p(w) = \prod_k (x_k - g y_k w)$, yielding $(-g)$ times the squared shear advection operator. -/
private lemma majdaShearAdvectionOp_sq_prod_linear (N : ℕ) (g w : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt
      (fun r ↦ majdaShearAdvectionOp N (fun us ↦ ∏ k : Fin N, (us k 0 - g * us k 1 * r)) zs)
      ((-g) * majdaShearAdvectionOp N (majdaShearAdvectionOp N
        (fun us ↦ ∏ k : Fin N, (us k 0 - g * us k 1 * w))) zs) w := by
  classical
  have hfn : (fun r ↦ majdaShearAdvectionOp N
        (fun us ↦ ∏ k : Fin N, (us k 0 - g * us k 1 * r)) zs) =
      fun r ↦ ∑ j : Fin N, zs j 1 * ∏ k ∈ Finset.univ.erase j, (zs k 0 - g * zs k 1 * r) := by
    ext r; exact majdaShearAdvectionOp_prod_linear N g r zs
  rw [hfn]
  have hd : HasDerivAt
      (fun r ↦ ∑ j : Fin N, zs j 1 * ∏ k ∈ Finset.univ.erase j, (zs k 0 - g * zs k 1 * r))
      (∑ j : Fin N, zs j 1 * ∑ i ∈ Finset.univ.erase j,
        (∏ k ∈ (Finset.univ.erase j).erase i, (zs k 0 - g * zs k 1 * w)) * (-g * zs i 1)) w := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    refine HasDerivAt.const_mul (zs j 1) ?_
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ.erase j)
      (f := fun i r ↦ zs i 0 - g * zs i 1 * r)
      (fun i _ ↦ show HasDerivAt (fun r ↦ zs i 0 - g * zs i 1 * r) (-g * zs i 1) w from by
        have hlin : HasDerivAt (fun r ↦ g * zs i 1 * r) (g * zs i 1) w := by
          simpa using (hasDerivAt_id w).const_mul (g * zs i 1)
        exact (hlin.const_sub (zs i 0)).congr_deriv (by ring))
  refine hd.congr_deriv ?_
  have hrhs_eq : majdaShearAdvectionOp N
        (fun us ↦ ∏ k : Fin N, (us k 0 - g * us k 1 * w)) =
      fun us ↦ ∑ j : Fin N, us j 1 * ∏ k ∈ Finset.univ.erase j, (us k 0 - g * us k 1 * w) := by
    ext us; exact majdaShearAdvectionOp_prod_linear N g w us
  rw [hrhs_eq, majdaShearAdvectionOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hslot_sum : slotLiftOp j (partialDeriv 0)
        (fun us ↦ ∑ i : Fin N, us i 1 * ∏ k ∈ Finset.univ.erase i, (us k 0 - g * us k 1 * w))
        zs =
      ∑ i ∈ Finset.univ.erase j, zs i 1 *
        ∏ k ∈ (Finset.univ.erase j).erase i, (zs k 0 - g * zs k 1 * w) := by
    rw [slotLiftOp_apply]
    have hdiff_i : ∀ i : Fin N, DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (Function.update zs j u i 1) *
          ∏ k ∈ Finset.univ.erase i,
            (Function.update zs j u k 0 - g * Function.update zs j u k 1 * w)) (zs j) := by
      intro i
      by_cases hij : i = j
      · subst hij
        have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (Function.update zs i u i 1) *
              ∏ k ∈ Finset.univ.erase i,
                (Function.update zs i u k 0 - g * Function.update zs i u k 1 * w)) =
            fun u ↦ (∏ k ∈ Finset.univ.erase i, (zs k 0 - g * zs k 1 * w)) * u 1 := by
          ext u
          have hp : (∏ k ∈ Finset.univ.erase i,
              (Function.update zs i u k 0 - g * Function.update zs i u k 1 * w)) =
              ∏ k ∈ Finset.univ.erase i, (zs k 0 - g * zs k 1 * w) :=
            Finset.prod_congr rfl fun k hk ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          rw [Function.update_self, hp, mul_comm]
        rw [heq]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.const_mul _
      · have hj_in : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
        have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (Function.update zs j u i 1) *
              ∏ k ∈ Finset.univ.erase i,
                (Function.update zs j u k 0 - g * Function.update zs j u k 1 * w)) =
            fun u ↦ (zs i 1 * ∏ k ∈ (Finset.univ.erase i).erase j,
              (zs k 0 - g * zs k 1 * w)) * (u 0 - g * u 1 * w) := by
          ext u
          rw [Function.update_of_ne hij, ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_in,
            Function.update_self]
          have hp : (∏ k ∈ (Finset.univ.erase i).erase j,
              (Function.update zs j u k 0 - g * Function.update zs j u k 1 * w)) =
              ∏ k ∈ (Finset.univ.erase i).erase j, (zs k 0 - g * zs k 1 * w) :=
            Finset.prod_congr rfl fun k hk ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          rw [hp]; ring
        rw [heq]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.sub
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.const_mul g).mul_const
            w)).const_mul _
    rw [partialDeriv_sum (f := fun i u ↦ (Function.update zs j u i 1) *
        ∏ k ∈ Finset.univ.erase i,
          (Function.update zs j u k 0 - g * Function.update zs j u k 1 * w))
        Finset.univ 0 (fun i _ ↦ hdiff_i i)]
    have hterm : ∀ i : Fin N,
        partialDeriv 0 (fun u : EuclideanSpace ℝ (Fin 2) ↦ (Function.update zs j u i 1) *
          ∏ k ∈ Finset.univ.erase i,
            (Function.update zs j u k 0 - g * Function.update zs j u k 1 * w)) (zs j) =
        if i = j then 0 else zs i 1 *
          ∏ k ∈ (Finset.univ.erase j).erase i, (zs k 0 - g * zs k 1 * w) := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hconst : (fun u : EuclideanSpace ℝ (Fin 2) ↦
            ∏ k ∈ Finset.univ.erase i,
              (Function.update zs i u k 0 - g * Function.update zs i u k 1 * w)) =
            fun _ ↦ ∏ k ∈ Finset.univ.erase i, (zs k 0 - g * zs k 1 * w) := by
          ext u
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        let C : ℝ := ∏ k ∈ Finset.univ.erase i, (zs k 0 - g * zs k 1 * w)
        have hfn_j : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (Function.update zs i u i 1) *
              ∏ k ∈ Finset.univ.erase i,
                (Function.update zs i u k 0 - g * Function.update zs i u k 1 * w)) =
            fun u ↦ C • u 1 := by
          ext u; rw [congrFun hconst u, Function.update_self]; simp [C, smul_eq_mul, mul_comm]
        rw [hfn_j]
        have hsm : (fun u : EuclideanSpace ℝ (Fin 2) ↦ C • u 1) =
            fun u ↦ C • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) u) := rfl
        rw [hsm, partialDeriv_const_smul 0 C
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt,
          partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 (zs i)]
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        have hj_in : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
        let rest : ℝ := ∏ k ∈ (Finset.univ.erase i).erase j, (zs k 0 - g * zs k 1 * w)
        have hfn_i : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (Function.update zs j u i 1) *
              ∏ k ∈ Finset.univ.erase i,
                (Function.update zs j u k 0 - g * Function.update zs j u k 1 * w)) =
            fun u ↦ (zs i 1 * rest) • (u 0 - g * u 1 * w) := by
          ext u
          rw [Function.update_of_ne hij, ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_in,
            Function.update_self]
          have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
              (Function.update zs j u k 0 - g * Function.update zs j u k 1 * w)) = rest := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          rw [hrest, smul_eq_mul]; ring
        have hd_sub : DifferentiableAt ℝ
            (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 - g * u 1 * w) (zs j) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.sub
            (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.const_mul g).mul_const w)
        have hp0 : partialDeriv 0
            (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 - g * u 1 * w) (zs j) = 1 := by
          have hd0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 - g * u 1 * w)
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
                (g * w) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (zs j) := by
            have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := zs j)
            have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
              (x := zs j).const_mul g).mul_const w
            refine (h0.sub h1).congr_fderiv ?_
            ext v; simp [smul_eq_mul]; ring
          rw [partialDeriv_apply, hd0.fderiv]
          simp
        rw [hfn_i, partialDeriv_const_smul 0 (zs i 1 * rest) hd_sub, hp0, smul_eq_mul, mul_one]
        congr 1
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext k; simp [and_comm]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact ite_eq_right_iff.mpr fun hij ↦ absurd hij (Finset.ne_of_mem_erase hi)
  rw [hslot_sum]
  calc zs j 1 * ∑ i ∈ Finset.univ.erase j,
        (∏ k ∈ (Finset.univ.erase j).erase i, (zs k 0 - g * zs k 1 * w)) * (-g * zs i 1)
      = zs j 1 * ∑ i ∈ Finset.univ.erase j, (-g) *
          (zs i 1 * ∏ k ∈ (Finset.univ.erase j).erase i, (zs k 0 - g * zs k 1 * w)) := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = -g * (zs j 1 * ∑ i ∈ Finset.univ.erase j,
          zs i 1 * ∏ k ∈ (Finset.univ.erase j).erase i, (zs k 0 - g * zs k 1 * w)) := by
        rw [← Finset.mul_sum]; ring

private def correlatorCoeff (t : ℝ) (k : ℕ) : ℝ :=
  if Even k then t ^ (k / 2) * ((k - 1 : ℕ)‼ : ℝ) else 0

private lemma linearShearCorrelatorReal_eq_sum_coeff (N : ℕ) (g : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    linearShearCorrelatorReal N g zs t =
      ∑ S : Finset (Fin N), shearPolyTerm g zs S * correlatorCoeff t S.card := by
  rw [linearShearCorrelatorReal]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : Even S.card <;> simp [correlatorCoeff, hS]

private lemma hasDerivAt_correlatorCoeff (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ correlatorCoeff s k)
      ((1 / 2 : ℝ) * (k : ℝ) * (((k - 1 : ℕ) : ℝ) * correlatorCoeff t (k - 2))) t := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rcases m with _ | n
    · simp only [Nat.add_zero] at hm; subst hm
      have hfn : (fun s ↦ correlatorCoeff s 0) = fun _ ↦ 1 := by
        ext s; simp [correlatorCoeff]
      rw [hfn]
      exact (hasDerivAt_const t (1 : ℝ)).congr_deriv (by simp)
    · have hk2 : k = 2 * (n + 1) := by omega
      have hev : Even k := ⟨n + 1, by omega⟩
      have hdiv : k / 2 = n + 1 := by omega
      have hfn : (fun s ↦ correlatorCoeff s k) =
          fun s ↦ s ^ (n + 1) * (((k - 1 : ℕ)‼ : ℝ)) := by
        ext s; simp [correlatorCoeff, hev, hdiv]
      rw [hfn]
      refine ((hasDerivAt_pow (n + 1) t).mul_const (((k - 1 : ℕ)‼ : ℝ))).congr_deriv ?_
      have hn1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      have hk_sub1 : k - 1 = 2 * n + 1 := by omega
      have hk_sub2 : k - 2 = 2 * n := by omega
      have hev2 : Even (2 * n) := ⟨n, by omega⟩
      have hdiv2 : (2 * n) / 2 = n := by omega
      have hdf : ((2 * n + 1)‼ : ℝ) =
          ((2 * n + 1 : ℕ) : ℝ) * (((2 * n - 1 : ℕ)‼ : ℝ)) := by
        exact_mod_cast Nat.doubleFactorial_add_one (2 * n)
      rw [hn1, hk_sub1, hk_sub2, hdf]
      simp only [correlatorCoeff, hev2, ↓reduceIte, hdiv2, hk2]
      push_cast
      ring
  · have hnot : ¬ Even k := by rw [Nat.not_even_iff_odd]; exact ⟨m, hm⟩
    have hfn : (fun s ↦ correlatorCoeff s k) = fun _ ↦ 0 := by
      ext s; simp [correlatorCoeff, hnot]
    rw [hfn]
    refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
    rcases m with _ | n
    · subst hm; simp
    · have hk2 : k - 2 = 2 * n + 1 := by omega
      have hnot2 : ¬ Even (2 * n + 1) := by
        rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
      rw [hk2]
      simp [correlatorCoeff, hnot2]

private def shearPolyUpdateCLM {N : ℕ} (g : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) (S : Finset (Fin N)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  if j ∈ S then
    (((∏ l ∈ Sᶜ, zs l 0) * (∏ l ∈ S.erase j, (-g * zs l 1)) * (-g))) •
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  else
    ((∏ l ∈ Sᶜ.erase j, zs l 0) * (∏ l ∈ S, (-g * zs l 1))) •
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)

private lemma shearPolyUpdateCLM_apply {N : ℕ} (g : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) (S : Finset (Fin N))
    (u : EuclideanSpace ℝ (Fin 2)) :
    shearPolyUpdateCLM g zs j S u = shearPolyTerm g (Function.update zs j u) S := by
  classical
  dsimp [shearPolyUpdateCLM, shearPolyTerm]
  by_cases hj : j ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    have h1 : (∏ l ∈ Sᶜ, Function.update zs j u l 0) = ∏ l ∈ Sᶜ, zs l 0 :=
      Finset.prod_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (fun h ↦ by subst h; exact Finset.mem_compl.mp hl hj)]
    have h2 : (∏ l ∈ S.erase j, -g * Function.update zs j u l 1) =
        ∏ l ∈ S.erase j, (-g * zs l 1) :=
      Finset.prod_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [h1, ← Finset.mul_prod_erase S _ hj, Function.update_self, h2]
    change ((∏ l ∈ Sᶜ, zs l 0) * (∏ l ∈ S.erase j, (-g * zs l 1)) * (-g)) * u 1 = _
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hj
    have h1 : (∏ l ∈ Sᶜ.erase j, Function.update zs j u l 0) = ∏ l ∈ Sᶜ.erase j, zs l 0 :=
      Finset.prod_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    have h2 : (∏ l ∈ S, -g * Function.update zs j u l 1) = ∏ l ∈ S, (-g * zs l 1) :=
      Finset.prod_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (fun h ↦ by subst h; exact hj hl)]
    rw [← Finset.mul_prod_erase Sᶜ _ hjc, Function.update_self, h1, h2]
    change ((∏ l ∈ Sᶜ.erase j, zs l 0) * (∏ l ∈ S, (-g * zs l 1))) * u 0 = _
    ring

private lemma nPointLaplacian_linearShearCorrelatorReal (N : ℕ) (g : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    nPointSumOp N (fun f ↦ Δ f) (fun us ↦ linearShearCorrelatorReal N g us t) zs = 0 := by
  rw [nPointSumOp_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [slotLiftOp_apply]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ∑ S : Finset (Fin N), correlatorCoeff t S.card • shearPolyUpdateCLM g zs j S
  have hfn : (fun u ↦ linearShearCorrelatorReal N g (Function.update zs j u) t) = ⇑L := by
    ext u
    rw [linearShearCorrelatorReal_eq_sum_coeff]
    simp only [L, sum_apply, smul_apply, smul_eq_mul, shearPolyUpdateCLM_apply, mul_comm]
  rw [hfn, laplacian_eq_sum_partialDeriv_of_contDiffAt L.contDiff.contDiffAt]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hp : partialDeriv i (⇑L) = fun _ ↦ L (EuclideanSpace.single i 1) := by
    ext u; exact partialDeriv_clm L i u
  rw [hp, partialDeriv_const]

private lemma neg_g_majdaShearAdvectionOp_sum_shearPolyTerm {N : ℕ} (g : ℝ) (c : ℕ → ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (-g) * majdaShearAdvectionOp N
        (fun us ↦ ∑ S : Finset (Fin N), shearPolyTerm g us S * c S.card) zs =
      ∑ U : Finset (Fin N),
        shearPolyTerm g zs U * ((U.card : ℝ) * c (U.card - 1)) := by
  classical
  rw [majdaShearAdvectionOp_apply, Finset.mul_sum]
  have hslot : ∀ j : Fin N,
      -g * (zs j 1 * slotLiftOp j (partialDeriv 0)
        (fun us ↦ ∑ S : Finset (Fin N), shearPolyTerm g us S * c S.card) zs) =
      ∑ U : Finset (Fin N),
        if j ∈ U then shearPolyTerm g zs U * c (U.card - 1) else 0 := by
    intro j
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      ∑ S : Finset (Fin N), c S.card • shearPolyUpdateCLM g zs j S
    have hfn : (fun u ↦ ∑ S : Finset (Fin N),
        shearPolyTerm g (Function.update zs j u) S * c S.card) = ⇑L := by
      ext u
      simp only [L, sum_apply, smul_apply, smul_eq_mul, shearPolyUpdateCLM_apply, mul_comm]
    rw [slotLiftOp_apply, hfn, partialDeriv_clm L 0 (zs j)]
    simp only [L, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    have hterm : ∀ S : Finset (Fin N),
        -g * (zs j 1 * (c S.card * shearPolyUpdateCLM g zs j S (EuclideanSpace.single 0 1))) =
        if j ∉ S then shearPolyTerm g zs (insert j S) * c S.card else 0 := by
      intro S
      dsimp [shearPolyUpdateCLM]
      by_cases hj : j ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
          ite_eq_right_iff.mpr fun h ↦ absurd hj h]
        change -g * (zs j 1 * (c S.card * (_ * (EuclideanSpace.single 0 (1 : ℝ)) 1))) = 0
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
          ite_eq_left_iff.mpr fun h ↦ absurd hj h]
        change -g * (zs j 1 * (c S.card *
          (((∏ l ∈ Sᶜ.erase j, zs l 0) * (∏ l ∈ S, (-g * zs l 1))) *
            (EuclideanSpace.single 0 (1 : ℝ)) 0))) = _
        have hcompl : (insert j S)ᶜ = Sᶜ.erase j := by ext l; simp
        rw [shearPolyTerm, hcompl, Finset.prod_insert hj]
        simp only [PiLp.single_apply, ↓reduceIte]
        ring
    simp_rw [hterm]
    rw [← Finset.sum_filter (p := fun S ↦ j ∉ S), ← Finset.sum_filter (p := fun U ↦ j ∈ U)]
    refine Finset.sum_bij' (fun S _ ↦ insert j S) (fun U _ ↦ U.erase j)
      (fun S _ ↦ ?_) (fun U _ ↦ ?_) (fun S hS ↦ ?_) (fun U hU ↦ ?_) (fun S hS ↦ ?_)
    · simp
    · simp
    · exact Finset.erase_insert (Finset.mem_filter.mp hS).2
    · exact Finset.insert_erase (Finset.mem_filter.mp hU).2
    · have hjS : j ∉ S := (Finset.mem_filter.mp hS).2
      rw [Finset.card_insert_of_notMem hjS, Nat.add_sub_cancel]
  simp_rw [hslot]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun j : Fin N ↦ j ∈ U) = U := by ext j; simp
  rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma half_g_sq_majdaShearAdvectionOp_sq_sum {N : ℕ} (g : ℝ) (c : ℕ → ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (g ^ 2 / 2) * majdaShearAdvectionOp N (majdaShearAdvectionOp N
        (fun us ↦ ∑ S : Finset (Fin N), shearPolyTerm g us S * c S.card)) zs =
      ∑ V : Finset (Fin N),
        shearPolyTerm g zs V *
          ((1 / 2 : ℝ) * (V.card : ℝ) * (((V.card - 1 : ℕ) : ℝ) * c (V.card - 2))) := by
  by_cases hg : g = 0
  · subst hg
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul]
    symm
    refine Finset.sum_eq_zero fun V _ ↦ ?_
    rcases V.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
    · simp
    · have hV : shearPolyTerm 0 zs V = 0 := by
        rw [shearPolyTerm, ← Finset.mul_prod_erase V _ hj₀]
        simp
      rw [hV, zero_mul]
  · have hneg : -g ≠ 0 := neg_ne_zero.mpr hg
    let c₁ : ℕ → ℝ := fun m ↦ (-g)⁻¹ * ((m : ℝ) * c (m - 1))
    have h1 : majdaShearAdvectionOp N
          (fun us ↦ ∑ S : Finset (Fin N), shearPolyTerm g us S * c S.card) =
        fun us ↦ ∑ U : Finset (Fin N), shearPolyTerm g us U * c₁ U.card := by
      ext us
      have h := neg_g_majdaShearAdvectionOp_sum_shearPolyTerm g c us
      calc majdaShearAdvectionOp N
              (fun vs ↦ ∑ S : Finset (Fin N), shearPolyTerm g vs S * c S.card) us
          = (-g)⁻¹ * ((-g) * majdaShearAdvectionOp N
              (fun vs ↦ ∑ S : Finset (Fin N), shearPolyTerm g vs S * c S.card) us) := by
            rw [inv_mul_cancel_left₀ hneg]
        _ = (-g)⁻¹ * ∑ U : Finset (Fin N),
              shearPolyTerm g us U * ((U.card : ℝ) * c (U.card - 1)) := by rw [h]
        _ = ∑ U : Finset (Fin N), shearPolyTerm g us U * c₁ U.card := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun U _ ↦ by dsimp [c₁]; ring
    have h2 := neg_g_majdaShearAdvectionOp_sum_shearPolyTerm g c₁ zs
    calc (g ^ 2 / 2) * majdaShearAdvectionOp N (majdaShearAdvectionOp N
            (fun us ↦ ∑ S : Finset (Fin N), shearPolyTerm g us S * c S.card)) zs
        = ((-g) / 2) * ((-g) * majdaShearAdvectionOp N
            (fun us ↦ ∑ U : Finset (Fin N), shearPolyTerm g us U * c₁ U.card) zs) := by
          rw [h1]; ring
      _ = ((-g) / 2) * ∑ V : Finset (Fin N),
            shearPolyTerm g zs V * ((V.card : ℝ) * c₁ (V.card - 1)) := by rw [h2]
      _ = ∑ V : Finset (Fin N), shearPolyTerm g zs V *
            ((1 / 2 : ℝ) * (V.card : ℝ) * (((V.card - 1 : ℕ) : ℝ) * c (V.card - 2))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          dsimp [c₁]
          have hsub : V.card - 1 - 1 = V.card - 2 := by omega
          rw [hsub]
          calc ((-g) / 2) * (shearPolyTerm g zs V *
                ((V.card : ℝ) * ((-g)⁻¹ * (((V.card - 1 : ℕ) : ℝ) * c (V.card - 2)))))
              = ((-g) * (-g)⁻¹) * (shearPolyTerm g zs V *
                ((1 / 2 : ℝ) * (V.card : ℝ) * (((V.card - 1 : ℕ) : ℝ) * c (V.card - 2)))) := by
                ring
            _ = shearPolyTerm g zs V *
                ((1 / 2 : ℝ) * (V.card : ℝ) * (((V.card - 1 : ℕ) : ℝ) * c (V.card - 2))) := by
                rw [mul_inv_cancel₀ hneg, one_mul]

/-- Smooth real-time $N$-point correlation function PDE theorem for linear initial datum
$T_I(x, y) = x$: for every $N \in \mathbb{N}$, $\kappa \in \mathbb{R}$, and $g \in \mathbb{R}$,
`linearShearCorrelatorReal N g` solves Majda's $N$-point linear-shear moment-closure equation with
initial profile $\prod_{j=1}^N x_j$. -/
theorem solvesSpatialEvolution_linearShearCorrelatorReal (N : ℕ) (κ g : ℝ) :
    SolvesSpatialEvolution (fun _ ↦ majdaShearMomentOp N κ g)
      (linearShearCorrelatorReal N g) (fun zs ↦ ∏ j : Fin N, zs j 0) where
  differentiable_time zs t := by
    have hfn : (fun s ↦ linearShearCorrelatorReal N g zs s) =
        fun s ↦ ∑ S : Finset (Fin N), shearPolyTerm g zs S * correlatorCoeff s S.card := by
      ext s; exact linearShearCorrelatorReal_eq_sum_coeff N g zs s
    rw [hfn]
    exact (HasDerivAt.fun_sum fun S _ ↦
      (hasDerivAt_correlatorCoeff S.card t).const_mul (shearPolyTerm g zs S)).differentiableAt
  evol_eq zs t := by
    have hfn : (fun s ↦ linearShearCorrelatorReal N g zs s) =
        fun s ↦ ∑ S : Finset (Fin N), shearPolyTerm g zs S * correlatorCoeff s S.card := by
      ext s; exact linearShearCorrelatorReal_eq_sum_coeff N g zs s
    have hd : HasDerivAt (fun s ↦ linearShearCorrelatorReal N g zs s)
        (∑ S : Finset (Fin N), shearPolyTerm g zs S *
          ((1 / 2 : ℝ) * (S.card : ℝ) *
            (((S.card - 1 : ℕ) : ℝ) * correlatorCoeff t (S.card - 2)))) t := by
      rw [hfn]
      exact HasDerivAt.fun_sum fun S _ ↦
        (hasDerivAt_correlatorCoeff S.card t).const_mul (shearPolyTerm g zs S)
    have hspatial : (fun us ↦ linearShearCorrelatorReal N g us t) =
        fun us ↦ ∑ S : Finset (Fin N), shearPolyTerm g us S * correlatorCoeff t S.card := by
      ext us; exact linearShearCorrelatorReal_eq_sum_coeff N g us t
    rw [hd.deriv, majdaShearMomentOp_apply, nPointLaplacian_linearShearCorrelatorReal, mul_zero,
      zero_add, hspatial, half_g_sq_majdaShearAdvectionOp_sq_sum]
  init_eq zs := by
    classical
    rw [linearShearCorrelatorReal_eq_sum_coeff, Finset.sum_eq_single ∅]
    · simp [correlatorCoeff, shearPolyTerm]
    · intro S _ hS
      have hcard : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      by_cases hev : Even S.card
      · simp only [correlatorCoeff, hev, ↓reduceIte]
        obtain ⟨m, hm⟩ := hev
        have hdiv : S.card / 2 = m := by omega
        have hm0 : m ≠ 0 := by omega
        rw [hdiv, zero_pow hm0, zero_mul, mul_zero]
      · simp [correlatorCoeff, hev]
    · intro h; exact absurd (Finset.mem_univ ∅) h

/-- **All-$N$ Brownian Feynman–Kac Verification of Majda's Linear Shear Moment Closure**: for any
real Brownian motion `IsPreBrownianReal Btilde P` and any $N \in \mathbb{N}$, $\kappa \in
\mathbb{R}$, and $g \in \mathbb{R}$, the genuine Brownian $N$-point correlation function
`linearShearCorrelatorLinearX P Btilde N g` agrees at every $t \in \mathbb{R}_{\ge 0}$ with the
smooth solution `linearShearCorrelatorReal N g` of the $N$-point linear-shear moment-closure PDE
with initial datum $\prod_{j=1}^N x_j$. -/
theorem majda_pde_linearShearCorrelatorLinearX {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Btilde : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal Btilde P)
    (N : ℕ) (κ g : ℝ) :
    (∀ (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0),
      linearShearCorrelatorLinearX P Btilde N g zs t =
        linearShearCorrelatorReal N g zs (t : ℝ)) ∧
    SolvesSpatialEvolution (fun _ ↦ majdaShearMomentOp N κ g)
      (linearShearCorrelatorReal N g) (fun zs ↦ ∏ j : Fin N, zs j 0) :=
  ⟨linearShearCorrelatorLinearX_eq_real hB N g,
    solvesSpatialEvolution_linearShearCorrelatorReal N κ g⟩

@[simp, grind =]
theorem linearShearFeynmanKacLinearX_apply {Ω : Type*} (Btilde : ℝ≥0 → Ω → ℝ) (g : ℝ)
    (ω_ : Ω) (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    linearShearFeynmanKacLinearX Btilde g ω_ z t = z 0 - g * z 1 * Btilde t ω_ := rfl

@[simp, grind =]
theorem linearShearCorrelatorLinearX_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Btilde : ℝ≥0 → Ω → ℝ) (N : ℕ) (g : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    linearShearCorrelatorLinearX P Btilde N g zs t =
      ∫ ω_, ∏ j : Fin N, linearShearFeynmanKacLinearX Btilde g ω_ (zs j) t ∂P := rfl

@[simp, grind =]
theorem shearPolyTerm_apply {N : ℕ} (g : ℝ) (zs : Fin N → EuclideanSpace ℝ (Fin 2))
    (S : Finset (Fin N)) :
    shearPolyTerm g zs S = (∏ j ∈ Sᶜ, zs j 0) * (∏ j ∈ S, (-g * zs j 1)) := rfl

@[simp, grind =]
theorem linearShearCorrelatorReal_apply (N : ℕ) (g : ℝ)
    (zs : Fin N → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    linearShearCorrelatorReal N g zs t =
      ∑ S : Finset (Fin N),
        if Even S.card then
          shearPolyTerm g zs S * (t ^ (S.card / 2) * ((S.card - 1 : ℕ)‼ : ℝ))
        else 0 := rfl

end MajdaStochasticVerification

end Papers.arxiv_2202_11223
