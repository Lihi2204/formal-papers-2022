module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02628.Defs
public import PaperLib.Probability.Diffusion.FokkerPlanckPotential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fokker-Planck Operator, Integration by Parts, and Test-Function Regularity

Spatial Fokker-Planck operator `fokkerPlanckRHS`, identification with canonical
`ProbabilityTheory.fokkerPlanckOperator`, twice integration by parts deriving the weak residual
identity from the strong Fokker-Planck PDE, Ornstein-Uhlenbeck joint non-vacuity witness,
equivalence between `densityExpectation` and `volume.withDensity`, and boundedness/uniform
continuity lemmas for compactly supported $C^2$ and Schwartz test functions, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2209_02628.fokkerPlanckRHS` and
  `Papers.arxiv_2209_02628.fokkerPlanckRHS_eq_fokkerPlanckOperator`: the spatial
  Fokker-Planck operator and its identification with `ProbabilityTheory.fokkerPlanckOperator`.
- `Papers.arxiv_2209_02628.integral_fokkerPlanckRHS_mul_eq`,
  `Papers.arxiv_2209_02628.weakResidual_eq_zero_of_fokkerPlanck_pde`, and
  `Papers.arxiv_2209_02628.weakResidual_eq_zero_of_fokkerPlanck_pde_nonvacuity`: twice
  integration by parts and a non-degenerate Ornstein-Uhlenbeck joint witness.
- `Papers.arxiv_2209_02628.weak_form_expectation_eq`: equivalence between `densityExpectation`
  and integration against `volume.withDensity`.
- `Papers.arxiv_2209_02628.c2_bounded_uc_of_compactSupport` and
  `Papers.arxiv_2209_02628.c2_bounded_uc_of_schwartz`: boundedness and uniform continuity of
  derivatives up to order $2$ for compactly supported $C^2$ and Schwartz test functions.
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators NNReal ENNReal Matrix Topology

/-! ### 1. Strong Fokker-Planck Operator and Weak Form via Integration by Parts -/

/-- Right-hand side of the $d$-dimensional Fokker-Planck PDE:
$-\nabla \cdot (\boldsymbol{\mu} p) + \sum_{i,j=1}^d \partial_{x_i} \partial_{x_j}(D_{ij} p)$. -/
noncomputable def fokkerPlanckRHS {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  -(∑ i : Fin d, coordPartial i (fun y ↦ μ y t i * p y t) x) +
    ∑ i : Fin d, ∑ j : Fin d, coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x

lemma fokkerPlanckRHS_def {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) :
    fokkerPlanckRHS μ D p = fun x t ↦
      -(∑ i : Fin d, coordPartial i (fun y ↦ μ y t i * p y t) x) +
        ∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x := by
  rfl

@[simp]
lemma fokkerPlanckRHS_apply {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ) :
    fokkerPlanckRHS μ D p x t =
      -(∑ i : Fin d, coordPartial i (fun y ↦ μ y t i * p y t) x) +
        ∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x := by
  rfl

/-- Identification of `fokkerPlanckRHS` with canonical `ProbabilityTheory.fokkerPlanckOperator`
when the covariance matrix is $B = 2 D$. -/
theorem fokkerPlanckRHS_eq_fokkerPlanckOperator {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ) :
    fokkerPlanckRHS μ D p x t =
      fokkerPlanckOperator (fun y ↦ μ y t) (fun y ↦ (2 : ℝ) • D y t) (fun y ↦ p y t) x := by
  rw [fokkerPlanckRHS_apply, fokkerPlanckOperator_apply]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner :
      coordPartial j (fun y ↦ ((2 : ℝ) • D y t) i j * p y t) =
        fun y ↦ (2 : ℝ) * coordPartial j (fun z ↦ D z t i j * p z t) y := by
    funext y
    have hmul : (fun z ↦ ((2 : ℝ) • D z t) i j * p z t) =
        fun z ↦ (2 : ℝ) * (D z t i j * p z t) := by
      funext z
      simp [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [hmul, coordPartial_const_mul_at]
  rw [hinner, coordPartial_const_mul_at]
  ring

/-- When $D(\cdot, t)$ is symmetric, `fokkerPlanckRHS` equals
`ProbabilityTheory.fokkerPlanckOperator` with covariance $B = 2 D^T$. -/
theorem fokkerPlanckRHS_eq_fokkerPlanckOperator_transpose_of_isSymm {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ)
    (hD : ∀ y : Fin d → ℝ, (D y t).IsSymm) :
    fokkerPlanckRHS μ D p x t =
      fokkerPlanckOperator (fun y ↦ μ y t) (fun y ↦ (2 : ℝ) • (D y t)ᵀ) (fun y ↦ p y t) x := by
  have hsymm : (fun y ↦ (2 : ℝ) • (D y t)ᵀ) = fun y ↦ (2 : ℝ) • D y t := by
    funext y
    rw [(hD y).eq]
  rw [hsymm]
  exact fokkerPlanckRHS_eq_fokkerPlanckOperator μ D p x t

/-- Identification of `fokkerPlanckRHS` for `diffusionOfSigma σ` with
`ProbabilityTheory.fokkerPlanckOperator` at covariance $2 D^T = 2 D$. -/
theorem fokkerPlanckRHS_diffusionOfSigma_eq_fokkerPlanckOperator {d w : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (σ : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin w) ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ) :
    fokkerPlanckRHS μ (diffusionOfSigma σ) p x t =
      fokkerPlanckOperator (fun y ↦ μ y t) (fun y ↦ (2 : ℝ) • (diffusionOfSigma σ y t)ᵀ)
        (fun y ↦ p y t) x :=
  fokkerPlanckRHS_eq_fokkerPlanckOperator_transpose_of_isSymm μ (diffusionOfSigma σ) p x t
    fun y ↦ diffusionOfSigma_isSymm σ y t

private lemma hasDerivAt_insertNth {n : ℕ} (i : Fin (n + 1)) (z : Fin n → ℝ)
    {F : (Fin (n + 1) → ℝ) → ℝ} (hF : Differentiable ℝ F) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (i.insertNth s z)) (coordPartial i F (i.insertNth u z)) u := by
  have hins : DifferentiableAt ℝ (fun s : ℝ ↦ (i.insertNth s z : Fin (n + 1) → ℝ)) u := by
    rw [differentiableAt_pi]
    intro j
    refine Fin.succAboveCases
      (α := fun j ↦ DifferentiableAt ℝ (fun s : ℝ ↦ (i.insertNth s z : Fin (n + 1) → ℝ) j) u)
      i ?_ ?_ j
    · simp
    · intro k
      simp
  have hcomp : DifferentiableAt ℝ (fun s : ℝ ↦ F (i.insertNth s z)) u := (hF _).comp u hins
  have heq : (fun s : ℝ ↦ F (i.insertNth s z)) =
      fun s ↦ F (Function.update (i.insertNth u z) i s) := by
    funext s
    congr 1
    ext j
    refine Fin.succAboveCases
      (α := fun j : Fin (n + 1) ↦
        (i.insertNth s z : Fin (n + 1) → ℝ) j =
          (Function.update (i.insertNth u z : Fin (n + 1) → ℝ) i s) j)
      i ?_ ?_ j
    · simp
    · intro k
      simp [Fin.succAbove_ne]
  have hd : deriv (fun s : ℝ ↦ F (i.insertNth s z)) u = coordPartial i F (i.insertNth u z) := by
    rw [coordPartial_eq_deriv_update, heq, Fin.insertNth_apply_same]
  exact hd ▸ hcomp.hasDerivAt

private lemma integral_coordPartial_mul_eq_neg {d : ℕ} (i : Fin d) {F G : (Fin d → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hFG : Integrable (fun y ↦ F y * G y) volume)
    (hdFG : Integrable (fun y ↦ coordPartial i F y * G y) volume)
    (hFdG : Integrable (fun y ↦ F y * coordPartial i G y) volume) :
    ∫ y : Fin d → ℝ, coordPartial i F y * G y = -∫ y : Fin d → ℝ, F y * coordPartial i G y := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    let μn : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ (volume : Measure ℝ)
    have he : MeasurePreserving e (Measure.pi fun _ ↦ (volume : Measure ℝ))
        ((volume : Measure ℝ).prod μn) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) i
    have hsum_int : Integrable
        (fun y : Fin (n + 1) → ℝ ↦ coordPartial i F y * G y + F y * coordPartial i G y) volume :=
      hdFG.add hFdG
    have hFG_prod : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ (F * G) (e.symm q))
        ((volume : Measure ℝ).prod μn) :=
      (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (by rwa [← MeasureTheory.volume_pi])
    have hsum_prod : Integrable
        (fun q : ℝ × (Fin n → ℝ) ↦
          coordPartial i F (e.symm q) * G (e.symm q) + F (e.symm q) * coordPartial i G (e.symm q))
        ((volume : Measure ℝ).prod μn) :=
      ((he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (by rwa [← MeasureTheory.volume_pi]) :
        Integrable ((fun y ↦ coordPartial i F y * G y + F y * coordPartial i G y) ∘ e.symm)
          ((volume : Measure ℝ).prod μn))
    have hae1 : ∀ᵐ z : Fin n → ℝ ∂μn,
        Integrable (fun u : ℝ ↦ (F * G) (i.insertNth u z)) volume :=
      (integrable_prod_iff' hFG_prod.aestronglyMeasurable).mp hFG_prod |>.1
    have hae2 : ∀ᵐ z : Fin n → ℝ ∂μn,
        Integrable (fun u : ℝ ↦
          coordPartial i F (i.insertNth u z) * G (i.insertNth u z) +
          F (i.insertNth u z) * coordPartial i G (i.insertNth u z)) volume :=
      (integrable_prod_iff' hsum_prod.aestronglyMeasurable).mp hsum_prod |>.1
    have hslice_zero : ∀ᵐ z : Fin n → ℝ ∂μn,
        ∫ u : ℝ, (coordPartial i F (i.insertNth u z) * G (i.insertNth u z) +
          F (i.insertNth u z) * coordPartial i G (i.insertNth u z)) = 0 := by
      filter_upwards [hae1, hae2] with z hz1 hz2
      have hderiv : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ F (i.insertNth s z) * G (i.insertNth s z))
          (coordPartial i F (i.insertNth u z) * G (i.insertNth u z) +
            F (i.insertNth u z) * coordPartial i G (i.insertNth u z)) u := fun u ↦
        (hasDerivAt_insertNth i z hF u).mul (hasDerivAt_insertNth i z hG u)
      exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hz2 hz1
    have hzero : ∫ y : Fin (n + 1) → ℝ,
        (coordPartial i F y * G y + F y * coordPartial i G y) = 0 := by
      rw [MeasureTheory.volume_pi, ← he.symm.integral_comp', integral_prod_symm _ hsum_prod]
      exact integral_eq_zero_of_ae hslice_zero
    rw [integral_add hdFG hFdG] at hzero
    linarith

/-- Spatial integration-by-parts identity for the Fokker-Planck operator: testing
`fokkerPlanckRHS μ D p · t` against a $C^2$ test function $\psi$ moves all spatial derivatives
onto $\psi$ as `generatorAction μ D ψ`. -/
theorem integral_fokkerPlanckRHS_mul_eq {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (ψ : (Fin d → ℝ) → ℝ) (t : ℝ)
    (hψ : Differentiable ℝ ψ)
    (hψ_cp : ∀ i : Fin d, Differentiable ℝ (coordPartial i ψ))
    (hμp : ∀ i : Fin d, Differentiable ℝ (fun y ↦ μ y t i * p y t))
    (hDp : ∀ i j : Fin d, Differentiable ℝ (fun y ↦ D y t i j * p y t))
    (hdDp : ∀ i j : Fin d, Differentiable ℝ (coordPartial j (fun y ↦ D y t i j * p y t)))
    (hint_μpψ : ∀ i : Fin d, Integrable (fun y ↦ (μ y t i * p y t) * ψ y) volume)
    (hint_dμpψ : ∀ i : Fin d,
      Integrable (fun y ↦ coordPartial i (fun z ↦ μ z t i * p z t) y * ψ y) volume)
    (hint_μpdψ : ∀ i : Fin d,
      Integrable (fun y ↦ (μ y t i * p y t) * coordPartial i ψ y) volume)
    (hint_Dp_dψ : ∀ i j : Fin d,
      Integrable (fun y ↦ (D y t i j * p y t) * coordPartial i ψ y) volume)
    (hint_dDpψ : ∀ i j : Fin d,
      Integrable (fun y ↦ coordPartial j (fun z ↦ D z t i j * p z t) y * ψ y) volume)
    (hint_ddDpψ : ∀ i j : Fin d,
      Integrable (fun y ↦
        coordPartial i (coordPartial j (fun z ↦ D z t i j * p z t)) y * ψ y) volume)
    (hint_dDp_dψ : ∀ i j : Fin d,
      Integrable (fun y ↦
        coordPartial j (fun z ↦ D z t i j * p z t) y * coordPartial i ψ y) volume)
    (hint_Dp_ddψ : ∀ i j : Fin d,
      Integrable (fun y ↦
        (D y t i j * p y t) * coordPartial j (coordPartial i ψ) y) volume) :
    ∫ x : Fin d → ℝ, fokkerPlanckRHS μ D p x t * ψ x =
      ∫ x : Fin d → ℝ, p x t * generatorAction μ D ψ x t := by
  have hEq1 : (fun x ↦ -(∑ i : Fin d, coordPartial i (fun y ↦ μ y t i * p y t) x) * ψ x) =
      fun x ↦ -(∑ i : Fin d, coordPartial i (fun y ↦ μ y t i * p y t) x * ψ x) :=
    funext fun x ↦ by rw [neg_mul, Finset.sum_mul]
  have hEq2 : (fun x ↦ (∑ i : Fin d, ∑ j : Fin d,
      coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x) * ψ x) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x * ψ x :=
    funext fun x ↦ by simp_rw [Finset.sum_mul]
  have hsum1_int : Integrable
      (fun x ↦ -(∑ i : Fin d, coordPartial i (fun y ↦ μ y t i * p y t) x) * ψ x) volume :=
    hEq1 ▸ (integrable_finsetSum _ fun i _ ↦ hint_dμpψ i).neg
  have hsum2_int : Integrable
      (fun x ↦ (∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x) * ψ x) volume :=
    hEq2 ▸ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ddDpψ i j
  have hsplit_lhs :
      ∫ x : Fin d → ℝ, fokkerPlanckRHS μ D p x t * ψ x =
        (∫ x : Fin d → ℝ, -(∑ i : Fin d, coordPartial i (fun y ↦ μ y t i * p y t) x) * ψ x) +
        ∫ x : Fin d → ℝ, (∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x) * ψ x := by
    have hEq : (fun x ↦ fokkerPlanckRHS μ D p x t * ψ x) = fun x ↦
        -(∑ i : Fin d, coordPartial i (fun y ↦ μ y t i * p y t) x) * ψ x +
        (∑ i : Fin d, ∑ j : Fin d,
          coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x) * ψ x :=
      funext fun x ↦ by rw [fokkerPlanckRHS_apply, add_mul]
    rw [hEq, integral_add hsum1_int hsum2_int]
  have hdrift :
      (∫ x : Fin d → ℝ, -(∑ i : Fin d, coordPartial i (fun y ↦ μ y t i * p y t) x) * ψ x) =
        ∑ i : Fin d, ∫ x : Fin d → ℝ, p x t * (μ x t i * coordPartial i ψ x) := by
    rw [hEq1, integral_neg, integral_finsetSum _ fun i _ ↦ hint_dμpψ i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_coordPartial_mul_eq_neg i (hμp i) hψ (hint_μpψ i) (hint_dμpψ i) (hint_μpdψ i),
      neg_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hdiff :
      (∫ x : Fin d → ℝ, (∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x) * ψ x) =
        ∑ r : Fin d, ∑ s : Fin d,
          ∫ x : Fin d → ℝ, p x t * (D x t s r * coordPartial r (coordPartial s ψ) x) := by
    rw [hEq2, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ddDpψ i j]
    have hstep :
        (∑ i : Fin d, ∫ x : Fin d → ℝ, ∑ j : Fin d,
          coordPartial i (coordPartial j (fun y ↦ D y t i j * p y t)) x * ψ x) =
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ x : Fin d → ℝ, p x t * (D x t i j * coordPartial j (coordPartial i ψ) x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ddDpψ i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_coordPartial_mul_eq_neg i (hdDp i j) hψ (hint_dDpψ i j) (hint_ddDpψ i j)
          (hint_dDp_dψ i j),
        integral_coordPartial_mul_eq_neg j (hDp i j) (hψ_cp i) (hint_Dp_dψ i j) (hint_dDp_dψ i j)
          (hint_Dp_ddψ i j),
        neg_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    rw [hstep, Finset.sum_comm]
  have hrhs_drift_int : ∀ i : Fin d,
      Integrable (fun x ↦ p x t * (μ x t i * coordPartial i ψ x)) volume := fun i ↦
    (funext fun x ↦ by ring :
      (fun x ↦ (μ x t i * p x t) * coordPartial i ψ x) =
        fun x ↦ p x t * (μ x t i * coordPartial i ψ x)) ▸ hint_μpdψ i
  have hrhs_diff_int : ∀ r s : Fin d,
      Integrable (fun x ↦ p x t * (D x t s r * coordPartial r (coordPartial s ψ) x)) volume :=
    fun r s ↦
      (funext fun x ↦ by ring :
        (fun x ↦ (D x t s r * p x t) * coordPartial r (coordPartial s ψ) x) =
          fun x ↦ p x t * (D x t s r * coordPartial r (coordPartial s ψ) x)) ▸ hint_Dp_ddψ s r
  have hdiff_collapse :
      (∑ r : Fin d, ∑ s : Fin d,
        ∫ x : Fin d → ℝ, p x t * (D x t s r * coordPartial r (coordPartial s ψ) x)) =
      ∫ x : Fin d → ℝ, ∑ r : Fin d, ∑ s : Fin d,
        p x t * (D x t s r * coordPartial r (coordPartial s ψ) x) := by
    rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hrhs_diff_int r s]
    exact Finset.sum_congr rfl fun r _ ↦ (integral_finsetSum _ fun s _ ↦ hrhs_diff_int r s).symm
  rw [hsplit_lhs, hdrift, hdiff, hdiff_collapse,
    ← integral_finsetSum _ fun i _ ↦ hrhs_drift_int i,
    ← integral_add (integrable_finsetSum _ fun i _ ↦ hrhs_drift_int i)
      (integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hrhs_diff_int r s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [generatorAction_apply, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm

/-- From the strong Fokker-Planck PDE $\partial_t p = \mathrm{fokkerPlanckRHS}(\mu, D, p)$ and
dominated differentiation under the integral sign, the continuous-time weak residual vanishes:
`weakResidual μ D p ψ t = 0`. -/
theorem weakResidual_eq_zero_of_fokkerPlanck_pde {d : ℕ}
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (ψ : (Fin d → ℝ) → ℝ) (t : ℝ)
    {s : Set ℝ} (hs : s ∈ 𝓝 t)
    {bound : (Fin d → ℝ) → ℝ}
    (hp_meas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (fun x ↦ p x u * ψ x) volume)
    (hp_int : Integrable (fun x ↦ p x t * ψ x) volume)
    (hrhs_meas : AEStronglyMeasurable (fun x ↦ fokkerPlanckRHS μ D p x t * ψ x) volume)
    (hbound_int : Integrable bound volume)
    (hfp : ∀ᵐ x ∂volume, ∀ u ∈ s,
      HasDerivAt (fun v ↦ p x v) (fokkerPlanckRHS μ D p x u) u)
    (hbound : ∀ᵐ x ∂volume, ∀ u ∈ s, ‖fokkerPlanckRHS μ D p x u * ψ x‖ ≤ bound x)
    (hψ : Differentiable ℝ ψ)
    (hψ_cp : ∀ i : Fin d, Differentiable ℝ (coordPartial i ψ))
    (hμp : ∀ i : Fin d, Differentiable ℝ (fun y ↦ μ y t i * p y t))
    (hDp : ∀ i j : Fin d, Differentiable ℝ (fun y ↦ D y t i j * p y t))
    (hdDp : ∀ i j : Fin d, Differentiable ℝ (coordPartial j (fun y ↦ D y t i j * p y t)))
    (hint_μpψ : ∀ i : Fin d, Integrable (fun y ↦ (μ y t i * p y t) * ψ y) volume)
    (hint_dμpψ : ∀ i : Fin d,
      Integrable (fun y ↦ coordPartial i (fun z ↦ μ z t i * p z t) y * ψ y) volume)
    (hint_μpdψ : ∀ i : Fin d,
      Integrable (fun y ↦ (μ y t i * p y t) * coordPartial i ψ y) volume)
    (hint_Dp_dψ : ∀ i j : Fin d,
      Integrable (fun y ↦ (D y t i j * p y t) * coordPartial i ψ y) volume)
    (hint_dDpψ : ∀ i j : Fin d,
      Integrable (fun y ↦ coordPartial j (fun z ↦ D z t i j * p z t) y * ψ y) volume)
    (hint_ddDpψ : ∀ i j : Fin d,
      Integrable (fun y ↦
        coordPartial i (coordPartial j (fun z ↦ D z t i j * p z t)) y * ψ y) volume)
    (hint_dDp_dψ : ∀ i j : Fin d,
      Integrable (fun y ↦
        coordPartial j (fun z ↦ D z t i j * p z t) y * coordPartial i ψ y) volume)
    (hint_Dp_ddψ : ∀ i j : Fin d,
      Integrable (fun y ↦
        (D y t i j * p y t) * coordPartial j (coordPartial i ψ) y) volume) :
    weakResidual μ D p ψ t = 0 := by
  have hderiv_mul : ∀ᵐ x ∂volume, ∀ u ∈ s,
      HasDerivAt (fun v ↦ p x v * ψ x) (fokkerPlanckRHS μ D p x u * ψ x) u := by
    filter_upwards [hfp] with x hx u hu
    exact (hx u hu).mul_const (ψ x)
  have hhasDeriv : HasDerivAt (densityExpectation p ψ)
      (∫ x : Fin d → ℝ, fokkerPlanckRHS μ D p x t * ψ x) t := by
    rw [densityExpectation_def]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hp_meas hp_int hrhs_meas
      hbound hbound_int hderiv_mul).2
  rw [weakResidual_apply, hhasDeriv.deriv,
    integral_fokkerPlanckRHS_mul_eq μ D p ψ t hψ hψ_cp hμp hDp hdDp hint_μpψ hint_dμpψ
      hint_μpdψ hint_Dp_dψ hint_dDpψ hint_ddDpψ hint_dDp_dψ hint_Dp_ddψ,
    sub_self]

private lemma integrable_fin1_poly_exp_neg_sq (k : ℕ) (c : ℝ) :
    Integrable (fun x : Fin 1 → ℝ ↦ c * (x 0) ^ k * Real.exp (-((x 0) ^ 2))) volume := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : Integrable (fun u : ℝ ↦ u ^ (k : ℝ) * Real.exp (-1 * u ^ 2)) volume :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num) hk
  have h2 : Integrable (fun u : ℝ ↦ (-u) ^ (k : ℝ) * Real.exp (-1 * (-u) ^ 2)) volume :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable h1
  have hmaj : Integrable (fun u : ℝ ↦ |c| * (‖u ^ (k : ℝ) * Real.exp (-1 * u ^ 2)‖ +
      ‖(-u) ^ (k : ℝ) * Real.exp (-1 * (-u) ^ 2)‖)) volume :=
    (h1.norm.add h2.norm).const_mul |c|
  have hreal : Integrable (fun u : ℝ ↦ c * u ^ k * Real.exp (-(u ^ 2))) volume := by
    refine hmaj.mono' (by fun_prop) (ae_of_all volume fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    rcases le_total 0 u with hu | hu
    · have hpow : u ^ (k : ℝ) = u ^ k := Real.rpow_natCast u k
      have h0 : 0 ≤ u ^ k * Real.exp (-(u ^ 2)) := mul_nonneg (pow_nonneg hu k) (Real.exp_pos _).le
      calc |u| ^ k * Real.exp (-(u ^ 2))
          = ‖u ^ (k : ℝ) * Real.exp (-1 * u ^ 2)‖ := by
            rw [abs_of_nonneg hu, Real.norm_eq_abs, hpow, neg_one_mul,
              abs_of_nonneg (by simpa using h0)]
        _ ≤ _ := le_add_of_nonneg_right (norm_nonneg _)
    · have hpow : (-u) ^ (k : ℝ) = (-u) ^ k := Real.rpow_natCast (-u) k
      have h0 : 0 ≤ (-u) ^ k * Real.exp (-((-u) ^ 2)) :=
        mul_nonneg (pow_nonneg (neg_nonneg.mpr hu) k) (Real.exp_pos _).le
      calc |u| ^ k * Real.exp (-(u ^ 2))
          = ‖(-u) ^ (k : ℝ) * Real.exp (-1 * (-u) ^ 2)‖ := by
            rw [abs_of_nonpos hu, Real.norm_eq_abs, hpow, neg_one_mul,
              abs_of_nonneg (by simpa using h0), neg_sq]
        _ ≤ _ := le_add_of_nonneg_left (norm_nonneg _)
  exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mp hreal

/-- Non-vacuity witness for `weakResidual_eq_zero_of_fokkerPlanck_pde`: the stationary 1D
Ornstein-Uhlenbeck system $\mu(x, t) = -x$, $D(x, t) = 1$, normalized Gaussian density
$p(x, t) = (2\pi)^{-1/2} \exp(-x^2/2)$, and non-constant test function $\psi(x) = \exp(-x^2/2)$
simultaneously satisfy non-degeneracy, all hypotheses of
`weakResidual_eq_zero_of_fokkerPlanck_pde`, and `weakResidual μ D p ψ 1 = 0`. -/
theorem weakResidual_eq_zero_of_fokkerPlanck_pde_nonvacuity :
    ∃ (μ : (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ) (D : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (p : (Fin 1 → ℝ) → ℝ → ℝ) (ψ : (Fin 1 → ℝ) → ℝ)
      (s : Set ℝ) (bound : (Fin 1 → ℝ) → ℝ),
      (∀ x t i, x i ≠ 0 → μ x t i ≠ 0) ∧
      (∀ x t, D x t 0 0 = 1) ∧
      (∀ x t, 0 < p x t) ∧
      (∫ x : Fin 1 → ℝ, p x 1 = 1) ∧
      (ψ 0 = 1) ∧
      (coordPartial 0 ψ (fun _ ↦ 1) ≠ 0) ∧
      (s ∈ 𝓝 (1 : ℝ)) ∧
      (∀ᶠ u in 𝓝 (1 : ℝ), AEStronglyMeasurable (fun x ↦ p x u * ψ x) volume) ∧
      (Integrable (fun x ↦ p x 1 * ψ x) volume) ∧
      (AEStronglyMeasurable (fun x ↦ fokkerPlanckRHS μ D p x 1 * ψ x) volume) ∧
      (Integrable bound volume) ∧
      (∀ᵐ x ∂volume, ∀ u ∈ s, HasDerivAt (fun v ↦ p x v) (fokkerPlanckRHS μ D p x u) u) ∧
      (∀ᵐ x ∂volume, ∀ u ∈ s, ‖fokkerPlanckRHS μ D p x u * ψ x‖ ≤ bound x) ∧
      (Differentiable ℝ ψ) ∧
      (∀ i : Fin 1, Differentiable ℝ (coordPartial i ψ)) ∧
      (∀ i : Fin 1, Differentiable ℝ (fun y ↦ μ y 1 i * p y 1)) ∧
      (∀ i j : Fin 1, Differentiable ℝ (fun y ↦ D y 1 i j * p y 1)) ∧
      (∀ i j : Fin 1, Differentiable ℝ (coordPartial j (fun y ↦ D y 1 i j * p y 1))) ∧
      (∀ i : Fin 1, Integrable (fun y ↦ (μ y 1 i * p y 1) * ψ y) volume) ∧
      (∀ i : Fin 1,
        Integrable (fun y ↦ coordPartial i (fun z ↦ μ z 1 i * p z 1) y * ψ y) volume) ∧
      (∀ i : Fin 1, Integrable (fun y ↦ (μ y 1 i * p y 1) * coordPartial i ψ y) volume) ∧
      (∀ i j : Fin 1, Integrable (fun y ↦ (D y 1 i j * p y 1) * coordPartial i ψ y) volume) ∧
      (∀ i j : Fin 1,
        Integrable (fun y ↦ coordPartial j (fun z ↦ D z 1 i j * p z 1) y * ψ y) volume) ∧
      (∀ i j : Fin 1,
        Integrable (fun y ↦
          coordPartial i (coordPartial j (fun z ↦ D z 1 i j * p z 1)) y * ψ y) volume) ∧
      (∀ i j : Fin 1,
        Integrable (fun y ↦
          coordPartial j (fun z ↦ D z 1 i j * p z 1) y * coordPartial i ψ y) volume) ∧
      (∀ i j : Fin 1,
        Integrable (fun y ↦
          (D y 1 i j * p y 1) * coordPartial j (coordPartial i ψ) y) volume) ∧
      weakResidual μ D p ψ 1 = 0 := by
  let μ : (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun x _ i ↦ -x i
  let D : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.exp (-((x 0) ^ 2 / 2))
  let p : (Fin 1 → ℝ) → ℝ → ℝ := fun x _ ↦ c * g x
  let ψ : (Fin 1 → ℝ) → ℝ := g
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hg_cd : ContDiff ℝ 3 g :=
    ((((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) :
      ContDiff ℝ 3 (fun x : Fin 1 → ℝ ↦ x 0)).pow 2).div_const 2).neg).exp
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by norm_num)
  have hdg : coordPartial 0 g = fun x ↦ -(x 0) * g x := by
    funext x
    rw [coordPartial_eq_deriv_update]
    have hupd : (fun t : ℝ ↦ g (Function.update x 0 t)) =
        fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)) := funext fun t ↦ by simp [g]
    have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-(x 0)) (x 0) := by
      convert ((hasDerivAt_pow 2 (x 0)).div_const 2).neg using 1; ring
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) (-(x 0) * g x) (x 0) := by
      convert hsq.exp using 1; simp [g]; ring
    rw [hupd]; exact hd.deriv
  have hddg : coordPartial 0 (coordPartial 0 g) = fun x ↦ ((x 0) ^ 2 - 1) * g x := by
    funext x
    rw [hdg, coordPartial_eq_deriv_update]
    have hupd : (fun t : ℝ ↦ -(Function.update x 0 t 0) * g (Function.update x 0 t)) =
        fun t : ℝ ↦ -t * Real.exp (-(t ^ 2 / 2)) := funext fun t ↦ by simp [g]
    have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-(x 0)) (x 0) := by
      convert ((hasDerivAt_pow 2 (x 0)).div_const 2).neg using 1; ring
    have hd : HasDerivAt (fun t : ℝ ↦ -t * Real.exp (-(t ^ 2 / 2)))
        (((x 0) ^ 2 - 1) * g x) (x 0) := by
      have hm := (hasDerivAt_id (x 0)).neg.mul hsq.exp
      convert hm using 1
      · funext t; simp [div_eq_mul_inv]
      · simp [g]; ring
    rw [hupd]; exact hd.deriv
  have hμp_eq : ∀ u : ℝ, (fun y ↦ μ y u 0 * p y u) = fun y ↦ c * (-(y 0) * g y) := fun _ ↦
    funext fun y ↦ by simp [μ, p]; ring
  have hdμp_eq : ∀ u : ℝ, coordPartial 0 (fun y ↦ μ y u 0 * p y u) =
      fun x ↦ c * (((x 0) ^ 2 - 1) * g x) := fun u ↦ by
    funext x
    rw [hμp_eq u, coordPartial_const_mul_at, ← hdg, hddg]
  have hDp_eq : ∀ u : ℝ, (fun y ↦ D y u 0 0 * p y u) = fun y ↦ c * g y := fun _ ↦
    funext fun y ↦ by simp [D, p]
  have hdDp_eq : ∀ u : ℝ, coordPartial 0 (fun y ↦ D y u 0 0 * p y u) =
      fun y ↦ c * (-(y 0) * g y) := fun u ↦ by
    funext x
    rw [hDp_eq u, coordPartial_const_mul_at, hdg]
  have hddDp_eq : ∀ u : ℝ,
      coordPartial 0 (coordPartial 0 (fun y ↦ D y u 0 0 * p y u)) =
        fun x ↦ c * (((x 0) ^ 2 - 1) * g x) := fun u ↦ by
    funext x
    have hfn : coordPartial 0 (fun y ↦ D y u 0 0 * p y u) = fun y ↦ c * (-(y 0) * g y) :=
      hdDp_eq u
    rw [hfn, coordPartial_const_mul_at, ← hdg, hddg]
  have hrhs_zero : ∀ x : Fin 1 → ℝ, ∀ v : ℝ, fokkerPlanckRHS μ D p x v = 0 := fun x v ↦ by
    rw [fokkerPlanckRHS_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
      hdμp_eq v, hddDp_eq v]
    ring
  have hint_poly : ∀ (k : ℕ) (a : ℝ),
      Integrable (fun x : Fin 1 → ℝ ↦ a * (x 0) ^ k * g x * g x) volume := fun k a ↦ by
    have hEq : (fun x : Fin 1 → ℝ ↦ a * (x 0) ^ k * g x * g x) =
        fun x ↦ a * (x 0) ^ k * Real.exp (-((x 0) ^ 2)) := funext fun x ↦ by
      simp only [g, mul_assoc (a * (x 0) ^ k), ← Real.exp_add]
      rw [show -((x 0) ^ 2 / 2) + -((x 0) ^ 2 / 2) = -((x 0) ^ 2) by ring]
    exact hEq ▸ integrable_fin1_poly_exp_neg_sq k a
  have hint_sub : Integrable (fun y : Fin 1 → ℝ ↦ c * (((y 0) ^ 2 - 1) * g y) * ψ y) volume := by
    have hEq : (fun y : Fin 1 → ℝ ↦ c * (((y 0) ^ 2 - 1) * g y) * ψ y) =
        fun y ↦ c * (y 0) ^ 2 * g y * g y - c * (y 0) ^ 0 * g y * g y := funext fun y ↦ by
      simp [ψ]; ring
    exact hEq ▸ (hint_poly 2 c).sub (hint_poly 0 c)
  have hs : (Set.univ : Set ℝ) ∈ 𝓝 (1 : ℝ) := Filter.univ_mem
  have hp_int : Integrable (fun x : Fin 1 → ℝ ↦ p x 1 * ψ x) volume := by
    simpa [p, ψ, mul_assoc] using hint_poly 0 c
  have hp_meas : ∀ᶠ u in 𝓝 (1 : ℝ), AEStronglyMeasurable (fun x ↦ p x u * ψ x) volume :=
    Filter.Eventually.of_forall fun _ ↦ hp_int.aestronglyMeasurable
  have hrhs_meas :
      AEStronglyMeasurable (fun x : Fin 1 → ℝ ↦ fokkerPlanckRHS μ D p x 1 * ψ x) volume := by
    have hEq : (fun x : Fin 1 → ℝ ↦ fokkerPlanckRHS μ D p x 1 * ψ x) = 0 :=
      funext fun x ↦ by rw [hrhs_zero x 1, zero_mul]; rfl
    exact hEq ▸ aestronglyMeasurable_zero
  have hbound_int : Integrable (0 : (Fin 1 → ℝ) → ℝ) volume := integrable_zero _ _ _
  have hfp : ∀ᵐ x ∂volume, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun v ↦ p x v) (fokkerPlanckRHS μ D p x u) u :=
    ae_of_all volume fun x u _ ↦ by rw [hrhs_zero x u]; exact hasDerivAt_const u (p x u)
  have hbound : ∀ᵐ x ∂volume, ∀ u ∈ (Set.univ : Set ℝ),
      ‖fokkerPlanckRHS μ D p x u * ψ x‖ ≤ (0 : (Fin 1 → ℝ) → ℝ) x :=
    ae_of_all volume fun x u _ ↦ by rw [hrhs_zero x u, zero_mul, norm_zero]; rfl
  have hψ : Differentiable ℝ ψ := hg_diff
  have hψ_cp : ∀ i : Fin 1, Differentiable ℝ (coordPartial i ψ) :=
    Fin.forall_fin_one.mpr (by rw [hdg]; exact (differentiable_apply 0).neg.mul hg_diff)
  have hμp : ∀ i : Fin 1, Differentiable ℝ (fun y ↦ μ y 1 i * p y 1) :=
    Fin.forall_fin_one.mpr (by
      rw [hμp_eq 1]
      exact differentiable_const c |>.mul ((differentiable_apply 0).neg.mul hg_diff))
  have hDp : ∀ i j : Fin 1, Differentiable ℝ (fun y ↦ D y 1 i j * p y 1) :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr (by
      rw [hDp_eq 1]
      exact differentiable_const c |>.mul hg_diff))
  have hdDp : ∀ i j : Fin 1, Differentiable ℝ (coordPartial j (fun y ↦ D y 1 i j * p y 1)) :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr (by
      rw [hdDp_eq 1]
      exact differentiable_const c |>.mul ((differentiable_apply 0).neg.mul hg_diff)))
  have hint_μpψ : ∀ i : Fin 1, Integrable (fun y ↦ (μ y 1 i * p y 1) * ψ y) volume :=
    Fin.forall_fin_one.mpr (by
      have hEq : (fun y : Fin 1 → ℝ ↦ (μ y 1 0 * p y 1) * ψ y) =
          fun y ↦ (-c) * (y 0) ^ 1 * g y * g y := funext fun y ↦ by
        dsimp only [μ, p, ψ]; ring
      exact hEq ▸ hint_poly 1 (-c))
  have hint_dμpψ : ∀ i : Fin 1,
      Integrable (fun y ↦ coordPartial i (fun z ↦ μ z 1 i * p z 1) y * ψ y) volume :=
    Fin.forall_fin_one.mpr (by rw [hdμp_eq 1]; exact hint_sub)
  have hint_μpdψ : ∀ i : Fin 1,
      Integrable (fun y ↦ (μ y 1 i * p y 1) * coordPartial i ψ y) volume :=
    Fin.forall_fin_one.mpr (by
      have hEq : (fun y : Fin 1 → ℝ ↦ (μ y 1 0 * p y 1) * coordPartial 0 ψ y) =
          fun y ↦ c * (y 0) ^ 2 * g y * g y := funext fun y ↦ by
        simp [μ, p, ψ, hdg]; ring
      exact hEq ▸ hint_poly 2 c)
  have hint_Dp_dψ : ∀ i j : Fin 1,
      Integrable (fun y ↦ (D y 1 i j * p y 1) * coordPartial i ψ y) volume :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr (by
      have hEq : (fun y : Fin 1 → ℝ ↦ (D y 1 0 0 * p y 1) * coordPartial 0 ψ y) =
          fun y ↦ (-c) * (y 0) ^ 1 * g y * g y := funext fun y ↦ by
        simp [D, p, ψ, hdg]; ring
      exact hEq ▸ hint_poly 1 (-c)))
  have hint_dDpψ : ∀ i j : Fin 1,
      Integrable (fun y ↦ coordPartial j (fun z ↦ D z 1 i j * p z 1) y * ψ y) volume :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr (by
      rw [hdDp_eq 1]
      have hEq : (fun y : Fin 1 → ℝ ↦ c * (-(y 0) * g y) * ψ y) =
          fun y ↦ (-c) * (y 0) ^ 1 * g y * g y := funext fun y ↦ by
        dsimp only [ψ]; ring
      exact hEq ▸ hint_poly 1 (-c)))
  have hint_ddDpψ : ∀ i j : Fin 1,
      Integrable (fun y ↦
        coordPartial i (coordPartial j (fun z ↦ D z 1 i j * p z 1)) y * ψ y) volume :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr (by rw [hddDp_eq 1]; exact hint_sub))
  have hint_dDp_dψ : ∀ i j : Fin 1,
      Integrable (fun y ↦
        coordPartial j (fun z ↦ D z 1 i j * p z 1) y * coordPartial i ψ y) volume :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr (by
      rw [hdDp_eq 1, hdg]
      have hEq : (fun y : Fin 1 → ℝ ↦ c * (-(y 0) * g y) * (-(y 0) * g y)) =
          fun y ↦ c * (y 0) ^ 2 * g y * g y := funext fun y ↦ by ring
      exact hEq ▸ hint_poly 2 c))
  have hint_Dp_ddψ : ∀ i j : Fin 1,
      Integrable (fun y ↦
        (D y 1 i j * p y 1) * coordPartial j (coordPartial i ψ) y) volume :=
    Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr (by
      have hEq :
          (fun y : Fin 1 → ℝ ↦ (D y 1 0 0 * p y 1) * coordPartial 0 (coordPartial 0 ψ) y) =
            fun y ↦ c * (((y 0) ^ 2 - 1) * g y) * ψ y := funext fun y ↦ by
        simp [D, p, ψ, hddg]; ring
      exact hEq ▸ hint_sub))
  have hp_int_one : ∫ x : Fin 1 → ℝ, p x 1 = 1 := by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he : MeasurePreserving e (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) := by
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hcomp : (fun q : ℝ ↦ p (e.symm q) 1) =
        fun q : ℝ ↦ c * Real.exp (-(1 / 2 : ℝ) * q ^ 2) := by
      funext q
      have h0 : e.symm q 0 = q := rfl
      dsimp only [p, g]
      rw [h0]
      congr 2
      ring
    rw [← he.symm.integral_comp', hcomp, integral_const_mul, integral_gaussian (1 / 2)]
    have hsqrt : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt (2 * Real.pi) := by ring_nf
    rw [hsqrt]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))
  have hdψ_ne : coordPartial 0 ψ (fun _ ↦ 1) ≠ 0 := by
    change coordPartial 0 g (fun _ ↦ 1) ≠ 0
    rw [hdg]
    simp [g, Real.exp_ne_zero]
  exact ⟨μ, D, p, ψ, Set.univ, 0,
    fun x t i hx ↦ by simpa [μ] using hx,
    fun _ _ ↦ rfl,
    fun x _ ↦ mul_pos hc_pos (Real.exp_pos _),
    hp_int_one,
    by simp [ψ, g],
    hdψ_ne,
    hs, hp_meas, hp_int, hrhs_meas, hbound_int, hfp, hbound,
    hψ, hψ_cp, hμp, hDp, hdDp,
    hint_μpψ, hint_dμpψ, hint_μpdψ, hint_Dp_dψ, hint_dDpψ, hint_ddDpψ, hint_dDp_dψ, hint_Dp_ddψ,
    weakResidual_eq_zero_of_fokkerPlanck_pde μ D p ψ 1 hs hp_meas hp_int hrhs_meas hbound_int
      hfp hbound hψ hψ_cp hμp hDp hdDp hint_μpψ hint_dμpψ hint_μpdψ hint_Dp_dψ hint_dDpψ
      hint_ddDpψ hint_dDp_dψ hint_Dp_ddψ⟩

/-- Expectation form of the weak Fokker-Planck equation (Section 2.1): for a nonnegative
measurable density $p(\cdot, t)$ on $\mathbb{R}^d$, `densityExpectation p g t` equals the integral
of $g$ against `volume.withDensity (fun x ↦ ENNReal.ofReal (p x t))`. -/
theorem weak_form_expectation_eq {d : ℕ}
    (p : (Fin d → ℝ) → ℝ → ℝ) (g : (Fin d → ℝ) → ℝ) (t : ℝ)
    (hp_meas : Measurable (fun x ↦ p x t))
    (hp_nonneg : ∀ x : Fin d → ℝ, 0 ≤ p x t) :
    densityExpectation p g t =
      ∫ x : Fin d → ℝ, g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x t)) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (p x t)) := ENNReal.measurable_ofReal.comp hp_meas
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top),
    densityExpectation_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp_nonneg x), smul_eq_mul]

/-! ### 2. Test-Function Derivative Bounds and Uniform Continuity -/

lemma coordPartial_eq_fderiv_single {d : ℕ} (i : Fin d) {F : (Fin d → ℝ) → ℝ}
    (hF : Differentiable ℝ F) :
    coordPartial i F = fun x ↦ fderiv ℝ F x (Pi.single i 1) := by
  funext x
  rw [coordPartial_apply]
  exact (hF x).lineDeriv_eq_fderiv

lemma contDiff_coordPartial_of_le {d : ℕ} {n m : WithTop ℕ∞}
    (i : Fin d) {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ n F) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (coordPartial i F) := by
  have h1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hmn
  have hdiff : Differentiable ℝ F := (hF.of_le h1).differentiable one_ne_zero
  rw [coordPartial_eq_fderiv_single i hdiff]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp (hF.fderiv_right hmn)

lemma hasCompactSupport_coordPartial {d : ℕ} (i : Fin d) {ψ : (Fin d → ℝ) → ℝ}
    (hψ : Differentiable ℝ ψ) (hsupp : HasCompactSupport ψ) :
    HasCompactSupport (coordPartial i ψ) := by
  rw [coordPartial_eq_fderiv_single i hψ]
  exact hsupp.fderiv_apply ℝ (Pi.single i (1 : ℝ))

private lemma exists_abs_bound_of_continuous_hasCompactSupport {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (hsupp : HasCompactSupport f) : ∃ C, ∀ x, |f x| ≤ C := by
  obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact le_trans (by simpa only [Real.norm_eq_abs] using hM x hx) (le_max_left M 0)
  · have hfx : f x = 0 := Function.notMem_support.mp fun h ↦ hx (subset_tsupport f h)
    simp [hfx]

/-- A compactly supported $C^2$ test function on $\mathbb{R}^d$ has uniformly bounded function
values, first partials, and second partials, and uniformly continuous second partials. -/
theorem c2_bounded_uc_of_compactSupport {d : ℕ} {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    (∃ C₀, ∀ x, |ψ x| ≤ C₀) ∧
    (∀ i : Fin d, ∃ C₁, ∀ x, |coordPartial i ψ x| ≤ C₁) ∧
    (∀ i j : Fin d, ∃ C₂, ∀ x, |coordPartial i (coordPartial j ψ) x| ≤ C₂) ∧
    (∀ i j : Fin d, UniformContinuous (coordPartial i (coordPartial j ψ))) := by
  have hψ_diff : Differentiable ℝ ψ := (hψ.of_le (by norm_num)).differentiable one_ne_zero
  have hcp1 : ∀ i : Fin d, ContDiff ℝ 1 (coordPartial i ψ) := fun i ↦
    contDiff_coordPartial_of_le (m := 1) i hψ (by norm_num)
  have hsupp1 : ∀ i : Fin d, HasCompactSupport (coordPartial i ψ) := fun i ↦
    hasCompactSupport_coordPartial i hψ_diff hsupp
  have hcp2 : ∀ i j : Fin d, ContDiff ℝ 0 (coordPartial i (coordPartial j ψ)) := fun i j ↦
    contDiff_coordPartial_of_le (m := 0) i (hcp1 j) (by simp)
  have hsupp2 : ∀ i j : Fin d, HasCompactSupport (coordPartial i (coordPartial j ψ)) := fun i j ↦
    hasCompactSupport_coordPartial i ((hcp1 j).differentiable one_ne_zero) (hsupp1 j)
  refine ⟨exists_abs_bound_of_continuous_hasCompactSupport hψ.continuous hsupp,
    fun i ↦ exists_abs_bound_of_continuous_hasCompactSupport (hcp1 i).continuous (hsupp1 i),
    fun i j ↦ exists_abs_bound_of_continuous_hasCompactSupport (hcp2 i j).continuous (hsupp2 i j),
    fun i j ↦ (hsupp2 i j).uniformContinuous_of_continuous (hcp2 i j).continuous⟩

/-- Every Schwartz test function $\psi \in \mathcal{S}(\mathbb{R}^d, \mathbb{R})$ is $C^2$ with
uniformly bounded values, first partials, second partials, and uniformly continuous second
partials. -/
theorem c2_bounded_uc_of_schwartz {d : ℕ} (ψ : SchwartzMap (Fin d → ℝ) ℝ) :
    ContDiff ℝ 2 (ψ : (Fin d → ℝ) → ℝ) ∧
    (∃ C₀, ∀ x, |ψ x| ≤ C₀) ∧
    (∀ i : Fin d, ∃ C₁, ∀ x, |coordPartial i ψ x| ≤ C₁) ∧
    (∀ i j : Fin d, ∃ C₂, ∀ x, |coordPartial i (coordPartial j ψ) x| ≤ C₂) ∧
    (∀ i j : Fin d, UniformContinuous (coordPartial i (coordPartial j ψ))) := by
  let d1 : Fin d → SchwartzMap (Fin d → ℝ) ℝ := fun i ↦
    SchwartzMap.evalCLM ℝ (Fin d → ℝ) ℝ (Pi.single i 1)
      (SchwartzMap.fderivCLM ℝ (Fin d → ℝ) ℝ ψ)
  let d2 : Fin d → Fin d → SchwartzMap (Fin d → ℝ) ℝ := fun i j ↦
    SchwartzMap.evalCLM ℝ (Fin d → ℝ) ℝ (Pi.single i 1)
      (SchwartzMap.fderivCLM ℝ (Fin d → ℝ) ℝ (d1 j))
  have hd1 : ∀ i x, coordPartial i (ψ : (Fin d → ℝ) → ℝ) x = d1 i x := fun i x ↦ by
    rw [coordPartial_eq_fderiv_single i ψ.differentiable]
    simp [d1, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]
  have hd2 : ∀ i j x, coordPartial i (coordPartial j (ψ : (Fin d → ℝ) → ℝ)) x = d2 i j x :=
    fun i j x ↦ by
      have hfun : coordPartial j (ψ : (Fin d → ℝ) → ℝ) = fun y ↦ d1 j y := funext (hd1 j)
      rw [hfun, coordPartial_eq_fderiv_single i (d1 j).differentiable]
      simp [d2, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]
  refine ⟨ψ.smooth 2,
    ⟨SchwartzMap.seminorm ℝ 0 0 ψ, fun x ↦ by
      simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ ψ x⟩,
    fun i ↦ ⟨SchwartzMap.seminorm ℝ 0 0 (d1 i), fun x ↦ by
      rw [hd1 i x]; simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ (d1 i) x⟩,
    fun i j ↦ ⟨SchwartzMap.seminorm ℝ 0 0 (d2 i j), fun x ↦ by
      rw [hd2 i j x]
      simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ (d2 i j) x⟩,
    fun i j ↦ ?_⟩
  have hfun : coordPartial i (coordPartial j (ψ : (Fin d → ℝ) → ℝ)) = fun x ↦ d2 i j x :=
    funext (hd2 i j)
  rw [hfun]
  exact (d2 i j).continuous.uniformContinuous_of_tendsto_cocompact (d2 i j).tendsto_cocompact

end Papers.arxiv_2209_02628
