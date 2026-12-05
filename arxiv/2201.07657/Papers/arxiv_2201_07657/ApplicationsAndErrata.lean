module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Thi Khanh Hien, Dimitri Papadimitriou,
   "Multiblock ADMM for nonsmooth nonconvex optimization with nonlinear coupling constraints",
   arXiv:2201.07657, https://arxiv.org/abs/2201.07657. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07657.Defs
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Applications, Closed-Form Updates, Errata Counterexamples, and Non-Vacuity for mADMM

Formalizes Section 4 (`svm_quad`), Lemma 1 (`lemma:x1-solution` and Appendix A.4 `lemma:solution`),
compiling counterexamples for Theorem 2 and Lemma 1, and a concrete joint non-vacuity witness for
Algorithm 1 (`mADMM`) from Le Thi Khanh Hien and Dimitri Papadimitriou, *Multiblock ADMM for
nonsmooth nonconvex optimization with nonlinear coupling constraints* (`arXiv:2201.07657`).

## Main declarations

- `Papers.arxiv_2201_07657.nlqProblem`, `Papers.arxiv_2201_07657.regularized_nlq_iff_nlq2`:
  equivalence of `min_x g(x) + h(φ(x))` and `min_{x, y} g(x) + h(y)` subject to `φ(x) - y = 0`.
- `Papers.arxiv_2201_07657.logisticLoss`, `Papers.arxiv_2201_07657.gradient_logisticLoss_eq`,
  `Papers.arxiv_2201_07657.norm_gradient_logisticLoss_sub_le`: `(1 / (4 * q))`-Lipschitz gradient
  of the `ℓ₁`-regularized logistic regression loss.
- `Papers.arxiv_2201_07657.quadClassifierCoupling`,
  `Papers.arxiv_2201_07657.quadClassifierAugTerm`,
  `Papers.arxiv_2201_07657.isRelativelySmoothOn_quadClassifierAugTerm`,
  `Papers.arxiv_2201_07657.x2_prox_update_spec`, `Papers.arxiv_2201_07657.x3_grad_update_spec`:
  relative smoothness with respect to `Optimization.quarticKernel` and closed-form `x₂`, `x₃` steps.
- `Papers.arxiv_2201_07657.softThreshSign`, `Papers.arxiv_2201_07657.softThreshNorm`,
  `Papers.arxiv_2201_07657.cubicDepressedRoot`,
  `Papers.arxiv_2201_07657.lemma_x1_solution_repaired`: repaired closed-form `x₁` update for all
  `c̃ ∈ ℝ^d` (`∃ i, λ₁ < |c̃_i|` and `∀ i, |c̃_i| ≤ λ₁`).
- `Papers.arxiv_2201_07657.erratum_lemma_x1_solution_zero_c_counterexample`,
  `Papers.arxiv_2201_07657.erratum_lemma_x1_solution_small_c_counterexample`,
  `Papers.arxiv_2201_07657.erratum_thm_global_exponent_counterexample`: compiling counterexamples
  documented in `README.md#formalization-notes`.
- `Papers.arxiv_2201_07657.quadDemoProblem`,
  `Papers.arxiv_2201_07657.exists_nontrivial_madmm_instance`: joint non-vacuity instance.

## Source correspondence

- `mADMM.tex`: Section 4 (`regularized_nlq`, `nlq_2`, `svm_quad`,
  `h1`, `eq:updatex_k`), Lemma 1 (`lemma:x1-solution`), Appendix A.4 (`lemma:solution`), and
  Theorem 2 (`thrm:global`).

## Formalization Notes

See `README.md#formalization-notes` for Theorem 2 (`-(1 - σ)/(σ - 1) = 1` vs
`-(1 - σ)/(2σ - 1)`) and Lemma 1 (`c̃ = 0` branch and `0 < ‖c̃‖_∞ ≤ λ₁` division by zero).
-/

public section

namespace Papers.arxiv_2201_07657

open Filter Topology InnerProductSpace

private lemma hasGradientAt_of_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {g x : H} (hf : HasFDerivAt f (innerSL ℝ g) x) :
    HasGradientAt f g x := by
  convert hf.hasGradientAt
  symm
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext v
  simp [toDual_apply_apply, innerSL_apply_apply]

/-! ### 1. Composite Reformulation (`regularized_nlq` ↔ `nlq_2`) -/

section CompositeReformulation

variable {m : ℕ} {E : Fin m → Type*} {W : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Reformulation of `min_x ∑_i g_i(x_i) + h(φ(x))` (`regularized_nlq`) as a two-block `Problem`
`min_{x, y} ∑_i g_i(x_i) + h(y)` subject to `φ(x) - y = 0` (`nlq_2`). -/
noncomputable def nlqProblem (g : ∀ i : Fin m, E i → EReal) (h : W → ℝ)
    (φ : PiLp 2 E → W) : Problem m E W W where
  f := 0
  g := g
  h := h
  φ := φ
  B := -ContinuousLinearMap.id ℝ W

/-- Feasibility in `nlqProblem g h φ` is equivalent to `y = φ x`. -/
theorem mem_nlqProblem_feasibleSet_iff (g : ∀ i : Fin m, E i → EReal) (h : W → ℝ)
    (φ : PiLp 2 E → W) (p : PiLp 2 E × W) :
    p ∈ (nlqProblem g h φ).FeasibleSet ↔ p.2 = φ p.1 := by
  simp only [Problem.mem_feasibleSet_iff, nlqProblem, neg_apply,
    ContinuousLinearMap.id_apply, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

/-- Equivalence of global minimizers between `regularized_nlq` and `nlq_2`. -/
theorem regularized_nlq_iff_nlq2 (g : ∀ i : Fin m, E i → EReal) (h : W → ℝ)
    (φ : PiLp 2 E → W) (xStar : PiLp 2 E) :
    (∀ x : PiLp 2 E,
      (∑ i : Fin m, g i (xStar.ofLp i)) + (h (φ xStar) : EReal) ≤
        (∑ i : Fin m, g i (x.ofLp i)) + (h (φ x) : EReal)) ↔
    ((xStar, φ xStar) ∈ (nlqProblem g h φ).FeasibleSet ∧
      ∀ p ∈ (nlqProblem g h φ).FeasibleSet,
        (nlqProblem g h φ).objectiveF xStar + ((nlqProblem g h φ).h (φ xStar) : EReal) ≤
          (nlqProblem g h φ).objectiveF p.1 + ((nlqProblem g h φ).h p.2 : EReal)) := by
  have hobj : ∀ x : PiLp 2 E,
      (nlqProblem g h φ).objectiveF x = ∑ i : Fin m, g i (x.ofLp i) := fun x ↦ by
    simp [Problem.objectiveF_def, Problem.sepG_def, nlqProblem]
  constructor
  · intro hmin
    refine ⟨(mem_nlqProblem_feasibleSet_iff g h φ _).mpr rfl, fun p hp ↦ ?_⟩
    rw [mem_nlqProblem_feasibleSet_iff] at hp
    rw [hobj xStar, hobj p.1, hp]
    exact hmin p.1
  · rintro ⟨_, hmin⟩ x
    have hmem : (x, φ x) ∈ (nlqProblem g h φ).FeasibleSet :=
      (mem_nlqProblem_feasibleSet_iff g h φ _).mpr rfl
    have hle := hmin (x, φ x) hmem
    rwa [hobj xStar, hobj x] at hle

end CompositeReformulation

/-! ### 2. Quadratic-Classifier `ℓ₁`-Regularized Logistic Regression (`svm_quad`) -/

section LogisticRegression

/-- Logistic regression loss `h(y) = (1 / q) ∑_{i=1}^q log(1 + exp(-b_i y_i))`. -/
noncomputable def logisticLoss {q : ℕ} (b y : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (1 / (q : ℝ)) * ∑ i : Fin q, Real.log (1 + Real.exp (-b i * y i))

private noncomputable def logisticScalarDeriv (s t : ℝ) : ℝ :=
  (-s * Real.exp (-s * t)) / (1 + Real.exp (-s * t))

/-- Exact gradient vector `∇h(y)` of `logisticLoss b`. -/
noncomputable def logisticGrad {q : ℕ} (b y : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i : Fin q ↦ (1 / (q : ℝ)) * logisticScalarDeriv (b i) (y i)

private lemma hasDerivAt_logisticScalar (s t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.log (1 + Real.exp (-s * u))) (logisticScalarDeriv s t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -s * u) (-s) t := by
    simpa using (hasDerivAt_id t).const_mul (-s)
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (Real.exp (-s * t) * (-s)) t :=
    (Real.hasDerivAt_exp (-s * t)).comp t h1
  have h3 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
    convert h2.const_add (1 : ℝ) using 1
    ring
  have hpos : 1 + Real.exp (-s * t) ≠ 0 := by positivity
  refine ((Real.hasDerivAt_log hpos).comp t h3).congr_deriv ?_
  unfold logisticScalarDeriv
  ring

private lemma hasDerivAt_logisticScalarDeriv (s t : ℝ) :
    HasDerivAt (logisticScalarDeriv s)
      ((s ^ 2 * Real.exp (-s * t)) / (1 + Real.exp (-s * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -s * u) (-s) t := by
    simpa using (hasDerivAt_id t).const_mul (-s)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t :=
    ((Real.hasDerivAt_exp (-s * t)).comp t h1).congr_deriv (by ring)
  have hnum : HasDerivAt (fun u : ℝ ↦ -s * Real.exp (-s * u))
      (s ^ 2 * Real.exp (-s * t)) t :=
    (hexp.const_mul (-s)).congr_deriv (by ring)
  have hden : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-s * u)) (-s * Real.exp (-s * t)) t :=
    hexp.const_add (1 : ℝ)
  have hne : 1 + Real.exp (-s * t) ≠ 0 := by positivity
  refine (hnum.div hden hne).congr_deriv ?_
  field_simp [hne]
  ring

private lemma logisticScalarDeriv_lip {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) (t₁ t₂ : ℝ) :
    ‖logisticScalarDeriv s t₁ - logisticScalarDeriv s t₂‖ ≤ (1 / 4 : ℝ) * ‖t₁ - t₂‖ := by
  have hs_sq : s ^ 2 = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_logisticScalarDeriv s t).hasDerivWithinAt)
    (fun t _ ↦ ?_) convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  set u := Real.exp (-s * t)
  have hu : 0 < u := Real.exp_pos _
  have hpos : 0 ≤ (s ^ 2 * u) / (1 + u) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hpos, hs_sq, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - u)]

/-- Fréchet gradient `HasGradientAt (logisticLoss b) (logisticGrad b y) y`. -/
theorem hasGradientAt_logisticLoss {q : ℕ} (b y : EuclideanSpace ℝ (Fin q)) :
    HasGradientAt (logisticLoss b) (logisticGrad b y) y := by
  refine hasGradientAt_of_innerSL ?_
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin q) ↦
      ∑ i : Fin q, Real.log (1 + Real.exp (-b i * z i)))
      (∑ i : Fin q, logisticScalarDeriv (b i) (y i) •
        (PiLp.proj 2 (fun _ : Fin q ↦ ℝ) i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)) y := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_logisticScalar (b i) (y i)).comp_hasFDerivAt y
      (PiLp.proj 2 (fun _ : Fin q ↦ ℝ) i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).hasFDerivAt
  have hfull : HasFDerivAt (logisticLoss b)
      ((1 / (q : ℝ)) • ∑ i : Fin q, logisticScalarDeriv (b i) (y i) •
        (PiLp.proj 2 (fun _ : Fin q ↦ ℝ) i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)) y :=
    hsum.const_mul (1 / (q : ℝ))
  convert hfull using 1
  ext v
  simp only [logisticGrad, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, smul_apply, sum_apply, PiLp.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `gradient (logisticLoss b) y = logisticGrad b y`. -/
theorem gradient_logisticLoss_eq {q : ℕ} (b y : EuclideanSpace ℝ (Fin q)) :
    gradient (logisticLoss b) y = logisticGrad b y :=
  (hasGradientAt_logisticLoss b y).gradient

/-- `(1 / (4 * q))`-Lipschitz continuity of `gradient (logisticLoss b)` when `b_i ∈ {-1, 1}`. -/
theorem norm_gradient_logisticLoss_sub_le {q : ℕ} {b : EuclideanSpace ℝ (Fin q)}
    (hb : ∀ i : Fin q, b i ∈ ({-1, 1} : Set ℝ)) (y₁ y₂ : EuclideanSpace ℝ (Fin q)) :
    ‖gradient (logisticLoss b) y₁ - gradient (logisticLoss b) y₂‖ ≤
      (1 / (4 * (q : ℝ))) * ‖y₁ - y₂‖ := by
  rw [gradient_logisticLoss_eq, gradient_logisticLoss_eq]
  have hL_nn : 0 ≤ (1 / (4 * (q : ℝ))) := by positivity
  have hsq : ‖logisticGrad b y₁ - logisticGrad b y₂‖ ^ 2 ≤
      ((1 / (4 * (q : ℝ))) * ‖y₁ - y₂‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := logisticScalarDeriv_lip (hb i) (y₁ i) (y₂ i)
    simp only [Real.norm_eq_abs] at hi
    simp only [logisticGrad, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hdiff : (1 / (q : ℝ)) * logisticScalarDeriv (b i) (y₁ i) -
        (1 / (q : ℝ)) * logisticScalarDeriv (b i) (y₂ i) =
        (1 / (q : ℝ)) * (logisticScalarDeriv (b i) (y₁ i) - logisticScalarDeriv (b i) (y₂ i)) :=
      by ring
    rw [hdiff, mul_pow]
    have hq_nn : 0 ≤ (1 / (q : ℝ)) ^ 2 := sq_nonneg _
    have hstep : (logisticScalarDeriv (b i) (y₁ i) - logisticScalarDeriv (b i) (y₂ i)) ^ 2 ≤
        ((1 / 4 : ℝ) * |y₁ i - y₂ i|) ^ 2 := by
      rw [← sq_abs (logisticScalarDeriv (b i) (y₁ i) - logisticScalarDeriv (b i) (y₂ i))]
      exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hi
    calc (1 / (q : ℝ)) ^ 2 *
            (logisticScalarDeriv (b i) (y₁ i) - logisticScalarDeriv (b i) (y₂ i)) ^ 2
        ≤ (1 / (q : ℝ)) ^ 2 * ((1 / 4 : ℝ) * |y₁ i - y₂ i|) ^ 2 :=
          mul_le_mul_of_nonneg_left hstep hq_nn
      _ = (1 / (4 * (q : ℝ))) ^ 2 * (y₁ i - y₂ i) ^ 2 := by
          rw [mul_pow, sq_abs]; ring
  nlinarith [norm_nonneg (logisticGrad b y₁ - logisticGrad b y₂),
    mul_nonneg hL_nn (norm_nonneg (y₁ - y₂))]

end LogisticRegression

section QuadraticClassifierUpdates

/-- Quadratic-classifier coupling map `φ_i(x₁, x₂, x₃) = ⟪a_i, x₁⟫^2 + ⟪a_i, x₂⟫ + x₃`
(`svm_quad`, line 810). -/
noncomputable def quadClassifierCoupling {q d : ℕ}
    (a : Fin q → EuclideanSpace ℝ (Fin d)) (i : Fin q)
    (x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ⟪a i, x.1⟫_ℝ ^ 2 + ⟪a i, x.2.1⟫_ℝ + x.2.2

/-- Augmented Lagrangian coupling summand
`f_i(x₁) = ω_i (φ_i(x) - y_i) + (β / 2) (φ_i(x) - y_i)^2` as a function of `x₁`. -/
noncomputable def quadClassifierAugTerm {q d : ℕ}
    (a : Fin q → EuclideanSpace ℝ (Fin d)) (i : Fin q)
    (x₂ : EuclideanSpace ℝ (Fin d)) (x₃ yᵢ ωᵢ β : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let r := quadClassifierCoupling a i (x₁, x₂, x₃) - yᵢ
  ωᵢ * r + (β / 2) * r ^ 2

/-- Relative smoothness constant
`l_i = 2 ‖a_i‖^2 max(|ω_i - β y_i| + β |⟪a_i, x₂⟫ + x₃|, 3 β ‖a_i‖^2)` (line 841). -/
noncomputable def quadClassifierSmoothConst {q d : ℕ}
    (a : Fin q → EuclideanSpace ℝ (Fin d)) (i : Fin q)
    (x₂ : EuclideanSpace ℝ (Fin d)) (x₃ yᵢ ωᵢ β : ℝ) : ℝ :=
  2 * ‖a i‖ ^ 2 * max (|ωᵢ - β * yᵢ| + β * |⟪a i, x₂⟫_ℝ + x₃|) (3 * β * ‖a i‖ ^ 2)

/-- Partial gradient `∇_{x₁} f_i(x) = 2 (ω_i + β (φ_i(x) - y_i)) ⟪a_i, x₁⟫ a_i` (line 822). -/
theorem hasGradientAt_quadClassifierAugTerm {q d : ℕ}
    (a : Fin q → EuclideanSpace ℝ (Fin d)) (i : Fin q)
    (x₂ : EuclideanSpace ℝ (Fin d)) (x₃ yᵢ ωᵢ β : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadClassifierAugTerm a i x₂ x₃ yᵢ ωᵢ β)
      ((2 * (ωᵢ + β * (quadClassifierCoupling a i (x₁, x₂, x₃) - yᵢ)) * ⟪a i, x₁⟫_ℝ) • a i)
      x₁ := by
  refine hasGradientAt_of_innerSL ?_
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, z⟫_ℝ)
      (innerSL ℝ (a i)) x₁ := (innerSL ℝ (a i)).hasFDerivAt
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, z⟫_ℝ ^ 2)
      ((2 * ⟪a i, x₁⟫_ℝ) • innerSL ℝ (a i)) x₁ := by
    convert hlin.pow 2 using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hr : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦ quadClassifierCoupling a i (z, x₂, x₃) - yᵢ)
      ((2 * ⟪a i, x₁⟫_ℝ) • innerSL ℝ (a i)) x₁ := by
    convert hsq.add_const (⟪a i, x₂⟫_ℝ + x₃ - yᵢ) using 1
    ext z
    simp only [quadClassifierCoupling]
    ring
  have hr2 : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (quadClassifierCoupling a i (z, x₂, x₃) - yᵢ) ^ 2)
      ((2 * (quadClassifierCoupling a i (x₁, x₂, x₃) - yᵢ)) •
        ((2 * ⟪a i, x₁⟫_ℝ) • innerSL ℝ (a i))) x₁ := by
    convert hr.pow 2 using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  convert (hr.const_mul ωᵢ).add (hr2.const_mul (β / 2)) using 1
  · ext v
    dsimp only [quadClassifierAugTerm, Pi.add_apply]
  · ext v
    simp [innerSL_apply_apply]
    ring

private lemma line_convex_of_second_deriv_nonneg {η η' η'' : ℝ → ℝ}
    (h1 : ∀ s : ℝ, HasDerivAt η (η' s) s)
    (h2 : ∀ s : ℝ, HasDerivAt η' (η'' s) s)
    (hnn : ∀ s : ℝ, 0 ≤ η'' s) :
    η 0 + η' 0 ≤ η 1 := by
  have hmono : Monotone η' := monotone_of_deriv_nonneg (fun s ↦ (h2 s).differentiableAt)
    (fun s ↦ by rw [(h2 s).deriv]; exact hnn s)
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope η η' zero_lt_one
    (fun s _ ↦ (h1 s).continuousAt.continuousWithinAt)
    (fun s _ ↦ h1 s)
  have hle : η' 0 ≤ η' ξ := hmono hξ.1.le
  rw [sub_zero, div_one] at hmv
  linarith

/-- Relative smoothness of `x₁ ↦ f_i(x)` with respect to `Optimization.quarticKernel` with
constant `quadClassifierSmoothConst` (`mADMM.tex`, lines 836–841). -/
theorem isRelativelySmoothOn_quadClassifierAugTerm {q d : ℕ}
    (a : Fin q → EuclideanSpace ℝ (Fin d)) (i : Fin q)
    (x₂ : EuclideanSpace ℝ (Fin d)) (x₃ yᵢ ωᵢ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Optimization.IsRelativelySmoothOn Set.univ
      (quadClassifierSmoothConst a i x₂ x₃ yᵢ ωᵢ β)
      Optimization.quarticKernel
      (quadClassifierAugTerm a i x₂ x₃ yᵢ ωᵢ β) := by
  rw [Optimization.isRelativelySmoothOn_iff_of_hasGradientAt
    (fun x _ ↦ (Optimization.hasFDerivAt_quarticKernel x).hasGradientAt)
    (fun x _ ↦ hasGradientAt_quadClassifierAugTerm a i x₂ x₃ yᵢ ωᵢ β x)]
  intro x₁ _ z₁ _
  set L := quadClassifierSmoothConst a i x₂ x₃ yᵢ ωᵢ β
  set d₁ := x₁ - z₁
  set α := ⟪a i, x₂⟫_ℝ + x₃ - yᵢ
  set c₀ := ωᵢ + β * α
  set u := ⟪a i, x₁⟫_ℝ
  set v := ⟪a i, z₁⟫_ℝ
  have hL_ge1 : 2 * ‖a i‖ ^ 2 * (|ωᵢ - β * yᵢ| + β * |⟪a i, x₂⟫_ℝ + x₃|) ≤ L :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hL_ge2 : 6 * β * ‖a i‖ ^ 4 ≤ L := by
    calc 6 * β * ‖a i‖ ^ 4 = 2 * ‖a i‖ ^ 2 * (3 * β * ‖a i‖ ^ 2) := by ring
      _ ≤ L := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hc₀ : |c₀| ≤ |ωᵢ - β * yᵢ| + β * |⟪a i, x₂⟫_ℝ + x₃| := by
    have hsplit : c₀ = (ωᵢ - β * yᵢ) + β * (⟪a i, x₂⟫_ℝ + x₃) := by dsimp [c₀, α]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hβ])
  let η : ℝ → ℝ := fun s ↦
    L * Optimization.quarticKernel (z₁ + s • d₁) -
      quadClassifierAugTerm a i x₂ x₃ yᵢ ωᵢ β (z₁ + s • d₁)
  let η' : ℝ → ℝ := fun s ↦
    L * (1 + ‖z₁ + s • d₁‖ ^ 2) * ⟪z₁ + s • d₁, d₁⟫_ℝ -
      2 * (c₀ + β * (v + s * (u - v)) ^ 2) * (v + s * (u - v)) * (u - v)
  let η'' : ℝ → ℝ := fun s ↦
    L * ((1 + ‖z₁ + s • d₁‖ ^ 2) * ‖d₁‖ ^ 2 + 2 * ⟪z₁ + s • d₁, d₁⟫_ℝ ^ 2) -
      (2 * c₀ + 6 * β * (v + s * (u - v)) ^ 2) * (u - v) ^ 2
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ z₁ + t • d₁) d₁ s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const d₁).const_add z₁
  have hnorm2 : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ ‖z₁ + t • d₁‖ ^ 2) (2 * ⟪z₁ + s • d₁, d₁⟫_ℝ) s := fun s ↦ by
    have hquad : (fun t : ℝ ↦ ‖z₁ + t • d₁‖ ^ 2) =
        fun t : ℝ ↦ ‖z₁‖ ^ 2 + (2 * ⟪z₁, d₁⟫_ℝ) * t + ‖d₁‖ ^ 2 * t ^ 2 := by
      ext t
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    rw [hquad]
    have ht1 : HasDerivAt (fun t : ℝ ↦ (2 * ⟪z₁, d₁⟫_ℝ) * t) (2 * ⟪z₁, d₁⟫_ℝ) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * ⟪z₁, d₁⟫_ℝ)
    have ht2 : HasDerivAt (fun t : ℝ ↦ ‖d₁‖ ^ 2 * t ^ 2) (2 * s * ‖d₁‖ ^ 2) s :=
      (((hasDerivAt_id s).pow 2).const_mul (‖d₁‖ ^ 2)).congr_deriv (by simp; ring)
    refine ((ht1.const_add (‖z₁‖ ^ 2)).add ht2).congr_deriv ?_
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hinner_d : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ ⟪z₁ + t • d₁, d₁⟫_ℝ) (‖d₁‖ ^ 2) s := fun s ↦ by
    have h := (innerSL ℝ d₁).hasFDerivAt.comp_hasDerivAt s (hline s)
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm d₁,
      real_inner_self_eq_norm_sq] using h
  have hw_eq : ∀ s : ℝ, ⟪a i, z₁ + s • d₁⟫_ℝ = v + s * (u - v) := fun s ↦ by
    simp only [d₁, u, v, inner_add_right, inner_smul_right, inner_sub_right]
  have h1 : ∀ s : ℝ, HasDerivAt η (η' s) s := fun s ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ Optimization.quarticKernel (z₁ + t • d₁))
        ((1 + ‖z₁ + s • d₁‖ ^ 2) * ⟪z₁ + s • d₁, d₁⟫_ℝ) s := by
      have hf := (Optimization.hasFDerivAt_quarticKernel (z₁ + s • d₁)).comp_hasDerivAt s
        (hline s)
      refine hf.congr_deriv ?_
      rw [innerSL_apply_apply, Optimization.quarticKernelGrad_def, real_inner_smul_left]
    have hw : HasDerivAt (fun t : ℝ ↦ v + t * (u - v)) (u - v) s := by
      simpa using ((hasDerivAt_id s).mul_const (u - v)).const_add v
    have haug_eq : (fun t : ℝ ↦ quadClassifierAugTerm a i x₂ x₃ yᵢ ωᵢ β (z₁ + t • d₁)) =
        fun t : ℝ ↦ (ωᵢ * α + (β / 2) * α ^ 2) +
          c₀ * (v + t * (u - v)) ^ 2 + (β / 2) * (v + t * (u - v)) ^ 4 := by
      ext t
      dsimp only [quadClassifierAugTerm, quadClassifierCoupling]
      rw [hw_eq t]
      dsimp only [c₀, α]
      ring
    have haug : HasDerivAt (fun t : ℝ ↦ quadClassifierAugTerm a i x₂ x₃ yᵢ ωᵢ β (z₁ + t • d₁))
        (2 * (c₀ + β * (v + s * (u - v)) ^ 2) * (v + s * (u - v)) * (u - v)) s := by
      rw [haug_eq]
      convert (((hw.pow 2).const_mul c₀).const_add (ωᵢ * α + (β / 2) * α ^ 2)).add
        ((hw.pow 4).const_mul (β / 2)) using 1
      ring
    convert (hq.const_mul L).sub haug using 1
    dsimp only [η']
    ring
  have h2 : ∀ s : ℝ, HasDerivAt η' (η'' s) s := fun s ↦ by
    have hp1 : HasDerivAt (fun t : ℝ ↦ (1 + ‖z₁ + t • d₁‖ ^ 2) * ⟪z₁ + t • d₁, d₁⟫_ℝ)
        ((2 * ⟪z₁ + s • d₁, d₁⟫_ℝ) * ⟪z₁ + s • d₁, d₁⟫_ℝ +
          (1 + ‖z₁ + s • d₁‖ ^ 2) * ‖d₁‖ ^ 2) s :=
      ((hnorm2 s).const_add (1 : ℝ)).mul (hinner_d s)
    have hw : HasDerivAt (fun t : ℝ ↦ v + t * (u - v)) (u - v) s := by
      simpa using ((hasDerivAt_id s).mul_const (u - v)).const_add v
    have hp2 : HasDerivAt
        (fun t : ℝ ↦ 2 * (c₀ + β * (v + t * (u - v)) ^ 2) * (v + t * (u - v)) * (u - v))
        ((2 * c₀ + 6 * β * (v + s * (u - v)) ^ 2) * (u - v) ^ 2) s := by
      have hpoly :
          (fun t : ℝ ↦ 2 * (c₀ + β * (v + t * (u - v)) ^ 2) * (v + t * (u - v)) * (u - v)) =
          fun t : ℝ ↦ (2 * c₀ * (u - v)) * (v + t * (u - v)) +
            (2 * β * (u - v)) * (v + t * (u - v)) ^ 3 := by
        ext t; ring
      rw [hpoly]
      convert (hw.const_mul (2 * c₀ * (u - v))).add
        ((hw.pow 3).const_mul (2 * β * (u - v))) using 1
      ring
    convert (hp1.const_mul L).sub hp2 using 1
    · ext t; dsimp only [η', Pi.sub_apply]; ring
    · ring
  have hnn : ∀ s : ℝ, 0 ≤ η'' s := fun s ↦ by
    dsimp only [η'']
    have huv : (u - v) ^ 2 ≤ ‖a i‖ ^ 2 * ‖d₁‖ ^ 2 := by
      have hdiff : u - v = ⟪a i, d₁⟫_ℝ := by simp [u, v, d₁, inner_sub_right]
      rw [hdiff, ← sq_abs, ← mul_pow]
      exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (abs_real_inner_le_norm (a i) d₁)
    have hw_sq : (v + s * (u - v)) ^ 2 ≤ ‖a i‖ ^ 2 * ‖z₁ + s • d₁‖ ^ 2 := by
      rw [← hw_eq s, ← sq_abs, ← mul_pow]
      exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr
        (abs_real_inner_le_norm (a i) (z₁ + s • d₁))
    have ht1 : 2 * c₀ * (u - v) ^ 2 ≤ L * ‖d₁‖ ^ 2 := by
      calc 2 * c₀ * (u - v) ^ 2
          ≤ 2 * |c₀| * (u - v) ^ 2 := by
            gcongr; exact le_abs_self c₀
        _ ≤ 2 * (|ωᵢ - β * yᵢ| + β * |⟪a i, x₂⟫_ℝ + x₃|) * (‖a i‖ ^ 2 * ‖d₁‖ ^ 2) := by
            gcongr
        _ = (2 * ‖a i‖ ^ 2 * (|ωᵢ - β * yᵢ| + β * |⟪a i, x₂⟫_ℝ + x₃|)) * ‖d₁‖ ^ 2 := by ring
        _ ≤ L * ‖d₁‖ ^ 2 := by gcongr
    have ht2 : 6 * β * (v + s * (u - v)) ^ 2 * (u - v) ^ 2 ≤
        L * (‖z₁ + s • d₁‖ ^ 2 * ‖d₁‖ ^ 2) := by
      have hprod : (v + s * (u - v)) ^ 2 * (u - v) ^ 2 ≤
          ‖a i‖ ^ 4 * (‖z₁ + s • d₁‖ ^ 2 * ‖d₁‖ ^ 2) := by
        calc (v + s * (u - v)) ^ 2 * (u - v) ^ 2
            ≤ (‖a i‖ ^ 2 * ‖z₁ + s • d₁‖ ^ 2) * (‖a i‖ ^ 2 * ‖d₁‖ ^ 2) :=
              mul_le_mul hw_sq huv (sq_nonneg _) (by positivity)
          _ = ‖a i‖ ^ 4 * (‖z₁ + s • d₁‖ ^ 2 * ‖d₁‖ ^ 2) := by ring
      calc 6 * β * (v + s * (u - v)) ^ 2 * (u - v) ^ 2
          = (6 * β) * ((v + s * (u - v)) ^ 2 * (u - v) ^ 2) := by ring
        _ ≤ (6 * β) * (‖a i‖ ^ 4 * (‖z₁ + s • d₁‖ ^ 2 * ‖d₁‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (6 * β * ‖a i‖ ^ 4) * (‖z₁ + s • d₁‖ ^ 2 * ‖d₁‖ ^ 2) := by ring
        _ ≤ L * (‖z₁ + s • d₁‖ ^ 2 * ‖d₁‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hL_ge2 (by positivity)
    have hL_nn : 0 ≤ L := le_trans (by positivity) hL_ge2
    have hsq_nn : 0 ≤ L * (2 * ⟪z₁ + s • d₁, d₁⟫_ℝ ^ 2) := by positivity
    linarith
  have hstep := line_convex_of_second_deriv_nonneg h1 h2 hnn
  have h0 : η 0 = L * Optimization.quarticKernel z₁ -
      quadClassifierAugTerm a i x₂ x₃ yᵢ ωᵢ β z₁ := by simp [η]
  have h1_val : η 1 = L * Optimization.quarticKernel x₁ -
      quadClassifierAugTerm a i x₂ x₃ yᵢ ωᵢ β x₁ := by
    have hz : z₁ + (1 : ℝ) • d₁ = x₁ := by simp [d₁]
    simp only [η, hz]
  have h0' : η' 0 = L * ⟪Optimization.quarticKernelGrad z₁, d₁⟫_ℝ -
      ⟪(2 * (ωᵢ + β * (quadClassifierCoupling a i (z₁, x₂, x₃) - yᵢ)) * ⟪a i, z₁⟫_ℝ) • a i,
        d₁⟫_ℝ := by
    have hv_eq : v + (0 : ℝ) * (u - v) = ⟪a i, z₁⟫_ℝ := by simp [v]
    simp only [η', zero_smul, add_zero, hv_eq, real_inner_smul_left,
      Optimization.quarticKernelGrad_def, quadClassifierCoupling, d₁, inner_sub_right]
    dsimp only [c₀, α, u, v]
    ring
  rw [h0, h1_val, h0'] at hstep
  have htarget : quadClassifierAugTerm a i x₂ x₃ yᵢ ωᵢ β x₁ -
      quadClassifierAugTerm a i x₂ x₃ yᵢ ωᵢ β z₁ -
      ⟪(2 * (ωᵢ + β * (quadClassifierCoupling a i (z₁, x₂, x₃) - yᵢ)) * v) • a i, d₁⟫_ℝ ≤
      L * (Optimization.quarticKernel x₁ - Optimization.quarticKernel z₁ -
        ⟪Optimization.quarticKernelGrad z₁, d₁⟫_ℝ) := by
    dsimp only [v]
    linarith
  simpa only [toDual_symm_apply, innerSL_apply_apply] using htarget

/-- Coordinatewise soft-thresholding operator `prox_{τ ‖·‖₁}(v)_j = max(|v_j| - τ, 0) sgn(v_j)`. -/
noncomputable def softThresholdVec {d : ℕ} (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ max (|v j| - τ) 0 * Real.sign (v j)

private lemma scalar_softThreshold_optimality {τ v t : ℝ} (hτ : 0 ≤ τ) :
    τ * |max (|v| - τ) 0 * Real.sign v| +
        (1 / 2 : ℝ) * (max (|v| - τ) 0 * Real.sign v - v) ^ 2 ≤
      τ * |t| + (1 / 2 : ℝ) * (t - v) ^ 2 := by
  by_cases hgt : τ < v
  · have hv0 : 0 < v := lt_of_le_of_lt hτ hgt
    have habs : |v| = v := abs_of_pos hv0
    have hsign : Real.sign v = 1 := Real.sign_of_pos hv0
    have hnn_vt : 0 ≤ |v| - τ := by linarith
    have hmax : max (|v| - τ) 0 = v - τ := (max_eq_left hnn_vt).trans (by linarith)
    have hpos_vt : 0 < v - τ := sub_pos.mpr hgt
    rw [hmax, hsign, mul_one, abs_of_pos hpos_vt]
    nlinarith [le_abs_self t, sq_nonneg (t - (v - τ))]
  · by_cases hlt : v < -τ
    · have hv0 : v < 0 := by linarith
      have habs : |v| = -v := abs_of_neg hv0
      have hsign : Real.sign v = -1 := Real.sign_of_neg hv0
      have hnn_vt : 0 ≤ |v| - τ := by linarith
      have hmax : max (|v| - τ) 0 = -v - τ := (max_eq_left hnn_vt).trans (by linarith)
      have hpos_vt : 0 < -v - τ := by linarith [hlt]
      rw [hmax, hsign, mul_neg_one, abs_neg, abs_of_pos hpos_vt]
      nlinarith [neg_le_abs t, sq_nonneg (t - (v + τ))]
    · have habs : |v| ≤ τ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmax : max (|v| - τ) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, zero_mul, abs_zero, mul_zero, zero_add, zero_sub, neg_sq]
      have hvt : |v * t| ≤ τ * |t| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right habs (abs_nonneg t)
      have hvt_upper : v * t ≤ |v * t| := le_abs_self (v * t)
      have hdiff_nn : 0 ≤ (τ * |t| - v * t) + (1 / 2 : ℝ) * t ^ 2 := by
        have : 0 ≤ τ * |t| - v * t := by linarith
        positivity
      calc (1 / 2 : ℝ) * v ^ 2
          ≤ (1 / 2 : ℝ) * v ^ 2 + ((τ * |t| - v * t) + (1 / 2 : ℝ) * t ^ 2) :=
            le_add_of_nonneg_right hdiff_nn
        _ = τ * |t| + (1 / 2 : ℝ) * (t - v) ^ 2 := by ring

/-- Closed-form proximal-gradient update for `x₂` (`mADMM.tex`, line 874):
`x₂^{k+1} = prox_{(λ₂ / l₂) ‖·‖₁}(x₂^k - (1 / l₂) g₂)`. -/
theorem x2_prox_update_spec {d : ℕ} {lam2 l₂ : ℝ} (hlam2 : 0 ≤ lam2) (hl₂ : 0 < l₂)
    (x₂Prev g₂ x₂ : EuclideanSpace ℝ (Fin d)) :
    let x₂Star := softThresholdVec (lam2 / l₂) (x₂Prev - (1 / l₂) • g₂)
    lam2 * ∑ j : Fin d, |x₂Star j| + ⟪g₂, x₂Star - x₂Prev⟫_ℝ + (l₂ / 2) * ‖x₂Star - x₂Prev‖ ^ 2 ≤
      lam2 * ∑ j : Fin d, |x₂ j| + ⟪g₂, x₂ - x₂Prev⟫_ℝ + (l₂ / 2) * ‖x₂ - x₂Prev‖ ^ 2 := by
  intro x₂Star
  set v := x₂Prev - (1 / l₂) • g₂
  have hrewrite : ∀ z : EuclideanSpace ℝ (Fin d),
      lam2 * ∑ j : Fin d, |z j| + ⟪g₂, z - x₂Prev⟫_ℝ + (l₂ / 2) * ‖z - x₂Prev‖ ^ 2 =
        l₂ * (∑ j : Fin d, ((lam2 / l₂) * |z j| + (1 / 2 : ℝ) * (z j - v j) ^ 2)) -
          (1 / (2 * l₂)) * ‖g₂‖ ^ 2 := fun z ↦ by
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, v, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hl₂.ne']
    ring
  rw [hrewrite x₂Star, hrewrite x₂]
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hl₂.le) _
  simpa only [x₂Star, softThresholdVec, WithLp.ofLp_toLp] using
    scalar_softThreshold_optimality (div_nonneg hlam2 hl₂.le) (v := v.ofLp j) (t := x₂.ofLp j)

/-- Closed-form gradient update for `x₃` (`mADMM.tex`, line 880):
`x₃^{k+1} = x₃^k - (1 / l₃) g₃`. -/
theorem x3_grad_update_spec {l₃ : ℝ} (hl₃ : 0 < l₃) (x₃Prev g₃ x₃ : ℝ) :
    let x₃Star := x₃Prev - (1 / l₃) * g₃
    g₃ * (x₃Star - x₃Prev) + (l₃ / 2) * (x₃Star - x₃Prev) ^ 2 ≤
      g₃ * (x₃ - x₃Prev) + (l₃ / 2) * (x₃ - x₃Prev) ^ 2 := by
  intro x₃Star
  have hid : g₃ * (x₃ - x₃Prev) + (l₃ / 2) * (x₃ - x₃Prev) ^ 2 =
      -(1 / (2 * l₃)) * g₃ ^ 2 + (l₃ / 2) * (x₃ - x₃Star) ^ 2 := by
    dsimp only [x₃Star]
    field_simp [hl₃.ne']
    ring
  have hidStar : g₃ * (x₃Star - x₃Prev) + (l₃ / 2) * (x₃Star - x₃Prev) ^ 2 =
      -(1 / (2 * l₃)) * g₃ ^ 2 := by
    dsimp only [x₃Star]
    field_simp [hl₃.ne']
    ring
  rw [hid, hidStar]
  nlinarith [sq_nonneg (x₃ - x₃Star)]

end QuadraticClassifierUpdates

/-! ### 3. Lemma 1 (`lemma:x1-solution` / Appendix A.4 `lemma:solution`) -/

section Lemma1X1Update

/-- Soft-thresholded sign vector `T(c̃)_i = -max(|c̃_i| - λ₁, 0) sgn(c̃_i)`
(`mADMM.tex`, line 860). -/
noncomputable def softThreshSign {d : ℕ}
    (cTilde : EuclideanSpace ℝ (Fin d)) (lam1 : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ -(max (|cTilde i| - lam1) 0 * Real.sign (cTilde i))

/-- Soft-thresholded norm `c = √(∑_{i=1}^d max(|c̃_i| - λ₁, 0)^2)` (`mADMM.tex`, line 858). -/
noncomputable def softThreshNorm {d : ℕ}
    (cTilde : EuclideanSpace ℝ (Fin d)) (lam1 : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, max (|cTilde i| - lam1) 0 ^ 2)

/-- Odd depressed-cubic root `s₁ - s₂'` solving `l₁ t^3 + l₁ t = c` for every `c : ℝ` and
`l₁ > 0` (`mADMM.tex`, line 858). -/
noncomputable def cubicDepressedRoot (c l₁ : ℝ) : ℝ :=
  let disc := Real.sqrt (1 / 27 + c ^ 2 / (4 * l₁ ^ 2))
  (c / (2 * l₁) + disc) ^ (1 / 3 : ℝ) - (disc - c / (2 * l₁)) ^ (1 / 3 : ℝ)

/-- `x₁`-subproblem objective `λ₁ ‖x₁‖₁ + ⟪c̃, x₁⟫ + l₁ h(x₁)` (`mADMM.tex`, line 848). -/
noncomputable def x1SubproblemObj {d : ℕ}
    (cTilde : EuclideanSpace ℝ (Fin d)) (lam1 l₁ : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam1 * ∑ i : Fin d, |x₁ i| + ⟪cTilde, x₁⟫_ℝ + l₁ * Optimization.quarticKernel x₁

/-- Closed-form global minimizer `x₁^*` of `x1SubproblemObj cTilde lam1 l₁`. -/
noncomputable def x1SubproblemMinimizer {d : ℕ}
    (cTilde : EuclideanSpace ℝ (Fin d)) (lam1 l₁ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let c := softThreshNorm cTilde lam1
  if c = 0 then 0 else (cubicDepressedRoot c l₁ / c) • softThreshSign cTilde lam1

/-- Cardano identity: `t = cubicDepressedRoot c l₁` solves `l₁ t^3 + l₁ t = c` for all `c : ℝ`
and `l₁ > 0`, and preserves the sign of `c`. -/
theorem cubicDepressedRoot_spec (c : ℝ) {l₁ : ℝ} (hl₁ : 0 < l₁) :
    let t := cubicDepressedRoot c l₁
    l₁ * t ^ 3 + l₁ * t = c ∧ (0 ≤ c → 0 ≤ t) ∧ (0 < c → 0 < t) ∧ (c < 0 → t < 0) := by
  intro t
  set A := c / (2 * l₁)
  set D := Real.sqrt (1 / 27 + c ^ 2 / (4 * l₁ ^ 2))
  set s₁ := (A + D) ^ (1 / 3 : ℝ)
  set s₂ := (D - A) ^ (1 / 3 : ℝ)
  have hD_sq : D ^ 2 = 1 / 27 + A ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    dsimp only [A]
    ring
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hDA : |A| < D := by
    rw [← abs_of_pos hD_pos]
    exact sq_lt_sq.mp (by linarith)
  have h1_pos : 0 < A + D := by linarith [neg_abs_le A]
  have h2_pos : 0 < D - A := by linarith [le_abs_self A]
  have hs1_cubed : s₁ ^ 3 = A + D := by
    dsimp only [s₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1_pos.le]
    norm_num
  have hs2_cubed : s₂ ^ 3 = D - A := by
    dsimp only [s₂]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2_pos.le]
    norm_num
  have hs12 : s₁ * s₂ = 1 / 3 := by
    dsimp only [s₁, s₂]
    rw [← Real.mul_rpow h1_pos.le h2_pos.le]
    have hprod : (A + D) * (D - A) = (1 / 3 : ℝ) ^ 3 := by
      calc (A + D) * (D - A) = D ^ 2 - A ^ 2 := by ring
        _ = 1 / 27 := by linarith
        _ = (1 / 3 : ℝ) ^ 3 := by norm_num
    rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hcub : t ^ 3 + t = 2 * A := by
    have ht_eq : t = s₁ - s₂ := rfl
    rw [ht_eq]
    calc (s₁ - s₂) ^ 3 + (s₁ - s₂)
        = s₁ ^ 3 - s₂ ^ 3 - 3 * (s₁ * s₂) * (s₁ - s₂) + (s₁ - s₂) := by ring
      _ = (A + D) - (D - A) - 3 * (1 / 3) * (s₁ - s₂) + (s₁ - s₂) := by
          rw [hs1_cubed, hs2_cubed, hs12]
      _ = 2 * A := by ring
  refine ⟨?_, fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · calc l₁ * t ^ 3 + l₁ * t = l₁ * (t ^ 3 + t) := by ring
      _ = l₁ * (2 * (c / (2 * l₁))) := by rw [hcub]
      _ = c := by field_simp [hl₁.ne']
  · have hA : 0 ≤ A := div_nonneg hc (by positivity)
    have hle : D - A ≤ A + D := by linarith
    exact sub_nonneg.mpr (Real.rpow_le_rpow h2_pos.le hle (by norm_num))
  · have hA : 0 < A := div_pos hc (by positivity)
    have hlt : D - A < A + D := by linarith
    exact sub_pos.mpr (Real.rpow_lt_rpow h2_pos.le hlt (by norm_num))
  · have hA : A < 0 := div_neg_of_neg_of_pos hc (by positivity)
    have hlt : A + D < D - A := by linarith
    exact sub_neg.mpr (Real.rpow_lt_rpow h1_pos.le hlt (by norm_num))

/-- `‖T(c̃)‖₂ = c = softThreshNorm cTilde lam1` whenever `0 ≤ lam1`. -/
theorem norm_softThreshSign_eq {d : ℕ} (cTilde : EuclideanSpace ℝ (Fin d))
    {lam1 : ℝ} (hlam1 : 0 ≤ lam1) :
    ‖softThreshSign cTilde lam1‖ = softThreshNorm cTilde lam1 := by
  rw [softThreshNorm, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [softThreshSign, Real.norm_eq_abs, sq_abs]
  rcases lt_trichotomy (cTilde i) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg]; ring
  · have hmax : max (|cTilde i| - lam1) 0 = 0 := max_eq_right (by simp [hzero, hlam1])
    simp [hmax]
  · rw [Real.sign_of_pos hpos]; ring

/-- `softThreshNorm cTilde lam1 = 0` iff `∀ i, |c̃_i| ≤ λ₁` (`0 ≤ λ₁`). -/
theorem softThreshNorm_eq_zero_iff {d : ℕ} (cTilde : EuclideanSpace ℝ (Fin d))
    {lam1 : ℝ} (hlam1 : 0 ≤ lam1) :
    softThreshNorm cTilde lam1 = 0 ↔ ∀ i : Fin d, |cTilde i| ≤ lam1 := by
  have _ := hlam1
  rw [softThreshNorm, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, max_eq_right_iff, sub_nonpos]

/-- **Repaired Lemma 1 (`lemma:x1-solution`, Appendix A.4 `lemma:solution`)**:
for `0 ≤ λ₁` and `0 < l₁`, `x1SubproblemMinimizer cTilde lam1 l₁` is a global minimizer of
`x₁ ↦ λ₁ ‖x₁‖₁ + ⟪c̃, x₁⟫ + l₁ h(x₁)` for every `c̃ ∈ ℝ^d`, equaling
`((s₁ - s₂') / ‖T(c̃)‖₂) • T(c̃)` when `∃ i, λ₁ < |c̃_i|` and `0` when `∀ i, |c̃_i| ≤ λ₁`. -/
theorem lemma_x1_solution_repaired {d : ℕ} (cTilde : EuclideanSpace ℝ (Fin d))
    {lam1 l₁ : ℝ} (hlam1 : 0 ≤ lam1) (hl₁ : 0 < l₁) :
    (∀ x₁ : EuclideanSpace ℝ (Fin d),
      x1SubproblemObj cTilde lam1 l₁ (x1SubproblemMinimizer cTilde lam1 l₁) ≤
        x1SubproblemObj cTilde lam1 l₁ x₁) ∧
    ((∃ i : Fin d, lam1 < |cTilde i|) →
      x1SubproblemMinimizer cTilde lam1 l₁ =
        (cubicDepressedRoot (softThreshNorm cTilde lam1) l₁ / softThreshNorm cTilde lam1) •
          softThreshSign cTilde lam1) ∧
    ((∀ i : Fin d, |cTilde i| ≤ lam1) →
      x1SubproblemMinimizer cTilde lam1 l₁ = 0) := by
  set c := softThreshNorm cTilde lam1
  set tStar := cubicDepressedRoot c l₁
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  obtain ⟨hcub, htStar_nn, _, _⟩ := cubicDepressedRoot_spec c hl₁
  have htStar_ge0 := htStar_nn hc_nn
  have hlower : ∀ x₁ : EuclideanSpace ℝ (Fin d),
      -c * tStar + l₁ * ((1 / 4 : ℝ) * tStar ^ 4 + (1 / 2 : ℝ) * tStar ^ 2) ≤
        x1SubproblemObj cTilde lam1 l₁ x₁ := by
    intro x₁
    have hcoord : -c * ‖x₁‖ ≤ lam1 * ∑ i : Fin d, |x₁ i| + ⟪cTilde, x₁⟫_ℝ := by
      have h1 : -∑ i : Fin d, max (|cTilde i| - lam1) 0 * |x₁ i| ≤
          lam1 * ∑ i : Fin d, |x₁ i| + ⟪cTilde, x₁⟫_ℝ := by
        rw [PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
        have hcs_i : -(|cTilde i| * |x₁ i|) ≤ cTilde i * x₁ i := by
          simpa [abs_mul] using neg_abs_le (cTilde i * x₁ i)
        have hm_i : |cTilde i| - lam1 ≤ max (|cTilde i| - lam1) 0 := le_max_left _ _
        nlinarith [abs_nonneg (x₁ i)]
      have hcs : ∑ i : Fin d, max (|cTilde i| - lam1) 0 * |x₁ i| ≤ c * ‖x₁‖ := by
        have hsq : (∑ i : Fin d, max (|cTilde i| - lam1) 0 * |x₁ i|) ^ 2 ≤ (c * ‖x₁‖) ^ 2 := by
          dsimp only [c, softThreshNorm]
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            PiLp.norm_sq_eq_of_L2]
          simpa [Real.norm_eq_abs, sq_abs] using
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun i : Fin d ↦ max (|cTilde i| - lam1) 0) (fun i : Fin d ↦ |x₁ i|))
        nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
          mul_nonneg (le_max_right (|cTilde i| - lam1) 0) (abs_nonneg (x₁ i)),
          mul_nonneg hc_nn (norm_nonneg x₁)]
      linarith
    have hradial : -c * tStar + l₁ * ((1 / 4 : ℝ) * tStar ^ 4 + (1 / 2 : ℝ) * tStar ^ 2) ≤
        -c * ‖x₁‖ + l₁ * ((1 / 4 : ℝ) * ‖x₁‖ ^ 4 + (1 / 2 : ℝ) * ‖x₁‖ ^ 2) := by
      have hc_eq : c = l₁ * (tStar ^ 3 + tStar) := by linarith
      rw [hc_eq]
      have hid : -l₁ * (tStar ^ 3 + tStar) * ‖x₁‖ +
            l₁ * ((1 / 4 : ℝ) * ‖x₁‖ ^ 4 + (1 / 2 : ℝ) * ‖x₁‖ ^ 2) -
          (-l₁ * (tStar ^ 3 + tStar) * tStar +
            l₁ * ((1 / 4 : ℝ) * tStar ^ 4 + (1 / 2 : ℝ) * tStar ^ 2)) =
          (l₁ / 4) * (‖x₁‖ - tStar) ^ 2 *
            ((‖x₁‖ + tStar) ^ 2 + 2 * tStar ^ 2 + 2) := by ring
      have hpos_diff : 0 ≤ (l₁ / 4) * (‖x₁‖ - tStar) ^ 2 *
          ((‖x₁‖ + tStar) ^ 2 + 2 * tStar ^ 2 + 2) := by positivity
      linarith
    dsimp only [x1SubproblemObj]
    rw [Optimization.quarticKernel_def]
    linarith
  have hattain : x1SubproblemObj cTilde lam1 l₁ (x1SubproblemMinimizer cTilde lam1 l₁) =
      -c * tStar + l₁ * ((1 / 4 : ℝ) * tStar ^ 4 + (1 / 2 : ℝ) * tStar ^ 2) := by
    dsimp only [x1SubproblemMinimizer]
    split_ifs with h
    · have htStar0 : tStar = 0 := by simp [tStar, c, h, cubicDepressedRoot]
      simp [c, h, htStar0, x1SubproblemObj, Optimization.quarticKernel_def]
    · have hc0 : c ≠ 0 := h
      have hα_nn : 0 ≤ tStar / c := div_nonneg htStar_ge0 hc_nn
      set xStar := (tStar / c) • softThreshSign cTilde lam1
      have hnorm : ‖xStar‖ = tStar := by
        rw [norm_smul, Real.norm_of_nonneg hα_nn, norm_softThreshSign_eq cTilde hlam1,
          div_mul_cancel₀ tStar hc0]
      have hlin : lam1 * ∑ i : Fin d, |xStar i| + ⟪cTilde, xStar⟫_ℝ = -c * tStar := by
        rw [PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hsum_i : ∑ i : Fin d, (lam1 * |xStar i| + ⟪cTilde i, xStar i⟫_ℝ) =
            -(tStar / c) * ∑ i : Fin d, max (|cTilde i| - lam1) 0 ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hxi : xStar i =
              -((tStar / c) * max (|cTilde i| - lam1) 0 * Real.sign (cTilde i)) := by
            simp only [xStar, softThreshSign, PiLp.smul_apply, smul_eq_mul]
            ring
          have hmax_nn : 0 ≤ max (|cTilde i| - lam1) 0 := le_max_right _ _
          have habs_xi : |xStar i| = (tStar / c) * max (|cTilde i| - lam1) 0 := by
            rw [hxi, abs_neg, abs_mul, abs_mul, abs_of_nonneg hα_nn, abs_of_nonneg hmax_nn]
            rcases lt_trichotomy (cTilde i) 0 with hneg | hzero | hpos
            · rw [Real.sign_of_neg hneg]; norm_num
            · have hm0 : max (|cTilde i| - lam1) 0 = 0 := max_eq_right (by simp [hzero, hlam1])
              simp [hm0]
            · rw [Real.sign_of_pos hpos]; norm_num
          have hprod_xi : ⟪cTilde i, xStar i⟫_ℝ =
              -((tStar / c) * max (|cTilde i| - lam1) 0 * |cTilde i|) := by
            simp only [RCLike.inner_apply, conj_trivial]
            rw [mul_comm, hxi]
            have hcsign : cTilde i * Real.sign (cTilde i) = |cTilde i| := by
              rcases lt_trichotomy (cTilde i) 0 with hneg | hzero | hpos
              · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
              · simp [hzero]
              · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
            calc cTilde i * -((tStar / c) * max (|cTilde i| - lam1) 0 * Real.sign (cTilde i))
                = -((tStar / c) * max (|cTilde i| - lam1) 0 * (cTilde i * Real.sign (cTilde i))) :=
                  by ring
              _ = -((tStar / c) * max (|cTilde i| - lam1) 0 * |cTilde i|) := by rw [hcsign]
          have hmax_sq : max (|cTilde i| - lam1) 0 * (|cTilde i| - lam1) =
              max (|cTilde i| - lam1) 0 ^ 2 := by
            rcases le_total (|cTilde i| - lam1) 0 with hle | hge
            · simp [max_eq_right hle]
            · rw [max_eq_left hge]; ring
          rw [habs_xi, hprod_xi]
          calc lam1 * ((tStar / c) * max (|cTilde i| - lam1) 0) +
                -((tStar / c) * max (|cTilde i| - lam1) 0 * |cTilde i|)
              = -(tStar / c) * (max (|cTilde i| - lam1) 0 * (|cTilde i| - lam1)) := by ring
            _ = -(tStar / c) * max (|cTilde i| - lam1) 0 ^ 2 := by rw [hmax_sq]
        rw [hsum_i, ← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        change -(tStar / c) * c ^ 2 = -c * tStar
        field_simp [hc0]
      dsimp only [x1SubproblemObj]
      rw [Optimization.quarticKernel_def, hlin, hnorm]
  refine ⟨fun x₁ ↦ hattain.le.trans (hlower x₁), fun hex ↦ ?_, fun hall ↦ ?_⟩
  · have hc0 : softThreshNorm cTilde lam1 ≠ 0 := by
      rw [ne_eq, softThreshNorm_eq_zero_iff cTilde hlam1, not_forall]
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, not_le.mpr hi⟩
    dsimp only [x1SubproblemMinimizer]
    simp only [hc0, ↓reduceIte]
    rfl
  · have hc0 : softThreshNorm cTilde lam1 = 0 :=
      (softThreshNorm_eq_zero_iff cTilde hlam1).mpr hall
    dsimp only [x1SubproblemMinimizer]
    simp only [hc0, ↓reduceIte]

end Lemma1X1Update

/-! ### 4. Compiling Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Erratum 1a (Lemma 1 `c̃ = 0` branch, `mADMM.tex` lines 861–863)**:
on `EuclideanSpace ℝ (Fin 1)` with `λ₁ = 1`, `l₁ = 1`, `c̃ = 0`, the paper's formula
`x₁^{k+1} = (s₁ + s₂) e₀` with `c = -λ₁ = -1` gives a nonzero vector whose objective value is
strictly larger than the true global minimizer `0`. -/
theorem erratum_lemma_x1_solution_zero_c_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let xPaper : EuclideanSpace ℝ (Fin 1) := cubicDepressedRoot (-1) 1 • e₀
    xPaper ≠ 0 ∧ x1SubproblemObj (0 : EuclideanSpace ℝ (Fin 1)) 1 1 0 <
      x1SubproblemObj (0 : EuclideanSpace ℝ (Fin 1)) 1 1 xPaper := by
  intro e₀ xPaper
  set t := cubicDepressedRoot (-1) 1
  have ht_neg : t < 0 := (cubicDepressedRoot_spec (-1) zero_lt_one).2.2.2 (by norm_num)
  have ht_ne : t ≠ 0 := ht_neg.ne
  have hx0 : xPaper 0 = t := by simp [xPaper, e₀, t]
  refine ⟨fun h ↦ ht_ne (by simpa [hx0] using congrArg (fun z ↦ z 0) h), ?_⟩
  have hobj0 : x1SubproblemObj (0 : EuclideanSpace ℝ (Fin 1)) 1 1 0 = 0 := by
    simp [x1SubproblemObj, Optimization.quarticKernel_def]
  have hnorm : ‖xPaper‖ = |t| := by
    have hsq : ‖xPaper‖ ^ 2 = |t| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [hx0, sq_abs]
    nlinarith [norm_nonneg xPaper, abs_nonneg t]
  have hobjPaper : x1SubproblemObj (0 : EuclideanSpace ℝ (Fin 1)) 1 1 xPaper =
      |t| + ((1 / 4 : ℝ) * |t| ^ 4 + (1 / 2 : ℝ) * |t| ^ 2) := by
    simp [x1SubproblemObj, Optimization.quarticKernel_def, hx0, hnorm]
  rw [hobj0, hobjPaper]
  have habs_pos : 0 < |t| := abs_pos.mpr ht_ne
  positivity

/-- **Erratum 1b (Lemma 1 small nonzero `c̃`, `mADMM.tex` lines 855–860)**:
on `EuclideanSpace ℝ (Fin 1)` with `λ₁ = 1`, `l₁ = 1`, `c̃ = (1/2) • e₀ ≠ 0`, `T(c̃) = 0` so
`T(c̃) / ‖T(c̃)‖₂` has zero denominator, while `0` is the unique global minimizer. -/
theorem erratum_lemma_x1_solution_small_c_counterexample :
    let cTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    cTilde ≠ 0 ∧ softThreshSign cTilde 1 = 0 ∧ softThreshNorm cTilde 1 = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 1), x ≠ 0 →
        x1SubproblemObj cTilde 1 1 0 < x1SubproblemObj cTilde 1 1 x := by
  intro cTilde
  have hc_ne : cTilde ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    norm_num [cTilde] at h0
  have hT : softThreshSign cTilde 1 = 0 := by
    ext i
    fin_cases i
    simp [softThreshSign, cTilde]
    norm_num
  have hN : softThreshNorm cTilde 1 = 0 := by
    rw [softThreshNorm_eq_zero_iff cTilde zero_le_one]
    intro i; fin_cases i; norm_num [cTilde]
  refine ⟨hc_ne, hT, hN, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
  have hobj0 : x1SubproblemObj cTilde 1 1 0 = 0 := by
    simp [x1SubproblemObj, Optimization.quarticKernel_def]
  have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp
  have hobjx : x1SubproblemObj cTilde 1 1 x =
      |x 0| + (1 / 2 : ℝ) * x 0 + ((1 / 4 : ℝ) * ‖x‖ ^ 4 + (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    simp [x1SubproblemObj, Optimization.quarticKernel_def, PiLp.inner_apply, cTilde]
    ring
  rw [hobj0, hobjx]
  have hlin_nn : 0 ≤ |x 0| + (1 / 2 : ℝ) * x 0 := by
    nlinarith [neg_le_abs (x 0), abs_nonneg (x 0)]
  have hq_pos : 0 < (1 / 4 : ℝ) * ‖x‖ ^ 4 + (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, hnorm_sq]
    positivity
  linarith

/-- **Erratum 2 (Theorem 2 global KL convergence exponent, `mADMM.tex` line 759)**:
for `σ = 3/4 ∈ (1/2, 1)`, the printed exponent `-(1 - σ) / (σ - 1)` simplifies to `+1` (so
`k ^ (-(1 - σ) / (σ - 1)) = k`, which diverges to `+∞`), whereas the true Attouch–Bolte
exponent is `-(1 - σ) / (2 σ - 1) = -1/2`. -/
theorem erratum_thm_global_exponent_counterexample :
    let σ : ℝ := 3 / 4
    σ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      -(1 - σ) / (σ - 1) = 1 ∧
      (∀ k : ℕ, (k : ℝ) ^ (-(1 - σ) / (σ - 1)) = (k : ℝ)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(1 - σ) / (σ - 1))) atTop atTop ∧
      -(1 - σ) / (2 * σ - 1) = -(1 / 2 : ℝ) := by
  intro σ
  have hexp_bad : -(1 - σ) / (σ - 1) = 1 := by dsimp [σ]; norm_num
  have hexp_good : -(1 - σ) / (2 * σ - 1) = -(1 / 2 : ℝ) := by dsimp [σ]; norm_num
  have hcast : (fun k : ℕ ↦ (k : ℝ) ^ (-(1 - σ) / (σ - 1))) = fun k : ℕ ↦ (k : ℝ) :=
    funext fun k ↦ by rw [hexp_bad, Real.rpow_one]
  refine ⟨⟨by dsimp [σ]; norm_num, by dsimp [σ]; norm_num⟩, hexp_bad, fun k ↦ ?_, ?_, hexp_good⟩
  · rw [hexp_bad, Real.rpow_one]
  · rw [hcast]; exact tendsto_natCast_atTop_atTop

end ErrataCounterexamples

/-! ### 5. Joint Non-Vacuity Witness for `mADMM` -/

section NonVacuity

/-- Concrete 1-block quadratic problem on `ℝ`: `f(x) = (1/2) x^2`, `g_0(x) = 0`, `h(y) = (1/2) y^2`,
`φ(x) = x`, `B = -id`. -/
noncomputable def quadDemoProblem : Problem 1 (fun _ : Fin 1 ↦ ℝ) ℝ ℝ where
  f := fun x ↦ (1 / 2 : ℝ) * (x.ofLp 0) ^ 2
  g := fun _ _ ↦ (0 : EReal)
  h := fun y ↦ (1 / 2 : ℝ) * y ^ 2
  φ := fun x ↦ x.ofLp 0
  B := -ContinuousLinearMap.id ℝ ℝ

private noncomputable def quadDemoSurrogate (β : ℝ) (xi : ℝ)
    (z : PiLp 2 (fun _ : Fin 1 ↦ ℝ) × ℝ × ℝ) : ℝ :=
  quadDemoProblem.smoothLag β (blockUpdate z.1 0 xi) z.2.1 z.2.2 +
    (1 / 2 : ℝ) * (xi - z.1.ofLp 0) ^ 2

private noncomputable def quadDemoKernel (u v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u - v) ^ 2

private lemma quadDemo_divKernel : IsDivergenceKernel quadDemoKernel where
  nonneg u v := by dsimp only [quadDemoKernel]; positivity
  tendsto_zero u v h := by
    have hnorm_sq : Tendsto (fun k ↦ ‖u k - v k‖ ^ 2) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k ↦ 2 * quadDemoKernel (u k) (v k)) atTop (𝓝 (2 * 0)) :=
        h.const_mul 2
      simpa [quadDemoKernel, Real.norm_eq_abs, sq_abs] using h2
    rw [tendsto_zero_iff_norm_tendsto_zero] at *
    rw [Metric.tendsto_atTop] at hnorm_sq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hnorm_sq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk' := hN k hk
    simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs, sq_abs, abs_pow, abs_abs] at hk' ⊢
    rw [← sq_abs] at hk'
    nlinarith [abs_nonneg (u k - v k)]

private lemma hasFDerivAt_half_sq (a : ℝ) :
    HasFDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) (innerSL ℝ a) a := by
  have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) a a := by
    refine ((hasDerivAt_pow 2 a).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    norm_num
    ring
  convert hd.hasFDerivAt using 1
  exact ContinuousLinearMap.ext fun w ↦ by simp [innerSL_apply_apply]

private lemma quadDemo_standing :
    StandingAssumptions quadDemoProblem 1 1 0 where
  f_cont := by
    have hproj : Continuous
        (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ) →L[ℝ] ℝ) :=
      (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ) →L[ℝ] ℝ).continuous
    exact continuous_const.mul (hproj.pow 2)
  g_ne_bot _ _ := EReal.coe_ne_bot 0
  g_lsc _ := lowerSemicontinuous_const
  φ_contDiff :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ) →L[ℝ] ℝ).contDiff
  subdiff_F_prod x v hv := by
    have hv0 := hv 0
    have hobj_eq : quadDemoProblem.objectiveF =
        fun z : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ (((1 / 2 : ℝ) * (z.ofLp 0) ^ 2 : ℝ) : EReal) := by
      ext z
      simp [Problem.objectiveF_def, Problem.sepG_def, quadDemoProblem]
    have hblock_eq : (fun xi : ℝ ↦ quadDemoProblem.objectiveF (blockUpdate x 0 xi)) =
        fun xi : ℝ ↦ (((1 / 2 : ℝ) * xi ^ 2 : ℝ) : EReal) := by
      ext xi
      simp [hobj_eq, blockUpdate_def]
    have hcd_block : ContDiffAt ℝ 1 (fun xi : ℝ ↦ (1 / 2 : ℝ) * xi ^ 2) (x.ofLp 0) :=
      (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
    have hproj_cd : ContDiff ℝ 1
        (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ) →L[ℝ] ℝ) :=
      (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ) →L[ℝ] ℝ).contDiff
    have hcd_full : ContDiffAt ℝ 1
        (fun z : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ (1 / 2 : ℝ) * (z.ofLp 0) ^ 2) x :=
      (contDiff_const.mul (hproj_cd.pow 2)).contDiffAt
    rw [blockLimitingSubdiff_def, hblock_eq,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd_block,
      Set.mem_singleton_iff] at hv0
    rw [(hasFDerivAt_half_sq (x.ofLp 0)).fderiv] at hv0
    have hv_val : v.ofLp 0 = x.ofLp 0 := by
      simpa [innerSL_apply_apply] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hv0
    have hv_eq_x : v = x := by
      ext i; fin_cases i; exact hv_val
    rw [hv_eq_x, hobj_eq,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd_full,
      Set.mem_singleton_iff]
    have hd_full : HasFDerivAt
        (fun z : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ (1 / 2 : ℝ) * (z.ofLp 0) ^ 2)
        (innerSL ℝ x) x := by
      have hp :=
        (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ) →L[ℝ] ℝ).hasFDerivAt
          (x := x)
      convert (hasFDerivAt_half_sq (x.ofLp 0)).comp x hp using 1
      · rfl
      · exact ContinuousLinearMap.ext fun w ↦ by
          simp [innerSL_apply_apply, PiLp.inner_apply, mul_comm]
    exact hd_full.fderiv.symm
  L_h_pos := zero_lt_one
  h_diff := (differentiable_id.pow 2).const_mul (1 / 2 : ℝ)
  h_grad_lip y₁ y₂ := by
    have hg : ∀ y : ℝ, gradient quadDemoProblem.h y = y := fun y ↦
      (hasGradientAt_of_innerSL (hasFDerivAt_half_sq y)).gradient
    rw [hg y₁, hg y₂, one_mul]
  σ_B_pos := zero_lt_one
  B_adjoint_bound w := by
    have hadj : quadDemoProblem.B.adjoint w = -w := by
      have h := ContinuousLinearMap.adjoint_inner_right quadDemoProblem.B (1 : ℝ) w
      simpa [quadDemoProblem] using h
    rw [hadj, one_mul, norm_neg]
  lower_bound x y := by
    have hval : quadDemoProblem.objectiveF x + (quadDemoProblem.h y : EReal) =
        (((1 / 2 : ℝ) * (x.ofLp 0) ^ 2 + (1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal) := by
      dsimp only [Problem.objectiveF_def, Problem.sepG_def, quadDemoProblem]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        add_zero, ← EReal.coe_add]
    rw [hval, EReal.coe_le_coe_iff]
    positivity

/-- **Joint non-vacuity check**: `StandingAssumptions`, `ParamCondition`, `IsBlockSurrogate`,
`ConditionC3`, `ConditionC1`, and `MADMMTrajectory` all hold simultaneously on `quadDemoProblem`
with `β = 9`, `L_h = 1`, `σ_B = 1`, `μ_B = 1`, `δ̃ = 2`, `ν = 0` along a nontrivial geometric
trajectory converging to `(0, 0, 0)`. -/
theorem exists_nontrivial_madmm_instance :
    ∃ (β L_h σ_B μ_B δTilde ν : ℝ)
      (u : Fin 1 → ℝ → PiLp 2 (fun _ : Fin 1 ↦ ℝ) × ℝ × ℝ → ℝ)
      (η : Fin 1 → PiLp 2 (fun _ : Fin 1 ↦ ℝ) × ℝ × ℝ → ℝ → ℝ)
      (D : Fin 1 → ℝ → ℝ → ℝ)
      (underlineEta : Fin 1 → ℝ)
      (x : ℕ → PiLp 2 (fun _ : Fin 1 ↦ ℝ)) (y : ℕ → ℝ) (ω : ℕ → ℝ),
      StandingAssumptions quadDemoProblem L_h σ_B ν ∧
      ParamCondition quadDemoProblem β L_h σ_B μ_B δTilde u η D underlineEta x y ω ∧
      (∀ i : Fin 1, IsBlockSurrogate (i := i)
        (fun p : PiLp 2 (fun _ : Fin 1 ↦ ℝ) × ℝ × ℝ ↦ p.1)
        (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
        (fun p ↦ quadDemoProblem.smoothLag β p.1 p.2.1 p.2.2) (u i)) ∧
      (∀ i : Fin 1, Nonempty (ConditionC3 quadDemoProblem β i (u i))) ∧
      (∀ i : Fin 1, ConditionC1 quadDemoProblem β i (u i) (η i) (D i)) ∧
      Nonempty (MADMMTrajectory quadDemoProblem β L_h u x y ω) ∧
      x 0 ≠ 0 ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧ Tendsto ω atTop (𝓝 0) := by
  let poly : ℝ → ℝ := fun t ↦ 110 * t ^ 2 - 93 * t + 1
  have hpoly_cont : ContinuousOn poly (Set.Icc (1 / 10 : ℝ) 1) := by
    dsimp only [poly]; fun_prop
  have hmem0 : (0 : ℝ) ∈ Set.Icc (poly (1 / 10 : ℝ)) (poly 1) := by
    dsimp only [poly]; constructor <;> norm_num
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 10 : ℝ) ≤ 1) hpoly_cont hmem0
  have hr_pos : 0 < r := by linarith [show (0 : ℝ) < 1 / 10 by norm_num]
  have h10r_ne : 10 * r - 1 ≠ 0 := fun h ↦ by
    have hr_val : r = 1 / 10 := by linarith
    rw [hr_val] at hr_eq
    norm_num [poly] at hr_eq
  set αy := (9 * r) / (10 * r - 1)
  set αω := r * (10 * αy - 9)
  have hαy_mul : αy * (10 * r - 1) = 9 * r := div_mul_cancel₀ _ h10r_ne
  let x : ℕ → PiLp 2 (fun _ : Fin 1 ↦ ℝ) := fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r ^ k
  let y : ℕ → ℝ := fun k ↦ αy * r ^ k
  let ω : ℕ → ℝ := fun k ↦ αω * r ^ k
  let u : ∀ _ : Fin 1, ℝ → PiLp 2 (fun _ : Fin 1 ↦ ℝ) × ℝ × ℝ → ℝ := fun _ ↦ quadDemoSurrogate 9
  let η : Fin 1 → PiLp 2 (fun _ : Fin 1 ↦ ℝ) × ℝ × ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
  let D : ∀ _ : Fin 1, ℝ → ℝ → ℝ := fun _ ↦ quadDemoKernel
  let underlineEta : Fin 1 → ℝ := fun _ ↦ 1
  have hsurr : IsBlockSurrogate (i := 0)
      (fun p : PiLp 2 (fun _ : Fin 1 ↦ ℝ) × ℝ × ℝ ↦ p.1)
      (fun p xi' ↦ (blockUpdate p.1 0 xi', p.2.1, p.2.2))
      (fun p ↦ quadDemoProblem.smoothLag 9 p.1 p.2.1 p.2.2) (u 0) := by
    refine ⟨?_, fun z ↦ ?_, fun xi z ↦ ?_⟩
    · dsimp only [u, quadDemoSurrogate, Problem.smoothLag_def, quadDemoProblem, blockUpdate_def]
      have hx_cont : Continuous (fun p : ℝ × PiLp 2 (fun _ : Fin 1 ↦ ℝ) × ℝ × ℝ ↦ p.2.1.ofLp 0) :=
        ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 :
          PiLp 2 (fun _ : Fin 1 ↦ ℝ) →L[ℝ] ℝ).continuous).comp (continuous_fst.comp continuous_snd)
      fun_prop
    · simp [u, quadDemoSurrogate]
    · dsimp only [u, quadDemoSurrogate]
      nlinarith [sq_nonneg (xi - z.1.ofLp 0)]
  have hc3 : ConditionC3 quadDemoProblem 9 0 (u 0) := by
    refine ⟨fun xi z ↦ quadDemoKernel xi (z.1.ofLp 0), fun xi z ↦ ?_, fun z ↦ ?_,
      fun z ↦ ?_, fun z ↦ ?_⟩
    · simp [blockApproxError_def, u, quadDemoSurrogate, quadDemoKernel]
    · simp [quadDemoKernel]
    · dsimp only [quadDemoKernel]; fun_prop
    · have hd : HasFDerivAt (fun xi ↦ quadDemoKernel xi (z.1.ofLp 0))
          (innerSL ℝ (0 : ℝ)) (z.1.ofLp 0) := by
        set a := z.1.ofLp 0
        have hderiv : HasDerivAt (fun xi : ℝ ↦ (1 / 2 : ℝ) * xi ^ 2 - a * xi + (1 / 2 : ℝ) * a ^ 2)
            (0 : ℝ) a := by
          have h1 : HasDerivAt (fun xi : ℝ ↦ (1 / 2 : ℝ) * xi ^ 2) a a := by
            refine ((hasDerivAt_pow 2 a).const_mul (1 / 2 : ℝ)).congr_deriv ?_
            norm_num; ring
          have h2 : HasDerivAt (fun xi : ℝ ↦ a * xi) a a := by
            simpa using (hasDerivAt_id a).const_mul a
          simpa using (h1.sub h2).add_const ((1 / 2 : ℝ) * a ^ 2)
        convert hderiv.hasFDerivAt using 1
        · ext xi; dsimp only [quadDemoKernel]; ring
        · exact ContinuousLinearMap.ext fun w ↦ by simp
      exact (hasGradientAt_of_innerSL hd).gradient
  have hc1 : ConditionC1 quadDemoProblem 9 0 (u 0) (η 0) (D 0) := by
    refine ⟨quadDemo_divKernel, fun xi z ↦ ?_⟩
    simp [blockApproxError_def, u, η, D, quadDemoSurrogate, quadDemoKernel]
  have hparam : ParamCondition quadDemoProblem 9 1 1 1 2 u η D underlineEta x y ω := by
    refine ⟨zero_le_one, fun v ↦ ?_, one_lt_two, by norm_num, fun i ↦ ?_, fun k i ↦ ?_, fun i ↦ ?_⟩
    · simp [quadDemoProblem]
    · fin_cases i; exact zero_lt_one
    · fin_cases i; exact le_rfl
    · fin_cases i; exact Or.inl hc1
  have htraj : MADMMTrajectory quadDemoProblem 9 1 u x y ω := by
    refine ⟨by norm_num, fun i ↦ ?_, fun i ↦ ?_, fun k i xi ↦ ?_, fun k i _ ↦ ?_,
      fun k y' ↦ ?_, fun k ↦ ?_⟩
    · cases Subsingleton.elim i 0; exact hsurr
    · cases Subsingleton.elim i 0; exact hc3
    · cases Subsingleton.elim i 0
      have hx_lin : 11 * r ^ (k + 1) = r ^ k + 9 * (αy * r ^ k) - αω * r ^ k := by
        have hstep : 11 * r = 1 + 9 * αy - αω := by
          have hmul : (11 * r) * (10 * r - 1) = (1 + 9 * αy - αω) * (10 * r - 1) := by
            have hpoly : 110 * r ^ 2 - 93 * r + 1 = 0 := hr_eq
            calc (11 * r) * (10 * r - 1)
                = (110 * r ^ 2 - 93 * r + 1) + (10 * r - 1) + 9 * (9 * r) -
                    r * (10 * (9 * r) - 9 * (10 * r - 1)) := by ring
              _ = (10 * r - 1) + 9 * (αy * (10 * r - 1)) -
                    r * (10 * (αy * (10 * r - 1)) - 9 * (10 * r - 1)) := by
                  rw [hpoly, hαy_mul]; ring
              _ = (1 + 9 * αy - αω) * (10 * r - 1) := by
                  dsimp only [αω]; ring
          exact mul_right_cancel₀ h10r_ne hmul
        calc 11 * r ^ (k + 1) = (11 * r) * r ^ k := by ring
          _ = (1 + 9 * αy - αω) * r ^ k := by rw [hstep]
          _ = r ^ k + 9 * (αy * r ^ k) - αω * r ^ k := by ring
      have hquad_x :
          u 0 ((x (k + 1)).ofLp 0) (cyclicPoint (x k) (x (k + 1)) 0, y k, ω k) ≤
            u 0 xi (cyclicPoint (x k) (x (k + 1)) 0, y k, ω k) := by
        dsimp only [u, quadDemoSurrogate, Problem.smoothLag_def, quadDemoProblem,
          blockUpdate_def, cyclicPoint_def, x, y, ω]
        simp only [Function.update_self, neg_apply, ContinuousLinearMap.id_apply,
          Nat.not_lt_zero, ↓reduceIte, RCLike.inner_apply, conj_trivial,
          Real.norm_eq_abs, sq_abs]
        have hdiff_id : (1 / 2 : ℝ) * xi ^ 2 + (1 / 2 : ℝ) * (αy * r ^ k) ^ 2 +
            (xi + -(αy * r ^ k)) * (αω * r ^ k) + (9 / 2 : ℝ) * (xi + -(αy * r ^ k)) ^ 2 +
            (1 / 2 : ℝ) * (xi - r ^ k) ^ 2 -
            ((1 / 2 : ℝ) * (r ^ (k + 1)) ^ 2 + (1 / 2 : ℝ) * (αy * r ^ k) ^ 2 +
              (r ^ (k + 1) + -(αy * r ^ k)) * (αω * r ^ k) +
              (9 / 2 : ℝ) * (r ^ (k + 1) + -(αy * r ^ k)) ^ 2 +
              (1 / 2 : ℝ) * (r ^ (k + 1) - r ^ k) ^ 2) =
            (11 / 2 : ℝ) * (xi - r ^ (k + 1)) ^ 2 +
              (xi - r ^ (k + 1)) * (11 * r ^ (k + 1) - (r ^ k + 9 * (αy * r ^ k) - αω * r ^ k)) :=
          by ring
        have hsq_nn : 0 ≤ (11 / 2 : ℝ) * (xi - r ^ (k + 1)) ^ 2 := by positivity
        have hpos_diff : 0 ≤ (11 / 2 : ℝ) * (xi - r ^ (k + 1)) ^ 2 +
            (xi - r ^ (k + 1)) *
              (11 * r ^ (k + 1) - (r ^ k + 9 * (αy * r ^ k) - αω * r ^ k)) := by
          rw [sub_eq_zero.mpr hx_lin, mul_zero, add_zero]
          exact hsq_nn
        rw [← hdiff_id] at hpos_diff
        exact sub_nonneg.mp hpos_diff
      simpa [quadDemoProblem] using EReal.coe_le_coe_iff.mpr hquad_x
    · simp [quadDemoProblem]
    · have hy_lin : 10 * (αy * r ^ (k + 1)) = 9 * r ^ (k + 1) + αω * r ^ k := by
        have hstep : 10 * αy * r = 9 * r + αω := by dsimp only [αω]; ring
        calc 10 * (αy * r ^ (k + 1)) = (10 * αy * r) * r ^ k := by ring
          _ = (9 * r + αω) * r ^ k := by rw [hstep]
          _ = 9 * r ^ (k + 1) + αω * r ^ k := by ring
      have hg_y : gradient quadDemoProblem.h (y k) = y k :=
        (hasGradientAt_of_innerSL (hasFDerivAt_half_sq (y k))).gradient
      rw [ySurrogate_def, ySurrogate_def, Problem.coupledSmoothLag_def,
        Problem.coupledSmoothLag_def, hg_y]
      dsimp only [quadDemoProblem, x, y, ω]
      simp only [neg_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]
      have hdiff_y : (1 / 2 : ℝ) * (αy * r ^ k) ^ 2 +
          (y' - αy * r ^ k) * (αy * r ^ k) + (1 / 2 : ℝ) * (y' - αy * r ^ k) ^ 2 +
          ((1 / 2 : ℝ) * (r ^ (k + 1)) ^ 2 + (r ^ (k + 1) + -y') * (αω * r ^ k) +
            (9 / 2 : ℝ) * (r ^ (k + 1) + -y') ^ 2) -
          ((1 / 2 : ℝ) * (αy * r ^ k) ^ 2 +
            (αy * r ^ (k + 1) - αy * r ^ k) * (αy * r ^ k) +
            (1 / 2 : ℝ) * (αy * r ^ (k + 1) - αy * r ^ k) ^ 2 +
            ((1 / 2 : ℝ) * (r ^ (k + 1)) ^ 2 +
              (r ^ (k + 1) + -(αy * r ^ (k + 1))) * (αω * r ^ k) +
              (9 / 2 : ℝ) * (r ^ (k + 1) + -(αy * r ^ (k + 1))) ^ 2)) =
          5 * (y' - αy * r ^ (k + 1)) ^ 2 +
            (y' - αy * r ^ (k + 1)) * (10 * (αy * r ^ (k + 1)) - (9 * r ^ (k + 1) + αω * r ^ k)) :=
        by ring
      have hsq_nn : 0 ≤ 5 * (y' - αy * r ^ (k + 1)) ^ 2 := by positivity
      have hpos_diff : 0 ≤ 5 * (y' - αy * r ^ (k + 1)) ^ 2 +
          (y' - αy * r ^ (k + 1)) *
            (10 * (αy * r ^ (k + 1)) - (9 * r ^ (k + 1) + αω * r ^ k)) := by
        rw [sub_eq_zero.mpr hy_lin, mul_zero, add_zero]
        exact hsq_nn
      rw [← hdiff_y] at hpos_diff
      exact sub_nonneg.mp hpos_diff
    · dsimp only [quadDemoProblem, x, y, ω]
      simp only [neg_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      have hstep : αω * r = αω + 9 * (r - αy * r) := by
        have hmul : (αω * r) * (10 * r - 1) = (αω + 9 * (r - αy * r)) * (10 * r - 1) := by
          calc (αω * r) * (10 * r - 1)
              = r * r * (10 * (αy * (10 * r - 1)) - 9 * (10 * r - 1)) := by
                  dsimp only [αω]; ring
            _ = r * (10 * (αy * (10 * r - 1)) - 9 * (10 * r - 1)) +
                  9 * (r * (10 * r - 1) - (αy * (10 * r - 1)) * r) := by
                  rw [hαy_mul]; ring
            _ = (αω + 9 * (r - αy * r)) * (10 * r - 1) := by
                  dsimp only [αω]; ring
        exact mul_right_cancel₀ h10r_ne hmul
      calc αω * r ^ (k + 1) = (αω * r) * r ^ k := by ring
        _ = (αω + 9 * (r - αy * r)) * r ^ k := by rw [hstep]
        _ = αω * r ^ k + 9 * (r ^ (k + 1) + -(αy * r ^ (k + 1))) := by ring
  have hr_lt : r < 1 := by
    by_contra hge
    push Not at hge
    have hpoly_pos : 0 < poly r := by
      dsimp only [poly]
      nlinarith
    linarith
  have hr_pow : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
  have hx0_ne : x 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ z.ofLp 0) h
    simp [x] at h0
  have hx_tendsto : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun k : ℕ ↦ ‖x k‖) = fun k : ℕ ↦ r ^ k := by
      ext k
      have hsq : ‖x k‖ ^ 2 = (r ^ k) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [x, abs_of_pos hr_pos]
      nlinarith [norm_nonneg (x k), pow_nonneg hr_pos.le k]
    rw [hnorm_eq]
    exact hr_pow
  refine ⟨9, 1, 1, 1, 2, 0, u, η, D, underlineEta, x, y, ω, quadDemo_standing, hparam,
    fun i ↦ by fin_cases i; exact hsurr, fun i ↦ by fin_cases i; exact ⟨hc3⟩,
    fun i ↦ by fin_cases i; exact hc1, ⟨htraj⟩, hx0_ne, hx_tendsto, ?_, ?_⟩
  · simpa [y] using hr_pow.const_mul αy
  · simpa [ω] using hr_pow.const_mul αω

end NonVacuity

end Papers.arxiv_2201_07657

end
