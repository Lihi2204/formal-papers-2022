module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wu, "A Stochastic Calculus Approach
   to the Oracle Separation of BQP and PH", toc-v018a017, DOI:
   https://doi.org/10.4086/toc.2022.v018a017. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Existence
public import PaperLib.Probability.BrownianMotion.Multivariate
public import PaperLib.Probability.StochasticCalculus.DynkinFormula
public import Papers.toc_v018a017.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Martingale.ContinuousStopping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brownian motion preliminaries and Section 3 counterexamples (Sections 2–3)

This module formalizes the stochastic calculus preliminaries of Section 3 of Wu (Theory of
Computing 2022, `doi:10.4086/toc.2022.v018a017`), together with compiling counterexamples to three
literal typos in Section 3 and their sharp repairs:

* **Forrelation Brownian motion** (`forrelationBrownian_isFilteredBrownian`,
  `exists_continuous_forrelationBrownian`): constructing `(W_t, H_N W_t)` with covariance `Φ`.
* **Proposition 3.5** (`prop_3_5_repaired`, `counterexample_prop_3_5_literal`): sharp identity
  `E[‖B_τ‖²] = N · E[τ]` and counterexample at `N = 2, τ ≡ 1` refuting literal `E[‖B_τ‖²] = E[τ]`.
* **Theorem 3.6 (Dynkin's formula)** (`thm_3_6_dynkin_repaired`,
  `counterexample_thm_3_6_literal_missing_half`): localized Dynkin's formula with generator factor
  `1 / 2`, and counterexample at `N = 1, f(x) = ‖x‖², τ ≡ 1` refuting literal Eq. (5) without `1/2`.
* **Proposition 3.7** (`prop_3_7_one_sided`, `prop_3_7_two_sided_repaired`,
  `counterexample_prop_3_7_literal`): one-sided `exp(-a²t/2)` and two-sided `2 exp(-a²t/2)`
  supremum bounds, and counterexample at `a = 1/8, t = 8` refuting the two-sided bound without `2`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory PaperLib PaperLib.Probability
open scoped BigOperators NNReal ENNReal Matrix

namespace Papers.toc_v018a017

/-! ### Construction and unconditional existence of Forrelation Brownian motion -/

/-- Lifting a standard `2^n`-dimensional filtered Brownian motion `W` by `forrelationEmbedMatrix n`
produces a filtered Brownian motion `(W_t, H_N W_t)` with covariance `forrelationCovMatrix n`. -/
theorem forrelationBrownian_isFilteredBrownian {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {n : ℕ}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n))}
    (hW : IsFilteredBrownian ℱ W 1 P) :
    IsFilteredBrownian ℱ
      (fun t ω ↦ Matrix.toEuclideanLin (forrelationEmbedMatrix n) (W t ω))
      (forrelationCovMatrix n) P := by
  have h := hW.linearMap (forrelationEmbedMatrix n)
  rwa [Matrix.mul_one, forrelationEmbedMatrix_mul_transpose] at h

/-- **Unconditional existence of continuous Forrelation Brownian motion**: for every `n : ℕ`, there
exists a filtered probability space carrying a continuous standard `2^n`-dimensional Brownian motion
`W` and its lifted `2 · 2^n`-dimensional Forrelation Brownian motion `B = (W, H_N W)` with
covariance matrix `forrelationCovMatrix n` and `B 0 ω = 0` everywhere. -/
theorem exists_continuous_forrelationBrownian (n : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n)))
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n))),
      IsProbabilityMeasure P ∧
      IsFilteredBrownian ℱ W 1 P ∧
      IsFilteredBrownian ℱ B (forrelationCovMatrix n) P ∧
      (∀ t ω, B t ω = Matrix.toEuclideanLin (forrelationEmbedMatrix n) (W t ω)) ∧
      (∀ ω, W 0 ω = 0) ∧ (∀ ω, Continuous (W · ω)) ∧
      (∀ ω, B 0 ω = 0) ∧ (∀ ω, Continuous (B · ω)) := by
  obtain ⟨Ω, mΩ, ℱ, P, W, hP, hW, hW0, hWcont⟩ :=
    exists_continuous_isFilteredBrownian_standard (Fin (2 ^ n))
  let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (2 ^ n) ⊕ Fin (2 ^ n)) :=
    fun t ω ↦ Matrix.toEuclideanLin (forrelationEmbedMatrix n) (W t ω)
  refine ⟨Ω, mΩ, ℱ, P, W, B, hP, hW, forrelationBrownian_isFilteredBrownian hW,
    fun _ _ ↦ rfl, hW0, hWcont, ?_, ?_⟩
  · intro ω; simp [B, hW0 ω]
  · intro ω
    exact (Matrix.toEuclideanLin (forrelationEmbedMatrix n)).continuous_of_finiteDimensional.comp
      (hWcont ω)

/-! ### Proposition 3.5: Repaired identity and counterexample to literal `paper.md:137` -/

/-- **Proposition 3.5 (repaired)**: for standard `|ι|`-dimensional continuous filtered Brownian
motion `B` and any bounded stopping time `τ ≤ T`, `E[‖B_τ‖²] = |ι| · E[τ]`. -/
theorem prop_3_5_repaired {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hB : IsFilteredBrownian ℱ B 1 P)
    (hcont : ∀ ω, Continuous (B · ω)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) :
    ∫ ω, ‖stoppedValue B τ ω‖ ^ 2 ∂P = (Fintype.card ι : ℝ) * ∫ ω, ((τ ω).untopA : ℝ) ∂P :=
  hB.integral_norm_sq_stoppedValue_standard hcont hτ hb

/-- Counterexample to the literal wording of Proposition 3.5 (`paper.md:137`, `E[‖B_τ‖²] = E[τ]`):
for `2`-dimensional standard Brownian motion and constant stopping time `τ ≡ 1`,
`E[‖B_τ‖²] = 2 ≠ 1 = E[τ]`. -/
theorem counterexample_prop_3_5_literal :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (τ : Ω → WithTop ℝ≥0),
      IsProbabilityMeasure P ∧ IsFilteredBrownian ℱ B 1 P ∧
      (∀ ω, Continuous (B · ω)) ∧ IsStoppingTime ℱ τ ∧ (∀ ω, τ ω ≤ (1 : ℝ≥0)) ∧
      (∫ ω, ‖stoppedValue B τ ω‖ ^ 2 ∂P) = 2 ∧
      (∫ ω, ((τ ω).untopA : ℝ) ∂P) = 1 ∧
      (∫ ω, ‖stoppedValue B τ ω‖ ^ 2 ∂P) ≠ ∫ ω, ((τ ω).untopA : ℝ) ∂P := by
  obtain ⟨Ω, mΩ, ℱ, P, B, hP, hB, _hB0, hBcont⟩ :=
    exists_continuous_isFilteredBrownian_standard (Fin 2)
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)
  have hτ : IsStoppingTime ℱ τ := fun t ↦ by
    by_cases h : ((1 : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
    · have : {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact h
      rw [this]; exact @MeasurableSet.univ _ (ℱ t)
    · have : {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact h
      rw [this]; exact @MeasurableSet.empty _ (ℱ t)
  have hb : ∀ ω, τ ω ≤ (1 : ℝ≥0) := fun _ ↦ le_rfl
  have hEτ : ∫ ω, ((τ ω).untopA : ℝ) ∂P = 1 := by
    simp [τ]
  have hEnorm : ∫ ω, ‖stoppedValue B τ ω‖ ^ 2 ∂P = 2 := by
    rw [hB.integral_norm_sq_stoppedValue_standard hBcont hτ hb, hEτ]
    simp
  exact ⟨Ω, mΩ, ℱ, P, B, τ, hP, hB, hBcont, hτ, hb, hEnorm, hEτ, by linarith⟩

/-! ### Theorem 3.6 (Dynkin's formula): Repaired statement and counterexample to Eq. (5) -/

/-- **Theorem 3.6 (Dynkin's formula, repaired)**: for a `C²` function `f` and a bounded stopping
time `τ ≤ T` whose stopped trajectory stays in `Metric.closedBall 0 R`,
`E[f(B_τ)] = f(0) + E[∫_0^τ (brownianGenerator K f)(B_u) du]` (including the factor `1/2` in the
generator). -/
theorem thm_3_6_dynkin_repaired {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {K : Matrix ι ι ℝ}
    (hB : IsFilteredBrownian ℱ B K P) (hcont : ∀ ω, Continuous (B · ω))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T)
    {R : ℝ} (hbound : ∀ ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → ‖B s ω‖ ≤ R) :
    ∫ ω, f (stoppedValue B τ ω) ∂P =
      f 0 + ∫ ω, (∫ u in (0 : ℝ)..((τ ω).untopA : ℝ),
        brownianGenerator K f (B u.toNNReal ω)) ∂P :=
  hB.dynkin_formula_of_contDiff_of_stopped_bounded hcont hf hτ hb hbound

/-- Counterexample to the literal Equation (5) in Theorem 3.6 (`paper.md:149`), which omits the
factor `1 / 2`: for `1`-dimensional standard Brownian motion, `f(x) = ‖x‖²`, and `τ ≡ 1`,
`E[f(B_τ)] = 1` whereas the unhalved generator integral equals `2`. -/
theorem counterexample_thm_3_6_literal_missing_half :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (τ : Ω → WithTop ℝ≥0),
      let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
      IsProbabilityMeasure P ∧ IsFilteredBrownian ℱ B 1 P ∧
      (∀ ω, Continuous (B · ω)) ∧ ContDiff ℝ 2 f ∧
      IsStoppingTime ℱ τ ∧ (∀ ω, τ ω ≤ (1 : ℝ≥0)) ∧
      (∫ ω, f (stoppedValue B τ ω) ∂P) = 1 ∧
      f 0 + (∫ ω, (∫ u in (0 : ℝ)..((τ ω).untopA : ℝ),
        ∑ i : Fin 1, ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j *
          fderiv ℝ (fderiv ℝ f) (B u.toNNReal ω)
            (EuclideanSpace.basisFun (Fin 1) ℝ i) (EuclideanSpace.basisFun (Fin 1) ℝ j)) ∂P) = 2 ∧
      (∫ ω, f (stoppedValue B τ ω) ∂P) ≠
        f 0 + (∫ ω, (∫ u in (0 : ℝ)..((τ ω).untopA : ℝ),
          ∑ i : Fin 1, ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j *
            fderiv ℝ (fderiv ℝ f) (B u.toNNReal ω)
              (EuclideanSpace.basisFun (Fin 1) ℝ i)
              (EuclideanSpace.basisFun (Fin 1) ℝ j)) ∂P) := by
  obtain ⟨Ω, mΩ, ℱ, P, B, hP, hB, _hB0, hBcont⟩ :=
    exists_continuous_isFilteredBrownian_standard (Fin 1)
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hτ : IsStoppingTime ℱ τ := fun t ↦ by
    by_cases h : ((1 : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
    · have : {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact h
      rw [this]; exact @MeasurableSet.univ _ (ℱ t)
    · have : {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact h
      rw [this]; exact @MeasurableSet.empty _ (ℱ t)
  have hb : ∀ ω, τ ω ≤ (1 : ℝ≥0) := fun _ ↦ le_rfl
  have hf_eq : f = fun x ↦ (x.ofLp 0) ^ 2 := by
    funext x
    simp [f, EuclideanSpace.norm_sq_eq]
  have hf_cd : ContDiff ℝ 2 f := by
    rw [hf_eq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).pow 2
  have hD1 (x : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin 1) ℝ 0) = 2 * x.ofLp 0 := by
    have hdiff : DifferentiableAt ℝ f x := (hf_cd.differentiable (by norm_num)).differentiableAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.basisFun (Fin 1) ℝ 0)
        (EuclideanSpace.basisFun (Fin 1) ℝ 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.basisFun (Fin 1) ℝ 0)
        |>.const_add x
    have hdiff' : HasFDerivAt f (fderiv ℝ f x)
        (x + (0 : ℝ) • EuclideanSpace.basisFun (Fin 1) ℝ 0) := by
      rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
    have hcomp := hdiff'.comp_hasDerivAt 0 hline
    have hpoly : (f ∘ fun t : ℝ ↦ x + t • EuclideanSpace.basisFun (Fin 1) ℝ 0) =
        fun t ↦ (x.ofLp 0 + t) ^ 2 := by
      funext t; change f (x + t • EuclideanSpace.basisFun (Fin 1) ℝ 0) = _
      rw [hf_eq]; simp [EuclideanSpace.basisFun_apply]
    have hderiv : HasDerivAt (fun t : ℝ ↦ (x.ofLp 0 + t) ^ 2) (2 * x.ofLp 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x.ofLp 0 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (x.ofLp 0)
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x.ofLp 0) (x.ofLp 0 + 0) := by
        simpa [add_zero, pow_one] using hasDerivAt_pow 2 (x.ofLp 0)
      simpa [Function.comp_def, mul_one] using hsq.comp 0 h1
    rw [hpoly] at hcomp
    exact hcomp.unique hderiv
  have hD2 (x : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin 1) ℝ 0)
        (EuclideanSpace.basisFun (Fin 1) ℝ 0) = 2 := by
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (((contDiff_succ_iff_fderiv (n := 1)).1 hf_cd).2.2.differentiable
        (by norm_num)).differentiableAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.basisFun (Fin 1) ℝ 0)
        (EuclideanSpace.basisFun (Fin 1) ℝ 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.basisFun (Fin 1) ℝ 0)
        |>.const_add x
    let ev : (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    have hf1 : HasFDerivAt (fun y ↦ ev (fderiv ℝ f y))
        (ev.comp (fderiv ℝ (fderiv ℝ f) x))
        (x + (0 : ℝ) • EuclideanSpace.basisFun (Fin 1) ℝ 0) := by
      rw [zero_smul, add_zero]
      exact ev.hasFDerivAt.comp x hdiff2.hasFDerivAt
    have hcomp := hf1.comp_hasDerivAt 0 hline
    have hlin : ((fun y ↦ ev (fderiv ℝ f y)) ∘
          fun t : ℝ ↦ x + t • EuclideanSpace.basisFun (Fin 1) ℝ 0) =
        fun t ↦ 2 * x.ofLp 0 + 2 * t := by
      funext t
      change fderiv ℝ f (x + t • EuclideanSpace.basisFun (Fin 1) ℝ 0)
        (EuclideanSpace.basisFun (Fin 1) ℝ 0) = _
      rw [hD1]; simp [EuclideanSpace.basisFun_apply]; ring
    have hderiv : HasDerivAt (fun t : ℝ ↦ 2 * x.ofLp 0 + 2 * t) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * x.ofLp 0)
    rw [hlin] at hcomp
    exact hcomp.unique hderiv
  have hlhs : ∫ ω, f (stoppedValue B τ ω) ∂P = 1 := by
    have h1 := hB.integral_norm_sq_stoppedValue_standard hBcont hτ hb
    simpa [f, τ] using h1
  have hrhs : f 0 + (∫ ω, (∫ u in (0 : ℝ)..((τ ω).untopA : ℝ),
        ∑ i : Fin 1, ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j *
          fderiv ℝ (fderiv ℝ f) (B u.toNNReal ω)
            (EuclideanSpace.basisFun (Fin 1) ℝ i) (EuclideanSpace.basisFun (Fin 1) ℝ j)) ∂P) =
              2 := by
    simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, hD2]
    simp [f, τ]
  exact ⟨Ω, mΩ, ℱ, P, B, τ, hP, hB, hBcont, hf_cd, hτ, hb, hlhs, hrhs, by linarith⟩

/-! ### Proposition 3.7: Sharp one-sided / two-sided bounds and counterexample to `paper.md:155` -/

/-- **Proposition 3.7 (one-sided)**: for continuous standard 1D filtered Brownian motion `W` and
`a, t > 0`, `P(∃ s ≤ t, a · t ≤ W_s) ≤ exp(-a² t / 2)`. -/
theorem prop_3_7_one_sided {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | ∃ s ≤ t, a * t ≤ W s ω} ≤ Real.exp (-(a ^ 2 * t / 2)) :=
  measureReal_exists_le_ge_le_exp hW hcont ha.le ht

/-- **Proposition 3.7 (two-sided, repaired)**: for continuous standard 1D filtered Brownian motion
`W` and `a, t > 0`, `P(∃ s ≤ t, a · t ≤ |W_s|) ≤ 2 · exp(-a² t / 2)`. -/
theorem prop_3_7_two_sided_repaired {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {a : ℝ} (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | ∃ s ≤ t, a * t ≤ |W s ω|} ≤ 2 * Real.exp (-(a ^ 2 * t / 2)) :=
  measureReal_exists_le_abs_ge_le_two_mul_exp hW hcont ha.le ht

/-- Counterexample to the literal two-sided statement of Proposition 3.7 (`paper.md:155`, omitting
the factor `2`): at `a = 1 / 8` and `t = 8` (`a · t = 1`),
`exp(-a² t / 2) = exp(-1 / 16) < 16 / 17 < 24 / 25 < P(∃ s ≤ 8, 1 ≤ |W_s|)`. -/
theorem counterexample_prop_3_7_literal :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (W : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧
      TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, Continuous (W · ω)) ∧
      Real.exp (-((1 / 8 : ℝ) ^ 2 * ((8 : ℝ≥0) : ℝ) / 2)) <
        P.real {ω | ∃ s ≤ (8 : ℝ≥0), (1 / 8 : ℝ) * ((8 : ℝ≥0) : ℝ) ≤ |W s ω|} := by
  obtain ⟨Ω, mΩ, ℱ, P, B, hP, hB, hB0, hBcont⟩ :=
    exists_continuous_isFilteredBrownian_standard (Fin 1)
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ (B t ω).ofLp 0
  have hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P :=
    hB.coord_isFilteredPreBrownianReal (by simp)
  have hWcont : ∀ ω, Continuous (W · ω) := fun ω ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (hBcont ω)
  let τ : Ω → WithTop ℝ≥0 := cubeExitTime B 8 1
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_cubeExitTime hB.adapted hBcont 8 1
  have hb : ∀ ω, τ ω ≤ (8 : ℝ≥0) := cubeExitTime_le B 8 1
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.cos (W t ω) * Real.exp ((t : ℝ) / 2)
  have hM : Martingale M ℱ P := by simpa [M] using martingale_cos_mul_exp hW 1
  have hMcont : ∀ ω, Continuous (M · ω) := fun ω ↦
    (Real.continuous_cos.comp (hWcont ω)).mul
      (Real.continuous_exp.comp (NNReal.continuous_coe.div_const 2))
  have hMprog : IsStronglyProgressive ℱ M :=
    hM.stronglyAdapted.isStronglyProgressive_of_continuous hMcont
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ M t ω) :=
    Filter.Eventually.of_forall fun ω t ↦ (hMcont ω).continuousAt.continuousWithinAt
  have hstop := Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous
    hM hMprog hMrc hτ hb
  have hint_M : Integrable (stoppedValue M τ) P := by
    rw [integrable_congr hstop]
    exact integrable_condExp
  have hEM : ∫ ω, stoppedValue M τ ω ∂P = 1 := by
    have hMT0 : ∫ ω, M 8 ω ∂P = ∫ ω, M 0 ω ∂P := by
      have h := hM.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ 8) MeasurableSet.univ
      simpa only [setIntegral_univ, bot_eq_zero] using h.symm
    rw [integral_congr_ae hstop, integral_condExp hτ.measurableSpace_le, hMT0]
    have hM0 : ∀ ω, M 0 ω = 1 := fun ω ↦ by
      simp [M, W, hB0 ω]
    simp [hM0]
  -- Nonnegativity of `stoppedValue M τ` everywhere (since `|W_τ| ≤ 1 < π / 2`).
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hM_nn (ω : Ω) : 0 ≤ stoppedValue M τ ω := by
    have hTω_eq : ((τ ω).untopA : WithTop ℝ≥0) = τ ω := by
      cases hT : τ ω with
      | top => exact absurd (hT ▸ hb ω) (not_le.2 (WithTop.coe_lt_top 8))
      | coe r₀ => rfl
    have hWle : |W (τ ω).untopA ω| ≤ 1 :=
      abs_coord_le_of_le_cubeExitTime hBcont hB0 (by norm_num) hTω_eq.le 0
    have hcos_nn : 0 ≤ Real.cos (W (τ ω).untopA ω) := by
      have habs : - (Real.pi / 2) ≤ W (τ ω).untopA ω ∧ W (τ ω).untopA ω ≤ Real.pi / 2 := by
        have := abs_le.1 hWle
        constructor <;> linarith
      exact Real.cos_nonneg_of_mem_Icc habs
    exact mul_nonneg hcos_nn (Real.exp_pos _).le
  let E : Set Ω := {ω | ∃ s ≤ (8 : ℝ≥0), (1 / 8 : ℝ) * ((8 : ℝ≥0) : ℝ) ≤ |W s ω|}
  have h18 : (1 / 8 : ℝ) * ((8 : ℝ≥0) : ℝ) = 1 := by norm_num
  have hE_eq : E = {ω | cubeExitTime B 9 1 ω ≤ ((8 : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      cubeExitTime_le_iff_of_lt hBcont (by norm_num : (8 : ℝ≥0) < 9) 1 ω]
    simp only [W, h18, Fin.exists_fin_one]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact ℱ.le 8 _ (isStoppingTime_cubeExitTime hB.adapted hBcont 9 1 8)
  -- On `Eᶜ`, `τ ω = 8` and `|W 8 ω| ≤ 1`, so `M_τ ω ≥ cos 1 * exp 4`.
  have hM_ge_on_compl (ω : Ω) (hω : ω ∈ Eᶜ) :
      Real.cos 1 * Real.exp 4 ≤ stoppedValue M τ ω := by
    have hno : ¬ ∃ s : ℝ≥0, s ≤ (8 : ℝ≥0) ∧ ∃ i : Fin 1, (1 : ℝ) ≤ |(B s ω).ofLp i| := by
      rintro ⟨s, hst, i, hi⟩
      fin_cases i
      exact hω ⟨s, hst, by rwa [h18]⟩
    have hτ_eq : τ ω = ((8 : ℝ≥0) : WithTop ℝ≥0) :=
      cubeExitTime_eq_cap_of_not_exists hBcont hno
    have huntop : (τ ω).untopA = 8 := by rw [hτ_eq]; rfl
    have hWle : |W 8 ω| ≤ 1 := by
      have hle : ((8 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by rw [hτ_eq]
      exact abs_coord_le_of_le_cubeExitTime hBcont hB0 (by norm_num) hle 0
    have hcos_ge : Real.cos 1 ≤ Real.cos (W 8 ω) := by
      rw [← Real.cos_abs (W 8 ω)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩
        ⟨by norm_num, by linarith⟩ hWle
    change Real.cos 1 * Real.exp 4 ≤ Real.cos (W (τ ω).untopA ω) * Real.exp (((τ ω).untopA : ℝ) / 2)
    rw [huntop]
    have h4 : (((8 : ℝ≥0) : ℝ) / 2) = 4 := by norm_num
    rw [h4]
    exact mul_le_mul_of_nonneg_right hcos_ge (Real.exp_pos 4).le
  -- Bound `cos 1 * exp 4 * P.real Eᶜ ≤ 1`.
  have hcos_gt : (1 / 2 : ℝ) < Real.cos 1 := by
    have hpi3 : (1 : ℝ) < Real.pi / 3 := by linarith
    have hlt := Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩
      ⟨by positivity, by linarith⟩ hpi3
    simpa [Real.cos_pi_div_three] using hlt
  have hexp4_gt : (50 : ℝ) < Real.exp 4 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
    have he4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he4] at hpow
    linarith [show (50 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
  have hprod_gt : (25 : ℝ) < Real.cos 1 * Real.exp 4 := by nlinarith
  have hcompl_le : Real.cos 1 * Real.exp 4 * P.real Eᶜ ≤ 1 := by
    calc Real.cos 1 * Real.exp 4 * P.real Eᶜ
        = ∫ _ω in Eᶜ, Real.cos 1 * Real.exp 4 ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in Eᶜ, stoppedValue M τ ω ∂P := by
          refine setIntegral_mono_on (integrable_const _).integrableOn hint_M.integrableOn
            hE_meas.compl hM_ge_on_compl
      _ ≤ ∫ ω, stoppedValue M τ ω ∂P :=
          setIntegral_le_integral hint_M (Filter.Eventually.of_forall hM_nn)
      _ = 1 := hEM
  have hcompl_lt : P.real Eᶜ < 1 / 25 := by
    have hnn : 0 ≤ P.real Eᶜ := measureReal_nonneg
    nlinarith
  have hE_gt : (24 / 25 : ℝ) < P.real E := by
    have hadd : P.real E + P.real Eᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hE_meas.compl, Set.union_compl_self,
        Measure.real, measure_univ, ENNReal.toReal_one]
    linarith
  have hexp_lt : Real.exp (-((1 / 8 : ℝ) ^ 2 * ((8 : ℝ≥0) : ℝ) / 2)) < 24 / 25 := by
    have hval : -((1 / 8 : ℝ) ^ 2 * ((8 : ℝ≥0) : ℝ) / 2) = -(1 / 16 : ℝ) := by norm_num
    rw [hval, Real.exp_neg]
    have hlb : (17 / 16 : ℝ) < Real.exp (1 / 16) := by
      have h := Real.add_one_lt_exp (by norm_num : (1 / 16 : ℝ) ≠ 0)
      linarith
    have hinv : (Real.exp (1 / 16))⁻¹ < (17 / 16 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hlb
    have hcmp : (17 / 16 : ℝ)⁻¹ < 24 / 25 := by norm_num
    exact hinv.trans hcmp
  exact ⟨Ω, mΩ, ℱ, P, W, hP, hW, hWcont, hexp_lt.trans hE_gt⟩

end Papers.toc_v018a017
