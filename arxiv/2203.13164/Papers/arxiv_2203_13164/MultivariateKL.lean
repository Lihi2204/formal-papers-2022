module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "On the
   Kullback-Leibler divergence between pairwise isotropic Gaussian-Markov random fields",
   arXiv:2203.13164 (v1), https://arxiv.org/abs/2203.13164. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13164.Defs
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Moments.Covariance

/-!
# Kullback–Leibler Divergence Between Multivariate Pairwise Isotropic GMRFs

This module formalizes Section 3.1 of Levada (`arXiv:2203.13164v1`), deriving the closed-form
Kullback–Leibler divergence `D_KL(p, q)` and symmetrized Kullback–Leibler divergence between
multivariate pairwise isotropic Gaussian-Markov random fields (GMRFs) via trace–covariance
expansions, together with the zero-interaction (`β₁ = β₂ = 0`) multivariate Gaussian specialization
and the scalar (`d = 1`) reduction.

## Main declarations

* `Papers.«arxiv-2203.13164».crossCovMatrix`,
  `Papers.«arxiv-2203.13164».crossCovMatrix_self_eq_covMatrix`: site-to-site cross-covariance
  matrix `Σ⁽ᵘᵛ⁾` of a Euclidean-valued random field and its identification with
  `TauCeti.covMatrix` on the diagonal `u = v`.
* `Papers.«arxiv-2203.13164».multivariateLocalLogRatio_eq`: pointwise expansion of the local
  conditional log-likelihood ratio `log (p(xᵢ | η, θ₁) / q(xᵢ | η, θ₂))`.
* `Papers.«arxiv-2203.13164».integral_inner_toEuclideanLin_sub_eq_trace_add`: bilinear shifted
  quadratic-form expectation identity
  `E[⟪X_u - c, B (X_w - c)⟫] = Tr(B Σ⁽ᵘʷ⁾) + ⟪μ₁ - c, B (μ₁ - c)⟫`.
* `Papers.«arxiv-2203.13164».multivariate_A1_eq`,
  `Papers.«arxiv-2203.13164».multivariate_A2_eq`,
  `Papers.«arxiv-2203.13164».multivariate_A3_eq`,
  `Papers.«arxiv-2203.13164».multivariate_A_eq`: trace expansions for the first quadratic
  expectation `A`.
* `Papers.«arxiv-2203.13164».multivariate_B1_eq`,
  `Papers.«arxiv-2203.13164».multivariate_B2_eq`,
  `Papers.«arxiv-2203.13164».multivariate_B3_eq`,
  `Papers.«arxiv-2203.13164».multivariate_B_eq`: trace and Mahalanobis expansions for the second
  quadratic expectation `B`.
* `Papers.«arxiv-2203.13164».integral_multivariateLocalLogRatio_eq_multivariateGMRFKLDiv`,
  `Papers.«arxiv-2203.13164».symLocalLogRatio_expectation_eq_multivariateGMRFSymKLDiv`: closed-form
  Kullback–Leibler and symmetrized Kullback–Leibler divergences between multivariate pairwise
  isotropic GMRFs.
* `Papers.«arxiv-2203.13164».multivariateGMRFKLDiv_zero_beta_eq_toReal_klDiv_multivariateGaussian`:
  exact specialization at `β₁ = β₂ = 0` to `InformationTheory.klDiv` between multivariate
  Gaussian laws.
* `Papers.«arxiv-2203.13164».multivariateGMRFKLDiv_fin_one_eq_univariateGMRFKLDiv`,
  `Papers.«arxiv-2203.13164».multivariateGMRFSymKLDiv_fin_one_eq_univariateGMRFSymKLDiv`:
  exact reduction in dimension `d = 1` (`ι = Fin 1`) to the univariate GMRF KL divergences.

## Source correspondence

* Section 3.1, Equation `\label{eq:DKL}` in `ecrc-template.tex`
  (`arXiv:2203.13164v1`): `multivariateLocalLogRatio_eq`.
* Section 3.1, trace–covariance identities for `A₁`, `A₂`, `A₃`, and `A`:
  `integral_inner_toEuclideanLin_sub_eq_trace_add`, `multivariate_A1_eq`, `multivariate_A2_eq`,
  `multivariate_A3_eq`, `multivariate_A_eq`.
* Section 3.1, trace–Mahalanobis identities for `B₁`, `B₂`, `B₃`, and `B`:
  `multivariate_B1_eq`, `multivariate_B2_eq`, `multivariate_B3_eq`, `multivariate_B_eq`.
* Section 3.1, closed-form `D_KL(p, q)` and `D_KL(q, p)` expressions and `β = 0` / `d = 1`
  specializations: `integral_multivariateLocalLogRatio_eq_multivariateGMRFKLDiv`,
  `symLocalLogRatio_expectation_eq_multivariateGMRFSymKLDiv`,
  `multivariateGMRFKLDiv_zero_beta_eq_toReal_klDiv_multivariateGaussian`,
  `multivariateGMRFKLDiv_fin_one_eq_univariateGMRFKLDiv`,
  `multivariateGMRFSymKLDiv_fin_one_eq_univariateGMRFSymKLDiv`.
-/

public section

namespace Papers.arxiv_2203_13164

open MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace RealInnerProductSpace

/-! ### Site-to-Site Cross-Covariance Matrix -/

section CrossCovariance

/-- Cross-covariance matrix `Σ⁽ᵘᵛ⁾` between two `EuclideanSpace ℝ ι`-valued random vectors
`X · u` and `X · v` under a measure `P`, with `(a, b)` entry `cov[X · u a, X · v b; P]`. -/
@[expose] noncomputable def crossCovMatrix {Ω V ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → V → EuclideanSpace ℝ ι) (u v : V) :
    Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ covariance (fun ω ↦ X ω u a) (fun ω ↦ X ω v b) P

theorem crossCovMatrix_def {Ω V ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → V → EuclideanSpace ℝ ι) (u v : V) :
    crossCovMatrix P X u v =
      Matrix.of fun a b ↦ covariance (fun ω ↦ X ω u a) (fun ω ↦ X ω v b) P :=
  rfl

@[simp]
theorem crossCovMatrix_apply {Ω V ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → V → EuclideanSpace ℝ ι) (u v : V) (a b : ι) :
    crossCovMatrix P X u v a b = covariance (fun ω ↦ X ω u a) (fun ω ↦ X ω v b) P :=
  rfl

/-- On the diagonal `u = v`, the cross-covariance matrix `crossCovMatrix P X u u` agrees with
`TauCeti.covMatrix` of the pushforward law `P.map (fun ω ↦ X ω u)`. -/
theorem crossCovMatrix_self_eq_covMatrix {Ω V ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → V → EuclideanSpace ℝ ι) (u : V)
    (hX : AEMeasurable (fun ω ↦ X ω u) P) :
    crossCovMatrix P X u u = TauCeti.covMatrix (P.map (fun ω ↦ X ω u)) := by
  ext a b
  rw [crossCovMatrix_apply, TauCeti.covMatrix_apply,
    covariance_map_fun (by fun_prop) (by fun_prop) hX]

end CrossCovariance

/-! ### Pointwise Log-Likelihood Ratio Expansion (Equation `\label{eq:DKL}`) -/

section PointwiseLogRatio

/-- Pointwise expansion of the multivariate GMRF local conditional log-likelihood ratio
`log (p(xᵢ | η, θ₁) / q(xᵢ | η, θ₂))` when `0 < det Σ₁` and `0 < det Σ₂`. -/
theorem multivariateLocalLogRatio_eq {V ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (μ₁ : EuclideanSpace ℝ ι) {S₁ : Matrix ι ι ℝ} (hS₁ : 0 < S₁.det) (β₁ : ℝ)
    (μ₂ : EuclideanSpace ℝ ι) {S₂ : Matrix ι ι ℝ} (hS₂ : 0 < S₂.det) (β₂ : ℝ)
    (i : V) (x : V → EuclideanSpace ℝ ι) :
    multivariateLocalLogRatio η μ₁ S₁ β₁ μ₂ S₂ β₂ i x =
      (1 / 2) * Real.log (S₂.det / S₁.det) -
        (1 / 2) *
          inner ℝ (x i - μ₁ - β₁ • ∑ j ∈ η, (x j - μ₁))
            (S₁⁻¹.toEuclideanLin (x i - μ₁ - β₁ • ∑ j ∈ η, (x j - μ₁))) +
        (1 / 2) *
          inner ℝ (x i - μ₂ - β₂ • ∑ j ∈ η, (x j - μ₂))
            (S₂⁻¹.toEuclideanLin (x i - μ₂ - β₂ • ∑ j ∈ η, (x j - μ₂))) := by
  set m₁ := multivariateLocalMean η μ₁ β₁ x
  set m₂ := multivariateLocalMean η μ₂ β₂ x
  have hp₁ : 0 < TauCeti.Probability.multivariateGaussianPDFReal m₁ S₁ (x i) :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hS₁ m₁ (x i)
  have hp₂ : 0 < TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂ (x i) :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hS₂ m₂ (x i)
  have hsub₁ : x i - m₁ = x i - μ₁ - β₁ • ∑ j ∈ η, (x j - μ₁) := by
    simp only [m₁, multivariateLocalMean_def, sub_add_eq_sub_sub]
  have hsub₂ : x i - m₂ = x i - μ₂ - β₂ • ∑ j ∈ η, (x j - μ₂) := by
    simp only [m₂, multivariateLocalMean_def, sub_add_eq_sub_sub]
  rw [multivariateLocalLogRatio_def, multivariateLocalConditionalPDF_def,
    multivariateLocalConditionalPDF_def]
  change Real.log (TauCeti.Probability.multivariateGaussianPDFReal m₁ S₁ (x i) /
    TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂ (x i)) = _
  rw [Real.log_div hp₁.ne' hp₂.ne',
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hS₁ _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hS₂ _).ne',
    Real.log_exp, Real.log_exp, Real.log_rpow hS₁, Real.log_rpow hS₂,
    Real.log_div hS₂.ne' hS₁.ne', hsub₁, hsub₂]
  ring

end PointwiseLogRatio

/-! ### Bilinear Quadratic-Form Expectation and Trace–Covariance Identities -/

section BilinearExpectations

private lemma coord_memLp_two {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ ι} (hY : MemLp Y 2 P) (a : ι) :
    MemLp (fun ω ↦ Y ω a) 2 P := by
  simpa only [EuclideanSpace.coe_proj, Function.comp_apply] using
    hY.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj a)

private lemma coord_integral_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → EuclideanSpace ℝ ι} (hY : MemLp Y 2 P)
    {μ : EuclideanSpace ℝ ι} (hmean : ∫ ω, Y ω ∂P = μ) (a : ι) :
    ∫ ω, Y ω a ∂P = μ a := by
  rw [← hmean]
  exact (eval_integral_piLp (q := 2)
    (fun b ↦ (coord_memLp_two hY b).integrable one_le_two) a).symm

private lemma memLp_finset_sum_fn {Ω V ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] (η : Finset V) {f : V → Ω → EuclideanSpace ℝ ι}
    (hf : ∀ j ∈ η, MemLp (f j) 2 P) :
    MemLp (fun ω ↦ ∑ j ∈ η, f j ω) 2 P := by
  classical
  induction η using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (memLp_const (0 : EuclideanSpace ℝ ι))
  | @insert j s hj ih =>
    have h1 : MemLp (f j) 2 P := hf j (Finset.mem_insert_self j s)
    have h2 : MemLp (fun ω ↦ ∑ k ∈ s, f k ω) 2 P :=
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hj]
    exact h1.add h2

private lemma integrable_inner_toEuclideanLin_bilinear {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {Y Z : Ω → EuclideanSpace ℝ ι} (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (B : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ inner ℝ (Y ω) (B.toEuclideanLin (Z ω))) P := by
  have hint (a b : ι) : Integrable (fun ω ↦ B a b * (Y ω a * Z ω b)) P :=
    ((coord_memLp_two hY a).integrable_mul (coord_memLp_two hZ b)).const_mul _
  have hpt : (fun ω ↦ inner ℝ (Y ω) (B.toEuclideanLin (Z ω))) =
      fun ω ↦ ∑ a, ∑ b, B a b * (Y ω a * Z ω b) := by
    ext ω
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hpt]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b

private lemma integral_inner_toEuclideanLin_centered_eq_trace {Ω V ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {u w : V}
    (hu : MemLp (fun ω ↦ X ω u) 2 P) (hw : MemLp (fun ω ↦ X ω w) 2 P)
    {μ₁ : EuclideanSpace ℝ ι}
    (hmean_u : ∫ ω, X ω u ∂P = μ₁) (hmean_w : ∫ ω, X ω w ∂P = μ₁)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    ∫ ω, inner ℝ (X ω u - μ₁) (B.toEuclideanLin (X ω w - μ₁)) ∂P =
      (B * crossCovMatrix P X u w).trace := by
  have hcu (a : ι) : MemLp (fun ω ↦ X ω u a - μ₁ a) 2 P :=
    (coord_memLp_two hu a).sub (memLp_const _)
  have hcw (b : ι) : MemLp (fun ω ↦ X ω w b - μ₁ b) 2 P :=
    (coord_memLp_two hw b).sub (memLp_const _)
  have hmu (a : ι) : μ₁ a = ∫ ω, X ω u a ∂P := (coord_integral_eq hu hmean_u a).symm
  have hmw (b : ι) : μ₁ b = ∫ ω, X ω w b ∂P := (coord_integral_eq hw hmean_w b).symm
  have hint (a b : ι) :
      Integrable (fun ω ↦ B a b * ((X ω u b - μ₁ b) * (X ω w a - μ₁ a))) P :=
    ((hcu b).integrable_mul (hcw a)).const_mul _
  have hpt (ω : Ω) : inner ℝ (X ω u - μ₁) (B.toEuclideanLin (X ω w - μ₁)) =
      ∑ a, ∑ b, B a b * ((X ω u b - μ₁ b) * (X ω w a - μ₁ a)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, PiLp.sub_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hBab : B b a = B a b := hB.apply a b
    rw [hBab]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hint a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, crossCovMatrix_apply, covariance, hmu, hmw]

/-- **Bilinear shifted quadratic-form expectation identity**: for a probability measure `P`,
square-integrable site random vectors `X · u` (`u ∈ insert i η`) with common mean `μ₁`, a
symmetric matrix `B`, and any shift vector `c`,
`E[⟪X_u - c, B (X_w - c)⟫] = Tr(B Σ⁽ᵘʷ⁾) + ⟪μ₁ - c, B (μ₁ - c)⟫`. -/
theorem integral_inner_toEuclideanLin_sub_eq_trace_add {Ω V ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {η : Finset V} {i : V}
    (hmem : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    {μ₁ : EuclideanSpace ℝ ι} (hmean : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (c : EuclideanSpace ℝ ι)
    {u w : V} (hu : u ∈ insert i η) (hw : w ∈ insert i η) :
    ∫ ω, inner ℝ (X ω u - c) (B.toEuclideanLin (X ω w - c)) ∂P =
      (B * crossCovMatrix P X u w).trace + inner ℝ (μ₁ - c) (B.toEuclideanLin (μ₁ - c)) := by
  have hu_mem : MemLp (fun ω ↦ X ω u - μ₁) 2 P := (hmem u hu).sub (memLp_const μ₁)
  have hw_mem : MemLp (fun ω ↦ X ω w - μ₁) 2 P := (hmem w hw).sub (memLp_const μ₁)
  have hsym : B.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hB)
  have hquad : Integrable (fun ω ↦ inner ℝ (X ω u - μ₁) (B.toEuclideanLin (X ω w - μ₁))) P :=
    integrable_inner_toEuclideanLin_bilinear hu_mem hw_mem B
  have hlin₁ : Integrable (fun ω ↦ inner ℝ (X ω u - μ₁) (B.toEuclideanLin (μ₁ - c))) P :=
    (hu_mem.integrable one_le_two).inner_const (B.toEuclideanLin (μ₁ - c))
  have hlin₂ : Integrable (fun ω ↦ inner ℝ (X ω w - μ₁) (B.toEuclideanLin (μ₁ - c))) P :=
    (hw_mem.integrable one_le_two).inner_const (B.toEuclideanLin (μ₁ - c))
  have hzero₁ : ∫ ω, inner ℝ (X ω u - μ₁) (B.toEuclideanLin (μ₁ - c)) ∂P = 0 := by
    have h0 : ∫ ω, X ω u - μ₁ ∂P = 0 := by
      rw [integral_sub ((hmem u hu).integrable one_le_two) (integrable_const μ₁),
        hmean u hu, integral_const, probReal_univ, one_smul, sub_self]
    have hcomm : (fun ω ↦ inner ℝ (X ω u - μ₁) (B.toEuclideanLin (μ₁ - c))) =
        fun ω ↦ inner ℝ (B.toEuclideanLin (μ₁ - c)) (X ω u - μ₁) :=
      funext fun ω ↦ real_inner_comm _ _
    rw [hcomm, integral_inner (hu_mem.integrable one_le_two), h0, inner_zero_right]
  have hzero₂ : ∫ ω, inner ℝ (X ω w - μ₁) (B.toEuclideanLin (μ₁ - c)) ∂P = 0 := by
    have h0 : ∫ ω, X ω w - μ₁ ∂P = 0 := by
      rw [integral_sub ((hmem w hw).integrable one_le_two) (integrable_const μ₁),
        hmean w hw, integral_const, probReal_univ, one_smul, sub_self]
    have hcomm : (fun ω ↦ inner ℝ (X ω w - μ₁) (B.toEuclideanLin (μ₁ - c))) =
        fun ω ↦ inner ℝ (B.toEuclideanLin (μ₁ - c)) (X ω w - μ₁) :=
      funext fun ω ↦ real_inner_comm _ _
    rw [hcomm, integral_inner (hw_mem.integrable one_le_two), h0, inner_zero_right]
  have hpt : ∀ ω, inner ℝ (X ω u - c) (B.toEuclideanLin (X ω w - c)) =
      ((inner ℝ (X ω u - μ₁) (B.toEuclideanLin (X ω w - μ₁)) +
        inner ℝ (X ω u - μ₁) (B.toEuclideanLin (μ₁ - c))) +
        inner ℝ (X ω w - μ₁) (B.toEuclideanLin (μ₁ - c))) +
        inner ℝ (μ₁ - c) (B.toEuclideanLin (μ₁ - c)) := fun ω ↦ by
    have hxu : X ω u - c = (X ω u - μ₁) + (μ₁ - c) := by abel
    have hxw : X ω w - c = (X ω w - μ₁) + (μ₁ - c) := by abel
    have hcross : inner ℝ (μ₁ - c) (B.toEuclideanLin (X ω w - μ₁)) =
        inner ℝ (X ω w - μ₁) (B.toEuclideanLin (μ₁ - c)) :=
      (real_inner_comm _ _).trans (hsym (X ω w - μ₁) (μ₁ - c))
    rw [hxu, hxw, map_add, inner_add_left, inner_add_right, inner_add_right, hcross]
    ring
  rw [integral_congr_ae (.of_forall hpt),
    integral_add
      (f := fun ω ↦ (inner ℝ (X ω u - μ₁) (B.toEuclideanLin (X ω w - μ₁)) +
        inner ℝ (X ω u - μ₁) (B.toEuclideanLin (μ₁ - c))) +
        inner ℝ (X ω w - μ₁) (B.toEuclideanLin (μ₁ - c)))
      ((hquad.add hlin₁).add hlin₂) (integrable_const _),
    integral_add
      (f := fun ω ↦ inner ℝ (X ω u - μ₁) (B.toEuclideanLin (X ω w - μ₁)) +
        inner ℝ (X ω u - μ₁) (B.toEuclideanLin (μ₁ - c)))
      (hquad.add hlin₁) hlin₂,
    integral_add (f := fun ω ↦ inner ℝ (X ω u - μ₁) (B.toEuclideanLin (X ω w - μ₁)))
      hquad hlin₁,
    hzero₁, hzero₂, add_zero, add_zero,
    integral_inner_toEuclideanLin_centered_eq_trace (hmem u hu) (hmem w hw)
      (hmean u hu) (hmean w hw) hB,
    integral_const, probReal_univ, one_smul]

private lemma inner_toEuclideanLin_linear_comb {V ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Finset V) (y₀ : EuclideanSpace ℝ ι) (y : V → EuclideanSpace ℝ ι) (β : ℝ)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    inner ℝ (y₀ - β • ∑ j ∈ η, y j) (B.toEuclideanLin (y₀ - β • ∑ j ∈ η, y j)) =
      inner ℝ y₀ (B.toEuclideanLin y₀) -
        2 * β * ∑ j ∈ η, inner ℝ y₀ (B.toEuclideanLin (y j)) +
        β ^ 2 * ∑ j ∈ η, ∑ k ∈ η, inner ℝ (y j) (B.toEuclideanLin (y k)) := by
  set s := ∑ j ∈ η, y j
  have hsym : B.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hB)
  have hcross : inner ℝ s (B.toEuclideanLin y₀) = inner ℝ y₀ (B.toEuclideanLin s) :=
    (hsym s y₀).symm.trans (real_inner_comm _ _)
  have hsum₁ : inner ℝ y₀ (B.toEuclideanLin s) = ∑ j ∈ η, inner ℝ y₀ (B.toEuclideanLin (y j)) := by
    simp only [s, map_sum, inner_sum]
  have hsum₂ : inner ℝ s (B.toEuclideanLin s) =
      ∑ j ∈ η, ∑ k ∈ η, inner ℝ (y j) (B.toEuclideanLin (y k)) := by
    simp only [s, map_sum, sum_inner, inner_sum]
    exact Finset.sum_comm
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
    hcross, hsum₁, hsum₂]
  simp only [RCLike.conj_to_real]
  ring

private lemma inv_isSymm_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : S⁻¹.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian

/-! ### Expansions of `A₁`, `A₂`, `A₃`, `A` and `B₁`, `B₂`, `B₃`, `B` -/

/-- First trace identity `A₁ = Tr(Σ₁⁻¹ Σ₁) = d` (Section 3.1). -/
theorem multivariate_A1_eq {Ω V ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {η : Finset V} {i : V}
    (hmem : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    {μ₁ : EuclideanSpace ℝ ι} (hmean : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hcov : crossCovMatrix P X i i = S₁) :
    ∫ ω, inner ℝ (X ω i - μ₁) (S₁⁻¹.toEuclideanLin (X ω i - μ₁)) ∂P =
      (Fintype.card ι : ℝ) := by
  have hi : i ∈ insert i η := Finset.mem_insert_self i η
  have hinv : S₁⁻¹ * S₁ = 1 :=
    Matrix.nonsing_inv_mul S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne')
  rw [integral_inner_toEuclideanLin_sub_eq_trace_add hmem hmean (inv_isSymm_of_posDef hS₁) μ₁ hi hi,
    hcov, hinv, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]

/-- Second trace identity `A₂ = Tr(Σ₁⁻¹ Σ₁⁽ⁱʲ⁾)` for `j ∈ η` (Section 3.1). -/
theorem multivariate_A2_eq {Ω V ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {η : Finset V} {i : V}
    (hmem : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    {μ₁ : EuclideanSpace ℝ ι} (hmean : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) {j : V} (hj : j ∈ η) :
    ∫ ω, inner ℝ (X ω i - μ₁) (S₁⁻¹.toEuclideanLin (X ω j - μ₁)) ∂P =
      (S₁⁻¹ * crossCovMatrix P X i j).trace := by
  rw [integral_inner_toEuclideanLin_sub_eq_trace_add hmem hmean (inv_isSymm_of_posDef hS₁) μ₁
    (Finset.mem_insert_self i η) (Finset.mem_insert_of_mem hj),
    sub_self, map_zero, inner_zero_right, add_zero]

/-- Third trace identity `A₃ = Tr(Σ₁⁻¹ Σ₁⁽ʲᵏ⁾)` for `j, k ∈ η` (Section 3.1). -/
theorem multivariate_A3_eq {Ω V ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {η : Finset V} {i : V}
    (hmem : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    {μ₁ : EuclideanSpace ℝ ι} (hmean : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) {j k : V} (hj : j ∈ η) (hk : k ∈ η) :
    ∫ ω, inner ℝ (X ω j - μ₁) (S₁⁻¹.toEuclideanLin (X ω k - μ₁)) ∂P =
      (S₁⁻¹ * crossCovMatrix P X j k).trace := by
  rw [integral_inner_toEuclideanLin_sub_eq_trace_add hmem hmean (inv_isSymm_of_posDef hS₁) μ₁
    (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk),
    sub_self, map_zero, inner_zero_right, add_zero]

/-- Full trace expansion of the first quadratic expectation `A` in Equation `\label{eq:DKL}`
(Section 3.1). -/
theorem multivariate_A_eq {Ω V ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {η : Finset V} {i : V}
    (hmem : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    {μ₁ : EuclideanSpace ℝ ι} (hmean : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hcov : crossCovMatrix P X i i = S₁) (β₁ : ℝ) :
    ∫ ω, inner ℝ (X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁))
        (S₁⁻¹.toEuclideanLin (X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁))) ∂P =
      (Fintype.card ι : ℝ) -
        2 * β₁ * ∑ j ∈ η, (S₁⁻¹ * crossCovMatrix P X i j).trace +
        β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (S₁⁻¹ * crossCovMatrix P X j k).trace := by
  have hi_sub : MemLp (fun ω ↦ X ω i - μ₁) 2 P :=
    (hmem i (Finset.mem_insert_self i η)).sub (memLp_const μ₁)
  have hj_sub {j : V} (hj : j ∈ η) : MemLp (fun ω ↦ X ω j - μ₁) 2 P :=
    (hmem j (Finset.mem_insert_of_mem hj)).sub (memLp_const μ₁)
  have h1 : Integrable (fun ω ↦ inner ℝ (X ω i - μ₁) (S₁⁻¹.toEuclideanLin (X ω i - μ₁))) P :=
    integrable_inner_toEuclideanLin_bilinear hi_sub hi_sub S₁⁻¹
  have h2 (j : V) (hj : j ∈ η) :
      Integrable (fun ω ↦ inner ℝ (X ω i - μ₁) (S₁⁻¹.toEuclideanLin (X ω j - μ₁))) P :=
    integrable_inner_toEuclideanLin_bilinear hi_sub (hj_sub hj) S₁⁻¹
  have h3 (j : V) (hj : j ∈ η) (k : V) (hk : k ∈ η) :
      Integrable (fun ω ↦ inner ℝ (X ω j - μ₁) (S₁⁻¹.toEuclideanLin (X ω k - μ₁))) P :=
    integrable_inner_toEuclideanLin_bilinear (hj_sub hj) (hj_sub hk) S₁⁻¹
  have hpt (ω : Ω) :
      inner ℝ (X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁))
        (S₁⁻¹.toEuclideanLin (X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁))) =
      inner ℝ (X ω i - μ₁) (S₁⁻¹.toEuclideanLin (X ω i - μ₁)) -
        2 * β₁ * ∑ j ∈ η, inner ℝ (X ω i - μ₁) (S₁⁻¹.toEuclideanLin (X ω j - μ₁)) +
        β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, inner ℝ (X ω j - μ₁) (S₁⁻¹.toEuclideanLin (X ω k - μ₁)) :=
    inner_toEuclideanLin_linear_comb η (X ω i - μ₁) (fun j ↦ X ω j - μ₁) β₁
      (inv_isSymm_of_posDef hS₁)
  simp_rw [hpt]
  rw [integral_add
      (f := fun ω ↦ inner ℝ (X ω i - μ₁) (S₁⁻¹.toEuclideanLin (X ω i - μ₁)) -
        2 * β₁ * ∑ j ∈ η, inner ℝ (X ω i - μ₁) (S₁⁻¹.toEuclideanLin (X ω j - μ₁)))
      (h1.sub ((integrable_finsetSum η fun j hj ↦ h2 j hj).const_mul (2 * β₁)))
      ((integrable_finsetSum η fun j hj ↦
        integrable_finsetSum η fun k hk ↦ h3 j hj k hk).const_mul (β₁ ^ 2)),
    integral_sub (f := fun ω ↦ inner ℝ (X ω i - μ₁) (S₁⁻¹.toEuclideanLin (X ω i - μ₁)))
      h1 ((integrable_finsetSum η fun j hj ↦ h2 j hj).const_mul (2 * β₁)),
    integral_const_mul, integral_const_mul,
    integral_finsetSum η fun j hj ↦ h2 j hj,
    integral_finsetSum η fun j hj ↦ integrable_finsetSum η fun k hk ↦ h3 j hj k hk,
    multivariate_A1_eq hmem hmean hS₁ hcov]
  congr 1
  · congr 1
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ multivariate_A2_eq hmem hmean hS₁ hj
  · congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum η fun k hk ↦ h3 j hj k hk]
    exact Finset.sum_congr rfl fun k hk ↦ multivariate_A3_eq hmem hmean hS₁ hj hk

/-- First trace–Mahalanobis identity `B₁ = Tr(Σ₂⁻¹ Σ₁) + (μ₁ - μ₂)ᵀ Σ₂⁻¹ (μ₁ - μ₂)`
(Section 3.1). -/
theorem multivariate_B1_eq {Ω V ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {η : Finset V} {i : V}
    (hmem : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    {μ₁ : EuclideanSpace ℝ ι} (hmean : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) (hcov : crossCovMatrix P X i i = S₁)
    (μ₂ : EuclideanSpace ℝ ι) :
    ∫ ω, inner ℝ (X ω i - μ₂) (S₂⁻¹.toEuclideanLin (X ω i - μ₂)) ∂P =
      (S₂⁻¹ * S₁).trace + inner ℝ (μ₁ - μ₂) (S₂⁻¹.toEuclideanLin (μ₁ - μ₂)) := by
  have hi : i ∈ insert i η := Finset.mem_insert_self i η
  rw [integral_inner_toEuclideanLin_sub_eq_trace_add hmem hmean (inv_isSymm_of_posDef hS₂) μ₂ hi hi,
    hcov]

/-- Second trace–Mahalanobis identity `B₂ = Tr(Σ₂⁻¹ Σ₁⁽ⁱʲ⁾) + (μ₁ - μ₂)ᵀ Σ₂⁻¹ (μ₁ - μ₂)` for
`j ∈ η` (Section 3.1). -/
theorem multivariate_B2_eq {Ω V ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {η : Finset V} {i : V}
    (hmem : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    {μ₁ : EuclideanSpace ℝ ι} (hmean : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) (μ₂ : EuclideanSpace ℝ ι)
    {j : V} (hj : j ∈ η) :
    ∫ ω, inner ℝ (X ω i - μ₂) (S₂⁻¹.toEuclideanLin (X ω j - μ₂)) ∂P =
      (S₂⁻¹ * crossCovMatrix P X i j).trace +
        inner ℝ (μ₁ - μ₂) (S₂⁻¹.toEuclideanLin (μ₁ - μ₂)) :=
  integral_inner_toEuclideanLin_sub_eq_trace_add hmem hmean (inv_isSymm_of_posDef hS₂) μ₂
    (Finset.mem_insert_self i η) (Finset.mem_insert_of_mem hj)

/-- Third trace–Mahalanobis identity `B₃ = Tr(Σ₂⁻¹ Σ₁⁽ʲᵏ⁾) + (μ₁ - μ₂)ᵀ Σ₂⁻¹ (μ₁ - μ₂)` for
`j, k ∈ η` (Section 3.1). -/
theorem multivariate_B3_eq {Ω V ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {η : Finset V} {i : V}
    (hmem : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    {μ₁ : EuclideanSpace ℝ ι} (hmean : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) (μ₂ : EuclideanSpace ℝ ι)
    {j k : V} (hj : j ∈ η) (hk : k ∈ η) :
    ∫ ω, inner ℝ (X ω j - μ₂) (S₂⁻¹.toEuclideanLin (X ω k - μ₂)) ∂P =
      (S₂⁻¹ * crossCovMatrix P X j k).trace +
        inner ℝ (μ₁ - μ₂) (S₂⁻¹.toEuclideanLin (μ₁ - μ₂)) :=
  integral_inner_toEuclideanLin_sub_eq_trace_add hmem hmean (inv_isSymm_of_posDef hS₂) μ₂
    (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk)

/-- Full trace–Mahalanobis expansion of the second quadratic expectation `B` in Equation
`\label{eq:DKL}` (Section 3.1). -/
theorem multivariate_B_eq {Ω V ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {η : Finset V} {i : V}
    (hmem : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    {μ₁ : EuclideanSpace ℝ ι} (hmean : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) (hcov : crossCovMatrix P X i i = S₁)
    (μ₂ : EuclideanSpace ℝ ι) (β₂ : ℝ) :
    ∫ ω, inner ℝ (X ω i - μ₂ - β₂ • ∑ j ∈ η, (X ω j - μ₂))
        (S₂⁻¹.toEuclideanLin (X ω i - μ₂ - β₂ • ∑ j ∈ η, (X ω j - μ₂))) ∂P =
      (S₂⁻¹ * S₁).trace -
        2 * β₂ * ∑ j ∈ η, (S₂⁻¹ * crossCovMatrix P X i j).trace +
        β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (S₂⁻¹ * crossCovMatrix P X j k).trace +
        (1 - (η.card : ℝ) * β₂) ^ 2 * inner ℝ (μ₁ - μ₂) (S₂⁻¹.toEuclideanLin (μ₁ - μ₂)) := by
  have hi_sub : MemLp (fun ω ↦ X ω i - μ₂) 2 P :=
    (hmem i (Finset.mem_insert_self i η)).sub (memLp_const μ₂)
  have hj_sub {j : V} (hj : j ∈ η) : MemLp (fun ω ↦ X ω j - μ₂) 2 P :=
    (hmem j (Finset.mem_insert_of_mem hj)).sub (memLp_const μ₂)
  have h1 : Integrable (fun ω ↦ inner ℝ (X ω i - μ₂) (S₂⁻¹.toEuclideanLin (X ω i - μ₂))) P :=
    integrable_inner_toEuclideanLin_bilinear hi_sub hi_sub S₂⁻¹
  have h2 (j : V) (hj : j ∈ η) :
      Integrable (fun ω ↦ inner ℝ (X ω i - μ₂) (S₂⁻¹.toEuclideanLin (X ω j - μ₂))) P :=
    integrable_inner_toEuclideanLin_bilinear hi_sub (hj_sub hj) S₂⁻¹
  have h3 (j : V) (hj : j ∈ η) (k : V) (hk : k ∈ η) :
      Integrable (fun ω ↦ inner ℝ (X ω j - μ₂) (S₂⁻¹.toEuclideanLin (X ω k - μ₂))) P :=
    integrable_inner_toEuclideanLin_bilinear (hj_sub hj) (hj_sub hk) S₂⁻¹
  have hpt (ω : Ω) :
      inner ℝ (X ω i - μ₂ - β₂ • ∑ j ∈ η, (X ω j - μ₂))
        (S₂⁻¹.toEuclideanLin (X ω i - μ₂ - β₂ • ∑ j ∈ η, (X ω j - μ₂))) =
      inner ℝ (X ω i - μ₂) (S₂⁻¹.toEuclideanLin (X ω i - μ₂)) -
        2 * β₂ * ∑ j ∈ η, inner ℝ (X ω i - μ₂) (S₂⁻¹.toEuclideanLin (X ω j - μ₂)) +
        β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, inner ℝ (X ω j - μ₂) (S₂⁻¹.toEuclideanLin (X ω k - μ₂)) :=
    inner_toEuclideanLin_linear_comb η (X ω i - μ₂) (fun j ↦ X ω j - μ₂) β₂
      (inv_isSymm_of_posDef hS₂)
  simp_rw [hpt]
  rw [integral_add
      (f := fun ω ↦ inner ℝ (X ω i - μ₂) (S₂⁻¹.toEuclideanLin (X ω i - μ₂)) -
        2 * β₂ * ∑ j ∈ η, inner ℝ (X ω i - μ₂) (S₂⁻¹.toEuclideanLin (X ω j - μ₂)))
      (h1.sub ((integrable_finsetSum η fun j hj ↦ h2 j hj).const_mul (2 * β₂)))
      ((integrable_finsetSum η fun j hj ↦
        integrable_finsetSum η fun k hk ↦ h3 j hj k hk).const_mul (β₂ ^ 2)),
    integral_sub (f := fun ω ↦ inner ℝ (X ω i - μ₂) (S₂⁻¹.toEuclideanLin (X ω i - μ₂)))
      h1 ((integrable_finsetSum η fun j hj ↦ h2 j hj).const_mul (2 * β₂)),
    integral_const_mul, integral_const_mul,
    integral_finsetSum η fun j hj ↦ h2 j hj,
    integral_finsetSum η fun j hj ↦ integrable_finsetSum η fun k hk ↦ h3 j hj k hk,
    multivariate_B1_eq hmem hmean hS₂ hcov μ₂]
  have hsum₂ : ∑ j ∈ η, ∫ ω, inner ℝ (X ω i - μ₂) (S₂⁻¹.toEuclideanLin (X ω j - μ₂)) ∂P =
      (∑ j ∈ η, (S₂⁻¹ * crossCovMatrix P X i j).trace) +
        (η.card : ℝ) * inner ℝ (μ₁ - μ₂) (S₂⁻¹.toEuclideanLin (μ₁ - μ₂)) := by
    rw [Finset.sum_congr rfl fun j hj ↦ multivariate_B2_eq hmem hmean hS₂ μ₂ hj,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum₃ : ∑ j ∈ η, ∫ ω, ∑ k ∈ η,
      inner ℝ (X ω j - μ₂) (S₂⁻¹.toEuclideanLin (X ω k - μ₂)) ∂P =
      (∑ j ∈ η, ∑ k ∈ η, (S₂⁻¹ * crossCovMatrix P X j k).trace) +
        (η.card : ℝ) * ((η.card : ℝ) * inner ℝ (μ₁ - μ₂) (S₂⁻¹.toEuclideanLin (μ₁ - μ₂))) := by
    have hinner (j : V) (hj : j ∈ η) :
        ∫ ω, ∑ k ∈ η, inner ℝ (X ω j - μ₂) (S₂⁻¹.toEuclideanLin (X ω k - μ₂)) ∂P =
          (∑ k ∈ η, (S₂⁻¹ * crossCovMatrix P X j k).trace) +
            (η.card : ℝ) * inner ℝ (μ₁ - μ₂) (S₂⁻¹.toEuclideanLin (μ₁ - μ₂)) := by
      rw [integral_finsetSum η fun k hk ↦ h3 j hj k hk,
        Finset.sum_congr rfl fun k hk ↦ multivariate_B3_eq hmem hmean hS₂ μ₂ hj hk,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum₂, hsum₃]
  ring

end BilinearExpectations

/-! ### Closed-Form Multivariate GMRF Kullback–Leibler Divergences -/

section MainKLDiv

/-- **Main Section 3.1 Theorem (`D_KL(p, q)` for multivariate pairwise isotropic GMRFs)**:
under `P` with site means `μ₁` and site covariance `Σ₁⁽ⁱⁱ⁾ = Σ₁`, the expected local conditional
log-likelihood ratio equals `multivariateGMRFKLDiv η μ₁ S₁ β₁ μ₂ S₂ β₂ (crossCovMatrix P X) i`. -/
theorem integral_multivariateLocalLogRatio_eq_multivariateGMRFKLDiv {Ω V ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [DecidableEq V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → EuclideanSpace ℝ ι} {η : Finset V} {i : V}
    (hmem : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    {μ₁ : EuclideanSpace ℝ ι} (hmean : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hcov : crossCovMatrix P X i i = S₁) (β₁ : ℝ)
    (μ₂ : EuclideanSpace ℝ ι) {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef) (β₂ : ℝ) :
    ∫ ω, multivariateLocalLogRatio η μ₁ S₁ β₁ μ₂ S₂ β₂ i (X ω) ∂P =
      multivariateGMRFKLDiv η μ₁ S₁ β₁ μ₂ S₂ β₂ (crossCovMatrix P X) i := by
  have hlin₁ : MemLp (fun ω ↦ X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁)) 2 P :=
    ((hmem i (Finset.mem_insert_self i η)).sub (memLp_const μ₁)).sub
      ((memLp_finset_sum_fn η fun j hj ↦
        (hmem j (Finset.mem_insert_of_mem hj)).sub (memLp_const μ₁)).const_smul β₁)
  have hlin₂ : MemLp (fun ω ↦ X ω i - μ₂ - β₂ • ∑ j ∈ η, (X ω j - μ₂)) 2 P :=
    ((hmem i (Finset.mem_insert_self i η)).sub (memLp_const μ₂)).sub
      ((memLp_finset_sum_fn η fun j hj ↦
        (hmem j (Finset.mem_insert_of_mem hj)).sub (memLp_const μ₂)).const_smul β₂)
  have hq₁ : Integrable (fun ω ↦
      inner ℝ (X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁))
        (S₁⁻¹.toEuclideanLin (X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁)))) P :=
    integrable_inner_toEuclideanLin_bilinear hlin₁ hlin₁ S₁⁻¹
  have hq₂ : Integrable (fun ω ↦
      inner ℝ (X ω i - μ₂ - β₂ • ∑ j ∈ η, (X ω j - μ₂))
        (S₂⁻¹.toEuclideanLin (X ω i - μ₂ - β₂ • ∑ j ∈ η, (X ω j - μ₂)))) P :=
    integrable_inner_toEuclideanLin_bilinear hlin₂ hlin₂ S₂⁻¹
  have hpt (ω : Ω) : multivariateLocalLogRatio η μ₁ S₁ β₁ μ₂ S₂ β₂ i (X ω) =
      (1 / 2) * Real.log (S₂.det / S₁.det) -
        (1 / 2) * inner ℝ (X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁))
          (S₁⁻¹.toEuclideanLin (X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁))) +
        (1 / 2) * inner ℝ (X ω i - μ₂ - β₂ • ∑ j ∈ η, (X ω j - μ₂))
          (S₂⁻¹.toEuclideanLin (X ω i - μ₂ - β₂ • ∑ j ∈ η, (X ω j - μ₂))) :=
    multivariateLocalLogRatio_eq η μ₁ hS₁.det_pos β₁ μ₂ hS₂.det_pos β₂ i (X ω)
  simp_rw [hpt]
  rw [integral_add
      (f := fun ω ↦ (1 / 2) * Real.log (S₂.det / S₁.det) -
        (1 / 2) * inner ℝ (X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁))
          (S₁⁻¹.toEuclideanLin (X ω i - μ₁ - β₁ • ∑ j ∈ η, (X ω j - μ₁))))
      ((integrable_const _).sub (hq₁.const_mul (1 / 2))) (hq₂.const_mul (1 / 2)),
    integral_sub (f := fun _ ↦ (1 / 2) * Real.log (S₂.det / S₁.det))
      (integrable_const _) (hq₁.const_mul (1 / 2)),
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul,
    multivariate_A_eq hmem hmean hS₁ hcov β₁,
    multivariate_B_eq hmem hmean hS₂ hcov μ₂ β₂,
    multivariateGMRFKLDiv_def]

/-- Symmetrized Kullback–Leibler divergence `2⁻¹ * (D_KL(p, q) + D_KL(q, p))` between two
multivariate pairwise isotropic GMRFs `X` under `P` and `Y` under `Q` (Section 3.1). -/
theorem symLocalLogRatio_expectation_eq_multivariateGMRFSymKLDiv {Ω₁ Ω₂ V ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι] [DecidableEq ι] [DecidableEq V]
    {P : Measure Ω₁} [IsProbabilityMeasure P] {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    {X : Ω₁ → V → EuclideanSpace ℝ ι} {Y : Ω₂ → V → EuclideanSpace ℝ ι}
    {η : Finset V} {i : V}
    (hmemP : ∀ u ∈ insert i η, MemLp (fun ω ↦ X ω u) 2 P)
    (hmemQ : ∀ u ∈ insert i η, MemLp (fun ω ↦ Y ω u) 2 Q)
    {μ₁ μ₂ : EuclideanSpace ℝ ι}
    (hmeanP : ∀ u ∈ insert i η, ∫ ω, X ω u ∂P = μ₁)
    (hmeanQ : ∀ u ∈ insert i η, ∫ ω, Y ω u ∂Q = μ₂)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hcovP : crossCovMatrix P X i i = S₁) (hcovQ : crossCovMatrix Q Y i i = S₂)
    (β₁ β₂ : ℝ) :
    (1 / 2) *
      ((∫ ω, multivariateLocalLogRatio η μ₁ S₁ β₁ μ₂ S₂ β₂ i (X ω) ∂P) +
        (∫ ω, multivariateLocalLogRatio η μ₂ S₂ β₂ μ₁ S₁ β₁ i (Y ω) ∂Q)) =
      multivariateGMRFSymKLDiv η μ₁ S₁ β₁ μ₂ S₂ β₂
        (crossCovMatrix P X) (crossCovMatrix Q Y) i := by
  rw [integral_multivariateLocalLogRatio_eq_multivariateGMRFKLDiv
      hmemP hmeanP hS₁ hcovP β₁ μ₂ hS₂ β₂,
    integral_multivariateLocalLogRatio_eq_multivariateGMRFKLDiv
      hmemQ hmeanQ hS₂ hcovQ β₂ μ₁ hS₁ β₁,
    multivariateGMRFSymKLDiv_def]

end MainKLDiv

/-! ### Zero-Interaction (`β = 0`) and One-Dimensional (`d = 1`) Specializations -/

section Specializations

/-- **Zero-interaction specialization (`β₁ = β₂ = 0`)**: when the neighborhood interaction
parameters vanish, `multivariateGMRFKLDiv` reduces to the exact Kullback–Leibler divergence
`(InformationTheory.klDiv (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂)).toReal`
between regular multivariate Gaussian distributions. -/
theorem multivariateGMRFKLDiv_zero_beta_eq_toReal_klDiv_multivariateGaussian {V ι : Type*}
    [Fintype ι] [DecidableEq ι] (η : Finset V)
    (μ₁ : EuclideanSpace ℝ ι) {S₁ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef)
    (μ₂ : EuclideanSpace ℝ ι) {S₂ : Matrix ι ι ℝ} (hS₂ : S₂.PosDef)
    (Sp : V → V → Matrix ι ι ℝ) (i : V) :
    multivariateGMRFKLDiv η μ₁ S₁ 0 μ₂ S₂ 0 Sp i =
      (InformationTheory.klDiv (multivariateGaussian μ₁ S₁)
        (multivariateGaussian μ₂ S₂)).toReal := by
  have hquad : inner ℝ (μ₁ - μ₂) (S₂⁻¹.toEuclideanLin (μ₁ - μ₂)) =
      inner ℝ (μ₂ - μ₁) (S₂⁻¹.toEuclideanLin (μ₂ - μ₁)) := by
    have h : μ₁ - μ₂ = -(μ₂ - μ₁) := by abel
    rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [multivariateGMRFKLDiv_def, InformationTheory.toReal_klDiv_multivariateGaussian μ₁ μ₂ hS₁ hS₂,
    hquad]
  ring

/-- **One-dimensional specialization (`ι = Fin 1`)**: for `1 × 1` diagonal covariance matrices
`S₁ = diag(v₁)` and `S₂ = diag(v₂)` with `v₁ ≠ 0` and `v₂ ≠ 0`, `multivariateGMRFKLDiv`
reduces identically to `univariateGMRFKLDiv`. -/
theorem multivariateGMRFKLDiv_fin_one_eq_univariateGMRFKLDiv {V : Type*} (η : Finset V)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin 1)) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (β₁ β₂ : ℝ) (Sp : V → V → Matrix (Fin 1) (Fin 1) ℝ) (i : V) :
    multivariateGMRFKLDiv η μ₁ (Matrix.diagonal fun _ ↦ (v₁ : ℝ)) β₁
        μ₂ (Matrix.diagonal fun _ ↦ (v₂ : ℝ)) β₂ Sp i =
      univariateGMRFKLDiv η (μ₁ 0) v₁ β₁ (μ₂ 0) v₂ β₂ (fun u w ↦ Sp u w 0 0) i := by
  have hv₁_pos : 0 < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : 0 < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hdet₁ : (Matrix.diagonal fun _ : Fin 1 ↦ (v₁ : ℝ)).det = (v₁ : ℝ) := by
    simp
  have hdet₂ : (Matrix.diagonal fun _ : Fin 1 ↦ (v₂ : ℝ)).det = (v₂ : ℝ) := by
    simp
  have hinv₁ : (Matrix.diagonal fun _ : Fin 1 ↦ (v₁ : ℝ))⁻¹ =
      Matrix.diagonal fun _ : Fin 1 ↦ (v₁ : ℝ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    ext a b
    fin_cases a; fin_cases b
    simp [hv₁_pos.ne']
  have hinv₂ : (Matrix.diagonal fun _ : Fin 1 ↦ (v₂ : ℝ))⁻¹ =
      Matrix.diagonal fun _ : Fin 1 ↦ (v₂ : ℝ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    ext a b
    fin_cases a; fin_cases b
    simp [hv₂_pos.ne']
  have htr₁ (u w : V) :
      ((Matrix.diagonal fun _ : Fin 1 ↦ (v₁ : ℝ))⁻¹ * Sp u w).trace =
        (v₁ : ℝ)⁻¹ * Sp u w 0 0 := by
    rw [hinv₁]
    simp [Matrix.trace, Matrix.mul_apply]
  have htr₂ (u w : V) :
      ((Matrix.diagonal fun _ : Fin 1 ↦ (v₂ : ℝ))⁻¹ * Sp u w).trace =
        (v₂ : ℝ)⁻¹ * Sp u w 0 0 := by
    rw [hinv₂]
    simp [Matrix.trace, Matrix.mul_apply]
  have htr₂₁ :
      ((Matrix.diagonal fun _ : Fin 1 ↦ (v₂ : ℝ))⁻¹ *
        Matrix.diagonal fun _ : Fin 1 ↦ (v₁ : ℝ)).trace =
        (v₂ : ℝ)⁻¹ * (v₁ : ℝ) := by
    rw [hinv₂]
    simp [Matrix.trace]
  have hquad :
      inner ℝ (μ₁ - μ₂)
        ((Matrix.diagonal fun _ : Fin 1 ↦ (v₂ : ℝ))⁻¹.toEuclideanLin (μ₁ - μ₂)) =
        (v₂ : ℝ)⁻¹ * (μ₁ 0 - μ₂ 0) ^ 2 := by
    rw [hinv₂]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply]
    ring
  have hlog :
      Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) =
        (1 / 2) * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) := by
    rw [← Real.sqrt_div hv₂_pos.le, Real.log_sqrt (div_nonneg hv₂_pos.le hv₁_pos.le)]
    ring
  rw [multivariateGMRFKLDiv_def, univariateGMRFKLDiv_def, hdet₁, hdet₂, htr₂₁, hquad, hlog]
  simp only [Fintype.card_unique, Nat.cast_one, htr₁, htr₂, ← Finset.mul_sum]
  field_simp [hv₁_pos.ne', hv₂_pos.ne']

/-- **One-dimensional symmetrized reduction (`ι = Fin 1`)**: for `1 × 1` diagonal covariance
matrices `S₁ = diag(v₁)` and `S₂ = diag(v₂)` with `v₁ ≠ 0` and `v₂ ≠ 0`,
`multivariateGMRFSymKLDiv` reduces identically to `univariateGMRFSymKLDiv`. -/
theorem multivariateGMRFSymKLDiv_fin_one_eq_univariateGMRFSymKLDiv {V : Type*} (η : Finset V)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin 1)) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (β₁ β₂ : ℝ) (Sp Sq : V → V → Matrix (Fin 1) (Fin 1) ℝ) (i : V) :
    multivariateGMRFSymKLDiv η μ₁ (Matrix.diagonal fun _ ↦ (v₁ : ℝ)) β₁
        μ₂ (Matrix.diagonal fun _ ↦ (v₂ : ℝ)) β₂ Sp Sq i =
      univariateGMRFSymKLDiv η (μ₁ 0) v₁ β₁ (μ₂ 0) v₂ β₂
        (fun u w ↦ Sp u w 0 0) (fun u w ↦ Sq u w 0 0) i := by
  have hv₁_pos : 0 < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : 0 < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hlog :
      Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) +
        Real.log (Real.sqrt (v₁ : ℝ) / Real.sqrt (v₂ : ℝ)) = 0 := by
    rw [← Real.log_mul (by positivity) (by positivity),
      div_mul_div_cancel₀ (Real.sqrt_pos.mpr hv₁_pos).ne',
      div_self (Real.sqrt_pos.mpr hv₂_pos).ne', Real.log_one]
  rw [multivariateGMRFSymKLDiv_def,
    multivariateGMRFKLDiv_fin_one_eq_univariateGMRFKLDiv η μ₁ μ₂ hv₁ hv₂ β₁ β₂ Sp i,
    multivariateGMRFKLDiv_fin_one_eq_univariateGMRFKLDiv η μ₂ μ₁ hv₂ hv₁ β₂ β₁ Sq i,
    univariateGMRFKLDiv_def, univariateGMRFKLDiv_def, univariateGMRFSymKLDiv_def]
  have hlin :
      (1 / 2) *
        (Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) -
          (1 / (2 * (v₁ : ℝ))) *
            ((v₁ : ℝ) - 2 * β₁ * ∑ j ∈ η, Sp i j 0 0 +
              β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, Sp j k 0 0) +
          (1 / (2 * (v₂ : ℝ))) *
            (((v₁ : ℝ) - 2 * β₂ * ∑ j ∈ η, Sp i j 0 0 +
              β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, Sp j k 0 0) +
              (μ₁ 0 - μ₂ 0) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2) +
          (Real.log (Real.sqrt (v₁ : ℝ) / Real.sqrt (v₂ : ℝ)) -
            (1 / (2 * (v₂ : ℝ))) *
              ((v₂ : ℝ) - 2 * β₂ * ∑ j ∈ η, Sq i j 0 0 +
                β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, Sq j k 0 0) +
            (1 / (2 * (v₁ : ℝ))) *
              (((v₂ : ℝ) - 2 * β₁ * ∑ j ∈ η, Sq i j 0 0 +
                β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, Sq j k 0 0) +
                (μ₂ 0 - μ₁ 0) ^ 2 * (1 - (η.card : ℝ) * β₁) ^ 2))) =
      (1 / 2) *
        (Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) +
          Real.log (Real.sqrt (v₁ : ℝ) / Real.sqrt (v₂ : ℝ))) +
      (1 / (4 * (v₁ : ℝ) * (v₂ : ℝ))) *
        (((v₁ : ℝ) - (v₂ : ℝ)) ^ 2 -
          2 * (β₂ * (v₁ : ℝ) - β₁ * (v₂ : ℝ)) * ∑ j ∈ η, (Sp i j 0 0 - Sq i j 0 0) +
          (β₂ ^ 2 * (v₁ : ℝ) - β₁ ^ 2 * (v₂ : ℝ)) *
            ∑ j ∈ η, ∑ k ∈ η, (Sp j k 0 0 - Sq j k 0 0) +
          (μ₁ 0 - μ₂ 0) ^ 2 *
            ((v₁ : ℝ) * (1 - (η.card : ℝ) * β₂) ^ 2 +
              (v₂ : ℝ) * (1 - (η.card : ℝ) * β₁) ^ 2)) := by
    simp only [Finset.sum_sub_distrib]
    field_simp [hv₁_pos.ne', hv₂_pos.ne']
    ring
  rw [hlin, hlog, mul_zero, zero_add]

end Specializations

end Papers.arxiv_2203_13164
