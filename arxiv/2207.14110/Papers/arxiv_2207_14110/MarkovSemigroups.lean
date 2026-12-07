module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Papers.arxiv_2207_14110.LevyBessel
public import Papers.arxiv_2207_14110.TwoStepLaplacian
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Similarity

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.UniformlyContinuous
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Markovian Semigroups, Resolvent Families, and Phillips Subordination of Convolution Kernels

This module formalizes Sections 2.3, 2.4, and 4.1 of Jorge González-Camus,
*Well-posedness for Cauchy fractional problems involving discrete convolution operators*
(`arXiv:2207.14110v2`), in Lean with standard Lean axioms.

## Main declarations

* Section 2.3: `markovDensitySet`, `IsMarkovOperator`, `IsMarkovSemigroup`,
  `lpSeqOneEquivLpCount`, `convLpOneOp`, `convLpOneSemigroup`, `isMarkovOperator_convLpOneOp_iff`,
  `isMarkovSemigroup_convLpOneSemigroup_iff`, `convOp_nonneg`, `exp_convOp_nonneg`,
  `convOp_lpConstOne_of_nonneg_norm_one`, `exp_convOp_lpConstOne`.
* Section 2.4: `IsResolventFamily`, `IsIntegralResolventFamily`,
  `StronglyContinuousSemigroup.isResolventFamily_one`, `eq_realOperator_of_isResolventFamily_one`,
  `eq_ofBounded_realOperator_of_isResolventFamily_one`.
* Section 4.1: `fourierEval`, `fourierEvalCLM`, `fourierEvalAlgHom`, `fourierEval_injective`,
  `subordKernel`, `subordKernel_add`, `tendsto_subordKernel_zero_nhdsWithin`, `subordSemigroup`,
  `negFracKernel`, `fourierEval_negFracKernel`, `exp_convOp_negFracKernel_eq_integral`,
  `isMarkovSemigroup_negFracKernel`, `isMarkovSemigroup_deltaDiscKernel`,
  `isMarkovSemigroup_fwdEulerKernel`, `isMarkovSemigroup_neg_bwdEulerKernel`,
  `isMarkovSemigroup_deltaTwoStepKernel`, `negFracKernel_deltaDiscKernel`,
  `negFracKernel_fwdEulerKernel`, `negFracKernel_neg_bwdEulerKernel`,
  `negFracKernel_deltaTwoStepKernel`, and the fractional Markov semigroup corollaries
  `isMarkovSemigroup_neg_fracLapKernel`, `isMarkovSemigroup_neg_fracBwdEulerKernel`,
  `isMarkovSemigroup_neg_fracFwdEulerKernel`, and `isMarkovSemigroup_neg_fracTwoStepKernel`.

## Source correspondence

* `main.tex` (Section 2.3, lines 316–338, Definition 2.2, Definition 2.3, Remark 2.4,
  Remark 2.5, Eq. (2.3)): Markov operators, Markovian semigroups on $L^1(X, \mu)$, the
  $\ell^1(\mathbb{Z})$ convolution characterization, and preservation of $\mathbf{1}$.
* `main.tex` (Section 2.4, lines 344–371, Definition 2.6, Definition 2.7, Remark 2.8):
  resolvent and integral resolvent families and the $a \equiv 1$ correspondence with
  $C_0$-semigroups.
* `main.tex` (Section 4.1, lines 634–689, Theorem 4.1, Corollary 4.2): Phillips subordination of
  Markovian convolution semigroups, identification of $-(-a)^\alpha$ on the discrete Laplacian,
  forward/backward Euler operators, and two-step Laplacian via Fourier inversion, and Markovianity
  of the subordinated semigroups.

## References

* Jorge González-Camus, *Well-posedness for Cauchy fractional problems involving discrete
  convolution operators*, arXiv:2207.14110v2.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Nat Real NNReal ComplexConjugate

namespace Papers.arxiv_2207_14110

/-! ### Section 2.3: Markov Operators and Markovian Semigroups -/

section MarkovOperators

/-- The set $M = \{f \in L^1(X, \mu) : f \ge 0,\ \|f\|_1 = 1\}$ of probability densities. -/
def markovDensitySet {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Set (MeasureTheory.Lp ℝ 1 μ) := {f | (0 ≤ᵐ[μ] f) ∧ ‖f‖ = 1}

theorem markovDensitySet_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    markovDensitySet μ = {f : MeasureTheory.Lp ℝ 1 μ | (0 ≤ᵐ[μ] f) ∧ ‖f‖ = 1} := by rfl

theorem mem_markovDensitySet_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : MeasureTheory.Lp ℝ 1 μ} : f ∈ markovDensitySet μ ↔ (0 ≤ᵐ[μ] f) ∧ ‖f‖ = 1 := by rfl

/-- A linear operator $F : L^1(X, \mu) \to L^1(X, \mu)$ is Markov if $F(M) \subseteq M$. -/
def IsMarkovOperator {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : MeasureTheory.Lp ℝ 1 μ →ₗ[ℝ] MeasureTheory.Lp ℝ 1 μ) : Prop :=
  ∀ f ∈ markovDensitySet μ, F f ∈ markovDensitySet μ

theorem isMarkovOperator_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : MeasureTheory.Lp ℝ 1 μ →ₗ[ℝ] MeasureTheory.Lp ℝ 1 μ) :
    IsMarkovOperator μ F ↔ ∀ f ∈ markovDensitySet μ, F f ∈ markovDensitySet μ := by rfl

/-- A $C_0$-semigroup $\{T(t)\}_{t \ge 0}$ on $L^1(X, \mu)$ is Markovian if each $T(t)$ is
a Markov operator. -/
def IsMarkovSemigroup {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup (MeasureTheory.Lp ℝ 1 μ)) : Prop :=
  ∀ t : ℝ≥0, IsMarkovOperator μ (T t).toLinearMap

theorem isMarkovSemigroup_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup (MeasureTheory.Lp ℝ 1 μ)) :
    IsMarkovSemigroup μ T ↔ ∀ t : ℝ≥0, IsMarkovOperator μ (T t).toLinearMap := by rfl

end MarkovOperators

section LpSeqCountIsometry

private lemma memLp_of_lpSeqOne (f : lpSeq 1) :
    MemLp (f : ℤ → ℝ) 1 (Measure.count : Measure ℤ) := by
  have hm : AEStronglyMeasurable (f : ℤ → ℝ) Measure.count :=
    (Measurable.of_discrete).stronglyMeasurable.aestronglyMeasurable
  rw [MemLp, eLpNorm_one_eq_lintegral_eNorm hm, lintegral_count, (lp.hasSum_enorm_one f).tsum_eq]
  exact eNorm_lt_top

private lemma toLp_lpSeqOne_apply (f : lpSeq 1) (n : ℤ) :
    ((memLp_of_lpSeqOne f).toLp (f : ℤ → ℝ)) n = f n :=
  Measure.ae_count_iff.mp (MemLp.coeFn_toLp (memLp_of_lpSeqOne f)) n

private lemma memℓp_of_lpCount (g : MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)) :
    Memℓp (g : ℤ → ℝ) 1 := by
  have hlt := (Lp.memLp g).eLpNorm_lt_top
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g), lintegral_count] at hlt
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp (by
    simpa only [eNorm_eq_nnNorm] using hlt.ne))

/-- Canonical linear isometric isomorphism between `lpSeq 1` and
`MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)`. -/
def lpSeqOneEquivLpCount :
    lpSeq 1 ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ) where
  toFun f := (memLp_of_lpSeqOne f).toLp (f : ℤ → ℝ)
  invFun g := ⟨(g : ℤ → ℝ), memℓp_of_lpCount g⟩
  left_inv f := by ext n; exact toLp_lpSeqOne_apply f n
  right_inv g := by
    apply Lp.ext; filter_upwards with n
    exact toLp_lpSeqOne_apply ⟨(g : ℤ → ℝ), memℓp_of_lpCount g⟩ n
  map_add' f₁ f₂ := by
    apply Lp.ext; filter_upwards [Lp.coeFn_add ((memLp_of_lpSeqOne f₁).toLp f₁)
      ((memLp_of_lpSeqOne f₂).toLp f₂)] with n hn
    rw [hn, Pi.add_apply, toLp_lpSeqOne_apply, toLp_lpSeqOne_apply, toLp_lpSeqOne_apply]; rfl
  map_smul' c f := by
    apply Lp.ext; filter_upwards [Lp.coeFn_smul c ((memLp_of_lpSeqOne f).toLp f)] with n hn
    dsimp only [RingHom.id_apply]; rw [toLp_lpSeqOne_apply, hn, Pi.smul_apply, toLp_lpSeqOne_apply]
    rfl
  norm_map' f := by
    change ‖(memLp_of_lpSeqOne f).toLp (f : ℤ → ℝ)‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm (memLp_of_lpSeqOne f).aestronglyMeasurable,
      lintegral_count, (lp.hasSum_enorm_one f).tsum_eq]; simp

@[simp] theorem lpSeqOneEquivLpCount_apply_eq (f : lpSeq 1) (n : ℤ) :
    (lpSeqOneEquivLpCount f) n = f n := by
  change ((memLp_of_lpSeqOne f).toLp (f : ℤ → ℝ)) n = f n; exact toLp_lpSeqOne_apply f n
@[simp] theorem lpSeqOneEquivLpCount_symm_apply_eq
    (g : MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)) (n : ℤ) :
    lpSeqOneEquivLpCount.symm g n = g n := by rfl
theorem norm_lpSeqOneEquivLpCount (f : lpSeq 1) : ‖lpSeqOneEquivLpCount f‖ = ‖f‖ :=
  lpSeqOneEquivLpCount.norm_map f

theorem lpSeqOneEquivLpCount_nonneg_iff (f : lpSeq 1) :
    (0 ≤ᵐ[Measure.count] lpSeqOneEquivLpCount f) ↔ ∀ n : ℤ, 0 ≤ f n := by
  rw [Filter.EventuallyLE, Measure.ae_count_iff]
  exact forall_congr' fun n ↦ by simp [lpSeqOneEquivLpCount_apply_eq]

theorem lpSeqOneEquivLpCount_symm_nonneg_iff
    (g : MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)) :
    (∀ n : ℤ, 0 ≤ lpSeqOneEquivLpCount.symm g n) ↔ (0 ≤ᵐ[Measure.count] g) := by
  rw [Filter.EventuallyLE, Measure.ae_count_iff]
  exact forall_congr' fun n ↦ by simp [lpSeqOneEquivLpCount_symm_apply_eq]

theorem mem_markovDensitySet_lpSeqOneEquivLpCount_iff (f : lpSeq 1) :
    lpSeqOneEquivLpCount f ∈ markovDensitySet Measure.count ↔ (∀ n : ℤ, 0 ≤ f n) ∧ ‖f‖ = 1 := by
  rw [mem_markovDensitySet_iff, lpSeqOneEquivLpCount_nonneg_iff, norm_lpSeqOneEquivLpCount]

/-- Discrete convolution operator $f \mapsto a * f$ transferred from `lpSeq 1` to
`MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)`. -/
def convLpOneOp (a : ConvL1) :
    MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ) →L[ℝ]
      MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ) :=
  lpSeqOneEquivLpCount.toContinuousLinearEquiv.conjContinuousAlgEquiv (convOp 1 a)

theorem convLpOneOp_def (a : ConvL1) :
    convLpOneOp a =
      lpSeqOneEquivLpCount.toContinuousLinearEquiv.conjContinuousAlgEquiv (convOp 1 a) := by rfl

@[simp] theorem convLpOneOp_apply (a : ConvL1)
    (g : MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)) :
    convLpOneOp a g = lpSeqOneEquivLpCount (convOp 1 a (lpSeqOneEquivLpCount.symm g)) := by
  rw [convLpOneOp_def]
  exact lpSeqOneEquivLpCount.toContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply
    (convOp 1 a) g

theorem convLpOneOp_lpSeqOneEquivLpCount (a : ConvL1) (f : lpSeq 1) :
    convLpOneOp a (lpSeqOneEquivLpCount f) = lpSeqOneEquivLpCount (convOp 1 a f) := by
  rw [convLpOneOp_apply, lpSeqOneEquivLpCount.symm_apply_apply]

private lemma norm_convOp_single_zero (a : ConvL1) : ‖convOp 1 a (lp.single 1 0 1)‖ = ‖a‖ := by
  refine (lp.hasSum_norm_one (convOp 1 a (lp.single 1 0 1))).unique ?_
  refine (Multiplicative.ofAdd.hasSum_iff.2
    (DiscreteConvolution.MonoidLpOneAlgebra.hasSum_norm a)).congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply]; rw [convOp_single_zero_apply]

@[simp] theorem norm_convLpOneOp (a : ConvL1) : ‖convLpOneOp a‖ = ‖a‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun g ↦ ?_) ?_
  · rw [convLpOneOp_apply, norm_lpSeqOneEquivLpCount]
    calc ‖convOp 1 a (lpSeqOneEquivLpCount.symm g)‖
        ≤ ‖convOp 1 a‖ * ‖lpSeqOneEquivLpCount.symm g‖ := (convOp 1 a).le_opNorm _
      _ ≤ ‖a‖ * ‖g‖ := by
          rw [lpSeqOneEquivLpCount.symm.norm_map g]
          exact mul_le_mul_of_nonneg_right (norm_convOp_le 1 a) (norm_nonneg _)
  · let e₀ : lpSeq 1 := lp.single 1 0 1
    have he₀ : ‖lpSeqOneEquivLpCount e₀‖ = 1 := by
      rw [norm_lpSeqOneEquivLpCount, lp.norm_single zero_lt_one, norm_one]
    calc ‖a‖ = ‖convLpOneOp a (lpSeqOneEquivLpCount e₀)‖ := by
          rw [convLpOneOp_lpSeqOneEquivLpCount, norm_lpSeqOneEquivLpCount, norm_convOp_single_zero]
      _ ≤ ‖convLpOneOp a‖ * ‖lpSeqOneEquivLpCount e₀‖ := (convLpOneOp a).le_opNorm _
      _ = ‖convLpOneOp a‖ := by rw [he₀, mul_one]

/-- The uniformly continuous $C_0$-semigroup on `Lp ℝ 1 (Measure.count : Measure ℤ)` generated by
`convLpOneOp a`. -/
def convLpOneSemigroup (a : ConvL1) :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)) :=
  (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (convOp 1 a)).similar
    lpSeqOneEquivLpCount.toContinuousLinearEquiv

theorem convLpOneSemigroup_def (a : ConvL1) :
    convLpOneSemigroup a =
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (convOp 1 a)).similar
        lpSeqOneEquivLpCount.toContinuousLinearEquiv := by rfl

private def conjCLM :
    (lpSeq 1 →L[ℝ] lpSeq 1) →ₐ[ℝ]
      (MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ) →L[ℝ]
        MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)) where
  toFun T := lpSeqOneEquivLpCount.toContinuousLinearEquiv.conjContinuousAlgEquiv T
  map_one' := map_one _; map_mul' := map_mul _; map_zero' := map_zero _
  map_add' := map_add _; commutes' c := by ext g; simp [Algebra.algebraMap_eq_smul_one]

private theorem continuous_conjCLM :
    Continuous (conjCLM : (lpSeq 1 →L[ℝ] lpSeq 1) → _) := by
  let L : (lpSeq 1 →L[ℝ] lpSeq 1) →ₗ[ℝ]
      (MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ) →L[ℝ]
        MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)) :=
    ⟨⟨conjCLM, map_add conjCLM⟩, map_smul conjCLM⟩
  refine (LinearMap.mkContinuous L 1 fun T ↦ ?_).continuous; rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun g ↦ ?_
  change ‖lpSeqOneEquivLpCount (T (lpSeqOneEquivLpCount.symm g))‖ ≤ ‖T‖ * ‖g‖
  rw [norm_lpSeqOneEquivLpCount]; exact (T.le_opNorm _).trans_eq (by simp)

theorem convLpOneSemigroup_eq_ofBounded (a : ConvL1) :
    convLpOneSemigroup a =
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (convLpOneOp a) := by
  let +nondep : NormedAlgebra ℚ (lpSeq 1 →L[ℝ] lpSeq 1) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ
      (MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ) →L[ℝ]
        MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)) := .restrictScalars ℚ ℝ _
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.ext fun t ↦ ContinuousLinearMap.ext
    fun g ↦ ?_
  rw [convLpOneSemigroup_def, TauCeti.Semigroups.StronglyContinuousSemigroup.similar_apply_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply]
  have hconv : convLpOneOp a = conjCLM (convOp 1 a) := by rw [convLpOneOp_def]; rfl
  change conjCLM (NormedSpace.exp ((t : ℝ) • convOp 1 a)) g =
    NormedSpace.exp ((t : ℝ) • convLpOneOp a) g
  rw [hconv, ← map_smul conjCLM (t : ℝ) (convOp 1 a),
    ← NormedSpace.map_exp conjCLM continuous_conjCLM ((t : ℝ) • convOp 1 a)]

@[simp] theorem convLpOneSemigroup_apply (a : ConvL1) (t : ℝ≥0) :
    convLpOneSemigroup a t = convLpOneOp (NormedSpace.exp ((t : ℝ) • a)) := by
  ext g
  rw [convLpOneSemigroup_def, TauCeti.Semigroups.StronglyContinuousSemigroup.similar_apply_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply, ← convOp_exp,
    convLpOneOp_apply]; rfl

theorem convLpOneSemigroup_realOperator (a : ConvL1) {t : ℝ} (ht : 0 ≤ t) :
    (convLpOneSemigroup a).realOperator t = convLpOneOp (NormedSpace.exp (t • a)) := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, convLpOneSemigroup_apply,
    Real.coe_toNNReal t ht]

@[simp] theorem convLpOneSemigroup_generator (a : ConvL1) :
    (convLpOneSemigroup a).generator = (convLpOneOp a).toLinearMap.toPMap ⊤ := by
  rw [convLpOneSemigroup_eq_ofBounded,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator]

end LpSeqCountIsometry

section MarkovCharacterization

private lemma tsum_convOp_nonneg {b : ConvL1} (hb : ∀ n : ℤ, 0 ≤ b.ofConv (Multiplicative.ofAdd n))
    {f : lpSeq 1} (hf : ∀ n : ℤ, 0 ≤ f n) : ‖convOp 1 b f‖ = ‖b‖ * ‖f‖ := by
  have hnorm_c : ‖convOp 1 b f‖ = ∑' n : ℤ, (convOp 1 b f) n := by
    rw [← (lp.hasSum_norm_one (convOp 1 b f)).tsum_eq]
    exact tsum_congr fun n ↦ Real.norm_of_nonneg (by
      rw [convOp_apply_eval]; exact tsum_nonneg fun j ↦ mul_nonneg (hb (n - j)) (hf j))
  have hnorm_b : (∑' k : ℤ, b.ofConv (Multiplicative.ofAdd k)) = ‖b‖ := by
    rw [← tsum_norm_ofConv_int b]; exact tsum_congr fun k ↦ (Real.norm_of_nonneg (hb k)).symm
  have hnorm_f : (∑' j : ℤ, f j) = ‖f‖ := by
    rw [← (lp.hasSum_norm_one f).tsum_eq]
    exact tsum_congr fun j ↦ (Real.norm_of_nonneg (hf j)).symm
  have hprod : Summable fun p : ℤ × ℤ ↦ b.ofConv (Multiplicative.ofAdd p.1) * f p.2 :=
    (((summable_norm_ofConv_int b).mul_of_nonneg (lp.hasSum_norm_one f).summable
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun p ↦ (norm_mul _ _).symm).of_norm
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1 + p.2, p.2), fun q ↦ (q.1 - q.2, q.2), fun p ↦ by ext <;> simp,
      fun q ↦ by ext <;> simp⟩
  have hprod' : Summable fun q : ℤ × ℤ ↦ b.ofConv (Multiplicative.ofAdd (q.1 - q.2)) * f q.2 :=
    e.summable_iff.mp (hprod.congr fun p ↦ by simp [e])
  rw [hnorm_c, ← hnorm_b, ← hnorm_f,
    (summable_ofConv_int b).tsum_mul_tsum ((lp.hasSum_norm_one f).summable.of_norm) hprod]
  calc ∑' n : ℤ, (convOp 1 b f) n
      = ∑' n : ℤ, ∑' j : ℤ, b.ofConv (Multiplicative.ofAdd (n - j)) * f j :=
        tsum_congr fun n ↦ convOp_apply_eval 1 b f n
    _ = ∑' q : ℤ × ℤ, b.ofConv (Multiplicative.ofAdd (q.1 - q.2)) * f q.2 :=
        (hprod'.tsum_prod).symm
    _ = ∑' p : ℤ × ℤ, b.ofConv (Multiplicative.ofAdd p.1) * f p.2 :=
        (e.tsum_eq fun q ↦ b.ofConv (Multiplicative.ofAdd (q.1 - q.2)) * f q.2).symm.trans
          (tsum_congr fun p ↦ by simp [e])

/-- **Markov operator characterization** for $\ell^1(\mathbb{Z})$ convolution kernels:
`convLpOneOp a` is a Markov operator iff `a ≥ 0` coordinatewise and `‖a‖ = 1`. -/
theorem isMarkovOperator_convLpOneOp_iff (a : ConvL1) :
    IsMarkovOperator Measure.count (convLpOneOp a).toLinearMap ↔
      (∀ n : ℤ, 0 ≤ a.ofConv (Multiplicative.ofAdd n)) ∧ ‖a‖ = 1 := by
  constructor
  · intro hM; let e₀ : lpSeq 1 := lp.single 1 0 1
    have he₀_mem : lpSeqOneEquivLpCount e₀ ∈ markovDensitySet Measure.count := by
      rw [mem_markovDensitySet_lpSeqOneEquivLpCount_iff]
      refine ⟨fun n ↦ ?_, by simp [e₀, lp.norm_single zero_lt_one]⟩
      by_cases hn : n = 0 <;> simp [e₀, hn]
    have hres := hM (lpSeqOneEquivLpCount e₀) he₀_mem
    rw [ContinuousLinearMap.coe_coe, convLpOneOp_lpSeqOneEquivLpCount,
      mem_markovDensitySet_lpSeqOneEquivLpCount_iff] at hres
    exact ⟨fun n ↦ by have h1 := hres.1 n; rwa [convOp_single_zero_apply] at h1,
      by rw [← norm_convOp_single_zero a, hres.2]⟩
  · rintro ⟨ha_nn, ha_norm⟩ g hg; let f : lpSeq 1 := lpSeqOneEquivLpCount.symm g
    have hf : (∀ n : ℤ, 0 ≤ f n) ∧ ‖f‖ = 1 := by
      rw [mem_markovDensitySet_iff] at hg
      refine ⟨(lpSeqOneEquivLpCount_symm_nonneg_iff g).mpr hg.1, ?_⟩
      rw [← norm_lpSeqOneEquivLpCount f, lpSeqOneEquivLpCount.apply_symm_apply g, hg.2]
    have hg_eq : g = lpSeqOneEquivLpCount f := (lpSeqOneEquivLpCount.apply_symm_apply g).symm
    rw [ContinuousLinearMap.coe_coe, hg_eq, convLpOneOp_lpSeqOneEquivLpCount,
      mem_markovDensitySet_lpSeqOneEquivLpCount_iff]
    refine ⟨fun n ↦ ?_, by rw [tsum_convOp_nonneg ha_nn hf.1, ha_norm, hf.2, mul_one]⟩
    rw [convOp_apply_eval]; exact tsum_nonneg fun j ↦ mul_nonneg (ha_nn (n - j)) (hf.1 j)

/-- **Markovian semigroup characterization** for $\ell^1(\mathbb{Z})$ convolution generators:
`convLpOneSemigroup a` is Markovian iff `exp (t • a) ≥ 0` coordinatewise with `‖exp (t • a)‖ = 1`
for all $t \ge 0$. -/
theorem isMarkovSemigroup_convLpOneSemigroup_iff (a : ConvL1) :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup a) ↔
      ∀ t : ℝ, 0 ≤ t →
        (∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • a)).ofConv (Multiplicative.ofAdd n)) ∧
        ‖NormedSpace.exp (t • a)‖ = 1 := by
  rw [isMarkovSemigroup_def]; simp_rw [convLpOneSemigroup_apply, isMarkovOperator_convLpOneOp_iff]
  exact ⟨fun h t ht ↦ by simpa [Real.coe_toNNReal t ht] using h t.toNNReal,
    fun h t ↦ h (t : ℝ) t.coe_nonneg⟩

theorem convOp_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ConvL1}
    (hb : ∀ n : ℤ, 0 ≤ b.ofConv (Multiplicative.ofAdd n)) {f : lpSeq p}
    (hf : ∀ n : ℤ, 0 ≤ f n) (n : ℤ) : 0 ≤ (convOp p b f) n := by
  rw [convOp_apply_eval]; exact tsum_nonneg fun j ↦ mul_nonneg (hb (n - j)) (hf j)

theorem exp_convOp_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : ConvL1}
    (ha : IsMarkovSemigroup Measure.count (convLpOneSemigroup a)) {t : ℝ} (ht : 0 ≤ t)
    {f : lpSeq p} (hf : ∀ n : ℤ, 0 ≤ f n) (n : ℤ) :
    0 ≤ (NormedSpace.exp (t • convOp p a) f) n := by
  rw [← convOp_exp]
  exact convOp_nonneg p ((isMarkovSemigroup_convLpOneSemigroup_iff a).mp ha t ht).1 hf n

theorem convOp_lpConstOne_of_nonneg_norm_one {a : ConvL1}
    (ha_nn : ∀ n : ℤ, 0 ≤ a.ofConv (Multiplicative.ofAdd n)) (ha_norm : ‖a‖ = 1) (n : ℤ) :
    (convOp ∞ a lpConstOne) n = lpConstOne n := by
  rw [convOp_lpConstOne, lpConstOne_apply]
  calc (∑' m : ℤ, a.ofConv (Multiplicative.ofAdd m))
      = ∑' m : ℤ, ‖a.ofConv (Multiplicative.ofAdd m)‖ :=
        tsum_congr fun m ↦ (Real.norm_of_nonneg (ha_nn m)).symm
    _ = ‖a‖ := tsum_norm_ofConv_int a
    _ = 1 := ha_norm

/-- **Markovian invariance of $\mathbf{1} \in \ell^\infty(\mathbb{Z})$**: if
`convLpOneSemigroup a` is Markovian, then $e^{t A} \mathbf{1} = \mathbf{1}$ for all $t \ge 0$. -/
theorem exp_convOp_lpConstOne {a : ConvL1}
    (ha : IsMarkovSemigroup Measure.count (convLpOneSemigroup a)) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    (NormedSpace.exp (t • convOp ∞ a) lpConstOne) n = lpConstOne n := by
  rw [← convOp_exp]
  obtain ⟨hnn, hnorm⟩ := (isMarkovSemigroup_convLpOneSemigroup_iff a).mp ha t ht
  exact convOp_lpConstOne_of_nonneg_norm_one hnn hnorm n

end MarkovCharacterization

/-! ### Section 2.4: Resolvent and Integral Resolvent Families -/

section ResolventFamilies

/-- **Resolvent family**: a strongly continuous family $\{S(t)\}_{t \ge 0}$ with closed generator
$B$ and kernel $a \in L^1_{\mathrm{loc}}(\mathbb{R}_0^+)$ satisfying $S(0) = I$,
$B S(t) x = S(t) B x$ on $D(B)$, and
$S(t) x = x + \int_0^t a(t - s) B S(s) x\,\mathrm{d}s$. -/
def IsResolventFamily {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →ₗ.[ℝ] X) (a : ℝ → ℝ) (S : ℝ → X →L[ℝ] X) : Prop :=
  B.IsClosed ∧ LocallyIntegrableOn a (Set.Ici 0) volume ∧
  (∀ x : X, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0)) ∧ S 0 = ContinuousLinearMap.id ℝ X ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x : B.domain,
    ∃ hmem : S t (x : X) ∈ B.domain, B ⟨S t (x : X), hmem⟩ = S t (B x)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x : B.domain,
    S t (x : X) = (x : X) + ∫ s in (0 : ℝ)..t, a (t - s) • S s (B x))

theorem isResolventFamily_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →ₗ.[ℝ] X) (a : ℝ → ℝ) (S : ℝ → X →L[ℝ] X) :
    IsResolventFamily B a S ↔
      B.IsClosed ∧ LocallyIntegrableOn a (Set.Ici 0) volume ∧
      (∀ x : X, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0)) ∧ S 0 = ContinuousLinearMap.id ℝ X ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : B.domain,
        ∃ hmem : S t (x : X) ∈ B.domain, B ⟨S t (x : X), hmem⟩ = S t (B x)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : B.domain,
        S t (x : X) = (x : X) + ∫ s in (0 : ℝ)..t, a (t - s) • S s (B x)) := Iff.rfl

/-- **Integral resolvent family**: a strongly continuous family $\{P(t)\}_{t \ge 0}$ with closed
generator $B$ and continuous kernel $a \in C(\mathbb{R}_0^+)$ satisfying $P(0) = a(0) I$,
$B P(t) x = P(t) B x$ on $D(B)$, and
$P(t) x = a(t) x + \int_0^t a(t - s) B P(s) x\,\mathrm{d}s$. -/
def IsIntegralResolventFamily {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →ₗ.[ℝ] X) (a : ℝ → ℝ) (P : ℝ → X →L[ℝ] X) : Prop :=
  B.IsClosed ∧ ContinuousOn a (Set.Ici 0) ∧
  (∀ x : X, ContinuousOn (fun t : ℝ ↦ P t x) (Set.Ici 0)) ∧
  P 0 = a 0 • ContinuousLinearMap.id ℝ X ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x : B.domain,
    ∃ hmem : P t (x : X) ∈ B.domain, B ⟨P t (x : X), hmem⟩ = P t (B x)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x : B.domain,
    P t (x : X) = a t • (x : X) + ∫ s in (0 : ℝ)..t, a (t - s) • P s (B x))

theorem isIntegralResolventFamily_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →ₗ.[ℝ] X) (a : ℝ → ℝ) (P : ℝ → X →L[ℝ] X) :
    IsIntegralResolventFamily B a P ↔
      B.IsClosed ∧ ContinuousOn a (Set.Ici 0) ∧
      (∀ x : X, ContinuousOn (fun t : ℝ ↦ P t x) (Set.Ici 0)) ∧
      P 0 = a 0 • ContinuousLinearMap.id ℝ X ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : B.domain,
        ∃ hmem : P t (x : X) ∈ B.domain, B ⟨P t (x : X), hmem⟩ = P t (B x)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : B.domain,
        P t (x : X) = a t • (x : X) + ∫ s in (0 : ℝ)..t, a (t - s) • P s (B x)) := Iff.rfl

section ResolventAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : X →ₗ.[ℝ] X} {a : ℝ → ℝ} {S P : ℝ → X →L[ℝ] X}

theorem IsResolventFamily.isClosed (hS : IsResolventFamily B a S) : B.IsClosed := hS.1
theorem IsResolventFamily.locallyIntegrableOn (hS : IsResolventFamily B a S) :
    LocallyIntegrableOn a (Set.Ici 0) volume := hS.2.1
theorem IsResolventFamily.continuousOn_apply (hS : IsResolventFamily B a S) (x : X) :
    ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0) := hS.2.2.1 x
theorem IsResolventFamily.map_zero (hS : IsResolventFamily B a S) :
    S 0 = ContinuousLinearMap.id ℝ X := hS.2.2.2.1
theorem IsResolventFamily.map_mem_domain (hS : IsResolventFamily B a S) {t : ℝ} (ht : 0 ≤ t)
    {x : X} (hx : x ∈ B.domain) : S t x ∈ B.domain := (hS.2.2.2.2.1 t ht ⟨x, hx⟩).1
theorem IsResolventFamily.commute (hS : IsResolventFamily B a S) {t : ℝ} (ht : 0 ≤ t)
    (x : B.domain) (hmem : S t (x : X) ∈ B.domain := hS.map_mem_domain ht x.property) :
    B ⟨S t (x : X), hmem⟩ = S t (B x) := (hS.2.2.2.2.1 t ht x).2
theorem IsResolventFamily.integral_eq (hS : IsResolventFamily B a S) {t : ℝ} (ht : 0 ≤ t)
    (x : B.domain) : S t (x : X) = (x : X) + ∫ s in (0 : ℝ)..t, a (t - s) • S s (B x) :=
  hS.2.2.2.2.2 t ht x

theorem IsResolventFamily.integral_B_eq (hS : IsResolventFamily B a S) {t : ℝ} (ht : 0 ≤ t)
    (x : B.domain) (hdom : ∀ s : ℝ, S s (x : X) ∈ B.domain) :
    S t (x : X) = (x : X) + ∫ s in (0 : ℝ)..t, a (t - s) • B ⟨S s (x : X), hdom s⟩ := by
  rw [hS.integral_eq ht x]
  refine congrArg ((x : X) + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [Set.uIcc_of_le ht] at hs; rw [hS.commute hs.1 x (hdom s)]

theorem IsResolventFamily.integral_B_ite_eq (hS : IsResolventFamily B a S) {t : ℝ} (ht : 0 ≤ t)
    (x : B.domain) :
    S t (x : X) = (x : X) + ∫ s in (0 : ℝ)..t,
      let +nondep := Classical.propDecidable
      a (t - s) • (if hs : 0 ≤ s then B ⟨S s (x : X), hS.map_mem_domain hs x.property⟩ else 0) := by
  rw [hS.integral_eq ht x]
  refine congrArg ((x : X) + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [Set.uIcc_of_le ht] at hs
  split_ifs with h0
  · rw [hS.commute h0 x]
  · exact absurd hs.1 h0

theorem IsIntegralResolventFamily.isClosed (hP : IsIntegralResolventFamily B a P) :
    B.IsClosed := hP.1
theorem IsIntegralResolventFamily.continuousOn (hP : IsIntegralResolventFamily B a P) :
    ContinuousOn a (Set.Ici 0) := hP.2.1
theorem IsIntegralResolventFamily.continuousOn_apply (hP : IsIntegralResolventFamily B a P)
    (x : X) : ContinuousOn (fun t : ℝ ↦ P t x) (Set.Ici 0) := hP.2.2.1 x
theorem IsIntegralResolventFamily.map_zero (hP : IsIntegralResolventFamily B a P) :
    P 0 = a 0 • ContinuousLinearMap.id ℝ X := hP.2.2.2.1
theorem IsIntegralResolventFamily.map_mem_domain (hP : IsIntegralResolventFamily B a P) {t : ℝ}
    (ht : 0 ≤ t) {x : X} (hx : x ∈ B.domain) : P t x ∈ B.domain := (hP.2.2.2.2.1 t ht ⟨x, hx⟩).1
theorem IsIntegralResolventFamily.commute (hP : IsIntegralResolventFamily B a P) {t : ℝ}
    (ht : 0 ≤ t) (x : B.domain) (hmem : P t (x : X) ∈ B.domain := hP.map_mem_domain ht x.property) :
    B ⟨P t (x : X), hmem⟩ = P t (B x) := (hP.2.2.2.2.1 t ht x).2
theorem IsIntegralResolventFamily.integral_eq (hP : IsIntegralResolventFamily B a P) {t : ℝ}
    (ht : 0 ≤ t) (x : B.domain) :
    P t (x : X) = a t • (x : X) + ∫ s in (0 : ℝ)..t, a (t - s) • P s (B x) := hP.2.2.2.2.2 t ht x

theorem IsIntegralResolventFamily.integral_B_eq (hP : IsIntegralResolventFamily B a P) {t : ℝ}
    (ht : 0 ≤ t) (x : B.domain) (hdom : ∀ s : ℝ, P s (x : X) ∈ B.domain) :
    P t (x : X) = a t • (x : X) + ∫ s in (0 : ℝ)..t, a (t - s) • B ⟨P s (x : X), hdom s⟩ := by
  rw [hP.integral_eq ht x]
  refine congrArg (a t • (x : X) + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [Set.uIcc_of_le ht] at hs; rw [hP.commute hs.1 x (hdom s)]

end ResolventAPI

section ResolventSemigroupCorrespondence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- For kernel $a \equiv 1$, the real-time operators of any $C_0$-semigroup $T$ form a resolvent
family with generator `T.generator`. -/
theorem StronglyContinuousSemigroup.isResolventFamily_one
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsResolventFamily T.generator (fun _ ↦ 1) T.realOperator := by
  refine ⟨T.isClosed_generator, (continuous_const.continuousOn).locallyIntegrableOn
    measurableSet_Ici, fun x ↦ T.realOperator_continuousOn_Ici x, T.realOperator_zero, ?_, ?_⟩
  · intro t _ x
    let x' : T.domain := ⟨(x : X), (SetLike.ext_iff.mp T.generator_domain (x : X)).mp x.property⟩
    have hmem : T.realOperator t (x : X) ∈ T.generator.domain :=
      (SetLike.ext_iff.mp T.generator_domain (T.realOperator t (x : X))).mpr
        (T.realOperator_mem_domain (s := t) x'.property)
    exact ⟨hmem, T.realOperator_generator_map x'⟩
  · intro t ht x
    let x' : T.domain := ⟨(x : X), by rw [← T.generator_domain]; exact x.property⟩
    have hz_cont : ContinuousOn (fun s : ℝ ↦ T.realOperator s (T.generator x)) (Set.Icc 0 t) :=
      (T.realOperator_continuousOn_Ici (T.generator x)).mono fun _ hs ↦ hs.1
    have hgen_eq : T.generator ⟨(x' : X), by rw [T.generator_domain]; exact x'.property⟩ =
        T.generator x := congrArg T.generator (Subtype.ext rfl)
    have hz_int : IntervalIntegrable (fun s : ℝ ↦ T.realOperator s (T.generator
        ⟨(x' : X), by rw [T.generator_domain]; exact x'.property⟩)) volume 0 t := by
      rw [hgen_eq]; exact (hz_cont.mono (by rw [Set.uIcc_of_le ht])).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      ((T.realOperator_continuousOn_Ici (x : X)).mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ (T.realOperator_hasDerivWithinAt_map_generator x' hs.1.le).mono
        Set.Ioi_subset_Ici_self) hz_int
    simp_rw [one_smul]; rw [hgen_eq] at hftc; rw [hftc, T.realOperator_zero_apply]; abel

/-- Any resolvent family with kernel $a \equiv 1$ and generator $B = T.\mathrm{generator}$ coincides
with `T.realOperator` for all $t \ge 0$. -/
theorem eq_realOperator_of_isResolventFamily_one
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) {B : X →ₗ.[ℝ] X}
    (hgen : T.generator = B) {S : ℝ → X →L[ℝ] X}
    (hS : IsResolventFamily B (fun _ ↦ 1) S) {t : ℝ} (ht : 0 ≤ t) :
    S t = T.realOperator t := by
  refine T.continuousLinearMap_ext_of_eqOn_domain fun x₀ hx₀ ↦ ?_; subst hgen
  have hx₀G : x₀ ∈ T.generator.domain := by rw [T.generator_domain]; exact hx₀
  let xB : T.generator.domain := ⟨x₀, hx₀G⟩
  have hS_deriv : ∀ u : ℝ, 0 ≤ u →
      HasDerivWithinAt (fun v : ℝ ↦ S v x₀) (S u (T.generator xB)) (Set.Ici u) u := fun u hu ↦ by
    let f : ℝ → X := fun s ↦ S s (T.generator xB)
    have hf_contOn : ContinuousOn f (Set.Ici 0) := hS.continuousOn_apply (T.generator xB)
    have hf_int : IntervalIntegrable f volume 0 u :=
      (hf_contOn.mono (by intro s hs; rw [Set.uIcc_of_le hu] at hs; exact hs.1)).intervalIntegrable
    have hf_meas : StronglyMeasurableAtFilter f (𝓝[>] u) volume :=
      (hf_contOn.mono fun s hs ↦
        hu.trans (Set.mem_Ioi.mp hs).le).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi u
    have hf_cwa : ContinuousWithinAt f (Set.Ioi u) u :=
      (hf_contOn u hu).mono fun s hs ↦ hu.trans (Set.mem_Ioi.mp hs).le
    refine ((intervalIntegral.integral_hasDerivWithinAt_right hf_int hf_meas hf_cwa).const_add
      x₀).congr (fun v hv ↦ ?_) ?_
    · simpa only [one_smul] using hS.integral_eq (hu.trans (Set.mem_Ici.mp hv)) xB
    · simpa only [one_smul] using hS.integral_eq hu xB
  have h_const := T.realOperator_apply_eq_of_hasDerivWithinAt_zero
    (f := fun u ↦ t - u) (g := fun u ↦ S u x₀) (continuous_sub_left t).continuousOn
    ((hS.continuousOn_apply x₀).mono Set.Icc_subset_Ici_self)
    (fun u hu ↦ ?_) t (Set.right_mem_Icc.mpr ht)
  · simpa only [sub_self, sub_zero, T.realOperator_zero_apply, hS.map_zero,
      ContinuousLinearMap.id_apply] using h_const
  · have hIoi_sub : ∀ r : ℝ, Set.Ioi r ⊆ Set.Ici r \ {r} := fun r s hs ↦ ⟨hs.le, hs.ne'⟩
    have hS_slope : Tendsto (slope (fun v ↦ S v x₀) u) (𝓝[>] u) (𝓝 (S u (T.generator xB))) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (hS_deriv u hu.1)).mono_left
        (nhdsWithin_mono u (hIoi_sub u))
    let y : X := S u x₀
    have hyT : y ∈ T.generator.domain := hS.map_mem_domain hu.1 hx₀G
    have hyT' : y ∈ T.domain := by rw [← T.generator_domain]; exact hyT
    have hpsi : HasDerivAt (fun v : ℝ ↦ T.realOperator v y)
        (T.realOperator (t - u) (S u (T.generator xB))) (t - u) := by
      have h := T.realOperator_hasDerivWithinAt_Ici ⟨y, hyT'⟩ (sub_pos.mpr hu.2).le
      rw [T.realOperator_generator_map ⟨y, hyT'⟩] at h
      have hgen_eq : T.generator ⟨y, by rw [T.generator_domain]; exact hyT'⟩ =
          S u (T.generator xB) := (congrArg T.generator (Subtype.ext rfl)).trans
          (hS.commute hu.1 xB hyT)
      rw [hgen_eq] at h; exact h.hasDerivAt (Ici_mem_nhds (sub_pos.mpr hu.2))
    have hback_slope : Tendsto (slope (fun v ↦ T.realOperator (t - v) y) u) (𝓝[>] u)
        (𝓝 (-(T.realOperator (t - u) (S u (T.generator xB))))) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp
        ((HasDerivAt.comp_const_sub t u hpsi).hasDerivWithinAt (s := Set.Ici u))).mono_left
        (nhdsWithin_mono u (hIoi_sub u))
    have htot := (T.tendsto_realOperator_apply
      (((continuous_sub_left t).tendsto u).mono_left nhdsWithin_le_nhds) hS_slope).add hback_slope
    rw [add_neg_cancel] at htot; refine hasDerivWithinAt_iff_tendsto_slope.mpr ?_
    have hIci_sub : Set.Ici u \ {u} = Set.Ioi u := by
      ext s; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
    rw [hIci_sub]; refine htot.congr' (Eventually.of_forall fun v ↦ ?_)
    dsimp only [slope_def_module, y]; rw [map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

/-- Bounded-generator specialization of `eq_realOperator_of_isResolventFamily_one`. -/
theorem eq_ofBounded_realOperator_of_isResolventFamily_one (A : X →L[ℝ] X)
    {S : ℝ → X →L[ℝ] X}
    (hS : IsResolventFamily ((A : X →ₗ[ℝ] X).toPMap ⊤) (fun _ ↦ 1) S)
    {t : ℝ} (ht : 0 ≤ t) : S t = NormedSpace.exp (t • A) := by
  have hT := eq_realOperator_of_isResolventFamily_one
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A)
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator A) hS ht
  rwa [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A ht] at hT

end ResolventSemigroupCorrespondence

end ResolventFamilies

/-! ### Section 4.1: Fourier Inversion, Phillips Subordination, and Fractional Markov Semigroups -/

section FourierEval

/-- Fourier series evaluation $\widehat{a}(\theta) = \sum_{n \in \mathbb{Z}} a(n)
\mathrm{e}^{\mathrm{i} n \theta}$ of a convolution kernel $a \in \ell^1(\mathbb{Z})$. -/
def fourierEval (θ : ℝ) (a : ConvL1) : ℂ :=
  ∑' n : ℤ, (a.ofConv (Multiplicative.ofAdd n) : ℂ) *
    Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)

theorem fourierEval_def (θ : ℝ) (a : ConvL1) :
    fourierEval θ a = ∑' n : ℤ, (a.ofConv (Multiplicative.ofAdd n) : ℂ) *
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by rfl

private lemma norm_cexp_int_mul_I (n : ℤ) (θ : ℝ) :
    ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
  simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I ((n : ℝ) * θ)

theorem summable_norm_fourierEval_term (θ : ℝ) (a : ConvL1) :
    Summable fun n : ℤ ↦ ‖(a.ofConv (Multiplicative.ofAdd n) : ℂ) *
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ :=
  (summable_norm_ofConv_int a).congr fun n ↦ by
    rw [norm_mul, Complex.norm_real, norm_cexp_int_mul_I, mul_one]

theorem summable_fourierEval_term (θ : ℝ) (a : ConvL1) :
    Summable fun n : ℤ ↦ (a.ofConv (Multiplicative.ofAdd n) : ℂ) *
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) :=
  (summable_norm_fourierEval_term θ a).of_norm

theorem norm_fourierEval_le (θ : ℝ) (a : ConvL1) : ‖fourierEval θ a‖ ≤ ‖a‖ := by
  rw [fourierEval_def]
  refine (norm_tsum_le_tsum_norm (summable_norm_fourierEval_term θ a)).trans ?_
  rw [← tsum_norm_ofConv_int a]
  exact le_of_eq (tsum_congr fun n ↦ by
    rw [norm_mul, Complex.norm_real, norm_cexp_int_mul_I, mul_one])

/-- `fourierEval θ` bundled as a continuous $\mathbb{R}$-linear map `ConvL1 →L[ℝ] ℂ`. -/
def fourierEvalCLM (θ : ℝ) : ConvL1 →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fourierEval θ
      map_add' := fun a b ↦ by
        simp only [fourierEval_def, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_add_apply,
          Complex.ofReal_add, add_mul]
        exact (summable_fourierEval_term θ a).tsum_add (summable_fourierEval_term θ b)
      map_smul' := fun c a ↦ by
        simp only [fourierEval_def, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
          Complex.ofReal_mul, RingHom.id_apply, mul_assoc]
        have hs := ((summable_fourierEval_term θ a).hasSum.const_smul c).tsum_eq
        simpa only [Complex.real_smul, mul_assoc] using hs }
    1 (fun a ↦ by change ‖fourierEval θ a‖ ≤ 1 * ‖a‖; rw [one_mul]; exact norm_fourierEval_le θ a)

@[simp] theorem fourierEvalCLM_apply (θ : ℝ) (a : ConvL1) :
    fourierEvalCLM θ a = fourierEval θ a := by rfl

@[simp] theorem fourierEval_deltaMass (θ : ℝ) (k : ℤ) :
    fourierEval θ (deltaMass k) = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [fourierEval_def, tsum_eq_single k]; · simp
  · intro m hm; rw [ofConv_deltaMass_of_ne hm, Complex.ofReal_zero, zero_mul]

/-- `fourierEval θ` bundled as a unital $\mathbb{R}$-algebra homomorphism `ConvL1 →ₐ[ℝ] ℂ`. -/
def fourierEvalAlgHom (θ : ℝ) : ConvL1 →ₐ[ℝ] ℂ where
  toFun := fourierEval θ
  map_one' := by rw [← deltaMass_zero_eq_one, fourierEval_deltaMass]; simp
  map_mul' := clm_map_mul_of_deltaMass (fourierEvalCLM θ) fun j k ↦ by
    simp only [fourierEvalCLM_apply, fourierEval_deltaMass, ← Complex.exp_add]
    congr 1; push_cast; ring
  map_zero' := map_zero (fourierEvalCLM θ); map_add' := map_add (fourierEvalCLM θ)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, ← fourierEvalCLM_apply, map_smul, fourierEvalCLM_apply,
      ← deltaMass_zero_eq_one, fourierEval_deltaMass]; simp [Complex.real_smul]

@[simp] theorem fourierEvalAlgHom_apply (θ : ℝ) (a : ConvL1) :
    fourierEvalAlgHom θ a = fourierEval θ a := by rfl
@[simp] theorem fourierEval_one (θ : ℝ) : fourierEval θ 1 = 1 := (fourierEvalAlgHom θ).map_one
@[simp] theorem fourierEval_add (θ : ℝ) (a b : ConvL1) :
    fourierEval θ (a + b) = fourierEval θ a + fourierEval θ b := (fourierEvalAlgHom θ).map_add a b
@[simp] theorem fourierEval_sub (θ : ℝ) (a b : ConvL1) :
    fourierEval θ (a - b) = fourierEval θ a - fourierEval θ b := (fourierEvalAlgHom θ).map_sub a b
@[simp] theorem fourierEval_neg (θ : ℝ) (a : ConvL1) :
    fourierEval θ (-a) = -fourierEval θ a := (fourierEvalAlgHom θ).map_neg a
@[simp] theorem fourierEval_smul (θ : ℝ) (c : ℝ) (a : ConvL1) :
    fourierEval θ (c • a) = c • fourierEval θ a := (fourierEvalCLM θ).map_smul c a
theorem fourierEval_nsmul (θ : ℝ) (n : ℕ) (a : ConvL1) :
    fourierEval θ (n • a) = n • fourierEval θ a := map_nsmul (fourierEvalAlgHom θ) n a
@[simp] theorem fourierEval_mul (θ : ℝ) (a b : ConvL1) :
    fourierEval θ (a * b) = fourierEval θ a * fourierEval θ b := (fourierEvalAlgHom θ).map_mul a b

/-- **Fourier uniqueness on $\ell^1(\mathbb{Z})$**: an $\ell^1(\mathbb{Z})$ kernel is uniquely
determined by its Fourier symbol $\theta \mapsto \widehat{a}(\theta)$. -/
theorem fourierEval_injective :
    Function.Injective (fun a : ConvL1 ↦ fun θ : ℝ ↦ fourierEval θ a) := by
  intro a b hab
  suffices hzero : ∀ c : ConvL1, (∀ θ : ℝ, fourierEval θ c = 0) → c = 0 from
    sub_eq_zero.mp (hzero (a - b) fun θ ↦ by
      have hθ := congrFun hab θ; dsimp only at hθ; rw [fourierEval_sub, hθ, sub_self])
  intro c hc; ext m; obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective m
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (k : ℤ) (θ : ℝ) ↦ (c.ofConv (Multiplicative.ofAdd k) : ℂ) *
      Complex.exp (((k - n : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
    (f := fun θ : ℝ ↦ fourierEval θ c * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)))
    (μ := volume) (a := -Real.pi) (b := Real.pi)
    (fun k _ ↦ ‖c.ofConv (Multiplicative.ofAdd k)‖)
    (fun k ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun θ _ ↦ by
      rw [norm_mul, Complex.norm_real, norm_cexp_int_mul_I (k - n) θ, mul_one])
    (ae_of_all _ fun _ _ ↦ summable_norm_ofConv_int c) intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ by
      refine ((summable_fourierEval_term θ c).hasSum.mul_right _).congr_fun fun k ↦ ?_
      rw [mul_assoc (c.ofConv (Multiplicative.ofAdd k) : ℂ), ← Complex.exp_add]
      congr 2; push_cast; ring)
  have hint_zero : (∫ θ in -Real.pi..Real.pi,
      fourierEval θ c * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) = 0 := by
    simp_rw [hc, zero_mul, intervalIntegral.integral_zero]
  have hint_eval (k : ℤ) : (∫ θ in -Real.pi..Real.pi,
      (c.ofConv (Multiplicative.ofAdd k) : ℂ) *
        Complex.exp (((k - n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
      if k = n then ((2 * Real.pi * c.ofConv (Multiplicative.ofAdd n) : ℝ) : ℂ) else 0 := by
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I (k - n)]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · rw [ite_eq_right (sub_ne_zero.mpr hkn), ite_eq_right hkn, mul_zero]
  have hsum := hdom.congr_fun fun k ↦ (hint_eval k).symm; rw [hint_zero] at hsum
  have hzero_c := (hsum.unique (hasSum_ite_eq n
    ((2 * Real.pi * c.ofConv (Multiplicative.ofAdd n) : ℝ) : ℂ))).symm
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have hval : c.ofConv (Multiplicative.ofAdd n) = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by
      simpa [Complex.ofReal_mul] using hzero_c)).resolve_left hpi)
  simpa using hval

theorem eq_of_fourierEval_eq {a b : ConvL1} (h : ∀ θ : ℝ, fourierEval θ a = fourierEval θ b) :
    a = b := fourierEval_injective (funext h)

end FourierEval

section PhillipsSubordination

/-- Phillips subordinated kernel $a_{t,\alpha} = \int_0^\infty f_{t,\alpha}(\lambda)
\exp(\lambda a)\,\mathrm{d}\lambda$ for $t > 0$, extended by $1 = \delta_0$ for $t \le 0$. -/
def subordKernel (a : ConvL1) (α t : ℝ) : ConvL1 :=
  if t ≤ 0 then 1 else ∫ lam in Set.Ioi 0, levyDensity α t lam • NormedSpace.exp (lam • a)

theorem subordKernel_of_nonpos (a : ConvL1) (α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    subordKernel a α t = 1 := by simp [subordKernel, ht]

@[simp] theorem subordKernel_zero (a : ConvL1) (α : ℝ) : subordKernel a α 0 = 1 :=
  subordKernel_of_nonpos a α le_rfl

theorem subordKernel_pos_eq (a : ConvL1) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    subordKernel a α t = ∫ lam in Set.Ioi 0, levyDensity α t lam • NormedSpace.exp (lam • a) := by
  simp [subordKernel, not_le.mpr ht]

private lemma continuous_exp_smul (a : ConvL1) :
    Continuous (fun lam : ℝ ↦ NormedSpace.exp (lam • a)) :=
  (continuous_iff_continuousAt.mpr fun x ↦
    (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt).comp
    (continuous_id.smul continuous_const)

private lemma fourierEval_exp_smul (a : ConvL1) (θ lam : ℝ) :
    fourierEval θ (NormedSpace.exp (lam • a)) = Complex.exp ((lam : ℂ) * fourierEval θ a) := by
  let +nondep : NormedAlgebra ℚ ConvL1 := .restrictScalars ℚ ℝ ConvL1
  have h := NormedSpace.map_exp (fourierEvalAlgHom θ) (fourierEvalCLM θ).continuous (lam • a)
  rw [fourierEvalAlgHom_apply, fourierEvalAlgHom_apply, fourierEval_smul, Complex.real_smul,
    ← Complex.exp_eq_exp_ℂ] at h
  exact h

private lemma fourierEval_re_nonpos_of_exp_bounded {a : ConvL1} {M : ℝ}
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) (θ : ℝ) :
    (fourierEval θ a).re ≤ 0 := by
  by_contra hgt; push Not at hgt
  obtain ⟨B, hB⟩ := ((Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_mul_const hgt)).eventually_gt_atTop M).exists_forall_of_atTop
  have h1 := hB (max B 0) (le_max_left B 0); dsimp only [Function.comp_apply, id_eq] at h1
  have hnorm_le : Real.exp (max B 0 * (fourierEval θ a).re) ≤ M := by
    have h2 := norm_fourierEval_le θ (NormedSpace.exp ((max B 0) • a))
    rw [fourierEval_exp_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h2
    exact h2.trans (hbd (max B 0) (le_max_right B 0))
  linarith

private lemma fourierEval_subordKernel {a : ConvL1} {α M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) {t : ℝ} (ht : 0 < t)
    (θ : ℝ) :
    fourierEval θ (subordKernel a α t) =
      Complex.exp (-((t : ℂ) * (-fourierEval θ a) ^ (α : ℂ))) := by
  have hre_neg : 0 ≤ (-fourierEval θ a).re := by
    rw [Complex.neg_re]; linarith [fourierEval_re_nonpos_of_exp_bounded hbd θ]
  rw [subordKernel_pos_eq a α ht, ← fourierEvalCLM_apply,
    ((fourierEvalCLM θ).integral_comp_comm
      (integrableOn_levyDensity_smul_exp_Ioi hα₀ hα₁ a hbd (t := t))).symm]
  have heq : (∫ lam in Set.Ioi 0, (fourierEvalCLM θ) (levyDensity α t lam •
      NormedSpace.exp (lam • a))) =
      ∫ lam in Set.Ioi 0, (levyDensity α t lam : ℂ) *
        Complex.exp (-((lam : ℂ) * (-fourierEval θ a))) :=
    setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by
      rw [map_smul, fourierEvalCLM_apply, fourierEval_exp_smul, Complex.real_smul]; congr 2; ring
  rw [heq]; exact complex_laplace_levyDensity hα₀ hα₁ ht hre_neg

/-- Semigroup multiplication law $a_{s + t,\alpha} = a_{s,\alpha} * a_{t,\alpha}$ for
$s, t \ge 0$ when $\exp(\lambda a)$ is uniformly bounded on $[0, \infty)$. -/
theorem subordKernel_add (a : ConvL1) {α M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    subordKernel a α (s + t) = subordKernel a α s * subordKernel a α t := by
  rcases hs.eq_or_lt with rfl | hs_pos; · simp
  rcases ht.eq_or_lt with rfl | ht_pos; · simp
  refine eq_of_fourierEval_eq fun θ ↦ ?_
  rw [fourierEval_mul, fourierEval_subordKernel hα₀ hα₁ hbd (add_pos hs_pos ht_pos) θ,
    fourierEval_subordKernel hα₀ hα₁ hbd hs_pos θ,
    fourierEval_subordKernel hα₀ hα₁ hbd ht_pos θ, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma ofReal_pos_mul_cpow' {c : ℝ} (hc : 0 < c) (z w : ℂ) (hz : z ≠ 0) :
    ((c : ℂ) * z) ^ w = (c : ℂ) ^ w * z ^ w := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc_ne hz), Complex.cpow_def_of_ne_zero hc_ne,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, ← add_mul]
  congr 2; apply Complex.ext
  · simp only [Complex.log_re, Complex.add_re, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc.le, Real.log_mul hc.ne' (norm_ne_zero_iff.mpr hz)]
  · simp only [Complex.log_im, Complex.add_im, Complex.arg_ofReal_of_nonneg hc.le, zero_add]
    rw [mul_comm, Complex.arg_mul_real hc z]

private lemma levyDensity_scale {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t) (lam : ℝ) :
    levyDensity α t lam = t ^ (-(1 / α)) * levyDensity α 1 (t ^ (-(1 / α)) * lam) := by
  let c : ℝ := t ^ (-(1 / α)); have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have htc : (t : ℂ) * (c : ℂ) ^ (α : ℂ) = 1 := by
    rw [← Complex.ofReal_cpow hc.le, ← Complex.ofReal_mul]; congr 1; dsimp only [c]
    rw [← Real.rpow_mul ht.le, show -(1 / α) * α = -1 by field_simp [hα₀.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
  have hbr1 := bromwichLevyIntegral_eq_levyDensity hα₀ hα₁ ht hc lam
  have hbr2 := bromwichLevyIntegral_eq_levyDensity hα₀ hα₁ one_pos one_pos (c * lam)
  rw [bromwichLevyIntegral_def] at hbr1 hbr2
  have hcomp := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (lam : ℂ) -
      (t : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ))) c
  rw [abs_of_pos (inv_pos.mpr hc)] at hcomp
  have harg (v : ℝ) : ((c : ℂ) + ((c * v : ℝ) : ℂ) * Complex.I) * (lam : ℂ) -
      (t : ℂ) * ((c : ℂ) + ((c * v : ℝ) : ℂ) * Complex.I) ^ (α : ℂ) =
      ((1 : ℂ) + (v : ℂ) * Complex.I) * ((c * lam : ℝ) : ℂ) -
        (1 : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (α : ℂ) := by
    have hz : (c : ℂ) + ((c * v : ℝ) : ℂ) * Complex.I =
        (c : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) := by push_cast; ring
    have hne : (1 : ℂ) + (v : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; norm_num at this
    rw [hz, ofReal_pos_mul_cpow' hc _ _ hne, ← mul_assoc (t : ℂ), htc, one_mul]; push_cast; ring
  have hint_eq : (∫ y : ℝ, Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (lam : ℂ) -
      (t : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ))) =
      c * ∫ v : ℝ, Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) * ((c * lam : ℝ) : ℂ) -
        (1 : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (α : ℂ)) := by
    have hmul := congrArg (c • ·) hcomp
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, Complex.real_smul] at hmul; rw [← hmul]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun v ↦ congrArg Complex.exp (harg v)))
  have hc_eq : (levyDensity α t lam : ℂ) = (c : ℂ) * (levyDensity α 1 (c * lam) : ℂ) := by
    rw [← hbr1, ← hbr2, hint_eq]; simp only [Complex.ofReal_one]; ring
  dsimp only [c] at hc_eq
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hc_eq)

/-- Strong continuity at $0^+$ of `subordKernel a α t`: $\lim_{t \to 0^+} a_{t,\alpha} = 1$. -/
theorem tendsto_subordKernel_zero_nhdsWithin (a : ConvL1) {α M : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) :
    Tendsto (fun t : ℝ ↦ subordKernel a α t) (𝓝[>] 0) (𝓝 1) := by
  have hrewrite : ∀ᶠ t : ℝ in 𝓝[>] 0, subordKernel a α t =
      ∫ s in Set.Ioi 0, levyDensity α 1 s • NormedSpace.exp ((t ^ (1 / α) * s) • a) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [subordKernel_pos_eq a α ht]; let c : ℝ := t ^ (-(1 / α))
    have hc : 0 < c := Real.rpow_pos_of_pos ht _
    have hcinv : c⁻¹ = t ^ (1 / α) := by dsimp only [c]; rw [← Real.rpow_neg ht.le, neg_neg]
    have h1 : (∫ lam in Set.Ioi 0, levyDensity α t lam • NormedSpace.exp (lam • a)) =
        c • ∫ lam in Set.Ioi 0, levyDensity α 1 (c * lam) • NormedSpace.exp (lam • a) := by
      rw [← integral_smul]; exact setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by
        rw [levyDensity_scale hα₀ hα₁ ht lam, smul_smul]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ ↦ levyDensity α 1 s • NormedSpace.exp ((c⁻¹ * s) • a)) 0 hc
    simp only [mul_zero] at hchg
    have hchg' := (setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]).trans hchg
    rw [h1, hchg', smul_smul, mul_inv_cancel₀ hc.ne', one_smul, hcinv]
  have hlim : Tendsto (fun t : ℝ ↦
      ∫ s in Set.Ioi 0, levyDensity α 1 s • NormedSpace.exp ((t ^ (1 / α) * s) • a))
      (𝓝[>] 0) (𝓝 (∫ s in Set.Ioi 0, levyDensity α 1 s • (1 : ConvL1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ levyDensity α 1 s * M)
      (Eventually.of_forall fun t ↦ ((continuous_levyDensity α 1).smul
        ((continuous_exp_smul a).comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      ?_ ((integrableOn_levyDensity α 1).mul_const M) ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [norm_smul, Real.norm_of_nonneg (levyDensity_nonneg α 1 s)]
      exact mul_le_mul_of_nonneg_left
        (hbd (t ^ (1 / α) * s) (mul_nonneg (Real.rpow_nonneg ht.le _) hs.le))
        (levyDensity_nonneg α 1 s)
    · filter_upwards with s
      have hrpow : Tendsto (fun t : ℝ ↦ t ^ (1 / α)) (𝓝[>] 0) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / α)).continuousAt (x := 0)
        simpa only [Real.zero_rpow (by positivity : (1 / α : ℝ) ≠ 0)] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      have hexp0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t ^ (1 / α) * s) • a))
          (𝓝[>] 0) (𝓝 (1 : ConvL1)) := by
        have hmul0 : Tendsto (fun t : ℝ ↦ t ^ (1 / α) * s) (𝓝[>] 0) (𝓝 0) := by
          simpa only [zero_mul] using hrpow.mul_const s
        have h0 := (continuous_exp_smul a).continuousAt (x := 0) |>.tendsto.comp hmul0
        simpa only [Function.comp_def, zero_smul, NormedSpace.exp_zero] using h0
      exact tendsto_const_nhds.smul hexp0
  have h1 : (∫ s in Set.Ioi 0, levyDensity α 1 s • (1 : ConvL1)) = 1 := by
    rw [integral_smul_const, integral_levyDensity_Ioi hα₀ hα₁ one_pos, one_smul]
  rw [h1] at hlim; exact hlim.congr' (hrewrite.mono fun _ h ↦ h.symm)

/-- The uniformly continuous Phillips subordination semigroup on `ConvL1` associated to a
uniformly bounded convolution generator `a : ConvL1` and exponent `0 < α < 1`. -/
def subordSemigroup (a : ConvL1) {α M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) :
    TauCeti.Semigroups.StronglyContinuousSemigroup ConvL1 where
  toFun t := ContinuousLinearMap.mul ℝ ConvL1 (subordKernel a α (t : ℝ))
  map_zero' := by ext x; simp
  map_add' s t := by
    ext x; simp only [NNReal.coe_add, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.comp_apply, subordKernel_add a hα₀ hα₁ hbd s.coe_nonneg t.coe_nonneg,
      mul_assoc]
  continuousAt_zero' x := by
    have hcont : ContinuousAt (fun t : ℝ≥0 ↦ subordKernel a α (t : ℝ)) 0 := by
      rw [ContinuousAt, NNReal.coe_zero, subordKernel_zero, Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_subordKernel_zero_nhdsWithin a hα₀ hα₁ hbd) ε hε
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ0, fun {t} ht ↦ ?_⟩
      rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
      · simp [← ht0, hε]
      · exact hδ ht_pos (by simpa [NNReal.dist_eq, Real.dist_eq] using ht)
    exact ((ContinuousLinearMap.mul ℝ ConvL1).flip x).continuous.continuousAt.comp hcont

@[simp] theorem subordSemigroup_apply (a : ConvL1) {α M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) (t : ℝ≥0) (x : ConvL1) :
    subordSemigroup a hα₀ hα₁ hbd t x = subordKernel a α (t : ℝ) * x := by rfl

@[simp] theorem subordSemigroup_realOperator_apply (a : ConvL1) {α M : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) (t : ℝ)
    (x : ConvL1) : (subordSemigroup a hα₀ hα₁ hbd).realOperator t x = subordKernel a α t * x := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, subordSemigroup_apply]
  rcases le_or_gt t 0 with ht | ht
  · rw [Real.toNNReal_of_nonpos ht, NNReal.coe_zero, subordKernel_zero,
      subordKernel_of_nonpos a α ht]
  · rw [Real.coe_toNNReal t ht.le]

theorem subordSemigroup_continuousAt_zero (a : ConvL1) {α M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) :
    ContinuousAt (fun t : ℝ≥0 ↦ subordSemigroup a hα₀ hα₁ hbd t) 0 := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_subordKernel_zero_nhdsWithin a hα₀ hα₁ hbd) ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ0, fun {t} ht ↦ ?_⟩; rw [dist_eq_norm]
  have hsub : subordSemigroup a hα₀ hα₁ hbd t - subordSemigroup a hα₀ hα₁ hbd 0 =
      ContinuousLinearMap.mul ℝ ConvL1 (subordKernel a α (t : ℝ) - 1) := by
    apply ContinuousLinearMap.ext; intro x
    change subordKernel a α (t : ℝ) * x - subordKernel a α ((0 : ℝ≥0) : ℝ) * x =
      (subordKernel a α (t : ℝ) - 1) * x; simp [sub_mul]
  rw [hsub]; refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ConvL1 _).trans_lt ?_
  rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
  · simp [← ht0, hε]
  · simpa [dist_eq_norm] using hδ ht_pos (by simpa [NNReal.dist_eq, Real.dist_eq] using ht)

theorem subordSemigroup_domain_eq_top (a : ConvL1) {α M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) :
    (subordSemigroup a hα₀ hα₁ hbd).domain = ⊤ :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.domain_eq_top_of_continuousAt_zero _
    (subordSemigroup_continuousAt_zero a hα₀ hα₁ hbd)

/-- The Phillips fractional generator $-(-a)^\alpha \in \ell^1(\mathbb{Z})$, defaulted to `0`
outside $0 < \alpha < 1$ or without uniform exponential bound. -/
def negFracKernel (a : ConvL1) (α : ℝ) : ConvL1 :=
  let +nondep := Classical.propDecidable
  if h : (0 < α ∧ α < 1) ∧ ∃ M : ℝ, ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M
  then (subordSemigroup a h.1.1 h.1.2 h.2.choose_spec).generator
    ⟨1, by rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
      subordSemigroup_domain_eq_top a h.1.1 h.1.2 h.2.choose_spec]; trivial⟩
  else 0

theorem tendsto_subordKernel_slope_zero {a : ConvL1} {α M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (subordKernel a α t - 1)) (𝓝[>] 0) (𝓝 (negFracKernel a α)) := by
  have hcond : (0 < α ∧ α < 1) ∧ ∃ M' : ℝ, ∀ lam : ℝ, 0 ≤ lam →
      ‖NormedSpace.exp (lam • a)‖ ≤ M' := ⟨⟨hα₀, hα₁⟩, M, hbd⟩
  rw [negFracKernel]; split_ifs with h
  · have htend := (subordSemigroup a h.1.1 h.1.2 h.2.choose_spec).generator_tendsto
      ⟨1, by rw [subordSemigroup_domain_eq_top]; trivial⟩
    refine htend.congr' (Eventually.of_forall fun t ↦ ?_); simp [one_div]
  · exact absurd hcond h

private def mulConvL1AlgHom : ConvL1 →ₐ[ℝ] (ConvL1 →L[ℝ] ConvL1) where
  toFun := ContinuousLinearMap.mul ℝ ConvL1
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]
  map_zero' := map_zero (ContinuousLinearMap.mul ℝ ConvL1)
  map_add' x y := map_add (ContinuousLinearMap.mul ℝ ConvL1) x y
  commutes' c := by ext x; simp [Algebra.algebraMap_eq_smul_one]

theorem subordKernel_eq_exp {a : ConvL1} {α M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    subordKernel a α t = NormedSpace.exp (t • negFracKernel a α) := by
  let S := subordSemigroup a hα₀ hα₁ hbd
  have hforall : ∀ x : ConvL1, Tendsto (fun u : ℝ ↦ (1 / u) • (S.realOperator u x - x))
      (𝓝[>] 0) (𝓝 (ContinuousLinearMap.mul ℝ ConvL1 (negFracKernel a α) x)) := fun x ↦ by
    have h1 := ((ContinuousLinearMap.mul ℝ ConvL1).flip x).continuous.continuousAt.tendsto.comp
      (tendsto_subordKernel_slope_zero hα₀ hα₁ hbd)
    refine h1.congr' (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', S]
    rw [subordSemigroup_realOperator_apply, one_div, smul_mul_assoc, sub_mul, one_mul]
  have hgen := (S.generator_eq_toPMap_top_of_forall_tendsto
    (ContinuousLinearMap.mul ℝ ConvL1 (negFracKernel a α)).toLinearMap hforall).2
  have hpt := congrArg (fun T : TauCeti.Semigroups.StronglyContinuousSemigroup ConvL1 ↦
    T.realOperator t 1)
    (TauCeti.Semigroups.StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq _ hgen)
  rw [subordSemigroup_realOperator_apply, mul_one,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg
      _ ht] at hpt
  let +nondep : NormedAlgebra ℚ ConvL1 := .restrictScalars ℚ ℝ ConvL1
  let +nondep : NormedAlgebra ℚ (ConvL1 →L[ℝ] ConvL1) := .restrictScalars ℚ ℝ (ConvL1 →L[ℝ] ConvL1)
  have hexp : ContinuousLinearMap.mul ℝ ConvL1 (NormedSpace.exp (t • negFracKernel a α)) =
      NormedSpace.exp (t • ContinuousLinearMap.mul ℝ ConvL1 (negFracKernel a α)) := by
    change mulConvL1AlgHom (NormedSpace.exp (t • negFracKernel a α)) =
      NormedSpace.exp (t • mulConvL1AlgHom (negFracKernel a α))
    rw [← map_smul mulConvL1AlgHom t (negFracKernel a α)]
    exact NormedSpace.map_exp mulConvL1AlgHom (ContinuousLinearMap.mul ℝ ConvL1).continuous
      (t • negFracKernel a α)
  rw [← hexp, ContinuousLinearMap.mul_apply', mul_one] at hpt; exact hpt

/-- **Fourier symbol of the Phillips fractional generator**:
$\widehat{-(-a)^\alpha}(\theta) = -(-\widehat{a}(\theta))^\alpha$. -/
theorem fourierEval_negFracKernel {a : ConvL1} {α M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) (θ : ℝ) :
    fourierEval θ (negFracKernel a α) = -(-fourierEval θ a) ^ (α : ℂ) := by
  have hlim1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (fourierEval θ (subordKernel a α t) - 1)) (𝓝[>] 0)
      (𝓝 (fourierEval θ (negFracKernel a α))) := by
    have h := (fourierEvalCLM θ).continuous.continuousAt.tendsto.comp
      (tendsto_subordKernel_slope_zero hα₀ hα₁ hbd)
    refine h.congr' (Eventually.of_forall fun t ↦ ?_); dsimp only [Function.comp_apply]
    rw [map_smul, map_sub, fourierEvalCLM_apply, fourierEvalCLM_apply, fourierEval_one]
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * (-fourierEval θ a) ^ (α : ℂ))))
      (-(-fourierEval θ a) ^ (α : ℂ)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) * (-fourierEval θ a) ^ (α : ℂ)))
        (-(-fourierEval θ a) ^ (α : ℂ)) 0 :=
      (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const
        ((-fourierEval θ a) ^ (α : ℂ))).neg).congr_deriv (by simp)
    simpa only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] using hlin.cexp
  have hlim2 : Tendsto (fun t : ℝ ↦ t⁻¹ • (fourierEval θ (subordKernel a α t) - 1)) (𝓝[>] 0)
      (𝓝 (-(-fourierEval θ a) ^ (α : ℂ))) := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp
      (hd.hasDerivWithinAt (s := Set.Ici 0))).mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi 0) ↦ ⟨hx.le, hx.ne'⟩)
    refine hslope.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [slope_def_module, sub_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      fourierEval_subordKernel hα₀ hα₁ hbd ht θ, Complex.real_smul]
  exact tendsto_nhds_unique hlim1 hlim2

/-- Phillips integral representation on $\ell^p(\mathbb{Z})$ ($1 \le p \le \infty$) for
$e^{t (-(-a)^\alpha)}$ at $t > 0$. -/
theorem exp_convOp_negFracKernel_eq_integral (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : ConvL1}
    {α M : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbd : ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    NormedSpace.exp (t • convOp p (negFracKernel a α)) =
      ∫ lam in Set.Ioi 0, levyDensity α t lam • NormedSpace.exp (lam • convOp p a) := by
  rw [← convOp_exp, ← subordKernel_eq_exp hα₀ hα₁ hbd ht.le, subordKernel_pos_eq a α ht]
  let L : ConvL1 →L[ℝ] (lpSeq p →L[ℝ] lpSeq p) :=
    { toLinearMap := (convOp p).toLinearMap, cont := continuous_convOp p }
  have hcomm := (L.integral_comp_comm
    (integrableOn_levyDensity_smul_exp_Ioi hα₀ hα₁ a hbd (t := t))).symm
  refine hcomm.trans (setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_)
  change convOp p (levyDensity α t lam • NormedSpace.exp (lam • a)) = _; rw [map_smul, convOp_exp]

private lemma markov_unif_bound {a : ConvL1}
    (ha : IsMarkovSemigroup Measure.count (convLpOneSemigroup a)) :
    ∀ lam : ℝ, 0 ≤ lam → ‖NormedSpace.exp (lam • a)‖ ≤ 1 := fun lam hlam ↦
  (((isMarkovSemigroup_convLpOneSemigroup_iff a).mp ha lam hlam).2).le

/-- If `convLpOneSemigroup a` is Markovian on $\ell^1(\mathbb{Z})$, then
`convLpOneSemigroup (negFracKernel a α)` is Markovian for every $\alpha \in (0, 1)$. -/
theorem isMarkovSemigroup_negFracKernel {a : ConvL1}
    (ha : IsMarkovSemigroup Measure.count (convLpOneSemigroup a))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup (negFracKernel a α)) := by
  have hbd := markov_unif_bound ha; rw [isMarkovSemigroup_convLpOneSemigroup_iff]; intro t ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine ⟨fun n ↦ ?_, by simp⟩
    rw [zero_smul, NormedSpace.exp_zero, ← deltaMass_zero_eq_one, ofConv_deltaMass_apply]
    split_ifs <;> norm_num
  have hexp_eq := subordKernel_eq_exp hα₀ hα₁ hbd ht_pos.le
  rw [subordKernel_pos_eq a α ht_pos] at hexp_eq
  have hint := integrableOn_levyDensity_smul_exp_Ioi hα₀ hα₁ a hbd (t := t)
  have hnn : ∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • negFracKernel a α)).ofConv
      (Multiplicative.ofAdd n) := fun n ↦ by
    let evalN : ConvL1 →L[ℝ] ℝ :=
      (lp.evalCLM ℝ (fun _ : Multiplicative ℤ ↦ ℝ) 1 (Multiplicative.ofAdd n)).comp
        (DiscreteConvolution.MonoidLpOneAlgebra.linearIsometryEquiv ℝ
          (Multiplicative ℤ)).toContinuousLinearEquiv.toContinuousLinearMap
    rw [← hexp_eq]
    change 0 ≤ evalN (∫ lam in Set.Ioi 0, levyDensity α t lam • NormedSpace.exp (lam • a))
    rw [← evalN.integral_comp_comm hint]
    refine setIntegral_nonneg measurableSet_Ioi fun lam hlam ↦ ?_; rw [map_smul]
    exact smul_nonneg (levyDensity_nonneg α t lam)
      (((isMarkovSemigroup_convLpOneSemigroup_iff a).mp ha lam hlam.le).1 n)
  refine ⟨hnn, ?_⟩
  let sum0 : (lpSeq ∞ →L[ℝ] lpSeq ∞) →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ 0).comp (ContinuousLinearMap.apply ℝ (lpSeq ∞) lpConstOne)
  have hint_op : IntegrableOn (fun lam : ℝ ↦ levyDensity α t lam •
      NormedSpace.exp (lam • convOp ∞ a)) (Set.Ioi 0) := by
    let L : ConvL1 →L[ℝ] (lpSeq ∞ →L[ℝ] lpSeq ∞) :=
      { toLinearMap := (convOp ∞).toLinearMap, cont := continuous_convOp ∞ }
    refine (L.integrable_comp hint).congr (ae_of_all _ fun lam ↦ ?_)
    change convOp ∞ (levyDensity α t lam • NormedSpace.exp (lam • a)) = _; rw [map_smul, convOp_exp]
  have hsum_val : (NormedSpace.exp (t • convOp ∞ (negFracKernel a α)) lpConstOne) 0 = 1 := by
    have h1 := (sum0.integral_comp_comm hint_op).symm
    change sum0 (∫ lam in Set.Ioi 0, levyDensity α t lam • NormedSpace.exp (lam • convOp ∞ a)) =
      _ at h1
    rw [← exp_convOp_negFracKernel_eq_integral ∞ hα₀ hα₁ hbd ht_pos] at h1
    change (NormedSpace.exp (t • convOp ∞ (negFracKernel a α)) lpConstOne) 0 = _ at h1; rw [h1]
    have heq_int : (∫ lam in Set.Ioi 0, sum0 (levyDensity α t lam •
        NormedSpace.exp (lam • convOp ∞ a))) = ∫ lam in Set.Ioi 0, levyDensity α t lam :=
      setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ by
        rw [map_smul]
        change levyDensity α t lam • (NormedSpace.exp (lam • convOp ∞ a) lpConstOne) 0 = _
        rw [exp_convOp_lpConstOne ha hlam.le 0, lpConstOne_apply, smul_eq_mul, mul_one]
    rw [heq_int, integral_levyDensity_Ioi hα₀ hα₁ ht_pos]
  rw [← convOp_exp, convOp_lpConstOne] at hsum_val
  rw [← tsum_norm_ofConv_int (NormedSpace.exp (t • negFracKernel a α)),
    tsum_congr fun m ↦ Real.norm_of_nonneg (hnn m), hsum_val]

theorem exp_convOp_negFracKernel_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : ConvL1}
    (ha : IsMarkovSemigroup Measure.count (convLpOneSemigroup a)) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) {t : ℝ} (ht : 0 ≤ t) {f : lpSeq p} (hf : ∀ n : ℤ, 0 ≤ f n) (n : ℤ) :
    0 ≤ (NormedSpace.exp (t • convOp p (negFracKernel a α)) f) n :=
  exp_convOp_nonneg p (isMarkovSemigroup_negFracKernel ha hα₀ hα₁) ht hf n

theorem exp_convOp_negFracKernel_lpConstOne {a : ConvL1}
    (ha : IsMarkovSemigroup Measure.count (convLpOneSemigroup a)) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    (NormedSpace.exp (t • convOp ∞ (negFracKernel a α)) lpConstOne) n = lpConstOne n :=
  exp_convOp_lpConstOne (isMarkovSemigroup_negFracKernel ha hα₀ hα₁) ht n

/-! ### Base Markovian Convolution Semigroups and Fractional Identifications -/

private lemma tsum_exp_neg_mul_div_factorial (t : ℝ) :
    (∑' k : ℕ, Real.exp (-t) * (t ^ k / (k ! : ℝ))) = 1 := by
  have hexp := (by simpa only [Real.exp_eq_exp_ℝ] using
    NormedSpace.expSeries_div_hasSum_exp t : HasSum (fun k : ℕ ↦ t ^ k / (k ! : ℝ))
      (Real.exp t)).mul_left (Real.exp (-t))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hexp; exact hexp.tsum_eq

private lemma isMarkovSemigroup_of_bessel_even_or_all (a : ConvL1)
    (hnn : ∀ t : ℝ, 0 ≤ t → ∀ n : ℤ, 0 ≤ (NormedSpace.exp (t • a)).ofConv (Multiplicative.ofAdd n))
    (hsum1 : ∀ t : ℝ, 0 ≤ t →
      (∑' n : ℤ, (NormedSpace.exp (t • a)).ofConv (Multiplicative.ofAdd n)) = 1) :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup a) := by
  rw [isMarkovSemigroup_convLpOneSemigroup_iff]; intro t ht; refine ⟨hnn t ht, ?_⟩
  rw [← tsum_norm_ofConv_int (NormedSpace.exp (t • a)),
    tsum_congr fun n ↦ Real.norm_of_nonneg (hnn t ht n), hsum1 t ht]

/-- The discrete Laplacian $\Delta_d$ generates a Markovian semigroup on $\ell^1(\mathbb{Z})$. -/
theorem isMarkovSemigroup_deltaDiscKernel :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup deltaDiscKernel) := by
  refine isMarkovSemigroup_of_bessel_even_or_all _ (fun t ht n ↦ by
    rw [ofConv_exp_smul_deltaDiscKernel]
    exact mul_nonneg (Real.exp_pos _).le (besselI_int_nonneg n (by positivity))) (fun t _ ↦ ?_)
  simp_rw [ofConv_exp_smul_deltaDiscKernel]
  have hsum := (hasSum_besselI_int (2 * t)).mul_left (Real.exp (-2 * t))
  rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero] at hsum; exact hsum.tsum_eq

/-- The forward Euler operator $\Delta$ generates a Markovian semigroup on $\ell^1(\mathbb{Z})$. -/
theorem isMarkovSemigroup_fwdEulerKernel :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup fwdEulerKernel) := by
  refine isMarkovSemigroup_of_bessel_even_or_all _ (fun t ht n ↦ by
    rw [ofConv_exp_smul_fwdEulerKernel]; split_ifs <;> positivity) (fun t _ ↦ ?_)
  simp_rw [ofConv_exp_smul_fwdEulerKernel]
  have hinj : Function.Injective (fun k : ℕ ↦ -(k : ℤ)) := fun _ _ h ↦ by dsimp only at h; omega
  have hsupp : Function.support (fun n : ℤ ↦
      if n ≤ 0 then Real.exp (-t) * t ^ (-n).toNat / ((-n).toNat ! : ℝ) else 0) ⊆
      Set.range (fun k : ℕ ↦ -(k : ℤ)) := fun n hn ↦ by
    rw [Function.mem_support] at hn; by_contra hnr
    exact hn (ite_eq_right fun hle ↦ hnr ⟨(-n).toNat, by dsimp only; omega⟩)
  rw [← hinj.tsum_eq hsupp, ← tsum_exp_neg_mul_div_factorial t]; refine tsum_congr fun k ↦ ?_
  rw [ite_eq_left (by omega : -(k : ℤ) ≤ 0), show (- -(k : ℤ)).toNat = k by omega]; ring

/-- The negative backward Euler operator $-\nabla$ generates a Markovian semigroup on
$\ell^1(\mathbb{Z})$. -/
theorem isMarkovSemigroup_neg_bwdEulerKernel :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup (-bwdEulerKernel)) := by
  refine isMarkovSemigroup_of_bessel_even_or_all _ (fun t ht n ↦ by
    rw [ofConv_exp_smul_neg_bwdEulerKernel]; split_ifs <;> positivity) (fun t _ ↦ ?_)
  simp_rw [ofConv_exp_smul_neg_bwdEulerKernel]
  have hsupp : Function.support (fun n : ℤ ↦
      if 0 ≤ n then Real.exp (-t) * t ^ n.toNat / (n.toNat ! : ℝ) else 0) ⊆
      Set.range (fun k : ℕ ↦ (k : ℤ)) := fun n hn ↦ by
    rw [Function.mem_support] at hn; by_contra hnr
    exact hn (ite_eq_right fun hle ↦ hnr ⟨n.toNat, Int.toNat_of_nonneg hle⟩)
  rw [← Int.ofNat_injective.tsum_eq hsupp, ← tsum_exp_neg_mul_div_factorial t]
  refine tsum_congr fun k ↦ ?_
  simp only [Int.ofNat_eq_natCast, ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast]; ring

/-- The two-step discrete Laplacian $\Delta_{dd}$ generates a Markovian semigroup on
$\ell^1(\mathbb{Z})$. -/
theorem isMarkovSemigroup_deltaTwoStepKernel :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup deltaTwoStepKernel) := by
  refine isMarkovSemigroup_of_bessel_even_or_all _ (fun t ht n ↦ by
    rw [ofConv_exp_smul_deltaTwoStepKernel]; split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (besselI_int_nonneg (n / 2) (by positivity))
    · exact le_rfl) (fun t _ ↦ ?_)
  simp_rw [ofConv_exp_smul_deltaTwoStepKernel]
  have hinj : Function.Injective (fun k : ℤ ↦ 2 * k) := fun _ _ h ↦ by dsimp only at h; omega
  have hsupp : Function.support (fun n : ℤ ↦
      if Even n then Real.exp (-2 * t) * Real.besselI ((n / 2 : ℤ) : ℝ) (2 * t) else 0) ⊆
      Set.range (fun k : ℤ ↦ 2 * k) := fun n hn ↦ by
    rw [Function.mem_support] at hn; by_contra hnr
    exact hn (ite_eq_right fun ⟨k, hk⟩ ↦ hnr ⟨k, by dsimp only; omega⟩)
  rw [← hinj.tsum_eq hsupp]
  have hsum := (hasSum_besselI_int (2 * t)).mul_left (Real.exp (-2 * t))
  rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero] at hsum
  exact (hsum.congr_fun fun k ↦ by
    rw [ite_eq_left (even_two_mul k), show 2 * k / 2 = k by omega]).tsum_eq

private lemma fourierEval_of_periodic_conj (c : ConvL1) (g : ℝ → ℂ) (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg_conj : ∀ θ : ℝ, g (-θ) = starRingEnd ℂ (g θ))
    (hc_re : ∀ n : ℤ, c.ofConv (Multiplicative.ofAdd n) =
      (2 * Real.pi)⁻¹ * (∫ θ in -Real.pi..Real.pi,
        g θ * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))).re)
    (θ : ℝ) : fourierEval θ c = g θ := by
  let +nondep : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let G : C(AddCircle (2 * Real.pi), ℂ) := ⟨hg_per.lift, continuous_coinduced_dom.mpr hg_cont⟩
  have hcoeff (n : ℤ) : fourierCoeff G n = (c.ofConv (Multiplicative.ofAdd n) : ℂ) := by
    let F : ℝ → ℂ := fun t ↦ g t * Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I))
    have hF_conj (t : ℝ) : F (-t) = starRingEnd ℂ (F t) := by
      dsimp only [F]; rw [hg_conj t, map_mul, ← Complex.exp_conj]
      congr 2; simp [Complex.conj_ofReal]
    have hconj_int : starRingEnd ℂ (∫ t in -Real.pi..Real.pi, F t) =
        ∫ t in -Real.pi..Real.pi, F t := by
      have hneg := intervalIntegral.integral_comp_neg F (a := -Real.pi) (b := Real.pi)
      rw [neg_neg] at hneg
      rw [← intervalIntegral.intervalIntegral_conj (f := F) (a := -Real.pi) (b := Real.pi)
        (μ := volume)]
      exact (hneg.symm.trans (intervalIntegral.integral_congr fun t _ ↦ hF_conj t)).symm
    have him0 : (∫ t in -Real.pi..Real.pi, F t).im = 0 := by
      have him := congrArg Complex.im hconj_int; rw [Complex.conj_im] at him; linarith
    have hF_eq : ∫ t in -Real.pi..Real.pi, F t = ((∫ t in -Real.pi..Real.pi, F t).re : ℂ) :=
      Complex.ext rfl (by simpa using him0)
    rw [fourierCoeff_eq_intervalIntegral G n (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring, one_div, Complex.real_smul, Complex.ofReal_inv]
    have hint_eq : (∫ t in -Real.pi..Real.pi,
        fourier (T := 2 * Real.pi) (-n) (t : AddCircle (2 * Real.pi)) •
          G (t : AddCircle (2 * Real.pi))) = ∫ t in -Real.pi..Real.pi, F t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have he : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ) = -((n : ℂ) * (t : ℂ) * Complex.I) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        push_cast; field_simp
      change fourier (-n) (t : AddCircle (2 * Real.pi)) *
        hg_per.lift (t : AddCircle (2 * Real.pi)) = _
      rw [fourier_coe_apply, Function.Periodic.lift_coe, he, mul_comm]
    rw [hint_eq, hF_eq, hc_re n]; push_cast; ring
  have hsumm : Summable (fourierCoeff G) :=
    ((summable_ofConv_int c).hasSum.mapL Complex.ofRealCLM).summable.congr fun n ↦ (hcoeff n).symm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm (θ : AddCircle (2 * Real.pi))
  rw [show G (θ : AddCircle (2 * Real.pi)) = g θ from hg_per.lift_coe θ] at hpt
  rw [fourierEval_def]; refine (hpt.congr_fun fun n ↦ ?_).tsum_eq
  rw [hcoeff n, smul_eq_mul, fourier_coe_apply]; congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'; push_cast; field_simp

private lemma fourierEval_rpow_sinSq (c : ConvL1) {m α : ℝ} (hα₀ : 0 < α)
    (hper : ∀ t : ℝ, (Real.sin (m * (t + 2 * Real.pi))) ^ 2 = (Real.sin (m * t)) ^ 2)
    (hc_re : ∀ n : ℤ, c.ofConv (Multiplicative.ofAdd n) =
      (2 * Real.pi)⁻¹ * (∫ θ in -Real.pi..Real.pi,
        ((4 * (Real.sin (m * θ)) ^ 2 : ℝ) : ℂ) ^ (α : ℂ) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))).re)
    (θ : ℝ) : fourierEval θ c = ((4 * (Real.sin (m * θ)) ^ 2 : ℝ) : ℂ) ^ (α : ℂ) := by
  refine fourierEval_of_periodic_conj c
    (fun t : ℝ ↦ ((4 * (Real.sin (m * t)) ^ 2 : ℝ) : ℂ) ^ (α : ℂ)) ?_ ?_ ?_ hc_re θ
  · rw [show (fun t : ℝ ↦ ((4 * (Real.sin (m * t)) ^ 2 : ℝ) : ℂ) ^ (α : ℂ)) =
        fun t : ℝ ↦ (((4 * (Real.sin (m * t)) ^ 2) ^ α : ℝ) : ℂ) from
      funext fun t ↦ (Complex.ofReal_cpow (by positivity) α).symm]
    exact Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hα₀.le).comp (by fun_prop))
  · intro t; dsimp only; rw [hper t]
  · intro t; rw [mul_neg, Real.sin_neg, neg_sq, ← Complex.ofReal_cpow (by positivity),
      Complex.conj_ofReal]

private lemma fourierEval_one_sub_cexp_rpow (c : ConvL1) (s : ℤ) {α : ℝ} (hα₀ : 0 < α)
    (hc_re : ∀ n : ℤ, c.ofConv (Multiplicative.ofAdd n) =
      (2 * Real.pi)⁻¹ * (∫ θ in -Real.pi..Real.pi,
        (1 - Complex.exp ((s : ℂ) * (θ : ℂ) * Complex.I)) ^ (α : ℂ) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))).re)
    (θ : ℝ) :
    fourierEval θ c = (1 - Complex.exp ((s : ℂ) * (θ : ℂ) * Complex.I)) ^ (α : ℂ) := by
  have hre_nonneg (t : ℝ) : 0 ≤ (1 - Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I)).re := by
    rw [show (s : ℂ) * (t : ℂ) * Complex.I = (((s : ℝ) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    linarith [Real.cos_le_one ((s : ℝ) * t)]
  refine fourierEval_of_periodic_conj c
    (fun t : ℝ ↦ (1 - Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I)) ^ (α : ℂ)) ?_ ?_ ?_ hc_re θ
  · rw [continuous_iff_continuousAt]; intro t
    have hg : Continuous fun u : ℝ ↦ 1 - Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I) := by fun_prop
    exact ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (α : ℂ))
      (f := fun u : ℝ ↦ 1 - Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I))
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (hre_nonneg t))
        (by rw [Complex.ofReal_re]; exact hα₀)) hg.continuousAt
  · intro t; dsimp only
    rw [show (s : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (s : ℂ) * (t : ℂ) * Complex.I + (s : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  · intro t
    have harg : (1 - Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I)).arg ≠ Real.pi := by
      rw [ne_eq, Complex.arg_eq_pi_iff]; intro h; linarith [h.1, hre_nonneg t]
    have hconj := Complex.conj_cpow (1 - Complex.exp ((s : ℂ) * (t : ℂ) * Complex.I)) (α : ℂ) harg
    rw [Complex.conj_ofReal] at hconj
    rw [← hconj]; congr 1; simp [Complex.conj_ofReal, ← Complex.exp_conj]

/-- Fourier symbol $\widehat{K_d^\alpha}(\theta) = (4 \sin^2(\theta/2))^\alpha$. -/
theorem fourierEval_fracLapKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (θ : ℝ) :
    fourierEval θ (fracLapKernel α hα₀ hα₁) =
      ((4 * (Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ) ^ (α : ℂ) := by
  have h := fourierEval_rpow_sinSq (fracLapKernel α hα₀ hα₁) (m := 1 / 2) hα₀
    (fun t ↦ by
      rw [show (1 / 2 : ℝ) * (t + 2 * Real.pi) = 1 / 2 * t + Real.pi by ring,
        Real.sin_add_pi, neg_sq])
    (fun n ↦ by
      rw [ofConv_fracLapKernel, fracLapCoeff_eq_fourier_integral hα₀ hα₁ n]
      congr 2; exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [show (1 / 2 : ℝ) * t = t / 2 by ring]) θ
  simpa only [show (1 / 2 : ℝ) * θ = θ / 2 by ring] using h

/-- Fourier symbol $\widehat{K_+^\alpha}(\theta) = (1 - e^{\mathrm{i}\theta})^\alpha$. -/
theorem fourierEval_fracFwdEulerKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (θ : ℝ) :
    fourierEval θ (fracFwdEulerKernel α hα₀ hα₁) =
      (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (α : ℂ) := by
  have h := fourierEval_one_sub_cexp_rpow (fracFwdEulerKernel α hα₀ hα₁) 1 hα₀ (fun n ↦ by
    simp only [Int.cast_one, one_mul]
    rw [ofConv_fracFwdEulerKernel, fracFwdEulerCoeff_eq_fourier_integral hα₀ hα₁ n]) θ
  simpa only [Int.cast_one, one_mul] using h

/-- Fourier symbol $\widehat{K_-^\alpha}(\theta) = (1 - e^{-\mathrm{i}\theta})^\alpha$. -/
theorem fourierEval_fracBwdEulerKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (θ : ℝ) :
    fourierEval θ (fracBwdEulerKernel α hα₀ hα₁) =
      (1 - Complex.exp (-((θ : ℂ) * Complex.I))) ^ (α : ℂ) := by
  have h := fourierEval_one_sub_cexp_rpow (fracBwdEulerKernel α hα₀ hα₁) (-1) hα₀ (fun n ↦ by
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [ofConv_fracBwdEulerKernel, fracBwdEulerCoeff_eq_fourier_integral hα₀ hα₁ n]) θ
  simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] using h

/-- Fourier symbol $\widehat{K_{dd}^\alpha}(\theta) = (4 \sin^2 \theta)^\alpha$. -/
theorem fourierEval_fracTwoStepKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (θ : ℝ) :
    fourierEval θ (fracTwoStepKernel α hα₀ hα₁) =
      ((4 * (Real.sin θ) ^ 2 : ℝ) : ℂ) ^ (α : ℂ) := by
  have h := fourierEval_rpow_sinSq (fracTwoStepKernel α hα₀ hα₁) (m := 1) hα₀
    (fun t ↦ by simp only [one_mul, Real.sin_add_two_pi])
    (fun n ↦ by
      simp only [one_mul]
      rw [ofConv_fracTwoStepKernel, fracTwoStepCoeff_eq_fourier_integral hα₀ hα₁ n]) θ
  simpa only [one_mul] using h

private lemma fourierEval_lap_step_neg (k : ℤ) (θ : ℝ) :
    -(fourierEval θ (deltaMass (-k) - 2 • deltaMass 0 + deltaMass k)) =
      ((4 * (Real.sin ((k : ℝ) * θ / 2)) ^ 2 : ℝ) : ℂ) := by
  rw [fourierEval_add, fourierEval_sub, fourierEval_nsmul,
    fourierEval_deltaMass, fourierEval_deltaMass, fourierEval_deltaMass]
  have hcos : Complex.exp (((-k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      2 * ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
    have h1 : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
    have h2 : Complex.exp (((-k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp (((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
    rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have htrig : 1 - Real.cos ((k : ℝ) * θ) = 2 * (Real.sin ((k : ℝ) * θ / 2)) ^ 2 := by
    have hc := Real.cos_two_mul ((k : ℝ) * θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hc; linarith [Real.sin_sq_add_cos_sq ((k : ℝ) * θ / 2)]
  have hsub : -(Complex.exp (((-k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) -
      (2 : ℕ) • Complex.exp ((0 : ℤ) * (θ : ℂ) * Complex.I) +
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
      2 * (1 - ((Real.cos ((k : ℝ) * θ) : ℝ) : ℂ)) := by
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    linear_combination -hcos
  rw [hsub, ← Complex.ofReal_one, ← Complex.ofReal_sub, htrig]; push_cast; ring

theorem negFracKernel_deltaDiscKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    negFracKernel deltaDiscKernel α = -fracLapKernel α hα₀ hα₁ := by
  refine eq_of_fourierEval_eq fun θ ↦ ?_
  rw [fourierEval_negFracKernel hα₀ hα₁ (markov_unif_bound isMarkovSemigroup_deltaDiscKernel) θ,
    fourierEval_neg, fourierEval_fracLapKernel hα₀ hα₁ θ]
  congr 2; rw [deltaDiscKernel_def]; simpa using fourierEval_lap_step_neg 1 θ

theorem negFracKernel_fwdEulerKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    negFracKernel fwdEulerKernel α = -fracBwdEulerKernel α hα₀ hα₁ := by
  refine eq_of_fourierEval_eq fun θ ↦ ?_
  rw [fourierEval_negFracKernel hα₀ hα₁ (markov_unif_bound isMarkovSemigroup_fwdEulerKernel) θ,
    fourierEval_neg, fourierEval_fracBwdEulerKernel hα₀ hα₁ θ]
  congr 2; rw [fwdEulerKernel_def, fourierEval_sub, fourierEval_deltaMass, fourierEval_deltaMass]
  simp [neg_sub]

theorem negFracKernel_neg_bwdEulerKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    negFracKernel (-bwdEulerKernel) α = -fracFwdEulerKernel α hα₀ hα₁ := by
  refine eq_of_fourierEval_eq fun θ ↦ ?_
  rw [fourierEval_negFracKernel hα₀ hα₁
      (markov_unif_bound isMarkovSemigroup_neg_bwdEulerKernel) θ,
    fourierEval_neg θ bwdEulerKernel, fourierEval_neg θ (fracFwdEulerKernel α hα₀ hα₁),
    fourierEval_fracFwdEulerKernel hα₀ hα₁ θ]
  congr 2; rw [bwdEulerKernel_def, fourierEval_sub, fourierEval_deltaMass, fourierEval_deltaMass]
  simp

theorem negFracKernel_deltaTwoStepKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    negFracKernel deltaTwoStepKernel α = -fracTwoStepKernel α hα₀ hα₁ := by
  refine eq_of_fourierEval_eq fun θ ↦ ?_
  rw [fourierEval_negFracKernel hα₀ hα₁
      (markov_unif_bound isMarkovSemigroup_deltaTwoStepKernel) θ,
    fourierEval_neg, fourierEval_fracTwoStepKernel hα₀ hα₁ θ]
  congr 2; rw [deltaTwoStepKernel_def]
  have h := fourierEval_lap_step_neg 2 θ; simpa [show ((2 : ℤ) : ℝ) * θ / 2 = θ by norm_num] using h

/-- $-(-\Delta_d)^\alpha$ generates a Markovian semigroup on $\ell^1(\mathbb{Z})$. -/
theorem isMarkovSemigroup_neg_fracLapKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup (-fracLapKernel α hα₀ hα₁)) :=
  negFracKernel_deltaDiscKernel hα₀ hα₁ ▸
    isMarkovSemigroup_negFracKernel isMarkovSemigroup_deltaDiscKernel hα₀ hα₁

/-- $-(-\Delta)^\alpha$ (`-fracBwdEulerKernel α`) generates a Markovian semigroup on
$\ell^1(\mathbb{Z})$. -/
theorem isMarkovSemigroup_neg_fracBwdEulerKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup (-fracBwdEulerKernel α hα₀ hα₁)) :=
  negFracKernel_fwdEulerKernel hα₀ hα₁ ▸
    isMarkovSemigroup_negFracKernel isMarkovSemigroup_fwdEulerKernel hα₀ hα₁

/-- $-\nabla^\alpha$ (`-fracFwdEulerKernel α`) generates a Markovian semigroup on
$\ell^1(\mathbb{Z})$. -/
theorem isMarkovSemigroup_neg_fracFwdEulerKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup (-fracFwdEulerKernel α hα₀ hα₁)) :=
  negFracKernel_neg_bwdEulerKernel hα₀ hα₁ ▸
    isMarkovSemigroup_negFracKernel isMarkovSemigroup_neg_bwdEulerKernel hα₀ hα₁

/-- $-(-\Delta_{dd})^\alpha$ generates a Markovian semigroup on $\ell^1(\mathbb{Z})$. -/
theorem isMarkovSemigroup_neg_fracTwoStepKernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup (-fracTwoStepKernel α hα₀ hα₁)) :=
  negFracKernel_deltaTwoStepKernel hα₀ hα₁ ▸
    isMarkovSemigroup_negFracKernel isMarkovSemigroup_deltaTwoStepKernel hα₀ hα₁

end PhillipsSubordination

end Papers.arxiv_2207_14110
