module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Hu, Ruoyu Wang, Wei Li, Wang Miao,
   "Semiparametric Efficient Fusion of Individual Data and Summary Statistics", arXiv:2210.00200
   (v7), https://arxiv.org/abs/2210.00200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import Papers.arxiv_2210_00200.ClassicSemiparametric

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Covariance
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Gaussian Fusion Central Limit Theorems, Tightness, and Independence Tools

Probability-space limit theorems supporting `arXiv:2210.00200v7`:
1. **Independent Products and Gaussian Convolutions**: `tendstoInDistribution_prodMk_of_indepFun`,
   `tendstoInDistribution_add_multivariateGaussian_of_indepFun`, and
   `tendstoInDistribution_convolution_joint_gaussian` (joint Gaussian independence via
   `HasGaussianLaw.indepFun_of_covariance_inner`).
2. **Varying-Space i.i.d. Empirical CLT**: `tendstoInDistribution_sqrt_n_internalInfluenceSum` and
   `IsAsymptoticallyLinearInternal.tendstoInDistribution_of_iid` via `MultivariateDelta`
   Lindeberg–Feller.
3. **Stochastic Boundedness (`O_p(1)`) and Gaussian Anti-Concentration**:
   `eventually_measureReal_norm_ge_lt_of_tendstoInDistribution` and
   `tendsto_measureReal_coord_eq_zero_of_tendstoInDistribution_gaussian`.
4. **Multi-Source Independent Gaussian Stacking**:
   `tendstoInDistribution_sigma_multivariateGaussian_of_iIndepFun`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_00200

/-! ### 1. Independent Products, Gaussian Sums, and Joint Convolution Decomposition -/
section IndepGaussianTools

/-- Commutativity of convolution for probability measures on a second-countable Hilbert space. -/
theorem measure_conv_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.conv ν = ν.conv μ := by
  apply Measure.ext_of_charFun; ext t
  rw [charFun_conv, charFun_conv, mul_comm]

/-- Independent sequences converging in distribution converge jointly in `WithLp 2 (E × F)`. -/
theorem tendstoInDistribution_prodMk_toLp_of_indepFun
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {X : (n : ℕ) → Ω n → E} {Y : (n : ℕ) → Ω n → F}
    {μX : Measure E} [IsProbabilityMeasure μX] {μY : Measure F} [IsProbabilityMeasure μY]
    (hX : TendstoInDistribution X atTop (id : E → E) ℙn μX)
    (hY : TendstoInDistribution Y atTop (id : F → F) ℙn μY)
    (hIndep : ∀ n, IndepFun (X n) (Y n) (ℙn n)) :
    TendstoInDistribution (fun n ω ↦ toLp 2 (X n ω, Y n ω)) atTop
      (id : WithLp 2 (E × F) → WithLp 2 (E × F)) ℙn ((μX.prod μY).map (toLp 2)) := by
  have : FiniteDimensional ℝ (WithLp 2 (E × F)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toLinearEquiv.finiteDimensional
  have htoLp_meas : Measurable (WithLp.toLp 2 : E × F → WithLp 2 (E × F)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.measurable
  have hXY_meas : ∀ n, AEMeasurable (fun ω ↦ toLp 2 (X n ω, Y n ω)) (ℙn n) := fun n ↦
    htoLp_meas.comp_aemeasurable ((hX.forall_aemeasurable n).prodMk (hY.forall_aemeasurable n))
  refine TendstoInDistribution.of_tendsto_charFun hXY_meas aemeasurable_id fun t ↦ ?_
  have h_lhs (n : ℕ) :
      charFun ((ℙn n).map (fun ω ↦ toLp 2 (X n ω, Y n ω))) t =
        charFun ((ℙn n).map (X n)) t.ofLp.1 * charFun ((ℙn n).map (Y n)) t.ofLp.2 :=
    (indepFun_iff_charFun_prod (hX.forall_aemeasurable n) (hY.forall_aemeasurable n)).mp
      (hIndep n) t
  have h_prod_ind : IndepFun (Prod.fst : E × F → E) (Prod.snd : E × F → F) (μX.prod μY) :=
    indepFun_prod measurable_id measurable_id
  have h_rhs :
      charFun (((μX.prod μY).map (toLp 2)).map (id : WithLp 2 (E × F) → WithLp 2 (E × F))) t =
        charFun (μX.map id) t.ofLp.1 * charFun (μY.map id) t.ofLp.2 := by
    rw [Measure.map_id, Measure.map_id]
    have h_char := (indepFun_iff_charFun_prod
      (X := (Prod.fst : E × F → E)) (Y := (Prod.snd : E × F → F))
      measurable_fst.aemeasurable measurable_snd.aemeasurable).mp h_prod_ind t
    simpa [Measure.map_fst_prod, Measure.map_snd_prod] using h_char
  simp_rw [h_lhs, h_rhs]
  exact (hX.tendsto_charFun t.ofLp.1).mul (hY.tendsto_charFun t.ofLp.2)

/-- Independent sequences converging in distribution converge jointly on `E × F`. -/
theorem tendstoInDistribution_prodMk_of_indepFun
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {X : (n : ℕ) → Ω n → E} {Y : (n : ℕ) → Ω n → F}
    {μX : Measure E} [IsProbabilityMeasure μX] {μY : Measure F} [IsProbabilityMeasure μY]
    (hX : TendstoInDistribution X atTop (id : E → E) ℙn μX)
    (hY : TendstoInDistribution Y atTop (id : F → F) ℙn μY)
    (hIndep : ∀ n, IndepFun (X n) (Y n) (ℙn n)) :
    TendstoInDistribution (fun n ω ↦ (X n ω, Y n ω)) atTop (id : E × F → E × F) ℙn
      (μX.prod μY) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap
  have hcomp := (tendstoInDistribution_prodMk_toLp_of_indepFun hX hY hIndep).continuous_comp
    L.continuous
  have htoLp_meas : Measurable (WithLp.toLp 2 : E × F → WithLp 2 (E × F)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.measurable
  have hL_id : L ∘ (WithLp.toLp 2 : E × F → WithLp 2 (E × F)) = id := funext fun _ ↦ rfl
  have hmap : ((μX.prod μY).map (toLp 2)).map L = (μX.prod μY).map id := by
    rw [Measure.map_map L.continuous.measurable htoLp_meas, hL_id]
  have hpm : (⟨((μX.prod μY).map (toLp 2)).map L, inferInstance⟩ : ProbabilityMeasure (E × F)) =
      ⟨(μX.prod μY).map id, inferInstance⟩ := ProbabilityMeasure.toMeasure_injective hmap
  refine ⟨fun n ↦ (hX.forall_aemeasurable n).prodMk (hY.forall_aemeasurable n), aemeasurable_id,
    ?_⟩
  exact hpm ▸ hcomp.tendsto

/-- Sum of independent sequences converging in distribution converges to the convolution law. -/
theorem tendstoInDistribution_add_of_indepFun
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {X Y : (n : ℕ) → Ω n → E}
    {μX μY : Measure E} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hX : TendstoInDistribution X atTop (id : E → E) ℙn μX)
    (hY : TendstoInDistribution Y atTop (id : E → E) ℙn μY)
    (hIndep : ∀ n, IndepFun (X n) (Y n) (ℙn n)) :
    TendstoInDistribution (fun n ω ↦ X n ω + Y n ω) atTop (id : E → E) ℙn (μX.conv μY) := by
  have hpair := (tendstoInDistribution_prodMk_of_indepFun hX hY hIndep).continuous_comp
    (continuous_add (M := E))
  have hmap : (μX.prod μY).map (fun p : E × E ↦ p.1 + p.2) = (μX.conv μY).map id := by
    rw [Measure.map_id]; rfl
  have hpm : (⟨(μX.prod μY).map (fun p : E × E ↦ p.1 + p.2), inferInstance⟩ :
      ProbabilityMeasure E) = ⟨(μX.conv μY).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨fun n ↦ (hX.forall_aemeasurable n).add (hY.forall_aemeasurable n), aemeasurable_id,
    hpm ▸ hpair.tendsto⟩

/-- Sum of independent multivariate Gaussian sequences converges to the sum Gaussian law. -/
theorem tendstoInDistribution_add_multivariateGaussian_of_indepFun
    {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {X Y : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {μ₁ μ₂ : EuclideanSpace ℝ I} {S₁ S₂ : Matrix I I ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hX : TendstoInDistribution X atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian μ₁ S₁))
    (hY : TendstoInDistribution Y atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian μ₂ S₂))
    (hIndep : ∀ n, IndepFun (X n) (Y n) (ℙn n)) :
    TendstoInDistribution (fun n ω ↦ X n ω + Y n ω) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian (μ₁ + μ₂) (S₁ + S₂)) := by
  simpa only [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian μ₁ μ₂ hS₁ hS₂]
    using tendstoInDistribution_add_of_indepFun hX hY hIndep

/-- Linear transformation of a multivariate Gaussian sequence converges to the mapped Gaussian. -/
theorem tendstoInDistribution_toEuclideanLin_multivariateGaussian
    {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ K}
    {μ : EuclideanSpace ℝ K} {S : Matrix K K ℝ} (hS : S.PosSemidef) (M : Matrix I K ℝ)
    (hX : TendstoInDistribution X atTop (id : EuclideanSpace ℝ K → EuclideanSpace ℝ K) ℙn
      (multivariateGaussian μ S)) :
    TendstoInDistribution (fun n ω ↦ M.toEuclideanLin (X n ω)) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian (M.toEuclideanLin μ) (M * S * Mᵀ)) := by
  let L := M.toEuclideanLin.toContinuousLinearMap
  have hcomp := hX.continuous_comp L.continuous
  have hmap : (multivariateGaussian μ S).map (fun x ↦ L x) =
      multivariateGaussian (M.toEuclideanLin μ) (M * S * Mᵀ) := by
    simpa [L] using TauCeti.Probability.map_affine_multivariateGaussian μ hS M 0
  have hpm : (⟨(multivariateGaussian μ S).map (fun x ↦ L x), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ I)) =
      ⟨(multivariateGaussian (M.toEuclideanLin μ) (M * S * Mᵀ)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap.trans Measure.map_id.symm)
  exact ⟨hcomp.forall_aemeasurable, aemeasurable_id, hpm ▸ hcomp.tendsto⟩

/-- Linear combination of two independent multivariate Gaussian sequences converges to a
multivariate Gaussian with mapped means and summed congruent covariances. -/
theorem tendstoInDistribution_matrix_add_of_indepFun
    {I K₁ K₂ : Type*} [Fintype I] [DecidableEq I] [Fintype K₁] [DecidableEq K₁]
    [Fintype K₂] [DecidableEq K₂]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ K₁} {Y : (n : ℕ) → Ω n → EuclideanSpace ℝ K₂}
    {μ₁ : EuclideanSpace ℝ K₁} {μ₂ : EuclideanSpace ℝ K₂}
    {S₁ : Matrix K₁ K₁ ℝ} {S₂ : Matrix K₂ K₂ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (M₁ : Matrix I K₁ ℝ) (M₂ : Matrix I K₂ ℝ)
    (hX : TendstoInDistribution X atTop (id : EuclideanSpace ℝ K₁ → EuclideanSpace ℝ K₁) ℙn
      (multivariateGaussian μ₁ S₁))
    (hY : TendstoInDistribution Y atTop (id : EuclideanSpace ℝ K₂ → EuclideanSpace ℝ K₂) ℙn
      (multivariateGaussian μ₂ S₂))
    (hIndep : ∀ n, IndepFun (X n) (Y n) (ℙn n)) :
    TendstoInDistribution (fun n ω ↦ M₁.toEuclideanLin (X n ω) + M₂.toEuclideanLin (Y n ω)) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian (M₁.toEuclideanLin μ₁ + M₂.toEuclideanLin μ₂)
        (M₁ * S₁ * M₁ᵀ + M₂ * S₂ * M₂ᵀ)) := by
  have hX' := tendstoInDistribution_toEuclideanLin_multivariateGaussian hS₁ M₁ hX
  have hY' := tendstoInDistribution_toEuclideanLin_multivariateGaussian hS₂ M₂ hY
  have hIndep' (n : ℕ) :
      IndepFun (fun ω ↦ M₁.toEuclideanLin (X n ω)) (fun ω ↦ M₂.toEuclideanLin (Y n ω)) (ℙn n) :=
    (hIndep n).comp M₁.toEuclideanLin.toContinuousLinearMap.continuous.measurable
      M₂.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  exact tendstoInDistribution_add_multivariateGaussian_of_indepFun
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₁.mul_mul_conjTranspose_same M₁)
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₂.mul_mul_conjTranspose_same M₂)
    hX' hY' hIndep'

/-- **Joint Gaussian Convolution Engine (Theorem 1 core)**: given a stacked internal sequence
`A_B : (n : ℕ) → Ω n → EuclideanSpace ℝ (I ⊕ I)` converging to `N(0, S_AB)`, an independent
external sequence `U : (n : ℕ) → Ω n → EuclideanSpace ℝ J` converging to `N(0, S_U)`, and matrices
`M_A, M_B : Matrix I J ℝ` satisfying the zero cross-covariance condition
`S_AB_{inl,inr} + M_A * S_U * M_Bᵀ = 0`, the pair `(A_seq, B_seq)` converges jointly in
distribution to independent components `ν_Δ × N(0, B_mat)` and their sum converges to
`(N(0, B_mat)).conv ν_Δ`. -/
theorem tendstoInDistribution_convolution_joint_gaussian
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {A_B : (n : ℕ) → Ω n → EuclideanSpace ℝ (I ⊕ I)}
    {U : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S_AB : Matrix (I ⊕ I) (I ⊕ I) ℝ} {S_U : Matrix J J ℝ}
    (hS_AB : S_AB.PosSemidef) (hS_U : S_U.PosSemidef)
    (hAB : TendstoInDistribution A_B atTop
      (id : EuclideanSpace ℝ (I ⊕ I) → EuclideanSpace ℝ (I ⊕ I)) ℙn (multivariateGaussian 0 S_AB))
    (hU : TendstoInDistribution U atTop (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn
      (multivariateGaussian 0 S_U))
    (hIndep : ∀ n, IndepFun (A_B n) (U n) (ℙn n))
    (M_A M_B : Matrix I J ℝ)
    (h_cross : (Matrix.of fun i₁ i₂ ↦ S_AB (Sum.inl i₁) (Sum.inr i₂)) + M_A * S_U * M_Bᵀ = 0) :
    let P_L : Matrix I (I ⊕ I) ℝ := Matrix.of fun i k ↦ match k with
      | Sum.inl i' => if i = i' then 1 else 0
      | Sum.inr _ => 0
    let P_R : Matrix I (I ⊕ I) ℝ := Matrix.of fun i k ↦ match k with
      | Sum.inl _ => 0
      | Sum.inr i' => if i = i' then 1 else 0
    let S_AA_eff := (Matrix.of fun i₁ i₂ ↦ S_AB (Sum.inl i₁) (Sum.inl i₂)) + M_A * S_U * M_Aᵀ
    let B_mat := (Matrix.of fun i₁ i₂ ↦ S_AB (Sum.inr i₁) (Sum.inr i₂)) + M_B * S_U * M_Bᵀ
    let ν_Δ := multivariateGaussian 0 S_AA_eff
    let A_seq := fun n ω ↦ P_L.toEuclideanLin (A_B n ω) + M_A.toEuclideanLin (U n ω)
    let B_seq := fun n ω ↦ P_R.toEuclideanLin (A_B n ω) + M_B.toEuclideanLin (U n ω)
    TendstoInDistribution (fun n ω ↦ (A_seq n ω, B_seq n ω)) atTop
        (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I → EuclideanSpace ℝ I × EuclideanSpace ℝ I)
        ℙn (ν_Δ.prod (multivariateGaussian 0 B_mat)) ∧
      TendstoInDistribution (fun n ω ↦ A_seq n ω + B_seq n ω) atTop
        (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
        ((multivariateGaussian 0 B_mat).conv ν_Δ) := by
  intro P_L P_R S_AA_eff B_mat ν_Δ A_seq B_seq
  let μ_prod : Measure (EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J) :=
    (multivariateGaussian 0 S_AB).prod (multivariateGaussian 0 S_U)
  let Δ₀ : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I :=
    P_L.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _) +
      M_A.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)
  let S₀ : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I :=
    P_R.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _) +
      M_B.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)
  let Φ : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J →L[ℝ]
      EuclideanSpace ℝ I × EuclideanSpace ℝ I := Δ₀.prod S₀
  have hPair_conv := (tendstoInDistribution_prodMk_of_indepFun hAB hU hIndep).continuous_comp
    Φ.continuous
  have h_fst_gauss : HasGaussianLaw (Prod.fst :
      EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J → EuclideanSpace ℝ (I ⊕ I)) μ_prod :=
    { aemeasurable := measurable_fst.aemeasurable
      isGaussian_map := by rw [Measure.map_fst_prod, measure_univ, one_smul]; infer_instance }
  have h_snd_gauss : HasGaussianLaw (Prod.snd :
      EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J → EuclideanSpace ℝ J) μ_prod :=
    { aemeasurable := measurable_snd.aemeasurable
      isGaussian_map := by rw [Measure.map_snd_prod, measure_univ, one_smul]; infer_instance }
  have h_prod_indep : IndepFun (Prod.fst :
      EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J → EuclideanSpace ℝ (I ⊕ I)) Prod.snd μ_prod :=
    indepFun_prod measurable_id measurable_id
  have h_id_gauss : HasGaussianLaw (id :
      EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J →
      EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J) μ_prod :=
    h_prod_indep.hasGaussianLaw h_fst_gauss h_snd_gauss
  have hΦ_gauss : HasGaussianLaw (fun p ↦ (Δ₀ p, S₀ p)) μ_prod := h_id_gauss.map Φ
  have h_cov_zero (x y : EuclideanSpace ℝ I) :
      cov[fun p ↦ ⟪x, Δ₀ p⟫, fun p ↦ ⟪y, S₀ p⟫; μ_prod] = 0 := by
    have h1 : MemLp (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
        ⟪x, P_L.toEuclideanLin p.1⟫) 2 μ_prod := by
      have h1_aux := ((innerSL ℝ x).comp (P_L.toEuclideanLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ _ _))).comp_memLp' h_id_gauss.memLp_two
      simpa only [Function.comp_id, Function.comp_def, id_eq, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.coe_fst', LinearMap.coe_toContinuousLinearMap',
        innerSL_apply_apply] using h1_aux
    have h2 : MemLp (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
        ⟪x, M_A.toEuclideanLin p.2⟫) 2 μ_prod := by
      have h2_aux := ((innerSL ℝ x).comp (M_A.toEuclideanLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ _ _))).comp_memLp' h_id_gauss.memLp_two
      simpa only [Function.comp_id, Function.comp_def, id_eq, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.coe_snd', LinearMap.coe_toContinuousLinearMap',
        innerSL_apply_apply] using h2_aux
    have h3 : MemLp (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
        ⟪y, P_R.toEuclideanLin p.1⟫) 2 μ_prod := by
      have h3_aux := ((innerSL ℝ y).comp (P_R.toEuclideanLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ _ _))).comp_memLp' h_id_gauss.memLp_two
      simpa only [Function.comp_id, Function.comp_def, id_eq, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.coe_fst', LinearMap.coe_toContinuousLinearMap',
        innerSL_apply_apply] using h3_aux
    have h4 : MemLp (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
        ⟪y, M_B.toEuclideanLin p.2⟫) 2 μ_prod := by
      have h4_aux := ((innerSL ℝ y).comp (M_B.toEuclideanLin.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ _ _))).comp_memLp' h_id_gauss.memLp_two
      simpa only [Function.comp_id, Function.comp_def, id_eq, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.coe_snd', LinearMap.coe_toContinuousLinearMap',
        innerSL_apply_apply] using h4_aux
    have hΔ_fun : (fun p ↦ ⟪x, Δ₀ p⟫) =
        (fun p ↦ ⟪x, P_L.toEuclideanLin p.1⟫) + (fun p ↦ ⟪x, M_A.toEuclideanLin p.2⟫) := by
      ext p; simp [Δ₀, inner_add_right]
    have hS_fun : (fun p ↦ ⟪y, S₀ p⟫) =
        (fun p ↦ ⟪y, P_R.toEuclideanLin p.1⟫) + (fun p ↦ ⟪y, M_B.toEuclideanLin p.2⟫) := by
      ext p; simp [S₀, inner_add_right]
    have hf14 : Measurable (fun z : EuclideanSpace ℝ (I ⊕ I) ↦ ⟪x, P_L.toEuclideanLin z⟫) := by
      fun_prop
    have hg14 : Measurable (fun u : EuclideanSpace ℝ J ↦ ⟪y, M_B.toEuclideanLin u⟫) := by
      fun_prop
    have h_ind_14 : IndepFun (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
        ⟪x, P_L.toEuclideanLin p.1⟫) (fun p ↦ ⟪y, M_B.toEuclideanLin p.2⟫) μ_prod :=
      h_prod_indep.comp hf14 hg14
    have hf23 : Measurable (fun u : EuclideanSpace ℝ J ↦ ⟪x, M_A.toEuclideanLin u⟫) := by
      fun_prop
    have hg23 : Measurable (fun z : EuclideanSpace ℝ (I ⊕ I) ↦ ⟪y, P_R.toEuclideanLin z⟫) := by
      fun_prop
    have h_ind_23 : IndepFun (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
        ⟪x, M_A.toEuclideanLin p.2⟫) (fun p ↦ ⟪y, P_R.toEuclideanLin p.1⟫) μ_prod :=
      h_prod_indep.symm.comp hf23 hg23
    have h_13 : cov[fun p ↦ ⟪x, P_L.toEuclideanLin p.1⟫,
        fun p ↦ ⟪y, P_R.toEuclideanLin p.1⟫; μ_prod] =
        ∑ i₁ : I, ∑ i₂ : I, x.ofLp i₁ * y.ofLp i₂ * S_AB (Sum.inl i₁) (Sum.inr i₂) := by
      have hm1 : (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
          ⟪x, P_L.toEuclideanLin p.1⟫) =
          (fun z : EuclideanSpace ℝ (I ⊕ I) ↦ ⟪P_Lᵀ.toEuclideanLin x, z⟫) ∘ Prod.fst := by
        ext p; simp [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
          Matrix.mulVec, dotProduct, Finset.mul_sum, P_L]
      have hm2 : (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
          ⟪y, P_R.toEuclideanLin p.1⟫) =
          (fun z : EuclideanSpace ℝ (I ⊕ I) ↦ ⟪P_Rᵀ.toEuclideanLin y, z⟫) ∘ Prod.fst := by
        ext p; simp [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
          Matrix.mulVec, dotProduct, Finset.mul_sum, P_R]
      have h_id_AB : MemLp (id : EuclideanSpace ℝ (I ⊕ I) → EuclideanSpace ℝ (I ⊕ I)) 2
          (multivariateGaussian 0 S_AB) := by
        have h_fst_map : μ_prod.map Prod.fst = multivariateGaussian 0 S_AB := by
          rw [Measure.map_fst_prod, measure_univ, one_smul]
        rw [← h_fst_map]
        exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr
          h_fst_gauss.memLp_two
      rw [hm1, hm2, ← covariance_map (by fun_prop) (by fun_prop) measurable_fst.aemeasurable,
        Measure.map_fst_prod, measure_univ, one_smul,
        ← covarianceBilin_apply_eq_cov h_id_AB,
        covarianceBilin_multivariateGaussian hS_AB]
      have hL_eval (k : I ⊕ I) : (P_Lᵀ.toEuclideanLin x).ofLp k =
          match k with | Sum.inl i₁ => x.ofLp i₁ | Sum.inr _ => 0 := by
        rcases k with i₁ | i₁ <;> simp [P_L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have hR_eval (k : I ⊕ I) : (P_Rᵀ.toEuclideanLin y).ofLp k =
          match k with | Sum.inl _ => 0 | Sum.inr i₂ => y.ofLp i₂ := by
        rcases k with i₂ | i₂ <;> simp [P_R, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, hL_eval, hR_eval,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
    have h_24 : cov[fun p ↦ ⟪x, M_A.toEuclideanLin p.2⟫,
        fun p ↦ ⟪y, M_B.toEuclideanLin p.2⟫; μ_prod] =
        x.ofLp ⬝ᵥ (M_A * S_U * M_Bᵀ) *ᵥ y.ofLp := by
      have hm1 : (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
          ⟪x, M_A.toEuclideanLin p.2⟫) =
          (fun u : EuclideanSpace ℝ J ↦ ⟪M_Aᵀ.toEuclideanLin x, u⟫) ∘ Prod.snd := by
        ext p
        simp only [Function.comp_apply, Matrix.toLpLin_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hm2 : (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
          ⟪y, M_B.toEuclideanLin p.2⟫) =
          (fun u : EuclideanSpace ℝ J ↦ ⟪M_Bᵀ.toEuclideanLin y, u⟫) ∘ Prod.snd := by
        ext p
        simp only [Function.comp_apply, Matrix.toLpLin_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h_id_U : MemLp (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) 2
          (multivariateGaussian 0 S_U) := by
        have h_snd_map : μ_prod.map Prod.snd = multivariateGaussian 0 S_U := by
          rw [Measure.map_snd_prod, measure_univ, one_smul]
        rw [← h_snd_map]
        exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr
          h_snd_gauss.memLp_two
      rw [hm1, hm2, ← covariance_map (by fun_prop) (by fun_prop) measurable_snd.aemeasurable,
        Measure.map_snd_prod, measure_univ, one_smul,
        ← covarianceBilin_apply_eq_cov h_id_U,
        covarianceBilin_multivariateGaussian hS_U, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
      dsimp only
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      calc ∑ j₁ : J, ∑ j₂ : J, ∑ i₂ : I, ∑ i₁ : I,
            M_A i₁ j₁ * x.ofLp i₁ * (S_U j₁ j₂ * (M_B i₂ j₂ * y.ofLp i₂))
          = ∑ j₁ : J, ∑ j₂ : J, ∑ i₁ : I, ∑ i₂ : I,
            M_A i₁ j₁ * x.ofLp i₁ * (S_U j₁ j₂ * (M_B i₂ j₂ * y.ofLp i₂)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j₁ : J, ∑ i₁ : I, ∑ j₂ : J, ∑ i₂ : I,
            M_A i₁ j₁ * x.ofLp i₁ * (S_U j₁ j₂ * (M_B i₂ j₂ * y.ofLp i₂)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, ∑ i₂ : I,
            M_A i₁ j₁ * x.ofLp i₁ * (S_U j₁ j₂ * (M_B i₂ j₂ * y.ofLp i₂)) := Finset.sum_comm
        _ = ∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, ∑ i₂ : I,
            x.ofLp i₁ * (M_A i₁ j₁ * S_U j₁ j₂ * M_B i₂ j₂ * y.ofLp i₂) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
            x.ofLp i₁ * (M_A i₁ j₁ * S_U j₁ j₂ * M_B i₂ j₂ * y.ofLp i₂) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J,
            x.ofLp i₁ * (M_A i₁ j₁ * S_U j₁ j₂ * M_B i₂ j₂ * y.ofLp i₂) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i₁ : I, ∑ i₂ : I, ∑ j₂ : J, ∑ j₁ : J,
            x.ofLp i₁ * (M_A i₁ j₁ * S_U j₁ j₂ * M_B i₂ j₂ * y.ofLp i₂) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hΔ_fun, hS_fun, covariance_add_left h1 h2 (h3.add h4), covariance_add_right h1 h3 h4,
      covariance_add_right h2 h3 h4, h_ind_14.covariance_eq_zero h1 h4,
      h_ind_23.covariance_eq_zero h2 h3, add_zero, zero_add, h_13, h_24]
    have h0 := congrArg (fun M : Matrix I I ℝ ↦ x.ofLp ⬝ᵥ M *ᵥ y.ofLp) h_cross
    simp only [Matrix.zero_mulVec, dotProduct_zero, Matrix.add_mulVec, dotProduct_add] at h0
    rw [← h0]; congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h_ΔS_indep : IndepFun Δ₀ S₀ μ_prod := hΦ_gauss.indepFun_of_covariance_inner h_cov_zero
  have hPL_cov : P_L * S_AB * P_Lᵀ = Matrix.of fun i₁ i₂ ↦ S_AB (Sum.inl i₁) (Sum.inl i₂) := by
    ext i₁ i₂
    simp [P_L, Matrix.mul_apply, Fintype.sum_sum_type]
  have hPR_cov : P_R * S_AB * P_Rᵀ = Matrix.of fun i₁ i₂ ↦ S_AB (Sum.inr i₁) (Sum.inr i₂) := by
    ext i₁ i₂
    simp [P_R, Matrix.mul_apply, Fintype.sum_sum_type]
  have h_Δ_law :
      μ_prod.map Δ₀ = multivariateGaussian 0 (P_L * S_AB * P_Lᵀ + M_A * S_U * M_Aᵀ) := by
    have hadd : μ_prod.map Δ₀ = ((multivariateGaussian 0 S_AB).map P_L.toEuclideanLin).conv
        ((multivariateGaussian 0 S_U).map M_A.toEuclideanLin) := by
      have hind_sub : IndepFun (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
          P_L.toEuclideanLin p.1) (fun p ↦ M_A.toEuclideanLin p.2) μ_prod :=
        h_prod_indep.comp P_L.toEuclideanLin.toContinuousLinearMap.measurable
          M_A.toEuclideanLin.toContinuousLinearMap.measurable
      have hmap_L := hind_sub.map_add_eq_map_conv_map₀
        (P_L.toEuclideanLin.toContinuousLinearMap.measurable.comp measurable_fst).aemeasurable
        (M_A.toEuclideanLin.toContinuousLinearMap.measurable.comp measurable_snd).aemeasurable
      have hΔ_eq : (⇑Δ₀ : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J → EuclideanSpace ℝ I) =
          (fun p ↦ P_L.toEuclideanLin p.1) + (fun p ↦ M_A.toEuclideanLin p.2) := rfl
      rw [hΔ_eq]
      refine hmap_L.trans ?_
      congr 1
      · change Measure.map (⇑P_L.toEuclideanLin.toContinuousLinearMap ∘ Prod.fst) μ_prod = _
        rw [← Measure.map_map P_L.toEuclideanLin.toContinuousLinearMap.measurable
          measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]; rfl
      · change Measure.map (⇑M_A.toEuclideanLin.toContinuousLinearMap ∘ Prod.snd) μ_prod = _
        rw [← Measure.map_map M_A.toEuclideanLin.toContinuousLinearMap.measurable
          measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]; rfl
    rw [hadd]
    have hm1 := TauCeti.Probability.map_affine_multivariateGaussian 0 hS_AB P_L 0
    have hm2 := TauCeti.Probability.map_affine_multivariateGaussian 0 hS_U M_A 0
    simp only [map_zero, add_zero] at hm1 hm2
    rw [hm1, hm2, TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_AB.mul_mul_conjTranspose_same P_L)
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_U.mul_mul_conjTranspose_same M_A),
      add_zero]
  have h_S_law :
      μ_prod.map S₀ = multivariateGaussian 0 (P_R * S_AB * P_Rᵀ + M_B * S_U * M_Bᵀ) := by
    have hadd : μ_prod.map S₀ = ((multivariateGaussian 0 S_AB).map P_R.toEuclideanLin).conv
        ((multivariateGaussian 0 S_U).map M_B.toEuclideanLin) := by
      have hind_sub : IndepFun (fun p : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J ↦
          P_R.toEuclideanLin p.1) (fun p ↦ M_B.toEuclideanLin p.2) μ_prod :=
        h_prod_indep.comp P_R.toEuclideanLin.toContinuousLinearMap.measurable
          M_B.toEuclideanLin.toContinuousLinearMap.measurable
      have hmap_R := hind_sub.map_add_eq_map_conv_map₀
        (P_R.toEuclideanLin.toContinuousLinearMap.measurable.comp measurable_fst).aemeasurable
        (M_B.toEuclideanLin.toContinuousLinearMap.measurable.comp measurable_snd).aemeasurable
      have hS_eq : (⇑S₀ : EuclideanSpace ℝ (I ⊕ I) × EuclideanSpace ℝ J → EuclideanSpace ℝ I) =
          (fun p ↦ P_R.toEuclideanLin p.1) + (fun p ↦ M_B.toEuclideanLin p.2) := rfl
      rw [hS_eq]
      refine hmap_R.trans ?_
      congr 1
      · change Measure.map (⇑P_R.toEuclideanLin.toContinuousLinearMap ∘ Prod.fst) μ_prod = _
        rw [← Measure.map_map P_R.toEuclideanLin.toContinuousLinearMap.measurable
          measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]; rfl
      · change Measure.map (⇑M_B.toEuclideanLin.toContinuousLinearMap ∘ Prod.snd) μ_prod = _
        rw [← Measure.map_map M_B.toEuclideanLin.toContinuousLinearMap.measurable
          measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]; rfl
    rw [hadd]
    have hm1 := TauCeti.Probability.map_affine_multivariateGaussian 0 hS_AB P_R 0
    have hm2 := TauCeti.Probability.map_affine_multivariateGaussian 0 hS_U M_B 0
    simp only [map_zero, add_zero] at hm1 hm2
    rw [hm1, hm2, TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_AB.mul_mul_conjTranspose_same P_R)
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_U.mul_mul_conjTranspose_same M_B),
      add_zero]
  have h_prod_law : μ_prod.map (fun p ↦ (Δ₀ p, S₀ p)) =
      ν_Δ.prod (multivariateGaussian 0 B_mat) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map Δ₀.measurable.aemeasurable
      S₀.measurable.aemeasurable).mp h_ΔS_indep, h_Δ_law, h_S_law, hPL_cov, hPR_cov]
  have h_pair_dist : TendstoInDistribution (fun n ω ↦ (A_seq n ω, B_seq n ω)) atTop
      (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I → EuclideanSpace ℝ I × EuclideanSpace ℝ I)
      ℙn (ν_Δ.prod (multivariateGaussian 0 B_mat)) := by
    have hpm : (⟨μ_prod.map (fun p ↦ Φ p), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ I × EuclideanSpace ℝ I)) =
        ⟨(ν_Δ.prod (multivariateGaussian 0 B_mat)).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (h_prod_law.trans Measure.map_id.symm)
    refine ⟨hPair_conv.forall_aemeasurable, aemeasurable_id, ?_⟩
    exact hpm ▸ hPair_conv.tendsto
  refine ⟨h_pair_dist, ?_⟩
  have hsum_comp := h_pair_dist.continuous_comp (continuous_add (M := EuclideanSpace ℝ I))
  have hmap_conv : (ν_Δ.prod (multivariateGaussian 0 B_mat)).map (fun p ↦ p.1 + p.2) =
      ((multivariateGaussian 0 B_mat).conv ν_Δ).map id := by
    rw [← Measure.conv, measure_conv_comm, Measure.map_id]
  have hpm_sum : (⟨(ν_Δ.prod (multivariateGaussian 0 B_mat)).map (fun p ↦ p.1 + p.2),
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ I)) =
      ⟨((multivariateGaussian 0 B_mat).conv ν_Δ).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap_conv
  exact ⟨hsum_comp.forall_aemeasurable, aemeasurable_id, hpm_sum ▸ hsum_comp.tendsto⟩

end IndepGaussianTools

/-! ### 2. Varying-Space Multivariate i.i.d. Empirical CLT -/
section EmpiricalIIDCLT

/-- **Varying-Space i.i.d. Multivariate CLT** for `ClassicSemiparametric.internalInfluenceSum`. -/
theorem tendstoInDistribution_sqrt_n_internalInfluenceSum
    {𝒵 I : Type*} [MeasurableSpace 𝒵] [Fintype I] [DecidableEq I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {Z : (n : ℕ) → Fin n → Ω n → 𝒵}
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ Z n k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (Z n k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (Z n k) = P₀)
    {φ : I → Lp ℝ 2 P₀} (hφ : ∀ i, φ i ∈ zeroMeanL2 P₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • internalInfluenceSum Z φ n ω) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (l2CovMatrix P₀ φ)) := by
  let f : 𝒵 → EuclideanSpace ℝ I := fun z ↦ toLp 2 fun i ↦ φ i z
  have hf_meas : Measurable f := (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (Lp.stronglyMeasurable (φ i)).measurable)
  have hf_Lp : MemLp f 2 P₀ := by
    refine (memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable).mpr ?_
    have h_norm_sq : (fun z ↦ ‖f z‖ ^ 2) = fun z ↦ ∑ i : I, (φ i z) ^ 2 := by
      ext z; simp [f, PiLp.norm_sq_eq_of_L2]
    rw [h_norm_sq]
    refine Finset.induction_on Finset.univ (integrable_zero _ _ _) fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    refine Integrable.add ?_ ih
    simpa [Real.norm_eq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (φ i))).mp (Lp.memLp (φ i))
  let X : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ I := fun n j ω ↦
    if hj : j < n then (√(n : ℝ))⁻¹ • f (Z n ⟨j, hj⟩ ω) else 0
  have hX_Lp (n : ℕ) {j : ℕ} (hj : j < n) : MemLp (X n j) 2 (ℙn n) := by
    have h_eq : X n j = (fun v ↦ (√(n : ℝ))⁻¹ • v) ∘ f ∘ Z n ⟨j, hj⟩ := by
      ext ω; simp [X, hj]
    rw [h_eq]
    have hf_sub : MemLp (f ∘ Z n ⟨j, hj⟩) 2 (ℙn n) := by
      refine (memLp_map_measure_iff hf_meas.aestronglyMeasurable (hZ_meas n ⟨j, hj⟩)).mp ?_
      rw [hZ_ident n ⟨j, hj⟩]; exact hf_Lp
    exact hf_sub.const_smul (√(n : ℝ))⁻¹
  have hX_indep (n : ℕ) : iIndepFun ((Finset.range n).restrict (X n)) (ℙn n) := by
    let g : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hg : Function.Injective g := fun a b hab ↦
      Subtype.ext (congrArg Fin.val hab)
    have h_sub := (hZ_indep n).precomp hg
    have h_fn :
        (fun j : Finset.range n ↦ (fun v ↦ (√(n : ℝ))⁻¹ • f v) ∘ Z n (g j)) =
          (Finset.range n).restrict (X n) := by
      funext j ω; simp [X, g, Finset.mem_range.mp j.2]
    rw [← h_fn]
    exact h_sub.comp (fun _ v ↦ (√(n : ℝ))⁻¹ • f v)
      (fun _ ↦ (measurable_const_smul _).comp hf_meas)
  have hf_mean : ∫ z, f z ∂P₀ = 0 := by
    apply (EuclideanSpace.equiv I ℝ).injective
    ext i
    let proj_i : EuclideanSpace ℝ I →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I ↦ ℝ) i
    change proj_i (∫ z, f z ∂P₀) = 0
    rw [← ContinuousLinearMap.integral_comp_comm (L := proj_i) (hf_Lp.integrable one_le_two)]
    exact mem_zeroMeanL2_iff.mp (hφ i)
  have hX_mean (n : ℕ) {j : ℕ} (hj : j < n) : ∫ ω, X n j ω ∂(ℙn n) = 0 := by
    have h_eq : X n j = ((fun v ↦ (√(n : ℝ))⁻¹ • v) ∘ f) ∘ Z n ⟨j, hj⟩ := by
      ext ω; simp [X, hj]
    rw [h_eq]
    change ∫ ω, ((fun v ↦ (√(n : ℝ))⁻¹ • v) ∘ f) (Z n ⟨j, hj⟩ ω) ∂(ℙn n) = 0
    rw [← integral_map (hZ_meas n ⟨j, hj⟩)
      ((measurable_const_smul _).comp hf_meas).aestronglyMeasurable, hZ_ident n ⟨j, hj⟩]
    change ∫ z, (√(n : ℝ))⁻¹ • f z ∂P₀ = 0
    rw [integral_smul, hf_mean, smul_zero]
  have hX_lind (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
        ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂(ℙn n)) atTop (𝓝 0) := by
    let F : ℕ → 𝒵 → ℝ := fun n z ↦
      Set.indicator {z : 𝒵 | ε * √(n : ℝ) < ‖f z‖} (fun z ↦ ‖f z‖ ^ 2) z
    have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) P₀ := by
      refine AEStronglyMeasurable.indicator ?_ ?_
      · exact (continuous_norm.measurable.comp hf_meas |>.pow_const 2).aestronglyMeasurable
      · exact measurableSet_lt measurable_const (continuous_norm.measurable.comp hf_meas)
    have h_bound_int : Integrable (fun z ↦ ‖f z‖ ^ 2) P₀ :=
      (memLp_two_iff_integrable_sq_norm hf_Lp.aestronglyMeasurable).mp hf_Lp
    have h_dom (n : ℕ) : ∀ᵐ z ∂P₀, ‖F n z‖ ≤ ‖f z‖ ^ 2 := ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
      by_cases hz : z ∈ {z : 𝒵 | ε * √(n : ℝ) < ‖f z‖} <;> simp [hz]
    have h_pw : ∀ᵐ z ∂P₀, Tendsto (fun n ↦ F n z) atTop (𝓝 0) := ae_of_all _ fun z ↦ by
      refine tendsto_const_nhds.congr' ?_
      have h_sqrt : Tendsto (fun n : ℕ ↦ ε * √(n : ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
      filter_upwards [h_sqrt.eventually_ge_atTop ‖f z‖] with n hn
      simp [F, not_lt.mpr hn]
    have h_int_lim := tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖ ^ 2)
      hF_meas h_bound_int h_dom h_pw
    simpa only [integral_zero] using h_int_lim.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hterm {j : ℕ} (hj : j < n) :
          ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂(ℙn n) = (n : ℝ)⁻¹ * ∫ z, F n z ∂P₀ := by
        have hset : {ω : Ω n | ε < ‖X n j ω‖} =
            (Z n ⟨j, hj⟩) ⁻¹' {z : 𝒵 | ε * √(n : ℝ) < ‖f z‖} := by
          ext ω
          simp only [X, hj, ↓reduceDIte, mem_ofPred_eq, Set.mem_preimage, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos hsqrt_pos, inv_mul_eq_div, lt_div_iff₀ hsqrt_pos]
        have hfn (ω : Ω n) : ‖X n j ω‖ ^ 2 = (n : ℝ)⁻¹ * ‖f (Z n ⟨j, hj⟩ ω)‖ ^ 2 := by
          simp [X, hj, norm_smul, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
        simp_rw [hfn, hset]
        rw [integral_const_mul]
        congr 1
        have hs_meas : MeasurableSet {z : 𝒵 | ε * √(n : ℝ) < ‖f z‖} :=
          measurableSet_lt measurable_const (continuous_norm.measurable.comp hf_meas)
        have hg_meas : AEStronglyMeasurable (fun z : 𝒵 ↦ ‖f z‖ ^ 2)
            ((ℙn n).map (Z n ⟨j, hj⟩)) :=
          (continuous_norm.measurable.comp hf_meas |>.pow_const 2).aestronglyMeasurable
        rw [← setIntegral_map hs_meas hg_meas (hZ_meas n ⟨j, hj⟩), hZ_ident n ⟨j, hj⟩,
          integral_indicator hs_meas]
      rw [Finset.sum_congr rfl fun j hj ↦ hterm (Finset.mem_range.mp hj), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul])
  have hX_cov (a b : I) :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, X n j ω a * X n j ω b ∂(ℙn n)) atTop
        (𝓝 (l2CovMatrix P₀ φ a b)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hterm {j : ℕ} (hj : j < n) :
        ∫ ω, X n j ω a * X n j ω b ∂(ℙn n) = (n : ℝ)⁻¹ * l2CovMatrix P₀ φ a b := by
      have hpt (ω : Ω n) : X n j ω a * X n j ω b =
          (n : ℝ)⁻¹ * (φ a (Z n ⟨j, hj⟩ ω) * φ b (Z n ⟨j, hj⟩ ω)) := by
        simp only [X, hj, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, f]
        have hsq : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
        linear_combination hsq * (φ a (Z n ⟨j, hj⟩ ω) * φ b (Z n ⟨j, hj⟩ ω))
      simp_rw [hpt, integral_const_mul]
      have hm : AEStronglyMeasurable (fun z ↦ φ a z * φ b z) P₀ :=
        ((Lp.stronglyMeasurable (φ a)).measurable.mul
          (Lp.stronglyMeasurable (φ b)).measurable).aestronglyMeasurable
      have hm_map : AEStronglyMeasurable (fun z ↦ φ a z * φ b z)
          ((ℙn n).map (Z n ⟨j, hj⟩)) := by
        rw [hZ_ident n ⟨j, hj⟩]; exact hm
      rw [← integral_map (hZ_meas n ⟨j, hj⟩) hm_map, hZ_ident n ⟨j, hj⟩,
        ← l2InnerMatrix_apply_eq_integral, l2CovMatrix_def]
    rw [Finset.sum_congr rfl fun j hj ↦ hterm (Finset.mem_range.mp hj), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hLindeberg := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (posSemidef_l2CovMatrix P₀ φ) (fun n _ hj ↦ hX_Lp n hj) hX_indep
    (fun n _ hj ↦ hX_mean n hj) hX_lind hX_cov (HasLaw.id (μ := multivariateGaussian 0
      (l2CovMatrix P₀ φ)))
  have h_eq : ∀ᶠ n in atTop,
      (fun ω ↦ ∑ j ∈ Finset.range n, X n j ω) =ᵐ[ℙn n]
        fun ω ↦ √(n : ℝ) • internalInfluenceSum Z φ n ω := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_sum_fin : ∑ j ∈ Finset.range n, X n j ω =
        (√(n : ℝ))⁻¹ • ∑ k : Fin n, f (Z n k ω) := by
      rw [Finset.sum_range]
      simp only [X, Fin.is_lt, ↓reduceDIte, Finset.smul_sum]
    have h_sqrt_inv : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      calc √(n : ℝ) * (n : ℝ)⁻¹
          = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = (√(n : ℝ) * (√(n : ℝ))⁻¹) * (√(n : ℝ))⁻¹ := by rw [mul_inv]; ring
        _ = (√(n : ℝ))⁻¹ := by rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]
    ext i
    simp only [h_sum_fin, PiLp.smul_apply, smul_eq_mul, internalInfluenceSum_apply, ← h_sqrt_inv]
    simp [f, mul_assoc]
  have h_meas_emp (n : ℕ) :
      AEMeasurable (fun ω ↦ √(n : ℝ) • internalInfluenceSum Z φ n ω) (ℙn n) := by
    refine (measurable_const_smul (√(n : ℝ))).comp_aemeasurable
      ((measurable_const_smul (n : ℝ)⁻¹).comp_aemeasurable ?_)
    exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      hf_meas.comp_aemeasurable (hZ_meas n k)
  exact hLindeberg.congr' h_meas_emp h_eq EventuallyEq.rfl

/-- Unconditional i.i.d. asymptotic normality for `IsAsymptoticallyLinearInternal` without an
external CLT hypothesis. -/
theorem IsAsymptoticallyLinearInternal.tendstoInDistribution_of_iid
    {𝒵 I : Type*} [MeasurableSpace 𝒵] [Fintype I] [DecidableEq I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {Z : (n : ℕ) → Fin n → Ω n → 𝒵}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {φ : I → Lp ℝ 2 P₀} (hAL : IsAsymptoticallyLinearInternal ℙn P₀ Z τ T φ)
    (hT : ∀ n, AEMeasurable (T n) (ℙn n))
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ Z n k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (Z n k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (Z n k) = P₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (l2CovMatrix P₀ φ)) :=
  hAL.tendstoInDistribution hT
    (tendstoInDistribution_sqrt_n_internalInfluenceSum hZ_indep hZ_meas hZ_ident hAL.1)

end EmpiricalIIDCLT

/-! ### 3. Tightness (`O_p(1)`), Gaussian Coordinate Anti-Concentration, and Products -/
section TightnessAndOp1

/-- **Prohorov tightness (`O_p(1)`) from convergence in distribution**. -/
theorem eventually_measureReal_norm_ge_lt_of_tendstoInDistribution
    {Ω' E : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z ℙn P') {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop, (ℙn n).real {ω | R ≤ ‖X n ω‖} < η := by
  have hZ : AEMeasurable Z P' := hXZ.aemeasurable_limit
  let μZ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  let C : ℕ → Set E := fun M ↦ {x : E | ((M : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun a b hab x hx ↦ by
    change ((a : ℝ) + 1) ≤ ‖x‖
    have hbx : ((b : ℝ) + 1) ≤ ‖x‖ := hx
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μZ : Measure E) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μZ : Measure E) _⟩
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.mpr (half_pos hη)
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds hη2)).exists
  let R : ℝ := (M : ℝ) + 1
  have hR1 : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg M)
  have hlimsup :
      (atTop.limsup fun n ↦ ((⟨(ℙn n).map (X n), inferInstance⟩ : ProbabilityMeasure E) :
        Measure E) (C M)) ≤ (μZ : Measure E) (C M) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hXZ.tendsto (hC_closed M)
  have hlt : (atTop.limsup fun n ↦ ((ℙn n).map (X n)) (C M)) < ENNReal.ofReal η :=
    hlimsup.trans_lt (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨R, hR1, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hi
  have hmap : ((ℙn n).map (X n)) (C M) = ℙn n {ω | R ≤ ‖X n ω‖} :=
    Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable n) (hC_closed M).measurableSet
  rw [measureReal_def, ← hmap]
  exact ENNReal.toReal_lt_of_lt_ofReal hi

/-- Sum of two tight sequences is tight (`O_p(1) + O_p(1) = O_p(1)`). -/
theorem eventually_measureReal_norm_ge_lt_add
    {E : Type*} [NormedAddCommGroup E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {X Y : (n : ℕ) → Ω n → E}
    (hX : ∀ η > 0, ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, (ℙn n).real {ω | R ≤ ‖X n ω‖} < η)
    (hY : ∀ η > 0, ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, (ℙn n).real {ω | R ≤ ‖Y n ω‖} < η)
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, (ℙn n).real {ω | R ≤ ‖X n ω + Y n ω‖} < η := by
  obtain ⟨R₁, hR₁, hev₁⟩ := hX (η / 2) (half_pos hη)
  obtain ⟨R₂, hR₂, hev₂⟩ := hY (η / 2) (half_pos hη)
  refine ⟨R₁ + R₂, add_pos hR₁ hR₂, ?_⟩
  filter_upwards [hev₁, hev₂] with n hn₁ hn₂
  have hsub : {ω : Ω n | R₁ + R₂ ≤ ‖X n ω + Y n ω‖} ⊆
      {ω : Ω n | R₁ ≤ ‖X n ω‖} ∪ {ω : Ω n | R₂ ≤ ‖Y n ω‖} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hlt
    linarith [norm_add_le (X n ω) (Y n ω), hlt.1, hlt.2, hω]
  exact ((measureReal_mono hsub).trans
    (measureReal_union_le {ω : Ω n | R₁ ≤ ‖X n ω‖} {ω : Ω n | R₂ ≤ ‖Y n ω‖})).trans_lt
    ((add_lt_add hn₁ hn₂).trans_eq (add_halves η))

/-- Deterministic vanishing scalar times tight sequence converges to zero in probability. -/
theorem tendsto_measureReal_norm_smul_ge_zero_of_tight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {c : ℕ → ℝ} {X : (n : ℕ) → Ω n → E}
    (hc : Tendsto c atTop (𝓝 0))
    (hX : ∀ η > 0, ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, (ℙn n).real {ω | R ≤ ‖X n ω‖} < η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖c n • X n ω‖}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, hR_pos, hev_R⟩ := hX η hη
  have hc_abs : Tendsto (fun n ↦ |c n|) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto 0).comp hc
    simpa only [Function.comp_def, abs_zero] using h
  have hc_ev := hc_abs.eventually (gt_mem_nhds (div_pos hε hR_pos))
  filter_upwards [hev_R, hc_ev] with n hn_R hn_c
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hn_R
  simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs] at hω ⊢
  by_contra! hlt
  have h1 : |c n| * ‖X n ω‖ ≤ |c n| * R := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
  have h2 : |c n| * R < ε := by rwa [lt_div_iff₀ hR_pos] at hn_c
  linarith

/-- Vanishing probability factor times tight vector sequence converges to zero in probability. -/
theorem tendsto_measureReal_norm_ge_zero_of_tendsto_mul_tight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {a : (n : ℕ) → Ω n → ℝ} {X : (n : ℕ) → Ω n → E}
    (ha : ∀ δ > 0, Tendsto (fun n ↦ (ℙn n).real {ω | δ ≤ |a n ω|}) atTop (𝓝 0))
    (hX : ∀ η > 0, ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, (ℙn n).real {ω | R ≤ ‖X n ω‖} < η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖a n ω • X n ω‖}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, hR_pos, hev_R⟩ := hX (η / 2) (half_pos hη)
  have ha_ev := (ha (ε / R) (div_pos hε hR_pos)).eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hev_R, ha_ev] with n hn_R hn_a
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω : Ω n | ε ≤ ‖a n ω • X n ω‖} ⊆
      {ω : Ω n | ε / R ≤ |a n ω|} ∪ {ω : Ω n | R ≤ ‖X n ω‖} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union, norm_smul, Real.norm_eq_abs] at hω ⊢
    by_contra! hlt
    have hmul := mul_lt_mul_of_nonneg hlt.1 hlt.2 (abs_nonneg _) (norm_nonneg _)
    rw [div_mul_cancel₀ _ hR_pos.ne'] at hmul
    linarith
  exact ((measureReal_mono hsub).trans
    (measureReal_union_le {ω : Ω n | ε / R ≤ |a n ω|} {ω : Ω n | R ≤ ‖X n ω‖})).trans_lt
    (by linarith)

/-- **Gaussian coordinate anti-concentration**: if `√n • (W_n - μ) →_d N(0, D)` with `μ_j = 0` and
`0 < D_{jj}`, then `(ℙn n).real {ω | (W n ω).ofLp j = 0} → 0`. -/
theorem tendsto_measureReal_coord_eq_zero_of_tendstoInDistribution_gaussian
    {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {W : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {μ : EuclideanSpace ℝ J} {D : Matrix J J ℝ}
    (hD : D.PosSemidef)
    (hW : TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ)) • (W n ω - μ)) atTop
      (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn (multivariateGaussian 0 D))
    {j : J} (hμj : μ.ofLp j = 0) (hDjj : 0 < D j j) :
    Tendsto (fun n ↦ (ℙn n).real {ω | (W n ω).ofLp j = 0}) atTop (𝓝 0) := by
  let proj_j : EuclideanSpace ℝ J → ℝ := fun x ↦ x.ofLp j
  have hproj_cont : Continuous proj_j :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ))
  have hcomp := hW.continuous_comp hproj_cont
  have hmp : MeasurePreserving proj_j (multivariateGaussian (0 : EuclideanSpace ℝ J) D)
      (gaussianReal 0 (D j j).toNNReal) := by
    simpa using measurePreserving_eval_multivariateGaussian (μ := 0) hD (i := j)
  let ν_lim : ProbabilityMeasure ℝ := ⟨gaussianReal 0 (D j j).toNNReal, inferInstance⟩
  have hv_ne : (D j j).toNNReal ≠ 0 :=
    NNReal.coe_ne_zero.mp ((Real.coe_toNNReal _ hDjj.le).symm ▸ hDjj.ne')
  have hnull : NullSingletonClass (ν_lim : Measure ℝ) := nullSingletonClass_gaussianReal hv_ne
  have hpm_eq : (⟨(multivariateGaussian 0 D).map (proj_j ∘ id), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ν_lim := ProbabilityMeasure.toMeasure_injective hmp.map_eq
  have htend := hpm_eq ▸ hcomp.tendsto
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hev⟩ := ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto
    htend hε
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hnpos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have h_meas_n : AEMeasurable (proj_j ∘ fun ω ↦ (√(n : ℝ)) • (W n ω - μ)) (ℙn n) :=
    hcomp.forall_aemeasurable n
  have hmap_le : (ℙn n).real {ω | (W n ω).ofLp j = 0} ≤
      ((ℙn n).map (proj_j ∘ fun ω ↦ (√(n : ℝ)) • (W n ω - μ))).real
        (Set.Icc (0 - η) (0 + η)) := by
    change ((ℙn n) {ω | (W n ω).ofLp j = 0}).toReal ≤
      ((ℙn n).map (proj_j ∘ fun ω ↦ (√(n : ℝ)) • (W n ω - μ)) (Set.Icc (0 - η) (0 + η))).toReal
    rw [Measure.map_apply_of_aemeasurable h_meas_n measurableSet_Icc]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq] at hω
    simp only [Function.comp_apply, Set.mem_preimage, Set.mem_Icc, proj_j,
      PiLp.smul_apply, PiLp.sub_apply, hω, hμj, sub_zero, zero_add, mul_zero, smul_eq_mul,
      zero_sub]
    exact ⟨neg_nonpos.mpr hη_pos.le, hη_pos.le⟩
  exact hmap_le.trans_lt (hn 0)

end TightnessAndOp1

/-! ### 4. Multi-Source Independent Multivariate Gaussian Stacking
(Theorem 4, `EFusion.tex:510–519`) -/
section MultiSourceStacking

/-- Independent external summary estimators on a finite index type `𝒮` satisfy joint convergence
in distribution on `EuclideanSpace ℝ (Σ s : 𝒮, J s)` to the block-diagonal Gaussian law. -/
theorem tendstoInDistribution_sigma_multivariateGaussian_of_iIndepFun
    {𝒮 : Type*} [Fintype 𝒮] [DecidableEq 𝒮]
    {J : 𝒮 → Type*} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {X : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s)}
    {S : (s : 𝒮) → Matrix (J s) (J s) ℝ}
    (hS : ∀ s, (S s).PosSemidef)
    (hX_indep : ∀ n, iIndepFun (X n) (ℙn n))
    (hX_dist : ∀ s, TendstoInDistribution (fun n ω ↦ X n s ω) atTop
      (id : EuclideanSpace ℝ (J s) → EuclideanSpace ℝ (J s)) ℙn (multivariateGaussian 0 (S s))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ toLp 2 (fun p : Σ s : 𝒮, J s ↦ (X n p.1 ω).ofLp p.2))
      atTop (id : EuclideanSpace ℝ (Σ s : 𝒮, J s) → EuclideanSpace ℝ (Σ s : 𝒮, J s)) ℙn
      (multivariateGaussian 0 (Matrix.blockDiagonal' S)) := by
  let _ : ∀ s, IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (J s)) (S s)) :=
    fun _ ↦ inferInstance
  let Y : (n : ℕ) → Ω n → PiLp 2 (fun s : 𝒮 ↦ EuclideanSpace ℝ (J s)) :=
    fun n ω ↦ toLp 2 (fun s ↦ X n s ω)
  have hY_meas (n : ℕ) : AEMeasurable (Y n) (ℙn n) :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun s ↦ (hX_dist s).forall_aemeasurable n)
  let μPi : Measure (PiLp 2 (fun s : 𝒮 ↦ EuclideanSpace ℝ (J s))) :=
    (Measure.pi fun s ↦ multivariateGaussian 0 (S s)).map (toLp 2)
  have hμPi_prob : IsProbabilityMeasure μPi :=
    ⟨by rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hY_conv : TendstoInDistribution Y atTop
      (id : PiLp 2 (fun s : 𝒮 ↦ EuclideanSpace ℝ (J s)) →
        PiLp 2 (fun s : 𝒮 ↦ EuclideanSpace ℝ (J s))) ℙn μPi := by
    refine TendstoInDistribution.of_tendsto_charFun hY_meas aemeasurable_id fun t ↦ ?_
    have h_lhs (n : ℕ) :
        charFun ((ℙn n).map (Y n)) t = ∏ s : 𝒮, charFun ((ℙn n).map (X n s)) (t.ofLp s) :=
      (iIndepFun_iff_charFun_pi fun s ↦ (hX_dist s).forall_aemeasurable n).mp (hX_indep n) t
    have h_rhs :
        charFun (μPi.map id) t =
          ∏ s : 𝒮, charFun ((multivariateGaussian 0 (S s)).map id) (t.ofLp s) := by
      rw [Measure.map_id]
      have h_id_pi : iIndepFun (fun s (x : (s : 𝒮) → EuclideanSpace ℝ (J s)) ↦ x s)
          (Measure.pi fun s ↦ multivariateGaussian 0 (S s)) :=
        iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
      have h_char := (iIndepFun_iff_charFun_pi fun s ↦
        (measurable_pi_apply s).aemeasurable).mp h_id_pi t
      have h_ev (s : 𝒮) : (Measure.pi fun s' ↦ multivariateGaussian 0 (S s')).map
          (fun x : (s' : 𝒮) → EuclideanSpace ℝ (J s') ↦ x s) =
          (multivariateGaussian 0 (S s)).map id := by
        rw [(measurePreserving_eval (fun s' ↦ multivariateGaussian 0 (S s')) s).map_eq,
          Measure.map_id]
      simpa [μPi, h_ev] using h_char
    simp_rw [h_lhs, h_rhs]
    refine Finset.induction_on (Finset.univ : Finset 𝒮) tendsto_const_nhds fun a s ha ih ↦ ?_
    simp_rw [Finset.prod_insert ha]
    exact ((hX_dist a).tendsto_charFun (t.ofLp a)).mul ih
  let e : PiLp 2 (fun s : 𝒮 ↦ EuclideanSpace ℝ (J s)) → EuclideanSpace ℝ (Σ s : 𝒮, J s) :=
    fun f ↦ toLp 2 fun p ↦ (f.ofLp p.1).ofLp p.2
  have he_cont : Continuous e := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun p ↦
    ((continuous_apply p.2).comp (PiLp.continuous_ofLp 2 _)).comp
      ((continuous_apply p.1).comp (PiLp.continuous_ofLp 2 _))
  have h_e_conv := hY_conv.continuous_comp he_cont
  have h_psd_blk : (Matrix.blockDiagonal' S).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext ⟨s₁, j₁⟩ ⟨s₂, j₂⟩; by_cases hs : s₁ = s₂
      · subst hs
        have h_herm : S s₁ j₂ j₁ = S s₁ j₁ j₂ := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hS s₁).isHermitian j₁) j₂
        simp [Matrix.conjTranspose_apply, Matrix.blockDiagonal'_apply, h_herm]
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hs,
          Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hs)]
    · simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_nonneg fun s₁ _ ↦ ?_
      have h_eq : ∑ j₁ : J s₁, ∑ s₂ : 𝒮, ∑ j₂ : J s₂,
          x ⟨s₁, j₁⟩ * (Matrix.blockDiagonal' S ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ * x ⟨s₂, j₂⟩) =
          (fun j ↦ x ⟨s₁, j⟩) ⬝ᵥ (S s₁).mulVec (fun j ↦ x ⟨s₁, j⟩) := by
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single s₁]
        · rw [Finset.sum_comm]; simp only [dotProduct, Matrix.mulVec,
            Matrix.blockDiagonal'_apply_eq, Finset.mul_sum]
          rw [Finset.sum_comm]
        · intro s₂ _ hs₂; refine Finset.sum_eq_zero fun j₂ _ ↦ Finset.sum_eq_zero fun j₁ _ ↦ ?_
          rw [Matrix.blockDiagonal'_apply_ne S j₂ j₁ hs₂.symm, zero_mul, mul_zero]
        · intro h1; exact False.elim (h1 (Finset.mem_univ s₁))
      rw [h_eq]; exact (hS s₁).dotProduct_mulVec_nonneg _
  have h_map_eq : μPi.map e = (multivariateGaussian 0 (Matrix.blockDiagonal' S)).map id := by
    apply Measure.ext_of_charFun; ext u
    rw [Measure.map_id, charFun_multivariateGaussian h_psd_blk u, inner_zero_right,
      Complex.ofReal_zero, zero_mul, zero_sub]
    have h_char_lhs : charFun (μPi.map e) u = charFun μPi
        (toLp 2 fun s ↦ toLp 2 fun j ↦ u.ofLp ⟨s, j⟩) := by
      have he_meas : Measurable e := he_cont.measurable
      have h1 : charFun (μPi.map e) u = ∫ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂(μPi.map e) :=
        charFun_apply u
      rw [h1, integral_map he_meas.aemeasurable (by fun_prop), charFun_apply]
      congr 1; ext f
      simp only [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        Fintype.sum_sigma]
      rfl
    have h_char_rhs :
        charFun μPi (toLp 2 fun s ↦ toLp 2 fun j ↦ u.ofLp ⟨s, j⟩) =
          ∏ s : 𝒮, charFun (multivariateGaussian 0 (S s)) (toLp 2 fun j ↦ u.ofLp ⟨s, j⟩) := by
      have h_id_pi : iIndepFun (fun s (x : (s : 𝒮) → EuclideanSpace ℝ (J s)) ↦ x s)
          (Measure.pi fun s ↦ multivariateGaussian 0 (S s)) :=
        iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
      have h_ch := (iIndepFun_iff_charFun_pi fun s ↦ (measurable_pi_apply s).aemeasurable).mp
        h_id_pi (toLp 2 fun s ↦ toLp 2 fun j ↦ u.ofLp ⟨s, j⟩)
      have h_ev (s : 𝒮) : (Measure.pi fun s' ↦ multivariateGaussian 0 (S s')).map
          (fun x : (s' : 𝒮) → EuclideanSpace ℝ (J s') ↦ x s) =
          multivariateGaussian 0 (S s) :=
        (measurePreserving_eval (fun s' ↦ multivariateGaussian 0 (S s')) s).map_eq
      simpa [μPi, h_ev] using h_ch
    rw [h_char_lhs, h_char_rhs]
    simp_rw [charFun_multivariateGaussian (hS _), inner_zero_right, Complex.ofReal_zero, zero_mul,
      zero_sub, ← Complex.exp_sum]
    congr 1
    have h_quad :
        ∑ s : 𝒮, -((∑ j₁ : J s, u.ofLp ⟨s, j₁⟩ * ∑ j₂ : J s, S s j₁ j₂ * u.ofLp ⟨s, j₂⟩ : ℝ) /
          (2 : ℂ)) =
          -((∑ p : Σ s : 𝒮, J s, u.ofLp p *
            ∑ q : Σ s : 𝒮, J s, Matrix.blockDiagonal' S p q * u.ofLp q : ℝ) / (2 : ℂ)) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div]
      congr 2
      norm_cast
      simp only [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single s₁]
      · simp only [Matrix.blockDiagonal'_apply_eq, Finset.mul_sum]
      · intro s₂ _ hs₂; refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
        rw [Matrix.blockDiagonal'_apply_ne S j₁ j₂ hs₂.symm, zero_mul]
      · intro h1; exact False.elim (h1 (Finset.mem_univ s₁))
    simpa only [dotProduct, Matrix.mulVec] using h_quad
  have hpm : (⟨μPi.map e, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Σ s : 𝒮, J s))) =
      ⟨(multivariateGaussian 0 (Matrix.blockDiagonal' S)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective h_map_eq
  exact ⟨h_e_conv.forall_aemeasurable, aemeasurable_id, hpm ▸ h_e_conv.tendsto⟩

end MultiSourceStacking

end Papers.arxiv_2210_00200
