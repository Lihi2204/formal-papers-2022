module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09515.NoisyObservations

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Noisy Observations: Perturbed GS Error Process, Covariance, and Gaussian Law

Continuation of `Papers/arxiv_2211_09515/NoisyObservations.lean` for Section 7 (*Generalised
Synchronisations with Noisy Observations*, `elsarticle-template-num.tex:988-1074`) of Allen G.
Hart, *"Generalised Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir
Computers"*, `arXiv:2211.09515` (`CC BY 4.0`), under standard Lean axioms.

## Main declarations

- `ouDecayKernel`, `ouDecayKernelLp`, `norm_ouDecayKernelLp_le`, `ouErrorCoordLp`,
  `tendsto_ouErrorCoordLp_nat`, `norm_ouErrorCoordLp_sub_le`, `ouErrorProcess`,
  `perturbedLinearGS`, `ouErrorCov`: the improper stochastic Ornstein–Uhlenbeck error term
  `∫_0^∞ e^{-τ A} C σ(φ^{-τ + t} m) dW_τ` as an `L²`-Cauchy limit of `wienerIntegralL2`
  truncations, quantitative tail and truncation norm bounds, the perturbed GS target `Y_t`, and
  its exact covariance matrix `Σ(t)`.
- `hasGaussianLaw_ouErrorProcess`, `hasLaw_inner_ouErrorProcess`,
  `hasLaw_inner_perturbedLinearGS`, `ouErrorCov_isSymm`, `ouErrorCov_posSemidef`: multivariate
  Gaussianity, explicit linear-functional laws `⟪ξ, Y_t - f(φ^t m)⟫ ∼ 𝒩(0, ⟪ξ, Σ(t) *ᵥ ξ⟫)`,
  and symmetry and positive semidefiniteness of `Σ(t)`.
- `map_duhamelStochastic_eq_map_truncatedOU`: exact finite-horizon distribution identity between
  the forward stochastic Duhamel integral `∫_0^t e^{(s-t)A} C σ(φ^s m) dW_s` and the
  time-reversed truncated Ornstein–Uhlenbeck integral `∫_0^t e^{-τ A} C σ(φ^{-τ + t} m) dW'_τ`.

## Source correspondence (`elsarticle-template-num.tex`)

- `L1002`, `L1057-1064`: `ouErrorProcess`, `perturbedLinearGS`, `ouErrorCov`,
  `hasGaussianLaw_ouErrorProcess`, `hasLaw_inner_ouErrorProcess`.
- `L1028-1035`, `L1050-1057`: `map_duhamelStochastic_eq_map_truncatedOU`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2211_09515

/-! ### 1. Perturbed GS Error Process, Covariance Matrix, and Gaussian Law -/

section PerturbedGS

private lemma continuous_exp_neg_smul_vec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) :
    Continuous fun τ : ℝ ↦ (NormedSpace.exp ((-τ) • A)).toEuclideanLin C := by
  have hm : Continuous fun τ : ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-τ) • A)) :=
    Matrix.continuous_toEuclideanCLM.comp (continuous_exp_neg_smul A)
  simpa only [Matrix.toEuclideanCLM_apply] using hm.clm_apply continuous_const

private lemma norm_exp_neg_smul_toEuclideanLin_le' {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) {τ : ℝ} (hτ : 0 ≤ τ) (C : EuclideanSpace ℝ (Fin N)) :
    ∀ [Nonempty (Fin N)],
      ‖(NormedSpace.exp ((-τ) • A)).toEuclideanLin C‖ ≤
        Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖ := fun {_} ↦
  norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C

/-- Exponentially decaying Ornstein–Uhlenbeck error kernel
`τ ↦ σ(φ (-τ + t) m) * (e^{-τ A} C)_i` on `ℝ≥0`. -/
@[expose] def ouDecayKernel {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    (σ : M → ℝ) (m : M) (t : ℝ) (i : Fin N) (τ : ℝ≥0) : ℝ :=
  σ (φ (-(τ : ℝ) + t) m) *
    ((NormedSpace.exp ((-(τ : ℝ)) • A)).toEuclideanLin C).ofLp i

/-- Definitional unfolding of `ouDecayKernel`. -/
theorem ouDecayKernel_def {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    (σ : M → ℝ) (m : M) (t : ℝ) (i : Fin N) (τ : ℝ≥0) :
    ouDecayKernel A C φ σ m t i τ =
      σ (φ (-(τ : ℝ) + t) m) *
        ((NormedSpace.exp ((-(τ : ℝ)) • A)).toEuclideanLin C).ofLp i := rfl

private lemma continuous_ouDecayKernel {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    {σ : M → ℝ} (hσ : Continuous σ) (m : M) (t : ℝ) (i : Fin N) :
    Continuous (ouDecayKernel A C φ σ m t i) := by
  have h1 : Continuous fun τ : ℝ≥0 ↦ σ (φ (-(τ : ℝ) + t) m) :=
    hσ.comp (φ.continuous ((NNReal.continuous_coe.neg).add continuous_const) continuous_const)
  have h2 : Continuous fun τ : ℝ≥0 ↦
      ((NormedSpace.exp ((-(τ : ℝ)) • A)).toEuclideanLin C).ofLp i :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin N ↦ ℝ)).comp
      ((continuous_exp_neg_smul_vec A C).comp NNReal.continuous_coe)
  exact h1.mul h2

private lemma continuous_ouDecayKernel_sq {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    {σ : M → ℝ} (hσ : Continuous σ) (m : M) (t : ℝ) (i : Fin N) :
    Continuous fun τ : ℝ ↦
      (σ (φ (-τ + t) m) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i) ^ 2 := by
  have h1 : Continuous fun τ : ℝ ↦ σ (φ (-τ + t) m) :=
    hσ.comp (φ.continuous (continuous_neg.add continuous_const) continuous_const)
  have h2 : Continuous fun τ : ℝ ↦ ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin N ↦ ℝ)).comp
      (continuous_exp_neg_smul_vec A C)
  exact (h1.mul h2).pow 2

/-- `Lp ℝ 2 (timeMeasure T)` class of `ouDecayKernel A C φ σ m t i`. -/
def ouDecayKernelLp {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    {σ : M → ℝ} (hσ : Continuous σ) (m : M) (t : ℝ) (T : ℝ≥0) (i : Fin N) :
    Lp ℝ 2 (timeMeasure T) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure T
    (continuous_ouDecayKernel A C φ hσ m t i)).toLp (ouDecayKernel A C φ σ m t i)

/-- Almost-everywhere representative of `ouDecayKernelLp`. -/
theorem ouDecayKernelLp_coeFn {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    {σ : M → ℝ} (hσ : Continuous σ) (m : M) (t : ℝ) (T : ℝ≥0) (i : Fin N) :
    ⇑(ouDecayKernelLp A C φ hσ m t T i) =ᵐ[timeMeasure T]
      ouDecayKernel A C φ σ m t i :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure T
    (continuous_ouDecayKernel A C φ hσ m t i)).coeFn_toLp

private lemma map_coe_timeMeasure' (T : ℝ≥0) :
    (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ioc (0 : ℝ) T) := by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici,
    Set.inter_eq_right.mpr fun u (hu : u ∈ Set.Ioc (0 : ℝ) T) ↦ Set.mem_Ici.mpr hu.1.le]

private lemma norm_sq_comb_ouDecayKernelLp_eq {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    {σ : M → ℝ} (hσ : Continuous σ) (m : M) (t : ℝ) (T : ℝ≥0)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    ‖∑ i : Fin N, ξ.ofLp i • ouDecayKernelLp A C φ hσ m t T i‖ ^ 2 =
      ∫ τ in (0 : ℝ)..(T : ℝ),
        (σ (φ (-τ + t) m) *
          ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ) ^ 2 := by
  let gLp : Lp ℝ 2 (timeMeasure T) :=
    ∑ i : Fin N, ξ.ofLp i • ouDecayKernelLp A C φ hσ m t T i
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.univ)
    (fun i : Fin N ↦ ξ.ofLp i • ouDecayKernelLp A C φ hσ m t T i)
  have hcoe_smul (i : Fin N) :
      ⇑(ξ.ofLp i • ouDecayKernelLp A C φ hσ m t T i) =ᵐ[timeMeasure T]
        fun τ ↦ ξ.ofLp i * ouDecayKernel A C φ σ m t i τ := by
    filter_upwards [Lp.coeFn_smul (ξ.ofLp i) (ouDecayKernelLp A C φ hσ m t T i),
      ouDecayKernelLp_coeFn A C φ hσ m t T i] with τ h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hcoe_all := eventually_all_finset (Finset.univ : Finset (Fin N)) |>.mpr
    fun i _ ↦ hcoe_smul i
  let f : ℝ → ℝ := fun τ ↦
    (σ (φ (-τ + t) m) * ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ) ^ 2
  have hae : (fun τ : ℝ≥0 ↦ ⟪gLp τ, gLp τ⟫_ℝ) =ᵐ[timeMeasure T] fun τ ↦ f (τ : ℝ) := by
    filter_upwards [hcoe_sum, hcoe_all] with τ hs hall
    rw [RCLike.inner_apply, conj_trivial, ← sq, hs, Finset.sum_apply,
      Finset.sum_congr rfl hall]
    dsimp only [f, ouDecayKernel]
    have hsum_eq :
        (∑ i : Fin N, ξ.ofLp i * (σ (φ (-(τ : ℝ) + t) m) *
          ((NormedSpace.exp ((-(τ : ℝ)) • A)).toEuclideanLin C).ofLp i)) =
          σ (φ (-(τ : ℝ) + t) m) *
            ⟪ξ, (NormedSpace.exp ((-(τ : ℝ)) • A)).toEuclideanLin C⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
  have hf_cont : Continuous f := by
    have h1 : Continuous fun τ : ℝ ↦ σ (φ (-τ + t) m) :=
      hσ.comp (φ.continuous (continuous_neg.add continuous_const) continuous_const)
    have h2 : Continuous fun τ : ℝ ↦
        ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ :=
      Continuous.inner continuous_const (continuous_exp_neg_smul_vec A C)
    exact (h1.mul h2).pow 2
  have hmap_int := (integral_map (φ := ((↑) : ℝ≥0 → ℝ)) (μ := timeMeasure T)
    NNReal.continuous_coe.measurable.aemeasurable hf_cont.aestronglyMeasurable).symm
  rw [integral_congr_ae hae]
  simpa only [Function.comp_def, map_coe_timeMeasure' T,
    ← intervalIntegral.integral_of_le T.coe_nonneg] using hmap_int

private lemma norm_sub_wienerIntegralL2_ouDecayKernelLp_sq {M : Type*} [TopologicalSpace M]
    {N : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (m : M) (t : ℝ) {S T : ℝ≥0} (hST : S ≤ T) (i : Fin N) :
    ‖hB'.wienerIntegralL2 T (ouDecayKernelLp A C φ hσ m t T i) -
        hB'.wienerIntegralL2 S (ouDecayKernelLp A C φ hσ m t S i)‖ ^ 2 =
      ∫ τ in (S : ℝ)..(T : ℝ),
        (σ (φ (-τ + t) m) *
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i) ^ 2 := by
  let fS := ouDecayKernelLp A C φ hσ m t S i
  let fT := ouDecayKernelLp A C φ hσ m t T i
  have hk_mem : MemLp ((Ioc 0 S).indicator (ouDecayKernel A C φ σ m t i)) 2 (timeMeasure T) :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure T
      (continuous_ouDecayKernel A C φ hσ m t i)).indicator
      (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := S)).nullMeasurableSet
  let kST : Lp ℝ 2 (timeMeasure T) := hk_mem.toLp _
  have hk_coe : ⇑kST =ᵐ[timeMeasure T] (Ioc 0 S).indicator ⇑fS := by
    have hres : ouDecayKernel A C φ σ m t i =ᵐ[(timeMeasure T).restrict (Ioc 0 S)] ⇑fS := by
      rw [timeMeasure_restrict, min_eq_left hST]
      exact (ouDecayKernelLp_coeFn A C φ hσ m t S i).symm
    have hind : (Ioc 0 S).indicator (ouDecayKernel A C φ σ m t i) =ᵐ[timeMeasure T]
        (Ioc 0 S).indicator ⇑fS :=
      ((ae_restrict_iff' measurableSet_Ioc).mp hres).mono fun τ hτ ↦ by
        by_cases hm : τ ∈ Ioc 0 S <;> simp [hm, hτ]
    exact hk_mem.coeFn_toLp.trans hind
  have hres_eq : hB'.wienerIntegralL2 T kST = hB'.wienerIntegralL2 S fS :=
    hB'.wienerIntegralL2_restriction_eq hST fS hk_coe
  rw [← hres_eq, ← map_sub, hB'.norm_wienerIntegralL2, ← real_inner_self_eq_norm_sq, L2.inner_def]
  let g : ℝ → ℝ := fun τ ↦
    (σ (φ (-τ + t) m) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i) ^ 2
  have hg_cont : Continuous g := continuous_ouDecayKernel_sq A C φ hσ m t i
  have hae : (fun τ : ℝ≥0 ↦ ⟪(fT - kST) τ, (fT - kST) τ⟫_ℝ) =ᵐ[timeMeasure T]
      (Ioc S T).indicator (fun τ ↦ g (τ : ℝ)) := by
    have ht_mem : ∀ᵐ τ ∂timeMeasure T, τ ∈ Ioc 0 T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [Lp.coeFn_sub fT kST, ouDecayKernelLp_coeFn A C φ hσ m t T i,
      hk_mem.coeFn_toLp, ht_mem] with τ hsub hfT hk hm
    rw [RCLike.inner_apply, conj_trivial, ← sq, hsub, Pi.sub_apply, hfT, hk]
    by_cases hτ : τ ∈ Ioc S T
    · have hnot : τ ∉ Ioc 0 S := fun h ↦ hτ.1.not_ge h.2
      rw [Set.indicator_of_notMem hnot, sub_zero, Set.indicator_of_mem hτ]
      rfl
    · have hmemS : τ ∈ Ioc 0 S := by
        refine ⟨hm.1, ?_⟩
        by_contra hgt
        exact hτ ⟨lt_of_not_ge hgt, hm.2⟩
      rw [Set.indicator_of_mem hmemS, sub_self, sq, mul_zero, Set.indicator_of_notMem hτ]
  let g_ind : ℝ → ℝ := (Ioc (S : ℝ) (T : ℝ)).indicator g
  have h1 : ∫ τ : ℝ≥0, ⟪(fT - kST) τ, (fT - kST) τ⟫_ℝ ∂timeMeasure T =
      ∫ τ : ℝ≥0, g_ind (NNReal.toReal τ) ∂timeMeasure T := by
    refine integral_congr_ae (hae.mono fun τ hτ ↦ ?_)
    rw [hτ]
    simp only [g_ind, Set.indicator_apply, Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  have hmap_int : ∫ τ : ℝ≥0, g_ind (NNReal.toReal τ) ∂timeMeasure T =
      ∫ u : ℝ, g_ind u ∂(timeMeasure T).map NNReal.toReal :=
    (integral_map (φ := NNReal.toReal) (μ := timeMeasure T)
      NNReal.continuous_coe.measurable.aemeasurable
      (hg_cont.aestronglyMeasurable.indicator
        (measurableSet_Ioc (a := (S : ℝ)) (b := (T : ℝ))))).symm
  rw [h1, hmap_int, map_coe_timeMeasure' T]
  dsimp only [g_ind]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioc, max_eq_left S.coe_nonneg, min_self,
    ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hST)]

private lemma ouDecayKernel_sq_le {M : Type*} [TopologicalSpace M] {N : ℕ}
    [Nonempty (Fin N)] {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} {B : ℝ}
    (hB : ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) (i : Fin N) {τ : ℝ} (hτ : 0 ≤ τ) :
    (σ (φ (-τ + t) m) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i) ^ 2 ≤
      (B * ‖C‖) ^ 2 * Real.exp (-τ * (2 * hA.isHermitian.minEigenvalue)) := by
  have hB0 : 0 ≤ B := (abs_nonneg (σ m)).trans (hB m)
  have hcoord : |((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i| ≤
      Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖ := by
    have h1 := PiLp.norm_apply_le ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C) i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C)
  have hbd : |σ (φ (-τ + t) m) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i| ≤
      B * (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) := by
    rw [abs_mul]
    exact mul_le_mul (hB _) hcoord (abs_nonneg _) hB0
  calc (σ (φ (-τ + t) m) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i) ^ 2
    _ = |σ (φ (-τ + t) m) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (B * (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hbd 2
    _ = (B * ‖C‖) ^ 2 * Real.exp (-τ * (2 * hA.isHermitian.minEigenvalue)) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
          show (2 : ℕ) * (-τ * hA.isHermitian.minEigenvalue) =
            -τ * (2 * hA.isHermitian.minEigenvalue) by push_cast; ring]
        ring

private lemma integrableOn_ouDecayKernel_sq {M : Type*} [TopologicalSpace M] {N : ℕ}
    [Nonempty (Fin N)] {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    {B : ℝ} (hB : ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) (i : Fin N) :
    IntegrableOn (fun τ : ℝ ↦
      (σ (φ (-τ + t) m) *
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i) ^ 2)
      (Set.Ici 0) := by
  let b : ℝ → ℝ := fun τ ↦ (B * ‖C‖) ^ 2 * Real.exp (-τ * (2 * hA.isHermitian.minEigenvalue))
  have hb : IntegrableOn b (Set.Ici 0) :=
    (integrableOn_exp_neg_mul_Ici' (mul_pos two_pos hA.minEigenvalue_pos)).const_mul _
  have hcont : Continuous fun τ : ℝ ↦
      (σ (φ (-τ + t) m) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i) ^ 2 :=
    continuous_ouDecayKernel_sq A C φ hσ m t i
  refine hb.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact ouDecayKernel_sq_le hA C φ hB m t i hτ

private lemma intervalIntegral_ouDecayKernel_sq_le {M : Type*} [TopologicalSpace M] {N : ℕ}
    [Nonempty (Fin N)] {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    {B : ℝ} (hB : ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) (i : Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ τ in a..b,
      (σ (φ (-τ + t) m) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i) ^ 2 ≤
      ((B * ‖C‖) ^ 2 / (2 * hA.isHermitian.minEigenvalue)) *
        Real.exp (-2 * hA.isHermitian.minEigenvalue * a) := by
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam : 0 < lamMin := hA.minEigenvalue_pos
  have hint : IntegrableOn (fun τ : ℝ ↦
      (B * ‖C‖) ^ 2 * Real.exp (-τ * (2 * lamMin))) (Set.Ioc a b) :=
    ((integrableOn_exp_neg_mul_Ici' (mul_pos two_pos hlam)).mono_set
      fun τ (hτ : τ ∈ Set.Ioc a b) ↦ Set.mem_Ici.mpr (ha.trans hτ.1.le)).const_mul _
  rw [intervalIntegral.integral_of_le hab]
  have hmono : ∫ τ in Set.Ioc a b,
      (σ (φ (-τ + t) m) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i) ^ 2 ≤
      ∫ τ in Set.Ioc a b, (B * ‖C‖) ^ 2 * Real.exp (-τ * (2 * lamMin)) :=
    setIntegral_mono_on
      ((integrableOn_ouDecayKernel_sq hA C φ hσ hB m t i).mono_set
        fun τ hτ ↦ Set.mem_Ici.mpr (ha.trans hτ.1.le))
      hint measurableSet_Ioc fun τ hτ ↦
        ouDecayKernel_sq_le hA C φ hB m t i (ha.trans hτ.1.le)
  refine hmono.trans ?_
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
  have hderiv : ∀ τ ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x * (2 * lamMin)) / (2 * lamMin))
        (Real.exp (-τ * (2 * lamMin))) τ := fun τ _ ↦ by
    have hlin' : HasDerivAt (fun x : ℝ ↦ -x * (2 * lamMin)) (-(2 * lamMin)) τ := by
      simpa only [id_eq, one_mul, neg_mul] using
        ((hasDerivAt_id τ).mul_const (2 * lamMin)).fun_neg
    have hdiv := hlin'.exp.fun_neg.div_const (2 * lamMin)
    convert hdiv using 1
    have h2 : 2 * lamMin ≠ 0 := by positivity
    field_simp [h2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hpos_exp : 0 ≤ Real.exp (-b * (2 * lamMin)) / (2 * lamMin) := by positivity
  calc (B * ‖C‖) ^ 2 *
        (-Real.exp (-b * (2 * lamMin)) / (2 * lamMin) -
          -Real.exp (-a * (2 * lamMin)) / (2 * lamMin))
    _ ≤ (B * ‖C‖) ^ 2 * (Real.exp (-a * (2 * lamMin)) / (2 * lamMin)) := by
        gcongr
        rw [neg_div, neg_div, sub_neg_eq_add]
        linarith [hpos_exp]
    _ = ((B * ‖C‖) ^ 2 / (2 * lamMin)) * Real.exp (-2 * lamMin * a) := by
        ring_nf

/-- Uniform `L²(timeMeasure T)` norm bound for `ouDecayKernelLp`:
`‖ouDecayKernelLp A C φ hσ m t T i‖ ≤ B * ‖C‖ / √(2 * λ_min(A))`. -/
theorem norm_ouDecayKernelLp_le {M : Type*} [TopologicalSpace M] {N : ℕ}
    [Nonempty (Fin N)] {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    {B : ℝ} (hB : ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) (T : ℝ≥0) (i : Fin N) :
    ‖ouDecayKernelLp A C φ hσ m t T i‖ ≤
      B * ‖C‖ / √(2 * hA.isHermitian.minEigenvalue) := by
  have hB0 : 0 ≤ B := (abs_nonneg (σ m)).trans (hB m)
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam : 0 < lamMin := hA.minEigenvalue_pos
  have hsq : ‖ouDecayKernelLp A C φ hσ m t T i‖ ^ 2 ≤ (B * ‖C‖) ^ 2 / (2 * lamMin) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    let g : ℝ → ℝ := fun τ ↦
      (σ (φ (-τ + t) m) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp i) ^ 2
    have hg_cont : Continuous g := continuous_ouDecayKernel_sq A C φ hσ m t i
    have hae : (fun τ : ℝ≥0 ↦
        ⟪(ouDecayKernelLp A C φ hσ m t T i) τ,
          (ouDecayKernelLp A C φ hσ m t T i) τ⟫_ℝ) =ᵐ[timeMeasure T]
        fun τ ↦ g (τ : ℝ) := by
      filter_upwards [ouDecayKernelLp_coeFn A C φ hσ m t T i] with τ hτ
      rw [RCLike.inner_apply, conj_trivial, ← sq, hτ, ouDecayKernel_def]
    have hmap := (integral_map (φ := ((↑) : ℝ≥0 → ℝ)) (μ := timeMeasure T)
      NNReal.continuous_coe.measurable.aemeasurable hg_cont.aestronglyMeasurable).symm
    rw [integral_congr_ae hae]
    have heq : ∫ τ, g (τ : ℝ) ∂timeMeasure T = ∫ τ in (0 : ℝ)..(T : ℝ), g τ := by
      simpa only [Function.comp_def, map_coe_timeMeasure' T,
        ← intervalIntegral.integral_of_le T.coe_nonneg] using hmap
    rw [heq]
    simpa [g] using intervalIntegral_ouDecayKernel_sq_le hA C φ hσ hB m t i le_rfl T.coe_nonneg
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg hB0 (norm_nonneg C))] at hrt
  exact hrt

private lemma cauchySeq_wienerIntegralL2_ouDecayKernelLp {M : Type*} [TopologicalSpace M]
    {N : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (hσ_bdd : ∃ B : ℝ, ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) (i : Fin N) :
    CauchySeq (fun n : ℕ ↦
      hB'.wienerIntegralL2 (n : ℝ≥0) (ouDecayKernelLp A C φ hσ m t (n : ℝ≥0) i)) := by
  have : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨B, hB⟩ := hσ_bdd
  have hB0 : 0 ≤ B := (abs_nonneg (σ m)).trans (hB m)
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam : 0 < lamMin := hA.minEigenvalue_pos
  let K : ℝ := (B * ‖C‖) ^ 2 / (2 * lamMin)
  have hK0 : 0 ≤ K := by positivity
  let bound (n : ℕ) : ℝ := √K * Real.exp (-lamMin * (n : ℝ))
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ -lamMin * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
    simpa only [bound, Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hmul).const_mul √K
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.1 hbound_lim).2 ε hε)
  refine ⟨N₀, fun m₁ hm₁ n₁ hn₁ ↦ ?_⟩
  wlog hmn : m₁ ≤ n₁ generalizing m₁ n₁
  · rw [dist_comm]
    exact this n₁ hn₁ m₁ hm₁ (le_of_not_ge hmn)
  have hsq_le : ‖hB'.wienerIntegralL2 (n₁ : ℝ≥0) (ouDecayKernelLp A C φ hσ m t (n₁ : ℝ≥0) i) -
      hB'.wienerIntegralL2 (m₁ : ℝ≥0) (ouDecayKernelLp A C φ hσ m t (m₁ : ℝ≥0) i)‖ ^ 2 ≤
      K * Real.exp (-2 * lamMin * (m₁ : ℝ)) := by
    rw [norm_sub_wienerIntegralL2_ouDecayKernelLp_sq hB' A C φ hσ m t (Nat.cast_le.mpr hmn) i]
    exact intervalIntegral_ouDecayKernel_sq_le hA C φ hσ hB m t i
      (Nat.cast_nonneg m₁) (Nat.cast_le.mpr hmn)
  have hnorm_le : ‖hB'.wienerIntegralL2 (n₁ : ℝ≥0) (ouDecayKernelLp A C φ hσ m t (n₁ : ℝ≥0) i) -
      hB'.wienerIntegralL2 (m₁ : ℝ≥0) (ouDecayKernelLp A C φ hσ m t (m₁ : ℝ≥0) i)‖ ≤
      bound m₁ := by
    have hsq_rt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK0] at hsq_rt
    have hexp_eq : Real.sqrt (Real.exp (-2 * lamMin * (m₁ : ℝ))) =
        Real.exp (-lamMin * (m₁ : ℝ)) := by
      rw [← Real.sqrt_sq (Real.exp_pos (-lamMin * (m₁ : ℝ))).le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rwa [hexp_eq] at hsq_rt
  rw [dist_eq_norm, norm_sub_rev]
  exact hnorm_le.trans_lt (hN₀ m₁ hm₁)

/-- `L²(P')` coordinate random variable for the improper Ornstein–Uhlenbeck Wiener integral
`∫_0^∞ σ(φ^{-τ + t} m) (e^{-τ A} C)_i dW'_τ`. -/
def ouErrorCoordLp {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (m : M) (t : ℝ) (i : Fin N) : Lp ℝ 2 P' :=
  limUnder atTop fun n : ℕ ↦
    hB'.wienerIntegralL2 (n : ℝ≥0) (ouDecayKernelLp A C φ hσ m t (n : ℝ≥0) i)

/-- `L²` convergence of finite-horizon `wienerIntegralL2` truncations to `ouErrorCoordLp`. -/
theorem tendsto_ouErrorCoordLp_nat {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (hσ_bdd : ∃ B : ℝ, ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) (i : Fin N) :
    Tendsto (fun n : ℕ ↦
        hB'.wienerIntegralL2 (n : ℝ≥0) (ouDecayKernelLp A C φ hσ m t (n : ℝ≥0) i))
      atTop (𝓝 (ouErrorCoordLp hB' A C φ hσ m t i)) :=
  (cauchySeq_wienerIntegralL2_ouDecayKernelLp hB' hA C φ hσ hσ_bdd m t i).tendsto_limUnder

/-- Quantitative `L²(P')` tail bound for truncating `ouErrorCoordLp` at horizon `T : ℝ≥0`:
`‖ouErrorCoordLp ... i - hB'.wienerIntegralL2 T (ouDecayKernelLp ... T i)‖ ≤
  (B * ‖C‖ / √(2 * λ_min(A))) * exp (-T * λ_min(A))`. -/
theorem norm_ouErrorCoordLp_sub_le {M : Type*} [TopologicalSpace M] {N : ℕ} [Nonempty (Fin N)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    {B : ℝ} (hB : ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) (T : ℝ≥0) (i : Fin N) :
    ‖ouErrorCoordLp hB' A C φ hσ m t i -
        hB'.wienerIntegralL2 T (ouDecayKernelLp A C φ hσ m t T i)‖ ≤
      (B * ‖C‖ / √(2 * hA.isHermitian.minEigenvalue)) *
        Real.exp (-(T : ℝ) * hA.isHermitian.minEigenvalue) := by
  have hB0 : 0 ≤ B := (abs_nonneg (σ m)).trans (hB m)
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam : 0 < lamMin := hA.minEigenvalue_pos
  let K : ℝ := (B * ‖C‖) ^ 2 / (2 * lamMin)
  have hK0 : 0 ≤ K := by positivity
  have htend := tendsto_ouErrorCoordLp_nat hB' hA C φ hσ ⟨B, hB⟩ m t i
  have hdiff_tend : Tendsto (fun n : ℕ ↦
      ‖hB'.wienerIntegralL2 (n : ℝ≥0) (ouDecayKernelLp A C φ hσ m t (n : ℝ≥0) i) -
        hB'.wienerIntegralL2 T (ouDecayKernelLp A C φ hσ m t T i)‖)
      atTop (𝓝 ‖ouErrorCoordLp hB' A C φ hσ m t i -
        hB'.wienerIntegralL2 T (ouDecayKernelLp A C φ hσ m t T i)‖) :=
    (htend.sub_const _).norm
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge T
  refine le_of_tendsto hdiff_tend ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hTn : T ≤ (n : ℝ≥0) := hN₀.trans (Nat.cast_le.mpr hn)
  have hsq_le : ‖hB'.wienerIntegralL2 (n : ℝ≥0) (ouDecayKernelLp A C φ hσ m t (n : ℝ≥0) i) -
      hB'.wienerIntegralL2 T (ouDecayKernelLp A C φ hσ m t T i)‖ ^ 2 ≤
      K * Real.exp (-2 * lamMin * (T : ℝ)) := by
    rw [norm_sub_wienerIntegralL2_ouDecayKernelLp_sq hB' A C φ hσ m t hTn i]
    exact intervalIntegral_ouDecayKernel_sq_le hA C φ hσ hB m t i T.coe_nonneg
      (NNReal.coe_le_coe.mpr hTn)
  have hsq_rt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK0] at hsq_rt
  have hsqrtK : √K = B * ‖C‖ / √(2 * lamMin) := by
    dsimp only [K]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg hB0 (norm_nonneg C))]
  have hexp_eq : Real.sqrt (Real.exp (-2 * lamMin * (T : ℝ))) =
      Real.exp (-(T : ℝ) * lamMin) := by
    rw [← Real.sqrt_sq (Real.exp_pos (-(T : ℝ) * lamMin)).le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rwa [hsqrtK, hexp_eq] at hsq_rt

/-- Perturbed GS error process `∫_0^∞ e^{-τ A} C σ(φ^{-τ + t} m) dW'_τ` on `EuclideanSpace`. -/
@[expose] def ouErrorProcess {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (m : M) (t : ℝ) (ω' : Ω') : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ ⇑(ouErrorCoordLp hB' A C φ hσ m t i) ω')

/-- Definitional unfolding of `ouErrorProcess`. -/
theorem ouErrorProcess_def {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (m : M) (t : ℝ) (ω' : Ω') :
    ouErrorProcess hB' A C φ hσ m t ω' =
      WithLp.toLp 2 (fun i : Fin N ↦ ⇑(ouErrorCoordLp hB' A C φ hσ m t i) ω') := rfl

/-- Perturbed generalised synchronisation limit process (`L1002`, `L1057`):
`Y_t = linearGS A C φ ω (φ^t m) + ouErrorProcess hB' A C φ hσ m t`. -/
@[expose] def perturbedLinearGS {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) (ω : M → ℝ) {σ : M → ℝ}
    (hσ : Continuous σ) (m : M) (t : ℝ) (ω' : Ω') : EuclideanSpace ℝ (Fin N) :=
  linearGS A C φ ω (φ t m) + ouErrorProcess hB' A C φ hσ m t ω'

/-- Definitional unfolding of `perturbedLinearGS`. -/
theorem perturbedLinearGS_def {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) (ω : M → ℝ) {σ : M → ℝ}
    (hσ : Continuous σ) (m : M) (t : ℝ) (ω' : Ω') :
    perturbedLinearGS hB' A C φ ω hσ m t ω' =
      linearGS A C φ ω (φ t m) + ouErrorProcess hB' A C φ hσ m t ω' := rfl

/-- Instantaneous covariance matrix of `ouErrorProcess`:
`Σ(t) = ∫ τ in Set.Ici 0, (σ(φ^{-τ + t} m))² • (e^{-τ A} C)(e^{-τ A} C)ᵀ`. -/
@[expose] def ouErrorCov {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    (σ : M → ℝ) (m : M) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∫ τ in Set.Ici (0 : ℝ), (σ (φ (-τ + t) m)) ^ 2 •
    Matrix.vecMulVec
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp

/-- Definitional unfolding of `ouErrorCov`. -/
theorem ouErrorCov_def {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    (σ : M → ℝ) (m : M) (t : ℝ) :
    ouErrorCov A C φ σ m t =
      ∫ τ in Set.Ici (0 : ℝ), (σ (φ (-τ + t) m)) ^ 2 •
        Matrix.vecMulVec
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp := rfl

private lemma norm_vecMulVec_le {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.vecMulVec u.ofLp v.ofLp‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    fun x ↦ ?_
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec u.ofLp v.ofLp)) x =
      ⟪v, x⟫_ℝ • u := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, norm_smul, Real.norm_eq_abs]
  calc |⟪v, x⟫_ℝ| * ‖u‖
    _ ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring

private lemma continuous_vecMulVec_exp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) :
    Continuous fun τ : ℝ ↦
      Matrix.vecMulVec
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp := by
  have hvec : Continuous fun τ : ℝ ↦ ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp :=
    (PiLp.continuous_ofLp 2 fun _ : Fin N ↦ ℝ).comp (continuous_exp_neg_smul_vec A C)
  refine continuous_matrix fun i j ↦ ?_
  exact ((continuous_apply i).comp hvec).mul ((continuous_apply j).comp hvec)

/-- Integrability on `[0, ∞)` of the instantaneous covariance integrand of `ouErrorCov`. -/
theorem integrableOn_ouErrorCov {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (hσ_bdd : ∃ B : ℝ, ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ (σ (φ (-τ + t) m)) ^ 2 •
      Matrix.vecMulVec
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp) (Set.Ici 0) := by
  by_cases hN : N = 0
  · subst hN
    have hz : (fun τ : ℝ ↦ (σ (φ (-τ + t) m)) ^ 2 •
        Matrix.vecMulVec
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp) = 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hz]; exact integrableOn_zero
  have : NeZero N := ⟨hN⟩
  obtain ⟨B, hB⟩ := hσ_bdd
  have hB0 : 0 ≤ B := (abs_nonneg (σ m)).trans (hB m)
  have hcont : Continuous fun τ : ℝ ↦ (σ (φ (-τ + t) m)) ^ 2 •
      Matrix.vecMulVec
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp :=
    ((hσ.comp (φ.continuous (continuous_neg.add continuous_const) continuous_const)).pow 2).smul
      (continuous_vecMulVec_exp A C)
  have hb : IntegrableOn (fun τ : ℝ ↦
      (B * ‖C‖) ^ 2 * Real.exp (-τ * (2 * hA.isHermitian.minEigenvalue))) (Set.Ici 0) :=
    (integrableOn_exp_neg_mul_Ici' (mul_pos two_pos hA.minEigenvalue_pos)).const_mul _
  refine hb.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  have h1 : ‖(σ (φ (-τ + t) m)) ^ 2‖ ≤ B ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2
  have h2 := (norm_vecMulVec_le
    ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)
    ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)).trans
    (mul_self_le_mul_self (norm_nonneg _)
      (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C))
  calc ‖(σ (φ (-τ + t) m)) ^ 2 • Matrix.vecMulVec
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp‖
    _ = ‖(σ (φ (-τ + t) m)) ^ 2‖ * ‖Matrix.vecMulVec
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp‖ := norm_smul _ _
    _ ≤ B ^ 2 * ((Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) *
          (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg B)
    _ = (B * ‖C‖) ^ 2 *
          (Real.exp (-τ * hA.isHermitian.minEigenvalue) *
            Real.exp (-τ * hA.isHermitian.minEigenvalue)) := by ring
    _ = (B * ‖C‖) ^ 2 * Real.exp (-τ * (2 * hA.isHermitian.minEigenvalue)) := by
        rw [← Real.exp_add]; congr 2; ring

private noncomputable def quadFormCLM {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ ξ.ofLp ⬝ᵥ M *ᵥ ξ.ofLp
    map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
    cont := by
      simp only [dotProduct, Matrix.mulVec]
      refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦
          ((continuous_apply j : Continuous fun r : Fin N → ℝ ↦ r j).comp
            (continuous_apply i : Continuous fun M : Fin N → Fin N → ℝ ↦ M i)).mul
            continuous_const) }

private lemma quadForm_ouErrorCov_eq {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (hσ_bdd : ∃ B : ℝ, ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp =
      ∫ τ in Set.Ici (0 : ℝ),
        (σ (φ (-τ + t) m) *
          ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ) ^ 2 := by
  have hint := integrableOn_ouErrorCov hA C φ hσ hσ_bdd m t
  have hcomm := (quadFormCLM ξ).integral_comp_comm hint
  change quadFormCLM ξ (ouErrorCov A C φ σ m t) = _
  rw [ouErrorCov, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
  dsimp only [quadFormCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hvec : ξ.ofLp ⬝ᵥ (Matrix.vecMulVec
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp) *ᵥ ξ.ofLp =
      ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ ^ 2 := by
    let v := (NormedSpace.exp ((-τ) • A)).toEuclideanLin C
    change ξ.ofLp ⬝ᵥ (Matrix.vecMulVec v.ofLp v.ofLp) *ᵥ ξ.ofLp = ⟪ξ, v⟫_ℝ ^ 2
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvec]
  ring

/-- `AEMeasurable` property of `ouErrorProcess` into `EuclideanSpace ℝ (Fin N)`. -/
theorem aemeasurable_ouErrorProcess {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (m : M) (t : ℝ) :
    AEMeasurable (ouErrorProcess hB' A C φ hσ m t) P' := by
  have hpi : AEMeasurable (fun ω' (i : Fin N) ↦ ⇑(ouErrorCoordLp hB' A C φ hσ m t i) ω') P' :=
    aemeasurable_pi_iff.mpr fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).measurable.comp_aemeasurable hpi

private lemma inner_ouErrorProcess_ae_eq {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (m : M) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    (fun ω' ↦ ⟪ξ, ouErrorProcess hB' A C φ hσ m t ω'⟫_ℝ) =ᵐ[P']
      ⇑(∑ i : Fin N, ξ.ofLp i • ouErrorCoordLp hB' A C φ hσ m t i) := by
  have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.univ)
    (fun i : Fin N ↦ ξ.ofLp i • ouErrorCoordLp hB' A C φ hσ m t i)
  have hcoe_all := eventually_all_finset (Finset.univ : Finset (Fin N)) |>.mpr
    fun i _ ↦ Lp.coeFn_smul (ξ.ofLp i) (ouErrorCoordLp hB' A C φ hσ m t i)
  filter_upwards [hcoe_sum, hcoe_all] with ω' hsum hall
  rw [hsum, Finset.sum_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hall i (Finset.mem_univ i), Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  dsimp only [ouErrorProcess, WithLp.ofLp_toLp]
  ring

private lemma hasLaw_inner_ouErrorProcess_aux {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (hσ_bdd : ∃ B : ℝ, ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    let S : Lp ℝ 2 P' := ∑ i : Fin N, ξ.ofLp i • ouErrorCoordLp hB' A C φ hσ m t i
    HasLaw (⇑S)
      (gaussianReal 0 (ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp).toNNReal) P' ∧
    P'[⇑S] = 0 ∧
    ‖S‖ ^ 2 = ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp := by
  have := (hB'.hasLaw_wienerIntegralL2 0 0).isProbabilityMeasure
  intro S
  let k_n (n : ℕ) : Lp ℝ 2 (timeMeasure (n : ℝ≥0)) :=
    ∑ i : Fin N, ξ.ofLp i • ouDecayKernelLp A C φ hσ m t (n : ℝ≥0) i
  let S_n (n : ℕ) : Lp ℝ 2 P' := hB'.wienerIntegralL2 (n : ℝ≥0) (k_n n)
  have hSn_eq (n : ℕ) :
      S_n n = ∑ i : Fin N, ξ.ofLp i •
        hB'.wienerIntegralL2 (n : ℝ≥0) (ouDecayKernelLp A C φ hσ m t (n : ℝ≥0) i) := by
    simp only [S_n, k_n, map_sum, map_smul]
  have hS_tend : Tendsto S_n atTop (𝓝 S) := by
    change Tendsto (fun n : ℕ ↦ S_n n) atTop (𝓝 S)
    simp_rw [hSn_eq]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_ouErrorCoordLp_nat hB' hA C φ hσ hσ_bdd m t i).const_smul (ξ.ofLp i)
  have hnorm_sq_lim : Tendsto (fun n : ℕ ↦ ‖k_n n‖ ^ 2) atTop
      (𝓝 (ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp)) := by
    have heq : (fun n : ℕ ↦ ‖k_n n‖ ^ 2) = fun n : ℕ ↦
        ∫ τ in (0 : ℝ)..(n : ℝ), (σ (φ (-τ + t) m) *
          ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ) ^ 2 :=
      funext fun n ↦ norm_sq_comb_ouDecayKernelLp_eq A C φ hσ m t (n : ℝ≥0) ξ
    rw [heq, quadForm_ouErrorCov_eq hA C φ hσ hσ_bdd m t ξ]
    by_cases hN : N = 0
    · subst hN
      have hξ0 : ξ = 0 := Subsingleton.elim _ _
      simp [hξ0]
    have : NeZero N := ⟨hN⟩
    obtain ⟨B, hB⟩ := hσ_bdd
    have hint_f : IntegrableOn (fun τ : ℝ ↦ (σ (φ (-τ + t) m) *
        ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ) ^ 2) (Set.Ioi 0) := by
      have hB0 : 0 ≤ B := (abs_nonneg (σ m)).trans (hB m)
      have hcont : Continuous fun τ : ℝ ↦ (σ (φ (-τ + t) m) *
          ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ) ^ 2 := by
        have h1 : Continuous fun τ : ℝ ↦ σ (φ (-τ + t) m) :=
          hσ.comp (φ.continuous (continuous_neg.add continuous_const) continuous_const)
        have h2 : Continuous fun τ : ℝ ↦
            ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ :=
          Continuous.inner continuous_const (continuous_exp_neg_smul_vec A C)
        exact (h1.mul h2).pow 2
      refine ((integrableOn_exp_neg_mul_Ici' (mul_pos two_pos hA.minEigenvalue_pos)).mono_set
        Set.Ioi_subset_Ici_self |>.const_mul ((B * ‖ξ‖ * ‖C‖) ^ 2)).mono'
        hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have hbd : |σ (φ (-τ + t) m) * ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ| ≤
          B * ‖ξ‖ * ‖C‖ * Real.exp (-τ * hA.isHermitian.minEigenvalue) := by
        rw [abs_mul]
        calc |σ (φ (-τ + t) m)| * |⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ|
          _ ≤ B * (‖ξ‖ * (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖)) :=
              mul_le_mul (hB _) ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left
                  (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ.le C)
                  (norm_nonneg ξ)))
                (abs_nonneg _) hB0
          _ = B * ‖ξ‖ * ‖C‖ * Real.exp (-τ * hA.isHermitian.minEigenvalue) := by ring
      calc |σ (φ (-τ + t) m) * ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ| ^ 2
        _ ≤ (B * ‖ξ‖ * ‖C‖ * Real.exp (-τ * hA.isHermitian.minEigenvalue)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbd 2
        _ = (B * ‖ξ‖ * ‖C‖) ^ 2 * Real.exp (-τ * (2 * hA.isHermitian.minEigenvalue)) := by
            rw [mul_pow, ← Real.exp_nat_mul,
              show (2 : ℕ) * (-τ * hA.isHermitian.minEigenvalue) =
                -τ * (2 * hA.isHermitian.minEigenvalue) by push_cast; ring]
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0 hint_f tendsto_natCast_atTop_atTop
  have hS_norm_sq : ‖S‖ ^ 2 = ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp := by
    have h1 : Tendsto (fun n : ℕ ↦ ‖S_n n‖ ^ 2) atTop (𝓝 (‖S‖ ^ 2)) :=
      (hS_tend.norm).pow 2
    have h2 : (fun n : ℕ ↦ ‖S_n n‖ ^ 2) = fun n : ℕ ↦ ‖k_n n‖ ^ 2 :=
      funext fun n ↦ by dsimp only [S_n]; rw [hB'.norm_wienerIntegralL2]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hnorm_sq_lim
  have hS_int : P'[⇑S] = 0 := by
    let oneP : Lp ℝ 2 P' := Lp.const 2 P' (1 : ℝ)
    have hint_inner (Y : Lp ℝ 2 P') : P'[⇑Y] = ⟪oneP, Y⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 P' (1 : ℝ)] with ω h1
      rw [h1]; simp [RCLike.inner_apply]
    have htend_int : Tendsto (fun n : ℕ ↦ P'[⇑(S_n n)]) atTop (𝓝 P'[⇑S]) := by
      simp_rw [hint_inner]
      exact (continuous_inner.comp (continuous_const.prodMk continuous_id)).tendsto S
        |>.comp hS_tend
    have h0 (n : ℕ) : P'[⇑(S_n n)] = 0 := hB'.integral_wienerIntegralL2_eq_zero _ _
    simp_rw [h0] at htend_int
    exact tendsto_nhds_unique htend_int tendsto_const_nhds
  have heLp : Tendsto (fun n : ℕ ↦ eLpNorm (⇑(S_n n) - ⇑S) 2 P') atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖S_n n - S‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hS_tend
    have hcoe : (fun n ↦ ENNReal.ofReal ‖S_n n - S‖) =
        fun n ↦ eLpNorm (⇑(S_n n) - ⇑S) 2 P' := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (Lp.coeFn_sub (S_n n) S)]
    rw [← hcoe, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  have hdist := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp).tendstoInDistribution
    fun n ↦ (Lp.stronglyMeasurable (S_n n)).aemeasurable
  refine ⟨⟨(Lp.stronglyMeasurable S).aemeasurable, ?_⟩, hS_int, hS_norm_sq⟩
  apply Measure.ext_of_charFun
  ext r
  have hcf : Tendsto (fun n : ℕ ↦ charFun (P'.map ⇑(S_n n)) r) atTop
      (𝓝 (charFun (P'.map ⇑S) r)) := by
    let g_cf : BoundedContinuousFunction ℝ ℂ :=
      { toFun := fun x : ℝ ↦ Complex.exp (Complex.ofReal (r * x) * Complex.I)
        continuous_toFun := by fun_prop
        map_bounded' := ⟨2, fun a b ↦ by
          rw [dist_eq_norm]
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
          norm_num⟩ }
    have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ
      (fun n ↦ (Lp.stronglyMeasurable (S_n n)).aemeasurable)
      (Lp.stronglyMeasurable S).aemeasurable).mp hdist g_cf
    have h_eq_n (n : ℕ) :
        charFun (P'.map ⇑(S_n n)) r = ∫ ω', g_cf (⇑(S_n n) ω') ∂P' := by
      rw [charFun_apply_real,
        integral_map (Lp.stronglyMeasurable (S_n n)).aemeasurable (by fun_prop)]
      simp [g_cf, Complex.ofReal_mul]
    have h_eq_S : charFun (P'.map ⇑S) r = ∫ ω', g_cf (⇑S ω') ∂P' := by
      rw [charFun_apply_real, integral_map (Lp.stronglyMeasurable S).aemeasurable (by fun_prop)]
      simp [g_cf, Complex.ofReal_mul]
    simpa only [h_eq_n, h_eq_S] using ht
  have hcf_n : (fun n : ℕ ↦ charFun (P'.map ⇑(S_n n)) r) =
      fun n ↦ Complex.exp (Complex.ofReal (-(‖k_n n‖ ^ 2 * r ^ 2 / 2))) := by
    ext n
    rw [(hB'.hasLaw_wienerIntegralL2 (n : ℝ≥0) (k_n n)).map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, zero_sub]
  have hcf_lim : Tendsto (fun n : ℕ ↦ Complex.exp (Complex.ofReal (-(‖k_n n‖ ^ 2 * r ^ 2 / 2))))
      atTop (𝓝 (Complex.exp (Complex.ofReal
        (-((ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp) * r ^ 2 / 2))))) := by
    have hr := (((hnorm_sq_lim.mul_const (r ^ 2)).div_const 2)).neg
    exact (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp hr)
  rw [hcf_n] at hcf
  have heq := tendsto_nhds_unique hcf hcf_lim
  change charFun (P'.map ⇑S) r = _
  rw [heq, charFun_gaussianReal]
  have hnn_val : ((ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp).toNNReal : ℝ) =
      ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp := by
    rw [Real.coe_toNNReal _ (hS_norm_sq ▸ sq_nonneg _)]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, hnn_val, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, zero_sub]

/-- **Multivariate Gaussian law of `ouErrorProcess`**: for bounded continuous `σ` and
positive definite `A`, `ouErrorProcess hB' A C φ hσ m t` has a centered Gaussian law
under `P'`. -/
theorem hasGaussianLaw_ouErrorProcess {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (hσ_bdd : ∃ B : ℝ, ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) :
    HasGaussianLaw (ouErrorProcess hB' A C φ hσ m t) P' := by
  have := (hB'.hasLaw_wienerIntegralL2 0 0).isProbabilityMeasure
  have haemeas := aemeasurable_ouErrorProcess hB' A C φ hσ m t
  rw [hasGaussianLaw_iff_charFun_map_eq haemeas]
  intro ξ
  obtain ⟨hlaw, hmean, hnorm⟩ := hasLaw_inner_ouErrorProcess_aux hB' hA C φ hσ hσ_bdd m t ξ
  have hae := inner_ouErrorProcess_ae_eq hB' A C φ hσ m t ξ
  let S : Lp ℝ 2 P' := ∑ i : Fin N, ξ.ofLp i • ouErrorCoordLp hB' A C φ hσ m t i
  have hmean' : P'[fun ω' ↦ ⟪ξ, ouErrorProcess hB' A C φ hσ m t ω'⟫_ℝ] = 0 :=
    (integral_congr_ae hae).trans hmean
  have hvar' : Var[fun ω' ↦ ⟪ξ, ouErrorProcess hB' A C φ hσ m t ω'⟫_ℝ; P'] =
      ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp := by
    rw [variance_congr hae, ← hnorm, variance_eq_sub (Lp.memLp S), hmean, zero_pow two_ne_zero,
      sub_zero, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    dsimp only [S]
    simp [Pi.pow_apply, sq]
  rw [hmean', hvar', Complex.ofReal_zero, zero_mul, zero_sub]
  have hcf_eq : charFun (P'.map (ouErrorProcess hB' A C φ hσ m t)) ξ = charFun (P'.map ⇑S) 1 := by
    rw [charFun_apply, charFun_apply_real, integral_map haemeas (by fun_prop),
      integral_map (Lp.stronglyMeasurable S).aemeasurable (by fun_prop)]
    refine integral_congr_ae (hae.mono fun ω' hω ↦ ?_)
    dsimp only at hω ⊢
    rw [real_inner_comm, hω, Complex.ofReal_one, one_mul]
  rw [hcf_eq, hlaw.map_eq, charFun_gaussianReal]
  have hnn_val : ((ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp).toNNReal : ℝ) =
      ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp :=
    Real.coe_toNNReal _ (hnorm ▸ sq_nonneg _)
  simp [hnn_val]

/-- **Linear-functional Gaussian law of `ouErrorProcess`**: for every `ξ`,
`⟪ξ, ouErrorProcess hB' A C φ hσ m t⟫ ∼ 𝒩(0, ⟪ξ, Σ(t) *ᵥ ξ⟫)`. -/
theorem hasLaw_inner_ouErrorProcess {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (hσ_bdd : ∃ B : ℝ, ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    HasLaw (fun ω' ↦ ⟪ξ, ouErrorProcess hB' A C φ hσ m t ω'⟫_ℝ)
      (gaussianReal 0 (ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp).toNNReal) P' := by
  obtain ⟨hlaw, _, _⟩ := hasLaw_inner_ouErrorProcess_aux hB' hA C φ hσ hσ_bdd m t ξ
  exact hlaw.congr (inner_ouErrorProcess_ae_eq hB' A C φ hσ m t ξ)

/-- **Linear-functional Gaussian law of `perturbedLinearGS`**: for every `ξ`,
`⟪ξ, Y_t⟫ ∼ 𝒩(⟪ξ, linearGS A C φ ω (φ^t m)⟫, ⟪ξ, Σ(t) *ᵥ ξ⟫)`. -/
theorem hasLaw_inner_perturbedLinearGS {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) (ω : M → ℝ) {σ : M → ℝ} (hσ : Continuous σ)
    (hσ_bdd : ∃ B : ℝ, ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    HasLaw (fun ω' ↦ ⟪ξ, perturbedLinearGS hB' A C φ ω hσ m t ω'⟫_ℝ)
      (gaussianReal ⟪ξ, linearGS A C φ ω (φ t m)⟫_ℝ
        (ξ.ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ ξ.ofLp).toNNReal) P' := by
  have heq : (fun ω' ↦ ⟪ξ, perturbedLinearGS hB' A C φ ω hσ m t ω'⟫_ℝ) =
      fun ω' ↦ ⟪ξ, linearGS A C φ ω (φ t m)⟫_ℝ +
        ⟪ξ, ouErrorProcess hB' A C φ hσ m t ω'⟫_ℝ :=
    funext fun ω' ↦ by simp only [perturbedLinearGS, inner_add_right]
  rw [heq]
  simpa only [zero_add] using
    (gaussianReal_const_add (hasLaw_inner_ouErrorProcess hB' hA C φ hσ hσ_bdd m t ξ)
      ⟪ξ, linearGS A C φ ω (φ t m)⟫_ℝ)

/-- Symmetry of the instantaneous covariance matrix `ouErrorCov`. -/
theorem ouErrorCov_isSymm {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (hσ_bdd : ∃ B : ℝ, ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) :
    (ouErrorCov A C φ σ m t).IsSymm := by
  ext i j
  let e_ij : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j : Continuous fun r : Fin N → ℝ ↦ r j).comp
        (continuous_apply i : Continuous fun M : Fin N → Fin N → ℝ ↦ M i) }
  let e_ji : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M j i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply i : Continuous fun r : Fin N → ℝ ↦ r i).comp
        (continuous_apply j : Continuous fun M : Fin N → Fin N → ℝ ↦ M j) }
  have hint := integrableOn_ouErrorCov hA C φ hσ hσ_bdd m t
  change e_ji (ouErrorCov A C φ σ m t) = e_ij (ouErrorCov A C φ σ m t)
  rw [ouErrorCov, ← e_ji.integral_comp_comm hint, ← e_ij.integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
  change ((σ (φ (-τ + t) m)) ^ 2 • Matrix.vecMulVec
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp) j i =
    ((σ (φ (-τ + t) m)) ^ 2 • Matrix.vecMulVec
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp) i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  ring

/-- Positive semidefiniteness of the instantaneous covariance matrix `ouErrorCov`. -/
theorem ouErrorCov_posSemidef {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (hσ_bdd : ∃ B : ℝ, ∀ m' : M, |σ m'| ≤ B) (m : M) (t : ℝ) :
    (ouErrorCov A C φ σ m t).PosSemidef := by
  have hsym := ouErrorCov_isSymm hA C φ hσ hσ_bdd m t
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, fun x ↦ ?_⟩
  have heq : x ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ x =
      (WithLp.toLp 2 x).ofLp ⬝ᵥ (ouErrorCov A C φ σ m t) *ᵥ (WithLp.toLp 2 x).ofLp := rfl
  rw [star_trivial, heq, quadForm_ouErrorCov_eq hA C φ hσ hσ_bdd m t (WithLp.toLp 2 x)]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end PerturbedGS

/-! ### 2. Asymptotic Merging of Laws (`L1050–1059`) -/

section AsymptoticMerging

/-- **Exact finite-horizon law matching by time reversal (`u = t - τ`)**:
the forward stochastic Duhamel integral `∫_0^t e^{(s-t)A} C σ(φ^s m) dW_s` and the reversed
truncated Ornstein–Uhlenbeck integral `∫_0^t e^{-τ A} C σ(φ^{-τ+t} m) dW'_τ` have the exact
same probability distribution on `EuclideanSpace ℝ (Fin N)`. -/
theorem map_duhamelStochastic_eq_map_truncatedOU {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
    (hB : IsPreBrownianReal B P) (hB' : IsPreBrownianReal B' P')
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    {σ : M → ℝ} (hσ : Continuous σ) (m : M) (t : ℝ≥0) :
    P.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin N ↦
        hB.wienerIntegralL2 t (duhamelKernelLp A C φ hσ m t i) ω)) =
      P'.map (fun ω' ↦ WithLp.toLp 2 (fun i : Fin N ↦
        hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ m (t : ℝ) t i) ω')) := by
  have := (hB.hasLaw_wienerIntegralL2 0 0).isProbabilityMeasure
  have := (hB'.hasLaw_wienerIntegralL2 0 0).isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ (Fin N) := fun ω ↦
    WithLp.toLp 2 (fun i : Fin N ↦ hB.wienerIntegralL2 t (duhamelKernelLp A C φ hσ m t i) ω)
  let Z' : Ω' → EuclideanSpace ℝ (Fin N) := fun ω' ↦ WithLp.toLp 2 (fun i : Fin N ↦
    hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ m (t : ℝ) t i) ω')
  have hZ_meas : AEMeasurable Z P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (Lp.stronglyMeasurable _).aemeasurable)
  have hZ'_meas : AEMeasurable Z' P' :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (Lp.stronglyMeasurable _).aemeasurable)
  apply Measure.ext_of_charFun
  ext ξ
  let k : Lp ℝ 2 (timeMeasure t) := ∑ i : Fin N, ξ.ofLp i • duhamelKernelLp A C φ hσ m t i
  let k' : Lp ℝ 2 (timeMeasure t) :=
    ∑ i : Fin N, ξ.ofLp i • ouDecayKernelLp A C φ hσ m (t : ℝ) t i
  have hae_Z : (fun ω ↦ ⟪ξ, Z ω⟫_ℝ) =ᵐ[P] ⇑(hB.wienerIntegralL2 t k) := by
    have hlin : hB.wienerIntegralL2 t k =
        ∑ i : Fin N, ξ.ofLp i • hB.wienerIntegralL2 t (duhamelKernelLp A C φ hσ m t i) := by
      simp only [k, map_sum, map_smul]
    rw [hlin]
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.univ)
      (fun i : Fin N ↦ ξ.ofLp i • hB.wienerIntegralL2 t (duhamelKernelLp A C φ hσ m t i))
    have hcoe_all := eventually_all_finset (Finset.univ : Finset (Fin N)) |>.mpr
      fun i _ ↦ Lp.coeFn_smul (ξ.ofLp i) (hB.wienerIntegralL2 t (duhamelKernelLp A C φ hσ m t i))
    filter_upwards [hcoe_sum, hcoe_all] with ω hs hall
    rw [hs, Finset.sum_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hall i (Finset.mem_univ i), Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    dsimp only [Z, WithLp.ofLp_toLp]; ring
  have hae_Z' : (fun ω' ↦ ⟪ξ, Z' ω'⟫_ℝ) =ᵐ[P'] ⇑(hB'.wienerIntegralL2 t k') := by
    have hlin : hB'.wienerIntegralL2 t k' =
        ∑ i : Fin N, ξ.ofLp i •
          hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ m (t : ℝ) t i) := by
      simp only [k', map_sum, map_smul]
    rw [hlin]
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.univ)
      (fun i : Fin N ↦
        ξ.ofLp i • hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ m (t : ℝ) t i))
    have hcoe_all := eventually_all_finset (Finset.univ : Finset (Fin N)) |>.mpr
      fun i _ ↦ Lp.coeFn_smul (ξ.ofLp i)
        (hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ m (t : ℝ) t i))
    filter_upwards [hcoe_sum, hcoe_all] with ω' hs hall
    rw [hs, Finset.sum_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hall i (Finset.mem_univ i), Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    dsimp only [Z', WithLp.ofLp_toLp]; ring
  have hnorm_k : ‖k‖ ^ 2 = ∫ s in (0 : ℝ)..(t : ℝ),
      (σ (φ s m) * ⟪ξ, (NormedSpace.exp ((s - (t : ℝ)) • A)).toEuclideanLin C⟫_ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.univ)
      (fun i : Fin N ↦ ξ.ofLp i • duhamelKernelLp A C φ hσ m t i)
    have hcoe_all : ∀ᵐ s ∂timeMeasure t, ∀ i : Fin N,
        ⇑(ξ.ofLp i • duhamelKernelLp A C φ hσ m t i) s =
          ξ.ofLp i * duhamelKernel A C φ σ m t i s := ae_all_iff.mpr fun i ↦ by
      filter_upwards [Lp.coeFn_smul (ξ.ofLp i) (duhamelKernelLp A C φ hσ m t i),
        duhamelKernelLp_coeFn A C φ hσ m t i] with s h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    let f : ℝ → ℝ := fun s ↦
      (σ (φ s m) * ⟪ξ, (NormedSpace.exp ((s - (t : ℝ)) • A)).toEuclideanLin C⟫_ℝ) ^ 2
    have hae : (fun s : ℝ≥0 ↦ ⟪k s, k s⟫_ℝ) =ᵐ[timeMeasure t] fun s ↦ f (s : ℝ) := by
      filter_upwards [hcoe_sum, hcoe_all] with s hs hall
      rw [RCLike.inner_apply, conj_trivial, ← sq, hs, Finset.sum_apply,
        Finset.sum_congr rfl fun i _ ↦ hall i]
      dsimp only [f]
      simp_rw [duhamelKernel_def]
      have hsum_eq :
          (∑ i : Fin N, ξ.ofLp i * (σ (φ (s : ℝ) m) *
            ((NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)).toEuclideanLin C).ofLp i)) =
            σ (φ (s : ℝ) m) *
              ⟪ξ, (NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)).toEuclideanLin C⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp_rw [RCLike.inner_apply, conj_trivial]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq]
    have hf_cont : Continuous f := by
      have h1 : Continuous fun s : ℝ ↦ σ (φ s m) :=
        hσ.comp (φ.continuous continuous_id continuous_const)
      have hexp : Continuous fun s : ℝ ↦
          (NormedSpace.exp ((s - (t : ℝ)) • A)).toEuclideanLin C := by
        have hm : Continuous fun s : ℝ ↦
            Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((s - (t : ℝ)) • A)) := by
          let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
          exact Matrix.continuous_toEuclideanCLM.comp
            ((differentiable_exp_smul_const ℝ A).continuous.comp
              (continuous_id.sub continuous_const))
        simpa only [Matrix.toEuclideanCLM_apply] using hm.clm_apply continuous_const
      exact (h1.mul (Continuous.inner continuous_const hexp)).pow 2
    have hmap_int := (integral_map (φ := ((↑) : ℝ≥0 → ℝ)) (μ := timeMeasure t)
      NNReal.continuous_coe.measurable.aemeasurable hf_cont.aestronglyMeasurable).symm
    rw [integral_congr_ae hae]
    simpa only [Function.comp_def, map_coe_timeMeasure' t,
      ← intervalIntegral.integral_of_le t.coe_nonneg] using hmap_int
  have hnorm_eq : ‖k‖ ^ 2 = ‖k'‖ ^ 2 := by
    rw [hnorm_k, norm_sq_comb_ouDecayKernelLp_eq A C φ hσ m (t : ℝ) t ξ]
    let F : ℝ → ℝ := fun u ↦
      (σ (φ u m) * ⟪ξ, (NormedSpace.exp ((u - (t : ℝ)) • A)).toEuclideanLin C⟫_ℝ) ^ 2
    have hsub : (fun τ : ℝ ↦
        (σ (φ (-τ + (t : ℝ)) m) *
          ⟪ξ, (NormedSpace.exp ((-τ) • A)).toEuclideanLin C⟫_ℝ) ^ 2) =
        fun τ ↦ F ((t : ℝ) - τ) := by
      ext τ
      simp only [F]
      rw [show -(τ : ℝ) + (t : ℝ) = (t : ℝ) - τ by ring,
        show (t : ℝ) - τ - (t : ℝ) = -τ by ring]
    rw [hsub, intervalIntegral.integral_comp_sub_left F (t : ℝ), sub_self, sub_zero]
  have hnorm_nn_eq : ‖k‖₊ = ‖k'‖₊ := by
    have hsq := (Real.sqrt_inj (sq_nonneg ‖k‖) (sq_nonneg ‖k'‖)).mpr hnorm_eq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsq
    exact NNReal.eq hsq
  have hcf1 : charFun (P.map Z) ξ = charFun (P.map ⇑(hB.wienerIntegralL2 t k)) 1 := by
    rw [charFun_apply, charFun_apply_real, integral_map hZ_meas (by fun_prop),
      integral_map (Lp.stronglyMeasurable _).aemeasurable (by fun_prop)]
    refine integral_congr_ae (hae_Z.mono fun ω hω ↦ ?_)
    dsimp only at hω ⊢
    rw [real_inner_comm, hω, Complex.ofReal_one, one_mul]
  have hcf2 : charFun (P'.map Z') ξ = charFun (P'.map ⇑(hB'.wienerIntegralL2 t k')) 1 := by
    rw [charFun_apply, charFun_apply_real, integral_map hZ'_meas (by fun_prop),
      integral_map (Lp.stronglyMeasurable _).aemeasurable (by fun_prop)]
    refine integral_congr_ae (hae_Z'.mono fun ω' hω' ↦ ?_)
    dsimp only at hω' ⊢
    rw [real_inner_comm, hω', Complex.ofReal_one, one_mul]
  rw [hcf1, hcf2, (hB.hasLaw_wienerIntegralL2 t k).map_eq,
    (hB'.hasLaw_wienerIntegralL2 t k').map_eq, hnorm_nn_eq]

end AsymptoticMerging

end Papers.arxiv_2211_09515
