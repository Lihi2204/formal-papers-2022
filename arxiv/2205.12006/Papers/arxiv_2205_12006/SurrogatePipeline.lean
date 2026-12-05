module

/-
Source paper attribution (adapted work):
Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur, "Neur2SP: Neural Two-Stage
Stochastic Programming," arXiv:2205.12006v2 (2022), https://arxiv.org/abs/2205.12006.
Copyright (c) 2022 Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur. Licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties;
see Section 5 disclaimer of warranties).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source paper.
No endorsement by the original authors or licensor is implied. See README.md.
-/

public import Papers.arxiv_2205_12006.LearningModels
public import Papers.arxiv_2205_12006.MipNNFormulation

/-!
# End-to-End Neur2SP Surrogate Pipeline, Universal Approximation, and Benchmark Recourse Classes

End-to-end formalization integrating the neural learning architectures, mixed-integer neural
network embeddings, universal approximation guarantees, linear-regression baseline separation, and
benchmark two-stage recourse problem classes of Justin Dumouchelle, Rahul Patel, Elias B. Khalil,
and Merve Bodur, *Neur2SP: Neural Two-Stage Stochastic Programming* (`arXiv:2205.12006v2`):

1. **Universal approximation & separation over linear regression (`MIP-LR`)**: conversion from
   `Real.reluRidgeNet` to single-hidden-layer `ReluMLPParams`, uniform universal approximation on
   compact subsets of $\mathbb{R}^{d_0}$, affine surrogates (`affineRecoursePred`,
   `affineSurrogateObj`), exact width-2 ReLU representation of affine maps
   (`ReluMLPParams.ofAffine`), and a concrete two-stage recourse model on $[0, 2]^2$ where `MIP-NN`
   is exact while every affine predictor incurs error at least $1/2$.
2. **Single-Cut & Multi-Cut `MIP-NN` embeddings and optimality transfer**: specializations
   `SingleCutModel.toMipNNParams` ($\Lambda = 1$) and `MultiCutModel.toMipNNParams` ($\Lambda = K$),
   scenario-count independence of Single-Cut variable counts, permutation invariance,
   $2\varepsilon$ suboptimality transfer to value-function and monolithic $\mathrm{EF}(K)$, and
   universal $\varepsilon$-optimal existence theorems on compact domains.
3. **Canonical two-stage benchmark recourse formulations**: `TwoStageRecourseModel` constructors for
   single-source binary `cflpRecourseModel`, binary `invpRecourseModel` and integer
   `invpIntRecourseModel` (`invpIdentityTechMatrix`, `invpCoupledTechMatrix`), binary
   `sslpRecourseModel` (in both SIPLIB server-overflow form and pure-binary unmet-client form
   `sslpBinaryRecourseModel`), and the bilinear MIQCQP $q$-proportion `poolingRecourseModel`
   (expressing profit maximization in negated cost-minimization form), with compactness and
   relatively complete recourse certificates.
4. **Joint intended-domain non-vacuity & exact optimality witness**: a two-dimensional recourse
   program on $[0, 5]^2$ with $K = 2$ distinct equiprobable scenarios, explicit `SingleCutModel` and
   `MultiCutModel` instances, valid Big-$M$ bounds, and global Big-$M$ `MIP-NN` minimizers attaining
   exact value-function and monolithic $\mathrm{EF}(K)$ optimality.

## Main declarations

- **Universal approximation & affine separation**: `ReluMLPParams.ofReluRidgeNet`,
  `ReluMLPParams.eval_ofReluRidgeNet`, `exists_reluMLPParams_abs_sub_lt_of_isCompact`,
  `affineRecoursePred`, `affineSurrogateObj`, `ReluMLPParams.ofAffine`,
  `ReluMLPParams.eval_ofAffine`, `exists_twoStageRecourseModel_mipNN_exact_affine_gap`.
- **Single-Cut & Multi-Cut `MIP-NN` pipeline**: `SingleCutModel.toMipNNParams`,
  `SingleCutModel.toMipNNParams_surrogateObj`, `SingleCutModel.toMipNNParams_comp_perm`,
  `card_singleCut_mipNN_vars_indep_scenarios`, `singleCut_toMipNNParams_ef_suboptimality`,
  `exists_singleCutModel_mipNN_eps_optimal`, `MultiCutModel.toMipNNParams`,
  `MultiCutModel.toMipNNParams_surrogateObj`, `multiCut_toMipNNParams_ef_suboptimality`,
  `exists_multiCutModel_mipNN_eps_optimal`.
- **Benchmark recourse classes**: `cflpRecourseModel`,
  `cflpRecourseModel_relativelyCompleteRecourse`, `invpFirstStageFeasible`,
  `isCompact_invpFirstStageFeasible`, `invpIdentityTechMatrix`, `invpCoupledTechMatrix`,
  `invpCoupledTechMatrix_det_ne_zero`, `invpRecourseModel`,
  `invpRecourseModel_relativelyCompleteRecourse_on_support`, `invpIntRecourseModel`,
  `invpIntRecourseModel_relativelyCompleteRecourse_on_support`, `sslpRecourseModel`,
  `sslpRecourseModel_relativelyCompleteRecourse`, `sslpBinaryRecourseModel`,
  `sslpBinaryRecourseModel_relativelyCompleteRecourse`, `poolDesignDim`, `poolingSrcQual`,
  `poolingDemand`, `poolingRecourseModel`, `poolingRecourseModel_secondStage_nonempty`.
- **Intended-domain witness**: `neur2spWitnessRecourseModel`, `neur2spWitnessSingleCutModel`,
  `neur2spWitnessMultiCutModel`, `endToEnd_neur2sp_intended_domain_witness`.

## Source correspondence

Corresponds to `sections/` (`02_prelim.tex`, `04_methodology.tex`,
`05_setup.tex`, `06_results.tex`, `08_Appendix.tex`) of `arXiv:2205.12006v2`:
- Universal ReLU approximation (`\label{sec:nn_to_mip}`, `\label{app:ms_ds}`):
  `ReluMLPParams.ofReluRidgeNet`, `ReluMLPParams.eval_ofReluRidgeNet`,
  `exists_reluMLPParams_abs_sub_lt_of_isCompact`.
- Embedded linear regressor (`MIP-LR`) & separation (`\label{sec:setup}`, `\label{app:objective}`):
  `affineRecoursePred`, `affineSurrogateObj`, `ReluMLPParams.ofAffine`,
  `ReluMLPParams.eval_ofAffine`, `exists_twoStageRecourseModel_mipNN_exact_affine_gap`.
- End-to-end Single-Cut & Multi-Cut `MIP-NN` pipeline (`\label{sec:methodology_lm}`,
  `\label{sec:methodology_embed}`, `\label{eq:relu_mip}`, `\label{sec:results}`):
  `SingleCutModel.toMipNNParams`, `card_singleCut_mipNN_vars_indep_scenarios`,
  `singleCut_toMipNNParams_ef_suboptimality`, `exists_singleCutModel_mipNN_eps_optimal`,
  `MultiCutModel.toMipNNParams`, `multiCut_toMipNNParams_ef_suboptimality`,
  `exists_multiCutModel_mipNN_eps_optimal`, `neur2spWitnessRecourseModel`,
  `neur2spWitnessSingleCutModel`, `neur2spWitnessMultiCutModel`,
  `endToEnd_neur2sp_intended_domain_witness`.
- Benchmark recourse classes (`\label{tab:problem_summary}`, `\label{app:spp}`,
  `\label{app:spp_cflp}`, `\label{app:spp_invp}`, `\label{app:spp_sslp}`, `\label{app:spp_pp}`):
  `cflpRecourseModel`, `cflpRecourseModel_relativelyCompleteRecourse`, `invpFirstStageFeasible`,
  `isCompact_invpFirstStageFeasible`, `invpIdentityTechMatrix`, `invpCoupledTechMatrix`,
  `invpCoupledTechMatrix_det_ne_zero`, `invpRecourseModel`,
  `invpRecourseModel_relativelyCompleteRecourse_on_support`, `invpIntRecourseModel`,
  `invpIntRecourseModel_relativelyCompleteRecourse_on_support`, `sslpRecourseModel`,
  `sslpRecourseModel_relativelyCompleteRecourse`, `sslpBinaryRecourseModel`,
  `sslpBinaryRecourseModel_relativelyCompleteRecourse`, `poolingRecourseModel`,
  `poolingRecourseModel_secondStage_nonempty`.
-/

@[expose] public section

open Matrix Optimization
open scoped RealInnerProductSpace

namespace Papers.arxiv_2205_12006

/-! ### 1. Universal Approximation for `ReluMLPParams` and Separation over Linear Regression -/

section UniversalApproximationAndAffineBaseline

/-- Converts shallow ReLU ridge network parameters `(c, w, b, bias)` of width `N` on
`EuclideanSpace ℝ (Fin d₀)` into a single-hidden-layer `ReluMLPParams d₀ 0 (fun _ ↦ N)`. -/
def ReluMLPParams.ofReluRidgeNet {d₀ N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d₀)) (b : Fin N → ℝ) (bias : ℝ) :
    ReluMLPParams d₀ 0 (fun _ ↦ N) :=
  { inputWeight := Matrix.of fun j i ↦ (w j).ofLp i, inputBias := b,
    hiddenWeight := Fin.elim0, hiddenBias := Fin.elim0, outputWeight := c, outputBias := bias }
theorem ReluMLPParams.ofReluRidgeNet_def {d₀ N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d₀)) (b : Fin N → ℝ) (bias : ℝ) :
    ReluMLPParams.ofReluRidgeNet c w b bias =
      { inputWeight := Matrix.of fun j i ↦ (w j).ofLp i, inputBias := b,
        hiddenWeight := Fin.elim0, hiddenBias := Fin.elim0,
        outputWeight := c, outputBias := bias } := rfl

@[simp, grind =] theorem ReluMLPParams.eval_ofReluRidgeNet {d₀ N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d₀)) (b : Fin N → ℝ) (bias : ℝ) (α : Fin d₀ → ℝ) :
    (ReluMLPParams.ofReluRidgeNet c w b bias).eval α =
      Real.reluRidgeNet c w b bias (WithLp.toLp 2 α) := by
  let θ := ReluMLPParams.ofReluRidgeNet c w b bias
  have hLast : (Fin.last 0 : Fin 1) = 0 := rfl
  rw [θ.eval_eq_sum_add, Real.reluRidgeNet_def, hLast, add_comm bias]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [θ.evalHidden_zero_apply α j]; congr 1; congr 1
  simp only [θ, ofReluRidgeNet_def, of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact congrArg (· + b j) (Finset.sum_congr rfl fun i _ ↦ mul_comm ((w j).ofLp i) (α i))

/-- Universal approximation for single-hidden-layer `ReluMLPParams`: for any compact subset
`K ⊆ (Fin d₀ → ℝ)`, continuous `f : (Fin d₀ → ℝ) → ℝ` on `K`, and `0 < ε`, there exist a width `N`
and `θ : ReluMLPParams d₀ 0 (fun _ ↦ N)` uniformly approximating `f` within `ε` across `K`. -/
theorem exists_reluMLPParams_abs_sub_lt_of_isCompact {d₀ : ℕ} {K : Set (Fin d₀ → ℝ)}
    (hK : IsCompact K) {f : (Fin d₀ → ℝ) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (θ : ReluMLPParams d₀ 0 (fun _ ↦ N)), ∀ α ∈ K, |θ.eval α - f α| < ε := by
  let e : EuclideanSpace ℝ (Fin d₀) ≃L[ℝ] (Fin d₀ → ℝ) := EuclideanSpace.equiv (Fin d₀) ℝ
  have hfEuc : ContinuousOn (f ∘ e) (e.symm '' K) :=
    hf.comp e.continuous.continuousOn (by rintro _ ⟨α, hα, rfl⟩; simpa using hα)
  obtain ⟨N, c, w, b, bias, hApprox⟩ :=
    Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact
      (hK.image e.symm.continuous) hfEuc hε
  refine ⟨N, ReluMLPParams.ofReluRidgeNet c w b bias, fun α hα ↦ ?_⟩
  have hBound := hApprox (e.symm α) ⟨α, hα, rfl⟩
  have hSymm : e.symm α = WithLp.toLp 2 α := rfl
  have hApp : (f ∘ e) (e.symm α) = f α := by simp
  rw [hApp, hSymm, abs_sub_comm] at hBound
  simpa only [ReluMLPParams.eval_ofReluRidgeNet] using hBound

/-- Affine recourse predictor `wX ⬝ᵥ x + wCtx ⬝ᵥ ctx + b₀` modeling an embedded linear regressor on
concatenated first-stage decisions `x` and scenario/context features `ctx`. -/
def affineRecoursePred {n dCtx : ℕ} (wX : Fin n → ℝ) (wCtx : Fin dCtx → ℝ) (b₀ : ℝ)
    (x : Fin n → ℝ) (ctx : Fin dCtx → ℝ) : ℝ := wX ⬝ᵥ x + wCtx ⬝ᵥ ctx + b₀
theorem affineRecoursePred_def {n dCtx : ℕ} (wX : Fin n → ℝ) (wCtx : Fin dCtx → ℝ) (b₀ : ℝ)
    (x : Fin n → ℝ) (ctx : Fin dCtx → ℝ) :
    affineRecoursePred wX wCtx b₀ x ctx = wX ⬝ᵥ x + wCtx ⬝ᵥ ctx + b₀ := rfl
@[simp, grind =] theorem affineRecoursePred_apply {n dCtx : ℕ} (wX : Fin n → ℝ)
    (wCtx : Fin dCtx → ℝ) (b₀ : ℝ) (x : Fin n → ℝ) (ctx : Fin dCtx → ℝ) :
    affineRecoursePred wX wCtx b₀ x ctx = wX ⬝ᵥ x + wCtx ⬝ᵥ ctx + b₀ := rfl

/-- Embedded linear-regression two-stage surrogate objective
`c ⬝ᵥ x + ∑ k, p k * affineRecoursePred wX wCtx b₀ x (ξ k)`. -/
def affineSurrogateObj {n dCtx K : ℕ} (c : Fin n → ℝ) (p : Fin K → ℝ)
    (ξ : Fin K → Fin dCtx → ℝ) (wX : Fin n → ℝ) (wCtx : Fin dCtx → ℝ) (b₀ : ℝ)
    (x : Fin n → ℝ) : ℝ := c ⬝ᵥ x + ∑ k : Fin K, p k * affineRecoursePred wX wCtx b₀ x (ξ k)
theorem affineSurrogateObj_def {n dCtx K : ℕ} (c : Fin n → ℝ) (p : Fin K → ℝ)
    (ξ : Fin K → Fin dCtx → ℝ) (wX : Fin n → ℝ) (wCtx : Fin dCtx → ℝ) (b₀ : ℝ) (x : Fin n → ℝ) :
    affineSurrogateObj c p ξ wX wCtx b₀ x =
      c ⬝ᵥ x + ∑ k : Fin K, p k * affineRecoursePred wX wCtx b₀ x (ξ k) := rfl
@[simp, grind =] theorem affineSurrogateObj_apply {n dCtx K : ℕ} (c : Fin n → ℝ) (p : Fin K → ℝ)
    (ξ : Fin K → Fin dCtx → ℝ) (wX : Fin n → ℝ) (wCtx : Fin dCtx → ℝ) (b₀ : ℝ) (x : Fin n → ℝ) :
    affineSurrogateObj c p ξ wX wCtx b₀ x =
      c ⬝ᵥ x + ∑ k : Fin K, p k * affineRecoursePred wX wCtx b₀ x (ξ k) := rfl

/-- Exact width-2 single-hidden-layer ReLU representation of any affine functional `α ↦ w ⬝ᵥ α + b₀`
via `w ⬝ᵥ α = ReLU(w ⬝ᵥ α) - ReLU(-(w ⬝ᵥ α))`. -/
def ReluMLPParams.ofAffine {d₀ : ℕ} (w : Fin d₀ → ℝ) (b₀ : ℝ) : ReluMLPParams d₀ 0 (fun _ ↦ 2) :=
  { inputWeight := Matrix.of fun j i ↦ if j = 0 then w i else -w i, inputBias := 0,
    hiddenWeight := Fin.elim0, hiddenBias := Fin.elim0, outputWeight := ![1, -1], outputBias := b₀ }
theorem ReluMLPParams.ofAffine_def {d₀ : ℕ} (w : Fin d₀ → ℝ) (b₀ : ℝ) :
    ReluMLPParams.ofAffine w b₀ =
      { inputWeight := Matrix.of fun j i ↦ if j = 0 then w i else -w i, inputBias := 0,
        hiddenWeight := Fin.elim0, hiddenBias := Fin.elim0,
        outputWeight := ![1, -1], outputBias := b₀ } := rfl

@[simp, grind =] theorem ReluMLPParams.eval_ofAffine {d₀ : ℕ} (w : Fin d₀ → ℝ) (b₀ : ℝ)
    (α : Fin d₀ → ℝ) : (ReluMLPParams.ofAffine w b₀).eval α = w ⬝ᵥ α + b₀ := by
  let θ := ReluMLPParams.ofAffine w b₀
  have hLast : (Fin.last 0 : Fin 1) = 0 := rfl
  rw [θ.eval_eq_sum_add, hLast, Fin.sum_univ_two, θ.evalHidden_zero_apply α 0,
    θ.evalHidden_zero_apply α 1]
  have hPos : (∑ i : Fin d₀, θ.inputWeight 0 i * α i + θ.inputBias 0) = w ⬝ᵥ α := by
    simp [θ, ofAffine_def, dotProduct]
  have hNeg : (∑ i : Fin d₀, θ.inputWeight 1 i * α i + θ.inputBias 1) = -(w ⬝ᵥ α) := by
    simp [θ, ofAffine_def, dotProduct, Finset.sum_neg_distrib]
  have hOut : θ.outputWeight 0 = 1 ∧ θ.outputWeight 1 = -1 ∧ θ.outputBias = b₀ := ⟨rfl, rfl, rfl⟩
  rw [hPos, hNeg, hOut.1, hOut.2.1, hOut.2.2]; linarith [Real.relu_sub_relu_neg (w ⬝ᵥ α)]

/-- Strict expressivity separation between single-hidden-layer `ReluMLPParams` and embedded linear
regression: there exists a concrete two-stage recourse model `P` on `[0, 2]^2` with scenario `ξ₀`
and a width-2 single-hidden-layer ReLU predictor `θ` achieving zero recourse approximation error on
`P.firstStageFeasible`, whereas every affine predictor incurs error at least `1 / 2`. -/
theorem exists_twoStageRecourseModel_mipNN_exact_affine_gap :
    ∃ (P : TwoStageRecourseModel 2 (Fin 2 → ℝ) ℝ) (ξ₀ : Fin 2 → ℝ)
      (θ : ReluMLPParams (2 + 2) 0 (fun _ ↦ 2)),
      P.firstStageFeasible = {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 2} ∧
      (∀ x ∈ P.firstStageFeasible, θ.eval (Fin.append x ξ₀) = P.recourseValue x ξ₀) ∧
      ∀ (wX : Fin 2 → ℝ) (wCtx : Fin 2 → ℝ) (b₀ : ℝ), ∃ x ∈ P.firstStageFeasible,
        (1 / 2 : ℝ) ≤ |affineRecoursePred wX wCtx b₀ x ξ₀ - P.recourseValue x ξ₀| := by
  let P : TwoStageRecourseModel 2 (Fin 2 → ℝ) ℝ :=
    { firstStageCost := ![0, 0], firstStageFeasible := {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 2},
      secondStageFeasible := fun x ξ ↦ {y : ℝ | x 0 - ξ 0 ≤ y ∧ ξ 0 - x 0 ≤ y},
      secondStageCost := fun y _ ↦ y }
  let ξ₀ : Fin 2 → ℝ := ![1, 0]
  let θ : ReluMLPParams (2 + 2) 0 (fun _ ↦ 2) :=
    { inputWeight := Matrix.of fun j i ↦ if j = 0 then ![1, 0, -1, 0] i else ![-1, 0, 1, 0] i
      inputBias := 0, hiddenWeight := Fin.elim0, hiddenBias := Fin.elim0,
      outputWeight := ![1, 1], outputBias := 0 }
  have hRecVal : ∀ x : Fin 2 → ℝ, P.recourseValue x ξ₀ = |x 0 - 1| := fun x ↦ by
    refine P.recourseValue_eq_of_isMinOn
      ⟨by simp [ξ₀], by simp [ξ₀, neg_sub]⟩ (isMinOn_iff.mpr fun y hy ↦ ?_)
    obtain ⟨h1, h2⟩ : x 0 - 1 ≤ y ∧ 1 - x 0 ≤ y := hy; exact abs_le.mpr ⟨by linarith, h1⟩
  refine ⟨P, ξ₀, θ, rfl, fun x _ ↦ ?_, fun wX wCtx b₀ ↦ ?_⟩
  · rw [hRecVal x]; have hLast : (Fin.last 0 : Fin 1) = 0 := rfl
    let α := Fin.append x ξ₀
    have hα : α 0 = x 0 ∧ α 1 = x 1 ∧ α 2 = 1 ∧ α 3 = 0 :=
      ⟨Fin.append_left x ξ₀ 0, Fin.append_left x ξ₀ 1,
        Fin.append_right x ξ₀ 0, Fin.append_right x ξ₀ 1⟩
    rw [θ.eval_eq_sum_add, hLast, Fin.sum_univ_two, θ.evalHidden_zero_apply α 0,
      θ.evalHidden_zero_apply α 1]
    have hp0 : (∑ i : Fin (2 + 2), θ.inputWeight 0 i * α i + θ.inputBias 0) = x 0 - 1 := by
      rw [Fin.sum_univ_four, hα.1, hα.2.1, hα.2.2.1, hα.2.2.2]; norm_num [θ]; ring
    have hp1 : (∑ i : Fin (2 + 2), θ.inputWeight 1 i * α i + θ.inputBias 1) = -(x 0 - 1) := by
      rw [Fin.sum_univ_four, hα.1, hα.2.1, hα.2.2.1, hα.2.2.2]; norm_num [θ]; ring
    have hOut : θ.outputWeight 0 = 1 ∧ θ.outputWeight 1 = 1 ∧ θ.outputBias = 0 := ⟨rfl, rfl, rfl⟩
    rw [hp0, hp1, hOut.1, hOut.2.1, hOut.2.2]; linarith [Real.relu_add_relu_neg (x 0 - 1)]
  · by_contra hNot; push Not at hNot
    let x₀ : Fin 2 → ℝ := ![0, 0]; let x₁ : Fin 2 → ℝ := ![1, 0]; let x₂ : Fin 2 → ℝ := ![2, 0]
    have hb₀ := abs_lt.mp (hNot x₀ (fun i ↦ by fin_cases i <;> norm_num [x₀]))
    have hb₁ := abs_lt.mp (hNot x₁ (fun i ↦ by fin_cases i <;> norm_num [x₁]))
    have hb₂ := abs_lt.mp (hNot x₂ (fun i ↦ by fin_cases i <;> norm_num [x₂]))
    rw [hRecVal x₀, show |(x₀ 0 - 1 : ℝ)| = 1 by norm_num [x₀]] at hb₀
    rw [hRecVal x₁, show |(x₁ 0 - 1 : ℝ)| = 0 by norm_num [x₁]] at hb₁
    rw [hRecVal x₂, show |(x₂ 0 - 1 : ℝ)| = 1 by norm_num [x₂]] at hb₂
    have hLin : affineRecoursePred wX wCtx b₀ x₀ ξ₀ + affineRecoursePred wX wCtx b₀ x₂ ξ₀ =
        2 * affineRecoursePred wX wCtx b₀ x₁ ξ₀ := by
      simp only [affineRecoursePred_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, x₀, x₁, x₂]; ring
    linarith [hb₀.1, hb₂.1, hb₁.2, hLin]

end UniversalApproximationAndAffineBaseline

/-! ### 2. End-to-End `SingleCutModel` and `MultiCutModel` `MIP-NN` Embeddings & Optimality -/

section SurrogateMipEmbeddings

private lemma continuous_append_pair {n m : ℕ} :
    Continuous (fun xξ : (Fin n → ℝ) × (Fin m → ℝ) ↦ Fin.append xξ.1 xξ.2) := by
  rw [continuous_pi_iff]; intro i
  refine Fin.addCases (fun i₀ ↦ ?_) (fun j₀ ↦ ?_) i
  · rw [show (fun xξ : (Fin n → ℝ) × (Fin m → ℝ) ↦ Fin.append xξ.1 xξ.2 (Fin.castAdd m i₀)) =
      fun xξ ↦ xξ.1 i₀ from funext fun xξ ↦ Fin.append_left xξ.1 xξ.2 i₀]; fun_prop
  · rw [show (fun xξ : (Fin n → ℝ) × (Fin m → ℝ) ↦ Fin.append xξ.1 xξ.2 (Fin.natAdd n j₀)) =
      fun xξ ↦ xξ.2 j₀ from funext fun xξ ↦ Fin.append_right xξ.1 xξ.2 j₀]; fun_prop

private lemma continuous_append_const_right {n m : ℕ} (e : Fin m → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ Fin.append x e) :=
  continuous_append_pair.comp (continuous_id.prodMk continuous_const)

private lemma continuous_proj_left {n m : ℕ} :
    Continuous (fun α : Fin (n + m) → ℝ ↦ fun i : Fin n ↦ α (Fin.castAdd m i)) :=
  continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i)

private lemma continuous_proj_right {n m : ℕ} :
    Continuous (fun α : Fin (n + m) → ℝ ↦ fun j : Fin m ↦ α (Fin.natAdd n j)) :=
  continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j)

section SingleCutEmbedding
variable {n dΞ dLat dEmb ℓ K : ℕ} {d : Fin (ℓ + 1) → ℕ}
  (M : SingleCutModel n dΞ dLat dEmb ℓ d) (c : Fin n → ℝ) (X : Set (Fin n → ℝ))
  (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ)

/-- Specialization of `MipNNParams` (`Λ = 1`) embedding a `SingleCutModel` on first-stage cost `c`,
feasible set `X`, and `K`-scenario set `(p, ξ)` via unit prediction weight and the fixed DeepSets
scenario-set embedding `M.scenarioSetEmbedding p ξ`. -/
noncomputable def SingleCutModel.toMipNNParams : MipNNParams n dEmb 1 ℓ d :=
  { firstStageCost := c, firstStageFeasible := X, weights := fun _ ↦ 1,
    contexts := fun _ ↦ M.scenarioSetEmbedding p ξ, network := M.predictor }
theorem SingleCutModel.toMipNNParams_def : M.toMipNNParams c X p ξ =
    { firstStageCost := c, firstStageFeasible := X, weights := fun _ ↦ 1,
      contexts := fun _ ↦ M.scenarioSetEmbedding p ξ, network := M.predictor } := rfl
@[simp, grind =] theorem SingleCutModel.toMipNNParams_firstStageCost :
    (M.toMipNNParams c X p ξ).firstStageCost = c := rfl
@[simp, grind =] theorem SingleCutModel.toMipNNParams_firstStageFeasible :
    (M.toMipNNParams c X p ξ).firstStageFeasible = X := rfl
@[simp, grind =] theorem SingleCutModel.toMipNNParams_weights (lam : Fin 1) :
    (M.toMipNNParams c X p ξ).weights lam = 1 := rfl
@[simp, grind =] theorem SingleCutModel.toMipNNParams_contexts (lam : Fin 1) :
    (M.toMipNNParams c X p ξ).contexts lam = M.scenarioSetEmbedding p ξ := rfl
@[simp, grind =] theorem SingleCutModel.toMipNNParams_network :
    (M.toMipNNParams c X p ξ).network = M.predictor := rfl
@[simp, grind =] theorem SingleCutModel.toMipNNParams_surrogateObj (x : Fin n → ℝ) :
    (M.toMipNNParams c X p ξ).surrogateObj x = M.surrogateObj c p ξ x := by
  rw [MipNNParams.surrogateObj_def, M.surrogateObj_def, M.predict_def]; simp

/-- Permutation invariance of the Single-Cut `MIP-NN` parameter bundle under simultaneous scenario
relabeling by `π : Equiv.Perm (Fin K)`. -/
theorem SingleCutModel.toMipNNParams_comp_perm (π : Equiv.Perm (Fin K)) :
    M.toMipNNParams c X (p ∘ π) (ξ ∘ π) = M.toMipNNParams c X p ξ := by
  rw [toMipNNParams_def, toMipNNParams_def, M.scenarioSetEmbedding_comp_perm]
end SingleCutEmbedding

/-- Scenario-count independence of Single-Cut `MIP-NN` auxiliary variable counts (`Λ = 1`) for any
hidden-layer architecture `d : Fin (ℓ + 1) → ℕ`. -/
theorem card_singleCut_mipNN_vars_indep_scenarios {ℓ : ℕ} (d : Fin (ℓ + 1) → ℕ) :
    Fintype.card (MipNNBinaryVarIdx 1 ℓ d) = totalHiddenUnits d ∧
      Fintype.card (MipNNHiddenContVarIdx 1 ℓ d) = 2 * totalHiddenUnits d ∧
      Fintype.card (MipNNOutputVarIdx 1) = 1 := by
  rw [card_mipNNBinaryVarIdx, card_mipNNHiddenContVarIdx, card_mipNNOutputVarIdx]; omega

/-- End-to-end Single-Cut `MIP-NN` existence and suboptimality transfer to value-function and
monolithic extensive forms `EF(K)` on a nonempty compact first-stage domain with nonnegative
scenario weights, relatively complete recourse, bounded-below scenario fibers, and uniform
expected-recourse prediction error `ε`. -/
theorem singleCut_toMipNNParams_ef_suboptimality {n dΞ dLat dEmb ℓ K : ℕ} {d : Fin (ℓ + 1) → ℕ}
    {Y : Type*} (M : SingleCutModel n dΞ dLat dEmb ℓ d) (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y)
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {ε : ℝ} (hCompact : IsCompact P.firstStageFeasible)
    (hNe : P.firstStageFeasible.Nonempty) (hp : ∀ k : Fin K, 0 ≤ p k)
    (hRec : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K, (P.secondStageFeasible x (ξ k)).Nonempty)
    (hBddFiber : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K,
      BddBelow ((fun y ↦ P.secondStageCost y (ξ k)) '' P.secondStageFeasible x (ξ k)))
    (hErr : ∀ x ∈ P.firstStageFeasible, |M.predict p ξ x - P.efRecourse p ξ x| ≤ ε) :
    (∃ sol ∈ (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet,
      IsMinOn (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).mipNNObj
        (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet sol) ∧
    ∀ sol ∈ (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet,
      IsMinOn (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).mipNNObj
        (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet sol →
      sol.x ∈ P.firstStageFeasible ∧
      |(M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).mipNNObj sol -
        P.efValueObj p ξ sol.x| ≤ ε ∧
      P.expectedObjective (discreteScenarioMeasure p ξ) sol.x = P.efValueObj p ξ sol.x ∧
      (∀ xOpt ∈ P.firstStageFeasible, P.efValueObj p ξ sol.x - P.efValueObj p ξ xOpt ≤ 2 * ε) ∧
      (∀ xy ∈ P.monolithicEFFeasibleSet ξ,
        P.efValueObj p ξ sol.x ≤ P.monolithicEFObj p ξ xy + 2 * ε) ∧
      (P.monolithicEFFeasibleSet ξ).Nonempty := by
  let mip := M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ
  have hw : ∀ lam : Fin 1, 0 ≤ mip.weights lam := fun _ ↦ by simp [mip]
  obtain ⟨sol₀, hSol₀Feas, hSol₀Min, _, _⟩ :=
    exists_isMinOn_mipNNObj_of_isCompact (M := mip) hCompact hNe hw
  have hApprox : ∀ x ∈ P.firstStageFeasible, |mip.surrogateObj x - P.efValueObj p ξ x| ≤ ε :=
    fun x hx ↦ SingleCutModel.toMipNNParams_surrogateObj M _ _ p ξ x ▸
      M.abs_surrogateObj_sub_efValueObj_le P (hErr x hx)
  refine ⟨⟨sol₀, hSol₀Feas, hSol₀Min⟩, fun sol hSolFeas hSolMin ↦ ?_⟩
  obtain ⟨hMipFeas, _, hObjEq⟩ := (isMinOn_mipNNObj_iff hw).mp ⟨hSolFeas, hSolMin⟩
  have hGapX : ∀ xOpt ∈ P.firstStageFeasible,
      P.efValueObj p ξ sol.x - P.efValueObj p ξ xOpt ≤ 2 * ε := fun _ hxOpt ↦
    (efValueObj_sub_le_two_mul_of_isMinOn_mipNNObj rfl hw hApprox hSolFeas hSolMin hxOpt).2
  refine ⟨hMipFeas.x_mem_firstStageFeasible,
    hObjEq ▸ hApprox sol.x hMipFeas.x_mem_firstStageFeasible,
    expectedObjective_discreteScenarioMeasure P ξ sol.x hp, hGapX, fun xy hxy ↦ ?_,
    (monolithicEFFeasibleSet_nonempty_iff hRec).mpr hNe⟩
  have hFeasXY := TwoStageRecourseModel.mem_monolithicEFFeasibleSet_iff.mp hxy
  have hxXY := (TwoStageRecourseModel.isMonolithicEFFeasible_iff.mp hFeasXY).1
  linarith [efValueObj_le_monolithicEFObj hFeasXY hp (hBddFiber xy.1 hxXY), hGapX xy.1 hxXY]

/-- Universal Single-Cut `MIP-NN` `ε`-optimality: on a nonempty compact first-stage feasible set
with nonnegative scenario weights and continuous `P.efRecourse p ξ`, for any `0 < ε` and arbitrary
`scenarioEncoder` and `postAggregator` maps there exist a width `N`, a single-hidden-layer
`M : SingleCutModel n dΞ dLat dEmb 0 (fun _ ↦ N)` retaining those embedding maps, and a global
`MIP-NN` minimizer `sol` whose `sol.x` is `ε`-optimal for `P.efValueObj p ξ`. -/
theorem exists_singleCutModel_mipNN_eps_optimal {n dΞ dLat dEmb K : ℕ} {Y : Type*}
    (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y) {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {ε : ℝ}
    (hCompact : IsCompact P.firstStageFeasible) (hNe : P.firstStageFeasible.Nonempty)
    (hp : ∀ k : Fin K, 0 ≤ p k) (hCont : ContinuousOn (P.efRecourse p ξ) P.firstStageFeasible)
    (hε : 0 < ε) (scenarioEncoder : ℝ × (Fin dΞ → ℝ) → Fin dLat → ℝ)
    (postAggregator : (Fin dLat → ℝ) → Fin dEmb → ℝ) :
    ∃ (N : ℕ) (M : SingleCutModel n dΞ dLat dEmb 0 (fun _ ↦ N))
      (sol : MipNNSolution n 1 0 (fun _ ↦ N)),
      M.scenarioEncoder = scenarioEncoder ∧ M.postAggregator = postAggregator ∧
      sol ∈ (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet ∧
      IsMinOn (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).mipNNObj
        (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet sol ∧
      sol.x ∈ P.firstStageFeasible ∧
      P.expectedObjective (discreteScenarioMeasure p ξ) sol.x = P.efValueObj p ξ sol.x ∧
      ∀ xOpt ∈ P.firstStageFeasible, P.efValueObj p ξ sol.x - P.efValueObj p ξ xOpt ≤ ε := by
  let e := postAggregator (fun j ↦ (∑ k : Fin K, scenarioEncoder (p k, ξ k) j) / (K : ℝ))
  let g : (Fin (n + dEmb) → ℝ) → ℝ := fun α ↦ P.efRecourse p ξ (fun i ↦ α (Fin.castAdd dEmb i))
  have hContG : ContinuousOn g ((fun x ↦ Fin.append x e) '' P.firstStageFeasible) :=
    hCont.comp continuous_proj_left.continuousOn
      (by rintro _ ⟨x, hx, rfl⟩; simpa [funext fun i : Fin n ↦ Fin.append_left x e i] using hx)
  obtain ⟨N, θ, hθ⟩ := exists_reluMLPParams_abs_sub_lt_of_isCompact
    (hCompact.image (continuous_append_const_right e)) hContG (half_pos hε)
  let M : SingleCutModel n dΞ dLat dEmb 0 (fun _ ↦ N) :=
    { scenarioEncoder := scenarioEncoder, postAggregator := postAggregator, predictor := θ }
  let mip := M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ
  have hw : ∀ lam : Fin 1, 0 ≤ mip.weights lam := fun _ ↦ by simp [mip]
  obtain ⟨sol, hSolFeas, hSolMin, _, _⟩ :=
    exists_isMinOn_mipNNObj_of_isCompact (M := mip) hCompact hNe hw
  have hApprox : ∀ x ∈ P.firstStageFeasible, |mip.surrogateObj x - P.efValueObj p ξ x| ≤ ε / 2 := by
    intro x hx; rw [SingleCutModel.toMipNNParams_surrogateObj]
    refine M.abs_surrogateObj_sub_efValueObj_le P ?_
    have hG : g (Fin.append x e) = P.efRecourse p ξ x :=
      congrArg (P.efRecourse p ξ) (funext fun i ↦ Fin.append_left x e i)
    rw [M.predict_def, show M.scenarioSetEmbedding p ξ = e from rfl, ← hG]
    exact (hθ (Fin.append x e) ⟨x, hx, rfl⟩).le
  refine ⟨N, M, sol, rfl, rfl, hSolFeas, hSolMin,
    (MipNNParams.mem_feasibleSet_iff.mp hSolFeas).x_mem_firstStageFeasible,
    expectedObjective_discreteScenarioMeasure P ξ sol.x hp, fun xOpt hxOpt ↦ ?_⟩
  linarith [(efValueObj_sub_le_two_mul_of_isMinOn_mipNNObj rfl hw hApprox hSolFeas hSolMin hxOpt).2]

section MultiCutEmbedding
variable {n dΞ ℓ K : ℕ} {d : Fin (ℓ + 1) → ℕ}
  (M : MultiCutModel n dΞ ℓ d) (c : Fin n → ℝ) (X : Set (Fin n → ℝ))
  (p : Fin K → ℝ) (ξ : Fin K → Fin dΞ → ℝ)

/-- Specialization of `MipNNParams` (`Λ = K`) embedding a `MultiCutModel` on first-stage cost `c`,
feasible set `X`, scenario weights `p`, and scenario realizations `ξ`. -/
def MultiCutModel.toMipNNParams : MipNNParams n dΞ K ℓ d :=
  { firstStageCost := c, firstStageFeasible := X, weights := p, contexts := ξ,
    network := M.predictor }
theorem MultiCutModel.toMipNNParams_def : M.toMipNNParams c X p ξ =
    { firstStageCost := c, firstStageFeasible := X, weights := p,
      contexts := ξ, network := M.predictor } := rfl
@[simp, grind =] theorem MultiCutModel.toMipNNParams_firstStageCost :
    (M.toMipNNParams c X p ξ).firstStageCost = c := rfl
@[simp, grind =] theorem MultiCutModel.toMipNNParams_firstStageFeasible :
    (M.toMipNNParams c X p ξ).firstStageFeasible = X := rfl
@[simp, grind =] theorem MultiCutModel.toMipNNParams_weights :
    (M.toMipNNParams c X p ξ).weights = p := rfl
@[simp, grind =] theorem MultiCutModel.toMipNNParams_contexts :
    (M.toMipNNParams c X p ξ).contexts = ξ := rfl
@[simp, grind =] theorem MultiCutModel.toMipNNParams_network :
    (M.toMipNNParams c X p ξ).network = M.predictor := rfl
@[simp, grind =] theorem MultiCutModel.toMipNNParams_surrogateObj (x : Fin n → ℝ) :
    (M.toMipNNParams c X p ξ).surrogateObj x = M.surrogateObj c p ξ x := by
  rw [MipNNParams.surrogateObj_def, M.surrogateObj_def, M.predictExpected_apply]; simp
end MultiCutEmbedding

/-- End-to-end Multi-Cut `MIP-NN` existence and suboptimality transfer to value-function and
monolithic extensive forms `EF(K)` under nonnegative scenario weights `p`, relatively complete
recourse, bounded-below scenario fibers, and per-scenario recourse prediction error bounds `ε k`. -/
theorem multiCut_toMipNNParams_ef_suboptimality {n dΞ ℓ K : ℕ} {d : Fin (ℓ + 1) → ℕ} {Y : Type*}
    (M : MultiCutModel n dΞ ℓ d) (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y)
    {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ} {ε : Fin K → ℝ}
    (hCompact : IsCompact P.firstStageFeasible) (hNe : P.firstStageFeasible.Nonempty)
    (hp : ∀ k : Fin K, 0 ≤ p k)
    (hRec : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K, (P.secondStageFeasible x (ξ k)).Nonempty)
    (hBddFiber : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K,
      BddBelow ((fun y ↦ P.secondStageCost y (ξ k)) '' P.secondStageFeasible x (ξ k)))
    (hErr : ∀ x ∈ P.firstStageFeasible,
      ∀ k : Fin K, |M.predictScenario x (ξ k) - P.recourseValue x (ξ k)| ≤ ε k) :
    (∃ sol ∈ (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet,
      IsMinOn (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).mipNNObj
        (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet sol) ∧
    ∀ sol ∈ (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet,
      IsMinOn (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).mipNNObj
        (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet sol →
      sol.x ∈ P.firstStageFeasible ∧
      |(M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).mipNNObj sol -
        P.efValueObj p ξ sol.x| ≤ ∑ k : Fin K, p k * ε k ∧
      P.expectedObjective (discreteScenarioMeasure p ξ) sol.x = P.efValueObj p ξ sol.x ∧
      (∀ xOpt ∈ P.firstStageFeasible,
        P.efValueObj p ξ sol.x - P.efValueObj p ξ xOpt ≤ 2 * ∑ k : Fin K, p k * ε k) ∧
      (∀ xy ∈ P.monolithicEFFeasibleSet ξ,
        P.efValueObj p ξ sol.x ≤ P.monolithicEFObj p ξ xy + 2 * ∑ k : Fin K, p k * ε k) ∧
      (P.monolithicEFFeasibleSet ξ).Nonempty := by
  let mip := M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ
  obtain ⟨sol₀, hSol₀Feas, hSol₀Min, _, _⟩ :=
    exists_isMinOn_mipNNObj_of_isCompact (M := mip) hCompact hNe hp
  have hApprox : ∀ x ∈ P.firstStageFeasible,
      |mip.surrogateObj x - P.efValueObj p ξ x| ≤ ∑ k : Fin K, p k * ε k :=
    fun x hx ↦ MultiCutModel.toMipNNParams_surrogateObj M _ _ p ξ x ▸
      M.abs_surrogateObj_sub_efValueObj_le P hp (hErr x hx)
  refine ⟨⟨sol₀, hSol₀Feas, hSol₀Min⟩, fun sol hSolFeas hSolMin ↦ ?_⟩
  obtain ⟨hMipFeas, _, hObjEq⟩ := (isMinOn_mipNNObj_iff (M := mip) hp).mp ⟨hSolFeas, hSolMin⟩
  have hGapX : ∀ xOpt ∈ P.firstStageFeasible,
      P.efValueObj p ξ sol.x - P.efValueObj p ξ xOpt ≤ 2 * ∑ k : Fin K, p k * ε k := fun _ hxOpt ↦
    (efValueObj_sub_le_two_mul_of_isMinOn_mipNNObj rfl hp hApprox hSolFeas hSolMin hxOpt).2
  refine ⟨hMipFeas.x_mem_firstStageFeasible,
    hObjEq ▸ hApprox sol.x hMipFeas.x_mem_firstStageFeasible,
    expectedObjective_discreteScenarioMeasure P ξ sol.x hp, hGapX, fun xy hxy ↦ ?_,
    (monolithicEFFeasibleSet_nonempty_iff hRec).mpr hNe⟩
  have hFeasXY := TwoStageRecourseModel.mem_monolithicEFFeasibleSet_iff.mp hxy
  have hxXY := (TwoStageRecourseModel.isMonolithicEFFeasible_iff.mp hFeasXY).1
  linarith [efValueObj_le_monolithicEFObj hFeasXY hp (hBddFiber xy.1 hxXY), hGapX xy.1 hxXY]

/-- Universal Multi-Cut `MIP-NN` `ε`-optimality: if `P.firstStageFeasible` is nonempty compact,
`SΞ` is a compact scenario support containing all `ξ k`, `p` is a probability weight vector
(`0 ≤ p k` and `∑ k, p k = 1`), and `(x, ξ') ↦ P.recourseValue x ξ'` is continuous on
`P.firstStageFeasible ×ˢ SΞ`, then for every `0 < ε` there exist a width `N`, a single-hidden-layer
`M : MultiCutModel n dΞ 0 (fun _ ↦ N)`, and a global `MIP-NN` minimizer `sol` whose `sol.x` is
`ε`-optimal for `P.efValueObj p ξ`. -/
theorem exists_multiCutModel_mipNN_eps_optimal {n dΞ K : ℕ} {Y : Type*}
    (P : TwoStageRecourseModel n (Fin dΞ → ℝ) Y) {p : Fin K → ℝ} {ξ : Fin K → Fin dΞ → ℝ}
    {SΞ : Set (Fin dΞ → ℝ)} {ε : ℝ} (hCompactX : IsCompact P.firstStageFeasible)
    (hNe : P.firstStageFeasible.Nonempty) (hCompactΞ : IsCompact SΞ) (hξMem : ∀ k : Fin K, ξ k ∈ SΞ)
    (hp : ∀ k : Fin K, 0 ≤ p k) (hSum : ∑ k : Fin K, p k = 1)
    (hCont : ContinuousOn (fun xξ : (Fin n → ℝ) × (Fin dΞ → ℝ) ↦ P.recourseValue xξ.1 xξ.2)
      (P.firstStageFeasible ×ˢ SΞ)) (hε : 0 < ε) :
    ∃ (N : ℕ) (M : MultiCutModel n dΞ 0 (fun _ ↦ N)) (sol : MipNNSolution n K 0 (fun _ ↦ N)),
      sol ∈ (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet ∧
      IsMinOn (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).mipNNObj
        (M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ).feasibleSet sol ∧
      sol.x ∈ P.firstStageFeasible ∧
      P.expectedObjective (discreteScenarioMeasure p ξ) sol.x = P.efValueObj p ξ sol.x ∧
      ∀ xOpt ∈ P.firstStageFeasible, P.efValueObj p ξ sol.x - P.efValueObj p ξ xOpt ≤ ε := by
  let g : (Fin (n + dΞ) → ℝ) → ℝ :=
    fun α ↦ P.recourseValue (fun i ↦ α (Fin.castAdd dΞ i)) (fun j ↦ α (Fin.natAdd n j))
  have hContG : ContinuousOn g
      ((fun xξ : (Fin n → ℝ) × (Fin dΞ → ℝ) ↦ Fin.append xξ.1 xξ.2) ''
        (P.firstStageFeasible ×ˢ SΞ)) :=
    hCont.comp (continuous_proj_left.prodMk continuous_proj_right).continuousOn
      (by rintro _ ⟨⟨x, ξ'⟩, hMem, rfl⟩
          simpa [funext fun i : Fin n ↦ Fin.append_left x ξ' i,
            funext fun j : Fin dΞ ↦ Fin.append_right x ξ' j] using hMem)
  obtain ⟨N, θ, hθ⟩ := exists_reluMLPParams_abs_sub_lt_of_isCompact
    ((hCompactX.prod hCompactΞ).image continuous_append_pair) hContG (half_pos hε)
  let M : MultiCutModel n dΞ 0 (fun _ ↦ N) := { predictor := θ }
  let mip := M.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ
  obtain ⟨sol, hSolFeas, hSolMin, _, _⟩ :=
    exists_isMinOn_mipNNObj_of_isCompact (M := mip) hCompactX hNe hp
  have hApprox : ∀ x ∈ P.firstStageFeasible, |mip.surrogateObj x - P.efValueObj p ξ x| ≤ ε / 2 := by
    intro x hx; rw [MultiCutModel.toMipNNParams_surrogateObj]
    refine M.abs_surrogateObj_sub_efValueObj_le_of_prob P hp hSum
      (ε := fun _ ↦ ε / 2) (fun k ↦ ?_) (fun _ ↦ le_refl _)
    have hG : g (Fin.append x (ξ k)) = P.recourseValue x (ξ k) :=
      congrArg₂ P.recourseValue (funext fun i ↦ Fin.append_left x (ξ k) i)
        (funext fun j ↦ Fin.append_right x (ξ k) j)
    rw [M.predictScenario_def, ← hG]
    exact (hθ (Fin.append x (ξ k)) ⟨(x, ξ k), ⟨hx, hξMem k⟩, rfl⟩).le
  refine ⟨N, M, sol, hSolFeas, hSolMin,
    (MipNNParams.mem_feasibleSet_iff.mp hSolFeas).x_mem_firstStageFeasible,
    expectedObjective_discreteScenarioMeasure P ξ sol.x hp, fun xOpt hxOpt ↦ ?_⟩
  linarith [(efValueObj_sub_le_two_mul_of_isMinOn_mipNNObj rfl hp hApprox hSolFeas hSolMin hxOpt).2]

end SurrogateMipEmbeddings

/-! ### 3. Canonical Two-Stage Benchmark Recourse Formulations -/

section BenchmarkRecourseClasses

section CFLPDefs
variable {nFac nCust : ℕ} (openCost cap : Fin nFac → ℝ)
  (shipCost : Matrix (Fin nFac) (Fin nCust) ℝ) (unmetPenalty : Fin nCust → ℝ)

/-- Two-stage stochastic single-source Capacitated Facility Location Problem (`CFLP`) recourse
model over `nFac` facilities and `nCust` customers with penalized unmet-demand binary indicators:
binary first-stage facility opening `IsBinaryVec x`, binary single-source customer-to-facility
assignment matrix `IsBinary (y.1 i j)`, and binary unmet-customer indicator `IsBinary (y.2 j)`
subject to linear facility capacities `∑ j, ξ j * y.1 i j ≤ cap i * x i` and linear customer
coverage `(∑ i, y.1 i j) + y.2 j = 1`. -/
def cflpRecourseModel : TwoStageRecourseModel nFac (Fin nCust → ℝ)
    (Matrix (Fin nFac) (Fin nCust) ℝ × (Fin nCust → ℝ)) :=
  { firstStageCost := openCost, firstStageFeasible := {x | IsBinaryVec x},
    secondStageFeasible := fun x ξ ↦ {y | (∀ i j, IsBinary (y.1 i j)) ∧ (∀ j, IsBinary (y.2 j)) ∧
      (∀ i, ∑ j, ξ j * y.1 i j ≤ cap i * x i) ∧ (∀ j, (∑ i, y.1 i j) + y.2 j = 1)},
    secondStageCost := fun y _ ↦
      (∑ i, ∑ j, shipCost i j * y.1 i j) + ∑ j, unmetPenalty j * y.2 j }
theorem cflpRecourseModel_def : cflpRecourseModel openCost cap shipCost unmetPenalty =
    { firstStageCost := openCost, firstStageFeasible := {x | IsBinaryVec x},
      secondStageFeasible := fun x ξ ↦
        {y | (∀ i j, IsBinary (y.1 i j)) ∧ (∀ j, IsBinary (y.2 j)) ∧
          (∀ i, ∑ j, ξ j * y.1 i j ≤ cap i * x i) ∧ (∀ j, (∑ i, y.1 i j) + y.2 j = 1)},
      secondStageCost := fun y _ ↦
        (∑ i, ∑ j, shipCost i j * y.1 i j) + ∑ j, unmetPenalty j * y.2 j } := rfl
@[simp, grind =] theorem cflpRecourseModel_firstStageFeasible :
    (cflpRecourseModel openCost cap shipCost unmetPenalty).firstStageFeasible =
      {x | IsBinaryVec x} := rfl
end CFLPDefs

/-- Relatively complete recourse for `cflpRecourseModel`: whenever `∀ i, 0 ≤ cap i`, every binary
facility-opening vector `x` and demand scenario `ξ` admit a feasible binary assignment-and-slack
pair `(0, fun _ ↦ 1)`. -/
theorem cflpRecourseModel_relativelyCompleteRecourse {nFac nCust : ℕ}
    {openCost cap : Fin nFac → ℝ} {shipCost : Matrix (Fin nFac) (Fin nCust) ℝ}
    {unmetPenalty : Fin nCust → ℝ} (hCap : ∀ i : Fin nFac, 0 ≤ cap i) {x : Fin nFac → ℝ}
    (hx : x ∈ (cflpRecourseModel openCost cap shipCost unmetPenalty).firstStageFeasible)
    (ξ : Fin nCust → ℝ) :
    ((cflpRecourseModel openCost cap shipCost unmetPenalty).secondStageFeasible x ξ).Nonempty :=
  ⟨(0, fun _ ↦ 1), fun _ _ ↦ isBinary_zero, fun _ ↦ isBinary_one,
    fun i ↦ by simpa using mul_nonneg (hCap i) (((isBinaryVec_iff.mp hx) i).mem_Icc.1),
    fun _ ↦ by simp⟩

/-- First-stage feasible box `[0, 5]^2` of the two-dimensional stochastic investment problem. -/
def invpFirstStageFeasible : Set (Fin 2 → ℝ) := {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 5}
theorem invpFirstStageFeasible_def :
    invpFirstStageFeasible = {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 5} := rfl
@[simp, grind =] theorem mem_invpFirstStageFeasible_iff {x : Fin 2 → ℝ} :
    x ∈ invpFirstStageFeasible ↔ ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 5 := Iff.rfl

/-- Compactness of the investment-problem first-stage box `[0, 5]^2`. -/
theorem isCompact_invpFirstStageFeasible : IsCompact invpFirstStageFeasible := by
  rw [show invpFirstStageFeasible = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 5) from
    Set.ext fun _ ↦ ⟨fun h i _ ↦ h i, fun h i ↦ h i trivial⟩]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Identity `2 × 2` technology matrix for the two-dimensional investment problem. -/
def invpIdentityTechMatrix : Matrix (Fin 2) (Fin 2) ℝ := 1
theorem invpIdentityTechMatrix_def : invpIdentityTechMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
@[simp, grind =] theorem invpIdentityTechMatrix_apply (i j : Fin 2) :
    invpIdentityTechMatrix i j = if i = j then 1 else 0 := by
  rw [invpIdentityTechMatrix_def, Matrix.one_apply]

/-- Coupled `2 × 2` row-stochastic technology matrix `[[2 / 3, 1 / 3], [1 / 3, 2 / 3]]`. -/
noncomputable def invpCoupledTechMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 / 3 else 1 / 3
theorem invpCoupledTechMatrix_def : invpCoupledTechMatrix =
    Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 / 3 : ℝ) else 1 / 3) := rfl
@[simp, grind =] theorem invpCoupledTechMatrix_apply (i j : Fin 2) :
    invpCoupledTechMatrix i j = if i = j then 2 / 3 else 1 / 3 := rfl

/-- Nonsingularity of `invpCoupledTechMatrix` (`det = 1 / 3 ≠ 0`). -/
theorem invpCoupledTechMatrix_det_ne_zero : invpCoupledTechMatrix.det ≠ 0 := by
  rw [det_fin_two]; norm_num

/-- Two-stage stochastic Investment Problem (`INVP_B_t`) recourse model on `[0, 5]^2` with binary
second-stage decisions `Fin 4 → Bool` (reformulating profit maximization in equivalent negated
cost-minimization form), technology matrix `T`, and recourse matrix `W`. -/
def invpRecourseModel (c : Fin 2 → ℝ) (q : Fin 4 → ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ)
    (W : Matrix (Fin 2) (Fin 4) ℝ) : TwoStageRecourseModel 2 (Fin 2 → ℝ) (Fin 4 → Bool) :=
  { firstStageCost := c, firstStageFeasible := invpFirstStageFeasible,
    secondStageFeasible := fun x ξ ↦
      {y | ∀ r, (W *ᵥ fun j ↦ if y j then (1 : ℝ) else 0) r + (T *ᵥ x) r ≤ ξ r},
    secondStageCost := fun y _ ↦ ∑ j, if y j then q j else 0 }
theorem invpRecourseModel_def (c : Fin 2 → ℝ) (q : Fin 4 → ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ)
    (W : Matrix (Fin 2) (Fin 4) ℝ) : invpRecourseModel c q T W =
  { firstStageCost := c, firstStageFeasible := invpFirstStageFeasible,
    secondStageFeasible := fun x ξ ↦
      {y | ∀ r, (W *ᵥ fun j ↦ if y j then (1 : ℝ) else 0) r + (T *ᵥ x) r ≤ ξ r},
    secondStageCost := fun y _ ↦ ∑ j, if y j then q j else 0 } := rfl
@[simp, grind =] theorem invpRecourseModel_firstStageFeasible (c : Fin 2 → ℝ) (q : Fin 4 → ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 4) ℝ) :
    (invpRecourseModel c q T W).firstStageFeasible = invpFirstStageFeasible := rfl

/-- Relatively complete recourse for binary `invpRecourseModel` (`INVP_B_E` and `INVP_B_H`) on
`[5, 15]^2` for both technology matrices `invpIdentityTechMatrix` and `invpCoupledTechMatrix`. -/
theorem invpRecourseModel_relativelyCompleteRecourse_on_support (c : Fin 2 → ℝ) (q : Fin 4 → ℝ)
    (W : Matrix (Fin 2) (Fin 4) ℝ) {x : Fin 2 → ℝ} (hx : x ∈ invpFirstStageFeasible)
    {ξ : Fin 2 → ℝ} (hξ : ∀ r : Fin 2, ξ r ∈ Set.Icc (5 : ℝ) 15) :
    ((invpRecourseModel c q invpIdentityTechMatrix W).secondStageFeasible x ξ).Nonempty ∧
      ((invpRecourseModel c q invpCoupledTechMatrix W).secondStageFeasible x ξ).Nonempty := by
  have hx0 := (hx 0).2; have hx1 := (hx 1).2; have hξ0 := (hξ 0).1; have hξ1 := (hξ 1).1
  refine ⟨⟨fun _ ↦ false, fun r ↦ ?_⟩, ⟨fun _ ↦ false, fun r ↦ ?_⟩⟩
  · fin_cases r <;> simp only [Bool.false_eq_true, ↓reduceIte, mulVec, dotProduct, mul_zero,
      Finset.sum_const_zero, zero_add, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      invpIdentityTechMatrix_apply] <;> norm_num <;> linarith
  · fin_cases r <;> simp only [Bool.false_eq_true, ↓reduceIte, mulVec, dotProduct, mul_zero,
      Finset.sum_const_zero, zero_add, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      invpCoupledTechMatrix_apply] <;> norm_num <;> linarith

/-- Two-stage stochastic Investment Problem (`INVP_I_t`) recourse model on `[0, 5]^2` with
nonnegative integer second-stage decisions `Fin 4 → ℕ`, technology matrix `T`, and recourse matrix
`W` (covering the `INVP_I_E` and `INVP_I_H` integer-recourse variants). -/
def invpIntRecourseModel (c : Fin 2 → ℝ) (q : Fin 4 → ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ)
    (W : Matrix (Fin 2) (Fin 4) ℝ) : TwoStageRecourseModel 2 (Fin 2 → ℝ) (Fin 4 → ℕ) :=
  { firstStageCost := c, firstStageFeasible := invpFirstStageFeasible,
    secondStageFeasible := fun x ξ ↦
      {y | ∀ r, (W *ᵥ fun j ↦ (y j : ℝ)) r + (T *ᵥ x) r ≤ ξ r},
    secondStageCost := fun y _ ↦ ∑ j, q j * (y j : ℝ) }
theorem invpIntRecourseModel_def (c : Fin 2 → ℝ) (q : Fin 4 → ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ)
    (W : Matrix (Fin 2) (Fin 4) ℝ) : invpIntRecourseModel c q T W =
  { firstStageCost := c, firstStageFeasible := invpFirstStageFeasible,
    secondStageFeasible := fun x ξ ↦
      {y | ∀ r, (W *ᵥ fun j ↦ (y j : ℝ)) r + (T *ᵥ x) r ≤ ξ r},
    secondStageCost := fun y _ ↦ ∑ j, q j * (y j : ℝ) } := rfl
@[simp, grind =] theorem invpIntRecourseModel_firstStageFeasible (c : Fin 2 → ℝ) (q : Fin 4 → ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 4) ℝ) :
    (invpIntRecourseModel c q T W).firstStageFeasible = invpFirstStageFeasible := rfl

/-- Relatively complete recourse for integer `invpIntRecourseModel` (`INVP_I_E` and `INVP_I_H`) on
`[5, 15]^2` for both technology matrices `invpIdentityTechMatrix` and `invpCoupledTechMatrix`. -/
theorem invpIntRecourseModel_relativelyCompleteRecourse_on_support (c : Fin 2 → ℝ) (q : Fin 4 → ℝ)
    (W : Matrix (Fin 2) (Fin 4) ℝ) {x : Fin 2 → ℝ} (hx : x ∈ invpFirstStageFeasible)
    {ξ : Fin 2 → ℝ} (hξ : ∀ r : Fin 2, ξ r ∈ Set.Icc (5 : ℝ) 15) :
    ((invpIntRecourseModel c q invpIdentityTechMatrix W).secondStageFeasible x ξ).Nonempty ∧
      ((invpIntRecourseModel c q invpCoupledTechMatrix W).secondStageFeasible x ξ).Nonempty := by
  have hx0 := (hx 0).2; have hx1 := (hx 1).2; have hξ0 := (hξ 0).1; have hξ1 := (hξ 1).1
  refine ⟨⟨0, fun r ↦ ?_⟩, ⟨0, fun r ↦ ?_⟩⟩
  · fin_cases r <;> simp only [Pi.zero_apply, Nat.cast_zero, mulVec, dotProduct, mul_zero,
      Finset.sum_const_zero, zero_add, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      invpIdentityTechMatrix_apply] <;> norm_num <;> linarith
  · fin_cases r <;> simp only [Pi.zero_apply, Nat.cast_zero, mulVec, dotProduct, mul_zero,
      Finset.sum_const_zero, zero_add, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      invpCoupledTechMatrix_apply] <;> norm_num <;> linarith

section SSLPDefs
variable {nSrv nCli : ℕ} (serverCost serverCap : Fin nSrv → ℝ)
  (assignCost demandWeight : Matrix (Fin nSrv) (Fin nCli) ℝ) (overflowPenalty : Fin nSrv → ℝ)

/-- Two-stage SIPLIB Stochastic Server Location Problem (`SSLP`) recourse model over `nSrv` servers
and `nCli` clients with binary server opening `IsBinaryVec x`, binary client-to-server assignment
`IsBinary (y.1 i j)`, and nonnegative server-capacity overflow slack `0 ≤ y.2 i`. -/
def sslpRecourseModel : TwoStageRecourseModel nSrv (Fin nCli → ℝ)
    (Matrix (Fin nSrv) (Fin nCli) ℝ × (Fin nSrv → ℝ)) :=
  { firstStageCost := serverCost, firstStageFeasible := {x | IsBinaryVec x},
    secondStageFeasible := fun x ξ ↦ {y | (∀ i j, IsBinary (y.1 i j)) ∧ (∀ i, 0 ≤ y.2 i) ∧
      (∀ j, ∑ i, y.1 i j = ξ j) ∧
      (∀ i, (∑ j, demandWeight i j * y.1 i j) - y.2 i ≤ serverCap i * x i)},
    secondStageCost := fun y _ ↦
      (∑ i, ∑ j, assignCost i j * y.1 i j) + ∑ i, overflowPenalty i * y.2 i }
theorem sslpRecourseModel_def :
    sslpRecourseModel serverCost serverCap assignCost demandWeight overflowPenalty =
      { firstStageCost := serverCost, firstStageFeasible := {x | IsBinaryVec x},
        secondStageFeasible := fun x ξ ↦ {y | (∀ i j, IsBinary (y.1 i j)) ∧ (∀ i, 0 ≤ y.2 i) ∧
          (∀ j, ∑ i, y.1 i j = ξ j) ∧
          (∀ i, (∑ j, demandWeight i j * y.1 i j) - y.2 i ≤ serverCap i * x i)},
        secondStageCost := fun y _ ↦
          (∑ i, ∑ j, assignCost i j * y.1 i j) + ∑ i, overflowPenalty i * y.2 i } := rfl
@[simp, grind =] theorem sslpRecourseModel_firstStageFeasible :
    (sslpRecourseModel serverCost serverCap assignCost demandWeight overflowPenalty
      ).firstStageFeasible = {x | IsBinaryVec x} := rfl
end SSLPDefs

/-- Relatively complete recourse for `sslpRecourseModel`: when `0 < nSrv` and the client request
scenario is binary (`IsBinaryVec ξ`), every first-stage server vector `x` admits a feasible binary
client-assignment matrix and nonnegative server overflow vector. -/
theorem sslpRecourseModel_relativelyCompleteRecourse {nSrv nCli : ℕ}
    {serverCost serverCap : Fin nSrv → ℝ}
    {assignCost demandWeight : Matrix (Fin nSrv) (Fin nCli) ℝ} {overflowPenalty : Fin nSrv → ℝ}
    (hSrv : 0 < nSrv) (x : Fin nSrv → ℝ) {ξ : Fin nCli → ℝ} (hξ : IsBinaryVec ξ) :
    ((sslpRecourseModel serverCost serverCap assignCost demandWeight overflowPenalty
      ).secondStageFeasible x ξ).Nonempty := by
  let assign : Matrix (Fin nSrv) (Fin nCli) ℝ :=
    Matrix.of fun i j ↦ if i = ⟨0, hSrv⟩ then ξ j else 0
  let slack : Fin nSrv → ℝ :=
    fun i ↦ max 0 ((∑ j : Fin nCli, demandWeight i j * assign i j) - serverCap i * x i)
  refine ⟨(assign, slack), fun i j ↦ ?_, fun _ ↦ le_max_left 0 _, fun _ ↦ by simp [assign],
    fun i ↦ ?_⟩
  · simp only [assign, of_apply]; split_ifs
    · exact isBinaryVec_iff.mp hξ j
    · exact isBinary_zero
  · have hMax : (∑ j : Fin nCli, demandWeight i j * assign i j) - serverCap i * x i ≤ slack i :=
      le_max_right 0 _
    dsimp only; linarith

section SSLPBinaryDefs
variable {nSrv nCli : ℕ} (serverCost serverCap : Fin nSrv → ℝ)
  (assignCost demandWeight : Matrix (Fin nSrv) (Fin nCli) ℝ) (unservedPenalty : Fin nCli → ℝ)

/-- Pure-binary Stochastic Server Location Problem (`SSLP`) recourse model over `nSrv` servers and
`nCli` clients in which both stages use strictly binary variables: binary server opening
`IsBinaryVec x`, binary client-to-server assignment `IsBinary (y.1 i j)`, and binary unserved-client
indicator `IsBinary (y.2 j)` subject to `(∑ i, y.1 i j) + y.2 j = ξ j` and hard server capacity
`∑ j, demandWeight i j * y.1 i j ≤ serverCap i * x i`. -/
def sslpBinaryRecourseModel : TwoStageRecourseModel nSrv (Fin nCli → ℝ)
    (Matrix (Fin nSrv) (Fin nCli) ℝ × (Fin nCli → ℝ)) :=
  { firstStageCost := serverCost, firstStageFeasible := {x | IsBinaryVec x},
    secondStageFeasible := fun x ξ ↦ {y | (∀ i j, IsBinary (y.1 i j)) ∧ (∀ j, IsBinary (y.2 j)) ∧
      (∀ j, (∑ i, y.1 i j) + y.2 j = ξ j) ∧
      (∀ i, ∑ j, demandWeight i j * y.1 i j ≤ serverCap i * x i)},
    secondStageCost := fun y _ ↦
      (∑ i, ∑ j, assignCost i j * y.1 i j) + ∑ j, unservedPenalty j * y.2 j }
theorem sslpBinaryRecourseModel_def :
    sslpBinaryRecourseModel serverCost serverCap assignCost demandWeight unservedPenalty =
      { firstStageCost := serverCost, firstStageFeasible := {x | IsBinaryVec x},
        secondStageFeasible := fun x ξ ↦
          {y | (∀ i j, IsBinary (y.1 i j)) ∧ (∀ j, IsBinary (y.2 j)) ∧
            (∀ j, (∑ i, y.1 i j) + y.2 j = ξ j) ∧
            (∀ i, ∑ j, demandWeight i j * y.1 i j ≤ serverCap i * x i)},
        secondStageCost := fun y _ ↦
          (∑ i, ∑ j, assignCost i j * y.1 i j) + ∑ j, unservedPenalty j * y.2 j } := rfl
@[simp, grind =] theorem sslpBinaryRecourseModel_firstStageFeasible :
    (sslpBinaryRecourseModel serverCost serverCap assignCost demandWeight unservedPenalty
      ).firstStageFeasible = {x | IsBinaryVec x} := rfl
end SSLPBinaryDefs

/-- Relatively complete recourse for `sslpBinaryRecourseModel`: under `∀ i, 0 ≤ serverCap i` and
binary client requests `IsBinaryVec ξ`, every binary server vector `x` admits the feasible
pure-binary recourse `(0, ξ)`. -/
theorem sslpBinaryRecourseModel_relativelyCompleteRecourse {nSrv nCli : ℕ}
    {serverCost serverCap : Fin nSrv → ℝ}
    {assignCost demandWeight : Matrix (Fin nSrv) (Fin nCli) ℝ} {unservedPenalty : Fin nCli → ℝ}
    (hCap : ∀ i : Fin nSrv, 0 ≤ serverCap i) {x : Fin nSrv → ℝ}
    (hx : x ∈ (sslpBinaryRecourseModel serverCost serverCap assignCost demandWeight unservedPenalty
      ).firstStageFeasible) {ξ : Fin nCli → ℝ} (hξ : IsBinaryVec ξ) :
    ((sslpBinaryRecourseModel serverCost serverCap assignCost demandWeight unservedPenalty
      ).secondStageFeasible x ξ).Nonempty :=
  ⟨(0, ξ), fun _ _ ↦ isBinary_zero, fun j ↦ isBinaryVec_iff.mp hξ j, fun _ ↦ by simp,
    fun i ↦ by simpa using mul_nonneg (hCap i) (((isBinaryVec_iff.mp hx) i).mem_Icc.1)⟩

/-- Total number of binary first-stage network-design variables in the stochastic pooling problem
over `nSrc` sources, `nPool` pools, and `nTerm` terminals. -/
abbrev poolDesignDim (nSrc nPool nTerm : ℕ) : ℕ :=
  (nSrc + nPool + nTerm) + (nSrc * nPool + nPool * nTerm + nSrc * nTerm)

/-- Extracts uncertain source quality `s : Fin nSrc` from `ξ : Fin (nSrc + nTerm) → ℝ`. -/
def poolingSrcQual {nSrc nTerm : ℕ} (ξ : Fin (nSrc + nTerm) → ℝ) (s : Fin nSrc) : ℝ :=
  ξ (Fin.castAdd nTerm s)
theorem poolingSrcQual_def {nSrc nTerm : ℕ} (ξ : Fin (nSrc + nTerm) → ℝ) (s : Fin nSrc) :
    poolingSrcQual ξ s = ξ (Fin.castAdd nTerm s) := rfl
@[simp, grind =] theorem poolingSrcQual_apply {nSrc nTerm : ℕ} (ξ : Fin (nSrc + nTerm) → ℝ)
    (s : Fin nSrc) : poolingSrcQual ξ s = ξ (Fin.castAdd nTerm s) := rfl

/-- Extracts uncertain terminal demand `t : Fin nTerm` from `ξ : Fin (nSrc + nTerm) → ℝ`. -/
def poolingDemand {nSrc nTerm : ℕ} (ξ : Fin (nSrc + nTerm) → ℝ) (t : Fin nTerm) : ℝ :=
  ξ (Fin.natAdd nSrc t)
theorem poolingDemand_def {nSrc nTerm : ℕ} (ξ : Fin (nSrc + nTerm) → ℝ) (t : Fin nTerm) :
    poolingDemand ξ t = ξ (Fin.natAdd nSrc t) := rfl
@[simp, grind =] theorem poolingDemand_apply {nSrc nTerm : ℕ} (ξ : Fin (nSrc + nTerm) → ℝ)
    (t : Fin nTerm) : poolingDemand ξ t = ξ (Fin.natAdd nSrc t) := rfl

section PoolingDefs
variable {nSrc nPool nTerm : ℕ} (designCost : Fin (poolDesignDim nSrc nPool nTerm) → ℝ)
  (capSrc : Fin nSrc → ℝ) (capPool : Fin nPool → ℝ) (capTerm : Fin nTerm → ℝ)
  (capSP : Matrix (Fin nSrc) (Fin nPool) ℝ) (capPT : Matrix (Fin nPool) (Fin nTerm) ℝ)
  (capST : Matrix (Fin nSrc) (Fin nTerm) ℝ)
  (qualMax : Fin nTerm → ℝ) (costSrc : Fin nSrc → ℝ) (revTerm : Fin nTerm → ℝ)

/-- Two-stage Stochastic Bilinear Pooling Problem (`PP`, MIQCQP $q$-proportion formulation) over
`nSrc` sources, `nPool` pools, and `nTerm` terminals (expressing profit maximization in equivalent
negated cost-minimization form): binary first-stage node/arc design indicators `IsBinaryVec x` and
continuous second-stage `(qSP, fPT, fST)` consisting of source-to-pool split proportions `qSP`,
pool-to-terminal flows `fPT`, and direct source-to-terminal flows `fST`, with **bilinear**
source-to-pool flows `∑ t, qSP s p * fPT p t` in the capacity constraints, **bilinear** terminal
quality blending `∑ p, (∑ s, poolingSrcQual ξ s * qSP s p) * fPT p t`, and **bilinear** second-stage
cost `(∑ s, costSrc s * ((∑ p, ∑ t, qSP s p * fPT p t) + ∑ t, fST s t)) - ∑ t, revTerm t * ...`. -/
def poolingRecourseModel : TwoStageRecourseModel (poolDesignDim nSrc nPool nTerm)
    (Fin (nSrc + nTerm) → ℝ) (Matrix (Fin nSrc) (Fin nPool) ℝ × Matrix (Fin nPool) (Fin nTerm) ℝ ×
      Matrix (Fin nSrc) (Fin nTerm) ℝ) where
  firstStageCost := designCost
  firstStageFeasible := {x | IsBinaryVec x}
  secondStageFeasible x ξ := {y |
    let qSP := y.1; let fPT := y.2.1; let fST := y.2.2
    (∀ s p, 0 ≤ qSP s p) ∧ (∀ p t, 0 ≤ fPT p t) ∧ (∀ s t, 0 ≤ fST s t) ∧
    (∀ p, (∑ t, fPT p t = 0) ∨ ∑ s, qSP s p = 1) ∧
    (∀ p, ∑ s, qSP s p ≤ x (Fin.castAdd _ (Fin.castAdd nTerm (Fin.natAdd nSrc p)))) ∧
    (∀ s p, ∑ t, qSP s p * fPT p t ≤ capSP s p * x (Fin.natAdd (nSrc + nPool + nTerm)
      (Fin.castAdd (nSrc * nTerm) (Fin.castAdd (nPool * nTerm) (finProdFinEquiv (s, p)))))) ∧
    (∀ p t, fPT p t ≤ capPT p t * x (Fin.natAdd (nSrc + nPool + nTerm)
      (Fin.castAdd (nSrc * nTerm) (Fin.natAdd (nSrc * nPool) (finProdFinEquiv (p, t)))))) ∧
    (∀ s t, fST s t ≤ capST s t * x (Fin.natAdd (nSrc + nPool + nTerm)
      (Fin.natAdd (nSrc * nPool + nPool * nTerm) (finProdFinEquiv (s, t))))) ∧
    (∀ s, (∑ p, ∑ t, qSP s p * fPT p t) + (∑ t, fST s t) ≤
      capSrc s * x (Fin.castAdd _ (Fin.castAdd nTerm (Fin.castAdd nPool s)))) ∧
    (∀ p, ∑ t, fPT p t ≤
      capPool p * x (Fin.castAdd _ (Fin.castAdd nTerm (Fin.natAdd nSrc p)))) ∧
    (∀ t, (∑ p, fPT p t) + (∑ s, fST s t) ≤
      capTerm t * x (Fin.castAdd _ (Fin.natAdd (nSrc + nPool) t))) ∧
    (∀ t, (∑ p, (∑ s, poolingSrcQual ξ s * qSP s p) * fPT p t) +
      (∑ s, poolingSrcQual ξ s * fST s t) ≤
      qualMax t * ((∑ p, fPT p t) + (∑ s, fST s t))) ∧
    (∀ t, (∑ p, fPT p t) + (∑ s, fST s t) ≤ poolingDemand ξ t)}
  secondStageCost y _ :=
    (∑ s, costSrc s * ((∑ p, ∑ t, y.1 s p * y.2.1 p t) + (∑ t, y.2.2 s t))) -
      ∑ t, revTerm t * ((∑ p, y.2.1 p t) + (∑ s, y.2.2 s t))

theorem poolingRecourseModel_def :
    poolingRecourseModel designCost capSrc capPool capTerm capSP capPT capST qualMax costSrc
      revTerm =
    { firstStageCost := designCost
      firstStageFeasible := {x | IsBinaryVec x}
      secondStageFeasible := fun x ξ ↦ {y |
        let qSP := y.1; let fPT := y.2.1; let fST := y.2.2
        (∀ s p, 0 ≤ qSP s p) ∧ (∀ p t, 0 ≤ fPT p t) ∧ (∀ s t, 0 ≤ fST s t) ∧
        (∀ p, (∑ t, fPT p t = 0) ∨ ∑ s, qSP s p = 1) ∧
        (∀ p, ∑ s, qSP s p ≤ x (Fin.castAdd _ (Fin.castAdd nTerm (Fin.natAdd nSrc p)))) ∧
        (∀ s p, ∑ t, qSP s p * fPT p t ≤ capSP s p * x (Fin.natAdd (nSrc + nPool + nTerm)
          (Fin.castAdd (nSrc * nTerm) (Fin.castAdd (nPool * nTerm) (finProdFinEquiv (s, p)))))) ∧
        (∀ p t, fPT p t ≤ capPT p t * x (Fin.natAdd (nSrc + nPool + nTerm)
          (Fin.castAdd (nSrc * nTerm) (Fin.natAdd (nSrc * nPool) (finProdFinEquiv (p, t)))))) ∧
        (∀ s t, fST s t ≤ capST s t * x (Fin.natAdd (nSrc + nPool + nTerm)
          (Fin.natAdd (nSrc * nPool + nPool * nTerm) (finProdFinEquiv (s, t))))) ∧
        (∀ s, (∑ p, ∑ t, qSP s p * fPT p t) + (∑ t, fST s t) ≤
          capSrc s * x (Fin.castAdd _ (Fin.castAdd nTerm (Fin.castAdd nPool s)))) ∧
        (∀ p, ∑ t, fPT p t ≤
          capPool p * x (Fin.castAdd _ (Fin.castAdd nTerm (Fin.natAdd nSrc p)))) ∧
        (∀ t, (∑ p, fPT p t) + (∑ s, fST s t) ≤
          capTerm t * x (Fin.castAdd _ (Fin.natAdd (nSrc + nPool) t))) ∧
        (∀ t, (∑ p, (∑ s, poolingSrcQual ξ s * qSP s p) * fPT p t) +
          (∑ s, poolingSrcQual ξ s * fST s t) ≤
          qualMax t * ((∑ p, fPT p t) + (∑ s, fST s t))) ∧
        (∀ t, (∑ p, fPT p t) + (∑ s, fST s t) ≤ poolingDemand ξ t)}
      secondStageCost := fun y _ ↦
        (∑ s, costSrc s * ((∑ p, ∑ t, y.1 s p * y.2.1 p t) + (∑ t, y.2.2 s t))) -
          ∑ t, revTerm t * ((∑ p, y.2.1 p t) + (∑ s, y.2.2 s t)) } := rfl
@[simp, grind =] theorem poolingRecourseModel_firstStageFeasible :
    (poolingRecourseModel designCost capSrc capPool capTerm capSP capPT capST
      qualMax costSrc revTerm).firstStageFeasible = {x | IsBinaryVec x} := rfl
end PoolingDefs

/-- Second-stage feasibility for `poolingRecourseModel`: under nonnegative node and arc capacities,
every binary network-design decision `x` and scenario `ξ` with `0 ≤ poolingDemand ξ t` admit a
feasible continuous bilinear pooling proportion-and-flow state. -/
theorem poolingRecourseModel_secondStage_nonempty {nSrc nPool nTerm : ℕ}
    {designCost : Fin (poolDesignDim nSrc nPool nTerm) → ℝ}
    {capSrc : Fin nSrc → ℝ} {capPool : Fin nPool → ℝ} {capTerm : Fin nTerm → ℝ}
    {capSP : Matrix (Fin nSrc) (Fin nPool) ℝ} {capPT : Matrix (Fin nPool) (Fin nTerm) ℝ}
    {capST : Matrix (Fin nSrc) (Fin nTerm) ℝ}
    {qualMax : Fin nTerm → ℝ} {costSrc : Fin nSrc → ℝ} {revTerm : Fin nTerm → ℝ}
    (hCapSrc : ∀ s, 0 ≤ capSrc s) (hCapPool : ∀ p, 0 ≤ capPool p) (hCapTerm : ∀ t, 0 ≤ capTerm t)
    (hCapSP : ∀ s p, 0 ≤ capSP s p) (hCapPT : ∀ p t, 0 ≤ capPT p t) (hCapST : ∀ s t, 0 ≤ capST s t)
    {x : Fin (poolDesignDim nSrc nPool nTerm) → ℝ}
    (hx : x ∈ (poolingRecourseModel designCost capSrc capPool capTerm capSP capPT capST
      qualMax costSrc revTerm).firstStageFeasible)
    {ξ : Fin (nSrc + nTerm) → ℝ} (hDem : ∀ t : Fin nTerm, 0 ≤ poolingDemand ξ t) :
    ((poolingRecourseModel designCost capSrc capPool capTerm capSP capPT capST
      qualMax costSrc revTerm).secondStageFeasible x ξ).Nonempty := by
  have hx0 : ∀ idx, 0 ≤ x idx := fun idx ↦ ((isBinaryVec_iff.mp hx) idx).mem_Icc.1
  exact ⟨(0, 0, 0), fun _ _ ↦ le_refl 0, fun _ _ ↦ le_refl 0, fun _ _ ↦ le_refl 0,
    fun _ ↦ Or.inl (by simp), fun p ↦ by simpa using hx0 _,
    fun s p ↦ by simpa using mul_nonneg (hCapSP s p) (hx0 _),
    fun p t ↦ by simpa using mul_nonneg (hCapPT p t) (hx0 _),
    fun s t ↦ by simpa using mul_nonneg (hCapST s t) (hx0 _),
    fun s ↦ by simpa using mul_nonneg (hCapSrc s) (hx0 _),
    fun p ↦ by simpa using mul_nonneg (hCapPool p) (hx0 _),
    fun t ↦ by simpa using mul_nonneg (hCapTerm t) (hx0 _),
    fun _ ↦ by simp, fun t ↦ by simpa using hDem t⟩

end BenchmarkRecourseClasses

/-! ### 4. Joint End-to-End Intended-Domain Non-Vacuity & Exact Optimality Witness -/

section EndToEndWitness

/-- Concrete two-dimensional two-stage stochastic recourse model on `[0, 5]^2` with scenario
shortfall recourse `Q(x, ξ) = 2 * ReLU(ξ_0 + ξ_1 - x_0 - x_1)` having active interior kinks. -/
def neur2spWitnessRecourseModel : TwoStageRecourseModel 2 (Fin 2 → ℝ) ℝ :=
  { firstStageCost := ![1, 1], firstStageFeasible := invpFirstStageFeasible,
    secondStageFeasible := fun x ξ ↦ {y : ℝ | 0 ≤ y ∧ ξ 0 + ξ 1 - x 0 - x 1 ≤ y},
    secondStageCost := fun y _ ↦ 2 * y }
theorem neur2spWitnessRecourseModel_def : neur2spWitnessRecourseModel =
    { firstStageCost := ![1, 1], firstStageFeasible := invpFirstStageFeasible,
      secondStageFeasible := fun x ξ ↦ {y : ℝ | 0 ≤ y ∧ ξ 0 + ξ 1 - x 0 - x 1 ≤ y},
      secondStageCost := fun y _ ↦ 2 * y } := rfl
@[simp, grind =] theorem neur2spWitnessRecourseModel_firstStageFeasible :
    neur2spWitnessRecourseModel.firstStageFeasible = invpFirstStageFeasible := rfl

/-- Concrete non-degenerate `SingleCutModel` on `n = 2, dΞ = 2` with quadratic moment-encoding
DeepSets maps and a width-2 single-hidden-layer ReLU predictor matching two-scenario recourse. -/
def neur2spWitnessSingleCutModel : SingleCutModel 2 2 2 2 0 (fun _ ↦ 2) where
  scenarioEncoder pξ := ![pξ.2 0 + pξ.2 1, (pξ.2 0 + pξ.2 1) ^ 2]
  postAggregator z := ![z 0 - 1, z 0 + 1]
  predictor :=
    { inputWeight := Matrix.of fun j i ↦ if j = 0 then ![-1, -1, 1, 0] i else ![-1, -1, 0, 1] i,
      inputBias := 0, hiddenWeight := Fin.elim0, hiddenBias := Fin.elim0,
      outputWeight := ![1, 1], outputBias := 0 }
theorem neur2spWitnessSingleCutModel_def : neur2spWitnessSingleCutModel =
    { scenarioEncoder := fun pξ ↦ ![pξ.2 0 + pξ.2 1, (pξ.2 0 + pξ.2 1) ^ 2]
      postAggregator := fun z ↦ ![z 0 - 1, z 0 + 1]
      predictor :=
        { inputWeight := Matrix.of fun j i ↦ if j = 0 then ![-1, -1, 1, 0] i else ![-1, -1, 0, 1] i
          inputBias := 0, hiddenWeight := Fin.elim0, hiddenBias := Fin.elim0
          outputWeight := ![1, 1], outputBias := 0 } } := rfl

/-- Concrete non-degenerate `MultiCutModel` on `n = 2, dΞ = 2` whose ReLU predictor reproduces
`neur2spWitnessRecourseModel.recourseValue` across all first-stage decisions and scenarios. -/
def neur2spWitnessMultiCutModel : MultiCutModel 2 2 0 (fun _ ↦ 1) where
  predictor :=
    { inputWeight := Matrix.of fun _ i ↦ ![-1, -1, 1, 1] i,
      inputBias := 0, hiddenWeight := Fin.elim0, hiddenBias := Fin.elim0,
      outputWeight := ![2], outputBias := 0 }
theorem neur2spWitnessMultiCutModel_def : neur2spWitnessMultiCutModel =
    { predictor :=
        { inputWeight := Matrix.of fun _ i ↦ ![-1, -1, 1, 1] i
          inputBias := 0, hiddenWeight := Fin.elim0, hiddenBias := Fin.elim0
          outputWeight := ![2], outputBias := 0 } } := rfl

/-- Joint end-to-end intended-domain non-vacuity and exact optimality certificate on `n = 2`,
`dΞ = 2`, and `K = 2` distinct equiprobable scenarios over `[0, 5]^2`, certifying probability
measure validity, monolithic feasibility, valid Big-$M$ pre-activation bounds, global Big-$M$
`MIP-NN` minimizers `solSC` and `solMC`, and exact value-function and monolithic `EF(K)` global
optimality of `solSC.x` and `solMC.x`. -/
theorem endToEnd_neur2sp_intended_domain_witness :
    let P := neur2spWitnessRecourseModel
    let M_SC := neur2spWitnessSingleCutModel; let M_MC := neur2spWitnessMultiCutModel
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let ξ : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![2, 3]]
    let mipSC := M_SC.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ
    let mipMC := M_MC.toMipNNParams P.firstStageCost P.firstStageFeasible p ξ
    let boundSC : Fin 1 → (m : Fin 1) → Fin 2 → ℝ := fun _ _ _ ↦ 10
    let boundMC : Fin 2 → (m : Fin 1) → Fin 1 → ℝ := fun _ _ _ ↦ 10
    ξ 0 ≠ ξ 1 ∧ MeasureTheory.IsProbabilityMeasure (discreteScenarioMeasure p ξ) ∧
    (P.monolithicEFFeasibleSet ξ).Nonempty ∧
    (∀ x ∈ P.firstStageFeasible, ∀ (lam : Fin 1) (m : Fin 1) (j : Fin 2),
      -boundSC lam m j ≤ mipSC.network.preAct (Fin.append x (mipSC.contexts lam)) m j ∧
        mipSC.network.preAct (Fin.append x (mipSC.contexts lam)) m j ≤ boundSC lam m j) ∧
    (∀ x ∈ P.firstStageFeasible, ∀ (lam : Fin 2) (m : Fin 1) (j : Fin 1),
      -boundMC lam m j ≤ mipMC.network.preAct (Fin.append x (mipMC.contexts lam)) m j ∧
        mipMC.network.preAct (Fin.append x (mipMC.contexts lam)) m j ≤ boundMC lam m j) ∧
    ∃ (solSC : MipNNSolution 2 1 0 (fun _ ↦ 2)) (solMC : MipNNSolution 2 2 0 (fun _ ↦ 1))
      (ySC yMC : Fin 2 → ℝ),
      solSC ∈ mipSC.bigMFeasibleSet boundSC boundSC ∧
      IsMinOn mipSC.mipNNObj (mipSC.bigMFeasibleSet boundSC boundSC) solSC ∧
      solMC ∈ mipMC.bigMFeasibleSet boundMC boundMC ∧
      IsMinOn mipMC.mipNNObj (mipMC.bigMFeasibleSet boundMC boundMC) solMC ∧
      IsMinOn (P.efValueObj p ξ) P.firstStageFeasible solSC.x ∧
      IsMinOn (P.efValueObj p ξ) P.firstStageFeasible solMC.x ∧
      (solSC.x, ySC) ∈ P.monolithicEFFeasibleSet ξ ∧
      IsMinOn (P.monolithicEFObj p ξ) (P.monolithicEFFeasibleSet ξ) (solSC.x, ySC) ∧
      (solMC.x, yMC) ∈ P.monolithicEFFeasibleSet ξ ∧
      IsMinOn (P.monolithicEFObj p ξ) (P.monolithicEFFeasibleSet ξ) (solMC.x, yMC) := by
  intro P M_SC M_MC p ξ mipSC mipMC boundSC boundMC
  have hDistinct : ξ 0 ≠ ξ 1 := fun hEq ↦ by have h1 := congrFun hEq 1; norm_num [ξ] at h1
  have hp : ∀ k : Fin 2, 0 ≤ p k := fun k ↦ by fin_cases k <;> norm_num [p]
  have hSum : ∑ k : Fin 2, p k = 1 := by simp [p, Fin.sum_univ_two]; norm_num
  let yOpt : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x k ↦ Real.relu (ξ k 0 + ξ k 1 - x 0 - x 1)
  have hyFeas : ∀ (x : Fin 2 → ℝ) (k : Fin 2), yOpt x k ∈ P.secondStageFeasible x (ξ k) :=
    fun _ _ ↦ ⟨Real.relu_nonneg _, Real.le_relu _⟩
  have hyMin : ∀ (x : Fin 2 → ℝ) (k : Fin 2),
      IsMinOn (fun y ↦ P.secondStageCost y (ξ k)) (P.secondStageFeasible x (ξ k)) (yOpt x k) :=
    fun x k ↦ isMinOn_iff.mpr fun y hy ↦ by
      have hle : yOpt x k ≤ y := by dsimp only [yOpt]; rw [Real.relu_def]; exact max_le hy.1 hy.2
      change 2 * yOpt x k ≤ 2 * y; linarith
  have hRecVal : ∀ (x : Fin 2 → ℝ) (k : Fin 2), P.recourseValue x (ξ k) = 2 * yOpt x k :=
    fun x k ↦ P.recourseValue_eq_of_isMinOn (hyFeas x k) (hyMin x k)
  have hBddFiber : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin 2,
      BddBelow ((fun y ↦ P.secondStageCost y (ξ k)) '' P.secondStageFeasible x (ξ k)) :=
    fun _ _ _ ↦ ⟨0, by rintro _ ⟨y, hy, rfl⟩; change 0 ≤ 2 * y; linarith [hy.1]⟩
  have hEFRec : ∀ x : Fin 2 → ℝ,
      P.efRecourse p ξ x = Real.relu (3 - x 0 - x 1) + Real.relu (5 - x 0 - x 1) := fun x ↦ by
    rw [TwoStageRecourseModel.efRecourse_apply, Fin.sum_univ_two, hRecVal x 0, hRecVal x 1]
    simp only [yOpt, p, ξ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring_nf
  have hEmb : M_SC.scenarioSetEmbedding p ξ = ![3, 5] := by
    ext i; fin_cases i <;> simp [M_SC, neur2spWitnessSingleCutModel,
      SingleCutModel.scenarioSetEmbedding_apply, SingleCutModel.meanScenarioLatent_apply,
      Fin.sum_univ_two, ξ] <;> norm_num
  have hApp : ∀ x c : Fin 2 → ℝ, Fin.append x c 0 = x 0 ∧ Fin.append x c 1 = x 1 ∧
      Fin.append x c 2 = c 0 ∧ Fin.append x c 3 = c 1 := fun x c ↦
    ⟨Fin.append_left x c 0, Fin.append_left x c 1, Fin.append_right x c 0, Fin.append_right x c 1⟩
  have hPreSC : ∀ (x : Fin 2 → ℝ) (j : Fin 2), M_SC.predictor.preAct (Fin.append x ![3, 5]) 0 j =
      if j = 0 then 3 - x 0 - x 1 else 5 - x 0 - x 1 := fun x j ↦ by
    obtain ⟨h0, h1, h2, h3⟩ := hApp x ![3, 5]
    rw [M_SC.predictor.preAct_zero_apply, Fin.sum_univ_four, h0, h1, h2, h3]
    fin_cases j <;> simp [M_SC, neur2spWitnessSingleCutModel] <;> ring
  have hPreMC : ∀ (x : Fin 2 → ℝ) (k : Fin 2) (j : Fin 1),
      M_MC.predictor.preAct (Fin.append x (ξ k)) 0 j = ξ k 0 + ξ k 1 - x 0 - x 1 := fun x k j ↦ by
    fin_cases j; obtain ⟨h0, h1, h2, h3⟩ := hApp x (ξ k)
    rw [M_MC.predictor.preAct_zero_apply, Fin.sum_univ_four, h0, h1, h2, h3]
    simp [M_MC, neur2spWitnessMultiCutModel]; ring
  have hBoundsSC : ∀ x ∈ P.firstStageFeasible, ∀ (lam : Fin 1) (m : Fin 1) (j : Fin 2),
      -boundSC lam m j ≤ mipSC.network.preAct (Fin.append x (mipSC.contexts lam)) m j ∧
        mipSC.network.preAct (Fin.append x (mipSC.contexts lam)) m j ≤ boundSC lam m j := by
    intro x hx lam m j; fin_cases lam; fin_cases m
    simp only [mipSC, SingleCutModel.toMipNNParams_network, SingleCutModel.toMipNNParams_contexts,
      hEmb, Fin.zero_eta, hPreSC, boundSC]
    fin_cases j <;> simp <;> constructor <;> linarith [(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2]
  have hBoundsMC : ∀ x ∈ P.firstStageFeasible, ∀ (lam : Fin 2) (m : Fin 1) (j : Fin 1),
      -boundMC lam m j ≤ mipMC.network.preAct (Fin.append x (mipMC.contexts lam)) m j ∧
        mipMC.network.preAct (Fin.append x (mipMC.contexts lam)) m j ≤ boundMC lam m j := by
    intro x hx lam m j; fin_cases m
    simp only [mipMC, MultiCutModel.toMipNNParams_network, MultiCutModel.toMipNNParams_contexts,
      Fin.zero_eta, hPreMC, boundMC]
    fin_cases lam <;> simp [ξ] <;> constructor <;> linarith [(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2]
  have hLast : (Fin.last 0 : Fin 1) = 0 := rfl
  have hExactSC : ∀ x ∈ P.firstStageFeasible, mipSC.surrogateObj x = P.efValueObj p ξ x := by
    intro x _; rw [SingleCutModel.toMipNNParams_surrogateObj, M_SC.surrogateObj_def,
      TwoStageRecourseModel.efValueObj_def, M_SC.predict_def, hEmb, hEFRec,
      M_SC.predictor.eval_eq_sum_add, hLast, Fin.sum_univ_two,
      M_SC.predictor.evalHidden_eq_relu_preAct, M_SC.predictor.evalHidden_eq_relu_preAct,
      hPreSC x 0, hPreSC x 1]; simp [M_SC, neur2spWitnessSingleCutModel]
  have hExactMC : ∀ x ∈ P.firstStageFeasible, mipMC.surrogateObj x = P.efValueObj p ξ x := by
    intro x _; rw [MultiCutModel.toMipNNParams_surrogateObj, M_MC.surrogateObj_def,
      TwoStageRecourseModel.efValueObj_def, M_MC.predictExpected_apply,
      TwoStageRecourseModel.efRecourse_apply]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [M_MC.predictScenario_def, hRecVal x k, M_MC.predictor.eval_eq_sum_add, hLast,
      Fin.sum_univ_one, M_MC.predictor.evalHidden_eq_relu_preAct, hPreMC x k 0]
    simp [M_MC, neur2spWitnessMultiCutModel, yOpt]
  let xOpt : Fin 2 → ℝ := ![5, 0]
  have hxOpt : xOpt ∈ P.firstStageFeasible := fun i ↦ by fin_cases i <;> norm_num [xOpt]
  have hxOptMin : IsMinOn (P.efValueObj p ξ) P.firstStageFeasible xOpt :=
    isMinOn_iff.mpr fun x _ ↦ by
    have h35 : Real.relu (3 - 5 : ℝ) = 0 := Real.relu_of_nonpos (by norm_num)
    have hOptVal : P.efValueObj p ξ xOpt = 5 := by
      rw [TwoStageRecourseModel.efValueObj_apply, hEFRec]
      simp [P, neur2spWitnessRecourseModel, xOpt, dotProduct, Fin.sum_univ_two, h35]
    have hXVal : P.efValueObj p ξ x =
        x 0 + x 1 + Real.relu (3 - x 0 - x 1) + Real.relu (5 - x 0 - x 1) := by
      rw [TwoStageRecourseModel.efValueObj_apply, hEFRec]
      simp only [P, neur2spWitnessRecourseModel, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]; ring
    rw [hOptVal, hXVal]; linarith [Real.relu_nonneg (3 - x 0 - x 1), Real.le_relu (5 - x 0 - x 1)]
  have hwSC : ∀ lam : Fin 1, 0 ≤ mipSC.weights lam := fun _ ↦ by simp [mipSC]
  obtain ⟨solSC, hSCFeas, hSCMin, _, _⟩ := exists_isMinOn_mipNNObj_of_isCompact
    (M := mipSC) isCompact_invpFirstStageFeasible ⟨xOpt, hxOpt⟩ hwSC
  obtain ⟨solMC, hMCFeas, hMCMin, _, _⟩ := exists_isMinOn_mipNNObj_of_isCompact
    (M := mipMC) isCompact_invpFirstStageFeasible ⟨xOpt, hxOpt⟩ hp
  obtain ⟨hxSC, hMinEF_SC, _⟩ :=
    isMinOn_efValueObj_of_isMinOn_mipNNObj rfl hwSC hExactSC hSCFeas hSCMin hxOpt hxOptMin
  obtain ⟨hxMC, hMinEF_MC, _⟩ :=
    isMinOn_efValueObj_of_isMinOn_mipNNObj rfl hp hExactMC hMCFeas hMCMin hxOpt hxOptMin
  obtain ⟨hMonoFeasSC, hMonoMinSC, _⟩ := isMinOn_monolithicEFObj_of_isMinOn_efValueObj
    hxSC hMinEF_SC hp (hyFeas solSC.x) (hyMin solSC.x) hBddFiber
  obtain ⟨hMonoFeasMC, hMonoMinMC, _⟩ := isMinOn_monolithicEFObj_of_isMinOn_efValueObj
    hxMC hMinEF_MC hp (hyFeas solMC.x) (hyMin solMC.x) hBddFiber
  have hBigMEqSC := bigMFeasibleSet_eq_feasibleSet_of_bounds (M := mipSC) hBoundsSC
  have hBigMEqMC := bigMFeasibleSet_eq_feasibleSet_of_bounds (M := mipMC) hBoundsMC
  exact ⟨hDistinct, isProbabilityMeasure_discreteScenarioMeasure ξ hp hSum,
    ⟨(solSC.x, yOpt solSC.x), hMonoFeasSC⟩, hBoundsSC, hBoundsMC,
    solSC, solMC, yOpt solSC.x, yOpt solMC.x,
    hBigMEqSC.symm ▸ hSCFeas, hBigMEqSC.symm ▸ hSCMin,
    hBigMEqMC.symm ▸ hMCFeas, hBigMEqMC.symm ▸ hMCMin,
    hMinEF_SC, hMinEF_MC, hMonoFeasSC, hMonoMinSC, hMonoFeasMC, hMonoMinMC⟩

end EndToEndWitness

end Papers.arxiv_2205_12006
