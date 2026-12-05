module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Papers.arxiv_2210_01443.Defs

import Mathlib.Data.Finset.Powerset

/-!
# Interaction-Model Deep Neural Network Carriers, Risk, and Initialization Law

Coordinate subspace projections, interaction-model parallel neural network architecture,
regularized empirical `L₂` risk, and block-independent random weight initialization law under
standard Lean axioms for Section 3.3 of Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`).

## Main declarations

* `card_interactionSubsets`, `coordSubspaceProj`, `coordSubspaceProjCLM`,
  `norm_coordSubspaceProj_le`, `coordSubspaceProj_mem_unitCube`, `coordSubspaceProj_mem_Icc`
* `InteractionDNNIdx`, `interactionOuterMask`, `interactionDNNIdxEquiv`, `card_interactionDNNIdx`,
  `InteractionDNNWeights`, `interactionSlice`, `norm_sq_interactionDNNWeights`, `interactionDNN`,
  `contDiff_interactionDNN_x`, `contDiff_interactionDNN_weights`,
  `differentiable_interactionDNN_weights`
* `interactionRegEmpRisk`, `interactionRegEmpRisk_nonneg`, `interactionRegEmpRisk_zero_outer`,
  `contDiff_interactionRegEmpRisk`, `differentiable_interactionRegEmpRisk`
* `interactionInitCoordLaw`, `interactionInitWeightLaw`, `map_eval_interactionInitWeightLaw`,
  `iIndepFun_eval_interactionInitWeightLaw`, `map_interactionSlice_interactionInitWeightLaw`,
  `iIndepFun_interactionSlice_interactionInitWeightLaw`,
  `ae_outer_eq_zero_interactionInitWeightLaw`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - `\label{se3sub3}` (lines 797–866): `coordSubspaceProj`, `InteractionDNNIdx`,
    `InteractionDNNWeights`, `interactionSlice`, `interactionDNN`, `interactionRegEmpRisk`,
    `interactionInitCoordLaw`, `interactionInitWeightLaw`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ContDiff ENNReal Topology

/-- The number of `d*`-element coordinate subsets of `Fin d` equals `Nat.choose d dStar`. -/
theorem card_interactionSubsets (d dStar : ℕ) :
    Fintype.card {S : Finset (Fin d) // S.card = dStar} = d.choose dStar := by
  simp

/-- Coordinate projection `x ↦ x_I` from `ℝ^d` onto `ℝ^{d*}` ordered via `I.1.orderEmbOfFin I.2`. -/
def coordSubspaceProj {d dStar : ℕ} (I : {S : Finset (Fin d) // S.card = dStar})
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin dStar) :=
  toLp 2 fun j : Fin dStar ↦ x (I.1.orderEmbOfFin I.2 j)

/-- Definitional expansion of `coordSubspaceProj`. -/
theorem coordSubspaceProj_def {d dStar : ℕ} (I : {S : Finset (Fin d) // S.card = dStar})
    (x : EuclideanSpace ℝ (Fin d)) :
    coordSubspaceProj I x = toLp 2 fun j : Fin dStar ↦ x (I.1.orderEmbOfFin I.2 j) := rfl

@[simp, grind =]
theorem coordSubspaceProj_apply {d dStar : ℕ} (I : {S : Finset (Fin d) // S.card = dStar})
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin dStar) :
    coordSubspaceProj I x j = x (I.1.orderEmbOfFin I.2 j) := rfl

/-- Squared-norm contractivity of `coordSubspaceProj I`. -/
theorem norm_sq_coordSubspaceProj_le {d dStar : ℕ} (I : {S : Finset (Fin d) // S.card = dStar})
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖coordSubspaceProj I x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let emb : Fin dStar ↪ Fin d := (I.1.orderEmbOfFin I.2).toEmbedding
  calc
    ∑ j : Fin dStar, (coordSubspaceProj I x j) ^ 2 =
        ∑ i ∈ Finset.univ.map emb, (x i) ^ 2 :=
          (Finset.sum_map Finset.univ emb (fun i ↦ (x i) ^ 2)).symm
    _ ≤ ∑ i : Fin d, (x i) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- `coordSubspaceProj I` is contractive (`‖coordSubspaceProj I x‖ ≤ ‖x‖`). -/
theorem norm_coordSubspaceProj_le {d dStar : ℕ} (I : {S : Finset (Fin d) // S.card = dStar})
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖coordSubspaceProj I x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_coordSubspaceProj_le I x)

/-- Bundled continuous linear coordinate projection `ℝ^d →L[ℝ] ℝ^{d*}` onto subset `I`. -/
def coordSubspaceProjCLM {d dStar : ℕ} (I : {S : Finset (Fin d) // S.card = dStar}) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin dStar) :=
  LinearMap.mkContinuous
    { toFun := coordSubspaceProj I
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }
    1
    (fun x ↦ by simpa using norm_coordSubspaceProj_le I x)

@[simp, grind =]
theorem coordSubspaceProjCLM_apply {d dStar : ℕ} (I : {S : Finset (Fin d) // S.card = dStar})
    (x : EuclideanSpace ℝ (Fin d)) :
    coordSubspaceProjCLM I x = coordSubspaceProj I x := rfl

/-- Operator norm bound `‖coordSubspaceProjCLM I‖ ≤ 1`. -/
theorem norm_coordSubspaceProjCLM_le {d dStar : ℕ}
    (I : {S : Finset (Fin d) // S.card = dStar}) :
    ‖coordSubspaceProjCLM I‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `coordSubspaceProj I` maps `EuclideanSpace.unitCube d` into `EuclideanSpace.unitCube dStar`. -/
theorem coordSubspaceProj_mem_unitCube {d dStar : ℕ}
    (I : {S : Finset (Fin d) // S.card = dStar}) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ EuclideanSpace.unitCube d) :
    coordSubspaceProj I x ∈ EuclideanSpace.unitCube dStar :=
  fun j ↦ hx (I.1.orderEmbOfFin I.2 j)

/-- `coordSubspaceProj I` preserves any coordinatewise box `[a, b]^d → [a, b]^{d*}`. -/
theorem coordSubspaceProj_mem_Icc {d dStar : ℕ}
    (I : {S : Finset (Fin d) // S.card = dStar}) {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, x i ∈ Icc a b) (j : Fin dStar) :
    coordSubspaceProj I x j ∈ Icc a b :=
  hx (I.1.orderEmbOfFin I.2 j)

/-- Parameter index type for the interaction-model neural network of Section 3.3. -/
inductive InteractionDNNIdx (K d dStar r L : ℕ) : Type
  | mk : {S : Finset (Fin d) // S.card = dStar} →
      ParallelDNNIdx K dStar r L → InteractionDNNIdx K d dStar r L
  deriving DecidableEq

/-- Boolean mask selecting the outer linear-combination weights of `InteractionDNNIdx`. -/
def interactionOuterMask {K d dStar r L : ℕ} : InteractionDNNIdx K d dStar r L → Bool
  | .mk _ idx => parallelOuterMask idx

@[simp, grind =]
theorem interactionOuterMask_mk {K d dStar r L : ℕ}
    (I : {S : Finset (Fin d) // S.card = dStar}) (idx : ParallelDNNIdx K dStar r L) :
    interactionOuterMask (.mk I idx) = parallelOuterMask idx := rfl

/-- Canonical bijection between `InteractionDNNIdx K d dStar r L` and the product of `d*`-element
subsets of `Fin d` with `ParallelDNNIdx K dStar r L`. -/
def interactionDNNIdxEquiv (K d dStar r L : ℕ) :
    InteractionDNNIdx K d dStar r L ≃
      {S : Finset (Fin d) // S.card = dStar} × ParallelDNNIdx K dStar r L where
  toFun | .mk I idx => (I, idx)
  invFun p := .mk p.1 p.2
  left_inv p := by cases p; rfl
  right_inv _ := rfl

/-- Finite-type instance on `InteractionDNNIdx K d dStar r L`. -/
instance instFintypeInteractionDNNIdx (K d dStar r L : ℕ) :
    Fintype (InteractionDNNIdx K d dStar r L) :=
  Fintype.ofEquiv _ (interactionDNNIdxEquiv K d dStar r L).symm

@[simp, grind =]
theorem card_interactionDNNIdx (K d dStar r L : ℕ) :
    Fintype.card (InteractionDNNIdx K d dStar r L) =
      d.choose dStar * Fintype.card (ParallelDNNIdx K dStar r L) := by
  rw [Fintype.card_congr (interactionDNNIdxEquiv K d dStar r L), Fintype.card_prod,
    card_interactionSubsets]

/-- Euclidean parameter space `ℝ^{InteractionDNNIdx K d dStar r L}` of the interaction model. -/
abbrev InteractionDNNWeights (K d dStar r L : ℕ) : Type :=
  EuclideanSpace ℝ (InteractionDNNIdx K d dStar r L)

private def interactionWeightProj {K d dStar r L : ℕ} (p : InteractionDNNIdx K d dStar r L) :
    InteractionDNNWeights K d dStar r L →L[ℝ] ℝ :=
  EuclideanSpace.proj p

/-- Continuous linear slice operator `w ↦ w_I` extracting the `ParallelDNNWeights K dStar r L`
component indexed by `I`. -/
def interactionSlice {K d dStar r L : ℕ} (I : {S : Finset (Fin d) // S.card = dStar}) :
    InteractionDNNWeights K d dStar r L →L[ℝ] ParallelDNNWeights K dStar r L :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ toLp 2 fun idx ↦ w (.mk I idx)
      map_add' := fun w₁ w₂ ↦ by ext idx; simp
      map_smul' := fun c w ↦ by ext idx; simp }
    1
    (fun w ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      let emb : ParallelDNNIdx K dStar r L ↪ InteractionDNNIdx K d dStar r L :=
        ⟨fun idx ↦ .mk I idx, fun a b hab ↦ by cases hab; rfl⟩
      calc
        ∑ idx : ParallelDNNIdx K dStar r L, (w (emb idx)) ^ 2 =
            ∑ p ∈ Finset.univ.map emb, (w p) ^ 2 :=
              (Finset.sum_map Finset.univ emb (fun p ↦ (w p) ^ 2)).symm
        _ ≤ ∑ p : InteractionDNNIdx K d dStar r L, (w p) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)

@[simp, grind =]
theorem interactionSlice_apply {K d dStar r L : ℕ} (I : {S : Finset (Fin d) // S.card = dStar})
    (w : InteractionDNNWeights K d dStar r L) (idx : ParallelDNNIdx K dStar r L) :
    interactionSlice I w idx = w (.mk I idx) := rfl

/-- Extensionality of `InteractionDNNWeights` across all subset slices `interactionSlice I`. -/
theorem interactionDNNWeights_ext {K d dStar r L : ℕ} {w w' : InteractionDNNWeights K d dStar r L}
    (h : ∀ I : {S : Finset (Fin d) // S.card = dStar},
      interactionSlice I w = interactionSlice I w') : w = w' := by
  ext ⟨I, idx⟩; simpa using congrArg (fun u : ParallelDNNWeights K dStar r L ↦ u idx) (h I)

/-- Orthogonal decomposition `‖w‖ ^ 2 = ∑ I, ‖interactionSlice I w‖ ^ 2`. -/
theorem norm_sq_interactionDNNWeights {K d dStar r L : ℕ}
    (w : InteractionDNNWeights K d dStar r L) :
    ‖w‖ ^ 2 = ∑ I : {S : Finset (Fin d) // S.card = dStar}, ‖interactionSlice I w‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, interactionSlice_apply]
  rw [← (interactionDNNIdxEquiv K d dStar r L).symm.sum_comp (fun p ↦ (w p) ^ 2),
    Fintype.sum_prod_type]; rfl

/-- Operator norm bound `‖interactionSlice I‖ ≤ 1`. -/
theorem norm_interactionSlice_opNorm_le {K d dStar r L : ℕ}
    (I : {S : Finset (Fin d) // S.card = dStar}) :
    ‖interactionSlice (K := K) (r := r) (L := L) I‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Norm contractivity `‖interactionSlice I w‖ ≤ ‖w‖`. -/
theorem norm_interactionSlice_le {K d dStar r L : ℕ}
    (I : {S : Finset (Fin d) // S.card = dStar}) (w : InteractionDNNWeights K d dStar r L) :
    ‖interactionSlice I w‖ ≤ ‖w‖ :=
  ((interactionSlice I).le_opNorm w).trans
    (mul_le_of_le_one_left (norm_nonneg w) (norm_interactionSlice_opNorm_le I))

/-- Interaction-model deep neural network `f_w(x) = ∑_{I ⊆ Fin d, |I| = d*} f_{w_I}(x_I)`. -/
def interactionDNN (σ : ℝ → ℝ) {K d dStar r L : ℕ}
    (w : InteractionDNNWeights K d dStar r L) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ I : {S : Finset (Fin d) // S.card = dStar},
    parallelDNN σ (interactionSlice I w) (coordSubspaceProj I x)

/-- Definitional expansion of `interactionDNN`. -/
theorem interactionDNN_def (σ : ℝ → ℝ) {K d dStar r L : ℕ}
    (w : InteractionDNNWeights K d dStar r L) (x : EuclideanSpace ℝ (Fin d)) :
    interactionDNN σ w x = ∑ I : {S : Finset (Fin d) // S.card = dStar},
      parallelDNN σ (interactionSlice I w) (coordSubspaceProj I x) := rfl

@[simp, grind =]
theorem interactionDNN_zero (σ : ℝ → ℝ) {K d dStar r L : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    interactionDNN σ (0 : InteractionDNNWeights K d dStar r L) x = 0 := by simp [interactionDNN]

/-- An interaction DNN whose outer weights vanish on all subsets `I` evaluates to `0` everywhere. -/
theorem interactionDNN_eq_zero_of_outer_eq_zero (σ : ℝ → ℝ) {K d dStar r L : ℕ}
    {w : InteractionDNNWeights K d dStar r L}
    (hw : ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
      interactionSlice I w (.outer k) = 0)
    (x : EuclideanSpace ℝ (Fin d)) : interactionDNN σ w x = 0 := by
  rw [interactionDNN_def]
  exact Finset.sum_eq_zero fun I _ ↦
    parallelDNN_eq_zero_of_outer_eq_zero σ (hw I) (coordSubspaceProj I x)

/-- Joint `C^N` smoothness of `(w, x) ↦ interactionDNN σ w x`. -/
theorem contDiff_interactionDNN_uncurry {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d dStar r L : ℕ} :
    ContDiff ℝ N (fun p : InteractionDNNWeights K d dStar r L × EuclideanSpace ℝ (Fin d) ↦
      interactionDNN σ p.1 p.2) :=
  ContDiff.sum fun I _ ↦ (contDiff_parallelDNN_uncurry hσ).comp
    ((((interactionSlice I).contDiff).comp contDiff_fst).prodMk
      (((coordSubspaceProjCLM I).contDiff).comp contDiff_snd))

/-- Input-space `C^N` smoothness of `x ↦ interactionDNN σ w x`. -/
theorem contDiff_interactionDNN_x {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d dStar r L : ℕ} (w : InteractionDNNWeights K d dStar r L) :
    ContDiff ℝ N (interactionDNN σ w) :=
  (contDiff_interactionDNN_uncurry hσ).comp (contDiff_const.prodMk contDiff_id)

/-- Parameter-space `C^N` smoothness of `w ↦ interactionDNN σ w x`. -/
theorem contDiff_interactionDNN_weights {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d dStar r L : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ N (fun w : InteractionDNNWeights K d dStar r L ↦ interactionDNN σ w x) :=
  (contDiff_interactionDNN_uncurry hσ).comp (contDiff_id.prodMk contDiff_const)

/-- Parameter-space differentiability of `w ↦ interactionDNN σ w x`. -/
theorem differentiable_interactionDNN_weights {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {K d dStar r L : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun w : InteractionDNNWeights K d dStar r L ↦ interactionDNN σ w x) :=
  Differentiable.fun_sum fun I _ ↦ (differentiable_parallelDNN_weights hσ
    (coordSubspaceProj I x)).comp (interactionSlice I).differentiable

/-- Regularized empirical `L₂` risk of the interaction-model neural network:
`F_n(w) = n⁻¹ ∑_{i=1}^n (Y_i - f_w(X_i))^2 + c_3 ∑_{|I| = d*} ∑_{k=1}^K ((w_I)_{1, 1, k}^{(L)})^2`
(guarded to `0` empirical average when `n = 0`). -/
def interactionRegEmpRisk (σ : ℝ → ℝ) {K d dStar r L n : ℕ} (c3 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : InteractionDNNWeights K d dStar r L) : ℝ :=
  (if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - interactionDNN σ w (X i)) ^ 2) +
    c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
      ∑ k : Fin K, (interactionSlice I w (.outer k)) ^ 2

/-- Definitional expansion of `interactionRegEmpRisk`. -/
theorem interactionRegEmpRisk_def (σ : ℝ → ℝ) {K d dStar r L n : ℕ} (c3 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : InteractionDNNWeights K d dStar r L) :
    interactionRegEmpRisk σ c3 X Y w =
      (if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - interactionDNN σ w (X i)) ^ 2) +
        c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin K, (interactionSlice I w (.outer k)) ^ 2 := rfl

@[simp, grind =]
theorem interactionRegEmpRisk_of_ne_zero (σ : ℝ → ℝ) {K d dStar r L n : ℕ} (hn : n ≠ 0)
    (c3 : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : InteractionDNNWeights K d dStar r L) :
    interactionRegEmpRisk σ c3 X Y w =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (Y i - interactionDNN σ w (X i)) ^ 2) +
        c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin K, (w (.mk I (.outer k))) ^ 2 := by simp [interactionRegEmpRisk, hn]

@[simp, grind =]
theorem interactionRegEmpRisk_zero_samples (σ : ℝ → ℝ) {K d dStar r L : ℕ} (c3 : ℝ)
    (X : Fin 0 → EuclideanSpace ℝ (Fin d)) (Y : Fin 0 → ℝ)
    (w : InteractionDNNWeights K d dStar r L) :
    interactionRegEmpRisk σ c3 X Y w =
      c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ k : Fin K, (w (.mk I (.outer k))) ^ 2 := by simp [interactionRegEmpRisk]

/-- Nonnegativity of `interactionRegEmpRisk` whenever `0 ≤ c3`. -/
theorem interactionRegEmpRisk_nonneg (σ : ℝ → ℝ) {K d dStar r L n : ℕ} {c3 : ℝ} (hc3 : 0 ≤ c3)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : InteractionDNNWeights K d dStar r L) :
    0 ≤ interactionRegEmpRisk σ c3 X Y w := by
  rw [interactionRegEmpRisk_def]
  refine add_nonneg ?_
    (mul_nonneg hc3 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When all outer weights vanish on every subset `I`, `interactionRegEmpRisk` reduces to
`n⁻¹ ∑_i Y_i^2`. -/
theorem interactionRegEmpRisk_zero_outer (σ : ℝ → ℝ) {K d dStar r L n : ℕ} (c3 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    {w : InteractionDNNWeights K d dStar r L}
    (hw : ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
      interactionSlice I w (.outer k) = 0) :
    interactionRegEmpRisk σ c3 X Y w =
      if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i) ^ 2 := by
  rw [interactionRegEmpRisk_def]
  have hw' : ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
      w (.mk I (.outer k)) = 0 := hw
  simp [interactionDNN_eq_zero_of_outer_eq_zero σ hw, hw']

/-- `C^N` smoothness of `interactionRegEmpRisk σ c3 X Y` whenever `ContDiff ℝ N σ`. -/
theorem contDiff_interactionRegEmpRisk {N : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ N σ)
    {K d dStar r L n : ℕ} (c3 : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    ContDiff ℝ N (fun w : InteractionDNNWeights K d dStar r L ↦
      interactionRegEmpRisk σ c3 X Y w) := by
  have hemp : ContDiff ℝ N (fun w : InteractionDNNWeights K d dStar r L ↦
      if n = 0 then (0 : ℝ)
      else (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - interactionDNN σ w (X i)) ^ 2) := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact contDiff_const
    · simp only [hn, ↓reduceIte]
      exact contDiff_const.mul (ContDiff.sum fun i _ ↦
        (contDiff_const.sub (contDiff_interactionDNN_weights hσ (X i))).pow 2)
  exact hemp.add (contDiff_const.mul (ContDiff.sum fun I _ ↦ ContDiff.sum fun k _ ↦
    ((interactionWeightProj (.mk I (.outer k))).contDiff).pow 2))

/-- Differentiability of `interactionRegEmpRisk σ c3 X Y` whenever `Differentiable ℝ σ`. -/
theorem differentiable_interactionRegEmpRisk {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {K d dStar r L n : ℕ} (c3 : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    Differentiable ℝ (fun w : InteractionDNNWeights K d dStar r L ↦
      interactionRegEmpRisk σ c3 X Y w) := by
  have hemp : Differentiable ℝ (fun w : InteractionDNNWeights K d dStar r L ↦
      if n = 0 then (0 : ℝ)
      else (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - interactionDNN σ w (X i)) ^ 2) := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact differentiable_const 0
    · simp only [hn, ↓reduceIte]
      refine (Differentiable.fun_sum fun i _ ↦ ?_).const_mul (n : ℝ)⁻¹
      have hdiff : Differentiable ℝ (fun w : InteractionDNNWeights K d dStar r L ↦
          Y i - interactionDNN σ w (X i)) :=
        (differentiable_const (Y i)).sub (differentiable_interactionDNN_weights hσ (X i))
      simp_rw [sq]; exact hdiff.mul hdiff
  refine hemp.add ((Differentiable.fun_sum fun I _ ↦
    Differentiable.fun_sum fun k _ ↦ ?_).const_mul c3)
  have hdiff := (interactionWeightProj (K := K) (d := d) (dStar := dStar) (r := r) (L := L)
    (.mk I (.outer k))).differentiable
  simp_rw [sq]; exact hdiff.mul hdiff

/-- Marginal coordinate initialization law for `InteractionDNNIdx K d dStar r L`. -/
def interactionInitCoordLaw {K d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    InteractionDNNIdx K d dStar r L → Measure ℝ | .mk _ idx => initCoordLaw c1 c2 tau n idx

@[simp, grind =]
theorem interactionInitCoordLaw_mk {K d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ)
    (I : {S : Finset (Fin d) // S.card = dStar}) (idx : ParallelDNNIdx K dStar r L) :
    interactionInitCoordLaw c1 c2 tau n (.mk I idx) = initCoordLaw c1 c2 tau n idx := rfl

/-- Probability-measure instance on `interactionInitCoordLaw`. -/
instance instIsProbabilityMeasureInteractionInitCoordLaw {K d dStar r L : ℕ}
    (c1 c2 tau : ℝ) (n : ℕ) (p : InteractionDNNIdx K d dStar r L) :
    IsProbabilityMeasure (interactionInitCoordLaw c1 c2 tau n p) := by
  cases p; dsimp [interactionInitCoordLaw]; infer_instance

/-- Joint random weight initialization measure on `InteractionDNNWeights K d dStar r L`. -/
def interactionInitWeightLaw {K d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    Measure (InteractionDNNWeights K d dStar r L) :=
  Measure.map (EuclideanSpace.equiv (InteractionDNNIdx K d dStar r L) ℝ).symm
    (Measure.pi (interactionInitCoordLaw c1 c2 tau n))

/-- Definitional expansion of `interactionInitWeightLaw`. -/
theorem interactionInitWeightLaw_def {K d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    interactionInitWeightLaw (K := K) (d := d) (dStar := dStar) (r := r) (L := L) c1 c2 tau n =
      Measure.map (EuclideanSpace.equiv (InteractionDNNIdx K d dStar r L) ℝ).symm
        (Measure.pi (interactionInitCoordLaw c1 c2 tau n)) := rfl

/-- Probability-measure instance on `interactionInitWeightLaw`. -/
instance instIsProbabilityMeasureInteractionInitWeightLaw {K d dStar r L : ℕ}
    (c1 c2 tau : ℝ) (n : ℕ) :
    IsProbabilityMeasure (interactionInitWeightLaw (K := K) (d := d) (dStar := dStar)
      (r := r) (L := L) c1 c2 tau n) := by rw [interactionInitWeightLaw_def]; infer_instance

@[simp]
theorem map_eval_interactionInitWeightLaw {K d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ)
    (p : InteractionDNNIdx K d dStar r L) :
    Measure.map (fun w : InteractionDNNWeights K d dStar r L ↦ w p)
      (interactionInitWeightLaw c1 c2 tau n) = interactionInitCoordLaw c1 c2 tau n p :=
  map_eval_euclideanPi (interactionInitCoordLaw c1 c2 tau n) p

/-- Coordinatewise mutual independence under `interactionInitWeightLaw`. -/
theorem iIndepFun_eval_interactionInitWeightLaw {K d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    iIndepFun (fun p (w : InteractionDNNWeights K d dStar r L) ↦ w p)
      (interactionInitWeightLaw c1 c2 tau n) :=
  iIndepFun_eval_euclideanPi (interactionInitCoordLaw c1 c2 tau n)

private lemma map_tuple_interactionSlice_interactionInitWeightLaw {K d dStar r L : ℕ}
    (c1 c2 tau : ℝ) (n : ℕ) :
    (interactionInitWeightLaw (K := K) (d := d) (dStar := dStar) (r := r) (L := L)
        c1 c2 tau n).map (fun w (I : {S : Finset (Fin d) // S.card = dStar}) ↦
          interactionSlice I w) =
      Measure.pi fun _ : {S : Finset (Fin d) // S.card = dStar} ↦
        initWeightLaw (K := K) (d := dStar) (r := r) (L := L) c1 c2 tau n :=
  map_blockSlice_euclideanPi (interactionDNNIdxEquiv K d dStar r L).symm
    (interactionInitCoordLaw c1 c2 tau n) interactionSlice
    (fun I w idx ↦ interactionSlice_apply I w idx)

/-- Under `interactionInitWeightLaw`, each subset slice `interactionSlice I` has law
`initWeightLaw (d := dStar) c1 c2 tau n`. -/
@[simp]
theorem map_interactionSlice_interactionInitWeightLaw {K d dStar r L : ℕ} (c1 c2 tau : ℝ)
    (n : ℕ) (I : {S : Finset (Fin d) // S.card = dStar}) :
    Measure.map (interactionSlice I) (interactionInitWeightLaw (K := K) (d := d) (dStar := dStar)
      (r := r) (L := L) c1 c2 tau n) =
      initWeightLaw (K := K) (d := dStar) (r := r) (L := L) c1 c2 tau n := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : {S : Finset (Fin d) // S.card = dStar} ↦
    initWeightLaw (K := K) (d := dStar) (r := r) (L := L) c1 c2 tau n) I
  rw [← hmp.map_eq, ← map_tuple_interactionSlice_interactionInitWeightLaw (d := d) c1 c2 tau n,
    Measure.map_map (measurable_pi_apply I)
      (Measurable.of_eval fun J ↦ (interactionSlice J).continuous.measurable)]; rfl

/-- Block mutual independence of `(interactionSlice I)_I` under `interactionInitWeightLaw`. -/
theorem iIndepFun_interactionSlice_interactionInitWeightLaw {K d dStar r L : ℕ}
    (c1 c2 tau : ℝ) (n : ℕ) :
    iIndepFun (fun I : {S : Finset (Fin d) // S.card = dStar} ↦
        interactionSlice (K := K) (r := r) (L := L) I)
      (interactionInitWeightLaw c1 c2 tau n) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (fun I ↦ (interactionSlice I).continuous.measurable.aemeasurable),
    map_tuple_interactionSlice_interactionInitWeightLaw]
  congr 1; funext I; exact (map_interactionSlice_interactionInitWeightLaw c1 c2 tau n I).symm

/-- Under `interactionInitWeightLaw`, all outer combination weights across all subsets `I` vanish
almost surely. -/
theorem ae_outer_eq_zero_interactionInitWeightLaw {K d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    ∀ᵐ w ∂interactionInitWeightLaw (K := K) (d := d) (dStar := dStar) (r := r) (L := L)
      c1 c2 tau n,
      ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K),
        interactionSlice I w (.outer k) = 0 := by
  rw [eventually_all]; intro I
  have hae := ae_outer_eq_zero_initWeightLaw (K := K) (d := dStar) (r := r) (L := L) c1 c2 tau n
  rw [← map_interactionSlice_interactionInitWeightLaw (d := d) c1 c2 tau n I] at hae
  exact ae_of_ae_map
    (interactionSlice (K := K) (r := r) (L := L) I).continuous.measurable.aemeasurable hae

end Papers.arxiv_2210_01443

end
