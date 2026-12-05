module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Problem Setup, Algorithms, and Mathematical Formulation of `AsyncDrop`

This module formalizes under standard Lean axioms the mathematical formulation of asynchronous
federated learning and asynchronous distributed dropout (`AsyncDrop` and `Hetero AsyncDrop`) from
arXiv:2210.16105 (v1).

## Main declarations

* `Papers.arxiv_2210_16105.empiricalLoss`, `Papers.arxiv_2210_16105.sgdStep`,
  `Papers.arxiv_2210_16105.localSgdIter`, `Papers.arxiv_2210_16105.clientLoss`, and
  `Papers.arxiv_2210_16105.flGlobalLoss`: supervised empirical risk, local SGD updates, and the
  distributed federated learning objective over $S$ clients.
* `Papers.arxiv_2210_16105.metaAsyncWriteBack`: global convex combination write-back of
  Meta Asynchronous FL.
* `Papers.arxiv_2210_16105.maskApply`, `Papers.arxiv_2210_16105.maskCompl`, and
  `Papers.arxiv_2210_16105.asyncDropWriteBack`: filter-wise masked parameter updates of
  `AsyncDrop`, together with complement decomposition, idempotence on
  binary masks, and reduction to Meta Asynchronous FL when all filters are active.
* `Papers.arxiv_2210_16105.weightScoreL1`, `Papers.arxiv_2210_16105.filterScoreL1`, and
  `Papers.arxiv_2210_16105.smartDropoutMask`: $\ell_1$ weight movement score and smart dropout
  mask generation of `Hetero AsyncDrop`.
* `Papers.arxiv_2210_16105.relu` and `Papers.arxiv_2210_16105.actInd`: ReLU activation
  $\sigma(z) = \max(z, 0)$ and half-space activation indicator
  $\mathbb{I}\{x; w\} = \mathbb{I}\{\langle x, w \rangle \ge 0\}$, with non-expansiveness and inner
  product factorization identities.
* `Papers.arxiv_2210_16105.sampleFrobNormSq`, `Papers.arxiv_2210_16105.patchedFrobNormSq`,
  `Papers.arxiv_2210_16105.PatchingOperator`,
  `Papers.arxiv_2210_16105.RawTrainingDataAssump`, and
  `Papers.arxiv_2210_16105.PatchedTrainingDataAssump`: channel patching operator $\hat{\phi}$
  and training data normalization assumptions.
* `Papers.arxiv_2210_16105.IsSecondLayerWeight`, `Papers.arxiv_2210_16105.filterInitMeasure`,
  and `Papers.arxiv_2210_16105.weightInitMeasure`: fixed Rademacher second-layer weights
  $a_{r j} \in \{\pm \frac{1}{p\sqrt{m}}\}$ and Gaussian first-layer initialization measure
  $\mathcal{N}(0, \kappa^2 I_d)^{\otimes m}$.
* `Papers.arxiv_2210_16105.cnnOutput`, `Papers.arxiv_2210_16105.scaledCnnOutput`,
  `Papers.arxiv_2210_16105.predVec`, `Papers.arxiv_2210_16105.mseLoss`,
  `Papers.arxiv_2210_16105.subnetOutput`, `Papers.arxiv_2210_16105.subnetGrad`, and
  `Papers.arxiv_2210_16105.fullGrad`: one-hidden-layer CNN predictions, subnetwork outputs,
  MSE regression loss, and subnetwork/full-network gradients.
* `Papers.arxiv_2210_16105.IsBinaryMask`, `Papers.arxiv_2210_16105.filterCount`,
  `Papers.arxiv_2210_16105.filterNormalizer`, `Papers.arxiv_2210_16105.filterActiveInd`,
  `Papers.arxiv_2210_16105.activeProb`, `Papers.arxiv_2210_16105.mixingCoeff`,
  `Papers.arxiv_2210_16105.tildePred`, `Papers.arxiv_2210_16105.tildePredVec`,
  `Papers.arxiv_2210_16105.aggSurrogateGrad`, `Papers.arxiv_2210_16105.asyncDropStep`, and
  `Papers.arxiv_2210_16105.asyncDropTrajectory`: multi-client mask normalizers $N_{r,t}$ and
  $N_{r,t}^\perp$, mixing coefficients $\nu_{r,r',t}$, surrogate prediction $\tilde{u}_{r,t}^{(i)}$,
  aggregated surrogate gradient $\mathbf{g}_{r,t}$, and delayed asynchronous trajectory updates,
  together with the algebraic decompositions of Appendix C and
  Appendix D.4.

## Source correspondence

* Section 2 (`AsyncDrop.tex`, lines 184–254): empirical loss, SGD step, FL objective, and
  Algorithm 1.
* Section 4 (`AsyncDrop.tex`, lines 298–405): Algorithm 2, one-hidden-
  layer CNN architecture, Assumption 4.1, Assumption 4.2, and delayed gradient descent update.
* Section 5 (`AsyncDrop.tex`, lines 469–589): Algorithm 3, weight
  movement $\ell_1$ score $v(\mathbf{W}_t^j) = \|\mathbf{W}_t^j - \mathbf{W}_0^j\|_1$, and smart
  dropout mask generation.
* Appendix C (`\label{detailed_math_form}`, `AsyncDrop.tex`, lines 995–1049) and Appendix D.4
  (`AsyncDrop.tex`, lines 1254–1281): multi-client subnetwork predictions, surrogate gradients,
  normalizers $N_{r,t}$ and $N_{r,t}^\perp$, mixing coefficients $\nu_{r,r',t}$, and surrogate
  gradient decompositions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2210_16105

noncomputable section

/-! ### Part 1: Federated Learning Objective and Asynchronous Algorithms -/

/-- Empirical supervised training loss $\mathcal{L}(w) = \frac{1}{n} \sum_{i=1}^n \ell(w, d_i)$. -/
def empiricalLoss {W α : Type*} (n : ℕ) (ℓ : W → α → ℝ) (D : Fin n → α) (w : W) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ w (D i)
theorem empiricalLoss_def {W α : Type*} (n : ℕ) (ℓ : W → α → ℝ) (D : Fin n → α) (w : W) :
    empiricalLoss n ℓ D w = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ w (D i) := rfl
theorem empiricalLoss_nonneg {W α : Type*} (n : ℕ) (ℓ : W → α → ℝ) (D : Fin n → α) (w : W)
    (hℓ : ∀ i, 0 ≤ ℓ w (D i)) : 0 ≤ empiricalLoss n ℓ D w :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun i _ ↦ hℓ i)

/-- Single stochastic gradient descent update $w_{t+1} = w_t - \eta g_t$. -/
def sgdStep {E : Type*} [AddCommGroup E] [Module ℝ E] (η : ℝ) (w g : E) : E := w - η • g
theorem sgdStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (η : ℝ) (w g : E) :
    sgdStep η w g = w - η • g := rfl
@[simp] theorem sgdStep_zero_lr {E : Type*} [AddCommGroup E] [Module ℝ E] (w g : E) :
    sgdStep 0 w g = w := by simp [sgdStep]
@[simp] theorem sgdStep_zero_grad {E : Type*} [AddCommGroup E] [Module ℝ E] (η : ℝ) (w : E) :
    sgdStep η w 0 = w := by simp [sgdStep]

/-- Multi-step local SGD iteration executing $l$ sequential local updates
$w_{j+1} = w_j - \eta \mathrm{grad}(j, w_j)$ starting from $w_0$. -/
def localSgdIter {E : Type*} [AddCommGroup E] [Module ℝ E] (η : ℝ) : ℕ → (ℕ → E → E) → E → E
  | 0, _, w₀ => w₀
  | l + 1, grad, w₀ =>
      let w_l := localSgdIter η l grad w₀
      sgdStep η w_l (grad l w_l)
@[simp] theorem localSgdIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : ℝ) (grad : ℕ → E → E) (w₀ : E) : localSgdIter η 0 grad w₀ = w₀ := rfl
@[simp] theorem localSgdIter_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : ℝ) (l : ℕ) (grad : ℕ → E → E) (w₀ : E) :
    localSgdIter η (l + 1) grad w₀ =
      sgdStep η (localSgdIter η l grad w₀) (grad l (localSgdIter η l grad w₀)) := rfl
theorem localSgdIter_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : ℝ) (grad : ℕ → E → E) (w₀ : E) :
    localSgdIter η 1 grad w₀ = w₀ - η • grad 0 w₀ := rfl
@[simp] theorem localSgdIter_zero_lr {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : ℕ) (grad : ℕ → E → E) (w₀ : E) : localSgdIter 0 l grad w₀ = w₀ := by
  induction l with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Local loss function $\ell(w, \mathcal{D}_i) = \frac{1}{|\mathcal{D}_i|}
\sum_{z \in \mathcal{D}_i} \ell(w, z)$ on client dataset $\mathcal{D}_i$. -/
def clientLoss {W α : Type*} (ℓ : W → α → ℝ) (D_i : Finset α) (w : W) : ℝ :=
  (D_i.card : ℝ)⁻¹ * ∑ z ∈ D_i, ℓ w z
theorem clientLoss_def {W α : Type*} (ℓ : W → α → ℝ) (D_i : Finset α) (w : W) :
    clientLoss ℓ D_i w = (D_i.card : ℝ)⁻¹ * ∑ z ∈ D_i, ℓ w z := rfl
@[simp] theorem clientLoss_empty {W α : Type*} (ℓ : W → α → ℝ) (w : W) :
    clientLoss ℓ (∅ : Finset α) w = 0 := by simp [clientLoss]
theorem clientLoss_nonneg {W α : Type*} (ℓ : W → α → ℝ) (D_i : Finset α) (w : W)
    (hℓ : ∀ z ∈ D_i, 0 ≤ ℓ w z) : 0 ≤ clientLoss ℓ D_i w :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D_i.card)) (sum_nonneg hℓ)

/-- Distributed federated learning global objective
$\mathcal{L}(w) = \frac{1}{S} \sum_{i=1}^S \ell(w, \mathcal{D}_i)$ across $S$ clients. -/
def flGlobalLoss {W α : Type*} (S : ℕ) (ℓ : W → α → ℝ) (D : Fin S → Finset α) (w : W) : ℝ :=
  (S : ℝ)⁻¹ * ∑ i : Fin S, clientLoss ℓ (D i) w
theorem flGlobalLoss_def {W α : Type*} (S : ℕ) (ℓ : W → α → ℝ) (D : Fin S → Finset α) (w : W) :
    flGlobalLoss S ℓ D w = (S : ℝ)⁻¹ * ∑ i : Fin S, clientLoss ℓ (D i) w := rfl
theorem flGlobalLoss_nonneg {W α : Type*} (S : ℕ) (ℓ : W → α → ℝ) (D : Fin S → Finset α) (w : W)
    (hℓ : ∀ i, ∀ z ∈ D i, 0 ≤ ℓ w z) : 0 ≤ flGlobalLoss S ℓ D w :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S))
    (sum_nonneg fun i _ ↦ clientLoss_nonneg ℓ (D i) w (hℓ i))

/-- Global model write-back rule $(1 - \alpha) W + \alpha W_{\mathrm{local}}$ in Meta Asynchronous
Federated Learning. -/
def metaAsyncWriteBack {E : Type*} [AddCommGroup E] [Module ℝ E] (α : ℝ) (W W_local : E) : E :=
  (1 - α) • W + α • W_local
theorem metaAsyncWriteBack_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (W W_local : E) : metaAsyncWriteBack α W W_local = (1 - α) • W + α • W_local := rfl
@[simp] theorem metaAsyncWriteBack_self {E : Type*} [AddCommGroup E] [Module ℝ E] (α : ℝ) (W : E) :
    metaAsyncWriteBack α W W = W := by rw [metaAsyncWriteBack, ← add_smul, sub_add_cancel, one_smul]
@[simp] theorem metaAsyncWriteBack_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (W W_local : E) :
    metaAsyncWriteBack 0 W W_local = W := by simp [metaAsyncWriteBack]
@[simp] theorem metaAsyncWriteBack_one {E : Type*} [AddCommGroup E] [Module ℝ E] (W W_local : E) :
    metaAsyncWriteBack 1 W W_local = W_local := by simp [metaAsyncWriteBack]
theorem metaAsyncWriteBack_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (W W_local Wstar : E) :
    metaAsyncWriteBack α W W_local - Wstar =
      (1 - α) • (W - Wstar) + α • (W_local - Wstar) := by
  have h1 : Wstar = (1 - α) • Wstar + α • Wstar := by
    rw [← add_smul, sub_add_cancel, one_smul]
  calc
    metaAsyncWriteBack α W W_local - Wstar
      = ((1 - α) • W + α • W_local) - ((1 - α) • Wstar + α • Wstar) := by
          rw [metaAsyncWriteBack, ← h1]
    _ = (1 - α) • (W - Wstar) + α • (W_local - Wstar) := by simp [smul_sub, add_sub_add_comm]
theorem norm_metaAsyncWriteBack_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (W W_local Wstar : E) :
    ‖metaAsyncWriteBack α W W_local - Wstar‖ ≤
      (1 - α) * ‖W - Wstar‖ + α * ‖W_local - Wstar‖ := by
  rw [metaAsyncWriteBack_sub_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα₁), Real.norm_of_nonneg hα₀]

/-- Filter-wise dropout mask application $(W \odot M)_r = M_r W_r$ on $m$ filters in
$\mathbb{R}^d$. -/
def maskApply {m d : ℕ} (M : Fin m → ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m) : EuclideanSpace ℝ (Fin d) := M r • W r
@[simp] theorem maskApply_apply {m d : ℕ} (M : Fin m → ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d))
    (r : Fin m) : maskApply M W r = M r • W r := rfl

/-- Complementary filter mask $M_r^c = 1 - M_r$. -/
def maskCompl {m : ℕ} (M : Fin m → ℝ) (r : Fin m) : ℝ := 1 - M r
@[simp] theorem maskCompl_apply {m : ℕ} (M : Fin m → ℝ) (r : Fin m) : maskCompl M r = 1 - M r := rfl
@[simp] theorem maskCompl_maskCompl {m : ℕ} (M : Fin m → ℝ) : maskCompl (maskCompl M) = M := by
  ext r; simp [maskCompl]
theorem maskApply_add_maskApply_maskCompl {m d : ℕ} (M : Fin m → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    maskApply M W + maskApply (maskCompl M) W = W := by
  ext r k; simp [maskApply, maskCompl, ← add_smul]
theorem maskApply_maskCompl_add_maskApply {m d : ℕ} (M : Fin m → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    maskApply (maskCompl M) W + maskApply M W = W := by
  rw [add_comm, maskApply_add_maskApply_maskCompl]
theorem maskApply_idem_of_isBinaryMask {m d : ℕ} (M : Fin m → ℝ)
    (hM : ∀ r, M r = 0 ∨ M r = 1) (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    maskApply M (maskApply M W) = maskApply M W := by
  ext r k; rcases hM r with h | h <;> simp [maskApply, h]
theorem maskApply_comp_maskCompl_of_isBinaryMask {m d : ℕ} (M : Fin m → ℝ)
    (hM : ∀ r, M r = 0 ∨ M r = 1) (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    maskApply M (maskApply (maskCompl M) W) = 0 := by
  ext r k; rcases hM r with h | h <;> simp [maskApply, maskCompl, h]

/-- Masked asynchronous global model write-back rule
$W_{t+1} = W_t \odot M^c + ((1 - \alpha) W_t + \alpha W_{i,t}) \odot M$ of `AsyncDrop`. -/
def asyncDropWriteBack {m d : ℕ} (α : ℝ) (M : Fin m → ℝ)
    (W W_local : Fin m → EuclideanSpace ℝ (Fin d)) : Fin m → EuclideanSpace ℝ (Fin d) :=
  maskApply (maskCompl M) W + maskApply M (metaAsyncWriteBack α W W_local)
@[simp] theorem asyncDropWriteBack_apply {m d : ℕ} (α : ℝ) (M : Fin m → ℝ)
    (W W_local : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    asyncDropWriteBack α M W W_local r =
      (1 - M r) • W r + M r • ((1 - α) • W r + α • W_local r) := rfl
theorem asyncDropWriteBack_apply_of_eq_zero {m d : ℕ} (α : ℝ) (M : Fin m → ℝ)
    (W W_local : Fin m → EuclideanSpace ℝ (Fin d)) {r : Fin m} (hr : M r = 0) :
    asyncDropWriteBack α M W W_local r = W r := by simp [asyncDropWriteBack_apply, hr]
theorem asyncDropWriteBack_apply_of_eq_one {m d : ℕ} (α : ℝ) (M : Fin m → ℝ)
    (W W_local : Fin m → EuclideanSpace ℝ (Fin d)) {r : Fin m} (hr : M r = 1) :
    asyncDropWriteBack α M W W_local r = (1 - α) • W r + α • W_local r := by
  simp [asyncDropWriteBack_apply, hr]
@[simp] theorem asyncDropWriteBack_ones {m d : ℕ} (α : ℝ)
    (W W_local : Fin m → EuclideanSpace ℝ (Fin d)) :
    asyncDropWriteBack α (fun _ ↦ 1) W W_local = metaAsyncWriteBack α W W_local := by
  ext r k; simp [asyncDropWriteBack_apply, metaAsyncWriteBack]
@[simp] theorem asyncDropWriteBack_zeros {m d : ℕ} (α : ℝ)
    (W W_local : Fin m → EuclideanSpace ℝ (Fin d)) :
    asyncDropWriteBack α (fun _ ↦ 0) W W_local = W := by ext r k; simp [asyncDropWriteBack_apply]
@[simp] theorem asyncDropWriteBack_self {m d : ℕ} (α : ℝ) (M : Fin m → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) : asyncDropWriteBack α M W W = W := by
  unfold asyncDropWriteBack
  rw [metaAsyncWriteBack_self, maskApply_maskCompl_add_maskApply]

/-- Coordinatewise $\ell_1$ weight movement score $v(w_t) = \|w_t - w_0\|_1$. -/
def weightScoreL1 {d : ℕ} (w_t w_0 : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ k : Fin d, |w_t k - w_0 k|
theorem weightScoreL1_def {d : ℕ} (w_t w_0 : EuclideanSpace ℝ (Fin d)) :
    weightScoreL1 w_t w_0 = ∑ k : Fin d, |w_t k - w_0 k| := rfl
theorem weightScoreL1_nonneg {d : ℕ} (w_t w_0 : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightScoreL1 w_t w_0 := sum_nonneg fun k _ ↦ abs_nonneg (w_t k - w_0 k)
@[simp] theorem weightScoreL1_self {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    weightScoreL1 w w = 0 := by simp [weightScoreL1]
theorem weightScoreL1_symm {d : ℕ} (w_t w_0 : EuclideanSpace ℝ (Fin d)) :
    weightScoreL1 w_t w_0 = weightScoreL1 w_0 w_t :=
  sum_congr rfl fun k _ ↦ abs_sub_comm (w_t k) (w_0 k)
theorem weightScoreL1_triangle {d : ℕ} (w₁ w₂ w₃ : EuclideanSpace ℝ (Fin d)) :
    weightScoreL1 w₁ w₃ ≤ weightScoreL1 w₁ w₂ + weightScoreL1 w₂ w₃ := by
  unfold weightScoreL1
  rw [← sum_add_distrib]
  exact sum_le_sum fun k _ ↦ abs_sub_le (w₁ k) (w₂ k) (w₃ k)

/-- Group/filter $\ell_1$ movement score $v(\mathbf{W}_t^j) = \|\mathbf{W}_t^j - \mathbf{W}_0^j\|_1$
for the $j$-th filter in `Hetero AsyncDrop`. -/
def filterScoreL1 {m d : ℕ} (W_t W_0 : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) : ℝ :=
  weightScoreL1 (W_t j) (W_0 j)
theorem filterScoreL1_def {m d : ℕ} (W_t W_0 : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    filterScoreL1 W_t W_0 j = weightScoreL1 (W_t j) (W_0 j) := rfl
theorem filterScoreL1_nonneg {m d : ℕ} (W_t W_0 : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    0 ≤ filterScoreL1 W_t W_0 j := weightScoreL1_nonneg (W_t j) (W_0 j)
@[simp] theorem filterScoreL1_self {m d : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    filterScoreL1 W W j = 0 := weightScoreL1_self (W j)

/-- Smart dropout mask generator in `Hetero AsyncDrop` that nullifies filters in `dropSet`. -/
def smartDropoutMask {m : ℕ} (dropSet : Finset (Fin m)) (j : Fin m) : ℝ :=
  if j ∈ dropSet then 0 else 1
theorem smartDropoutMask_def {m : ℕ} (dropSet : Finset (Fin m)) (j : Fin m) :
    smartDropoutMask dropSet j = if j ∈ dropSet then 0 else 1 := rfl
theorem smartDropoutMask_of_mem {m : ℕ} {dropSet : Finset (Fin m)} {j : Fin m}
    (hj : j ∈ dropSet) : smartDropoutMask dropSet j = 0 := by simp [smartDropoutMask, hj]
theorem smartDropoutMask_of_not_mem {m : ℕ} {dropSet : Finset (Fin m)} {j : Fin m}
    (hj : j ∉ dropSet) : smartDropoutMask dropSet j = 1 := by simp [smartDropoutMask, hj]
theorem smartDropoutMask_eq_zero_or_one {m : ℕ} (dropSet : Finset (Fin m)) (j : Fin m) :
    smartDropoutMask dropSet j = 0 ∨ smartDropoutMask dropSet j = 1 := by
  unfold smartDropoutMask; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
theorem sum_smartDropoutMask {m : ℕ} (dropSet : Finset (Fin m)) :
    ∑ j : Fin m, smartDropoutMask dropSet j = (m : ℝ) - (dropSet.card : ℝ) := by
  unfold smartDropoutMask
  have h : (∑ j : Fin m, if j ∈ dropSet then (0 : ℝ) else 1) +
      (∑ j : Fin m, if j ∈ dropSet then (1 : ℝ) else 0) = (m : ℝ) := by
    rw [← sum_add_distrib]
    have h1 : ∀ j : Fin m,
        (if j ∈ dropSet then (0 : ℝ) else 1) + (if j ∈ dropSet then 1 else 0) = 1 := by
      intro j; split_ifs <;> ring
    simp [h1]
  have h2 : (∑ j : Fin m, if j ∈ dropSet then (1 : ℝ) else 0) = (dropSet.card : ℝ) := by simp
  linarith

/-! ### Part 2: One-Hidden-Layer CNN, Patching Operator, and Standing Assumptions -/

/-- Rectified Linear Unit (ReLU) activation function $\sigma(z) = \max(z, 0)$. -/
def relu (z : ℝ) : ℝ := max z 0
theorem relu_def (z : ℝ) : relu z = max z 0 := rfl
theorem relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right z 0
@[simp] theorem relu_zero : relu 0 = 0 := max_self 0
theorem relu_of_nonneg {z : ℝ} (hz : 0 ≤ z) : relu z = z := max_eq_left hz
theorem relu_of_nonpos {z : ℝ} (hz : z ≤ 0) : relu z = 0 := max_eq_right hz
@[simp] theorem abs_relu (z : ℝ) : |relu z| = relu z := abs_of_nonneg (relu_nonneg z)
theorem abs_relu_le_abs (z : ℝ) : |relu z| ≤ |z| := by
  rw [abs_relu, relu_def]; exact max_le (le_abs_self z) (abs_nonneg z)
theorem relu_le_abs (z : ℝ) : relu z ≤ |z| := by rw [← abs_relu z]; exact abs_relu_le_abs z
theorem relu_sq_le_sq (z : ℝ) : (relu z) ^ 2 ≤ z ^ 2 := by
  simpa using sq_le_sq.mpr (abs_relu_le_abs z)
theorem relu_eq_mul_if (z : ℝ) : relu z = z * (if 0 ≤ z then 1 else 0) := by
  split_ifs with hz
  · rw [mul_one, relu_of_nonneg hz]
  · push Not at hz; rw [mul_zero, relu_of_nonpos (le_of_lt hz)]
theorem abs_relu_sub_relu_le (a b : ℝ) : |relu a - relu b| ≤ |a - b| := by
  unfold relu
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_left ha, max_eq_left hb]
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    exact ( by linarith : a ≤ a - b ).trans (le_abs_self (a - b))
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_sub_comm]
    exact ( by linarith : b ≤ b - a ).trans (le_abs_self (b - a))
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg (a - b)

/-- Half-space activation indicator $\mathbb{I}\{x; w\} := \mathbb{I}\{\langle x, w \rangle \ge 0\}$
for $x, w \in \mathbb{R}^d$. -/
def actInd {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) : ℝ := if 0 ≤ ⟪x, w⟫ then 1 else 0
theorem actInd_def {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    actInd x w = if 0 ≤ ⟪x, w⟫ then 1 else 0 := rfl
theorem actInd_of_nonneg {d : ℕ} {x w : EuclideanSpace ℝ (Fin d)} (h : 0 ≤ ⟪x, w⟫) :
    actInd x w = 1 := by simp [actInd, h]
theorem actInd_of_neg {d : ℕ} {x w : EuclideanSpace ℝ (Fin d)} (h : ⟪x, w⟫ < 0) :
    actInd x w = 0 := by simp [actInd, not_le.mpr h]
theorem actInd_eq_zero_or_one {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    actInd x w = 0 ∨ actInd x w = 1 := by
  unfold actInd; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
theorem actInd_nonneg {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) : 0 ≤ actInd x w := by
  rcases actInd_eq_zero_or_one x w with h | h <;> linarith
theorem actInd_le_one {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) : actInd x w ≤ 1 := by
  rcases actInd_eq_zero_or_one x w with h | h <;> linarith
theorem abs_actInd_le_one {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) : |actInd x w| ≤ 1 := by
  rw [abs_of_nonneg (actInd_nonneg x w)]; exact actInd_le_one x w
@[simp] theorem actInd_sq_eq_self {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    (actInd x w) ^ 2 = actInd x w := by
  rcases actInd_eq_zero_or_one x w with h | h <;> rw [h] <;> norm_num
@[simp] theorem actInd_mul_self {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    actInd x w * actInd x w = actInd x w := by
  rcases actInd_eq_zero_or_one x w with h | h <;> rw [h] <;> norm_num
theorem actInd_smul_right_of_pos {d : ℕ} (x w : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) : actInd x (c • w) = actInd x w := by
  simp [actInd, inner_smul_right, mul_nonneg_iff_of_pos_left hc]
theorem relu_inner_eq_inner_mul_actInd {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    relu ⟪x, w⟫ = ⟪x, w⟫ * actInd x w := by rw [relu_eq_mul_if, actInd]
theorem abs_relu_inner_le {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    |relu ⟪x, w⟫| ≤ ‖x‖ * ‖w‖ := (abs_relu_le_abs _).trans (abs_real_inner_le_norm x w)
theorem abs_relu_inner_sub_le {d : ℕ} (x w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    |relu ⟪x, w₁⟫ - relu ⟪x, w₂⟫| ≤ ‖x‖ * ‖w₁ - w₂‖ := by
  refine (abs_relu_sub_relu_le _ _).trans ?_
  rw [← inner_sub_right]; exact abs_real_inner_le_norm x (w₁ - w₂)
theorem relu_inner_sub_eq_of_actInd_eq {d : ℕ} (x w₁ w₂ : EuclideanSpace ℝ (Fin d))
    (h : actInd x w₁ = actInd x w₂) :
    relu ⟪x, w₁⟫ - relu ⟪x, w₂⟫ = ⟪x, w₁ - w₂⟫ * actInd x w₁ := by
  rw [relu_inner_eq_inner_mul_actInd x w₁, relu_inner_eq_inner_mul_actInd x w₂, ← h,
    ← sub_mul, inner_sub_right]

/-- Squared Frobenius norm $\|\mathbf{x}\|_F^2 = \sum_{c=1}^{\hat{d}} \sum_{j=1}^p x_{c,j}^2$ of a
raw multi-channel sample matrix $\mathbf{x} \in \mathbb{R}^{\hat{d} \times p}$. -/
def sampleFrobNormSq {dHat p : ℕ} (x : Matrix (Fin dHat) (Fin p) ℝ) : ℝ :=
  ∑ c : Fin dHat, ∑ j : Fin p, (x c j) ^ 2
theorem sampleFrobNormSq_def {dHat p : ℕ} (x : Matrix (Fin dHat) (Fin p) ℝ) :
    sampleFrobNormSq x = ∑ c : Fin dHat, ∑ j : Fin p, (x c j) ^ 2 := rfl
theorem sampleFrobNormSq_nonneg {dHat p : ℕ} (x : Matrix (Fin dHat) (Fin p) ℝ) :
    0 ≤ sampleFrobNormSq x := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Frobenius norm $\|\hat{\mathbf{x}}\|_F^2 = \sum_{j=1}^p \|\hat{\mathbf{x}}^{(j)}\|_2^2$
of a patched sample $\hat{\mathbf{x}} \in (\mathbb{R}^d)^p$. -/
def patchedFrobNormSq {p d : ℕ} (xHat : Fin p → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin p, ‖xHat j‖ ^ 2
theorem patchedFrobNormSq_def {p d : ℕ} (xHat : Fin p → EuclideanSpace ℝ (Fin d)) :
    patchedFrobNormSq xHat = ∑ j : Fin p, ‖xHat j‖ ^ 2 := rfl
theorem patchedFrobNormSq_nonneg {p d : ℕ} (xHat : Fin p → EuclideanSpace ℝ (Fin d)) :
    0 ≤ patchedFrobNormSq xHat := sum_nonneg fun _ _ ↦ sq_nonneg _
theorem norm_sq_le_patchedFrobNormSq {p d : ℕ} (xHat : Fin p → EuclideanSpace ℝ (Fin d))
    (j : Fin p) : ‖xHat j‖ ^ 2 ≤ patchedFrobNormSq xHat :=
  single_le_sum (f := fun j' : Fin p ↦ ‖xHat j'‖ ^ 2)
    (fun j' _ ↦ sq_nonneg ‖xHat j'‖) (mem_univ j)
theorem norm_le_one_of_patchedFrobNormSq_le_one {p d : ℕ}
    {xHat : Fin p → EuclideanSpace ℝ (Fin d)} (h : patchedFrobNormSq xHat ≤ 1) (j : Fin p) :
    ‖xHat j‖ ≤ 1 := by
  have hsq : ‖xHat j‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_sq_le_patchedFrobNormSq xHat j]
  exact (abs_le_of_sq_le_sq' hsq zero_le_one).2

/-- Convolutional patching operator $\hat{\phi} : \mathbb{R}^{\hat{d} \times p} \to
(\mathbb{R}^d)^p$ with filter size $q$ and patched dimension $d = q \hat{d}$, satisfying
injectivity and the Frobenius norm bound $\|\hat{\phi}(\mathbf{x})\|_F^2 \le q \|\mathbf{x}\|_F^2$.
-/
structure PatchingOperator (dHat p q d : ℕ) where
  /-- Patching map transforming a raw $\hat{d} \times p$ image into $p$ patches in
  $\mathbb{R}^d$. -/
  patch : Matrix (Fin dHat) (Fin p) ℝ → Fin p → EuclideanSpace ℝ (Fin d)
  /-- Dimension identity $d = q \hat{d}$. -/
  dim_eq : d = q * dHat
  /-- Injectivity of the patching operator. -/
  injective : Function.Injective patch
  /-- Squared Frobenius norm expansion bound
  $\|\hat{\phi}(\mathbf{x})\|_F^2 \le q \|\mathbf{x}\|_F^2$. -/
  norm_sq_le : ∀ x, patchedFrobNormSq (patch x) ≤ (q : ℝ) * sampleFrobNormSq x
theorem PatchingOperator.patchedFrobNormSq_le_one {dHat p q d : ℕ}
    (φ : PatchingOperator dHat p q d) {x : Matrix (Fin dHat) (Fin p) ℝ}
    (hx : sampleFrobNormSq x = (q : ℝ)⁻¹) : patchedFrobNormSq (φ.patch x) ≤ 1 := by
  refine (φ.norm_sq_le x).trans ?_
  rw [hx]
  by_cases hq : (q : ℝ) = 0 <;> [simp [hq]; rw [mul_inv_cancel₀ hq]]
theorem PatchingOperator.norm_patch_le_one {dHat p q d : ℕ}
    (φ : PatchingOperator dHat p q d) {x : Matrix (Fin dHat) (Fin p) ℝ}
    (hx : sampleFrobNormSq x = (q : ℝ)⁻¹) (j : Fin p) : ‖φ.patch x j‖ ≤ 1 :=
  norm_le_one_of_patchedFrobNormSq_le_one (φ.patchedFrobNormSq_le_one hx) j

/-- Canonical $1 \times 1$ patching operator ($q = 1$, $d = \hat{d}$) mapping the $j$-th pixel
column of $\mathbf{x} \in \mathbb{R}^{\hat{d} \times p}$ to its channel vector in
$\mathbb{R}^{\hat{d}}$. -/
def PatchingOperator.unitFilter (dHat p : ℕ) : PatchingOperator dHat p 1 dHat where
  patch x j := toLp 2 (fun c : Fin dHat ↦ x c j)
  dim_eq := (one_mul dHat).symm
  injective := by
    intro x₁ x₂ h; ext c j
    exact congr_arg (fun v : EuclideanSpace ℝ (Fin dHat) ↦ v c) (congr_fun h j)
  norm_sq_le x := by
    rw [Nat.cast_one, one_mul]
    unfold patchedFrobNormSq sampleFrobNormSq
    have hsum : (∑ j : Fin p, ‖toLp 2 (fun c : Fin dHat ↦ x c j)‖ ^ 2) =
        ∑ j : Fin p, ∑ c : Fin dHat, (x c j) ^ 2 := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_congr rfl fun c _ ↦ by simp
    rw [hsum, sum_comm]
@[simp] theorem PatchingOperator.unitFilter_patch (dHat p : ℕ)
    (x : Matrix (Fin dHat) (Fin p) ℝ) (j : Fin p) :
    (PatchingOperator.unitFilter dHat p).patch x j = toLp 2 (fun c : Fin dHat ↦ x c j) := rfl

/-- Raw training data assumption on $(\mathbf{X}_{\mathrm{raw}}, \mathbf{y})$:
$q > 0$, $\|\mathbf{x}_i\|_F^2 = q^{-1}$, $|y_i| \le C$, and pairwise distinct samples
$\mathbf{x}_i \ne \mathbf{x}_{i'}$ for $i \ne i'$. -/
structure RawTrainingDataAssump {n dHat p : ℕ} (q : ℕ) (C : ℝ)
    (X_raw : Fin n → Matrix (Fin dHat) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Positive filter size $q > 0$. -/
  q_pos : 0 < q
  /-- Nonnegative label bound $C \ge 0$. -/
  C_nonneg : 0 ≤ C
  /-- Sample Frobenius norm normalization $\|\mathbf{x}_i\|_F^2 = q^{-1}$. -/
  sample_frob_eq : ∀ i : Fin n, sampleFrobNormSq (X_raw i) = (q : ℝ)⁻¹
  /-- Label magnitude bound $|y_i| \le C$. -/
  label_bound : ∀ i : Fin n, |y i| ≤ C
  /-- Pairwise distinct training inputs $\mathbf{x}_i \ne \mathbf{x}_{i'}$ for $i \ne i'$. -/
  samples_injective : Function.Injective X_raw

/-- Patched training data assumption on $(\hat{\mathbf{X}}, \mathbf{y})$:
$\|\hat{\mathbf{x}}_i^{(j)}\|_2 \le 1$, $|y_i| \le C$, and pairwise distinct patched samples
$\hat{\mathbf{x}}_i \ne \hat{\mathbf{x}}_{i'}$ for $i \ne i'$. -/
structure PatchedTrainingDataAssump {n p d : ℕ} (C : ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Nonnegative label bound $C \ge 0$. -/
  C_nonneg : 0 ≤ C
  /-- Patch Euclidean norm bound $\|\hat{\mathbf{x}}_i^{(j)}\|_2 \le 1$. -/
  patch_norm_le_one : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1
  /-- Label magnitude bound $|y_i| \le C$. -/
  label_bound : ∀ i : Fin n, |y i| ≤ C
  /-- Pairwise distinct patched samples $\hat{\mathbf{x}}_i \ne \hat{\mathbf{x}}_{i'}$ for
  $i \ne i'$. -/
  samples_injective : Function.Injective X

/-- Any raw dataset satisfying the raw training data assumption satisfies the patched training data
assumption under any patching operator $\hat{\phi}$. -/
theorem RawTrainingDataAssump.toPatchedTrainingDataAssump {n dHat p q d : ℕ} {C : ℝ}
    {X_raw : Fin n → Matrix (Fin dHat) (Fin p) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hRaw : RawTrainingDataAssump q C X_raw y) (φ : PatchingOperator dHat p q d) :
    PatchedTrainingDataAssump C (fun i ↦ φ.patch (X_raw i)) y where
  C_nonneg := hRaw.C_nonneg
  patch_norm_le_one i j := φ.norm_patch_le_one (hRaw.sample_frob_eq i) j
  label_bound := hRaw.label_bound
  samples_injective := φ.injective.comp hRaw.samples_injective

/-- Fixed second-layer weight assumption $a_{r j} \in \{\pm \frac{1}{p \sqrt{m}}\}$ for all
$r \in [m]$ and $j \in [p]$. -/
def IsSecondLayerWeight {m p : ℕ} (a : Fin m → Fin p → ℝ) : Prop := ∀ (r : Fin m) (j : Fin p),
    a r j = 1 / ((p : ℝ) * Real.sqrt m) ∨ a r j = -(1 / ((p : ℝ) * Real.sqrt m))
theorem IsSecondLayerWeight.abs_eq {m p : ℕ} {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) (r : Fin m) (j : Fin p) :
    |a r j| = 1 / ((p : ℝ) * Real.sqrt m) := by
  have h0 : 0 ≤ 1 / ((p : ℝ) * Real.sqrt m) :=
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg p) (Real.sqrt_nonneg m))
  rcases ha r j with h | h <;> [rw [h, abs_of_nonneg h0]; rw [h, abs_neg, abs_of_nonneg h0]]
theorem IsSecondLayerWeight.sq_eq {m p : ℕ} {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) (r : Fin m) (j : Fin p) :
    (a r j) ^ 2 = 1 / ((p : ℝ) ^ 2 * (m : ℝ)) := by
  calc
    (a r j) ^ 2 = |a r j| ^ 2 := (sq_abs (a r j)).symm
    _ = (1 / ((p : ℝ) * Real.sqrt m)) ^ 2 := by rw [ha.abs_eq r j]
    _ = 1 / ((p : ℝ) ^ 2 * (Real.sqrt m) ^ 2) := by ring
    _ = 1 / ((p : ℝ) ^ 2 * (m : ℝ)) := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]

theorem isSecondLayerWeight_iff {m p : ℕ} (a : Fin m → Fin p → ℝ) :
    IsSecondLayerWeight a ↔ ∀ (r : Fin m) (j : Fin p),
      a r j = 1 / ((p : ℝ) * Real.sqrt m) ∨ a r j = -(1 / ((p : ℝ) * Real.sqrt m)) := Iff.rfl

/-- Canonical deterministic witness $a_{r j} = \frac{1}{p \sqrt{m}}$ satisfying
`IsSecondLayerWeight`. -/
def canonicalSecondLayerWeight (m p : ℕ) : Fin m → Fin p → ℝ :=
  fun _ _ ↦ 1 / ((p : ℝ) * Real.sqrt m)
@[simp] theorem canonicalSecondLayerWeight_apply (m p : ℕ) (r : Fin m) (j : Fin p) :
    canonicalSecondLayerWeight m p r j = 1 / ((p : ℝ) * Real.sqrt m) := rfl
theorem isSecondLayerWeight_canonicalSecondLayerWeight (m p : ℕ) :
    IsSecondLayerWeight (canonicalSecondLayerWeight m p) := fun _ _ ↦ Or.inl rfl

/-- Isotropic Gaussian initialization measure $\mathcal{N}(0, \kappa^2 I_d)$ for a single filter
$\mathbf{w}_{0,r} \in \mathbb{R}^d$, defined as the pushforward of the standard Gaussian on
`EuclideanSpace ℝ (Fin d)` under scaling by $\kappa$. -/
def filterInitMeasure (d : ℕ) (κ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun w ↦ κ • w)
theorem filterInitMeasure_def (d : ℕ) (κ : ℝ) :
    filterInitMeasure d κ = (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun w ↦ κ • w) := rfl

instance isProbabilityMeasure_filterInitMeasure (d : ℕ) (κ : ℝ) :
    IsProbabilityMeasure (filterInitMeasure d κ) := by rw [filterInitMeasure]; infer_instance

/-- Product Gaussian initialization measure $\bigotimes_{r=1}^m \mathcal{N}(0, \kappa^2 I_d)$ for
all $m$ first-layer filters $\mathbf{W}_0 = (\mathbf{w}_{0,1}, \dots, \mathbf{w}_{0,m})$. -/
def weightInitMeasure (m d : ℕ) (κ : ℝ) : Measure (Fin m → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun _ : Fin m ↦ filterInitMeasure d κ)
theorem weightInitMeasure_def (m d : ℕ) (κ : ℝ) :
    weightInitMeasure m d κ = Measure.pi (fun _ : Fin m ↦ filterInitMeasure d κ) := rfl

instance isProbabilityMeasure_weightInitMeasure (m d : ℕ) (κ : ℝ) :
    IsProbabilityMeasure (weightInitMeasure m d κ) := Measure.pi.instIsProbabilityMeasure _

/-! ### Part 3: Multi-Client `AsyncDrop` Surrogate Predictions, Mixing Coefficients & Gradients -/

/-- Unscaled one-hidden-layer CNN output
$f_{\mathrm{raw}}(\hat{\mathbf{x}}, \mathbf{W}) = \sum_{r=1}^m \sum_{j=1}^p a_{r j}
\sigma(\langle \hat{\mathbf{x}}^{(j)}, \mathbf{w}_r \rangle)$. -/
def cnnOutput {m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin p → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ r : Fin m, ∑ j : Fin p, a r j * relu ⟪x j, W r⟫
theorem cnnOutput_def {m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    cnnOutput a W x = ∑ r : Fin m, ∑ j : Fin p, a r j * relu ⟪x j, W r⟫ := rfl

/-- Dropout-scaled full CNN output
$f(\hat{\mathbf{x}}, \mathbf{W}) = \xi \sum_{r=1}^m \sum_{j=1}^p a_{r j}
\sigma(\langle \hat{\mathbf{x}}^{(j)}, \mathbf{w}_r \rangle)$. -/
def scaledCnnOutput {m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin p → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ξ * cnnOutput a W x
theorem scaledCnnOutput_def {m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    scaledCnnOutput ξ a W x = ξ * cnnOutput a W x := rfl
theorem scaledCnnOutput_eq_sum {m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    scaledCnnOutput ξ a W x =
      ∑ r : Fin m, ∑ j : Fin p, ξ * a r j * relu ⟪x j, W r⟫ := by
  unfold scaledCnnOutput cnnOutput
  rw [mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

/-- Full-network prediction vector $\mathbf{u} \in \mathbb{R}^n$ with coordinates
$u^{(i)} = f(\hat{\mathbf{x}}_i, \mathbf{W})$. -/
def predVec {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 (fun i : Fin n ↦ scaledCnnOutput ξ a W (X i))
@[simp] theorem predVec_apply {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    predVec ξ a X W i = scaledCnnOutput ξ a W (X i) := rfl

/-- Mean squared error loss $\mathcal{L}(\mathbf{W}) = \|\mathbf{u} - \mathbf{y}\|_2^2 =
\sum_{i=1}^n (f(\hat{\mathbf{x}}_i, \mathbf{W}) - y_i)^2$. -/
def mseLoss {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ := ‖predVec ξ a X W - y‖ ^ 2
theorem mseLoss_def {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    mseLoss ξ a X y W = ‖predVec ξ a X W - y‖ ^ 2 := rfl
theorem mseLoss_eq_sum_sq {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    mseLoss ξ a X y W = ∑ i : Fin n, (predVec ξ a X W i - y i) ^ 2 := by
  unfold mseLoss; rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun i _ ↦ by simp

/-- Masked subnetwork prediction
$f_{\mathbf{m}}(\hat{\mathbf{x}}, \mathbf{W}) = \sum_{r=1}^m \sum_{j=1}^p m_r a_{r j}
\sigma(\langle \hat{\mathbf{x}}^{(j)}, \mathbf{w}_r \rangle)$ on a single client with filter mask
$\mathbf{m} \in \mathbb{R}^m$. -/
def subnetOutput {m p d : ℕ} (mMask : Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin p → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ r : Fin m, ∑ j : Fin p, mMask r * a r j * relu ⟪x j, W r⟫
theorem subnetOutput_def {m p d : ℕ} (mMask : Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    subnetOutput mMask a W x =
      ∑ r : Fin m, ∑ j : Fin p, mMask r * a r j * relu ⟪x j, W r⟫ := rfl

/-- Surrogate gradient $\nabla_{\mathbf{w}_r} \mathcal{L}_{\mathbf{m}}(\mathbf{W}) =
m_r \sum_{i=1}^n \sum_{j=1}^p (f_{\mathbf{m}}(\hat{\mathbf{x}}_i, \mathbf{W}) - y_i) a_{r j}
\hat{\mathbf{x}}_i^{(j)} \mathbb{I}\{\hat{\mathbf{x}}_i^{(j)}; \mathbf{w}_r\}$ of the subnetwork MSE
loss with respect to filter $\mathbf{w}_r$. -/
def subnetGrad {n m p d : ℕ} (mMask : Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) : EuclideanSpace ℝ (Fin d) :=
  mMask r • ∑ i : Fin n, ∑ j : Fin p,
    ((subnetOutput mMask a W (X i) - y i) * a r j * actInd (X i j) (W r)) • X i j
theorem subnetGrad_def {n m p d : ℕ} (mMask : Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    subnetGrad mMask a X y W r =
      mMask r • ∑ i : Fin n, ∑ j : Fin p,
        ((subnetOutput mMask a W (X i) - y i) * a r j * actInd (X i j) (W r)) • X i j := rfl

/-- Full-network gradient $\nabla_{\mathbf{w}_r} \mathcal{L}(\mathbf{W}) =
\xi \sum_{i=1}^n \sum_{j=1}^p (u^{(i)} - y_i) a_{r j}
\hat{\mathbf{x}}_i^{(j)} \mathbb{I}\{\hat{\mathbf{x}}_i^{(j)}; \mathbf{w}_r\}$ of the scaled
full-network MSE loss with respect to filter $\mathbf{w}_r$. -/
def fullGrad {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) : EuclideanSpace ℝ (Fin d) :=
  ξ • ∑ i : Fin n, ∑ j : Fin p,
    ((predVec ξ a X W i - y i) * a r j * actInd (X i j) (W r)) • X i j
theorem fullGrad_def {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    fullGrad ξ a X y W r =
      ξ • ∑ i : Fin n, ∑ j : Fin p,
        ((predVec ξ a X W i - y i) * a r j * actInd (X i j) (W r)) • X i j := rfl

/-- Predicate stating that a multi-client dropout mask matrix $M \in \{0, 1\}^{S \times m}$ has
binary entries $m_r^{(s)} \in \{0, 1\}$. -/
def IsBinaryMask {S m : ℕ} (M : Fin S → Fin m → ℝ) : Prop :=
  ∀ (s : Fin S) (r : Fin m), M s r = 0 ∨ M s r = 1
theorem IsBinaryMask.nonneg {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (s : Fin S) (r : Fin m) : 0 ≤ M s r := by
  rcases hM s r with h | h <;> linarith
theorem IsBinaryMask.le_one {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (s : Fin S) (r : Fin m) : M s r ≤ 1 := by
  rcases hM s r with h | h <;> linarith
@[scoped simp] theorem IsBinaryMask.mul_self {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (s : Fin S) (r : Fin m) : M s r * M s r = M s r := by
  rcases hM s r with h | h <;> simp [h]
@[scoped simp] theorem IsBinaryMask.sq_eq_self {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (s : Fin S) (r : Fin m) : (M s r) ^ 2 = M s r := by
  rcases hM s r with h | h <;> simp [h]
theorem isBinaryMask_iff {S m : ℕ} (M : Fin S → Fin m → ℝ) :
    IsBinaryMask M ↔ ∀ (s : Fin S) (r : Fin m), M s r = 0 ∨ M s r = 1 := Iff.rfl

/-- Number of active subnetworks $\sum_{s=1}^S m_r^{(s)}$ training filter $r$ across $S$ clients. -/
def filterCount {S m : ℕ} (M : Fin S → Fin m → ℝ) (r : Fin m) : ℝ := ∑ s : Fin S, M s r
theorem filterCount_def {S m : ℕ} (M : Fin S → Fin m → ℝ) (r : Fin m) :
    filterCount M r = ∑ s : Fin S, M s r := rfl
theorem filterCount_nonneg_of_isBinaryMask {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (r : Fin m) : 0 ≤ filterCount M r := sum_nonneg fun s _ ↦ hM.nonneg s r
theorem filterCount_eq_zero_or_ge_one_of_isBinaryMask {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (r : Fin m) : filterCount M r = 0 ∨ 1 ≤ filterCount M r := by
  by_cases hzero : ∀ s : Fin S, M s r = 0
  · exact Or.inl (sum_eq_zero fun s _ ↦ hzero s)
  · right
    push Not at hzero
    rcases hzero with ⟨s₀, hs₀⟩
    have hs₀1 : M s₀ r = 1 := (hM s₀ r).resolve_left hs₀
    calc
      (1 : ℝ) = M s₀ r := hs₀1.symm
      _ ≤ ∑ s : Fin S, M s r :=
        single_le_sum (f := fun s : Fin S ↦ M s r) (fun s _ ↦ hM.nonneg s r) (mem_univ s₀)

/-- Normalizer $N_{r,t} = \max\left\{\sum_{s=1}^S m_{r,t}^{(s)}, 1\right\}$ for filter $r$. -/
def filterNormalizer {S m : ℕ} (M : Fin S → Fin m → ℝ) (r : Fin m) : ℝ := max (filterCount M r) 1
theorem filterNormalizer_def {S m : ℕ} (M : Fin S → Fin m → ℝ) (r : Fin m) :
    filterNormalizer M r = max (filterCount M r) 1 := rfl
theorem one_le_filterNormalizer {S m : ℕ} (M : Fin S → Fin m → ℝ) (r : Fin m) :
    1 ≤ filterNormalizer M r := le_max_right (filterCount M r) 1
theorem filterNormalizer_pos {S m : ℕ} (M : Fin S → Fin m → ℝ) (r : Fin m) :
    0 < filterNormalizer M r := lt_of_lt_of_le zero_lt_one (one_le_filterNormalizer M r)
theorem filterNormalizer_ne_zero {S m : ℕ} (M : Fin S → Fin m → ℝ) (r : Fin m) :
    filterNormalizer M r ≠ 0 := ne_of_gt (filterNormalizer_pos M r)

/-- Active filter indicator $N_{r,t}^\perp = \min\left\{\sum_{s=1}^S m_{r,t}^{(s)}, 1\right\}$,
which equals $1$ when filter $r$ is active in at least one subnetwork and $0$ otherwise. -/
def filterActiveInd {S m : ℕ} (M : Fin S → Fin m → ℝ) (r : Fin m) : ℝ := min (filterCount M r) 1
theorem filterActiveInd_def {S m : ℕ} (M : Fin S → Fin m → ℝ) (r : Fin m) :
    filterActiveInd M r = min (filterCount M r) 1 := rfl
theorem filterActiveInd_le_one {S m : ℕ} (M : Fin S → Fin m → ℝ) (r : Fin m) :
    filterActiveInd M r ≤ 1 := min_le_right (filterCount M r) 1
theorem filterActiveInd_nonneg_of_isBinaryMask {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (r : Fin m) : 0 ≤ filterActiveInd M r :=
  le_min (filterCount_nonneg_of_isBinaryMask hM r) zero_le_one
theorem filterActiveInd_eq_zero_or_one {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (r : Fin m) : filterActiveInd M r = 0 ∨ filterActiveInd M r = 1 := by
  unfold filterActiveInd
  rcases filterCount_eq_zero_or_ge_one_of_isBinaryMask hM r with h0 | h1
  · left; rw [h0, min_eq_left zero_le_one]
  · right; exact min_eq_right h1
theorem filterActiveInd_div_filterNormalizer_mul_filterCount {S m : ℕ}
    {M : Fin S → Fin m → ℝ} (hM : IsBinaryMask M) (r : Fin m) :
    (filterActiveInd M r / filterNormalizer M r) * filterCount M r = filterActiveInd M r := by
  unfold filterActiveInd filterNormalizer
  rcases filterCount_eq_zero_or_ge_one_of_isBinaryMask hM r with h0 | h1
  · rw [h0]; norm_num
  · rw [min_eq_right h1, max_eq_left h1]
    exact div_mul_cancel₀ 1 (by linarith)

/-- Probability $\theta = 1 - (1 - \xi)^S$ that a given filter is active in at least one of $S$
independent subnetworks with keep rate $\xi$. -/
def activeProb (ξ : ℝ) (S : ℕ) : ℝ := 1 - (1 - ξ) ^ S
theorem activeProb_def (ξ : ℝ) (S : ℕ) : activeProb ξ S = 1 - (1 - ξ) ^ S := rfl
@[simp] theorem activeProb_one_client (ξ : ℝ) : activeProb ξ 1 = ξ := by unfold activeProb; ring
@[simp] theorem activeProb_full_keep (S : ℕ) (hS : 0 < S) : activeProb 1 S = 1 := by
  unfold activeProb; rw [sub_self, zero_pow (Nat.ne_of_gt hS), sub_zero]
theorem activeProb_nonneg {ξ : ℝ} (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (S : ℕ) : 0 ≤ activeProb ξ S := by
  unfold activeProb
  have hpow : (1 - ξ) ^ S ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hξ₁) (by linarith)
  linarith
theorem activeProb_le_one {ξ : ℝ} (hξ₁ : ξ ≤ 1) (S : ℕ) : activeProb ξ S ≤ 1 := by
  unfold activeProb
  have hpow : 0 ≤ (1 - ξ) ^ S := pow_nonneg (sub_nonneg.mpr hξ₁) S
  linarith

/-- Filter mixing coefficient
$\nu_{r, r', t} = \frac{N_{r,t}^\perp}{N_{r,t}} \sum_{s=1}^S m_{r,t}^{(s)} m_{r',t}^{(s)}$
measuring the co-activation of filters $r$ and $r'$ across $S$ clients. -/
def mixingCoeff {S m : ℕ} (M : Fin S → Fin m → ℝ) (r r' : Fin m) : ℝ :=
  (filterActiveInd M r / filterNormalizer M r) * ∑ s : Fin S, M s r * M s r'
theorem mixingCoeff_def {S m : ℕ} (M : Fin S → Fin m → ℝ) (r r' : Fin m) :
    mixingCoeff M r r' =
      (filterActiveInd M r / filterNormalizer M r) * ∑ s : Fin S, M s r * M s r' := rfl
theorem mixingCoeff_self_of_isBinaryMask {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (r : Fin m) : mixingCoeff M r r = filterActiveInd M r := by
  unfold mixingCoeff
  have hsum : (∑ s : Fin S, M s r * M s r) = filterCount M r :=
    sum_congr rfl fun s _ ↦ hM.mul_self s r
  rw [hsum]
  exact filterActiveInd_div_filterNormalizer_mul_filterCount hM r
theorem mixingCoeff_self_of_filterActiveInd_eq_one {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) {r : Fin m} (hr : filterActiveInd M r = 1) :
    mixingCoeff M r r = 1 := by rw [mixingCoeff_self_of_isBinaryMask hM r, hr]
theorem mixingCoeff_eq_zero_of_filterActiveInd_eq_zero {S m : ℕ} (M : Fin S → Fin m → ℝ)
    {r : Fin m} (r' : Fin m) (hr : filterActiveInd M r = 0) :
    mixingCoeff M r r' = 0 := by rw [mixingCoeff, hr, zero_div, zero_mul]

/-- Aggregated surrogate prediction
$\tilde{u}_{r,t}^{(i)} = \frac{N_{r,t}^\perp}{N_{r,t}} \sum_{s=1}^S m_{r,t}^{(s)}
f_{\mathbf{m}_t^{(s)}}(\hat{\mathbf{x}}_i, \mathbf{W}_t)$ for filter $r$ and sample $i$. -/
def tildePred {n S m p d : ℕ} (M : Fin S → Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) (i : Fin n) : ℝ :=
  (filterActiveInd M r / filterNormalizer M r) *
    ∑ s : Fin S, M s r * subnetOutput (M s) a W (X i)
theorem tildePred_def {n S m p d : ℕ} (M : Fin S → Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) (i : Fin n) :
    tildePred M a X W r i =
      (filterActiveInd M r / filterNormalizer M r) *
        ∑ s : Fin S, M s r * subnetOutput (M s) a W (X i) := rfl

/-- Surrogate prediction vector $\tilde{\mathbf{u}}_{r,t} \in \mathbb{R}^n$ for filter $r$. -/
def tildePredVec {n S m p d : ℕ} (M : Fin S → Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 (tildePred M a X W r)
@[simp] theorem tildePredVec_apply {n S m p d : ℕ} (M : Fin S → Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) (i : Fin n) :
    tildePredVec M a X W r i = tildePred M a X W r i := rfl

/-- Expansion of the surrogate prediction $\tilde{u}_{r,t}^{(i)}$ in terms of the filter mixing
coefficients $\nu_{r, r', t}$:
$\tilde{u}_{r,t}^{(i)} = \sum_{r'=1}^m \sum_{j=1}^p \nu_{r, r', t} a_{r' j}
\sigma(\langle \hat{\mathbf{x}}_i^{(j)}, \mathbf{w}_{r'} \rangle)$. -/
theorem tildePred_eq_sum_mixingCoeff {n S m p d : ℕ} (M : Fin S → Fin m → ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) (i : Fin n) :
    tildePred M a X W r i =
      ∑ r' : Fin m, ∑ j : Fin p, mixingCoeff M r r' * a r' j * relu ⟪X i j, W r'⟫ := by
  unfold tildePred subnetOutput mixingCoeff
  set c := filterActiveInd M r / filterNormalizer M r
  have h1 : c * (∑ s : Fin S, M s r *
      ∑ r' : Fin m, ∑ j : Fin p, M s r' * a r' j * relu ⟪X i j, W r'⟫) =
      ∑ s : Fin S, ∑ r' : Fin m, ∑ j : Fin p,
        c * (M s r * M s r') * a r' j * relu ⟪X i j, W r'⟫ := by
    rw [mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun r' _ ↦ ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [h1, sum_comm]
  refine sum_congr rfl fun r' _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp_rw [← sum_mul, ← mul_sum]

/-- Multi-client aggregated surrogate gradient
$\mathbf{g}_{r,t} = \frac{N_{r,t}^\perp}{N_{r,t}} \sum_{s=1}^S
\nabla_{\mathbf{w}_r} \mathcal{L}_{\mathbf{m}_t^{(s)}}(\mathbf{W}_t)$. -/
def aggSurrogateGrad {n S m p d : ℕ} (M : Fin S → Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) : EuclideanSpace ℝ (Fin d) :=
  (filterActiveInd M r / filterNormalizer M r) • ∑ s : Fin S, subnetGrad (M s) a X y W r
theorem aggSurrogateGrad_def {n S m p d : ℕ} (M : Fin S → Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    aggSurrogateGrad M a X y W r =
      (filterActiveInd M r / filterNormalizer M r) • ∑ s : Fin S, subnetGrad (M s) a X y W r := rfl

/-- When filter $r$ is inactive across all $S$ clients ($N_{r,t}^\perp = 0$), its aggregated
surrogate gradient $\mathbf{g}_{r,t}$ vanishes. -/
theorem aggSurrogateGrad_eq_zero_of_filterActiveInd_eq_zero {n S m p d : ℕ}
    (M : Fin S → Fin m → ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) {r : Fin m} (hr : filterActiveInd M r = 0) :
    aggSurrogateGrad M a X y W r = 0 := by rw [aggSurrogateGrad, hr, zero_div, zero_smul]

/-- Fundamental identity expressing the aggregated surrogate gradient $\mathbf{g}_{r,t}$ in terms
of the surrogate prediction $\tilde{u}_{r,t}^{(i)}$ and active indicator $N_{r,t}^\perp$:
$\mathbf{g}_{r,t} = \sum_{i=1}^n \sum_{j=1}^p a_{r j}
(\tilde{u}_{r,t}^{(i)} - N_{r,t}^\perp y_i) \hat{\mathbf{x}}_i^{(j)}
\mathbb{I}\{\hat{\mathbf{x}}_i^{(j)}; \mathbf{w}_r\}$. -/
theorem aggSurrogateGrad_eq_sum_tildePred {n S m p d : ℕ}
    {M : Fin S → Fin m → ℝ} (hM : IsBinaryMask M) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    aggSurrogateGrad M a X y W r =
      ∑ i : Fin n, ∑ j : Fin p,
        (a r j * (tildePred M a X W r i - filterActiveInd M r * y i) *
          actInd (X i j) (W r)) • X i j := by
  unfold aggSurrogateGrad subnetGrad
  set c := filterActiveInd M r / filterNormalizer M r
  have h1 : c • (∑ s : Fin S, M s r • ∑ i : Fin n, ∑ j : Fin p,
      ((subnetOutput (M s) a W (X i) - y i) * a r j * actInd (X i j) (W r)) • X i j) =
      ∑ s : Fin S, ∑ i : Fin n, ∑ j : Fin p,
        (c * M s r * (subnetOutput (M s) a W (X i) - y i) *
          a r j * actInd (X i j) (W r)) • X i j := by
    rw [smul_sum]; refine sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul, smul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]; ring_nf
  rw [h1, sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_smul]; congr 1
  have hnorm : c * filterCount M r = filterActiveInd M r :=
    filterActiveInd_div_filterNormalizer_mul_filterCount hM r
  have hscal : (∑ s : Fin S,
      c * M s r * (subnetOutput (M s) a W (X i) - y i) * a r j * actInd (X i j) (W r)) =
      a r j * (c * (∑ s : Fin S, M s r * subnetOutput (M s) a W (X i)) -
        (c * ∑ s : Fin S, M s r) * y i) * actInd (X i j) (W r) := by
    calc
      (∑ s : Fin S,
        c * M s r * (subnetOutput (M s) a W (X i) - y i) * a r j * actInd (X i j) (W r))
        = (∑ s : Fin S, (M s r * subnetOutput (M s) a W (X i)) *
            (a r j * c * actInd (X i j) (W r))) -
          (∑ s : Fin S, M s r * (a r j * c * y i * actInd (X i j) (W r))) := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ ↦ by ring
      _ = (∑ s : Fin S, M s r * subnetOutput (M s) a W (X i)) *
            (a r j * c * actInd (X i j) (W r)) -
          (∑ s : Fin S, M s r) * (a r j * c * y i * actInd (X i j) (W r)) := by
            rw [← sum_mul, ← sum_mul]
      _ = a r j * (c * (∑ s : Fin S, M s r * subnetOutput (M s) a W (X i)) -
            (c * ∑ s : Fin S, M s r) * y i) * actInd (X i j) (W r) := by ring
  rw [hscal]; unfold tildePred filterCount at *; rw [hnorm]

/-- Decomposition of the aggregated surrogate gradient $\mathbf{g}_{r,t}$ when filter $r$ is active
($N_{r,t}^\perp = 1$) into the scaled full-network gradient $\xi^{-1} \nabla_{\mathbf{w}_r}
\mathcal{L}(\mathbf{W}_t)$ and the surrogate prediction discrepancy term:
$\mathbf{g}_{r,t} = \xi^{-1} \nabla_{\mathbf{w}_r} \mathcal{L}(\mathbf{W}_t) +
\sum_{i=1}^n \sum_{j=1}^p a_{r j} (\tilde{u}_{r,t}^{(i)} - u_t^{(i)}) \hat{\mathbf{x}}_i^{(j)}
\mathbb{I}\{\hat{\mathbf{x}}_i^{(j)}; \mathbf{w}_r\}$. -/
theorem aggSurrogateGrad_eq_fullGrad_add_of_filterActiveInd_eq_one {n S m p d : ℕ}
    {M : Fin S → Fin m → ℝ} (hM : IsBinaryMask M) {ξ : ℝ} (hξ : ξ ≠ 0)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W : Fin m → EuclideanSpace ℝ (Fin d))
    {r : Fin m} (hr : filterActiveInd M r = 1) :
    aggSurrogateGrad M a X y W r =
      ξ⁻¹ • fullGrad ξ a X y W r +
        ∑ i : Fin n, ∑ j : Fin p,
          (a r j * (tildePred M a X W r i - predVec ξ a X W i) *
            actInd (X i j) (W r)) • X i j := by
  rw [aggSurrogateGrad_eq_sum_tildePred hM, hr]; unfold fullGrad
  rw [smul_smul, inv_mul_cancel₀ hξ, one_smul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul]; congr 1; ring

/-- Single asynchronous delayed gradient step for filter $r$:
$\mathbf{w}_{r, t+1} = \mathbf{w}_{r, t} - \eta \mathbf{g}_{r, t - \delta_t}$. -/
def asyncDropStep {n S m p d : ℕ} (η : ℝ) (M_del : Fin S → Fin m → ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n))
    (W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    EuclideanSpace ℝ (Fin d) := W_curr r - η • aggSurrogateGrad M_del a X y W_del r
theorem asyncDropStep_def {n S m p d : ℕ} (η : ℝ) (M_del : Fin S → Fin m → ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n))
    (W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    asyncDropStep η M_del a X y W_curr W_del r =
      W_curr r - η • aggSurrogateGrad M_del a X y W_del r := rfl
theorem asyncDropStep_eq_curr_of_filterActiveInd_eq_zero {n S m p d : ℕ}
    (η : ℝ) (M_del : Fin S → Fin m → ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n))
    (W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) {r : Fin m}
    (hr : filterActiveInd M_del r = 0) :
    asyncDropStep η M_del a X y W_curr W_del r = W_curr r := by
  rw [asyncDropStep, aggSurrogateGrad_eq_zero_of_filterActiveInd_eq_zero M_del a X y W_del hr,
    smul_zero, sub_zero]

/-- Predicate on an asynchronous gradient delay schedule $\delta : \mathbb{N} \to \mathbb{N}$
requiring bounded delay $\delta_t \le E$ and causal lookback $\delta_t \le t$ at every step $t$. -/
def IsBoundedDelaySchedule (E : ℕ) (δ : ℕ → ℕ) : Prop := ∀ t : ℕ, δ t ≤ E ∧ δ t ≤ t
theorem isBoundedDelaySchedule_iff (E : ℕ) (δ : ℕ → ℕ) :
    IsBoundedDelaySchedule E δ ↔ ∀ t : ℕ, δ t ≤ E ∧ δ t ≤ t := Iff.rfl
theorem IsBoundedDelaySchedule.le_E {E : ℕ} {δ : ℕ → ℕ}
    (hδ : IsBoundedDelaySchedule E δ) (t : ℕ) : δ t ≤ E := (hδ t).1
theorem IsBoundedDelaySchedule.le_t {E : ℕ} {δ : ℕ → ℕ}
    (hδ : IsBoundedDelaySchedule E δ) (t : ℕ) : δ t ≤ t := (hδ t).2
theorem isBoundedDelaySchedule_zero (E : ℕ) :
    IsBoundedDelaySchedule E (fun _ ↦ 0) := fun _ ↦ ⟨Nat.zero_le E, Nat.zero_le _⟩

/-- Delayed `AsyncDrop` parameter trajectory $\mathbf{W}_t$ defined by strong recursion over steps
$t \in \mathbb{N}$ with initial weights $\mathbf{W}_0$, mask sequence $\mathbf{M}_t$, and delay
schedule $\delta_t$. -/
def asyncDropTrajectory {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (δ : ℕ → ℕ) :
    ℕ → Fin m → EuclideanSpace ℝ (Fin d)
  | 0 => W₀
  | t + 1 =>
      let W_curr := asyncDropTrajectory η a X y W₀ M δ t
      let t_del := t - min (δ t) t
      let W_del := asyncDropTrajectory η a X y W₀ M δ t_del
      asyncDropStep η (M t_del) a X y W_curr W_del
@[simp] theorem asyncDropTrajectory_zero {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (δ : ℕ → ℕ) :
    asyncDropTrajectory η a X y W₀ M δ 0 = W₀ := by rw [asyncDropTrajectory]
theorem asyncDropTrajectory_succ {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (δ : ℕ → ℕ) (t : ℕ) (hδ : δ t ≤ t) :
    asyncDropTrajectory η a X y W₀ M δ (t + 1) =
      asyncDropStep η (M (t - δ t)) a X y
        (asyncDropTrajectory η a X y W₀ M δ t)
        (asyncDropTrajectory η a X y W₀ M δ (t - δ t)) := by
  conv_lhs => rw [asyncDropTrajectory]
  simp [Nat.min_eq_left hδ]

theorem asyncDropTrajectory_succ_min {n S m p d : ℕ} (η : ℝ)
    (a : Fin m → Fin p → ℝ) (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (W₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (M : ℕ → Fin S → Fin m → ℝ) (δ : ℕ → ℕ) (t : ℕ) :
    asyncDropTrajectory η a X y W₀ M δ (t + 1) =
      asyncDropStep η (M (t - min (δ t) t)) a X y
        (asyncDropTrajectory η a X y W₀ M δ t)
        (asyncDropTrajectory η a X y W₀ M δ (t - min (δ t) t)) := by
  conv_lhs => rw [asyncDropTrajectory]

end

end Papers.arxiv_2210_16105
