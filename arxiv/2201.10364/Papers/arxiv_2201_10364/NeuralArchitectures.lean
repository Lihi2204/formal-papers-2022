module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "Neural network-based, structure-preserving entropy closures for the
   Boltzmann moment system", arXiv:2201.10364, https://arxiv.org/abs/2201.10364. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.InputConvexNetwork.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Input Convex and Monotone Neural Network Entropy Closures

Formalizes the neural network entropy closure architectures and training losses of Schotthöfer,
Xiao, Frank, and Hauck (arXiv:2201.10364): smoothness and strict convexity of `Real.softplus`,
first-order convexity-monotonicity characterizations of gradients, input convex neural network
(ICNN) entropy closures built on `Optimization.Ficnn` with mean-centering, decorrelation,
nonnegative weight projection, and affine output rescaling, the empirical pairwise monotonicity
loss on `Real.relu`, and the Sobolev, ICNN, and monotone-network composite training losses. All
results are proved under standard Lean axioms.

## Main declarations

* **Softplus**: `contDiff_softplus`, `contDiff_two_softplus`, `strictConvexOn_softplus`.
* **Gradient monotonicity**: `convexOn_iff_isMonotoneOperatorOn_gradient`,
  `strictConvexOn_iff_isStrictlyMonotoneOperatorOn_gradient`,
  `convexOn_iff_isMonotoneOperatorOn_gradient_of_differentiableAt`,
  `strictConvexOn_iff_isStrictlyMonotoneOperatorOn_gradient_of_differentiableAt`.
* **ICNN entropy closure**: `preprocessInput`, `preprocessInput_affine`,
  `contDiff_preprocessInput`, `scaleEntropy`, `unscaleEntropy`, `unscaleEntropy_scaleEntropy`,
  `scaleEntropy_unscaleEntropy`, `scaleEntropy_mem_Icc`, `projectNonnegWeights`,
  `isNonnegWeights_projectNonnegWeights`, `projectNonnegWeights_eq_self`,
  `projectNonnegWeights_idem`, `contDiff_ficnn_evalHidden`, `contDiff_ficnn_eval`,
  `contDiff_ficnn_evalScalar`, `icnnScaledClosure`, `icnnEntropyClosure`,
  `contDiff_icnnScaledClosure`, `differentiable_icnnScaledClosure`, `contDiff_icnnEntropyClosure`,
  `contDiff_two_icnnEntropyClosure`, `differentiable_icnnEntropyClosure`,
  `convexOn_icnnScaledClosure`, `convexOn_icnnEntropyClosure`, `hasGradientAt_icnnEntropyClosure`,
  `gradient_icnnEntropyClosure`, `isMonotoneOperatorOn_gradient_icnnScaledClosure`,
  `isMonotoneOperatorOn_gradient_icnnEntropyClosure`.
* **Monotonicity loss**: `monotonicityLoss`, `monotonicityLoss_empty`, `monotonicityLoss_nonneg`,
  `monotonicityLoss_eq_zero_iff`, `monotonicityLoss_eq_zero_of_isMonotoneOperatorOn`,
  `monotonicityLoss_eq_zero_of_convexOn_gradient`,
  `monotonicityLoss_eq_zero_gradient_icnnScaledClosure`,
  `monotonicityLoss_eq_zero_gradient_icnnEntropyClosure`.
* **Sobolev and composite losses**: `sobolevLoss`, `sobolevLoss_empty`, `sobolevLoss_nonneg`,
  `sobolevLoss_eq_zero_iff`, `eq_and_gradient_eq_of_sobolevLoss_eq_zero`, `icnnTrainingLoss`,
  `icnnTrainingLoss_empty`, `icnnTrainingLoss_nonneg`, `icnnTrainingLoss_eq_zero_iff`,
  `icnnTrainingLoss_one_eq_sobolevLoss_add`, `sobolevLoss_le_icnnTrainingLoss_one`,
  `monotoneTrainingLoss`, `monotoneTrainingLoss_eq_sum`, `monotoneTrainingLoss_empty`,
  `monotoneTrainingLoss_nonneg`, `monotoneTrainingLoss_eq_zero_iff`.

## Source correspondence

Read against `main.tex` (arXiv:2201.10364):
* Section 3.2 (lines 388–390): gradient monotonicity characterization of convex functions.
* Section 3.2.1 (Eqs. (45)–(54), –, lines 408–451):
  softplus activation, preprocessing, output rescaling, nonnegative weight projection, smooth
  convex ICNN closure with rescaled monotone gradient, and `icnnTrainingLoss`.
* Section 3.2.2 (Definition 1, lines 460–473; Eq. (64), , line 502):
  `monotonicityLoss` and `monotoneTrainingLoss`.
* Section 4.3 (Eqs. (68)–(69), lines 605–611): `sobolevLoss` and zero-loss interpolation.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2201_10364

/-! ### 1. Smoothness and Strict Convexity of Softplus -/

section Softplus

/-- The scalar softplus activation `Real.softplus` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_softplus : ContDiff ℝ (⊤ : ℕ∞) Real.softplus := by
  have h : Real.softplus = fun y ↦ Real.log (1 + Real.exp y) := funext Real.softplus_def
  rw [h]
  exact (contDiff_const.add Real.contDiff_exp).log fun y ↦ by positivity

/-- The scalar softplus activation `Real.softplus` is at least twice continuously differentiable. -/
theorem contDiff_two_softplus : ContDiff ℝ 2 Real.softplus :=
  contDiff_softplus.of_le (by simp)

/-- The scalar softplus activation `Real.softplus` is strictly convex on `ℝ`. -/
theorem strictConvexOn_softplus : StrictConvexOn ℝ Set.univ Real.softplus := by
  rw [strictConvexOn_iff_strictMono_deriv Real.hasDerivAt_softplus]
  intro a b hab
  have ha : 0 < 1 + Real.exp a := by positivity
  have hb : 0 < 1 + Real.exp b := by positivity
  rw [div_lt_div_iff₀ ha hb]
  nlinarith [Real.exp_lt_exp.mpr hab]

end Softplus

/-! ### 2. Convexity Characterization via Gradient Monotonicity -/

section GradientMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A function `g` with gradient `G` on a convex subset `U` of a real Hilbert space is convex on
`U` if and only if `G` is a monotone operator on `U`. -/
theorem convexOn_iff_isMonotoneOperatorOn_gradient {U : Set H} (hU : Convex ℝ U)
    {g : H → ℝ} {G : H → H} (hG : ∀ x ∈ U, HasGradientAt g (G x) x) :
    ConvexOn ℝ U g ↔ GameTheory.IsMonotoneOperatorOn U G := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt hU hG, GameTheory.isMonotoneOperatorOn_iff]
  exact ⟨fun h x hx y hy ↦ h y hy x hx, fun h x hx y hy ↦ h y hy x hx⟩

/-- A function `g` with gradient `G` on a convex subset `U` of a real Hilbert space is strictly
convex on `U` if and only if `G` is a strictly monotone operator on `U`. -/
theorem strictConvexOn_iff_isStrictlyMonotoneOperatorOn_gradient {U : Set H} (hU : Convex ℝ U)
    {g : H → ℝ} {G : H → H} (hG : ∀ x ∈ U, HasGradientAt g (G x) x) :
    StrictConvexOn ℝ U g ↔ GameTheory.IsStrictlyMonotoneOperatorOn U G := by
  rw [strictConvexOn_iff_inner_sub_pos_of_hasGradientAt hU hG,
    GameTheory.isStrictlyMonotoneOperatorOn_iff]
  exact ⟨fun h x hx y hy hxy ↦ h y hy x hx hxy.symm,
    fun h x hx y hy hxy ↦ h y hy x hx hxy.symm⟩

/-- Convexity of a differentiable function `g` on a convex set `U` is equivalent to operator
monotonicity of `gradient g` on `U`. -/
theorem convexOn_iff_isMonotoneOperatorOn_gradient_of_differentiableAt {U : Set H}
    (hU : Convex ℝ U) {g : H → ℝ} (hg : ∀ x ∈ U, DifferentiableAt ℝ g x) :
    ConvexOn ℝ U g ↔ GameTheory.IsMonotoneOperatorOn U (gradient g) :=
  convexOn_iff_isMonotoneOperatorOn_gradient hU fun x hx ↦ (hg x hx).hasGradientAt

/-- Strict convexity of a differentiable function `g` on a convex set `U` is equivalent to strict
operator monotonicity of `gradient g` on `U`. -/
theorem strictConvexOn_iff_isStrictlyMonotoneOperatorOn_gradient_of_differentiableAt {U : Set H}
    (hU : Convex ℝ U) {g : H → ℝ} (hg : ∀ x ∈ U, DifferentiableAt ℝ g x) :
    StrictConvexOn ℝ U g ↔ GameTheory.IsStrictlyMonotoneOperatorOn U (gradient g) :=
  strictConvexOn_iff_isStrictlyMonotoneOperatorOn_gradient hU fun x hx ↦ (hg x hx).hasGradientAt

end GradientMonotonicity

/-! ### 3. Input Convex Neural Network (ICNN) Entropy Closure -/

section PreprocessingAndRescaling

/-- Mean-centering followed by decorrelation preprocessing `u ↦ decorrᵀ *ᵥ (u - mean)`, mapping
Euclidean reduced moment vectors into coordinate vectors `Fin d → ℝ`. -/
def preprocessInput {d : ℕ} (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  decorrᵀ *ᵥ WithLp.ofLp (u - mean)

theorem preprocessInput_def {d : ℕ} (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    preprocessInput mean decorr u = decorrᵀ *ᵥ WithLp.ofLp (u - mean) :=
  rfl

@[simp, grind =]
theorem preprocessInput_apply {d : ℕ} (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    preprocessInput mean decorr u i = (decorrᵀ *ᵥ WithLp.ofLp (u - mean)) i :=
  rfl

/-- `preprocessInput` is affine and therefore preserves convex combinations. -/
theorem preprocessInput_affine {d : ℕ} (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) {a b : ℝ}
    (hab : a + b = 1) :
    preprocessInput mean decorr (a • u + b • v) =
      a • preprocessInput mean decorr u + b • preprocessInput mean decorr v := by
  have hsub : (a • u + b • v) - mean = a • (u - mean) + b • (v - mean) := by
    have hmean : a • mean + b • mean = mean := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub]
    calc a • u + b • v - mean
        = a • u + b • v - (a • mean + b • mean) := by rw [hmean]
      _ = (a • u - a • mean) + (b • v - b • mean) := by abel
  rw [preprocessInput_def, preprocessInput_def, preprocessInput_def, hsub, WithLp.ofLp_add,
    WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- `preprocessInput` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_preprocessInput {d : ℕ} (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (preprocessInput mean decorr) := by
  rw [contDiff_pi]
  intro i
  have hcoord : (fun u : EuclideanSpace ℝ (Fin d) ↦ preprocessInput mean decorr u i) =
      fun u ↦ ∑ j : Fin d, decorr j i * (EuclideanSpace.proj (𝕜 := ℝ) j u - mean j) := by
    funext u
    simp [preprocessInput_apply, Matrix.mulVec, dotProduct]
  rw [hcoord]
  refine ContDiff.sum fun j _ ↦ ?_
  have hproj : ContDiff ℝ (⊤ : ℕ∞)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ EuclideanSpace.proj (𝕜 := ℝ) j u) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact contDiff_const.mul (hproj.sub contDiff_const)

/-- Affine scaling of entropy values `h` from `[hMin, hMax]` onto `[0, 1]`. -/
def scaleEntropy (hMin hMax h : ℝ) : ℝ :=
  (h - hMin) / (hMax - hMin)

theorem scaleEntropy_def (hMin hMax h : ℝ) :
    scaleEntropy hMin hMax h = (h - hMin) / (hMax - hMin) :=
  rfl

/-- Inverse affine rescaling from scaled network output `hStar` back to physical entropy values
`hMin + (hMax - hMin) * hStar`. -/
def unscaleEntropy (hMin hMax hStar : ℝ) : ℝ :=
  hMin + (hMax - hMin) * hStar

theorem unscaleEntropy_def (hMin hMax hStar : ℝ) :
    unscaleEntropy hMin hMax hStar = hMin + (hMax - hMin) * hStar :=
  rfl

/-- `unscaleEntropy` is a left inverse to `scaleEntropy` whenever `hMin < hMax`. -/
@[simp]
theorem unscaleEntropy_scaleEntropy {hMin hMax : ℝ} (hlt : hMin < hMax) (h : ℝ) :
    unscaleEntropy hMin hMax (scaleEntropy hMin hMax h) = h := by
  have hne : hMax - hMin ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [unscaleEntropy_def, scaleEntropy_def, mul_div_cancel₀ _ hne, add_sub_cancel]

/-- `scaleEntropy` is a left inverse to `unscaleEntropy` whenever `hMin < hMax`. -/
@[simp]
theorem scaleEntropy_unscaleEntropy {hMin hMax : ℝ} (hlt : hMin < hMax) (hStar : ℝ) :
    scaleEntropy hMin hMax (unscaleEntropy hMin hMax hStar) = hStar := by
  have hne : hMax - hMin ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [scaleEntropy_def, unscaleEntropy_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hne]

/-- Scaling maps every value in `[hMin, hMax]` into `[0, 1]` whenever `hMin < hMax`. -/
theorem scaleEntropy_mem_Icc {hMin hMax h : ℝ} (hlt : hMin < hMax) (hlo : hMin ≤ h)
    (hhi : h ≤ hMax) : scaleEntropy hMin hMax h ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < hMax - hMin := sub_pos.mpr hlt
  rw [scaleEntropy_def]
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right hhi hMin)⟩

@[simp]
theorem unscaleEntropy_zero (hMin hMax : ℝ) : unscaleEntropy hMin hMax 0 = hMin := by
  simp [unscaleEntropy_def]

@[simp]
theorem unscaleEntropy_one (hMin hMax : ℝ) : unscaleEntropy hMin hMax 1 = hMax := by
  simp [unscaleEntropy_def]

end PreprocessingAndRescaling

section FicnnSmoothness

private lemma contDiff_mulVec {m n d : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    {f : (Fin d → ℝ) → (Fin n → ℝ)} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ W *ᵥ f x) := by
  rw [contDiff_pi]
  intro i
  have hcoord : (fun x : Fin d → ℝ ↦ (W *ᵥ f x) i) = fun x ↦ ∑ j : Fin n, W i j * f x j := by
    funext x
    simp [Matrix.mulVec, dotProduct]
  rw [hcoord]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_pi.mp hf) j)

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

/-- Projection of the inter-layer and output hidden weights of a `Ficnn` onto the nonnegative
orthant via `Optimization.nonnegProj`, leaving input skip weights and biases unchanged. -/
def projectNonnegWeights (net : Optimization.Ficnn nIn nOut width) :
    Optimization.Ficnn nIn nOut width where
  firstSkip := net.firstSkip
  firstBias := net.firstBias
  interWeight := fun l ↦ Matrix.of fun i ↦ Optimization.nonnegProj (net.interWeight l i)
  interSkip := net.interSkip
  interBias := net.interBias
  outWeight := Matrix.of fun i ↦ Optimization.nonnegProj (net.outWeight i)
  outSkip := net.outSkip
  outBias := net.outBias

/-- Projecting the hidden and output weights onto the nonnegative orthant yields a network
satisfying `Optimization.Ficnn.IsNonnegWeights`. -/
theorem isNonnegWeights_projectNonnegWeights (net : Optimization.Ficnn nIn nOut width) :
    (projectNonnegWeights net).IsNonnegWeights :=
  ⟨fun l i j ↦ Optimization.nonnegProj_nonneg (net.interWeight l i) j,
    fun i j ↦ Optimization.nonnegProj_nonneg (net.outWeight i) j⟩

/-- `projectNonnegWeights` fixes any `Ficnn` whose inter-layer and output weights are already
nonnegative. -/
theorem projectNonnegWeights_eq_self {net : Optimization.Ficnn nIn nOut width}
    (hW : net.IsNonnegWeights) : projectNonnegWeights net = net := by
  ext <;> simp only [projectNonnegWeights, Matrix.of_apply, Optimization.nonnegProj_apply]
  · exact Real.relu_of_nonneg (hW.1 _ _ _)
  · exact Real.relu_of_nonneg (hW.2 _ _)

/-- `projectNonnegWeights` is idempotent. -/
@[simp]
theorem projectNonnegWeights_idem (net : Optimization.Ficnn nIn nOut width) :
    projectNonnegWeights (projectNonnegWeights net) = projectNonnegWeights net :=
  projectNonnegWeights_eq_self (isNonnegWeights_projectNonnegWeights net)

/-- Every hidden layer of a `Ficnn` with a smooth (`C^∞`) activation `σ` is smooth (`C^∞`). -/
theorem contDiff_ficnn_evalHidden (net : Optimization.Ficnn nIn nOut width) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (l : Fin (k + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ net.evalHidden σ x l) := by
  induction l using Fin.induction with
  | zero =>
    rw [contDiff_pi]
    intro i
    simp_rw [Optimization.Ficnn.evalHidden_zero]
    have hpre : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin nIn → ℝ ↦ net.firstSkip *ᵥ x + net.firstBias) :=
      (contDiff_mulVec net.firstSkip contDiff_id).add contDiff_const
    exact hσ.comp ((contDiff_pi.mp hpre) i)
  | succ l ih =>
    rw [contDiff_pi]
    intro i
    simp_rw [Optimization.Ficnn.evalHidden_succ]
    have hpre : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin nIn → ℝ ↦
        net.interWeight l *ᵥ net.evalHidden σ x l.castSucc +
          net.interSkip l *ᵥ x + net.interBias l) :=
      ((contDiff_mulVec (net.interWeight l) ih).add
        (contDiff_mulVec (net.interSkip l) contDiff_id)).add contDiff_const
    exact hσ.comp ((contDiff_pi.mp hpre) i)

/-- The forward pass `net.eval σ` of a `Ficnn` with a smooth (`C^∞`) activation `σ` is smooth. -/
theorem contDiff_ficnn_eval (net : Optimization.Ficnn nIn nOut width) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) : ContDiff ℝ (⊤ : ℕ∞) (net.eval σ) := by
  have heq : net.eval σ = fun x ↦
      net.outWeight *ᵥ net.evalHidden σ x (Fin.last k) + net.outSkip *ᵥ x + net.outBias :=
    funext (net.eval_def σ)
  rw [heq]
  exact ((contDiff_mulVec net.outWeight (contDiff_ficnn_evalHidden net hσ (Fin.last k))).add
    (contDiff_mulVec net.outSkip contDiff_id)).add contDiff_const

/-- The scalar forward pass `net.evalScalar σ` of a single-output `Ficnn` with a smooth (`C^∞`)
activation `σ` is smooth. -/
theorem contDiff_ficnn_evalScalar (net : Optimization.Ficnn nIn 1 width) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) : ContDiff ℝ (⊤ : ℕ∞) (net.evalScalar σ) :=
  (contDiff_pi.mp (contDiff_ficnn_eval net hσ)) 0

end FicnnSmoothness

section IcnnClosure

variable {k d : ℕ} {width : Fin (k + 1) → ℕ}

/-- Softplus ICNN approximation to the scaled normalized entropy functional `h^{n,*}`, composing
`preprocessInput` with `Optimization.Ficnn.evalScalar Real.softplus`. -/
def icnnScaledClosure (net : Optimization.Ficnn d 1 width) (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  net.evalScalar Real.softplus (preprocessInput mean decorr u)

theorem icnnScaledClosure_def (net : Optimization.Ficnn d 1 width)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    icnnScaledClosure net mean decorr u =
      net.evalScalar Real.softplus (preprocessInput mean decorr u) :=
  rfl

/-- Rescaled softplus ICNN entropy closure `unscaleEntropy hMin hMax (icnnScaledClosure ...)`. -/
def icnnEntropyClosure (net : Optimization.Ficnn d 1 width) (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) (hMin hMax : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  unscaleEntropy hMin hMax (icnnScaledClosure net mean decorr u)

theorem icnnEntropyClosure_def (net : Optimization.Ficnn d 1 width)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ)
    (hMin hMax : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    icnnEntropyClosure net mean decorr hMin hMax u =
      unscaleEntropy hMin hMax (icnnScaledClosure net mean decorr u) :=
  rfl

/-- The scaled softplus ICNN closure is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_icnnScaledClosure (net : Optimization.Ficnn d 1 width)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (icnnScaledClosure net mean decorr) :=
  (contDiff_ficnn_evalScalar net contDiff_softplus).comp (contDiff_preprocessInput mean decorr)

/-- The scaled softplus ICNN closure is globally differentiable. -/
theorem differentiable_icnnScaledClosure (net : Optimization.Ficnn d 1 width)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ) :
    Differentiable ℝ (icnnScaledClosure net mean decorr) :=
  (contDiff_icnnScaledClosure net mean decorr).differentiable (by simp)

/-- The unscaled softplus ICNN entropy closure is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_icnnEntropyClosure (net : Optimization.Ficnn d 1 width)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ) (hMin hMax : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (icnnEntropyClosure net mean decorr hMin hMax) :=
  contDiff_const.add (contDiff_const.mul (contDiff_icnnScaledClosure net mean decorr))

/-- The unscaled softplus ICNN entropy closure is at least twice continuously differentiable. -/
theorem contDiff_two_icnnEntropyClosure (net : Optimization.Ficnn d 1 width)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ) (hMin hMax : ℝ) :
    ContDiff ℝ 2 (icnnEntropyClosure net mean decorr hMin hMax) :=
  (contDiff_icnnEntropyClosure net mean decorr hMin hMax).of_le (by simp)

/-- The unscaled softplus ICNN entropy closure is globally differentiable. -/
theorem differentiable_icnnEntropyClosure (net : Optimization.Ficnn d 1 width)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ) (hMin hMax : ℝ) :
    Differentiable ℝ (icnnEntropyClosure net mean decorr hMin hMax) :=
  (contDiff_icnnEntropyClosure net mean decorr hMin hMax).differentiable (by simp)

/-- A softplus ICNN with nonnegative hidden and output weights defines a globally convex scaled
entropy functional on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_icnnScaledClosure {net : Optimization.Ficnn d 1 width}
    (hW : net.IsNonnegWeights) (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) :
    ConvexOn ℝ Set.univ (icnnScaledClosure net mean decorr) := by
  have hF : ConvexOn ℝ Set.univ (net.evalScalar Real.softplus) :=
    net.convexOn_evalScalar hW Real.convexOn_softplus Real.strictMono_softplus.monotone
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rw [icnnScaledClosure_def, icnnScaledClosure_def, icnnScaledClosure_def,
    preprocessInput_affine mean decorr u v hab]
  exact hF.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- A softplus ICNN with nonnegative hidden and output weights and `hMin ≤ hMax` defines a
globally convex entropy closure on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_icnnEntropyClosure {net : Optimization.Ficnn d 1 width}
    (hW : net.IsNonnegWeights) (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) {hMin hMax : ℝ} (hle : hMin ≤ hMax) :
    ConvexOn ℝ Set.univ (icnnEntropyClosure net mean decorr hMin hMax) := by
  have hconv := (convexOn_const hMin convex_univ).add
    ((convexOn_icnnScaledClosure hW mean decorr).smul (sub_nonneg.mpr hle))
  have heq : icnnEntropyClosure net mean decorr hMin hMax =
      (fun _ ↦ hMin) + (hMax - hMin) • icnnScaledClosure net mean decorr := by
    funext u
    simp [icnnEntropyClosure_def, unscaleEntropy_def]
  rwa [heq]

/-- Exact gradient of the rescaled softplus ICNN entropy closure at any input `u`. -/
theorem hasGradientAt_icnnEntropyClosure (net : Optimization.Ficnn d 1 width)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ) (hMin hMax : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (icnnEntropyClosure net mean decorr hMin hMax)
      ((hMax - hMin) • gradient (icnnScaledClosure net mean decorr) u) u := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hfd : HasFDerivAt (icnnScaledClosure net mean decorr)
      (innerSL ℝ (gradient (icnnScaledClosure net mean decorr) u)) u :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (differentiable_icnnScaledClosure net mean decorr u).hasGradientAt
  have hcomb : HasFDerivAt (icnnEntropyClosure net mean decorr hMin hMax)
      ((hMax - hMin) • innerSL ℝ (gradient (icnnScaledClosure net mean decorr) u)) u :=
    (hfd.const_mul (hMax - hMin)).const_add hMin
  rwa [← map_smul] at hcomb

/-- Rescaling identity relating the gradients of the unscaled and scaled softplus ICNN entropy
closures: `∇h^n_θ(u) = (hMax - hMin) • ∇h^{n,*}_θ(u)`. -/
theorem gradient_icnnEntropyClosure (net : Optimization.Ficnn d 1 width)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ) (hMin hMax : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    gradient (icnnEntropyClosure net mean decorr hMin hMax) u =
      (hMax - hMin) • gradient (icnnScaledClosure net mean decorr) u :=
  (hasGradientAt_icnnEntropyClosure net mean decorr hMin hMax u).gradient

/-- The gradient of a nonnegative-weight softplus scaled ICNN closure is globally monotone. -/
theorem isMonotoneOperatorOn_gradient_icnnScaledClosure {net : Optimization.Ficnn d 1 width}
    (hW : net.IsNonnegWeights) (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) :
    GameTheory.IsMonotoneOperatorOn Set.univ (gradient (icnnScaledClosure net mean decorr)) :=
  (convexOn_iff_isMonotoneOperatorOn_gradient_of_differentiableAt convex_univ
    fun u _ ↦ differentiable_icnnScaledClosure net mean decorr u).mp
    (convexOn_icnnScaledClosure hW mean decorr)

/-- The gradient of a nonnegative-weight softplus ICNN entropy closure is globally monotone
whenever `hMin ≤ hMax`. -/
theorem isMonotoneOperatorOn_gradient_icnnEntropyClosure {net : Optimization.Ficnn d 1 width}
    (hW : net.IsNonnegWeights) (mean : EuclideanSpace ℝ (Fin d))
    (decorr : Matrix (Fin d) (Fin d) ℝ) {hMin hMax : ℝ} (hle : hMin ≤ hMax) :
    GameTheory.IsMonotoneOperatorOn Set.univ
      (gradient (icnnEntropyClosure net mean decorr hMin hMax)) :=
  (convexOn_iff_isMonotoneOperatorOn_gradient_of_differentiableAt convex_univ
    fun u _ ↦ differentiable_icnnEntropyClosure net mean decorr hMin hMax u).mp
    (convexOn_icnnEntropyClosure hW mean decorr hle)

end IcnnClosure

/-! ### 4. Empirical Pairwise Monotonicity Loss -/

section MonotonicityLoss

private lemma relu_neg_eq_zero_iff (a : ℝ) : Real.relu (-a) = 0 ↔ 0 ≤ a := by
  rw [Real.relu_def, max_eq_left_iff, neg_nonpos]

variable {ι : Type*} {d : ℕ}

/-- Empirical pairwise monotonicity penalty on a finite training index set `T`, penalizing
negative inner products `⟪net (x i) - net (x j), x i - x j⟫_ℝ` via `Real.relu`. -/
def monotonicityLoss (T : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d))
    (net : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (T.card : ℝ) ^ 2) *
    ∑ i ∈ T, ∑ j ∈ T, Real.relu (-⟪net (x i) - net (x j), x i - x j⟫_ℝ)

theorem monotonicityLoss_def (T : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d))
    (net : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    monotonicityLoss T x net =
      (1 / (T.card : ℝ) ^ 2) *
        ∑ i ∈ T, ∑ j ∈ T, Real.relu (-⟪net (x i) - net (x j), x i - x j⟫_ℝ) :=
  rfl

/-- The empirical monotonicity loss vanishes on an empty index set. -/
@[simp]
theorem monotonicityLoss_empty (x : ι → EuclideanSpace ℝ (Fin d))
    (net : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    monotonicityLoss (∅ : Finset ι) x net = 0 := by
  simp [monotonicityLoss_def]

/-- The empirical monotonicity loss is always nonnegative. -/
theorem monotonicityLoss_nonneg (T : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d))
    (net : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ monotonicityLoss T x net :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.relu_nonneg _)

/-- On a nonempty finite dataset `T`, `monotonicityLoss` vanishes if and only if `net` satisfies
the pairwise monotonicity inequality across all sample pairs `(x i, x j)` with `i, j ∈ T`. -/
theorem monotonicityLoss_eq_zero_iff {T : Finset ι} (hT : T.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin d))
    (net : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    monotonicityLoss T x net = 0 ↔
      ∀ i ∈ T, ∀ j ∈ T, 0 ≤ ⟪net (x i) - net (x j), x i - x j⟫_ℝ := by
  have hcard : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hfac : (1 : ℝ) / (T.card : ℝ) ^ 2 ≠ 0 := by positivity
  rw [monotonicityLoss_def, mul_eq_zero, or_iff_right hfac,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.relu_nonneg _]
  refine forall₂_congr fun i _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.relu_nonneg _]
  exact forall₂_congr fun j _ ↦ relu_neg_eq_zero_iff _

/-- Any operator monotone on a set `S` containing `{x i | i ∈ T}` has zero empirical monotonicity
loss. -/
theorem monotonicityLoss_eq_zero_of_isMonotoneOperatorOn {T : Finset ι}
    {x : ι → EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    {net : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hmono : GameTheory.IsMonotoneOperatorOn S net) (hx : ∀ i ∈ T, x i ∈ S) :
    monotonicityLoss T x net = 0 := by
  rw [monotonicityLoss_def]
  have hsum : ∑ i ∈ T, ∑ j ∈ T, Real.relu (-⟪net (x i) - net (x j), x i - x j⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
      Real.relu_of_nonpos (neg_nonpos.mpr (hmono (x i) (hx i hi) (x j) (hx j hj)))
  rw [hsum, mul_zero]

/-- The gradient `G` of any differentiable convex function `f` on `S` attains zero empirical
monotonicity loss on every finite sample set `T` contained in `S`. -/
theorem monotonicityLoss_eq_zero_of_convexOn_gradient {T : Finset ι}
    {x : ι → EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ConvexOn ℝ S f) (hG : ∀ z ∈ S, HasGradientAt f (G z) z) (hx : ∀ i ∈ T, x i ∈ S) :
    monotonicityLoss T x G = 0 :=
  monotonicityLoss_eq_zero_of_isMonotoneOperatorOn
    ((convexOn_iff_isMonotoneOperatorOn_gradient hf.1 hG).mp hf) hx

/-- The gradient of any nonnegative-weight softplus scaled ICNN closure automatically achieves
zero empirical monotonicity loss on every finite dataset. -/
theorem monotonicityLoss_eq_zero_gradient_icnnScaledClosure {k : ℕ} {width : Fin (k + 1) → ℕ}
    {net : Optimization.Ficnn d 1 width} (hW : net.IsNonnegWeights)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ)
    (T : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    monotonicityLoss T x (gradient (icnnScaledClosure net mean decorr)) = 0 :=
  monotonicityLoss_eq_zero_of_isMonotoneOperatorOn
    (isMonotoneOperatorOn_gradient_icnnScaledClosure hW mean decorr) fun _ _ ↦ Set.mem_univ _

/-- The gradient of any nonnegative-weight softplus ICNN entropy closure with `hMin ≤ hMax`
automatically achieves zero empirical monotonicity loss on every finite dataset. -/
theorem monotonicityLoss_eq_zero_gradient_icnnEntropyClosure {k : ℕ} {width : Fin (k + 1) → ℕ}
    {net : Optimization.Ficnn d 1 width} (hW : net.IsNonnegWeights)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ)
    {hMin hMax : ℝ} (hle : hMin ≤ hMax) (T : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    monotonicityLoss T x (gradient (icnnEntropyClosure net mean decorr hMin hMax)) = 0 :=
  monotonicityLoss_eq_zero_of_isMonotoneOperatorOn
    (isMonotoneOperatorOn_gradient_icnnEntropyClosure hW mean decorr hle) fun _ _ ↦ Set.mem_univ _

end MonotonicityLoss

/-! ### 5. Sobolev and Composite Training Loss Functions -/

section TrainingLosses

variable {ι : Type*} {d : ℕ}

/-- Empirical Sobolev training loss combining squared value and gradient errors over a finite
sample index set `T`. -/
def sobolevLoss (T : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d))
    (fStar net : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / (T.card : ℝ)) *
    ∑ i ∈ T, ((fStar (x i) - net (x i)) ^ 2 + ‖gradient fStar (x i) - gradient net (x i)‖ ^ 2)

theorem sobolevLoss_def (T : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d))
    (fStar net : EuclideanSpace ℝ (Fin d) → ℝ) :
    sobolevLoss T x fStar net =
      (1 / (T.card : ℝ)) *
        ∑ i ∈ T,
          ((fStar (x i) - net (x i)) ^ 2 + ‖gradient fStar (x i) - gradient net (x i)‖ ^ 2) :=
  rfl

/-- `sobolevLoss` vanishes on an empty index set. -/
@[simp]
theorem sobolevLoss_empty (x : ι → EuclideanSpace ℝ (Fin d))
    (fStar net : EuclideanSpace ℝ (Fin d) → ℝ) :
    sobolevLoss (∅ : Finset ι) x fStar net = 0 := by
  simp [sobolevLoss_def]

/-- `sobolevLoss` is always nonnegative. -/
theorem sobolevLoss_nonneg (T : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d))
    (fStar net : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ sobolevLoss T x fStar net :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- On a nonempty finite dataset `T`, `sobolevLoss` vanishes if and only if both function values
and gradients agree at every training point `x i` (`i ∈ T`). -/
theorem sobolevLoss_eq_zero_iff {T : Finset ι} (hT : T.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin d)) (fStar net : EuclideanSpace ℝ (Fin d) → ℝ) :
    sobolevLoss T x fStar net = 0 ↔
      ∀ i ∈ T, fStar (x i) = net (x i) ∧ gradient fStar (x i) = gradient net (x i) := by
  have hcard : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hfac : (1 : ℝ) / (T.card : ℝ) ≠ 0 := by positivity
  rw [sobolevLoss_def, mul_eq_zero, or_iff_right hfac,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine forall₂_congr fun i _ ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Pointwise extraction of exact value and gradient interpolation from `sobolevLoss = 0`. -/
theorem eq_and_gradient_eq_of_sobolevLoss_eq_zero {T : Finset ι}
    {x : ι → EuclideanSpace ℝ (Fin d)} {fStar net : EuclideanSpace ℝ (Fin d) → ℝ}
    (hloss : sobolevLoss T x fStar net = 0) {i : ι} (hi : i ∈ T) :
    fStar (x i) = net (x i) ∧ gradient fStar (x i) = gradient net (x i) :=
  (sobolevLoss_eq_zero_iff ⟨i, hi⟩ x fStar net).mp hloss i hi

/-- Composite ICNN training loss combining mean-squared errors of scaled entropy `h`,
`lam`-weighted scaled Lagrange multiplier `α`, and reconstructed reduced moments `u` over `T`. -/
def icnnTrainingLoss (T : Finset ι) (lam : ℝ)
    (uTarget uPred alphaTarget alphaPred : ι → EuclideanSpace ℝ (Fin d))
    (hTarget hPred : ι → ℝ) : ℝ :=
  (1 / (T.card : ℝ)) *
    ∑ i ∈ T, ((hTarget i - hPred i) ^ 2 +
      lam * ‖alphaTarget i - alphaPred i‖ ^ 2 +
      ‖uTarget i - uPred i‖ ^ 2)

theorem icnnTrainingLoss_def (T : Finset ι) (lam : ℝ)
    (uTarget uPred alphaTarget alphaPred : ι → EuclideanSpace ℝ (Fin d))
    (hTarget hPred : ι → ℝ) :
    icnnTrainingLoss T lam uTarget uPred alphaTarget alphaPred hTarget hPred =
      (1 / (T.card : ℝ)) *
        ∑ i ∈ T, ((hTarget i - hPred i) ^ 2 +
          lam * ‖alphaTarget i - alphaPred i‖ ^ 2 +
          ‖uTarget i - uPred i‖ ^ 2) :=
  rfl

/-- `icnnTrainingLoss` vanishes on an empty index set. -/
@[simp]
theorem icnnTrainingLoss_empty (lam : ℝ)
    (uTarget uPred alphaTarget alphaPred : ι → EuclideanSpace ℝ (Fin d))
    (hTarget hPred : ι → ℝ) :
    icnnTrainingLoss (∅ : Finset ι) lam uTarget uPred alphaTarget alphaPred hTarget hPred = 0 := by
  simp [icnnTrainingLoss_def]

/-- `icnnTrainingLoss` is nonnegative whenever the gradient loss weight satisfies `0 ≤ lam`. -/
theorem icnnTrainingLoss_nonneg (T : Finset ι) {lam : ℝ} (hlam : 0 ≤ lam)
    (uTarget uPred alphaTarget alphaPred : ι → EuclideanSpace ℝ (Fin d))
    (hTarget hPred : ι → ℝ) :
    0 ≤ icnnTrainingLoss T lam uTarget uPred alphaTarget alphaPred hTarget hPred :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦
      add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))) (sq_nonneg _))

/-- On a nonempty finite dataset `T` with strictly positive weight `0 < lam`, `icnnTrainingLoss`
vanishes if and only if entropy, Lagrange multiplier, and reconstructed moment predictions all
match their targets on `T`. -/
theorem icnnTrainingLoss_eq_zero_iff {T : Finset ι} (hT : T.Nonempty) {lam : ℝ} (hlam : 0 < lam)
    (uTarget uPred alphaTarget alphaPred : ι → EuclideanSpace ℝ (Fin d))
    (hTarget hPred : ι → ℝ) :
    icnnTrainingLoss T lam uTarget uPred alphaTarget alphaPred hTarget hPred = 0 ↔
      ∀ i ∈ T, hTarget i = hPred i ∧ alphaTarget i = alphaPred i ∧ uTarget i = uPred i := by
  have hcard : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hfac : (1 : ℝ) / (T.card : ℝ) ≠ 0 := by positivity
  rw [icnnTrainingLoss_def, mul_eq_zero, or_iff_right hfac,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hlam.le (sq_nonneg _))) (sq_nonneg _)]
  refine forall₂_congr fun i _ ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hlam.le (sq_nonneg _)))
      (sq_nonneg _),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg hlam.le (sq_nonneg _)),
    mul_eq_zero, or_iff_right hlam.ne', sq_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, and_assoc]

/-- Decomposition of the unit-weighted ICNN training loss into the Sobolev loss plus the
mean-squared moment reconstruction error. -/
theorem icnnTrainingLoss_one_eq_sobolevLoss_add (T : Finset ι)
    (x uPred : ι → EuclideanSpace ℝ (Fin d)) (fStar net : EuclideanSpace ℝ (Fin d) → ℝ) :
    icnnTrainingLoss T 1 x uPred (fun i ↦ gradient fStar (x i)) (fun i ↦ gradient net (x i))
        (fun i ↦ fStar (x i)) (fun i ↦ net (x i)) =
      sobolevLoss T x fStar net + (1 / (T.card : ℝ)) * ∑ i ∈ T, ‖x i - uPred i‖ ^ 2 := by
  simp only [icnnTrainingLoss_def, sobolevLoss_def, one_mul, Finset.sum_add_distrib, mul_add]

/-- The Sobolev loss is bounded above by the unit-weighted composite ICNN training loss. -/
theorem sobolevLoss_le_icnnTrainingLoss_one (T : Finset ι)
    (x uPred : ι → EuclideanSpace ℝ (Fin d)) (fStar net : EuclideanSpace ℝ (Fin d) → ℝ) :
    sobolevLoss T x fStar net ≤
      icnnTrainingLoss T 1 x uPred (fun i ↦ gradient fStar (x i)) (fun i ↦ gradient net (x i))
        (fun i ↦ fStar (x i)) (fun i ↦ net (x i)) := by
  rw [icnnTrainingLoss_one_eq_sobolevLoss_add]
  have hnn : 0 ≤ (1 / (T.card : ℝ)) * ∑ i ∈ T, ‖x i - uPred i‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Composite training loss for the direct monotone Lagrange-multiplier network over a batch `B`,
combining unit-weighted mean-squared errors in entropy, multiplier, and reconstructed moments with
the batchwise empirical monotonicity penalty `monotonicityLoss`. -/
def monotoneTrainingLoss (B : Finset ι)
    (uTarget uPred alphaTarget : ι → EuclideanSpace ℝ (Fin d))
    (alphaNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hTarget hPred : ι → ℝ) : ℝ :=
  icnnTrainingLoss B 1 uTarget uPred alphaTarget (fun i ↦ alphaNet (uTarget i)) hTarget hPred +
    monotonicityLoss B uTarget alphaNet

theorem monotoneTrainingLoss_def (B : Finset ι)
    (uTarget uPred alphaTarget : ι → EuclideanSpace ℝ (Fin d))
    (alphaNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hTarget hPred : ι → ℝ) :
    monotoneTrainingLoss B uTarget uPred alphaTarget alphaNet hTarget hPred =
      icnnTrainingLoss B 1 uTarget uPred alphaTarget (fun i ↦ alphaNet (uTarget i)) hTarget hPred +
        monotonicityLoss B uTarget alphaNet :=
  rfl

/-- Explicit batch-sum formula for `monotoneTrainingLoss`. -/
theorem monotoneTrainingLoss_eq_sum (B : Finset ι)
    (uTarget uPred alphaTarget : ι → EuclideanSpace ℝ (Fin d))
    (alphaNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hTarget hPred : ι → ℝ) :
    monotoneTrainingLoss B uTarget uPred alphaTarget alphaNet hTarget hPred =
      (1 / (B.card : ℝ)) *
        ∑ i ∈ B, ((hTarget i - hPred i) ^ 2 +
          ‖alphaTarget i - alphaNet (uTarget i)‖ ^ 2 +
          ‖uTarget i - uPred i‖ ^ 2) +
        monotonicityLoss B uTarget alphaNet := by
  simp only [monotoneTrainingLoss_def, icnnTrainingLoss_def, one_mul]

/-- `monotoneTrainingLoss` vanishes on an empty batch. -/
@[simp]
theorem monotoneTrainingLoss_empty (uTarget uPred alphaTarget : ι → EuclideanSpace ℝ (Fin d))
    (alphaNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hTarget hPred : ι → ℝ) :
    monotoneTrainingLoss (∅ : Finset ι) uTarget uPred alphaTarget alphaNet hTarget hPred = 0 := by
  simp [monotoneTrainingLoss_def]

/-- `monotoneTrainingLoss` is always nonnegative. -/
theorem monotoneTrainingLoss_nonneg (B : Finset ι)
    (uTarget uPred alphaTarget : ι → EuclideanSpace ℝ (Fin d))
    (alphaNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hTarget hPred : ι → ℝ) :
    0 ≤ monotoneTrainingLoss B uTarget uPred alphaTarget alphaNet hTarget hPred :=
  add_nonneg (icnnTrainingLoss_nonneg B zero_le_one _ _ _ _ _ _) (monotonicityLoss_nonneg B _ _)

/-- On a nonempty batch `B`, `monotoneTrainingLoss` vanishes if and only if entropy, multiplier,
and moment predictions match their targets on `B` and `alphaNet` satisfies the pairwise
monotonicity inequality across all pairs in `B`. -/
theorem monotoneTrainingLoss_eq_zero_iff {B : Finset ι} (hB : B.Nonempty)
    (uTarget uPred alphaTarget : ι → EuclideanSpace ℝ (Fin d))
    (alphaNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hTarget hPred : ι → ℝ) :
    monotoneTrainingLoss B uTarget uPred alphaTarget alphaNet hTarget hPred = 0 ↔
      (∀ i ∈ B, hTarget i = hPred i ∧ alphaTarget i = alphaNet (uTarget i) ∧
          uTarget i = uPred i) ∧
        (∀ i ∈ B, ∀ j ∈ B,
          0 ≤ ⟪alphaNet (uTarget i) - alphaNet (uTarget j), uTarget i - uTarget j⟫_ℝ) := by
  rw [monotoneTrainingLoss_def,
    add_eq_zero_iff_of_nonneg (icnnTrainingLoss_nonneg B zero_le_one _ _ _ _ _ _)
      (monotonicityLoss_nonneg B _ _),
    icnnTrainingLoss_eq_zero_iff hB zero_lt_one, monotonicityLoss_eq_zero_iff hB]

end TrainingLosses

end Papers.arxiv_2201_10364
