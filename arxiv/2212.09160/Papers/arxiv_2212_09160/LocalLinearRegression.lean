module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasrin Bayat, Qifeng Li, Joon-Hyuk Park,
   "Stochastic Economic Dispatch Considering Demand Response and Endogenous Uncertainty",
   arXiv:2212.09160 (v1), https://arxiv.org/abs/2212.09160. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Multi-Output Local Linear Regression and Empirical Residual Surrogates

Formalization under standard Lean axioms of the local linear regression (LLR) learning step and
random affine surrogate construction for decision-dependent demand-response uncertainty in
`arXiv:2212.09160v2`. Accepted demand-response commitments $p \in \mathbb{R}^{N_{\mathrm{DRP}}}$ and
realized endogenous responses $y \in \mathbb{R}^{N_{\mathrm{DRP}}}$ are represented on the canonical
Euclidean space `EuclideanSpace ℝ (Fin nDRP)` equipped with its genuine $L^2$ norm and inner
product.

## Main declarations

- `Papers.arxiv_2212_09160.affineResponse`,
  `Papers.arxiv_2212_09160.endogenousAffineOutput`,
  `Papers.arxiv_2212_09160.llrResidual`: deterministic affine demand-response map
  $\psi(p) = A_1^{\mathsf{T}} p + A_0$, additive-noise endogenous response realization
  $\psi(p) + \varepsilon$, and sample residual vector $y - \psi(x)$, together with step-difference
  and algebraic APIs (`affineResponse_add_sub`, `affineResponse_sub`,
  `llrResidual_endogenousAffineOutput`).
- `Papers.arxiv_2212_09160.llrObjective`,
  `Papers.arxiv_2212_09160.IsLLRMinimizer`,
  `Papers.arxiv_2212_09160.augmentedDesign`,
  `Papers.arxiv_2212_09160.llrObjective_eq_sum_olsObjective`: multi-output least-squares
  sum-of-squared Euclidean norms objective, global minimizer predicate, augmented design matrix
  `[1  X] : Matrix κ (Option (Fin nDRP)) ℝ`, and exact coordinatewise sum-of-squares bridge to
  `ProbabilityTheory.olsObjective`.
- `Papers.arxiv_2212_09160.llrEstimateIntercept`,
  `Papers.arxiv_2212_09160.llrEstimateSlope`,
  `Papers.arxiv_2212_09160.isLLRMinimizer_iff_normalEq`,
  `Papers.arxiv_2212_09160.sum_llrResidual_eq_zero_of_isLLRMinimizer`,
  `Papers.arxiv_2212_09160.isLLRMinimizer_llrEstimate`,
  `Papers.arxiv_2212_09160.isLLRMinimizer_iff_eq_llrEstimate`,
  `Papers.arxiv_2212_09160.llrEstimateIntercept_affineResponse`,
  `Papers.arxiv_2212_09160.llrEstimateSlope_affineResponse`: closed-form multi-output ordinary
  least-squares intercept and slope estimators, unconditional normal-equations characterization,
  unconditional vanishing of the sample residual sum at every LLR minimizer, full-rank existence
  and uniqueness, and exact noiseless / linear-noise recovery.
- `Papers.arxiv_2212_09160.llrSampleResiduals`,
  `Papers.arxiv_2212_09160.llrEmpiricalMeasure`,
  `Papers.arxiv_2212_09160.isProbabilityMeasure_llrEmpiricalMeasure`,
  `Papers.arxiv_2212_09160.integral_id_llrEmpiricalMeasure_eq_zero`,
  `Papers.arxiv_2212_09160.integral_coord_llrEmpiricalMeasure_eq_zero`,
  `Papers.arxiv_2212_09160.llrSurrogate`,
  `Papers.arxiv_2212_09160.integral_llrSurrogate_llrEmpiricalMeasure`,
  `Papers.arxiv_2212_09160.integral_inner_llrSurrogate_llrEmpiricalMeasure`: empirical residual
  probability measure via `TauCeti.Probability.empiricalFiniteMeasure`, unconditional zero-mean
  residual theorems, random trust-region LLR surrogate $m_k(p + s, \varepsilon^k)$, and closed-form
  empirical expectation and inner-product / second-moment identities.
- `Papers.arxiv_2212_09160.llr_fin_three_two_full_rank_witness`,
  `Papers.arxiv_2212_09160.llr_fin_four_two_overdetermined_noisy_witness`: concrete non-degenerate
  two-DRP (`nDRP = 2`) full-rank witnesses over `Fin 3` and `Fin 4` verifying injectivity of
  `(augmentedDesign x).mulVec`, exact parameter recovery, strictly positive residual sum of squares
  under overdetermined noise, and zero-mean empirical surrogate expectation.

## Source correspondence

From `conference_101719.tex` (`arXiv:2212.09160v2`, Section III):

- Equation (12) (lines 219--221): `endogenousAffineOutput`, `endogenousAffineOutput_def`,
  `endogenousAffineOutput_apply`.
- Equation (13) (lines 222--224): `affineResponse`, `affineResponse_def`, `affineResponse_ofLp`,
  `affineResponse_apply`, `affineResponse_add_sub`.
- Equation (14) (lines 229--233): `llrObjective`, `IsLLRMinimizer`, `augmentedDesign`,
  `llrObjective_eq_sum_olsObjective`, `llrEstimateIntercept`, `llrEstimateSlope`,
  `isLLRMinimizer_iff_normalEq`, `isLLRMinimizer_llrEstimate`, `isLLRMinimizer_iff_eq_llrEstimate`,
  `llrEstimateIntercept_affineResponse`, `llrEstimateSlope_affineResponse`.
- Equation (15),  (lines 235--238): `llrResidual`, `llrSampleResiduals`,
  `sum_llrResidual_eq_zero_of_isLLRMinimizer`.
- Lines 239--242 and Equation (16): `llrEmpiricalMeasure`,
  `isProbabilityMeasure_llrEmpiricalMeasure`, `integral_id_llrEmpiricalMeasure_eq_zero`,
  `integral_coord_llrEmpiricalMeasure_eq_zero`, `llrSurrogate`,
  `integral_llrSurrogate_llrEmpiricalMeasure`, `integral_inner_llrSurrogate_llrEmpiricalMeasure`,
  `integral_norm_sq_llrSurrogate_llrEmpiricalMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace Papers.arxiv_2212_09160

/-! ### Affine Endogenous Response and Residual Vector API -/

section AffineResponseAndResidual

variable {nDRP : ℕ}

/-- Deterministic affine demand-response mapping $\psi(p) = A_1^{\mathsf{T}} p + A_0$ on
`EuclideanSpace ℝ (Fin nDRP)` with slope matrix `A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ` and
intercept vector `A₀ : EuclideanSpace ℝ (Fin nDRP)`. -/
def affineResponse (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p : EuclideanSpace ℝ (Fin nDRP)) : EuclideanSpace ℝ (Fin nDRP) :=
  WithLp.toLp 2 (A₁ᵀ *ᵥ p.ofLp + A₀.ofLp)

/-- Definitional unfolding of `affineResponse A₁ A₀ p`. -/
lemma affineResponse_def (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p : EuclideanSpace ℝ (Fin nDRP)) :
    affineResponse A₁ A₀ p = WithLp.toLp 2 (A₁ᵀ *ᵥ p.ofLp + A₀.ofLp) := rfl

/-- Unwrapping `affineResponse A₁ A₀ p` via `WithLp.ofLp` yields `A₁ᵀ *ᵥ p.ofLp + A₀.ofLp`. -/
@[simp, grind =]
lemma affineResponse_ofLp (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p : EuclideanSpace ℝ (Fin nDRP)) :
    (affineResponse A₁ A₀ p).ofLp = A₁ᵀ *ᵥ p.ofLp + A₀.ofLp := rfl

/-- Coordinatewise evaluation of `affineResponse A₁ A₀ p` at index `j`. -/
@[simp, grind =]
lemma affineResponse_apply (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p : EuclideanSpace ℝ (Fin nDRP)) (j : Fin nDRP) :
    affineResponse A₁ A₀ p j = (A₁ᵀ *ᵥ p.ofLp) j + A₀.ofLp j := rfl

/-- Explicit coordinate sum expansion of `affineResponse`: the `j`-th output coordinate equals
$\sum_m (A_1)_{m, j} p_m + (A_0)_j$. -/
lemma affineResponse_apply_sum (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p : EuclideanSpace ℝ (Fin nDRP)) (j : Fin nDRP) :
    (affineResponse A₁ A₀ p).ofLp j =
      (∑ m : Fin nDRP, A₁ m j * p.ofLp m) + A₀.ofLp j := by
  simp only [affineResponse_ofLp, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Evaluating `affineResponse A₁ A₀` at `0` yields the intercept vector `A₀`. -/
@[simp, grind =]
lemma affineResponse_zero_arg (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ : EuclideanSpace ℝ (Fin nDRP)) :
    affineResponse A₁ A₀ 0 = A₀ := by
  ext j
  simp [affineResponse_def]

/-- With zero slope matrix, `affineResponse 0 A₀ p` equals the constant intercept `A₀`. -/
@[simp, grind =]
lemma affineResponse_zero_slope (A₀ p : EuclideanSpace ℝ (Fin nDRP)) :
    affineResponse (0 : Matrix (Fin nDRP) (Fin nDRP) ℝ) A₀ p = A₀ := by
  ext j
  simp [affineResponse_def]

/-- Incremental affine response across a step `s`: shifting the input from `p` to `p + s` shifts
`affineResponse A₁ A₀` by the linear term $A_1^{\mathsf{T}} s$. -/
theorem affineResponse_add_sub (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p s : EuclideanSpace ℝ (Fin nDRP)) :
    affineResponse A₁ A₀ (p + s) - affineResponse A₁ A₀ p =
      WithLp.toLp 2 (A₁ᵀ *ᵥ s.ofLp) := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub, affineResponse_ofLp, affineResponse_ofLp, WithLp.ofLp_toLp,
    WithLp.ofLp_add, Matrix.mulVec_add]
  abel

/-- Difference of `affineResponse` at two decision vectors `p` and `q`:
$\psi(p) - \psi(q) = A_1^{\mathsf{T}} (p - q)$. -/
theorem affineResponse_sub (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p q : EuclideanSpace ℝ (Fin nDRP)) :
    affineResponse A₁ A₀ p - affineResponse A₁ A₀ q =
      WithLp.toLp 2 (A₁ᵀ *ᵥ (p - q).ofLp) := by
  have hp : p = q + (p - q) := (add_sub_cancel q p).symm
  conv_lhs => rw [hp]
  exact affineResponse_add_sub A₁ A₀ q (p - q)

/-- Affine combination equivariance of `affineResponse`: for every scalar weight `t : ℝ`,
$\psi(t p + (1 - t) q) = t \psi(p) + (1 - t) \psi(q)$. -/
theorem affineResponse_smul_add_one_sub_smul (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p q : EuclideanSpace ℝ (Fin nDRP)) (t : ℝ) :
    affineResponse A₁ A₀ (t • p + (1 - t) • q) =
      t • affineResponse A₁ A₀ p + (1 - t) • affineResponse A₁ A₀ q := by
  apply WithLp.ofLp_injective 2
  ext j
  simp only [affineResponse_ofLp, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Additive-noise endogenous demand-response output $P_{\mathrm{EnU}} = \psi(p) + \varepsilon$
combining the deterministic affine response `affineResponse A₁ A₀ p` with a random disturbance
vector `ε : EuclideanSpace ℝ (Fin nDRP)`. -/
def endogenousAffineOutput (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p ε : EuclideanSpace ℝ (Fin nDRP)) : EuclideanSpace ℝ (Fin nDRP) :=
  affineResponse A₁ A₀ p + ε

/-- Definitional unfolding of `endogenousAffineOutput A₁ A₀ p ε`. -/
lemma endogenousAffineOutput_def (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p ε : EuclideanSpace ℝ (Fin nDRP)) :
    endogenousAffineOutput A₁ A₀ p ε = affineResponse A₁ A₀ p + ε := rfl

/-- Coordinatewise evaluation of `endogenousAffineOutput A₁ A₀ p ε` at index `j`. -/
@[simp, grind =]
lemma endogenousAffineOutput_apply (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p ε : EuclideanSpace ℝ (Fin nDRP)) (j : Fin nDRP) :
    (endogenousAffineOutput A₁ A₀ p ε).ofLp j =
      (A₁ᵀ *ᵥ p.ofLp) j + A₀.ofLp j + ε.ofLp j := by
  simp only [endogenousAffineOutput_def, WithLp.ofLp_add, affineResponse_ofLp, Pi.add_apply]

/-- With zero disturbance, `endogenousAffineOutput A₁ A₀ p 0` reduces to
`affineResponse A₁ A₀ p`. -/
@[simp, grind =]
lemma endogenousAffineOutput_zero_noise (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (A₀ p : EuclideanSpace ℝ (Fin nDRP)) :
    endogenousAffineOutput A₁ A₀ p 0 = affineResponse A₁ A₀ p :=
  add_zero _

/-- Local linear regression residual vector $e = y - A_1^{\mathsf{T}} x - A_0$ between an observed
endogenous response `y` and the affine prediction `affineResponse A₁ A₀ x` at covariate `x`. -/
def llrResidual (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (x y : EuclideanSpace ℝ (Fin nDRP)) : EuclideanSpace ℝ (Fin nDRP) :=
  y - affineResponse A₁ A₀ x

lemma llrResidual_def (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (x y : EuclideanSpace ℝ (Fin nDRP)) :
    llrResidual A₀ A₁ x y = y - affineResponse A₁ A₀ x := rfl

/-- Unwrapping `llrResidual A₀ A₁ x y` via `WithLp.ofLp`. -/
@[simp, grind =]
lemma llrResidual_ofLp (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (x y : EuclideanSpace ℝ (Fin nDRP)) :
    (llrResidual A₀ A₁ x y).ofLp = y.ofLp - (A₁ᵀ *ᵥ x.ofLp + A₀.ofLp) := rfl

/-- Coordinatewise evaluation of `llrResidual A₀ A₁ x y` at index `j`. -/
@[simp, grind =]
lemma llrResidual_apply (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (x y : EuclideanSpace ℝ (Fin nDRP)) (j : Fin nDRP) :
    llrResidual A₀ A₁ x y j = y.ofLp j - ((A₁ᵀ *ᵥ x.ofLp) j + A₀.ofLp j) := rfl

/-- The residual of a noiseless affine observation `affineResponse A₁ A₀ x` under `(A₀, A₁)` is
zero. -/
@[simp, grind =]
lemma llrResidual_affineResponse (A₀ : EuclideanSpace ℝ (Fin nDRP))
    (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) (x : EuclideanSpace ℝ (Fin nDRP)) :
    llrResidual A₀ A₁ x (affineResponse A₁ A₀ x) = 0 :=
  sub_self _

/-- Evaluating `llrResidual A₀ A₁ x` on `endogenousAffineOutput A₁ A₀ x ε` recovers the disturbance
vector `ε`. -/
@[simp, grind =]
lemma llrResidual_endogenousAffineOutput (A₀ : EuclideanSpace ℝ (Fin nDRP))
    (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) (x ε : EuclideanSpace ℝ (Fin nDRP)) :
    llrResidual A₀ A₁ x (endogenousAffineOutput A₁ A₀ x ε) = ε :=
  add_sub_cancel_left (affineResponse A₁ A₀ x) ε

/-- Adding the residual `llrResidual A₀ A₁ x y` to the affine prediction `affineResponse A₁ A₀ x`
recovers the observed response `y`. -/
lemma affineResponse_add_llrResidual (A₀ : EuclideanSpace ℝ (Fin nDRP))
    (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) (x y : EuclideanSpace ℝ (Fin nDRP)) :
    affineResponse A₁ A₀ x + llrResidual A₀ A₁ x y = y :=
  add_sub_cancel _ _

end AffineResponseAndResidual

/-! ### Multi-Output Least-Squares Objective and Bridge to `MultipleOLS` -/

section AugmentedDesignDefs

variable {κ : Type*} {nDRP : ℕ}

/-- Augmented regression design matrix `[1  X] : Matrix κ (Option (Fin nDRP)) ℝ` whose `none`
column is identically `1` (intercept) and whose `some m` column records the `m`-th covariate
`(x i).ofLp m`. -/
def augmentedDesign (x : κ → EuclideanSpace ℝ (Fin nDRP)) :
    Matrix κ (Option (Fin nDRP)) ℝ :=
  fun i col ↦ Option.elim col 1 (fun m ↦ (x i).ofLp m)

lemma augmentedDesign_def (x : κ → EuclideanSpace ℝ (Fin nDRP)) :
    augmentedDesign x = fun i col ↦ Option.elim col 1 (fun m ↦ (x i).ofLp m) := rfl

/-- The intercept (`none`) column of `augmentedDesign x` equals `1` at every sample index `i`. -/
@[simp, grind =]
lemma augmentedDesign_none (x : κ → EuclideanSpace ℝ (Fin nDRP)) (i : κ) :
    augmentedDesign x i none = 1 := rfl

/-- The `some m` column of `augmentedDesign x` equals `(x i).ofLp m` at sample index `i`. -/
@[simp, grind =]
lemma augmentedDesign_some (x : κ → EuclideanSpace ℝ (Fin nDRP)) (i : κ) (m : Fin nDRP) :
    augmentedDesign x i (some m) = (x i).ofLp m := rfl

/-- Evaluating `augmentedDesign x *ᵥ β` at sample `i` expands into intercept `β none` plus the dot
product of `(x i).ofLp` with the slope entries `fun m ↦ β (some m)`. -/
lemma augmentedDesign_mulVec_apply (x : κ → EuclideanSpace ℝ (Fin nDRP))
    (β : Option (Fin nDRP) → ℝ) (i : κ) :
    (augmentedDesign x *ᵥ β) i =
      β none + ∑ m : Fin nDRP, (x i).ofLp m * β (some m) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, augmentedDesign_none,
    augmentedDesign_some, one_mul]

/-- Column `j` of `(A₀, A₁)` packed into `Option (Fin nDRP) → ℝ` maps `augmentedDesign x` to the
`j`-th coordinate of `affineResponse A₁ A₀ (x i)`. -/
lemma augmentedDesign_mulVec_optionElim_eq_affineResponse (x : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (j : Fin nDRP) (i : κ) :
    (augmentedDesign x *ᵥ fun col ↦ Option.elim col (A₀.ofLp j) (fun m ↦ A₁ m j)) i =
      (affineResponse A₁ A₀ (x i)).ofLp j := by
  rw [augmentedDesign_mulVec_apply, affineResponse_apply_sum]
  simp only [Option.elim_none, Option.elim_some]
  have hcomm : (∑ m : Fin nDRP, (x i).ofLp m * A₁ m j) = ∑ m : Fin nDRP, A₁ m j * (x i).ofLp m :=
    Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [hcomm, add_comm]

/-- Explicit affine-independence criterion for full column rank of `augmentedDesign x`:
`Function.Injective (augmentedDesign x).mulVec` holds if and only if the only affine functional
vanishing at every sample point `x i` is identically zero. -/
theorem injective_augmentedDesign_mulVec_iff (x : κ → EuclideanSpace ℝ (Fin nDRP)) :
    Function.Injective (augmentedDesign x).mulVec ↔
      ∀ (c₀ : ℝ) (c : Fin nDRP → ℝ),
        (∀ i : κ, c₀ + ∑ m : Fin nDRP, (x i).ofLp m * c m = 0) → c₀ = 0 ∧ c = 0 := by
  refine ⟨fun hinj c₀ c hc ↦ ?_, fun haff u v huv ↦ ?_⟩
  · let β : Option (Fin nDRP) → ℝ := fun col ↦ Option.elim col c₀ c
    have hzero : augmentedDesign x *ᵥ β = augmentedDesign x *ᵥ 0 := by
      ext i
      rw [Matrix.mulVec_zero, Pi.zero_apply, augmentedDesign_mulVec_apply]
      exact hc i
    have hβ : β = 0 := hinj hzero
    refine ⟨congrFun hβ none, ?_⟩
    ext m
    exact congrFun hβ (some m)
  · have hc : ∀ i : κ,
        (u none - v none) + ∑ m : Fin nDRP, (x i).ofLp m * (u (some m) - v (some m)) = 0 :=
      fun i ↦ by
        have hi := congrFun huv i
        rw [augmentedDesign_mulVec_apply, augmentedDesign_mulVec_apply] at hi
        have hsub : (∑ m : Fin nDRP, (x i).ofLp m * (u (some m) - v (some m))) =
            (∑ m : Fin nDRP, (x i).ofLp m * u (some m)) -
              ∑ m : Fin nDRP, (x i).ofLp m * v (some m) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
    obtain ⟨hnone, hsome⟩ := haff (u none - v none) (fun m ↦ u (some m) - v (some m)) hc
    ext col
    cases col with
    | none => exact sub_eq_zero.mp hnone
    | some m => exact sub_eq_zero.mp (congrFun hsome m)

end AugmentedDesignDefs

section LLRObjectiveAndOLSBridge

variable {κ : Type*} [Fintype κ] {nDRP : ℕ}

/-- Multi-output local linear regression least-squares objective
$\sum_{i \in \kappa} \|y_i - A_1^{\mathsf{T}} x_i - A_0\|_2^2$ summing squared Euclidean residual
norms over all sample pairs `(x i, y i)`. -/
noncomputable def llrObjective (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) : ℝ :=
  ∑ i : κ, ‖llrResidual A₀ A₁ (x i) (y i)‖ ^ 2

lemma llrObjective_def (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    llrObjective x y A₀ A₁ = ∑ i : κ, ‖llrResidual A₀ A₁ (x i) (y i)‖ ^ 2 := rfl

/-- The local linear regression sum-of-squared Euclidean residuals objective is unconditionally
nonnegative. -/
theorem llrObjective_nonneg (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    0 ≤ llrObjective x y A₀ A₁ :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖llrResidual A₀ A₁ (x i) (y i)‖

/-- `llrObjective x y A₀ A₁` vanishes if and only if `y i = affineResponse A₁ A₀ (x i)` at every
sample index `i : κ`. -/
theorem llrObjective_eq_zero_iff (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    llrObjective x y A₀ A₁ = 0 ↔ ∀ i : κ, y i = affineResponse A₁ A₀ (x i) := by
  rw [llrObjective_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖llrResidual A₀ A₁ (x i) (y i)‖)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hnorm : ‖llrResidual A₀ A₁ (x i) (y i)‖ = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rw [llrResidual_def, h i, sub_self, norm_zero, sq, mul_zero]

/-- Global optimality predicate for multi-output local linear regression: `(A₀Hat, A₁Hat)` minimizes
`llrObjective x y` over all intercept vectors `A₀` and slope matrices `A₁`. -/
def IsLLRMinimizer (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) : Prop :=
  ∀ (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ),
    llrObjective x y A₀Hat A₁Hat ≤ llrObjective x y A₀ A₁

lemma isLLRMinimizer_def (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    IsLLRMinimizer x y A₀Hat A₁Hat =
      ∀ (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ),
        llrObjective x y A₀Hat A₁Hat ≤ llrObjective x y A₀ A₁ := rfl

@[simp, grind =]
lemma isLLRMinimizer_iff (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    IsLLRMinimizer x y A₀Hat A₁Hat ↔
      ∀ (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ),
        llrObjective x y A₀Hat A₁Hat ≤ llrObjective x y A₀ A₁ := Iff.rfl

/-- Any parameter pair `(A₀Hat, A₁Hat)` achieving zero sum-of-squares error is a global LLR
minimizer. -/
lemma isLLRMinimizer_of_llrObjective_eq_zero {x y : κ → EuclideanSpace ℝ (Fin nDRP)}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hZero : llrObjective x y A₀Hat A₁Hat = 0) :
    IsLLRMinimizer x y A₀Hat A₁Hat := by
  intro A₀ A₁
  rw [hZero]
  exact llrObjective_nonneg x y A₀ A₁

/-- Exact coordinatewise decomposition of the multi-output Euclidean $L^2$ objective into a sum of
`nDRP` scalar ordinary least-squares objectives over `augmentedDesign x`. -/
theorem llrObjective_eq_sum_olsObjective (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    llrObjective x y A₀ A₁ =
      ∑ j : Fin nDRP,
        ProbabilityTheory.olsObjective (augmentedDesign x) (fun i ↦ (y i).ofLp j)
          (fun col ↦ Option.elim col (A₀.ofLp j) (fun m ↦ A₁ m j)) := by
  rw [llrObjective_def]
  have hnorm : ∀ i : κ,
      ‖llrResidual A₀ A₁ (x i) (y i)‖ ^ 2 =
        ∑ j : Fin nDRP,
          ((y i).ofLp j -
            (augmentedDesign x *ᵥ
              fun col ↦ Option.elim col (A₀.ofLp j) (fun m ↦ A₁ m j)) i) ^ 2 := fun i ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, augmentedDesign_mulVec_optionElim_eq_affineResponse]
    rfl
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  rfl

/-- Coordinatewise separability of multi-output LLR optimality: `(A₀Hat, A₁Hat)` globally minimizes
`llrObjective x y` if and only if for each output coordinate `j : Fin nDRP`, its `j`-th parameter
column minimizes `ProbabilityTheory.olsObjective (augmentedDesign x) (fun i ↦ (y i).ofLp j)` on
`Set.univ`. -/
theorem isLLRMinimizer_iff_forall_isMinOn_olsObjective (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    IsLLRMinimizer x y A₀Hat A₁Hat ↔
      ∀ j : Fin nDRP,
        IsMinOn (ProbabilityTheory.olsObjective (augmentedDesign x) (fun i ↦ (y i).ofLp j))
          Set.univ (fun col ↦ Option.elim col (A₀Hat.ofLp j) (fun m ↦ A₁Hat m j)) := by
  refine ⟨fun hMin j₀ β _ ↦ ?_, fun hCoord A₀ A₁ ↦ ?_⟩
  · change ProbabilityTheory.olsObjective (augmentedDesign x) (fun i ↦ (y i).ofLp j₀)
        (fun col ↦ Option.elim col (A₀Hat.ofLp j₀) (fun m ↦ A₁Hat m j₀)) ≤
      ProbabilityTheory.olsObjective (augmentedDesign x) (fun i ↦ (y i).ofLp j₀) β
    let A₀' : EuclideanSpace ℝ (Fin nDRP) :=
      WithLp.toLp 2 (Function.update A₀Hat.ofLp j₀ (β none))
    let A₁' : Matrix (Fin nDRP) (Fin nDRP) ℝ :=
      fun m j ↦ if j = j₀ then β (some m) else A₁Hat m j
    have hle := hMin A₀' A₁'
    rw [llrObjective_eq_sum_olsObjective, llrObjective_eq_sum_olsObjective] at hle
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hle
    conv_rhs at hle => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest :
        (∑ j ∈ Finset.univ.erase j₀,
          ProbabilityTheory.olsObjective (augmentedDesign x) (fun i ↦ (y i).ofLp j)
            (fun col ↦ Option.elim col (A₀'.ofLp j) (fun m ↦ A₁' m j))) =
        ∑ j ∈ Finset.univ.erase j₀,
          ProbabilityTheory.olsObjective (augmentedDesign x) (fun i ↦ (y i).ofLp j)
            (fun col ↦ Option.elim col (A₀Hat.ofLp j) (fun m ↦ A₁Hat m j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      congr 1
      ext col
      cases col with
      | none =>
        simp only [Option.elim_none, A₀', Function.update_of_ne hjne]
      | some m =>
        dsimp only [Option.elim_some, A₁']
        split_ifs with h
        · exact absurd h hjne
        · rfl
    have hj₀ : (fun col ↦ Option.elim col (A₀'.ofLp j₀) (fun m ↦ A₁' m j₀)) = β := by
      ext col
      cases col with
      | none =>
        simp only [Option.elim_none, A₀', Function.update_self]
      | some m =>
        simp only [Option.elim_some, A₁', ↓reduceIte]
    rw [hrest, hj₀] at hle
    linarith
  · rw [llrObjective_eq_sum_olsObjective, llrObjective_eq_sum_olsObjective]
    exact Finset.sum_le_sum fun j _ ↦ hCoord j (Set.mem_univ _)

/-- Closed-form multi-output ordinary least-squares intercept estimator $\widehat{A}_0$ obtained
from the `none` coordinate of `ProbabilityTheory.multipleOlsEstimate (augmentedDesign x)` on each
output channel `j : Fin nDRP`. -/
noncomputable def llrEstimateIntercept (x y : κ → EuclideanSpace ℝ (Fin nDRP)) :
    EuclideanSpace ℝ (Fin nDRP) :=
  WithLp.toLp 2 (fun j ↦
    ProbabilityTheory.multipleOlsEstimate (augmentedDesign x) (fun i ↦ (y i).ofLp j) none)

lemma llrEstimateIntercept_def (x y : κ → EuclideanSpace ℝ (Fin nDRP)) :
    llrEstimateIntercept x y =
      WithLp.toLp 2 (fun j ↦
        ProbabilityTheory.multipleOlsEstimate (augmentedDesign x) (fun i ↦ (y i).ofLp j) none) :=
  rfl

@[simp, grind =]
lemma llrEstimateIntercept_apply (x y : κ → EuclideanSpace ℝ (Fin nDRP)) (j : Fin nDRP) :
    (llrEstimateIntercept x y).ofLp j =
      ProbabilityTheory.multipleOlsEstimate (augmentedDesign x) (fun i ↦ (y i).ofLp j) none := rfl

/-- Closed-form multi-output ordinary least-squares slope matrix estimator $\widehat{A}_1$ obtained
from the `some m` coordinates of `ProbabilityTheory.multipleOlsEstimate (augmentedDesign x)` on each
output channel `j : Fin nDRP`. -/
noncomputable def llrEstimateSlope (x y : κ → EuclideanSpace ℝ (Fin nDRP)) :
    Matrix (Fin nDRP) (Fin nDRP) ℝ :=
  fun m j ↦
    ProbabilityTheory.multipleOlsEstimate (augmentedDesign x) (fun i ↦ (y i).ofLp j) (some m)

lemma llrEstimateSlope_def (x y : κ → EuclideanSpace ℝ (Fin nDRP)) :
    llrEstimateSlope x y =
      fun m j ↦
        ProbabilityTheory.multipleOlsEstimate (augmentedDesign x) (fun i ↦ (y i).ofLp j)
          (some m) := rfl

@[simp, grind =]
lemma llrEstimateSlope_apply (x y : κ → EuclideanSpace ℝ (Fin nDRP)) (m j : Fin nDRP) :
    llrEstimateSlope x y m j =
      ProbabilityTheory.multipleOlsEstimate (augmentedDesign x) (fun i ↦ (y i).ofLp j)
        (some m) := rfl

private lemma optionElim_llrEstimate_eq_multipleOlsEstimate (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (j : Fin nDRP) :
    (fun col ↦
      Option.elim col ((llrEstimateIntercept x y).ofLp j) (fun m ↦ llrEstimateSlope x y m j)) =
      ProbabilityTheory.multipleOlsEstimate (augmentedDesign x) (fun i ↦ (y i).ofLp j) := by
  ext col
  cases col <;> rfl

/-- Unconditional normal-equations characterization of multi-output LLR minimizers:
`IsLLRMinimizer x y A₀Hat A₁Hat` holds if and only if for every output coordinate `j : Fin nDRP`,
the sample residuals sum to zero and are orthogonal to each covariate coordinate `m : Fin nDRP`. -/
theorem isLLRMinimizer_iff_normalEq (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    IsLLRMinimizer x y A₀Hat A₁Hat ↔
      ∀ j : Fin nDRP,
        (∑ i : κ, (llrResidual A₀Hat A₁Hat (x i) (y i)).ofLp j = 0) ∧
          (∀ m : Fin nDRP,
            ∑ i : κ, (x i).ofLp m * (llrResidual A₀Hat A₁Hat (x i) (y i)).ofLp j = 0) := by
  rw [isLLRMinimizer_iff_forall_isMinOn_olsObjective]
  refine forall_congr' fun j ↦ ?_
  set X := augmentedDesign x
  set yj : κ → ℝ := fun i ↦ (y i).ofLp j
  set βj : Option (Fin nDRP) → ℝ := fun col ↦ Option.elim col (A₀Hat.ofLp j) (fun m ↦ A₁Hat m j)
  rw [ProbabilityTheory.isMinOn_olsObjective_iff_normalEq X yj βj]
  have hres : yj - X *ᵥ βj = fun i ↦ (llrResidual A₀Hat A₁Hat (x i) (y i)).ofLp j := by
    ext i
    rw [Pi.sub_apply, augmentedDesign_mulVec_optionElim_eq_affineResponse]
    rfl
  have hgram_iff :
      ProbabilityTheory.gramMatrix X *ᵥ βj = Xᵀ *ᵥ yj ↔ Xᵀ *ᵥ (yj - X *ᵥ βj) = 0 := by
    rw [ProbabilityTheory.gramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
      sub_eq_zero, eq_comm]
  rw [hgram_iff, hres, funext_iff, Option.forall]
  refine and_congr ?_ (forall_congr' fun m ↦ ?_)
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, X, augmentedDesign_none, one_mul,
      Pi.zero_apply]
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, X, augmentedDesign_some,
      Pi.zero_apply]

/-- Unconditional residual-sum vanishing: at every global LLR minimizer `(A₀Hat, A₁Hat)` (with no
rank assumption on the covariates `x`), the vector sum of sample residuals vanishes in
`EuclideanSpace ℝ (Fin nDRP)`. -/
theorem sum_llrResidual_eq_zero_of_isLLRMinimizer {x y : κ → EuclideanSpace ℝ (Fin nDRP)}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin : IsLLRMinimizer x y A₀Hat A₁Hat) :
    ∑ i : κ, llrResidual A₀Hat A₁Hat (x i) (y i) = 0 := by
  apply WithLp.ofLp_injective 2
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply]
  exact ((isLLRMinimizer_iff_normalEq x y A₀Hat A₁Hat).mp hMin j).1

/-- Unconditional covariate-residual orthogonality: at every global LLR minimizer `(A₀Hat, A₁Hat)`,
each covariate coordinate `(x i).ofLp m` is empirical-sample orthogonal to every residual coordinate
`(llrResidual A₀Hat A₁Hat (x i) (y i)).ofLp j`. -/
theorem sum_mul_llrResidual_eq_zero_of_isLLRMinimizer {x y : κ → EuclideanSpace ℝ (Fin nDRP)}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin : IsLLRMinimizer x y A₀Hat A₁Hat) (m j : Fin nDRP) :
    ∑ i : κ, (x i).ofLp m * (llrResidual A₀Hat A₁Hat (x i) (y i)).ofLp j = 0 :=
  ((isLLRMinimizer_iff_normalEq x y A₀Hat A₁Hat).mp hMin j).2 m

/-- Under full column rank of `augmentedDesign x`, the closed-form OLS pair
`(llrEstimateIntercept x y, llrEstimateSlope x y)` globally minimizes `llrObjective x y`. -/
theorem isLLRMinimizer_llrEstimate {x : κ → EuclideanSpace ℝ (Fin nDRP)}
    (hRank : Function.Injective (augmentedDesign x).mulVec)
    (y : κ → EuclideanSpace ℝ (Fin nDRP)) :
    IsLLRMinimizer x y (llrEstimateIntercept x y) (llrEstimateSlope x y) := by
  have hUnit : IsUnit (ProbabilityTheory.gramMatrix (augmentedDesign x)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective (augmentedDesign x)).mpr hRank
  rw [isLLRMinimizer_iff_forall_isMinOn_olsObjective]
  intro j β _
  rw [optionElim_llrEstimate_eq_multipleOlsEstimate]
  exact ProbabilityTheory.olsObjective_multipleOlsEstimate_le hUnit (fun i ↦ (y i).ofLp j) β

/-- Full-rank existence and strict uniqueness of multi-output LLR minimizers: when
`(augmentedDesign x).mulVec` is injective, `(A₀Hat, A₁Hat)` satisfies `IsLLRMinimizer x y` if and
only if `A₀Hat = llrEstimateIntercept x y` and `A₁Hat = llrEstimateSlope x y`. -/
theorem isLLRMinimizer_iff_eq_llrEstimate {x : κ → EuclideanSpace ℝ (Fin nDRP)}
    (hRank : Function.Injective (augmentedDesign x).mulVec)
    (y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    IsLLRMinimizer x y A₀Hat A₁Hat ↔
      A₀Hat = llrEstimateIntercept x y ∧ A₁Hat = llrEstimateSlope x y := by
  have hUnit : IsUnit (ProbabilityTheory.gramMatrix (augmentedDesign x)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective (augmentedDesign x)).mpr hRank
  rw [isLLRMinimizer_iff_forall_isMinOn_olsObjective]
  refine ⟨fun h ↦ ?_, fun ⟨hA₀, hA₁⟩ j ↦ ?_⟩
  · have hcol : ∀ j : Fin nDRP,
        (fun col ↦ Option.elim col (A₀Hat.ofLp j) (fun m ↦ A₁Hat m j)) =
          ProbabilityTheory.multipleOlsEstimate (augmentedDesign x) (fun i ↦ (y i).ofLp j) :=
      fun j ↦ (ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hUnit
        (fun i ↦ (y i).ofLp j) _).mp (h j)
    refine ⟨?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      ext j
      exact congrFun (hcol j) none
    · ext m j
      exact congrFun (hcol j) (some m)
  · subst hA₀ hA₁
    rw [optionElim_llrEstimate_eq_multipleOlsEstimate,
      ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hUnit]

/-- Exact noiseless intercept recovery: under full column rank of `augmentedDesign x`, fitting
`llrEstimateIntercept` to noiseless affine outputs `fun i ↦ affineResponse A₁ A₀ (x i)` recovers
`A₀` exactly. -/
theorem llrEstimateIntercept_affineResponse {x : κ → EuclideanSpace ℝ (Fin nDRP)}
    (hRank : Function.Injective (augmentedDesign x).mulVec)
    (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) (A₀ : EuclideanSpace ℝ (Fin nDRP)) :
    llrEstimateIntercept x (fun i ↦ affineResponse A₁ A₀ (x i)) = A₀ := by
  have hUnit : IsUnit (ProbabilityTheory.gramMatrix (augmentedDesign x)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective (augmentedDesign x)).mpr hRank
  apply WithLp.ofLp_injective 2
  ext j
  rw [llrEstimateIntercept_apply]
  have hy : (fun i ↦ (affineResponse A₁ A₀ (x i)).ofLp j) =
      augmentedDesign x *ᵥ fun col ↦ Option.elim col (A₀.ofLp j) (fun m ↦ A₁ m j) := by
    ext i
    exact (augmentedDesign_mulVec_optionElim_eq_affineResponse x A₀ A₁ j i).symm
  rw [hy, ProbabilityTheory.multipleOlsEstimate_mulVec hUnit]
  rfl

/-- Exact noiseless slope recovery: under full column rank of `augmentedDesign x`, fitting
`llrEstimateSlope` to noiseless affine outputs `fun i ↦ affineResponse A₁ A₀ (x i)` recovers `A₁`
exactly. -/
theorem llrEstimateSlope_affineResponse {x : κ → EuclideanSpace ℝ (Fin nDRP)}
    (hRank : Function.Injective (augmentedDesign x).mulVec)
    (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) (A₀ : EuclideanSpace ℝ (Fin nDRP)) :
    llrEstimateSlope x (fun i ↦ affineResponse A₁ A₀ (x i)) = A₁ := by
  have hUnit : IsUnit (ProbabilityTheory.gramMatrix (augmentedDesign x)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective (augmentedDesign x)).mpr hRank
  ext m j
  rw [llrEstimateSlope_apply]
  have hy : (fun i ↦ (affineResponse A₁ A₀ (x i)).ofLp j) =
      augmentedDesign x *ᵥ fun col ↦ Option.elim col (A₀.ofLp j) (fun m ↦ A₁ m j) := by
    ext i
    exact (augmentedDesign_mulVec_optionElim_eq_affineResponse x A₀ A₁ j i).symm
  rw [hy, ProbabilityTheory.multipleOlsEstimate_mulVec hUnit]
  rfl

/-- On noiseless affine observations under full column rank of `augmentedDesign x`, the fitted OLS
parameters achieve zero least-squares objective value. -/
theorem llrObjective_llrEstimate_affineResponse_eq_zero {x : κ → EuclideanSpace ℝ (Fin nDRP)}
    (hRank : Function.Injective (augmentedDesign x).mulVec)
    (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) (A₀ : EuclideanSpace ℝ (Fin nDRP)) :
    llrObjective x (fun i ↦ affineResponse A₁ A₀ (x i))
      (llrEstimateIntercept x (fun i ↦ affineResponse A₁ A₀ (x i)))
      (llrEstimateSlope x (fun i ↦ affineResponse A₁ A₀ (x i))) = 0 := by
  rw [llrEstimateIntercept_affineResponse hRank A₁ A₀,
    llrEstimateSlope_affineResponse hRank A₁ A₀, llrObjective_eq_zero_iff]
  intro i
  rfl

/-- Linear-noise decomposition of `llrEstimateIntercept` on additive-noise endogenous observations
`fun i ↦ endogenousAffineOutput A₁ A₀ (x i) (ε i)`. -/
theorem llrEstimateIntercept_endogenousAffineOutput {x : κ → EuclideanSpace ℝ (Fin nDRP)}
    (hRank : Function.Injective (augmentedDesign x).mulVec)
    (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) (A₀ : EuclideanSpace ℝ (Fin nDRP))
    (ε : κ → EuclideanSpace ℝ (Fin nDRP)) :
    llrEstimateIntercept x (fun i ↦ endogenousAffineOutput A₁ A₀ (x i) (ε i)) =
      A₀ + llrEstimateIntercept x ε := by
  have hUnit : IsUnit (ProbabilityTheory.gramMatrix (augmentedDesign x)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective (augmentedDesign x)).mpr hRank
  apply WithLp.ofLp_injective 2
  ext j
  rw [llrEstimateIntercept_apply, WithLp.ofLp_add, Pi.add_apply, llrEstimateIntercept_apply]
  have hy : (fun i ↦ (endogenousAffineOutput A₁ A₀ (x i) (ε i)).ofLp j) =
      (augmentedDesign x *ᵥ fun col ↦ Option.elim col (A₀.ofLp j) (fun m ↦ A₁ m j)) +
        fun i ↦ (ε i).ofLp j := by
    ext i
    rw [Pi.add_apply, augmentedDesign_mulVec_optionElim_eq_affineResponse]
    rfl
  rw [hy, ProbabilityTheory.multipleOlsEstimate_mulVec_add hUnit, Pi.add_apply, Option.elim_none]

/-- Linear-noise decomposition of `llrEstimateSlope` on additive-noise endogenous observations
`fun i ↦ endogenousAffineOutput A₁ A₀ (x i) (ε i)`. -/
theorem llrEstimateSlope_endogenousAffineOutput {x : κ → EuclideanSpace ℝ (Fin nDRP)}
    (hRank : Function.Injective (augmentedDesign x).mulVec)
    (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) (A₀ : EuclideanSpace ℝ (Fin nDRP))
    (ε : κ → EuclideanSpace ℝ (Fin nDRP)) :
    llrEstimateSlope x (fun i ↦ endogenousAffineOutput A₁ A₀ (x i) (ε i)) =
      A₁ + llrEstimateSlope x ε := by
  have hUnit : IsUnit (ProbabilityTheory.gramMatrix (augmentedDesign x)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective (augmentedDesign x)).mpr hRank
  ext m j
  rw [llrEstimateSlope_apply, Matrix.add_apply, llrEstimateSlope_apply]
  have hy : (fun i ↦ (endogenousAffineOutput A₁ A₀ (x i) (ε i)).ofLp j) =
      (augmentedDesign x *ᵥ fun col ↦ Option.elim col (A₀.ofLp j) (fun m ↦ A₁ m j)) +
        fun i ↦ (ε i).ofLp j := by
    ext i
    rw [Pi.add_apply, augmentedDesign_mulVec_optionElim_eq_affineResponse]
    rfl
  rw [hy, ProbabilityTheory.multipleOlsEstimate_mulVec_add hUnit, Pi.add_apply, Option.elim_some]

end LLRObjectiveAndOLSBridge

/-! ### Empirical Residual Distribution and Local Linear Regression Surrogate -/

section EmpiricalResidualAndSurrogate

variable {κ : Type*} {nDRP : ℕ}

/-- Sample residual family $e^{k, i} = y_i - \widehat{A}_1^{\mathsf{T}} x_i - \widehat{A}_0$
indexed by `i : κ` for fitted local linear regression parameters `(A₀Hat, A₁Hat)`. -/
def llrSampleResiduals (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (i : κ) : EuclideanSpace ℝ (Fin nDRP) :=
  llrResidual A₀Hat A₁Hat (x i) (y i)

lemma llrSampleResiduals_def (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    llrSampleResiduals x y A₀Hat A₁Hat = fun i ↦ llrResidual A₀Hat A₁Hat (x i) (y i) := rfl

@[simp, grind =]
lemma llrSampleResiduals_apply (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (i : κ) :
    llrSampleResiduals x y A₀Hat A₁Hat i = llrResidual A₀Hat A₁Hat (x i) (y i) := rfl

/-- Random local linear regression trust-region surrogate
$m_k(p + s, \varepsilon) = \widehat{A}_1^{\mathsf{T}} (p + s) + \widehat{A}_0 + \varepsilon$ on
`EuclideanSpace ℝ (Fin nDRP)`. -/
def llrSurrogate (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (p s ε : EuclideanSpace ℝ (Fin nDRP)) :
    EuclideanSpace ℝ (Fin nDRP) :=
  affineResponse A₁Hat A₀Hat (p + s) + ε

lemma llrSurrogate_def (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (p s ε : EuclideanSpace ℝ (Fin nDRP)) :
    llrSurrogate A₀Hat A₁Hat p s ε = affineResponse A₁Hat A₀Hat (p + s) + ε := rfl

@[simp, grind =]
lemma llrSurrogate_apply (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (p s ε : EuclideanSpace ℝ (Fin nDRP))
    (j : Fin nDRP) :
    (llrSurrogate A₀Hat A₁Hat p s ε).ofLp j =
      (A₁Hatᵀ *ᵥ (p + s).ofLp) j + A₀Hat.ofLp j + ε.ofLp j := by
  simp only [llrSurrogate_def, WithLp.ofLp_add, affineResponse_ofLp, Pi.add_apply]

@[simp, grind =]
lemma llrSurrogate_zero_noise (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (p s : EuclideanSpace ℝ (Fin nDRP)) :
    llrSurrogate A₀Hat A₁Hat p s 0 = affineResponse A₁Hat A₀Hat (p + s) :=
  add_zero _

@[simp, grind =]
lemma llrSurrogate_zero_step (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (p ε : EuclideanSpace ℝ (Fin nDRP)) :
    llrSurrogate A₀Hat A₁Hat p 0 ε = endogenousAffineOutput A₁Hat A₀Hat p ε := by
  rw [llrSurrogate_def, add_zero, endogenousAffineOutput_def]

/-- Expansion of `llrSurrogate` around the trust-region center `p`:
$m_k(p + s, \varepsilon) = \psi_{\widehat{A}}(p) + \widehat{A}_1^{\mathsf{T}} s + \varepsilon$. -/
theorem llrSurrogate_eq_center_add_step (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (p s ε : EuclideanSpace ℝ (Fin nDRP)) :
    llrSurrogate A₀Hat A₁Hat p s ε =
      affineResponse A₁Hat A₀Hat p + WithLp.toLp 2 (A₁Hatᵀ *ᵥ s.ofLp) + ε := by
  rw [llrSurrogate_def, ← affineResponse_add_sub A₁Hat A₀Hat p s, add_sub_cancel]

section EmpiricalMeasureIntegration

variable [Fintype κ] [Nonempty κ]

/-- Empirical residual probability measure
$\frac{1}{|\kappa|} \sum_{i \in \kappa} \delta_{e^{k, i}}$ on `EuclideanSpace ℝ (Fin nDRP)` formed
from the fitted sample residuals `llrSampleResiduals x y A₀Hat A₁Hat` for a nonempty sample `κ`. -/
noncomputable def llrEmpiricalMeasure (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    Measure (EuclideanSpace ℝ (Fin nDRP)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype
    (llrSampleResiduals x y A₀Hat A₁Hat) :
      Measure (EuclideanSpace ℝ (Fin nDRP)))

lemma llrEmpiricalMeasure_def (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    llrEmpiricalMeasure x y A₀Hat A₁Hat =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (llrSampleResiduals x y A₀Hat A₁Hat) :
          Measure (EuclideanSpace ℝ (Fin nDRP))) := rfl

/-- Explicit normalized Dirac-sum representation of `llrEmpiricalMeasure`. -/
lemma llrEmpiricalMeasure_eq_sum_dirac (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    llrEmpiricalMeasure x y A₀Hat A₁Hat =
      ∑ i : κ, ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ •
        Measure.dirac (llrResidual A₀Hat A₁Hat (x i) (y i)) :=
  TauCeti.Probability.empiricalMeasureOfFintype_toMeasure (llrSampleResiduals x y A₀Hat A₁Hat)

/-- For any nonempty sample index type `κ`, `llrEmpiricalMeasure x y A₀Hat A₁Hat` is a probability
measure on `EuclideanSpace ℝ (Fin nDRP)`. -/
instance isProbabilityMeasure_llrEmpiricalMeasure
    (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    IsProbabilityMeasure (llrEmpiricalMeasure x y A₀Hat A₁Hat) := by
  rw [llrEmpiricalMeasure_def]
  infer_instance

/-- For any nonempty sample `κ`, Bochner integration of any Banach-space-valued function against
`llrEmpiricalMeasure` equals the sample average over the residuals
`llrResidual A₀Hat A₁Hat (x i) (y i)`. -/
theorem integral_llrEmpiricalMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (f : EuclideanSpace ℝ (Fin nDRP) → E) :
    ∫ ε, f ε ∂(llrEmpiricalMeasure x y A₀Hat A₁Hat) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i : κ, f (llrResidual A₀Hat A₁Hat (x i) (y i)) := by
  rw [llrEmpiricalMeasure_def, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  rfl

/-- Unconditional zero-mean empirical residual vector theorem: for a nonempty sample `κ` and any
global LLR minimizer `(A₀Hat, A₁Hat)` (without any rank condition on `x`), the expectation of the
residual random vector under `llrEmpiricalMeasure x y A₀Hat A₁Hat` is zero in
`EuclideanSpace ℝ (Fin nDRP)`. -/
theorem integral_id_llrEmpiricalMeasure_eq_zero
    {x y : κ → EuclideanSpace ℝ (Fin nDRP)}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin : IsLLRMinimizer x y A₀Hat A₁Hat) :
    ∫ ε, ε ∂(llrEmpiricalMeasure x y A₀Hat A₁Hat) = 0 := by
  rw [integral_llrEmpiricalMeasure, sum_llrResidual_eq_zero_of_isLLRMinimizer hMin, smul_zero]

/-- Coordinatewise zero-mean empirical residual theorem: for a nonempty sample `κ`, every global
LLR minimizer `(A₀Hat, A₁Hat)`, and output coordinate `j : Fin nDRP`, the empirical expectation of
`ε.ofLp j` under `llrEmpiricalMeasure x y A₀Hat A₁Hat` vanishes. -/
theorem integral_coord_llrEmpiricalMeasure_eq_zero
    {x y : κ → EuclideanSpace ℝ (Fin nDRP)}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin : IsLLRMinimizer x y A₀Hat A₁Hat) (j : Fin nDRP) :
    ∫ ε, ε.ofLp j ∂(llrEmpiricalMeasure x y A₀Hat A₁Hat) = 0 := by
  rw [integral_llrEmpiricalMeasure,
    ((isLLRMinimizer_iff_normalEq x y A₀Hat A₁Hat).mp hMin j).1, smul_zero]

/-- Closed-form empirical expectation of the local linear regression surrogate: for a nonempty
sample `κ` and any LLR minimizer `(A₀Hat, A₁Hat)`, the expectation of
`llrSurrogate A₀Hat A₁Hat p s ε` under `llrEmpiricalMeasure x y A₀Hat A₁Hat` equals the
deterministic affine prediction `affineResponse A₁Hat A₀Hat (p + s)`. -/
theorem integral_llrSurrogate_llrEmpiricalMeasure
    {x y : κ → EuclideanSpace ℝ (Fin nDRP)} {A₀Hat : EuclideanSpace ℝ (Fin nDRP)}
    {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin : IsLLRMinimizer x y A₀Hat A₁Hat) (p s : EuclideanSpace ℝ (Fin nDRP)) :
    ∫ ε, llrSurrogate A₀Hat A₁Hat p s ε ∂(llrEmpiricalMeasure x y A₀Hat A₁Hat) =
      affineResponse A₁Hat A₀Hat (p + s) := by
  have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [integral_llrEmpiricalMeasure]
  simp_rw [llrSurrogate_def]
  rw [Finset.sum_add_distrib, sum_llrResidual_eq_zero_of_isLLRMinimizer hMin, add_zero,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- Continuous-linear-map expectation identity for `llrSurrogate`: for any continuous linear map
`L : EuclideanSpace ℝ (Fin nDRP) →L[ℝ] E`, a nonempty sample `κ`, and any LLR minimizer
`(A₀Hat, A₁Hat)`, the empirical expectation of `L (llrSurrogate A₀Hat A₁Hat p s ε)` equals
`L (affineResponse A₁Hat A₀Hat (p + s))`. -/
theorem integral_clm_llrSurrogate_llrEmpiricalMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x y : κ → EuclideanSpace ℝ (Fin nDRP)} {A₀Hat : EuclideanSpace ℝ (Fin nDRP)}
    {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin : IsLLRMinimizer x y A₀Hat A₁Hat)
    (L : EuclideanSpace ℝ (Fin nDRP) →L[ℝ] E) (p s : EuclideanSpace ℝ (Fin nDRP)) :
    ∫ ε, L (llrSurrogate A₀Hat A₁Hat p s ε) ∂(llrEmpiricalMeasure x y A₀Hat A₁Hat) =
      L (affineResponse A₁Hat A₀Hat (p + s)) := by
  have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [integral_llrEmpiricalMeasure, ← map_sum, ← L.map_smul]
  congr 1
  simp_rw [llrSurrogate_def]
  rw [Finset.sum_add_distrib, sum_llrResidual_eq_zero_of_isLLRMinimizer hMin, add_zero,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- Inner-product empirical expectation of `llrSurrogate`: for a nonempty sample `κ`, any LLR
minimizer `(A₀Hat, A₁Hat)`, and any price/weight vector `π : EuclideanSpace ℝ (Fin nDRP)`,
$\mathbb{E}_{\varepsilon^k}[\langle m_k(p + s, \varepsilon^k), \pi \rangle] =
  \langle \psi_{\widehat{A}}(p + s), \pi \rangle$. -/
theorem integral_inner_llrSurrogate_llrEmpiricalMeasure
    {x y : κ → EuclideanSpace ℝ (Fin nDRP)} {A₀Hat : EuclideanSpace ℝ (Fin nDRP)}
    {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin : IsLLRMinimizer x y A₀Hat A₁Hat)
    (π p s : EuclideanSpace ℝ (Fin nDRP)) :
    ∫ ε, inner ℝ (llrSurrogate A₀Hat A₁Hat p s ε) π ∂(llrEmpiricalMeasure x y A₀Hat A₁Hat) =
      inner ℝ (affineResponse A₁Hat A₀Hat (p + s)) π := by
  have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum0 :
      (∑ i : κ, inner ℝ (llrResidual A₀Hat A₁Hat (x i) (y i)) π) = 0 := by
    rw [← sum_inner, sum_llrResidual_eq_zero_of_isLLRMinimizer hMin, inner_zero_left]
  rw [integral_llrEmpiricalMeasure]
  simp_rw [llrSurrogate_def, inner_add_left]
  rw [Finset.sum_add_distrib, hsum0, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Coordinatewise demand-response offer-cost expectation under `llrEmpiricalMeasure`: for a
nonempty sample `κ`, any LLR minimizer `(A₀Hat, A₁Hat)`, and offer prices `π : Fin nDRP → ℝ`, the
empirical expected DRP cost $\mathbb{E}[\sum_j m_{j, k}(p + s, \varepsilon^k) \pi_j]$ equals
$\sum_j (\psi_{\widehat{A}}(p + s))_j \pi_j$. -/
theorem integral_sum_mul_llrSurrogate_llrEmpiricalMeasure
    {x y : κ → EuclideanSpace ℝ (Fin nDRP)} {A₀Hat : EuclideanSpace ℝ (Fin nDRP)}
    {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin : IsLLRMinimizer x y A₀Hat A₁Hat)
    (π : Fin nDRP → ℝ) (p s : EuclideanSpace ℝ (Fin nDRP)) :
    ∫ ε, (∑ j : Fin nDRP, (llrSurrogate A₀Hat A₁Hat p s ε).ofLp j * π j)
        ∂(llrEmpiricalMeasure x y A₀Hat A₁Hat) =
      ∑ j : Fin nDRP, (affineResponse A₁Hat A₀Hat (p + s)).ofLp j * π j := by
  let πLp : EuclideanSpace ℝ (Fin nDRP) := WithLp.toLp 2 π
  have hinner : ∀ v : EuclideanSpace ℝ (Fin nDRP),
      (∑ j : Fin nDRP, v.ofLp j * π j) = inner ℝ v πLp := fun v ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, πLp, mul_comm]
  simp_rw [hinner]
  exact integral_inner_llrSurrogate_llrEmpiricalMeasure hMin πLp p s

/-- For a nonempty sample `κ`, the empirical second moment of the residual distribution equals
the normalized least-squares objective
`((Fintype.card κ : ℕ) : ℝ)⁻¹ * llrObjective x y A₀Hat A₁Hat`. -/
theorem integral_norm_sq_llrEmpiricalMeasure
    (x y : κ → EuclideanSpace ℝ (Fin nDRP))
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) :
    ∫ ε, ‖ε‖ ^ 2 ∂(llrEmpiricalMeasure x y A₀Hat A₁Hat) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * llrObjective x y A₀Hat A₁Hat := by
  rw [integral_llrEmpiricalMeasure, smul_eq_mul, llrObjective_def]

/-- Bias-variance second-moment decomposition of `llrSurrogate` under `llrEmpiricalMeasure`: for a
nonempty sample `κ` and any LLR minimizer `(A₀Hat, A₁Hat)`,
$\mathbb{E}_{\varepsilon^k}[\|m_k(p + s, \varepsilon^k)\|_2^2] =
  \|\psi_{\widehat{A}}(p + s)\|_2^2 +
  \frac{1}{|\kappa|} \mathcal{L}(x, y; \widehat{A}_0, \widehat{A}_1)$. -/
theorem integral_norm_sq_llrSurrogate_llrEmpiricalMeasure
    {x y : κ → EuclideanSpace ℝ (Fin nDRP)} {A₀Hat : EuclideanSpace ℝ (Fin nDRP)}
    {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin : IsLLRMinimizer x y A₀Hat A₁Hat) (p s : EuclideanSpace ℝ (Fin nDRP)) :
    ∫ ε, ‖llrSurrogate A₀Hat A₁Hat p s ε‖ ^ 2 ∂(llrEmpiricalMeasure x y A₀Hat A₁Hat) =
      ‖affineResponse A₁Hat A₀Hat (p + s)‖ ^ 2 +
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ * llrObjective x y A₀Hat A₁Hat := by
  have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set μ := affineResponse A₁Hat A₀Hat (p + s)
  rw [integral_llrEmpiricalMeasure]
  have hexpand : ∀ i : κ,
      ‖llrSurrogate A₀Hat A₁Hat p s (llrResidual A₀Hat A₁Hat (x i) (y i))‖ ^ 2 =
        (‖μ‖ ^ 2 + 2 * inner ℝ μ (llrResidual A₀Hat A₁Hat (x i) (y i))) +
          ‖llrResidual A₀Hat A₁Hat (x i) (y i)‖ ^ 2 := fun i ↦ by
    rw [llrSurrogate_def, norm_add_sq_real]
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum,
    sum_llrResidual_eq_zero_of_isLLRMinimizer hMin, inner_zero_right, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [smul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul, ← llrObjective_def]

end EmpiricalMeasureIntegration

end EmpiricalResidualAndSurrogate

/-! ### Concrete Non-Degenerate Full-Rank Two-DRP Witnesses -/

section ConcreteLLRWitnesses

/-- Concrete non-degenerate `nDRP = 2`, `κ = Fin 3` full-rank witness: the affinely independent
covariate triple `(0, 0), (1, 0), (0, 1)` satisfies `Function.Injective (augmentedDesign x).mulVec`,
recovers non-symmetric coupled parameters `A₀ = (2, -1)` and `A₁ = [[3, -2], [1, 4]]` exactly on
noiseless responses, and decomposes additive disturbances linearly. -/
theorem llr_fin_three_two_full_rank_witness :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let A₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, -2], ![1, 4]]
    let y : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ affineResponse A₁ A₀ (x i)
    let ε : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 2], WithLp.toLp 2 ![0, -2]]
    let yNoisy : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ endogenousAffineOutput A₁ A₀ (x i) (ε i)
    Function.Injective (augmentedDesign x).mulVec ∧
      llrEstimateIntercept x y = A₀ ∧
      llrEstimateSlope x y = A₁ ∧
      llrObjective x y A₀ A₁ = 0 ∧
      (∀ A₀' A₁', IsLLRMinimizer x y A₀' A₁' ↔ A₀' = A₀ ∧ A₁' = A₁) ∧
      llrEstimateIntercept x yNoisy = A₀ + llrEstimateIntercept x ε ∧
      llrEstimateSlope x yNoisy = A₁ + llrEstimateSlope x ε := by
  intro x A₀ A₁ y ε yNoisy
  have hRank : Function.Injective (augmentedDesign x).mulVec := by
    rw [injective_augmentedDesign_mulVec_iff]
    intro c₀ c hc
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    rw [Fin.sum_univ_two] at h0 h1 h2
    change c₀ + (0 * c 0 + 0 * c 1) = 0 at h0
    change c₀ + (1 * c 0 + 0 * c 1) = 0 at h1
    change c₀ + (0 * c 0 + 1 * c 1) = 0 at h2
    refine ⟨by linarith, ?_⟩
    ext m
    fin_cases m
    · change c 0 = 0
      linarith
    · change c 1 = 0
      linarith
  have hInt : llrEstimateIntercept x y = A₀ := llrEstimateIntercept_affineResponse hRank A₁ A₀
  have hSlope : llrEstimateSlope x y = A₁ := llrEstimateSlope_affineResponse hRank A₁ A₀
  have hObj : llrObjective x y A₀ A₁ = 0 := by
    rw [← hInt, ← hSlope]
    exact llrObjective_llrEstimate_affineResponse_eq_zero hRank A₁ A₀
  refine ⟨hRank, hInt, hSlope, hObj, fun A₀' A₁' ↦ ?_,
    llrEstimateIntercept_endogenousAffineOutput hRank A₁ A₀ ε,
    llrEstimateSlope_endogenousAffineOutput hRank A₁ A₀ ε⟩
  rw [isLLRMinimizer_iff_eq_llrEstimate hRank y A₀' A₁', hInt, hSlope]

/-- Concrete overdetermined noisy `nDRP = 2`, `κ = Fin 4` full-rank witness: on the four vertices
`(0, 0), (1, 0), (0, 1), (1, 1)` of the unit square with non-affine parity disturbances `ε`,
`augmentedDesign x` has full column rank, the unique OLS minimizer achieves strictly positive
residual sum of squares `llrObjective = 8 > 0`, the empirical residual distribution has mean zero,
and the expected LLR surrogate equals `affineResponse`. -/
theorem llr_fin_four_two_overdetermined_noisy_witness :
    let x : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
    let A₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, -2], ![1, 4]]
    let ε : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![-1, 1],
        WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![1, -1]]
    let y : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ endogenousAffineOutput A₁ A₀ (x i) (ε i)
    Function.Injective (augmentedDesign x).mulVec ∧
      IsLLRMinimizer x y A₀ A₁ ∧
      llrEstimateIntercept x y = A₀ ∧
      llrEstimateSlope x y = A₁ ∧
      llrObjective x y A₀ A₁ = 8 ∧
      ∫ r, r ∂(llrEmpiricalMeasure x y A₀ A₁) = 0 ∧
      (∀ p s : EuclideanSpace ℝ (Fin 2),
        ∫ r, llrSurrogate A₀ A₁ p s r ∂(llrEmpiricalMeasure x y A₀ A₁) =
          affineResponse A₁ A₀ (p + s)) := by
  intro x A₀ A₁ ε y
  have hRank : Function.Injective (augmentedDesign x).mulVec := by
    rw [injective_augmentedDesign_mulVec_iff]
    intro c₀ c hc
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    rw [Fin.sum_univ_two] at h0 h1 h2
    change c₀ + (0 * c 0 + 0 * c 1) = 0 at h0
    change c₀ + (1 * c 0 + 0 * c 1) = 0 at h1
    change c₀ + (0 * c 0 + 1 * c 1) = 0 at h2
    refine ⟨by linarith, ?_⟩
    ext m
    fin_cases m
    · change c 0 = 0
      linarith
    · change c 1 = 0
      linarith
  have hMin : IsLLRMinimizer x y A₀ A₁ := by
    rw [isLLRMinimizer_iff_normalEq]
    intro j
    have hres : ∀ i : Fin 4, llrResidual A₀ A₁ (x i) (y i) = ε i := fun i ↦
      llrResidual_endogenousAffineOutput A₀ A₁ (x i) (ε i)
    simp_rw [hres]
    fin_cases j
    · refine ⟨?_, fun m ↦ ?_⟩
      · simp only [Fin.sum_univ_four, Fin.isValue, ε, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      · fin_cases m <;>
        · simp only [Fin.sum_univ_four, Fin.isValue, x, ε, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          norm_num
    · refine ⟨?_, fun m ↦ ?_⟩
      · simp only [Fin.sum_univ_four, Fin.isValue, ε, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      · fin_cases m <;>
        · simp only [Fin.sum_univ_four, Fin.isValue, x, ε, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          norm_num
  have hEq := (isLLRMinimizer_iff_eq_llrEstimate hRank y A₀ A₁).mp hMin
  have hObj : llrObjective x y A₀ A₁ = 8 := by
    rw [llrObjective_def, Fin.sum_univ_four]
    have hres : ∀ i : Fin 4, llrResidual A₀ A₁ (x i) (y i) = ε i := fun i ↦
      llrResidual_endogenousAffineOutput A₀ A₁ (x i) (ε i)
    simp only [hres, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs,
      sq_abs, ε, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hRank, hMin, hEq.1.symm, hEq.2.symm, hObj,
    integral_id_llrEmpiricalMeasure_eq_zero hMin,
    fun p s ↦ integral_llrSurrogate_llrEmpiricalMeasure hMin p s⟩

end ConcreteLLRWitnesses

end Papers.arxiv_2212_09160
