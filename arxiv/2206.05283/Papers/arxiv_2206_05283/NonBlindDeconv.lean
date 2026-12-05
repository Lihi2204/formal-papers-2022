module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Parvaz, "Poissonian Blurred Image
   Deconvolution by Framelet based Local Minimal Prior", arXiv:2206.05283 (v1),
   https://arxiv.org/abs/2206.05283. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

/-!
# Non-Blind Poissonian Image Deconvolution and ADMM Subproblem Solvers

This module formalizes Section 3 (preamble), Section 3.1 ("Non-blind deconvolution problem"),
and Section 3.2 ("Solving subproblems", including Algorithm 1) of Reza Parvaz,
*Poissonian Blurred Image Deconvolution by Framelet based Local Minimal Prior*,
arXiv:2206.05283v1, under standard Lean axioms.

## Main declarations

- `vecInner`, `l2NormSq`, `l1Norm`, `l0Norm`, `l0Norm_eq_card_support`, `lpPenalty`:
  Discrete signal inner product and norms on finite pixel/coefficient domains.
- `poissonLikelihood`, `poissonLikelihoodPaper`, `neg_log_poissonLikelihood_eq`,
  `neg_log_poissonLikelihoodPaper_eq`, `exists_neg_log_poissonLikelihoodPaper_ne`,
  `poissonDataFidelity`, `poissonDataFidelity_min_self`: Independent Poisson likelihood, negative
  log-likelihood, sign-discrepancy counterexample, and Csiszár/KL Poisson data fidelity.
- `nonBlindObjective`, `nonBlindSplitObjective`, `augLagrangian`, `scaledAugPenalty_eq`:
  Primal non-blind variational model, ADMM variable splitting, and augmented Lagrangian.
- `vUpdateCoord`, `vUpdate`, `vUpdateCoord_pos`, `vUpdateCoord_quadratic_eq`,
  `vCoordObj_min_of_vUpdateCoord`, `vSubproblemObj_min_of_vUpdate`: Closed-form quadratic-root
  solution of the $v$-subproblem and its exact global unique optimality.
- `xwP`, `xwPHat`, `xp`, `xpHat`, `xp_add_xpHat_eq_self`, `xpSubproblemObj_min_of_normalEq`,
  `xpHatSubproblemObj_min_of_normalEq`, `xpFourierUpdate`, `xpHatFourierUpdate`:
  Binary mask framelet decomposition $x = x_p + \widehat{x}_p$, normal equations, global unique
  optimality, and Fourier-domain closed-form updates for the split $x$-subproblems.
- `hardThreshold`, `nUpdate`, `nSubproblem_min_of_nUpdate`: $\ell_0$ hard-thresholding update for
  the $n$-subproblem and its global optimality.
- `shrink`, `l1Prox_min_of_shrink`, `zUpdateL1`, `zUpdateL0`, `zSubproblemL1_min_of_zUpdateL1`,
  `zSubproblemL0_min_of_zUpdateL0`, `zUpdateL1Paper`, `zUpdateL0Paper`,
  `exists_zUpdateL1Paper_not_min`, `exists_zUpdateL0Paper_not_min`: Soft-shrinkage ($\ell_1$) and
  hard-thresholding ($\ell_0$) updates for the $z$-subproblem, global optimality, and
  multiplier-omission counterexamples.
- `mUpdate`, `mUpdate_nonneg`, `mSubproblem_min_of_mUpdate`, `p1Update`, `p2Update`, `p3Update`,
  `NonBlindADMMState`, `nonBlindADMMStep`: Non-negative orthant projection, dual multiplier
  updates, and Algorithm 1 iteration.

## Source correspondence

- Section 3 preamble (`parvaz.tex`, lines 239–258): `poissonLikelihood`, `poissonLikelihoodPaper`,
  `neg_log_poissonLikelihood_eq`, `poissonDataFidelity`, `poissonDataFidelity_min_self`.
- Section 3.1, Eq. (3.1)–(3.6) (`parvaz.tex`, lines 259–305): `nonBlindObjective`,
  `nonBlindSplitObjective`, `augLagrangian`, `vSubproblemObj`, `zSubproblemObj`, `p1Update`,
  `p2Update`, `p3Update`.
- Section 3.2, Eq. (3.7)–(3.19) and Algorithm 1 (`parvaz.tex`, lines 307–437): `vUpdateCoord`,
  `vUpdate`, `xi1`–`xi10`, `xwP`, `xwPHat`, `xp`, `xpHat`, `xpSubproblemObj`, `xpHatSubproblemObj`,
  `xpFourierUpdate`, `xpHatFourierUpdate`, `hardThreshold`, `nUpdate`, `shrink`, `zUpdateL1`,
  `zUpdateL0`, `mUpdate`, `NonBlindADMMState`, `nonBlindADMMStep`.

## Formalization Notes notes

1. In Section 3 (`parvaz.tex`, line 244), the displayed Poisson likelihood writes $e^{(kx)_i}$ in
   the numerator instead of $e^{-(kx)_i}$, whereas line 248 uses $+\langle 1, kx \rangle$
   corresponding to $e^{-(kx)_i}$ (`exists_neg_log_poissonLikelihoodPaper_ne`).
2. In Section 3.2, Eq. (3.16)–(3.17) (`parvaz.tex`, lines 390, 396), the displayed $z$-updates omit
   the dual multiplier $p_3$ (`exists_zUpdateL1Paper_not_min`, `exists_zUpdateL0Paper_not_min`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2206_05283

/-! ### Discrete Signal Inner Product and Norms -/

/-- Standard Euclidean inner product $\langle u, v \rangle = \sum_i u_i v_i$. -/
def vecInner {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ := ∑ i : ι, u i * v i

theorem vecInner_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) : vecInner u v = vecInner v u :=
  Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (v i)

@[simp, grind =]
theorem vecInner_zero_left {ι : Type*} [Fintype ι] (v : ι → ℝ) : vecInner 0 v = 0 := by
  simp [vecInner]

@[simp, grind =]
theorem vecInner_zero_right {ι : Type*} [Fintype ι] (u : ι → ℝ) : vecInner u 0 = 0 := by
  simp [vecInner]

/-- Squared Euclidean ($\ell_2$) norm $\|u\|_2^2 = \sum_i u_i^2$. -/
def l2NormSq {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ := ∑ i : ι, (u i) ^ 2

theorem vecInner_self_eq_l2NormSq {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    vecInner u u = l2NormSq u := Finset.sum_congr rfl fun i _ ↦ (sq (u i)).symm

theorem l2NormSq_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ l2NormSq u :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)

@[simp, grind =]
theorem l2NormSq_zero {ι : Type*} [Fintype ι] : l2NormSq (0 : ι → ℝ) = 0 := by simp [l2NormSq]

theorem l2NormSq_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℝ) : l2NormSq u = 0 ↔ u = 0 := by
  unfold l2NormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (u i))]
  simp [funext_iff]

theorem l2NormSq_add_eq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    l2NormSq (fun i ↦ u i + v i) = l2NormSq u + 2 * vecInner u v + l2NormSq v := by
  unfold l2NormSq vecInner
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem l2NormSq_sub_l2NormSq_eq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    l2NormSq u - l2NormSq v =
      l2NormSq (fun i ↦ u i - v i) + 2 * vecInner (fun i ↦ u i - v i) v := by
  unfold l2NormSq vecInner
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Discrete $\ell_1$ norm $\|u\|_1 = \sum_i |u_i|$. -/
def l1Norm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ := ∑ i : ι, |u i|

theorem l1Norm_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ l1Norm u :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i)

@[simp, grind =]
theorem l1Norm_zero {ι : Type*} [Fintype ι] : l1Norm (0 : ι → ℝ) = 0 := by simp [l1Norm]

/-- Discrete $\ell_0$ counting functional $\|u\|_0 = \#\{i \mid u_i \neq 0\}$. -/
noncomputable def l0Norm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  ∑ i : ι, if u i = 0 then 0 else 1

theorem l0Norm_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ l0Norm u :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

@[simp, grind =]
theorem l0Norm_zero {ι : Type*} [Fintype ι] : l0Norm (0 : ι → ℝ) = 0 := by simp [l0Norm]

theorem l0Norm_eq_card_support {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    l0Norm u = ((Finset.univ.filter fun i : ι ↦ u i ≠ 0).card : ℝ) := by
  unfold l0Norm; rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : u i = 0 <;> simp [h]

/-- Gradient sparsity penalty $\|z\|_l$, selecting $\|z\|_0$ for $l = 0$ and $\|z\|_1$ for
$l \neq 0$. -/
noncomputable def lpPenalty (l : ℕ) {κ : Type*} [Fintype κ] (z : κ → ℝ) : ℝ :=
  if l = 0 then l0Norm z else l1Norm z

@[simp, grind =]
theorem lpPenalty_zero {κ : Type*} [Fintype κ] (z : κ → ℝ) : lpPenalty 0 z = l0Norm z := rfl

@[simp, grind =]
theorem lpPenalty_one {κ : Type*} [Fintype κ] (z : κ → ℝ) : lpPenalty 1 z = l1Norm z := rfl

theorem lpPenalty_nonneg (l : ℕ) {κ : Type*} [Fintype κ] (z : κ → ℝ) : 0 ≤ lpPenalty l z := by
  unfold lpPenalty; split_ifs
  · exact l0Norm_nonneg z
  · exact l1Norm_nonneg z

/-! ### Section 3 Preamble: Poisson Likelihood, Negative Log-Likelihood, and Data Fidelity -/

/-- Standard independent Poisson likelihood
$\mathbf{P}(y \mid kx) = \prod_{i} \frac{(kx)_i^{y_i} e^{-(kx)_i}}{y_i!}$. -/
noncomputable def poissonLikelihood {ι : Type*} [Fintype ι] (y : ι → ℕ) (kx : ι → ℝ) : ℝ :=
  ∏ i : ι, ((kx i) ^ (y i) * Real.exp (-(kx i))) / ((y i).factorial : ℝ)

/-- The verbatim displayed formula $\prod_{i} \frac{(kx)_i^{y_i} e^{(kx)_i}}{y_i!}$ from the
source text with a positive exponent $+(kx)_i$ in the numerator. -/
noncomputable def poissonLikelihoodPaper {ι : Type*} [Fintype ι] (y : ι → ℕ) (kx : ι → ℝ) : ℝ :=
  ∏ i : ι, ((kx i) ^ (y i) * Real.exp (kx i)) / ((y i).factorial : ℝ)

theorem poissonLikelihood_pos {ι : Type*} [Fintype ι] (y : ι → ℕ) (kx : ι → ℝ)
    (hkx : ∀ i, 0 < kx i) : 0 < poissonLikelihood y kx :=
  Finset.prod_pos fun i _ ↦
    div_pos (mul_pos (pow_pos (hkx i) (y i)) (Real.exp_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos (y i)))

/-- Exact negative log-likelihood decomposition for the standard Poisson distribution:
$-\log \mathbf{P}(y \mid kx) = \langle 1, kx \rangle - \langle y, \log(kx) \rangle +
\sum_i \log(y_i!)$. -/
theorem neg_log_poissonLikelihood_eq {ι : Type*} [Fintype ι] (y : ι → ℕ) (kx : ι → ℝ)
    (hkx : ∀ i, 0 < kx i) :
    -Real.log (poissonLikelihood y kx) =
      vecInner (fun _ ↦ 1) kx - vecInner (fun i ↦ (y i : ℝ)) (fun i ↦ Real.log (kx i)) +
        ∑ i : ι, Real.log ((y i).factorial : ℝ) := by
  unfold poissonLikelihood vecInner
  have hterm_ne : ∀ i : ι,
      ((kx i) ^ (y i) * Real.exp (-(kx i))) / ((y i).factorial : ℝ) ≠ 0 := fun i ↦
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (hkx i).ne') (Real.exp_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (y i)))
  rw [Real.log_prod (fun i _ ↦ hterm_ne i)]
  have hlog : ∀ i : ι,
      Real.log (((kx i) ^ (y i) * Real.exp (-(kx i))) / ((y i).factorial : ℝ)) =
        (y i : ℝ) * Real.log (kx i) - 1 * kx i - Real.log ((y i).factorial : ℝ) := fun i ↦ by
    rw [Real.log_div (mul_ne_zero (pow_ne_zero _ (hkx i).ne') (Real.exp_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (y i))),
      Real.log_mul (pow_ne_zero _ (hkx i).ne') (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp]
    ring
  simp_rw [hlog, Finset.sum_sub_distrib]; ring

/-- Negative log-likelihood of the paper's verbatim positive-exponent formula
`poissonLikelihoodPaper`, which produces $-\langle 1, kx \rangle$ instead of
$+\langle 1, kx \rangle$. -/
theorem neg_log_poissonLikelihoodPaper_eq {ι : Type*} [Fintype ι] (y : ι → ℕ) (kx : ι → ℝ)
    (hkx : ∀ i, 0 < kx i) :
    -Real.log (poissonLikelihoodPaper y kx) =
      -vecInner (fun _ ↦ 1) kx - vecInner (fun i ↦ (y i : ℝ)) (fun i ↦ Real.log (kx i)) +
        ∑ i : ι, Real.log ((y i).factorial : ℝ) := by
  unfold poissonLikelihoodPaper vecInner
  have hterm_ne : ∀ i : ι,
      ((kx i) ^ (y i) * Real.exp (kx i)) / ((y i).factorial : ℝ) ≠ 0 := fun i ↦
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (hkx i).ne') (Real.exp_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (y i)))
  rw [Real.log_prod (fun i _ ↦ hterm_ne i)]
  have hlog : ∀ i : ι,
      Real.log (((kx i) ^ (y i) * Real.exp (kx i)) / ((y i).factorial : ℝ)) =
        (y i : ℝ) * Real.log (kx i) + 1 * kx i - Real.log ((y i).factorial : ℝ) := fun i ↦ by
    rw [Real.log_div (mul_ne_zero (pow_ne_zero _ (hkx i).ne') (Real.exp_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (y i))),
      Real.log_mul (pow_ne_zero _ (hkx i).ne') (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp]
    ring
  simp_rw [hlog, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

/-- Concrete counterexample showing that the verbatim positive-exponent formula
`poissonLikelihoodPaper` does not satisfy the negative log-likelihood equation with
$+\langle 1, kx \rangle$. -/
theorem exists_neg_log_poissonLikelihoodPaper_ne :
    ∃ (y : Fin 1 → ℕ) (kx : Fin 1 → ℝ), (∀ i, 0 < kx i) ∧
      -Real.log (poissonLikelihoodPaper y kx) ≠
        vecInner (fun _ ↦ 1) kx - vecInner (fun i ↦ (y i : ℝ)) (fun i ↦ Real.log (kx i)) +
          ∑ i : Fin 1, Real.log ((y i).factorial : ℝ) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
  rw [neg_log_poissonLikelihoodPaper_eq _ _ (fun _ ↦ zero_lt_one)]
  simp [vecInner]; norm_num

/-- Poisson data fidelity functional
$\langle 1, v - y \log v \rangle = \sum_i (v_i - y_i \log v_i)$. -/
noncomputable def poissonDataFidelity {ι : Type*} [Fintype ι] (y v : ι → ℝ) : ℝ :=
  ∑ i : ι, (v i - y i * Real.log (v i))

theorem poissonDataFidelity_eq_vecInner {ι : Type*} [Fintype ι] (y v : ι → ℝ) :
    poissonDataFidelity y v = vecInner (fun _ ↦ 1) (fun i ↦ v i - y i * Real.log (v i)) :=
  Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm

theorem poissonDataFidelity_eq_vecInner_sub {ι : Type*} [Fintype ι] (y v : ι → ℝ) :
    poissonDataFidelity y v = vecInner (fun _ ↦ 1) v - vecInner y (fun i ↦ Real.log (v i)) := by
  unfold poissonDataFidelity vecInner; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem neg_log_poissonLikelihood_eq_poissonDataFidelity {ι : Type*} [Fintype ι]
    (y : ι → ℕ) (kx : ι → ℝ) (hkx : ∀ i, 0 < kx i) :
    -Real.log (poissonLikelihood y kx) =
      poissonDataFidelity (fun i ↦ (y i : ℝ)) kx +
        ∑ i : ι, Real.log ((y i).factorial : ℝ) := by
  rw [neg_log_poissonLikelihood_eq y kx hkx, poissonDataFidelity_eq_vecInner_sub]

/-- For every positive observed signal `y` and positive intensity `v`, the Poisson data fidelity
functional is globally minimized at $v = y$. -/
theorem poissonDataFidelity_min_self {ι : Type*} [Fintype ι] (y v : ι → ℝ)
    (hy : ∀ i, 0 < y i) (hv : ∀ i, 0 < v i) :
    poissonDataFidelity y y ≤ poissonDataFidelity y v := by
  unfold poissonDataFidelity
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hv i) (hy i))
  rw [Real.log_div (hv i).ne' (hy i).ne'] at hlog
  have hmul : y i * (Real.log (v i) - Real.log (y i)) ≤ y i * (v i / y i - 1) :=
    mul_le_mul_of_nonneg_left hlog (hy i).le
  have hsimp : y i * (v i / y i - 1) = v i - y i := by
    rw [mul_sub, mul_div_cancel₀ (v i) (hy i).ne', mul_one]
  linarith

/-! ### Section 3.1: Non-Blind Variational Model, Variable Splitting, and Augmented Lagrangian -/

/-- Pointwise non-negativity predicate $x \in \mathbb{R}_+^N$ for an image vector. -/
def IsNonnegVec {ι : Type*} (x : ι → ℝ) : Prop := ∀ i, 0 ≤ x i

/-- Indicator penalty $\delta_{\mathbb{R}_+^N}(x)$ taking value $0$ on the non-negative orthant
and $1$ outside. -/
noncomputable def nonnegIndicator {ι : Type*} (x : ι → ℝ) : ℝ := by
  classical exact if IsNonnegVec x then 0 else 1

@[simp, grind =]
theorem nonnegIndicator_of_isNonnegVec {ι : Type*} {x : ι → ℝ} (hx : IsNonnegVec x) :
    nonnegIndicator x = 0 := by simp [nonnegIndicator, hx]

theorem nonnegIndicator_nonneg {ι : Type*} (x : ι → ℝ) : 0 ≤ nonnegIndicator x := by
  unfold nonnegIndicator; split_ifs <;> norm_num

/-- Primal non-blind deconvolution objective:
$\mu \langle 1, kx - y \log(kx) \rangle + \lambda \|P_w(x)\|_0 + \|\nabla^\alpha x\|_l +
\delta_{\mathbb{R}_+^N}(x)$. -/
noncomputable def nonBlindObjective {ι ω_P κ : Type*} [Fintype ι] [Fintype ω_P] [Fintype κ]
    (μ lam : ℝ) (l : ℕ) (y : ι → ℝ) (K : (ι → ℝ) → (ι → ℝ))
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (D : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : ℝ :=
  μ * poissonDataFidelity y (K x) + lam * l0Norm (Pw x) + lpPenalty l (D x) + nonnegIndicator x

/-- Variable-split non-blind objective in auxiliary variables $(x, v, z, m)$. -/
noncomputable def nonBlindSplitObjective {ι ω_P κ : Type*} [Fintype ι] [Fintype ω_P] [Fintype κ]
    (μ lam : ℝ) (l : ℕ) (y : ι → ℝ) (Pw : (ι → ℝ) → (ω_P → ℝ))
    (x v m : ι → ℝ) (z : κ → ℝ) : ℝ :=
  μ * poissonDataFidelity y v + lam * l0Norm (Pw x) + lpPenalty l z + nonnegIndicator m

/-- When the splitting constraints $v = kx$, $z = \nabla^\alpha x$, and $m = x$ hold, the split
objective agrees identically with the primal non-blind objective. -/
@[simp]
theorem nonBlindSplitObjective_eq_nonBlindObjective
    {ι ω_P κ : Type*} [Fintype ι] [Fintype ω_P] [Fintype κ]
    (μ lam : ℝ) (l : ℕ) (y : ι → ℝ) (K : (ι → ℝ) → (ι → ℝ))
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (D : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    nonBlindSplitObjective μ lam l y Pw x (K x) x (D x) =
      nonBlindObjective μ lam l y K Pw D x := rfl

/-- Augmented Lagrangian $L(x, v, z, m; p_1, p_2, p_3)$ for the non-blind ADMM formulation. -/
noncomputable def augLagrangian {ι ω_P κ : Type*} [Fintype ι] [Fintype ω_P] [Fintype κ]
    (μ lam γ η β : ℝ) (l : ℕ) (y : ι → ℝ) (K : (ι → ℝ) → (ι → ℝ))
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (D : (ι → ℝ) → (κ → ℝ))
    (x v m : ι → ℝ) (z : κ → ℝ) (p₁ p₂ : ι → ℝ) (p₃ : κ → ℝ) : ℝ :=
  nonBlindSplitObjective μ lam l y Pw x v m z +
    (γ / 2) * l2NormSq (fun i ↦ K x i - v i + γ⁻¹ * p₁ i) +
    (η / 2) * l2NormSq (fun i ↦ x i - m i + η⁻¹ * p₂ i) +
    (β / 2) * l2NormSq (fun i ↦ D x i - z i + β⁻¹ * p₃ i)

/-- Completion-of-squares identity relating the scaled augmented Lagrangian penalty
$\frac{\gamma}{2}\|r + \gamma^{-1} p\|_2^2$ to the standard multiplier-plus-quadratic form
$\frac{\gamma}{2}\|r\|_2^2 + \langle p, r \rangle + \frac{1}{2\gamma}\|p\|_2^2$. -/
theorem scaledAugPenalty_eq {ι : Type*} [Fintype ι] (γ : ℝ) (hγ : γ ≠ 0) (r p : ι → ℝ) :
    (γ / 2) * l2NormSq (fun i ↦ r i + γ⁻¹ * p i) =
      (γ / 2) * l2NormSq r + vecInner p r + (1 / (2 * γ)) * l2NormSq p := by
  unfold l2NormSq vecInner
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (γ / 2) * (r i + γ⁻¹ * p i) ^ 2 =
      (γ / 2) * r i ^ 2 + (γ * γ⁻¹) * (p i * r i) + (γ * γ⁻¹) * (γ⁻¹ / 2) * p i ^ 2 := by ring
  rw [h1, mul_inv_cancel₀ hγ]; ring

/-- At a primal feasible point $(v = kx, z = \nabla^\alpha x, m = x)$ with zero dual multipliers,
the augmented Lagrangian reduces to the primal non-blind objective. -/
theorem augLagrangian_at_feasible_zero_duals
    {ι ω_P κ : Type*} [Fintype ι] [Fintype ω_P] [Fintype κ]
    (μ lam γ η β : ℝ) (l : ℕ) (y : ι → ℝ) (K : (ι → ℝ) → (ι → ℝ))
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (D : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    augLagrangian μ lam γ η β l y K Pw D x (K x) x (D x) 0 0 0 =
      nonBlindObjective μ lam l y K Pw D x := by
  simp [augLagrangian, l2NormSq]

/-! ### Section 3.2(a): The $v$-Subproblem and Closed-Form Quadratic-Root Solution -/

/-- Coordinatewise objective
$\mu(v_i - y_i \log v_i) + \frac{\gamma}{2}(kx_i - v_i + \gamma^{-1} p_{1,i})^2$
for the $v$-subproblem. -/
noncomputable def vCoordObj (μ γ y_i kx_i p1_i v_i : ℝ) : ℝ :=
  μ * (v_i - y_i * Real.log v_i) + (γ / 2) * (kx_i - v_i + γ⁻¹ * p1_i) ^ 2

/-- Total $v$-subproblem objective
$\mu \langle 1, v - y \log v \rangle + \frac{\gamma}{2}\|kx - v + \gamma^{-1} p_1\|_2^2$. -/
noncomputable def vSubproblemObj {ι : Type*} [Fintype ι] (μ γ : ℝ) (y kx p₁ v : ι → ℝ) : ℝ :=
  ∑ i : ι, vCoordObj μ γ (y i) (kx i) (p₁ i) (v i)

theorem vSubproblemObj_eq_poissonDataFidelity_add_l2NormSq {ι : Type*} [Fintype ι]
    (μ γ : ℝ) (y kx p₁ v : ι → ℝ) :
    vSubproblemObj μ γ y kx p₁ v =
      μ * poissonDataFidelity y v +
        (γ / 2) * l2NormSq (fun i ↦ kx i - v i + γ⁻¹ * p₁ i) := by
  unfold vSubproblemObj vCoordObj poissonDataFidelity l2NormSq
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- The difference between the full augmented Lagrangian and `vSubproblemObj` is independent of
`v`. -/
theorem augLagrangian_sub_vSubproblemObj_eq
    {ι ω_P κ : Type*} [Fintype ι] [Fintype ω_P] [Fintype κ]
    (μ lam γ η β : ℝ) (l : ℕ) (y : ι → ℝ) (K : (ι → ℝ) → (ι → ℝ))
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (D : (ι → ℝ) → (κ → ℝ))
    (x v m : ι → ℝ) (z : κ → ℝ) (p₁ p₂ : ι → ℝ) (p₃ : κ → ℝ) :
    augLagrangian μ lam γ η β l y K Pw D x v m z p₁ p₂ p₃ -
        vSubproblemObj μ γ y (K x) p₁ v =
      lam * l0Norm (Pw x) + lpPenalty l z + nonnegIndicator m +
        (η / 2) * l2NormSq (fun i ↦ x i - m i + η⁻¹ * p₂ i) +
        (β / 2) * l2NormSq (fun i ↦ D x i - z i + β⁻¹ * p₃ i) := by
  unfold augLagrangian nonBlindSplitObjective
  rw [vSubproblemObj_eq_poissonDataFidelity_add_l2NormSq]; ring

/-- Closed-form quadratic-root coordinate update for the $v$-subproblem:
$v_i^* = \frac{\gamma kx_i + p_{1,i} - \mu +
\sqrt{(\mu - \gamma kx_i - p_{1,i})^2 + 4\mu\gamma y_i}}{2\gamma}$. -/
noncomputable def vUpdateCoord (μ γ y_i kx_i p1_i : ℝ) : ℝ :=
  (γ * kx_i + p1_i - μ +
    Real.sqrt ((μ - γ * kx_i - p1_i) ^ 2 + 4 * μ * γ * y_i)) / (2 * γ)

/-- Vector $v$-subproblem update applying `vUpdateCoord` at each pixel. -/
noncomputable def vUpdate {ι : Type*} (μ γ : ℝ) (y kx p₁ : ι → ℝ) : ι → ℝ :=
  fun i ↦ vUpdateCoord μ γ (y i) (kx i) (p₁ i)

@[simp, grind =]
theorem vUpdate_apply {ι : Type*} (μ γ : ℝ) (y kx p₁ : ι → ℝ) (i : ι) :
    vUpdate μ γ y kx p₁ i = vUpdateCoord μ γ (y i) (kx i) (p₁ i) := rfl

/-- When $\mu > 0$, $\gamma > 0$, and $y_i > 0$, the closed-form $v$-update coordinate is strictly
positive regardless of the sign of $\gamma kx_i + p_{1,i} - \mu$. -/
theorem vUpdateCoord_pos {μ γ y_i kx_i p1_i : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hy : 0 < y_i) :
    0 < vUpdateCoord μ γ y_i kx_i p1_i := by
  unfold vUpdateCoord
  refine div_pos ?_ (by linarith)
  have h4 : 0 < 4 * μ * γ * y_i := by positivity
  have hsqrt : Real.sqrt ((μ - γ * kx_i - p1_i) ^ 2) <
      Real.sqrt ((μ - γ * kx_i - p1_i) ^ 2 + 4 * μ * γ * y_i) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ h4)
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  have habs : μ - γ * kx_i - p1_i ≤ |μ - γ * kx_i - p1_i| := le_abs_self _
  linarith

/-- When $\gamma > 0$ and $\gamma kx_i + p_{1,i} - \mu > 0$, the closed-form $v$-update coordinate
is strictly positive even at zero-photon pixels ($y_i = 0$). -/
theorem vUpdateCoord_pos_of_shift_pos {μ γ y_i kx_i p1_i : ℝ}
    (hγ : 0 < γ) (hb : 0 < γ * kx_i + p1_i - μ) :
    0 < vUpdateCoord μ γ y_i kx_i p1_i := by
  unfold vUpdateCoord
  refine div_pos ?_ (by linarith)
  have hsqrt : 0 ≤ Real.sqrt ((μ - γ * kx_i - p1_i) ^ 2 + 4 * μ * γ * y_i) := Real.sqrt_nonneg _
  linarith

/-- `vUpdateCoord` solves the exact first-order quadratic equation
$\gamma (v^*)^2 - (\gamma kx_i + p_{1,i} - \mu) v^* - \mu y_i = 0$. -/
theorem vUpdateCoord_quadratic_eq {μ γ y_i kx_i p1_i : ℝ}
    (hγ : γ ≠ 0) (hdisc : 0 ≤ (μ - γ * kx_i - p1_i) ^ 2 + 4 * μ * γ * y_i) :
    let vstar := vUpdateCoord μ γ y_i kx_i p1_i
    γ * vstar ^ 2 - (γ * kx_i + p1_i - μ) * vstar - μ * y_i = 0 := by
  intro vstar
  set S := Real.sqrt ((μ - γ * kx_i - p1_i) ^ 2 + 4 * μ * γ * y_i)
  have hS_sq : S ^ 2 = (μ - γ * kx_i - p1_i) ^ 2 + 4 * μ * γ * y_i := Real.sq_sqrt hdisc
  have hvstar : 2 * γ * vstar = (γ * kx_i + p1_i - μ) + S :=
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hγ)
  have hcalc : 4 * γ * (γ * vstar ^ 2 - (γ * kx_i + p1_i - μ) * vstar - μ * y_i) =
      (2 * γ * vstar - (γ * kx_i + p1_i - μ)) ^ 2 -
        ((μ - γ * kx_i - p1_i) ^ 2 + 4 * μ * γ * y_i) := by ring
  have hsub : 2 * γ * vstar - (γ * kx_i + p1_i - μ) = S := by linarith
  rw [hsub, hS_sq, sub_self] at hcalc
  exact (mul_eq_zero.mp hcalc).resolve_left (mul_ne_zero (by norm_num) hγ)

/-- Global strong-convexity / KL-divergence lower bound for the 1D $v$-subproblem objective:
for every $u_i > 0$,
$\mathrm{vCoordObj}(v^*) + \frac{\gamma}{2}(u_i - v^*)^2 \le \mathrm{vCoordObj}(u_i)$. -/
theorem vCoordObj_min_of_vUpdateCoord {μ γ y_i kx_i p1_i u_i : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 < γ) (hy : 0 ≤ y_i) (hu : 0 < u_i)
    (hvstar : 0 < vUpdateCoord μ γ y_i kx_i p1_i) :
    let vstar := vUpdateCoord μ γ y_i kx_i p1_i
    vCoordObj μ γ y_i kx_i p1_i vstar + (γ / 2) * (u_i - vstar) ^ 2 ≤
      vCoordObj μ γ y_i kx_i p1_i u_i := by
  intro vstar
  have hdisc : 0 ≤ (μ - γ * kx_i - p1_i) ^ 2 + 4 * μ * γ * y_i := by positivity
  have hquad := vUpdateCoord_quadratic_eq hγ.ne' hdisc
  have hfo : γ * vstar - (γ * kx_i + p1_i - μ) = μ * y_i / vstar := by
    rw [eq_div_iff hvstar.ne']; linarith
  have hdiff : vCoordObj μ γ y_i kx_i p1_i u_i -
      (vCoordObj μ γ y_i kx_i p1_i vstar + (γ / 2) * (u_i - vstar) ^ 2) =
      (u_i - vstar) * (γ * vstar - (γ * kx_i + p1_i - μ)) -
        μ * y_i * (Real.log u_i - Real.log vstar) := by
    unfold vCoordObj
    have hγ_inv : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ.ne'
    calc
      μ * (u_i - y_i * Real.log u_i) + (γ / 2) * (kx_i - u_i + γ⁻¹ * p1_i) ^ 2 -
          (μ * (vstar - y_i * Real.log vstar) + (γ / 2) * (kx_i - vstar + γ⁻¹ * p1_i) ^ 2 +
            (γ / 2) * (u_i - vstar) ^ 2)
        = (u_i - vstar) * (γ * vstar - (γ * kx_i + (γ * γ⁻¹) * p1_i - μ)) -
            μ * y_i * (Real.log u_i - Real.log vstar) := by ring
      _ = (u_i - vstar) * (γ * vstar - (γ * kx_i + p1_i - μ)) -
            μ * y_i * (Real.log u_i - Real.log vstar) := by rw [hγ_inv, one_mul]
  have hlog : Real.log u_i - Real.log vstar ≤ (u_i - vstar) / vstar := by
    rw [← Real.log_div hu.ne' hvstar.ne', sub_div, div_self hvstar.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu hvstar)
  have hnonneg : 0 ≤ vCoordObj μ γ y_i kx_i p1_i u_i -
      (vCoordObj μ γ y_i kx_i p1_i vstar + (γ / 2) * (u_i - vstar) ^ 2) := by
    rw [hdiff, hfo]
    have hrew : (u_i - vstar) * (μ * y_i / vstar) = μ * y_i * ((u_i - vstar) / vstar) := by ring
    rw [hrew, ← mul_sub]
    exact mul_nonneg (mul_nonneg hμ hy) (sub_nonneg.mpr hlog)
  linarith

/-- Unique global minimizer characterization for the 1D $v$-subproblem: for $\mu \ge 0$,
$\gamma > 0$, $y_i \ge 0$, and $u_i > 0$, $\mathrm{vCoordObj}(u_i) = \mathrm{vCoordObj}(v^*)$
holds if and only if $u_i = v^*$. -/
theorem vCoordObj_eq_iff_eq_vUpdateCoord {μ γ y_i kx_i p1_i u_i : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 < γ) (hy : 0 ≤ y_i) (hu : 0 < u_i)
    (hvstar : 0 < vUpdateCoord μ γ y_i kx_i p1_i) :
    vCoordObj μ γ y_i kx_i p1_i u_i =
      vCoordObj μ γ y_i kx_i p1_i (vUpdateCoord μ γ y_i kx_i p1_i) ↔
      u_i = vUpdateCoord μ γ y_i kx_i p1_i := by
  constructor
  · intro heq
    have hle := vCoordObj_min_of_vUpdateCoord hμ hγ hy hu hvstar
    dsimp only at hle
    have hsq : (γ / 2) * (u_i - vUpdateCoord μ γ y_i kx_i p1_i) ^ 2 ≤ 0 := by linarith
    have hzero : (γ / 2) * (u_i - vUpdateCoord μ γ y_i kx_i p1_i) ^ 2 = 0 :=
      le_antisymm hsq (mul_nonneg (by linarith) (sq_nonneg _))
    have hsub : u_i - vUpdateCoord μ γ y_i kx_i p1_i = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left (div_ne_zero hγ.ne' two_ne_zero))
    linarith
  · intro h; rw [h]

/-- Exact global unique optimality of `vUpdate` for the full vector $v$-subproblem over
$(0, \infty)^N$. -/
theorem vSubproblemObj_min_of_vUpdate {ι : Type*} [Fintype ι]
    {μ γ : ℝ} {y kx p₁ u : ι → ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 < γ) (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, 0 < u i)
    (hvstar : ∀ i, 0 < vUpdate μ γ y kx p₁ i) :
    vSubproblemObj μ γ y kx p₁ (vUpdate μ γ y kx p₁) +
      (γ / 2) * l2NormSq (fun i ↦ u i - vUpdate μ γ y kx p₁ i) ≤
      vSubproblemObj μ γ y kx p₁ u := by
  unfold vSubproblemObj l2NormSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    vCoordObj_min_of_vUpdateCoord hμ hγ (hy i) (hu i) (hvstar i)

/-! ### Section 3.2(b): The $x$-Subproblem, Framelet Mask Splitting, and Normal Equations -/

/-- First auxiliary shift $\xi_1 = v - \gamma^{-1} p_1$. -/
noncomputable def xi1 {ι : Type*} (γ : ℝ) (v p₁ : ι → ℝ) : ι → ℝ := fun i ↦ v i - γ⁻¹ * p₁ i

@[simp, grind =]
theorem xi1_apply {ι : Type*} (γ : ℝ) (v p₁ : ι → ℝ) (i : ι) :
    xi1 γ v p₁ i = v i - γ⁻¹ * p₁ i := rfl

/-- Second auxiliary shift $\xi_2 = m - \eta^{-1} p_2$. -/
noncomputable def xi2 {ι : Type*} (η : ℝ) (m p₂ : ι → ℝ) : ι → ℝ := fun i ↦ m i - η⁻¹ * p₂ i

@[simp, grind =]
theorem xi2_apply {ι : Type*} (η : ℝ) (m p₂ : ι → ℝ) (i : ι) :
    xi2 η m p₂ i = m i - η⁻¹ * p₂ i := rfl

/-- Third auxiliary shift $\xi_3 = z - \beta^{-1} p_3$. -/
noncomputable def xi3 {κ : Type*} (β : ℝ) (z p₃ : κ → ℝ) : κ → ℝ := fun i ↦ z i - β⁻¹ * p₃ i

@[simp, grind =]
theorem xi3_apply {κ : Type*} (β : ℝ) (z p₃ : κ → ℝ) (i : κ) :
    xi3 β z p₃ i = z i - β⁻¹ * p₃ i := rfl

/-- Joint $(x, n)$-subproblem objective with quadratic penalty
$\frac{\rho}{2}\|n - P_w(x)\|_2^2$. -/
noncomputable def xnSplitObj {ι ω_P κ : Type*} [Fintype ι] [Fintype ω_P] [Fintype κ]
    (lam γ η β ρ : ℝ) (K : (ι → ℝ) → (ι → ℝ)) (Pw : (ι → ℝ) → (ω_P → ℝ))
    (D : (ι → ℝ) → (κ → ℝ)) (v m : ι → ℝ) (z : κ → ℝ)
    (p₁ p₂ : ι → ℝ) (p₃ : κ → ℝ) (x : ι → ℝ) (n : ω_P → ℝ) : ℝ :=
  (γ / 2) * l2NormSq (fun i ↦ K x i - v i + γ⁻¹ * p₁ i) +
    (η / 2) * l2NormSq (fun i ↦ x i - m i + η⁻¹ * p₂ i) + lam * l0Norm n +
    (β / 2) * l2NormSq (fun i ↦ D x i - z i + β⁻¹ * p₃ i) +
    (ρ / 2) * l2NormSq (fun i ↦ n i - Pw x i)

/-- The $x$-part of the $(x, n)$-subproblem written in terms of $\xi_1, \xi_2, \xi_3$. -/
noncomputable def xAuxSubproblemObj {ι ω_P κ : Type*} [Fintype ι] [Fintype ω_P] [Fintype κ]
    (γ η β ρ : ℝ) (K : (ι → ℝ) → (ι → ℝ)) (Pw : (ι → ℝ) → (ω_P → ℝ))
    (D : (ι → ℝ) → (κ → ℝ)) (ξ₁ ξ₂ : ι → ℝ) (ξ₃ : κ → ℝ) (n : ω_P → ℝ) (x : ι → ℝ) : ℝ :=
  (γ / 2) * l2NormSq (fun i ↦ K x i - ξ₁ i) + (η / 2) * l2NormSq (fun i ↦ x i - ξ₂ i) +
    (β / 2) * l2NormSq (fun i ↦ D x i - ξ₃ i) + (ρ / 2) * l2NormSq (fun i ↦ n i - Pw x i)

theorem xnSplitObj_eq_xAuxSubproblemObj_add_l0
    {ι ω_P κ : Type*} [Fintype ι] [Fintype ω_P] [Fintype κ]
    (lam γ η β ρ : ℝ) (K : (ι → ℝ) → (ι → ℝ)) (Pw : (ι → ℝ) → (ω_P → ℝ))
    (D : (ι → ℝ) → (κ → ℝ)) (v m : ι → ℝ) (z : κ → ℝ)
    (p₁ p₂ : ι → ℝ) (p₃ : κ → ℝ) (x : ι → ℝ) (n : ω_P → ℝ) :
    xnSplitObj lam γ η β ρ K Pw D v m z p₁ p₂ p₃ x n =
      xAuxSubproblemObj γ η β ρ K Pw D (xi1 γ v p₁) (xi2 η m p₂) (xi3 β z p₃) n x +
        lam * l0Norm n := by
  unfold xnSplitObj xAuxSubproblemObj xi1 xi2 xi3
  have h1 : (fun i ↦ K x i - (v i - γ⁻¹ * p₁ i)) = fun i ↦ K x i - v i + γ⁻¹ * p₁ i := by
    ext i; ring
  have h2 : (fun i ↦ x i - (m i - η⁻¹ * p₂ i)) = fun i ↦ x i - m i + η⁻¹ * p₂ i := by
    ext i; ring
  have h3 : (fun i ↦ D x i - (z i - β⁻¹ * p₃ i)) = fun i ↦ D x i - z i + β⁻¹ * p₃ i := by
    ext i; ring
  rw [h1, h2, h3]; ring

/-- Predicate stating that $M : \omega_W \to \mathbb{R}$ is a binary $\{0, 1\}$-valued mask. -/
def IsBinaryMask {ω_W : Type*} (M : ω_W → ℝ) : Prop := ∀ j, M j = 0 ∨ M j = 1

theorem IsBinaryMask.sq_eq_self {ω_W : Type*} {M : ω_W → ℝ} (hM : IsBinaryMask M) (j : ω_W) :
    (M j) ^ 2 = M j := by rcases hM j with h | h <;> simp [h]

theorem IsBinaryMask.mul_one_sub_eq_zero {ω_W : Type*} {M : ω_W → ℝ}
    (hM : IsBinaryMask M) (j : ω_W) : M j * (1 - M j) = 0 := by
  rcases hM j with h | h <;> simp [h]

/-- Masked framelet coefficients $x_P^w = W x \circ M$ on the minimal-pixel mask $M$. -/
def xwP {ι ω_W : Type*} (W : (ι → ℝ) → (ω_W → ℝ)) (M : ω_W → ℝ) (x : ι → ℝ) : ω_W → ℝ :=
  fun j ↦ W x j * M j

@[simp, grind =]
theorem xwP_apply {ι ω_W : Type*} (W : (ι → ℝ) → (ω_W → ℝ)) (M : ω_W → ℝ)
    (x : ι → ℝ) (j : ω_W) : xwP W M x j = W x j * M j := rfl

/-- Complementary masked framelet coefficients $\widehat{x}_P^w = (1 - M) \circ W x$. -/
def xwPHat {ι ω_W : Type*} (W : (ι → ℝ) → (ω_W → ℝ)) (M : ω_W → ℝ) (x : ι → ℝ) : ω_W → ℝ :=
  fun j ↦ (1 - M j) * W x j

@[simp, grind =]
theorem xwPHat_apply {ι ω_W : Type*} (W : (ι → ℝ) → (ω_W → ℝ)) (M : ω_W → ℝ)
    (x : ι → ℝ) (j : ω_W) : xwPHat W M x j = (1 - M j) * W x j := rfl

/-- Exact partition of framelet coefficients: $x_P^w + \widehat{x}_P^w = W x$. -/
@[simp, grind =]
theorem xwP_add_xwPHat {ι ω_W : Type*} (W : (ι → ℝ) → (ω_W → ℝ)) (M : ω_W → ℝ) (x : ι → ℝ) :
    xwP W M x + xwPHat W M x = W x := by
  ext j; change W x j * M j + (1 - M j) * W x j = W x j; ring

/-- When $M$ is a binary $\{0, 1\}$-valued mask, $x_P^w$ and $\widehat{x}_P^w$ are orthogonal. -/
theorem vecInner_xwP_xwPHat_eq_zero {ι ω_W : Type*} [Fintype ω_W]
    (W : (ι → ℝ) → (ω_W → ℝ)) {M : ω_W → ℝ} (hM : IsBinaryMask M) (x : ι → ℝ) :
    vecInner (xwP W M x) (xwPHat W M x) = 0 := by
  unfold vecInner xwP xwPHat
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  calc
    W x j * M j * ((1 - M j) * W x j) = (W x j) ^ 2 * (M j * (1 - M j)) := by ring
    _ = 0 := by rw [hM.mul_one_sub_eq_zero j, mul_zero]

/-- Pythagorean decomposition $\|x_P^w\|_2^2 + \|\widehat{x}_P^w\|_2^2 = \|W x\|_2^2$ for a
binary mask $M$. -/
theorem l2NormSq_xwP_add_l2NormSq_xwPHat {ι ω_W : Type*} [Fintype ω_W]
    (W : (ι → ℝ) → (ω_W → ℝ)) {M : ω_W → ℝ} (hM : IsBinaryMask M) (x : ι → ℝ) :
    l2NormSq (xwP W M x) + l2NormSq (xwPHat W M x) = l2NormSq (W x) := by
  have hsum := l2NormSq_add_eq (xwP W M x) (xwPHat W M x)
  have hadd : (fun j ↦ xwP W M x j + xwPHat W M x j) = W x := xwP_add_xwPHat W M x
  rw [hadd, vecInner_xwP_xwPHat_eq_zero W hM x] at hsum; linarith

/-- Reconstructed minimal-pixel image component $x_p = W^T x_P^w$. -/
def xp {ι ω_W : Type*} (WT : (ω_W → ℝ) → (ι → ℝ)) (W : (ι → ℝ) → (ω_W → ℝ))
    (M : ω_W → ℝ) (x : ι → ℝ) : ι → ℝ := WT (xwP W M x)

/-- Reconstructed complementary image component $\widehat{x}_p = W^T \widehat{x}_P^w$. -/
def xpHat {ι ω_W : Type*} (WT : (ω_W → ℝ) → (ι → ℝ)) (W : (ι → ℝ) → (ω_W → ℝ))
    (M : ω_W → ℝ) (x : ι → ℝ) : ι → ℝ := WT (xwPHat W M x)

/-- Under $W^T(W x) = x$ and additivity of $W^T$, every image decomposes as
$x = x_p + \widehat{x}_p$. -/
theorem xp_add_xpHat_eq_self {ι ω_W : Type*}
    (WT : (ω_W → ℝ) → (ι → ℝ)) (W : (ι → ℝ) → (ω_W → ℝ)) (M : ω_W → ℝ) (x : ι → ℝ)
    (hWT_add : ∀ a b, WT (a + b) = WT a + WT b) (hWTW : WT (W x) = x) :
    xp WT W M x + xpHat WT W M x = x := by
  unfold xp xpHat; rw [← hWT_add, xwP_add_xwPHat, hWTW]

/-- Auxiliary vector $\xi_4 = \xi_1 - k \widehat{x}_p$. -/
def xi4 {ι : Type*} (K : (ι → ℝ) → (ι → ℝ)) (ξ₁ xpHat : ι → ℝ) : ι → ℝ :=
  fun i ↦ ξ₁ i - K xpHat i

/-- Auxiliary vector $\xi_5 = \xi_2 - \widehat{x}_p$. -/
def xi5 {ι : Type*} (ξ₂ xpHat : ι → ℝ) : ι → ℝ := fun i ↦ ξ₂ i - xpHat i

/-- Auxiliary vector $\xi_6 = \xi_3 - \nabla^\alpha \widehat{x}_p$. -/
def xi6 {ι κ : Type*} (D : (ι → ℝ) → (κ → ℝ)) (ξ₃ : κ → ℝ) (xpHat : ι → ℝ) : κ → ℝ :=
  fun i ↦ ξ₃ i - D xpHat i

/-- Auxiliary vector $\xi_7 = W^T P_w^T(n)$. -/
def xi7 {ι ω_W ω_P : Type*} (WT : (ω_W → ℝ) → (ι → ℝ))
    (PwT : (ω_P → ℝ) → (ω_W → ℝ)) (n : ω_P → ℝ) : ι → ℝ := WT (PwT n)

/-- Auxiliary vector $\xi_8 = \xi_1 - k x_p$. -/
def xi8 {ι : Type*} (K : (ι → ℝ) → (ι → ℝ)) (ξ₁ xp : ι → ℝ) : ι → ℝ := fun i ↦ ξ₁ i - K xp i

/-- Auxiliary vector $\xi_9 = \xi_2 - x_p$. -/
def xi9 {ι : Type*} (ξ₂ xp : ι → ℝ) : ι → ℝ := fun i ↦ ξ₂ i - xp i

/-- Auxiliary vector $\xi_{10} = \xi_3 - \nabla^\alpha x_p$. -/
def xi10 {ι κ : Type*} (D : (ι → ℝ) → (κ → ℝ)) (ξ₃ : κ → ℝ) (xp : ι → ℝ) : κ → ℝ :=
  fun i ↦ ξ₃ i - D xp i

/-- Quadratic subproblem objective for $x_p$. -/
noncomputable def xpSubproblemObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ η β ρ : ℝ) (K : (ι → ℝ) → (ι → ℝ)) (D : (ι → ℝ) → (κ → ℝ))
    (ξ₄ ξ₅ : ι → ℝ) (ξ₆ : κ → ℝ) (ξ₇ : ι → ℝ) (xp : ι → ℝ) : ℝ :=
  (γ / 2) * l2NormSq (fun i ↦ K xp i - ξ₄ i) + (η / 2) * l2NormSq (fun i ↦ xp i - ξ₅ i) +
    (β / 2) * l2NormSq (fun i ↦ D xp i - ξ₆ i) + (ρ / 2) * l2NormSq (fun i ↦ xp i - ξ₇ i)

/-- Quadratic subproblem objective for $\widehat{x}_p$. -/
noncomputable def xpHatSubproblemObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ η β : ℝ) (K : (ι → ℝ) → (ι → ℝ)) (D : (ι → ℝ) → (κ → ℝ))
    (ξ₈ ξ₉ : ι → ℝ) (ξ₁₀ : κ → ℝ) (xpHat : ι → ℝ) : ℝ :=
  (γ / 2) * l2NormSq (fun i ↦ K xpHat i - ξ₈ i) + (η / 2) * l2NormSq (fun i ↦ xpHat i - ξ₉ i) +
    (β / 2) * l2NormSq (fun i ↦ D xpHat i - ξ₁₀ i)

/-- For additive operators $K$ and $D$, substituting $x = x_p + \widehat{x}_p$ into the first
three quadratic terms of `xAuxSubproblemObj` yields `xpHatSubproblemObj`. -/
theorem xpHatSubproblemObj_eq_three_terms {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ η β : ℝ) (K : (ι → ℝ) → (ι → ℝ)) (D : (ι → ℝ) → (κ → ℝ))
    (hK_add : ∀ a b, K (a + b) = K a + K b) (hD_add : ∀ a b, D (a + b) = D a + D b)
    (ξ₁ ξ₂ : ι → ℝ) (ξ₃ : κ → ℝ) (xp xpHat : ι → ℝ) :
    xpHatSubproblemObj γ η β K D (xi8 K ξ₁ xp) (xi9 ξ₂ xp) (xi10 D ξ₃ xp) xpHat =
      (γ / 2) * l2NormSq (fun i ↦ K (xp + xpHat) i - ξ₁ i) +
        (η / 2) * l2NormSq (fun i ↦ (xp + xpHat) i - ξ₂ i) +
        (β / 2) * l2NormSq (fun i ↦ D (xp + xpHat) i - ξ₃ i) := by
  unfold xpHatSubproblemObj xi8 xi9 xi10
  have h1 : (fun i ↦ K xpHat i - (ξ₁ i - K xp i)) = fun i ↦ K (xp + xpHat) i - ξ₁ i := by
    rw [hK_add]; ext i; change K xpHat i - (ξ₁ i - K xp i) = (K xp i + K xpHat i) - ξ₁ i; ring
  have h2 : (fun i ↦ xpHat i - (ξ₂ i - xp i)) = fun i ↦ (xp + xpHat) i - ξ₂ i := by
    ext i; change xpHat i - (ξ₂ i - xp i) = (xp i + xpHat i) - ξ₂ i; ring
  have h3 : (fun i ↦ D xpHat i - (ξ₃ i - D xp i)) = fun i ↦ D (xp + xpHat) i - ξ₃ i := by
    rw [hD_add]; ext i; change D xpHat i - (ξ₃ i - D xp i) = (D xp i + D xpHat i) - ξ₃ i; ring
  rw [h1, h2, h3]

/-- Left-hand side $(\gamma K^T K + (\eta + \rho) I + \beta D^T D) x_p$ of the $x_p$ normal
equation. -/
def xpNormalLHS {ι κ : Type*} (γ η ρ β : ℝ)
    (K KT : (ι → ℝ) → (ι → ℝ)) (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (xp : ι → ℝ) : ι → ℝ := fun i ↦ γ * KT (K xp) i + (η + ρ) * xp i + β * DT (D xp) i

/-- Right-hand side $\gamma K^T \xi_4 + \eta \xi_5 + \beta D^T \xi_6 + \rho \xi_7$ of the $x_p$
normal equation. -/
def xpNormalRHS {ι κ : Type*} (γ η ρ β : ℝ)
    (KT : (ι → ℝ) → (ι → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (ξ₄ ξ₅ : ι → ℝ) (ξ₆ : κ → ℝ) (ξ₇ : ι → ℝ) : ι → ℝ :=
  fun i ↦ γ * KT ξ₄ i + η * ξ₅ i + β * DT ξ₆ i + ρ * ξ₇ i

/-- Left-hand side $(\gamma K^T K + \eta I + \beta D^T D) \widehat{x}_p$ of the $\widehat{x}_p$
normal equation. -/
def xpHatNormalLHS {ι κ : Type*} (γ η β : ℝ)
    (K KT : (ι → ℝ) → (ι → ℝ)) (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (xpHat : ι → ℝ) : ι → ℝ := fun i ↦ γ * KT (K xpHat) i + η * xpHat i + β * DT (D xpHat) i

/-- Right-hand side $\gamma K^T \xi_8 + \eta \xi_9 + \beta D^T \xi_{10}$ of the $\widehat{x}_p$
normal equation. -/
def xpHatNormalRHS {ι κ : Type*} (γ η β : ℝ)
    (KT : (ι → ℝ) → (ι → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (ξ₈ ξ₉ : ι → ℝ) (ξ₁₀ : κ → ℝ) : ι → ℝ := fun i ↦ γ * KT ξ₈ i + η * ξ₉ i + β * DT ξ₁₀ i

private theorem quadTerm_eq {ι τ : Type*} [Fintype ι] [Fintype τ]
    (A : (ι → ℝ) → (τ → ℝ)) (AT : (τ → ℝ) → (ι → ℝ))
    (hA_sub : ∀ u v, A (u - v) = A u - A v) (hAT_sub : ∀ w₁ w₂, AT (w₁ - w₂) = AT w₁ - AT w₂)
    (hadj : ∀ u w, vecInner (A u) w = vecInner u (AT w)) (ξ : τ → ℝ) (u x : ι → ℝ) :
    l2NormSq (fun j ↦ A u j - ξ j) =
      l2NormSq (fun j ↦ A x j - ξ j) + l2NormSq (A (u - x)) +
        2 * vecInner (u - x) (fun i ↦ AT (A x) i - AT ξ i) := by
  have h1 := l2NormSq_sub_l2NormSq_eq (fun j ↦ A u j - ξ j) (fun j ↦ A x j - ξ j)
  have hdiff : (fun j ↦ (A u j - ξ j) - (A x j - ξ j)) = A (u - x) := by
    rw [hA_sub]; ext j; change (A u j - ξ j) - (A x j - ξ j) = A u j - A x j; ring
  have hAT : AT (fun j ↦ A x j - ξ j) = fun i ↦ AT (A x) i - AT ξ i := hAT_sub (A x) ξ
  rw [hdiff, hadj (u - x) (fun j ↦ A x j - ξ j), hAT] at h1; linarith

/-- Exact quadratic Taylor expansion of `xpSubproblemObj` around any vector `xp`. -/
theorem xpSubproblemObj_sub_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ η β ρ : ℝ) (K KT : (ι → ℝ) → (ι → ℝ))
    (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (hK_sub : ∀ u v, K (u - v) = K u - K v) (hKT_sub : ∀ w₁ w₂, KT (w₁ - w₂) = KT w₁ - KT w₂)
    (hK_adj : ∀ u w, vecInner (K u) w = vecInner u (KT w))
    (hD_sub : ∀ u v, D (u - v) = D u - D v) (hDT_sub : ∀ w₁ w₂, DT (w₁ - w₂) = DT w₁ - DT w₂)
    (hD_adj : ∀ u w, vecInner (D u) w = vecInner u (DT w))
    (ξ₄ ξ₅ : ι → ℝ) (ξ₆ : κ → ℝ) (ξ₇ : ι → ℝ) (u xp : ι → ℝ) :
    xpSubproblemObj γ η β ρ K D ξ₄ ξ₅ ξ₆ ξ₇ u - xpSubproblemObj γ η β ρ K D ξ₄ ξ₅ ξ₆ ξ₇ xp =
      (γ / 2) * l2NormSq (K (u - xp)) + ((η + ρ) / 2) * l2NormSq (u - xp) +
        (β / 2) * l2NormSq (D (u - xp)) +
        vecInner (u - xp)
          (fun i ↦ xpNormalLHS γ η ρ β K KT D DT xp i -
            xpNormalRHS γ η ρ β KT DT ξ₄ ξ₅ ξ₆ ξ₇ i) := by
  unfold xpSubproblemObj xpNormalLHS xpNormalRHS
  have hK := quadTerm_eq K KT hK_sub hKT_sub hK_adj ξ₄ u xp
  have hI₁ := quadTerm_eq id id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ξ₅ u xp
  have hD := quadTerm_eq D DT hD_sub hDT_sub hD_adj ξ₆ u xp
  have hI₂ := quadTerm_eq id id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ξ₇ u xp
  dsimp only [id] at hI₁ hI₂
  have hvec : vecInner (u - xp)
      (fun i ↦ (γ * KT (K xp) i + (η + ρ) * xp i + β * DT (D xp) i) -
        (γ * KT ξ₄ i + η * ξ₅ i + β * DT ξ₆ i + ρ * ξ₇ i)) =
      γ * vecInner (u - xp) (fun i ↦ KT (K xp) i - KT ξ₄ i) +
        η * vecInner (u - xp) (fun i ↦ xp i - ξ₅ i) +
        β * vecInner (u - xp) (fun i ↦ DT (D xp) i - DT ξ₆ i) +
        ρ * vecInner (u - xp) (fun i ↦ xp i - ξ₇ i) := by
    unfold vecInner
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hK, hI₁, hD, hI₂, hvec]; ring

/-- Any solution `xp` of the normal equation
$(\gamma K^T K + (\eta + \rho) I + \beta D^T D) x_p =
\gamma K^T \xi_4 + \eta \xi_5 + \beta D^T \xi_6 + \rho \xi_7$
is the unique global minimizer of `xpSubproblemObj` for $\gamma \ge 0$, $\eta + \rho > 0$,
$\beta \ge 0$. -/
theorem xpSubproblemObj_min_of_normalEq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {γ η β ρ : ℝ} (hγ : 0 ≤ γ) (hηρ : 0 ≤ η + ρ) (hβ : 0 ≤ β)
    (K KT : (ι → ℝ) → (ι → ℝ)) (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (hK_sub : ∀ u v, K (u - v) = K u - K v) (hKT_sub : ∀ w₁ w₂, KT (w₁ - w₂) = KT w₁ - KT w₂)
    (hK_adj : ∀ u w, vecInner (K u) w = vecInner u (KT w))
    (hD_sub : ∀ u v, D (u - v) = D u - D v) (hDT_sub : ∀ w₁ w₂, DT (w₁ - w₂) = DT w₁ - DT w₂)
    (hD_adj : ∀ u w, vecInner (D u) w = vecInner u (DT w))
    (ξ₄ ξ₅ : ι → ℝ) (ξ₆ : κ → ℝ) (ξ₇ : ι → ℝ) (u xp : ι → ℝ)
    (hnorm : xpNormalLHS γ η ρ β K KT D DT xp = xpNormalRHS γ η ρ β KT DT ξ₄ ξ₅ ξ₆ ξ₇) :
    xpSubproblemObj γ η β ρ K D ξ₄ ξ₅ ξ₆ ξ₇ xp + ((η + ρ) / 2) * l2NormSq (u - xp) ≤
      xpSubproblemObj γ η β ρ K D ξ₄ ξ₅ ξ₆ ξ₇ u := by
  have hexp := xpSubproblemObj_sub_eq γ η β ρ K KT D DT
    hK_sub hKT_sub hK_adj hD_sub hDT_sub hD_adj ξ₄ ξ₅ ξ₆ ξ₇ u xp
  have hzero : (fun i ↦ xpNormalLHS γ η ρ β K KT D DT xp i -
      xpNormalRHS γ η ρ β KT DT ξ₄ ξ₅ ξ₆ ξ₇ i) = 0 := by
    ext i; rw [congrFun hnorm i, sub_self]; rfl
  rw [hzero, vecInner_zero_right, add_zero] at hexp
  have hK_nonneg : 0 ≤ (γ / 2) * l2NormSq (K (u - xp)) :=
    mul_nonneg (by linarith) (l2NormSq_nonneg _)
  have hD_nonneg : 0 ≤ (β / 2) * l2NormSq (D (u - xp)) :=
    mul_nonneg (by linarith) (l2NormSq_nonneg _)
  have hI_nonneg : 0 ≤ ((η + ρ) / 2) * l2NormSq (u - xp) :=
    mul_nonneg (by linarith) (l2NormSq_nonneg _)
  linarith

/-- Exact quadratic Taylor expansion of `xpHatSubproblemObj` around any vector `xpHat`. -/
theorem xpHatSubproblemObj_sub_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ η β : ℝ) (K KT : (ι → ℝ) → (ι → ℝ))
    (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (hK_sub : ∀ u v, K (u - v) = K u - K v) (hKT_sub : ∀ w₁ w₂, KT (w₁ - w₂) = KT w₁ - KT w₂)
    (hK_adj : ∀ u w, vecInner (K u) w = vecInner u (KT w))
    (hD_sub : ∀ u v, D (u - v) = D u - D v) (hDT_sub : ∀ w₁ w₂, DT (w₁ - w₂) = DT w₁ - DT w₂)
    (hD_adj : ∀ u w, vecInner (D u) w = vecInner u (DT w))
    (ξ₈ ξ₉ : ι → ℝ) (ξ₁₀ : κ → ℝ) (u xpHat : ι → ℝ) :
    xpHatSubproblemObj γ η β K D ξ₈ ξ₉ ξ₁₀ u - xpHatSubproblemObj γ η β K D ξ₈ ξ₉ ξ₁₀ xpHat =
      (γ / 2) * l2NormSq (K (u - xpHat)) + (η / 2) * l2NormSq (u - xpHat) +
        (β / 2) * l2NormSq (D (u - xpHat)) +
        vecInner (u - xpHat)
          (fun i ↦ xpHatNormalLHS γ η β K KT D DT xpHat i -
            xpHatNormalRHS γ η β KT DT ξ₈ ξ₉ ξ₁₀ i) := by
  unfold xpHatSubproblemObj xpHatNormalLHS xpHatNormalRHS
  have hK := quadTerm_eq K KT hK_sub hKT_sub hK_adj ξ₈ u xpHat
  have hI := quadTerm_eq id id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ξ₉ u xpHat
  have hD := quadTerm_eq D DT hD_sub hDT_sub hD_adj ξ₁₀ u xpHat
  dsimp only [id] at hI
  have hvec : vecInner (u - xpHat)
      (fun i ↦ (γ * KT (K xpHat) i + η * xpHat i + β * DT (D xpHat) i) -
        (γ * KT ξ₈ i + η * ξ₉ i + β * DT ξ₁₀ i)) =
      γ * vecInner (u - xpHat) (fun i ↦ KT (K xpHat) i - KT ξ₈ i) +
        η * vecInner (u - xpHat) (fun i ↦ xpHat i - ξ₉ i) +
        β * vecInner (u - xpHat) (fun i ↦ DT (D xpHat) i - DT ξ₁₀ i) := by
    unfold vecInner
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hK, hI, hD, hvec]; ring

/-- Any solution `xpHat` of the normal equation
$(\gamma K^T K + \eta I + \beta D^T D) \widehat{x}_p =
\gamma K^T \xi_8 + \eta \xi_9 + \beta D^T \xi_{10}$
is the unique global minimizer of `xpHatSubproblemObj` for $\gamma \ge 0$, $\eta > 0$,
$\beta \ge 0$. -/
theorem xpHatSubproblemObj_min_of_normalEq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {γ η β : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (K KT : (ι → ℝ) → (ι → ℝ)) (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (hK_sub : ∀ u v, K (u - v) = K u - K v) (hKT_sub : ∀ w₁ w₂, KT (w₁ - w₂) = KT w₁ - KT w₂)
    (hK_adj : ∀ u w, vecInner (K u) w = vecInner u (KT w))
    (hD_sub : ∀ u v, D (u - v) = D u - D v) (hDT_sub : ∀ w₁ w₂, DT (w₁ - w₂) = DT w₁ - DT w₂)
    (hD_adj : ∀ u w, vecInner (D u) w = vecInner u (DT w))
    (ξ₈ ξ₉ : ι → ℝ) (ξ₁₀ : κ → ℝ) (u xpHat : ι → ℝ)
    (hnorm : xpHatNormalLHS γ η β K KT D DT xpHat = xpHatNormalRHS γ η β KT DT ξ₈ ξ₉ ξ₁₀) :
    xpHatSubproblemObj γ η β K D ξ₈ ξ₉ ξ₁₀ xpHat + (η / 2) * l2NormSq (u - xpHat) ≤
      xpHatSubproblemObj γ η β K D ξ₈ ξ₉ ξ₁₀ u := by
  have hexp := xpHatSubproblemObj_sub_eq γ η β K KT D DT
    hK_sub hKT_sub hK_adj hD_sub hDT_sub hD_adj ξ₈ ξ₉ ξ₁₀ u xpHat
  have hzero : (fun i ↦ xpHatNormalLHS γ η β K KT D DT xpHat i -
      xpHatNormalRHS γ η β KT DT ξ₈ ξ₉ ξ₁₀ i) = 0 := by
    ext i; rw [congrFun hnorm i, sub_self]; rfl
  rw [hzero, vecInner_zero_right, add_zero] at hexp
  have hK_nonneg : 0 ≤ (γ / 2) * l2NormSq (K (u - xpHat)) :=
    mul_nonneg (by linarith) (l2NormSq_nonneg _)
  have hD_nonneg : 0 ≤ (β / 2) * l2NormSq (D (u - xpHat)) :=
    mul_nonneg (by linarith) (l2NormSq_nonneg _)
  have hI_nonneg : 0 ≤ (η / 2) * l2NormSq (u - xpHat) :=
    mul_nonneg (by linarith) (l2NormSq_nonneg _)
  linarith

/-! ### Fourier-Domain Closed-Form Updates for $x_p$ and $\widehat{x}_p$ -/

/-- Frequency-domain denominator
$\gamma |F(k)(\omega)|^2 + \eta + \rho + \beta |F(\nabla^\alpha)(\omega)|^2$ for $x_p$. -/
def xpFourierDenom {ι : Type*} (γ η ρ β : ℝ) (fkSq fdSq : ι → ℝ) (ω : ι) : ℝ :=
  γ * fkSq ω + η + ρ + β * fdSq ω

/-- Frequency-domain denominator
$\gamma |F(k)(\omega)|^2 + \eta + \beta |F(\nabla^\alpha)(\omega)|^2$ for $\widehat{x}_p$. -/
def xpHatFourierDenom {ι : Type*} (γ η β : ℝ) (fkSq fdSq : ι → ℝ) (ω : ι) : ℝ :=
  γ * fkSq ω + η + β * fdSq ω

theorem xpFourierDenom_pos {ι : Type*} {γ η ρ β : ℝ} {fkSq fdSq : ι → ℝ}
    (hγ : 0 ≤ γ) (hηρ : 0 < η + ρ) (hβ : 0 ≤ β)
    (hfk : ∀ ω, 0 ≤ fkSq ω) (hfd : ∀ ω, 0 ≤ fdSq ω) (ω : ι) :
    0 < xpFourierDenom γ η ρ β fkSq fdSq ω := by
  unfold xpFourierDenom
  have h1 : 0 ≤ γ * fkSq ω := mul_nonneg hγ (hfk ω)
  have h2 : 0 ≤ β * fdSq ω := mul_nonneg hβ (hfd ω)
  linarith

theorem xpHatFourierDenom_pos {ι : Type*} {γ η β : ℝ} {fkSq fdSq : ι → ℝ}
    (hγ : 0 ≤ γ) (hη : 0 < η) (hβ : 0 ≤ β)
    (hfk : ∀ ω, 0 ≤ fkSq ω) (hfd : ∀ ω, 0 ≤ fdSq ω) (ω : ι) :
    0 < xpHatFourierDenom γ η β fkSq fdSq ω := by
  unfold xpHatFourierDenom
  have h1 : 0 ≤ γ * fkSq ω := mul_nonneg hγ (hfk ω)
  have h2 : 0 ≤ β * fdSq ω := mul_nonneg hβ (hfd ω)
  linarith

/-- Closed-form Fourier update for $x_p$. -/
noncomputable def xpFourierUpdate {ι : Type*} (γ η ρ β : ℝ)
    (F Finv : (ι → ℝ) → (ι → ℝ)) (fkSq fdSq : ι → ℝ) (kTξ₄ ξ₅ dTξ₆ ξ₇ : ι → ℝ) : ι → ℝ :=
  Finv (fun ω ↦
    (γ * F kTξ₄ ω + η * F ξ₅ ω + β * F dTξ₆ ω + ρ * F ξ₇ ω) /
      xpFourierDenom γ η ρ β fkSq fdSq ω)

/-- Closed-form Fourier update for $\widehat{x}_p$. -/
noncomputable def xpHatFourierUpdate {ι : Type*} (γ η β : ℝ)
    (F Finv : (ι → ℝ) → (ι → ℝ)) (fkSq fdSq : ι → ℝ) (kTξ₈ ξ₉ dTξ₁₀ : ι → ℝ) : ι → ℝ :=
  Finv (fun ω ↦
    (γ * F kTξ₈ ω + η * F ξ₉ ω + β * F dTξ₁₀ ω) / xpHatFourierDenom γ η β fkSq fdSq ω)

/-- Under any invertible linear transform pair $(F, F^{-1})$ that diagonalizes $K^T K$ with symbol
`fkSq` and $D^T D$ with symbol `fdSq`, `xpFourierUpdate` solves the normal equation
$\mathrm{xpNormalLHS} = \mathrm{xpNormalRHS}$ exactly. -/
theorem xpFourierUpdate_solves_normalEq {ι κ : Type*}
    (γ η ρ β : ℝ) (K KT : (ι → ℝ) → (ι → ℝ))
    (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (F Finv : (ι → ℝ) → (ι → ℝ)) (fkSq fdSq : ι → ℝ)
    (hFinvF : ∀ u, Finv (F u) = u) (hFFinv : ∀ u, F (Finv u) = u)
    (hF_add : ∀ u v ω, F (fun i ↦ u i + v i) ω = F u ω + F v ω)
    (hF_smul : ∀ c u ω, F (fun i ↦ c * u i) ω = c * F u ω)
    (hF_KTK : ∀ u ω, F (KT (K u)) ω = fkSq ω * F u ω)
    (hF_DTD : ∀ u ω, F (DT (D u)) ω = fdSq ω * F u ω)
    (hdenom : ∀ ω, xpFourierDenom γ η ρ β fkSq fdSq ω ≠ 0)
    (ξ₄ ξ₅ : ι → ℝ) (ξ₆ : κ → ℝ) (ξ₇ : ι → ℝ) :
    let xp := xpFourierUpdate γ η ρ β F Finv fkSq fdSq (KT ξ₄) ξ₅ (DT ξ₆) ξ₇
    xpNormalLHS γ η ρ β K KT D DT xp = xpNormalRHS γ η ρ β KT DT ξ₄ ξ₅ ξ₆ ξ₇ := by
  intro xp
  rw [← hFinvF (xpNormalLHS γ η ρ β K KT D DT xp),
    ← hFinvF (xpNormalRHS γ η ρ β KT DT ξ₄ ξ₅ ξ₆ ξ₇)]
  congr 1; ext ω; unfold xpNormalLHS xpNormalRHS
  rw [hF_add, hF_add, hF_smul, hF_smul, hF_smul, hF_KTK, hF_DTD]
  rw [hF_add, hF_add, hF_add, hF_smul, hF_smul, hF_smul, hF_smul]
  set num := γ * F (KT ξ₄) ω + η * F ξ₅ ω + β * F (DT ξ₆) ω + ρ * F ξ₇ ω
  have hFxp : F xp ω = num / xpFourierDenom γ η ρ β fkSq fdSq ω := by
    unfold xp xpFourierUpdate; rw [hFFinv]
  rw [hFxp]
  have hfactor : γ * (fkSq ω * (num / xpFourierDenom γ η ρ β fkSq fdSq ω)) +
      (η + ρ) * (num / xpFourierDenom γ η ρ β fkSq fdSq ω) +
      β * (fdSq ω * (num / xpFourierDenom γ η ρ β fkSq fdSq ω)) =
      xpFourierDenom γ η ρ β fkSq fdSq ω * (num / xpFourierDenom γ η ρ β fkSq fdSq ω) := by
    unfold xpFourierDenom; ring
  rw [hfactor, mul_div_cancel₀ _ (hdenom ω)]

/-- Under any invertible linear transform pair $(F, F^{-1})$ that diagonalizes $K^T K$ with symbol
`fkSq` and $D^T D$ with symbol `fdSq`, `xpHatFourierUpdate` solves the normal equation
$\mathrm{xpHatNormalLHS} = \mathrm{xpHatNormalRHS}$ exactly. -/
theorem xpHatFourierUpdate_solves_normalEq {ι κ : Type*}
    (γ η β : ℝ) (K KT : (ι → ℝ) → (ι → ℝ))
    (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (F Finv : (ι → ℝ) → (ι → ℝ)) (fkSq fdSq : ι → ℝ)
    (hFinvF : ∀ u, Finv (F u) = u) (hFFinv : ∀ u, F (Finv u) = u)
    (hF_add : ∀ u v ω, F (fun i ↦ u i + v i) ω = F u ω + F v ω)
    (hF_smul : ∀ c u ω, F (fun i ↦ c * u i) ω = c * F u ω)
    (hF_KTK : ∀ u ω, F (KT (K u)) ω = fkSq ω * F u ω)
    (hF_DTD : ∀ u ω, F (DT (D u)) ω = fdSq ω * F u ω)
    (hdenom : ∀ ω, xpHatFourierDenom γ η β fkSq fdSq ω ≠ 0)
    (ξ₈ ξ₉ : ι → ℝ) (ξ₁₀ : κ → ℝ) :
    let xpHat := xpHatFourierUpdate γ η β F Finv fkSq fdSq (KT ξ₈) ξ₉ (DT ξ₁₀)
    xpHatNormalLHS γ η β K KT D DT xpHat = xpHatNormalRHS γ η β KT DT ξ₈ ξ₉ ξ₁₀ := by
  intro xpHat
  rw [← hFinvF (xpHatNormalLHS γ η β K KT D DT xpHat),
    ← hFinvF (xpHatNormalRHS γ η β KT DT ξ₈ ξ₉ ξ₁₀)]
  congr 1; ext ω; unfold xpHatNormalLHS xpHatNormalRHS
  rw [hF_add, hF_add, hF_smul, hF_smul, hF_smul, hF_KTK, hF_DTD]
  rw [hF_add, hF_add, hF_smul, hF_smul, hF_smul]
  set num := γ * F (KT ξ₈) ω + η * F ξ₉ ω + β * F (DT ξ₁₀) ω
  have hFxpHat : F xpHat ω = num / xpHatFourierDenom γ η β fkSq fdSq ω := by
    unfold xpHat xpHatFourierUpdate; rw [hFFinv]
  rw [hFxpHat]
  have hfactor : γ * (fkSq ω * (num / xpHatFourierDenom γ η β fkSq fdSq ω)) +
      η * (num / xpHatFourierDenom γ η β fkSq fdSq ω) +
      β * (fdSq ω * (num / xpHatFourierDenom γ η β fkSq fdSq ω)) =
      xpHatFourierDenom γ η β fkSq fdSq ω * (num / xpHatFourierDenom γ η β fkSq fdSq ω) := by
    unfold xpHatFourierDenom; ring
  rw [hfactor, mul_div_cancel₀ _ (hdenom ω)]

/-! ### Section 3.2(c): The $n$-Subproblem and $\ell_0$ Hard-Thresholding -/

/-- Scalar $\ell_0$ hard-thresholding operator returning $a$ when $a^2 \ge \tau$ and $0$
otherwise. -/
noncomputable def hardThreshold (τ a : ℝ) : ℝ := if τ ≤ a ^ 2 then a else 0

@[simp, grind =]
theorem hardThreshold_of_le {τ a : ℝ} (h : τ ≤ a ^ 2) : hardThreshold τ a = a := by
  simp [hardThreshold, h]

@[simp, grind =]
theorem hardThreshold_of_lt {τ a : ℝ} (h : a ^ 2 < τ) : hardThreshold τ a = 0 := by
  simp [hardThreshold, not_le_of_gt h]

/-- Coordinatewise 1D $\ell_0$-proximal optimality of `hardThreshold (2 * lam / ρ) a`:
for $\lambda \ge 0$ and $\rho > 0$, `hardThreshold (2 * lam / ρ) a` minimizes
$u \mapsto \lambda \mathbf{1}_{u \neq 0} + \frac{\rho}{2}(u - a)^2$ over all $u \in \mathbb{R}$. -/
theorem l0ProxCoord_min_of_hardThreshold {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    (a u : ℝ) :
    let nstar := hardThreshold (2 * lam / ρ) a
    lam * (if nstar = 0 then 0 else 1) + (ρ / 2) * (nstar - a) ^ 2 ≤
      lam * (if u = 0 then 0 else 1) + (ρ / 2) * (u - a) ^ 2 := by
  intro nstar
  have hcancel : (ρ / 2) * (2 * lam / ρ) = lam := by field_simp [hρ.ne']
  by_cases hτ : 2 * lam / ρ ≤ a ^ 2
  · have hn : nstar = a := hardThreshold_of_le hτ
    rw [hn, sub_self]
    have hlam_bound : lam * (if a = 0 then 0 else 1) ≤ lam := by split_ifs <;> linarith
    by_cases hu : u = 0
    · subst hu
      have hmul : (ρ / 2) * (2 * lam / ρ) ≤ (ρ / 2) * a ^ 2 :=
        mul_le_mul_of_nonneg_left hτ (by linarith)
      simp only [↓reduceIte]; linarith
    · simp only [hu, ↓reduceIte]
      have hsq : 0 ≤ (ρ / 2) * (u - a) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
  · have hlt : a ^ 2 < 2 * lam / ρ := not_le.mp hτ
    have hn : nstar = 0 := hardThreshold_of_lt hlt
    rw [hn]
    by_cases hu : u = 0
    · subst hu; exact le_rfl
    · simp only [hu, ↓reduceIte]
      have hmul : (ρ / 2) * a ^ 2 < (ρ / 2) * (2 * lam / ρ) :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      have hsq : 0 ≤ (ρ / 2) * (u - a) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith

/-- Closed-form update for the $n$-subproblem via hard-thresholding of $P_w(x)$ at threshold
$2\lambda / \rho$. -/
noncomputable def nUpdate {ω_P : Type*} (lam ρ : ℝ) (pw : ω_P → ℝ) : ω_P → ℝ :=
  fun i ↦ hardThreshold (2 * lam / ρ) (pw i)

@[simp, grind =]
theorem nUpdate_apply {ω_P : Type*} (lam ρ : ℝ) (pw : ω_P → ℝ) (i : ω_P) :
    nUpdate lam ρ pw i = hardThreshold (2 * lam / ρ) (pw i) := rfl

/-- Exact global optimality of `nUpdate` for the $n$-subproblem
$\min_n \lambda \|n\|_0 + \frac{\rho}{2}\|n - P_w(x)\|_2^2$. -/
theorem nSubproblem_min_of_nUpdate {ω_P : Type*} [Fintype ω_P]
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) (pw n : ω_P → ℝ) :
    lam * l0Norm (nUpdate lam ρ pw) +
      (ρ / 2) * l2NormSq (fun i ↦ nUpdate lam ρ pw i - pw i) ≤
      lam * l0Norm n + (ρ / 2) * l2NormSq (fun i ↦ n i - pw i) := by
  unfold l0Norm l2NormSq nUpdate
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ l0ProxCoord_min_of_hardThreshold hlam hρ (pw i) (n i)

/-! ### Section 3.2(d): The $z$-Subproblem, Soft-Shrinkage, and Multiplier-Omission Analysis -/

/-- Soft-shrinkage operator $\mathrm{shrink}(a, b) = \mathrm{sign}(a) \max(|a| - b, 0)$. -/
noncomputable def shrink (a b : ℝ) : ℝ := Real.sign a * max (|a| - b) 0

@[simp, grind =]
theorem shrink_zero_left (b : ℝ) : shrink 0 b = 0 := by simp [shrink]

theorem shrink_of_abs_le {a b : ℝ} (h : |a| ≤ b) : shrink a b = 0 := by
  unfold shrink; rw [max_eq_right (sub_nonpos.mpr h), mul_zero]

theorem shrink_of_ge {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) : shrink a b = a - b := by
  rcases eq_or_lt_of_le (hb.trans ha) with rfl | hpos
  · have hb0 : b = 0 := le_antisymm ha hb
    subst hb0; simp [shrink]
  · unfold shrink
    rw [Real.sign_of_pos hpos, abs_of_pos hpos, max_eq_left (sub_nonneg.mpr ha), one_mul]

theorem shrink_of_le_neg {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ -b) : shrink a b = a + b := by
  have hneg : a ≤ 0 := ha.trans (neg_nonpos.mpr hb)
  rcases eq_or_lt_of_le hneg with rfl | hlt
  · have hb0 : b = 0 := le_antisymm (by linarith) hb
    subst hb0; simp [shrink]
  · unfold shrink
    have habs : b ≤ |a| := by rw [abs_of_neg hlt]; linarith
    rw [Real.sign_of_neg hlt, max_eq_left (sub_nonneg.mpr habs), abs_of_neg hlt]; ring

/-- 1D $\ell_1$-proximal strong-convexity inequality: for every $\beta > 0$ and
$a, z \in \mathbb{R}$, setting $z^* = \mathrm{shrink}(a, \beta^{-1})$,
$|z^*| + \frac{\beta}{2}(a - z^*)^2 + \frac{\beta}{2}(z - z^*)^2 \le
|z| + \frac{\beta}{2}(a - z)^2$. -/
theorem l1Prox_min_of_shrink {β : ℝ} (hβ : 0 < β) (a z : ℝ) :
    let zstar := shrink a β⁻¹
    |zstar| + (β / 2) * (a - zstar) ^ 2 + (β / 2) * (z - zstar) ^ 2 ≤
      |z| + (β / 2) * (a - z) ^ 2 := by
  intro zstar
  have hβ_inv_nonneg : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ.le
  have hquad : (β / 2) * (a - z) ^ 2 -
      ((β / 2) * (a - zstar) ^ 2 + (β / 2) * (z - zstar) ^ 2) =
      β * (a - zstar) * (zstar - z) := by ring
  suffices hsub : |zstar| - |z| ≤ β * (a - zstar) * (zstar - z) by linarith
  rcases le_or_gt (|a|) β⁻¹ with habs | habs
  · have hzstar : zstar = 0 := shrink_of_abs_le habs
    rw [hzstar, abs_zero, zero_sub, sub_zero, zero_sub, mul_neg]
    have hmul : |β * a| ≤ 1 := by
      rw [abs_mul, abs_of_pos hβ]
      calc
        β * |a| ≤ β * β⁻¹ := mul_le_mul_of_nonneg_left habs hβ.le
        _ = 1 := mul_inv_cancel₀ hβ.ne'
    have hprod : β * a * z ≤ |z| := by
      calc
        β * a * z ≤ |β * a * z| := le_abs_self _
        _ = |β * a| * |z| := abs_mul (β * a) z
        _ ≤ 1 * |z| := mul_le_mul_of_nonneg_right hmul (abs_nonneg z)
        _ = |z| := one_mul _
    linarith
  · rcases le_or_gt 0 a with ha_nonneg | ha_neg
    · rw [abs_of_nonneg ha_nonneg] at habs
      have hzstar : zstar = a - β⁻¹ := shrink_of_ge hβ_inv_nonneg habs.le
      have hzstar_pos : 0 < zstar := by rw [hzstar]; linarith
      have hba : β * (a - zstar) = 1 := by rw [hzstar, sub_sub_cancel, mul_inv_cancel₀ hβ.ne']
      rw [abs_of_pos hzstar_pos, hba, one_mul]
      have hz_abs : z ≤ |z| := le_abs_self z
      linarith
    · rw [abs_of_neg ha_neg] at habs
      have ha_le : a ≤ -β⁻¹ := by linarith
      have hzstar : zstar = a + β⁻¹ := shrink_of_le_neg hβ_inv_nonneg ha_le
      have hzstar_neg : zstar < 0 := by rw [hzstar]; linarith
      have hba : β * (a - zstar) = -1 := by
        have hsub : a - zstar = -β⁻¹ := by rw [hzstar]; ring
        rw [hsub, mul_neg, mul_inv_cancel₀ hβ.ne']
      rw [abs_of_neg hzstar_neg, hba]
      have hz_abs : -z ≤ |z| := neg_le_abs z
      linarith

/-- Objective of the $z$-subproblem:
$\|z\|_l + \frac{\beta}{2}\|\nabla^\alpha x - z + \beta^{-1} p_3\|_2^2$. -/
noncomputable def zSubproblemObj {κ : Type*} [Fintype κ]
    (l : ℕ) (β : ℝ) (gradX p₃ z : κ → ℝ) : ℝ :=
  lpPenalty l z + (β / 2) * l2NormSq (fun i ↦ gradX i - z i + β⁻¹ * p₃ i)

/-- Repaired multiplier-aware soft-shrinkage update for the $l = 1$ $z$-subproblem. -/
noncomputable def zUpdateL1 {κ : Type*} (β : ℝ) (gradX p₃ : κ → ℝ) : κ → ℝ :=
  fun i ↦ shrink (gradX i + β⁻¹ * p₃ i) β⁻¹

@[simp, grind =]
theorem zUpdateL1_apply {κ : Type*} (β : ℝ) (gradX p₃ : κ → ℝ) (i : κ) :
    zUpdateL1 β gradX p₃ i = shrink (gradX i + β⁻¹ * p₃ i) β⁻¹ := rfl

/-- Repaired multiplier-aware hard-thresholding update for the $l = 0$ $z$-subproblem. -/
noncomputable def zUpdateL0 {κ : Type*} (β : ℝ) (gradX p₃ : κ → ℝ) : κ → ℝ :=
  fun i ↦ hardThreshold (2 / β) (gradX i + β⁻¹ * p₃ i)

@[simp, grind =]
theorem zUpdateL0_apply {κ : Type*} (β : ℝ) (gradX p₃ : κ → ℝ) (i : κ) :
    zUpdateL0 β gradX p₃ i = hardThreshold (2 / β) (gradX i + β⁻¹ * p₃ i) := rfl

/-- Exact global unique optimality of `zUpdateL1` for the $l = 1$ $z$-subproblem. -/
theorem zSubproblemL1_min_of_zUpdateL1 {κ : Type*} [Fintype κ]
    {β : ℝ} (hβ : 0 < β) (gradX p₃ z : κ → ℝ) :
    zSubproblemObj 1 β gradX p₃ (zUpdateL1 β gradX p₃) +
      (β / 2) * l2NormSq (fun i ↦ z i - zUpdateL1 β gradX p₃ i) ≤
      zSubproblemObj 1 β gradX p₃ z := by
  unfold zSubproblemObj; simp only [lpPenalty_one]; unfold l1Norm l2NormSq zUpdateL1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1d := l1Prox_min_of_shrink hβ (gradX i + β⁻¹ * p₃ i) (z i)
  dsimp only at h1d ⊢
  have hrew1 : gradX i - shrink (gradX i + β⁻¹ * p₃ i) β⁻¹ + β⁻¹ * p₃ i =
      (gradX i + β⁻¹ * p₃ i) - shrink (gradX i + β⁻¹ * p₃ i) β⁻¹ := by ring
  have hrew2 : gradX i - z i + β⁻¹ * p₃ i = (gradX i + β⁻¹ * p₃ i) - z i := by ring
  rw [hrew1, hrew2]; exact h1d

/-- Exact global optimality of `zUpdateL0` for the $l = 0$ $z$-subproblem. -/
theorem zSubproblemL0_min_of_zUpdateL0 {κ : Type*} [Fintype κ]
    {β : ℝ} (hβ : 0 < β) (gradX p₃ z : κ → ℝ) :
    zSubproblemObj 0 β gradX p₃ (zUpdateL0 β gradX p₃) ≤
      zSubproblemObj 0 β gradX p₃ z := by
  unfold zSubproblemObj; simp only [lpPenalty_zero]; unfold l0Norm l2NormSq zUpdateL0
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1d := l0ProxCoord_min_of_hardThreshold zero_le_one hβ (gradX i + β⁻¹ * p₃ i) (z i)
  dsimp only at h1d ⊢
  rw [one_mul, one_mul, mul_one] at h1d
  have hrew1 : (gradX i - hardThreshold (2 / β) (gradX i + β⁻¹ * p₃ i) + β⁻¹ * p₃ i) ^ 2 =
      (hardThreshold (2 / β) (gradX i + β⁻¹ * p₃ i) - (gradX i + β⁻¹ * p₃ i)) ^ 2 := by ring
  have hrew2 : (gradX i - z i + β⁻¹ * p₃ i) ^ 2 = (z i - (gradX i + β⁻¹ * p₃ i)) ^ 2 := by ring
  rw [hrew1, hrew2]; exact h1d

/-- Verbatim formula $\mathrm{shrink}(\nabla^\alpha x + \beta^{-1}, \beta^{-1})$ from the source
text (omitting the multiplier $p_3$). -/
noncomputable def zUpdateL1Paper {κ : Type*} (β : ℝ) (gradX : κ → ℝ) : κ → ℝ :=
  fun i ↦ shrink (gradX i + β⁻¹) β⁻¹

/-- Verbatim hard-thresholding formula from the source text for $l = 0$ (omitting
$\beta^{-1} p_3$). -/
noncomputable def zUpdateL0Paper {κ : Type*} (β : ℝ) (gradX : κ → ℝ) : κ → ℝ :=
  fun i ↦ hardThreshold (2 / β) (gradX i)

/-- `zUpdateL1` coincides with `zUpdateL1Paper` when $p_3 \equiv 1$. -/
theorem zUpdateL1_eq_zUpdateL1Paper_of_p3_eq_one {κ : Type*} (β : ℝ) (gradX p₃ : κ → ℝ)
    (hp₃ : ∀ i, p₃ i = 1) : zUpdateL1 β gradX p₃ = zUpdateL1Paper β gradX := by
  ext i; simp [zUpdateL1, zUpdateL1Paper, hp₃ i]

/-- `zUpdateL0` coincides with `zUpdateL0Paper` when $p_3 \equiv 0$. -/
theorem zUpdateL0_eq_zUpdateL0Paper_of_p3_eq_zero {κ : Type*} (β : ℝ) (gradX p₃ : κ → ℝ)
    (hp₃ : ∀ i, p₃ i = 0) : zUpdateL0 β gradX p₃ = zUpdateL0Paper β gradX := by
  ext i; simp [zUpdateL0, zUpdateL0Paper, hp₃ i]

/-- Concrete counterexample at Algorithm 1's initialization $p_3 = 0$ showing that the verbatim
formula `zUpdateL1Paper` fails to minimize the $l = 1$ $z$-subproblem. -/
theorem exists_zUpdateL1Paper_not_min :
    ∃ (β : ℝ) (gradX p₃ : Fin 1 → ℝ),
      0 < β ∧ (∀ i, p₃ i = 0) ∧
        zSubproblemObj 1 β gradX p₃ (zUpdateL1 β gradX p₃) <
          zSubproblemObj 1 β gradX p₃ (zUpdateL1Paper β gradX) := by
  refine ⟨1, fun _ ↦ (1 / 2 : ℝ), fun _ ↦ 0, zero_lt_one, fun _ ↦ rfl, ?_⟩
  have h1 : shrink ((1 / 2 : ℝ) + 1⁻¹ * 0) 1⁻¹ = 0 := shrink_of_abs_le (by norm_num)
  have h2 : shrink ((1 / 2 : ℝ) + 1⁻¹) 1⁻¹ = 1 / 2 := by
    have hge := shrink_of_ge (a := (1 / 2 : ℝ) + 1⁻¹) (b := 1⁻¹) (by norm_num) (by norm_num)
    linarith
  unfold zSubproblemObj zUpdateL1 zUpdateL1Paper; simp only [lpPenalty_one]
  unfold l1Norm l2NormSq; simp only [Fin.sum_univ_one, h1, h2]; norm_num

/-- Concrete counterexample for $p_3 \neq 0$ showing that the verbatim formula `zUpdateL0Paper`
fails to minimize the $l = 0$ $z$-subproblem. -/
theorem exists_zUpdateL0Paper_not_min :
    ∃ (β : ℝ) (gradX p₃ : Fin 1 → ℝ),
      0 < β ∧
        zSubproblemObj 0 β gradX p₃ (zUpdateL0 β gradX p₃) <
          zSubproblemObj 0 β gradX p₃ (zUpdateL0Paper β gradX) := by
  refine ⟨2, fun _ ↦ 0, fun _ ↦ 4, two_pos, ?_⟩
  have h1 : hardThreshold (2 / 2 : ℝ) (0 + (2 : ℝ)⁻¹ * 4) = 2 := by
    rw [hardThreshold_of_le (by norm_num)]; norm_num
  have h2 : hardThreshold (2 / 2 : ℝ) 0 = 0 := hardThreshold_of_lt (by norm_num)
  unfold zSubproblemObj zUpdateL0 zUpdateL0Paper; simp only [lpPenalty_zero]
  unfold l0Norm l2NormSq; simp only [Fin.sum_univ_one, h1, h2]; norm_num

/-! ### Section 3.2(e): The $m$-Subproblem and Non-Negative Orthant Projection -/

/-- Closed-form projection update $m = \max(x + \eta^{-1} p_2, 0)$ for the $m$-subproblem. -/
noncomputable def mUpdate {ι : Type*} (η : ℝ) (x p₂ : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (x i + η⁻¹ * p₂ i) 0

@[simp, grind =]
theorem mUpdate_apply {ι : Type*} (η : ℝ) (x p₂ : ι → ℝ) (i : ι) :
    mUpdate η x p₂ i = max (x i + η⁻¹ * p₂ i) 0 := rfl

theorem mUpdate_nonneg {ι : Type*} (η : ℝ) (x p₂ : ι → ℝ) :
    IsNonnegVec (mUpdate η x p₂) := fun _ ↦ le_max_right _ 0

/-- 1D Euclidean projection inequality onto $[0, \infty)$: for every $a \in \mathbb{R}$ and
$u \ge 0$, $(a - \max(a, 0))^2 + (u - \max(a, 0))^2 \le (a - u)^2$. -/
theorem nonnegProjCoord_min (a : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (a - max a 0) ^ 2 + (u - max a 0) ^ 2 ≤ (a - u) ^ 2 := by
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha]; linarith
  · rw [max_eq_right ha.le]
    have hmul : 0 ≤ (-a) * u := mul_nonneg (by linarith) hu
    nlinarith

/-- Exact global unique optimality of `mUpdate` for the $m$-subproblem over the non-negative
orthant $\{m \in \mathbb{R}^N \mid m \ge 0\}$. -/
theorem mSubproblem_min_of_mUpdate {ι : Type*} [Fintype ι]
    {η : ℝ} (hη : 0 < η) (x p₂ m : ι → ℝ) (hm : IsNonnegVec m) :
    (η / 2) * l2NormSq (fun i ↦ x i - mUpdate η x p₂ i + η⁻¹ * p₂ i) +
      (η / 2) * l2NormSq (fun i ↦ m i - mUpdate η x p₂ i) ≤
      (η / 2) * l2NormSq (fun i ↦ x i - m i + η⁻¹ * p₂ i) := by
  unfold l2NormSq mUpdate
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  dsimp only; rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h1d := nonnegProjCoord_min (x i + η⁻¹ * p₂ i) (hm i)
  have hrew1 : x i - max (x i + η⁻¹ * p₂ i) 0 + η⁻¹ * p₂ i =
      (x i + η⁻¹ * p₂ i) - max (x i + η⁻¹ * p₂ i) 0 := by ring
  have hrew2 : x i - m i + η⁻¹ * p₂ i = (x i + η⁻¹ * p₂ i) - m i := by ring
  rw [hrew1, hrew2]; exact h1d

/-! ### Dual Multiplier Updates and Algorithm 1 (Non-Blind Image Restoration) -/

/-- Dual multiplier update $p_1^{j+1} = p_1^j + \gamma (kx^{j+1} - v^{j+1})$. -/
def p1Update {ι : Type*} (γ : ℝ) (p₁ kx v : ι → ℝ) : ι → ℝ := fun i ↦ p₁ i + γ * (kx i - v i)

/-- Dual multiplier update $p_2^{j+1} = p_2^j + \eta (x^{j+1} - m^{j+1})$. -/
def p2Update {ι : Type*} (η : ℝ) (p₂ x m : ι → ℝ) : ι → ℝ := fun i ↦ p₂ i + η * (x i - m i)

/-- Dual multiplier update $p_3^{j+1} = p_3^j + \beta (\nabla^\alpha x^{j+1} - z^{j+1})$. -/
def p3Update {κ : Type*} (β : ℝ) (p₃ gradX z : κ → ℝ) : κ → ℝ :=
  fun i ↦ p₃ i + β * (gradX i - z i)

theorem p1Update_eq_self_iff {ι : Type*} {γ : ℝ} (hγ : γ ≠ 0) (p₁ kx v : ι → ℝ) :
    p1Update γ p₁ kx v = p₁ ↔ kx = v := by simp [p1Update, funext_iff, hγ, sub_eq_zero]

theorem p2Update_eq_self_iff {ι : Type*} {η : ℝ} (hη : η ≠ 0) (p₂ x m : ι → ℝ) :
    p2Update η p₂ x m = p₂ ↔ x = m := by simp [p2Update, funext_iff, hη, sub_eq_zero]

theorem p3Update_eq_self_iff {κ : Type*} {β : ℝ} (hβ : β ≠ 0) (p₃ gradX z : κ → ℝ) :
    p3Update β p₃ gradX z = p₃ ↔ gradX = z := by simp [p3Update, funext_iff, hβ, sub_eq_zero]

/-- Regularization and penalty parameters $(\mu, \lambda, \gamma, \eta, \beta, \rho)$ and norm
index $l \in \{0, 1\}$ for Algorithm 1. -/
structure NonBlindADMMParams where
  /-- Fidelity weight $\mu$. -/
  μ : ℝ
  /-- Framelet local minimal prior weight $\lambda$. -/
  lam : ℝ
  /-- Augmented Lagrangian penalty $\gamma$ for $v = kx$. -/
  γ : ℝ
  /-- Augmented Lagrangian penalty $\eta$ for $m = x$. -/
  η : ℝ
  /-- Augmented Lagrangian penalty $\beta$ for $z = \nabla^\alpha x$. -/
  β : ℝ
  /-- Auxiliary penalty $\rho$ for $n = P_w(x)$. -/
  ρ : ℝ
  /-- Gradient penalty norm selector $l \in \{0, 1\}$. -/
  l : ℕ

/-- Iteration state $(x^j, v^j, m^j, n^j, z^j, p_1^j, p_2^j, p_3^j)$ of Algorithm 1. -/
structure NonBlindADMMState (ι ω_P κ : Type*) where
  /-- Current image estimate $x^j$. -/
  x : ι → ℝ
  /-- Auxiliary blurred-image variable $v^j$. -/
  v : ι → ℝ
  /-- Auxiliary non-negative variable $m^j$. -/
  m : ι → ℝ
  /-- Auxiliary framelet-minimal-pixel variable $n^j$. -/
  n : ω_P → ℝ
  /-- Auxiliary fractional-gradient variable $z^j$. -/
  z : κ → ℝ
  /-- Dual multiplier $p_1^j$. -/
  p₁ : ι → ℝ
  /-- Dual multiplier $p_2^j$. -/
  p₂ : ι → ℝ
  /-- Dual multiplier $p_3^j$. -/
  p₃ : κ → ℝ

/-- Initialization of Algorithm 1 (`x^0 = y`, `n^0 = Pw(y)`,
`m^0 = z^0 = p_1^0 = p_2^0 = p_3^0 = 0`). -/
def initNonBlindADMMState {ι ω_P κ : Type*}
    (y : ι → ℝ) (Pw : (ι → ℝ) → (ω_P → ℝ)) : NonBlindADMMState ι ω_P κ :=
  { x := y, v := y, m := 0, n := Pw y, z := 0, p₁ := 0, p₂ := 0, p₃ := 0 }

/-- One complete outer iteration of Algorithm 1 (non-blind Poissonian image restoration). -/
noncomputable def nonBlindADMMStep {ι ω_W ω_P κ : Type*}
    (params : NonBlindADMMParams) (y : ι → ℝ) (K KT : (ι → ℝ) → (ι → ℝ))
    (W : (ι → ℝ) → (ω_W → ℝ)) (WT : (ω_W → ℝ) → (ι → ℝ)) (M : ω_W → ℝ)
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (PwT : (ω_P → ℝ) → (ω_W → ℝ))
    (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (F Finv : (ι → ℝ) → (ι → ℝ)) (fkSq fdSq : ι → ℝ)
    (st : NonBlindADMMState ι ω_P κ) : NonBlindADMMState ι ω_P κ :=
  let vNext := vUpdate params.μ params.γ y (K st.x) st.p₁
  let ξ₁ := xi1 params.γ vNext st.p₁
  let ξ₂ := xi2 params.η st.m st.p₂
  let ξ₃ := xi3 params.β st.z st.p₃
  let xpHatCur := xpHat WT W M st.x
  let xpNext := xpFourierUpdate params.γ params.η params.ρ params.β F Finv fkSq fdSq
    (KT (xi4 K ξ₁ xpHatCur)) (xi5 ξ₂ xpHatCur) (DT (xi6 D ξ₃ xpHatCur)) (xi7 WT PwT st.n)
  let xpHatNext := xpHatFourierUpdate params.γ params.η params.β F Finv fkSq fdSq
    (KT (xi8 K ξ₁ xpNext)) (xi9 ξ₂ xpNext) (DT (xi10 D ξ₃ xpNext))
  let xNext := xpNext + xpHatNext
  let nNext := nUpdate params.lam params.ρ (Pw xNext)
  let zNext := if params.l = 0 then zUpdateL0 params.β (D xNext) st.p₃
    else zUpdateL1 params.β (D xNext) st.p₃
  let mNext := mUpdate params.η xNext st.p₂
  { x := xNext, v := vNext, m := mNext, n := nNext, z := zNext,
    p₁ := p1Update params.γ st.p₁ (K xNext) vNext,
    p₂ := p2Update params.η st.p₂ xNext mNext,
    p₃ := p3Update params.β st.p₃ (D xNext) zNext }

/-- Every iteration of Algorithm 1 produces a strictly positive auxiliary vector $v^{j+1} > 0$
whenever $\mu > 0$, $\gamma > 0$, and $y > 0$. -/
theorem nonBlindADMMStep_v_pos {ι ω_W ω_P κ : Type*}
    (params : NonBlindADMMParams) (y : ι → ℝ) (K KT : (ι → ℝ) → (ι → ℝ))
    (W : (ι → ℝ) → (ω_W → ℝ)) (WT : (ω_W → ℝ) → (ι → ℝ)) (M : ω_W → ℝ)
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (PwT : (ω_P → ℝ) → (ω_W → ℝ))
    (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (F Finv : (ι → ℝ) → (ι → ℝ)) (fkSq fdSq : ι → ℝ) (st : NonBlindADMMState ι ω_P κ)
    (hμ : 0 < params.μ) (hγ : 0 < params.γ) (hy : ∀ i, 0 < y i) (i : ι) :
    0 < (nonBlindADMMStep params y K KT W WT M Pw PwT D DT F Finv fkSq fdSq st).v i :=
  vUpdateCoord_pos hμ hγ (hy i)

/-- Every iteration of Algorithm 1 produces a non-negative auxiliary vector $m^{j+1} \ge 0$. -/
theorem nonBlindADMMStep_m_nonneg {ι ω_W ω_P κ : Type*}
    (params : NonBlindADMMParams) (y : ι → ℝ) (K KT : (ι → ℝ) → (ι → ℝ))
    (W : (ι → ℝ) → (ω_W → ℝ)) (WT : (ω_W → ℝ) → (ι → ℝ)) (M : ω_W → ℝ)
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (PwT : (ω_P → ℝ) → (ω_W → ℝ))
    (D : (ι → ℝ) → (κ → ℝ)) (DT : (κ → ℝ) → (ι → ℝ))
    (F Finv : (ι → ℝ) → (ι → ℝ)) (fkSq fdSq : ι → ℝ) (st : NonBlindADMMState ι ω_P κ) :
    IsNonnegVec (nonBlindADMMStep params y K KT W WT M Pw PwT D DT F Finv fkSq fdSq st).m :=
  mUpdate_nonneg _ _ _

end Papers.arxiv_2206_05283

end
