module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "On Higher Partial Derivatives
   of Implicit Functions and their Combinatorics", arXiv:2212.10172,
   https://arxiv.org/abs/2212.10172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10172.CoefficientFormula
public import Papers.arxiv_2212_10172.ClassicalExpansion
public import Papers.arxiv_2212_10172.ShiftTransformation
public import Papers.arxiv_2212_10172.BallBoxInterpretation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorems and Non-Degenerate Witnesses for Higher Implicit Partial Derivatives

This module synthesizes the main closed-form derivative theorems and non-degenerate witnesses for
Shaul Zemel, "On Higher Partial Derivatives of Implicit Functions and their Combinatorics"
(`arXiv:2212.10172`):

* **Theorem 15 (`thm_coeffval`, `thm_coeffval_implicitFunction`)**: closed-form evaluation of
  $y_I$ for every multi-index $I$ of size $|I| \ge 2$ in terms of the building-block operators
  $\Delta_J f_{y^r}$ and combinatorial coefficients $C_\alpha$.
* **Equation (8) (`eq_fi_zero`, `eq_fi_zero_implicitFunction`)**: simplification of Theorem 15
  when all first-order horizontal partial derivatives $f_i(\vec{x}_0, y_0)$ vanish.
* **Lemma 18 (`lemma_expDeltaJfyr`, `lemma_expDeltaJfyr_implicitFunction`)**: expansion of
  Theorem 15 in terms of ordinary partial derivatives $f_{H y^t}$ indexed by $B_{I,g}$ and
  $Z_\gamma$.
* **Theorem 17 (`thm_claselts`, `thm_claselts_implicitFunction`)**: classical closed-form
  expansion of $y_I$ for every multi-index $I$ of size $|I| \ge 1$ in terms of ordinary partial
  derivatives $f_{H y^t}$ and the coefficients $D_\gamma$.
* **Joint-hypothesis non-vacuity witness (`exists_nondegenerate_implicit_setup`)**: explicit
  $C^\omega$ polynomial on $\mathbb{R}^2 \times \mathbb{R}$ witnessing all standing and local
  hypotheses simultaneously with non-zero second mixed partial derivative $y_{01}(0) \ne 0$.

All proofs use standard Lean axioms only.
-/

open Filter Finset MultiIndex
open scoped BigOperators ContDiff Nat Topology

namespace Papers.arxiv_2212_10172

public section

/-! ### 1. Theorem 15: Main Closed-Form Formula in Building Blocks -/

/-- **Theorem 15** (`coeffval`): for every multi-index `I` with `|I| ≥ 2`, `f` `C^{|I|}` at `p`,
`y` `C^{|I|}` at `p.1` satisfying `y p.1 = p.2` and `f (x, y x) = f p` near `p.1`, and
`f_y(p) ≠ 0`, `y_I(p.1)` equals `coeffvalRhs f p I`. -/
theorem thm_coeffval {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hy : ContDiffAt ℝ (I.degree : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    MultiIndex.iterPartialDeriv I y p.1 = coeffvalRhs f p I := by
  have hden := thm_coeffval_denfree_core hI hf hy hy_at hf_eq
  rw [coeffvalRhs_def]
  have hpow : MultiIndex.partialCoordY f p ^ (2 * I.degree - 1) ≠ 0 := pow_ne_zero _ hfy
  apply mul_left_cancel₀ hpow
  rw [hden, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [deltaProd_aTildeEquivA_symm hI α f p, deltaProd_def]
  simp only [deltaTerm_def]
  have hle : I.degree + totalParts α.1 ≤ 2 * I.degree - 1 := by
    have hb := (lemma_AItilde_totalParts_le hI α.2).1
    omega
  have hexp :
      MultiIndex.partialCoordY f p ^ (2 * I.degree - 1) =
        MultiIndex.partialCoordY f p ^ (I.degree + totalParts α.1) *
          MultiIndex.partialCoordY f p ^ (I.degree - 1 - totalParts α.1) := by
    rw [← pow_add]; congr 1; omega
  rw [hexp]
  have h1 : MultiIndex.partialCoordY f p ^ (I.degree + totalParts α.1) ≠ 0 := pow_ne_zero _ hfy
  field_simp [h1]

/-- **Theorem 15** specialized to `ContDiffAt.implicitFunction`. -/
theorem thm_coeffval_implicitFunction {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction pn if₂
    MultiIndex.iterPartialDeriv I y p.1 = coeffvalRhs f p I := by
  let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact thm_coeffval hI hf (hf.contDiffAt_implicitFunction pn if₂)
    (hf.implicitFunction_apply_self pn if₂)
    (hf.eventually_apply_implicitFunction pn if₂) hfy

/-! ### 2. Equation (8): Vanishing First-Order Derivatives Specialization -/

/-- **Equation (8)** (`fi=0`): when `2 ≤ |I|`, `f` is `C^{|I|}` at `p`, `f_i(p) = 0` for all `i`,
and `f_y(p) ≠ 0`, `y_I(p.1)` simplifies to `fiZeroRhs f p I`. -/
theorem eq_fi_zero {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hy : ContDiffAt ℝ (I.degree : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfx : ∀ i : Fin N, MultiIndex.partialCoordX i f p = 0)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    MultiIndex.iterPartialDeriv I y p.1 = fiZeroRhs f p I := by
  rw [thm_coeffval hI hf hy hy_at hf_eq hfy, coeffvalRhs_eq_fiZeroRhs hI hf hfx hfy]

/-- **Equation (8)** specialized to `ContDiffAt.implicitFunction`. -/
theorem eq_fi_zero_implicitFunction {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p)
    (hfx : ∀ i : Fin N, MultiIndex.partialCoordX i f p = 0)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction pn if₂
    MultiIndex.iterPartialDeriv I y p.1 = fiZeroRhs f p I := by
  let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact eq_fi_zero hI hf (hf.contDiffAt_implicitFunction pn if₂)
    (hf.implicitFunction_apply_self pn if₂)
    (hf.eventually_apply_implicitFunction pn if₂) hfx hfy

/-! ### 3. Lemma 18 and Theorem 17: Classical Expansion in Ordinary Derivatives -/

/-- **Lemma 18** (`expDeltaJfyr`): for every multi-index `I` with `2 ≤ |I|`, `y_I(p.1)` expands
over `1 ≤ g ≤ 2|I| - 1`, `γ ∈ B_{I,g}`, and `Z_γ` as `expDeltaJfyrRhs f p I`. -/
theorem lemma_expDeltaJfyr {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hy : ContDiffAt ℝ (I.degree : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    MultiIndex.iterPartialDeriv I y p.1 = expDeltaJfyrRhs f p I := by
  rw [thm_coeffval hI hf hy hy_at hf_eq hfy, lemma_expDeltaJfyr_rhs hI hf hfy]

/-- **Lemma 18** specialized to `ContDiffAt.implicitFunction`. -/
theorem lemma_expDeltaJfyr_implicitFunction {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction pn if₂
    MultiIndex.iterPartialDeriv I y p.1 = expDeltaJfyrRhs f p I := by
  let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact lemma_expDeltaJfyr hI hf (hf.contDiffAt_implicitFunction pn if₂)
    (hf.implicitFunction_apply_self pn if₂)
    (hf.eventually_apply_implicitFunction pn if₂) hfy

/-- **Theorem 17** (`claselts`): for every multi-index `I` of size `1 ≤ |I|`, `f` `C^{|I|}` at
`p`, `y` `C^{|I|}` at `p.1` satisfying `y p.1 = p.2` and `f (x, y x) = f p` near `p.1`, and
`f_y(p) ≠ 0`, `y_I(p.1)` equals `claseltsRhs f p I`. -/
theorem thm_claselts {N : ℕ} {I : MultiIndex N} (hI : 1 ≤ I.degree)
    {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hy : ContDiffAt ℝ (I.degree : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    MultiIndex.iterPartialDeriv I y p.1 = claseltsRhs f p I := by
  rcases Nat.eq_or_lt_of_le hI with h1 | h2
  · obtain ⟨i, rfl⟩ := degree_eq_one_iff.mp h1.symm
    have hf1 : DifferentiableAt ℝ f p :=
      hf.differentiableAt (by rw [MultiIndex.degree_single]; exact one_ne_zero)
    have hy1 : DifferentiableAt ℝ y p.1 :=
      hy.differentiableAt (by rw [MultiIndex.degree_single]; exact one_ne_zero)
    rw [MultiIndex.iterPartialDeriv_single_one,
      implicit_first_partialDeriv hf1 hy1 hy_at hf_eq hfy i,
      claseltsRhs_single_one]
    ring
  · rw [thm_coeffval h2 hf hy hy_at hf_eq hfy, coeffvalRhs_eq_claseltsRhs h2 hf hfy]

/-- **Theorem 17** specialized to `ContDiffAt.implicitFunction`. -/
theorem thm_claselts_implicitFunction {N : ℕ} {I : MultiIndex N} (hI : 1 ≤ I.degree)
    {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction pn if₂
    MultiIndex.iterPartialDeriv I y p.1 = claseltsRhs f p I := by
  let pn : (I.degree : ℕ∞ω) ≠ 0 := by norm_cast; omega
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact thm_claselts hI hf (hf.contDiffAt_implicitFunction pn if₂)
    (hf.implicitFunction_apply_self pn if₂)
    (hf.eventually_apply_implicitFunction pn if₂) hfy

/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

private noncomputable def witnessPoly : (Fin 2 → ℝ) × ℝ → ℝ :=
  fun p ↦ p.2 + p.1 0 + 2 * p.1 1 + p.1 0 * p.2 + p.1 1 ^ 2

private lemma witnessPoly_eq_monomials :
    witnessPoly = fun p : (Fin 2 → ℝ) × ℝ ↦
      MultiIndex.monomial p.1 ![0, 0] * p.2 ^ 1 +
        MultiIndex.monomial p.1 ![1, 0] * p.2 ^ 0 +
        MultiIndex.monomial p.1 ![0, 1] * p.2 ^ 0 +
        MultiIndex.monomial p.1 ![0, 1] * p.2 ^ 0 +
        MultiIndex.monomial p.1 ![1, 0] * p.2 ^ 1 +
        MultiIndex.monomial p.1 ![0, 2] * p.2 ^ 0 := by
  ext p
  simp only [witnessPoly, MultiIndex.monomial_def, Fin.prod_univ_two, pow_zero, pow_one, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma contDiff_witnessPoly : ContDiff ℝ ω witnessPoly := by
  unfold witnessPoly
  have hx0 : ContDiff ℝ ω (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) :=
    (contDiff_pi.mp contDiff_fst) 0
  have hx1 : ContDiff ℝ ω (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 1) :=
    (contDiff_pi.mp contDiff_fst) 1
  have h2x1 : ContDiff ℝ ω (fun p : (Fin 2 → ℝ) × ℝ ↦ 2 * p.1 1) := by
    simpa only [smul_eq_mul] using hx1.const_smul (2 : ℝ)
  exact (((contDiff_snd.add hx0).add h2x1).add (hx0.mul contDiff_snd)).add (hx1.pow 2)

private lemma hasFDerivAt_witnessPoly_zero :
    HasFDerivAt witnessPoly
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ +
        (ContinuousLinearMap.proj (0 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ) +
        (2 : ℝ) • ((ContinuousLinearMap.proj (1 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)))
      ((0 : Fin 2 → ℝ), (0 : ℝ)) := by
  unfold witnessPoly
  have hx0 : HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0)
      ((ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ))
      ((0 : Fin 2 → ℝ), (0 : ℝ)) :=
    ((ContinuousLinearMap.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)).hasFDerivAt
  have hx1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 1)
      ((ContinuousLinearMap.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ))
      ((0 : Fin 2 → ℝ), (0 : ℝ)) :=
    ((ContinuousLinearMap.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)).hasFDerivAt
  have hy : HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ ↦ p.2)
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ)
      ((0 : Fin 2 → ℝ), (0 : ℝ)) :=
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).hasFDerivAt
  have hmul : HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0 * p.2) 0
      ((0 : Fin 2 → ℝ), (0 : ℝ)) :=
    (hx0.mul' hy).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hsq' : HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 1 * p.1 1) 0
      ((0 : Fin 2 → ℝ), (0 : ℝ)) :=
    (hx1.mul' hx1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hsq : HasFDerivAt (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 1 ^ 2) 0
      ((0 : Fin 2 → ℝ), (0 : ℝ)) :=
    hsq'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ pow_two (p.1 1))
  exact ((((hy.add hx0).add (hx1.const_mul 2)).add hmul).add hsq).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

private lemma contDiffAt_monomial_term (J : MultiIndex 2) (k : ℕ) :
    ContDiffAt ℝ ω (fun p : (Fin 2 → ℝ) × ℝ ↦ MultiIndex.monomial p.1 J * p.2 ^ k)
      ((0 : Fin 2 → ℝ), (0 : ℝ)) :=
  ((MultiIndex.contDiff_monomial (𝕜 := ℝ) J).comp contDiff_fst |>.mul
    (contDiff_snd.pow k)).contDiffAt

private lemma mixedPartialDeriv_add_of_contDiffAt {g₁ g₂ : (Fin 2 → ℝ) × ℝ → ℝ}
    (hg₁ : ContDiffAt ℝ ω g₁ ((0 : Fin 2 → ℝ), (0 : ℝ)))
    (hg₂ : ContDiffAt ℝ ω g₂ ((0 : Fin 2 → ℝ), (0 : ℝ)))
    (I : MultiIndex 2) (r : ℕ) :
    MultiIndex.mixedPartialDeriv I r (fun p ↦ g₁ p + g₂ p) ((0 : Fin 2 → ℝ), (0 : ℝ)) =
      MultiIndex.mixedPartialDeriv I r g₁ ((0 : Fin 2 → ℝ), (0 : ℝ)) +
        MultiIndex.mixedPartialDeriv I r g₂ ((0 : Fin 2 → ℝ), (0 : ℝ)) := by
  rw [MultiIndex.mixedPartialDeriv_eq_iterPartialDeriv_iteratedDeriv hg₁ le_top,
    MultiIndex.mixedPartialDeriv_eq_iterPartialDeriv_iteratedDeriv hg₂ le_top,
    MultiIndex.mixedPartialDeriv_eq_iterPartialDeriv_iteratedDeriv (hg₁.add hg₂) le_top]
  have heq :
      (fun u : Fin 2 → ℝ ↦ iteratedDeriv r (fun v ↦ g₁ (u, v) + g₂ (u, v)) (0 : ℝ)) =ᶠ[𝓝 0]
        fun u : Fin 2 → ℝ ↦
          iteratedDeriv r (fun v ↦ g₁ (u, v)) (0 : ℝ) +
            iteratedDeriv r (fun v ↦ g₂ (u, v)) (0 : ℝ) := by
    have h1 : ∀ᶠ q in 𝓝 ((0 : Fin 2 → ℝ), (0 : ℝ)), ContDiffAt ℝ (r : ℕ∞ω) g₁ q :=
      (hg₁.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ω)).eventually (by simp)
    have h2 : ∀ᶠ q in 𝓝 ((0 : Fin 2 → ℝ), (0 : ℝ)), ContDiffAt ℝ (r : ℕ∞ω) g₂ q :=
      (hg₂.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ω)).eventually (by simp)
    have hcomp1 : ∀ᶠ u in 𝓝 (0 : Fin 2 → ℝ), ContDiffAt ℝ (r : ℕ∞ω) g₁ (u, (0 : ℝ)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto h1
    have hcomp2 : ∀ᶠ u in 𝓝 (0 : Fin 2 → ℝ), ContDiffAt ℝ (r : ℕ∞ω) g₂ (u, (0 : ℝ)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto h2
    filter_upwards [hcomp1, hcomp2] with u hu1 hu2
    have hs1 : ContDiffAt ℝ (r : ℕ∞ω) (fun v : ℝ ↦ g₁ (u, v)) (0 : ℝ) :=
      hu1.comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
    have hs2 : ContDiffAt ℝ (r : ℕ∞ω) (fun v : ℝ ↦ g₂ (u, v)) (0 : ℝ) :=
      hu2.comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
    exact iteratedDeriv_add (hs1.contDiffWithinAt) (hs2.contDiffWithinAt)
  rw [MultiIndex.iterPartialDeriv_congr_of_eventuallyEq heq]
  have hs_iter1 : ContDiffAt ℝ ω (fun u : Fin 2 → ℝ ↦ iteratedDeriv r (fun v ↦ g₁ (u, v)) 0) 0 := by
    have h := MultiIndex.contDiffAt_mixedPartialDeriv (I := 0) (r := r) (m := ω) hg₁ le_top
    have hc : ContDiffAt ℝ ω (fun u : Fin 2 → ℝ ↦ MultiIndex.mixedPartialDeriv 0 r g₁ (u, 0)) 0 :=
      h.comp (0 : Fin 2 → ℝ) (contDiffAt_id.prodMk contDiffAt_const)
    refine hc.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ q in 𝓝 ((0 : Fin 2 → ℝ), (0 : ℝ)), ContDiffAt ℝ (r : ℕ∞ω) g₁ q :=
      (hg₁.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ω)).eventually (by simp)
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto h1] with u hu
    have hu' : ContDiffAt ℝ (r : ℕ∞ω) g₁ (u, (0 : ℝ)) := hu
    rw [MultiIndex.mixedPartialDeriv_eq_iterPartialDeriv_iteratedDeriv hu' (by simp),
      MultiIndex.iterPartialDeriv_zero]
  have hs_iter2 : ContDiffAt ℝ ω (fun u : Fin 2 → ℝ ↦ iteratedDeriv r (fun v ↦ g₂ (u, v)) 0) 0 := by
    have h := MultiIndex.contDiffAt_mixedPartialDeriv (I := 0) (r := r) (m := ω) hg₂ le_top
    have hc : ContDiffAt ℝ ω (fun u : Fin 2 → ℝ ↦ MultiIndex.mixedPartialDeriv 0 r g₂ (u, 0)) 0 :=
      h.comp (0 : Fin 2 → ℝ) (contDiffAt_id.prodMk contDiffAt_const)
    refine hc.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ q in 𝓝 ((0 : Fin 2 → ℝ), (0 : ℝ)), ContDiffAt ℝ (r : ℕ∞ω) g₂ q :=
      (hg₂.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ω)).eventually (by simp)
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto h2] with u hu
    have hu' : ContDiffAt ℝ (r : ℕ∞ω) g₂ (u, (0 : ℝ)) := hu
    rw [MultiIndex.mixedPartialDeriv_eq_iterPartialDeriv_iteratedDeriv hu' (by simp),
      MultiIndex.iterPartialDeriv_zero]
  simpa using MultiIndex.iterPartialDeriv_finset_sum ({0, 1} : Finset (Fin 2))
    (g := fun j u ↦ if j = 0 then iteratedDeriv r (fun v ↦ g₁ (u, v)) 0
      else iteratedDeriv r (fun v ↦ g₂ (u, v)) 0)
    (fun j _ ↦ by split_ifs <;> assumption) le_top

private lemma if_monomial_factorial (I J : MultiIndex 2) (r k : ℕ) :
    (if I = J ∧ r = k then (I.factorial * r.factorial : ℝ) else 0) =
      if I = J ∧ r = k then (J.factorial * k.factorial : ℝ) else 0 := by
  split_ifs with h
  · rw [h.1, h.2]
  · rfl

private lemma mixedPartialDeriv_witnessPoly_zero (I : MultiIndex 2) (r : ℕ) :
    MultiIndex.mixedPartialDeriv I r witnessPoly ((0 : Fin 2 → ℝ), (0 : ℝ)) =
      (if I = ![0, 0] ∧ r = 1 then (1 : ℝ) else 0) +
        (if I = ![1, 0] ∧ r = 0 then (1 : ℝ) else 0) +
        (if I = ![0, 1] ∧ r = 0 then (1 : ℝ) else 0) +
        (if I = ![0, 1] ∧ r = 0 then (1 : ℝ) else 0) +
        (if I = ![1, 0] ∧ r = 1 then (1 : ℝ) else 0) +
        (if I = ![0, 2] ∧ r = 0 then (2 : ℝ) else 0) := by
  rw [witnessPoly_eq_monomials]
  have h1 := contDiffAt_monomial_term ![0, 0] 1
  have h2 := contDiffAt_monomial_term ![1, 0] 0
  have h3 := contDiffAt_monomial_term ![0, 1] 0
  have h4 := contDiffAt_monomial_term ![1, 0] 1
  have h5 := contDiffAt_monomial_term ![0, 2] 0
  rw [mixedPartialDeriv_add_of_contDiffAt ((((h1.add h2).add h3).add h3).add h4) h5,
    mixedPartialDeriv_add_of_contDiffAt (((h1.add h2).add h3).add h3) h4,
    mixedPartialDeriv_add_of_contDiffAt ((h1.add h2).add h3) h3,
    mixedPartialDeriv_add_of_contDiffAt (h1.add h2) h3,
    mixedPartialDeriv_add_of_contDiffAt h1 h2]
  simp only [MultiIndex.mixedPartialDeriv_monomial_at_zero]
  repeat rw [if_monomial_factorial]
  simp only [MultiIndex.factorial_def, Fin.prod_univ_two]
  norm_num

/-- Unconditional non-degenerate witness showing that all standing and local hypotheses of
`thm_coeffval`, `thm_claselts`, `prop_formnoden`, `cor_formwden`, and `lemma_trans` are jointly
satisfied on a real-analytic nonlinear function `f : (Fin 2 → ℝ) × ℝ → ℝ` at `p = (0, 0)` with
`f(0, 0) = 0`, `f_y(0, 0) = 1 ≠ 0`, `f_0(0, 0) = 1 ≠ 0`, `f_1(0, 0) = 2 ≠ 0`, and non-zero
second mixed partial derivative `y_{01}(0) = 2 ≠ 0`. -/
theorem exists_nondegenerate_implicit_setup :
    ∃ (f : (Fin 2 → ℝ) × ℝ → ℝ) (y : (Fin 2 → ℝ) → ℝ),
      (∀ n : ℕ∞ω, ContDiffAt ℝ n f (0, 0)) ∧
      (∀ n : ℕ∞ω, ContDiffAt ℝ n y 0) ∧
      f (0, 0) = 0 ∧
      y 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), f (x, y x) = 0) ∧
      MultiIndex.partialCoordY f (0, 0) = 1 ∧
      MultiIndex.partialCoordX 0 f (0, 0) = 1 ∧
      MultiIndex.partialCoordX 1 f (0, 0) = 2 ∧
      MultiIndex.iterPartialDeriv ![1, 1] y 0 = 2 := by
  have hω : ContDiffAt ℝ ω witnessPoly (0, 0) := contDiff_witnessPoly.contDiffAt
  have hfd := hasFDerivAt_witnessPoly_zero.fderiv
  have hfy : MultiIndex.partialCoordY witnessPoly (0, 0) = 1 := by
    rw [MultiIndex.partialCoordY_def, hfd]; simp
  have hfy_ne : MultiIndex.partialCoordY witnessPoly (0, 0) ≠ 0 := by rw [hfy]; exact one_ne_zero
  have hfx0 : MultiIndex.partialCoordX 0 witnessPoly (0, 0) = 1 := by
    rw [MultiIndex.partialCoordX_def, hfd]; simp
  have hfx1 : MultiIndex.partialCoordX 1 witnessPoly (0, 0) = 2 := by
    rw [MultiIndex.partialCoordX_def, hfd]; simp
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy_ne
  let y := hω.implicitFunction (by simp) if₂
  have hf0 : witnessPoly (0, 0) = 0 := by simp [witnessPoly]
  have hy0 : y 0 = 0 := hω.implicitFunction_apply_self (by simp) if₂
  have hev : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), witnessPoly (x, y x) = 0 := by
    simpa [hf0] using hω.eventually_apply_implicitFunction (by simp) if₂
  have hcy : ∀ n : ℕ∞ω, ContDiffAt ℝ n y 0 := fun n ↦
    (hω.contDiffAt_implicitFunction (by simp) if₂).of_le le_top
  have hcf : ∀ n : ℕ∞ω, ContDiffAt ℝ n witnessPoly (0, 0) := fun n ↦ hω.of_le le_top
  refine ⟨witnessPoly, y, hcf, hcy, hf0, hy0, hev, hfy, hfx0, hfx1, ?_⟩
  have h2 := eq_yder2 (hcf 2) (hcy 2) hy0 (by simpa [hf0] using hev) hfy_ne 0 1
  have hidx : Pi.single (0 : Fin 2) 1 + Pi.single (1 : Fin 2) 1 = (![1, 1] : MultiIndex 2) := by
    ext i; fin_cases i <;> rfl
  rw [hidx] at h2
  have h01 : MultiIndex.mixedPartialDeriv ![1, 1] 0 witnessPoly (0, 0) = 0 := by
    rw [mixedPartialDeriv_witnessPoly_zero]
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have h0y : MultiIndex.mixedPartialDeriv (Pi.single (0 : Fin 2) 1) 1 witnessPoly (0, 0) = 1 := by
    rw [mixedPartialDeriv_witnessPoly_zero]
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.single_apply]
    norm_num
  have h1y : MultiIndex.mixedPartialDeriv (Pi.single (1 : Fin 2) 1) 1 witnessPoly (0, 0) = 0 := by
    rw [mixedPartialDeriv_witnessPoly_zero]
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.single_apply]
    norm_num
  have hyy : MultiIndex.mixedPartialDeriv (0 : MultiIndex 2) 2 witnessPoly (0, 0) = 0 := by
    rw [mixedPartialDeriv_witnessPoly_zero]
    simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
    norm_num
  rw [h2, h01, h0y, h1y, hyy, hfx0, hfx1, hfy]
  norm_num

end

end Papers.arxiv_2212_10172
