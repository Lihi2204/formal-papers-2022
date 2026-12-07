module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyao Zhu, Juntao Huang, Yang Yang,
   "Bound-preserving discontinuous Galerkin methods with modified Patankar time integrations for
   chemical reacting flows", arXiv:2211.05600, https://arxiv.org/abs/2211.05600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05600.Patankar
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Second- and Third-Order Modified Patankar Multi-Step (MPMS) Schemes

Formalization of Section 2.2 of Zhu, Huang, and Yang (`arXiv:2211.05600v1`):
the second-order Modified Patankar multi-step scheme (MPMS2, `Eq. (2.8)`) and the
third-order Modified Patankar multi-step scheme (MPMS3, `Eq. (2.15)`), including:
* Total mass conservation (`mpms2_conservative` and `mpms3_conservative`),
* Unconditional positivity preservation (`mpms2_pos_preserving` and `mpms3_pos_preserving`),
* Exact exponent conditions `r + 2s - 3 = 0` (MPMS2) and `r = -3s + 6`, `p = 3s - 8` (MPMS3),
* Asymptotic Taylor expansions `σ_i(Δt) = c_i(t_{n+1}) + O(Δt^2)` and
  `σ_i(Δt) = c_i(t_{n+1}) + O(Δt^3)` (`mpms2Sigma_isBigO` and `mpms3Sigma_isBigO`), and
* Second- and third-order local truncation error consistency along smooth positive solutions of
  conservative production–destruction systems (`mpms2_local_truncation_order` and
  `mpms3_local_truncation_order`).

## Main declarations

* `Papers.arxiv_2211_05600.mpms2Sigma`, `Papers.arxiv_2211_05600.mpms2Step`: second-order
  Modified Patankar multi-step weight and update operator.
* `Papers.arxiv_2211_05600.mpms2_conservative`,
  `Papers.arxiv_2211_05600.mpms2_conservative_of_unit_sum`: total mass conservation of MPMS2.
* `Papers.arxiv_2211_05600.mpms2_pos_preserving`,
  `Papers.arxiv_2211_05600.mpms2_nonneg_preserving`: unconditional positivity and nonnegativity
  preservation of MPMS2.
* `Papers.arxiv_2211_05600.mpms2Sigma_isBigO`,
  `Papers.arxiv_2211_05600.mpms2_local_truncation_order`: `O(Δt^2)` weight approximation and
  `O(Δt^3)` local truncation error of MPMS2 under `r + 2 * s - 3 = 0`.
* `Papers.arxiv_2211_05600.mpms3Sigma`, `Papers.arxiv_2211_05600.mpms3Step`: third-order
  Modified Patankar multi-step weight and update operator.
* `Papers.arxiv_2211_05600.mpms3_conservative`,
  `Papers.arxiv_2211_05600.mpms3_pos_preserving`,
  `Papers.arxiv_2211_05600.mpms3_nonneg_preserving`: conservation and unconditional positivity
  preservation of MPMS3.
* `Papers.arxiv_2211_05600.mpms3Sigma_isBigO`,
  `Papers.arxiv_2211_05600.mpms3_local_truncation_order`: `O(Δt^3)` weight approximation and
  `O(Δt^4)` local truncation error of MPMS3 under `r = -3 * s + 6` and `p = 3 * s - 8`.

## Source correspondence

* `paper.tex` (`Eq. (2.7)`–`Eq. (2.16)`, `Eq. (2.14)`, `Eq. (2.21)`): lines 197–355.

## Formalization Notes

* In `paper.tex` lines 290 and 353, the nonnegativity clause
  (`c_i^n ≥ 0 → c_i^{n+1} ≥ 0`) suppresses the positivity hypotheses on the earlier steps
  `c_i^{n-2}, c_i^{n-1}` (and `c_i^{n-3}` in third order) needed so that `σ_i > 0` and the explicit
  history combination is nonnegative; `mpms2_pos_preserving`, `mpms2_nonneg_preserving`,
  `mpms3_pos_preserving`, and `mpms3_nonneg_preserving` state the exact hypotheses explicitly.
-/

public section

namespace Papers.arxiv_2211_05600

open scoped BigOperators Topology
open Filter Asymptotics

/-! ### Second-Order Modified Patankar Multi-Step (MPMS2) Scheme -/

/-- Denominator weight `σ_i = (c_i^n)^s * (c_i^{n-1})^r * (c_i^{n-2})^{1 - r - s}` for the
second-order Modified Patankar multi-step scheme. -/
noncomputable def mpms2Sigma {ι : Type*} (s r : ℝ)
    (cPrev2 cPrev1 cCurr : ι → ℝ) (i : ι) : ℝ :=
  (cCurr i) ^ s * (cPrev1 i) ^ r * (cPrev2 i) ^ (1 - r - s)

/-- Evaluation lemma for `mpms2Sigma`. -/
@[simp]
lemma mpms2Sigma_apply {ι : Type*} (s r : ℝ)
    (cPrev2 cPrev1 cCurr : ι → ℝ) (i : ι) :
    mpms2Sigma s r cPrev2 cPrev1 cCurr i =
      (cCurr i) ^ s * (cPrev1 i) ^ r * (cPrev2 i) ^ (1 - r - s) := by
  unfold mpms2Sigma; rfl

/-- Strict positivity of `mpms2Sigma` when `cPrev2`, `cPrev1`, and `cCurr` are strictly positive. -/
lemma mpms2Sigma_pos {ι : Type*} (s r : ℝ) {cPrev2 cPrev1 cCurr : ι → ℝ}
    (h2 : ∀ i, 0 < cPrev2 i) (h1 : ∀ i, 0 < cPrev1 i) (h0 : ∀ i, 0 < cCurr i) (i : ι) :
    0 < mpms2Sigma s r cPrev2 cPrev1 cCurr i :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (h0 i) s) (Real.rpow_pos_of_pos (h1 i) r))
    (Real.rpow_pos_of_pos (h2 i) (1 - r - s))

/-- Second-order Modified Patankar multi-step (MPMS2) update `c^{n+1}` solving
`c_i^{n+1} = 1/4 c_i^{n-2} + 3/4 c_i^n + 3/2 Δt (∑_j p_{ij}(c^n) c_j^{n+1}/σ_j -`
`∑_j d_{ij}(c^n) c_i^{n+1}/σ_i)`. -/
noncomputable def mpms2Step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ProdDestrSystem ι) (dt s r : ℝ)
    (cPrev2 cPrev1 cCurr : ι → ℝ) : ι → ℝ :=
  patankarSolve ((3 / 2 : ℝ) * dt) (sys.p cCurr) (sys.d cCurr)
    (mpms2Sigma s r cPrev2 cPrev1 cCurr)
    (fun i ↦ (1 / 4 : ℝ) * cPrev2 i + (3 / 4 : ℝ) * cCurr i)

/-- Unfolding lemma for `mpms2Step`. -/
lemma mpms2Step_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ProdDestrSystem ι) (dt s r : ℝ)
    (cPrev2 cPrev1 cCurr : ι → ℝ) :
    mpms2Step sys dt s r cPrev2 cPrev1 cCurr =
      patankarSolve ((3 / 2 : ℝ) * dt) (sys.p cCurr) (sys.d cCurr)
        (mpms2Sigma s r cPrev2 cPrev1 cCurr)
        (fun i ↦ (1 / 4 : ℝ) * cPrev2 i + (3 / 4 : ℝ) * cCurr i) := by
  unfold mpms2Step; rfl

/-- Total mass conservation of the second-order MPMS2 scheme:
`∑_i c_i^{n+1} = 1/4 ∑_i c_i^{n-2} + 3/4 ∑_i c_i^n`. -/
theorem mpms2_conservative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt) (s r : ℝ)
    {cPrev2 cPrev1 cCurr : ι → ℝ}
    (h2 : ∀ i, 0 < cPrev2 i) (h1 : ∀ i, 0 < cPrev1 i) (h0 : ∀ i, 0 < cCurr i) :
    ∑ i, mpms2Step sys dt s r cPrev2 cPrev1 cCurr i =
      (1 / 4 : ℝ) * ∑ i, cPrev2 i + (3 / 4 : ℝ) * ∑ i, cCurr i := by
  rw [ProdDestrSystem.isBalanced_def] at hbal
  have hc0 : ∀ i, 0 ≤ cCurr i := fun i ↦ (h0 i).le
  rw [mpms2Step_def, sum_patankarSolve (by linarith)
    (fun i j ↦ (hbal cCurr hc0 i j).2) (fun i j ↦ (hbal cCurr hc0 i j).1)
    (mpms2Sigma_pos s r h2 h1 h0)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- If `∑_i c_i^{n-2} = 1` and `∑_i c_i^n = 1`, then `∑_i c_i^{n+1} = 1` under MPMS2. -/
theorem mpms2_conservative_of_unit_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt) (s r : ℝ)
    {cPrev2 cPrev1 cCurr : ι → ℝ}
    (h2 : ∀ i, 0 < cPrev2 i) (h1 : ∀ i, 0 < cPrev1 i) (h0 : ∀ i, 0 < cCurr i)
    (hsum2 : ∑ i, cPrev2 i = 1) (hsum0 : ∑ i, cCurr i = 1) :
    ∑ i, mpms2Step sys dt s r cPrev2 cPrev1 cCurr i = 1 := by
  rw [mpms2_conservative hbal hdt s r h2 h1 h0, hsum2, hsum0]
  norm_num

/-- If `∑_i c_i^{n-2} = ∑_i c_i^n`, then `∑_i c_i^{n+1} = ∑_i c_i^n` under MPMS2. -/
theorem mpms2_conservative_of_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt) (s r : ℝ)
    {cPrev2 cPrev1 cCurr : ι → ℝ}
    (h2 : ∀ i, 0 < cPrev2 i) (h1 : ∀ i, 0 < cPrev1 i) (h0 : ∀ i, 0 < cCurr i)
    (hsum : ∑ i, cPrev2 i = ∑ i, cCurr i) :
    ∑ i, mpms2Step sys dt s r cPrev2 cPrev1 cCurr i = ∑ i, cCurr i := by
  rw [mpms2_conservative hbal hdt s r h2 h1 h0, hsum]
  ring

/-- Unconditional strict positivity preservation of the second-order MPMS2 scheme: if
`0 ≤ dt` and `c^{n-2}, c^{n-1}, c^n > 0` componentwise, then `c^{n+1} > 0` componentwise. -/
theorem mpms2_pos_preserving {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt) (s r : ℝ)
    {cPrev2 cPrev1 cCurr : ι → ℝ}
    (h2 : ∀ i, 0 < cPrev2 i) (h1 : ∀ i, 0 < cPrev1 i) (h0 : ∀ i, 0 < cCurr i) (i : ι) :
    0 < mpms2Step sys dt s r cPrev2 cPrev1 cCurr i := by
  rw [ProdDestrSystem.isBalanced_def] at hbal
  have hc0 : ∀ j, 0 ≤ cCurr j := fun j ↦ (h0 j).le
  refine patankarSolve_pos (by linarith)
    (fun k j ↦ (hbal cCurr hc0 k j).2) (fun k j ↦ (hbal cCurr hc0 k j).1)
    (mpms2Sigma_pos s r h2 h1 h0) (fun j ↦ ?_) i
  linarith [h2 j, h0 j]

/-- Unconditional nonnegativity preservation of the second-order MPMS2 scheme when the denominator
weights `σ` are strictly positive. -/
theorem mpms2_nonneg_preserving {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt) (s r : ℝ)
    {cPrev2 cPrev1 cCurr : ι → ℝ}
    (h2 : ∀ i, 0 ≤ cPrev2 i) (h0 : ∀ i, 0 ≤ cCurr i)
    (hσ : ∀ i, 0 < mpms2Sigma s r cPrev2 cPrev1 cCurr i) (i : ι) :
    0 ≤ mpms2Step sys dt s r cPrev2 cPrev1 cCurr i := by
  rw [ProdDestrSystem.isBalanced_def] at hbal
  refine patankarSolve_nonneg (by linarith)
    (fun k j ↦ (hbal cCurr h0 k j).2) (fun k j ↦ (hbal cCurr h0 k j).1)
    hσ (fun j ↦ ?_) i
  linarith [h2 j, h0 j]

/-! ### Third-Order Modified Patankar Multi-Step (MPMS3) Scheme -/

/-- Denominator weight
`σ_i = (c_i^n)^s * (c_i^{n-1})^r * (c_i^{n-2})^p * (c_i^{n-3})^{1 - r - s - p}`
for the third-order Modified Patankar multi-step scheme. -/
noncomputable def mpms3Sigma {ι : Type*} (s r pExp : ℝ)
    (cPrev3 cPrev2 cPrev1 cCurr : ι → ℝ) (i : ι) : ℝ :=
  (cCurr i) ^ s * (cPrev1 i) ^ r * (cPrev2 i) ^ pExp * (cPrev3 i) ^ (1 - r - s - pExp)

/-- Evaluation lemma for `mpms3Sigma`. -/
@[simp]
lemma mpms3Sigma_apply {ι : Type*} (s r pExp : ℝ)
    (cPrev3 cPrev2 cPrev1 cCurr : ι → ℝ) (i : ι) :
    mpms3Sigma s r pExp cPrev3 cPrev2 cPrev1 cCurr i =
      (cCurr i) ^ s * (cPrev1 i) ^ r * (cPrev2 i) ^ pExp * (cPrev3 i) ^ (1 - r - s - pExp) := by
  unfold mpms3Sigma
  rfl

/-- Strict positivity of `mpms3Sigma` when all four history states are strictly positive. -/
lemma mpms3Sigma_pos {ι : Type*} (s r pExp : ℝ) {cPrev3 cPrev2 cPrev1 cCurr : ι → ℝ}
    (h3 : ∀ i, 0 < cPrev3 i) (h2 : ∀ i, 0 < cPrev2 i)
    (h1 : ∀ i, 0 < cPrev1 i) (h0 : ∀ i, 0 < cCurr i) (i : ι) :
    0 < mpms3Sigma s r pExp cPrev3 cPrev2 cPrev1 cCurr i :=
  mul_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (h0 i) s) (Real.rpow_pos_of_pos (h1 i) r))
      (Real.rpow_pos_of_pos (h2 i) pExp))
    (Real.rpow_pos_of_pos (h3 i) (1 - r - s - pExp))

/-- Third-order Modified Patankar multi-step (MPMS3) update `c^{n+1}` solving
`c_i^{n+1} = 11/27 c_i^{n-3} + 16/27 c_i^n + Δt ∑_j ((4/9 p_{ij}^{n-3} + 16/9 p_{ij}^n)`
`c_j^{n+1}/σ_j - (4/9 d_{ij}^{n-3} + 16/9 d_{ij}^n) c_i^{n+1}/σ_i)`. -/
noncomputable def mpms3Step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ProdDestrSystem ι) (dt s r pExp : ℝ)
    (cPrev3 cPrev2 cPrev1 cCurr : ι → ℝ) : ι → ℝ :=
  patankarSolve dt
    (fun i j ↦ (4 / 9 : ℝ) * sys.p cPrev3 i j + (16 / 9 : ℝ) * sys.p cCurr i j)
    (fun i j ↦ (4 / 9 : ℝ) * sys.d cPrev3 i j + (16 / 9 : ℝ) * sys.d cCurr i j)
    (mpms3Sigma s r pExp cPrev3 cPrev2 cPrev1 cCurr)
    (fun i ↦ (11 / 27 : ℝ) * cPrev3 i + (16 / 27 : ℝ) * cCurr i)

/-- Unfolding lemma for `mpms3Step`. -/
lemma mpms3Step_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ProdDestrSystem ι) (dt s r pExp : ℝ)
    (cPrev3 cPrev2 cPrev1 cCurr : ι → ℝ) :
    mpms3Step sys dt s r pExp cPrev3 cPrev2 cPrev1 cCurr =
      patankarSolve dt
        (fun i j ↦ (4 / 9 : ℝ) * sys.p cPrev3 i j + (16 / 9 : ℝ) * sys.p cCurr i j)
        (fun i j ↦ (4 / 9 : ℝ) * sys.d cPrev3 i j + (16 / 9 : ℝ) * sys.d cCurr i j)
        (mpms3Sigma s r pExp cPrev3 cPrev2 cPrev1 cCurr)
        (fun i ↦ (11 / 27 : ℝ) * cPrev3 i + (16 / 27 : ℝ) * cCurr i) := by
  unfold mpms3Step
  rfl

/-- Total mass conservation of the third-order MPMS3 scheme:
`∑_i c_i^{n+1} = 11/27 ∑_i c_i^{n-3} + 16/27 ∑_i c_i^n`. -/
theorem mpms3_conservative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt) (s r pExp : ℝ)
    {cPrev3 cPrev2 cPrev1 cCurr : ι → ℝ}
    (h3 : ∀ i, 0 < cPrev3 i) (h2 : ∀ i, 0 < cPrev2 i)
    (h1 : ∀ i, 0 < cPrev1 i) (h0 : ∀ i, 0 < cCurr i) :
    ∑ i, mpms3Step sys dt s r pExp cPrev3 cPrev2 cPrev1 cCurr i =
      (11 / 27 : ℝ) * ∑ i, cPrev3 i + (16 / 27 : ℝ) * ∑ i, cCurr i := by
  rw [ProdDestrSystem.isBalanced_def] at hbal
  have hc30 : ∀ i, 0 ≤ cPrev3 i := fun i ↦ (h3 i).le
  have hc00 : ∀ i, 0 ≤ cCurr i := fun i ↦ (h0 i).le
  rw [mpms3Step_def, sum_patankarSolve hdt
    (fun i j ↦ by rw [(hbal cPrev3 hc30 i j).2, (hbal cCurr hc00 i j).2])
    (fun i j ↦ add_nonneg (mul_nonneg (by norm_num) (hbal cPrev3 hc30 i j).1)
      (mul_nonneg (by norm_num) (hbal cCurr hc00 i j).1))
    (mpms3Sigma_pos s r pExp h3 h2 h1 h0)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- If `∑_i c_i^{n-3} = 1` and `∑_i c_i^n = 1`, then `∑_i c_i^{n+1} = 1` under MPMS3. -/
theorem mpms3_conservative_of_unit_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt) (s r pExp : ℝ)
    {cPrev3 cPrev2 cPrev1 cCurr : ι → ℝ}
    (h3 : ∀ i, 0 < cPrev3 i) (h2 : ∀ i, 0 < cPrev2 i)
    (h1 : ∀ i, 0 < cPrev1 i) (h0 : ∀ i, 0 < cCurr i)
    (hsum3 : ∑ i, cPrev3 i = 1) (hsum0 : ∑ i, cCurr i = 1) :
    ∑ i, mpms3Step sys dt s r pExp cPrev3 cPrev2 cPrev1 cCurr i = 1 := by
  rw [mpms3_conservative hbal hdt s r pExp h3 h2 h1 h0, hsum3, hsum0]
  norm_num

/-- If `∑_i c_i^{n-3} = ∑_i c_i^n`, then `∑_i c_i^{n+1} = ∑_i c_i^n` under MPMS3. -/
theorem mpms3_conservative_of_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt) (s r pExp : ℝ)
    {cPrev3 cPrev2 cPrev1 cCurr : ι → ℝ}
    (h3 : ∀ i, 0 < cPrev3 i) (h2 : ∀ i, 0 < cPrev2 i)
    (h1 : ∀ i, 0 < cPrev1 i) (h0 : ∀ i, 0 < cCurr i)
    (hsum : ∑ i, cPrev3 i = ∑ i, cCurr i) :
    ∑ i, mpms3Step sys dt s r pExp cPrev3 cPrev2 cPrev1 cCurr i = ∑ i, cCurr i := by
  rw [mpms3_conservative hbal hdt s r pExp h3 h2 h1 h0, hsum]
  ring

/-- Unconditional strict positivity preservation of the third-order MPMS3 scheme. -/
theorem mpms3_pos_preserving {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt) (s r pExp : ℝ)
    {cPrev3 cPrev2 cPrev1 cCurr : ι → ℝ}
    (h3 : ∀ i, 0 < cPrev3 i) (h2 : ∀ i, 0 < cPrev2 i)
    (h1 : ∀ i, 0 < cPrev1 i) (h0 : ∀ i, 0 < cCurr i) (i : ι) :
    0 < mpms3Step sys dt s r pExp cPrev3 cPrev2 cPrev1 cCurr i := by
  rw [ProdDestrSystem.isBalanced_def] at hbal
  have hc30 : ∀ j, 0 ≤ cPrev3 j := fun j ↦ (h3 j).le
  have hc00 : ∀ j, 0 ≤ cCurr j := fun j ↦ (h0 j).le
  refine patankarSolve_pos hdt
    (fun k j ↦ by rw [(hbal cPrev3 hc30 k j).2, (hbal cCurr hc00 k j).2])
    (fun k j ↦ add_nonneg (mul_nonneg (by norm_num) (hbal cPrev3 hc30 k j).1)
      (mul_nonneg (by norm_num) (hbal cCurr hc00 k j).1))
    (mpms3Sigma_pos s r pExp h3 h2 h1 h0) (fun j ↦ ?_) i
  linarith [h3 j, h0 j]

/-- Unconditional nonnegativity preservation of the third-order MPMS3 scheme when the denominator
weights `σ` are strictly positive. -/
theorem mpms3_nonneg_preserving {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt) (s r pExp : ℝ)
    {cPrev3 cPrev2 cPrev1 cCurr : ι → ℝ}
    (h3 : ∀ i, 0 ≤ cPrev3 i) (h0 : ∀ i, 0 ≤ cCurr i)
    (hσ : ∀ i, 0 < mpms3Sigma s r pExp cPrev3 cPrev2 cPrev1 cCurr i) (i : ι) :
    0 ≤ mpms3Step sys dt s r pExp cPrev3 cPrev2 cPrev1 cCurr i := by
  rw [ProdDestrSystem.isBalanced_def] at hbal
  refine patankarSolve_nonneg hdt
    (fun k j ↦ by rw [(hbal cPrev3 h3 k j).2, (hbal cCurr h0 k j).2])
    (fun k j ↦ add_nonneg (mul_nonneg (by norm_num) (hbal cPrev3 h3 k j).1)
      (mul_nonneg (by norm_num) (hbal cCurr h0 k j).1))
    hσ (fun j ↦ ?_) i
  linarith [h3 j, h0 j]

/-! ### Taylor Accuracy Analysis of `mpms2Sigma` and `mpms3Sigma` -/

private lemma isBigO_pow_succ_of_contDiffOn_of_taylor_zero
    {g : ℝ → ℝ} {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ContDiffOn ℝ (n + 1) g (Set.Icc (-δ) δ))
    (htaylor : ∀ h : ℝ, taylorWithinEval g n Set.univ 0 h = 0) :
    g =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (n + 1)) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsub_half : Set.Icc (-(δ / 2)) (δ / 2) ⊆ Set.Ioo (-δ) δ :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcd_half : ∀ x ∈ Set.Icc (-(δ / 2)) (δ / 2), ContDiffAt ℝ (n + 1) g x :=
    fun x hx ↦ hg.contDiffAt
      (Filter.mem_of_superset (Ioo_mem_nhds (hsub_half hx).1 (hsub_half hx).2)
        Set.Ioo_subset_Icc_self)
  have hcont_within : ContinuousOn (iteratedDerivWithin (n + 1) g (Set.Icc (-δ) δ))
      (Set.Icc (-δ) δ) :=
    hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  have hcont : ContinuousOn (iteratedDeriv (n + 1) g) (Set.Icc (-(δ / 2)) (δ / 2)) := by
    refine (hcont_within.mono (fun x hx ↦ Set.Ioo_subset_Icc_self (hsub_half hx))).congr ?_
    intro x hx
    exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      (hcd_half x hx) (Set.Ioo_subset_Icc_self (hsub_half hx))).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  rw [Asymptotics.isBigO_iff]
  refine ⟨M / ((n + 1).factorial : ℝ), ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : -(δ / 2) < 0) hδ2] with h hh
  have hsub : Set.uIcc (0 : ℝ) h ⊆ Set.Icc (-(δ / 2)) (δ / 2) :=
    Set.uIcc_subset_Icc ⟨by linarith, hδ2.le⟩ hh
  have hbound : |g h - taylorWithinEval g n Set.univ 0 h| ≤
      M * |h - 0| ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    TauCeti.abs_sub_taylorWithinEval_le
      (fun t ht ↦ hcd_half t (hsub ht))
      (fun t ht ↦ by
        simpa [Real.norm_eq_abs] using hM t (hsub (Set.Ioo_subset_Icc_self ht)))
  rw [htaylor h] at hbound
  simp only [sub_zero, Real.norm_eq_abs, abs_pow] at hbound ⊢
  calc |g h| ≤ M * |h| ^ (n + 1) / ((n + 1).factorial : ℝ) := hbound
    _ = M / ((n + 1).factorial : ℝ) * |h| ^ (n + 1) := by ring

private lemma isBigO_exp_sub_one_comp {ψ : ℝ → ℝ} {m : ℕ}
    (hψ : ψ =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (m + 1))) :
    (fun h ↦ Real.exp (ψ h) - 1) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (m + 1)) := by
  have hexp : (fun u : ℝ ↦ Real.exp u - 1) =O[𝓝 (0 : ℝ)] (fun u : ℝ ↦ u) := by
    simpa using (Real.hasDerivAt_exp 0).isBigO_sub
  have hpow : Tendsto (fun h : ℝ ↦ h ^ (m + 1)) (𝓝 (0 : ℝ)) (𝓝 0) :=
    by simpa using ((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0)).pow (m + 1))
  exact (hexp.comp_tendsto (hψ.trans_tendsto hpow)).trans hψ

private lemma hasDerivAt_log_comp_sub_mul {φ : ℝ → ℝ} {tStar m h : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hpos : 0 < φ (tStar - m * h)) :
    HasDerivAt (fun x ↦ Real.log (φ (tStar - m * x)))
      (-m * deriv φ (tStar - m * h) / φ (tStar - m * h)) h := by
  have h1 : HasDerivAt (fun x ↦ tStar - m * x) (-m) h := by
    simpa using ((hasDerivAt_id h).const_mul m).const_sub tStar
  have h2 : HasDerivAt φ (deriv φ (tStar - m * h)) (tStar - m * h) :=
    (hφ.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h3 := (Real.hasDerivAt_log hpos.ne').comp h (h2.comp h h1)
  convert h3 using 1
  · rfl
  · simp [div_eq_mul_inv]; ring

private lemma second_deriv_log_comp_sub_mul_zero {φ : ℝ → ℝ} {tStar m : ℝ}
    (hφ : ContDiff ℝ 3 φ) (hpos : 0 < φ tStar) :
    iteratedDeriv 2 (fun x ↦ Real.log (φ (tStar - m * x))) 0 =
      m ^ 2 * ((iteratedDeriv 2 φ tStar * φ tStar - (deriv φ tStar) ^ 2) / (φ tStar) ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < φ (tStar - m * x) := by
    have hcont : Continuous fun x : ℝ ↦ φ (tStar - m * x) :=
      hφ.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))
    exact continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hpos)
  have heq : deriv (fun x ↦ Real.log (φ (tStar - m * x))) =ᶠ[𝓝 (0 : ℝ)]
      fun x ↦ -m * deriv φ (tStar - m * x) / φ (tStar - m * x) := by
    filter_upwards [hev] with x hx
    exact (hasDerivAt_log_comp_sub_mul (hφ.of_le (by norm_num)) hx).deriv
  rw [heq.deriv_eq]
  have hlin : HasDerivAt (fun x ↦ tStar - m * x) (-m) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul m).const_sub tStar
  have hφ' : ContDiff ℝ 2 (deriv φ) := ContDiff.deriv' hφ
  have hnum : HasDerivAt (fun x ↦ -m * deriv φ (tStar - m * x))
      ((-m * deriv (deriv φ) (tStar - m * 0)) * (-m)) 0 := by
    have hcomp :=
      ((hφ'.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin).const_mul (-m)
    convert hcomp using 1
    · rfl
    · ring
  have hden_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hden : HasDerivAt (fun x ↦ φ (tStar - m * x))
      (deriv φ (tStar - m * 0) * (-m)) 0 :=
    (hden_diff.differentiableAt.hasDerivAt).comp 0 hlin
  have hquot := hnum.div hden (by simpa using hpos.ne')
  have hq : deriv (fun x ↦ -m * deriv φ (tStar - m * x) / φ (tStar - m * x)) 0 =
      ((-m * deriv (deriv φ) (tStar - m * 0)) * (-m) * φ (tStar - m * 0) -
        (-m * deriv φ (tStar - m * 0)) * (deriv φ (tStar - m * 0) * (-m))) /
        (φ (tStar - m * 0)) ^ 2 :=
    hquot.deriv
  rw [hq, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [mul_zero, sub_zero]
  have hφ0 : φ tStar ≠ 0 := hpos.ne'
  field_simp

/-- Second-order weight consistency (`Eq. (2.14)`): for any `C²` positive trajectory
`c` and exponents `s, r` satisfying `r + 2 * s - 3 = 0`, the MPMS2 weight satisfies
`σ_i(Δt) - c_i(t_{n+1}) = O(Δt^2)` as `Δt → 0`. -/
theorem mpms2Sigma_isBigO {ι : Type*} {c : ι → ℝ → ℝ} {tStar : ℝ}
    (hc : ∀ i, ContDiff ℝ 2 (c i)) (hpos : ∀ i, 0 < c i tStar)
    {s r : ℝ} (hsr : r + 2 * s - 3 = 0) (i : ι) :
    (fun dt : ℝ ↦ mpms2Sigma s r
      (fun j ↦ c j (tStar - 3 * dt))
      (fun j ↦ c j (tStar - 2 * dt))
      (fun j ↦ c j (tStar - dt)) i - c i tStar) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2) := by
  let φ := c i
  have hφ : ContDiff ℝ 2 φ := hc i
  have hφ0 : 0 < φ tStar := hpos i
  let ψ : ℝ → ℝ := fun h ↦
    s * (Real.log (φ (tStar - 1 * h)) - Real.log (φ tStar)) +
    (r * (Real.log (φ (tStar - 2 * h)) - Real.log (φ tStar)) +
      (1 - r - s) * (Real.log (φ (tStar - 3 * h)) - Real.log (φ tStar)))
  have hev : ∀ m : ℝ, ∀ᶠ h in 𝓝 (0 : ℝ), 0 < φ (tStar - m * h) := fun m ↦
    continuousAt_const.eventually_lt
      (hφ.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt
      (by simpa using hφ0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hev 1).and ((hev 2).and (hev 3)))
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hψ_smooth : ContDiffOn ℝ 2 ψ (Set.Icc (-(δ / 2)) (δ / 2)) := by
    have hlog : ∀ m : ℝ, (∀ h ∈ Set.Icc (-(δ / 2)) (δ / 2), 0 < φ (tStar - m * h)) →
        ContDiffOn ℝ 2 (fun h ↦ Real.log (φ (tStar - m * h)) - Real.log (φ tStar))
          (Set.Icc (-(δ / 2)) (δ / 2)) := by
      intro m hm
      refine (ContDiffOn.log ?_ (fun h hh ↦ (hm h hh).ne')).sub contDiffOn_const
      exact hφ.contDiffOn.comp (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
        (fun _ _ ↦ Set.mem_univ _)
    have hb : ∀ h ∈ Set.Icc (-(δ / 2)) (δ / 2),
        0 < φ (tStar - 1 * h) ∧ 0 < φ (tStar - 2 * h) ∧ 0 < φ (tStar - 3 * h) := by
      intro h hh
      apply hball
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    exact ((hlog 1 (fun h hh ↦ (hb h hh).1)).const_smul s).add
      (((hlog 2 (fun h hh ↦ (hb h hh).2.1)).const_smul r).add
        ((hlog 3 (fun h hh ↦ (hb h hh).2.2)).const_smul (1 - r - s)))
  have hψ_deriv : HasDerivAt ψ 0 0 := by
    have hd : ∀ m : ℝ, HasDerivAt
        (fun h ↦ Real.log (φ (tStar - m * h)) - Real.log (φ tStar))
        (-m * deriv φ tStar / φ tStar) 0 := by
      intro m
      have h0' : 0 < φ (tStar - m * 0) := by simpa using hφ0
      simpa using (hasDerivAt_log_comp_sub_mul hφ h0').sub_const (Real.log (φ tStar))
    have hsum := ((hd 1).const_mul s).add (((hd 2).const_mul r).add ((hd 3).const_mul (1 - r - s)))
    have hzero : s * (-1 * deriv φ tStar / φ tStar) +
        (r * (-2 * deriv φ tStar / φ tStar) +
          (1 - r - s) * (-3 * deriv φ tStar / φ tStar)) = 0 := by
      have hcomb : s * (-1) + r * (-2) + (1 - r - s) * (-3) = r + 2 * s - 3 := by ring
      calc s * (-1 * deriv φ tStar / φ tStar) +
            (r * (-2 * deriv φ tStar / φ tStar) +
              (1 - r - s) * (-3 * deriv φ tStar / φ tStar))
          = (s * (-1) + r * (-2) + (1 - r - s) * (-3)) * (deriv φ tStar / φ tStar) := by ring
        _ = (r + 2 * s - 3) * (deriv φ tStar / φ tStar) := by rw [hcomb]
        _ = 0 := by rw [hsr, zero_mul]
    rw [hzero] at hsum
    exact hsum
  have hψ_taylor : ∀ h : ℝ, taylorWithinEval ψ 1 Set.univ 0 h = 0 := by
    intro h
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, zero_add,
      pow_one, smul_eq_mul, hψ_deriv.deriv, mul_zero, add_zero]
    dsimp [ψ]
    simp
  have hψ_bigO : ψ =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
    isBigO_pow_succ_of_contDiffOn_of_taylor_zero hδ2 hψ_smooth hψ_taylor
  have hexp_bigO := isBigO_exp_sub_one_comp hψ_bigO
  have hconst : (fun dt : ℝ ↦ φ tStar * (Real.exp (ψ dt) - 1)) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 2) :=
    (isBigO_const_mul_self (φ tStar) _ _).trans hexp_bigO
  refine hconst.congr' ?_ EventuallyEq.rfl
  filter_upwards [hev 1, hev 2, hev 3] with dt h1 h2 h3
  have h1' : 0 < φ (tStar - dt) := by simpa using h1
  have hrhs : mpms2Sigma s r
      (fun j ↦ c j (tStar - 3 * dt))
      (fun j ↦ c j (tStar - 2 * dt))
      (fun j ↦ c j (tStar - dt)) i =
      Real.exp (Real.log (c i tStar) + ψ dt) := by
    simp only [mpms2Sigma_apply, ψ, φ]
    rw [Real.rpow_def_of_pos h1', Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h3,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [one_mul]
    ring
  rw [hrhs, Real.exp_add (Real.log (c i tStar)), Real.exp_log (hpos i)]
  ring

/-- Third-order weight consistency (`Eq. (2.21)`): for any `C³` positive trajectory
`c` and exponents `s, r, p` satisfying `r = -3 * s + 6` and `p = 3 * s - 8`, the MPMS3 weight
satisfies `σ_i(Δt) - c_i(t_{n+1}) = O(Δt^3)` as `Δt → 0`. -/
theorem mpms3Sigma_isBigO {ι : Type*} {c : ι → ℝ → ℝ} {tStar : ℝ}
    (hc : ∀ i, ContDiff ℝ 3 (c i)) (hpos : ∀ i, 0 < c i tStar)
    {s r pExp : ℝ} (hr : r = -3 * s + 6) (hp : pExp = 3 * s - 8) (i : ι) :
    (fun dt : ℝ ↦ mpms3Sigma s r pExp
      (fun j ↦ c j (tStar - 4 * dt))
      (fun j ↦ c j (tStar - 3 * dt))
      (fun j ↦ c j (tStar - 2 * dt))
      (fun j ↦ c j (tStar - dt)) i - c i tStar) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
  let φ := c i
  have hφ : ContDiff ℝ 3 φ := hc i
  have hφ0 : 0 < φ tStar := hpos i
  let qExp : ℝ := 1 - r - s - pExp
  let ψ : ℝ → ℝ := fun h ↦
    s * (Real.log (φ (tStar - 1 * h)) - Real.log (φ tStar)) +
    (r * (Real.log (φ (tStar - 2 * h)) - Real.log (φ tStar)) +
      (pExp * (Real.log (φ (tStar - 3 * h)) - Real.log (φ tStar)) +
        qExp * (Real.log (φ (tStar - 4 * h)) - Real.log (φ tStar))))
  have hev : ∀ m : ℝ, ∀ᶠ h in 𝓝 (0 : ℝ), 0 < φ (tStar - m * h) := fun m ↦
    continuousAt_const.eventually_lt
      (hφ.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt
      (by simpa using hφ0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hev 1).and ((hev 2).and ((hev 3).and (hev 4))))
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hb : ∀ h ∈ Set.Icc (-(δ / 2)) (δ / 2),
      0 < φ (tStar - 1 * h) ∧ 0 < φ (tStar - 2 * h) ∧
      0 < φ (tStar - 3 * h) ∧ 0 < φ (tStar - 4 * h) := by
    intro h hh
    apply hball
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hlog_smooth : ∀ m : ℝ, (∀ h ∈ Set.Icc (-(δ / 2)) (δ / 2), 0 < φ (tStar - m * h)) →
      ContDiffOn ℝ 3 (fun h ↦ Real.log (φ (tStar - m * h)) - Real.log (φ tStar))
        (Set.Icc (-(δ / 2)) (δ / 2)) := by
    intro m hm
    refine (ContDiffOn.log ?_ (fun h hh ↦ (hm h hh).ne')).sub contDiffOn_const
    exact hφ.contDiffOn.comp (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
      (fun _ _ ↦ Set.mem_univ _)
  have hψ_smooth : ContDiffOn ℝ 3 ψ (Set.Icc (-(δ / 2)) (δ / 2)) :=
    ((hlog_smooth 1 (fun h hh ↦ (hb h hh).1)).const_smul s).add
      (((hlog_smooth 2 (fun h hh ↦ (hb h hh).2.1)).const_smul r).add
        (((hlog_smooth 3 (fun h hh ↦ (hb h hh).2.2.1)).const_smul pExp).add
          ((hlog_smooth 4 (fun h hh ↦ (hb h hh).2.2.2)).const_smul qExp)))
  have hψ_deriv : HasDerivAt ψ 0 0 := by
    have hd : ∀ m : ℝ, HasDerivAt
        (fun h ↦ Real.log (φ (tStar - m * h)) - Real.log (φ tStar))
        (-m * deriv φ tStar / φ tStar) 0 := by
      intro m
      have h0' : 0 < φ (tStar - m * 0) := by simpa using hφ0
      simpa using (hasDerivAt_log_comp_sub_mul (hφ.of_le (by norm_num)) h0').sub_const
        (Real.log (φ tStar))
    have hsum := ((hd 1).const_mul s).add
      (((hd 2).const_mul r).add (((hd 3).const_mul pExp).add ((hd 4).const_mul qExp)))
    have hzero : s * (-1 * deriv φ tStar / φ tStar) +
        (r * (-2 * deriv φ tStar / φ tStar) +
          (pExp * (-3 * deriv φ tStar / φ tStar) +
            qExp * (-4 * deriv φ tStar / φ tStar))) = 0 := by
      have hcomb : s * (-1) + r * (-2) + pExp * (-3) + qExp * (-4) = 0 := by
        dsimp [qExp]; rw [hr, hp]; ring
      calc s * (-1 * deriv φ tStar / φ tStar) +
            (r * (-2 * deriv φ tStar / φ tStar) +
              (pExp * (-3 * deriv φ tStar / φ tStar) +
                qExp * (-4 * deriv φ tStar / φ tStar)))
          = (s * (-1) + r * (-2) + pExp * (-3) + qExp * (-4)) *
              (deriv φ tStar / φ tStar) := by ring
        _ = 0 := by rw [hcomb, zero_mul]
    rw [hzero] at hsum
    exact hsum
  have hψ_deriv2 : deriv (deriv ψ) 0 = 0 := by
    have hterm2 : ∀ m : ℝ,
        deriv (deriv (fun h ↦ Real.log (φ (tStar - m * h)) - Real.log (φ tStar))) 0 =
        m ^ 2 * ((iteratedDeriv 2 φ tStar * φ tStar - (deriv φ tStar) ^ 2) / (φ tStar) ^ 2) := by
      intro m
      have hsub : deriv (fun h ↦ Real.log (φ (tStar - m * h)) - Real.log (φ tStar)) =
          deriv (fun h ↦ Real.log (φ (tStar - m * h))) := by
        ext h
        exact deriv_sub_const (Real.log (φ tStar))
      rw [hsub]
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using
        second_deriv_log_comp_sub_mul_zero hφ hφ0
    have hd1_eq : deriv ψ =ᶠ[𝓝 (0 : ℝ)] fun h ↦
        s * deriv (fun x ↦ Real.log (φ (tStar - 1 * x)) - Real.log (φ tStar)) h +
        (r * deriv (fun x ↦ Real.log (φ (tStar - 2 * x)) - Real.log (φ tStar)) h +
          (pExp * deriv (fun x ↦ Real.log (φ (tStar - 3 * x)) - Real.log (φ tStar)) h +
            qExp * deriv (fun x ↦ Real.log (φ (tStar - 4 * x)) - Real.log (φ tStar)) h)) := by
      filter_upwards [Ioo_mem_nhds (by linarith : -(δ / 2) < 0) hδ2] with h hh
      have hdiff : ∀ m : ℝ, (∀ x ∈ Set.Icc (-(δ / 2)) (δ / 2), 0 < φ (tStar - m * x)) →
          DifferentiableAt ℝ (fun x ↦ Real.log (φ (tStar - m * x)) - Real.log (φ tStar)) h := by
        intro m hm
        have hcd_h : ContDiffAt ℝ 3
            (fun x ↦ Real.log (φ (tStar - m * x)) - Real.log (φ tStar)) h :=
          (hlog_smooth m hm).contDiffAt
            (Filter.mem_of_superset (Ioo_mem_nhds hh.1 hh.2) Set.Ioo_subset_Icc_self)
        exact hcd_h.differentiableAt (by norm_num)
      have d1 := ((hdiff 1 (fun x hx ↦ (hb x hx).1)).hasDerivAt.const_mul s)
      have d2 := ((hdiff 2 (fun x hx ↦ (hb x hx).2.1)).hasDerivAt.const_mul r)
      have d3 := ((hdiff 3 (fun x hx ↦ (hb x hx).2.2.1)).hasDerivAt.const_mul pExp)
      have d4 := ((hdiff 4 (fun x hx ↦ (hb x hx).2.2.2)).hasDerivAt.const_mul qExp)
      exact (d1.add (d2.add (d3.add d4))).deriv
    rw [hd1_eq.deriv_eq]
    have hdiff2 : ∀ m : ℝ, DifferentiableAt ℝ
        (deriv (fun x ↦ Real.log (φ (tStar - m * x)) - Real.log (φ tStar))) 0 := by
      intro m
      have heq : deriv (fun x ↦ Real.log (φ (tStar - m * x)) - Real.log (φ tStar)) =ᶠ[𝓝 (0 : ℝ)]
          fun x ↦ -m * deriv φ (tStar - m * x) / φ (tStar - m * x) := by
        filter_upwards [hev m] with x hx
        have hsub' : deriv (fun y ↦ Real.log (φ (tStar - m * y)) - Real.log (φ tStar)) x =
            deriv (fun y ↦ Real.log (φ (tStar - m * y))) x :=
          deriv_sub_const (Real.log (φ tStar))
        rw [hsub']
        exact (hasDerivAt_log_comp_sub_mul (hφ.of_le (by norm_num)) hx).deriv
      rw [heq.differentiableAt_iff]
      have hφ' : ContDiff ℝ 2 (deriv φ) := ContDiff.deriv' hφ
      have hlin_diff : Differentiable ℝ (fun x : ℝ ↦ tStar - m * x) :=
        (differentiable_const tStar).sub ((differentiable_const m).mul differentiable_id)
      have hnum : DifferentiableAt ℝ (fun x ↦ -m * deriv φ (tStar - m * x)) 0 :=
        ((hφ'.differentiable (by norm_num)).comp hlin_diff).differentiableAt.const_mul (-m)
      have hden : DifferentiableAt ℝ (fun x ↦ φ (tStar - m * x)) 0 :=
        ((hφ.differentiable (by norm_num)).comp hlin_diff).differentiableAt
      exact hnum.div hden (by simpa using hφ0.ne')
    have dd1 := ((hdiff2 1).hasDerivAt.const_mul s)
    have dd2 := ((hdiff2 2).hasDerivAt.const_mul r)
    have dd3 := ((hdiff2 3).hasDerivAt.const_mul pExp)
    have dd4 := ((hdiff2 4).hasDerivAt.const_mul qExp)
    have h2_0 : deriv (fun h ↦
        s * deriv (fun x ↦ Real.log (φ (tStar - 1 * x)) - Real.log (φ tStar)) h +
        (r * deriv (fun x ↦ Real.log (φ (tStar - 2 * x)) - Real.log (φ tStar)) h +
          (pExp * deriv (fun x ↦ Real.log (φ (tStar - 3 * x)) - Real.log (φ tStar)) h +
            qExp * deriv (fun x ↦ Real.log (φ (tStar - 4 * x)) - Real.log (φ tStar)) h))) 0 =
        s * deriv (deriv (fun x ↦ Real.log (φ (tStar - 1 * x)) - Real.log (φ tStar))) 0 +
        (r * deriv (deriv (fun x ↦ Real.log (φ (tStar - 2 * x)) - Real.log (φ tStar))) 0 +
          (pExp * deriv (deriv (fun x ↦ Real.log (φ (tStar - 3 * x)) - Real.log (φ tStar))) 0 +
            qExp * deriv (deriv (fun x ↦ Real.log (φ (tStar - 4 * x)) - Real.log (φ tStar))) 0)) :=
      (dd1.add (dd2.add (dd3.add dd4))).deriv
    rw [h2_0, hterm2 1, hterm2 2, hterm2 3, hterm2 4]
    have hcomb2 : s * 1 ^ 2 + r * 2 ^ 2 + pExp * 3 ^ 2 + qExp * 4 ^ 2 = 0 := by
      dsimp [qExp]; rw [hr, hp]; ring
    calc s * (1 ^ 2 * ((iteratedDeriv 2 φ tStar * φ tStar - (deriv φ tStar) ^ 2) /
            (φ tStar) ^ 2)) +
          (r * (2 ^ 2 * ((iteratedDeriv 2 φ tStar * φ tStar - (deriv φ tStar) ^ 2) /
              (φ tStar) ^ 2)) +
            (pExp * (3 ^ 2 * ((iteratedDeriv 2 φ tStar * φ tStar - (deriv φ tStar) ^ 2) /
                (φ tStar) ^ 2)) +
              qExp * (4 ^ 2 * ((iteratedDeriv 2 φ tStar * φ tStar - (deriv φ tStar) ^ 2) /
                  (φ tStar) ^ 2))))
        = (s * 1 ^ 2 + r * 2 ^ 2 + pExp * 3 ^ 2 + qExp * 4 ^ 2) *
            ((iteratedDeriv 2 φ tStar * φ tStar - (deriv φ tStar) ^ 2) / (φ tStar) ^ 2) := by
          ring
      _ = 0 := by rw [hcomb2, zero_mul]
  have hψ_taylor : ∀ h : ℝ, taylorWithinEval ψ 2 Set.univ 0 h = 0 := by
    intro h
    rw [TauCeti.taylorWithinEval_univ_two, hψ_deriv.deriv, hψ_deriv2]
    dsimp [ψ]
    simp
  have hψ_bigO : ψ =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 3) :=
    isBigO_pow_succ_of_contDiffOn_of_taylor_zero hδ2 hψ_smooth hψ_taylor
  have hexp_bigO := isBigO_exp_sub_one_comp hψ_bigO
  have hconst : (fun dt : ℝ ↦ φ tStar * (Real.exp (ψ dt) - 1)) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) :=
    (isBigO_const_mul_self (φ tStar) _ _).trans hexp_bigO
  refine hconst.congr' ?_ EventuallyEq.rfl
  filter_upwards [hev 1, hev 2, hev 3, hev 4] with dt h1 h2 h3 h4
  have h1' : 0 < φ (tStar - dt) := by simpa using h1
  have hrhs : mpms3Sigma s r pExp
      (fun j ↦ c j (tStar - 4 * dt))
      (fun j ↦ c j (tStar - 3 * dt))
      (fun j ↦ c j (tStar - 2 * dt))
      (fun j ↦ c j (tStar - dt)) i =
      Real.exp (Real.log (c i tStar) + ψ dt) := by
    simp only [mpms3Sigma_apply, ψ, φ, qExp]
    rw [Real.rpow_def_of_pos h1', Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h3,
      Real.rpow_def_of_pos h4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [one_mul]
    ring
  rw [hrhs, Real.exp_add (Real.log (c i tStar)), Real.exp_log (hpos i)]
  ring

/-! ### Explicit Multi-Step Truncation Consistency and Full MPMS2/MPMS3 Order -/

/-- Explicit second-order SSP multi-step local truncation error (`Eq. (2.7)`):
`1/4 f(t_* - 3Δt) + 3/4 f(t_* - Δt) + 3/2 Δt f'(t_* - Δt) - f(t_*) = O(Δt^3)`. -/
theorem explicitMS2_truncation_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (tStar : ℝ) :
    (fun dt : ℝ ↦ (1 / 4 : ℝ) * f (tStar - 3 * dt) + (3 / 4 : ℝ) * f (tStar - dt) +
      (3 / 2 : ℝ) * dt * deriv f (tStar - dt) - f tStar) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
  let g : ℝ → ℝ := fun dt ↦
    (1 / 4 : ℝ) * f (tStar - 3 * dt) + (3 / 4 : ℝ) * f (tStar - dt) +
      (3 / 2 : ℝ) * dt * deriv f (tStar - dt) - f tStar
  have hf' : ContDiff ℝ 3 (deriv f) := ContDiff.deriv' hf
  have hg_cd : ContDiff ℝ 3 g := by
    have h1 : ContDiff ℝ 3 (fun dt ↦ (1 / 4 : ℝ) * f (tStar - 3 * dt)) :=
      ((hf.of_le (by norm_num)).comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id))).const_smul (1 / 4 : ℝ)
    have h2 : ContDiff ℝ 3 (fun dt ↦ (3 / 4 : ℝ) * f (tStar - dt)) :=
      ((hf.of_le (by norm_num)).comp (contDiff_const.sub contDiff_id)).const_smul (3 / 4 : ℝ)
    have h3 : ContDiff ℝ 3 (fun dt ↦ (3 / 2 : ℝ) * dt * deriv f (tStar - dt)) :=
      (contDiff_const.mul contDiff_id).mul (hf'.comp (contDiff_const.sub contDiff_id))
    exact ((h1.add h2).add h3).sub contDiff_const
  have hg1 : deriv g 0 = 0 := by
    have hd1 : HasDerivAt (fun dt ↦ (1 / 4 : ℝ) * f (tStar - 3 * dt))
        ((1 / 4 : ℝ) * (deriv f tStar * (-3))) 0 := by
      have hlin : HasDerivAt (fun dt : ℝ ↦ tStar - 3 * dt) (-3) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 3).const_sub tStar
      have hcomp := (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin
      simpa using hcomp.const_mul (1 / 4 : ℝ)
    have hd2 : HasDerivAt (fun dt ↦ (3 / 4 : ℝ) * f (tStar - dt))
        ((3 / 4 : ℝ) * (deriv f tStar * (-1))) 0 := by
      have hlin : HasDerivAt (fun dt : ℝ ↦ tStar - dt) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub tStar
      have hcomp := (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin
      simpa using hcomp.const_mul (3 / 4 : ℝ)
    have hd3 : HasDerivAt (fun dt ↦ (3 / 2 : ℝ) * dt * deriv f (tStar - dt))
        ((3 / 2 : ℝ) * 1 * deriv f (tStar - 0) +
          (3 / 2 : ℝ) * 0 * (deriv (deriv f) (tStar - 0) * (-1))) 0 := by
      have hlin : HasDerivAt (fun dt : ℝ ↦ tStar - dt) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub tStar
      have hdf : HasDerivAt (fun dt ↦ deriv f (tStar - dt))
          (deriv (deriv f) (tStar - 0) * (-1)) 0 :=
        (hf'.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin
      exact ((hasDerivAt_id (0 : ℝ)).const_mul (3 / 2 : ℝ)).mul hdf
    have htot : deriv g 0 =
        (1 / 4 : ℝ) * (deriv f tStar * (-3)) + (3 / 4 : ℝ) * (deriv f tStar * (-1)) +
          ((3 / 2 : ℝ) * 1 * deriv f (tStar - 0) +
            (3 / 2 : ℝ) * 0 * (deriv (deriv f) (tStar - 0) * (-1))) :=
      (((hd1.add hd2).add hd3).sub_const (f tStar)).deriv
    rw [htot]
    simp only [sub_zero]
    ring
  have hg2 : deriv (deriv g) 0 = 0 := by
    have heq : deriv g = fun dt ↦
        -(3 / 4 : ℝ) * deriv f (tStar - 3 * dt) + (3 / 4 : ℝ) * deriv f (tStar - dt) -
          (3 / 2 : ℝ) * dt * deriv (deriv f) (tStar - dt) := by
      ext dt
      have hd1 : HasDerivAt (fun x ↦ (1 / 4 : ℝ) * f (tStar - 3 * x))
          ((1 / 4 : ℝ) * (deriv f (tStar - 3 * dt) * (-3))) dt := by
        have hlin : HasDerivAt (fun x : ℝ ↦ tStar - 3 * x) (-3) dt := by
          simpa using ((hasDerivAt_id dt).const_mul 3).const_sub tStar
        exact ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin).const_mul
          (1 / 4 : ℝ)
      have hd2 : HasDerivAt (fun x ↦ (3 / 4 : ℝ) * f (tStar - x))
          ((3 / 4 : ℝ) * (deriv f (tStar - dt) * (-1))) dt := by
        have hlin : HasDerivAt (fun x : ℝ ↦ tStar - x) (-1) dt := by
          simpa using (hasDerivAt_id dt).const_sub tStar
        exact ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin).const_mul
          (3 / 4 : ℝ)
      have hd3 : HasDerivAt (fun x ↦ (3 / 2 : ℝ) * x * deriv f (tStar - x))
          ((3 / 2 : ℝ) * 1 * deriv f (tStar - dt) +
            (3 / 2 : ℝ) * dt * (deriv (deriv f) (tStar - dt) * (-1))) dt := by
        have hlin : HasDerivAt (fun x : ℝ ↦ tStar - x) (-1) dt := by
          simpa using (hasDerivAt_id dt).const_sub tStar
        have hdf : HasDerivAt (fun x ↦ deriv f (tStar - x))
            (deriv (deriv f) (tStar - dt) * (-1)) dt :=
          (hf'.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin
        exact ((hasDerivAt_id dt).const_mul (3 / 2 : ℝ)).mul hdf
      have hdt : deriv g dt =
          (1 / 4 : ℝ) * (deriv f (tStar - 3 * dt) * (-3)) +
            (3 / 4 : ℝ) * (deriv f (tStar - dt) * (-1)) +
            ((3 / 2 : ℝ) * 1 * deriv f (tStar - dt) +
              (3 / 2 : ℝ) * dt * (deriv (deriv f) (tStar - dt) * (-1))) :=
        (((hd1.add hd2).add hd3).sub_const (f tStar)).deriv
      rw [hdt]
      ring
    rw [heq]
    have hf'' : ContDiff ℝ 2 (deriv (deriv f)) := ContDiff.deriv' hf'
    have h21 : HasDerivAt (fun x ↦ -(3 / 4 : ℝ) * deriv f (tStar - 3 * x))
        (-(3 / 4 : ℝ) * (deriv (deriv f) tStar * (-3))) 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ tStar - 3 * x) (-3) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 3).const_sub tStar
      have hcomp := (hf'.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin
      simpa using hcomp.const_mul (-(3 / 4 : ℝ))
    have h22 : HasDerivAt (fun x ↦ (3 / 4 : ℝ) * deriv f (tStar - x))
        ((3 / 4 : ℝ) * (deriv (deriv f) tStar * (-1))) 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ tStar - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub tStar
      have hcomp := (hf'.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin
      simpa using hcomp.const_mul (3 / 4 : ℝ)
    have h23 : HasDerivAt (fun x ↦ (3 / 2 : ℝ) * x * deriv (deriv f) (tStar - x))
        ((3 / 2 : ℝ) * 1 * deriv (deriv f) (tStar - 0) +
          (3 / 2 : ℝ) * 0 * (deriv (deriv (deriv f)) (tStar - 0) * (-1))) 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ tStar - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub tStar
      have hddf : HasDerivAt (fun x ↦ deriv (deriv f) (tStar - x))
          (deriv (deriv (deriv f)) (tStar - 0) * (-1)) 0 :=
        (hf''.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin
      exact ((hasDerivAt_id (0 : ℝ)).const_mul (3 / 2 : ℝ)).mul hddf
    have h20 : deriv (fun dt ↦ -(3 / 4 : ℝ) * deriv f (tStar - 3 * dt) +
        (3 / 4 : ℝ) * deriv f (tStar - dt) -
        (3 / 2 : ℝ) * dt * deriv (deriv f) (tStar - dt)) 0 =
        -(3 / 4 : ℝ) * (deriv (deriv f) tStar * (-3)) +
          (3 / 4 : ℝ) * (deriv (deriv f) tStar * (-1)) -
          ((3 / 2 : ℝ) * 1 * deriv (deriv f) (tStar - 0) +
            (3 / 2 : ℝ) * 0 * (deriv (deriv (deriv f)) (tStar - 0) * (-1))) :=
      ((h21.add h22).sub h23).deriv
    rw [h20]
    simp only [sub_zero]
    ring
  have htaylor : ∀ h : ℝ, taylorWithinEval g 2 Set.univ 0 h = 0 := by
    intro h
    rw [TauCeti.taylorWithinEval_univ_two, hg1, hg2]
    dsimp [g]
    simp only [mul_zero, sub_zero, zero_mul, add_zero]
    ring
  exact isBigO_pow_succ_of_contDiffOn_of_taylor_zero zero_lt_one hg_cd.contDiffOn htaylor

/-- Second-order local truncation error of the MPMS2 scheme (`Eq. (2.8)`): along any
`C⁴` positive solution `c` of `dc_i/dt = P_i(c) - D_i(c)` with continuous production–destruction
rates and `r + 2 * s - 3 = 0`, the exact solution satisfies the MPMS2 discrete equation up to
`O(Δt^3)`. -/
theorem mpms2_local_truncation_order {ι : Type*} [Fintype ι]
    (sys : ProdDestrSystem ι) {c : ι → ℝ → ℝ} {tStar : ℝ}
    (hc : ∀ i, ContDiff ℝ 4 (c i)) (hpos : ∀ i, 0 < c i tStar)
    (hode : ∀ i t, deriv (c i) t = sys.rhs (fun j ↦ c j t) i)
    (hp_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.p (fun k ↦ c k (tStar - dt)) i j)
    (hd_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.d (fun k ↦ c k (tStar - dt)) i j)
    {s r : ℝ} (hsr : r + 2 * s - 3 = 0) (i : ι) :
    (fun dt : ℝ ↦
      let cPrev2 := fun j ↦ c j (tStar - 3 * dt)
      let cPrev1 := fun j ↦ c j (tStar - 2 * dt)
      let cCurr := fun j ↦ c j (tStar - dt)
      let σ := mpms2Sigma s r cPrev2 cPrev1 cCurr
      c i tStar - ((1 / 4 : ℝ) * cPrev2 i + (3 / 4 : ℝ) * cCurr i +
        (3 / 2 : ℝ) * dt * (∑ j, sys.p cCurr i j * (c j tStar / σ j) -
          ∑ j, sys.d cCurr i j * (c i tStar / σ i)))) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
  have hratio : ∀ j : ι,
      (fun dt : ℝ ↦ c j tStar / mpms2Sigma s r
        (fun k ↦ c k (tStar - 3 * dt))
        (fun k ↦ c k (tStar - 2 * dt))
        (fun k ↦ c k (tStar - dt)) j - 1) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2) := by
    intro j
    have hσ_diff := mpms2Sigma_isBigO (fun k ↦ (hc k).of_le (by norm_num)) hpos hsr j
    have hσ_lim : Tendsto (fun dt : ℝ ↦ mpms2Sigma s r
        (fun k ↦ c k (tStar - 3 * dt))
        (fun k ↦ c k (tStar - 2 * dt))
        (fun k ↦ c k (tStar - dt)) j) (𝓝 (0 : ℝ)) (𝓝 (c j tStar)) := by
      have hp2 : Tendsto (fun dt : ℝ ↦ dt ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have h0' : Tendsto (fun dt : ℝ ↦ dt ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) := tendsto_id.pow 2
        rwa [zero_pow (by norm_num)] at h0'
      have h0 : Tendsto (fun dt : ℝ ↦ mpms2Sigma s r
          (fun k ↦ c k (tStar - 3 * dt))
          (fun k ↦ c k (tStar - 2 * dt))
          (fun k ↦ c k (tStar - dt)) j - c j tStar) (𝓝 (0 : ℝ)) (𝓝 0) :=
        hσ_diff.trans_tendsto hp2
      simpa using h0.add_const (c j tStar)
    have hinv_bound : (fun dt : ℝ ↦ (mpms2Sigma s r
        (fun k ↦ c k (tStar - 3 * dt))
        (fun k ↦ c k (tStar - 2 * dt))
        (fun k ↦ c k (tStar - dt)) j)⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hlim_inv := hσ_lim.inv₀ (hpos j).ne'
      exact hlim_inv.isBigO_one ℝ
    have hprod := hinv_bound.mul hσ_diff.neg_left
    have hinv_eq : ∀ {a b : ℝ}, b ≠ 0 → b⁻¹ * -(b - a) = a / b - 1 := by
      intro a b hb; field_simp; ring
    refine hprod.congr' ?_ (Eventually.of_forall fun dt ↦ by ring)
    filter_upwards [hσ_lim.eventually_ne (hpos j).ne'] with dt hne
    exact hinv_eq hne
  have hp_term : (fun dt : ℝ ↦ (3 / 2 : ℝ) * dt *
      ∑ j, sys.p (fun k ↦ c k (tStar - dt)) i j *
        (c j tStar / mpms2Sigma s r
          (fun k ↦ c k (tStar - 3 * dt))
          (fun k ↦ c k (tStar - 2 * dt))
          (fun k ↦ c k (tStar - dt)) j - 1)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
    have hsum : (fun dt : ℝ ↦ ∑ j, sys.p (fun k ↦ c k (tStar - dt)) i j *
        (c j tStar / mpms2Sigma s r
          (fun k ↦ c k (tStar - 3 * dt))
          (fun k ↦ c k (tStar - 2 * dt))
          (fun k ↦ c k (tStar - dt)) j - 1)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2) := by
      have hfn : (fun dt : ℝ ↦ ∑ j, sys.p (fun k ↦ c k (tStar - dt)) i j *
          (c j tStar / mpms2Sigma s r
            (fun k ↦ c k (tStar - 3 * dt))
            (fun k ↦ c k (tStar - 2 * dt))
            (fun k ↦ c k (tStar - dt)) j - 1)) =
          ∑ j : ι, fun dt : ℝ ↦ sys.p (fun k ↦ c k (tStar - dt)) i j *
            (c j tStar / mpms2Sigma s r
              (fun k ↦ c k (tStar - 3 * dt))
              (fun k ↦ c k (tStar - 2 * dt))
              (fun k ↦ c k (tStar - dt)) j - 1) := by
        ext dt; simp
      rw [hfn]
      refine IsBigO.sum fun j _ ↦ ?_
      have hp1 : (fun dt : ℝ ↦ sys.p (fun k ↦ c k (tStar - dt)) i j) =O[𝓝 (0 : ℝ)]
          (fun _ : ℝ ↦ (1 : ℝ)) :=
        (hp_cont i j).continuousAt.isBigO_one ℝ
      simpa using hp1.mul (hratio j)
    have hdt : (fun dt : ℝ ↦ (3 / 2 : ℝ) * dt) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt) :=
      isBigO_const_mul_self (3 / 2 : ℝ) _ _
    simpa [pow_succ'] using hdt.mul hsum
  have hd_term : (fun dt : ℝ ↦ (3 / 2 : ℝ) * dt *
      ∑ j, sys.d (fun k ↦ c k (tStar - dt)) i j *
        (c i tStar / mpms2Sigma s r
          (fun k ↦ c k (tStar - 3 * dt))
          (fun k ↦ c k (tStar - 2 * dt))
          (fun k ↦ c k (tStar - dt)) i - 1)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
    have hsum : (fun dt : ℝ ↦ ∑ j, sys.d (fun k ↦ c k (tStar - dt)) i j *
        (c i tStar / mpms2Sigma s r
          (fun k ↦ c k (tStar - 3 * dt))
          (fun k ↦ c k (tStar - 2 * dt))
          (fun k ↦ c k (tStar - dt)) i - 1)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2) := by
      have hfn : (fun dt : ℝ ↦ ∑ j, sys.d (fun k ↦ c k (tStar - dt)) i j *
          (c i tStar / mpms2Sigma s r
            (fun k ↦ c k (tStar - 3 * dt))
            (fun k ↦ c k (tStar - 2 * dt))
            (fun k ↦ c k (tStar - dt)) i - 1)) =
          ∑ j : ι, fun dt : ℝ ↦ sys.d (fun k ↦ c k (tStar - dt)) i j *
            (c i tStar / mpms2Sigma s r
              (fun k ↦ c k (tStar - 3 * dt))
              (fun k ↦ c k (tStar - 2 * dt))
              (fun k ↦ c k (tStar - dt)) i - 1) := by
        ext dt; simp
      rw [hfn]
      refine IsBigO.sum fun j _ ↦ ?_
      have hd1 : (fun dt : ℝ ↦ sys.d (fun k ↦ c k (tStar - dt)) i j) =O[𝓝 (0 : ℝ)]
          (fun _ : ℝ ↦ (1 : ℝ)) :=
        (hd_cont i j).continuousAt.isBigO_one ℝ
      simpa using hd1.mul (hratio i)
    have hdt : (fun dt : ℝ ↦ (3 / 2 : ℝ) * dt) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt) :=
      isBigO_const_mul_self (3 / 2 : ℝ) _ _
    simpa [pow_succ'] using hdt.mul hsum
  have hexpl := (explicitMS2_truncation_isBigO (hc i) tStar).neg_left
  have hcomb := (hexpl.sub hp_term).add hd_term
  refine hcomb.congr' (Eventually.of_forall fun dt ↦ ?_) EventuallyEq.rfl
  dsimp only
  simp only [hode, ProdDestrSystem.rhs_apply, ProdDestrSystem.prodSum_apply,
    ProdDestrSystem.destrSum_apply]
  have hsum_id :
      (-(3 / 2 : ℝ) * dt * (∑ j, sys.p (fun k ↦ c k (tStar - dt)) i j -
          ∑ j, sys.d (fun k ↦ c k (tStar - dt)) i j) -
        (3 / 2 : ℝ) * dt * ∑ j, sys.p (fun k ↦ c k (tStar - dt)) i j *
          (c j tStar / mpms2Sigma s r
            (fun k ↦ c k (tStar - 3 * dt)) (fun k ↦ c k (tStar - 2 * dt))
            (fun k ↦ c k (tStar - dt)) j - 1) +
        (3 / 2 : ℝ) * dt * ∑ j, sys.d (fun k ↦ c k (tStar - dt)) i j *
          (c i tStar / mpms2Sigma s r
            (fun k ↦ c k (tStar - 3 * dt)) (fun k ↦ c k (tStar - 2 * dt))
            (fun k ↦ c k (tStar - dt)) i - 1)) =
      -((3 / 2 : ℝ) * dt *
        (∑ j, sys.p (fun k ↦ c k (tStar - dt)) i j *
            (c j tStar / mpms2Sigma s r
              (fun k ↦ c k (tStar - 3 * dt)) (fun k ↦ c k (tStar - 2 * dt))
              (fun k ↦ c k (tStar - dt)) j) -
          ∑ j, sys.d (fun k ↦ c k (tStar - dt)) i j *
            (c i tStar / mpms2Sigma s r
              (fun k ↦ c k (tStar - 3 * dt)) (fun k ↦ c k (tStar - 2 * dt))
              (fun k ↦ c k (tStar - dt)) i))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith [hsum_id]

/-- Third-order local truncation error of the MPMS3 scheme (`Eq. (2.15)`): along any
`C⁵` positive solution `c` of `dc_i/dt = P_i(c) - D_i(c)` with continuous production–destruction
rates and `r = -3 * s + 6`, `p = 3 * s - 8`, the exact solution satisfies the MPMS3 discrete
equation up to `O(Δt^4)`. -/
theorem mpms3_local_truncation_order {ι : Type*} [Fintype ι]
    (sys : ProdDestrSystem ι) {c : ι → ℝ → ℝ} {tStar : ℝ}
    (hc : ∀ i, ContDiff ℝ 5 (c i)) (hpos : ∀ i, 0 < c i tStar)
    (hode : ∀ i t, deriv (c i) t = sys.rhs (fun j ↦ c j t) i)
    (hp_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.p (fun k ↦ c k (tStar - dt)) i j)
    (hp3_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.p (fun k ↦ c k (tStar - 4 * dt)) i j)
    (hd_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.d (fun k ↦ c k (tStar - dt)) i j)
    (hd3_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.d (fun k ↦ c k (tStar - 4 * dt)) i j)
    {s r pExp : ℝ} (hr : r = -3 * s + 6) (hp : pExp = 3 * s - 8) (i : ι) :
    (fun dt : ℝ ↦
      let cPrev3 := fun j ↦ c j (tStar - 4 * dt)
      let cPrev2 := fun j ↦ c j (tStar - 3 * dt)
      let cPrev1 := fun j ↦ c j (tStar - 2 * dt)
      let cCurr := fun j ↦ c j (tStar - dt)
      let σ := mpms3Sigma s r pExp cPrev3 cPrev2 cPrev1 cCurr
      c i tStar - ((11 / 27 : ℝ) * cPrev3 i + (16 / 27 : ℝ) * cCurr i +
        dt * (∑ j, ((4 / 9 : ℝ) * sys.p cPrev3 i j + (16 / 9 : ℝ) * sys.p cCurr i j) *
            (c j tStar / σ j) -
          ∑ j, ((4 / 9 : ℝ) * sys.d cPrev3 i j + (16 / 9 : ℝ) * sys.d cCurr i j) *
            (c i tStar / σ i)))) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 4) := by
  have hexpl : (fun dt : ℝ ↦ (11 / 27 : ℝ) * c i (tStar - 4 * dt) +
      (16 / 27 : ℝ) * c i (tStar - dt) +
      dt * ((4 / 9 : ℝ) * deriv (c i) (tStar - 4 * dt) +
        (16 / 9 : ℝ) * deriv (c i) (tStar - dt)) - c i tStar) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 4) := by
    let f := c i
    have hf : ContDiff ℝ 5 f := hc i
    have hf' : ContDiff ℝ 4 (deriv f) := ContDiff.deriv' hf
    have hf'' : ContDiff ℝ 3 (deriv (deriv f)) := ContDiff.deriv' hf'
    have hf''' : ContDiff ℝ 2 (deriv (deriv (deriv f))) := ContDiff.deriv' hf''
    let g : ℝ → ℝ := fun dt ↦
      (11 / 27 : ℝ) * f (tStar - 4 * dt) + (16 / 27 : ℝ) * f (tStar - dt) +
        dt * ((4 / 9 : ℝ) * deriv f (tStar - 4 * dt) + (16 / 9 : ℝ) * deriv f (tStar - dt)) -
        f tStar
    have hg_cd : ContDiff ℝ 4 g := by
      have h1 : ContDiff ℝ 4 (fun dt ↦ (11 / 27 : ℝ) * f (tStar - 4 * dt)) :=
        ((hf.of_le (by norm_num)).comp
          (contDiff_const.sub (contDiff_const.mul contDiff_id))).const_smul (11 / 27 : ℝ)
      have h2 : ContDiff ℝ 4 (fun dt ↦ (16 / 27 : ℝ) * f (tStar - dt)) :=
        ((hf.of_le (by norm_num)).comp (contDiff_const.sub contDiff_id)).const_smul (16 / 27 : ℝ)
      have h3a : ContDiff ℝ 4 (fun dt ↦ (4 / 9 : ℝ) * deriv f (tStar - 4 * dt)) :=
        (hf'.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).const_smul (4 / 9 : ℝ)
      have h3b : ContDiff ℝ 4 (fun dt ↦ (16 / 9 : ℝ) * deriv f (tStar - dt)) :=
        (hf'.comp (contDiff_const.sub contDiff_id)).const_smul (16 / 9 : ℝ)
      exact ((h1.add h2).add (contDiff_id.mul (h3a.add h3b))).sub contDiff_const
    have hderiv1 : deriv g = fun dt ↦
        -(32 / 27 : ℝ) * deriv f (tStar - 4 * dt) + (32 / 27 : ℝ) * deriv f (tStar - dt) -
          dt * ((16 / 9 : ℝ) * deriv (deriv f) (tStar - 4 * dt) +
            (16 / 9 : ℝ) * deriv (deriv f) (tStar - dt)) := by
      ext dt
      have hlin4 : HasDerivAt (fun x : ℝ ↦ tStar - 4 * x) (-4) dt := by
        simpa using ((hasDerivAt_id dt).const_mul 4).const_sub tStar
      have hlin1 : HasDerivAt (fun x : ℝ ↦ tStar - x) (-1) dt := by
        simpa using (hasDerivAt_id dt).const_sub tStar
      have hd1 :=
        ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin4).const_mul
          (11 / 27 : ℝ)
      have hd2 :=
        ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin1).const_mul
          (16 / 27 : ℝ)
      have hd3a :=
        ((hf'.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin4).const_mul
          (4 / 9 : ℝ)
      have hd3b :=
        ((hf'.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin1).const_mul
          (16 / 9 : ℝ)
      have hprod := (hasDerivAt_id dt).mul (hd3a.add hd3b)
      have hdt1 : deriv g dt =
          (11 / 27 : ℝ) * (deriv f (tStar - 4 * dt) * (-4)) +
            (16 / 27 : ℝ) * (deriv f (tStar - dt) * (-1)) +
            (1 * ((4 / 9 : ℝ) * deriv f (tStar - 4 * dt) + (16 / 9 : ℝ) * deriv f (tStar - dt)) +
              dt * ((4 / 9 : ℝ) * (deriv (deriv f) (tStar - 4 * dt) * (-4)) +
                (16 / 9 : ℝ) * (deriv (deriv f) (tStar - dt) * (-1)))) :=
        (((hd1.add hd2).add hprod).sub_const (f tStar)).deriv
      rw [hdt1]
      ring
    have hderiv2 : deriv (deriv g) = fun dt ↦
        (80 / 27 : ℝ) * deriv (deriv f) (tStar - 4 * dt) -
          (80 / 27 : ℝ) * deriv (deriv f) (tStar - dt) +
          dt * ((64 / 9 : ℝ) * deriv (deriv (deriv f)) (tStar - 4 * dt) +
            (16 / 9 : ℝ) * deriv (deriv (deriv f)) (tStar - dt)) := by
      rw [hderiv1]
      ext dt
      have hlin4 : HasDerivAt (fun x : ℝ ↦ tStar - 4 * x) (-4) dt := by
        simpa using ((hasDerivAt_id dt).const_mul 4).const_sub tStar
      have hlin1 : HasDerivAt (fun x : ℝ ↦ tStar - x) (-1) dt := by
        simpa using (hasDerivAt_id dt).const_sub tStar
      have hd1 :=
        ((hf'.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin4).const_mul
          (-(32 / 27 : ℝ))
      have hd2 :=
        ((hf'.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin1).const_mul
          (32 / 27 : ℝ)
      have hd3a :=
        ((hf''.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin4).const_mul
          (16 / 9 : ℝ)
      have hd3b :=
        ((hf''.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp dt hlin1).const_mul
          (16 / 9 : ℝ)
      have hprod := (hasDerivAt_id dt).mul (hd3a.add hd3b)
      have hdt2 : deriv (fun dt ↦
          -(32 / 27 : ℝ) * deriv f (tStar - 4 * dt) + (32 / 27 : ℝ) * deriv f (tStar - dt) -
            dt * ((16 / 9 : ℝ) * deriv (deriv f) (tStar - 4 * dt) +
              (16 / 9 : ℝ) * deriv (deriv f) (tStar - dt))) dt =
          -(32 / 27 : ℝ) * (deriv (deriv f) (tStar - 4 * dt) * (-4)) +
            (32 / 27 : ℝ) * (deriv (deriv f) (tStar - dt) * (-1)) -
            (1 * ((16 / 9 : ℝ) * deriv (deriv f) (tStar - 4 * dt) +
              (16 / 9 : ℝ) * deriv (deriv f) (tStar - dt)) +
              dt * ((16 / 9 : ℝ) * (deriv (deriv (deriv f)) (tStar - 4 * dt) * (-4)) +
                (16 / 9 : ℝ) * (deriv (deriv (deriv f)) (tStar - dt) * (-1)))) :=
        ((hd1.add hd2).sub hprod).deriv
      rw [hdt2]
      ring
    have hg3 : iteratedDeriv 3 g 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hderiv2]
      have hlin4 : HasDerivAt (fun x : ℝ ↦ tStar - 4 * x) (-4) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 4).const_sub tStar
      have hlin1 : HasDerivAt (fun x : ℝ ↦ tStar - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub tStar
      have hd1 :=
        ((hf''.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin4).const_mul
          (80 / 27 : ℝ)
      have hd2 :=
        ((hf''.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin1).const_mul
          (-(80 / 27 : ℝ))
      have hd3a :=
        ((hf'''.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin4).const_mul
          (64 / 9 : ℝ)
      have hd3b :=
        ((hf'''.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0 hlin1).const_mul
          (16 / 9 : ℝ)
      have hprod := (hasDerivAt_id (0 : ℝ)).mul (hd3a.add hd3b)
      have hdt3 : deriv (fun dt ↦
          (80 / 27 : ℝ) * deriv (deriv f) (tStar - 4 * dt) -
            (80 / 27 : ℝ) * deriv (deriv f) (tStar - dt) +
            dt * ((64 / 9 : ℝ) * deriv (deriv (deriv f)) (tStar - 4 * dt) +
              (16 / 9 : ℝ) * deriv (deriv (deriv f)) (tStar - dt))) 0 =
          (80 / 27 : ℝ) * (deriv (deriv (deriv f)) (tStar - 4 * 0) * (-4)) +
            -(80 / 27 : ℝ) * (deriv (deriv (deriv f)) (tStar - 0) * (-1)) +
            (1 * ((64 / 9 : ℝ) * deriv (deriv (deriv f)) (tStar - 4 * 0) +
              (16 / 9 : ℝ) * deriv (deriv (deriv f)) (tStar - 0)) +
              0 * ((64 / 9 : ℝ) * (deriv (deriv (deriv (deriv f))) (tStar - 4 * 0) * (-4)) +
                (16 / 9 : ℝ) * (deriv (deriv (deriv (deriv f))) (tStar - 0) * (-1)))) := by
        convert ((hd1.add hd2).add hprod).deriv using 1
        · congr 1; ext dt; simp [sub_eq_add_neg]
        · simp
      rw [hdt3]
      simp only [mul_zero, sub_zero]
      ring
    have htaylor : ∀ h : ℝ, taylorWithinEval g 3 Set.univ 0 h = 0 := by
      intro h
      rw [taylorWithinEval_succ, TauCeti.taylorWithinEval_univ_two,
        iteratedDerivWithin_univ, hg3, hderiv2, hderiv1]
      dsimp [g]
      simp only [mul_zero, sub_zero, zero_mul, add_zero]
      ring
    exact isBigO_pow_succ_of_contDiffOn_of_taylor_zero zero_lt_one hg_cd.contDiffOn htaylor
  have hratio : ∀ j : ι,
      (fun dt : ℝ ↦ c j tStar / mpms3Sigma s r pExp
        (fun k ↦ c k (tStar - 4 * dt))
        (fun k ↦ c k (tStar - 3 * dt))
        (fun k ↦ c k (tStar - 2 * dt))
        (fun k ↦ c k (tStar - dt)) j - 1) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
    intro j
    have hσ_diff := mpms3Sigma_isBigO (fun k ↦ (hc k).of_le (by norm_num)) hpos hr hp j
    have hσ_lim : Tendsto (fun dt : ℝ ↦ mpms3Sigma s r pExp
        (fun k ↦ c k (tStar - 4 * dt))
        (fun k ↦ c k (tStar - 3 * dt))
        (fun k ↦ c k (tStar - 2 * dt))
        (fun k ↦ c k (tStar - dt)) j) (𝓝 (0 : ℝ)) (𝓝 (c j tStar)) := by
      have hp3 : Tendsto (fun dt : ℝ ↦ dt ^ 3) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have h0' : Tendsto (fun dt : ℝ ↦ dt ^ 3) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 3)) := tendsto_id.pow 3
        rwa [zero_pow (by norm_num)] at h0'
      have h0 : Tendsto (fun dt : ℝ ↦ mpms3Sigma s r pExp
          (fun k ↦ c k (tStar - 4 * dt))
          (fun k ↦ c k (tStar - 3 * dt))
          (fun k ↦ c k (tStar - 2 * dt))
          (fun k ↦ c k (tStar - dt)) j - c j tStar) (𝓝 (0 : ℝ)) (𝓝 0) :=
        hσ_diff.trans_tendsto hp3
      simpa using h0.add_const (c j tStar)
    have hinv_bound : (fun dt : ℝ ↦ (mpms3Sigma s r pExp
        (fun k ↦ c k (tStar - 4 * dt))
        (fun k ↦ c k (tStar - 3 * dt))
        (fun k ↦ c k (tStar - 2 * dt))
        (fun k ↦ c k (tStar - dt)) j)⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (hσ_lim.inv₀ (hpos j).ne').isBigO_one ℝ
    have hprod := hinv_bound.mul hσ_diff.neg_left
    have hinv_eq : ∀ {a b : ℝ}, b ≠ 0 → b⁻¹ * -(b - a) = a / b - 1 := by
      intro a b hb; field_simp; ring
    refine hprod.congr' ?_ (Eventually.of_forall fun dt ↦ by ring)
    filter_upwards [hσ_lim.eventually_ne (hpos j).ne'] with dt hne
    exact hinv_eq hne
  have hp_term : (fun dt : ℝ ↦ dt *
      ∑ j, ((4 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - 4 * dt)) i j +
          (16 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - dt)) i j) *
        (c j tStar / mpms3Sigma s r pExp
          (fun k ↦ c k (tStar - 4 * dt))
          (fun k ↦ c k (tStar - 3 * dt))
          (fun k ↦ c k (tStar - 2 * dt))
          (fun k ↦ c k (tStar - dt)) j - 1)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 4) := by
    have hsum : (fun dt : ℝ ↦
        ∑ j, ((4 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - 4 * dt)) i j +
            (16 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - dt)) i j) *
          (c j tStar / mpms3Sigma s r pExp
            (fun k ↦ c k (tStar - 4 * dt))
            (fun k ↦ c k (tStar - 3 * dt))
            (fun k ↦ c k (tStar - 2 * dt))
            (fun k ↦ c k (tStar - dt)) j - 1)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
      have hfn : (fun dt : ℝ ↦
          ∑ j, ((4 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - 4 * dt)) i j +
              (16 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - dt)) i j) *
            (c j tStar / mpms3Sigma s r pExp
              (fun k ↦ c k (tStar - 4 * dt))
              (fun k ↦ c k (tStar - 3 * dt))
              (fun k ↦ c k (tStar - 2 * dt))
              (fun k ↦ c k (tStar - dt)) j - 1)) =
          ∑ j : ι, fun dt : ℝ ↦
            ((4 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - 4 * dt)) i j +
              (16 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - dt)) i j) *
              (c j tStar / mpms3Sigma s r pExp
                (fun k ↦ c k (tStar - 4 * dt))
                (fun k ↦ c k (tStar - 3 * dt))
                (fun k ↦ c k (tStar - 2 * dt))
                (fun k ↦ c k (tStar - dt)) j - 1) := by
        ext dt; simp
      rw [hfn]
      refine IsBigO.sum fun j _ ↦ ?_
      have hc1 : Continuous fun dt : ℝ ↦
          (4 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - 4 * dt)) i j +
            (16 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - dt)) i j :=
        (continuous_const.mul (hp3_cont i j)).add (continuous_const.mul (hp_cont i j))
      simpa using (hc1.continuousAt.isBigO_one ℝ).mul (hratio j)
    simpa [pow_succ'] using (isBigO_refl id (𝓝 (0 : ℝ))).mul hsum
  have hd_term : (fun dt : ℝ ↦ dt *
      ∑ j, ((4 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - 4 * dt)) i j +
          (16 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - dt)) i j) *
        (c i tStar / mpms3Sigma s r pExp
          (fun k ↦ c k (tStar - 4 * dt))
          (fun k ↦ c k (tStar - 3 * dt))
          (fun k ↦ c k (tStar - 2 * dt))
          (fun k ↦ c k (tStar - dt)) i - 1)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 4) := by
    have hsum : (fun dt : ℝ ↦
        ∑ j, ((4 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - 4 * dt)) i j +
            (16 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - dt)) i j) *
          (c i tStar / mpms3Sigma s r pExp
            (fun k ↦ c k (tStar - 4 * dt))
            (fun k ↦ c k (tStar - 3 * dt))
            (fun k ↦ c k (tStar - 2 * dt))
            (fun k ↦ c k (tStar - dt)) i - 1)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
      have hfn : (fun dt : ℝ ↦
          ∑ j, ((4 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - 4 * dt)) i j +
              (16 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - dt)) i j) *
            (c i tStar / mpms3Sigma s r pExp
              (fun k ↦ c k (tStar - 4 * dt))
              (fun k ↦ c k (tStar - 3 * dt))
              (fun k ↦ c k (tStar - 2 * dt))
              (fun k ↦ c k (tStar - dt)) i - 1)) =
          ∑ j : ι, fun dt : ℝ ↦
            ((4 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - 4 * dt)) i j +
              (16 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - dt)) i j) *
              (c i tStar / mpms3Sigma s r pExp
                (fun k ↦ c k (tStar - 4 * dt))
                (fun k ↦ c k (tStar - 3 * dt))
                (fun k ↦ c k (tStar - 2 * dt))
                (fun k ↦ c k (tStar - dt)) i - 1) := by
        ext dt; simp
      rw [hfn]
      refine IsBigO.sum fun j _ ↦ ?_
      have hc1 : Continuous fun dt : ℝ ↦
          (4 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - 4 * dt)) i j +
            (16 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - dt)) i j :=
        (continuous_const.mul (hd3_cont i j)).add (continuous_const.mul (hd_cont i j))
      simpa using (hc1.continuousAt.isBigO_one ℝ).mul (hratio i)
    simpa [pow_succ'] using (isBigO_refl id (𝓝 (0 : ℝ))).mul hsum
  have hcomb := (hexpl.neg_left.sub hp_term).add hd_term
  refine hcomb.congr' (Eventually.of_forall fun dt ↦ ?_) EventuallyEq.rfl
  dsimp only
  simp only [hode, ProdDestrSystem.rhs_apply, ProdDestrSystem.prodSum_apply,
    ProdDestrSystem.destrSum_apply]
  have hsum_id :
      (-dt * ((4 / 9 : ℝ) * (∑ j, sys.p (fun k ↦ c k (tStar - 4 * dt)) i j -
          ∑ j, sys.d (fun k ↦ c k (tStar - 4 * dt)) i j) +
        (16 / 9 : ℝ) * (∑ j, sys.p (fun k ↦ c k (tStar - dt)) i j -
          ∑ j, sys.d (fun k ↦ c k (tStar - dt)) i j)) -
        dt * ∑ j, ((4 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - 4 * dt)) i j +
            (16 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - dt)) i j) *
          (c j tStar / mpms3Sigma s r pExp
            (fun k ↦ c k (tStar - 4 * dt)) (fun k ↦ c k (tStar - 3 * dt))
            (fun k ↦ c k (tStar - 2 * dt)) (fun k ↦ c k (tStar - dt)) j - 1) +
        dt * ∑ j, ((4 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - 4 * dt)) i j +
            (16 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - dt)) i j) *
          (c i tStar / mpms3Sigma s r pExp
            (fun k ↦ c k (tStar - 4 * dt)) (fun k ↦ c k (tStar - 3 * dt))
            (fun k ↦ c k (tStar - 2 * dt)) (fun k ↦ c k (tStar - dt)) i - 1)) =
      -(dt *
        (∑ j, ((4 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - 4 * dt)) i j +
            (16 / 9 : ℝ) * sys.p (fun k ↦ c k (tStar - dt)) i j) *
          (c j tStar / mpms3Sigma s r pExp
            (fun k ↦ c k (tStar - 4 * dt)) (fun k ↦ c k (tStar - 3 * dt))
            (fun k ↦ c k (tStar - 2 * dt)) (fun k ↦ c k (tStar - dt)) j) -
          ∑ j, ((4 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - 4 * dt)) i j +
            (16 / 9 : ℝ) * sys.d (fun k ↦ c k (tStar - dt)) i j) *
          (c i tStar / mpms3Sigma s r pExp
            (fun k ↦ c k (tStar - 4 * dt)) (fun k ↦ c k (tStar - 3 * dt))
            (fun k ↦ c k (tStar - 2 * dt)) (fun k ↦ c k (tStar - dt)) i))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith [hsum_id]

/-! ### Exponent-Sign Necessity and Actual One-Step Local Error -/

/-- Under the MPMS2 second-order condition `r + 2 * s - 3 = 0`, at least one of the history
exponents `r` or `1 - r - s` is strictly negative, so strict positivity of the earlier history
states cannot be dropped in `mpms2Sigma`. -/
theorem mpms2_exponents_exists_neg {s r : ℝ} (hsr : r + 2 * s - 3 = 0) :
    r < 0 ∨ 1 - r - s < 0 := by
  by_contra h
  push Not at h
  linarith

/-- Under the MPMS3 third-order conditions `r = -3 * s + 6` and `p = 3 * s - 8`, at least one of
the history exponents `r` or `p` is strictly negative, so strict positivity of the earlier history
states cannot be dropped in `mpms3Sigma`. -/
theorem mpms3_exponents_exists_neg {s r pExp : ℝ}
    (hr : r = -3 * s + 6) (hp : pExp = 3 * s - 8) :
    r < 0 ∨ pExp < 0 := by
  by_contra h
  push Not at h
  linarith

/-- One-step local error of the solved MPMS2 iterate (`Eq. (2.8)`): along any `C⁴`
positive solution `c` of a balanced production–destruction system with continuous rates and
`r + 2 * s - 3 = 0`, `mpms2Step ... i - c i tStar = O(Δt^3)` as `Δt → 0⁺`. -/
theorem mpms2Step_local_error_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {c : ι → ℝ → ℝ} {tStar : ℝ}
    (hc : ∀ i, ContDiff ℝ 4 (c i)) (hpos : ∀ i, 0 < c i tStar)
    (hode : ∀ i t, deriv (c i) t = sys.rhs (fun j ↦ c j t) i)
    (hp_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.p (fun k ↦ c k (tStar - dt)) i j)
    (hd_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.d (fun k ↦ c k (tStar - dt)) i j)
    {s r : ℝ} (hsr : r + 2 * s - 3 = 0) (i : ι) :
    (fun dt : ℝ ↦ mpms2Step sys dt s r
      (fun j ↦ c j (tStar - 3 * dt))
      (fun j ↦ c j (tStar - 2 * dt))
      (fun j ↦ c j (tStar - dt)) i - c i tStar) =O[𝓝[≥] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
  rw [ProdDestrSystem.isBalanced_def] at hbal
  let res : ι → ℝ → ℝ := fun j dt ↦
    let cPrev2 := fun k ↦ c k (tStar - 3 * dt)
    let cPrev1 := fun k ↦ c k (tStar - 2 * dt)
    let cCurr := fun k ↦ c k (tStar - dt)
    let σ := mpms2Sigma s r cPrev2 cPrev1 cCurr
    c j tStar - ((1 / 4 : ℝ) * cPrev2 j + (3 / 4 : ℝ) * cCurr j +
      (3 / 2 : ℝ) * dt * (∑ k, sys.p cCurr j k * (c k tStar / σ k) -
        ∑ k, sys.d cCurr j k * (c j tStar / σ j)))
  have hsum_bigO : (fun dt : ℝ ↦ ∑ j : ι, |res j dt|) =O[𝓝[≥] (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
    have hfn : (fun dt : ℝ ↦ ∑ j : ι, |res j dt|) = ∑ j : ι, fun dt : ℝ ↦ ‖res j dt‖ := by
      ext dt; simp [Real.norm_eq_abs]
    rw [hfn]
    refine IsBigO.sum fun j _ ↦ ?_
    exact ((mpms2_local_truncation_order sys hc hpos hode hp_cont hd_cont hsr j).mono
      nhdsWithin_le_nhds).norm_left
  have hpos_ev : ∀ m : ℝ, ∀ᶠ dt in 𝓝[≥] (0 : ℝ), ∀ j : ι, 0 < c j (tStar - m * dt) := fun m ↦
    (Filter.eventually_all.mpr fun j ↦
      continuousAt_const.eventually_lt
        ((hc j).continuous.comp
          (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt
        (by simpa using hpos j)).filter_mono nhdsWithin_le_nhds
  have hle_bigO : (fun dt : ℝ ↦ mpms2Step sys dt s r
      (fun j ↦ c j (tStar - 3 * dt))
      (fun j ↦ c j (tStar - 2 * dt))
      (fun j ↦ c j (tStar - dt)) i - c i tStar) =O[𝓝[≥] (0 : ℝ)]
      (fun dt : ℝ ↦ ∑ j : ι, |res j dt|) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin, hpos_ev 1, hpos_ev 2, hpos_ev 3] with dt hdt h1 h2 h3
    have h1' : ∀ j : ι, 0 < c j (tStar - dt) := fun j ↦ by simpa using h1 j
    have hc0 : ∀ j : ι, 0 ≤ c j (tStar - dt) := fun j ↦ (h1' j).le
    have hdt' : 0 ≤ (3 / 2 : ℝ) * dt := by linarith [Set.mem_Ici.mp hdt]
    have hbound := abs_patankarSolve_sub_le_sum_abs_residual hdt'
      (fun j k ↦ (hbal _ hc0 j k).2) (fun j k ↦ (hbal _ hc0 j k).1)
      (mpms2Sigma_pos s r h3 h2 h1')
      (fun j ↦ (1 / 4 : ℝ) * c j (tStar - 3 * dt) + (3 / 4 : ℝ) * c j (tStar - dt))
      (fun j ↦ c j tStar) i
    have hsum_nn : 0 ≤ ∑ j : ι, |res j dt| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hsum_nn]
    exact hbound
  exact hle_bigO.trans hsum_bigO

/-- One-step local error of the solved MPMS3 iterate (`Eq. (2.15)`): along any `C⁵`
positive solution `c` of a balanced production–destruction system with continuous rates and
`r = -3 * s + 6`, `p = 3 * s - 8`, `mpms3Step ... i - c i tStar = O(Δt^4)` as `Δt → 0⁺`. -/
theorem mpms3Step_local_error_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {c : ι → ℝ → ℝ} {tStar : ℝ}
    (hc : ∀ i, ContDiff ℝ 5 (c i)) (hpos : ∀ i, 0 < c i tStar)
    (hode : ∀ i t, deriv (c i) t = sys.rhs (fun j ↦ c j t) i)
    (hp_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.p (fun k ↦ c k (tStar - dt)) i j)
    (hp3_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.p (fun k ↦ c k (tStar - 4 * dt)) i j)
    (hd_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.d (fun k ↦ c k (tStar - dt)) i j)
    (hd3_cont : ∀ i j, Continuous fun dt : ℝ ↦ sys.d (fun k ↦ c k (tStar - 4 * dt)) i j)
    {s r pExp : ℝ} (hr : r = -3 * s + 6) (hp : pExp = 3 * s - 8) (i : ι) :
    (fun dt : ℝ ↦ mpms3Step sys dt s r pExp
      (fun j ↦ c j (tStar - 4 * dt))
      (fun j ↦ c j (tStar - 3 * dt))
      (fun j ↦ c j (tStar - 2 * dt))
      (fun j ↦ c j (tStar - dt)) i - c i tStar) =O[𝓝[≥] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 4) := by
  rw [ProdDestrSystem.isBalanced_def] at hbal
  let res : ι → ℝ → ℝ := fun j dt ↦
    let cPrev3 := fun k ↦ c k (tStar - 4 * dt)
    let cPrev2 := fun k ↦ c k (tStar - 3 * dt)
    let cPrev1 := fun k ↦ c k (tStar - 2 * dt)
    let cCurr := fun k ↦ c k (tStar - dt)
    let σ := mpms3Sigma s r pExp cPrev3 cPrev2 cPrev1 cCurr
    c j tStar - ((11 / 27 : ℝ) * cPrev3 j + (16 / 27 : ℝ) * cCurr j +
      dt * (∑ k, ((4 / 9 : ℝ) * sys.p cPrev3 j k + (16 / 9 : ℝ) * sys.p cCurr j k) *
          (c k tStar / σ k) -
        ∑ k, ((4 / 9 : ℝ) * sys.d cPrev3 j k + (16 / 9 : ℝ) * sys.d cCurr j k) *
          (c j tStar / σ j)))
  have hsum_bigO : (fun dt : ℝ ↦ ∑ j : ι, |res j dt|) =O[𝓝[≥] (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 4) := by
    have hfn : (fun dt : ℝ ↦ ∑ j : ι, |res j dt|) = ∑ j : ι, fun dt : ℝ ↦ ‖res j dt‖ := by
      ext dt; simp [Real.norm_eq_abs]
    rw [hfn]
    refine IsBigO.sum fun j _ ↦ ?_
    exact ((mpms3_local_truncation_order sys hc hpos hode hp_cont hp3_cont hd_cont hd3_cont
      hr hp j).mono nhdsWithin_le_nhds).norm_left
  have hpos_ev : ∀ m : ℝ, ∀ᶠ dt in 𝓝[≥] (0 : ℝ), ∀ j : ι, 0 < c j (tStar - m * dt) := fun m ↦
    (Filter.eventually_all.mpr fun j ↦
      continuousAt_const.eventually_lt
        ((hc j).continuous.comp
          (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt
        (by simpa using hpos j)).filter_mono nhdsWithin_le_nhds
  have hle_bigO : (fun dt : ℝ ↦ mpms3Step sys dt s r pExp
      (fun j ↦ c j (tStar - 4 * dt))
      (fun j ↦ c j (tStar - 3 * dt))
      (fun j ↦ c j (tStar - 2 * dt))
      (fun j ↦ c j (tStar - dt)) i - c i tStar) =O[𝓝[≥] (0 : ℝ)]
      (fun dt : ℝ ↦ ∑ j : ι, |res j dt|) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin, hpos_ev 1, hpos_ev 2, hpos_ev 3, hpos_ev 4] with
      dt hdt h1 h2 h3 h4
    have h1' : ∀ j : ι, 0 < c j (tStar - dt) := fun j ↦ by simpa using h1 j
    have hc0 : ∀ j : ι, 0 ≤ c j (tStar - dt) := fun j ↦ (h1' j).le
    have hc40 : ∀ j : ι, 0 ≤ c j (tStar - 4 * dt) := fun j ↦ (h4 j).le
    have hbound := abs_patankarSolve_sub_le_sum_abs_residual (Set.mem_Ici.mp hdt)
      (p := fun j k ↦ (4 / 9 : ℝ) * sys.p (fun l ↦ c l (tStar - 4 * dt)) j k +
        (16 / 9 : ℝ) * sys.p (fun l ↦ c l (tStar - dt)) j k)
      (d := fun j k ↦ (4 / 9 : ℝ) * sys.d (fun l ↦ c l (tStar - 4 * dt)) j k +
        (16 / 9 : ℝ) * sys.d (fun l ↦ c l (tStar - dt)) j k)
      (fun j k ↦ by rw [(hbal _ hc40 j k).2, (hbal _ hc0 j k).2])
      (fun j k ↦ add_nonneg (mul_nonneg (by norm_num) (hbal _ hc40 j k).1)
        (mul_nonneg (by norm_num) (hbal _ hc0 j k).1))
      (mpms3Sigma_pos s r pExp h4 h3 h2 h1')
      (fun j ↦ (11 / 27 : ℝ) * c j (tStar - 4 * dt) + (16 / 27 : ℝ) * c j (tStar - dt))
      (fun j ↦ c j tStar) i
    have hsum_nn : 0 ≤ ∑ j : ι, |res j dt| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hsum_nn]
    exact hbound
  exact hle_bigO.trans hsum_bigO

end Papers.arxiv_2211_05600
