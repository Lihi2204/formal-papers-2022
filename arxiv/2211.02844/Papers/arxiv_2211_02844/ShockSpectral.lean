module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.ReverseDuality
public import Papers.arxiv_2211_02844.BoundaryParams

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Single-Shock Biased Random Walk Generator, Reversibility, and Spectral Decomposition

Continuous-time biased simple random walk on `Fin L` with reflecting boundaries arising from the
single-shock sector of the open ASEP (`arXiv:2211.02844v1`, Remark `\label{Rem:RW}` and Theorem
`\label{Theo:Evolution1shock}`):

1. **Generator, rates, and irreducibility**: reflecting boundary rates
   `Papers.arxiv_2211_02844.rwLeftRate` and `Papers.arxiv_2211_02844.rwRightRate`, conservative
   jump rate kernel `Papers.arxiv_2211_02844.rwJumpRate`, generator
   `Papers.arxiv_2211_02844.rwGen`, tridiagonal Toeplitz intensity matrix
   `Papers.arxiv_2211_02844.rwMatrix`, Markov generator property
   `Papers.arxiv_2211_02844.isMarkovGenerator_rwMatrix`, and off-diagonal irreducibility
   `Papers.arxiv_2211_02844.isIrreducible_offDiagPart_rwMatrix`.
2. **Asymmetry, reversibility, and stationary law**: `Papers.arxiv_2211_02844.rwAsym`
   (`d_1 = √(d^r / d^ℓ)`), `Papers.arxiv_2211_02844.rwTimeScale` (`w = √(d^r d^ℓ)`), detailed
   balance `Papers.arxiv_2211_02844.isReversibleMeasure_rwMatrix` for `x ↦ d_1 ^ (2 * x)`, and
   normalized reversible probability distribution `Papers.arxiv_2211_02844.rwRevDist`.
3. **Symmetrization, eigenmodes, and exact semigroup kernel**: ground-state similarity transform
   `Papers.arxiv_2211_02844.symmRwMatrix`, Dirichlet-type modes
   `Papers.arxiv_2211_02844.rwModePsi`, positive eigenvalues
   `Papers.arxiv_2211_02844.rwEigenval`, orthogonality and exact $L^2$-norm formula
   `Papers.arxiv_2211_02844.sum_rwModePsi_sq`, exact spectral transition probability
   `Papers.arxiv_2211_02844.rwTransitionProb` matching
   `NormedSpace.exp (t • rwMatrix dL dR L) x y`, and long-time convergence
   `Papers.arxiv_2211_02844.tendsto_rwTransitionProb_atTop`.
4. **Joint non-vacuity and `\label{condprobrw}` counterexamples**:
   `Papers.arxiv_2211_02844.rw_nonvacuity_witness`,
   `Papers.arxiv_2211_02844.erratum_condprobrw_missing_inv_counterexample`, and
   `Papers.arxiv_2211_02844.erratum_condprobrw_d1_one_counterexample`.

## Main declarations

- `Papers.arxiv_2211_02844.rwLeftRate`, `Papers.arxiv_2211_02844.rwRightRate`,
  `Papers.arxiv_2211_02844.rwJumpRate`, `Papers.arxiv_2211_02844.hasNonnegOffDiag_rwJumpRate`,
  `Papers.arxiv_2211_02844.rwGen`, `Papers.arxiv_2211_02844.rwGen_apply`,
  `Papers.arxiv_2211_02844.rwMatrix`, `Papers.arxiv_2211_02844.rwMatrix_apply`,
  `Papers.arxiv_2211_02844.isMarkovGenerator_rwMatrix`,
  `Papers.arxiv_2211_02844.isIrreducible_offDiagPart_rwMatrix`.
- `Papers.arxiv_2211_02844.rwAsym`, `Papers.arxiv_2211_02844.rwTimeScale`,
  `Papers.arxiv_2211_02844.isReversibleMeasure_rwMatrix`, `Papers.arxiv_2211_02844.rwRevDist`,
  `Papers.arxiv_2211_02844.isProbDist_rwRevDist`,
  `Papers.arxiv_2211_02844.isReversibleMeasure_rwMatrix_rwRevDist`,
  `Papers.arxiv_2211_02844.vecMul_rwMatrix_rwRevDist`,
  `Papers.arxiv_2211_02844.rwRevDist_eq_of_ne_one`, `Papers.arxiv_2211_02844.rwRevDist_one`.
- `Papers.arxiv_2211_02844.rwModePsi`, `Papers.arxiv_2211_02844.rwEigenval`,
  `Papers.arxiv_2211_02844.rwEigenval_pos`, `Papers.arxiv_2211_02844.symmRwMatrix`,
  `Papers.arxiv_2211_02844.isSymm_symmRwMatrix`, `Papers.arxiv_2211_02844.sum_rwModePsi_sq`,
  `Papers.arxiv_2211_02844.rwTransitionProb`,
  `Papers.arxiv_2211_02844.exp_smul_rwMatrix_apply`,
  `Papers.arxiv_2211_02844.tendsto_rwTransitionProb_atTop`.
- `Papers.arxiv_2211_02844.rw_nonvacuity_witness`,
  `Papers.arxiv_2211_02844.erratum_condprobrw_missing_inv_counterexample`,
  `Papers.arxiv_2211_02844.erratum_condprobrw_d1_one_counterexample`.

## Source correspondence

`main.tex`:
- `\label{Rem:RW}`, `\label{RWgen}`–`\label{intrw}` (ll. 1220–1247):
  `Papers.arxiv_2211_02844.rwLeftRate`, `Papers.arxiv_2211_02844.rwRightRate`,
  `Papers.arxiv_2211_02844.rwJumpRate`, `Papers.arxiv_2211_02844.rwGen`,
  `Papers.arxiv_2211_02844.rwGen_apply`, `Papers.arxiv_2211_02844.rwMatrix`,
  `Papers.arxiv_2211_02844.rwMatrix_apply`.
- `\label{Theo:Evolution1shock}`, `\label{condprobrw}`–`\label{invmeas1}` (ll. 1328–1362,
  2177–2231): `Papers.arxiv_2211_02844.rwAsym`, `Papers.arxiv_2211_02844.rwTimeScale`,
  `Papers.arxiv_2211_02844.rwRevDist`, `Papers.arxiv_2211_02844.rwModePsi`,
  `Papers.arxiv_2211_02844.rwEigenval`, `Papers.arxiv_2211_02844.symmRwMatrix`,
  `Papers.arxiv_2211_02844.rwTransitionProb`,
  `Papers.arxiv_2211_02844.exp_smul_rwMatrix_apply`,
  `Papers.arxiv_2211_02844.tendsto_rwTransitionProb_atTop`.

## Formalization notes

See `Papers/arxiv_2211_02844/README.md` (`## Formalization Notes`):
1. **Normalization factor `d_1⁻¹` in `\label{condprobrw}` (ll. 1340–1341)**: the mode sum
   for `P(y, t | x, 0)` uses `w / (d_1 * ε_p)` rather than `w / ε_p`; at `L = 2, d_1 = 2, w = 1,
   x = 0, y = 0, t = 0`, the unscaled expression evaluates to `9 / 5 ≠ 1`
   (`Papers.arxiv_2211_02844.erratum_condprobrw_missing_inv_counterexample`), whereas the
   normalized formula equals `NormedSpace.exp (t • rwMatrix dL dR L) x y` identically
   (`Papers.arxiv_2211_02844.exp_smul_rwMatrix_apply`).
2. **Case `d_1 = 1` in `\label{condprobrw}` and `\label{invmeas1}` (ll. 1339, 1359)**: the
   stationary prefactor `(d_1^2 - 1)/(d_1^(2L) - 1)` requires `d_1 ≠ 1`; when `d_1 = 1`
   (`dL = dR > 0`), it evaluates to `0` rather than the uniform weight `1 / L`
   (`Papers.arxiv_2211_02844.erratum_condprobrw_d1_one_counterexample`,
   `Papers.arxiv_2211_02844.rwRevDist_one`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Finset Matrix Filter ProbabilityTheory
open scoped Topology

/-! ### 1. Biased random walk on `Fin L` with reflecting boundaries -/

section RandomWalkGenerator
/-- Left jump rate `w^ℓ(x) = d^ℓ * (1 - δ_{x, 0})` on `Fin L` (`\eref{wil1}`). -/
def rwLeftRate (dL : ℝ) {L : ℕ} (x : Fin L) : ℝ :=
  if x.val = 0 then 0 else dL

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwLeftRate`. -/
lemma rwLeftRate_def (dL : ℝ) {L : ℕ} :
    rwLeftRate dL (L := L) = fun x ↦ if x.val = 0 then 0 else dL := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.rwLeftRate`. -/
@[simp, grind =]
lemma rwLeftRate_apply (dL : ℝ) {L : ℕ} (x : Fin L) :
    rwLeftRate dL x = if x.val = 0 then 0 else dL := rfl

/-- Nonnegativity of `Papers.arxiv_2211_02844.rwLeftRate` when `0 ≤ dL`. -/
lemma rwLeftRate_nonneg {dL : ℝ} (hdL : 0 ≤ dL) {L : ℕ} (x : Fin L) :
    0 ≤ rwLeftRate dL x := by
  rw [rwLeftRate_apply]; split_ifs <;> [exact le_rfl; exact hdL]

/-- Right jump rate `w^r(x) = d^r * (1 - δ_{x, L-1})` on `Fin L` (`\eref{wir1}`). -/
def rwRightRate (dR : ℝ) {L : ℕ} (x : Fin L) : ℝ :=
  if x.val + 1 = L then 0 else dR

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwRightRate`. -/
lemma rwRightRate_def (dR : ℝ) {L : ℕ} :
    rwRightRate dR (L := L) = fun x ↦ if x.val + 1 = L then 0 else dR := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.rwRightRate`. -/
@[simp, grind =]
lemma rwRightRate_apply (dR : ℝ) {L : ℕ} (x : Fin L) :
    rwRightRate dR x = if x.val + 1 = L then 0 else dR := rfl

/-- Nonnegativity of `Papers.arxiv_2211_02844.rwRightRate` when `0 ≤ dR`. -/
lemma rwRightRate_nonneg {dR : ℝ} (hdR : 0 ≤ dR) {L : ℕ} (x : Fin L) :
    0 ≤ rwRightRate dR x := by
  rw [rwRightRate_apply]; split_ifs <;> [exact le_rfl; exact hdR]

/-- Nearest-neighbor jump rate kernel on `Fin L` with reflecting boundaries. -/
def rwJumpRate (dL dR : ℝ) {L : ℕ} (x y : Fin L) : ℝ :=
  if y.val + 1 = x.val then rwLeftRate dL x
  else if y.val = x.val + 1 then rwRightRate dR x
  else 0

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwJumpRate`. -/
lemma rwJumpRate_def (dL dR : ℝ) {L : ℕ} (x y : Fin L) :
    rwJumpRate dL dR x y =
      if y.val + 1 = x.val then rwLeftRate dL x
      else if y.val = x.val + 1 then rwRightRate dR x
      else 0 := rfl

/-- Diagonal entries of `Papers.arxiv_2211_02844.rwJumpRate` vanish. -/
@[simp, grind =]
lemma rwJumpRate_self (dL dR : ℝ) {L : ℕ} (x : Fin L) : rwJumpRate dL dR x x = 0 := by
  rw [rwJumpRate_def]
  simp

/-- Off-diagonal nonnegativity of `Papers.arxiv_2211_02844.rwJumpRate` for `0 ≤ dL, 0 ≤ dR`. -/
theorem hasNonnegOffDiag_rwJumpRate {dL dR : ℝ} {L : ℕ} (hdL : 0 ≤ dL) (hdR : 0 ≤ dR) :
    HasNonnegOffDiag (rwJumpRate dL dR (L := L)) := by
  intro x y _
  rw [rwJumpRate_def]
  split_ifs
  · exact rwLeftRate_nonneg hdL x
  · exact rwRightRate_nonneg hdR x
  · exact le_rfl

/-- Markov generator `ℳ` of the reflecting biased random walk on `Fin L` (`\eref{RWgen}`). -/
def rwGen (dL dR : ℝ) {L : ℕ} (f : Fin L → ℝ) (x : Fin L) : ℝ :=
  jumpGenerator (rwJumpRate dL dR) f x

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwGen`. -/
lemma rwGen_def (dL dR : ℝ) {L : ℕ} (f : Fin L → ℝ) :
    rwGen dL dR f = jumpGenerator (rwJumpRate dL dR) f := rfl

private lemma sum_tridiag_erase {L : ℕ} (y : Fin L) (a : Fin L → ℝ)
    (h0 : ∀ z : Fin L, z ≠ y → z.val + 1 ≠ y.val → z.val ≠ y.val + 1 → a z = 0) :
    ∑ z ∈ Finset.univ.erase y, a z =
      (if 0 < y.val then a ⟨y.val - 1, by omega⟩ else 0) +
        if hy1 : y.val + 1 < L then a ⟨y.val + 1, hy1⟩ else 0 := by
  have hy_lt : y.val < L := y.isLt
  have hterm : ∀ z ∈ Finset.univ.erase y, a z =
      (if hy0 : 0 < y.val then if z = ⟨y.val - 1, by omega⟩ then a z else 0 else 0) +
        (if hy1 : y.val + 1 < L then if z = ⟨y.val + 1, hy1⟩ then a z else 0 else 0) := by
    intro z hz
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    by_cases h1 : z.val + 1 = y.val
    · have hy0 : 0 < y.val := by omega
      have hzL : z = ⟨y.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      by_cases hy1 : y.val + 1 < L
      · have hzR : z ≠ ⟨y.val + 1, hy1⟩ := Fin.ext_iff.ne.mpr (by dsimp; omega)
        rw [dite_eq_left hy0, ite_eq_left hzL, dite_eq_left hy1, ite_eq_right hzR, add_zero]
      · rw [dite_eq_left hy0, ite_eq_left hzL, dite_eq_right hy1, add_zero]
    · by_cases h2 : z.val = y.val + 1
      · have hy1 : y.val + 1 < L := by have := z.isLt; omega
        have hzR : z = ⟨y.val + 1, hy1⟩ := Fin.ext h2
        by_cases hy0 : 0 < y.val
        · have hzL : z ≠ ⟨y.val - 1, by omega⟩ := Fin.ext_iff.ne.mpr (by dsimp; omega)
          rw [dite_eq_left hy0, ite_eq_right hzL, dite_eq_left hy1, ite_eq_left hzR, zero_add]
        · rw [dite_eq_right hy0, dite_eq_left hy1, ite_eq_left hzR, zero_add]
      · rw [h0 z hzy h1 h2]
        by_cases hy0 : 0 < y.val <;> by_cases hy1 : y.val + 1 < L
        · have hzL : z ≠ ⟨y.val - 1, by omega⟩ := fun h ↦ h1 (by
            have := congrArg Fin.val h; dsimp at this; omega)
          have hzR : z ≠ ⟨y.val + 1, hy1⟩ := fun h ↦ h2 (by
            have := congrArg Fin.val h; dsimp at this; omega)
          rw [dite_eq_left hy0, ite_eq_right hzL, dite_eq_left hy1, ite_eq_right hzR, add_zero]
        · have hzL : z ≠ ⟨y.val - 1, by omega⟩ := fun h ↦ h1 (by
            have := congrArg Fin.val h; dsimp at this; omega)
          rw [dite_eq_left hy0, ite_eq_right hzL, dite_eq_right hy1, add_zero]
        · have hzR : z ≠ ⟨y.val + 1, hy1⟩ := fun h ↦ h2 (by
            have := congrArg Fin.val h; dsimp at this; omega)
          rw [dite_eq_right hy0, dite_eq_left hy1, ite_eq_right hzR, add_zero]
        · rw [dite_eq_right hy0, dite_eq_right hy1, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases hy0 : 0 < y.val
    · have hmem : (⟨y.val - 1, by omega⟩ : Fin L) ∈ Finset.univ.erase y :=
        Finset.mem_erase.mpr ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), Finset.mem_univ _⟩
      simp only [dite_eq_left hy0, ite_eq_left hy0, Finset.sum_ite_eq', hmem, ↓reduceIte]
    · simp only [dite_eq_right hy0, ite_eq_right hy0, Finset.sum_const_zero]
  · by_cases hy1 : y.val + 1 < L
    · have hmem : (⟨y.val + 1, hy1⟩ : Fin L) ∈ Finset.univ.erase y :=
        Finset.mem_erase.mpr ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), Finset.mem_univ _⟩
      simp only [dite_eq_left hy1, Finset.sum_ite_eq', hmem, ↓reduceIte]
    · simp only [dite_eq_right hy1, Finset.sum_const_zero]

private lemma rwJumpRate_mul_sum {L : ℕ} (dL dR : ℝ) (x : Fin L) (g : Fin L → ℝ) :
    ∑ y ∈ Finset.univ.erase x, rwJumpRate dL dR x y * g y =
      (if 0 < x.val then rwLeftRate dL x * g ⟨x.val - 1, by omega⟩ else 0) +
        if hx1 : x.val + 1 < L then rwRightRate dR x * g ⟨x.val + 1, hx1⟩ else 0 := by
  rw [sum_tridiag_erase x]
  · congr 1
    · by_cases hx0 : 0 < x.val
      · have hxL : (⟨x.val - 1, by omega⟩ : Fin L).val + 1 = x.val := by dsimp; omega
        rw [ite_eq_left hx0, ite_eq_left hx0, rwJumpRate_def, ite_eq_left hxL]
      · rw [ite_eq_right hx0, ite_eq_right hx0]
    · by_cases hx1 : x.val + 1 < L
      · have h1 : (⟨x.val + 1, hx1⟩ : Fin L).val + 1 ≠ x.val := by dsimp; omega
        have h2 : (⟨x.val + 1, hx1⟩ : Fin L).val = x.val + 1 := rfl
        rw [dite_eq_left hx1, dite_eq_left hx1, rwJumpRate_def, ite_eq_right h1, ite_eq_left h2]
      · rw [dite_eq_right hx1, dite_eq_right hx1]
  · intro y _ h1 h2
    rw [rwJumpRate_def, ite_eq_right h1, ite_eq_right h2, zero_mul]

/-- Exact expansion of `Papers.arxiv_2211_02844.rwGen` matching `\eref{RWgen}`. -/
theorem rwGen_apply (dL dR : ℝ) {L : ℕ} (f : Fin L → ℝ) (x : Fin L) :
    rwGen dL dR f x =
      rwLeftRate dL x * (f ⟨x.val - 1, by omega⟩ - f x) +
        if hx : x.val + 1 < L then rwRightRate dR x * (f ⟨x.val + 1, hx⟩ - f x) else 0 := by
  rw [rwGen_def, jumpGenerator_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
    sub_self, mul_zero, zero_add, rwJumpRate_mul_sum]
  congr 1
  by_cases hx0 : 0 < x.val
  · simp [hx0]
  · have hxzero : x.val = 0 := by omega
    rw [ite_eq_right hx0, rwLeftRate_apply, ite_eq_left hxzero, zero_mul]

/-- Intensity matrix `Q` of the reflecting biased random walk on `Fin L` (`\eref{intrw}`). -/
noncomputable def rwMatrix (dL dR : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  jumpRateMatrix (rwJumpRate dL dR)

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwMatrix`. -/
lemma rwMatrix_def (dL dR : ℝ) (L : ℕ) :
    rwMatrix dL dR L = jumpRateMatrix (rwJumpRate dL dR) := rfl

/-- Column action of `Papers.arxiv_2211_02844.rwMatrix` matches
`Papers.arxiv_2211_02844.rwGen`. -/
theorem rwMatrix_mulVec (dL dR : ℝ) {L : ℕ} (f : Fin L → ℝ) :
    rwMatrix dL dR L *ᵥ f = rwGen dL dR f := by
  rw [rwMatrix_def, rwGen_def, jumpRateMatrix_mulVec]

/-- Tridiagonal Toeplitz formula `\eref{intrw}` for `Papers.arxiv_2211_02844.rwMatrix`. -/
theorem rwMatrix_apply (dL dR : ℝ) (L : ℕ) (x y : Fin L) :
    rwMatrix dL dR L x y =
      dL * (if x.val = 0 then 0 else 1) *
          ((if y.val + 1 = x.val then (1 : ℝ) else 0) - if y = x then 1 else 0) +
        dR * (if x.val + 1 = L then 0 else 1) *
          ((if y.val = x.val + 1 then (1 : ℝ) else 0) - if y = x then 1 else 0) := by
  have hx_lt : x.val < L := x.isLt
  have hLrate : dL * (if x.val = 0 then 0 else 1) = rwLeftRate dL x := by
    rw [rwLeftRate_apply]; split_ifs <;> ring
  have hRrate : dR * (if x.val + 1 = L then 0 else 1) = rwRightRate dR x := by
    rw [rwRightRate_apply]; split_ifs <;> ring
  rw [hLrate, hRrate]
  by_cases hxy : x = y
  · subst hxy
    rw [rwMatrix_def, jumpRateMatrix_diag]
    have hsum := rwJumpRate_mul_sum dL dR x (fun _ ↦ 1)
    simp only [mul_one] at hsum
    rw [hsum]
    have h1 : x.val + 1 ≠ x.val := by omega
    have h2 : x.val ≠ x.val + 1 := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
    by_cases hx0 : 0 < x.val <;> by_cases hx1 : x.val + 1 < L
    · rw [ite_eq_left hx0, dite_eq_left hx1]; ring
    · have hxL : x.val + 1 = L := by omega
      rw [ite_eq_left hx0, dite_eq_right hx1, rwRightRate_apply, ite_eq_left hxL]
      ring
    · have hxzero : x.val = 0 := by omega
      rw [ite_eq_right hx0, dite_eq_left hx1, rwLeftRate_apply, ite_eq_left hxzero]
      ring
    · have hxzero : x.val = 0 := by omega
      have hxL : x.val + 1 = L := by omega
      rw [ite_eq_right hx0, dite_eq_right hx1, rwLeftRate_apply, rwRightRate_apply,
        ite_eq_left hxzero, ite_eq_left hxL]
      ring
  · rw [rwMatrix_def, jumpRateMatrix_of_ne _ hxy, rwJumpRate_def]
    have hyx : y ≠ x := Ne.symm hxy
    rw [ite_eq_right hyx]
    by_cases h1 : y.val + 1 = x.val
    · have h2 : y.val ≠ x.val + 1 := by omega
      simp_rw [ite_eq_left h1, ite_eq_right h2]
      ring
    · by_cases h2 : y.val = x.val + 1
      · simp_rw [ite_eq_right h1, ite_eq_left h2]
        ring
      · simp_rw [ite_eq_right h1, ite_eq_right h2]
        ring

private lemma rwMatrix_subdiag {dL dR : ℝ} {L : ℕ} {x y : Fin L} (h : y.val + 1 = x.val) :
    rwMatrix dL dR L x y = dL := by
  have hx0 : x.val ≠ 0 := by omega
  have hyx : y ≠ x := Fin.ext_iff.ne.mpr (by omega)
  have h2 : y.val ≠ x.val + 1 := by omega
  rw [rwMatrix_apply, ite_eq_right hx0, ite_eq_left h, ite_eq_right hyx, ite_eq_right h2]
  ring

private lemma rwMatrix_superdiag {dL dR : ℝ} {L : ℕ} {x y : Fin L} (h : y.val = x.val + 1) :
    rwMatrix dL dR L x y = dR := by
  have hy_lt : y.val < L := y.isLt
  have hxL : x.val + 1 ≠ L := by omega
  have hyx : y ≠ x := Fin.ext_iff.ne.mpr (by omega)
  have h1 : y.val + 1 ≠ x.val := by omega
  rw [rwMatrix_apply, ite_eq_right h1, ite_eq_right hyx, ite_eq_right hxL, ite_eq_left h]
  ring

private lemma rwMatrix_of_ne_adj {dL dR : ℝ} {L : ℕ} {x y : Fin L} (hxy : x ≠ y)
    (h1 : y.val + 1 ≠ x.val) (h2 : y.val ≠ x.val + 1) :
    rwMatrix dL dR L x y = 0 := by
  have hyx : y ≠ x := Ne.symm hxy
  rw [rwMatrix_apply, ite_eq_right h1, ite_eq_right hyx, ite_eq_right h2]
  ring

/-- `Papers.arxiv_2211_02844.rwMatrix dL dR L` is a Markov generator for `0 ≤ dL, 0 ≤ dR`. -/
theorem isMarkovGenerator_rwMatrix {dL dR : ℝ} {L : ℕ} (hdL : 0 ≤ dL) (hdR : 0 ≤ dR) :
    (rwMatrix dL dR L).IsMarkovGenerator :=
  (isMarkovGenerator_jumpRateMatrix_iff _).mpr (hasNonnegOffDiag_rwJumpRate hdL hdR)

private lemma pow_add_pos_rw {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hnn : ∀ i j, 0 ≤ A i j) {m n : ℕ} {i k j : S}
    (hm : 0 < (A ^ m) i k) (hn : 0 < (A ^ n) k j) : 0 < (A ^ (m + n)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun l _ ↦ mul_nonneg (pow_apply_nonneg hnn m i l) (pow_apply_nonneg hnn n l j))
    ⟨k, Finset.mem_univ k, mul_pos hm hn⟩

/-- Off-diagonal irreducibility of `Papers.arxiv_2211_02844.rwMatrix` for
`2 ≤ L` and `0 < dL, dR`. -/
theorem isIrreducible_offDiagPart_rwMatrix {dL dR : ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hdL : 0 < dL) (hdR : 0 < dR) :
    (rwMatrix dL dR L).offDiagPart.IsIrreducible := by
  let A := (rwMatrix dL dR L).offDiagPart
  have hW := isMarkovGenerator_rwMatrix (L := L) hdL.le hdR.le
  have hnn : ∀ i j : Fin L, 0 ≤ A i j := fun i j ↦ by
    dsimp only [A]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.offDiagPart_apply_of_ne _ hij]; exact hW.offDiag hij
  have hstepR : ∀ x : Fin L, ∀ hx : x.val + 1 < L, 0 < A x ⟨x.val + 1, hx⟩ := by
    intro x hx
    have hne : x ≠ ⟨x.val + 1, hx⟩ := Fin.ext_iff.ne.mpr (by dsimp; omega)
    dsimp only [A]
    rw [Matrix.offDiagPart_apply_of_ne _ hne, rwMatrix_superdiag rfl]
    exact hdR
  have hstepL : ∀ x : Fin L, 0 < x.val → 0 < A x ⟨x.val - 1, by omega⟩ := by
    intro x hx
    have hne : x ≠ ⟨x.val - 1, by omega⟩ := Fin.ext_iff.ne.mpr (by dsimp; omega)
    dsimp only [A]
    rw [Matrix.offDiagPart_apply_of_ne _ hne, rwMatrix_subdiag (by dsimp; omega)]
    exact hdL
  have hup : ∀ k : ℕ, ∀ i j : Fin L, i.val + (k + 1) = j.val →
      0 < (A ^ (k + 1)) i j := by
    intro k
    induction k with
    | zero =>
        intro i j hij
        have hj_lt : j.val < L := j.isLt
        have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij.symm
        simpa [hj, pow_one] using hstepR i (by omega)
    | succ m ih =>
        intro i j hij
        have hj_lt : j.val < L := j.isLt
        let mid : Fin L := ⟨i.val + (m + 1), by omega⟩
        have h1 : 0 < (A ^ (m + 1)) i mid := ih i mid rfl
        have hmid_lt : mid.val + 1 < L := by dsimp [mid]; omega
        have hj : j = ⟨mid.val + 1, hmid_lt⟩ := Fin.ext (by dsimp [mid]; omega)
        have h2 : 0 < (A ^ 1) mid j := by simpa [hj, pow_one] using hstepR mid hmid_lt
        exact pow_add_pos_rw hnn h1 h2
  have hdown : ∀ k : ℕ, ∀ i j : Fin L, j.val + (k + 1) = i.val →
      0 < (A ^ (k + 1)) i j := by
    intro k
    induction k with
    | zero =>
        intro i j hij
        have hi_lt : i.val < L := i.isLt
        have hj : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa [hj, pow_one] using hstepL i (by omega)
    | succ m ih =>
        intro i j hij
        have hi_lt : i.val < L := i.isLt
        let mid : Fin L := ⟨j.val + 1, by omega⟩
        have h1 : 0 < (A ^ (m + 1)) i mid := ih i mid (by dsimp [mid]; omega)
        have hmid_pos : 0 < mid.val := by dsimp [mid]; omega
        have hmid_lt : mid.val < L := mid.isLt
        have hj : j = ⟨mid.val - 1, by omega⟩ := Fin.ext (by dsimp [mid])
        have h2 : 0 < (A ^ 1) mid j := by simpa [hj, pow_one] using hstepL mid hmid_pos
        exact pow_add_pos_rw hnn h1 h2
  refine (isIrreducible_iff_exists_pow_pos hnn).mpr fun i j ↦ ?_
  have hi_lt : i.val < L := i.isLt
  have hj_lt : j.val < L := j.isLt
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · refine ⟨j.val - i.val, by omega, ?_⟩
    have hidx : (j.val - i.val - 1) + 1 = j.val - i.val := by omega
    rw [← hidx]
    exact hup _ i j (by omega)
  · have heq : i = j := Fin.ext hij
    subst heq
    refine ⟨2, by omega, ?_⟩
    by_cases hup1 : i.val + 1 < L
    · let mid : Fin L := ⟨i.val + 1, hup1⟩
      have h1 : 0 < (A ^ 1) i mid := by simpa [pow_one] using hstepR i hup1
      have hmid_pos : 0 < mid.val := by dsimp [mid]; omega
      have hmid_lt : mid.val < L := mid.isLt
      have hid : i = ⟨mid.val - 1, by omega⟩ := Fin.ext (by dsimp [mid])
      have h2 : 0 < (A ^ 1) mid i := by simpa [hid, pow_one] using hstepL mid hmid_pos
      exact pow_add_pos_rw hnn h1 h2
    · have hdn1 : 0 < i.val := by omega
      let mid : Fin L := ⟨i.val - 1, by omega⟩
      have h1 : 0 < (A ^ 1) i mid := by simpa [pow_one] using hstepL i hdn1
      have hmid_lt : mid.val + 1 < L := by dsimp [mid]; omega
      have hid : i = ⟨mid.val + 1, hmid_lt⟩ := Fin.ext (by dsimp [mid]; omega)
      have h2 : 0 < (A ^ 1) mid i := by simpa [hid, pow_one] using hstepR mid hmid_lt
      exact pow_add_pos_rw hnn h1 h2
  · refine ⟨i.val - j.val, by omega, ?_⟩
    have hidx : (i.val - j.val - 1) + 1 = i.val - j.val := by omega
    rw [← hidx]
    exact hdown _ i j (by omega)
end RandomWalkGenerator

/-! ### 2. Asymmetry, timescale, reversibility, and stationary distribution -/

section ReversibilityAndStationarity
/-- Random-walk asymmetry parameter `d_1 = √(d^r / d^ℓ)`. -/
noncomputable def rwAsym (dL dR : ℝ) : ℝ := Real.sqrt (dR / dL)

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwAsym`. -/
lemma rwAsym_def (dL dR : ℝ) : rwAsym dL dR = Real.sqrt (dR / dL) := rfl

/-- Identification `rwAsym dL dR = asepQ dR dL`. -/
lemma rwAsym_eq_asepQ (dL dR : ℝ) : rwAsym dL dR = asepQ dR dL := by
  rw [rwAsym_def, asepQ_def]

/-- Random-walk time-scale parameter `w = √(d^r * d^ℓ)`. -/
noncomputable def rwTimeScale (dL dR : ℝ) : ℝ := Real.sqrt (dR * dL)

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwTimeScale`. -/
lemma rwTimeScale_def (dL dR : ℝ) : rwTimeScale dL dR = Real.sqrt (dR * dL) := rfl

/-- Identification `rwTimeScale dL dR = asepW dR dL`. -/
lemma rwTimeScale_eq_asepW (dL dR : ℝ) : rwTimeScale dL dR = asepW dR dL := by
  rw [rwTimeScale_def, asepW_def]

/-- Positivity of `Papers.arxiv_2211_02844.rwAsym` when `0 < dL, 0 < dR`. -/
lemma rwAsym_pos {dL dR : ℝ} (hdL : 0 < dL) (hdR : 0 < dR) : 0 < rwAsym dL dR := by
  rw [rwAsym_eq_asepQ]; exact asepQ_pos hdR hdL

/-- Nonzeroness of `Papers.arxiv_2211_02844.rwAsym` when `0 < dL, 0 < dR`. -/
lemma rwAsym_ne_zero {dL dR : ℝ} (hdL : 0 < dL) (hdR : 0 < dR) : rwAsym dL dR ≠ 0 :=
  (rwAsym_pos hdL hdR).ne'

/-- Positivity of `Papers.arxiv_2211_02844.rwTimeScale` when `0 < dL, 0 < dR`. -/
lemma rwTimeScale_pos {dL dR : ℝ} (hdL : 0 < dL) (hdR : 0 < dR) : 0 < rwTimeScale dL dR := by
  rw [rwTimeScale_eq_asepW]; exact asepW_pos hdR hdL

/-- Nonzeroness of `Papers.arxiv_2211_02844.rwTimeScale` when `0 < dL, 0 < dR`. -/
lemma rwTimeScale_ne_zero {dL dR : ℝ} (hdL : 0 < dL) (hdR : 0 < dR) : rwTimeScale dL dR ≠ 0 :=
  (rwTimeScale_pos hdL hdR).ne'

/-- Square identity `(rwAsym dL dR) ^ 2 = dR / dL` for `0 ≤ dL, 0 ≤ dR`. -/
lemma rwAsym_sq {dL dR : ℝ} (hdL : 0 ≤ dL) (hdR : 0 ≤ dR) : rwAsym dL dR ^ 2 = dR / dL := by
  rw [rwAsym_eq_asepQ]; exact asepQ_sq hdR hdL

/-- Product identity `rwAsym dL dR * rwTimeScale dL dR = dR` for `0 < dL, 0 ≤ dR`. -/
lemma rwAsym_mul_rwTimeScale {dL dR : ℝ} (hdL : 0 < dL) (hdR : 0 ≤ dR) :
    rwAsym dL dR * rwTimeScale dL dR = dR := by
  rw [rwAsym_eq_asepQ, rwTimeScale_eq_asepW]; exact asepQ_mul_asepW hdR hdL

/-- Quotient identity `rwTimeScale dL dR / rwAsym dL dR = dL` for `0 ≤ dL, 0 < dR`. -/
lemma rwTimeScale_div_rwAsym {dL dR : ℝ} (hdL : 0 ≤ dL) (hdR : 0 < dR) :
    rwTimeScale dL dR / rwAsym dL dR = dL := by
  rw [rwAsym_eq_asepQ, rwTimeScale_eq_asepW]; exact asepW_div_asepQ hdR hdL

/-- Detailed balance for `Papers.arxiv_2211_02844.rwMatrix dL dR L` with respect to
`x ↦ (rwAsym dL dR) ^ (2*x)`. -/
theorem isReversibleMeasure_rwMatrix {dL dR : ℝ} {L : ℕ} (hdL : 0 < dL) (hdR : 0 < dR) :
    IsReversibleMeasure (rwMatrix dL dR L) (fun x : Fin L ↦ rwAsym dL dR ^ (2 * x.val)) := by
  rw [isReversibleMeasure_iff]
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases h1 : y.val + 1 = x.val
    · rw [rwMatrix_subdiag h1, rwMatrix_superdiag h1.symm]
      have hexp : 2 * x.val = 2 * y.val + 2 := by omega
      rw [hexp, pow_add, mul_assoc, rwAsym_sq hdL.le hdR.le, div_mul_cancel₀ _ hdL.ne']
    · by_cases h2 : y.val = x.val + 1
      · rw [rwMatrix_superdiag h2, rwMatrix_subdiag h2.symm]
        have hexp : 2 * y.val = 2 * x.val + 2 := by omega
        rw [hexp, pow_add, mul_assoc, rwAsym_sq hdL.le hdR.le, div_mul_cancel₀ _ hdL.ne']
      · have h1' : x.val + 1 ≠ y.val := by omega
        have h2' : x.val ≠ y.val + 1 := by omega
        rw [rwMatrix_of_ne_adj hxy h1 h2, rwMatrix_of_ne_adj (Ne.symm hxy) h1' h2', mul_zero,
          mul_zero]

/-- Normalized reversible stationary distribution `π^*(y) = (∑ z, d_1^{2z})⁻¹ d_1^{2y}` on `Fin L`.
-/
noncomputable def rwRevDist (d1 : ℝ) (L : ℕ) (y : Fin L) : ℝ :=
  (∑ z : Fin L, d1 ^ (2 * z.val))⁻¹ * d1 ^ (2 * y.val)

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwRevDist`. -/
lemma rwRevDist_def (d1 : ℝ) (L : ℕ) :
    rwRevDist d1 L = fun y : Fin L ↦ (∑ z : Fin L, d1 ^ (2 * z.val))⁻¹ * d1 ^ (2 * y.val) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.rwRevDist`. -/
@[simp, grind =]
lemma rwRevDist_apply (d1 : ℝ) (L : ℕ) (y : Fin L) :
    rwRevDist d1 L y = (∑ z : Fin L, d1 ^ (2 * z.val))⁻¹ * d1 ^ (2 * y.val) := rfl

private lemma sum_pow_two_mul_pos {L : ℕ} (hL : 0 < L) (d1 : ℝ) :
    0 < ∑ z : Fin L, d1 ^ (2 * z.val) := by
  refine Finset.sum_pos' (fun z _ ↦ ?_) ⟨⟨0, hL⟩, Finset.mem_univ _, by simp⟩
  rw [mul_comm 2 z.val, pow_mul]
  exact sq_nonneg (d1 ^ z.val)

/-- `Papers.arxiv_2211_02844.rwRevDist d1 L` is a probability distribution when `0 < L`. -/
theorem isProbDist_rwRevDist {L : ℕ} (hL : 0 < L) (d1 : ℝ) : IsProbDist (rwRevDist d1 L) := by
  rw [isProbDist_iff]
  have hsum_pos : 0 < ∑ z : Fin L, d1 ^ (2 * z.val) := sum_pow_two_mul_pos hL d1
  refine ⟨fun y ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) ?_, ?_⟩
  · rw [mul_comm 2 y.val, pow_mul]; exact sq_nonneg (d1 ^ y.val)
  · simp only [rwRevDist_apply, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum_pos.ne'

/-- Strict positivity of `Papers.arxiv_2211_02844.rwRevDist d1 L y` when `0 < d1`. -/
theorem rwRevDist_pos {d1 : ℝ} {L : ℕ} (hd1 : 0 < d1) (y : Fin L) : 0 < rwRevDist d1 L y := by
  rw [rwRevDist_apply]
  exact mul_pos (inv_pos.mpr (sum_pow_two_mul_pos y.pos d1)) (pow_pos hd1 _)

/-- `Papers.arxiv_2211_02844.rwRevDist (rwAsym dL dR) L` is reversible for
`Papers.arxiv_2211_02844.rwMatrix dL dR L`. -/
theorem isReversibleMeasure_rwMatrix_rwRevDist {dL dR : ℝ} {L : ℕ}
    (hdL : 0 < dL) (hdR : 0 < dR) :
    IsReversibleMeasure (rwMatrix dL dR L) (rwRevDist (rwAsym dL dR) L) := by
  rw [isReversibleMeasure_iff]
  intro x y
  simp only [rwRevDist_apply, mul_assoc]
  congr 1
  exact (isReversibleMeasure_iff _ _).mp (isReversibleMeasure_rwMatrix (L := L) hdL hdR) x y

/-- Stationarity of `Papers.arxiv_2211_02844.rwRevDist (rwAsym dL dR) L` for
`Papers.arxiv_2211_02844.rwMatrix dL dR L`. -/
theorem vecMul_rwMatrix_rwRevDist {dL dR : ℝ} {L : ℕ} (hdL : 0 < dL) (hdR : 0 < dR) :
    rwRevDist (rwAsym dL dR) L ᵥ* rwMatrix dL dR L = 0 :=
  (isReversibleMeasure_rwMatrix_rwRevDist hdL hdR).vecMul_eq_zero
    (isMarkovGenerator_rwMatrix hdL.le hdR.le)

/-- Semigroup stationarity `IsStationaryMeasure (exp (t • rwMatrix)) (rwRevDist ...)`. -/
theorem isStationaryMeasure_exp_smul_rwMatrix_rwRevDist {dL dR : ℝ} {L : ℕ}
    (hdL : 0 < dL) (hdR : 0 < dR) (t : ℝ) :
    IsStationaryMeasure (NormedSpace.exp (t • rwMatrix dL dR L))
      (rwRevDist (rwAsym dL dR) L) := by
  rw [isStationaryMeasure_iff]
  exact Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero
    (vecMul_rwMatrix_rwRevDist hdL hdR) t

/-- Geometric-series formula `rwRevDist d1 L y = ((d1^2 - 1)/(d1^(2L) - 1)) * d1^(2y)` for
`0 < d1, d1 ≠ 1`. -/
theorem rwRevDist_eq_of_ne_one {d1 : ℝ} {L : ℕ} (hd1 : 0 < d1) (hne : d1 ≠ 1) (y : Fin L) :
    rwRevDist d1 L y = (d1 ^ 2 - 1) / (d1 ^ (2 * L) - 1) * d1 ^ (2 * y.val) := by
  have hsq_ne : d1 ^ 2 ≠ 1 := by
    intro h
    have hfac : (d1 - 1) * (d1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact hne (sub_eq_zero.mp h0)
    · linarith
  have hsum : (∑ z : Fin L, d1 ^ (2 * z.val)) = (d1 ^ (2 * L) - 1) / (d1 ^ 2 - 1) := by
    have hcast : (∑ z : Fin L, d1 ^ (2 * z.val)) = ∑ z ∈ Finset.range L, (d1 ^ 2) ^ z := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ d1 ^ (2 * k))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_mul]
    rw [hcast, geom_sum_eq hsq_ne, ← pow_mul]
  rw [rwRevDist_apply, hsum, inv_div]

/-- Uniform stationary distribution `rwRevDist 1 L y = 1 / L` at `d1 = 1`. -/
theorem rwRevDist_one {L : ℕ} (y : Fin L) : rwRevDist 1 L y = 1 / (L : ℝ) := by
  rw [rwRevDist_apply]
  simp [one_div]
end ReversibilityAndStationarity

/-! ### 3. Symmetrization, eigenmodes, orthogonality, and exact spectral formula -/

section SpectralDecomposition
/-- Dirichlet-type spatial eigenmode `ψ_p(y) = d_1 sin(π p (y + 1) / L) - sin(π p y / L)`. -/
noncomputable def rwModePsi (d1 : ℝ) (L p : ℕ) (y : Fin L) : ℝ :=
  d1 * Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * ((y.val : ℝ) + 1)) -
    Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * (y.val : ℝ))

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwModePsi`. -/
lemma rwModePsi_def (d1 : ℝ) (L p : ℕ) :
    rwModePsi d1 L p = fun y : Fin L ↦
      d1 * Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * ((y.val : ℝ) + 1)) -
        Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * (y.val : ℝ)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.rwModePsi`. -/
@[simp, grind =]
lemma rwModePsi_apply (d1 : ℝ) (L p : ℕ) (y : Fin L) :
    rwModePsi d1 L p y =
      d1 * Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * ((y.val : ℝ) + 1)) -
        Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * (y.val : ℝ)) := rfl

/-- Decay eigenvalue `ε_p = w (d_1 + d_1⁻¹ - 2 cos(π p / L))` (`\eref{epsrw}`). -/
noncomputable def rwEigenval (w d1 : ℝ) (L p : ℕ) : ℝ :=
  w * (d1 + d1⁻¹ - 2 * Real.cos (Real.pi * (p : ℝ) / (L : ℝ)))

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwEigenval`. -/
lemma rwEigenval_def (w d1 : ℝ) (L p : ℕ) :
    rwEigenval w d1 L p = w * (d1 + d1⁻¹ - 2 * Real.cos (Real.pi * (p : ℝ) / (L : ℝ))) := rfl

private lemma add_inv_ge_two {x : ℝ} (hx : 0 < x) : 2 ≤ x + x⁻¹ := by
  have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
  have hmul : 2 * x ≤ x * x + 1 := by linarith
  have hdiv : 2 ≤ (x * x + 1) / x := (le_div_iff₀ hx).mpr hmul
  calc
    2 ≤ (x * x + 1) / x := hdiv
    _ = x + x⁻¹ := by field_simp

/-- Strict positivity `0 < rwEigenval w d1 L p` for `0 < w, 0 < d1, 1 ≤ p < L`. -/
theorem rwEigenval_pos {w d1 : ℝ} {L p : ℕ} (hw : 0 < w) (hd1 : 0 < d1)
    (hp1 : 1 ≤ p) (hpL : p < L) :
    0 < rwEigenval w d1 L p := by
  rw [rwEigenval_def]
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hθ0 : 0 < Real.pi * (p : ℝ) / (L : ℝ) := by positivity
  have hθπ : Real.pi * (p : ℝ) / (L : ℝ) < Real.pi := by
    rw [mul_div_assoc, mul_lt_iff_lt_one_right Real.pi_pos, div_lt_one hL]
    exact_mod_cast hpL
  have hcos : Real.cos (Real.pi * (p : ℝ) / (L : ℝ)) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ0.le, hθπ.le⟩ hθ0
  have h2 : 2 ≤ d1 + d1⁻¹ := add_inv_ge_two hd1
  exact mul_pos hw (by linarith)

/-- Strict monotonicity of `p ↦ rwEigenval w d1 L p` on `0 ≤ p ≤ L` for `0 < w`. -/
theorem rwEigenval_lt_of_lt {w d1 : ℝ} {L p q : ℕ} (hw : 0 < w)
    (hpq : p < q) (hqL : q ≤ L) :
    rwEigenval w d1 L p < rwEigenval w d1 L q := by
  rw [rwEigenval_def, rwEigenval_def]
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ Real.pi * (p : ℝ) / (L : ℝ) := by positivity
  have hqπ : Real.pi * (q : ℝ) / (L : ℝ) ≤ Real.pi := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hL).mpr (by exact_mod_cast hqL))
  have hlt : Real.pi * (p : ℝ) / (L : ℝ) < Real.pi * (q : ℝ) / (L : ℝ) := by
    apply div_lt_div_of_pos_right _ hL
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hpq) Real.pi_pos
  have hcos : Real.cos (Real.pi * (q : ℝ) / (L : ℝ)) <
      Real.cos (Real.pi * (p : ℝ) / (L : ℝ)) :=
    Real.strictAntiOn_cos ⟨hp0, hlt.le.trans hqπ⟩ ⟨hp0.trans hlt.le, hqπ⟩ hlt
  exact mul_lt_mul_of_pos_left (by linarith) hw

/-- Ground-state symmetrized matrix `D * Q * D⁻¹` of `Papers.arxiv_2211_02844.rwMatrix`. -/
noncomputable def symmRwMatrix (w d1 : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun x y ↦
    if x = y then
      -((if x.val = 0 then 0 else w * d1⁻¹) + (if x.val + 1 = L then 0 else w * d1))
    else if y.val + 1 = x.val ∨ y.val = x.val + 1 then w else 0

/-- Definitional expansion of `Papers.arxiv_2211_02844.symmRwMatrix`. -/
lemma symmRwMatrix_def (w d1 : ℝ) (L : ℕ) :
    symmRwMatrix w d1 L = Matrix.of fun x y ↦
      if x = y then
        -((if x.val = 0 then 0 else w * d1⁻¹) + (if x.val + 1 = L then 0 else w * d1))
      else if y.val + 1 = x.val ∨ y.val = x.val + 1 then w else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.symmRwMatrix`. -/
@[simp, grind =]
lemma symmRwMatrix_apply (w d1 : ℝ) (L : ℕ) (x y : Fin L) :
    symmRwMatrix w d1 L x y =
      if x = y then
        -((if x.val = 0 then 0 else w * d1⁻¹) + (if x.val + 1 = L then 0 else w * d1))
      else if y.val + 1 = x.val ∨ y.val = x.val + 1 then w else 0 := rfl

/-- Symmetry `(symmRwMatrix w d1 L)ᵀ = symmRwMatrix w d1 L`. -/
theorem isSymm_symmRwMatrix (w d1 : ℝ) (L : ℕ) : (symmRwMatrix w d1 L).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, symmRwMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    have heqv : (x.val + 1 = y.val ∨ x.val = y.val + 1) ↔
        (y.val + 1 = x.val ∨ y.val = x.val + 1) := by omega
    simp [hxy, hyx, heqv]

/-- Ground-state similarity transform `D * rwMatrix dL dR L * D⁻¹ = symmRwMatrix w d1 L`. -/
theorem diagonal_mul_rwMatrix_mul_diagonal_inv {dL dR : ℝ} {L : ℕ}
    (hdL : 0 < dL) (hdR : 0 < dR) :
    let d1 := rwAsym dL dR
    let w := rwTimeScale dL dR
    Matrix.diagonal (fun x : Fin L ↦ d1 ^ x.val) * rwMatrix dL dR L *
        Matrix.diagonal (fun x : Fin L ↦ (d1 ^ x.val)⁻¹) =
      symmRwMatrix w d1 L := by
  intro d1 w
  have hd1 : 0 < d1 := rwAsym_pos hdL hdR
  have hd1_ne : d1 ≠ 0 := hd1.ne'
  have hwR : w * d1 = dR := by rw [mul_comm]; exact rwAsym_mul_rwTimeScale hdL hdR.le
  have hwL : w * d1⁻¹ = dL := by
    rw [← div_eq_mul_inv]; exact rwTimeScale_div_rwAsym hdL.le hdR
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, symmRwMatrix_apply]
  by_cases hxy : x = y
  · subst hxy
    have hpow : d1 ^ x.val ≠ 0 := pow_ne_zero _ hd1_ne
    have hdiag : rwMatrix dL dR L x x =
        -((if x.val = 0 then 0 else dL) + (if x.val + 1 = L then 0 else dR)) := by
      rw [rwMatrix_apply]
      have h1 : x.val + 1 ≠ x.val := by omega
      have h2 : x.val ≠ x.val + 1 := by omega
      simp only [h1, ↓reduceIte, h2, zero_sub, mul_neg, mul_one]
      split_ifs <;> ring
    rw [mul_assoc, mul_comm (rwMatrix dL dR L x x), ← mul_assoc, mul_inv_cancel₀ hpow, one_mul,
      hdiag, hwL, hwR]
    simp
  · by_cases h1 : y.val + 1 = x.val
    · have hpow : d1 ^ x.val * (d1 ^ y.val)⁻¹ = d1 := by
        rw [← h1, pow_succ', mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd1_ne), mul_one]
      rw [rwMatrix_subdiag h1, mul_assoc, mul_comm dL, ← mul_assoc, hpow, mul_comm, ← hwL,
        mul_assoc, inv_mul_cancel₀ hd1_ne, mul_one]
      simp [hxy, h1]
    · by_cases h2 : y.val = x.val + 1
      · have hpow : d1 ^ x.val * (d1 ^ y.val)⁻¹ = d1⁻¹ := by
          rw [h2, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd1_ne), one_mul]
        rw [rwMatrix_superdiag h2, mul_assoc, mul_comm dR, ← mul_assoc, hpow, mul_comm, ← hwR,
          mul_assoc, mul_inv_cancel₀ hd1_ne, mul_one]
        simp [hxy, h2]
      · rw [rwMatrix_of_ne_adj hxy h1 h2]
        simp [hxy, h1, h2]

private lemma symmRwMatrix_mulVec_of_bc {w d1 : ℝ} {L : ℕ} (hL : 2 ≤ L)
    {f : ℤ → ℝ} (hLbc : f (-1) = d1⁻¹ * f 0) (hRbc : f L = d1 * f ((L : ℤ) - 1))
    (y : Fin L) :
    (symmRwMatrix w d1 L *ᵥ (fun z : Fin L ↦ f z.val)) y =
      w * f ((y.val : ℤ) - 1) - w * (d1 + d1⁻¹) * f y.val + w * f ((y.val : ℤ) + 1) := by
  have hy_lt : y.val < L := y.isLt
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
    sum_tridiag_erase y _ (fun z hzy h1 h2 ↦ by
      rw [symmRwMatrix_apply, ite_eq_right hzy.symm, ite_eq_right (not_or.mpr ⟨h1, h2⟩),
        zero_mul]),
    symmRwMatrix_apply, ite_eq_left rfl]
  by_cases hy0 : 0 < y.val <;> by_cases hy1 : y.val + 1 < L
  · have hne0 : y.val ≠ 0 := by omega
    have hneL : y.val + 1 ≠ L := by omega
    have hL_val : symmRwMatrix w d1 L y ⟨y.val - 1, by omega⟩ = w := by
      rw [symmRwMatrix_apply, ite_eq_right (Fin.ext_iff.ne.mpr (by dsimp; omega)).symm,
        ite_eq_left (Or.inl (by dsimp; omega))]
    have hR_val : symmRwMatrix w d1 L y ⟨y.val + 1, hy1⟩ = w := by
      rw [symmRwMatrix_apply, ite_eq_right (Fin.ext_iff.ne.mpr (by dsimp; omega)).symm,
        ite_eq_left (Or.inr rfl)]
    have hcL : ((⟨y.val - 1, by omega⟩ : Fin L).val : ℤ) = (y.val : ℤ) - 1 := by dsimp; omega
    have hcR : ((⟨y.val + 1, hy1⟩ : Fin L).val : ℤ) = (y.val : ℤ) + 1 := by dsimp
    rw [ite_eq_right hne0, ite_eq_right hneL, ite_eq_left hy0, dite_eq_left hy1,
      hL_val, hR_val, hcL, hcR]
    ring
  · have hne0 : y.val ≠ 0 := by omega
    have heqL : y.val + 1 = L := by omega
    have hL_val : symmRwMatrix w d1 L y ⟨y.val - 1, by omega⟩ = w := by
      rw [symmRwMatrix_apply, ite_eq_right (Fin.ext_iff.ne.mpr (by dsimp; omega)).symm,
        ite_eq_left (Or.inl (by dsimp; omega))]
    have hcL : ((⟨y.val - 1, by omega⟩ : Fin L).val : ℤ) = (y.val : ℤ) - 1 := by dsimp; omega
    have hL1 : (y.val : ℤ) + 1 = (L : ℤ) := by omega
    have hLm1 : (y.val : ℤ) = (L : ℤ) - 1 := by omega
    rw [ite_eq_right hne0, ite_eq_left heqL, ite_eq_left hy0, dite_eq_right hy1,
      hL_val, hcL, add_zero, hL1, hRbc, ← hLm1]
    ring
  · have hy_eq : y.val = 0 := by omega
    have hneL : y.val + 1 ≠ L := by omega
    have hR_val : symmRwMatrix w d1 L y ⟨y.val + 1, hy1⟩ = w := by
      rw [symmRwMatrix_apply, ite_eq_right (Fin.ext_iff.ne.mpr (by dsimp; omega)).symm,
        ite_eq_left (Or.inr rfl)]
    have hcR : ((⟨y.val + 1, hy1⟩ : Fin L).val : ℤ) = (y.val : ℤ) + 1 := by dsimp
    rw [ite_eq_left hy_eq, ite_eq_right hneL, ite_eq_right hy0, dite_eq_left hy1,
      hR_val, hcR, hy_eq, Nat.cast_zero, zero_sub, hLbc]
    ring
  · omega

/-- Zero-eigenvalue equation `symmRwMatrix w d1 L *ᵥ (d1 ^ y) = 0` (`2 ≤ L, d1 ≠ 0`). -/
theorem symmRwMatrix_mulVec_pow {w d1 : ℝ} {L : ℕ} (hL : 2 ≤ L) (hd1 : d1 ≠ 0) :
    symmRwMatrix w d1 L *ᵥ (fun y : Fin L ↦ d1 ^ y.val) = 0 := by
  ext y
  let f : ℤ → ℝ := fun k ↦ d1 ^ k
  have hf : (fun z : Fin L ↦ d1 ^ z.val) = fun z : Fin L ↦ f z.val := by
    ext z; simp [f]
  have hLbc : f (-1) = d1⁻¹ * f 0 := by simp [f]
  have hRbc : f L = d1 * f ((L : ℤ) - 1) := by
    dsimp only [f]
    rw [← zpow_one_add₀ hd1]
    congr 1; ring
  rw [hf, symmRwMatrix_mulVec_of_bc hL hLbc hRbc y]
  dsimp only [f]
  have hm1 : d1 ^ ((y.val : ℤ) - 1) = d1⁻¹ * d1 ^ (y.val : ℤ) := by
    rw [sub_eq_neg_add, zpow_add₀ hd1, _root_.zpow_neg_one]
  have hp1 : d1 ^ ((y.val : ℤ) + 1) = d1 * d1 ^ (y.val : ℤ) := by
    rw [add_comm, zpow_add₀ hd1, zpow_one]
  rw [hm1, hp1]
  simp only [Pi.zero_apply]
  ring

private noncomputable def psiInt (d1 : ℝ) (L p : ℕ) (k : ℤ) : ℝ :=
  d1 * Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * ((k : ℝ) + 1)) -
    Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * (k : ℝ))

private lemma psiInt_natCast (d1 : ℝ) (L p : ℕ) (y : Fin L) :
    psiInt d1 L p y.val = rwModePsi d1 L p y := by
  simp [psiInt, rwModePsi_apply]

private lemma sin_mul_sub_add_sin_mul_add (θ : ℝ) (k : ℤ) :
    Real.sin (θ * ((k : ℝ) - 1)) + Real.sin (θ * ((k : ℝ) + 1)) =
      2 * Real.cos θ * Real.sin (θ * (k : ℝ)) := by
  have h1 : θ * ((k : ℝ) - 1) = θ * (k : ℝ) - θ := by ring
  have h2 : θ * ((k : ℝ) + 1) = θ * (k : ℝ) + θ := by ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

/-- Eigenvalue equation `symmRwMatrix w d1 L *ᵥ rwModePsi d1 L p = (-ε_p) • rwModePsi d1 L p`.
-/
theorem symmRwMatrix_mulVec_rwModePsi {w d1 : ℝ} {L p : ℕ} (hL : 2 ≤ L) (hd1 : d1 ≠ 0) :
    symmRwMatrix w d1 L *ᵥ rwModePsi d1 L p =
      (-rwEigenval w d1 L p) • rwModePsi d1 L p := by
  ext y
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := Real.pi * (p : ℝ) / (L : ℝ)
  have hθL : θ * (L : ℝ) = (p : ℝ) * Real.pi := by
    dsimp only [θ]; field_simp
  have hLbc : psiInt d1 L p (-1) = d1⁻¹ * psiInt d1 L p 0 := by
    dsimp only [psiInt]
    simp only [Int.cast_neg, Int.cast_one, neg_add_cancel, mul_zero, Real.sin_zero,
      Int.cast_zero, zero_add, mul_one, zero_sub, mul_neg, Real.sin_neg, neg_neg]
    rw [sub_zero, ← mul_assoc, inv_mul_cancel₀ hd1, one_mul]
  have hRbc : psiInt d1 L p L = d1 * psiInt d1 L p ((L : ℤ) - 1) := by
    dsimp only [psiInt]
    have h1 : Real.pi * (p : ℝ) / (L : ℝ) * (((L : ℤ) : ℝ) + 1) = (p : ℝ) * Real.pi + θ := by
      change θ * ((L : ℝ) + 1) = (p : ℝ) * Real.pi + θ
      rw [mul_add, hθL, mul_one]
    have h2 : Real.pi * (p : ℝ) / (L : ℝ) * ((L : ℤ) : ℝ) = (p : ℝ) * Real.pi := by
      change θ * (L : ℝ) = (p : ℝ) * Real.pi
      exact hθL
    have h3 : Real.pi * (p : ℝ) / (L : ℝ) * ((((L : ℤ) - 1 : ℤ) : ℝ) + 1) =
        (p : ℝ) * Real.pi := by
      rw [show ((((L : ℤ) - 1 : ℤ) : ℝ) + 1) = (L : ℝ) by push_cast; ring]
      exact h2
    have h4 : Real.pi * (p : ℝ) / (L : ℝ) * (((L : ℤ) - 1 : ℤ) : ℝ) =
        (p : ℝ) * Real.pi - θ := by
      rw [show (((L : ℤ) - 1 : ℤ) : ℝ) = (L : ℝ) - 1 by push_cast; ring]
      change θ * ((L : ℝ) - 1) = (p : ℝ) * Real.pi - θ
      rw [mul_sub, hθL, mul_one]
    rw [h1, h2, h3, h4, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi_sub]
    ring
  have hf : rwModePsi d1 L p = fun z : Fin L ↦ psiInt d1 L p z.val := by
    ext z; exact (psiInt_natCast d1 L p z).symm
  rw [hf, symmRwMatrix_mulVec_of_bc hL hLbc hRbc y]
  have hsum_psi : psiInt d1 L p ((y.val : ℤ) - 1) + psiInt d1 L p ((y.val : ℤ) + 1) =
      2 * Real.cos θ * psiInt d1 L p y.val := by
    dsimp only [psiInt]
    have ha1 : (((y.val : ℤ) - 1 : ℤ) : ℝ) + 1 = ((y.val + 1 : ℤ) : ℝ) - 1 := by
      push_cast; ring
    have ha2 : (((y.val : ℤ) + 1 : ℤ) : ℝ) + 1 = ((y.val + 1 : ℤ) : ℝ) + 1 := by
      push_cast; ring
    have hS1 : Real.sin (θ * ((((y.val : ℤ) - 1 : ℤ) : ℝ) + 1)) +
        Real.sin (θ * ((((y.val : ℤ) + 1 : ℤ) : ℝ) + 1)) =
        2 * Real.cos θ * Real.sin (θ * ((y.val : ℝ) + 1)) := by
      rw [ha1, ha2]
      simpa using sin_mul_sub_add_sin_mul_add θ (y.val + 1)
    have hS2 : Real.sin (θ * (((y.val : ℤ) - 1 : ℤ) : ℝ)) +
        Real.sin (θ * (((y.val : ℤ) + 1 : ℤ) : ℝ)) =
        2 * Real.cos θ * Real.sin (θ * (y.val : ℝ)) := by
      simpa using sin_mul_sub_add_sin_mul_add θ y.val
    change d1 * Real.sin (θ * ((((y.val : ℤ) - 1 : ℤ) : ℝ) + 1)) -
        Real.sin (θ * (((y.val : ℤ) - 1 : ℤ) : ℝ)) +
        (d1 * Real.sin (θ * ((((y.val : ℤ) + 1 : ℤ) : ℝ) + 1)) -
          Real.sin (θ * (((y.val : ℤ) + 1 : ℤ) : ℝ))) =
      2 * Real.cos θ * (d1 * Real.sin (θ * ((y.val : ℝ) + 1)) -
        Real.sin (θ * (y.val : ℝ)))
    linear_combination d1 * hS1 - hS2
  simp only [Pi.smul_apply, smul_eq_mul, rwEigenval_def]
  change w * psiInt d1 L p ((y.val : ℤ) - 1) -
      w * (d1 + d1⁻¹) * psiInt d1 L p y.val +
      w * psiInt d1 L p ((y.val : ℤ) + 1) =
    -(w * (d1 + d1⁻¹ - 2 * Real.cos θ)) * psiInt d1 L p y.val
  linear_combination w * hsum_psi

private lemma dotProduct_eq_zero_of_isSymm_mulVec {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {u v : n → ℝ} {l m : ℝ}
    (hu : A *ᵥ u = l • u) (hv : A *ᵥ v = m • v) (hne : l ≠ m) :
    u ⬝ᵥ v = 0 := by
  have hdot : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]
  rw [hu, hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  have hsub : (l - m) * (u ⬝ᵥ v) = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Orthogonality between the stationary ground-state mode `y ↦ d_1 ^ y` and `rwModePsi d1 L p`.
-/
theorem dotProduct_pow_rwModePsi {w d1 : ℝ} {L p : ℕ} (hw : 0 < w) (hd1 : 0 < d1)
    (hp1 : 1 ≤ p) (hpL : p < L) :
    (fun y : Fin L ↦ d1 ^ y.val) ⬝ᵥ rwModePsi d1 L p = 0 := by
  have hL : 2 ≤ L := by omega
  have hpow : symmRwMatrix w d1 L *ᵥ (fun y : Fin L ↦ d1 ^ y.val) =
      (0 : ℝ) • (fun y : Fin L ↦ d1 ^ y.val) := by
    rw [zero_smul]
    exact symmRwMatrix_mulVec_pow (w := w) hL hd1.ne'
  exact dotProduct_eq_zero_of_isSymm_mulVec (isSymm_symmRwMatrix w d1 L)
    hpow
    (symmRwMatrix_mulVec_rwModePsi hL hd1.ne')
    (by linarith [rwEigenval_pos hw hd1 hp1 hpL])

/-- Mutual orthogonality of distinct eigenmodes `rwModePsi d1 L p` and `rwModePsi d1 L q`. -/
theorem dotProduct_rwModePsi_of_ne {w d1 : ℝ} {L p q : ℕ} (hL : 2 ≤ L) (hw : 0 < w)
    (hd1 : d1 ≠ 0) (hpL : p < L) (hqL : q < L) (hpq : p ≠ q) :
    rwModePsi d1 L p ⬝ᵥ rwModePsi d1 L q = 0 := by
  have hne : -rwEigenval w d1 L p ≠ -rwEigenval w d1 L q := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ne_of_gt (neg_lt_neg (rwEigenval_lt_of_lt hw hlt hqL.le))
    · exact ne_of_lt (neg_lt_neg (rwEigenval_lt_of_lt hw hgt hpL.le))
  exact dotProduct_eq_zero_of_isSymm_mulVec (isSymm_symmRwMatrix w d1 L)
    (symmRwMatrix_mulVec_rwModePsi hL hd1)
    (symmRwMatrix_mulVec_rwModePsi hL hd1) hne

private lemma sum_cos_two_mul_add {L p : ℕ} (hp1 : 1 ≤ p) (hpL : p < L) (c : ℝ) :
    ∑ y : Fin L, Real.cos (Real.pi * (p : ℝ) / (L : ℝ) * (2 * (y.val : ℝ) + c)) = 0 := by
  let θ : ℝ := Real.pi * (p : ℝ) / (L : ℝ)
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hθ0 : 0 < θ := by positivity
  have hθπ : θ < Real.pi := by
    dsimp only [θ]
    rw [mul_div_assoc, mul_lt_iff_lt_one_right Real.pi_pos, div_lt_one hL]
    exact_mod_cast hpL
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  let f : ℕ → ℝ := fun y ↦ Real.sin (θ * (2 * (y : ℝ) + c - 1))
  have hdiff : ∀ y : ℕ,
      f (y + 1) - f y = 2 * Real.sin θ * Real.cos (θ * (2 * (y : ℝ) + c)) := by
    intro y
    dsimp only [f]
    have h1 : θ * (2 * ((y + 1 : ℕ) : ℝ) + c - 1) = θ * (2 * (y : ℝ) + c) + θ := by
      push_cast; ring
    have h2 : θ * (2 * (y : ℝ) + c - 1) = θ * (2 * (y : ℝ) + c) - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have htele : (∑ y ∈ Finset.range L, 2 * Real.sin θ * Real.cos (θ * (2 * (y : ℝ) + c))) =
      f L - f 0 := by
    simp_rw [← hdiff]
    exact Finset.sum_range_sub f L
  have hfL : f L = f 0 := by
    dsimp only [f]
    have harg : θ * (2 * (L : ℝ) + c - 1) = θ * (c - 1) + p * (2 * Real.pi) := by
      dsimp only [θ]; field_simp; ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
    congr 1; ring
  rw [hfL, sub_self, ← Finset.mul_sum, mul_eq_zero] at htele
  have hrange : (∑ y ∈ Finset.range L, Real.cos (θ * (2 * (y : ℝ) + c))) = 0 :=
    htele.resolve_left (mul_ne_zero two_ne_zero hsin)
  rwa [Fin.sum_univ_eq_sum_range (fun y : ℕ ↦ Real.cos (θ * (2 * (y : ℝ) + c)))]

private lemma sum_sin_sq_mul {L p : ℕ} (hp1 : 1 ≤ p) (hpL : p < L) :
    ∑ y : Fin L, Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * (y.val : ℝ)) ^ 2 = (L : ℝ) / 2 := by
  have hsq : ∀ x : ℝ, Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := fun x ↦ by
    have hc := Real.cos_two_mul x
    have hs := Real.sin_sq_add_cos_sq x
    linarith
  have hcos : ∑ y : Fin L, Real.cos (2 * (Real.pi * (p : ℝ) / (L : ℝ) * (y.val : ℝ))) = 0 := by
    simpa [mul_assoc, mul_left_comm, mul_comm, add_zero] using
      sum_cos_two_mul_add hp1 hpL 0
  simp_rw [hsq, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, hcos, zero_div, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_sin_sq_succ_mul {L p : ℕ} (hp1 : 1 ≤ p) (hpL : p < L) :
    ∑ y : Fin L, Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * ((y.val : ℝ) + 1)) ^ 2 =
      (L : ℝ) / 2 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℕ → ℝ := fun y ↦ Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * (y : ℝ)) ^ 2
  have htele : (∑ y ∈ Finset.range L, (g (y + 1) - g y)) = g L - g 0 :=
    Finset.sum_range_sub g L
  have hg0 : g 0 = 0 := by simp [g]
  have hgL : g L = 0 := by
    dsimp only [g]
    have harg : Real.pi * (p : ℝ) / (L : ℝ) * (L : ℝ) = (p : ℝ) * Real.pi := by
      field_simp
    rw [harg, Real.sin_nat_mul_pi, zero_pow two_ne_zero]
  rw [hg0, hgL, sub_self, Finset.sum_sub_distrib, sub_eq_zero] at htele
  have hcast : ∑ y : Fin L, Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * ((y.val : ℝ) + 1)) ^ 2 =
      ∑ y : Fin L, g (y.val + 1) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [g]
  rw [hcast, Fin.sum_univ_eq_sum_range (fun y : ℕ ↦ g (y + 1)), htele,
    ← Fin.sum_univ_eq_sum_range g]
  exact sum_sin_sq_mul hp1 hpL

private lemma sum_two_mul_sin_succ_mul_sin {L p : ℕ} (hp1 : 1 ≤ p) (hpL : p < L) :
    ∑ y : Fin L, 2 * Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * ((y.val : ℝ) + 1)) *
        Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * (y.val : ℝ)) =
      (L : ℝ) * Real.cos (Real.pi * (p : ℝ) / (L : ℝ)) := by
  let θ : ℝ := Real.pi * (p : ℝ) / (L : ℝ)
  have hprod : ∀ y : Fin L,
      2 * Real.sin (θ * ((y.val : ℝ) + 1)) * Real.sin (θ * (y.val : ℝ)) =
        Real.cos θ - Real.cos (θ * (2 * (y.val : ℝ) + 1)) := fun y ↦ by
    have hsub : Real.cos θ = Real.cos (θ * ((y.val : ℝ) + 1) - θ * (y.val : ℝ)) := by
      congr 1; ring
    have hadd : Real.cos (θ * (2 * (y.val : ℝ) + 1)) =
        Real.cos (θ * ((y.val : ℝ) + 1) + θ * (y.val : ℝ)) := by
      congr 1; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  have hcos : ∑ y : Fin L, Real.cos (θ * (2 * (y.val : ℝ) + 1)) = 0 :=
    sum_cos_two_mul_add hp1 hpL 1
  change ∑ y : Fin L, 2 * Real.sin (θ * ((y.val : ℝ) + 1)) * Real.sin (θ * (y.val : ℝ)) =
    (L : ℝ) * Real.cos θ
  simp_rw [hprod, Finset.sum_sub_distrib, hcos, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact $L^2$-norm formula `∑ y, rwModePsi d1 L p y ^ 2 = (L / 2) * (d1 / w) * ε_p`. -/
theorem sum_rwModePsi_sq {w d1 : ℝ} {L p : ℕ} (hw : w ≠ 0) (hd1 : d1 ≠ 0)
    (hp1 : 1 ≤ p) (hpL : p < L) :
    ∑ y : Fin L, rwModePsi d1 L p y ^ 2 = (L / 2 : ℝ) * (d1 / w) * rwEigenval w d1 L p := by
  have hexpand : ∀ y : Fin L, rwModePsi d1 L p y ^ 2 =
      d1 ^ 2 * Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * ((y.val : ℝ) + 1)) ^ 2 -
        d1 * (2 * Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * ((y.val : ℝ) + 1)) *
          Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * (y.val : ℝ))) +
        Real.sin (Real.pi * (p : ℝ) / (L : ℝ) * (y.val : ℝ)) ^ 2 := fun y ↦ by
    rw [rwModePsi_apply]; ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_sin_sq_succ_mul hp1 hpL, sum_two_mul_sin_succ_mul_sin hp1 hpL, sum_sin_sq_mul hp1 hpL,
    rwEigenval_def]
  field_simp
  ring

/-- Every Dirichlet eigenmode `rwModePsi d1 L p` (`1 ≤ p < L`) is nonzero for `0 < d1`. -/
theorem rwModePsi_ne_zero {d1 : ℝ} {L p : ℕ} (hd1 : 0 < d1) (hp1 : 1 ≤ p) (hpL : p < L) :
    rwModePsi d1 L p ≠ 0 := by
  intro h0
  have hsum := sum_rwModePsi_sq (w := 1) one_ne_zero hd1.ne' hp1 hpL
  have hzero : (∑ y : Fin L, rwModePsi d1 L p y ^ 2) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by rw [congrFun h0 y]; simp
  rw [hzero] at hsum
  have hpos : 0 < ((L : ℝ) / 2) * (d1 / 1) * rwEigenval 1 d1 L p := by
    have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    exact mul_pos (mul_pos (by positivity) (by positivity))
      (rwEigenval_pos one_pos hd1 hp1 hpL)
  linarith

/-- Spectral transition probability `P(y, t | x, 0)` of the reflecting biased random walk
(repaired `\eref{condprobrw}` including `d_1⁻¹` in the mode sum). -/
noncomputable def rwTransitionProb (w d1 : ℝ) (L : ℕ) (x y : Fin L) (t : ℝ) : ℝ :=
  rwRevDist d1 L y +
    (2 / (L : ℝ)) * ∑ p ∈ Finset.Ico 1 L,
      d1 ^ ((y.val : ℤ) - x.val) * rwModePsi d1 L p x * rwModePsi d1 L p y *
        (w / (d1 * rwEigenval w d1 L p)) * Real.exp (-rwEigenval w d1 L p * t)

/-- Definitional expansion of `Papers.arxiv_2211_02844.rwTransitionProb`. -/
lemma rwTransitionProb_def (w d1 : ℝ) (L : ℕ) (x y : Fin L) (t : ℝ) :
    rwTransitionProb w d1 L x y t =
      rwRevDist d1 L y +
        (2 / (L : ℝ)) * ∑ p ∈ Finset.Ico 1 L,
          d1 ^ ((y.val : ℤ) - x.val) * rwModePsi d1 L p x * rwModePsi d1 L p y *
            (w / (d1 * rwEigenval w d1 L p)) * Real.exp (-rwEigenval w d1 L p * t) := rfl

private lemma exp_diagonal_real {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun p ↦ Real.exp (v p)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  ext p
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • v ^ k) := by
    refine Pi.summable.mpr fun j ↦ ?_
    simpa [smul_eq_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial (v j)
  rw [Pi.tsum_apply hsum]
  simp

private noncomputable def rwModeVec (d1 : ℝ) (L : ℕ) (p y : Fin L) : ℝ :=
  if p.val = 0 then d1 ^ y.val else rwModePsi d1 L p.val y

private noncomputable def rwModeNormSq (w d1 : ℝ) (L : ℕ) (p : Fin L) : ℝ :=
  if p.val = 0 then ∑ z : Fin L, d1 ^ (2 * z.val)
  else (L / 2 : ℝ) * (d1 / w) * rwEigenval w d1 L p.val

private lemma rwModeNormSq_pos {w d1 : ℝ} {L : ℕ} (hL : 2 ≤ L) (hw : 0 < w) (hd1 : 0 < d1)
    (p : Fin L) :
    0 < rwModeNormSq w d1 L p := by
  rw [rwModeNormSq]
  split_ifs with hp
  · exact sum_pow_two_mul_pos (by omega) d1
  · have hp1 : 1 ≤ p.val := Nat.pos_of_ne_zero hp
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    exact mul_pos (mul_pos (by positivity) (div_pos hd1 hw))
      (rwEigenval_pos hw hd1 hp1 p.isLt)

private lemma dotProduct_rwModeVec {w d1 : ℝ} {L : ℕ} (hL : 2 ≤ L) (hw : 0 < w) (hd1 : 0 < d1)
    (p q : Fin L) :
    rwModeVec d1 L p ⬝ᵥ rwModeVec d1 L q = if p = q then rwModeNormSq w d1 L p else 0 := by
  by_cases hpq : p = q
  · subst hpq
    rw [ite_eq_left rfl, dotProduct, rwModeNormSq]
    by_cases hp : p.val = 0
    · simp only [rwModeVec, hp, ↓reduceIte]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← pow_add, ← two_mul]
    · simp only [rwModeVec, hp, ↓reduceIte, ← sq]
      exact sum_rwModePsi_sq hw.ne' hd1.ne' (Nat.pos_of_ne_zero hp) p.isLt
  · rw [ite_eq_right hpq]
    by_cases hp : p.val = 0
    · have hq : q.val ≠ 0 := fun hq0 ↦ hpq (Fin.ext (hp.trans hq0.symm))
      have hpv : rwModeVec d1 L p = fun y ↦ d1 ^ y.val := by ext y; simp [rwModeVec, hp]
      have hqv : rwModeVec d1 L q = rwModePsi d1 L q.val := by ext y; simp [rwModeVec, hq]
      rw [hpv, hqv]
      exact dotProduct_pow_rwModePsi hw hd1 (Nat.pos_of_ne_zero hq) q.isLt
    · by_cases hq : q.val = 0
      · have hpv : rwModeVec d1 L p = rwModePsi d1 L p.val := by ext y; simp [rwModeVec, hp]
        have hqv : rwModeVec d1 L q = fun y ↦ d1 ^ y.val := by ext y; simp [rwModeVec, hq]
        rw [hpv, hqv, dotProduct_comm]
        exact dotProduct_pow_rwModePsi hw hd1 (Nat.pos_of_ne_zero hp) p.isLt
      · have hne : p.val ≠ q.val := fun he ↦ hpq (Fin.ext he)
        have hpv : rwModeVec d1 L p = rwModePsi d1 L p.val := by ext y; simp [rwModeVec, hp]
        have hqv : rwModeVec d1 L q = rwModePsi d1 L q.val := by ext y; simp [rwModeVec, hq]
        rw [hpv, hqv]
        exact dotProduct_rwModePsi_of_ne hL hw hd1.ne' p.isLt q.isLt hne


private lemma exp_conj_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U V A : Matrix n n ℝ} (hUV : U * V = 1) (hVU : V * U = 1) :
    NormedSpace.exp (U * A * V) = U * NormedSpace.exp A * V := by
  have hu : IsUnit U := ⟨⟨U, V, hUV, hVU⟩, rfl⟩
  have hinv : U⁻¹ = V := Matrix.inv_eq_right_inv hUV
  rw [← hinv, Matrix.exp_conj U A hu]

private lemma exp_smul_symmRwMatrix {w d1 : ℝ} {L : ℕ} (hL : 2 ≤ L) (hw : 0 < w)
    (hd1 : 0 < d1) (t : ℝ) :
    let U : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun z p ↦
      (Real.sqrt (rwModeNormSq w d1 L p))⁻¹ * rwModeVec d1 L p z
    let ev : Fin L → ℝ := fun p ↦ if p.val = 0 then 0 else -rwEigenval w d1 L p.val
    NormedSpace.exp (t • symmRwMatrix w d1 L) =
      U * Matrix.diagonal (fun p ↦ Real.exp (t * ev p)) * Uᵀ := by
  intro U ev
  have hUTU : Uᵀ * U = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ z : Fin L, Uᵀ p z * U z q) =
        (Real.sqrt (rwModeNormSq w d1 L p))⁻¹ * (Real.sqrt (rwModeNormSq w d1 L q))⁻¹ *
          (rwModeVec d1 L p ⬝ᵥ rwModeVec d1 L q) := by
      simp only [Matrix.transpose_apply, Matrix.of_apply, U, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hdot, dotProduct_rwModeVec hL hw hd1 p q]
    by_cases hpq : p = q
    · subst hpq
      have hnpos := rwModeNormSq_pos hL hw hd1 p
      have hsq : Real.sqrt (rwModeNormSq w d1 L p) * Real.sqrt (rwModeNormSq w d1 L p) =
          rwModeNormSq w d1 L p := Real.mul_self_sqrt hnpos.le
      rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_inv, hsq, inv_mul_cancel₀ hnpos.ne']
    · simp [hpq]
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  have hGdiag : symmRwMatrix w d1 L * U = U * Matrix.diagonal ev := by
    ext z p
    rw [Matrix.mul_diagonal]
    have hLHS : (symmRwMatrix w d1 L * U) z p =
        (Real.sqrt (rwModeNormSq w d1 L p))⁻¹ *
          (symmRwMatrix w d1 L *ᵥ rwModeVec d1 L p) z := by
      simp only [Matrix.mul_apply, Matrix.of_apply, U, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hvec : symmRwMatrix w d1 L *ᵥ rwModeVec d1 L p = ev p • rwModeVec d1 L p := by
      by_cases hp : p.val = 0
      · have hev : ev p = 0 := by simp [ev, hp]
        have hmv : rwModeVec d1 L p = fun k : Fin L ↦ d1 ^ k.val := by
          ext k; simp [rwModeVec, hp]
        rw [hev, zero_smul, hmv]
        exact symmRwMatrix_mulVec_pow hL hd1.ne'
      · have hev : ev p = -rwEigenval w d1 L p.val := by simp [ev, hp]
        have hmv : rwModeVec d1 L p = rwModePsi d1 L p.val := by
          ext k; simp [rwModeVec, hp]
        rw [hev, hmv]
        exact symmRwMatrix_mulVec_rwModePsi hL hd1.ne'
    rw [hLHS, hvec, Pi.smul_apply, smul_eq_mul]
    simp only [U, Matrix.of_apply]
    ring
  have hGconj : symmRwMatrix w d1 L = U * Matrix.diagonal ev * Uᵀ := by
    rw [← hGdiag, Matrix.mul_assoc, hUUT, Matrix.mul_one]
  have htG : t • symmRwMatrix w d1 L = U * Matrix.diagonal (fun p ↦ t * ev p) * Uᵀ := by
    have hdiag : t • Matrix.diagonal ev = Matrix.diagonal (fun p ↦ t * ev p) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hGconj, ← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
  rw [htG, exp_conj_of_mul_eq_one hUUT hUTU, exp_diagonal_real]

/-- Exact spectral decomposition of `NormedSpace.exp (t • rwMatrix dL dR L)` (`\eref{condprobrw}`,
with the missing `d_1⁻¹` factor restored). -/
theorem exp_smul_rwMatrix_apply {dL dR : ℝ} {L : ℕ} (hL : 2 ≤ L) (hdL : 0 < dL) (hdR : 0 < dR)
    (x y : Fin L) (t : ℝ) :
    NormedSpace.exp (t • rwMatrix dL dR L) x y =
      rwTransitionProb (rwTimeScale dL dR) (rwAsym dL dR) L x y t := by
  let d1 := rwAsym dL dR
  let w := rwTimeScale dL dR
  have hd1 : 0 < d1 := rwAsym_pos hdL hdR
  have hw : 0 < w := rwTimeScale_pos hdL hdR
  let U : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun z p ↦
    (Real.sqrt (rwModeNormSq w d1 L p))⁻¹ * rwModeVec d1 L p z
  let ev : Fin L → ℝ := fun p ↦ if p.val = 0 then 0 else -rwEigenval w d1 L p.val
  let D : Matrix (Fin L) (Fin L) ℝ := Matrix.diagonal (fun z : Fin L ↦ d1 ^ z.val)
  let Dinv : Matrix (Fin L) (Fin L) ℝ := Matrix.diagonal (fun z : Fin L ↦ (d1 ^ z.val)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [mul_inv_cancel₀ (pow_ne_zero _ hd1.ne')]
    · simp [hab]
  have hDinvD : Dinv * D = 1 := mul_eq_one_comm.mp hDDinv
  have hsim : D * rwMatrix dL dR L * Dinv = symmRwMatrix w d1 L :=
    diagonal_mul_rwMatrix_mul_diagonal_inv hdL hdR
  have hQconj : rwMatrix dL dR L = Dinv * symmRwMatrix w d1 L * D := by
    rw [← hsim]
    calc
      rwMatrix dL dR L = (Dinv * D) * rwMatrix dL dR L * (Dinv * D) := by
          rw [hDinvD, Matrix.one_mul, Matrix.mul_one]
      _ = Dinv * (D * rwMatrix dL dR L * Dinv) * D := by simp only [Matrix.mul_assoc]
  have htQ : t • rwMatrix dL dR L = Dinv * (t • symmRwMatrix w d1 L) * D := by
    rw [hQconj, ← Matrix.smul_mul, ← Matrix.mul_smul]
  have hexpQ : NormedSpace.exp (t • rwMatrix dL dR L) =
      Dinv * (U * Matrix.diagonal (fun p ↦ Real.exp (t * ev p)) * Uᵀ) * D := by
    rw [htQ, exp_conj_of_mul_eq_one hDinvD hDDinv, exp_smul_symmRwMatrix hL hw hd1 t]
  rw [hexpQ]
  have hentry : (Dinv * (U * Matrix.diagonal (fun p ↦ Real.exp (t * ev p)) * Uᵀ) * D) x y =
      ∑ p : Fin L, d1 ^ ((y.val : ℤ) - x.val) *
        (rwModeVec d1 L p x * rwModeVec d1 L p y * (rwModeNormSq w d1 L p)⁻¹) *
        Real.exp (t * ev p) := by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.mul_diagonal, U, Matrix.transpose_apply, Matrix.of_apply]
    have hsqrt : (Real.sqrt (rwModeNormSq w d1 L p))⁻¹ *
        (Real.sqrt (rwModeNormSq w d1 L p))⁻¹ = (rwModeNormSq w d1 L p)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (rwModeNormSq_pos hL hw hd1 p).le]
    have hzpow : (d1 ^ x.val)⁻¹ * d1 ^ y.val = d1 ^ ((y.val : ℤ) - x.val) := by
      rw [sub_eq_add_neg, zpow_add₀ hd1.ne', _root_.zpow_neg, zpow_natCast, zpow_natCast,
        mul_comm]
    calc
      (d1 ^ x.val)⁻¹ * ((Real.sqrt (rwModeNormSq w d1 L p))⁻¹ * rwModeVec d1 L p x *
          Real.exp (t * ev p) * ((Real.sqrt (rwModeNormSq w d1 L p))⁻¹ *
            rwModeVec d1 L p y)) * d1 ^ y.val
          = ((d1 ^ x.val)⁻¹ * d1 ^ y.val) *
              (rwModeVec d1 L p x * rwModeVec d1 L p y *
                ((Real.sqrt (rwModeNormSq w d1 L p))⁻¹ *
                  (Real.sqrt (rwModeNormSq w d1 L p))⁻¹)) *
              Real.exp (t * ev p) := by ring
      _ = d1 ^ ((y.val : ℤ) - x.val) *
            (rwModeVec d1 L p x * rwModeVec d1 L p y * (rwModeNormSq w d1 L p)⁻¹) *
            Real.exp (t * ev p) := by rw [hsqrt, hzpow]
  rw [hentry]
  let p0 : Fin L := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)]
  have h0term : d1 ^ ((y.val : ℤ) - x.val) *
      (rwModeVec d1 L p0 x * rwModeVec d1 L p0 y * (rwModeNormSq w d1 L p0)⁻¹) *
      Real.exp (t * ev p0) = rwRevDist d1 L y := by
    have hev0 : ev p0 = 0 := by simp [ev, p0]
    have hvecx : rwModeVec d1 L p0 x = d1 ^ x.val := by simp [rwModeVec, p0]
    have hvecy : rwModeVec d1 L p0 y = d1 ^ y.val := by simp [rwModeVec, p0]
    have hnorm0 : rwModeNormSq w d1 L p0 = ∑ z : Fin L, d1 ^ (2 * z.val) := by
      simp [rwModeNormSq, p0]
    rw [hev0, mul_zero, Real.exp_zero, mul_one, hvecx, hvecy, hnorm0, rwRevDist_apply]
    have hzpow : d1 ^ ((y.val : ℤ) - x.val) * (d1 ^ x.val * d1 ^ y.val) = d1 ^ (2 * y.val) := by
      rw [sub_eq_add_neg, zpow_add₀ hd1.ne', _root_.zpow_neg, zpow_natCast, zpow_natCast]
      calc
        d1 ^ y.val * (d1 ^ x.val)⁻¹ * (d1 ^ x.val * d1 ^ y.val)
            = d1 ^ y.val * ((d1 ^ x.val)⁻¹ * d1 ^ x.val) * d1 ^ y.val := by ring
        _ = d1 ^ y.val * 1 * d1 ^ y.val := by
            rw [inv_mul_cancel₀ (pow_ne_zero _ hd1.ne')]
        _ = d1 ^ (2 * y.val) := by rw [mul_one, ← pow_add, ← two_mul]
    calc
      d1 ^ ((y.val : ℤ) - x.val) * (d1 ^ x.val * d1 ^ y.val * (∑ z : Fin L, d1 ^ (2 * z.val))⁻¹)
          = (d1 ^ ((y.val : ℤ) - x.val) * (d1 ^ x.val * d1 ^ y.val)) *
              (∑ z : Fin L, d1 ^ (2 * z.val))⁻¹ := by ring
      _ = (∑ z : Fin L, d1 ^ (2 * z.val))⁻¹ * d1 ^ (2 * y.val) := by rw [hzpow, mul_comm]
  have hsum_rest : (∑ p ∈ Finset.univ.erase p0,
      d1 ^ ((y.val : ℤ) - x.val) *
        (rwModeVec d1 L p x * rwModeVec d1 L p y * (rwModeNormSq w d1 L p)⁻¹) *
        Real.exp (t * ev p)) =
      (2 / (L : ℝ)) * ∑ p ∈ Finset.Ico 1 L,
        d1 ^ ((y.val : ℤ) - x.val) * rwModePsi d1 L p x * rwModePsi d1 L p y *
          (w / (d1 * rwEigenval w d1 L p)) * Real.exp (-rwEigenval w d1 L p * t) := by
    have hmap : Finset.sum (Finset.univ.erase p0)
        (fun p : Fin L ↦ d1 ^ ((y.val : ℤ) - x.val) *
          (rwModeVec d1 L p x * rwModeVec d1 L p y * (rwModeNormSq w d1 L p)⁻¹) *
          Real.exp (t * ev p)) =
        Finset.sum (Finset.Ico 1 L) (fun p : ℕ ↦ (2 / (L : ℝ)) *
          (d1 ^ ((y.val : ℤ) - x.val) * rwModePsi d1 L p x * rwModePsi d1 L p y *
            (w / (d1 * rwEigenval w d1 L p)) * Real.exp (-rwEigenval w d1 L p * t))) := by
      refine Finset.sum_nbij (fun p : Fin L ↦ p.val) ?_ ?_ ?_ ?_
      · intro p hp
        have hne0 : p.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hp).1 (Fin.ext h0)
        exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne0, p.isLt⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro p hp
        rcases Finset.mem_Ico.mp hp with ⟨hp1, hpL⟩
        refine ⟨⟨p, hpL⟩, Finset.mem_erase.mpr ⟨Fin.ext_iff.ne.mpr (by dsimp [p0]; omega),
          Finset.mem_univ _⟩, rfl⟩
      · intro p hp
        have hne0 : p.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hp).1 (Fin.ext h0)
        have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hev : ev p = -rwEigenval w d1 L p.val := by simp [ev, hne0]
        have hvecx : rwModeVec d1 L p x = rwModePsi d1 L p.val x := by simp [rwModeVec, hne0]
        have hvecy : rwModeVec d1 L p y = rwModePsi d1 L p.val y := by simp [rwModeVec, hne0]
        have hnorm : rwModeNormSq w d1 L p = (L / 2 : ℝ) * (d1 / w) * rwEigenval w d1 L p.val := by
          simp [rwModeNormSq, hne0]
        have hinv : (rwModeNormSq w d1 L p)⁻¹ =
            (2 / (L : ℝ)) * (w / (d1 * rwEigenval w d1 L p.val)) := by
          rw [hnorm]; field_simp
        rw [hev, mul_comm t, hvecx, hvecy, hinv]
        ring
    rw [hmap, ← Finset.mul_sum]
  rw [h0term, hsum_rest, rwTransitionProb_def]

/-- Initial condition `rwTransitionProb w d1 L x y 0 = if x = y then 1 else 0` (`2 ≤ L, 0 < w, d1`).
-/
theorem rwTransitionProb_zero {w d1 : ℝ} {L : ℕ} (hL : 2 ≤ L) (hw : 0 < w) (hd1 : 0 < d1)
    (x y : Fin L) :
    rwTransitionProb w d1 L x y 0 = if x = y then 1 else 0 := by
  let dL := w / d1
  let dR := w * d1
  have hdL : 0 < dL := div_pos hw hd1
  have hdR : 0 < dR := mul_pos hw hd1
  have hasym : rwAsym dL dR = d1 := by
    rw [rwAsym_def]
    have hdiv : dR / dL = d1 ^ 2 := by dsimp only [dL, dR]; field_simp
    rw [hdiv, Real.sqrt_sq hd1.le]
  have hts : rwTimeScale dL dR = w := by
    rw [rwTimeScale_def]
    have hmul : dR * dL = w ^ 2 := by dsimp only [dL, dR]; field_simp
    rw [hmul, Real.sqrt_sq hw.le]
  have hspec := exp_smul_rwMatrix_apply hL hdL hdR x y 0
  rw [hasym, hts, zero_smul, NormedSpace.exp_zero, Matrix.one_apply] at hspec
  exact hspec.symm

/-- Long-time convergence `rwTransitionProb w d1 L x y t → rwRevDist d1 L y` as `t → ∞`
(`0 < w, 0 < d1`). -/
theorem tendsto_rwTransitionProb_atTop {w d1 : ℝ} {L : ℕ} (hw : 0 < w) (hd1 : 0 < d1)
    (x y : Fin L) :
    Tendsto (rwTransitionProb w d1 L x y) atTop (𝓝 (rwRevDist d1 L y)) := by
  change Tendsto (fun t : ℝ ↦ rwTransitionProb w d1 L x y t) atTop (𝓝 (rwRevDist d1 L y))
  simp_rw [rwTransitionProb_def]
  have hsum : Tendsto (fun t : ℝ ↦ ∑ p ∈ Finset.Ico 1 L,
      d1 ^ ((y.val : ℤ) - x.val) * rwModePsi d1 L p x * rwModePsi d1 L p y *
        (w / (d1 * rwEigenval w d1 L p)) * Real.exp (-rwEigenval w d1 L p * t))
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ p ∈ Finset.Ico 1 L, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum (Finset.Ico 1 L) fun p hp ↦ ?_
    rcases Finset.mem_Ico.mp hp with ⟨hp1, hpL⟩
    have heps : 0 < rwEigenval w d1 L p := rwEigenval_pos hw hd1 hp1 hpL
    have hlin : Tendsto (fun t : ℝ ↦ -rwEigenval w d1 L p * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr heps)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-rwEigenval w d1 L p * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [mul_zero] using (tendsto_const_nhds (x :=
      d1 ^ ((y.val : ℤ) - x.val) * rwModePsi d1 L p x * rwModePsi d1 L p y *
        (w / (d1 * rwEigenval w d1 L p)))).mul hexp
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsum)

/-- Long-time convergence of `NormedSpace.exp (t • rwMatrix dL dR L) x y` to `rwRevDist`. -/
theorem tendsto_exp_smul_rwMatrix_apply {dL dR : ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hdL : 0 < dL) (hdR : 0 < dR) (x y : Fin L) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • rwMatrix dL dR L) x y) atTop
      (𝓝 (rwRevDist (rwAsym dL dR) L y)) := by
  simp_rw [exp_smul_rwMatrix_apply hL hdL hdR x y]
  exact tendsto_rwTransitionProb_atTop (rwTimeScale_pos hdL hdR) (rwAsym_pos hdL hdR) x y
end SpectralDecomposition

/-! ### 4. Joint non-vacuity and `\label{condprobrw}` counterexamples -/

section WitnessesAndErrata
/-- Joint non-vacuity witness: at `L = 2, dL = 1/2, dR = 2`, all hypotheses hold simultaneously:
irreducible Markov generator, `d_1 = 2`, `w = 1`, `ε_1 = 5/2 > 0`, `rwRevDist = (1/5, 4/5)`, and
exact spectral agreement at `t = 0`. -/
theorem rw_nonvacuity_witness :
    let dL : ℝ := 1 / 2
    let dR : ℝ := 2
    let L : ℕ := 2
    (rwMatrix dL dR L).IsMarkovGenerator ∧
      (rwMatrix dL dR L).offDiagPart.IsIrreducible ∧
      IsProbDist (rwRevDist (rwAsym dL dR) L) ∧
      rwRevDist (rwAsym dL dR) L ᵥ* rwMatrix dL dR L = 0 ∧
      rwAsym dL dR = 2 ∧
      rwTimeScale dL dR = 1 ∧
      0 < rwEigenval (rwTimeScale dL dR) (rwAsym dL dR) L 1 ∧
      rwRevDist (rwAsym dL dR) L ⟨0, by omega⟩ = 1 / 5 ∧
      rwTransitionProb (rwTimeScale dL dR) (rwAsym dL dR) L
        ⟨0, by omega⟩ ⟨0, by omega⟩ 0 = 1 := by
  have hdL : (0 : ℝ) < 1 / 2 := by norm_num
  have hdR : (0 : ℝ) < 2 := by norm_num
  have hasym : rwAsym (1 / 2) 2 = 2 := by
    rw [rwAsym_def, show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hts : rwTimeScale (1 / 2) 2 = 1 := by
    rw [rwTimeScale_def, show (2 : ℝ) * (1 / 2) = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨isMarkovGenerator_rwMatrix hdL.le hdR.le,
    isIrreducible_offDiagPart_rwMatrix (by omega) hdL hdR,
    isProbDist_rwRevDist (by omega) _,
    vecMul_rwMatrix_rwRevDist hdL hdR,
    hasym, hts, ?_, ?_, ?_⟩
  · rw [hasym, hts]
    exact rwEigenval_pos one_pos (by norm_num) (by omega) (by omega)
  · rw [hasym, rwRevDist_eq_of_ne_one (by norm_num) (by norm_num)]
    norm_num
  · rw [hasym, hts, rwTransitionProb_zero (by omega) one_pos (by norm_num)]
    simp

/-- Counterexample for `\label{condprobrw}` (ll. 1340–1341; see
`Papers/arxiv_2211_02844/README.md` `## Formalization Notes`): `w / ε_p` instead of
`w / (d_1 * ε_p)` gives `9 / 5 ≠ 1` at `L = 2, dL = 1/2, dR = 2, x = 0, y = 0, t = 0`. -/
theorem erratum_condprobrw_missing_inv_counterexample :
    ∃ (L : ℕ) (dL dR : ℝ) (x y : Fin L) (t : ℝ),
      2 ≤ L ∧ 0 < dL ∧ 0 < dR ∧ rwAsym dL dR = 2 ∧ rwTimeScale dL dR = 1 ∧
        (let d1 := rwAsym dL dR
         let w := rwTimeScale dL dR
         (d1 ^ 2 - 1) / (d1 ^ (2 * L) - 1) * d1 ^ (2 * y.val) +
           (2 / (L : ℝ)) * ∑ p ∈ Finset.Ico 1 L,
             d1 ^ ((y.val : ℤ) - x.val) * rwModePsi d1 L p x * rwModePsi d1 L p y *
               (w / rwEigenval w d1 L p) * Real.exp (-rwEigenval w d1 L p * t)) ≠
          NormedSpace.exp (t • rwMatrix dL dR L) x y := by
  have hasym : rwAsym (1 / 2) 2 = 2 := by
    rw [rwAsym_def, show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hts : rwTimeScale (1 / 2) 2 = 1 := by
    rw [rwTimeScale_def, show (2 : ℝ) * (1 / 2) = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨2, 1 / 2, 2, ⟨0, by omega⟩, ⟨0, by omega⟩, 0,
    le_rfl, by norm_num, by norm_num, hasym, hts, ?_⟩
  dsimp only
  rw [hasym, hts, zero_smul, NormedSpace.exp_zero, Matrix.one_apply_eq]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hpsi : rwModePsi 2 2 1 ⟨0, by omega⟩ = 2 := by
    rw [rwModePsi_apply]
    norm_num [mul_div_assoc]
  have heps : rwEigenval 1 2 2 1 = 5 / 2 := by
    rw [rwEigenval_def]
    norm_num [mul_div_assoc]
  rw [hIco, Finset.sum_singleton, hpsi, heps]
  norm_num

/-- Counterexample for `d_1 = 1` in `\label{condprobrw}` and `\label{invmeas1}` (ll. 1339, 1359;
see `Papers/arxiv_2211_02844/README.md` `## Formalization Notes`): `(d_1^2 - 1) / (d_1^(2L) - 1)
* d_1^(2y)` evaluates to `0 ≠ 1 / L` when `d_1 = 1` (`dL = dR > 0`). -/
theorem erratum_condprobrw_d1_one_counterexample :
    ∃ (L : ℕ) (dL dR : ℝ) (y : Fin L),
      2 ≤ L ∧ 0 < dL ∧ 0 < dR ∧ dL = dR ∧ rwAsym dL dR = 1 ∧
        (rwAsym dL dR ^ 2 - 1) / (rwAsym dL dR ^ (2 * L) - 1) *
            rwAsym dL dR ^ (2 * y.val) ≠
          rwRevDist (rwAsym dL dR) L y := by
  have hasym : rwAsym 1 1 = 1 := by simp [rwAsym_def]
  refine ⟨2, 1, 1, ⟨0, by omega⟩, le_rfl, one_pos, one_pos, rfl, hasym, ?_⟩
  rw [hasym, rwRevDist_one]
  norm_num
end WitnessesAndErrata
end Papers.arxiv_2211_02844
