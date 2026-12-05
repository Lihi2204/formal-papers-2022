module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moawwad El-Mikkawy, Abdelrahman Karawia, "A
   Breakdown Free Numerical Algorithm for Inverting General Tridiagonal Matrices",
   arXiv:2208.12843 (v1), https://arxiv.org/abs/2208.12843. Original paper copyright (c) 2022
   Moawwad El-Mikkawy, Abdelrahman Karawia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0
   Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12843.DeterminantAlgorithms
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Breakdown-Free Explicit Inversion of Nonsingular General Tridiagonal Matrices

This module formalizes Section 3 of Moawwad El-Mikkawy and Abdelrahman Karawia,
*A Breakdown Free Numerical Algorithm for Inverting General Tridiagonal Matrices*
(`arXiv:2208.12843v1`), in Lean with standard axioms:

1. **Fundamental minor and pivot identity (Lemma 1)**: `lemma1_minor_identity` proving
   `f_k g_{k+1} - d_k f_{k-1} g_{k+1} + f_{k-1} g_k = f_n` over any commutative ring `R`, and
   `lemma1_pivot_identity` proving `(c_k - d_k + e_k) f_{k-1} g_{k+1} = f_n` under guarded pivot
   nonvanishing over any field `K`.
2. **Breakdown-free explicit inverse formula (Theorem 2)**: `tridInvFormula b d a n` and the
   unconditional inverse theorem `tridMat_inv_eq_tridInvFormula` over any field `K` whenever
   `(tridMat b d a n).det ≠ 0`, proved directly from the three-term minor recurrences and
   Lemma 1 without requiring nonzero pivots.
3. **Huang–McColl pivot-ratio formulas and breakdown witness (Theorem 1)**:
   `tridMat_inv_eq_huang_prod` and `tridMat_inv_eq_huang_rec` under nonzero forward/backward
   pivots, plus the counterexample `theorem1_huang_breakdown_counterexample` on `section2MatA`
   where `c_2 = 0` causes breakdown.
4. **Kronecker-delta sum representation and Algorithm 3 (`HINVGTRI`)**: `tridInvKroneckerSum`
   (Eq. 19), equivalence with `tridInvFormula`, and `hinvgtriMatrix` / `hinvgtri` (`HINVGTRI`)
   with exact correctness and singularity detection proofs.
5. **Structural zeros, Hadamard product factorization, and centrosymmetry (Remarks 1–4)**:
   vanishing blocks from `a_k = 0`, `b_k = 0`, `f_k = 0`, or `g_k = 0`; symmetric Hadamard product
   factorization `B_n = R^{sym} ⊙ S` (`tridMat_inv_eq_hadamard_symm`) alongside a symmetry
   counterexample (`remark3_raw_hadamard_asymmetry_counterexample`) for the unsymmetrized formula
   `r_{ij} = f_{i-1} g_{j+1} / Δ`; and centrosymmetric minor duality (`Remark 4`).

## Main declarations

* `lemma1_minor_identity`, `lemma1_pivot_identity`,
  `forwardPivot_sub_diag_add_backwardPivot_ne_zero`,
  `lemma1_pivot_identity_breakdown_counterexample`
* `tridInvFormula`, `tridMat_mul_tridInvFormula`, `tridInvFormula_mul_tridMat`,
  `tridMat_inv_eq_tridInvFormula`
* `huangY`, `huangV`, `tridMat_inv_eq_huang_prod`, `tridMat_inv_eq_huang_rec`,
  `theorem1_huang_breakdown_counterexample`
* `tridInvKroneckerSum`, `tridInvKroneckerSum_eq_tridInvFormula`, `hinvgtriMatrix`, `hinvgtri`,
  `hinvgtri_eq_none_iff_det_eq_zero`, `hinvgtri_eq_some_inv`, `hinvgtriMatrix_eq_inv`
* `tridInvFormula_eq_zero_of_superdiag_eq_zero`, `tridInvFormula_eq_zero_of_subdiag_eq_zero`,
  `tridInvFormula_eq_zero_of_leadingMinor_eq_zero`,
  `tridInvFormula_eq_zero_of_trailingMinor_eq_zero`
* `tridInvHadamardRawR`, `tridInvHadamardR`, `tridInvHadamardS`,
  `tridInvFormula_eq_hadamard_symm`, `tridMat_inv_eq_hadamard_symm`,
  `remark3_raw_hadamard_asymmetry_counterexample`,
  `centrosymmetric_trailingMinor_rev_eq_leadingMinor`

## Source correspondence

* Section 3 (`mybibfile.tex`, lines 232–362):
  - Lemma 1, Eqs. (12)–(15) -> `lemma1_minor_identity`, `lemma1_pivot_identity`,
    `forwardPivot_sub_diag_add_backwardPivot_ne_zero`,
    `lemma1_pivot_identity_breakdown_counterexample`
  - Theorem 1, Eqs. (16)–(17) -> `huangY`, `huangV`, `tridMat_inv_eq_huang_prod`,
    `tridMat_inv_eq_huang_rec`, `theorem1_huang_breakdown_counterexample`
  - Theorem 2, Eq. (18) -> `tridInvFormula`, `tridMat_mul_tridInvFormula`,
    `tridInvFormula_mul_tridMat`, `tridMat_inv_eq_tridInvFormula`
  - Eq. (19) -> `tridInvKroneckerSum`, `tridInvKroneckerSum_eq_tridInvFormula`
  - Algorithm 3 (`HINVGTRI`) -> `hinvgtriMatrix`, `hinvgtri`,
    `hinvgtri_eq_none_iff_det_eq_zero`, `hinvgtri_eq_some_inv`, `hinvgtriMatrix_eq_inv`
  - Remark 1 -> `tridInvFormula_eq_zero_of_superdiag_eq_zero`,
    `tridInvFormula_eq_zero_of_subdiag_eq_zero`
  - Remark 2 -> `tridInvFormula_eq_zero_of_leadingMinor_eq_zero`,
    `tridInvFormula_eq_zero_of_trailingMinor_eq_zero`
  - Remark 3, Eqs. (20)–(23) -> `tridInvHadamardRawR`, `tridInvHadamardR`,
    `tridInvHadamardS`, `tridInvFormula_eq_hadamard_symm`, `tridMat_inv_eq_hadamard_symm`,
    `remark3_raw_hadamard_asymmetry_counterexample`
  - Remark 4 -> `centrosymmetric_trailingMinor_rev_eq_leadingMinor`
-/

@[expose] public section

namespace Papers.arxiv_2208_12843

open Finset Matrix
open scoped Matrix

/-! ### 1. Lemma 1: Fundamental principal-minor and pivot identity -/

section Lemma1

/-- **Lemma 1 (Eq. 12)**: over any commutative ring `R`, the leading and trailing principal
minors of `tridMat b d a n` satisfy
`f_k g_{k+1} - d_k f_{k-1} g_{k+1} + f_{k-1} g_k = f_n` for every `k : Fin n`. -/
theorem lemma1_minor_identity {R : Type*} [CommRing R] (b d a : ℕ → R) {n : ℕ} (k : Fin n) :
    leadingMinor b d a n k.succ * trailingMinor b d a n k.succ -
      d k * leadingMinor b d a n k.castSucc * trailingMinor b d a n k.succ +
      leadingMinor b d a n k.castSucc * trailingMinor b d a n k.castSucc =
      leadingMinor b d a n (Fin.last n) := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin n).castSucc = 0 := rfl
    have h1 : (⟨0, hm⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
    rw [h0, h1, leadingMinor_zero, leadingMinor_one b d a (by omega), trailingMinor_zero,
      leadingMinor_last]
    ring
  | succ r ih =>
    have hr : r < n := by omega
    have hprev := ih hr
    have hf := leadingMinor_add_two b d a (n := n) (k := r) (by omega)
    have hg := trailingMinor_rec b d a (n := n) (k := r) (by omega)
    have hs_prev : (⟨r, hr⟩ : Fin n).succ = ⟨r + 1, by omega⟩ := rfl
    have hc_prev : (⟨r, hr⟩ : Fin n).castSucc = ⟨r, by omega⟩ := rfl
    have hs_curr : (⟨r + 1, hm⟩ : Fin n).succ = ⟨r + 2, by omega⟩ := rfl
    have hc_curr : (⟨r + 1, hm⟩ : Fin n).castSucc = ⟨r + 1, by omega⟩ := rfl
    rw [hs_prev, hc_prev] at hprev
    rw [hs_curr, hc_curr]
    calc
      leadingMinor b d a n ⟨r + 2, by omega⟩ * trailingMinor b d a n ⟨r + 2, by omega⟩ -
          d (r + 1) * leadingMinor b d a n ⟨r + 1, by omega⟩ *
            trailingMinor b d a n ⟨r + 2, by omega⟩ +
          leadingMinor b d a n ⟨r + 1, by omega⟩ * trailingMinor b d a n ⟨r + 1, by omega⟩
        = (d (r + 1) * leadingMinor b d a n ⟨r + 1, by omega⟩ -
              a r * b r * leadingMinor b d a n ⟨r, by omega⟩) *
            trailingMinor b d a n ⟨r + 2, by omega⟩ -
          d (r + 1) * leadingMinor b d a n ⟨r + 1, by omega⟩ *
            trailingMinor b d a n ⟨r + 2, by omega⟩ +
          leadingMinor b d a n ⟨r + 1, by omega⟩ * trailingMinor b d a n ⟨r + 1, by omega⟩ := by
        rw [hf]
      _ = leadingMinor b d a n ⟨r + 1, by omega⟩ * trailingMinor b d a n ⟨r + 1, by omega⟩ -
          leadingMinor b d a n ⟨r, by omega⟩ *
            (a r * b r * trailingMinor b d a n ⟨r + 2, by omega⟩) := by ring
      _ = leadingMinor b d a n ⟨r + 1, by omega⟩ * trailingMinor b d a n ⟨r + 1, by omega⟩ -
          leadingMinor b d a n ⟨r, by omega⟩ *
            (d r * trailingMinor b d a n ⟨r + 1, by omega⟩ -
              trailingMinor b d a n ⟨r, by omega⟩) := by
        have hab : a r * b r * trailingMinor b d a n ⟨r + 2, by omega⟩ =
            d r * trailingMinor b d a n ⟨r + 1, by omega⟩ -
              trailingMinor b d a n ⟨r, by omega⟩ := by
          rw [hg]; ring
        rw [hab]
      _ = leadingMinor b d a n ⟨r + 1, by omega⟩ * trailingMinor b d a n ⟨r + 1, by omega⟩ -
          d r * leadingMinor b d a n ⟨r, by omega⟩ * trailingMinor b d a n ⟨r + 1, by omega⟩ +
          leadingMinor b d a n ⟨r, by omega⟩ * trailingMinor b d a n ⟨r, by omega⟩ := by ring
      _ = leadingMinor b d a n (Fin.last n) := hprev

/-- **Lemma 1 (Eq. 15)**: over any field `K`, when the preceding forward pivots `c_0, …, c_{k-1}`
and succeeding backward pivots `e_{k+1}, …, e_{n-1}` are nonzero,
`(c_k - d_k + e_k) f_{k-1} g_{k+1} = f_n`. -/
theorem lemma1_pivot_identity {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ} (k : Fin n)
    (hc : ∀ r < (k : ℕ), forwardPivot b d a r ≠ 0)
    (he : ∀ r, (k : ℕ) < r → r < n → backwardPivot b d a n r ≠ 0) :
    (forwardPivot b d a k - d k + backwardPivot b d a n k) *
      leadingMinor b d a n k.castSucc * trailingMinor b d a n k.succ =
      leadingMinor b d a n (Fin.last n) := by
  have hfc := leadingMinor_succ_eq_forwardPivot_mul b d a k hc
  have hge := trailingMinor_castSucc_eq_backwardPivot_mul b d a k he
  calc
    (forwardPivot b d a k - d k + backwardPivot b d a n k) *
        leadingMinor b d a n k.castSucc * trailingMinor b d a n k.succ
      = (forwardPivot b d a k * leadingMinor b d a n k.castSucc) *
          trailingMinor b d a n k.succ -
        d k * leadingMinor b d a n k.castSucc * trailingMinor b d a n k.succ +
        leadingMinor b d a n k.castSucc *
          (backwardPivot b d a n k * trailingMinor b d a n k.succ) := by ring
    _ = leadingMinor b d a n k.succ * trailingMinor b d a n k.succ -
        d k * leadingMinor b d a n k.castSucc * trailingMinor b d a n k.succ +
        leadingMinor b d a n k.castSucc * trailingMinor b d a n k.castSucc := by
      rw [← hfc, ← hge]
    _ = leadingMinor b d a n (Fin.last n) := lemma1_minor_identity b d a k

/-- Nonvanishing of `c_k - d_k + e_k` when `det(A_n) ≠ 0` and the preceding forward and
succeeding backward pivots are nonzero. -/
theorem forwardPivot_sub_diag_add_backwardPivot_ne_zero {K : Type*} [Field K] (b d a : ℕ → K)
    {n : ℕ} (hdet : (tridMat b d a n).det ≠ 0) (k : Fin n)
    (hc : ∀ r < (k : ℕ), forwardPivot b d a r ≠ 0)
    (he : ∀ r, (k : ℕ) < r → r < n → backwardPivot b d a n r ≠ 0) :
    forwardPivot b d a k - d k + backwardPivot b d a n k ≠ 0 := by
  intro h0
  have hid := lemma1_pivot_identity b d a k hc he
  rw [h0, zero_mul, zero_mul, leadingMinor_last] at hid
  exact hdet hid.symm

/-- **Breakdown counterexample for Lemma 1 (Eq. 15)**: on the nonsingular matrix `section2MatA`
(`det = -4 ≠ 0`), the second leading minor vanishes (`f_2 = 0`), so for every scalar `γ : ℚ`
assigned to the ill-defined third forward pivot `c_3`, `(γ - d_3 + e_3) f_2 g_4 = 0 ≠ -4 = f_3`.
-/
theorem lemma1_pivot_identity_breakdown_counterexample (γ : ℚ) :
    section2MatA.det = -4 ∧
      leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 ⟨2, by omega⟩ = 0 ∧
      (γ - section2SeqAD 2 + backwardPivot section2SeqAA section2SeqAD section2SeqAA 3 2) *
          leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 ⟨2, by omega⟩ *
          trailingMinor section2SeqAA section2SeqAD section2SeqAA 3 (Fin.last 3) = 0 ∧
      (γ - section2SeqAD 2 + backwardPivot section2SeqAA section2SeqAD section2SeqAA 3 2) *
          leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 ⟨2, by omega⟩ *
          trailingMinor section2SeqAA section2SeqAD section2SeqAA 3 (Fin.last 3) ≠
        leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 (Fin.last 3) := by
  obtain ⟨hdet, -, -, -, -, -⟩ := section2MatA_counterexample
  have hf2 : leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 ⟨2, by omega⟩ = 0 := by
    rw [leadingMinor_add_two _ _ _ (n := 3) (k := 0) (by omega),
      leadingMinor_one _ _ _ (by omega), show (⟨0, by omega⟩ : Fin 4) = 0 from rfl,
      leadingMinor_zero]
    norm_num [section2SeqAA_apply, section2SeqAD_apply]
  have hfn : leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 (Fin.last 3) = -4 := by
    rw [leadingMinor_last]; exact hdet
  refine ⟨hdet, hf2, ?_, ?_⟩
  · rw [hf2]; ring
  · rw [hf2, hfn]; norm_num

end Lemma1

/-! ### 2. Theorem 2: Breakdown-free explicit inverse of a tridiagonal matrix -/

section Theorem2

/-- Explicit inverse matrix `B_n = [α_{ij}]` of `tridMat b d a n` given by Theorem 2 (Eq. 18):
- `α_{ii} = f_{i-1} g_{i+1} / f_n`,
- `α_{ij} = (f_{i-1} g_{j+1} / f_n) ∏_{r=i}^{j-1} p_r` for `i < j`,
- `α_{ij} = (f_{j-1} g_{i+1} / f_n) ∏_{r=j}^{i-1} q_r` for `i > j`. -/
def tridInvFormula {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j : Fin n ↦
    let fn := leadingMinor b d a n (Fin.last n)
    if (i : ℕ) = j then
      leadingMinor b d a n i.castSucc * trailingMinor b d a n i.succ / fn
    else if (i : ℕ) < j then
      (leadingMinor b d a n i.castSucc * trailingMinor b d a n j.succ / fn) *
        ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag a r
    else
      (leadingMinor b d a n j.castSucc * trailingMinor b d a n i.succ / fn) *
        ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag b r

/-- Definitional equation for `tridInvFormula`. -/
theorem tridInvFormula_def {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ) :
    tridInvFormula b d a n =
      Matrix.of fun i j : Fin n ↦
        let fn := leadingMinor b d a n (Fin.last n)
        if (i : ℕ) = j then
          leadingMinor b d a n i.castSucc * trailingMinor b d a n i.succ / fn
        else if (i : ℕ) < j then
          (leadingMinor b d a n i.castSucc * trailingMinor b d a n j.succ / fn) *
            ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag a r
        else
          (leadingMinor b d a n j.castSucc * trailingMinor b d a n i.succ / fn) *
            ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag b r := rfl

/-- Diagonal entry of `tridInvFormula b d a n`. -/
@[simp, grind =]
theorem tridInvFormula_apply_diag {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ} (i : Fin n) :
    tridInvFormula b d a n i i =
      leadingMinor b d a n i.castSucc * trailingMinor b d a n i.succ /
        leadingMinor b d a n (Fin.last n) := by
  simp [tridInvFormula_def]

/-- Strictly upper-triangular entry (`(i : ℕ) < j`) of `tridInvFormula b d a n`. -/
theorem tridInvFormula_apply_lt {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ} {i j : Fin n}
    (hij : (i : ℕ) < j) :
    tridInvFormula b d a n i j =
      (leadingMinor b d a n i.castSucc * trailingMinor b d a n j.succ /
          leadingMinor b d a n (Fin.last n)) *
        ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag a r := by
  have hne : (i : ℕ) ≠ j := Nat.ne_of_lt hij
  simp only [tridInvFormula_def, Matrix.of_apply, hne, ↓reduceIte, hij]

/-- Strictly lower-triangular entry (`(j : ℕ) < i`) of `tridInvFormula b d a n`. -/
theorem tridInvFormula_apply_gt {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ} {i j : Fin n}
    (hji : (j : ℕ) < i) :
    tridInvFormula b d a n i j =
      (leadingMinor b d a n j.castSucc * trailingMinor b d a n i.succ /
          leadingMinor b d a n (Fin.last n)) *
        ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag b r := by
  have hne : (i : ℕ) ≠ j := Nat.ne_of_gt hji
  have hnotlt : ¬ (i : ℕ) < j := Nat.not_lt_of_gt hji
  simp only [tridInvFormula_def, Matrix.of_apply, hne, hnotlt, ↓reduceIte]

/-- Unified upper-triangular entry (`(i : ℕ) ≤ j`) of `tridInvFormula b d a n`. -/
theorem tridInvFormula_apply_le {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ} {i j : Fin n}
    (hij : (i : ℕ) ≤ j) :
    tridInvFormula b d a n i j =
      (leadingMinor b d a n i.castSucc * trailingMinor b d a n j.succ /
          leadingMinor b d a n (Fin.last n)) *
        ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag a r := by
  rcases Nat.eq_or_lt_of_le hij with heq | hlt
  · cases Fin.ext heq; simp
  · exact tridInvFormula_apply_lt b d a hlt

/-- Unified lower-triangular entry (`(j : ℕ) ≤ i`) of `tridInvFormula b d a n`. -/
theorem tridInvFormula_apply_ge {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ} {i j : Fin n}
    (hji : (j : ℕ) ≤ i) :
    tridInvFormula b d a n i j =
      (leadingMinor b d a n j.castSucc * trailingMinor b d a n i.succ /
          leadingMinor b d a n (Fin.last n)) *
        ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag b r := by
  rcases Nat.eq_or_lt_of_le hji with heq | hlt
  · cases Fin.ext heq; simp
  · exact tridInvFormula_apply_gt b d a hlt

private theorem leadingMinor_swap {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ)
    (i : Fin (n + 1)) : leadingMinor b d a n i = leadingMinor a d b n i := by
  rw [leadingMinor_eq_det_tridMat, leadingMinor_eq_det_tridMat, ← Matrix.det_transpose,
    tridMat_transpose]

private theorem trailingMinor_swap {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ)
    (i : Fin (n + 1)) : trailingMinor b d a n i = trailingMinor a d b n i := by
  rw [trailingMinor_eq_det_shifted_tridMat, trailingMinor_eq_det_shifted_tridMat,
    ← Matrix.det_transpose, tridMat_transpose]

/-- Transposing `tridInvFormula b d a n` swaps `b` and `a`. -/
@[simp, grind =]
theorem tridInvFormula_transpose {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ) :
    (tridInvFormula b d a n)ᵀ = tridInvFormula a d b n := by
  ext i j
  rw [transpose_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | heq | hji
  · rw [tridInvFormula_apply_gt b d a hij, tridInvFormula_apply_lt a d b hij,
      leadingMinor_swap b d a, trailingMinor_swap a d b, leadingMinor_swap b d a]
    simp only [negSubdiag_apply, negSuperdiag_apply]
  · cases Fin.ext heq
    simp [leadingMinor_swap, trailingMinor_swap]
  · rw [tridInvFormula_apply_lt b d a hji, tridInvFormula_apply_gt a d b hji,
      leadingMinor_swap b d a, trailingMinor_swap a d b, leadingMinor_swap b d a]
    simp only [negSubdiag_apply, negSuperdiag_apply]

private def tridInvNum {K : Type*} [CommRing K] (b d a : ℕ → K) {n : ℕ} (i j : Fin n) : K :=
  if (i : ℕ) ≤ j then
    leadingMinor b d a n i.castSucc * trailingMinor b d a n j.succ *
      ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), (-a r)
  else
    leadingMinor b d a n j.castSucc * trailingMinor b d a n i.succ *
      ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), (-b r)

private theorem tridInvNum_of_le {K : Type*} [CommRing K] (b d a : ℕ → K) {n : ℕ} {i j : Fin n}
    (hij : (i : ℕ) ≤ j) :
    tridInvNum b d a i j =
      leadingMinor b d a n i.castSucc * trailingMinor b d a n j.succ *
        ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), (-a r) := by
  simp [tridInvNum, hij]

private theorem tridInvNum_of_ge {K : Type*} [CommRing K] (b d a : ℕ → K) {n : ℕ} {i j : Fin n}
    (hji : (j : ℕ) ≤ i) :
    tridInvNum b d a i j =
      leadingMinor b d a n j.castSucc * trailingMinor b d a n i.succ *
        ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), (-b r) := by
  rcases Nat.eq_or_lt_of_le hji with heq | hlt
  · cases Fin.ext heq; simp [tridInvNum]
  · have hnot : ¬ (i : ℕ) ≤ j := Nat.not_le_of_gt hlt
    simp [tridInvNum, hnot]

private theorem tridInvFormula_apply_eq_div {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (i j : Fin n) :
    tridInvFormula b d a n i j = tridInvNum b d a i j / leadingMinor b d a n (Fin.last n) := by
  rcases le_total (i : ℕ) (j : ℕ) with hij | hji
  · rw [tridInvFormula_apply_le b d a hij, tridInvNum_of_le b d a hij, div_mul_eq_mul_div]
    rfl
  · rw [tridInvFormula_apply_ge b d a hji, tridInvNum_of_ge b d a hji, div_mul_eq_mul_div]
    rfl

private theorem tridMat_row_sum {R : Type*} [CommRing R] (b d a : ℕ → R) {n : ℕ} (i : Fin n)
    (v : Fin n → R) :
    (∑ k : Fin n, tridMat b d a n i k * v k) =
      (if h : 0 < (i : ℕ) then b ((i : ℕ) - 1) * v ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        d i * v i +
        (if h : (i : ℕ) + 1 < n then a i * v ⟨(i : ℕ) + 1, h⟩ else 0) := by
  have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
  rw [← Finset.add_sum_erase Finset.univ _ hi_mem]
  have hdiag : tridMat b d a n i i * v i = d i * v i := by simp [tridMat_apply]
  rw [hdiag]
  by_cases h0 : 0 < (i : ℕ) <;> by_cases hn : (i : ℕ) + 1 < n
  · let ip : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    let inext : Fin n := ⟨(i : ℕ) + 1, hn⟩
    have hip_ne : ip ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [ip] at this; omega
    have hin_ne : inext ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [inext] at this; omega
    have hin_ne_ip : inext ≠ ip := fun h ↦ by
      have := congrArg Fin.val h; dsimp [inext, ip] at this; omega
    have hip_mem : ip ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hip_ne, Finset.mem_univ ip⟩
    have hin_mem : inext ∈ (Finset.univ.erase i).erase ip :=
      Finset.mem_erase.mpr ⟨hin_ne_ip, Finset.mem_erase.mpr ⟨hin_ne, Finset.mem_univ inext⟩⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hip_mem,
      ← Finset.add_sum_erase ((Finset.univ.erase i).erase ip) _ hin_mem]
    have hrest :
        ∑ k ∈ ((Finset.univ.erase i).erase ip).erase inext, tridMat b d a n i k * v k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have h1 : k ≠ inext := (Finset.mem_erase.mp hk).1
        have h2 : k ≠ ip := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have h3 : k ≠ i :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
        have hval1 : (i : ℕ) ≠ (k : ℕ) := fun h ↦ h3 (Fin.ext h.symm)
        have hval2 : (i : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ h1 (Fin.ext h.symm)
        have hval3 : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ h2 (Fin.ext (by dsimp [ip]; omega))
        simp [tridMat_apply, hval1, hval2, hval3]
    have hp_val : tridMat b d a n i ip = b ((i : ℕ) - 1) := by
      rw [tridMat_apply]; dsimp [ip]
      split_ifs with h1 h2 h3
      · exfalso; omega
      · exfalso; omega
      · rfl
      · exfalso; omega
    have hn_val : tridMat b d a n i inext = a i := by
      rw [tridMat_apply]; dsimp [inext]
      simp
    simp only [h0, hn, ↓reduceDIte, hrest, add_zero, hp_val, hn_val]
    change d i * v i + (b ((i : ℕ) - 1) * v ip + a i * v inext) =
      b ((i : ℕ) - 1) * v ip + d i * v i + a i * v inext
    ring
  · let ip : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hip_ne : ip ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [ip] at this; omega
    have hip_mem : ip ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hip_ne, Finset.mem_univ ip⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hip_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase ip, tridMat b d a n i k * v k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have h2 : k ≠ ip := (Finset.mem_erase.mp hk).1
        have h3 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hval1 : (i : ℕ) ≠ (k : ℕ) := fun h ↦ h3 (Fin.ext h.symm)
        have hval2 : (i : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hn (h ▸ k.isLt)
        have hval3 : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ h2 (Fin.ext (by dsimp [ip]; omega))
        simp [tridMat_apply, hval1, hval2, hval3]
    have hp_val : tridMat b d a n i ip = b ((i : ℕ) - 1) := by
      rw [tridMat_apply]; dsimp [ip]
      split_ifs with h1 h2 h3
      · exfalso; omega
      · exfalso; omega
      · rfl
      · exfalso; omega
    simp only [h0, hn, ↓reduceDIte, hrest, add_zero, hp_val]
    change d i * v i + b ((i : ℕ) - 1) * v ip = b ((i : ℕ) - 1) * v ip + d i * v i
    ring
  · let inext : Fin n := ⟨(i : ℕ) + 1, hn⟩
    have hin_ne : inext ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [inext] at this; omega
    have hin_mem : inext ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hin_ne, Finset.mem_univ inext⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hin_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase inext, tridMat b d a n i k * v k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have h1 : k ≠ inext := (Finset.mem_erase.mp hk).1
        have h3 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hval1 : (i : ℕ) ≠ (k : ℕ) := fun h ↦ h3 (Fin.ext h.symm)
        have hval2 : (i : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ h1 (Fin.ext h.symm)
        have hval3 : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ h0 (by omega)
        simp [tridMat_apply, hval1, hval2, hval3]
    have hn_val : tridMat b d a n i inext = a i := by
      rw [tridMat_apply]; dsimp [inext]
      simp
    simp only [h0, hn, ↓reduceDIte, hrest, add_zero, hn_val]
    change d i * v i + a i * v inext = 0 + d i * v i + a i * v inext
    ring
  · have hrest : ∑ k ∈ Finset.univ.erase i, tridMat b d a n i k * v k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have h3 : k ≠ i := (Finset.mem_erase.mp hk).1
        have hval1 : (i : ℕ) ≠ (k : ℕ) := fun h ↦ h3 (Fin.ext h.symm)
        have hval2 : (i : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hn (h ▸ k.isLt)
        have hval3 : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ h0 (by omega)
        simp [tridMat_apply, hval1, hval2, hval3]
    simp only [h0, hn, ↓reduceDIte, hrest, add_zero, zero_add]

private theorem tridMat_mul_tridInvNum_lt {R : Type*} [CommRing R] (b d a : ℕ → R) {n : ℕ}
    {i j : Fin n} (hij : (i : ℕ) < j) :
    (∑ k : Fin n, tridMat b d a n i k * tridInvNum b d a k j) = 0 := by
  rw [tridMat_row_sum]
  have hn : (i : ℕ) + 1 < n := by have := j.isLt; omega
  simp only [hn, ↓reduceDIte]
  let P : R := ∏ r ∈ Finset.Ico ((i : ℕ) + 1) (j : ℕ), (-a r)
  have hprod_i : (∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), (-a r)) = (-a i) * P := by
    have hins : insert (i : ℕ) (Finset.Ico ((i : ℕ) + 1) (j : ℕ)) = Finset.Ico (i : ℕ) (j : ℕ) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [← hins, Finset.prod_insert (by simp)]
  have hnext : a i * tridInvNum b d a ⟨(i : ℕ) + 1, hn⟩ j =
      (-leadingMinor b d a n i.succ) * trailingMinor b d a n j.succ * ((-a i) * P) := by
    rw [tridInvNum_of_le b d a (by simp; omega)]
    change a i * (leadingMinor b d a n i.succ * trailingMinor b d a n j.succ * P) = _
    ring
  have hmid : d i * tridInvNum b d a i j =
      d i * leadingMinor b d a n i.castSucc * trailingMinor b d a n j.succ * ((-a i) * P) := by
    rw [tridInvNum_of_le b d a (Nat.le_of_lt hij), hprod_i]; ring
  by_cases h0 : 0 < (i : ℕ)
  · simp only [h0, ↓reduceDIte]
    have hprod_p : (∏ r ∈ Finset.Ico ((i : ℕ) - 1) (j : ℕ), (-a r)) =
        (-a ((i : ℕ) - 1)) * ((-a i) * P) := by
      have hins : insert ((i : ℕ) - 1) (Finset.Ico (i : ℕ) (j : ℕ)) =
          Finset.Ico ((i : ℕ) - 1) (j : ℕ) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [← hins, Finset.prod_insert (by simp; omega), hprod_i]
    have hp_term : b ((i : ℕ) - 1) * tridInvNum b d a ⟨(i : ℕ) - 1, by omega⟩ j =
        (-a ((i : ℕ) - 1) * b ((i : ℕ) - 1) *
          leadingMinor b d a n ⟨(i : ℕ) - 1, by omega⟩) *
          trailingMinor b d a n j.succ * ((-a i) * P) := by
      rw [tridInvNum_of_le b d a (by simp; omega)]
      change b ((i : ℕ) - 1) * (leadingMinor b d a n ⟨(i : ℕ) - 1, by omega⟩ *
        trailingMinor b d a n j.succ * ∏ r ∈ Finset.Ico ((i : ℕ) - 1) (j : ℕ), (-a r)) = _
      rw [hprod_p]; ring
    have hf := leadingMinor_add_two b d a (n := n) (k := (i : ℕ) - 1) (by omega)
    have hf_eq : leadingMinor b d a n i.succ =
        d i * leadingMinor b d a n i.castSucc -
          a ((i : ℕ) - 1) * b ((i : ℕ) - 1) * leadingMinor b d a n ⟨(i : ℕ) - 1, by omega⟩ := by
      have hi1 : (⟨(i : ℕ) - 1 + 2, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext (by simp; omega)
      have hi0 : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin (n + 1)) = i.castSucc :=
        Fin.ext (by simp; omega)
      have hid : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
      rw [hi1, hi0, hid] at hf; exact hf
    rw [hp_term, hmid, hnext, hf_eq]; ring
  · simp only [h0, ↓reduceDIte]
    have hi_val : (i : ℕ) = 0 := by omega
    have h1 : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi_val])
    have h0' : i.castSucc = 0 := Fin.ext (by simp [hi_val])
    rw [hmid, hnext, h1, h0', leadingMinor_one b d a (by omega), leadingMinor_zero, hi_val]
    ring

private theorem tridMat_mul_tridInvNum_gt {R : Type*} [CommRing R] (b d a : ℕ → R) {n : ℕ}
    {i j : Fin n} (hji : (j : ℕ) < i) :
    (∑ k : Fin n, tridMat b d a n i k * tridInvNum b d a k j) = 0 := by
  rw [tridMat_row_sum]
  have h0 : 0 < (i : ℕ) := by omega
  simp only [h0, ↓reduceDIte]
  let Q : R := ∏ r ∈ Finset.Ico (j : ℕ) ((i : ℕ) - 1), (-b r)
  have hprod_i : (∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), (-b r)) = (-b ((i : ℕ) - 1)) * Q := by
    have hins : insert ((i : ℕ) - 1) (Finset.Ico (j : ℕ) ((i : ℕ) - 1)) =
        Finset.Ico (j : ℕ) (i : ℕ) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [← hins, Finset.prod_insert (by simp)]
  have hprev : b ((i : ℕ) - 1) * tridInvNum b d a ⟨(i : ℕ) - 1, by omega⟩ j =
      (-leadingMinor b d a n j.castSucc) * trailingMinor b d a n i.castSucc *
        ((-b ((i : ℕ) - 1)) * Q) := by
    rw [tridInvNum_of_ge b d a (by simp; omega)]
    have hs : (⟨(i : ℕ) - 1, by omega⟩ : Fin n).succ = i.castSucc := Fin.ext (by simp; omega)
    change b ((i : ℕ) - 1) * (leadingMinor b d a n j.castSucc *
      trailingMinor b d a n (⟨(i : ℕ) - 1, by omega⟩ : Fin n).succ * Q) = _
    rw [hs]; ring
  have hmid : d i * tridInvNum b d a i j =
      leadingMinor b d a n j.castSucc * (d i * trailingMinor b d a n i.succ) *
        ((-b ((i : ℕ) - 1)) * Q) := by
    rw [tridInvNum_of_ge b d a (Nat.le_of_lt hji), hprod_i]; ring
  by_cases hn : (i : ℕ) + 1 < n
  · simp only [hn, ↓reduceDIte]
    have hprod_n : (∏ r ∈ Finset.Ico (j : ℕ) ((i : ℕ) + 1), (-b r)) =
        (-b i) * ((-b ((i : ℕ) - 1)) * Q) := by
      have hins : insert (i : ℕ) (Finset.Ico (j : ℕ) (i : ℕ)) =
          Finset.Ico (j : ℕ) ((i : ℕ) + 1) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [← hins, Finset.prod_insert (by simp), hprod_i]
    have hn_term : a i * tridInvNum b d a ⟨(i : ℕ) + 1, hn⟩ j =
        leadingMinor b d a n j.castSucc *
          (-a i * b i * trailingMinor b d a n ⟨(i : ℕ) + 2, by omega⟩) *
          ((-b ((i : ℕ) - 1)) * Q) := by
      rw [tridInvNum_of_ge b d a (by simp; omega)]
      have hs : (⟨(i : ℕ) + 1, hn⟩ : Fin n).succ = ⟨(i : ℕ) + 2, by omega⟩ := rfl
      change a i * (leadingMinor b d a n j.castSucc *
        trailingMinor b d a n (⟨(i : ℕ) + 1, hn⟩ : Fin n).succ *
        ∏ r ∈ Finset.Ico (j : ℕ) ((i : ℕ) + 1), (-b r)) = _
      rw [hs, hprod_n]; ring
    have hg := trailingMinor_rec b d a (n := n) (k := (i : ℕ)) (by omega)
    have hg_eq : trailingMinor b d a n i.castSucc =
        d i * trailingMinor b d a n i.succ -
          a i * b i * trailingMinor b d a n ⟨(i : ℕ) + 2, by omega⟩ := hg
    rw [hprev, hmid, hn_term, hg_eq]; ring
  · simp only [hn, ↓reduceDIte]
    have hin : (i : ℕ) = n - 1 := by have := i.isLt; omega
    have hcs : i.castSucc = ⟨n - 1, by omega⟩ := Fin.ext (by simp [hin])
    have hsu : i.succ = Fin.last n := Fin.ext (by simp; omega)
    rw [hprev, hmid, hcs, hsu, trailingMinor_pred_last b d a (by omega), trailingMinor_last, hin]
    ring

private theorem tridMat_mul_tridInvNum_diag {R : Type*} [CommRing R] (b d a : ℕ → R) {n : ℕ}
    (i : Fin n) :
    (∑ k : Fin n, tridMat b d a n i k * tridInvNum b d a k i) =
      leadingMinor b d a n (Fin.last n) := by
  rw [tridMat_row_sum]
  have hmid : d i * tridInvNum b d a i i =
      d i * leadingMinor b d a n i.castSucc * trailingMinor b d a n i.succ := by
    rw [tridInvNum_of_le b d a le_rfl]; simp [mul_assoc]
  by_cases h0 : 0 < (i : ℕ) <;> by_cases hn : (i : ℕ) + 1 < n
  · simp only [h0, hn, ↓reduceDIte]
    have hp : b ((i : ℕ) - 1) * tridInvNum b d a ⟨(i : ℕ) - 1, by omega⟩ i =
        -a ((i : ℕ) - 1) * b ((i : ℕ) - 1) *
          leadingMinor b d a n ⟨(i : ℕ) - 1, by omega⟩ * trailingMinor b d a n i.succ := by
      rw [tridInvNum_of_le b d a (by simp)]
      have hico : Finset.Ico ((i : ℕ) - 1) (i : ℕ) = {(i : ℕ) - 1} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      change b ((i : ℕ) - 1) * (leadingMinor b d a n ⟨(i : ℕ) - 1, by omega⟩ *
        trailingMinor b d a n i.succ * ∏ r ∈ Finset.Ico ((i : ℕ) - 1) (i : ℕ), (-a r)) = _
      rw [hico, Finset.prod_singleton]; ring
    have hn_term : a i * tridInvNum b d a ⟨(i : ℕ) + 1, hn⟩ i =
        -a i * b i * leadingMinor b d a n i.castSucc *
          trailingMinor b d a n ⟨(i : ℕ) + 2, by omega⟩ := by
      rw [tridInvNum_of_ge b d a (by simp)]
      have hs : (⟨(i : ℕ) + 1, hn⟩ : Fin n).succ = ⟨(i : ℕ) + 2, by omega⟩ := rfl
      have hico : Finset.Ico (i : ℕ) ((i : ℕ) + 1) = {(i : ℕ)} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      change a i * (leadingMinor b d a n i.castSucc *
        trailingMinor b d a n (⟨(i : ℕ) + 1, hn⟩ : Fin n).succ *
        ∏ r ∈ Finset.Ico (i : ℕ) ((i : ℕ) + 1), (-b r)) = _
      rw [hs, hico, Finset.prod_singleton]; ring
    have hf := leadingMinor_add_two b d a (n := n) (k := (i : ℕ) - 1) (by omega)
    have hf_eq : leadingMinor b d a n i.succ =
        d i * leadingMinor b d a n i.castSucc -
          a ((i : ℕ) - 1) * b ((i : ℕ) - 1) * leadingMinor b d a n ⟨(i : ℕ) - 1, by omega⟩ := by
      have hi1 : (⟨(i : ℕ) - 1 + 2, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext (by simp; omega)
      have hi0 : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin (n + 1)) = i.castSucc :=
        Fin.ext (by simp; omega)
      have hid : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
      rw [hi1, hi0, hid] at hf; exact hf
    have hg := trailingMinor_rec b d a (n := n) (k := (i : ℕ)) (by omega)
    have hg_eq : trailingMinor b d a n i.castSucc =
        d i * trailingMinor b d a n i.succ -
          a i * b i * trailingMinor b d a n ⟨(i : ℕ) + 2, by omega⟩ := hg
    have hcomb :
        -a ((i : ℕ) - 1) * b ((i : ℕ) - 1) *
            leadingMinor b d a n ⟨(i : ℕ) - 1, by omega⟩ * trailingMinor b d a n i.succ +
          d i * leadingMinor b d a n i.castSucc * trailingMinor b d a n i.succ +
          -a i * b i * leadingMinor b d a n i.castSucc *
            trailingMinor b d a n ⟨(i : ℕ) + 2, by omega⟩ =
          leadingMinor b d a n i.succ * trailingMinor b d a n i.succ -
            d i * leadingMinor b d a n i.castSucc * trailingMinor b d a n i.succ +
            leadingMinor b d a n i.castSucc * trailingMinor b d a n i.castSucc := by
      rw [hf_eq, hg_eq]; ring
    rw [hp, hmid, hn_term, hcomb, lemma1_minor_identity]
  · simp only [h0, hn, ↓reduceDIte]
    have hp : b ((i : ℕ) - 1) * tridInvNum b d a ⟨(i : ℕ) - 1, by omega⟩ i =
        -a ((i : ℕ) - 1) * b ((i : ℕ) - 1) *
          leadingMinor b d a n ⟨(i : ℕ) - 1, by omega⟩ * trailingMinor b d a n i.succ := by
      rw [tridInvNum_of_le b d a (by simp)]
      have hico : Finset.Ico ((i : ℕ) - 1) (i : ℕ) = {(i : ℕ) - 1} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      change b ((i : ℕ) - 1) * (leadingMinor b d a n ⟨(i : ℕ) - 1, by omega⟩ *
        trailingMinor b d a n i.succ * ∏ r ∈ Finset.Ico ((i : ℕ) - 1) (i : ℕ), (-a r)) = _
      rw [hico, Finset.prod_singleton]; ring
    have hf := leadingMinor_add_two b d a (n := n) (k := (i : ℕ) - 1) (by omega)
    have hsu : i.succ = Fin.last n := Fin.ext (by simp; omega)
    have hi0 : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext (by simp; omega)
    have hi1 : (⟨(i : ℕ) - 1 + 2, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
    have hid : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
    rw [hi1, hi0, hid] at hf
    rw [hp, hmid, add_zero, hsu, trailingMinor_last, hf]
    ring
  · simp only [h0, hn, ↓reduceDIte]
    have hi_val : (i : ℕ) = 0 := by omega
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by omega)
    have hn1 : 1 < n := by omega
    have hi0 : i = ⟨0, hn0⟩ := Fin.ext hi_val
    subst hi0
    have hn_term : a 0 * tridInvNum b d a ⟨1, hn1⟩ ⟨0, hn0⟩ =
        -a 0 * b 0 * trailingMinor b d a n ⟨2, by omega⟩ := by
      rw [tridInvNum_of_ge b d a (by simp)]
      have hico : Finset.Ico 0 1 = {0} := by ext x; simp
      have hs : (⟨1, hn1⟩ : Fin n).succ = ⟨2, by omega⟩ := rfl
      have hc : (⟨0, hn0⟩ : Fin n).castSucc = 0 := rfl
      change a 0 * (leadingMinor b d a n (⟨0, hn0⟩ : Fin n).castSucc *
        trailingMinor b d a n (⟨1, hn1⟩ : Fin n).succ * ∏ r ∈ Finset.Ico 0 1, (-b r)) = _
      rw [hc, hs, hico, Finset.prod_singleton, leadingMinor_zero]; ring
    have hg := trailingMinor_rec b d a (n := n) (k := 0) (by omega)
    have hc : (⟨0, hn0⟩ : Fin n).castSucc = 0 := rfl
    have hs : (⟨0, hn0⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
    have hz : (0 : Fin (n + 1)) = ⟨0, by omega⟩ := rfl
    rw [zero_add, hmid, hn_term, hc, hs, leadingMinor_zero, leadingMinor_last,
      ← trailingMinor_zero, hz]
    simp only [mul_one] at hg ⊢
    rw [hg]; ring
  · simp only [h0, hn, ↓reduceDIte]
    have hi_val : (i : ℕ) = 0 := by omega
    have hn1 : n = 1 := by omega
    subst hn1
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hi_val
    have hc : (⟨0, Nat.zero_lt_one⟩ : Fin 1).castSucc = 0 := rfl
    have hs : (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ = Fin.last 1 := rfl
    rw [hmid, hi0, zero_add, add_zero, hc, hs, leadingMinor_zero, trailingMinor_last,
      leadingMinor_last, tridMat_def, Matrix.det_tridiagonalMatrix_one]
    simp

/-- **Theorem 2 (Right-inverse identity)**: over any field `K`, if `(tridMat b d a n).det ≠ 0`,
then `tridMat b d a n * tridInvFormula b d a n = 1` unconditionally without pivot assumptions. -/
theorem tridMat_mul_tridInvFormula {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (hdet : (tridMat b d a n).det ≠ 0) :
    tridMat b d a n * tridInvFormula b d a n = 1 := by
  have hfn : leadingMinor b d a n (Fin.last n) ≠ 0 := by rwa [leadingMinor_last]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ k : Fin n, tridMat b d a n i k * tridInvFormula b d a n k j) =
      (∑ k : Fin n, tridMat b d a n i k * tridInvNum b d a k j) /
        leadingMinor b d a n (Fin.last n) := by
    simp only [tridInvFormula_apply_eq_div, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  rw [hsum]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | heq | hji
  · have hne : i ≠ j := fun h ↦ by omega
    rw [tridMat_mul_tridInvNum_lt b d a hij, zero_div]
    simp only [hne, ↓reduceIte]
  · cases Fin.ext heq
    rw [tridMat_mul_tridInvNum_diag b d a i, div_self hfn]
    simp only [↓reduceIte]
  · have hne : i ≠ j := fun h ↦ by omega
    rw [tridMat_mul_tridInvNum_gt b d a hji, zero_div]
    simp only [hne, ↓reduceIte]

/-- **Theorem 2 (Left-inverse identity)**: over any field `K`, if `(tridMat b d a n).det ≠ 0`,
then `tridInvFormula b d a n * tridMat b d a n = 1`. -/
theorem tridInvFormula_mul_tridMat {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (hdet : (tridMat b d a n).det ≠ 0) :
    tridInvFormula b d a n * tridMat b d a n = 1 :=
  mul_eq_one_comm.mp (tridMat_mul_tridInvFormula b d a hdet)

/-- **Theorem 2 (Main inverse theorem, Eq. 18)**: over any field `K`, whenever
`(tridMat b d a n).det ≠ 0`, the inverse of `tridMat b d a n` is unconditionally given by
`tridInvFormula b d a n`. -/
theorem tridMat_inv_eq_tridInvFormula {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (hdet : (tridMat b d a n).det ≠ 0) :
    (tridMat b d a n)⁻¹ = tridInvFormula b d a n :=
  Matrix.inv_eq_right_inv (tridMat_mul_tridInvFormula b d a hdet)

end Theorem2

/-! ### 3. Theorem 1: Huang–McColl pivot-ratio formulas and breakdown counterexample -/

section Theorem1

/-- Auxiliary ratio `y_i = a_i / c_i` in Huang–McColl's tridiagonal inversion recurrence. -/
def huangY {K : Type*} [Field K] (b d a : ℕ → K) (i : ℕ) : K :=
  a i / forwardPivot b d a i

/-- Auxiliary ratio `v_i = b_i / e_{i+1}` in Huang–McColl's tridiagonal inversion recurrence. -/
def huangV {K : Type*} [Field K] (b d a : ℕ → K) (n i : ℕ) : K :=
  b i / backwardPivot b d a n (i + 1)

/-- **Theorem 1 (Eq. 17)**: under nonzero forward and backward pivots, the inverse entries of
`tridMat b d a n` admit the pivot-product representation in terms of `c_i - d_i + e_i`,
`p_r / c_r`, and `q_r / e_{r+1}`. -/
theorem tridMat_inv_eq_huang_prod {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (hc : ∀ i < n, forwardPivot b d a i ≠ 0) (he : ∀ i < n, backwardPivot b d a n i ≠ 0)
    (i j : Fin n) :
    (tridMat b d a n)⁻¹ i j =
      if (i : ℕ) = j then
        (forwardPivot b d a i - d i + backwardPivot b d a n i)⁻¹
      else if (i : ℕ) < j then
        (∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag a r / forwardPivot b d a r) *
          (forwardPivot b d a j - d j + backwardPivot b d a n j)⁻¹
      else
        (∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag b r / backwardPivot b d a n (r + 1)) *
          (forwardPivot b d a j - d j + backwardPivot b d a n j)⁻¹ := by
  have hdet := det_tridMat_ne_zero_of_forwardPivot_ne_zero b d a hc
  rw [tridMat_inv_eq_tridInvFormula b d a hdet]
  have hdiag : ∀ k : Fin n,
      leadingMinor b d a n k.castSucc * trailingMinor b d a n k.succ /
        leadingMinor b d a n (Fin.last n) =
        (forwardPivot b d a k - d k + backwardPivot b d a n k)⁻¹ := fun k ↦ by
    have hlem := lemma1_pivot_identity b d a k (fun r hr ↦ hc r (by omega))
      (fun r hr1 hr2 ↦ he r hr2)
    have hfn : leadingMinor b d a n (Fin.last n) ≠ 0 := by rwa [leadingMinor_last]
    have hfg_ne : leadingMinor b d a n k.castSucc * trailingMinor b d a n k.succ ≠ 0 := by
      intro h0
      rw [← hlem, mul_assoc, h0, mul_zero] at hfn
      exact hfn rfl
    rw [← hlem, mul_assoc, div_mul_cancel_right₀ hfg_ne]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | heq | hji
  · have hne : (i : ℕ) ≠ j := Nat.ne_of_lt hij
    simp only [hne, hij, ↓reduceIte, tridInvFormula_apply_lt b d a hij, ← hdiag j]
    have hfi : leadingMinor b d a n i.castSucc ≠ 0 :=
      leadingMinor_ne_zero_of_forwardPivot_ne_zero b d a n i.castSucc fun r hr ↦ hc r (by omega)
    have hfj_eq : leadingMinor b d a n j.castSucc =
        leadingMinor b d a n i.castSucc *
          ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), forwardPivot b d a r := by
      rw [leadingMinor_eq_prod_forwardPivot b d a n j.castSucc fun r hr ↦ hc r (by omega),
        leadingMinor_eq_prod_forwardPivot b d a n i.castSucc fun r hr ↦ hc r (by omega)]
      simp only [Fin.val_castSucc]
      exact (Finset.prod_range_mul_prod_Ico _ (Nat.le_of_lt hij)).symm
    have hprod_c : ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), forwardPivot b d a r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ hc r (by have := Finset.mem_Ico.mp hr; omega)
    rw [Finset.prod_div_distrib, hfj_eq]
    field_simp [hfi, hprod_c]
  · cases Fin.ext heq
    rw [tridInvFormula_apply_diag, hdiag i]
    simp
  · have hne : (i : ℕ) ≠ j := Nat.ne_of_gt hji
    have hnotlt : ¬ (i : ℕ) < j := Nat.not_lt_of_gt hji
    simp only [hne, hnotlt, ↓reduceIte, tridInvFormula_apply_gt b d a hji, ← hdiag j]
    have hgi : trailingMinor b d a n i.succ ≠ 0 :=
      trailingMinor_ne_zero_of_backwardPivot_ne_zero b d a n i.succ fun r hr1 hr2 ↦ he r hr2
    have hgj_eq : trailingMinor b d a n j.succ =
        (∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), backwardPivot b d a n (r + 1)) *
          trailingMinor b d a n i.succ := by
      rw [trailingMinor_eq_prod_backwardPivot b d a n j.succ fun r hr1 hr2 ↦ he r hr2,
        trailingMinor_eq_prod_backwardPivot b d a n i.succ fun r hr1 hr2 ↦ he r hr2]
      simp only [Fin.val_succ]
      have hi_lt : (i : ℕ) + 1 ≤ n := i.isLt
      have hji_le : (j : ℕ) + 1 ≤ (i : ℕ) + 1 := by omega
      rw [← Finset.prod_Ico_consecutive (backwardPivot b d a n) hji_le hi_lt]
      congr 1
      symm
      refine Finset.prod_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
      · intro r hr
        have hr1 := (Finset.mem_Ico.mp hr).1
        have hr2 := (Finset.mem_Ico.mp hr).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro _ _ _ _ h; omega
      · intro s hs
        have hs1 := (Finset.mem_Ico.mp hs).1
        have hs2 := (Finset.mem_Ico.mp hs).2
        exact ⟨s - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hprod_e : ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), backwardPivot b d a n (r + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ he (r + 1) (by have := Finset.mem_Ico.mp hr; omega)
    rw [Finset.prod_div_distrib, hgj_eq]
    field_simp [hgi, hprod_e]

/-- **Theorem 1 (Eq. 16)**: under nonzero forward and backward pivots, the inverse entries of
`tridMat b d a n` satisfy the bidirectional Huang–McColl recurrence. -/
theorem tridMat_inv_eq_huang_rec {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (hc : ∀ i < n, forwardPivot b d a i ≠ 0) (he : ∀ i < n, backwardPivot b d a n i ≠ 0)
    (i j : Fin n) :
    (tridMat b d a n)⁻¹ i j =
      if (i : ℕ) = j then
        (forwardPivot b d a i - d i + backwardPivot b d a n i)⁻¹
      else if hlt : (i : ℕ) < j then
        -huangY b d a i * (tridMat b d a n)⁻¹ ⟨(i : ℕ) + 1, by omega⟩ j
      else
        -huangV b d a n ((i : ℕ) - 1) * (tridMat b d a n)⁻¹ ⟨(i : ℕ) - 1, by omega⟩ j := by
  have hj_lt := j.isLt
  have hi_lt := i.isLt
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | heq | hji
  · have hne : (i : ℕ) ≠ j := Nat.ne_of_lt hij
    simp only [hne, hij, ↓reduceDIte, ↓reduceIte]
    rw [tridMat_inv_eq_huang_prod b d a hc he i j,
      tridMat_inv_eq_huang_prod b d a hc he ⟨(i : ℕ) + 1, by omega⟩ j]
    simp only [hne, hij, ↓reduceIte]
    have hins : insert (i : ℕ) (Finset.Ico ((i : ℕ) + 1) (j : ℕ)) = Finset.Ico (i : ℕ) (j : ℕ) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [← hins, Finset.prod_insert (by simp), huangY, negSuperdiag_apply, neg_div]
    rcases lt_or_eq_of_le (show (i : ℕ) + 1 ≤ (j : ℕ) by omega) with hlt1 | heq1
    · have hne' : (i : ℕ) + 1 ≠ (j : ℕ) := Nat.ne_of_lt hlt1
      simp only [hne', hlt1, ↓reduceIte]; ring
    · simp only [heq1, ↓reduceIte, Finset.Ico_self, Finset.prod_empty, mul_one]
  · cases Fin.ext heq
    rw [tridMat_inv_eq_huang_prod b d a hc he i i]; simp
  · have hne : (i : ℕ) ≠ j := Nat.ne_of_gt hji
    have hnotlt : ¬ (i : ℕ) < j := Nat.not_lt_of_gt hji
    simp only [hne, hnotlt, ↓reduceDIte, ↓reduceIte]
    rw [tridMat_inv_eq_huang_prod b d a hc he i j,
      tridMat_inv_eq_huang_prod b d a hc he ⟨(i : ℕ) - 1, by omega⟩ j]
    simp only [hne, hnotlt, ↓reduceIte]
    have hins : insert ((i : ℕ) - 1) (Finset.Ico (j : ℕ) ((i : ℕ) - 1)) =
        Finset.Ico (j : ℕ) (i : ℕ) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hid : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
    rw [← hins, Finset.prod_insert (by simp), huangV, hid, negSubdiag_apply, neg_div]
    rcases lt_or_eq_of_le (show (j : ℕ) ≤ (i : ℕ) - 1 by omega) with hlt1 | heq1
    · have hne' : (i : ℕ) - 1 ≠ (j : ℕ) := Nat.ne_of_gt hlt1
      have hnotlt' : ¬ (i : ℕ) - 1 < (j : ℕ) := Nat.not_lt_of_gt hlt1
      simp only [hne', hnotlt', ↓reduceIte]; ring
    · simp only [← heq1, ↓reduceIte, Finset.Ico_self, Finset.prod_empty, mul_one]

/-- **Breakdown counterexample for Theorem 1 (Eq. 16)**: on the nonsingular matrix `section2MatA`
(`det = -4 ≠ 0`), the second forward pivot vanishes (`c_2 = forwardPivot ... 1 = 0`) and
`section2MatA⁻¹ 2 2 = 0`, so regardless of what scalar value `y₂ : ℚ` is assigned to the undefined
ratio `y_2 = a_2 / c_2`, the Eq. (16) recurrence yields `-y₂ * α_{3,3} = 0 ≠ 1/2 = α_{2,3}`. -/
theorem theorem1_huang_breakdown_counterexample (y₂ : ℚ) :
    section2MatA.det ≠ 0 ∧
      forwardPivot section2SeqAA section2SeqAD section2SeqAA 1 = 0 ∧
      section2MatA⁻¹ 2 2 = 0 ∧
      -y₂ * section2MatA⁻¹ 2 2 = 0 ∧
      section2MatA⁻¹ 1 2 = 1 / 2 ∧
      -y₂ * section2MatA⁻¹ 2 2 ≠ section2MatA⁻¹ 1 2 := by
  obtain ⟨hdet, -, -, hc1, -, -⟩ := section2MatA_counterexample
  have hdet_ne : section2MatA.det ≠ 0 := by rw [hdet]; norm_num
  have hf2 : leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 ⟨2, by omega⟩ = 0 := by
    rw [leadingMinor_add_two _ _ _ (n := 3) (k := 0) (by omega),
      leadingMinor_one _ _ _ (by omega), show (⟨0, by omega⟩ : Fin 4) = 0 from rfl,
      leadingMinor_zero]
    norm_num [section2SeqAA_apply, section2SeqAD_apply]
  have hinv22 : section2MatA⁻¹ 2 2 = 0 := by
    rw [section2MatA_def,
      tridMat_inv_eq_tridInvFormula _ _ _ (by simpa [section2MatA_def] using hdet_ne),
      tridInvFormula_apply_diag]
    have hcs : ((2 : Fin 3)).castSucc = ⟨2, by omega⟩ := rfl
    rw [hcs, hf2]; ring
  have hinv12 : section2MatA⁻¹ 1 2 = 1 / 2 := by
    rw [section2MatA_def,
      tridMat_inv_eq_tridInvFormula _ _ _ (by simpa [section2MatA_def] using hdet_ne),
      tridInvFormula_apply_lt _ _ _ (by decide : ((1 : Fin 3) : ℕ) < (2 : Fin 3))]
    have hf1 : leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 ⟨1, by omega⟩ = 1 := by
      rw [leadingMinor_one _ _ _ (by omega)]; rfl
    have hg3 : trailingMinor section2SeqAA section2SeqAD section2SeqAA 3 ⟨3, by omega⟩ = 1 :=
      trailingMinor_last _ _ _ 3
    have hfn : leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 (Fin.last 3) = -4 := by
      rw [leadingMinor_last]; exact hdet
    have hico : Finset.Ico 1 2 = {1} := by ext x; simp
    change (leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 ⟨1, by omega⟩ *
      trailingMinor section2SeqAA section2SeqAD section2SeqAA 3 ⟨3, by omega⟩ /
      leadingMinor section2SeqAA section2SeqAD section2SeqAA 3 (Fin.last 3)) *
      ∏ r ∈ Finset.Ico 1 2, negSuperdiag section2SeqAA r = 1 / 2
    rw [hf1, hg3, hfn, hico, Finset.prod_singleton]
    norm_num [negSuperdiag_apply, section2SeqAA_apply]
  refine ⟨hdet_ne, hc1, hinv22, ?_, hinv12, ?_⟩
  · rw [hinv22]; ring
  · rw [hinv22, hinv12]; norm_num

end Theorem1

/-! ### 4. Kronecker-delta sum formula (Eq. 19) and Algorithm 3 (`HINVGTRI`) -/

section KroneckerAndAlgorithm3

/-- Kronecker-delta sum expression (Eq. 19) for the `(i, j)`-entry of `A_n⁻¹`:
`[g_{j+1} ∑_{k < j} δ_{ik} f_k ∏_{r=k}^{j-1} p_r + δ_{ij} f_j g_{j+1} +
  f_j ∑_{k > j} δ_{ik} g_{k+1} ∏_{r=j}^{k-1} q_r] / f_n`. -/
def tridInvKroneckerSum {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ} (i j : Fin n) : K :=
  let fn := leadingMinor b d a n (Fin.last n)
  (trailingMinor b d a n j.succ *
      (∑ k ∈ Finset.Ico 0 (j : ℕ),
        (if (i : ℕ) = k then (1 : K) else 0) *
          leadingMinor b d a n ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩ *
          ∏ r ∈ Finset.Ico k (j : ℕ), negSuperdiag a r) +
    (if i = j then (1 : K) else 0) *
      leadingMinor b d a n j.castSucc * trailingMinor b d a n j.succ +
    leadingMinor b d a n j.castSucc *
      (∑ k ∈ Finset.Ico ((j : ℕ) + 1) n,
        (if (i : ℕ) = k then (1 : K) else 0) *
          trailingMinor b d a n ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right (k + 1) n)⟩ *
          ∏ r ∈ Finset.Ico (j : ℕ) k, negSubdiag b r)) / fn

/-- Equivalence between the Kronecker-delta sum formula (Eq. 19) and Theorem 2 (Eq. 18). -/
theorem tridInvKroneckerSum_eq_tridInvFormula {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (i j : Fin n) :
    tridInvKroneckerSum b d a i j = tridInvFormula b d a n i j := by
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | heq | hji
  · have hne : i ≠ j := fun h ↦ by omega
    have hsum1 :
        (∑ k ∈ Finset.Ico 0 (j : ℕ),
          (if (i : ℕ) = k then (1 : K) else 0) *
            leadingMinor b d a n ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩ *
            ∏ r ∈ Finset.Ico k (j : ℕ), negSuperdiag a r) =
          leadingMinor b d a n i.castSucc *
            ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag a r := by
      rw [Finset.sum_eq_single (i : ℕ)]
      · have hmin : (⟨min (i : ℕ) n, Nat.lt_succ_of_le (Nat.min_le_right (i : ℕ) n)⟩ :
            Fin (n + 1)) = i.castSucc := Fin.ext (Nat.min_eq_left (Nat.le_of_lt i.isLt))
        simp only [↓reduceIte, one_mul, hmin]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hmem; exact False.elim (hmem (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hij⟩))
    have hsum2 :
        (∑ k ∈ Finset.Ico ((j : ℕ) + 1) n,
          (if (i : ℕ) = k then (1 : K) else 0) *
            trailingMinor b d a n ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right (k + 1) n)⟩ *
            ∏ r ∈ Finset.Ico (j : ℕ) k, negSubdiag b r) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_Ico.mp hk).1
        have hne' : (i : ℕ) ≠ k := by omega
        simp [hne']
    rw [tridInvKroneckerSum, tridInvFormula_apply_lt b d a hij, hsum1, hsum2]
    simp only [hne, ↓reduceIte]; ring
  · cases Fin.ext heq
    have hsum1 :
        (∑ k ∈ Finset.Ico 0 (i : ℕ),
          (if (i : ℕ) = k then (1 : K) else 0) *
            leadingMinor b d a n ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩ *
            ∏ r ∈ Finset.Ico k (i : ℕ), negSuperdiag a r) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_Ico.mp hk).2
        have hne' : (i : ℕ) ≠ k := by omega
        simp [hne']
    have hsum2 :
        (∑ k ∈ Finset.Ico ((i : ℕ) + 1) n,
          (if (i : ℕ) = k then (1 : K) else 0) *
            trailingMinor b d a n ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right (k + 1) n)⟩ *
            ∏ r ∈ Finset.Ico (i : ℕ) k, negSubdiag b r) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_Ico.mp hk).1
        have hne' : (i : ℕ) ≠ k := by omega
        simp [hne']
    rw [tridInvKroneckerSum, tridInvFormula_apply_diag, hsum1, hsum2]
    simp only [↓reduceIte]; ring
  · have hne : i ≠ j := fun h ↦ by omega
    have hsum1 :
        (∑ k ∈ Finset.Ico 0 (j : ℕ),
          (if (i : ℕ) = k then (1 : K) else 0) *
            leadingMinor b d a n ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩ *
            ∏ r ∈ Finset.Ico k (j : ℕ), negSuperdiag a r) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_Ico.mp hk).2
        have hne' : (i : ℕ) ≠ k := by omega
        simp [hne']
    have hsum2 :
        (∑ k ∈ Finset.Ico ((j : ℕ) + 1) n,
          (if (i : ℕ) = k then (1 : K) else 0) *
            trailingMinor b d a n ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right (k + 1) n)⟩ *
            ∏ r ∈ Finset.Ico (j : ℕ) k, negSubdiag b r) =
          trailingMinor b d a n i.succ *
            ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag b r := by
      rw [Finset.sum_eq_single (i : ℕ)]
      · have hmin : (⟨min ((i : ℕ) + 1) n,
            Nat.lt_succ_of_le (Nat.min_le_right ((i : ℕ) + 1) n)⟩ : Fin (n + 1)) = i.succ :=
          Fin.ext (Nat.min_eq_left i.isLt)
        simp only [↓reduceIte, one_mul, hmin]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hmem
        exact False.elim (hmem (Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt hji, i.isLt⟩))
    rw [tridInvKroneckerSum, tridInvFormula_apply_gt b d a hji, hsum1, hsum2]
    simp only [hne, ↓reduceIte]; ring

/-- Matrix assembly in Step 3 of **Algorithm 3 (`HINVGTRI`)**, evaluating Eq. (18) from the
minor vectors `detgtriFVec b d a n` and `detgtriGVec b d a n`. -/
noncomputable def hinvgtriMatrix {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j : Fin n ↦
    let f := detgtriFVec b d a n
    let g := detgtriGVec b d a n
    let fn := detgtriF b d a n
    if (i : ℕ) = j then
      f i.castSucc * g i.succ / fn
    else if (i : ℕ) < j then
      (f i.castSucc * g j.succ / fn) *
        ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag a r
    else
      (f j.castSucc * g i.succ / fn) *
        ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag b r

/-- **Algorithm 3 (`HINVGTRI`)**: computes the leading and trailing minor vectors via `DETGTRIF`
and `DETGTRIG`, returns `none` when `f_n = 0` (singular matrix), and returns
`some (hinvgtriMatrix b d a n)` otherwise. -/
noncomputable def hinvgtri {K : Type*} [Field K] [DecidableEq K] (b d a : ℕ → K) (n : ℕ) :
    Option (Matrix (Fin n) (Fin n) K) :=
  if detgtriF b d a n = 0 then none else some (hinvgtriMatrix b d a n)

/-- `hinvgtriMatrix b d a n` agrees unconditionally with `tridInvFormula b d a n`. -/
@[simp, grind =]
theorem hinvgtriMatrix_eq_tridInvFormula {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ) :
    hinvgtriMatrix b d a n = tridInvFormula b d a n := by
  ext i j
  simp only [hinvgtriMatrix, tridInvFormula_def, Matrix.of_apply, detgtriFVec_eq_leadingMinor,
    detgtriGVec_eq_trailingMinor, detgtriF_def]

/-- `HINVGTRI` reports singularity (`none`) if and only if `(tridMat b d a n).det = 0`. -/
theorem hinvgtri_eq_none_iff_det_eq_zero {K : Type*} [Field K] [DecidableEq K] (b d a : ℕ → K)
    (n : ℕ) :
    hinvgtri b d a n = none ↔ (tridMat b d a n).det = 0 := by
  simp [hinvgtri, detgtriF_eq_det]

/-- When `(tridMat b d a n).det ≠ 0`, `HINVGTRI` returns `some (tridMat b d a n)⁻¹`. -/
theorem hinvgtri_eq_some_inv {K : Type*} [Field K] [DecidableEq K] (b d a : ℕ → K) {n : ℕ}
    (hdet : (tridMat b d a n).det ≠ 0) :
    hinvgtri b d a n = some (tridMat b d a n)⁻¹ := by
  simp [hinvgtri, detgtriF_eq_det, hdet, tridMat_inv_eq_tridInvFormula b d a hdet]

/-- `hinvgtriMatrix b d a n` equals `(tridMat b d a n)⁻¹` whenever `(tridMat b d a n).det ≠ 0`. -/
theorem hinvgtriMatrix_eq_inv {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (hdet : (tridMat b d a n).det ≠ 0) :
    hinvgtriMatrix b d a n = (tridMat b d a n)⁻¹ := by
  rw [hinvgtriMatrix_eq_tridInvFormula, tridMat_inv_eq_tridInvFormula b d a hdet]

end KroneckerAndAlgorithm3

/-! ### 5. Remarks 1–4: Zero blocks, Hadamard factorization, and centrosymmetry -/

section Remarks

/-- **Remark 1 (Superdiagonal zero)**: if `a_k = 0` (`k + 1 < n`), then `α_{ij} = 0` for all
`i ≤ k < j`. -/
theorem tridInvFormula_eq_zero_of_superdiag_eq_zero {K : Type*} [Field K] (b d a : ℕ → K) {n k : ℕ}
    (ha : a k = 0) {i j : Fin n} (hik : (i : ℕ) ≤ k) (hkj : k < (j : ℕ)) :
    tridInvFormula b d a n i j = 0 := by
  rw [tridInvFormula_apply_lt b d a (Nat.lt_of_le_of_lt hik hkj)]
  have hmem : k ∈ Finset.Ico (i : ℕ) (j : ℕ) := Finset.mem_Ico.mpr ⟨hik, hkj⟩
  have hprod : ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag a r = 0 :=
    Finset.prod_eq_zero hmem (by simp [negSuperdiag_apply, ha])
  rw [hprod, mul_zero]

/-- **Remark 1 (Subdiagonal zero)**: if `b_k = 0` (`k + 1 < n`), then `α_{ij} = 0` for all
`j ≤ k < i`. -/
theorem tridInvFormula_eq_zero_of_subdiag_eq_zero {K : Type*} [Field K] (b d a : ℕ → K) {n k : ℕ}
    (hb : b k = 0) {i j : Fin n} (hjk : (j : ℕ) ≤ k) (hki : k < (i : ℕ)) :
    tridInvFormula b d a n i j = 0 := by
  rw [tridInvFormula_apply_gt b d a (Nat.lt_of_le_of_lt hjk hki)]
  have hmem : k ∈ Finset.Ico (j : ℕ) (i : ℕ) := Finset.mem_Ico.mpr ⟨hjk, hki⟩
  have hprod : ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag b r = 0 :=
    Finset.prod_eq_zero hmem (by simp [negSubdiag_apply, hb])
  rw [hprod, mul_zero]

/-- **Remark 2 (Vanishing leading minor)**: if `f_k = 0` (`1 ≤ k < n`), then row and column
`k + 1` (0-indexed `k`) of `B_n` vanish from index `k + 1` onward: `α_{k, j} = α_{j, k} = 0`
for all `k ≤ j`. -/
theorem tridInvFormula_eq_zero_of_leadingMinor_eq_zero {K : Type*} [Field K] (b d a : ℕ → K)
    {n k : ℕ} (hk : k < n) (hf : leadingMinor b d a n ⟨k, by omega⟩ = 0) {j : Fin n}
    (hkj : k ≤ (j : ℕ)) :
    tridInvFormula b d a n ⟨k, hk⟩ j = 0 ∧ tridInvFormula b d a n j ⟨k, hk⟩ = 0 := by
  have hcs : (⟨k, hk⟩ : Fin n).castSucc = ⟨k, by omega⟩ := rfl
  refine ⟨?_, ?_⟩
  · rw [tridInvFormula_apply_le b d a hkj, hcs, hf]
    simp
  · rw [tridInvFormula_apply_ge b d a hkj, hcs, hf]
    simp

/-- **Remark 2 (Vanishing trailing minor)**: if `g_{k+1} = 0` (`1 ≤ k < n`, corresponding to
1-indexed `g_{k+1}`), then row and column `k` (0-indexed `k - 1`) of `B_n` vanish up to index
`k - 1`: `α_{i, k-1} = α_{k-1, i} = 0` for all `i ≤ k - 1`. -/
theorem tridInvFormula_eq_zero_of_trailingMinor_eq_zero {K : Type*} [Field K] (b d a : ℕ → K)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hg : trailingMinor b d a n ⟨k, by omega⟩ = 0)
    {i : Fin n} (hik : (i : ℕ) ≤ k - 1) :
    tridInvFormula b d a n i ⟨k - 1, by omega⟩ = 0 ∧
      tridInvFormula b d a n ⟨k - 1, by omega⟩ i = 0 := by
  have hsu : (⟨k - 1, by omega⟩ : Fin n).succ = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
  refine ⟨?_, ?_⟩
  · rw [tridInvFormula_apply_le b d a hik, hsu, hg]
    simp
  · rw [tridInvFormula_apply_ge b d a hik, hsu, hg]
    simp

/-- Unsymmetrized matrix `R = [f_{i-1} g_{j+1} / Δ]` as literally written in Eq. (21). -/
def tridInvHadamardRawR {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j : Fin n ↦
    leadingMinor b d a n i.castSucc * trailingMinor b d a n j.succ / (tridMat b d a n).det

/-- Symmetrized matrix `R^{sym} = [f_{min(i, j)} g_{max(i, j) + 1} / Δ]` for Remark 3 (Eq. 21). -/
def tridInvHadamardR {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j : Fin n ↦
    leadingMinor b d a n (min i j).castSucc * trailingMinor b d a n (max i j).succ /
      (tridMat b d a n).det

/-- Entry formula for `tridInvHadamardR`. -/
@[simp, grind =]
theorem tridInvHadamardR_apply {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ} (i j : Fin n) :
    tridInvHadamardR b d a n i j =
      leadingMinor b d a n (min i j).castSucc * trailingMinor b d a n (max i j).succ /
        (tridMat b d a n).det := rfl

/-- Off-diagonal sign-product factor matrix `S = [s_{ij}]` in Remark 3 (Eq. 22). -/
def tridInvHadamardS {K : Type*} [CommRing K] (b a : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then 1
    else if (i : ℕ) < j then ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag a r
    else ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag b r

/-- Entry formula for `tridInvHadamardS`. -/
@[simp, grind =]
theorem tridInvHadamardS_apply {K : Type*} [CommRing K] (b a : ℕ → K) {n : ℕ} (i j : Fin n) :
    tridInvHadamardS b a n i j =
      if (i : ℕ) = j then 1
      else if (i : ℕ) < j then ∏ r ∈ Finset.Ico (i : ℕ) (j : ℕ), negSuperdiag a r
      else ∏ r ∈ Finset.Ico (j : ℕ) (i : ℕ), negSubdiag b r := rfl

/-- The symmetrized Hadamard factor `tridInvHadamardR b d a n` is symmetric (`r_{ij} = r_{ji}`). -/
@[simp]
theorem isSymm_tridInvHadamardR {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ) :
    (tridInvHadamardR b d a n).IsSymm := by
  ext i j
  simp [tridInvHadamardR, min_comm, max_comm]

/-- **Remark 3 (Eqs. 20–23)**: `tridInvFormula b d a n` equals the Hadamard product
`tridInvHadamardR b d a n ⊙ tridInvHadamardS b a n`. -/
theorem tridInvFormula_eq_hadamard_symm {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ) :
    tridInvFormula b d a n = tridInvHadamardR b d a n ⊙ tridInvHadamardS b a n := by
  ext i j
  rw [Matrix.hadamard_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | heq | hji
  · have hle : i ≤ j := Fin.le_of_lt hij
    have hne : (i : ℕ) ≠ j := Nat.ne_of_lt hij
    rw [tridInvFormula_apply_lt b d a hij, leadingMinor_last]
    simp only [tridInvHadamardR, tridInvHadamardS, Matrix.of_apply, min_eq_left hle,
      max_eq_right hle, hne, hij, ↓reduceIte]
  · cases Fin.ext heq
    rw [tridInvFormula_apply_diag, leadingMinor_last]
    simp [tridInvHadamardR, tridInvHadamardS]
  · have hle : j ≤ i := Fin.le_of_lt hji
    have hne : (i : ℕ) ≠ j := Nat.ne_of_gt hji
    have hnotlt : ¬ (i : ℕ) < j := Nat.not_lt_of_gt hji
    rw [tridInvFormula_apply_gt b d a hji, leadingMinor_last]
    simp only [tridInvHadamardR, tridInvHadamardS, Matrix.of_apply, min_eq_right hle,
      max_eq_left hle, hne, hnotlt, ↓reduceIte]

/-- **Remark 3 (Inverse Hadamard factorization)**: whenever `(tridMat b d a n).det ≠ 0`,
`(tridMat b d a n)⁻¹ = tridInvHadamardR b d a n ⊙ tridInvHadamardS b a n`. -/
theorem tridMat_inv_eq_hadamard_symm {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (hdet : (tridMat b d a n).det ≠ 0) :
    (tridMat b d a n)⁻¹ = tridInvHadamardR b d a n ⊙ tridInvHadamardS b a n := by
  rw [tridMat_inv_eq_tridInvFormula b d a hdet, tridInvFormula_eq_hadamard_symm]

/-- **Asymmetry counterexample for Eq. (21)**: on the `4 × 4` matrix of Example 3 (`Δ = 576`),
the unsymmetrized formula `tridInvHadamardRawR` has `R_{0,1} = 4/576 ≠ 900/576 = R_{1,0}`, and
`(tridInvHadamardRawR ⊙ tridInvHadamardS)_{1,0} = 225/16 ≠ 36/576 = (A⁻¹)_{1,0}`. -/
theorem remark3_raw_hadamard_asymmetry_counterexample :
    let b : ℕ → ℚ := fun i ↦ if i = 0 then -9 else if i = 1 then -4 else if i = 2 then -1 else 0
    let d : ℕ → ℚ := fun i ↦
      if i = 0 then 25 else if i = 1 then 13 else if i = 2 then 5 else if i = 3 then 1 else 0
    tridInvHadamardRawR b d b 4 0 1 = 4 / 576 ∧
      tridInvHadamardRawR b d b 4 1 0 = 900 / 576 ∧
      tridInvHadamardRawR b d b 4 0 1 ≠ tridInvHadamardRawR b d b 4 1 0 ∧
      (tridInvHadamardRawR b d b 4 ⊙ tridInvHadamardS b b 4) 1 0 ≠ (tridMat b d b 4)⁻¹ 1 0 := by
  intro b d
  have hdet : (tridMat b d b 4).det = 576 := by
    rw [tridMat_def, Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_add_two,
      Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_one,
      Matrix.det_tridiagonalMatrix_zero]
    norm_num [b, d]
  have hf0 : leadingMinor b d b 4 0 = 1 := leadingMinor_zero b d b 4
  have hf1 : leadingMinor b d b 4 1 = 25 := by
    rw [show (1 : Fin 5) = ⟨1, by omega⟩ from rfl, leadingMinor_one _ _ _ (by omega)]; rfl
  have hg1 : trailingMinor b d b 4 1 = 36 := by
    rw [trailingMinor_eq_det_shifted_tridMat, tridMat_def]
    simp only [Fin.val_one, Nat.reduceSub]
    rw [Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_add_two,
      Matrix.det_tridiagonalMatrix_one, Matrix.det_tridiagonalMatrix_zero]
    norm_num [b, d]
  have hg2 : trailingMinor b d b 4 2 = 4 := by
    rw [trailingMinor_eq_det_shifted_tridMat, tridMat_def]
    simp only [Fin.val_two, Nat.reduceSub]
    rw [Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_one,
      Matrix.det_tridiagonalMatrix_zero]
    norm_num [b, d]
  have hr01 : tridInvHadamardRawR b d b 4 0 1 = 4 / 576 := by
    change leadingMinor b d b 4 0 * trailingMinor b d b 4 2 / (tridMat b d b 4).det = 4 / 576
    rw [hf0, hg2, hdet]; norm_num
  have hr10 : tridInvHadamardRawR b d b 4 1 0 = 900 / 576 := by
    change leadingMinor b d b 4 1 * trailingMinor b d b 4 1 / (tridMat b d b 4).det = 900 / 576
    rw [hf1, hg1, hdet]; norm_num
  have hinv10 : (tridMat b d b 4)⁻¹ 1 0 = 36 / 576 := by
    rw [tridMat_inv_eq_tridInvFormula _ _ _ (by rw [hdet]; norm_num),
      tridInvFormula_apply_gt _ _ _ (by decide : ((0 : Fin 4) : ℕ) < (1 : Fin 4))]
    have hico : Finset.Ico 0 1 = {0} := by ext x; simp
    have hfn : leadingMinor b d b 4 (Fin.last 4) = 576 := by rw [leadingMinor_last]; exact hdet
    change (leadingMinor b d b 4 0 * trailingMinor b d b 4 2 / leadingMinor b d b 4 (Fin.last 4)) *
      ∏ r ∈ Finset.Ico 0 1, negSubdiag b r = 36 / 576
    rw [hf0, hg2, hfn, hico, Finset.prod_singleton]
    norm_num [negSubdiag_apply, b]
  have hhad10 : (tridInvHadamardRawR b d b 4 ⊙ tridInvHadamardS b b 4) 1 0 = 900 / 576 * 9 := by
    rw [Matrix.hadamard_apply, hr10]
    have hico : Finset.Ico 0 1 = {0} := by ext x; simp
    change 900 / 576 * ∏ r ∈ Finset.Ico 0 1, negSubdiag b r = 900 / 576 * 9
    rw [hico, Finset.prod_singleton]; norm_num [negSubdiag_apply, b]
  refine ⟨hr01, hr10, ?_, ?_⟩
  · rw [hr01, hr10]; norm_num
  · rw [hhad10, hinv10]; norm_num

/-- **Remark 4**: for any centrosymmetric tridiagonal matrix `tridMat b d a n`, the leading and
trailing principal minors satisfy `g_{n+1-i} = f_i` (`trailingMinor b d a n i.rev =
leadingMinor b d a n i`) for all `i : Fin (n + 1)`. -/
theorem centrosymmetric_trailingMinor_rev_eq_leadingMinor {R : Type*} [CommRing R]
    {b d a : ℕ → R} {n : ℕ} (hcs : (tridMat b d a n).IsCentrosymmetric) (i : Fin (n + 1)) :
    trailingMinor b d a n i.rev = leadingMinor b d a n i :=
  trailingMinor_rev_eq_leadingMinor_of_isCentrosymmetric hcs i

end Remarks

end Papers.arxiv_2208_12843
