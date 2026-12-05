module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu and Zibu Liu,
"Convergence of Oja's online principal component flow", arXiv:2202.11308 (v1),
https://arxiv.org/abs/2202.11308. Original paper copyright (c) 2022 Jian-Guo Liu and Zibu Liu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minor-Rank Permutation and Row-Elimination Representation

For an invertible real $n \times n$ matrix $\mathbf{Q}$, this module constructs the recursive
minor-rank column permutation $\sigma(\mathbf{Q}) \in S_n$ used to classify the stable manifolds
of Oja's online principal component flow, establishes the submatrix rank identity and the
row-elimination representation of each row up to its pivot column, characterizes triviality of
$\sigma(\mathbf{Q})$ via nonvanishing leading principal minors, and evaluates the invariants on
concrete $2 \times 2$, $3 \times 3$, and $4 \times 4$ benchmark matrices.

## Main declarations

- `minorPerm`: recursive minor-rank permutation $\sigma(\mathbf{Q}) \in S_n$ of an invertible
  matrix $\mathbf{Q} \in \mathbb{R}^{n \times n}$, together with characterization lemmas
  `minorPerm_zero_ne_zero`, `minorPerm_zero_eq_zero_of_lt`, `minorPerm_submatrix_det_ne_zero`,
  `minorPerm_cand_det_eq_zero_of_lt`, and `minorPerm_apply_eq_iff`.
- `ojaMinorExample3`, `isUnit_det_ojaMinorExample3`, `minorPerm_ojaMinorExample3`: $3 \times 3$
  benchmark matrix and its minor permutation $(0 \mapsto 1,\, 1 \mapsto 0,\, 2 \mapsto 2)$.
- `sortedMinorCols`, `minorInversionCount`, `minorPivotRatio`, `literalSortedMinorRatio`,
  `minorPivotRatio_eq_neg_one_pow_mul_literalSortedMinorRatio`, `minorPivotRatio_zero`,
  `minorPivotRatio_ne_zero`: sorted minor column tuples $\mathbf{i}_m$, inversion count
  $\mathrm{inv}_m$, signed pivot ratio $z_m$, and parity relation to the sorted-column minor ratio.
- `minorRowComb`, `eq_minorRowComb_iff`, `submatrix_row_eq_minorRowComb_add_minorPivotRatio`: unique
  row-combination vector $\mathbf{c}_m$ and row-elimination decomposition up to column
  $\sigma_m(\mathbf{Q})$.
- `swapOrthogonal2`, `swapOrthogonal2_mem_orthogonalGroup`,
  `literalSortedMinorRatio_swapOrthogonal2_one`, `minorPivotRatio_swapOrthogonal2_one`,
  `swapOrthogonal2_row_ne_minorRowComb_add_literalSortedMinorRatio`: $2 \times 2$ orthogonal swap
  matrix witnessing the column-inversion sign on $z_m$.
- `rank_submatrix_add_card_gt_minorPerm`: submatrix rank identity for leading rectangular blocks of
  $\mathbf{Q}$.
- `minorPerm_eq_refl_iff_leadingPrincipalMinor_det_ne_zero`: equivalence between
  $\sigma(\mathbf{Q}) = \mathrm{id}$ and nonvanishing of all leading principal minors.
- `ojaExampleQ1`, `ojaExampleQ1_mem_orthogonalGroup`, `minorPerm_ojaExampleQ1`,
  `minorPivotRatio_ojaExampleQ1_zero`, `minorPivotRatio_ojaExampleQ1_one`,
  `minorPivotRatio_ojaExampleQ1_two`, `minorPivotRatio_ojaExampleQ1_three`: $4 \times 4$ orthogonal
  example $\mathbf{Q}_1$, its minor permutation, and exact pivot ratios and signs.

## Source correspondence

Formalizes parts of Jian-Guo Liu and Zibu Liu, *Convergence of Oja's online principal component
flow*, `arXiv:2202.11308`:
- Section 5.2.2, equation `\eqref{def:sigma}` and display `(5.13)`: `minorPerm`,
  `ojaMinorExample3`, `minorPerm_ojaMinorExample3`.
- Section 5.2.2, Lemma 5.2 (, `\eqref{eq:rank}`) and Appendix Section 6.2.3:
  `rank_submatrix_add_card_gt_minorPerm`.
- Section 5.2.2, Lemma 5.3 (, `\eqref{def:i_m}`, `\eqref{eq:q_m}`,
  `(5.17)`, `\eqref{def:z_m}`) and Appendix Section 6.2.3: `sortedMinorCols`, `minorRowComb`,
  `minorPivotRatio`, `literalSortedMinorRatio`, `submatrix_row_eq_minorRowComb_add_minorPivotRatio`.
- Section 5.2.3, orthogonal example $\mathbf{Q}_1$: `ojaExampleQ1`,
  `ojaExampleQ1_mem_orthogonalGroup`, `minorPerm_ojaExampleQ1`, and
  `minorPivotRatio_ojaExampleQ1_*`.
- Section 5.3, leading principal minor condition `\eqref{eq:stablecondition}`:
  `minorPerm_eq_refl_iff_leadingPrincipalMinor_det_ne_zero`.

## Formalization Notes

- **Column-inversion parity sign in equation `(5.18)` (`\eqref{def:z_m}`) of `arXiv:2202.11308`**:
  In the proof of Lemma 5.3 (Appendix Section 6.2.3, `(6.37)`–`(6.38)`), $z_m$ sits in row $m$ at
  the sorted column position of $\sigma_m(\mathbf{Q})$ within $\mathbf{i}_m$ rather than in the
  last column, so Laplace expansion introduces the column-inversion parity factor
  $(-1)^{\mathrm{inv}_m}$ where
  $\mathrm{inv}_m = |\{1 \le k < m : \sigma_k(\mathbf{Q}) > \sigma_m(\mathbf{Q})\}|$. Equivalently,
  $z_m$ equals the ratio of consecutive minors ordered by $(\sigma_1(\mathbf{Q}), \dots,
  \sigma_m(\mathbf{Q}))$ (`minorPivotRatio`), which satisfies
  $z_m = (-1)^{\mathrm{inv}_m} \det(\mathbf{Q}[1..m; \mathbf{i}_m]) /
  \det(\mathbf{Q}[1..m-1; \mathbf{i}_{m-1}])$
  (`minorPivotRatio_eq_neg_one_pow_mul_literalSortedMinorRatio`). On the $2 \times 2$ orthogonal
  swap matrix `swapOrthogonal2`, the un-signed sorted-minor ratio equals $-1$ whereas
  row-elimination requires $z_2 = +1$
  (`swapOrthogonal2_row_ne_minorRowComb_add_literalSortedMinorRatio`).
- **Illustrative calculation for $\mathbf{Q}_1$ in Section 5.2.3 of `arXiv:2202.11308`**:
  For the $4 \times 4$ orthogonal matrix $\mathbf{Q}_1$, $\det(\mathbf{Q}_1) = -1$ and the third
  minor is $-\sqrt{3}/3$, so the fourth pivot ratio is $z_4 = (-1)/(-\sqrt{3}/3) = \sqrt{3} > 0$
  (`minorPivotRatio_ojaExampleQ1_three`, printed as $2\sqrt{3}$ in Section 5.2.3 with the same
  positive sign).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2202_11308

/-! ### Row-elimination determinant identity and recursive minor permutation -/

section MinorPerm

variable {n : ℕ}

/-- Last-row elimination identity: when `c` solves `c ᵥ* Q[0..m-1; prev] = Q[m; prev]`, appending
any candidate column `k` scales the determinant by the residual `Q m k - ∑ i, c i * Q i k`. -/
private lemma det_submatrix_snoc_eq (Q : Matrix (Fin n) (Fin n) ℝ) {m : ℕ} (hm : m < n)
    (prev : Fin m → Fin n) (c : Fin m → ℝ)
    (hc : ∀ j : Fin m,
      ∑ i : Fin m, c i * Q (Fin.castLE hm.le i) (prev j) = Q ⟨m, hm⟩ (prev j))
    (k : Fin n) :
    (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt hm)) (Fin.snoc prev k)).det =
      (Q.submatrix (Fin.castLE hm.le) prev).det *
        (Q ⟨m, hm⟩ k - ∑ i : Fin m, c i * Q (Fin.castLE hm.le i) k) := by
  set hm₁ : m + 1 ≤ n := Nat.succ_le_of_lt hm
  set A₀ : Matrix (Fin m) (Fin m) ℝ := Q.submatrix (Fin.castLE hm.le) prev
  set B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Q.submatrix (Fin.castLE hm₁) (Fin.snoc prev k)
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of (Fin.lastCases (Fin.snoc (-c) 1) (fun i ↦ Pi.single (Fin.castSucc i) 1))
  have hL_lower : L.IsLowerTriangular := fun a b ↦
    Fin.lastCases (fun hab ↦ absurd (show Fin.last m < b from hab) (not_lt_of_ge (Fin.le_last b)))
      (fun i hab ↦ by
        simp only [L, of_apply, Fin.lastCases_castSucc]
        exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ)
          (ne_of_gt (show Fin.castSucc i < b from hab)) 1) a
  have hL_det : L.det = 1 := by
    rw [det_of_isLowerTriangular L hL_lower]
    exact Finset.prod_eq_one fun a _ ↦ Fin.lastCases (by simp [L]) (fun i ↦ by simp [L]) a
  have hLB_cast :
      ∀ (i : Fin m) (b : Fin (m + 1)), (L * B) (Fin.castSucc i) b = B (Fin.castSucc i) b :=
    fun i b ↦ by simp [L, Matrix.mul_apply, Pi.single_apply]
  have hcast_last : Fin.castLE hm₁ (Fin.last m) = ⟨m, hm⟩ := rfl
  have hLB_last_cast : ∀ j : Fin m, (L * B) (Fin.last m) (Fin.castSucc j) = 0 := fun j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin m, L (Fin.last m) (Fin.castSucc i) * B (Fin.castSucc i) (Fin.castSucc j) =
        -∑ i : Fin m, c i * Q (Fin.castLE hm.le i) (prev j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [L, B]
    have hlast : L (Fin.last m) (Fin.last m) * B (Fin.last m) (Fin.castSucc j) =
        Q ⟨m, hm⟩ (prev j) := by simp [L, B, hcast_last]
    rw [hsum, hlast, hc j, neg_add_cancel]
  have hLB_last_last : (L * B) (Fin.last m) (Fin.last m) =
      Q ⟨m, hm⟩ k - ∑ i : Fin m, c i * Q (Fin.castLE hm.le i) k := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin m, L (Fin.last m) (Fin.castSucc i) * B (Fin.castSucc i) (Fin.last m) =
        -∑ i : Fin m, c i * Q (Fin.castLE hm.le i) k := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [L, B]
    have hlast : L (Fin.last m) (Fin.last m) * B (Fin.last m) (Fin.last m) = Q ⟨m, hm⟩ k := by
      simp [L, B, hcast_last]
    rw [hsum, hlast, sub_eq_add_neg, add_comm]
  have hdet_eq : B.det = (L * B).det := by rw [det_mul, hL_det, one_mul]
  rw [hdet_eq, det_succ_row (L * B) (Fin.last m), Fin.sum_univ_castSucc]
  have hzero : ∑ j : Fin m,
      (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.castSucc j : ℕ)) *
        (L * B) (Fin.last m) (Fin.castSucc j) *
        ((L * B).submatrix (Fin.last m).succAbove (Fin.castSucc j).succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hLB_last_cast j, mul_zero, zero_mul]
  have hsign : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by simp [← two_mul, pow_mul]
  have hsub : (L * B).submatrix (Fin.last m).succAbove (Fin.last m).succAbove = A₀ := by
    ext i j; simp [Fin.succAbove_last, hLB_cast, B, A₀]
  rw [hzero, zero_add, hLB_last_last, hsign, one_mul, hsub, mul_comm]

/-- When `Q` is invertible and `prev` has nonsingular `m × m` minor on rows `0..m-1`, some column
`k` extends `prev` to a nonsingular `(m + 1) × (m + 1)` minor on rows `0..m`. -/
private lemma exists_cand_det_ne_zero (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    {m : ℕ} (hm : m < n) (prev : Fin m → Fin n)
    (hprev : (Q.submatrix (Fin.castLE hm.le) prev).det ≠ 0) :
    ∃ k : Fin n, (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt hm)) (Fin.snoc prev k)).det ≠ 0 := by
  by_contra! hall
  set A₀ : Matrix (Fin m) (Fin m) ℝ := Q.submatrix (Fin.castLE hm.le) prev
  set c : Fin m → ℝ := (fun j : Fin m ↦ Q ⟨m, hm⟩ (prev j)) ᵥ* A₀⁻¹
  have hA₀ : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hprev
  have hc_vec : c ᵥ* A₀ = fun j : Fin m ↦ Q ⟨m, hm⟩ (prev j) := by
    rw [vecMul_vecMul, nonsing_inv_mul A₀ hA₀, vecMul_one]
  have hc : ∀ j : Fin m,
      ∑ i : Fin m, c i * Q (Fin.castLE hm.le i) (prev j) = Q ⟨m, hm⟩ (prev j) := fun j ↦ by
    simpa [vecMul, dotProduct, A₀] using congr_fun hc_vec j
  have hrow : ∀ k : Fin n, Q ⟨m, hm⟩ k = ∑ i : Fin m, c i * Q (Fin.castLE hm.le i) k := fun k ↦ by
    have hk := hall k
    rw [det_submatrix_snoc_eq Q hm prev c hc k, mul_eq_zero] at hk
    exact hk.resolve_left hprev |> sub_eq_zero.mp
  have hli : LinearIndependent ℝ Q.row :=
    linearIndependent_rows_of_det_ne_zero (isUnit_iff_ne_zero.mp hQ)
  let s : Finset (Fin n) := Finset.univ.image (Fin.castLE hm.le)
  let w : Fin n → ℝ := fun r ↦
    if r = ⟨m, hm⟩ then -1 else if hlt : r.val < m then c ⟨r.val, hlt⟩ else 0
  have hw_m : w ⟨m, hm⟩ = -1 := by simp [w]
  have hsum_zero : ∑ r : Fin n, w r • Q.row r = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨m, hm⟩)]
    have hsub : s ⊆ Finset.univ.erase ⟨m, hm⟩ := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      simp [Fin.ext_iff, ne_of_lt i.is_lt]
    have hrest : ∑ r ∈ Finset.univ.erase ⟨m, hm⟩, w r * Q r k =
        ∑ i : Fin m, c i * Q (Fin.castLE hm.le i) k := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun i _ j _ hij ↦ Fin.castLE_injective hm.le hij)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : Fin.castLE hm.le i ≠ ⟨m, hm⟩ := Fin.ne_of_lt i.is_lt
        simp [w, hne, i.is_lt]
      · intro r hr hnot
        have hne : r ≠ ⟨m, hm⟩ := (Finset.mem_erase.mp hr).1
        have hnlt : ¬ r.val < m := fun hlt ↦
          hnot (Finset.mem_image.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [w, hne, hnlt]
    rw [hw_m, hrest, hrow k]; ring
  have h1 : w ⟨m, hm⟩ = 0 := Fintype.linearIndependent_iff.mp hli w hsum_zero ⟨m, hm⟩
  linarith

/-- Recursive prefix of `minorPerm` on the first `m` rows (`m ≤ n`). -/
private noncomputable def minorPermPrefix (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) :
    (m : ℕ) → (hm : m ≤ n) → { f : Fin m → Fin n // (Q.submatrix (Fin.castLE hm) f).det ≠ 0 }
  | 0, _ => ⟨Fin.elim0, by simp⟩
  | m + 1, hm => by
      classical
      let prev := minorPermPrefix Q hQ m (Nat.le_of_succ_le hm)
      let cand : Finset (Fin n) :=
        {k : Fin n | (Q.submatrix (Fin.castLE hm) (Fin.snoc prev.1 k)).det ≠ 0}
      have hne : cand.Nonempty := by
        obtain ⟨k, hk⟩ := exists_cand_det_ne_zero Q hQ hm prev.1 prev.2
        exact ⟨k, by simpa [cand] using hk⟩
      exact ⟨Fin.snoc prev.1 (cand.min' hne), by simpa [cand] using Finset.min'_mem cand hne⟩

private lemma minorPermPrefix_castLE (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    {m₁ m₂ : ℕ} (h₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ n) (i : Fin m₁) :
    (minorPermPrefix Q hQ m₂ hm₂).1 (Fin.castLE h₁₂ i) =
      (minorPermPrefix Q hQ m₁ (h₁₂.trans hm₂)).1 i := by
  induction m₂ with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h₁₂; exact Fin.elim0 i
  | succ m₂ ih =>
    rcases Nat.of_le_succ h₁₂ with hle | rfl
    · change (minorPermPrefix Q hQ (m₂ + 1) hm₂).1 (Fin.castSucc (Fin.castLE hle i)) = _
      simp only [minorPermPrefix, Fin.snoc_castSucc]
      exact ih hle (Nat.le_of_succ_le hm₂)
    · rfl

private lemma minorPermPrefix_cand_det_eq_zero_of_lt (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : IsUnit Q.det) {m : ℕ} (hm : m + 1 ≤ n) {k : Fin n}
    (hk : k < (minorPermPrefix Q hQ (m + 1) hm).1 (Fin.last m)) :
    (Q.submatrix (Fin.castLE hm)
      (Fin.snoc (minorPermPrefix Q hQ m (Nat.le_of_succ_le hm)).1 k)).det = 0 := by
  classical
  by_contra hne0
  let prev := minorPermPrefix Q hQ m (Nat.le_of_succ_le hm)
  let cand : Finset (Fin n) :=
    {x : Fin n | (Q.submatrix (Fin.castLE hm) (Fin.snoc prev.1 x)).det ≠ 0}
  have hmem : k ∈ cand := by simpa [cand, prev] using hne0
  have hlast : (minorPermPrefix Q hQ (m + 1) hm).1 (Fin.last m) = cand.min' ⟨k, hmem⟩ := by
    simp [minorPermPrefix, cand, prev]
  exact not_le_of_gt (hlast ▸ hk) (Finset.min'_le cand k hmem)

private lemma minorPermPrefix_injective (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) :
    Function.Injective (minorPermPrefix Q hQ n le_rfl).1 := by
  have hlt_ne : ∀ i j : Fin n, i < j →
      (minorPermPrefix Q hQ n le_rfl).1 i ≠ (minorPermPrefix Q hQ n le_rfl).1 j := by
    intro i j hij heq
    have hj₁ : j.val + 1 ≤ n := Nat.succ_le_of_lt j.is_lt
    have hi_eq := minorPermPrefix_castLE Q hQ hj₁ le_rfl (Fin.castSucc ⟨i.val, hij⟩)
    have hj_eq := minorPermPrefix_castLE Q hQ hj₁ le_rfl (Fin.last j.val)
    have heq' : (minorPermPrefix Q hQ (j.val + 1) hj₁).1 (Fin.castSucc ⟨i.val, hij⟩) =
        (minorPermPrefix Q hQ (j.val + 1) hj₁).1 (Fin.last j.val) :=
      hi_eq.symm.trans (heq.trans hj_eq)
    refine (minorPermPrefix Q hQ (j.val + 1) hj₁).2
      (det_zero_of_column_eq (Fin.castSucc_ne_last ⟨i.val, hij⟩) fun r ↦ ?_)
    rw [submatrix_apply, submatrix_apply, heq']
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (hlt_ne i j hlt)
  · rfl
  · exact absurd hij.symm (hlt_ne j i hgt)

/-- The recursive minor-rank column permutation $\sigma(\mathbf{Q}) \in S_n$ of an invertible real
$n \times n$ matrix `Q`: at each row index `m`, `minorPerm Q hQ m` is the smallest column index `k`
for which the `(m + 1) × (m + 1)` submatrix on rows `0..m` and columns
`(minorPerm Q hQ 0, ..., minorPerm Q hQ (m - 1), k)` has nonzero determinant. -/
noncomputable def minorPerm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (minorPermPrefix Q hQ n le_rfl).1
    (Finite.injective_iff_bijective.mp (minorPermPrefix_injective Q hQ))

private lemma minorPerm_castLE_eq_prefix (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : ℕ) (hm : m ≤ n) :
    (fun i : Fin m ↦ minorPerm Q hQ (Fin.castLE hm i)) = (minorPermPrefix Q hQ m hm).1 :=
  funext fun i ↦ minorPermPrefix_castLE Q hQ hm le_rfl i

/-- For every `m ≤ n`, the `m × m` submatrix of `Q` on the first `m` rows and the first `m`
recursively chosen columns `minorPerm Q hQ` has nonzero determinant. -/
theorem minorPerm_submatrix_det_ne_zero (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : ℕ) (hm : m ≤ n) :
    (Q.submatrix (Fin.castLE hm) (fun i ↦ minorPerm Q hQ (Fin.castLE hm i))).det ≠ 0 := by
  rw [minorPerm_castLE_eq_prefix Q hQ m hm]
  exact (minorPermPrefix Q hQ m hm).2

/-- At step `m`, every candidate column `k < minorPerm Q hQ m` yields a singular `(m + 1) × (m + 1)`
minor when appended to `(minorPerm Q hQ 0, ..., minorPerm Q hQ (m - 1))` on rows `0..m`. -/
theorem minorPerm_cand_det_eq_zero_of_lt (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : Fin n) {k : Fin n} (hk : k < minorPerm Q hQ m) :
    (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt m.is_lt))
      (Fin.snoc (fun i ↦ minorPerm Q hQ (Fin.castLE m.is_lt.le i)) k)).det = 0 := by
  have hm₁ : m.val + 1 ≤ n := Nat.succ_le_of_lt m.is_lt
  rw [minorPerm_castLE_eq_prefix Q hQ m.val m.is_lt.le]
  have hm_eq : minorPerm Q hQ m = (minorPermPrefix Q hQ (m.val + 1) hm₁).1 (Fin.last m.val) :=
    minorPermPrefix_castLE Q hQ hm₁ le_rfl (Fin.last m.val)
  exact minorPermPrefix_cand_det_eq_zero_of_lt Q hQ hm₁ (hm_eq ▸ hk)

/-- Exact minimality characterization of `minorPerm Q hQ m`: it equals `c` if and only if appending
`c` produces a nonzero `(m + 1) × (m + 1)` minor determinant while every `k < c` produces zero. -/
theorem minorPerm_apply_eq_iff (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m c : Fin n) :
    minorPerm Q hQ m = c ↔
      (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt m.is_lt))
        (Fin.snoc (fun i ↦ minorPerm Q hQ (Fin.castLE m.is_lt.le i)) c)).det ≠ 0 ∧
      ∀ k : Fin n, k < c →
        (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt m.is_lt))
          (Fin.snoc (fun i ↦ minorPerm Q hQ (Fin.castLE m.is_lt.le i)) k)).det = 0 := by
  have hsnoc_self : Fin.snoc (fun i ↦ minorPerm Q hQ (Fin.castLE m.is_lt.le i))
      (minorPerm Q hQ m) =
      fun i ↦ minorPerm Q hQ (Fin.castLE (Nat.succ_le_of_lt m.is_lt) i) :=
    funext (Fin.lastCases (by simp; rfl) fun j ↦ by simp)
  constructor
  · rintro rfl
    refine ⟨?_, fun k hk ↦ minorPerm_cand_det_eq_zero_of_lt Q hQ m hk⟩
    rw [hsnoc_self]
    exact minorPerm_submatrix_det_ne_zero Q hQ (m.val + 1) (Nat.succ_le_of_lt m.is_lt)
  · rintro ⟨hc_ne, hc_min⟩
    rcases lt_trichotomy (minorPerm Q hQ m) c with hlt | heq | hgt
    · exact absurd (hsnoc_self ▸ hc_min (minorPerm Q hQ m) hlt)
        (minorPerm_submatrix_det_ne_zero Q hQ (m.val + 1) (Nat.succ_le_of_lt m.is_lt))
    · exact heq
    · exact absurd (minorPerm_cand_det_eq_zero_of_lt Q hQ m hgt) hc_ne

/-- The entry of `Q` in row `0` at column `minorPerm Q hQ 0` is nonzero. -/
theorem minorPerm_zero_ne_zero [NeZero n] (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) :
    Q 0 (minorPerm Q hQ 0) ≠ 0 := by
  rcases n with _ | n
  · exact (NeZero.ne 0 rfl).elim
  · simpa [det_fin_one] using
      minorPerm_submatrix_det_ne_zero Q hQ 1 (Nat.succ_le_succ (Nat.zero_le n))

/-- Every entry of row `0` strictly to the left of `minorPerm Q hQ 0` vanishes. -/
theorem minorPerm_zero_eq_zero_of_lt [NeZero n] (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : IsUnit Q.det) {k : Fin n} (hk : k < minorPerm Q hQ 0) :
    Q 0 k = 0 := by
  have hdet := minorPerm_cand_det_eq_zero_of_lt Q hQ 0 hk
  have hc1 : Fintype.card (Fin ((0 : Fin n).val + 1)) = 1 := by
    rw [Fintype.card_fin, Fin.val_zero]
  let i₀ : Fin ((0 : Fin n).val + 1) := Fin.last (0 : Fin n).val
  have hr : Fin.castLE (Nat.succ_le_of_lt (0 : Fin n).is_lt) i₀ = 0 := Fin.ext rfl
  rw [det_eq_elem_of_card_eq_one hc1 i₀, submatrix_apply, Fin.snoc_last, hr] at hdet
  exact hdet

end MinorPerm

/-! ### Concrete $3 \times 3$ benchmark matrix -/

/-- Concrete $3 \times 3$ benchmark matrix illustrating the recursive minor permutation. -/
def ojaMinorExample3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]

theorem ojaMinorExample3_def :
    ojaMinorExample3 = Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 1]] := by rfl

@[simp, grind =]
theorem det_ojaMinorExample3 : ojaMinorExample3.det = -1 := by
  simp [ojaMinorExample3, det_fin_three]

/-- The $3 \times 3$ benchmark matrix `ojaMinorExample3` has unit determinant. -/
theorem isUnit_det_ojaMinorExample3 : IsUnit ojaMinorExample3.det := by simp

/-- On `ojaMinorExample3`, the minor permutation swaps `0` and `1` and fixes `2`, i.e.,
`0 ↦ 1, 1 ↦ 0, 2 ↦ 2`. -/
theorem minorPerm_ojaMinorExample3 :
    minorPerm ojaMinorExample3 isUnit_det_ojaMinorExample3 = Equiv.swap 0 1 := by
  have h0 : minorPerm ojaMinorExample3 isUnit_det_ojaMinorExample3 0 = 1 := by
    rw [minorPerm_apply_eq_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [det_fin_one]; dsimp [Fin.snoc]; simp [ojaMinorExample3]
    · obtain rfl : k = 0 := by omega
      rw [det_fin_one]; dsimp [Fin.snoc]; simp [ojaMinorExample3]
  have h1 : minorPerm ojaMinorExample3 isUnit_det_ojaMinorExample3 1 = 0 := by
    rw [minorPerm_apply_eq_iff]
    refine ⟨?_, fun k hk ↦ absurd hk (Fin.not_lt_zero k)⟩
    rw [det_fin_two]
    let f : Fin 2 → Fin 3 := Fin.snoc
      (fun i : Fin 1 ↦ minorPerm ojaMinorExample3 isUnit_det_ojaMinorExample3
        (Fin.castLE (by decide) i)) 0
    have hf0 : f 0 = 1 := h0
    have hf1 : f 1 = 0 := rfl
    change ojaMinorExample3 0 (f 0) * ojaMinorExample3 1 (f 1) -
        ojaMinorExample3 0 (f 1) * ojaMinorExample3 1 (f 0) ≠ 0
    rw [hf0, hf1]; simp [ojaMinorExample3]
  have h2 : minorPerm ojaMinorExample3 isUnit_det_ojaMinorExample3 2 = 2 := by
    set σ := minorPerm ojaMinorExample3 isUnit_det_ojaMinorExample3
    have hne0 : σ 2 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h1.symm)) (by decide)
    have hne1 : σ 2 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    omega
  apply Equiv.ext; intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[simp, grind =]
theorem minorPerm_ojaMinorExample3_zero :
    minorPerm ojaMinorExample3 isUnit_det_ojaMinorExample3 0 = 1 := by
  rw [minorPerm_ojaMinorExample3]; decide

@[simp, grind =]
theorem minorPerm_ojaMinorExample3_one :
    minorPerm ojaMinorExample3 isUnit_det_ojaMinorExample3 1 = 0 := by
  rw [minorPerm_ojaMinorExample3]; decide

@[simp, grind =]
theorem minorPerm_ojaMinorExample3_two :
    minorPerm ojaMinorExample3 isUnit_det_ojaMinorExample3 2 = 2 := by
  rw [minorPerm_ojaMinorExample3]; decide

/-! ### Sorted minor columns, inversion parity, pivot ratios, and row-elimination -/

section RowElimination

variable {n : ℕ}

/-- The strictly increasing tuple $\mathbf{i}_m : \mathrm{Fin}\,m \hookrightarrow_o \mathrm{Fin}\,n$
obtained by sorting `{minorPerm Q hQ 0, ..., minorPerm Q hQ (m - 1)}`. -/
noncomputable def sortedMinorCols (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : ℕ) (hm : m ≤ n) : Fin m ↪o Fin n :=
  let emb : Fin m ↪ Fin n :=
    ⟨fun i ↦ minorPerm Q hQ (Fin.castLE hm i),
      (minorPerm Q hQ).injective.comp (Fin.castLE_injective hm)⟩
  (Finset.univ.map emb).orderEmbOfFin (by simp)

theorem sortedMinorCols_def (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : ℕ) (hm : m ≤ n) :
    sortedMinorCols Q hQ m hm =
      (Finset.univ.map ⟨fun i ↦ minorPerm Q hQ (Fin.castLE hm i),
        (minorPerm Q hQ).injective.comp (Fin.castLE_injective hm)⟩).orderEmbOfFin (by simp) := by
  rfl

@[simp, grind =]
theorem range_sortedMinorCols (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : ℕ) (hm : m ≤ n) :
    Set.range (sortedMinorCols Q hQ m hm) =
      Set.range (fun i : Fin m ↦ minorPerm Q hQ (Fin.castLE hm i)) := by
  ext x
  rw [sortedMinorCols, Finset.range_orderEmbOfFin]
  simp

/-- A column index `x` belongs to the range of `sortedMinorCols Q hQ m hm` if and only if it is one
of the first `m` columns selected by `minorPerm Q hQ`. -/
@[grind =]
theorem mem_range_sortedMinorCols_iff (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : ℕ) (hm : m ≤ n) (x : Fin n) :
    x ∈ Set.range (sortedMinorCols Q hQ m hm) ↔
      ∃ i : Fin m, minorPerm Q hQ (Fin.castLE hm i) = x := by
  simp

private noncomputable def minorToSortedPerm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : ℕ) (hm : m ≤ n) : Equiv.Perm (Fin m) :=
  let emb : Fin m ↪ Fin n :=
    ⟨fun i ↦ minorPerm Q hQ (Fin.castLE hm i),
      (minorPerm Q hQ).injective.comp (Fin.castLE_injective hm)⟩
  let s : Finset (Fin n) := Finset.univ.map emb
  let e_emb : Fin m ≃ s :=
    Equiv.ofBijective (fun i ↦ ⟨emb i, Finset.mem_map_of_mem emb (Finset.mem_univ i)⟩)
      ⟨fun i j hij ↦ emb.injective (congr_arg Subtype.val hij), fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_map.mp hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  e_emb.trans (s.orderIsoOfFin (by simp [s])).toEquiv.symm

private lemma sortedMinorCols_minorToSortedPerm (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : IsUnit Q.det) (m : ℕ) (hm : m ≤ n) (i : Fin m) :
    sortedMinorCols Q hQ m hm (minorToSortedPerm Q hQ m hm i) =
      minorPerm Q hQ (Fin.castLE hm i) := by
  let emb : Fin m ↪ Fin n :=
    ⟨fun j ↦ minorPerm Q hQ (Fin.castLE hm j),
      (minorPerm Q hQ).injective.comp (Fin.castLE_injective hm)⟩
  let s : Finset (Fin n) := Finset.univ.map emb
  have hs : s.card = m := by simp [s]
  change (s.orderEmbOfFin hs) ((s.orderIsoOfFin hs).symm ⟨emb i, _⟩) = emb i
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private lemma det_submatrix_minorPerm_eq_sign_mul_sortedMinorCols (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : IsUnit Q.det) (m : ℕ) (hm : m ≤ n) :
    (Q.submatrix (Fin.castLE hm) (fun i ↦ minorPerm Q hQ (Fin.castLE hm i))).det =
      (Equiv.Perm.sign (minorToSortedPerm Q hQ m hm) : ℝ) *
        (Q.submatrix (Fin.castLE hm) (sortedMinorCols Q hQ m hm)).det := by
  have hsub : Q.submatrix (Fin.castLE hm) (fun i ↦ minorPerm Q hQ (Fin.castLE hm i)) =
      (Q.submatrix (Fin.castLE hm) (sortedMinorCols Q hQ m hm)).submatrix
        id (minorToSortedPerm Q hQ m hm) := by
    ext i j; simp [sortedMinorCols_minorToSortedPerm]
  rw [hsub, det_permute']

/-- For every `m ≤ n`, the `m × m` minor of `Q` on rows `0..m-1` and sorted columns
`sortedMinorCols Q hQ m hm` is nonzero. -/
theorem sortedMinorCols_submatrix_det_ne_zero (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : ℕ) (hm : m ≤ n) :
    (Q.submatrix (Fin.castLE hm) (sortedMinorCols Q hQ m hm)).det ≠ 0 := fun h0 ↦ by
  have hdet := det_submatrix_minorPerm_eq_sign_mul_sortedMinorCols Q hQ m hm
  rw [h0, mul_zero] at hdet
  exact minorPerm_submatrix_det_ne_zero Q hQ m hm hdet

/-- Number of prior pivot columns strictly exceeding `minorPerm Q hQ m`, governing the column
permutation sign between recursive order and sorted order at step `m`. -/
noncomputable def minorInversionCount (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : Fin n) : ℕ :=
  ({k : Fin m.val | minorPerm Q hQ m < minorPerm Q hQ ⟨k.val, k.is_lt.trans m.is_lt⟩} :
    Finset _).card

theorem minorInversionCount_def (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) (m : Fin n) :
    minorInversionCount Q hQ m =
      ({k : Fin m.val | minorPerm Q hQ m < minorPerm Q hQ ⟨k.val, k.is_lt.trans m.is_lt⟩} :
        Finset _).card := by rfl

/-- At row `0`, there are no preceding rows and the inversion count is `0`. -/
@[simp, grind =]
theorem minorInversionCount_zero [NeZero n] (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) :
    minorInversionCount Q hQ 0 = 0 := by
  rw [minorInversionCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x _
  exact Nat.not_lt_zero x.val (Nat.lt_of_lt_of_eq x.is_lt (Fin.val_zero n))

/-- The row-elimination pivot ratio $z_m$, defined as the quotient of consecutive nonsingular minors
ordered by the recursive column sequence `(minorPerm Q hQ 0, ..., minorPerm Q hQ m)`. -/
noncomputable def minorPivotRatio (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : Fin n) : ℝ :=
  (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt m.is_lt))
      (fun i ↦ minorPerm Q hQ (Fin.castLE (Nat.succ_le_of_lt m.is_lt) i))).det /
    (Q.submatrix (Fin.castLE m.is_lt.le)
      (fun i ↦ minorPerm Q hQ (Fin.castLE m.is_lt.le i))).det

theorem minorPivotRatio_def (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) (m : Fin n) :
    minorPivotRatio Q hQ m =
      (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt m.is_lt))
          (fun i ↦ minorPerm Q hQ (Fin.castLE (Nat.succ_le_of_lt m.is_lt) i))).det /
        (Q.submatrix (Fin.castLE m.is_lt.le)
          (fun i ↦ minorPerm Q hQ (Fin.castLE m.is_lt.le i))).det := by rfl

/-- Un-signed ratio of consecutive minors with columns arranged in strictly increasing order
`sortedMinorCols`. -/
noncomputable def literalSortedMinorRatio (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : Fin n) : ℝ :=
  (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt m.is_lt))
      (sortedMinorCols Q hQ (m.val + 1) (Nat.succ_le_of_lt m.is_lt))).det /
    (Q.submatrix (Fin.castLE m.is_lt.le)
      (sortedMinorCols Q hQ m.val m.is_lt.le)).det

theorem literalSortedMinorRatio_def (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : Fin n) :
    literalSortedMinorRatio Q hQ m =
      (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt m.is_lt))
          (sortedMinorCols Q hQ (m.val + 1) (Nat.succ_le_of_lt m.is_lt))).det /
        (Q.submatrix (Fin.castLE m.is_lt.le)
          (sortedMinorCols Q hQ m.val m.is_lt.le)).det := by rfl

/-- At row `0`, the pivot ratio `minorPivotRatio Q hQ 0` equals the first nonzero entry
`Q 0 (minorPerm Q hQ 0)`. -/
@[simp, grind =]
theorem minorPivotRatio_zero [NeZero n] (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) :
    minorPivotRatio Q hQ 0 = Q 0 (minorPerm Q hQ 0) := by
  rw [minorPivotRatio]
  have hc0 : Fintype.card (Fin (0 : Fin n).val) = 0 := by rw [Fintype.card_fin, Fin.val_zero]
  have hc1 : Fintype.card (Fin ((0 : Fin n).val + 1)) = 1 := by
    rw [Fintype.card_fin, Fin.val_zero]
  let i₀ : Fin ((0 : Fin n).val + 1) := Fin.last (0 : Fin n).val
  have hr : Fin.castLE (Nat.succ_le_of_lt (0 : Fin n).is_lt) i₀ = 0 := Fin.ext rfl
  rw [det_eq_one_of_card_eq_zero hc0, div_one, det_eq_elem_of_card_eq_one hc1 i₀,
    submatrix_apply, hr]

/-- Every pivot ratio `minorPivotRatio Q hQ m` is nonzero. -/
theorem minorPivotRatio_ne_zero (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) (m : Fin n) :
    minorPivotRatio Q hQ m ≠ 0 :=
  div_ne_zero
    (minorPerm_submatrix_det_ne_zero Q hQ (m.val + 1) (Nat.succ_le_of_lt m.is_lt))
    (minorPerm_submatrix_det_ne_zero Q hQ m.val m.is_lt.le)

/-- Exact sign relationship between the row-elimination pivot ratio `minorPivotRatio` and the
sorted-column minor ratio `literalSortedMinorRatio`: they differ by `(-1) ^ minorInversionCount`. -/
theorem minorPivotRatio_eq_neg_one_pow_mul_literalSortedMinorRatio
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) (m : Fin n) :
    minorPivotRatio Q hQ m =
      (-1 : ℝ) ^ minorInversionCount Q hQ m * literalSortedMinorRatio Q hQ m := by
  set k := m.val
  set hm₀ : k ≤ n := m.is_lt.le
  set hm₁ : k + 1 ≤ n := Nat.succ_le_of_lt m.is_lt
  set π₀ := minorToSortedPerm Q hQ k hm₀
  set π₁ := minorToSortedPerm Q hQ (k + 1) hm₁
  have hlt₀ : ∀ i j : Fin k,
      (π₀ i < π₀ j) ↔ minorPerm Q hQ (Fin.castLE hm₀ i) < minorPerm Q hQ (Fin.castLE hm₀ j) :=
    fun i j ↦ by
      rw [← (sortedMinorCols Q hQ k hm₀).lt_iff_lt,
        sortedMinorCols_minorToSortedPerm, sortedMinorCols_minorToSortedPerm]
  have hlt₁ : ∀ i j : Fin (k + 1),
      (π₁ i < π₁ j) ↔ minorPerm Q hQ (Fin.castLE hm₁ i) < minorPerm Q hQ (Fin.castLE hm₁ j) :=
    fun i j ↦ by
      rw [← (sortedMinorCols Q hQ (k + 1) hm₁).lt_iff_lt,
        sortedMinorCols_minorToSortedPerm, sortedMinorCols_minorToSortedPerm]
  have hsign₁ : (π₁.sign : ℝ) = (π₀.sign : ℝ) * (-1 : ℝ) ^ minorInversionCount Q hQ m := by
    have hcast₁ : (π₁.sign : ℝ) =
        ∏ j : Fin (k + 1), ∏ i ∈ Finset.Iio j, (if π₁ i < π₁ j then (1 : ℝ) else -1) := by
      rw [Equiv.Perm.sign_eq_prod_prod_Iio π₁]; push_cast
      exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hcast₀ : (π₀.sign : ℝ) =
        ∏ j : Fin k, ∏ i ∈ Finset.Iio j, (if π₀ i < π₀ j then (1 : ℝ) else -1) := by
      rw [Equiv.Perm.sign_eq_prod_prod_Iio π₀]; push_cast
      exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hcast₁, hcast₀, Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hIio : Finset.Iio (Fin.castSucc j) =
          (Finset.Iio j).map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
        ext x; simp only [Finset.mem_Iio, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun hx ↦ ⟨⟨x.val, Nat.lt_trans hx j.is_lt⟩, hx, rfl⟩,
          fun ⟨i, hi, h⟩ ↦ h ▸ hi⟩
      rw [hIio, Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp only [Function.Embedding.coeFn_mk, hlt₁, hlt₀]; rfl
    · have hIio_last : Finset.Iio (Fin.last k) =
          (Finset.univ : Finset (Fin k)).map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
        ext x; simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ,
          Function.Embedding.coeFn_mk, true_and]
        exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨i, h⟩ ↦ h ▸ i.is_lt⟩
      rw [hIio_last, Finset.prod_map]
      have hterm : ∀ i : Fin k,
          (if π₁ (Fin.castSucc i) < π₁ (Fin.last k) then (1 : ℝ) else -1) =
            if minorPerm Q hQ m < minorPerm Q hQ ⟨i.val, i.is_lt.trans m.is_lt⟩
            then (-1 : ℝ) else 1 := fun i ↦ by
        simp only [hlt₁]
        change (if minorPerm Q hQ ⟨i.val, i.is_lt.trans m.is_lt⟩ < minorPerm Q hQ m
            then (1 : ℝ) else -1) = _
        have hne : minorPerm Q hQ ⟨i.val, i.is_lt.trans m.is_lt⟩ ≠ minorPerm Q hQ m :=
          (minorPerm Q hQ).injective.ne (Fin.ne_of_lt i.is_lt)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt, not_lt_of_gt hlt]
        · simp [hgt, not_lt_of_gt hgt]
      simp_rw [Function.Embedding.coeFn_mk, hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      rfl
  rw [minorPivotRatio, literalSortedMinorRatio,
    det_submatrix_minorPerm_eq_sign_mul_sortedMinorCols Q hQ (k + 1) hm₁,
    det_submatrix_minorPerm_eq_sign_mul_sortedMinorCols Q hQ k hm₀, hsign₁]
  have hπ₀_ne : (π₀.sign : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or π₀.sign with h | h <;> simp [h]
  rw [mul_assoc, mul_div_mul_left _ _ hπ₀_ne, mul_div_assoc]

/-- At row `0`, the sorted-column minor ratio agrees with `Q 0 (minorPerm Q hQ 0)`. -/
@[simp, grind =]
theorem literalSortedMinorRatio_zero [NeZero n] (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : IsUnit Q.det) :
    literalSortedMinorRatio Q hQ 0 = Q 0 (minorPerm Q hQ 0) := by
  simpa using (minorPivotRatio_eq_neg_one_pow_mul_literalSortedMinorRatio Q hQ 0).symm

/-- The unique row-combination vector $\mathbf{c}_m : \mathrm{Fin}\,m \to \mathbb{R}$ expressing
row `m` of `Q` on `sortedMinorCols` as a linear combination of rows `0..m-1`. -/
noncomputable def minorRowComb (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : Fin n) : Fin m.val → ℝ :=
  (fun j : Fin m.val ↦ Q m (sortedMinorCols Q hQ m.val m.is_lt.le j)) ᵥ*
    (Q.submatrix (Fin.castLE m.is_lt.le) (sortedMinorCols Q hQ m.val m.is_lt.le))⁻¹

theorem minorRowComb_def (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) (m : Fin n) :
    minorRowComb Q hQ m =
      (fun j : Fin m.val ↦ Q m (sortedMinorCols Q hQ m.val m.is_lt.le j)) ᵥ*
        (Q.submatrix (Fin.castLE m.is_lt.le) (sortedMinorCols Q hQ m.val m.is_lt.le))⁻¹ := by
  rfl

/-- `minorRowComb Q hQ m` reproduces row `m` of `Q` on all sorted columns
`sortedMinorCols Q hQ m.val m.is_lt.le`. -/
theorem sum_minorRowComb_mul_sortedMinorCols (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : Fin n) (j : Fin m.val) :
    ∑ i : Fin m.val,
        minorRowComb Q hQ m i *
          Q ⟨i.val, i.is_lt.trans m.is_lt⟩ (sortedMinorCols Q hQ m.val m.is_lt.le j) =
      Q m (sortedMinorCols Q hQ m.val m.is_lt.le j) := by
  set S := Q.submatrix (Fin.castLE m.is_lt.le) (sortedMinorCols Q hQ m.val m.is_lt.le)
  have hS : IsUnit S.det :=
    isUnit_iff_ne_zero.mpr (sortedMinorCols_submatrix_det_ne_zero Q hQ m.val m.is_lt.le)
  have hvec : minorRowComb Q hQ m ᵥ* S =
      fun l : Fin m.val ↦ Q m (sortedMinorCols Q hQ m.val m.is_lt.le l) := by
    rw [minorRowComb, vecMul_vecMul, nonsing_inv_mul S hS, vecMul_one]
  exact congr_fun hvec j

/-- Uniqueness characterization of `minorRowComb Q hQ m` as the unique row combination matching row
`m` of `Q` on `sortedMinorCols Q hQ m.val m.is_lt.le`. -/
theorem eq_minorRowComb_iff (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : Fin n) (c : Fin m.val → ℝ) :
    c = minorRowComb Q hQ m ↔
      ∀ j : Fin m.val,
        ∑ i : Fin m.val,
            c i * Q ⟨i.val, i.is_lt.trans m.is_lt⟩ (sortedMinorCols Q hQ m.val m.is_lt.le j) =
          Q m (sortedMinorCols Q hQ m.val m.is_lt.le j) := by
  refine ⟨fun h j ↦ h ▸ sum_minorRowComb_mul_sortedMinorCols Q hQ m j, fun hc ↦ ?_⟩
  set S := Q.submatrix (Fin.castLE m.is_lt.le) (sortedMinorCols Q hQ m.val m.is_lt.le)
  have hS : IsUnit S.det :=
    isUnit_iff_ne_zero.mpr (sortedMinorCols_submatrix_det_ne_zero Q hQ m.val m.is_lt.le)
  have hvec : c ᵥ* S = fun j : Fin m.val ↦ Q m (sortedMinorCols Q hQ m.val m.is_lt.le j) :=
    funext hc
  rw [minorRowComb, ← hvec, vecMul_vecMul, mul_nonsing_inv S hS, vecMul_one]

/-- Existence and uniqueness of the row-combination vector solving the sorted-column linear system
at step `m`. -/
theorem existsUnique_rowComb_sortedMinorCols (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : Fin n) :
    ∃! c : Fin m.val → ℝ,
      ∀ j : Fin m.val,
        ∑ i : Fin m.val,
            c i * Q ⟨i.val, i.is_lt.trans m.is_lt⟩ (sortedMinorCols Q hQ m.val m.is_lt.le j) =
          Q m (sortedMinorCols Q hQ m.val m.is_lt.le j) :=
  ⟨minorRowComb Q hQ m, sum_minorRowComb_mul_sortedMinorCols Q hQ m,
    fun c hc ↦ (eq_minorRowComb_iff Q hQ m c).mpr hc⟩

/-- `minorRowComb Q hQ m` also reproduces row `m` of `Q` on each recursively ordered prior column
`minorPerm Q hQ (Fin.castLE m.is_lt.le j)`. -/
theorem sum_minorRowComb_mul_minorPerm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m : Fin n) (j : Fin m.val) :
    ∑ i : Fin m.val,
        minorRowComb Q hQ m i *
          Q ⟨i.val, i.is_lt.trans m.is_lt⟩ (minorPerm Q hQ (Fin.castLE m.is_lt.le j)) =
      Q m (minorPerm Q hQ (Fin.castLE m.is_lt.le j)) := by
  rw [← sortedMinorCols_minorToSortedPerm Q hQ m.val m.is_lt.le j]
  exact sum_minorRowComb_mul_sortedMinorCols Q hQ m (minorToSortedPerm Q hQ m.val m.is_lt.le j)

/-- Row-elimination representation of row `m` up to its pivot column `minorPerm Q hQ m`: for every
column `l ≤ minorPerm Q hQ m`, subtracting the linear combination `minorRowComb Q hQ m` of the
preceding rows leaves `0` strictly before `minorPerm Q hQ m` and `minorPivotRatio Q hQ m` at
`l = minorPerm Q hQ m`. -/
theorem submatrix_row_eq_minorRowComb_add_minorPivotRatio (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : IsUnit Q.det) (m l : Fin n) (hl : l ≤ minorPerm Q hQ m) :
    Q m l =
      (∑ i : Fin m.val, minorRowComb Q hQ m i * Q ⟨i.val, i.is_lt.trans m.is_lt⟩ l) +
        if l = minorPerm Q hQ m then minorPivotRatio Q hQ m else 0 := by
  set prev : Fin m.val → Fin n := fun i ↦ minorPerm Q hQ (Fin.castLE m.is_lt.le i)
  have hprev_det : (Q.submatrix (Fin.castLE m.is_lt.le) prev).det ≠ 0 :=
    minorPerm_submatrix_det_ne_zero Q hQ m.val m.is_lt.le
  have hschur := det_submatrix_snoc_eq Q m.is_lt prev (minorRowComb Q hQ m)
    (sum_minorRowComb_mul_minorPerm Q hQ m) l
  rcases hl.eq_or_lt with rfl | hlt
  · rw [ite_eq_left rfl]
    have hsnoc : Fin.snoc prev (minorPerm Q hQ m) =
        fun i ↦ minorPerm Q hQ (Fin.castLE (Nat.succ_le_of_lt m.is_lt) i) :=
      funext (Fin.lastCases (by simp; rfl) fun j ↦ by simp [prev])
    rw [hsnoc] at hschur
    have hdiv : minorPivotRatio Q hQ m =
        Q m (minorPerm Q hQ m) -
          ∑ i : Fin m.val,
            minorRowComb Q hQ m i * Q ⟨i.val, i.is_lt.trans m.is_lt⟩ (minorPerm Q hQ m) := by
      rw [minorPivotRatio, hschur, mul_div_cancel_left₀ _ hprev_det]; rfl
    linarith
  · rw [ite_eq_right (ne_of_lt hlt), add_zero]
    rw [minorPerm_cand_det_eq_zero_of_lt Q hQ m hlt] at hschur
    exact (mul_eq_zero.mp hschur.symm).resolve_left hprev_det |> sub_eq_zero.mp

end RowElimination

/-! ### Orthogonal $2 \times 2$ swap counterexample to un-signed sorted minor ratios -/

/-- The $2 \times 2$ orthogonal coordinate-swap matrix. -/
def swapOrthogonal2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

theorem swapOrthogonal2_def : swapOrthogonal2 = Matrix.of ![![0, 1], ![1, 0]] := by rfl

/-- `swapOrthogonal2` belongs to the real $2 \times 2$ orthogonal group. -/
theorem swapOrthogonal2_mem_orthogonalGroup :
    swapOrthogonal2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapOrthogonal2, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem det_swapOrthogonal2 : swapOrthogonal2.det = -1 := by simp [swapOrthogonal2, det_fin_two]

/-- `swapOrthogonal2` has unit determinant. -/
theorem isUnit_det_swapOrthogonal2 : IsUnit swapOrthogonal2.det := by simp

/-- On `swapOrthogonal2`, the minor permutation swaps `0` and `1`. -/
theorem minorPerm_swapOrthogonal2 :
    minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 = Equiv.swap 0 1 := by
  have h0 : minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 0 = 1 := by
    rw [minorPerm_apply_eq_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [det_fin_one]; dsimp [Fin.snoc]; simp [swapOrthogonal2]
    · obtain rfl : k = 0 := by omega
      rw [det_fin_one]; dsimp [Fin.snoc]; simp [swapOrthogonal2]
  have h1 : minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 1 = 0 := by
    set σ := minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2
    have hne : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    omega
  apply Equiv.ext; intro i; fin_cases i
  · exact h0
  · exact h1

@[simp, grind =]
theorem minorPerm_swapOrthogonal2_zero :
    minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 0 = 1 := by
  rw [minorPerm_swapOrthogonal2]; decide

@[simp, grind =]
theorem minorPerm_swapOrthogonal2_one :
    minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 1 = 0 := by
  rw [minorPerm_swapOrthogonal2]; decide

private lemma minorInversionCount_swapOrthogonal2_one :
    minorInversionCount swapOrthogonal2 isUnit_det_swapOrthogonal2 1 = 1 := by
  rw [minorInversionCount]
  have hset : ({k : Fin 1 |
      minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 1 <
        minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2
          ⟨k.val, k.is_lt.trans (1 : Fin 2).is_lt⟩} : Finset (Fin 1)) = {0} := by
    ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; simp
  exact congr_arg Finset.card hset

/-- On `swapOrthogonal2` at row `1`, the signed pivot ratio `minorPivotRatio` equals `+1`. -/
theorem minorPivotRatio_swapOrthogonal2_one :
    minorPivotRatio swapOrthogonal2 isUnit_det_swapOrthogonal2 1 = 1 := by
  rw [minorPivotRatio, det_fin_two, det_fin_one]
  let f : Fin 2 → Fin 2 := fun i ↦
    minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 (Fin.castLE (by decide) i)
  let g : Fin 1 → Fin 2 := fun i ↦
    minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 (Fin.castLE (by decide) i)
  have hf0 : f 0 = 1 := minorPerm_swapOrthogonal2_zero
  have hf1 : f 1 = 0 := minorPerm_swapOrthogonal2_one
  have hg0 : g 0 = 1 := minorPerm_swapOrthogonal2_zero
  change (swapOrthogonal2 0 (f 0) * swapOrthogonal2 1 (f 1) -
      swapOrthogonal2 0 (f 1) * swapOrthogonal2 1 (f 0)) / swapOrthogonal2 0 (g 0) = 1
  rw [hf0, hf1, hg0]; simp [swapOrthogonal2]

/-- On `swapOrthogonal2` at row `1`, the un-signed sorted-column minor ratio equals `-1`. -/
theorem literalSortedMinorRatio_swapOrthogonal2_one :
    literalSortedMinorRatio swapOrthogonal2 isUnit_det_swapOrthogonal2 1 = -1 := by
  have hrel := minorPivotRatio_eq_neg_one_pow_mul_literalSortedMinorRatio
    swapOrthogonal2 isUnit_det_swapOrthogonal2 1
  rw [minorPivotRatio_swapOrthogonal2_one, minorInversionCount_swapOrthogonal2_one] at hrel
  linarith

/-- On `swapOrthogonal2` at `m = 1, l = 0`, substituting `literalSortedMinorRatio` (`-1`) for the
signed pivot ratio `minorPivotRatio` (`+1`) falsifies the row-elimination decomposition (`1 ≠ -1`),
whereas `minorPivotRatio` satisfies it via `submatrix_row_eq_minorRowComb_add_minorPivotRatio`. -/
theorem swapOrthogonal2_row_ne_minorRowComb_add_literalSortedMinorRatio :
    swapOrthogonal2 1 0 ≠
      (∑ i : Fin (1 : Fin 2).val,
          minorRowComb swapOrthogonal2 isUnit_det_swapOrthogonal2 1 i *
            swapOrthogonal2 ⟨i.val, i.is_lt.trans (1 : Fin 2).is_lt⟩ 0) +
        if (0 : Fin 2) = minorPerm swapOrthogonal2 isUnit_det_swapOrthogonal2 1 then
          literalSortedMinorRatio swapOrthogonal2 isUnit_det_swapOrthogonal2 1
        else 0 := by
  have hlhs : swapOrthogonal2 1 0 = 1 := by simp [swapOrthogonal2]
  have hsum : (∑ i : Fin (1 : Fin 2).val,
      minorRowComb swapOrthogonal2 isUnit_det_swapOrthogonal2 1 i *
        swapOrthogonal2 ⟨i.val, i.is_lt.trans (1 : Fin 2).is_lt⟩ 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi0 : (⟨i.val, i.is_lt.trans (1 : Fin 2).is_lt⟩ : Fin 2) = 0 :=
        Fin.ext (Nat.lt_one_iff.mp i.is_lt)
      rw [hi0]; simp [swapOrthogonal2]
  rw [hlhs, hsum, zero_add, minorPerm_swapOrthogonal2_one, ite_eq_left rfl,
    literalSortedMinorRatio_swapOrthogonal2_one]
  norm_num

/-! ### Submatrix rank identity -/

section SubmatrixRank

variable {n : ℕ}

/-- For any invertible matrix `Q : Matrix (Fin n) (Fin n) ℝ` and indices `m, j : Fin n`, the rank
of the `(m + 1) × (j + 1)` leading submatrix `Q[0..m; 0..j]` plus the number of rows `k ≤ m` whose
minor-permutation column strictly exceeds `j` equals `m + 1`. -/
theorem rank_submatrix_add_card_gt_minorPerm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det)
    (m j : Fin n) :
    (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt m.is_lt))
        (Fin.castLE (Nat.succ_le_of_lt j.is_lt))).rank +
      ({k : Fin (m.val + 1) |
          j < minorPerm Q hQ (Fin.castLE (Nat.succ_le_of_lt m.is_lt) k)} : Finset _).card =
      m.val + 1 := by
  set hm₁ : m.val + 1 ≤ n := Nat.succ_le_of_lt m.is_lt
  set hj₁ : j.val + 1 ≤ n := Nat.succ_le_of_lt j.is_lt
  set S : Matrix (Fin (m.val + 1)) (Fin (j.val + 1)) ℝ :=
    Q.submatrix (Fin.castLE hm₁) (Fin.castLE hj₁)
  let L : Matrix (Fin (m.val + 1)) (Fin (m.val + 1)) ℝ :=
    Matrix.of fun r s ↦
      if r = s then 1
      else if hs : s < r then -minorRowComb Q hQ (Fin.castLE hm₁ r) ⟨s.val, hs⟩
      else 0
  have hL_lower : L.IsLowerTriangular := fun r s hrs ↦ by
    have hlt : r < s := hrs
    simp only [L, of_apply, ite_eq_right (ne_of_lt hlt), dite_eq_right (not_lt_of_gt hlt)]
  have hL_det : L.det = 1 := by rw [det_of_isLowerTriangular L hL_lower]; simp [L]
  have hrank_LS : (L * S).rank = S.rank :=
    rank_mul_eq_right_of_isUnit_det L S (by simp [hL_det])
  have hLS_apply : ∀ (r : Fin (m.val + 1)) (c : Fin (j.val + 1)),
      Fin.castLE hj₁ c ≤ minorPerm Q hQ (Fin.castLE hm₁ r) →
        (L * S) r c =
          if Fin.castLE hj₁ c = minorPerm Q hQ (Fin.castLE hm₁ r) then
            minorPivotRatio Q hQ (Fin.castLE hm₁ r)
          else 0 := fun r c hle ↦ by
    set r' : Fin n := Fin.castLE hm₁ r
    set c' : Fin n := Fin.castLE hj₁ c
    have hmul : (L * S) r c = Q r' c' -
        ∑ i : Fin r'.val, minorRowComb Q hQ r' i * Q ⟨i.val, i.is_lt.trans r'.is_lt⟩ c' := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hdiag : L r r * S r c = Q r' c' := by simp [L, S, r', c']
      set emb : Fin r'.val ↪ Fin (m.val + 1) :=
        ⟨fun i ↦ ⟨i.val, i.is_lt.trans r.is_lt⟩,
          fun i₁ i₂ h ↦ Fin.ext (by simpa using congr_arg Fin.val h)⟩
      have hsub : Finset.univ.map emb ⊆ Finset.univ.erase r := fun s hs ↦ by
        rcases Finset.mem_map.mp hs with ⟨i, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt i.is_lt, Finset.mem_univ _⟩
      have hoff : ∑ s ∈ Finset.univ.erase r, L r s * S s c =
          -∑ i : Fin r'.val, minorRowComb Q hQ r' i * Q ⟨i.val, i.is_lt.trans r'.is_lt⟩ c' := by
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_map, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlt : emb i < r := i.is_lt
          simp only [L, S, of_apply, submatrix_apply, ite_eq_right (ne_of_gt hlt),
            dite_eq_left hlt, neg_mul]; rfl
        · intro s hs hnot
          have hne : r ≠ s := (Finset.mem_erase.mp hs).1.symm
          have hnlt : ¬ s < r := fun hlt ↦
            hnot (Finset.mem_map.mpr ⟨⟨s.val, hlt⟩, Finset.mem_univ _, rfl⟩)
          simp only [L, of_apply, ite_eq_right hne, dite_eq_right hnlt, zero_mul]
      rw [hdiag, hoff, sub_eq_add_neg]
    rw [hmul, submatrix_row_eq_minorRowComb_add_minorPivotRatio Q hQ r' c' hle]; ring
  set I : Finset (Fin (m.val + 1)) :=
    {k : Fin (m.val + 1) | minorPerm Q hQ (Fin.castLE hm₁ k) ≤ j}
  have hsupp : Function.support (L * S).row ⊆ ↑I := fun r hr ↦ by
    rw [Function.mem_support] at hr
    by_contra hrI
    have hgt : j < minorPerm Q hQ (Fin.castLE hm₁ r) := by simpa [I] using hrI
    refine hr (funext fun c ↦ ?_)
    have hlt : Fin.castLE hj₁ c < minorPerm Q hQ (Fin.castLE hm₁ r) :=
      lt_of_le_of_lt (Nat.le_of_lt_succ c.is_lt) hgt
    rw [Matrix.row_apply, hLS_apply r c hlt.le, ite_eq_right (ne_of_lt hlt), Pi.zero_apply]
  have hrank_le : (L * S).rank ≤ I.card := rank_le_card_of_support_subset (L * S) I hsupp
  let U_I : Matrix {r // r ∈ I} (Fin (j.val + 1)) ℝ := (L * S).submatrix Subtype.val id
  have hli_UI : LinearIndependent ℝ U_I.row := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro w hw
    by_contra! hne_all
    let T : Finset {r // r ∈ I} := {x : {r // r ∈ I} | w x ≠ 0}
    have hT_ne : T.Nonempty := let ⟨x, hx⟩ := hne_all; ⟨x, by simpa [T] using hx⟩
    let piv : {r // r ∈ I} → Fin (j.val + 1) := fun x ↦
      ⟨(minorPerm Q hQ (Fin.castLE hm₁ x.1)).val,
        Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp x.2).2)⟩
    have hpiv_inj : Function.Injective piv := fun x₁ x₂ h ↦
      Subtype.ext <| Fin.castLE_injective hm₁ <| (minorPerm Q hQ).injective <|
        Fin.ext (by simpa [piv] using congr_arg Fin.val h)
    let c₀ : Fin (j.val + 1) := (T.image piv).min' (hT_ne.image piv)
    rcases Finset.mem_image.mp (Finset.min'_mem _ (hT_ne.image piv)) with ⟨x₀, hx₀T, hpiv_x₀⟩
    have hw_x₀ : w x₀ ≠ 0 := by simpa [T] using hx₀T
    have heval := congr_fun hw c₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
      U_I, submatrix_apply, id_eq] at heval
    have hsum_single : ∑ x : {r // r ∈ I}, w x * (L * S) x.1 c₀ = w x₀ * (L * S) x₀.1 c₀ := by
      refine Finset.sum_eq_single x₀ (fun x _ hx_ne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_univ x₀) hnot)
      by_cases hwx : w x = 0
      · rw [hwx, zero_mul]
      · have hxT : x ∈ T := by simpa [T] using hwx
        have hc₀_lt : c₀ < piv x := lt_of_le_of_ne
          (Finset.min'_le _ (piv x) (Finset.mem_image_of_mem piv hxT))
          (fun heq ↦ hx_ne (hpiv_inj (heq.symm.trans hpiv_x₀.symm)))
        have hcast_lt : Fin.castLE hj₁ c₀ < minorPerm Q hQ (Fin.castLE hm₁ x.1) := hc₀_lt
        rw [hLS_apply x.1 c₀ hcast_lt.le, ite_eq_right (ne_of_lt hcast_lt), mul_zero]
    have hcast_eq : Fin.castLE hj₁ c₀ = minorPerm Q hQ (Fin.castLE hm₁ x₀.1) :=
      Fin.ext (by simpa [piv] using congr_arg Fin.val hpiv_x₀.symm)
    rw [hsum_single, hLS_apply x₀.1 c₀ hcast_eq.le, ite_eq_left hcast_eq] at heval
    exact mul_ne_zero hw_x₀ (minorPivotRatio_ne_zero Q hQ (Fin.castLE hm₁ x₀.1)) heval
  have hrank_ge : I.card ≤ (L * S).rank := by
    rw [← Fintype.card_coe I, ← hli_UI.rank_matrix]
    exact rank_submatrix_le (L * S) Subtype.val id
  have hS_rank : S.rank = I.card := hrank_LS ▸ le_antisymm hrank_le hrank_ge
  rw [hS_rank]
  have hIc : ({k : Fin (m.val + 1) | j < minorPerm Q hQ (Fin.castLE hm₁ k)} : Finset _) =
      Finset.univ.filter (fun k : Fin (m.val + 1) ↦ ¬ (minorPerm Q hQ (Fin.castLE hm₁ k) ≤ j)) := by
    ext k; simp
  rw [congr_arg Finset.card hIc]
  simpa [I] using Finset.card_filter_add_card_filter_not
    (fun k : Fin (m.val + 1) ↦ minorPerm Q hQ (Fin.castLE hm₁ k) ≤ j) (s := Finset.univ)

end SubmatrixRank

/-! ### Leading principal minor criterion and $4 \times 4$ orthogonal example $\mathbf{Q}_1$ -/

section LeadingPrincipalAndExample4

variable {n : ℕ}

/-- For an invertible real $n \times n$ matrix `Q`, the minor permutation `minorPerm Q hQ` is the
identity permutation if and only if every leading principal submatrix `Q[0..k; 0..k]` has nonzero
determinant. -/
theorem minorPerm_eq_refl_iff_leadingPrincipalMinor_det_ne_zero
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) :
    minorPerm Q hQ = Equiv.refl (Fin n) ↔
      ∀ k : Fin n,
        (Q.submatrix (Fin.castLE (Nat.succ_le_of_lt k.is_lt))
          (Fin.castLE (Nat.succ_le_of_lt k.is_lt))).det ≠ 0 := by
  refine ⟨fun hrefl k ↦ ?_, fun hlead ↦ ?_⟩
  · simpa [hrefl] using minorPerm_submatrix_det_ne_zero Q hQ (k.val + 1)
      (Nat.succ_le_of_lt k.is_lt)
  · have hall : ∀ (r : ℕ) (hr : r < n), minorPerm Q hQ ⟨r, hr⟩ = ⟨r, hr⟩ := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        set m : Fin n := ⟨r, hr⟩
        have hprev : (fun i : Fin m.val ↦ minorPerm Q hQ (Fin.castLE m.is_lt.le i)) =
            Fin.castLE m.is_lt.le := funext fun i ↦ ih i.val i.is_lt (i.is_lt.trans hr)
        rw [minorPerm_apply_eq_iff, hprev]
        refine ⟨?_, fun k hk ↦ ?_⟩
        · have hsnoc : Fin.snoc (Fin.castLE m.is_lt.le) m =
              Fin.castLE (Nat.succ_le_of_lt m.is_lt) :=
            funext (Fin.lastCases (by simp; rfl) fun j ↦ by simp)
          rw [hsnoc]; exact hlead m
        · let i₀ : Fin m.val := ⟨k.val, hk⟩
          refine det_zero_of_column_eq (Fin.castSucc_ne_last i₀) fun row ↦ ?_
          rw [submatrix_apply, submatrix_apply, Fin.snoc_castSucc, Fin.snoc_last]; rfl
    exact Equiv.ext fun k ↦ hall k.val k.is_lt

/-- The $4 \times 4$ orthogonal benchmark matrix $\mathbf{Q}_1$ illustrating non-identity minor
permutations and signed pivot ratios. -/
noncomputable def ojaExampleQ1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, √2 / 2, -√3 / 3, √6 / 6],
              ![0, √2 / 2, √3 / 3, -√6 / 6],
              ![-√2 / 2, 0, √6 / 6, √3 / 3],
              ![√2 / 2, 0, √6 / 6, √3 / 3]]

theorem ojaExampleQ1_def :
    ojaExampleQ1 =
      Matrix.of ![![0, √2 / 2, -√3 / 3, √6 / 6],
                  ![0, √2 / 2, √3 / 3, -√6 / 6],
                  ![-√2 / 2, 0, √6 / 6, √3 / 3],
                  ![√2 / 2, 0, √6 / 6, √3 / 3]] := by rfl

private lemma sqrt6_eq_sqrt2_mul_sqrt3 : √6 = √2 * √3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

/-- `ojaExampleQ1` belongs to the real $4 \times 4$ orthogonal group. -/
theorem ojaExampleQ1_mem_orthogonalGroup :
    ojaExampleQ1 ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [ojaExampleQ1, Matrix.mul_apply, Fin.sum_univ_four, sqrt6_eq_sqrt2_mul_sqrt3]
  all_goals ring_nf
  all_goals simp only [h2, h3]
  all_goals norm_num

@[simp, grind =]
theorem det_ojaExampleQ1 : ojaExampleQ1.det = -1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_4 : √2 ^ 4 = 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h2]; norm_num
  rw [det_succ_column ojaExampleQ1 0, Fin.sum_univ_four]
  simp only [ojaExampleQ1, det_fin_three, submatrix_apply, of_apply, sqrt6_eq_sqrt2_mul_sqrt3,
    Fin.succAbove]
  norm_num
  ring_nf
  rw [h2_4]
  norm_num

/-- `ojaExampleQ1` has unit determinant. -/
theorem isUnit_det_ojaExampleQ1 : IsUnit ojaExampleQ1.det := by simp

private lemma det_ojaExampleQ1_three :
    (Matrix.of ![![√2 / 2, -√3 / 3, 0],
                 ![√2 / 2, √3 / 3, 0],
                 ![0, √6 / 6, -√2 / 2]] : Matrix (Fin 3) (Fin 3) ℝ).det = -√3 / 3 := by
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hexp : (Matrix.of ![![√2 / 2, -√3 / 3, 0],
                           ![√2 / 2, √3 / 3, 0],
                           ![0, √6 / 6, -√2 / 2]] : Matrix (Fin 3) (Fin 3) ℝ).det =
      (√2 / 2) * (√3 / 3) * (-√2 / 2) - (-√3 / 3) * (√2 / 2) * (-√2 / 2) := by
    simp [det_fin_three]
  rw [hexp]
  ring_nf
  rw [h2sq]
  ring

/-- On `ojaExampleQ1`, the minor permutation acts by `0 ↦ 1, 1 ↦ 2, 2 ↦ 0, 3 ↦ 3`. -/
theorem minorPerm_ojaExampleQ1 :
    ⇑(minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1) = ![1, 2, 0, 3] := by
  have hsqrt2_ne : √2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h0 : minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 0 = 1 := by
    rw [minorPerm_apply_eq_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [det_fin_one]; dsimp [Fin.snoc]; simp [ojaExampleQ1, hsqrt2_ne]
    · obtain rfl : k = 0 := by omega
      rw [det_fin_one]; dsimp [Fin.snoc]; simp [ojaExampleQ1]
  have h1 : minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 1 = 2 := by
    rw [minorPerm_apply_eq_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [det_fin_two]
      let f : Fin 2 → Fin 4 := Fin.snoc
        (fun i : Fin 1 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
          (Fin.castLE (by decide) i)) 2
      have hf0 : f 0 = 1 := h0
      have hf1 : f 1 = 2 := rfl
      change ojaExampleQ1 0 (f 0) * ojaExampleQ1 1 (f 1) -
          ojaExampleQ1 0 (f 1) * ojaExampleQ1 1 (f 0) ≠ 0
      rw [hf0, hf1]
      have hval : ojaExampleQ1 0 1 * ojaExampleQ1 1 2 - ojaExampleQ1 0 2 * ojaExampleQ1 1 1 =
          √2 / 2 * (√3 / 3) - (-√3 / 3) * (√2 / 2) := by simp [ojaExampleQ1]
      rw [hval]
      have hpos : 0 < √2 * √3 := by positivity
      linarith
    · have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · rw [det_fin_two]
        let f : Fin 2 → Fin 4 := Fin.snoc
          (fun i : Fin 1 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
            (Fin.castLE (by decide) i)) 0
        have hf0 : f 0 = 1 := h0
        have hf1 : f 1 = 0 := rfl
        change ojaExampleQ1 0 (f 0) * ojaExampleQ1 1 (f 1) -
            ojaExampleQ1 0 (f 1) * ojaExampleQ1 1 (f 0) = 0
        rw [hf0, hf1]; simp [ojaExampleQ1]
      · rw [det_fin_two]
        let f : Fin 2 → Fin 4 := Fin.snoc
          (fun i : Fin 1 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
            (Fin.castLE (by decide) i)) 1
        have hf0 : f 0 = 1 := h0
        have hf1 : f 1 = 1 := rfl
        change ojaExampleQ1 0 (f 0) * ojaExampleQ1 1 (f 1) -
            ojaExampleQ1 0 (f 1) * ojaExampleQ1 1 (f 0) = 0
        rw [hf0, hf1]; simp [ojaExampleQ1]
  have h2 : minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 2 = 0 := by
    rw [minorPerm_apply_eq_iff]
    refine ⟨?_, fun k hk ↦ absurd hk (Fin.not_lt_zero k)⟩
    let f : Fin 3 → Fin 4 := Fin.snoc
      (fun i : Fin 2 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
        (Fin.castLE (by decide) i)) 0
    have hf : f = ![1, 2, 0] := by
      funext c; fin_cases c
      · exact h0
      · exact h1
      · rfl
    have hsub : ojaExampleQ1.submatrix (Fin.castLE (by decide)) f =
        Matrix.of ![![√2 / 2, -√3 / 3, 0],
                    ![√2 / 2, √3 / 3, 0],
                    ![0, √6 / 6, -√2 / 2]] := by
      rw [hf]
      ext r c; fin_cases r <;> fin_cases c <;> simp [ojaExampleQ1]
    change (ojaExampleQ1.submatrix (Fin.castLE (by decide)) f).det ≠ 0
    rw [hsub, det_ojaExampleQ1_three]
    have hpos : 0 < √3 / 3 := by positivity
    linarith
  have h3 : minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 3 = 3 := by
    set σ := minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
    have hne0 : σ 3 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
    have hne1 : σ 3 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    have hne2 : σ 3 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans h1.symm)) (by decide)
    omega
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

@[simp, grind =]
theorem minorPerm_ojaExampleQ1_zero :
    minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 0 = 1 := by
  simpa using congr_fun minorPerm_ojaExampleQ1 0

@[simp, grind =]
theorem minorPerm_ojaExampleQ1_one :
    minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 1 = 2 := by
  simpa using congr_fun minorPerm_ojaExampleQ1 1

@[simp, grind =]
theorem minorPerm_ojaExampleQ1_two :
    minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 2 = 0 := by
  simpa using congr_fun minorPerm_ojaExampleQ1 2

@[simp, grind =]
theorem minorPerm_ojaExampleQ1_three :
    minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 3 = 3 := by
  simpa using congr_fun minorPerm_ojaExampleQ1 3

private lemma ojaExampleQ1_sub2_eq :
    ojaExampleQ1.submatrix (Fin.castLE (by decide))
      (fun i : Fin 2 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 (Fin.castLE (by decide) i)) =
      Matrix.of ![![√2 / 2, -√3 / 3], ![√2 / 2, √3 / 3]] := by
  have hf : (fun i : Fin 2 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
      (Fin.castLE (by decide) i)) = ![1, 2] := by
    funext i; fin_cases i <;> simp
  rw [hf]
  ext r c; fin_cases r <;> fin_cases c <;> simp [ojaExampleQ1]

private lemma ojaExampleQ1_sub3_eq :
    ojaExampleQ1.submatrix (Fin.castLE (by decide))
      (fun i : Fin 3 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 (Fin.castLE (by decide) i)) =
      Matrix.of ![![√2 / 2, -√3 / 3, 0],
                  ![√2 / 2, √3 / 3, 0],
                  ![0, √6 / 6, -√2 / 2]] := by
  have hf : (fun i : Fin 3 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
      (Fin.castLE (by decide) i)) = ![1, 2, 0] := by
    funext i; fin_cases i <;> simp
  rw [hf]
  ext r c; fin_cases r <;> fin_cases c <;> simp [ojaExampleQ1]

/-- The first pivot ratio $z_1$ of `ojaExampleQ1` equals $\sqrt{2}/2$. -/
theorem minorPivotRatio_ojaExampleQ1_zero :
    minorPivotRatio ojaExampleQ1 isUnit_det_ojaExampleQ1 0 = √2 / 2 := by
  rw [minorPivotRatio_zero, minorPerm_ojaExampleQ1_zero]; simp [ojaExampleQ1]

/-- The first pivot ratio $z_1$ of `ojaExampleQ1` is strictly positive. -/
theorem minorPivotRatio_ojaExampleQ1_zero_pos :
    0 < minorPivotRatio ojaExampleQ1 isUnit_det_ojaExampleQ1 0 := by
  rw [minorPivotRatio_ojaExampleQ1_zero]; positivity

/-- The second pivot ratio $z_2$ of `ojaExampleQ1` equals $2\sqrt{3}/3$. -/
theorem minorPivotRatio_ojaExampleQ1_one :
    minorPivotRatio ojaExampleQ1 isUnit_det_ojaExampleQ1 1 = 2 * √3 / 3 := by
  have hsqrt2_ne : √2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsub1 : ojaExampleQ1.submatrix (Fin.castLE (by decide))
      (fun i : Fin 1 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1 (Fin.castLE (by decide) i)) =
      Matrix.of ![![√2 / 2]] := by
    have hf : (fun i : Fin 1 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
        (Fin.castLE (by decide) i)) = ![1] := by
      funext i; fin_cases i; simp
    rw [hf]
    ext r c; fin_cases r; fin_cases c; simp [ojaExampleQ1]
  change (ojaExampleQ1.submatrix (Fin.castLE (by decide))
      (fun i : Fin 2 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
        (Fin.castLE (by decide) i))).det /
    (ojaExampleQ1.submatrix (Fin.castLE (by decide))
      (fun i : Fin 1 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
        (Fin.castLE (by decide) i))).det = 2 * √3 / 3
  rw [ojaExampleQ1_sub2_eq, hsub1, det_fin_two, det_fin_one]
  simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hsqrt2_ne]; ring

/-- The second pivot ratio $z_2$ of `ojaExampleQ1` is strictly positive. -/
theorem minorPivotRatio_ojaExampleQ1_one_pos :
    0 < minorPivotRatio ojaExampleQ1 isUnit_det_ojaExampleQ1 1 := by
  rw [minorPivotRatio_ojaExampleQ1_one]; positivity

/-- The third pivot ratio $z_3$ of `ojaExampleQ1` equals $-\sqrt{2}/2$. -/
theorem minorPivotRatio_ojaExampleQ1_two :
    minorPivotRatio ojaExampleQ1 isUnit_det_ojaExampleQ1 2 = -√2 / 2 := by
  have hsqrt2_ne : √2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt3_ne : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change (ojaExampleQ1.submatrix (Fin.castLE (by decide))
      (fun i : Fin 3 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
        (Fin.castLE (by decide) i))).det /
    (ojaExampleQ1.submatrix (Fin.castLE (by decide))
      (fun i : Fin 2 ↦ minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
        (Fin.castLE (by decide) i))).det = -√2 / 2
  rw [ojaExampleQ1_sub3_eq, det_ojaExampleQ1_three, ojaExampleQ1_sub2_eq, det_fin_two]
  simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hsqrt2_ne, hsqrt3_ne]
  ring_nf; rw [h2sq]; ring

/-- The third pivot ratio $z_3$ of `ojaExampleQ1` is strictly negative. -/
theorem minorPivotRatio_ojaExampleQ1_two_neg :
    minorPivotRatio ojaExampleQ1 isUnit_det_ojaExampleQ1 2 < 0 := by
  rw [minorPivotRatio_ojaExampleQ1_two]
  have hpos : 0 < √2 / 2 := by positivity
  linarith

/-- The fourth pivot ratio $z_4$ of `ojaExampleQ1` equals $\sqrt{3}$. -/
theorem minorPivotRatio_ojaExampleQ1_three :
    minorPivotRatio ojaExampleQ1 isUnit_det_ojaExampleQ1 3 = √3 := by
  have hsqrt3_ne : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h3sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set σ := minorPerm ojaExampleQ1 isUnit_det_ojaExampleQ1
  have hσ_eq : σ = Equiv.swap 0 1 * Equiv.swap 1 2 := by
    apply Equiv.ext; intro i
    have hi := congr_fun minorPerm_ojaExampleQ1 i
    rw [show σ i = ![1, 2, 0, 3] i from hi]
    fin_cases i <;> decide
  have hnum : (ojaExampleQ1.submatrix (Fin.castLE (by decide))
      (fun i : Fin 4 ↦ σ (Fin.castLE (by decide) i))).det = -1 := by
    have hsub : ojaExampleQ1.submatrix (Fin.castLE (by decide))
        (fun i : Fin 4 ↦ σ (Fin.castLE (by decide) i)) = ojaExampleQ1.submatrix id σ := by
      ext r c
      dsimp only [submatrix_apply, id_eq]
      have hr : Fin.castLE (by decide) r = r := Fin.ext rfl
      have hc : Fin.castLE (by decide) c = c := Fin.ext rfl
      rw [hr, hc]
    rw [hsub, det_permute', hσ_eq, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp [det_ojaExampleQ1]
  change (ojaExampleQ1.submatrix (Fin.castLE (by decide))
      (fun i : Fin 4 ↦ σ (Fin.castLE (by decide) i))).det /
    (ojaExampleQ1.submatrix (Fin.castLE (by decide))
      (fun i : Fin 3 ↦ σ (Fin.castLE (by decide) i))).det = √3
  rw [hnum, ojaExampleQ1_sub3_eq, det_ojaExampleQ1_three]
  field_simp [hsqrt3_ne]
  ring_nf; rw [h3sq]

/-- The fourth pivot ratio $z_4$ of `ojaExampleQ1` is strictly positive. -/
theorem minorPivotRatio_ojaExampleQ1_three_pos :
    0 < minorPivotRatio ojaExampleQ1 isUnit_det_ojaExampleQ1 3 := by
  rw [minorPivotRatio_ojaExampleQ1_three]; positivity

end LeadingPrincipalAndExample4

end Papers.arxiv_2202_11308

end
