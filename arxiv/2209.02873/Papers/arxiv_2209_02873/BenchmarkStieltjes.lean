module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v1),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.SpecialPDEs

import Papers.arxiv_2209_02873.BenchmarkNormY

/-!
# Symmetrized Matrix `Y * Xᵀ + X * Yᵀ` and Stieltjes Sign Structure

Definition, symmetry, exact entrywise formula, and Stieltjes sign structure (positive diagonal,
nonpositive off-diagonal entries) for `symmPartXY paperBenchmarkPDE N dv = Y * Xᵀ + X * Yᵀ`
for all `N ≥ 2` and `dv > 0`.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `symmPartXY`, `symmPartXY_def`, `symmPartXY_isHermitian`, `symmPartXY_apply`,
  `paperBenchmarkPDE_symmPartXY_stieltjes`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 5:
  - Symmetrized congruence operator `Y * Xᵀ + X * Yᵀ` supporting all-`N` stability and
    conditioning for the Section 5 benchmark (`a(z) = z + 1`, `b(z) = (z + 1)^2` on `[0, 1]`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_02873

open scoped BigOperators Matrix

/-! ### 1. All-`N` Positivity of `Y * Xᵀ + X * Yᵀ` and Unconditional Stability -/

section BenchmarkAllNPosDef

/-- The symmetrized matrix `Y * Xᵀ + X * Yᵀ` for a `CompactConvDiffPDE`. -/
noncomputable def symmPartXY (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  P.compactMatY N dv * (P.compactMatX N dv)ᵀ + P.compactMatX N dv * (P.compactMatY N dv)ᵀ

/-- Definitional expansion of `symmPartXY`. -/
theorem symmPartXY_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    symmPartXY P N dv =
      P.compactMatY N dv * (P.compactMatX N dv)ᵀ + P.compactMatX N dv * (P.compactMatY N dv)ᵀ :=
  by rfl

/-- `symmPartXY P N dv` is symmetric (`IsHermitian` over `ℝ`). -/
theorem symmPartXY_isHermitian (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    (symmPartXY P N dv).IsHermitian := by
  rw [symmPartXY_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, add_comm]

private lemma tridiagonal_mul_transpose_add_apply {n : ℕ}
    (ax bx cx ay by_ cy : ℕ → ℝ) (i j : Fin n) :
    (Matrix.tridiagonalMatrix ay by_ cy n * (Matrix.tridiagonalMatrix ax bx cx n)ᵀ +
      Matrix.tridiagonalMatrix ax bx cx n * (Matrix.tridiagonalMatrix ay by_ cy n)ᵀ) i j =
      if i = j then
        (if 0 < i.1 then 2 * (ay (i.1 - 1) * ax (i.1 - 1)) else 0) +
          2 * (by_ i.1 * bx i.1) +
          (if i.1 + 1 < n then 2 * (cy i.1 * cx i.1) else 0)
      else if i.1 + 1 = j.1 then
        by_ i.1 * ax i.1 + bx i.1 * ay i.1 + cy i.1 * bx (i.1 + 1) + cx i.1 * by_ (i.1 + 1)
      else if j.1 + 1 = i.1 then
        by_ j.1 * ax j.1 + bx j.1 * ay j.1 + cy j.1 * bx (j.1 + 1) + cx j.1 * by_ (j.1 + 1)
      else if i.1 + 2 = j.1 then
        cy i.1 * ax (i.1 + 1) + cx i.1 * ay (i.1 + 1)
      else if j.1 + 2 = i.1 then
        cy j.1 * ax (j.1 + 1) + cx j.1 * ay (j.1 + 1)
      else 0 := by
  let TX := Matrix.tridiagonalMatrix ax bx cx n
  let TY := Matrix.tridiagonalMatrix ay by_ cy n
  have hrowX : ∀ r k : Fin n, TX r k =
      if k.1 + 1 = r.1 then ax k.1
      else if k.1 = r.1 then bx k.1
      else if r.1 + 1 = k.1 then cx r.1 else 0 := fun r k ↦ by
    change Matrix.tridiagonalMatrix ax bx cx n r k = _
    rw [Matrix.tridiagonalMatrix_apply]
    split_ifs <;> first | rfl | omega | exact congrArg _ (by omega)
  have hrowY : ∀ r k : Fin n, TY r k =
      if k.1 + 1 = r.1 then ay k.1
      else if k.1 = r.1 then by_ k.1
      else if r.1 + 1 = k.1 then cy r.1 else 0 := fun r k ↦ by
    change Matrix.tridiagonalMatrix ay by_ cy n r k = _
    rw [Matrix.tridiagonalMatrix_apply]
    split_ifs <;> first | rfl | omega | exact congrArg _ (by omega)
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  change (∑ k : Fin n, TY i k * TX j k) + (∑ k : Fin n, TX i k * TY j k) = _
  rw [← Finset.sum_add_distrib]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hterm : ∀ k : Fin n, TY i k * TX i k + TX i k * TY i k =
        (if k.1 + 1 = i.1 then 2 * (ay k.1 * ax k.1)
          else if k.1 = i.1 then 2 * (by_ k.1 * bx k.1)
          else if i.1 + 1 = k.1 then 2 * (cy i.1 * cx i.1) else 0) := fun k ↦ by
      rw [hrowX i k, hrowY i k]; split_ifs <;> ring
    simp_rw [hterm]
    have hsplit : (∑ k : Fin n, if k.1 + 1 = i.1 then 2 * (ay k.1 * ax k.1)
        else if k.1 = i.1 then 2 * (by_ k.1 * bx k.1)
        else if i.1 + 1 = k.1 then 2 * (cy i.1 * cx i.1) else 0) =
        (∑ k : Fin n, if k.1 + 1 = i.1 then 2 * (ay k.1 * ax k.1) else 0) +
        (∑ k : Fin n, if k.1 = i.1 then 2 * (by_ k.1 * bx k.1) else 0) +
        (∑ k : Fin n, if i.1 + 1 = k.1 then 2 * (cy i.1 * cx i.1) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> first | omega | ring
    rw [hsplit]
    have s1 : (∑ k : Fin n, if k.1 + 1 = i.1 then 2 * (ay k.1 * ax k.1) else 0) =
        if 0 < i.1 then 2 * (ay (i.1 - 1) * ax (i.1 - 1)) else 0 := by
      split_ifs with h0
      · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · simp [Nat.sub_add_cancel h0]
        · intro k _ hk
          split_ifs with hk1 <;> [exact (hk (Fin.ext (by dsimp only; omega))).elim; rfl]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · refine Finset.sum_eq_zero fun k _ ↦ ?_; split_ifs with hk1 <;> [omega; rfl]
    have s2 : (∑ k : Fin n, if k.1 = i.1 then 2 * (by_ k.1 * bx k.1) else 0) =
        2 * (by_ i.1 * bx i.1) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; split_ifs with hk1 <;> [exact (hk (Fin.ext hk1)).elim; rfl]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have s3 : (∑ k : Fin n, if i.1 + 1 = k.1 then 2 * (cy i.1 * cx i.1) else 0) =
        if i.1 + 1 < n then 2 * (cy i.1 * cx i.1) else 0 := by
      split_ifs with hlt
      · rw [Finset.sum_eq_single ⟨i.1 + 1, hlt⟩]
        · simp
        · intro k _ hk
          split_ifs with hk1 <;> [exact (hk (Fin.ext (by dsimp only; omega))).elim; rfl]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · refine Finset.sum_eq_zero fun k _ ↦ ?_; split_ifs with hk1 <;> [omega; rfl]
    rw [s1, s2, s3]
  · simp only [hij, ↓reduceIte]
    have hadj : ∀ u v : Fin n, u.1 + 1 = v.1 →
        (∑ k : Fin n, (TY u k * TX v k + TX u k * TY v k)) =
          by_ u.1 * ax u.1 + bx u.1 * ay u.1 +
            cy u.1 * bx (u.1 + 1) + cx u.1 * by_ (u.1 + 1) := by
      intro u v huv
      have hterm : ∀ k : Fin n, TY u k * TX v k + TX u k * TY v k =
          (if k.1 = u.1 then by_ u.1 * ax u.1 + bx u.1 * ay u.1
            else if k.1 = u.1 + 1 then
              cy u.1 * bx (u.1 + 1) + cx u.1 * by_ (u.1 + 1)
            else 0) := fun k ↦ by
        rw [hrowX u k, hrowX v k, hrowY u k, hrowY v k]
        by_cases hku : k.1 = u.1
        · simp only [hku, huv, ↓reduceIte]
          split_ifs <;> first | omega | ring
        · by_cases hkv : k.1 = u.1 + 1
          · simp only [hkv, ← huv, ↓reduceIte]
            split_ifs <;> first | omega | ring
          · simp only [hku, hkv, ↓reduceIte]
            split_ifs <;> first | omega | ring
      simp_rw [hterm]
      have hsum_split : (∑ k : Fin n, if k.1 = u.1 then by_ u.1 * ax u.1 + bx u.1 * ay u.1
          else if k.1 = u.1 + 1 then
            cy u.1 * bx (u.1 + 1) + cx u.1 * by_ (u.1 + 1)
          else 0) =
          (∑ k : Fin n, if k.1 = u.1 then by_ u.1 * ax u.1 + bx u.1 * ay u.1 else 0) +
          (∑ k : Fin n, if k.1 = u.1 + 1 then
            cy u.1 * bx (u.1 + 1) + cx u.1 * by_ (u.1 + 1) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> first | omega | ring
      rw [hsum_split]
      have s1 : (∑ k : Fin n, if k.1 = u.1 then by_ u.1 * ax u.1 + bx u.1 * ay u.1 else 0) =
          by_ u.1 * ax u.1 + bx u.1 * ay u.1 := by
        rw [Finset.sum_eq_single u] <;> [simp; intro k _ hk; intro hk]
        · split_ifs with hk1 <;> [exact (hk (Fin.ext hk1)).elim; rfl]
        · exact (hk (Finset.mem_univ _)).elim
      have s2 : (∑ k : Fin n, if k.1 = u.1 + 1 then
          cy u.1 * bx (u.1 + 1) + cx u.1 * by_ (u.1 + 1) else 0) =
          cy u.1 * bx (u.1 + 1) + cx u.1 * by_ (u.1 + 1) := by
        rw [Finset.sum_eq_single v]
        · simp [huv]
        · intro k _ hk; split_ifs with hk1 <;> [exact (hk (Fin.ext (by omega))).elim; rfl]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [s1, s2]; ring
    have hadj2 : ∀ u v : Fin n, u.1 + 2 = v.1 →
        (∑ k : Fin n, (TY u k * TX v k + TX u k * TY v k)) =
          cy u.1 * ax (u.1 + 1) + cx u.1 * ay (u.1 + 1) := by
      intro u v huv
      rw [Finset.sum_eq_single ⟨u.1 + 1, by omega⟩]
      · rw [hrowX u ⟨u.1 + 1, by omega⟩, hrowX v ⟨u.1 + 1, by omega⟩,
          hrowY u ⟨u.1 + 1, by omega⟩, hrowY v ⟨u.1 + 1, by omega⟩]
        dsimp only
        split_ifs <;> first | omega | ring
      · intro k _ hk
        rw [hrowX u k, hrowX v k, hrowY u k, hrowY v k]
        have hk' : k.1 ≠ u.1 + 1 := fun h ↦ hk (Fin.ext h)
        split_ifs <;> first | omega | ring
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    by_cases h1 : i.1 + 1 = j.1
    · simp only [h1, ↓reduceIte]; rw [← h1]; exact hadj i j h1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j.1 + 1 = i.1
      · simp only [h2, ↓reduceIte]
        rw [Finset.sum_congr rfl fun k _ ↦ show TY i k * TX j k + TX i k * TY j k =
            TY j k * TX i k + TX j k * TY i k by ring, ← h2]
        exact hadj j i h2
      · simp only [h2, ↓reduceIte]
        by_cases h3 : i.1 + 2 = j.1
        · simp only [h3, ↓reduceIte]; exact hadj2 i j h3
        · simp only [h3, ↓reduceIte]
          by_cases h4 : j.1 + 2 = i.1
          · simp only [h4, ↓reduceIte]
            rw [Finset.sum_congr rfl fun k _ ↦ show TY i k * TX j k + TX i k * TY j k =
                TY j k * TX i k + TX j k * TY i k by ring]
            exact hadj2 j i h4
          · simp only [h4, ↓reduceIte]
            have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [hrowX i k, hrowX j k, hrowY i k, hrowY j k]
            split_ifs <;> first | omega | ring

/-- Entrywise formula for `symmPartXY P N dv`. -/
theorem symmPartXY_apply (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i j : Fin (N - 1)) :
    symmPartXY P N dv i j =
      if i = j then
        (if 0 < i.1 then 2 * (P.lCoeff N (i.1 + 1) * P.pCoeff N dv (i.1 + 1)) else 0) +
          2 * (P.mCoeff N (i.1 + 1) * P.qCoeff N dv (i.1 + 1)) +
          (if i.1 + 1 < N - 1 then 2 * (P.nCoeff N (i.1 + 1) * P.rCoeff N dv (i.1 + 1)) else 0)
      else if i.1 + 1 = j.1 then
        P.mCoeff N (i.1 + 1) * P.pCoeff N dv (i.1 + 2) +
          P.qCoeff N dv (i.1 + 1) * P.lCoeff N (i.1 + 2) +
          P.nCoeff N (i.1 + 1) * P.qCoeff N dv (i.1 + 2) +
          P.rCoeff N dv (i.1 + 1) * P.mCoeff N (i.1 + 2)
      else if j.1 + 1 = i.1 then
        P.mCoeff N (j.1 + 1) * P.pCoeff N dv (j.1 + 2) +
          P.qCoeff N dv (j.1 + 1) * P.lCoeff N (j.1 + 2) +
          P.nCoeff N (j.1 + 1) * P.qCoeff N dv (j.1 + 2) +
          P.rCoeff N dv (j.1 + 1) * P.mCoeff N (j.1 + 2)
      else if i.1 + 2 = j.1 then
        P.nCoeff N (i.1 + 1) * P.pCoeff N dv (i.1 + 3) +
          P.rCoeff N dv (i.1 + 1) * P.lCoeff N (i.1 + 3)
      else if j.1 + 2 = i.1 then
        P.nCoeff N (j.1 + 1) * P.pCoeff N dv (j.1 + 3) +
          P.rCoeff N dv (j.1 + 1) * P.lCoeff N (j.1 + 3)
      else 0 := by
  rw [symmPartXY_def, CompactConvDiffPDE.compactMatX_def, CompactConvDiffPDE.compactMatY_def]
  rw [tridiagonal_mul_transpose_add_apply]
  by_cases h0 : i = j
  · subst h0
    simp only [↓reduceIte]
    congr 1
    congr 1
    by_cases hpos : 0 < i.1
    · simp only [hpos, ↓reduceIte, show i.1 - 1 + 2 = i.1 + 1 by omega]
    · simp only [hpos, ↓reduceIte]
  · simp only [h0, ↓reduceIte]

/-- Stieltjes sign structure for `symmPartXY paperBenchmarkPDE N dv` when `N ≥ 2`, `dv > 0`:
diagonal entries are strictly positive and all off-diagonal entries are nonpositive. -/
theorem paperBenchmarkPDE_symmPartXY_stieltjes {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : 0 < dv) :
    (∀ i : Fin (N - 1), 0 < symmPartXY paperBenchmarkPDE N dv i i) ∧
      (∀ i j : Fin (N - 1), i ≠ j → symmPartXY paperBenchmarkPDE N dv i j ≤ 0) := by
  have hN0 : 0 < N := by omega
  have hdiag : ∀ i : Fin (N - 1), 0 < symmPartXY paperBenchmarkPDE N dv i i := fun i ↦ by
    rw [symmPartXY_apply]; simp only [↓reduceIte]
    have hi1 : 1 ≤ i.1 + 1 := Nat.succ_pos _
    let u : ℝ := ((i.1 + 1 : ℕ) : ℝ) + N
    have hu3 : 3 ≤ u := by
      have h1 : (1 : ℝ) ≤ (i.1 + 1 : ℕ) := by exact_mod_cast hi1
      have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      dsimp [u]; linarith
    have hl := paperBenchmarkPDE_lCoeff hN0 hi1
    have hm := paperBenchmarkPDE_mCoeff hN0 hi1
    have hn := paperBenchmarkPDE_nCoeff hN0 hi1
    have hp := paperBenchmarkPDE_pCoeff hN0 hi1 dv
    have hq := paperBenchmarkPDE_qCoeff N (i.1 + 1) dv
    have hr := paperBenchmarkPDE_rCoeff hN0 hi1 dv
    dsimp only at hl hm hn
    change _ at hp hr
    have hu0 : u ≠ 0 := by linarith
    have hpl_neg : 2 * (paperBenchmarkPDE.lCoeff N (i.1 + 1) *
        paperBenchmarkPDE.pCoeff N dv (i.1 + 1)) < 0 := by
      rw [hl, hp]
      have hnum : 0 < (12 * u ^ 2 - 5) * (2 * u + 1) * (2 * u + 5) := by
        have : 0 < 12 * u ^ 2 - 5 := by nlinarith
        have : 0 < 2 * u + 1 := by linarith
        have : 0 < 2 * u + 5 := by linarith
        positivity
      have heq : 2 * (-((12 * u ^ 2 - 5) * (2 * u + 1)) / (24 * u) *
          ((2 * u + 5) / (24 * dv * u))) =
          -(2 * ((12 * u ^ 2 - 5) * (2 * u + 1) * (2 * u + 5))) / (576 * dv * u ^ 2) := by
        field_simp; ring
      rw [heq]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hrn_neg : 2 * (paperBenchmarkPDE.nCoeff N (i.1 + 1) *
        paperBenchmarkPDE.rCoeff N dv (i.1 + 1)) < 0 := by
      rw [hn, hr]
      have hnum : 0 < (12 * u ^ 2 - 5) * (2 * u - 1) * (2 * u - 5) := by
        have : 0 < 12 * u ^ 2 - 5 := by nlinarith
        have : 0 < 2 * u - 1 := by linarith
        have : 0 < 2 * u - 5 := by linarith
        positivity
      have heq : 2 * (-((12 * u ^ 2 - 5) * (2 * u - 1)) / (24 * u) *
          ((2 * u - 5) / (24 * dv * u))) =
          -(2 * ((12 * u ^ 2 - 5) * (2 * u - 1) * (2 * u - 5))) / (576 * dv * u ^ 2) := by
        field_simp; ring
      rw [heq]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hfull_pos : 0 < 2 * (paperBenchmarkPDE.lCoeff N (i.1 + 1) *
          paperBenchmarkPDE.pCoeff N dv (i.1 + 1)) +
        2 * (paperBenchmarkPDE.mCoeff N (i.1 + 1) * paperBenchmarkPDE.qCoeff N dv (i.1 + 1)) +
        2 * (paperBenchmarkPDE.nCoeff N (i.1 + 1) *
          paperBenchmarkPDE.rCoeff N dv (i.1 + 1)) := by
      rw [hl, hm, hn, hp, hq, hr]
      have heq : 2 * (-((12 * u ^ 2 - 5) * (2 * u + 1)) / (24 * u) *
            ((2 * u + 5) / (24 * dv * u))) +
          2 * ((12 * u ^ 2 - 5) / 6 * (5 / (6 * dv))) +
          2 * (-((12 * u ^ 2 - 5) * (2 * u - 1)) / (24 * u) *
            ((2 * u - 5) / (24 * dv * u))) =
          (2 * (12 * u ^ 2 - 5) * (72 * u ^ 2 - 10)) / (576 * dv * u ^ 2) := by
        field_simp; ring
      rw [heq]
      have h1 : 0 < 12 * u ^ 2 - 5 := by nlinarith
      have h2 : 0 < 72 * u ^ 2 - 10 := by nlinarith
      positivity
    have h1 : 2 * (paperBenchmarkPDE.lCoeff N (i.1 + 1) *
          paperBenchmarkPDE.pCoeff N dv (i.1 + 1)) ≤
        if 0 < i.1 then 2 * (paperBenchmarkPDE.lCoeff N (i.1 + 1) *
          paperBenchmarkPDE.pCoeff N dv (i.1 + 1)) else 0 := by
      split_ifs <;> [exact le_rfl; exact hpl_neg.le]
    have h2 : 2 * (paperBenchmarkPDE.nCoeff N (i.1 + 1) *
          paperBenchmarkPDE.rCoeff N dv (i.1 + 1)) ≤
        if i.1 + 1 < N - 1 then 2 * (paperBenchmarkPDE.nCoeff N (i.1 + 1) *
          paperBenchmarkPDE.rCoeff N dv (i.1 + 1)) else 0 := by
      split_ifs <;> [exact le_rfl; exact hrn_neg.le]
    linarith
  have hadj : ∀ (k : Fin (N - 1)) (hk : k.1 + 1 < N - 1),
      symmPartXY paperBenchmarkPDE N dv k ⟨k.1 + 1, hk⟩ < 0 := fun k hk ↦ by
    rw [symmPartXY_apply]
    have hne : k ≠ ⟨k.1 + 1, hk⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp only; omega)
    simp only [hne, ↓reduceIte]
    have hk1 : 1 ≤ k.1 + 1 := Nat.succ_pos _
    have hk2 : 1 ≤ k.1 + 2 := by omega
    let u : ℝ := ((k.1 + 1 : ℕ) : ℝ) + N
    have hu3 : 3 ≤ u := by
      have h1 : (1 : ℝ) ≤ (k.1 + 1 : ℕ) := by exact_mod_cast hk1
      have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      dsimp [u]; linarith
    have hu1 : ((k.1 + 2 : ℕ) : ℝ) + N = u + 1 := by dsimp [u]; push_cast; ring
    have hm1 := paperBenchmarkPDE_mCoeff hN0 hk1
    have hn1 := paperBenchmarkPDE_nCoeff hN0 hk1
    have hq1 := paperBenchmarkPDE_qCoeff N (k.1 + 1) dv
    have hr1 := paperBenchmarkPDE_rCoeff hN0 hk1 dv
    have hl2 := paperBenchmarkPDE_lCoeff hN0 hk2
    have hm2 := paperBenchmarkPDE_mCoeff hN0 hk2
    have hp2 := paperBenchmarkPDE_pCoeff hN0 hk2 dv
    have hq2 := paperBenchmarkPDE_qCoeff N (k.1 + 2) dv
    dsimp only at hm1 hn1 hl2 hm2
    change _ at hr1 hp2
    rw [hm1, hn1, hq1, hr1, hl2, hm2, hp2, hq2, hu1]
    have hu0 : u ≠ 0 := by linarith
    have hu10 : u + 1 ≠ 0 := by linarith
    have heq : (12 * u ^ 2 - 5) / 6 * ((2 * (u + 1) + 5) / (24 * dv * (u + 1))) +
        5 / (6 * dv) * (-((12 * (u + 1) ^ 2 - 5) * (2 * (u + 1) + 1)) / (24 * (u + 1))) +
        -((12 * u ^ 2 - 5) * (2 * u - 1)) / (24 * u) * (5 / (6 * dv)) +
        (2 * u - 5) / (24 * dv * u) * ((12 * (u + 1) ^ 2 - 5) / 6) =
        -(768 * u ^ 4 + 1536 * u ^ 3 + 1792 * u ^ 2 + 1024 * u + 240) /
          (576 * dv * u * (u + 1)) := by
      field_simp; ring
    rw [heq]
    have hpos_num : 0 < 768 * u ^ 4 + 1536 * u ^ 3 + 1792 * u ^ 2 + 1024 * u + 240 := by
      have : 0 < u := by linarith
      positivity
    have hpos_den : 0 < 576 * dv * u * (u + 1) := by
      have : 0 < u := by linarith
      positivity
    exact div_neg_of_neg_of_pos (by linarith) hpos_den
  have hnext2 : ∀ (k : Fin (N - 1)) (hk : k.1 + 2 < N - 1),
      symmPartXY paperBenchmarkPDE N dv k ⟨k.1 + 2, hk⟩ < 0 := fun k hk ↦ by
    rw [symmPartXY_apply]
    have hne : k ≠ ⟨k.1 + 2, hk⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp only; omega)
    simp only [hne, ↓reduceIte, show ¬ (k.1 + 1 = k.1 + 2) by omega,
      show ¬ (k.1 + 2 + 1 = k.1) by omega]
    have hn1 := (paperBenchmarkPDE_lmn_signs hN (Nat.succ_pos k.1)).2.2
    have hl3 := (paperBenchmarkPDE_lmn_signs hN (by omega : 1 ≤ k.1 + 3)).1
    have hp3 : 0 < paperBenchmarkPDE.pCoeff N dv (k.1 + 3) := by
      rw [paperBenchmarkPDE_pCoeff hN0 (by omega : 1 ≤ k.1 + 3) dv]; positivity
    have hr1 : 0 < paperBenchmarkPDE.rCoeff N dv (k.1 + 1) := by
      rw [paperBenchmarkPDE_rCoeff hN0 (Nat.succ_pos k.1) dv]
      have h1 : (1 : ℝ) ≤ (k.1 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k.1
      have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hnum : 0 < 2 * (((k.1 + 1 : ℕ) : ℝ) + N) - 5 := by linarith
      positivity
    exact add_neg (mul_neg_of_neg_of_pos hn1 hp3) (mul_neg_of_pos_of_neg hr1 hl3)
  refine ⟨hdiag, fun i j hij ↦ ?_⟩
  have hsym : symmPartXY paperBenchmarkPDE N dv i j = symmPartXY paperBenchmarkPDE N dv j i := by
    have hh := congr_fun (congr_fun (symmPartXY_isHermitian paperBenchmarkPDE N dv).eq i) j
    simpa [Matrix.conjTranspose_apply] using hh.symm
  by_cases h1 : i.1 + 1 = j.1
  · have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
    rw [hjeq]; exact (hadj i (by omega)).le
  · by_cases h2 : j.1 + 1 = i.1
    · have hieq : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h2.symm
      rw [hsym, hieq]; exact (hadj j (by omega)).le
    · by_cases h3 : i.1 + 2 = j.1
      · have hjeq : j = ⟨i.1 + 2, by omega⟩ := Fin.ext h3.symm
        rw [hjeq]; exact (hnext2 i (by omega)).le
      · by_cases h4 : j.1 + 2 = i.1
        · have hieq : i = ⟨j.1 + 2, by omega⟩ := Fin.ext h4.symm
          rw [hsym, hieq]; exact (hnext2 j (by omega)).le
        · rw [symmPartXY_apply]
          simp only [hij, ↓reduceIte, h1, h2, h3, h4, le_refl]

end BenchmarkAllNPosDef

end Papers.arxiv_2209_02873
