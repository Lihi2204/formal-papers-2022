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

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.SpecialPDEs

/-!
# Gram Matrix `X * Xᵀ`, Exact Entrywise Formula, and `Y` `ℓ¹`-Sums

Exact entrywise characterization of the Gram matrix `P = X * Xᵀ`, symmetry and
positive definiteness under `IsUnit X`, row and column `ℓ¹`-sums of `Y`, and the benchmark
counterexample refuting the typo `q_{N-1}² + r_{N-1}²`
at line 920 of `revision_1.tex`.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `gramMatX`, `gramMatX_def`, `gramMatX_isHermitian`, `gramMatX_posDef_of_isUnit`,
  `gramMatX_apply`, `gramMatX_nonneg_of_abs_mul_gamma_le_two`, `gramMatX_offDiagRowSum_of_nonneg`.
* `compactMatY_rowAbsSum`, `compactMatY_colAbsSum`.
* `paperBenchmarkPDE_gramMatX_erratum_eq_p_B`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 4:
  - Eq. (54) -> `gramMatX`, `gramMatX_apply`, `paperBenchmarkPDE_gramMatX_erratum_eq_p_B`
  - Eqs. (57)–(58) -> `compactMatY_rowAbsSum`, `compactMatY_colAbsSum`

## Formalization Notes

* Line 920 prints `q_{N-1}² + r_{N-1}²` instead of `p_{N-1}² + q_{N-1}²`
  (`paperBenchmarkPDE_gramMatX_erratum_eq_p_B`).
-/

public section

namespace Papers.arxiv_2209_02873

open scoped BigOperators Matrix

/-! ### 0. Near-Diagonal Finite Sum Helpers -/

section SumHelpers

private lemma sum_fin_add_eq_val {n d : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (∑ k : Fin n, if k.1 + d = i.1 then f k else 0) =
      if h : d ≤ i.1 then f ⟨i.1 - d, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1 - d, by omega⟩]
    · simp [Nat.sub_add_cancel h]
    · intro k _ hk
      rw [ite_eq_right_iff]
      intro hkd
      have hke : k = ⟨i.1 - d, by omega⟩ := Fin.ext (by dsimp only; omega)
      exact absurd hke hk
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hkd
    omega

private lemma sum_fin_val_add_eq {n d : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (∑ k : Fin n, if i.1 + d = k.1 then f k else 0) =
      if h : i.1 + d < n then f ⟨i.1 + d, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1 + d, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right_iff]
      intro hkd
      have hke : k = ⟨i.1 + d, h⟩ := Fin.ext (by dsimp only; omega)
      exact absurd hke hk
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hkd
    omega

private lemma sum_fin_near1 {n : ℕ} (f : Fin n → ℝ) (i : Fin n)
    (hf : ∀ k : Fin n, k.1 + 1 ≠ i.1 → k ≠ i → i.1 + 1 ≠ k.1 → f k = 0) :
    (∑ k : Fin n, f k) =
      (if h : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0) + f i +
        (if h : i.1 + 1 < n then f ⟨i.1 + 1, h⟩ else 0) := by
  have hsplit : ∀ k : Fin n, f k =
      (if k.1 + 1 = i.1 then f k else 0) + (if k = i then f k else 0) +
        (if i.1 + 1 = k.1 then f k else 0) := fun k ↦ by
    by_cases hki : k = i
    · subst hki
      simp only [show ¬ (k.1 + 1 = k.1) by omega, ↓reduceIte, zero_add, add_zero]
    · by_cases c1 : k.1 + 1 = i.1
      · by_cases c2 : i.1 + 1 = k.1
        · exfalso; omega
        · simp only [c1, ↓reduceIte, hki, c2, add_zero]
      · by_cases c2 : i.1 + 1 = k.1
        · simp only [c1, ↓reduceIte, hki, c2, zero_add]
        · simp only [c1, ↓reduceIte, hki, c2, zero_add, hf k c1 hki c2]
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s1 := sum_fin_add_eq_val (d := 1) f i
  have s2 : (∑ k : Fin n, if k = i then f k else 0) = f i := by simp
  have s3 := sum_fin_val_add_eq (d := 1) f i
  rw [s1, s2, s3]
  have h1eq : (if h : 1 ≤ i.1 then f ⟨i.1 - 1, by omega⟩ else 0) =
      if h : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs <;> first | rfl | omega
  rw [h1eq]

private lemma sum_fin_near2_offDiag {n : ℕ} (f : Fin n → ℝ) (i : Fin n)
    (h0 : f i = 0)
    (hf : ∀ k : Fin n, k.1 + 2 ≠ i.1 → k.1 + 1 ≠ i.1 → k ≠ i →
      i.1 + 1 ≠ k.1 → i.1 + 2 ≠ k.1 → f k = 0) :
    (∑ k : Fin n, f k) =
      (if h : 2 ≤ i.1 then f ⟨i.1 - 2, by omega⟩ else 0) +
      (if h : 1 ≤ i.1 then f ⟨i.1 - 1, by omega⟩ else 0) +
      (if h : i.1 + 1 < n then f ⟨i.1 + 1, h⟩ else 0) +
      (if h : i.1 + 2 < n then f ⟨i.1 + 2, h⟩ else 0) := by
  have hsplit : ∀ k : Fin n, f k =
      (if k.1 + 2 = i.1 then f k else 0) + (if k.1 + 1 = i.1 then f k else 0) +
        (if i.1 + 1 = k.1 then f k else 0) + (if i.1 + 2 = k.1 then f k else 0) := fun k ↦ by
    by_cases hki : k = i
    · subst hki; rw [h0]
      simp only [show ¬ (k.1 + 2 = k.1) by omega, show ¬ (k.1 + 1 = k.1) by omega, ↓reduceIte,
        add_zero]
    · by_cases c1 : k.1 + 2 = i.1 <;> by_cases c2 : k.1 + 1 = i.1 <;>
        by_cases c3 : i.1 + 1 = k.1 <;> by_cases c4 : i.1 + 2 = k.1 <;>
        simp only [c1, c2, c3, c4, ↓reduceIte, zero_add, add_zero] <;>
        first | omega | exact hf k c1 c2 hki c3 c4
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  rw [sum_fin_add_eq_val (d := 2) f i, sum_fin_add_eq_val (d := 1) f i,
    sum_fin_val_add_eq (d := 1) f i, sum_fin_val_add_eq (d := 2) f i]

end SumHelpers

/-! ### 1. Gram Matrix `P = X * Xᵀ` and Entrywise Formula -/

section GramMatrix

/-- The Gram matrix `P = X * Xᵀ` for `X = P.compactMatX N dv`. -/
noncomputable def gramMatX (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  P.compactMatX N dv * (P.compactMatX N dv)ᵀ

/-- Definitional expansion of `gramMatX`. -/
theorem gramMatX_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    gramMatX P N dv = P.compactMatX N dv * (P.compactMatX N dv)ᵀ := by rfl

/-- `gramMatX P N dv` is symmetric (Hermitian over `ℝ`). -/
theorem gramMatX_isHermitian (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    (gramMatX P N dv).IsHermitian := by
  rw [gramMatX_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- When `X = P.compactMatX N dv` is a unit, `gramMatX P N dv` is positive definite. -/
theorem gramMatX_posDef_of_isUnit (P : CompactConvDiffPDE) {N : ℕ} {dv : ℝ}
    (hX : IsUnit (P.compactMatX N dv)) : (gramMatX P N dv).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨gramMatX_isHermitian P N dv, fun x hx ↦ ?_⟩
  let X := P.compactMatX N dv
  have hXt : IsUnit Xᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hXtx : Xᵀ *ᵥ x ≠ 0 := fun h0 ↦
    hx ((Matrix.mulVec_injective_iff_isUnit.mpr hXt) (h0.trans (Matrix.mulVec_zero Xᵀ).symm))
  have hdot : dotProduct (star x) (gramMatX P N dv *ᵥ x) =
      dotProduct (star (Xᵀ *ᵥ x)) (Xᵀ *ᵥ x) := by
    rw [gramMatX_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial,
      star_trivial, ← Matrix.mulVec_transpose]
  rw [hdot]
  simp only [star_trivial, dotProduct]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hXtx
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma tridiagonal_mul_transpose_apply {n : ℕ} (a b c : ℕ → ℝ) (i j : Fin n) :
    (Matrix.tridiagonalMatrix a b c n * (Matrix.tridiagonalMatrix a b c n)ᵀ) i j =
      if i = j then
        (if 0 < i.1 then a (i.1 - 1) ^ 2 else 0) + b i.1 ^ 2 +
          (if i.1 + 1 < n then c i.1 ^ 2 else 0)
      else if i.1 + 1 = j.1 then
        b i.1 * a i.1 + c i.1 * b (i.1 + 1)
      else if j.1 + 1 = i.1 then
        b j.1 * a j.1 + c j.1 * b (j.1 + 1)
      else if i.1 + 2 = j.1 then
        c i.1 * a (i.1 + 1)
      else if j.1 + 2 = i.1 then
        c j.1 * a (j.1 + 1)
      else 0 := by
  let T := Matrix.tridiagonalMatrix a b c n
  have hrow : ∀ r k : Fin n, T r k =
      if k.1 + 1 = r.1 then a k.1
      else if k.1 = r.1 then b k.1
      else if r.1 + 1 = k.1 then c r.1 else 0 := fun r k ↦ by
    change Matrix.tridiagonalMatrix a b c n r k = _
    rw [Matrix.tridiagonalMatrix_apply]
    split_ifs <;> first | rfl | omega | exact congrArg _ (by omega)
  have hrow_mk : ∀ (r : Fin n) (m : ℕ) (hm : m < n), T r ⟨m, hm⟩ =
      if m + 1 = r.1 then a m else if m = r.1 then b m else if r.1 + 1 = m then c r.1 else 0 :=
    fun r m hm ↦ hrow r ⟨m, hm⟩
  change (∑ k : Fin n, T i k * T j k) = _
  rw [sum_fin_near1 (fun k ↦ T i k * T j k) i (fun k hk1 hk2 hk3 ↦ by
    have hik : T i k = 0 := by
      rw [hrow i k]
      simp only [hk1, show k.1 ≠ i.1 from fun h ↦ hk2 (Fin.ext h), hk3, ↓reduceIte]
    rw [hik, zero_mul])]
  have hti0 : ∀ (h0 : 0 < i.1), T i ⟨i.1 - 1, by omega⟩ = a (i.1 - 1) := fun h0 ↦ by
    rw [hrow_mk i (i.1 - 1) (by omega)]
    simp only [show i.1 - 1 + 1 = i.1 by omega, ↓reduceIte]
  have htii : T i i = b i.1 := by
    rw [hrow i i]
    simp only [show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte]
  have hti1 : ∀ (h1 : i.1 + 1 < n), T i ⟨i.1 + 1, h1⟩ = c i.1 := fun h1 ↦ by
    rw [hrow_mk i (i.1 + 1) h1]
    simp only [show ¬ (i.1 + 1 + 1 = i.1) by omega, show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte]
  have hsum : (if h : 0 < i.1 then T i ⟨i.1 - 1, by omega⟩ * T j ⟨i.1 - 1, by omega⟩ else 0) +
      T i i * T j i +
      (if h : i.1 + 1 < n then T i ⟨i.1 + 1, h⟩ * T j ⟨i.1 + 1, h⟩ else 0) =
      (if h : 0 < i.1 then a (i.1 - 1) * T j ⟨i.1 - 1, by omega⟩ else 0) + b i.1 * T j i +
        (if h : i.1 + 1 < n then c i.1 * T j ⟨i.1 + 1, h⟩ else 0) := by
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · split_ifs with h0
      · rw [hti0 h0]
      · rfl
    · rw [htii]
    · split_ifs with h1
      · rw [hti1 h1]
      · rfl
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · split_ifs with h0
      · rw [hti0 h0]; ring
      · rfl
    · rw [htii]; ring
    · split_ifs with h1
      · rw [hti1 h1]; ring
      · rfl
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have ht1_0 : j.1 + 1 ≠ i.1 → j.1 + 2 ≠ i.1 →
        (if h : 0 < i.1 then a (i.1 - 1) * T j ⟨i.1 - 1, by omega⟩ else 0) = 0 := by
      intro h2 h4
      split_ifs with h0
      · rw [hrow_mk]
        simp only [show ¬ (i.1 - 1 + 1 = j.1) by omega, show ¬ (i.1 - 1 = j.1) by omega,
          show ¬ (j.1 + 1 = i.1 - 1) by omega, ↓reduceIte, mul_zero]
      · rfl
    have ht2_0 : i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 → T j i = 0 := by
      intro h1 h2; rw [hrow]; simp only [h1, hne, h2, ↓reduceIte]
    have ht3_0 : i.1 + 1 ≠ j.1 → i.1 + 2 ≠ j.1 →
        (if h : i.1 + 1 < n then c i.1 * T j ⟨i.1 + 1, h⟩ else 0) = 0 := by
      intro h1 h3
      split_ifs with hlt
      · rw [hrow_mk]
        simp only [show ¬ (i.1 + 1 + 1 = j.1) by omega, show ¬ (i.1 + 1 = j.1) by omega,
          show ¬ (j.1 + 1 = i.1 + 1) by omega, ↓reduceIte, mul_zero]
      · rfl
    by_cases h1 : i.1 + 1 = j.1
    · have hlt : i.1 + 1 < n := by omega
      simp only [hij, ↓reduceIte, eq_true h1]
      have ht2 : T j i = a i.1 := by rw [hrow]; split_ifs; rfl
      have ht3 : T j ⟨i.1 + 1, hlt⟩ = b (i.1 + 1) := by
        rw [hrow_mk]; split_ifs <;> first | rfl | omega
      have h3_eq : (if h : i.1 + 1 < n then c i.1 * T j ⟨i.1 + 1, h⟩ else 0) =
          c i.1 * b (i.1 + 1) := by
        split_ifs; exact congrArg (c i.1 * ·) ht3
      rw [ht1_0 (by omega) (by omega), zero_add, ht2, h3_eq]
    · by_cases h2 : j.1 + 1 = i.1
      · have hpos : 0 < i.1 := by omega
        simp only [hij, ↓reduceIte, eq_false h1, eq_true h2]
        have ht1 : T j ⟨i.1 - 1, by omega⟩ = b j.1 := by
          rw [hrow_mk]
          simp only [eq_false (show ¬ (i.1 - 1 + 1 = j.1) by omega),
            eq_true (show i.1 - 1 = j.1 by omega), ↓reduceIte]
          rw [show i.1 - 1 = j.1 by omega]
        have ht2 : T j i = c j.1 := by rw [hrow]; split_ifs; rfl
        have h1_eq : (if h : 0 < i.1 then a (i.1 - 1) * T j ⟨i.1 - 1, by omega⟩ else 0) =
            a j.1 * b j.1 := by split_ifs; rw [ht1, show i.1 - 1 = j.1 by omega]
        rw [ht3_0 h1 (by omega), add_zero, h1_eq, ht2, show i.1 = j.1 + 1 by omega]; ring
      · by_cases h3 : i.1 + 2 = j.1
        · have hlt : i.1 + 1 < n := by omega
          simp only [hij, ↓reduceIte, eq_false h1, eq_false h2, eq_true h3]
          have ht3 : T j ⟨i.1 + 1, hlt⟩ = a (i.1 + 1) := by
            rw [hrow_mk]; simp only [show i.1 + 1 + 1 = j.1 by omega, ↓reduceIte]
          have h3_eq : (if h : i.1 + 1 < n then c i.1 * T j ⟨i.1 + 1, h⟩ else 0) =
              c i.1 * a (i.1 + 1) := by split_ifs; exact congrArg (c i.1 * ·) ht3
          rw [ht1_0 h2 (by omega), ht2_0 h1 h2, mul_zero, zero_add, zero_add, h3_eq]
        · by_cases h4 : j.1 + 2 = i.1
          · have hpos : 0 < i.1 := by omega
            simp only [hij, ↓reduceIte, eq_false h1, eq_false h2, eq_false h3, eq_true h4]
            have ht1 : T j ⟨i.1 - 1, by omega⟩ = c j.1 := by
              rw [hrow_mk]; split_ifs <;> first | rfl | omega
            have h1_eq : (if h : 0 < i.1 then a (i.1 - 1) * T j ⟨i.1 - 1, by omega⟩ else 0) =
                a (i.1 - 1) * c j.1 := by split_ifs; exact congrArg (a (i.1 - 1) * ·) ht1
            rw [ht2_0 h1 h2, ht3_0 h1 h3, mul_zero, add_zero, add_zero, h1_eq,
              show i.1 - 1 = j.1 + 1 by omega, mul_comm]
          · simp only [hij, ↓reduceIte, eq_false h1, eq_false h2, eq_false h3, eq_false h4]
            rw [ht1_0 h2 h4, ht2_0 h1 h2, ht3_0 h1 h3, mul_zero, add_zero, add_zero]

/-- Exact entrywise formula for `gramMatX P N dv`. At the last row `i = N - 2` (`l = N - 1`),
the diagonal entry is `p_{N-1}² + q_{N-1}²`. -/
theorem gramMatX_apply (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i j : Fin (N - 1)) :
    gramMatX P N dv i j =
      if i = j then
        (if 0 < i.1 then P.pCoeff N dv (i.1 + 1) ^ 2 else 0) +
          P.qCoeff N dv (i.1 + 1) ^ 2 +
          (if i.1 + 1 < N - 1 then P.rCoeff N dv (i.1 + 1) ^ 2 else 0)
      else if i.1 + 1 = j.1 then
        P.qCoeff N dv (i.1 + 1) * P.pCoeff N dv (i.1 + 2) +
          P.rCoeff N dv (i.1 + 1) * P.qCoeff N dv (i.1 + 2)
      else if j.1 + 1 = i.1 then
        P.qCoeff N dv (j.1 + 1) * P.pCoeff N dv (j.1 + 2) +
          P.rCoeff N dv (j.1 + 1) * P.qCoeff N dv (j.1 + 2)
      else if i.1 + 2 = j.1 then
        P.rCoeff N dv (i.1 + 1) * P.pCoeff N dv (i.1 + 3)
      else if j.1 + 2 = i.1 then
        P.rCoeff N dv (j.1 + 1) * P.pCoeff N dv (j.1 + 3)
      else 0 := by
  rw [gramMatX_def, CompactConvDiffPDE.compactMatX_def, tridiagonal_mul_transpose_apply]
  by_cases h0 : i = j
  · subst h0; simp only [↓reduceIte]; congr 1; congr 1
    split_ifs with hpos
    · exact congrArg (fun k ↦ P.pCoeff N dv k ^ 2) (by omega)
    · rfl
  · by_cases h1 : i.1 + 1 = j.1
    · simp only [h0, ↓reduceIte, h1, CompactConvDiffPDE.qCoeff_def]
    · by_cases h2 : j.1 + 1 = i.1
      · simp only [h0, ↓reduceIte, h1, h2, CompactConvDiffPDE.qCoeff_def]
      · by_cases h3 : i.1 + 2 = j.1
        · simp only [h0, ↓reduceIte, h1, h2, h3]
        · by_cases h4 : j.1 + 2 = i.1 <;> simp only [h0, ↓reduceIte, h1, h2, h3, h4]

/-- When `∀ k, |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 2` and `0 < dv`, every entry of
`gramMatX P N dv` is nonnegative. -/
theorem gramMatX_nonneg_of_abs_mul_gamma_le_two (P : CompactConvDiffPDE) {N : ℕ} {dv : ℝ}
    (hdv : 0 < dv) (hγ : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 2)
    (i j : Fin (N - 1)) : 0 ≤ gramMatX P N dv i j := by
  have hp_nn : ∀ k : Fin (N - 1), 0 ≤ P.pCoeff N dv (k.1 + 1) := fun k ↦ by
    rw [CompactConvDiffPDE.pCoeff_def]
    exact div_nonneg (by linarith [(abs_le.mp (hγ k)).1]) (by positivity)
  have hq_nn : ∀ k : Fin (N - 1), 0 ≤ P.qCoeff N dv (k.1 + 1) := fun k ↦ by
    rw [CompactConvDiffPDE.qCoeff_def]; positivity
  have hr_nn : ∀ k : Fin (N - 1), 0 ≤ P.rCoeff N dv (k.1 + 1) := fun k ↦ by
    rw [CompactConvDiffPDE.rCoeff_def]
    exact div_nonneg (by linarith [(abs_le.mp (hγ k)).2]) (by positivity)
  rw [gramMatX_apply]
  by_cases h0 : i = j
  · simp only [eq_true h0, ↓reduceIte]
    refine add_nonneg (add_nonneg ?_ (sq_nonneg _)) ?_ <;> split_ifs <;> positivity
  · by_cases h1 : i.1 + 1 = j.1
    · simp only [eq_false h0, eq_true h1, ↓reduceIte]
      exact add_nonneg (mul_nonneg (hq_nn i) (hp_nn ⟨i.1 + 1, by omega⟩))
        (mul_nonneg (hr_nn i) (hq_nn ⟨i.1 + 1, by omega⟩))
    · by_cases h2 : j.1 + 1 = i.1
      · simp only [eq_false h0, eq_false h1, eq_true h2, ↓reduceIte]
        exact add_nonneg (mul_nonneg (hq_nn j) (hp_nn ⟨j.1 + 1, by omega⟩))
          (mul_nonneg (hr_nn j) (hq_nn ⟨j.1 + 1, by omega⟩))
      · by_cases h3 : i.1 + 2 = j.1
        · simp only [eq_false h0, eq_false h1, eq_false h2, eq_true h3, ↓reduceIte]
          exact mul_nonneg (hr_nn i) (hp_nn ⟨i.1 + 2, by omega⟩)
        · by_cases h4 : j.1 + 2 = i.1
          · simp only [eq_false h0, eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte]
            exact mul_nonneg (hr_nn j) (hp_nn ⟨j.1 + 2, by omega⟩)
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte, le_refl]

/-- Row off-diagonal sum of `gramMatX P N dv` when all entries are nonnegative. -/
theorem gramMatX_offDiagRowSum_of_nonneg (P : CompactConvDiffPDE) {N : ℕ} {dv : ℝ}
    (hnn : ∀ i j : Fin (N - 1), 0 ≤ gramMatX P N dv i j) (l : Fin (N - 1)) :
    (gramMatX P N dv).offDiagRowSum l =
      (if h : 2 ≤ l.1 then gramMatX P N dv l ⟨l.1 - 2, by omega⟩ else 0) +
      (if h : 1 ≤ l.1 then gramMatX P N dv l ⟨l.1 - 1, by omega⟩ else 0) +
      (if h : l.1 + 1 < N - 1 then gramMatX P N dv l ⟨l.1 + 1, h⟩ else 0) +
      (if h : l.1 + 2 < N - 1 then gramMatX P N dv l ⟨l.1 + 2, h⟩ else 0) := by
  rw [Matrix.offDiagRowSum_def]
  let f : Fin (N - 1) → ℝ := fun j ↦ if j = l then 0 else ‖gramMatX P N dv l j‖
  have hrew : (∑ j ∈ Finset.univ.erase l, ‖gramMatX P N dv l j‖) = ∑ j : Fin (N - 1), f j := by
    have h1 : (∑ j ∈ Finset.univ.erase l, ‖gramMatX P N dv l j‖) =
        ∑ j ∈ Finset.univ.erase l, f j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
      simp only [f, hjl, ↓reduceIte]
    rw [h1, Finset.sum_erase_eq_sub (Finset.mem_univ l)]
    have hl0 : f l = 0 := by simp only [f, ↓reduceIte]
    rw [hl0, sub_zero]
  rw [hrew, sum_fin_near2_offDiag f l (by simp only [f, ↓reduceIte])
    (fun j hj1 hj2 hj3 hj4 hj5 ↦ by
      have hlj : l ≠ j := hj3.symm
      have c1 : ¬ (l.1 + 1 = j.1) := fun h ↦ hj4 h
      have c2 : ¬ (j.1 + 1 = l.1) := fun h ↦ hj2 h
      have c3 : ¬ (l.1 + 2 = j.1) := fun h ↦ hj5 h
      have c4 : ¬ (j.1 + 2 = l.1) := fun h ↦ hj1 h
      have hzero : gramMatX P N dv l j = 0 := by
        rw [gramMatX_apply]
        simp only [hlj, ↓reduceIte, c1, c2, c3, c4]
      simp only [f, hj3, ↓reduceIte, hzero, norm_zero])]
  have hf_val : ∀ (j : Fin (N - 1)), j ≠ l → f j = gramMatX P N dv l j := fun j hne ↦ by
    simp only [f, hne, ↓reduceIte, Real.norm_of_nonneg (hnn l j)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    · split_ifs with h
      · exact hf_val _ (fun heq ↦ absurd (congrArg Fin.val heq) (by dsimp only; omega))
      · rfl

/-- Exact row `ℓ¹`-sum formula for `P.compactMatY N dv`. -/
theorem compactMatY_rowAbsSum (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i : Fin (N - 1)) :
    (∑ j : Fin (N - 1), |P.compactMatY N dv i j|) =
      (if 0 < i.1 then |P.lCoeff N (i.1 + 1)| else 0) + |P.mCoeff N (i.1 + 1)| +
        (if i.1 + 1 < N - 1 then |P.nCoeff N (i.1 + 1)| else 0) := by
  let f : Fin (N - 1) → ℝ := fun j ↦ |P.compactMatY N dv i j|
  change (∑ j : Fin (N - 1), f j) = _
  rw [sum_fin_near1 f i (fun j hj1 hj2 hj3 ↦ by
    dsimp [f]; rw [CompactConvDiffPDE.compactMatY_apply]
    have c0 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj2 (Fin.ext h.symm)
    have c1 : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj3 h
    have c2 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hj1 h.symm
    simp only [c0, ↓reduceIte, c1, c2, abs_zero])]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · split_ifs with h0
    · dsimp [f]; rw [CompactConvDiffPDE.compactMatY_apply]
      have c0 : ¬ (i.1 = i.1 - 1) := by omega
      have c1 : ¬ (i.1 + 1 = i.1 - 1) := by omega
      have c2 : i.1 = i.1 - 1 + 1 := by omega
      simp only [eq_false c0, eq_false c1, eq_true c2, ↓reduceIte,
        show i.1 - 1 + 2 = i.1 + 1 by omega]
    · rfl
  · dsimp [f]; rw [CompactConvDiffPDE.compactMatY_apply]; simp only [↓reduceIte]
  · split_ifs with h1
    · dsimp [f]; rw [CompactConvDiffPDE.compactMatY_apply]
      have c0 : ¬ (i.1 = i.1 + 1) := by omega
      simp only [eq_false c0, ↓reduceIte]
    · rfl

/-- Exact column `ℓ¹`-sum formula for `P.compactMatY N dv`. -/
theorem compactMatY_colAbsSum (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : Fin (N - 1)) :
    (∑ i : Fin (N - 1), |P.compactMatY N dv i j|) =
      (if 0 < j.1 then |P.nCoeff N j.1| else 0) + |P.mCoeff N (j.1 + 1)| +
        (if j.1 + 1 < N - 1 then |P.lCoeff N (j.1 + 2)| else 0) := by
  let f : Fin (N - 1) → ℝ := fun i ↦ |P.compactMatY N dv i j|
  change (∑ i : Fin (N - 1), f i) = _
  rw [sum_fin_near1 f j (fun i hi1 hi2 hi3 ↦ by
    dsimp [f]; rw [CompactConvDiffPDE.compactMatY_apply]
    have c0 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hi2 (Fin.ext h)
    have c1 : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hi1 h
    have c2 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hi3 h.symm
    simp only [c0, ↓reduceIte, c1, c2, abs_zero])]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · split_ifs with h0
    · dsimp [f]; rw [CompactConvDiffPDE.compactMatY_apply]
      have c0 : ¬ (j.1 - 1 = j.1) := by omega
      simp only [eq_false c0, ↓reduceIte, Nat.sub_add_cancel h0]
    · rfl
  · dsimp [f]; rw [CompactConvDiffPDE.compactMatY_apply]; simp only [↓reduceIte]
  · split_ifs with h1
    · dsimp [f]; rw [CompactConvDiffPDE.compactMatY_apply]
      have c0 : ¬ (j.1 + 1 = j.1) := by omega
      have c1 : ¬ (j.1 + 1 + 1 = j.1) := by omega
      simp only [eq_false c0, eq_false c1, ↓reduceIte]
    · rfl

/-- For `paperBenchmarkPDE` at `N = 3` and `dv = 1`, the `(1, 1)` entry (1-based `(2, 2)`, i.e.
`l = l' = N - 1`) of `gramMatX` equals `p₂² + q₂² = 1/64 + 25/36 = 409/576` and is strictly
distinct from `q₂² + r₂² = 25/36 + 1/576 = 401/576`. -/
theorem paperBenchmarkPDE_gramMatX_erratum_eq_p_B :
    gramMatX paperBenchmarkPDE 3 1 (1 : Fin 2) (1 : Fin 2) =
      paperBenchmarkPDE.pCoeff 3 1 2 ^ 2 + paperBenchmarkPDE.qCoeff 3 1 2 ^ 2 ∧
    gramMatX paperBenchmarkPDE 3 1 (1 : Fin 2) (1 : Fin 2) ≠
      paperBenchmarkPDE.qCoeff 3 1 2 ^ 2 + paperBenchmarkPDE.rCoeff 3 1 2 ^ 2 := by
  have h11 : gramMatX paperBenchmarkPDE 3 1 (1 : Fin 2) (1 : Fin 2) =
      paperBenchmarkPDE.pCoeff 3 1 2 ^ 2 + paperBenchmarkPDE.qCoeff 3 1 2 ^ 2 := by
    rw [gramMatX_apply]
    simp
  have hγ2 : paperBenchmarkPDE.gammaCoeff 3 2 = 3 := by
    rw [paperBenchmarkPDE_gammaCoeff (by decide) (by decide)]; norm_num
  have hp2 : paperBenchmarkPDE.pCoeff 3 1 2 = 1 / 8 := by
    rw [CompactConvDiffPDE.pCoeff_def, paperBenchmarkPDE_dz, hγ2]; norm_num
  have hq2 : paperBenchmarkPDE.qCoeff 3 1 2 = 5 / 6 := by
    rw [CompactConvDiffPDE.qCoeff_def]; norm_num
  have hr2 : paperBenchmarkPDE.rCoeff 3 1 2 = 1 / 24 := by
    rw [CompactConvDiffPDE.rCoeff_def, paperBenchmarkPDE_dz, hγ2]; norm_num
  refine ⟨h11, ?_⟩
  rw [h11, hp2, hq2, hr2]
  norm_num

end GramMatrix

end Papers.arxiv_2209_02873
