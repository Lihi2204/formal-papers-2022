module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov, "Jordan
   types of triangular matrices over a finite field", arXiv:2204.00066 (v1),
   https://arxiv.org/abs/2204.00066, DOI: https://doi.org/10.1007/s40598-022-00214-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.LinearAlgebra.Matrix.TriangularJordan
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2204_00066.PartitionStats

import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Borodin's Recursion, Degree Formula, and `(q - 1)`-Divisibility for Jordan-Type Polynomials

This module formalizes Sections 1 and 3 of `main.tex`
(`arXiv:2204.00066v1`), packaging Borodin's Jordan-type polynomials `pPoly` (`P_\lambda(q)`) and
`qPoly` (`Q = q - 1`), the corrected Section 1 second-difference rank formula, the corner recursion,
the degree and Specht leading-coefficient formula, exact `(q - 1)^{e(\lambda)}` divisibility with
nonnegative quotient coefficients, the repaired `(q - 1)`-exponent corner branching rule, and the
remainder polynomial `rPoly` (`R_\lambda(q)`).

## Main declarations

* Shorthands and Section 1: `pPoly`, `pPoly_def`, `pPoly_zero`, `pPoly_succ`, `pPoly_ones`,
  `pPoly_indiscrete_two`, `qPoly`, `qPoly_def`, `qPoly_eq_X_sub_C`, `qPoly_monic`,
  `qPoly_ne_zero`, `qPoly_natDegree`, `qPoly_eval`, `pPoly_indiscrete_two_eq_qPoly`,
  `intCast_count_jordanPartition_parts_succ`, `ratCast_count_jordanPartition_parts_succ`,
  `erratum_sec1_rank_half`, `card_strictUpperTriangular_eq_eval_pPoly`, `sum_pPoly_eq`.
* Corner recursion and weights: `borodinWeight_eq_colLen`, `pPoly_recursion`,
  `pPoly_recursion_sortedCorners`, `example_two_one`, `borodinWeight_eq_X_pow_eStat`,
  `borodinWeight_eq_qPoly_mul`, `borodinWeight_eq_X_sub`.
* Degree and leading coefficient: `pPoly_ne_zero`, `natDegree_pPoly`, `degree_pPoly`,
  `leadingCoeff_pPoly`.
* `(q - 1)`-divisibility and `e(\lambda)` branching: `pDivQPow`, `pDivQPow_def`,
  `qPoly_pow_eStat_dvd_pPoly`, `pPoly_eq_qPoly_pow_mul_pDivQPow`, `coeff_pDivQPow_nonneg`,
  `eval_one_pDivQPow_pos`, `eval_one_pDivQPow_ne_zero`, `pDivQPow_ne_zero`,
  `not_qPoly_dvd_pDivQPow`, `rootMultiplicity_one_pPoly`, `natDegree_pDivQPow`,
  `eStat_add_natDegree_pDivQPow`, `eStat_le_degPStat`, `leadingCoeff_pDivQPow`,
  `pPoly_indiscrete_three`, `erratum_prop33b_zero_coeff`, `isCorner_snd_eq_zero_iff`,
  `cor34_repaired`, `erratum_cor34_two_one`.
* Remainder polynomial `R_\lambda(q)`: `dVal`, `dVal_def`,
  `dVal_eq_rootMultiplicity_zero_pDivQPow`, `dVal_eq_natTrailingDegree`, `rPoly`, `rPoly_def`,
  `X_pow_dVal_mul_rPoly`, `pPoly_eq_X_pow_mul_qPoly_pow_mul_rPoly`,
  `rPoly_eq_pPoly_divByMonic`, `rPoly_ne_zero`, `eval_zero_rPoly_ne_zero`,
  `eval_one_rPoly_pos`, `eval_one_rPoly_ne_zero`, `coeff_rPoly_nonneg`,
  `coeff_zero_rPoly_pos`, `leadingCoeff_rPoly`, `dVal_add_eStat_add_natDegree_rPoly`,
  and sanity checks `dVal_and_rPoly_{zero,ones,indiscrete_two,indiscrete_three,two_one}`.

## Source correspondence

Source file: `main.tex`:

* Section 1 (, lines 53–59):
  `intCast_count_jordanPartition_parts_succ`, `ratCast_count_jordanPartition_parts_succ`,
  `card_strictUpperTriangular_eq_eval_pPoly`, `sum_pPoly_eq`, `qPoly`, `dVal`, `rPoly`.
* Section 3 (, lines 305–369):
  * Proposition 3.1 (, Eq. (4)):
    `pPoly_recursion`, `pPoly_recursion_sortedCorners`.
  * Example (line 309): `example_two_one`.
  * Proposition 3.2 (, Eq. (5)):
    `natDegree_pPoly`, `degree_pPoly`, `leadingCoeff_pPoly`, `pPoly_ne_zero`.
  * Proposition 3.3:
    `borodinWeight_eq_X_sub`, `pDivQPow`, `qPoly_pow_eStat_dvd_pPoly`,
    `pPoly_eq_qPoly_pow_mul_pDivQPow`, `coeff_pDivQPow_nonneg`, `eval_one_pDivQPow_pos`,
    `not_qPoly_dvd_pDivQPow`, `rootMultiplicity_one_pPoly`, `natDegree_pDivQPow`,
    `leadingCoeff_pDivQPow`.
  * Corollary 3.4 (line 369): `isCorner_snd_eq_zero_iff`, `cor34_repaired`.

## Formalization Notes

Three statement discrepancies in Sections 1 and 3 of `main.tex` are
documented and witnessed here:

1. **Erratum 1 (Section 1, line 55)**: The printed formula divides the second difference of ranks
   by `2`, giving `(1 - 2 * 0 + 0) / 2 ≠ 1` for `k = 2` on `Matrix.jordanShift (ZMod 2) 2`
   (`erratum_sec1_rank_half`); the true formula omits `/ 2`.
2. **Erratum 3 (Proposition 3.3(b), line 322)**: `Q^{-e(\lambda)} P_\lambda(q)` does not
   always have strictly positive coefficients; for `\lambda = (3)`, `Q^{-2} P_{(3)}(q) = q`, whose
   constant coefficient is `0` (`erratum_prop33b_zero_coeff`). Its coefficients are nonnegative
   integers and `Q^{-e(\lambda)} P_\lambda(1) > 0`.
3. **Erratum 4 (Corollary 3.4 and line 327)**: The condition `\lambda_N = 1` does not determine
   whether `e(\lambda \downarrow_j) = e(\lambda)`; on `\lambda = (2, 1)`, `\lambda_2 = 1`, yet
   removing corner `(0, 1)` gives `e((1, 1)) = 0 ≠ 1 = e((2, 1))` (`erratum_cor34_two_one`). The
   sharp condition is `c.2 = 0` (`i'_j = 1`, equivalently `\lambda_N = 1` and `j = s`).
-/

@[expose] public section

namespace Papers.arxiv_2204_00066

/-! ### Polynomial Shorthands and Section 1 Identities -/

section Section1

/-- Borodin's Jordan-type polynomial `P_\lambda(q) ∈ ℤ[q]`, aliasing
`Matrix.strictUpperJordanPoly`. -/
noncomputable def pPoly {n : ℕ} (lam : n.Partition) : Polynomial ℤ :=
  Matrix.strictUpperJordanPoly lam

/-- Definitional unfolding of `pPoly`. -/
theorem pPoly_def {n : ℕ} (lam : n.Partition) :
    pPoly lam = Matrix.strictUpperJordanPoly lam := rfl

/-- At `n = 0`, `pPoly lam = 1`. -/
@[simp]
theorem pPoly_zero (lam : Nat.Partition 0) : pPoly lam = 1 := by
  rw [pPoly_def, Matrix.strictUpperJordanPoly_zero]

/-- Corner expansion of `pPoly` at `n + 1` in terms of `Matrix.borodinWeight`. -/
theorem pPoly_succ {n : ℕ} (lam : (n + 1).Partition) :
    pPoly lam =
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        Matrix.borodinWeight lam c.1 *
          pPoly (YoungDiagram.mem_corners.mp c.2).erasePartition := by
  rw [pPoly_def, Matrix.strictUpperJordanPoly_succ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← pPoly_def, ← YoungDiagram.IsCorner.erasePartition_def]

/-- For `(1ⁿ)`, `pPoly` equals `1`. -/
@[simp]
theorem pPoly_ones (n : ℕ) : pPoly (TauCeti.Nat.Partition.ones n) = 1 := by
  rw [pPoly_def, Matrix.strictUpperJordanPoly_ones]

/-- For `(2)`, `pPoly` equals `Polynomial.X - 1`. -/
@[simp]
theorem pPoly_indiscrete_two : pPoly (Nat.Partition.indiscrete 2) = Polynomial.X - 1 := by
  rw [pPoly_def, Matrix.strictUpperJordanPoly_indiscrete_two]

/-- The linear factor `Q = q - 1 ∈ ℤ[q]`. -/
noncomputable def qPoly : Polynomial ℤ := Polynomial.X - 1

/-- Definitional unfolding of `qPoly`. -/
theorem qPoly_def : qPoly = Polynomial.X - 1 := rfl

/-- `qPoly` written as `Polynomial.X - Polynomial.C 1`. -/
theorem qPoly_eq_X_sub_C : qPoly = Polynomial.X - Polynomial.C 1 := by rw [qPoly_def, map_one]

/-- `qPoly` is monic. -/
theorem qPoly_monic : qPoly.Monic := by
  rw [qPoly_eq_X_sub_C]; exact Polynomial.monic_X_sub_C 1

/-- `qPoly` is nonzero. -/
theorem qPoly_ne_zero : qPoly ≠ 0 := qPoly_monic.ne_zero

/-- `qPoly` has degree `1`. -/
@[simp]
theorem qPoly_natDegree : qPoly.natDegree = 1 := by
  rw [qPoly_eq_X_sub_C, Polynomial.natDegree_X_sub_C]

/-- Evaluating `qPoly` at `x : ℤ` yields `x - 1`. -/
@[simp]
theorem qPoly_eval (x : ℤ) : qPoly.eval x = x - 1 := by
  rw [qPoly_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]

/-- For `(2)`, `pPoly` equals `qPoly`. -/
theorem pPoly_indiscrete_two_eq_qPoly : pPoly (Nat.Partition.indiscrete 2) = qPoly := by
  rw [pPoly_indiscrete_two, qPoly_def]

/-- Repaired second-difference rank formula (`ℤ` form): for any nilpotent matrix `A`, the
multiplicity of part `k + 1` in `A.jordanPartition hA` equals
`rank (A ^ k) - 2 * rank (A ^ (k + 1)) + rank (A ^ (k + 2))`. -/
theorem intCast_count_jordanPartition_parts_succ {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) (k : ℕ) :
    ((A.jordanPartition hA).parts.count (k + 1) : ℤ) =
      ((A ^ k).rank : ℤ) - 2 * ((A ^ (k + 1)).rank : ℤ) + ((A ^ (k + 2)).rank : ℤ) := by
  rw [Matrix.count_jordanPartition_parts_succ]
  have hle01 : (A ^ (k + 1)).rank ≤ (A ^ k).rank := by
    rw [pow_succ]; exact Matrix.rank_mul_le_left _ _
  have hle12 : (A ^ (k + 2)).rank ≤ (A ^ (k + 1)).rank := by
    rw [pow_succ]; exact Matrix.rank_mul_le_left _ _
  have hcol_anti :
      (A ^ (k + 1)).rank - (A ^ (k + 2)).rank ≤ (A ^ k).rank - (A ^ (k + 1)).rank := by
    rw [← Matrix.colLen_ofPartition_jordanPartition A hA (k + 1),
      ← Matrix.colLen_ofPartition_jordanPartition A hA k]
    exact (YoungDiagram.ofPartition (A.jordanPartition hA)).colLen_anti k (k + 1) (Nat.le_succ k)
  omega

/-- Repaired second-difference rank formula (`ℚ` form, without dividing by `2`). -/
theorem ratCast_count_jordanPartition_parts_succ {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) (k : ℕ) :
    ((A.jordanPartition hA).parts.count (k + 1) : ℚ) =
      ((A ^ k).rank : ℚ) - 2 * ((A ^ (k + 1)).rank : ℚ) + ((A ^ (k + 2)).rank : ℚ) := by
  exact_mod_cast intCast_count_jordanPartition_parts_succ A hA k

/-- **Erratum 1**: On `A = Matrix.jordanShift (ZMod 2) 2` over the finite field `ZMod 2`, the
Jordan partition is `(2)` (`parts.count 2 = 1`) with ranks `r₀ = 2, r₁ = 1, r₂ = 0, r₃ = 0`, so
dividing `(r₁ - 2r₂ + r₃)` by `2` gives `1 / 2 ≠ 1`. -/
theorem erratum_sec1_rank_half :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.jordanShift (ZMod 2) 2
    let hA : A.IsStrictlyUpperTriangular :=
      Matrix.isStrictlyUpperTriangular_jordanShift (ZMod 2) 2
    A.jordanPartition hA.isNilpotent = Nat.Partition.indiscrete 2 ∧
      (A.jordanPartition hA.isNilpotent).parts.count 2 = 1 ∧
      (A ^ 0).rank = 2 ∧ (A ^ 1).rank = 1 ∧ (A ^ 2).rank = 0 ∧ (A ^ 3).rank = 0 ∧
      (((A ^ 1).rank : ℚ) - 2 * ((A ^ 2).rank : ℚ) + ((A ^ 3).rank : ℚ)) / 2 ≠
        ((A.jordanPartition hA.isNilpotent).parts.count 2 : ℚ) := by
  intro A hA
  have hpart : A.jordanPartition hA.isNilpotent = Nat.Partition.indiscrete 2 :=
    Matrix.jordanPartition_jordanShift 2 (ZMod 2)
  have hcount : (A.jordanPartition hA.isNilpotent).parts.count 2 = 1 := by
    rw [hpart, Nat.Partition.indiscrete_parts (by decide)]; simp
  have h0 : (A ^ 0).rank = 2 := by rw [pow_zero, Matrix.rank_one, Fintype.card_fin]
  have hA2 : A ^ 2 = 0 := by simpa [Fintype.card_fin] using hA.pow_card_eq_zero
  have h2 : (A ^ 2).rank = 0 := by rw [hA2, Matrix.rank_zero]
  have h3 : (A ^ 3).rank = 0 := by
    rw [show A ^ 3 = A ^ 2 * A from rfl, hA2, Matrix.zero_mul, Matrix.rank_zero]
  have hpos : 0 < A.rank := by
    by_contra hzero
    have hr0 : A.rank = 0 := Nat.eq_zero_of_not_pos hzero
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr0
    have h01 := congrFun (LinearMap.congr_fun hr0 (Pi.single 1 1)) 0
    have hval : A 0 1 = 1 := by dsimp only [A]; rw [Matrix.jordanShift_apply]; decide
    simp [Matrix.mulVec_single, hval] at h01
  have hle : A.rank ≤ 1 := by
    have hsupp : Function.support A.row ⊆ ({0} : Finset (Fin 2)) := fun i hi ↦ by
      rw [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne; apply hi; ext j; fin_cases i
      · exact absurd rfl hne
      · fin_cases j <;> simp [A, Matrix.jordanShift_apply]
    simpa using Matrix.rank_le_card_of_support_subset A {0} hsupp
  have h1 : (A ^ 1).rank = 1 := by rw [pow_one]; omega
  refine ⟨hpart, hcount, h0, h1, h2, h3, ?_⟩
  rw [h1, h2, h3, hcount]; norm_num

/-- Over any finite field `F`, the number of strictly upper-triangular `n × n` matrices of Jordan
partition `lam` equals `(pPoly lam).eval (Fintype.card F : ℤ)`. -/
theorem card_strictUpperTriangular_eq_eval_pPoly {n : ℕ} (F : Type*) [Field F] [Fintype F]
    (lam : n.Partition)
    [Fintype {A : Matrix (Fin n) (Fin n) F //
      ∃ hA : A.IsStrictlyUpperTriangular, A.jordanPartition hA.isNilpotent = lam}] :
    (Fintype.card {A : Matrix (Fin n) (Fin n) F //
      ∃ hA : A.IsStrictlyUpperTriangular, A.jordanPartition hA.isNilpotent = lam} : ℤ) =
      (pPoly lam).eval (Fintype.card F : ℤ) := by
  rw [pPoly_def]; exact Matrix.card_strictUpperTriangular_jordanPartition_eq_eval F lam

/-- The sum of `pPoly lam` over all partitions `lam : n.Partition` equals `X ^ n.choose 2`. -/
theorem sum_pPoly_eq (n : ℕ) :
    ∑ lam : n.Partition, pPoly lam = Polynomial.X ^ (n.choose 2) := by
  simp_rw [pPoly_def]; exact Matrix.sum_strictUpperJordanPoly_eq n

end Section1

/-! ### Section 3: Corner Recursion, Weights, and `(2, 1)` Example -/

section CornerRecursion

private theorem isCorner_of_list {n : ℕ} {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hl : (↑l : Multiset ℕ).sum = n) (i j : ℕ)
    (hcheck : i + 1 = (l.filter (j < ·)).length ∧ (l.filter (j + 1 < ·)).length ≤ i) :
    (YoungDiagram.ofPartition (Nat.Partition.ofSums n ↑l hl)).IsCorner (i, j) := by
  have hparts : (Nat.Partition.ofSums n ↑l hl).parts = ↑l := by
    rw [Nat.Partition.ofSums_parts]
    exact Multiset.filter_eq_self.mpr (by simpa using fun x hx ↦ (hpos x hx).ne')
  have hcol : ∀ k, colLen (Nat.Partition.ofSums n ↑l hl) k = (l.filter (k < ·)).length := fun k ↦ by
    rw [colLen_def, YoungDiagram.colLen_ofPartition, hparts]
    simp
  rw [isCorner_iff_colLen, hcol, hcol]
  dsimp only
  omega

private theorem numDistinctParts_of_list {n : ℕ} {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hl : (↑l : Multiset ℕ).sum = n) :
    (Nat.Partition.ofSums n ↑l hl).numDistinctParts = l.toFinset.card := by
  have hparts : (Nat.Partition.ofSums n ↑l hl).parts = ↑l := by
    rw [Nat.Partition.ofSums_parts]
    exact Multiset.filter_eq_self.mpr (by simpa using fun x hx ↦ (hpos x hx).ne')
  rw [Nat.Partition.numDistinctParts_def, hparts]
  rfl

private theorem sortedCorners_two_one :
    sortedCorners (Nat.Partition.ofSums 3 (↑[2, 1]) (by decide)) = [(0, 1), (1, 0)] := by
  refine eq_sortedCorners_of_pairwise_mem (by decide) (fun c hc ↦ ?_)
    (by rw [numDistinctParts_of_list (by decide) _]; decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact isCorner_of_list (by decide) _ _ _ (by decide)

/-- Rewrites `Matrix.borodinWeight` using `colLen`. -/
theorem borodinWeight_eq_colLen {n : ℕ} (lam : (n + 1).Partition) (c : ℕ × ℕ) :
    Matrix.borodinWeight lam c =
      if c.2 = 0 then Polynomial.X ^ ((n + 1) - colLen lam 0)
      else Polynomial.X ^ ((n + 1) - colLen lam c.2) -
        Polynomial.X ^ (n - colLen lam (c.2 - 1)) := by
  rw [Matrix.borodinWeight_def, colLen_def, colLen_def, colLen_def]

/-- Corner recursion for `pPoly` over `(YoungDiagram.ofPartition lam).corners.attach`. -/
theorem pPoly_recursion {n : ℕ} (lam : (n + 1).Partition) :
    pPoly lam =
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        (if c.1.2 = 0 then Polynomial.X ^ ((n + 1) - colLen lam 0)
         else Polynomial.X ^ ((n + 1) - colLen lam c.1.2) -
           Polynomial.X ^ (n - colLen lam (c.1.2 - 1))) *
          pPoly (YoungDiagram.mem_corners.mp c.2).erasePartition := by
  rw [pPoly_succ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [borodinWeight_eq_colLen]

/-- Corner recursion for `pPoly` indexed by the ordered corner list `sortedCorners lam`. -/
theorem pPoly_recursion_sortedCorners {n : ℕ} (lam : (n + 1).Partition) :
    pPoly lam =
      ∑ r : Fin (sortedCorners lam).length,
        (if (sortedCorners lam)[r].2 = 0 then Polynomial.X ^ ((n + 1) - colLen lam 0)
         else Polynomial.X ^ ((n + 1) - colLen lam (sortedCorners lam)[r].2) -
           Polynomial.X ^ (n - colLen lam ((sortedCorners lam)[r].2 - 1))) *
          pPoly (mem_sortedCorners.mp (List.getElem_mem r.isLt)).erasePartition := by
  rw [pPoly_recursion]
  symm
  refine Finset.sum_bij
    (fun r _ ↦ ⟨(sortedCorners lam)[r], YoungDiagram.mem_corners.mpr
      (mem_sortedCorners.mp (List.getElem_mem r.isLt))⟩) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_attach _ _
  · intro r₁ _ r₂ _ h
    have hval := congrArg Subtype.val h
    dsimp only at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff (sortedCorners_nodup lam)).mp hval)
  · intro c _
    obtain ⟨r, hr, hrc⟩ :=
      List.getElem_of_mem (mem_sortedCorners.mpr (YoungDiagram.mem_corners.mp c.2))
    exact ⟨⟨r, hr⟩, Finset.mem_univ _, Subtype.ext hrc⟩
  · intro r _
    rfl

private theorem pPoly_succ_eq_sum_corners {n : ℕ} (lam : (n + 1).Partition)
    (g : ℕ × ℕ → Polynomial ℤ)
    (hg : ∀ c (hc : (YoungDiagram.ofPartition lam).IsCorner c),
      Matrix.borodinWeight lam c * pPoly hc.erasePartition = g c) :
    pPoly lam = ∑ c ∈ (YoungDiagram.ofPartition lam).corners, g c := by
  rw [pPoly_succ]
  calc
    ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        Matrix.borodinWeight lam c.1 *
          pPoly (YoungDiagram.mem_corners.mp c.2).erasePartition
        = ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach, g c.1 :=
          Finset.sum_congr rfl fun c _ ↦ hg c.1 (YoungDiagram.mem_corners.mp c.2)
    _ = ∑ c ∈ (YoungDiagram.ofPartition lam).corners, g c :=
          Finset.sum_attach _ g

/-- Evaluation of `pPoly` on the hook partition `(2, 1)`: `P_{(2,1)}(q) = Q(1 + 2q)`. -/
theorem example_two_one :
    pPoly (Nat.Partition.ofSums 3 (↑[2, 1]) (by decide)) =
      qPoly * (1 + 2 * Polynomial.X) := by
  set lam : (3 : ℕ).Partition := Nat.Partition.ofSums 3 (↑[2, 1]) (by decide)
  have hparts : lam.parts = (↑[2, 1] : Multiset ℕ) := by
    rw [Nat.Partition.ofSums_parts]
    exact Multiset.filter_eq_self.mpr (by decide)
  have hcol : ∀ k, colLen lam k = ([2, 1].filter (k < ·)).length := fun k ↦ by
    rw [colLen_def, YoungDiagram.colLen_ofPartition, hparts]
    simp
  have hcol0 : colLen lam 0 = 2 := by rw [hcol 0]; decide
  have hcol1 : colLen lam 1 = 1 := by rw [hcol 1]; decide
  have hsc : sortedCorners lam = [(0, 1), (1, 0)] := sortedCorners_two_one
  have hcorners : (YoungDiagram.ofPartition lam).corners = {(0, 1), (1, 0)} := by
    ext c
    rw [YoungDiagram.mem_corners, ← mem_sortedCorners, hsc]
    simp
  let g : ℕ × ℕ → Polynomial ℤ := fun c ↦
    Matrix.borodinWeight lam c * if c.2 = 0 then qPoly else 1
  rw [pPoly_succ_eq_sum_corners lam g fun c hc ↦ ?_]
  · rw [hcorners, Finset.sum_pair (by decide)]
    dsimp only [g]
    rw [borodinWeight_eq_colLen lam (0, 1), borodinWeight_eq_colLen lam (1, 0)]
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl,
      hcol0, hcol1, qPoly_def]
    ring
  · by_cases hc2 : c.2 = 0
    · have he10 : hc.erasePartition = Nat.Partition.indiscrete 2 := by
        apply Nat.Partition.ext
        rw [parts_erasePartition_of_zero hc hc2, hparts,
          Nat.Partition.indiscrete_parts (by decide)]
        decide
      dsimp only [g]
      rw [he10, pPoly_indiscrete_two_eq_qPoly, ite_eq_left hc2]
    · have hc_eq : c = (0, 1) := by
        have hmem : c ∈ [(0, 1), (1, 0)] := hsc ▸ mem_sortedCorners.mpr hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · rfl
        · exact absurd rfl hc2
      have he01 : hc.erasePartition = TauCeti.Nat.Partition.ones 2 := by
        apply Nat.Partition.ext
        rw [parts_erasePartition_of_pos hc (Nat.pos_of_ne_zero hc2), hc_eq, hparts,
          TauCeti.Nat.Partition.ones_parts]
        decide
      dsimp only [g]
      rw [he01, pPoly_ones, ite_eq_right hc2]

private theorem colLen_pred_le_of_isCorner_pos {n : ℕ} {lam : (n + 1).Partition}
    {c : ℕ × ℕ} (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    colLen lam (c.2 - 1) ≤ n := by
  have hc_pos : 0 < colLen lam c.2 := ((isCorner_iff_colLen lam c).mp hc).1
  have hc2_lt : c.2 < lam.largestPart := (colLen_pos_iff lam c.2).mp hc_pos
  have hsub : ({c.2 - 1, c.2} : Finset ℕ) ⊆ Finset.range lam.largestPart := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := (Finset.sum_le_sum_of_subset hsub).trans_eq (sum_colLen lam)
  rw [Finset.sum_pair (by omega)] at hle
  omega

/-- Corner-weight formula for a corner in column `0`: `borodinWeight lam c = X ^ eStat lam`. -/
theorem borodinWeight_eq_X_pow_eStat {n : ℕ} (lam : (n + 1).Partition) {c : ℕ × ℕ}
    (hc2 : c.2 = 0) :
    Matrix.borodinWeight lam c = Polynomial.X ^ eStat lam := by
  rw [Matrix.borodinWeight_zero lam hc2, ← colLen_def, colLen_zero, ← eStat_def]

/-- Corner-weight factorization for a corner in a positive column `0 < c.2`. -/
theorem borodinWeight_eq_qPoly_mul {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    Matrix.borodinWeight lam c =
      qPoly * (Polynomial.X ^ (n - colLen lam (c.2 - 1)) *
        ∑ i ∈ Finset.range (colLen lam (c.2 - 1) - colLen lam c.2 + 1), Polynomial.X ^ i) := by
  have hc_pos : 0 < colLen lam c.2 := ((isCorner_iff_colLen lam c).mp hc).1
  have hanti : colLen lam c.2 ≤ colLen lam (c.2 - 1) := colLen_anti lam (Nat.sub_le c.2 1)
  have hle_n : colLen lam (c.2 - 1) ≤ n := colLen_pred_le_of_isCorner_pos hc hc2
  have hexp :
      (n - colLen lam (c.2 - 1)) + (colLen lam (c.2 - 1) - colLen lam c.2 + 1) =
        (n + 1) - colLen lam c.2 := by
    omega
  rw [Matrix.borodinWeight_of_ne_zero lam hc2.ne', ← colLen_def, ← colLen_def, qPoly_def]
  calc
    Polynomial.X ^ ((n + 1) - colLen lam c.2) - Polynomial.X ^ (n - colLen lam (c.2 - 1))
        = Polynomial.X ^ (n - colLen lam (c.2 - 1)) *
            (Polynomial.X ^ (colLen lam (c.2 - 1) - colLen lam c.2 + 1) - (1 : Polynomial ℤ)) := by
          rw [mul_sub, mul_one, ← pow_add, hexp]
    _ = (Polynomial.X - (1 : Polynomial ℤ)) * (Polynomial.X ^ (n - colLen lam (c.2 - 1)) *
          ∑ i ∈ Finset.range (colLen lam (c.2 - 1) - colLen lam c.2 + 1), Polynomial.X ^ i) := by
          rw [mul_left_comm, ← mul_geom_sum]

/-- Unified corner-weight factorization in terms of `qPoly` and `eStat`. -/
theorem borodinWeight_eq_X_sub {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    Matrix.borodinWeight lam c =
      if c.2 = 0 then Polynomial.X ^ eStat lam
      else qPoly * (Polynomial.X ^ (n - colLen lam (c.2 - 1)) *
        ∑ i ∈ Finset.range (colLen lam (c.2 - 1) - colLen lam c.2 + 1), Polynomial.X ^ i) := by
  by_cases hc2 : c.2 = 0
  · rw [ite_eq_left hc2]
    exact borodinWeight_eq_X_pow_eStat lam hc2
  · rw [ite_eq_right hc2]
    exact borodinWeight_eq_qPoly_mul hc (Nat.pos_of_ne_zero hc2)

end CornerRecursion

/-! ### Degree and Specht Leading-Coefficient Formula -/

section DegreeAndLeadingCoeff

private theorem borodinWeight_monic_and_natDegree {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    (Matrix.borodinWeight lam c).Monic ∧
      (Matrix.borodinWeight lam c).natDegree = (n + 1) - colLen lam c.2 := by
  by_cases hc2 : c.2 = 0
  · rw [Matrix.borodinWeight_zero lam hc2, ← colLen_def, ← hc2]
    exact ⟨Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩
  · have hpos : 0 < c.2 := Nat.pos_of_ne_zero hc2
    have hanti : colLen lam c.2 ≤ colLen lam (c.2 - 1) := colLen_anti lam (Nat.sub_le c.2 1)
    have hle_n : colLen lam (c.2 - 1) ≤ n := colLen_pred_le_of_isCorner_pos hc hpos
    have hlt_exp : n - colLen lam (c.2 - 1) < (n + 1) - colLen lam c.2 := by omega
    rw [Matrix.borodinWeight_of_ne_zero lam hc2, ← colLen_def, ← colLen_def]
    have hdeg :
        (Polynomial.X ^ (n - colLen lam (c.2 - 1)) : Polynomial ℤ).degree <
          (Polynomial.X ^ ((n + 1) - colLen lam c.2) : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr hlt_exp
    refine ⟨(Polynomial.monic_X_pow _).sub_of_left hdeg, ?_⟩
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
    exact hlt_exp

private theorem pPoly_deg_and_leadingCoeff :
    ∀ (n : ℕ) (lam : n.Partition),
      pPoly lam ≠ 0 ∧ (pPoly lam).natDegree = degPStat lam ∧
        (pPoly lam).leadingCoeff = (dimRep lam : ℤ)
  | 0, lam => by
    have hdeg0 : degPStat lam = 0 := by
      rw [degPStat_def, Nat.Partition.largestPart_zero, Finset.range_zero, Finset.sum_empty]
    have hdim0 : dimRep lam = 1 := by
      rw [dimRep_def, Subsingleton.elim lam (Nat.Partition.indiscrete 0),
        TauCeti.finrank_spechtModule_indiscrete 0]
    rw [pPoly_zero, hdeg0, hdim0]
    exact ⟨one_ne_zero, Polynomial.natDegree_one, Polynomial.leadingCoeff_one⟩
  | n + 1, lam => by
    let f : (YoungDiagram.ofPartition lam).corners → Polynomial ℤ := fun c ↦
      Matrix.borodinWeight lam c.1 * pPoly (YoungDiagram.mem_corners.mp c.2).erasePartition
    have hterm : ∀ c : (YoungDiagram.ofPartition lam).corners,
        (f c).natDegree = degPStat lam ∧
          (f c).coeff (degPStat lam) =
            (dimRep (YoungDiagram.mem_corners.mp c.2).erasePartition : ℤ) := by
      intro c
      have hc : (YoungDiagram.ofPartition lam).IsCorner c.1 := YoungDiagram.mem_corners.mp c.2
      obtain ⟨hμ_ne, hμ_deg, hμ_lc⟩ := pPoly_deg_and_leadingCoeff n hc.erasePartition
      obtain ⟨hw_monic, hw_deg⟩ := borodinWeight_monic_and_natDegree hc
      have hdeg_f : (f c).natDegree = degPStat lam := by
        dsimp only [f]
        rw [Polynomial.natDegree_mul hw_monic.ne_zero hμ_ne, hw_deg, hμ_deg, add_comm]
        exact degPStat_erasePartition hc
      refine ⟨hdeg_f, ?_⟩
      rw [← hdeg_f]
      change (f c).leadingCoeff = _
      dsimp only [f]
      rw [Polynomial.leadingCoeff_monic_mul hw_monic, hμ_lc]
    have hle_deg : (pPoly lam).natDegree ≤ degPStat lam := by
      rw [pPoly_succ]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ ↦ (hterm c).1.le
    have hcoeff : (pPoly lam).coeff (degPStat lam) = (dimRep lam : ℤ) := by
      rw [pPoly_succ, Polynomial.finsetSum_coeff]
      change ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach, (f c).coeff (degPStat lam) = _
      simp_rw [fun c ↦ (hterm c).2, ← Nat.cast_sum, ← dimRep_branching lam]
    have hcoeff_ne : (pPoly lam).coeff (degPStat lam) ≠ 0 := by
      rw [hcoeff]
      exact Nat.cast_ne_zero.mpr (dimRep_pos lam).ne'
    have hdeg_eq : (pPoly lam).natDegree = degPStat lam :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle_deg hcoeff_ne
    have hlc : (pPoly lam).leadingCoeff = (dimRep lam : ℤ) := by
      rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff]
    have hne : pPoly lam ≠ 0 := fun hzero ↦ by
      rw [hzero, Polynomial.coeff_zero] at hcoeff_ne
      exact hcoeff_ne rfl
    exact ⟨hne, hdeg_eq, hlc⟩

/-- For every partition `lam : n.Partition`, `pPoly lam` is nonzero. -/
theorem pPoly_ne_zero {n : ℕ} (lam : n.Partition) : pPoly lam ≠ 0 :=
  (pPoly_deg_and_leadingCoeff n lam).1

/-- The degree of `pPoly lam` equals `degPStat lam = \sum_{i < j} \lambda'_i \lambda'_j`. -/
theorem natDegree_pPoly {n : ℕ} (lam : n.Partition) :
    (pPoly lam).natDegree = degPStat lam :=
  (pPoly_deg_and_leadingCoeff n lam).2.1

/-- The `WithBot ℕ` degree of `pPoly lam` equals `degPStat lam`. -/
theorem degree_pPoly {n : ℕ} (lam : n.Partition) :
    (pPoly lam).degree = (degPStat lam : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (pPoly_ne_zero lam), natDegree_pPoly]

/-- The leading coefficient of `pPoly lam` equals `\dim V_\lambda`. -/
theorem leadingCoeff_pPoly {n : ℕ} (lam : n.Partition) :
    (pPoly lam).leadingCoeff = (dimRep lam : ℤ) :=
  (pPoly_deg_and_leadingCoeff n lam).2.2

end DegreeAndLeadingCoeff

/-! ### `(q - 1)`-Divisibility, Quotient Nonnegativity, and `e(\lambda)` Branching -/

section DivisibilityByQ

private theorem coeff_nonneg_one (k : ℕ) : 0 ≤ (1 : Polynomial ℤ).coeff k := by
  rw [Polynomial.coeff_one]; split_ifs <;> omega

private theorem coeff_nonneg_X_pow (m k : ℕ) : 0 ≤ (Polynomial.X ^ m : Polynomial ℤ).coeff k := by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> omega

private theorem coeff_nonneg_mul {p q : Polynomial ℤ}
    (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) : 0 ≤ (p * q).coeff k := by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

private theorem coeff_nonneg_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, ∀ k, 0 ≤ (f i).coeff k) (k : ℕ) : 0 ≤ (∑ i ∈ s, f i).coeff k := by
  rw [Polynomial.finsetSum_coeff]; exact Finset.sum_nonneg fun i hi ↦ hf i hi k

private theorem borodinWeight_mul_Q_pow_branch {n : ℕ} (lam : (n + 1).Partition)
    (c : (YoungDiagram.ofPartition lam).corners) {S_μ : Polynomial ℤ}
    (hfac : pPoly (YoungDiagram.mem_corners.mp c.2).erasePartition =
      qPoly ^ eStat (YoungDiagram.mem_corners.mp c.2).erasePartition * S_μ)
    (hnonneg : ∀ k, 0 ≤ S_μ.coeff k) (heval : 0 < S_μ.eval 1) :
    ∃ T : Polynomial ℤ,
      Matrix.borodinWeight lam c.1 * pPoly (YoungDiagram.mem_corners.mp c.2).erasePartition =
        qPoly ^ eStat lam * T ∧ (∀ k, 0 ≤ T.coeff k) ∧ 0 < T.eval 1 := by
  have hc : (YoungDiagram.ofPartition lam).IsCorner c.1 := YoungDiagram.mem_corners.mp c.2
  by_cases hc2 : c.1.2 = 0
  · refine ⟨Polynomial.X ^ eStat lam * S_μ, ?_, coeff_nonneg_mul (coeff_nonneg_X_pow _) hnonneg, ?_⟩
    · rw [borodinWeight_eq_X_pow_eStat lam hc2, hfac, eStat_erasePartition_of_zero hc hc2,
        mul_left_comm]
    · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul]
      exact heval
  · have hpos : 0 < c.1.2 := Nat.pos_of_ne_zero hc2
    let a := n - colLen lam (c.1.2 - 1)
    let d := colLen lam (c.1.2 - 1) - colLen lam c.1.2 + 1
    let G : Polynomial ℤ := ∑ i ∈ Finset.range d, Polynomial.X ^ i
    refine ⟨Polynomial.X ^ a * G * S_μ, ?_, ?_, ?_⟩
    · have he := eStat_erasePartition_of_pos hc hpos
      dsimp only [a, d, G]
      rw [borodinWeight_eq_qPoly_mul hc hpos, hfac, ← he, pow_succ']; ring
    · exact coeff_nonneg_mul (coeff_nonneg_mul (coeff_nonneg_X_pow a)
        (coeff_nonneg_sum _ _ fun i _ ↦ coeff_nonneg_X_pow i)) hnonneg
    · have hG : G.eval 1 = (d : ℤ) := by
        dsimp only [G]; rw [Polynomial.eval_finsetSum]; simp [Finset.card_range]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, one_mul, hG]
      have hd_pos : (0 : ℤ) < d := by dsimp only [d]; omega
      exact mul_pos hd_pos heval

private theorem pPoly_factor_Q_pow :
    ∀ (n : ℕ) (lam : n.Partition),
      ∃ S : Polynomial ℤ, pPoly lam = qPoly ^ eStat lam * S ∧
        (∀ k, 0 ≤ S.coeff k) ∧ 0 < S.eval 1
  | 0, lam => by
    refine ⟨1, ?_, coeff_nonneg_one, by simp⟩
    have he0 : eStat lam = 0 := by rw [eStat_def]; omega
    rw [pPoly_zero, he0, pow_zero, one_mul]
  | n + 1, lam => by
    have hbranch : ∀ c : (YoungDiagram.ofPartition lam).corners,
        ∃ T : Polynomial ℤ,
          Matrix.borodinWeight lam c.1 *
              pPoly (YoungDiagram.mem_corners.mp c.2).erasePartition =
            qPoly ^ eStat lam * T ∧ (∀ k, 0 ≤ T.coeff k) ∧ 0 < T.eval 1 := by
      intro c
      obtain ⟨S_μ, hfac, hnonneg, heval⟩ :=
        pPoly_factor_Q_pow n (YoungDiagram.mem_corners.mp c.2).erasePartition
      exact borodinWeight_mul_Q_pow_branch lam c hfac hnonneg heval
    choose T hT_fac hT_nonneg hT_eval using hbranch
    refine ⟨∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach, T c, ?_, ?_, ?_⟩
    · rw [pPoly_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ hT_fac c
    · exact coeff_nonneg_sum _ _ fun c _ ↦ hT_nonneg c
    · rw [Polynomial.eval_finsetSum]
      have hne : ((YoungDiagram.ofPartition lam).corners.attach).Nonempty := by
        have hcard : 0 < (YoungDiagram.ofPartition lam).card := by
          rw [YoungDiagram.card_ofPartition]
          exact Nat.succ_pos n
        obtain ⟨c, hc⟩ := YoungDiagram.corners_nonempty hcard
        exact ⟨⟨c, hc⟩, Finset.mem_attach _ _⟩
      exact Finset.sum_pos (fun c _ ↦ hT_eval c) hne

/-- The quotient polynomial `Q^{-e(\lambda)} P_\lambda(q)` obtained by dividing `pPoly lam` by
`qPoly ^ eStat lam`. -/
noncomputable def pDivQPow {n : ℕ} (lam : n.Partition) : Polynomial ℤ :=
  pPoly lam /ₘ (qPoly ^ eStat lam)

/-- Definitional unfolding of `pDivQPow`. -/
theorem pDivQPow_def {n : ℕ} (lam : n.Partition) :
    pDivQPow lam = pPoly lam /ₘ (qPoly ^ eStat lam) := rfl

/-- `qPoly ^ eStat lam` divides `pPoly lam`. -/
theorem qPoly_pow_eStat_dvd_pPoly {n : ℕ} (lam : n.Partition) :
    qPoly ^ eStat lam ∣ pPoly lam :=
  let ⟨S, hfac, _, _⟩ := pPoly_factor_Q_pow n lam; ⟨S, hfac⟩

private theorem pDivQPow_eq_witness {n : ℕ} (lam : n.Partition)
    {S : Polynomial ℤ} (hfac : pPoly lam = qPoly ^ eStat lam * S) : pDivQPow lam = S := by
  rw [pDivQPow_def, hfac]; exact Polynomial.mul_divByMonic_cancel_left S (qPoly_monic.pow _)

/-- Exact factorization `pPoly lam = qPoly ^ eStat lam * pDivQPow lam`. -/
theorem pPoly_eq_qPoly_pow_mul_pDivQPow {n : ℕ} (lam : n.Partition) :
    pPoly lam = qPoly ^ eStat lam * pDivQPow lam := by
  obtain ⟨S, hfac, -, -⟩ := pPoly_factor_Q_pow n lam
  rw [pDivQPow_eq_witness lam hfac, hfac]

/-- All coefficients of `pDivQPow lam` are nonnegative integers. -/
theorem coeff_pDivQPow_nonneg {n : ℕ} (lam : n.Partition) (k : ℕ) :
    0 ≤ (pDivQPow lam).coeff k := by
  obtain ⟨S, hfac, hnonneg, -⟩ := pPoly_factor_Q_pow n lam
  rw [pDivQPow_eq_witness lam hfac]; exact hnonneg k

/-- Evaluating `pDivQPow lam` at `q = 1` gives a strictly positive integer. -/
theorem eval_one_pDivQPow_pos {n : ℕ} (lam : n.Partition) : 0 < (pDivQPow lam).eval 1 := by
  obtain ⟨S, hfac, -, heval⟩ := pPoly_factor_Q_pow n lam
  rw [pDivQPow_eq_witness lam hfac]; exact heval

/-- Evaluating `pDivQPow lam` at `q = 1` is nonzero. -/
theorem eval_one_pDivQPow_ne_zero {n : ℕ} (lam : n.Partition) : (pDivQPow lam).eval 1 ≠ 0 :=
  (eval_one_pDivQPow_pos lam).ne'

/-- `pDivQPow lam` is nonzero. -/
theorem pDivQPow_ne_zero {n : ℕ} (lam : n.Partition) : pDivQPow lam ≠ 0 := fun hzero ↦
  eval_one_pDivQPow_ne_zero lam (by rw [hzero, Polynomial.eval_zero])

/-- `qPoly` does not divide `pDivQPow lam`. -/
theorem not_qPoly_dvd_pDivQPow {n : ℕ} (lam : n.Partition) : ¬ qPoly ∣ pDivQPow lam := by
  rintro ⟨r, hr⟩
  have hev := congrArg (Polynomial.eval 1) hr
  rw [Polynomial.eval_mul, qPoly_eval, sub_self, zero_mul] at hev
  exact eval_one_pDivQPow_ne_zero lam hev

/-- The multiplicity of `1` as a root of `pPoly lam` equals `eStat lam = n - N`. -/
theorem rootMultiplicity_one_pPoly {n : ℕ} (lam : n.Partition) :
    (pPoly lam).rootMultiplicity 1 = eStat lam := by
  have hfac := pPoly_eq_qPoly_pow_mul_pDivQPow lam
  rw [mul_comm, qPoly_eq_X_sub_C] at hfac
  rw [hfac, Polynomial.rootMultiplicity_mul_X_sub_C_pow (pDivQPow_ne_zero lam)]
  rw [Polynomial.rootMultiplicity_eq_zero (eval_one_pDivQPow_ne_zero lam), zero_add]

/-- The degree of `pDivQPow lam` equals `degPStat lam - eStat lam`. -/
theorem natDegree_pDivQPow {n : ℕ} (lam : n.Partition) :
    (pDivQPow lam).natDegree = degPStat lam - eStat lam := by
  rw [pDivQPow_def, Polynomial.natDegree_divByMonic _ (qPoly_monic.pow _),
    natDegree_pPoly, (qPoly_monic.natDegree_pow _), qPoly_natDegree, mul_one]

/-- Degree sum identity `eStat lam + (pDivQPow lam).natDegree = degPStat lam`. -/
theorem eStat_add_natDegree_pDivQPow {n : ℕ} (lam : n.Partition) :
    eStat lam + (pDivQPow lam).natDegree = degPStat lam := by
  have hdeg := congrArg Polynomial.natDegree (pPoly_eq_qPoly_pow_mul_pDivQPow lam)
  rw [natDegree_pPoly, Polynomial.natDegree_mul (qPoly_monic.pow _).ne_zero
    (pDivQPow_ne_zero lam), qPoly_monic.natDegree_pow, qPoly_natDegree, mul_one] at hdeg
  exact hdeg.symm

/-- `eStat lam` is at most `degPStat lam`. -/
theorem eStat_le_degPStat {n : ℕ} (lam : n.Partition) : eStat lam ≤ degPStat lam := by
  have h := eStat_add_natDegree_pDivQPow lam; omega

/-- The leading coefficient of `pDivQPow lam` equals `\dim V_\lambda`. -/
theorem leadingCoeff_pDivQPow {n : ℕ} (lam : n.Partition) :
    (pDivQPow lam).leadingCoeff = (dimRep lam : ℤ) := by
  have hlc := congrArg Polynomial.leadingCoeff (pPoly_eq_qPoly_pow_mul_pDivQPow lam)
  rw [leadingCoeff_pPoly, Polynomial.leadingCoeff_monic_mul (qPoly_monic.pow _)] at hlc
  exact hlc.symm

/-- Exact polynomial formula `P_{(3)}(q) = q Q^2`. -/
theorem pPoly_indiscrete_three :
    pPoly (Nat.Partition.indiscrete 3) = Polynomial.X * qPoly ^ 2 := by
  set lam : (3 : ℕ).Partition := Nat.Partition.indiscrete 3
  have hparts : lam.parts = ({3} : Multiset ℕ) := Nat.Partition.indiscrete_parts (by decide)
  have hcol : ∀ k, colLen lam k = if k < 3 then 1 else 0 := fun k ↦ by
    rw [colLen_def, YoungDiagram.colLen_ofPartition, hparts, Multiset.filter_singleton]
    split_ifs <;> simp
  have hc02 : (YoungDiagram.ofPartition lam).IsCorner (0, 2) := by
    rw [isCorner_iff_colLen, hcol 2, hcol 3]
    decide
  have hsc : sortedCorners lam = [(0, 2)] := by
    refine eq_sortedCorners_of_pairwise_mem (by decide) (fun c hc ↦ ?_) ?_
    · simp only [List.mem_singleton] at hc
      exact hc ▸ hc02
    · rw [Nat.Partition.numDistinctParts_indiscrete (by decide)]
      rfl
  have hcorners : (YoungDiagram.ofPartition lam).corners = {(0, 2)} := by
    ext c
    rw [YoungDiagram.mem_corners, ← mem_sortedCorners, hsc]
    simp
  let g : ℕ × ℕ → Polynomial ℤ := fun c ↦ Matrix.borodinWeight lam c * qPoly
  rw [pPoly_succ_eq_sum_corners lam g fun c hc ↦ ?_]
  · rw [hcorners, Finset.sum_singleton]
    dsimp only [g]
    rw [borodinWeight_eq_colLen lam (0, 2)]
    dsimp only
    rw [ite_eq_right (by decide), hcol 2, hcol 1]
    simp only [show (2 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide, ↓reduceIte]
    rw [show (3 : ℕ) - 1 = 2 by decide, show (2 : ℕ) - 1 = 1 by decide, pow_one, qPoly_def]
    ring
  · have hc_eq : c = (0, 2) := by
      have hmem : c ∈ [(0, 2)] := hsc ▸ mem_sortedCorners.mpr hc
      simpa using hmem
    have he02 : hc.erasePartition = Nat.Partition.indiscrete 2 := by
      apply Nat.Partition.ext
      rw [parts_erasePartition_of_pos hc (by rw [hc_eq]; decide), hc_eq, hparts,
        Nat.Partition.indiscrete_parts (by decide)]
      decide
    dsimp only [g]
    rw [he02, pPoly_indiscrete_two_eq_qPoly]

/-- **Erratum 3**: On `lam = Nat.Partition.indiscrete 3`, `pPoly lam = X * qPoly ^ 2`,
`eStat lam = 2`, `pDivQPow lam = Polynomial.X`, and the constant coefficient `(pDivQPow lam).coeff
0 = 0` is not strictly positive. -/
theorem erratum_prop33b_zero_coeff :
    let lam : (3 : ℕ).Partition := Nat.Partition.indiscrete 3
    pPoly lam = Polynomial.X * qPoly ^ 2 ∧
      eStat lam = 2 ∧
      pDivQPow lam = Polynomial.X ∧
      (pDivQPow lam).coeff 0 = 0 := by
  intro lam
  have he : eStat lam = 2 := by
    rw [eStat_def, Nat.Partition.indiscrete_parts (by decide)]
    simp
  have hp : pPoly lam = Polynomial.X * qPoly ^ 2 := pPoly_indiscrete_three
  have hdiv : pDivQPow lam = Polynomial.X := by
    rw [pDivQPow_def, hp, he, mul_comm]
    exact Polynomial.mul_divByMonic_cancel_left Polynomial.X (qPoly_monic.pow 2)
  refine ⟨hp, he, hdiv, ?_⟩
  rw [hdiv, Polynomial.coeff_X_zero]

/-- A corner `c` lies in column `0` (`i'_j = 1`) if and only if `lam.smallestPart = 1` and `c` is
the last corner in `sortedCorners lam`. -/
theorem isCorner_snd_eq_zero_iff {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    c.2 = 0 ↔
      lam.smallestPart = 1 ∧
        c = (sortedCorners lam).getLast (sortedCorners_nonempty lam (Nat.succ_pos n)) := by
  constructor
  · intro hc0
    obtain ⟨r, hr, hrc⟩ := List.getElem_of_mem (mem_sortedCorners.mpr hc)
    have hr_last : r = (sortedCorners lam).length - 1 := by
      by_contra hne
      have hlt : r < (sortedCorners lam).length - 1 := by omega
      have hanti := sortedCorners_snd_strictAnti lam hr
        (Nat.sub_lt (length_sortedCorners_pos lam (Nat.succ_pos n)) Nat.one_pos) hlt
      rw [hrc, hc0] at hanti
      omega
    have hgetLast : c = (sortedCorners lam).getLast (sortedCorners_nonempty lam (Nat.succ_pos n)) :=
      by
        rw [List.getLast_eq_getElem, ← hrc]
        congr 1
    have hsm : lam.smallestPart = 1 :=
      (sortedCorners_getLast_snd_eq_zero_iff lam (Nat.succ_pos n)).mp (hgetLast ▸ hc0)
    exact ⟨hsm, hgetLast⟩
  · rintro ⟨hsm, rfl⟩
    exact (sortedCorners_getLast_snd_eq_zero_iff lam (Nat.succ_pos n)).mpr hsm

/-- Repaired corner branching formula for `eStat`: erasing corner `c` preserves `eStat` when
`c.2 = 0` (`i'_j = 1`) and decreases `eStat` by `1` when `0 < c.2` (`i'_j > 1`). -/
theorem cor34_repaired {n : ℕ} {lam : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    eStat hc.erasePartition = if c.2 = 0 then eStat lam else eStat lam - 1 := by
  by_cases hc2 : c.2 = 0
  · rw [ite_eq_left hc2]
    exact eStat_erasePartition_of_zero hc hc2
  · rw [ite_eq_right hc2]
    have hpos := eStat_erasePartition_of_pos hc (Nat.pos_of_ne_zero hc2)
    omega

/-- **Erratum 4**: On `lam = (2, 1) ⊢ 3`, `lam.smallestPart = 1`, yet erasing the first corner
`(0, 1)` produces `(1, 1)` with `eStat = 0 ≠ 1 = eStat lam`. -/
theorem erratum_cor34_two_one :
    let lam : (3 : ℕ).Partition := Nat.Partition.ofSums 3 (↑[2, 1]) (by decide)
    lam.smallestPart = 1 ∧
      (YoungDiagram.ofPartition lam).IsCorner (0, 1) ∧
      ∀ hc : (YoungDiagram.ofPartition lam).IsCorner (0, 1),
        eStat lam = 1 ∧ eStat hc.erasePartition = 0 ∧ eStat hc.erasePartition ≠ eStat lam := by
  intro lam
  have hparts : lam.parts = (↑[2, 1] : Multiset ℕ) := by
    rw [Nat.Partition.ofSums_parts]
    exact Multiset.filter_eq_self.mpr (by decide)
  have hsm : lam.smallestPart = 1 := by
    rw [smallestPart_eq_one_iff_one_mem_parts, hparts]
    decide
  have hc01 : (YoungDiagram.ofPartition lam).IsCorner (0, 1) :=
    mem_sortedCorners.mp (sortedCorners_two_one ▸ List.mem_cons_self)
  refine ⟨hsm, hc01, fun hc ↦ ?_⟩
  have helam : eStat lam = 1 := by
    rw [eStat_def, hparts]
    decide
  have hemu : eStat hc.erasePartition = 0 := by
    have he := eStat_erasePartition_of_pos hc (by decide)
    omega
  exact ⟨helam, hemu, by omega⟩

end DivisibilityByQ

/-! ### Multiplicity at `q = 0` (`dVal`) and Normalized Remainder `rPoly` -/

section RemainderPoly

/-- The multiplicity of `q = 0` as a root of `pPoly lam`. -/
noncomputable def dVal {n : ℕ} (lam : n.Partition) : ℕ := (pPoly lam).rootMultiplicity 0

/-- Definitional unfolding of `dVal`. -/
theorem dVal_def {n : ℕ} (lam : n.Partition) : dVal lam = (pPoly lam).rootMultiplicity 0 := rfl

/-- `dVal lam` equals the root multiplicity of `0` in `pDivQPow lam`. -/
theorem dVal_eq_rootMultiplicity_zero_pDivQPow {n : ℕ} (lam : n.Partition) :
    dVal lam = (pDivQPow lam).rootMultiplicity 0 := by
  have hfac := pPoly_eq_qPoly_pow_mul_pDivQPow lam
  rw [dVal_def, hfac, Polynomial.rootMultiplicity_mul (hfac ▸ pPoly_ne_zero lam)]
  have hev0 : (qPoly ^ eStat lam).eval 0 ≠ 0 := by
    rw [Polynomial.eval_pow, qPoly_eval, zero_sub]; exact pow_ne_zero _ (by decide)
  rw [Polynomial.rootMultiplicity_eq_zero hev0, zero_add]

/-- `dVal lam` equals `natTrailingDegree` of `pPoly lam` and of `pDivQPow lam`. -/
theorem dVal_eq_natTrailingDegree {n : ℕ} (lam : n.Partition) :
    dVal lam = (pPoly lam).natTrailingDegree ∧ dVal lam = (pDivQPow lam).natTrailingDegree := by
  refine ⟨?_, ?_⟩
  · rw [dVal_def, Polynomial.rootMultiplicity_eq_natTrailingDegree']
  · rw [dVal_eq_rootMultiplicity_zero_pDivQPow,
      Polynomial.rootMultiplicity_eq_natTrailingDegree']

/-- Normalized quotient `R_\lambda(q) = q^{-d(\lambda)} Q^{-e(\lambda)} P_\lambda(q)`. -/
noncomputable def rPoly {n : ℕ} (lam : n.Partition) : Polynomial ℤ :=
  pDivQPow lam /ₘ (Polynomial.X ^ dVal lam)

/-- Definitional unfolding of `rPoly`. -/
theorem rPoly_def {n : ℕ} (lam : n.Partition) :
    rPoly lam = pDivQPow lam /ₘ (Polynomial.X ^ dVal lam) := rfl

/-- Factorization `Polynomial.X ^ dVal lam * rPoly lam = pDivQPow lam`. -/
theorem X_pow_dVal_mul_rPoly {n : ℕ} (lam : n.Partition) :
    Polynomial.X ^ dVal lam * rPoly lam = pDivQPow lam := by
  have h := Polynomial.pow_mul_divByMonic_rootMultiplicity_eq (pDivQPow lam) 0
  rwa [map_zero, sub_zero, ← dVal_eq_rootMultiplicity_zero_pDivQPow] at h

/-- Factorization `pPoly lam = Polynomial.X ^ dVal lam * qPoly ^ eStat lam * rPoly lam`. -/
theorem pPoly_eq_X_pow_mul_qPoly_pow_mul_rPoly {n : ℕ} (lam : n.Partition) :
    pPoly lam = Polynomial.X ^ dVal lam * qPoly ^ eStat lam * rPoly lam := by
  calc pPoly lam = qPoly ^ eStat lam * pDivQPow lam := pPoly_eq_qPoly_pow_mul_pDivQPow lam
    _ = qPoly ^ eStat lam * (Polynomial.X ^ dVal lam * rPoly lam) := by
      rw [X_pow_dVal_mul_rPoly]
    _ = Polynomial.X ^ dVal lam * qPoly ^ eStat lam * rPoly lam := by ring

/-- `rPoly lam` equals `pPoly lam /ₘ (Polynomial.X ^ dVal lam * qPoly ^ eStat lam)`. -/
theorem rPoly_eq_pPoly_divByMonic {n : ℕ} (lam : n.Partition) :
    rPoly lam = pPoly lam /ₘ (Polynomial.X ^ dVal lam * qPoly ^ eStat lam) := by
  have hmon : (Polynomial.X ^ dVal lam * qPoly ^ eStat lam).Monic :=
    (Polynomial.monic_X_pow _).mul (qPoly_monic.pow _)
  rw [pPoly_eq_X_pow_mul_qPoly_pow_mul_rPoly lam]
  exact (Polynomial.mul_divByMonic_cancel_left (rPoly lam) hmon).symm

/-- `rPoly lam` is nonzero. -/
theorem rPoly_ne_zero {n : ℕ} (lam : n.Partition) : rPoly lam ≠ 0 := fun hzero ↦
  pPoly_ne_zero lam (by rw [pPoly_eq_X_pow_mul_qPoly_pow_mul_rPoly lam, hzero, mul_zero])

/-- `rPoly lam` does not vanish at `q = 0`. -/
theorem eval_zero_rPoly_ne_zero {n : ℕ} (lam : n.Partition) : (rPoly lam).eval 0 ≠ 0 := by
  intro hroot
  have hdvd : Polynomial.X ∣ rPoly lam := by
    rw [← sub_zero Polynomial.X, ← map_zero (Polynomial.C : ℤ →+* Polynomial ℤ),
      Polynomial.dvd_iff_isRoot]; exact hroot
  have hdvd_pow : Polynomial.X ^ (dVal lam + 1) ∣ pDivQPow lam := by
    rw [← X_pow_dVal_mul_rPoly lam, pow_succ]; exact mul_dvd_mul_left _ hdvd
  have hnot := Polynomial.pow_rootMultiplicity_not_dvd (pDivQPow_ne_zero lam) 0
  rw [map_zero, sub_zero, ← dVal_eq_rootMultiplicity_zero_pDivQPow] at hnot
  exact hnot hdvd_pow

/-- Evaluating `rPoly lam` at `q = 1` gives a strictly positive integer. -/
theorem eval_one_rPoly_pos {n : ℕ} (lam : n.Partition) : 0 < (rPoly lam).eval 1 := by
  have hev := congrArg (Polynomial.eval 1) (X_pow_dVal_mul_rPoly lam)
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul] at hev
  rw [hev]; exact eval_one_pDivQPow_pos lam

/-- `rPoly lam` does not vanish at `q = 1`. -/
theorem eval_one_rPoly_ne_zero {n : ℕ} (lam : n.Partition) : (rPoly lam).eval 1 ≠ 0 :=
  (eval_one_rPoly_pos lam).ne'

/-- All coefficients of `rPoly lam` are nonnegative integers. -/
theorem coeff_rPoly_nonneg {n : ℕ} (lam : n.Partition) (k : ℕ) : 0 ≤ (rPoly lam).coeff k := by
  rw [← Polynomial.coeff_X_pow_mul (rPoly lam) (dVal lam) k, X_pow_dVal_mul_rPoly]
  exact coeff_pDivQPow_nonneg lam (k + dVal lam)

/-- The constant coefficient `(rPoly lam).coeff 0` is strictly positive. -/
theorem coeff_zero_rPoly_pos {n : ℕ} (lam : n.Partition) : 0 < (rPoly lam).coeff 0 := by
  have hnonneg := coeff_rPoly_nonneg lam 0
  have hne := eval_zero_rPoly_ne_zero lam
  rw [← Polynomial.coeff_zero_eq_eval_zero] at hne; omega

/-- The leading coefficient of `rPoly lam` equals `\dim V_\lambda`. -/
theorem leadingCoeff_rPoly {n : ℕ} (lam : n.Partition) :
    (rPoly lam).leadingCoeff = (dimRep lam : ℤ) := by
  have h := congrArg Polynomial.leadingCoeff (X_pow_dVal_mul_rPoly lam)
  rw [Polynomial.leadingCoeff_monic_mul (Polynomial.monic_X_pow _),
    leadingCoeff_pDivQPow] at h
  exact h

/-- Degree additivity identity `dVal lam + eStat lam + (rPoly lam).natDegree = degPStat lam`. -/
theorem dVal_add_eStat_add_natDegree_rPoly {n : ℕ} (lam : n.Partition) :
    dVal lam + eStat lam + (rPoly lam).natDegree = degPStat lam := by
  have h := congrArg Polynomial.natDegree (X_pow_dVal_mul_rPoly lam)
  rw [Polynomial.natDegree_mul (Polynomial.monic_X_pow _).ne_zero (rPoly_ne_zero lam),
    Polynomial.natDegree_X_pow] at h
  have he := eStat_add_natDegree_pDivQPow lam
  omega

private theorem dVal_eq_of_pDivQPow_eq_X_pow_mul {n : ℕ} {lam : n.Partition} {k : ℕ}
    {r : Polynomial ℤ} (hfac : pDivQPow lam = Polynomial.X ^ k * r) (hr0 : r.eval 0 ≠ 0) :
    dVal lam = k ∧ rPoly lam = r := by
  have hr_ne : r ≠ 0 := fun hz ↦ hr0 (by simp [hz])
  have hk : dVal lam = k := by
    rw [dVal_eq_rootMultiplicity_zero_pDivQPow, hfac, mul_comm,
      show Polynomial.X = Polynomial.X - Polynomial.C (0 : ℤ) by simp,
      Polynomial.rootMultiplicity_mul_X_sub_C_pow hr_ne,
      Polynomial.rootMultiplicity_eq_zero hr0, zero_add]
  refine ⟨hk, ?_⟩
  rw [rPoly_def, hk, hfac]
  exact Polynomial.mul_divByMonic_cancel_left r (Polynomial.monic_X_pow k)

/-- On `lam : Nat.Partition 0`, `dVal lam = 0` and `rPoly lam = 1`. -/
theorem dVal_and_rPoly_zero (lam : Nat.Partition 0) : dVal lam = 0 ∧ rPoly lam = 1 := by
  have he0 : eStat lam = 0 := by rw [eStat_def]; omega
  refine dVal_eq_of_pDivQPow_eq_X_pow_mul ?_ (by simp)
  rw [pDivQPow_def, pPoly_zero, he0, pow_zero, Polynomial.divByMonic_one, pow_zero, one_mul]

/-- On `(1ⁿ)`, `dVal` is `0` and `rPoly` is `1`. -/
theorem dVal_and_rPoly_ones (n : ℕ) :
    dVal (TauCeti.Nat.Partition.ones n) = 0 ∧ rPoly (TauCeti.Nat.Partition.ones n) = 1 := by
  have he0 : eStat (TauCeti.Nat.Partition.ones n) = 0 := by
    rw [eStat_def, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate, Nat.sub_self]
  refine dVal_eq_of_pDivQPow_eq_X_pow_mul ?_ (by simp)
  rw [pDivQPow_def, pPoly_ones, he0, pow_zero, Polynomial.divByMonic_one, pow_zero, one_mul]

/-- On `(2)`, `dVal` is `0` and `rPoly` is `1`. -/
theorem dVal_and_rPoly_indiscrete_two :
    dVal (Nat.Partition.indiscrete 2) = 0 ∧ rPoly (Nat.Partition.indiscrete 2) = 1 := by
  have he1 : eStat (Nat.Partition.indiscrete 2) = 1 := by
    rw [eStat_def, Nat.Partition.indiscrete_parts (by decide)]; simp
  refine dVal_eq_of_pDivQPow_eq_X_pow_mul ?_ (by simp)
  rw [pDivQPow_def, pPoly_indiscrete_two_eq_qPoly, he1, pow_one]
  have hdiv := Polynomial.mul_divByMonic_cancel_left (1 : Polynomial ℤ) qPoly_monic
  rw [mul_one] at hdiv; rw [hdiv, pow_zero, one_mul]

/-- On `(3)`, `dVal` is `1` and `rPoly` is `1`. -/
theorem dVal_and_rPoly_indiscrete_three :
    dVal (Nat.Partition.indiscrete 3) = 1 ∧ rPoly (Nat.Partition.indiscrete 3) = 1 :=
  dVal_eq_of_pDivQPow_eq_X_pow_mul
    (by rw [erratum_prop33b_zero_coeff.2.2.1, pow_one, mul_one]) (by simp)

/-- On `(2, 1)`, `dVal` is `0` and `rPoly` is `1 + 2 * Polynomial.X`. -/
theorem dVal_and_rPoly_two_one :
    let lam : (3 : ℕ).Partition := Nat.Partition.ofSums 3 (↑[2, 1]) (by decide)
    dVal lam = 0 ∧ rPoly lam = 1 + 2 * Polynomial.X := by
  intro lam
  have he1 : eStat lam = 1 := erratum_cor34_two_one.2.2
    (mem_sortedCorners.mp (sortedCorners_two_one ▸ List.mem_cons_self)) |>.1
  refine dVal_eq_of_pDivQPow_eq_X_pow_mul ?_ (by simp)
  rw [pDivQPow_def, example_two_one, he1, pow_one,
    Polynomial.mul_divByMonic_cancel_left _ qPoly_monic, pow_zero, one_mul]

end RemainderPoly

end Papers.arxiv_2204_00066
