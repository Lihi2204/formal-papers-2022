module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard von Stengel, "Zero-Sum Games and
   Linear Programming Duality", arXiv:2205.11196, https://arxiv.org/abs/2205.11196, DOI:
   https://doi.org/10.1287/moor.2022.0149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11196.Defs
public import PaperLib.Optimization.LinearProgramming.BasicFeasible
public import PaperLib.Optimization.LinearProgramming.StrictComplementarity

/-!
# Dantzig's Game Matrix, Tucker's Lemma, Gordan's Theorem, and Strict Complementarity

This module formalizes Sections 6 and 7 of Bernhard von
Stengel, *Zero-Sum Games and Linear Programming Duality* (`arXiv:2205.11196`):

- **Dantzig's skew-symmetric game matrix and Theorem 5**:
  `dantzigGameMatrix A b c` on `(m ⊕ n) ⊕ Unit`, skew-symmetry
  `dantzigGameMatrix_transpose_eq_neg`, and `dantzig_theorem` (zero game value, symmetric saddle
  strategy `z = (y, x, t)` with `B *ᵥ z ≤ 0`, optimality of `t⁻¹ • x` and `t⁻¹ • y` when `t > 0`,
  and `t = 0` with primal or dual infeasibility when `(B *ᵥ z) (.inr ()) < 0`).
- **Proposition 6**: `dantzig_complementarity_implies_farkas` showing that
  avoiding the `t = 0, (B *ᵥ z) (.inr ()) = 0` degeneracy for `c = 0` already proves Farkas's
  lemma `(\ref{fark})`.
- **Proposition 7 and Proposition 8**: `TuckerLemmaEq`
  (`(\ref{ltuck})`), `TuckerLemmaIneq` (`(\ref{ituck})`), `TuckerLemmaSkew` (`(\ref{stuck})`),
  their constructive equivalences, and mutual equivalence with Farkas's lemma `(\ref{farkeq})`.
- **Proposition 9 and Theorem 6**: Tucker's theorem
  `(\ref{tuck})`, skew-symmetric Tucker's theorem `(\ref{sT})`,
  `tuckerLemmaEq_implies_tuckerTheorem`, `tuckerTheorem_implies_tuckerSkewTheorem`,
  `gordan_implies_tuckerTheorem` via maximal nonnegative nullspace support `(\ref{supp})` and
  invertible row elimination `(\ref{CC})`–`(\ref{Go})`, and `tuckerTheorem_holds` bridged to
  `Matrix.exists_tucker_pair`.
- **Proposition 10**: `tuckerTheorem_implies_strict_complementarity` and
  `exists_strictly_complementary_optimal` deriving complementary slackness `(\ref{cs})` and
  strict complementarity `(\ref{strict})` via skew-symmetric Tucker's theorem on
  `dantzigGameMatrix A b c`, bridged to `LinearProgramming.IsIneqStrictlyComplementary`.

## Main declarations

- `Papers.arxiv_2205_11196.dantzigGameMatrix`,
  `Papers.arxiv_2205_11196.dantzigGameMatrix_transpose_eq_neg`,
  `Papers.arxiv_2205_11196.dantzig_theorem`,
  `Papers.arxiv_2205_11196.dantzig_complementarity_implies_farkas`.
- `Papers.arxiv_2205_11196.TuckerLemmaEq`, `Papers.arxiv_2205_11196.TuckerLemmaIneq`,
  `Papers.arxiv_2205_11196.TuckerLemmaSkew`,
  `Papers.arxiv_2205_11196.tuckerLemmaEq_implies_tuckerLemmaIneq`,
  `Papers.arxiv_2205_11196.tuckerLemmaIneq_implies_tuckerLemmaEq`,
  `Papers.arxiv_2205_11196.tuckerLemmaIneq_implies_tuckerLemmaSkew`,
  `Papers.arxiv_2205_11196.tuckerLemmaSkew_implies_tuckerLemmaIneq`,
  `Papers.arxiv_2205_11196.farkasEq_implies_tuckerLemmaEq`,
  `Papers.arxiv_2205_11196.tuckerLemmaEq_implies_farkasEq`.
- `Papers.arxiv_2205_11196.tuckerLemmaEq_implies_tuckerTheorem`,
  `Papers.arxiv_2205_11196.tuckerTheorem_implies_tuckerSkewTheorem`,
  `Papers.arxiv_2205_11196.gordan_implies_tuckerTheorem`,
  `Papers.arxiv_2205_11196.tuckerTheorem_holds`,
  `Papers.arxiv_2205_11196.tuckerTheorem_implies_strict_complementarity`,
  `Papers.arxiv_2205_11196.exists_strictly_complementary_optimal`.

## Source correspondence

- `9bsum.tex` (`\label{s-mmlp}`, equation
  `(\ref{B})`, Theorem `\ref{t-51}`, Propositions `\ref{p-Bfa}`, `\ref{p-tu}`, `\ref{p-tufa}`,
  `\ref{p-tucker}`, Theorem `\ref{t-gotu}`, Proposition `\ref{p-strict}`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_11196

/-! ### Section 6: Dantzig's game matrix and Theorem 5 -/

section DantzigGame

variable {m n R : Type*} [Ring R]

/-- Dantzig's skew-symmetric payoff matrix `B = [[0, A, -b], [-Aᵀ, 0, c], [bᵀ, -cᵀ, 0]]` on
`(m ⊕ n) ⊕ Unit`. -/
@[expose] def dantzigGameMatrix (A : Matrix m n R) (b : m → R) (c : n → R) :
    Matrix ((m ⊕ n) ⊕ Unit) ((m ⊕ n) ⊕ Unit) R :=
  Matrix.of fun r col ↦
    match r, col with
    | .inl (.inl _), .inl (.inl _) => 0
    | .inl (.inl i), .inl (.inr j) => A i j
    | .inl (.inl i), .inr () => -b i
    | .inl (.inr j), .inl (.inl i) => -A i j
    | .inl (.inr _), .inl (.inr _) => 0
    | .inl (.inr j), .inr () => c j
    | .inr (), .inl (.inl i) => b i
    | .inr (), .inl (.inr j) => -c j
    | .inr (), .inr () => 0

lemma dantzigGameMatrix_def (A : Matrix m n R) (b : m → R) (c : n → R) :
    dantzigGameMatrix A b c = Matrix.of fun r col ↦
      match r, col with
      | .inl (.inl _), .inl (.inl _) => 0
      | .inl (.inl i), .inl (.inr j) => A i j
      | .inl (.inl i), .inr () => -b i
      | .inl (.inr j), .inl (.inl i) => -A i j
      | .inl (.inr _), .inl (.inr _) => 0
      | .inl (.inr j), .inr () => c j
      | .inr (), .inl (.inl i) => b i
      | .inr (), .inl (.inr j) => -c j
      | .inr (), .inr () => 0 := rfl

@[simp, grind =] lemma dantzigGameMatrix_inl_inl_inl_inl
    (A : Matrix m n R) (b : m → R) (c : n → R) (i i' : m) :
    dantzigGameMatrix A b c (.inl (.inl i)) (.inl (.inl i')) = 0 := rfl

@[simp, grind =] lemma dantzigGameMatrix_inl_inl_inl_inr
    (A : Matrix m n R) (b : m → R) (c : n → R) (i : m) (j : n) :
    dantzigGameMatrix A b c (.inl (.inl i)) (.inl (.inr j)) = A i j := rfl

@[simp, grind =] lemma dantzigGameMatrix_inl_inl_inr
    (A : Matrix m n R) (b : m → R) (c : n → R) (i : m) :
    dantzigGameMatrix A b c (.inl (.inl i)) (.inr ()) = -b i := rfl

@[simp, grind =] lemma dantzigGameMatrix_inl_inr_inl_inl
    (A : Matrix m n R) (b : m → R) (c : n → R) (j : n) (i : m) :
    dantzigGameMatrix A b c (.inl (.inr j)) (.inl (.inl i)) = -A i j := rfl

@[simp, grind =] lemma dantzigGameMatrix_inl_inr_inl_inr
    (A : Matrix m n R) (b : m → R) (c : n → R) (j j' : n) :
    dantzigGameMatrix A b c (.inl (.inr j)) (.inl (.inr j')) = 0 := rfl

@[simp, grind =] lemma dantzigGameMatrix_inl_inr_inr
    (A : Matrix m n R) (b : m → R) (c : n → R) (j : n) :
    dantzigGameMatrix A b c (.inl (.inr j)) (.inr ()) = c j := rfl

@[simp, grind =] lemma dantzigGameMatrix_inr_inl_inl
    (A : Matrix m n R) (b : m → R) (c : n → R) (i : m) :
    dantzigGameMatrix A b c (.inr ()) (.inl (.inl i)) = b i := rfl

@[simp, grind =] lemma dantzigGameMatrix_inr_inl_inr
    (A : Matrix m n R) (b : m → R) (c : n → R) (j : n) :
    dantzigGameMatrix A b c (.inr ()) (.inl (.inr j)) = -c j := rfl

@[simp, grind =] lemma dantzigGameMatrix_inr_inr
    (A : Matrix m n R) (b : m → R) (c : n → R) :
    dantzigGameMatrix A b c (.inr ()) (.inr ()) = 0 := rfl

/-- Dantzig's game matrix `B` is skew-symmetric: `Bᵀ = -B`. -/
theorem dantzigGameMatrix_transpose_eq_neg (A : Matrix m n R) (b : m → R) (c : n → R) :
    (dantzigGameMatrix A b c)ᵀ = -dantzigGameMatrix A b c := by
  ext r col
  rcases r with (i | j) | ⟨⟩ <;> rcases col with (i' | j') | ⟨⟩ <;> simp [Subsingleton.elim _ ()]

private lemma dantzigGameMatrix_mulVec_inl_inl [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (z : (m ⊕ n) ⊕ Unit → ℝ) (i : m) :
    (dantzigGameMatrix A b c *ᵥ z) (.inl (.inl i)) =
      (A *ᵥ fun j ↦ z (.inl (.inr j))) i - b i * z (.inr ()) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    PUnit.default_eq_unit, dantzigGameMatrix_inl_inl_inl_inl, dantzigGameMatrix_inl_inl_inl_inr,
    dantzigGameMatrix_inl_inl_inr, zero_mul, Finset.sum_const_zero, zero_add, neg_mul]
  ring

private lemma dantzigGameMatrix_mulVec_inl_inr [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (z : (m ⊕ n) ⊕ Unit → ℝ) (j : n) :
    (dantzigGameMatrix A b c *ᵥ z) (.inl (.inr j)) =
      -(Aᵀ *ᵥ fun i ↦ z (.inl (.inl i))) j + c j * z (.inr ()) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    PUnit.default_eq_unit, dantzigGameMatrix_inl_inr_inl_inl, dantzigGameMatrix_inl_inr_inl_inr,
    dantzigGameMatrix_inl_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
    Finset.sum_neg_distrib, Matrix.transpose_apply]

private lemma dantzigGameMatrix_mulVec_inr [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (z : (m ⊕ n) ⊕ Unit → ℝ) :
    (dantzigGameMatrix A b c *ᵥ z) (.inr ()) =
      b ⬝ᵥ (fun i ↦ z (.inl (.inl i))) - c ⬝ᵥ (fun j ↦ z (.inl (.inr j))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    PUnit.default_eq_unit, dantzigGameMatrix_inr_inl_inl, dantzigGameMatrix_inr_inl_inr,
    dantzigGameMatrix_inr_inr, zero_mul, add_zero, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- **Theorem 5 (Dantzig 1951)**: Dantzig's skew-symmetric game matrix `B` has
game value `0` and admits a symmetric min-max and max-min strategy `z` with `B *ᵥ z ≤ 0`. Moreover,
for any `z = (y, x, t) ≥ 0` with `B *ᵥ z ≤ 0`, if `t > 0` then `t⁻¹ • x` is optimal for `(P)` and
`t⁻¹ • y` is optimal for `(D)`, whereas if `(B *ᵥ z) (.inr ()) < 0` then `t = 0` and at least one
of `(P)` or `(D)` is infeasible. -/
theorem dantzig_theorem [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    (∃ z : Convexity.StdSimplex ℝ ((m ⊕ n) ⊕ Unit),
      IsGameValue (dantzigGameMatrix A b c) 0 ∧
      IsSaddleStrategy (dantzigGameMatrix A b c) z z 0 ∧
      dantzigGameMatrix A b c *ᵥ ⇑z.weights ≤ 0) ∧
    ∀ z : (m ⊕ n) ⊕ Unit → ℝ,
      (∀ r, 0 ≤ z r) → dantzigGameMatrix A b c *ᵥ z ≤ 0 →
      let y : m → ℝ := fun i ↦ z (.inl (.inl i))
      let x : n → ℝ := fun j ↦ z (.inl (.inr j))
      let t : ℝ := z (.inr ())
      (0 < t → IsPrimalOptimal A b c (t⁻¹ • x) ∧ IsDualOptimal A b c (t⁻¹ • y)) ∧
      ((dantzigGameMatrix A b c *ᵥ z) (.inr ()) < 0 →
        t = 0 ∧ ((¬ ∃ x', IsPrimalFeasible A b x') ∨ (¬ ∃ y', IsDualFeasible A c y'))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, hBz⟩ :=
      exists_saddleStrategy_zero_of_transpose_eq_neg (dantzigGameMatrix_transpose_eq_neg A b c)
    obtain ⟨hmm, hmx⟩ := isSaddleStrategy_iff_isMinMax_and_isMaxMin.mp hz
    exact ⟨z, isGameValue_iff.mpr ⟨⟨z, hmm⟩, ⟨z, hmx⟩⟩, hz, hBz⟩
  · intro z hz0 hBz
    dsimp only
    set y : m → ℝ := fun i ↦ z (.inl (.inl i))
    set x : n → ℝ := fun j ↦ z (.inl (.inr j))
    set t : ℝ := z (.inr ())
    have hrow : ∀ i, (A *ᵥ x) i - b i * t ≤ 0 := fun i ↦ by
      simpa only [dantzigGameMatrix_mulVec_inl_inl, Pi.zero_apply] using hBz (.inl (.inl i))
    have hcol : ∀ j, -(Aᵀ *ᵥ y) j + c j * t ≤ 0 := fun j ↦ by
      simpa only [dantzigGameMatrix_mulVec_inl_inr, Pi.zero_apply] using hBz (.inl (.inr j))
    have hlast : b ⬝ᵥ y - c ⬝ᵥ x ≤ 0 := by
      simpa only [dantzigGameMatrix_mulVec_inr, Pi.zero_apply] using hBz (.inr ())
    have hfeas_of_pos : ∀ (ht : 0 < t),
        IsPrimalFeasible A b (t⁻¹ • x) ∧ IsDualFeasible A c (t⁻¹ • y) := fun ht ↦ by
      have ht_inv : 0 ≤ t⁻¹ := (inv_pos.mpr ht).le
      refine ⟨isPrimalFeasible_iff.mpr
          ⟨fun i ↦ ?_, fun j ↦ mul_nonneg ht_inv (hz0 (.inl (.inr j)))⟩,
        isDualFeasible_iff.mpr
          ⟨fun j ↦ ?_, fun i ↦ mul_nonneg ht_inv (hz0 (.inl (.inl i)))⟩⟩
      · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc t⁻¹ * (A *ᵥ x) i ≤ t⁻¹ * (b i * t) :=
              mul_le_mul_of_nonneg_left (sub_nonpos.mp (hrow i)) ht_inv
          _ = b i := by field_simp [ht.ne']
      · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc c j = t⁻¹ * (c j * t) := by field_simp [ht.ne']
          _ ≤ t⁻¹ * (Aᵀ *ᵥ y) j :=
              mul_le_mul_of_nonneg_left (by linarith [hcol j]) ht_inv
    refine ⟨fun ht ↦ ?_, fun hlt ↦ ?_⟩
    · obtain ⟨hx, hy⟩ := hfeas_of_pos ht
      have hle : b ⬝ᵥ (t⁻¹ • y) ≤ c ⬝ᵥ (t⁻¹ • x) := by
        simp only [dotProduct_smul, smul_eq_mul]
        exact sub_nonpos.mp <| by
          calc t⁻¹ * (b ⬝ᵥ y) - t⁻¹ * (c ⬝ᵥ x) = t⁻¹ * (b ⬝ᵥ y - c ⬝ᵥ x) := by ring
            _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le hlast
      have heq : c ⬝ᵥ (t⁻¹ • x) = b ⬝ᵥ (t⁻¹ • y) :=
        le_antisymm (weak_duality (A := A) hx hy) hle
      exact ⟨isPrimalOptimal_of_eq_dual hx hy heq, isDualOptimal_of_eq_primal hx hy heq⟩
    · rw [dantzigGameMatrix_mulVec_inr] at hlt
      have ht0 : t = 0 := by
        by_contra hne
        have ht : 0 < t := lt_of_le_of_ne (hz0 (.inr ())) (Ne.symm hne)
        obtain ⟨hx, hy⟩ := hfeas_of_pos ht
        have hwd := weak_duality (A := A) hx hy
        simp only [dotProduct_smul, smul_eq_mul] at hwd
        have hstrict : t⁻¹ * (b ⬝ᵥ y) < t⁻¹ * (c ⬝ᵥ x) :=
          mul_lt_mul_of_pos_left (sub_lt_zero.mp hlt) (inv_pos.mpr ht)
        linarith
      have hAx0 : ∀ i, (A *ᵥ x) i ≤ 0 := fun i ↦ by
        have hi := hrow i; rw [ht0, mul_zero, sub_zero] at hi; exact hi
      have hAy0 : ∀ j, 0 ≤ (Aᵀ *ᵥ y) j := fun j ↦ by
        have hj := hcol j; rw [ht0, mul_zero, add_zero] at hj; linarith
      refine ⟨ht0, ?_⟩
      rcases lt_or_ge (b ⬝ᵥ y) 0 with hby | hby
      · left
        rintro ⟨x', hx'⟩
        obtain ⟨hx'1, hx'2⟩ := isPrimalFeasible_iff.mp hx'
        have h1 : (Aᵀ *ᵥ y) ⬝ᵥ x' ≤ b ⬝ᵥ y :=
          calc (Aᵀ *ᵥ y) ⬝ᵥ x' = y ⬝ᵥ (A *ᵥ x') := by
                rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
            _ ≤ y ⬝ᵥ b := Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hx'1 i) (hz0 (.inl (.inl i)))
            _ = b ⬝ᵥ y := dotProduct_comm y b
        have h2 : 0 ≤ (Aᵀ *ᵥ y) ⬝ᵥ x' :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hAy0 j) (hx'2 j)
        linarith
      · right
        have hcx : 0 < c ⬝ᵥ x := by linarith
        rintro ⟨y', hy'⟩
        obtain ⟨hy'1, hy'2⟩ := isDualFeasible_iff.mp hy'
        have h1 : c ⬝ᵥ x ≤ y' ⬝ᵥ (A *ᵥ x) :=
          calc c ⬝ᵥ x ≤ (Aᵀ *ᵥ y') ⬝ᵥ x := Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (hy'1 j) (hz0 (.inl (.inr j)))
            _ = y' ⬝ᵥ (A *ᵥ x) := by
                rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
        have h2 : y' ⬝ᵥ (A *ᵥ x) ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy'2 i) (hAx0 i)
        linarith

/-- **Proposition 6**: for `c = 0`, if `B = dantzigGameMatrix A b 0` admits a
nonnegative vector `z` with `B *ᵥ z ≤ 0` and `0 < z (.inr ()) - (B *ᵥ z) (.inr ())`, then the
inequality form `(\ref{fark})` of Farkas's lemma holds for `(A, b)`. -/
theorem dantzig_complementarity_implies_farkas [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ)
    (hB : ∃ z : (m ⊕ n) ⊕ Unit → ℝ,
      (∀ r, 0 ≤ z r) ∧ dantzigGameMatrix A b 0 *ᵥ z ≤ 0 ∧
      0 < z (.inr ()) - (dantzigGameMatrix A b 0 *ᵥ z) (.inr ())) :
    (¬ ∃ x : n → ℝ, IsPrimalFeasible A b x) ↔
      ∃ y : m → ℝ, (∀ j, 0 ≤ (y ᵥ* A) j) ∧ (∀ i, 0 ≤ y i) ∧ y ⬝ᵥ b < 0 := by
  refine ⟨fun hno ↦ ?_, fun ⟨y, hyA, hy0, hyb⟩ ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨z, hz0, hBz, hpos⟩ := hB
    set y : m → ℝ := fun i ↦ z (.inl (.inl i))
    set x : n → ℝ := fun j ↦ z (.inl (.inr j))
    set t : ℝ := z (.inr ())
    have hrow : ∀ i, (A *ᵥ x) i - b i * t ≤ 0 := fun i ↦ by
      simpa only [dantzigGameMatrix_mulVec_inl_inl, Pi.zero_apply] using hBz (.inl (.inl i))
    have hcol : ∀ j, -(Aᵀ *ᵥ y) j ≤ 0 := fun j ↦ by
      simpa only [dantzigGameMatrix_mulVec_inl_inr, Pi.zero_apply, zero_mul, add_zero] using
        hBz (.inl (.inr j))
    have hlast_pos : 0 < t - b ⬝ᵥ y := by
      simpa only [dantzigGameMatrix_mulVec_inr, zero_dotProduct, sub_zero] using hpos
    rcases (hz0 (.inr ())).eq_or_lt with ht0 | ht
    · refine ⟨y, fun j ↦ ?_, fun i ↦ hz0 (.inl (.inl i)), ?_⟩
      · have hj := hcol j; rw [Matrix.mulVec_transpose] at hj; linarith
      · rw [dotProduct_comm]; linarith [show t = 0 from ht0.symm]
    · exfalso
      refine hno ⟨t⁻¹ • x, isPrimalFeasible_iff.mpr
        ⟨fun i ↦ ?_, fun j ↦ mul_nonneg (inv_pos.mpr ht).le (hz0 (.inl (.inr j)))⟩⟩
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      calc t⁻¹ * (A *ᵥ x) i ≤ t⁻¹ * (b i * t) :=
            mul_le_mul_of_nonneg_left (sub_nonpos.mp (hrow i)) (inv_pos.mpr ht).le
        _ = b i := by
            calc t⁻¹ * (b i * t) = (t⁻¹ * t) * b i := by ring
              _ = b i := by rw [inv_mul_cancel₀ ht.ne', one_mul]
  · obtain ⟨hx1, hx2⟩ := isPrimalFeasible_iff.mp hx
    have h1 : 0 ≤ (y ᵥ* A) ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hyA j) (hx2 j)
    have h2 : y ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ b :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx1 i) (hy0 i)
    rw [Matrix.dotProduct_mulVec] at h2
    linarith

end DantzigGame

/-! ### Section 6 (cont.): Propositions 7 and 8 (Tucker's Lemma and Farkas's Lemma) -/

section TuckerLemmas

variable {m n k R K : Type*}

/-- Equality-form Tucker's lemma at column `j₀`: there exist `y` and `x ≥ 0`
with `y ᵥ* A ≥ 0`, `A *ᵥ x = 0`, and `x j₀ + (y ᵥ* A) j₀ > 0`. -/
@[expose] def TuckerLemmaEq [Fintype m] [Fintype n] [Semiring R] [PartialOrder R]
    (A : Matrix m n R) (j₀ : n) : Prop :=
  ∃ (y : m → R) (x : n → R),
    (∀ j, 0 ≤ (y ᵥ* A) j) ∧ (∀ j, 0 ≤ x j) ∧ A *ᵥ x = 0 ∧ 0 < x j₀ + (y ᵥ* A) j₀

lemma tuckerLemmaEq_def [Fintype m] [Fintype n] [Semiring R] [PartialOrder R]
    (A : Matrix m n R) (j₀ : n) :
    TuckerLemmaEq A j₀ = ∃ (y : m → R) (x : n → R),
      (∀ j, 0 ≤ (y ᵥ* A) j) ∧ (∀ j, 0 ≤ x j) ∧ A *ᵥ x = 0 ∧ 0 < x j₀ + (y ᵥ* A) j₀ := rfl

@[simp, grind =] lemma tuckerLemmaEq_iff [Fintype m] [Fintype n] [Semiring R] [PartialOrder R]
    {A : Matrix m n R} {j₀ : n} :
    TuckerLemmaEq A j₀ ↔ ∃ (y : m → R) (x : n → R),
      (∀ j, 0 ≤ (y ᵥ* A) j) ∧ (∀ j, 0 ≤ x j) ∧ A *ᵥ x = 0 ∧ 0 < x j₀ + (y ᵥ* A) j₀ := .rfl

/-- Inequality-form Tucker's lemma at column `j₀`: there exist `y ≥ 0` and
`x ≥ 0` with `y ᵥ* A ≥ 0`, `A *ᵥ x ≤ 0`, and `x j₀ + (y ᵥ* A) j₀ > 0`. -/
@[expose] def TuckerLemmaIneq [Fintype m] [Fintype n] [Semiring R] [PartialOrder R]
    (A : Matrix m n R) (j₀ : n) : Prop :=
  ∃ (y : m → R) (x : n → R),
    (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ (y ᵥ* A) j) ∧ (∀ j, 0 ≤ x j) ∧
      (∀ i, (A *ᵥ x) i ≤ 0) ∧ 0 < x j₀ + (y ᵥ* A) j₀

lemma tuckerLemmaIneq_def [Fintype m] [Fintype n] [Semiring R] [PartialOrder R]
    (A : Matrix m n R) (j₀ : n) :
    TuckerLemmaIneq A j₀ = ∃ (y : m → R) (x : n → R),
      (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ (y ᵥ* A) j) ∧ (∀ j, 0 ≤ x j) ∧
        (∀ i, (A *ᵥ x) i ≤ 0) ∧ 0 < x j₀ + (y ᵥ* A) j₀ := rfl

@[simp, grind =] lemma tuckerLemmaIneq_iff [Fintype m] [Fintype n] [Semiring R] [PartialOrder R]
    {A : Matrix m n R} {j₀ : n} :
    TuckerLemmaIneq A j₀ ↔ ∃ (y : m → R) (x : n → R),
      (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ (y ᵥ* A) j) ∧ (∀ j, 0 ≤ x j) ∧
        (∀ i, (A *ᵥ x) i ≤ 0) ∧ 0 < x j₀ + (y ᵥ* A) j₀ := .rfl

/-- Skew-symmetric Tucker's lemma at index `i₀`: there exists `z ≥ 0` with
`B *ᵥ z ≤ 0` and `z i₀ - (B *ᵥ z) i₀ > 0`. -/
@[expose] def TuckerLemmaSkew [Fintype k] [Ring R] [PartialOrder R]
    (B : Matrix k k R) (i₀ : k) : Prop :=
  ∃ z : k → R, (∀ i, 0 ≤ z i) ∧ (∀ i, (B *ᵥ z) i ≤ 0) ∧ 0 < z i₀ - (B *ᵥ z) i₀

lemma tuckerLemmaSkew_def [Fintype k] [Ring R] [PartialOrder R]
    (B : Matrix k k R) (i₀ : k) :
    TuckerLemmaSkew B i₀ =
      ∃ z : k → R, (∀ i, 0 ≤ z i) ∧ (∀ i, (B *ᵥ z) i ≤ 0) ∧ 0 < z i₀ - (B *ᵥ z) i₀ := rfl

@[simp, grind =] lemma tuckerLemmaSkew_iff [Fintype k] [Ring R] [PartialOrder R]
    {B : Matrix k k R} {i₀ : k} :
    TuckerLemmaSkew B i₀ ↔
      ∃ z : k → R, (∀ i, 0 ≤ z i) ∧ (∀ i, (B *ᵥ z) i ≤ 0) ∧ 0 < z i₀ - (B *ᵥ z) i₀ := .rfl

/-- **Proposition 7 (Part 1)**: `TuckerLemmaEq` on `[I  A]` implies
`TuckerLemmaIneq` on `A`. -/
theorem tuckerLemmaEq_implies_tuckerLemmaIneq [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (A : Matrix m n R) (j₀ : n)
    (h : TuckerLemmaEq (Matrix.of fun r (c : m ⊕ n) ↦
      match c with | .inl i => if r = i then (1 : R) else 0 | .inr j => A r j) (.inr j₀)) :
    TuckerLemmaIneq A j₀ := by
  obtain ⟨y, w, hyM, hw0, hMw, hpos⟩ := h
  let x : n → R := fun j ↦ w (.inr j)
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ by
    simpa [Matrix.vecMul, dotProduct] using hyM (.inl i)
  have hyA : ∀ j, 0 ≤ (y ᵥ* A) j := fun j ↦ by
    simpa [Matrix.vecMul, dotProduct] using hyM (.inr j)
  have hAx : ∀ i, (A *ᵥ x) i ≤ 0 := fun i ↦ by
    have hi := congrFun hMw i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
    have hneg : -(A *ᵥ x) i = w (.inl i) := (eq_neg_of_add_eq_zero_left hi).symm
    exact neg_nonneg.mp (hneg ▸ hw0 (.inl i))
  have hpos' : 0 < x j₀ + (y ᵥ* A) j₀ := by
    simpa [x, Matrix.vecMul, dotProduct] using hpos
  exact ⟨y, x, hy0, hyA, fun j ↦ hw0 (.inr j), hAx, hpos'⟩

/-- **Proposition 7 (Part 2)**: `TuckerLemmaIneq` on `[A; -A]` implies
`TuckerLemmaEq` on `A`. -/
theorem tuckerLemmaIneq_implies_tuckerLemmaEq [Fintype m] [Fintype n]
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (A : Matrix m n R) (j₀ : n)
    (h : TuckerLemmaIneq (Matrix.of fun (r : m ⊕ m) j ↦
      match r with | .inl i => A i j | .inr i => -A i j) j₀) :
    TuckerLemmaEq A j₀ := by
  obtain ⟨u, x, hu0, huM, hx0, hMx, hpos⟩ := h
  let y : m → R := fun i ↦ u (.inl i) - u (.inr i)
  have hyA_eq : ∀ j, (y ᵥ* A) j = (u ᵥ* Matrix.of fun (r : m ⊕ m) j' ↦
      match r with | .inl i => A i j' | .inr i => -A i j') j := fun j ↦ by
    simp only [y, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.of_apply, sub_eq_add_neg,
      add_mul, neg_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨y, x, fun j ↦ hyA_eq j ▸ huM j, hx0, funext fun i ↦ le_antisymm ?_ ?_, ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using hMx (.inl i)
  · have hi := hMx (.inr i)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib] at hi
    exact neg_nonpos.mp hi
  · rwa [hyA_eq j₀]

/-- **Proposition 7 (Part 3)**: `TuckerLemmaIneq` on a skew-symmetric matrix `B`
implies `TuckerLemmaSkew` on `B` via `z = x + y`. -/
theorem tuckerLemmaIneq_implies_tuckerLemmaSkew [Fintype k]
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {B : Matrix k k R} (hB : Bᵀ = -B) (i₀ : k)
    (h : TuckerLemmaIneq B i₀) :
    TuckerLemmaSkew B i₀ := by
  obtain ⟨y, x, hy0, hyB, hx0, hBx, hpos⟩ := h
  have hBy : B *ᵥ y = -(y ᵥ* B) := by
    have h1 : Bᵀ *ᵥ y = y ᵥ* B := Matrix.mulVec_transpose B y
    rw [hB, Matrix.neg_mulVec] at h1
    exact neg_eq_iff_eq_neg.mp h1
  refine ⟨x + y, fun i ↦ add_nonneg (hx0 i) (hy0 i), fun i ↦ ?_, ?_⟩
  · simp only [Matrix.mulVec_add, hBy, Pi.add_apply, Pi.neg_apply]
    exact add_nonpos (hBx i) (neg_nonpos.mpr (hyB i))
  · simp only [Matrix.mulVec_add, hBy, Pi.add_apply, Pi.neg_apply]
    have heq : x i₀ + y i₀ - ((B *ᵥ x) i₀ + -(y ᵥ* B) i₀) =
        (x i₀ + (y ᵥ* B) i₀) + (y i₀ + -(B *ᵥ x) i₀) := by abel
    rw [heq]
    exact add_pos_of_pos_of_nonneg hpos (add_nonneg (hy0 i₀) (neg_nonneg.mpr (hBx i₀)))

/-- **Proposition 7 (Part 4)**: `TuckerLemmaSkew` on the skew-symmetric block
matrix `[[0, A], [-Aᵀ, 0]]` implies `TuckerLemmaIneq` on `A`. -/
theorem tuckerLemmaSkew_implies_tuckerLemmaIneq [Fintype m] [Fintype n]
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (A : Matrix m n R) (j₀ : n)
    (h : TuckerLemmaSkew (Matrix.of fun (r c : m ⊕ n) ↦
      match r, c with
      | .inl _, .inl _ => (0 : R)
      | .inl i, .inr j => A i j
      | .inr j, .inl i => -A i j
      | .inr _, .inr _ => 0) (.inr j₀)) :
    TuckerLemmaIneq A j₀ := by
  obtain ⟨z, hz0, hBz, hpos⟩ := h
  let y : m → R := fun i ↦ z (.inl i)
  let x : n → R := fun j ↦ z (.inr j)
  have hAx : ∀ i, (A *ᵥ x) i ≤ 0 := fun i ↦ by
    simpa [x, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type] using hBz (.inl i)
  have hyA_neg : ∀ j, -((y ᵥ* A) j) ≤ 0 := fun j ↦ by
    simpa [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib, mul_comm] using
      hBz (.inr j)
  refine ⟨y, x, fun i ↦ hz0 (.inl i), fun j ↦ neg_nonpos.mp (hyA_neg j),
    fun j ↦ hz0 (.inr j), hAx, ?_⟩
  have hpos' : 0 < x j₀ - -((y ᵥ* A) j₀) := by
    simpa [x, y, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib, mul_comm] using
      hpos
  rwa [sub_neg_eq_add] at hpos'

/-- **Proposition 8**: Farkas's lemma `(\ref{farkeq})` applied to the columns
of `A` other than `j₀` and right-hand side `-A · j₀` proves Tucker's lemma `(\ref{ltuck})`. -/
theorem farkasEq_implies_tuckerLemmaEq [Fintype m] [Fintype n] [DecidableEq n]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix m n R) (j₀ : n)
    (hFarkas :
      let A' : Matrix m {j : n // j ≠ j₀} R := Matrix.of fun i j ↦ A i j.1
      let b' : m → R := fun i ↦ -A i j₀
      (¬ ∃ z : {j : n // j ≠ j₀} → R, A' *ᵥ z = b' ∧ ∀ j, 0 ≤ z j) ↔
        ∃ y : m → R, (∀ j, 0 ≤ (y ᵥ* A') j) ∧ y ⬝ᵥ b' < 0) :
    TuckerLemmaEq A j₀ := by
  dsimp only at hFarkas
  let A' : Matrix m {j : n // j ≠ j₀} R := Matrix.of fun i j ↦ A i j.1
  let b' : m → R := fun i ↦ -A i j₀
  by_cases hex : ∃ z : {j : n // j ≠ j₀} → R, A' *ᵥ z = b' ∧ ∀ j, 0 ≤ z j
  · obtain ⟨z, hAz, hz0⟩ := hex
    let x : n → R := fun j ↦ if h : j = j₀ then 1 else z ⟨j, h⟩
    refine ⟨0, x, fun _ ↦ by simp, fun j ↦ ?_, funext fun i ↦ ?_, ?_⟩
    · dsimp only [x]
      split_ifs with h
      · exact zero_le_one
      · exact hz0 ⟨j, h⟩
    · have hi := congrFun hAz i
      have hsplit : (A *ᵥ x) i = (A' *ᵥ z) i + A i j₀ := by
        simp only [Matrix.mulVec, dotProduct, x]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [↓reduceDIte, mul_one, add_comm]
        congr 1
        symm
        refine Finset.sum_bij (fun (j : {j : n // j ≠ j₀}) _ ↦ j.1)
          (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ ↦ ?_)
        simp [A', j.2]
      rw [hsplit, hi]
      simp [b']
    · simp [x]
  · obtain ⟨y, hyA', hyb'⟩ := hFarkas.mp hex
    have hyj₀ : 0 < (y ᵥ* A) j₀ := by
      have hb : y ⬝ᵥ b' = -((y ᵥ* A) j₀) := by
        simp [b', Matrix.vecMul, dotProduct, mul_neg, Finset.sum_neg_distrib]
      linarith
    refine ⟨y, 0, fun j ↦ ?_, fun _ ↦ le_rfl, Matrix.mulVec_zero A, by simpa using hyj₀⟩
    by_cases hj : j = j₀
    · subst hj; exact hyj₀.le
    · simpa [A', Matrix.vecMul, dotProduct] using hyA' ⟨j, hj⟩

/-- **Tucker (1956) derivation of Farkas's lemma**: applying `TuckerLemmaEq` to `[A  -b]` at the
last column yields Farkas's lemma `(\ref{farkeq})`. -/
theorem tuckerLemmaEq_implies_farkasEq [Fintype m] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix m n K) (b : m → K)
    (hTucker : TuckerLemmaEq (Matrix.of fun i (c : n ⊕ Unit) ↦
      match c with | .inl j => A i j | .inr () => -b i) (.inr ())) :
    (¬ ∃ x : n → K, A *ᵥ x = b ∧ ∀ j, 0 ≤ x j) ↔
      ∃ y : m → K, (∀ j, 0 ≤ (y ᵥ* A) j) ∧ y ⬝ᵥ b < 0 := by
  refine ⟨fun hno ↦ ?_, fun ⟨y, hyA, hyb⟩ ⟨x, hAx, hx0⟩ ↦ ?_⟩
  · obtain ⟨y, w, hyM, hw0, hMw, hpos⟩ := hTucker
    let x : n → K := fun j ↦ w (.inl j)
    let t : K := w (.inr ())
    have hyA : ∀ j, 0 ≤ (y ᵥ* A) j := fun j ↦ by
      simpa [Matrix.vecMul, dotProduct] using hyM (.inl j)
    have hpos' : 0 < t - y ⬝ᵥ b := by
      have hp : (y ᵥ* Matrix.of fun i (c : n ⊕ Unit) ↦
          match c with | .inl j => A i j | .inr () => -b i) (.inr ()) = -(y ⬝ᵥ b) := by
        simp [Matrix.vecMul, dotProduct, mul_neg, Finset.sum_neg_distrib]
      rw [hp] at hpos
      change 0 < t + -(y ⬝ᵥ b) at hpos
      linarith
    have hAxb : ∀ i, (A *ᵥ x) i = b i * t := fun i ↦ by
      have hi := congrFun hMw i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, PUnit.default_eq_unit, neg_mul, Pi.zero_apply] at hi
      change (A *ᵥ x) i + -(b i * t) = 0 at hi
      linarith
    rcases (hw0 (.inr ())).eq_or_lt with ht0 | ht
    · refine ⟨y, hyA, ?_⟩
      have ht' : t = 0 := ht0.symm
      linarith
    · exfalso
      refine hno ⟨t⁻¹ • x, funext fun i ↦ ?_, fun j ↦ mul_nonneg (inv_pos.mpr ht).le (hw0 (.inl j))⟩
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hAxb i]
      calc t⁻¹ * (b i * t) = (t⁻¹ * t) * b i := by ring
        _ = b i := by rw [inv_mul_cancel₀ ht.ne', one_mul]
  · have h1 : 0 ≤ (y ᵥ* A) ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hyA j) (hx0 j)
    have h2 : (y ᵥ* A) ⬝ᵥ x = y ⬝ᵥ b := by rw [← Matrix.dotProduct_mulVec, hAx]
    linarith

end TuckerLemmas

/-! ### Section 7: Tucker's Theorem, Gordan's Theorem, and Strict Complementarity -/

section TuckerTheoremAndGordan

variable {m n k p R K : Type*}

/-- **Proposition 9**: summing solutions to Tucker's lemma `(\ref{ltuck})`
over all columns `j` yields Tucker's theorem `(\ref{tuck})`. -/
theorem tuckerLemmaEq_implies_tuckerTheorem [Fintype m] [Fintype n]
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R] [IsOrderedCancelAddMonoid R]
    (A : Matrix m n R) (h : ∀ j : n, TuckerLemmaEq A j) :
    ∃ (y : m → R) (x : n → R),
      (∀ j, 0 ≤ (y ᵥ* A) j) ∧ (∀ j, 0 ≤ x j) ∧ A *ᵥ x = 0 ∧ ∀ j, 0 < x j + (y ᵥ* A) j := by
  choose y x hyA hx0 hAx hpos using h
  refine ⟨∑ j : n, y j, ∑ j : n, x j, fun j₀ ↦ ?_, fun j₀ ↦ ?_, ?_, fun j₀ ↦ ?_⟩
  · have hvec : ((∑ j : n, y j) ᵥ* A) j₀ = ∑ j : n, (y j ᵥ* A) j₀ := by
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hvec]
    exact Finset.sum_nonneg fun j _ ↦ hyA j j₀
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ ↦ hx0 j j₀
  · rw [Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun j _ ↦ hAx j
  · have hvec : ((∑ j : n, y j) ᵥ* A) j₀ = ∑ j : n, (y j ᵥ* A) j₀ := by
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [Finset.sum_apply, hvec, ← Finset.sum_add_distrib]
    exact Finset.sum_pos'
      (fun j _ ↦ add_nonneg (hx0 j j₀) (hyA j j₀))
      ⟨j₀, Finset.mem_univ j₀, hpos j₀⟩

/-- Tucker's theorem applied to `[I  B]` yields skew-symmetric Tucker's theorem `(\ref{sT})` for
skew-symmetric `B`. -/
theorem tuckerTheorem_implies_tuckerSkewTheorem [Fintype k] [DecidableEq k]
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {B : Matrix k k R} (hB : Bᵀ = -B)
    (h : ∃ (y : k → R) (w : k ⊕ k → R),
      (∀ j, 0 ≤ (y ᵥ* Matrix.of fun r (c : k ⊕ k) ↦
        match c with | .inl i => if r = i then (1 : R) else 0 | .inr i => B r i) j) ∧
      (∀ j, 0 ≤ w j) ∧
      (Matrix.of fun r (c : k ⊕ k) ↦
        match c with | .inl i => if r = i then (1 : R) else 0 | .inr i => B r i) *ᵥ w = 0 ∧
      ∀ j, 0 < w j + (y ᵥ* Matrix.of fun r (c : k ⊕ k) ↦
        match c with | .inl i => if r = i then (1 : R) else 0 | .inr i => B r i) j) :
    ∃ z : k → R, (∀ i, 0 ≤ z i) ∧ (∀ i, (B *ᵥ z) i ≤ 0) ∧ ∀ i, 0 < z i - (B *ᵥ z) i := by
  obtain ⟨y, w, hyM, hw0, hMw, hpos⟩ := h
  let x : k → R := fun i ↦ w (.inr i)
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ by
    simpa [Matrix.vecMul, dotProduct] using hyM (.inl i)
  have hyB : ∀ i, 0 ≤ (y ᵥ* B) i := fun i ↦ by
    simpa [Matrix.vecMul, dotProduct] using hyM (.inr i)
  have hBx : ∀ i, (B *ᵥ x) i ≤ 0 := fun i ↦ by
    have hi := congrFun hMw i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
    have hneg : -(B *ᵥ x) i = w (.inl i) := (eq_neg_of_add_eq_zero_left hi).symm
    exact neg_nonneg.mp (hneg ▸ hw0 (.inl i))
  have hBy : B *ᵥ y = -(y ᵥ* B) := by
    have h1 : Bᵀ *ᵥ y = y ᵥ* B := Matrix.mulVec_transpose B y
    rw [hB, Matrix.neg_mulVec] at h1
    exact neg_eq_iff_eq_neg.mp h1
  refine ⟨x + y, fun i ↦ add_nonneg (hw0 (.inr i)) (hy0 i), fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.mulVec_add, hBy, Pi.add_apply, Pi.neg_apply]
    exact add_nonpos (hBx i) (neg_nonpos.mpr (hyB i))
  · have hpos' : 0 < x i + (y ᵥ* B) i := by
      simpa [x, Matrix.vecMul, dotProduct] using hpos (.inr i)
    simp only [Matrix.mulVec_add, hBy, Pi.add_apply, Pi.neg_apply]
    have heq : x i + y i - ((B *ᵥ x) i + -(y ᵥ* B) i) =
        (x i + (y ᵥ* B) i) + (y i + -(B *ᵥ x) i) := by abel
    rw [heq]
    exact add_pos_of_pos_of_nonneg hpos' (add_nonneg (hy0 i) (neg_nonneg.mpr (hBx i)))

private lemma exists_maximal_support_nullspace [Fintype n] (A : Matrix m n ℝ) :
    ∃ (S : Finset n) (x : n → ℝ),
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = 0 ∧ (∀ j, j ∈ S ↔ 0 < x j) ∧
      ∀ x' : n → ℝ, (∀ j, 0 ≤ x' j) → A *ᵥ x' = 0 → ∀ j, 0 < x' j → j ∈ S := by
  classical
  let supp : (n → ℝ) → Finset n := fun x ↦ Finset.univ.filter fun j ↦ 0 < x j
  let cand : Set (Finset n) :=
    {S | ∃ x : n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = 0 ∧ supp x = S}
  have hne : cand.Nonempty := ⟨∅, 0, fun _ ↦ le_rfl, Matrix.mulVec_zero A, by ext j; simp [supp]⟩
  obtain ⟨S, hS, hmax⟩ := cand.toFinite.toFinset.exists_max_image (fun T : Finset n ↦ T.card)
    (Set.Finite.toFinset_nonempty _ |>.mpr hne)
  obtain ⟨x, hx0, hAx, hsupp⟩ := (Set.Finite.mem_toFinset _).mp hS
  refine ⟨S, x, hx0, hAx, fun j ↦ by simp [← hsupp, supp], fun x' hx'0 hAx' j hj ↦ ?_⟩
  have hsum_mem : supp (x + x') ∈ cand.toFinite.toFinset :=
    (Set.Finite.mem_toFinset _).mpr ⟨x + x', fun i ↦ add_nonneg (hx0 i) (hx'0 i),
      by rw [Matrix.mulVec_add, hAx, hAx', add_zero], rfl⟩
  have hsub : S ⊆ supp (x + x') := fun i hi ↦ by
    have hi' : 0 < x i := by simpa [← hsupp, supp] using hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, add_pos_of_pos_of_nonneg hi' (hx'0 i)⟩
  have heq : S = supp (x + x') :=
    Finset.eq_of_subset_of_card_le hsub (hmax _ hsum_mem)
  rw [heq]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, add_pos_of_nonneg_of_pos (hx0 j) hj⟩

private lemma exists_row_basis_elimination [Fintype m] [DecidableEq m]
    (AS : Matrix m p ℝ) :
    ∃ (R_bas : Finset m) (z : {i // i ∈ Finset.univ \ R_bas} → {i // i ∈ R_bas} → ℝ),
      LinearIndependent ℝ (fun b : {i // i ∈ R_bas} ↦ fun s : p ↦ AS b.1 s) ∧
      ∀ (r : {i // i ∈ Finset.univ \ R_bas}) (s : p),
        AS r.1 s = ∑ b : {i // i ∈ R_bas}, z r b * AS b.1 s := by
  classical
  let row : m → (p → ℝ) := fun i s ↦ AS i s
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℝ (Set.range row)
  have hBfin_set : B.Finite := (Set.finite_range row).subset hBsub
  let Bfin : Finset (p → ℝ) := hBfin_set.toFinset
  have hBfin_sub : ∀ v ∈ Bfin, v ∈ Set.range row := fun v hv ↦
    hBsub (hBfin_set.mem_toFinset.mp hv)
  choose idx hidx using fun v : {v // v ∈ Bfin} ↦ hBfin_sub v.1 v.2
  have hidx_inj : Function.Injective idx := fun v₁ v₂ heq ↦
    Subtype.ext ((hidx v₁).symm.trans ((congrArg row heq).trans (hidx v₂)))
  let R_bas : Finset m := Bfin.attach.image idx
  let equiv : {v // v ∈ Bfin} ≃ {i // i ∈ R_bas} :=
    (Equiv.ofInjective idx hidx_inj).trans
      (Equiv.subtypeEquivRight fun x ↦ by simp [R_bas])
  have hRli : LinearIndependent ℝ (fun b : {i // i ∈ R_bas} ↦ row b.1) := by
    have hli0 : LinearIndependent ℝ (fun v : {v // v ∈ Bfin} ↦ v.1) :=
      hBli.comp (fun v : {v // v ∈ Bfin} ↦ ⟨v.1, hBfin_set.mem_toFinset.mp v.2⟩)
        (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    have hli1 : LinearIndependent ℝ (fun v : {v // v ∈ Bfin} ↦ row (equiv v).1) := by
      have hfun : (fun v : {v // v ∈ Bfin} ↦ row (equiv v).1) = (fun v : {v // v ∈ Bfin} ↦ v.1) :=
        funext fun v ↦ by
          dsimp only [equiv, Equiv.trans_apply, Equiv.ofInjective_apply,
            Equiv.subtypeEquivRight_apply]
          exact hidx v
      rw [hfun]
      exact hli0
    have hcomp := hli1.comp equiv.symm equiv.symm.injective
    have hfun2 : ((fun v : {v // v ∈ Bfin} ↦ row (equiv v).1) ∘ equiv.symm) =
        (fun b : {i // i ∈ R_bas} ↦ row b.1) :=
      funext fun b ↦ by simp
    rwa [hfun2] at hcomp
  have hspan_eq : Submodule.span ℝ (Set.range fun b : {i // i ∈ R_bas} ↦ row b.1) =
      Submodule.span ℝ B := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
      dsimp only
      rw [hidx v]
      exact Submodule.subset_span (hBfin_set.mem_toFinset.mp v.2)
    · refine Submodule.span_le.mpr fun v hv ↦ ?_
      have hv' : v ∈ Bfin := hBfin_set.mem_toFinset.mpr hv
      refine Submodule.subset_span ⟨equiv ⟨v, hv'⟩, ?_⟩
      dsimp only [equiv, Equiv.trans_apply, Equiv.ofInjective_apply, Equiv.subtypeEquivRight_apply]
      exact hidx ⟨v, hv'⟩
  have hmem : ∀ r : {i // i ∈ Finset.univ \ R_bas},
      ∃ zr : {i // i ∈ R_bas} → ℝ, ∑ b : {i // i ∈ R_bas}, zr b • row b.1 = row r.1 := fun r ↦ by
    have hr_span : row r.1 ∈ Submodule.span ℝ (Set.range fun b : {i // i ∈ R_bas} ↦ row b.1) := by
      rw [hspan_eq, hBspan]
      exact Submodule.subset_span ⟨r.1, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp hr_span
  choose z hz using hmem
  exact ⟨R_bas, z, hRli, fun r s ↦ by simpa [row, mul_comm] using (congrFun (hz r) s).symm⟩

private lemma surjective_mulVec_of_row_linearIndependent [Finite k] [Fintype p]
    {F : Matrix k p ℝ} (hli : LinearIndependent ℝ (fun b : k ↦ fun s : p ↦ F b s))
    (v : k → ℝ) : ∃ x : p → ℝ, F *ᵥ x = v := by
  cases nonempty_fintype k
  by_contra hno
  obtain ⟨u, huF, huv⟩ := (Matrix.not_exists_mulVec_eq_iff F v).mp hno
  have hu0 : u = 0 := funext (Fintype.linearIndependent_iff.mp hli u (funext fun s ↦ by
    simpa [Matrix.vecMul, dotProduct, mul_comm] using congrFun huF s))
  simp [hu0] at huv

/-- **Theorem 6**: Gordan's theorem `(\ref{gordan})` proves Tucker's theorem
`(\ref{tuck})` via maximal nonnegative nullspace support `(\ref{supp})` and invertible row
elimination `(\ref{CC})`–`(\ref{Go})`. -/
theorem gordan_implies_tuckerTheorem [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (hGordan : ∀ {p q : Type} [Fintype p] [Fintype q] (D : Matrix p q ℝ),
      (¬ ∃ x : q → ℝ, D *ᵥ x = 0 ∧ (∀ j, 0 ≤ x j) ∧ x ≠ 0) ↔
        ∃ w : p → ℝ, ∀ j, 0 < (w ᵥ* D) j) :
    ∃ (y : m → ℝ) (x : n → ℝ),
      (∀ j, 0 ≤ (y ᵥ* A) j) ∧ (∀ j, 0 ≤ x j) ∧ A *ᵥ x = 0 ∧ ∀ j, 0 < x j + (y ᵥ* A) j := by
  classical
  obtain ⟨S, xtilde, hx0, hAx, hSiff, hSmax⟩ := exists_maximal_support_nullspace A
  let J : Finset n := Finset.univ \ S
  by_cases hJ : J = ∅
  · refine ⟨0, xtilde, fun _ ↦ by simp, hx0, hAx, fun j ↦ ?_⟩
    have hjS : j ∈ S := by
      by_contra hj
      have : j ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hJ] at this; exact Finset.notMem_empty j this
    simpa using (hSiff j).mp hjS
  · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
    let AS : Matrix m {j // j ∈ S} ℝ := Matrix.of fun i s ↦ A i s.1
    let AJ : Matrix m {j // j ∈ J} ℝ := Matrix.of fun i j ↦ A i j.1
    obtain ⟨R_bas, z, hRli, hz_eq⟩ := exists_row_basis_elimination AS
    let R_rem : Finset m := Finset.univ \ R_bas
    by_cases hR : R_rem = ∅
    · exfalso
      obtain ⟨j₀, hj₀J⟩ := hJne
      have hj₀S : j₀ ∉ S := (Finset.mem_sdiff.mp hj₀J).2
      have hAS_li : LinearIndependent ℝ (fun i : m ↦ fun s : {j // j ∈ S} ↦ AS i s) := by
        have hmem_bas : ∀ i : m, i ∈ R_bas := fun i ↦ by
          by_contra hi
          have : i ∈ R_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          rw [hR] at this; exact Finset.notMem_empty i this
        let e : m ≃ {i // i ∈ R_bas} := ⟨fun i ↦ ⟨i, hmem_bas i⟩, Subtype.val,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
        exact hRli.comp e e.injective
      obtain ⟨xhat, hxhat⟩ := surjective_mulVec_of_row_linearIndependent hAS_li (fun i ↦ A i j₀)
      let α : ℝ := 1 + ∑ s : {j // j ∈ S}, |xhat s| / xtilde s.1
      have hα_pos : 0 < α := add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun (s : {j // j ∈ S}) _ ↦
          div_nonneg (abs_nonneg _) ((hSiff s.1).mp s.2).le)
      let x' : n → ℝ := fun j ↦
        if hj : j ∈ S then xtilde j * α - xhat ⟨j, hj⟩ else if j = j₀ then 1 else 0
      have hx'0 : ∀ j, 0 ≤ x' j := fun j ↦ by
        dsimp only [x']
        split_ifs with hj hj0
        · have hs_pos : 0 < xtilde j := (hSiff j).mp hj
          have hterm : |xhat ⟨j, hj⟩| / xtilde j ≤ α := by
            have hle : |xhat ⟨j, hj⟩| / xtilde j ≤ ∑ s : {j // j ∈ S}, |xhat s| / xtilde s.1 :=
              Finset.single_le_sum
                (fun (s : {j // j ∈ S}) _ ↦ div_nonneg (abs_nonneg _) ((hSiff s.1).mp s.2).le)
                (Finset.mem_univ (⟨j, hj⟩ : {j // j ∈ S}))
            linarith
          have hmul : |xhat ⟨j, hj⟩| ≤ xtilde j * α := by
            have h1 := (div_le_iff₀ hs_pos).mp hterm
            linarith [mul_comm (xtilde j) α]
          linarith [le_abs_self (xhat ⟨j, hj⟩)]
        · exact zero_le_one
        · exact le_rfl
      have hAx' : A *ᵥ x' = 0 := funext fun i ↦ by
        have hsum_split : (A *ᵥ x') i =
            (∑ s : {j // j ∈ S}, A i s.1 * (xtilde s.1 * α - xhat s)) + A i j₀ := by
          simp only [Matrix.mulVec, dotProduct, x']
          rw [← Finset.sum_subset (Finset.subset_univ (insert j₀ S)) (fun j _ hj ↦ ?_),
            Finset.sum_insert hj₀S]
          · simp only [hj₀S, ↓reduceDIte, ↓reduceIte, mul_one, add_comm]
            congr 1
            rw [Finset.sum_subtype S (p := fun j ↦ j ∈ S) (fun _ ↦ Iff.rfl)
              (fun j ↦ A i j * if hj : j ∈ S then xtilde j * α - xhat ⟨j, hj⟩
                else if j = j₀ then 1 else 0)]
            exact Finset.sum_congr rfl fun s _ ↦ by simp [s.2]
          · obtain ⟨hj0, hjS⟩ := not_or.mp (Finset.mem_insert.not.mp hj)
            simp [hjS, hj0]
        have hStilde : ∑ s : {j // j ∈ S}, A i s.1 * xtilde s.1 = (A *ᵥ xtilde) i := by
          rw [← Finset.sum_subtype S (p := fun j ↦ j ∈ S) (fun _ ↦ Iff.rfl)
            (fun j ↦ A i j * xtilde j)]
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ ?_)
          have hxj0 : xtilde j = 0 := le_antisymm (not_lt.mp ((hSiff j).not.mp hj)) (hx0 j)
          simp [hxj0]
        rw [hsum_split]
        have h1 : ∑ s : {j // j ∈ S}, A i s.1 * (xtilde s.1 * α - xhat s) =
            (∑ s : {j // j ∈ S}, A i s.1 * xtilde s.1) * α - (AS *ᵥ xhat) i := by
          simp only [AS, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_sub,
            Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
        rw [h1, hStilde, congrFun hAx i, congrFun hxhat i]
        simp
      have hj₀_pos : 0 < x' j₀ := by simp [x', hj₀S]
      exact hj₀S (hSmax x' hx'0 hAx' j₀ hj₀_pos)
    · let C : Matrix ({i // i ∈ R_rem} ⊕ {i // i ∈ R_bas}) m ℝ := Matrix.of fun r i ↦
        match r with
        | .inl r' => (if i = r'.1 then 1 else 0) - (if hi : i ∈ R_bas then z r' ⟨i, hi⟩ else 0)
        | .inr b' => if i = b'.1 then 1 else 0
      let Cinv : Matrix m ({i // i ∈ R_rem} ⊕ {i // i ∈ R_bas}) ℝ := Matrix.of fun i c ↦
        match c with
        | .inl r' => if i = r'.1 then 1 else 0
        | .inr b' => (if i = b'.1 then 1 else 0) +
            (if hi : i ∈ R_rem then z ⟨i, hi⟩ b' else 0)
      have hCinvC : Cinv * C = 1 := by
        ext i i'
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Cinv, C, Matrix.of_apply,
          Matrix.one_apply]
        let termR : m → ℝ := fun x ↦
          if hx : x ∈ R_rem then
            (if i = x then (1 : ℝ) else 0) *
              ((if i' = x then 1 else 0) - (if h : i' ∈ R_bas then z ⟨x, hx⟩ ⟨i', h⟩ else 0))
          else 0
        let termB : m → ℝ := fun x ↦
          if hx : x ∈ R_bas then
            ((if i = x then (1 : ℝ) else 0) +
              (if hi : i ∈ R_rem then z ⟨i, hi⟩ ⟨x, hx⟩ else 0)) * (if i' = x then 1 else 0)
          else 0
        have hsum_rem :
            (∑ r' : {i // i ∈ R_rem}, (if i = r'.1 then (1 : ℝ) else 0) *
              ((if i' = r'.1 then 1 else 0) - (if h : i' ∈ R_bas then z r' ⟨i', h⟩ else 0))) =
            termR i := by
          have hsub : (∑ r' : {i // i ∈ R_rem}, (if i = r'.1 then (1 : ℝ) else 0) *
              ((if i' = r'.1 then 1 else 0) - (if h : i' ∈ R_bas then z r' ⟨i', h⟩ else 0))) =
              ∑ x ∈ R_rem, termR x := by
            rw [Finset.sum_subtype R_rem (p := fun x ↦ x ∈ R_rem) (fun _ ↦ Iff.rfl) termR]
            exact Finset.sum_congr rfl fun r' _ ↦ by simp [termR, r'.2]
          rw [hsub]
          by_cases hi_rem : i ∈ R_rem
          · rw [Finset.sum_eq_single i]
            · intro x _ hxi; simp [termR, Ne.symm hxi]
            · intro hno; exact False.elim (hno hi_rem)
          · simp only [termR, hi_rem, ↓reduceDIte]
            exact Finset.sum_eq_zero fun x hx ↦ by
              have hne : i ≠ x := fun h ↦ hi_rem (h ▸ hx)
              simp [hne]
        have hsum_bas :
            (∑ b' : {i // i ∈ R_bas},
              ((if i = b'.1 then (1 : ℝ) else 0) +
                (if hi : i ∈ R_rem then z ⟨i, hi⟩ b' else 0)) * (if i' = b'.1 then 1 else 0)) =
            termB i' := by
          have hsub : (∑ b' : {i // i ∈ R_bas},
              ((if i = b'.1 then (1 : ℝ) else 0) +
                (if hi : i ∈ R_rem then z ⟨i, hi⟩ b' else 0)) * (if i' = b'.1 then 1 else 0)) =
              ∑ x ∈ R_bas, termB x := by
            rw [Finset.sum_subtype R_bas (p := fun x ↦ x ∈ R_bas) (fun _ ↦ Iff.rfl) termB]
            exact Finset.sum_congr rfl fun b' _ ↦ by simp [termB, b'.2]
          rw [hsub]
          by_cases hi'_bas : i' ∈ R_bas
          · rw [Finset.sum_eq_single i']
            · intro x _ hxi'; simp [termB, Ne.symm hxi']
            · intro hno; exact False.elim (hno hi'_bas)
          · simp only [termB, hi'_bas, ↓reduceDIte]
            exact Finset.sum_eq_zero fun x hx ↦ by
              have hne : i' ≠ x := fun h ↦ hi'_bas (h ▸ hx)
              simp [hne]
        rw [hsum_rem, hsum_bas]
        dsimp only [termR, termB]
        by_cases hi_bas : i ∈ R_bas
        · have hi_rem : i ∉ R_rem := fun h ↦ (Finset.mem_sdiff.mp h).2 hi_bas
          simp only [hi_rem, ↓reduceDIte, zero_add]
          by_cases hi'_bas : i' ∈ R_bas
          · simp [hi'_bas]
          · have hne : i ≠ i' := fun h ↦ hi'_bas (h ▸ hi_bas)
            simp [hi'_bas, hne]
        · have hi_rem : i ∈ R_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_bas⟩
          simp only [hi_rem, ↓reduceDIte, ↓reduceIte]
          by_cases hi'_bas : i' ∈ R_bas
          · have hne : i ≠ i' := fun h ↦ hi_bas (h ▸ hi'_bas)
            simp [hi'_bas, Ne.symm hne]
          · simp [hi'_bas, eq_comm]
      let F : Matrix {i // i ∈ R_bas} {j // j ∈ S} ℝ := Matrix.of fun b s ↦ AS b.1 s
      let D : Matrix {i // i ∈ R_rem} {j // j ∈ J} ℝ := Matrix.of fun r j ↦ (C * AJ) (.inl r) j
      let E : Matrix {i // i ∈ R_bas} {j // j ∈ J} ℝ := Matrix.of fun b j ↦ (C * AJ) (.inr b) j
      have hCAS_top : ∀ (r : {i // i ∈ R_rem}) (s : {j // j ∈ S}), (C * AS) (.inl r) s = 0 := by
        intro r s
        simp only [Matrix.mul_apply, C, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        let termB : m → ℝ := fun x ↦ if h : x ∈ R_bas then z r ⟨x, h⟩ * AS x s else 0
        have hsum_b : (∑ x : m, (if h : x ∈ R_bas then z r ⟨x, h⟩ else 0) * AS x s) =
            ∑ b : {i // i ∈ R_bas}, z r b * AS b.1 s := by
          have h1 : (∑ x : m, (if h : x ∈ R_bas then z r ⟨x, h⟩ else 0) * AS x s) =
              ∑ x ∈ R_bas, termB x := by
            rw [← Finset.sum_subset (Finset.subset_univ R_bas) (fun x _ hx ↦ by simp [hx])]
            exact Finset.sum_congr rfl fun x hx ↦ by simp [termB, hx]
          rw [h1, Finset.sum_subtype R_bas (p := fun x ↦ x ∈ R_bas) (fun _ ↦ Iff.rfl) termB]
          exact Finset.sum_congr rfl fun b _ ↦ by simp [termB, b.2]
        rw [hsum_b, ← hz_eq r s, sub_self]
      have hCAS_bot : ∀ (b : {i // i ∈ R_bas}) (s : {j // j ∈ S}),
          (C * AS) (.inr b) s = F b s := fun b s ↦ by
        simp [Matrix.mul_apply, C, F]
      have hnoGo : ¬ ∃ xJ : {j // j ∈ J} → ℝ, D *ᵥ xJ = 0 ∧ (∀ j, 0 ≤ xJ j) ∧ xJ ≠ 0 := by
        rintro ⟨xJ, hDxJ, hxJ0, hxJne⟩
        obtain ⟨xS, hFxS⟩ := surjective_mulVec_of_row_linearIndependent hRli (-(E *ᵥ xJ))
        have hCA_zero : (C * AJ) *ᵥ xJ + (C * AS) *ᵥ xS = 0 := by
          ext (r | b)
          · have hr : ((C * AJ) *ᵥ xJ) (.inl r) = (D *ᵥ xJ) r := by
              simp [D, Matrix.mulVec, dotProduct]
            have hS0 : ((C * AS) *ᵥ xS) (.inl r) = 0 := by
              simp [Matrix.mulVec, dotProduct, hCAS_top r]
            simp [hr, hDxJ, hS0]
          · have hbE : ((C * AJ) *ᵥ xJ) (.inr b) = (E *ᵥ xJ) b := by
              simp [E, Matrix.mulVec, dotProduct]
            have hbF : ((C * AS) *ᵥ xS) (.inr b) = (F *ᵥ xS) b := by
              simp [Matrix.mulVec, dotProduct, hCAS_bot b]
            have hsum : (F *ᵥ xS) b = -(E *ᵥ xJ) b := congrFun hFxS b
            simp [hbE, hbF, hsum]
        have hA_zero : AJ *ᵥ xJ + AS *ᵥ xS = 0 := by
          calc AJ *ᵥ xJ + AS *ᵥ xS
              = (Cinv * C) *ᵥ (AJ *ᵥ xJ + AS *ᵥ xS) := by rw [hCinvC, Matrix.one_mulVec]
            _ = (Cinv * C) *ᵥ (AJ *ᵥ xJ) + (Cinv * C) *ᵥ (AS *ᵥ xS) :=
                Matrix.mulVec_add _ _ _
            _ = Cinv *ᵥ ((C * AJ) *ᵥ xJ) + Cinv *ᵥ ((C * AS) *ᵥ xS) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                  Matrix.mulVec_mulVec xJ, Matrix.mulVec_mulVec xS]
            _ = Cinv *ᵥ ((C * AJ) *ᵥ xJ + (C * AS) *ᵥ xS) :=
                (Matrix.mulVec_add _ _ _).symm
            _ = 0 := by rw [hCA_zero, Matrix.mulVec_zero]
        let α : ℝ := 1 + ∑ s : {j // j ∈ S}, |xS s| / xtilde s.1
        let x' : n → ℝ := fun j ↦
          if hjS : j ∈ S then xS ⟨j, hjS⟩ + xtilde j * α
          else if hjJ : j ∈ J then xJ ⟨j, hjJ⟩ else 0
        have hx'0 : ∀ j, 0 ≤ x' j := fun j ↦ by
          dsimp only [x']
          split_ifs with hjS hjJ
          · have hs_pos : 0 < xtilde j := (hSiff j).mp hjS
            have hterm : |xS ⟨j, hjS⟩| / xtilde j ≤ α := by
              have hle : |xS ⟨j, hjS⟩| / xtilde j ≤ ∑ s : {j // j ∈ S}, |xS s| / xtilde s.1 :=
                Finset.single_le_sum
                  (fun (s : {j // j ∈ S}) _ ↦ div_nonneg (abs_nonneg _) ((hSiff s.1).mp s.2).le)
                  (Finset.mem_univ (⟨j, hjS⟩ : {j // j ∈ S}))
              linarith
            have hmul : |xS ⟨j, hjS⟩| ≤ xtilde j * α := by
              have h1 := (div_le_iff₀ hs_pos).mp hterm
              linarith [mul_comm (xtilde j) α]
            linarith [neg_abs_le (xS ⟨j, hjS⟩)]
          · exact hxJ0 ⟨j, hjJ⟩
          · exact le_rfl
        have hAx' : A *ᵥ x' = 0 := funext fun i ↦ by
          have hsum_J : ∑ j : {j // j ∈ J}, A i j.1 * xJ j =
              ∑ j ∈ J, A i j * x' j := by
            rw [Finset.sum_subtype J (p := fun j ↦ j ∈ J) (fun _ ↦ Iff.rfl)
              (fun j ↦ A i j * x' j)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hjS : j.1 ∉ S := (Finset.mem_sdiff.mp j.2).2
            simp [x', hjS, j.2]
          have hsum_S : ∑ s : {j // j ∈ S}, A i s.1 * (xS s + xtilde s.1 * α) =
              ∑ j ∈ S, A i j * x' j := by
            rw [Finset.sum_subtype S (p := fun j ↦ j ∈ S) (fun _ ↦ Iff.rfl)
              (fun j ↦ A i j * x' j)]
            refine Finset.sum_congr rfl fun s _ ↦ by simp [x', s.2]
          have hpart : (A *ᵥ x') i = (∑ j ∈ J, A i j * x' j) + ∑ j ∈ S, A i j * x' j := by
            simp only [Matrix.mulVec, dotProduct, J]
            rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
          have hStilde : ∑ s : {j // j ∈ S}, A i s.1 * xtilde s.1 = (A *ᵥ xtilde) i := by
            rw [← Finset.sum_subtype S (p := fun j ↦ j ∈ S) (fun _ ↦ Iff.rfl)
              (fun j ↦ A i j * xtilde j)]
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ ?_)
            have hxj0 : xtilde j = 0 := le_antisymm (not_lt.mp ((hSiff j).not.mp hj)) (hx0 j)
            simp [hxj0]
          rw [hpart, ← hsum_J, ← hsum_S]
          have hexpand : (∑ j : {j // j ∈ J}, A i j.1 * xJ j) +
              ∑ s : {j // j ∈ S}, A i s.1 * (xS s + xtilde s.1 * α) =
              (AJ *ᵥ xJ + AS *ᵥ xS) i + (A *ᵥ xtilde) i * α := by
            simp only [AJ, AS, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
              mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
            simp_rw [← mul_assoc, ← Finset.sum_mul]
            rw [hStilde]
            simp only [Matrix.mulVec, dotProduct]
            ring
          rw [hexpand, congrFun hA_zero i, congrFun hAx i]
          simp
        obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hxJne
        have hj₁_pos : 0 < x' j₁.1 := by
          have hj₁S : j₁.1 ∉ S := (Finset.mem_sdiff.mp j₁.2).2
          simpa [x', hj₁S, j₁.2] using (hxJ0 j₁).lt_of_ne' hj₁
        exact (Finset.mem_sdiff.mp j₁.2).2 (hSmax x' hx'0 hAx' j₁.1 hj₁_pos)
      let eR : {i // i ∈ R_rem} ≃ Fin (Fintype.card {i // i ∈ R_rem}) := Fintype.equivFin _
      let eJ : {j // j ∈ J} ≃ Fin (Fintype.card {j // j ∈ J}) := Fintype.equivFin _
      let Dfin : Matrix (Fin (Fintype.card {i // i ∈ R_rem})) (Fin (Fintype.card {j // j ∈ J})) ℝ :=
        Matrix.of fun a b ↦ D (eR.symm a) (eJ.symm b)
      have hnoGo_fin : ¬ ∃ xJ : Fin (Fintype.card {j // j ∈ J}) → ℝ,
          Dfin *ᵥ xJ = 0 ∧ (∀ j, 0 ≤ xJ j) ∧ xJ ≠ 0 := by
        rintro ⟨xJ, hDxJ, hxJ0, hxJne⟩
        refine hnoGo ⟨fun j ↦ xJ (eJ j), funext fun r ↦ ?_, fun j ↦ hxJ0 (eJ j), fun h0 ↦ hxJne ?_⟩
        · have hr := congrFun hDxJ (eR r)
          simp only [Dfin, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
            Equiv.symm_apply_apply] at hr ⊢
          rw [Fintype.sum_equiv eJ (fun x ↦ D r x * xJ (eJ x))
            (fun b ↦ D r (eJ.symm b) * xJ b) (fun x ↦ by simp)]
          exact hr
        · ext b
          simpa using congrFun h0 (eJ.symm b)
      obtain ⟨wfin, hwfin⟩ := (hGordan Dfin).mp hnoGo_fin
      let w : {i // i ∈ R_rem} → ℝ := fun r ↦ wfin (eR r)
      have hw : ∀ j : {j // j ∈ J}, 0 < (w ᵥ* D) j := fun j ↦ by
        have hj := hwfin (eJ j)
        simp only [w, Dfin, Matrix.vecMul, dotProduct, Matrix.of_apply,
          Equiv.symm_apply_apply] at hj ⊢
        rw [Fintype.sum_equiv eR (fun x ↦ wfin (eR x) * D x j)
          (fun a ↦ wfin a * D (eR.symm a) j) (fun x ↦ by simp)]
        exact hj
      let u : {i // i ∈ R_rem} ⊕ {i // i ∈ R_bas} → ℝ := Sum.elim w 0
      let y : m → ℝ := u ᵥ* C
      have hyAJ : ∀ j : {j // j ∈ J}, 0 < (y ᵥ* AJ) j := fun j ↦ by
        have h1 : (y ᵥ* AJ) j = (w ᵥ* D) j := by
          dsimp only [y]
          rw [Matrix.vecMul_vecMul]
          simp only [D, u, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
            Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
            add_zero, Matrix.of_apply]
        rw [h1]; exact hw j
      have hyAS : ∀ s : {j // j ∈ S}, (y ᵥ* AS) s = 0 := fun s ↦ by
        dsimp only [y]
        rw [Matrix.vecMul_vecMul]
        simp only [u, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          hCAS_top _ s, mul_zero]
      refine ⟨y, xtilde, fun j ↦ ?_, hx0, hAx, fun j ↦ ?_⟩
      · by_cases hjS : j ∈ S
        · have hj0 : (y ᵥ* A) j = 0 := by
            simpa [AS, Matrix.vecMul, dotProduct] using hyAS ⟨j, hjS⟩
          rw [hj0]
        · have hjJ : j ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
          have hjpos : 0 < (y ᵥ* A) j := by
            simpa [AJ, Matrix.vecMul, dotProduct] using hyAJ ⟨j, hjJ⟩
          exact hjpos.le
      · by_cases hjS : j ∈ S
        · have hj0 : (y ᵥ* A) j = 0 := by
            simpa [AS, Matrix.vecMul, dotProduct] using hyAS ⟨j, hjS⟩
          rw [hj0, add_zero]
          exact (hSiff j).mp hjS
        · have hjJ : j ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
          have hjpos : 0 < (y ᵥ* A) j := by
            simpa [AJ, Matrix.vecMul, dotProduct] using hyAJ ⟨j, hjJ⟩
          exact add_pos_of_nonneg_of_pos (hx0 j) hjpos

/-- Unconditional **Tucker's Theorem** over any linearly ordered field `K`,
bridged to `Matrix.exists_tucker_pair`. -/
theorem tuckerTheorem_holds [Fintype m] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix m n K) :
    ∃ (y : m → K) (x : n → K),
      (∀ j, 0 ≤ (y ᵥ* A) j) ∧ (∀ j, 0 ≤ x j) ∧ A *ᵥ x = 0 ∧ ∀ j, 0 < x j + (y ᵥ* A) j := by
  obtain ⟨x, y, hx0, hAx, hyA, hpos⟩ := Matrix.exists_tucker_pair A
  exact ⟨y, x, hyA, hx0, hAx, hpos⟩

/-- **Proposition 10**: Tucker's theorem `(\ref{tuck})` applied via
skew-symmetric Tucker's theorem `(\ref{sT})` to Dantzig's game matrix `(\ref{B})` yields
strictly complementary optimal solutions `x` and `y` satisfying `(\ref{cs})` and `(\ref{strict})`,
bridged to `LinearProgramming.IsIneqStrictlyComplementary`. -/
theorem tuckerTheorem_implies_strict_complementarity.{u, v}
    {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hTucker : ∀ {p q : Type (max u v)} [Fintype p] [Fintype q] (M : Matrix p q ℝ),
      ∃ (y : p → ℝ) (x : q → ℝ),
        (∀ j, 0 ≤ (y ᵥ* M) j) ∧ (∀ j, 0 ≤ x j) ∧ M *ᵥ x = 0 ∧ ∀ j, 0 < x j + (y ᵥ* M) j)
    (hP : ∃ x, IsPrimalFeasible A b x) (hD : ∃ y, IsDualFeasible A c y) :
    ∃ (x : n → ℝ) (y : m → ℝ),
      IsPrimalOptimal A b c x ∧ IsDualOptimal A b c y ∧
      (y ⬝ᵥ (b - A *ᵥ x) = 0 ∧ (y ᵥ* A - c) ⬝ᵥ x = 0) ∧
      ((∀ i, 0 < y i + (b i - (A *ᵥ x) i)) ∧ (∀ j, 0 < x j + ((y ᵥ* A) j - c j))) ∧
      LinearProgramming.IsIneqStrictlyComplementary (-A) (-b) (-c) x y := by
  classical
  let B := dantzigGameMatrix A b c
  obtain ⟨yT, wT, hyTM, hwT0, hMwT, hposT⟩ :=
    hTucker (Matrix.of fun r (col : ((m ⊕ n) ⊕ Unit) ⊕ ((m ⊕ n) ⊕ Unit)) ↦
      match col with
      | .inl i => if r = i then (1 : ℝ) else 0
      | .inr i => dantzigGameMatrix A b c r i)
  obtain ⟨z, hz0, hBz, hpos⟩ :=
    @tuckerTheorem_implies_tuckerSkewTheorem ((m ⊕ n) ⊕ Unit) ℝ _ (Classical.decEq _)
      _ _ _ (dantzigGameMatrix A b c) (dantzigGameMatrix_transpose_eq_neg A b c)
      ⟨yT, wT,
        fun j ↦ by
          have h := hyTM j; rcases j with i | i <;> simpa [Matrix.vecMul, dotProduct] using h,
        fun j ↦ by simpa only [Nat.cast_zero] using hwT0 j,
        funext fun r ↦ by have h := congrFun hMwT r; simpa [Matrix.mulVec, dotProduct] using h,
        fun j ↦ by
          have h := hposT j; rcases j with i | i <;> simpa [Matrix.vecMul, dotProduct] using h⟩
  let y' : m → ℝ := fun i ↦ z (.inl (.inl i))
  let x' : n → ℝ := fun j ↦ z (.inl (.inr j))
  let t' : ℝ := z (.inr ())
  obtain ⟨_, hDantzig⟩ := dantzig_theorem A b c
  have ht_pos : 0 < t' := by
    rcases (hz0 (.inr ())).eq_or_lt with ht0 | ht
    · exfalso
      have hlast_neg : (B *ᵥ z) (.inr ()) < 0 := by
        have hp := hpos (.inr ())
        have ht' : t' = 0 := ht0.symm
        change 0 < t' - (B *ᵥ z) (.inr ()) at hp
        linarith
      rcases ((hDantzig z hz0 hBz).2 hlast_neg).2 with hnoP | hnoD
      · exact hnoP hP
      · exact hnoD hD
    · exact ht
  obtain ⟨hxopt, hyopt⟩ := (hDantzig z hz0 hBz).1 ht_pos
  let x : n → ℝ := t'⁻¹ • x'
  let y : m → ℝ := t'⁻¹ • y'
  obtain ⟨hxfeas, -⟩ := isPrimalOptimal_iff.mp hxopt
  obtain ⟨hx1, hx2⟩ := isPrimalFeasible_iff.mp hxfeas
  obtain ⟨hyfeas, -⟩ := isDualOptimal_iff.mp hyopt
  obtain ⟨hy1, hy2⟩ := isDualFeasible_iff.mp hyfeas
  have hobj_eq : c ⬝ᵥ x = b ⬝ᵥ y := by
    have h1 : c ⬝ᵥ x ≤ b ⬝ᵥ y := weak_duality (A := A) hxfeas hyfeas
    have hlast : b ⬝ᵥ y' - c ⬝ᵥ x' ≤ 0 := by
      simpa only [B, dantzigGameMatrix_mulVec_inr, Pi.zero_apply] using hBz (.inr ())
    have h2 : b ⬝ᵥ y ≤ c ⬝ᵥ x := by
      simp only [x, y, dotProduct_smul, smul_eq_mul]
      exact sub_nonpos.mp <| by
        calc t'⁻¹ * (b ⬝ᵥ y') - t'⁻¹ * (c ⬝ᵥ x') = t'⁻¹ * (b ⬝ᵥ y' - c ⬝ᵥ x') := by ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht_pos).le hlast
    exact le_antisymm h1 h2
  have hcs1 : y ⬝ᵥ (b - A *ᵥ x) = 0 := by
    have hnonneg : 0 ≤ y ⬝ᵥ (b - A *ᵥ x) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy2 i) (sub_nonneg.mpr (hx1 i))
    have hnonneg2 : 0 ≤ (y ᵥ* A - c) ⬝ᵥ x :=
      Finset.sum_nonneg fun j _ ↦ by
        have hj : c j ≤ (y ᵥ* A) j := by
          simpa [Matrix.mulVec_transpose] using hy1 j
        exact mul_nonneg (sub_nonneg.mpr hj) (hx2 j)
    have hsum : y ⬝ᵥ (b - A *ᵥ x) + (y ᵥ* A - c) ⬝ᵥ x = 0 := by
      rw [dotProduct_sub, sub_dotProduct, ← Matrix.dotProduct_mulVec, dotProduct_comm y b]
      linarith
    linarith
  have hcs2 : (y ᵥ* A - c) ⬝ᵥ x = 0 := by
    rw [sub_dotProduct, ← Matrix.dotProduct_mulVec]
    have h1 : y ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ b := by
      have h := hcs1; rw [dotProduct_sub] at h; linarith
    rw [h1, dotProduct_comm y b, hobj_eq, sub_self]
  have hstrict_row : ∀ i, 0 < y i + (b i - (A *ᵥ x) i) := fun i ↦ by
    have hi : 0 < z (.inl (.inl i)) - (B *ᵥ z) (.inl (.inl i)) := hpos (.inl (.inl i))
    rw [dantzigGameMatrix_mulVec_inl_inl] at hi
    have hmul : 0 < t'⁻¹ * (y' i - ((A *ᵥ x') i - b i * t')) :=
      mul_pos (inv_pos.mpr ht_pos) hi
    have hcalc : t'⁻¹ * (y' i - ((A *ᵥ x') i - b i * t')) = y i + (b i - (A *ᵥ x) i) := by
      simp only [x, y, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hbt : t'⁻¹ * (b i * t') = b i := by
        calc t'⁻¹ * (b i * t') = (t'⁻¹ * t') * b i := by ring
          _ = b i := by rw [inv_mul_cancel₀ ht_pos.ne', one_mul]
      linarith
    rwa [← hcalc]
  have hstrict_col : ∀ j, 0 < x j + ((y ᵥ* A) j - c j) := fun j ↦ by
    have hj : 0 < z (.inl (.inr j)) - (B *ᵥ z) (.inl (.inr j)) := hpos (.inl (.inr j))
    rw [dantzigGameMatrix_mulVec_inl_inr] at hj
    have hmul : 0 < t'⁻¹ * (x' j - (-(Aᵀ *ᵥ y') j + c j * t')) :=
      mul_pos (inv_pos.mpr ht_pos) hj
    have hcalc : t'⁻¹ * (x' j - (-(Aᵀ *ᵥ y') j + c j * t')) = x j + ((y ᵥ* A) j - c j) := by
      simp only [x, y, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_transpose, Matrix.smul_vecMul]
      have hct : t'⁻¹ * (c j * t') = c j := by
        calc t'⁻¹ * (c j * t') = (t'⁻¹ * t') * c j := by ring
          _ = c j := by rw [inv_mul_cancel₀ ht_pos.ne', one_mul]
      linarith
    rwa [← hcalc]
  have hslack_eq : ∀ j, LinearProgramming.dualSlack (-A) (-c) y j = (y ᵥ* A) j - c j := fun j ↦ by
    simp [LinearProgramming.dualSlack_apply, Matrix.transpose_neg, Matrix.neg_mulVec,
      Matrix.mulVec_transpose, sub_eq_add_neg, add_comm]
  refine ⟨x, y, hxopt, hyopt, ⟨hcs1, hcs2⟩, ⟨hstrict_row, hstrict_col⟩,
    LinearProgramming.isIneqStrictlyComplementary_iff.mpr ?_⟩
  refine ⟨isPrimalFeasible_iff_isIneqPrimalFeasible.mp hxfeas,
    isDualFeasible_iff_isIneqDualFeasible.mp hyfeas,
    fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [hslack_eq j]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ by
      have hj' : c j' ≤ (y ᵥ* A) j' := by simpa [Matrix.mulVec_transpose] using hy1 j'
      exact mul_nonneg (sub_nonneg.mpr hj') (hx2 j')).mp hcs2 j (Finset.mem_univ j)
    simpa [Pi.sub_apply] using hterm
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      mul_nonneg (hy2 i') (sub_nonneg.mpr (hx1 i'))).mp hcs1 i (Finset.mem_univ i)
    have hrow_eq : (-A *ᵥ x) i - (-b) i = b i - (A *ᵥ x) i := by
      simp [Matrix.neg_mulVec]; ring
    rw [hrow_eq, mul_comm]
    exact hterm
  · rw [hslack_eq j]
    exact hstrict_col j
  · have hrow_eq : y i + ((-A *ᵥ x) i - (-b) i) = y i + (b i - (A *ᵥ x) i) := by
      simp [Matrix.neg_mulVec]; ring
    rw [hrow_eq]
    exact hstrict_row i

/-- Unconditional existence of strictly complementary optimal solutions for feasible primal and
dual linear programs `(P)` and `(D)`. -/
theorem exists_strictly_complementary_optimal [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hP : ∃ x, IsPrimalFeasible A b x) (hD : ∃ y, IsDualFeasible A c y) :
    ∃ (x : n → ℝ) (y : m → ℝ),
      IsPrimalOptimal A b c x ∧ IsDualOptimal A b c y ∧
      (y ⬝ᵥ (b - A *ᵥ x) = 0 ∧ (y ᵥ* A - c) ⬝ᵥ x = 0) ∧
      ((∀ i, 0 < y i + (b i - (A *ᵥ x) i)) ∧ (∀ j, 0 < x j + ((y ᵥ* A) j - c j))) ∧
      LinearProgramming.IsIneqStrictlyComplementary (-A) (-b) (-c) x y :=
  tuckerTheorem_implies_strict_complementarity A b c (fun M ↦ tuckerTheorem_holds M) hP hD

end TuckerTheoremAndGordan

end Papers.arxiv_2205_11196
