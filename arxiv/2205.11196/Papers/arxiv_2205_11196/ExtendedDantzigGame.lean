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

public import Papers.arxiv_2205_11196.ExtendedSkewGame

import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Extending Dantzig's Game `B_M` and Polynomial-Bit-Size Rational Bounds

This module formalizes Theorem 7 from Section 8 of Bernhard von
Stengel, *Zero-Sum Games and Linear Programming Duality* (`arXiv:2205.11196`), building on Lemma 2
and Theorem 8 in `Papers.arxiv_2205_11196.ExtendedSkewGame`:

- **Extended Dantzig game matrix `B_M`** (`(\ref{Cd})`, `(\ref{BM})`): `dantzigSkewMatrix`,
  `dantzigSkewMatrix_transpose_eq_neg`, and `extendedDantzigGameMatrix`.
- **Theorem 7 (`\label{t-BM}`, parts (a) and (b))**: `extended_dantzig_theorem`, establishing
  existence of `M` such that `B_M` has value `v ≥ 0` characterizing joint LP feasibility and
  primal/dual optimality when `v = 0` (`(a)`), and producing an infeasibility certificate
  `(\ref{witn})`, `v < 1`, and the minimal slack `w = (M + 1) / (v⁻¹ - 1)` for `(\ref{Aw})` when
  `v > 0` (`(b)`).
- **Theorem 7 (`\label{t-BM}`, part (c))**: `extendedDantzigRationalBound` and
  `extended_dantzig_rational_bound`, proving via Cramer's rule that for rational `(A, b, c)` with
  numerator bound `α`, denominator bound `β`, and `ℓ = m + n + 1`, the explicit bound
  `M = ℓ! * ℓ * α^ℓ * β^(ℓ^2 + ℓ) + 1` (`(\ref{Mell})`) satisfies `1ᵀ z* + 1 ≤ M`.
- **Non-vacuity witnesses**: `extended_dantzig_feasible_witness` and
  `extended_dantzig_infeasible_witness`.

## Main declarations

- `Papers.arxiv_2205_11196.dantzigSkewMatrix`,
  `Papers.arxiv_2205_11196.dantzigSkewMatrix_transpose_eq_neg`,
  `Papers.arxiv_2205_11196.extendedDantzigGameMatrix`.
- `Papers.arxiv_2205_11196.extended_dantzig_theorem`.
- `Papers.arxiv_2205_11196.extendedDantzigRationalBound`,
  `Papers.arxiv_2205_11196.extended_dantzig_rational_bound`.
- `Papers.arxiv_2205_11196.extended_dantzig_feasible_witness`,
  `Papers.arxiv_2205_11196.extended_dantzig_infeasible_witness`.

## Source correspondence

- `9bsum.tex` (`\label{s-M}`, equations `(\ref{BM})`,
  `(\ref{witn})`, `(\ref{Aw})`, `(\ref{wv})`, `(\ref{Mell})`, `(\ref{Cd})`, and Theorem
  `\ref{t-BM}`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_11196

/-! ### Theorem 7: Extended Dantzig game matrix `B_M` and rational bound -/

section ExtendedDantzigGame

/-- Skew-symmetric block matrix `C = [[0, A], [-Aᵀ, 0]]` on `(m ⊕ n) × (m ⊕ n)`. -/
@[expose] def dantzigSkewMatrix {m n R : Type*} [Ring R] (A : Matrix m n R) :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.of fun r col ↦ match r, col with
    | .inl _, .inl _ => 0
    | .inl i, .inr j => A i j
    | .inr j, .inl i => -A i j
    | .inr _, .inr _ => 0

lemma dantzigSkewMatrix_def {m n R : Type*} [Ring R] (A : Matrix m n R) :
    dantzigSkewMatrix A = Matrix.of fun r col ↦ match r, col with
      | .inl _, .inl _ => 0
      | .inl i, .inr j => A i j
      | .inr j, .inl i => -A i j
      | .inr _, .inr _ => 0 := rfl

@[simp, grind =] lemma dantzigSkewMatrix_inl_inl {m n R : Type*} [Ring R]
    (A : Matrix m n R) (i i' : m) : dantzigSkewMatrix A (.inl i) (.inl i') = 0 := rfl

@[simp, grind =] lemma dantzigSkewMatrix_inl_inr {m n R : Type*} [Ring R]
    (A : Matrix m n R) (i : m) (j : n) : dantzigSkewMatrix A (.inl i) (.inr j) = A i j := rfl

@[simp, grind =] lemma dantzigSkewMatrix_inr_inl {m n R : Type*} [Ring R]
    (A : Matrix m n R) (j : n) (i : m) : dantzigSkewMatrix A (.inr j) (.inl i) = -A i j := rfl

@[simp, grind =] lemma dantzigSkewMatrix_inr_inr {m n R : Type*} [Ring R]
    (A : Matrix m n R) (j j' : n) : dantzigSkewMatrix A (.inr j) (.inr j') = 0 := rfl

lemma dantzigSkewMatrix_transpose_eq_neg {m n R : Type*} [Ring R] (A : Matrix m n R) :
    (dantzigSkewMatrix A)ᵀ = -dantzigSkewMatrix A := by
  ext r col; rcases r with i | j <;> rcases col with i' | j' <;> simp

/-- Extended Dantzig game matrix
`B_M = [[0, A, -b], [-Aᵀ, 0, c], [bᵀ, -cᵀ, 0], [1ᵀ, 1ᵀ, -M]]` on
`(((m ⊕ n) ⊕ Unit) ⊕ Unit) × ((m ⊕ n) ⊕ Unit)`. -/
@[expose] def extendedDantzigGameMatrix {m n R : Type*} [Ring R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (M : R) :
    Matrix (((m ⊕ n) ⊕ Unit) ⊕ Unit) ((m ⊕ n) ⊕ Unit) R :=
  extendedSkewGameMatrix (dantzigSkewMatrix A) (Sum.elim b (-c)) M

lemma extendedDantzigGameMatrix_def {m n R : Type*} [Ring R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (M : R) :
    extendedDantzigGameMatrix A b c M =
      extendedSkewGameMatrix (dantzigSkewMatrix A) (Sum.elim b (-c)) M := rfl

@[simp, grind =] lemma extendedDantzigGameMatrix_apply {m n R : Type*} [Ring R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (M : R)
    (r : ((m ⊕ n) ⊕ Unit) ⊕ Unit) (col : (m ⊕ n) ⊕ Unit) :
    extendedDantzigGameMatrix A b c M r col =
      extendedSkewGameMatrix (dantzigSkewMatrix A) (Sum.elim b (-c)) M r col := rfl

private lemma dantzigSkewMatrix_mulVec_inl {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) (i : m) :
    (dantzigSkewMatrix A *ᵥ Sum.elim y x) (.inl i) = (A *ᵥ x) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma dantzigSkewMatrix_mulVec_inr {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) (j : n) :
    (dantzigSkewMatrix A *ᵥ Sum.elim y x) (.inr j) = -(Aᵀ *ᵥ y) j := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]

private lemma dantzigSkew_le_iff_primal_dual {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (z : m ⊕ n → ℝ) :
    ((∀ u, 0 ≤ z u) ∧ ∀ u, (dantzigSkewMatrix A *ᵥ z) u ≤ Sum.elim b (-c) u) ↔
      IsPrimalFeasible A b (fun j ↦ z (.inr j)) ∧ IsDualFeasible A c (fun i ↦ z (.inl i)) := by
  have hz_eq : z = Sum.elim (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j)) := by
    ext u; rcases u with i | j <;> rfl
  rw [isPrimalFeasible_iff, isDualFeasible_iff]
  refine ⟨fun ⟨hz0, hCz⟩ ↦ ⟨⟨fun i ↦ ?_, fun j ↦ hz0 (.inr j)⟩,
      ⟨fun j ↦ ?_, fun i ↦ hz0 (.inl i)⟩⟩,
    fun ⟨⟨hAx, hx0⟩, ⟨hAy, hy0⟩⟩ ↦
      ⟨fun u ↦ by rcases u with i | j <;> simp [hy0, hx0], fun u ↦ ?_⟩⟩
  · have hi := hCz (.inl i); rw [hz_eq, dantzigSkewMatrix_mulVec_inl] at hi; simpa using hi
  · have hj := hCz (.inr j); rw [hz_eq, dantzigSkewMatrix_mulVec_inr] at hj
    simp only [Sum.elim_inr, Pi.neg_apply] at hj; linarith
  · rcases u with i | j
    · rw [hz_eq, dantzigSkewMatrix_mulVec_inl]; simpa using hAx i
    · rw [hz_eq, dantzigSkewMatrix_mulVec_inr]
      simp only [Sum.elim_inr, Pi.neg_apply]; linarith [hAy j]

/-- **Theorem 7 (`\label{t-BM}`, parts (a) and (b))**: for any `(A, b, c)`, there exists `M : ℝ`
such that `B_M` (`extendedDantzigGameMatrix A b c M`) has game value `v ≥ 0` characterizing joint
feasibility and optimality of `(P)` and `(D)` when `v = 0` (`(a)`), and producing an infeasibility
certificate `(\ref{witn})`, `v < 1`, and the minimal slack `w = (M + 1) / (v⁻¹ - 1)` for
`(\ref{Aw})` when `v > 0` (`(b)`). -/
theorem extended_dantzig_theorem {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    ∃ M : ℝ,
      ((∃ x, IsPrimalFeasible A b x) ∧ (∃ y, IsDualFeasible A c y) →
        ∃ x y, IsPrimalFeasible A b x ∧ IsDualFeasible A c y ∧
          (∑ j : n, x j) + (∑ i : m, y i) + 1 ≤ M) ∧
      ∃ v : ℝ, IsGameValue (extendedDantzigGameMatrix A b c M) v ∧ 0 ≤ v ∧
        ((v = 0 ↔ (∃ x, IsPrimalFeasible A b x) ∧ (∃ y, IsDualFeasible A c y)) ∧
          (∀ x₀ : Convexity.StdSimplex ℝ ((m ⊕ n) ⊕ Unit),
            IsMinMaxStrategy (extendedDantzigGameMatrix A b c M) x₀ 0 →
            let y : m → ℝ := fun i ↦ x₀.weights (.inl (.inl i))
            let x : n → ℝ := fun j ↦ x₀.weights (.inl (.inr j))
            let t : ℝ := x₀.weights (.inr ())
            0 < t ∧ IsPrimalOptimal A b c (t⁻¹ • x) ∧ IsDualOptimal A b c (t⁻¹ • y))) ∧
        (0 < v →
          v < 1 ∧
          IsLeast {w : ℝ | ∃ (xBar : n → ℝ) (yBar : m → ℝ),
            (∀ j, 0 ≤ xBar j) ∧ (∀ i, 0 ≤ yBar i) ∧
            (∀ i, (A *ᵥ xBar) i ≤ b i + w) ∧ (∀ j, -(Aᵀ *ᵥ yBar) j ≤ -c j + w)}
            ((M + 1) / (v⁻¹ - 1)) ∧
          ∀ y₀ : Convexity.StdSimplex ℝ (((m ⊕ n) ⊕ Unit) ⊕ Unit),
            IsMaxMinStrategy (extendedDantzigGameMatrix A b c M) y₀ v →
            let y : m → ℝ := fun i ↦ y₀.weights (.inl (.inl (.inl i)))
            let x : n → ℝ := fun j ↦ y₀.weights (.inl (.inl (.inr j)))
            let r : ℝ := y₀.weights (.inl (.inr ()))
            let s : ℝ := y₀.weights (.inr ())
            r = 0 ∧ s = v ∧
              (∀ i, (A *ᵥ x) i ≤ 0) ∧ (∀ j, 0 ≤ x j) ∧
              (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ (∀ i, 0 ≤ y i) ∧
              b ⬝ᵥ y - c ⬝ᵥ x < 0 ∧
              ((¬ ∃ x', IsPrimalFeasible A b x') ∨ (¬ ∃ y', IsDualFeasible A c y'))) := by
  classical
  let C := dantzigSkewMatrix A; let d := Sum.elim b (-c)
  obtain ⟨zStar, wStar, _, hStar_feas, hStar_min⟩ := exists_optimal_basicSystem C d
  let M : ℝ := (∑ u : m ⊕ n, zStar u) + 1
  obtain ⟨v, hv_val, hv_nonneg, ⟨hv_iff_w, _⟩, h_part_b⟩ :=
    extended_skew_game_theorem (dantzigSkewMatrix_transpose_eq_neg A) d hStar_feas hStar_min le_rfl
  have hv_zero_of_feasible :
      (∃ x, IsPrimalFeasible A b x) ∧ (∃ y, IsDualFeasible A c y) → v = 0 := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; by_contra hv0
    obtain ⟨_, _, h_maxmin⟩ := h_part_b (lt_of_le_of_ne hv_nonneg (Ne.symm hv0))
    obtain ⟨_, ⟨y_ex, hy_ex⟩⟩ := isGameValue_iff.mp hv_val
    obtain ⟨_, _, _, _, hno_z⟩ := h_maxmin y_ex hy_ex
    exact hno_z ⟨Sum.elim y x, (dantzigSkew_le_iff_primal_dual A b c (Sum.elim y x)).mpr ⟨hx, hy⟩⟩
  have h_joint_iff_w0 :
      ((∃ x, IsPrimalFeasible A b x) ∧ (∃ y, IsDualFeasible A c y)) ↔ wStar = 0 := by
    refine ⟨fun hPD ↦ hv_iff_w.mp (hv_zero_of_feasible hPD), fun hw0 ↦ ?_⟩
    obtain ⟨hx, hy⟩ := (dantzigSkew_le_iff_primal_dual A b c zStar).mp
      ⟨hStar_feas.2.2.1, fun u ↦ by linarith [hStar_feas.1 u, hw0]⟩
    exact ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
  refine ⟨M, fun hPD ↦ ?_, v, hv_val, hv_nonneg, ⟨hv_iff_w.trans h_joint_iff_w0.symm, ?_⟩,
    fun hv_pos ↦ ?_⟩
  · have hw0 : wStar = 0 := h_joint_iff_w0.mp hPD
    obtain ⟨hx, hy⟩ := (dantzigSkew_le_iff_primal_dual A b c zStar).mp
      ⟨hStar_feas.2.2.1, fun u ↦ by linarith [hStar_feas.1 u, hw0]⟩
    refine ⟨fun j ↦ zStar (.inr j), fun i ↦ zStar (.inl i), hx, hy, ?_⟩
    have hsum_eq : (∑ j : n, zStar (.inr j)) + (∑ i : m, zStar (.inl i)) + 1 = M := by
      simp only [M, Fintype.sum_sum_type]; ring
    linarith
  · intro x₀ hx₀; dsimp only
    have hx₀1 := (isMinMaxStrategy_iff.mp hx₀).1
    let y : m → ℝ := fun i ↦ x₀.weights (.inl (.inl i))
    let x : n → ℝ := fun j ↦ x₀.weights (.inl (.inr j))
    let t : ℝ := x₀.weights (.inr ())
    have hsum_xt : (∑ i : m, y i) + (∑ j : n, x j) + t = 1 := by
      have htot := stdSimplex_sum_unit x₀; simp only [Fintype.sum_sum_type] at htot; exact htot
    have hlast := hx₀1 (.inr ())
    rw [extendedDantzigGameMatrix, extendedSkewGameMatrix_mulVec_inr] at hlast
    have hM_pos : 0 < M + 1 := by
      have : 0 ≤ ∑ u : m ⊕ n, zStar u := Finset.sum_nonneg fun u _ ↦ hStar_feas.2.2.1 u; linarith
    have ht_pos : 0 < t := by
      have h1 : 1 ≤ (M + 1) * t := by simp only [Fintype.sum_sum_type] at hlast; linarith
      by_contra hle; push Not at hle
      have : (M + 1) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM_pos.le hle; linarith
    have h_inl_eq : (fun u ↦ x₀.weights (.inl u)) = Sum.elim y x := by
      ext u; rcases u with i' | j' <;> rfl
    have hx_feas : IsPrimalFeasible A b (t⁻¹ • x) := by
      refine isPrimalFeasible_iff.mpr ⟨fun i ↦ ?_,
        fun j ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (x₀.weights_nonneg (.inl (.inr j)))⟩
      have hi := hx₀1 (.inl (.inl (.inl i)))
      rw [extendedDantzigGameMatrix, extendedSkewGameMatrix_mulVec_inl_inl, h_inl_eq,
        dantzigSkewMatrix_mulVec_inl] at hi
      simp only [Sum.elim_inl] at hi; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      calc t⁻¹ * (A *ᵥ x) i ≤ t⁻¹ * (b i * t) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht_pos.le)
        _ = b i := by field_simp [ht_pos.ne']
    have hy_feas : IsDualFeasible A c (t⁻¹ • y) := by
      refine isDualFeasible_iff.mpr ⟨fun j ↦ ?_,
        fun i ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (x₀.weights_nonneg (.inl (.inl i)))⟩
      have hj := hx₀1 (.inl (.inl (.inr j)))
      rw [extendedDantzigGameMatrix, extendedSkewGameMatrix_mulVec_inl_inl, h_inl_eq,
        dantzigSkewMatrix_mulVec_inr] at hj
      simp only [Sum.elim_inr, Pi.neg_apply] at hj
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (by field_simp [ht_pos.ne'] : c j = t⁻¹ * (c j * t)).trans_le
        (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht_pos.le))
    have hobj_ge : b ⬝ᵥ (t⁻¹ • y) ≤ c ⬝ᵥ (t⁻¹ • x) := by
      simp only [dotProduct_smul, smul_eq_mul]
      have hd := hx₀1 (.inl (.inr ()))
      rw [extendedDantzigGameMatrix, extendedSkewGameMatrix_mulVec_inl_inr] at hd
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
        neg_mul, Finset.sum_neg_distrib] at hd
      exact mul_le_mul_of_nonneg_left (by simp only [dotProduct]; linarith)
        (inv_nonneg.mpr ht_pos.le)
    have heq : c ⬝ᵥ (t⁻¹ • x) = b ⬝ᵥ (t⁻¹ • y) :=
      le_antisymm (weak_duality (A := A) hx_feas hy_feas) hobj_ge
    exact ⟨ht_pos, isPrimalOptimal_of_eq_dual hx_feas hy_feas heq,
      isDualOptimal_of_eq_primal hx_feas hy_feas heq⟩
  · obtain ⟨hv_lt_one, hwStar_eq, h_maxmin⟩ := h_part_b hv_pos
    obtain ⟨_, ⟨y_ex, hy_ex⟩⟩ := isGameValue_iff.mp hv_val
    obtain ⟨hr0_ex, hs_eq_ex, hCq_ex, _, _⟩ := h_maxmin y_ex hy_ex
    let q_ex : m ⊕ n → ℝ := fun u ↦ y_ex.weights (.inl (.inl u))
    have hsum_q_ex : ∑ u : m ⊕ n, q_ex u = 1 - v := by
      have htot := stdSimplex_sum_unit y_ex
      simp only [Fintype.sum_sum_type, Fintype.sum_unique] at htot
      have hq_sum : ∑ u : m ⊕ n, q_ex u =
          (∑ i : m, y_ex.weights (.inl (.inl (.inl i)))) +
          ∑ j : n, y_ex.weights (.inl (.inl (.inr j))) := Fintype.sum_sum_type _
      linarith
    have hzStar_eq : zStar = Sum.elim (fun i' ↦ zStar (.inl i')) (fun j' ↦ zStar (.inr j')) := by
      ext u; rcases u with i' | j' <;> rfl
    have h_least : IsLeast {w : ℝ | ∃ (xBar : n → ℝ) (yBar : m → ℝ),
        (∀ j, 0 ≤ xBar j) ∧ (∀ i, 0 ≤ yBar i) ∧
        (∀ i, (A *ᵥ xBar) i ≤ b i + w) ∧ (∀ j, -(Aᵀ *ᵥ yBar) j ≤ -c j + w)}
        ((M + 1) / (v⁻¹ - 1)) := by
      rw [← hwStar_eq]
      refine ⟨⟨fun j ↦ zStar (.inr j), fun i ↦ zStar (.inl i),
        fun j ↦ hStar_feas.2.2.1 (.inr j), fun i ↦ hStar_feas.2.2.1 (.inl i),
        fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · have hi := hStar_feas.1 (.inl i)
        rw [hzStar_eq, dantzigSkewMatrix_mulVec_inl] at hi; simpa [d] using hi
      · have hj := hStar_feas.1 (.inr j)
        rw [hzStar_eq, dantzigSkewMatrix_mulVec_inr] at hj; simpa [d] using hj
      · rintro w ⟨xBar, yBar, hxBar, hyBar, hAxBar, hAyBar⟩
        let zBar : m ⊕ n → ℝ := Sum.elim yBar xBar
        have hzBar_nonneg : ∀ u, 0 ≤ zBar u := fun u ↦ by
          rcases u with i | j <;> simp [zBar, hyBar, hxBar]
        have hCzBar : ∀ u, (C *ᵥ zBar) u - d u - w ≤ 0 := fun u ↦ by
          rcases u with i | j
          · change (dantzigSkewMatrix A *ᵥ Sum.elim yBar xBar) (.inl i) -
              Sum.elim b (-c) (.inl i) - w ≤ 0
            rw [dantzigSkewMatrix_mulVec_inl]; simp only [Sum.elim_inl]; linarith [hAxBar i]
          · change (dantzigSkewMatrix A *ᵥ Sum.elim yBar xBar) (.inr j) -
              Sum.elim b (-c) (.inr j) - w ≤ 0
            rw [dantzigSkewMatrix_mulVec_inr]; simp only [Sum.elim_inr, Pi.neg_apply]
            linarith [hAyBar j]
        have h1 : q_ex ⬝ᵥ (fun u ↦ (C *ᵥ zBar) u - d u - w) ≤ 0 :=
          Finset.sum_nonpos fun u _ ↦
            mul_nonpos_of_nonneg_of_nonpos (y_ex.weights_nonneg (.inl (.inl u))) (hCzBar u)
        have h2 : q_ex ⬝ᵥ (fun u ↦ (C *ᵥ zBar) u - d u - w) =
            (q_ex ᵥ* C) ⬝ᵥ zBar - d ⬝ᵥ q_ex - (1 - v) * w := by
          have hqC := Matrix.dotProduct_mulVec q_ex C zBar
          have hqw : ∑ u : m ⊕ n, q_ex u * w = (1 - v) * w := by rw [← Finset.sum_mul, hsum_q_ex]
          have hcomm : ∑ u : m ⊕ n, d u * q_ex u = ∑ u : m ⊕ n, q_ex u * d u :=
            Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
          simp only [dotProduct, sub_eq_add_neg, mul_add, add_mul, Finset.sum_add_distrib,
            mul_neg, Finset.sum_neg_distrib] at hqC ⊢
          rw [hqC, hqw, hcomm]; ring
        have h3 : 0 ≤ (q_ex ᵥ* C) ⬝ᵥ zBar := by
          refine Finset.sum_nonneg fun u _ ↦ mul_nonneg ?_ (hzBar_nonneg u)
          have hCu := congrFun
            (skew_vecMul_eq_neg_mulVec (dantzigSkewMatrix_transpose_eq_neg A) q_ex) u
          simp only [Pi.neg_apply] at hCu; linarith [hCq_ex u]
        have h4 : v * (M + 1) ≤ -(d ⬝ᵥ q_ex) := by
          have hy_inr := (isMaxMinStrategy_iff.mp hy_ex).1 (.inr ())
          rw [extendedSkewGameMatrix_vecMul_inr] at hy_inr
          change v ≤ -(d ⬝ᵥ q_ex) - M * y_ex.weights (.inr ()) at hy_inr
          rw [hs_eq_ex] at hy_inr; linarith
        have h1v_pos : 0 < 1 - v := sub_pos.mpr hv_lt_one
        have hmul : v * (M + 1) ≤ (1 - v) * w := by linarith
        have hv_inv_gt : 1 < v⁻¹ := (one_lt_inv₀ hv_pos).mpr hv_lt_one
        rw [hwStar_eq, div_le_iff₀ (by linarith)]
        have hmul2 : v * (M + 1) * (v⁻¹ - 1) ≤ (1 - v) * w * (v⁻¹ - 1) :=
          mul_le_mul_of_nonneg_right hmul (by linarith)
        have heq_alg : ((1 - v) * w) * (v⁻¹ - 1) = (1 - v) * ((v⁻¹ - 1) * w) := by ring
        have hstep : v * (M + 1) * (v⁻¹ - 1) = (1 - v) * (M + 1) := by field_simp [hv_pos.ne']
        dsimp only [M] at hmul2 hstep
        nlinarith
    refine ⟨hv_lt_one, h_least, fun y₀ hy₀ ↦ ?_⟩
    obtain ⟨hr0, hs_eq, hCq, hdq, hno_z⟩ := h_maxmin y₀ hy₀
    let y : m → ℝ := fun i ↦ y₀.weights (.inl (.inl (.inl i)))
    let x : n → ℝ := fun j ↦ y₀.weights (.inl (.inl (.inr j)))
    have hq_eq : (fun u ↦ y₀.weights (.inl (.inl u))) = Sum.elim y x := by
      ext u; rcases u with i | j <;> rfl
    have hAx : ∀ i, (A *ᵥ x) i ≤ 0 := fun i ↦ by
      have hi := hCq (.inl i); rw [hq_eq, dantzigSkewMatrix_mulVec_inl] at hi; exact hi
    have hAy : ∀ j, 0 ≤ (Aᵀ *ᵥ y) j := fun j ↦ by
      have hj := hCq (.inr j); rw [hq_eq, dantzigSkewMatrix_mulVec_inr] at hj; linarith
    have hbycx : b ⬝ᵥ y - c ⬝ᵥ x < 0 := by
      rw [hq_eq] at hdq
      simp only [d, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
        neg_mul, Finset.sum_neg_distrib] at hdq ⊢; linarith
    refine ⟨hr0, hs_eq, hAx, fun j ↦ y₀.weights_nonneg (.inl (.inl (.inr j))),
      hAy, fun i ↦ y₀.weights_nonneg (.inl (.inl (.inl i))), hbycx, ?_⟩
    by_contra hboth; push Not at hboth; obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := hboth
    exact hno_z ⟨Sum.elim y' x',
      (dantzigSkew_le_iff_primal_dual A b c (Sum.elim y' x')).mpr ⟨hx', hy'⟩⟩

/-! ### Part (c): Explicit rational bound `(\ref{Mell})` via Cramer's rule -/

/-- Explicit polynomial-bit-size upper bound `M = ℓ! * ℓ * α^ℓ * β^(ℓ^2 + ℓ) + 1`
for rational `(A, b, c)` with numerator bound `α`, denominator bound `β`, and `ℓ = m + n + 1`. -/
@[expose] def extendedDantzigRationalBound (α β ℓ : ℕ) : ℝ :=
  (Nat.factorial ℓ : ℝ) * (ℓ : ℝ) * (α : ℝ) ^ ℓ * (β : ℝ) ^ (ℓ ^ 2 + ℓ) + 1

lemma extendedDantzigRationalBound_def (α β ℓ : ℕ) :
    extendedDantzigRationalBound α β ℓ =
      (Nat.factorial ℓ : ℝ) * (ℓ : ℝ) * (α : ℝ) ^ ℓ * (β : ℝ) ^ (ℓ ^ 2 + ℓ) + 1 := rfl

@[simp, grind =] lemma extendedDantzigRationalBound_apply (α β ℓ : ℕ) :
    extendedDantzigRationalBound α β ℓ =
      (Nat.factorial ℓ : ℝ) * (ℓ : ℝ) * (α : ℝ) ^ ℓ * (β : ℝ) ^ (ℓ ^ 2 + ℓ) + 1 := rfl

private lemma int_det_natAbs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℤ) (K : ℕ) (hN : ∀ i j, (N i j).natAbs ≤ K) :
    N.det.natAbs ≤ Nat.factorial (Fintype.card ι) * K ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  calc (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) * ∏ i : ι, N (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) * ∏ i : ι, N (σ i) i).natAbs :=
        Int.natAbs_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, (∏ i : ι, (N (σ i) i).natAbs) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hsign : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        rw [Int.natAbs_mul, hsign, one_mul, Int.natAbs_prod]
    _ ≤ ∑ _σ : Equiv.Perm ι, K ^ Fintype.card ι :=
        Finset.sum_le_sum fun σ _ ↦
          (Finset.prod_le_prod fun i _ ↦ hN (σ i) i).trans_eq (by simp)
    _ = Nat.factorial (Fintype.card ι) * K ^ Fintype.card ι := by simp [Fintype.card_perm]

private lemma rat_mul_scale_int {q : ℚ} {α β s ℓ : ℕ}
    (hnum : q.num.natAbs ≤ α) (hdvd : q.den ∣ s) (hs : s ≤ β ^ ℓ) :
    ∃ z : ℤ, q * (s : ℚ) = (z : ℚ) ∧ z.natAbs ≤ α * β ^ ℓ := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨q.num * (k : ℤ), ?_, ?_⟩
  · have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    conv_lhs => rw [hq]
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]; field_simp [hden_ne]
  · have hk_le : k ≤ β ^ ℓ :=
      ((one_mul k).symm.trans_le (Nat.mul_le_mul_right k q.den_pos)).trans (hk.symm.trans_le hs)
    simpa [Int.natAbs_mul] using Nat.mul_le_mul hnum hk_le

private lemma cramer_rational_bound_aux {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) (c : n → ℚ) (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hA : ∀ i j, (A i j).num.natAbs ≤ α ∧ (A i j).den ≤ β)
    (hb : ∀ i, (b i).num.natAbs ≤ α ∧ (b i).den ≤ β)
    (hc : ∀ j, (c j).num.natAbs ≤ α ∧ (c j).den ≤ β) :
    let ℓ : ℕ := Fintype.card m + Fintype.card n + 1
    let C_Q := dantzigSkewMatrix A
    let d_Q := Sum.elim b (-c)
    ∃ (zStar : m ⊕ n → ℚ) (wStar : ℚ),
      IsBasicSystemFeasible C_Q d_Q zStar wStar ∧
      (∀ (z : m ⊕ n → ℚ) (w : ℚ), IsBasicSystemFeasible C_Q d_Q z w → wStar ≤ w) ∧
      (∑ u : m ⊕ n, zStar u) + 1 ≤
        (Nat.factorial ℓ : ℚ) * (ℓ : ℚ) * (α : ℚ) ^ ℓ * (β : ℚ) ^ (ℓ ^ 2 + ℓ) + 1 := by
  classical
  dsimp only
  set ℓ : ℕ := Fintype.card m + Fintype.card n + 1
  let C_Q := dantzigSkewMatrix A; let d_Q := Sum.elim b (-c)
  let Row := (m ⊕ n) ⊕ Unit; let Col := Row ⊕ Row
  have hcard_row : Fintype.card Row = ℓ := by simp [Row, ℓ, Fintype.card_sum, add_assoc]
  let M_Q : Matrix Row Col ℚ := slackAugMatrix (basicSystemMatrix C_Q d_Q)
  let rhs_Q : Row → ℚ := basicSystemRhs d_Q
  obtain ⟨zStar, wStar, ⟨pStar, huStar_bf⟩, hStar_feas, hStar_min⟩ :=
    exists_optimal_basicSystem C_Q d_Q
  let uStar : Col → ℚ := Sum.elim (Sum.elim zStar (fun _ ↦ wStar)) pStar
  have huStar_bs : LinearProgramming.IsBasicSolution M_Q rhs_Q uStar :=
    LinearProgramming.IsBasicFeasible.isBasicSolution huStar_bf
  have huStar_eq : M_Q *ᵥ uStar = rhs_Q := huStar_bs.mulVec_eq
  have huStar_nonneg : ∀ col, 0 ≤ uStar col :=
    (LinearProgramming.isBasicFeasible_iff_isBasicSolution_and_nonneg.mp huStar_bf).2
  have hM_entry : ∀ r col, (M_Q r col).num.natAbs ≤ α ∧ (M_Q r col).den ≤ β := by
    intro r col; dsimp only [M_Q, C_Q, d_Q]; rcases col with col' | r'
    · rcases r with u | u1 <;> rcases col' with v | u2
      · rcases u with i | j <;> rcases v with i' | j'
        · simp [slackAugMatrix_inl, hβ]
        · simpa [slackAugMatrix_inl] using hA i j'
        · simpa [slackAugMatrix_inl] using hA i' j
        · simp [slackAugMatrix_inl, hβ]
      · cases u2; simp [slackAugMatrix_inl, basicSystemMatrix_inl_inr, hα, hβ]
      · cases u1; rcases v with i | j
        · simpa [slackAugMatrix_inl, basicSystemMatrix_inr_inl] using hb i
        · simpa [slackAugMatrix_inl, basicSystemMatrix_inr_inl] using hc j
      · cases u1; cases u2; simp [slackAugMatrix_inl, basicSystemMatrix_inr_inr, hα, hβ]
    · by_cases hrr : r = r' <;> simp [slackAugMatrix_inr, hrr, hα, hβ]
  have hrhs_entry : ∀ r, (rhs_Q r).num.natAbs ≤ α ∧ (rhs_Q r).den ≤ β := by
    intro r; dsimp only [rhs_Q, d_Q]; rcases r with u | u1
    · rcases u with i | j
      · simpa using hb i
      · simpa using hc j
    · cases u1; simp [basicSystemRhs_inr, hβ]
  let σ : Col → ℕ := fun col ↦ ∏ r : Row, (M_Q r col).den
  let σ₀ : ℕ := ∏ r : Row, (rhs_Q r).den
  have hσ_pos : ∀ col, 1 ≤ σ col := fun col ↦ Finset.one_le_prod fun r _ ↦ (M_Q r col).den_pos
  have hσ_le : ∀ col, σ col ≤ β ^ ℓ := fun col ↦
    (Finset.prod_le_prod fun r _ ↦ (hM_entry r col).2).trans_eq (by simp [hcard_row])
  have hσ₀_pos : 1 ≤ σ₀ := Finset.one_le_prod fun r _ ↦ (rhs_Q r).den_pos
  have hσ₀_le : σ₀ ≤ β ^ ℓ :=
    (Finset.prod_le_prod fun r _ ↦ (hrhs_entry r).2).trans_eq (by simp [hcard_row])
  have hM_scaled : ∀ r col, ∃ z : ℤ,
      M_Q r col * (σ col : ℚ) = (z : ℚ) ∧ z.natAbs ≤ α * β ^ ℓ := fun r col ↦
    rat_mul_scale_int (hM_entry r col).1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)) (hσ_le col)
  have hrhs_scaled : ∀ r, ∃ z : ℤ,
      rhs_Q r * (σ₀ : ℚ) = (z : ℚ) ∧ z.natAbs ≤ α * β ^ ℓ := fun r ↦
    rat_mul_scale_int (hrhs_entry r).1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)) hσ₀_le
  let M_Z : Matrix Row Col ℤ := Matrix.of fun r col ↦ (hM_scaled r col).choose
  let rhs_Z : Row → ℤ := fun r ↦ (hrhs_scaled r).choose
  let S := {col : Col // 0 < uStar col}
  let vS : S → (Row → ℚ) := fun j r ↦ M_Q r j.1
  have hli_S : LinearIndependent ℚ vS :=
    huStar_bs.linearIndependent.comp (fun j : S ↦ ⟨j.1, j.2.ne'⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  let s : Set (Row → ℚ) := Set.range vS
  let t : Set (Row → ℚ) := Set.range fun col : Col ↦ fun r : Row ↦ M_Q r col
  have hs_indep : LinearIndepOn ℚ id s :=
    (linearIndepOn_id_range_iff (f := vS) fun a b h ↦ hli_S.injective h).mpr hli_S
  have hst : s ⊆ t := by rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩
  have ht_span : ⊤ ≤ Submodule.span ℚ t := by
    intro w _
    have hw_eq : w = ∑ r : Row, w r • (fun r' : Row ↦ M_Q r' (.inr r)) := by
      ext r'; simp [M_Q, slackAugMatrix_inr, Matrix.one_apply]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr r, rfl⟩)
  let b_bas := Module.Basis.extendLe hs_indep hst ht_span
  have hcard_bas : Fintype.card (hs_indep.extend hst) = Fintype.card Row := by
    have hfr := Module.finrank_eq_card_basis b_bas; rw [Module.finrank_pi] at hfr; exact hfr.symm
  let e : Row ≃ hs_indep.extend hst := Fintype.equivOfCardEq hcard_bas.symm
  let col_of_vec : hs_indep.extend hst → Col := fun w ↦
    if hj : ∃ j : S, vS j = w.1 then hj.choose.1 else (hs_indep.extend_subset hst w.2).choose
  have hcol_vec_spec : ∀ w : hs_indep.extend hst, (fun r : Row ↦ M_Q r (col_of_vec w)) = w.1 := by
    intro w; dsimp only [col_of_vec]; split_ifs with hj
    · exact hj.choose_spec
    · exact (hs_indep.extend_subset hst w.2).choose_spec
  let col_of : Row → Col := fun c ↦ col_of_vec (e c)
  have hcol_inj : Function.Injective col_of := by
    intro c₁ c₂ heq; dsimp only [col_of] at heq
    have hvec : (e c₁).1 = (e c₂).1 := by
      rw [← hcol_vec_spec (e c₁), ← hcol_vec_spec (e c₂), heq]
    exact e.injective (Subtype.ext hvec)
  have hcol_covers : ∀ col : Col, uStar col ≠ 0 → ∃ c : Row, col_of c = col := by
    intro col hne
    have hpos : 0 < uStar col := lt_of_le_of_ne (huStar_nonneg col) (Ne.symm hne)
    let j : S := ⟨col, hpos⟩
    refine ⟨e.symm ⟨vS j, hs_indep.subset_extend hst ⟨j, rfl⟩⟩, ?_⟩
    dsimp only [col_of, col_of_vec]; rw [e.apply_symm_apply]
    split_ifs with hj'
    · exact congrArg Subtype.val (hli_S.injective hj'.choose_spec)
    · exact False.elim (hj' ⟨j, rfl⟩)
  let B_Q : Matrix Row Row ℚ := Matrix.of fun r c ↦ M_Q r (col_of c)
  have hBQ_li : LinearIndependent ℚ B_Q.col := by
    have hcol_eq : B_Q.col = fun c ↦ b_bas (e c) := by
      ext c r
      rw [Module.Basis.extendLe_apply_self hs_indep hst ht_span (e c), ← hcol_vec_spec]; rfl
    rw [hcol_eq]; exact b_bas.linearIndependent.comp e e.injective
  have hBQ_det_ne : B_Q.det ≠ 0 := by
    intro hdet; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hsum0 : ∑ c : Row, v c • B_Q.col c = 0 := by
      ext r; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv0 r
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hBQ_li v hsum0))
  let B_Z : Matrix Row Row ℤ := Matrix.of fun r c ↦ M_Z r (col_of c)
  let B_ZQ : Matrix Row Row ℚ := B_Z.map (Int.cast : ℤ → ℚ)
  have hBZ_det_eq : (B_Z.det : ℚ) = (∏ c : Row, (σ (col_of c) : ℚ)) * B_Q.det := by
    have hmap : B_ZQ.det = (B_Z.det : ℚ) := ((Int.castRingHom ℚ).map_det B_Z).symm
    rw [← hmap, ← Matrix.det_transpose B_ZQ, ← Matrix.det_transpose B_Q]
    have htr : B_ZQᵀ = Matrix.of fun c r ↦ (σ (col_of c) : ℚ) * B_Qᵀ c r := by
      ext c r; dsimp [B_ZQ, B_Z, B_Q, M_Z]; rw [← (hM_scaled r (col_of c)).choose_spec.1, mul_comm]
    rw [htr, Matrix.det_mul_column]
  have hBZ_det_ne : B_Z.det ≠ 0 := by
    intro h0
    have hprod_ne : (∏ c : Row, (σ (col_of c) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun c _ ↦ Nat.cast_ne_zero.mpr (by linarith [hσ_pos (col_of c)])
    rw [h0, Int.cast_zero] at hBZ_det_eq; exact mul_ne_zero hprod_ne hBQ_det_ne hBZ_det_eq.symm
  let η : Row → ℚ := fun c ↦ ((σ₀ : ℚ) / (σ (col_of c) : ℚ)) * uStar (col_of c)
  have hBZ_mul_η : B_ZQ *ᵥ η = fun r ↦ (rhs_Z r : ℚ) := by
    ext r
    have hsum_active : ∑ c : Row, M_Q r (col_of c) * uStar (col_of c) = (M_Q *ᵥ uStar) r := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_image (f := fun col ↦ M_Q r col * uStar col) (g := col_of)
        (fun a _ b _ h ↦ hcol_inj h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun col _ hnotmem ↦ ?_
      have hu0 : uStar col = 0 := by
        by_contra hne; obtain ⟨c, rfl⟩ := hcol_covers col hne
        exact hnotmem (Finset.mem_image_of_mem _ (Finset.mem_univ c))
      simp [hu0]
    calc (B_ZQ *ᵥ η) r
        = ∑ c : Row, (M_Z r (col_of c) : ℚ) *
            (((σ₀ : ℚ) / (σ (col_of c) : ℚ)) * uStar (col_of c)) := by
            simp [B_ZQ, B_Z, η, Matrix.mulVec, dotProduct]
      _ = ∑ c : Row, (σ₀ : ℚ) * (M_Q r (col_of c) * uStar (col_of c)) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hσ_ne : (σ (col_of c) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (by linarith [hσ_pos (col_of c)])
            dsimp only [M_Z, Matrix.of_apply]
            rw [← (hM_scaled r (col_of c)).choose_spec.1]; field_simp [hσ_ne]
      _ = (σ₀ : ℚ) * (M_Q *ᵥ uStar) r := by rw [← Finset.mul_sum, hsum_active]
      _ = rhs_Q r * (σ₀ : ℚ) := by rw [huStar_eq, mul_comm]
      _ = (rhs_Z r : ℚ) := (hrhs_scaled r).choose_spec.1
  have hcramer : ∀ c : Row, (B_Z.det : ℚ) * η c = ((B_Z.updateCol c rhs_Z).det : ℚ) := by
    intro c
    have hmul := Matrix.mulVec_cramer B_ZQ (fun r ↦ (rhs_Z r : ℚ)); rw [← hBZ_mul_η] at hmul
    have hmap1 : B_ZQ.det = (B_Z.det : ℚ) := ((Int.castRingHom ℚ).map_det B_Z).symm
    have hdet_ne : B_ZQ.det ≠ 0 := by rw [hmap1]; exact Int.cast_ne_zero.mpr hBZ_det_ne
    have hker : B_ZQ *ᵥ (Matrix.cramer B_ZQ (B_ZQ *ᵥ η) - B_ZQ.det • η) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hmul, sub_self]
    have hadj := congrArg (B_ZQ.adjugate *ᵥ ·) hker
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    have hc_eq := congrFun (sub_eq_zero.mp ((smul_eq_zero.mp hadj).resolve_left hdet_ne)) c
    rw [hBZ_mul_η, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hc_eq
    have hmap2 : (B_ZQ.updateCol c (fun r ↦ (rhs_Z r : ℚ))).det =
        ((B_Z.updateCol c rhs_Z).det : ℚ) := by
      have hupd : B_ZQ.updateCol c (fun r ↦ (rhs_Z r : ℚ)) =
          (B_Z.updateCol c rhs_Z).map (Int.cast : ℤ → ℚ) := by
        ext r c'; by_cases hc' : c' = c <;> simp [B_ZQ, hc']
      rw [hupd]; exact ((Int.castRingHom ℚ).map_det (B_Z.updateCol c rhs_Z)).symm
    rw [hmap1, hmap2] at hc_eq; exact hc_eq.symm
  have huStar_entry_le : ∀ col : Col,
      uStar col ≤ (Nat.factorial ℓ : ℚ) * (α : ℚ) ^ ℓ * (β : ℚ) ^ (ℓ ^ 2 + ℓ) := by
    intro col; by_cases hcol0 : uStar col = 0
    · rw [hcol0]; positivity
    · obtain ⟨c, rfl⟩ := hcol_covers col hcol0
      have hdet_upd : (B_Z.updateCol c rhs_Z).det.natAbs ≤ Nat.factorial ℓ * (α * β ^ ℓ) ^ ℓ := by
        simpa [hcard_row] using int_det_natAbs_le (B_Z.updateCol c rhs_Z) (α * β ^ ℓ) fun r c' ↦ by
          by_cases hc' : c' = c
          · simp [hc', rhs_Z, (hrhs_scaled r).choose_spec.2]
          · simp [hc', B_Z, M_Z, (hM_scaled r (col_of c')).choose_spec.2]
      have hdet_upd_Q : |((B_Z.updateCol c rhs_Z).det : ℚ)| ≤
          (Nat.factorial ℓ : ℚ) * ((α : ℚ) * (β : ℚ) ^ ℓ) ^ ℓ := by
        simpa [Nat.cast_natAbs] using (Nat.cast_le (α := ℚ)).mpr hdet_upd
      have hdet_B_ge1 : (1 : ℚ) ≤ |(B_Z.det : ℚ)| := by
        simpa [Nat.cast_natAbs] using (Nat.cast_le (α := ℚ)).mpr (Int.natAbs_pos.mpr hBZ_det_ne)
      have hη_nonneg : 0 ≤ η c :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (huStar_nonneg (col_of c))
      have hη_le : η c ≤ (Nat.factorial ℓ : ℚ) * ((α : ℚ) * (β : ℚ) ^ ℓ) ^ ℓ := by
        have habs_eq : |(B_Z.det : ℚ)| * η c = |((B_Z.updateCol c rhs_Z).det : ℚ)| := by
          rw [← abs_of_nonneg hη_nonneg, ← abs_mul]; exact congrArg abs (hcramer c)
        calc η c = 1 * η c := (one_mul _).symm
          _ ≤ |(B_Z.det : ℚ)| * η c := mul_le_mul_of_nonneg_right hdet_B_ge1 hη_nonneg
          _ = |((B_Z.updateCol c rhs_Z).det : ℚ)| := habs_eq
          _ ≤ (Nat.factorial ℓ : ℚ) * ((α : ℚ) * (β : ℚ) ^ ℓ) ^ ℓ := hdet_upd_Q
      have hσ_pos_Q : (0 : ℚ) < (σ (col_of c) : ℚ) :=
        Nat.cast_pos.mpr (by linarith [hσ_pos (col_of c)])
      have hσ_le_Q : (σ (col_of c) : ℚ) ≤ (β : ℚ) ^ ℓ := by
        simpa using (Nat.cast_le (α := ℚ)).mpr (hσ_le (col_of c))
      have hu_eq : uStar (col_of c) = ((σ (col_of c) : ℚ) / (σ₀ : ℚ)) * η c := by
        have hσ₀_ne : (σ₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [hσ₀_pos])
        dsimp only [η]; field_simp [hσ₀_ne, hσ_pos_Q.ne']
      have hscale_le : (σ (col_of c) : ℚ) / (σ₀ : ℚ) ≤ (β : ℚ) ^ ℓ :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one
          (Nat.one_le_cast.mpr hσ₀_pos)).trans ((div_one _).trans_le hσ_le_Q)
      calc uStar (col_of c) = ((σ (col_of c) : ℚ) / (σ₀ : ℚ)) * η c := hu_eq
        _ ≤ (β : ℚ) ^ ℓ * ((Nat.factorial ℓ : ℚ) * ((α : ℚ) * (β : ℚ) ^ ℓ) ^ ℓ) :=
            mul_le_mul hscale_le hη_le hη_nonneg (by positivity)
        _ = (Nat.factorial ℓ : ℚ) * (α : ℚ) ^ ℓ * (β : ℚ) ^ (ℓ ^ 2 + ℓ) := by
            rw [mul_pow, ← pow_mul, pow_add, ← sq]; ring
  let suppZ := Finset.univ.filter fun u : m ⊕ n ↦ zStar u ≠ 0
  have hsuppZ_card : suppZ.card ≤ ℓ := by
    let f : suppZ → S := fun u ↦
      ⟨.inl (.inl u.1),
        lt_of_le_of_ne (huStar_nonneg (.inl (.inl u.1))) (Ne.symm (Finset.mem_filter.mp u.2).2)⟩
    have hf : Function.Injective f := fun a b h ↦
      Subtype.ext (Sum.inl.inj (Sum.inl.inj (Subtype.mk.inj h)))
    have hcard_le := hli_S.fintype_card_le_finrank; rw [Module.finrank_pi, hcard_row] at hcard_le
    exact (by simpa using Fintype.card_le_of_injective f hf : suppZ.card ≤ Fintype.card S).trans
      hcard_le
  have hsum_zStar : ∑ u : m ⊕ n, zStar u ≤
      (Nat.factorial ℓ : ℚ) * (ℓ : ℚ) * (α : ℚ) ^ ℓ * (β : ℚ) ^ (ℓ ^ 2 + ℓ) := by
    have hsplit : ∑ u : m ⊕ n, zStar u = ∑ u ∈ suppZ, zStar u := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ ↦
        (ite_eq_left_iff.mpr fun hu ↦ by simp at hu; exact hu.symm).symm
    rw [hsplit]
    calc ∑ u ∈ suppZ, zStar u
        ≤ ∑ _u ∈ suppZ, (Nat.factorial ℓ : ℚ) * (α : ℚ) ^ ℓ * (β : ℚ) ^ (ℓ ^ 2 + ℓ) :=
          Finset.sum_le_sum fun u _ ↦ huStar_entry_le (.inl (.inl u))
      _ = (suppZ.card : ℚ) * ((Nat.factorial ℓ : ℚ) * (α : ℚ) ^ ℓ * (β : ℚ) ^ (ℓ ^ 2 + ℓ)) := by
          simp
      _ ≤ (ℓ : ℚ) * ((Nat.factorial ℓ : ℚ) * (α : ℚ) ^ ℓ * (β : ℚ) ^ (ℓ ^ 2 + ℓ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsuppZ_card) (by positivity)
      _ = (Nat.factorial ℓ : ℚ) * (ℓ : ℚ) * (α : ℚ) ^ ℓ * (β : ℚ) ^ (ℓ ^ 2 + ℓ) := by ring
  exact ⟨zStar, wStar, hStar_feas, hStar_min, by linarith⟩

/-- **Theorem 7(c) (`\label{t-BM}`, `(\ref{Mell})`)**: if `(A, b, c)` have rational entries with
numerator absolute values bounded by `α` and denominators bounded by `β` (`1 ≤ β`), and
`ℓ = Fintype.card m + Fintype.card n + 1`, then `M = ℓ! * ℓ * α^ℓ * β^(ℓ^2 + ℓ) + 1` bounds
`1ᵀ z* + 1 ≤ M` for an optimal solution `(z*, w*)` to `(\ref{basic})` over `ℝ`, so the extended
skew game `D_M` and extended Dantzig game `B_M` satisfy all conclusions of
`extended_skew_game_theorem` (and Theorem 7(a)–(b)) for this explicit `M`. -/
theorem extended_dantzig_rational_bound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) (c : n → ℚ) (α β : ℕ) (hβ : 1 ≤ β)
    (hA : ∀ i j, (A i j).num.natAbs ≤ α ∧ (A i j).den ≤ β)
    (hb : ∀ i, (b i).num.natAbs ≤ α ∧ (b i).den ≤ β)
    (hc : ∀ j, (c j).num.natAbs ≤ α ∧ (c j).den ≤ β) :
    let ℓ : ℕ := Fintype.card m + Fintype.card n + 1
    let M : ℝ := extendedDantzigRationalBound α β ℓ
    let A_R : Matrix m n ℝ := A.map (algebraMap ℚ ℝ)
    let b_R : m → ℝ := fun i ↦ (b i : ℝ)
    let c_R : n → ℝ := fun j ↦ (c j : ℝ)
    ∃ (zStar : m ⊕ n → ℝ) (wStar : ℝ),
      IsBasicSystemFeasible (dantzigSkewMatrix A_R) (Sum.elim b_R (-c_R)) zStar wStar ∧
      (∀ (z : m ⊕ n → ℝ) (w : ℝ),
        IsBasicSystemFeasible (dantzigSkewMatrix A_R) (Sum.elim b_R (-c_R)) z w → wStar ≤ w) ∧
      (∑ u : m ⊕ n, zStar u) + 1 ≤ M := by
  classical
  dsimp only
  set ℓ : ℕ := Fintype.card m + Fintype.card n + 1
  set M : ℝ := extendedDantzigRationalBound α β ℓ
  set A_R : Matrix m n ℝ := A.map (algebraMap ℚ ℝ)
  set b_R : m → ℝ := fun i ↦ (b i : ℝ)
  set c_R : n → ℝ := fun j ↦ (c j : ℝ)
  let C_Q := dantzigSkewMatrix A; let d_Q := Sum.elim b (-c)
  let C_R := dantzigSkewMatrix A_R; let d_R := Sum.elim b_R (-c_R)
  by_cases hα0 : α = 0
  · subst hα0
    have hA0 : A = 0 := by
      ext i j; exact Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hA i j).1))
    have hb0 : b = 0 := by
      ext i; exact Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hb i).1))
    have hc0 : c = 0 := by
      ext j; exact Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hc j).1))
    have hCR0 : C_R = 0 := by
      ext u v; rcases u with i | j <;> rcases v with i' | j' <;> simp [C_R, A_R, hA0]
    have hdR0 : d_R = 0 := by
      ext u; rcases u with i | j <;> simp [d_R, b_R, c_R, hb0, hc0]
    refine ⟨0, 0, ⟨fun u ↦ ?_, ?_, fun _ ↦ le_rfl, le_rfl⟩, fun z w hzw ↦ hzw.2.2.2, by simp [M, ℓ]⟩
    · dsimp only [C_R, d_R] at hCR0 hdR0 ⊢
      rw [hCR0, hdR0, Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
    · dsimp only [d_R] at hdR0 ⊢; rw [hdR0, dotProduct_zero, sub_zero]
  · have hα1 : 1 ≤ α := Nat.one_le_iff_ne_zero.mpr hα0
    obtain ⟨zStar_Q, wStar_Q, hStar_Q_feas, hStar_Q_min, hbound_Q⟩ :=
      cramer_rational_bound_aux A b c α β hα1 hβ hA hb hc
    have hC_cast : ∀ u v : m ⊕ n, (C_Q u v : ℝ) = C_R u v := fun u v ↦ by
      rcases u with i | j <;> rcases v with i' | j' <;> simp [C_Q, C_R, A_R]
    have hd_cast : ∀ u : m ⊕ n, (d_Q u : ℝ) = d_R u := fun u ↦ by
      rcases u with i | j <;> simp [d_Q, d_R, b_R, c_R]
    let zStar_R : m ⊕ n → ℝ := fun u ↦ (zStar_Q u : ℝ); let wStar_R : ℝ := (wStar_Q : ℝ)
    have h_cast_feas : IsBasicSystemFeasible C_R d_R zStar_R wStar_R := by
      refine ⟨fun u ↦ ?_, ?_, fun u ↦ Rat.cast_nonneg.mpr (hStar_Q_feas.2.2.1 u),
        Rat.cast_nonneg.mpr hStar_Q_feas.2.2.2⟩
      · have hu := Rat.cast_le (K := ℝ).mpr (hStar_Q_feas.1 u)
        have h1 : (((C_Q *ᵥ zStar_Q) u - wStar_Q : ℚ) : ℝ) = (C_R *ᵥ zStar_R) u - wStar_R := by
          simp only [Matrix.mulVec, dotProduct, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul,
            hC_cast, zStar_R, wStar_R]
        have h2 : ((d_Q u : ℚ) : ℝ) = d_R u := hd_cast u; linarith
      · have hd := Rat.cast_le (K := ℝ).mpr hStar_Q_feas.2.1
        have h1 : ((d_Q ⬝ᵥ zStar_Q - wStar_Q : ℚ) : ℝ) = d_R ⬝ᵥ zStar_R - wStar_R := by
          simp only [dotProduct, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul,
            hd_cast, zStar_R, wStar_R]
        have h2 : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero; linarith
    obtain ⟨pStar_Q, huStar_opt⟩ := basicSystem_isPrimalOptimal hStar_Q_feas hStar_Q_min
    obtain ⟨y_Q, hy_Q_dual, hy_Q_gap⟩ :=
      LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal huStar_opt
    let Row := (m ⊕ n) ⊕ Unit; let Col := Row ⊕ Row
    let M_Q : Matrix Row Col ℚ := slackAugMatrix (basicSystemMatrix C_Q d_Q)
    let rhs_Q : Row → ℚ := basicSystemRhs d_Q
    let obj_Q : Col → ℚ := Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0)
    let M_R : Matrix Row Col ℝ := slackAugMatrix (basicSystemMatrix C_R d_R)
    let rhs_R : Row → ℝ := basicSystemRhs d_R
    let obj_R : Col → ℝ := Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0)
    let y_R : Row → ℝ := fun r ↦ (y_Q r : ℝ)
    have hM_cast : ∀ r col, (M_Q r col : ℝ) = M_R r col := by
      intro r col; dsimp only [M_Q, M_R]; rcases col with col' | r'
      · rcases r with u | u1 <;> rcases col' with v | u2
        · exact hC_cast u v
        · cases u2; simp [basicSystemMatrix_inl_inr]
        · exact hd_cast v
        · cases u1; cases u2; simp [basicSystemMatrix_inr_inr]
      · by_cases hrr : r = r' <;> simp [hrr]
    have hy_R_dual : LinearProgramming.IsDualFeasible M_R obj_R y_R := by
      intro col; have hcol := Rat.cast_le (K := ℝ).mpr (hy_Q_dual col)
      have h1 : ((M_Qᵀ *ᵥ y_Q) col : ℝ) = (M_Rᵀ *ᵥ y_R) col := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Rat.cast_sum, Rat.cast_mul,
          hM_cast, y_R]
      have h2 : (obj_Q col : ℝ) = obj_R col := by
        rcases col with (u | ⟨⟩) | r <;> simp [obj_Q, obj_R]
      linarith
    have hy_R_val : rhs_R ⬝ᵥ y_R = wStar_R := by
      have hgap := congrArg (Rat.cast (K := ℝ)) hy_Q_gap; rw [basicSystem_obj_apply] at hgap
      have h1 : ((rhs_Q ⬝ᵥ y_Q : ℚ) : ℝ) = rhs_R ⬝ᵥ y_R := by
        simp only [dotProduct, Rat.cast_sum, Rat.cast_mul, y_R]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
        rcases r with u | u
        · exact hd_cast u
        · cases u; simp [rhs_Q, rhs_R]
      linarith
    refine ⟨zStar_R, wStar_R, h_cast_feas, fun z w hzw ↦ ?_, ?_⟩
    · obtain ⟨p_R, hu_R_feas⟩ := basicSystem_slack_feasible hzw
      have hwd := LinearProgramming.weak_duality (A := M_R) (b := rhs_R) (c := obj_R)
        hu_R_feas hy_R_dual
      rw [basicSystem_obj_apply] at hwd; linarith
    · have hcast_bd := Rat.cast_le (K := ℝ).mpr hbound_Q
      dsimp only [M, extendedDantzigRationalBound, ℓ, zStar_R]
      push_cast at hcast_bd ⊢; exact hcast_bd

/-! ### Nontrivial `Fin 1` witnesses for Theorem 7 -/

/-- Nontrivial `Fin 1` feasible witness for `extended_dantzig_theorem`: for `A = [[1]]`, `b = [1]`,
`c = [1]`, both `(P)` and `(D)` are feasible (`x = [1]`, `y = [1]`), so `B_M` has game value
`v = 0` for any `M ≥ 3`. -/
theorem extended_dantzig_feasible_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let b : Fin 1 → ℝ := ![1]
    let c : Fin 1 → ℝ := ![1]
    IsGameValue (extendedDantzigGameMatrix A b c 4) 0 ∧
      IsPrimalOptimal A b c ![1] ∧ IsDualOptimal A b c ![1] := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  set b : Fin 1 → ℝ := ![1]; set c : Fin 1 → ℝ := ![1]
  have hx_feas : IsPrimalFeasible A b ![1] := isPrimalFeasible_iff.mpr
    ⟨fun i ↦ by fin_cases i; simp [A, b, Matrix.mulVec, dotProduct], fun j ↦ by fin_cases j; simp⟩
  have hy_feas : IsDualFeasible A c ![1] := isDualFeasible_iff.mpr
    ⟨fun j ↦ by fin_cases j; simp [A, c, Matrix.mulVec, dotProduct], fun i ↦ by fin_cases i; simp⟩
  let zStar : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![1]
  have hsys : IsBasicSystemFeasible (dantzigSkewMatrix A) (Sum.elim b (-c)) zStar 0 := by
    refine ⟨fun u ↦ ?_, by simp [zStar, b, c, dotProduct, Fintype.sum_sum_type], fun u ↦ ?_, le_rfl⟩
    · rcases u with i | j
      · fin_cases i
        simp [zStar, dantzigSkewMatrix, A, b, c, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · fin_cases j
        simp [zStar, dantzigSkewMatrix, A, b, c, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · rcases u with i | j
      · fin_cases i; simp [zStar]
      · fin_cases j; simp [zStar]
  obtain ⟨v, hv_val, _, ⟨hv_iff_w, _⟩, _⟩ :=
    extended_skew_game_theorem (M := 4) (dantzigSkewMatrix_transpose_eq_neg A) (Sum.elim b (-c))
      hsys (fun _ _ hzw ↦ hzw.2.2.2) (by simp [zStar, Fintype.sum_sum_type]; norm_num)
  rw [hv_iff_w.mpr rfl] at hv_val
  have heq : c ⬝ᵥ ![1] = b ⬝ᵥ ![1] := by simp [b, c, dotProduct]
  exact ⟨hv_val, isPrimalOptimal_of_eq_dual hx_feas hy_feas heq,
    isDualOptimal_of_eq_primal hx_feas hy_feas heq⟩

/-- Nontrivial `Fin 1` infeasible witness for `extended_dantzig_theorem`: for `A = [[0]]`,
`b = [-1]`, `c = [0]`, primal `(P)` (`0 * x ≤ -1`) is infeasible and minimal slack in `(\ref{Aw})`
is `w = 1`, giving `B_M` value `v = 1 / (M + 2) > 0` (`v = 1/4` for `M = 2`). -/
theorem extended_dantzig_infeasible_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![0]
    let b : Fin 1 → ℝ := ![-1]
    let c : Fin 1 → ℝ := ![0]
    IsGameValue (extendedDantzigGameMatrix A b c 2) (1 / 4) ∧
      (¬ ∃ x, IsPrimalFeasible A b x) ∧
      IsLeast {w : ℝ | ∃ (xBar : Fin 1 → ℝ) (yBar : Fin 1 → ℝ),
        (∀ j, 0 ≤ xBar j) ∧ (∀ i, 0 ≤ yBar i) ∧
        (∀ i, (A *ᵥ xBar) i ≤ b i + w) ∧ (∀ j, -(Aᵀ *ᵥ yBar) j ≤ -c j + w)}
        ((2 + 1) / ((1 / 4 : ℝ)⁻¹ - 1)) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := !![0]
  set b : Fin 1 → ℝ := ![-1]; set c : Fin 1 → ℝ := ![0]
  let zStar : Fin 1 ⊕ Fin 1 → ℝ := 0
  have hsys : IsBasicSystemFeasible (dantzigSkewMatrix A) (Sum.elim b (-c)) zStar 1 := by
    refine ⟨fun u ↦ ?_, by simp [zStar], fun _ ↦ le_rfl, zero_le_one⟩
    rcases u with i | j
    · fin_cases i; simp [zStar, b, c, Matrix.mulVec_zero]
    · fin_cases j; simp [zStar, b, c, Matrix.mulVec_zero]
  have hmin : ∀ z w, IsBasicSystemFeasible (dantzigSkewMatrix A) (Sum.elim b (-c)) z w → 1 ≤ w := by
    intro z w hzw; have h0 := hzw.1 (.inl 0)
    simp [dantzigSkewMatrix, A, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h0; linarith
  obtain ⟨v, hv_val, hv_nonneg, ⟨hv_iff_w, _⟩, h_part_b⟩ :=
    extended_skew_game_theorem (M := 2) (dantzigSkewMatrix_transpose_eq_neg A) (Sum.elim b (-c))
      hsys hmin (by simp [zStar])
  have hv_pos : 0 < v := lt_of_le_of_ne hv_nonneg fun hv0 ↦ by
    have := hv_iff_w.mp hv0.symm; norm_num at this
  obtain ⟨hv_lt_one, hw_eq, h_maxmin⟩ := h_part_b hv_pos
  have hv_eq : v = 1 / 4 := by
    have hv_inv_pos : 0 < v⁻¹ - 1 := by
      have : 1 < v⁻¹ := (one_lt_inv₀ hv_pos).mpr hv_lt_one; linarith
    have h1 : 1 * (v⁻¹ - 1) = 2 + 1 := (eq_div_iff hv_inv_pos.ne').mp hw_eq
    have hv_inv : v⁻¹ = 4 := by linarith
    calc v = (v⁻¹)⁻¹ := (inv_inv v).symm
      _ = 1 / 4 := by rw [hv_inv]; norm_num
  rw [hv_eq] at hv_val h_maxmin
  obtain ⟨_, ⟨y₀, hy₀⟩⟩ := isGameValue_iff.mp hv_val
  obtain ⟨_, _, _, _, hno_z⟩ := h_maxmin y₀ hy₀
  refine ⟨hv_val, fun ⟨x, hx⟩ ↦ hno_z ⟨Sum.elim 0 x, ?_⟩, ?_⟩
  · have hx' := isPrimalFeasible_iff.mp hx
    refine ⟨fun u ↦ by rcases u with i | j <;> simp [hx'.2], fun u ↦ ?_⟩
    rcases u with i | j
    · fin_cases i
      simp [dantzigSkewMatrix, A, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      have h0 := hx'.1 0; simp [A, b] at h0; linarith
    · fin_cases j; simp [dantzigSkewMatrix, A, c, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · rw [show ((2 + 1 : ℝ) / ((1 / 4 : ℝ)⁻¹ - 1)) = 1 by norm_num]
    refine ⟨⟨0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun i ↦ by fin_cases i; simp [A, b, Matrix.mulVec_zero],
      fun j ↦ by fin_cases j; simp [A, c, Matrix.mulVec_zero]⟩, ?_⟩
    rintro w ⟨xBar, yBar, _, _, hAxBar, _⟩
    have h0 := hAxBar 0; simp [A, b] at h0; linarith

end ExtendedDantzigGame

end Papers.arxiv_2205_11196
