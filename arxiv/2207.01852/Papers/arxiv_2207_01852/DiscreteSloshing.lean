module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Niu, Hui Zhang, Youzhou Zhou,
   "Confluent Vandermonde with Arnoldi", arXiv:2207.01852, https://arxiv.org/abs/2207.01852v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01852.DiscreteSteklov
public import Papers.arxiv_2207_01852.CupSloshingModes
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discrete Square-Cup Sloshing Pencil and Subspace Reduction

Formalization under standard Lean axioms of the discrete square-cup sloshing pencil,
universal rank deficiency, isometric/SVD subspace reduction, Chebyshev grid verification, and
formalization notes for Section 7 of Qiang Niu, Hui Zhang, and Youzhou Zhou,
*Confluent Vandermonde with Arnoldi* (`arXiv:2207.01852v1`).

## Main declarations

- **Section 7 (Square-cup sloshing)**: `squareCupWeightMatrix`,
  `sloshing_confluentArnoldiQ_iff_sampled_boundary`, `topEdgeVandermonde`,
  `topEdgeCoeffMatrix`, `squareCupWeightMatrix_mul_steklovValueMatrix_eq`,
  `rank_squareCupWeightMatrix_mul_steklovValueMatrix_le`,
  `not_injective_mulVec_squareCupWeightMatrix_mul_steklovValueMatrix`,
  `rank_and_not_injective_squareCupWeightMatrix_confluentArnoldiQ`, `chebyshevUnitNode`,
  `squareCupChebyshevGrid`, `squareCupChebyshevGrid_rank_deficient`,
  `sloshing_subspace_reduction_forward`, `sloshing_subspace_reduction_iff`,
  `sloshing_omitted_lambda_counterexample`.

## Source correspondence

- `vand.tex` (`arXiv:2207.01852v1`):
  - Section 7 (Example 6, lines 406--429): `squareCupWeightMatrix`,
    `sloshing_confluentArnoldiQ_iff_sampled_boundary`,
    `rank_squareCupWeightMatrix_mul_steklovValueMatrix_le`, `squareCupChebyshevGrid`,
    `squareCupChebyshevGrid_rank_deficient`, `sloshing_subspace_reduction_iff`,
    `sloshing_omitted_lambda_counterexample`.

## Formalization notes

3. **Section 7 (Example 6, `vand.tex` line 422 of `arXiv:2207.01852v1`)**: The reduced
   generalized eigenvalue equation after multiplying by `Û*` is printed as
   `Û* Q_ν β = Û* B Q_{00} β`, omitting `λ` on the right-hand side. For
   `λ = sloshingEigenvalue 1 = π tanh π ≠ 1`, a genuine eigenpair on the unit square cup
   satisfies `Û* Q_ν β = λ Û* B Q_{00} β` (`sloshing_subspace_reduction_iff`) while violating
   the equation without `λ` (`sloshing_omitted_lambda_counterexample`).
-/

public section

open scoped Matrix
open Polynomial

namespace Papers.arxiv_2207_01852

/-! ### Discrete Square-Cup Sloshing Pencil, Universal Rank Deficiency & Subspace Reduction -/

/-- Diagonal boundary weight matrix `B = diag(squareCupBoundaryWeight (z_j))`. -/
noncomputable def squareCupWeightMatrix {m : ℕ} (z : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j ↦ squareCupBoundaryWeight (z j)

theorem squareCupWeightMatrix_def {m : ℕ} (z : Fin m → ℂ) :
    squareCupWeightMatrix z = Matrix.diagonal fun j ↦ squareCupBoundaryWeight (z j) := by rfl

@[simp, grind =] theorem squareCupWeightMatrix_apply {m : ℕ} (z : Fin m → ℂ) (i j : Fin m) :
    squareCupWeightMatrix z i j = if i = j then squareCupBoundaryWeight (z i) else 0 := by
  rw [squareCupWeightMatrix_def, Matrix.diagonal_apply]

/-- Sampled boundary-equation equivalence for the square-cup sloshing pencil. -/
theorem sloshing_confluentArnoldiQ_iff_sampled_boundary {m n : ℕ} {z : Fin m → ℂ}
    (hdim : Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
      (confluentInitEucl m 1) (n + 1)) = n + 1)
    (a : Fin (n + 1) → ℝ) (bHat : Fin n → ℝ) (lam : ℝ) :
    let Q := confluentArnoldiQ z n 1
    let ν₁ := fun j : Fin m ↦ (squareCupNormal (z j)).re
    let ν₂ := fun j : Fin m ↦ (squareCupNormal (z j)).im
    let b : Fin (n + 1) → ℝ := Fin.cons 0 bHat
    let u : ℂ → ℝ := fun w ↦ ((∑ k : Fin (n + 1), Polynomial.C ((a k : ℂ) +
      Complex.I * (b k : ℂ)) * arnoldiBasisPoly (confluentArnoldiH z n 1) k).eval w).re
    steklovNormalMatrix Q ν₁ ν₂ *ᵥ steklovBeta a bHat =
        lam • ((squareCupWeightMatrix z * steklovValueMatrix Q) *ᵥ steklovBeta a bHat) ↔
      ∀ j : Fin m, normalDeriv u (squareCupNormal (z j)) (z j) =
        lam * (squareCupBoundaryWeight (z j) * u (z j)) := by
  intro Q ν₁ ν₂ b u
  rcases steklov_confluentArnoldiQ_harmonic_bridge hdim ν₁ ν₂ a bHat with ⟨_, _, hu_val, hu_deriv⟩
  have hν : ∀ j : Fin m, (ν₁ j : ℂ) + Complex.I * (ν₂ j : ℂ) = squareCupNormal (z j) :=
    fun j ↦ by simp [ν₁, ν₂, mul_comm Complex.I]
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have hj := congr_fun h j
    rw [Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec (M := squareCupWeightMatrix z),
      squareCupWeightMatrix_def, Matrix.mulVec_diagonal, hu_val j, hu_deriv j, hν j] at hj
    exact hj
  · ext j
    rw [Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec (M := squareCupWeightMatrix z),
      squareCupWeightMatrix_def, Matrix.mulVec_diagonal, hu_val j, hu_deriv j, hν j]
    exact h j

/-- Top-edge Vandermonde matrix `T ∈ ℝ^{m × (n + 1)}` supported on `Im z_j = 1`. -/
noncomputable def topEdgeVandermonde {m : ℕ} (z : Fin m → ℂ) (n : ℕ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun j r ↦ if (z j).im = 1 then (z j).re ^ (r : ℕ) else 0

theorem topEdgeVandermonde_def {m : ℕ} (z : Fin m → ℂ) (n : ℕ) :
    topEdgeVandermonde z n = Matrix.of fun (j : Fin m) (r : Fin (n + 1)) ↦
      if (z j).im = 1 then (z j).re ^ (r : ℕ) else 0 := by rfl

/-- Shifted-polynomial coefficient matrix `(n + 1) × (2n + 1)` representing `P_k(x + i)`. -/
noncomputable def topEdgeCoeffMatrix {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun r k ↦ if hk : (k : ℕ) < n + 1 then
      (((arnoldiBasisPoly H ⟨k, hk⟩).comp (Polynomial.X + Polynomial.C Complex.I)).coeff (r : ℕ)).re
    else (((arnoldiBasisPoly H ⟨(k : ℕ) - n, by have _ := k.2; omega⟩).comp
      (Polynomial.X + Polynomial.C Complex.I)).coeff (r : ℕ)).im

theorem topEdgeCoeffMatrix_def {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) ℂ) :
    topEdgeCoeffMatrix H = Matrix.of fun (r : Fin (n + 1)) (k : Fin (2 * n + 1)) ↦
      if hk : (k : ℕ) < n + 1 then
        (((arnoldiBasisPoly H ⟨k, hk⟩).comp (Polynomial.X + Polynomial.C Complex.I)).coeff
          (r : ℕ)).re
      else
        (((arnoldiBasisPoly H ⟨(k : ℕ) - n, by have _ := k.2; omega⟩).comp
          (Polynomial.X + Polynomial.C Complex.I)).coeff (r : ℕ)).im := by rfl

private lemma poly_comp_X_add_I_eval {n : ℕ} (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (x : ℝ) :
    P.eval ((x : ℂ) + Complex.I) = ∑ r : Fin (n + 1),
      (P.comp (Polynomial.X + Polynomial.C Complex.I)).coeff (r : ℕ) * ((x ^ (r : ℕ) : ℝ) : ℂ) := by
  set Q := P.comp (Polynomial.X + Polynomial.C Complex.I)
  have hQ_deg : Q.natDegree ≤ n :=
    Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_add_C, mul_one]; exact hdeg)
  have hcomp : Q.eval (x : ℂ) = P.eval ((x : ℂ) + Complex.I) := by
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  rw [← hcomp, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg),
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ by norm_cast

/-- Universal factorization `B Q_{00} = T C` through `topEdgeVandermonde z n`. -/
theorem squareCupWeightMatrix_mul_steklovValueMatrix_eq {m n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) ℂ) (z : Fin m → ℂ) :
    squareCupWeightMatrix z * steklovValueMatrix (confluentEvalMatrix H z 1) =
      topEdgeVandermonde z n * topEdgeCoeffMatrix H := by
  ext j k; rw [squareCupWeightMatrix_def, Matrix.diagonal_mul, Matrix.mul_apply]
  by_cases him : (z j).im = 1
  · have hbw : squareCupBoundaryWeight (z j) = 1 := by simp [squareCupBoundaryWeight_def, him]
    have hz_eq : z j = ((z j).re : ℂ) + Complex.I := by apply Complex.ext <;> simp [him]
    rw [hbw, one_mul]; by_cases hk : (k : ℕ) < n + 1
    · let c : Fin (n + 1) := ⟨k, hk⟩
      have hk_eq : k = ⟨c, by have _ := c.2; omega⟩ := Fin.ext rfl
      rw [hk_eq, steklovValueMatrix_apply_lt, confluentBlock_apply,
        confluentEvalMatrix_apply_eq_eval_iterate_derivative, Fin.val_zero,
        Function.iterate_zero_apply, hz_eq,
        poly_comp_X_add_I_eval (n := n) _
          ((natDegree_arnoldiBasisPoly_le H c).trans (Nat.lt_succ_iff.mp c.2))]
      simp only [Complex.re_sum, topEdgeVandermonde_def, topEdgeCoeffMatrix_def, Matrix.of_apply,
        him, ↓reduceIte, hk, ↓reduceDIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, c]
      simp only [mul_comm]
    · let s : Fin n := ⟨(k : ℕ) - (n + 1), by have _ := k.2; omega⟩
      have hk_eq : k = ⟨n + 1 + s, by have _ := s.2; omega⟩ := by ext; dsimp [s]; omega
      have hs_eq : (⟨n + 1 + (s : ℕ) - n, by have _ := s.2; omega⟩ : Fin (n + 1)) = s.succ := by
        ext; dsimp; omega
      have hnlt : ¬ (n + 1 + (s : ℕ) < n + 1) := by omega
      rw [hk_eq, steklovValueMatrix_apply_ge, confluentBlock_apply,
        confluentEvalMatrix_apply_eq_eval_iterate_derivative, Fin.val_zero,
        Function.iterate_zero_apply, hz_eq,
        poly_comp_X_add_I_eval (n := n) _
          ((natDegree_arnoldiBasisPoly_le H s.succ).trans (Nat.lt_succ_iff.mp s.succ.2))]
      simp only [Complex.im_sum, topEdgeVandermonde_def, topEdgeCoeffMatrix_def, Matrix.of_apply,
        him, ↓reduceIte, hnlt, ↓reduceDIte, hs_eq, Complex.mul_im, Complex.ofReal_im, mul_zero,
        Complex.ofReal_re, zero_add]
      simp only [mul_comm]
  · have hbw : squareCupBoundaryWeight (z j) = 0 := by simp [squareCupBoundaryWeight_def, him]
    rw [hbw, zero_mul]; symm
    exact Finset.sum_eq_zero fun r _ ↦ by simp [topEdgeVandermonde_def, him]

/-- Universal rank bound `rank(B Q_{00}) ≤ n + 1` for `confluentEvalMatrix H z 1`. -/
theorem rank_squareCupWeightMatrix_mul_steklovValueMatrix_le {m n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) ℂ) (z : Fin m → ℂ) :
    (squareCupWeightMatrix z * steklovValueMatrix (confluentEvalMatrix H z 1)).rank ≤ n + 1 := by
  rw [squareCupWeightMatrix_mul_steklovValueMatrix_eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Universal non-injectivity of `B Q_{00}` for every `n ≥ 1`, `m`, `z`, and `H`. -/
theorem not_injective_mulVec_squareCupWeightMatrix_mul_steklovValueMatrix {m n : ℕ}
    (hn : 1 ≤ n) (H : Matrix (Fin (n + 1)) (Fin n) ℂ) (z : Fin m → ℂ) :
    ¬ Function.Injective
      (squareCupWeightMatrix z * steklovValueMatrix (confluentEvalMatrix H z 1)).mulVec := by
  intro hinj
  have hrank_eq :
      (squareCupWeightMatrix z * steklovValueMatrix (confluentEvalMatrix H z 1)).rank =
        2 * n + 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hle := rank_squareCupWeightMatrix_mul_steklovValueMatrix_le H z; omega

/-- Universal rank deficiency (`rank(B Q_{00}) ≤ n + 1`) and non-injectivity for
`confluentArnoldiQ`. -/
theorem rank_and_not_injective_squareCupWeightMatrix_confluentArnoldiQ {m n : ℕ}
    (hn : 1 ≤ n) {z : Fin m → ℂ}
    (hdim : Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
      (confluentInitEucl m 1) (n + 1)) = n + 1) :
    (squareCupWeightMatrix z * steklovValueMatrix (confluentArnoldiQ z n 1)).rank ≤ n + 1 ∧
      ¬ Function.Injective
        (squareCupWeightMatrix z * steklovValueMatrix (confluentArnoldiQ z n 1)).mulVec := by
  rw [confluentArnoldiQ_eq_confluentEvalMatrix hdim]
  exact ⟨rank_squareCupWeightMatrix_mul_steklovValueMatrix_le _ z,
    not_injective_mulVec_squareCupWeightMatrix_mul_steklovValueMatrix hn _ z⟩

/-- First-kind Chebyshev nodes `(1 + cos((2j + 1)π / (2k))) / 2` shifted to `(0, 1)`. -/
noncomputable def chebyshevUnitNode (k : ℕ) (j : Fin k) : ℝ :=
  (1 + Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (k : ℝ)))) / 2

theorem chebyshevUnitNode_def (k : ℕ) (j : Fin k) :
    chebyshevUnitNode k j = (1 + Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (k : ℝ)))) / 2 :=
  by rfl

private lemma chebyshevUnitNode_angle_mem_Ioo {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (k : ℝ)) ∈ Set.Ioo 0 Real.pi := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hj_real : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.2
  refine ⟨by positivity, ?_⟩; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

/-- Every shifted Chebyshev node `chebyshevUnitNode k j` (`k ≥ 1`) lies in `(0, 1)`. -/
theorem chebyshevUnitNode_mem_Ioo {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    chebyshevUnitNode k j ∈ Set.Ioo 0 1 := by
  have hang := chebyshevUnitNode_angle_mem_Ioo hk j
  have hcos_lt : Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (k : ℝ))) < 1 := by
    simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      (Set.Ioo_subset_Icc_self hang) hang.1
  have hcos_gt : -1 < Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (k : ℝ))) := by
    simpa using Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self hang)
      (Set.right_mem_Icc.mpr Real.pi_pos.le) hang.2
  rw [chebyshevUnitNode_def]; exact ⟨by linarith, by linarith⟩

/-- The `k` first-kind Chebyshev nodes `chebyshevUnitNode k` are pairwise distinct. -/
theorem injective_chebyshevUnitNode (k : ℕ) : Function.Injective (chebyshevUnitNode k) := by
  intro j₁ j₂ h; rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact j₁.elim0
  have hcos : Real.cos (((2 * (j₁ : ℝ) + 1) * Real.pi) / (2 * (k : ℝ))) =
      Real.cos (((2 * (j₂ : ℝ) + 1) * Real.pi) / (2 * (k : ℝ))) := by
    simp only [chebyshevUnitNode_def] at h; linarith
  have heq := Real.strictAntiOn_cos.injOn
    (Set.Ioo_subset_Icc_self (chebyshevUnitNode_angle_mem_Ioo hk j₁))
    (Set.Ioo_subset_Icc_self (chebyshevUnitNode_angle_mem_Ioo hk j₂)) hcos
  have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at heq; exact Fin.ext (Nat.cast_injective (by linarith : (j₁ : ℝ) = (j₂ : ℝ)))

/-- `4 * k` first-kind Chebyshev points distributed equally across the four open sides. -/
noncomputable def squareCupChebyshevGrid (k : ℕ) : Fin (4 * k) → ℂ :=
  fun j ↦ let p := finProdFinEquiv.symm j
    match p.1 with
    | 0 => Complex.I * (chebyshevUnitNode k p.2 : ℂ)
    | 1 => 1 + Complex.I * (chebyshevUnitNode k p.2 : ℂ)
    | 2 => (chebyshevUnitNode k p.2 : ℂ)
    | 3 => (chebyshevUnitNode k p.2 : ℂ) + Complex.I

theorem squareCupChebyshevGrid_def (k : ℕ) :
    squareCupChebyshevGrid k = fun j ↦ let p := finProdFinEquiv.symm j
      match p.1 with
      | 0 => Complex.I * (chebyshevUnitNode k p.2 : ℂ)
      | 1 => 1 + Complex.I * (chebyshevUnitNode k p.2 : ℂ)
      | 2 => (chebyshevUnitNode k p.2 : ℂ)
      | 3 => (chebyshevUnitNode k p.2 : ℂ) + Complex.I := by rfl

private lemma squareCupChebyshevGrid_side_mem {k : ℕ} (hk : 1 ≤ k) (j : Fin (4 * k)) :
    let s := (finProdFinEquiv.symm j).1
    (s = 0 → squareCupChebyshevGrid k j ∈ squareLeftSide) ∧
      (s = 1 → squareCupChebyshevGrid k j ∈ squareRightSide) ∧
      (s = 2 → squareCupChebyshevGrid k j ∈ squareBottomSide) ∧
      (s = 3 → squareCupChebyshevGrid k j ∈ squareTopSide) := by
  intro s; rcases heq : finProdFinEquiv.symm j with ⟨side, idx⟩
  have hmem : chebyshevUnitNode k idx ∈ Set.Ioo 0 1 := chebyshevUnitNode_mem_Ioo hk idx
  fin_cases side <;>
    simp [s, squareCupChebyshevGrid_def, heq, mem_squareLeftSide, mem_squareRightSide,
      mem_squareBottomSide, mem_squareTopSide, hmem.1, hmem.2]

/-- Every node of `squareCupChebyshevGrid k` (`k ≥ 1`) lies on `squareOpenSides`. -/
theorem squareCupChebyshevGrid_mem_squareOpenSides {k : ℕ} (hk : 1 ≤ k) (j : Fin (4 * k)) :
    squareCupChebyshevGrid k j ∈ squareOpenSides := by
  rw [mem_squareOpenSides]; have hs := squareCupChebyshevGrid_side_mem hk j
  rcases heq : (finProdFinEquiv.symm j).1 with s; fin_cases s
  · exact .inl (hs.1 heq)
  · exact .inr (.inl (hs.2.1 heq))
  · exact .inr (.inr (.inl (hs.2.2.1 heq)))
  · exact .inr (.inr (.inr (hs.2.2.2 heq)))

/-- All `4 * k` nodes of `squareCupChebyshevGrid k` (`k ≥ 1`) are pairwise distinct. -/
theorem injective_squareCupChebyshevGrid {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (squareCupChebyshevGrid k) := by
  intro j₁ j₂ h; apply finProdFinEquiv.symm.injective
  have h1 := squareCupChebyshevGrid_side_mem hk j₁
  have h2 := squareCupChebyshevGrid_side_mem hk j₂
  rcases p₁_eq : finProdFinEquiv.symm j₁ with ⟨s₁, i₁⟩
  rcases p₂_eq : finProdFinEquiv.symm j₂ with ⟨s₂, i₂⟩
  have hs₁ : (finProdFinEquiv.symm j₁).1 = s₁ := by rw [p₁_eq]
  have hs₂ : (finProdFinEquiv.symm j₂).1 = s₂ := by rw [p₂_eq]
  have hs_eq : s₁ = s₂ := by
    fin_cases s₁ <;> fin_cases s₂
    all_goals try rfl
    all_goals exfalso
    · exact disjoint_squareLeftSide_squareRightSide.le_bot ⟨h1.1 hs₁, h ▸ h2.2.1 hs₂⟩
    · exact disjoint_squareLeftSide_squareBottomSide.le_bot ⟨h1.1 hs₁, h ▸ h2.2.2.1 hs₂⟩
    · exact disjoint_squareLeftSide_squareTopSide.le_bot ⟨h1.1 hs₁, h ▸ h2.2.2.2 hs₂⟩
    · exact disjoint_squareLeftSide_squareRightSide.le_bot ⟨h ▸ h2.1 hs₂, h1.2.1 hs₁⟩
    · exact disjoint_squareRightSide_squareBottomSide.le_bot ⟨h1.2.1 hs₁, h ▸ h2.2.2.1 hs₂⟩
    · exact disjoint_squareRightSide_squareTopSide.le_bot ⟨h1.2.1 hs₁, h ▸ h2.2.2.2 hs₂⟩
    · exact disjoint_squareLeftSide_squareBottomSide.le_bot ⟨h ▸ h2.1 hs₂, h1.2.2.1 hs₁⟩
    · exact disjoint_squareRightSide_squareBottomSide.le_bot ⟨h ▸ h2.2.1 hs₂, h1.2.2.1 hs₁⟩
    · exact disjoint_squareBottomSide_squareTopSide.le_bot ⟨h1.2.2.1 hs₁, h ▸ h2.2.2.2 hs₂⟩
    · exact disjoint_squareLeftSide_squareTopSide.le_bot ⟨h ▸ h2.1 hs₂, h1.2.2.2 hs₁⟩
    · exact disjoint_squareRightSide_squareTopSide.le_bot ⟨h ▸ h2.2.1 hs₂, h1.2.2.2 hs₁⟩
    · exact disjoint_squareBottomSide_squareTopSide.le_bot ⟨h ▸ h2.2.2.1 hs₂, h1.2.2.2 hs₁⟩
  subst hs_eq; have hi_eq : i₁ = i₂ := by
    apply injective_chebyshevUnitNode k; fin_cases s₁
    · simpa [squareCupChebyshevGrid_def, p₁_eq, p₂_eq] using congr_arg Complex.im h
    · simpa [squareCupChebyshevGrid_def, p₁_eq, p₂_eq] using congr_arg Complex.im h
    · simpa [squareCupChebyshevGrid_def, p₁_eq, p₂_eq] using congr_arg Complex.re h
    · simpa [squareCupChebyshevGrid_def, p₁_eq, p₂_eq] using congr_arg Complex.re h
  subst hi_eq; rfl

/-- Verification of the `4 * 20(n + 1)` Chebyshev sloshing grid (`n ≥ 1`). -/
theorem squareCupChebyshevGrid_rank_deficient (n : ℕ) (hn : 1 ≤ n) :
    let k := 20 * (n + 1); let z := squareCupChebyshevGrid k; let Q := confluentArnoldiQ z n 1
    (∀ j : Fin (4 * k), z j ∈ squareOpenSides) ∧ Function.Injective z ∧
      Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
        (confluentInitEucl (4 * k) 1) (n + 1)) = n + 1 ∧
      (squareCupWeightMatrix z * steklovValueMatrix Q).rank ≤ n + 1 ∧
      ¬ Function.Injective (squareCupWeightMatrix z * steklovValueMatrix Q).mulVec := by
  intro k z Q; have hk : 1 ≤ k := by omega
  have hinj := injective_squareCupChebyshevGrid hk
  have hdim : Module.finrank ℂ (Module.End.krylovSubspace (confluentKrylovOp z 1).toEuclideanLin
      (confluentInitEucl (4 * k) 1) (n + 1)) = n + 1 := by
    rw [confluentInitEucl_def]
    exact finrank_krylovSubspace_confluentKrylovOp_of_injective hinj (n := n) (ℓ := 1) (by omega)
  have hrank := rank_and_not_injective_squareCupWeightMatrix_confluentArnoldiQ hn hdim
  exact ⟨squareCupChebyshevGrid_mem_squareOpenSides hk, hinj, hdim, hrank.1, hrank.2⟩

/-- Repaired forward subspace reduction for the square-cup sloshing pencil. -/
theorem sloshing_subspace_reduction_forward {m r : ℕ} (Q_ν B_Q₀₀ : Matrix (Fin m) (Fin r) ℝ)
    (U_hat : Matrix (Fin m) (Fin r) ℝ) (β : Fin r → ℝ) (lam : ℝ)
    (h : Q_ν *ᵥ β = lam • (B_Q₀₀ *ᵥ β)) :
    (U_hatᵀ * Q_ν) *ᵥ β = lam • ((U_hatᵀ * B_Q₀₀) *ᵥ β) := by
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- Repaired bidirectional subspace reduction when `U_hatᵀ U_hat = 1` and `U_hat` captures
`Col(Q_ν) ⊔ Col(B Q_{00})`. -/
theorem sloshing_subspace_reduction_iff {m r : ℕ} (Q_ν B_Q₀₀ : Matrix (Fin m) (Fin r) ℝ)
    (U_hat : Matrix (Fin m) (Fin r) ℝ) (hU : U_hatᵀ * U_hat = 1)
    (hrange : LinearMap.range Q_ν.mulVecLin ⊔ LinearMap.range B_Q₀₀.mulVecLin ≤
      LinearMap.range U_hat.mulVecLin)
    (β : Fin r → ℝ) (lam : ℝ) :
    Q_ν *ᵥ β = lam • (B_Q₀₀ *ᵥ β) ↔
      (U_hatᵀ * Q_ν) *ᵥ β = lam • ((U_hatᵀ * B_Q₀₀) *ᵥ β) := by
  refine ⟨sloshing_subspace_reduction_forward Q_ν B_Q₀₀ U_hat β lam, fun hred ↦ ?_⟩
  set d := Q_ν *ᵥ β - lam • (B_Q₀₀ *ᵥ β)
  have hd_mem : d ∈ LinearMap.range U_hat.mulVecLin :=
    Submodule.sub_mem _ (hrange (Submodule.mem_sup_left ⟨β, rfl⟩))
      (Submodule.smul_mem _ lam (hrange (Submodule.mem_sup_right ⟨β, rfl⟩)))
  rcases hd_mem with ⟨y, hy⟩; have hy_mv : U_hat *ᵥ y = d := hy
  have hy0 : y = 0 := by
    have hUT : U_hatᵀ *ᵥ d = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hred, sub_self]
    calc y = 1 *ᵥ y := (Matrix.one_mulVec y).symm
      _ = (U_hatᵀ * U_hat) *ᵥ y := by rw [hU]
      _ = U_hatᵀ *ᵥ (U_hat *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hy_mv, hUT]
  have hd0 : d = 0 := by rw [← hy_mv, hy0, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hd0

private lemma one_lt_sloshingEigenvalue_one : 1 < sloshingEigenvalue 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have htanh1 : (3 / 5 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
      lt_div_iff₀ (by positivity)]
    have hinv : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ hexp_pos.ne'
    nlinarith [sq_nonneg (Real.exp 1 - 2)]
  have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have htanh_pi : (3 / 5 : ℝ) < Real.tanh Real.pi := by
    have hs : Real.tanh 1 < Real.tanh Real.pi := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        div_lt_div_iff₀ (Real.cosh_pos 1) (Real.cosh_pos Real.pi)]
      have hsub := Real.sinh_pos_iff.mpr (sub_pos.mpr hpi1); rw [Real.sinh_sub] at hsub; linarith
    linarith
  rw [sloshingEigenvalue_def, Nat.cast_one, one_mul]; nlinarith [Real.pi_gt_three]

/-- Counterexample to the omitted-`λ` reduced sloshing equation in Section 7. -/
theorem sloshing_omitted_lambda_counterexample :
    let z : Fin 4 → ℂ := ![Complex.I / 2, 1 + Complex.I / 2, 1 / 2, 1 / 4 + Complex.I]
    let Q : Matrix (Fin 2 × Fin 4) (Fin 2) ℂ := Matrix.of fun p k ↦
      if p.1 = 0 then if k = 0 then 1 else Complex.cos (Real.pi * z p.2)
      else if k = 0 then 0 else -(Real.pi : ℂ) * Complex.sin (Real.pi * z p.2)
    let ν₁ : Fin 4 → ℝ := fun j ↦ (squareCupNormal (z j)).re
    let ν₂ : Fin 4 → ℝ := fun j ↦ (squareCupNormal (z j)).im
    let B : Matrix (Fin 4) (Fin 4) ℝ := squareCupWeightMatrix z
    let Q₀₀ : Matrix (Fin 4) (Fin 3) ℝ := steklovValueMatrix Q
    let Q_ν : Matrix (Fin 4) (Fin 3) ℝ := steklovNormalMatrix Q ν₁ ν₂
    let lam : ℝ := sloshingEigenvalue 1
    let β : Fin 3 → ℝ := steklovBeta ![0, 1] ![0]
    let sNorm : ℝ := Real.sqrt ((Real.pi * Real.sinh (Real.pi / 2)) ^ 2 +
      (Real.pi * Real.sinh (Real.pi / 2)) ^ 2 + Real.pi ^ 2)
    let U_hat : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ match j with
        | 0 => if i = 3 then 1 else 0
        | 1 => match i with
          | 0 => (Real.pi * Real.sinh (Real.pi / 2)) / sNorm
          | 1 => (Real.pi * Real.sinh (Real.pi / 2)) / sNorm
          | 2 => Real.pi / sNorm | 3 => 0
        | 2 => match i with | 0 => 1 / Real.sqrt 2 | 1 => -(1 / Real.sqrt 2) | 2 => 0 | 3 => 0
    (∀ j : Fin 4, z j ∈ squareOpenSides) ∧ Function.Injective z ∧
      lam = Real.pi * Real.tanh Real.pi ∧ lam ≠ 1 ∧ U_hatᵀ * U_hat = 1 ∧
      LinearMap.range Q_ν.mulVecLin ⊔ LinearMap.range (B * Q₀₀).mulVecLin ≤
        LinearMap.range U_hat.mulVecLin ∧
      β ≠ 0 ∧ Q_ν *ᵥ β = lam • ((B * Q₀₀) *ᵥ β) ∧
      (U_hatᵀ * Q_ν) *ᵥ β = lam • ((U_hatᵀ * (B * Q₀₀)) *ᵥ β) ∧
      (U_hatᵀ * Q_ν) *ᵥ β ≠ (U_hatᵀ * (B * Q₀₀)) *ᵥ β := by
  intro z Q ν₁ ν₂ B Q₀₀ Q_ν lam β sNorm U_hat
  have hz0 : z 0 ∈ squareLeftSide := by simp [z, mem_squareLeftSide]; norm_num
  have hz1 : z 1 ∈ squareRightSide := by simp [z, mem_squareRightSide]; norm_num
  have hz2 : z 2 ∈ squareBottomSide := by simp [z, mem_squareBottomSide]; norm_num
  have hz3 : z 3 ∈ squareTopSide := by simp [z, mem_squareTopSide]; norm_num
  have hz_mem : ∀ j : Fin 4, z j ∈ squareOpenSides := fun j ↦ by
    fin_cases j
    · exact (mem_squareOpenSides _).2 (.inl hz0)
    · exact (mem_squareOpenSides _).2 (.inr (.inl hz1))
    · exact (mem_squareOpenSides _).2 (.inr (.inr (.inl hz2)))
    · exact (mem_squareOpenSides _).2 (.inr (.inr (.inr hz3)))
  have hz_inj : Function.Injective z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [z, Complex.ext_iff] at hij ⊢
  have hlam_eq : lam = Real.pi * Real.tanh Real.pi := by simp [lam]
  have hlam_ne : lam ≠ 1 := one_lt_sloshingEigenvalue_one.ne'
  have hsNorm_sq : sNorm ^ 2 = (Real.pi * Real.sinh (Real.pi / 2)) ^ 2 +
      (Real.pi * Real.sinh (Real.pi / 2)) ^ 2 + Real.pi ^ 2 := Real.sq_sqrt (by positivity)
  have hsNorm_pos : 0 < sNorm := Real.sqrt_pos.mpr (by positivity)
  have hUTU : U_hatᵀ * U_hat = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> fin_cases j <;>
      simp only [U_hat, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
    all_goals first
      | (norm_num; done)
      | (ring; done)
      | (have h1 :
            (Real.pi * Real.sinh (Real.pi / 2) / sNorm) *
              (Real.pi * Real.sinh (Real.pi / 2) / sNorm) +
              (Real.pi * Real.sinh (Real.pi / 2) / sNorm) *
                (Real.pi * Real.sinh (Real.pi / 2) / sNorm) +
              (Real.pi / sNorm) * (Real.pi / sNorm) + 0 * 0 =
              ((Real.pi * Real.sinh (Real.pi / 2)) ^ 2 +
                (Real.pi * Real.sinh (Real.pi / 2)) ^ 2 + Real.pi ^ 2) / sNorm ^ 2 := (by ring)
         rw [h1, ← hsNorm_sq]
         exact div_self (pow_ne_zero 2 hsNorm_pos.ne'))
      | (have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
            (-(1 / Real.sqrt 2)) * (-(1 / Real.sqrt 2)) + 0 * 0 + 0 * 0 =
            2 / (Real.sqrt 2) ^ 2 := (by ring)
         rw [h2, hsq2]; norm_num)
  have hmode := isSquareCupSloshingEigenpair_sloshingMode 1
  rw [isSquareCupSloshingEigenpair_iff] at hmode
  have hQ00_col1 : ∀ j : Fin 4, Q₀₀ j 1 = sloshingMode 1 (z j) := fun j ↦ by
    change steklovValueMatrix Q j ⟨(1 : Fin 2), by omega⟩ = _
    rw [steklovValueMatrix_apply_lt, confluentBlock_apply, sloshingMode_eq_re_cos]; simp [Q]
  have hQν_col1_eq : ∀ j : Fin 4,
      Q_ν j 1 = normalDeriv (sloshingMode 1) (squareCupNormal (z j)) (z j) := fun j ↦ by
    change steklovNormalMatrix Q ν₁ ν₂ j ⟨(1 : Fin 2), by omega⟩ = _
    rw [steklovNormalMatrix_apply_lt, confluentBlock_apply, normalDeriv_sloshingMode]
    have hq : Q (1, j) 1 = -(Real.pi : ℂ) * Complex.sin (Real.pi * z j) := by simp [Q]
    have hν : (ν₁ j : ℂ) + Complex.I * (ν₂ j : ℂ) = squareCupNormal (z j) := by
      simp [ν₁, ν₂, mul_comm Complex.I]
    rw [hq, ← hν]; simp [Complex.mul_re, Complex.mul_im]; ring
  have hQν_col0 : ∀ i : Fin 4, Q_ν i 0 = 0 := fun i ↦ by
    change steklovNormalMatrix Q ν₁ ν₂ i ⟨(0 : Fin 2), by omega⟩ = 0
    rw [steklovNormalMatrix_apply_lt]; simp [Q, confluentBlock_apply]
  have hQν_col1_012 : Q_ν 0 1 = 0 ∧ Q_ν 1 1 = 0 ∧ Q_ν 2 1 = 0 :=
    ⟨by rw [hQν_col1_eq 0, squareCupNormal_of_mem_left hz0]; exact hmode.2.2.1 _ hz0,
     by rw [hQν_col1_eq 1, squareCupNormal_of_mem_right hz1]; exact hmode.2.2.2.1 _ hz1,
     by rw [hQν_col1_eq 2, squareCupNormal_of_mem_bottom hz2]; exact hmode.2.2.2.2.1 _ hz2⟩
  have hQν_col2_012 : Q_ν 0 2 = Real.pi * Real.sinh (Real.pi / 2) ∧
      Q_ν 1 2 = Real.pi * Real.sinh (Real.pi / 2) ∧ Q_ν 2 2 = Real.pi := by
    change steklovNormalMatrix Q ν₁ ν₂ 0 ⟨1 + 1 + (0 : Fin 1), by omega⟩ = _ ∧
      steklovNormalMatrix Q ν₁ ν₂ 1 ⟨1 + 1 + (0 : Fin 1), by omega⟩ = _ ∧
      steklovNormalMatrix Q ν₁ ν₂ 2 ⟨1 + 1 + (0 : Fin 1), by omega⟩ = _
    simp only [steklovNormalMatrix_apply_ge, confluentBlock_apply, Fin.succ_zero_eq_one,
      ν₁, ν₂, squareCupNormal_of_mem_left hz0, squareCupNormal_of_mem_right hz1,
      squareCupNormal_of_mem_bottom hz2]
    have hq0 : Q (1, 0) 1 = -Complex.I * ((Real.pi * Real.sinh (Real.pi / 2) : ℝ) : ℂ) := by
      simp only [Q, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [show (Real.pi : ℂ) * z 0 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        simp [z]; ring, Complex.sin_mul_I, ← Complex.ofReal_sinh]; push_cast; ring
    have hq1 : Q (1, 1) 1 = Complex.I * ((Real.pi * Real.sinh (Real.pi / 2) : ℝ) : ℂ) := by
      simp only [Q, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [show (Real.pi : ℂ) * z 1 = (Real.pi : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        simp [z]; ring, Complex.sin_add, Complex.sin_pi, Complex.cos_pi,
        Complex.sin_mul_I, ← Complex.ofReal_sinh]; push_cast; ring
    have hq2 : Q (1, 2) 1 = -(Real.pi : ℂ) := by
      simp only [Q, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [show (Real.pi : ℂ) * z 2 = ((Real.pi / 2 : ℝ) : ℂ) by simp [z]; ring,
        ← Complex.ofReal_sin, Real.sin_pi_div_two]; push_cast; ring
    refine ⟨by rw [hq0]; simp [-Complex.ofReal_sinh], by rw [hq1]; simp [-Complex.ofReal_sinh],
      by rw [hq2]; simp⟩
  have hBQ_012 : ∀ (i : Fin 4), i ≠ 3 → ∀ k : Fin 3, (B * Q₀₀) i k = 0 := fun i hi3 k ↦ by
    change (squareCupWeightMatrix z * Q₀₀) i k = 0
    rw [squareCupWeightMatrix_def, Matrix.diagonal_mul]; fin_cases i
    · simp [squareCupBoundaryWeight_of_mem_left hz0]
    · simp [squareCupBoundaryWeight_of_mem_right hz1]
    · simp [squareCupBoundaryWeight_of_mem_bottom hz2]
    · exact absurd rfl hi3
  have hrange : LinearMap.range Q_ν.mulVecLin ⊔ LinearMap.range (B * Q₀₀).mulVecLin ≤
      LinearMap.range U_hat.mulVecLin := by
    refine sup_le ?_ ?_
    · rw [Matrix.range_mulVecLin, Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
      · exact ⟨0, by ext i; simp [hQν_col0 i]⟩
      · refine ⟨![Q_ν 3 1, 0, 0], by
          ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          fin_cases i <;> simp [U_hat, hQν_col1_012.1, hQν_col1_012.2.1, hQν_col1_012.2.2]⟩
      · refine ⟨![Q_ν 3 2, sNorm, 0], by
          ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          fin_cases i <;> simp [U_hat, hQν_col2_012.1, hQν_col2_012.2.1, hQν_col2_012.2.2,
            div_mul_cancel₀ _ hsNorm_pos.ne']⟩
    · rw [Matrix.range_mulVecLin, Submodule.span_le]; rintro _ ⟨k, rfl⟩
      refine ⟨![(B * Q₀₀) 3 k, 0, 0], by
        ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        fin_cases i <;> simp [U_hat, hBQ_012 0 (by decide) k, hBQ_012 1 (by decide) k,
          hBQ_012 2 (by decide) k]⟩
  have hβ_ne : β ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun ((steklovBeta_eq_zero_iff ![0, 1] ![0]).mp h0).1 1; simp at h1
  have hβ_col1 : ∀ (M : Matrix (Fin 4) (Fin 3) ℝ) (i : Fin 4), (M *ᵥ β) i = M i 1 := fun M i ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hβ0 : β 0 = 0 := by
      change steklovBeta (![0, 1] : Fin 2 → ℝ) (![0] : Fin 1 → ℝ) ⟨(0 : Fin 2), by omega⟩ = 0
      rw [steklovBeta_apply_lt]; simp
    have hβ1 : β 1 = 1 := by
      change steklovBeta (![0, 1] : Fin 2 → ℝ) (![0] : Fin 1 → ℝ) ⟨(1 : Fin 2), by omega⟩ = 1
      rw [steklovBeta_apply_lt]; simp
    have hβ2 : β 2 = 0 := by
      change steklovBeta (![0, 1] : Fin 2 → ℝ) (![0] : Fin 1 → ℝ)
        ⟨1 + 1 + (0 : Fin 1), by omega⟩ = 0
      rw [steklovBeta_apply_ge]; simp
    simp [hβ0, hβ1, hβ2]
  have hsol : Q_ν *ᵥ β = lam • ((B * Q₀₀) *ᵥ β) := by
    ext j; rw [Pi.smul_apply, smul_eq_mul, hβ_col1 Q_ν j, hβ_col1 (B * Q₀₀) j]
    change Q_ν j 1 = lam * ((squareCupWeightMatrix z * Q₀₀) j 1)
    rw [squareCupWeightMatrix_def, Matrix.diagonal_mul, hQν_col1_eq j, hQ00_col1 j]
    match j with
    | 0 => rw [squareCupBoundaryWeight_of_mem_left hz0, squareCupNormal_of_mem_left hz0,
        hmode.2.2.1 _ hz0, zero_mul, mul_zero]
    | 1 => rw [squareCupBoundaryWeight_of_mem_right hz1, squareCupNormal_of_mem_right hz1,
        hmode.2.2.2.1 _ hz1, zero_mul, mul_zero]
    | 2 => rw [squareCupBoundaryWeight_of_mem_bottom hz2, squareCupNormal_of_mem_bottom hz2,
        hmode.2.2.2.2.1 _ hz2, zero_mul, mul_zero]
    | 3 => rw [squareCupBoundaryWeight_of_mem_top hz3, squareCupNormal_of_mem_top hz3,
        hmode.2.2.2.2.2 _ hz3, one_mul]
  have hred := sloshing_subspace_reduction_forward Q_ν (B * Q₀₀) U_hat β lam hsol
  have htop_nz : ((U_hatᵀ * (B * Q₀₀)) *ᵥ β) 0 ≠ 0 := by
    rw [← Matrix.mulVec_mulVec (M := U_hatᵀ), show (B * Q₀₀) *ᵥ β = fun i ↦ (B * Q₀₀) i 1 from
      funext (hβ_col1 (B * Q₀₀)), Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have htop_row : (B * Q₀₀) 3 1 = sloshingMode 1 (z 3) := by
      change (squareCupWeightMatrix z * Q₀₀) 3 1 = _
      rw [squareCupWeightMatrix_def, Matrix.diagonal_mul, squareCupBoundaryWeight_of_mem_top hz3,
        one_mul, hQ00_col1 3]
    have hU0 : ∀ i : Fin 4, U_hatᵀ 0 i = if i = 3 then 1 else 0 := fun i ↦ by simp [U_hat]
    have hz3_val : z 3 = 1 / 4 + Complex.I := rfl
    have hz3_re : (1 / 4 + Complex.I : ℂ).re = 1 / 4 := by simp
    have hz3_im : (1 / 4 + Complex.I : ℂ).im = 1 := by simp
    have h03 : ¬ ((0 : Fin 4) = 3) := by decide
    have h13 : ¬ ((1 : Fin 4) = 3) := by decide
    have h23 : ¬ ((2 : Fin 4) = 3) := by decide
    simp only [hU0, Fin.isValue, ↓reduceIte, htop_row, sloshingMode_def, hz3_val, h03, h13, h23,
      zero_mul, zero_add, hz3_re, hz3_im, Nat.cast_one, one_mul, mul_one]
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    exact (mul_pos (by positivity) (Real.cosh_pos _)).ne'
  have hneq : (U_hatᵀ * Q_ν) *ᵥ β ≠ (U_hatᵀ * (B * Q₀₀)) *ᵥ β := fun heq ↦ by
    have h0 := congr_fun (hred.symm.trans heq) 0; simp only [Pi.smul_apply, smul_eq_mul] at h0
    exact hlam_ne (mul_right_cancel₀ htop_nz (by linarith))
  exact ⟨hz_mem, hz_inj, hlam_eq, hlam_ne, hUTU, hrange, hβ_ne, hsol, hred, hneq⟩

end Papers.arxiv_2207_01852
