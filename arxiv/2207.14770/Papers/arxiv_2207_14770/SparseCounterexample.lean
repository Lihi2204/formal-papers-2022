module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaap Eising and Jorge Cortés, "Informativity for centralized design of distributed controllers
for networked systems", arXiv:2207.14770v1 (2022-07-29), https://arxiv.org/abs/2207.14770.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_14770.SparseControl

import Mathlib.Analysis.Matrix.Normed

/-!
# Counterexample to Global Optimality of Reweighted Optimization Fixed Points

Constructs a concrete `2 × 2` discrete-time system (`k = 2, ℓ = 2`, `p = q = (1, 1)`) demonstrating
both:

1. Under the canonical `β = 1` scale-normalized Algorithm 1 (`IsNormalizedReweightedUpdateStep`),
   there exists a nonzero fixed point `(L*, P*)` (`L* ≠ 0`) whose feedback gain `L* (P*)⁻¹` is
   diagonal with `blockCard = 2`, whereas the global minimum block cardinality in
   `\eqref{eq:min prob}` is `minBlockCardQuadStab = 1` (`thm_alg_normalized_counterexample`),
   refuting the unconditional second assertion of Theorem 5.3 in Eising and
   Cortés (`arXiv:2207.14770v1`, 2022-07-29).
2. Under the unnormalized cone (`feasibleStabLMIPairs`, `IsReweightedUpdateStep`), because `0` is
   not quadratically stabilizing for the same system, Algorithm 1 has no update steps and no fixed
   points (`thm_alg_unnormalized_illposed_fin_two`); conversely, when `0` stabilizes `Σ` (`A_s = 0`,
   `Q = (1/4) I₂`), `(0, 2 I₂)` is an actual fixed point
   (`thm_alg_unnormalized_zero_witness_fin_two`).

## Main declarations

- `Papers.arxiv_2207_14770.CexIdx`
- `Papers.arxiv_2207_14770.thm_alg_normalized_counterexample`
- `Papers.arxiv_2207_14770.not_thm_alg_normalized_global_min`
- `Papers.arxiv_2207_14770.thm_alg_unnormalized_illposed_fin_two`
- `Papers.arxiv_2207_14770.thm_alg_unnormalized_zero_witness_fin_two`

## Source correspondence

Counterexample and ill-posedness analysis for Theorem 5.3 (, Section 5,
) of `arXiv:2207.14770v1` (`2022-07-29`).

## Formalization notes

For the concrete `2 × 2` system `A_s = [[109/96, 0], [49/48, -43/36]]`,
`B = networkInputMatrix (fun _ ↦ 1) = I₂`, `Q = [[8081/230400, -11/512], [-11/512, 2489/57600]]`,
`Φ = noiseMatrix Q 0 (-I₂)`, and exact contiguous trajectory `x(0) = [1, 0]`, `x(1) = [0, 1]`,
`x(2) = [0, -43/36]`, `u(0) = [-109/96, -1/48]`, `u(1) = [0, 0]`, `w = 0`:
- `K_opt = [[0, -4/3], [0, 0]]` certifies `minBlockCardQuadStab = 1`.
- Under the `β = 1` normalized update step `IsNormalizedReweightedUpdateStep`, `(L*, P*)` with
  `P* = [[3825/1984, 225/248], [225/248, 225/62]]` and `L* = [[-1275/992, -75/124], [25/32, 25/8]]`
  is a fixed point (`K* = L* (P*)⁻¹ = diag(-2/3, 31/36)`, `blockCard K* = 2 ≠ 1`), certified via an
  exact rank-4 factorization of `stabLMI` and the exact rational dual pairing
  `0 ≤ (32/25) ζ₁ᵀ M' ζ₁ + (27/50) ζ₂ᵀ M' ζ₂ = -(3/2) d₀ + (36/31) d₁ - 2`.
- Under the unnormalized cone `feasibleStabLMIPairs`, `0 ∉ feasibleQuadStabGains`, so no
  `IsReweightedUpdateStep` exists from any feasible iterate.

See `Papers/arxiv_2207_14770/README.md` (`## Formalization Notes`).
-/

public section

open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius ENNReal

namespace Papers.arxiv_2207_14770

/-- Index type `(_ : Fin 2) × Fin 1` for the two-agent counterexample system. -/
abbrev CexIdx := (_ : Fin 2) × Fin 1

private def cexFourEquiv : CexIdx ⊕ CexIdx ≃ Fin 4 where
  toFun
    | Sum.inl r => ⟨r.1.1, by omega⟩
    | Sum.inr r => ⟨r.1.1 + 2, by omega⟩
  invFun k :=
    if h : k.1 < 2 then Sum.inl ⟨⟨k.1, h⟩, 0⟩
    else Sum.inr ⟨⟨k.1 - 2, by omega⟩, 0⟩
  left_inv x := by
    rcases x with ⟨⟨i, hi⟩, z⟩ | ⟨⟨i, hi⟩, z⟩ <;>
      have hz : z = 0 := Subsingleton.elim z 0 <;> subst hz
    · have h2 : i < 2 := hi
      simp [h2]
    · have h2 : ¬ (i + 2 < 2) := by omega
      simp [h2]
  right_inv k := by
    rcases k with ⟨k, hk⟩
    by_cases h2 : k < 2
    · simp [h2]
    · simp [h2]; omega

private def cexSixEquiv : (CexIdx ⊕ CexIdx) ⊕ CexIdx ≃ Fin 6 where
  toFun
    | Sum.inl (Sum.inl r) => ⟨r.1.1, by omega⟩
    | Sum.inl (Sum.inr r) => ⟨r.1.1 + 2, by omega⟩
    | Sum.inr r => ⟨r.1.1 + 4, by omega⟩
  invFun k :=
    if h2 : k.1 < 2 then Sum.inl (Sum.inl ⟨⟨k.1, h2⟩, 0⟩)
    else if h4 : k.1 < 4 then Sum.inl (Sum.inr ⟨⟨k.1 - 2, by omega⟩, 0⟩)
    else Sum.inr ⟨⟨k.1 - 4, by omega⟩, 0⟩
  left_inv x := by
    rcases x with (⟨⟨i, hi⟩, z⟩ | ⟨⟨i, hi⟩, z⟩) | ⟨⟨i, hi⟩, z⟩ <;>
      have hz : z = 0 := Subsingleton.elim z 0 <;> subst hz
    · simp [hi]
    · have h2 : ¬ (i + 2 < 2) := by omega
      have h4 : i + 2 < 4 := by omega
      simp [h2, h4]
    · have h2 : ¬ (i + 4 < 2) := by omega
      have h4 : ¬ (i + 4 < 4) := by omega
      simp [h2, h4]
  right_inv k := by
    rcases k with ⟨k, hk⟩
    by_cases h2 : k < 2
    · simp [h2]
    · by_cases h4 : k < 4
      · simp [h2, h4]; omega
      · simp [h2, h4]; omega

private lemma posDef_two_by_two_of_det_pos
    {M : Matrix CexIdx CexIdx ℝ} (hSym : M.IsSymm)
    (h00 : 0 < M ⟨0, 0⟩ ⟨0, 0⟩)
    (hdet : 0 < M ⟨0, 0⟩ ⟨0, 0⟩ * M ⟨1, 0⟩ ⟨1, 0⟩ - M ⟨0, 0⟩ ⟨1, 0⟩ ^ 2) :
    M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSym) fun x hx ↦ ?_
  rw [star_trivial]
  let a : ℝ := M ⟨0, 0⟩ ⟨0, 0⟩
  let b : ℝ := M ⟨0, 0⟩ ⟨1, 0⟩
  let c : ℝ := M ⟨1, 0⟩ ⟨1, 0⟩
  let x₀ : ℝ := x ⟨0, 0⟩
  let x₁ : ℝ := x ⟨1, 0⟩
  have hba : M ⟨1, 0⟩ ⟨0, 0⟩ = b := (hSym.apply ⟨1, 0⟩ ⟨0, 0⟩).symm
  have hquad : x ⬝ᵥ M *ᵥ x = a * x₀ ^ 2 + 2 * b * x₀ * x₁ + c * x₁ ^ 2 := by
    simp only [dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one]
    change x₀ * (M ⟨0, 0⟩ ⟨0, 0⟩ * x₀ + M ⟨0, 0⟩ ⟨1, 0⟩ * x₁) +
      x₁ * (M ⟨1, 0⟩ ⟨0, 0⟩ * x₀ + M ⟨1, 0⟩ ⟨1, 0⟩ * x₁) = _
    rw [hba]
    ring
  rw [hquad]
  by_cases hx1 : x₁ = 0
  · have hx0 : x₀ ≠ 0 := by
      intro h0
      apply hx
      ext ⟨i, z⟩
      have hz : z = 0 := Subsingleton.elim z 0
      subst hz
      fin_cases i
      · exact h0
      · exact hx1
    rw [hx1]
    nlinarith [sq_pos_of_ne_zero hx0]
  · have hmul : a * (a * x₀ ^ 2 + 2 * b * x₀ * x₁ + c * x₁ ^ 2) =
        (a * x₀ + b * x₁) ^ 2 + (a * c - b ^ 2) * x₁ ^ 2 := by ring
    have hpos : 0 < a * (a * x₀ ^ 2 + 2 * b * x₀ * x₁ + c * x₁ ^ 2) := by
      rw [hmul]
      have hx1_sq : 0 < x₁ ^ 2 := sq_pos_of_ne_zero hx1
      have hterm1 : 0 ≤ (a * x₀ + b * x₁) ^ 2 := sq_nonneg _
      have hterm2 : 0 < (a * c - b ^ 2) * x₁ ^ 2 := mul_pos hdet hx1_sq
      linarith
    exact (mul_pos_iff_of_pos_left h00).mp hpos

private lemma posSemidef_of_rat_congruence
    {r : ℕ} (M : Matrix ((CexIdx ⊕ CexIdx) ⊕ CexIdx) ((CexIdx ⊕ CexIdx) ⊕ CexIdx) ℝ)
    (MQ : Fin 6 → Fin 6 → ℚ)
    (CQ : Fin r → Fin 6 → ℚ)
    (dQ : Fin r → ℚ)
    (hMQ : ∀ a b : (CexIdx ⊕ CexIdx) ⊕ CexIdx,
      M a b = (MQ (cexSixEquiv a) (cexSixEquiv b) : ℝ))
    (hd : ∀ k : Fin r, 0 ≤ dQ k)
    (heq : ∀ i j : Fin 6, (∑ k : Fin r, CQ k i * dQ k * CQ k j) = MQ i j) :
    M.PosSemidef := by
  let C : Matrix (Fin r) ((CexIdx ⊕ CexIdx) ⊕ CexIdx) ℝ :=
    Matrix.of fun k a ↦ (CQ k (cexSixEquiv a) : ℝ)
  let d : Fin r → ℝ := fun k ↦ (dQ k : ℝ)
  have hdiag : (Matrix.diagonal d).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k ↦ Rat.cast_nonneg.mpr (hd k)
  have hC : (Cᵀ * Matrix.diagonal d * C).PosSemidef := by
    have h := hdiag.conjTranspose_mul_mul_same C
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hC_eq : Cᵀ * Matrix.diagonal d * C = M := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [transpose_apply, Matrix.mul_apply, diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hMQ a b, ← heq (cexSixEquiv a) (cexSixEquiv b), Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [C, d, Matrix.of_apply, Rat.cast_mul, mul_assoc]
  rwa [← hC_eq]

private lemma norm_sigmaBlock_one_by_one (M : Matrix CexIdx CexIdx ℝ) (i j : Fin 2) :
    ‖sigmaBlock M i j‖ = |M ⟨i, 0⟩ ⟨j, 0⟩| := by
  rw [Matrix.frobenius_norm_def]
  simp only [Fin.sum_univ_one, sigmaBlock_apply, Real.norm_eq_abs, ← Real.sqrt_eq_rpow]
  norm_cast
  rw [Real.sqrt_sq_eq_abs, abs_abs]

private lemma cex_matrix_ext {α : Type*} {M₁ M₂ : Matrix CexIdx CexIdx α}
    (h : ∀ i j : Fin 2, M₁ ⟨i, 0⟩ ⟨j, 0⟩ = M₂ ⟨i, 0⟩ ⟨j, 0⟩) : M₁ = M₂ := by
  ext ⟨i, zi⟩ ⟨j, zj⟩
  have hzi : zi = 0 := Subsingleton.elim zi 0
  have hzj : zj = 0 := Subsingleton.elim zj 0
  subst hzi hzj
  exact h i j

private lemma cex_isSymm_of {M : Matrix CexIdx CexIdx ℝ}
    (h : ∀ i j : Fin 2, M ⟨j, 0⟩ ⟨i, 0⟩ = M ⟨i, 0⟩ ⟨j, 0⟩) : M.IsSymm :=
  cex_matrix_ext h

private lemma cexB_eq_one :
    networkInputMatrix (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  refine cex_matrix_ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [networkInputMatrix_apply_eq]
  · simp [networkInputMatrix_apply_ne, hij]

private noncomputable def cexAs : Matrix CexIdx CexIdx ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 0 then (if c.1 = 0 then (109 / 96 : ℝ) else 0)
    else (if c.1 = 0 then (49 / 48 : ℝ) else (-43 / 36 : ℝ))

private noncomputable def cexQ : Matrix CexIdx CexIdx ℝ :=
  Matrix.of fun r c ↦
    if r.1 = c.1 then (if r.1 = 0 then (8081 / 230400 : ℝ) else (2489 / 57600 : ℝ))
    else (-11 / 512 : ℝ)

private noncomputable def cexX : Fin 3 → CexIdx → ℝ :=
  fun t r ↦ match t with
    | 0 => if r.1 = 0 then 1 else 0
    | 1 => if r.1 = 0 then 0 else 1
    | 2 => if r.1 = 0 then 0 else -43 / 36

private noncomputable def cexU : Fin 2 → CexIdx → ℝ :=
  fun t r ↦ match t with
    | 0 => if r.1 = 0 then -109 / 96 else -1 / 48
    | 1 => 0

private def cexW : Fin 2 → CexIdx → ℝ := 0

private noncomputable def cexPhi : Matrix (CexIdx ⊕ Fin 2) (CexIdx ⊕ Fin 2) ℝ :=
  noiseMatrix cexQ 0 (-1)

private noncomputable def cexN : Matrix (CexIdx ⊕ CexIdx) (CexIdx ⊕ CexIdx) ℝ :=
  dataInfoMatrix cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU)

private def cexNQ : Fin 4 → Fin 4 → ℚ :=
  ![![-18059 / 14400, -85 / 72, 109 / 96, 0],
    ![-85 / 72, -78589 / 32400, 49 / 48, -43 / 36],
    ![109 / 96, 49 / 48, -1, 0],
    ![0, -43 / 36, 0, -1]]

private def cexMOptQ : Fin 6 → Fin 6 → ℚ :=
  ![![588157 / 14400, 2603 / 72, -2507 / 96, 0, -12, -44 / 3],
    ![2603 / 72, 2131547 / 32400, -1127 / 48, 989 / 36, 0, 0],
    ![-2507 / 96, -1127 / 48, 23, 0, 13, 9],
    ![0, 989 / 36, 0, 23, 9, 11],
    ![-12, 0, 13, 9, 13, 9],
    ![-44 / 3, 0, 9, 11, 9, 11]]

private def cexLOptFacQ : Fin 6 → Fin 6 → ℚ :=
  ![![1, 520600 / 588157, -376050 / 588157, 0, -172800 / 588157, -211200 / 588157],
    ![0, 1, -6939566325 / 643879478879, 523518545700 / 643879478879,
      202409280000 / 643879478879, 247389120000 / 643879478879],
    ![0, 0, 1, 33155705775 / 705377404516,
      3504015453227 / 4055920075967, -152928633889 / 4055920075967],
    ![0, 0, 0, 1, 101632974092 / 610636760349, 1286278130804 / 1831910281047],
    ![0, 0, 0, 0, 1, 451411961333 / 864597944337],
    ![0, 0, 0, 0, 0, 1]]

private def cexDOptQ : Fin 6 → ℚ :=
  ![588157 / 14400, 643879478879 / 19056286800, 4055920075967 / 643879478879,
    1831910281047 / 2821509618064, 288199314779 / 203545586783,
    605563715834 / 19885752719751]

private def cexMStarQ : Fin 6 → Fin 6 → ℚ :=
  ![![4975 / 496, 1175 / 124, -8175 / 992, 0, -1275 / 992, -75 / 124],
    ![1175 / 124, 90325 / 4464, -3675 / 496, 1075 / 124, 25 / 32, 25 / 8],
    ![-8175 / 992, -3675 / 496, 225 / 31, 0, 3825 / 1984, 225 / 248],
    ![0, 1075 / 124, 0, 225 / 31, 225 / 248, 225 / 62],
    ![-1275 / 992, 25 / 32, 3825 / 1984, 225 / 248, 3825 / 1984, 225 / 248],
    ![-75 / 124, 25 / 8, 225 / 248, 225 / 62, 225 / 248, 225 / 62]]

private def cexCStarQ : Fin 4 → Fin 6 → ℚ :=
  ![![-109 / 96, -49 / 48, 1, 0, 17 / 64, 1 / 8],
    ![0, 43 / 36, 0, 1, 1 / 8, 1 / 2],
    ![34 / 49, 188 / 147, 0, 0, 1, 8 / 49],
    ![1 / 6, -1 / 3, 0, 0, 0, 1]]

private def cexDStarQ : Fin 4 → ℚ :=
  ![225 / 31, 225 / 31, 165375 / 126976, 10125 / 6076]

private noncomputable def cexKOpt : Matrix CexIdx CexIdx ℝ :=
  Matrix.of fun r c ↦ if r.1 = 0 ∧ c.1 = 1 then (-4 / 3 : ℝ) else 0

private noncomputable def cexPOpt : Matrix CexIdx CexIdx ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 0 then (if c.1 = 0 then (13 : ℝ) else 9)
    else (if c.1 = 0 then (9 : ℝ) else 11)

private noncomputable def cexLOpt : Matrix CexIdx CexIdx ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 0 then (if c.1 = 0 then (-12 : ℝ) else (-44 / 3 : ℝ)) else 0

private noncomputable def cexKStar : Matrix CexIdx CexIdx ℝ :=
  Matrix.of fun r c ↦
    if r.1 = c.1 then (if r.1 = 0 then (-2 / 3 : ℝ) else (31 / 36 : ℝ)) else 0

private noncomputable def cexPStar : Matrix CexIdx CexIdx ℝ :=
  Matrix.of fun r c ↦
    if r.1 = c.1 then (if r.1 = 0 then (3825 / 1984 : ℝ) else (225 / 62 : ℝ))
    else (225 / 248 : ℝ)

private noncomputable def cexLStar : Matrix CexIdx CexIdx ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 0 then (if c.1 = 0 then (-1275 / 992 : ℝ) else (-75 / 124 : ℝ))
    else (if c.1 = 0 then (25 / 32 : ℝ) else (25 / 8 : ℝ))

private def cexZeta1Q : (CexIdx ⊕ CexIdx) ⊕ CexIdx → ℚ
  | Sum.inl (Sum.inl ⟨⟨0, _⟩, _⟩) => 1
  | Sum.inl (Sum.inl ⟨⟨1, _⟩, _⟩) => -3 / 8
  | Sum.inl (Sum.inr ⟨⟨0, _⟩, _⟩) => 5 / 6
  | Sum.inl (Sum.inr ⟨⟨1, _⟩, _⟩) => 59 / 96
  | Sum.inr ⟨⟨0, _⟩, _⟩ => -1 / 6
  | Sum.inr ⟨⟨1, _⟩, _⟩ => -7 / 24

private def cexZeta2Q : (CexIdx ⊕ CexIdx) ⊕ CexIdx → ℚ
  | Sum.inl (Sum.inl ⟨⟨0, _⟩, _⟩) => 0
  | Sum.inl (Sum.inl ⟨⟨1, _⟩, _⟩) => 1
  | Sum.inl (Sum.inr ⟨⟨0, _⟩, _⟩) => 4 / 3
  | Sum.inl (Sum.inr ⟨⟨1, _⟩, _⟩) => -43 / 36
  | Sum.inr ⟨⟨0, _⟩, _⟩ => -4 / 3
  | Sum.inr ⟨⟨1, _⟩, _⟩ => 1 / 3

private lemma cexPhi_isSymm : cexPhi.IsSymm := by
  refine (noiseMatrix_isSymm_iff).mpr ⟨cex_isSymm_of fun i j ↦ ?_, isSymm_one.neg⟩
  fin_cases i <;> fin_cases j <;> simp [cexQ]

private lemma cexPhi_toBlocks₂₂_posDef : (-cexPhi.toBlocks₂₂).PosDef := by
  rw [cexPhi, noiseMatrix_toBlocks₂₂, neg_neg]
  exact PosDef.one

private lemma cexQ_posDef : cexQ.PosDef := by
  refine posDef_two_by_two_of_det_pos (cex_isSymm_of fun i j ↦ ?_) ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [cexQ]
  · simp [cexQ]
  · simp [cexQ]; norm_num

private lemma cexX_step :
    ∀ t : Fin 2, cexX t.succ = cexAs *ᵥ cexX t.castSucc + 1 *ᵥ cexU t + cexW t := by
  intro t
  ext ⟨i, z⟩
  have hz : z = 0 := Subsingleton.elim z 0
  subst hz
  fin_cases t <;> fin_cases i <;>
    simp [cexX, cexAs, cexU, cexW, mulVec, dotProduct, Fintype.sum_sigma,
      Fin.sum_univ_two] <;> norm_num

private lemma cexW_satisfiesNoiseModel :
    satisfiesNoiseModel cexPhi (noiseMinus cexW) := by
  dsimp [cexPhi]
  rw [← satisfiesNoiseModel_energyBound_iff, Matrix.le_iff]
  have hW : noiseMinus cexW = 0 := by ext; simp [cexW]
  rw [hW, Matrix.zero_mul, sub_zero]
  exact cexQ_posDef.posSemidef

private lemma cexAs_mem_consistentMatrices :
    cexAs ∈ consistentMatrices cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) :=
  mem_consistentMatrices_of_traj cexAs 1 cexX cexU cexW cexX_step cexW_satisfiesNoiseModel

private lemma cexAs_not_isSchurStable : ¬ cexAs.IsSchurStable := by
  intro hstab
  have hpow : ∀ t : ℕ,
      (cexAs ^ t) ⟨0, 0⟩ ⟨0, 0⟩ = (109 / 96 : ℝ) ^ t ∧
      (cexAs ^ t) ⟨0, 0⟩ ⟨1, 0⟩ = 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨ih0, ih1⟩ := ih
      rw [pow_succ]
      constructor
      · simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one]
        have h00 : cexAs ⟨0, 0⟩ ⟨0, 0⟩ = 109 / 96 := by simp [cexAs]
        have h10 : cexAs ⟨1, 0⟩ ⟨0, 0⟩ = 49 / 48 := by simp [cexAs]
        rw [ih0, ih1, h00, h10]
        ring
      · simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one]
        have h01 : cexAs ⟨0, 0⟩ ⟨1, 0⟩ = 0 := by simp [cexAs]
        rw [ih1, h01]
        ring
  have hlim : Filter.Tendsto (fun t : ℕ ↦ (cexAs ^ t) ⟨0, 0⟩ ⟨0, 0⟩) Filter.atTop (nhds 0) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSchurStable_iff.mp hstab) ⟨0, 0⟩) ⟨0, 0⟩
  have hlim' : Filter.Tendsto (fun t : ℕ ↦ (109 / 96 : ℝ) ^ t) Filter.atTop (nhds 0) :=
    hlim.congr fun t ↦ (hpow t).1
  have hge1 : ∀ t : ℕ, (1 : ℝ) ≤ (109 / 96 : ℝ) ^ t := fun t ↦ one_le_pow₀ (by norm_num)
  have h1le0 := ge_of_tendsto hlim' (Filter.Eventually.of_forall hge1)
  norm_num at h1le0

private lemma cexXm_mul_transpose :
    trajMinus cexX * (trajMinus cexX)ᵀ = 1 := by
  refine cex_matrix_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, cexX]

private lemma cexXpU_mul_Xm_transpose :
    (trajPlus cexX - inputMinus cexU) * (trajMinus cexX)ᵀ = cexAs := by
  refine cex_matrix_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, cexX, cexU, cexAs] <;> norm_num

private lemma cexXpU_mul_transpose :
    (trajPlus cexX - inputMinus cexU) * (trajPlus cexX - inputMinus cexU)ᵀ = cexAs * cexAsᵀ := by
  refine cex_matrix_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, cexX, cexU, cexAs] <;> norm_num

private lemma cexN_entry (a b : CexIdx ⊕ CexIdx) :
    cexN a b = (cexNQ (cexFourEquiv a) (cexFourEquiv b) : ℝ) := by
  have hN_eq : cexN =
      fromBlocks (cexQ - cexAs * cexAsᵀ) cexAs cexAsᵀ (-1) := by
    rw [cexN, dataInfoMatrix_def]
    dsimp [cexPhi]
    rw [noiseMatrix_def, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, transpose_zero]
    rw [cexXpU_mul_transpose, cexXpU_mul_Xm_transpose, cexXm_mul_transpose]
    have hXmXpU :
        trajMinus cexX * (trajPlus cexX - inputMinus cexU)ᵀ = cexAsᵀ := by
      rw [← transpose_transpose (trajMinus cexX), ← transpose_mul, cexXpU_mul_Xm_transpose]
    rw [hXmXpU]
    rfl
  rw [hN_eq]
  rcases a with ⟨ia, za⟩ | ⟨ia, za⟩ <;> rcases b with ⟨ib, zb⟩ | ⟨ib, zb⟩ <;>
    have hza : za = 0 := Subsingleton.elim za 0 <;>
    have hzb : zb = 0 := Subsingleton.elim zb 0 <;>
    subst hza hzb <;>
    fin_cases ia <;> fin_cases ib <;>
    simp [cexFourEquiv, cexNQ, cexQ, cexAs, Matrix.mul_apply, Fintype.sum_sigma,
      Fin.sum_univ_two, Function.swap] <;>
    norm_num

private lemma cexPOpt_posDef : cexPOpt.PosDef := by
  refine posDef_two_by_two_of_det_pos (cex_isSymm_of fun i j ↦ ?_) ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [cexPOpt]
  · simp [cexPOpt]
  · simp [cexPOpt]; norm_num

private lemma cexLOpt_eq : cexLOpt = cexKOpt * cexPOpt := by
  refine cex_matrix_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [cexLOpt, cexKOpt, cexPOpt, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;>
    norm_num

private lemma cexMOpt_entry (a b : (CexIdx ⊕ CexIdx) ⊕ CexIdx) :
    stabLMI cexN 1 cexPOpt cexLOpt 23 1 a b =
      (cexMOptQ (cexSixEquiv a) (cexSixEquiv b) : ℝ) := by
  rw [stabLMI_def]
  rcases a with (⟨ia, za⟩ | ⟨ia, za⟩) | ⟨ia, za⟩ <;>
    rcases b with (⟨ib, zb⟩ | ⟨ib, zb⟩) | ⟨ib, zb⟩ <;>
    have hza : za = 0 := Subsingleton.elim za 0 <;>
    have hzb : zb = 0 := Subsingleton.elim zb 0 <;>
    subst hza hzb <;>
    fin_cases ia <;> fin_cases ib <;>
    simp [cexSixEquiv, cexMOptQ, cexN_entry, cexFourEquiv, cexNQ, cexPOpt, cexLOpt,
      Function.swap] <;>
    norm_num

private lemma cexMOpt_posSemidef :
    (stabLMI cexN 1 cexPOpt cexLOpt 23 1).PosSemidef := by
  refine posSemidef_of_rat_congruence _ cexMOptQ cexLOptFacQ cexDOptQ cexMOpt_entry ?_ ?_
  · intro k
    fin_cases k <;> simp [cexDOptQ] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_six, cexLOptFacQ, cexDOptQ, cexMOptQ] <;> norm_num

private lemma cexPStar_posDef : cexPStar.PosDef := by
  refine posDef_two_by_two_of_det_pos (cex_isSymm_of fun i j ↦ ?_) ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [cexPStar]
  · simp [cexPStar]
  · simp [cexPStar]; norm_num

private lemma cexLStar_eq : cexLStar = cexKStar * cexPStar := by
  refine cex_matrix_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [cexLStar, cexKStar, cexPStar, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;>
    norm_num

private lemma cexMStar_entry (a b : (CexIdx ⊕ CexIdx) ⊕ CexIdx) :
    stabLMI cexN 1 cexPStar cexLStar (225 / 31) 1 a b =
      (cexMStarQ (cexSixEquiv a) (cexSixEquiv b) : ℝ) := by
  rw [stabLMI_def]
  rcases a with (⟨ia, za⟩ | ⟨ia, za⟩) | ⟨ia, za⟩ <;>
    rcases b with (⟨ib, zb⟩ | ⟨ib, zb⟩) | ⟨ib, zb⟩ <;>
    have hza : za = 0 := Subsingleton.elim za 0 <;>
    have hzb : zb = 0 := Subsingleton.elim zb 0 <;>
    subst hza hzb <;>
    fin_cases ia <;> fin_cases ib <;>
    simp [cexSixEquiv, cexMStarQ, cexN_entry, cexFourEquiv, cexNQ, cexPStar, cexLStar,
      Function.swap] <;>
    norm_num

private lemma cexMStar_posSemidef :
    (stabLMI cexN 1 cexPStar cexLStar (225 / 31) 1).PosSemidef := by
  refine posSemidef_of_rat_congruence _ cexMStarQ cexCStarQ cexDStarQ cexMStar_entry ?_ ?_
  · intro k
    fin_cases k <;> simp [cexDStarQ] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, cexCStarQ, cexDStarQ, cexMStarQ] <;> norm_num

private lemma cex_dual_pairing_identity
    (P' L' : Matrix CexIdx CexIdx ℝ) (hP'sym : P'.IsSymm) (α' d₀ d₁ : ℝ)
    (hL00 : L' ⟨0, 0⟩ ⟨0, 0⟩ = (3825 / 1984 : ℝ) * d₀)
    (hL01 : L' ⟨0, 0⟩ ⟨1, 0⟩ = (225 / 248 : ℝ) * d₀)
    (hL10 : L' ⟨1, 0⟩ ⟨0, 0⟩ = (225 / 248 : ℝ) * d₁)
    (hL11 : L' ⟨1, 0⟩ ⟨1, 0⟩ = (225 / 62 : ℝ) * d₁) :
    let ζ₁ : (CexIdx ⊕ CexIdx) ⊕ CexIdx → ℝ := fun a ↦ (cexZeta1Q a : ℝ)
    let ζ₂ : (CexIdx ⊕ CexIdx) ⊕ CexIdx → ℝ := fun a ↦ (cexZeta2Q a : ℝ)
    (32 / 25 : ℝ) * (ζ₁ ⬝ᵥ stabLMI cexN 1 P' L' α' 1 *ᵥ ζ₁) +
      (27 / 50 : ℝ) * (ζ₂ ⬝ᵥ stabLMI cexN 1 P' L' α' 1 *ᵥ ζ₂) =
      -(3 / 2 : ℝ) * d₀ + (36 / 31 : ℝ) * d₁ - 2 := by
  dsimp only
  have hP'10 : P' ⟨1, 0⟩ ⟨0, 0⟩ = P' ⟨0, 0⟩ ⟨1, 0⟩ := (hP'sym.apply ⟨1, 0⟩ ⟨0, 0⟩).symm
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [stabLMI_def, cexZeta1Q, cexZeta2Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    fromRows_apply_inl, fromRows_apply_inr, fromCols_apply_inl, fromCols_apply_inr,
    Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_apply,
    Matrix.transpose_apply, Matrix.zero_apply, cexN_entry, cexFourEquiv, cexNQ,
    hP'10, hL00, hL01, hL10, hL11]
  norm_num
  ring

private lemma cex_stabLMI_dataInfoMatrix_eq
    (instF1 instF2 : Fintype CexIdx) (instF3 : Fintype (Fin 2))
    (instD1 instD2 : DecidableEq CexIdx)
    (P L : Matrix CexIdx CexIdx ℝ) (α : ℝ) :
    @stabLMI CexIdx CexIdx instF2 instD2
      (@dataInfoMatrix CexIdx CexIdx (Fin 2) instF1 instF1 instF3 instD1
        cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU))
      1 P L α 1 =
    stabLMI cexN 1 P L α 1 := by
  have hF1 : instF1 = (inferInstance : Fintype CexIdx) := Subsingleton.elim _ _
  have hF2 : instF2 = (inferInstance : Fintype CexIdx) := Subsingleton.elim _ _
  have hF3 : instF3 = (inferInstance : Fintype (Fin 2)) := Subsingleton.elim _ _
  have hD1 : instD1 = (inferInstance : DecidableEq CexIdx) := Subsingleton.elim _ _
  have hD2 : instD2 = (inferInstance : DecidableEq CexIdx) := Subsingleton.elim _ _
  rw [hF1, hF2, hF3, hD1, hD2]
  simp only [cexN, dataInfoMatrix_def]
  congr!

private lemma cexLStar_PStar_isNormalizedFixedPoint :
    let p : Fin 2 → ℕ := fun _ ↦ 1
    let q : Fin 2 → ℕ := fun _ ↦ 1
    IsNormalizedReweightedUpdateStep p q cexPhi 1
      (trajPlus cexX) (trajMinus cexX) (inputMinus cexU)
      cexLStar cexPStar cexLStar cexPStar := by
  dsimp only
  have hmem : (cexLStar, cexPStar) ∈
      feasibleStabLMIPairsUnit (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) cexPhi 1
        (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) := by
    rw [mem_feasibleStabLMIPairsUnit_iff]
    refine ⟨cexPStar_posDef, 225 / 31, by norm_num, ?_⟩
    rw [cex_stabLMI_dataInfoMatrix_eq]
    exact cexMStar_posSemidef
  rw [isNormalizedReweightedUpdateStep_def]
  refine ⟨hmem, fun L' P' hLP' ↦ ?_⟩
  rw [mem_feasibleStabLMIPairsUnit_iff] at hLP'
  obtain ⟨hP', α', _, hLMI'⟩ := hLP'
  rw [cex_stabLMI_dataInfoMatrix_eq] at hLMI'
  let _ : Invertible cexPStar := cexPStar_posDef.isUnit.invertible
  have hLPStar : cexLStar * cexPStar⁻¹ = cexKStar := by
    rw [cexLStar_eq, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hself : reweightedObj cexLStar cexPStar cexLStar = (2 : ℝ≥0∞) := by
    rw [reweightedObj_self_eq_blockCard, hLPStar, blockCard_one_by_one]
    have hset : (Finset.univ.filter fun ij : Fin 2 × Fin 2 ↦
        cexKStar ⟨ij.1, 0⟩ ⟨ij.2, 0⟩ ≠ 0) = {(0, 0), (1, 1)} := by
      refine Finset.ext fun ⟨i, j⟩ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [cexKStar]
    rw [hset]
    norm_num
  rw [hself]
  let D' : Matrix CexIdx CexIdx ℝ := L' * cexPStar⁻¹
  by_cases h01 : D' ⟨0, 0⟩ ⟨1, 0⟩ ≠ 0
  · have hblk : sigmaBlock D' 0 1 ≠ 0 := fun h ↦
      h01 ((sigmaBlock_eq_zero_iff D' 0 1).mp h 0 0)
    have hterm : reweightedWeight (sigmaBlock (cexLStar * cexPStar⁻¹) 0 1) *
        ENNReal.ofReal ‖sigmaBlock D' 0 1‖ = ⊤ := by
      have hk01 : sigmaBlock (cexLStar * cexPStar⁻¹) 0 1 = 0 := by
        rw [hLPStar, sigmaBlock_eq_zero_iff]
        intro a b
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha hb
        simp [cexKStar]
      rw [hk01, reweightedWeight_zero, ENNReal.top_mul]
      exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hblk)).ne'
    have htop : ⊤ ≤ reweightedObj cexLStar cexPStar L' := by
      rw [reweightedObj_def, ← hterm]
      refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin 2 ↦ ∑ j : Fin 2,
          reweightedWeight (sigmaBlock (cexLStar * cexPStar⁻¹) i j) *
            ENNReal.ofReal ‖sigmaBlock (L' * cexPStar⁻¹) i j‖)
        (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin 2)))
      exact Finset.single_le_sum (f := fun j : Fin 2 ↦
          reweightedWeight (sigmaBlock (cexLStar * cexPStar⁻¹) 0 j) *
            ENNReal.ofReal ‖sigmaBlock (L' * cexPStar⁻¹) 0 j‖)
        (fun _ _ ↦ zero_le) (Finset.mem_univ (1 : Fin 2))
    exact le_top.trans htop
  by_cases h10 : D' ⟨1, 0⟩ ⟨0, 0⟩ ≠ 0
  · have hblk : sigmaBlock D' 1 0 ≠ 0 := fun h ↦
      h10 ((sigmaBlock_eq_zero_iff D' 1 0).mp h 0 0)
    have hterm : reweightedWeight (sigmaBlock (cexLStar * cexPStar⁻¹) 1 0) *
        ENNReal.ofReal ‖sigmaBlock D' 1 0‖ = ⊤ := by
      have hk10 : sigmaBlock (cexLStar * cexPStar⁻¹) 1 0 = 0 := by
        rw [hLPStar, sigmaBlock_eq_zero_iff]
        intro a b
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha hb
        simp [cexKStar]
      rw [hk10, reweightedWeight_zero, ENNReal.top_mul]
      exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hblk)).ne'
    have htop : ⊤ ≤ reweightedObj cexLStar cexPStar L' := by
      rw [reweightedObj_def, ← hterm]
      refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin 2 ↦ ∑ j : Fin 2,
          reweightedWeight (sigmaBlock (cexLStar * cexPStar⁻¹) i j) *
            ENNReal.ofReal ‖sigmaBlock (L' * cexPStar⁻¹) i j‖)
        (fun _ _ ↦ zero_le) (Finset.mem_univ (1 : Fin 2)))
      exact Finset.single_le_sum (f := fun j : Fin 2 ↦
          reweightedWeight (sigmaBlock (cexLStar * cexPStar⁻¹) 1 j) *
            ENNReal.ofReal ‖sigmaBlock (L' * cexPStar⁻¹) 1 j‖)
        (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin 2))
    exact le_top.trans htop
  push Not at h01 h10
  let d₀ : ℝ := D' ⟨0, 0⟩ ⟨0, 0⟩
  let d₁ : ℝ := D' ⟨1, 0⟩ ⟨1, 0⟩
  have hL'_eq : L' = D' * cexPStar := by
    dsimp [D']
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hL00 : L' ⟨0, 0⟩ ⟨0, 0⟩ = (3825 / 1984 : ℝ) * d₀ := by
    rw [hL'_eq, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one]
    have h01' : D' ⟨0, 0⟩ ⟨1, 0⟩ = 0 := h01
    rw [h01', zero_mul, add_zero]
    simp [cexPStar, d₀]; ring
  have hL01 : L' ⟨0, 0⟩ ⟨1, 0⟩ = (225 / 248 : ℝ) * d₀ := by
    rw [hL'_eq, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one]
    have h01' : D' ⟨0, 0⟩ ⟨1, 0⟩ = 0 := h01
    rw [h01', zero_mul, add_zero]
    simp [cexPStar, d₀]; ring
  have hL10 : L' ⟨1, 0⟩ ⟨0, 0⟩ = (225 / 248 : ℝ) * d₁ := by
    rw [hL'_eq, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one]
    have h10' : D' ⟨1, 0⟩ ⟨0, 0⟩ = 0 := h10
    rw [h10', zero_mul, zero_add]
    simp [cexPStar, d₁]; ring
  have hL11 : L' ⟨1, 0⟩ ⟨1, 0⟩ = (225 / 62 : ℝ) * d₁ := by
    rw [hL'_eq, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one]
    have h10' : D' ⟨1, 0⟩ ⟨0, 0⟩ = 0 := h10
    rw [h10', zero_mul, zero_add]
    simp [cexPStar, d₁]; ring
  let ζ₁ : (CexIdx ⊕ CexIdx) ⊕ CexIdx → ℝ := fun a ↦ (cexZeta1Q a : ℝ)
  let ζ₂ : (CexIdx ⊕ CexIdx) ⊕ CexIdx → ℝ := fun a ↦ (cexZeta2Q a : ℝ)
  have h1 : 0 ≤ ζ₁ ⬝ᵥ stabLMI cexN 1 P' L' α' 1 *ᵥ ζ₁ := by
    simpa only [star_trivial] using hLMI'.dotProduct_mulVec_nonneg ζ₁
  have h2 : 0 ≤ ζ₂ ⬝ᵥ stabLMI cexN 1 P' L' α' 1 *ᵥ ζ₂ := by
    simpa only [star_trivial] using hLMI'.dotProduct_mulVec_nonneg ζ₂
  have hid := cex_dual_pairing_identity P' L' hP'.isHermitian.isSymm α' d₀ d₁
    hL00 hL01 hL10 hL11
  have hineq_real : (2 : ℝ) ≤ (3 / 2 : ℝ) * |d₀| + (36 / 31 : ℝ) * |d₁| := by
    have hsum_nonneg : 0 ≤ -(3 / 2 : ℝ) * d₀ + (36 / 31 : ℝ) * d₁ - 2 := by
      rw [← hid]
      nlinarith
    have hd₀ : -d₀ ≤ |d₀| := neg_le_abs d₀
    have hd₁ : d₁ ≤ |d₁| := le_abs_self d₁
    linarith [hsum_nonneg, hd₀, hd₁]
  have hw00 : reweightedWeight (sigmaBlock (cexLStar * cexPStar⁻¹) 0 0) =
      ENNReal.ofReal (3 / 2 : ℝ) := by
    have hne : sigmaBlock (cexLStar * cexPStar⁻¹) 0 0 ≠ 0 := by
      intro h0
      have hval := (sigmaBlock_eq_zero_iff _ 0 0).mp h0 0 0
      rw [hLPStar] at hval
      simp [cexKStar] at hval
    rw [reweightedWeight_of_ne_zero hne, hLPStar, norm_sigmaBlock_one_by_one]
    have hval : cexKStar ⟨0, 0⟩ ⟨0, 0⟩ = -2 / 3 := by simp [cexKStar]
    rw [hval]
    norm_num
  have hw11 : reweightedWeight (sigmaBlock (cexLStar * cexPStar⁻¹) 1 1) =
      ENNReal.ofReal (36 / 31 : ℝ) := by
    have hne : sigmaBlock (cexLStar * cexPStar⁻¹) 1 1 ≠ 0 := by
      intro h0
      have hval := (sigmaBlock_eq_zero_iff _ 1 1).mp h0 0 0
      rw [hLPStar] at hval
      simp [cexKStar] at hval
    rw [reweightedWeight_of_ne_zero hne, hLPStar, norm_sigmaBlock_one_by_one]
    have hval : cexKStar ⟨1, 0⟩ ⟨1, 0⟩ = 31 / 36 := by simp [cexKStar]
    rw [hval]
    norm_num
  have hterm00 : reweightedWeight (sigmaBlock (cexLStar * cexPStar⁻¹) 0 0) *
      ENNReal.ofReal ‖sigmaBlock (L' * cexPStar⁻¹) 0 0‖ =
      ENNReal.ofReal ((3 / 2 : ℝ) * |d₀|) := by
    rw [hw00, norm_sigmaBlock_one_by_one, ← ENNReal.ofReal_mul (by norm_num)]
  have hterm11 : reweightedWeight (sigmaBlock (cexLStar * cexPStar⁻¹) 1 1) *
      ENNReal.ofReal ‖sigmaBlock (L' * cexPStar⁻¹) 1 1‖ =
      ENNReal.ofReal ((36 / 31 : ℝ) * |d₁|) := by
    rw [hw11, norm_sigmaBlock_one_by_one, ← ENNReal.ofReal_mul (by norm_num)]
  have hobj_ge : ENNReal.ofReal ((3 / 2 : ℝ) * |d₀| + (36 / 31 : ℝ) * |d₁|) ≤
      reweightedObj cexLStar cexPStar L' := by
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (abs_nonneg d₀))
      (mul_nonneg (by norm_num) (abs_nonneg d₁)), ← hterm00, ← hterm11, reweightedObj_def]
    simp only [Fin.sum_univ_two]
    exact add_le_add (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le)
  calc (2 : ℝ≥0∞)
      = ENNReal.ofReal 2 := by norm_num
    _ ≤ ENNReal.ofReal ((3 / 2 : ℝ) * |d₀| + (36 / 31 : ℝ) * |d₁|) :=
        ENNReal.ofReal_le_ofReal hineq_real
    _ ≤ reweightedObj cexLStar cexPStar L' := hobj_ge

private lemma cex_isInformativeForQuadStab :
    IsInformativeForQuadStab cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) := by
  let _ : Invertible cexPOpt := cexPOpt_posDef.isUnit.invertible
  have hK_eq : cexLOpt * cexPOpt⁻¹ = cexKOpt := by
    rw [cexLOpt_eq, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  refine ⟨cexKOpt, cexPOpt, ?_⟩
  rw [← hK_eq]
  exact isQuadraticallyStabilizingFor_of_stabLMI cexPOpt_posDef
    (by norm_num) zero_lt_one cexMOpt_posSemidef

private lemma cex_normalized_of_eq
    (As Q B : Matrix CexIdx CexIdx ℝ)
    (B_agent : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
    (x : Fin 3 → CexIdx → ℝ) (u : Fin 2 → CexIdx → ℝ) (w : Fin 2 → CexIdx → ℝ)
    (hAs : As = cexAs) (hQ : Q = cexQ) (hB : B = 1)
    (hBnet : B = networkInputMatrix B_agent)
    (hx : x = cexX) (hu : u = cexU) (hw : w = cexW) :
    (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)).IsSymm ∧
      (-(noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)).toBlocks₂₂).PosDef ∧
      B = networkInputMatrix B_agent ∧
      (∀ t : Fin 2, x t.succ = As *ᵥ x t.castSucc + B *ᵥ u t + w t) ∧
      satisfiesNoiseModel (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) (noiseMinus w) ∧
      As ∈ consistentMatrices (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
        (trajPlus x) (trajMinus x) (inputMinus u) ∧
      ¬ As.IsSchurStable ∧
      IsInformativeForQuadStab (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
        (trajPlus x) (trajMinus x) (inputMinus u) ∧
      minBlockCardQuadStab (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
        (trajPlus x) (trajMinus x) (inputMinus u) = 1 ∧
      (∃ L₀ P₀, (L₀, P₀) ∈ feasibleStabLMIPairsUnit (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
        (trajPlus x) (trajMinus x) (inputMinus u)) ∧
      (∃ L P, IsNormalizedReweightedUpdateStep (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
          (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
          (trajPlus x) (trajMinus x) (inputMinus u) L P L P ∧
        L ≠ 0 ∧ blockCard (L * P⁻¹) = 2 ∧
        blockCard (L * P⁻¹) ≠ minBlockCardQuadStab (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
          (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
          (trajPlus x) (trajMinus x) (inputMinus u)) := by
  subst hAs hQ hB hx hu hw
  change cexPhi.IsSymm ∧ (-cexPhi.toBlocks₂₂).PosDef ∧
    (1 : Matrix CexIdx CexIdx ℝ) = networkInputMatrix B_agent ∧
    (∀ t : Fin 2, cexX t.succ = cexAs *ᵥ cexX t.castSucc + 1 *ᵥ cexU t + cexW t) ∧
    satisfiesNoiseModel cexPhi (noiseMinus cexW) ∧
    cexAs ∈ consistentMatrices cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) ∧
    ¬ cexAs.IsSchurStable ∧
    IsInformativeForQuadStab cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) ∧
    minBlockCardQuadStab (fun _ ↦ 1) (fun _ ↦ 1)
      cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) = 1 ∧
    (∃ L₀ P₀, (L₀, P₀) ∈ feasibleStabLMIPairsUnit (fun _ ↦ 1) (fun _ ↦ 1)
      cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU)) ∧
    (∃ L P, IsNormalizedReweightedUpdateStep (fun _ ↦ 1) (fun _ ↦ 1)
      cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) L P L P ∧
      L ≠ 0 ∧ blockCard (L * P⁻¹) = 2 ∧
      blockCard (L * P⁻¹) ≠ minBlockCardQuadStab (fun _ ↦ 1) (fun _ ↦ 1)
        cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU))
  have hKopt_stab :
      IsQuadraticallyStabilizingFor (1 : Matrix CexIdx CexIdx ℝ)
        (consistentMatrices cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU))
        cexKOpt cexPOpt := by
    let _ : Invertible cexPOpt := cexPOpt_posDef.isUnit.invertible
    have hK_eq : cexLOpt * cexPOpt⁻¹ = cexKOpt := by
      rw [cexLOpt_eq, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    rw [← hK_eq]
    exact isQuadraticallyStabilizingFor_of_stabLMI cexPOpt_posDef
      (by norm_num) zero_lt_one cexMOpt_posSemidef
  have hInf := cex_isInformativeForQuadStab
  have hKopt_card : blockCard cexKOpt = 1 := by
    rw [blockCard_one_by_one]
    have hset : (Finset.univ.filter fun ij : Fin 2 × Fin 2 ↦
        cexKOpt ⟨ij.1, 0⟩ ⟨ij.2, 0⟩ ≠ 0) = {(0, 1)} := by
      refine Finset.ext fun ⟨i, j⟩ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [cexKOpt]
    rw [hset]
    simp
  have hmin1 : minBlockCardQuadStab (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
      cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) = 1 := by
    refine le_antisymm ?_ ?_
    · exact (minBlockCardQuadStab_le _ _
        (mem_feasibleQuadStabGains_iff.mpr ⟨cexPOpt, hKopt_stab⟩)).trans_eq hKopt_card
    · obtain ⟨K, hKmem, hcard⟩ := exists_minBlockCardQuadStab _ _ hInf
      obtain ⟨P, hKP⟩ := mem_feasibleQuadStabGains_iff.mp hKmem
      rw [← hcard]
      by_contra hlt
      have h0 : blockCard K = 0 := by omega
      have hK0 : K = 0 := (blockCard_eq_zero_iff K).mp h0
      have hstab0 := hKP.isSchurStable cexAs_mem_consistentMatrices
      rw [hK0, Matrix.mul_zero, add_zero] at hstab0
      exact cexAs_not_isSchurStable hstab0
  have hunit_init : ∃ L₀ P₀, (L₀, P₀) ∈
      feasibleStabLMIPairsUnit (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) := by
    refine ⟨cexLOpt, cexPOpt, mem_feasibleStabLMIPairsUnit_iff.mpr ⟨cexPOpt_posDef, 23, by norm_num,
      ?_⟩⟩
    rw [cex_stabLMI_dataInfoMatrix_eq]
    exact cexMOpt_posSemidef
  have hLStar_ne : cexLStar ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 ⟨0, 0⟩) ⟨0, 0⟩
    simp [cexLStar] at h
  let _ : Invertible cexPStar := cexPStar_posDef.isUnit.invertible
  have hKStar_eq : cexLStar * cexPStar⁻¹ = cexKStar := by
    rw [cexLStar_eq, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hcard2 : blockCard (cexLStar * cexPStar⁻¹) = 2 := by
    rw [hKStar_eq, blockCard_one_by_one]
    have hset : (Finset.univ.filter fun ij : Fin 2 × Fin 2 ↦
        cexKStar ⟨ij.1, 0⟩ ⟨ij.2, 0⟩ ≠ 0) = {(0, 0), (1, 1)} := by
      refine Finset.ext fun ⟨i, j⟩ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [cexKStar]
    rw [hset]
    decide
  refine ⟨cexPhi_isSymm, cexPhi_toBlocks₂₂_posDef, hBnet, cexX_step, cexW_satisfiesNoiseModel,
    cexAs_mem_consistentMatrices, cexAs_not_isSchurStable, hInf, hmin1, hunit_init,
    cexLStar, cexPStar, cexLStar_PStar_isNormalizedFixedPoint, hLStar_ne, hcard2, ?_⟩
  rw [hcard2, hmin1]
  decide

private lemma cex_unnormalized_of_eq
    (As Q B : Matrix CexIdx CexIdx ℝ)
    (x : Fin 3 → CexIdx → ℝ) (u : Fin 2 → CexIdx → ℝ) (w : Fin 2 → CexIdx → ℝ)
    (hAs : As = cexAs) (hQ : Q = cexQ) (hB : B = 1)
    (hx : x = cexX) (hu : u = cexU) (hw : w = cexW) :
    (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)).IsSymm ∧
      (-(noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)).toBlocks₂₂).PosDef ∧
      (∀ t : Fin 2, x t.succ = As *ᵥ x t.castSucc + B *ᵥ u t + w t) ∧
      satisfiesNoiseModel (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) (noiseMinus w) ∧
      As ∈ consistentMatrices (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
        (trajPlus x) (trajMinus x) (inputMinus u) ∧
      IsInformativeForQuadStab (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
        (trajPlus x) (trajMinus x) (inputMinus u) ∧
      (0 ∉ feasibleQuadStabGains (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
        (trajPlus x) (trajMinus x) (inputMinus u)) ∧
      (∃ L₀ P₀, (L₀, P₀) ∈ feasibleStabLMIPairs (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
        (trajPlus x) (trajMinus x) (inputMinus u)) ∧
      (∀ L_t P_t, (L_t, P_t) ∈ feasibleStabLMIPairs (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
          (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
          (trajPlus x) (trajMinus x) (inputMinus u) →
        ¬ ∃ L_next P_next, IsReweightedUpdateStep (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
          (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
          (trajPlus x) (trajMinus x) (inputMinus u) L_t P_t L_next P_next) ∧
      (∀ L P, ¬ IsReweightedUpdateStep (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        (noiseMatrix Q (0 : Matrix CexIdx (Fin 2) ℝ) (-1)) B
        (trajPlus x) (trajMinus x) (inputMinus u) L P L P) := by
  subst hAs hQ hB hx hu hw
  change cexPhi.IsSymm ∧ (-cexPhi.toBlocks₂₂).PosDef ∧
    (∀ t : Fin 2, cexX t.succ = cexAs *ᵥ cexX t.castSucc + 1 *ᵥ cexU t + cexW t) ∧
    satisfiesNoiseModel cexPhi (noiseMinus cexW) ∧
    cexAs ∈ consistentMatrices cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) ∧
    IsInformativeForQuadStab cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) ∧
    (0 ∉ feasibleQuadStabGains (fun _ ↦ 1) (fun _ ↦ 1)
      cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU)) ∧
    (∃ L₀ P₀, (L₀, P₀) ∈ feasibleStabLMIPairs (fun _ ↦ 1) (fun _ ↦ 1)
      cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU)) ∧
    (∀ L_t P_t, (L_t, P_t) ∈ feasibleStabLMIPairs (fun _ ↦ 1) (fun _ ↦ 1)
        cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) →
      ¬ ∃ L_next P_next,
        IsReweightedUpdateStep (fun _ ↦ 1) (fun _ ↦ 1)
          cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) L_t P_t L_next P_next) ∧
    (∀ L P, ¬ IsReweightedUpdateStep (fun _ ↦ 1) (fun _ ↦ 1)
      cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) L P L P)
  have h0_not : (0 : Matrix CexIdx CexIdx ℝ) ∉
      feasibleQuadStabGains (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) := by
    rw [mem_feasibleQuadStabGains_iff]
    rintro ⟨P, hP⟩
    have hstab := hP.isSchurStable cexAs_mem_consistentMatrices
    rw [Matrix.mul_zero, add_zero] at hstab
    exact cexAs_not_isSchurStable hstab
  have hinit : ∃ L₀ P₀, (L₀, P₀) ∈
      feasibleStabLMIPairs (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) := by
    refine ⟨cexLOpt, cexPOpt, feasibleStabLMIPairsUnit_subset_feasibleStabLMIPairs
      (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
      cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU)
      (mem_feasibleStabLMIPairsUnit_iff.mpr ⟨cexPOpt_posDef, 23, by norm_num, ?_⟩)⟩
    rw [cex_stabLMI_dataInfoMatrix_eq]
    exact cexMOpt_posSemidef
  have hno_step : ∀ L_t P_t,
      (L_t, P_t) ∈ feasibleStabLMIPairs (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) →
      ¬ ∃ L_next P_next,
        IsReweightedUpdateStep (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
          cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) L_t P_t L_next P_next :=
    fun _ _ ht ↦ reweightedUpdateStep_not_exists_of_zero_not_feasible h0_not ht
  have hno_fix : ∀ L P,
      ¬ IsReweightedUpdateStep (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        cexPhi 1 (trajPlus cexX) (trajMinus cexX) (inputMinus cexU) L P L P := by
    intro L P hfix
    have hL0 := reweighted_fixed_point_eq_zero hfix
    have hmem := (reweighted_fixed_point_global_min_literal hfix).1
    rw [hL0, Matrix.zero_mul] at hmem
    exact h0_not hmem
  exact ⟨cexPhi_isSymm, cexPhi_toBlocks₂₂_posDef, cexX_step, cexW_satisfiesNoiseModel,
    cexAs_mem_consistentMatrices, cex_isInformativeForQuadStab, h0_not, hinit, hno_step, hno_fix⟩

/-- **Normalized Counterexample to Theorem 5.3**: on `k = 2, ℓ = 2`
(`p = q = (1, 1)`) with `A_s = [[109/96, 0], [49/48, -43/36]]`,
`B = networkInputMatrix (fun _ ↦ 1) = I₂`, `Q = [[8081/230400, -11/512], [-11/512, 2489/57600]]`,
`Φ = noiseMatrix Q 0 (-I₂)`, and exact trajectory `x(0) = [1, 0]`, `x(1) = [0, 1]`,
`x(2) = [0, -43/36]`, `u(0) = [-109/96, -1/48]`, `u(1) = [0, 0]`, `w = 0`:
1. All standing Section 3 assumptions hold (`Φ.IsSymm`, `(-Φ.toBlocks₂₂).PosDef`,
   `x(t+1) = A_s x(t) + B u(t) + w(t)`, `satisfiesNoiseModel Φ (noiseMinus w)`,
   `A_s ∈ consistentMatrices Φ B X_+ X_- U_-`), and `A_s` is open-loop unstable.
2. The data are informative for quadratic stabilization with minimum block cardinality
   `minBlockCardQuadStab = 1` (witnessed by `K_opt = [[0, -4/3], [0, 0]]`, `P_opt = [[13, 9],
   [9, 11]]`, `α_opt = 23`).
3. The `β = 1` normalized LMI feasible set `feasibleStabLMIPairsUnit` is nonempty.
4. The nonzero pair `(L*, P*)` with `P* = [[3825/1984, 225/248], [225/248, 225/62]]` and
   `L* = [[-1275/992, -75/124], [25/32, 25/8]]` is a fixed point of
   `IsNormalizedReweightedUpdateStep` whose gain `L* (P*)⁻¹ = diag(-2/3, 31/36)` has
   `blockCard (L* * (P*)⁻¹) = 2 ≠ 1 = minBlockCardQuadStab`. -/
theorem thm_alg_normalized_counterexample :
    let p : Fin 2 → ℕ := fun _ ↦ 1
    let q : Fin 2 → ℕ := fun _ ↦ 1
    let As : Matrix CexIdx CexIdx ℝ :=
      Matrix.of fun r c ↦
        if r.1 = 0 then (if c.1 = 0 then (109 / 96 : ℝ) else 0)
        else (if c.1 = 0 then (49 / 48 : ℝ) else (-43 / 36 : ℝ))
    let B_agent : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : Matrix CexIdx CexIdx ℝ := networkInputMatrix B_agent
    let Q : Matrix CexIdx CexIdx ℝ :=
      Matrix.of fun r c ↦
        if r.1 = c.1 then (if r.1 = 0 then (8081 / 230400 : ℝ) else (2489 / 57600 : ℝ))
        else (-11 / 512 : ℝ)
    let Φ : Matrix (CexIdx ⊕ Fin 2) (CexIdx ⊕ Fin 2) ℝ := noiseMatrix Q 0 (-1)
    let x : Fin 3 → CexIdx → ℝ :=
      fun t r ↦ match t with
        | 0 => if r.1 = 0 then 1 else 0
        | 1 => if r.1 = 0 then 0 else 1
        | 2 => if r.1 = 0 then 0 else -43 / 36
    let u : Fin 2 → CexIdx → ℝ :=
      fun t r ↦ match t with
        | 0 => if r.1 = 0 then -109 / 96 else -1 / 48
        | 1 => 0
    let w : Fin 2 → CexIdx → ℝ := 0
    let Xp : Matrix CexIdx (Fin 2) ℝ := trajPlus x
    let Xm : Matrix CexIdx (Fin 2) ℝ := trajMinus x
    let Um : Matrix CexIdx (Fin 2) ℝ := inputMinus u
    Φ.IsSymm ∧ (-Φ.toBlocks₂₂).PosDef ∧
      B = networkInputMatrix B_agent ∧
      (∀ t : Fin 2, x t.succ = As *ᵥ x t.castSucc + B *ᵥ u t + w t) ∧
      satisfiesNoiseModel Φ (noiseMinus w) ∧
      As ∈ consistentMatrices Φ B Xp Xm Um ∧ ¬ As.IsSchurStable ∧
      IsInformativeForQuadStab Φ B Xp Xm Um ∧
      minBlockCardQuadStab p q Φ B Xp Xm Um = 1 ∧
      (∃ L₀ P₀, (L₀, P₀) ∈ feasibleStabLMIPairsUnit p q Φ B Xp Xm Um) ∧
      (∃ L P, IsNormalizedReweightedUpdateStep p q Φ B Xp Xm Um L P L P ∧ L ≠ 0 ∧
        blockCard (L * P⁻¹) = 2 ∧
        blockCard (L * P⁻¹) ≠ minBlockCardQuadStab p q Φ B Xp Xm Um) := by
  dsimp only
  exact cex_normalized_of_eq _ _ _ _ _ _ _ rfl rfl cexB_eq_one rfl
    (by ext t r; fin_cases t <;> rfl) (by ext t r; fin_cases t <;> rfl) rfl

/-- **Refutation of Theorem 5.3 under `β = 1` normalization**: it does not
hold in general that every fixed point `(L, P)` of `IsNormalizedReweightedUpdateStep` under the
standing Section 2–3 and trajectory assumptions yields a global minimizer `L * P⁻¹` of
`\eqref{eq:min prob}`. -/
theorem not_thm_alg_normalized_global_min :
    ¬ ∀ (k T : ℕ) (p q : Fin k → ℕ)
      (Φ : Matrix (((j : Fin k) × Fin (q j)) ⊕ Fin T)
        (((j : Fin k) × Fin (q j)) ⊕ Fin T) ℝ)
      (As : Matrix ((j : Fin k) × Fin (q j)) ((j : Fin k) × Fin (q j)) ℝ)
      (B_agent : ∀ j : Fin k, Matrix (Fin (q j)) (Fin (p j)) ℝ)
      (x : Fin (T + 1) → ((j : Fin k) × Fin (q j)) → ℝ)
      (u : Fin T → ((i : Fin k) × Fin (p i)) → ℝ)
      (w : Fin T → ((j : Fin k) × Fin (q j)) → ℝ),
      Φ.IsSymm → (-Φ.toBlocks₂₂).PosDef →
      (∀ t : Fin T,
        x t.succ = As *ᵥ x t.castSucc + networkInputMatrix B_agent *ᵥ u t + w t) →
      satisfiesNoiseModel Φ (noiseMinus w) →
      IsInformativeForQuadStab Φ (networkInputMatrix B_agent)
        (trajPlus x) (trajMinus x) (inputMinus u) →
      ∀ L P,
        IsNormalizedReweightedUpdateStep p q Φ (networkInputMatrix B_agent)
          (trajPlus x) (trajMinus x) (inputMinus u) L P L P →
        ∀ K', K' ∈ feasibleQuadStabGains p q Φ (networkInputMatrix B_agent)
          (trajPlus x) (trajMinus x) (inputMinus u) →
          blockCard (L * P⁻¹) ≤ blockCard K' := by
  intro hall
  rcases thm_alg_normalized_counterexample with
    ⟨hΦ, hΦ₂₂, _, hstep, hnoise, _, _, hInf, hmin1, _, L, P, hfix, _, hcard2, _⟩
  dsimp only at hΦ hΦ₂₂ hstep hnoise hInf hmin1 hfix hcard2
  obtain ⟨Kopt, hKopt, hKopt_card⟩ :=
    exists_minBlockCardQuadStab (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) hInf
  have hle := hall 2 2 (fun _ ↦ 1) (fun _ ↦ 1) _ _ _ _ _ _ hΦ hΦ₂₂
    hstep hnoise hInf L P hfix Kopt hKopt
  rw [hcard2, hKopt_card, hmin1] at hle
  omega

/-- **Unnormalized Ill-Posedness on the Same `2 × 2` System**: on the exact same system and
trajectory data as `thm_alg_normalized_counterexample`, `IsInformativeForQuadStab` holds and the
unnormalized LMI cone `feasibleStabLMIPairs` is nonempty, yet `0 ∉ feasibleQuadStabGains`, so no
unnormalized `IsReweightedUpdateStep` exists from any feasible iterate (and in particular no
unnormalized fixed point exists). -/
theorem thm_alg_unnormalized_illposed_fin_two :
    let p : Fin 2 → ℕ := fun _ ↦ 1
    let q : Fin 2 → ℕ := fun _ ↦ 1
    let As : Matrix CexIdx CexIdx ℝ :=
      Matrix.of fun r c ↦
        if r.1 = 0 then (if c.1 = 0 then (109 / 96 : ℝ) else 0)
        else (if c.1 = 0 then (49 / 48 : ℝ) else (-43 / 36 : ℝ))
    let B_agent : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : Matrix CexIdx CexIdx ℝ := networkInputMatrix B_agent
    let Q : Matrix CexIdx CexIdx ℝ :=
      Matrix.of fun r c ↦
        if r.1 = c.1 then (if r.1 = 0 then (8081 / 230400 : ℝ) else (2489 / 57600 : ℝ))
        else (-11 / 512 : ℝ)
    let Φ : Matrix (CexIdx ⊕ Fin 2) (CexIdx ⊕ Fin 2) ℝ := noiseMatrix Q 0 (-1)
    let x : Fin 3 → CexIdx → ℝ :=
      fun t r ↦ match t with
        | 0 => if r.1 = 0 then 1 else 0
        | 1 => if r.1 = 0 then 0 else 1
        | 2 => if r.1 = 0 then 0 else -43 / 36
    let u : Fin 2 → CexIdx → ℝ :=
      fun t r ↦ match t with
        | 0 => if r.1 = 0 then -109 / 96 else -1 / 48
        | 1 => 0
    let w : Fin 2 → CexIdx → ℝ := 0
    let Xp : Matrix CexIdx (Fin 2) ℝ := trajPlus x
    let Xm : Matrix CexIdx (Fin 2) ℝ := trajMinus x
    let Um : Matrix CexIdx (Fin 2) ℝ := inputMinus u
    Φ.IsSymm ∧ (-Φ.toBlocks₂₂).PosDef ∧
      (∀ t : Fin 2, x t.succ = As *ᵥ x t.castSucc + B *ᵥ u t + w t) ∧
      satisfiesNoiseModel Φ (noiseMinus w) ∧
      As ∈ consistentMatrices Φ B Xp Xm Um ∧
      IsInformativeForQuadStab Φ B Xp Xm Um ∧
      (0 ∉ feasibleQuadStabGains p q Φ B Xp Xm Um) ∧
      (∃ L₀ P₀, (L₀, P₀) ∈ feasibleStabLMIPairs p q Φ B Xp Xm Um) ∧
      (∀ L_t P_t, (L_t, P_t) ∈ feasibleStabLMIPairs p q Φ B Xp Xm Um →
        ¬ ∃ L_next P_next, IsReweightedUpdateStep p q Φ B Xp Xm Um L_t P_t L_next P_next) ∧
      (∀ L P, ¬ IsReweightedUpdateStep p q Φ B Xp Xm Um L P L P) := by
  dsimp only
  exact cex_unnormalized_of_eq _ _ _ _ _ _ rfl rfl cexB_eq_one
    (by ext t r; fin_cases t <;> rfl) (by ext t r; fin_cases t <;> rfl) rfl

private noncomputable def cexZeroX : Fin 3 → CexIdx → ℝ :=
  fun t r ↦ match t with
    | 0 => if r.1 = 0 then 1 else 0
    | 1 => if r.1 = 0 then 0 else 1
    | 2 => 0

private noncomputable def cexZeroU : Fin 2 → CexIdx → ℝ :=
  fun t r ↦ match t with
    | 0 => if r.1 = 0 then 0 else 1
    | 1 => 0

private lemma cex_zero_witness_of_eq
    (x : Fin 3 → CexIdx → ℝ) (u : Fin 2 → CexIdx → ℝ)
    (hx : x = cexZeroX) (hu : u = cexZeroU) :
    (noiseMatrix ((1 / 4 : ℝ) • 1) (0 : Matrix CexIdx (Fin 2) ℝ) (-1)).IsSymm ∧
      (-(noiseMatrix ((1 / 4 : ℝ) • 1) (0 : Matrix CexIdx (Fin 2) ℝ) (-1)).toBlocks₂₂).PosDef ∧
      (∀ t : Fin 2,
        x t.succ =
          (0 : Matrix CexIdx CexIdx ℝ) *ᵥ x t.castSucc + 1 *ᵥ u t +
            (0 : Fin 2 → CexIdx → ℝ) t) ∧
      satisfiesNoiseModel (noiseMatrix ((1 / 4 : ℝ) • 1) (0 : Matrix CexIdx (Fin 2) ℝ) (-1))
        (noiseMinus (0 : Fin 2 → CexIdx → ℝ)) ∧
      0 ∈ consistentMatrices (noiseMatrix ((1 / 4 : ℝ) • 1) (0 : Matrix CexIdx (Fin 2) ℝ) (-1))
        1 (trajPlus x) (trajMinus x) (inputMinus u) ∧
      0 ∈ feasibleQuadStabGains (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        (noiseMatrix ((1 / 4 : ℝ) • 1) (0 : Matrix CexIdx (Fin 2) ℝ) (-1))
        1 (trajPlus x) (trajMinus x) (inputMinus u) ∧
      IsReweightedUpdateStep (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        (noiseMatrix ((1 / 4 : ℝ) • 1) (0 : Matrix CexIdx (Fin 2) ℝ) (-1))
        1 (trajPlus x) (trajMinus x) (inputMinus u) 0 (2 • 1) 0 (2 • 1) := by
  subst hx hu
  let Q : Matrix CexIdx CexIdx ℝ := (1 / 4 : ℝ) • 1
  let Φ : Matrix (CexIdx ⊕ Fin 2) (CexIdx ⊕ Fin 2) ℝ := noiseMatrix Q 0 (-1)
  change Φ.IsSymm ∧ (-Φ.toBlocks₂₂).PosDef ∧
    (∀ t : Fin 2,
      cexZeroX t.succ =
        (0 : Matrix CexIdx CexIdx ℝ) *ᵥ cexZeroX t.castSucc + 1 *ᵥ cexZeroU t +
          (0 : Fin 2 → CexIdx → ℝ) t) ∧
    satisfiesNoiseModel Φ (noiseMinus (0 : Fin 2 → CexIdx → ℝ)) ∧
    0 ∈ consistentMatrices Φ 1 (trajPlus cexZeroX) (trajMinus cexZeroX) (inputMinus cexZeroU) ∧
    0 ∈ feasibleQuadStabGains (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
      Φ 1 (trajPlus cexZeroX) (trajMinus cexZeroX) (inputMinus cexZeroU) ∧
    IsReweightedUpdateStep (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
      Φ 1 (trajPlus cexZeroX) (trajMinus cexZeroX) (inputMinus cexZeroU) 0 (2 • 1) 0 (2 • 1)
  have hΦ : Φ.IsSymm := (noiseMatrix_isSymm_iff).mpr ⟨isSymm_one.smul _, isSymm_one.neg⟩
  have hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef := by
    rw [show Φ.toBlocks₂₂ = (-1 : Matrix (Fin 2) (Fin 2) ℝ) from noiseMatrix_toBlocks₂₂ _ _ _,
      neg_neg]
    exact PosDef.one
  have hstep : ∀ t : Fin 2,
      cexZeroX t.succ =
        (0 : Matrix CexIdx CexIdx ℝ) *ᵥ cexZeroX t.castSucc + 1 *ᵥ cexZeroU t +
          (0 : Fin 2 → CexIdx → ℝ) t := by
    intro t
    ext ⟨i, z⟩
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    fin_cases t <;> fin_cases i <;> simp [cexZeroX, cexZeroU]
  have hnoise : satisfiesNoiseModel Φ (noiseMinus (0 : Fin 2 → CexIdx → ℝ)) := by
    dsimp [Φ]
    rw [← satisfiesNoiseModel_energyBound_iff, Matrix.le_iff]
    have hW : noiseMinus (0 : Fin 2 → CexIdx → ℝ) = 0 := by ext; simp
    rw [hW, Matrix.zero_mul, sub_zero]
    exact PosSemidef.one.smul (by norm_num)
  have hmem :
      (0 : Matrix CexIdx CexIdx ℝ) ∈
        consistentMatrices Φ 1 (trajPlus cexZeroX) (trajMinus cexZeroX) (inputMinus cexZeroU) :=
    mem_consistentMatrices_of_traj 0 1 cexZeroX cexZeroU 0 hstep hnoise
  have hP_eq : (2 • (1 : Matrix CexIdx CexIdx ℝ)) = (2 : ℝ) • 1 := by simp [two_smul]
  have hP : (2 • (1 : Matrix CexIdx CexIdx ℝ)).PosDef := by
    rw [hP_eq]
    exact PosDef.one.smul (by norm_num)
  have hXmXmT : trajMinus cexZeroX * (trajMinus cexZeroX)ᵀ = 1 := by
    refine cex_matrix_ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, cexZeroX]
  have hXpBUm : trajPlus cexZeroX - (1 : Matrix CexIdx CexIdx ℝ) * inputMinus cexZeroU = 0 := by
    ext ⟨i, zi⟩ t
    have hzi : zi = 0 := Subsingleton.elim zi 0
    subst hzi
    fin_cases i <;> fin_cases t <;> simp [cexZeroX, cexZeroU]
  have hN_eq :
      dataInfoMatrix Φ 1 (trajPlus cexZeroX) (trajMinus cexZeroX) (inputMinus cexZeroU) =
        fromBlocks Q 0 0 (-1 : Matrix CexIdx CexIdx ℝ) := by
    rw [dataInfoMatrix_def, hXpBUm]
    dsimp [Φ]
    rw [noiseMatrix_def, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, transpose_zero, hXmXmT]
  have hLMI :
      (stabLMI
        (dataInfoMatrix Φ 1 (trajPlus cexZeroX) (trajMinus cexZeroX) (inputMinus cexZeroU))
        (1 : Matrix CexIdx CexIdx ℝ) (2 • 1) 0 4 1).PosSemidef := by
    rw [stabLMI_posSemidef_iff_schur 1 hP 0 4 1, hN_eq, hP_eq]
    have hschur :
        fromBlocks ((2 : ℝ) • 1 - (1 : ℝ) • (1 : Matrix CexIdx CexIdx ℝ) -
            1 * (0 * ((2 : ℝ) • 1)⁻¹) * ((2 : ℝ) • 1) * (0 * ((2 : ℝ) • 1)⁻¹)ᵀ * 1ᵀ)
          (-(1 * (0 * ((2 : ℝ) • 1)⁻¹) * ((2 : ℝ) • 1)))
          (-(((2 : ℝ) • 1) * (0 * ((2 : ℝ) • 1)⁻¹)ᵀ * 1ᵀ)) (-((2 : ℝ) • 1)) -
          (4 : ℝ) • fromBlocks Q 0 0 (-1 : Matrix CexIdx CexIdx ℝ) =
          fromBlocks (0 : Matrix CexIdx CexIdx ℝ) 0 0 ((2 : ℝ) • 1) := by
      simp only [Matrix.zero_mul, Matrix.mul_zero, transpose_zero, neg_zero, sub_zero]
      ext (i | i) (j | j) <;> simp [Q, sub_eq_add_neg] <;> ring
    rw [hschur]
    have hSymm :
        (fromBlocks (0 : Matrix CexIdx CexIdx ℝ) 0 0
          ((2 : ℝ) • (1 : Matrix CexIdx CexIdx ℝ))).IsSymm := by
      rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_smul, transpose_one]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm) fun v ↦ ?_
    rw [star_trivial]
    have hv : v = (v ∘ Sum.inl) ⊕ᵥ (v ∘ Sum.inr) := by ext (a | b) <;> rfl
    conv_rhs => arg 1; rw [hv]
    rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, zero_add, dotProduct_zero, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _)
  have h0_stab :
      0 ∈ feasibleQuadStabGains (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        Φ 1 (trajPlus cexZeroX) (trajMinus cexZeroX) (inputMinus cexZeroU) := by
    rw [mem_feasibleQuadStabGains_iff]
    refine ⟨2 • 1, ?_⟩
    simpa only [Matrix.zero_mul] using
      isQuadraticallyStabilizingFor_of_stabLMI hP (by norm_num) zero_lt_one hLMI
  have hunit :
      ((0 : Matrix CexIdx CexIdx ℝ), 2 • (1 : Matrix CexIdx CexIdx ℝ)) ∈
        feasibleStabLMIPairsUnit (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
          Φ 1 (trajPlus cexZeroX) (trajMinus cexZeroX) (inputMinus cexZeroU) :=
    mem_feasibleStabLMIPairsUnit_iff.mpr ⟨hP, 4, by norm_num, hLMI⟩
  have hmem_cone :
      ((0 : Matrix CexIdx CexIdx ℝ), 2 • (1 : Matrix CexIdx CexIdx ℝ)) ∈
        feasibleStabLMIPairs (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
          Φ 1 (trajPlus cexZeroX) (trajMinus cexZeroX) (inputMinus cexZeroU) :=
    feasibleStabLMIPairsUnit_subset_feasibleStabLMIPairs _ _ Φ 1 _ _ _ hunit
  have hself : reweightedObj (0 : Matrix CexIdx CexIdx ℝ) (2 • 1) 0 = 0 := by
    rw [reweightedObj_self_eq_blockCard, Matrix.zero_mul, blockCard_zero, Nat.cast_zero]
  have hfix :
      IsReweightedUpdateStep (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)
        Φ 1 (trajPlus cexZeroX) (trajMinus cexZeroX) (inputMinus cexZeroU) 0 (2 • 1) 0 (2 • 1) :=
    ⟨hmem_cone, fun _ _ _ ↦ hself.symm ▸ zero_le⟩
  exact ⟨hΦ, hΦ₂₂, hstep, hnoise, hmem, h0_stab, hfix⟩

/-- **Non-Vacuity Witness for Unnormalized `IsReweightedUpdateStep`**: when `A_s = 0`, `B = I₂`,
`Q = (1/4) I₂`, `Φ = noiseMatrix Q 0 (-I₂)`, and the system executes the persistently exciting
noise-free trajectory `x(0) = [1, 0]`, `x(1) = [0, 1]`, `x(2) = [0, 0]`, `u(0) = [0, 1]`,
`u(1) = [0, 0]`, `w = 0`, the zero gain `0` stabilizes all consistent systems `A ∈ Σ` and
`(0, 2 • 1)` is an actual fixed point of unnormalized `IsReweightedUpdateStep`. -/
theorem thm_alg_unnormalized_zero_witness_fin_two :
    let p : Fin 2 → ℕ := fun _ ↦ 1
    let q : Fin 2 → ℕ := fun _ ↦ 1
    let As : Matrix CexIdx CexIdx ℝ := 0
    let B : Matrix CexIdx CexIdx ℝ := 1
    let Q : Matrix CexIdx CexIdx ℝ := (1 / 4 : ℝ) • 1
    let Φ : Matrix (CexIdx ⊕ Fin 2) (CexIdx ⊕ Fin 2) ℝ := noiseMatrix Q 0 (-1)
    let x : Fin 3 → CexIdx → ℝ := fun t r ↦ if (t : ℕ) = (r.1 : ℕ) then 1 else 0
    let u : Fin 2 → CexIdx → ℝ := fun t r ↦ if t = 0 ∧ r.1 = 1 then 1 else 0
    let w : Fin 2 → CexIdx → ℝ := 0
    Φ.IsSymm ∧ (-Φ.toBlocks₂₂).PosDef ∧
      (∀ t : Fin 2, x t.succ = As *ᵥ x t.castSucc + B *ᵥ u t + w t) ∧
      satisfiesNoiseModel Φ (noiseMinus w) ∧
      As ∈ consistentMatrices Φ B (trajPlus x) (trajMinus x) (inputMinus u) ∧
      0 ∈ feasibleQuadStabGains p q Φ B (trajPlus x) (trajMinus x) (inputMinus u) ∧
      IsReweightedUpdateStep p q Φ B (trajPlus x) (trajMinus x) (inputMinus u)
        0 (2 • 1) 0 (2 • 1) := by
  dsimp only
  refine cex_zero_witness_of_eq
    (fun t r ↦ if (t : ℕ) = (r.1 : ℕ) then 1 else 0)
    (fun t r ↦ if t = 0 ∧ r.1 = 1 then 1 else 0) ?_ ?_
  · ext t ⟨i, z⟩
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    fin_cases t <;> fin_cases i <;> simp [cexZeroX]
  · ext t ⟨i, z⟩
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    fin_cases t <;> fin_cases i <;> simp [cexZeroU]

end Papers.arxiv_2207_14770
