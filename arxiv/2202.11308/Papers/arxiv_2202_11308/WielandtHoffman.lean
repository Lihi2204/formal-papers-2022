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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Wielandt–Hoffman Equality Characterization and Weighted Rayleigh Quotient

Formalization of Section 4.1 (and the accompanying Appendix Section 6.2.2 proof) of Jian-Guo Liu
and Zibu Liu, *Convergence of Oja's online principal component flow* (`arXiv:2202.11308`), in
`namespace Papers.arxiv_2202_11308`.

Given real `n × n` matrices, the unweighted Rayleigh quotient `R_A(Q) = \mathrm{tr}(Q^T A Q)` is
constant (`\mathrm{tr}(A)`) on the orthogonal group `O(n)`. Introducing a symmetric weight matrix
`N` yields the weighted Rayleigh quotient `\mathcal{E}(Q; A, N) = \mathrm{tr}(N Q^T A Q)`, whose
Frobenius gradient at `Q` for symmetric `A` and `N` is `2 A Q N` and whose maximization over
`O(n)` is invariant under orthogonal diagonalization of `N`.

To show that maximizing `\mathcal{E}(Q; A, N)` over `O(n)` aligns the columns of `Q` with an
ordered eigenbasis of `A`, we formalize both the Wielandt–Hoffman inequality for real symmetric
matrices and its complete simultaneous ordered diagonalization equality characterization without
any eigenvalue-multiplicity restrictions, and deduce the exact maximum and maximizer
characterization of the weighted Rayleigh quotient.

## Main declarations

- `rayleighQuotient`, `rayleighQuotient_def`, `rayleighQuotient_of_mem_orthogonalGroup`: unweighted
  Rayleigh quotient `\mathrm{tr}(Q^T A Q)` and its constancy `\mathrm{tr}(A)` on
  `Matrix.orthogonalGroup (Fin n) ℝ`.
- `weightedRayleighQuotient`, `weightedRayleighQuotient_def`,
  `weightedRayleighQuotient_conj_transpose`, `image_weightedRayleighQuotient_orthogonalGroup_conj`,
  `sSup_weightedRayleighQuotient_orthogonalGroup_conj`: weighted Rayleigh quotient
  `\mathrm{tr}(N Q^T A Q)` and invariance of its values over `O(n)` under orthogonal conjugation
  `N = P B P^T`.
- `frobeniusInnerCLM`, `frobeniusInnerCLM_apply`, `hasFDerivAt_weightedRayleighQuotient`,
  `hasGradientAt_weightedRayleighQuotient`, `gradient_weightedRayleighQuotient`: Fréchet derivative
  and Frobenius gradient `2 • (A * Q * N)` of `Q ↦ weightedRayleighQuotient A N Q` for symmetric `A`
  and `N`.
- `sortedEigenvalues`, `sortedEigenvalues_def`, `sortedEigenvalues_antitone`,
  `sortedEigenvalues_diagonal_of_antitone`,
  `exists_mem_orthogonalGroup_conj_eq_diagonal_sortedEigenvalues`: decreasingly ordered eigenvalues
  `Fin n → ℝ` of a real symmetric matrix and ordered orthogonal diagonalization.
- `sum_sq_sortedEigenvalues_sub_le_frobenius_norm_sub_sq`,
  `frobenius_norm_sub_sq_eq_sum_sq_sortedEigenvalues_iff`: Wielandt–Hoffman inequality and exact
  simultaneous ordered diagonalization characterization of equality for arbitrary real symmetric
  `n × n` matrices.
- `weightedRayleighQuotient_le_sum_mul_sortedEigenvalues`,
  `isGreatest_weightedRayleighQuotient_of_isSymm`,
  `weightedRayleighQuotient_eq_sum_mul_sortedEigenvalues_iff`,
  `weightedRayleighQuotient_le_sum_mul`, `isGreatest_weightedRayleighQuotient`,
  `weightedRayleighQuotient_eq_sum_mul_iff`: maximization of the weighted Rayleigh quotient over
  `O(n)` and characterization of attaining `∑ᵢ μᵢ λᵢ` via `Qᵀ * A * Q = diagonal λ`.

## Source correspondence

- Equation `\eqref{def:RQ}` (Section 4.1, lines 466–473): `rayleighQuotient`,
  `rayleighQuotient_of_mem_orthogonalGroup`.
- Equation `\eqref{def:WRQ}` and orthogonal-diagonalization reduction (Section 4.1, lines
  476–486): `weightedRayleighQuotient`, `weightedRayleighQuotient_conj_transpose`,
  `image_weightedRayleighQuotient_orthogonalGroup_conj`,
  `sSup_weightedRayleighQuotient_orthogonalGroup_conj`.
- Equation `\eqref{eq:derivativeE}` (Appendix Section 6.2.3, lines 1283–1285):
  `hasFDerivAt_weightedRayleighQuotient`, `hasGradientAt_weightedRayleighQuotient`,
  `gradient_weightedRayleighQuotient`.
- Lemma 4.1 (, Section 4.1 lines 489–505 and Appendix Section 6.2.2 lines
  1235–1277): `sum_sq_sortedEigenvalues_sub_le_frobenius_norm_sub_sq`,
  `frobenius_norm_sub_sq_eq_sum_sq_sortedEigenvalues_iff`.
- Proposition 4.1 ( and `\eqref{eq:aim}`, Section 4.1 lines 509–541):
  `weightedRayleighQuotient_le_sum_mul`, `isGreatest_weightedRayleighQuotient`,
  `weightedRayleighQuotient_eq_sum_mul_iff` (and general symmetric-`A` forms
  `weightedRayleighQuotient_le_sum_mul_sortedEigenvalues`,
  `isGreatest_weightedRayleighQuotient_of_isSymm`,
  `weightedRayleighQuotient_eq_sum_mul_sortedEigenvalues_iff`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2202_11308

section OrthogonalHelpers

private lemma mul_transpose_of_mem_orthogonalGroup {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) : P * Pᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin m) ℝ).mp hP

private lemma transpose_mul_of_mem_orthogonalGroup {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Pᵀ * P = 1 :=
  (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hP

private lemma transpose_mem_orthogonalGroup {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    Pᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_transpose]
  exact transpose_mul_of_mem_orthogonalGroup hP

private lemma real_conjTranspose {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ) : Xᴴ = Xᵀ := by
  ext i j
  simp

end OrthogonalHelpers

section RayleighQuotient

variable {n : ℕ}

/-- The unweighted matrix Rayleigh quotient `R_A(Q) = \mathrm{tr}(Q^T A Q)` of `A` at `Q`. -/
def rayleighQuotient (A Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Qᵀ * A * Q).trace

theorem rayleighQuotient_def (A Q : Matrix (Fin n) (Fin n) ℝ) :
    rayleighQuotient A Q = (Qᵀ * A * Q).trace := by
  rfl

/-- On the orthogonal group `O(n)`, the unweighted Rayleigh quotient `R_A(Q)` is constant and
equal to `\mathrm{tr}(A)`. -/
@[simp]
theorem rayleighQuotient_of_mem_orthogonalGroup (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    rayleighQuotient A Q = A.trace := by
  rw [rayleighQuotient_def, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    mul_transpose_of_mem_orthogonalGroup hQ, mul_one]

/-- The weighted matrix Rayleigh quotient `\mathcal{E}(Q; A, N) = \mathrm{tr}(N Q^T A Q)`. -/
def weightedRayleighQuotient (A N Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (N * Qᵀ * A * Q).trace

theorem weightedRayleighQuotient_def (A N Q : Matrix (Fin n) (Fin n) ℝ) :
    weightedRayleighQuotient A N Q = (N * Qᵀ * A * Q).trace := by
  rfl

/-- Conjugating the weight matrix `B` by `P` shifts the argument `Q` of the weighted Rayleigh
quotient to `Q * P`. -/
@[simp, grind =]
theorem weightedRayleighQuotient_conj_transpose (A B P Q : Matrix (Fin n) (Fin n) ℝ) :
    weightedRayleighQuotient A (P * B * Pᵀ) Q = weightedRayleighQuotient A B (Q * P) := by
  rw [weightedRayleighQuotient_def, weightedRayleighQuotient_def, transpose_mul]
  calc (P * B * Pᵀ * Qᵀ * A * Q).trace
      = (P * (B * Pᵀ * Qᵀ * A * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = (B * Pᵀ * Qᵀ * A * Q * P).trace := trace_mul_comm P _
    _ = (B * (Pᵀ * Qᵀ) * A * (Q * P)).trace := by simp only [Matrix.mul_assoc]

/-- Orthogonal conjugation `P * B * Pᵀ` of the weight matrix leaves the image of the weighted
Rayleigh quotient over `O(n)` unchanged. -/
theorem image_weightedRayleighQuotient_orthogonalGroup_conj {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    weightedRayleighQuotient A (P * B * Pᵀ) ''
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      weightedRayleighQuotient A B ''
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  ext y
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q * P, Submonoid.mul_mem _ hQ hP,
      (weightedRayleighQuotient_conj_transpose A B P Q).symm⟩
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q * Pᵀ, Submonoid.mul_mem _ hQ (transpose_mem_orthogonalGroup hP), ?_⟩
    rw [weightedRayleighQuotient_conj_transpose, Matrix.mul_assoc,
      transpose_mul_of_mem_orthogonalGroup hP, mul_one]

/-- Orthogonal conjugation `P * B * Pᵀ` of the weight matrix preserves the supremum of the
weighted Rayleigh quotient over `O(n)`. -/
theorem sSup_weightedRayleighQuotient_orthogonalGroup_conj {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    sSup (weightedRayleighQuotient A (P * B * Pᵀ) ''
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))) =
      sSup (weightedRayleighQuotient A B ''
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))) := by
  rw [image_weightedRayleighQuotient_orthogonalGroup_conj hP]

private lemma weightedRayleighQuotient_eq_frobenius_inner (A N Q : Matrix (Fin n) (Fin n) ℝ) :
    weightedRayleighQuotient A N Q = ⟪Q, A * Q * N⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, real_conjTranspose, weightedRayleighQuotient_def]
  calc (N * Qᵀ * A * Q).trace
      = (N * (Qᵀ * A * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = (Qᵀ * A * Q * N).trace := trace_mul_comm N _
    _ = (Qᵀ * (A * Q * N)).trace := by simp only [Matrix.mul_assoc]

/-- Continuous linear functional `H ↦ ⟪G, H⟫_ℝ = \mathrm{tr}(G^T H)` induced by the Frobenius inner
product on `n × n` real matrices. -/
def frobeniusInnerCLM (G : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ ⟪G, H⟫_ℝ
      map_add' := fun X Y ↦ inner_add_right G X Y
      map_smul' := fun c X ↦ by
        change ⟪G, c • X⟫_ℝ = c • ⟪G, X⟫_ℝ
        rw [frobenius_inner_eq_trace_conjTranspose_mul,
          frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul, trace_smul] }
    ‖G‖
    fun H ↦ by
      change ‖⟪G, H⟫_ℝ‖ ≤ ‖G‖ * ‖H‖
      exact norm_inner_le_norm (𝕜 := ℝ) G H

@[simp, grind =]
theorem frobeniusInnerCLM_apply (G H : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusInnerCLM G H = ⟪G, H⟫_ℝ := by
  rfl

private lemma isLittleO_weightedRayleighQuotient {A N : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (fun H ↦ weightedRayleighQuotient A N (Q + H) - weightedRayleighQuotient A N Q -
      ⟪2 • (A * Q * N), H⟫_ℝ) =o[𝓝 (0 : Matrix (Fin n) (Fin n) ℝ)] fun H ↦ H := by
  have hrem (H : Matrix (Fin n) (Fin n) ℝ) :
      weightedRayleighQuotient A N (Q + H) - weightedRayleighQuotient A N Q -
        ⟪2 • (A * Q * N), H⟫_ℝ = weightedRayleighQuotient A N H := by
    rw [weightedRayleighQuotient_def, weightedRayleighQuotient_def, weightedRayleighQuotient_def,
      frobenius_inner_eq_trace_conjTranspose_mul, real_conjTranspose]
    simp only [transpose_add, transpose_mul, hA.eq, hN.eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, trace_add, two_smul]
    have hcross : (N * (Hᵀ * (A * Q))).trace = (N * (Qᵀ * (A * H))).trace := by
      calc (N * (Hᵀ * (A * Q))).trace
          = (N * (Hᵀ * (A * Q)))ᵀ.trace := (trace_transpose _).symm
        _ = (Qᵀ * (A * (H * N))).trace := by
          simp only [transpose_mul, transpose_transpose, hA.eq, hN.eq, Matrix.mul_assoc]
        _ = ((Qᵀ * A * H) * N).trace := by simp only [Matrix.mul_assoc]
        _ = (N * (Qᵀ * A * H)).trace := trace_mul_comm _ N
        _ = (N * (Qᵀ * (A * H))).trace := by simp only [Matrix.mul_assoc]
    rw [hcross]
    ring
  simp_rw [hrem]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set M : ℝ := ‖A‖ * ‖N‖ + 1
  have hM_pos : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin n) (Fin n) ℝ) (div_pos hc hM_pos)]
    with H hH
  have hH_lt : ‖H‖ < c / M := by simpa [Metric.mem_ball, dist_zero_right] using hH
  have hHM_le : ‖H‖ * M ≤ c := ((lt_div_iff₀ hM_pos).mp hH_lt).le
  calc ‖weightedRayleighQuotient A N H‖
      = ‖⟪H, A * H * N⟫_ℝ‖ := by rw [weightedRayleighQuotient_eq_frobenius_inner]
    _ ≤ ‖H‖ * ‖A * H * N‖ := norm_inner_le_norm H (A * H * N)
    _ ≤ ‖H‖ * (‖A * H‖ * ‖N‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le (A * H) N) (norm_nonneg H)
    _ ≤ ‖H‖ * (‖A‖ * ‖H‖ * ‖N‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_mul_le A H) (norm_nonneg N)) (norm_nonneg H)
    _ ≤ ‖H‖ * (M * ‖H‖) := by
      have hAN : ‖A‖ * ‖N‖ ≤ M := by linarith
      nlinarith [norm_nonneg H]
    _ = (‖H‖ * M) * ‖H‖ := by ring
    _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right hHM_le (norm_nonneg H)

/-- For symmetric matrices `A` and `N`, the Fréchet derivative of
`Q ↦ weightedRayleighQuotient A N Q` at `Q` is `frobeniusInnerCLM (2 • (A * Q * N))`. -/
theorem hasFDerivAt_weightedRayleighQuotient {A N : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm) (Q : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (weightedRayleighQuotient A N) (frobeniusInnerCLM (2 • (A * Q * N))) Q :=
  (@hasFDerivAt_iff_isLittleO_nhds_zero ℝ _ (Matrix (Fin n) (Fin n) ℝ)
    frobeniusNormedAddCommGroup frobeniusNormedSpace ℝ _ _
    (weightedRayleighQuotient A N) (frobeniusInnerCLM (2 • (A * Q * N))) Q).mpr
    (isLittleO_weightedRayleighQuotient hA hN Q)

/-- For symmetric matrices `A` and `N`, the Frobenius gradient of
`Q ↦ weightedRayleighQuotient A N Q` at `Q` is `2 • (A * Q * N)`. -/
theorem hasGradientAt_weightedRayleighQuotient {A N : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm) (Q : Matrix (Fin n) (Fin n) ℝ) :
    HasGradientAt (weightedRayleighQuotient A N) (2 • (A * Q * N)) Q := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  exact isLittleO_weightedRayleighQuotient hA hN Q

/-- For symmetric matrices `A` and `N`,
`gradient (weightedRayleighQuotient A N) Q = 2 • (A * Q * N)` with respect to the Frobenius inner
product. -/
@[simp]
theorem gradient_weightedRayleighQuotient {A N : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm) (Q : Matrix (Fin n) (Fin n) ℝ) :
    gradient (weightedRayleighQuotient A N) Q = 2 • (A * Q * N) :=
  (hasGradientAt_weightedRayleighQuotient hA hN Q).gradient

end RayleighQuotient

section SortedEigenvalues

variable {n : ℕ}

/-- The eigenvalues of a real symmetric `n × n` matrix `M` arranged in nonincreasing order
`λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{n-1}`, indexed by `Fin n`. -/
def sortedEigenvalues {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (i : Fin n) : ℝ :=
  (isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)

theorem sortedEigenvalues_def {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (i : Fin n) :
    sortedEigenvalues hM i =
      (isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i) := by
  rfl

/-- The sorted eigenvalues of a real symmetric matrix are nonincreasing (`Antitone`). -/
theorem sortedEigenvalues_antitone {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    Antitone (sortedEigenvalues hM) :=
  fun _ _ hij ↦ (isHermitian_iff_isSymm.mpr hM).eigenvalues₀_antitone (by simpa using hij)

private lemma ofFn_sortedEigenvalues {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    List.ofFn (sortedEigenvalues hM) = (M.charpoly.roots.map RCLike.re).sort (· ≥ ·) := by
  have hsort := (isHermitian_iff_isSymm.mpr hM).sort_roots_charpoly_eq_eigenvalues₀
  rw [hsort]
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp [sortedEigenvalues_def]

private lemma sortedEigenvalues_eq_of_charpoly_eq {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm) (hchar : M₁.charpoly = M₂.charpoly) :
    sortedEigenvalues hM₁ = sortedEigenvalues hM₂ := by
  rw [← List.ofFn_inj, ofFn_sortedEigenvalues hM₁, ofFn_sortedEigenvalues hM₂, hchar]

/-- If `d : Fin n → ℝ` is nonincreasing (`Antitone d`), the sorted eigenvalues of
`Matrix.diagonal d` coincide with `d`. -/
@[simp]
theorem sortedEigenvalues_diagonal_of_antitone {d : Fin n → ℝ} (hd : Antitone d) :
    sortedEigenvalues (isSymm_diagonal d) = d := by
  rw [← List.ofFn_inj, ofFn_sortedEigenvalues]
  have hroots : (Matrix.diagonal d).charpoly.roots = Multiset.ofList (List.ofFn d) := by
    rw [charpoly_diagonal, Polynomial.roots_prod _ _
      (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp [Fin.univ_val_map, List.ofFn_eq_map]
  have hre : (RCLike.re : ℝ → ℝ) = id := by
    ext x
    simp
  rw [hroots, hre, Multiset.map_id, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hd.sortedGE_ofFn

private lemma isSymm_orthogonal_conj {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (P : Matrix (Fin n) (Fin n) ℝ) : (Pᵀ * M * P).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]

private lemma sortedEigenvalues_orthogonal_conj {M P : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    sortedEigenvalues (isSymm_orthogonal_conj hM P) = sortedEigenvalues hM := by
  apply sortedEigenvalues_eq_of_charpoly_eq
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    mul_transpose_of_mem_orthogonalGroup hP, one_mul]

/-- Every real symmetric `n × n` matrix `M` can be orthogonally diagonalized with its sorted
eigenvalues in descending order along the diagonal:
`Pᵀ * M * P = Matrix.diagonal (sortedEigenvalues hM)` for some
`P ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem exists_mem_orthogonalGroup_conj_eq_diagonal_sortedEigenvalues
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    ∃ P ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      Pᵀ * M * P = Matrix.diagonal (sortedEigenvalues hM) := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hT : M.toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hM)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let b := hT.eigenvectorBasis hn
  let P : Matrix (Fin n) (Fin n) ℝ := e.toBasis.toMatrix b.toBasis
  have hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    e.toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨P, hP, ?_⟩
  have hP_entry (k j : Fin n) : P k j = (b j).ofLp k := by
    simp [P, e, Module.Basis.toMatrix_apply]
  have hMP_entry (k j : Fin n) : (M * P) k j = hT.eigenvalues hn j * (b j).ofLp k := by
    have heig := congr_arg (fun v ↦ v.ofLp k) (hT.apply_eigenvectorBasis hn j)
    rw [toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at heig
    calc (M * P) k j
        = ∑ l : Fin n, M k l * (b j).ofLp l := by simp only [Matrix.mul_apply, hP_entry]
      _ = (M *ᵥ (b j).ofLp) k := rfl
      _ = hT.eigenvalues hn j * (b j).ofLp k := heig
  have hdiag : Pᵀ * M * P = Matrix.diagonal (hT.eigenvalues hn) := by
    rw [Matrix.mul_assoc]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, hP_entry, hMP_entry, Matrix.diagonal_apply]
    have hinner : ∑ k : Fin n, (b i).ofLp k * (b j).ofLp k = if i = j then 1 else 0 := by
      have hortho := orthonormal_iff_ite.mp b.orthonormal i j
      simpa [PiLp.inner_apply, mul_comm] using hortho
    calc (∑ k : Fin n, (b i).ofLp k * (hT.eigenvalues hn j * (b j).ofLp k))
        = hT.eigenvalues hn j * ∑ k : Fin n, (b i).ofLp k * (b j).ofLp k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = if i = j then hT.eigenvalues hn i else 0 := by
          rw [hinner]
          split_ifs with hij
          · subst hij; ring
          · ring
  have heval : hT.eigenvalues hn = sortedEigenvalues hM := by
    rw [← List.ofFn_inj, ← hT.sort_roots_charpoly_eq_eigenvalues hn, ofFn_sortedEigenvalues hM]
    have htoM : M.toEuclideanLin.toMatrix e.toBasis e.toBasis = M := by
      rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    rw [← M.toEuclideanLin.charpoly_toMatrix e.toBasis, htoM]
  rw [hdiag, heval]

end SortedEigenvalues

section WielandtHoffman

variable {n : ℕ}

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ) :
    ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    real_conjTranspose]

private lemma frobenius_norm_sq_eq_sum_sq {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ) :
    ‖X‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin k, X i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

private lemma frobenius_norm_sq_mul_orthogonal_left {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖P * X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ Pᵀ P,
    transpose_mul_of_mem_orthogonalGroup hP, mul_one]

private lemma frobenius_norm_sq_mul_orthogonal_right {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖X * P‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← frobenius_norm_transpose (X * P), transpose_mul,
    frobenius_norm_sq_mul_orthogonal_left (transpose_mem_orthogonalGroup hP),
    frobenius_norm_transpose]

private lemma frobenius_norm_sq_diagonal (d : Fin n → ℝ) :
    ‖Matrix.diagonal d‖ ^ 2 = ∑ i : Fin n, d i ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, diagonal_transpose, diagonal_mul_diagonal,
    trace_diagonal]
  simp_rw [sq]

private lemma frobenius_norm_sq_eq_sum_sortedEigenvalues_sq {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    ‖M‖ ^ 2 = ∑ i : Fin n, sortedEigenvalues hM i ^ 2 := by
  obtain ⟨P, hP, hdiag⟩ := exists_mem_orthogonalGroup_conj_eq_diagonal_sortedEigenvalues hM
  rw [← frobenius_norm_sq_mul_orthogonal_left (transpose_mem_orthogonalGroup hP) M,
    ← frobenius_norm_sq_mul_orthogonal_right hP (Pᵀ * M), hdiag, frobenius_norm_sq_diagonal]

/-- **Wielandt–Hoffman inequality** for real symmetric matrices: the sum of squared differences of
their decreasingly sorted eigenvalues is at most the squared Frobenius norm `‖M - N‖ ^ 2`. -/
theorem sum_sq_sortedEigenvalues_sub_le_frobenius_norm_sub_sq
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm) :
    ∑ i : Fin n, (sortedEigenvalues hM i - sortedEigenvalues hN i) ^ 2 ≤ ‖M - N‖ ^ 2 := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hsum : ∑ i : Fin n, (sortedEigenvalues hM i - sortedEigenvalues hN i) ^ 2 =
      ∑ j : Fin (Fintype.card (Fin n)),
        ((isHermitian_iff_isSymm.mpr hM).eigenvalues₀ j -
          (isHermitian_iff_isSymm.mpr hN).eigenvalues₀ j) ^ 2 :=
    Equiv.sum_comp e fun j ↦
      ((isHermitian_iff_isSymm.mpr hM).eigenvalues₀ j -
        (isHermitian_iff_isSymm.mpr hN).eigenvalues₀ j) ^ 2
  rw [hsum]
  exact (isHermitian_iff_isSymm.mpr hM).sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq
    (isHermitian_iff_isSymm.mpr hN)

/-! ### Simultaneous ordered diagonalization core for equality in Wielandt–Hoffman -/

private lemma fin_apply_eq_last_add_sum_gaps {m : ℕ} (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    x i = x (Fin.last m) +
      ∑ r : Fin m, if i ≤ r.castSucc then x r.castSucc - x r.succ else 0 := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast r ih =>
    have hsplit : (∑ k : Fin m, if r.castSucc ≤ k.castSucc then x k.castSucc - x k.succ else 0) =
        (x r.castSucc - x r.succ) +
          ∑ k : Fin m, if r.succ ≤ k.castSucc then x k.castSucc - x k.succ else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [le_refl, ↓reduceIte]
      have hrest : (∑ k ∈ Finset.univ.erase r,
            if r.castSucc ≤ k.castSucc then x k.castSucc - x k.succ else 0) =
          ∑ k ∈ Finset.univ.erase r,
            if r.succ ≤ k.castSucc then x k.castSucc - x k.succ else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ r := Finset.ne_of_mem_erase hk
        have hiff : r.castSucc ≤ k.castSucc ↔ r.succ ≤ k.castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
          omega
        simp only [hiff]
      rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hfalse : ¬ (r.succ ≤ r.castSucc) := by
        simp [Fin.le_def]
      simp [hfalse]
    rw [hsplit]
    linarith

private lemma orthogonal_row_sum_sq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (i : Fin m) :
    ∑ j : Fin m, Q i j ^ 2 = 1 := by
  have h := congr_fun (congr_fun (mul_transpose_of_mem_orthogonalGroup hQ) i) i
  simpa [Matrix.mul_apply, sq] using h

private lemma orthogonal_col_sum_sq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (j : Fin m) :
    ∑ i : Fin m, Q i j ^ 2 = 1 := by
  have h := congr_fun (congr_fun (transpose_mul_of_mem_orthogonalGroup hQ) j) j
  simpa [Matrix.mul_apply, sq] using h

private lemma prefix_block_sum_sq_le_min {m : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (r s : Fin m) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i ≤ r.castSucc ∧ j ≤ s.castSucc then Q i j ^ 2 else 0) ≤
      ∑ i : Fin (m + 1), if i ≤ min r.castSucc s.castSucc then (1 : ℝ) else 0 := by
  rcases le_total r s with hrs | hsr
  · have hmin : min r.castSucc s.castSucc = r.castSucc :=
      min_eq_left (Fin.castSucc_le_castSucc_iff.mpr hrs)
    rw [hmin]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ≤ r.castSucc
    · simp only [hi, true_and, ↓reduceIte]
      calc (∑ j : Fin (m + 1), if j ≤ s.castSucc then Q i j ^ 2 else 0)
          ≤ ∑ j : Fin (m + 1), Q i j ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact sq_nonneg _
        _ = 1 := orthogonal_row_sum_sq hQ i
    · simp [hi]
  · have hmin : min r.castSucc s.castSucc = s.castSucc :=
      min_eq_right (Fin.castSucc_le_castSucc_iff.mpr hsr)
    rw [hmin, Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ≤ s.castSucc
    · simp only [hj, and_true, ↓reduceIte]
      calc (∑ i : Fin (m + 1), if i ≤ r.castSucc then Q i j ^ 2 else 0)
          ≤ ∑ i : Fin (m + 1), Q i j ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact sq_nonneg _
        _ = 1 := orthogonal_col_sum_sq hQ j
    · simp [hj]

private lemma gap_identity_orthogonal {m : ℕ} {lmb mu : Fin (m + 1) → ℝ}
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    (∑ i : Fin (m + 1), lmb i * mu i) -
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (lmb i * mu j)) =
      ∑ r : Fin m, ∑ s : Fin m,
        (lmb r.castSucc - lmb r.succ) * (mu s.castSucc - mu s.succ) *
          ((∑ i : Fin (m + 1), if i ≤ min r.castSucc s.castSucc then (1 : ℝ) else 0) -
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              if i ≤ r.castSucc ∧ j ≤ s.castSucc then Q i j ^ 2 else 0)) := by
  set c₁ := lmb (Fin.last m)
  set c₂ := mu (Fin.last m)
  set Δ₁ : Fin m → ℝ := fun r ↦ lmb r.castSucc - lmb r.succ
  set Δ₂ : Fin m → ℝ := fun s ↦ mu s.castSucc - mu s.succ
  have hlmb_eq (i : Fin (m + 1)) :
      lmb i - c₁ = ∑ r : Fin m, if i ≤ r.castSucc then Δ₁ r else 0 := by
    have h := fin_apply_eq_last_add_sum_gaps lmb i
    linarith
  have hmu_eq (j : Fin (m + 1)) :
      mu j - c₂ = ∑ s : Fin m, if j ≤ s.castSucc then Δ₂ s else 0 := by
    have h := fin_apply_eq_last_add_sum_gaps mu j
    linarith
  have hshift :
      (∑ i : Fin (m + 1), lmb i * mu i) -
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (lmb i * mu j)) =
        (∑ i : Fin (m + 1), (lmb i - c₁) * (mu i - c₂)) -
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            Q i j ^ 2 * ((lmb i - c₁) * (mu j - c₂))) := by
    have hrow : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (lmb i * c₂) =
        ∑ i : Fin (m + 1), lmb i * c₂ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, orthogonal_row_sum_sq hQ i, one_mul]
    have hcol : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (c₁ * mu j) =
        ∑ j : Fin (m + 1), c₁ * mu j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, orthogonal_col_sum_sq hQ j, one_mul]
    have hconst : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (c₁ * c₂) =
        ∑ _i : Fin (m + 1), c₁ * c₂ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, orthogonal_row_sum_sq hQ i, one_mul]
    have hexp1 : ∑ i : Fin (m + 1), (lmb i - c₁) * (mu i - c₂) =
        (∑ i : Fin (m + 1), lmb i * mu i) - (∑ i : Fin (m + 1), lmb i * c₂) -
          (∑ i : Fin (m + 1), c₁ * mu i) + (∑ _i : Fin (m + 1), c₁ * c₂) := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    have hexp2 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          Q i j ^ 2 * ((lmb i - c₁) * (mu j - c₂)) =
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (lmb i * mu j)) -
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (lmb i * c₂)) -
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (c₁ * mu j)) +
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (c₁ * c₂)) := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hexp1, hexp2, hrow, hcol, hconst]
    ring
  rw [hshift]
  have hterm1 : ∑ i : Fin (m + 1), (lmb i - c₁) * (mu i - c₂) =
      ∑ r : Fin m, ∑ s : Fin m, Δ₁ r * Δ₂ s *
        (∑ i : Fin (m + 1), if i ≤ min r.castSucc s.castSucc then (1 : ℝ) else 0) := by
    simp_rw [hlmb_eq, hmu_eq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [le_min_iff]
    by_cases hr : i ≤ r.castSucc <;> by_cases hs : i ≤ s.castSucc <;> simp [hr, hs]
  have hswap (f : Fin (m + 1) → Fin (m + 1) → Fin m → Fin m → ℝ) :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ r : Fin m, ∑ s : Fin m, f i j r s) =
        ∑ r : Fin m, ∑ s : Fin m, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), f i j r s := by
    rw [Finset.sum_comm]
    have h1 : (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), ∑ r : Fin m, ∑ s : Fin m, f i j r s) =
        ∑ j : Fin (m + 1), ∑ r : Fin m, ∑ s : Fin m, ∑ i : Fin (m + 1), f i j r s := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  have hterm2 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        Q i j ^ 2 * ((lmb i - c₁) * (mu j - c₂)) =
      ∑ r : Fin m, ∑ s : Fin m, Δ₁ r * Δ₂ s *
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i ≤ r.castSucc ∧ j ≤ s.castSucc then Q i j ^ 2 else 0) := by
    simp_rw [hlmb_eq, hmu_eq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hr : i ≤ r.castSucc
    · by_cases hs : j ≤ s.castSucc
      · simp only [hr, hs, and_self, ↓reduceIte]
        ring
      · simp [hr, hs]
    · simp [hr]
  rw [hterm1, hterm2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma orthogonal_apply_eq_zero_of_gap {m : ℕ} {lmb mu : Fin (m + 1) → ℝ}
    (hlmb : Antitone lmb) (hmu : Antitone mu)
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (heq : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (lmb i * mu j) =
      ∑ i : Fin (m + 1), lmb i * mu i)
    {r s : Fin m} (hrs : r ≤ s) (hr : lmb r.succ < lmb r.castSucc)
    (hs : mu s.succ < mu s.castSucc) {i j : Fin (m + 1)}
    (hi : i ≤ r.castSucc) (hj : s.castSucc < j) : Q i j = 0 := by
  have hgap0 : ∑ r' : Fin m, ∑ s' : Fin m,
      (lmb r'.castSucc - lmb r'.succ) * (mu s'.castSucc - mu s'.succ) *
        ((∑ a : Fin (m + 1), if a ≤ min r'.castSucc s'.castSucc then (1 : ℝ) else 0) -
          (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            if a ≤ r'.castSucc ∧ b ≤ s'.castSucc then Q a b ^ 2 else 0)) = 0 := by
    have h := gap_identity_orthogonal (lmb := lmb) (mu := mu) hQ
    linarith
  have hnn_outer : ∀ r' ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ ∑ s' : Fin m,
        (lmb r'.castSucc - lmb r'.succ) * (mu s'.castSucc - mu s'.succ) *
          ((∑ a : Fin (m + 1), if a ≤ min r'.castSucc s'.castSucc then (1 : ℝ) else 0) -
            (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              if a ≤ r'.castSucc ∧ b ≤ s'.castSucc then Q a b ^ 2 else 0)) := by
    intro r' _
    refine Finset.sum_nonneg fun s' _ ↦ mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact sub_nonneg.mpr (hlmb r'.castSucc_le_succ)
    · exact sub_nonneg.mpr (hmu s'.castSucc_le_succ)
    · exact sub_nonneg.mpr (prefix_block_sum_sq_le_min hQ r' s')
  have hr_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn_outer).mp hgap0 r (Finset.mem_univ r)
  have hnn_inner : ∀ s' ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ (lmb r.castSucc - lmb r.succ) * (mu s'.castSucc - mu s'.succ) *
        ((∑ a : Fin (m + 1), if a ≤ min r.castSucc s'.castSucc then (1 : ℝ) else 0) -
          (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            if a ≤ r.castSucc ∧ b ≤ s'.castSucc then Q a b ^ 2 else 0)) := by
    intro s' _
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact sub_nonneg.mpr (hlmb r.castSucc_le_succ)
    · exact sub_nonneg.mpr (hmu s'.castSucc_le_succ)
    · exact sub_nonneg.mpr (prefix_block_sum_sq_le_min hQ r s')
  have hrs_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn_inner).mp hr_zero s (Finset.mem_univ s)
  have hpos : 0 < (lmb r.castSucc - lmb r.succ) * (mu s.castSucc - mu s.succ) :=
    mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs)
  have hblock_eq :
      (∑ a : Fin (m + 1), if a ≤ min r.castSucc s.castSucc then (1 : ℝ) else 0) -
        (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          if a ≤ r.castSucc ∧ b ≤ s.castSucc then Q a b ^ 2 else 0) = 0 :=
    (mul_eq_zero.mp hrs_zero).resolve_left hpos.ne'
  have hmin : min r.castSucc s.castSucc = r.castSucc :=
    min_eq_left (Fin.castSucc_le_castSucc_iff.mpr hrs)
  rw [hmin, ← Finset.sum_sub_distrib] at hblock_eq
  have hrow_nn : ∀ a ∈ (Finset.univ : Finset (Fin (m + 1))),
      0 ≤ (if a ≤ r.castSucc then (1 : ℝ) else 0) -
        (∑ b : Fin (m + 1), if a ≤ r.castSucc ∧ b ≤ s.castSucc then Q a b ^ 2 else 0) := by
    intro a _
    by_cases ha : a ≤ r.castSucc
    · simp only [ha, true_and, ↓reduceIte, sub_nonneg]
      calc (∑ b : Fin (m + 1), if b ≤ s.castSucc then Q a b ^ 2 else 0)
          ≤ ∑ b : Fin (m + 1), Q a b ^ 2 := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact sq_nonneg _
        _ = 1 := orthogonal_row_sum_sq hQ a
    · simp [ha]
  have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg hrow_nn).mp hblock_eq i (Finset.mem_univ i)
  simp only [hi, true_and, ↓reduceIte] at hi_zero
  have htail_zero : ∑ b : Fin (m + 1), (if b ≤ s.castSucc then 0 else Q i b ^ 2) = 0 := by
    have hsplit : ∑ b : Fin (m + 1), Q i b ^ 2 =
        (∑ b : Fin (m + 1), if b ≤ s.castSucc then Q i b ^ 2 else 0) +
          ∑ b : Fin (m + 1), if b ≤ s.castSucc then 0 else Q i b ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> ring
    rw [orthogonal_row_sum_sq hQ i] at hsplit
    linarith
  have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by split_ifs <;> positivity).mp
    htail_zero j (Finset.mem_univ j)
  have hnot_le : ¬ j ≤ s.castSucc := not_le.mpr hj
  simp only [hnot_le, ↓reduceIte] at hj_zero
  exact sq_eq_zero_iff.mp hj_zero

private def finSplitEquiv {m p : ℕ} (hp : p ≤ m) : Fin p ⊕ Fin (m - p) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hp))

private lemma finSplitEquiv_inl_val {m p : ℕ} (hp : p ≤ m) (a : Fin p) :
    (finSplitEquiv hp (Sum.inl a)).val = a.val := by
  simp [finSplitEquiv]

private lemma finSplitEquiv_inr_val {m p : ℕ} (hp : p ≤ m) (b : Fin (m - p)) :
    (finSplitEquiv hp (Sum.inr b)).val = p + b.val := by
  simp [finSplitEquiv]

private def blockDiagSplit {m p : ℕ} (hp : p ≤ m) (A : Matrix (Fin p) (Fin p) ℝ)
    (D : Matrix (Fin (m - p)) (Fin (m - p)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.fromBlocks A 0 0 D).submatrix (finSplitEquiv hp).symm (finSplitEquiv hp).symm

private lemma blockDiagSplit_mem_orthogonalGroup {m p : ℕ} (hp : p ≤ m)
    {A : Matrix (Fin p) (Fin p) ℝ} {D : Matrix (Fin (m - p)) (Fin (m - p)) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hD : D ∈ Matrix.orthogonalGroup (Fin (m - p)) ℝ) :
    blockDiagSplit hp A D ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [blockDiagSplit, submatrix_equiv_mem_unitary, mem_orthogonalGroup_iff,
    fromBlocks_transpose, fromBlocks_multiply]
  simp [mul_transpose_of_mem_orthogonalGroup hA, mul_transpose_of_mem_orthogonalGroup hD]

private lemma blockDiagSplit_transpose {m p : ℕ} (hp : p ≤ m)
    (A : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin (m - p)) (Fin (m - p)) ℝ) :
    (blockDiagSplit hp A D)ᵀ = blockDiagSplit hp Aᵀ Dᵀ := by
  have htr : (Matrix.fromBlocks A 0 0 D)ᵀ = Matrix.fromBlocks Aᵀ 0 0 Dᵀ := by
    simp [fromBlocks_transpose]
  rw [blockDiagSplit, blockDiagSplit, ← htr]
  rfl

private lemma blockDiagSplit_mul {m p : ℕ} (hp : p ≤ m)
    (A₁ A₂ : Matrix (Fin p) (Fin p) ℝ)
    (D₁ D₂ : Matrix (Fin (m - p)) (Fin (m - p)) ℝ) :
    blockDiagSplit hp A₁ D₁ * blockDiagSplit hp A₂ D₂ =
      blockDiagSplit hp (A₁ * A₂) (D₁ * D₂) := by
  simp [blockDiagSplit, submatrix_mul_equiv, fromBlocks_multiply]

private lemma blockDiagSplit_diagonal {m p : ℕ} (hp : p ≤ m) (d : Fin m → ℝ) :
    Matrix.diagonal d = blockDiagSplit hp
      (Matrix.diagonal fun a ↦ d (finSplitEquiv hp (Sum.inl a)))
      (Matrix.diagonal fun b ↦ d (finSplitEquiv hp (Sum.inr b))) := by
  have hd : Matrix.diagonal (d ∘ finSplitEquiv hp) =
      Matrix.fromBlocks
        (Matrix.diagonal fun a ↦ d (finSplitEquiv hp (Sum.inl a))) 0 0
        (Matrix.diagonal fun b ↦ d (finSplitEquiv hp (Sum.inr b))) := by
    ext x y
    cases x <;> cases y <;> simp [Matrix.diagonal_apply]
  rw [blockDiagSplit, ← hd]
  ext i j
  simp [Matrix.diagonal_apply]

private lemma blockDiagSplit_commute_diagonal {m p : ℕ} (hp : p ≤ m)
    {A : Matrix (Fin p) (Fin p) ℝ} {D : Matrix (Fin (m - p)) (Fin (m - p)) ℝ}
    {d : Fin m → ℝ}
    (hA : A * Matrix.diagonal (fun a ↦ d (finSplitEquiv hp (Sum.inl a))) =
      Matrix.diagonal (fun a ↦ d (finSplitEquiv hp (Sum.inl a))) * A)
    (hD : D * Matrix.diagonal (fun b ↦ d (finSplitEquiv hp (Sum.inr b))) =
      Matrix.diagonal (fun b ↦ d (finSplitEquiv hp (Sum.inr b))) * D) :
    blockDiagSplit hp A D * Matrix.diagonal d = Matrix.diagonal d * blockDiagSplit hp A D := by
  conv_lhs => rw [blockDiagSplit_diagonal hp d]
  conv_rhs => rw [blockDiagSplit_diagonal hp d]
  rw [blockDiagSplit_mul, blockDiagSplit_mul, hA, hD]

private lemma orthogonal_offDiag_eq_zero_of_diag_eq_one {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) {i : Fin m} (hi : Q i i = 1) :
    (∀ j : Fin m, j ≠ i → Q i j = 0) ∧ (∀ l : Fin m, l ≠ i → Q l i = 0) := by
  constructor
  · intro j hji
    have hrow := orthogonal_row_sum_sq hQ i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, one_pow] at hrow
    have hrest : ∑ b ∈ Finset.univ.erase i, Q i b ^ 2 = 0 := by linarith
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (Q i b)).mp hrest j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    exact sq_eq_zero_iff.mp hj0
  · intro l hli
    have hcol := orthogonal_col_sum_sq hQ i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, one_pow] at hcol
    have hrest : ∑ a ∈ Finset.univ.erase i, Q a i ^ 2 = 0 := by linarith
    have hl0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg (Q a i)).mp hrest l
      (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩)
    exact sq_eq_zero_iff.mp hl0

private lemma sum_sq_mul_eq_trace_diag {m : ℕ} (lmb mu : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, X i j ^ 2 * (lmb i * mu j)) =
      (Matrix.diagonal lmb * X * Matrix.diagonal mu * Xᵀ).trace := by
  simp only [trace, diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_diagonal, diagonal_mul, transpose_apply]
  ring

private lemma exists_orthogonal_diag_one_prefix {m k p : ℕ} (hkp : k ≤ p) (hpm : p ≤ m + 1)
    {mu : Fin (m + 1) → ℝ}
    (hmu_const : ∀ a : Fin p, mu (finSplitEquiv hpm (Sum.inl a)) = mu 0)
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hQ_zero : ∀ i j : Fin (m + 1), i.val < k → p ≤ j.val → Q i j = 0) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      R * Matrix.diagonal mu = Matrix.diagonal mu * R ∧
      ∀ a : Fin k,
        (Q * R) (finSplitEquiv (hkp.trans hpm) (Sum.inl a))
          (finSplitEquiv (hkp.trans hpm) (Sum.inl a)) = 1 := by
  have hkm : k ≤ m + 1 := hkp.trans hpm
  let v : Fin p → EuclideanSpace ℝ (Fin p) := fun a ↦
    WithLp.toLp 2 fun c : Fin p ↦
      Q (finSplitEquiv hpm (Sum.inl a)) (finSplitEquiv hpm (Sum.inl c))
  let sSet : Set (Fin p) := {a : Fin p | a.val < k}
  have hv_ortho : Orthonormal ℝ (sSet.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    have ha₁' : a₁.val < k := ha₁
    have ha₂' : a₂.val < k := ha₂
    let i₁ : Fin (m + 1) := finSplitEquiv hpm (Sum.inl a₁)
    let i₂ : Fin (m + 1) := finSplitEquiv hpm (Sum.inl a₂)
    have hi₁ : i₁.val < k := by simpa [i₁, finSplitEquiv_inl_val] using ha₁'
    have hi₂ : i₂.val < k := by simpa [i₂, finSplitEquiv_inl_val] using ha₂'
    have hfull : ∑ j : Fin (m + 1), Q i₁ j * Q i₂ j = if a₁ = a₂ then 1 else 0 := by
      have hortho := congr_fun (congr_fun (mul_transpose_of_mem_orthogonalGroup hQ) i₁) i₂
      have hinj : i₁ = i₂ ↔ a₁ = a₂ := by simp [i₁, i₂]
      simpa [Matrix.mul_apply, Matrix.one_apply, hinj] using hortho
    rw [← (finSplitEquiv hpm).sum_comp, Fintype.sum_sum_type] at hfull
    have hright : ∑ b : Fin (m + 1 - p),
        Q i₁ (finSplitEquiv hpm (Sum.inr b)) * Q i₂ (finSplitEquiv hpm (Sum.inr b)) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hjb : p ≤ (finSplitEquiv hpm (Sum.inr b)).val := by
        rw [finSplitEquiv_inr_val]; omega
      rw [hQ_zero i₁ _ hi₁ hjb, zero_mul]
    rw [hright, add_zero] at hfull
    calc ⟪v a₁, v a₂⟫_ℝ
        = ∑ c : Fin p, Q i₁ (finSplitEquiv hpm (Sum.inl c)) *
            Q i₂ (finSplitEquiv hpm (Sum.inl c)) := by
          simp [v, i₁, i₂, PiLp.inner_apply, mul_comm]
      _ = if a₁ = a₂ then 1 else 0 := hfull
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let e_p := EuclideanSpace.basisFun (Fin p) ℝ
  let R₀ : Matrix (Fin p) (Fin p) ℝ := e_p.toBasis.toMatrix b.toBasis
  have hR₀_orth : R₀ ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    e_p.toMatrix_orthonormalBasis_mem_unitary b
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := blockDiagSplit hpm R₀ 1
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
    blockDiagSplit_mem_orthogonalGroup hpm hR₀_orth (Submonoid.one_mem _)
  refine ⟨R, hR_orth, ?_, fun a ↦ ?_⟩
  · refine blockDiagSplit_commute_diagonal hpm ?_ (by simp)
    have hconst : (fun a : Fin p ↦ mu (finSplitEquiv hpm (Sum.inl a))) =
        Function.const (Fin p) (mu 0) := funext hmu_const
    rw [hconst]
    ext a₁ a₂
    simp [mul_diagonal, diagonal_mul, mul_comm]
  · let a_p : Fin p := ⟨a.val, Nat.lt_of_lt_of_le a.isLt hkp⟩
    let i : Fin (m + 1) := finSplitEquiv hkm (Sum.inl a)
    have hi_eq : i = finSplitEquiv hpm (Sum.inl a_p) := by
      ext
      simp [i, a_p, finSplitEquiv_inl_val]
    have hi_lt : i.val < k := by simp [i, finSplitEquiv_inl_val]
    change ∑ l : Fin (m + 1), Q i l * R l i = 1
    rw [← (finSplitEquiv hpm).sum_comp, Fintype.sum_sum_type]
    have htail : ∑ d : Fin (m + 1 - p),
        Q i (finSplitEquiv hpm (Sum.inr d)) * R (finSplitEquiv hpm (Sum.inr d)) i = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hd_ge : p ≤ (finSplitEquiv hpm (Sum.inr d)).val := by
        rw [finSplitEquiv_inr_val]; omega
      rw [hQ_zero i _ hi_lt hd_ge, zero_mul]
    rw [htail, add_zero]
    have hhead : ∑ c : Fin p,
          Q i (finSplitEquiv hpm (Sum.inl c)) * R (finSplitEquiv hpm (Sum.inl c)) i =
        ∑ c : Fin p,
          Q i (finSplitEquiv hpm (Sum.inl c)) * Q i (finSplitEquiv hpm (Sum.inl c)) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      congr 1
      have hR_entry : R (finSplitEquiv hpm (Sum.inl c)) i = R₀ c a_p := by
        rw [hi_eq]; simp [R, blockDiagSplit]
      have hR₀_entry : R₀ c a_p = (b a_p).ofLp c := by
        simp [R₀, e_p, Module.Basis.toMatrix_apply]
      rw [hR_entry, hR₀_entry, hb a_p a.isLt]
      simp [v, ← hi_eq]
    rw [hhead]
    have hrow := orthogonal_row_sum_sq hQ i
    rw [← (finSplitEquiv hpm).sum_comp, Fintype.sum_sum_type] at hrow
    have hrow_tail : ∑ d : Fin (m + 1 - p), Q i (finSplitEquiv hpm (Sum.inr d)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hd_ge : p ≤ (finSplitEquiv hpm (Sum.inr d)).val := by
        rw [finSplitEquiv_inr_val]; omega
      rw [hQ_zero i _ hi_lt hd_ge, sq, zero_mul]
    rw [hrow_tail, add_zero] at hrow
    simpa [sq] using hrow

private lemma orthogonal_eq_blockDiagSplit_one {m k : ℕ} (hkm : k ≤ m + 1)
    {Q' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ'_orth : Q' ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hQ'_diag : ∀ a : Fin k,
      Q' (finSplitEquiv hkm (Sum.inl a)) (finSplitEquiv hkm (Sum.inl a)) = 1) :
    ∃ Q'' ∈ Matrix.orthogonalGroup (Fin (m + 1 - k)) ℝ,
      Q' = blockDiagSplit hkm 1 Q'' := by
  let Q'' : Matrix (Fin (m + 1 - k)) (Fin (m + 1 - k)) ℝ :=
    Matrix.of fun d₁ d₂ ↦
      Q' (finSplitEquiv hkm (Sum.inr d₁)) (finSplitEquiv hkm (Sum.inr d₂))
  have hQ'_block : Q' = blockDiagSplit hkm 1 Q'' := by
    have hsub : Q'.submatrix (finSplitEquiv hkm) (finSplitEquiv hkm) =
        Matrix.fromBlocks 1 0 0 Q'' := by
      ext x y
      cases x with
      | inl a =>
        cases y with
        | inl a' =>
          by_cases ha : a = a'
          · subst ha; simpa using hQ'_diag a
          · have hoff := (orthogonal_offDiag_eq_zero_of_diag_eq_one hQ'_orth (hQ'_diag a)).1
              (finSplitEquiv hkm (Sum.inl a')) (by simpa using Ne.symm ha)
            simpa [Matrix.one_apply, ha] using hoff
        | inr d =>
          have hoff := (orthogonal_offDiag_eq_zero_of_diag_eq_one hQ'_orth (hQ'_diag a)).1
            (finSplitEquiv hkm (Sum.inr d)) (by simp)
          simpa using hoff
      | inr d =>
        cases y with
        | inl a' =>
          have hoff := (orthogonal_offDiag_eq_zero_of_diag_eq_one hQ'_orth (hQ'_diag a')).2
            (finSplitEquiv hkm (Sum.inr d)) (by simp)
          simpa using hoff
        | inr d' => simp [Q'']
    rw [blockDiagSplit, ← hsub]
    ext i j
    simp
  refine ⟨Q'', ?_, hQ'_block⟩
  have hmem : blockDiagSplit hkm 1 Q'' ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
    rwa [← hQ'_block]
  rw [blockDiagSplit, submatrix_equiv_mem_unitary, mem_orthogonalGroup_iff,
    fromBlocks_transpose, fromBlocks_multiply] at hmem
  rw [mem_orthogonalGroup_iff]
  ext d₁ d₂
  have hentry := congr_fun (congr_fun hmem (Sum.inr d₁)) (Sum.inr d₂)
  simpa [Matrix.one_apply] using hentry

private lemma step_r_le_s {m : ℕ}
    (ih : ∀ n' < m + 1, ∀ (lmb' mu' : Fin n' → ℝ), Antitone lmb' → Antitone mu' →
      ∀ Q'' ∈ Matrix.orthogonalGroup (Fin n') ℝ,
        (∑ a : Fin n', ∑ b : Fin n', Q'' a b ^ 2 * (lmb' a * mu' b) =
          ∑ a : Fin n', lmb' a * mu' a) →
        ∃ U V : Matrix (Fin n') (Fin n') ℝ,
          U ∈ Matrix.orthogonalGroup (Fin n') ℝ ∧
          V ∈ Matrix.orthogonalGroup (Fin n') ℝ ∧
          U * Matrix.diagonal lmb' = Matrix.diagonal lmb' * U ∧
          V * Matrix.diagonal mu' = Matrix.diagonal mu' * V ∧
          Q'' = U * Vᵀ)
    {lmb mu : Fin (m + 1) → ℝ} (hlmb : Antitone lmb) (hmu : Antitone mu)
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (heq : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q i j ^ 2 * (lmb i * mu j) =
      ∑ i : Fin (m + 1), lmb i * mu i)
    {r₀ s₀ : Fin m} (hrs : r₀ ≤ s₀)
    (hr₀_jump : lmb r₀.succ < lmb r₀.castSucc)
    (hs₀_const : ∀ j : Fin (m + 1), j ≤ s₀.castSucc → mu j = mu 0)
    (hs₀_jump : mu s₀.succ < mu s₀.castSucc) :
    ∃ U V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      U ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ ∧
      U * Matrix.diagonal lmb = Matrix.diagonal lmb * U ∧
      V * Matrix.diagonal mu = Matrix.diagonal mu * V ∧
      Q = U * Vᵀ := by
  set k : ℕ := r₀.val + 1
  set p : ℕ := s₀.val + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hkp : k ≤ p := Nat.succ_le_succ hrs
  have hpm : p ≤ m + 1 := Nat.succ_le_succ s₀.isLt.le
  have hkm : k ≤ m + 1 := hkp.trans hpm
  have hQ_zero (i j : Fin (m + 1)) (hi : i.val < k) (hj : p ≤ j.val) : Q i j = 0 := by
    refine orthogonal_apply_eq_zero_of_gap hlmb hmu hQ heq hrs hr₀_jump hs₀_jump ?_ ?_
    · simp only [Fin.le_def, Fin.val_castSucc]; omega
    · simp only [Fin.lt_def, Fin.val_castSucc]; omega
  have hmu_inl (a : Fin p) : mu (finSplitEquiv hpm (Sum.inl a)) = mu 0 := by
    apply hs₀_const
    simp only [Fin.le_def, finSplitEquiv_inl_val, Fin.val_castSucc]; omega
  obtain ⟨R, hR_orth, hR_comm_mu, hQ'_diag⟩ :=
    exists_orthogonal_diag_one_prefix hkp hpm hmu_inl hQ hQ_zero
  let Q' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Q * R
  obtain ⟨Q'', hQ''_orth, hQ'_block⟩ :=
    orthogonal_eq_blockDiagSplit_one (Q' := Q') hkm (Submonoid.mul_mem _ hQ hR_orth) hQ'_diag
  let lmb' : Fin (m + 1 - k) → ℝ := fun d ↦ lmb (finSplitEquiv hkm (Sum.inr d))
  let mu' : Fin (m + 1 - k) → ℝ := fun d ↦ mu (finSplitEquiv hkm (Sum.inr d))
  have hlmb' : Antitone lmb' := fun d₁ d₂ hd ↦
    hlmb (Fin.le_def.mpr (by simp only [finSplitEquiv_inr_val]; exact Nat.add_le_add_left hd k))
  have hmu' : Antitone mu' := fun d₁ d₂ hd ↦
    hmu (Fin.le_def.mpr (by simp only [finSplitEquiv_inr_val]; exact Nat.add_le_add_left hd k))
  have hQ'_eq : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q' i j ^ 2 * (lmb i * mu j) =
      ∑ i : Fin (m + 1), lmb i * mu i := by
    rw [sum_sq_mul_eq_trace_diag]
    have htr : Matrix.diagonal lmb * Q' * Matrix.diagonal mu * Q'ᵀ =
        Matrix.diagonal lmb * Q * Matrix.diagonal mu * Qᵀ := by
      calc Matrix.diagonal lmb * (Q * R) * Matrix.diagonal mu * (Q * R)ᵀ
          = Matrix.diagonal lmb * Q * (R * Matrix.diagonal mu) * Rᵀ * Qᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal lmb * Q * Matrix.diagonal mu * (R * Rᵀ) * Qᵀ := by
            rw [hR_comm_mu]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lmb * Q * Matrix.diagonal mu * Qᵀ := by
            rw [mul_transpose_of_mem_orthogonalGroup hR_orth, mul_one]
    rw [htr, ← sum_sq_mul_eq_trace_diag, heq]
  have hQ''_eq : ∑ d₁ : Fin (m + 1 - k), ∑ d₂ : Fin (m + 1 - k),
      Q'' d₁ d₂ ^ 2 * (lmb' d₁ * mu' d₂) = ∑ d : Fin (m + 1 - k), lmb' d * mu' d := by
    have htr_lhs : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Q' i j ^ 2 * (lmb i * mu j) =
        (∑ a : Fin k, lmb (finSplitEquiv hkm (Sum.inl a)) *
            mu (finSplitEquiv hkm (Sum.inl a))) +
          ∑ d₁ : Fin (m + 1 - k), ∑ d₂ : Fin (m + 1 - k),
            Q'' d₁ d₂ ^ 2 * (lmb' d₁ * mu' d₂) := by
      rw [sum_sq_mul_eq_trace_diag, hQ'_block, blockDiagSplit_diagonal hkm lmb,
        blockDiagSplit_diagonal hkm mu, blockDiagSplit_transpose,
        blockDiagSplit_mul, blockDiagSplit_mul, blockDiagSplit_mul]
      simp only [blockDiagSplit, transpose_one, mul_one, diagonal_mul_diagonal]
      have htr_sub : ∀ M : Matrix (Fin k ⊕ Fin (m + 1 - k)) (Fin k ⊕ Fin (m + 1 - k)) ℝ,
          (M.submatrix (finSplitEquiv hkm).symm (finSplitEquiv hkm).symm).trace = M.trace := by
        intro M
        simp only [trace, diag_apply, submatrix_apply]
        exact (finSplitEquiv hkm).symm.sum_comp (fun x ↦ M x x)
      have htr_blocks : ∀ (A : Matrix (Fin k) (Fin k) ℝ)
          (D : Matrix (Fin (m + 1 - k)) (Fin (m + 1 - k)) ℝ),
          (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
        intro A D; simp [trace, Fintype.sum_sum_type]
      rw [htr_sub, htr_blocks, trace_diagonal, ← sum_sq_mul_eq_trace_diag]
    have htr_rhs : ∑ i : Fin (m + 1), lmb i * mu i =
        (∑ a : Fin k, lmb (finSplitEquiv hkm (Sum.inl a)) *
            mu (finSplitEquiv hkm (Sum.inl a))) +
          ∑ d : Fin (m + 1 - k), lmb' d * mu' d := by
      rw [← (finSplitEquiv hkm).sum_comp, Fintype.sum_sum_type]
    linarith
  obtain ⟨U'', V'', hU''_orth, hV''_orth, hU''_comm, hV''_comm, hQ''_uv⟩ :=
    ih (m + 1 - k) (Nat.sub_lt (Nat.succ_pos m) hk_pos) lmb' mu' hlmb' hmu' Q'' hQ''_orth hQ''_eq
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := blockDiagSplit hkm 1 U''
  let V₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := blockDiagSplit hkm 1 V''
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
    blockDiagSplit_mem_orthogonalGroup hkm (Submonoid.one_mem _) hU''_orth
  have hV₁_orth : V₁ ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
    blockDiagSplit_mem_orthogonalGroup hkm (Submonoid.one_mem _) hV''_orth
  have hU_comm : U * Matrix.diagonal lmb = Matrix.diagonal lmb * U :=
    blockDiagSplit_commute_diagonal hkm (by simp) hU''_comm
  have hV₁_comm : V₁ * Matrix.diagonal mu = Matrix.diagonal mu * V₁ :=
    blockDiagSplit_commute_diagonal hkm (by simp) hV''_comm
  have hQ'_uv : Q' = U * V₁ᵀ := by
    rw [hQ'_block]
    simp only [U, V₁, blockDiagSplit_transpose, transpose_one, blockDiagSplit_mul, mul_one,
      ← hQ''_uv]
  refine ⟨U, R * V₁, hU_orth, Submonoid.mul_mem _ hR_orth hV₁_orth, hU_comm, ?_, ?_⟩
  · calc (R * V₁) * Matrix.diagonal mu
        = R * (V₁ * Matrix.diagonal mu) := by rw [Matrix.mul_assoc]
      _ = R * (Matrix.diagonal mu * V₁) := by rw [hV₁_comm]
      _ = (R * Matrix.diagonal mu) * V₁ := by rw [← Matrix.mul_assoc]
      _ = Matrix.diagonal mu * (R * V₁) := by rw [hR_comm_mu, Matrix.mul_assoc]
  · calc Q = Q * (R * Rᵀ) := by rw [mul_transpose_of_mem_orthogonalGroup hR_orth, mul_one]
      _ = Q' * Rᵀ := by rw [← Matrix.mul_assoc]
      _ = U * V₁ᵀ * Rᵀ := by rw [hQ'_uv]
      _ = U * (R * V₁)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]

private lemma exists_orthogonal_commute_diagonal_mul_transpose :
    ∀ (m : ℕ) (lmb mu : Fin m → ℝ), Antitone lmb → Antitone mu →
      ∀ Q ∈ Matrix.orthogonalGroup (Fin m) ℝ,
        (∑ i : Fin m, ∑ j : Fin m, Q i j ^ 2 * (lmb i * mu j) = ∑ i : Fin m, lmb i * mu i) →
        ∃ U V : Matrix (Fin m) (Fin m) ℝ,
          U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
          V ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
          U * Matrix.diagonal lmb = Matrix.diagonal lmb * U ∧
          V * Matrix.diagonal mu = Matrix.diagonal mu * V ∧
          Q = U * Vᵀ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro lmb mu hlmb hmu Q hQ heq
    rcases m with _ | m
    · refine ⟨1, 1, Submonoid.one_mem _, Submonoid.one_mem _, by simp, by simp, ?_⟩
      ext i
      exact Fin.elim0 i
    · classical
      let S₁ : Finset (Fin m) := Finset.univ.filter fun r ↦ lmb r.succ < lmb r.castSucc
      let S₂ : Finset (Fin m) := Finset.univ.filter fun s ↦ mu s.succ < mu s.castSucc
      by_cases hS₁ : S₁.Nonempty
      · by_cases hS₂ : S₂.Nonempty
        · let r₀ := S₁.min' hS₁
          let s₀ := S₂.min' hS₂
          have hr₀_jump : lmb r₀.succ < lmb r₀.castSucc :=
            (Finset.mem_filter.mp (S₁.min'_mem hS₁)).2
          have hs₀_jump : mu s₀.succ < mu s₀.castSucc :=
            (Finset.mem_filter.mp (S₂.min'_mem hS₂)).2
          have hr₀_const : ∀ i : Fin (m + 1), i ≤ r₀.castSucc → lmb i = lmb 0 := by
            intro i hi
            induction i using Fin.induction with
            | zero => rfl
            | succ r ihr =>
              have hr_lt : r < r₀ := by
                simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hi
                exact Fin.lt_def.mpr (by omega)
              have hr_not : ¬ lmb r.succ < lmb r.castSucc := fun hlt ↦
                not_le.mpr hr_lt (S₁.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩))
              have hr_eq : lmb r.succ = lmb r.castSucc :=
                le_antisymm (hlmb r.castSucc_le_succ) (not_lt.mp hr_not)
              rw [hr_eq]
              exact ihr (Fin.castSucc_le_castSucc_iff.mpr hr_lt.le)
          have hs₀_const : ∀ j : Fin (m + 1), j ≤ s₀.castSucc → mu j = mu 0 := by
            intro j hj
            induction j using Fin.induction with
            | zero => rfl
            | succ s ihs =>
              have hs_lt : s < s₀ := by
                simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hj
                exact Fin.lt_def.mpr (by omega)
              have hs_not : ¬ mu s.succ < mu s.castSucc := fun hlt ↦
                not_le.mpr hs_lt (S₂.min'_le s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt⟩))
              have hs_eq : mu s.succ = mu s.castSucc :=
                le_antisymm (hmu s.castSucc_le_succ) (not_lt.mp hs_not)
              rw [hs_eq]
              exact ihs (Fin.castSucc_le_castSucc_iff.mpr hs_lt.le)
          rcases le_total r₀ s₀ with hrs | hsr
          · exact step_r_le_s ih hlmb hmu hQ heq hrs hr₀_jump hs₀_const hs₀_jump
          · have heqT : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                (Qᵀ) i j ^ 2 * (mu i * lmb j) = ∑ i : Fin (m + 1), mu i * lmb i := by
              rw [Finset.sum_comm]
              calc (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), Q j i ^ 2 * (mu i * lmb j))
                  = ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), Q j i ^ 2 * (lmb j * mu i) := by
                    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
                    ring
                _ = ∑ i : Fin (m + 1), lmb i * mu i := heq
                _ = ∑ i : Fin (m + 1), mu i * lmb i := by
                    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
            obtain ⟨V, U, hV, hU, hV_comm, hU_comm, hQT⟩ :=
              step_r_le_s ih hmu hlmb (transpose_mem_orthogonalGroup hQ) heqT hsr hs₀_jump
                hr₀_const hr₀_jump
            refine ⟨U, V, hU, hV, hU_comm, hV_comm, ?_⟩
            have h := congr_arg Matrix.transpose hQT
            simpa [transpose_mul] using h
        · have hmu_const : ∀ j : Fin (m + 1), mu j = mu 0 := by
            intro j
            induction j using Fin.induction with
            | zero => rfl
            | succ s ihs =>
              have hs_not : ¬ mu s.succ < mu s.castSucc := fun hlt ↦
                hS₂ ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt⟩⟩
              rw [le_antisymm (hmu s.castSucc_le_succ) (not_lt.mp hs_not), ihs]
          refine ⟨1, Qᵀ, Submonoid.one_mem _, transpose_mem_orthogonalGroup hQ, by simp, ?_,
            by simp⟩
          ext i j
          simp [mul_diagonal, diagonal_mul, hmu_const i, hmu_const j, mul_comm]
      · have hlmb_const : ∀ i : Fin (m + 1), lmb i = lmb 0 := by
          intro i
          induction i using Fin.induction with
          | zero => rfl
          | succ r ihr =>
            have hr_not : ¬ lmb r.succ < lmb r.castSucc := fun hlt ↦
              hS₁ ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩⟩
            rw [le_antisymm (hlmb r.castSucc_le_succ) (not_lt.mp hr_not), ihr]
        refine ⟨Q, 1, hQ, Submonoid.one_mem _, ?_, by simp, by simp⟩
        ext i j
        simp [mul_diagonal, diagonal_mul, hlmb_const i, hlmb_const j, mul_comm]

/-- **Wielandt–Hoffman equality characterization**: for real symmetric `n × n` matrices `M` and
`N`, equality `‖M - N‖ ^ 2 = ∑ᵢ (sortedEigenvalues hM i - sortedEigenvalues hN i) ^ 2` holds if
and only if `M` and `N` are simultaneously orthogonally diagonalizable with decreasingly ordered
diagonals, i.e., there exists `P ∈ Matrix.orthogonalGroup (Fin n) ℝ` such that
`Pᵀ * M * P = Matrix.diagonal (sortedEigenvalues hM)` and
`Pᵀ * N * P = Matrix.diagonal (sortedEigenvalues hN)`. -/
theorem frobenius_norm_sub_sq_eq_sum_sq_sortedEigenvalues_iff
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hN : N.IsSymm) :
    ‖M - N‖ ^ 2 = ∑ i : Fin n, (sortedEigenvalues hM i - sortedEigenvalues hN i) ^ 2 ↔
      ∃ P ∈ Matrix.orthogonalGroup (Fin n) ℝ,
        Pᵀ * M * P = Matrix.diagonal (sortedEigenvalues hM) ∧
          Pᵀ * N * P = Matrix.diagonal (sortedEigenvalues hN) := by
  set lmb := sortedEigenvalues hM
  set mu := sortedEigenvalues hN
  constructor
  · intro heq
    obtain ⟨P₁, hP₁, hM_diag⟩ := exists_mem_orthogonalGroup_conj_eq_diagonal_sortedEigenvalues hM
    obtain ⟨P₂, hP₂, hN_diag⟩ := exists_mem_orthogonalGroup_conj_eq_diagonal_sortedEigenvalues hN
    let Q : Matrix (Fin n) (Fin n) ℝ := P₁ᵀ * P₂
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      Submonoid.mul_mem _ (transpose_mem_orthogonalGroup hP₁) hP₂
    have hdiff : P₁ᵀ * (M - N) * P₂ = Matrix.diagonal lmb * Q - Q * Matrix.diagonal mu := by
      have hM_eq : P₁ᵀ * M * P₂ = Matrix.diagonal lmb * Q := by
        calc P₁ᵀ * M * P₂
            = P₁ᵀ * M * (P₁ * P₁ᵀ) * P₂ := by
              rw [mul_transpose_of_mem_orthogonalGroup hP₁, mul_one]
          _ = (P₁ᵀ * M * P₁) * (P₁ᵀ * P₂) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal lmb * Q := by rw [hM_diag]
      have hN_eq : P₁ᵀ * N * P₂ = Q * Matrix.diagonal mu := by
        calc P₁ᵀ * N * P₂
            = P₁ᵀ * (P₂ * P₂ᵀ) * N * P₂ := by
              rw [mul_transpose_of_mem_orthogonalGroup hP₂, mul_one]
          _ = (P₁ᵀ * P₂) * (P₂ᵀ * N * P₂) := by simp only [Matrix.mul_assoc]
          _ = Q * Matrix.diagonal mu := by rw [hN_diag]
      rw [Matrix.mul_sub, Matrix.sub_mul, hM_eq, hN_eq]
    have hnorm_diff : ‖M - N‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 * (lmb i - mu j) ^ 2 := by
      rw [← frobenius_norm_sq_mul_orthogonal_left (transpose_mem_orthogonalGroup hP₁) (M - N),
        ← frobenius_norm_sq_mul_orthogonal_right hP₂ (P₁ᵀ * (M - N)), hdiff,
        frobenius_norm_sq_eq_sum_sq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry : (Matrix.diagonal lmb * Q - Q * Matrix.diagonal mu) i j =
          lmb i * Q i j - Q i j * mu j := by
        simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
      rw [hentry]
      ring
    have hpair : ∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 * (lmb i * mu j) =
        ∑ i : Fin n, lmb i * mu i := by
      have hexpL : ∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 * (lmb i - mu j) ^ 2 =
          (∑ i : Fin n, lmb i ^ 2) - 2 * (∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 * (lmb i * mu j)) +
            (∑ j : Fin n, mu j ^ 2) := by
        have h1 : ∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 * lmb i ^ 2 = ∑ i : Fin n, lmb i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul, orthogonal_row_sum_sq hQ i, one_mul]
        have h2 : ∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 * mu j ^ 2 = ∑ j : Fin n, mu j ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, orthogonal_col_sum_sq hQ j, one_mul]
        have h3 : ∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 * (lmb i - mu j) ^ 2 =
            (∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 * lmb i ^ 2) -
              2 * (∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 * (lmb i * mu j)) +
              (∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 * mu j ^ 2) := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [h3, h1, h2]
      have hexpR : ∑ i : Fin n, (lmb i - mu i) ^ 2 =
          (∑ i : Fin n, lmb i ^ 2) - 2 * (∑ i : Fin n, lmb i * mu i) +
            (∑ i : Fin n, mu i ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hnorm_diff, hexpL, hexpR] at heq
      linarith
    obtain ⟨U, V, hU, hV, hU_comm, hV_comm, hQ_uv⟩ :=
      exists_orthogonal_commute_diagonal_mul_transpose n lmb mu
        (sortedEigenvalues_antitone hM) (sortedEigenvalues_antitone hN) Q hQ hpair
    refine ⟨P₁ * U, Submonoid.mul_mem _ hP₁ hU, ?_, ?_⟩
    · calc (P₁ * U)ᵀ * M * (P₁ * U)
          = Uᵀ * (P₁ᵀ * M * P₁) * U := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = Uᵀ * (Matrix.diagonal lmb * U) := by rw [hM_diag, Matrix.mul_assoc]
        _ = (Uᵀ * U) * Matrix.diagonal lmb := by rw [← hU_comm, ← Matrix.mul_assoc]
        _ = Matrix.diagonal lmb := by rw [transpose_mul_of_mem_orthogonalGroup hU, one_mul]
    · have hPU_eq : P₁ * U = P₂ * V := by
        have hQU : Q * V = U := by
          calc Q * V = U * (Vᵀ * V) := by rw [hQ_uv, Matrix.mul_assoc]
            _ = U := by rw [transpose_mul_of_mem_orthogonalGroup hV, mul_one]
        calc P₁ * U = P₁ * (P₁ᵀ * P₂ * V) := by rw [← hQU]
          _ = (P₁ * P₁ᵀ) * P₂ * V := by simp only [Matrix.mul_assoc]
          _ = P₂ * V := by rw [mul_transpose_of_mem_orthogonalGroup hP₁, one_mul]
      rw [hPU_eq]
      calc (P₂ * V)ᵀ * N * (P₂ * V)
          = Vᵀ * (P₂ᵀ * N * P₂) * V := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = Vᵀ * (Matrix.diagonal mu * V) := by rw [hN_diag, Matrix.mul_assoc]
        _ = (Vᵀ * V) * Matrix.diagonal mu := by rw [← hV_comm, ← Matrix.mul_assoc]
        _ = Matrix.diagonal mu := by rw [transpose_mul_of_mem_orthogonalGroup hV, one_mul]
  · rintro ⟨P, hP, hM_diag, hN_diag⟩
    have hsub : Pᵀ * (M - N) * P = Matrix.diagonal (lmb - mu) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hM_diag, hN_diag, diagonal_sub]
      rfl
    rw [← frobenius_norm_sq_mul_orthogonal_left (transpose_mem_orthogonalGroup hP) (M - N),
      ← frobenius_norm_sq_mul_orthogonal_right hP (Pᵀ * (M - N)), hsub,
      frobenius_norm_sq_diagonal]
    rfl

end WielandtHoffman

section WeightedRayleighMaximization

variable {n : ℕ}

private lemma frobenius_norm_sub_sq_eq_weightedRayleighQuotient
    {A N Q : Matrix (Fin n) (Fin n) ℝ} (hN : N.IsSymm)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖Qᵀ * A * Q - N‖ ^ 2 =
      ‖A‖ ^ 2 + ‖N‖ ^ 2 - 2 * weightedRayleighQuotient A N Q := by
  have hnormQ : ‖Qᵀ * A * Q‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_mul_orthogonal_right hQ,
      frobenius_norm_sq_mul_orthogonal_left (transpose_mem_orthogonalGroup hQ)]
  have hinner : ⟪Qᵀ * A * Q, N⟫_ℝ = weightedRayleighQuotient A N Q := by
    rw [real_inner_comm, frobenius_inner_eq_trace_conjTranspose_mul,
      real_conjTranspose, hN.eq, weightedRayleighQuotient_def]
    simp only [Matrix.mul_assoc]
  rw [norm_sub_sq_real, hnormQ, hinner]
  ring

/-- For a real symmetric matrix `A`, a nonincreasing diagonal weight tuple `mu`, and any orthogonal
matrix `Q ∈ O(n)`, the weighted Rayleigh quotient `\mathrm{tr}(\mathrm{diag}(\mu) Q^T A Q)` is at
most `∑ᵢ mu i * sortedEigenvalues hA i`. -/
theorem weightedRayleighQuotient_le_sum_mul_sortedEigenvalues
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {mu : Fin n → ℝ} (hmu : Antitone mu)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    weightedRayleighQuotient A (Matrix.diagonal mu) Q ≤
      ∑ i : Fin n, mu i * sortedEigenvalues hA i := by
  have hM : (Qᵀ * A * Q).IsSymm := isSymm_orthogonal_conj hA Q
  have hN : (Matrix.diagonal mu).IsSymm := isSymm_diagonal mu
  have hWH := sum_sq_sortedEigenvalues_sub_le_frobenius_norm_sub_sq hM hN
  rw [sortedEigenvalues_orthogonal_conj hA hQ, sortedEigenvalues_diagonal_of_antitone hmu,
    frobenius_norm_sub_sq_eq_weightedRayleighQuotient hN hQ,
    frobenius_norm_sq_eq_sum_sortedEigenvalues_sq hA, frobenius_norm_sq_diagonal] at hWH
  have hexp : ∑ i : Fin n, (sortedEigenvalues hA i - mu i) ^ 2 =
      (∑ i : Fin n, sortedEigenvalues hA i ^ 2) + (∑ i : Fin n, mu i ^ 2) -
        2 * ∑ i : Fin n, mu i * sortedEigenvalues hA i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp] at hWH
  linarith

/-- For a real symmetric matrix `A` and a nonincreasing diagonal weight tuple `mu`, the maximum of
`weightedRayleighQuotient A (Matrix.diagonal mu)` over `O(n)` is
`∑ᵢ mu i * sortedEigenvalues hA i`. -/
theorem isGreatest_weightedRayleighQuotient_of_isSymm
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {mu : Fin n → ℝ} (hmu : Antitone mu) :
    IsGreatest
      (weightedRayleighQuotient A (Matrix.diagonal mu) ''
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)))
      (∑ i : Fin n, mu i * sortedEigenvalues hA i) := by
  constructor
  · obtain ⟨Q, hQ, hdiag⟩ := exists_mem_orthogonalGroup_conj_eq_diagonal_sortedEigenvalues hA
    refine ⟨Q, hQ, ?_⟩
    have hmul : Matrix.diagonal mu * Qᵀ * A * Q = Matrix.diagonal mu * (Qᵀ * A * Q) := by
      simp only [Matrix.mul_assoc]
    rw [weightedRayleighQuotient_def, hmul, hdiag, diagonal_mul_diagonal, trace_diagonal]
  · rintro _ ⟨Q, hQ, rfl⟩
    exact weightedRayleighQuotient_le_sum_mul_sortedEigenvalues hA hmu hQ

/-- For a real symmetric matrix `A`, a strictly decreasing weight tuple `mu`, and any orthogonal
matrix `Q ∈ O(n)`, the weighted Rayleigh quotient attains its maximum
`∑ᵢ mu i * sortedEigenvalues hA i` if and only if
`Qᵀ * A * Q = Matrix.diagonal (sortedEigenvalues hA)`. -/
theorem weightedRayleighQuotient_eq_sum_mul_sortedEigenvalues_iff
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {mu : Fin n → ℝ} (hmu : StrictAnti mu)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    weightedRayleighQuotient A (Matrix.diagonal mu) Q =
        ∑ i : Fin n, mu i * sortedEigenvalues hA i ↔
      Qᵀ * A * Q = Matrix.diagonal (sortedEigenvalues hA) := by
  have hM : (Qᵀ * A * Q).IsSymm := isSymm_orthogonal_conj hA Q
  have hN : (Matrix.diagonal mu).IsSymm := isSymm_diagonal mu
  constructor
  · intro heq
    have hnorm_eq : ‖Qᵀ * A * Q - Matrix.diagonal mu‖ ^ 2 =
        ∑ i : Fin n, (sortedEigenvalues hM i - sortedEigenvalues hN i) ^ 2 := by
      rw [sortedEigenvalues_orthogonal_conj hA hQ,
        sortedEigenvalues_diagonal_of_antitone hmu.antitone,
        frobenius_norm_sub_sq_eq_weightedRayleighQuotient hN hQ,
        frobenius_norm_sq_eq_sum_sortedEigenvalues_sq hA, frobenius_norm_sq_diagonal, heq,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    obtain ⟨P, hP, hPM, hPN⟩ :=
      (frobenius_norm_sub_sq_eq_sum_sq_sortedEigenvalues_iff hM hN).mp hnorm_eq
    rw [sortedEigenvalues_orthogonal_conj hA hQ] at hPM
    rw [sortedEigenvalues_diagonal_of_antitone hmu.antitone] at hPN
    have hP_comm_mu : Matrix.diagonal mu * P = P * Matrix.diagonal mu := by
      calc Matrix.diagonal mu * P
          = (P * Pᵀ) * Matrix.diagonal mu * P := by
            rw [mul_transpose_of_mem_orthogonalGroup hP, one_mul]
        _ = P * (Pᵀ * Matrix.diagonal mu * P) := by simp only [Matrix.mul_assoc]
        _ = P * Matrix.diagonal mu := by rw [hPN]
    have hP_diag : P = Matrix.diagonal P.diag := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · have hentry := congr_fun (congr_fun hP_comm_mu i) j
        simp only [diagonal_mul, mul_diagonal] at hentry
        have hsub : (mu i - mu j) * P i j = 0 := by linarith
        have hne : mu i - mu j ≠ 0 := sub_ne_zero.mpr (hmu.injective.ne hij)
        simpa [Matrix.diagonal_apply, hij] using (mul_eq_zero.mp hsub).resolve_left hne
    have hP_comm_lmb : P * Matrix.diagonal (sortedEigenvalues hA) =
        Matrix.diagonal (sortedEigenvalues hA) * P := by
      rw [hP_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j
      simp [mul_comm]
    calc Qᵀ * A * Q
        = (P * Pᵀ) * (Qᵀ * A * Q) * (P * Pᵀ) := by
          rw [mul_transpose_of_mem_orthogonalGroup hP, one_mul, mul_one]
      _ = P * (Pᵀ * (Qᵀ * A * Q) * P) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = (P * Matrix.diagonal (sortedEigenvalues hA)) * Pᵀ := by rw [hPM]
      _ = Matrix.diagonal (sortedEigenvalues hA) * (P * Pᵀ) := by
          rw [hP_comm_lmb, Matrix.mul_assoc]
      _ = Matrix.diagonal (sortedEigenvalues hA) := by
          rw [mul_transpose_of_mem_orthogonalGroup hP, mul_one]
  · intro hdiag
    have hmul : Matrix.diagonal mu * Qᵀ * A * Q =
        Matrix.diagonal mu * (Qᵀ * A * Q) := by
      simp only [Matrix.mul_assoc]
    rw [weightedRayleighQuotient_def, hmul, hdiag, diagonal_mul_diagonal, trace_diagonal]

/-- For strictly decreasing diagonal matrices `Matrix.diagonal lmb` and `Matrix.diagonal mu` and
any orthogonal matrix `Q ∈ O(n)`,
`weightedRayleighQuotient (Matrix.diagonal lmb) (Matrix.diagonal mu) Q ≤ ∑ᵢ mu i * lmb i`. -/
theorem weightedRayleighQuotient_le_sum_mul
    {lmb mu : Fin n → ℝ} (hlmb : StrictAnti lmb) (hmu : StrictAnti mu)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    weightedRayleighQuotient (Matrix.diagonal lmb) (Matrix.diagonal mu) Q ≤
      ∑ i : Fin n, mu i * lmb i := by
  simpa [sortedEigenvalues_diagonal_of_antitone hlmb.antitone] using
    weightedRayleighQuotient_le_sum_mul_sortedEigenvalues (isSymm_diagonal lmb) hmu.antitone hQ

/-- For strictly decreasing diagonal matrices `Matrix.diagonal lmb` and `Matrix.diagonal mu`, the
greatest value of `weightedRayleighQuotient (Matrix.diagonal lmb) (Matrix.diagonal mu)` on `O(n)`
is `∑ᵢ mu i * lmb i`. -/
theorem isGreatest_weightedRayleighQuotient
    {lmb mu : Fin n → ℝ} (hlmb : StrictAnti lmb) (hmu : StrictAnti mu) :
    IsGreatest
      (weightedRayleighQuotient (Matrix.diagonal lmb) (Matrix.diagonal mu) ''
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)))
      (∑ i : Fin n, mu i * lmb i) := by
  simpa [sortedEigenvalues_diagonal_of_antitone hlmb.antitone] using
    isGreatest_weightedRayleighQuotient_of_isSymm (isSymm_diagonal lmb) hmu.antitone

/-- For strictly decreasing diagonal matrices `Matrix.diagonal lmb` and `Matrix.diagonal mu` and
`Q ∈ O(n)`, the weighted Rayleigh quotient attains its maximum `∑ᵢ mu i * lmb i` if and only if
`Qᵀ * Matrix.diagonal lmb * Q = Matrix.diagonal lmb`. -/
theorem weightedRayleighQuotient_eq_sum_mul_iff
    {lmb mu : Fin n → ℝ} (hlmb : StrictAnti lmb) (hmu : StrictAnti mu)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    weightedRayleighQuotient (Matrix.diagonal lmb) (Matrix.diagonal mu) Q =
        ∑ i : Fin n, mu i * lmb i ↔
      Qᵀ * Matrix.diagonal lmb * Q = Matrix.diagonal lmb := by
  simpa [sortedEigenvalues_diagonal_of_antitone hlmb.antitone] using
    weightedRayleighQuotient_eq_sum_mul_sortedEigenvalues_iff (isSymm_diagonal lmb) hmu hQ

end WeightedRayleighMaximization

end Papers.arxiv_2202_11308
