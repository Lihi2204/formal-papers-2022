module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Baranzini, Ivan Beschastnyi, "Morse
   index and determinant of block Jacobi matrices via optimal control", arXiv:2212.07642v1,
   https://arxiv.org/abs/2212.07642. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2212_07642.Defs
public import Papers.arxiv_2212_07642.DeterminantFormula

/-!
# Symmetric Tridiagonal Toeplitz Matrices (`arXiv:2212.07642v1`, Section 5.1)

This module formalizes Section 5.1 (equations `(22)`--`(25)`) of Stefano Baranzini and
Ivan Beschastnyi, *Morse index and determinant of block Jacobi matrices via optimal control*
(`arXiv:2212.07642v1`), under standard Lean axioms:

- `tridiagonalToeplitz`, `det_tridiagonalToeplitz_eq_det_blockJacobiMatrix`,
  `tridiagonalToeplitz_mulVec_sin`, and `det_tridiagonalToeplitz_eigenvalues` (equation `(23)`).
- Control-theoretic LQR realization `toeplitzLQR`, flow matrix `toeplitzStepMatrix`, diagonalization
  `toeplitzDiagMatrix`, Binet formula `det_tridiagonalToeplitz_binet` and sum formula
  `det_tridiagonalToeplitz_sum` (equation `(25)`).
- Degenerate case $\mu_+ = \mu_-$: repaired formula `det_tridiagonalToeplitz_degenerate_repaired`
  ($(N + 1)(-r \mu)^N$) and counterexample `toeplitz_degenerate_formula_counterexample` to the
  printed $N (-r \mu)^N$ factor.
-/

public section

namespace Papers.arxiv_2212_07642

open Matrix Finset

noncomputable section

/-! ### 1. Tridiagonal Toeplitz matrices and eigenvalue formula (Section 5.1, Equation (23)) -/

/-- The $N \times N$ symmetric tridiagonal Toeplitz matrix $T_N(s, r)$ (equation `(22)`) with
diagonal entries $s$ and sub- and superdiagonal entries $r$. -/
def tridiagonalToeplitz (N : ℕ) (s r : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then s
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then r
    else 0

theorem tridiagonalToeplitz_def (N : ℕ) (s r : ℝ) :
    tridiagonalToeplitz N s r =
      Matrix.of fun i j ↦
        if i.val = j.val then s
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then r
        else 0 := by rfl

@[simp]
theorem tridiagonalToeplitz_apply (N : ℕ) (s r : ℝ) (i j : Fin N) :
    tridiagonalToeplitz N s r i j =
      if i.val = j.val then s
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then r
      else 0 := by rfl

theorem isSymm_tridiagonalToeplitz (N : ℕ) (s r : ℝ) : (tridiagonalToeplitz N s r).IsSymm := by
  ext i j
  simp only [transpose_apply, tridiagonalToeplitz_apply]
  by_cases h : j.val = i.val
  · simp only [h, ↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte, or_comm]

/-- Identification of the tridiagonal Toeplitz matrix $T_N(s, r)$ with the $n = 1$ block Jacobi
matrix having scalar diagonal blocks $s I_1$ and superdiagonal blocks $r I_1$. -/
theorem det_tridiagonalToeplitz_eq_det_blockJacobiMatrix (N : ℕ) (s r : ℝ) :
    (tridiagonalToeplitz N s r).det =
      (blockJacobiMatrix (fun _ : Fin N ↦ s • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : Fin N ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ))).det := by
  let e : Fin N × Fin 1 ≃ Fin N := Equiv.prodUnique (Fin N) (Fin 1)
  rw [← Matrix.det_reindex_self e]
  congr 1; ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tridiagonalToeplitz_apply,
    blockJacobiMatrix_apply, e, Equiv.prodUnique_symm_apply]
  by_cases hij : i.val = j.val
  · simp [hij]
  · by_cases h1 : i.val + 1 = j.val
    · simp [hij, h1]
    · by_cases h2 : j.val + 1 = i.val <;> simp [hij, h1, h2]

/-- The $j$-th discrete sine eigenvector of $T_N(s, r)$:
$v_j(k) = \sin\!\left(\frac{\pi (j+1)(k+1)}{N+1}\right)$. -/
def toeplitzEigenvector (N : ℕ) (j : Fin N) : Fin N → ℝ :=
  fun k ↦ Real.sin (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (N + 1 : ℝ))

theorem toeplitzEigenvector_def (N : ℕ) (j : Fin N) :
    toeplitzEigenvector N j =
      fun k ↦ Real.sin (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (N + 1 : ℝ)) := by rfl

@[simp]
theorem toeplitzEigenvector_apply (N : ℕ) (j k : Fin N) :
    toeplitzEigenvector N j k =
      Real.sin (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (N + 1 : ℝ)) := by rfl

/-- The $j$-th eigenvalue of $T_N(s, r)$:
$\lambda_j = s + 2 r \cos\!\left(\frac{\pi (j+1)}{N+1}\right)$. -/
def toeplitzEigenvalue (N : ℕ) (s r : ℝ) (j : Fin N) : ℝ :=
  s + 2 * r * Real.cos (Real.pi * (j.val + 1 : ℝ) / (N + 1 : ℝ))

theorem toeplitzEigenvalue_def (N : ℕ) (s r : ℝ) (j : Fin N) :
    toeplitzEigenvalue N s r j =
      s + 2 * r * Real.cos (Real.pi * (j.val + 1 : ℝ) / (N + 1 : ℝ)) := by rfl

private theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, f j = ∏ j ∈ Finset.range n, f (j + 1) := by
  symm
  exact Finset.prod_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

private theorem prod_Icc_reverse {M : Type*} [CommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 N, f j = ∏ j ∈ Finset.Icc 1 N, f (N + 1 - j) :=
  Finset.prod_bij (fun j _ ↦ N + 1 - j)
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      exact ⟨N + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; rw [show N + 1 - (N + 1 - j) = j by omega])

private theorem sum_tridiag_toeplitz {M : Type*} [AddCommMonoid M] {N : ℕ}
    (f : Fin N → M) (i : Fin N)
    (hzero : ∀ k : Fin N, k.val ≠ i.val → k.val + 1 ≠ i.val → i.val + 1 ≠ k.val → f k = 0) :
    ∑ k : Fin N, f k =
      f i + (if h0 : i.val = 0 then 0 else f ⟨i.val - 1, by omega⟩) +
        (if h1 : i.val + 1 < N then f ⟨i.val + 1, h1⟩ else 0) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc]
  congr 1
  split_ifs with h0 h1 h1
  · rw [zero_add]
    exact Finset.sum_eq_single (⟨i.val + 1, h1⟩ : Fin N)
      (fun k hk hkne ↦ hzero k (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)) (by omega)
        (fun h ↦ hkne (Fin.ext h.symm)))
      (fun h ↦ (h (Finset.mem_erase.mpr
        ⟨fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega, Finset.mem_univ _⟩)).elim)
  · rw [add_zero]
    exact Finset.sum_eq_zero fun k hk ↦
      hzero k (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)) (by omega) (by omega)
  · let i₀ : Fin N := ⟨i.val - 1, by omega⟩
    let i₁ : Fin N := ⟨i.val + 1, h1⟩
    have hi₀ : i₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega, Finset.mem_univ _⟩
    have hi₁ : i₁ ∈ (Finset.univ.erase i).erase i₀ := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega,
       Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hi₀, ← Finset.add_sum_erase _ _ hi₁,
      Finset.sum_eq_zero (fun k hk ↦ hzero k
        (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
          (Fin.ext h))
        (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          (Fin.ext (by dsimp [i₀]; omega)))
        (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext (by dsimp [i₁]; omega)))), add_zero]
  · rw [add_zero]
    exact Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin N)
      (fun k hk hkne ↦ hzero k (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h))
        (fun h ↦ hkne (Fin.ext (by dsimp; omega))) (by omega))
      (fun h ↦ (h (Finset.mem_erase.mpr
        ⟨fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega, Finset.mem_univ _⟩)).elim)

/-- Explicit eigenvector equation $T_N(s, r) v_j = \lambda_j v_j$ for the discrete sine modes. -/
theorem tridiagonalToeplitz_mulVec_sin (N : ℕ) (s r : ℝ) (j : Fin N) :
    tridiagonalToeplitz N s r *ᵥ toeplitzEigenvector N j =
      toeplitzEigenvalue N s r j • toeplitzEigenvector N j := by
  ext k
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, toeplitzEigenvalue_def]
  let θ : ℝ := Real.pi * (j.val + 1 : ℝ) / (N + 1 : ℝ)
  have hval (m : Fin N) : toeplitzEigenvector N j m = Real.sin ((m.val + 1 : ℝ) * θ) := by
    rw [toeplitzEigenvector_apply]; congr 1; dsimp [θ]; ring
  rw [sum_tridiag_toeplitz (fun l ↦ tridiagonalToeplitz N s r k l * toeplitzEigenvector N j l) k]
  · have hdiag : tridiagonalToeplitz N s r k k * toeplitzEigenvector N j k =
        s * Real.sin ((k.val + 1 : ℝ) * θ) := by
      rw [tridiagonalToeplitz_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hval k]
    have hleft :
        (if h0 : k.val = 0 then 0
         else tridiagonalToeplitz N s r k ⟨k.val - 1, by omega⟩ *
           toeplitzEigenvector N j ⟨k.val - 1, by omega⟩) =
        r * Real.sin ((k.val : ℝ) * θ) := by
      by_cases h0 : k.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte, tridiagonalToeplitz_apply]
        have hne : k.val ≠ k.val - 1 := by omega
        have hsucc : k.val - 1 + 1 = k.val := by omega
        simp only [hne, hsucc, or_true, ↓reduceIte, hval]
        rw [show ((k.val - 1 : ℕ) : ℝ) + 1 = (k.val : ℝ) by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero h0)]; push_cast; ring]
    have hright :
        (if h1 : k.val + 1 < N then
          tridiagonalToeplitz N s r k ⟨k.val + 1, h1⟩ *
            toeplitzEigenvector N j ⟨k.val + 1, h1⟩
         else 0) =
        r * Real.sin ((k.val + 2 : ℝ) * θ) := by
      by_cases h1 : k.val + 1 < N
      · simp only [h1, ↓reduceDIte, tridiagonalToeplitz_apply]
        have hne : k.val ≠ k.val + 1 := by omega
        simp only [hne, true_or, ↓reduceIte, hval]; push_cast; ring_nf
      · simp only [h1, ↓reduceDIte]
        have hargN : (k.val + 2 : ℝ) * θ = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
          have hk2 : (k.val + 2 : ℝ) = (N + 1 : ℝ) := by
            exact_mod_cast (by omega : k.val + 2 = N + 1)
          rw [hk2]; dsimp [θ]; field_simp [show (N + 1 : ℝ) ≠ 0 by positivity]; push_cast; ring
        rw [hargN, Real.sin_nat_mul_pi, mul_zero]
    rw [hdiag, hleft, hright, hval k, show Real.pi * (j.val + 1 : ℝ) / (N + 1 : ℝ) = θ from rfl]
    have htrig : Real.sin ((k.val : ℝ) * θ) + Real.sin ((k.val + 2 : ℝ) * θ) =
        2 * Real.sin ((k.val + 1 : ℝ) * θ) * Real.cos θ := by
      rw [show (k.val : ℝ) * θ = (k.val + 1 : ℝ) * θ - θ by ring,
        show (k.val + 2 : ℝ) * θ = (k.val + 1 : ℝ) * θ + θ by ring, Real.sin_sub, Real.sin_add]
      ring
    linear_combination r * htrig
  · intro l hl1 hl2 hl3
    simp [tridiagonalToeplitz_apply, Ne.symm hl1, hl2, hl3]

private theorem det_toeplitzEigenvectorMatrix_ne_zero (N : ℕ) :
    (Matrix.of fun k j : Fin N ↦ toeplitzEigenvector N j k).det ≠ 0 := by
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j ↦ toeplitzEigenvector N j k
  have horth : ∀ i j : Fin N, i ≠ j →
      dotProduct (toeplitzEigenvector N i) (toeplitzEigenvector N j) = 0 := by
    intro i j hij
    have heq : toeplitzEigenvalue N 0 1 i *
        dotProduct (toeplitzEigenvector N i) (toeplitzEigenvector N j) =
        toeplitzEigenvalue N 0 1 j *
        dotProduct (toeplitzEigenvector N i) (toeplitzEigenvector N j) := by
      calc toeplitzEigenvalue N 0 1 i *
            dotProduct (toeplitzEigenvector N i) (toeplitzEigenvector N j)
          = dotProduct (tridiagonalToeplitz N 0 1 *ᵥ toeplitzEigenvector N i)
              (toeplitzEigenvector N j) := by
              rw [tridiagonalToeplitz_mulVec_sin, smul_dotProduct, smul_eq_mul]
        _ = dotProduct (toeplitzEigenvector N i)
              (tridiagonalToeplitz N 0 1 *ᵥ toeplitzEigenvector N j) := by
              rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
                (isSymm_tridiagonalToeplitz N 0 1).eq, dotProduct_comm]
        _ = toeplitzEigenvalue N 0 1 j *
            dotProduct (toeplitzEigenvector N i) (toeplitzEigenvector N j) := by
              rw [tridiagonalToeplitz_mulVec_sin, dotProduct_smul, smul_eq_mul]
    have hlam_ne : toeplitzEigenvalue N 0 1 i ≠ toeplitzEigenvalue N 0 1 j := by
      simp only [toeplitzEigenvalue_def, zero_add, mul_one]
      intro hcos
      have hmem : ∀ m : Fin N, Real.pi * (m.val + 1 : ℝ) / (N + 1 : ℝ) ∈ Set.Icc 0 Real.pi := by
        intro m
        refine ⟨by positivity, (div_le_iff₀ (by positivity : (0 : ℝ) < N + 1)).mpr ?_⟩
        have : (m.val + 1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast (by omega : m.val + 1 ≤ N + 1)
        nlinarith [Real.pi_pos]
      have harg := Real.injOn_cos (hmem i) (hmem j) (by linarith)
      have hval : (i.val + 1 : ℝ) = (j.val + 1 : ℝ) :=
        mul_left_cancel₀ Real.pi_ne_zero ((div_left_inj₀ (by positivity : (N + 1 : ℝ) ≠ 0)).mp harg)
      exact hij (Fin.ext (by exact_mod_cast (by linarith : (i.val : ℝ) = (j.val : ℝ))))
    exact (mul_eq_zero.mp (by linarith : (toeplitzEigenvalue N 0 1 i -
      toeplitzEigenvalue N 0 1 j) *
      dotProduct (toeplitzEigenvector N i) (toeplitzEigenvector N j) = 0)).resolve_left
      (sub_ne_zero.mpr hlam_ne)
  have hVTV : Vᵀ * V = Matrix.diagonal (fun j : Fin N ↦
      dotProduct (toeplitzEigenvector N j) (toeplitzEigenvector N j)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, V, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rfl
    · simp only [hij, ↓reduceIte]; exact horth i j hij
  have hdiag_pos : ∀ j : Fin N,
      0 < dotProduct (toeplitzEigenvector N j) (toeplitzEigenvector N j) := by
    intro j
    let hk0 : Fin N := ⟨0, Nat.pos_of_ne_zero (by intro hN; subst hN; exact Fin.elim0 j)⟩
    have hpos0 : 0 < toeplitzEigenvector N j hk0 := by
      rw [toeplitzEigenvector_apply, show (hk0.val : ℝ) = 0 by simp [hk0], zero_add, mul_one]
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)]
      have : (j.val + 1 : ℝ) < (N + 1 : ℝ) := by exact_mod_cast (by omega : j.val + 1 < N + 1)
      nlinarith [Real.pi_pos]
    exact lt_of_lt_of_le (mul_pos hpos0 hpos0)
      (Finset.single_le_sum (f := fun k : Fin N ↦ toeplitzEigenvector N j k *
        toeplitzEigenvector N j k) (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ hk0))
  have hdet_pos : 0 < (Vᵀ * V).det := by
    rw [hVTV, Matrix.det_diagonal]; exact Finset.prod_pos fun j _ ↦ hdiag_pos j
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet_pos
  intro hzero; rw [hzero, mul_zero] at hdet_pos; exact lt_irrefl 0 hdet_pos

/-- **Equation `(23)`** (`\label{eq:det_toeplitz_eigenvalues}`, Section 5.1, line 864):
$\det T_N(s, r) = \prod_{j=1}^N \left(s + 2 |r| \cos\!\frac{\pi j}{N+1}\right)$. -/
theorem det_tridiagonalToeplitz_eigenvalues (N : ℕ) (s r : ℝ) :
    (tridiagonalToeplitz N s r).det =
      ∏ j ∈ Finset.Icc 1 N, (s + 2 * |r| * Real.cos (Real.pi * (j : ℝ) / (N + 1 : ℝ))) := by
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j ↦ toeplitzEigenvector N j k
  have hTV : tridiagonalToeplitz N s r * V = V * Matrix.diagonal (toeplitzEigenvalue N s r) := by
    ext k j; rw [Matrix.mul_diagonal]
    simpa [V, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using
      congrFun (tridiagonalToeplitz_mulVec_sin N s r j) k
  have hdet_eq : (tridiagonalToeplitz N s r).det = ∏ j : Fin N, toeplitzEigenvalue N s r j := by
    have h := congrArg Matrix.det hTV
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm V.det] at h
    exact mul_right_cancel₀ (det_toeplitzEigenvectorMatrix_ne_zero N) h
  have hfin_Icc : ∏ j : Fin N, toeplitzEigenvalue N s r j =
      ∏ j ∈ Finset.Icc 1 N, (s + 2 * r * Real.cos (Real.pi * (j : ℝ) / (N + 1 : ℝ))) := by
    simp only [toeplitzEigenvalue_def]
    rw [Fin.prod_univ_eq_prod_range
      (fun j ↦ s + 2 * r * Real.cos (Real.pi * ((j : ℝ) + 1) / (N + 1 : ℝ))) N,
      prod_Icc_one_eq_prod_range]
    exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl
  rw [hdet_eq, hfin_Icc]
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg (lt_of_not_ge hr), prod_Icc_reverse N]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hcast : ((N + 1 - j : ℕ) : ℝ) = (N + 1 : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ N + 1)]; push_cast; ring
    have harg : Real.pi * ((N + 1 - j : ℕ) : ℝ) / (N + 1 : ℝ) =
        Real.pi - Real.pi * (j : ℝ) / (N + 1 : ℝ) := by
      rw [hcast]; field_simp [show (N + 1 : ℝ) ≠ 0 by positivity]
    rw [harg, Real.cos_pi_sub]; ring

/-! ### 2. Control-theoretic Binet formula `(25)` and degenerate case (Section 5.1) -/

/-- Principal complex square root of a real number: $\sqrt{x}$ for $x \ge 0$ and
$i\sqrt{-x}$ for $x < 0$. -/
def csqrt (x : ℝ) : ℂ :=
  if 0 ≤ x then (Real.sqrt x : ℂ) else Complex.I * (Real.sqrt (-x) : ℂ)

theorem csqrt_def (x : ℝ) :
    csqrt x = if 0 ≤ x then (Real.sqrt x : ℂ) else Complex.I * (Real.sqrt (-x) : ℂ) := by rfl

theorem csqrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) : csqrt x = (Real.sqrt x : ℂ) := by
  simp [csqrt_def, hx]

theorem csqrt_of_neg {x : ℝ} (hx : x < 0) : csqrt x = Complex.I * (Real.sqrt (-x) : ℂ) := by
  simp [csqrt_def, not_le_of_gt hx]

@[simp]
theorem csqrt_sq (x : ℝ) : (csqrt x) ^ 2 = (x : ℂ) := by
  rw [csqrt_def]; split_ifs with hx
  · exact_mod_cast Real.sq_sqrt hx
  · rw [mul_pow, Complex.I_sq,
      show ((Real.sqrt (-x) : ℂ)) ^ 2 = ((-x : ℝ) : ℂ) from by
        exact_mod_cast Real.sq_sqrt (by linarith)]
    push_cast; ring

@[simp]
theorem csqrt_zero : csqrt 0 = 0 := by simp [csqrt_of_nonneg le_rfl]

theorem csqrt_eq_zero_iff {x : ℝ} : csqrt x = 0 ↔ x = 0 :=
  ⟨fun h ↦ Complex.ofReal_eq_zero.mp (by rw [← csqrt_sq x, h]; ring),
   fun h ↦ by subst h; exact csqrt_zero⟩

/-- The 1D discrete LQR system associated to $T_N(s, r)$ (Section 5.1, line 870). -/
def toeplitzLQR (N : ℕ) (s r : ℝ) : LQRSystem 1 :=
  LQRSystem.ofBlockJacobi (fun _ : Fin N ↦ s • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ : Fin N ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- The constant $2 \times 2$ real step matrix $M$ of the Toeplitz LQR flow (lines 890--893). -/
def toeplitzStepMatrix (s r : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks ((-r⁻¹) • 1) ((r⁻¹ * (1 + r ^ 2 - s)) • 1)
    ((-r⁻¹) • 1) ((r⁻¹ * (1 - s)) • 1)

theorem toeplitzStepMatrix_def (s r : ℝ) :
    toeplitzStepMatrix s r =
      Matrix.fromBlocks ((-r⁻¹) • 1) ((r⁻¹ * (1 + r ^ 2 - s)) • 1)
        ((-r⁻¹) • 1) ((r⁻¹ * (1 - s)) • 1) := by rfl

/-- The $2 \times 2$ complex version of the Toeplitz step matrix $M$ on `Fin 2`. -/
def toeplitzStepMatrix2 (s r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(r : ℂ)⁻¹, (r : ℂ)⁻¹ * (1 + (r : ℂ) ^ 2 - (s : ℂ));
     -(r : ℂ)⁻¹, (r : ℂ)⁻¹ * (1 - (s : ℂ))]

theorem toeplitzStepMatrix2_def (s r : ℝ) :
    toeplitzStepMatrix2 s r =
      !![-(r : ℂ)⁻¹, (r : ℂ)⁻¹ * (1 + (r : ℂ) ^ 2 - (s : ℂ));
         -(r : ℂ)⁻¹, (r : ℂ)⁻¹ * (1 - (s : ℂ))] := by rfl

/-- Eigenvalue $\mu_+ = \frac{-s + \sqrt{s^2 - 4 r^2}}{2 r}$ of $M$ (equation `(24)`). -/
def toeplitzMuPlus (s r : ℝ) : ℂ := (-(s : ℂ) + csqrt (s ^ 2 - 4 * r ^ 2)) / (2 * (r : ℂ))

/-- Eigenvalue $\mu_- = \frac{-s - \sqrt{s^2 - 4 r^2}}{2 r}$ of $M$ (equation `(24)`). -/
def toeplitzMuMinus (s r : ℝ) : ℂ := (-(s : ℂ) - csqrt (s ^ 2 - 4 * r ^ 2)) / (2 * (r : ℂ))

theorem toeplitzMuPlus_def (s r : ℝ) :
    toeplitzMuPlus s r = (-(s : ℂ) + csqrt (s ^ 2 - 4 * r ^ 2)) / (2 * (r : ℂ)) := by rfl

theorem toeplitzMuMinus_def (s r : ℝ) :
    toeplitzMuMinus s r = (-(s : ℂ) - csqrt (s ^ 2 - 4 * r ^ 2)) / (2 * (r : ℂ)) := by rfl

theorem toeplitzMuPlus_add_toeplitzMuMinus (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    toeplitzMuPlus s r + toeplitzMuMinus s r = -(s : ℂ) / (r : ℂ) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [toeplitzMuPlus_def, toeplitzMuMinus_def]; field_simp [hrc]; ring

theorem toeplitzMuPlus_mul_toeplitzMuMinus (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    toeplitzMuPlus s r * toeplitzMuMinus s r = 1 := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsq : csqrt (s ^ 2 - 4 * r ^ 2) ^ 2 = (s : ℂ) ^ 2 - 4 * (r : ℂ) ^ 2 := by
    rw [csqrt_sq]; push_cast; ring
  rw [toeplitzMuPlus_def, toeplitzMuMinus_def]; field_simp [hrc]; linear_combination -hsq

theorem toeplitzMuPlus_sub_toeplitzMuMinus (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    toeplitzMuPlus s r - toeplitzMuMinus s r = csqrt (s ^ 2 - 4 * r ^ 2) / (r : ℂ) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [toeplitzMuPlus_def, toeplitzMuMinus_def]; field_simp [hrc]; ring

theorem toeplitzMuPlus_eq_toeplitzMuMinus_iff (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    toeplitzMuPlus s r = toeplitzMuMinus s r ↔ s ^ 2 = 4 * r ^ 2 := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [← sub_eq_zero, toeplitzMuPlus_sub_toeplitzMuMinus s hr, div_eq_zero_iff]
  simp [hrc, csqrt_eq_zero_iff, sub_eq_zero]

/-- The diagonalizing matrix $S = \begin{pmatrix} 1 + r\mu_- & 1 + r\mu_+ \\ 1 & 1 \end{pmatrix}$
(Section 5.1, line 902). -/
def toeplitzDiagMatrix (s r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + (r : ℂ) * toeplitzMuMinus s r, 1 + (r : ℂ) * toeplitzMuPlus s r; 1, 1]

theorem toeplitzDiagMatrix_def (s r : ℝ) :
    toeplitzDiagMatrix s r =
      !![1 + (r : ℂ) * toeplitzMuMinus s r, 1 + (r : ℂ) * toeplitzMuPlus s r; 1, 1] := by rfl

/-- Verification that $M S = S\,\mathrm{diag}(\mu_+, \mu_-)$ (Section 5.1, lines 900--906). -/
theorem toeplitzStepMatrix2_mul_diag (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    toeplitzStepMatrix2 s r * toeplitzDiagMatrix s r =
      toeplitzDiagMatrix s r * Matrix.diagonal ![toeplitzMuPlus s r, toeplitzMuMinus s r] := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsum := toeplitzMuPlus_add_toeplitzMuMinus s hr
  have hprod := toeplitzMuPlus_mul_toeplitzMuMinus s hr
  have hs_eq : (r : ℂ) * (toeplitzMuPlus s r + toeplitzMuMinus s r) = -(s : ℂ) := by
    field_simp [hrc] at hsum; linear_combination hsum
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [toeplitzStepMatrix2_def, toeplitzDiagMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      mul_zero, add_zero, zero_add, mul_one] <;>
    field_simp [hrc]
  · linear_combination -hs_eq - (r : ℂ) ^ 2 * hprod
  · linear_combination -hs_eq - (r : ℂ) ^ 2 * hprod
  · linear_combination -hs_eq
  · linear_combination -hs_eq

/-- Verification of $M_k(1) = M$ for $1 \le k \le N$ in `toeplitzLQR` (lines 878--893). -/
theorem stepMatrix_toeplitzLQR (N : ℕ) (s : ℝ) {r : ℝ} (hr : r ≠ 0) (k : Fin N) :
    (toeplitzLQR N s r).stepMatrix 1 (k.val + 1) = toeplitzStepMatrix s r := by
  have hR : ∀ j : Fin N, IsUnit (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := fun _ ↦ by simp [hr]
  rw [toeplitzLQR, LQRSystem.stepMatrix_ofBlockJacobi_succ _ _ hR k, toeplitzStepMatrix_def]
  have hinv : (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = r⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    ext a b; fin_cases a; fin_cases b; simp [hr]
  rw [hinv]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  ring

/-- Verification of the flow formula $\Phi = M^N \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$
(Section 5.1, lines 878--886). -/
theorem flow_toeplitzLQR (N : ℕ) (s : ℝ) {r : ℝ} (hr : r ≠ 0) (k : ℕ) (hk : k ≤ N) :
    (toeplitzLQR N s r).flow 1 (k + 1) =
      (toeplitzStepMatrix s r) ^ k * Matrix.fromBlocks 1 0 1 1 := by
  induction k with
  | zero =>
    rw [pow_zero, Matrix.one_mul, LQRSystem.flow_succ, LQRSystem.flow_zero, Matrix.mul_one,
      toeplitzLQR, LQRSystem.stepMatrix_ofBlockJacobi_zero]
  | succ k ih =>
    rw [LQRSystem.flow_succ, ih (by omega), stepMatrix_toeplitzLQR N s hr ⟨k, by omega⟩,
      pow_succ', Matrix.mul_assoc]

private def sumFin1EquivFin2 : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  invFun i := if i = 0 then Sum.inl 0 else Sum.inr 0
  left_inv
    | Sum.inl a => by fin_cases a; rfl
    | Sum.inr a => by fin_cases a; rfl
  right_inv i := by fin_cases i <;> rfl

private theorem toeplitzFlow_entry_eq_fin2 (N : ℕ) (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ((((toeplitzLQR N s r).flow3 1 (N + 1)).det : ℝ) : ℂ) =
      ((toeplitzStepMatrix2 s r) ^ N * !![(1 : ℂ), 0; 1, 1]) 1 0 := by
  let f : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.reindexRingEquiv ℂ sumFin1EquivFin2).toRingHom.comp Complex.ofRealHom.mapMatrix
  have hfM : f (toeplitzStepMatrix s r) = toeplitzStepMatrix2 s r := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [f, sumFin1EquivFin2, toeplitzStepMatrix_def, toeplitzStepMatrix2_def]
  have hfInit : f (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1) =
      !![(1 : ℂ), 0; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, sumFin1EquivFin2]
  have hfFlow : f ((toeplitzLQR N s r).flow 1 (N + 1)) =
      (toeplitzStepMatrix2 s r) ^ N * !![(1 : ℂ), 0; 1, 1] := by
    rw [flow_toeplitzLQR N s hr N le_rfl, map_mul, map_pow, hfM, hfInit]
  have hblk : ((toeplitzLQR N s r).flow 1 (N + 1)) (Sum.inr 0) (Sum.inl 0) =
      (toeplitzLQR N s r).flow3 1 (N + 1) 0 0 := by
    simpa [Matrix.toBlocks₂₁] using congrFun (congrFun
      (congrArg Matrix.toBlocks₂₁ ((toeplitzLQR N s r).flow_eq_fromBlocks 1 (N + 1))) 0) 0
  have h10 : f ((toeplitzLQR N s r).flow 1 (N + 1)) 1 0 =
      (((toeplitzLQR N s r).flow 1 (N + 1) (Sum.inr 0) (Sum.inl 0) : ℝ) : ℂ) := by
    change Matrix.reindex sumFin1EquivFin2 sumFin1EquivFin2
      (((toeplitzLQR N s r).flow 1 (N + 1)).map Complex.ofRealHom) 1 0 = _
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, sumFin1EquivFin2, Equiv.coe_fn_symm_mk, one_ne_zero, ↓reduceIte]
  rw [← congrFun (congrFun hfFlow 1) 0, h10, hblk, Matrix.det_fin_one]

/-- Diagonalized flow identity (Section 5.1, lines 909--918): when $\mu_+ \neq \mu_-$,
$M^N \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ has $(1, 0)$-entry
$\frac{\mu_+^{N+1} - \mu_-^{N+1}}{\mu_+ - \mu_-}$. -/
theorem toeplitzFlow2_entry_of_ne (N : ℕ) (s : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hne : toeplitzMuPlus s r ≠ toeplitzMuMinus s r) :
    ((toeplitzStepMatrix2 s r) ^ N * !![(1 : ℂ), 0; 1, 1]) 1 0 =
      (toeplitzMuPlus s r ^ (N + 1) - toeplitzMuMinus s r ^ (N + 1)) /
        (toeplitzMuPlus s r - toeplitzMuMinus s r) := by
  have hdiff : toeplitzMuPlus s r - toeplitzMuMinus s r ≠ 0 := sub_ne_zero.mpr hne
  have hMpow : (toeplitzStepMatrix2 s r) ^ N * toeplitzDiagMatrix s r =
      toeplitzDiagMatrix s r *
        Matrix.diagonal ![toeplitzMuPlus s r ^ N, toeplitzMuMinus s r ^ N] := by
    induction N with
    | zero =>
      rw [pow_zero, Matrix.one_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal]
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
        toeplitzStepMatrix2_mul_diag s hr, Matrix.mul_assoc]
      congr 1; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ']
  let v : Fin 2 → ℂ := ![toeplitzMuPlus s r / (toeplitzMuPlus s r - toeplitzMuMinus s r),
    -toeplitzMuMinus s r / (toeplitzMuPlus s r - toeplitzMuMinus s r)]
  have hSv : toeplitzDiagMatrix s r *ᵥ v = ![1, 1] := by
    ext i; fin_cases i <;>
      simp [toeplitzDiagMatrix_def, v, mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hdiff] <;> ring
  have hcol : ((toeplitzStepMatrix2 s r) ^ N * !![(1 : ℂ), 0; 1, 1]) 1 0 =
      ((toeplitzStepMatrix2 s r) ^ N *ᵥ ![1, 1]) 1 := by
    simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]
  rw [hcol, ← hSv, mulVec_mulVec, hMpow, ← mulVec_mulVec]
  simp only [toeplitzDiagMatrix_def, v, mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply,
    zero_ne_one, one_ne_zero, ↓reduceIte, one_mul]
  field_simp [hdiff]; ring

private theorem toeplitzFlow2_entry_sum (N : ℕ) (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ((toeplitzStepMatrix2 s r) ^ N * !![(1 : ℂ), 0; 1, 1]) 1 0 =
      ∑ j ∈ Finset.range (N + 1), toeplitzMuPlus s r ^ j * toeplitzMuMinus s r ^ (N - j) := by
  by_cases hne : toeplitzMuPlus s r ≠ toeplitzMuMinus s r
  · rw [toeplitzFlow2_entry_of_ne N s hr hne, div_eq_iff (sub_ne_zero.mpr hne)]
    simpa [mul_comm] using (geom_sum₂_mul (toeplitzMuPlus s r) (toeplitzMuMinus s r) (N + 1)).symm
  · push Not at hne
    have hsum := toeplitzMuPlus_add_toeplitzMuMinus s hr
    have hprod := toeplitzMuPlus_mul_toeplitzMuMinus s hr
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hCH : (toeplitzStepMatrix2 s r) ^ 2 =
        (-(s : ℂ) / (r : ℂ)) • toeplitzStepMatrix2 s r - 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [toeplitzStepMatrix2_def, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [hrc] <;> ring
    have hrec : ∀ k : ℕ,
        ((toeplitzStepMatrix2 s r) ^ (k + 2) * !![(1 : ℂ), 0; 1, 1]) 1 0 =
          (-(s : ℂ) / (r : ℂ)) *
            ((toeplitzStepMatrix2 s r) ^ (k + 1) * !![(1 : ℂ), 0; 1, 1]) 1 0 -
          ((toeplitzStepMatrix2 s r) ^ k * !![(1 : ℂ), 0; 1, 1]) 1 0 := fun k ↦ by
      rw [pow_add, hCH, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
        Matrix.smul_mul, ← pow_succ]; simp
    have hμ2 : toeplitzMuPlus s r ^ 2 = 1 := by rw [pow_two, ← hne] at *; exact hprod
    have hsr : -(s : ℂ) / (r : ℂ) = 2 * toeplitzMuPlus s r := by rw [← hsum, ← hne]; ring
    have hU : ∀ k : ℕ, ((toeplitzStepMatrix2 s r) ^ k * !![(1 : ℂ), 0; 1, 1]) 1 0 =
        (k + 1 : ℂ) * toeplitzMuPlus s r ^ k := fun k ↦ by
      induction k using Nat.strongRecOn with
      | _ k ih =>
        match k with
        | 0 => simp
        | 1 =>
          simp only [pow_one, toeplitzStepMatrix2_def, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Nat.cast_one]
          rw [show (1 + 1 : ℂ) * toeplitzMuPlus s r = -(s : ℂ) / (r : ℂ) by rw [hsr]; ring]
          field_simp [hrc]; ring
        | m + 2 =>
          rw [hrec m, ih (m + 1) (by omega), ih m (by omega), hsr]
          push_cast
          have h1 : toeplitzMuPlus s r * toeplitzMuPlus s r ^ (m + 1) =
              toeplitzMuPlus s r ^ (m + 2) := by ring
          have h2 : toeplitzMuPlus s r ^ m = toeplitzMuPlus s r ^ (m + 2) := by
            rw [pow_add, hμ2, mul_one]
          linear_combination 2 * ((m : ℂ) + 2) * h1 - ((m : ℂ) + 1) * h2
    rw [hU N]
    have hsum_eq : ∑ j ∈ Finset.range (N + 1),
        toeplitzMuPlus s r ^ j * toeplitzMuMinus s r ^ (N - j) =
        ∑ _j ∈ Finset.range (N + 1), toeplitzMuPlus s r ^ N :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [← hne, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hsum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl

/-- **Equation `(25)` (sum form)** (`\label{eq:det_Toeplitz_control}`, Section 5.1, line 922):
$\det T_N(s, r) = (-r)^N \sum_{j=0}^N \mu_+^j \mu_-^{N-j}$ for $r \neq 0$. -/
theorem det_tridiagonalToeplitz_sum (N : ℕ) (s : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ((tridiagonalToeplitz N s r).det : ℂ) =
      (-(r : ℂ)) ^ N *
        ∑ j ∈ Finset.range (N + 1), toeplitzMuPlus s r ^ j * toeplitzMuMinus s r ^ (N - j) := by
  have hR : ∀ j : Fin N, IsUnit (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := fun _ ↦ by simp [hr]
  have hcor := cor_det_blockJacobiMatrix
    (fun _ : Fin N ↦ s • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ : Fin N ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hR
  rw [← det_tridiagonalToeplitz_eq_det_blockJacobiMatrix] at hcor
  simp only [one_mul, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one,
    Finset.prod_const, Finset.card_univ] at hcor
  have hcorC := congrArg (Complex.ofReal : ℝ → ℂ) hcor
  push_cast at hcorC
  rw [hcorC, ← toeplitzLQR, toeplitzFlow_entry_eq_fin2 N s hr, toeplitzFlow2_entry_sum N s hr,
    show (-(r : ℂ)) ^ N = (-1 : ℂ) ^ N * (r : ℂ) ^ N by rw [← mul_pow]; ring]
  ring

/-- **Equation `(25)` (Binet form)** (`\label{eq:det_Toeplitz_control}`, Section 5.1, line 922):
$\det T_N(s, r) = (-r)^N \frac{\mu_+^{N+1} - \mu_-^{N+1}}{\mu_+ - \mu_-}$ for $r \neq 0$,
$\mu_+ \neq \mu_-$. -/
theorem det_tridiagonalToeplitz_binet (N : ℕ) (s : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hne : toeplitzMuPlus s r ≠ toeplitzMuMinus s r) :
    ((tridiagonalToeplitz N s r).det : ℂ) =
      (-(r : ℂ)) ^ N *
        (toeplitzMuPlus s r ^ (N + 1) - toeplitzMuMinus s r ^ (N + 1)) /
        (toeplitzMuPlus s r - toeplitzMuMinus s r) := by
  rw [det_tridiagonalToeplitz_sum N s hr, mul_div_assoc]
  congr 1; rw [eq_div_iff (sub_ne_zero.mpr hne)]
  simpa [mul_comm] using geom_sum₂_mul (toeplitzMuPlus s r) (toeplitzMuMinus s r) (N + 1)

/-- **Repaired degenerate Toeplitz determinant formula** (repair of Section 5.1, line 926):
when $r \neq 0$ and $\mu_+ = \mu_- = \mu = -s / (2 r)$,
$\det T_N(s, r) = (N + 1) (-r \mu)^N$. -/
theorem det_tridiagonalToeplitz_degenerate_repaired (N : ℕ) (s : ℝ) {r : ℝ} (hr : r ≠ 0)
    (heq : toeplitzMuPlus s r = toeplitzMuMinus s r) :
    (tridiagonalToeplitz N s r).det = (N + 1 : ℝ) * (-r * (-s / (2 * r))) ^ N := by
  have hs2 : s ^ 2 = 4 * r ^ 2 := (toeplitzMuPlus_eq_toeplitzMuMinus_iff s hr).mp heq
  have hμ : toeplitzMuPlus s r = ((-s / (2 * r) : ℝ) : ℂ) := by
    rw [toeplitzMuPlus_def, show s ^ 2 - 4 * r ^ 2 = 0 by linarith, csqrt_zero, add_zero]
    push_cast; ring
  apply Complex.ofReal_injective
  rw [det_tridiagonalToeplitz_sum N s hr]
  have hsum : ∑ j ∈ Finset.range (N + 1),
      toeplitzMuPlus s r ^ j * toeplitzMuMinus s r ^ (N - j) =
      (N + 1 : ℂ) * toeplitzMuPlus s r ^ N := by
    have hcongr : ∑ j ∈ Finset.range (N + 1),
        toeplitzMuPlus s r ^ j * toeplitzMuMinus s r ^ (N - j) =
        ∑ _j ∈ Finset.range (N + 1), toeplitzMuPlus s r ^ N :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [← heq, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  rw [hsum, hμ]; push_cast; rw [mul_pow]; ring

/-- Counterexample to the literal degenerate formula $\det T_N(s, r) = N (-r \mu)^N$ printed in
Section 5.1, line 926: at $N = 1, s = 2, r = 1$, $\det T_1(2, 1) = 2 \neq 1$. -/
theorem toeplitz_degenerate_formula_counterexample :
    (1 : ℝ) ≠ 0 ∧ toeplitzMuPlus 2 1 = toeplitzMuMinus 2 1 ∧
      (tridiagonalToeplitz 1 2 1).det ≠
        (1 : ℝ) * (-(1 : ℝ) * (-(2 : ℝ) / (2 * 1))) ^ 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [toeplitzMuPlus_eq_toeplitzMuMinus_iff 2 (by norm_num)]; norm_num
  · rw [Matrix.det_fin_one, tridiagonalToeplitz_apply]; norm_num

end

end Papers.arxiv_2212_07642
