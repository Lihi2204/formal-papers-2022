module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas PD Sawaya, Joonsuk Huh, "Improved
   resource-tunable near-term quantum algorithms for transition probabilities, with applications
   in physics and variational quantum linear algebra", arXiv:2206.14213,
   https://arxiv.org/abs/2206.14213, DOI: https://doi.org/10.1002/qute.202300042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2206_14213.NotrapSD
public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Toy Spin Operators, Resource Scaling, and Non-Hermitian Dilation (`arXiv:2206.14213`)

Formalizes three analytical components of Nicolas PD Sawaya and Joonsuk Huh (`arXiv:2206.14213`):

1. **Toy local and nonlocal operators** (Section 2, Eqs. (3)--(4), `main.tex:171-183`):
   `A_loc = ∑_i X_i / √n_q` and `A_nonloc = ∑_i X^{⊗ n_q} X_i / √n_q = ∑_i X^{⊗ i} I_i
   X^{⊗(n_q - i - 1)} / √n_q`, built directly on `Cslib.Quantum.pauliXPow`, with exact spectral
   norms `‖A_loc‖ = ‖A_nonloc‖ = √n_q` (and `n_q` unnormalized).
2. **Circuit depths and shot-count resource analysis** (Section 2.1--2.2, Eqs. (7)--(15),
   `main.tex:241-327`):
   - Depth bounds `D^Ibe(k) = 5 + 4(k - 1) = 4k + 1` and `D^VQLS(k) = 4(k - 1)·11 + 4k·4 = 60k - 44`
     (`60 n_q - 104` at `k = n_q - 1`).
   - Equal-uncertainty shot allocation (`main.tex:263-279`).
   - True NOTraP-SD / Ibe shot count from repaired Eq. `\eqref{eq:aAb_sq_2}` (closed form
     `N_W / ε_Q² * (N_P (N_P - 2)² + 9/2 N_P (N_P - 1)) = O(N_P⁵ / ε_Q²)` at `g_k = 1`),
     together with the algebraic evaluation of literal Eq. (11) / Eq. `\eqref{eq:ntot_general}`
     (`main.tex:291,298`), a counterexample showing Eq. (11) disagrees with the partial
     derivatives of Eq. `\eqref{eq:aAb_sq_1}`, and exact scale invariance under relative error
     `η_Q = ε_Q / ‖A‖²` (`O(n_q / η_Q²)` vs. the paper's `O(n_q³ / η_Q²)` at `main.tex:304`).
   - VQLS cross-term decomposition (Eq. (13), `main.tex:311`), circuit count
     `N_W = N_P + N_P(N_P - 1)/2`, true vs. literal Eq. (14) shot counts (`4 g_k² g_l²` vs.
     `2 g_k² g_l²`), and `O(N_P⁴ / ε_Q²)` scaling.
3. **Appendix A: Non-Hermitian matrices** (`\label{apx:nonherm}`, Eqs. (27)--(30),
   `main.tex:761-790`):
   - Decomposition `A = A_H + A_AH` into Hermitian and anti-Hermitian parts.
   - Hermitian block dilation `[[0, A], [Aᴴ, 0]]`, exact transition amplitude preservation
     `⟨0 ⊗ b | [[0, A], [Aᴴ, 0]] | 1 ⊗ x⟩ = ⟨b | A | x⟩`, and unitary equivalence with
     `LinearMap.hermitianDilation` (`TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic`).
   - Sign-repaired Pauli decomposition `X ⊗ A_H + Y ⊗ (i A_AH) = [[0, A], [Aᴴ, 0]]`, exact
     characterization `X ⊗ A_H + Y ⊗ (-i A_AH) = [[0, Aᴴ], [A, 0]]`, and a concrete counterexample
     showing literal Eq. (29) (`main.tex:779`) swaps `A` and `Aᴴ`.

## Main definitions

- `opAloc`, `opAnonloc`, `opAlocUnnorm`, `opAnonlocUnnorm`: toy local and nonlocal operators.
- `ibeMaxDepth`, `vqlsMaxDepth`, `notrapSDShotCount`, `notrapSDShotCountLiteralEq11`,
  `vqlsCircuitCount`, `vqlsShotCount`, `vqlsShotCountLiteralEq14`.
- `hermPart`, `antiHermPart`, `blockDilation`, `boolProdEquivProdL2`.

## Main results

- `allPauliX_mul_singlePauliX`, `norm_opAloc`, `norm_opAnonloc`.
- `equalUncertaintyError_le`, `notrapSDShotCount_ones`, `notrapSDShotCountLiteralEq11_ones`,
  `notrapSDShotCountLiteralEq11_counterexample`, `notrapSDShotCount_scale_invariant`,
  `vqls_transProb_eq`, `vqlsShotCount_ones`, `vqlsShotCountLiteralEq14_counterexample`.
- `blockDilation_isHermitian`, `transAmp_blockDilation`,
  `blockDilation_eq_tauCeti_hermitianDilation`, `blockDilation_eq_pauli_pos`,
  `pauli_neg_I_eq_blockDilation_conjTranspose`, `appendixA_literal_eq29_counterexample`.
-/

public section

namespace Papers.arxiv_2206_14213

open Complex Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

/-! ### Toy Spin Operators `A_loc` and `A_nonloc` (Section 2, `main.tex:171-183`) -/

section ToyOperators

/-- Single-qubit bit-flip mask on qubit `i : Fin n`. -/
def singleXMask (n : ℕ) (i : Fin n) : Fin n → Bool :=
  fun j ↦ decide (j = i)

/-- All-qubits bit-flip mask `X^{⊗ n}`. -/
def allXMask (n : ℕ) : Fin n → Bool :=
  fun _ ↦ true

/-- Nonlocal mask `X^{⊗ i} I_i X^{⊗ (n - i - 1)}` acting by `X` on all qubits except `i`. -/
def nonlocMask (n : ℕ) (i : Fin n) : Fin n → Bool :=
  fun j ↦ decide (j ≠ i)

/-- Single-qubit Pauli-`X` operator `X_i` on `n` qubits via `Cslib.Quantum.pauliXPow`. -/
noncomputable def singlePauliX (n : ℕ) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Cslib.Quantum.pauliXPow (singleXMask n i)

/-- Global Pauli-`X` operator `X^{⊗ n}` on `n` qubits via `Cslib.Quantum.pauliXPow`. -/
noncomputable def allPauliX (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Cslib.Quantum.pauliXPow (allXMask n)

/-- Nonlocal `(n - 1)`-body Pauli string `X^{⊗ i} I_i X^{⊗ (n - i - 1)}`. -/
noncomputable def nonlocTerm (n : ℕ) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Cslib.Quantum.pauliXPow (nonlocMask n i)

/-- **Eq. (4) Pauli identity (`main.tex:177-178`)**:
`X^{⊗ n} X_i = X^{⊗ i} I_i X^{⊗ (n - i - 1)}`. -/
theorem allPauliX_mul_singlePauliX (n : ℕ) (i : Fin n) :
    allPauliX n * singlePauliX n i = nonlocTerm n i := by
  rw [allPauliX, singlePauliX, nonlocTerm, Cslib.Quantum.pauliXPow_mul]
  congr 1
  ext j
  by_cases hj : j = i
  · simp [allXMask, singleXMask, nonlocMask, hj]
    rfl
  · simp [allXMask, singleXMask, nonlocMask, hj]
    rfl

/-- Unnormalized local spin operator `∑_{i=0}^{n-1} X_i`. -/
noncomputable def opAlocUnnorm (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, singlePauliX n i

/-- Unnormalized nonlocal spin operator `∑_{i=0}^{n-1} X^{⊗ n} X_i`. -/
noncomputable def opAnonlocUnnorm (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, nonlocTerm n i

/-- Local operator `A_loc = ∑_{i=0}^{n-1} X_i / √n` (Eq. (3), `main.tex:172`). -/
noncomputable def opAloc (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (((Real.sqrt n : ℝ)⁻¹ : ℝ) : ℂ) • opAlocUnnorm n

/-- Nonlocal operator `A_nonloc = ∑_{i=0}^{n-1} X^{⊗ n} X_i / √n` (Eq. (4), `main.tex:177-178`). -/
noncomputable def opAnonloc (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (((Real.sqrt n : ℝ)⁻¹ : ℝ) : ℂ) • opAnonlocUnnorm n

/-- `A_loc` is Hermitian. -/
theorem opAloc_isHermitian (n : ℕ) : (opAloc n).IsHermitian := by
  rw [Matrix.IsHermitian, opAloc, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [opAlocUnnorm, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Cslib.Quantum.pauliXPow_isHermitian _).eq

/-- `A_nonloc` is Hermitian. -/
theorem opAnonloc_isHermitian (n : ℕ) : (opAnonloc n).IsHermitian := by
  rw [Matrix.IsHermitian, opAnonloc, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [opAnonlocUnnorm, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Cslib.Quantum.pauliXPow_isHermitian _).eq

/-- Uniform superposition state `|+⟩^{⊗ n} = 2^(-n/2) ∑_x |x⟩` on `n` qubits. -/
private noncomputable def plusState (n : ℕ) : EuclideanSpace ℂ (Fin n → Bool) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)

private theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : ‖plusState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [plusState, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt h2pos.le, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ h2pos.ne'
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private theorem pauliXPow_toEuclideanCLM_plusState (n : ℕ) (a : Fin n → Bool) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pauliXPow a) (plusState n) = plusState n := by
  ext y
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [mulVec, dotProduct, Cslib.Quantum.pauliXPow_apply, ite_mul, one_mul, zero_mul,
    plusState, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every bit-flip Pauli string `X^a` has operator norm `1`. -/
theorem norm_pauliXPow (n : ℕ) (a : Fin n → Bool) :
    ‖Cslib.Quantum.pauliXPow a‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [norm_toEuclideanCLM_of_mem_unitaryGroup (Cslib.Quantum.pauliXPow_mem_unitaryGroup a) x,
      one_mul]
  · have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pauliXPow a)).le_opNorm (plusState n)
    rw [pauliXPow_toEuclideanCLM_plusState, norm_plusState, Matrix.l2_opNorm_toEuclideanCLM,
      mul_one] at h
    exact h

/-- Exact operator norm of the unnormalized local sum: `‖∑_{i=0}^{n-1} X_i‖ = n`. -/
theorem norm_opAlocUnnorm (n : ℕ) : ‖opAlocUnnorm n‖ = (n : ℝ) := by
  refine le_antisymm ?_ ?_
  · calc ‖∑ i : Fin n, singlePauliX n i‖
        ≤ ∑ i : Fin n, ‖singlePauliX n i‖ := norm_sum_le _ _
      _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ norm_pauliXPow n _
      _ = (n : ℝ) := by simp
  · have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) (opAlocUnnorm n) (plusState n) =
        ((n : ℝ) : ℂ) • plusState n := by
      rw [opAlocUnnorm, map_sum, sum_apply]
      have hterm : ∀ i : Fin n,
          Matrix.toEuclideanCLM (𝕜 := ℂ) (singlePauliX n i) (plusState n) = plusState n :=
        fun i ↦ pauliXPow_toEuclideanCLM_plusState n (singleXMask n i)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ n (plusState n)]
      simp
    have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) (opAlocUnnorm n)).le_opNorm (plusState n)
    rw [hact, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n),
      norm_plusState, Matrix.l2_opNorm_toEuclideanCLM, mul_one, mul_one] at h
    exact h

/-- Exact operator norm of the unnormalized nonlocal sum: `‖∑_{i=0}^{n-1} X^{⊗ n} X_i‖ = n`. -/
theorem norm_opAnonlocUnnorm (n : ℕ) : ‖opAnonlocUnnorm n‖ = (n : ℝ) := by
  refine le_antisymm ?_ ?_
  · calc ‖∑ i : Fin n, nonlocTerm n i‖
        ≤ ∑ i : Fin n, ‖nonlocTerm n i‖ := norm_sum_le _ _
      _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ norm_pauliXPow n _
      _ = (n : ℝ) := by simp
  · have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) (opAnonlocUnnorm n) (plusState n) =
        ((n : ℝ) : ℂ) • plusState n := by
      rw [opAnonlocUnnorm, map_sum, sum_apply]
      have hterm : ∀ i : Fin n,
          Matrix.toEuclideanCLM (𝕜 := ℂ) (nonlocTerm n i) (plusState n) = plusState n :=
        fun i ↦ pauliXPow_toEuclideanCLM_plusState n (nonlocMask n i)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ n (plusState n)]
      simp
    have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) (opAnonlocUnnorm n)).le_opNorm (plusState n)
    rw [hact, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n),
      norm_plusState, Matrix.l2_opNorm_toEuclideanCLM, mul_one, mul_one] at h
    exact h

/-- Exact spectral norm of `A_loc`: `‖A_loc‖ = √n` (hence `‖A_loc‖² = n`). -/
theorem norm_opAloc (n : ℕ) : ‖opAloc n‖ = Real.sqrt n := by
  rw [opAloc, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_opAlocUnnorm]
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    rw [inv_mul_eq_div, div_eq_iff hpos.ne', Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Exact spectral norm of `A_nonloc`: `‖A_nonloc‖ = √n` (hence `‖A_nonloc‖² = n`). -/
theorem norm_opAnonloc (n : ℕ) : ‖opAnonloc n‖ = Real.sqrt n := by
  rw [opAnonloc, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_opAnonlocUnnorm]
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    rw [inv_mul_eq_div, div_eq_iff hpos.ne', Real.mul_self_sqrt (Nat.cast_nonneg n)]

end ToyOperators

/-! ### Circuit Depths and Shot-Count Resource Analysis (Section 2.1--2.2, `main.tex:241-327`) -/

section ResourceAnalysis

/-- Worst-case circuit depth for Ibe et al. with longest Pauli string length `k`
(Eq. (7), `main.tex:243`). -/
def ibeMaxDepth (k : ℕ) : ℕ :=
  5 + 4 * (k - 1)

/-- For `k ≥ 1`, `D^Ibe(k) = 4k + 1` (`main.tex:243`). -/
theorem ibeMaxDepth_eq {k : ℕ} (hk : 1 ≤ k) : ibeMaxDepth k = 4 * k + 1 := by
  unfold ibeMaxDepth
  omega

/-- Worst-case circuit depth for original VQLS with Toffoli depth 11 and controlled-rotation
depth 4 (Eq. (8), `main.tex:251`). -/
def vqlsMaxDepth (k : ℕ) : ℕ :=
  4 * (k - 1) * 11 + 4 * k * 4

/-- For `k ≥ 1`, `D^VQLS(k) = 60k - 44` (`main.tex:251`). -/
theorem vqlsMaxDepth_eq {k : ℕ} (hk : 1 ≤ k) : vqlsMaxDepth k = 60 * k - 44 := by
  unfold vqlsMaxDepth
  omega

/-- For `A_nonloc` (`k = n_q - 1`, `n_q ≥ 2`), `D^VQLS(n_q - 1) = 60 n_q - 104` (`main.tex:253`). -/
theorem vqlsMaxDepth_nonloc {n : ℕ} (hn : 2 ≤ n) : vqlsMaxDepth (n - 1) = 60 * n - 104 := by
  rw [vqlsMaxDepth_eq (by omega)]
  omega

/-- **Equal-uncertainty shot allocation (`main.tex:263-279`)**: choosing
`n_i = N_W · d_i² / ε_Q²` shots per circuit guarantees total propagated variance
`∑_i d_i² · v_i / n_i ≤ ε_Q²` whenever `0 ≤ v_i ≤ 1` (with equality when `v_i = 1`). -/
theorem equalUncertaintyError_le {nW : ℕ} (hnW : 0 < nW) {εQ : ℝ} (hε : 0 < εQ)
    (d v : Fin nW → ℝ) (hd : ∀ i, d i ≠ 0) (hv1 : ∀ i, v i ≤ 1) :
    let n : Fin nW → ℝ := fun i ↦ (nW : ℝ) * d i ^ 2 / εQ ^ 2
    ∑ i : Fin nW, d i ^ 2 * v i / n i ≤ εQ ^ 2 ∧
      (∀ i, v i = 1 → d i ^ 2 * v i / n i = εQ ^ 2 / (nW : ℝ)) := by
  dsimp only
  have hnWne : (nW : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnW.ne'
  have hterm : ∀ i : Fin nW,
      d i ^ 2 * v i / ((nW : ℝ) * d i ^ 2 / εQ ^ 2) = v i * (εQ ^ 2 / (nW : ℝ)) := by
    intro i
    have hdi : d i ≠ 0 := hd i
    field_simp [hnWne, hε.ne', hdi]
  constructor
  · calc ∑ i : Fin nW, d i ^ 2 * v i / ((nW : ℝ) * d i ^ 2 / εQ ^ 2)
        = ∑ i : Fin nW, v i * (εQ ^ 2 / (nW : ℝ)) := Finset.sum_congr rfl fun i _ ↦ hterm i
      _ ≤ ∑ _i : Fin nW, 1 * (εQ ^ 2 / (nW : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hv1 i) (by positivity)
      _ = εQ ^ 2 := by
          simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnWne]
  · intro i hvi
    rw [hterm i, hvi, one_mul]

/-- True total shot count for Ibe et al. / NOTraP-SD under equal-uncertainty allocation
(`Var(W_i) = 1`), using the exact partial derivatives of Eq. `\eqref{eq:aAb_sq_1}` /
`ibeReconRearranged`. -/
noncomputable def notrapSDShotCount {nP : ℕ} (g : Fin nP → ℝ) (εQ : ℝ) : ℝ :=
  (notrapSDCircuitCount nP : ℝ) / εQ ^ 2 *
    (∑ k : Fin nP, (2 * g k ^ 2 - ∑ l : Fin nP, g k * g l) ^ 2 +
      ∑ k : Fin nP, ∑ l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), 9 * g k ^ 2 * g l ^ 2)

/-- Literal shot-count expression printed in Eq. (11) (`main.tex:291`), with the inner sum in the
first term restricted to `l < k`. -/
noncomputable def notrapSDShotCountLiteralEq11 {nP : ℕ} (g : Fin nP → ℝ) (εQ : ℝ) : ℝ :=
  (notrapSDCircuitCount nP : ℝ) / εQ ^ 2 *
    (∑ k : Fin nP,
        (2 * g k ^ 2 - ∑ l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), g k * g l) ^ 2 +
      ∑ k : Fin nP, ∑ l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), 9 * g k ^ 2 * g l ^ 2)

/-- Helper: number of indices `l < k` in `Fin n` is `k.1`. -/
private theorem card_filter_lt (n : ℕ) (k : Fin n) :
    (Finset.univ.filter (fun l : Fin n ↦ l < k)).card = (k : ℕ) := by
  have hcard : (Finset.univ.filter (fun l : Fin n ↦ l < k)).card = (Finset.range k.1).card := by
    refine Finset.card_nbij (fun l : Fin n ↦ (l : ℕ)) ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hl ⊢
      exact hl
    · intro l₁ _ l₂ _ h
      exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨⟨j, lt_trans hj k.2⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
  simpa using hcard

/-- Helper: cardinality of strictly lower-triangular pairs in `Fin n × Fin n` is `n (n - 1) / 2`. -/
private theorem sum_filter_lt_ones (n : ℕ) :
    ∑ k : Fin n, ∑ _l ∈ Finset.univ.filter (fun l : Fin n ↦ l < k), (1 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_lt]
  have hsum : ∑ k : Fin n, ((k : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (f := fun j : ℕ ↦ (j : ℝ))]
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  exact hsum

/-- Closed form of the true NOTraP-SD shot count for unit coefficients `g_k = 1`:
`n_tot = (N_W / ε_Q²) * (N_P (N_P - 2)² + (9 / 2) N_P (N_P - 1))`, scaling as `Θ(N_P⁵ / ε_Q²)`. -/
theorem notrapSDShotCount_ones (nP : ℕ) (εQ : ℝ) :
    notrapSDShotCount (fun _ : Fin nP ↦ (1 : ℝ)) εQ =
      (notrapSDCircuitCount nP : ℝ) / εQ ^ 2 *
        ((nP : ℝ) * ((nP : ℝ) - 2) ^ 2 + (9 / 2 : ℝ) * (nP : ℝ) * ((nP : ℝ) - 1)) ∧
    notrapSDShotCount (fun _ : Fin nP ↦ (1 : ℝ)) εQ =
      (3 * (nP : ℝ) ^ 2 - (nP : ℝ)) * (2 * (nP : ℝ) ^ 3 + (nP : ℝ) ^ 2 - (nP : ℝ)) /
        (4 * εQ ^ 2) := by
  have hcross : ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (9 : ℝ) =
      (9 / 2 : ℝ) * (nP : ℝ) * ((nP : ℝ) - 1) := by
    have h1 : ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (9 : ℝ) =
        9 * ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (1 : ℝ) := by
      simp only [Finset.mul_sum, mul_one]
    rw [h1, sum_filter_lt_ones]
    ring
  have h1 : notrapSDShotCount (fun _ : Fin nP ↦ (1 : ℝ)) εQ =
      (notrapSDCircuitCount nP : ℝ) / εQ ^ 2 *
        ((nP : ℝ) * ((nP : ℝ) - 2) ^ 2 + (9 / 2 : ℝ) * (nP : ℝ) * ((nP : ℝ) - 1)) := by
    unfold notrapSDShotCount
    simp only [one_pow, mul_one]
    rw [hcross]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    ring
  refine ⟨h1, ?_⟩
  rw [h1, (notrapSDCircuitCount_real nP).2]
  ring

/-- Exact algebraic evaluation of the literal Eq. (11) expression at `g_k = 1`, verifying the
polynomial in Eq. `\eqref{eq:ntot_general}` (`main.tex:298`):
`∑_{k=0}^{N_P-1} (2 - k)² = (1 / 6) N_P (2 N_P² - 15 N_P + 37)`. -/
theorem notrapSDShotCountLiteralEq11_ones (nP : ℕ) (εQ : ℝ) :
    notrapSDShotCountLiteralEq11 (fun _ : Fin nP ↦ (1 : ℝ)) εQ =
      (notrapSDCircuitCount nP : ℝ) / εQ ^ 2 *
        ((1 / 6 : ℝ) * (nP : ℝ) * (2 * (nP : ℝ) ^ 2 - 15 * (nP : ℝ) + 37) +
          (9 / 2 : ℝ) * (nP : ℝ) * ((nP : ℝ) - 1)) := by
  have hsum_k : ∑ k : Fin nP, (2 - ((k : ℕ) : ℝ)) ^ 2 =
      (1 / 6 : ℝ) * (nP : ℝ) * (2 * (nP : ℝ) ^ 2 - 15 * (nP : ℝ) + 37) := by
    rw [Fin.sum_univ_eq_sum_range (f := fun j : ℕ ↦ (2 - (j : ℝ)) ^ 2)]
    induction nP with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hcross : ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (9 : ℝ) =
      (9 / 2 : ℝ) * (nP : ℝ) * ((nP : ℝ) - 1) := by
    have h1 : ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (9 : ℝ) =
        9 * ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (1 : ℝ) := by
      simp only [Finset.mul_sum, mul_one]
    rw [h1, sum_filter_lt_ones]; ring
  unfold notrapSDShotCountLiteralEq11
  simp only [one_pow, mul_one]
  rw [hcross]
  have hfirst : (∑ k : Fin nP,
      (2 - ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (1 : ℝ)) ^ 2) =
      ∑ k : Fin nP, (2 - ((k : ℕ) : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [card_filter_lt]
  rw [hfirst, hsum_k]

/-- **Counterexample to literal Eq. (11) (`main.tex:291`)**: for `N_P = 2`, `g = ![1, 1]`,
`ε_Q = 1`, the exact partial derivatives of Eq. `\eqref{eq:aAb_sq_1}` / `ibeReconRearranged`
give `notrapSDShotCount = 45`, whereas literal Eq. (11) evaluates to `70 ≠ 45`. -/
theorem notrapSDShotCountLiteralEq11_counterexample :
    notrapSDShotCount (fun _ : Fin 2 ↦ (1 : ℝ)) 1 = 45 ∧
      notrapSDShotCountLiteralEq11 (fun _ : Fin 2 ↦ (1 : ℝ)) 1 = 70 ∧
      notrapSDShotCountLiteralEq11 (fun _ : Fin 2 ↦ (1 : ℝ)) 1 ≠
        notrapSDShotCount (fun _ : Fin 2 ↦ (1 : ℝ)) 1 := by
  have h1 := (notrapSDShotCount_ones 2 1).1
  have h2 := notrapSDShotCountLiteralEq11_ones 2 1
  have hNW : (notrapSDCircuitCount 2 : ℝ) = 5 := by
    rw [(notrapSDCircuitCount_real 2).2]; norm_num
  rw [hNW] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2, by linarith⟩

/-- **Scale invariance of NOTraP-SD shot count (`main.tex:304`)**: rescaling `g ↦ c · g`
(i.e. `A ↦ c · A`) and `ε_Q ↦ c² · ε_Q` leaves `notrapSDShotCount` unchanged. -/
theorem notrapSDShotCount_scale_invariant {nP : ℕ} (g : Fin nP → ℝ) {c εQ : ℝ} (hc : c ≠ 0) :
    notrapSDShotCount (fun k ↦ c * g k) (c ^ 2 * εQ) = notrapSDShotCount g εQ := by
  unfold notrapSDShotCount
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have h1 : ∑ k : Fin nP, (2 * (c * g k) ^ 2 - ∑ l : Fin nP, (c * g k) * (c * g l)) ^ 2 =
      c ^ 4 * ∑ k : Fin nP, (2 * g k ^ 2 - ∑ l : Fin nP, g k * g l) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ∑ l : Fin nP, (c * g k) * (c * g l) = c ^ 2 * ∑ l : Fin nP, g k * g l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hinner]
    ring
  have h2 : ∑ k : Fin nP, ∑ l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k),
        9 * (c * g k) ^ 2 * (c * g l) ^ 2 =
      c ^ 4 * ∑ k : Fin nP, ∑ l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k),
        9 * g k ^ 2 * g l ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1, h2, ← mul_add]
  by_cases hε : εQ = 0
  · simp [hε]
  · field_simp [hc4, hc, hε]

/-- **Relative-error scaling (`main.tex:304`)**: substituting `ε_Q = η_Q · ‖A_loc‖² = η_Q · n_q`
with `g_k = 1 / √n_q` (equivalently `g_k = 1` with `ε_Q = η_Q · ‖∑ X_i‖² = η_Q · n_q²`) gives
`n_tot = (3 n_q - 1)(2 n_q² + n_q - 1) / (4 n_q² η_Q²) = Θ(n_q / η_Q²)` (whereas dividing by
`‖A‖²` instead of `‖A‖⁴` produces `Θ(n_q³ / η_Q²)`). -/
theorem notrapSDShotCount_relError_aloc {n : ℕ} (hn : 0 < n) {ηQ : ℝ} (hη : ηQ ≠ 0) :
    notrapSDShotCount (fun _ : Fin n ↦ (Real.sqrt n)⁻¹) (ηQ * ‖opAloc n‖ ^ 2) =
      (3 * (n : ℝ) - 1) * (2 * (n : ℝ) ^ 2 + (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2 * ηQ ^ 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
  rw [norm_opAloc, hsq]
  have hscale := notrapSDShotCount_scale_invariant (fun _ : Fin n ↦ (1 : ℝ))
    (c := (Real.sqrt n)⁻¹) (εQ := ηQ * (n : ℝ) ^ 2) (inv_ne_zero hsqpos.ne')
  have heq : ((Real.sqrt n)⁻¹) ^ 2 * (ηQ * (n : ℝ) ^ 2) = ηQ * (n : ℝ) := by
    rw [inv_pow, hsq]
    field_simp [hnpos.ne']
  rw [show (fun _ : Fin n ↦ (Real.sqrt n)⁻¹) = (fun k : Fin n ↦ (Real.sqrt n)⁻¹ * (1 : ℝ)) by
    ext _; ring, ← heq, hscale, (notrapSDShotCount_ones n (ηQ * (n : ℝ) ^ 2)).2]
  field_simp [hnpos.ne', hη]

/-! ### VQLS Cross-Term Decomposition and Shot Count (Section 2.2, `main.tex:307-326`) -/

/-- **VQLS cross-term decomposition (Eq. (13), `main.tex:311`)**: exact for *arbitrary*
(possibly non-orthogonal) states `|a⟩, |b⟩` and Hermitian `P_k`. -/
theorem vqls_transProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (g : Fin m → ℝ)
    {P : Fin m → Matrix ι ι ℂ} (hPH : ∀ k, (P k).IsHermitian)
    (a b : EuclideanSpace ℂ ι) :
    transProb a b (pauliLinearComb g P) =
      ∑ k : Fin m, g k ^ 2 * transProb a b (P k) +
        ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l < k),
          g k * g l * (2 * (transAmp a b (P l) * transAmp b a (P k)).re) := by
  rw [transProb_eq_norm_sq, transAmp_pauliLinearComb, norm_sq_sum_eq_diag_add_cross]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transProb_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : ((g k : ℂ) * transAmp a b (P k) * star ((g l : ℂ) * transAmp a b (P l))).re =
        g k * g l * (transAmp a b (P l) * transAmp b a (P k)).re := by
      have hconj : (transAmp a b (P k) * transAmp b a (P l)).re =
          (transAmp a b (P l) * transAmp b a (P k)).re := by
        have h1 : (transAmp a b (P k) * transAmp b a (P l)).re =
            (star (transAmp a b (P k) * transAmp b a (P l))).re := by simp
        rw [h1, star_mul, star_transAmp_of_isHermitian a b (hPH k),
          star_transAmp_of_isHermitian b a (hPH l)]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        star_transAmp_of_isHermitian a b (hPH l)]
      have heq : (g k : ℂ) * transAmp a b (P k) * (transAmp b a (P l) * (g l : ℂ)) =
          ((g k * g l : ℝ) : ℂ) * (transAmp a b (P k) * transAmp b a (P l)) := by
        push_cast; ring
      rw [heq, Complex.re_ofReal_mul, hconj]
    rw [hmul]
    ring

/-- Number of distinct circuits in VQLS: `N_W = N_P + N_P (N_P - 1) / 2` (`main.tex:313`). -/
def vqlsCircuitCount (nP : ℕ) : ℕ :=
  nP + nP.choose 2

/-- Closed-form VQLS circuit count `2 N_W = N_P² + N_P` (`main.tex:313`). -/
theorem two_mul_vqlsCircuitCount (nP : ℕ) :
    2 * vqlsCircuitCount nP = nP ^ 2 + nP := by
  unfold vqlsCircuitCount
  have h2 : 2 * nP.choose 2 = nP * (nP - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self nP |>.two_dvd
  cases nP with
  | zero => simp
  | succ k =>
    have h2' : 2 * (k + 1).choose 2 = (k + 1) * k := by simpa using h2
    have h3 : 2 * ((k + 1) + (k + 1).choose 2) = 2 * (k + 1) + (k + 1) * k := by linarith
    rw [h3]
    ring

/-- True equal-uncertainty VQLS shot count from Eq. (13) (`(2 g_k g_l)² = 4 g_k² g_l²`). -/
noncomputable def vqlsShotCount {nP : ℕ} (g : Fin nP → ℝ) (εQ : ℝ) : ℝ :=
  (vqlsCircuitCount nP : ℝ) / εQ ^ 2 *
    (∑ k : Fin nP, g k ^ 4 +
      ∑ k : Fin nP, ∑ l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), 4 * g k ^ 2 * g l ^ 2)

/-- Literal VQLS shot count printed in Eq. (14) (`main.tex:315`), with `2 g_k² g_l²`. -/
noncomputable def vqlsShotCountLiteralEq14 {nP : ℕ} (g : Fin nP → ℝ) (εQ : ℝ) : ℝ :=
  (vqlsCircuitCount nP : ℝ) / εQ ^ 2 *
    (∑ k : Fin nP, g k ^ 4 +
      ∑ k : Fin nP, ∑ l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), 2 * g k ^ 2 * g l ^ 2)

/-- Closed form of both the true VQLS shot count and literal Eq. (14) (`main.tex:320-323`) at
`g_k = 1`, showing both scale as `Θ(N_P⁴ / ε_Q²)`. -/
theorem vqlsShotCount_ones (nP : ℕ) (εQ : ℝ) :
    vqlsShotCount (fun _ : Fin nP ↦ (1 : ℝ)) εQ =
      (vqlsCircuitCount nP : ℝ) / εQ ^ 2 * ((nP : ℝ) + 2 * ((nP : ℝ) - 1) * (nP : ℝ)) ∧
    vqlsShotCountLiteralEq14 (fun _ : Fin nP ↦ (1 : ℝ)) εQ =
      (vqlsCircuitCount nP : ℝ) / εQ ^ 2 * ((nP : ℝ) + ((nP : ℝ) - 1) * (nP : ℝ)) := by
  have hsum4 : ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (4 : ℝ) =
      2 * ((nP : ℝ) - 1) * (nP : ℝ) := by
    have h1 : ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (4 : ℝ) =
        4 * ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (1 : ℝ) := by
      simp only [Finset.mul_sum, mul_one]
    rw [h1, sum_filter_lt_ones]; ring
  have hsum2 : ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (2 : ℝ) =
      ((nP : ℝ) - 1) * (nP : ℝ) := by
    have h1 : ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (2 : ℝ) =
        2 * ∑ k : Fin nP, ∑ _l ∈ Finset.univ.filter (fun l : Fin nP ↦ l < k), (1 : ℝ) := by
      simp only [Finset.mul_sum, mul_one]
    rw [h1, sum_filter_lt_ones]; ring
  constructor
  · unfold vqlsShotCount
    simp only [one_pow, mul_one]
    rw [hsum4]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · unfold vqlsShotCountLiteralEq14
    simp only [one_pow, mul_one]
    rw [hsum2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Counterexample to literal Eq. (14) off-diagonal factor (`main.tex:315`)**: for `N_P = 2`,
`g = ![1, 1]`, `ε_Q = 1`, `vqlsShotCount = 18` (from `(2 g_1 g_0)² = 4`) while
`vqlsShotCountLiteralEq14 = 12 ≠ 18` (from `2 g_1² g_0² = 2`). -/
theorem vqlsShotCountLiteralEq14_counterexample :
    vqlsShotCount (fun _ : Fin 2 ↦ (1 : ℝ)) 1 = 18 ∧
      vqlsShotCountLiteralEq14 (fun _ : Fin 2 ↦ (1 : ℝ)) 1 = 12 ∧
      vqlsShotCountLiteralEq14 (fun _ : Fin 2 ↦ (1 : ℝ)) 1 ≠
        vqlsShotCount (fun _ : Fin 2 ↦ (1 : ℝ)) 1 := by
  have h := vqlsShotCount_ones 2 1
  have hNW : vqlsCircuitCount 2 = 3 := by decide
  rw [hNW] at h
  norm_num at h
  exact ⟨h.1, h.2, by linarith⟩

end ResourceAnalysis

/-! ### Appendix A: Non-Hermitian Matrix Dilation (`\label{apx:nonherm}`, `main.tex:761-790`) -/

section NonHermitianDilation

variable {ι : Type*}

/-- Hermitian part `A_H = (A + Aᴴ) / 2` (`main.tex:776`). -/
noncomputable def hermPart (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (A + Aᴴ)

/-- Anti-Hermitian part `A_AH = (A - Aᴴ) / 2` (`main.tex:776`). -/
noncomputable def antiHermPart (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (A - Aᴴ)

/-- Decomposition `A = A_H + A_AH` (Eq. (28), `main.tex:772`). -/
theorem hermPart_add_antiHermPart (A : Matrix ι ι ℂ) :
    hermPart A + antiHermPart A = A := by
  ext i j
  simp only [hermPart, antiHermPart, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  ring

/-- `A_H` is Hermitian. -/
theorem hermPart_isHermitian (A : Matrix ι ι ℂ) : (hermPart A).IsHermitian := by
  rw [Matrix.IsHermitian, hermPart, conjTranspose_smul, conjTranspose_add,
    conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf, add_comm]

/-- `A_AH` is anti-Hermitian (`A_AHᴴ = -A_AH`). -/
theorem antiHermPart_conjTranspose (A : Matrix ι ι ℂ) : (antiHermPart A)ᴴ = -antiHermPart A := by
  rw [antiHermPart, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf, ← smul_neg, neg_sub]

/-- `i • A_AH` is Hermitian. -/
theorem I_smul_antiHermPart_isHermitian (A : Matrix ι ι ℂ) :
    (Complex.I • antiHermPart A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, antiHermPart_conjTranspose]
  simp

/-- `(-i) • A_AH` is Hermitian. -/
theorem neg_I_smul_antiHermPart_isHermitian (A : Matrix ι ι ℂ) :
    ((-Complex.I) • antiHermPart A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, antiHermPart_conjTranspose]
  simp

/-- Block Hermitian dilation `[[0, A], [Aᴴ, 0]]` on `Bool × ι` (Eq. (27), `main.tex:765-768`),
where `false` indexes block 0 (`|0⟩`) and `true` indexes block 1 (`|1⟩`). -/
noncomputable def blockDilation (A : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | false, true => A p.2 q.2
    | true, false => Aᴴ p.2 q.2
    | _, _ => 0

/-- `blockDilation A = [[0, A], [Aᴴ, 0]]` is always Hermitian (`main.tex:763-768`). -/
theorem blockDilation_isHermitian (A : Matrix ι ι ℂ) : (blockDilation A).IsHermitian := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [blockDilation, Matrix.conjTranspose_apply]

/-- **Sign-repaired Pauli decomposition of Eq. (27)**:
`X ⊗ A_H + Y ⊗ (i A_AH) = [[0, A], [Aᴴ, 0]]`. -/
theorem blockDilation_eq_pauli_pos (A : Matrix ι ι ℂ) :
    blockDilation A =
      Cslib.Quantum.pauliX ⊗ₖ hermPart A + pauliY ⊗ₖ (Complex.I • antiHermPart A) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;>
    simp [blockDilation, hermPart, antiHermPart, Cslib.Quantum.pauliX_apply, pauliY_apply,
      Matrix.conjTranspose_apply]
  · ring_nf
    rw [Complex.I_sq]
    ring
  · ring_nf
    rw [Complex.I_sq]
    ring

/-- **Exact characterization of literal Eq. (29) (`main.tex:779`)**:
`X ⊗ A_H + Y ⊗ (-i A_AH) = [[0, Aᴴ], [A, 0]] = blockDilation Aᴴ` (the adjoint-swapped dilation). -/
theorem pauli_neg_I_eq_blockDilation_conjTranspose (A : Matrix ι ι ℂ) :
    Cslib.Quantum.pauliX ⊗ₖ hermPart A + pauliY ⊗ₖ ((-Complex.I) • antiHermPart A) =
      blockDilation Aᴴ := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;>
    simp [blockDilation, hermPart, antiHermPart, Cslib.Quantum.pauliX_apply, pauliY_apply,
      Matrix.conjTranspose_apply]
  · ring_nf
    rw [Complex.I_sq]
    ring
  · ring_nf
    rw [Complex.I_sq]
    ring

section NonHermitianStates

variable [Fintype ι] [DecidableEq ι]

/-- **Appendix A transition-amplitude recovery (Eq. (30), `main.tex:785-788`)**:
`⟨0 ⊗ b | [[0, A], [Aᴴ, 0]] | 1 ⊗ x⟩ = ⟨b | A | x⟩` and `⟨0 ⊗ b | 1 ⊗ x⟩ = 0`. -/
theorem transAmp_blockDilation (b x : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    transAmp (acuteState b) (graveState x) (blockDilation A) = transAmp b x A ∧
      transProb (acuteState b) (graveState x) (blockDilation A) = transProb b x A ∧
      inner ℂ (acuteState b) (graveState x) = 0 := by
  have hamp : transAmp (acuteState b) (graveState x) (blockDilation A) = transAmp b x A := by
    rw [blockDilation_eq_pauli_pos, transAmp_add, transAmp_acute_grave_kronecker,
      transAmp_acute_grave_kronecker, transAmp_ket_false_ket_true_pauliX, one_mul]
    have hY : transAmp (Cslib.Quantum.ket false) (Cslib.Quantum.ket true) pauliY = -Complex.I := by
      rw [transAmp_ket, pauliY_apply]; simp
    rw [hY, transAmp_smul]
    have hcomb :
        transAmp b x (hermPart A) + -Complex.I * (Complex.I * transAmp b x (antiHermPart A)) =
        transAmp b x (hermPart A + antiHermPart A) := by
      rw [transAmp_add]
      have hI : -Complex.I * Complex.I = 1 := by simp
      calc transAmp b x (hermPart A) + -Complex.I * (Complex.I * transAmp b x (antiHermPart A))
          = transAmp b x (hermPart A) + (-Complex.I * Complex.I) * transAmp b x (antiHermPart A) :=
            by ring
        _ = transAmp b x (hermPart A) + transAmp b x (antiHermPart A) := by rw [hI, one_mul]
    rw [hcomb, hermPart_add_antiHermPart]
  exact ⟨hamp, by rw [transProb_eq_norm_sq, transProb_eq_norm_sq, hamp],
    inner_acuteState_graveState b x⟩

/-- Canonical unitary equivalence `EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] WithLp 2 (EuclideanSpace ℂ ι ×
EuclideanSpace ℂ ι)` identifying ancilla `false`/`true` blocks with the `L²` direct sum used by
`TauCeti`'s `LinearMap.hermitianDilation`. -/
noncomputable def boolProdEquivProdL2 :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] WithLp 2 (EuclideanSpace ℂ ι × EuclideanSpace ℂ ι) where
  toFun v := WithLp.toLp 2 (Cslib.Quantum.condState false v, Cslib.Quantum.condState true v)
  invFun p := WithLp.toLp 2 fun q ↦
    if q.1 then (WithLp.ofLp p).2.ofLp q.2 else (WithLp.ofLp p).1.ofLp q.2
  left_inv v := by
    ext ⟨b, i⟩
    cases b <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp
  map_smul' c v := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp
  norm_map' v := by
    have hsq : ‖WithLp.toLp 2 (Cslib.Quantum.condState false v,
        Cslib.Quantum.condState true v)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hfst : (WithLp.toLp 2 (Cslib.Quantum.condState false v,
          Cslib.Quantum.condState true v)).fst = Cslib.Quantum.condState false v := rfl
      have hsnd : (WithLp.toLp 2 (Cslib.Quantum.condState false v,
          Cslib.Quantum.condState true v)).snd = Cslib.Quantum.condState true v := rfl
      rw [hfst, hsnd]
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool,
        Cslib.Quantum.condState_apply]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Bridge to `TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic`**: under
`boolProdEquivProdL2`, `blockDilation A = [[0, A], [Aᴴ, 0]]` is unitarily equivalent to
`TauCeti`'s `(Matrix.toEuclideanLin Aᴴ).hermitianDilation`, and `blockDilation Aᴴ = [[0, Aᴴ],
[A, 0]]` (literal Eq. (29)) is unitarily equivalent to
`(Matrix.toEuclideanLin A).hermitianDilation`. -/
theorem blockDilation_eq_tauCeti_hermitianDilation (A : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ (Bool × ι)) :
    boolProdEquivProdL2 (Matrix.toEuclideanCLM (𝕜 := ℂ) (blockDilation A) v) =
      (Matrix.toEuclideanLin (𝕜 := ℂ) Aᴴ).hermitianDilation (boolProdEquivProdL2 v) ∧
    boolProdEquivProdL2 (Matrix.toEuclideanCLM (𝕜 := ℂ) (blockDilation Aᴴ) v) =
      (Matrix.toEuclideanLin (𝕜 := ℂ) A).hermitianDilation (boolProdEquivProdL2 v) := by
  have hadj : ∀ M : Matrix ι ι ℂ,
      LinearMap.adjoint (Matrix.toEuclideanLin (𝕜 := ℂ) M) =
        Matrix.toEuclideanLin (𝕜 := ℂ) Mᴴ := by
    intro M
    apply LinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro w
    rw [LinearMap.adjoint_inner_right]
    have hstar : (Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ :
        EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) =
        ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) M) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      rfl
    have hclm : ∀ K : Matrix ι ι ℂ, ∀ z : EuclideanSpace ℂ ι,
        Matrix.toEuclideanLin (𝕜 := ℂ) K z = Matrix.toEuclideanCLM (𝕜 := ℂ) K z := fun K z ↦ by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℂ) K]
      rfl
    rw [hclm M w, hclm Mᴴ u, hstar, ContinuousLinearMap.adjoint_inner_right]
  have hmain : ∀ M : Matrix ι ι ℂ,
      boolProdEquivProdL2 (Matrix.toEuclideanCLM (𝕜 := ℂ) (blockDilation M) v) =
        (Matrix.toEuclideanLin (𝕜 := ℂ) Mᴴ).hermitianDilation (boolProdEquivProdL2 v) := by
    intro M
    apply WithLp.ofLp_injective 2
    rw [LinearMap.hermitianDilation_apply, hadj Mᴴ, conjTranspose_conjTranspose]
    ext i
    · simp only [boolProdEquivProdL2, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Cslib.Quantum.condState_apply,
        Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
        blockDilation, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℂ) M]
      simp [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct]
    · simp only [boolProdEquivProdL2, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Cslib.Quantum.condState_apply,
        Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
        blockDilation, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℂ) Mᴴ]
      simp [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct]
  exact ⟨hmain A, by simpa [conjTranspose_conjTranspose] using hmain Aᴴ⟩

end NonHermitianStates

/-- **Counterexample to literal Eq. (29) (`main.tex:779`)**: for the non-Hermitian matrix
`A = [[0, 1], [0, 0]]` on `Bool` and unit states `|b⟩ = |0⟩`, `|x⟩ = |1⟩`, the literal Eq. (29)
expression `X ⊗ A_H + Y ⊗ (-i A_AH)` does not equal `[[0, A], [Aᴴ, 0]]`, and its transition
probability between `|0⟩ ⊗ |b⟩` and `|1⟩ ⊗ |x⟩` is `0` whereas `|⟨b | A | x⟩|² = 1`. The
sign-repaired operator `X ⊗ A_H + Y ⊗ (i A_AH)` equals `[[0, A], [Aᴴ, 0]]` and recovers `1`. -/
theorem appendixA_literal_eq29_counterexample :
    let A : Matrix Bool Bool ℂ := Matrix.of fun p q ↦ if !p && q then 1 else 0
    let litOp := Cslib.Quantum.pauliX ⊗ₖ hermPart A + pauliY ⊗ₖ ((-Complex.I) • antiHermPart A)
    let repOp := Cslib.Quantum.pauliX ⊗ₖ hermPart A + pauliY ⊗ₖ (Complex.I • antiHermPart A)
    let b := Cslib.Quantum.ket false
    let x := Cslib.Quantum.ket true
    litOp ≠ blockDilation A ∧
      repOp = blockDilation A ∧
      transProb b x A = 1 ∧
      transProb (acuteState b) (graveState x) litOp = 0 ∧
      transProb (acuteState b) (graveState x) repOp = 1 := by
  dsimp only
  set A : Matrix Bool Bool ℂ := Matrix.of fun p q ↦ if !p && q then 1 else 0
  set litOp := Cslib.Quantum.pauliX ⊗ₖ hermPart A + pauliY ⊗ₖ ((-Complex.I) • antiHermPart A)
  set repOp := Cslib.Quantum.pauliX ⊗ₖ hermPart A + pauliY ⊗ₖ (Complex.I • antiHermPart A)
  set b := Cslib.Quantum.ket false
  set x := Cslib.Quantum.ket true
  have hrep : repOp = blockDilation A := (blockDilation_eq_pauli_pos A).symm
  have hlit_eq : litOp = blockDilation Aᴴ := pauli_neg_I_eq_blockDilation_conjTranspose A
  have hTP : transProb b x A = 1 := by
    rw [transProb_eq_norm_sq, transAmp_ket]
    simp [A]
  have hTPlit : transProb (acuteState b) (graveState x) litOp = 0 := by
    rw [hlit_eq, (transAmp_blockDilation b x Aᴴ).2.1, transProb_eq_norm_sq, transAmp_ket]
    simp [A, Matrix.conjTranspose_apply]
  have hTPrep : transProb (acuteState b) (graveState x) repOp = 1 := by
    rw [hrep, (transAmp_blockDilation b x A).2.1, hTP]
  have hne : litOp ≠ blockDilation A := by
    intro heq
    have h01 : transProb (acuteState b) (graveState x) litOp =
        transProb (acuteState b) (graveState x) (blockDilation A) := by rw [heq]
    rw [hTPlit, ← hrep, hTPrep] at h01
    norm_num at h01
  exact ⟨hne, hrep, hTP, hTPlit, hTPrep⟩

end NonHermitianDilation

end Papers.arxiv_2206_14213
