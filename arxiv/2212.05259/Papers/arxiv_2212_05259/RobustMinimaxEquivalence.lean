module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, S. P. Nandanoori,
   D. A. Barajas-Solano, "Online Real-time Learning of Dynamical Systems from Noisy Streaming
   Data: A Koopman Operator Approach", arXiv:2212.05259 (v1), https://arxiv.org/abs/2212.05259.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2212_05259.RobustEDMD

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Robust Koopman Minimax Equivalence, El Ghaoui–Lebret SOC Bounds, and Source Discrepancies

This module formalizes Section 3.2, bridging Proposition 4 (`\label{edmd_robust_convex}`, Eq. (7),
lines 290–312) to Theorem 5 (Eq. (8) and Eq. (9), lines 321–405) of S. Sinha,
S. P. Nandanoori, and D. A. Barajas-Solano, *"Online Real-time Learning of Dynamical Systems from
Noisy Streaming Data: A Koopman Operator Approach"*, `arXiv:2212.05259v1`, inside
`namespace Papers.arxiv_2212_05259` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Vectorization and Kronecker calculus (Eqs. (10)–(11), lines 333–356)**: Frobenius-to-$\ell_2$
   isometry of `Matrix.vec`, Kronecker product identities for $(M K)\text{-vec}$ and
   $(K M^\top)\text{-vec}$, and the vectorized residual `robustResidual_eq_vec`.
2. **Sound regularized upper bound and Proposition 4 → Theorem 5 bridge (lines 290–371)**:
   Frobenius upper bounds showing Eq. (9) controls the Eq. (8) worst-case
   residual up to $\lambda$, connected directly to `edmdUncertaintySet` from Proposition 4
   (`\label{edmd_robust_convex}`, Eq. (7)) via `edmdNoiseBound`, `sSup_edmdRobustResidual_le`, and
   `iInf_edmdRobustResidual_le_iInf_l1_add`.
3. **Exact El Ghaoui–Lebret second-order-cone minimax theorems (Eqs. (12)–(16), lines 361–402)**:
   exact column-vector and unstructured block-perturbation SOC characterizations (Eq. (16)),
   plus exact $K = 1$ minimizer equivalence between Eq. (8) and Eq. (9).
4. **Compiled-source discrepancy counterexamples (lines 321–405)**: counterexamples refuting the
   Kronecker order in Eq. (10) and the claimed equivalence between Eq. (8),
   Eq. (16), and Eq. (9), including non-equivalence
   for every $\lambda > 0$ over a positive-radius compact Frobenius ball.

## Main declarations

- `frobenius_norm_eq_norm_toLp_vec`, `vec_mul_eq_one_kronecker_mulVec`,
  `kronecker_one_mulVec_vec_eq`, `robustResidual`, `robustResidual_eq_vec`.
- `robustResidual_le_add`, `bddAbove_robustResidual`, `sSup_robustResidual_le`,
  `iInf_robustResidual_le_iInf_l1_add`, `edmdNoiseBound`, `edmdNoiseBound_def`,
  `frobenius_norm_mem_edmdUncertaintySet_le`, `edmdUncertaintySet_nonempty`,
  `sSup_edmdRobustResidual_le`, `iInf_edmdRobustResidual_le_iInf_l1_add`.
- `elGhaouiLebret_homog_isGreatest_of_nonempty`, `elGhaouiLebret_vector_isGreatest_of_nonempty`,
  `elGhaouiLebret_vector_isGreatest`, `vecI`, `elGhaouiLebret_blockVec_isGreatest`,
  `isGreatest_robustResidual_fin_one`, `isMinOn_robustResidual_iff_l1_fin_one`.
- `errata_vec_mul_kronecker_order`, `errata_soc_not_equiv_l1_fin_one`,
  `errata_soc_not_equiv_l1_fin_two`, `errata_indep_frob_ball_not_equiv_fin_two`,
  `errata_joint_frob_ball_not_equiv_fin_two`,
  `errata_indep_frob_ball_not_equiv_forall_lam_fin_two`.

## Source correspondence

- Vectorization, Frobenius-to-$\ell_2$ norm identity, and Kronecker product reduction in the proof
  of Theorem 5 (Eqs. (10)–(11), lines
  333–356): `frobenius_norm_sq_eq_norm_sq_toLp_vec`, `frobenius_norm_eq_norm_toLp_vec`,
  `vec_mul_eq_one_kronecker_mulVec`, `kronecker_one_mulVec_vec_eq`, `robustResidual`,
  `robustResidual_eq_vec`.
- Proposition 4 (`\label{edmd_robust_convex}`, Eq. (7), lines 290–312) to Theorem 5 (Eq. (8) and
  Eq. (9), lines 321–331) Frobenius-regularized upper-bound bridge:
  `robustResidual_le_add`, `bddAbove_robustResidual`, `sSup_robustResidual_le`,
  `iInf_robustResidual_le_iInf_l1_add`, `edmdNoiseBound`,
  `frobenius_norm_mem_edmdUncertaintySet_le`, `edmdUncertaintySet_nonempty`,
  `sSup_edmdRobustResidual_le`, `iInf_edmdRobustResidual_le_iInf_l1_add`.
- El Ghaoui–Lebret second-order-cone worst-case residual derivation and $K = 1$ exact equivalence
  in Theorem 5 (Eqs. (12)–(16), Eq. (16) `\label{worst_res_eqv}`, lines 361–405):
  `elGhaouiLebret_homog_isGreatest_of_nonempty`, `elGhaouiLebret_vector_isGreatest_of_nonempty`,
  `elGhaouiLebret_vector_isGreatest`, `vecI`, `elGhaouiLebret_blockVec_isGreatest`,
  `sSup_elGhaouiLebret_blockVec_eq`, `isGreatest_robustResidual_fin_one`,
  `sSup_robustResidual_fin_one`, `isMinOn_robustResidual_iff_l1_fin_one`.

## Formalization Notes

1. Eqs. (10)–(11) (`\label{opt_2_norm}`, lines 344–356): writes
   $[({\bf G}+\delta{\bf G})\otimes I_K]{\cal K}$ for
   $(({\bf G}+\delta{\bf G}){\bf K})\text{-vec}$, whereas column-stacking vectorization satisfies
   $({\bf M}{\bf K})\text{-vec} = (I_K \otimes {\bf M}){\cal K}$
   (`errata_vec_mul_kronecker_order`).
2. Eqs. (12)–(16) to Eq. (9) (`\label{worst_residual_geq}`, Eq. (16) `\label{worst_res_eqv}` to
`\label{rob_eqv}`, lines
   361–405): minimizing $\|{\bf G}{\bf K}-{\bf A}\|_F + \lambda\sqrt{\|{\bf K}\|_F^2 + K}$ in
   Eq. (16) is not equivalent to minimizing $\|{\bf G}{\bf K}-{\bf A}\|_F + \lambda\|{\bf K}\|_F$
   in Eq. (9) even for $K = 1$ (`errata_soc_not_equiv_l1_fin_one`) or $K = 2$
   (`errata_soc_not_equiv_l1_fin_two`).
3. Theorem 5 (Eq. (8) and Eq. (9), lines 321–331): for $K \ge 2$, minimizing
   Eq. (9) does not coincide with minimizing the Eq. (8) worst-case residual over independent
   Frobenius balls at $\lambda = 11 / 10$ (`errata_indep_frob_ball_not_equiv_fin_two`), over the
   joint Frobenius ball (`errata_joint_frob_ball_not_equiv_fin_two`), or for any regularization
   weight $\lambda > 0$ over the positive-radius compact Frobenius ball
   $\mathcal{U} = \{M : \|M\|_F \le 11 / 10\}$
   (`errata_indep_frob_ball_not_equiv_forall_lam_fin_two`), although exact equivalence holds for
   $K = 1$ over the Frobenius ball (`isMinOn_robustResidual_iff_l1_fin_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05259

open Matrix
open scoped Matrix.Norms.Frobenius Kronecker

/-! ### 1. Vectorization and Kronecker Calculus -/

section VectorizationAndKronecker

private lemma frobenius_norm_sq_eq_sum_norm_sq {α m n : Type*} [SeminormedAddCommGroup α]
    [Fintype m] [Fintype n] (M : Matrix m n α) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- The squared Frobenius norm of a matrix equals the squared Euclidean $\ell_2$ norm of its
column-stacking vectorization. -/
theorem frobenius_norm_sq_eq_norm_sq_toLp_vec {α m n : Type*} [SeminormedAddCommGroup α]
    [Fintype m] [Fintype n] (M : Matrix m n α) :
    ‖M‖ ^ 2 = ‖WithLp.toLp 2 M.vec‖ ^ 2 := by
  have h2 : ‖WithLp.toLp 2 M.vec‖ ^ 2 = ∑ ij : n × m, ‖M.vec ij‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L2,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [frobenius_norm_sq_eq_sum_norm_sq, h2, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The Frobenius norm of a matrix equals the Euclidean $\ell_2$ norm of its column-stacking
vectorization. -/
theorem frobenius_norm_eq_norm_toLp_vec {α m n : Type*} [SeminormedAddCommGroup α]
    [Fintype m] [Fintype n] (M : Matrix m n α) :
    ‖M‖ = ‖WithLp.toLp 2 M.vec‖ :=
  (sq_eq_sq₀ (norm_nonneg M) (norm_nonneg (WithLp.toLp 2 M.vec))).mp
    (frobenius_norm_sq_eq_norm_sq_toLp_vec M)

/-- Vectorization of a left matrix product: `(M * Kmat).vec = (1 ⊗ₖ M) *ᵥ Kmat.vec`. -/
theorem vec_mul_eq_one_kronecker_mulVec {R l m n : Type*} [Semiring R] [Fintype m]
    [Fintype n] [DecidableEq n] (M : Matrix l m R) (Kmat : Matrix m n R) :
    (M * Kmat).vec = ((1 : Matrix n n R) ⊗ₖ M) *ᵥ Kmat.vec :=
  Matrix.vec_mul_eq_mulVec M Kmat

/-- Action of a right-Kronecker-identity matrix `M ⊗ₖ 1` on `Kmat.vec` gives `(Kmat * Mᵀ).vec`. -/
theorem kronecker_one_mulVec_vec_eq {R l m n : Type*} [CommSemiring R] [Fintype m]
    [Fintype n] [DecidableEq m] (M : Matrix l n R) (Kmat : Matrix m n R) :
    (M ⊗ₖ (1 : Matrix m m R)) *ᵥ Kmat.vec = (Kmat * Mᵀ).vec := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul]

/-- Perturbed EDMD Frobenius residual `‖(G + dG) * Kmat - (A + dA)‖`. -/
def robustResidual {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]
    (G : Matrix l m 𝕜) (A : Matrix l n 𝕜) (Kmat : Matrix m n 𝕜) (dG : Matrix l m 𝕜)
    (dA : Matrix l n 𝕜) : ℝ :=
  ‖(G + dG) * Kmat - (A + dA)‖

/-- Definitional expansion of `robustResidual`. -/
theorem robustResidual_def {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] :
    (robustResidual :
      Matrix l m 𝕜 → Matrix l n 𝕜 → Matrix m n 𝕜 → Matrix l m 𝕜 → Matrix l n 𝕜 → ℝ) =
      fun G A Kmat dG dA ↦ ‖(G + dG) * Kmat - (A + dA)‖ := by
  rfl

/-- Evaluation formula for `robustResidual`. -/
@[simp]
theorem robustResidual_apply {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]
    (G : Matrix l m 𝕜) (A : Matrix l n 𝕜) (Kmat : Matrix m n 𝕜) (dG : Matrix l m 𝕜)
    (dA : Matrix l n 𝕜) :
    robustResidual G A Kmat dG dA = ‖(G + dG) * Kmat - (A + dA)‖ := by
  rfl

/-- Vectorized form of `robustResidual` via the corrected Kronecker factor order `1 ⊗ₖ (G + dG)`.
-/
theorem robustResidual_eq_vec {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq n] (G : Matrix l m 𝕜) (A : Matrix l n 𝕜) (Kmat : Matrix m n 𝕜)
    (dG : Matrix l m 𝕜) (dA : Matrix l n 𝕜) :
    robustResidual G A Kmat dG dA =
      ‖WithLp.toLp 2 (((1 : Matrix n n 𝕜) ⊗ₖ (G + dG)) *ᵥ Kmat.vec - (A.vec + dA.vec))‖ := by
  rw [robustResidual_apply, frobenius_norm_eq_norm_toLp_vec, Matrix.vec_sub,
    vec_mul_eq_one_kronecker_mulVec, Matrix.vec_add]

end VectorizationAndKronecker

/-! ### 2. Sound Regularized Upper Bound for General Frobenius-Bounded Uncertainty -/

section RegularizedUpperBound

/-- Pointwise Frobenius-norm triangle and submultiplicative bound for the perturbed residual. -/
theorem robustResidual_le_add {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]
    (G : Matrix l m 𝕜) (A : Matrix l n 𝕜) (Kmat : Matrix m n 𝕜) (dG : Matrix l m 𝕜)
    (dA : Matrix l n 𝕜) :
    robustResidual G A Kmat dG dA ≤ ‖G * Kmat - A‖ + ‖dG‖ * ‖Kmat‖ + ‖dA‖ := by
  rw [robustResidual_apply]
  have hid : (G + dG) * Kmat - (A + dA) = (G * Kmat - A) + (dG * Kmat - dA) := by
    rw [Matrix.add_mul]
    abel
  calc
    ‖(G + dG) * Kmat - (A + dA)‖
        = ‖(G * Kmat - A) + (dG * Kmat - dA)‖ := congrArg norm hid
    _ ≤ ‖G * Kmat - A‖ + ‖dG * Kmat - dA‖ := norm_add_le _ _
    _ ≤ ‖G * Kmat - A‖ + (‖dG * Kmat‖ + ‖dA‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖G * Kmat - A‖ + (‖dG‖ * ‖Kmat‖ + ‖dA‖) := by
          gcongr; exact Matrix.frobenius_norm_mul dG Kmat
    _ = ‖G * Kmat - A‖ + ‖dG‖ * ‖Kmat‖ + ‖dA‖ := by ring

/-- Boundedness from above of the perturbed residual over a Frobenius-bounded uncertainty set. -/
theorem bddAbove_robustResidual {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (G A Kmat : Matrix n n 𝕜) (U : Set (Matrix n n 𝕜)) {lam : ℝ}
    (hU : ∀ M ∈ U, ‖M‖ ≤ lam) :
    BddAbove { robustResidual G A Kmat dG dA | (dG ∈ U) (dA ∈ U) } := by
  refine ⟨‖G * Kmat - A‖ + lam * ‖Kmat‖ + lam, ?_⟩
  rintro r ⟨dG, hdG, dA, hdA, rfl⟩
  exact (robustResidual_le_add G A Kmat dG dA).trans (by
    gcongr
    · exact hU dG hdG
    · exact hU dA hdA)

/-- Sound regularized upper bound on the worst-case perturbed residual over any nonempty
Frobenius-bounded uncertainty set `U`. -/
theorem sSup_robustResidual_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (G A Kmat : Matrix n n 𝕜) (U : Set (Matrix n n 𝕜)) (hU_ne : U.Nonempty) {lam : ℝ}
    (hU : ∀ M ∈ U, ‖M‖ ≤ lam) :
    sSup { robustResidual G A Kmat dG dA | (dG ∈ U) (dA ∈ U) } ≤
      ‖G * Kmat - A‖ + lam * ‖Kmat‖ + lam := by
  obtain ⟨M₀, hM₀⟩ := hU_ne
  refine csSup_le ⟨robustResidual G A Kmat M₀ M₀, M₀, hM₀, M₀, hM₀, rfl⟩ ?_
  rintro r ⟨dG, hdG, dA, hdA, rfl⟩
  exact (robustResidual_le_add G A Kmat dG dA).trans (by
    gcongr
    · exact hU dG hdG
    · exact hU dA hdA)

/-- Infimal regularized surrogate bound: the infimum of the worst-case perturbed residual over `U`
is bounded above by the infimum of the Frobenius-regularized problem plus `lam`. -/
theorem iInf_robustResidual_le_iInf_l1_add {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (G A : Matrix n n 𝕜) (U : Set (Matrix n n 𝕜)) (hU_ne : U.Nonempty) {lam : ℝ}
    (hU : ∀ M ∈ U, ‖M‖ ≤ lam) :
    (⨅ Kmat : Matrix n n 𝕜, sSup { robustResidual G A Kmat dG dA | (dG ∈ U) (dA ∈ U) }) ≤
      (⨅ Kmat : Matrix n n 𝕜, ‖G * Kmat - A‖ + lam * ‖Kmat‖) + lam := by
  obtain ⟨M₀, hM₀⟩ := hU_ne
  have hlam : 0 ≤ lam := (norm_nonneg M₀).trans (hU M₀ hM₀)
  have hBdd : BddBelow (Set.range fun Kmat : Matrix n n 𝕜 ↦ ‖G * Kmat - A‖ + lam * ‖Kmat‖) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Kmat, rfl⟩
    positivity
  refine le_add_of_le_add_right ?_ le_rfl
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun Kmat ↦ ?_
  rw [sub_le_iff_le_add]
  exact (ciInf_le (⟨0, by
    rintro _ ⟨K', rfl⟩
    exact (norm_nonneg _).trans (le_csSup (bddAbove_robustResidual G A K' U hU)
      ⟨M₀, hM₀, M₀, hM₀, rfl⟩)⟩) Kmat).trans (sSup_robustResidual_le G A Kmat U ⟨M₀, hM₀⟩ hU)

/-- Combined first-order linearized Frobenius perturbation bound for the empirical EDMD Gram and
cross-covariance matrices under state-measurement noise radius `Λ`. -/
noncomputable def edmdNoiseBound {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) : ℝ :=
  max ((Λ / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
          ‖fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖)
      ((Λ / (M : ℝ)) * ∑ i : Fin (M - 1),
        ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
          ‖fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)‖)

/-- Definitional formula for `edmdNoiseBound`. -/
theorem edmdNoiseBound_def {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    edmdNoiseBound Ψ x Λ =
      max ((Λ / (M : ℝ)) * ∑ i : Fin (M - 1),
            ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
              ‖fderiv ℝ Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖)
          ((Λ / (M : ℝ)) * ∑ i : Fin (M - 1),
            ‖Ψ (x ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)‖ *
              ‖fderiv ℝ Ψ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩)‖) := by
  rfl

/-- Every matrix in the linearized uncertainty set `edmdUncertaintySet Ψ x Δ` has Frobenius norm
at most `edmdNoiseBound Ψ x Λ` whenever every state perturbation in `Δ` has norm at most `Λ`. -/
theorem frobenius_norm_mem_edmdUncertaintySet_le {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N))
    {Δ : Set (EuclideanSpace ℝ (Fin N))} {Λ : ℝ} (hΔ : ∀ z ∈ Δ, ‖z‖ ≤ Λ)
    (U : Matrix (Fin K) (Fin K) ℝ) (hU : U ∈ edmdUncertaintySet Ψ x Δ) :
    ‖U‖ ≤ edmdNoiseBound Ψ x Λ := by
  rw [edmdNoiseBound_def]
  rw [mem_edmdUncertaintySet_iff] at hU
  rcases hU with ⟨δ, hδ, rfl⟩ | ⟨δ, hδ, rfl⟩
  · exact (frobenius_norm_edmdLinearizedPerturbG_le_of_bound Ψ x δ
      (fun i ↦ hΔ (δ i) (hδ i))).trans (le_max_left _ _)
  · exact (frobenius_norm_edmdLinearizedPerturbA_le_of_bound Ψ x δ
      (fun i ↦ hΔ (δ i) (hδ i))).trans (le_max_right _ _)

/-- Nonemptiness of `edmdUncertaintySet Ψ x Δ` whenever the state-perturbation set `Δ` is
nonempty. -/
theorem edmdUncertaintySet_nonempty {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N))
    {Δ : Set (EuclideanSpace ℝ (Fin N))} (hΔ_ne : Δ.Nonempty) :
    (edmdUncertaintySet Ψ x Δ).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hΔ_ne
  refine ⟨edmdLinearizedPerturbG Ψ x (fun _ ↦ z₀), ?_⟩
  rw [mem_edmdUncertaintySet_iff]
  exact Or.inl ⟨fun _ ↦ z₀, fun _ ↦ hz₀, rfl⟩

/-- Pointwise worst-case residual upper bound over `edmdUncertaintySet Ψ x Δ` in terms of the
unperturbed `edmdResidual` and `edmdNoiseBound Ψ x Λ`. -/
theorem sSup_edmdRobustResidual_le {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (Kmat : Matrix (Fin K) (Fin K) ℝ)
    {Δ : Set (EuclideanSpace ℝ (Fin N))} (hΔ_ne : Δ.Nonempty) {Λ : ℝ}
    (hΔ : ∀ z ∈ Δ, ‖z‖ ≤ Λ) :
    sSup { robustResidual (edmdGram Ψ x) (edmdCross Ψ x) Kmat dG dA |
        (dG ∈ edmdUncertaintySet Ψ x Δ) (dA ∈ edmdUncertaintySet Ψ x Δ) } ≤
      edmdResidual (edmdGram Ψ x) (edmdCross Ψ x) Kmat +
        edmdNoiseBound Ψ x Λ * ‖Kmat‖ + edmdNoiseBound Ψ x Λ := by
  rw [edmdResidual_def]
  exact sSup_robustResidual_le (edmdGram Ψ x) (edmdCross Ψ x) Kmat
    (edmdUncertaintySet Ψ x Δ) (edmdUncertaintySet_nonempty Ψ x hΔ_ne)
    (frobenius_norm_mem_edmdUncertaintySet_le Ψ x hΔ)

/-- Infimal minimax upper bound over `edmdUncertaintySet Ψ x Δ`: the minimax linearized EDMD
residual is bounded above by the infimum of the Frobenius-regularized EDMD objective with weight
`edmdNoiseBound Ψ x Λ` plus `edmdNoiseBound Ψ x Λ`. -/
theorem iInf_edmdRobustResidual_le_iInf_l1_add {N K M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (x : Fin M → EuclideanSpace ℝ (Fin N))
    {Δ : Set (EuclideanSpace ℝ (Fin N))} (hΔ_ne : Δ.Nonempty) {Λ : ℝ}
    (hΔ : ∀ z ∈ Δ, ‖z‖ ≤ Λ) :
    (⨅ Kmat : Matrix (Fin K) (Fin K) ℝ,
      sSup { robustResidual (edmdGram Ψ x) (edmdCross Ψ x) Kmat dG dA |
        (dG ∈ edmdUncertaintySet Ψ x Δ) (dA ∈ edmdUncertaintySet Ψ x Δ) }) ≤
      (⨅ Kmat : Matrix (Fin K) (Fin K) ℝ,
        edmdResidual (edmdGram Ψ x) (edmdCross Ψ x) Kmat +
          edmdNoiseBound Ψ x Λ * ‖Kmat‖) + edmdNoiseBound Ψ x Λ := by
  simp_rw [edmdResidual_def]
  exact iInf_robustResidual_le_iInf_l1_add (edmdGram Ψ x) (edmdCross Ψ x)
    (edmdUncertaintySet Ψ x Δ) (edmdUncertaintySet_nonempty Ψ x hΔ_ne)
    (frobenius_norm_mem_edmdUncertaintySet_le Ψ x hΔ)

end RegularizedUpperBound

/-! ### 3. Exact El Ghaoui–Lebret Second-Order-Cone Minimax Theorems -/

section ElGhaouiLebret

private lemma frobenius_norm_outer_mulVec_sq {m n : Type*} [Fintype m] [Fintype n]
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ‖Matrix.of (fun i j ↦ u i * v j)‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = ∑ i : m, (u i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hv : ‖v‖ ^ 2 = ∑ j : n, (v j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hM : ‖Matrix.of (fun i j ↦ u i * v j)‖ ^ 2 = ∑ i : m, ∑ j : n, (u i * v j) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_sq]
    simp [Real.norm_eq_abs, mul_pow]
  rw [hM, hu, hv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_unit_collinear_of_nonempty {m : Type*} [Fintype m] [Nonempty m]
    (r₀ : EuclideanSpace ℝ m) :
    ∃ u : EuclideanSpace ℝ m, ‖u‖ = 1 ∧ r₀ = ‖r₀‖ • u := by
  classical
  by_cases hr₀ : r₀ = 0
  · obtain ⟨i₀⟩ := ‹Nonempty m›
    refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_, ?_⟩
    · simp
    · simp [hr₀]
  · refine ⟨(‖r₀‖)⁻¹ • r₀, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg r₀)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr₀)]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr₀), one_smul]

/-- Homogeneous matrix-perturbation El Ghaoui–Lebret minimax identity over a nonempty index
type `m`: `max_{‖D‖ ≤ lam} ‖(M₀ + D) v - a‖ = ‖M₀ v - a‖ + lam * ‖v‖`. -/
theorem elGhaouiLebret_homog_isGreatest_of_nonempty {m N : Type*} [Fintype m] [Fintype N]
    [Nonempty m] (M₀ : Matrix m N ℝ) (v : EuclideanSpace ℝ N) (a : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGreatest
      { r : ℝ | ∃ D : Matrix m N ℝ,
        ‖D‖ ≤ lam ∧ r = ‖WithLp.toLp 2 ((M₀ + D) *ᵥ v.ofLp) - a‖ }
      (‖WithLp.toLp 2 (M₀ *ᵥ v.ofLp) - a‖ + lam * ‖v‖) := by
  refine ⟨?_, ?_⟩
  · by_cases hv : v = 0
    · refine ⟨0, by simpa using hlam, ?_⟩
      simp [hv]
    · obtain ⟨u, hu_norm, hu_eq⟩ :=
        exists_unit_collinear_of_nonempty (WithLp.toLp 2 (M₀ *ᵥ v.ofLp) - a)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let D : Matrix m N ℝ := (lam / ‖v‖) • Matrix.of (fun i j ↦ u i * v j)
      have hD_norm : ‖D‖ = lam := by
        refine (sq_eq_sq₀ (norm_nonneg D) hlam).mp ?_
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (div_nonneg hlam hv_pos.le),
          frobenius_norm_outer_mulVec_sq, hu_norm, one_pow, one_mul, div_pow,
          div_mul_cancel₀ _ (pow_ne_zero 2 hv_pos.ne')]
      have hDv : WithLp.toLp 2 (D *ᵥ v.ofLp) = (lam * ‖v‖) • u := by
        ext i
        have hv_sq : ∑ j : N, v j * v j = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [sq]
        calc
          (D *ᵥ v.ofLp) i = ∑ j : N, ((lam / ‖v‖) * (u i * v j)) * v j := by
                simp [D, Matrix.mulVec, dotProduct]
          _ = (lam / ‖v‖) * u i * ∑ j : N, v j * v j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (lam / ‖v‖) * u i * ‖v‖ ^ 2 := by rw [hv_sq]
          _ = (lam * ‖v‖) * u i := by
                field_simp [hv_pos.ne']
      refine ⟨D, hD_norm.le, ?_⟩
      have hsum : WithLp.toLp 2 ((M₀ + D) *ᵥ v.ofLp) - a =
          (‖WithLp.toLp 2 (M₀ *ᵥ v.ofLp) - a‖ + lam * ‖v‖) • u := by
        have hlin : WithLp.toLp 2 ((M₀ + D) *ᵥ v.ofLp) - a =
            (WithLp.toLp 2 (M₀ *ᵥ v.ofLp) - a) + WithLp.toLp 2 (D *ᵥ v.ofLp) := by
          ext i
          simp [Matrix.add_mulVec]
          ring
        rw [hlin, hDv]
        nth_rw 1 [hu_eq]
        rw [← add_smul]
      rw [hsum, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hlam hv_pos.le))]
  · rintro r ⟨D, hD, rfl⟩
    have hlin : WithLp.toLp 2 ((M₀ + D) *ᵥ v.ofLp) - a =
        (WithLp.toLp 2 (M₀ *ᵥ v.ofLp) - a) + WithLp.toLp 2 (D *ᵥ v.ofLp) := by
      ext i
      simp [Matrix.add_mulVec]
      ring
    have hDv_le : ‖WithLp.toLp 2 (D *ᵥ v.ofLp)‖ ≤ lam * ‖v‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam (norm_nonneg v))).mp ?_
      have hcs : ∀ i : m, (∑ j : N, D i j * v j) ^ 2 ≤
          (∑ j : N, (D i j) ^ 2) * (∑ j : N, (v j) ^ 2) := fun i ↦
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ D i j) (fun j ↦ v j)
      have hD_sq : ‖D‖ ^ 2 = ∑ i : m, ∑ j : N, (D i j) ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_norm_sq]
        simp [Real.norm_eq_abs, sq_abs]
      have hv_sq : ‖v‖ ^ 2 = ∑ j : N, (v j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp
      calc
        ‖WithLp.toLp 2 (D *ᵥ v.ofLp)‖ ^ 2 = ∑ i : m, (∑ j : N, D i j * v j) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ i : m, (∑ j : N, (D i j) ^ 2) * (∑ j : N, (v j) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hcs i
        _ = ‖D‖ ^ 2 * ‖v‖ ^ 2 := by rw [← Finset.sum_mul, hD_sq, hv_sq]
        _ ≤ (lam * ‖v‖) ^ 2 := by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg D) hD 2) (sq_nonneg _)
    rw [hlin]
    exact (norm_add_le _ _).trans (by gcongr)

private lemma frobenius_norm_sq_sum_elim {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁]
    [Fintype n₂] (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    ‖Matrix.of (fun i ↦ Sum.elim (A i) (B i))‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq,
    frobenius_norm_sq_eq_sum_norm_sq]
  simp_rw [Matrix.of_apply, Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs]
  simp [Finset.sum_add_distrib]

private lemma frobenius_norm_sq_sum_elim_vec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ‖Matrix.of (fun i ↦ Sum.elim (A i) (fun _ : Unit ↦ b i))‖ ^ 2 = ‖A‖ ^ 2 + ‖b‖ ^ 2 := by
  have hcol : ‖Matrix.of (fun i (_ : Unit) ↦ b i)‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_sq, EuclideanSpace.norm_sq_eq]
    simp
  have hsum := frobenius_norm_sq_sum_elim A (Matrix.of fun i (_ : Unit) ↦ b i)
  have hmat :
      Matrix.of (fun i ↦ Sum.elim (A i) (fun _ : Unit ↦ b i)) =
      Matrix.of (fun i ↦ Sum.elim (A i) ((Matrix.of fun i (_ : Unit) ↦ b i) i)) := by
    ext i (j | ⟨⟩) <;> rfl
  rw [hmat, hsum, hcol]

/-- General vector/column-wise El Ghaoui–Lebret second-order-cone minimax theorem over any
nonempty finite row type `m`. -/
theorem elGhaouiLebret_vector_isGreatest_of_nonempty {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] (G : Matrix m n ℝ) (k : EuclideanSpace ℝ n) (a : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGreatest
      { r : ℝ | ∃ p : Matrix m n ℝ × EuclideanSpace ℝ m,
        ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ lam ^ 2 ∧
        r = ‖WithLp.toLp 2 ((G + p.1) *ᵥ k.ofLp) - (a + p.2)‖ }
      (‖WithLp.toLp 2 (G *ᵥ k.ofLp) - a‖ + lam * Real.sqrt (‖k‖ ^ 2 + 1)) := by
  let M₀ : Matrix m (n ⊕ Unit) ℝ := Matrix.of fun i ↦ Sum.elim (G i) (fun _ ↦ 0)
  let v : EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (Sum.elim k.ofLp (fun _ ↦ (-1 : ℝ)))
  have hv_sq : ‖v‖ ^ 2 = ‖k‖ ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [v, Fintype.sum_sum_type]
  have hv_norm : ‖v‖ = Real.sqrt (‖k‖ ^ 2 + 1) := by
    rw [← hv_sq, Real.sqrt_sq (norm_nonneg v)]
  have hM₀ : M₀ *ᵥ v.ofLp = G *ᵥ k.ofLp := by
    ext i
    simp [M₀, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hHomog := elGhaouiLebret_homog_isGreatest_of_nonempty M₀ v a hlam
  rw [hM₀, hv_norm] at hHomog
  have hset :
      { r : ℝ | ∃ p : Matrix m n ℝ × EuclideanSpace ℝ m,
        ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ lam ^ 2 ∧
        r = ‖WithLp.toLp 2 ((G + p.1) *ᵥ k.ofLp) - (a + p.2)‖ } =
      { r : ℝ | ∃ D : Matrix m (n ⊕ Unit) ℝ,
        ‖D‖ ≤ lam ∧ r = ‖WithLp.toLp 2 ((M₀ + D) *ᵥ v.ofLp) - a‖ } := by
    ext r
    constructor
    · rintro ⟨⟨dG, da⟩, hp, rfl⟩
      let D : Matrix m (n ⊕ Unit) ℝ := Matrix.of fun i ↦ Sum.elim (dG i) (fun _ ↦ da i)
      have hD : ‖D‖ ≤ lam :=
        (sq_le_sq₀ (norm_nonneg D) hlam).mp ((frobenius_norm_sq_sum_elim_vec dG da).symm ▸ hp)
      refine ⟨D, hD, congrArg norm (by
        ext i; simp [M₀, D, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring)⟩
    · rintro ⟨D, hD, rfl⟩
      let dG : Matrix m n ℝ := Matrix.of fun i j ↦ D i (Sum.inl j)
      let da : EuclideanSpace ℝ m := WithLp.toLp 2 fun i ↦ D i (Sum.inr ())
      have hD_eq : D = Matrix.of fun i ↦ Sum.elim (dG i) (fun _ ↦ da i) := by
        ext i (j | ⟨⟩) <;> rfl
      have hD_sq : ‖D‖ ^ 2 = ‖dG‖ ^ 2 + ‖da‖ ^ 2 := by
        nth_rw 1 [hD_eq]; exact frobenius_norm_sq_sum_elim_vec dG da
      have hp : ‖dG‖ ^ 2 + ‖da‖ ^ 2 ≤ lam ^ 2 :=
        hD_sq ▸ (sq_le_sq₀ (norm_nonneg D) hlam).mpr hD
      refine ⟨(dG, da), hp, congrArg norm (by
        ext i; simp [M₀, dG, da, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring)⟩
  rwa [hset]

/-- Vector / column-wise El Ghaoui–Lebret second-order-cone minimax theorem on `Fin m` and
`Fin n` (`0 < m`). -/
theorem elGhaouiLebret_vector_isGreatest {m n : ℕ} (hm : 0 < m)
    (G : Matrix (Fin m) (Fin n) ℝ) (k : EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGreatest
      { r : ℝ | ∃ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ lam ^ 2 ∧
        r = ‖WithLp.toLp 2 ((G + p.1) *ᵥ k.ofLp) - (a + p.2)‖ }
      (‖WithLp.toLp 2 (G *ᵥ k.ofLp) - a‖ + lam * Real.sqrt (‖k‖ ^ 2 + 1)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact elGhaouiLebret_vector_isGreatest_of_nonempty G k a hlam

/-- Column-stacking vectorization of the `K × K` identity matrix as a Euclidean vector. -/
def vecI (K : ℕ) : EuclideanSpace ℝ (Fin K × Fin K) :=
  WithLp.toLp 2 (1 : Matrix (Fin K) (Fin K) ℝ).vec

/-- Definitional equality for `vecI`. -/
theorem vecI_def (K : ℕ) :
    vecI K = WithLp.toLp 2 (1 : Matrix (Fin K) (Fin K) ℝ).vec := by
  rfl

/-- Coordinate evaluation of `vecI K`. -/
@[simp]
theorem vecI_apply (K : ℕ) (ij : Fin K × Fin K) :
    vecI K ij = if ij.2 = ij.1 then 1 else 0 := by
  simp [vecI, Matrix.vec, Matrix.one_apply]

/-- Squared Euclidean norm of `vecI K` equals `K`. -/
theorem norm_sq_vecI (K : ℕ) : ‖vecI K‖ ^ 2 = (K : ℝ) := by
  rw [vecI_def, ← frobenius_norm_eq_norm_toLp_vec, Matrix.frobenius_norm_one, Fintype.card_fin,
    Real.sq_sqrt (Nat.cast_nonneg K)]

/-- Euclidean norm of `vecI K` equals `√K`. -/
@[simp]
theorem norm_vecI (K : ℕ) : ‖vecI K‖ = Real.sqrt (K : ℝ) := by
  rw [vecI_def, ← frobenius_norm_eq_norm_toLp_vec, Matrix.frobenius_norm_one, Fintype.card_fin]

/-- Exact El Ghaoui–Lebret unstructured block-perturbation characterization of the worst-case
residual `‖G * Kmat - A‖ + lam * √(‖Kmat‖² + K)` when `0 < K`. -/
theorem elGhaouiLebret_blockVec_isGreatest {K : ℕ} (hK : 0 < K)
    (G A Kmat : Matrix (Fin K) (Fin K) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGreatest
      { r : ℝ | ∃ dGhat dAhat : Matrix (Fin K × Fin K) (Fin K × Fin K) ℝ,
        ‖dGhat‖ ^ 2 + ‖dAhat‖ ^ 2 ≤ lam ^ 2 ∧
        r = ‖WithLp.toLp 2 (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ G + dGhat) *ᵥ Kmat.vec -
          (A.vec + dAhat *ᵥ (vecI K).ofLp))‖ }
      (‖G * Kmat - A‖ + lam * Real.sqrt (‖Kmat‖ ^ 2 + (K : ℝ))) := by
  have : Nonempty (Fin K × Fin K) := ⟨(⟨0, hK⟩, ⟨0, hK⟩)⟩
  let M₀ : Matrix (Fin K × Fin K) ((Fin K × Fin K) ⊕ (Fin K × Fin K)) ℝ :=
    Matrix.of fun i ↦ Sum.elim (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ G) i) (fun _ ↦ 0)
  let v : EuclideanSpace ℝ ((Fin K × Fin K) ⊕ (Fin K × Fin K)) :=
    WithLp.toLp 2 (Sum.elim Kmat.vec (-(vecI K).ofLp))
  let a : EuclideanSpace ℝ (Fin K × Fin K) := WithLp.toLp 2 A.vec
  have hv_sq : ‖v‖ ^ 2 = ‖Kmat‖ ^ 2 + (K : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_norm_sq_toLp_vec Kmat,
      ← norm_sq_vecI K, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [v, Fintype.sum_sum_type]
  have hv_norm : ‖v‖ = Real.sqrt (‖Kmat‖ ^ 2 + (K : ℝ)) := by
    rw [← hv_sq, Real.sqrt_sq (norm_nonneg v)]
  have hM₀ : WithLp.toLp 2 (M₀ *ᵥ v.ofLp) - a = WithLp.toLp 2 (G * Kmat - A).vec := by
    ext i
    have hmul : (M₀ *ᵥ v.ofLp) i = (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ G) *ᵥ Kmat.vec) i := by
      simp [M₀, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [PiLp.sub_apply, PiLp.toLp_apply, hmul, ← vec_mul_eq_one_kronecker_mulVec G Kmat]
    simp [a]
  have hM₀_norm : ‖WithLp.toLp 2 (M₀ *ᵥ v.ofLp) - a‖ = ‖G * Kmat - A‖ := by
    rw [hM₀, frobenius_norm_eq_norm_toLp_vec]
  have hHomog := elGhaouiLebret_homog_isGreatest_of_nonempty M₀ v a hlam
  rw [hM₀_norm, hv_norm] at hHomog
  have hset :
      { r : ℝ | ∃ dGhat dAhat : Matrix (Fin K × Fin K) (Fin K × Fin K) ℝ,
        ‖dGhat‖ ^ 2 + ‖dAhat‖ ^ 2 ≤ lam ^ 2 ∧
        r = ‖WithLp.toLp 2 (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ G + dGhat) *ᵥ Kmat.vec -
          (A.vec + dAhat *ᵥ (vecI K).ofLp))‖ } =
      { r : ℝ | ∃ D : Matrix (Fin K × Fin K) ((Fin K × Fin K) ⊕ (Fin K × Fin K)) ℝ,
        ‖D‖ ≤ lam ∧ r = ‖WithLp.toLp 2 ((M₀ + D) *ᵥ v.ofLp) - a‖ } := by
    ext r
    constructor
    · rintro ⟨dGhat, dAhat, hnorm, rfl⟩
      let D : Matrix (Fin K × Fin K) ((Fin K × Fin K) ⊕ (Fin K × Fin K)) ℝ :=
        Matrix.of fun i ↦ Sum.elim (dGhat i) (dAhat i)
      have hD : ‖D‖ ≤ lam :=
        (sq_le_sq₀ (norm_nonneg D) hlam).mp
          ((frobenius_norm_sq_sum_elim dGhat dAhat).symm ▸ hnorm)
      refine ⟨D, hD, congrArg norm (by
        ext i; simp [M₀, D, v, a, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring)⟩
    · rintro ⟨D, hD, rfl⟩
      let dGhat : Matrix (Fin K × Fin K) (Fin K × Fin K) ℝ := Matrix.of fun i j ↦ D i (Sum.inl j)
      let dAhat : Matrix (Fin K × Fin K) (Fin K × Fin K) ℝ := Matrix.of fun i j ↦ D i (Sum.inr j)
      have hD_eq : D = Matrix.of fun i ↦ Sum.elim (dGhat i) (dAhat i) := by
        ext i (j | j) <;> rfl
      have hnorm : ‖dGhat‖ ^ 2 + ‖dAhat‖ ^ 2 ≤ lam ^ 2 := by
        rw [← frobenius_norm_sq_sum_elim, ← hD_eq]
        exact (sq_le_sq₀ (norm_nonneg D) hlam).mpr hD
      refine ⟨dGhat, dAhat, hnorm, congrArg norm (by
        ext i
        simp [M₀, dGhat, dAhat, v, a, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring)⟩
  rwa [hset]

/-- Supremum value of the unstructured block-perturbation worst-case residual. -/
theorem sSup_elGhaouiLebret_blockVec_eq {K : ℕ} (hK : 0 < K)
    (G A Kmat : Matrix (Fin K) (Fin K) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    sSup
      { r : ℝ | ∃ dGhat dAhat : Matrix (Fin K × Fin K) (Fin K × Fin K) ℝ,
        ‖dGhat‖ ^ 2 + ‖dAhat‖ ^ 2 ≤ lam ^ 2 ∧
        r = ‖WithLp.toLp 2 (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ G + dGhat) *ᵥ Kmat.vec -
          (A.vec + dAhat *ᵥ (vecI K).ofLp))‖ } =
      ‖G * Kmat - A‖ + lam * Real.sqrt (‖Kmat‖ ^ 2 + (K : ℝ)) :=
  (elGhaouiLebret_blockVec_isGreatest hK G A Kmat hlam).csSup_eq

/-- Exact Frobenius norm of a `1 × 1` real matrix equals `|M 0 0|`. -/
private lemma frobenius_norm_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ = |M 0 0| := by
  have hsq : ‖M‖ ^ 2 = |M 0 0| ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_sq]
    simp [Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg M) (abs_nonneg _)).mp hsq

/-- In dimension `K = 1`, the worst-case perturbed residual over the Frobenius ball `‖M‖ ≤ lam`
attains the exact value `‖G * Kmat - A‖ + lam * ‖Kmat‖ + lam`. -/
theorem isGreatest_robustResidual_fin_one (G A Kmat : Matrix (Fin 1) (Fin 1) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGreatest
      { robustResidual G A Kmat dG dA |
        (dG ∈ { M : Matrix (Fin 1) (Fin 1) ℝ | ‖M‖ ≤ lam })
        (dA ∈ { M : Matrix (Fin 1) (Fin 1) ℝ | ‖M‖ ≤ lam }) }
      (‖G * Kmat - A‖ + lam * ‖Kmat‖ + lam) := by
  refine ⟨?_, ?_⟩
  · let r : ℝ := G 0 0 * Kmat 0 0 - A 0 0
    let s : ℝ := if 0 ≤ r then 1 else -1
    let t : ℝ := if 0 ≤ Kmat 0 0 then 1 else -1
    have hs_abs : |s| = 1 := by by_cases hr : 0 ≤ r <;> simp [s, hr]
    have ht_abs : |t| = 1 := by by_cases hk : 0 ≤ Kmat 0 0 <;> simp [t, hk]
    have hs_mul : s * |r| = r := by
      by_cases hr : 0 ≤ r
      · simp [s, hr, abs_of_nonneg hr]
      · simp [s, hr, abs_of_neg (lt_of_not_ge hr)]
    have ht_mul : t * Kmat 0 0 = |Kmat 0 0| := by
      by_cases hk : 0 ≤ Kmat 0 0
      · simp [t, hk, abs_of_nonneg hk]
      · simp [t, hk, abs_of_neg (lt_of_not_ge hk)]
    let dG : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ lam * s * t
    let dA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -(lam * s)
    have hdG : ‖dG‖ ≤ lam := by
      rw [frobenius_norm_fin_one]; simp [dG, abs_mul, hs_abs, ht_abs, abs_of_nonneg hlam]
    have hdA : ‖dA‖ ≤ lam := by
      rw [frobenius_norm_fin_one]; simp [dA, abs_mul, hs_abs, abs_of_nonneg hlam]
    refine ⟨dG, hdG, dA, hdA, ?_⟩
    rw [robustResidual_apply, frobenius_norm_fin_one, frobenius_norm_fin_one,
      frobenius_norm_fin_one]
    have hentry :
        ((G + dG) * Kmat - (A + dA)) 0 0 = s * (|r| + lam * |Kmat 0 0| + lam) := by
      have h1 : ((G + dG) * Kmat - (A + dA)) 0 0 =
          r + lam * s * (t * Kmat 0 0) + lam * s := by
        simp [r, dG, dA, Matrix.mul_apply]; ring
      rw [h1, ht_mul]
      calc
        r + lam * s * |Kmat 0 0| + lam * s = s * |r| + lam * s * |Kmat 0 0| + lam * s := by
          rw [hs_mul]
        _ = s * (|r| + lam * |Kmat 0 0| + lam) := by ring
    have hgk : |(G * Kmat - A) 0 0| = |r| := by simp [r, Matrix.mul_apply]
    rw [hentry, hgk, abs_mul, hs_abs, one_mul, abs_of_nonneg (by positivity)]
  · rintro y ⟨dG, hdG, dA, hdA, rfl⟩
    exact (robustResidual_le_add G A Kmat dG dA).trans (by gcongr; exacts [hdG, hdA])

/-- Exact supremum value of the worst-case perturbed residual in dimension `K = 1` over the
Frobenius ball `‖M‖ ≤ lam`. -/
theorem sSup_robustResidual_fin_one (G A Kmat : Matrix (Fin 1) (Fin 1) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    sSup { robustResidual G A Kmat dG dA |
      (dG ∈ { M : Matrix (Fin 1) (Fin 1) ℝ | ‖M‖ ≤ lam })
      (dA ∈ { M : Matrix (Fin 1) (Fin 1) ℝ | ‖M‖ ≤ lam }) } =
      ‖G * Kmat - A‖ + lam * ‖Kmat‖ + lam :=
  (isGreatest_robustResidual_fin_one G A Kmat hlam).csSup_eq

/-- Exact minimizer equivalence in dimension `K = 1` over the Frobenius ball `‖M‖ ≤ lam`:
minimizers of the worst-case residual and the regularized objective
`‖G * Kmat - A‖ + lam * ‖Kmat‖` coincide identically on every feasible set `S`. -/
theorem isMinOn_robustResidual_iff_l1_fin_one (G A : Matrix (Fin 1) (Fin 1) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (S : Set (Matrix (Fin 1) (Fin 1) ℝ))
    (K_opt : Matrix (Fin 1) (Fin 1) ℝ) :
    IsMinOn
      (fun Kmat ↦ sSup { robustResidual G A Kmat dG dA |
        (dG ∈ { M : Matrix (Fin 1) (Fin 1) ℝ | ‖M‖ ≤ lam })
        (dA ∈ { M : Matrix (Fin 1) (Fin 1) ℝ | ‖M‖ ≤ lam }) })
      S K_opt ↔
      IsMinOn (fun Kmat ↦ ‖G * Kmat - A‖ + lam * ‖Kmat‖) S K_opt := by
  simp only [isMinOn_iff, sSup_robustResidual_fin_one G A _ hlam, add_le_add_iff_right]

end ElGhaouiLebret

/-! ### 4. Compiled-Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Shared uniqueness lemma for `Kmat = 0` as the global minimizer of
`‖1 * Kmat - 1‖ + lam * ‖Kmat‖` when `1 < lam`. -/
private lemma l1_one_one_unique_min_zero {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 1 < lam) :
    IsMinOn (fun Kmat : Matrix (Fin n) (Fin n) ℝ ↦
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) * Kmat - 1‖ + lam * ‖Kmat‖) Set.univ 0 ∧
    ∀ Kmat : Matrix (Fin n) (Fin n) ℝ,
      IsMinOn (fun Kmat : Matrix (Fin n) (Fin n) ℝ ↦
        ‖(1 : Matrix (Fin n) (Fin n) ℝ) * Kmat - 1‖ + lam * ‖Kmat‖) Set.univ Kmat →
      Kmat = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlow : ∀ Kmat : Matrix (Fin n) (Fin n) ℝ,
      ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + (lam - 1) * ‖Kmat‖ ≤
        ‖(1 : Matrix (Fin n) (Fin n) ℝ) * Kmat - 1‖ + lam * ‖Kmat‖ := fun Kmat ↦ by
    have htri : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ‖Kmat - 1‖ + ‖Kmat‖ := by
      calc
        ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
            = ‖-(Kmat - 1) + Kmat‖ := by congr 1; abel
        _ ≤ ‖-(Kmat - 1)‖ + ‖Kmat‖ := norm_add_le _ _
        _ = ‖Kmat - 1‖ + ‖Kmat‖ := by rw [norm_neg]
    rw [Matrix.one_mul]
    linarith
  have hmin : IsMinOn (fun Kmat : Matrix (Fin n) (Fin n) ℝ ↦
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) * Kmat - 1‖ + lam * ‖Kmat‖) Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro Kmat
    have h0 : ‖(1 : Matrix (Fin n) (Fin n) ℝ) * 0 - 1‖ + lam * ‖(0 : Matrix (Fin n) (Fin n) ℝ)‖ =
        ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by simp
    rw [h0]
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hlam.le) (norm_nonneg Kmat))).trans
      (hlow Kmat)
  refine ⟨hmin, fun Kmat hK ↦ ?_⟩
  have hle : ‖(1 : Matrix (Fin n) (Fin n) ℝ) * Kmat - 1‖ + lam * ‖Kmat‖ ≤
      ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
    have := isMinOn_univ_iff.mp hK 0
    simpa using this
  have hnorm_zero : ‖Kmat‖ = 0 := by
    nlinarith [hlow Kmat, norm_nonneg Kmat]
  exact norm_eq_zero.mp hnorm_zero

private lemma fin_two_frob_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
  rw [Matrix.frobenius_norm_one, Fintype.card_fin]
  norm_num

private lemma fin_two_scaled_one_norm {c : ℝ} (hc : 0 ≤ c) :
    ‖(c / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = c := by
  rw [norm_smul, fin_two_frob_one, Real.norm_of_nonneg (div_nonneg hc (Real.sqrt_nonneg _)),
    div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]

private lemma fin_two_neg_one_add_scaled_norm {c : ℝ} (hc : 0 ≤ c) :
    ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + 0) * 0 -
        (1 + (c / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))‖ =
      Real.sqrt 2 + c := by
  have hid :
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + 0) * 0 -
          (1 + (c / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        -((1 + c / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    simp [add_smul]
  rw [hid, norm_neg, norm_smul, fin_two_frob_one,
    Real.norm_of_nonneg (add_nonneg (by norm_num) (div_nonneg hc (Real.sqrt_nonneg _))),
    add_mul, one_mul, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- Erratum counterexample: `(G ⊗ₖ 1) *ᵥ Kmat.vec ≠ (G * Kmat).vec` in general (correcting the
Kronecker factor order `1 ⊗ₖ G`). -/
theorem errata_vec_mul_kronecker_order :
    ∃ G Kmat : Matrix (Fin 2) (Fin 2) ℝ,
      (G ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ Kmat.vec ≠ (G * Kmat).vec := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
  refine ⟨G, Kmat, ?_⟩
  intro h
  rw [kronecker_one_mulVec_vec_eq] at h
  have h01 := congr_arg (fun v : Fin 2 × Fin 2 → ℝ ↦ v (1, 0)) h
  simp only [Matrix.vec, Matrix.mul_apply, Fin.sum_univ_two, G, Kmat, Matrix.of_apply,
    Matrix.transpose_apply] at h01
  norm_num at h01

/-- Erratum counterexample: even for `K = 1`, `G = 1`, `A = 1`, `lam = 3 / 2`, `0` is the unique
global minimizer of `‖G * Kmat - A‖ + lam * ‖Kmat‖`, yet `Kmat = (3 / 4 : ℝ) • 1` achieves
strictly smaller `‖G * Kmat - A‖ + lam * √(‖Kmat‖² + 1)`. -/
theorem errata_soc_not_equiv_l1_fin_one :
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : ℝ := 3 / 2
    let f : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun Kmat ↦ ‖G * Kmat - A‖ + lam * ‖Kmat‖
    let g : Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun Kmat ↦ ‖G * Kmat - A‖ + lam * Real.sqrt (‖Kmat‖ ^ 2 + 1)
    (IsMinOn f Set.univ 0 ∧ ∀ Kmat, IsMinOn f Set.univ Kmat → Kmat = 0) ∧
      g ((3 / 4 : ℝ) • 1) < g 0 := by
  dsimp only
  refine ⟨l1_one_one_unique_min_zero one_pos (by norm_num), ?_⟩
  have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [Matrix.frobenius_norm_one, Fintype.card_fin]
    norm_num
  have hnorm_k : ‖(3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 3 / 4 := by
    rw [norm_smul, h1, Real.norm_of_nonneg (by norm_num), mul_one]
  have hnorm_sub : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ) * ((3 / 4 : ℝ) • 1) - 1‖ = 1 / 4 := by
    have heq : (1 : Matrix (Fin 1) (Fin 1) ℝ) * ((3 / 4 : ℝ) • 1) - 1 = (-1 / 4 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp; ring
    rw [heq, norm_smul, h1, mul_one, Real.norm_eq_abs]; norm_num
  have hsqrt : Real.sqrt ((3 / 4 : ℝ) ^ 2 + 1) = 5 / 4 := by
    rw [show (3 / 4 : ℝ) ^ 2 + 1 = (5 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [hnorm_sub, hnorm_k, hsqrt, Matrix.mul_zero, zero_sub, norm_neg, norm_zero, h1]
  norm_num

/-- Erratum counterexample: for `K = 2`, `G = 1`, `A = 1`, `lam = 11 / 10`, `0` is the unique
global minimizer of `‖G * Kmat - A‖ + lam * ‖Kmat‖`, yet `Kmat = 1` achieves strictly smaller
`‖G * Kmat - A‖ + lam * √(‖Kmat‖² + 2)`. -/
theorem errata_soc_not_equiv_l1_fin_two :
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : ℝ := 11 / 10
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun Kmat ↦ ‖G * Kmat - A‖ + lam * ‖Kmat‖
    let g : Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun Kmat ↦ ‖G * Kmat - A‖ + lam * Real.sqrt (‖Kmat‖ ^ 2 + 2)
    (IsMinOn f Set.univ 0 ∧ ∀ Kmat, IsMinOn f Set.univ Kmat → Kmat = 0) ∧
      g 1 < g 0 := by
  dsimp only
  refine ⟨l1_one_one_unique_min_zero (by norm_num) (by norm_num), ?_⟩
  have hsqrt4 : Real.sqrt (Real.sqrt 2 ^ 2 + 2) = 2 := by
    rw [Real.sq_sqrt (by norm_num), show (2 : ℝ) + 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt ((0 : ℝ) ^ 2 + 2) = Real.sqrt 2 := by simp
  simp only [Matrix.mul_one, sub_self, norm_zero, zero_add, fin_two_frob_one, hsqrt4, hsqrt2,
    Matrix.mul_zero, zero_sub, norm_neg]
  have hlt : (22 / 10 : ℝ) < (21 / 10 : ℝ) * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

/-- Erratum counterexample: for `K = 2`, `G = 1`, `A = 1`, and the compact independent Frobenius
ball `U = { M | ‖M‖ ≤ 11 / 10 }`, `0` is the unique minimizer of
`‖G * Kmat - A‖ + (11 / 10) * ‖Kmat‖`, yet `Kmat = 1` achieves a strictly smaller worst-case
residual than `Kmat = 0`. -/
theorem errata_indep_frob_ball_not_equiv_fin_two :
    let U : Set (Matrix (Fin 2) (Fin 2) ℝ) := { M | ‖M‖ ≤ (11 / 10 : ℝ) }
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun Kmat ↦ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) * Kmat - 1‖ + (11 / 10 : ℝ) * ‖Kmat‖
    IsCompact U ∧
      (IsMinOn f Set.univ 0 ∧ ∀ Kmat, IsMinOn f Set.univ Kmat → Kmat = 0) ∧
      sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * 1 - (1 + dA)‖ | (dG ∈ U) (dA ∈ U) } <
        sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * 0 - (1 + dA)‖ | (dG ∈ U) (dA ∈ U) } := by
  dsimp only
  let U : Set (Matrix (Fin 2) (Fin 2) ℝ) := { M | ‖M‖ ≤ (11 / 10 : ℝ) }
  have hU_compact : IsCompact U := by
    rw [show U = Metric.closedBall (0 : Matrix (Fin 2) (Fin 2) ℝ) (11 / 10) by
      ext M; simp [U, Metric.mem_closedBall, dist_zero_right]]
    exact isCompact_closedBall 0 (11 / 10)
  have h0U : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ U := by simp [U]; norm_num
  have h1_le :
      sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * 1 - (1 + dA)‖ | (dG ∈ U) (dA ∈ U) } ≤
        (22 / 10 : ℝ) := by
    refine csSup_le ⟨0, 0, h0U, 0, h0U, by simp⟩ ?_
    rintro r ⟨dG, hdG, dA, hdA, rfl⟩
    rw [show ((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * 1 - (1 + dA) = dG - dA by
      rw [Matrix.mul_one]; abel]
    exact (norm_sub_le dG dA).trans (by
      linarith [show ‖dG‖ ≤ 11 / 10 from hdG, show ‖dA‖ ≤ 11 / 10 from hdA])
  let dA₀ : Matrix (Fin 2) (Fin 2) ℝ := ((11 / 10 : ℝ) / Real.sqrt 2) • 1
  have hdA₀ : dA₀ ∈ U := (fin_two_scaled_one_norm (by norm_num)).le
  have hbdd :
      BddAbove { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * 0 - (1 + dA)‖ |
        (dG ∈ U) (dA ∈ U) } := by
    simpa only [← robustResidual_apply] using
      bddAbove_robustResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 U fun M hM ↦ hM
  have h0_ge :
      Real.sqrt 2 + (11 / 10 : ℝ) ≤
        sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * 0 - (1 + dA)‖ | (dG ∈ U) (dA ∈ U) } :=
    (fin_two_neg_one_add_scaled_norm (c := 11 / 10) (by norm_num)) ▸
      le_csSup hbdd ⟨0, h0U, dA₀, hdA₀, rfl⟩
  have hstrict : (22 / 10 : ℝ) < Real.sqrt 2 + (11 / 10 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact ⟨hU_compact, l1_one_one_unique_min_zero (by norm_num) (by norm_num),
    h1_le.trans_lt (hstrict.trans_le h0_ge)⟩

/-- Erratum counterexample: for `K = 2`, `G = 1`, `A = 1`, and the compact joint Frobenius ball
`J = { (dG, dA) | ‖dG‖² + ‖dA‖² ≤ (11 / 10)² }`, `0` is the unique minimizer of
`‖G * Kmat - A‖ + (11 / 10) * ‖Kmat‖`, yet `Kmat = 1` achieves strictly smaller worst-case
residual than `Kmat = 0`. -/
theorem errata_joint_frob_ball_not_equiv_fin_two :
    let J : Set (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) :=
      { p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 }
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun Kmat ↦ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) * Kmat - 1‖ + (11 / 10 : ℝ) * ‖Kmat‖
    IsCompact J ∧
      (IsMinOn f Set.univ 0 ∧ ∀ Kmat, IsMinOn f Set.univ Kmat → Kmat = 0) ∧
      sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + p.1) * 1 - (1 + p.2)‖ | p ∈ J } <
        sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + p.1) * 0 - (1 + p.2)‖ | p ∈ J } := by
  dsimp only
  let J : Set (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) :=
    { p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 }
  have hJ_compact : IsCompact J := by
    have hclosed : IsClosed J :=
      isClosed_Iic.preimage (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2))
    have hsub :
        J ⊆ Metric.closedBall (0 : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)
          (11 / 10) := by
      rintro ⟨dG, dA⟩ hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have hp' : ‖dG‖ ^ 2 + ‖dA‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := hp
      exact max_le
        ((sq_le_sq₀ (norm_nonneg dG) (by norm_num)).mp (by linarith [sq_nonneg ‖dA‖]))
        ((sq_le_sq₀ (norm_nonneg dA) (by norm_num)).mp (by linarith [sq_nonneg ‖dG‖]))
    exact (isCompact_closedBall 0 (11 / 10)).of_isClosed_subset hclosed hsub
  have h0J : ((0, 0) : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ∈ J := by
    simp [J]; norm_num
  have h1_le :
      sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + p.1) * 1 - (1 + p.2)‖ | p ∈ J } ≤
        (11 / 10 : ℝ) * Real.sqrt 2 := by
    refine csSup_le ⟨0, (0, 0), h0J, by simp⟩ ?_
    rintro r ⟨⟨dG, dA⟩, hp, rfl⟩
    rw [show ((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * 1 - (1 + dA) = dG - dA by
      rw [Matrix.mul_one]; abel]
    refine (norm_sub_le dG dA).trans ?_
    refine (sq_le_sq₀ (add_nonneg (norm_nonneg dG) (norm_nonneg dA)) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (‖dG‖ - ‖dA‖), show ‖dG‖ ^ 2 + ‖dA‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 from hp]
  let dA₀ : Matrix (Fin 2) (Fin 2) ℝ := ((11 / 10 : ℝ) / Real.sqrt 2) • 1
  have hp₀ : ((0, dA₀) : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) ∈ J := by
    simp [J, fin_two_scaled_one_norm (c := 11 / 10) (by norm_num), dA₀]
  have hbdd :
      BddAbove { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + p.1) * 0 - (1 + p.2)‖ | p ∈ J } := by
    refine ⟨Real.sqrt 2 + 11 / 10, ?_⟩
    rintro _ ⟨⟨dG, dA⟩, hp, rfl⟩
    simp only [Matrix.mul_zero, zero_sub, norm_neg]
    have hp' : ‖dG‖ ^ 2 + ‖dA‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := hp
    have hdA : ‖dA‖ ≤ 11 / 10 :=
      (sq_le_sq₀ (norm_nonneg dA) (by norm_num)).mp (by linarith [sq_nonneg ‖dG‖])
    exact (norm_add_le 1 dA).trans (by linarith [fin_two_frob_one])
  have h0_ge :
      Real.sqrt 2 + (11 / 10 : ℝ) ≤
        sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + p.1) * 0 - (1 + p.2)‖ | p ∈ J } :=
    (fin_two_neg_one_add_scaled_norm (c := 11 / 10) (by norm_num)) ▸
      le_csSup hbdd ⟨(0, dA₀), hp₀, rfl⟩
  have hstrict : (11 / 10 : ℝ) * Real.sqrt 2 < Real.sqrt 2 + (11 / 10 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact ⟨hJ_compact, l1_one_one_unique_min_zero (by norm_num) (by norm_num),
    h1_le.trans_lt (hstrict.trans_le h0_ge)⟩

private lemma fin_two_e00_smul_norm (c : ℝ) :
    ‖Matrix.of ![![c, (0 : ℝ)], ![0, 0]]‖ = |c| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c)).mp ?_
  rw [frobenius_norm_sq_eq_sum_norm_sq, Fin.sum_univ_two]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

/-- Erratum counterexample for arbitrary regularization weight `lam > 0`: over `Fin 2` with
`G = 1` and the compact positive-radius Frobenius ball `U = { M | ‖M‖ ≤ 11 / 10 }`, for every
`lam > 0` there exist `A K_l1 K_rob : Matrix (Fin 2) (Fin 2) ℝ` such that `K_l1` globally
minimizes `‖G * Kmat - A‖ + lam * ‖Kmat‖` yet `K_rob` achieves a strictly smaller worst-case
residual over `U × U` than `K_l1` (so `K_l1` does not minimize the worst-case residual). -/
theorem errata_indep_frob_ball_not_equiv_forall_lam_fin_two :
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Set (Matrix (Fin 2) (Fin 2) ℝ) := { M | ‖M‖ ≤ (11 / 10 : ℝ) }
    IsCompact U ∧ (0 : ℝ) < 11 / 10 ∧
      ∀ lam : ℝ, 0 < lam →
        ∃ A K_l1 K_rob : Matrix (Fin 2) (Fin 2) ℝ,
          IsMinOn (fun Kmat ↦ ‖G * Kmat - A‖ + lam * ‖Kmat‖) Set.univ K_l1 ∧
          sSup { ‖(G + dG) * K_rob - (A + dA)‖ | (dG ∈ U) (dA ∈ U) } <
            sSup { ‖(G + dG) * K_l1 - (A + dA)‖ | (dG ∈ U) (dA ∈ U) } ∧
          ¬ IsMinOn (fun Kmat ↦ sSup { ‖(G + dG) * Kmat - (A + dA)‖ | (dG ∈ U) (dA ∈ U) })
              Set.univ K_l1 := by
  dsimp only
  let U : Set (Matrix (Fin 2) (Fin 2) ℝ) := { M | ‖M‖ ≤ (11 / 10 : ℝ) }
  refine ⟨errata_indep_frob_ball_not_equiv_fin_two.1, by norm_num, fun lam hlam_pos ↦ ?_⟩
  by_cases hlam : 1 < lam
  · have hlt := errata_indep_frob_ball_not_equiv_fin_two.2.2
    exact ⟨1, 0, 1, (l1_one_one_unique_min_zero (by norm_num) hlam).1, hlt,
      fun hmin ↦ (hlt.trans_le (isMinOn_univ_iff.mp hmin 1)).false⟩
  · push Not at hlam
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    have hA_norm : ‖A‖ = 1 := by simpa [A] using fin_two_e00_smul_norm 1
    have hmin_A : IsMinOn (fun Kmat : Matrix (Fin 2) (Fin 2) ℝ ↦
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) * Kmat - A‖ + lam * ‖Kmat‖) Set.univ A := by
      rw [isMinOn_univ_iff]; intro Kmat
      have htri : (1 : ℝ) ≤ ‖Kmat‖ + ‖Kmat - A‖ := by
        simpa only [sub_sub_cancel, hA_norm] using norm_sub_le Kmat (Kmat - A)
      simp only [Matrix.one_mul, sub_self, norm_zero, zero_add, hA_norm, mul_one]
      nlinarith [norm_nonneg (Kmat - A)]
    have h0U : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ U := by simp [U]; norm_num
    have h0_le :
        sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * 0 - (A + dA)‖ | (dG ∈ U) (dA ∈ U) } ≤
          (21 / 10 : ℝ) := by
      refine csSup_le ⟨‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + 0) * 0 - (A + 0)‖,
        0, h0U, 0, h0U, rfl⟩ fun _ ⟨_, _, dA, hdA, hr⟩ ↦ hr ▸ ?_
      simp only [Matrix.mul_zero, zero_sub, norm_neg]
      exact (norm_add_le A dA).trans (by linarith [hA_norm, show ‖dA‖ ≤ 11 / 10 from hdA])
    let dG₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![11 / 10, 0], ![0, 0]]
    let dA₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-(11 / 10), 0], ![0, 0]]
    have hdG₀ : dG₀ ∈ U := by rw [Set.mem_ofPred_eq, fin_two_e00_smul_norm]; norm_num
    have hdA₀ : dA₀ ∈ U := by rw [Set.mem_ofPred_eq, fin_two_e00_smul_norm]; norm_num
    have hbdd : BddAbove { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * A - (A + dA)‖ |
        (dG ∈ U) (dA ∈ U) } := by
      simpa only [← robustResidual_apply] using
        bddAbove_robustResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) A A U fun M hM ↦ hM
    have hprod_norm : ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG₀) * A - (A + dA₀)‖ = 22 / 10 := by
      have hprod : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG₀) * A - (A + dA₀) =
          Matrix.of ![![(22 / 10 : ℝ), 0], ![0, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [A, dG₀, dA₀, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
            Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one]; norm_num)
      rw [hprod, fin_two_e00_smul_norm]; norm_num
    have hlt :
        sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * 0 - (A + dA)‖ | (dG ∈ U) (dA ∈ U) } <
          sSup { ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) + dG) * A - (A + dA)‖ | (dG ∈ U) (dA ∈ U) } :=
      h0_le.trans_lt ((by norm_num : (21 / 10 : ℝ) < 22 / 10).trans_le
        (hprod_norm ▸ le_csSup hbdd ⟨dG₀, hdG₀, dA₀, hdA₀, rfl⟩))
    exact ⟨A, A, 0, hmin_A, hlt, fun hmin ↦ (hlt.trans_le (isMinOn_univ_iff.mp hmin 0)).false⟩

end ErrataCounterexamples

end Papers.arxiv_2212_05259
