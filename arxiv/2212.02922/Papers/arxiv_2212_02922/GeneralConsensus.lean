module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Sevim and Leyla Goren-Sumer, "Consensus of Double Integrator Multiagent Systems under
Nonuniform Sampling and Changing Topology", arXiv:2212.02922 (2022-12-06),
https://arxiv.org/abs/2212.02922. Original paper copyright © 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_02922.DisagreementReduction
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.LinearAlgebra.Matrix.Rank
import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.ODE.RouthHurwitz
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Schur Triangularization Perturbation Bound and Fixed-Topology Consensus

This module formalizes the Schur triangularization diagonal-scaling block Gershgorin bound and
Theorem 3 (, `problem.tex`,
lines 88–122) of Ufuk Sevim and Leyla Goren-Sumer, *Consensus of Double Integrator Multiagent
Systems under Nonuniform Sampling and Changing Topology* (`arXiv:2212.02922v1`), proved under
standard Lean axioms.

## Main declarations

- `exists_schur_kronecker_opNorm_le`: Schur triangularization + diagonal scaling + block Gershgorin
  perturbation bound (`problem.tex`, lines 97–110).
- `solvesAsymptoticConsensus_of_spanningTree_fixed`: **Theorem 3** (,
  `problem.tex`, lines 112–122, repaired with linear-in-`h` contraction rate), proving asymptotic
  consensus on any fixed simple weighted digraph with a directed spanning tree under nonuniform
  sampling.
- `thm_main_general_counterexample`: counterexample showing that pointwise strict contraction `< 1`
  across `h ∈ (0, \bar{h})` in Theorem 3 (`problem.tex`, lines 112–122) is insufficient for
  asymptotic consensus under nonuniform sampling.
- `solvesAsymptoticConsensus_of_spanningTree_fixed_witness`: unconditional positive non-vacuity
  witness instantiating `solvesAsymptoticConsensus_of_spanningTree_fixed` on the strictly directed
  3-agent graph `directedPath3` with a genuinely nonuniform sampling sequence.

## Source correspondence

- `problem.tex` (`arXiv:2212.02922v1`), Section 3, lines 88–122:
  - Schur triangularization diagonal-scaling block Gershgorin bound (lines 88–110):
    `exists_schur_kronecker_opNorm_le`.
  - Theorem 3 (, lines 112–122):
    `solvesAsymptoticConsensus_of_spanningTree_fixed`, `thm_main_general_counterexample`, and
    `solvesAsymptoticConsensus_of_spanningTree_fixed_witness`.

## Formalization Notes

- In `problem.tex` (`arXiv:2212.02922v1`), Section 3, Theorem 3
  (, lines 112–122) states that for a stabilizable pair `(A, B)` and a
  fixed topology graph having a directed spanning tree, the distributed feedback law solves the
  consensus problem asymptotically whenever there exists an invertible matrix `T ∈ ℝ^{n × n}` with
  `\bar{\sigma}(T⁻¹ S(h, λ_i) T) < 1` for every `h ∈ (0, \bar{h})` and every nonzero Laplacian
  eigenvalue `λ_i`. Because `S(0, λ) = I_n` and `S(h, λ) → I_n` as `h → 0⁺`, pointwise strict
  contraction `< 1` across `h ∈ (0, \bar{h})` does not bound the contraction factor uniformly away
  from `1` or linearly in `h`: on the balanced 2-agent graph
  `W = Matrix.of ![![0, 1 / 2], ![1 / 2, 0]]` (whose unique nonzero Laplacian eigenvalue is `1`),
  with `A = 10 J`, `B = I₂` (rank `2`, stabilizable), `K = 9 J`, `T = I₂`, `\bar{h} = 1 / 5`, and
  nonuniform steps `h_k = 1 / (10 (k + 1))`, we have `‖T⁻¹ (F(h) - λ G(h) K) T‖ < 1` for all
  `h ∈ (0, 1 / 5)` and all nonzero `λ ∈ σ(L)`, yet consensus fails
  (`thm_main_general_counterexample`). Requiring a linear-in-`h` contraction rate
  `‖T⁻¹ (F(h) - λ G(h) K) T‖ ≤ 1 - c h` (`c > 0`, as established in Section 4) restores
  asymptotic consensus (`solvesAsymptoticConsensus_of_spanningTree_fixed`).
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Kronecker Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2212_02922

section GeneralTopologyConsensus

private theorem kronecker_reindex_mul {R : Type*} [CommSemiring R] {r n : ℕ}
    (A₁ C₁ : Matrix (Fin r) (Fin r) R) (B₁ D₁ : Matrix (Fin n) (Fin n) R) :
    ((A₁ ⊗ₖ B₁).reindex finProdFinEquiv finProdFinEquiv) *
        ((C₁ ⊗ₖ D₁).reindex finProdFinEquiv finProdFinEquiv) =
      ((A₁ * C₁) ⊗ₖ (B₁ * D₁)).reindex finProdFinEquiv finProdFinEquiv := by
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [Matrix.mul_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    kroneckerMap_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by simp only [Equiv.symm_apply_apply]; ring

private theorem kronecker_reindex_one {R : Type*} [CommSemiring R] {r n : ℕ} :
    (((1 : Matrix (Fin r) (Fin r) R) ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)).reindex
      finProdFinEquiv finProdFinEquiv) = 1 := by
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp [Matrix.one_apply, Prod.ext_iff]

private theorem kronecker_reindex_sub {R : Type*} [CommRing R] {r n : ℕ}
    (A₁ C₁ : Matrix (Fin r) (Fin r) R) (B₁ D₁ : Matrix (Fin n) (Fin n) R) :
    ((A₁ ⊗ₖ B₁ - C₁ ⊗ₖ D₁).reindex finProdFinEquiv finProdFinEquiv) =
      ((A₁ ⊗ₖ B₁).reindex finProdFinEquiv finProdFinEquiv) -
        ((C₁ ⊗ₖ D₁).reindex finProdFinEquiv finProdFinEquiv) := rfl

private theorem isUnit_det_map_ofReal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) :
    IsUnit (T.map Complex.ofReal).det := by
  have hmap : (T.map Complex.ofReal).det = algebraMap ℝ ℂ T.det :=
    ((algebraMap ℝ ℂ).map_det T).symm
  rw [hmap]; exact hT.map (algebraMap ℝ ℂ)

private theorem inv_map_ofReal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) :
    (T.map Complex.ofReal)⁻¹ = T⁻¹.map Complex.ofReal := by
  refine Matrix.inv_eq_right_inv ?_
  have h1 : T.map Complex.ofReal * T⁻¹.map Complex.ofReal = (T * T⁻¹).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1, Matrix.mul_nonsing_inv T hT, hone]

private theorem kronecker_conj_sub_eq {r n : ℕ}
    {P : Matrix (Fin r) (Fin r) ℂ} (hP : IsUnit P.det)
    (TR : Matrix (Fin r) (Fin r) ℂ) (Fℂ GKℂ : Matrix (Fin n) (Fin n) ℂ) :
    (P⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (1 ⊗ₖ Fℂ - TR ⊗ₖ GKℂ) * (P ⊗ₖ 1) =
      1 ⊗ₖ Fℂ - (P⁻¹ * TR * P) ⊗ₖ GKℂ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.nonsing_inv_mul P hP, Matrix.mul_one GKℂ]

/-- **Schur triangularization + diagonal scaling + block Gershgorin bound** (`problem.tex`
lines 97–110): for any real square matrix `Lbar : Matrix (Fin r) (Fin r) ℝ` (`[NeZero r]`) and
any `δ > 0`, there exist an invertible complex matrix `P : Matrix (Fin r) (Fin r) ℂ` and roots
`lam : Fin r → ℂ` of `Lbar.charpoly` such that for all `F_hat GK_hat : Matrix (Fin n) (Fin n) ℝ`,
`‖((P⁻¹ ⊗ₖ 1) * (1 ⊗ₖ F_hat - Lbar ⊗ₖ GK_hat) * (P ⊗ₖ 1)).reindex ...‖`
is at most `max_i ‖F_hat - lam_i GK_hat‖ + δ ‖GK_hat‖`. -/
theorem exists_schur_kronecker_opNorm_le {r n : ℕ} [NeZero r]
    (Lbar : Matrix (Fin r) (Fin r) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : Matrix (Fin r) (Fin r) ℂ) (lam : Fin r → ℂ),
      IsUnit P.det ∧
      (∀ i : Fin r, Polynomial.aeval (lam i) Lbar.charpoly = 0) ∧
      ∀ (F_hat GK_hat : Matrix (Fin n) (Fin n) ℝ),
        ‖((P⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
            (1 ⊗ₖ F_hat.map Complex.ofReal -
              Lbar.map Complex.ofReal ⊗ₖ GK_hat.map Complex.ofReal) *
            (P ⊗ₖ 1)).reindex finProdFinEquiv finProdFinEquiv‖ ≤
          (Finset.univ.sup' Finset.univ_nonempty fun i : Fin r ↦
            ‖F_hat.map Complex.ofReal - lam i • GK_hat.map Complex.ofReal‖) + δ * ‖GK_hat‖ := by
  let Lbarℂ : Matrix (Fin r) (Fin r) ℂ := Lbar.map Complex.ofReal
  obtain ⟨U, hU, hR⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular Lbarℂ
  let R : Matrix (Fin r) (Fin r) ℂ := star (U : Matrix (Fin r) (Fin r) ℂ) * Lbarℂ * U
  let C_R : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty fun i : Fin r ↦
    max (∑ j : Fin r, ‖R i j‖) (∑ j : Fin r, ‖R j i‖)
  have hCR_pos : 0 < C_R := by
    have h0 : (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin r ↦
        max (∑ j : Fin r, ‖R i j‖) (∑ j : Fin r, ‖R j i‖) :=
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
        ((le_max_left _ _).trans
          (Finset.le_sup' (fun i : Fin r ↦ max (∑ j : Fin r, ‖R i j‖) (∑ j : Fin r, ‖R j i‖))
            (Finset.mem_univ (0 : Fin r))))
    linarith
  let ε : ℝ := min 1 (δ / C_R)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ hCR_pos)
  have hε_le_one : ε ≤ 1 := min_le_left 1 (δ / C_R)
  have hε_CR : ε * C_R ≤ δ := (le_div_iff₀ hCR_pos).mp (min_le_right 1 (δ / C_R))
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i : Fin r ↦ ((ε ^ (i : ℕ) : ℝ) : ℂ)
  let Dinv : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.diagonal fun i : Fin r ↦ (((ε ^ (i : ℕ))⁻¹ : ℝ) : ℂ)
  have hD_mul : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      norm_cast; exact mul_inv_cancel₀ (pow_ne_zero _ hε_pos.ne')
    · simp [D, Dinv, hij]
  let P : Matrix (Fin r) (Fin r) ℂ := (U : Matrix (Fin r) (Fin r) ℂ) * D
  have hP_det : IsUnit P.det := by
    rw [Matrix.det_mul]
    exact (Matrix.UnitaryGroup.det_isUnit ⟨U, hU⟩).mul
      (Matrix.isUnit_det_of_right_inverse hD_mul)
  have hP_inv : P⁻¹ = Dinv * star (U : Matrix (Fin r) (Fin r) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    calc ((U : Matrix (Fin r) (Fin r) ℂ) * D) * (Dinv * star (U : Matrix (Fin r) (Fin r) ℂ))
        = (U : Matrix (Fin r) (Fin r) ℂ) * (D * Dinv) * star (U : Matrix (Fin r) (Fin r) ℂ) := by
          simp [Matrix.mul_assoc]
      _ = (U : Matrix (Fin r) (Fin r) ℂ) * star (U : Matrix (Fin r) (Fin r) ℂ) := by
          rw [hD_mul, Matrix.mul_one]
      _ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let TR : Matrix (Fin r) (Fin r) ℂ := P⁻¹ * Lbarℂ * P
  have hTR_apply : ∀ i j : Fin r,
      TR i j = ((ε ^ (j : ℕ) / ε ^ (i : ℕ) : ℝ) : ℂ) * R i j := fun i j ↦ by
    have hTR_eq : TR = Dinv * R * D := by
      dsimp [TR, R, P]; rw [hP_inv]; simp only [Matrix.mul_assoc]
    rw [hTR_eq]
    simp only [Dinv, D, Matrix.diagonal_mul, Matrix.mul_diagonal,
      div_eq_inv_mul, Complex.ofReal_mul]
    ring
  have hTR_diag : ∀ i : Fin r, TR i i = R i i := fun i ↦ by
    rw [hTR_apply, div_self (pow_ne_zero _ hε_pos.ne'), Complex.ofReal_one, one_mul]
  have hTR_le : ∀ i j : Fin r, i ≠ j → ‖TR i j‖ ≤ ε * ‖R i j‖ := fun i j hij ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · rw [hTR_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hpow : ε ^ (j : ℕ) / ε ^ (i : ℕ) ≤ ε := by
        have hsub : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
        rw [hsub, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hε_pos.ne')]
        exact (pow_le_pow_of_le_one hε_pos.le hε_le_one (by omega)).trans_eq (pow_one ε)
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    · rw [hTR_apply]
      dsimp [R]
      rw [hR (show j < i from hgt), mul_zero, norm_zero, mul_zero]
  refine ⟨P, fun i ↦ R i i, hP_det, fun i ↦ ?_, fun F_hat GK_hat ↦ ?_⟩
  · have hroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hR
    have hmem : R i i ∈ Lbarℂ.charpoly.roots := by
      rw [hroots]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hmap : Lbarℂ.charpoly = Lbar.charpoly.map (algebraMap ℝ ℂ) :=
      Matrix.charpoly_map Lbar (algebraMap ℝ ℂ)
    rw [hmap] at hmem
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact Polynomial.isRoot_of_mem_roots hmem
  · let Fℂ : Matrix (Fin n) (Fin n) ℂ := F_hat.map Complex.ofReal
    let GKℂ : Matrix (Fin n) (Fin n) ℂ := GK_hat.map Complex.ofReal
    let M_blk : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ := 1 ⊗ₖ Fℂ - TR ⊗ₖ GKℂ
    have hconj :
        (P⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (1 ⊗ₖ Fℂ - Lbarℂ ⊗ₖ GKℂ) * (P ⊗ₖ 1) =
          M_blk := kronecker_conj_sub_eq hP_det Lbarℂ Fℂ GKℂ
    rw [hconj, l2_opNorm_reindex_equiv]
    refine (l2_opNorm_block_le M_blk).trans ?_
    rw [Finset.sup'_le_iff]
    intro i _
    have hdiag_blk : blockEntry M_blk i i = Fℂ - R i i • GKℂ := by
      ext a b; simp [M_blk, blockEntry_apply, hTR_diag i]
    have hoff_row : ∀ j : Fin r, i ≠ j → blockEntry M_blk i j = -(TR i j • GKℂ) := by
      intro j hij; ext a b; simp [M_blk, blockEntry_apply, Matrix.one_apply_ne hij]
    have hoff_col : ∀ j : Fin r, j ≠ i → blockEntry M_blk j i = -(TR j i • GKℂ) := by
      intro j hij; ext a b; simp [M_blk, blockEntry_apply, Matrix.one_apply_ne hij]
    have hsup_i : ‖Fℂ - R i i • GKℂ‖ ≤
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin r ↦ ‖Fℂ - R j j • GKℂ‖ :=
      Finset.le_sup' (fun j : Fin r ↦ ‖Fℂ - R j j • GKℂ‖) (Finset.mem_univ i)
    have hGK_norm : ‖GKℂ‖ ≤ ‖GK_hat‖ := l2_opNorm_map_ofReal_le GK_hat
    have hδ_mul : ε * C_R * ‖GK_hat‖ ≤ δ * ‖GK_hat‖ :=
      mul_le_mul_of_nonneg_right hε_CR (norm_nonneg _)
    have hsum_bound : ∀ (f : Fin r → ℂ) (g : Fin r → ℂ),
        (∀ j, j ≠ i → ‖f j‖ ≤ ε * ‖g j‖) →
        (∑ j : Fin r, ‖g j‖) ≤ C_R →
        ∑ j ∈ Finset.univ.erase i, ‖-(f j • GKℂ)‖ ≤ ε * C_R * ‖GK_hat‖ := by
      intro f g hfg hgCR
      calc ∑ j ∈ Finset.univ.erase i, ‖-(f j • GKℂ)‖
          ≤ ∑ j ∈ Finset.univ.erase i, (ε * ‖g j‖) * ‖GK_hat‖ := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [norm_neg, norm_smul]
            exact mul_le_mul (hfg j (Finset.mem_erase.mp hj).1) hGK_norm
              (norm_nonneg _) (by positivity)
        _ ≤ (ε * C_R) * ‖GK_hat‖ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε_pos.le)
              (norm_nonneg _)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ ↦ norm_nonneg _).trans hgCR
    have hCR_i : max (∑ j : Fin r, ‖R i j‖) (∑ j : Fin r, ‖R j i‖) ≤ C_R := by
      dsimp [C_R]
      linarith [Finset.le_sup'
        (fun k : Fin r ↦ max (∑ j : Fin r, ‖R k j‖) (∑ j : Fin r, ‖R j k‖)) (Finset.mem_univ i)]
    have hrow : ∑ j : Fin r, ‖blockEntry M_blk i j‖ ≤
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin r ↦ ‖Fℂ - R j j • GKℂ‖) +
          δ * ‖GK_hat‖ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag_blk]
      have heq_sum : (∑ j ∈ Finset.univ.erase i, ‖blockEntry M_blk i j‖) =
          ∑ j ∈ Finset.univ.erase i, ‖-(TR i j • GKℂ)‖ :=
        Finset.sum_congr rfl fun j hj ↦ congrArg norm
          (hoff_row j (Finset.mem_erase.mp hj).1.symm)
      have herase : ∑ j ∈ Finset.univ.erase i, ‖blockEntry M_blk i j‖ ≤ ε * C_R * ‖GK_hat‖ := by
        rw [heq_sum]
        exact hsum_bound (fun j ↦ TR i j) (fun j ↦ R i j) (fun j hj ↦ hTR_le i j hj.symm)
          ((le_max_left _ _).trans hCR_i)
      linarith
    have hcol : ∑ j : Fin r, ‖blockEntry M_blk j i‖ ≤
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin r ↦ ‖Fℂ - R j j • GKℂ‖) +
          δ * ‖GK_hat‖ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag_blk]
      have heq_sum : (∑ j ∈ Finset.univ.erase i, ‖blockEntry M_blk j i‖) =
          ∑ j ∈ Finset.univ.erase i, ‖-(TR j i • GKℂ)‖ :=
        Finset.sum_congr rfl fun j hj ↦ congrArg norm
          (hoff_col j (Finset.mem_erase.mp hj).1)
      have herase : ∑ j ∈ Finset.univ.erase i, ‖blockEntry M_blk j i‖ ≤ ε * C_R * ‖GK_hat‖ := by
        rw [heq_sum]
        exact hsum_bound (fun j ↦ TR j i) (fun j ↦ R j i) (fun j hj ↦ hTR_le j i hj)
          ((le_max_right _ _).trans hCR_i)
      linarith
    exact max_le hrow hcol

private def elementaryDisagreementMatrix (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦ if j = 0 ∨ i = j then 1 else 0

private def elementaryDisagreementMatrixInv (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i ≠ 0 ∧ j = 0 then -1 else if i = j then 1 else 0

private theorem isUnit_det_elementaryDisagreementMatrix (r : ℕ) :
    IsUnit (elementaryDisagreementMatrix r).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := elementaryDisagreementMatrixInv r) ?_
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [elementaryDisagreementMatrix, elementaryDisagreementMatrixInv, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.succ_ne_zero, ne_comm]
  · simp [elementaryDisagreementMatrix, elementaryDisagreementMatrixInv, Matrix.mul_apply,
      Fin.succ_ne_zero, ne_comm]
  · simp [elementaryDisagreementMatrix, elementaryDisagreementMatrixInv, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.succ_ne_zero]
  · rename_i a b
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    by_cases hab : a = b
    · subst hab
      simp [elementaryDisagreementMatrix, elementaryDisagreementMatrixInv, Fin.succ_inj,
        Fin.succ_ne_zero, ne_comm]
    · simp [elementaryDisagreementMatrix, elementaryDisagreementMatrixInv, Fin.succ_inj,
        Fin.succ_ne_zero, ne_comm, hab]

private theorem charpoly_outLaplacian_eq_X_mul_reducedLaplacian {r : ℕ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det) (hM0 : ∀ i, M i 0 = 1)
    (W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    W.outLaplacian.charpoly = Polynomial.X * (reducedLaplacian M W).charpoly := by
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := M⁻¹ * W.outLaplacian * M
  have hB_char : B.charpoly = W.outLaplacian.charpoly := by
    dsimp [B]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.one_mul]
  have hB_col0 : ∀ i : Fin (r + 1), B i 0 = 0 := fun i ↦ by
    dsimp [B]; rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hL1 : (W.outLaplacian * M) j 0 = 0 := by
      simpa [Matrix.mul_apply, mulVec, dotProduct, hM0] using
        congrFun (W.outLaplacian_mulVec_const 1) j
    rw [hL1, mul_zero]
  rw [← hB_char, Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have htail : ∑ i : Fin r, (-1 : ℝ[X]) ^ (i.succ : ℕ) * B.charmatrix i.succ 0 *
      (B.charmatrix.submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [Matrix.charmatrix_apply_ne B i.succ 0 (Fin.succ_ne_zero i), hB_col0 i.succ,
        map_zero, neg_zero, mul_zero, zero_mul]
  rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, Matrix.charmatrix_apply_eq,
    hB_col0 0, map_zero, sub_zero, Fin.succAbove_zero]
  have hsub : B.charmatrix.submatrix Fin.succ Fin.succ = (reducedLaplacian M W).charmatrix := by
    ext i j; by_cases hij : i = j <;> simp [B, reducedLaplacian_apply, hij, Fin.succ_inj]
  rw [hsub, ← Matrix.charpoly]

private theorem root_reducedLaplacian_ne_zero_and_mem_spectrum {r : ℕ}
    {W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hW : IsSimpleWeightedGraph W)
    (htree : HasDirectedSpanningTree W)
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hM : IsUnit M.det) (hM0 : ∀ i, M i 0 = 1)
    {lam : ℂ} (hlam : Polynomial.aeval lam (reducedLaplacian M W).charpoly = 0) :
    lam ≠ 0 ∧ lam ∈ spectrum ℂ (W.outLaplacian.map Complex.ofReal) := by
  let Lℂ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := W.outLaplacian.map Complex.ofReal
  let Lbarℂ : Matrix (Fin r) (Fin r) ℂ := (reducedLaplacian M W).map Complex.ofReal
  have hbarmap : Lbarℂ.charpoly = (reducedLaplacian M W).charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map (reducedLaplacian M W) (algebraMap ℝ ℂ)
  have hchar : Lℂ.charpoly = Polynomial.X * Lbarℂ.charpoly := by
    have hmap : Lℂ.charpoly = W.outLaplacian.charpoly.map (algebraMap ℝ ℂ) :=
      Matrix.charpoly_map W.outLaplacian (algebraMap ℝ ℂ)
    rw [hmap, hbarmap, charpoly_outLaplacian_eq_X_mul_reducedLaplacian hM hM0 W,
      Polynomial.map_mul, Polynomial.map_X]
  have hroot_bar : Polynomial.IsRoot Lbarℂ.charpoly lam := by
    rw [hbarmap, Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
    exact hlam
  have hroot_L : Polynomial.IsRoot Lℂ.charpoly lam := by
    rw [hchar, Polynomial.IsRoot.def, Polynomial.eval_mul, hroot_bar, mul_zero]
  have hmem : lam ∈ spectrum ℂ Lℂ := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    have hmat : algebraMap ℂ (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) lam - Lℂ =
        Lℂ.charmatrix.map (Polynomial.evalRingHom lam) := by
      ext i j
      by_cases hij : i = j <;>
        simp [Matrix.charmatrix, Matrix.algebraMap_eq_diagonal, hij]
    have hdet : Lℂ.charpoly.eval lam =
        (algebraMap ℂ (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) lam - Lℂ).det := by
      rw [hmat, Matrix.charpoly]
      exact (RingHom.map_det (Polynomial.evalRingHom lam) Lℂ.charmatrix).trans
        (by simp [RingHom.mapMatrix_apply])
    rw [← hdet, hroot_L]
    exact not_isUnit_zero
  have hne0 : lam ≠ 0 := by
    rintro rfl
    have hrm1 : Lℂ.charpoly.rootMultiplicity 0 = 1 :=
      (rootMultiplicity_zero_charpoly_complex_outLaplacian_eq_one_iff hW).mpr htree
    have hmonBar : Lbarℂ.charpoly.Monic := Matrix.charpoly_monic Lbarℂ
    have hrm_prod : Lℂ.charpoly.rootMultiplicity 0 =
        (Polynomial.X : ℂ[X]).rootMultiplicity 0 + Lbarℂ.charpoly.rootMultiplicity 0 := by
      rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hmonBar.ne_zero)]
    have hrm_bar_pos : 1 ≤ Lbarℂ.charpoly.rootMultiplicity 0 :=
      (Polynomial.le_rootMultiplicity_iff hmonBar.ne_zero).mpr
        (by simpa using dvd_iff_isRoot.mpr hroot_bar)
    have hrm_X_ge : 1 ≤ (Polynomial.X : ℂ[X]).rootMultiplicity 0 :=
      (Polynomial.le_rootMultiplicity_iff Polynomial.X_ne_zero).mpr (by simp)
    have hrm_X_le : (Polynomial.X : ℂ[X]).rootMultiplicity 0 ≤ 1 := by
      have hdvd := Polynomial.pow_rootMultiplicity_dvd (Polynomial.X : ℂ[X]) 0
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
      simpa using hdeg
    omega
  exact ⟨hne0, hmem⟩

private theorem complex_conj_step_bound {m : ℕ}
    {F : ℕ → Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : IsUnit Q.det)
    (x₀ : Fin m → ℝ) (k : ℕ) :
    let w : ℕ → EuclideanSpace ℂ (Fin m) := fun j ↦
      WithLp.toLp 2 (Q⁻¹ *ᵥ fun i ↦ (discreteTrajectory F x₀ j i : ℂ))
    ‖w (k + 1)‖ ≤ ‖Q⁻¹ * (F k).map Complex.ofReal * Q‖ * ‖w k‖ ∧
      ∀ i : Fin m, ‖discreteTrajectory F x₀ k i‖ ≤ ‖Q‖ * ‖w k‖ := by
  intro w
  have hQQ : Q *ᵥ (w k).ofLp = fun i ↦ (discreteTrajectory F x₀ k i : ℂ) := by
    dsimp [w]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ, one_mulVec]
  refine ⟨?_, fun i ↦ ?_⟩
  · have heq : (w (k + 1)).ofLp = (Q⁻¹ * (F k).map Complex.ofReal * Q) *ᵥ (w k).ofLp := by
      have hvec : (fun i : Fin m ↦ (discreteTrajectory F x₀ (k + 1) i : ℂ)) =
          (F k).map Complex.ofReal *ᵥ (Q *ᵥ (w k).ofLp) := by
        rw [hQQ]; ext i; simp [discreteTrajectory_succ, mulVec, dotProduct]
      change Q⁻¹ *ᵥ (fun i : Fin m ↦ (discreteTrajectory F x₀ (k + 1) i : ℂ)) =
        (Q⁻¹ * (F k).map Complex.ofReal * Q) *ᵥ (w k).ofLp
      rw [hvec, ← mulVec_mulVec, ← mulVec_mulVec]
    have hsq : ‖w (k + 1)‖ ^ 2 =
        ‖Matrix.toEuclideanLin (Q⁻¹ * (F k).map Complex.ofReal * Q) (w k)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [congrFun heq i]; rfl
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
    exact (Q⁻¹ * (F k).map Complex.ofReal * Q).l2_opNorm_mulVec (w k)
  · have hi : ‖discreteTrajectory F x₀ k i‖ = ‖(Matrix.toEuclideanLin Q (w k)).ofLp i‖ := by
      change ‖discreteTrajectory F x₀ k i‖ = ‖(Q *ᵥ (w k).ofLp) i‖
      rw [congrFun hQQ i, Complex.norm_real]
    rw [hi]
    exact (PiLp.norm_apply_le (Matrix.toEuclideanLin Q (w k)) i).trans (Q.l2_opNorm_mulVec (w k))

private theorem tendsto_discreteTrajectory_zero_of_complex_uniform {m : ℕ}
    {F : ℕ → Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : IsUnit Q.det)
    {ρ : ℝ} (hρ : ρ < 1) (hF : ∀ k : ℕ, ‖Q⁻¹ * (F k).map Complex.ofReal * Q‖ ≤ ρ) :
    IsGloballyAsymptoticallyStableDiscrete F := by
  intro x₀
  let r : ℝ := max ρ 0
  have hr0 : 0 ≤ r := le_max_right ρ 0
  have hr1 : r < 1 := max_lt hρ zero_lt_one
  let w : ℕ → EuclideanSpace ℂ (Fin m) := fun k ↦
    WithLp.toLp 2 (Q⁻¹ *ᵥ fun i ↦ (discreteTrajectory F x₀ k i : ℂ))
  have hw_pow : ∀ k : ℕ, ‖w k‖ ≤ r ^ k * ‖w 0‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact ((complex_conj_step_bound hQ x₀ k).1.trans
        (mul_le_mul_of_nonneg_right ((hF k).trans (le_max_left ρ 0)) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left ih hr0)
  have hw_tendsto : Tendsto (fun k ↦ ‖w k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖w 0‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hw_pow)
  rw [tendsto_pi_nhds]; intro i
  change Tendsto (fun k ↦ discreteTrajectory F x₀ k i) atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.mul hw_tendsto)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun k ↦ (complex_conj_step_bound hQ x₀ k).2 i)

private theorem tendsto_discreteTrajectory_zero_of_complex_linear {m : ℕ}
    {F : ℕ → Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : IsUnit Q.det)
    {c : ℝ} (hc : 0 < c) {h : ℕ → ℝ} (hh : ∀ k, 0 ≤ h k)
    (hF : ∀ k : ℕ, ‖Q⁻¹ * (F k).map Complex.ofReal * Q‖ ≤ 1 - c * h k)
    (hsum : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, h j) atTop atTop) :
    IsGloballyAsymptoticallyStableDiscrete F := by
  intro x₀
  let w : ℕ → EuclideanSpace ℂ (Fin m) := fun k ↦
    WithLp.toLp 2 (Q⁻¹ *ᵥ fun i ↦ (discreteTrajectory F x₀ k i : ℂ))
  let v : ℕ → ℝ := fun k ↦ ‖w k‖
  have hv_step : ∀ k : ℕ, v (k + 1) + c * h k * v k ≤ v k := fun k ↦ by
    have hmul := (complex_conj_step_bound hQ x₀ k).1.trans
      (mul_le_mul_of_nonneg_right (hF k) (norm_nonneg _))
    linarith
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k ↦ by
    have hnn : 0 ≤ c * h k * v k := mul_nonneg (mul_nonneg hc.le (hh k)) (norm_nonneg _)
    linarith [hv_step k]
  have htele : ∀ k, c * (∑ j ∈ Finset.range k, h j) * v k ≤ v 0 := fun k ↦ by
    have hsum_step : ∑ j ∈ Finset.range k, c * h j * v j ≤ v 0 - v k := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ]; linarith [hv_step k]
    have hmono : c * (∑ j ∈ Finset.range k, h j) * v k ≤
        ∑ j ∈ Finset.range k, c * h j * v j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hv_anti (Finset.mem_range.mp hj).le) (hh j)) hc.le
    have hvnn : 0 ≤ v k := norm_nonneg _
    linarith
  have hcsum : Tendsto (fun k ↦ c * ∑ j ∈ Finset.range k, h j) atTop atTop :=
    Tendsto.const_mul_atTop hc hsum
  have hinv : Tendsto (fun k ↦ v 0 * (c * ∑ j ∈ Finset.range k, h j)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcsum)
  have hw_tendsto : Tendsto v atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hcsum.eventually_gt_atTop 0] with k hk
    rw [mul_comm (v 0), ← div_eq_inv_mul, le_div_iff₀' hk]
    exact htele k
  rw [tendsto_pi_nhds]; intro i
  change Tendsto (fun k ↦ discreteTrajectory F x₀ k i) atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.mul hw_tendsto)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun k ↦ (complex_conj_step_bound hQ x₀ k).2 i)

private theorem l2_opNorm_mul_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (X : Matrix ι κ ℝ) (Y : Matrix κ μ ℝ) :
    ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg X) (norm_nonneg Y))
    fun x ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap']
  have hvec : Matrix.toEuclideanLin (X * Y) x =
      Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y x) := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hvec, mul_assoc]
  exact (X.l2_opNorm_mulVec (Matrix.toEuclideanLin Y x)).trans
    (mul_le_mul_of_nonneg_left (Y.l2_opNorm_mulVec x) (norm_nonneg X))

private theorem conj_kronecker_sampled {r n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {P : Matrix (Fin r) (Fin r) ℂ} (hP : IsUnit P.det)
    (Lbar : Matrix (Fin r) (Fin r) ℝ) (F GK : Matrix (Fin n) (Fin n) ℝ) :
    let Q : Matrix (Fin (r * n)) (Fin (r * n)) ℂ :=
      (P ⊗ₖ T.map Complex.ofReal).reindex finProdFinEquiv finProdFinEquiv
    IsUnit Q.det ∧
    Q⁻¹ * ((1 ⊗ₖ F - Lbar ⊗ₖ GK).reindex
      finProdFinEquiv finProdFinEquiv).map Complex.ofReal * Q =
      ((P⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (1 ⊗ₖ (T⁻¹ * F * T).map Complex.ofReal -
          Lbar.map Complex.ofReal ⊗ₖ (T⁻¹ * GK * T).map Complex.ofReal) *
        (P ⊗ₖ 1)).reindex finProdFinEquiv finProdFinEquiv := by
  intro Q
  let Tℂ : Matrix (Fin n) (Fin n) ℂ := T.map Complex.ofReal
  let Tinvℂ : Matrix (Fin n) (Fin n) ℂ := T⁻¹.map Complex.ofReal
  have hTℂ : IsUnit Tℂ.det := isUnit_det_map_ofReal hT
  have hTℂ_inv : Tℂ⁻¹ = Tinvℂ := inv_map_ofReal hT
  let Qinv : Matrix (Fin (r * n)) (Fin (r * n)) ℂ :=
    (P⁻¹ ⊗ₖ Tinvℂ).reindex finProdFinEquiv finProdFinEquiv
  have hQQinv : Q * Qinv = 1 := by
    change ((P ⊗ₖ Tℂ).reindex finProdFinEquiv finProdFinEquiv) *
      ((P⁻¹ ⊗ₖ Tinvℂ).reindex finProdFinEquiv finProdFinEquiv) = 1
    rw [kronecker_reindex_mul, Matrix.mul_nonsing_inv P hP, ← hTℂ_inv,
      Matrix.mul_nonsing_inv Tℂ hTℂ, kronecker_reindex_one]
  have hQ_det : IsUnit Q.det := Matrix.isUnit_det_of_right_inverse hQQinv
  have hQ_inv : Q⁻¹ = Qinv := Matrix.inv_eq_right_inv hQQinv
  refine ⟨hQ_det, ?_⟩
  have hmap_kron :
      ((1 ⊗ₖ F - Lbar ⊗ₖ GK).reindex finProdFinEquiv finProdFinEquiv).map Complex.ofReal =
        ((1 ⊗ₖ F.map Complex.ofReal -
          Lbar.map Complex.ofReal ⊗ₖ GK.map Complex.ofReal).reindex
            finProdFinEquiv finProdFinEquiv) := by
    ext p q
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
    by_cases hij : i = j <;> simp [hij]
  have hmap_conj : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      Tinvℂ * X.map Complex.ofReal * Tℂ = (T⁻¹ * X * T).map Complex.ofReal := fun X ↦ by
    ext i j; simp [Tinvℂ, Tℂ, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hQ_inv, hmap_kron]
  change ((P⁻¹ ⊗ₖ Tinvℂ).reindex finProdFinEquiv finProdFinEquiv) *
    ((1 ⊗ₖ F.map Complex.ofReal - Lbar.map Complex.ofReal ⊗ₖ GK.map Complex.ofReal).reindex
      finProdFinEquiv finProdFinEquiv) *
    ((P ⊗ₖ Tℂ).reindex finProdFinEquiv finProdFinEquiv) =
    ((P⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (1 ⊗ₖ (T⁻¹ * F * T).map Complex.ofReal -
        Lbar.map Complex.ofReal ⊗ₖ (T⁻¹ * GK * T).map Complex.ofReal) *
      (P ⊗ₖ 1)).reindex finProdFinEquiv finProdFinEquiv
  rw [kronecker_reindex_sub, Matrix.mul_sub, Matrix.sub_mul,
    kronecker_reindex_mul, kronecker_reindex_mul, kronecker_reindex_mul,
    kronecker_reindex_mul, ← kronecker_reindex_sub,
    Matrix.mul_one, Matrix.nonsing_inv_mul P hP, hmap_conj, hmap_conj,
    ← kronecker_conj_sub_eq hP (Lbar.map Complex.ofReal)
      ((T⁻¹ * F * T).map Complex.ofReal) ((T⁻¹ * GK * T).map Complex.ofReal)]

private theorem diag_conj_ofReal_eq {n : ℕ} (T F GK : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    (T⁻¹ * F * T).map Complex.ofReal - z • (T⁻¹ * GK * T).map Complex.ofReal =
      T⁻¹.map Complex.ofReal * (F.map Complex.ofReal - z • GK.map Complex.ofReal) *
        T.map Complex.ofReal := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Theorem 3** (`problem.tex` lines 112–122): for a fixed simple weighted graph `W` having a
directed spanning tree and any nonuniform sampling sequence `t` with step bound `hbar`, if there
exists an invertible matrix `T` such that `T⁻¹ S(h, λ) T` has spectral norm bounded linearly by
`1 - c h` (`c > 0`) for every `h ∈ (0, \bar{h})` and every nonzero Laplacian eigenvalue `λ ∈ σ(L)`,
then the distributed feedback law solves the consensus problem asymptotically. -/
theorem solvesAsymptoticConsensus_of_spanningTree_fixed {N n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsSimpleWeightedGraph W)
    (htree : HasDirectedSpanningTree W)
    {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (hstab :
      ∃ c > 0, ∀ h ∈ Set.Ioo 0 hbar, ∀ lam ∈ spectrum ℂ (W.outLaplacian.map Complex.ofReal),
        lam ≠ 0 →
        ‖T⁻¹.map Complex.ofReal *
            ((discretizedStateMatrix A h).map Complex.ofReal -
              lam • (discretizedInputMatrix A B h * K).map Complex.ofReal) *
            T.map Complex.ofReal‖ ≤ 1 - c * h) :
    SolvesAsymptoticConsensus A B K (fun _ ↦ W) t := by
  by_cases hcard : 2 ≤ N
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    cases r with
    | zero => omega
    | succ r =>
      let M := elementaryDisagreementMatrix (r + 1)
      have hM : IsUnit M.det := isUnit_det_elementaryDisagreementMatrix (r + 1)
      have hM0 : ∀ i, M i 0 = 1 := fun i ↦ by simp [M, elementaryDisagreementMatrix]
      let Lbar : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := reducedLaplacian M W
      let F_disc : ℕ → Matrix (Fin ((r + 1) * n)) (Fin ((r + 1) * n)) ℝ := fun k ↦
        ((1 ⊗ₖ discretizedStateMatrix A (samplingStep t k) -
          Lbar ⊗ₖ (discretizedInputMatrix A B (samplingStep t k) * K)).reindex
            finProdFinEquiv finProdFinEquiv)
      have hhbar : 0 < hbar := hbar_pos_of_isSamplingSequence ht
      obtain ⟨M_F, _, hMF⟩ :=
        exists_opNorm_sampledClosedLoopMatrix_le A (0 : Matrix (Fin n) (Fin 1) ℝ) 0 hbar
      let C_GK : ℝ := ‖T⁻¹‖ * M_F * ‖B‖ * ‖K‖ * ‖T‖ + 1
      have hCGK_pos : 0 < C_GK := by
        have : 0 ≤ ‖T⁻¹‖ * M_F * ‖B‖ * ‖K‖ * ‖T‖ := by positivity
        dsimp [C_GK]; linarith
      have hGK_linear : ∀ h ∈ Set.Ioo 0 hbar,
          ‖T⁻¹ * (discretizedInputMatrix A B h * K) * T‖ ≤ C_GK * h := fun h hh ↦ by
        have hint_le : ‖∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A)‖ ≤ M_F * h := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := M_F)
            (f := fun τ : ℝ ↦ NormedSpace.exp (τ • A)) fun τ hτ ↦ by
              rw [Set.uIoc_of_le hh.1.le] at hτ
              simpa [sampledClosedLoopMatrix_def, discretizedStateMatrix_def] using
                hMF τ ⟨hτ.1.le, hτ.2.trans hh.2.le⟩
          rwa [sub_zero, abs_of_nonneg hh.1.le] at h1
        have hG_le : ‖discretizedInputMatrix A B h‖ ≤ M_F * ‖B‖ * h := by
          rw [discretizedInputMatrix_def]
          exact (l2_opNorm_mul_le
              (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A) : Matrix (Fin n) (Fin n) ℝ) B).trans
            ((mul_le_mul_of_nonneg_right hint_le (norm_nonneg B)).trans_eq
              (mul_right_comm M_F h ‖B‖))
        have hsub : ‖T⁻¹ * (discretizedInputMatrix A B h * K) * T‖ ≤
            ‖T⁻¹‖ * ‖discretizedInputMatrix A B h‖ * ‖K‖ * ‖T‖ := by
          calc ‖T⁻¹ * (discretizedInputMatrix A B h * K) * T‖
              ≤ ‖T⁻¹ * (discretizedInputMatrix A B h * K)‖ * ‖T‖ :=
                norm_mul_le (T⁻¹ * (discretizedInputMatrix A B h * K)) T
            _ ≤ (‖T⁻¹‖ * ‖discretizedInputMatrix A B h * K‖) * ‖T‖ :=
                mul_le_mul_of_nonneg_right
                  (norm_mul_le T⁻¹ (discretizedInputMatrix A B h * K)) (norm_nonneg T)
            _ ≤ (‖T⁻¹‖ * (‖discretizedInputMatrix A B h‖ * ‖K‖)) * ‖T‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (l2_opNorm_mul_le (discretizedInputMatrix A B h) K) (norm_nonneg T⁻¹))
                  (norm_nonneg T)
            _ = ‖T⁻¹‖ * ‖discretizedInputMatrix A B h‖ * ‖K‖ * ‖T‖ := by ring
        have h1 : 0 ≤ ‖T⁻¹‖ := norm_nonneg _
        have h2 : 0 ≤ ‖K‖ := norm_nonneg _
        have h3 : 0 ≤ ‖T‖ := norm_nonneg _
        have h4 : ‖T⁻¹‖ * M_F * ‖B‖ * ‖K‖ * ‖T‖ ≤ C_GK := by dsimp [C_GK]; linarith
        have h5 : ‖T⁻¹‖ * ‖discretizedInputMatrix A B h‖ * ‖K‖ * ‖T‖ ≤
            (‖T⁻¹‖ * M_F * ‖B‖ * ‖K‖ * ‖T‖) * h := by
          calc ‖T⁻¹‖ * ‖discretizedInputMatrix A B h‖ * ‖K‖ * ‖T‖
              ≤ ‖T⁻¹‖ * (M_F * ‖B‖ * h) * ‖K‖ * ‖T‖ := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hG_le h1) h2) h3
            _ = (‖T⁻¹‖ * M_F * ‖B‖ * ‖K‖ * ‖T‖) * h := by ring
        exact hsub.trans (h5.trans (mul_le_mul_of_nonneg_right h4 hh.1.le))
      have hdisc : IsGloballyAsymptoticallyStableDiscrete F_disc := by
        obtain ⟨c, hc, hc_bound⟩ := hstab
        let δ : ℝ := c / (2 * C_GK)
        have hδ : 0 < δ := div_pos hc (by positivity)
        obtain ⟨P, lam, hP, hlam_root, hP_bound⟩ := exists_schur_kronecker_opNorm_le Lbar hδ
        refine tendsto_discreteTrajectory_zero_of_complex_linear
          (conj_kronecker_sampled hT hP Lbar (discretizedStateMatrix A 0)
            (discretizedInputMatrix A B 0 * K)).1
          (half_pos hc) (fun k ↦ (samplingStep_pos ht k).le)
          (fun k ↦ ?_) (tendsto_sum_samplingStep ht)
        have hk_mem := samplingStep_mem_Ioo ht k
        rw [(conj_kronecker_sampled hT hP Lbar _ _).2]
        refine (hP_bound _ _).trans ?_
        have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (r + 1) ↦
            ‖(T⁻¹ * discretizedStateMatrix A (samplingStep t k) * T).map Complex.ofReal -
              lam i • (T⁻¹ * (discretizedInputMatrix A B (samplingStep t k) * K) * T).map
                Complex.ofReal‖) ≤ 1 - c * samplingStep t k := by
          rw [Finset.sup'_le_iff]; intro i _; rw [diag_conj_ofReal_eq]
          obtain ⟨hne0, hspec⟩ :=
            root_reducedLaplacian_ne_zero_and_mem_spectrum hW htree hM hM0 (hlam_root i)
          exact hc_bound (samplingStep t k) hk_mem (lam i) hspec hne0
        have hgk : δ * ‖T⁻¹ * (discretizedInputMatrix A B (samplingStep t k) * K) * T‖ ≤
            c / 2 * samplingStep t k := by
          have hne : C_GK ≠ 0 := hCGK_pos.ne'
          calc δ * ‖T⁻¹ * (discretizedInputMatrix A B (samplingStep t k) * K) * T‖
              ≤ δ * (C_GK * samplingStep t k) :=
                mul_le_mul_of_nonneg_left (hGK_linear _ hk_mem) hδ.le
            _ = c / 2 * samplingStep t k := by dsimp [δ]; field_simp
        linarith
      intro x hx
      have hsamples : Tendsto (fun k ↦ disagreementState M (x (t k))) atTop (𝓝 0) := by
        have heq : (fun k ↦ disagreementState M (x (t k))) =
            discreteTrajectory F_disc (disagreementState M (x (t 0))) := by
          funext k; induction k with
          | zero => rfl
          | succ k ih =>
            rw [(isSampledHoldSolution_disagreementState hM hM0 hx).2.2
              (fun j ↦ le_of_isSamplingSequence ht (Nat.le_succ j)) k, discreteTrajectory_succ, ih]
        rw [heq]; exact hdisc _
      exact (tendsto_disagreementState_zero_iff_consensus hM hM0 x).mp
        (tendsto_disagreementState_continuous_of_samples ht hM hM0 (fun _ ↦ le_rfl) hx hsamples)
  · exact solvesAsymptoticConsensus_of_not_two_le hcard A B K (fun _ ↦ W) t

/-- **Counterexample to pointwise-`< 1` Theorem 3 (`problem.tex`, lines 112–122)**: on the
fixed balanced 2-agent spanning-tree graph `W = Matrix.of ![![0, 1 / 2], ![1 / 2, 0]]`
(whose unique nonzero Laplacian eigenvalue is `1`), with `B = I₂` (of full rank `2`) and `(A, B)`
continuously stabilizable, pointwise strict contraction `‖T⁻¹ (F(h) - λ G(h) K) T‖ < 1` across
`h ∈ (0, \bar{h})` and all nonzero eigenvalues `λ ∈ σ(L)` fails to imply asymptotic consensus. -/
theorem thm_main_general_counterexample :
    ∃ (A B K T : Matrix (Fin 2) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (hbar : ℝ) (t : ℕ → ℝ),
      B = 1 ∧
      B.rank = 2 ∧
      Matrix.IsContinuousStabilizable A B ∧
      (∃ L : Matrix (Fin 2) (Fin 2) ℝ, A + B * L = -1) ∧
      IsSimpleWeightedGraph W ∧
      HasDirectedSpanningTree W ∧
      IsSamplingSequence t hbar ∧
      IsUnit T.det ∧
      (∀ h ∈ Set.Ioo 0 hbar, ∀ lam ∈ spectrum ℂ (W.outLaplacian.map Complex.ofReal),
        lam ≠ 0 →
        ‖T⁻¹.map Complex.ofReal *
            ((discretizedStateMatrix A h).map Complex.ofReal -
              lam • (discretizedInputMatrix A B h * K).map Complex.ofReal) *
            T.map Complex.ofReal‖ < 1) ∧
      ¬ SolvesAsymptoticConsensus A B K (fun _ ↦ W) t := by
  obtain ⟨A, B, K₀, T, hbar, t, hB, hB_rank, hA_stab, hstab, ht, hT, hlt1,
      x0, hx0_sol, hx0_not⟩ :=
    cor_stability_nonuniform_counterexample
  let K : Matrix (Fin 2) (Fin 2) ℝ := -K₀
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![1 / 2, 0]]
  have hW : IsSimpleWeightedGraph W := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W]
    · fin_cases i <;> simp [W]
  have htree : HasDirectedSpanningTree W := by
    let Ttree : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    refine ⟨Ttree, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro u v huv
      obtain ⟨rfl, rfl⟩ := huv
      change 0 < W 1 0
      simp [W]
    · intro u v ⟨hu0, hv1⟩ ⟨hv0, hu1⟩
      subst hu0; subst hv0; contradiction
    · have hsg : Ttree.toSimpleGraphInclusive = SimpleGraph.completeGraph (Fin 2) := by
        ext u v
        fin_cases u <;> fin_cases v <;>
          simp [Ttree, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      rw [hsg]
      have htree2 : (SimpleGraph.completeGraph (Fin 2)).IsTree := by
        refine ⟨?_, ?_⟩
        · rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨0, fun v ↦ ?_⟩
          fin_cases v
          · exact SimpleGraph.Reachable.refl 0
          · exact SimpleGraph.Adj.reachable (by simp)
        · intro u p hp
          have hp_nodup := hp.support_nodup
          have hlen_le : p.support.tail.length ≤ Fintype.card (Fin 2) := hp_nodup.length_le_card
          rw [Fintype.card_fin] at hlen_le
          have hsupp_len : p.support.length = p.support.tail.length + 1 := by
            cases hsupp : p.support with
            | nil => exact absurd hsupp p.support_ne_nil
            | cons _ tl => simp
          rw [SimpleGraph.Walk.length_support] at hsupp_len
          have hlen_pos : 3 ≤ p.length := hp.three_le_length
          omega
      exact htree2
    · intro v u₁ hu₁ u₂ hu₂
      rw [Digraph.mem_inNeighborSet_iff] at hu₁ hu₂
      dsimp [Ttree] at hu₁ hu₂
      rw [hu₁.1, hu₂.1]
  have hL : W.outLaplacian = Matrix.of ![![(1 / 2 : ℝ), -(1 / 2)], ![-(1 / 2), 1 / 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.outLaplacian_apply, Matrix.outWeight_def]
  have hspec_sub : ∀ lam ∈ spectrum ℂ (W.outLaplacian.map Complex.ofReal),
      lam ≠ 0 → lam = 1 := by
    intro lam hlam hne0
    have hnotUnit : ¬ IsUnit (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        W.outLaplacian.map Complex.ofReal) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hlam
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hL] at hnotUnit
    have hdet :
        (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (Matrix.of ![![(1 / 2 : ℝ), -(1 / 2)], ![-(1 / 2), 1 / 2]]).map Complex.ofReal).det =
          lam * (lam - 1) := by
      simp [Matrix.det_fin_two]
      norm_num
      ring
    rw [hdet, mul_eq_zero] at hnotUnit
    rcases hnotUnit with rfl | hsub
    · exact absurd rfl hne0
    · exact sub_eq_zero.mp hsub
  have hlt1_lam : ∀ h ∈ Set.Ioo 0 hbar,
      ∀ lam ∈ spectrum ℂ (W.outLaplacian.map Complex.ofReal), lam ≠ 0 →
        ‖T⁻¹.map Complex.ofReal *
            ((discretizedStateMatrix A h).map Complex.ofReal -
              lam • (discretizedInputMatrix A B h * K).map Complex.ofReal) *
            T.map Complex.ofReal‖ < 1 := by
    intro h hh lam hlam hne0
    rw [hspec_sub lam hlam hne0, one_smul]
    have hmat :
        T⁻¹.map Complex.ofReal *
            ((discretizedStateMatrix A h).map Complex.ofReal -
              (discretizedInputMatrix A B h * K).map Complex.ofReal) *
            T.map Complex.ofReal =
          (T⁻¹ * sampledClosedLoopMatrix A B K₀ h * T).map Complex.ofReal := by
      ext i j
      simp [K, sampledClosedLoopMatrix_def, Matrix.mul_apply, Matrix.add_apply,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg]
      ring
    rw [hmat]
    exact (l2_opNorm_map_ofReal_le _).trans_lt (hlt1 h hh)
  have hnot_cons : ¬ SolvesAsymptoticConsensus A B K (fun _ ↦ W) t := by
    intro hcons
    let x : ℝ → Fin 2 → Fin 2 → ℝ := fun s i ↦ if i = 0 then x0 s else -x0 s
    have hsol : IsSwitchingConsensusSolution A B K (fun _ ↦ W) t x := by
      refine ⟨?_, fun k s hs i ↦ ?_⟩
      · refine continuousOn_pi.mpr fun i ↦ ?_
        fin_cases i
        · simpa [x] using hx0_sol.1
        · simpa [x] using hx0_sol.1.neg
      · have hinput :
            distributedConsensusInput W K (x (t k)) i =
              (if i = 0 then (1 : ℝ) else (-1 : ℝ)) • (K₀ *ᵥ x0 (t k)) := by
          fin_cases i
          · ext c
            simp only [distributedConsensusInput_apply, Fin.sum_univ_two, x, W, K,
              Matrix.of_apply, Matrix.mulVec, dotProduct]
            fin_cases c <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
          · ext c
            simp only [distributedConsensusInput_apply, Fin.sum_univ_two, x, W, K,
              Matrix.of_apply, Matrix.mulVec, dotProduct]
            fin_cases c <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
        rw [hinput]
        fin_cases i
        · simpa [x, hB] using hx0_sol.2 k s hs
        · have hneg : HasDerivWithinAt (fun s ↦ -x0 s)
              (-(A *ᵥ x0 s + (B * K₀) *ᵥ x0 (t k))) (Set.Ico (t k) (t (k + 1))) s :=
            (hx0_sol.2 k s hs).neg
          simpa [x, hB, mulVec_neg, add_comm] using hneg
    have hdiff := hcons x hsol 0 1
    have htwo : (fun s ↦ x s 0 - x s 1) = fun s ↦ (2 : ℝ) • x0 s := by
      ext s c; simp [x]; ring
    rw [htwo] at hdiff
    have hhalf : Tendsto x0 atTop (𝓝 0) := by
      have h := hdiff.const_smul ((2 : ℝ)⁻¹)
      simpa [smul_smul] using h
    exact hx0_not hhalf
  exact ⟨A, B, K, T, W, hbar, t, hB, hB_rank, hA_stab, hstab, hW, htree, ht, hT, hlt1_lam,
    hnot_cons⟩

/-- Unconditional positive intended-domain non-vacuity witness for Theorem 3
(`solvesAsymptoticConsensus_of_spanningTree_fixed`, `problem.tex` lines 112–122): on the
strictly directed, non-symmetric, non-strongly-connected 3-agent graph `directedPath3`
(`2 → 1 → 0`, whose Laplacian is upper triangular with eigenvalues `1, 1, 0` and nontrivial
Jordan block), with scalar dynamics `A = 0`, `B = 1` (rank `1`, `(A, B)` continuously
stabilizable), feedback gain `K = 1`, similarity matrix `T = 1`, step bound `hbar = 1`, and
genuinely nonuniform alternating step sizes `h_k ∈ {1 / 3, 2 / 3}`, all hypotheses of
`solvesAsymptoticConsensus_of_spanningTree_fixed` are satisfied with `c = 1` and the distributed
feedback law solves the asymptotic consensus problem. -/
theorem solvesAsymptoticConsensus_of_spanningTree_fixed_witness :
    ∃ (A B K T : Matrix (Fin 1) (Fin 1) ℝ) (hbar : ℝ) (t : ℕ → ℝ),
      B.rank = 1 ∧
      Matrix.IsContinuousStabilizable A B ∧
      (∃ L : Matrix (Fin 1) (Fin 1) ℝ, A + B * L = -1) ∧
      IsSimpleWeightedGraph directedPath3 ∧
      HasDirectedSpanningTree directedPath3 ∧
      ¬ directedPath3.IsSymm ∧
      ¬ directedPath3.IsStronglyConnected ∧
      (¬ ∃ (P : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℂ),
        IsUnit P.det ∧
          P⁻¹ * directedPath3.outLaplacian.map Complex.ofReal * P = Matrix.diagonal d) ∧
      IsSamplingSequence t hbar ∧
      (¬ ∃ h₀ : ℝ, ∀ k : ℕ, samplingStep t k = h₀) ∧
      IsUnit T.det ∧
      (∃ c > 0, ∀ h ∈ Set.Ioo 0 hbar,
        ∀ lam ∈ spectrum ℂ (directedPath3.outLaplacian.map Complex.ofReal),
          lam ≠ 0 →
          ‖T⁻¹.map Complex.ofReal *
              ((discretizedStateMatrix A h).map Complex.ofReal -
                lam • (discretizedInputMatrix A B h * K).map Complex.ofReal) *
              T.map Complex.ofReal‖ ≤ 1 - c * h) ∧
      SolvesAsymptoticConsensus A B K (fun _ ↦ directedPath3) t := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := 1
  let T : Matrix (Fin 1) (Fin 1) ℝ := 1
  let hbar : ℝ := 1
  let t : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, if j % 2 = 0 then (1 / 3 : ℝ) else 2 / 3
  obtain ⟨hW, htree, hnsymm, hnconn, -⟩ := directedPath3_witness
  have hBrank : B.rank = 1 := by
    dsimp [B]
    rw [Matrix.rank_one, Fintype.card_fin]
  have hA_stab : Matrix.IsContinuousStabilizable A B := by
    refine ⟨-1, ?_⟩
    have hcl : A + B * (-1) = -1 := by simp [A, B]
    rw [hcl]
    exact Matrix.isHurwitzStable_neg_one
  have hstabilizable : ∃ L : Matrix (Fin 1) (Fin 1) ℝ, A + B * L = -1 := ⟨-1, by simp [A, B]⟩
  let Lℂ : Matrix (Fin 3) (Fin 3) ℂ := directedPath3.outLaplacian.map Complex.ofReal
  have hL : directedPath3.outLaplacian =
      Matrix.of ![![(1 : ℝ), -1, 0], ![0, 1, -1], ![0, 0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.outLaplacian_apply, Matrix.outWeight_def]
  have hLℂ : Lℂ =
      (Matrix.of ![![(1 : ℝ), -1, 0], ![0, 1, -1], ![0, 0, 0]]).map Complex.ofReal :=
    congrArg (Matrix.map · Complex.ofReal) hL
  have hdet : ∀ lam : ℂ,
      (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ).det = (lam - 1) ^ 2 * lam := by
    intro lam
    have htri : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ).IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_three]
    have h0 : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ) 0 0 = lam - 1 := by simp [hLℂ]
    have h1 : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ) 1 1 = lam - 1 := by simp [hLℂ]
    have h2 : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ) 2 2 = lam := by simp [hLℂ]
    rw [h0, h1, h2]
    ring
  have hspec_eq_one : ∀ lam ∈ spectrum ℂ Lℂ, lam ≠ 0 → lam = 1 := by
    intro lam hlam hne0
    have hnotUnit : ¬ IsUnit (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hlam
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hdet lam,
      mul_eq_zero, sq_eq_zero_iff] at hnotUnit
    rcases hnotUnit with hsub | rfl
    · exact sub_eq_zero.mp hsub
    · exact absurd rfl hne0
  have hnondiag : ¬ ∃ (P : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℂ),
      IsUnit P.det ∧ P⁻¹ * Lℂ * P = Matrix.diagonal d := by
    rintro ⟨P, d, hP, hPD⟩
    have hL_eq : Lℂ = P * Matrix.diagonal d * P⁻¹ := by
      calc Lℂ = (P * P⁻¹) * Lℂ * (P * P⁻¹) := by
            rw [Matrix.mul_nonsing_inv P hP, Matrix.one_mul, Matrix.mul_one]
        _ = P * (P⁻¹ * Lℂ * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * Matrix.diagonal d * P⁻¹ := by rw [hPD]
    have hdj : ∀ j : Fin 3, (d j - 1) * d j = 0 := fun j ↦ by
      have hconj : d j • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ =
          P * Matrix.diagonal (fun i ↦ d j - d i) * P⁻¹ := by
        rw [hL_eq]
        have h1 : d j • (1 : Matrix (Fin 3) (Fin 3) ℂ) = P * (d j • 1) * P⁻¹ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv P hP]
        have hdiag : d j • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.diagonal d =
            Matrix.diagonal (fun i ↦ d j - d i) := by
          ext a b; by_cases hab : a = b <;> simp [hab]
        rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, hdiag]
      have hdet0 : (d j • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Lℂ).det = 0 := by
        rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
        have hprod0 : (∏ i : Fin 3, (d j - d i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (d j))
        rw [hprod0, mul_zero, zero_mul]
      have h2 := (hdet (d j)).symm.trans hdet0
      rw [mul_eq_zero, sq_eq_zero_iff] at h2
      rcases h2 with h1 | h0
      · simp [h1]
      · simp [h0]
    have hD_sq : (Matrix.diagonal d - 1) * Matrix.diagonal d = 0 := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [hdj]
      · simp [hab]
    have hL_sq : (Lℂ - 1) * Lℂ = 0 := by
      rw [hL_eq]
      have h1 : P * Matrix.diagonal d * P⁻¹ - 1 = P * (Matrix.diagonal d - 1) * P⁻¹ := by
        calc P * Matrix.diagonal d * P⁻¹ - (1 : Matrix (Fin 3) (Fin 3) ℂ)
            = P * Matrix.diagonal d * P⁻¹ - P * 1 * P⁻¹ := by
                rw [Matrix.mul_one, Matrix.mul_nonsing_inv P hP]
          _ = P * (Matrix.diagonal d - 1) * P⁻¹ := by
                rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      rw [h1]
      calc (P * (Matrix.diagonal d - 1) * P⁻¹) * (P * Matrix.diagonal d * P⁻¹)
          = P * (Matrix.diagonal d - 1) * (P⁻¹ * P) * Matrix.diagonal d * P⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = P * ((Matrix.diagonal d - 1) * Matrix.diagonal d) * P⁻¹ := by
              rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hD_sq, Matrix.mul_zero, Matrix.zero_mul]
    have h01 : ((Lℂ - 1) * Lℂ) 0 1 = 0 := congrFun₂ hL_sq 0 1
    rw [hLℂ] at h01
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h01
  have hstep : ∀ k : ℕ, t (k + 1) - t k = if k % 2 = 0 then (1 / 3 : ℝ) else 2 / 3 := fun k ↦ by
    dsimp [t]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have ht : IsSamplingSequence t hbar := by
    refine ⟨by simp [t], fun k ↦ ?_, ?_⟩
    · rw [hstep k]
      split_ifs <;> norm_num
    · have hge : ∀ k : ℕ, (k : ℝ) / 3 ≤ t k := fun k ↦ by
        dsimp [t]
        calc (k : ℝ) / 3 = ∑ _j ∈ Finset.range k, (1 / 3 : ℝ) := by simp [div_eq_mul_inv]
          _ ≤ ∑ j ∈ Finset.range k, if j % 2 = 0 then (1 / 3 : ℝ) else 2 / 3 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              split_ifs <;> norm_num
      have htend_div : Tendsto (fun k : ℕ ↦ (k : ℝ) / 3) atTop atTop := by
        simpa [div_eq_mul_inv] using
          tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 3)
      exact tendsto_atTop_mono hge htend_div
  have hnonunif : ¬ ∃ h₀ : ℝ, ∀ k : ℕ, samplingStep t k = h₀ := by
    rintro ⟨h₀, hh₀⟩
    have h0 := hh₀ 0
    have h1 := hh₀ 1
    rw [samplingStep_apply, hstep 0] at h0
    rw [samplingStep_apply, hstep 1] at h1
    norm_num at h0 h1
    linarith
  have hT : IsUnit T.det := by simp [T]
  have hF : ∀ h : ℝ, discretizedStateMatrix A h = 1 := fun h ↦ by
    dsimp [A]
    rw [discretizedStateMatrix_def, smul_zero, ← smul_zero (0 : ℝ),
      ← discretizedStateMatrix_def, discretizedStateMatrix_zero]
  have hG : ∀ h : ℝ, discretizedInputMatrix A B h = h • 1 := fun h ↦ by
    dsimp [A, B]
    rw [discretizedInputMatrix_def, Matrix.mul_one]
    have hexp :
        (fun τ : ℝ ↦ NormedSpace.exp (τ • (0 : Matrix (Fin 1) (Fin 1) ℝ))) =
          fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext1 τ
      rw [smul_zero, ← smul_zero (0 : ℝ), ← discretizedStateMatrix_def,
        discretizedStateMatrix_zero]
    rw [hexp, intervalIntegral.integral_const, sub_zero]
  have hstab :
      ∃ c > 0, ∀ h ∈ Set.Ioo 0 hbar,
        ∀ lam ∈ spectrum ℂ (directedPath3.outLaplacian.map Complex.ofReal),
          lam ≠ 0 →
          ‖T⁻¹.map Complex.ofReal *
              ((discretizedStateMatrix A h).map Complex.ofReal -
                lam • (discretizedInputMatrix A B h * K).map Complex.ofReal) *
              T.map Complex.ofReal‖ ≤ 1 - c * h := by
    refine ⟨1, zero_lt_one, fun h hh lam hlam hne0 ↦ ?_⟩
    rw [hspec_eq_one lam hlam hne0, one_smul, hF h, hG h]
    dsimp [K, T, hbar] at hh ⊢
    rw [Matrix.mul_one, inv_one]
    have honeℂ : (1 : Matrix (Fin 1) (Fin 1) ℝ).map Complex.ofReal = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [honeℂ, Matrix.one_mul, Matrix.mul_one]
    let M : Matrix (Fin 1) (Fin 1) ℂ :=
      (1 : Matrix (Fin 1) (Fin 1) ℂ) - (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal
    have hnonneg : 0 ≤ 1 - h := by linarith [hh.2]
    have hM00 : M 0 0 = Complex.ofReal (1 - h) := by
      simp [M]
    have hle : ‖M‖ ≤ 1 - h := by
      refine Matrix.l2_opNorm_le_of_rowL1_of_colL1 M hnonneg (fun i ↦ ?_) (fun j ↦ ?_)
      · rw [Subsingleton.elim i 0, Matrix.rowL1Norm_def, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, hM00, Complex.norm_real,
          Real.norm_of_nonneg hnonneg]
      · rw [Subsingleton.elim j 0, Matrix.colL1Norm_def, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, hM00, Complex.norm_real,
          Real.norm_of_nonneg hnonneg]
    have hge : 1 - h ≤ ‖M‖ := by
      have h00 := Matrix.norm_apply_le_l2_opNorm M 0 0
      rwa [hM00, Complex.norm_real, Real.norm_of_nonneg hnonneg] at h00
    have heq : ‖M‖ = 1 - h := le_antisymm hle hge
    change ‖M‖ ≤ 1 - 1 * h
    linarith
  have hcons : SolvesAsymptoticConsensus A B K (fun _ ↦ directedPath3) t :=
    solvesAsymptoticConsensus_of_spanningTree_fixed hW htree ht hT hstab
  exact ⟨A, B, K, T, hbar, t, hBrank, hA_stab, hstabilizable, hW, htree, hnsymm, hnconn,
    hnondiag, ht, hnonunif, hT, hstab, hcons⟩

end GeneralTopologyConsensus

end Papers.arxiv_2212_02922
end
