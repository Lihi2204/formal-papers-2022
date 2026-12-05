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

public import Papers.arxiv_2207_01852.ConfluentKrylov

/-!
# Confluent Arnoldi Process, Evaluation Matrix, and Brubeck–Trefethen Equivalence

Formalizes the confluent Arnoldi orthogonalization (`polyfitAh`), evaluation matrix `W`
(`polyvalAh`), recursive Arnoldi basis polynomials, and Brubeck–Trefethen derivative recurrences
under standard Lean axioms (`arXiv:2207.01852v1`, Sections 1 and 9):

1. **Confluent Arnoldi Process (`confluentInitEucl`, `confluentArnoldiQ`, `confluentArnoldiH`)**:
   $\sqrt{m}$-scaled discrete orthogonalization $Q^* Q = m I_{n+1}$, Arnoldi relation
   $M_\ell(X) Q_{-} = Q H$, Gram–Schmidt inner-product and residual-norm step equations,
   nonvanishing subdiagonals, and column-space coincidence with `confluentVandermonde`.
2. **Recursive Arnoldi Basis Polynomials & Evaluation Matrix (`arnoldiBasisPoly`,
   `confluentEvalCol`, `confluentEvalMatrix`)**: Hessenberg recurrence, multiplicative identity
   $X p_k(X) = \sum_{j=0}^k h_{j,k} p_j(X) + h_{k+1,k} p_{k+1}(X)$, degree/leading-coefficient
   formulas, Brubeck–Trefethen derivative recurrences, $W_{(r, i), k} = p_k^{(r)}(s_i)$,
   uniqueness under $M_\ell(S) W_{-} = W H$, triangular change-of-basis matrices $R$ and $R^{-1}$,
   and the cubic Hermite benchmark.

## Source correspondence

- `vand.tex` (`arXiv:2207.01852v1`), Section 1 (lines 139–170,
  181–195) and Section 9 (lines 496–505).

## Formalization notes

None.
-/

public section

open scoped Matrix
open Polynomial

namespace Papers.arxiv_2207_01852

private lemma tallHessenberg_col_sum {R : Type*} [Semiring R] {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin n) R}
    (hHess : ∀ (r : Fin (n + 1)) (c : Fin n), (c : ℕ) + 1 < (r : ℕ) → H r c = 0)
    (f : Fin (n + 1) → R) (k : Fin n) :
    ∑ r : Fin (n + 1), f r * H r k =
      f k.succ * H k.succ k +
        ∑ j : Fin ((k : ℕ) + 1),
          f (Fin.castLE (by omega) j) * H (Fin.castLE (by omega) j) k := by
  let S_le : Finset (Fin (n + 1)) :=
    Finset.univ.map ⟨Fin.castLE (by omega : (k : ℕ) + 1 ≤ n + 1), Fin.castLE_injective _⟩
  have hmem_le : ∀ r : Fin (n + 1), r ∈ S_le ↔ (r : ℕ) ≤ (k : ℕ) := fun r ↦ by
    simp only [S_le, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Nat.lt_succ_iff.mp j.2,
      fun hr ↦ ⟨⟨(r : ℕ), Nat.lt_succ_of_le hr⟩, Fin.ext rfl⟩⟩
  have hnot_mem : k.succ ∉ S_le := by rw [hmem_le, Fin.val_succ]; omega
  have hsub : ∑ r ∈ insert k.succ S_le, f r * H r k = ∑ r : Fin (n + 1), f r * H r k :=
    Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by
      simp only [Finset.mem_insert, hmem_le, not_or] at hr
      have hne : (r : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hr.1 (Fin.ext h)
      rw [hHess r k (by omega), mul_zero]
  rw [← hsub, Finset.sum_insert hnot_mem, Finset.sum_map]; rfl

/-! ### 1. Confluent Arnoldi Process (`polyfitAh`) -/

section ConfluentArnoldi
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Euclidean initial vector $(e; 0; \dots; 0) \in \ell^2((\ell + 1) \times m, \mathbb{K})$. -/
def confluentInitEucl (m ℓ : ℕ) : EuclideanSpace 𝕜 (Fin (ℓ + 1) × Fin m) :=
  WithLp.toLp 2 (confluentInitVec m ℓ)

theorem confluentInitEucl_def (m ℓ : ℕ) :
    confluentInitEucl (𝕜 := 𝕜) m ℓ = WithLp.toLp 2 (confluentInitVec m ℓ) := by rfl

@[simp, grind =] theorem ofLp_confluentInitEucl (m ℓ : ℕ) :
    (confluentInitEucl (𝕜 := 𝕜) m ℓ).ofLp = confluentInitVec m ℓ := by rfl

/-- The Euclidean norm of `confluentInitEucl m ℓ` is $\sqrt{m}$. -/
@[simp, grind =] theorem norm_confluentInitEucl (m ℓ : ℕ) :
    ‖confluentInitEucl (𝕜 := 𝕜) m ℓ‖ = Real.sqrt m := by
  rw [PiLp.norm_eq_of_L2]; congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr0; have hne : (r : ℕ) ≠ 0 := fun h ↦ hr0 (Fin.ext h); simp [hne]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Non-breakdown criterion written in terms of `confluentInitEucl`. -/
theorem finrank_krylovSubspace_confluentInitEucl [DecidableEq 𝕜] {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hcard : n + 1 ≤ (ℓ + 1) * (Finset.univ.image x).card) :
    Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1 :=
  finrank_krylovSubspace_confluentKrylovOp hcard

/-- $\sqrt{m}$-scaled confluent Arnoldi basis matrix $Q$ (`polyfitAh`), $Q^* Q = m I_{n + 1}$. -/
noncomputable def confluentArnoldiQ {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ) :
    Matrix (Fin (ℓ + 1) × Fin m) (Fin (n + 1)) 𝕜 :=
  (Real.sqrt m : 𝕜) • Matrix.arnoldiQ (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1)

theorem confluentArnoldiQ_def {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ) :
    confluentArnoldiQ x n ℓ =
      (Real.sqrt m : 𝕜) •
        Matrix.arnoldiQ (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1) := by rfl

@[simp, grind =] theorem confluentArnoldiQ_apply {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ)
    (p : Fin (ℓ + 1) × Fin m) (k : Fin (n + 1)) :
    confluentArnoldiQ x n ℓ p k =
      (Real.sqrt m : 𝕜) *
        (Matrix.arnoldiVec (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (k : ℕ)).ofLp p := by
  simp [confluentArnoldiQ_def]

/-- Rectangular $(n + 1) \times n$ upper-Hessenberg matrix $H$ from confluent Arnoldi. -/
noncomputable def confluentArnoldiH {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ) :
    Matrix (Fin (n + 1)) (Fin n) 𝕜 :=
  (Matrix.arnoldiH (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1)).firstCols

theorem confluentArnoldiH_def {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ) :
    confluentArnoldiH x n ℓ =
      (Matrix.arnoldiH (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1)).firstCols := by
  rfl

@[simp, grind =] theorem confluentArnoldiH_apply {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ)
    (s : Fin (n + 1)) (c : Fin n) :
    confluentArnoldiH x n ℓ s c =
      Matrix.arnoldiH (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1) s c.castSucc := by
  rw [confluentArnoldiH_def, Matrix.firstCols_apply]

/-- Initial column of `confluentArnoldiQ`: $Q_{\bullet, 0} = (e; 0; \dots; 0)$. -/
theorem confluentArnoldiQ_col_zero {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ) :
    (fun p ↦ confluentArnoldiQ x n ℓ p 0) = confluentInitVec m ℓ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext ⟨_, i⟩; exact i.elim0
  · ext p
    have hsqrt_ne : (Real.sqrt m : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
    rw [confluentArnoldiQ_apply, Fin.val_zero, Matrix.arnoldiVec_zero, norm_confluentInitEucl,
      PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul,
      ofLp_confluentInitEucl]

/-- Unconditional confluent Arnoldi relation $M_\ell(X) Q_{-} = Q H$ for all $m, n, \ell$. -/
theorem confluentKrylovOp_mul_firstCols_confluentArnoldiQ {m : ℕ} (x : Fin m → 𝕜) (n ℓ : ℕ) :
    confluentKrylovOp x ℓ * (confluentArnoldiQ x n ℓ).firstCols =
      confluentArnoldiQ x n ℓ * confluentArnoldiH x n ℓ := by
  have hfirst : confluentKrylovOp x ℓ *
        (Matrix.arnoldiQ (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1)).firstCols =
      Matrix.arnoldiQ (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1) *
        confluentArnoldiH x n ℓ := by
    rw [mul_firstCols, Matrix.mul_arnoldiQ_eq _ _ (n + 1)]
    ext p k; simp [Matrix.add_apply, Matrix.firstCols_apply, Matrix.mul_apply, k.2.ne]
  have hsmul : (confluentArnoldiQ x n ℓ).firstCols =
      (Real.sqrt m : 𝕜) •
        (Matrix.arnoldiQ (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1)).firstCols := by
    ext p k
    rw [Matrix.firstCols_apply, confluentArnoldiQ_def, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.firstCols_apply]
  rw [hsmul, Matrix.mul_smul, hfirst, confluentArnoldiQ_def, Matrix.smul_mul]

/-- Tall upper-Hessenberg property of `confluentArnoldiH`: entries below the subdiagonal vanish. -/
theorem confluentArnoldiH_apply_of_gt_succ {m n ℓ : ℕ} (x : Fin m → 𝕜) {s : Fin (n + 1)}
    {c : Fin n} (h : (c : ℕ) + 1 < (s : ℕ)) : confluentArnoldiH x n ℓ s c = 0 := by
  rw [confluentArnoldiH_apply]; exact Matrix.arnoldiH_apply_of_gt_succ _ _ h

/-- Each subdiagonal entry $H_{k + 1, k}$ of `confluentArnoldiH` equals `Matrix.arnoldiSubdiag`. -/
@[grind =] theorem confluentArnoldiH_succ_eq_arnoldiSubdiag {m n ℓ : ℕ} (x : Fin m → 𝕜)
    (k : Fin n) :
    confluentArnoldiH x n ℓ k.succ k =
      (Matrix.arnoldiSubdiag (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (k : ℕ) : 𝕜) := by
  rw [confluentArnoldiH_apply, Matrix.arnoldiH_apply_subdiag _ _ rfl, Fin.val_castSucc]

/-- Under non-breakdown $\dim_{\mathbb{K}} \mathcal{K}_{n+1}(M_\ell(X), v) = n + 1$, $1 \le m$. -/
theorem one_le_of_finrank_krylovSubspace_confluentInitEucl {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) : 1 ≤ m := by
  have hv := ((Matrix.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero (Nat.succ_pos n)).mp
    hdim).1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso; apply hv; ext ⟨_, i⟩; exact i.elim0
  · exact hm

/-- Under non-breakdown, `confluentArnoldiQ` satisfies $Q^* Q = m I_{n + 1}$. -/
theorem conjTranspose_confluentArnoldiQ_mul_self {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) :
    (confluentArnoldiQ x n ℓ)ᴴ * confluentArnoldiQ x n ℓ = (m : 𝕜) • 1 := by
  rw [confluentArnoldiQ_def, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_arnoldiQ_mul_self hdim]
  congr 1; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg m)

/-- Under non-breakdown, every subdiagonal residual norm `arnoldiSubdiag` ($k < n$) is positive. -/
theorem arnoldiSubdiag_confluentKrylovOp_pos {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) (k : Fin n) :
    0 < Matrix.arnoldiSubdiag (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (k : ℕ) :=
  Matrix.arnoldiSubdiag_pos_of_lt hdim (Nat.add_lt_add_right k.2 1)

/-- Under non-breakdown, every subdiagonal entry $H_{k + 1, k}$ of `confluentArnoldiH` is
nonzero. -/
theorem confluentArnoldiH_succ_ne_zero {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) (k : Fin n) :
    confluentArnoldiH x n ℓ k.succ k ≠ 0 := by
  rw [confluentArnoldiH_succ_eq_arnoldiSubdiag, RCLike.ofReal_ne_zero]
  exact (arnoldiSubdiag_confluentKrylovOp_pos hdim k).ne'

/-- Under non-breakdown, `confluentArnoldiQ x n ℓ` and `confluentVandermonde x n ℓ` have identical
column spaces. -/
theorem range_mulVecLin_confluentArnoldiQ_eq {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) :
    LinearMap.range (confluentArnoldiQ x n ℓ).mulVecLin =
      LinearMap.range (confluentVandermonde x n ℓ).mulVecLin := by
  have hm : 1 ≤ m := one_le_of_finrank_krylovSubspace_confluentInitEucl hdim
  have hsqrt_ne : (Real.sqrt m : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  have hrange_smul : LinearMap.range (confluentArnoldiQ x n ℓ).mulVecLin =
      LinearMap.range
        (Matrix.arnoldiQ (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1)).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, confluentArnoldiQ_def,
      Matrix.smul_mulVec]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨(Real.sqrt m : 𝕜) • u, by rwa [Matrix.mulVec_smul]⟩,
      fun ⟨u, hu⟩ ↦ ⟨(Real.sqrt m : 𝕜)⁻¹ • u, ?_⟩⟩
    rw [Matrix.mulVec_smul, smul_inv_smul₀ hsqrt_ne, hu]
  rw [hrange_smul, Matrix.range_mulVecLin]
  change Submodule.span 𝕜
      (Set.range fun r : Fin (n + 1) ↦ fun p ↦
        Matrix.arnoldiQ (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (n + 1) p r) = _
  rw [Matrix.span_col_arnoldiQ_eq_krylovSubspace hdim, ofLp_confluentInitEucl,
    ← range_mulVecLin_confluentVandermonde_eq_krylovSubspace]

/-- Under non-breakdown, `(confluentArnoldiQ x n ℓ).mulVec` is injective. -/
theorem mulVec_confluentArnoldiQ_injective {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1) :
    Function.Injective (confluentArnoldiQ x n ℓ).mulVec := by
  have hm : 1 ≤ m := one_le_of_finrank_krylovSubspace_confluentInitEucl hdim
  have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  intro u v huv
  have hmul := congr_arg (confluentArnoldiQ x n ℓ)ᴴ.mulVec huv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    conjTranspose_confluentArnoldiQ_mul_self hdim, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
  exact smul_right_injective _ hm_ne hmul

/-- Inner-product formula for Hessenberg entries in `polyfitAh`:
$H_{j, k} = m^{-1} Q_{\bullet, j}^* (M_\ell(X) Q_{\bullet, k})$. -/
theorem confluentArnoldiH_entry_eq_inner {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1)
    (j : Fin (n + 1)) (k : Fin n) :
    confluentArnoldiH x n ℓ j k =
      (m : 𝕜)⁻¹ *
        star (fun p ↦ confluentArnoldiQ x n ℓ p j) ⬝ᵥ
          (confluentKrylovOp x ℓ *ᵥ fun p ↦ confluentArnoldiQ x n ℓ p k.castSucc) := by
  have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.one_le_iff_ne_zero.mp (one_le_of_finrank_krylovSubspace_confluentInitEucl hdim))
  have hmat : (confluentArnoldiQ x n ℓ)ᴴ *
      (confluentKrylovOp x ℓ * (confluentArnoldiQ x n ℓ).firstCols) =
      (m : 𝕜) • confluentArnoldiH x n ℓ := by
    rw [confluentKrylovOp_mul_firstCols_confluentArnoldiQ, ← Matrix.mul_assoc,
      conjTranspose_confluentArnoldiQ_mul_self hdim, Matrix.smul_mul, Matrix.one_mul]
  have hentry := congr_fun (congr_fun hmat j) k
  have hlhs : ((confluentArnoldiQ x n ℓ)ᴴ *
      (confluentKrylovOp x ℓ * (confluentArnoldiQ x n ℓ).firstCols)) j k =
      star (fun p ↦ confluentArnoldiQ x n ℓ p j) ⬝ᵥ
        (confluentKrylovOp x ℓ *ᵥ fun p ↦ confluentArnoldiQ x n ℓ p k.castSucc) := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.firstCols_apply]
  rw [hlhs, Matrix.smul_apply, smul_eq_mul] at hentry
  rw [hentry, inv_mul_cancel_left₀ hm_ne]

/-- Unnormalized Gram–Schmidt residual step in `polyfitAh`. -/
theorem confluentArnoldiH_succ_mul_col_succ {m n ℓ : ℕ} (x : Fin m → 𝕜) (k : Fin n) :
    confluentArnoldiH x n ℓ k.succ k • (fun p ↦ confluentArnoldiQ x n ℓ p k.succ) =
      confluentKrylovOp x ℓ *ᵥ (fun p ↦ confluentArnoldiQ x n ℓ p k.castSucc) -
        ∑ j : Fin ((k : ℕ) + 1),
          confluentArnoldiH x n ℓ (Fin.castLE (by omega) j) k •
            (fun p ↦ confluentArnoldiQ x n ℓ p (Fin.castLE (by omega) j)) := by
  ext p
  have hcol := congr_fun (congr_fun (confluentKrylovOp_mul_firstCols_confluentArnoldiQ x n ℓ) p) k
  have hlhs : (confluentKrylovOp x ℓ * (confluentArnoldiQ x n ℓ).firstCols) p k =
      (confluentKrylovOp x ℓ *ᵥ fun q ↦ confluentArnoldiQ x n ℓ q k.castSucc) p := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.firstCols_apply]
  rw [hlhs, Matrix.mul_apply,
    tallHessenberg_col_sum (fun _ _ h ↦ confluentArnoldiH_apply_of_gt_succ x h)
      (fun r ↦ confluentArnoldiQ x n ℓ p r) k] at hcol
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
  rw [mul_comm (confluentArnoldiH x n ℓ k.succ k)]
  have hsum : ∑ j : Fin ((k : ℕ) + 1),
      confluentArnoldiH x n ℓ (Fin.castLE (by omega) j) k *
        confluentArnoldiQ x n ℓ p (Fin.castLE (by omega) j) =
      ∑ j : Fin ((k : ℕ) + 1),
        confluentArnoldiQ x n ℓ p (Fin.castLE (by omega) j) *
          confluentArnoldiH x n ℓ (Fin.castLE (by omega) j) k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum, eq_sub_of_add_eq hcol.symm]

/-- Subdiagonal residual-norm formula in `polyfitAh`: $\|q\|_2 / \sqrt{m} = h_{k + 1, k}$. -/
theorem confluentArnoldiH_succ_eq_norm_div_sqrt {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (confluentInitEucl m ℓ) (n + 1)) = n + 1)
    (k : Fin n) :
    ‖WithLp.toLp 2 (confluentKrylovOp x ℓ *ᵥ (fun p ↦ confluentArnoldiQ x n ℓ p k.castSucc) -
      ∑ j : Fin ((k : ℕ) + 1),
        confluentArnoldiH x n ℓ (Fin.castLE (by omega) j) k •
          (fun p ↦ confluentArnoldiQ x n ℓ p (Fin.castLE (by omega) j)))‖ / Real.sqrt m =
      Matrix.arnoldiSubdiag (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (k : ℕ) := by
  have hm : 1 ≤ m := one_le_of_finrank_krylovSubspace_confluentInitEucl hdim
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hcol_vec : WithLp.toLp 2 (fun p ↦ confluentArnoldiQ x n ℓ p k.succ) =
      (Real.sqrt m : 𝕜) •
        Matrix.arnoldiVec (confluentKrylovOp x ℓ) (confluentInitEucl m ℓ) (k.succ : ℕ) := by
    ext p; rw [PiLp.smul_apply, smul_eq_mul]; exact confluentArnoldiQ_apply x n ℓ p k.succ
  rw [← confluentArnoldiH_succ_mul_col_succ, WithLp.toLp_smul, norm_smul, hcol_vec, norm_smul,
    (Matrix.orthonormal_arnoldiVec hdim).1 k.succ, mul_one,
    confluentArnoldiH_succ_eq_arnoldiSubdiag, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg (Matrix.arnoldiSubdiag_nonneg _ _ _), abs_of_pos hsqrt_pos,
    mul_div_cancel_right₀ _ hsqrt_pos.ne']

end ConfluentArnoldi

/-! ### 2. Recursive Arnoldi Basis Polynomials and Evaluation Matrix (`polyvalAh`) -/

section BasisAndEval
variable {K : Type*} [Field K]

private lemma fin_strong_induction {n : ℕ} {P : Fin (n + 1) → Prop} (h0 : P 0)
    (hs : ∀ k : Fin n, P k.castSucc →
      (∀ j : Fin ((k : ℕ) + 1), P (Fin.castLE (by omega) j)) → P k.succ)
    (k : Fin (n + 1)) : P k := by
  suffices ∀ m : ℕ, ∀ k : Fin (n + 1), (k : ℕ) = m → P k from this (k : ℕ) k rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hkm; cases k using Fin.cases with
    | zero => exact h0
    | succ k' =>
      subst hkm
      exact hs k' (ih (k' : ℕ) (by simp) k'.castSucc rfl)
        fun j ↦ ih (j : ℕ) (by simp [j.2]) (Fin.castLE (by omega) j) rfl

/-- Recursive Arnoldi basis polynomials $(p_k)_{0 \le k \le n}$ in $K[X]$ associated to $H$. -/
noncomputable def arnoldiBasisPoly {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K)
    (k : Fin (n + 1)) : K[X] :=
  if hk : (k : ℕ) = 0 then 1
  else
    let k' : Fin n := ⟨(k : ℕ) - 1, by omega⟩
    Polynomial.C (H k'.succ k')⁻¹ *
      (Polynomial.X * arnoldiBasisPoly H k'.castSucc -
        ∑ j : Fin ((k' : ℕ) + 1),
          Polynomial.C (H (Fin.castLE (by omega) j) k') *
            arnoldiBasisPoly H (Fin.castLE (by omega) j))
termination_by (k : ℕ)
decreasing_by
  · exact Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos
  · exact Nat.lt_of_lt_of_le j.2 (Nat.le_of_eq (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)))

@[simp, grind =] theorem arnoldiBasisPoly_zero {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K) :
    arnoldiBasisPoly H 0 = 1 := by rw [arnoldiBasisPoly]; simp

@[simp, grind =] theorem arnoldiBasisPoly_succ {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K)
    (k : Fin n) :
    arnoldiBasisPoly H k.succ =
      Polynomial.C (H k.succ k)⁻¹ *
        (Polynomial.X * arnoldiBasisPoly H k.castSucc -
          ∑ j : Fin ((k : ℕ) + 1),
            Polynomial.C (H (Fin.castLE (by omega) j) k) *
              arnoldiBasisPoly H (Fin.castLE (by omega) j)) := by
  conv_lhs => rw [arnoldiBasisPoly]
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel]; rfl

/-- Multiplicative Hessenberg recurrence for `arnoldiBasisPoly` (Section 9):
$X p_k(X) = \sum_{j = 0}^k h_{j, k} p_j(X) + h_{k + 1, k} p_{k + 1}(X)$. -/
theorem X_mul_arnoldiBasisPoly_eq {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin n) K}
    (hH : ∀ k : Fin n, H k.succ k ≠ 0) (k : Fin n) :
    Polynomial.X * arnoldiBasisPoly H k.castSucc =
      (∑ j : Fin ((k : ℕ) + 1),
        Polynomial.C (H (Fin.castLE (by omega) j) k) *
          arnoldiBasisPoly H (Fin.castLE (by omega) j)) +
        Polynomial.C (H k.succ k) * arnoldiBasisPoly H k.succ := by
  rw [arnoldiBasisPoly_succ, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (hH k),
    Polynomial.C_1, one_mul, add_sub_cancel]

/-- Column $k$ of the confluent Arnoldi evaluation matrix $W$ (`polyvalAh`) on grid $s$. -/
def confluentEvalCol {n M : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K) (s : Fin M → K) (ℓ : ℕ)
    (k : Fin (n + 1)) : Fin (ℓ + 1) × Fin M → K :=
  if hk : (k : ℕ) = 0 then confluentInitVec M ℓ
  else
    let k' : Fin n := ⟨(k : ℕ) - 1, by omega⟩
    (H k'.succ k')⁻¹ •
      (confluentKrylovOp s ℓ *ᵥ confluentEvalCol H s ℓ k'.castSucc -
        ∑ j : Fin ((k' : ℕ) + 1),
          H (Fin.castLE (by omega) j) k' •
            confluentEvalCol H s ℓ (Fin.castLE (by omega) j))
termination_by (k : ℕ)
decreasing_by
  · exact Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos
  · exact Nat.lt_of_lt_of_le j.2 (Nat.le_of_eq (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)))

@[simp, grind =] theorem confluentEvalCol_zero {n M : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K)
    (s : Fin M → K) (ℓ : ℕ) : confluentEvalCol H s ℓ 0 = confluentInitVec M ℓ := by
  rw [confluentEvalCol]; simp

@[simp, grind =] theorem confluentEvalCol_succ {n M : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K)
    (s : Fin M → K) (ℓ : ℕ) (k : Fin n) :
    confluentEvalCol H s ℓ k.succ =
      (H k.succ k)⁻¹ •
        (confluentKrylovOp s ℓ *ᵥ confluentEvalCol H s ℓ k.castSucc -
          ∑ j : Fin ((k : ℕ) + 1),
            H (Fin.castLE (by omega) j) k •
              confluentEvalCol H s ℓ (Fin.castLE (by omega) j)) := by
  conv_lhs => rw [confluentEvalCol]
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel]; rfl

/-- Confluent Arnoldi evaluation matrix $W \in M_{((\ell + 1) \times M) \times (n + 1)}(K)$
(`polyvalAh`). -/
def confluentEvalMatrix {n M : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K) (s : Fin M → K)
    (ℓ : ℕ) : Matrix (Fin (ℓ + 1) × Fin M) (Fin (n + 1)) K :=
  Matrix.of fun p k ↦ confluentEvalCol H s ℓ k p

theorem confluentEvalMatrix_def {n M : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K) (s : Fin M → K)
    (ℓ : ℕ) : confluentEvalMatrix H s ℓ = Matrix.of fun p k ↦ confluentEvalCol H s ℓ k p := by rfl

@[simp, grind =] theorem confluentEvalMatrix_apply {n M : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) (s : Fin M → K) (ℓ : ℕ) (p : Fin (ℓ + 1) × Fin M)
    (k : Fin (n + 1)) : confluentEvalMatrix H s ℓ p k = confluentEvalCol H s ℓ k p := by rfl

/-- Unconditional degree bound $\deg(p_k) \le k$ for `arnoldiBasisPoly`. -/
theorem natDegree_arnoldiBasisPoly_le {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K)
    (k : Fin (n + 1)) : (arnoldiBasisPoly H k).natDegree ≤ (k : ℕ) := by
  induction k using fin_strong_induction with
  | h0 => simp
  | hs k' hk' hj =>
    rw [arnoldiBasisPoly_succ, Fin.val_succ]
    refine (Polynomial.natDegree_C_mul_le _ _).trans <|
      (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hX := Polynomial.natDegree_X_le (R := K)
      simp only [Fin.val_castSucc] at hk'; omega
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((hj j).trans (Nat.le_of_lt (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp j.2))))

/-- Every `arnoldiBasisPoly H k` lies in `Polynomial.degreeLE K n`. -/
theorem arnoldiBasisPoly_mem_degreeLE {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K)
    (k : Fin (n + 1)) : arnoldiBasisPoly H k ∈ Polynomial.degreeLE K n :=
  Polynomial.mem_degreeLE.mpr <| Polynomial.natDegree_le_iff_degree_le.mp <|
    (natDegree_arnoldiBasisPoly_le H k).trans (Nat.lt_succ_iff.mp k.2)

private lemma degree_arnoldiSum_lt {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin n) K} (k' : Fin n)
    (hdeg : ∀ j : Fin ((k' : ℕ) + 1),
      (arnoldiBasisPoly H (Fin.castLE (by omega) j)).degree = ((j : ℕ) : WithBot ℕ)) :
    (∑ j : Fin ((k' : ℕ) + 1),
        Polynomial.C (H (Fin.castLE (by omega) j) k') *
          arnoldiBasisPoly H (Fin.castLE (by omega) j)).degree <
      (((k' : ℕ) + 1 : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j _
  have hC : (Polynomial.C (H (Fin.castLE (by omega) j) k') *
      arnoldiBasisPoly H (Fin.castLE (by omega) j)).degree ≤
      (arnoldiBasisPoly H (Fin.castLE (by omega) j)).degree :=
    (Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add_left Polynomial.degree_C_le _)
  exact hC.trans_lt (by rw [hdeg j]; exact WithBot.coe_lt_coe.mpr j.2)

/-- Under nonvanishing subdiagonals $h_{k+1, k} \ne 0$, `arnoldiBasisPoly H k` has exact degree
`k` in `WithBot ℕ`. -/
theorem degree_arnoldiBasisPoly {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin n) K}
    (hH : ∀ k : Fin n, H k.succ k ≠ 0) (k : Fin (n + 1)) :
    (arnoldiBasisPoly H k).degree = ((k : ℕ) : WithBot ℕ) := by
  induction k using fin_strong_induction with
  | h0 => simp
  | hs k' hk' hj =>
    rw [arnoldiBasisPoly_succ, Polynomial.degree_C_mul (inv_ne_zero (hH k'))]
    have hdeg_X : (Polynomial.X * arnoldiBasisPoly H k'.castSucc).degree =
        (((k' : ℕ) + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_X, hk', Fin.val_castSucc]
      exact_mod_cast Nat.add_comm 1 (k' : ℕ)
    have hdeg_sum := hdeg_X.symm ▸ degree_arnoldiSum_lt k' hj
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_sum, hdeg_X, Fin.val_succ]

/-- Under nonvanishing subdiagonals, `(arnoldiBasisPoly H k).natDegree = k`. -/
theorem natDegree_arnoldiBasisPoly {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin n) K}
    (hH : ∀ k : Fin n, H k.succ k ≠ 0) (k : Fin (n + 1)) :
    (arnoldiBasisPoly H k).natDegree = (k : ℕ) :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_arnoldiBasisPoly hH k)

/-- Under nonvanishing subdiagonals, every `arnoldiBasisPoly H k` is nonzero. -/
theorem arnoldiBasisPoly_ne_zero {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin n) K}
    (hH : ∀ k : Fin n, H k.succ k ≠ 0) (k : Fin (n + 1)) : arnoldiBasisPoly H k ≠ 0 := by
  intro h0; have hd := degree_arnoldiBasisPoly hH k
  rw [h0, Polynomial.degree_zero] at hd; exact WithBot.bot_ne_coe hd

/-- Leading coefficient formula $\mathrm{lc}(p_k) = \prod_{i < k} h_{i+1, i}^{-1}$. -/
theorem leadingCoeff_arnoldiBasisPoly {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin n) K}
    (hH : ∀ k : Fin n, H k.succ k ≠ 0) (k : Fin (n + 1)) :
    (arnoldiBasisPoly H k).leadingCoeff =
      ∏ i : Fin (k : ℕ), (H ⟨(i : ℕ) + 1, by omega⟩ ⟨(i : ℕ), by omega⟩)⁻¹ := by
  induction k using Fin.induction with
  | zero =>
    rw [arnoldiBasisPoly_zero, Polynomial.leadingCoeff_one]
    symm; exact Finset.prod_eq_one fun i _ ↦ Fin.elim0 i
  | succ k' ih =>
    rw [arnoldiBasisPoly_succ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have hdeg_X : (Polynomial.X * arnoldiBasisPoly H k'.castSucc).degree =
        (((k' : ℕ) + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_X, degree_arnoldiBasisPoly hH k'.castSucc]
      exact_mod_cast Nat.add_comm 1 (k' : ℕ)
    have hdeg_sum := hdeg_X.symm ▸
      degree_arnoldiSum_lt k' (fun j ↦ degree_arnoldiBasisPoly hH (Fin.castLE (by omega) j))
    rw [Polynomial.leadingCoeff_sub_of_degree_lt hdeg_sum, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_X, one_mul, ih]
    simp only [Fin.val_succ, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    exact mul_comm _ _

/-- First-derivative recurrence for `arnoldiBasisPoly` (Brubeck–Trefethen formula). -/
theorem derivative_arnoldiBasisPoly_succ {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K) (k : Fin n) :
    (arnoldiBasisPoly H k.succ).derivative =
      Polynomial.C (H k.succ k)⁻¹ *
        (arnoldiBasisPoly H k.castSucc +
          Polynomial.X * (arnoldiBasisPoly H k.castSucc).derivative -
          ∑ j : Fin ((k : ℕ) + 1),
            Polynomial.C (H (Fin.castLE (by omega) j) k) *
              (arnoldiBasisPoly H (Fin.castLE (by omega) j)).derivative) := by
  rw [arnoldiBasisPoly_succ, Polynomial.derivative_C_mul, map_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul, map_sum]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ Polynomial.derivative_C_mul _ _

private lemma iterate_derivative_sub (m : ℕ) (p q : K[X]) :
    Polynomial.derivative^[m] (p - q) =
      Polynomial.derivative^[m] p - Polynomial.derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih, map_sub]

/-- General $(r + 1)$-st iterated derivative recurrence for `arnoldiBasisPoly`. -/
theorem iterate_derivative_succ_arnoldiBasisPoly_succ {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) (r : ℕ) (k : Fin n) :
    Polynomial.derivative^[r + 1] (arnoldiBasisPoly H k.succ) =
      Polynomial.C (H k.succ k)⁻¹ *
        ((r + 1) • Polynomial.derivative^[r] (arnoldiBasisPoly H k.castSucc) +
          Polynomial.X * Polynomial.derivative^[r + 1] (arnoldiBasisPoly H k.castSucc) -
          ∑ j : Fin ((k : ℕ) + 1),
            Polynomial.C (H (Fin.castLE (by omega) j) k) *
              Polynomial.derivative^[r + 1] (arnoldiBasisPoly H (Fin.castLE (by omega) j))) := by
  rw [arnoldiBasisPoly_succ, Polynomial.iterate_derivative_C_mul, iterate_derivative_sub,
    iterate_derivative_succ_X_mul, Polynomial.iterate_derivative_sum]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ Polynomial.iterate_derivative_C_mul _ _ _

/-- Column $k$ of `confluentEvalMatrix H s ℓ` equals `confluentEvalVec` of `arnoldiBasisPoly`. -/
theorem confluentEvalCol_eq_confluentEvalVec {n M : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K)
    (s : Fin M → K) (ℓ : ℕ) (k : Fin (n + 1)) :
    confluentEvalCol H s ℓ k = confluentEvalVec s ℓ (arnoldiBasisPoly H k) := by
  induction k using fin_strong_induction with
  | h0 => simp
  | hs k' hk' hj =>
    rw [confluentEvalCol_succ, arnoldiBasisPoly_succ, confluentEvalVec_C_mul, confluentEvalVec_sub,
      hk', confluentKrylovOp_mulVec_confluentEvalVec]
    congr 2
    ext ⟨r, i⟩
    simp only [confluentEvalVec_apply, Polynomial.iterate_derivative_sum,
      Polynomial.eval_finsetSum, Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hj j, confluentEvalVec_apply]

/-- Entrywise evaluation formula $W_{(r, i), k} = p_k^{(r)}(s_i)$. -/
theorem confluentEvalMatrix_apply_eq_eval_iterate_derivative {n M : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) (s : Fin M → K) (ℓ : ℕ) (r : Fin (ℓ + 1)) (i : Fin M)
    (k : Fin (n + 1)) :
    confluentEvalMatrix H s ℓ (r, i) k =
      (Polynomial.derivative^[(r : ℕ)] (arnoldiBasisPoly H k)).eval (s i) := by
  rw [confluentEvalMatrix_apply, confluentEvalCol_eq_confluentEvalVec, confluentEvalVec_apply]

/-- Multiplying `confluentEvalMatrix H s ℓ` by $d$ evaluates $\sum_k d_k p_k$ and derivatives. -/
theorem confluentEvalMatrix_mulVec_apply {n M : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K)
    (s : Fin M → K) (ℓ : ℕ) (d : Fin (n + 1) → K) (r : Fin (ℓ + 1)) (i : Fin M) :
    (confluentEvalMatrix H s ℓ *ᵥ d) (r, i) =
      (Polynomial.derivative^[(r : ℕ)]
        (∑ k : Fin (n + 1), Polynomial.C (d k) * arnoldiBasisPoly H k)).eval (s i) := by
  simp only [Matrix.mulVec, dotProduct, confluentEvalMatrix_apply_eq_eval_iterate_derivative]
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- `confluentEvalMatrix H s ℓ` satisfies $M_\ell(S) W_{-} = W H$ for unreduced Hessenberg $H$. -/
theorem confluentKrylovOp_mul_firstCols_confluentEvalMatrix {n M : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin n) K} (hH : ∀ k : Fin n, H k.succ k ≠ 0)
    (hHess : ∀ (r : Fin (n + 1)) (c : Fin n), (c : ℕ) + 1 < (r : ℕ) → H r c = 0)
    (s : Fin M → K) (ℓ : ℕ) :
    confluentKrylovOp s ℓ * (confluentEvalMatrix H s ℓ).firstCols =
      confluentEvalMatrix H s ℓ * H := by
  ext p k
  have hcol : confluentKrylovOp s ℓ *ᵥ confluentEvalCol H s ℓ k.castSucc =
      H k.succ k • confluentEvalCol H s ℓ k.succ +
        ∑ j : Fin ((k : ℕ) + 1),
          H (Fin.castLE (by omega) j) k • confluentEvalCol H s ℓ (Fin.castLE (by omega) j) := by
    rw [confluentEvalCol_succ, smul_inv_smul₀ (hH k), sub_add_cancel]
  have hlhs : (confluentKrylovOp s ℓ * (confluentEvalMatrix H s ℓ).firstCols) p k =
      (confluentKrylovOp s ℓ *ᵥ confluentEvalCol H s ℓ k.castSucc) p := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.firstCols_apply]
  rw [hlhs, congr_fun hcol p, Matrix.mul_apply,
    tallHessenberg_col_sum hHess (fun r ↦ confluentEvalMatrix H s ℓ p r) k]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    confluentEvalMatrix_apply]
  exact congr_arg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Uniqueness of the tall-Hessenberg evaluation matrix satisfying $M_\ell(S) M_{-} = M H$. -/
theorem eq_confluentEvalMatrix_of_mul_firstCols_eq {n M_pts : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin n) K} (hH : ∀ k : Fin n, H k.succ k ≠ 0)
    (hHess : ∀ (r : Fin (n + 1)) (c : Fin n), (c : ℕ) + 1 < (r : ℕ) → H r c = 0)
    {s : Fin M_pts → K} {ℓ : ℕ} {M : Matrix (Fin (ℓ + 1) × Fin M_pts) (Fin (n + 1)) K}
    (hcol0 : ∀ p, M p 0 = confluentInitVec M_pts ℓ p)
    (hmul : confluentKrylovOp s ℓ * M.firstCols = M * H) :
    M = confluentEvalMatrix H s ℓ := by
  suffices ∀ k : Fin (n + 1), (fun p ↦ M p k) = confluentEvalCol H s ℓ k by
    ext p k; exact congr_fun (this k) p
  intro k; induction k using fin_strong_induction with
  | h0 => simpa using funext hcol0
  | hs k' hk' hj =>
    rw [confluentEvalCol_succ]; ext p
    have hrel := congr_fun (congr_fun hmul p) k'
    have hlhs : (confluentKrylovOp s ℓ * M.firstCols) p k' =
        (confluentKrylovOp s ℓ *ᵥ fun q ↦ M q k'.castSucc) p := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.firstCols_apply]
    rw [hlhs, Matrix.mul_apply, tallHessenberg_col_sum hHess (fun r ↦ M p r) k', hk'] at hrel
    have hsum_eq :
        (∑ j : Fin ((k' : ℕ) + 1),
          M p (Fin.castLE (by omega) j) * H (Fin.castLE (by omega) j) k') =
        ∑ j : Fin ((k' : ℕ) + 1),
          H (Fin.castLE (by omega) j) k' *
            confluentEvalCol H s ℓ (Fin.castLE (by omega) j) p :=
      Finset.sum_congr rfl fun j _ ↦ by rw [congr_fun (hj j) p, mul_comm]
    rw [hsum_eq] at hrel
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
    calc
      M p k'.succ = (H k'.succ k')⁻¹ * (M p k'.succ * H k'.succ k') := by field_simp [hH k']
      _ = _ := by rw [eq_sub_of_add_eq hrel.symm]

/-- Upper-triangular coefficient matrix $R$ mapping Arnoldi to monomial coordinates. -/
noncomputable def arnoldiToMonomialMatrix {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun j k ↦ (arnoldiBasisPoly H k).coeff (j : ℕ)

theorem arnoldiToMonomialMatrix_def {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K) :
    arnoldiToMonomialMatrix H =
      Matrix.of fun (j k : Fin (n + 1)) ↦ (arnoldiBasisPoly H k).coeff (j : ℕ) := by rfl

@[simp, grind =] theorem arnoldiToMonomialMatrix_apply {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) (j k : Fin (n + 1)) :
    arnoldiToMonomialMatrix H j k = (arnoldiBasisPoly H k).coeff (j : ℕ) := by rfl

/-- Inverse upper-triangular change-of-basis matrix $R^{-1}$. -/
noncomputable def monomialToArnoldiMatrix {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  (arnoldiToMonomialMatrix H)⁻¹

theorem monomialToArnoldiMatrix_def {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin n) K) :
    monomialToArnoldiMatrix H = (arnoldiToMonomialMatrix H)⁻¹ := by rfl

theorem isUpperTriangular_arnoldiToMonomialMatrix {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) : (arnoldiToMonomialMatrix H).IsUpperTriangular :=
  Matrix.matrixOfPolynomials_isUpperTriangular (arnoldiBasisPoly H)
    (natDegree_arnoldiBasisPoly_le H)

/-- Universal factorization $W = V_{\mathrm{conf}} R$. -/
theorem confluentEvalMatrix_eq_confluentVandermonde_mul {n M : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin n) K) (s : Fin M → K) (ℓ : ℕ) :
    confluentEvalMatrix H s ℓ = confluentVandermonde s n ℓ * arnoldiToMonomialMatrix H := by
  ext p k
  have hcol := confluentVandermonde_mulVec_polyCoeffVec s ℓ (arnoldiBasisPoly_mem_degreeLE H k)
  rw [confluentEvalMatrix_apply, confluentEvalCol_eq_confluentEvalVec, ← hcol]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem isUnit_arnoldiToMonomialMatrix {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin n) K}
    (hH : ∀ k : Fin n, H k.succ k ≠ 0) : IsUnit (arnoldiToMonomialMatrix H) := by
  rw [(arnoldiToMonomialMatrix H).isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    (isUpperTriangular_arnoldiToMonomialMatrix H).det_ne_zero_iff]
  intro k
  rw [Matrix.diag_apply, arnoldiToMonomialMatrix_apply, ← natDegree_arnoldiBasisPoly hH k,
    Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr (arnoldiBasisPoly_ne_zero hH k)

theorem arnoldiToMonomialMatrix_mul_monomialToArnoldiMatrix {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin n) K} (hH : ∀ k : Fin n, H k.succ k ≠ 0) :
    arnoldiToMonomialMatrix H * monomialToArnoldiMatrix H = 1 :=
  Matrix.mul_nonsing_inv _
    ((arnoldiToMonomialMatrix H).isUnit_iff_isUnit_det.mp (isUnit_arnoldiToMonomialMatrix hH))

theorem monomialToArnoldiMatrix_mul_arnoldiToMonomialMatrix {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin n) K} (hH : ∀ k : Fin n, H k.succ k ≠ 0) :
    monomialToArnoldiMatrix H * arnoldiToMonomialMatrix H = 1 :=
  Matrix.nonsing_inv_mul _
    ((arnoldiToMonomialMatrix H).isUnit_iff_isUnit_det.mp (isUnit_arnoldiToMonomialMatrix hH))

theorem isUnit_monomialToArnoldiMatrix {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin n) K}
    (hH : ∀ k : Fin n, H k.succ k ≠ 0) : IsUnit (monomialToArnoldiMatrix H) :=
  IsUnit.of_mul_eq_one _ (monomialToArnoldiMatrix_mul_arnoldiToMonomialMatrix hH)

theorem isUpperTriangular_monomialToArnoldiMatrix {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin n) K}
    (hH : ∀ k : Fin n, H k.succ k ≠ 0) : (monomialToArnoldiMatrix H).IsUpperTriangular := by
  let _ : Invertible (arnoldiToMonomialMatrix H) :=
    (isUnit_arnoldiToMonomialMatrix hH).invertible
  exact Matrix.blockTriangular_inv_of_blockTriangular
    (isUpperTriangular_arnoldiToMonomialMatrix H)

/-- Universal inverse factorization $V_{\mathrm{conf}} = W R^{-1}$. -/
theorem confluentVandermonde_eq_confluentEvalMatrix_mul {n M : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin n) K} (hH : ∀ k : Fin n, H k.succ k ≠ 0) (s : Fin M → K)
    (ℓ : ℕ) :
    confluentVandermonde s n ℓ = confluentEvalMatrix H s ℓ * monomialToArnoldiMatrix H := by
  rw [confluentEvalMatrix_eq_confluentVandermonde_mul, Matrix.mul_assoc,
    arnoldiToMonomialMatrix_mul_monomialToArnoldiMatrix hH, Matrix.mul_one]

/-- Column-space equality between `confluentEvalMatrix` and `confluentVandermonde`. -/
theorem range_mulVecLin_confluentEvalMatrix_eq {n M : ℕ} {H : Matrix (Fin (n + 1)) (Fin n) K}
    (hH : ∀ k : Fin n, H k.succ k ≠ 0) (s : Fin M → K) (ℓ : ℕ) :
    LinearMap.range (confluentEvalMatrix H s ℓ).mulVecLin =
      LinearMap.range (confluentVandermonde s n ℓ).mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [confluentEvalMatrix_eq_confluentVandermonde_mul, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [confluentVandermonde_eq_confluentEvalMatrix_mul hH s ℓ, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

end BasisAndEval

/-! ### 3. Equivalence and Cubic Hermite Benchmark -/

section EquivalenceAndBenchmark

/-- Exact coincidence $Q = W$ on the training grid $(x, \ell_0)$ under non-breakdown. -/
theorem confluentArnoldiQ_eq_confluentEvalMatrix {𝕜 : Type*} [RCLike 𝕜] {m n ℓ₀ : ℕ}
    {x : Fin m → 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ₀).toEuclideanLin
      (confluentInitEucl m ℓ₀) (n + 1)) = n + 1) :
    confluentArnoldiQ x n ℓ₀ = confluentEvalMatrix (confluentArnoldiH x n ℓ₀) x ℓ₀ :=
  eq_confluentEvalMatrix_of_mul_firstCols_eq
    (confluentArnoldiH_succ_ne_zero hdim)
    (fun _ _ h ↦ confluentArnoldiH_apply_of_gt_succ x h)
    (congr_fun (confluentArnoldiQ_col_zero x n ℓ₀))
    (confluentKrylovOp_mul_firstCols_confluentArnoldiQ x n ℓ₀)

/-- Non-vacuity benchmark on $x = (-1, 0, 1)^\top$ ($n = 3$, $\ell = 1$) for
$p(X) = 1 - 2X + 3X^2 + X^3$. -/
theorem cubic_hermite_confluentArnoldi_benchmark :
    let x : Fin 3 → ℝ := ![-1, 0, 1]
    let H := confluentArnoldiH x 3 1
    let p : ℝ[X] := 1 - Polynomial.C 2 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 +
      Polynomial.X ^ 3
    let d : Fin 4 → ℝ := monomialToArnoldiMatrix H *ᵥ polyCoeffVec 3 p
    Module.finrank ℝ (Module.End.krylovSubspace (confluentKrylovOp x 1).toEuclideanLin
      (confluentInitEucl 3 1) 4) = 4 ∧
      (confluentArnoldiQ x 3 1)ᴴ * confluentArnoldiQ x 3 1 = (3 : ℝ) • 1 ∧
      confluentArnoldiQ x 3 1 = confluentEvalMatrix H x 1 ∧
      confluentBlock (confluentEvalMatrix H x 1) 0 *ᵥ d = ![5, 1, 3] ∧
      confluentBlock (confluentEvalMatrix H x 1) 1 *ᵥ d = ![-5, -2, 7] := by
  dsimp only
  let x : Fin 3 → ℝ := ![-1, 0, 1]
  let H := confluentArnoldiH x 3 1
  let p : ℝ[X] := 1 - Polynomial.C 2 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 +
    Polynomial.X ^ 3
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> norm_num at hij
  have hdim := finrank_krylovSubspace_confluentKrylovOp_of_injective hx_inj (n := 3) (ℓ := 1)
    (by decide)
  have hp_deg : p ∈ Polynomial.degreeLE ℝ 3 := Polynomial.mem_degreeLE.mpr <|
    (Polynomial.degree_add_le _ _).trans <| max_le
      ((Polynomial.degree_add_le _ _).trans <| max_le
        ((Polynomial.degree_sub_le _ _).trans <| max_le
          (Polynomial.degree_one_le.trans (by decide))
          ((Polynomial.degree_C_mul_X_le 2).trans (by decide)))
        ((Polynomial.degree_C_mul_X_pow_le 2 3).trans (by decide)))
      (by simp)
  have heval : confluentEvalMatrix H x 1 *ᵥ (monomialToArnoldiMatrix H *ᵥ polyCoeffVec 3 p) =
      confluentEvalVec x 1 p := by
    rw [Matrix.mulVec_mulVec,
      ← confluentVandermonde_eq_confluentEvalMatrix_mul (confluentArnoldiH_succ_ne_zero hdim) x 1,
      confluentVandermonde_mulVec_polyCoeffVec x 1 hp_deg]
  refine ⟨hdim, conjTranspose_confluentArnoldiQ_mul_self hdim,
    confluentArnoldiQ_eq_confluentEvalMatrix hdim, ?_, ?_⟩ <;>
    (ext i; rw [confluentBlock_mulVec, heval];
      fin_cases i <;> simp [confluentEvalVec_apply, x, p, Polynomial.derivative_pow] <;> norm_num)

end EquivalenceAndBenchmark

end Papers.arxiv_2207_01852
