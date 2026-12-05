module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongping Li, Xiuying Zhang, Hongjiong Tian,
   "A low-rank algorithm for solving Lyapunov operator $\varphi$-functions within the
   matrix-valued exponential integrators", arXiv:2212.02408, https://arxiv.org/abs/2212.02408.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02408.BlockLDLT
public import Papers.arxiv_2212_02408.ScalingRecurrence
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Low-Rank $LDL^T$ Factorization and Algorithm 3 (`phi_lyap_ldl`)

This module builds on `Papers.«arxiv-2212.02408».BlockLDLT` to formalize the remainder of
Section 3 (`\label{sec:3}`) of `arXiv:2212.02408`: the Hankel $LDL^T$ factorization of $B_l$
(`\label{3.3}`–`\label{3.6}`), the downward recurrence for $B_k$ (`\label{3.7}`), the
forcing-term splitting (`\label{3.8}`–`\label{3.9}`), the exponential congruence update
(`\label{3.12}`), and Algorithm 3 (`\label{alg3}`, `phi_lyap_ldl`).

## Main declarations

- `scaledKrylovBlockRow`, `hankelTaylorT`, `hankelTaylorT_zero_apply`, `hankelTaylorT_isSymm`,
  `alg1B_top_eq_ldlt`: Hankel $LDL^T$ representation of $B_l$ (`\label{3.3}`–`\label{3.6}`).
- `LDLFactorization`, `ColumnCompressor`, `idCompressor`, `alg3B`, `alg3C`,
  `phiLyapLDLStep`, `phiLyapLDLSeq`, `phiLyapLDL`, `phiLyapLDLExact`, `lowRankPhi`,
  `alg3B_prod_eq`, `alg3C_prod_eq`, `phiLyapLDL_prod_eq`, `phiLyapLDL_mid_isSymm`:
  Algorithm 3 (`\label{alg3}`, `phi_lyap_ldl`) and its exact product/symmetry invariants.

## Source correspondence

- `arXiv:2212.02408v2`, Section 3 (`\label{sec:3}`): Equations `\label{3.4}`–`\label{3.12}` and
  `phi_lyap_ldl` (`\label{alg3}`).
-/

public section

namespace Papers.arxiv_2212_02408

open scoped Matrix Kronecker

section HankelFactorization

/-- Scaled Krylov block-row matrix
`\widetilde{L}_l = [L, A_s L, \frac{1}{2!} A_s^2 L, \ldots, \frac{1}{m!} A_s^m L]`
from Equation `\label{3.4}`. -/
noncomputable def scaledKrylovBlockRow {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (m : ℕ) (As : Matrix n n ℝ) (L : Matrix n (Fin r) ℝ) :
    Matrix n (Fin (m + 1) × Fin r) ℝ :=
  Matrix.of fun row ⟨i, col⟩ ↦ (((i : ℕ).factorial : ℝ)⁻¹) * ((As ^ (i : ℕ) * L) row col)

theorem scaledKrylovBlockRow_def {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (m : ℕ) (As : Matrix n n ℝ) (L : Matrix n (Fin r) ℝ) :
    scaledKrylovBlockRow m As L =
      Matrix.of fun row ⟨i, col⟩ ↦
        (((i : ℕ).factorial : ℝ)⁻¹) * ((As ^ (i : ℕ) * L) row col) := by rfl

@[simp]
theorem scaledKrylovBlockRow_apply {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (m : ℕ) (As : Matrix n n ℝ) (L : Matrix n (Fin r) ℝ)
    (row : n) (ic : Fin (m + 1) × Fin r) :
    scaledKrylovBlockRow m As L row ic =
      (((ic.1 : ℕ).factorial : ℝ)⁻¹) * ((As ^ (ic.1 : ℕ) * L) row ic.2) := by rfl

/-- Hankel matrix `T` from Equations `\label{3.5}` and `\label{3.6}`:
`T_{i,j} = \prod_{u=1}^l (u + i + j)^{-1}` for `i + j ≤ m`, and `0` otherwise. -/
noncomputable def hankelTaylorT (l m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + (j : ℕ) ≤ m then
      ∏ u ∈ Finset.Icc 1 l, ((u + (i : ℕ) + (j : ℕ) : ℝ)⁻¹)
    else 0

theorem hankelTaylorT_def (l m : ℕ) :
    hankelTaylorT l m =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        if (i : ℕ) + (j : ℕ) ≤ m then
          ∏ u ∈ Finset.Icc 1 l, ((u + (i : ℕ) + (j : ℕ) : ℝ)⁻¹)
        else 0 := by rfl

theorem hankelTaylorT_apply (l m : ℕ) (i j : Fin (m + 1)) :
    hankelTaylorT l m i j =
      if (i : ℕ) + (j : ℕ) ≤ m then
        ∏ u ∈ Finset.Icc 1 l, ((u + (i : ℕ) + (j : ℕ) : ℝ)⁻¹)
      else 0 := by rfl

/-- When `l = 0`, `hankelTaylorT 0 m` reduces to the upper-left anti-triangular ones matrix
from Equation `\label{3.6}`. -/
theorem hankelTaylorT_zero_apply (m : ℕ) (i j : Fin (m + 1)) :
    hankelTaylorT 0 m i j = if (i : ℕ) + (j : ℕ) ≤ m then 1 else 0 := by
  simp [hankelTaylorT_apply]

/-- Symmetry of the Hankel matrix `hankelTaylorT l m`. -/
theorem hankelTaylorT_isSymm (l m : ℕ) : (hankelTaylorT l m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hankelTaylorT_apply]
  have hadd : (j : ℕ) + (i : ℕ) = (i : ℕ) + (j : ℕ) := Nat.add_comm _ _
  simp only [hadd]
  split_ifs with h
  · refine Finset.prod_congr rfl fun u _ ↦ ?_
    ring
  · rfl

private lemma factorial_add_eq_mul_prod_Icc (n l : ℕ) :
    ((n + l).factorial : ℝ) =
      (n.factorial : ℝ) * ∏ u ∈ Finset.Icc 1 l, ((u + n : ℕ) : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hnot : l + 1 ∉ Finset.Icc 1 l := by simp
    have hins : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.prod_insert hnot, ← mul_assoc, mul_comm (n.factorial : ℝ), mul_assoc, ← ih,
      ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul]
    ring_nf

private lemma hankel_binom_eq_scaled_taylor (l p q : ℕ) :
    (((p + q + l).factorial : ℝ)⁻¹) * (((p + q).choose p : ℕ) : ℝ) =
      ((p.factorial : ℝ)⁻¹) * (∏ u ∈ Finset.Icc 1 l, ((u + p + q : ℝ)⁻¹)) *
        ((q.factorial : ℝ)⁻¹) := by
  have hch : (((p + q).choose p : ℕ) : ℝ) * ((p.factorial : ℝ) * (q.factorial : ℝ)) =
      ((p + q).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at hnat
    rw [← mul_assoc]
    exact_mod_cast hnat
  have hfac := factorial_add_eq_mul_prod_Icc (p + q) l
  have hp_ne : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hq_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hpq_ne : ((p + q).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + q))
  have hprod_eq :
      (∏ u ∈ Finset.Icc 1 l, ((u + p + q : ℝ)⁻¹)) =
        (∏ u ∈ Finset.Icc 1 l, ((u + (p + q) : ℕ) : ℝ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    push_cast
    ring
  have hprod_ne : (∏ u ∈ Finset.Icc 1 l, ((u + (p + q) : ℕ) : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun u hu ↦ ?_
    rw [Finset.mem_Icc] at hu
    exact Nat.cast_ne_zero.mpr (by omega)
  have hch_div : (((p + q).choose p : ℕ) : ℝ) =
      ((p + q).factorial : ℝ) / ((p.factorial : ℝ) * (q.factorial : ℝ)) :=
    eq_div_of_mul_eq (mul_ne_zero hp_ne hq_ne) hch
  rw [hch_div, hfac, hprod_eq]
  field_simp [hp_ne, hq_ne, hpq_ne, hprod_ne]

private lemma sum_prod_quad {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (f : α → β → R) (g : α → α → β → β → R) (h : α → β → R) :
    (∑ jd : α × β, (∑ ic : α × β, f ic.1 ic.2 * g ic.1 jd.1 ic.2 jd.2) * h jd.1 jd.2) =
      ∑ i : α, ∑ j : α, ∑ c : β, ∑ d : β, f i c * g i j c d * h j d := by
  simp only [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Equation `\label{3.3}`: Hankel $LDL^T$ factorization of
$B_l = T_{l,m}^{(l)}(\mathcal{L}_{A_s})[L D L^T]$. -/
theorem alg1B_top_eq_ldlt {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (l m s : ℕ) (A : Matrix n n ℝ) (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    alg1B l m s A (L * D * Lᵀ) l =
      scaledKrylovBlockRow m ((s : ℝ)⁻¹ • A) L * (hankelTaylorT l m ⊗ₖ D) *
        (scaledKrylovBlockRow m ((s : ℝ)⁻¹ • A) L)ᵀ := by
  have halg : alg1B l m s A (L * D * Lᵀ) l =
      ∑ k ∈ Finset.range (m + 1),
        (((k + l).factorial : ℝ)⁻¹) •
          ((lyapunovLinearMap ((s : ℝ)⁻¹ • A) ^ k) (L * D * Lᵀ)) := by
    have halg1B : alg1B l m s A (L * D * Lᵀ) l =
        (matrixEuclideanEquiv n).symm
          (taylorPhiRec l m l (lyapunovCLM ((s : ℝ)⁻¹ • A))
            (matrixEuclideanEquiv n (L * D * Lᵀ))) := rfl
    have htaylorPhi : taylorPhi l m (lyapunovCLM ((s : ℝ)⁻¹ • A)) =
        ∑ k ∈ Finset.range (m + 1),
          (((k + l).factorial : ℝ)⁻¹) • (lyapunovCLM ((s : ℝ)⁻¹ • A) ^ k) := rfl
    rw [halg1B]
    apply (matrixEuclideanEquiv n).injective
    rw [LinearEquiv.apply_symm_apply, taylorPhiRec_self, htaylorPhi]
    simp only [sum_apply, smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hpow : ∀ p : ℕ,
        (lyapunovCLM ((s : ℝ)⁻¹ • A) ^ p) (matrixEuclideanEquiv n (L * D * Lᵀ)) =
          matrixEuclideanEquiv n ((lyapunovLinearMap ((s : ℝ)⁻¹ • A) ^ p) (L * D * Lᵀ)) := by
      intro p
      induction p with
      | zero => simp
      | succ p ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, lyapunovCLM_apply,
          LinearEquiv.symm_apply_apply, pow_succ', mul_apply_eq_comp]
    exact hpow k
  rw [halg, poly_lyapunovLinearMap_eq_ldlt]
  ext row col
  have hL :
      (krylovBlockRow m ((s : ℝ)⁻¹ • A) L *
        (hankelBinomGamma m (fun k ↦ (((k + l).factorial : ℝ)⁻¹)) ⊗ₖ D) *
        (krylovBlockRow m ((s : ℝ)⁻¹ • A) L)ᵀ) row col =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ c : Fin r, ∑ d : Fin r,
        (((s : ℝ)⁻¹ • A) ^ (i : ℕ) * L) row c *
          (hankelBinomGamma m (fun k ↦ (((k + l).factorial : ℝ)⁻¹)) i j * D c d) *
          (((s : ℝ)⁻¹ • A) ^ (j : ℕ) * L) col d := by
    rw [Matrix.mul_apply]
    conv_lhs =>
      arg 2; ext jd
      rw [Matrix.mul_apply]
    simpa only [krylovBlockRow_apply, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply] using
      sum_prod_quad
        (fun (i : Fin (m + 1)) (c : Fin r) ↦ (((s : ℝ)⁻¹ • A) ^ (i : ℕ) * L) row c)
        (fun i j c d ↦ hankelBinomGamma m (fun k ↦ (((k + l).factorial : ℝ)⁻¹)) i j * D c d)
        (fun j d ↦ (((s : ℝ)⁻¹ • A) ^ (j : ℕ) * L) col d)
  have hR :
      (scaledKrylovBlockRow m ((s : ℝ)⁻¹ • A) L * (hankelTaylorT l m ⊗ₖ D) *
        (scaledKrylovBlockRow m ((s : ℝ)⁻¹ • A) L)ᵀ) row col =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ c : Fin r, ∑ d : Fin r,
        ((((i : ℕ).factorial : ℝ)⁻¹) * (((s : ℝ)⁻¹ • A) ^ (i : ℕ) * L) row c) *
          (hankelTaylorT l m i j * D c d) *
          ((((j : ℕ).factorial : ℝ)⁻¹) * (((s : ℝ)⁻¹ • A) ^ (j : ℕ) * L) col d) := by
    rw [Matrix.mul_apply]
    conv_lhs =>
      arg 2; ext jd
      rw [Matrix.mul_apply]
    simpa only [scaledKrylovBlockRow_apply, Matrix.kronecker_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply] using
      sum_prod_quad
        (fun (i : Fin (m + 1)) (c : Fin r) ↦
          (((i : ℕ).factorial : ℝ)⁻¹) * (((s : ℝ)⁻¹ • A) ^ (i : ℕ) * L) row c)
        (fun i j c d ↦ hankelTaylorT l m i j * D c d)
        (fun j d ↦ (((j : ℕ).factorial : ℝ)⁻¹) * (((s : ℝ)⁻¹ • A) ^ (j : ℕ) * L) col d)
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [hankelBinomGamma_apply, hankelTaylorT_apply]
  split_ifs with hle
  · rw [hankel_binom_eq_scaled_taylor]
    ring
  · ring

end HankelFactorization

section Algorithm3

/-- Bundled low-rank $LDL^T$ factorization `left * mid * leftᵀ` of rank `rank`. -/
structure LDLFactorization (n : Type*) (R : Type*) where
  /-- Number of columns in the low-rank factors. -/
  rank : ℕ
  /-- Left factor `L` of size `n × rank`. -/
  left : Matrix n (Fin rank) R
  /-- Middle factor `D` of size `rank × rank`. -/
  mid : Matrix (Fin rank) (Fin rank) R

/-- Matrix product `left * mid * leftᵀ` represented by an `LDLFactorization`. -/
def LDLFactorization.prod {n : Type*} {R : Type*} [Semiring R]
    (F : LDLFactorization n R) : Matrix n n R :=
  F.left * F.mid * F.leftᵀ

theorem LDLFactorization.prod_def {n : Type*} {R : Type*} [Semiring R]
    (F : LDLFactorization n R) :
    F.prod = F.left * F.mid * F.leftᵀ := by rfl

/-- Reindex an arbitrary finite column type `ι` to `Fin (Fintype.card ι)` to form an
`LDLFactorization`. -/
noncomputable def LDLFactorization.ofIndexed {n ι : Type*} [Fintype ι]
    (L : Matrix n ι ℝ) (D : Matrix ι ι ℝ) : LDLFactorization n ℝ where
  rank := Fintype.card ι
  left := L.submatrix id (Fintype.equivFin ι).symm
  mid := D.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm

theorem LDLFactorization.prod_ofIndexed {n ι : Type*} [Fintype ι]
    (L : Matrix n ι ℝ) (D : Matrix ι ι ℝ) :
    (LDLFactorization.ofIndexed L D).prod = L * D * Lᵀ := by
  dsimp only [LDLFactorization.prod, LDLFactorization.ofIndexed]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  refine (Equiv.sum_comp e
    (fun x ↦ (∑ q : Fin (Fintype.card ι), L a (e q) * D (e q) x) * L b x)).trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  exact Equiv.sum_comp e (fun x ↦ L a x * D x p)

theorem LDLFactorization.mid_isSymm_ofIndexed {n ι : Type*} [Fintype ι]
    {L : Matrix n ι ℝ} {D : Matrix ι ι ℝ} (hD : D.IsSymm) :
    (LDLFactorization.ofIndexed L D).mid.IsSymm := by
  ext p q
  simp only [LDLFactorization.ofIndexed]
  exact congr_fun (congr_fun hD.eq _) _

/-- Exact column-compression strategy (`\label{alg3}`, lines 4, 9, 17) preserving the $LDL^T$
product `F.prod` and symmetry of the middle factor `F.mid`. -/
@[expose]
def ColumnCompressor (n : Type*) : Type _ :=
  ∀ (F : LDLFactorization n ℝ),
    { F' : LDLFactorization n ℝ // F'.prod = F.prod ∧ (F.mid.IsSymm → F'.mid.IsSymm) }

/-- Identity column compressor returning the uncompressed $LDL^T$ factors. -/
def idCompressor (n : Type*) : ColumnCompressor n :=
  fun F ↦ ⟨F, rfl, id⟩

@[simp]
theorem idCompressor_coe (n : Type*) (F : LDLFactorization n ℝ) :
    (idCompressor n F).1 = F := by rfl

section Recurrence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Downward-indexed $LDL^T$ factorization of $B_{l - d}$ in Algorithm 3 (`\label{alg3}`,
lines 3–10). -/
noncomputable def alg3BDown (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    ℕ → LDLFactorization n ℝ
  | 0 =>
      (compress (LDLFactorization.ofIndexed
        (scaledKrylovBlockRow m ((s : ℝ)⁻¹ • A) L)
        (hankelTaylorT l m ⊗ₖ D))).1
  | d + 1 =>
      let prev := alg3BDown compress l m s A L D d
      let k := l - (d + 1)
      (compress (LDLFactorization.ofIndexed
        (blockRow3Step L prev.left ((s : ℝ)⁻¹ • A))
        (blockDiag3Step ((k.factorial : ℝ)⁻¹) D prev.mid))).1

/-- Low-rank $LDL^T$ factorization `(\widetilde{L}_k, \widetilde{D}_k)` of $B_k$ in Algorithm 3
(`\label{3.3}`, `\label{3.7}`). -/
noncomputable def alg3B (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (k : ℕ) : LDLFactorization n ℝ :=
  alg3BDown compress l m s A L D (l - k)

/-- Exactness of the downward $LDL^T$ recurrence (`\label{3.3}` and `\label{3.7}`):
for every `k ≤ l`, `(alg3B compress l m s A L D k).prod = alg1B l m s A (L * D * Lᵀ) k`. -/
theorem alg3B_prod_eq (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    {k : ℕ} (hk : k ≤ l) :
    (alg3B compress l m s A L D k).prod = alg1B l m s A (L * D * Lᵀ) k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    simp only [alg3B, Nat.add_zero, Nat.sub_self, alg3BDown]
    rw [(compress _).2.1, LDLFactorization.prod_ofIndexed, ← alg1B_top_eq_ldlt]
  | succ d ih =>
    have hlt : k < k + (d + 1) := by omega
    have hsub : k + (d + 1) - k = (k + (d + 1) - (k + 1)) + 1 := by omega
    have hk' : k + (d + 1) - ((k + (d + 1) - (k + 1)) + 1) = k := by omega
    have heq : k + (d + 1) = (k + 1) + d := by omega
    simp only [alg3B, hsub, alg3BDown]
    rw [(compress _).2.1, LDLFactorization.prod_ofIndexed,
      blockRow3Step_mul_blockDiag3Step_mul_transpose, hk']
    have hprev :
        (alg3BDown compress (k + (d + 1)) m s A L D (k + (d + 1) - (k + 1))).prod =
          alg1B (k + (d + 1)) m s A (L * D * Lᵀ) (k + 1) := by
      simpa only [alg3B, heq] using ih (k := k + 1) (Nat.le_add_right _ _)
    change (((k.factorial : ℝ)⁻¹) • (L * D * Lᵀ) +
      (((s : ℝ)⁻¹ • A) *
        (alg3BDown compress (k + (d + 1)) m s A L D (k + (d + 1) - (k + 1))).prod +
      (alg3BDown compress (k + (d + 1)) m s A L D (k + (d + 1) - (k + 1))).prod *
        ((s : ℝ)⁻¹ • A)ᵀ)) = _
    rw [hprev, alg1B_step (k + (d + 1)) m s A (L * D * Lᵀ) hlt, lyapunovLinearMap_apply,
      add_comm]

/-- Symmetry invariance of `(alg3B compress l m s A L D k).mid` when `D.IsSymm`. -/
theorem alg3B_mid_isSymm (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) {D : Matrix (Fin r) (Fin r) ℝ}
    (hD : D.IsSymm) (k : ℕ) :
    (alg3B compress l m s A L D k).mid.IsSymm := by
  unfold alg3B
  generalize l - k = d
  induction d with
  | zero =>
    simp only [alg3BDown]
    refine (compress _).2.2 (LDLFactorization.mid_isSymm_ofIndexed ?_)
    rw [Matrix.IsSymm, Matrix.transpose_kronecker, (hankelTaylorT_isSymm l m).eq, hD.eq]
  | succ d ih =>
    simp only [alg3BDown]
    exact (compress _).2.2
      (LDLFactorization.mid_isSymm_ofIndexed (blockDiag3Step_isSymm hD ih))

/-- Low-rank $LDL^T$ factorization `(G_k, S_k)` of the forcing term $C_k$ from Equations
`\label{3.8}` and `\label{3.9}` (`\label{alg3}`, lines 13–14). -/
noncomputable def alg3C (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (k : ℕ) : LDLFactorization n ℝ :=
  LDLFactorization.ofIndexed
    (blockRowFin fun j : Fin l ↦ (alg3B compress l m s A L D ((j : ℕ) + 1)).left)
    (blockDiagFin fun j : Fin l ↦
      muCoeff l k ((j : ℕ) + 1) • (alg3B compress l m s A L D ((j : ℕ) + 1)).mid)

/-- Equations `\label{3.8}` and `\label{3.9}`:
`(alg3C compress l m s A L D k).prod = alg1C l m s A (L * D * Lᵀ) k`. -/
theorem alg3C_prod_eq (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (k : ℕ) :
    (alg3C compress l m s A L D k).prod = alg1C l m s A (L * D * Lᵀ) k := by
  have halg1C : alg1C l m s A (L * D * Lᵀ) k =
      ∑ j ∈ Finset.Icc 1 l, muCoeff l k j • alg1B l m s A (L * D * Lᵀ) j := rfl
  rw [alg3C, LDLFactorization.prod_ofIndexed, blockRowFin_mul_blockDiagFin_mul_transpose, halg1C]
  have hrew :
      (∑ i : Fin l,
        (alg3B compress l m s A L D ((i : ℕ) + 1)).left *
          (muCoeff l k ((i : ℕ) + 1) • (alg3B compress l m s A L D ((i : ℕ) + 1)).mid) *
          (alg3B compress l m s A L D ((i : ℕ) + 1)).leftᵀ) =
      ∑ i : Fin l,
        muCoeff l k ((i : ℕ) + 1) • (alg3B compress l m s A L D ((i : ℕ) + 1)).prod := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [hrew, Fin.sum_univ_eq_sum_range (fun j ↦
    muCoeff l k (j + 1) • (alg3B compress l m s A L D (j + 1)).prod)]
  have hIcc : Finset.Icc 1 l = (Finset.range l).image (fun j ↦ j + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [alg3B_prod_eq compress l m s A L D (by omega)]

/-- Symmetry of `(alg3C compress l m s A L D k).mid` when `D.IsSymm`. -/
theorem alg3C_mid_isSymm (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) {D : Matrix (Fin r) (Fin r) ℝ}
    (hD : D.IsSymm) (k : ℕ) :
    (alg3C compress l m s A L D k).mid.IsSymm := by
  refine LDLFactorization.mid_isSymm_ofIndexed (blockDiagFin_isSymm fun j ↦ ?_)
  rw [Matrix.IsSymm, Matrix.transpose_smul,
    (alg3B_mid_isSymm compress l m s A L hD ((j : ℕ) + 1)).eq]

/-- One step `k ≥ 2` of Algorithm 3 (`\label{alg3}`, lines 13–18; Equation `\label{3.12}`):
forms `(\widetilde{G}_k, \widetilde{S}_k)` and `(G_k, S_k)`, concatenates them, and applies
`compress`. -/
noncomputable def phiLyapLDLStep (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (k : ℕ) (prev : LDLFactorization n ℝ) : LDLFactorization n ℝ :=
  let As := (s : ℝ)⁻¹ • A
  let Ck := alg3C compress l m s A L D k
  let Gtilde := taylorExp l m As * prev.left
  let Stilde := ((1 - (k : ℝ)⁻¹) ^ l) • prev.mid
  (compress (LDLFactorization.ofIndexed
    (blockRow2 Gtilde Ck.left)
    (blockDiag2 Stilde Ck.mid))).1

/-- Sequence of low-rank $LDL^T$ iterates `(L_k, D_k)` generated by Algorithm 3 (`\label{alg3}`,
lines 11–18). -/
noncomputable def phiLyapLDLSeq (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    ℕ → LDLFactorization n ℝ
  | 0 => ⟨0, 0, 0⟩
  | 1 => alg3B compress l m s A L D l
  | k + 2 =>
      phiLyapLDLStep compress l m s A L D (k + 2)
        (phiLyapLDLSeq compress l m s A L D (k + 1))

/-- Algorithm 3 (`\label{alg3}`, `phi_lyap_ldl`): computes the low-rank $LDL^T$ approximation
`(L_s, D_s)` of $\varphi_l(\mathcal{L}_A)[L D L^T]$ given truncation degree `m`, scaling
parameter `s`, and column compressor `compress`. -/
noncomputable def phiLyapLDL (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    LDLFactorization n ℝ :=
  if s = 1 then
    alg3B compress l m s A L D l
  else
    phiLyapLDLSeq compress l m s A L D s

/-- Uncompressed specialization of Algorithm 3 (`phiLyapLDL`) using `idCompressor`. -/
noncomputable def phiLyapLDLExact (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    LDLFactorization n ℝ :=
  phiLyapLDL (idCompressor n) l m s A L D

theorem phiLyapLDLExact_def (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    phiLyapLDLExact l m s A L D = phiLyapLDL (idCompressor n) l m s A L D := by rfl

theorem phiLyapLDL_eq_seq (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    phiLyapLDL compress l m s A L D = phiLyapLDLSeq compress l m s A L D s := by
  unfold phiLyapLDL
  split_ifs with hs
  · subst hs; rfl
  · rfl

/-- Low-rank matrix recurrence `\Phi_k` using the congruence approximation
$T_{0,m}(A_s) \Phi_{k-1} T_{0,m}(A_s)^T$ (`\label{3.12}`). -/
noncomputable def lowRankPhi (l m s : ℕ) (A Q : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => 0
  | 1 => alg1B l m s A Q l
  | k + 2 =>
      let As := (s : ℝ)⁻¹ • A
      ((1 - ((k + 2 : ℕ) : ℝ)⁻¹) ^ l) •
          (taylorExp l m As * lowRankPhi l m s A Q (k + 1) * (taylorExp l m As)ᵀ) +
        alg1C l m s A Q (k + 2)

@[simp]
theorem lowRankPhi_zero (l m s : ℕ) (A Q : Matrix n n ℝ) :
    lowRankPhi l m s A Q 0 = 0 := by rfl

@[simp]
theorem lowRankPhi_one (l m s : ℕ) (A Q : Matrix n n ℝ) :
    lowRankPhi l m s A Q 1 = alg1B l m s A Q l := by rfl

theorem lowRankPhi_succ_succ (l m s : ℕ) (A Q : Matrix n n ℝ) (k : ℕ) :
    lowRankPhi l m s A Q (k + 2) =
      let As := (s : ℝ)⁻¹ • A
      ((1 - ((k + 2 : ℕ) : ℝ)⁻¹) ^ l) •
          (taylorExp l m As * lowRankPhi l m s A Q (k + 1) * (taylorExp l m As)ᵀ) +
        alg1C l m s A Q (k + 2) := by rfl

/-- Product invariant for every iterate of Algorithm 3 (`\label{alg3}`):
`(phiLyapLDLSeq compress l m s A L D k).prod = lowRankPhi l m s A (L * D * Lᵀ) k`. -/
theorem phiLyapLDLSeq_prod_eq (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (k : ℕ) :
    (phiLyapLDLSeq compress l m s A L D k).prod = lowRankPhi l m s A (L * D * Lᵀ) k := by
  induction k with
  | zero =>
    rw [LDLFactorization.prod, phiLyapLDLSeq, lowRankPhi, Matrix.zero_mul, Matrix.zero_mul]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [phiLyapLDLSeq]
      exact alg3B_prod_eq compress l m s A L D le_rfl
    | succ k =>
      simp only [phiLyapLDLSeq, phiLyapLDLStep, lowRankPhi_succ_succ]
      rw [(compress _).2.1, LDLFactorization.prod_ofIndexed,
        blockRow2_mul_blockDiag2_mul_transpose]
      change taylorExp l m ((s : ℝ)⁻¹ • A) *
            (phiLyapLDLSeq compress l m s A L D (k + 1)).left *
          (((1 - ((k + 2 : ℕ) : ℝ)⁻¹) ^ l) •
            (phiLyapLDLSeq compress l m s A L D (k + 1)).mid) *
          (taylorExp l m ((s : ℝ)⁻¹ • A) *
            (phiLyapLDLSeq compress l m s A L D (k + 1)).left)ᵀ +
        (alg3C compress l m s A L D (k + 2)).prod = _
      rw [alg3C_prod_eq]
      congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul]
      congr 1
      rw [← ih]
      simp only [LDLFactorization.prod, Matrix.mul_assoc]

/-- Main output identity of Algorithm 3 (`\label{alg3}`, `phi_lyap_ldl`): the low-rank
$LDL^T$ product `L_s D_s L_sᵀ` equals the matrix recurrence `lowRankPhi l m s A (L * D * Lᵀ) s`. -/
theorem phiLyapLDL_prod_eq (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    (phiLyapLDL compress l m s A L D).prod = lowRankPhi l m s A (L * D * Lᵀ) s := by
  rw [phiLyapLDL_eq_seq]
  exact phiLyapLDLSeq_prod_eq compress l m s A L D s

/-- When `s = 1`, Algorithm 3 (`\label{alg3}`, line 5) reproduces `alg1Solve l m 1 A (L * D * Lᵀ)`
exactly. -/
theorem phiLyapLDL_prod_one_eq_alg1Solve (compress : ColumnCompressor n) (l m : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    (phiLyapLDL compress l m 1 A L D).prod = alg1Solve l m 1 A (L * D * Lᵀ) := by
  rw [phiLyapLDL_prod_eq, lowRankPhi_one, alg1Solve_one]

/-- Symmetry invariant for every iterate of Algorithm 3 (`\label{alg3}`): if `D` is symmetric,
then `(phiLyapLDLSeq compress l m s A L D k).mid` is symmetric for every `k`. -/
theorem phiLyapLDLSeq_mid_isSymm (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) {D : Matrix (Fin r) (Fin r) ℝ}
    (hD : D.IsSymm) (k : ℕ) :
    (phiLyapLDLSeq compress l m s A L D k).mid.IsSymm := by
  induction k with
  | zero =>
    simp [phiLyapLDLSeq, Matrix.IsSymm]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [phiLyapLDLSeq]
      exact alg3B_mid_isSymm compress l m s A L hD l
    | succ k =>
      simp only [phiLyapLDLSeq, phiLyapLDLStep]
      refine (compress _).2.2 (LDLFactorization.mid_isSymm_ofIndexed (blockDiag2_isSymm ?_ ?_))
      · rw [Matrix.IsSymm, Matrix.transpose_smul, ih.eq]
      · exact alg3C_mid_isSymm compress l m s A L hD (k + 2)

/-- Symmetry preservation of Algorithm 3 (`\label{alg3}`): if `D` is symmetric, then the
middle factor `D_s` of `phiLyapLDL compress l m s A L D` is symmetric. -/
theorem phiLyapLDL_mid_isSymm (compress : ColumnCompressor n) (l m s : ℕ)
    (A : Matrix n n ℝ) {r : ℕ} (L : Matrix n (Fin r) ℝ) {D : Matrix (Fin r) (Fin r) ℝ}
    (hD : D.IsSymm) :
    (phiLyapLDL compress l m s A L D).mid.IsSymm := by
  rw [phiLyapLDL_eq_seq]
  exact phiLyapLDLSeq_mid_isSymm compress l m s A L hD s

end Recurrence

end Algorithm3

end Papers.arxiv_2212_02408
