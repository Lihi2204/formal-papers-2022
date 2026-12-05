module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley and Chen Greif, "Eigenvalue
   Bounds for Saddle-Point Systems with Singular Leading Blocks", arXiv:2205.15430 (v1),
   https://arxiv.org/abs/2205.15430. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2205_15430.GeneralAugmentation

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Augmentation Bounds for Lowest-Rank Leading Blocks

Formalization of Section 3.1 (`\label{sec:bnd_mrd}`) of Susanne Bradley and Chen Greif,
*Eigenvalue Bounds for Saddle-Point Systems with Singular Leading Blocks* (`arXiv:2205.15430v1`):

1. **Economy spectral and singular-value factorizations**: orthonormal-column reduced
   eigendecomposition $A = U \Lambda U^T$ for positive-semidefinite $A$ and economy SVD
   $B = Q S V^T$ for full-row-rank $B$, identifying $\mathrm{range}(A) = \mathrm{range}(U)$,
   $\mathrm{range}(B^T) = \mathrm{range}(V)$, $\mu_{\min}(\Lambda) = \mu_{\min}^+(A)$, and
   $\mu_{\min}(S^2) = \sigma_{\min}(B)^2$.
2. **Gram spectrum of $P = [U\ V]$ and principal-angle congruence factor**: exact identification
   $\mu_{\min}(P^T P) = 1 - \|U^T V\| = 1 - \cos(\theta_{\min})$, invertibility of $P$ under
   disjointness, $\|P^{-1}\| = (1 - \cos(\theta_{\min}))^{-1/2}$, and $\rho = \|P^{-1}\|^{-2} =
   1 - \cos(\theta_{\min})$ (attaining $1$ when $\mathrm{range}(A)$ is orthogonal to
   $\mathrm{range}(B^T)$).
3. **Scalar augmentation bounds for $\mathrm{rank}(A) = n - m$**: lower bound
   $\mu_{\min}(A_\gamma) \ge \rho \min\{\mu_{\min}^+(A), \gamma \sigma_{\min}^2(B)\}$
   with $\gamma$-independent $\rho \le 1$, together with positive-eigenvalue lower bounds for
   $\mathcal{K}$ in terms of $\theta_{\min}$ between $\mathrm{range}(A)$ and $\mathrm{range}(B^T)$
   and $\psi_{\min}$ between $\ker(A)$ and $\ker(B)$.
4. **Non-vacuity witness**: verification of the lowest-rank augmentation bounds on the concrete
   non-diagonal `Fin 3` / `Fin 2` saddle-point system.

## Main declarations

- `Matrix.PosSemidef.exists_reduced_eigendecomp`: reduced orthonormal eigendecomposition
  $A = U \Lambda U^T$ with positive antitone diagonal $\Lambda$.
- `Matrix.HasFullRowRank.exists_reduced_svd`: economy SVD $B = Q S V^T$ with orthogonal $Q$,
  orthonormal-column $V$, and positive antitone singular values $S$.
- `Matrix.minEigenvalue_fromCols_transpose_mul_self`: exact formula
  $\mu_{\min}([U\ V]^T [U\ V]) = 1 - \|U^T V\| = 1 - \cos(\theta_{\min})$.
- `Matrix.PosSemidef.exists_aug_decomp_and_rho_eq`: decomposition
  $A + \gamma B^T B = P \Sigma(\gamma) P^T$ with
  $\|P^{-1}\| = (1 - \cos(\theta_{\min}))^{-1/2}$.
- `Matrix.PosSemidef.minEigenvalue_add_smul_ge_rho_mul_min`: existential $\rho \le 1$ bound on
  $\mu_{\min}(A_\gamma)$.
- `Matrix.PosSemidef.minEigenvalue_add_smul_ge_one_sub_cos`: explicit principal-angle form of the
  $\mu_{\min}(A_\gamma)$ bound.
- `Matrix.PosSemidef.pos_eigenvalue_ge_of_rank_eq_sub`: positive-eigenvalue lower bound in terms of
  $\theta_{\min}$ between ranges.
- `Matrix.PosSemidef.pos_eigenvalue_ge_ker_of_rank_eq_sub`: positive-eigenvalue lower bound in
  terms of $\psi_{\min}$ between kernels.
- `Matrix.lowestRank_finThree_finTwo_witness`: concrete `Fin 3` / `Fin 2` witness.

## Source correspondence

Corresponds to `eig22-arxiv.tex` (`arXiv:2205.15430v1`),
Section 3.1 (`\label{sec:bnd_mrd}`, lines 276–438):
- `\label{thm:mrd_bound}`, `\label{eq:agamma_decomp}`, `\label{eq:pinvnorm}`:
  `Matrix.PosSemidef.exists_aug_decomp_and_rho_eq`,
  `Matrix.PosSemidef.minEigenvalue_add_smul_ge_rho_mul_min`.
- `\label{lem:rho_val}`: `Matrix.minEigenvalue_fromCols_transpose_mul_self`,
  `Matrix.PosSemidef.exists_aug_decomp_and_rho_eq`,
  `Matrix.PosSemidef.minEigenvalue_add_smul_ge_one_sub_cos`.
- `\label{thm:mrd_K_bnd}`: `Matrix.PosSemidef.pos_eigenvalue_ge_of_rank_eq_sub`.
- `\label{cor:mrd_kernels_bnd}`: `Matrix.PosSemidef.pos_eigenvalue_ge_ker_of_rank_eq_sub`.
-/

public section

namespace Papers.arxiv_2205_15430

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Reduced Spectral and Singular-Value Factorizations -/

section ReducedFactorizations

private lemma posSemidef_eigenvalues₀_pos_of_lt_rank {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {k : Fin (Fintype.card n)}
    (hk : (k : ℕ) < A.rank) : 0 < hA.isHermitian.eigenvalues₀ k := by
  refine lt_of_le_of_ne (PosSemidef.eigenvalues₀_nonneg hA k) (fun h0 ↦ ?_)
  have hall : ∀ i : Fin (Fintype.card n), (k : ℕ) ≤ (i : ℕ) →
      hA.isHermitian.eigenvalues₀ i = 0 := fun i hi ↦
    le_antisymm
      ((hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hi)).trans_eq h0.symm)
      (PosSemidef.eigenvalues₀_nonneg hA i)
  have hle : A.rank ≤ (k : ℕ) := (PosSemidef.rank_le_iff_eigenvalues₀_eq_zero hA k).mpr hall
  omega

/-- **Reduced orthonormal eigendecomposition**: a real positive-semidefinite matrix
`A : Matrix n n ℝ` of rank `r = A.rank` factors as `A = U * diagonal d * Uᵀ` where
`U : Matrix n (Fin r) ℝ` has orthonormal columns (`Uᵀ * U = 1`) spanning `rangeSubspace A`,
`d : Fin r → ℝ` is strictly positive and antitone, and when `0 < r` its smallest entry agrees
with `hA.minPosEigenvalue`. -/
theorem PosSemidef.exists_reduced_eigendecomp {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ∃ (U : Matrix n (Fin A.rank) ℝ) (d : Fin A.rank → ℝ),
      Uᵀ * U = 1 ∧
      Antitone d ∧
      (∀ j, 0 < d j) ∧
      (∀ (hAr : 0 < A.rank), d ⟨A.rank - 1, Nat.sub_lt hAr Nat.one_pos⟩ =
        PosSemidef.minPosEigenvalue hA hAr) ∧
      A = U * diagonal d * Uᵀ ∧
      rangeSubspace A = rangeSubspace U := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hr_le : A.rank ≤ Fintype.card n := PosSemidef.rank_le_card hA
  let U : Matrix n (Fin A.rank) ℝ :=
    Matrix.of fun i j ↦ (b (Fin.castLE hr_le j)).ofLp i
  let d : Fin A.rank → ℝ := fun j ↦ hA.isHermitian.eigenvalues₀ (Fin.castLE hr_le j)
  have hUtU : Uᵀ * U = 1 := by
    ext j₁ j₂
    have hmul : (Uᵀ * U) j₁ j₂ = ⟪b (Fin.castLE hr_le j₁), b (Fin.castLE hr_le j₂)⟫_ℝ := by
      simp only [Matrix.mul_apply, transpose_apply, U, of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hmul, orthonormal_iff_ite.mp b.orthonormal]
    simp [Matrix.one_apply, Fin.ext_iff]
  have hd_anti : Antitone d := fun j₁ j₂ h ↦
    hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr h)
  have hd_pos : ∀ j, 0 < d j := fun j ↦
    posSemidef_eigenvalues₀_pos_of_lt_rank hA j.isLt
  have hd_last : ∀ (hAr : 0 < A.rank),
      d ⟨A.rank - 1, Nat.sub_lt hAr Nat.one_pos⟩ = PosSemidef.minPosEigenvalue hA hAr :=
    fun hAr ↦ by
      rw [PosSemidef.minPosEigenvalue_def]
      rfl
  have hA_eq : A = U * diagonal d * Uᵀ := by
    rw [← toEuclideanLin.injective.eq_iff]
    refine b.toBasis.ext fun k ↦ ?_
    have hk_eig : A.toEuclideanLin (b.toBasis k) = hA.isHermitian.eigenvalues₀ k • b k := by
      simpa only [OrthonormalBasis.coe_toBasis, IsHermitian.eigenvalues₀,
        RCLike.ofReal_real_eq_id, id_eq, b] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace k
    have hk_mul : (U * diagonal d * Uᵀ).toEuclideanLin (b.toBasis k) =
        ∑ j : Fin A.rank, (d j * ⟪b (Fin.castLE hr_le j), b k⟫_ℝ) • b (Fin.castLE hr_le j) := by
      apply WithLp.ofLp_injective 2
      have hdot : ∀ j : Fin A.rank, (Uᵀ *ᵥ (b k).ofLp) j = ⟪b (Fin.castLE hr_le j), b k⟫_ℝ := by
        intro j
        simp only [mulVec, dotProduct, transpose_apply, U, of_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hmid : (diagonal d *ᵥ (Uᵀ *ᵥ (b k).ofLp)) =
          fun j ↦ d j * ⟪b (Fin.castLE hr_le j), b k⟫_ℝ := by
        ext j
        rw [mulVec_diagonal, hdot j]
      change (U * diagonal d * Uᵀ) *ᵥ (b.toBasis k).ofLp = _
      rw [OrthonormalBasis.coe_toBasis, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hmid]
      ext i
      simp only [mulVec, dotProduct, U, of_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hk_eig, hk_mul]
    by_cases hk_lt : (k : ℕ) < A.rank
    · let j₀ : Fin A.rank := ⟨k.val, hk_lt⟩
      have hcast : Fin.castLE hr_le j₀ = k := Fin.ext rfl
      rw [Finset.sum_eq_single j₀]
      · rw [hcast, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
        rfl
      · intro j _ hj
        have hne : Fin.castLE hr_le j ≠ k := fun heq ↦
          hj (Fin.ext (by simpa [j₀] using congrArg Fin.val heq))
        rw [b.orthonormal.2 hne, mul_zero, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    · have hk0 : hA.isHermitian.eigenvalues₀ k = 0 :=
        PosSemidef.eigenvalues₀_eq_zero_of_rank_le hA le_rfl k (Nat.le_of_not_lt hk_lt)
      rw [hk0, zero_smul]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : Fin.castLE hr_le j ≠ k := fun heq ↦
        hk_lt (by simpa [Fin.ext_iff] using heq ▸ j.isLt)
      rw [b.orthonormal.2 hne, mul_zero, zero_smul]
  have hrange : rangeSubspace A = rangeSubspace U := by
    ext x
    rw [mem_rangeSubspace_iff_exists_mulVec, mem_rangeSubspace_iff_exists_mulVec]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(diagonal d * Uᵀ) *ᵥ y, ?_⟩
      have h1 : (U * diagonal d * Uᵀ) *ᵥ y = x.ofLp := by
        rw [← hy]
        exact congrFun (congrArg Matrix.mulVec hA_eq.symm) y
      rwa [Matrix.mul_assoc, ← mulVec_mulVec] at h1
    · rintro ⟨c, hc⟩
      refine ⟨U *ᵥ ((diagonal fun j ↦ (d j)⁻¹) *ᵥ c), ?_⟩
      have hd_inv : diagonal d * diagonal (fun j ↦ (d j)⁻¹) = 1 := by
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1; funext j; exact mul_inv_cancel₀ (hd_pos j).ne'
      have hmul : A *ᵥ (U *ᵥ ((diagonal fun j ↦ (d j)⁻¹) *ᵥ c)) = U *ᵥ c := by
        have hstep : A *ᵥ (U *ᵥ ((diagonal fun j ↦ (d j)⁻¹) *ᵥ c)) =
            (U * diagonal d * Uᵀ) *ᵥ (U *ᵥ ((diagonal fun j ↦ (d j)⁻¹) *ᵥ c)) :=
          congrFun (congrArg Matrix.mulVec hA_eq) _
        rw [hstep]
        simp only [Matrix.mul_assoc, mulVec_mulVec]
        rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, hd_inv, Matrix.mul_one]
      exact hmul.trans hc
  exact ⟨U, d, hUtU, hd_anti, hd_pos, hd_last, hA_eq, hrange⟩

private lemma mul_transpose_eq_one_of_transpose_mul_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m (Fin (Fintype.card m)) ℝ} (hQtQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 := by
  have hQ_surj : Function.Surjective Q.mulVecLin := by
    have hinj : Function.Injective Q.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have h0 : Q *ᵥ x = 0 := hx
      calc x = (Qᵀ * Q) *ᵥ x := by rw [hQtQ, one_mulVec]
        _ = Qᵀ *ᵥ (Q *ᵥ x) := (mulVec_mulVec x Qᵀ Q).symm
        _ = 0 := by rw [h0, mulVec_zero]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj
  ext i j
  obtain ⟨x, hx⟩ := hQ_surj (Pi.single j 1)
  have hmul : (Q * Qᵀ) *ᵥ (Q *ᵥ x) = Q *ᵥ x := by
    calc (Q * Qᵀ) *ᵥ (Q *ᵥ x)
        = Q *ᵥ ((Qᵀ * Q) *ᵥ x) := by simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = Q *ᵥ x := by rw [hQtQ, one_mulVec]
  have hcol : (Q * Qᵀ) *ᵥ Pi.single j (1 : ℝ) = Pi.single j 1 := by
    change Q *ᵥ x = Pi.single j 1 at hx
    rwa [← hx]
  have hci := congrFun hcol i
  simpa [mulVec_single, col_apply, Pi.single_apply, Matrix.one_apply, eq_comm] using hci

private lemma rangeSubspace_transpose_eq_of_svd {n m : Type*} [Fintype m]
    [DecidableEq m] {B : Matrix m n ℝ} {Q : Matrix m (Fin (Fintype.card m)) ℝ}
    {σ : Fin (Fintype.card m) → ℝ} {V : Matrix n (Fin (Fintype.card m)) ℝ}
    (hQtQ : Qᵀ * Q = 1) (hσ_pos : ∀ j, 0 < σ j) (hBt_eq : Bᵀ = V * diagonal σ * Qᵀ) :
    rangeSubspace Bᵀ = rangeSubspace V := by
  classical
  ext x
  rw [mem_rangeSubspace_iff_exists_mulVec, mem_rangeSubspace_iff_exists_mulVec]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(diagonal σ * Qᵀ) *ᵥ y, ?_⟩
    rw [← hy, hBt_eq, Matrix.mul_assoc, mulVec_mulVec]
  · rintro ⟨c, hc⟩
    refine ⟨(Q * diagonal fun j ↦ (σ j)⁻¹) *ᵥ c, ?_⟩
    have hσ_inv : diagonal σ * diagonal (fun j ↦ (σ j)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext j; exact mul_inv_cancel₀ (hσ_pos j).ne'
    calc Bᵀ *ᵥ ((Q * diagonal fun j ↦ (σ j)⁻¹) *ᵥ c)
        = (V * diagonal σ * (Qᵀ * Q) * diagonal (fun j ↦ (σ j)⁻¹)) *ᵥ c := by
            simp only [hBt_eq, Matrix.mul_assoc, mulVec_mulVec]
      _ = V *ᵥ c := by rw [hQtQ, Matrix.mul_one, Matrix.mul_assoc, hσ_inv, Matrix.mul_one]
      _ = x.ofLp := hc

/-- **Economy singular value decomposition**: on `[Nonempty m]`, a real full-row-rank matrix
`B : Matrix m n ℝ` factors as `B = Q * diagonal σ * Vᵀ` with `Qᵀ * Q = 1`, `Q * Qᵀ = 1`,
`Vᵀ * V = 1`, `Antitone σ`, `∀ j, 0 < σ j`, `σ ⟨card m - 1, _⟩ = Bᵀ.minSingularValue`,
`Bᵀ * B = V * diagonal (fun j ↦ σ j ^ 2) * Vᵀ`, and `rangeSubspace Bᵀ = rangeSubspace V`. -/
theorem HasFullRowRank.exists_reduced_svd {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] [Nonempty m] {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    ∃ (Q : Matrix m (Fin (Fintype.card m)) ℝ) (σ : Fin (Fintype.card m) → ℝ)
      (V : Matrix n (Fin (Fintype.card m)) ℝ),
      Qᵀ * Q = 1 ∧
      Q * Qᵀ = 1 ∧
      Vᵀ * V = 1 ∧
      Antitone σ ∧
      (∀ j, 0 < σ j) ∧
      σ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = Bᵀ.minSingularValue ∧
      B = Q * diagonal σ * Vᵀ ∧
      Bᵀ * B = V * diagonal (fun j ↦ σ j ^ 2) * Vᵀ ∧
      rangeSubspace Bᵀ = rangeSubspace V := by
  classical
  let G : Matrix m m ℝ := B * Bᵀ
  have hG_pd : G.PosDef := hB.posDef_mul_transpose
  have hGh : G.IsHermitian := hG_pd.isHermitian
  have hTG := isSymmetric_toEuclideanLin_iff.mpr hGh
  let q := hTG.eigenvectorBasis finrank_euclideanSpace
  let μ : Fin (Fintype.card m) → ℝ := fun j ↦ hGh.eigenvalues₀ j
  have hμ_pos : ∀ j, 0 < μ j := fun j ↦ by
    dsimp only [μ]
    rw [← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hGh]
    exact hG_pd.eigenvalues_pos _
  let σ : Fin (Fintype.card m) → ℝ := fun j ↦ Real.sqrt (μ j)
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦ Real.sqrt_pos.mpr (hμ_pos j)
  have hσ_sq : ∀ j, σ j ^ 2 = μ j := fun j ↦ Real.sq_sqrt (hμ_pos j).le
  have hσ_anti : Antitone σ := fun j₁ j₂ h ↦
    Real.sqrt_le_sqrt (hGh.eigenvalues₀_antitone h)
  let Q : Matrix m (Fin (Fintype.card m)) ℝ := Matrix.of fun i j ↦ (q j).ofLp i
  let v : Fin (Fintype.card m) → EuclideanSpace ℝ n :=
    fun j ↦ (σ j)⁻¹ • Bᵀ.toEuclideanLin (q j)
  let V : Matrix n (Fin (Fintype.card m)) ℝ := Matrix.of fun i j ↦ (v j).ofLp i
  have hQtQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    have hmul : (Qᵀ * Q) j₁ j₂ = ⟪q j₁, q j₂⟫_ℝ := by
      simp only [Matrix.mul_apply, transpose_apply, Q, of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hmul, orthonormal_iff_ite.mp q.orthonormal]
    simp [Matrix.one_apply]
  have hQQt : Q * Qᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_eq_one hQtQ
  have hv_inner : ∀ j₁ j₂, ⟪v j₁, v j₂⟫_ℝ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have hadj : ⟪Bᵀ.toEuclideanLin (q j₁), Bᵀ.toEuclideanLin (q j₂)⟫_ℝ =
        ⟪q j₁, G.toEuclideanLin (q j₂)⟫_ℝ := by
      have hcomp : ((Bᵀ)ᴴ * Bᵀ).toEuclideanLin =
          LinearMap.adjoint Bᵀ.toEuclideanLin ∘ₗ Bᵀ.toEuclideanLin := by
        apply LinearMap.ext; intro x; apply WithLp.ofLp_injective 2
        have hm : ((Bᵀ)ᴴ * Bᵀ) *ᵥ x.ofLp = (Bᵀ)ᴴ *ᵥ (Bᵀ *ᵥ x.ofLp) :=
          (Matrix.mulVec_mulVec x.ofLp (Bᵀ)ᴴ Bᵀ).symm
        rw [← toEuclideanLin_conjTranspose_eq_adjoint]
        exact hm
      have heq_G : (Bᵀ)ᴴ * Bᵀ = G := by
        simp [G, conjTranspose_eq_transpose_of_trivial]
      rw [← LinearMap.adjoint_inner_right Bᵀ.toEuclideanLin, ← LinearMap.comp_apply,
        ← hcomp, heq_G]
    have hGq : G.toEuclideanLin (q j₂) = μ j₂ • q j₂ := by
      simpa only [μ, IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq, q] using
        hTG.apply_eigenvectorBasis finrank_euclideanSpace j₂
    calc ⟪v j₁, v j₂⟫_ℝ
        = (σ j₁)⁻¹ * (σ j₂)⁻¹ * ⟪Bᵀ.toEuclideanLin (q j₁), Bᵀ.toEuclideanLin (q j₂)⟫_ℝ := by
            simp only [v, real_inner_smul_left, real_inner_smul_right]; ring
      _ = (σ j₁)⁻¹ * (σ j₂)⁻¹ * (μ j₂ * ⟪q j₁, q j₂⟫_ℝ) := by
            rw [hadj, hGq, real_inner_smul_right]
      _ = if j₁ = j₂ then 1 else 0 := by
            rw [orthonormal_iff_ite.mp q.orthonormal]
            rcases eq_or_ne j₁ j₂ with rfl | hne
            · simp only [↓reduceIte, ← hσ_sq j₁]
              field_simp [(hσ_pos j₁).ne']
            · simp [hne]
  have hVtV : Vᵀ * V = 1 := by
    ext j₁ j₂
    have hmul : (Vᵀ * V) j₁ j₂ = ⟪v j₁, v j₂⟫_ℝ := by
      simp only [Matrix.mul_apply, transpose_apply, V, of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hmul, hv_inner]
    simp [Matrix.one_apply]
  have hV_mul_S : V * diagonal σ = Bᵀ * Q := by
    ext i j
    have hv_eq : σ j * (v j).ofLp i = (Bᵀ *ᵥ (q j).ofLp) i := by
      have hvec : σ j • v j = Bᵀ.toEuclideanLin (q j) := by
        rw [smul_smul, mul_inv_cancel₀ (hσ_pos j).ne', one_smul]
      exact congrFun (congrArg (WithLp.ofLp (p := 2)) hvec) i
    rw [mul_diagonal]
    change (v j).ofLp i * σ j = ∑ k, Bᵀ i k * (q j).ofLp k
    rw [mul_comm, hv_eq]
    rfl
  have hBt_eq : Bᵀ = V * diagonal σ * Qᵀ := by
    calc Bᵀ = Bᵀ * 1 := (Matrix.mul_one _).symm
      _ = Bᵀ * (Q * Qᵀ) := by rw [hQQt]
      _ = (Bᵀ * Q) * Qᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = V * diagonal σ * Qᵀ := by rw [hV_mul_S]
  have hB_eq : B = Q * diagonal σ * Vᵀ := by
    have h := congrArg Matrix.transpose hBt_eq
    simpa only [transpose_transpose, transpose_mul, diagonal_transpose, Matrix.mul_assoc] using h
  have hBtB_eq : Bᵀ * B = V * diagonal (fun j ↦ σ j ^ 2) * Vᵀ := by
    have hD : diagonal σ * (Qᵀ * Q) * diagonal σ = diagonal (fun j ↦ σ j ^ 2) := by
      rw [hQtQ, Matrix.mul_one, diagonal_mul_diagonal]
      congr 1; funext j; ring
    calc Bᵀ * B = (V * diagonal σ * Qᵀ) * (Q * diagonal σ * Vᵀ) := by rw [hBt_eq, hB_eq]
      _ = V * (diagonal σ * (Qᵀ * Q) * diagonal σ) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun j ↦ σ j ^ 2) * Vᵀ := by rw [hD]
  have hrange : rangeSubspace Bᵀ = rangeSubspace V :=
    rangeSubspace_transpose_eq_of_svd hQtQ hσ_pos hBt_eq
  have hσ_min : σ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      Bᵀ.minSingularValue := by
    have hsq1 := sq_transpose_minSingularValue_eq_minEigenvalue B
    have hG_eq : B * Bᴴ = G := by simp [G, conjTranspose_eq_transpose_of_trivial]
    have hmin_eq : (isHermitian_mul_conjTranspose_self B).minEigenvalue =
        μ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      rw [IsHermitian.minEigenvalue_congr hG_eq _ hGh,
        IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
    rw [hmin_eq, ← hσ_sq] at hsq1
    exact (sq_eq_sq₀ (hσ_pos _).le Bᵀ.minSingularValue_nonneg).mp hsq1.symm
  exact ⟨Q, σ, V, hQtQ, hQQt, hVtV, hσ_anti, hσ_pos, hσ_min, hB_eq, hBtB_eq, hrange⟩

end ReducedFactorizations

/-! ### 2. Gram Spectrum of `P = [U V]` and Congruence Norm Formula -/

section GramPrincipalAngle

private lemma dotProduct_sumElim {p q : Type*} [Fintype p] [Fintype q]
    (x₁ x₂ : p → ℝ) (y₁ y₂ : q → ℝ) :
    Sum.elim x₁ y₁ ⬝ᵥ Sum.elim x₂ y₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_self_nn {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_nn v)
    (Ne.symm fun h ↦ hv (dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using h)))

/-- **Gram minimum eigenvalue for two orthonormal-column blocks**: for `U : Matrix n p ℝ` with
`Uᵀ * U = 1` and `V : Matrix n q ℝ` with `Vᵀ * V = 1` on `[Nonempty (p ⊕ q)]`,
`P = fromCols U V` satisfies `μ_min(Pᵀ * P) = 1 - ‖Uᵀ * V‖ = 1 - cos(θ_min)`. -/
theorem minEigenvalue_fromCols_transpose_mul_self {n p q : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] [Fintype q] [DecidableEq q] [Nonempty (p ⊕ q)]
    {U : Matrix n p ℝ} {V : Matrix n q ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    let P := fromCols U V
    (isHermitian_conjTranspose_mul_self P).minEigenvalue = 1 - ‖Uᵀ * V‖ ∧
      (isHermitian_conjTranspose_mul_self P).minEigenvalue =
        1 - Real.cos (minPrincipalAngle (rangeSubspace U) (rangeSubspace V)) := by
  classical
  intro P
  set M : Matrix p q ℝ := Uᵀ * V
  have hPtP : Pᵀ * P = fromBlocks (1 : Matrix p p ℝ) M Mᵀ (1 : Matrix q q ℝ) := by
    rw [show P = fromCols U V from rfl, transpose_fromCols, fromRows_mul_fromCols, hU, hV]
    simp only [M, transpose_mul, transpose_transpose]
  have hPtP_eq : Pᴴ * P = Pᵀ * P := by
    simp [conjTranspose_eq_transpose_of_trivial]
  have hH_P : (Pᵀ * P).IsHermitian := by
    rw [← hPtP_eq]
    exact isHermitian_conjTranspose_mul_self P
  have hquad_id : ∀ z : p ⊕ q → ℝ,
      let x := z ∘ Sum.inl
      let y := z ∘ Sum.inr
      z ⬝ᵥ (Pᵀ * P) *ᵥ z = (z ⬝ᵥ z) + 2 * (x ⬝ᵥ (M *ᵥ y)) := by
    intro z x y
    have hz_eq : Sum.elim x y = z := Sum.elim_comp_inl_inr z
    have hmul : (Pᵀ * P) *ᵥ z = Sum.elim (x + M *ᵥ y) (Mᵀ *ᵥ x + y) := by
      rw [← hz_eq, hPtP, fromBlocks_mulVec, one_mulVec, one_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    calc z ⬝ᵥ (Pᵀ * P) *ᵥ z
        = Sum.elim x y ⬝ᵥ Sum.elim (x + M *ᵥ y) (Mᵀ *ᵥ x + y) := by rw [hz_eq, hmul]
      _ = x ⬝ᵥ (x + M *ᵥ y) + y ⬝ᵥ (Mᵀ *ᵥ x + y) := dotProduct_sumElim _ _ _ _
      _ = (x ⬝ᵥ x + y ⬝ᵥ y) + (x ⬝ᵥ (M *ᵥ y) + y ⬝ᵥ (Mᵀ *ᵥ x)) := by
            rw [dotProduct_add, dotProduct_add]; ring
      _ = (z ⬝ᵥ z) + 2 * (x ⬝ᵥ (M *ᵥ y)) := by
            have hyM : y ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
              rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, dotProduct_mulVec,
                dotProduct_comm]
            rw [← hz_eq, dotProduct_sumElim, hyM]; ring
  have hquad_lower : ∀ z : p ⊕ q → ℝ,
      (1 - ‖M‖) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (Pᵀ * P) *ᵥ z := by
    intro z
    set x := z ∘ Sum.inl
    set y := z ∘ Sum.inr
    have hz_eq : Sum.elim x y = z := Sum.elim_comp_inl_inr z
    have hz_split : z ⬝ᵥ z = x ⬝ᵥ x + y ⬝ᵥ y := by rw [← hz_eq, dotProduct_sumElim]
    have hx_norm : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have hy_norm : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have hcs : |x ⬝ᵥ (M *ᵥ y)| ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
      have hinner : x ⬝ᵥ (M *ᵥ y) = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin,
          toLpLin_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hinner]
      calc |⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ|
          ≤ ‖WithLp.toLp 2 x‖ * ‖M.toEuclideanLin (WithLp.toLp 2 y)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖WithLp.toLp 2 x‖ * (‖M‖ * ‖WithLp.toLp 2 y‖) :=
            mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec (WithLp.toLp 2 y)) (norm_nonneg _)
        _ = ‖M‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by ring
    have h2xy : 2 * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
      rw [← hx_norm, ← hy_norm]
      nlinarith [sq_nonneg (‖WithLp.toLp 2 x‖ - ‖WithLp.toLp 2 y‖)]
    have hcross : -‖M‖ * (z ⬝ᵥ z) ≤ 2 * (x ⬝ᵥ (M *ᵥ y)) := by
      have h1 : -(2 * (‖M‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖)) ≤ 2 * (x ⬝ᵥ (M *ᵥ y)) := by
        linarith [(abs_le.mp hcs).1]
      have h2 : 2 * (‖M‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) ≤ ‖M‖ * (z ⬝ᵥ z) := by
        rw [hz_split]
        calc 2 * (‖M‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖)
            = ‖M‖ * (2 * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) := by ring
          _ ≤ ‖M‖ * (x ⬝ᵥ x + y ⬝ᵥ y) := mul_le_mul_of_nonneg_left h2xy (norm_nonneg M)
      linarith
    rw [hquad_id z]
    linarith
  have hle_min : 1 - ‖M‖ ≤ hH_P.minEigenvalue := by
    obtain ⟨i, hi⟩ := hH_P.isLeast_range_eigenvalues_minEigenvalue.1
    have hmem : hH_P.minEigenvalue ∈ spectrum ℝ (Pᵀ * P) := by
      rw [← hi]; exact hH_P.eigenvalues_mem_spectrum_real i
    obtain ⟨z, hz_ne, hz_eig⟩ :=
      (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hH_P).mp hmem
    have hzz_pos : 0 < z ⬝ᵥ z := dotProduct_self_pos_of_ne_zero hz_ne
    have hquad_eig : z ⬝ᵥ (Pᵀ * P) *ᵥ z = hH_P.minEigenvalue * (z ⬝ᵥ z) := by
      rw [hz_eig, dotProduct_smul, smul_eq_mul]
    exact le_of_mul_le_mul_right ((hquad_lower z).trans_eq hquad_eig) hzz_pos
  have hmin_le : hH_P.minEigenvalue ≤ 1 - ‖M‖ := by
    by_cases hM0 : ‖M‖ = 0
    · obtain ⟨k₀⟩ := ‹Nonempty (p ⊕ q)›
      let z₀ : p ⊕ q → ℝ := Pi.single k₀ 1
      have hzz : z₀ ⬝ᵥ z₀ = 1 := by simp [z₀]
      have hM_zero : M = 0 := norm_eq_zero.mp hM0
      have hquad_z₀ : z₀ ⬝ᵥ (Pᵀ * P) *ᵥ z₀ = 1 := by
        rw [hquad_id z₀, hM_zero, zero_mulVec, dotProduct_zero, mul_zero, add_zero, hzz]
      have hlow := hH_P.minEigenvalue_mul_dotProduct_le z₀
      rw [hzz, hquad_z₀, mul_one] at hlow
      linarith
    · have hM_pos : 0 < ‖M‖ := lt_of_le_of_ne (norm_nonneg M) (Ne.symm hM0)
      have hq_ne : Nonempty q := by
        by_contra hq_emp
        have : IsEmpty q := not_nonempty_iff.mp hq_emp
        have hM0' : M = 0 := Subsingleton.elim _ _
        exact hM0 (by rw [hM0', norm_zero])
      obtain ⟨v₀, hv₀_norm, _, hv₀_map⟩ := exists_unit_eigenvector_conjTranspose_mul_self M
      let u₀ : EuclideanSpace ℝ p := M.toEuclideanLin v₀
      let x₀ : p → ℝ := -(‖M‖⁻¹ • u₀.ofLp)
      let y₀ : q → ℝ := v₀.ofLp
      let z₀ : p ⊕ q → ℝ := Sum.elim x₀ y₀
      have hu₀_norm : ‖u₀‖ = ‖M‖ := hv₀_map
      have hyy : y₀ ⬝ᵥ y₀ = 1 := by
        have h1 : ‖v₀‖ ^ 2 = y₀ ⬝ᵥ y₀ := by
          rw [EuclideanSpace.norm_sq_eq]; simp [y₀, dotProduct, Real.norm_eq_abs, sq]
        rw [← h1, hv₀_norm, one_pow]
      have huu : u₀.ofLp ⬝ᵥ u₀.ofLp = ‖M‖ ^ 2 := by
        have h1 : ‖u₀‖ ^ 2 = u₀.ofLp ⬝ᵥ u₀.ofLp := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
        rw [← h1, hu₀_norm]
      have hxx : x₀ ⬝ᵥ x₀ = 1 := by
        simp only [x₀, neg_dotProduct, dotProduct_neg, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, huu]
        field_simp [hM_pos.ne']
      have hzz : z₀ ⬝ᵥ z₀ = 2 := by
        rw [dotProduct_sumElim, hxx, hyy]; norm_num
      have hM_y₀ : M *ᵥ y₀ = u₀.ofLp := rfl
      have hxy : x₀ ⬝ᵥ (M *ᵥ y₀) = -‖M‖ := by
        rw [hM_y₀]
        simp only [x₀, neg_dotProduct, smul_dotProduct, smul_eq_mul, huu]
        field_simp [hM_pos.ne']
      have hquad_z₀ : z₀ ⬝ᵥ (Pᵀ * P) *ᵥ z₀ = (1 - ‖M‖) * 2 := by
        rw [hquad_id z₀]
        change (z₀ ⬝ᵥ z₀) + 2 * (x₀ ⬝ᵥ (M *ᵥ y₀)) = (1 - ‖M‖) * 2
        rw [hzz, hxy]
        ring
      have hlow := hH_P.minEigenvalue_mul_dotProduct_le z₀
      rw [hzz, hquad_z₀] at hlow
      linarith
  have heq1 : (isHermitian_conjTranspose_mul_self P).minEigenvalue = 1 - ‖M‖ := by
    rw [IsHermitian.minEigenvalue_congr hPtP_eq _ hH_P]
    exact le_antisymm hmin_le hle_min
  have heq2 : (isHermitian_conjTranspose_mul_self P).minEigenvalue =
      1 - Real.cos (minPrincipalAngle (rangeSubspace U) (rangeSubspace V)) := by
    rw [heq1, cos_minPrincipalAngle_rangeSubspace_eq_l2OpNorm_transpose_mul hU hV]
  exact ⟨heq1, heq2⟩

/-- Reindexing both sides of a matrix product `P * D * Pᵀ` preserves the product. -/
private lemma reindex_mul_diagonal_mul_transpose {n α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (P : Matrix n α ℝ) (d : α → ℝ) (e : α ≃ β) :
    P.reindex (Equiv.refl n) e * diagonal (d ∘ e.symm) * (P.reindex (Equiv.refl n) e)ᵀ =
      P * diagonal d * Pᵀ := by
  ext i j
  simp only [Matrix.mul_apply, reindex_apply, submatrix_apply, Equiv.refl_symm,
    Equiv.refl_apply, transpose_apply, diagonal_apply, Function.comp_apply]
  refine Fintype.sum_equiv e.symm _ _ fun k₂ ↦ ?_
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun k₁ ↦ ?_
  simp only [e.symm.injective.eq_iff]

private lemma one_sub_cos_minPrincipalAngle_pos_of_isUnit {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hrank : A.rank + Fintype.card m = Fintype.card n) :
    0 < 1 - Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ)) := by
  have hdisj_ker : Disjoint (kerSubspace A) (kerSubspace B) :=
    (PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker hA hB).mp hK
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hBr : A.rank + B.rank = Fintype.card n := by rwa [HasFullRowRank.rank_eq_card hB]
  have hdisj_range : Disjoint (rangeSubspace A) (rangeSubspace Bᵀ) :=
    (disjoint_rangeSubspace_iff_disjoint_kerSubspace hAsymm hBr).mpr hdisj_ker
  exact one_sub_cos_minPrincipalAngle_pos_of_disjoint _ _ hdisj_range

private lemma posDef_reindex_transpose_mul {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α] [Nonempty n] [Nonempty α] (P0 : Matrix n α ℝ)
    (e : α ≃ n) (hP0_pos : 0 < (isHermitian_conjTranspose_mul_self P0).minEigenvalue) :
    let P : Matrix n n ℝ := P0.reindex (Equiv.refl n) e
    (Pᵀ * P).PosDef ∧ IsUnit P ∧
      (isHermitian_conjTranspose_mul_self P).minEigenvalue =
        (isHermitian_conjTranspose_mul_self P0).minEigenvalue := by
  classical
  intro P
  have hPtP_re : Pᵀ * P = (P0ᵀ * P0).reindex e e := by
    ext i j
    simp only [P, Matrix.mul_apply, reindex_apply, submatrix_apply, transpose_apply,
      Equiv.refl_symm, Equiv.refl_apply]
  have hP0tP0_eq : P0ᵀ * P0 = P0ᴴ * P0 := by simp [conjTranspose_eq_transpose_of_trivial]
  have hP0tP0_herm : (P0ᵀ * P0).IsHermitian := by
    rw [hP0tP0_eq]; exact isHermitian_conjTranspose_mul_self P0
  have hP0tP0_pd : (P0ᴴ * P0).PosDef :=
    (isHermitian_conjTranspose_mul_self P0).posDef_iff_minEigenvalue_pos.mpr hP0_pos
  have hPtP_pd : (Pᵀ * P).PosDef := by
    rw [hPtP_re, posDef_iff_dotProduct_mulVec]
    refine ⟨hP0tP0_herm.submatrix e.symm, fun x hx ↦ ?_⟩
    let y : α → ℝ := x ∘ e
    have hy_ne : y ≠ 0 := fun hy0 ↦ hx (funext fun i ↦ by
      have h := congrFun hy0 (e.symm i)
      simpa [y, Equiv.apply_symm_apply] using h)
    have hquad : star x ⬝ᵥ (P0ᵀ * P0).reindex e e *ᵥ x =
        star y ⬝ᵥ (P0ᵀ * P0) *ᵥ y := by
      symm
      simp only [star_trivial, dotProduct, mulVec, reindex_apply, submatrix_apply, y]
      refine Fintype.sum_equiv e _ _ fun k₁ ↦ ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      congr 1
      exact Fintype.sum_equiv e _ _ fun k₂ ↦ by simp only [Equiv.symm_apply_apply]
    rw [hquad]
    simpa [hP0tP0_eq] using (posDef_iff_dotProduct_mulVec.mp hP0tP0_pd).2 hy_ne
  have hP_unit : IsUnit P := by
    rw [isUnit_iff_isUnit_det]
    have hdet_sq : IsUnit (P.det * P.det) := by
      nth_rw 1 [← det_transpose P]
      rw [← det_mul]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hPtP_pd.isUnit
    exact isUnit_of_mul_isUnit_left hdet_sq
  have hmin_eq : (isHermitian_conjTranspose_mul_self P).minEigenvalue =
      (isHermitian_conjTranspose_mul_self P0).minEigenvalue := by
    have hH0 := isHermitian_conjTranspose_mul_self P0
    have hHP := isHermitian_conjTranspose_mul_self P
    have h1 : Pᵀ * P = Pᴴ * P := by simp [conjTranspose_eq_transpose_of_trivial]
    have hspec_eq : ∀ lam : ℝ, lam ∈ spectrum ℝ (Pᴴ * P) ↔ lam ∈ spectrum ℝ (P0ᴴ * P0) := by
      intro lam
      rw [IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hHP,
        IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hH0]
      constructor
      · rintro ⟨x, hx_ne, hx_eig⟩
        refine ⟨x ∘ e, fun h0 ↦ hx_ne (funext fun i ↦ by
          have := congrFun h0 (e.symm i); simpa [Equiv.apply_symm_apply] using this), ?_⟩
        ext k₁
        have hk := congrFun hx_eig (e k₁)
        simp only [← h1, hPtP_re, mulVec, dotProduct, reindex_apply, submatrix_apply,
          Pi.smul_apply, smul_eq_mul] at hk
        have he_sum : ∑ k₂, (P0ᵀ * P0) k₁ k₂ * x (e k₂) =
            ∑ i, (P0ᵀ * P0) k₁ (e.symm i) * x i :=
          Fintype.sum_equiv e _ _ fun k₂ ↦ by simp only [Equiv.symm_apply_apply]
        change ∑ k₂, (P0ᴴ * P0) k₁ k₂ * x (e k₂) = lam * x (e k₁)
        rw [← hP0tP0_eq, he_sum]
        simpa [Equiv.symm_apply_apply] using hk
      · rintro ⟨y, hy_ne, hy_eig⟩
        refine ⟨y ∘ e.symm, fun h0 ↦ hy_ne (funext fun k ↦ by
          have := congrFun h0 (e k); simpa [Equiv.symm_apply_apply] using this), ?_⟩
        ext i
        have hi := congrFun hy_eig (e.symm i)
        simp only [← hP0tP0_eq, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
        change ∑ j, (Pᴴ * P) i j * y (e.symm j) = lam * y (e.symm i)
        rw [← h1, hPtP_re]
        simp only [reindex_apply, submatrix_apply]
        have he_sum : ∑ j, (P0ᵀ * P0) (e.symm i) (e.symm j) * y (e.symm j) =
            ∑ k, (P0ᵀ * P0) (e.symm i) k * y k :=
          Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
        rw [he_sum, hi]
    have hmin_le1 : hHP.minEigenvalue ≤ hH0.minEigenvalue := by
      obtain ⟨k, hk⟩ := hH0.isLeast_range_eigenvalues_minEigenvalue.1
      exact IsHermitian.minEigenvalue_le_of_mem_spectrum hHP ((hspec_eq _).mpr
        (by rw [← hk]; exact hH0.eigenvalues_mem_spectrum_real k))
    have hmin_le2 : hH0.minEigenvalue ≤ hHP.minEigenvalue := by
      obtain ⟨k, hk⟩ := hHP.isLeast_range_eigenvalues_minEigenvalue.1
      exact IsHermitian.minEigenvalue_le_of_mem_spectrum hH0 ((hspec_eq _).mp
        (by rw [← hk]; exact hHP.eigenvalues_mem_spectrum_real k))
    exact le_antisymm hmin_le1 hmin_le2
  exact ⟨hPtP_pd, hP_unit, hmin_eq⟩

private lemma l2OpNorm_inv_eq_sqrt_inv_of_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {P : Matrix n n ℝ} (hP_unit : IsUnit P) (hPtP_pd : (Pᵀ * P).PosDef)
    {c : ℝ} (hc_pos : 0 < c) (hmin : (isHermitian_conjTranspose_mul_self P).minEigenvalue = c) :
    ‖P⁻¹‖ = (Real.sqrt c)⁻¹ := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hPtP_inv : (Pᴴ * P)⁻¹ = P⁻¹ * (P⁻¹)ᴴ := by
    have hPt_det : IsUnit (Pᴴ).det := by
      simpa [conjTranspose_eq_transpose_of_trivial, det_transpose] using hP_det
    calc (Pᴴ * P)⁻¹ = P⁻¹ * (Pᴴ)⁻¹ := Matrix.mul_inv_rev Pᴴ P
      _ = P⁻¹ * (P⁻¹)ᴴ := by rw [conjTranspose_nonsing_inv]
  have hsq : ‖P⁻¹‖ ^ 2 = c⁻¹ := by
    have h1 : ‖P⁻¹‖ ^ 2 = ‖(Pᴴ * P)⁻¹‖ := by
      rw [pow_two, ← l2_opNorm_conjTranspose, ← l2_opNorm_conjTranspose_mul_self (P⁻¹)ᴴ,
        conjTranspose_conjTranspose, ← hPtP_inv]
    have hPtP_pd' : (Pᴴ * P).PosDef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hPtP_pd
    rw [h1, hPtP_pd'.l2_opNorm_inv_eq_inv_minEigenvalue]
    have heq := IsHermitian.minEigenvalue_congr (rfl : Pᴴ * P = Pᴴ * P)
      hPtP_pd'.isHermitian (isHermitian_conjTranspose_mul_self P)
    rw [heq, hmin]
  have hrhs_sq : ((Real.sqrt c)⁻¹) ^ 2 = c⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hc_pos.le]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans hrhs_sq.symm)

private lemma minEigenvalue_sumElim_diagonal {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [Nonempty m] {r : ℕ} (hr : 0 < r)
    {d : Fin r → ℝ} (hd_anti : Antitone d)
    {σ : Fin (Fintype.card m) → ℝ} (hσ_anti : Antitone σ) (hσ_nn : ∀ j, 0 ≤ σ j)
    {γ : ℝ} (hγ : 0 < γ) (e : Fin r ⊕ Fin (Fintype.card m) ≃ n)
    {diagVec : Fin r ⊕ Fin (Fintype.card m) → ℝ}
    (hdiag : diagVec = Sum.elim d (fun j ↦ γ * σ j ^ 2))
    {Sγ : Matrix n n ℝ} (hSγ : Sγ = diagonal (diagVec ∘ e.symm)) (hS_pd : Sγ.PosDef) :
    hS_pd.isHermitian.minEigenvalue =
      min (d ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
        (γ * σ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ^ 2) := by
  subst hdiag; subst hSγ
  let dLast := d ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  let σLast := σ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let val : ℝ := min dLast (γ * σLast ^ 2)
  have hval_le : ∀ i : n, val ≤ Sum.elim d (fun j ↦ γ * σ j ^ 2) (e.symm i) := by
    intro i
    rcases he : e.symm i with j | j
    · exact (min_le_left _ _).trans (hd_anti (Nat.le_sub_one_of_lt j.isLt))
    · have hj_le : j ≤ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
        Nat.le_sub_one_of_lt j.isLt
      have hsq_j : γ * σLast ^ 2 ≤ γ * σ j ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hσ_nn _) (hσ_anti hj_le) 2) hγ.le
      exact (min_le_right _ _).trans hsq_j
  have hle1 : val ≤ hS_pd.isHermitian.minEigenvalue := by
    rw [IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
    exact le_eigenvalues₀_last_diagonal hval_le
  have hle2 : hS_pd.isHermitian.minEigenvalue ≤ val := by
    have hsingle : ∀ i₀ : n,
        hS_pd.isHermitian.minEigenvalue ≤ Sum.elim d (fun j ↦ γ * σ j ^ 2) (e.symm i₀) := by
      intro i₀
      let vᵢ : n → ℝ := Pi.single i₀ 1
      have hlow := hS_pd.isHermitian.minEigenvalue_mul_dotProduct_le vᵢ
      have hquad : vᵢ ⬝ᵥ diagonal (Sum.elim d (fun j ↦ γ * σ j ^ 2) ∘ e.symm) *ᵥ vᵢ =
          Sum.elim d (fun j ↦ γ * σ j ^ 2) (e.symm i₀) := by
        simp [vᵢ]
      have hdot1 : vᵢ ⬝ᵥ vᵢ = 1 := by simp [vᵢ]
      rw [hquad, hdot1, mul_one] at hlow
      exact hlow
    refine le_min ?_ ?_
    · calc hS_pd.isHermitian.minEigenvalue
          ≤ Sum.elim d (fun j ↦ γ * σ j ^ 2)
              (e.symm (e (Sum.inl ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩))) := hsingle _
        _ = dLast := by simp [dLast]
    · let j₀ : Fin (Fintype.card m) :=
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      calc hS_pd.isHermitian.minEigenvalue
          ≤ Sum.elim d (fun j ↦ γ * σ j ^ 2) (e.symm (e (Sum.inr j₀))) := hsingle _
        _ = γ * σLast ^ 2 := by simp [σLast, j₀]
  exact le_antisymm hle2 hle1

/-- **Augmented congruence decomposition and principal-angle condition formula**:
when `A` is positive semidefinite, `B` has full row rank, `saddleBlockMatrix A B` is invertible,
`A.rank + Fintype.card m = Fintype.card n`, `0 < γ`, and `[Nonempty m]`, there exist an invertible
square matrix `P : Matrix n n ℝ` and an invertible positive-definite diagonal matrix
`Sγ : Matrix n n ℝ` with `μ_min(Sγ) = min (hA.minPosEigenvalue hAr) (γ * Bᵀ.minSingularValue ^ 2)`,
such that `A + γ • (Bᵀ * B) = P * Sγ * Pᵀ`, `‖P⁻¹‖ = (Real.sqrt (1 - cos θ_min))⁻¹`,
and `(‖P⁻¹‖ ^ 2)⁻¹ = 1 - cos(θ_min)`. -/
theorem PosSemidef.exists_aug_decomp_and_rho_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hrank : A.rank + Fintype.card m = Fintype.card n) (hAr : 0 < A.rank) {γ : ℝ} (hγ : 0 < γ) :
    let _ : Nonempty n := Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := m); omega)
    ∃ (P Sγ : Matrix n n ℝ) (_hP : IsUnit P) (hS : Sγ.PosDef),
      A + γ • (Bᵀ * B) = P * Sγ * Pᵀ ∧
      (∀ i j, i ≠ j → Sγ i j = 0) ∧
      hS.isHermitian.minEigenvalue =
        min (PosSemidef.minPosEigenvalue hA hAr) (γ * Bᵀ.minSingularValue ^ 2) ∧
      ‖P⁻¹‖ =
        (Real.sqrt (1 - Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ))))⁻¹ ∧
      (‖P⁻¹‖ ^ (2 : ℕ))⁻¹ =
        1 - Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ)) := by
  have hn_pos : 0 < Fintype.card n := by
    have hm_pos : 0 < Fintype.card m := Fintype.card_pos
    omega
  have : Nonempty n := Fintype.card_pos_iff.mp hn_pos
  obtain ⟨U, d, hUtU, hd_anti, hd_pos, hd_last, hA_eq, hrangeU⟩ :=
    PosSemidef.exists_reduced_eigendecomp hA
  obtain ⟨_, σ, V, _, _, hVtV, hσ_anti, hσ_pos, hσ_min, _, hBtB_eq, hrangeV⟩ :=
    HasFullRowRank.exists_reduced_svd hB
  let P0 : Matrix n (Fin A.rank ⊕ Fin (Fintype.card m)) ℝ := fromCols U V
  let eFin : Fin A.rank ⊕ Fin (Fintype.card m) ≃ Fin (Fintype.card n) :=
    finSumFinEquiv.trans (finCongr hrank)
  let e : Fin A.rank ⊕ Fin (Fintype.card m) ≃ n := eFin.trans (Fintype.equivFin n).symm
  let P : Matrix n n ℝ := P0.reindex (Equiv.refl n) e
  let diagVec : Fin A.rank ⊕ Fin (Fintype.card m) → ℝ :=
    Sum.elim d (fun j ↦ γ * σ j ^ 2)
  let Sγ : Matrix n n ℝ := diagonal (diagVec ∘ e.symm)
  have hdiag_pos : ∀ k, 0 < diagVec k := by
    rintro (j | j)
    · exact hd_pos j
    · exact mul_pos hγ (sq_pos_of_pos (hσ_pos j))
  have hS_pd : Sγ.PosDef := PosDef.diagonal fun i ↦ hdiag_pos (e.symm i)
  have hAγ_eq : A + γ • (Bᵀ * B) = P * Sγ * Pᵀ := by
    have h1 : A = P0 * fromBlocks (diagonal d) 0 0 0 * P0ᵀ := by
      refine hA_eq.trans ?_
      ext i₁ i₂
      simp [P0, Matrix.mul_apply, Fintype.sum_sum_type]
    have h2 : γ • (Bᵀ * B) = P0 * fromBlocks 0 0 0 (diagonal fun j ↦ γ * σ j ^ 2) * P0ᵀ := by
      have hBtB_smul : γ • (Bᵀ * B) = V * diagonal (fun j ↦ γ * σ j ^ 2) * Vᵀ := by
        rw [hBtB_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext i j
        simp [diagonal_apply]
      refine hBtB_smul.trans ?_
      ext i₁ i₂
      simp [P0, Matrix.mul_apply, Fintype.sum_sum_type]
    have hsum : fromBlocks (diagonal d) (0 : Matrix (Fin A.rank) (Fin (Fintype.card m)) ℝ) 0 0 +
        fromBlocks 0 0 0 (diagonal fun j ↦ γ * σ j ^ 2) = diagonal diagVec := by
      ext (i | i) (j | j) <;> simp [diagVec, diagonal_apply]
    have hP0_eq : A + γ • (Bᵀ * B) = P0 * diagonal diagVec * P0ᵀ := by
      calc A + γ • (Bᵀ * B)
          = P0 * fromBlocks (diagonal d) 0 0 0 * P0ᵀ +
              P0 * fromBlocks 0 0 0 (diagonal fun j ↦ γ * σ j ^ 2) * P0ᵀ :=
              congrArg₂ (· + ·) h1 h2
        _ = P0 * (fromBlocks (diagonal d) 0 0 0 +
              fromBlocks 0 0 0 (diagonal fun j ↦ γ * σ j ^ 2)) * P0ᵀ := by
              rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = P0 * diagonal diagVec * P0ᵀ := by rw [hsum]
    rw [hP0_eq]
    exact (reindex_mul_diagonal_mul_transpose P0 diagVec e).symm
  have hangle_eq : minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ) =
      minPrincipalAngle (rangeSubspace U) (rangeSubspace V) := by
    rw [hrangeU, hrangeV]
  have hone_sub_pos :
      0 < 1 - Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ)) :=
    one_sub_cos_minPrincipalAngle_pos_of_isUnit hA hB hK hrank
  have hP0_eq_PtP :
      (isHermitian_conjTranspose_mul_self P0).minEigenvalue =
        1 - Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ)) := by
    rw [(minEigenvalue_fromCols_transpose_mul_self hUtU hVtV).2, hangle_eq]
  obtain ⟨hPtP_pd, hP_unit, hPtP_re_min⟩ :=
    posDef_reindex_transpose_mul P0 e (hP0_eq_PtP ▸ hone_sub_pos)
  have hPtP_min_eq :
      (isHermitian_conjTranspose_mul_self P).minEigenvalue =
        1 - Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ)) :=
    hPtP_re_min.trans hP0_eq_PtP
  have hP_inv_norm :
      ‖P⁻¹‖ =
        (Real.sqrt (1 - Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ))))⁻¹ :=
    l2OpNorm_inv_eq_sqrt_inv_of_minEigenvalue hP_unit hPtP_pd hone_sub_pos hPtP_min_eq
  have hP_inv_sq :
      (‖P⁻¹‖ ^ (2 : ℕ))⁻¹ =
        1 - Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ)) := by
    rw [hP_inv_norm, inv_pow, Real.sq_sqrt hone_sub_pos.le, inv_inv]
  have hS_min :
      hS_pd.isHermitian.minEigenvalue =
        min (PosSemidef.minPosEigenvalue hA hAr) (γ * Bᵀ.minSingularValue ^ 2) := by
    rw [← hd_last hAr, ← hσ_min]
    exact minEigenvalue_sumElim_diagonal hAr hd_anti hσ_anti (fun j ↦ (hσ_pos j).le) hγ e rfl rfl
      hS_pd
  refine ⟨P, Sγ, hP_unit, hS_pd, hAγ_eq, ?_, hS_min, hP_inv_norm, hP_inv_sq⟩
  intro i j hij
  exact diagonal_apply_ne _ hij

end GramPrincipalAngle

/-! ### 3. Scalar Augmentation Bounds for `rank A = card n - card m` -/

section LowestRankBounds

/-- **Principal-angle lower bound on the smallest eigenvalue of the scalar-augmented leading
block**:
`(1 - cos θ_min) * min (PosSemidef.minPosEigenvalue hA hAr) (γ * Bᵀ.minSingularValue ^ 2) ≤`
`μ_min(A_γ)`. -/
theorem PosSemidef.minEigenvalue_add_smul_ge_one_sub_cos {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hrank : A.rank + Fintype.card m = Fintype.card n) (hAr : 0 < A.rank) {γ : ℝ} (hγ : 0 < γ) :
    let _ : Nonempty n := Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := m); omega)
    (1 - Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ))) *
        min (PosSemidef.minPosEigenvalue hA hAr) (γ * Bᵀ.minSingularValue ^ 2) ≤
      (PosSemidef.posDef_add_smul_transpose_mul hA hB hK hγ).isHermitian.minEigenvalue := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := m); omega)
  have hAγ_pd := PosSemidef.posDef_add_smul_transpose_mul hA hB hK hγ
  obtain ⟨P, Sγ, _, hS_pd, hAγ_eq, _, hS_min, _, hP_inv_sq⟩ :=
    PosSemidef.exists_aug_decomp_and_rho_eq hA hB hK hrank hAr hγ
  have hAγ_inv : (A + γ • (Bᵀ * B))⁻¹ = (Pᵀ)⁻¹ * Sγ⁻¹ * P⁻¹ := by
    rw [hAγ_eq, Matrix.mul_inv_rev (P * Sγ) Pᵀ, Matrix.mul_inv_rev P Sγ, Matrix.mul_assoc]
  have hnorm_inv : ‖(A + γ • (Bᵀ * B))⁻¹‖ ≤ ‖Sγ⁻¹‖ * ‖P⁻¹‖ ^ 2 := by
    rw [hAγ_inv]
    calc ‖(Pᵀ)⁻¹ * Sγ⁻¹ * P⁻¹‖
        ≤ ‖(Pᵀ)⁻¹ * Sγ⁻¹‖ * ‖P⁻¹‖ := l2_opNorm_mul _ _
      _ ≤ (‖(Pᵀ)⁻¹‖ * ‖Sγ⁻¹‖) * ‖P⁻¹‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖Sγ⁻¹‖ * ‖P⁻¹‖ ^ 2 := by rw [← transpose_nonsing_inv, l2OpNorm_transpose P⁻¹]; ring
  rw [hAγ_pd.l2_opNorm_inv_eq_inv_minEigenvalue, hS_pd.l2_opNorm_inv_eq_inv_minEigenvalue,
    hS_min] at hnorm_inv
  have hmin_pos : 0 < min (PosSemidef.minPosEigenvalue hA hAr) (γ * Bᵀ.minSingularValue ^ 2) :=
    lt_min (PosSemidef.minPosEigenvalue_pos hA hAr)
      (mul_pos hγ (sq_pos_of_pos (transpose_minSingularValue_pos_of_hasFullRowRank hB)))
  have hnorm_le_inv : hAγ_pd.isHermitian.minEigenvalue⁻¹ ≤
      (min (PosSemidef.minPosEigenvalue hA hAr) (γ * Bᵀ.minSingularValue ^ 2) *
        (‖P⁻¹‖ ^ 2)⁻¹)⁻¹ := by
    rw [mul_inv, inv_inv]
    exact hnorm_inv
  have hres := inv_anti₀ (inv_pos.mpr hAγ_pd.minEigenvalue_pos) hnorm_le_inv
  rw [inv_inv, inv_inv, hP_inv_sq, mul_comm] at hres
  exact hres

/-- **Lowest-rank scalar augmentation bound**: when `A` is positive
semidefinite with `A.rank + Fintype.card m = Fintype.card n` and `0 < A.rank`, `B` has full
row rank, and `saddleBlockMatrix A B` is invertible, there exists a constant `ρ` independent of
`γ` with `0 < ρ ≤ 1` (and `ρ = 1` when `rangeSubspace A ⟂ rangeSubspace Bᵀ`) such that for all
`0 < γ`,
`ρ * min (PosSemidef.minPosEigenvalue hA hAr) (γ * Bᵀ.minSingularValue ^ 2) ≤`
`μ_min(A + γ • Bᵀ B)`. -/
theorem PosSemidef.minEigenvalue_add_smul_ge_rho_mul_min {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hrank : A.rank + Fintype.card m = Fintype.card n) (hAr : 0 < A.rank) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      (rangeSubspace A ⟂ rangeSubspace Bᵀ → ρ = 1) ∧
      ∀ {γ : ℝ} (hγ : 0 < γ),
        let _ : Nonempty n := Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := m); omega)
        ρ * min (PosSemidef.minPosEigenvalue hA hAr) (γ * Bᵀ.minSingularValue ^ 2) ≤
          (PosSemidef.posDef_add_smul_transpose_mul hA hB hK hγ).isHermitian.minEigenvalue := by
  let ρ : ℝ := 1 - Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ))
  have hρ_pos : 0 < ρ := one_sub_cos_minPrincipalAngle_pos_of_isUnit hA hB hK hrank
  have hρ_le : ρ ≤ 1 := by
    have hcos_nn := cos_minPrincipalAngle_nonneg (rangeSubspace A) (rangeSubspace Bᵀ)
    linarith
  have hρ_orth : rangeSubspace A ⟂ rangeSubspace Bᵀ → ρ = 1 := fun horth ↦ by
    have hcos0 : Real.cos (minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ)) = 0 := by
      rw [cos_minPrincipalAngle_eq_opNorm, ← Submodule.cosThetaMap_def,
        (Submodule.cosThetaMap_eq_zero_iff (rangeSubspace A) (rangeSubspace Bᵀ)).mpr horth,
        norm_zero]
    simp [ρ, hcos0]
  exact ⟨ρ, hρ_pos, hρ_le, hρ_orth, fun {γ} hγ ↦
    PosSemidef.minEigenvalue_add_smul_ge_one_sub_cos hA hB hK hrank hAr hγ⟩

/-- **Lowest-rank positive saddle-point eigenvalue bound (range form)**:
when `A` is positive semidefinite with `A.rank + Fintype.card m = Fintype.card n` and
`0 < A.rank`, `B` has full row rank, and `saddleBlockMatrix A B` is invertible, every positive
eigenvalue `lam` of `saddleBlockMatrix A B` satisfies
`min (μ_min⁺(A) * (1 - cos θ_min)) (σ_min(B) * √(1 - cos θ_min)) ≤ lam`, where
`θ_min = minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ)`. -/
theorem PosSemidef.pos_eigenvalue_ge_of_rank_eq_sub {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hrank : A.rank + Fintype.card m = Fintype.card n) (hAr : 0 < A.rank) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) (hpos : 0 < lam) :
    let θ := minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ)
    min (PosSemidef.minPosEigenvalue hA hAr * (1 - Real.cos θ))
        (Bᵀ.minSingularValue * Real.sqrt (1 - Real.cos θ)) ≤ lam := by
  dsimp only
  by_cases hm : Nonempty m
  · have : Nonempty n := Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := m); omega)
    let θ := minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ)
    let c := 1 - Real.cos θ
    let b := min (PosSemidef.minPosEigenvalue hA hAr * c) (Bᵀ.minSingularValue * Real.sqrt c)
    have hc_pos : 0 < c := one_sub_cos_minPrincipalAngle_pos_of_isUnit hA hB hK hrank
    have hs_pos : 0 < Bᵀ.minSingularValue := transpose_minSingularValue_pos_of_hasFullRowRank hB
    have hb_pos : 0 < b :=
      lt_min (mul_pos (PosSemidef.minPosEigenvalue_pos hA hAr) hc_pos)
        (mul_pos hs_pos (Real.sqrt_pos.mpr hc_pos))
    let γ : ℝ := b⁻¹
    have hγ_pos : 0 < γ := inv_pos.mpr hb_pos
    have hWbound := PosSemidef.pos_eigenvalue_ge_min_smul_one hA hB hK hγ_pos hlam hpos
    have hb_le_1 : b ≤ PosSemidef.minPosEigenvalue hA hAr * c := min_le_left _ _
    have hb_le_2 : b ≤ Bᵀ.minSingularValue * Real.sqrt c := min_le_right _ _
    have hcγs : b ≤ c * (γ * Bᵀ.minSingularValue ^ 2) := by
      have hsq : b ^ 2 ≤ Bᵀ.minSingularValue ^ 2 * c := by
        calc b ^ 2 ≤ (Bᵀ.minSingularValue * Real.sqrt c) ^ 2 :=
              pow_le_pow_left₀ hb_pos.le hb_le_2 2
          _ = Bᵀ.minSingularValue ^ 2 * c := by rw [mul_pow, Real.sq_sqrt hc_pos.le]
      have hdiv : b ≤ c * Bᵀ.minSingularValue ^ 2 / b := (le_div_iff₀ hb_pos).mpr (by linarith)
      simpa only [γ, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hdiv
    have hAγ_ge : b ≤
        (PosSemidef.posDef_add_smul_transpose_mul hA hB hK hγ_pos).isHermitian.minEigenvalue :=
      calc b ≤ c * min (PosSemidef.minPosEigenvalue hA hAr) (γ * Bᵀ.minSingularValue ^ 2) := by
              rw [mul_min_of_nonneg _ _ hc_pos.le]
              exact le_min (by linarith) hcγs
        _ ≤ (PosSemidef.posDef_add_smul_transpose_mul hA hB hK hγ_pos).isHermitian.minEigenvalue :=
            PosSemidef.minEigenvalue_add_smul_ge_one_sub_cos hA hB hK hrank hAr hγ_pos
    have hγ_inv : γ⁻¹ = b := inv_inv b
    calc b = min b γ⁻¹ := by rw [hγ_inv, min_self]
      _ ≤ min
            (PosSemidef.posDef_add_smul_transpose_mul hA hB hK hγ_pos).isHermitian.minEigenvalue
            γ⁻¹ :=
          min_le_min_right γ⁻¹ hAγ_ge
      _ ≤ lam := hWbound
  · have hEmp : IsEmpty m := not_nonempty_iff.mp hm
    have hs0 : Bᵀ.minSingularValue = 0 := by
      rw [transpose_minSingularValue_eq]
      exact B.toEuclideanLin.singularValues_of_finrank_le_right (by simp [finrank_euclideanSpace])
    rw [hs0, zero_mul]
    exact (min_le_right _ _).trans hpos.le

/-- **Lowest-rank positive saddle-point eigenvalue bound (kernel form)**: when `A` is positive
semidefinite with `A.rank + Fintype.card m = Fintype.card n` and `0 < A.rank`, `B` has full
row rank, and `saddleBlockMatrix A B` is invertible, every positive eigenvalue `lam` of
`saddleBlockMatrix A B` satisfies
`min (μ_min⁺(A) * (1 - cos ψ_min)) (σ_min(B) * √(1 - cos ψ_min)) ≤ lam`, where
`ψ_min = minPrincipalAngle (kerSubspace A) (kerSubspace B)` is the minimum principal angle
between the kernels of `A` and `B`. -/
theorem PosSemidef.pos_eigenvalue_ge_ker_of_rank_eq_sub {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hrank : A.rank + Fintype.card m = Fintype.card n) (hAr : 0 < A.rank) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) (hpos : 0 < lam) :
    let ψ := minPrincipalAngle (kerSubspace A) (kerSubspace B)
    min (PosSemidef.minPosEigenvalue hA hAr * (1 - Real.cos ψ))
        (Bᵀ.minSingularValue * Real.sqrt (1 - Real.cos ψ)) ≤ lam := by
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hBr : A.rank + B.rank = Fintype.card n := by rwa [HasFullRowRank.rank_eq_card hB]
  rw [IsSymm.minPrincipalAngle_kerSubspace_eq_rangeSubspace hAsymm hBr]
  exact PosSemidef.pos_eigenvalue_ge_of_rank_eq_sub hA hB hK hrank hAr hlam hpos

end LowestRankBounds

/-! ### 4. Concrete `Fin 3` / `Fin 2` Lowest-Rank Non-Vacuity Witness -/

section Witness

/-- **Lowest-rank `Fin 3` / `Fin 2` witness**: on the non-diagonal rank-1 leading block
`A` and full-row-rank `2 × 3` matrix `B` from `saddleBlockMatrix_finThree_finTwo_witness`
(`A.rank + 2 = 3`, `θ_min = ψ_min = π / 4`), every positive eigenvalue `lam` of
`saddleBlockMatrix A B` satisfies the lowest-rank positive-eigenvalue lower bound
`min (2 * (1 - √2 / 2)) (√(1 - √2 / 2)) ≤ lam`. -/
theorem lowestRank_finThree_finTwo_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ)
      (_hA : A.PosSemidef) (_hAr : 0 < A.rank),
      ¬ IsUnit A ∧ B.HasFullRowRank ∧ IsUnit (saddleBlockMatrix A B) ∧
      A.rank + Fintype.card (Fin 2) = Fintype.card (Fin 3) ∧
      minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ) = Real.pi / 4 ∧
      minPrincipalAngle (kerSubspace A) (kerSubspace B) = Real.pi / 4 ∧
      ∀ lam ∈ spectrum ℝ (saddleBlockMatrix A B), 0 < lam →
        min (2 * (1 - Real.sqrt 2 / 2)) (Real.sqrt (1 - Real.sqrt 2 / 2)) ≤ lam := by
  obtain ⟨A, B, hA, hAr, _, _, hAsing, hB, hrank1, hminpos, hsig, _, hK, hθ, hψ⟩ :=
    saddleBlockMatrix_finThree_finTwo_witness
  have hrank : A.rank + Fintype.card (Fin 2) = Fintype.card (Fin 3) := by
    rw [hrank1, Fintype.card_fin, Fintype.card_fin]
  refine ⟨A, B, hA, hAr, hAsing, hB, hK, hrank, hθ, hψ, fun lam hlam hpos ↦ ?_⟩
  have hbound := PosSemidef.pos_eigenvalue_ge_of_rank_eq_sub hA hB hK hrank hAr hlam hpos
  dsimp only at hbound
  rwa [hminpos, hsig, one_mul, hθ, Real.cos_pi_div_four] at hbound

end Witness

end Papers.arxiv_2205_15430
