module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Octavian Puiu, "Randomized
   K-FACs: Speeding up K-FAC with Randomized Numerical Linear Algebra", arXiv:2206.15397 (v1),
   https://arxiv.org/abs/2206.15397. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15397.KfacAlgebra

import Mathlib.Tactic.Ring

/-!
# Randomized SVD (RSVD) and Symmetric Randomized EVD (SREVD) Projections (Sections 2.2–2.3)

Formalization of the randomized low-rank projection approximations, truncation-versus-projection
error decompositions, column-orthonormality preservation, and exact-recovery conditions for
Randomized SVD (`RSVD`, Algorithm 2) and Symmetric Randomized EVD (`SREVD`, Algorithm 3) from
Sections 2.2 and 2.3 of Constantin Octavian Puiu, *Randomized K-FACs: Speeding up K-FAC with
Randomized Numerical Linear Algebra* (`arXiv:2206.15397v1`).

## Main declarations

- `Papers.arxiv_2206_15397.rsvdLeftFactors`, `Papers.arxiv_2206_15397.rsvdApprox`:
  rank-`r` RSVD left-factor lift `Ũ_X = Q * U_{B,r}` and reconstruction
  `Ũ_X * Σ̃_X * Ṽ_Xᵀ` (Algorithm 2, lines 6–7).
- `Papers.arxiv_2206_15397.rsvd_error_decomposition`,
  `Papers.arxiv_2206_15397.rsvdApprox_eq_self`: decomposition of the RSVD approximation error
  `X - Ũ_X * Σ̃_X * Ṽ_Xᵀ` into column-space projection error `X - Q * Qᵀ * X` plus projected
  truncation error `Q * (B - B_r)` (Section 2.2.1), and exact recovery when `Q` captures the
  range of `X` and `B = B_r`.
- `Papers.arxiv_2206_15397.srevdFactors`, `Papers.arxiv_2206_15397.srevdApprox`:
  rank-`r` SREVD eigenvector lift `Ũ_X = Q * P_{C,r}` and symmetric reconstruction
  `Ũ_X * Σ̃_X * Ũ_Xᵀ` (Algorithm 3, lines 6–7).
- `Papers.arxiv_2206_15397.srevd_error_decomposition`,
  `Papers.arxiv_2206_15397.two_sided_proj_eq_self_of_isSymm`,
  `Papers.arxiv_2206_15397.srevdApprox_eq_self`: decomposition of the SREVD approximation error
  into two-sided projection error `X - Q * Qᵀ * X * Q * Qᵀ` plus truncated compressed-matrix
  error `Q * (C - C_r) * Qᵀ` (Section 2.3), and vanishing of the extra row-space projection error
  for symmetric matrices when `Q * Qᵀ * X = X`.
- `Papers.arxiv_2206_15397.srekfacStepVec_eq_kronecker_inv_of_range_capture`: end-to-end
  exactness combining Algorithm 3 (`SREVD`) range capture with Algorithm 5 (`SRE-KFAC`) and the
  damped Kronecker inverse formula.

## Source correspondence

Compiled source `Randomized_KFACS_arxiv_v3.tex`
(`arXiv:2206.15397v1`):
- Section 2.2, Algorithm 2 (`Randomized SVD (RSVD)`) and Section 2.2.1 (`RSVD Error Components`):
  `rsvdLeftFactors`, `rsvdApprox`, `rsvdLeftFactors_orth`, `rsvd_error_decomposition`,
  `rsvdApprox_eq_self`.
- Section 2.3, Algorithm 3: `srevdFactors`, `srevdApprox`,
  `srevdFactors_orth`, `srevd_error_decomposition`, `two_sided_proj_eq_self_of_isSymm`,
  `srevdApprox_eq_self`, `srekfacStepVec_eq_kronecker_inv_of_range_capture`.

## Formalization Notes

None for the projection and error-decomposition identities in Sections 2.2 and 2.3.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2206_15397

/-! ### 1. Randomized SVD (RSVD) Projection and Truncation Error (Section 2.2, Algorithm 2) -/

section RsvdProjection

/-- Rank-`r` RSVD left singular-vector approximation `Ũ_X = Q * U_{B,r}` formed from an
orthonormal range basis `Q` and the top-`r` left singular vectors `U_{B,r}` of `B = Qᵀ * X`
(Algorithm 2, line 6). -/
def rsvdLeftFactors {m k r R : Type*} [CommRing R] [Fintype k]
    (Q : Matrix m k R) (U_Br : Matrix k r R) : Matrix m r R :=
  Q * U_Br

/-- Definitional expansion of `rsvdLeftFactors`. -/
theorem rsvdLeftFactors_def {m k r R : Type*} [CommRing R] [Fintype k]
    (Q : Matrix m k R) (U_Br : Matrix k r R) :
    rsvdLeftFactors Q U_Br = Q * U_Br :=
  rfl

/-- Rank-`r` RSVD matrix reconstruction `Ũ_X * Σ̃_X * Ṽ_Xᵀ` (Algorithm 2, line 7). -/
def rsvdApprox {m n k r R : Type*} [CommRing R] [Fintype k] [Fintype r]
    (Q : Matrix m k R) (U_Br : Matrix k r R)
    (Sigma_Br : Matrix r r R) (V_Br : Matrix n r R) : Matrix m n R :=
  rsvdLeftFactors Q U_Br * Sigma_Br * V_Brᵀ

/-- Definitional expansion of `rsvdApprox`. -/
theorem rsvdApprox_def {m n k r R : Type*} [CommRing R] [Fintype k] [Fintype r]
    (Q : Matrix m k R) (U_Br : Matrix k r R)
    (Sigma_Br : Matrix r r R) (V_Br : Matrix n r R) :
    rsvdApprox Q U_Br Sigma_Br V_Br = (Q * U_Br) * Sigma_Br * V_Brᵀ :=
  rfl

/-- Column orthonormality `(Q * U_{B,r})ᵀ * (Q * U_{B,r}) = 1` inherited from `Qᵀ * Q = 1` and
`U_{B,r}ᵀ * U_{B,r} = 1`. -/
theorem rsvdLeftFactors_orth {m k r R : Type*} [CommRing R]
    [Fintype m] [Fintype k] [DecidableEq k] [DecidableEq r]
    {Q : Matrix m k R} {U_Br : Matrix k r R}
    (hQ : Qᵀ * Q = 1) (hU : U_Brᵀ * U_Br = 1) :
    (rsvdLeftFactors Q U_Br)ᵀ * rsvdLeftFactors Q U_Br = 1 := by
  calc (Q * U_Br)ᵀ * (Q * U_Br)
      = U_Brᵀ * (Qᵀ * Q) * U_Br := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hQ, Matrix.mul_one, hU]

/-- **RSVD Projection-plus-Truncation Error Decomposition (Section 2.2.1)**:
for `B = Qᵀ * X` and rank-`r` truncated SVD `B_r = U_{B,r} * Σ_{B,r} * V_{B,r}ᵀ`,
`X - rsvdApprox Q U_{B,r} Σ_{B,r} V_{B,r}ᵀ = (X - Q * Qᵀ * X) + Q * (B - B_r)`,
separating the column-space projection error from the rank-`r` truncation error. -/
theorem rsvd_error_decomposition {m n k r R : Type*} [CommRing R]
    [Fintype m] [Fintype k] [Fintype r]
    (X : Matrix m n R) (Q : Matrix m k R)
    (U_Br : Matrix k r R) (Sigma_Br : Matrix r r R) (V_Br : Matrix n r R) :
    X - rsvdApprox Q U_Br Sigma_Br V_Br =
      (X - Q * Qᵀ * X) + Q * (Qᵀ * X - U_Br * Sigma_Br * V_Brᵀ) := by
  rw [rsvdApprox_def, Matrix.mul_sub, Matrix.mul_assoc Q Qᵀ X]
  simp only [Matrix.mul_assoc]
  abel

/-- Exact recovery by RSVD when `Q` captures the column space of `X` (`Q * Qᵀ * X = X`) and
the rank-`r` truncation of `B = Qᵀ * X` is exact (`U_{B,r} * Σ_{B,r} * V_{B,r}ᵀ = Qᵀ * X`). -/
theorem rsvdApprox_eq_self {m n k r R : Type*} [CommRing R]
    [Fintype m] [Fintype k] [Fintype r]
    {X : Matrix m n R} {Q : Matrix m k R}
    {U_Br : Matrix k r R} {Sigma_Br : Matrix r r R} {V_Br : Matrix n r R}
    (hproj : Q * Qᵀ * X = X) (htrunc : U_Br * Sigma_Br * V_Brᵀ = Qᵀ * X) :
    rsvdApprox Q U_Br Sigma_Br V_Br = X := by
  have herr := rsvd_error_decomposition X Q U_Br Sigma_Br V_Br
  rw [hproj, htrunc, sub_self, sub_self, Matrix.mul_zero, add_zero] at herr
  exact (sub_eq_zero.mp herr).symm

end RsvdProjection

/-! ### 2. Symmetric Randomized EVD (SREVD) Projection and Exactness (Section 2.3, Algorithm 3) -/

section SrevdProjection

/-- Rank-`r` SREVD eigenvector approximation `Ũ_X = Q * P_{C,r}` obtained by lifting the top-`r`
eigenvectors `P_{C,r}` of the compressed matrix `C = Qᵀ * X * Q` (Algorithm 3, line 6). -/
def srevdFactors {n k r R : Type*} [CommRing R] [Fintype k]
    (Q : Matrix n k R) (P_Cr : Matrix k r R) : Matrix n r R :=
  Q * P_Cr

/-- Definitional expansion of `srevdFactors`. -/
theorem srevdFactors_def {n k r R : Type*} [CommRing R] [Fintype k]
    (Q : Matrix n k R) (P_Cr : Matrix k r R) :
    srevdFactors Q P_Cr = Q * P_Cr :=
  rfl

/-- Rank-`r` SREVD symmetric reconstruction `Ũ_X * D_{C,r} * Ũ_Xᵀ` (Algorithm 3, line 7). -/
def srevdApprox {n k r R : Type*} [CommRing R] [Fintype k] [Fintype r]
    (Q : Matrix n k R) (P_Cr : Matrix k r R) (D_Cr : Matrix r r R) : Matrix n n R :=
  srevdFactors Q P_Cr * D_Cr * (srevdFactors Q P_Cr)ᵀ

/-- Definitional expansion of `srevdApprox`. -/
theorem srevdApprox_def {n k r R : Type*} [CommRing R] [Fintype k] [Fintype r]
    (Q : Matrix n k R) (P_Cr : Matrix k r R) (D_Cr : Matrix r r R) :
    srevdApprox Q P_Cr D_Cr = (Q * P_Cr) * D_Cr * (Q * P_Cr)ᵀ :=
  rfl

/-- Column orthonormality `(Q * P_{C,r})ᵀ * (Q * P_{C,r}) = 1` inherited from `Qᵀ * Q = 1` and
`P_{C,r}ᵀ * P_{C,r} = 1` (Algorithm 3, lines 3 and 5). -/
theorem srevdFactors_orth {n k r R : Type*} [CommRing R]
    [Fintype n] [Fintype k] [DecidableEq k] [DecidableEq r]
    {Q : Matrix n k R} {P_Cr : Matrix k r R}
    (hQ : Qᵀ * Q = 1) (hP : P_Crᵀ * P_Cr = 1) :
    (srevdFactors Q P_Cr)ᵀ * srevdFactors Q P_Cr = 1 :=
  rsvdLeftFactors_orth hQ hP

/-- **SREVD Two-Sided Projection-plus-Truncation Error Decomposition (Section 2.3)**:
for `C = Qᵀ * X * Q` and rank-`r` truncated eigendecomposition `C_r = P_{C,r} * D_{C,r} * P_{C,r}ᵀ`,
`X - srevdApprox Q P_{C,r} D_{C,r} = (X - Q * Qᵀ * X * Q * Qᵀ) + Q * (C - C_r) * Qᵀ`,
exhibiting the two-sided projection `Q * Qᵀ * X * Q * Qᵀ` discussed in Section 2.3. -/
theorem srevd_error_decomposition {n k r R : Type*} [CommRing R]
    [Fintype n] [Fintype k] [Fintype r]
    (X : Matrix n n R) (Q : Matrix n k R)
    (P_Cr : Matrix k r R) (D_Cr : Matrix r r R) :
    X - srevdApprox Q P_Cr D_Cr =
      (X - Q * Qᵀ * X * Q * Qᵀ) + Q * (Qᵀ * X * Q - P_Cr * D_Cr * P_Crᵀ) * Qᵀ := by
  rw [srevdApprox_def, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  abel

/-- When `X` is symmetric (`Xᵀ = X`) and `Q` captures the column space of `X` (`Q * Qᵀ * X = X`),
`Q` also captures the row space (`X * Q * Qᵀ = X`) and the two-sided projection
`Q * Qᵀ * X * Q * Qᵀ` equals `X`. -/
theorem two_sided_proj_eq_self_of_isSymm {n k R : Type*} [CommRing R]
    [Fintype n] [Fintype k]
    {X : Matrix n n R} {Q : Matrix n k R}
    (hX : X.IsSymm) (hproj : Q * Qᵀ * X = X) :
    Q * Qᵀ * X * Q * Qᵀ = X := by
  have hright : X * Q * Qᵀ = X := by
    have ht := congrArg Matrix.transpose hproj
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX.eq] at ht
    simpa only [Matrix.mul_assoc] using ht
  calc Q * Qᵀ * X * Q * Qᵀ
      = (Q * Qᵀ * X) * Q * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = X * Q * Qᵀ := by rw [hproj]
    _ = X := hright

/-- Exact recovery by SREVD when `X` is symmetric, `Q` captures the column space of `X`
(`Q * Qᵀ * X = X`), and the rank-`r` eigendecomposition of `C = Qᵀ * X * Q` is exact. -/
theorem srevdApprox_eq_self {n k r R : Type*} [CommRing R]
    [Fintype n] [Fintype k] [Fintype r]
    {X : Matrix n n R} {Q : Matrix n k R}
    {P_Cr : Matrix k r R} {D_Cr : Matrix r r R}
    (hX : X.IsSymm) (hproj : Q * Qᵀ * X = X)
    (htrunc : P_Cr * D_Cr * P_Crᵀ = Qᵀ * X * Q) :
    srevdApprox Q P_Cr D_Cr = X := by
  have herr := srevd_error_decomposition X Q P_Cr D_Cr
  rw [two_sided_proj_eq_self_of_isSymm hX hproj, htrunc, sub_self, sub_self,
    Matrix.mul_zero, Matrix.zero_mul, add_zero] at herr
  exact (sub_eq_zero.mp herr).symm

/-- **End-to-end exactness of Algorithm 3 (`SREVD`) + Algorithm 5 (`SRE-KFAC`)**:
when symmetric K-factors `𝒜` and `Γ` have their column spaces captured by orthonormal sketch
bases `Q_A`, `Q_G` and exact compressed eigendecompositions `P_CA * D_CA * P_CAᵀ = Q_Aᵀ * 𝒜 * Q_A`,
`P_CG * D_CG * P_CGᵀ = Q_Gᵀ * Γ * Q_G`, the lifted factors `srevdFactors Q_A P_CA` and
`srevdFactors Q_G P_CG` have orthonormal columns and `srekfacStepVec` recovers the exact damped
K-FAC update `((𝒜 + lam • 1) ⊗ₖ (Γ + lam • 1))⁻¹ *ᵥ vec J`. -/
theorem srekfacStepVec_eq_kronecker_inv_of_range_capture
    {dA kA rA dG kG rG R : Type*} [Field R]
    [Fintype dA] [DecidableEq dA] [Fintype kA] [DecidableEq kA] [Fintype rA] [DecidableEq rA]
    [Fintype dG] [DecidableEq dG] [Fintype kG] [DecidableEq kG] [Fintype rG] [DecidableEq rG]
    {𝒜 : Matrix dA dA R} {Q_A : Matrix dA kA R} {P_CA : Matrix kA rA R} {D_CA : Matrix rA rA R}
    {Γ : Matrix dG dG R} {Q_G : Matrix dG kG R} {P_CG : Matrix kG rG R} {D_CG : Matrix rG rG R}
    {lam : R}
    (hA_symm : 𝒜.IsSymm) (hQA_orth : Q_Aᵀ * Q_A = 1) (hPCA_orth : P_CAᵀ * P_CA = 1)
    (hQA_proj : Q_A * Q_Aᵀ * 𝒜 = 𝒜) (hCA_trunc : P_CA * D_CA * P_CAᵀ = Q_Aᵀ * 𝒜 * Q_A)
    (hDA_unit : IsUnit (D_CA + lam • 1))
    (hG_symm : Γ.IsSymm) (hQG_orth : Q_Gᵀ * Q_G = 1) (hPCG_orth : P_CGᵀ * P_CG = 1)
    (hQG_proj : Q_G * Q_Gᵀ * Γ = Γ) (hCG_trunc : P_CG * D_CG * P_CGᵀ = Q_Gᵀ * Γ * Q_G)
    (hDG_unit : IsUnit (D_CG + lam • 1))
    (hlam : lam ≠ 0) (J : Matrix dG dA R) :
    srekfacStepVec (srevdFactors Q_A P_CA) D_CA (srevdFactors Q_G P_CG) D_CG J lam =
      ((𝒜 + lam • 1) ⊗ₖ (Γ + lam • 1))⁻¹ *ᵥ J.vec := by
  have hA_rec : 𝒜 = srevdFactors Q_A P_CA * D_CA * (srevdFactors Q_A P_CA)ᵀ :=
    (srevdApprox_eq_self hA_symm hQA_proj hCA_trunc).symm
  have hG_rec : Γ = srevdFactors Q_G P_CG * D_CG * (srevdFactors Q_G P_CG)ᵀ :=
    (srevdApprox_eq_self hG_symm hQG_proj hCG_trunc).symm
  exact rskfacStepVec_eq_kronecker_inv_of_exact_factors hA_symm
    (srevdFactors_orth hQA_orth hPCA_orth) hA_rec hDA_unit
    (srevdFactors_orth hQG_orth hPCG_orth) hG_rec hDG_unit hlam J

end SrevdProjection

end Papers.arxiv_2206_15397
