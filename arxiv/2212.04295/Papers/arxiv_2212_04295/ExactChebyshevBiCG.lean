module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siobhán Correnty, Elias Jarlebring, Daniel
   B. Szyld, "Preconditioned Chebyshev BiCG for parameterized linear systems", arXiv:2212.04295v3,
   https://arxiv.org/abs/2212.04295. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Papers.arxiv_2212_04295.ChebyshevLinearization

/-!
# Exact Preconditioned Chebyshev BiCG for Parameterized Linear Systems

This module formalizes the exact shift-and-invert preconditioned Chebyshev BiCG algorithm and its
derivation from Sections 3, 4, and 5 (together with the left-preconditioned counterpart mentioned
in Section 1) of Correnty, Jarlebring, and Szyld (*Preconditioned Chebyshev BiCG for parameterized
linear systems*, `arXiv:2212.04295v3`).

## Main declarations

- `Papers.arxiv_2212_04295.krylovSubspace_shift_scale_eq`, `rightSeedOp`, `rightShiftedOp`,
  `leftSeedOp`, `leftShiftedOp`, `krylovSubspace_rightShiftedOp_eq`,
  `krylovSubspace_rightPrecond_eq`, `krylovSubspace_leftShiftedOp_eq`,
  `krylovSubspace_leftPrecond_eq`: shift-and-scaling invariance of finite-order Krylov subspaces.
- `Papers.arxiv_2212_04295.extendIdentity`, `biLanczosUnderT`, `biLanczosBarTT`, `biLanczosT`,
  `IsDualBiLanczosDecomp`, `IsDualBiLanczosDecomp.isBiLanczosDecomp`,
  `biLanczos_rightPrecond_shifted_iff`: Lanczos biorthogonalization relations and shifted forms.
- `Papers.arxiv_2212_04295.dotOrthogonal`, `finrank_inter_dotOrthogonal_eq_one`,
  `exists_smul_eq_of_mem_inter_dotOrthogonal`, `zeta_eq_eval_residualPoly_of_poly_rel`,
  `zeta_eq_eval_residualPoly`: rank-nullity residual collinearity (Lemma 5.1) and $\zeta_i$
  polynomial formula.
- `Papers.arxiv_2212_04295.seedResidual_threeTerm`, `residualPolyStep`, `zeta_threeTerm`,
  `shiftCoeff_beta_simplify`, `shiftedResidual_threeTerm`, `shiftedResidual_printed_sign_ne`:
  three-term recurrences, scalar simplification, repaired shifted residual recurrence, and
  printed-sign discrepancy lemma.
- `Papers.arxiv_2212_04295.ExactBiCGSeedState`, `ExactBiCGShiftState`, `ExactBiCGState`,
  `exactBiCGStep`, `exactBiCGPostProcess`, `exactLeftBiCGStep`, `exactShiftInvariant_step`,
  `exactBiCGPostProcess_eq_of_residual_eq_zero`, `adjointRightPrecond_mulVec_iff`: Algorithm 1
  state machine, invariants, solution recovery, left-preconditioned variant, and adjoint remark
  (Remark 5.2).
- `Papers.arxiv_2212_04295.exists_nondegenerate_exactChebyshevBiCG_witness`: non-degenerate
  grade-$3$, size-$2 \times 2$ real witness instantiating all main theorems.

## Source correspondence

- `submission3_black.tex` (`arXiv:2212.04295v3`), Sections 3–4 (Equations (3.3)–(3.8), (4.2)):
  `krylovSubspace_shift_scale_eq`, `IsDualBiLanczosDecomp`, `biLanczos_rightPrecond_shifted_iff`.
- Section 5 (Lemma 5.1, Equations (5.6)–(5.14), Algorithm 1, Remark 5.2 Equation (5.15)):
  `finrank_inter_dotOrthogonal_eq_one`, `lemma1_krylov_residual_colinearity`,
  `zeta_eq_eval_residualPoly`, `seedResidual_threeTerm`, `shiftedResidual_threeTerm`,
  `exactBiCGStep`, `exactBiCGPostProcess`, `adjointRightPrecond_mulVec_iff`.
- Section 1 left-preconditioning remark: `leftSeedOp`, `leftShiftedOp`,
  `biLanczos_leftPrecond_shifted_iff`, `exactLeftBiCGStep`, `exactLeftBiCGPostProcess`.

## Formalization notes

- In `submission3_black.tex` (`arXiv:2212.04295v3`), Section 5 (line 445): the shifted BiCG
  residual recurrence prints $-\tilde{\alpha}_i$ as the leading coefficient, whereas under
  $\tilde{\alpha}_i = -\alpha_i (\zeta_i / \zeta_{i+1})$ in Equation (5.12), the exact
  coefficient is $+\tilde{\alpha}_i$ (`shiftedResidual_threeTerm`,
  `shiftedResidual_printed_sign_ne`, `exists_nondegenerate_exactChebyshevBiCG_witness`).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2212_04295

/-! ### 1. Krylov Subspace Shift- and Scaling-Invariance -/

section ShiftScaleInvariance

private lemma aeval_smul_add_smul_one_eq_comp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (c s : K) (p : K[X]) :
    Polynomial.aeval (c • f + s • (1 : Module.End K V)) p =
      Polynomial.aeval f (p.comp (Polynomial.C c * Polynomial.X + Polynomial.C s)) := by
  have hgen : c • f + s • (1 : Module.End K V) =
      Polynomial.aeval f (Polynomial.C c * Polynomial.X + Polynomial.C s) := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hgen, Polynomial.aeval_comp]

private lemma comp_linear_mem_degreeLT {K : Type*} [Field K] {c s : K} {j : ℕ}
    {p : K[X]} (hp : p ∈ Polynomial.degreeLT K j) :
    p.comp (Polynomial.C c * Polynomial.X + Polynomial.C s) ∈ Polynomial.degreeLT K j := by
  rw [Polynomial.mem_degreeLT] at hp ⊢
  rcases eq_or_ne (p.comp (Polynomial.C c * Polynomial.X + Polynomial.C s)) 0 with h0 | hne
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe j
  · have hp0 : p ≠ 0 := fun hpz ↦ hne (by rw [hpz, Polynomial.zero_comp])
    have hp_nat : p.natDegree < j := by
      rw [Polynomial.degree_eq_natDegree hp0] at hp; exact_mod_cast hp
    have hq_nat : (Polynomial.C c * Polynomial.X + Polynomial.C s).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
    rw [Polynomial.degree_eq_natDegree hne]
    exact_mod_cast (Polynomial.natDegree_comp_le).trans_lt
      ((Nat.mul_le_mul_left _ hq_nat).trans_lt (by simpa using hp_nat))

/-- General shift-and-scaling invariance: for `c ≠ 0`,
$\mathcal{K}_j(c f + s I, b) = \mathcal{K}_j(f, b)$. -/
theorem krylovSubspace_shift_scale_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (b : V) {c : K} (hc : c ≠ 0) (s : K) (j : ℕ) :
    (c • f + s • (1 : Module.End K V)).krylovSubspace b j = f.krylovSubspace b j := by
  refine le_antisymm ?_ ?_ <;> intro x hx <;>
    obtain ⟨p, hp, rfl⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hx
  · rw [aeval_smul_add_smul_one_eq_comp]
    exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr
      ⟨p.comp (Polynomial.C c * Polynomial.X + Polynomial.C s), comp_linear_mem_degreeLT hp, rfl⟩
  · have hf : f = c⁻¹ • (c • f + s • (1 : Module.End K V)) +
        (-(c⁻¹ * s)) • (1 : Module.End K V) := by ext v; simp [smul_smul, inv_mul_cancel₀ hc]
    have hmem : Polynomial.aeval f p b =
        Polynomial.aeval (c • f + s • (1 : Module.End K V))
          (p.comp (Polynomial.C c⁻¹ * Polynomial.X + Polynomial.C (-(c⁻¹ * s)))) b := by
      conv_lhs => rw [hf]; rw [aeval_smul_add_smul_one_eq_comp]
    rw [hmem]
    exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr
      ⟨p.comp (Polynomial.C c⁻¹ * Polynomial.X + Polynomial.C (-(c⁻¹ * s))),
        comp_linear_mem_degreeLT hp, rfl⟩

/-- Shift-invariance corollary for `s • 1 + f`. -/
theorem krylovSubspace_smul_one_add_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (b : V) (s : K) (j : ℕ) :
    (s • (1 : Module.End K V) + f).krylovSubspace b j = f.krylovSubspace b j := by
  conv_lhs => rw [add_comm, ← one_smul K f]
  exact krylovSubspace_shift_scale_eq f b one_ne_zero s j

/-- Shift-invariance corollary for `s • 1 - f`. -/
theorem krylovSubspace_smul_one_sub_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (b : V) (s : K) (j : ℕ) :
    (s • (1 : Module.End K V) - f).krylovSubspace b j = f.krylovSubspace b j := by
  conv_lhs => rw [sub_eq_add_neg, add_comm, ← neg_one_smul K f]
  exact krylovSubspace_shift_scale_eq f b (neg_ne_zero.mpr one_ne_zero) s j

section PreconditionedOperators

variable {K : Type*} [Field K] {d n : ℕ}

/-- Right-preconditioned seed operator $M (K - \sigma M)^{-1}$. -/
noncomputable def rightSeedOp (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  companionM a P * (companionK P - σ • companionM a P)⁻¹
/-- Definitional expansion of `rightSeedOp`. -/
theorem rightSeedOp_def (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (σ : K) :
    rightSeedOp a P σ = companionM a P * (companionK P - σ • companionM a P)⁻¹ := rfl
/-- Shifted right-preconditioned operator $\frac{1}{-\mu + \sigma} I + M(K - \sigma M)^{-1}$. -/
noncomputable def rightShiftedOp (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (μ σ : K) : Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  (1 / (-μ + σ)) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) + rightSeedOp a P σ
/-- Definitional expansion of `rightShiftedOp`. -/
theorem rightShiftedOp_def (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ σ : K) :
    rightShiftedOp a P μ σ =
      (1 / (-μ + σ)) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) + rightSeedOp a P σ := rfl
/-- Left-preconditioned seed operator $K^{-1} M$. -/
noncomputable def leftSeedOp (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) K := (companionK P)⁻¹ * companionM a P
/-- Definitional expansion of `leftSeedOp`. -/
theorem leftSeedOp_def (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) :
    leftSeedOp a P = (companionK P)⁻¹ * companionM a P := rfl
/-- Shifted left-preconditioned operator $\frac{1}{\mu} I - K^{-1} M$. -/
noncomputable def leftShiftedOp (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  (1 / μ) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) - leftSeedOp a P
/-- Definitional expansion of `leftShiftedOp`. -/
theorem leftShiftedOp_def (a : K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    leftShiftedOp a P μ =
      (1 / μ) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) - leftSeedOp a P := rfl
private lemma mulVecLin_smul_add_one {I : Type*} [Fintype I] [DecidableEq I]
    (c s : K) (A : Matrix I I K) :
    ((c • A + s • (1 : Matrix I I K)).mulVecLin : Module.End K (I → K)) =
      c • (A.mulVecLin : Module.End K (I → K)) + s • (1 : Module.End K (I → K)) := by ext v i; simp
private lemma mulVecLin_smul_one_add {I : Type*} [Fintype I] [DecidableEq I]
    (s : K) (A : Matrix I I K) :
    ((s • (1 : Matrix I I K) + A).mulVecLin : Module.End K (I → K)) =
      s • (1 : Module.End K (I → K)) + (A.mulVecLin : Module.End K (I → K)) := by ext v i; simp

/-- Krylov subspace invariance for `rightShiftedOp`. -/
theorem krylovSubspace_rightShiftedOp_eq (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ σ : K) (bTilde : Fin d × Fin n → K) (j : ℕ) :
    Module.End.krylovSubspace (rightShiftedOp a P μ σ).mulVecLin bTilde j =
      Module.End.krylovSubspace (rightSeedOp a P σ).mulVecLin bTilde j := by
  rw [rightShiftedOp_def, mulVecLin_smul_one_add, krylovSubspace_smul_one_add_eq]

/-- Krylov subspace invariance for `(K - μ M)(K - σ M)⁻¹` (`μ ≠ σ`, `IsUnit (K - σ M)`). -/
theorem krylovSubspace_rightPrecond_eq (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) {μ σ : K} (hμσ : μ ≠ σ)
    (hσ : IsUnit (companionK P - σ • companionM a P)) (bTilde : Fin d × Fin n → K) (j : ℕ) :
    Module.End.krylovSubspace ((companionK P - μ • companionM a P) *
        (companionK P - σ • companionM a P)⁻¹).mulVecLin bTilde j =
      Module.End.krylovSubspace (rightSeedOp a P σ).mulVecLin bTilde j := by
  have hc : -μ + σ ≠ 0 := fun h ↦ hμσ (by linear_combination -h)
  rw [rightPrecond_mul_eq a P μ σ hσ, add_comm, ← rightSeedOp_def a P σ,
    ← one_smul K (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K), mulVecLin_smul_add_one,
    krylovSubspace_shift_scale_eq _ bTilde hc 1 j]

/-- Krylov subspace invariance for the transpose `(rightShiftedOp a P μ σ)ᵀ`. -/
theorem krylovSubspace_adjoint_rightShiftedOp_eq (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ σ : K) (cTilde : Fin d × Fin n → K) (j : ℕ) :
    Module.End.krylovSubspace (rightShiftedOp a P μ σ)ᵀ.mulVecLin cTilde j =
      Module.End.krylovSubspace (rightSeedOp a P σ)ᵀ.mulVecLin cTilde j := by
  rw [rightShiftedOp_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    mulVecLin_smul_one_add, krylovSubspace_smul_one_add_eq]

/-- Krylov subspace invariance for `leftShiftedOp`. -/
theorem krylovSubspace_leftShiftedOp_eq (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (bTilde : Fin d × Fin n → K) (j : ℕ) :
    Module.End.krylovSubspace (leftShiftedOp a P μ).mulVecLin bTilde j =
      Module.End.krylovSubspace (leftSeedOp a P).mulVecLin bTilde j := by
  rw [leftShiftedOp_def, show ((1 / μ) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) -
      leftSeedOp a P).mulVecLin = (1 / μ) • (1 : Module.End K _) - (leftSeedOp a P).mulVecLin
    from by ext v i; simp, krylovSubspace_smul_one_sub_eq]

/-- Krylov subspace invariance for `K⁻¹ (K - μ M)` when `μ ≠ 0` and `IsUnit K`. -/
theorem krylovSubspace_leftPrecond_eq (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) {μ : K} (hμ : μ ≠ 0)
    (hK : IsUnit (companionK P)) (bTilde : Fin d × Fin n → K) (j : ℕ) :
    Module.End.krylovSubspace
        ((companionK P)⁻¹ * (companionK P - μ • companionM a P)).mulVecLin bTilde j =
      Module.End.krylovSubspace (leftSeedOp a P).mulVecLin bTilde j := by
  rw [leftPrecond_mul_eq a P μ hK, sub_eq_add_neg, ← neg_smul, add_comm, ← leftSeedOp_def a P,
    ← one_smul K (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K), mulVecLin_smul_add_one,
    krylovSubspace_shift_scale_eq _ bTilde (neg_ne_zero.mpr hμ) 1 j]

end PreconditionedOperators
end ShiftScaleInvariance

/-! ### 2. Lanczos Biorthogonalization Relations and Shifted Forms -/

section BiLanczosRelations

/-- Extended `(j + 1) × j` identity matrix $\underline{I}_j = [I_j \mid 0]^{\top}$ satisfying
$V_{j+1} \underline{I}_j = V_j$. -/
def extendIdentity (R : Type*) [Zero R] [One R] (j : ℕ) : Matrix (Fin (j + 1)) (Fin j) R :=
  Matrix.of fun r c ↦ if r.1 = c.1 then 1 else 0
/-- Definitional expansion of `extendIdentity`. -/
theorem extendIdentity_def (R : Type*) [Zero R] [One R] (j : ℕ) :
    extendIdentity R j = Matrix.of fun r c ↦ if r.1 = c.1 then (1 : R) else 0 := rfl
/-- Entrywise evaluation of `extendIdentity`. -/
@[simp, grind =] theorem extendIdentity_apply (R : Type*) [Zero R] [One R] (j : ℕ)
    (r : Fin (j + 1)) (c : Fin j) :
    extendIdentity R j r c = if r.1 = c.1 then 1 else 0 := rfl

/-- Multiplying a `(k × (j + 1))` matrix on the right by `extendIdentity` extracts `firstCols`. -/
theorem mul_extendIdentity {I R : Type*} [Semiring R] {j : ℕ} (V : Matrix I (Fin (j + 1)) R) :
    V * extendIdentity R j = V.firstCols := by
  ext r c
  rw [Matrix.mul_apply, Matrix.firstCols_apply, Fin.sum_univ_castSucc,
    show V r (Fin.last j) * extendIdentity R j (Fin.last j) c = 0 from by
      have hne : (Fin.last j : Fin (j + 1)).1 ≠ c.1 := by simp; omega
      rw [extendIdentity_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero], add_zero]
  refine (Finset.sum_eq_single c ?_ (fun hc ↦ absurd (Finset.mem_univ c) hc)).trans (by simp)
  intro b _ hbc; have hne : b.castSucc.1 ≠ c.1 := by simpa [Fin.ext_iff] using hbc
  rw [extendIdentity_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

/-- Rectangular `(j + 1) × j` tridiagonal matrix $\underline{T}_j$. -/
def biLanczosUnderT {R : Type*} [Zero R] {j : ℕ} (α β γ : Fin j → R) :
    Matrix (Fin (j + 1)) (Fin j) R := Matrix.rectTridiagonal α β γ
/-- Definitional expansion of `biLanczosUnderT`. -/
theorem biLanczosUnderT_def {R : Type*} [Zero R] {j : ℕ} (α β γ : Fin j → R) :
    biLanczosUnderT α β γ = Matrix.rectTridiagonal α β γ := rfl
/-- Rectangular `(j + 1) × j` adjoint tridiagonal matrix $\bar{T}_j^{\top}$. -/
def biLanczosBarTT {R : Type*} [Zero R] {j : ℕ} (α β γ : Fin j → R) :
    Matrix (Fin (j + 1)) (Fin j) R := Matrix.rectTridiagonal α γ β
/-- Definitional expansion of `biLanczosBarTT`. -/
theorem biLanczosBarTT_def {R : Type*} [Zero R] {j : ℕ} (α β γ : Fin j → R) :
    biLanczosBarTT α β γ = Matrix.rectTridiagonal α γ β := rfl
/-- Square `j × j` tridiagonal matrix $T_j$, the leading block of $\underline{T}_j$. -/
def biLanczosT {R : Type*} [Zero R] {j : ℕ} (α β γ : Fin j → R) :
    Matrix (Fin j) (Fin j) R := (biLanczosUnderT α β γ).topSquare
/-- Definitional expansion of `biLanczosT`. -/
theorem biLanczosT_def {R : Type*} [Zero R] {j : ℕ} (α β γ : Fin j → R) :
    biLanczosT α β γ = (biLanczosUnderT α β γ).topSquare := rfl

/-- The leading `j × j` block of $\bar{T}_j^{\top}$ equals $T_j^{\top}$. -/
theorem topSquare_biLanczosBarTT_eq_transpose {R : Type*} [Zero R] {j : ℕ} (α β γ : Fin j → R) :
    (biLanczosBarTT α β γ).topSquare = (biLanczosT α β γ)ᵀ := by
  ext r c
  rw [biLanczosBarTT_def, Matrix.topSquare_apply, Matrix.transpose_apply, biLanczosT_def,
    biLanczosUnderT_def, Matrix.topSquare_apply]
  rcases Nat.lt_trichotomy r.1 c.1 with hlt | heq | hgt
  · by_cases hs : r.1 + 1 = c.1
    · rw [Matrix.rectTridiagonal_apply_superdiag α γ β hs,
        show c.castSucc = r.succ from Fin.ext (by simp [hs]), Matrix.rectTridiagonal_apply_succ]
    · rw [Matrix.rectTridiagonal_apply_of_off_tridiag α γ β (Or.inr (by simp; omega)),
        Matrix.rectTridiagonal_apply_of_off_tridiag α β γ (Or.inl (by simp; omega))]
  · obtain rfl : r = c := Fin.ext heq
    rw [Matrix.rectTridiagonal_apply_castSucc, Matrix.rectTridiagonal_apply_castSucc]
  · by_cases hs : c.1 + 1 = r.1
    · rw [show r.castSucc = c.succ from Fin.ext (by simp [hs]), Matrix.rectTridiagonal_apply_succ,
        Matrix.rectTridiagonal_apply_superdiag α β γ hs]
    · rw [Matrix.rectTridiagonal_apply_of_off_tridiag α γ β (Or.inl (by simp; omega)),
        Matrix.rectTridiagonal_apply_of_off_tridiag α β γ (Or.inr (by simp; omega))]

/-- Dual Lanczos biorthogonalization relations:
`Wᵀ * V = 1`, `A * V_j = V_{j+1} * \underline{T}_j`, and
`Aᵀ * W_j = W_{j+1} * \bar{T}_j^{\top}`. -/
def IsDualBiLanczosDecomp {I R : Type*} [Fintype I] [CommRing R] (A : Matrix I I R) {j : ℕ}
    (V W : Matrix I (Fin (j + 1)) R) (α β γ : Fin j → R) : Prop :=
  Wᵀ * V = 1 ∧ A * V.firstCols = V * biLanczosUnderT α β γ ∧
    Aᵀ * W.firstCols = W * biLanczosBarTT α β γ
/-- Definitional expansion of `IsDualBiLanczosDecomp`. -/
theorem isDualBiLanczosDecomp_def {I R : Type*} [Fintype I] [CommRing R] (A : Matrix I I R) {j : ℕ}
    (V W : Matrix I (Fin (j + 1)) R) (α β γ : Fin j → R) :
    IsDualBiLanczosDecomp A V W α β γ ↔ Wᵀ * V = 1 ∧
      A * V.firstCols = V * biLanczosUnderT α β γ ∧
      Aᵀ * W.firstCols = W * biLanczosBarTT α β γ := Iff.rfl
/-- Characterization of `IsDualBiLanczosDecomp` as a `simp`-normal predicate. -/
@[simp, grind =] theorem isDualBiLanczosDecomp_iff {I R : Type*} [Fintype I] [CommRing R]
    {A : Matrix I I R} {j : ℕ} {V W : Matrix I (Fin (j + 1)) R} {α β γ : Fin j → R} :
    IsDualBiLanczosDecomp A V W α β γ ↔ Wᵀ * V = 1 ∧
      A * V.firstCols = V * biLanczosUnderT α β γ ∧
      Aᵀ * W.firstCols = W * biLanczosBarTT α β γ := Iff.rfl
/-- Forward bridge from `IsDualBiLanczosDecomp` over `ℝ` to `Matrix.IsBiLanczosDecomp` for `A`. -/
theorem IsDualBiLanczosDecomp.isBiLanczosDecomp {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    {j : ℕ} {V W : Matrix I (Fin (j + 1)) ℝ} {α β γ : Fin j → ℝ}
    (h : IsDualBiLanczosDecomp A V W α β γ) :
    A.IsBiLanczosDecomp V W (biLanczosUnderT α β γ) := by
  rw [Matrix.isBiLanczosDecomp_iff, Matrix.isBiorthogonalPair_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ⟨h.1, Matrix.isRectTridiagonal_rectTridiagonal α β γ, h.2.1⟩
/-- Adjoint bridge from `IsDualBiLanczosDecomp` over `ℝ` to `Matrix.IsBiLanczosDecomp` for
`Aᵀ`. -/
theorem IsDualBiLanczosDecomp.transpose_isBiLanczosDecomp {I : Type*} [Fintype I]
    {A : Matrix I I ℝ} {j : ℕ} {V W : Matrix I (Fin (j + 1)) ℝ} {α β γ : Fin j → ℝ}
    (h : IsDualBiLanczosDecomp A V W α β γ) :
    Aᵀ.IsBiLanczosDecomp W V (biLanczosBarTT α β γ) := by
  rw [Matrix.isBiLanczosDecomp_iff, Matrix.isBiorthogonalPair_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have ht := congr_arg Matrix.transpose h.1
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at ht
  exact ⟨ht, Matrix.isRectTridiagonal_rectTridiagonal α γ β, h.2.2⟩

/-- Split-column identity $V_{j+1} \underline{T}_j = V_j T_j + \beta_j v_{j+1} e_j^{\top}$ for
`1 ≤ j`. -/
theorem mul_biLanczosUnderT_eq_split {I R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j)
    (V : Matrix I (Fin (j + 1)) R) (α β γ : Fin j → R) :
    V * biLanczosUnderT α β γ =
      V.firstCols * biLanczosT α β γ +
        Matrix.of fun r (c : Fin j) ↦
          if c.1 + 1 = j then β ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ * V r (Fin.last j)
          else 0 := by
  ext r c
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_castSucc]
  have htop : ∑ k : Fin j, V r k.castSucc * biLanczosUnderT α β γ k.castSucc c =
      ∑ k : Fin j, V.firstCols r k * biLanczosT α β γ k c :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.firstCols_apply, biLanczosT_def, Matrix.topSquare_apply]
  rw [htop, add_right_inj]
  by_cases hc : c.1 + 1 = j
  · have hceq : c = ⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]; subst hceq
    rw [biLanczosUnderT_def, show Fin.last j =
      (⟨j - 1, Nat.sub_lt hj Nat.zero_lt_one⟩ : Fin j).succ from by ext; simp; omega,
      Matrix.rectTridiagonal_apply_succ, mul_comm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), biLanczosUnderT_def,
      Matrix.rectTridiagonal_apply_of_off_tridiag _ _ _
        (Or.inl (by rw [Fin.val_last]; exact Nat.lt_of_le_of_ne c.isLt hc)), mul_zero]

/-- General equivalence between `A * V_j = V_{j+1} T` and the shifted relation
`V_j + s (A * V_j) = V_{j+1} (\underline{I}_j + s T)` when `s ≠ 0`. -/
theorem biLanczos_shifted_eq_iff {I K : Type*} [Fintype I] [Field K] {j : ℕ}
    (A : Matrix I I K) (V : Matrix I (Fin (j + 1)) K) (T : Matrix (Fin (j + 1)) (Fin j) K)
    {s : K} (hs : s ≠ 0) :
    A * V.firstCols = V * T ↔
      V.firstCols + s • (A * V.firstCols) = V * (extendIdentity K j + s • T) := by
  rw [Matrix.mul_add, Matrix.mul_smul, mul_extendIdentity, add_right_inj]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    simpa [smul_smul, inv_mul_cancel₀ hs] using congr_arg (fun X ↦ s⁻¹ • X) h⟩

/-- Equivalence between `A * V_j = V_{j+1} T` and the left-preconditioned shifted relation
`V_j - μ (A * V_j) = V_{j+1} (\underline{I}_j - μ T)` when `μ ≠ 0`. -/
theorem biLanczos_sub_shifted_eq_iff {I K : Type*} [Fintype I] [Field K] {j : ℕ}
    (A : Matrix I I K) (V : Matrix I (Fin (j + 1)) K) (T : Matrix (Fin (j + 1)) (Fin j) K)
    {μ : K} (hμ : μ ≠ 0) :
    A * V.firstCols = V * T ↔
      V.firstCols - μ • (A * V.firstCols) = V * (extendIdentity K j - μ • T) := by
  simpa [sub_eq_add_neg, neg_smul] using biLanczos_shifted_eq_iff A V T (neg_ne_zero.mpr hμ)

/-- Equivalence between the primal and adjoint Lanczos biorthogonalization relations for
`M(K - σ M)⁻¹` and their shifted counterparts when `μ ≠ σ`. -/
theorem biLanczos_rightPrecond_shifted_iff {K : Type*} [Field K] {d n j : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) {μ σ : K} (hμσ : μ ≠ σ)
    (V W : Matrix (Fin d × Fin n) (Fin (j + 1)) K) (α β γ : Fin j → K) :
    (rightSeedOp a P σ * V.firstCols = V * biLanczosUnderT α β γ ∧
        (rightSeedOp a P σ)ᵀ * W.firstCols = W * biLanczosBarTT α β γ) ↔
      (V.firstCols + (-μ + σ) • (rightSeedOp a P σ * V.firstCols) =
          V * (extendIdentity K j + (-μ + σ) • biLanczosUnderT α β γ) ∧
        W.firstCols + (-μ + σ) • ((rightSeedOp a P σ)ᵀ * W.firstCols) =
          W * (extendIdentity K j + (-μ + σ) • biLanczosBarTT α β γ)) := by
  have hs : -μ + σ ≠ 0 := fun h ↦ hμσ (by linear_combination -h)
  exact and_congr (biLanczos_shifted_eq_iff (rightSeedOp a P σ) V (biLanczosUnderT α β γ) hs)
    (biLanczos_shifted_eq_iff (rightSeedOp a P σ)ᵀ W (biLanczosBarTT α β γ) hs)

/-- Equivalence between the primal and adjoint Lanczos biorthogonalization relations for `K⁻¹ M`
and their `-μ` shifted counterparts when `μ ≠ 0`. -/
theorem biLanczos_leftPrecond_shifted_iff {K : Type*} [Field K] {d n j : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) {μ : K} (hμ : μ ≠ 0)
    (V W : Matrix (Fin d × Fin n) (Fin (j + 1)) K) (α β γ : Fin j → K) :
    (leftSeedOp a P * V.firstCols = V * biLanczosUnderT α β γ ∧
        (leftSeedOp a P)ᵀ * W.firstCols = W * biLanczosBarTT α β γ) ↔
      (V.firstCols - μ • (leftSeedOp a P * V.firstCols) =
          V * (extendIdentity K j - μ • biLanczosUnderT α β γ) ∧
        W.firstCols - μ • ((leftSeedOp a P)ᵀ * W.firstCols) =
          W * (extendIdentity K j - μ • biLanczosBarTT α β γ)) :=
  and_congr (biLanczos_sub_shifted_eq_iff (leftSeedOp a P) V (biLanczosUnderT α β γ) hμ)
    (biLanczos_sub_shifted_eq_iff (leftSeedOp a P)ᵀ W (biLanczosBarTT α β γ) hμ)

/-- Adding a scalar multiple of `extendIdentity` preserves rectangular tridiagonality. -/
theorem isRectTridiagonal_extendIdentity_add_smul {R : Type*} [CommRing R] {j : ℕ}
    (s : R) {T : Matrix (Fin (j + 1)) (Fin j) R} (hT : T.IsRectTridiagonal) :
    (extendIdentity R j + s • T).IsRectTridiagonal := by
  rw [Matrix.isRectTridiagonal_iff] at hT ⊢; intro r c hrc
  have hne : r.1 ≠ c.1 := by rcases hrc with h | h <;> omega
  simp [Matrix.add_apply, extendIdentity_apply, hne, hT r c hrc]

/-- Shifted bi-Lanczos decomposition for `1 + s • A` derived from `IsDualBiLanczosDecomp`. -/
theorem IsDualBiLanczosDecomp.shifted_isBiLanczosDecomp {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {j : ℕ} {V W : Matrix I (Fin (j + 1)) ℝ} {α β γ : Fin j → ℝ}
    (h : IsDualBiLanczosDecomp A V W α β γ) (s : ℝ) :
    ((1 : Matrix I I ℝ) + s • A).IsBiLanczosDecomp V W
      (extendIdentity ℝ j + s • biLanczosUnderT α β γ) := by
  have hbase := h.isBiLanczosDecomp; rw [Matrix.isBiLanczosDecomp_iff] at hbase ⊢
  refine ⟨hbase.1, isRectTridiagonal_extendIdentity_add_smul s hbase.2.1, ?_⟩
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
    mul_extendIdentity, hbase.2.2]

end BiLanczosRelations

/-! ### 3. Residual Colinearity via Rank–Nullity and Residual Polynomials -/

section Lemma1

/-- Dot-product orthogonal complement $S^{\perp} = \{x \mid \forall y \in S, y \cdot x = 0\}$. -/
def dotOrthogonal {I R : Type*} [Fintype I] [CommRing R] (S : Submodule R (I → R)) :
    Submodule R (I → R) where
  carrier := {x : I → R | ∀ y ∈ S, dotProduct y x = 0}
  add_mem' hx hy z hz := by rw [dotProduct_add, hx z hz, hy z hz, add_zero]
  zero_mem' z _ := dotProduct_zero z
  smul_mem' c x hx z hz := by rw [dotProduct_smul, hx z hz, smul_eq_mul, mul_zero]
/-- Definitional expansion of `dotOrthogonal`. -/
theorem dotOrthogonal_def {I R : Type*} [Fintype I] [CommRing R] (S : Submodule R (I → R)) :
    (dotOrthogonal S : Set (I → R)) = {x : I → R | ∀ y ∈ S, dotProduct y x = 0} := rfl
/-- Membership characterization for `dotOrthogonal`. -/
@[simp, grind =] theorem mem_dotOrthogonal_iff {I R : Type*} [Fintype I] [CommRing R]
    {S : Submodule R (I → R)} {x : I → R} :
    x ∈ dotOrthogonal S ↔ ∀ y ∈ S, dotProduct y x = 0 := Iff.rfl
private lemma mem_dotOrthogonal_span_range_iff {I R : Type*} [Fintype I] [CommRing R]
    {J : Type*} (w : J → (I → R)) (x : I → R) :
    x ∈ dotOrthogonal (Submodule.span R (Set.range w)) ↔ ∀ k : J, dotProduct (w k) x = 0 := by
  refine ⟨fun hx k ↦ hx (w k) (Submodule.subset_span ⟨k, rfl⟩), fun hx y hy ↦ ?_⟩
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨k, rfl⟩ := hz; exact hx k
  | zero => rw [zero_dotProduct]
  | add _ _ _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
  | smul _ _ _ ha => rw [smul_dotProduct, ha, smul_eq_mul, mul_zero]

/-- Rank-nullity dimension-one intersection: if `v : Fin (i + 1) → (I → ℝ)` is linearly
independent spanning $K_{i+1}$, `w : Fin i → (I → ℝ)` spans $L_i$, and $w_r \cdot v_c =
\delta_{r, c}$ for `r, c : Fin i`, then $\dim_{\mathbb{R}}(L_i^{\perp} \cap K_{i+1}) = 1$. -/
theorem finrank_inter_dotOrthogonal_eq_one {I : Type*} [Fintype I] {i : ℕ}
    (v : Fin (i + 1) → (I → ℝ)) (w : Fin i → (I → ℝ)) (hv_indep : LinearIndependent ℝ v)
    (hwv : ∀ r c : Fin i, dotProduct (w r) (v c.castSucc) = if r = c then 1 else 0) :
    Module.finrank ℝ
      ↥(Submodule.span ℝ (Set.range v) ⊓ dotOrthogonal (Submodule.span ℝ (Set.range w))) = 1 := by
  let Ksub := Submodule.span ℝ (Set.range v); let Lsub := Submodule.span ℝ (Set.range w)
  let φ : Ksub →ₗ[ℝ] (Fin i → ℝ) :=
    { toFun := fun x r ↦ dotProduct (w r) x.1
      map_add' := fun x y ↦ by ext r; exact dotProduct_add (w r) x.1 y.1
      map_smul' := fun c x ↦ by ext r; simp [dotProduct_smul, smul_eq_mul] }
  have hrange : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun y _ ↦
    ⟨⟨∑ c : Fin i, y c • v c.castSucc, Submodule.sum_mem _ fun c _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨c.castSucc, rfl⟩)⟩,
      by ext r; change dotProduct (w r) (∑ c : Fin i, y c • v c.castSucc) = y r
         simp [dotProduct_sum, dotProduct_smul, hwv]⟩
  have hker_map : (LinearMap.ker φ).map Ksub.subtype = Ksub ⊓ dotOrthogonal Lsub := by
    ext x; rw [Submodule.mem_map, Submodule.mem_inf, mem_dotOrthogonal_span_range_iff]
    exact ⟨fun ⟨⟨_, hy⟩, hker, rfl⟩ ↦ ⟨hy, fun k ↦ congr_fun hker k⟩,
      fun ⟨hx, hdot⟩ ↦ ⟨⟨x, hx⟩, funext hdot, rfl⟩⟩
  have hfin_ker :
      Module.finrank ℝ ↥(Ksub ⊓ dotOrthogonal Lsub) = Module.finrank ℝ (LinearMap.ker φ) := by
    rw [← hker_map]
    exact (Submodule.equivMapOfInjective Ksub.subtype Subtype.val_injective
      (LinearMap.ker φ)).finrank_eq.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_fin_fun,
    show Module.finrank ℝ Ksub = i + 1 from by simpa [Ksub] using finrank_span_eq_card hv_indep,
    ← hfin_ker] at hrn
  exact Nat.add_left_cancel hrn
/-- Matrix biorthogonal pair version of the dimension-one intersection theorem. -/
theorem finrank_inter_dotOrthogonal_eq_one_of_biorthogonal {I : Type*} [Fintype I] {i : ℕ}
    (V W : Matrix I (Fin (i + 1)) ℝ) (hWV : Wᵀ * V = 1) :
    let vCols : Fin (i + 1) → (I → ℝ) := fun c r ↦ V r c
    let wCols : Fin i → (I → ℝ) := fun c r ↦ W.firstCols r c
    Module.finrank ℝ ↥(Submodule.span ℝ (Set.range vCols) ⊓
      dotOrthogonal (Submodule.span ℝ (Set.range wCols))) = 1 := by
  intro vCols wCols
  have hpair : Matrix.IsBiorthogonalPair V W := by
    rw [Matrix.isBiorthogonalPair_iff, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hWV
  have hv_indep : LinearIndependent ℝ vCols := by
    rw [Fintype.linearIndependent_iff]; intro g hg c
    exact congr_fun (hpair.mulVec_injective ((show V *ᵥ g = 0 from by
      ext r; simpa [Matrix.mulVec, dotProduct, vCols, mul_comm] using congr_fun hg r).trans
      (Matrix.mulVec_zero _).symm)) c
  have hwv : ∀ r c : Fin i, dotProduct (wCols r) (vCols c.castSucc) = if r = c then 1 else 0 :=
    fun r c ↦ by simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.firstCols_apply,
      dotProduct, wCols, vCols, Matrix.one_apply, Fin.castSucc_inj] using
        congr_fun (congr_fun hWV r.castSucc) c.castSucc
  exact finrank_inter_dotOrthogonal_eq_one vCols wCols hv_indep hwv
/-- Colinearity from a 1-dimensional intersection. -/
theorem exists_smul_eq_of_finrank_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {J : Submodule K V} (hJ : Module.finrank K J = 1)
    {r rTilde : V} (hr : r ∈ J) (hrTilde : rTilde ∈ J) (hne : rTilde ≠ 0) :
    ∃ ζ : K, r = ζ • rTilde := by
  have hfin : FiniteDimensional K J := Module.finite_of_finrank_eq_succ hJ
  have hspan : K ∙ (⟨rTilde, hrTilde⟩ : J) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_singleton (fun h ↦ hne (congr_arg Subtype.val h))).trans hJ.symm)
  obtain ⟨ζ, hζ⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top :
    (⟨r, hr⟩ : J) ∈ K ∙ (⟨rTilde, hrTilde⟩ : J))
  exact ⟨ζ, (congr_arg Subtype.val hζ).symm⟩
/-- Colinearity in $L_i^{\perp} \cap K_{i+1}$ under biorthogonality. -/
theorem exists_smul_eq_of_mem_inter_dotOrthogonal {I : Type*} [Fintype I] {i : ℕ}
    (v : Fin (i + 1) → (I → ℝ)) (w : Fin i → (I → ℝ)) (hv_indep : LinearIndependent ℝ v)
    (hwv : ∀ r c : Fin i, dotProduct (w r) (v c.castSucc) = if r = c then 1 else 0)
    {r rTilde : I → ℝ}
    (hr : r ∈ Submodule.span ℝ (Set.range v) ⊓ dotOrthogonal (Submodule.span ℝ (Set.range w)))
    (hrTilde :
      rTilde ∈ Submodule.span ℝ (Set.range v) ⊓ dotOrthogonal (Submodule.span ℝ (Set.range w)))
    (hrTilde_ne : rTilde ≠ 0) : ∃ ζ : ℝ, r = ζ • rTilde :=
  exists_smul_eq_of_finrank_eq_one
    (finrank_inter_dotOrthogonal_eq_one v w hv_indep hwv) hr hrTilde hrTilde_ne

/-- Krylov-subspace residual collinearity: $r_i = q_i(A)\tilde{b}$ and
$\tilde{r}_i = \tilde{q}_i(s I + A)\tilde{b}$ are collinear when both belong to $L_i^{\perp}$. -/
theorem lemma1_krylov_residual_colinearity {I : Type*} [Fintype I] {i : ℕ}
    (A : Matrix I I ℝ) (bTilde : I → ℝ) (s : ℝ) (q qTilde : ℝ[X])
    (hq : q ∈ Polynomial.residualPolySet ℝ i) (hqTilde : qTilde ∈ Polynomial.residualPolySet ℝ i)
    (v : Fin (i + 1) → (I → ℝ)) (w : Fin i → (I → ℝ)) (hv_indep : LinearIndependent ℝ v)
    (hv_span :
      Submodule.span ℝ (Set.range v) = Module.End.krylovSubspace A.mulVecLin bTilde (i + 1))
    (hwv : ∀ r c : Fin i, dotProduct (w r) (v c.castSucc) = if r = c then 1 else 0)
    (hr_orth :
      Polynomial.aeval A.mulVecLin q bTilde ∈ dotOrthogonal (Submodule.span ℝ (Set.range w)))
    (hrTilde_orth :
      Polynomial.aeval (s • (1 : Module.End ℝ (I → ℝ)) + A.mulVecLin) qTilde bTilde ∈
        dotOrthogonal (Submodule.span ℝ (Set.range w)))
    (hrTilde_ne :
      Polynomial.aeval (s • (1 : Module.End ℝ (I → ℝ)) + A.mulVecLin) qTilde bTilde ≠ 0) :
    ∃ ζ : ℝ, Polynomial.aeval A.mulVecLin q bTilde =
      ζ • Polynomial.aeval (s • (1 : Module.End ℝ (I → ℝ)) + A.mulVecLin) qTilde bTilde := by
  rw [Polynomial.mem_residualPolySet_iff, Polynomial.mem_degreeLE] at hq hqTilde
  have hmem (f : Module.End ℝ (I → ℝ)) {p : ℝ[X]} (hp : p.degree ≤ i)
      (hsub : Submodule.span ℝ (Set.range v) = Module.End.krylovSubspace f bTilde (i + 1)) :
      Polynomial.aeval f p bTilde ∈ Submodule.span ℝ (Set.range v) :=
    hsub ▸ Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr
      ⟨p, Polynomial.mem_degreeLT.mpr (hp.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self i))),
        rfl⟩
  exact exists_smul_eq_of_mem_inter_dotOrthogonal v w hv_indep hwv
    ⟨hmem A.mulVecLin hq.1 hv_span, hr_orth⟩
    ⟨hmem _ hqTilde.1 (hv_span.trans (krylovSubspace_smul_one_add_eq A.mulVecLin bTilde s _).symm),
      hrTilde_orth⟩ hrTilde_ne
/-- Direct evaluation identity: if $\tilde{q}(0) = 1$ and $\tilde{q}(s + t) = \zeta^{-1} q(t)$
for all $t$, then $\zeta = q(-s)$ (for $\zeta \neq 0$). -/
theorem zeta_eq_eval_residualPoly_of_poly_rel {K : Type*} [Field K]
    (q qTilde : K[X]) {s ζ : K} (hζ : ζ ≠ 0) (hqTilde0 : qTilde.eval 0 = 1)
    (hrel : ∀ t : K, qTilde.eval (s + t) = ζ⁻¹ * q.eval t) : ζ = q.eval (-s) := by
  have h0 := hrel (-s); rw [add_neg_cancel, hqTilde0] at h0
  simpa [mul_inv_cancel_left₀ hζ] using congr_arg (fun x ↦ ζ * x) h0

private lemma krylov_poly_injective_of_finrank {I : Type*} [Fintype I] {i : ℕ}
    (A : Matrix I I ℝ) (bTilde : I → ℝ)
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.mulVecLin bTilde (i + 1)) = i + 1)
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ i)
    (hzero : Polynomial.aeval A.mulVecLin p bTilde = 0) : p = 0 := by
  let kVecs : Fin (i + 1) → (I → ℝ) :=
    fun k ↦ ((A.mulVecLin : Module.End ℝ (I → ℝ)) ^ (k : ℕ)) bTilde
  have hspan : Submodule.span ℝ (Set.range kVecs) =
      Module.End.krylovSubspace A.mulVecLin bTilde (i + 1) := by
    rw [Module.End.krylovSubspace_def]; congr 1; ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iio, kVecs]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, k.isLt, hk⟩, fun ⟨n, hn, hx⟩ ↦ ⟨⟨n, hn⟩, hx⟩⟩
  have hindep : LinearIndependent ℝ kVecs := by
    refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
    change Fintype.card (Fin (i + 1)) = Module.finrank ℝ ↥(Submodule.span ℝ (Set.range kVecs))
    rw [hspan, hdim, Fintype.card_fin]
  have hcoeff : ∀ k : Fin (i + 1), p.coeff (k : ℕ) = 0 := by
    have hsum : ∑ k : Fin (i + 1), p.coeff (k : ℕ) • kVecs k = 0 := by
      rw [← hzero]
      have hdeg_lt : p.natDegree < i + 1 := by
        rcases eq_or_ne p 0 with rfl | hp0
        · simp
        · have hd := Polynomial.mem_degreeLE.mp hp; rw [Polynomial.degree_eq_natDegree hp0] at hd
          exact_mod_cast (show (p.natDegree : WithBot ℕ) < ((i + 1 : ℕ) : WithBot ℕ) from
            hd.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self i)))
      conv_rhs => rw [Polynomial.as_sum_range' p (i + 1) hdeg_lt]
      simp only [map_sum, LinearMap.sum_apply]
      rw [← Fin.sum_univ_eq_sum_range
        (fun k ↦ (Polynomial.aeval A.mulVecLin (Polynomial.monomial k (p.coeff k))) bTilde)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [kVecs, Algebra.algebraMap_eq_smul_one]
    exact fun k ↦ Fintype.linearIndependent_iff.mp hindep _ hsum k
  ext m; by_cases hm : m < i + 1
  · exact hcoeff ⟨m, hm⟩
  · exact Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.mem_degreeLE.mp hp).trans_lt (by exact_mod_cast (by omega : i < m)))

/-- Polynomial collinearity identity from Krylov dimension: when
$\dim_{\mathbb{R}} \mathcal{K}_{i+1}(A, \tilde{b}) = i + 1$, $q_i(A)\tilde{b} = \zeta_i
\tilde{q}_i(s I + A)\tilde{b}$ forces $q_i(t) = \zeta_i \tilde{q}_i(t + s)$ and
$\zeta_i = q_i(-s)$. -/
theorem zeta_eq_eval_residualPoly {I : Type*} [Fintype I] {i : ℕ}
    (A : Matrix I I ℝ) (bTilde : I → ℝ)
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace A.mulVecLin bTilde (i + 1)) = i + 1)
    (q qTilde : ℝ[X]) (hq : q ∈ Polynomial.residualPolySet ℝ i)
    (hqTilde : qTilde ∈ Polynomial.residualPolySet ℝ i) (s ζ : ℝ)
    (hcol : Polynomial.aeval A.mulVecLin q bTilde =
      ζ • Polynomial.aeval (s • (1 : Module.End ℝ (I → ℝ)) + A.mulVecLin) qTilde bTilde) :
    q = Polynomial.C ζ * qTilde.comp (Polynomial.X + Polynomial.C s) ∧ ζ = q.eval (-s) := by
  have hcomp_op : Polynomial.aeval (s • (1 : Module.End ℝ (I → ℝ)) + A.mulVecLin) qTilde =
      Polynomial.aeval A.mulVecLin (qTilde.comp (Polynomial.X + Polynomial.C s)) := by
    simpa [add_comm] using aeval_smul_add_smul_one_eq_comp A.mulVecLin 1 s qTilde
  have hdiff_eval : Polynomial.aeval A.mulVecLin
      (q - Polynomial.C ζ * qTilde.comp (Polynomial.X + Polynomial.C s)) bTilde = 0 := by
    rw [map_sub, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
      mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, ← hcomp_op, hcol, sub_self]
  rw [Polynomial.mem_residualPolySet_iff] at hq hqTilde
  have hcomp_deg : qTilde.comp (Polynomial.X + Polynomial.C s) ∈ Polynomial.degreeLE ℝ i := by
    rw [Polynomial.mem_degreeLE]
    rcases eq_or_ne (qTilde.comp (Polynomial.X + Polynomial.C s)) 0 with h0 | hne
    · rw [h0, Polynomial.degree_zero]; exact bot_le
    · have hq0 : qTilde ≠ 0 := fun hz ↦ hne (by rw [hz, Polynomial.zero_comp])
      have hq_nat : qTilde.natDegree ≤ i := by
        have hd := Polynomial.mem_degreeLE.mp hqTilde.1
        rw [Polynomial.degree_eq_natDegree hq0] at hd; exact_mod_cast hd
      have hxs : (Polynomial.X + Polynomial.C s).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      rw [Polynomial.degree_eq_natDegree hne]
      exact_mod_cast (Polynomial.natDegree_comp_le).trans ((Nat.mul_le_mul_left _ hxs).trans
        (by simpa using hq_nat))
  have hdiff_deg :
      q - Polynomial.C ζ * qTilde.comp (Polynomial.X + Polynomial.C s) ∈ Polynomial.degreeLE ℝ i :=
    Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sub_le _ _).trans (max_le
      (Polynomial.mem_degreeLE.mp hq.1) ((Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le (Polynomial.mem_degreeLE.mp hcomp_deg)).trans
          (by simp)))))
  have hpoly_eq := sub_eq_zero.mp
    (krylov_poly_injective_of_finrank A bTilde hdim hdiff_deg hdiff_eval)
  exact ⟨hpoly_eq, by simpa [Polynomial.eval_comp, hqTilde.2] using
    (congr_arg (fun f : ℝ[X] ↦ f.eval (-s)) hpoly_eq).symm⟩

end Lemma1

/-! ### 4. Three-Term Recurrences, Shift Parameters, and Sign Repair -/

section ThreeTermRecurrences

/-- Seed BiCG three-term residual recurrence. -/
theorem seedResidual_threeTerm {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (rPrev rCurr rNext vCurr vNext : I → ℝ)
    {αPrev αCurr βCurr : ℝ} (hαPrev : αPrev ≠ 0) (hv : vNext = rCurr - βCurr • vCurr)
    (hrCurr : rCurr = rPrev - αPrev • (A *ᵥ vCurr))
    (hrNext : rNext = rCurr - αCurr • (A *ᵥ vNext)) :
    rNext = (-αCurr) • (A *ᵥ rCurr) + (βCurr * αCurr / αPrev) • rPrev +
      (1 - βCurr * αCurr / αPrev) • rCurr := by
  have hAv : A *ᵥ vCurr = αPrev⁻¹ • (rPrev - rCurr) := by
    ext k; have hk := congr_fun hrCurr k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢; field_simp [hαPrev]; linarith
  rw [hrNext, hv, Matrix.mulVec_sub, Matrix.mulVec_smul, hAv]
  ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hαPrev]; ring

/-- Polynomial three-term residual recurrence step. -/
noncomputable def residualPolyStep (αPrev αCurr βCurr : ℝ) (qPrev qCurr : ℝ[X]) : ℝ[X] :=
  -Polynomial.C αCurr * Polynomial.X * qCurr +
    Polynomial.C (βCurr * αCurr / αPrev) * qPrev +
    Polynomial.C (1 - βCurr * αCurr / αPrev) * qCurr

/-- Definitional expansion of `residualPolyStep`. -/
theorem residualPolyStep_def (αPrev αCurr βCurr : ℝ) (qPrev qCurr : ℝ[X]) :
    residualPolyStep αPrev αCurr βCurr qPrev qCurr =
      -Polynomial.C αCurr * Polynomial.X * qCurr +
        Polynomial.C (βCurr * αCurr / αPrev) * qPrev +
        Polynomial.C (1 - βCurr * αCurr / αPrev) * qCurr := rfl

/-- Evaluating `residualPolyStep` at `0` preserves normalization `q(0) = 1`. -/
theorem residualPolyStep_eval_zero (αPrev αCurr βCurr : ℝ) {qPrev qCurr : ℝ[X]}
    (hqPrev : qPrev.eval 0 = 1) (hqCurr : qCurr.eval 0 = 1) :
    (residualPolyStep αPrev αCurr βCurr qPrev qCurr).eval 0 = 1 := by
  rw [residualPolyStep_def]; simp [hqPrev, hqCurr]

/-- Degree and normalization preservation of `residualPolyStep` in `Polynomial.residualPolySet`. -/
theorem residualPolyStep_mem_residualPolySet {i : ℕ} (αPrev αCurr βCurr : ℝ)
    {qPrev qCurr : ℝ[X]} (hqPrev : qPrev ∈ Polynomial.residualPolySet ℝ i)
    (hqCurr : qCurr ∈ Polynomial.residualPolySet ℝ i) :
    residualPolyStep αPrev αCurr βCurr qPrev qCurr ∈ Polynomial.residualPolySet ℝ (i + 1) := by
  rw [Polynomial.mem_residualPolySet_iff, Polynomial.mem_degreeLE] at hqPrev hqCurr ⊢
  refine ⟨?_, residualPolyStep_eval_zero αPrev αCurr βCurr hqPrev.2 hqCurr.2⟩
  rw [residualPolyStep_def]
  have hc : (-Polynomial.C αCurr).degree ≤ 0 := by
    rw [← Polynomial.C_neg]; exact Polynomial.degree_C_le
  have hcx : (-Polynomial.C αCurr * Polynomial.X).degree ≤ (1 : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans
      (by simpa using add_le_add hc (Polynomial.degree_X_le (R := ℝ)))
  have h1 : (-Polynomial.C αCurr * Polynomial.X * qCurr).degree ≤ ((i + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans (by
      simpa [Nat.cast_add, add_comm] using add_le_add hcx hqCurr.1)
  have hle : (i : WithBot ℕ) ≤ ((i + 1 : ℕ) : WithBot ℕ) :=
    WithBot.coe_le_coe.mpr (Nat.le_succ i)
  have hC {c : ℝ} {q : ℝ[X]} (hq : q.degree ≤ i) :
      (Polynomial.C c * q).degree ≤ ((i + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans ((add_le_add (Polynomial.degree_C_le :
      (Polynomial.C _ : ℝ[X]).degree ≤ 0) hq).trans (by simpa using hle))
  exact (Polynomial.degree_add_le _ _).trans
    (max_le ((Polynomial.degree_add_le _ _).trans (max_le h1 (hC hqPrev.1))) (hC hqCurr.1))

/-- Operator polynomial identity for `residualPolyStep`. -/
theorem residualPoly_threeTerm_aeval {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (bTilde rPrev rCurr rNext vCurr vNext : I → ℝ)
    {αPrev αCurr βCurr : ℝ} (hαPrev : αPrev ≠ 0) (qPrev qCurr : ℝ[X])
    (hrPrev_poly : rPrev = Polynomial.aeval A.mulVecLin qPrev bTilde)
    (hrCurr_poly : rCurr = Polynomial.aeval A.mulVecLin qCurr bTilde)
    (hv : vNext = rCurr - βCurr • vCurr) (hrCurr : rCurr = rPrev - αPrev • (A *ᵥ vCurr))
    (hrNext : rNext = rCurr - αCurr • (A *ᵥ vNext)) :
    rNext =
      Polynomial.aeval A.mulVecLin (residualPolyStep αPrev αCurr βCurr qPrev qCurr) bTilde := by
  rw [seedResidual_threeTerm A rPrev rCurr rNext vCurr vNext hαPrev hv hrCurr hrNext,
    hrPrev_poly, hrCurr_poly, residualPolyStep_def]
  simp only [map_add, map_mul, map_neg, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, LinearMap.add_apply, LinearMap.neg_apply,
    mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, Matrix.mulVecLin_apply]
  ext k; simp

/-- Scalar three-term recurrence evaluated at `ω`. -/
theorem zeta_threeTerm (αPrev αCurr βCurr ω : ℝ) (qPrev qCurr : ℝ[X]) :
    (residualPolyStep αPrev αCurr βCurr qPrev qCurr).eval ω =
      (1 - αCurr * ω - βCurr * αCurr / αPrev) * qCurr.eval ω +
        (βCurr * αCurr / αPrev) * qPrev.eval ω := by
  rw [residualPolyStep_def]; simp; ring

/-- Shifted step size $\tilde{\alpha}_i = -\alpha_i (\zeta_i / \zeta_{i+1})$. -/
noncomputable def shiftAlpha (α ζCurr ζNext : ℝ) : ℝ := -α * (ζCurr / ζNext)
/-- Definitional expansion of `shiftAlpha`. -/
theorem shiftAlpha_def (α ζCurr ζNext : ℝ) :
    shiftAlpha α ζCurr ζNext = -α * (ζCurr / ζNext) := rfl
/-- Shifted momentum scalar $\tilde{\beta}_i = (\zeta_{i-1} / \zeta_i)^2 \beta_i$. -/
noncomputable def shiftBeta (β ζPrev ζCurr : ℝ) : ℝ := (ζPrev / ζCurr) ^ 2 * β
/-- Definitional expansion of `shiftBeta`. -/
theorem shiftBeta_def (β ζPrev ζCurr : ℝ) :
    shiftBeta β ζPrev ζCurr = (ζPrev / ζCurr) ^ 2 * β := rfl
/-- Algebraic simplification identity for $\tilde{\beta}_i$. -/
theorem shiftCoeff_beta_simplify {αPrev αCurr βCurr ζPrev ζCurr ζNext : ℝ}
    (hαPrev : αPrev ≠ 0) (hαCurr : αCurr ≠ 0) (hζCurr : ζCurr ≠ 0) (hζNext : ζNext ≠ 0) :
    (αCurr / shiftAlpha αCurr ζCurr ζNext) * (shiftAlpha αPrev ζPrev ζCurr / αPrev) *
      (ζPrev / ζNext) * βCurr = shiftBeta βCurr ζPrev ζCurr := by
  rw [shiftAlpha_def, shiftAlpha_def, shiftBeta_def]; field_simp [hαPrev, hαCurr, hζCurr, hζNext]
/-- Identity matching the three-term momentum ratio
$\tilde{\beta}_i \tilde{\alpha}_i / \tilde{\alpha}_{i-1}$. -/
theorem shiftCoeff_ratio {αPrev αCurr βCurr ζPrev ζCurr ζNext : ℝ}
    (hαPrev : αPrev ≠ 0) (hζPrev : ζPrev ≠ 0) (hζCurr : ζCurr ≠ 0) :
    shiftBeta βCurr ζPrev ζCurr * shiftAlpha αCurr ζCurr ζNext / shiftAlpha αPrev ζPrev ζCurr =
      (ζPrev / ζNext) * (βCurr * αCurr / αPrev) := by
  rw [shiftAlpha_def, shiftAlpha_def, shiftBeta_def]; field_simp [hαPrev, hζPrev, hζCurr]

/-- Shifted residual three-term recurrence with leading coefficient $+\tilde{\alpha}_i$ under
$\tilde{\alpha}_i = -\alpha_i (\zeta_i / \zeta_{i+1})$ and
$\tilde{\beta}_i = (\zeta_{i-1} / \zeta_i)^2 \beta_i$. -/
theorem shiftedResidual_threeTerm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (s : ℝ) (rPrev rCurr rNext rTildePrev rTildeCurr rTildeNext : I → ℝ)
    {αPrev αCurr βCurr ζPrev ζCurr ζNext : ℝ} (hαPrev : αPrev ≠ 0) (hζPrev : ζPrev ≠ 0)
    (hζCurr : ζCurr ≠ 0) (hζNext : ζNext ≠ 0)
    (hζ : ζNext = (1 - αCurr * (-s) - βCurr * αCurr / αPrev) * ζCurr +
      (βCurr * αCurr / αPrev) * ζPrev) (hrPrev : rPrev = ζPrev • rTildePrev)
    (hrCurr : rCurr = ζCurr • rTildeCurr) (hrNext : rNext = ζNext • rTildeNext)
    (hstar : rNext = (-αCurr) • (A *ᵥ rCurr) + (βCurr * αCurr / αPrev) • rPrev +
      (1 - βCurr * αCurr / αPrev) • rCurr) :
    let αTildePrev := shiftAlpha αPrev ζPrev ζCurr; let αTildeCurr := shiftAlpha αCurr ζCurr ζNext
    let βTildeCurr := shiftBeta βCurr ζPrev ζCurr
    rTildeNext = αTildeCurr • ((s • (1 : Matrix I I ℝ) + A) *ᵥ rTildeCurr) +
      (βTildeCurr * αTildeCurr / αTildePrev) • rTildePrev +
      (1 - βTildeCurr * αTildeCurr / αTildePrev) • rTildeCurr := by
  intro αTildePrev αTildeCurr βTildeCurr
  rw [shiftCoeff_ratio hαPrev hζPrev hζCurr, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  ext k; have hk := congr_fun hstar k; rw [hrPrev, hrCurr, hrNext] at hk
  dsimp [αTildeCurr, shiftAlpha]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul] at hk ⊢
  field_simp [hαPrev, hζCurr, hζNext] at hk ⊢; rw [hζ] at hk ⊢
  field_simp [hαPrev] at hk ⊢; linear_combination (norm := ring) hk

/-- Whenever $\tilde{\alpha}_i \ne 0$ and $(s I + A)\tilde{r}_i \ne 0$, negating the leading
coefficient to $-\tilde{\alpha}_i$ disagrees with the true shifted residual $\tilde{r}_{i+1}$. -/
theorem shiftedResidual_printed_sign_ne {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (s : ℝ) (rPrev rCurr rNext rTildePrev rTildeCurr rTildeNext : I → ℝ)
    {αPrev αCurr βCurr ζPrev ζCurr ζNext : ℝ} (hαPrev : αPrev ≠ 0) (hαCurr : αCurr ≠ 0)
    (hζPrev : ζPrev ≠ 0) (hζCurr : ζCurr ≠ 0) (hζNext : ζNext ≠ 0)
    (hζ : ζNext = (1 - αCurr * (-s) - βCurr * αCurr / αPrev) * ζCurr +
      (βCurr * αCurr / αPrev) * ζPrev) (hrPrev : rPrev = ζPrev • rTildePrev)
    (hrCurr : rCurr = ζCurr • rTildeCurr) (hrNext : rNext = ζNext • rTildeNext)
    (hstar : rNext = (-αCurr) • (A *ᵥ rCurr) + (βCurr * αCurr / αPrev) • rPrev +
      (1 - βCurr * αCurr / αPrev) • rCurr)
    (hAv : (s • (1 : Matrix I I ℝ) + A) *ᵥ rTildeCurr ≠ 0) :
    let αTildePrev := shiftAlpha αPrev ζPrev ζCurr; let αTildeCurr := shiftAlpha αCurr ζCurr ζNext
    let βTildeCurr := shiftBeta βCurr ζPrev ζCurr
    rTildeNext ≠ (-αTildeCurr) • ((s • (1 : Matrix I I ℝ) + A) *ᵥ rTildeCurr) +
      (βTildeCurr * αTildeCurr / αTildePrev) • rTildePrev +
      (1 - βTildeCurr * αTildeCurr / αTildePrev) • rTildeCurr := by
  intro αTildePrev αTildeCurr βTildeCurr heq
  have htrue := shiftedResidual_threeTerm A s rPrev rCurr rNext rTildePrev rTildeCurr rTildeNext
    hαPrev hζPrev hζCurr hζNext hζ hrPrev hrCurr hrNext hstar
  have hdiff : (2 * αTildeCurr) • ((s • (1 : Matrix I I ℝ) + A) *ᵥ rTildeCurr) = 0 := by
    have hsub := congr_arg (fun v ↦ v -
      ((-αTildeCurr) • ((s • (1 : Matrix I I ℝ) + A) *ᵥ rTildeCurr) +
        (βTildeCurr * αTildeCurr / αTildePrev) • rTildePrev +
        (1 - βTildeCurr * αTildeCurr / αTildePrev) • rTildeCurr)) (htrue.symm.trans heq)
    ext k; have hk := congr_fun hsub k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
    linarith
  have hαTilde : αTildeCurr ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hαCurr) (div_ne_zero hζCurr hζNext)
  rcases smul_eq_zero.mp hdiff with h2 | hzero
  · exact absurd h2 (mul_ne_zero two_ne_zero hαTilde)
  · exact hAv hzero

end ThreeTermRecurrences

/-! ### 5. Exact Right- and Left-Preconditioned Chebyshev BiCG -/

section Algorithm1

/-- Seed-system state `(r_i, s_i, v_i^*, w_i^*, u_i^{sd}, \rho_{i-1}, \alpha_{i-1})` for
shifted preconditioned BiCG. -/
@[ext] structure ExactBiCGSeedState (I : Type*) where
  /-- Current seed residual $r_i$. -/ r : I → ℝ
  /-- Current shadow residual $s_i$. -/ s : I → ℝ
  /-- Current primal search direction $v_i^*$. -/ vStar : I → ℝ
  /-- Current shadow search direction $w_i^*$. -/ wStar : I → ℝ
  /-- Current seed iterate $u_i^{sd}$. -/ uSeed : I → ℝ
  /-- Previous inner product $\rho_{i-1}$. -/ rhoPrev : ℝ
  /-- Previous step size $\alpha_{i-1}$. -/ alphaPrev : ℝ
/-- Shifted-system state `(\zeta_{i-1}, \zeta_i, \tilde{v}_i, \tilde{u}_i)` for a single shift
parameter $\mu_l$ in shifted BiCG. -/
@[ext] structure ExactBiCGShiftState (I : Type*) where
  /-- Previous shift scaling factor $\zeta_{i-1}(\mu_l)$. -/ zetaPrev : ℝ
  /-- Current shift scaling factor $\zeta_i(\mu_l)$. -/ zetaCurr : ℝ
  /-- Current shifted search direction $\tilde{v}_i(\mu_l)$. -/ vTilde : I → ℝ
  /-- Current shifted iterate $\tilde{u}_i(\mu_l)$. -/ uTilde : I → ℝ
/-- Combined shifted BiCG state tracking the seed BiCG variables and `k` shifted trajectories. -/
@[ext] structure ExactBiCGState (I : Type*) (k : ℕ) where
  /-- Seed BiCG state. -/ seed : ExactBiCGSeedState I
  /-- Array of shifted states for shifts `0, ..., k - 1`. -/ shifts : Fin k → ExactBiCGShiftState I
/-- Initial seed state for shifted BiCG. -/
def exactBiCGSeedInit {I : Type*} (bTilde cTilde : I → ℝ) : ExactBiCGSeedState I :=
  ⟨bTilde, cTilde, 0, 0, 0, 1, 1⟩
/-- Initial shift state for shifted BiCG. -/
def exactBiCGShiftInit (I : Type*) : ExactBiCGShiftState I := ⟨1, 1, 0, 0⟩
/-- Initial combined state for shifted BiCG. -/
def exactBiCGInit {I : Type*} (bTilde cTilde : I → ℝ) (k : ℕ) : ExactBiCGState I k :=
  ⟨exactBiCGSeedInit bTilde cTilde, fun _ ↦ exactBiCGShiftInit I⟩
/-- Biorthogonality scalar $\rho_i = r_i^{\top} s_i$. -/
def exactBiCGRho {I : Type*} [Fintype I] (st : ExactBiCGSeedState I) : ℝ := dotProduct st.r st.s
/-- Conjugate direction scalar $\beta_i = -\rho_i / \rho_{i-1}$. -/
noncomputable def exactBiCGBeta {I : Type*} [Fintype I] (st : ExactBiCGSeedState I) : ℝ :=
  -exactBiCGRho st / st.rhoPrev
/-- Primal search direction update $v_{i+1}^* = r_i - \beta_i v_i^*$. -/
noncomputable def exactBiCGVStarNext {I : Type*} [Fintype I] (st : ExactBiCGSeedState I) : I → ℝ :=
  st.r - exactBiCGBeta st • st.vStar
/-- Shadow search direction update $w_{i+1}^* = s_i - \beta_i w_i^*$. -/
noncomputable def exactBiCGWStarNext {I : Type*} [Fintype I] (st : ExactBiCGSeedState I) : I → ℝ :=
  st.s - exactBiCGBeta st • st.wStar
/-- Seed step size $\alpha_i = \rho_i / ((w_{i+1}^*)^{\top} (A v_{i+1}^*))$. -/
noncomputable def exactBiCGAlpha {I : Type*} [Fintype I] (A : Matrix I I ℝ)
    (st : ExactBiCGSeedState I) : ℝ :=
  exactBiCGRho st / dotProduct (exactBiCGWStarNext st) (A *ᵥ exactBiCGVStarNext st)
/-- Generic one-step seed BiCG update driven by a primal operator `A` and adjoint operator
`Aadj`. -/
noncomputable def exactBiCGSeedStepWith {I : Type*} [Fintype I] (A Aadj : Matrix I I ℝ)
    (st : ExactBiCGSeedState I) : ExactBiCGSeedState I :=
  let ρ := exactBiCGRho st; let vStarNext := exactBiCGVStarNext st
  let wStarNext := exactBiCGWStarNext st; let vHat1 := A *ᵥ vStarNext
  let α := ρ / dotProduct wStarNext vHat1; let vHat2 := Aadj *ᵥ wStarNext
  ⟨st.r - α • vHat1, st.s - α • vHat2, vStarNext, wStarNext, st.uSeed + α • vStarNext, ρ, α⟩
/-- Exact right-preconditioned Chebyshev BiCG seed step. -/
noncomputable def exactBiCGSeedStep {d n : ℕ} (a σ : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (st : ExactBiCGSeedState (Fin d × Fin n)) :
    ExactBiCGSeedState (Fin d × Fin n) :=
  let Kσ := companionK P - σ • companionM a P; let ρ := exactBiCGRho st
  let vStarNext := exactBiCGVStarNext st; let wStarNext := exactBiCGWStarNext st
  let vHat1 := companionM a P *ᵥ (Kσ⁻¹ *ᵥ vStarNext)
  let α := ρ / dotProduct wStarNext vHat1
  ⟨st.r - α • vHat1, st.s - α • (Kσ⁻¹ᵀ *ᵥ ((companionM a P)ᵀ *ᵥ wStarNext)),
    vStarNext, wStarNext, st.uSeed + α • vStarNext, ρ, α⟩
/-- Exact left-preconditioned Chebyshev BiCG seed step. -/
noncomputable def exactLeftBiCGSeedStep {d n : ℕ} (a : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (st : ExactBiCGSeedState (Fin d × Fin n)) :
    ExactBiCGSeedState (Fin d × Fin n) :=
  let K := companionK P; let ρ := exactBiCGRho st
  let vStarNext := exactBiCGVStarNext st; let wStarNext := exactBiCGWStarNext st
  let vHat1 := K⁻¹ *ᵥ (companionM a P *ᵥ vStarNext)
  let α := ρ / dotProduct wStarNext vHat1
  ⟨st.r - α • vHat1, st.s - α • ((companionM a P)ᵀ *ᵥ (K⁻¹ᵀ *ᵥ wStarNext)),
    vStarNext, wStarNext, st.uSeed + α • vStarNext, ρ, α⟩
/-- Equality between `exactBiCGSeedStep` and `exactBiCGSeedStepWith` on `rightSeedOp`. -/
theorem exactBiCGSeedStep_eq_with {d n : ℕ} (a σ : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (st : ExactBiCGSeedState (Fin d × Fin n)) :
    exactBiCGSeedStep a σ P st =
      exactBiCGSeedStepWith (rightSeedOp a P σ) (rightSeedOp a P σ)ᵀ st := by
  dsimp [exactBiCGSeedStep, exactBiCGSeedStepWith, rightSeedOp]
  simp only [Matrix.transpose_mul, Matrix.mulVec_mulVec]
/-- Equality between `exactLeftBiCGSeedStep` and `exactBiCGSeedStepWith` on `leftSeedOp`. -/
theorem exactLeftBiCGSeedStep_eq_with {d n : ℕ} (a : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (st : ExactBiCGSeedState (Fin d × Fin n)) :
    exactLeftBiCGSeedStep a P st =
      exactBiCGSeedStepWith (leftSeedOp a P) (leftSeedOp a P)ᵀ st := by
  dsimp [exactLeftBiCGSeedStep, exactBiCGSeedStepWith, leftSeedOp]
  simp only [Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- One shifted-system BiCG update step. -/
noncomputable def exactBiCGShiftStep {I : Type*} (ω α β αPrev : ℝ) (rCurr : I → ℝ)
    (sh : ExactBiCGShiftState I) : ExactBiCGShiftState I :=
  let ζNext := (1 - α * ω - β * α / αPrev) * sh.zetaCurr + (β * α / αPrev) * sh.zetaPrev
  let vTildeNext := (1 / sh.zetaCurr) • rCurr - shiftBeta β sh.zetaPrev sh.zetaCurr • sh.vTilde
  ⟨sh.zetaCurr, ζNext, vTildeNext, sh.uTilde + shiftAlpha α sh.zetaCurr ζNext • vTildeNext⟩

/-- Combined one-step right-preconditioned shifted BiCG iteration across `k` shifts `μ`. -/
noncomputable def exactBiCGStep {d n k : ℕ} (a σ : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (μ : Fin k → ℝ)
    (st : ExactBiCGState (Fin d × Fin n) k) : ExactBiCGState (Fin d × Fin n) k :=
  let nextSeed := exactBiCGSeedStep a σ P st.seed
  ⟨nextSeed, fun l ↦ exactBiCGShiftStep (-1 / (-μ l + σ)) nextSeed.alphaPrev
    (exactBiCGBeta st.seed) st.seed.alphaPrev st.seed.r (st.shifts l)⟩
/-- Combined one-step left-preconditioned shifted BiCG iteration across `k` shifts `μ`. -/
noncomputable def exactLeftBiCGStep {d n k : ℕ} (a : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (μ : Fin k → ℝ)
    (st : ExactBiCGState (Fin d × Fin n) k) : ExactBiCGState (Fin d × Fin n) k :=
  let nextSeed := exactLeftBiCGSeedStep a P st.seed
  ⟨nextSeed, fun l ↦ exactBiCGShiftStep (1 / μ l) nextSeed.alphaPrev
    (exactBiCGBeta st.seed) st.seed.alphaPrev st.seed.r (st.shifts l)⟩
/-- Post-processing map extracting $\tilde{x}(\mu) =
\bigl(\frac{-1}{-\mu+\sigma}(K - \sigma M)^{-1}\tilde{u}\bigr)_{1:n}$ for right-preconditioned
Chebyshev BiCG. -/
noncomputable def exactBiCGPostProcess {d n : ℕ} (hd : 0 < d) (a σ μ : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (uTilde : Fin d × Fin n → ℝ) : Fin n → ℝ :=
  fun r ↦ ((-1 / (-μ + σ)) • ((companionK P - σ • companionM a P)⁻¹ *ᵥ uTilde)) (⟨0, hd⟩, r)
/-- Post-processing map extracting $\tilde{x}(\mu) = (\mu^{-1}\tilde{u})_{1:n}$ for
left-preconditioned Chebyshev BiCG. -/
noncomputable def exactLeftBiCGPostProcess {d n : ℕ} (hd : 0 < d) (μ : ℝ)
    (uTilde : Fin d × Fin n → ℝ) : Fin n → ℝ := fun r ↦ ((1 / μ) • uTilde) (⟨0, hd⟩, r)
/-- Exact seed residual invariant: $r_i = \tilde{b} - A u_i^{sd}$ is preserved at every step. -/
theorem exactBiCGSeedStepWith_residual_invariant {I : Type*} [Fintype I]
    (A Aadj : Matrix I I ℝ) (bTilde : I → ℝ) (st : ExactBiCGSeedState I)
    (hres : st.r = bTilde - A *ᵥ st.uSeed) :
    (exactBiCGSeedStepWith A Aadj st).r =
      bTilde - A *ᵥ (exactBiCGSeedStepWith A Aadj st).uSeed := by
  dsimp [exactBiCGSeedStepWith]; rw [hres, Matrix.mulVec_add, Matrix.mulVec_smul]
  ext k; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
/-- Exact shadow residual invariant: $s_i = \tilde{c} - A^{\mathrm{adj}} w_i^{sd}$. -/
theorem exactBiCGSeedStepWith_adjoint_residual_invariant {I : Type*} [Fintype I]
    (A Aadj : Matrix I I ℝ) (cTilde : I → ℝ) (st : ExactBiCGSeedState I) (wSeed : I → ℝ)
    (hres : st.s = cTilde - Aadj *ᵥ wSeed) :
    let α := exactBiCGAlpha A st; let wSeedNext := wSeed + α • exactBiCGWStarNext st
    (exactBiCGSeedStepWith A Aadj st).s = cTilde - Aadj *ᵥ wSeedNext := by
  dsimp [exactBiCGSeedStepWith, exactBiCGAlpha]; rw [hres, Matrix.mulVec_add, Matrix.mulVec_smul]
  ext k; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
/-- Coupled shifted invariant linking $\tilde{u}_i$, $\tilde{v}_i$, $r_i$, and $v_i^*$ across
shifted BiCG steps under $A_{\omega} = -\omega I + A$. -/
def ExactShiftInvariant {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (bTilde : I → ℝ) (ω : ℝ) (st : ExactBiCGSeedState I) (sh : ExactBiCGShiftState I) : Prop :=
  bTilde + ((-ω) • (1 : Matrix I I ℝ) + A) *ᵥ sh.uTilde = (1 / sh.zetaCurr) • st.r ∧
    (sh.zetaPrev ^ 2) • (((-ω) • (1 : Matrix I I ℝ) + A) *ᵥ sh.vTilde) =
      ((sh.zetaCurr - sh.zetaPrev) / st.alphaPrev) • st.r + sh.zetaCurr • (A *ᵥ st.vStar)
/-- `ExactShiftInvariant` holds at the shifted BiCG initialization. -/
theorem exactShiftInvariant_init {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (bTilde cTilde : I → ℝ) (ω : ℝ) :
    ExactShiftInvariant A bTilde ω (exactBiCGSeedInit bTilde cTilde) (exactBiCGShiftInit I) := by
  constructor <;> simp [exactBiCGSeedInit, exactBiCGShiftInit]
/-- Preservation of `ExactShiftInvariant` across one shifted BiCG step whenever
$\alpha_{i-1}, \alpha_i, \zeta_i, \zeta_{i+1} \ne 0$. -/
theorem exactShiftInvariant_step {I : Type*} [Fintype I] [DecidableEq I]
    (A Aadj : Matrix I I ℝ) (bTilde : I → ℝ) (ω : ℝ)
    (st : ExactBiCGSeedState I) (sh : ExactBiCGShiftState I)
    (hinv : ExactShiftInvariant A bTilde ω st sh)
    (hαPrev : st.alphaPrev ≠ 0) (hα : exactBiCGAlpha A st ≠ 0) (hζCurr : sh.zetaCurr ≠ 0)
    (hζNext :
      (1 - exactBiCGAlpha A st * ω - exactBiCGBeta st * exactBiCGAlpha A st / st.alphaPrev) *
          sh.zetaCurr +
        (exactBiCGBeta st * exactBiCGAlpha A st / st.alphaPrev) * sh.zetaPrev ≠ 0) :
    ExactShiftInvariant A bTilde ω (exactBiCGSeedStepWith A Aadj st)
      (exactBiCGShiftStep ω (exactBiCGAlpha A st) (exactBiCGBeta st) st.alphaPrev st.r sh) := by
  let α := exactBiCGAlpha A st; let β := exactBiCGBeta st
  let ζNext := (1 - α * ω - β * α / st.alphaPrev) * sh.zetaCurr +
    (β * α / st.alphaPrev) * sh.zetaPrev
  let vStarNext := exactBiCGVStarNext st; let rNext := st.r - α • (A *ᵥ vStarNext)
  let vTildeNext := (1 / sh.zetaCurr) • st.r - shiftBeta β sh.zetaPrev sh.zetaCurr • sh.vTilde
  let uTildeNext := sh.uTilde + shiftAlpha α sh.zetaCurr ζNext • vTildeNext
  let Aω : Matrix I I ℝ := (-ω) • (1 : Matrix I I ℝ) + A
  have hα' : α ≠ 0 := hα; have hζNext' : ζNext ≠ 0 := hζNext
  have hvTilde : (sh.zetaCurr ^ 2) • (Aω *ᵥ vTildeNext) =
      ((ζNext - sh.zetaCurr) / α) • st.r + sh.zetaCurr • (A *ᵥ vStarNext) := by
    dsimp [vTildeNext, shiftBeta]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub, smul_smul, smul_smul,
      show sh.zetaCurr ^ 2 * ((sh.zetaPrev / sh.zetaCurr) ^ 2 * β) = β * sh.zetaPrev ^ 2 by
        field_simp [hζCurr], mul_smul β (sh.zetaPrev ^ 2)]
    dsimp only [Aω]; rw [hinv.2]; dsimp [vStarNext, exactBiCGVStarNext]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]; ext k
    have hAω : (Aω *ᵥ st.r) k = (-ω) * st.r k + (A *ᵥ st.r) k := by
      dsimp [Aω]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; simp
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hAω ⊢
    rw [hAω]; dsimp [ζNext, β]; field_simp [hαPrev, hα', hζCurr]; ring
  have hv2 : (sh.zetaCurr ^ 2) • (Aω *ᵥ vTildeNext) =
      ((ζNext - sh.zetaCurr) / α) • rNext + ζNext • (A *ᵥ vStarNext) := by
    rw [hvTilde]; dsimp [rNext]; ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hα']; ring
  have hu : bTilde + Aω *ᵥ uTildeNext = (1 / ζNext) • rNext := by
    dsimp [uTildeNext, shiftAlpha]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← add_assoc]
    change (bTilde + ((-ω) • (1 : Matrix I I ℝ) + A) *ᵥ sh.uTilde) + _ = _
    rw [hinv.1]; ext k; have hvt := congr_fun hvTilde k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hvt ⊢
    have hvt' : (Aω *ᵥ vTildeNext) k = (((ζNext - sh.zetaCurr) / α) * st.r k +
        sh.zetaCurr * (A *ᵥ vStarNext) k) / sh.zetaCurr ^ 2 := by
      field_simp [hα', hζCurr] at hvt ⊢; linarith
    change _ = (1 / ζNext) * (st.r k - α * (A *ᵥ vStarNext) k)
    rw [hvt']; field_simp [hα', hζCurr, hζNext']; ring
  exact ⟨hu, hv2⟩
/-- Exact companion residual relation for right-preconditioned Chebyshev BiCG. -/
theorem exactBiCG_companion_residual_eq {d n : ℕ} (a σ μ : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (hμσ : μ ≠ σ)
    (hσ : IsUnit (companionK P - σ • companionM a P)) (bTilde uTilde r : Fin d × Fin n → ℝ)
    (ζ : ℝ) (hres : bTilde + rightShiftedOp a P μ σ *ᵥ uTilde = (1 / ζ) • r) :
    bTilde - (companionK P - μ • companionM a P) *ᵥ
        ((-1 / (-μ + σ)) • ((companionK P - σ • companionM a P)⁻¹ *ᵥ uTilde)) =
      (1 / ζ) • r := by
  have hne : -μ + σ ≠ 0 := fun h ↦ hμσ (by linear_combination -h)
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← rightPrecond_scaled_eq a P hμσ hσ,
    Matrix.smul_mulVec, ← rightSeedOp_def a P σ, ← rightShiftedOp_def a P μ σ, smul_smul,
    show (-1 / (-μ + σ)) * (-μ + σ) = -1 by field_simp [hne], neg_one_smul, sub_neg_eq_add, hres]
/-- Exact solution recovery from `exactBiCGPostProcess` when `r = 0` and `2 ≤ d`. -/
theorem exactBiCGPostProcess_eq_of_residual_eq_zero {d n : ℕ} (hd : 2 ≤ d) (a σ μ : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (hμσ : μ ≠ σ)
    (hσ : IsUnit (companionK P - σ • companionM a P)) (b : Fin n → ℝ)
    (uTilde : Fin d × Fin n → ℝ) (ζ : ℝ)
    (hres : companionRhs b + rightShiftedOp a P μ σ *ᵥ uTilde =
      (1 / ζ) • (0 : Fin d × Fin n → ℝ)) :
    chebMatrixPoly a P μ *ᵥ exactBiCGPostProcess (by omega) a σ μ P uTilde = b := by
  have hcomp := exactBiCG_companion_residual_eq a σ μ P hμσ hσ (companionRhs b) uTilde 0 ζ hres
  rw [smul_zero, sub_eq_zero] at hcomp
  obtain ⟨x, _, hsol⟩ := (companionPencil_mulVec_eq_companionRhs_iff hd a P μ _ b).mp hcomp.symm
  rwa [show exactBiCGPostProcess (by omega) a σ μ P uTilde = x from by
    ext r; change ((-1 / (-μ + σ)) • ((companionK P - σ • companionM a P)⁻¹ *ᵥ uTilde))
      (⟨0, by omega⟩, r) = x r; rw [hsol, companionSol_apply, chebyshevTau_zero, one_mul]]
/-- Exact companion residual relation for left-preconditioned Chebyshev BiCG. -/
theorem exactLeftBiCG_companion_residual_eq {d n : ℕ} (a μ : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (hμ : μ ≠ 0) (hK : IsUnit (companionK P))
    (bTilde uTilde r : Fin d × Fin n → ℝ) (ζ : ℝ)
    (hres : (companionK P)⁻¹ *ᵥ bTilde +
        ((-(1 / μ)) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ) + leftSeedOp a P) *ᵥ
          uTilde = (1 / ζ) • r) :
    (companionK P)⁻¹ *ᵥ bTilde -
        ((companionK P)⁻¹ * (companionK P - μ • companionM a P)) *ᵥ ((1 / μ) • uTilde) =
      (1 / ζ) • r := by
  have hmat : (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ) - μ • leftSeedOp a P =
      (-μ) • ((-(1 / μ)) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ) + leftSeedOp a P) := by
    rw [smul_add, smul_smul, show (-μ) * -(1 / μ) = 1 by field_simp [hμ], one_smul, sub_eq_add_neg,
      neg_smul]
  rw [leftPrecond_mul_eq a P μ hK, ← leftSeedOp_def a P, hmat, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, show (-μ) * (1 / μ) = -1 by field_simp [hμ], neg_one_smul,
    sub_neg_eq_add, hres]
/-- Exact solution recovery from `exactLeftBiCGPostProcess` when `r = 0` and `2 ≤ d`. -/
theorem exactLeftBiCGPostProcess_eq_of_residual_eq_zero {d n : ℕ} (hd : 2 ≤ d) (a μ : ℝ)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) (hμ : μ ≠ 0) (hK : IsUnit (companionK P))
    (b : Fin n → ℝ) (uTilde : Fin d × Fin n → ℝ) (ζ : ℝ)
    (hres : (companionK P)⁻¹ *ᵥ companionRhs b +
        ((-(1 / μ)) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ) + leftSeedOp a P) *ᵥ
          uTilde = (1 / ζ) • (0 : Fin d × Fin n → ℝ)) :
    chebMatrixPoly a P μ *ᵥ exactLeftBiCGPostProcess (by omega) μ uTilde = b := by
  have hcomp := exactLeftBiCG_companion_residual_eq a μ P hμ hK (companionRhs b) uTilde 0 ζ hres
  rw [smul_zero, sub_eq_zero, leftPrecond_mul_eq a P μ hK] at hcomp
  obtain ⟨x, _, hsol⟩ := (companionPencil_mulVec_eq_companionRhs_iff hd a P μ _ b).mp
    ((leftPrecond_mulVec_iff a P μ hK ((1 / μ) • uTilde) b).mpr hcomp.symm)
  rwa [show exactLeftBiCGPostProcess (by omega) μ uTilde = x from by
    ext r; change ((1 / μ) • uTilde) (⟨0, by omega⟩, r) = x r
    rw [hsol, companionSol_apply, chebyshevTau_zero, one_mul]]
/-- Adjoint right-preconditioned operator identity for the transposed shifted system. -/
theorem adjointRightPrecond_mul_eq {K : Type*} [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) {μ σ : K} (hμσ : μ ≠ σ)
    (hσ : IsUnit (companionK P - σ • companionM a P)) :
    (-μ + σ) • ((1 / (-μ + σ)) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) +
        (companionK P - σ • companionM a P)⁻¹ᵀ * (companionM a P)ᵀ) =
      (companionK P - σ • companionM a P)⁻¹ᵀ * (companionK P - μ • companionM a P)ᵀ := by
  simpa [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_one] using congr_arg Matrix.transpose (rightPrecond_scaled_eq a P hμσ hσ)
/-- Equivalence of the adjoint shifted system:
$(-\mu + \sigma)\bigl(\frac{1}{-\mu + \sigma} I + (K - \sigma M)^{-\top} M^{\top}\bigr) \tilde{w}
= \tilde{c}$ if and only if $(K - \mu M)^{\top} \tilde{w} = (K - \sigma M)^{\top} \tilde{c}$. -/
theorem adjointRightPrecond_mulVec_iff {K : Type*} [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) {μ σ : K} (hμσ : μ ≠ σ)
    (hσ : IsUnit (companionK P - σ • companionM a P)) (wTilde cTilde : Fin d × Fin n → K) :
    ((-μ + σ) • ((1 / (-μ + σ)) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) +
        (companionK P - σ • companionM a P)⁻¹ᵀ * (companionM a P)ᵀ)) *ᵥ wTilde = cTilde ↔
      (companionK P - μ • companionM a P)ᵀ *ᵥ wTilde =
        (companionK P - σ • companionM a P)ᵀ *ᵥ cTilde := by
  classical
  have hdet : IsUnit ((companionK P - σ • companionM a P)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hσ
  rw [adjointRightPrecond_mul_eq a P hμσ hσ, Matrix.transpose_nonsing_inv, ← Matrix.mulVec_mulVec]
  exact ⟨fun h ↦ by
    have hm := congr_arg ((companionK P - σ • companionM a P)ᵀ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at hm, fun h ↦ by
    have hm := congr_arg (((companionK P - σ • companionM a P)ᵀ)⁻¹ *ᵥ ·) h
    conv_rhs at hm => rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    exact hm⟩

end Algorithm1

/-! ### 6. Concrete Non-Degenerate Witness (`d = 3`, `n = 2`, `ℝ`) -/

section NonDegenerateWitness

private def exP (ℓ : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ := match ℓ.1 with
  | 0 => Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 else 1) else (if j = 0 then 0 else 3)
  | 1 => Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 else 2)
  | 2 => Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 2)
  | _ => Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 2 else 1)
private def exB : Fin 2 → ℝ := fun r ↦ if r.1 = 0 then 1 else 0
private def exVec (a00 a01 a10 a11 a20 a21 : ℝ) : Fin 3 × Fin 2 → ℝ := fun ⟨i, r⟩ ↦
  if i.1 = 0 then (if r.1 = 0 then a00 else a01)
  else if i.1 = 1 then (if r.1 = 0 then a10 else a11) else (if r.1 = 0 then a20 else a21)
private lemma exSum6 (f : Fin 3 × Fin 2 → ℝ) :
    ∑ q : Fin 3 × Fin 2, f q =
      f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) + f (2, 0) + f (2, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]; ring

private lemma exTau_zero (ℓ : ℕ) (hℓ : ℓ ≤ 3) :
    chebyshevTau (1 : ℝ) ℓ 0 = match ℓ with | 0 => 1 | 1 => 0 | 2 => -1 | _ => 0 := by
  rcases ℓ with _ | _ | _ | _ | k <;> [simp; simp;
    (change chebyshevTau (1 : ℝ) 2 0 = -1; rw [chebyshevTau_two]; norm_num);
    (change chebyshevTau (1 : ℝ) 3 0 = 0
     rw [chebyshevTau_succ_succ, chebyshevTau_two, chebyshevTau_one]; norm_num); omega]
private lemma exTau_half (ℓ : ℕ) (hℓ : ℓ ≤ 3) : chebyshevTau (1 : ℝ) ℓ (-1 / 2) =
    match ℓ with | 0 => 1 | 1 => -1 / 2 | 2 => -1 / 2 | _ => 1 := by
  rcases ℓ with _ | _ | _ | _ | k <;> [simp; simp;
    (change chebyshevTau (1 : ℝ) 2 (-1 / 2) = -1 / 2; rw [chebyshevTau_two]; norm_num);
    (change chebyshevTau (1 : ℝ) 3 (-1 / 2) = 1
     rw [chebyshevTau_succ_succ, chebyshevTau_two, chebyshevTau_one]; norm_num); omega]
private lemma exDet_zero : (chebMatrixPoly 1 exP 0).det = 1 := by
  rw [Matrix.det_fin_two, chebMatrixPoly_apply, chebMatrixPoly_apply, chebMatrixPoly_apply,
    chebMatrixPoly_apply, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.sum_univ_four]; simp only [exP, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, exTau_zero 0 (by omega), exTau_zero 1 (by omega),
    exTau_zero 2 (by omega), exTau_zero 3 (by omega)]; norm_num
private lemma exDet_half : (chebMatrixPoly 1 exP (-1 / 2)).det = 9 / 2 := by
  rw [Matrix.det_fin_two, chebMatrixPoly_apply, chebMatrixPoly_apply, chebMatrixPoly_apply,
    chebMatrixPoly_apply, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.sum_univ_four]; simp only [exP, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, exTau_half 0 (by omega), exTau_half 1 (by omega),
    exTau_half 2 (by omega), exTau_half 3 (by omega)]; norm_num

private noncomputable def exBTilde := companionRhs (d := 3) exB
private def exCTilde := exVec 0 0 1 0 1 0
private def exX0 := exVec 1 1 0 0 (-1) (-1)
private def exVHat10 := exVec 1 1 0 0 2 6
private def exY0 := exVec 2 0 (-6) (-2) 2 0
private noncomputable def exR1 := exVec (-1 / 2) (-1 / 2) 0 0 0 (-3)
private def exS1 := exVec (-1) 0 4 1 0 0
private def exV1 := exVec 1 1 0 0 0 6
private def exW1 := exVec 1 0 (-4) (-1) 0 0
private noncomputable def exVStar2 := exVec (-1 / 2) (-1 / 2) 0 0 (1 / 2) (-3)
private noncomputable def exWStar2 := exVec (-1) 0 (9 / 2) 1 (1 / 2) 0
private noncomputable def exX1 := exVec (1 / 2) (-5 / 2) (-1 / 2) (-1 / 2) (-1 / 2) (5 / 2)
private noncomputable def exVHat11 := exVec (1 / 2) (-5 / 2) (-1) (-1) 1 (-3)
private noncomputable def exV : Matrix (Fin 3 × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p c ↦ if c = 0 then exBTilde p else exV1 p
private def exW : Matrix (Fin 3 × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p c ↦ if c = 0 then exCTilde p else exW1 p
private lemma exBTilde_eq : exBTilde = exVec 0 0 0 0 1 0 := by
  ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;> simp [exBTilde, exVec, exB]
private lemma exK_unit : IsUnit (companionK exP) := by
  have hP0 : IsUnit (chebMatrixPoly 1 exP 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, exDet_zero]; norm_num
  simpa using (isUnit_companionPencil_iff_isUnit_chebMatrixPoly (by omega) 1 exP 0).mpr hP0
private lemma exMhalf_unit : IsUnit (companionK exP - (-1 / 2 : ℝ) • companionM 1 exP) := by
  have hPhalf : IsUnit (chebMatrixPoly 1 exP (-1 / 2)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, exDet_half]; norm_num
  exact (isUnit_companionPencil_iff_isUnit_chebMatrixPoly (by omega) 1 exP (-1 / 2)).mpr hPhalf

private lemma exSeed_of_mulVec (x : Fin 3 × Fin 2 → ℝ) {rhs out : Fin 3 × Fin 2 → ℝ}
    (hx : companionK exP *ᵥ x = rhs) (hm : companionM 1 exP *ᵥ x = out) :
    rightSeedOp 1 exP 0 *ᵥ rhs = out := by
  have hdet : IsUnit (companionK exP).det := (Matrix.isUnit_iff_isUnit_det _).mp exK_unit
  rw [rightSeedOp_def, zero_smul, sub_zero, ← Matrix.mulVec_mulVec,
    show (companionK exP)⁻¹ *ᵥ rhs = x from by
      rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec], hm]

private lemma exSeed_b : rightSeedOp 1 exP 0 *ᵥ exBTilde = exVHat10 :=
  exSeed_of_mulVec exX0
    (by rw [exBTilde_eq]; ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, exSum6, exP, exVec, exX0] <;> norm_num)
    (by ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, exSum6, exP, exVec, exX0, exVHat10]; norm_num)

private lemma exSeed_tc : (rightSeedOp 1 exP 0)ᵀ *ᵥ exCTilde = exY0 := by
  have hKTdet : IsUnit (companionK exP)ᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp exK_unit
  have hKTy0 : (companionK exP)ᵀ *ᵥ exY0 = exVec 0 0 2 0 (-2) 0 := by
    ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, exSum6, exP, exVec, exY0] <;> norm_num
  rw [rightSeedOp_def, zero_smul, sub_zero, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    ← Matrix.mulVec_mulVec, show (companionM 1 exP)ᵀ *ᵥ exCTilde = exVec 0 0 2 0 (-2) 0 from by
      ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
        simp [Matrix.mulVec, dotProduct, exSum6, exP, exVec, exCTilde],
    show (companionK exP)ᵀ⁻¹ *ᵥ exVec 0 0 2 0 (-2) 0 = exY0 from by
      rw [← hKTy0, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKTdet, Matrix.one_mulVec]]

private lemma exSeed_v2 : rightSeedOp 1 exP 0 *ᵥ exVStar2 = exVHat11 :=
  exSeed_of_mulVec exX1
    (by ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, exSum6, exP, exVec, exX1, exVStar2] <;> norm_num)
    (by ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, exSum6, exP, exVec, exX1, exVHat11] <;> norm_num)

private lemma exWV_eq_one : exWᵀ * exV = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Function.swap, exSum6, exV, exW, exBTilde_eq, exVec, exCTilde,
      exV1, exW1]

private lemma exDual : IsDualBiLanczosDecomp (rightSeedOp 1 exP 0) exV exW ![2] ![1] ![2] := by
  refine ⟨exWV_eq_one, ?_, ?_⟩
  · ext p c; obtain rfl : c = 0 := Fin.eq_zero c
    rw [show (rightSeedOp 1 exP 0 * exV.firstCols) p 0 = (rightSeedOp 1 exP 0 *ᵥ exBTilde) p by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, exV, Matrix.firstCols_apply],
      exSeed_b, show (exV * biLanczosUnderT (R := ℝ) ![2] ![1] ![2]) p 0 = 2 * exBTilde p + exV1 p
        from by rw [Matrix.mul_apply, Fin.sum_univ_two, show biLanczosUnderT (R := ℝ) ![2] ![1] ![2]
          0 0 = 2 from by rw [biLanczosUnderT_def]; simpa using
            Matrix.rectTridiagonal_apply_castSucc (R := ℝ) ![2] ![1] ![2] 0,
          show biLanczosUnderT (R := ℝ) ![2] ![1] ![2] 1 0 = 1 from by
            rw [biLanczosUnderT_def]; simpa using
              Matrix.rectTridiagonal_apply_succ (R := ℝ) ![2] ![1] ![2] 0]; simp [exV]; ring,
      exBTilde_eq]
    rcases p with ⟨i, r⟩; fin_cases i <;> fin_cases r <;> simp [exVec, exVHat10, exV1]
  · ext p c; obtain rfl : c = 0 := Fin.eq_zero c
    rw [show ((rightSeedOp 1 exP 0)ᵀ * exW.firstCols) p 0 = ((rightSeedOp 1 exP 0)ᵀ *ᵥ exCTilde) p
        from by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, exW, Matrix.firstCols_apply],
      exSeed_tc, show (exW * biLanczosBarTT (R := ℝ) ![2] ![1] ![2]) p 0 =
        2 * exCTilde p + 2 * exW1 p from by
        rw [Matrix.mul_apply, Fin.sum_univ_two, show biLanczosBarTT (R := ℝ) ![2] ![1] ![2] 0 0 = 2
          from by rw [biLanczosBarTT_def]; simpa using
            Matrix.rectTridiagonal_apply_castSucc (R := ℝ) ![2] ![2] ![1] 0,
          show biLanczosBarTT (R := ℝ) ![2] ![1] ![2] 1 0 = 2 from by
            rw [biLanczosBarTT_def]; simpa using
              Matrix.rectTridiagonal_apply_succ (R := ℝ) ![2] ![2] ![1] 0]; simp [exW]; ring]
    rcases p with ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [exVec, exY0, exCTilde, exW1]; norm_num

private noncomputable def exSt0 := exactBiCGInit exBTilde exCTilde 1
private noncomputable def exSt1 := exactBiCGStep 1 0 exP (fun _ ↦ -1 / 2) exSt0
private noncomputable def exSt2 := exactBiCGStep 1 0 exP (fun _ ↦ -1 / 2) exSt1
private lemma exRho0 : exactBiCGRho exSt0.seed = 1 := by
  simp [exSt0, exactBiCGInit, exactBiCGSeedInit, exactBiCGRho, dotProduct, exSum6, exBTilde_eq,
    exVec, exCTilde]
private lemma exDot0 : dotProduct exCTilde exVHat10 = 2 := by
  simp [dotProduct, exSum6, exVec, exCTilde, exVHat10]
private lemma exSt1_seed :
    exSt1.seed = ⟨exR1, exS1, exBTilde, exCTilde, (1 / 2 : ℝ) • exBTilde, 1, 1 / 2⟩ := by
  change exactBiCGSeedStep 1 0 exP exSt0.seed = _; dsimp [exactBiCGSeedStep]
  rw [show exactBiCGVStarNext exSt0.seed = exBTilde from by
      ext p; simp [exactBiCGVStarNext, exSt0, exactBiCGInit, exactBiCGSeedInit],
    show exactBiCGWStarNext exSt0.seed = exCTilde from by
      ext p; simp [exactBiCGWStarNext, exSt0, exactBiCGInit, exactBiCGSeedInit],
    show companionM 1 exP *ᵥ ((companionK exP - (0 : ℝ) • companionM 1 exP)⁻¹ *ᵥ exBTilde) =
      exVHat10 from by simpa [rightSeedOp_def] using exSeed_b,
    show (companionK exP - (0 : ℝ) • companionM 1 exP)⁻¹ᵀ *ᵥ ((companionM 1 exP)ᵀ *ᵥ exCTilde) =
      exY0 from by simpa [rightSeedOp_def, Matrix.transpose_mul] using exSeed_tc,
    show exactBiCGRho exSt0.seed / dotProduct exCTilde exVHat10 = 1 / 2 from by rw [exRho0, exDot0],
    exRho0]
  congr 1
  · ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [exSt0, exactBiCGInit, exactBiCGSeedInit, exBTilde_eq, exVec, exVHat10, exR1] <;>
      norm_num
  · ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [exSt0, exactBiCGInit, exactBiCGSeedInit, exVec, exCTilde, exY0, exS1]; norm_num
  · ext p; simp [exSt0, exactBiCGInit, exactBiCGSeedInit]
private lemma exSt1_sh : exSt1.shifts 0 = ⟨1, 2, exBTilde, (-1 / 4 : ℝ) • exBTilde⟩ := by
  change exactBiCGShiftStep (-1 / (-(-1 / 2 : ℝ) + 0)) exSt1.seed.alphaPrev
    (exactBiCGBeta exSt0.seed) exSt0.seed.alphaPrev exSt0.seed.r (exSt0.shifts 0) = _
  rw [exSt1_seed, exactBiCGBeta, exRho0]
  simp [exactBiCGShiftStep, exSt0, exactBiCGInit, exactBiCGSeedInit, exactBiCGShiftInit,
    shiftAlpha, shiftBeta]; norm_num
private lemma exRho1 : exactBiCGRho exSt1.seed = 1 / 2 := by
  rw [exSt1_seed]; simp [exactBiCGRho, dotProduct, exSum6, exVec, exR1, exS1]; norm_num
private lemma exBeta1 : exactBiCGBeta exSt1.seed = -1 / 2 := by
  rw [exactBiCGBeta, exRho1, exSt1_seed]; norm_num
private lemma exVStar2_eq : exactBiCGVStarNext exSt1.seed = exVStar2 := by
  rw [exactBiCGVStarNext, exBeta1, exSt1_seed]; ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
    simp [exBTilde_eq, exVec, exR1, exVStar2]; norm_num
private lemma exAlpha_st1 : exactBiCGAlpha (rightSeedOp 1 exP 0) exSt1.seed = -1 / 11 := by
  have hw2 : exactBiCGWStarNext exSt1.seed = exWStar2 := by
    rw [exactBiCGWStarNext, exBeta1, exSt1_seed]; ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [exVec, exS1, exCTilde, exWStar2] <;> norm_num
  rw [exactBiCGAlpha, exRho1, exVStar2_eq, hw2, exSeed_v2,
    show dotProduct exWStar2 exVHat11 = -11 / 2 from by
      simp [dotProduct, exSum6, exVec, exWStar2, exVHat11]; norm_num]; norm_num
private lemma exSt2_alpha : exSt2.seed.alphaPrev = -1 / 11 := by
  change (exactBiCGSeedStep 1 0 exP exSt1.seed).alphaPrev = -1 / 11
  rw [exactBiCGSeedStep_eq_with]; exact exAlpha_st1
private lemma exSt2_r : exSt2.seed.r = exR1 - (-1 / 11 : ℝ) • exVHat11 := by
  change (exactBiCGSeedStep 1 0 exP exSt1.seed).r = _; rw [exactBiCGSeedStep_eq_with]
  change exSt1.seed.r - exactBiCGAlpha (rightSeedOp 1 exP 0) exSt1.seed •
    (rightSeedOp 1 exP 0 *ᵥ exactBiCGVStarNext exSt1.seed) = _
  rw [show exSt1.seed.r = exR1 from by rw [exSt1_seed], exVStar2_eq, exSeed_v2, exAlpha_st1]
private lemma exSt2_zeta : (exSt2.shifts 0).zetaCurr = 17 / 11 := by
  change (exactBiCGShiftStep (-1 / (-(-1 / 2 : ℝ) + 0)) exSt2.seed.alphaPrev
    (exactBiCGBeta exSt1.seed) exSt1.seed.alphaPrev exSt1.seed.r (exSt1.shifts 0)).zetaCurr = _
  rw [exSt2_alpha, exBeta1, show exSt1.seed.alphaPrev = 1 / 2 from by rw [exSt1_seed], exSt1_sh]
  norm_num [exactBiCGShiftStep]
private lemma exShiftInv_step {st : ExactBiCGSeedState (Fin 3 × Fin 2)}
    {sh : ExactBiCGShiftState (Fin 3 × Fin 2)}
    (hinv : ExactShiftInvariant (rightSeedOp 1 exP 0) exBTilde (-2) st sh)
    (hαP : st.alphaPrev ≠ 0) (hα : exactBiCGAlpha (rightSeedOp 1 exP 0) st ≠ 0)
    (hζC : sh.zetaCurr ≠ 0)
    (hζN : (1 - exactBiCGAlpha (rightSeedOp 1 exP 0) st * (-2) -
      exactBiCGBeta st * exactBiCGAlpha (rightSeedOp 1 exP 0) st / st.alphaPrev) * sh.zetaCurr +
      (exactBiCGBeta st * exactBiCGAlpha (rightSeedOp 1 exP 0) st / st.alphaPrev) *
        sh.zetaPrev ≠ 0) :
    ExactShiftInvariant (rightSeedOp 1 exP 0) exBTilde (-1 / (-(-1 / 2 : ℝ) + 0))
      (exactBiCGSeedStep 1 0 exP st)
      (exactBiCGShiftStep (-1 / (-(-1 / 2 : ℝ) + 0)) (exactBiCGSeedStep 1 0 exP st).alphaPrev
        (exactBiCGBeta st) st.alphaPrev st.r sh) := by
  have hω : (-1 / (-(-1 / 2 : ℝ) + 0) : ℝ) = -2 := by norm_num
  have h := exactShiftInvariant_step (rightSeedOp 1 exP 0) (rightSeedOp 1 exP 0)ᵀ exBTilde (-2)
    st sh hinv hαP hα hζC hζN
  rw [hω, exactBiCGSeedStep_eq_with,
    show (exactBiCGSeedStepWith (rightSeedOp 1 exP 0) (rightSeedOp 1 exP 0)ᵀ st).alphaPrev =
      exactBiCGAlpha (rightSeedOp 1 exP 0) st from rfl]; exact h
private lemma exInv1 : ExactShiftInvariant (rightSeedOp 1 exP 0) exBTilde
    (-1 / (-(-1 / 2 : ℝ) + 0)) exSt1.seed (exSt1.shifts 0) := by
  have hα0 : exactBiCGAlpha (rightSeedOp 1 exP 0) exSt0.seed = 1 / 2 := by
    rw [exactBiCGAlpha, exRho0, show exactBiCGVStarNext exSt0.seed = exBTilde from by
      ext p; simp [exactBiCGVStarNext, exSt0, exactBiCGInit, exactBiCGSeedInit],
      show exactBiCGWStarNext exSt0.seed = exCTilde from by
      ext p; simp [exactBiCGWStarNext, exSt0, exactBiCGInit, exactBiCGSeedInit], exSeed_b, exDot0]
  exact exShiftInv_step (exactShiftInvariant_init _ exBTilde exCTilde (-2))
    (by simp [exSt0, exactBiCGInit, exactBiCGSeedInit]) (by rw [hα0]; norm_num)
    (by simp [exSt0, exactBiCGInit, exactBiCGShiftInit])
    (by rw [hα0, exactBiCGBeta, exRho0]; simp [exSt0, exactBiCGInit, exactBiCGSeedInit,
      exactBiCGShiftInit])
private lemma exInv2 : ExactShiftInvariant (rightSeedOp 1 exP 0) exBTilde
    (-1 / (-(-1 / 2 : ℝ) + 0)) exSt2.seed (exSt2.shifts 0) :=
  exShiftInv_step (by rw [← show (-1 / (-(-1 / 2 : ℝ) + 0) : ℝ) = -2 by norm_num]; exact exInv1)
    (by rw [exSt1_seed]; norm_num) (by rw [exAlpha_st1]; norm_num) (by rw [exSt1_sh]; norm_num)
    (by rw [exAlpha_st1, exBeta1, show exSt1.seed.alphaPrev = 1 / 2 from by rw [exSt1_seed],
      exSt1_sh]; norm_num)
private lemma exPost_witness : ∃ uExact : Fin 3 × Fin 2 → ℝ,
    chebMatrixPoly 1 exP (-1 / 2) *ᵥ exactBiCGPostProcess (by omega) 1 0 (-1 / 2) exP uExact =
      exB := by
  have hKdet : IsUnit (companionK exP).det := (Matrix.isUnit_iff_isUnit_det _).mp exK_unit
  let xEx : Fin 2 → ℝ := fun r ↦ if r.1 = 0 then 4 / 9 else -2 / 9
  let uEx : Fin 3 × Fin 2 → ℝ :=
    (-1 / 2 : ℝ) • (companionK exP *ᵥ companionSol (d := 3) 1 (-1 / 2) xEx)
  refine ⟨uEx, exactBiCGPostProcess_eq_of_residual_eq_zero (by omega) 1 0 (-1 / 2) exP
    (by norm_num) (by simpa using exK_unit) exB uEx 1 ?_⟩
  have hcomp := companionPencil_mulVec_companionSol (by omega) 1 exP (-1 / 2) xEx
  rw [show chebMatrixPoly 1 exP (-1 / 2) *ᵥ xEx = exB from by
    ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, chebMatrixPoly_apply,
      Fin.sum_univ_four, exTau_half 0 (by omega), exTau_half 1 (by omega), exTau_half 2 (by omega),
      exTau_half 3 (by omega), exP, xEx, exB] <;> norm_num] at hcomp
  rw [rightShiftedOp_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, rightSeedOp_def,
    zero_smul, sub_zero, show (companionM 1 exP * (companionK exP)⁻¹) *ᵥ uEx =
      (-1 / 2 : ℝ) • (companionM 1 exP *ᵥ companionSol (d := 3) 1 (-1 / 2) xEx) from by
        dsimp [uEx]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hKdet, Matrix.mul_one],
    show (1 / (-(-1 / 2 : ℝ) + 0) : ℝ) • uEx =
      -(companionK exP *ᵥ companionSol (d := 3) 1 (-1 / 2) xEx) from by
        dsimp [uEx]; rw [smul_smul]; norm_num, smul_zero,
    show companionRhs (d := 3) exB + (-(companionK exP *ᵥ companionSol (d := 3) 1 (-1 / 2) xEx) +
      (-1 / 2 : ℝ) • (companionM 1 exP *ᵥ companionSol (d := 3) 1 (-1 / 2) xEx)) =
      companionRhs (d := 3) exB - (companionK exP - (-1 / 2 : ℝ) • companionM 1 exP) *ᵥ
        companionSol (d := 3) 1 (-1 / 2) xEx from by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec]; abel, hcomp, sub_self]

/-- Intended-domain non-degenerate witness (`d = 3`, `n = 2`, `a = 1`, `σ = 0`, `μ = -1 / 2`)
instantiating pencil invertibility, Krylov shift invariance, dual bi-Lanczos relations,
rank-1 residual intersection, two steps of shifted BiCG with `ExactShiftInvariant` and
post-processed solution recovery, and the negated-sign residual counterexample. -/
theorem exists_nondegenerate_exactChebyshevBiCG_witness :
    ∃ (a σ μ : ℝ) (P : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
      (cTilde : Fin 3 × Fin 2 → ℝ) (V W : Matrix (Fin 3 × Fin 2) (Fin 2) ℝ)
      (α β γ : Fin 1 → ℝ), 0 < a ∧ μ ≠ σ ∧ μ ≠ 0 ∧ P (Fin.last 3) ≠ 0 ∧
      IsUnit (chebMatrixPoly a P μ) ∧ IsUnit (companionK P - σ • companionM a P) ∧
      IsUnit (companionK P - μ • companionM a P) ∧
      Module.End.krylovSubspace (rightShiftedOp a P μ σ).mulVecLin (companionRhs b) 2 =
        Module.End.krylovSubspace (rightSeedOp a P σ).mulVecLin (companionRhs b) 2 ∧
      IsDualBiLanczosDecomp (rightSeedOp a P σ) V W α β γ ∧
      (rightSeedOp a P σ).IsBiLanczosDecomp V W (biLanczosUnderT α β γ) ∧
      (V.firstCols + (-μ + σ) • (rightSeedOp a P σ * V.firstCols) =
          V * (extendIdentity ℝ 1 + (-μ + σ) • biLanczosUnderT α β γ) ∧
        W.firstCols + (-μ + σ) • ((rightSeedOp a P σ)ᵀ * W.firstCols) =
          W * (extendIdentity ℝ 1 + (-μ + σ) • biLanczosBarTT α β γ)) ∧
      Module.finrank ℝ ↥(Submodule.span ℝ (Set.range (fun c r ↦ V r c)) ⊓
        dotOrthogonal (Submodule.span ℝ (Set.range (fun c r ↦ W.firstCols r c)))) = 1 ∧
      (let st0 := exactBiCGInit (companionRhs (d := 3) b) cTilde 1
       let st1 := exactBiCGStep a σ P (fun _ ↦ μ) st0
       let st2 := exactBiCGStep a σ P (fun _ ↦ μ) st1
       let rTilde1 := (1 / (st1.shifts 0).zetaCurr) • st1.seed.r
       let rTilde2 := (1 / (st2.shifts 0).zetaCurr) • st2.seed.r
       st1.seed.alphaPrev = 1 / 2 ∧ (st1.shifts 0).zetaCurr = 2 ∧
       st2.seed.alphaPrev = -1 / 11 ∧ (st2.shifts 0).zetaCurr = 17 / 11 ∧
       st1.seed.r = (st1.shifts 0).zetaCurr • rTilde1 ∧
       ExactShiftInvariant (rightSeedOp a P σ) (companionRhs b) (-1 / (-μ + σ))
         st1.seed (st1.shifts 0) ∧
       ExactShiftInvariant (rightSeedOp a P σ) (companionRhs b) (-1 / (-μ + σ))
         st2.seed (st2.shifts 0) ∧
       (∃ uExact : Fin 3 × Fin 2 → ℝ,
         chebMatrixPoly a P μ *ᵥ exactBiCGPostProcess (by omega) a σ μ P uExact = b) ∧
       rTilde2 ≠ (-(shiftAlpha st2.seed.alphaPrev (st1.shifts 0).zetaCurr
         (st2.shifts 0).zetaCurr)) • (((1 / (-μ + σ)) • (1 : Matrix _ _ ℝ) +
           rightSeedOp a P σ) *ᵥ rTilde1) +
         (shiftBeta (exactBiCGBeta st1.seed) (st1.shifts 0).zetaPrev (st1.shifts 0).zetaCurr *
           shiftAlpha st2.seed.alphaPrev (st1.shifts 0).zetaCurr (st2.shifts 0).zetaCurr /
           shiftAlpha st1.seed.alphaPrev (st0.shifts 0).zetaCurr (st1.shifts 0).zetaCurr) •
           companionRhs b +
         (1 - shiftBeta (exactBiCGBeta st1.seed) (st1.shifts 0).zetaPrev (st1.shifts 0).zetaCurr *
           shiftAlpha st2.seed.alphaPrev (st1.shifts 0).zetaCurr (st2.shifts 0).zetaCurr /
           shiftAlpha st1.seed.alphaPrev (st0.shifts 0).zetaCurr (st1.shifts 0).zetaCurr) •
           rTilde1) := by
  have hPhalf : IsUnit (chebMatrixPoly 1 exP (-1 / 2)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, exDet_half]; norm_num
  refine ⟨1, 0, -1 / 2, exP, exB, exCTilde, exV, exW, ![2], ![1], ![2], by norm_num,
    by norm_num, by norm_num,
    (fun h0 ↦ by have := congr_fun (congr_fun h0 0) 0; simp [exP] at this),
    hPhalf, (by simpa using exK_unit), exMhalf_unit,
    krylovSubspace_rightShiftedOp_eq 1 exP (-1 / 2) 0 _ 2, exDual, exDual.isBiLanczosDecomp,
    (biLanczos_rightPrecond_shifted_iff 1 exP (by norm_num) exV exW ![2] ![1] ![2]).mp
      ⟨exDual.2.1, exDual.2.2⟩,
    finrank_inter_dotOrthogonal_eq_one_of_biorthogonal exV exW exWV_eq_one, ?_⟩
  dsimp only
  rw [show exactBiCGInit (companionRhs (d := 3) exB) exCTilde 1 = exSt0 from rfl,
    show exactBiCGStep 1 0 exP (fun _ ↦ -1 / 2) exSt0 = exSt1 from rfl,
    show exactBiCGStep 1 0 exP (fun _ ↦ -1 / 2) exSt1 = exSt2 from rfl]
  have hα1 : exSt1.seed.alphaPrev = 1 / 2 := by rw [exSt1_seed]
  have hζ1 : (exSt1.shifts 0).zetaCurr = 2 := by rw [exSt1_sh]
  refine ⟨hα1, hζ1, exSt2_alpha, exSt2_zeta, (by rw [hζ1]; ext p; simp), exInv1, exInv2,
    exPost_witness, ?_⟩
  have hr1_eq : exSt1.seed.r = exR1 := by rw [exSt1_seed]
  have hr1_split : exSt1.seed.r = exVStar2 - (1 / 2 : ℝ) • exBTilde := by
    rw [hr1_eq]; ext ⟨i, r⟩
    fin_cases i <;> fin_cases r <;> simp [exBTilde_eq, exVec, exR1, exVStar2]
  have hstar : exSt2.seed.r = (-(-1 / 11 : ℝ)) • (rightSeedOp 1 exP 0 *ᵥ exSt1.seed.r) +
      ((-1 / 2 : ℝ) * (-1 / 11 : ℝ) / (1 / 2 : ℝ)) • exBTilde +
      (1 - (-1 / 2 : ℝ) * (-1 / 11 : ℝ) / (1 / 2 : ℝ)) • exSt1.seed.r :=
    seedResidual_threeTerm (rightSeedOp 1 exP 0) exBTilde exSt1.seed.r exSt2.seed.r exBTilde
      exVStar2 (by norm_num) (by rw [hr1_split]; ext p; simp; ring)
      (by rw [exSt1_seed, exSeed_b]; ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
        simp [exBTilde_eq, exVec, exVHat10, exR1] <;> norm_num)
      (by rw [exSt2_r, hr1_eq, exSeed_v2])
  have hAv : ((1 / (-(-1 / 2 : ℝ) + 0) : ℝ) •
      (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) + rightSeedOp 1 exP 0) *ᵥ
      ((1 / (exSt1.shifts 0).zetaCurr) • exSt1.seed.r) ≠ 0 := by
    intro hz; have hrow := congr_fun hz (⟨1, by omega⟩, 0)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hr1_split,
      Matrix.mulVec_sub, Matrix.mulVec_smul, exSeed_v2, exSeed_b, hζ1] at hrow
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, exBTilde_eq,
      exVec, exVStar2, exVHat11, exVHat10] at hrow; norm_num at hrow
  have hbad := shiftedResidual_printed_sign_ne (rightSeedOp 1 exP 0) (1 / (-(-1 / 2 : ℝ) + 0))
    exBTilde exSt1.seed.r exSt2.seed.r exBTilde
    ((1 / (exSt1.shifts 0).zetaCurr) • exSt1.seed.r)
    ((1 / (exSt2.shifts 0).zetaCurr) • exSt2.seed.r)
    (αPrev := 1 / 2) (αCurr := -1 / 11) (βCurr := -1 / 2) (ζPrev := 1) (ζCurr := 2)
    (ζNext := 17 / 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp) (by rw [hζ1]; ext p; simp)
    (by rw [exSt2_zeta]; ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring) hstar hAv
  rw [exSt2_alpha, exBeta1, hα1, exSt1_sh, exSt2_zeta, show (exSt0.shifts 0).zetaCurr = 1 from rfl]
  rw [exSt1_sh, exSt2_zeta] at hbad; exact hbad

end NonDegenerateWitness

end Papers.arxiv_2212_04295
