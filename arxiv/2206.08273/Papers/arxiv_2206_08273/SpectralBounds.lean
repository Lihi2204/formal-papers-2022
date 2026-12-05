module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxi Li, Ruilin Ye, Xuanqiang Zhao, and
   Xin Wang, "Concentration of Data Encoding in Parameterized Quantum Circuits",
   arXiv:2206.08273 (v1), https://arxiv.org/abs/2206.08273, Advances in Neural Information
   Processing Systems (NeurIPS), 2022, 35: 19456-19469. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2206_08273.Defs

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Spectral Dominance, Kronecker Contraction, and Quantum Fidelity Bounds

Spectral-norm, singular-value conjugation, Kronecker Loewner dominance, alternating chain
contraction, variational trace-norm, quantum fidelity, Fuchs–van de Graaf, and Petz–Rényi
divergence bounds from *Concentration of Data Encoding in Parameterized Quantum Circuits*
(`arXiv:2206.08273v1`, Supplementary Material Sections B–C), under standard Lean axioms.

## Main declarations

- `isHermitian_posSemidef_sub_iff_eigenvalues_le`, `isHermitian_re_inner_le_of_eigenvalues_le`,
  `isHermitian_re_dotProduct_mulVec_le_of_eigenvalues_le`,
  `isHermitian_dotProduct_mulVec_le_of_eigenvalues_le_real`
- `posSemidef_sub_mul_conjTranspose_of_singularValues_le`, `lem_xQHQx_counterexample`,
  `posSemidef_sub_conj_of_posSemidef`, `isHermitian_conj_eigenvalues_le_of_singularValues_le`,
  `isHermitian_conj_maxEigenvalue_le_of_singularValues_le`
- `posSemidef_piKronecker_sub_piKronecker`, `posSemidef_diagonal_sub_mul_transpose_of_block`,
  `posSemidef_tracelessSubmatrix_gram_le`, `alternatingChain`,
  `posSemidef_alternatingChain_gram_le`, `dotProduct_alternatingChain_gram_le`
- `abs_re_trace_mul_le_traceNorm`, `quantumFidelity`, `quantumFidelity_maxMixedState_eq`,
  `quantumFidelity_maxMixedState_le_one`, `quantumFidelity_maxMixedState_pos`,
  `fuchs_van_de_graaf_maxMixedState`, `one_le_mul_quantumFidelity_maxMixedState`,
  `neg_log2_quantumFidelity_le_petzRenyiD2_maxMixedState`,
  `abs_re_trace_sub_maxMixedState_le_of_petzRenyiD2`, `abs_re_trace_sub_maxMixedState_le_half_eps`

## Source correspondence

- Appendix B, Lemma S2 (lines 901–918), Lemma S3 (lines 923–961), and Eqs. (S57)–(S58)
  (lines 1058–1070) of `arXiv_v1.tex`.
- Appendix C, Eqs. (S66)–(S70) (`arXiv_v1.tex` lines 1124–1139).

## Formalization notes

- **Lemma S3 (`arXiv_v1.tex` lines 923–925)**: Omits `0 ≤ λ`. For `H = -I₂`, `λ = -1`, `Q = 0`,
  `s = 1`, all hypotheses hold while `λ_max(Q H Q†) = 0 > -1` (`lem_xQHQx_counterexample`).
  Repaired with `0 ≤ lam`.
-/

public section

namespace Papers.arxiv_2206_08273

open Matrix
open scoped ComplexOrder InnerProductSpace Kronecker

/-! ### Spectral Dominance and Singular-Value Conjugation -/

section SpectralConjugation

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- A Hermitian matrix `H` satisfies `lam • 1 - H ≥ 0` in the Loewner order iff all eigenvalues
of `H` are at most `lam`. -/
theorem isHermitian_posSemidef_sub_iff_eigenvalues_le
    {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) (lam : ℝ) :
    (lam • (1 : Matrix ι ι 𝕜) - H).PosSemidef ↔ ∀ i, hH.eigenvalues i ≤ lam := by
  let U := (hH.eigenvectorUnitary : Matrix ι ι 𝕜)
  have h1 : (lam • (1 : Matrix ι ι 𝕜)) = U * diagonal (fun _ : ι ↦ (lam : 𝕜)) * star U := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2]
  have hH' := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hH'
  have hspec : (lam • (1 : Matrix ι ι 𝕜) - H) =
      U * diagonal (fun i ↦ ((lam - hH.eigenvalues i : ℝ) : 𝕜)) * star U := by
    conv_lhs => rw [h1, hH']
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    congr 2; ext i; simp [RCLike.ofReal_sub]
  rw [hspec, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  exact forall_congr' fun i ↦ by rw [RCLike.ofReal_nonneg, sub_nonneg]

private lemma re_star_dotProduct_self {κ : Type*} [Fintype κ] (x : κ → 𝕜) :
    RCLike.re (star x ⬝ᵥ x) = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Hermitian Rayleigh-quotient upper bound on `EuclideanSpace 𝕜 ι`. -/
theorem isHermitian_re_inner_le_of_eigenvalues_le
    {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) {lam : ℝ}
    (hlam : ∀ i, hH.eigenvalues i ≤ lam) (x : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 ≤ ‖x‖ ^ 2 * lam := by
  have hnonneg := ((isHermitian_posSemidef_sub_iff_eigenvalues_le hH lam).mpr
    hlam).re_dotProduct_nonneg x.ofLp
  have hdot : star x.ofLp ⬝ᵥ (lam • (1 : Matrix ι ι 𝕜) - H) *ᵥ x.ofLp =
      (lam : 𝕜) * (star x.ofLp ⬝ᵥ x.ofLp) - star x.ofLp ⬝ᵥ H *ᵥ x.ofLp := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      RCLike.real_smul_eq_coe_mul]
  have hnorm : RCLike.re (star x.ofLp ⬝ᵥ x.ofLp) = ‖x‖ ^ 2 := by
    simpa only [WithLp.toLp_ofLp] using re_star_dotProduct_self x.ofLp
  rw [hdot, map_sub, RCLike.re_ofReal_mul, hnorm] at hnonneg
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp]; linarith

/-- Hermitian quadratic-form upper bound in `dotProduct` form over `[RCLike 𝕜]`. -/
theorem isHermitian_re_dotProduct_mulVec_le_of_eigenvalues_le
    {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) {lam : ℝ}
    (hlam : ∀ i, hH.eigenvalues i ≤ lam) (x : ι → 𝕜) :
    RCLike.re (star x ⬝ᵥ H *ᵥ x) ≤ RCLike.re (star x ⬝ᵥ x) * lam := by
  have h := isHermitian_re_inner_le_of_eigenvalues_le hH hlam (WithLp.toLp 2 x)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, ← re_star_dotProduct_self x] at h

/-- Real symmetric quadratic-form upper bound in `dotProduct` form. -/
theorem isHermitian_dotProduct_mulVec_le_of_eigenvalues_le_real
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {lam : ℝ}
    (hlam : ∀ i, hH.eigenvalues i ≤ lam) (x : ι → ℝ) :
    x ⬝ᵥ H *ᵥ x ≤ (x ⬝ᵥ x) * lam := by
  simpa only [RCLike.re_to_real, star_trivial] using
    isHermitian_re_dotProduct_mulVec_le_of_eigenvalues_le hH hlam x

private lemma posSemidef_sub_mul_conjTranspose_of_singularValues_le_fin {k : ℕ}
    {Q : Matrix (Fin k) (Fin k) 𝕜} {s : ℝ}
    (hQ : ∀ i, (Matrix.toEuclideanLin Q).singularValues i ≤ s) :
    ((s ^ 2) • (1 : Matrix (Fin k) (Fin k) 𝕜) - Q * Qᴴ).PosSemidef := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary Q
  let σ : Fin k → ℝ := fun i ↦ (Matrix.toEuclideanLin Q).singularValues i
  let D : Matrix (Fin k) (Fin k) 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  have hQQ : Q * Qᴴ = (U : Matrix (Fin k) (Fin k) 𝕜) *
      diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : 𝕜)) * (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ := by
    calc Q * Qᴴ = ((↑U * D * ↑V) * (↑U * D * ↑V)ᴴ) := by rw [← hSVD]
      _ = ↑U * D * (↑V * star (V : Matrix (Fin k) (Fin k) 𝕜)) * Dᴴ * (↑U)ᴴ := by
          simp only [Matrix.conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
      _ = ↑U * diagonal (fun i ↦ ((σ i ^ 2 : ℝ) : 𝕜)) * (↑U)ᴴ := by
          rw [Unitary.mul_star_self_of_mem V.2, Matrix.mul_one, show Dᴴ = D from by
            rw [diagonal_conjTranspose]; congr 1; ext i; simp,
            Matrix.mul_assoc (U : Matrix (Fin k) (Fin k) 𝕜) D D]
          congr 2; rw [diagonal_mul_diagonal]; congr 1; ext i; push_cast; ring
  have hdiff : (s ^ 2) • (1 : Matrix (Fin k) (Fin k) 𝕜) - Q * Qᴴ =
      (U : Matrix (Fin k) (Fin k) 𝕜) * diagonal (fun i ↦ ((s ^ 2 - σ i ^ 2 : ℝ) : 𝕜)) *
        (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ := by
    rw [show (s ^ 2) • (1 : Matrix (Fin k) (Fin k) 𝕜) = (U : Matrix (Fin k) (Fin k) 𝕜) *
        diagonal (fun _ ↦ ((s ^ 2 : ℝ) : 𝕜)) * (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ from by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, ← star_eq_conjTranspose,
        Unitary.mul_star_self_of_mem U.2],
      hQQ, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    congr 2; ext i; simp [RCLike.ofReal_sub]
  rw [hdiff]; refine PosSemidef.mul_mul_conjTranspose_same ?_ (U : Matrix (Fin k) (Fin k) 𝕜)
  rw [posSemidef_diagonal_iff]; intro i; rw [RCLike.ofReal_nonneg, sub_nonneg]
  exact pow_le_pow_left₀ ((Matrix.toEuclideanLin Q).singularValues_nonneg i) (hQ i) 2

/-- If every singular value of `Q` is at most `s`, then `s ^ 2 • 1 - Q * Qᴴ` is positive
semidefinite. -/
theorem posSemidef_sub_mul_conjTranspose_of_singularValues_le
    {Q : Matrix ι ι 𝕜} {s : ℝ}
    (hQ : ∀ i, (Matrix.toEuclideanLin Q).singularValues i ≤ s) :
    ((s ^ 2) • (1 : Matrix ι ι 𝕜) - Q * Qᴴ).PosSemidef := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Q₀ := Q.submatrix e.symm e.symm
  let W := LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e
  have hcomp : Matrix.toEuclideanLin Q₀ =
      (W : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (Fintype.card ι))) ∘ₗ
        Matrix.toEuclideanLin Q ∘ₗ
        (W.symm : EuclideanSpace 𝕜 (Fin (Fintype.card ι)) →ₗ[𝕜] EuclideanSpace 𝕜 ι) := by
    ext x i
    have hx : (W.symm x).ofLp = fun a ↦ x.ofLp (e a) := by
      rw [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
      ext a; simp [Equiv.piCongrLeft'_apply]
    have hrhs :
        (((W : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (Fintype.card ι))) ∘ₗ
            Matrix.toEuclideanLin Q ∘ₗ
            (W.symm : EuclideanSpace 𝕜 (Fin (Fintype.card ι)) →ₗ[𝕜] EuclideanSpace 𝕜 ι))
          x).ofLp i = (Q *ᵥ (W.symm x).ofLp) (e.symm i) := by
      change (W (Matrix.toEuclideanLin Q (W.symm x))).ofLp i = _
      rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, toLpLin_apply,
        WithLp.ofLp_toLp]
    rw [hrhs, mulVec, dotProduct, hx,
      ← Equiv.sum_comp e.symm (fun a ↦ Q (e.symm i) a * x.ofLp (e a))]
    simp only [Equiv.apply_symm_apply]; rfl
  have hsing :
      (Matrix.toEuclideanLin Q₀).singularValues = (Matrix.toEuclideanLin Q).singularValues := by
    rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  have hsub : ((s ^ 2) • (1 : Matrix ι ι 𝕜) - Q * Qᴴ).submatrix e.symm e.symm =
      (s ^ 2) • (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝕜) - Q₀ * Q₀ᴴ := by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, e.symm.injective.eq_iff, Matrix.mul_apply, Matrix.conjTranspose_apply, Q₀]
    congr 1; exact (Equiv.sum_comp e.symm fun a ↦ Q (e.symm i) a * star (Q (e.symm j) a)).symm
  rw [← posSemidef_submatrix_equiv e.symm, hsub]
  exact posSemidef_sub_mul_conjTranspose_of_singularValues_le_fin
    fun i ↦ by rw [hsing]; exact hQ i

/-- Counterexample showing that singular-value conjugation requires `0 ≤ lam`. -/
theorem lem_xQHQx_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := -(1 : Matrix (Fin 2) (Fin 2) ℂ)
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 0
    let lam : ℝ := -1
    let s : ℝ := 1
    let hH : H.IsHermitian := Matrix.isHermitian_one.neg
    let hQHQ : (Q * H * Qᴴ).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose Q hH
    (∀ i, hH.eigenvalues i ≤ lam) ∧
    (∀ i, (Matrix.toEuclideanLin Q).singularValues i ≤ s) ∧
    s ^ 2 * lam < hQHQ.maxEigenvalue := by
  intro H Q lam s hH hQHQ
  refine ⟨?_, fun i ↦ by simp [Q, s], ?_⟩
  · rw [← isHermitian_posSemidef_sub_iff_eigenvalues_le hH lam]
    have hz : lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - H = 0 := by simp [H, lam]
    rw [hz]; exact PosSemidef.zero
  · have hzero : Q * H * Qᴴ = 0 := by simp [Q]
    obtain ⟨i, hi⟩ := hQHQ.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi, congrFun (hQHQ.eigenvalues_eq_zero_iff.mpr hzero) i]; norm_num [s, lam]

private lemma posSemidef_sub_conj_of_posSemidef_raw
    {H Q : Matrix ι ι 𝕜} {lam sSq : ℝ} (hlam : 0 ≤ lam)
    (hH : (lam • (1 : Matrix ι ι 𝕜) - H).PosSemidef)
    (hQ : (sSq • (1 : Matrix ι ι 𝕜) - Q * Qᴴ).PosSemidef) :
    ((sSq * lam) • (1 : Matrix ι ι 𝕜) - Q * H * Qᴴ).PosSemidef := by
  have hid : (sSq * lam) • (1 : Matrix ι ι 𝕜) - Q * H * Qᴴ =
      lam • (sSq • (1 : Matrix ι ι 𝕜) - Q * Qᴴ) +
        Q * (lam • (1 : Matrix ι ι 𝕜) - H) * Qᴴ := by
    rw [smul_sub, smul_smul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      mul_comm lam sSq]; abel
  rw [hid]; exact (hQ.smul hlam).add (hH.mul_mul_conjTranspose_same Q)

/-- Loewner dominance under arbitrary conjugation when `0 ≤ lam`. -/
theorem posSemidef_sub_conj_of_posSemidef
    {H Q : Matrix ι ι 𝕜} {lam s : ℝ} (hlam : 0 ≤ lam)
    (hH : (lam • (1 : Matrix ι ι 𝕜) - H).PosSemidef)
    (hQ : (s ^ 2 • (1 : Matrix ι ι 𝕜) - Q * Qᴴ).PosSemidef) :
    ((s ^ 2 * lam) • (1 : Matrix ι ι 𝕜) - Q * H * Qᴴ).PosSemidef :=
  posSemidef_sub_conj_of_posSemidef_raw hlam hH hQ

/-- Repaired eigenvalue bound under conjugation when `0 ≤ lam`. -/
theorem isHermitian_conj_eigenvalues_le_of_singularValues_le
    {H Q : Matrix ι ι 𝕜} (hH : H.IsHermitian) {lam s : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : ∀ i, hH.eigenvalues i ≤ lam)
    (hQ : ∀ i, (Matrix.toEuclideanLin Q).singularValues i ≤ s) (i : ι) :
    (Matrix.isHermitian_mul_mul_conjTranspose Q hH).eigenvalues i ≤ s ^ 2 * lam :=
  (isHermitian_posSemidef_sub_iff_eigenvalues_le
    (Matrix.isHermitian_mul_mul_conjTranspose Q hH) (s ^ 2 * lam)).mp
    (posSemidef_sub_conj_of_posSemidef hlam0
      ((isHermitian_posSemidef_sub_iff_eigenvalues_le hH lam).mpr hlam)
      (posSemidef_sub_mul_conjTranspose_of_singularValues_le hQ)) i

/-- Repaired maximum-eigenvalue bound under conjugation on a nonempty index type when `0 ≤ lam`.
-/
theorem isHermitian_conj_maxEigenvalue_le_of_singularValues_le
    [Nonempty ι] {H Q : Matrix ι ι 𝕜} (hH : H.IsHermitian) {lam s : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : ∀ i, hH.eigenvalues i ≤ lam)
    (hQ : ∀ i, (Matrix.toEuclideanLin Q).singularValues i ≤ s) :
    (Matrix.isHermitian_mul_mul_conjTranspose Q hH).maxEigenvalue ≤ s ^ 2 * lam := by
  obtain ⟨i, hi⟩ :=
    (Matrix.isHermitian_mul_mul_conjTranspose Q hH).isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi]; exact isHermitian_conj_eigenvalues_le_of_singularValues_le hH hlam0 hlam hQ i

end SpectralConjugation

/-! ### Kronecker Loewner Dominance and Alternating Chain Contraction -/

section KroneckerAndChain

private def finSuccSplitEquiv (ι : Type*) (n : ℕ) : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) where
  toFun p := Fin.cons p.1 p.2
  invFun σ := (σ 0, fun j ↦ σ j.succ)
  left_inv p := by ext <;> simp
  right_inv σ := by ext k; refine Fin.cases ?_ ?_ k <;> simp

private lemma submatrix_piKronecker_finSuccSplitEquiv
    {ι R : Type*} [CommMonoid R] {n : ℕ} (A : Fin (n + 1) → Matrix ι ι R) :
    (Matrix.piKronecker A).submatrix (finSuccSplitEquiv ι n) (finSuccSplitEquiv ι n) =
      A 0 ⊗ₖ Matrix.piKronecker (fun j : Fin n ↦ A j.succ) := by
  ext ⟨a₁, f₁⟩ ⟨a₂, f₂⟩
  simp only [submatrix_apply, Matrix.piKronecker_apply, kronecker_apply, finSuccSplitEquiv,
    Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Kronecker Loewner dominance: `0 ≤ P j ≤ Q j` for all `j` implies
`piKronecker P ≤ piKronecker Q`. -/
theorem posSemidef_piKronecker_sub_piKronecker
    {ι 𝕜 : Type*} [Finite ι] [RCLike 𝕜] :
    ∀ {n : ℕ} {P Q : Fin n → Matrix ι ι 𝕜},
      (∀ j, (P j).PosSemidef) → (∀ j, (Q j - P j).PosSemidef) →
      (Matrix.piKronecker Q - Matrix.piKronecker P).PosSemidef
  | 0, P, Q, _, _ => by
    rw [show Matrix.piKronecker Q - Matrix.piKronecker P = 0 from by
      ext σ τ; simp [Matrix.piKronecker_apply]]
    exact PosSemidef.zero
  | n + 1, P, Q, hP, hPQ => by
    let e := finSuccSplitEquiv ι n
    have hQ : ∀ j, (Q j).PosSemidef := fun j ↦ (add_sub_cancel (P j) (Q j)) ▸ (hP j).add (hPQ j)
    have hih := posSemidef_piKronecker_sub_piKronecker
      (fun j : Fin n ↦ hP j.succ) (fun j : Fin n ↦ hPQ j.succ)
    have heq : (Matrix.piKronecker Q - Matrix.piKronecker P).submatrix e e =
        (Q 0 - P 0) ⊗ₖ Matrix.piKronecker (fun j : Fin n ↦ Q j.succ) + P 0 ⊗ₖ
          (Matrix.piKronecker (fun j : Fin n ↦ Q j.succ) -
            Matrix.piKronecker (fun j : Fin n ↦ P j.succ)) := by
      rw [submatrix_sub]
      change (Matrix.piKronecker Q).submatrix e e - (Matrix.piKronecker P).submatrix e e = _
      rw [submatrix_piKronecker_finSuccSplitEquiv, submatrix_piKronecker_finSuccSplitEquiv,
        sub_eq_iff_eq_add, add_assoc, ← kronecker_add, sub_add_cancel, ← add_kronecker,
        sub_add_cancel]
    rw [← posSemidef_submatrix_equiv e, heq]
    exact ((hPQ 0).kronecker (PosSemidef.piKronecker fun j ↦ hQ j.succ)).add
      ((hP 0).kronecker hih)

/-- Block-diagonal transition contraction for a `4 × 4` matrix with `(0, 0)` entry `1`. -/
theorem posSemidef_diagonal_sub_mul_transpose_of_block
    {M : Matrix (Fin 4) (Fin 4) ℝ} {r : ℝ}
    (h00 : M 0 0 = 1) (h0b : ∀ b ≠ 0, M 0 b = 0) (ha0 : ∀ a ≠ 0, M a 0 = 0)
    (hB : (r ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      M.submatrix Fin.succ Fin.succ * (M.submatrix Fin.succ Fin.succ)ᵀ).PosSemidef) :
    (Matrix.diagonal ![1, r ^ 2, r ^ 2, r ^ 2] - M * Mᵀ).PosSemidef := by
  let B := M.submatrix Fin.succ Fin.succ
  have hsymm : (Matrix.diagonal ![1, r ^ 2, r ^ 2, r ^ 2] - M * Mᵀ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, diagonal_transpose,
      transpose_mul, transpose_transpose]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  let y : Fin 3 → ℝ := fun i ↦ x i.succ
  have hMx0 : (Mᵀ *ᵥ x) 0 = x 0 := by
    rw [mulVec, dotProduct, Fin.sum_univ_succ, transpose_apply, h00, one_mul]
    simp [ha0 _ (Fin.succ_ne_zero _)]
  have hMxs (k : Fin 3) : (Mᵀ *ᵥ x) k.succ = (Bᵀ *ᵥ y) k := by
    rw [mulVec, dotProduct, Fin.sum_univ_succ, transpose_apply,
      h0b k.succ (Fin.succ_ne_zero k), zero_mul, zero_add]; rfl
  have hgram : x ⬝ᵥ (M * Mᵀ) *ᵥ x = x 0 ^ 2 + y ⬝ᵥ (B * Bᵀ) *ᵥ y := by
    conv_lhs => rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    conv_rhs => rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    rw [dotProduct, Fin.sum_univ_succ, hMx0, dotProduct, sq]; simp_rw [hMxs]
  have hdiag : x ⬝ᵥ diagonal ![1, r ^ 2, r ^ 2, r ^ 2] *ᵥ x =
      x 0 ^ 2 + y ⬝ᵥ (r ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ y := by
    have hs : ∀ i : Fin 3, (![1, r ^ 2, r ^ 2, r ^ 2] : Fin 4 → ℝ) i.succ = r ^ 2 :=
      fun i ↦ by fin_cases i <;> rfl
    simp only [dotProduct, mulVec_diagonal, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ, show (![1, r ^ 2, r ^ 2, r ^ 2] : Fin 4 → ℝ) 0 = 1 from rfl, one_mul]
    simp_rw [hs]; congr 1; ring
  have hquad : star x ⬝ᵥ (diagonal ![1, r ^ 2, r ^ 2, r ^ 2] - M * Mᵀ) *ᵥ x =
      star y ⬝ᵥ (r ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - B * Bᵀ) *ᵥ y := by
    simp only [star_trivial, sub_mulVec, dotProduct_sub, hdiag, hgram]; ring
  rw [hquad]; exact hB.dotProduct_mulVec_nonneg y

/-- Kronecker contraction on the traceless Pauli subblock for `0 ≤ r ≤ 1`. -/
theorem posSemidef_tracelessSubmatrix_gram_le
    {n : ℕ} (M : Fin n → Matrix (Fin 4) (Fin 4) ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hM : ∀ j, (Matrix.diagonal ![1, r ^ 2, r ^ 2, r ^ 2] - M j * (M j)ᵀ).PosSemidef) :
    let T := (Matrix.piKronecker M).submatrix
      (Subtype.val : {α : Fin n → Fin 4 // α ≠ (fun _ ↦ 0)} → Fin n → Fin 4) Subtype.val
    (r ^ 2 • (1 : Matrix {α : Fin n → Fin 4 // α ≠ (fun _ ↦ 0)}
      {α : Fin n → Fin 4 // α ≠ (fun _ ↦ 0)} ℝ) - T * Tᵀ).PosSemidef := by
  intro T
  let S := {α : Fin n → Fin 4 // α ≠ (fun _ ↦ 0)}
  let Q : Fin n → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ Matrix.diagonal ![1, r ^ 2, r ^ 2, r ^ 2]
  have hP : ∀ j, (M j * (M j)ᵀ).PosSemidef := fun j ↦ by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (M j)
  have hKron := posSemidef_piKronecker_sub_piKronecker hP hM
  have hPK : Matrix.piKronecker (fun j ↦ M j * (M j)ᵀ) =
      Matrix.piKronecker M * (Matrix.piKronecker M)ᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial, Matrix.piKronecker_conjTranspose,
      Matrix.piKronecker_mul]; simp [conjTranspose_eq_transpose_of_trivial]
  rw [hPK] at hKron
  have hsubKron := hKron.submatrix (Subtype.val : S → Fin n → Fin 4)
  have hdiag_le : ∀ α : S, Matrix.piKronecker Q α.1 α.1 ≤ r ^ 2 := fun ⟨α, hα⟩ ↦ by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
    let f : Fin n → ℝ := fun j ↦ ![1, r ^ 2, r ^ 2, r ^ 2] (α j)
    have hfj₀ : f j₀ = r ^ 2 := by
      dsimp only [f]; generalize hc : α j₀ = c
      fin_cases c <;> first | exact absurd hc hj₀ | rfl
    rw [Matrix.piKronecker_apply, show ∏ j, Q j (α j) (α j) = ∏ j, f j from
      Finset.prod_congr rfl fun j _ ↦ by simp [Q, f],
      ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j₀), hfj₀]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    refine mul_le_of_le_one_right (sq_nonneg r) (Finset.prod_le_one₀
      (fun j _ ↦ by dsimp only [f]; generalize α j = c; fin_cases c <;> simp [sq_nonneg r])
      (fun j _ ↦ by dsimp only [f]; generalize α j = c; fin_cases c <;> simp [hr2]))
  have hdiag_psd : (r ^ 2 • (1 : Matrix S S ℝ) -
      (Matrix.piKronecker Q).submatrix Subtype.val Subtype.val).PosSemidef := by
    have hmat : r ^ 2 • (1 : Matrix S S ℝ) -
        (Matrix.piKronecker Q).submatrix Subtype.val Subtype.val =
        Matrix.diagonal fun α : S ↦ r ^ 2 - Matrix.piKronecker Q α.1 α.1 := by
      ext ⟨α, hα⟩ ⟨β, hβ⟩; by_cases hab : α = β
      · subst hab; simp
      · have hne : (⟨α, hα⟩ : S) ≠ ⟨β, hβ⟩ := fun h ↦ hab (congrArg Subtype.val h)
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, zero_sub,
          Matrix.submatrix_apply, show Matrix.piKronecker Q α β = 0 from by
            rw [Matrix.piKronecker_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ j) (diagonal_apply_ne _ hj),
          neg_zero, Matrix.diagonal_apply_ne _ hne]
    rw [hmat, posSemidef_diagonal_iff]; exact fun α ↦ sub_nonneg.mpr (hdiag_le α)
  let u : S → ℝ := fun α ↦ Matrix.piKronecker M α.1 (fun _ ↦ 0)
  have hu_psd : (Matrix.vecMulVec u u).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  have hgram_diff : (Matrix.piKronecker M * (Matrix.piKronecker M)ᵀ).submatrix
      (Subtype.val : S → Fin n → Fin 4) Subtype.val - T * Tᵀ = Matrix.vecMulVec u u := by
    ext α β; dsimp only [T, u]
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin n ↦ (0 : Fin 4))),
      Finset.sum_subtype (p := fun γ : Fin n → Fin 4 ↦ γ ≠ (fun _ ↦ 0))
        (Finset.univ.erase (fun _ : Fin n ↦ (0 : Fin 4))) (fun _ ↦ by simp) _]; ring
  have hsum_eq : r ^ 2 • (1 : Matrix S S ℝ) - T * Tᵀ =
      (r ^ 2 • (1 : Matrix S S ℝ) - (Matrix.piKronecker Q).submatrix Subtype.val Subtype.val) +
      (Matrix.piKronecker Q - Matrix.piKronecker M * (Matrix.piKronecker M)ᵀ).submatrix
        Subtype.val Subtype.val + Matrix.vecMulVec u u := by
    rw [← hgram_diff, submatrix_sub]
    change _ = _ + ((Matrix.piKronecker Q).submatrix Subtype.val Subtype.val -
      (Matrix.piKronecker M * (Matrix.piKronecker M)ᵀ).submatrix Subtype.val Subtype.val) + _
    abel
  rw [hsum_eq]; exact (hdiag_psd.add hsubKron).add hu_psd

/-- Alternating product `M_D = 𝒯₀ (ℰ₀ 𝒯₁) (ℰ₁ 𝒯₂) ⋯ (ℰ_{D-2} 𝒯_{D-1})` for `D ≥ 1`, and `1`
for `D = 0`. -/
def alternatingChain {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (D : ℕ) → (Fin D → Matrix ι ι ℝ) → (Fin (D - 1) → Matrix ι ι ℝ) → Matrix ι ι ℝ
  | 0, _, _ => 1
  | D + 1, 𝒯, ℰ => 𝒯 0 * (List.ofFn fun i : Fin D ↦ ℰ i * 𝒯 i.succ).prod

theorem alternatingChain_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℕ) (𝒯 : Fin D → Matrix ι ι ℝ) (ℰ : Fin (D - 1) → Matrix ι ι ℝ) :
    alternatingChain D 𝒯 ℰ = match D with
      | 0 => 1 | D' + 1 => 𝒯 0 * (List.ofFn fun i : Fin D' ↦ ℰ i * 𝒯 i.succ).prod := by
  cases D <;> rfl

@[simp, grind =] theorem alternatingChain_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (𝒯 : Fin 0 → Matrix ι ι ℝ) (ℰ : Fin 0 → Matrix ι ι ℝ) : alternatingChain 0 𝒯 ℰ = 1 := by rfl

@[simp, grind =] theorem alternatingChain_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (𝒯 : Fin 1 → Matrix ι ι ℝ) (ℰ : Fin 0 → Matrix ι ι ℝ) :
    alternatingChain 1 𝒯 ℰ = 𝒯 0 := by simp [alternatingChain]

theorem alternatingChain_succ_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (𝒯 : Fin (D + 2) → Matrix ι ι ℝ) (ℰ : Fin (D + 1) → Matrix ι ι ℝ) :
    alternatingChain (D + 2) 𝒯 ℰ =
      𝒯 0 * ℰ 0 * alternatingChain (D + 1) (fun d ↦ 𝒯 d.succ) (fun i ↦ ℰ i.succ) := by
  simp only [alternatingChain, List.ofFn_succ, List.prod_cons, Matrix.mul_assoc]

private lemma posSemidef_alternatingChain_gram_le_succ {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (D : ℕ) (𝒯 : Fin (D + 1) → Matrix ι ι ℝ) (ℰ : Fin D → Matrix ι ι ℝ) {rSq : ℝ},
      0 ≤ rSq → (∀ d, (rSq • (1 : Matrix ι ι ℝ) - 𝒯 d * (𝒯 d)ᵀ).PosSemidef) →
      (∀ i, ((1 : Matrix ι ι ℝ) - ℰ i * (ℰ i)ᵀ).PosSemidef) →
      (rSq ^ (D + 1) • (1 : Matrix ι ι ℝ) -
        alternatingChain (D + 1) 𝒯 ℰ * (alternatingChain (D + 1) 𝒯 ℰ)ᵀ).PosSemidef
  | 0, 𝒯, _, _, _, h𝒯, _ => by simpa [alternatingChain_one] using h𝒯 0
  | D + 1, 𝒯, ℰ, rSq, hrSq, h𝒯, hℰ => by
    let M' := alternatingChain (D + 1) (fun d ↦ 𝒯 d.succ) (fun i ↦ ℰ i.succ)
    have hih := posSemidef_alternatingChain_gram_le_succ D
      (fun d ↦ 𝒯 d.succ) (fun i ↦ ℰ i.succ) hrSq (fun d ↦ h𝒯 d.succ) (fun i ↦ hℰ i.succ)
    have hℰ_conj :
        (rSq ^ (D + 1) • (1 : Matrix ι ι ℝ) - (ℰ 0 * M') * (ℰ 0 * M')ᵀ).PosSemidef := by
      rw [show (ℰ 0 * M') * (ℰ 0 * M')ᵀ = ℰ 0 * (M' * M'ᵀ) * (ℰ 0)ᴴ from by
        rw [conjTranspose_eq_transpose_of_trivial, transpose_mul]; noncomm_ring,
        ← one_mul (rSq ^ (D + 1))]
      exact posSemidef_sub_conj_of_posSemidef_raw (pow_nonneg hrSq _) hih
        (by simpa [one_smul, conjTranspose_eq_transpose_of_trivial] using hℰ 0)
    rw [show alternatingChain (D + 2) 𝒯 ℰ * (alternatingChain (D + 2) 𝒯 ℰ)ᵀ =
        𝒯 0 * ((ℰ 0 * M') * (ℰ 0 * M')ᵀ) * (𝒯 0)ᴴ from by
      rw [show alternatingChain (D + 2) 𝒯 ℰ = 𝒯 0 * (ℰ 0 * M') from by
        rw [alternatingChain_succ_succ, Matrix.mul_assoc],
        conjTranspose_eq_transpose_of_trivial, transpose_mul]; noncomm_ring,
      show rSq ^ (D + 2) = rSq * rSq ^ (D + 1) by ring]
    exact posSemidef_sub_conj_of_posSemidef_raw (pow_nonneg hrSq _) hℰ_conj
      (by simpa [conjTranspose_eq_transpose_of_trivial] using h𝒯 0)

/-- Alternating-chain Gram contraction: if each `𝒯 d` satisfies `rSq • 1 - 𝒯 d * (𝒯 d)ᵀ ≥ 0`
(`0 ≤ rSq`) and each `ℰ i` satisfies `1 - ℰ i * (ℰ i)ᵀ ≥ 0`, then
`rSq ^ D • 1 - M_D * M_Dᵀ ≥ 0`. -/
theorem posSemidef_alternatingChain_gram_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℕ) (𝒯 : Fin D → Matrix ι ι ℝ) (ℰ : Fin (D - 1) → Matrix ι ι ℝ) {rSq : ℝ}
    (hrSq : 0 ≤ rSq)
    (h𝒯 : ∀ d, (rSq • (1 : Matrix ι ι ℝ) - 𝒯 d * (𝒯 d)ᵀ).PosSemidef)
    (hℰ : ∀ i, ((1 : Matrix ι ι ℝ) - ℰ i * (ℰ i)ᵀ).PosSemidef) :
    (rSq ^ D • (1 : Matrix ι ι ℝ) -
      alternatingChain D 𝒯 ℰ * (alternatingChain D 𝒯 ℰ)ᵀ).PosSemidef := by
  cases D with
  | zero => simp [PosSemidef.zero]
  | succ D' => exact posSemidef_alternatingChain_gram_le_succ D' 𝒯 ℰ hrSq h𝒯 hℰ

/-- Real quadratic-form contraction bound for `alternatingChain D 𝒯 ℰ`. -/
theorem dotProduct_alternatingChain_gram_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℕ) (𝒯 : Fin D → Matrix ι ι ℝ) (ℰ : Fin (D - 1) → Matrix ι ι ℝ) {rSq : ℝ}
    (hrSq : 0 ≤ rSq) (h𝒯 : ∀ d, (rSq • (1 : Matrix ι ι ℝ) - 𝒯 d * (𝒯 d)ᵀ).PosSemidef)
    (hℰ : ∀ i, ((1 : Matrix ι ι ℝ) - ℰ i * (ℰ i)ᵀ).PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ (alternatingChain D 𝒯 ℰ * (alternatingChain D 𝒯 ℰ)ᵀ) *ᵥ v ≤ rSq ^ D * (v ⬝ᵥ v) := by
  have h := (posSemidef_alternatingChain_gram_le D 𝒯 ℰ hrSq h𝒯 hℰ).dotProduct_mulVec_nonneg v
  simpa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] using h

end KroneckerAndChain

/-! ### Variational Trace-Norm Bound, Uhlmann Fidelity, Fuchs–van de Graaf, and Petz–Rényi D₂ -/

section FidelityAndTraceNorm

private lemma isHermitian_posSemidef_one_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hHeig : ∀ i, |hH.eigenvalues i| ≤ 1) :
    ((1 : Matrix ι ι ℂ) + H).PosSemidef := by
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hH' := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hH'
  have h1 : (1 : Matrix ι ι ℂ) = U * diagonal (fun _ ↦ (1 : ℂ)) * star U := by
    rw [diagonal_one, Matrix.mul_one, Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2]
  have hspec : (1 : Matrix ι ι ℂ) + H =
      U * diagonal (fun i ↦ ((1 + hH.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [h1, hH']
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 2; ext i; simp [Complex.ofReal_add]
  rw [hspec, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  intro i; rw [Complex.zero_le_real]; linarith [(abs_le.mp (hHeig i)).1]

/-- Variational trace-norm bound: if `H` and `Δ` are Hermitian and every eigenvalue of `H` has
absolute value at most `1`, then `|(H * Δ).trace.re| ≤ Δ.traceNorm`. -/
theorem abs_re_trace_mul_le_traceNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H Δ : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hHeig : ∀ i, |hH.eigenvalues i| ≤ 1) (hΔ : Δ.IsHermitian) :
    |((H * Δ).trace).re| ≤ Δ.traceNorm := by
  have hΔspec := hΔ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hΔspec
  set V := (hΔ.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Vᴴ * V = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hΔ.eigenvectorUnitary
  have hV_sub : (1 - Vᴴ * H * V).PosSemidef := by
    have hc := ((isHermitian_posSemidef_sub_iff_eigenvalues_le hH 1).mpr fun i ↦
      (abs_le.mp (hHeig i)).2).conjTranspose_mul_mul_same V
    rwa [one_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU] at hc
  have hV_add : (1 + Vᴴ * H * V).PosSemidef := by
    have hc := (isHermitian_posSemidef_one_add hH hHeig).conjTranspose_mul_mul_same V
    rwa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU] at hc
  have hdiag (i : ι) : |((Vᴴ * H * V) i i).re| ≤ 1 := by
    have hd1 := RCLike.nonneg_iff.mp (hV_sub.diag_nonneg (i := i)) |>.1
    have hd2 := RCLike.nonneg_iff.mp (hV_add.diag_nonneg (i := i)) |>.1
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, map_sub, map_add,
      RCLike.one_re, RCLike.re_eq_complex_re] at hd1 hd2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htrace : ((H * Δ).trace).re = ∑ i : ι, ((Vᴴ * H * V) i i).re * hΔ.eigenvalues i := by
    rw [show (H * Δ).trace = (Vᴴ * H * V * diagonal (RCLike.ofReal ∘ hΔ.eigenvalues)).trace from
      by conv_lhs => rw [hΔspec, ← Matrix.mul_assoc H (V * _) Vᴴ, Matrix.trace_mul_comm]
         simp only [Matrix.mul_assoc], Matrix.trace]
    simp [Matrix.mul_diagonal, mul_comm]
  rw [htrace, hΔ.traceNorm_eq_sum_abs_eigenvalues]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hdiag i)

/-- Uhlmann quantum fidelity `F(ρ, σ) = ‖√ρ √σ‖₁²`. -/
noncomputable def quantumFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (Matrix.traceNorm (cfc Real.sqrt ρ * cfc Real.sqrt σ)) ^ 2

theorem quantumFidelity_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    quantumFidelity ρ σ = (Matrix.traceNorm (cfc Real.sqrt ρ * cfc Real.sqrt σ)) ^ 2 := by rfl

/-- Quantum fidelity is nonnegative. -/
theorem quantumFidelity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    0 ≤ quantumFidelity ρ σ := sq_nonneg _

/-- Symmetry of Uhlmann quantum fidelity: `F(ρ, σ) = F(σ, ρ)`. -/
theorem quantumFidelity_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : quantumFidelity ρ σ = quantumFidelity σ ρ := by
  rw [quantumFidelity_def, quantumFidelity_def, ← Matrix.traceNorm_conjTranspose,
    Matrix.conjTranspose_mul, isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt ρ),
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt σ)]

private lemma cfc_sqrt_maxMixedState (n : ℕ) :
    cfc Real.sqrt (maxMixedState n) =
      (Real.sqrt ((2 : ℝ) ^ n)⁻¹ : ℂ) • (1 : Matrix (QubitIndex n) (QubitIndex n) ℂ) := by
  rw [maxMixedState_def, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap,
    Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl

/-- Spectral formula for quantum fidelity against `maxMixedState n`. -/
theorem quantumFidelity_maxMixedState_eq {n : ℕ}
    {ρ : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hρ : ρ.IsHermitian) :
    quantumFidelity ρ (maxMixedState n) =
      (∑ i : QubitIndex n, Real.sqrt (hρ.eigenvalues i)) ^ 2 / (2 : ℝ) ^ n := by
  rw [quantumFidelity_def, cfc_sqrt_maxMixedState, Matrix.mul_smul, Matrix.mul_one,
    Matrix.traceNorm_smul, show (cfc Real.sqrt ρ).traceNorm =
      ∑ i : QubitIndex n, Real.sqrt (hρ.eigenvalues i) from by
      rw [hρ.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
        Matrix.traceNorm_mul_unitary, Matrix.traceNorm_unitary_mul, Matrix.traceNorm_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.sqrt_nonneg],
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity), inv_mul_eq_div]

private lemma sum_eigenvalues_eq_one_of_isDensityMatrix {n : ℕ}
    {ρ : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ i : QubitIndex n, hρ.isHermitian.eigenvalues i = 1 := by
  have hre := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
  rw [hρ.trace, Complex.one_re, Complex.re_sum] at hre; simpa using hre.symm

/-- Quantum fidelity between any density matrix `ρ` and `maxMixedState n` is at most `1`. -/
theorem quantumFidelity_maxMixedState_le_one {n : ℕ}
    {ρ : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hρ : ρ.IsDensityMatrix) :
    quantumFidelity ρ (maxMixedState n) ≤ 1 := by
  rw [quantumFidelity_maxMixedState_eq hρ.isHermitian, div_le_one (by positivity)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (QubitIndex n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (hρ.isHermitian.eigenvalues i))
  rw [Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hρ.posSemidef.eigenvalues_nonneg i),
    sum_eigenvalues_eq_one_of_isDensityMatrix hρ] at hcs
  simpa using hcs

/-- Quantum fidelity between any density matrix `ρ` and `maxMixedState n` is strictly positive. -/
theorem quantumFidelity_maxMixedState_pos {n : ℕ}
    {ρ : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hρ : ρ.IsDensityMatrix) :
    0 < quantumFidelity ρ (maxMixedState n) := by
  rw [quantumFidelity_maxMixedState_eq hρ.isHermitian]
  refine div_pos (pow_pos ?_ 2) (by positivity)
  by_contra! hle
  have hsum0 : ∑ i : QubitIndex n, Real.sqrt (hρ.isHermitian.eigenvalues i) = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _)
  have hzero : ∀ i : QubitIndex n, hρ.isHermitian.eigenvalues i = 0 := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Real.sqrt_nonneg _).mp hsum0 i
      (Finset.mem_univ i)
    have hsq := congrArg (· ^ 2) hi
    rwa [Real.sq_sqrt (hρ.posSemidef.eigenvalues_nonneg i), zero_pow (by norm_num)] at hsq
  have h1 := sum_eigenvalues_eq_one_of_isDensityMatrix hρ; simp [hzero] at h1

/-- Elementary Fuchs–van de Graaf upper bound against `maxMixedState n`. -/
theorem fuchs_van_de_graaf_maxMixedState {n : ℕ}
    {ρ : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hρ : ρ.IsDensityMatrix) :
    (ρ - maxMixedState n).traceNorm ≤
      2 * Real.sqrt (1 - quantumFidelity ρ (maxMixedState n)) := by
  let U := (hρ.isHermitian.eigenvectorUnitary : Matrix (QubitIndex n) (QubitIndex n) ℂ)
  let lam : QubitIndex n → ℝ := hρ.isHermitian.eigenvalues
  let d : ℝ := (2 : ℝ) ^ n
  have hdiff_eq : ρ - maxMixedState n =
      U * diagonal (fun i ↦ ((lam i - d⁻¹ : ℝ) : ℂ)) * star U := by
    have hρspec := hρ.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hρspec
    conv_lhs =>
      rw [hρspec, show maxMixedState n = U * diagonal (fun _ ↦ ((d⁻¹ : ℝ) : ℂ)) * star U from by
        rw [maxMixedState_def, RCLike.real_smul_eq_coe_smul (K := ℂ),
          ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Unitary.mul_star_self_of_mem hρ.isHermitian.eigenvectorUnitary.2]; rfl]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]; congr 2; ext i; simp [lam]
  have htn : (ρ - maxMixedState n).traceNorm = ∑ i : QubitIndex n, |lam i - d⁻¹| := by
    rw [hdiff_eq, ← Unitary.coe_star, Matrix.traceNorm_mul_unitary, Matrix.traceNorm_unitary_mul,
      Matrix.traceNorm_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
  let S : ℝ := Real.sqrt d⁻¹ * ∑ i : QubitIndex n, Real.sqrt (lam i)
  have hF : quantumFidelity ρ (maxMixedState n) = S ^ 2 := by
    rw [quantumFidelity_maxMixedState_eq hρ.isHermitian]
    dsimp only [S]; rw [mul_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
  have hcs_lhs : ∑ i : QubitIndex n, |lam i - d⁻¹| = ∑ i : QubitIndex n,
      |Real.sqrt (lam i) - Real.sqrt d⁻¹| * (Real.sqrt (lam i) + Real.sqrt d⁻¹) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show lam i - d⁻¹ = (Real.sqrt (lam i) - Real.sqrt d⁻¹) *
          (Real.sqrt (lam i) + Real.sqrt d⁻¹) by
        nlinarith [Real.sq_sqrt (hρ.posSemidef.eigenvalues_nonneg i),
          Real.sq_sqrt (by positivity : 0 ≤ d⁻¹)],
        abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hsq_sum (c : ℝ) :
      (∑ i : QubitIndex n, (Real.sqrt (lam i) + c * Real.sqrt d⁻¹) ^ 2) =
        1 + 2 * c * S + c ^ 2 := by
    calc ∑ i : QubitIndex n, (Real.sqrt (lam i) + c * Real.sqrt d⁻¹) ^ 2
        = ∑ i : QubitIndex n,
            (lam i + 2 * c * (Real.sqrt d⁻¹ * Real.sqrt (lam i)) + c ^ 2 * d⁻¹) :=
          Finset.sum_congr rfl fun i _ ↦ by
            nlinarith [Real.sq_sqrt (hρ.posSemidef.eigenvalues_nonneg i),
              Real.sq_sqrt (by positivity : 0 ≤ d⁻¹)]
      _ = 1 + 2 * c * S + c ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp_rw [← Finset.mul_sum]
          rw [sum_eigenvalues_eq_one_of_isDensityMatrix hρ,
            show ∑ _ : QubitIndex n, d⁻¹ = 1 by simp [d]]; dsimp only [S]; ring
  have hbound_sq :
      (ρ - maxMixedState n).traceNorm ^ 2 ≤ 4 * (1 - quantumFidelity ρ (maxMixedState n)) := by
    rw [htn, hcs_lhs]
    have h1 : (∑ i : QubitIndex n, |Real.sqrt (lam i) - Real.sqrt d⁻¹| ^ 2) = 2 * (1 - S) := by
      simp_rw [sq_abs]; simpa [sub_eq_add_neg] using (hsq_sum (-1)).trans (by ring)
    have h2 : (∑ i : QubitIndex n, (Real.sqrt (lam i) + Real.sqrt d⁻¹) ^ 2) = 2 * (1 + S) := by
      simpa using (hsq_sum 1).trans (by ring)
    calc _ ≤ (∑ i : QubitIndex n, |Real.sqrt (lam i) - Real.sqrt d⁻¹| ^ 2) *
          (∑ i : QubitIndex n, (Real.sqrt (lam i) + Real.sqrt d⁻¹) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq ..
      _ = 4 * (1 - quantumFidelity ρ (maxMixedState n)) := by rw [h1, h2, hF]; ring
  have hsqrt := Real.le_sqrt_of_sq_le hbound_sq
  rwa [show (4 : ℝ) * (1 - quantumFidelity ρ (maxMixedState n)) =
      2 ^ 2 * (1 - quantumFidelity ρ (maxMixedState n)) by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hsqrt

/-- Hölder inequality relation between purity and fidelity with `maxMixedState n`. -/
theorem one_le_mul_quantumFidelity_maxMixedState {n : ℕ}
    {ρ : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hρ : ρ.IsDensityMatrix) :
    1 ≤ ((2 : ℝ) ^ n * ((ρ * ρ).trace).re) * quantumFidelity ρ (maxMixedState n) := by
  let lam : QubitIndex n → ℝ := hρ.isHermitian.eigenvalues
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i ↦ hρ.posSemidef.eigenvalues_nonneg i
  have htr2 : ((ρ * ρ).trace).re = ∑ i : QubitIndex n, lam i ^ 2 := by
    let U := (hρ.isHermitian.eigenvectorUnitary : Matrix (QubitIndex n) (QubitIndex n) ℂ)
    let D : Matrix (QubitIndex n) (QubitIndex n) ℂ := diagonal (RCLike.ofReal ∘ lam)
    have hUU : Uᴴ * U = 1 := by
      rw [← star_eq_conjTranspose]
      exact Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
    have hρspec : ρ = U * D * Uᴴ := by
      simpa [U, D, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
        hρ.isHermitian.spectral_theorem
    rw [show (ρ * ρ).trace = (D * D).trace from by
      calc (ρ * ρ).trace = (U * D * Uᴴ * (U * D * Uᴴ)).trace := by rw [hρspec]
        _ = (U * D * (Uᴴ * U) * D * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (U * (D * D) * Uᴴ).trace := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (D * D).trace := by rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul], Matrix.trace]
    simp [D, sq]
  rw [htr2, quantumFidelity_maxMixedState_eq hρ.isHermitian,
    show ((2 : ℝ) ^ n * ∑ i, lam i ^ 2) * ((∑ i, Real.sqrt (lam i)) ^ 2 / (2 : ℝ) ^ n) =
      (∑ i, lam i ^ 2) * (∑ i, Real.sqrt (lam i)) ^ 2 by
      field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]]
  have hpq : Real.HolderConjugate 3 (3 / 2 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i : QubitIndex n ↦ lam i ^ (2 / 3 : ℝ))
    (g := fun i : QubitIndex n ↦ lam i ^ (1 / 3 : ℝ)) hpq
    (fun i _ ↦ Real.rpow_nonneg (hlam_nonneg i) _) (fun i _ ↦ Real.rpow_nonneg (hlam_nonneg i) _)
  rw [show ∑ i : QubitIndex n, lam i ^ (2 / 3 : ℝ) * lam i ^ (1 / 3 : ℝ) = 1 from by
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [← Real.rpow_add' (hlam_nonneg i) (by norm_num),
        show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]]
    exact sum_eigenvalues_eq_one_of_isDensityMatrix hρ,
    show ∑ i : QubitIndex n, (lam i ^ (2 / 3 : ℝ)) ^ (3 : ℝ) = ∑ i, lam i ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Real.rpow_mul (hlam_nonneg i), show (2 / 3 : ℝ) * 3 = 2 by norm_num, Real.rpow_two],
    show ∑ i : QubitIndex n, (lam i ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ∑ i, Real.sqrt (lam i) from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Real.rpow_mul (hlam_nonneg i), show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow]] at hholder
  have hA : 0 ≤ ∑ i : QubitIndex n, lam i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hB : 0 ≤ ∑ i : QubitIndex n, Real.sqrt (lam i) :=
    Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _
  have hpow := Real.rpow_le_rpow (by norm_num) hholder (by norm_num : (0 : ℝ) ≤ 3)
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
    ← Real.rpow_mul hA, ← Real.rpow_mul hB] at hpow
  norm_num at hpow; exact hpow

/-- Petz–Rényi divergence bound on quantum fidelity against `maxMixedState n`. -/
theorem neg_log2_quantumFidelity_le_petzRenyiD2_maxMixedState {n : ℕ}
    {ρ : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hρ : ρ.IsDensityMatrix) :
    -log2 (quantumFidelity ρ (maxMixedState n)) ≤ petzRenyiD2 ρ (maxMixedState n) := by
  have hF_pos := quantumFidelity_maxMixedState_pos hρ
  have hmul := one_le_mul_quantumFidelity_maxMixedState hρ
  have hP_pos : 0 < (2 : ℝ) ^ n * ((ρ * ρ).trace).re := by
    by_contra! hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hF_pos.le]
  have hlog : 0 ≤ log2 (((2 : ℝ) ^ n * ((ρ * ρ).trace).re) *
      quantumFidelity ρ (maxMixedState n)) := log2_one ▸ log2_le_log2 zero_lt_one hmul
  rw [log2_mul hP_pos.ne' hF_pos.ne', ← petzRenyiD2_maxMixedState] at hlog; linarith

/-- Trace expectation error bound against `maxMixedState n` from `petzRenyiD2`. -/
theorem abs_re_trace_sub_maxMixedState_le_of_petzRenyiD2 {n : ℕ}
    {H ρ : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hH : H.IsHermitian) (hHeig : ∀ i, |hH.eigenvalues i| ≤ 1)
    (hρ : ρ.IsDensityMatrix) {B : ℝ} (hB : 0 ≤ B)
    (hD2 : petzRenyiD2 ρ (maxMixedState n) ≤ log2 (1 + B)) :
    |((H * (ρ - maxMixedState n)).trace).re| ≤ 2 * Real.sqrt (B / (1 + B)) := by
  have h1 := abs_re_trace_mul_le_traceNorm hH hHeig
    (hρ.isHermitian.sub (isDensityMatrix_maxMixedState n).isHermitian)
  have h2 := fuchs_van_de_graaf_maxMixedState hρ
  have hF_pos := quantumFidelity_maxMixedState_pos hρ
  have h1B_pos : 0 < 1 + B := by linarith
  have hF_ge : 1 / (1 + B) ≤ quantumFidelity ρ (maxMixedState n) :=
    (div_le_iff₀ h1B_pos).mpr <| by
      by_contra! hlt
      have hlog : log2 1 ≤ log2 (quantumFidelity ρ (maxMixedState n) * (1 + B)) := by
        rw [log2_one, log2_mul hF_pos.ne' h1B_pos.ne']
        linarith [neg_log2_quantumFidelity_le_petzRenyiD2_maxMixedState hρ]
      rw [log2_def, log2_def] at hlog
      exact absurd hlog (not_le_of_gt (Real.logb_lt_logb one_lt_two (mul_pos hF_pos h1B_pos) hlt))
  have hsub : 1 - quantumFidelity ρ (maxMixedState n) ≤ B / (1 + B) :=
    (sub_le_sub_left hF_ge 1).trans_eq (by field_simp [h1B_pos.ne']; ring)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) (by norm_num)))

/-- Quantitative trace expectation error bound: `|((H * (ρ - maxMixedState n)).trace).re| ≤ ε / 2`
when `petzRenyiD2 ρ (maxMixedState n) ≤ log2 (1 + B)` and `0 ≤ B ≤ ε ^ 2 / 16`. -/
theorem abs_re_trace_sub_maxMixedState_le_half_eps {n : ℕ}
    {H ρ : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hH : H.IsHermitian) (hHeig : ∀ i, |hH.eigenvalues i| ≤ 1)
    (hρ : ρ.IsDensityMatrix) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hBε : B ≤ ε ^ 2 / 16)
    (hD2 : petzRenyiD2 ρ (maxMixedState n) ≤ log2 (1 + B)) :
    |((H * (ρ - maxMixedState n)).trace).re| ≤ ε / 2 := by
  have h1 := abs_re_trace_sub_maxMixedState_le_of_petzRenyiD2 hH hHeig hρ hB hD2
  have hdiv : B / (1 + B) ≤ (ε / 4) ^ 2 :=
    (div_le_self hB (by linarith)).trans (hBε.trans_eq (by ring))
  linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hdiv⟩]

end FidelityAndTraceNorm

end Papers.arxiv_2206_08273
