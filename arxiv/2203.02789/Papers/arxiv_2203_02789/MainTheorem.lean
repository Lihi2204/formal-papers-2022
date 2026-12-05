module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, "A monotonicity version of
   a concavity theorem of Lieb", arXiv:2203.02789, https://arxiv.org/abs/2203.02789, DOI:
   https://doi.org/10.1007/s00013-022-01774-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.PositiveMap
public import Mathlib.Analysis.Convex.Function

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Papers.arxiv_2203_02789.GibbsVariational
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import PaperLib.InformationTheory.QuantumEntropy.DataProcessing2Ext

/-!
# Carlen's Monotonicity Version of Lieb's Concavity Theorem

This module formalizes the main theorems and proof structure of Eric A. Carlen,
*A monotonicity version of a concavity theorem of Lieb* (`arXiv:2203.02789`, *Archiv der
Mathematik*, 2022):

- **Theorem 1.2**: For a positive, unital linear map
  `\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})`, self-adjoint `H \in M_n(\mathbb{C})`, and
  positive definite `Y \in M_m^{++}(\mathbb{C})`,
  `\mathrm{Tr}[\exp(\Phi(H) + \log Y)] \le \mathrm{Tr}[\exp(H + \log \Phi^\dagger(Y))]`
  under the hypothesis `(\Phi^\dagger(Y)).PosDef` (and unconditionally for all positive unital
  maps in regularized form `\Phi^\dagger(Y) + \varepsilon I_n`, `\varepsilon > 0`, as well as
  for all maps annihilating no nonzero positive semidefinite matrix and all unital Schwarz maps).
- **Exact domain characterization and `Fin 2` counterexample**: Characterization
  `(\forall W > 0, \Phi^\dagger(W) > 0) \leftrightarrow (\forall A \ge 0, \Phi(A) = 0 \to A = 0)`,
  together with a `Fin 2` counterexample showing that for the rank-1 unital positive map
  `\Phi(A) = A_{00} I_2` and `W = I_2 / 2`, `\Phi^\dagger(W) = \mathrm{diag}(1, 0)` is singular
  (`main.tex` L215).
- **Theorem 1.1**: Lieb's concavity theorem deduced directly from Theorem 1.2 via
  Carlen's `2 \times 2` block-diagonal embedding `\Phi(A) = \mathrm{diag}(A, A)` (`\eqref{phiex}`)
  and positive homogeneity of degree one.

## Main declarations

- `Papers.arxiv_2203_02789.liebMonotonicity_of_posDef`,
  `Papers.arxiv_2203_02789.forall_posDef_hsAdjoint_iff`,
  `Papers.arxiv_2203_02789.liebMonotonicity_of_faithful`,
  `Papers.arxiv_2203_02789.liebMonotonicity_add_smul_one`,
  `Papers.arxiv_2203_02789.liebMonotonicity_le_sInf_add_smul_one`.
- `Papers.arxiv_2203_02789.IsSchwarzLinearMap`,
  `Papers.arxiv_2203_02789.isPositiveLinearMap_of_isSchwarz`,
  `Papers.arxiv_2203_02789.liebMonotonicity_of_isSchwarz`.
- `Papers.arxiv_2203_02789.diagEmbed`,
  `Papers.arxiv_2203_02789.hsAdjoint_diagEmbed`,
  `Papers.arxiv_2203_02789.liebSuperadditive`,
  `Papers.arxiv_2203_02789.re_trace_exp_add_cfc_log_smul`,
  `Papers.arxiv_2203_02789.liebConcavity`.
- `Papers.arxiv_2203_02789.exists_liebMonotonicity_witness_fin_two`,
  `Papers.arxiv_2203_02789.exists_liebConcavity_witness_fin_two`,
  `Papers.arxiv_2203_02789.exists_hsAdjoint_not_posDef_counterexample_fin_two`.

## Source correspondence

`main.tex` (`arXiv:2203.02789`):
- Theorem 1.2 `\label{newmon}` (`L165-169`, proof `L208-217`):
  `liebMonotonicity_of_posDef`, `liebMonotonicity_of_faithful`, `liebMonotonicity_add_smul_one`,
  `liebMonotonicity_le_sInf_add_smul_one`.
- Schwarz map remark (`L200-204`): `IsSchwarzLinearMap`, `isPositiveLinearMap_of_isSchwarz`,
  `liebMonotonicity_of_isSchwarz`.
- `\eqref{phiex}` & Theorem 1.1 `\label{L4}` (`L150-156`, proof `L171-179`): `diagEmbed`,
  `hsAdjoint_diagEmbed`, `liebSuperadditive`, `re_trace_exp_add_cfc_log_smul`, `liebConcavity`.

## Formalization Notes

- At `main.tex` L215 (`arXiv:2203.02789`), the proof of Theorem 1.2 asserts
  `\{\Phi^\dagger(W) : W \in M_m^{++}(\mathbb{C}), \mathrm{Tr}[W] = 1\} \subset
  \{X \in M_n^{++}(\mathbb{C}), \mathrm{Tr}[X] = 1\}` for arbitrary positive unital `\Phi`, and
  Theorem 1.2 (`L165-168`) writes `\log \Phi^\dagger(Y)` without requiring `\Phi^\dagger(Y)` to be
  positive definite. `exists_hsAdjoint_not_posDef_counterexample_fin_two` constructs an explicit
  `Fin 2` counterexample; `liebMonotonicity_of_posDef`, `liebMonotonicity_of_faithful`, and
  `liebMonotonicity_add_smul_one` give the sharp repaired formulations. See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_02789

open Matrix
open scoped ComplexOrder InnerProductSpace MatrixOrder

/-! ### Section 1: Theorem 1.2, Sharp Domain, and Regularized Repairs -/

section MonotonicityTheorem

private lemma relativeEntropy_add_smul_one_le_all {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    relativeEntropy ρ (σ + ε • 1) ≤ relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le hker]
    exact le_top
  have hσε : (σ + ε • (1 : Matrix n n ℂ)).PosDef := by
    simpa only [add_comm] using (PosDef.one.smul hε).add_posSemidef hσ
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (by rw [LinearMap.ker_eq_bot.mpr hσε.mulVec_injective]; exact bot_le),
    hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, EReal.coe_le_coe_iff]
  have hcomp : cfc Real.log (σ + ε • 1) = cfc (fun x : ℝ ↦ Real.log (x + ε)) σ := by
    have hadd : σ + ε • (1 : Matrix n n ℂ) = cfc (fun x : ℝ ↦ x + ε) σ := by
      have hfin := σ.finite_real_spectrum
      rw [cfc_add σ (fun x : ℝ ↦ x) (fun _ : ℝ ↦ ε) (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_id' ℝ σ hσ.isHermitian.isSelfAdjoint, cfc_const ε σ hσ.isHermitian.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one]
    rw [hadd, ← cfc_comp' Real.log (fun x : ℝ ↦ x + ε) σ
      ((σ.finite_real_spectrum.image _).continuousOn _)
      (σ.finite_real_spectrum.continuousOn _) hσ.isHermitian.isSelfAdjoint]
  have htr_le : RCLike.re (ρ * cfc Real.log σ).trace ≤
      RCLike.re (ρ * cfc Real.log (σ + ε • 1)).trace := by
    rw [hcomp,
      show ρ * cfc Real.log σ = cfc (fun x : ℝ ↦ x) ρ * cfc Real.log σ by
        rw [cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint],
      show ρ * cfc (fun x : ℝ ↦ Real.log (x + ε)) σ =
        cfc (fun x : ℝ ↦ x) ρ * cfc (fun x : ℝ ↦ Real.log (x + ε)) σ by
        rw [cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint],
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian,
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hj0 | hj_pos
    · rcases eq_or_ne ⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ 0
        with hij | hij
      · simp [hij]
      · have hi0 := hρ.isHermitian.eigenvalues_eq_zero_of_inner_ne_zero hσ.isHermitian hker hij
          hj0.symm
        simp [hi0]
    · refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log hj_pos (by linarith)) (hρ.eigenvalues_nonneg i))
        (sq_nonneg _)
  linarith

private lemma nonempty_dom_of_isUnital {n m : Type*} [DecidableEq n] [DecidableEq m]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hu : IsUnitalLinearMap Φ) [Nonempty m] :
    Nonempty n := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  have h10 : (1 : Matrix n n ℂ) = 0 := Subsingleton.elim _ _
  have hu1 : Φ 1 = 1 := hu
  have hm10 : (1 : Matrix m m ℂ) = 0 := by
    rw [← hu1, h10, map_zero]
  let i₀ : m := Classical.arbitrary m
  have h01 := congrFun (congrFun hm10 i₀) i₀
  simp at h01

private lemma isEmpty_dom_of_isEmpty_cod_of_posDef {n m : Type*} [Fintype m] [DecidableEq n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} [IsEmpty m] {Y : Matrix m m ℂ}
    (hΦY : (hsAdjoint Φ Y).PosDef) : IsEmpty n := by
  by_contra hn
  rw [not_isEmpty_iff] at hn
  have hY0 : Y = 0 := Subsingleton.elim _ _
  have h0 : hsAdjoint Φ Y = 0 := by rw [hY0, map_zero]
  let i₀ : n := Classical.arbitrary n
  have hpos := hΦY.2 (x := Finsupp.single i₀ (1 : ℂ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
  rw [h0] at hpos
  simp at hpos

private lemma posSemidef_eq_zero_of_posDef_re_trace_mul_eq_zero {n : Type*} [Fintype n]
    {B A : Matrix n n ℂ} (hB : B.PosDef) (hA : A.PosSemidef)
    (htr : RCLike.re (B * A).trace = 0) : A = 0 := by
  classical
  have h1 : B * A = cfc (fun x : ℝ ↦ x) B * cfc (fun x : ℝ ↦ x) A := by
    rw [cfc_id' ℝ B hB.isHermitian.isSelfAdjoint, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  rw [h1, IsHermitian.re_trace_cfc_mul_cfc hB.isHermitian hA.isHermitian] at htr
  have hterm_nn (i j : n) :
      0 ≤ hB.isHermitian.eigenvalues i * hA.isHermitian.eigenvalues j *
        ‖⟪hB.isHermitian.eigenvectorBasis i, hA.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hB.eigenvalues_pos i).le (hA.eigenvalues_nonneg j)) (sq_nonneg _)
  have heig_zero : hA.isHermitian.eigenvalues = 0 := by
    ext j
    have hsum_one : ∑ i : n,
        ‖⟪hB.isHermitian.eigenvectorBasis i, hA.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 1 := by
      simpa only [norm_inner_symm, OrthonormalBasis.norm_eq_one, one_pow] using
        hB.isHermitian.eigenvectorBasis.sum_sq_norm_inner_left
          (hA.isHermitian.eigenvectorBasis j)
    obtain ⟨i, hi⟩ : ∃ i : n,
        0 < ‖⟪hB.isHermitian.eigenvectorBasis i, hA.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ i : n,
          ‖⟪hB.isHermitian.eigenvectorBasis i, hA.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (sq_nonneg _)
      linarith
    have hrow : ∑ j' : n, hB.isHermitian.eigenvalues i * hA.isHermitian.eigenvalues j' *
        ‖⟪hB.isHermitian.eigenvectorBasis i, hA.isHermitian.eigenvectorBasis j'⟫_ℂ‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hterm_nn i' j').mp htr i (Finset.mem_univ i)
    have hterm_zero : hB.isHermitian.eigenvalues i * hA.isHermitian.eigenvalues j *
        ‖⟪hB.isHermitian.eigenvectorBasis i, hA.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nn i j').mp hrow j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm_zero with hmul | hsq
    · rcases mul_eq_zero.mp hmul with hB0 | hA0
      · exact absurd hB0 (hB.eigenvalues_pos i).ne'
      · exact hA0
    · exact absurd hsq hi.ne'
  exact hA.isHermitian.eigenvalues_eq_zero_iff.mp heig_zero

private lemma posDef_re_trace_mul_pos {m : Type*} [Fintype m]
    {Q W : Matrix m m ℂ} (hQ : Q.PosSemidef) (hQ0 : Q ≠ 0) (hW : W.PosDef) :
    0 < RCLike.re (W * Q).trace := by
  classical
  by_contra hle
  push Not at hle
  have htr_nn : 0 ≤ RCLike.re (W * Q).trace := by
    have h := (Complex.le_def.mp (hW.posSemidef.trace_mul_nonneg_complex hQ)).1
    rwa [Complex.zero_re] at h
  exact hQ0 (posSemidef_eq_zero_of_posDef_re_trace_mul_eq_zero hW hQ (le_antisymm hle htr_nn))

/-- **Theorem 1.2 (`\label{newmon}`, exact positive definite case)**: for any positive, unital
linear map `\Phi : Matrix n n \mathbb{C} \to_{\mathbb{C}} Matrix m m \mathbb{C}`, any Hermitian
`H : Matrix n n \mathbb{C}`, and any positive definite `Y : Matrix m m \mathbb{C}` such that
`(hsAdjoint \Phi Y).PosDef`,
`re Tr(exp (\Phi H + log Y)) \le re Tr(exp (H + log (hsAdjoint \Phi Y)))`. -/
theorem liebMonotonicity_of_posDef {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsPositiveLinearMap Φ)
    (hu : IsUnitalLinearMap Φ) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {Y : Matrix m m ℂ} (hY : Y.PosDef) (hΦY : (hsAdjoint Φ Y).PosDef) :
    RCLike.re (NormedSpace.exp (Φ H + cfc Real.log Y)).trace ≤
      RCLike.re (NormedSpace.exp (H + cfc Real.log (hsAdjoint Φ Y))).trace := by
  rcases isEmpty_or_nonempty m with hm | hm
  · have hn : IsEmpty n := isEmpty_dom_of_isEmpty_cod_of_posDef hΦY
    simp [Matrix.trace]
  have hn : Nonempty n := nonempty_dom_of_isUnital hu
  have hΦH : (Φ H).IsHermitian := hΦ.isHermitian hH
  have hLHS_herm : (Φ H + cfc Real.log Y).IsHermitian :=
    hΦH.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Y))
  have hRHS_herm : (H + cfc Real.log (hsAdjoint Φ Y)).IsHermitian :=
    hH.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (hsAdjoint Φ Y)))
  have hlog_le : Real.log (RCLike.re (NormedSpace.exp (Φ H + cfc Real.log Y)).trace) ≤
      Real.log (RCLike.re (NormedSpace.exp (H + cfc Real.log (hsAdjoint Φ Y))).trace) := by
    rw [gibbsVariational_add_log_eq_sSup hΦH hY]
    let Mmix : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)
    have hMmix_dm : Mmix.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
    refine csSup_le ⟨_, ⟨Mmix, hMmix_dm, rfl⟩⟩ ?_
    rintro v ⟨W, hW, rfl⟩
    have hW'_dm : (hsAdjoint Φ W).IsDensityMatrix :=
      hΦ.hsAdjoint_maps_isDensityMatrix_of_isUnital hu hW
    have htr_adj : RCLike.re (W * Φ H).trace = RCLike.re (hsAdjoint Φ W * H).trace := by
      rw [← hΦ.trace_hsAdjoint_mul W H]
    have hdpi := relativeEntropy_map_le_of_isPositive_isTracePreserving hΦ.toHsAdjoint
      ((isTracePreservingLinearMap_hsAdjoint_iff Φ).mpr hu) hW.posSemidef hY.posSemidef
    rw [relativeEntropy_eq_toReal_of_posDef hΦY (hsAdjoint Φ W),
      relativeEntropy_eq_toReal_of_posDef hY W, EReal.coe_le_coe_iff] at hdpi
    have hgibbs := gibbsVariational_add_log_le hH hΦY hW'_dm
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log hLHS_herm.re_trace_exp_pos, Real.exp_log hRHS_herm.re_trace_exp_pos] at hexp

/-- **Sharp domain characterization for Carlen's `main.tex` L215 inclusion**: for any positive
linear map `\Phi : Matrix n n \mathbb{C} \to_{\mathbb{C}} Matrix m m \mathbb{C}`, `\Phi^\dagger`
maps every positive definite matrix into `M_n^{++}(\mathbb{C})` if and only if `\Phi` annihilates
no nonzero positive semidefinite matrix (`\forall A \ge 0, \Phi(A) = 0 \to A = 0`). -/
theorem forall_posDef_hsAdjoint_iff {n m : Type*} [Finite n] [Fintype m] [DecidableEq n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsPositiveLinearMap Φ) :
    (∀ W : Matrix m m ℂ, W.PosDef → (hsAdjoint Φ W).PosDef) ↔
      ∀ ⦃A : Matrix n n ℂ⦄, A.PosSemidef → Φ A = 0 → A = 0 := by
  classical
  let : Fintype n := Fintype.ofFinite n
  refine ⟨fun h W hW hΦW ↦ ?_, fun hfaith W hW ↦ ?_⟩
  · have h1 : (hsAdjoint Φ (1 : Matrix m m ℂ)).PosDef := h 1 PosDef.one
    have htr : RCLike.re (hsAdjoint Φ (1 : Matrix m m ℂ) * W).trace = 0 := by
      rw [hΦ.trace_hsAdjoint_mul, hΦW, mul_zero, trace_zero, map_zero]
    exact posSemidef_eq_zero_of_posDef_re_trace_mul_eq_zero h1 hW htr
  · rcases isEmpty_or_nonempty m with hm | hm
    · have h10 : (1 : Matrix n n ℂ) = 0 :=
        hfaith PosDef.one.posSemidef (Subsingleton.elim _ _)
      have hn : IsEmpty n := by
        by_contra hne
        rw [not_isEmpty_iff] at hne
        let i₀ : n := Classical.arbitrary n
        have h01 := congrFun (congrFun h10 i₀) i₀
        simp at h01
      refine PosDef.of_dotProduct_mulVec_pos (hΦ.toHsAdjoint hW.posSemidef).isHermitian ?_
      intro v hv
      exact absurd (Subsingleton.elim v 0) hv
    · have hH : (hsAdjoint Φ W).IsHermitian := (hΦ.toHsAdjoint hW.posSemidef).isHermitian
      refine PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ RCLike.pos_iff.mpr
        ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
      let Pv : Matrix n n ℂ := Matrix.of fun i j ↦ v i * star (v j)
      have hPv_psd : Pv.PosSemidef := by
        rw [posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext i j; simp [Pv, mul_comm], fun w ↦ ?_⟩
        have hquad : star w ⬝ᵥ (Pv *ᵥ w) =
            (∑ i : n, star (w i) * v i) * star (∑ j : n, star (w j) * v j) := by
          simp only [dotProduct, mulVec, Pv, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
            star_sum, star_mul, star_star, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hquad, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow (K := ℂ)]
        exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)
      have hPv_ne : Pv ≠ 0 := by
        obtain ⟨k, hk⟩ : ∃ k : n, v k ≠ 0 := by
          by_contra hnone; push Not at hnone; exact hv (funext hnone)
        intro h0
        have hkk : Pv k k = 0 := by simpa only [Matrix.zero_apply] using congrFun (congrFun h0 k) k
        have hkk' : v k * star (v k) = 0 := by simpa only [Pv, Matrix.of_apply] using hkk
        rcases mul_eq_zero.mp hkk' with hk0 | hsk0
        · exact hk hk0
        · exact hk (star_eq_zero.mp hsk0)
      have hΦPv_ne : Φ Pv ≠ 0 := fun h0 ↦ hPv_ne (hfaith hPv_psd h0)
      have hquad : star v ⬝ᵥ (hsAdjoint Φ W *ᵥ v) = (W * Φ Pv).trace := by
        rw [← hΦ.trace_hsAdjoint_mul W Pv]
        simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Pv,
          Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hquad]
      exact posDef_re_trace_mul_pos (hΦ hPv_psd) hΦPv_ne hW

/-- **Theorem 1.2 (`\label{newmon}`, faithful positive unital maps)**: when `\Phi` annihilates no
nonzero positive semidefinite matrix, Theorem 1.2 holds unconditionally for every
`Y : Matrix m m \mathbb{C}` with `Y.PosDef`. -/
theorem liebMonotonicity_of_faithful {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsPositiveLinearMap Φ)
    (hu : IsUnitalLinearMap Φ)
    (hfaith : ∀ ⦃A : Matrix n n ℂ⦄, A.PosSemidef → Φ A = 0 → A = 0)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {Y : Matrix m m ℂ} (hY : Y.PosDef) :
    RCLike.re (NormedSpace.exp (Φ H + cfc Real.log Y)).trace ≤
      RCLike.re (NormedSpace.exp (H + cfc Real.log (hsAdjoint Φ Y))).trace :=
  liebMonotonicity_of_posDef hΦ hu hH hY ((forall_posDef_hsAdjoint_iff hΦ).mpr hfaith Y hY)

/-- **Theorem 1.2 (`\label{newmon}`, unconditional regularized repair)**: for EVERY positive unital
linear map `\Phi : Matrix n n \mathbb{C} \to_{\mathbb{C}} Matrix m m \mathbb{C}`, EVERY
Hermitian `H`, EVERY `Y.PosDef`, and EVERY `\varepsilon > 0`,
`(hsAdjoint \Phi Y + \varepsilon \cdot 1)` is positive definite and
`re Tr(exp (\Phi H + log Y)) \le re Tr(exp (H + log (hsAdjoint \Phi Y + \varepsilon \cdot 1)))`.
-/
theorem liebMonotonicity_add_smul_one {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsPositiveLinearMap Φ)
    (hu : IsUnitalLinearMap Φ) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {Y : Matrix m m ℂ} (hY : Y.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (hsAdjoint Φ Y + ε • (1 : Matrix n n ℂ)).PosDef ∧
      RCLike.re (NormedSpace.exp (Φ H + cfc Real.log Y)).trace ≤
        RCLike.re (NormedSpace.exp (H + cfc Real.log (hsAdjoint Φ Y + ε • 1))).trace := by
  have hΦY_psd : (hsAdjoint Φ Y).PosSemidef := hΦ.toHsAdjoint hY.posSemidef
  have hΦY_reg : (hsAdjoint Φ Y + ε • (1 : Matrix n n ℂ)).PosDef := by
    simpa only [add_comm] using (PosDef.one.smul hε).add_posSemidef hΦY_psd
  refine ⟨hΦY_reg, ?_⟩
  rcases isEmpty_or_nonempty m with hm | hm
  · have hLHS0 : RCLike.re (NormedSpace.exp (Φ H + cfc Real.log Y)).trace = 0 := by
      simp [Matrix.trace]
    rw [hLHS0]
    have hRHS_herm : (H + cfc Real.log (hsAdjoint Φ Y + ε • 1)).IsHermitian :=
      hH.add (isHermitian_iff_isSelfAdjoint.mpr
        (cfc_predicate Real.log (hsAdjoint Φ Y + ε • 1)))
    exact hRHS_herm.re_trace_exp_nonneg
  have hn : Nonempty n := nonempty_dom_of_isUnital hu
  have hΦH : (Φ H).IsHermitian := hΦ.isHermitian hH
  have hLHS_herm : (Φ H + cfc Real.log Y).IsHermitian :=
    hΦH.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Y))
  have hRHS_herm : (H + cfc Real.log (hsAdjoint Φ Y + ε • 1)).IsHermitian :=
    hH.add (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (hsAdjoint Φ Y + ε • 1)))
  have hlog_le : Real.log (RCLike.re (NormedSpace.exp (Φ H + cfc Real.log Y)).trace) ≤
      Real.log (RCLike.re (NormedSpace.exp (H + cfc Real.log (hsAdjoint Φ Y + ε • 1))).trace) := by
    rw [gibbsVariational_add_log_eq_sSup hΦH hY]
    let Mmix : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)
    have hMmix_dm : Mmix.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
    refine csSup_le ⟨_, ⟨Mmix, hMmix_dm, rfl⟩⟩ ?_
    rintro v ⟨W, hW, rfl⟩
    have hW'_dm : (hsAdjoint Φ W).IsDensityMatrix :=
      hΦ.hsAdjoint_maps_isDensityMatrix_of_isUnital hu hW
    have htr_adj : RCLike.re (W * Φ H).trace = RCLike.re (hsAdjoint Φ W * H).trace := by
      rw [← hΦ.trace_hsAdjoint_mul W H]
    have hreg := relativeEntropy_add_smul_one_le_all hW'_dm.posSemidef hΦY_psd hε
    have hdpi := relativeEntropy_map_le_of_isPositive_isTracePreserving hΦ.toHsAdjoint
      ((isTracePreservingLinearMap_hsAdjoint_iff Φ).mpr hu) hW.posSemidef hY.posSemidef
    have hcomb := hreg.trans hdpi
    rw [relativeEntropy_eq_toReal_of_posDef hΦY_reg (hsAdjoint Φ W),
      relativeEntropy_eq_toReal_of_posDef hY W, EReal.coe_le_coe_iff] at hcomb
    have hgibbs := gibbsVariational_add_log_le hH hΦY_reg hW'_dm
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log hLHS_herm.re_trace_exp_pos, Real.exp_log hRHS_herm.re_trace_exp_pos] at hexp

/-- **Theorem 1.2 (`\label{newmon}`, unconditional infimum limit form)**: for every positive unital
linear map `\Phi`, Hermitian `H`, and positive definite `Y`, `re Tr(exp (\Phi H + log Y))` is
bounded above by the infimum over `\varepsilon > 0` of
`re Tr(exp (H + log (hsAdjoint \Phi Y + \varepsilon \cdot 1)))`. -/
theorem liebMonotonicity_le_sInf_add_smul_one {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsPositiveLinearMap Φ)
    (hu : IsUnitalLinearMap Φ) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {Y : Matrix m m ℂ} (hY : Y.PosDef) :
    RCLike.re (NormedSpace.exp (Φ H + cfc Real.log Y)).trace ≤
      sInf {v : ℝ | ∃ ε : ℝ, 0 < ε ∧
        v = RCLike.re (NormedSpace.exp (H + cfc Real.log (hsAdjoint Φ Y + ε • 1))).trace} := by
  have hne : {v : ℝ | ∃ ε : ℝ, 0 < ε ∧
      v = RCLike.re (NormedSpace.exp (H + cfc Real.log (hsAdjoint Φ Y + ε • 1))).trace}.Nonempty :=
    ⟨_, 1, one_pos, rfl⟩
  refine le_csInf hne ?_
  rintro v ⟨ε, hε, rfl⟩
  exact (liebMonotonicity_add_smul_one hΦ hu hH hY hε).2

/-- A `ℂ`-linear map `\Phi : Matrix n n ℂ \to_{\mathbb{C}} Matrix m m ℂ` is a *Schwarz map* if
`(\Phi A)^* \Phi A \le \Phi(A^* A)` in the Loewner order for all `A` (`main.tex` L201). -/
def IsSchwarzLinearMap {n m : Type*} [Fintype n] [Fintype m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  ∀ A : Matrix n n ℂ, (Φ A)ᴴ * Φ A ≤ Φ (Aᴴ * A)

theorem isSchwarzLinearMap_def {n m : Type*} [Fintype n] [Fintype m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    IsSchwarzLinearMap Φ = ∀ A : Matrix n n ℂ, (Φ A)ᴴ * Φ A ≤ Φ (Aᴴ * A) := rfl

@[simp, grind =] theorem isSchwarzLinearMap_iff {n m : Type*} [Fintype n] [Fintype m]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} :
    IsSchwarzLinearMap Φ ↔ ∀ A : Matrix n n ℂ, (Φ A)ᴴ * Φ A ≤ Φ (Aᴴ * A) := Iff.rfl

/-- Every Schwarz linear map is positive (`main.tex` L203). -/
theorem isPositiveLinearMap_of_isSchwarz {n m : Type*} [Fintype n] [Fintype m]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsSchwarzLinearMap Φ) :
    IsPositiveLinearMap Φ := by
  classical
  intro B hB
  let S : Matrix n n ℂ := cfc Real.sqrt B
  have hS_herm : S.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt B)
  have hSS : Sᴴ * S = B := by
    rw [hS_herm.eq]
    dsimp only [S]
    rw [← cfc_mul Real.sqrt Real.sqrt B (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _)]
    conv_rhs => rw [← cfc_id' ℝ B hB.isHermitian.isSelfAdjoint]
    refine cfc_congr fun x hx ↦ ?_
    rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.mul_self_sqrt (hB.eigenvalues_nonneg i)
  have hdiff : (Φ B - (Φ S)ᴴ * Φ S).PosSemidef := by
    rw [← hSS]
    exact Matrix.le_iff.mp (hΦ S)
  simpa only [sub_add_cancel] using hdiff.add (posSemidef_conjTranspose_mul_self (Φ S))

/-- **Uhlmann–Carlen corollary (`main.tex` L200–204)**: Theorem 1.2 applies in particular to every
unital Schwarz map `\Phi`. -/
theorem liebMonotonicity_of_isSchwarz {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsSchwarzLinearMap Φ)
    (hu : IsUnitalLinearMap Φ) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {Y : Matrix m m ℂ} (hY : Y.PosDef) (hΦY : (hsAdjoint Φ Y).PosDef) :
    RCLike.re (NormedSpace.exp (Φ H + cfc Real.log Y)).trace ≤
      RCLike.re (NormedSpace.exp (H + cfc Real.log (hsAdjoint Φ Y))).trace :=
  liebMonotonicity_of_posDef (isPositiveLinearMap_of_isSchwarz hΦ) hu hH hY hΦY

end MonotonicityTheorem

/-! ### Section 2: Deduction of Lieb's Concavity Theorem via `\eqref{phiex}` -/

section LiebConcavityDeduction

/-- Carlen's `2 \times 2` block-diagonal embedding `\Phi(A) = \mathrm{diag}(A, A)`
(`main.tex` `\eqref{phiex}`, L173). -/
def diagEmbed (n : Type*) : Matrix n n ℂ →ₗ[ℂ] Matrix (n ⊕ n) (n ⊕ n) ℂ where
  toFun A := Matrix.fromBlocks A 0 0 A
  map_add' A₁ A₂ := by simp [Matrix.fromBlocks_add]
  map_smul' c A := by ext (i | i) (j | j) <;> simp

theorem diagEmbed_def (n : Type*) (A : Matrix n n ℂ) :
    diagEmbed n A = Matrix.fromBlocks A 0 0 A := rfl

@[simp] theorem diagEmbed_apply (n : Type*) (A : Matrix n n ℂ) :
    diagEmbed n A = Matrix.fromBlocks A 0 0 A := rfl

/-- `diagEmbed n` is a positive linear map. -/
theorem isPositiveLinearMap_diagEmbed (n : Type*) :
    IsPositiveLinearMap (diagEmbed n) := by
  intro A hA
  exact PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hA, hA⟩

/-- `diagEmbed n` is a unital linear map. -/
theorem isUnitalLinearMap_diagEmbed (n : Type*) [DecidableEq n] :
    IsUnitalLinearMap (diagEmbed n) :=
  isUnitalLinearMap_iff.mpr (by simp [Matrix.fromBlocks_one])

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hilbert–Schmidt adjoint of `diagEmbed n` sums the two diagonal blocks
(`main.tex` `\eqref{phiex}`, L174). -/
theorem hsAdjoint_diagEmbed (B : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    hsAdjoint (diagEmbed n) B = B.toBlocks₁₁ + B.toBlocks₂₂ := by
  let Ψ : Matrix (n ⊕ n) (n ⊕ n) ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun Y ↦ Y.toBlocks₁₁ + Y.toBlocks₂₂
      map_add' := fun Y₁ Y₂ ↦ by ext i j; simp [toBlocks₁₁, toBlocks₂₂]; ring
      map_smul' := fun c Y ↦ by ext i j; simp [toBlocks₁₁, toBlocks₂₂]; ring }
  have htr : ∀ (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) (X : Matrix n n ℂ),
      ((Ψ Y)ᴴ * X).trace = (Yᴴ * diagEmbed n X).trace := by
    intro Y X
    change ((Y.toBlocks₁₁ + Y.toBlocks₂₂)ᴴ * X).trace = (Yᴴ * Matrix.fromBlocks X 0 0 X).trace
    have hblk : (Y.toBlocks₁₁ + Y.toBlocks₂₂)ᴴ = (Yᴴ).toBlocks₁₁ + (Yᴴ).toBlocks₂₂ := by
      ext i j; simp [conjTranspose_apply, toBlocks₁₁, toBlocks₂₂]
    rw [hblk, add_mul, trace_add]
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks Yᴴ]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  have hΨ : hsAdjoint (diagEmbed n) = Ψ :=
    hsAdjoint_eq_of_trace_conjTranspose_mul_eq (diagEmbed n) Ψ htr
  exact LinearMap.congr_fun hΨ B

/-- On block-diagonal matrices `fromBlocks Y₁ 0 0 Y₂`, `hsAdjoint (diagEmbed n)` evaluates to
`Y₁ + Y₂` (`main.tex` `\eqref{phiex}`, L174). -/
@[simp] theorem hsAdjoint_diagEmbed_fromBlocks_diagonal (Y₁ Y₂ : Matrix n n ℂ) :
    hsAdjoint (diagEmbed n) (Matrix.fromBlocks Y₁ 0 0 Y₂) = Y₁ + Y₂ := by
  simp [hsAdjoint_diagEmbed]

/-- For positive definite blocks `Y₁, Y₂`, the matrix logarithm of `fromBlocks Y₁ 0 0 Y₂` is
`fromBlocks (log Y₁) 0 0 (log Y₂)`. -/
theorem cfc_log_fromBlocks_diagonal {Y₁ Y₂ : Matrix n n ℂ} (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) :
    cfc Real.log (Matrix.fromBlocks Y₁ 0 0 Y₂) =
      Matrix.fromBlocks (cfc Real.log Y₁) 0 0 (cfc Real.log Y₂) := by
  let L : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    Matrix.fromBlocks (cfc Real.log Y₁) 0 0 (cfc Real.log Y₂)
  have hL : L.IsHermitian := IsHermitian.fromBlocks
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Y₁))
    conjTranspose_zero
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Y₂))
  have hexpL : NormedSpace.exp L = Matrix.fromBlocks Y₁ 0 0 Y₂ := by
    dsimp only [L]
    rw [Matrix.exp_fromBlocks_diagonal, hY₁.exp_cfc_log, hY₂.exp_cfc_log]
  rw [← hexpL, hL.cfc_log_exp]

/-- **Superadditivity of Lieb's trace functional (`main.tex` L176–177)**, deduced directly from
Theorem 1.2 (`liebMonotonicity_of_posDef`) applied to `diagEmbed n` and `fromBlocks Y₁ 0 0 Y₂`. -/
theorem liebSuperadditive {H Y₁ Y₂ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) :
    RCLike.re (NormedSpace.exp (H + cfc Real.log Y₁)).trace +
      RCLike.re (NormedSpace.exp (H + cfc Real.log Y₂)).trace ≤
      RCLike.re (NormedSpace.exp (H + cfc Real.log (Y₁ + Y₂))).trace := by
  let Y : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks Y₁ 0 0 Y₂
  have hY : Y.PosDef := PosDef.fromBlocks_diagonal_iff.mpr ⟨hY₁, hY₂⟩
  have hΦY : (hsAdjoint (diagEmbed n) Y).PosDef := by
    simpa only [Y, hsAdjoint_diagEmbed_fromBlocks_diagonal] using hY₁.add_posSemidef hY₂.posSemidef
  have hmon := liebMonotonicity_of_posDef (isPositiveLinearMap_diagEmbed n)
    (isUnitalLinearMap_diagEmbed n) hH hY hΦY
  have hLHS : diagEmbed n H + cfc Real.log Y =
      Matrix.fromBlocks (H + cfc Real.log Y₁) 0 0 (H + cfc Real.log Y₂) := by
    simp only [Y, diagEmbed_apply, cfc_log_fromBlocks_diagonal hY₁ hY₂, Matrix.fromBlocks_add,
      add_zero]
  have htr : RCLike.re (NormedSpace.exp (diagEmbed n H + cfc Real.log Y)).trace =
      RCLike.re (NormedSpace.exp (H + cfc Real.log Y₁)).trace +
        RCLike.re (NormedSpace.exp (H + cfc Real.log Y₂)).trace := by
    rw [hLHS, Matrix.exp_fromBlocks_diagonal]
    simp [Matrix.trace, Fintype.sum_sum_type]
  simpa only [Y, htr, hsAdjoint_diagEmbed_fromBlocks_diagonal] using hmon

/-- **Positive homogeneity of degree one (`main.tex` L178)**: for any matrix `H`, positive
definite `Y`, and `t > 0`, `re Tr(exp (H + log (t \cdot Y))) = t \cdot re Tr(exp (H + log Y))`. -/
theorem re_trace_exp_add_cfc_log_smul (H : Matrix n n ℂ) {Y : Matrix n n ℂ}
    (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    RCLike.re (NormedSpace.exp (H + cfc Real.log (t • Y))).trace =
      t * RCLike.re (NormedSpace.exp (H + cfc Real.log Y)).trace := by
  have hexp_log_t : NormedSpace.exp (Real.log t • (1 : Matrix n n ℂ)) = t • (1 : Matrix n n ℂ) := by
    have hsc : (Real.log t • (1 : Matrix n n ℂ)).IsHermitian :=
      isHermitian_one.smul (IsSelfAdjoint.all (Real.log t))
    rw [← hsc.cfc_exp, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Real.exp_log ht,
      Algebra.algebraMap_eq_smul_one]
  have hlog_smul : cfc Real.log (t • Y) = Real.log t • (1 : Matrix n n ℂ) + cfc Real.log Y := by
    let Z : Matrix n n ℂ := Real.log t • (1 : Matrix n n ℂ) + cfc Real.log Y
    have hZ : Z.IsHermitian := (isHermitian_one.smul (IsSelfAdjoint.all (Real.log t))).add
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Y))
    have hcomm : Commute (Real.log t • (1 : Matrix n n ℂ)) (cfc Real.log Y) :=
      (Commute.one_left (cfc Real.log Y)).smul_left (Real.log t)
    have hexpZ : NormedSpace.exp Z = t • Y := by
      dsimp only [Z]
      rw [Matrix.exp_add_of_commute _ _ hcomm, hexp_log_t, hY.exp_cfc_log, smul_mul_assoc, one_mul]
    rw [← hexpZ, hZ.cfc_log_exp]
  have hcomm2 : Commute (Real.log t • (1 : Matrix n n ℂ)) (H + cfc Real.log Y) :=
    (Commute.one_left (H + cfc Real.log Y)).smul_left (Real.log t)
  rw [hlog_smul, show H + (Real.log t • (1 : Matrix n n ℂ) + cfc Real.log Y) =
      Real.log t • (1 : Matrix n n ℂ) + (H + cfc Real.log Y) by abel,
    Matrix.exp_add_of_commute _ _ hcomm2, hexp_log_t, smul_mul_assoc, one_mul, trace_smul,
    RCLike.smul_re]

/-- **Theorem 1.1 (`\label{L4}`, Lieb's Concavity Theorem, `main.tex` L150–156)**: for every
self-adjoint matrix `H : Matrix n n \mathbb{C}`, the function `Y \mapsto re Tr(\exp(H + \log Y))`
is concave on the positive definite cone `\{Y \mid Y.PosDef\}`, deduced from Theorem 1.2 via
`\eqref{phiex}` and positive homogeneity of degree one. -/
theorem liebConcavity {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {Y : Matrix n n ℂ | Y.PosDef}
      (fun Y ↦ RCLike.re (NormedSpace.exp (H + cfc Real.log Y)).trace) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun Y₁ hY₁ Y₂ hY₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hY₁ hY₂
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hsup := liebSuperadditive hH (hY₁.smul ha_pos) (hY₂.smul hb_pos)
  rw [re_trace_exp_add_cfc_log_smul H hY₁ ha_pos,
    re_trace_exp_add_cfc_log_smul H hY₂ hb_pos] at hsup
  simpa only [smul_eq_mul] using hsup

end LiebConcavityDeduction

/-! ### Section 3: Non-Vacuity Witnesses and `Fin 2` Erratum Counterexample -/

section Witnesses

private def mat2C (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2C_isHermitian {a d : ℝ} {b : ℂ} :
    (mat2C a b (star b) d).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2C, conjTranspose_apply]

private lemma mat2C_posDef {a d : ℝ} (b : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (mat2C a b b d).PosDef := by
  have hH : (mat2C a b b d).IsHermitian := by
    have heq : mat2C a b b d = mat2C a (b : ℂ) (star (b : ℂ)) d := by simp
    rw [heq]
    exact mat2C_isHermitian
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ RCLike.pos_iff.mpr
    ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩
  have hquad : RCLike.re (star x ⬝ᵥ (mat2C a b b d *ᵥ x)) =
      a * ((x 0).re ^ 2 + (x 0).im ^ 2) +
        2 * b * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
        d * ((x 1).re ^ 2 + (x 1).im ^ 2) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, mat2C, Matrix.of_apply, Pi.star_apply,
      map_add, RCLike.re_to_complex, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def]
    ring
  have hsq_id : a * RCLike.re (star x ⬝ᵥ (mat2C a b b d *ᵥ x)) =
      (a * (x 0).re + b * (x 1).re) ^ 2 + (a * (x 0).im + b * (x 1).im) ^ 2 +
        (a * d - b ^ 2) * ((x 1).re ^ 2 + (x 1).im ^ 2) := by
    rw [hquad]
    ring
  have hmul_pos : 0 < a * RCLike.re (star x ⬝ᵥ (mat2C a b b d *ᵥ x)) := by
    rw [hsq_id]
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      have h0sq : 0 < (x 0).re ^ 2 + (x 0).im ^ 2 := by
        by_contra hle
        push Not at hle
        have hre0 : (x 0).re = 0 := by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
        have him0 : (x 0).im = 0 := by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
        exact h0 (Complex.ext hre0 him0)
      have h1re : (x 1).re = 0 := by rw [h1, Complex.zero_re]
      have h1im : (x 1).im = 0 := by rw [h1, Complex.zero_im]
      rw [h1re, h1im]
      nlinarith [sq_pos_iff.mpr ha.ne']
    · have h1sq : 0 < (x 1).re ^ 2 + (x 1).im ^ 2 := by
        by_contra hle
        push Not at hle
        have hre1 : (x 1).re = 0 := by nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
        have him1 : (x 1).im = 0 := by nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
        exact h1 (Complex.ext hre1 him1)
      nlinarith [sq_nonneg (a * (x 0).re + b * (x 1).re),
        sq_nonneg (a * (x 0).im + b * (x 1).im), mul_pos hdet h1sq]
  exact (mul_pos_iff_of_pos_left ha).mp hmul_pos

/-- Joint non-commuting `Fin 2` witness for Theorem 1.2 (`liebMonotonicity_of_posDef`): the
complex transpose map `transposeLinearMap ℂ (Fin 2)` together with non-commuting Hermitian `H` and
positive definite `Y`. -/
theorem exists_liebMonotonicity_witness_fin_two :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (H Y : Matrix (Fin 2) (Fin 2) ℂ),
      IsPositiveLinearMap Φ ∧ IsUnitalLinearMap Φ ∧
      H.IsHermitian ∧ Y.PosDef ∧ (hsAdjoint Φ Y).PosDef ∧
      H * Y ≠ Y * H ∧ Φ H ≠ H ∧
      RCLike.re (NormedSpace.exp (Φ H + cfc Real.log Y)).trace ≤
        RCLike.re (NormedSpace.exp (H + cfc Real.log (hsAdjoint Φ Y))).trace := by
  let Φ := transposeLinearMap ℂ (Fin 2)
  let H := mat2C 0 Complex.I (-Complex.I) 1
  let Y := mat2C (2 : ℝ) (1 : ℝ) (1 : ℝ) (2 : ℝ)
  have hΦ : IsPositiveLinearMap Φ := isPositiveLinearMap_transposeLinearMap (Fin 2)
  have hu : IsUnitalLinearMap Φ := isUnitalLinearMap_transposeLinearMap (Fin 2)
  have hH : H.IsHermitian := by
    have heq : H = mat2C (0 : ℝ) Complex.I (star Complex.I) (1 : ℝ) := by simp [H]
    rw [heq]
    exact mat2C_isHermitian
  have hY : Y.PosDef := mat2C_posDef 1 (by norm_num) (by norm_num)
  have hadjY : hsAdjoint Φ Y = Y := by
    dsimp only [Φ]
    rw [hsAdjoint_transposeLinearMap, transposeLinearMap_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, mat2C]
  have hΦY : (hsAdjoint Φ Y).PosDef := by simpa only [hadjY] using hY
  have hcomm : H * Y ≠ Y * H := fun h ↦ by
    have him : (1 : ℝ) = -1 := by
      simpa [H, Y, mat2C, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg Complex.im (congrFun (congrFun h 0) 0)
    norm_num at him
  have hΦH : Φ H ≠ H := fun h ↦ by
    have him : (-1 : ℝ) = 1 := by
      simpa [Φ, H, mat2C] using congrArg Complex.im (congrFun (congrFun h 0) 1)
    norm_num at him
  exact ⟨Φ, H, Y, hΦ, hu, hH, hY, hΦY, hcomm, hΦH,
    liebMonotonicity_of_posDef hΦ hu hH hY hΦY⟩

/-- Joint non-commuting `Fin 2` witness for Theorem 1.1 (`liebConcavity`) with complex Hermitian
`H` and positive definite `Y₁, Y₂`. -/
theorem exists_liebConcavity_witness_fin_two :
    ∃ (H Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ),
      H.IsHermitian ∧ Y₁.PosDef ∧ Y₂.PosDef ∧ H * Y₁ ≠ Y₁ * H ∧
      (1 / 2 : ℝ) * RCLike.re (NormedSpace.exp (H + cfc Real.log Y₁)).trace +
        (1 / 2 : ℝ) * RCLike.re (NormedSpace.exp (H + cfc Real.log Y₂)).trace ≤
        RCLike.re
          (NormedSpace.exp (H + cfc Real.log ((1 / 2 : ℝ) • Y₁ + (1 / 2 : ℝ) • Y₂))).trace := by
  let H := mat2C 0 Complex.I (-Complex.I) 1
  let Y₁ := mat2C (2 : ℝ) (1 : ℝ) (1 : ℝ) (2 : ℝ)
  let Y₂ := mat2C (2 : ℝ) ((-1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) (2 : ℝ)
  have hH : H.IsHermitian := by
    have heq : H = mat2C (0 : ℝ) Complex.I (star Complex.I) (1 : ℝ) := by simp [H]
    rw [heq]
    exact mat2C_isHermitian
  have hY₁ : Y₁.PosDef := mat2C_posDef 1 (by norm_num) (by norm_num)
  have hY₂ : Y₂.PosDef := mat2C_posDef (-1) (by norm_num) (by norm_num)
  have hcomm : H * Y₁ ≠ Y₁ * H := fun h ↦ by
    have him : (1 : ℝ) = -1 := by
      simpa [H, Y₁, mat2C, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg Complex.im (congrFun (congrFun h 0) 0)
    norm_num at him
  refine ⟨H, Y₁, Y₂, hH, hY₁, hY₂, hcomm, ?_⟩
  simpa only [smul_eq_mul] using (liebConcavity hH).2 hY₁ hY₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- **Counterexample to `main.tex` L215 (`arXiv:2203.02789`)**: for the rank-1 positive unital
map `\Phi(A) = A_{00} \cdot I_2` on `Matrix (Fin 2) (Fin 2) \mathbb{C}` and the positive definite
density matrix `W = (1 / 2) \cdot I_2`, `\Phi^\dagger(W) = \mathrm{diag}(1, 0)` is NOT positive
definite (and likewise `\Phi^\dagger(I_2)` is singular). -/
theorem exists_hsAdjoint_not_posDef_counterexample_fin_two :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (W : Matrix (Fin 2) (Fin 2) ℂ),
      IsPositiveLinearMap Φ ∧ IsUnitalLinearMap Φ ∧
      W.IsDensityMatrix ∧ W.PosDef ∧ ¬ (hsAdjoint Φ W).PosDef := by
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun A ↦ A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      map_add' := fun A₁ A₂ ↦ by simp [add_smul]
      map_smul' := fun c A ↦ by simp [smul_smul] }
  have hΦ_pos : IsPositiveLinearMap Φ := by
    intro A hA
    have h00 : 0 ≤ star (Pi.single 0 (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single 0 (1 : ℂ)) :=
      (posSemidef_iff_dotProduct_mulVec.mp hA).2 (Pi.single 0 (1 : ℂ))
    have hdot : star (Pi.single 0 (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single 0 (1 : ℂ)) = A 0 0 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
    rw [hdot] at h00
    have hle := Complex.le_def.mp h00
    have hre : 0 ≤ (A 0 0).re := by simpa only [Complex.zero_re] using hle.1
    have hcoe : A 0 0 = ((A 0 0).re : ℂ) := Complex.ext rfl hle.2.symm
    have hsm : ((A 0 0).re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (A 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp [Complex.real_smul]
    change (A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef
    rw [hcoe, hsm]
    exact PosDef.one.posSemidef.smul hre
  have hΦ_unital : IsUnitalLinearMap Φ :=
    isUnitalLinearMap_iff.mpr (by simp [Φ])
  let W : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hW_dm : W.IsDensityMatrix := by
    simpa [W] using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hW_pd : W.PosDef := by
    simpa [W] using (posDef_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  refine ⟨Φ, W, hΦ_pos, hΦ_unital, hW_dm, hW_pd, fun hpd ↦ ?_⟩
  have hne : (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have hi : (1 : ℂ) = 0 := by simpa using congrFun h 1
    exact one_ne_zero hi
  have hpos := hpd.re_dotProduct_pos hne
  have h11 : hsAdjoint Φ W 1 1 = 0 := by
    rw [hsAdjoint_apply_entry]
    have hzero : Φ (Matrix.single 1 1 (1 : ℂ)) = 0 := by
      ext i j; simp [Φ]
    rw [hzero, conjTranspose_zero, zero_mul, trace_zero]
  have hdot : (star (Pi.single 1 (1 : ℂ)) ⬝ᵥ (hsAdjoint Φ W *ᵥ Pi.single 1 (1 : ℂ))) = 0 := by
    simp [h11]
  rw [hdot, map_zero] at hpos
  exact lt_irrefl 0 hpos

end Witnesses

end Papers.arxiv_2203_02789
