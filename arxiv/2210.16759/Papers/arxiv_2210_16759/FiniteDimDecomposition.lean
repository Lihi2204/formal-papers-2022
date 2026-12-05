module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v1), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2210_16759.PolarNormal
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Finite-Dimensional Eigenblock Decomposition of Normal Pseudo-Unitary Operators

Spectral decomposition of `polarE T`, `polarB T`, and `polarC T` when $K = \mathbb{C}^n$
(`EuclideanSpace ℂ (Fin n)`), together with the eigenblock intertwining characterization of normal
and non-unitary normal pseudo-unitary operators (`\label{h}`), the reducing orthogonal direct-sum
decomposition (`\label{e}`), and the $2k_i \times 2k_i$ block matrix formula (`\label{c2}`) for
`arXiv:2210.16759v1`.

## Main declarations
* `eigvalGtOneFinset`, `finDimIndexCount`, `finDimEigVal`, `finDimDelta`, `finDimEigSpaceK`,
  `finDimActiveSpaceK`, `finDimRangeM`, `finDimIsoM`, `finDimBasisM`
* `IsPseudoUnitary.isStarNormal_iff_eigenblock_intertwining`,
  `IsPseudoUnitary.isNonUnitaryNormal_iff_eigenblock_intertwining`,
  `isNonUnitaryNormal_eigenblock_counterexample`
* `finDimBlockSubmodule`, `finDimRemHSubmodule`, `finDimRemKSubmodule`,
  `IsPseudoUnitary.isReducing_finDimBlockSubmodule`,
  `IsPseudoUnitary.isReducing_finDimRemHSubmodule`,
  `IsPseudoUnitary.isReducing_finDimRemKSubmodule`,
  `IsPseudoUnitary.iSup_finDimBlockSubmodule_sup_rem_eq_top`
* `finDimBlockBasis`, `IsPseudoUnitary.toMatrix_restrict_finDimBlockSubmodule`

## Source correspondence
* Remark `\label{r6}` (`main.tex` lines 398–480): `IsPseudoUnitary.one_le_eigenvalue_polarE`,
  `eigvalGtOneFinset`, `finDimIndexCount`, `finDimEigVal`, `finDimDelta`, `finDimEigSpaceK`,
  `finDimActiveSpaceK`, `finDimRangeM`, `finDimIsoM`, `finDimBasisM`,
  `IsPseudoUnitary.apply_polarE_of_mem_finDimEigSpaceK`,
  `IsPseudoUnitary.apply_polarB_of_mem_finDimRangeM`, `IsPseudoUnitary.finrank_range_polarC`.
* Proposition `\label{h}` (`main.tex` lines 119–128, 496–503):
  `IsPseudoUnitary.isStarNormal_iff_eigenblock_intertwining`,
  `IsPseudoUnitary.isNonUnitaryNormal_iff_eigenblock_intertwining`,
  `IsPseudoUnitary.forall_polarU_polarC_eq_iff_toMatrix_eq`,
  `isNonUnitaryNormal_eigenblock_counterexample`.
* Corollary `\label{e}` (`main.tex` lines 504–570): `finDimBlockSubmodule`,
  `finDimRemHSubmodule`, `finDimRemKSubmodule`,
  `IsPseudoUnitary.iSup_finDimBlockSubmodule_sup_rem_eq_top`,
  `IsPseudoUnitary.isReducing_finDimBlockSubmodule`,
  `IsPseudoUnitary.isReducing_finDimRemHSubmodule`,
  `IsPseudoUnitary.isReducing_finDimRemKSubmodule`.
* Corollary `\label{c2}` (`main.tex` lines 571–598): `finDimBlockBasis`,
  `IsPseudoUnitary.toMatrix_restrict_finDimBlockSubmodule`.

## Formalization notes
Proposition `\label{h}` (`main.tex` lines 119–128, 496–503) requires the non-unitarity condition
`polarC T ≠ 0` (`k > 0`) for the converse direction, witnessed by
`isNonUnitaryNormal_eigenblock_counterexample` (`README.md#formalization-notes` Note 3).
-/

public section

open ContinuousLinearMap Submodule
open scoped InnerProductSpace InnerProduct Matrix

namespace Papers.arxiv_2210_16759

noncomputable section

local notation "L[" X ", " Y "]" => X →L[ℂ] Y
local notation "Lp₂[" H ", " K "]" => WithLp 2 (H × K)
local notation "End₂[" H ", " K "]" => WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)

/-! ### 1. Eigenvalue bounds and `1`-eigenspaces of `polarE` and `polarB` -/
section PolarBounds
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

@[simp] private lemma clm_one_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (1 : L[E, E]) x = x := rfl

/-- Quadratic norm identity `‖E z‖² - ‖C z‖² = ‖z‖²` from `E² - C† C = I`. -/
theorem IsPseudoUnitary.norm_polarE_apply_sq_sub_norm_polarC_apply_sq
    {T : End₂[H, K]} (hT : IsPseudoUnitary T) (z : K) :
    ‖polarE T z‖ ^ 2 - ‖polarC T z‖ ^ 2 = ‖z‖ ^ 2 := by
  have h0 := congr(RCLike.re ⟪$(hT.polarE_sq_sub_adj_polarC) z, z⟫_ℂ)
  simp only [sub_apply, comp_apply, clm_one_apply, inner_sub_left, map_sub] at h0
  have h1 : ⟪polarE T (polarE T z), z⟫_ℂ = ⟪polarE T z, polarE T z⟫_ℂ := by
    rw [← adjoint_inner_left (polarE T), adjoint_polarE]
  have h2 : ⟪((polarC T)†) (polarC T z), z⟫_ℂ = ⟪polarC T z, polarC T z⟫_ℂ :=
    adjoint_inner_left (polarC T) z (polarC T z)
  rw [h1, h2] at h0; simpa only [inner_self_eq_norm_sq] using h0

/-- Quadratic norm identity `‖B h‖² - ‖C† h‖² = ‖h‖²` from `B² - C C† = I`. -/
theorem IsPseudoUnitary.norm_polarB_apply_sq_sub_norm_adjoint_polarC_apply_sq
    {T : End₂[H, K]} (hT : IsPseudoUnitary T) (h : H) :
    ‖polarB T h‖ ^ 2 - ‖((polarC T)†) h‖ ^ 2 = ‖h‖ ^ 2 := by
  have h0 := congr(RCLike.re ⟪$(hT.polarB_sq_sub_polarC_adj) h, h⟫_ℂ)
  simp only [sub_apply, comp_apply, clm_one_apply, inner_sub_left, map_sub] at h0
  have h1 : ⟪polarB T (polarB T h), h⟫_ℂ = ⟪polarB T h, polarB T h⟫_ℂ := by
    rw [← adjoint_inner_left (polarB T), adjoint_polarB]
  have h2 : ⟪polarC T (((polarC T)†) h), h⟫_ℂ = ⟪((polarC T)†) h, ((polarC T)†) h⟫_ℂ :=
    (adjoint_inner_right (polarC T) (((polarC T)†) h) h).symm
  rw [h1, h2] at h0; simpa only [inner_self_eq_norm_sq] using h0

/-- Lower bound `‖z‖ ≤ ‖polarE T z‖` for every pseudo-unitary `T`. -/
theorem IsPseudoUnitary.norm_le_norm_polarE_apply {T : End₂[H, K]} (hT : IsPseudoUnitary T)
    (z : K) : ‖z‖ ≤ ‖polarE T z‖ := by
  have h := hT.norm_polarE_apply_sq_sub_norm_polarC_apply_sq z
  have hc : 0 ≤ ‖polarC T z‖ ^ 2 := sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma one_le_of_sq_sub_eq_one {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {P : L[E, E]} {X : L[E, F]} (hP : P.IsPositive)
    (hsq : P ∘L P - X† ∘L X = 1) : (1 : L[E, E]) ≤ P := by
  have hsp1 : IsStrictlyPositive (1 : L[E, E]) :=
    ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr isPositive_one, isUnit_one⟩
  have h1P : IsStrictlyPositive ((1 : L[E, E]) + P) :=
    hsp1.add_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hP)
  obtain ⟨u, hu⟩ := h1P.isUnit; let S : L[E, E] := (↑u⁻¹ : L[E, E])
  have hP_sa : P† = P := hP.isSelfAdjoint.adjoint_eq
  have hS_mul : S * ((1 : L[E, E]) + P) = 1 := by rw [← hu]; exact u.inv_mul
  have hmul_S : ((1 : L[E, E]) + P) * S = 1 := by rw [← hu]; exact u.mul_inv
  have hS_sa : S† = S := by
    have hadj := congrArg ContinuousLinearMap.adjoint hS_mul
    change (S ∘L ((1 : L[E, E]) + P))† = (1 : L[E, E])† at hadj
    rw [adjoint_comp, map_add, adjoint_one, hP_sa] at hadj
    calc S† = (S * ((1 : L[E, E]) + P)) * S† := by rw [hS_mul, one_mul]
      _ = S * (((1 : L[E, E]) + P) ∘L S†) := mul_assoc _ _ _
      _ = S := by rw [hadj, mul_one]
  have hfac : P - 1 = S * ((P * P - 1) + (P * P - 1) + (P - 1) * (1 + P) * (P - 1)) * S := by
    have hexp : ((1 : L[E, E]) + P) * (P - 1) * ((1 : L[E, E]) + P) =
        (P * P - 1) + (P * P - 1) + (P - 1) * (1 + P) * (P - 1) := by
      simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg]; abel
    rw [← hexp]
    calc P - 1 = (S * (1 + P)) * (P - 1) * ((1 + P) * S) := by
          rw [hS_mul, hmul_S, one_mul, mul_one]
      _ = S * ((1 + P) * (P - 1) * (1 + P)) * S := by simp only [mul_assoc]
  rw [le_def]
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨hP.isSelfAdjoint.sub (IsSelfAdjoint.one L[E, E]), fun z ↦ ?_⟩
  have hP2_sub : P * P - 1 = X† ∘L X := by change P ∘L P - 1 = X† ∘L X; rw [← hsq]; abel
  have hrew : (P - 1) z = S ((X† ∘L X) (S z)) +
      S ((X† ∘L X) (S z)) + S ((P - 1) (((1 : L[E, E]) + P) ((P - 1) (S z)))) := by
    have h0 := congr($hfac z); rw [hP2_sub] at h0
    simpa only [mul_apply_eq_comp, comp_apply, add_apply, map_add] using h0
  have hPm1_sa : (P - 1)† = P - 1 := by rw [map_sub, hP_sa, adjoint_one]
  rw [reApplyInnerSelf_apply, hrew, inner_add_left, inner_add_left, map_add, map_add]
  have ht1 : 0 ≤ RCLike.re ⟪S ((X† ∘L X) (S z)), z⟫_ℂ := by
    rw [← adjoint_inner_right S, hS_sa, comp_apply, adjoint_inner_left X, inner_self_eq_norm_sq]
    exact sq_nonneg _
  have ht2 : 0 ≤ RCLike.re ⟪S ((P - 1) (((1 : L[E, E]) + P) ((P - 1) (S z)))), z⟫_ℂ := by
    rw [← adjoint_inner_right S, hS_sa, ← adjoint_inner_right (P - 1), hPm1_sa]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp h1P.nonneg).re_inner_nonneg_left _
  linarith

private lemma fixed_of_pos_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : L[E, E]} (hP : P.IsPositive) {x : E} (hx : P (P x) = x) : P x = x := by
  set w : E := P x - x
  have hpos := hP.re_inner_nonneg_left w
  have hPw : P w + w = 0 := by simp only [w, map_sub, hx]; abel
  have hsum : RCLike.re ⟪P w, w⟫_ℂ + ‖w‖ ^ 2 = 0 := by
    have h0 : RCLike.re ⟪P w + w, w⟫_ℂ = 0 := by rw [hPw, inner_zero_left, map_zero]
    rwa [inner_add_left, map_add, inner_self_eq_norm_sq] at h0
  have hw0 : ‖w‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw0))

/-- Quadratic form bound `‖z‖² ≤ Re ⟪polarE T z, z⟫_ℂ` for every pseudo-unitary `T`. -/
theorem IsPseudoUnitary.norm_sq_le_re_inner_polarE {T : End₂[H, K]} (hT : IsPseudoUnitary T)
    (z : K) : ‖z‖ ^ 2 ≤ RCLike.re ⟪polarE T z, z⟫_ℂ := by
  have hpos := (one_le_of_sq_sub_eq_one (isPositive_polarE T)
    hT.polarE_sq_sub_adj_polarC).re_inner_nonneg_left z
  simp only [sub_apply, clm_one_apply, inner_sub_left, map_sub, inner_self_eq_norm_sq] at hpos
  linarith

/-- Every real eigenvalue `a` of `polarE T` satisfies `1 ≤ a` (`main.tex` line 401). -/
theorem IsPseudoUnitary.one_le_eigenvalue_polarE {T : End₂[H, K]} (hT : IsPseudoUnitary T)
    {a : ℝ} (ha : Module.End.HasEigenvalue (polarE T : Module.End ℂ K) (a : ℂ)) : 1 ≤ a := by
  obtain ⟨z, hz_mem, hz_ne⟩ := ha.exists_hasEigenvector
  have hz : polarE T z = (a : ℂ) • z := Module.End.mem_eigenspace_iff.mp hz_mem
  have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  have hre := hT.norm_sq_le_re_inner_polarE z
  rw [hz, inner_smul_left, Complex.conj_ofReal, RCLike.re_eq_complex_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq] at hre
  nlinarith

/-- The `1`-eigenspace of `polarE T` equals `ker (polarC T)`. -/
theorem IsPseudoUnitary.eigenspace_polarE_one_eq_ker_polarC
    {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    Module.End.eigenspace (polarE T : Module.End ℂ K) 1 =
      LinearMap.ker (polarC T : K →ₗ[ℂ] H) := by
  ext z; simp only [Module.End.mem_eigenspace_iff, coe_coe, one_smul, LinearMap.mem_ker]
  refine ⟨fun hz ↦ ?_, fun hz ↦ fixed_of_pos_sq_eq (isPositive_polarE T) ?_⟩
  · have h := hT.norm_polarE_apply_sq_sub_norm_polarC_apply_sq z; rw [hz] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · have h0 := congr($(hT.polarE_sq_sub_adj_polarC) z)
    simpa only [sub_apply, comp_apply, clm_one_apply, hz, map_zero, sub_zero] using h0

/-- Vectors in `(LinearMap.range (polarC T))ᗮ` lie in `ker ((polarC T)†)` (`\label{eq:30}`). -/
theorem adjoint_polarC_apply_of_mem_orthogonal_range
    {T : End₂[H, K]} {h : H} (hh : h ∈ (LinearMap.range (polarC T : K →ₗ[ℂ] H))ᗮ) :
    ((polarC T)†) h = 0 := by
  refine ext_inner_right ℂ fun z ↦ ?_
  rw [adjoint_inner_left, inner_zero_left]
  exact (Submodule.mem_orthogonal' _ _).mp hh (polarC T z) ⟨z, rfl⟩

/-- Every vector in `(LinearMap.range (polarC T))ᗮ` is fixed by `polarB T` (`\label{eq:31}`). -/
theorem IsPseudoUnitary.apply_polarB_of_mem_orthogonal_range
    {T : End₂[H, K]} (hT : IsPseudoUnitary T)
    {h : H} (hh : h ∈ (LinearMap.range (polarC T : K →ₗ[ℂ] H))ᗮ) :
    polarB T h = h := by
  refine fixed_of_pos_sq_eq (isPositive_polarB T) ?_
  have h0 := congr($(hT.polarB_sq_sub_polarC_adj) h)
  simpa only [sub_apply, comp_apply, clm_one_apply,
    adjoint_polarC_apply_of_mem_orthogonal_range hh, map_zero, sub_zero] using h0

end PolarBounds

/-! ### 2. Finite-dimensional spectral decomposition for $K = \mathbb{C}^n$ (`\label{r6}`) -/
section FiniteDimSetup
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

private lemma eq_orthogonal_of_ortho_sup_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A B : Submodule ℂ E} (hAB : A ⟂ B) (hsup : A ⊔ B = ⊤) :
    A = Bᗮ := by
  refine le_antisymm hAB ?_
  have h1 : Bᗮ = (A ⊔ B) ⊓ Bᗮ := by rw [hsup, top_inf_eq]
  have h2 : (A ⊔ B) ⊓ Bᗮ = A ⊔ B ⊓ Bᗮ := sup_inf_assoc_of_le B hAB
  have h3 : A ⊔ B ⊓ Bᗮ = A := by rw [B.inf_orthogonal_eq_bot, sup_bot_eq]
  exact (h1.trans (h2.trans h3)).le

/-- `polarE T` is symmetric as a linear endomorphism of `EuclideanSpace ℂ (Fin n)`. -/
lemma isSymmetric_polarE (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    (polarE T : Module.End ℂ (EuclideanSpace ℂ (Fin n))).IsSymmetric := fun x y ↦ by
  calc ⟪(polarE T : Module.End ℂ (EuclideanSpace ℂ (Fin n))) x, y⟫_ℂ = ⟪polarE T x, y⟫_ℂ := rfl
    _ = ⟪x, ((polarE T)†) y⟫_ℂ := (adjoint_inner_right (polarE T) x y).symm
    _ = ⟪x, (polarE T : Module.End ℂ (EuclideanSpace ℂ (Fin n))) y⟫_ℂ := by
          rw [adjoint_polarE]; rfl

/-- The finite set of distinct real eigenvalues `a > 1` of `polarE T`. -/
def eigvalGtOneFinset (T : End₂[H, EuclideanSpace ℂ (Fin n)]) : Finset ℝ :=
  (Finset.univ.image
    ((isSymmetric_polarE T).eigenvalues finrank_euclideanSpace_fin)).filter (1 < ·)

lemma eigvalGtOneFinset_def (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    eigvalGtOneFinset T = (Finset.univ.image
      ((isSymmetric_polarE T).eigenvalues finrank_euclideanSpace_fin)).filter (1 < ·) := by rfl

@[simp, grind =]
lemma mem_eigvalGtOneFinset_iff {T : End₂[H, EuclideanSpace ℂ (Fin n)]} {a : ℝ} :
    a ∈ eigvalGtOneFinset T ↔
      1 < a ∧ Module.End.HasEigenvalue (polarE T : Module.End ℂ (EuclideanSpace ℂ (Fin n)))
        (a : ℂ) := by
  rw [eigvalGtOneFinset_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨⟨j, _, hj⟩, ha⟩ ↦ ⟨ha, hj ▸ (isSymmetric_polarE T).hasEigenvalue_eigenvalues
    finrank_euclideanSpace_fin j⟩, fun ⟨ha, hev⟩ ↦ ⟨?_, ha⟩⟩
  obtain ⟨j, hj⟩ := (isSymmetric_polarE T).exists_eigenvalues_eq finrank_euclideanSpace_fin hev
  exact ⟨j, Finset.mem_univ j, Complex.ofReal_injective hj⟩

/-- Number $l$ of distinct eigenvalues `a_i > 1` of `polarE T`. -/
def finDimIndexCount (T : End₂[H, EuclideanSpace ℂ (Fin n)]) : ℕ := (eigvalGtOneFinset T).card

lemma finDimIndexCount_def (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    finDimIndexCount T = (eigvalGtOneFinset T).card := by rfl

/-- Increasing enumeration $a_1 < \dots < a_l$ of the eigenvalues `a_i > 1` of `polarE T`. -/
def finDimEigVal (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) : ℝ :=
  (eigvalGtOneFinset T).orderEmbOfFin (finDimIndexCount_def T).symm i

lemma finDimEigVal_def (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    finDimEigVal T i = (eigvalGtOneFinset T).orderEmbOfFin (finDimIndexCount_def T).symm i := by
  rfl

/-- Singular-value parameter $\delta_i = \sqrt{a_i^2 - 1} > 0$ (`\label{eq:39}`). -/
def finDimDelta (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) : ℝ :=
  Real.sqrt (finDimEigVal T i ^ 2 - 1)

lemma finDimDelta_def (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    finDimDelta T i = Real.sqrt (finDimEigVal T i ^ 2 - 1) := by rfl

/-- Eigenspace $K_i = \ker(E - a_i I) \subseteq \mathbb{C}^n$ (`\label{eq:28}`). -/
def finDimEigSpaceK (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  Module.End.eigenspace (polarE T : Module.End ℂ (EuclideanSpace ℂ (Fin n)))
    (finDimEigVal T i : ℂ)

lemma finDimEigSpaceK_def (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    finDimEigSpaceK T i = Module.End.eigenspace
      (polarE T : Module.End ℂ (EuclideanSpace ℂ (Fin n))) (finDimEigVal T i : ℂ) := by rfl

/-- Active subspace $K' = \bigoplus_{i=1}^l K_i \subseteq \mathbb{C}^n$ (`\label{eq:33}`). -/
def finDimActiveSpaceK (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) := ⨆ i, finDimEigSpaceK T i

lemma finDimActiveSpaceK_def (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    finDimActiveSpaceK T = ⨆ i, finDimEigSpaceK T i := by rfl

/-- Image subspace $M_i = C(K_i) \subseteq H$ (`\label{eq:32}`). -/
def finDimRangeM (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    Submodule ℂ H :=
  Submodule.map (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) (finDimEigSpaceK T i)

lemma finDimRangeM_def (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    finDimRangeM T i =
      Submodule.map (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) (finDimEigSpaceK T i) := by rfl

lemma finDimEigVal_mem_eigvalGtOneFinset (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (i : Fin (finDimIndexCount T)) : finDimEigVal T i ∈ eigvalGtOneFinset T := by
  rw [finDimEigVal_def]; exact Finset.orderEmbOfFin_mem _ _ i

/-- Every active eigenvalue satisfies $a_i > 1$ (`\label{eq:28}`). -/
theorem one_lt_finDimEigVal (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (i : Fin (finDimIndexCount T)) : 1 < finDimEigVal T i :=
  (mem_eigvalGtOneFinset_iff.mp (finDimEigVal_mem_eigvalGtOneFinset T i)).1

/-- The active eigenvalues $a_1 < \dots < a_l$ are strictly increasing. -/
theorem strictMono_finDimEigVal (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    StrictMono (finDimEigVal T) :=
  ((eigvalGtOneFinset T).orderEmbOfFin (finDimIndexCount_def T).symm).strictMono

/-- Distinct indices give distinct active eigenvalues $a_i \ne a_j$. -/
theorem finDimEigVal_injective (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    Function.Injective (finDimEigVal T) := (strictMono_finDimEigVal T).injective

/-- Positivity $\delta_i > 0$ (`\label{eq:26}`). -/
theorem pos_finDimDelta (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (i : Fin (finDimIndexCount T)) : 0 < finDimDelta T i := by
  have ha := one_lt_finDimEigVal T i; rw [finDimDelta_def, Real.sqrt_pos]; nlinarith

/-- Quadratic relation $a_i^2 = 1 + \delta_i^2$ (`\label{eq:39}`). -/
theorem finDimEigVal_sq_eq_one_add_delta_sq (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (i : Fin (finDimIndexCount T)) : finDimEigVal T i ^ 2 = 1 + finDimDelta T i ^ 2 := by
  have ha := one_lt_finDimEigVal T i; rw [finDimDelta_def, Real.sq_sqrt (by nlinarith)]; ring

/-- `polarE T` acts as scalar multiplication by $a_i$ on $K_i$ (`\label{eq:28}`). -/
theorem apply_polarE_of_mem_finDimEigSpaceK {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    {i : Fin (finDimIndexCount T)} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ finDimEigSpaceK T i) : polarE T z = (finDimEigVal T i : ℂ) • z := by
  rwa [finDimEigSpaceK_def, Module.End.mem_eigenspace_iff] at hz

/-- Each eigenspace $K_i$ is nonzero (`\label{r6}`). -/
theorem finDimEigSpaceK_ne_bot (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (i : Fin (finDimIndexCount T)) : finDimEigSpaceK T i ≠ ⊥ := by
  rw [finDimEigSpaceK_def, ← Module.End.hasEigenvalue_iff]
  exact (mem_eigvalGtOneFinset_iff.mp (finDimEigVal_mem_eigvalGtOneFinset T i)).2

/-- Each eigenspace $K_i$ has positive dimension $k_i > 0$. -/
theorem finrank_finDimEigSpaceK_pos (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (i : Fin (finDimIndexCount T)) : 0 < Module.finrank ℂ (finDimEigSpaceK T i) :=
  Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (finDimEigSpaceK_ne_bot T i))

/-- Distinct eigenspaces $K_i$ and $K_j$ ($i \ne j$) are mutually orthogonal (`\label{r6}`). -/
theorem orthogonal_finDimEigSpaceK (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    {i j : Fin (finDimIndexCount T)} (hij : i ≠ j) :
    finDimEigSpaceK T i ⟂ finDimEigSpaceK T j := by
  rw [finDimEigSpaceK_def, finDimEigSpaceK_def]
  exact (isSymmetric_polarE T).orthogonalFamily_eigenspaces.isOrtho
    (Complex.ofReal_injective.ne ((finDimEigVal_injective T).ne hij))

/-- Dimension sum $\sum_{i=1}^l k_i = \dim K'$ (`\label{eq:23}`). -/
theorem sum_finrank_finDimEigSpaceK (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    ∑ i, Module.finrank ℂ (finDimEigSpaceK T i) = Module.finrank ℂ (finDimActiveSpaceK T) := by
  have hind : iSupIndep (finDimEigSpaceK T) := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s f hf hsum i hi
    have hinner : ⟪f i, ∑ j ∈ s, f j⟫_ℂ = 0 := by rw [hsum, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single i] at hinner
    · exact inner_self_eq_zero.mp hinner
    · exact fun j hjs hji ↦
        (orthogonal_finDimEigSpaceK T (Ne.symm hji)).inner_eq (hf i hi) (hf j hjs)
    · exact fun hnot ↦ absurd hi hnot
  rw [finDimActiveSpaceK_def]; exact (TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind).symm

instance instFiniteDimensionalFinDimRangeM
    (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    FiniteDimensional ℂ (finDimRangeM T i) := by rw [finDimRangeM_def]; infer_instance

local instance instCompleteSpaceSubmoduleEuclideanSetup
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : CompleteSpace S :=
  FiniteDimensional.completeSpace ℂ _

local instance instHasOrthogonalProjectionSubmoduleEuclidean
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : S.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

instance instHasOrthogonalProjectionFinDimRangeM
    (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    (finDimRangeM T i).HasOrthogonalProjection := by
  have : CompleteSpace (finDimRangeM T i) := FiniteDimensional.completeSpace ℂ _; infer_instance

local instance instHasOrthogonalProjectionRangePolarC (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)).HasOrthogonalProjection := by
  have : CompleteSpace (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)) :=
    FiniteDimensional.completeSpace ℂ _
  infer_instance

section CompleteH
variable [CompleteSpace H]

/-- The active subspace $K' = \bigoplus_{i=1}^l K_i$ equals $(\ker C)^\perp$ (`\label{eq:33}`). -/
theorem IsPseudoUnitary.finDimActiveSpaceK_eq_orthogonal_ker_polarC
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) :
    finDimActiveSpaceK T = (LinearMap.ker (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ := by
  refine eq_orthogonal_of_ortho_sup_top ?_ ?_
  · rw [finDimActiveSpaceK_def, Submodule.isOrtho_iSup_left]
    intro i; rw [← hT.eigenspace_polarE_one_eq_ker_polarC, finDimEigSpaceK_def]
    exact (isSymmetric_polarE T).orthogonalFamily_eigenspaces.isOrtho
      (by exact_mod_cast (one_lt_finDimEigVal T i).ne')
  · have htop : (⨆ μ : ℂ,
        Module.End.eigenspace (polarE T : Module.End ℂ (EuclideanSpace ℂ (Fin n))) μ) = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp
        (isSymmetric_polarE T).orthogonalComplement_iSup_eigenspaces_eq_bot
    rw [eq_top_iff, ← htop, iSup_le_iff]; intro μ
    by_cases hμ : Module.End.HasEigenvalue (polarE T : Module.End ℂ (EuclideanSpace ℂ (Fin n))) μ
    · have hre : (μ.re : ℂ) = μ :=
        RCLike.conj_eq_iff_re.mp ((isSymmetric_polarE T).conj_eigenvalue_eq_self hμ)
      rcases eq_or_lt_of_le (hT.one_le_eigenvalue_polarE (hre ▸ hμ)) with h1eq | h1lt
      · have hμ1 : μ = 1 := by rw [← hre, ← h1eq, Complex.ofReal_one]
        rw [hμ1, hT.eigenspace_polarE_one_eq_ker_polarC]; exact le_sup_right
      · have hmem : μ.re ∈ (eigvalGtOneFinset T : Set ℝ) :=
          mem_eigvalGtOneFinset_iff.mpr ⟨h1lt, hre ▸ hμ⟩
        rw [← Finset.range_orderEmbOfFin (eigvalGtOneFinset T) (finDimIndexCount_def T).symm]
          at hmem
        obtain ⟨i, hi⟩ := hmem
        have hle : Module.End.eigenspace (polarE T : Module.End ℂ (EuclideanSpace ℂ (Fin n))) μ ≤
            finDimEigSpaceK T i := by rw [finDimEigSpaceK_def, finDimEigVal_def, hi, hre]
        exact hle.trans ((le_iSup (finDimEigSpaceK T) i).trans le_sup_left)
    · rw [Module.End.hasEigenvalue_iff.not_left.mp hμ]; exact bot_le

/-- `polarC T` vanishes on $K'^\perp$ (`\label{eq:29}`). -/
theorem IsPseudoUnitary.polarC_apply_eq_zero_of_mem_orthogonal_finDimActiveSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ (finDimActiveSpaceK T)ᗮ) : polarC T z = 0 := by
  rw [hT.finDimActiveSpaceK_eq_orthogonal_ker_polarC, Submodule.orthogonal_orthogonal] at hz
  exact LinearMap.mem_ker.mp hz

/-- `polarE T` acts as the identity on $K'^\perp$ (`\label{eq:28}`). -/
theorem IsPseudoUnitary.apply_polarE_of_mem_orthogonal_finDimActiveSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ (finDimActiveSpaceK T)ᗮ) : polarE T z = z := by
  rw [hT.finDimActiveSpaceK_eq_orthogonal_ker_polarC, Submodule.orthogonal_orthogonal,
    ← hT.eigenspace_polarE_one_eq_ker_polarC] at hz
  simpa only [Module.End.mem_eigenspace_iff, coe_coe, one_smul] using hz

/-- $C^* C$ acts as $\delta_i^2 I$ on $K_i$ (`\label{eq:30}`). -/
theorem IsPseudoUnitary.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {i : Fin (finDimIndexCount T)} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ finDimEigSpaceK T i) :
    ((polarC T)†) (polarC T z) = ((finDimDelta T i ^ 2 : ℝ) : ℂ) • z := by
  have h0 := congr($(hT.polarE_sq_sub_adj_polarC) z)
  simp only [sub_apply, comp_apply, clm_one_apply, apply_polarE_of_mem_finDimEigSpaceK hz,
    map_smul, smul_smul] at h0
  have ha2 : ((finDimEigVal T i : ℂ) * (finDimEigVal T i : ℂ)) - 1 =
      ((finDimDelta T i ^ 2 : ℝ) : ℂ) := by
    have hsq := congrArg (fun r : ℝ ↦ (r : ℂ)) (finDimEigVal_sq_eq_one_add_delta_sq T i)
    push_cast at hsq ⊢; linear_combination hsq
  have hsub : ((polarC T)†) (polarC T z) =
      ((finDimEigVal T i : ℂ) * (finDimEigVal T i : ℂ)) • z - z := by
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', eq_comm]; exact h0
  rw [hsub, ← ha2, sub_smul, one_smul]

/-- Scaling $\langle C z_1, C z_2 \rangle = \delta_i^2 \langle z_1, z_2 \rangle$ on $K_i$. -/
theorem IsPseudoUnitary.inner_polarC_apply_of_mem_finDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {i : Fin (finDimIndexCount T)} {z₁ z₂ : EuclideanSpace ℂ (Fin n)}
    (hz₁ : z₁ ∈ finDimEigSpaceK T i) :
    ⟪polarC T z₁, polarC T z₂⟫_ℂ = ((finDimDelta T i ^ 2 : ℝ) : ℂ) * ⟪z₁, z₂⟫_ℂ := by
  rw [← adjoint_inner_left, hT.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK hz₁,
    inner_smul_left, Complex.conj_ofReal]

/-- Norm scaling $\|C z\| = \delta_i \|z\|$ on $K_i$ (`\label{eq:26}`). -/
theorem IsPseudoUnitary.norm_polarC_apply_of_mem_finDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {i : Fin (finDimIndexCount T)} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ finDimEigSpaceK T i) : ‖polarC T z‖ = finDimDelta T i * ‖z‖ := by
  have h := congrArg RCLike.re (hT.inner_polarC_apply_of_mem_finDimEigSpaceK (z₂ := z) hz)
  rw [inner_self_eq_norm_sq, RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (pos_finDimDelta T i).le (norm_nonneg _))).mp (by rw [h]; ring)

/-- Distinct subspaces $M_i$ and $M_j$ ($i \ne j$) are mutually orthogonal (`\label{eq:27}`). -/
theorem IsPseudoUnitary.orthogonal_finDimRangeM
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {i j : Fin (finDimIndexCount T)} (hij : i ≠ j) : finDimRangeM T i ⟂ finDimRangeM T j := by
  rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
  change ⟪polarC T z₁, polarC T z₂⟫_ℂ = 0
  rw [hT.inner_polarC_apply_of_mem_finDimEigSpaceK hz₁,
    (orthogonal_finDimEigSpaceK T hij).inner_eq hz₁ hz₂, mul_zero]

/-- Decomposition $\mathrm{ran}\,C = \bigoplus_{i=1}^l M_i$ (`\label{eq:32}`). -/
theorem IsPseudoUnitary.range_polarC_eq_iSup_finDimRangeM
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) :
    LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) = ⨆ i, finDimRangeM T i := by
  have hK' : finDimActiveSpaceK T ⊔ LinearMap.ker (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) =
      ⊤ := by
    rw [hT.finDimActiveSpaceK_eq_orthogonal_ker_polarC, sup_comm]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hker_map : Submodule.map (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)
      (LinearMap.ker (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)) = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨z, hz, rfl⟩; exact hz
  calc LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)
      = Submodule.map (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) ⊤ :=
          (Submodule.map_top _).symm
    _ = Submodule.map (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) (finDimActiveSpaceK T) ⊔
          Submodule.map (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)
            (LinearMap.ker (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)) := by
        rw [← hK', Submodule.map_sup]
    _ = ⨆ i, finDimRangeM T i := by
        rw [hker_map, sup_bot_eq, finDimActiveSpaceK_def, Submodule.map_iSup]; rfl

/-- `polarB T` acts as scalar multiplication by $a_i$ on $M_i$ (`\label{eq:31}`). -/
theorem IsPseudoUnitary.apply_polarB_of_mem_finDimRangeM
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {i : Fin (finDimIndexCount T)} {h : H} (hh : h ∈ finDimRangeM T i) :
    polarB T h = (finDimEigVal T i : ℂ) • h := by
  rw [finDimRangeM_def] at hh; rcases hh with ⟨z, hz, rfl⟩
  change polarB T (polarC T z) = (finDimEigVal T i : ℂ) • polarC T z
  calc polarB T (polarC T z) = (polarC T ∘L polarE T) z := congr($(hT.polarB_comp_polarC_eq) z)
    _ = polarC T ((finDimEigVal T i : ℂ) • z) := by
          rw [comp_apply, apply_polarE_of_mem_finDimEigSpaceK hz]
    _ = (finDimEigVal T i : ℂ) • polarC T z := map_smul _ _ _

/-- Each $M_i$ equals the $a_i$-eigenspace of `polarB T` (`\label{eq:31}`). -/
theorem IsPseudoUnitary.finDimRangeM_eq_eigenspace_polarB
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) :
    finDimRangeM T i =
      Module.End.eigenspace (polarB T : Module.End ℂ H) (finDimEigVal T i : ℂ) := by
  refine le_antisymm (fun h hh ↦ Module.End.mem_eigenspace_iff.mpr
    (hT.apply_polarB_of_mem_finDimRangeM hh)) fun h hh ↦ ?_
  have hBh : polarB T h = (finDimEigVal T i : ℂ) • h := Module.End.mem_eigenspace_iff.mp hh
  obtain ⟨h_ran, h_ran_mem, h_perp, h_perp_mem, rfl⟩ :=
    (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)).exists_add_mem_mem_orthogonal
      h
  have hB_ran_mem : polarB T h_ran ∈
      LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) := by
    rcases h_ran_mem with ⟨z, rfl⟩
    exact ⟨polarE T z, congr($(hT.polarB_comp_polarC_eq) z).symm⟩
  have hdiff_eq : polarB T h_ran - (finDimEigVal T i : ℂ) • h_ran =
      ((finDimEigVal T i : ℂ) - 1) • h_perp := by
    have hsum : polarB T h_ran + h_perp =
        (finDimEigVal T i : ℂ) • h_ran + (finDimEigVal T i : ℂ) • h_perp := by
      simpa only [map_add, smul_add, hT.apply_polarB_of_mem_orthogonal_range h_perp_mem] using hBh
    rw [sub_smul, one_smul, sub_eq_iff_eq_add]
    calc polarB T h_ran = (polarB T h_ran + h_perp) - h_perp := (add_sub_cancel_right _ _).symm
      _ = ((finDimEigVal T i : ℂ) • h_perp - h_perp) + (finDimEigVal T i : ℂ) • h_ran := by
          rw [hsum]; abel
  have hperp_zero : h_perp = 0 := by
    set R := LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)
    have hmem_inf : ((finDimEigVal T i : ℂ) - 1) • h_perp ∈ R ⊓ Rᗮ :=
      ⟨hdiff_eq ▸ R.sub_mem hB_ran_mem (R.smul_mem _ h_ran_mem), Rᗮ.smul_mem _ h_perp_mem⟩
    rw [R.inf_orthogonal_eq_bot, Submodule.mem_bot, smul_eq_zero] at hmem_inf
    exact hmem_inf.resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast (one_lt_finDimEigVal T i).ne'))
  rw [hperp_zero, add_zero] at hh ⊢; rw [hT.range_polarC_eq_iSup_finDimRangeM] at h_ran_mem
  obtain ⟨u, hu_mem, v, hv_mem, rfl⟩ := (finDimRangeM T i).exists_add_mem_mem_orthogonal h_ran
  have hv_in : v ∈ ⨆ j, finDimRangeM T j := by
    rw [← add_sub_cancel_left u v]
    exact (⨆ j, finDimRangeM T j).sub_mem h_ran_mem (le_iSup (finDimRangeM T) i hu_mem)
  have hv_ortho : v ∈ (⨆ j, finDimRangeM T j)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]; intro j
    by_cases hji : j = i
    · exact hji ▸ hv_mem
    · have hBsymm : (polarB T : Module.End ℂ H).IsSymmetric := fun x y ↦ by
        calc ⟪(polarB T : Module.End ℂ H) x, y⟫_ℂ = ⟪polarB T x, y⟫_ℂ := rfl
          _ = ⟪x, ((polarB T)†) y⟫_ℂ := (adjoint_inner_right (polarB T) x y).symm
          _ = ⟪x, (polarB T : Module.End ℂ H) y⟫_ℂ := by rw [adjoint_polarB]; rfl
      have hortho_eig := hBsymm.orthogonalFamily_eigenspaces.isOrtho
        (Complex.ofReal_injective.ne ((finDimEigVal_injective T).ne (Ne.symm hji)))
      have hMj_le : finDimRangeM T j ≤
          Module.End.eigenspace (polarB T : Module.End ℂ H) (finDimEigVal T j : ℂ) :=
        fun w hw ↦ Module.End.mem_eigenspace_iff.mpr (hT.apply_polarB_of_mem_finDimRangeM hw)
      rw [← add_sub_cancel_left u v]
      exact (finDimRangeM T j).orthogonal.sub_mem
        ((hortho_eig.mono_right hMj_le) hh)
        (hT.orthogonal_finDimRangeM (Ne.symm hji) hu_mem)
  have hv0 : v = 0 := by
    have hmem : v ∈ (⨆ j, finDimRangeM T j) ⊓ (⨆ j, finDimRangeM T j)ᗮ := ⟨hv_in, hv_ortho⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  rwa [hv0, add_zero]

/-- Linear isometry equivalence `z ↦ δ_i⁻¹ • C z` between $K_i$ and $M_i$. -/
def finDimIsoM {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) : finDimEigSpaceK T i ≃ₗᵢ[ℂ] finDimRangeM T i where
  toFun z := ⟨((finDimDelta T i)⁻¹ : ℂ) • polarC T z, by
    rw [finDimRangeM_def]; exact Submodule.smul_mem _ _ ⟨z, z.2, rfl⟩⟩
  map_add' _ _ := by ext; simp [smul_add]
  map_smul' _ _ := by ext; simp [smul_smul, mul_comm]
  invFun := fun ⟨h, hh⟩ ↦ ⟨((finDimDelta T i)⁻¹ : ℂ) • ((polarC T)†) h, by
    rw [finDimRangeM_def] at hh; rcases hh with ⟨z, hz, hhz⟩
    have hval : h = polarC T z := hhz.symm
    rw [hval, hT.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK hz, smul_smul]
    exact (finDimEigSpaceK T i).smul_mem _ hz⟩
  left_inv z := by
    ext1
    have hδ : (finDimDelta T i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos_finDimDelta T i).ne'
    change ((finDimDelta T i)⁻¹ : ℂ) • ((polarC T)†) (((finDimDelta T i)⁻¹ : ℂ) • polarC T z) = z
    rw [map_smul, hT.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK z.2, smul_smul, smul_smul]
    have hsc : ((finDimDelta T i)⁻¹ : ℂ) * ((finDimDelta T i)⁻¹ : ℂ) *
        ((finDimDelta T i ^ 2 : ℝ) : ℂ) = 1 := by push_cast; field_simp [hδ]
    rw [hsc, one_smul]
  right_inv := fun ⟨h, hh⟩ ↦ by
    ext1; rw [finDimRangeM_def] at hh; rcases hh with ⟨z, hz, hhz⟩
    have hval : h = polarC T z := hhz.symm
    have hδ : (finDimDelta T i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos_finDimDelta T i).ne'
    change ((finDimDelta T i)⁻¹ : ℂ) • polarC T (((finDimDelta T i)⁻¹ : ℂ) • ((polarC T)†) h) = h
    rw [hval, hT.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK hz, map_smul, map_smul,
      smul_smul, smul_smul]
    have hsc : ((finDimDelta T i)⁻¹ : ℂ) * ((finDimDelta T i)⁻¹ : ℂ) *
        ((finDimDelta T i ^ 2 : ℝ) : ℂ) = 1 := by push_cast; field_simp [hδ]
    rw [hsc, one_smul]
  norm_map' z := by
    change ‖((finDimDelta T i)⁻¹ : ℂ) • polarC T (z : EuclideanSpace ℂ (Fin n))‖ = ‖z‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pos_finDimDelta T i), hT.norm_polarC_apply_of_mem_finDimEigSpaceK z.2,
      inv_mul_cancel_left₀ (pos_finDimDelta T i).ne']
    rfl

@[simp, grind =]
lemma coe_finDimIsoM_apply {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) (z : finDimEigSpaceK T i) :
    ((finDimIsoM hT i z : finDimRangeM T i) : H) = ((finDimDelta T i)⁻¹ : ℂ) • polarC T z := by
  rfl

/-- Dimension equality $\dim M_i = \dim K_i$ (`\label{eq:32}`). -/
theorem IsPseudoUnitary.finrank_finDimRangeM
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) :
    Module.finrank ℂ (finDimRangeM T i) = Module.finrank ℂ (finDimEigSpaceK T i) :=
  (finDimIsoM hT i).toLinearEquiv.finrank_eq.symm

/-- Dimension equality $\dim(\mathrm{ran}\,C) = \dim K'$ (`\label{eq:23}`). -/
theorem IsPseudoUnitary.finrank_range_polarC
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) :
    Module.finrank ℂ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)) =
      Module.finrank ℂ (finDimActiveSpaceK T) := by
  have hker : LinearMap.ker ((polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H).domRestrict
      (finDimActiveSpaceK T)) = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨z, hz⟩ h0
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at h0
    rw [hT.finDimActiveSpaceK_eq_orthogonal_ker_polarC] at hz
    have hmem : z ∈ LinearMap.ker (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) ⊓
        (LinearMap.ker (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ := ⟨h0, hz⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
  have hrange : LinearMap.range ((polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H).domRestrict
      (finDimActiveSpaceK T)) =
      LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) := by
    rw [LinearMap.range_domRestrict, hT.range_polarC_eq_iSup_finDimRangeM, finDimActiveSpaceK_def,
      Submodule.map_iSup]; rfl
  rw [← hrange, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)]

/-- Orthogonal basis $\beta'_i = \{C(e_{i_j})\}$ of $M_i$ induced by an orthonormal basis
$\beta_i$ of $K_i$ (`\label{eq:27}`). -/
def finDimBasisM {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ (finDimEigSpaceK T i)) : Module.Basis ι ℂ (finDimRangeM T i) :=
  (e.toBasis.map (finDimIsoM hT i).toLinearEquiv).unitsSMul
    fun _ ↦ Units.mk0 (finDimDelta T i : ℂ) (Complex.ofReal_ne_zero.mpr (pos_finDimDelta T i).ne')

@[simp, grind =]
lemma coe_finDimBasisM {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ (finDimEigSpaceK T i)) (j : ι) :
    ((finDimBasisM hT i e j : finDimRangeM T i) : H) = polarC T (e j) := by
  have hδ : (finDimDelta T i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos_finDimDelta T i).ne'
  rw [finDimBasisM, Module.Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul,
    Module.Basis.map_apply, LinearIsometryEquiv.coe_toLinearEquiv, OrthonormalBasis.coe_toBasis,
    coe_finDimIsoM_apply, smul_smul, Units.val_mk0, mul_inv_cancel₀ hδ, one_smul]

/-- Orthogonality and norm $\delta_i$ of $\beta'_i$ (`\label{eq:26}`, `\label{eq:27}`). -/
theorem inner_finDimBasisM {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ (finDimEigSpaceK T i)) (j p : ι) :
    ⟪((finDimBasisM hT i e j : finDimRangeM T i) : H),
      ((finDimBasisM hT i e p : finDimRangeM T i) : H)⟫_ℂ =
      if j = p then ((finDimDelta T i ^ 2 : ℝ) : ℂ) else 0 := by
  rw [coe_finDimBasisM, coe_finDimBasisM, hT.inner_polarC_apply_of_mem_finDimEigSpaceK (e j).2]
  split_ifs with hjp
  · subst hjp; change ((finDimDelta T i ^ 2 : ℝ) : ℂ) * ⟪e j, e j⟫_ℂ = _
    rw [e.inner_eq_one, mul_one]
  · change ((finDimDelta T i ^ 2 : ℝ) : ℂ) * ⟪e j, e p⟫_ℂ = 0; rw [e.inner_eq_zero hjp, mul_zero]

end CompleteH
end FiniteDimSetup

/-! ### 3. Eigenblock characterization of normal and non-unitary normal operators (`\label{h}`) -/
section EigenblockNormality
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

private lemma unitary_adjoint_mem_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U : L[E, E]} (hU : U ∈ unitary L[E, E])
    {W : Submodule ℂ E} [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, U x ∈ W) :
    ∀ x ∈ W, (U†) x ∈ W := by
  have hUU : U† ∘L U = 1 := (Unitary.mem_iff.mp hU).1
  have hinj : Function.Injective ((U : Module.End ℂ E).restrict hW) := fun x y hxy ↦ by
    apply Subtype.ext; have hval : U x = U y := congrArg Subtype.val hxy
    calc (x : E) = (U† ∘L U) x := by rw [hUU]; rfl
      _ = (U† ∘L U) y := by rw [comp_apply, hval]; rfl
      _ = y := by rw [hUU]; rfl
  intro x hx; obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨x, hx⟩
  have hu_val : U u = x := congrArg Subtype.val hu
  have heq : (U†) x = u := by
    calc (U†) x = (U† ∘L U) u := by rw [comp_apply, hu_val]
      _ = u := by rw [hUU]; rfl
  rw [heq]; exact u.2

private lemma unitary_map_eq_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U : L[E, E]} (hU : U ∈ unitary L[E, E])
    {W : Submodule ℂ E} [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, U x ∈ W) :
    Submodule.map (U : E →ₗ[ℂ] E) W = W := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr hW) fun x hx ↦ ?_
  have hUU : U ∘L U† = 1 := (Unitary.mem_iff.mp hU).2
  exact ⟨(U†) x, unitary_adjoint_mem_of_finiteDimensional hU hW x hx,
    by change (U ∘L U†) x = x; rw [hUU, clm_one_apply]⟩

/-- Matrix-equality equivalence for `U C = C V` on $K_i$ (`\label{eq:36}`). -/
theorem IsPseudoUnitary.forall_polarU_polarC_eq_iff_toMatrix_eq
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T))
    (hU : ∀ h ∈ finDimRangeM T i, polarU T h ∈ finDimRangeM T i)
    (hV : ∀ z ∈ finDimEigSpaceK T i, polarV T z ∈ finDimEigSpaceK T i)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ (finDimEigSpaceK T i)) :
    (∀ z ∈ finDimEigSpaceK T i, polarU T (polarC T z) = polarC T (polarV T z)) ↔
      LinearMap.toMatrix (finDimBasisM hT i e) (finDimBasisM hT i e)
          ((polarU T : Module.End ℂ H).restrict hU) =
        LinearMap.toMatrix e.toBasis e.toBasis
          ((polarV T : Module.End ℂ (EuclideanSpace ℂ (Fin n))).restrict hV) := by
  let β' := finDimBasisM hT i e
  let Ures := (polarU T : Module.End ℂ H).restrict hU
  let Vres := (polarV T : Module.End ℂ (EuclideanSpace ℂ (Fin n))).restrict hV
  let Ciso : finDimEigSpaceK T i →ₗ[ℂ] finDimRangeM T i :=
    (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H).restrict
      (fun z hz ↦ by rw [finDimRangeM_def]; exact ⟨z, hz, rfl⟩)
  have hCiso_e : ∀ p : ι, Ciso (e p) = β' p :=
    fun p ↦ Subtype.ext (coe_finDimBasisM hT i e p).symm
  have hC_repr : ∀ (j : ι) (w : finDimEigSpaceK T i),
      β'.repr (Ciso w) j = e.toBasis.repr w j := by
    intro j w
    have hCw : Ciso w = ∑ p, e.toBasis.repr w p • β' p := by
      conv_lhs => rw [← e.toBasis.sum_repr w]
      simp [map_sum, map_smul, hCiso_e]
    calc β'.repr (Ciso w) j
        = Finsupp.lapply (R := ℂ) j (β'.repr (∑ p, e.toBasis.repr w p • β' p)) := by rw [hCw]; rfl
      _ = ∑ p, (Finsupp.single p (e.toBasis.repr w p) : ι →₀ ℂ) j := by
          simp [map_sum, map_smul, Module.Basis.repr_self]
      _ = e.toBasis.repr w j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro p _ hpj; exact Finsupp.single_eq_of_ne hpj.symm
          · intro hj; exact absurd (Finset.mem_univ j) hj
  refine ⟨fun hcomm ↦ ?_, fun hmat ↦ ?_⟩
  · ext p j; rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have h1 : Ures (β' j) = Ciso (Vres (e j)) := by
      apply Subtype.ext
      change polarU T ((β' j : finDimRangeM T i) : H) = polarC T (polarV T (e j))
      rw [coe_finDimBasisM]; exact hcomm (e j) (e j).2
    rw [h1]; exact hC_repr p (Vres (e j))
  · have hbasis : ∀ j : ι, polarU T (polarC T (e j)) = polarC T (polarV T (e j)) := by
      intro j
      have hvec : Ures (β' j) = Ciso (Vres (e j)) := by
        apply β'.repr.injective; ext p
        have hp := congrFun (congrFun hmat p) j
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply] at hp
        exact hp.trans (hC_repr p (Vres (e j))).symm
      have hval := congrArg Subtype.val hvec
      change polarU T ((β' j : finDimRangeM T i) : H) = polarC T (polarV T (e j)) at hval
      rwa [coe_finDimBasisM] at hval
    intro z hz
    have hz_val : z = ∑ j, e.toBasis.repr ⟨z, hz⟩ j • (e j : EuclideanSpace ℂ (Fin n)) := by
      simpa using congrArg Subtype.val (e.toBasis.sum_repr ⟨z, hz⟩).symm
    rw [hz_val]; simp [map_sum, map_smul, hbasis]

/-- **Eigenblock characterization of normal pseudo-unitary operators** (`\label{h}`,
`\label{eq:34}`–`\label{eq:36}`). -/
theorem IsPseudoUnitary.isStarNormal_iff_eigenblock_intertwining
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) :
    IsStarNormal T ↔
      ∀ i : Fin (finDimIndexCount T),
        (∀ h ∈ finDimRangeM T i, polarU T h ∈ finDimRangeM T i) ∧
        (∀ z ∈ finDimEigSpaceK T i, polarV T z ∈ finDimEigSpaceK T i) ∧
        (∀ z ∈ finDimEigSpaceK T i, polarU T (polarC T z) = polarC T (polarV T z)) := by
  rw [hT.isStarNormal_iff]
  refine ⟨fun ⟨hUB, hUC, hVE⟩ i ↦ ?_, fun hall ↦ ?_⟩
  · refine ⟨fun h hh ↦ ?_, fun z hz ↦ ?_, fun z _ ↦ congr($hUC z)⟩
    · rw [hT.finDimRangeM_eq_eigenspace_polarB i, Module.End.mem_eigenspace_iff] at hh ⊢
      have hh' : polarB T h = (finDimEigVal T i : ℂ) • h := hh
      change polarB T (polarU T h) = (finDimEigVal T i : ℂ) • polarU T h
      calc polarB T (polarU T h) = (polarB T ∘L polarU T) h := rfl
        _ = (polarU T ∘L polarB T) h := by rw [hUB]
        _ = (finDimEigVal T i : ℂ) • polarU T h := by rw [comp_apply, hh', map_smul]
    · rw [finDimEigSpaceK_def, Module.End.mem_eigenspace_iff] at hz ⊢
      have hz' : polarE T z = (finDimEigVal T i : ℂ) • z := hz
      change polarE T (polarV T z) = (finDimEigVal T i : ℂ) • polarV T z
      calc polarE T (polarV T z) = (polarE T ∘L polarV T) z := rfl
        _ = (polarV T ∘L polarE T) z := by rw [hVE]
        _ = (finDimEigVal T i : ℂ) • polarV T z := by rw [comp_apply, hz', map_smul]
  · have hU_inv : ∀ i, ∀ h ∈ finDimRangeM T i, polarU T h ∈ finDimRangeM T i := fun i ↦ (hall i).1
    have hV_inv : ∀ i, ∀ z ∈ finDimEigSpaceK T i, polarV T z ∈ finDimEigSpaceK T i :=
      fun i ↦ (hall i).2.1
    have hV_K' : ∀ z ∈ finDimActiveSpaceK T, polarV T z ∈ finDimActiveSpaceK T := by
      rw [finDimActiveSpaceK_def]; intro z hz
      induction hz using Submodule.iSup_induction' with
      | mem i x hx => exact le_iSup (finDimEigSpaceK T) i (hV_inv i x hx)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    have hV_K'perp : ∀ z ∈ (finDimActiveSpaceK T)ᗮ, polarV T z ∈ (finDimActiveSpaceK T)ᗮ := by
      intro z hz w hw; rw [← adjoint_inner_left]
      exact hz _ (unitary_adjoint_mem_of_finiteDimensional hT.polarV_mem_unitary hV_K' w hw)
    have hU_ran : ∀ h ∈ LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H),
        polarU T h ∈ LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) := by
      rw [hT.range_polarC_eq_iSup_finDimRangeM]; intro h hh
      induction hh using Submodule.iSup_induction' with
      | mem i x hx => exact le_iSup (finDimRangeM T) i (hU_inv i x hx)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    have hU_ranPerp : ∀ h ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ,
        polarU T h ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ := by
      intro h hh w hw; rw [← adjoint_inner_left]
      exact hh _ (unitary_adjoint_mem_of_finiteDimensional hT.polarU_mem_unitary hU_ran w hw)
    refine ⟨ContinuousLinearMap.ext fun h ↦ ?_, ContinuousLinearMap.ext fun z ↦ ?_,
      ContinuousLinearMap.ext fun z ↦ ?_⟩
    · obtain ⟨h_ran, h_ran_mem, h_perp, h_perp_mem, rfl⟩ :=
        (LinearMap.range
          (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)).exists_add_mem_mem_orthogonal h
      have h1 : polarU T (polarB T h_ran) = polarB T (polarU T h_ran) := by
        rw [hT.range_polarC_eq_iSup_finDimRangeM] at h_ran_mem
        induction h_ran_mem using Submodule.iSup_induction' with
        | mem i x hx =>
            rw [hT.apply_polarB_of_mem_finDimRangeM hx,
              hT.apply_polarB_of_mem_finDimRangeM (hU_inv i x hx), map_smul]
        | zero => simp
        | add x y _ _ hx hy => simp [map_add, hx, hy]
      have h2 : polarU T (polarB T h_perp) = polarB T (polarU T h_perp) := by
        rw [hT.apply_polarB_of_mem_orthogonal_range h_perp_mem,
          hT.apply_polarB_of_mem_orthogonal_range (hU_ranPerp h_perp h_perp_mem)]
      simp [map_add, h1, h2]
    · obtain ⟨z_act, hz_act, z_perp, hz_perp, rfl⟩ :=
        (finDimActiveSpaceK T).exists_add_mem_mem_orthogonal z
      have h1 : polarU T (polarC T z_act) = polarC T (polarV T z_act) := by
        rw [finDimActiveSpaceK_def] at hz_act
        induction hz_act using Submodule.iSup_induction' with
        | mem i x hx => exact (hall i).2.2 x hx
        | zero => simp
        | add x y _ _ hx hy => simp [map_add, hx, hy]
      have h2 : polarU T (polarC T z_perp) = polarC T (polarV T z_perp) := by
        rw [hT.polarC_apply_eq_zero_of_mem_orthogonal_finDimActiveSpaceK hz_perp,
          hT.polarC_apply_eq_zero_of_mem_orthogonal_finDimActiveSpaceK (hV_K'perp z_perp hz_perp),
          map_zero]
      simp [map_add, h1, h2]
    · obtain ⟨z_act, hz_act, z_perp, hz_perp, rfl⟩ :=
        (finDimActiveSpaceK T).exists_add_mem_mem_orthogonal z
      have h1 : polarV T (polarE T z_act) = polarE T (polarV T z_act) := by
        rw [finDimActiveSpaceK_def] at hz_act
        induction hz_act using Submodule.iSup_induction' with
        | mem i x hx =>
            rw [apply_polarE_of_mem_finDimEigSpaceK hx,
              apply_polarE_of_mem_finDimEigSpaceK (hV_inv i x hx), map_smul]
        | zero => simp
        | add x y _ _ hx hy => simp [map_add, hx, hy]
      have h2 : polarV T (polarE T z_perp) = polarE T (polarV T z_perp) := by
        rw [hT.apply_polarE_of_mem_orthogonal_finDimActiveSpaceK hz_perp,
          hT.apply_polarE_of_mem_orthogonal_finDimActiveSpaceK (hV_K'perp z_perp hz_perp)]
      simp [map_add, h1, h2]

/-- Exact subspace-image form `U(M_i) = M_i` (`\label{eq:34}`) for normal pseudo-unitary `T`. -/
theorem IsPseudoUnitary.map_polarU_finDimRangeM
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) :
    Submodule.map (polarU T : H →ₗ[ℂ] H) (finDimRangeM T i) = finDimRangeM T i :=
  unitary_map_eq_of_finiteDimensional hT.polarU_mem_unitary
    (hT.isStarNormal_iff_eigenblock_intertwining.mp hN i).1

/-- Exact subspace-image form `V(K_i) = K_i` (`\label{eq:35}`) for normal pseudo-unitary `T`. -/
theorem IsPseudoUnitary.map_polarV_finDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) :
    Submodule.map (polarV T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
      (finDimEigSpaceK T i) = finDimEigSpaceK T i :=
  unitary_map_eq_of_finiteDimensional hT.polarV_mem_unitary
    (hT.isStarNormal_iff_eigenblock_intertwining.mp hN i).2.1

/-- **Characterization of non-unitary normal pseudo-unitary operators** (`\label{h}`). -/
theorem IsPseudoUnitary.isNonUnitaryNormal_iff_eigenblock_intertwining
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) :
    IsNonUnitaryNormal T ↔
      polarC T ≠ 0 ∧
      ∀ i : Fin (finDimIndexCount T),
        (∀ h ∈ finDimRangeM T i, polarU T h ∈ finDimRangeM T i) ∧
        (∀ z ∈ finDimEigSpaceK T i, polarV T z ∈ finDimEigSpaceK T i) ∧
        (∀ z ∈ finDimEigSpaceK T i, polarU T (polarC T z) = polarC T (polarV T z)) := by
  rw [hT.isNonUnitaryNormal_iff, hT.isStarNormal_iff_eigenblock_intertwining, and_comm]

/-- Explicit witness (`T = 1` on `H × ℂ¹`) showing `polarC T ≠ 0` is required in `\label{h}`. -/
theorem isNonUnitaryNormal_eigenblock_counterexample :
    let T : End₂[H, EuclideanSpace ℂ (Fin 1)] := 1
    IsPseudoUnitary T ∧
      (∀ i : Fin (finDimIndexCount T),
        (∀ h ∈ finDimRangeM T i, polarU T h ∈ finDimRangeM T i) ∧
        (∀ z ∈ finDimEigSpaceK T i, polarV T z ∈ finDimEigSpaceK T i) ∧
        (∀ z ∈ finDimEigSpaceK T i, polarU T (polarC T z) = polarC T (polarV T z))) ∧
      ¬ IsNonUnitaryNormal T := by
  intro T
  have hT : IsPseudoUnitary T := by
    simpa [T] using (isPseudoUnitary_smul_one (H := H) (K := EuclideanSpace ℂ (Fin 1)) (c := 1)
      (by simp))
  have hN : IsStarNormal T := by rw [_root_.isStarNormal_iff, commute_iff_eq]; simp [T]
  exact ⟨hT, (hT.isStarNormal_iff_eigenblock_intertwining).mp hN,
    fun hnu ↦ (isNonUnitaryNormal_iff.mp hnu).2 (one_mem _)⟩

/-- Invariance of $K_i$ under `polarV T` for normal pseudo-unitary `T`. -/
theorem IsPseudoUnitary.polarV_mem_finDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ finDimEigSpaceK T i) :
    polarV T z ∈ finDimEigSpaceK T i :=
  (hT.isStarNormal_iff_eigenblock_intertwining.mp hN i).2.1 z hz

/-- Invariance of $K_i$ under `(polarV T)†` for normal pseudo-unitary `T`. -/
theorem IsPseudoUnitary.adjoint_polarV_mem_finDimEigSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ finDimEigSpaceK T i) :
    ((polarV T)†) z ∈ finDimEigSpaceK T i :=
  unitary_adjoint_mem_of_finiteDimensional hT.polarV_mem_unitary
    (fun _ hw ↦ hT.polarV_mem_finDimEigSpaceK hN i hw) z hz

/-- Invariance of $(\mathrm{ran}\,C)^\perp$ under `polarU T`. -/
theorem IsPseudoUnitary.polarU_mem_orthogonal_range
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {h : H} (hh : h ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ) :
    polarU T h ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ := by
  have hU_ran : ∀ y ∈ LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H),
      polarU T y ∈ LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) := by
    rw [hT.range_polarC_eq_iSup_finDimRangeM]; intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem i x hx =>
        exact le_iSup (finDimRangeM T) i
          ((hT.isStarNormal_iff_eigenblock_intertwining.mp hN i).1 x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  intro w hw; rw [← adjoint_inner_left]
  exact hh _ (unitary_adjoint_mem_of_finiteDimensional hT.polarU_mem_unitary hU_ran w hw)

/-- Invariance of $(\mathrm{ran}\,C)^\perp$ under `(polarU T)†`. -/
theorem IsPseudoUnitary.adjoint_polarU_mem_orthogonal_range
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {h : H} (hh : h ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ) :
    ((polarU T)†) h ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ := by
  intro w hw; rw [adjoint_inner_right]
  have hU_ran : polarU T w ∈ LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) := by
    rw [hT.range_polarC_eq_iSup_finDimRangeM] at hw ⊢
    induction hw using Submodule.iSup_induction' with
    | mem i x hx =>
        exact le_iSup (finDimRangeM T) i
          ((hT.isStarNormal_iff_eigenblock_intertwining.mp hN i).1 x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  exact hh _ hU_ran

/-- Invariance of $K'^\perp$ under `polarV T`. -/
theorem IsPseudoUnitary.polarV_mem_orthogonal_finDimActiveSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ (finDimActiveSpaceK T)ᗮ) :
    polarV T z ∈ (finDimActiveSpaceK T)ᗮ := by
  have hV_K' : ∀ y ∈ finDimActiveSpaceK T, polarV T y ∈ finDimActiveSpaceK T := by
    rw [finDimActiveSpaceK_def]; intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem i x hx => exact le_iSup (finDimEigSpaceK T) i (hT.polarV_mem_finDimEigSpaceK hN i hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  intro w hw; rw [← adjoint_inner_left]
  exact hz _ (unitary_adjoint_mem_of_finiteDimensional hT.polarV_mem_unitary hV_K' w hw)

/-- Invariance of $K'^\perp$ under `(polarV T)†`. -/
theorem IsPseudoUnitary.adjoint_polarV_mem_orthogonal_finDimActiveSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ (finDimActiveSpaceK T)ᗮ) :
    ((polarV T)†) z ∈ (finDimActiveSpaceK T)ᗮ := by
  intro w hw; rw [adjoint_inner_right (polarV T)]
  have hVw : polarV T w ∈ finDimActiveSpaceK T := by
    rw [finDimActiveSpaceK_def] at hw ⊢
    induction hw using Submodule.iSup_induction' with
    | mem i x hx => exact le_iSup (finDimEigSpaceK T) i (hT.polarV_mem_finDimEigSpaceK hN i hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  exact hz _ hVw

end EigenblockNormality

/-! ### 4. Reducing orthogonal decomposition and block matrix (`\label{e}`, `\label{c2}`) -/
section ReducingBlocks
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

/-- The $i$-th invariant block subspace $M_i \oplus K_i \subseteq H \oplus_2 \mathbb{C}^n$
(`\label{e}`). -/
def finDimBlockSubmodule (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (i : Fin (finDimIndexCount T)) : Submodule ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)] :=
  (finDimRangeM T i).map (WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n))).toLinearMap ⊔
    (finDimEigSpaceK T i).map (WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n))).toLinearMap

lemma finDimBlockSubmodule_def (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (i : Fin (finDimIndexCount T)) :
    finDimBlockSubmodule T i =
      (finDimRangeM T i).map (WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n))).toLinearMap ⊔
        (finDimEigSpaceK T i).map
          (WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n))).toLinearMap := by
  rfl

/-- The remainder subspace $(\mathrm{ran}\,C)^\perp \oplus \{0\}$ (`\label{e}`). -/
def finDimRemHSubmodule (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    Submodule ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)] :=
  (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ.map
    (WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n))).toLinearMap

lemma finDimRemHSubmodule_def (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    finDimRemHSubmodule T =
      (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ.map
        (WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n))).toLinearMap := by rfl

/-- The remainder subspace $\{0\} \oplus K'^\perp$ (`\label{e}`). -/
def finDimRemKSubmodule (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    Submodule ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)] :=
  (finDimActiveSpaceK T)ᗮ.map (WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n))).toLinearMap

lemma finDimRemKSubmodule_def (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    finDimRemKSubmodule T = (finDimActiveSpaceK T)ᗮ.map
      (WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n))).toLinearMap := by rfl

@[simp, grind =]
lemma mem_finDimBlockSubmodule_iff {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    {i : Fin (finDimIndexCount T)} {x : Lp₂[H, EuclideanSpace ℂ (Fin n)]} :
    x ∈ finDimBlockSubmodule T i ↔
      x.ofLp.1 ∈ finDimRangeM T i ∧ x.ofLp.2 ∈ finDimEigSpaceK T i := by
  rw [finDimBlockSubmodule_def, Submodule.mem_sup]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n)) x.ofLp.1,
    ⟨x.ofLp.1, h1, rfl⟩, WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n)) x.ofLp.2,
    ⟨x.ofLp.2, h2, rfl⟩, WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))⟩⟩
  rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩; simpa using ⟨hh, hz⟩

@[simp, grind =]
lemma mem_finDimRemHSubmodule_iff {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    {x : Lp₂[H, EuclideanSpace ℂ (Fin n)]} :
    x ∈ finDimRemHSubmodule T ↔
      x.ofLp.1 ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ ∧
        x.ofLp.2 = 0 := by
  rw [finDimRemHSubmodule_def, Submodule.mem_map]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨x.ofLp.1, h1,
    WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simpa using h2.symm))⟩⟩
  rintro ⟨h, hh, rfl⟩; simpa using hh

@[simp, grind =]
lemma mem_finDimRemKSubmodule_iff {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    {x : Lp₂[H, EuclideanSpace ℂ (Fin n)]} :
    x ∈ finDimRemKSubmodule T ↔ x.ofLp.1 = 0 ∧ x.ofLp.2 ∈ (finDimActiveSpaceK T)ᗮ := by
  rw [finDimRemKSubmodule_def, Submodule.mem_map]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨x.ofLp.2, h2,
    WithLp.ofLp_injective 2 (Prod.ext (by simpa using h1.symm) (by simp))⟩⟩
  rintro ⟨z, hz, rfl⟩; simpa using hz

instance instFiniteDimensionalFinDimBlockSubmodule
    (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    FiniteDimensional ℂ (finDimBlockSubmodule T i) := by
  rw [finDimBlockSubmodule_def]; infer_instance

instance instCompleteSpaceFinDimBlockSubmodule
    (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    CompleteSpace (finDimBlockSubmodule T i) :=
  FiniteDimensional.completeSpace ℂ _

instance instHasOrthogonalProjectionFinDimBlockSubmodule
    (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    (finDimBlockSubmodule T i).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

instance instFiniteDimensionalFinDimRemKSubmodule (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    FiniteDimensional ℂ (finDimRemKSubmodule T) := by rw [finDimRemKSubmodule_def]; infer_instance

instance instCompleteSpaceFinDimRemKSubmodule (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    CompleteSpace (finDimRemKSubmodule T) :=
  FiniteDimensional.completeSpace ℂ _

instance instHasOrthogonalProjectionFinDimRemKSubmodule (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    (finDimRemKSubmodule T).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Orthogonality of $M_i \oplus K_i$ and $\{0\} \oplus K'^\perp$. -/
theorem orthogonal_finDimBlockSubmodule_remK
    (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    finDimBlockSubmodule T i ⟂ finDimRemKSubmodule T := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
  obtain ⟨_, hx2⟩ := mem_finDimBlockSubmodule_iff.mp hx
  obtain ⟨hy1, hy2⟩ := mem_finDimRemKSubmodule_iff.mp hy
  have hx2_act : x.ofLp.2 ∈ finDimActiveSpaceK T := by
    rw [finDimActiveSpaceK_def]; exact le_iSup (finDimEigSpaceK T) i hx2
  rw [WithLp.prod_inner_apply, hy1, inner_zero_right, zero_add, hy2 _ hx2_act]

/-- Orthogonality of $(\mathrm{ran}\,C)^\perp \oplus \{0\}$ and $\{0\} \oplus K'^\perp$. -/
theorem orthogonal_finDimRemHSubmodule_remK (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    finDimRemHSubmodule T ⟂ finDimRemKSubmodule T := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
  obtain ⟨_, hx2⟩ := mem_finDimRemHSubmodule_iff.mp hx
  obtain ⟨hy1, _⟩ := mem_finDimRemKSubmodule_iff.mp hy
  rw [WithLp.prod_inner_apply, hy1, hx2, inner_zero_right, inner_zero_left, add_zero]

section CompleteHBlocks
variable [CompleteSpace H]

instance instCompleteSpaceFinDimRemHSubmodule (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    CompleteSpace (finDimRemHSubmodule T) := by
  let fst := WithLp.fstL 2 ℂ H (EuclideanSpace ℂ (Fin n))
  let snd := WithLp.sndL 2 ℂ H (EuclideanSpace ℂ (Fin n))
  have hclosed : IsClosed (finDimRemHSubmodule T : Set Lp₂[H, EuclideanSpace ℂ (Fin n)]) := by
    have heq : (finDimRemHSubmodule T : Set Lp₂[H, EuclideanSpace ℂ (Fin n)]) =
        (fst ⁻¹' ((LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ : Set H)) ∩
        (snd ⁻¹' ({0} : Set (EuclideanSpace ℂ (Fin n)))) := by
      ext x; simp only [SetLike.mem_coe, mem_finDimRemHSubmodule_iff, Set.mem_inter_iff,
        Set.mem_preimage, fst, snd, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.ofLp_fst,
        WithLp.ofLp_snd, Set.mem_singleton_iff]
    rw [heq]; exact ((Submodule.isClosed_orthogonal _).preimage fst.continuous).inter
      (isClosed_singleton.preimage snd.continuous)
  exact hclosed.completeSpace_coe

instance instHasOrthogonalProjectionFinDimRemHSubmodule (T : End₂[H, EuclideanSpace ℂ (Fin n)]) :
    (finDimRemHSubmodule T).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Action of a normal pseudo-unitary `T` on $M_i \oplus K_i$ (`\label{e}`). -/
theorem IsPseudoUnitary.apply_toLp_of_mem_finDimBlock
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {i : Fin (finDimIndexCount T)} {h : H} {z : EuclideanSpace ℂ (Fin n)}
    (hh : h ∈ finDimRangeM T i) (hz : z ∈ finDimEigSpaceK T i) :
    T (WithLp.toLp 2 (h, z)) = WithLp.toLp 2
      ((finDimEigVal T i : ℂ) • polarU T h + polarC T (polarV T z),
        ((polarC T)†) (polarU T h) + (finDimEigVal T i : ℂ) • polarV T z) := by
  have hblocks := (hT.isStarNormal_iff_eigenblock_intertwining.mp hN) i
  conv_lhs => rw [hT.polar_eq]
  rw [blockOp_apply]; congr 1
  ext <;> simp [hT.apply_polarB_of_mem_finDimRangeM (hblocks.1 h hh),
    apply_polarE_of_mem_finDimEigSpaceK (hblocks.2.1 z hz)]

/-- Action of normal pseudo-unitary `T` on $(\mathrm{ran}\,C)^\perp \oplus \{0\}$
(`\label{e}`). -/
theorem IsPseudoUnitary.apply_inlL_of_mem_orthogonal_range
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {h : H} (hh : h ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ) :
    T (WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n)) h) =
      WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n)) (polarU T h) ∧
      polarU T h ∈ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ := by
  have hUh := hT.polarU_mem_orthogonal_range hN hh
  refine ⟨?_, hUh⟩
  conv_lhs => rw [hT.polar_eq]
  rw [WithLp.inlL_apply, blockOp_apply, WithLp.inlL_apply]; congr 1
  ext <;> simp [hT.apply_polarB_of_mem_orthogonal_range hUh,
    adjoint_polarC_apply_of_mem_orthogonal_range hUh]

/-- Action of a normal pseudo-unitary `T` on $\{0\} \oplus K'^\perp$ (`\label{e}`). -/
theorem IsPseudoUnitary.apply_inrL_of_mem_orthogonal_finDimActiveSpaceK
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ (finDimActiveSpaceK T)ᗮ) :
    T (WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n)) z) =
      WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n)) (polarV T z) ∧
      polarV T z ∈ (finDimActiveSpaceK T)ᗮ := by
  have hVz := hT.polarV_mem_orthogonal_finDimActiveSpaceK hN hz
  refine ⟨?_, hVz⟩
  conv_lhs => rw [hT.polar_eq]
  rw [WithLp.inrL_apply, blockOp_apply, WithLp.inrL_apply]; congr 1
  ext <;> simp [hT.polarC_apply_eq_zero_of_mem_orthogonal_finDimActiveSpaceK hVz,
    hT.apply_polarE_of_mem_orthogonal_finDimActiveSpaceK hVz]

/-- Invariance of $M_i \oplus K_i$ under `T` (`\label{e}`). -/
theorem IsPseudoUnitary.mem_finDimBlockSubmodule_apply
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) {x : Lp₂[H, EuclideanSpace ℂ (Fin n)]}
    (hx : x ∈ finDimBlockSubmodule T i) : T x ∈ finDimBlockSubmodule T i := by
  obtain ⟨h1, h2⟩ := mem_finDimBlockSubmodule_iff.mp hx
  have hblocks := (hT.isStarNormal_iff_eigenblock_intertwining.mp hN) i
  have hUh := hblocks.1 x.ofLp.1 h1; have hVz := hblocks.2.1 x.ofLp.2 h2
  have hx_eq : x = WithLp.toLp 2 (x.ofLp.1, x.ofLp.2) := WithLp.ofLp_injective 2 rfl
  rw [hx_eq, hT.apply_toLp_of_mem_finDimBlock hN h1 h2, mem_finDimBlockSubmodule_iff]
  refine ⟨(finDimRangeM T i).add_mem ((finDimRangeM T i).smul_mem _ hUh)
    (by rw [finDimRangeM_def]; exact ⟨polarV T x.ofLp.2, hVz, rfl⟩),
    (finDimEigSpaceK T i).add_mem ?_ ((finDimEigSpaceK T i).smul_mem _ hVz)⟩
  rw [finDimRangeM_def] at hUh; rcases hUh with ⟨w, hw, hw_eq⟩
  have hval : polarU T x.ofLp.1 = polarC T w := hw_eq.symm
  rw [hval, hT.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK hw]
  exact (finDimEigSpaceK T i).smul_mem _ hw

/-- Invariance of $(\mathrm{ran}\,C)^\perp \oplus \{0\}$ under `T` (`\label{e}`). -/
theorem IsPseudoUnitary.mem_finDimRemHSubmodule_apply
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {x : Lp₂[H, EuclideanSpace ℂ (Fin n)]} (hx : x ∈ finDimRemHSubmodule T) :
    T x ∈ finDimRemHSubmodule T := by
  obtain ⟨h1, h2⟩ := mem_finDimRemHSubmodule_iff.mp hx
  have hx_eq : x = WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n)) x.ofLp.1 :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simpa using h2))
  obtain ⟨hT1, hU1⟩ := hT.apply_inlL_of_mem_orthogonal_range hN h1
  rw [hx_eq, hT1, mem_finDimRemHSubmodule_iff]; simpa using hU1

/-- Invariance of $\{0\} \oplus K'^\perp$ under `T` (`\label{e}`). -/
theorem IsPseudoUnitary.mem_finDimRemKSubmodule_apply
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    {x : Lp₂[H, EuclideanSpace ℂ (Fin n)]} (hx : x ∈ finDimRemKSubmodule T) :
    T x ∈ finDimRemKSubmodule T := by
  obtain ⟨h1, h2⟩ := mem_finDimRemKSubmodule_iff.mp hx
  have hx_eq : x = WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n)) x.ofLp.2 :=
    WithLp.ofLp_injective 2 (Prod.ext (by simpa using h1) (by simp))
  obtain ⟨hT2, hV2⟩ := hT.apply_inrL_of_mem_orthogonal_finDimActiveSpaceK hN h2
  rw [hx_eq, hT2, mem_finDimRemKSubmodule_iff]; simpa using hV2

/-- Pairwise orthogonality of distinct block subspaces $M_i \oplus K_i$ and $M_j \oplus K_j$. -/
theorem IsPseudoUnitary.orthogonal_finDimBlockSubmodule
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {i j : Fin (finDimIndexCount T)} (hij : i ≠ j) :
    finDimBlockSubmodule T i ⟂ finDimBlockSubmodule T j := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
  obtain ⟨hx1, hx2⟩ := mem_finDimBlockSubmodule_iff.mp hx
  obtain ⟨hy1, hy2⟩ := mem_finDimBlockSubmodule_iff.mp hy
  rw [WithLp.prod_inner_apply, (hT.orthogonal_finDimRangeM hij).inner_eq hx1 hy1,
    (orthogonal_finDimEigSpaceK T hij).inner_eq hx2 hy2, add_zero]

/-- Orthogonality of $M_i \oplus K_i$ and $(\mathrm{ran}\,C)^\perp \oplus \{0\}$. -/
theorem IsPseudoUnitary.orthogonal_finDimBlockSubmodule_remH
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) : finDimBlockSubmodule T i ⟂ finDimRemHSubmodule T := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
  obtain ⟨hx1, _⟩ := mem_finDimBlockSubmodule_iff.mp hx
  obtain ⟨hy1, hy2⟩ := mem_finDimRemHSubmodule_iff.mp hy
  have hx1_ran : x.ofLp.1 ∈ LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) := by
    rw [hT.range_polarC_eq_iSup_finDimRangeM]; exact le_iSup (finDimRangeM T) i hx1
  rw [WithLp.prod_inner_apply, hy1 _ hx1_ran, hy2, inner_zero_right, add_zero]

/-- Spanning decomposition $\left(\bigoplus_{i=1}^l (M_i \oplus K_i)\right) \oplus
((\mathrm{ran}\,C)^\perp \oplus \{0\}) \oplus (\{0\} \oplus K'^\perp) = \top$ (`\label{e}`). -/
theorem IsPseudoUnitary.iSup_finDimBlockSubmodule_sup_rem_eq_top
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) :
    (⨆ i, finDimBlockSubmodule T i) ⊔ finDimRemHSubmodule T ⊔ finDimRemKSubmodule T = ⊤ := by
  rw [eq_top_iff]; intro x _
  let inl := WithLp.inlL 2 ℂ H (EuclideanSpace ℂ (Fin n))
  let inr := WithLp.inrL 2 ℂ H (EuclideanSpace ℂ (Fin n))
  obtain ⟨h_ran, h_ran_mem, h_perp, h_perp_mem, hh_eq⟩ :=
    (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)).exists_add_mem_mem_orthogonal
      x.ofLp.1
  obtain ⟨z_act, hz_act, z_perp, hz_perp, hz_eq⟩ :=
    (finDimActiveSpaceK T).exists_add_mem_mem_orthogonal x.ofLp.2
  have h1 : ∀ h ∈ LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H),
      inl h ∈ ⨆ i, finDimBlockSubmodule T i := by
    rw [hT.range_polarC_eq_iSup_finDimRangeM]; intro h hh
    induction hh using Submodule.iSup_induction' with
    | mem i u hu =>
        exact le_iSup (finDimBlockSubmodule T) i
          (mem_finDimBlockSubmodule_iff.mpr ⟨by simpa [inl] using hu, by simp [inl]⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  have h2 : ∀ z ∈ finDimActiveSpaceK T, inr z ∈ ⨆ i, finDimBlockSubmodule T i := by
    rw [finDimActiveSpaceK_def]; intro z hz
    induction hz using Submodule.iSup_induction' with
    | mem i u hu =>
        exact le_iSup (finDimBlockSubmodule T) i
          (mem_finDimBlockSubmodule_iff.mpr ⟨by simp [inr], by simpa [inr] using hu⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  have hx_split : x = inl h_ran + inr z_act + inl h_perp + inr z_perp := by
    apply WithLp.ofLp_injective 2; ext <;> simp [inl, inr, ← hh_eq, ← hz_eq]
  rw [hx_split]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.add_mem _ (h1 h_ran h_ran_mem) (h2 z_act hz_act))) ?_))
    (Submodule.mem_sup_right
      (mem_finDimRemKSubmodule_iff.mpr ⟨by simp [inr], by simpa [inr] using hz_perp⟩))
  exact Submodule.mem_sup_right
    (mem_finDimRemHSubmodule_iff.mpr ⟨by simpa [inl] using h_perp_mem, by simp [inl]⟩)

private lemma isReducing_of_mem_invt_compl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A : E →L[ℂ] E} {U V : Submodule ℂ E}
    (hUV : U ⟂ V) (hsup : U ⊔ V = ⊤) (hU : ∀ x ∈ U, A x ∈ U) (hV : ∀ x ∈ V, A x ∈ V) :
    U.IsReducing (A : Module.End ℂ E) := by
  have hV_eq : Uᗮ = V := (eq_orthogonal_of_ortho_sup_top hUV.symm (sup_comm U V ▸ hsup)).symm
  rw [Submodule.isReducing_iff]; exact ⟨hU, hV_eq ▸ hV⟩

private lemma map_iSup_invt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {A : E →L[ℂ] E} {W : ι → Submodule ℂ E} (hW : ∀ i, ∀ x ∈ W i, A x ∈ W i) :
    ∀ x ∈ ⨆ i, W i, A x ∈ ⨆ i, W i := by
  intro x hx
  induction hx using Submodule.iSup_induction' with
  | mem i u hu => exact Submodule.mem_iSup_of_mem i (hW i u hu)
  | zero => rw [map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv

/-- Each block subspace $M_i \oplus K_i$ reduces `T` (`\label{e}`). -/
theorem IsPseudoUnitary.isReducing_finDimBlockSubmodule
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) :
    (finDimBlockSubmodule T i).IsReducing
      (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]) := by
  let V₁ : Submodule ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)] :=
    ⨆ j : {j : Fin (finDimIndexCount T) // j ≠ i}, finDimBlockSubmodule T j.1
  let V := V₁ ⊔ finDimRemHSubmodule T ⊔ finDimRemKSubmodule T
  have hV₁_inv : ∀ x ∈ V₁, T x ∈ V₁ :=
    map_iSup_invt (W := fun j : {j : Fin (finDimIndexCount T) // j ≠ i} ↦
      finDimBlockSubmodule T j.1) (fun j _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN j.1 hx)
  refine isReducing_of_mem_invt_compl (V := V) ?_ ?_
    (fun _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx) ?_
  · rw [Submodule.isOrtho_sup_right, Submodule.isOrtho_sup_right, Submodule.isOrtho_iSup_right]
    exact ⟨⟨fun j ↦ hT.orthogonal_finDimBlockSubmodule j.2.symm,
      hT.orthogonal_finDimBlockSubmodule_remH i⟩, orthogonal_finDimBlockSubmodule_remK T i⟩
  · rw [eq_top_iff, ← hT.iSup_finDimBlockSubmodule_sup_rem_eq_top]
    refine sup_le (sup_le (iSup_le fun j ↦ ?_) ?_) ?_
    · by_cases hji : j = i
      · exact hji ▸ le_sup_left
      · exact (le_iSup (fun k : {k : Fin (finDimIndexCount T) // k ≠ i} ↦
          finDimBlockSubmodule T k.1) ⟨j, hji⟩).trans
          (le_sup_left.trans (le_sup_left.trans le_sup_right))
    · exact le_sup_right.trans (le_sup_left.trans le_sup_right)
    · exact le_sup_right.trans le_sup_right
  · intro x hx; rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    refine Submodule.mem_sup.mpr ⟨T a, ?_, T b, hT.mem_finDimRemKSubmodule_apply hN hb, rfl⟩
    rcases Submodule.mem_sup.mp ha with ⟨c, hc, d, hd, rfl⟩; rw [map_add]
    exact Submodule.mem_sup.mpr ⟨T c, hV₁_inv c hc, T d,
      hT.mem_finDimRemHSubmodule_apply hN hd, rfl⟩

/-- The remainder subspace $(\mathrm{ran}\,C)^\perp \oplus \{0\}$ reduces `T` (`\label{e}`). -/
theorem IsPseudoUnitary.isReducing_finDimRemHSubmodule
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T) :
    (finDimRemHSubmodule T).IsReducing (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]) := by
  let V := (⨆ i, finDimBlockSubmodule T i) ⊔ finDimRemKSubmodule T
  have hB_inv : ∀ x ∈ ⨆ i, finDimBlockSubmodule T i, T x ∈ ⨆ i, finDimBlockSubmodule T i :=
    map_iSup_invt (fun i _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx)
  refine isReducing_of_mem_invt_compl (V := V) ?_ ?_
    (fun _ hx ↦ hT.mem_finDimRemHSubmodule_apply hN hx) ?_
  · rw [Submodule.isOrtho_sup_right, Submodule.isOrtho_iSup_right]
    exact ⟨fun i ↦ (hT.orthogonal_finDimBlockSubmodule_remH i).symm,
      orthogonal_finDimRemHSubmodule_remK T⟩
  · rw [eq_top_iff, ← hT.iSup_finDimBlockSubmodule_sup_rem_eq_top]
    exact sup_le (sup_le (le_sup_left.trans le_sup_right) le_sup_left)
      (le_sup_right.trans le_sup_right)
  · intro x hx; rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩; rw [map_add]
    exact Submodule.mem_sup.mpr ⟨T a, hB_inv a ha, T b,
      hT.mem_finDimRemKSubmodule_apply hN hb, rfl⟩

/-- The remainder subspace $\{0\} \oplus K'^\perp$ reduces `T` (`\label{e}`). -/
theorem IsPseudoUnitary.isReducing_finDimRemKSubmodule
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T) :
    (finDimRemKSubmodule T).IsReducing (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]) := by
  let V := (⨆ i, finDimBlockSubmodule T i) ⊔ finDimRemHSubmodule T
  have hB_inv : ∀ x ∈ ⨆ i, finDimBlockSubmodule T i, T x ∈ ⨆ i, finDimBlockSubmodule T i :=
    map_iSup_invt (fun i _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx)
  refine isReducing_of_mem_invt_compl (V := V) ?_ ?_
    (fun _ hx ↦ hT.mem_finDimRemKSubmodule_apply hN hx) ?_
  · rw [Submodule.isOrtho_sup_right, Submodule.isOrtho_iSup_right]
    exact ⟨fun i ↦ (orthogonal_finDimBlockSubmodule_remK T i).symm,
      (orthogonal_finDimRemHSubmodule_remK T).symm⟩
  · rw [sup_comm]; exact hT.iSup_finDimBlockSubmodule_sup_rem_eq_top
  · intro x hx; rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩; rw [map_add]
    exact Submodule.mem_sup.mpr ⟨T a, hB_inv a ha, T b,
      hT.mem_finDimRemHSubmodule_apply hN hb, rfl⟩

/-- Linear equivalence $M_i \times K_i \simeq M_i \oplus K_i$ (`\label{e}`). -/
def finDimBlockEquiv (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (i : Fin (finDimIndexCount T)) :
    (finDimRangeM T i × finDimEigSpaceK T i) ≃ₗ[ℂ] finDimBlockSubmodule T i where
  toFun p := ⟨WithLp.toLp 2 (p.1.1, p.2.1), mem_finDimBlockSubmodule_iff.mpr ⟨p.1.2, p.2.2⟩⟩
  map_add' _ _ := by ext1; exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  map_smul' _ _ := by ext1; exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  invFun x := (⟨x.1.ofLp.1, (mem_finDimBlockSubmodule_iff.mp x.2).1⟩,
    ⟨x.1.ofLp.2, (mem_finDimBlockSubmodule_iff.mp x.2).2⟩)
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext1; exact WithLp.ofLp_injective 2 rfl

/-- Concatenated basis $\beta'_i \cup \beta_i = \{(\xi_{i_j}, 0)\} \cup \{(0, e_{i_j})\}$ of
$M_i \oplus K_i$ (`\label{c2}`). -/
def finDimBlockBasis {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ (finDimEigSpaceK T i)) :
    Module.Basis (ι ⊕ ι) ℂ (finDimBlockSubmodule T i) :=
  ((finDimBasisM hT i e).prod e.toBasis).map (finDimBlockEquiv T i)

@[simp, grind =]
lemma coe_finDimBlockBasis_inl {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ (finDimEigSpaceK T i)) (j : ι) :
    ((finDimBlockBasis hT i e (Sum.inl j) : finDimBlockSubmodule T i) :
      Lp₂[H, EuclideanSpace ℂ (Fin n)]) =
      WithLp.toLp 2 (polarC T (e j), (0 : EuclideanSpace ℂ (Fin n))) := by
  simp [finDimBlockBasis, finDimBlockEquiv]

@[simp, grind =]
lemma coe_finDimBlockBasis_inr {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    (i : Fin (finDimIndexCount T)) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ (finDimEigSpaceK T i)) (j : ι) :
    ((finDimBlockBasis hT i e (Sum.inr j) : finDimBlockSubmodule T i) :
      Lp₂[H, EuclideanSpace ℂ (Fin n)]) =
      WithLp.toLp 2 ((0 : H), (e j : EuclideanSpace ℂ (Fin n))) := by
  simp [finDimBlockBasis, finDimBlockEquiv]

/-- **Block matrix formula for $T|_{M_i \oplus K_i}$** (`\label{c2}`):
$[T_i]_{\beta'_i \cup \beta_i} = \begin{pmatrix} a_i R_i & R_i \\ \delta_i^2 R_i & a_i R_i
\end{pmatrix}$ where $R_i = [V|_{K_i}]_{\beta_i} = [U|_{M_i}]_{\beta'_i}$. -/
theorem IsPseudoUnitary.toMatrix_restrict_finDimBlockSubmodule
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T)
    (i : Fin (finDimIndexCount T)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ (finDimEigSpaceK T i)) :
    let hV : ∀ z ∈ finDimEigSpaceK T i, polarV T z ∈ finDimEigSpaceK T i :=
      (hT.isStarNormal_iff_eigenblock_intertwining.mp hN i).2.1
    let R : Matrix ι ι ℂ := LinearMap.toMatrix e.toBasis e.toBasis
      ((polarV T : Module.End ℂ (EuclideanSpace ℂ (Fin n))).restrict hV)
    LinearMap.toMatrix (finDimBlockBasis hT i e) (finDimBlockBasis hT i e)
      ((T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]).restrict
        (fun _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx)) =
      Matrix.fromBlocks ((finDimEigVal T i : ℂ) • R) R
        (((finDimDelta T i ^ 2 : ℝ) : ℂ) • R) ((finDimEigVal T i : ℂ) • R) := by
  intro hV R
  have hblocks := hT.isStarNormal_iff_eigenblock_intertwining.mp hN i
  have hU := hblocks.1; have hUC := hblocks.2.2
  have hmat_eq : LinearMap.toMatrix (finDimBasisM hT i e) (finDimBasisM hT i e)
      ((polarU T : Module.End ℂ H).restrict hU) = R :=
    (hT.forall_polarU_polarC_eq_iff_toMatrix_eq i hU hV e).mp hUC
  let B := finDimBlockBasis hT i e
  let Tres := (T : Module.End ℂ Lp₂[H, EuclideanSpace ℂ (Fin n)]).restrict
    (fun _ hx ↦ hT.mem_finDimBlockSubmodule_apply hN i hx)
  let Ures := (polarU T : Module.End ℂ H).restrict hU
  let Vres := (polarV T : Module.End ℂ (EuclideanSpace ℂ (Fin n))).restrict hV
  have hB_inl : ∀ (x : finDimBlockSubmodule T i) (r : ι),
      B.repr x (Sum.inl r) =
        (finDimBasisM hT i e).repr ⟨x.1.ofLp.1, (mem_finDimBlockSubmodule_iff.mp x.2).1⟩ r :=
    fun _ _ ↦ rfl
  have hB_inr : ∀ (x : finDimBlockSubmodule T i) (r : ι),
      B.repr x (Sum.inr r) =
        e.toBasis.repr ⟨x.1.ofLp.2, (mem_finDimBlockSubmodule_iff.mp x.2).2⟩ r := fun _ _ ↦ rfl
  have hT_inl : ∀ s : ι, (Tres (B (Sum.inl s)) : Lp₂[H, EuclideanSpace ℂ (Fin n)]) = WithLp.toLp 2
      ((finDimEigVal T i : ℂ) • polarU T (polarC T (e s)),
        ((finDimDelta T i ^ 2 : ℝ) : ℂ) • polarV T (e s)) := fun s ↦ by
    change T (B (Sum.inl s) : Lp₂[H, EuclideanSpace ℂ (Fin n)]) = _
    rw [coe_finDimBlockBasis_inl, hT.apply_toLp_of_mem_finDimBlock hN
      (by rw [finDimRangeM_def]; exact ⟨e s, (e s).2, rfl⟩) (finDimEigSpaceK T i).zero_mem]
    simp only [map_zero, smul_zero, add_zero, hUC (e s) (e s).2,
      hT.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK (hV (e s) (e s).2)]
  have hT_inr : ∀ s : ι, (Tres (B (Sum.inr s)) : Lp₂[H, EuclideanSpace ℂ (Fin n)]) = WithLp.toLp 2
      (polarU T (polarC T (e s)), (finDimEigVal T i : ℂ) • polarV T (e s)) := fun s ↦ by
    change T (B (Sum.inr s) : Lp₂[H, EuclideanSpace ℂ (Fin n)]) = _
    rw [coe_finDimBlockBasis_inr,
      hT.apply_toLp_of_mem_finDimBlock hN (finDimRangeM T i).zero_mem (e s).2]
    simp only [map_zero, smul_zero, zero_add, hUC (e s) (e s).2]
  ext r s; rcases r with r | r <;> rcases s with s | s
  · rw [LinearMap.toMatrix_apply, hB_inl, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, ← hmat_eq,
      LinearMap.toMatrix_apply]
    have hfst : (⟨(Tres (B (Sum.inl s)) : Lp₂[H, EuclideanSpace ℂ (Fin n)]).ofLp.1,
        (mem_finDimBlockSubmodule_iff.mp (Tres (B (Sum.inl s))).2).1⟩ : finDimRangeM T i) =
        (finDimEigVal T i : ℂ) • Ures (finDimBasisM hT i e s) := by ext; simp [hT_inl s, Ures]
    rw [hfst, map_smul, Finsupp.smul_apply]
  · rw [LinearMap.toMatrix_apply, hB_inl, Matrix.fromBlocks_apply₁₂, ← hmat_eq,
      LinearMap.toMatrix_apply]
    have hfst : (⟨(Tres (B (Sum.inr s)) : Lp₂[H, EuclideanSpace ℂ (Fin n)]).ofLp.1,
        (mem_finDimBlockSubmodule_iff.mp (Tres (B (Sum.inr s))).2).1⟩ : finDimRangeM T i) =
        Ures (finDimBasisM hT i e s) := by ext; simp [hT_inr s, Ures]
    rw [hfst]
  · rw [LinearMap.toMatrix_apply, hB_inr, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply]
    have hR : R r s = e.toBasis.repr (Vres (e s)) r := LinearMap.toMatrix_apply _ _ _ _ _
    have hsnd : (⟨(Tres (B (Sum.inl s)) : Lp₂[H, EuclideanSpace ℂ (Fin n)]).ofLp.2,
        (mem_finDimBlockSubmodule_iff.mp (Tres (B (Sum.inl s))).2).2⟩ : finDimEigSpaceK T i) =
        ((finDimDelta T i ^ 2 : ℝ) : ℂ) • Vres (e s) := by ext; simp [hT_inl s, Vres]
    rw [hsnd, map_smul, Finsupp.smul_apply, hR]
  · rw [LinearMap.toMatrix_apply, hB_inr, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply]
    have hR : R r s = e.toBasis.repr (Vres (e s)) r := LinearMap.toMatrix_apply _ _ _ _ _
    have hsnd : (⟨(Tres (B (Sum.inr s)) : Lp₂[H, EuclideanSpace ℂ (Fin n)]).ofLp.2,
        (mem_finDimBlockSubmodule_iff.mp (Tres (B (Sum.inr s))).2).2⟩ : finDimEigSpaceK T i) =
        (finDimEigVal T i : ℂ) • Vres (e s) := by ext; simp [hT_inr s, Vres]
    rw [hsnd, map_smul, Finsupp.smul_apply, hR]

end CompleteHBlocks
end ReducingBlocks

end

end Papers.arxiv_2210_16759
