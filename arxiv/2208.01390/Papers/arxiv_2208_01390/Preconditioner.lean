module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue-Cheng Tai, Ragnar Winther, Xiaodi
   Zhang, Weiying Zheng, "A Uniform Preconditioner for a Newton Algorithm for Total Variation
   Minimization and Minimum-Surface Problems", arXiv:2208.01390,
   https://arxiv.org/abs/2208.01390, DOI: https://doi.org/10.1137/22m1512776. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01390.WellPosedness
public import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.MINRES

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform Block-Diagonal Preconditioners and MINRES Convergence

This module formalizes Section 5 (`\label{sec:precond}`, `ROF20211230.tex`, lines 526--702) of
Xue-Cheng Tai, Ragnar Winther, Xiaodi Zhang, and Weiying Zheng, *A Uniform Preconditioner for a
Newton Algorithm for Total-Variation Minimization and Minimum-surface Problems*
(`arXiv:2208.01390v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_01390.ellipticBlockOp`,
  `Papers.arxiv_2208_01390.ellipticBlockEquiv`, and
  `Papers.arxiv_2208_01390.newtonEllipticBlockOp`: the SPD second diagonal block
  $S_{\mathbf{r}, h} : U_h \to U_h^*$ discretizing $I - \alpha \nabla \cdot (H(\mathbf{r}) \nabla)$
  with homogeneous Neumann boundary conditions.
* `Papers.arxiv_2208_01390.weightedExactPrecond`,
  `Papers.arxiv_2208_01390.weightedExactPrecondEquiv`, and
  `Papers.arxiv_2208_01390.discreteExactPrecond`: the Riesz block-diagonal preconditioner
  $\mathcal{B}_h(\mathbf{r})$ (`\eqref{eq:Br}`), together with
  `isRieszPreconditioner_weightedExactPrecond` and `norm_weightedExactPrecond_eq_one`.
* `Papers.arxiv_2208_01390.condNumber_weightedExactPrecond_bounds` and
  `Papers.arxiv_2208_01390.condNumber_discreteExactPrecond_bounds`: Theorem 5.1 (`thm:condexact`),
  $1 \le \kappa(\mathcal{B}_h(\mathbf{r})\mathcal{A}_h(\mathbf{r})) \le C / c = 44$, uniform in
  $\mathbf{r}, \alpha, \beta$, and $h$.
* `Papers.arxiv_2208_01390.weightedExactPrecond_minres_exists_delta`,
  `Papers.arxiv_2208_01390.weightedExactPrecond_minres_chebyshev`, and their Newton
  specializations: Theorem 5.2 (`thm:conexact`), proving both the existence of $\delta \in (0, 1)$
  depending only on $\kappa$ for the single-step bound $2 \delta^m$ across all $m \in \mathbb{N}$
  and the sharp symmetric two-interval Chebyshev rate
  $2 ((\kappa - 1)/(\kappa + 1))^{\lfloor m/2 \rfloor}$.
* `Papers.arxiv_2208_01390.IsSpectrallyEquivalentInvElliptic`,
  `Papers.arxiv_2208_01390.weightedInexactPrecond`,
  `Papers.arxiv_2208_01390.condNumber_weightedInexactPrecond_bounds`,
  `Papers.arxiv_2208_01390.weightedInexactPrecond_minres_exists_delta`, and
  `Papers.arxiv_2208_01390.weightedInexactPrecond_minres_chebyshev`: `\eqref{eq:inexact}`--
  `\eqref{eq:ineq}` and Theorem 5.3 for inexact solvers $\widetilde{S}_{\mathbf{r}, h}$.

## Source correspondence

* Section 5 (`\label{sec:precond}`, `ROF20211230.tex`):
  * Riesz operator $\mathcal{B}_h(\mathbf{r})$ and block form `\eqref{eq:Br}` (lines 528--553):
    `ellipticBlockOp`, `ellipticBlockEquiv`, `weightedExactPrecond`,
    `weightedExactPrecond_def_pairing`, `weightedExactPrecond_symm_eq_block_diag`,
    `isRieszPreconditioner_weightedExactPrecond`, `discreteExactPrecond`.
  * Theorem 5.1 (`\label{thm:condexact}`, lines 557--582): `norm_weightedExactPrecond_eq_one`,
    `norm_weightedExactPrecond_symm_eq_one`, `norm_weightedExactPrecondOp_le`,
    `norm_weightedExactPrecondOp_symm_le`, `condNumber_weightedExactPrecond_bounds`,
    `condNumber_discreteExactPrecond_bounds`.
  * Theorem 5.2 (`\label{thm:conexact}`, lines 589--606): `minresRateFromCondNumber`,
    `weightedPrecondMinresIterate`, `weightedExactPrecond_minres_exists_delta`,
    `weightedExactPrecond_minres_chebyshev`, `discreteExactPrecond_minres_exists_delta`,
    `discreteExactPrecond_minres_chebyshev`.
  * Inexact preconditioner `\eqref{eq:inexact}` and `\eqref{eq:spec}` (lines 625--648):
    `IsSpectrallyEquivalentInvElliptic`, `weightedInexactPrecond`, `discreteInexactPrecond`.
  * Theorem 5.3 and `\eqref{eq:ineq}` (lines 651--696):
    `isRieszPreconditioner_weightedInexactPrecond`,
    `norm_weightedInexactPrecond_comp_exact_symm_le`,
    `norm_exactPrecond_comp_inexact_symm_le`, `condNumber_weightedInexactPrecond_bounds`,
    `weightedInexactPrecond_minres_exists_delta`, `weightedInexactPrecond_minres_chebyshev`,
    `condNumber_discreteInexactPrecond_bounds`, `discreteInexactPrecond_minres_exists_delta`,
    `discreteInexactPrecond_minres_chebyshev`.

## Formalization Notes

* Theorems 5.2 and 5.3 (`ROF20211230.tex`, lines 598--601 and 666--669) state that one can take
  $\delta = (\kappa - 1) / (\kappa + 1)$ directly in the per-step $2 \delta^m$ bound, rather than
  exponent $\lfloor m / 2 \rfloor$ as in Mardal--Winther Theorem 2.2 (formalized in
  `*_minres_chebyshev`). When $1 < \kappa < 3$ and $m = 1$, $2((\kappa - 1)/(\kappa + 1))^1 < 1$,
  which fails on the 1D mesh `unitIntervalMesh` (counterexample formalized in
  `MinresCounterexample.lean` and documented in `README.md#formalization-notes`). Meanwhile, the
  first claim of
  both theorems ($\exists \delta \in (0, 1)$ depending only on $\kappa$ with $2 \delta^m$ decay for
  all $m \in \mathbb{N}$) holds unconditionally via `minresRateFromCondNumber κ`.
-/

public section

namespace Papers.arxiv_2208_01390

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}

local notation "ΩSet" => (Ω : Set (EuclideanSpace ℝ (Fin d)))
local notation "μΩ" => volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
local notation "VecSub" => piecewiseConstVecSubspace Ω mesh
local notation "EW" => EllipticWeight Ω mesh
local notation "WFlux" => WeightedFluxSpace
local notation "WPot" => WeightedPotentialSpace
local notation "WMult" => WeightedMultiplierSpace
local notation "WPrimal" => WeightedPrimalSpace
local notation "WDisc" => WeightedDiscreteSpace
local notation "newW" => newtonEllipticWeight
local notation "NewSp" => NewtonWeightedSpace

/-! ### Elliptic second block $S_{\mathbf{r}, h}$ and exact Riesz preconditioner $\mathcal{B}_h$ -/

section ExactPreconditioner

/-- The SPD elliptic second diagonal block $S_{\mathbf{r}, h} : U_h \to U_h^*$ discretizing
$I - \alpha \nabla \cdot (H(\mathbf{r}) \nabla)$ with homogeneous Neumann boundary conditions
(`ROF20211230.tex`, lines 544--548). -/
noncomputable def ellipticBlockOp (M : EW) {α : ℝ} (hα : 0 < α) :
    WPot M hα →L[ℝ] StrongDual ℝ (WPot M hα) :=
  ContinuousLinearMap.realInnerForm (WPot M hα)

/-- Agreement of `ellipticBlockOp` with the inner product on `WeightedPotentialSpace M hα`. -/
theorem ellipticBlockOp_eq_inner (M : EW) {α : ℝ} (hα : 0 < α) (u v : WPot M hα) :
    ellipticBlockOp M hα u v = ⟪u, v⟫_ℝ :=
  ContinuousLinearMap.realInnerForm_apply u v

/-- Explicit variational pairing formula for `ellipticBlockOp`. -/
@[simp]
theorem ellipticBlockOp_apply (M : EW) {α : ℝ} (hα : 0 < α) (u v : WPot M hα) :
    ellipticBlockOp M hα u v =
      ⟪TauCeti.W1p.value u.val.1, TauCeti.W1p.value v.val.1⟫_ℝ +
        ∫ x in ΩSet, α * ⟪M.op x (TauCeti.W1p.gradient u.val.1 x),
          TauCeti.W1p.gradient v.val.1 x⟫_ℝ :=
  (ellipticBlockOp_eq_inner M hα u v).trans (WeightedPotentialSpace.inner_eq M hα u v)

/-- Symmetry of `ellipticBlockOp`. -/
theorem ellipticBlockOp_symm (M : EW) {α : ℝ} (hα : 0 < α) (u v : WPot M hα) :
    ellipticBlockOp M hα u v = ellipticBlockOp M hα v u :=
  (ellipticBlockOp_eq_inner M hα u v).trans ((real_inner_comm v u).trans
    (ellipticBlockOp_eq_inner M hα v u).symm)

/-- Topological linear isomorphism $S_{\mathbf{r}, h} : U_h \simeq U_h^*$ on a conforming simplex
mesh (`ROF20211230.tex`, lines 549--550). -/
noncomputable def ellipticBlockEquiv [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    WPot M hα ≃L[ℝ] StrongDual ℝ (WPot M hα) :=
  have := finiteDimensional_weightedPotentialSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WPot M hα)
  (InnerProductSpace.toDual ℝ (WPot M hα)).toContinuousLinearEquiv

/-- Evaluation of `ellipticBlockEquiv` agrees with `ellipticBlockOp`. -/
@[simp]
theorem ellipticBlockEquiv_apply [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) (u v : WPot M hα) :
    ellipticBlockEquiv M hmesh hα u v = ellipticBlockOp M hα u v := by
  have := finiteDimensional_weightedPotentialSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WPot M hα)
  rw [ellipticBlockOp_eq_inner]
  change (InnerProductSpace.toDual ℝ (WPot M hα)) u v = ⟪u, v⟫_ℝ
  simp

/-- Newton-weighted elliptic second diagonal block $S_{\mathbf{r}, h} : U_h \to U_h^*$. -/
@[expose] noncomputable def newtonEllipticBlockOp [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    WPot (newW hmesh hβ r) hα →L[ℝ] StrongDual ℝ (WPot (newW hmesh hβ r) hα) :=
  ellipticBlockOp (newW hmesh hβ r) hα

/-- Newton-weighted elliptic second block isomorphism $S_{\mathbf{r}, h} : U_h \simeq U_h^*$. -/
@[expose] noncomputable def newtonEllipticBlockEquiv [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    WPot (newW hmesh hβ r) hα ≃L[ℝ] StrongDual ℝ (WPot (newW hmesh hβ r) hα) :=
  ellipticBlockEquiv (newW hmesh hβ r) hmesh hα

/-- Exact Riesz block-diagonal preconditioner as a topological linear equivalence
$\mathcal{B}_h : X_r^* \simeq X_r$. -/
noncomputable def weightedExactPrecondEquiv [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    StrongDual ℝ (WDisc M hα) ≃L[ℝ] WDisc M hα :=
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  (InnerProductSpace.toDual ℝ (WDisc M hα)).symm.toContinuousLinearEquiv

/-- The exact Riesz block-diagonal preconditioner $\mathcal{B}_h : X_r^* \to X_r$ induced by the
weighted inner product `⟪·, ·⟫_{X_r}` (`ROF20211230.tex`, lines 528--540). -/
noncomputable def weightedExactPrecond [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    StrongDual ℝ (WDisc M hα) →L[ℝ] WDisc M hα :=
  (weightedExactPrecondEquiv M hmesh hα : StrongDual ℝ (WDisc M hα) →L[ℝ] WDisc M hα)

/-- Evaluation of `weightedExactPrecondEquiv` agrees with `weightedExactPrecond`. -/
@[simp]
theorem weightedExactPrecondEquiv_apply [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    (φ : StrongDual ℝ (WDisc M hα)) :
    weightedExactPrecondEquiv M hmesh hα φ = weightedExactPrecond M hmesh hα φ := by rfl

/-- Defining Riesz duality pairing `(B_h φ, y)_{X_r} = φ y` (`ROF20211230.tex`, line 531). -/
theorem weightedExactPrecond_def_pairing [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    (φ : StrongDual ℝ (WDisc M hα)) (y : WDisc M hα) :
    ⟪weightedExactPrecond M hmesh hα φ, y⟫_ℝ = φ y := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  change ⟪(InnerProductSpace.toDual ℝ (WDisc M hα)).symm φ, y⟫_ℝ = φ y
  exact InnerProductSpace.toDual_symm_apply

/-- Exact action of `(weightedExactPrecondEquiv M hmesh hα).symm` as `InnerProductSpace.toDual`. -/
theorem weightedExactPrecondEquiv_symm_apply [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    [CompleteSpace (WDisc M hα)] (x : WDisc M hα) :
    (weightedExactPrecondEquiv M hmesh hα).symm x = InnerProductSpace.toDual ℝ (WDisc M hα) x := by
  apply (weightedExactPrecondEquiv M hmesh hα).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, weightedExactPrecondEquiv_apply]
  exact ext_inner_right ℝ fun y ↦
    ((weightedExactPrecond_def_pairing M hmesh hα _ y).trans
      InnerProductSpace.toDual_apply_apply).symm

/-- Exact SPD Riesz preconditioner property of `weightedExactPrecond` with spectral constants
`c₁ = 1` and `c₂ = 1`. -/
theorem isRieszPreconditioner_weightedExactPrecond [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    (weightedExactPrecond M hmesh hα).IsRieszPreconditioner 1 1 :=
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  ContinuousLinearMap.isRieszPreconditioner_toDual_symm (W := WDisc M hα)

/-- Identification of `(isRieszPreconditioner_weightedExactPrecond).toEquiv` with
`weightedExactPrecondEquiv`. -/
theorem toEquiv_weightedExactPrecond_eq [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) [CompleteSpace (WDisc M hα)] :
    (isRieszPreconditioner_weightedExactPrecond M hmesh hα).toEquiv =
      weightedExactPrecondEquiv M hmesh hα := by
  ext φ
  exact ((isRieszPreconditioner_weightedExactPrecond M hmesh hα).toEquiv_apply φ).trans
    (weightedExactPrecondEquiv_apply M hmesh hα φ).symm

/-- Explicit block-diagonal form of $\mathcal{B}_h^{-1} = \mathrm{diag}(\alpha H, S_{\mathbf{r}, h},
\alpha^{-1} H^{-1})$ matching `\eqref{eq:Br}` (`ROF20211230.tex`, lines 535--540). -/
theorem weightedExactPrecond_symm_eq_block_diag [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) (x y : WDisc M hα) :
    (weightedExactPrecondEquiv M hmesh hα).symm x y =
      (∫ z in ΩSet, α * ⟪M.op z (x.fst.fst.val.1 z), y.fst.fst.val.1 z⟫_ℝ) +
        ellipticBlockOp M hα x.fst.snd y.fst.snd +
        (∫ z in ΩSet, α⁻¹ * ⟪M.invOp z (x.snd.val.1 z), y.snd.val.1 z⟫_ℝ) := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  rw [weightedExactPrecondEquiv_symm_apply]
  change ⟪x, y⟫_ℝ = _
  rw [inner_weightedDiscreteSpace_eq, ellipticBlockOp_apply]
  ring

/-- Unit operator norm `‖B_h‖ = 1` (`ROF20211230.tex`, line 571). -/
theorem norm_weightedExactPrecond_eq_one [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    ‖weightedExactPrecond M hmesh hα‖ = 1 := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  have := nontrivial_weightedDiscreteSpace M hmesh hα
  obtain ⟨x, hx⟩ := exists_ne (0 : WDisc M hα)
  let φ := (InnerProductSpace.toDual ℝ (WDisc M hα)) x
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hx ((InnerProductSpace.toDual ℝ (WDisc M hα)).injective (by
    simpa [φ] using h0))
  have hnorm_Bφ : ‖weightedExactPrecond M hmesh hα φ‖ = ‖φ‖ := by
    change ‖(InnerProductSpace.toDual ℝ (WDisc M hα)).symm φ‖ = ‖φ‖
    simp [φ]
  have hle : ‖weightedExactPrecond M hmesh hα‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦
      (isRieszPreconditioner_weightedExactPrecond M hmesh hα).norm_apply_le ψ
  have hge : 1 ≤ ‖weightedExactPrecond M hmesh hα‖ := by
    have h0 := (weightedExactPrecond M hmesh hα).le_opNorm φ
    rw [hnorm_Bφ] at h0
    exact le_of_mul_le_mul_right (by simpa [one_mul] using h0) (norm_pos_iff.mpr hφ_ne)
  exact le_antisymm hle hge

/-- Unit inverse operator norm `‖B_h⁻¹‖ = 1` (`ROF20211230.tex`, line 571). -/
theorem norm_weightedExactPrecond_symm_eq_one [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    ‖((weightedExactPrecondEquiv M hmesh hα).symm :
        WDisc M hα →L[ℝ] StrongDual ℝ (WDisc M hα))‖ = 1 := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  have := nontrivial_weightedDiscreteSpace M hmesh hα
  obtain ⟨x, hx⟩ := exists_ne (0 : WDisc M hα)
  have hle : ‖((weightedExactPrecondEquiv M hmesh hα).symm :
      WDisc M hα →L[ℝ] StrongDual ℝ (WDisc M hα))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      change ‖(weightedExactPrecondEquiv M hmesh hα).symm y‖ ≤ 1 * ‖y‖
      rw [weightedExactPrecondEquiv_symm_apply, (InnerProductSpace.toDual ℝ (WDisc M hα)).norm_map,
        one_mul]
  have hge : 1 ≤ ‖((weightedExactPrecondEquiv M hmesh hα).symm :
      WDisc M hα →L[ℝ] StrongDual ℝ (WDisc M hα))‖ := by
    have h0 := (((weightedExactPrecondEquiv M hmesh hα).symm :
      WDisc M hα →L[ℝ] StrongDual ℝ (WDisc M hα))).le_opNorm x
    change ‖(weightedExactPrecondEquiv M hmesh hα).symm x‖ ≤ _ at h0
    rw [weightedExactPrecondEquiv_symm_apply,
      (InnerProductSpace.toDual ℝ (WDisc M hα)).norm_map x] at h0
    exact le_of_mul_le_mul_right (by simpa [one_mul] using h0) (norm_pos_iff.mpr hx)
  exact le_antisymm hle hge

/-- Newton-weighted exact Riesz block-diagonal preconditioner $\mathcal{B}_h(\mathbf{r})$. -/
@[expose] noncomputable def discreteExactPrecond [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    StrongDual ℝ (NewSp hmesh hα hβ r) →L[ℝ] NewSp hmesh hα hβ r :=
  weightedExactPrecond (newW hmesh hβ r) hmesh hα

/-- Newton-weighted exact Riesz block-diagonal preconditioner equivalence. -/
@[expose] noncomputable def discreteExactPrecondEquiv [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    StrongDual ℝ (NewSp hmesh hα hβ r) ≃L[ℝ] NewSp hmesh hα hβ r :=
  weightedExactPrecondEquiv (newW hmesh hβ r) hmesh hα

/-- Exact SPD Riesz preconditioner property of `discreteExactPrecond`. -/
theorem isRieszPreconditioner_discreteExactPrecond [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    (discreteExactPrecond hmesh hα hβ r).IsRieszPreconditioner 1 1 :=
  isRieszPreconditioner_weightedExactPrecond (newW hmesh hβ r) hmesh hα

end ExactPreconditioner

/-! ### Theorem 5.1: Uniform condition number bound for $\mathcal{B}_h \mathcal{A}_h$ -/

section ExactConditionNumber

/-- The preconditioned linear operator $\mathcal{B}_h \mathcal{A}_h : X_r \simeq X_r$. -/
noncomputable def weightedExactPrecondOp [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    WDisc M hα ≃L[ℝ] WDisc M hα :=
  (weightedSaddleEquiv M hmesh hα).trans (weightedExactPrecondEquiv M hmesh hα)

/-- Action of `weightedExactPrecondOp`. -/
@[simp]
theorem weightedExactPrecondOp_apply [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) (x : WDisc M hα) :
    weightedExactPrecondOp M hmesh hα x =
      weightedExactPrecond M hmesh hα (weightedSaddleEquiv M hmesh hα x) := by rfl

/-- Exact norm identity `‖B_h (A_h x)‖ = ‖A_h x‖` (`ROF20211230.tex`, line 575). -/
theorem norm_weightedExactPrecondOp_apply_eq [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) (x : WDisc M hα) :
    ‖weightedExactPrecondOp M hmesh hα x‖ = ‖weightedSaddleEquiv M hmesh hα x‖ := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  rw [weightedExactPrecondOp_apply]
  change ‖(InnerProductSpace.toDual ℝ (WDisc M hα)).symm _‖ = _
  simp

/-- Uniform forward norm bound `‖B_h A_h‖ ≤ C = saddleUpperBound 2` (`ROF20211230.tex`, line 575).
-/
theorem norm_weightedExactPrecondOp_le [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    ‖(weightedExactPrecondOp M hmesh hα : WDisc M hα →L[ℝ] WDisc M hα)‖ ≤
      saddleUpperBound 2 := by
  rw [saddleUpperBound_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x ↦ ?_
  change ‖weightedExactPrecondOp M hmesh hα x‖ ≤ 2 * ‖x‖
  rw [norm_weightedExactPrecondOp_apply_eq]
  exact ((weightedSaddleEquiv M hmesh hα : WDisc M hα →L[ℝ]
    StrongDual ℝ (WDisc M hα)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right
      ((norm_weightedSaddleEquiv_le M hmesh hα).trans_eq (saddleUpperBound_def 2))
      (norm_nonneg x))

/-- Uniform inverse norm bound `‖(B_h A_h)⁻¹‖ ≤ (saddleLowerBound 2 (1 / 2) 1)⁻¹`
(`ROF20211230.tex`, line 579). -/
theorem norm_weightedExactPrecondOp_symm_le [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    ‖((weightedExactPrecondOp M hmesh hα).symm : WDisc M hα →L[ℝ] WDisc M hα)‖ ≤
      (saddleLowerBound 2 (1 / 2) 1)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (inv_nonneg.mpr (saddleLowerBound_pos (by norm_num) one_half_pos zero_lt_one).le) fun x ↦ ?_
  have hs : (weightedExactPrecondOp M hmesh hα).symm x =
      (weightedSaddleEquiv M hmesh hα).symm ((weightedExactPrecondEquiv M hmesh hα).symm x) := by
    rfl
  change ‖(weightedExactPrecondOp M hmesh hα).symm x‖ ≤ (saddleLowerBound 2 (1 / 2) 1)⁻¹ * ‖x‖
  rw [hs]
  have h1 := (((weightedSaddleEquiv M hmesh hα).symm :
    StrongDual ℝ (WDisc M hα) →L[ℝ] WDisc M hα).le_opNorm
    ((weightedExactPrecondEquiv M hmesh hα).symm x)).trans
    (mul_le_mul_of_nonneg_right (norm_weightedSaddleEquiv_symm_le M hmesh hα) (norm_nonneg _))
  have h2 : ‖(weightedExactPrecondEquiv M hmesh hα).symm x‖ ≤ 1 * ‖x‖ :=
    (((weightedExactPrecondEquiv M hmesh hα).symm :
      WDisc M hα →L[ℝ] StrongDual ℝ (WDisc M hα)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_weightedExactPrecond_symm_eq_one M hmesh hα).le
        (norm_nonneg x))
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq (one_mul _))
    (inv_nonneg.mpr (saddleLowerBound_pos (by norm_num) one_half_pos zero_lt_one).le))

/-- **Theorem 5.1 (`thm:condexact`)** for general `EllipticWeight`: uniform condition number bound
$1 \le \kappa(\mathcal{B}_h \mathcal{A}_h) \le C / c = 44$ independent of $\mathbf{r}, \alpha,
\beta$, and $h$ (`ROF20211230.tex`, lines 557--582). -/
theorem condNumber_weightedExactPrecond_bounds [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    1 ≤ (weightedExactPrecondOp M hmesh hα).condNumber ∧
      (weightedExactPrecondOp M hmesh hα).condNumber ≤
        saddleUpperBound 2 / saddleLowerBound 2 (1 / 2) 1 := by
  have := nontrivial_weightedDiscreteSpace M hmesh hα
  exact ⟨(weightedExactPrecondOp M hmesh hα).one_le_condNumber,
    (weightedExactPrecondOp M hmesh hα).condNumber_le_of_bounds
      (by rw [saddleUpperBound_def]; norm_num)
      (norm_weightedExactPrecondOp_le M hmesh hα) (norm_weightedExactPrecondOp_symm_le M hmesh hα)⟩

/-- Newton preconditioned operator $\mathcal{B}_h(\mathbf{r}) \mathcal{A}_h(\mathbf{r})$. -/
@[expose] noncomputable def discreteExactPrecondOp [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    NewSp hmesh hα hβ r ≃L[ℝ] NewSp hmesh hα hβ r :=
  weightedExactPrecondOp (newW hmesh hβ r) hmesh hα

/-- **Theorem 5.1 (`thm:condexact`)** for Newton linearization:
$1 \le \kappa(\mathcal{B}_h(\mathbf{r}) \mathcal{A}_h(\mathbf{r})) \le C / c = 44$
(`ROF20211230.tex`, lines 557--566). -/
theorem condNumber_discreteExactPrecond_bounds [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    1 ≤ (discreteExactPrecondOp hmesh hα hβ r).condNumber ∧
      (discreteExactPrecondOp hmesh hα hβ r).condNumber ≤
        saddleUpperBound 2 / saddleLowerBound 2 (1 / 2) 1 :=
  condNumber_weightedExactPrecond_bounds (newW hmesh hβ r) hmesh hα

/-- Explicit numerical upper bound $\kappa(\mathcal{B}_h(\mathbf{r}) \mathcal{A}_h(\mathbf{r}))
\le 44$. -/
theorem condNumber_discreteExactPrecond_le_44 [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    (discreteExactPrecondOp hmesh hα hβ r).condNumber ≤ 44 :=
  (condNumber_discreteExactPrecond_bounds hmesh hα hβ r).2.trans_eq
    (by rw [saddleUpperBound_def, saddleLowerBound_def]; norm_num)

end ExactConditionNumber

/-! ### Theorem 5.2: Uniform preconditioned MINRES convergence for $\mathcal{B}_h$ -/

section ExactMINRESConvergence

/-- Per-step MINRES contraction factor
$\delta(\kappa) = \max(1/2, ((\kappa - 1)/(\kappa + 1))^{1/3}) \in (0, 1)$, depending only on
$\kappa \ge 1$ and satisfying $((κ - 1)/(κ + 1))^{\lfloor m / 2 \rfloor} \le \delta(\kappa)^m$
for all $m \ge 2$ while $1 \le 2 \delta(\kappa)^1$ covers $m = 1$. -/
noncomputable def minresRateFromCondNumber (κ : ℝ) : ℝ :=
  max (1 / 2) (((κ - 1) / (κ + 1)) ^ (1 / 3 : ℝ))

/-- Strict interior membership `minresRateFromCondNumber κ ∈ (0, 1)` for every `κ ≥ 1`. -/
theorem minresRateFromCondNumber_mem_Ioo {κ : ℝ} (hκ : 1 ≤ κ) :
    minresRateFromCondNumber κ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq0 : 0 ≤ (κ - 1) / (κ + 1) := div_nonneg (sub_nonneg.mpr hκ) (by linarith)
  have hq1 : (κ - 1) / (κ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hpow_lt : ((κ - 1) / (κ + 1)) ^ (1 / 3 : ℝ) < 1 :=
    Real.rpow_lt_one hq0 hq1 (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) hpow_lt⟩

/-- Preconditioned MINRES iterate on `WeightedDiscreteSpace M hα`, bundling finite-dimensionality
on a conforming simplex mesh. -/
noncomputable def weightedPrecondMinresIterate [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {B : StrongDual ℝ (WDisc M hα) →L[ℝ] WDisc M hα} {c₁ c₂ : ℝ}
    (hB : B.IsRieszPreconditioner c₁ c₂)
    (A : WDisc M hα ≃L[ℝ] StrongDual ℝ (WDisc M hα))
    (f : StrongDual ℝ (WDisc M hα)) (x₀ : WDisc M hα) (m : ℕ) : WDisc M hα :=
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  hB.precondMinresIterate A f x₀ m

/-- Equality of `weightedPrecondMinresIterate` with `precondMinresIterate` whenever
`[FiniteDimensional ℝ (WDisc M hα)]` is available. -/
theorem weightedPrecondMinresIterate_eq [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {B : StrongDual ℝ (WDisc M hα) →L[ℝ] WDisc M hα} {c₁ c₂ : ℝ}
    (hB : B.IsRieszPreconditioner c₁ c₂) [FiniteDimensional ℝ (WDisc M hα)]
    (A : WDisc M hα ≃L[ℝ] StrongDual ℝ (WDisc M hα))
    (f : StrongDual ℝ (WDisc M hα)) (x₀ : WDisc M hα) (m : ℕ) :
    weightedPrecondMinresIterate M hmesh hα hB A f x₀ m =
      hB.precondMinresIterate A f x₀ m := by rfl

private lemma precondMinres_single_step_rate {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    {B : StrongDual ℝ X →L[ℝ] X} {c₁ c₂ : ℝ} (hB : B.IsRieszPreconditioner c₁ c₂)
    (A : X ≃L[ℝ] StrongDual ℝ X) (hAsym : ∀ u v : X, A u v = A v u) (x x₀ : X) (m : ℕ) :
    let δ := minresRateFromCondNumber (A.trans hB.toEquiv).condNumber
    let x_m := hB.precondMinresIterate A (A x) x₀ m
    Real.sqrt (A (x - x_m) (B (A (x - x_m)))) ≤
      2 * δ ^ m * Real.sqrt (A (x - x₀) (B (A (x - x₀)))) := by
  intro δ x_m
  let T := A.trans hB.toEquiv
  have hκ : 1 ≤ T.condNumber := T.one_le_condNumber
  let q := (T.condNumber - 1) / (T.condNumber + 1)
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hκ) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rcases eq_or_ne m 1 with rfl | hm1
  · have hmono := ContinuousLinearMap.rieszDualNorm_sub_precondMinres_antitone hB A (A x) x₀
      (Nat.zero_le 1)
    dsimp only at hmono
    rw [ContinuousLinearMap.IsRieszPreconditioner.precondMinresIterate_zero,
      ContinuousLinearMap.rieszDualNorm_def, ContinuousLinearMap.rieszDualNorm_def,
      ← map_sub, ← map_sub] at hmono
    have h2d : 1 ≤ 2 * δ ^ 1 := by
      rw [pow_one]
      dsimp only [δ, minresRateFromCondNumber]
      linarith only [le_max_left (1 / 2 : ℝ) (q ^ (1 / 3 : ℝ))]
    calc Real.sqrt (A (x - x_m) (B (A (x - x_m))))
        ≤ 1 * Real.sqrt (A (x - x₀) (B (A (x - x₀)))) := by simpa only [one_mul] using hmono
      _ ≤ (2 * δ ^ 1) * Real.sqrt (A (x - x₀) (B (A (x - x₀)))) :=
          mul_le_mul_of_nonneg_right h2d (Real.sqrt_nonneg _)
  · have hcheb := ContinuousLinearMap.sqrt_sub_precondMinres_le_condNumber hB A hAsym x x₀ m
    dsimp only at hcheb
    refine hcheb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      (Real.sqrt_nonneg _))
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num
    · have hm2 : 2 ≤ m := by omega
      rcases eq_or_lt_of_le hq0 with hqeq | hqpos
      · have hdiv_ne : m / 2 ≠ 0 := by omega
        change q ^ (m / 2) ≤ δ ^ m
        rw [← hqeq, zero_pow hdiv_ne]
        exact pow_nonneg (minresRateFromCondNumber_mem_Ioo hκ).1.le m
      · have hm_le : (m : ℝ) / 3 ≤ ((m / 2 : ℕ) : ℝ) := by
          have hnat : m ≤ 3 * (m / 2) := by omega
          have hcast : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith only [hcast]
        calc q ^ (m / 2) = q ^ ((m / 2 : ℕ) : ℝ) := (Real.rpow_natCast q (m / 2)).symm
          _ ≤ q ^ ((m : ℝ) / 3) :=
              Real.rpow_le_rpow_of_exponent_ge hqpos hq1.le hm_le
          _ = (q ^ (1 / 3 : ℝ)) ^ (m : ℝ) := by
              rw [← Real.rpow_mul hq0]; congr 1; ring
          _ = (q ^ (1 / 3 : ℝ)) ^ m := Real.rpow_natCast _ m
          _ ≤ δ ^ m := pow_le_pow_left₀ (Real.rpow_nonneg hq0 _) (le_max_right _ _) m

/-- Pairing identity connecting `weightedExactPrecondOp` with the `B_h`-dual residual form
$\langle \mathcal{B}_h \mathcal{A}_h y, \mathcal{A}_h y \rangle$. -/
theorem weightedSaddleEquiv_apply_exactPrecondOp [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) (y : WDisc M hα) :
    weightedSaddleEquiv M hmesh hα y (weightedExactPrecondOp M hmesh hα y) =
      weightedSaddleEquiv M hmesh hα y
        (weightedExactPrecond M hmesh hα (weightedSaddleEquiv M hmesh hα y)) := by
  rw [weightedExactPrecondOp_apply]

/-- **Theorem 5.2 (`thm:conexact`, Part 1)** for general `EllipticWeight`: there exists
$\delta \in (0, 1)$, depending only on $\kappa(\mathcal{B}_h \mathcal{A}_h)$, such that
for every $x, x^0 \in X_r$ and every $m \in \mathbb{N}$, the preconditioned MINRES residual
decays at rate $2 \delta^m$ (`ROF20211230.tex`, lines 589--597). -/
theorem weightedExactPrecond_minres_exists_delta [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x x₀ : WDisc M hα) (m : ℕ),
      let hB := isRieszPreconditioner_weightedExactPrecond M hmesh hα
      let A := weightedSaddleEquiv M hmesh hα
      let x_m := weightedPrecondMinresIterate M hmesh hα hB A (A x) x₀ m
      Real.sqrt (A (x - x_m) (weightedExactPrecond M hmesh hα (A (x - x_m)))) ≤
        2 * δ ^ m * Real.sqrt (A (x - x₀) (weightedExactPrecond M hmesh hα (A (x - x₀)))) := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  have := nontrivial_weightedDiscreteSpace M hmesh hα
  let hB := isRieszPreconditioner_weightedExactPrecond M hmesh hα
  let A := weightedSaddleEquiv M hmesh hα
  have hcond :
      (A.trans hB.toEquiv).condNumber = (weightedExactPrecondOp M hmesh hα).condNumber := by
    congr 1; ext y
    exact (hB.toEquiv_apply (A y)).trans (weightedExactPrecondOp_apply M hmesh hα y).symm
  refine ⟨minresRateFromCondNumber (weightedExactPrecondOp M hmesh hα).condNumber,
    minresRateFromCondNumber_mem_Ioo (condNumber_weightedExactPrecond_bounds M hmesh hα).1,
    fun x x₀ m ↦ ?_⟩
  have hstep := precondMinres_single_step_rate hB A
    (fun u v ↦ by
      dsimp only [A]
      rw [weightedSaddleEquiv_apply, weightedSaddleEquiv_apply]
      exact weightedSaddleOp_symm M hα u v)
    x x₀ m
  dsimp only at hstep ⊢
  rwa [hcond, ← weightedPrecondMinresIterate_eq M hmesh hα] at hstep

/-- **Theorem 5.2 (`thm:conexact`, Part 2)** for general `EllipticWeight`: sharp two-interval
Chebyshev MINRES convergence rate (`Mardal2011`, Theorem 2.2) with exponent $\lfloor m / 2 \rfloor$,
both in $\kappa(\mathcal{B}_h \mathcal{A}_h)$ and in the uniform ratio $(C - c)/(C + c) = 43/45$
(`ROF20211230.tex`, lines 598--606). -/
theorem weightedExactPrecond_minres_chebyshev [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α) (x x₀ : WDisc M hα)
    (m : ℕ) :
    let hB := isRieszPreconditioner_weightedExactPrecond M hmesh hα
    let A := weightedSaddleEquiv M hmesh hα
    let x_m := weightedPrecondMinresIterate M hmesh hα hB A (A x) x₀ m
    let κ := (weightedExactPrecondOp M hmesh hα).condNumber
    Real.sqrt (A (x - x_m) (weightedExactPrecond M hmesh hα (A (x - x_m)))) ≤
      2 * ((κ - 1) / (κ + 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (weightedExactPrecond M hmesh hα (A (x - x₀)))) ∧
    Real.sqrt (A (x - x_m) (weightedExactPrecond M hmesh hα (A (x - x_m)))) ≤
      2 * ((saddleUpperBound 2 - saddleLowerBound 2 (1 / 2) 1) /
          (saddleUpperBound 2 + saddleLowerBound 2 (1 / 2) 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (weightedExactPrecond M hmesh hα (A (x - x₀)))) := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  have := nontrivial_weightedDiscreteSpace M hmesh hα
  let hB := isRieszPreconditioner_weightedExactPrecond M hmesh hα
  let A := weightedSaddleEquiv M hmesh hα
  have hcond :
      (A.trans hB.toEquiv).condNumber = (weightedExactPrecondOp M hmesh hα).condNumber := by
    congr 1; ext y
    exact (hB.toEquiv_apply (A y)).trans (weightedExactPrecondOp_apply M hmesh hα y).symm
  have h1 := ContinuousLinearMap.sqrt_sub_precondMinres_le_condNumber hB A
    (fun u v ↦ by
      dsimp only [A]
      rw [weightedSaddleEquiv_apply, weightedSaddleEquiv_apply]
      exact weightedSaddleOp_symm M hα u v)
    x x₀ m
  have h2 := ContinuousLinearMap.sqrt_sub_precondMinres_le_of_condNumber_le hB A
    (fun u v ↦ by
      dsimp only [A]
      rw [weightedSaddleEquiv_apply, weightedSaddleEquiv_apply]
      exact weightedSaddleOp_symm M hα u v)
    (hcond ▸ (condNumber_weightedExactPrecond_bounds M hmesh hα).2) x x₀ m
  have hrat : (saddleUpperBound 2 / saddleLowerBound 2 (1 / 2) 1 - 1) /
      (saddleUpperBound 2 / saddleLowerBound 2 (1 / 2) 1 + 1) =
      (saddleUpperBound 2 - saddleLowerBound 2 (1 / 2) 1) /
        (saddleUpperBound 2 + saddleLowerBound 2 (1 / 2) 1) := by
    rw [saddleUpperBound_def, saddleLowerBound_def]; norm_num
  dsimp only at h1 h2 ⊢
  rw [hcond, ← weightedPrecondMinresIterate_eq M hmesh hα] at h1
  rw [hrat, ← weightedPrecondMinresIterate_eq M hmesh hα] at h2
  exact ⟨h1, h2⟩

/-- **Theorem 5.2 (`thm:conexact`, Part 1)** for Newton linearization: $\exists \delta \in (0, 1)$
depending only on $\kappa(\mathcal{B}_h(\mathbf{r}) \mathcal{A}_h(\mathbf{r}))$ with $2 \delta^m$
contraction across all $m \in \mathbb{N}$. -/
theorem discreteExactPrecond_minres_exists_delta [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x x₀ : NewSp hmesh hα hβ r) (m : ℕ),
      let hB := isRieszPreconditioner_discreteExactPrecond hmesh hα hβ r
      let A := discreteSaddleEquiv hmesh hα hβ r
      let x_m := weightedPrecondMinresIterate (newW hmesh hβ r) hmesh hα hB A (A x) x₀ m
      Real.sqrt (A (x - x_m) (discreteExactPrecond hmesh hα hβ r (A (x - x_m)))) ≤
        2 * δ ^ m *
          Real.sqrt (A (x - x₀) (discreteExactPrecond hmesh hα hβ r (A (x - x₀)))) := by
  exact weightedExactPrecond_minres_exists_delta (newW hmesh hβ r) hmesh hα

/-- **Theorem 5.2 (`thm:conexact`, Part 2)** for Newton linearization: sharp Chebyshev rate
$2 ((\kappa - 1) / (\kappa + 1))^{\lfloor m / 2 \rfloor} \le 2 (43 / 45)^{\lfloor m / 2 \rfloor}$.
-/
theorem discreteExactPrecond_minres_chebyshev [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub)
    (x x₀ : NewSp hmesh hα hβ r) (m : ℕ) :
    let hB := isRieszPreconditioner_discreteExactPrecond hmesh hα hβ r
    let A := discreteSaddleEquiv hmesh hα hβ r
    let x_m := weightedPrecondMinresIterate (newW hmesh hβ r) hmesh hα hB A (A x) x₀ m
    let κ := (discreteExactPrecondOp hmesh hα hβ r).condNumber
    Real.sqrt (A (x - x_m) (discreteExactPrecond hmesh hα hβ r (A (x - x_m)))) ≤
      2 * ((κ - 1) / (κ + 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (discreteExactPrecond hmesh hα hβ r (A (x - x₀)))) ∧
    Real.sqrt (A (x - x_m) (discreteExactPrecond hmesh hα hβ r (A (x - x_m)))) ≤
      2 * (43 / 45 : ℝ) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (discreteExactPrecond hmesh hα hβ r (A (x - x₀)))) := by
  have h := weightedExactPrecond_minres_chebyshev (newW hmesh hβ r) hmesh hα x x₀ m
  have hc : (saddleUpperBound 2 - saddleLowerBound 2 (1 / 2) 1) /
      (saddleUpperBound 2 + saddleLowerBound 2 (1 / 2) 1) = (43 / 45 : ℝ) := by
    rw [saddleUpperBound_def, saddleLowerBound_def]; norm_num
  have h2 := h.2
  rw [hc] at h2
  exact ⟨h.1, h2⟩

end ExactMINRESConvergence

/-! ### Inexact preconditioner $\widetilde{\mathcal{B}}_h$ and Theorem 5.3 -/

section InexactPreconditioner

/-- Spectral equivalence `\eqref{eq:spec}` (`ROF20211230.tex`, lines 639--641) of an inexact
elliptic inverse block $\widetilde{S}_{\mathbf{r}, h} : U_h^* \to U_h$ with respect to
$S_{\mathbf{r}, h}^{-1}$ (`(ellipticBlockEquiv M hmesh hα).symm`). -/
def IsSpectrallyEquivalentInvElliptic [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    (S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα) (c₁s c₂s : ℝ) : Prop :=
  0 < c₁s ∧ 0 < c₂s ∧ (∀ φ ψ : StrongDual ℝ (WPot M hα), φ (S_tilde ψ) = ψ (S_tilde φ)) ∧
    ∀ φ : StrongDual ℝ (WPot M hα),
      c₁s * φ ((ellipticBlockEquiv M hmesh hα).symm φ) ≤ φ (S_tilde φ) ∧
        φ (S_tilde φ) ≤ c₂s * φ ((ellipticBlockEquiv M hmesh hα).symm φ)

/-- Definitional characterization of `IsSpectrallyEquivalentInvElliptic`. -/
@[simp]
theorem isSpectrallyEquivalentInvElliptic_iff [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    (S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα) (c₁s c₂s : ℝ) :
    IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s ↔
      0 < c₁s ∧ 0 < c₂s ∧ (∀ φ ψ : StrongDual ℝ (WPot M hα), φ (S_tilde ψ) = ψ (S_tilde φ)) ∧
        ∀ φ : StrongDual ℝ (WPot M hα),
          c₁s * φ ((ellipticBlockEquiv M hmesh hα).symm φ) ≤ φ (S_tilde φ) ∧
            φ (S_tilde φ) ≤ c₂s * φ ((ellipticBlockEquiv M hmesh hα).symm φ) := by rfl

/-- Equivalence between `\eqref{eq:spec}` and `S_tilde.IsRieszPreconditioner c₁s c₂s` on
`WeightedPotentialSpace M hα`. -/
theorem isSpectrallyEquivalentInvElliptic_iff_isRieszPreconditioner [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    (S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα) (c₁s c₂s : ℝ) :
    IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s ↔
      S_tilde.IsRieszPreconditioner c₁s c₂s := by
  have := finiteDimensional_weightedPotentialSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WPot M hα)
  have hS_inv : ∀ φ : StrongDual ℝ (WPot M hα),
      φ ((ellipticBlockEquiv M hmesh hα).symm φ) = ‖φ‖ ^ 2 := fun φ ↦ by
    change φ ((InnerProductSpace.toDual ℝ (WPot M hα)).symm φ) = ‖φ‖ ^ 2
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map]
  simp only [IsSpectrallyEquivalentInvElliptic, ContinuousLinearMap.isRieszPreconditioner_iff,
    hS_inv]

/-- Canonical isometric inclusion of `WeightedFluxSpace` into `WeightedDiscreteSpace`. -/
noncomputable def fluxInjL (M : EW) {α : ℝ} (hα : 0 < α) :
    WFlux M hα →L[ℝ] WDisc M hα :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (WPrimal M hα)
      (WMult M hα)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (WPrimal M hα) (WMult M hα))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (WFlux M hα)
        (WPot M hα)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (WFlux M hα) (WPot M hα)))

/-- Canonical isometric inclusion of `WeightedPotentialSpace` into `WeightedDiscreteSpace`. -/
noncomputable def potInjL (M : EW) {α : ℝ} (hα : 0 < α) :
    WPot M hα →L[ℝ] WDisc M hα :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (WPrimal M hα)
      (WMult M hα)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (WPrimal M hα) (WMult M hα))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (WFlux M hα)
        (WPot M hα)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (WFlux M hα) (WPot M hα)))

/-- Canonical isometric inclusion of `WeightedMultiplierSpace` into `WeightedDiscreteSpace`. -/
noncomputable def multInjL (M : EW) {α : ℝ} (hα : 0 < α) :
    WMult M hα →L[ℝ] WDisc M hα :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (WPrimal M hα)
      (WMult M hα)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (WPrimal M hα) (WMult M hα))

/-- Evaluation formula for `fluxInjL`. -/
@[simp] theorem fluxInjL_apply (M : EW) {α : ℝ} (hα : 0 < α) (p : WFlux M hα) :
    fluxInjL M hα p = WithLp.toLp 2 (WithLp.toLp 2 (p, 0), 0) := by rfl

/-- Evaluation formula for `potInjL`. -/
@[simp] theorem potInjL_apply (M : EW) {α : ℝ} (hα : 0 < α) (u : WPot M hα) :
    potInjL M hα u = WithLp.toLp 2 (WithLp.toLp 2 (0, u), 0) := by rfl

/-- Evaluation formula for `multInjL`. -/
@[simp] theorem multInjL_apply (M : EW) {α : ℝ} (hα : 0 < α) (lam : WMult M hα) :
    multInjL M hα lam = WithLp.toLp 2 (0, lam) := by rfl

private lemma wdisc_toDual_symm_norm_sq (M : EW) {α : ℝ} (hα : 0 < α)
    [CompleteSpace (WFlux M hα)] [CompleteSpace (WPot M hα)] [CompleteSpace (WMult M hα)]
    [CompleteSpace (WDisc M hα)] (φ : StrongDual ℝ (WDisc M hα)) :
    ‖φ‖ ^ 2 = ‖φ.comp (fluxInjL M hα)‖ ^ 2 + ‖φ.comp (potInjL M hα)‖ ^ 2 +
      ‖φ.comp (multInjL M hα)‖ ^ 2 := by
  let x : WDisc M hα := (InnerProductSpace.toDual ℝ (WDisc M hα)).symm φ
  have h1 : (InnerProductSpace.toDual ℝ (WFlux M hα)).symm (φ.comp (fluxInjL M hα)) =
      x.fst.fst := by
    apply ext_inner_right ℝ; intro p
    rw [InnerProductSpace.toDual_symm_apply]; change φ (fluxInjL M hα p) = _
    rw [← InnerProductSpace.toDual_symm_apply (E := WDisc M hα)]; change ⟪x, fluxInjL M hα p⟫_ℝ = _
    rw [WithLp.prod_inner_apply (𝕜 := ℝ), WithLp.prod_inner_apply (𝕜 := ℝ)]
    simp [fluxInjL_apply]
  have h2 : (InnerProductSpace.toDual ℝ (WPot M hα)).symm (φ.comp (potInjL M hα)) =
      x.fst.snd := by
    apply ext_inner_right ℝ; intro u
    rw [InnerProductSpace.toDual_symm_apply]; change φ (potInjL M hα u) = _
    rw [← InnerProductSpace.toDual_symm_apply (E := WDisc M hα)]; change ⟪x, potInjL M hα u⟫_ℝ = _
    rw [WithLp.prod_inner_apply (𝕜 := ℝ), WithLp.prod_inner_apply (𝕜 := ℝ)]
    simp [potInjL_apply]
  have h3 : (InnerProductSpace.toDual ℝ (WMult M hα)).symm (φ.comp (multInjL M hα)) =
      x.snd := by
    apply ext_inner_right ℝ; intro lam
    rw [InnerProductSpace.toDual_symm_apply]; change φ (multInjL M hα lam) = _
    rw [← InnerProductSpace.toDual_symm_apply (E := WDisc M hα)]
    change ⟪x, multInjL M hα lam⟫_ℝ = _
    rw [WithLp.prod_inner_apply (𝕜 := ℝ)]
    simp [multInjL_apply]
  have nx : ‖φ‖ ^ 2 = ‖x‖ ^ 2 := by
    dsimp only [x]; rw [LinearIsometryEquiv.norm_map]
  have n1 : ‖φ.comp (fluxInjL M hα)‖ ^ 2 = ‖x.fst.fst‖ ^ 2 := by
    rw [← h1, LinearIsometryEquiv.norm_map]
  have n2 : ‖φ.comp (potInjL M hα)‖ ^ 2 = ‖x.fst.snd‖ ^ 2 := by
    rw [← h2, LinearIsometryEquiv.norm_map]
  have n3 : ‖φ.comp (multInjL M hα)‖ ^ 2 = ‖x.snd‖ ^ 2 := by
    rw [← h3, LinearIsometryEquiv.norm_map]
  have hsq : ‖x‖ ^ 2 = ‖x.fst.fst‖ ^ 2 + ‖x.fst.snd‖ ^ 2 + ‖x.snd‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq x, WithLp.prod_inner_apply (𝕜 := ℝ),
      WithLp.prod_inner_apply (𝕜 := ℝ)]
    change ⟪x.fst.fst, x.fst.fst⟫_ℝ + ⟪x.fst.snd, x.fst.snd⟫_ℝ + ⟪x.snd, x.snd⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq x.fst.fst, real_inner_self_eq_norm_sq x.fst.snd,
      real_inner_self_eq_norm_sq x.snd]
  linarith only [nx, n1, n2, n3, hsq]

/-- The inexact block-diagonal preconditioner `\eqref{eq:inexact}` replacing
$S_{\mathbf{r}, h}^{-1}$ by an inexact operator $\widetilde{S}_{\mathbf{r}, h}$
(`ROF20211230.tex`, lines 626--633). -/
noncomputable def weightedInexactPrecond [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    (S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα) :
    StrongDual ℝ (WDisc M hα) →L[ℝ] WDisc M hα :=
  have := finiteDimensional_weightedFluxSpace M hmesh hα
  have := finiteDimensional_weightedMultiplierSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WFlux M hα)
  have := FiniteDimensional.completeSpace ℝ (WMult M hα)
  let R₁ : StrongDual ℝ (WFlux M hα) →L[ℝ] WFlux M hα :=
    (InnerProductSpace.toDual ℝ (WFlux M hα)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let R₃ : StrongDual ℝ (WMult M hα) →L[ℝ] WMult M hα :=
    (InnerProductSpace.toDual ℝ (WMult M hα)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let d₁ : StrongDual ℝ (WDisc M hα) →L[ℝ] StrongDual ℝ (WFlux M hα) :=
    (ContinuousLinearMap.compL ℝ (WFlux M hα) (WDisc M hα) ℝ).flip (fluxInjL M hα)
  let d₂ : StrongDual ℝ (WDisc M hα) →L[ℝ] StrongDual ℝ (WPot M hα) :=
    (ContinuousLinearMap.compL ℝ (WPot M hα) (WDisc M hα) ℝ).flip (potInjL M hα)
  let d₃ : StrongDual ℝ (WDisc M hα) →L[ℝ] StrongDual ℝ (WMult M hα) :=
    (ContinuousLinearMap.compL ℝ (WMult M hα) (WDisc M hα) ℝ).flip (multInjL M hα)
  (fluxInjL M hα).comp (R₁.comp d₁) + (potInjL M hα).comp (S_tilde.comp d₂) +
    (multInjL M hα).comp (R₃.comp d₃)

/-- Evaluation pairing identity for `weightedInexactPrecond` decomposing into the three blocks. -/
theorem weightedInexactPrecond_pairing [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    (S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα)
    [CompleteSpace (WFlux M hα)] [CompleteSpace (WMult M hα)]
    (φ ψ : StrongDual ℝ (WDisc M hα)) :
    φ (weightedInexactPrecond M hmesh hα S_tilde ψ) =
      (φ.comp (fluxInjL M hα))
        ((InnerProductSpace.toDual ℝ (WFlux M hα)).symm (ψ.comp (fluxInjL M hα))) +
      (φ.comp (potInjL M hα)) (S_tilde (ψ.comp (potInjL M hα))) +
      (φ.comp (multInjL M hα))
        ((InnerProductSpace.toDual ℝ (WMult M hα)).symm (ψ.comp (multInjL M hα))) := by
  have := finiteDimensional_weightedFluxSpace M hmesh hα
  have := finiteDimensional_weightedMultiplierSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WFlux M hα)
  have := FiniteDimensional.completeSpace ℝ (WMult M hα)
  unfold weightedInexactPrecond
  dsimp only
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, map_add]
  rfl

/-- SPD Riesz preconditioner property of `weightedInexactPrecond` with spectral constants
$\hat{c}_1 = \min(c_{1, s}, 1)$ and $\hat{c}_2 = \max(c_{2, s}, 1)$
(`ROF20211230.tex`, lines 657 and 675--679). -/
theorem isRieszPreconditioner_weightedInexactPrecond [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s) :
    (weightedInexactPrecond M hmesh hα S_tilde).IsRieszPreconditioner
      (min c₁s 1) (max c₂s 1) := by
  have := finiteDimensional_weightedFluxSpace M hmesh hα
  have := finiteDimensional_weightedPotentialSpace M hmesh hα
  have := finiteDimensional_weightedMultiplierSpace M hmesh hα
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WFlux M hα)
  have := FiniteDimensional.completeSpace ℝ (WPot M hα)
  have := FiniteDimensional.completeSpace ℝ (WMult M hα)
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  have hR := (isSpectrallyEquivalentInvElliptic_iff_isRieszPreconditioner M hmesh hα S_tilde
    c₁s c₂s).mp hS
  rw [ContinuousLinearMap.isRieszPreconditioner_iff]
  refine ⟨lt_min hR.pos_left zero_lt_one, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun φ ψ ↦ ?_, fun φ ↦ ?_⟩
  · rw [weightedInexactPrecond_pairing, weightedInexactPrecond_pairing]
    have h1 := (ContinuousLinearMap.isRieszPreconditioner_toDual_symm (W := WFlux M hα)).symm
      (φ.comp (fluxInjL M hα)) (ψ.comp (fluxInjL M hα))
    have h2 := hR.symm (φ.comp (potInjL M hα)) (ψ.comp (potInjL M hα))
    have h3 := (ContinuousLinearMap.isRieszPreconditioner_toDual_symm (W := WMult M hα)).symm
      (φ.comp (multInjL M hα)) (ψ.comp (multInjL M hα))
    change (φ.comp (fluxInjL M hα)) ((InnerProductSpace.toDual ℝ (WFlux M hα)).symm _) =
      (ψ.comp (fluxInjL M hα)) ((InnerProductSpace.toDual ℝ (WFlux M hα)).symm _) at h1
    change (φ.comp (multInjL M hα)) ((InnerProductSpace.toDual ℝ (WMult M hα)).symm _) =
      (ψ.comp (multInjL M hα)) ((InnerProductSpace.toDual ℝ (WMult M hα)).symm _) at h3
    linarith only [h1, h2, h3]
  · rw [weightedInexactPrecond_pairing, wdisc_toDual_symm_norm_sq M hα φ]
    have h1 : (φ.comp (fluxInjL M hα)) ((InnerProductSpace.toDual ℝ (WFlux M hα)).symm
        (φ.comp (fluxInjL M hα))) = ‖φ.comp (fluxInjL M hα)‖ ^ 2 := by
      rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
        LinearIsometryEquiv.norm_map]
    have h3 : (φ.comp (multInjL M hα)) ((InnerProductSpace.toDual ℝ (WMult M hα)).symm
        (φ.comp (multInjL M hα))) = ‖φ.comp (multInjL M hα)‖ ^ 2 := by
      rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
        LinearIsometryEquiv.norm_map]
    have h2lo := hR.le_apply_self (φ.comp (potInjL M hα))
    have h2hi := hR.apply_self_le (φ.comp (potInjL M hα))
    rw [h1, h3]
    have hm1l := min_le_left c₁s (1 : ℝ)
    have hm1r := min_le_right c₁s (1 : ℝ)
    have hm2l := le_max_left c₂s (1 : ℝ)
    have hm2r := le_max_right c₂s (1 : ℝ)
    refine ⟨?_, ?_⟩ <;> nlinarith only [h2lo, h2hi, hm1l, hm1r, hm2l, hm2r,
      sq_nonneg ‖φ.comp (fluxInjL M hα)‖, sq_nonneg ‖φ.comp (potInjL M hα)‖,
      sq_nonneg ‖φ.comp (multInjL M hα)‖]

/-- Inexact block-diagonal preconditioner as a topological linear equivalence
$\widetilde{\mathcal{B}}_h : X_r^* \simeq X_r$. -/
noncomputable def weightedInexactPrecondEquiv [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s) :
    StrongDual ℝ (WDisc M hα) ≃L[ℝ] WDisc M hα :=
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  (isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS).toEquiv

/-- Action of `weightedInexactPrecondEquiv` agrees with `weightedInexactPrecond`. -/
@[simp]
theorem weightedInexactPrecondEquiv_apply [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s)
    (φ : StrongDual ℝ (WDisc M hα)) :
    weightedInexactPrecondEquiv M hmesh hα hS φ =
      weightedInexactPrecond M hmesh hα S_tilde φ := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  exact (isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS).toEquiv_apply φ

/-- Spectral equivalence `\eqref{eq:ineq}` (`ROF20211230.tex`, line 678) between the inexact
and exact Riesz preconditioners in the $X_r$-inner product:
$\hat{c}_1 \langle x, x \rangle_{X_r} \le \langle \widetilde{\mathcal{B}}_h \mathcal{B}_h^{-1} x,
x \rangle_{X_r} \le \hat{c}_2 \langle x, x \rangle_{X_r}$. -/
theorem weightedInexactPrecond_spectral_equiv_exact [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s) (x : WDisc M hα) :
    let B := weightedExactPrecondEquiv M hmesh hα
    let B_tilde := weightedInexactPrecond M hmesh hα S_tilde
    min c₁s 1 * ⟪x, x⟫_ℝ ≤ ⟪B_tilde (B.symm x), x⟫_ℝ ∧
      ⟪B_tilde (B.symm x), x⟫_ℝ ≤ max c₂s 1 * ⟪x, x⟫_ℝ := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  let B := weightedExactPrecondEquiv M hmesh hα
  let B_tilde := weightedInexactPrecond M hmesh hα S_tilde
  have hBtilde := isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS
  have hBsymm : B.symm x = InnerProductSpace.toDual ℝ (WDisc M hα) x :=
    weightedExactPrecondEquiv_symm_apply M hmesh hα x
  have hpair : ⟪B_tilde (B.symm x), x⟫_ℝ = (B.symm x) (B_tilde (B.symm x)) := by
    rw [real_inner_comm, hBsymm, InnerProductSpace.toDual_apply_apply]
  have hnorm : ‖B.symm x‖ ^ 2 = ⟪x, x⟫_ℝ := by
    rw [hBsymm, LinearIsometryEquiv.norm_map, real_inner_self_eq_norm_sq]
  dsimp only
  change min c₁s 1 * ⟪x, x⟫_ℝ ≤ ⟪B_tilde (B.symm x), x⟫_ℝ ∧
    ⟪B_tilde (B.symm x), x⟫_ℝ ≤ max c₂s 1 * ⟪x, x⟫_ℝ
  rw [hpair, ← hnorm]
  exact ⟨hBtilde.le_apply_self _, hBtilde.apply_self_le _⟩

/-- Operator-norm bound `‖B̃_h B_h⁻¹‖ ≤ ĉ₂ = max c₂s 1` (`ROF20211230.tex`, line 682). -/
theorem norm_weightedInexactPrecond_comp_exact_symm_le [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s) :
    ‖(weightedInexactPrecond M hmesh hα S_tilde).comp
        ((weightedExactPrecondEquiv M hmesh hα).symm :
          WDisc M hα →L[ℝ] StrongDual ℝ (WDisc M hα))‖ ≤ max c₂s 1 := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  have hBtilde := isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_right _ _))
    fun x ↦ ?_
  change ‖weightedInexactPrecond M hmesh hα S_tilde
    ((weightedExactPrecondEquiv M hmesh hα).symm x)‖ ≤ max c₂s 1 * ‖x‖
  have h1 := hBtilde.norm_apply_le ((weightedExactPrecondEquiv M hmesh hα).symm x)
  have h2 : ‖(weightedExactPrecondEquiv M hmesh hα).symm x‖ ≤ 1 * ‖x‖ :=
    (((weightedExactPrecondEquiv M hmesh hα).symm :
      WDisc M hα →L[ℝ] StrongDual ℝ (WDisc M hα)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_weightedExactPrecond_symm_eq_one M hmesh hα).le
        (norm_nonneg x))
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq (one_mul _)) hBtilde.pos_right.le)

/-- Operator-norm bound `‖(B̃_h B_h⁻¹)⁻¹‖ = ‖B_h B̃_h⁻¹‖ ≤ ĉ₁⁻¹` (`ROF20211230.tex`, line 682). -/
theorem norm_exactPrecond_comp_inexact_symm_le [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s) :
    ‖(weightedExactPrecond M hmesh hα).comp
        ((weightedInexactPrecondEquiv M hmesh hα hS).symm :
          WDisc M hα →L[ℝ] StrongDual ℝ (WDisc M hα))‖ ≤ (min c₁s 1)⁻¹ := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  have hBtilde := isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hBtilde.pos_left.le) fun x ↦ ?_
  change ‖weightedExactPrecond M hmesh hα ((weightedInexactPrecondEquiv M hmesh hα hS).symm x)‖ ≤
    (min c₁s 1)⁻¹ * ‖x‖
  have h1 := (isRieszPreconditioner_weightedExactPrecond M hmesh hα).norm_apply_le
    ((weightedInexactPrecondEquiv M hmesh hα hS).symm x)
  rw [one_mul] at h1
  exact h1.trans (hBtilde.norm_toEquiv_symm_apply_le x)

/-- Inexact preconditioned operator $\widetilde{\mathcal{B}}_h \mathcal{A}_h : X_r \simeq X_r$. -/
noncomputable def weightedInexactPrecondOp [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s) :
    WDisc M hα ≃L[ℝ] WDisc M hα :=
  (weightedSaddleEquiv M hmesh hα).trans (weightedInexactPrecondEquiv M hmesh hα hS)

/-- Action of `weightedInexactPrecondOp`. -/
@[simp]
theorem weightedInexactPrecondOp_apply [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s)
    (x : WDisc M hα) :
    weightedInexactPrecondOp M hmesh hα hS x =
      weightedInexactPrecond M hmesh hα S_tilde (weightedSaddleEquiv M hmesh hα x) :=
  weightedInexactPrecondEquiv_apply M hmesh hα hS (weightedSaddleEquiv M hmesh hα x)

/-- **Theorem 5.3 (Part 1)** for general `EllipticWeight`: uniform condition number bound
$1 \le \kappa(\widetilde{\mathcal{B}}_h \mathcal{A}_h) \le C \hat{c}_2 / (c \hat{c}_1)$
independent of $\mathbf{r}, \alpha, \beta$, and $h$ (`ROF20211230.tex`, lines 651--657). -/
theorem condNumber_weightedInexactPrecond_bounds [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s) :
    1 ≤ (weightedInexactPrecondOp M hmesh hα hS).condNumber ∧
      (weightedInexactPrecondOp M hmesh hα hS).condNumber ≤
        (saddleUpperBound 2 * max c₂s 1) / (saddleLowerBound 2 (1 / 2) 1 * min c₁s 1) := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  have := nontrivial_weightedDiscreteSpace M hmesh hα
  have hBtilde := isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS
  have hC0 : 0 ≤ saddleUpperBound 2 := by rw [saddleUpperBound_def]; norm_num
  have hc_pos : 0 < saddleLowerBound 2 (1 / 2) 1 :=
    saddleLowerBound_pos (by norm_num) one_half_pos zero_lt_one
  have hfwd : ‖((weightedInexactPrecondOp M hmesh hα hS : WDisc M hα →L[ℝ] WDisc M hα))‖ ≤
      saddleUpperBound 2 * max c₂s 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 hBtilde.pos_right.le) fun x ↦ ?_
    have hev := weightedInexactPrecondOp_apply M hmesh hα hS x
    change ‖(weightedInexactPrecondOp M hmesh hα hS) x‖ ≤ saddleUpperBound 2 * max c₂s 1 * ‖x‖
    rw [hev]
    have h1 := hBtilde.norm_apply_le (weightedSaddleEquiv M hmesh hα x)
    have h2 := ((weightedSaddleEquiv M hmesh hα : WDisc M hα →L[ℝ]
      StrongDual ℝ (WDisc M hα)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_weightedSaddleEquiv_le M hmesh hα) (norm_nonneg x))
    calc ‖weightedInexactPrecond M hmesh hα S_tilde (weightedSaddleEquiv M hmesh hα x)‖
        ≤ max c₂s 1 * ‖weightedSaddleEquiv M hmesh hα x‖ := h1
      _ ≤ max c₂s 1 * (saddleUpperBound 2 * ‖x‖) :=
          mul_le_mul_of_nonneg_left h2 hBtilde.pos_right.le
      _ = saddleUpperBound 2 * max c₂s 1 * ‖x‖ := by ring
  have hinv : ‖(((weightedInexactPrecondOp M hmesh hα hS).symm : WDisc M hα →L[ℝ] WDisc M hα))‖ ≤
      (saddleLowerBound 2 (1 / 2) 1 * min c₁s 1)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (inv_nonneg.mpr (mul_pos hc_pos hBtilde.pos_left).le) fun x ↦ ?_
    have hs : (weightedInexactPrecondOp M hmesh hα hS).symm x =
        (weightedSaddleEquiv M hmesh hα).symm (hBtilde.toEquiv.symm x) := by rfl
    change ‖(weightedInexactPrecondOp M hmesh hα hS).symm x‖ ≤
      (saddleLowerBound 2 (1 / 2) 1 * min c₁s 1)⁻¹ * ‖x‖
    rw [hs]
    have h1 := (((weightedSaddleEquiv M hmesh hα).symm :
      StrongDual ℝ (WDisc M hα) →L[ℝ] WDisc M hα).le_opNorm (hBtilde.toEquiv.symm x)).trans
      (mul_le_mul_of_nonneg_right (norm_weightedSaddleEquiv_symm_le M hmesh hα) (norm_nonneg _))
    have h2 := hBtilde.norm_toEquiv_symm_apply_le x
    calc ‖(weightedSaddleEquiv M hmesh hα).symm (hBtilde.toEquiv.symm x)‖
        ≤ (saddleLowerBound 2 (1 / 2) 1)⁻¹ * ‖hBtilde.toEquiv.symm x‖ := h1
      _ ≤ (saddleLowerBound 2 (1 / 2) 1)⁻¹ * ((min c₁s 1)⁻¹ * ‖x‖) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_pos.le)
      _ = (saddleLowerBound 2 (1 / 2) 1 * min c₁s 1)⁻¹ * ‖x‖ := by
          rw [mul_inv, ← mul_assoc]
  exact ⟨(weightedInexactPrecondOp M hmesh hα hS).one_le_condNumber,
    (weightedInexactPrecondOp M hmesh hα hS).condNumber_le_of_bounds
      (mul_nonneg hC0 hBtilde.pos_right.le) hfwd hinv⟩

/-- **Theorem 5.3 (Part 2)** for general `EllipticWeight`: existence of $\delta \in (0, 1)$
depending only on $\kappa(\widetilde{\mathcal{B}}_h \mathcal{A}_h)$ with uniform $2 \delta^m$
contraction across all $m \in \mathbb{N}$ (`ROF20211230.tex`, lines 658--665). -/
theorem weightedInexactPrecond_minres_exists_delta [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x x₀ : WDisc M hα) (m : ℕ),
      let hB := isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS
      let A := weightedSaddleEquiv M hmesh hα
      let x_m := weightedPrecondMinresIterate M hmesh hα hB A (A x) x₀ m
      Real.sqrt (A (x - x_m) (weightedInexactPrecond M hmesh hα S_tilde (A (x - x_m)))) ≤
        2 * δ ^ m *
          Real.sqrt (A (x - x₀) (weightedInexactPrecond M hmesh hα S_tilde (A (x - x₀)))) := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  have := nontrivial_weightedDiscreteSpace M hmesh hα
  let hB := isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS
  let A := weightedSaddleEquiv M hmesh hα
  have hcond : (A.trans hB.toEquiv).condNumber =
      (weightedInexactPrecondOp M hmesh hα hS).condNumber := by
    congr 1
  refine ⟨minresRateFromCondNumber (weightedInexactPrecondOp M hmesh hα hS).condNumber,
    minresRateFromCondNumber_mem_Ioo (condNumber_weightedInexactPrecond_bounds M hmesh hα hS).1,
    fun x x₀ m ↦ ?_⟩
  have hstep := precondMinres_single_step_rate hB A
    (fun u v ↦ by
      dsimp only [A]
      rw [weightedSaddleEquiv_apply, weightedSaddleEquiv_apply]
      exact weightedSaddleOp_symm M hα u v)
    x x₀ m
  dsimp only at hstep ⊢
  rwa [hcond, ← weightedPrecondMinresIterate_eq M hmesh hα] at hstep

/-- **Theorem 5.3 (Part 3)** for general `EllipticWeight`: sharp two-interval Chebyshev MINRES
convergence rate with exponent $\lfloor m / 2 \rfloor$, both in
$\kappa(\widetilde{\mathcal{B}}_h \mathcal{A}_h)$ and in $(\hat{c}_2 C - \hat{c}_1 c) /
(\hat{c}_2 C + \hat{c}_1 c)$ (`ROF20211230.tex`, lines 666--670). -/
theorem weightedInexactPrecond_minres_chebyshev [NeZero d] (M : EW)
    (hmesh : IsConformingSimplexMesh Ω mesh) {α : ℝ} (hα : 0 < α)
    {S_tilde : StrongDual ℝ (WPot M hα) →L[ℝ] WPot M hα} {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic M hmesh hα S_tilde c₁s c₂s)
    (x x₀ : WDisc M hα) (m : ℕ) :
    let hB := isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS
    let A := weightedSaddleEquiv M hmesh hα
    let x_m := weightedPrecondMinresIterate M hmesh hα hB A (A x) x₀ m
    let κ := (weightedInexactPrecondOp M hmesh hα hS).condNumber
    let c₁h := min c₁s 1
    let c₂h := max c₂s 1
    Real.sqrt (A (x - x_m) (weightedInexactPrecond M hmesh hα S_tilde (A (x - x_m)))) ≤
      2 * ((κ - 1) / (κ + 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (weightedInexactPrecond M hmesh hα S_tilde (A (x - x₀)))) ∧
    Real.sqrt (A (x - x_m) (weightedInexactPrecond M hmesh hα S_tilde (A (x - x_m)))) ≤
      2 * ((c₂h * saddleUpperBound 2 - c₁h * saddleLowerBound 2 (1 / 2) 1) /
          (c₂h * saddleUpperBound 2 + c₁h * saddleLowerBound 2 (1 / 2) 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (weightedInexactPrecond M hmesh hα S_tilde (A (x - x₀)))) := by
  have := finiteDimensional_weightedDiscreteSpace M hmesh hα
  have := FiniteDimensional.completeSpace ℝ (WDisc M hα)
  have := nontrivial_weightedDiscreteSpace M hmesh hα
  let hB := isRieszPreconditioner_weightedInexactPrecond M hmesh hα hS
  let A := weightedSaddleEquiv M hmesh hα
  have hcond : (A.trans hB.toEquiv).condNumber =
      (weightedInexactPrecondOp M hmesh hα hS).condNumber := by
    congr 1
  have h1 := ContinuousLinearMap.sqrt_sub_precondMinres_le_condNumber hB A
    (fun u v ↦ by
      dsimp only [A]
      rw [weightedSaddleEquiv_apply, weightedSaddleEquiv_apply]
      exact weightedSaddleOp_symm M hα u v)
    x x₀ m
  have h2 := ContinuousLinearMap.sqrt_sub_precondMinres_le_of_condNumber_le hB A
    (fun u v ↦ by
      dsimp only [A]
      rw [weightedSaddleEquiv_apply, weightedSaddleEquiv_apply]
      exact weightedSaddleOp_symm M hα u v)
    (hcond ▸ (condNumber_weightedInexactPrecond_bounds M hmesh hα hS).2) x x₀ m
  dsimp only at h1 h2 ⊢
  rw [hcond, ← weightedPrecondMinresIterate_eq M hmesh hα] at h1
  rw [← weightedPrecondMinresIterate_eq M hmesh hα] at h2
  have hc1_pos : 0 < min c₁s 1 := lt_min hS.1 zero_lt_one
  have hc2_pos : 0 < max c₂s 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc_pos : 0 < saddleLowerBound 2 (1 / 2) 1 :=
    saddleLowerBound_pos (by norm_num) one_half_pos zero_lt_one
  have hC_pos : 0 < saddleUpperBound 2 := by rw [saddleUpperBound_def]; norm_num
  have hrat : ((saddleUpperBound 2 * max c₂s 1) /
      (saddleLowerBound 2 (1 / 2) 1 * min c₁s 1) - 1) /
      ((saddleUpperBound 2 * max c₂s 1) /
      (saddleLowerBound 2 (1 / 2) 1 * min c₁s 1) + 1) =
      (max c₂s 1 * saddleUpperBound 2 - min c₁s 1 * saddleLowerBound 2 (1 / 2) 1) /
      (max c₂s 1 * saddleUpperBound 2 + min c₁s 1 * saddleLowerBound 2 (1 / 2) 1) := by
    have hden1 : saddleLowerBound 2 (1 / 2) 1 * min c₁s 1 ≠ 0 := (mul_pos hc_pos hc1_pos).ne'
    have hden2 : max c₂s 1 * saddleUpperBound 2 + min c₁s 1 * saddleLowerBound 2 (1 / 2) 1 ≠ 0 :=
      (add_pos (mul_pos hc2_pos hC_pos) (mul_pos hc1_pos hc_pos)).ne'
    field_simp [hden1, hden2]
  rw [hrat] at h2
  exact ⟨h1, h2⟩

/-- Newton-weighted inexact preconditioner $\widetilde{\mathcal{B}}_h(\mathbf{r})$. -/
@[expose] noncomputable def discreteInexactPrecond [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub)
    (S_tilde : StrongDual ℝ (WPot (newW hmesh hβ r) hα) →L[ℝ] WPot (newW hmesh hβ r) hα) :
    StrongDual ℝ (NewSp hmesh hα hβ r) →L[ℝ] NewSp hmesh hα hβ r :=
  weightedInexactPrecond (newW hmesh hβ r) hmesh hα S_tilde

/-- **Theorem 5.3** (condition number bound) for Newton linearization. -/
theorem condNumber_discreteInexactPrecond_bounds [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub)
    {S_tilde : StrongDual ℝ (WPot (newW hmesh hβ r) hα) →L[ℝ] WPot (newW hmesh hβ r) hα}
    {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic (newW hmesh hβ r) hmesh hα S_tilde c₁s c₂s) :
    1 ≤ (weightedInexactPrecondOp (newW hmesh hβ r) hmesh hα hS).condNumber ∧
      (weightedInexactPrecondOp (newW hmesh hβ r) hmesh hα hS).condNumber ≤
        (saddleUpperBound 2 * max c₂s 1) / (saddleLowerBound 2 (1 / 2) 1 * min c₁s 1) :=
  condNumber_weightedInexactPrecond_bounds (newW hmesh hβ r) hmesh hα hS

/-- **Theorem 5.3** ($\exists \delta \in (0, 1)$ per-step MINRES contraction) for Newton
linearization. -/
theorem discreteInexactPrecond_minres_exists_delta [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub)
    {S_tilde : StrongDual ℝ (WPot (newW hmesh hβ r) hα) →L[ℝ] WPot (newW hmesh hβ r) hα}
    {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic (newW hmesh hβ r) hmesh hα S_tilde c₁s c₂s) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (x x₀ : NewSp hmesh hα hβ r) (m : ℕ),
      let hB := isRieszPreconditioner_weightedInexactPrecond (newW hmesh hβ r) hmesh hα hS
      let A := discreteSaddleEquiv hmesh hα hβ r
      let x_m := weightedPrecondMinresIterate (newW hmesh hβ r) hmesh hα hB A (A x) x₀ m
      Real.sqrt (A (x - x_m) (discreteInexactPrecond hmesh hα hβ r S_tilde (A (x - x_m)))) ≤
        2 * δ ^ m *
          Real.sqrt (A (x - x₀) (discreteInexactPrecond hmesh hα hβ r S_tilde (A (x - x₀)))) := by
  exact weightedInexactPrecond_minres_exists_delta (newW hmesh hβ r) hmesh hα hS

/-- **Theorem 5.3** (sharp Chebyshev rate) for Newton linearization. -/
theorem discreteInexactPrecond_minres_chebyshev [NeZero d]
    (hmesh : IsConformingSimplexMesh Ω mesh) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : VecSub)
    {S_tilde : StrongDual ℝ (WPot (newW hmesh hβ r) hα) →L[ℝ] WPot (newW hmesh hβ r) hα}
    {c₁s c₂s : ℝ}
    (hS : IsSpectrallyEquivalentInvElliptic (newW hmesh hβ r) hmesh hα S_tilde c₁s c₂s)
    (x x₀ : NewSp hmesh hα hβ r) (m : ℕ) :
    let hB := isRieszPreconditioner_weightedInexactPrecond (newW hmesh hβ r) hmesh hα hS
    let A := discreteSaddleEquiv hmesh hα hβ r
    let x_m := weightedPrecondMinresIterate (newW hmesh hβ r) hmesh hα hB A (A x) x₀ m
    let κ := (weightedInexactPrecondOp (newW hmesh hβ r) hmesh hα hS).condNumber
    let c₁h := min c₁s 1
    let c₂h := max c₂s 1
    Real.sqrt (A (x - x_m) (discreteInexactPrecond hmesh hα hβ r S_tilde (A (x - x_m)))) ≤
      2 * ((κ - 1) / (κ + 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (discreteInexactPrecond hmesh hα hβ r S_tilde (A (x - x₀)))) ∧
    Real.sqrt (A (x - x_m) (discreteInexactPrecond hmesh hα hβ r S_tilde (A (x - x_m)))) ≤
      2 * ((c₂h * saddleUpperBound 2 - c₁h * saddleLowerBound 2 (1 / 2) 1) /
          (c₂h * saddleUpperBound 2 + c₁h * saddleLowerBound 2 (1 / 2) 1)) ^ (m / 2) *
        Real.sqrt (A (x - x₀) (discreteInexactPrecond hmesh hα hβ r S_tilde (A (x - x₀)))) := by
  exact weightedInexactPrecond_minres_chebyshev (newW hmesh hβ r) hmesh hα hS x x₀ m

end InexactPreconditioner

end Papers.arxiv_2208_01390
