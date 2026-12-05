module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfeng Li, Xue-cheng Tai, Jiang Yang,
   Quanhui Zhu, "Priori Error Estimate of Deep Mixed Residual Method for Elliptic PDEs",
   arXiv:2206.07474, https://arxiv.org/abs/2206.07474. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.HDivSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Elliptic PDE Classical Solutions, Variational Identities, and Mixed Residual Losses

Formalizes classical $C^2(\overline{\Omega})$ regularity, canonical $H^1(\Omega)$ and
$H^1(\Omega; \mathbb{R}^d)$ Sobolev lifts, classical solutions to the Neumann and Dirichlet
second-order elliptic boundary value problems with their Sobolev variational and Green identities,
population (expected) and Monte Carlo (empirical) mixed residual loss functionals, Weierstrass
existence of population minimizers on compact network classes, integral bridges between pointwise
loss densities and Sobolev $L^2$ residuals, and non-constant planar unit-disk witnesses.

## Main declarations

* Regularity & lifts: `pointwiseDiv`, `pointwiseDiv_gradient_eq_laplacian`,
  `IsClassicalC2OnClosure`, `IsClassicalC2OnClosure.of_contDiff`,
  `IsClassicalC2OnClosure.of_contDiffOn`, `IsClassicalC2OnClosure.toW1p`,
  `IsClassicalC2OnClosure.gradToSobolevH1Vec`, `sobolevDivL_ae_eq_pointwiseDiv`.
* Classical solutions & identities: `IsNeumannClassicalSol`, `IsNeumannClassicalSol.of_pde`,
  `IsNeumannClassicalSol.variational_identity`, `IsNeumannClassicalSol.variational_identity_inner`,
  `IsDirichletClassicalSol`, `IsDirichletClassicalSol.of_pde`,
  `IsDirichletClassicalSol.green_identity`, `IsDirichletClassicalSol.green_identity_inner`.
* Residuals & expected losses: `w1pGradPiLp`, `w1pGradPiLpL`, `norm_w1pGradPiLp_eq`, `gradResidual`,
  `neumannEqResidual`, `dirichletEqResidual`, `neumannBdryResidual`, `dirichletBdryResidual`,
  `expectedLossNeumann`, `expectedLossDirichlet`, `exists_isMinOn_expectedLossNeumann`,
  `exists_isMinOn_expectedLossDirichlet`.
* Empirical losses & bridges: `neumannIntLossDensity`, `neumannBdryLossDensity`,
  `dirichletIntLossDensity`, `dirichletBdryLossDensity`, `empiricalLossNeumann`,
  `empiricalLossDirichlet`, `integral_neumannIntLossDensity_eq`,
  `integral_neumannBdryLossDensity_eq`, `integral_dirichletIntLossDensity_eq`,
  `integral_dirichletBdryLossDensity_eq`, `witness_unitDisk_neumann_and_dirichlet`.

## Source correspondence

Cites `arXiv:2206.07474v1` (`Error_MRM_SINUMv0.tex`):
* Elliptic BVPs (`\label{eq:pde_neumann}`, §2.2, lines 129--143):
  `IsClassicalC2OnClosure`, `IsNeumannClassicalSol`, `IsDirichletClassicalSol`.
* Neumann variational (§3.1, lines 320--327) & Dirichlet Green identities (§3.2, lines 436--439):
  `IsNeumannClassicalSol.variational_identity`, `IsDirichletClassicalSol.green_identity`.
* Expected & empirical MRM losses (`\label{eq:expected_loss_N}`, §2.2, lines 145--171 & §4.2,
  lines 691--698).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_07474

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Topology

/-! ### 1. Pointwise Divergence, Classical $C^2(\overline{\Omega})$ Regularity, and Sobolev Lifts -/

section ClassicalRegularityAndLifts

variable {d : ℕ}

private lemma inner_single_one_right (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ⟪v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = v j := by
  rw [PiLp.inner_apply]
  have h (k : Fin d) : inner ℝ (v k)
      ((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) k) =
      if k = j then v j else 0 := by by_cases hk : k = j <;> simp [hk]
  simp_rw [h]; rw [Finset.sum_ite_eq' Finset.univ j]; simp

private lemma contDiff_one_fderiv_of_two {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ (2 : ℕ∞) U) : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ U) := by
  obtain ⟨f', hf'cd, hf'hd⟩ :=
    contDiff_succ_iff_hasFDerivAt.mp (hU : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) U)
  rwa [funext fun y ↦ (hf'hd y).fderiv]

private lemma contDiff_one_gradient_of_two {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ (2 : ℕ∞) U) : ContDiff ℝ (1 : ℕ∞) (∇ U) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
    (contDiff_one_fderiv_of_two hU)

private lemma contDiff_one_gradient_coord_of_two {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ (2 : ℕ∞) U) (j : Fin d) : ContDiff ℝ (1 : ℕ∞) (fun x ↦ ∇ U x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_one_gradient_of_two hU)

private lemma w1pPartialDerivL_ae_of_contDiff_one {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (1 : ℕ∞) φ) {v : W1p volume Ω 2}
    (hv : (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ) (j : Fin d) :
    (w1pPartialDerivL j v : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ⟪∇ φ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
  obtain ⟨w, hw_val, hw_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_univ hφ.contDiffOn hΩb.isCompact_closure
    subset_closure (subset_univ _)
  have hvw : v = w := W1p.ext_value (Lp.ext (hv.trans hw_val.symm))
  filter_upwards [w1pPartialDerivL_apply_ae j v, hvw ▸ hw_grad] with x hx1 hx2; rw [hx1, hx2]

/-- Pointwise divergence $\mathrm{div}(\boldsymbol{\psi})(x) = \sum_{j=1}^d \partial_j \psi_j(x)$ of
a vector field $\boldsymbol{\psi} : \mathbb{R}^d \to \mathbb{R}^d$. -/
def pointwiseDiv (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, ⟪∇ (fun y ↦ ψ y j) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ

/-- Definitional expansion of `pointwiseDiv`. -/
theorem pointwiseDiv_def (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv ψ x = ∑ j : Fin d, ⟪∇ (fun y ↦ ψ y j) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
  rfl

@[simp]
theorem pointwiseDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [pointwiseDiv]

/-- For a globally $C^2$ scalar function $U : \mathbb{R}^d \to \mathbb{R}$, the pointwise divergence
of $\nabla U$ equals the Laplacian $\Delta U$ everywhere. -/
theorem pointwiseDiv_gradient_eq_laplacian {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ (2 : ℕ∞) U) (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseDiv (∇ U) x = Δ U x := by
  have hfd1 := contDiff_one_fderiv_of_two hU
  rw [pointwiseDiv_def, congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (f := U) (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hbj : EuclideanSpace.basisFun (Fin d) ℝ j = ej := by simp [ej, EuclideanSpace.basisFun_apply]
  rw [hbj, iteratedFDeriv_two_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have heq_grad : (fun y ↦ ∇ U y j) = fun y ↦ fderiv ℝ U y ej := funext fun y ↦ by
    have hi : ⟪∇ U y, ej⟫_ℝ = fderiv ℝ U y ej := inner_gradient_left
    rwa [inner_single_one_right] at hi
  have happ : HasFDerivAt (fun y ↦ fderiv ℝ U y ej)
      ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ U) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x
      (hfd1.differentiable one_ne_zero x).hasFDerivAt
  rw [heq_grad, inner_gradient_left, ContinuousLinearMap.ext_iff.mp happ.fderiv ej]; rfl

/-- Classical $C^2(\overline{\Omega})$ regularity of $u : \mathbb{R}^d \to \mathbb{R}$ on an open
domain $\Omega \subseteq \mathbb{R}^d$: there exists a globally $C^2$ function $U$ agreeing with $u$
and $\nabla u$ on $\overline{\Omega}$. -/
def IsClassicalC2OnClosure (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ U : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (2 : ℕ∞) U ∧
    EqOn u U (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    EqOn (∇ u) (∇ U) (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Definitional expansion of `IsClassicalC2OnClosure`. -/
theorem isClassicalC2OnClosure_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalC2OnClosure Ω u = (∃ U : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (2 : ℕ∞) U ∧
      EqOn u U (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      EqOn (∇ u) (∇ U) (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by rfl

@[simp]
theorem isClassicalC2OnClosure_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalC2OnClosure Ω u ↔ ∃ U : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (2 : ℕ∞) U ∧
      EqOn u U (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      EqOn (∇ u) (∇ U) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Every globally $C^2$ function satisfies `IsClassicalC2OnClosure` on any open set $\Omega$. -/
theorem IsClassicalC2OnClosure.of_contDiff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (2 : ℕ∞) u) :
    IsClassicalC2OnClosure Ω u := ⟨u, hu, eqOn_refl _ _, eqOn_refl _ _⟩

/-- Smooth-cutoff equivalence: on a bounded open domain $\Omega$, any function $C^2$ on an open
neighborhood $V \supseteq \overline{\Omega}$ satisfies `IsClassicalC2OnClosure Ω u`. -/
theorem IsClassicalC2OnClosure.of_contDiffOn
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : IsOpen V) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ V)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ (2 : ℕ∞) u V) :
    IsClassicalC2OnClosure Ω u := by
  obtain ⟨ψ, hψ, -, hψone, -, hψV⟩ :=
    hΩb.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one hV hsub
  refine ⟨fun x ↦ ψ x • u x,
    hu.contDiff_smul_of_tsupport_subset hV (hψ.of_le (by simp)).contDiffOn hψV,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only; rw [(hψone x hx).self_of_nhds, one_smul]
  · refine (EventuallyEq.gradient_eq ?_).symm
    filter_upwards [hψone x hx] with y hy; rw [hy, one_smul]

/-- Continuity of $u$ on $\overline{\Omega}$ from `IsClassicalC2OnClosure Ω u`. -/
theorem IsClassicalC2OnClosure.continuousOn {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) :
    ContinuousOn u (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let ⟨_, hU, huU, _⟩ := hu; hU.continuous.continuousOn.congr fun _ hx ↦ huU hx

/-- Continuity of $\nabla u$ on $\overline{\Omega}$ from `IsClassicalC2OnClosure Ω u`. -/
theorem IsClassicalC2OnClosure.continuousOn_gradient {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) :
    ContinuousOn (∇ u) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let ⟨_, hU, _, hgu⟩ := hu
  (contDiff_one_gradient_of_two hU).continuous.continuousOn.congr fun _ hx ↦ hgu hx

/-- On $\Omega$, $\mathrm{div}(\nabla u)(x) = \Delta u(x)$ whenever `IsClassicalC2OnClosure Ω u`. -/
theorem IsClassicalC2OnClosure.pointwiseDiv_gradient_eq_laplacian
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsClassicalC2OnClosure Ω u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    pointwiseDiv (∇ u) x = Δ u x := by
  obtain ⟨U, hU, huU, hgu⟩ := hu
  have heq_u : u =ᶠ[𝓝 x] U :=
    eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ huU (subset_closure hy)
  have heq_g (j : Fin d) : (fun y ↦ ∇ u y j) =ᶠ[𝓝 x] fun y ↦ ∇ U y j :=
    eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦
      congrArg (fun v ↦ v j) (hgu (subset_closure hy))
  rw [(InnerProductSpace.laplacian_congr_nhds heq_u).self_of_nhds,
    ← Papers.arxiv_2206_07474.pointwiseDiv_gradient_eq_laplacian hU x,
    pointwiseDiv_def, pointwiseDiv_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(heq_g j).gradient_eq]

/-- Canonical scalar $H^1(\Omega) = W^{1,2}(\Omega)$ lift of a classical $C^2(\overline{\Omega})$
function on a bounded open set $\Omega$. -/
def IsClassicalC2OnClosure.toW1p (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsClassicalC2OnClosure Ω u) : W1p volume Ω 2 :=
  Classical.choose <| W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_univ
    (hu.choose_spec.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (2 : ℕ∞))).contDiffOn
    hΩb.isCompact_closure subset_closure (subset_univ _)

/-- The $L^2(\Omega)$ value of `hu.toW1p hΩb` agrees almost everywhere on $\Omega$ with $u$. -/
theorem IsClassicalC2OnClosure.value_toW1p_ae
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) : (W1p.value (hu.toW1p hΩb) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] u := by
  have hspec := (Classical.choose_spec <|
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω) (p := 2)
      isOpen_univ (hu.choose_spec.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (2 : ℕ∞))).contDiffOn
      hΩb.isCompact_closure subset_closure (subset_univ _)).1
  filter_upwards [hspec, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  exact hx.trans (hu.choose_spec.2.1 (subset_closure hxΩ)).symm

/-- Uniqueness of `hu.toW1p hΩb` from its almost-everywhere value on $\Omega$. -/
theorem IsClassicalC2OnClosure.eq_toW1p_of_value_ae
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) {v : W1p volume Ω 2}
    (hv : (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] u) : v = hu.toW1p hΩb :=
  W1p.ext_value (Lp.ext (hv.trans (hu.value_toW1p_ae hΩb).symm))

/-- The weak gradient of `hu.toW1p hΩb` agrees almost everywhere on $\Omega$ with $\nabla u$. -/
theorem IsClassicalC2OnClosure.gradient_toW1p_ae
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) :
    (W1p.gradient (hu.toW1p hΩb) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ∇ u := by
  have hspec := (Classical.choose_spec <|
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω) (p := 2)
      isOpen_univ (hu.choose_spec.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (2 : ℕ∞))).contDiffOn
      hΩb.isCompact_closure subset_closure (subset_univ _)).2
  filter_upwards [hspec, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  exact hx.trans (hu.choose_spec.2.2 (subset_closure hxΩ)).symm

/-- Each weak partial derivative of `hu.toW1p hΩb` agrees a.e. on $\Omega$ with $(\nabla u)_j$. -/
theorem IsClassicalC2OnClosure.w1pPartialDerivL_toW1p_ae
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) (j : Fin d) :
    (w1pPartialDerivL j (hu.toW1p hΩb) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ∇ u x j := by
  filter_upwards [w1pPartialDerivL_apply_ae j (hu.toW1p hΩb),
    hu.gradient_toW1p_ae hΩb] with x hx1 hx2
  rw [hx1, hx2, inner_single_one_right]

/-- On a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($0 < d$), the boundary trace of
`hu.toW1p hΩb` agrees `euclideanSurfaceMeasure`-almost everywhere with $u$. -/
theorem IsClassicalC2OnClosure.frontierTrace_toW1p_ae (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) :
    (frontierTraceEuclidL hd hΩ (hu.toW1p hΩb) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] u :=
  frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hu.continuousOn (hu.value_toW1p_ae hΩb)

/-- Canonical vector $H^1(\Omega; \mathbb{R}^d)$ lift of $\nabla u$ for a classical
$C^2(\overline{\Omega})$ scalar function $u$ on a bounded open set $\Omega$. -/
def IsClassicalC2OnClosure.gradToSobolevH1Vec
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) : SobolevH1Vec Ω :=
  WithLp.toLp 2 fun j : Fin d ↦ Classical.choose <|
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω) (p := 2)
      isOpen_univ (contDiff_one_gradient_coord_of_two hu.choose_spec.1 j).contDiffOn
      hΩb.isCompact_closure subset_closure (subset_univ _)

/-- Each coordinate value of `hu.gradToSobolevH1Vec hΩb` agrees a.e. on $\Omega$ with
$x \mapsto (\nabla u(x))_j$. -/
theorem IsClassicalC2OnClosure.sobolevH1VecValueL_gradToSobolevH1Vec_ae
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) (j : Fin d) :
    (sobolevH1VecValueL (hu.gradToSobolevH1Vec hΩb) j : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ∇ u x j := by
  rw [sobolevH1VecValueL_apply]
  have hspec := (Classical.choose_spec <|
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω) (p := 2)
      isOpen_univ (contDiff_one_gradient_coord_of_two hu.choose_spec.1 j).contDiffOn
      hΩb.isCompact_closure subset_closure (subset_univ _)).1
  filter_upwards [hspec, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  exact hx.trans (congrArg (fun v ↦ v j) (hu.choose_spec.2.2 (subset_closure hxΩ)).symm)

/-- Uniqueness of `hu.gradToSobolevH1Vec hΩb` from its coordinatewise a.e. values on $\Omega$. -/
theorem IsClassicalC2OnClosure.eq_gradToSobolevH1Vec_of_value_ae
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) {w : SobolevH1Vec Ω}
    (hw : ∀ j : Fin d, (W1p.value (w j) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ∇ u x j) :
    w = hu.gradToSobolevH1Vec hΩb := by
  refine PiLp.ext fun j ↦ ?_
  have hrhs := hu.sobolevH1VecValueL_gradToSobolevH1Vec_ae hΩb j
  rw [sobolevH1VecValueL_apply] at hrhs
  exact W1p.ext_value (Lp.ext ((hw j).trans hrhs.symm))

/-- Embedded in $H(\mathrm{div}; \Omega)$, `hu.gradToSobolevH1Vec hΩb` has $L^2$ vector value
agreeing a.e. on $\Omega$ with $\nabla u$. -/
theorem IsClassicalC2OnClosure.value_ofSobolevH1VecL_gradToSobolevH1Vec_ae
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) :
    (HDiv.value (HDiv.ofSobolevH1VecL (hu.gradToSobolevH1Vec hΩb)) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ∇ u := by
  filter_upwards [HDiv.value_ofSobolevH1VecL_ae (hu.gradToSobolevH1Vec hΩb),
    ae_all_iff.2 (hu.sobolevH1VecValueL_gradToSobolevH1Vec_ae hΩb)] with x hx1 hx2
  ext j; rw [hx1 j, hx2 j]

/-- Weak divergence compatibility: for any $C^1$ vector field $\boldsymbol{\psi}$ lifted into
`SobolevH1Vec Ω` on a bounded domain $\Omega$, `sobolevDivL` agrees a.e. with `pointwiseDiv ψ`. -/
theorem sobolevDivL_ae_eq_pointwiseDiv (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) {w : SobolevH1Vec Ω}
    (hw : ∀ j : Fin d, (W1p.value (w j) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ψ x j) :
    (sobolevDivL w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] pointwiseDiv ψ := by
  rw [sobolevDivL_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin d ↦ w1pPartialDerivL j (w j)),
    ae_all_iff.2 fun j : Fin d ↦ w1pPartialDerivL_ae_of_contDiff_one hΩb (hψ j) (hw j) j]
    with x hsum hcoord
  rw [hsum, pointwiseDiv_def]; exact Finset.sum_congr rfl fun j _ ↦ hcoord j

/-- The weak divergence `sobolevDivL (hu.gradToSobolevH1Vec hΩb)` agrees a.e. on $\Omega$ with the
classical Laplacian $\Delta u$. -/
theorem IsClassicalC2OnClosure.sobolevDivL_gradToSobolevH1Vec_ae
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) :
    (sobolevDivL (hu.gradToSobolevH1Vec hΩb) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] Δ u := by
  have hvalU (j : Fin d) :
      (W1p.value (hu.gradToSobolevH1Vec hΩb j) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ∇ hu.choose x j :=
    (Classical.choose_spec <| W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ
      (contDiff_one_gradient_coord_of_two hu.choose_spec.1 j).contDiffOn
      hΩb.isCompact_closure subset_closure (subset_univ _)).1
  filter_upwards [sobolevDivL_ae_eq_pointwiseDiv hΩb
      (contDiff_one_gradient_coord_of_two hu.choose_spec.1) hvalU,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx, Papers.arxiv_2206_07474.pointwiseDiv_gradient_eq_laplacian hu.choose_spec.1 x]
  have heq : u =ᶠ[𝓝 x] hu.choose :=
    eventuallyEq_of_mem (Ω.isOpen.mem_nhds hxΩ) fun y hy ↦ hu.choose_spec.2.1 (subset_closure hy)
  exact (InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds.symm

/-- On a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($0 < d$), the normal boundary
trace of `hu.gradToSobolevH1Vec hΩb` agrees `euclideanSurfaceMeasure`-a.e. with
$y \mapsto \langle \nabla u(y), \boldsymbol{n}(y) \rangle$. -/
theorem IsClassicalC2OnClosure.normalFrontierTrace_gradToSobolevH1Vec_ae (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) :
    (HDiv.normalFrontierTraceL hd hΩ (hu.gradToSobolevH1Vec hΩb) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ ⟪∇ u y, outerNormalBorel volume (⊤ : Opens _)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ :=
  HDiv.normalFrontierTraceL_ae_eq_of_continuousOn hd hΩ hu.continuousOn_gradient
    (hu.value_ofSobolevH1VecL_gradToSobolevH1Vec_ae hΩb)

end ClassicalRegularityAndLifts

/-! ### 2. Classical Neumann and Dirichlet Elliptic Solutions & Variational / Green Identities -/

section ClassicalSolutionsAndVariational

private lemma integral_lp2_mul_congr {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : Lp ℝ 2 μ} {f : α → ℝ} (hf : (p : α → ℝ) =ᵐ[μ] f) (q : Lp ℝ 2 μ) :
    Integrable (fun x ↦ f x * q x) μ ∧ ∫ x, p x * q x ∂μ = ∫ x, f x * q x ∂μ := by
  have hint_pq : Integrable (fun x ↦ p x * q x) μ :=
    (L2.integrable_inner q p).congr (.of_forall fun x ↦ by simp)
  have hae : (fun x ↦ p x * q x) =ᵐ[μ] fun x ↦ f x * q x := by
    filter_upwards [hf] with x hx; rw [hx]
  exact ⟨hint_pq.congr hae, integral_congr_ae hae⟩

variable {d : ℕ}

/-- Classical solution $u \in C^2(\overline{\Omega})$ to the Neumann elliptic boundary value problem
$-\Delta u + u = f$ in $\Omega$, $\nabla u \cdot \boldsymbol{n} = g_1$ a.e. on $\partial\Omega$,
with $f \in L^2(\Omega)$ and $g_1 \in L^2(\partial\Omega)$. -/
def IsNeumannClassicalSol (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsClassicalC2OnClosure Ω u ∧
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    MemLp g₁ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Δ u x + u x = f x) ∧
    ((fun y ↦ ⟪∇ u y, outerNormalBorel volume (⊤ : Opens _)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₁)

/-- Definitional expansion of `IsNeumannClassicalSol`. -/
theorem isNeumannClassicalSol_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNeumannClassicalSol Ω f g₁ u = (IsClassicalC2OnClosure Ω u ∧
      MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      MemLp g₁ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Δ u x + u x = f x) ∧
      ((fun y ↦ ⟪∇ u y, outerNormalBorel volume (⊤ : Opens _)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ)
        =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₁)) := by rfl

@[simp]
theorem isNeumannClassicalSol_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsNeumannClassicalSol Ω f g₁ u ↔ IsClassicalC2OnClosure Ω u ∧
      MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      MemLp g₁ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Δ u x + u x = f x) ∧
      ((fun y ↦ ⟪∇ u y, outerNormalBorel volume (⊤ : Opens _)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ)
        =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₁) := by rfl

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Classical $C^2(\overline{\Omega})$ regularity of a Neumann classical solution. -/
theorem IsNeumannClassicalSol.c2 {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsNeumannClassicalSol Ω f g₁ u) : IsClassicalC2OnClosure Ω u := h.1

/-- Square-integrability $f \in L^2(\Omega)$ of the interior Neumann source. -/
theorem IsNeumannClassicalSol.memLp_rhs {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsNeumannClassicalSol Ω f g₁ u) :
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := h.2.1

/-- Square-integrability $g_1 \in L^2(\partial\Omega)$ of the Neumann boundary flux. -/
theorem IsNeumannClassicalSol.memLp_bdry {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsNeumannClassicalSol Ω f g₁ u) :
    MemLp g₁ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := h.2.2.1

/-- Pointwise interior Neumann PDE $-\Delta u(x) + u(x) = f(x)$ for $x \in \Omega$. -/
theorem IsNeumannClassicalSol.pde_eq {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsNeumannClassicalSol Ω f g₁ u) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) : -Δ u x + u x = f x := h.2.2.2.1 x hx

/-- Almost-everywhere boundary normal condition $\nabla u \cdot \boldsymbol{n} = g_1$ on
$\partial\Omega$. -/
theorem IsNeumannClassicalSol.bdry_ae {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsNeumannClassicalSol Ω f g₁ u) :
    (fun y ↦ ⟪∇ u y, outerNormalBorel volume (⊤ : Opens _)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₁ := h.2.2.2.2

/-- On a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($0 < d$), $L^2(\Omega)$ and
$L^2(\partial\Omega)$ integrability of $(f, g_1)$ follow automatically from
`IsClassicalC2OnClosure Ω u` and the interior/boundary equations. -/
theorem IsNeumannClassicalSol.of_pde (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsClassicalC2OnClosure Ω u)
    (hpde : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Δ u x + u x = f x)
    (hbdry : (fun y ↦ ⟪∇ u y, outerNormalBorel volume (⊤ : Opens _)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₁) :
    IsNeumannClassicalSol Ω f g₁ u := by
  let X := EuclideanSpace ℝ (Fin d)
  have hΩb := (isBoundedLipschitzDomain_iff.mp hΩ).1
  let rhsLp : Lp ℝ 2 (volume.restrict (Ω : Set X)) :=
    -sobolevDivL (hu.gradToSobolevH1Vec hΩb) + W1p.value (hu.toW1p hΩb)
  have hf_ae : (rhsLp : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] f := by
    filter_upwards [Lp.coeFn_add (-sobolevDivL (hu.gradToSobolevH1Vec hΩb))
        (W1p.value (hu.toW1p hΩb)), Lp.coeFn_neg (sobolevDivL (hu.gradToSobolevH1Vec hΩb)),
      hu.sobolevDivL_gradToSobolevH1Vec_ae hΩb, hu.value_toW1p_ae hΩb,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hadd hneg hdiv hval hxΩ
    dsimp only [rhsLp]; rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hdiv, hval, hpde x hxΩ]
  have hg₁_mem : MemLp g₁ 2 (euclideanSurfaceMeasure (Ω : Set X)) :=
    (Lp.memLp (HDiv.normalFrontierTraceL hd hΩ (hu.gradToSobolevH1Vec hΩb))).ae_eq <|
      (hu.normalFrontierTrace_gradToSobolevH1Vec_ae hd hΩ hΩb).trans hbdry
  exact ⟨hu, (Lp.memLp rhsLp).ae_eq hf_ae, hg₁_mem, hpde, hbdry⟩

/-- **Neumann variational identity**: for any classical solution $u$ of the Neumann BVP on a
bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($0 < d$) and any $v \in W^{1,2}(\Omega)$,
$\int_\Omega \nabla u \cdot \nabla v + \int_\Omega u v =
  \int_\Omega f v + \int_{\partial\Omega} g_1 v\,ds$. -/
theorem IsNeumannClassicalSol.variational_identity (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsNeumannClassicalSol Ω f g₁ u)
    (v : W1p volume Ω 2) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ j : Fin d, ∇ u x j * w1pPartialDerivL j v x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), u x * W1p.value v x) =
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * W1p.value v x) +
      (∫ y, g₁ y * frontierTraceEuclidL hd hΩ v y
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let X := EuclideanSpace ℝ (Fin d)
  have hΩb := (isBoundedLipschitzDomain_iff.mp hΩ).1
  let w := hu.c2.gradToSobolevH1Vec hΩb
  have hGG := HDiv.integral_sobolevDivL_mul_add_inner_eq_boundary hd hΩ w v
  obtain ⟨hint_u, _⟩ := integral_lp2_mul_congr (hu.c2.value_toW1p_ae hΩb) (W1p.value v)
  obtain ⟨hint_f, _⟩ := integral_lp2_mul_congr hu.memLp_rhs.coeFn_toLp (W1p.value v)
  have hdiv_eq : (∫ x in (Ω : Set X), sobolevDivL w x * W1p.value v x) =
      (∫ x in (Ω : Set X), u x * W1p.value v x) - (∫ x in (Ω : Set X), f x * W1p.value v x) := by
    rw [← integral_sub hint_u hint_f]; refine integral_congr_ae ?_
    filter_upwards [hu.c2.sobolevDivL_gradToSobolevH1Vec_ae hΩb,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hdiv hxΩ
    have hlap : Δ u x = u x - f x := by linarith [hu.pde_eq hxΩ]
    rw [hdiv, hlap, sub_mul]
  have hgrad_eq : (∫ x in (Ω : Set X), ∑ j : Fin d, sobolevH1VecValueL w j x *
        w1pPartialDerivL j v x) =
      ∫ x in (Ω : Set X), ∑ j : Fin d, ∇ u x j * w1pPartialDerivL j v x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 (hu.c2.sobolevH1VecValueL_gradToSobolevH1Vec_ae hΩb)] with x hx
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j]
  have hbdry_eq : (∫ y, HDiv.normalFrontierTraceL hd hΩ w y * frontierTraceEuclidL hd hΩ v y
        ∂euclideanSurfaceMeasure (Ω : Set X)) =
      ∫ y, g₁ y * frontierTraceEuclidL hd hΩ v y ∂euclideanSurfaceMeasure (Ω : Set X) :=
    (integral_lp2_mul_congr
      ((hu.c2.normalFrontierTrace_gradToSobolevH1Vec_ae hd hΩ hΩb).trans hu.bdry_ae)
      (frontierTraceEuclidL hd hΩ v)).2
  linarith

/-- Classical solution $u \in C^2(\overline{\Omega})$ to the Dirichlet elliptic boundary value
problem $-\Delta u = f$ in $\Omega$, $u = g_2$ on $\partial\Omega$, with $f \in L^2(\Omega)$ and
$g_2 \in L^2(\partial\Omega)$. -/
def IsDirichletClassicalSol (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsClassicalC2OnClosure Ω u ∧
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    MemLp g₂ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Δ u x = f x) ∧
    (∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u y = g₂ y)

/-- Definitional expansion of `IsDirichletClassicalSol`. -/
theorem isDirichletClassicalSol_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDirichletClassicalSol Ω f g₂ u = (IsClassicalC2OnClosure Ω u ∧
      MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      MemLp g₂ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Δ u x = f x) ∧
      (∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u y = g₂ y)) := by rfl

@[simp]
theorem isDirichletClassicalSol_iff {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDirichletClassicalSol Ω f g₂ u ↔ IsClassicalC2OnClosure Ω u ∧
      MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      MemLp g₂ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Δ u x = f x) ∧
      (∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u y = g₂ y) := by rfl

/-- Classical $C^2(\overline{\Omega})$ regularity of a Dirichlet classical solution. -/
theorem IsDirichletClassicalSol.c2 {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsDirichletClassicalSol Ω f g₂ u) : IsClassicalC2OnClosure Ω u := h.1

/-- Square-integrability $f \in L^2(\Omega)$ of the interior Dirichlet source. -/
theorem IsDirichletClassicalSol.memLp_rhs {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsDirichletClassicalSol Ω f g₂ u) :
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := h.2.1

/-- Square-integrability $g_2 \in L^2(\partial\Omega)$ of the Dirichlet boundary data. -/
theorem IsDirichletClassicalSol.memLp_bdry {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsDirichletClassicalSol Ω f g₂ u) :
    MemLp g₂ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := h.2.2.1

/-- Pointwise interior Poisson PDE $-\Delta u(x) = f(x)$ for $x \in \Omega$. -/
theorem IsDirichletClassicalSol.pde_eq {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsDirichletClassicalSol Ω f g₂ u) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) : -Δ u x = f x := h.2.2.2.1 x hx

/-- Pointwise boundary Dirichlet condition $u(y) = g_2(y)$ for $y \in \partial\Omega$. -/
theorem IsDirichletClassicalSol.bdry_eq {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsDirichletClassicalSol Ω f g₂ u) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) : u y = g₂ y := h.2.2.2.2 y hy

/-- On a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($0 < d$), the boundary trace of
`hu.c2.toW1p hΩb` agrees `euclideanSurfaceMeasure`-a.e. with $g_2$. -/
theorem IsDirichletClassicalSol.frontierTrace_toW1p_ae (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsDirichletClassicalSol Ω f g₂ u) :
    (frontierTraceEuclidL hd hΩ (hu.c2.toW1p hΩb) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₂ := by
  have hfr : ∀ᵐ y ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [euclideanSurfaceMeasure_def]; exact ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hu.c2.frontierTrace_toW1p_ae hd hΩ hΩb, hfr] with y hy1 hy2
  exact hy1.trans (hu.bdry_eq hy2)

/-- On a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($0 < d$), $L^2(\Omega)$ and
$L^2(\partial\Omega)$ integrability of $(f, g_2)$ follow automatically from
`IsClassicalC2OnClosure Ω u` and the interior/boundary equations. -/
theorem IsDirichletClassicalSol.of_pde (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsClassicalC2OnClosure Ω u)
    (hpde : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Δ u x = f x)
    (hbdry : ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), u y = g₂ y) :
    IsDirichletClassicalSol Ω f g₂ u := by
  let X := EuclideanSpace ℝ (Fin d)
  have hΩb := (isBoundedLipschitzDomain_iff.mp hΩ).1
  let rhsLp : Lp ℝ 2 (volume.restrict (Ω : Set X)) := -sobolevDivL (hu.gradToSobolevH1Vec hΩb)
  have hf_ae : (rhsLp : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] f := by
    filter_upwards [Lp.coeFn_neg (sobolevDivL (hu.gradToSobolevH1Vec hΩb)),
      hu.sobolevDivL_gradToSobolevH1Vec_ae hΩb,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hneg hdiv hxΩ
    dsimp only [rhsLp]; rw [hneg, Pi.neg_apply, hdiv, hpde x hxΩ]
  have hfr : ∀ᵐ y ∂euclideanSurfaceMeasure (Ω : Set X), y ∈ frontier (Ω : Set X) := by
    rw [euclideanSurfaceMeasure_def]; exact ae_restrict_mem isClosed_frontier.measurableSet
  let trLp := frontierTraceEuclidL hd hΩ (hu.toW1p hΩb)
  have hg₂_ae : (trLp : X → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set X)] g₂ := by
    filter_upwards [hu.frontierTrace_toW1p_ae hd hΩ hΩb, hfr] with y hy1 hy2
    exact hy1.trans (hbdry y hy2)
  exact ⟨hu, (Lp.memLp rhsLp).ae_eq hf_ae, (Lp.memLp trLp).ae_eq hg₂_ae, hpde, hbdry⟩

/-- **Dirichlet Green identity**: for any classical solution $u$ of the Dirichlet BVP on a bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($0 < d$) and any $v \in W^{1,2}(\Omega)$,
$-\int_{\partial\Omega} (\gamma_{\boldsymbol{n}} \nabla u) v\,ds +
  \int_\Omega \nabla u \cdot \nabla v = \int_\Omega f v$. -/
theorem IsDirichletClassicalSol.green_identity (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsDirichletClassicalSol Ω f g₂ u) (v : W1p volume Ω 2) :
    -(∫ y, HDiv.normalFrontierTraceL hd hΩ (hu.c2.gradToSobolevH1Vec hΩb) y *
        frontierTraceEuclidL hd hΩ v y
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ j : Fin d, ∇ u x j * w1pPartialDerivL j v x) =
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * W1p.value v x := by
  let X := EuclideanSpace ℝ (Fin d)
  let w := hu.c2.gradToSobolevH1Vec hΩb
  have hGG := HDiv.integral_sobolevDivL_mul_add_inner_eq_boundary hd hΩ w v
  have hdiv_eq : (∫ x in (Ω : Set X), sobolevDivL w x * W1p.value v x) =
      -∫ x in (Ω : Set X), f x * W1p.value v x := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [hu.c2.sobolevDivL_gradToSobolevH1Vec_ae hΩb,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hdiv hxΩ
    have hlap : Δ u x = -f x := by linarith [hu.pde_eq hxΩ]
    rw [hdiv, hlap, neg_mul]
  have hgrad_eq : (∫ x in (Ω : Set X), ∑ j : Fin d, sobolevH1VecValueL w j x *
        w1pPartialDerivL j v x) =
      ∫ x in (Ω : Set X), ∑ j : Fin d, ∇ u x j * w1pPartialDerivL j v x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 (hu.c2.sobolevH1VecValueL_gradToSobolevH1Vec_ae hΩb)] with x hx
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j]
  linarith

end ClassicalSolutionsAndVariational

/-! ### 3. Sobolev Residuals, Expected Losses (`L^N`, `L^D`), and Weierstrass Minimizers -/

section SobolevResidualsAndExpectedLoss

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Coordinatewise $L^2(\Omega)^d$ weak-gradient tuple of $\phi \in W^{1,2}(\Omega)$. -/
def w1pGradPiLp (φ : W1p volume Ω 2) :
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  WithLp.toLp 2 fun j : Fin d ↦ w1pPartialDerivL j φ

/-- Definitional expansion of `w1pGradPiLp`. -/
theorem w1pGradPiLp_def (φ : W1p volume Ω 2) :
    w1pGradPiLp φ = WithLp.toLp 2 fun j : Fin d ↦ w1pPartialDerivL j φ := by rfl

@[simp]
theorem w1pGradPiLp_apply (φ : W1p volume Ω 2) (j : Fin d) :
    w1pGradPiLp φ j = w1pPartialDerivL j φ := by rfl

/-- Squared norm identity `‖w1pGradPiLp φ‖² = ‖W1p.gradient φ‖²`. -/
theorem norm_w1pGradPiLp_sq (φ : W1p volume Ω 2) :
    ‖w1pGradPiLp φ‖ ^ 2 = ‖W1p.gradient φ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; exact sum_norm_sq_w1pPartialDerivL_eq φ

/-- Exact norm identity `‖w1pGradPiLp φ‖ = ‖W1p.gradient φ‖`. -/
theorem norm_w1pGradPiLp_eq (φ : W1p volume Ω 2) : ‖w1pGradPiLp φ‖ = ‖W1p.gradient φ‖ := by
  have hsq := norm_w1pGradPiLp_sq φ
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- Continuous linear weak-gradient operator `W^{1,2}(Ω) →L[ℝ] L²(Ω)^d`. -/
def w1pGradPiLpL :
    W1p volume Ω 2 →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  LinearMap.mkContinuous
    { toFun := w1pGradPiLp
      map_add' := fun u v ↦ PiLp.ext fun j ↦ map_add (w1pPartialDerivL j) u v
      map_smul' := fun c u ↦ PiLp.ext fun j ↦ map_smul (w1pPartialDerivL j) c u }
    1 fun φ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_w1pGradPiLp_eq]; exact W1p.norm_gradient_le φ

@[simp]
theorem w1pGradPiLpL_apply (φ : W1p volume Ω 2) : w1pGradPiLpL φ = w1pGradPiLp φ := by rfl

@[simp]
theorem w1pGradPiLp_zero : w1pGradPiLp (0 : W1p volume Ω 2) = 0 := map_zero w1pGradPiLpL

@[simp]
theorem w1pGradPiLp_add (φ₁ φ₂ : W1p volume Ω 2) :
    w1pGradPiLp (φ₁ + φ₂) = w1pGradPiLp φ₁ + w1pGradPiLp φ₂ := map_add w1pGradPiLpL φ₁ φ₂

@[simp]
theorem w1pGradPiLp_sub (φ₁ φ₂ : W1p volume Ω 2) :
    w1pGradPiLp (φ₁ - φ₂) = w1pGradPiLp φ₁ - w1pGradPiLp φ₂ := map_sub w1pGradPiLpL φ₁ φ₂

@[simp]
theorem w1pGradPiLp_neg (φ : W1p volume Ω 2) : w1pGradPiLp (-φ) = -w1pGradPiLp φ :=
  map_neg w1pGradPiLpL φ

@[simp]
theorem w1pGradPiLp_smul (c : ℝ) (φ : W1p volume Ω 2) :
    w1pGradPiLp (c • φ) = c • w1pGradPiLp φ := map_smul w1pGradPiLpL c φ

/-- Exact compatibility between the weak gradient of `hu.toW1p hΩb` and the vector value of
`hu.gradToSobolevH1Vec hΩb` in $L^2(\Omega)^d$. -/
theorem IsClassicalC2OnClosure.w1pGradPiLp_toW1p_eq
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) :
    w1pGradPiLp (hu.toW1p hΩb) = sobolevH1VecValueL (hu.gradToSobolevH1Vec hΩb) := by
  refine PiLp.ext fun j ↦ ?_; rw [w1pGradPiLp_apply]
  exact Lp.ext ((hu.w1pPartialDerivL_toW1p_ae hΩb j).trans
    (hu.sobolevH1VecValueL_gradToSobolevH1Vec_ae hΩb j).symm)

private lemma inner_lp2_eq_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p q : Lp ℝ 2 μ) : ⟪p, q⟫_ℝ = ∫ x, p x * q x ∂μ := by
  rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])

private lemma inner_w1pGradPiLp_toW1p_eq (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsClassicalC2OnClosure Ω u) (v : W1p volume Ω 2) :
    ⟪w1pGradPiLp (hu.toW1p hΩb), w1pGradPiLp v⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ j : Fin d, ∇ u x j * w1pPartialDerivL j v x :=
  by rw [PiLp.inner_apply]
     have hterm (j : Fin d) := (inner_lp2_eq_integral_mul (w1pGradPiLp (hu.toW1p hΩb) j)
       (w1pGradPiLp v j)).trans
       (integral_lp2_mul_congr (hu.w1pPartialDerivL_toW1p_ae hΩb j) (w1pPartialDerivL j v)).2
     have hint (j : Fin d) :=
       (integral_lp2_mul_congr (hu.w1pPartialDerivL_toW1p_ae hΩb j) (w1pPartialDerivL j v)).1
     simp_rw [hterm]; exact (integral_finsetSum Finset.univ fun j _ ↦ hint j).symm

/-- Hilbert-space inner-product form of the Neumann variational identity on $W^{1,2}(\Omega)$. -/
theorem IsNeumannClassicalSol.variational_identity_inner (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₁) (v : W1p volume Ω 2) :
    ⟪w1pGradPiLp (hu.c2.toW1p hΩb), w1pGradPiLp v⟫_ℝ +
      ⟪W1p.value (hu.c2.toW1p hΩb), W1p.value v⟫_ℝ =
    ⟪fLp, W1p.value v⟫_ℝ + ⟪g₁Lp, frontierTraceEuclidL hd hΩ v⟫_ℝ := by
  rw [inner_w1pGradPiLp_toW1p_eq hΩb hu.c2 v,
    (inner_lp2_eq_integral_mul _ _).trans
      (integral_lp2_mul_congr (hu.c2.value_toW1p_ae hΩb) (W1p.value v)).2,
    (inner_lp2_eq_integral_mul _ _).trans (integral_lp2_mul_congr hf_ae (W1p.value v)).2,
    (inner_lp2_eq_integral_mul _ _).trans
      (integral_lp2_mul_congr hg₁_ae (frontierTraceEuclidL hd hΩ v)).2]
  exact hu.variational_identity hd hΩ v

/-- Hilbert-space inner-product form of the Dirichlet Green identity on $W^{1,2}(\Omega)$. -/
theorem IsDirichletClassicalSol.green_identity_inner (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsDirichletClassicalSol Ω f g₂ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) (v : W1p volume Ω 2) :
    -⟪HDiv.normalFrontierTraceL hd hΩ (hu.c2.gradToSobolevH1Vec hΩb),
        frontierTraceEuclidL hd hΩ v⟫_ℝ +
      ⟪w1pGradPiLp (hu.c2.toW1p hΩb), w1pGradPiLp v⟫_ℝ = ⟪fLp, W1p.value v⟫_ℝ := by
  rw [inner_lp2_eq_integral_mul, inner_w1pGradPiLp_toW1p_eq hΩb hu.c2 v,
    (inner_lp2_eq_integral_mul _ _).trans (integral_lp2_mul_congr hf_ae (W1p.value v)).2]
  exact hu.green_identity hd hΩ hΩb v

/-- Gradient compatibility residual
$R_g(\phi, \boldsymbol{\psi}) = \|\nabla\phi - \boldsymbol{\psi}\|_{L^2(\Omega)}$. -/
def gradResidual (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) : ℝ :=
  ‖w1pGradPiLp φ - sobolevH1VecValueL ψ‖

/-- Definitional expansion of `gradResidual`. -/
theorem gradResidual_def (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) :
    gradResidual φ ψ = ‖w1pGradPiLp φ - sobolevH1VecValueL ψ‖ := by rfl

/-- Interior Neumann PDE residual
$R^N_e(\phi, \boldsymbol{\psi}) = \|-\mathrm{div}(\boldsymbol{\psi}) + \phi - f\|_{L^2(\Omega)}$. -/
def neumannEqResidual (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) : ℝ :=
  ‖-sobolevDivL ψ + W1p.value φ - fLp‖

/-- Definitional expansion of `neumannEqResidual`. -/
theorem neumannEqResidual_def (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) :
    neumannEqResidual fLp φ ψ = ‖-sobolevDivL ψ + W1p.value φ - fLp‖ := by rfl

/-- Interior Dirichlet PDE residual
$R^D_e(\boldsymbol{\psi}) = \|-\mathrm{div}(\boldsymbol{\psi}) - f\|_{L^2(\Omega)}$. -/
def dirichletEqResidual (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ψ : SobolevH1Vec Ω) : ℝ := ‖-sobolevDivL ψ - fLp‖

/-- Definitional expansion of `dirichletEqResidual`. -/
theorem dirichletEqResidual_def
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (ψ : SobolevH1Vec Ω) :
    dirichletEqResidual fLp ψ = ‖-sobolevDivL ψ - fLp‖ := by rfl

/-- Boundary Neumann residual $R^N_b(\boldsymbol{\psi})$ given by
$\|\boldsymbol{\psi} \cdot \boldsymbol{n} - g_1\|_{L^2(\partial\Omega)}$. -/
def neumannBdryResidual (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ψ : SobolevH1Vec Ω) : ℝ := ‖HDiv.normalFrontierTraceL hd hΩ ψ - g₁Lp‖

/-- Definitional expansion of `neumannBdryResidual`. -/
theorem neumannBdryResidual_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ψ : SobolevH1Vec Ω) :
    neumannBdryResidual hd hΩ g₁Lp ψ = ‖HDiv.normalFrontierTraceL hd hΩ ψ - g₁Lp‖ := by rfl

/-- Boundary Dirichlet residual $R^D_b(\phi) = \|\phi - g_2\|_{L^2(\partial\Omega)}$. -/
def dirichletBdryResidual (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : W1p volume Ω 2) : ℝ := ‖frontierTraceEuclidL hd hΩ φ - g₂Lp‖

/-- Definitional expansion of `dirichletBdryResidual`. -/
theorem dirichletBdryResidual_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : W1p volume Ω 2) :
    dirichletBdryResidual hd hΩ g₂Lp φ = ‖frontierTraceEuclidL hd hΩ φ - g₂Lp‖ := by rfl

/-- Nonnegativity of `gradResidual`. -/
theorem gradResidual_nonneg (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) : 0 ≤ gradResidual φ ψ :=
  norm_nonneg _

/-- Nonnegativity of `neumannEqResidual`. -/
theorem neumannEqResidual_nonneg
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) : 0 ≤ neumannEqResidual fLp φ ψ := norm_nonneg _

/-- Nonnegativity of `dirichletEqResidual`. -/
theorem dirichletEqResidual_nonneg
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ψ : SobolevH1Vec Ω) : 0 ≤ dirichletEqResidual fLp ψ := norm_nonneg _

/-- Nonnegativity of `neumannBdryResidual`. -/
theorem neumannBdryResidual_nonneg (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ψ : SobolevH1Vec Ω) : 0 ≤ neumannBdryResidual hd hΩ g₁Lp ψ := norm_nonneg _

/-- Nonnegativity of `dirichletBdryResidual`. -/
theorem dirichletBdryResidual_nonneg (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : W1p volume Ω 2) : 0 ≤ dirichletBdryResidual hd hΩ g₂Lp φ := norm_nonneg _

/-- Population (expected) mixed residual loss for the Neumann BVP:
$L^N(\phi, \boldsymbol{\psi}) = R_g(\phi, \boldsymbol{\psi})^2 +
  \lambda_1 R^N_e(\phi, \boldsymbol{\psi})^2 + \lambda_2 R^N_b(\boldsymbol{\psi})^2$. -/
def expectedLossNeumann (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (lam₁ lam₂ : ℝ) (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) : ℝ :=
  gradResidual φ ψ ^ 2 + lam₁ * neumannEqResidual fLp φ ψ ^ 2 +
    lam₂ * neumannBdryResidual hd hΩ g₁Lp ψ ^ 2

/-- Definitional expansion of `expectedLossNeumann`. -/
theorem expectedLossNeumann_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (lam₁ lam₂ : ℝ) (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) :
    expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φ ψ = gradResidual φ ψ ^ 2 +
      lam₁ * neumannEqResidual fLp φ ψ ^ 2 + lam₂ * neumannBdryResidual hd hΩ g₁Lp ψ ^ 2 := by rfl

/-- Population (expected) mixed residual loss for the Dirichlet BVP:
$L^D(\phi, \boldsymbol{\psi}) = R_g(\phi, \boldsymbol{\psi})^2 +
  \lambda_1 R^D_e(\boldsymbol{\psi})^2 + \lambda_2 R^D_b(\phi)^2$. -/
def expectedLossDirichlet (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (lam₁ lam₂ : ℝ) (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) : ℝ :=
  gradResidual φ ψ ^ 2 + lam₁ * dirichletEqResidual fLp ψ ^ 2 +
    lam₂ * dirichletBdryResidual hd hΩ g₂Lp φ ^ 2

/-- Definitional expansion of `expectedLossDirichlet`. -/
theorem expectedLossDirichlet_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (lam₁ lam₂ : ℝ) (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) :
    expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φ ψ = gradResidual φ ψ ^ 2 +
      lam₁ * dirichletEqResidual fLp ψ ^ 2 + lam₂ * dirichletBdryResidual hd hΩ g₂Lp φ ^ 2 := by rfl

/-- Nonnegativity of `expectedLossNeumann` when $\lambda_1, \lambda_2 \ge 0$. -/
theorem expectedLossNeumann_nonneg (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) :
    0 ≤ expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φ ψ := by
  rw [expectedLossNeumann_def]; positivity

/-- Nonnegativity of `expectedLossDirichlet` when $\lambda_1, \lambda_2 \ge 0$. -/
theorem expectedLossDirichlet_nonneg (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) :
    0 ≤ expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φ ψ := by
  rw [expectedLossDirichlet_def]; positivity

/-- The gradient residual vanishes identically on `(hu.toW1p hΩb, hu.gradToSobolevH1Vec hΩb)`. -/
theorem IsClassicalC2OnClosure.gradResidual_eq_zero
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsClassicalC2OnClosure Ω u) :
    gradResidual (hu.toW1p hΩb) (hu.gradToSobolevH1Vec hΩb) = 0 := by
  rw [gradResidual_def, hu.w1pGradPiLp_toW1p_eq hΩb, sub_self, norm_zero]

/-- At the Sobolev lifts of a classical Neumann solution $(u, \nabla u)$, `expectedLossNeumann`
and all three constituent residuals vanish identically. -/
theorem IsNeumannClassicalSol.expectedLossNeumann_eq_zero (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₁) (lam₁ lam₂ : ℝ) :
    neumannEqResidual fLp (hu.c2.toW1p hΩb) (hu.c2.gradToSobolevH1Vec hΩb) = 0 ∧
      neumannBdryResidual hd hΩ g₁Lp (hu.c2.gradToSobolevH1Vec hΩb) = 0 ∧
      expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂
        (hu.c2.toW1p hΩb) (hu.c2.gradToSobolevH1Vec hΩb) = 0 := by
  have heq0 : -sobolevDivL (hu.c2.gradToSobolevH1Vec hΩb) + W1p.value (hu.c2.toW1p hΩb) - fLp = 0 :=
    by rw [sub_eq_zero]; refine Lp.ext ?_
       filter_upwards [Lp.coeFn_add (-sobolevDivL (hu.c2.gradToSobolevH1Vec hΩb))
           (W1p.value (hu.c2.toW1p hΩb)),
         Lp.coeFn_neg (sobolevDivL (hu.c2.gradToSobolevH1Vec hΩb)),
         hu.c2.sobolevDivL_gradToSobolevH1Vec_ae hΩb, hu.c2.value_toW1p_ae hΩb, hf_ae,
         ae_restrict_mem Ω.isOpen.measurableSet] with x hadd hneg hdiv hval hfx hxΩ
       rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hdiv, hval, hfx, hu.pde_eq hxΩ]
  have hbd0 : HDiv.normalFrontierTraceL hd hΩ (hu.c2.gradToSobolevH1Vec hΩb) - g₁Lp = 0 := by
    rw [sub_eq_zero]
    exact Lp.ext (((hu.c2.normalFrontierTrace_gradToSobolevH1Vec_ae hd hΩ hΩb).trans hu.bdry_ae)
      |>.trans hg₁_ae.symm)
  have hr_e : neumannEqResidual fLp (hu.c2.toW1p hΩb) (hu.c2.gradToSobolevH1Vec hΩb) = 0 := by
    rw [neumannEqResidual_def, heq0, norm_zero]
  have hr_b : neumannBdryResidual hd hΩ g₁Lp (hu.c2.gradToSobolevH1Vec hΩb) = 0 := by
    rw [neumannBdryResidual_def, hbd0, norm_zero]
  refine ⟨hr_e, hr_b, ?_⟩
  rw [expectedLossNeumann_def, hu.c2.gradResidual_eq_zero hΩb, hr_e, hr_b]; ring

/-- At the Sobolev lifts of a classical Dirichlet solution $(u, \nabla u)$, `expectedLossDirichlet`
and all three constituent residuals vanish identically. -/
theorem IsDirichletClassicalSol.expectedLossDirichlet_eq_zero (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsDirichletClassicalSol Ω f g₂ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f)
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₂) (lam₁ lam₂ : ℝ) :
    dirichletEqResidual fLp (hu.c2.gradToSobolevH1Vec hΩb) = 0 ∧
      dirichletBdryResidual hd hΩ g₂Lp (hu.c2.toW1p hΩb) = 0 ∧
      expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂
        (hu.c2.toW1p hΩb) (hu.c2.gradToSobolevH1Vec hΩb) = 0 := by
  have heq0 : -sobolevDivL (hu.c2.gradToSobolevH1Vec hΩb) - fLp = 0 := by
    rw [sub_eq_zero]; refine Lp.ext ?_
    filter_upwards [Lp.coeFn_neg (sobolevDivL (hu.c2.gradToSobolevH1Vec hΩb)),
      hu.c2.sobolevDivL_gradToSobolevH1Vec_ae hΩb, hf_ae,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hneg hdiv hfx hxΩ
    rw [hneg, Pi.neg_apply, hdiv, hfx, hu.pde_eq hxΩ]
  have hbd0 : frontierTraceEuclidL hd hΩ (hu.c2.toW1p hΩb) - g₂Lp = 0 := by
    rw [sub_eq_zero]; exact Lp.ext ((hu.frontierTrace_toW1p_ae hd hΩ hΩb).trans hg₂_ae.symm)
  have hr_e : dirichletEqResidual fLp (hu.c2.gradToSobolevH1Vec hΩb) = 0 := by
    rw [dirichletEqResidual_def, heq0, norm_zero]
  have hr_b : dirichletBdryResidual hd hΩ g₂Lp (hu.c2.toW1p hΩb) = 0 := by
    rw [dirichletBdryResidual_def, hbd0, norm_zero]
  refine ⟨hr_e, hr_b, ?_⟩
  rw [expectedLossDirichlet_def, hu.c2.gradResidual_eq_zero hΩb, hr_e, hr_b]; ring

/-- Joint continuity of `expectedLossNeumann` on `W1p volume Ω 2 × SobolevH1Vec Ω`. -/
theorem continuous_expectedLossNeumann (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) (lam₁ lam₂ : ℝ) :
    Continuous fun p : W1p volume Ω 2 × SobolevH1Vec Ω ↦
      expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ p.1 p.2 := by
  simp only [expectedLossNeumann_def, gradResidual_def, neumannEqResidual_def,
    neumannBdryResidual_def, ← W1p.valueL_apply, ← w1pGradPiLpL_apply]
  have hrg : Continuous fun p : W1p volume Ω 2 × SobolevH1Vec Ω ↦
      ‖w1pGradPiLpL p.1 - sobolevH1VecValueL p.2‖ :=
    (((w1pGradPiLpL (Ω := Ω)).continuous.comp continuous_fst).sub
      ((sobolevH1VecValueL (Ω := Ω)).continuous.comp continuous_snd)).norm
  have hre : Continuous fun p : W1p volume Ω 2 × SobolevH1Vec Ω ↦
      ‖-sobolevDivL p.2 + W1p.valueL p.1 - fLp‖ :=
    (((((sobolevDivL (Ω := Ω)).continuous.comp continuous_snd).neg).add
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp
        continuous_fst)).sub continuous_const).norm
  have hrb : Continuous fun p : W1p volume Ω 2 × SobolevH1Vec Ω ↦
      ‖HDiv.normalFrontierTraceL hd hΩ p.2 - g₁Lp‖ :=
    (((HDiv.normalFrontierTraceL hd hΩ).continuous.comp continuous_snd).sub continuous_const).norm
  exact ((hrg.pow 2).add (continuous_const.mul (hre.pow 2))).add (continuous_const.mul (hrb.pow 2))

/-- Joint continuity of `expectedLossDirichlet` on `W1p volume Ω 2 × SobolevH1Vec Ω`. -/
theorem continuous_expectedLossDirichlet (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) (lam₁ lam₂ : ℝ) :
    Continuous fun p : W1p volume Ω 2 × SobolevH1Vec Ω ↦
      expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ p.1 p.2 := by
  simp only [expectedLossDirichlet_def, gradResidual_def, dirichletEqResidual_def,
    dirichletBdryResidual_def, ← w1pGradPiLpL_apply]
  have hrg : Continuous fun p : W1p volume Ω 2 × SobolevH1Vec Ω ↦
      ‖w1pGradPiLpL p.1 - sobolevH1VecValueL p.2‖ :=
    (((w1pGradPiLpL (Ω := Ω)).continuous.comp continuous_fst).sub
      ((sobolevH1VecValueL (Ω := Ω)).continuous.comp continuous_snd)).norm
  have hre : Continuous fun p : W1p volume Ω 2 × SobolevH1Vec Ω ↦ ‖-sobolevDivL p.2 - fLp‖ :=
    ((((sobolevDivL (Ω := Ω)).continuous.comp continuous_snd).neg).sub continuous_const).norm
  have hrb : Continuous fun p : W1p volume Ω 2 × SobolevH1Vec Ω ↦
      ‖frontierTraceEuclidL hd hΩ p.1 - g₂Lp‖ :=
    (((frontierTraceEuclidL hd hΩ).continuous.comp continuous_fst).sub continuous_const).norm
  exact ((hrg.pow 2).add (continuous_const.mul (hre.pow 2))).add (continuous_const.mul (hrb.pow 2))

/-- **Weierstrass existence of population minimizers (`expectedLossNeumann`)**: on nonempty
compact subsets $V \subseteq W^{1,2}(\Omega)$ and $W \subseteq H^1(\Omega; \mathbb{R}^d)$,
`expectedLossNeumann` attains its minimum on $V \times W$. -/
theorem exists_isMinOn_expectedLossNeumann (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) (lam₁ lam₂ : ℝ)
    {V : Set (W1p volume Ω 2)} (hVc : IsCompact V) (hVne : V.Nonempty)
    {W : Set (SobolevH1Vec Ω)} (hWc : IsCompact W) (hWne : W.Nonempty) :
    ∃ φStar ∈ V, ∃ ψStar ∈ W, ∀ φ ∈ V, ∀ ψ ∈ W,
      expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φStar ψStar ≤
        expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φ ψ := by
  obtain ⟨pStar, hpStar, hmin⟩ := (hVc.prod hWc).exists_isMinOn (hVne.prod hWne)
    (continuous_expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂).continuousOn
  rw [isMinOn_iff] at hmin
  exact ⟨pStar.1, hpStar.1, pStar.2, hpStar.2, fun φ hφ ψ hψ ↦ hmin (φ, ψ) ⟨hφ, hψ⟩⟩

/-- **Weierstrass existence of population minimizers (`expectedLossDirichlet`)**: on nonempty
compact subsets $V \subseteq W^{1,2}(\Omega)$ and $W \subseteq H^1(\Omega; \mathbb{R}^d)$,
`expectedLossDirichlet` attains its minimum on $V \times W$. -/
theorem exists_isMinOn_expectedLossDirichlet (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) (lam₁ lam₂ : ℝ)
    {V : Set (W1p volume Ω 2)} (hVc : IsCompact V) (hVne : V.Nonempty)
    {W : Set (SobolevH1Vec Ω)} (hWc : IsCompact W) (hWne : W.Nonempty) :
    ∃ φStar ∈ V, ∃ ψStar ∈ W, ∀ φ ∈ V, ∀ ψ ∈ W,
      expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φStar ψStar ≤
        expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φ ψ := by
  obtain ⟨pStar, hpStar, hmin⟩ := (hVc.prod hWc).exists_isMinOn (hVne.prod hWne)
    (continuous_expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂).continuousOn
  rw [isMinOn_iff] at hmin
  exact ⟨pStar.1, hpStar.1, pStar.2, hpStar.2, fun φ hφ ψ hψ ↦ hmin (φ, ψ) ⟨hφ, hψ⟩⟩

end SobolevResidualsAndExpectedLoss

/-! ### 4. Pointwise Loss Densities, Empirical Losses (`L^N_n`, `L^D_n`), and Integral Bridges -/

section PointwiseLossesAndIntegralBridge

variable {d : ℕ}

/-- Pointwise interior Neumann loss density
$\|\nabla\phi(x) - \boldsymbol{\psi}(x)\|_2^2 +
  \lambda_1 (-\mathrm{div}(\boldsymbol{\psi})(x) + \phi(x) - f(x))^2$. -/
def neumannIntLossDensity (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-pointwiseDiv ψ x + φ x - f x) ^ 2

/-- Definitional expansion of `neumannIntLossDensity`. -/
theorem neumannIntLossDensity_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    neumannIntLossDensity f lam₁ φ ψ x =
      ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-pointwiseDiv ψ x + φ x - f x) ^ 2 := by rfl

/-- Pointwise boundary Neumann loss density
$\lambda_2 (\langle \boldsymbol{\psi}(y), \boldsymbol{\nu}(y) \rangle - g_1(y))^2$. -/
def neumannBdryLossDensity (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₁ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₂ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := lam₂ * (⟪ψ y, ν y⟫_ℝ - g₁ y) ^ 2

/-- Definitional expansion of `neumannBdryLossDensity`. -/
theorem neumannBdryLossDensity_def (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₁ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₂ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    neumannBdryLossDensity ν g₁ lam₂ ψ y = lam₂ * (⟪ψ y, ν y⟫_ℝ - g₁ y) ^ 2 := by rfl

/-- Pointwise interior Dirichlet loss density
$\|\nabla\phi(x) - \boldsymbol{\psi}(x)\|_2^2 +
  \lambda_1 (-\mathrm{div}(\boldsymbol{\psi})(x) - f(x))^2$. -/
def dirichletIntLossDensity (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-pointwiseDiv ψ x - f x) ^ 2

/-- Definitional expansion of `dirichletIntLossDensity`. -/
theorem dirichletIntLossDensity_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletIntLossDensity f lam₁ φ ψ x =
      ‖∇ φ x - ψ x‖ ^ 2 + lam₁ * (-pointwiseDiv ψ x - f x) ^ 2 := by rfl

/-- Pointwise boundary Dirichlet loss density $\lambda_2 (\phi(y) - g_2(y))^2$. -/
def dirichletBdryLossDensity (g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam₂ * (φ y - g₂ y) ^ 2

/-- Definitional expansion of `dirichletBdryLossDensity`. -/
theorem dirichletBdryLossDensity_def (g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    dirichletBdryLossDensity g₂ lam₂ φ y = lam₂ * (φ y - g₂ y) ^ 2 := by rfl

/-- Empirical mixed residual loss $L^N_n(\phi, \boldsymbol{\psi})$ for the Neumann BVP on interior
samples `xInt` and boundary samples `xBdry`. -/
def empiricalLossNeumann {n nBar : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam₁ lam₂ : ℝ) (xInt : Fin n → EuclideanSpace ℝ (Fin d))
    (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, neumannIntLossDensity f lam₁ φ ψ (xInt i)) +
    (nBar : ℝ)⁻¹ * (∑ i : Fin nBar, neumannBdryLossDensity ν g₁ lam₂ ψ (xBdry i))

/-- Definitional expansion of `empiricalLossNeumann`. -/
theorem empiricalLossNeumann_def {n nBar : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam₁ lam₂ : ℝ) (xInt : Fin n → EuclideanSpace ℝ (Fin d))
    (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry φ ψ =
      (n : ℝ)⁻¹ * (∑ i : Fin n, neumannIntLossDensity f lam₁ φ ψ (xInt i)) +
        (nBar : ℝ)⁻¹ * (∑ i : Fin nBar, neumannBdryLossDensity ν g₁ lam₂ ψ (xBdry i)) := by rfl

/-- Empirical mixed residual loss $L^D_n(\phi, \boldsymbol{\psi})$ for the Dirichlet BVP on
interior samples `xInt` and boundary samples `xBdry`. -/
def empiricalLossDirichlet {n nBar : ℕ} (f g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (xInt : Fin n → EuclideanSpace ℝ (Fin d)) (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, dirichletIntLossDensity f lam₁ φ ψ (xInt i)) +
    (nBar : ℝ)⁻¹ * (∑ i : Fin nBar, dirichletBdryLossDensity g₂ lam₂ φ (xBdry i))

/-- Definitional expansion of `empiricalLossDirichlet`. -/
theorem empiricalLossDirichlet_def {n nBar : ℕ} (f g₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam₁ lam₂ : ℝ) (xInt : Fin n → EuclideanSpace ℝ (Fin d))
    (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry φ ψ =
      (n : ℝ)⁻¹ * (∑ i : Fin n, dirichletIntLossDensity f lam₁ φ ψ (xInt i)) +
        (nBar : ℝ)⁻¹ * (∑ i : Fin nBar, dirichletBdryLossDensity g₂ lam₂ φ (xBdry i)) := by rfl

/-- Nonnegativity of `empiricalLossNeumann` when $\lambda_1, \lambda_2 \ge 0$. -/
theorem empiricalLossNeumann_nonneg {n nBar : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (xInt : Fin n → EuclideanSpace ℝ (Fin d))
    (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry φ ψ := by
  rw [empiricalLossNeumann_def]
  exact add_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ by rw [neumannIntLossDensity_def]; positivity))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg nBar))
      (Finset.sum_nonneg fun _ _ ↦ by rw [neumannBdryLossDensity_def]; positivity))

/-- Nonnegativity of `empiricalLossDirichlet` when $\lambda_1, \lambda_2 \ge 0$. -/
theorem empiricalLossDirichlet_nonneg {n nBar : ℕ} (f g₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (xInt : Fin n → EuclideanSpace ℝ (Fin d)) (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry φ ψ := by
  rw [empiricalLossDirichlet_def]
  exact add_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ by rw [dirichletIntLossDensity_def]; positivity))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg nBar))
      (Finset.sum_nonneg fun _ _ ↦ by rw [dirichletBdryLossDensity_def]; positivity))

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma integral_grad_diff_sq_eq (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {φ_W1p : W1p volume Ω 2}
    (hφ_ae : (W1p.value φ_W1p : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ) {ψ_H1Vec : SobolevH1Vec Ω}
    (hψ_ae : ∀ j : Fin d, (W1p.value (ψ_H1Vec j) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ψ x j) :
    IntegrableOn (fun x ↦ ‖∇ φ x - ψ x‖ ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖∇ φ x - ψ x‖ ^ 2) =
        gradResidual φ_W1p ψ_H1Vec ^ 2 := by
  let νΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let g := fun j : Fin d ↦ w1pPartialDerivL j φ_W1p - W1p.value (ψ_H1Vec j)
  have hg_ae (j : Fin d) : (g j : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[νΩ] fun x ↦ ∇ φ x j - ψ x j := by
    filter_upwards [Lp.coeFn_sub (w1pPartialDerivL j φ_W1p) (W1p.value (ψ_H1Vec j)),
      w1pPartialDerivL_ae_of_contDiff_one hΩb hφ hφ_ae j, hψ_ae j] with x hsub hp hv
    rw [hsub, Pi.sub_apply, hp, inner_single_one_right, hv]
  have hsum_ae : (fun x ↦ ∑ j : Fin d, ‖g j x‖ ^ 2) =ᵐ[νΩ] fun x ↦ ‖∇ φ x - ψ x‖ ^ 2 := by
    filter_upwards [ae_all_iff.2 hg_ae] with x hx
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j, PiLp.sub_apply]
  have hint_sum : Integrable (fun x ↦ ∑ j : Fin d, ‖g j x‖ ^ 2) νΩ :=
    integrable_finsetSum Finset.univ fun j _ ↦ (Lp.memLp (g j)).norm.integrable_sq
  refine ⟨hint_sum.congr hsum_ae, ?_⟩
  rw [gradResidual_def, PiLp.norm_sq_eq_of_L2]
  have hterm (j : Fin d) : ‖(w1pGradPiLp φ_W1p - sobolevH1VecValueL ψ_H1Vec) j‖ ^ 2 =
      ∫ x, ‖g j x‖ ^ 2 ∂νΩ := by
    rw [PiLp.sub_apply, w1pGradPiLp_apply, sobolevH1VecValueL_apply]
    exact (Lp.integral_norm_sq_eq_norm_sq (g j)).symm
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ (Lp.memLp (g j)).norm.integrable_sq]
  exact (integral_congr_ae hsum_ae).symm

/-- **Interior Neumann integral bridge**: for $C^1(\mathbb{R}^d)$ networks
$(\phi, \boldsymbol{\psi})$ lifted to `φ_W1p` and `ψ_H1Vec` on a bounded open set $\Omega$,
integrating `neumannIntLossDensity` over $\Omega$ equals
$R_g(\phi, \boldsymbol{\psi})^2 + \lambda_1 R^N_e(\phi, \boldsymbol{\psi})^2$. -/
theorem integral_neumannIntLossDensity_eq
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f)
    (lam₁ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) {φ_W1p : W1p volume Ω 2}
    (hφ_ae : (W1p.value φ_W1p : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ) {ψ_H1Vec : SobolevH1Vec Ω}
    (hψ_ae : ∀ j : Fin d, (W1p.value (ψ_H1Vec j) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ψ x j) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), neumannIntLossDensity f lam₁ φ ψ x) =
      gradResidual φ_W1p ψ_H1Vec ^ 2 + lam₁ * neumannEqResidual fLp φ_W1p ψ_H1Vec ^ 2 := by
  let X := EuclideanSpace ℝ (Fin d)
  obtain ⟨hint_g, hgrad⟩ := integral_grad_diff_sq_eq hΩb hφ hφ_ae hψ_ae
  let rLp := -sobolevDivL ψ_H1Vec + W1p.value φ_W1p - fLp
  have hr_ae : (fun x ↦ ‖rLp x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set X)]
      fun x ↦ (-pointwiseDiv ψ x + φ x - f x) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (-sobolevDivL ψ_H1Vec + W1p.value φ_W1p) fLp,
      Lp.coeFn_add (-sobolevDivL ψ_H1Vec) (W1p.value φ_W1p), Lp.coeFn_neg (sobolevDivL ψ_H1Vec),
      sobolevDivL_ae_eq_pointwiseDiv hΩb hψ hψ_ae, hφ_ae, hf_ae]
      with x hsub hadd hneg hdiv hφx hfx
    dsimp only [rLp]
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hneg, Pi.neg_apply, hdiv, hφx, hfx,
      Real.norm_eq_abs, sq_abs]
  have hint_e : IntegrableOn (fun x ↦ (-pointwiseDiv ψ x + φ x - f x) ^ 2) (Ω : Set X) volume :=
    ((Lp.memLp rLp).norm.integrable_sq).congr hr_ae
  have heq_int : (∫ x in (Ω : Set X), (-pointwiseDiv ψ x + φ x - f x) ^ 2) =
      neumannEqResidual fLp φ_W1p ψ_H1Vec ^ 2 :=
    (integral_congr_ae hr_ae.symm).trans (Lp.integral_norm_sq_eq_norm_sq rLp)
  simp only [neumannIntLossDensity_def]
  rw [integral_add hint_g (hint_e.const_mul lam₁), integral_const_mul, hgrad, heq_int]

/-- **Boundary Neumann integral bridge**: for a $C^1(\mathbb{R}^d; \mathbb{R}^d)$ network
$\boldsymbol{\psi}$ lifted to `ψ_H1Vec` on a bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^d$ ($0 < d$), integrating `neumannBdryLossDensity` against
`euclideanSurfaceMeasure Ω` equals $\lambda_2 R^N_b(\boldsymbol{\psi})^2$. -/
theorem integral_neumannBdryLossDensity_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₁)
    (lam₂ : ℝ) {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) {ψ_H1Vec : SobolevH1Vec Ω}
    (hψ_ae : ∀ j : Fin d, (W1p.value (ψ_H1Vec j) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ψ x j) :
    (∫ y, neumannBdryLossDensity
        (outerNormalBorel volume (⊤ : Opens _) (Ω : Set (EuclideanSpace ℝ (Fin d)))) g₁ lam₂ ψ y
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      lam₂ * neumannBdryResidual hd hΩ g₁Lp ψ_H1Vec ^ 2 := by
  let X := EuclideanSpace ℝ (Fin d)
  let ν := outerNormalBorel volume (⊤ : Opens X) (Ω : Set X)
  have hψ_cont : Continuous ψ := by
    have hψ_eq : ψ = fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦ ψ x j) := funext fun x ↦ by ext j; rfl
    rw [hψ_eq]; exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (hψ j).continuous)
  have hval_ae : (HDiv.value (HDiv.ofSobolevH1VecL ψ_H1Vec) : X → X)
      =ᵐ[volume.restrict (Ω : Set X)] ψ := by
    filter_upwards [HDiv.value_ofSobolevH1VecL_ae ψ_H1Vec, ae_all_iff.2 hψ_ae] with x hx1 hx2
    ext j; rw [hx1 j, sobolevH1VecValueL_apply, hx2 j]
  let bLp := HDiv.normalFrontierTraceL hd hΩ ψ_H1Vec - g₁Lp
  have hb_ae : (fun y ↦ ‖bLp y‖ ^ 2) =ᵐ[euclideanSurfaceMeasure (Ω : Set X)]
      fun y ↦ (⟪ψ y, ν y⟫_ℝ - g₁ y) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (HDiv.normalFrontierTraceL hd hΩ ψ_H1Vec) g₁Lp,
      HDiv.normalFrontierTraceL_ae_eq_of_continuousOn hd hΩ hψ_cont.continuousOn hval_ae,
      hg₁_ae] with y hsub htr hg
    dsimp only [bLp, ν]; rw [hsub, Pi.sub_apply, htr, hg, Real.norm_eq_abs, sq_abs]
  simp only [neumannBdryLossDensity_def]; rw [integral_const_mul]
  exact congrArg (lam₂ * ·)
    ((integral_congr_ae hb_ae.symm).trans (Lp.integral_norm_sq_eq_norm_sq bLp))

/-- **Interior Dirichlet integral bridge**: for $C^1(\mathbb{R}^d)$ networks
$(\phi, \boldsymbol{\psi})$ lifted to `φ_W1p` and `ψ_H1Vec` on a bounded open set $\Omega$,
integrating `dirichletIntLossDensity` over $\Omega$ equals
$R_g(\phi, \boldsymbol{\psi})^2 + \lambda_1 R^D_e(\boldsymbol{\psi})^2$. -/
theorem integral_dirichletIntLossDensity_eq
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f)
    (lam₁ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) {φ_W1p : W1p volume Ω 2}
    (hφ_ae : (W1p.value φ_W1p : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ) {ψ_H1Vec : SobolevH1Vec Ω}
    (hψ_ae : ∀ j : Fin d, (W1p.value (ψ_H1Vec j) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ψ x j) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), dirichletIntLossDensity f lam₁ φ ψ x) =
      gradResidual φ_W1p ψ_H1Vec ^ 2 + lam₁ * dirichletEqResidual fLp ψ_H1Vec ^ 2 := by
  let X := EuclideanSpace ℝ (Fin d)
  obtain ⟨hint_g, hgrad⟩ := integral_grad_diff_sq_eq hΩb hφ hφ_ae hψ_ae
  let rLp := -sobolevDivL ψ_H1Vec - fLp
  have hr_ae : (fun x ↦ ‖rLp x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set X)]
      fun x ↦ (-pointwiseDiv ψ x - f x) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (-sobolevDivL ψ_H1Vec) fLp, Lp.coeFn_neg (sobolevDivL ψ_H1Vec),
      sobolevDivL_ae_eq_pointwiseDiv hΩb hψ hψ_ae, hf_ae] with x hsub hneg hdiv hfx
    dsimp only [rLp]; rw [hsub, Pi.sub_apply, hneg, Pi.neg_apply, hdiv, hfx, Real.norm_eq_abs,
      sq_abs]
  have hint_e : IntegrableOn (fun x ↦ (-pointwiseDiv ψ x - f x) ^ 2) (Ω : Set X) volume :=
    ((Lp.memLp rLp).norm.integrable_sq).congr hr_ae
  have heq_int : (∫ x in (Ω : Set X), (-pointwiseDiv ψ x - f x) ^ 2) =
      dirichletEqResidual fLp ψ_H1Vec ^ 2 :=
    (integral_congr_ae hr_ae.symm).trans (Lp.integral_norm_sq_eq_norm_sq rLp)
  simp only [dirichletIntLossDensity_def]
  rw [integral_add hint_g (hint_e.const_mul lam₁), integral_const_mul, hgrad, heq_int]

/-- **Boundary Dirichlet integral bridge**: for a $C^1(\mathbb{R}^d)$ network $\phi$ lifted to
`φ_W1p` on a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($0 < d$), integrating
`dirichletBdryLossDensity` against `euclideanSurfaceMeasure Ω` equals $\lambda_2 R^D_b(\phi)^2$. -/
theorem integral_dirichletBdryLossDensity_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] g₂)
    (lam₂ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {φ_W1p : W1p volume Ω 2}
    (hφ_ae : (W1p.value φ_W1p : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ) :
    (∫ y, dirichletBdryLossDensity g₂ lam₂ φ y
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      lam₂ * dirichletBdryResidual hd hΩ g₂Lp φ_W1p ^ 2 := by
  let bLp := frontierTraceEuclidL hd hΩ φ_W1p - g₂Lp
  have hb_ae : (fun y ↦ ‖bLp y‖ ^ 2)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ (φ y - g₂ y) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (frontierTraceEuclidL hd hΩ φ_W1p) g₂Lp,
      frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hφ.continuous.continuousOn hφ_ae,
      hg₂_ae] with y hsub htr hg
    dsimp only [bLp]; rw [hsub, Pi.sub_apply, htr, hg, Real.norm_eq_abs, sq_abs]
  simp only [dirichletBdryLossDensity_def]; rw [integral_const_mul]
  exact congrArg (lam₂ * ·)
    ((integral_congr_ae hb_ae.symm).trans (Lp.integral_norm_sq_eq_norm_sq bLp))

/-- **Non-vacuity check on the planar unit disk $B(0, 1) \subset \mathbb{R}^2$**: exhibits both a
non-constant quartic radial Neumann classical solution $u_N(x) = (\|x\|^2 - 1)^2$ ($g_1 = 0$) and
a non-constant inhomogeneous Dirichlet classical solution $u_D(x) = \frac{1}{2}\|x\|^2$
($f = -2$, $g_2 = 1/2$), with strictly positive $H^1$ norms and identically vanishing expected
mixed residual losses. -/
theorem witness_unitDisk_neumann_and_dirichlet :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one
        zero_lt_one 0).isBoundedLipschitzDomain
    let uN : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) ^ 2
    let uD : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ∃ (hN : IsNeumannClassicalSol Ω (fun x ↦ -Δ uN x + uN x) 0 uN)
      (hD : IsDirichletClassicalSol Ω (fun _ ↦ -2) (fun _ ↦ 1 / 2) uD),
      0 < ‖hN.c2.toW1p isBounded_ball‖ ∧ 0 < ‖hD.c2.toW1p isBounded_ball‖ ∧
      expectedLossNeumann (by omega) hΩ (hN.memLp_rhs.toLp _) (hN.memLp_bdry.toLp _) 1 1
        (hN.c2.toW1p isBounded_ball) (hN.c2.gradToSobolevH1Vec isBounded_ball) = 0 ∧
      expectedLossDirichlet (by omega) hΩ (hD.memLp_rhs.toLp _) (hD.memLp_bdry.toLp _) 1 1
        (hD.c2.toW1p isBounded_ball) (hD.c2.gradToSobolevH1Vec isBounded_ball) = 0 := by
  intro Ω hΩ uN uD
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hnorm_sq_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) =
      (fun z ↦ p0 z ^ 2) + fun z ↦ p1 z ^ 2 := funext fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p0, p1, Real.norm_eq_abs, sq_abs]
  have hfd_nsq (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
        ((p0 x + p0 x) • p0 + (p1 x + p1 x) • p1) x := by
    rw [hnorm_sq_eq]
    simpa [two_smul] using (p0.hasFDerivAt.pow 2 (x := x)).add (p1.hasFDerivAt.pow 2 (x := x))
  have hnorm_sq_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have huN_cd2 : ContDiff ℝ (2 : ℕ∞) uN :=
    (((hnorm_sq_cd.sub contDiff_const).pow 2).of_le (WithTop.coe_le_coe.mpr le_top))
  have huD_cd2 : ContDiff ℝ (2 : ℕ∞) uD :=
    (contDiff_const.mul hnorm_sq_cd).of_le (WithTop.coe_le_coe.mpr le_top)
  have hgrad_uN (x : EuclideanSpace ℝ (Fin 2)) : ∇ uN x = (4 * (‖x‖ ^ 2 - 1)) • x := by
    have hfd : HasFDerivAt uN
        ((2 * (‖x‖ ^ 2 - 1)) • ((p0 x + p0 x) • p0 + (p1 x + p1 x) • p1)) x := by
      simpa [uN] using ((hfd_nsq x).sub_const (1 : ℝ)).pow 2
    ext j; rw [← inner_single_one_right (∇ uN x) j, inner_gradient_left, hfd.fderiv]
    fin_cases j <;> simp [p0, p1, PiLp.smul_apply] <;> ring
  have hfr_ball : frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := frontier_ball 0 one_ne_zero
  have hfr_ae : ∀ᵐ y ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖y‖ = 1 := by
    rw [euclideanSurfaceMeasure_def]
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    rwa [hfr_ball, mem_sphere_zero_iff_norm] at hy
  have hN : IsNeumannClassicalSol Ω (fun x ↦ -Δ uN x + uN x) 0 uN :=
    IsNeumannClassicalSol.of_pde (by omega) hΩ (.of_contDiff Ω huN_cd2) (fun _ _ ↦ rfl) <| by
      filter_upwards [hfr_ae] with y hy
      rw [hgrad_uN y, hy, one_pow, sub_self, mul_zero, zero_smul, inner_zero_left, Pi.zero_apply]
  have hgrad_uD : ∇ uD = id := funext fun x ↦ by
    have hfd : HasFDerivAt uD ((1 / 2 : ℝ) • ((p0 x + p0 x) • p0 + (p1 x + p1 x) • p1)) x :=
      (hfd_nsq x).const_mul (1 / 2 : ℝ)
    ext j; rw [← inner_single_one_right (∇ uD x) j, inner_gradient_left, hfd.fderiv]
    fin_cases j <;> simp [p0, p1] <;> ring
  have hlap_uD (x : EuclideanSpace ℝ (Fin 2)) : Δ uD x = 2 := by
    rw [← pointwiseDiv_gradient_eq_laplacian huD_cd2 x, hgrad_uD, pointwiseDiv_def,
      Fin.sum_univ_two]
    have hg0 : ⟪∇ (p0 : EuclideanSpace ℝ (Fin 2) → ℝ) x,
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
      rw [inner_gradient_left, p0.fderiv]; simp [p0]
    have hg1 : ⟪∇ (p1 : EuclideanSpace ℝ (Fin 2) → ℝ) x,
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
      rw [inner_gradient_left, p1.fderiv]; simp [p1]
    exact (congrArg₂ (· + ·) hg0 hg1).trans (by norm_num)
  have hD : IsDirichletClassicalSol Ω (fun _ ↦ -2) (fun _ ↦ 1 / 2) uD :=
    IsDirichletClassicalSol.of_pde (by omega) hΩ (.of_contDiff Ω huD_cd2)
      (fun x _ ↦ by rw [hlap_uD x])
      (fun y hy ↦ by rw [hfr_ball, mem_sphere_zero_iff_norm] at hy; dsimp only [uD]; rw [hy]; ring)
  have w1p_pos {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) {w : W1p volume Ω 2}
      (hw : (W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (ball 0 1)] f)
      {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (hfx₀ : f x₀ ≠ 0) : 0 < ‖w‖ := by
    have hv_ne : W1p.value w ≠ 0 := fun hv0 ↦ by
      have hae0 : f =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] 0 :=
        hw.symm.trans (hv0 ▸ Lp.coeFn_zero ℝ 2 _)
      have hopen : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | f x ≠ 0}) :=
        isOpen_ball.inter (isOpen_ne_fun hf continuous_const)
      have hnull : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | f x ≠ 0}) = 0 := by
        rw [inter_comm, ← Measure.restrict_apply (isOpen_ne_fun hf continuous_const).measurableSet]
        exact ae_iff.mp hae0
      exact (hopen.measure_pos volume ⟨x₀, hx₀, hfx₀⟩).ne' hnull
    exact lt_of_lt_of_le (norm_pos_iff.mpr hv_ne) (W1p.norm_value_le w)
  let q₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hq0_sq : ‖q₀‖ ^ 2 = 1 / 4 := by
    have h := congrFun hnorm_sq_eq q₀; dsimp only [Pi.add_apply] at h
    rw [h]; simp [q₀, p0, p1]; norm_num
  exact ⟨hN, hD,
    w1p_pos huN_cd2.continuous (hN.c2.value_toW1p_ae isBounded_ball)
      (mem_ball_self zero_lt_one) (by simp [uN]),
    w1p_pos huD_cd2.continuous (hD.c2.value_toW1p_ae isBounded_ball)
      (by rw [mem_ball_zero_iff]; nlinarith [norm_nonneg q₀])
      (by dsimp only [uD]; rw [hq0_sq]; norm_num),
    (hN.expectedLossNeumann_eq_zero (by omega) hΩ isBounded_ball
      hN.memLp_rhs.coeFn_toLp hN.memLp_bdry.coeFn_toLp 1 1).2.2,
    (hD.expectedLossDirichlet_eq_zero (by omega) hΩ isBounded_ball
      hD.memLp_rhs.coeFn_toLp hD.memLp_bdry.coeFn_toLp 1 1).2.2⟩

end PointwiseLossesAndIntegralBridge

end Papers.arxiv_2206_07474
