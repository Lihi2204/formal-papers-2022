module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiming Huang, Weijun Lu, Fuhong Su, "The
   extended quasi-Einstein manifolds with generalised Ricci solitons", arXiv:2209.11921,
   https://arxiv.org/abs/2209.11921. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11921.Properties

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.InnerProductSpace.KulkarniNomizu
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

/-!
# Generalised Ricci Solitons and Riemann Solitons on Extended Quasi-Einstein Manifolds

This module formalizes Section 3 of Zhiming Huang, Weijun Lu, and Fuhong Su, *"The extended
quasi-Einstein manifolds with generalised Ricci solitons"* (`arXiv:2209.11921`):

1. **Section 3.1 (Generalised Ricci solitons)**:
   - `ExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_U_of_isGeneralisedRicciSoliton`
     (Proposition 1): if $(g, U)$ is a generalised Ricci soliton, the integral curves of $U$ are
     geodesics.
   - `ExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_V_iff_of_isGeneralisedRicciSoliton`
     (Proposition 2): when $c_2 \ne 0$, the integral curves of $V$ are geodesics if and only if
     $c \equiv 0$ (quasi-Einstein case); hence on a genuine $E^n_{\mathrm{EQ}}$ ($c \ne 0$) they
     are never geodesics
     (`ExtendedQuasiEinstein.not_hasGeodesicIntegralCurves_V_of_isGeneralisedRicciSoliton`).
   - `ExtendedQuasiEinsteinForm.divergence_V_eq_of_isGeneralisedRicciSoliton` (repaired
     Proposition 3): proves the corrected divergence formula
     $\mathrm{div}\,V = (n - 1) c_1 + b c_2 = (n - 1) c_1 + (r - n a) c_2$ rather than the
     paper's misstated $n (2 r - a) c_2$.
   - `quasiEinstein_or_steady_of_generalisedRicciSoliton_of_isPhiRicci`
     (repaired Theorem): dropping the incompatible unit-norm requirement on $V$, if $(g, V)$ is
     a generalised Ricci soliton and $V$ is a $V(\mathrm{Ric})$-field in dimension $n \ge 2$, then
     either $\mu \ne c_2$ and $(M, g)$ is quasi-Einstein or $c_1 = \lambda = 0$ and $\mu = c_2$
     (yielding a steady Ricci soliton when $c_2 \ne 0$); moreover
     `ExtendedQuasiEinstein.not_isPhiRicciField_V` shows that unit $V$ forces $\mu = 0$ when
     $c \ne 0$, rendering the unit-$V$ $c \ne 0$ case vacuous.
2. **Section 3.2 (Riemann solitons)**:
   - `trace_isRiemannSoliton_eq`: contracted Riemann soliton equation (3.20).
   - `ExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_V_iff_of_isRiemannSoliton`
     (Proposition 1): integral curves of $V$ are geodesics if and only if $c \equiv 0$.
   - `ExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_U_of_isRiemannSoliton`
     (Proposition 2): integral curves of $U$ are geodesics.
   - `mu_eq_neg_inv_finrank_sub_two_or_isEinsteinAt_of_isRiemannSoliton_of_isPhiRicci`,
     `ExtendedQuasiEinsteinForm.mu_eq_neg_inv_finrank_sub_two_of_isRiemannSoliton_of_isPhiRicci`,
     and `ExtendedQuasiEinsteinForm.mu_eq_neg_inv_finrank_sub_two_of_contractedRiemannSoliton`
     (repaired Proposition 3): non-vacuous unit-norm-free characterizations yielding the corrected
     constant $\mu = -1 / (n - 2)$ (rather than $-1 / (1 - 2n)$), together with
     `ExtendedQuasiEinstein.not_isRiemannSoliton_and_isPhiRicciField_V` showing that no nonempty
     extended quasi-Einstein manifold can simultaneously satisfy both hypotheses for the unit
     generator $h.V$.

## Main declarations

- `ExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_U_of_isGeneralisedRicciSoliton`,
  `ExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_V_iff_of_isGeneralisedRicciSoliton`,
  `ExtendedQuasiEinsteinForm.divergence_V_eq_of_isGeneralisedRicciSoliton`,
  `quasiEinstein_or_steady_of_generalisedRicciSoliton_of_isPhiRicci`:
  Section 3.1 theorems and discrepancy repairs.
- `trace_isRiemannSoliton_eq`,
  `ExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_V_iff_of_isRiemannSoliton`,
  `ExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_U_of_isRiemannSoliton`,
  `mu_eq_neg_inv_finrank_sub_two_or_isEinsteinAt_of_isRiemannSoliton_of_isPhiRicci`,
  `ExtendedQuasiEinsteinForm.mu_eq_neg_inv_finrank_sub_two_of_isRiemannSoliton_of_isPhiRicci`,
  `ExtendedQuasiEinsteinForm.mu_eq_neg_inv_finrank_sub_two_of_contractedRiemannSoliton`:
  Section 3.2 theorems and discrepancy repairs.
- `ExtendedQuasiEinstein.not_isPhiRicciField_V`,
  `ExtendedQuasiEinstein.not_isRiemannSoliton_and_isPhiRicciField_V`:
  vacuity proofs for unit $V(\mathrm{Ric})$-fields when $c \ne 0$.

## Source correspondence

- `main.tex`:
  - Section 3.1, Proposition 1 (equations (3.4)–(3.7)):
    `hasGeodesicIntegralCurves_U_of_isGeneralisedRicciSoliton`.
  - Section 3.1, Proposition 2 (equations (3.8)–(3.12)):
    `hasGeodesicIntegralCurves_V_iff_of_isGeneralisedRicciSoliton`.
  - Section 3.1, Proposition 3 (equation (3.13) repaired):
    `divergence_V_eq_of_isGeneralisedRicciSoliton`,
    `divergence_V_eq_scalarCurvature_of_isGeneralisedRicciSoliton`.
  - Section 3.1, Theorem (equations (3.14)–(3.18) repaired):
    `quasiEinstein_or_steady_of_generalisedRicciSoliton_of_isPhiRicci`,
    `isRicciSoliton_neg_inv_of_generalisedRicciSoliton_of_isPhiRicci`,
    `ExtendedQuasiEinstein.not_isPhiRicciField_V`.
  - Section 3.2, Proposition 1 (equations (3.19)–(3.23)):
    `trace_isRiemannSoliton_eq`, `hasGeodesicIntegralCurves_V_iff_of_isRiemannSoliton`.
  - Section 3.2, Proposition 2 (equations (3.24)–(3.26)):
    `hasGeodesicIntegralCurves_U_of_isRiemannSoliton`.
  - Section 3.2, Proposition 3 (equations (3.27)–(3.28) repaired):
    `mu_eq_neg_inv_finrank_sub_two_or_isEinsteinAt_of_isRiemannSoliton_of_isPhiRicci`,
    `mu_eq_neg_inv_finrank_sub_two_of_isRiemannSoliton_of_isPhiRicci`,
    `mu_eq_neg_inv_finrank_sub_two_of_contractedRiemannSoliton`,
    `ExtendedQuasiEinstein.not_isRiemannSoliton_and_isPhiRicciField_V`.
- `README.md#formalization-notes`: documents the discrepancies repaired in Section 3.1
  Proposition 3, Section 3.1 Theorem, and Section 3.2 Proposition 3.
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold Module TauCeti.Manifold
open LinearMap (BilinForm)
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2209_11921

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem lieDerivMetric_self_self_eq_zero_of_norm_eq_one
    {ξ : Π x : M, TangentSpace I x} (hξ : CMDiff ∞ (T% ξ))
    (hnorm : ∀ x : M, inner ℝ (ξ x) (ξ x) = 1) (x : M) :
    lieDerivMetric I ξ x (ξ x) (ξ x) = 0 := by
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hξd : MDiffAt (T% ξ) x := (hξ x).mdifferentiableAt (by simp)
  have hconst : (fun y ↦ inner ℝ (ξ y) (ξ y)) = fun _ ↦ (1 : ℝ) := funext hnorm
  have hd := hcov.mvfderiv_inner_eq (FiberBundle.extend E (ξ x)) hξd hξd (x := x)
  dsimp only at hd
  rw [hconst, mvfderiv_const, _root_.zero_apply, FiberBundle.extend_apply_self,
    ← lieDerivMetric_apply] at hd
  exact hd.symm

private theorem inner_covariantDerivative_self_eq_lieDerivMetric_of_norm_eq_one
    {ξ : Π x : M, TangentSpace I x} (hξ : CMDiff ∞ (T% ξ))
    (hnorm : ∀ x : M, inner ℝ (ξ x) (ξ x) = 1) (x : M) (v : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M) ξ x (ξ x)) v = lieDerivMetric I ξ x (ξ x) v := by
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hξd : MDiffAt (T% ξ) x := (hξ x).mdifferentiableAt (by simp)
  have hconst : (fun y ↦ inner ℝ (ξ y) (ξ y)) = fun _ ↦ (1 : ℝ) := funext hnorm
  have hd := hcov.mvfderiv_inner_eq (FiberBundle.extend E v) hξd hξd (x := x)
  dsimp only at hd
  rw [hconst, mvfderiv_const, _root_.zero_apply, FiberBundle.extend_apply_self,
    real_inner_comm (ξ x) ((leviCivitaConnection I M) ξ x v)] at hd
  have hperp : inner ℝ (ξ x) ((leviCivitaConnection I M) ξ x v) = 0 := by linarith
  rw [lieDerivMetric_apply, hperp, add_zero]

private theorem inner_lieDerivMetric_smul_const (c : ℝ)
    {ξ : Π x : M, TangentSpace I x} (hξ : CMDiff ∞ (T% ξ))
    (x : M) (u v : TangentSpace I x) :
    lieDerivMetric I (fun y ↦ c • ξ y) x u v = c * lieDerivMetric I ξ x u v := by
  set cov := leviCivitaConnection I M
  have hξd : MDiffAt (T% ξ) x := (hξ x).mdifferentiableAt (by simp)
  have hsmul : cov (fun y ↦ c • ξ y) x = c • cov ξ x := by
    have hpi : (fun y ↦ c • ξ y) = (fun _ : M ↦ c) • ξ := rfl
    rw [hpi, cov.isCovariantDerivativeOnUniv.leibniz hξd mdifferentiableAt_const, mvfderiv_const]
    ext w
    simp
  rw [lieDerivMetric_apply, lieDerivMetric_apply, hsmul, smul_apply, smul_apply,
    real_inner_smul_left, real_inner_smul_right]
  ring

end Helpers

section Section3_1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

namespace ExtendedQuasiEinsteinForm

/-- **Equation (3.6)**: if $(g, U)$ is a generalised Ricci soliton with constants
$(c_1, c_2, \lambda)$, then $\lambda = c_1 - c_2 (a(x) + b(x))$ at every point $x \in M$. -/
theorem generalisedRicciSoliton_U_lam_eq
    (h : ExtendedQuasiEinsteinForm I M) {c₁ c₂ lam : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M h.U c₁ c₂ lam) (x : M) :
    lam = c₁ - c₂ * (h.a x + h.b x) := by
  have h1 := hsol.2.2 x (h.U x) (h.U x)
  have hL : lieDerivMetric I h.U x (h.U x) (h.U x) = 0 :=
    lieDerivMetric_self_self_eq_zero_of_norm_eq_one h.smooth_U h.inner_U_U x
  rw [hL, h.inner_U_U, h.ricci_U_U] at h1
  linarith

/-- Pointwise geodesic equation $\nabla_U U = 0$ for a generalised Ricci soliton $(g, U)$
(Section 3.1, Proposition 1). -/
theorem covariantDerivative_U_self_eq_zero_of_isGeneralisedRicciSoliton
    (h : ExtendedQuasiEinsteinForm I M) {c₁ c₂ lam : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M h.U c₁ c₂ lam) (x : M) :
    (leviCivitaConnection I M) h.U x (h.U x) = 0 := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_zero_left, inner_covariantDerivative_self_eq_lieDerivMetric_of_norm_eq_one
    h.smooth_U h.inner_U_U x z]
  have h1 := hsol.2.2 x (h.U x) z
  rw [h.inner_U_U,
    IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
      (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x (h.U x) z,
    h.ricci_apply_U, h.A_apply, real_inner_comm (h.U x) z,
    h.generalisedRicciSoliton_U_lam_eq hsol x] at h1
  linarith

/-- **Section 3.1, Proposition 1**: if $(M, g)$ admits an extended quasi-Einstein decomposition and
a generalised Ricci soliton $(g, U)$, then the integral curves of $U$ are geodesics. -/
theorem hasGeodesicIntegralCurves_U_of_isGeneralisedRicciSoliton
    [BoundarylessManifold I M] (h : ExtendedQuasiEinsteinForm I M) {c₁ c₂ lam : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M h.U c₁ c₂ lam) :
    HasGeodesicIntegralCurves I M h.U :=
  (hasGeodesicIntegralCurves_iff_covariantDerivative_self_eq_zero h.smooth_U).mpr
    (h.covariantDerivative_U_self_eq_zero_of_isGeneralisedRicciSoliton hsol)

/-- **Equation (3.10)**: if $(g, V)$ is a generalised Ricci soliton with constants
$(c_1, c_2, \lambda)$, then $\lambda = c_1 - a(x) c_2$ at every point $x \in M$. -/
theorem generalisedRicciSoliton_V_lam_eq
    (h : ExtendedQuasiEinsteinForm I M) {c₁ c₂ lam : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M h.V c₁ c₂ lam) (x : M) :
    lam = c₁ - h.a x * c₂ := by
  have h1 := hsol.2.2 x (h.V x) (h.V x)
  have hL : lieDerivMetric I h.V x (h.V x) (h.V x) = 0 :=
    lieDerivMetric_self_self_eq_zero_of_norm_eq_one h.smooth_V h.inner_V_V x
  rw [hL, h.inner_V_V, h.ricci_V_V] at h1
  linarith

/-- **Equation (3.11)**: for a generalised Ricci soliton $(g, V)$ on an extended quasi-Einstein
decomposition, $g(\nabla_V V, z) = 2 c(x) c_2 D_x(z)$. -/
theorem inner_covariantDerivative_V_self_eq_of_isGeneralisedRicciSoliton
    (h : ExtendedQuasiEinsteinForm I M) {c₁ c₂ lam : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M h.V c₁ c₂ lam) (x : M) (z : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M) h.V x (h.V x)) z = 2 * h.c x * c₂ * h.D x z := by
  rw [inner_covariantDerivative_self_eq_lieDerivMetric_of_norm_eq_one h.smooth_V h.inner_V_V x z]
  have h1 := hsol.2.2 x (h.V x) z
  rw [h.inner_V_V,
    IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
      (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x (h.V x) z,
    h.ricci_apply_V, h.B_apply, real_inner_comm (h.V x) z,
    h.generalisedRicciSoliton_V_lam_eq hsol x] at h1
  linarith

/-- **Section 3.1, Proposition 2**: for a generalised Ricci soliton $(g, V)$ with $c_2 \ne 0$, the
integral curves of $V$ are geodesics if and only if $c \equiv 0$ (the quasi-Einstein case). -/
theorem hasGeodesicIntegralCurves_V_iff_of_isGeneralisedRicciSoliton
    [BoundarylessManifold I M] (h : ExtendedQuasiEinsteinForm I M) {c₁ c₂ lam : ℝ}
    (hc₂ : c₂ ≠ 0) (hsol : IsGeneralisedRicciSoliton I M h.V c₁ c₂ lam) :
    HasGeodesicIntegralCurves I M h.V ↔ ∀ x : M, h.c x = 0 := by
  rw [hasGeodesicIntegralCurves_iff_covariantDerivative_self_eq_zero h.smooth_V]
  refine ⟨fun hVV x ↦ ?_, fun hc x ↦ ?_⟩
  · have hT := h.inner_covariantDerivative_V_self_eq_of_isGeneralisedRicciSoliton hsol x (h.T x)
    rw [hVV x, inner_zero_left, h.D_T, mul_one] at hT
    have h2c : (2 * c₂) * h.c x = 0 := by linarith
    exact (mul_eq_zero.mp h2c).resolve_left (mul_ne_zero two_ne_zero hc₂)
  · refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_zero_left,
      h.inner_covariantDerivative_V_self_eq_of_isGeneralisedRicciSoliton hsol x z, hc x]
    ring

/-- Trace identity for a generalised Ricci soliton $(g, V)$ with $\|V\| = 1$:
$n \lambda = \mathrm{div}\,V + c_1 - c_2 r$ (repairing the paper's misstated (3.13)). -/
theorem finrank_mul_lam_eq_of_isGeneralisedRicciSoliton
    (h : ExtendedQuasiEinsteinForm I M) {c₁ c₂ lam : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M h.V c₁ c₂ lam) (x : M) :
    (Module.finrank ℝ E : ℝ) * lam =
      divergence I h.V x + c₁ - c₂ * (leviCivitaConnection I M).scalarCurvature x := by
  let bOnb := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i, (lieDerivMetric I h.V x (bOnb i) (bOnb i) +
      2 * c₁ * (inner ℝ (h.V x) (bOnb i) * inner ℝ (h.V x) (bOnb i))) =
      ∑ i, (2 * c₂ * (leviCivitaConnection I M).ricciTensor x (bOnb i) (bOnb i) +
        2 * lam * inner ℝ (bOnb i) (bOnb i)) :=
    Finset.sum_congr rfl fun i _ ↦ hsol.2.2 x (bOnb i) (bOnb i)
  have hnorm : ∑ i, inner ℝ (h.V x) (bOnb i) * inner ℝ (h.V x) (bOnb i) = 1 := by
    calc
      ∑ i, inner ℝ (h.V x) (bOnb i) * inner ℝ (h.V x) (bOnb i)
          = ∑ i, inner ℝ (bOnb i) (h.V x) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, sq]
      _ = 1 := (bOnb.sum_sq_inner_right (h.V x)).trans
          (by rw [← real_inner_self_eq_norm_sq, h.inner_V_V])
  have hmet : ∑ i, inner ℝ (bOnb i) (bOnb i) = (Module.finrank ℝ E : ℝ) := by
    simp only [bOnb.inner_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, TauCeti.finrank_tangentSpace]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_lieDerivMetric_eq_two_mul_divergence h.V x bOnb, hnorm,
    ← (leviCivitaConnection I M).scalarCurvature_eq_sum x bOnb, hmet] at hsum
  linarith

/-- **Repaired Section 3.1, Proposition 3**: in an extended quasi-Einstein decomposition admitting a
generalised Ricci soliton $(g, V)$, $\mathrm{div}\,V(x) = (n - 1) c_1 + b(x) c_2$. -/
theorem divergence_V_eq_of_isGeneralisedRicciSoliton
    (h : ExtendedQuasiEinsteinForm I M) {c₁ c₂ lam : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M h.V c₁ c₂ lam) (x : M) :
    divergence I h.V x = ((Module.finrank ℝ E : ℝ) - 1) * c₁ + h.b x * c₂ := by
  have htr := h.finrank_mul_lam_eq_of_isGeneralisedRicciSoliton hsol x
  have hlam := h.generalisedRicciSoliton_V_lam_eq hsol x
  have hr := h.scalarCurvature_eq x
  rw [TauCeti.finrank_tangentSpace] at hr
  rw [hlam, hr] at htr
  linarith

/-- Scalar-curvature form of **repaired Section 3.1, Proposition 3**:
$\mathrm{div}\,V(x) = (n - 1) c_1 + (r(x) - n a(x)) c_2$. -/
theorem divergence_V_eq_scalarCurvature_of_isGeneralisedRicciSoliton
    (h : ExtendedQuasiEinsteinForm I M) {c₁ c₂ lam : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M h.V c₁ c₂ lam) (x : M) :
    divergence I h.V x =
      ((Module.finrank ℝ E : ℝ) - 1) * c₁ +
        ((leviCivitaConnection I M).scalarCurvature x -
          (Module.finrank ℝ E : ℝ) * h.a x) * c₂ := by
  have hr := h.scalarCurvature_eq x
  rw [TauCeti.finrank_tangentSpace] at hr
  rw [h.divergence_V_eq_of_isGeneralisedRicciSoliton hsol x, hr]
  ring

end ExtendedQuasiEinsteinForm

/-- **Repaired Section 3.1, Theorem**: dropping the incompatible unit-norm requirement on $V$, if
$(M, g)$ has dimension $n \ge 2$, $(g, V)$ is a generalised Ricci soliton with constants
$(c_1, c_2, \lambda)$, and $V$ is a $V(\mathrm{Ric})$-vector field with constant $\mu$, then either
$\mu \ne c_2$ and $(M, g)$ is quasi-Einstein with
$\mathrm{Ric} = \frac{\lambda}{\mu - c_2} g - \frac{c_1}{\mu - c_2} V^\flat \otimes V^\flat$,
or $c_1 = \lambda = 0$ and $\mu = c_2$ (yielding a steady Ricci soliton when $c_2 \ne 0$). Compare
`ExtendedQuasiEinstein.not_isPhiRicciField_V` for the vacuity when $V$ is a unit generator with
$c \ne 0$. -/
theorem quasiEinstein_or_steady_of_generalisedRicciSoliton_of_isPhiRicci
    (hdim : 2 ≤ Module.finrank ℝ E) {V : Π x : M, TangentSpace I x} {c₁ c₂ lam μ : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M V c₁ c₂ lam)
    (hphi : IsPhiRicciFieldWith I M V μ) :
    (μ ≠ c₂ ∧ ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        (lam / (μ - c₂)) * inner ℝ u v +
          (-c₁ / (μ - c₂)) * (inner ℝ u (V x) * inner ℝ v (V x))) ∨
    (c₁ = 0 ∧ lam = 0 ∧ μ = c₂) := by
  have hrel : ∀ (x : M) (u v : TangentSpace I x),
      (μ - c₂) * (leviCivitaConnection I M).ricciTensor x u v =
        lam * inner ℝ u v - c₁ * (inner ℝ (V x) u * inner ℝ (V x) v) := by
    intro x u v
    have heq := hsol.2.2 x u v
    have hinn := (isPhiRicciFieldWith_iff_inner V μ).mp hphi
    have hcomm : (leviCivitaConnection I M).ricciTensor x v u =
        (leviCivitaConnection I M).ricciTensor x u v :=
      IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
        (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
        (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x v u
    have hL : lieDerivMetric I V x u v =
        2 * μ * (leviCivitaConnection I M).ricciTensor x u v := by
      rw [lieDerivMetric_apply, hinn.2 x u v,
        real_inner_comm ((leviCivitaConnection I M) V x v) u,
        hinn.2 x v u, hcomm]
      ring
    rw [hL] at heq
    linarith
  by_cases hmu : μ = c₂
  · right
    obtain ⟨x, hx⟩ := hsol.2.1
    have htx : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
      rw [TauCeti.finrank_tangentSpace]
      exact hdim
    have hspan_le : Module.finrank ℝ (Submodule.span ℝ ({V x} : Set (TangentSpace I x))) ≤ 1 :=
      (finrank_span_le_card ({V x} : Set (TangentSpace I x))).trans (by simp)
    have hadd := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({V x} : Set (TangentSpace I x)))
    have horth_pos : 0 < Module.finrank ℝ
        (Submodule.span ℝ ({V x} : Set (TangentSpace I x)))ᗮ := by omega
    obtain ⟨⟨w, hw_mem⟩, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp horth_pos
    have hw0 : w ≠ 0 := by
      intro h0
      exact hw_ne (Subtype.ext h0)
    have horth : inner ℝ (V x) w = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw_mem
    have hww := hrel x w w
    rw [hmu, sub_self, zero_mul, horth, mul_zero, mul_zero, sub_zero] at hww
    have hlam : lam = 0 :=
      (mul_eq_zero.mp hww.symm).resolve_right (inner_self_ne_zero.mpr hw0)
    have hVV := hrel x (V x) (V x)
    rw [hmu, sub_self, zero_mul, hlam, zero_mul, zero_sub] at hVV
    have hV2 : inner ℝ (V x) (V x) * inner ℝ (V x) (V x) ≠ 0 :=
      mul_ne_zero (inner_self_ne_zero.mpr hx) (inner_self_ne_zero.mpr hx)
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hVV.symm)).resolve_right hV2
    exact ⟨hc₁, hlam, hmu⟩
  · left
    refine ⟨hmu, fun x u v ↦ ?_⟩
    have h1 := hrel x u v
    have hsub : μ - c₂ ≠ 0 := sub_ne_zero.mpr hmu
    have hc1 : inner ℝ (V x) u = inner ℝ u (V x) := real_inner_comm _ _
    have hc2 : inner ℝ (V x) v = inner ℝ v (V x) := real_inner_comm _ _
    rw [hc1, hc2] at h1
    field_simp [hsub]
    linarith [h1]

namespace ExtendedQuasiEinsteinForm

/-- When $c_1 = \lambda = 0$ and $\mu = c_2 \ne 0$ in Section 3.1 Theorem, the rescaled field
$(-c_2^{-1}) V$ satisfies the steady Ricci soliton equation (`IsRicciSoliton` with parameter $0$).
-/
theorem isRicciSoliton_neg_inv_of_generalisedRicciSoliton_of_isPhiRicci
    (h : ExtendedQuasiEinsteinForm I M) {c₂ : ℝ} (hc₂ : c₂ ≠ 0)
    (hsol : IsGeneralisedRicciSoliton I M h.V 0 c₂ 0) :
    IsRicciSoliton I (fun x ↦ (-c₂⁻¹) • h.V x) 0 := by
  refine ⟨contMDiff_const.smul_section h.smooth_V, fun x u v ↦ ?_⟩
  rw [inner_lieDerivMetric_smul_const (-c₂⁻¹) h.smooth_V x u v]
  have h1 := hsol.2.2 x u v
  simp only [mul_zero, zero_mul, add_zero] at h1
  rw [h1]
  field_simp [hc₂]
  ring

end ExtendedQuasiEinsteinForm

namespace ExtendedQuasiEinstein

/-- **Section 3.1, Proposition 1** on `ExtendedQuasiEinstein`: if $(M, g)$ is an extended
quasi-Einstein manifold with a generalised Ricci soliton $(g, U)$, then the integral curves of $U$
are geodesics. -/
theorem hasGeodesicIntegralCurves_U_of_isGeneralisedRicciSoliton
    [BoundarylessManifold I M] (h : ExtendedQuasiEinstein I M) {c₁ c₂ lam : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M h.U c₁ c₂ lam) :
    HasGeodesicIntegralCurves I M h.U :=
  h.toExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_U_of_isGeneralisedRicciSoliton hsol

/-- On a nonempty genuine extended quasi-Einstein manifold ($c \ne 0$) with a generalised Ricci
soliton $(g, V)$ and $c_2 \ne 0$, the integral curves of $V$ are never geodesics. -/
theorem not_hasGeodesicIntegralCurves_V_of_isGeneralisedRicciSoliton
    [BoundarylessManifold I M] [Nonempty M] (h : ExtendedQuasiEinstein I M) {c₁ c₂ lam : ℝ}
    (hc₂ : c₂ ≠ 0) (hsol : IsGeneralisedRicciSoliton I M h.V c₁ c₂ lam) :
    ¬ HasGeodesicIntegralCurves I M h.V := by
  rw [h.toExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_V_iff_of_isGeneralisedRicciSoliton
    hc₂ hsol]
  obtain ⟨x⟩ := ‹Nonempty M›
  exact fun hc ↦ h.c_ne_zero x (hc x)

/-- **Repaired Section 3.1, Proposition 3** on `ExtendedQuasiEinstein`:
$\mathrm{div}\,V(x) = (n - 1) c_1 + b(x) c_2$. -/
theorem divergence_V_eq_of_isGeneralisedRicciSoliton
    (h : ExtendedQuasiEinstein I M) {c₁ c₂ lam : ℝ}
    (hsol : IsGeneralisedRicciSoliton I M h.V c₁ c₂ lam) (x : M) :
    divergence I h.V x = ((Module.finrank ℝ E : ℝ) - 1) * c₁ + h.b x * c₂ :=
  h.toExtendedQuasiEinsteinForm.divergence_V_eq_of_isGeneralisedRicciSoliton hsol x

/-- **Unit $V(\mathrm{Ric})$-field incompatibility** (vacuity lemma for Sections 3.1 and 3.2): on a
nonempty extended quasi-Einstein manifold ($c \ne 0$), the unit generator $V$ cannot be a
$V(\mathrm{Ric})$-vector field, because differentiating $g(V, V) = 1$ along $T$ gives
$0 = g(\nabla_T V, V) = \mu\,\mathrm{Ric}(T, V) = \mu c$, forcing $\mu = 0$ and hence
$\nabla V = 0$ (contradicting `not_isParallelField_V`). -/
theorem not_isPhiRicciField_V [Nonempty M]
    (h : ExtendedQuasiEinstein I M) :
    ¬ IsPhiRicciField I M h.V := by
  rintro ⟨μ, hphi⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hVd : MDiffAt (T% h.V) x := (h.smooth_V x).mdifferentiableAt (by simp)
  have hconst : (fun y ↦ inner ℝ (h.V y) (h.V y)) = fun _ ↦ (1 : ℝ) := funext h.inner_V_V
  have hd := hcov.mvfderiv_inner_eq (FiberBundle.extend E (h.T x)) hVd hVd (x := x)
  dsimp only at hd
  rw [hconst, mvfderiv_const, _root_.zero_apply, FiberBundle.extend_apply_self] at hd
  have hinner := (isPhiRicciFieldWith_iff_inner h.V μ).mp hphi
  have hTV := hinner.2 x (h.T x) (h.V x)
  rw [h.toExtendedQuasiEinsteinForm.ricci_T_V x] at hTV
  rw [real_inner_comm ((leviCivitaConnection I M) h.V x (h.T x)) (h.V x), hTV] at hd
  have hmu : μ = 0 := by
    have h2 : (2 * h.c x) * μ = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero (h.c_ne_zero x))
  apply h.not_isParallelField_V
  intro y u
  rw [hphi.2 y u, hmu, zero_smul]

end ExtendedQuasiEinstein

end Section3_1

section Section3_2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Equation (3.20)**: contracting a Riemann soliton equation $2 \mathrm{Rm} + \mathcal{L}_V g
\odot g = \lambda g \odot g$ in dimension $n \ne 2$ yields
$(\mathcal{L}_V g)(u, v) + \frac{2}{n - 2} \mathrm{Ric}(u, v) =
\frac{2}{n - 2} ((n - 1) \lambda - \mathrm{div}\,V) g(u, v)$. -/
theorem trace_isRiemannSoliton_eq {V : Π x : M, TangentSpace I x} {lam : ℝ}
    (hdim : Module.finrank ℝ E ≠ 2) (hsol : IsRiemannSoliton I M V lam)
    (x : M) (u v : TangentSpace I x) :
    lieDerivMetric I V x u v +
      (2 / ((Module.finrank ℝ E : ℝ) - 2)) * (leviCivitaConnection I M).ricciTensor x u v =
      (2 / ((Module.finrank ℝ E : ℝ) - 2)) *
        (((Module.finrank ℝ E : ℝ) - 1) * lam - divergence I V x) * inner ℝ u v := by
  let bOnb := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ j, (2 * (leviCivitaConnection I M).riemannCurvatureTensor x
        (bOnb j) u v (bOnb j) +
      kulkarniNomizu (lieDerivMetric I V x).toBilinForm (innerₗ (TangentSpace I x))
        (bOnb j) u v (bOnb j)) =
      ∑ j, lam * kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x))
        (bOnb j) u v (bOnb j) :=
    Finset.sum_congr rfl fun j _ ↦ hsol.2 x (bOnb j) u v (bOnb j)
  have htrL : TauCeti.bilinFormTrace (lieDerivMetric I V x).toBilinForm = 2 * divergence I V x := by
    rw [TauCeti.bilinFormTrace_eq_sum _ bOnb]
    exact sum_lieDerivMetric_eq_two_mul_divergence V x bOnb
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← (leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x bOnb,
    sum_kulkarniNomizu_innerₗ, htrL, TauCeti.bilinFormTrace_inner, innerₗ_apply_apply,
    TauCeti.finrank_tangentSpace] at hsum
  have hdim2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hdim
  change 2 * (leviCivitaConnection I M).ricciTensor x u v +
      (((Module.finrank ℝ E : ℝ) - 2) * lieDerivMetric I V x u v +
        2 * divergence I V x * inner ℝ u v) =
      lam * (((Module.finrank ℝ E : ℝ) - 2) * inner ℝ u v +
        (Module.finrank ℝ E : ℝ) * inner ℝ u v) at hsum
  field_simp [hdim2]
  linear_combination hsum

namespace ExtendedQuasiEinsteinForm

/-- **Section 3.2, Proposition 1 (boundary identity)**: for a Riemann soliton $(g, V)$ on an
extended quasi-Einstein decomposition, $a(x) = (n - 1) \lambda - \mathrm{div}\,V(x)$. -/
theorem riemannSoliton_V_a_eq
    (h : ExtendedQuasiEinsteinForm I M) {lam : ℝ} (hsol : IsRiemannSoliton I M h.V lam) (x : M) :
    h.a x = ((Module.finrank ℝ E : ℝ) - 1) * lam - divergence I h.V x := by
  have hdim : 3 ≤ Module.finrank ℝ E :=
    (h.three_le_finrank x).trans_eq (TauCeti.finrank_tangentSpace (I := I) x)
  have htr := trace_isRiemannSoliton_eq (by omega) hsol x (h.V x) (h.V x)
  have hL : lieDerivMetric I h.V x (h.V x) (h.V x) = 0 :=
    lieDerivMetric_self_self_eq_zero_of_norm_eq_one h.smooth_V h.inner_V_V x
  rw [hL, h.inner_V_V, h.ricci_V_V] at htr
  have hdim2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hmul : (2 / ((Module.finrank ℝ E : ℝ) - 2)) *
      (h.a x - (((Module.finrank ℝ E : ℝ) - 1) * lam - divergence I h.V x)) = 0 := by linarith
  have hpos : 2 / ((Module.finrank ℝ E : ℝ) - 2) ≠ 0 := div_ne_zero two_ne_zero hdim2
  linarith [(mul_eq_zero.mp hmul).resolve_left hpos]

/-- **Equation (3.22)**: for a Riemann soliton $(g, V)$ on an extended quasi-Einstein decomposition,
$g(\nabla_V V, z) + \frac{2}{n - 2} c(x) D_x(z) = 0$. -/
theorem inner_covariantDerivative_V_self_eq_of_isRiemannSoliton
    (h : ExtendedQuasiEinsteinForm I M) {lam : ℝ} (hsol : IsRiemannSoliton I M h.V lam)
    (x : M) (z : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M) h.V x (h.V x)) z +
      (2 / ((Module.finrank ℝ E : ℝ) - 2)) * h.c x * h.D x z = 0 := by
  have hdim : 3 ≤ Module.finrank ℝ E :=
    (h.three_le_finrank x).trans_eq (TauCeti.finrank_tangentSpace (I := I) x)
  have htr := trace_isRiemannSoliton_eq (by omega) hsol x (h.V x) z
  rw [← inner_covariantDerivative_self_eq_lieDerivMetric_of_norm_eq_one h.smooth_V h.inner_V_V x z,
    IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
      (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x (h.V x) z,
    h.ricci_apply_V, h.B_apply, real_inner_comm (h.V x) z,
    h.riemannSoliton_V_a_eq hsol x] at htr
  linarith

/-- **Section 3.2, Proposition 1**: for a Riemann soliton $(g, V)$ on an extended quasi-Einstein
decomposition, the integral curves of $V$ are geodesics if and only if $c \equiv 0$ (the
quasi-Einstein case). -/
theorem hasGeodesicIntegralCurves_V_iff_of_isRiemannSoliton
    [BoundarylessManifold I M] (h : ExtendedQuasiEinsteinForm I M) {lam : ℝ}
    (hsol : IsRiemannSoliton I M h.V lam) :
    HasGeodesicIntegralCurves I M h.V ↔ ∀ x : M, h.c x = 0 := by
  rw [hasGeodesicIntegralCurves_iff_covariantDerivative_self_eq_zero h.smooth_V]
  refine ⟨fun hVV x ↦ ?_, fun hc x ↦ ?_⟩
  · have hdim : 3 ≤ Module.finrank ℝ E :=
      (h.three_le_finrank x).trans_eq (TauCeti.finrank_tangentSpace (I := I) x)
    have hdim2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
      linarith
    have hT := h.inner_covariantDerivative_V_self_eq_of_isRiemannSoliton hsol x (h.T x)
    rw [hVV x, inner_zero_left, h.D_T, mul_one, zero_add] at hT
    exact (mul_eq_zero.mp hT).resolve_left (div_ne_zero two_ne_zero hdim2)
  · refine ext_inner_right ℝ fun z ↦ ?_
    have h1 := h.inner_covariantDerivative_V_self_eq_of_isRiemannSoliton hsol x z
    rw [hc x, mul_zero, zero_mul, add_zero] at h1
    rw [inner_zero_left, h1]

/-- **Section 3.2, Proposition 2**: for a Riemann soliton $(g, U)$ on an extended quasi-Einstein
decomposition, the integral curves of $U$ are geodesics ($\nabla_U U = 0$). -/
theorem hasGeodesicIntegralCurves_U_of_isRiemannSoliton
    [BoundarylessManifold I M] (h : ExtendedQuasiEinsteinForm I M) {lam : ℝ}
    (hsol : IsRiemannSoliton I M h.U lam) :
    HasGeodesicIntegralCurves I M h.U := by
  rw [hasGeodesicIntegralCurves_iff_covariantDerivative_self_eq_zero h.smooth_U]
  intro x
  have hdim : 3 ≤ Module.finrank ℝ E :=
    (h.three_le_finrank x).trans_eq (TauCeti.finrank_tangentSpace (I := I) x)
  have hdim2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hpos : 2 / ((Module.finrank ℝ E : ℝ) - 2) ≠ 0 := div_ne_zero two_ne_zero hdim2
  have hU := trace_isRiemannSoliton_eq (by omega) hsol x (h.U x) (h.U x)
  have hL : lieDerivMetric I h.U x (h.U x) (h.U x) = 0 :=
    lieDerivMetric_self_self_eq_zero_of_norm_eq_one h.smooth_U h.inner_U_U x
  rw [hL, h.inner_U_U, h.ricci_U_U] at hU
  have hdiv : h.a x + h.b x = ((Module.finrank ℝ E : ℝ) - 1) * lam - divergence I h.U x := by
    have hmul : (2 / ((Module.finrank ℝ E : ℝ) - 2)) *
        (h.a x + h.b x - (((Module.finrank ℝ E : ℝ) - 1) * lam - divergence I h.U x)) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hpos]
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_zero_left, inner_covariantDerivative_self_eq_lieDerivMetric_of_norm_eq_one
    h.smooth_U h.inner_U_U x z]
  have hz := trace_isRiemannSoliton_eq (by omega) hsol x (h.U x) z
  rw [IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
      (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x (h.U x) z,
    h.ricci_apply_U, h.A_apply, real_inner_comm (h.U x) z, hdiv] at hz
  linarith

end ExtendedQuasiEinsteinForm

/-- **Repaired Section 3.2, Proposition 3 (unit-norm-free dichotomy)**: on any Riemannian
manifold of dimension $n \ne 2$, if $(g, V)$ is a Riemann soliton and $V$ is a
$V(\mathrm{Ric})$-vector field with constant $\mu$ (dropping the unit-norm assumption on $V$),
then at every $x \in M$ either $\mu = -1 / (n - 2)$ or $(M, g)$ is Einstein at $x$. -/
theorem mu_eq_neg_inv_finrank_sub_two_or_isEinsteinAt_of_isRiemannSoliton_of_isPhiRicci
    (hdim : Module.finrank ℝ E ≠ 2) {V : Π x : M, TangentSpace I x} {lam μ : ℝ}
    (hsol : IsRiemannSoliton I M V lam) (hphi : IsPhiRicciFieldWith I M V μ)
    (x : M) :
    μ = -((Module.finrank ℝ E : ℝ) - 2)⁻¹ ∨ (leviCivitaConnection I M).IsEinsteinAt x := by
  have hdim2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hdim
  by_cases hmu : 2 * μ + 2 / ((Module.finrank ℝ E : ℝ) - 2) = 0
  · left
    field_simp [hdim2] at hmu ⊢
    linarith
  · right
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
    · have htx : Module.finrank ℝ (TangentSpace I x) = 0 := by
        rw [TauCeti.finrank_tangentSpace, h0]
      have : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp htx
      rw [(leviCivitaConnection I M).isEinsteinAt_iff]
      ext u v
      simp [Subsingleton.elim u 0]
    · have htx : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by
        rw [TauCeti.finrank_tangentSpace]
        exact hpos
      rw [(leviCivitaConnection I M).isEinsteinAt_iff_exists_ricciTensor_eq_smul x htx]
      refine ⟨((2 / ((Module.finrank ℝ E : ℝ) - 2)) *
        (((Module.finrank ℝ E : ℝ) - 1) * lam - divergence I V x)) /
        (2 * μ + 2 / ((Module.finrank ℝ E : ℝ) - 2)), ?_⟩
      ext u v
      have htr := trace_isRiemannSoliton_eq hdim hsol x u v
      have hinn := (isPhiRicciFieldWith_iff_inner V μ).mp hphi
      have hcomm : (leviCivitaConnection I M).ricciTensor x v u =
          (leviCivitaConnection I M).ricciTensor x u v :=
        IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
          (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
          (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x v u
      have hL : lieDerivMetric I V x u v =
          2 * μ * (leviCivitaConnection I M).ricciTensor x u v := by
        rw [lieDerivMetric_apply, hinn.2 x u v,
          real_inner_comm ((leviCivitaConnection I M) V x v) u,
          hinn.2 x v u, hcomm]
        ring
      rw [hL] at htr
      simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply]
      have heq : (2 * μ + 2 / ((Module.finrank ℝ E : ℝ) - 2)) *
          (leviCivitaConnection I M).ricciTensor x u v =
          (2 / ((Module.finrank ℝ E : ℝ) - 2) *
            (((Module.finrank ℝ E : ℝ) - 1) * lam - divergence I V x)) *
            inner ℝ u v := by linarith
      rw [div_mul_eq_mul_div, eq_div_iff hmu]
      linarith [heq]

namespace ExtendedQuasiEinsteinForm

/-- **Repaired Section 3.2, Proposition 3 (pointwise contracted soliton calculation)**: on an
extended quasi-Einstein decomposition at a point $x$ with $c(x) \ne 0$, if a smooth vector field
$V$ (without unit-norm or $\nabla V = \mu Q$ assumptions) satisfies the contracted Riemann soliton
relation (3.20) on $(V_x, T_x)$ and
$(\mathcal{L}_V g)_x(V_x, T_x) = 2 \mu\,\mathrm{Ric}_x(V_x, T_x)$, then $\mu = -1 / (n - 2)$
(correcting the paper's $-1 / (1 - 2n)$). -/
theorem mu_eq_neg_inv_finrank_sub_two_of_contractedRiemannSoliton
    (h : ExtendedQuasiEinsteinForm I M) {V : Π x : M, TangentSpace I x}
    {α μ : ℝ} {x : M} (hc : h.c x ≠ 0)
    (htr : lieDerivMetric I V x (h.V x) (h.T x) +
      (2 / ((Module.finrank ℝ E : ℝ) - 2)) *
        (leviCivitaConnection I M).ricciTensor x (h.V x) (h.T x) =
      α * inner ℝ (h.V x) (h.T x))
    (hL : lieDerivMetric I V x (h.V x) (h.T x) =
      2 * μ * (leviCivitaConnection I M).ricciTensor x (h.V x) (h.T x)) :
    μ = -((Module.finrank ℝ E : ℝ) - 2)⁻¹ := by
  have hdim : 3 ≤ Module.finrank ℝ E :=
    (h.three_le_finrank x).trans_eq (TauCeti.finrank_tangentSpace (I := I) x)
  rw [hL, h.ricci_V_T, h.inner_V_T, mul_zero] at htr
  have hcoeff : 2 * μ + 2 / ((Module.finrank ℝ E : ℝ) - 2) = 0 := by
    have hmul : (2 * μ + 2 / ((Module.finrank ℝ E : ℝ) - 2)) * h.c x = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hc
  have hdim2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  field_simp [hdim2] at hcoeff ⊢
  linarith

/-- **Repaired Section 3.2, Proposition 3 (quasi-Einstein / constant dichotomy)**: dropping the
incompatible unit-norm requirement on $V$, on an extended quasi-Einstein decomposition `h`
admitting a Riemann soliton $(g, V)$ where $V$ is a $V(\mathrm{Ric})$-vector field with constant
$\mu$, at every $x \in M$ either $\mu = -1 / (n - 2)$ or $c(x) = 0$. Compare
`ExtendedQuasiEinstein.not_isRiemannSoliton_and_isPhiRicciField_V` for the vacuity when $V$ is the
unit generator `h.V` with $c \ne 0$. -/
theorem mu_eq_neg_inv_finrank_sub_two_of_isRiemannSoliton_of_isPhiRicci
    (h : ExtendedQuasiEinsteinForm I M) {V : Π x : M, TangentSpace I x} {lam μ : ℝ}
    (hsol : IsRiemannSoliton I M V lam) (hphi : IsPhiRicciFieldWith I M V μ)
    (x : M) :
    μ = -((Module.finrank ℝ E : ℝ) - 2)⁻¹ ∨ h.c x = 0 := by
  have hdim : Module.finrank ℝ E ≠ 2 := by
    have h3 : 3 ≤ Module.finrank ℝ E :=
      (h.three_le_finrank x).trans_eq (TauCeti.finrank_tangentSpace (I := I) x)
    omega
  rcases mu_eq_neg_inv_finrank_sub_two_or_isEinsteinAt_of_isRiemannSoliton_of_isPhiRicci
      hdim hsol hphi x with hmu | hE
  · exact Or.inl hmu
  · right
    have hT := (CovariantDerivative.isEinsteinAt_iff _ x).mp hE
    have h1 : (leviCivitaConnection I M).tracelessRicciTensor x (h.T x) (h.V x) = 0 := by
      rw [hT]
      rfl
    rw [CovariantDerivative.tracelessRicciTensor_apply, h.ricci_T_V x,
      real_inner_comm, h.inner_V_T x] at h1
    simpa using h1

end ExtendedQuasiEinsteinForm

namespace ExtendedQuasiEinstein

/-- On a nonempty extended quasi-Einstein manifold ($c \ne 0$) with a Riemann soliton $(g, V)$, the
integral curves of $V$ are never geodesics. -/
theorem not_hasGeodesicIntegralCurves_V_of_isRiemannSoliton
    [BoundarylessManifold I M] [Nonempty M] (h : ExtendedQuasiEinstein I M) {lam : ℝ}
    (hsol : IsRiemannSoliton I M h.V lam) :
    ¬ HasGeodesicIntegralCurves I M h.V := by
  rw [h.toExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_V_iff_of_isRiemannSoliton hsol]
  obtain ⟨x⟩ := ‹Nonempty M›
  exact fun hc ↦ h.c_ne_zero x (hc x)

/-- **Section 3.2, Proposition 2** on `ExtendedQuasiEinstein`. -/
theorem hasGeodesicIntegralCurves_U_of_isRiemannSoliton
    [BoundarylessManifold I M] (h : ExtendedQuasiEinstein I M) {lam : ℝ}
    (hsol : IsRiemannSoliton I M h.U lam) :
    HasGeodesicIntegralCurves I M h.U :=
  h.toExtendedQuasiEinsteinForm.hasGeodesicIntegralCurves_U_of_isRiemannSoliton hsol

/-- **Section 3.2, Proposition 3 Discrepancy Corollary (vacuity)**: on a nonempty extended
quasi-Einstein manifold ($c \ne 0$), $V$ cannot simultaneously satisfy a Riemann soliton equation
and be a $V(\mathrm{Ric})$-vector field. -/
theorem not_isRiemannSoliton_and_isPhiRicciField_V [Nonempty M]
    (h : ExtendedQuasiEinstein I M) (lam : ℝ) :
    ¬ (IsRiemannSoliton I M h.V lam ∧ IsPhiRicciField I M h.V) :=
  fun ⟨_, hphi⟩ ↦ h.not_isPhiRicciField_V hphi

end ExtendedQuasiEinstein

end Section3_2

end Papers.arxiv_2209_11921
