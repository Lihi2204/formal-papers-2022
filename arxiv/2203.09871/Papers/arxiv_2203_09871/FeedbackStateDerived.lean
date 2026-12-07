module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.ClosedLoopWellPosed
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Derived State-Feedback Regularity and Transfer Functions on `FeedbackStabilizable`

Derives the state-feedback domain characterization, transfer functions, and invertibility
identities for `FeedbackStabilizable` (`Assumption 2.1` and `Remark 2.2`) directly from the bare
generator/semigroup hypotheses:
- `RegularLinearSystem.inputResolvent`: $R(\lambda, A_{-1}) B \in \mathcal{L}(U, X)$ on $\rho(A)$.
- `resolvent_stateFeedback_perturbation`: Woodbury identity
  $R(\lambda, A_K) = R(\lambda, A) + R(\lambda, A_{-1}) B K_0 R(\lambda, A_K)$.
- `FeedbackStabilizable.stateFeedback_domain_le_obsLambda`: $D(A_K) \subseteq D(C_\Lambda)$.
- `FeedbackStabilizable.transferFunPKI`, `FeedbackStabilizable.transferFunPK`, and their
  weak/resolvent characterizations `transferFunPKI_spec`, `transferFunPK_spec`.
- `oneSubTransferFunGKEquiv`: constructive continuous linear equivalence
  $(I - G_K(\lambda)) : U \simeq_L U$ for every $\lambda \in \rho(A) \cap \rho(A + B K_0)$.
- `NoTransmissionZeros`: `Assumption 2.3` stated using the derived `transferFunPK`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

section StateFeedbackDerived

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-! ### 1. Input-to-State Resolvent $R(\lambda, A_{-1}) B$ -/

/-- Dual resolvent right-inverse on $\rho(A)$: if $\lambda \in \rho(A)$, then
$\phi = R(\lambda, A)^* y \in D(A^*)$ satisfies
$\overline{\lambda} \phi - A^* \phi = y$. -/
theorem RegularLinearSystem.adjoint_shift_right_inv
    (sys : RegularLinearSystem X U Y) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator) (y : X) :
    ∃ phi : sys.generator.adjoint.domain,
      (phi : X) = (LinearPMap.resolvent sys.generator lambda).adjoint y ∧
      starRingEnd ℂ lambda • (phi : X) - sys.generator.adjoint phi = y := by
  let Rstar : X →L[ℂ] X := (LinearPMap.resolvent sys.generator lambda).adjoint
  have hinner : ∀ v : sys.generator.domain,
      ⟪starRingEnd ℂ lambda • Rstar y - y, (v : X)⟫_ℂ = ⟪Rstar y, sys.generator v⟫_ℂ := by
    intro v
    rw [inner_sub_left, inner_smul_left, starRingEnd_self_apply]
    have hadj : ⟪Rstar y, lambda • (v : X) - sys.generator v⟫_ℂ = ⟪y, (v : X)⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, LinearPMap.resolvent_smul_sub_apply hA v]
    rw [inner_sub_right, inner_smul_right] at hadj
    linear_combination hadj
  have hmem : Rstar y ∈ sys.generator.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists _ ⟨starRingEnd ℂ lambda • Rstar y - y, hinner⟩
  refine ⟨⟨Rstar y, hmem⟩, rfl, ?_⟩
  rw [LinearPMap.adjoint_apply_eq sys.dense_domain ⟨Rstar y, hmem⟩ hinner, sub_sub_cancel]

/-- Uniqueness of solutions to $\overline{\lambda} \phi - A^* \phi = y$ on $D(A^*)$ when
$\lambda \in \rho(A)$. -/
theorem RegularLinearSystem.adjoint_shift_eq_of_apply
    (sys : RegularLinearSystem X U Y) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (phi : sys.generator.adjoint.domain) :
    (phi : X) = (LinearPMap.resolvent sys.generator lambda).adjoint
      (starRingEnd ℂ lambda • (phi : X) - sys.generator.adjoint phi) := by
  apply sub_eq_zero.mp
  apply (@inner_self_eq_zero ℂ).mp
  set w : X := (phi : X) - (LinearPMap.resolvent sys.generator lambda).adjoint
    (starRingEnd ℂ lambda • (phi : X) - sys.generator.adjoint phi)
  let r : X := LinearPMap.resolvent sys.generator lambda w
  have hr_dom : r ∈ sys.generator.domain := LinearPMap.resolvent_mem_domain hA w
  have h1 : ⟪(phi : X), w⟫_ℂ =
      ⟪starRingEnd ℂ lambda • (phi : X) - sys.generator.adjoint phi, r⟫_ℂ := by
    rw [← LinearPMap.smul_sub_apply_resolvent hA w, inner_sub_right, inner_smul_right,
      inner_sub_left, inner_smul_left, starRingEnd_self_apply,
      LinearPMap.adjoint_isFormalAdjoint sys.dense_domain phi ⟨r, hr_dom⟩]
  have h2 : ⟪(LinearPMap.resolvent sys.generator lambda).adjoint
      (starRingEnd ℂ lambda • (phi : X) - sys.generator.adjoint phi), w⟫_ℂ =
      ⟪starRingEnd ℂ lambda • (phi : X) - sys.generator.adjoint phi, r⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [inner_sub_left, h1, h2, sub_self]

/-- Helper functional $y \mapsto \langle u, B^* (\overline{\lambda} I - A^*)^{-1} y \rangle$ used
to construct `RegularLinearSystem.inputResolvent` via Riesz representation. -/
def RegularLinearSystem.inputResolventDual (sys : RegularLinearSystem X U Y) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (Cb : ℝ)
    (hCb : ∀ (u : U) (phi : sys.generator.adjoint.domain),
      ‖⟪u, sys.controlAdj phi⟫_ℂ‖ ≤
        Cb * ‖u‖ * ‖starRingEnd ℂ lambda • (phi : X) - sys.generator.adjoint phi‖)
    (u : U) : StrongDual ℂ X :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟪u, sys.controlAdj (sys.adjoint_shift_right_inv hA y).choose⟫_ℂ
      map_add' := fun y1 y2 ↦ by
        set p1 : sys.generator.adjoint.domain := (sys.adjoint_shift_right_inv hA y1).choose
        set p2 : sys.generator.adjoint.domain := (sys.adjoint_shift_right_inv hA y2).choose
        set p12 : sys.generator.adjoint.domain :=
          (sys.adjoint_shift_right_inv hA (y1 + y2)).choose
        have hp1 := (sys.adjoint_shift_right_inv hA y1).choose_spec
        have hp2 := (sys.adjoint_shift_right_inv hA y2).choose_spec
        have hp12 := (sys.adjoint_shift_right_inv hA (y1 + y2)).choose_spec
        have heq : p12 = p1 + p2 := Subtype.ext (by
          rw [hp12.1, map_add]
          exact congrArg₂ (· + ·) hp1.1.symm hp2.1.symm)
        rw [heq]
        have hmap : sys.controlAdj (p1 + p2) = sys.controlAdj p1 + sys.controlAdj p2 :=
          map_add sys.controlAdj p1 p2
        rw [hmap, inner_add_right]
      map_smul' := fun c y ↦ by
        set p : sys.generator.adjoint.domain := (sys.adjoint_shift_right_inv hA y).choose
        set pc : sys.generator.adjoint.domain :=
          (sys.adjoint_shift_right_inv hA (c • y)).choose
        have hp := (sys.adjoint_shift_right_inv hA y).choose_spec
        have hpc := (sys.adjoint_shift_right_inv hA (c • y)).choose_spec
        have heq : pc = c • p := Subtype.ext (by
          rw [hpc.1, map_smul]
          exact congrArg (c • ·) hp.1.symm)
        rw [heq]
        have hmap : sys.controlAdj (c • p) = c • sys.controlAdj p :=
          map_smul sys.controlAdj c p
        rw [hmap, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
    (Cb * ‖u‖)
    (fun y ↦ by
      set p := (sys.adjoint_shift_right_inv hA y).choose
      have hp := (sys.adjoint_shift_right_inv hA y).choose_spec
      calc
        ‖⟪u, sys.controlAdj p⟫_ℂ‖ ≤
            Cb * ‖u‖ * ‖starRingEnd ℂ lambda • (p : X) - sys.generator.adjoint p‖ := hCb u p
        _ = Cb * ‖u‖ * ‖y‖ := by rw [hp.2])

/-- Input-to-state resolvent $R(\lambda, A_{-1}) B \in \mathcal{L}(U, X)$ for
$\lambda \in \rho(A)$, constructed via `sys.controlAdj_bound` and Riesz representation. -/
def RegularLinearSystem.inputResolvent (sys : RegularLinearSystem X U Y) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator) : U →L[ℂ] X :=
  let Cb : ℝ := (sys.controlAdj_bound hA).choose
  have hCb0 : 0 ≤ Cb := (sys.controlAdj_bound hA).choose_spec.1
  have hCb : ∀ (u : U) (phi : sys.generator.adjoint.domain),
      ‖⟪u, sys.controlAdj phi⟫_ℂ‖ ≤
        Cb * ‖u‖ * ‖starRingEnd ℂ lambda • (phi : X) - sys.generator.adjoint phi‖ :=
    fun u phi ↦ by
      have h := (sys.controlAdj_bound hA).choose_spec.2 u phi
      simpa only [Cb, ← sys.generator_def] using h
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (InnerProductSpace.toDual ℂ X).symm (sys.inputResolventDual hA Cb hCb u)
      map_add' := fun u1 u2 ↦ ext_inner_right ℂ fun y ↦ by
        rw [inner_add_left, InnerProductSpace.toDual_symm_apply,
          InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
        exact inner_add_left u1 u2 _
      map_smul' := fun c u ↦ ext_inner_right ℂ fun y ↦ by
        rw [inner_smul_left, RingHom.id_apply, InnerProductSpace.toDual_symm_apply,
          InnerProductSpace.toDual_symm_apply]
        exact inner_smul_left u _ c }
    Cb
    (fun u ↦ by
      change ‖(InnerProductSpace.toDual ℂ X).symm (sys.inputResolventDual hA Cb hCb u)‖ ≤
        Cb * ‖u‖
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCb0 (norm_nonneg u)) fun y ↦ by
        set p := (sys.adjoint_shift_right_inv hA y).choose
        have hp := (sys.adjoint_shift_right_inv hA y).choose_spec
        change ‖⟪u, sys.controlAdj p⟫_ℂ‖ ≤ Cb * ‖u‖ * ‖y‖
        rw [← hp.2]
        exact hCb u p)

/-- Weak defining identity for `sys.inputResolvent hA`:
$\overline{\lambda} \langle R(\lambda, A_{-1}) B u, \phi \rangle =
\langle R(\lambda, A_{-1}) B u, A^* \phi \rangle + \langle u, B^* \phi \rangle$
for all $\phi \in D(A^*)$. -/
theorem RegularLinearSystem.inputResolvent_weak
    (sys : RegularLinearSystem X U Y) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (u : U) (phi : sys.generator.adjoint.domain) :
    starRingEnd ℂ lambda * ⟪sys.inputResolvent hA u, (phi : X)⟫_ℂ =
      ⟪sys.inputResolvent hA u, sys.generator.adjoint phi⟫_ℂ + ⟪u, sys.controlAdj phi⟫_ℂ := by
  set y : X := starRingEnd ℂ lambda • (phi : X) - sys.generator.adjoint phi
  have hinner : ⟪sys.inputResolvent hA u, y⟫_ℂ = ⟪u, sys.controlAdj phi⟫_ℂ := by
    have hdual : ⟪sys.inputResolvent hA u, y⟫_ℂ =
        ⟪u, sys.controlAdj (sys.adjoint_shift_right_inv hA y).choose⟫_ℂ := by
      change ⟪(InnerProductSpace.toDual ℂ X).symm _, y⟫_ℂ = _
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    have hp_eq : (sys.adjoint_shift_right_inv hA y).choose = phi := by
      apply Subtype.ext
      rw [(sys.adjoint_shift_right_inv hA y).choose_spec.1]
      exact (sys.adjoint_shift_eq_of_apply hA phi).symm
    rw [hdual, hp_eq]
  have hy_expand : ⟪sys.inputResolvent hA u, y⟫_ℂ =
      starRingEnd ℂ lambda * ⟪sys.inputResolvent hA u, (phi : X)⟫_ℂ -
        ⟪sys.inputResolvent hA u, sys.generator.adjoint phi⟫_ℂ := by
    simp only [y, inner_sub_right, inner_smul_right]
  rw [hy_expand] at hinner
  rw [sub_eq_iff_eq_add.mp hinner, add_comm]

/-- Existence of a positive real spectral parameter $r_0 \in \rho(A) \cap \rho(A + B K_0)$. -/
theorem exists_real_mem_resolventSet_inter_stateFeedback
    {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys) :
    ∃ r0 : ℝ, 0 < r0 ∧
      (r0 : ℂ) ∈ LinearPMap.resolventSet sys.generator ∧
      (r0 : ℂ) ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator := by
  obtain ⟨ωA, MA, hgrowth⟩ := sys.semigroup.existsGrowthBound
  refine ⟨max ωA 0 + 1, by positivity, ?_, ?_⟩
  · refine sys.semigroup.mem_resolventSet_complexGenerator sys.isComplexLinear hgrowth ?_
    simp only [Complex.ofReal_re]
    linarith [le_max_left ωA 0]
  · refine stab.stateFeedback_stable.mem_resolventSet_complexGenerator
      stab.stateFeedback_isComplexLinear ?_
    simp only [Complex.ofReal_re]
    linarith [le_max_right ωA 0]

/-- **Woodbury resolvent perturbation identity**: for $\lambda \in \rho(A) \cap \rho(A + B K_0)$
and $\psi_0 \in X$,
$R(\lambda, A + B K_0) \psi_0 = R(\lambda, A) \psi_0 +
R(\lambda, A_{-1}) B (K_0 R(\lambda, A + B K_0) \psi_0)$. -/
theorem resolvent_stateFeedback_perturbation {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) (psi0 : X) :
    LinearPMap.resolvent stab.stateFeedbackGenerator lambda psi0 =
      LinearPMap.resolvent sys.generator lambda psi0 +
        sys.inputResolvent hA
          (stab.K0 (LinearPMap.resolvent stab.stateFeedbackGenerator lambda psi0)) := by
  set x : X := LinearPMap.resolvent stab.stateFeedbackGenerator lambda psi0
  set z0 : X := LinearPMap.resolvent sys.generator lambda psi0
  set res : X := sys.inputResolvent hA (stab.K0 x)
  have hx_dom := LinearPMap.resolvent_mem_domain hAK psi0
  have hz0_dom := LinearPMap.resolvent_mem_domain hA psi0
  apply sub_eq_zero.mp
  apply (@inner_self_eq_zero ℂ).mp
  set w : X := x - (z0 + res)
  obtain ⟨phi, _, hphi⟩ := sys.adjoint_shift_right_inv hA w
  have h1 := stab.stateFeedback_generator_weak ⟨x, hx_dom⟩ phi
  simp only [← stab.stateFeedbackGenerator_def] at h1
  rw [LinearPMap.apply_resolvent hAK psi0, inner_sub_left, inner_smul_left] at h1
  have h2 := LinearPMap.adjoint_isFormalAdjoint sys.dense_domain phi ⟨z0, hz0_dom⟩
  rw [LinearPMap.apply_resolvent hA psi0, inner_sub_right, inner_smul_right] at h2
  have h3 := sys.inputResolvent_weak hA (stab.K0 x) phi
  have h1' : starRingEnd ℂ lambda * ⟪x, (phi : X)⟫_ℂ =
      ⟪x, sys.generator.adjoint phi⟫_ℂ + ⟪stab.K0 x, sys.controlAdj phi⟫_ℂ +
        ⟪psi0, (phi : X)⟫_ℂ := by
    linear_combination h1
  have h2' : starRingEnd ℂ lambda * ⟪z0, (phi : X)⟫_ℂ =
      ⟪z0, sys.generator.adjoint phi⟫_ℂ + ⟪psi0, (phi : X)⟫_ℂ := by
    have h2conj := congrArg (starRingEnd ℂ) h2
    simp only [map_sub, map_mul, inner_conj_symm] at h2conj
    change ⟪z0, sys.generator.adjoint phi⟫_ℂ =
      starRingEnd ℂ lambda * ⟪z0, (phi : X)⟫_ℂ - ⟪psi0, (phi : X)⟫_ℂ at h2conj
    linear_combination -h2conj
  have hw : ⟪w, starRingEnd ℂ lambda • (phi : X) - sys.generator.adjoint phi⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right]
    simp only [w, inner_sub_left, inner_add_left]
    linear_combination h1' - h2' - h3
  rwa [hphi] at hw

/-! ### 2. Derived Domain and $P_{KI}(\lambda)$ on `FeedbackStabilizable` -/

namespace FeedbackStabilizable

variable {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys)

/-- Domain characterization $D(A + B K_0) \subseteq D(C_\Lambda)$ (`Remark 2.2`), derived via the
Woodbury resolvent identity at a positive real point $r_0 \in \rho(A) \cap \rho(A + B K_0)$. -/
theorem stateFeedback_domain_le_obsLambda :
    stab.stateFeedbackGenerator.domain ≤ sys.obsLambda.domain := by
  intro x hx
  obtain ⟨r0, _, hr0A, hr0AK⟩ := exists_real_mem_resolventSet_inter_stateFeedback stab
  let y : X := (r0 : ℂ) • x - stab.stateFeedbackGenerator ⟨x, hx⟩
  have hx_res : x = LinearPMap.resolvent stab.stateFeedbackGenerator (r0 : ℂ) y :=
    (LinearPMap.resolvent_smul_sub_apply hr0AK ⟨x, hx⟩).symm
  have hsplit := resolvent_stateFeedback_perturbation stab hr0A hr0AK y
  rw [← hx_res] at hsplit
  rw [hsplit]
  refine sys.obsLambda.domain.add_mem ?_ ?_
  · exact sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hr0A y)
  · exact (sys.transferOp_spec hr0A (stab.K0 x) _ (sys.inputResolvent_weak hr0A _)).choose

/-- The closed-loop observation operator $C_K = C_\Lambda + D K_0$ on $D(A_K)$. -/
@[expose] def stabilizedObs (x : stab.stateFeedbackGenerator.domain) : Y :=
  sys.obsLambda ⟨(x : X), stab.stateFeedback_domain_le_obsLambda x.property⟩ +
    sys.feedthrough (stab.K0 (x : X))

private def transferFunPKIAt {lambda : ℂ}
    (_hlambda : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) : X →L[ℂ] Y :=
  let r0 := (exists_real_mem_resolventSet_inter_stateFeedback stab).choose
  let pkiR0 : X →L[ℂ] Y :=
    sys.obsResolvent (r0 : ℂ) +
      (sys.transferOp (r0 : ℂ) ∘L stab.K0) ∘L
        LinearPMap.resolvent stab.stateFeedbackGenerator (r0 : ℂ)
  pkiR0 ∘L (ContinuousLinearMap.id ℂ X +
    ((r0 : ℂ) - lambda) • LinearPMap.resolvent stab.stateFeedbackGenerator lambda)

private theorem transferFunPKIAt_spec {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) (x : X) :
    transferFunPKIAt stab hlambda x =
      sys.obsLambda ⟨LinearPMap.resolvent stab.stateFeedbackGenerator lambda x,
        stab.stateFeedback_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlambda x)⟩ +
      sys.feedthrough (stab.K0 (LinearPMap.resolvent stab.stateFeedbackGenerator lambda x)) := by
  dsimp only [transferFunPKIAt]
  set r0 : ℝ := (exists_real_mem_resolventSet_inter_stateFeedback stab).choose
  have hspec := (exists_real_mem_resolventSet_inter_stateFeedback stab).choose_spec
  have hr0A : (r0 : ℂ) ∈ LinearPMap.resolventSet sys.generator := hspec.2.1
  have hr0AK : (r0 : ℂ) ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator := hspec.2.2
  set v : X := LinearPMap.resolvent stab.stateFeedbackGenerator lambda x
  have hv_dom : v ∈ stab.stateFeedbackGenerator.domain :=
    LinearPMap.resolvent_mem_domain hlambda x
  have hres1 : LinearPMap.resolvent stab.stateFeedbackGenerator (r0 : ℂ)
      (x + ((r0 : ℂ) - lambda) • v) = v := by
    have hcalc : (r0 : ℂ) • v - stab.stateFeedbackGenerator ⟨v, hv_dom⟩ =
        x + ((r0 : ℂ) - lambda) • v := by
      have happ := LinearPMap.apply_resolvent hlambda x
      change stab.stateFeedbackGenerator ⟨v, hv_dom⟩ = lambda • v - x at happ
      rw [happ]; module
    rw [← hcalc]
    exact LinearPMap.resolvent_smul_sub_apply hr0AK ⟨v, hv_dom⟩
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply]
  change sys.obsResolvent (r0 : ℂ) (x + ((r0 : ℂ) - lambda) • v) +
      sys.transferOp (r0 : ℂ) (stab.K0 (LinearPMap.resolvent stab.stateFeedbackGenerator (r0 : ℂ)
        (x + ((r0 : ℂ) - lambda) • v))) =
    sys.obsLambda ⟨v, stab.stateFeedback_domain_le_obsLambda hv_dom⟩ + sys.feedthrough (stab.K0 v)
  rw [hres1]
  set z : X := LinearPMap.resolvent sys.generator (r0 : ℂ) (x + ((r0 : ℂ) - lambda) • v)
  set w : X := sys.inputResolvent hr0A (stab.K0 v)
  have hwood : v = z + w := by
    have hs := resolvent_stateFeedback_perturbation stab hr0A hr0AK (x + ((r0 : ℂ) - lambda) • v)
    rw [hres1] at hs
    exact hs
  have hz_dom : z ∈ sys.obsLambda.domain :=
    sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hr0A _)
  obtain ⟨hw_dom, htr⟩ := sys.transferOp_spec hr0A (stab.K0 v) w (sys.inputResolvent_weak hr0A _)
  have hobsR : sys.obsResolvent (r0 : ℂ) (x + ((r0 : ℂ) - lambda) • v) =
      sys.obsLambda ⟨z, hz_dom⟩ := sys.obsResolvent_spec hr0A _
  have hv_sum : (⟨v, stab.stateFeedback_domain_le_obsLambda hv_dom⟩ : sys.obsLambda.domain) =
      ⟨z, hz_dom⟩ + ⟨w, hw_dom⟩ := Subtype.ext hwood
  rw [hobsR, htr, hv_sum, sys.obsLambda.map_add]
  abel

/-- Stabilized resolvent-to-output operator
$P_{KI}(\lambda) = (C_\Lambda + D K_0) R(\lambda, A + B K_0) \in \mathcal{L}(X, Y)$
for $\lambda \in \rho(A + B K_0)$ (`lines 382, 607`). -/
def transferFunPKI (lambda : ℂ) : X →L[ℂ] Y := by
  classical
  exact if hlambda : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator then
    transferFunPKIAt stab hlambda
  else 0

/-- Action of $P_{KI}(\lambda)$ on $\lambda \in \rho(A + B K_0)$:
$P_{KI}(\lambda) x = (C_\Lambda + D K_0) R(\lambda, A + B K_0) x$. -/
theorem transferFunPKI_spec {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) (x : X) :
    stab.transferFunPKI lambda x =
      sys.obsLambda ⟨LinearPMap.resolvent stab.stateFeedbackGenerator lambda x,
        stab.stateFeedback_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlambda x)⟩ +
      sys.feedthrough (stab.K0 (LinearPMap.resolvent stab.stateFeedbackGenerator lambda x)) := by
  classical
  simp only [transferFunPKI, hlambda, ↓reduceDIte]
  exact transferFunPKIAt_spec stab hlambda x

/-- Resolvent cancellation identity for $P_{KI}(\lambda)$ on $D(A_K)$:
$P_{KI}(\lambda) (\lambda x - A_K x) = (C_\Lambda + D K_0) x$ for all $\lambda \in \rho(A_K)$
and $x \in D(A_K)$. -/
theorem transferFunPKI_smul_sub {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator)
    (x : stab.stateFeedbackGenerator.domain) :
    stab.transferFunPKI lambda (lambda • (x : X) - stab.stateFeedbackGenerator x) =
      stab.stabilizedObs x := by
  have hres : LinearPMap.resolvent stab.stateFeedbackGenerator lambda
      (lambda • (x : X) - stab.stateFeedbackGenerator x) = (x : X) :=
    LinearPMap.resolvent_smul_sub_apply hlambda x
  rw [stab.transferFunPKI_spec hlambda]
  simp only [stabilizedObs]
  congr 1
  · congr 1
    exact Subtype.ext hres
  · rw [hres]

/-- Equivalent operator-application identity $P_{KI}(\lambda) (A_K x) = \lambda P_{KI}(\lambda) x -
(C_\Lambda + D K_0) x$ for $\lambda \in \rho(A_K)$ and $x \in D(A_K)$. -/
theorem transferFunPKI_apply_generator {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator)
    (x : stab.stateFeedbackGenerator.domain) :
    stab.transferFunPKI lambda (stab.stateFeedbackGenerator x) =
      lambda • stab.transferFunPKI lambda (x : X) - stab.stabilizedObs x := by
  have h := stab.transferFunPKI_smul_sub hlambda x
  rw [map_sub, map_smul] at h
  exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp h).symm

/-! ### 3. Mild Decomposition for $T_K$, Weak Uniqueness, and Derived $P_K(\lambda)$ -/

/-- Weak integral identity for $T_K(t) x_0$ against $D(A^*)$. -/
theorem stateFeedback_realOperator_weak (x0 : X) (t : ℝ)
    (phi : sys.generator.adjoint.domain) (ht : 0 ≤ t) :
    ⟪stab.stateFeedbackSemigroup.realOperator t x0 - x0, (phi : X)⟫_ℂ =
      ∫ s in Ioc 0 t,
        (⟪stab.stateFeedbackSemigroup.realOperator s x0, sys.generator.adjoint phi⟫_ℂ +
          ⟪stab.K0 (stab.stateFeedbackSemigroup.realOperator s x0), sys.controlAdj phi⟫_ℂ) := by
  have hmild := stab.stateFeedbackSemigroup.isMildSolution_realOperator x0
  have hmem_real := hmild.integral_mem_domain ht
  have hmap_real := hmild.map_integral_eq_sub ht
  have hmem_c : (∫ s in Ioc 0 t, stab.stateFeedbackSemigroup.realOperator s x0) ∈
      stab.stateFeedbackGenerator.domain := by
    rw [stab.stateFeedbackGenerator_def,
      stab.stateFeedbackSemigroup.complexGenerator_domain stab.stateFeedback_isComplexLinear,
      stab.stateFeedbackSemigroup.mem_complexDomain_iff,
      ← stab.stateFeedbackSemigroup.generator_domain]
    exact hmem_real
  have hmem_raw : (∫ s in Ioc 0 t, stab.stateFeedbackSemigroup.realOperator s x0) ∈
      (stab.stateFeedbackSemigroup.complexGenerator stab.stateFeedback_isComplexLinear).domain :=
    hmem_c
  have hcong : ∀ (T1 T2 : X →ₗ.[ℂ] X) (h : T1 = T2) (x1 : T1.domain) (x2 : T2.domain),
      (x1 : X) = (x2 : X) → T1 x1 = T2 x2 := fun T1 T2 h x1 x2 hx ↦ by
    subst h; exact congrArg T1 (Subtype.ext hx)
  have hmap_c : stab.stateFeedbackGenerator
      ⟨∫ s in Ioc 0 t, stab.stateFeedbackSemigroup.realOperator s x0, hmem_c⟩ =
      stab.stateFeedbackSemigroup.realOperator t x0 - x0 :=
    (hcong _ _ stab.stateFeedbackGenerator_def _ ⟨_, hmem_raw⟩ rfl).trans (by
      rw [stab.stateFeedbackSemigroup.complexGenerator_apply stab.stateFeedback_isComplexLinear]
      exact hmap_real)
  have hweak := stab.stateFeedback_generator_weak ⟨_, hmem_raw⟩ phi
  rw [← hcong _ _ stab.stateFeedbackGenerator_def ⟨_, hmem_c⟩ ⟨_, hmem_raw⟩ rfl, hmap_c] at hweak
  have hint_orb : IntegrableOn (fun s ↦ stab.stateFeedbackSemigroup.realOperator s x0)
      (Ioc 0 t) volume :=
    ((stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici x0 |>.mono
      Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_K0 : IntegrableOn (fun s ↦ stab.K0 (stab.stateFeedbackSemigroup.realOperator s x0))
      (Ioc 0 t) volume := stab.K0.integrable_comp hint_orb
  have h1 : ⟪∫ s in Ioc 0 t, stab.stateFeedbackSemigroup.realOperator s x0,
      sys.generator.adjoint phi⟫_ℂ =
      ∫ s in Ioc 0 t, ⟪stab.stateFeedbackSemigroup.realOperator s x0,
        sys.generator.adjoint phi⟫_ℂ := inner_integral_left hint_orb _
  have h2 : ⟪stab.K0 (∫ s in Ioc 0 t, stab.stateFeedbackSemigroup.realOperator s x0),
      sys.controlAdj phi⟫_ℂ =
      ∫ s in Ioc 0 t, ⟪stab.K0 (stab.stateFeedbackSemigroup.realOperator s x0),
        sys.controlAdj phi⟫_ℂ := by
    rw [← stab.K0.integral_comp_comm hint_orb]; exact inner_integral_left hint_K0 _
  rw [hweak, h1, h2, ← integral_add (integrable_inner_left hint_orb _)
    (integrable_inner_left hint_K0 _)]

/-- Duhamel/mild decomposition of $T_K(t) x_0$ with respect to $(T, \Phi, K_0)$:
$T_K(t) x_0 = T(t) x_0 + \Phi_t(K_0 T_K(\cdot) x_0)$ for all $t \ge 0$ and $x_0 \in X$. -/
theorem stateFeedback_realOperator_eq_mild (x0 : X) {t : ℝ} (ht : 0 ≤ t) :
    stab.stateFeedbackSemigroup.realOperator t x0 =
      sys.semigroup.realOperator t x0 +
        sys.controlChannel.inputMap t
          (fun s ↦ stab.K0 (stab.stateFeedbackSemigroup.realOperator s x0)) := by
  let u : ℝ → U := fun s ↦ stab.K0 (stab.stateFeedbackSemigroup.realOperator s x0)
  have hu_cont : ContinuousOn u (Ici 0) :=
    stab.K0.continuous.comp_continuousOn
      (stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici x0)
  have hu_l2 : MemL2Loc u := MemL2Loc.of_continuousOn hu_cont
  let z : ℝ → X := fun s ↦ sys.semigroup.realOperator s x0 + sys.controlChannel.inputMap s u
  have hz_cont : ContinuousOn z (Ici 0) :=
    (sys.semigroup.realOperator_continuousOn_Ici x0).add
      (sys.controlChannel.inputMap_continuousOn hu_l2)
  have hz0 : z 0 = x0 := by simp [z, sys.semigroup.realOperator_zero]
  have hz_weak : ∀ (s : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ s →
      ⟪z s - x0, (phi : X)⟫_ℂ =
        ∫ r in Ioc 0 s, (⟪z r, sys.generator.adjoint phi⟫_ℂ + ⟪u r, sys.controlAdj phi⟫_ℂ) := by
    intro s phi hs
    have hT : ⟪sys.semigroup.realOperator s x0 - x0, (phi : X)⟫_ℂ =
        ∫ r in Ioc 0 s, ⟪sys.semigroup.realOperator r x0, sys.generator.adjoint phi⟫_ℂ :=
      realOperator_weak sys.semigroup sys.isComplexLinear x0 s phi hs
    have hPhi : ⟪sys.controlChannel.inputMap s u, (phi : X)⟫_ℂ =
        ∫ r in Ioc 0 s,
          (⟪sys.controlChannel.inputMap r u, sys.generator.adjoint phi⟫_ℂ +
            ⟪u r, sys.controlAdj phi⟫_ℂ) := by
      have h := sys.controlChannel.inputMap_weak hu_l2 s phi hs
      rw [sys.controlChannel_adj_eq] at h
      exact h
    have hsub : z s - x0 =
        (sys.semigroup.realOperator s x0 - x0) + sys.controlChannel.inputMap s u := by
      simp only [z]; abel
    rw [hsub, inner_add_left, hT, hPhi]
    have hint_T : IntegrableOn (fun r ↦ sys.semigroup.realOperator r x0) (Ioc 0 s) volume :=
      ((sys.semigroup.realOperator_continuousOn_Ici x0 |>.mono
        Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_Phi : IntegrableOn (fun r ↦ sys.controlChannel.inputMap r u) (Ioc 0 s) volume :=
      ((sys.controlChannel.inputMap_continuousOn hu_l2 |>.mono
        Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint1 : IntegrableOn (fun r ↦ ⟪sys.semigroup.realOperator r x0,
        sys.generator.adjoint phi⟫_ℂ) (Ioc 0 s) volume :=
      integrable_inner_left hint_T (sys.generator.adjoint phi : X)
    have hint2 : IntegrableOn (fun r ↦
        ⟪sys.controlChannel.inputMap r u, sys.generator.adjoint phi⟫_ℂ +
          ⟪u r, sys.controlAdj phi⟫_ℂ) (Ioc 0 s) volume := by
      refine (integrable_inner_left hint_Phi (sys.generator.adjoint phi : X)).add
        (integrable_inner_left ?_ (sys.controlAdj phi))
      exact ((hu_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    dsimp only [z]; rw [inner_add_left]; ring
  let d : ℝ → X := fun s ↦ stab.stateFeedbackSemigroup.realOperator s x0 - z s
  have hd_cont : ContinuousOn d (Ici 0) :=
    (stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici x0).sub hz_cont
  have hd0 : d 0 = 0 := by simp [d, hz0, stab.stateFeedbackSemigroup.realOperator_zero]
  have hd_weak : ∀ (s : ℝ) (psi : sys.generator.adjoint.domain), 0 ≤ s →
      ⟪d s - 0, (psi : X)⟫_ℂ =
        ∫ r in Ioc 0 s, (⟪d r, sys.generator.adjoint psi⟫_ℂ + ⟪(0 : X), (psi : X)⟫_ℂ) := by
    intro s phi hs
    have hTK := stab.stateFeedback_realOperator_weak x0 s phi hs
    have hz_s := hz_weak s phi hs
    have hsub : d s - 0 = (stab.stateFeedbackSemigroup.realOperator s x0 - x0) - (z s - x0) := by
      simp only [d]; abel
    rw [hsub, inner_sub_left, hTK, hz_s]
    have hint_TK : IntegrableOn (fun r ↦ stab.stateFeedbackSemigroup.realOperator r x0)
        (Ioc 0 s) volume :=
      ((stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici x0 |>.mono
        Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_u : IntegrableOn u (Ioc 0 s) volume :=
      ((hu_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hint_z : IntegrableOn z (Ioc 0 s) volume :=
      ((hz_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hintA : IntegrableOn (fun r ↦
        ⟪stab.stateFeedbackSemigroup.realOperator r x0, sys.generator.adjoint phi⟫_ℂ +
          ⟪u r, sys.controlAdj phi⟫_ℂ) (Ioc 0 s) volume :=
      (integrable_inner_left hint_TK (sys.generator.adjoint phi : X)).add
        (integrable_inner_left hint_u (sys.controlAdj phi))
    have hintB : IntegrableOn (fun r ↦
        ⟪z r, sys.generator.adjoint phi⟫_ℂ + ⟪u r, sys.controlAdj phi⟫_ℂ) (Ioc 0 s) volume :=
      (integrable_inner_left hint_z (sys.generator.adjoint phi : X)).add
        (integrable_inner_left hint_u (sys.controlAdj phi))
    rw [← integral_sub hintA hintB]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    simp only [d, inner_sub_left, inner_zero_left, add_zero]
    ring
  have hdeq := weak_solution_eq_duhamel sys.semigroup sys.isComplexLinear hd_cont hd0
    MemL2Loc.zero hd_weak ht
  have hzero :
      sys.semigroup.realOperator t 0 + duhamelIntegral sys.semigroup (fun _ ↦ 0) t = 0 := by
    rw [map_zero, zero_add]
    simpa only [zero_smul] using duhamelIntegral_smul sys.semigroup sys.isComplexLinear t 0
      (fun _ ↦ (0 : X))
  have hdt : d t = 0 := hdeq.trans hzero
  exact sub_eq_zero.mp hdt

private def stateFeedbackVolterraPsi (t : ℝ) (z : ℝ → X) : X :=
  sys.controlChannel.inputMap t (fun s ↦ stab.K0 (z s))

private theorem stateFeedbackVolterraPsi_props :
    (∀ z : ℝ → X, stateFeedbackVolterraPsi stab 0 z = 0) ∧
    (∀ {t : ℝ} {z1 z2 : ℝ → X}, 0 ≤ t →
      ContinuousOn z1 (Ici 0) → ContinuousOn z2 (Ici 0) →
      EqOn z1 z2 (Icc 0 t) →
      stateFeedbackVolterraPsi stab t z1 = stateFeedbackVolterraPsi stab t z2) ∧
    (∀ {t : ℝ} {z1 z2 : ℝ → X}, 0 ≤ t →
      ContinuousOn z1 (Ici 0) → ContinuousOn z2 (Ici 0) →
      stateFeedbackVolterraPsi stab t (fun s ↦ z1 s - z2 s) =
        stateFeedbackVolterraPsi stab t z1 - stateFeedbackVolterraPsi stab t z2) ∧
    (∀ {z : ℝ → X}, ContinuousOn z (Ici 0) →
      ContinuousOn (fun t ↦ stateFeedbackVolterraPsi stab t z) (Ici 0)) ∧
    (∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ {t : ℝ} {z : ℝ → X},
      0 ≤ t → t ≤ (N : ℝ) → ContinuousOn z (Ici 0) →
      ‖stateFeedbackVolterraPsi stab t z‖ ^ 2 ≤ C_N ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2) := by
  refine ⟨fun z ↦ sys.controlChannel.inputMap_zero_time _, ?_, ?_, ?_, ?_⟩
  · intro t z1 z2 ht _ _ heq
    refine sys.controlChannel.inputMap_congr ht ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact congrArg stab.K0 (heq (Ioc_subset_Icc_self hs))
  · intro t z1 z2 _ hz1 hz2
    have h1 : MemL2Loc (fun s ↦ stab.K0 (z1 s)) :=
      (MemL2Loc.of_continuousOn hz1).comp_clm stab.K0
    have h2 : MemL2Loc (fun s ↦ stab.K0 (z2 s)) :=
      (MemL2Loc.of_continuousOn hz2).comp_clm stab.K0
    have hmap : (fun s ↦ stab.K0 (z1 s - z2 s)) =
        fun s ↦ stab.K0 (z1 s) - stab.K0 (z2 s) := funext fun s ↦ map_sub stab.K0 _ _
    dsimp only [stateFeedbackVolterraPsi]
    rw [hmap]
    exact sys.controlChannel.inputMap_sub t h1 h2
  · intro z hz
    exact sys.controlChannel.inputMap_continuousOn ((MemL2Loc.of_continuousOn hz).comp_clm stab.K0)
  · intro N
    obtain ⟨C_in, hCin_nn, hb⟩ := sys.controlChannel.inputMap_bound_nat N
    refine ⟨C_in * ‖stab.K0‖, mul_nonneg hCin_nn (norm_nonneg _), fun {t z} ht htN hz ↦ ?_⟩
    have hz_l2 := MemL2Loc.of_continuousOn hz
    have hKz_l2 := hz_l2.comp_clm stab.K0
    have h1 := hb ht htN hKz_l2
    have hint_le : (∫ s in Ioc 0 t, ‖stab.K0 (z s)‖ ^ 2) ≤
        ‖stab.K0‖ ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hKz_l2.integrableOn_norm_sq ht)
        ((hz_l2.integrableOn_norm_sq ht).const_mul _) ?_
      filter_upwards with s
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (stab.K0.le_opNorm (z s)) 2
    calc ‖sys.controlChannel.inputMap t (fun s ↦ stab.K0 (z s))‖ ^ 2
        ≤ C_in ^ 2 * ∫ s in Ioc 0 t, ‖stab.K0 (z s)‖ ^ 2 := h1
      _ ≤ C_in ^ 2 * (‖stab.K0‖ ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (sq_nonneg C_in)
      _ = (C_in * ‖stab.K0‖) ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2 := by ring

/-- Weak uniqueness for the $A_K$-resolvent equation: if $y \in X$ satisfies
$\overline{\lambda} \langle y, \phi \rangle = \langle y, A^* \phi \rangle +
\langle K_0 y, B^* \phi \rangle$ for all $\phi \in D(A^*)$ and $\lambda \in \rho(A_K)$, then
$y = 0$. -/
theorem stateFeedback_weak_zero {lambda : ℂ}
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator)
    {y : X}
    (hy : ∀ phi : sys.generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪y, (phi : X)⟫_ℂ =
        ⟪y, sys.generator.adjoint phi⟫_ℂ + ⟪stab.K0 y, sys.controlAdj phi⟫_ℂ) :
    y = 0 := by
  let w : ℝ → X := fun t ↦ Complex.exp (lambda * (t : ℂ)) • y
  have hw_cont : Continuous w := by
    refine Continuous.smul (Complex.continuous_exp.comp ?_) continuous_const
    exact continuous_const.mul Complex.continuous_ofReal
  have hw_l2 : MemL2Loc w := MemL2Loc.of_continuousOn hw_cont.continuousOn
  have hw_K_l2 : MemL2Loc (fun s ↦ stab.K0 (w s)) := hw_l2.comp_clm stab.K0
  have hw_weak : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      ⟪w t - y, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t, (⟪w s, sys.generator.adjoint phi⟫_ℂ +
          ⟪stab.K0 (w s), sys.controlAdj phi⟫_ℂ) := by
    intro t phi ht
    let F : ℝ → ℂ := fun s ↦ Complex.exp (starRingEnd ℂ lambda * (s : ℂ)) * ⟪y, (phi : X)⟫_ℂ
    have hderiv : ∀ s ∈ uIcc 0 t,
        HasDerivAt F (Complex.exp (starRingEnd ℂ lambda * (s : ℂ)) *
          (starRingEnd ℂ lambda * ⟪y, (phi : X)⟫_ℂ)) s := by
      intro s _
      have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (starRingEnd ℂ lambda * (r : ℂ)))
          (Complex.exp (starRingEnd ℂ lambda * (s : ℂ)) * starRingEnd ℂ lambda) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ starRingEnd ℂ lambda * (r : ℂ))
            (starRingEnd ℂ lambda) s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (starRingEnd ℂ lambda)
        simpa [Function.comp_def, mul_comm] using hlin.cexp
      convert hexp.mul_const ⟪y, (phi : X)⟫_ℂ using 1
      ring
    have hintF : IntervalIntegrable (fun s ↦ Complex.exp (starRingEnd ℂ lambda * (s : ℂ)) *
        (starRingEnd ℂ lambda * ⟪y, (phi : X)⟫_ℂ)) volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF
    rw [intervalIntegral.integral_of_le ht] at hftc
    have hlhs : F t - F 0 = ⟪w t - y, (phi : X)⟫_ℂ := by
      simp only [F, w, inner_sub_left, inner_smul_left, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    rw [hlhs] at hftc
    rw [← hftc]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [hy phi]
    simp only [w, map_smul, inner_smul_left, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    ring
  let z : ℝ → X := fun t ↦
    sys.semigroup.realOperator t y + sys.controlChannel.inputMap t (fun s ↦ stab.K0 (w s))
  have hz_cont : ContinuousOn z (Ici 0) :=
    (sys.semigroup.realOperator_continuousOn_Ici y).add
      (sys.controlChannel.inputMap_continuousOn hw_K_l2)
  have hz0 : z 0 = y := by simp [z, sys.semigroup.realOperator_zero]
  have hz_weak : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      ⟪z t - y, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t, (⟪z s, sys.generator.adjoint phi⟫_ℂ +
          ⟪stab.K0 (w s), sys.controlAdj phi⟫_ℂ) := by
    intro t phi ht
    have hT : ⟪sys.semigroup.realOperator t y - y, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t, ⟪sys.semigroup.realOperator s y, sys.generator.adjoint phi⟫_ℂ :=
      realOperator_weak sys.semigroup sys.isComplexLinear y t phi ht
    have hPhi : ⟪sys.controlChannel.inputMap t (fun s ↦ stab.K0 (w s)), (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t, (⟪sys.controlChannel.inputMap s (fun s ↦ stab.K0 (w s)),
          sys.generator.adjoint phi⟫_ℂ + ⟪stab.K0 (w s), sys.controlAdj phi⟫_ℂ) := by
      have h := sys.controlChannel.inputMap_weak hw_K_l2 t phi ht
      rw [sys.controlChannel_adj_eq] at h
      exact h
    have hsub : z t - y =
        (sys.semigroup.realOperator t y - y) +
          sys.controlChannel.inputMap t (fun s ↦ stab.K0 (w s)) := by
      simp only [z]; abel
    rw [hsub, inner_add_left, hT, hPhi]
    have hint_T : IntegrableOn (fun s ↦ sys.semigroup.realOperator s y) (Ioc 0 t) volume :=
      ((sys.semigroup.realOperator_continuousOn_Ici y |>.mono Icc_subset_Ici_self
        ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_Phi : IntegrableOn (fun s ↦
        sys.controlChannel.inputMap s (fun r ↦ stab.K0 (w r))) (Ioc 0 t) volume :=
      ((sys.controlChannel.inputMap_continuousOn hw_K_l2 |>.mono Icc_subset_Ici_self
        ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_Kw : IntegrableOn (fun s ↦ stab.K0 (w s)) (Ioc 0 t) volume :=
      ((hw_cont.continuousOn.mono Icc_subset_Ici_self).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self |> stab.K0.integrable_comp
    refine (integral_add (integrable_inner_left hint_T (sys.generator.adjoint phi : X))
      ((integrable_inner_left hint_Phi (sys.generator.adjoint phi : X)).add
        (integrable_inner_left hint_Kw (sys.controlAdj phi)))).symm.trans ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [z, Pi.add_apply]; rw [inner_add_left]; ring
  let d : ℝ → X := fun t ↦ w t - z t
  have hd_cont : ContinuousOn d (Ici 0) := hw_cont.continuousOn.sub hz_cont
  have hd_weak : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      ⟪d t - 0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t, (⟪d s, sys.generator.adjoint phi⟫_ℂ + ⟪(0 : X), (phi : X)⟫_ℂ) := by
    intro t phi ht
    have hsub : d t - 0 = (w t - y) - (z t - y) := by simp only [d]; abel
    rw [hsub, inner_sub_left, hw_weak t phi ht, hz_weak t phi ht]
    have hint_w : IntegrableOn w (Ioc 0 t) volume :=
      ((hw_cont.continuousOn.mono Icc_subset_Ici_self).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_Kw : IntegrableOn (fun s ↦ stab.K0 (w s)) (Ioc 0 t) volume :=
      stab.K0.integrable_comp hint_w
    have hint_z : IntegrableOn z (Ioc 0 t) volume :=
      ((hz_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    refine (integral_sub
      ((integrable_inner_left hint_w (sys.generator.adjoint phi : X)).add
        (integrable_inner_left hint_Kw (sys.controlAdj phi)))
      ((integrable_inner_left hint_z (sys.generator.adjoint phi : X)).add
        (integrable_inner_left hint_Kw (sys.controlAdj phi)))).symm.trans ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [d, Pi.add_apply, inner_sub_left, inner_zero_left, add_zero]; ring
  have hw_eq_z : ∀ {t : ℝ}, 0 ≤ t → w t = z t := fun {t} ht ↦ by
    have heq := weak_solution_eq_duhamel sys.semigroup sys.isComplexLinear hd_cont
      (by simp [d, w, hz0]) MemL2Loc.zero hd_weak ht
    have hz0' :
        sys.semigroup.realOperator t 0 + duhamelIntegral sys.semigroup (fun _ ↦ 0) t = 0 := by
      rw [map_zero, zero_add]
      simpa only [zero_smul] using duhamelIntegral_smul sys.semigroup sys.isComplexLinear t 0
        (fun _ ↦ (0 : X))
    exact sub_eq_zero.mp (heq.trans hz0')
  have hPsi := stateFeedbackVolterraPsi_props stab
  have hV := exists_volterraFixedPoint (stateFeedbackVolterraPsi stab)
    hPsi.1 hPsi.2.1 hPsi.2.2.1 hPsi.2.2.2.1 hPsi.2.2.2.2
  obtain ⟨zuniq, _, _, _, huniq⟩ := hV.2 (sys.semigroup.realOperator_continuousOn_Ici y)
  have hTK_eq : ∀ {t : ℝ}, 0 ≤ t → stab.stateFeedbackSemigroup.realOperator t y = w t :=
    fun {t} ht ↦ (huniq (fun s ↦ stab.stateFeedbackSemigroup.realOperator s y)
      (stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici y)
      (fun r hr ↦ stab.stateFeedback_realOperator_eq_mild y hr) ht).trans
      (huniq w hw_cont.continuousOn (fun r hr ↦ hw_eq_z hr) ht).symm
  have hre_cont : Continuous (fun s : ℝ ↦ (Complex.exp (lambda * (s : ℂ))).re) :=
    Complex.continuous_re.comp
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  obtain ⟨t0, ht0_pos, ht0_re⟩ :
      ∃ t0 : ℝ, 0 < t0 ∧ ∀ s ∈ Ioc 0 t0, (1 / 2 : ℝ) ≤ (Complex.exp (lambda * (s : ℂ))).re := by
    have hnhds : ∀ᶠ s : ℝ in nhds (0 : ℝ), (1 / 2 : ℝ) < (Complex.exp (lambda * (s : ℂ))).re :=
      (hre_cont.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp; norm_num)
    obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
    refine ⟨δ / 2, by positivity, fun s hs ↦ (hδ ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    linarith [hs.2]
  have ht0_nn : 0 ≤ t0 := ht0_pos.le
  have hc0_ne : (∫ s in Ioc 0 t0, Complex.exp (lambda * (s : ℂ))) ≠ 0 := by
    intro h0
    have hint_cexp : IntegrableOn (fun s : ℝ ↦ Complex.exp (lambda * (s : ℂ))) (Ioc 0 t0) volume :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Ioc_subset_Icc_self
    have hre_int : (∫ s in Ioc 0 t0, (Complex.exp (lambda * (s : ℂ))).re) = 0 := by
      have h := Complex.reCLM.integral_comp_comm hint_cexp
      rw [h0, map_zero] at h
      simpa only [Complex.reCLM_apply] using h
    have hge : t0 / 2 ≤ ∫ s in Ioc 0 t0, (Complex.exp (lambda * (s : ℂ))).re := by
      have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hint_cexp.re measurableSet_Ioc ht0_re
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht0_nn, smul_eq_mul] at hmono
      change t0 * (1 / 2) ≤ ∫ s in Ioc 0 t0, (Complex.exp (lambda * (s : ℂ))).re at hmono
      linarith
    linarith
  set c0 : ℂ := ∫ s in Ioc 0 t0, Complex.exp (lambda * (s : ℂ))
  have hmild_TK := stab.stateFeedbackSemigroup.isMildSolution_realOperator y
  have hmem_c : (∫ s in Ioc 0 t0, stab.stateFeedbackSemigroup.realOperator s y) ∈
      stab.stateFeedbackGenerator.domain := by
    rw [stab.stateFeedbackGenerator_def,
      stab.stateFeedbackSemigroup.complexGenerator_domain stab.stateFeedback_isComplexLinear,
      stab.stateFeedbackSemigroup.mem_complexDomain_iff,
      ← stab.stateFeedbackSemigroup.generator_domain]
    exact hmild_TK.integral_mem_domain ht0_nn
  have hmap_c : stab.stateFeedbackGenerator
      ⟨∫ s in Ioc 0 t0, stab.stateFeedbackSemigroup.realOperator s y, hmem_c⟩ =
      stab.stateFeedbackSemigroup.realOperator t0 y - y := by
    have hmem_raw : (∫ s in Ioc 0 t0, stab.stateFeedbackSemigroup.realOperator s y) ∈
        (stab.stateFeedbackSemigroup.complexGenerator stab.stateFeedback_isComplexLinear).domain :=
      hmem_c
    have hcong : ∀ (T1 T2 : X →ₗ.[ℂ] X), T1 = T2 →
        ∀ (x1 : T1.domain) (x2 : T2.domain), (x1 : X) = (x2 : X) → T1 x1 = T2 x2 := by
      intro T1 T2 h x1 x2 hx; subst h; exact congrArg T1 (Subtype.ext hx)
    refine (hcong _ _ stab.stateFeedbackGenerator_def _ ⟨_, hmem_raw⟩ rfl).trans ?_
    rw [stab.stateFeedbackSemigroup.complexGenerator_apply stab.stateFeedback_isComplexLinear]
    exact hmild_TK.map_integral_eq_sub ht0_nn
  have hint_eq : (∫ s in Ioc 0 t0, stab.stateFeedbackSemigroup.realOperator s y) = c0 • y := by
    calc ∫ s in Ioc 0 t0, stab.stateFeedbackSemigroup.realOperator s y
        = ∫ s in Ioc 0 t0, Complex.exp (lambda * (s : ℂ)) • y :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hTK_eq hs.1.le
      _ = (∫ s in Ioc 0 t0, Complex.exp (lambda * (s : ℂ))) • y :=
            integral_smul_const (fun s : ℝ ↦ Complex.exp (lambda * (s : ℂ))) y
  have hy_mem : y ∈ stab.stateFeedbackGenerator.domain := by
    have hsm := stab.stateFeedbackGenerator.domain.smul_mem c0⁻¹ hmem_c
    rw [hint_eq, smul_smul, inv_mul_cancel₀ hc0_ne, one_smul] at hsm
    exact hsm
  have hsub_exp : Complex.exp (lambda * (t0 : ℂ)) - 1 = lambda * c0 := by
    have hderiv : ∀ s ∈ uIcc 0 t0,
        HasDerivAt (fun r : ℝ ↦ Complex.exp (lambda * (r : ℂ)))
          (lambda * Complex.exp (lambda * (s : ℂ))) s := by
      intro s _
      have hlin : HasDerivAt (fun r : ℝ ↦ lambda * (r : ℂ)) lambda s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul lambda
      simpa [Function.comp_def, mul_comm] using hlin.cexp
    have hint : IntervalIntegrable (fun s ↦ lambda * Complex.exp (lambda * (s : ℂ))) volume 0 t0 :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 t0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_of_le ht0_nn, integral_const_mul] at hftc
    simpa only [c0, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using hftc.symm
  have hAK_y : stab.stateFeedbackGenerator ⟨y, hy_mem⟩ = lambda • y := by
    have hc_mem : c0 • y ∈ stab.stateFeedbackGenerator.domain := by
      rw [← hint_eq]; exact hmem_c
    have h1 : stab.stateFeedbackGenerator ⟨c0 • y, hc_mem⟩ =
        c0 • stab.stateFeedbackGenerator ⟨y, hy_mem⟩ :=
      stab.stateFeedbackGenerator.map_smul c0 ⟨y, hy_mem⟩
    have h2 : stab.stateFeedbackGenerator ⟨c0 • y, hc_mem⟩ = (lambda * c0) • y := by
      have hsub : (⟨c0 • y, hc_mem⟩ : stab.stateFeedbackGenerator.domain) =
          ⟨∫ s in Ioc 0 t0, stab.stateFeedbackSemigroup.realOperator s y, hmem_c⟩ :=
        Subtype.ext hint_eq.symm
      rw [hsub, hmap_c, hTK_eq ht0_nn]
      dsimp only [w]
      conv_lhs => rhs; rw [← one_smul ℂ y]
      rw [← sub_smul, hsub_exp]
    rw [h2] at h1
    have h3 : c0⁻¹ • (c0 • stab.stateFeedbackGenerator ⟨y, hy_mem⟩) =
        c0⁻¹ • ((lambda * c0) • y) := congrArg (c0⁻¹ • ·) h1.symm
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hc0_ne, one_smul] at h3
    have hinv : c0⁻¹ * (lambda * c0) = lambda := by
      rw [mul_left_comm, inv_mul_cancel₀ hc0_ne, mul_one]
    rwa [hinv] at h3
  have h0 : lambda • y - stab.stateFeedbackGenerator ⟨y, hy_mem⟩ = 0 := by
    rw [hAK_y, sub_self]
  have hres := LinearPMap.resolvent_smul_sub_apply hAK ⟨y, hy_mem⟩
  rw [h0, map_zero] at hres
  exact hres.symm

private def stateFeedbackStepZ (u0 : U) (t : ℝ) : X :=
  let hPsi := stateFeedbackVolterraPsi_props stab
  let hV := exists_volterraFixedPoint (stateFeedbackVolterraPsi stab)
    hPsi.1 hPsi.2.1 hPsi.2.2.1 hPsi.2.2.2.1 hPsi.2.2.2.2
  (hV.2 (sys.controlChannel.inputMap_continuousOn
    (MemL2Loc.of_continuousOn
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ u0) (Ici 0))))).choose t

private theorem stateFeedbackStepZ_spec (u0 : U) :
    ContinuousOn (stateFeedbackStepZ stab u0) (Ici 0) ∧
    (∀ t : ℝ, t ≤ 0 → stateFeedbackStepZ stab u0 t = 0) ∧
    (∀ t : ℝ, 0 ≤ t →
      stateFeedbackStepZ stab u0 t =
        sys.controlChannel.inputMap t (fun _ ↦ u0) +
          sys.controlChannel.inputMap t (fun s ↦ stab.K0 (stateFeedbackStepZ stab u0 s))) ∧
    ∀ z' : ℝ → X, ContinuousOn z' (Ici 0) →
      (∀ t : ℝ, 0 ≤ t →
        z' t = sys.controlChannel.inputMap t (fun _ ↦ u0) +
          sys.controlChannel.inputMap t (fun s ↦ stab.K0 (z' s))) →
      EqOn z' (stateFeedbackStepZ stab u0) (Ici 0) := by
  have hPsi := stateFeedbackVolterraPsi_props stab
  have hV := exists_volterraFixedPoint (stateFeedbackVolterraPsi stab)
    hPsi.1 hPsi.2.1 hPsi.2.2.1 hPsi.2.2.2.1 hPsi.2.2.2.2
  have hc0 : MemL2Loc (fun _ : ℝ ↦ u0) := MemL2Loc.of_continuousOn continuousOn_const
  have hg := (hV.2 (sys.controlChannel.inputMap_continuousOn hc0)).choose_spec
  refine ⟨hg.1, fun t ht ↦ ?_, hg.2.2.1, hg.2.2.2⟩
  dsimp only [stateFeedbackStepZ]
  convert (hg.2.1 t ht).trans (sys.controlChannel.inputMap_zero_time _)

private def stateFeedbackStepZOp (t : ℝ) : U →L[ℂ] X :=
  if ht : 0 ≤ t then
    let N : ℕ := Nat.ceil t
    let hPsi := stateFeedbackVolterraPsi_props stab
    let hV := exists_volterraFixedPoint (stateFeedbackVolterraPsi stab)
      hPsi.1 hPsi.2.1 hPsi.2.2.1 hPsi.2.2.2.1 hPsi.2.2.2.2
    let KN : ℝ := (hV.1 N).choose
    let C_in : ℝ := (sys.controlChannel.inputMap_bound_nat (N + 1)).choose
    LinearMap.mkContinuous
      { toFun := fun u0 ↦ stateFeedbackStepZ stab u0 t
        map_add' := fun u1 u2 ↦ by
          have hs1 := stateFeedbackStepZ_spec stab u1
          have hs2 := stateFeedbackStepZ_spec stab u2
          have hs12 := stateFeedbackStepZ_spec stab (u1 + u2)
          have hsum_cont : ContinuousOn
              (fun s ↦ stateFeedbackStepZ stab u1 s + stateFeedbackStepZ stab u2 s) (Ici 0) :=
            hs1.1.add hs2.1
          have hsum_eq : ∀ s : ℝ, 0 ≤ s →
              stateFeedbackStepZ stab u1 s + stateFeedbackStepZ stab u2 s =
                sys.controlChannel.inputMap s (fun _ ↦ u1 + u2) +
                  sys.controlChannel.inputMap s (fun r ↦
                    stab.K0 (stateFeedbackStepZ stab u1 r + stateFeedbackStepZ stab u2 r)) := by
            intro s hs
            have hc1 : MemL2Loc (fun _ : ℝ ↦ u1) := MemL2Loc.of_continuousOn continuousOn_const
            have hc2 : MemL2Loc (fun _ : ℝ ↦ u2) := MemL2Loc.of_continuousOn continuousOn_const
            have hl1 : MemL2Loc (fun r ↦ stab.K0 (stateFeedbackStepZ stab u1 r)) :=
              (MemL2Loc.of_continuousOn hs1.1).comp_clm stab.K0
            have hl2 : MemL2Loc (fun r ↦ stab.K0 (stateFeedbackStepZ stab u2 r)) :=
              (MemL2Loc.of_continuousOn hs2.1).comp_clm stab.K0
            have heq2 : (fun r ↦ stab.K0 (stateFeedbackStepZ stab u1 r) +
                stab.K0 (stateFeedbackStepZ stab u2 r)) =
                fun r ↦ stab.K0 (stateFeedbackStepZ stab u1 r + stateFeedbackStepZ stab u2 r) :=
              funext fun r ↦ (map_add _ _ _).symm
            rw [hs1.2.2.1 s hs, hs2.2.2.1 s hs]
            calc (sys.controlChannel.inputMap s (fun _ ↦ u1) +
                    sys.controlChannel.inputMap s (fun r ↦
                      stab.K0 (stateFeedbackStepZ stab u1 r))) +
                  (sys.controlChannel.inputMap s (fun _ ↦ u2) +
                    sys.controlChannel.inputMap s (fun r ↦
                      stab.K0 (stateFeedbackStepZ stab u2 r)))
                = (sys.controlChannel.inputMap s (fun _ ↦ u1) +
                    sys.controlChannel.inputMap s (fun _ ↦ u2)) +
                  (sys.controlChannel.inputMap s (fun r ↦
                      stab.K0 (stateFeedbackStepZ stab u1 r)) +
                    sys.controlChannel.inputMap s (fun r ↦
                      stab.K0 (stateFeedbackStepZ stab u2 r))) := by
                    abel
              _ = sys.controlChannel.inputMap s (fun _ ↦ u1 + u2) +
                    sys.controlChannel.inputMap s (fun r ↦
                      stab.K0 (stateFeedbackStepZ stab u1 r + stateFeedbackStepZ stab u2 r)) := by
                    rw [← sys.controlChannel.inputMap_add s hc1 hc2,
                      ← sys.controlChannel.inputMap_add s hl1 hl2, heq2]
          exact (hs12.2.2.2 _ hsum_cont hsum_eq ht).symm
        map_smul' := fun c u0 ↦ by
          have hs0 := stateFeedbackStepZ_spec stab u0
          have hsc := stateFeedbackStepZ_spec stab (c • u0)
          have hsmul_cont : ContinuousOn (fun s ↦ c • stateFeedbackStepZ stab u0 s) (Ici 0) :=
            continuous_const.continuousOn.smul hs0.1
          have hsmul_eq : ∀ s : ℝ, 0 ≤ s →
              c • stateFeedbackStepZ stab u0 s =
                sys.controlChannel.inputMap s (fun _ ↦ c • u0) +
                  sys.controlChannel.inputMap s (fun r ↦
                    stab.K0 (c • stateFeedbackStepZ stab u0 r)) := by
            intro s hs
            have hc0 : MemL2Loc (fun _ : ℝ ↦ u0) := MemL2Loc.of_continuousOn continuousOn_const
            have hl0 : MemL2Loc (fun r ↦ stab.K0 (stateFeedbackStepZ stab u0 r)) :=
              (MemL2Loc.of_continuousOn hs0.1).comp_clm stab.K0
            have heq2 : (fun r ↦ stab.K0 (c • stateFeedbackStepZ stab u0 r)) =
                fun r ↦ c • stab.K0 (stateFeedbackStepZ stab u0 r) := funext fun r ↦ map_smul _ _ _
            rw [hs0.2.2.1 s hs, smul_add, sys.controlChannel.inputMap_smul s c hc0, heq2,
              sys.controlChannel.inputMap_smul s c hl0]
          exact (hsc.2.2.2 _ hsmul_cont hsmul_eq ht).symm }
      (KN * C_in * Real.sqrt ((N : ℝ) + 1))
      (fun u0 ↦ by
        have hKN := (hV.1 N).choose_spec
        have hCin := (sys.controlChannel.inputMap_bound_nat (N + 1)).choose_spec
        have hCin0 : 0 ≤ C_in := hCin.1
        have hs0 := stateFeedbackStepZ_spec stab u0
        let M0 : ℝ := C_in * Real.sqrt ((N : ℝ) + 1) * ‖u0‖
        have hM0_nn : 0 ≤ M0 := by positivity
        have hc0 : MemL2Loc (fun _ : ℝ ↦ u0) := MemL2Loc.of_continuousOn continuousOn_const
        have hg0_bound : ∀ s ∈ Icc (0 : ℝ) ((N : ℝ) + 1),
            ‖sys.controlChannel.inputMap s (fun _ ↦ u0)‖ ≤ M0 := by
          intro s hs
          have hs_le : s ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hs.2
          have hsq := hCin.2 hs.1 hs_le hc0
          have hint : ∫ _ in Ioc 0 s, ‖u0‖ ^ 2 = s * ‖u0‖ ^ 2 := by simp [hs.1]
          rw [hint] at hsq
          have hbound_sq : ‖sys.controlChannel.inputMap s (fun _ ↦ u0)‖ ^ 2 ≤ M0 ^ 2 := by
            calc ‖sys.controlChannel.inputMap s (fun _ ↦ u0)‖ ^ 2
                ≤ C_in ^ 2 * (s * ‖u0‖ ^ 2) := hsq
              _ ≤ C_in ^ 2 * (((N : ℝ) + 1) * ‖u0‖ ^ 2) := by gcongr; exact hs.2
              _ = (C_in * Real.sqrt ((N : ℝ) + 1) * ‖u0‖) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          have hnorm := Real.sqrt_le_sqrt hbound_sq
          simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hM0_nn] using hnorm
        have ht_mem : t ∈ Icc (0 : ℝ) ((N : ℝ) + 1) :=
          ⟨ht, le_trans (Nat.le_ceil t) (by linarith)⟩
        have hz_b := hKN.2 (sys.controlChannel.inputMap_continuousOn hc0)
          hs0.1 hs0.2.2.1 hM0_nn hg0_bound t ht_mem
        change ‖stateFeedbackStepZ stab u0 t‖ ≤ KN * C_in * Real.sqrt ((N : ℝ) + 1) * ‖u0‖
        simpa only [M0, mul_assoc] using hz_b)
  else 0

private theorem stateFeedbackStepZOp_apply {t : ℝ} (ht : 0 ≤ t) (u0 : U) :
    stateFeedbackStepZOp stab t u0 = stateFeedbackStepZ stab u0 t := by
  simp [stateFeedbackStepZOp, ht]

private theorem stateFeedbackStepZ_cocycle (u0 : U) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    stateFeedbackStepZ stab u0 (t + s) =
      stab.stateFeedbackSemigroup.realOperator s (stateFeedbackStepZ stab u0 t) +
        stateFeedbackStepZ stab u0 s := by
  have hz := stateFeedbackStepZ_spec stab u0
  let wL : ℝ → X := fun r ↦ stateFeedbackStepZ stab u0 (r + t)
  let wR : ℝ → X := fun r ↦
    stab.stateFeedbackSemigroup.realOperator r (stateFeedbackStepZ stab u0 t) +
      stateFeedbackStepZ stab u0 r
  have hwL_cont : ContinuousOn wL (Ici 0) :=
    hz.1.comp (continuous_id.add continuous_const).continuousOn fun r hr ↦
      add_nonneg hr ht
  have hwR_cont : ContinuousOn wR (Ici 0) :=
    (stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici _).add hz.1
  have hc_const : MemL2Loc (fun _ : ℝ ↦ u0) := MemL2Loc.of_continuousOn continuousOn_const
  have hzK_l2 : MemL2Loc (fun v ↦ stab.K0 (stateFeedbackStepZ stab u0 v)) :=
    (MemL2Loc.of_continuousOn hz.1).comp_clm stab.K0
  have hwL_eq : ∀ r : ℝ, 0 ≤ r →
      wL r = (sys.semigroup.realOperator r (stateFeedbackStepZ stab u0 t) +
        sys.controlChannel.inputMap r (fun _ ↦ u0)) +
        stateFeedbackVolterraPsi stab r wL := by
    intro r hr
    dsimp only [wL, stateFeedbackVolterraPsi]
    have hsplit_u : sys.controlChannel.inputMap (r + t) (fun _ ↦ u0) =
        sys.semigroup.realOperator r (sys.controlChannel.inputMap t (fun _ ↦ u0)) +
          sys.controlChannel.inputMap r (fun _ ↦ u0) :=
      sys.controlChannel.inputMap_cocycle hr ht hc_const
    have hsplit_K : sys.controlChannel.inputMap (r + t)
        (fun v ↦ stab.K0 (stateFeedbackStepZ stab u0 v)) =
        sys.semigroup.realOperator r
          (sys.controlChannel.inputMap t (fun v ↦ stab.K0 (stateFeedbackStepZ stab u0 v))) +
          sys.controlChannel.inputMap r
            (fun v ↦ stab.K0 (stateFeedbackStepZ stab u0 (v + t))) :=
      sys.controlChannel.inputMap_cocycle hr ht hzK_l2
    rw [add_comm r t, hz.2.2.1 (t + r) (add_nonneg ht hr), add_comm t r, hsplit_u, hsplit_K,
      hz.2.2.1 t ht, map_add]
    abel
  have hwR_eq : ∀ r : ℝ, 0 ≤ r →
      wR r = (sys.semigroup.realOperator r (stateFeedbackStepZ stab u0 t) +
        sys.controlChannel.inputMap r (fun _ ↦ u0)) +
        stateFeedbackVolterraPsi stab r wR := by
    intro r hr
    have hm := stab.stateFeedback_realOperator_eq_mild (stateFeedbackStepZ stab u0 t) hr
    have hK_TK_l2 : MemL2Loc (fun v ↦
        stab.K0 (stab.stateFeedbackSemigroup.realOperator v (stateFeedbackStepZ stab u0 t))) :=
      (MemL2Loc.of_continuousOn
        (stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici _)).comp_clm stab.K0
    have hK_z_l2 : MemL2Loc (fun v ↦ stab.K0 (stateFeedbackStepZ stab u0 v)) := hzK_l2
    have hmap : (fun v ↦ stab.K0 (wR v)) =
        fun v ↦ stab.K0
          (stab.stateFeedbackSemigroup.realOperator v (stateFeedbackStepZ stab u0 t)) +
          stab.K0 (stateFeedbackStepZ stab u0 v) :=
      funext fun v ↦ map_add stab.K0 _ _
    dsimp only [wR, stateFeedbackVolterraPsi]
    rw [hm, hz.2.2.1 r hr, hmap, sys.controlChannel.inputMap_add r hK_TK_l2 hK_z_l2]
    abel
  have hPsi := stateFeedbackVolterraPsi_props stab
  have hV := exists_volterraFixedPoint (stateFeedbackVolterraPsi stab)
    hPsi.1 hPsi.2.1 hPsi.2.2.1 hPsi.2.2.2.1 hPsi.2.2.2.2
  have hg_cont : ContinuousOn (fun r ↦
      sys.semigroup.realOperator r (stateFeedbackStepZ stab u0 t) +
        sys.controlChannel.inputMap r (fun _ ↦ u0)) (Ici 0) :=
    (sys.semigroup.realOperator_continuousOn_Ici _).add
      (sys.controlChannel.inputMap_continuousOn hc_const)
  obtain ⟨zuniq, _, _, _, huniq⟩ := hV.2 hg_cont
  have hwL_u := huniq wL hwL_cont hwL_eq hs
  have hwR_u := huniq wR hwR_cont hwR_eq hs
  have heq_r : wL s = wR s := hwL_u.trans hwR_u.symm
  simpa only [wL, wR, add_comm s t] using heq_r

private theorem exists_stateFeedback_step_contraction :
    ∃ N : ℕ, 1 ≤ N ∧
      ‖stab.stateFeedbackSemigroup.complexLinearOperator
        stab.stateFeedback_isComplexLinear (N : ℝ≥0)‖ < 1 := by
  obtain ⟨M, ω, hM1, hω, hbound⟩ := stab.stateFeedback_stable
  let N : ℕ := Nat.ceil (max (1 : ℝ) ((Real.log (1 / (2 * M)) - 1) / ω))
  have h1_ge : (1 : ℝ) ≤ N := le_trans (le_max_left _ _) (Nat.le_ceil _)
  refine ⟨N, by exact_mod_cast h1_ge, ?_⟩
  have hN_ge : (Real.log (1 / (2 * M)) - 1) / ω ≤ (N : ℝ) :=
    le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hmul : ω * (N : ℝ) ≤ Real.log (1 / (2 * M)) - 1 := by
    have := mul_le_mul_of_nonpos_left hN_ge hω.le
    rwa [mul_div_cancel₀ _ hω.ne] at this
  have hexp : Real.exp (ω * (N : ℝ)) < 1 / (2 * M) :=
    (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (by positivity))
  have hop : ‖stab.stateFeedbackSemigroup.complexLinearOperator
      stab.stateFeedback_isComplexLinear (N : ℝ≥0)‖ ≤ M * Real.exp (ω * (N : ℝ)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    change ‖stab.stateFeedbackSemigroup.complexLinearOperator
        stab.stateFeedback_isComplexLinear (N : ℝ≥0) x‖ ≤ M * Real.exp (ω * (N : ℝ)) * ‖x‖
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply
      stab.stateFeedbackSemigroup stab.stateFeedback_isComplexLinear]
    have hb := hbound.bound (N : ℝ) (Nat.cast_nonneg N)
    rw [stab.stateFeedbackSemigroup.realOperator_def] at hb
    have hnn : (N : ℝ≥0) = Real.toNNReal (N : ℝ) := by simp
    rw [hnn]
    exact (stab.stateFeedbackSemigroup (Real.toNNReal (N : ℝ))).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg x))
  calc ‖stab.stateFeedbackSemigroup.complexLinearOperator
        stab.stateFeedback_isComplexLinear (N : ℝ≥0)‖
      ≤ M * Real.exp (ω * (N : ℝ)) := hop
    _ < M * (1 / (2 * M)) := mul_lt_mul_of_pos_left hexp (by positivity)
    _ = 1 / 2 := by field_simp
    _ < 1 := by norm_num

private def stateFeedbackX0Op : U →L[ℂ] X :=
  let N := (exists_stateFeedback_step_contraction stab).choose
  let hN_lt := (exists_stateFeedback_step_contraction stab).choose_spec.2
  let TKN : X →L[ℂ] X := stab.stateFeedbackSemigroup.complexLinearOperator
    stab.stateFeedback_isComplexLinear (N : ℝ≥0)
  let hu : IsUnit (1 - TKN) := IsUnit.one_sub_of_norm_lt_one (x := TKN) hN_lt
  (hu.unit⁻¹ : (X →L[ℂ] X)ˣ).val ∘L stateFeedbackStepZOp stab (N : ℝ)

private theorem stateFeedbackX0Op_id (u0 : U) {s : ℝ} (hs : 0 ≤ s) :
    stateFeedbackStepZ stab u0 s +
      stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0) =
      stateFeedbackX0Op stab u0 := by
  let N : ℕ := (exists_stateFeedback_step_contraction stab).choose
  have hN_lt := (exists_stateFeedback_step_contraction stab).choose_spec.2
  let TKN : X →L[ℂ] X := stab.stateFeedbackSemigroup.complexLinearOperator
    stab.stateFeedback_isComplexLinear (N : ℝ≥0)
  let hu : IsUnit (1 - TKN) := IsUnit.one_sub_of_norm_lt_one (x := TKN) hN_lt
  have h1sub_x0 : (1 - TKN) (stateFeedbackX0Op stab u0) = stateFeedbackStepZ stab u0 (N : ℝ) := by
    change ((1 - TKN) * (hu.unit⁻¹ : (X →L[ℂ] X)ˣ).val)
      (stateFeedbackStepZOp stab (N : ℝ) u0) = _
    rw [hu.mul_val_inv, one_apply_eq_self, stateFeedbackStepZOp_apply stab (Nat.cast_nonneg N)]
  let TKs : X →L[ℂ] X := stab.stateFeedbackSemigroup.complexLinearOperator
    stab.stateFeedback_isComplexLinear (Real.toNNReal s)
  have hTK_apply : ∀ (r : ℝ) (hr : 0 ≤ r) (x : X),
      stab.stateFeedbackSemigroup.complexLinearOperator
        stab.stateFeedback_isComplexLinear (Real.toNNReal r) x =
      stab.stateFeedbackSemigroup.realOperator r x := fun r _ x ↦ by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply
      stab.stateFeedbackSemigroup stab.stateFeedback_isComplexLinear,
      stab.stateFeedbackSemigroup.realOperator_def]
  have hN_nn : ((N : ℝ≥0)) = Real.toNNReal (N : ℝ) := by simp
  have hcomm : TKs (TKN (stateFeedbackX0Op stab u0)) = TKN (TKs (stateFeedbackX0Op stab u0)) := by
    dsimp only [TKs, TKN]
    rw [hN_nn, hTK_apply (N : ℝ) (Nat.cast_nonneg N), hTK_apply s hs,
      hTK_apply s hs, hTK_apply (N : ℝ) (Nat.cast_nonneg N)]
    have h1 := stab.stateFeedbackSemigroup.realOperator_add_apply s (N : ℝ) hs
      (Nat.cast_nonneg N) (stateFeedbackX0Op stab u0)
    have h2 := stab.stateFeedbackSemigroup.realOperator_add_apply (N : ℝ) s
      (Nat.cast_nonneg N) hs (stateFeedbackX0Op stab u0)
    rw [add_comm s (N : ℝ)] at h1; exact h1.symm.trans h2
  have heq_1sub : (1 - TKN) (stateFeedbackStepZ stab u0 s +
      stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0)) =
      (1 - TKN) (stateFeedbackX0Op stab u0) := by
    have hTKs_eq : stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0) =
        TKs (stateFeedbackX0Op stab u0) := (hTK_apply s hs _).symm
    have h1 : (1 - TKN) (TKs (stateFeedbackX0Op stab u0)) =
        TKs ((1 - TKN) (stateFeedbackX0Op stab u0)) := by
      simp only [sub_apply, one_apply_eq_self, map_sub, hcomm]
    rw [map_add, hTKs_eq, h1, h1sub_x0]
    dsimp only [TKs, TKN]
    rw [hN_nn, hTK_apply s hs (stateFeedbackStepZ stab u0 (N : ℝ)),
      sub_apply, one_apply_eq_self,
      hTK_apply (N : ℝ) (Nat.cast_nonneg N) (stateFeedbackStepZ stab u0 s)]
    have hc1 := stateFeedbackStepZ_cocycle stab u0 (Nat.cast_nonneg N) hs
    have hc2 := stateFeedbackStepZ_cocycle stab u0 hs (Nat.cast_nonneg N)
    rw [add_comm (N : ℝ) s] at hc1
    calc stateFeedbackStepZ stab u0 s -
          stab.stateFeedbackSemigroup.realOperator (N : ℝ) (stateFeedbackStepZ stab u0 s) +
          stab.stateFeedbackSemigroup.realOperator s (stateFeedbackStepZ stab u0 (N : ℝ))
        = (stab.stateFeedbackSemigroup.realOperator s (stateFeedbackStepZ stab u0 (N : ℝ)) +
            stateFeedbackStepZ stab u0 s) -
            stab.stateFeedbackSemigroup.realOperator (N : ℝ) (stateFeedbackStepZ stab u0 s) := by
          abel
      _ = stateFeedbackStepZ stab u0 (N : ℝ) := by rw [hc1.symm.trans hc2]; abel
  have hwrap : ∀ y : X, (hu.unit⁻¹ : (X →L[ℂ] X)ˣ).val ((1 - TKN) y) = y := fun y ↦ by
    change ((hu.unit⁻¹ : (X →L[ℂ] X)ˣ).val * (1 - TKN)) y = y
    rw [hu.val_inv_mul, one_apply_eq_self]
  rw [← hwrap (stateFeedbackStepZ stab u0 s + _), heq_1sub, hwrap]

private theorem stateFeedbackX0Op_weak (u0 : U) (phi : sys.generator.adjoint.domain) :
    (0 : ℂ) = ⟪stateFeedbackX0Op stab u0, sys.generator.adjoint phi⟫_ℂ +
      ⟪u0 + stab.K0 (stateFeedbackX0Op stab u0), sys.controlAdj phi⟫_ℂ := by
  have hz := stateFeedbackStepZ_spec stab u0
  have hzK_l2 : MemL2Loc (fun s ↦ stab.K0 (stateFeedbackStepZ stab u0 s)) :=
    (MemL2Loc.of_continuousOn hz.1).comp_clm stab.K0
  have hc_const : MemL2Loc (fun _ : ℝ ↦ u0) := MemL2Loc.of_continuousOn continuousOn_const
  have hu_tot : MemL2Loc (fun s ↦ u0 + stab.K0 (stateFeedbackStepZ stab u0 s)) :=
    hc_const.add hzK_l2
  have hz_eq1 : stateFeedbackStepZ stab u0 1 =
      sys.controlChannel.inputMap 1 (fun s ↦ u0 + stab.K0 (stateFeedbackStepZ stab u0 s)) := by
    rw [hz.2.2.1 1 zero_le_one, sys.controlChannel.inputMap_add 1 hc_const hzK_l2]
  have h1 : ⟪stateFeedbackStepZ stab u0 1, (phi : X)⟫_ℂ =
      ∫ s in Ioc (0 : ℝ) 1,
        (⟪stateFeedbackStepZ stab u0 s, sys.generator.adjoint phi⟫_ℂ +
        ⟪u0 + stab.K0 (stateFeedbackStepZ stab u0 s), sys.controlAdj phi⟫_ℂ) := by
    have h := sys.controlChannel.inputMap_weak hu_tot 1 phi zero_le_one
    rw [sys.controlChannel_adj_eq, ← hz_eq1] at h
    refine h.trans (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
    rw [hz.2.2.1 s hs.1.le, sys.controlChannel.inputMap_add s hc_const hzK_l2]; rfl
  have h2 := stab.stateFeedback_realOperator_weak (stateFeedbackX0Op stab u0) 1 phi zero_le_one
  have hlhs : ⟪stab.stateFeedbackSemigroup.realOperator 1 (stateFeedbackX0Op stab u0) -
      stateFeedbackX0Op stab u0, (phi : X)⟫_ℂ +
      ⟪stateFeedbackStepZ stab u0 1, (phi : X)⟫_ℂ = 0 := by
    rw [← inner_add_left]
    have hzero : (stab.stateFeedbackSemigroup.realOperator 1 (stateFeedbackX0Op stab u0) -
        stateFeedbackX0Op stab u0) + stateFeedbackStepZ stab u0 1 = 0 := by
      calc (stab.stateFeedbackSemigroup.realOperator 1 (stateFeedbackX0Op stab u0) -
              stateFeedbackX0Op stab u0) + stateFeedbackStepZ stab u0 1
          = (stateFeedbackStepZ stab u0 1 +
              stab.stateFeedbackSemigroup.realOperator 1 (stateFeedbackX0Op stab u0)) -
              stateFeedbackX0Op stab u0 := by abel
        _ = 0 := by rw [stateFeedbackX0Op_id stab u0 zero_le_one, sub_self]
    rw [hzero, inner_zero_left]
  have hint_orb : IntegrableOn (fun s ↦
      stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0)) (Ioc 0 1) volume :=
    (((stab.stateFeedbackSemigroup.realOperator_continuousOn_Ici _).mono
      Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint1 : IntegrableOn (fun s ↦
      ⟪stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0),
        sys.generator.adjoint phi⟫_ℂ +
      ⟪stab.K0 (stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0)),
        sys.controlAdj phi⟫_ℂ) (Ioc 0 1) volume :=
    (integrable_inner_left hint_orb (sys.generator.adjoint phi : X)).add
      (integrable_inner_left (stab.K0.integrable_comp hint_orb) (sys.controlAdj phi))
  have hint_z : IntegrableOn (stateFeedbackStepZ stab u0) (Ioc 0 1) volume :=
    ((hz.1.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hint_u0K : IntegrableOn (fun s ↦ u0 + stab.K0 (stateFeedbackStepZ stab u0 s))
      (Ioc 0 1) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := u0)).add
      (stab.K0.integrable_comp hint_z)
  have hint2 : IntegrableOn (fun s ↦
      ⟪stateFeedbackStepZ stab u0 s, sys.generator.adjoint phi⟫_ℂ +
      ⟪u0 + stab.K0 (stateFeedbackStepZ stab u0 s), sys.controlAdj phi⟫_ℂ) (Ioc 0 1) volume :=
    (integrable_inner_left hint_z (sys.generator.adjoint phi : X)).add
      (integrable_inner_left hint_u0K (sys.controlAdj phi))
  have hsum_rhs : (∫ s in Ioc 0 1,
      (⟪stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0),
        sys.generator.adjoint phi⟫_ℂ +
      ⟪stab.K0 (stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0)),
        sys.controlAdj phi⟫_ℂ)) +
      (∫ s in Ioc 0 1,
        (⟪stateFeedbackStepZ stab u0 s, sys.generator.adjoint phi⟫_ℂ +
        ⟪u0 + stab.K0 (stateFeedbackStepZ stab u0 s), sys.controlAdj phi⟫_ℂ)) =
      ⟪stateFeedbackX0Op stab u0, sys.generator.adjoint phi⟫_ℂ +
        ⟪u0 + stab.K0 (stateFeedbackX0Op stab u0), sys.controlAdj phi⟫_ℂ := by
    rw [← integral_add hint1 hint2]
    have hcongr : ∫ s in Ioc (0 : ℝ) 1,
        ((⟪stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0),
            sys.generator.adjoint phi⟫_ℂ +
          ⟪stab.K0 (stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0)),
            sys.controlAdj phi⟫_ℂ) +
        (⟪stateFeedbackStepZ stab u0 s, sys.generator.adjoint phi⟫_ℂ +
          ⟪u0 + stab.K0 (stateFeedbackStepZ stab u0 s), sys.controlAdj phi⟫_ℂ)) =
        ∫ _ in Ioc (0 : ℝ) 1,
          (⟪stateFeedbackX0Op stab u0, sys.generator.adjoint phi⟫_ℂ +
            ⟪u0 + stab.K0 (stateFeedbackX0Op stab u0), sys.controlAdj phi⟫_ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hids := stateFeedbackX0Op_id stab u0 hs.1.le
      have hadd1 : ⟪stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0),
            sys.generator.adjoint phi⟫_ℂ +
          ⟪stateFeedbackStepZ stab u0 s, sys.generator.adjoint phi⟫_ℂ =
          ⟪stateFeedbackX0Op stab u0, sys.generator.adjoint phi⟫_ℂ := by
        rw [← inner_add_left, add_comm (stab.stateFeedbackSemigroup.realOperator s _), hids]
      have hadd2 :
          ⟪stab.K0 (stab.stateFeedbackSemigroup.realOperator s (stateFeedbackX0Op stab u0)),
            sys.controlAdj phi⟫_ℂ +
          ⟪u0 + stab.K0 (stateFeedbackStepZ stab u0 s), sys.controlAdj phi⟫_ℂ =
          ⟪u0 + stab.K0 (stateFeedbackX0Op stab u0), sys.controlAdj phi⟫_ℂ := by
        conv_rhs => rw [← hids]
        rw [map_add, inner_add_left, inner_add_left, inner_add_left]
        ring
      linear_combination hadd1 + hadd2
    rw [hcongr]
    simp
  rw [← hsum_rhs, ← h2, ← h1]
  exact hlhs.symm

private def stateFeedbackXLamOp (lambda : ℂ) : U →L[ℂ] X :=
  (ContinuousLinearMap.id ℂ X -
    lambda • LinearPMap.resolvent stab.stateFeedbackGenerator lambda) ∘L stateFeedbackX0Op stab

private theorem stateFeedbackXLamOp_weak {lambda : ℂ}
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator)
    (u0 : U) (phi : sys.generator.adjoint.domain) :
    starRingEnd ℂ lambda * ⟪stateFeedbackXLamOp stab lambda u0, (phi : X)⟫_ℂ =
      ⟪stateFeedbackXLamOp stab lambda u0, sys.generator.adjoint phi⟫_ℂ +
        ⟪u0 + stab.K0 (stateFeedbackXLamOp stab lambda u0), sys.controlAdj phi⟫_ℂ := by
  set x0 : X := stateFeedbackX0Op stab u0
  set r : X := LinearPMap.resolvent stab.stateFeedbackGenerator lambda x0
  have hr_dom : r ∈ stab.stateFeedbackGenerator.domain :=
    LinearPMap.resolvent_mem_domain hAK x0
  have hx_eq : stateFeedbackXLamOp stab lambda u0 = x0 - lambda • r := by
    simp [stateFeedbackXLamOp, x0, r]
  have hAK_r : stab.stateFeedbackGenerator ⟨r, hr_dom⟩ = lambda • r - x0 := by
    simpa [← stab.stateFeedbackGenerator_def] using LinearPMap.apply_resolvent hAK x0
  have hw_r := stab.stateFeedback_generator_weak ⟨r, hr_dom⟩ phi
  simp only [← stab.stateFeedbackGenerator_def] at hw_r
  rw [hAK_r, inner_sub_left, inner_smul_left] at hw_r
  have hw_x0 := stateFeedbackX0Op_weak stab u0 phi
  rw [hx_eq, map_sub, map_smul, inner_sub_left, inner_smul_left]
  have hK_add : u0 + (stab.K0 x0 - lambda • stab.K0 r) =
      (u0 + stab.K0 x0) - lambda • stab.K0 r := by abel
  rw [hK_add, inner_sub_left, inner_smul_left, inner_sub_left, inner_smul_left]
  linear_combination hw_x0 - starRingEnd ℂ lambda * hw_r

private theorem stateFeedback_weak_unique {lambda : ℂ}
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator)
    {u0 : U} {x_lam : X}
    (hx : ∀ phi : sys.generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪x_lam, (phi : X)⟫_ℂ =
        ⟪x_lam, sys.generator.adjoint phi⟫_ℂ + ⟪u0 + stab.K0 x_lam, sys.controlAdj phi⟫_ℂ) :
    x_lam = stateFeedbackXLamOp stab lambda u0 := by
  apply sub_eq_zero.mp
  refine stab.stateFeedback_weak_zero hAK fun phi ↦ ?_
  have h1 := hx phi
  have h2 := stateFeedbackXLamOp_weak stab hAK u0 phi
  rw [inner_add_left] at h1 h2
  rw [inner_sub_left, inner_sub_left, map_sub, inner_sub_left]
  linear_combination h1 - h2

private def transferFunPKAt (lambda : ℂ) : U →L[ℂ] Y :=
  let r0 := (exists_real_mem_resolventSet_inter_stateFeedback stab).choose
  sys.transferOp (r0 : ℂ) ∘L
    (ContinuousLinearMap.id ℂ U + stab.K0 ∘L stateFeedbackXLamOp stab lambda) +
    ((r0 : ℂ) - lambda) • (sys.obsResolvent (r0 : ℂ) ∘L stateFeedbackXLamOp stab lambda)

/-- Stabilized transfer function $P_K(\lambda) = (C_\Lambda + D K_0) R(\lambda, A + B K_0) B + D$
for $\lambda \in \rho(A + B K_0)$ (`lines 380, 606`), constructed from `FeedbackStabilizable`. -/
def transferFunPK (lambda : ℂ) : U →L[ℂ] Y := by
  classical
  exact if lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator then
    transferFunPKAt stab lambda
  else 0

/-- Weak characterization of $P_K(\lambda)$ via the unique weak solution
$x_\lambda \in D(C_\Lambda)$ to $(\lambda - A - B K_0) x_\lambda = B u_0$:
$P_K(\lambda) u_0 = (C_\Lambda + D K_0) x_\lambda + D u_0$. -/
theorem transferFunPK_spec {lambda : ℂ}
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator)
    (u0 : U) (x_lam : X)
    (hweak : ∀ phi : sys.generator.adjoint.domain,
      starRingEnd ℂ lambda * ⟪x_lam, (phi : X)⟫_ℂ =
        ⟪x_lam, sys.generator.adjoint phi⟫_ℂ +
          ⟪u0 + stab.K0 x_lam, sys.controlAdj phi⟫_ℂ) :
    ∃ hx : x_lam ∈ sys.obsLambda.domain,
      stab.transferFunPK lambda u0 =
        sys.obsLambda ⟨x_lam, hx⟩ + sys.feedthrough (stab.K0 x_lam + u0) := by
  classical
  have hx_eq : x_lam = stateFeedbackXLamOp stab lambda u0 :=
    stateFeedback_weak_unique stab hAK hweak
  subst hx_eq
  set r0 : ℝ := (exists_real_mem_resolventSet_inter_stateFeedback stab).choose
  have hspec := (exists_real_mem_resolventSet_inter_stateFeedback stab).choose_spec
  have hr0A : (r0 : ℂ) ∈ LinearPMap.resolventSet sys.generator := hspec.2.1
  set xl : X := stateFeedbackXLamOp stab lambda u0
  set y1 : X := sys.inputResolvent hr0A (u0 + stab.K0 xl)
  set y2 : X := LinearPMap.resolvent sys.generator (r0 : ℂ) (((r0 : ℂ) - lambda) • xl)
  have hdiff : xl = y1 + y2 := by
    apply sub_eq_zero.mp
    apply (@inner_self_eq_zero ℂ).mp
    obtain ⟨phi, _, hphi⟩ := sys.adjoint_shift_right_inv hr0A (xl - (y1 + y2))
    simp only [Complex.conj_ofReal] at hphi
    change ⟪xl - (y1 + y2), xl - (y1 + y2)⟫_ℂ = 0
    conv_lhs => rhs; rw [← hphi]
    rw [inner_sub_right, inner_smul_right]
    have hx1 := stateFeedbackXLamOp_weak stab hAK u0 phi
    have hy1 := sys.inputResolvent_weak hr0A (u0 + stab.K0 xl) phi
    simp only [Complex.conj_ofReal] at hy1
    have hy2_dom := LinearPMap.resolvent_mem_domain hr0A (((r0 : ℂ) - lambda) • xl)
    have hy2_adj := LinearPMap.adjoint_isFormalAdjoint sys.dense_domain phi ⟨y2, hy2_dom⟩
    rw [LinearPMap.apply_resolvent hr0A (((r0 : ℂ) - lambda) • xl),
      inner_sub_right, inner_smul_right] at hy2_adj
    have hy2_conj := congrArg (starRingEnd ℂ) hy2_adj
    simp only [map_sub, map_mul, inner_conj_symm, Complex.conj_ofReal] at hy2_conj
    have hy2' : (r0 : ℂ) * ⟪y2, (phi : X)⟫_ℂ =
        ⟪y2, sys.generator.adjoint phi⟫_ℂ + ⟪((r0 : ℂ) - lambda) • xl, (phi : X)⟫_ℂ := by
      linear_combination -hy2_conj
    simp only [inner_sub_left]
    have hsmul : ⟪((r0 : ℂ) - lambda) • xl, (phi : X)⟫_ℂ =
        ((r0 : ℂ) - starRingEnd ℂ lambda) * ⟪xl, (phi : X)⟫_ℂ := by
      rw [inner_smul_left, map_sub, Complex.conj_ofReal]
    rw [hsmul] at hy2'
    rw [inner_add_left, inner_add_left]
    linear_combination hx1 - hy1 - hy2'
  obtain ⟨hy1_dom, htr⟩ := sys.transferOp_spec hr0A (u0 + stab.K0 xl) y1
    (sys.inputResolvent_weak hr0A _)
  have hy2_dom : y2 ∈ sys.obsLambda.domain :=
    sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hr0A _)
  have hx_dom : xl ∈ sys.obsLambda.domain := by
    rw [hdiff]; exact sys.obsLambda.domain.add_mem hy1_dom hy2_dom
  refine ⟨hx_dom, ?_⟩
  simp only [transferFunPK, hAK, ↓reduceIte]
  simp only [transferFunPKAt, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_apply]
  have hobs2 : ((r0 : ℂ) - lambda) • sys.obsResolvent (r0 : ℂ) xl =
      sys.obsLambda ⟨y2, hy2_dom⟩ := by
    have h1 := sys.obsResolvent_spec hr0A xl
    have hres : LinearPMap.resolvent sys.generator (r0 : ℂ) (((r0 : ℂ) - lambda) • xl) =
        ((r0 : ℂ) - lambda) • LinearPMap.resolvent sys.generator (r0 : ℂ) xl :=
      map_smul _ _ _
    have hsub : (⟨y2, hy2_dom⟩ : sys.obsLambda.domain) =
        ((r0 : ℂ) - lambda) • ⟨LinearPMap.resolvent sys.generator (r0 : ℂ) xl,
          sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hr0A xl)⟩ :=
      Subtype.ext hres
    rw [h1, hsub, sys.obsLambda.map_smul]
    simp only [← sys.generator_def]
  have hx_sum : (⟨xl, hx_dom⟩ : sys.obsLambda.domain) = ⟨y1, hy1_dom⟩ + ⟨y2, hy2_dom⟩ :=
    Subtype.ext hdiff
  rw [htr, hobs2, hx_sum, sys.obsLambda.map_add, add_comm u0 (stab.K0 xl)]
  abel

end FeedbackStabilizable

/-! ### 4. Open-Loop Perturbation Operator $G_K(\lambda)$ and Invertibility of $I - G_K(\lambda)$ -/

/-- Transfer function $G_K(\lambda) := K_0 R(\lambda, A_{-1}) B \in \mathcal{L}(U, U)$ of
$(A, B, K_0, 0)$ (`line 703`). -/
def transferFunGK {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator) : U →L[ℂ] U :=
  stab.K0 ∘L sys.inputResolvent hA

/-- Constructive continuous linear equivalence $I - G_K(\lambda) : U \simeq_L U$ for every
$\lambda \in \rho(A) \cap \rho(A + B K_0)$, with explicit inverse
$(I - G_K(\lambda))^{-1} = I + K_0 R(\lambda, A + B K_0) B$ (`line 700`). -/
def oneSubTransferFunGKEquiv {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (_hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) :
    U ≃L[ℂ] U :=
  ContinuousLinearEquiv.equivOfInverse
    (1 - transferFunGK stab hA)
    (1 + stab.K0 ∘L FeedbackStabilizable.stateFeedbackXLamOp stab lambda)
    (fun v ↦ by
      set u0 : U := (1 - transferFunGK stab hA) v
      have hweak : ∀ phi : sys.generator.adjoint.domain,
          starRingEnd ℂ lambda * ⟪sys.inputResolvent hA v, (phi : X)⟫_ℂ =
            ⟪sys.inputResolvent hA v, sys.generator.adjoint phi⟫_ℂ +
              ⟪u0 + stab.K0 (sys.inputResolvent hA v), sys.controlAdj phi⟫_ℂ := fun phi ↦ by
        have hu : u0 + stab.K0 (sys.inputResolvent hA v) = v := by
          simp [u0, transferFunGK]
        rw [hu]
        exact sys.inputResolvent_weak hA v phi
      have heq := FeedbackStabilizable.stateFeedback_weak_unique stab _hAK hweak
      change u0 + stab.K0 (FeedbackStabilizable.stateFeedbackXLamOp stab lambda u0) = v
      rw [← heq]
      simp only [u0, sub_apply, one_apply_eq_self, transferFunGK, ContinuousLinearMap.comp_apply]
      abel)
    (fun u0 ↦ by
      set v : U := (1 + stab.K0 ∘L FeedbackStabilizable.stateFeedbackXLamOp stab lambda) u0
      have hinp_eq : sys.inputResolvent hA v =
          FeedbackStabilizable.stateFeedbackXLamOp stab lambda u0 := by
        apply sub_eq_zero.mp
        apply (@inner_self_eq_zero ℂ).mp
        set d := sys.inputResolvent hA v - FeedbackStabilizable.stateFeedbackXLamOp stab lambda u0
        obtain ⟨phi, _, hphi⟩ := sys.adjoint_shift_right_inv hA d
        change ⟪d, d⟫_ℂ = 0
        conv_lhs => rhs; rw [← hphi]
        rw [inner_sub_right, inner_smul_right]
        have h1 := sys.inputResolvent_weak hA v phi
        have h2 := FeedbackStabilizable.stateFeedbackXLamOp_weak stab _hAK u0 phi
        have hv : v = u0 + stab.K0 (FeedbackStabilizable.stateFeedbackXLamOp stab lambda u0) := rfl
        rw [hv] at h1
        rw [inner_sub_left, inner_sub_left, hv]
        linear_combination h1 - h2
      change v - transferFunGK stab hA v = u0
      simp only [transferFunGK, ContinuousLinearMap.comp_apply, hinp_eq]
      change (u0 + stab.K0 (FeedbackStabilizable.stateFeedbackXLamOp stab lambda u0)) -
        stab.K0 (FeedbackStabilizable.stateFeedbackXLamOp stab lambda u0) = u0
      abel)

@[simp] theorem transferFunGK_apply {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator) (v : U) :
    transferFunGK stab hA v = stab.K0 (sys.inputResolvent hA v) := by rfl

@[simp] theorem oneSubTransferFunGKEquiv_apply {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) (v : U) :
    oneSubTransferFunGKEquiv stab hA hAK v = (1 - transferFunGK stab hA) v := by rfl

@[simp] theorem oneSubTransferFunGKEquiv_toContinuousLinearMap {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) :
    (oneSubTransferFunGKEquiv stab hA hAK : U →L[ℂ] U) = 1 - transferFunGK stab hA :=
  ContinuousLinearMap.ext fun v ↦ oneSubTransferFunGKEquiv_apply stab hA hAK v

theorem isUnit_one_sub_transferFunGK {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) :
    IsUnit (1 - transferFunGK stab hA) :=
  ⟨⟨1 - transferFunGK stab hA, 1 + stab.K0 ∘L FeedbackStabilizable.stateFeedbackXLamOp stab lambda,
    ContinuousLinearMap.ext fun u0 ↦ (oneSubTransferFunGKEquiv stab hA hAK).apply_symm_apply u0,
    ContinuousLinearMap.ext fun v ↦ (oneSubTransferFunGKEquiv stab hA hAK).symm_apply_apply v⟩, rfl⟩
end StateFeedbackDerived

/-- Absence of transmission zeros at $\{\pm i\omega_k\}_{k=0}^q$ and $m \ge p$
(`Assumption 2.3`, lines 348–357): for finite-dimensional input and output
spaces $U = \mathbb{C}^m$ and $Y = \mathbb{C}^p$, $p \le m$ and the stabilized transfer function
$P_K(\pm i\omega_k) \in \mathcal{L}(U, Y)$ is surjective (has full row rank $p$) for every
$k \in \{0, \dots, q\}$. -/
structure NoTransmissionZeros {X : Type*} {m p q : ℕ}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {sys : RegularLinearSystem X (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin p))}
    (stab : FeedbackStabilizable sys) (ω : ExosystemFrequencies q) : Prop where
  /-- At least as many inputs as outputs: $p \le m$. -/
  outputs_le_inputs : p ≤ m
  /-- $P_K(i\omega_k)$ is surjective (has full row rank $p$) for every $k \in \{0, \dots, q\}$. -/
  surjective_pos : ∀ k : Fin (q + 1),
    Function.Surjective (stab.transferFunPK ((ω.freq k : ℂ) * Complex.I))
  /-- $P_K(-i\omega_k)$ is surjective (has full row rank $p$) for every $k \in \{0, \dots, q\}$. -/
  surjective_neg : ∀ k : Fin (q + 1),
    Function.Surjective (stab.transferFunPK (-((ω.freq k : ℂ) * Complex.I)))
end Papers.arxiv_2203_09871
