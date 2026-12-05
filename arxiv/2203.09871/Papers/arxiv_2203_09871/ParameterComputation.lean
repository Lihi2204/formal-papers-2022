module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v1),
   https://arxiv.org/abs/2203.09871v1, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.AdmissiblePerturbation
public import Papers.arxiv_2203_09871.RegularSystem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Sylvester

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Computing the Controller Parameters for Robust Regulation of PDEs

Formalization of Section 4 of Paunonen and Humaloja (2022), *On Robust Regulation of PDEs:
from Abstract Methods to PDE Controllers* (`arXiv:2203.09871v1`):
- **Subsection 4.1**: augmented state-feedback transfer function
  $[P_K(\lambda), P_{KI}(\lambda)]$, harmonic steady-state characterization
  $y_0 = P_K(i\omega) u_0 + P_{KI}(i\omega) \psi_0$, weak Laplace characterization against
  $D(A^*)$, abstract Boundary Control System boundary value problem (`Remark 4.1`,
  `\eqref{eq:PKBVP}`), and the Sylvester equation
  $G_1 H_K = H_K (A + B K_0) + G_2 (C_\Lambda + D K_0)$ on $D(A + B K_0)$ (`Remark 4.2`).
- **Subsection 4.2**: reduction to open-loop resolvents via
  $G_K(\lambda) = K_0 R(\lambda, A_{-1}) B$, Woodbury resolvent perturbation identity, formulas
  $P_K(\lambda) u_0 = P(\lambda)(I - G_K(\lambda))^{-1} u_0$ and
  $P_{KI}(\lambda) \psi_0 = C_\Lambda R(\lambda, A) \psi_0 + P_K(\lambda) K_0 R(\lambda, A) \psi_0$,
  and the extended open-loop transfer matrix (`\eqref{eq:ContrParExtSys}`).
- **Subsection 4.3**: perturbed feedback gain
  $\tilde{K} = [\tilde{K}_1, K_0 + \tilde{K}_1 \tilde{H}_K]$, closed-loop perturbation splitting
  $\tilde{A}_e = A_e + \begin{bmatrix} B \\ \mathcal{G}_2 D \end{bmatrix} [0, \tilde{K} - K]$,
  operator-norm bound $\|\tilde{K} - K\| \le \|\tilde{K}_1 - K_1\|(1 + \|H_K\|) +
  \|\tilde{K}_1\|\|\tilde{H}_K - H_K\|$, and finite-rank orthonormal-basis truncation
  $H_K^N \to H_K$.

## Main declarations

- `RegularLinearSystem.withAdditionalStateInput`, `FeedbackStabilizable.augmentedTransferFun`,
  `FeedbackStabilizable.IsWeakLaplaceState`, `FeedbackStabilizable.harmonic_weak_integral_iff`,
  `FeedbackStabilizable.harmonic_steady_state_output`.
- `BoundaryControlSystem`, `BoundaryControlSystem.IsStaticBVP`,
  `BoundaryControlSystem.isStaticBVP_output_conj`, `BoundaryControlSystem.isStaticBVP_output`.
- `ProductInternalModelSpace`, `internalModelG1`, `internalModelG2`, `internalModelHK`,
  `internalModelHK_sylvester_on_domain`, `internalModelHK_sylvesterEquation_ofBounded`.
- `RegularLinearSystem.inputResolvent`, `transferFunGK`,
  `resolvent_stateFeedback_perturbation_real`,
  `transferFunPK_eq_transferFun_comp_inv`,
  `transferFunPKI_eq_obsResolvent_add_transferFunPK_of_woodbury`,
  `transferFunPKI_eq_obsResolvent_add_transferFunPK_real`, `extendedOpenLoopTransferFun`.
- `assembledFeedbackGain`, `closedLoopPerturbationOp`, `closedLoop_perturbation_splitting`,
  `norm_assembledFeedbackGain_sub_le`, `exists_delta_norm_assembledFeedbackGain_sub_lt`,
  `approxFiniteRankOp`, `tendsto_norm_approxFiniteRankOp_sub`, `approxPKI`, `approxHK`,
  `tendsto_norm_approxHK_sub`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v1`):
- Subsection 4.1 (`\label{sec:ContrParGeneral}`, `Fig. 1`, `lines 601–654`):
  `RegularLinearSystem.withAdditionalStateInput`, `FeedbackStabilizable.augmentedTransferFun`,
  `FeedbackStabilizable.harmonic_weak_integral_iff`,
  `FeedbackStabilizable.harmonic_steady_state_output`.
- Remark 4.1 (`\label{rem:ContrParamBCS}`, `\eqref{eq:PKBVP}`, `lines 658–679`):
  `BoundaryControlSystem`, `BoundaryControlSystem.isStaticBVP_output_conj`,
  `BoundaryControlSystem.isStaticBVP_output`.
- Remark 4.2 (`lines 683–691`): `internalModelHK_sylvester_on_domain`,
  `internalModelHK_sylvesterEquation_ofBounded`.
- Subsection 4.2 (`\label{sec:ContrParPertForm}`, `\eqref{eq:ContrParExtSys}`, `lines 693–718`):
  `transferFunGK`, `resolvent_stateFeedback_perturbation`,
  `transferFunPK_eq_transferFun_comp_inv`,
  `transferFunPKI_eq_obsResolvent_add_transferFunPK`, `extendedOpenLoopTransferFun`.
- Subsection 4.3 (`\label{sec:ContrParNumerical}`, `lines 723–750`):
  `closedLoop_perturbation_splitting`, `norm_assembledFeedbackGain_sub_le`,
  `exists_delta_norm_assembledFeedbackGain_sub_lt`, `approxHK`, `tendsto_norm_approxHK_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Augmented State-Feedback System and Harmonic Steady States (Subsection 4.1) -/

section GeneralTransferApproach

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The original system `(A, [B, I], C, [D, 0])` with an additional distributed state input
$\psi(t) \in X$ (`Fig. 1`). -/
def RegularLinearSystem.withAdditionalStateInput (sys : RegularLinearSystem X U Y) :
    PlantWithDisturbance X U X Y where
  toRegularLinearSystem := sys
  distControlAdj := (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint.domain.subtype
  distFeedthrough := 0
  distChannel := AdmissibleControlOperator.ofBounded sys (ContinuousLinearMap.id ℂ X) 0
  distChannel_adj_eq := by
    refine LinearMap.ext fun phi ↦ ?_
    change (ContinuousLinearMap.id ℂ X).adjoint (phi : X) = (phi : X)
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  distChannel_feedthrough_eq := rfl

@[simp]
theorem RegularLinearSystem.withAdditionalStateInput_distControlAdj
    (sys : RegularLinearSystem X U Y) (phi : sys.generator.adjoint.domain) :
    sys.withAdditionalStateInput.distControlAdj phi = (phi : X) :=
  rfl

@[simp]
theorem RegularLinearSystem.withAdditionalStateInput_distFeedthrough
    (sys : RegularLinearSystem X U Y) :
    sys.withAdditionalStateInput.distFeedthrough = 0 :=
  rfl

/-- The augmented closed-loop transfer function $[P_K(\lambda), P_{KI}(\lambda)] \in
\mathcal{L}(U \times X, Y)$ of $(A + B K_0, [B, I], C + D K_0, [D, 0])$ (`lines 606–611`). -/
def FeedbackStabilizable.augmentedTransferFun {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (lambda : ℂ) : (U × X) →L[ℂ] Y :=
  stab.transferFunPK lambda ∘L ContinuousLinearMap.fst ℂ U X +
    stab.transferFunPKI lambda ∘L ContinuousLinearMap.snd ℂ U X

@[simp]
theorem FeedbackStabilizable.augmentedTransferFun_apply {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (lambda : ℂ) (p : U × X) :
    stab.augmentedTransferFun lambda p =
      stab.transferFunPK lambda p.1 + stab.transferFunPKI lambda p.2 :=
  rfl

theorem FeedbackStabilizable.augmentedTransferFun_inl {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (lambda : ℂ) (u0 : U) :
    stab.augmentedTransferFun lambda (u0, 0) = stab.transferFunPK lambda u0 := by
  simp

theorem FeedbackStabilizable.augmentedTransferFun_inr {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (lambda : ℂ) (psi0 : X) :
    stab.augmentedTransferFun lambda (0, psi0) = stab.transferFunPKI lambda psi0 := by
  simp

/-- Weak Laplace equation for the state-feedback system with additional distributed input
(`lines 648–654`):
$\lambda \langle x_0, \phi \rangle = \langle x_0, A^* \phi \rangle +
\langle u_0 + K_0 x_0, B^* \phi \rangle + \langle \psi_0, \phi \rangle$ for all
$\phi \in D(A^*)$. -/
def FeedbackStabilizable.IsWeakLaplaceState {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (lambda : ℂ) (u0 : U) (psi0 : X) (x0 : X) : Prop :=
  ∀ phi : sys.generator.adjoint.domain,
    lambda * ⟪x0, (phi : X)⟫_ℂ =
      ⟪x0, sys.generator.adjoint phi⟫_ℂ +
        ⟪u0 + stab.K0 x0, sys.controlAdj phi⟫_ℂ + ⟪psi0, (phi : X)⟫_ℂ

theorem FeedbackStabilizable.isWeakLaplaceState_iff {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (lambda : ℂ) (u0 : U) (psi0 : X) (x0 : X) :
    stab.IsWeakLaplaceState lambda u0 psi0 x0 ↔
      ∀ phi : sys.generator.adjoint.domain,
        lambda * ⟪x0, (phi : X)⟫_ℂ =
          ⟪x0, sys.generator.adjoint phi⟫_ℂ +
            ⟪u0 + stab.K0 x0, sys.controlAdj phi⟫_ℂ + ⟪psi0, (phi : X)⟫_ℂ :=
  Iff.rfl

private theorem integral_cexp_neg_I_mul (ω t : ℝ) :
    (∫ s in (0 : ℝ)..t, Complex.exp (-((ω : ℂ) * Complex.I * (s : ℂ)))) *
        (-((ω : ℂ) * Complex.I)) =
      Complex.exp (-((ω : ℂ) * Complex.I * (t : ℂ))) - 1 := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ Complex.exp (-((ω : ℂ) * Complex.I * (r : ℂ))))
        (Complex.exp (-((ω : ℂ) * Complex.I * (s : ℂ))) * (-((ω : ℂ) * Complex.I))) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ ↦ ((ω : ℂ) * Complex.I) * (r : ℂ))
        ((ω : ℂ) * Complex.I) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul ((ω : ℂ) * Complex.I)
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp s h1.neg
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp (-((ω : ℂ) * Complex.I * (s : ℂ))) * (-((ω : ℂ) * Complex.I)))
      volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Weak Laplace characterization (`lines 648–654`): the harmonic state $x(t) = e^{i\omega t} x_0$
satisfies the weak integral equation of `(A, [B, I], C, [D, 0])` under state feedback
$u(t) = e^{i\omega t}(K_0 x_0 + u_0)$ and $\psi(t) = e^{i\omega t} \psi_0$ if and only if
$x_0$ solves the weak Laplace equation against all $\phi \in D(A^*)$ (with conjugate scalar
$\overline{i\omega} = -i\omega$ matching Mathlib's first-slot conjugate-linear inner product). -/
theorem FeedbackStabilizable.harmonic_weak_integral_iff {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (ω : ℝ) (u0 : U) (psi0 : X) (x0 : X) :
    (∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      ⟪Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ)) • x0 - x0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ)) • x0, sys.generator.adjoint phi⟫_ℂ +
            ⟪Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ)) • (stab.K0 x0 + u0),
              sys.controlAdj phi⟫_ℂ +
            ⟪Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ)) • psi0, (phi : X)⟫_ℂ)) ↔
      stab.IsWeakLaplaceState (starRingEnd ℂ ((ω : ℂ) * Complex.I)) u0 psi0 x0 := by
  have hstar : ∀ s : ℝ,
      starRingEnd ℂ (Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ))) =
        Complex.exp (-((ω : ℂ) * Complex.I * (s : ℂ))) := by
    intro s; rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
  have hrhs_eq : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      (∫ s in Ioc 0 t,
        (⟪Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ)) • x0, sys.generator.adjoint phi⟫_ℂ +
          ⟪Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ)) • (stab.K0 x0 + u0),
            sys.controlAdj phi⟫_ℂ +
          ⟪Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ)) • psi0, (phi : X)⟫_ℂ)) =
        (∫ s in (0 : ℝ)..t, Complex.exp (-((ω : ℂ) * Complex.I * (s : ℂ)))) *
          (⟪x0, sys.generator.adjoint phi⟫_ℂ +
            ⟪u0 + stab.K0 x0, sys.controlAdj phi⟫_ℂ + ⟪psi0, (phi : X)⟫_ℂ) := by
    intro t phi ht
    rw [← intervalIntegral.integral_of_le ht]
    have hfun : (fun s : ℝ ↦
        ⟪Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ)) • x0, sys.generator.adjoint phi⟫_ℂ +
          ⟪Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ)) • (stab.K0 x0 + u0),
            sys.controlAdj phi⟫_ℂ +
          ⟪Complex.exp ((ω : ℂ) * Complex.I * (s : ℂ)) • psi0, (phi : X)⟫_ℂ) =
        (fun s : ℝ ↦ Complex.exp (-((ω : ℂ) * Complex.I * (s : ℂ))) *
          (⟪x0, sys.generator.adjoint phi⟫_ℂ +
            ⟪u0 + stab.K0 x0, sys.controlAdj phi⟫_ℂ + ⟪psi0, (phi : X)⟫_ℂ)) := by
      ext s; simp only [inner_smul_left, hstar, add_comm u0 (stab.K0 x0)]; ring
    rw [hfun, intervalIntegral.integral_mul_const]
  have hlhs_eq : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain),
      ⟪Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ)) • x0 - x0, (phi : X)⟫_ℂ =
        (Complex.exp (-((ω : ℂ) * Complex.I * (t : ℂ))) - 1) * ⟪x0, (phi : X)⟫_ℂ := by
    intro t phi
    have hsub : Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ)) • x0 - x0 =
        (Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ)) - 1) • x0 := by rw [sub_smul, one_smul]
    rw [hsub, inner_smul_left, map_sub, map_one, hstar]
  have hlam : starRingEnd ℂ ((ω : ℂ) * Complex.I) = -((ω : ℂ) * Complex.I) := by
    simp [mul_comm]
  constructor
  · intro hweak phi
    rw [hlam]
    by_cases hω : ω = 0
    · subst hω; have h1 := hweak 1 phi zero_le_one
      rw [hlhs_eq, hrhs_eq 1 phi zero_le_one] at h1; simp at h1; simpa using h1
    · set t0 : ℝ := Real.pi / |ω|
      have ht0_pos : 0 < t0 := div_pos Real.pi_pos (abs_pos.mpr hω)
      have ht0 := hweak t0 phi ht0_pos.le
      rw [hlhs_eq, hrhs_eq t0 phi ht0_pos.le] at ht0
      have hmul := congrArg (· * (-((ω : ℂ) * Complex.I))) ht0
      have hcalc : (∫ s in (0 : ℝ)..t0, Complex.exp (-((ω : ℂ) * Complex.I * (s : ℂ)))) *
          (⟪x0, sys.generator.adjoint phi⟫_ℂ +
            ⟪u0 + stab.K0 x0, sys.controlAdj phi⟫_ℂ + ⟪psi0, (phi : X)⟫_ℂ) *
          (-((ω : ℂ) * Complex.I)) =
          (Complex.exp (-((ω : ℂ) * Complex.I * (t0 : ℂ))) - 1) *
            (⟪x0, sys.generator.adjoint phi⟫_ℂ +
              ⟪u0 + stab.K0 x0, sys.controlAdj phi⟫_ℂ + ⟪psi0, (phi : X)⟫_ℂ) := by
        calc
          _ = ((∫ s in (0 : ℝ)..t0, Complex.exp (-((ω : ℂ) * Complex.I * (s : ℂ)))) *
                (-((ω : ℂ) * Complex.I))) *
              (⟪x0, sys.generator.adjoint phi⟫_ℂ +
                ⟪u0 + stab.K0 x0, sys.controlAdj phi⟫_ℂ + ⟪psi0, (phi : X)⟫_ℂ) := by ring
          _ = _ := by rw [integral_cexp_neg_I_mul]
      rw [hcalc] at hmul
      have hexp_ne : Complex.exp (-((ω : ℂ) * Complex.I * (t0 : ℂ))) - 1 ≠ 0 := by
        rw [sub_ne_zero, ne_eq, Complex.exp_eq_one_iff]
        rintro ⟨n, hn⟩
        have him : -(ω * t0) = (n : ℝ) * (2 * Real.pi) := by
          simpa using congrArg Complex.im hn
        have hprod : ω * t0 = ω / |ω| * Real.pi := by simp only [t0]; ring
        rw [hprod] at him
        rcases lt_or_gt_of_ne hω with hlt | hgt
        · rw [abs_of_neg hlt, div_neg_self hω] at him
          have hn' : ((1 : ℤ) : ℝ) * Real.pi = ((2 * n : ℤ) : ℝ) * Real.pi := by
            push_cast; linarith
          have h2n : (1 : ℤ) = 2 * n := Int.cast_injective (mul_right_cancel₀ Real.pi_pos.ne' hn')
          omega
        · rw [abs_of_pos hgt, div_self hω] at him
          have hn' : ((-1 : ℤ) : ℝ) * Real.pi = ((2 * n : ℤ) : ℝ) * Real.pi := by
            push_cast; linarith
          have h2n : (-1 : ℤ) = 2 * n := Int.cast_injective (mul_right_cancel₀ Real.pi_pos.ne' hn')
          omega
      exact mul_left_cancel₀ hexp_ne (by linear_combination hmul)
  · intro hlap t phi ht
    rw [hlhs_eq, hrhs_eq t phi ht]
    have hphi := hlap phi
    rw [hlam] at hphi
    rw [← hphi, ← mul_assoc, integral_cexp_neg_I_mul]

/-- The resolvent vector $x_2 = R(\lambda, A_K) \psi_0 \in D(A_K) \subseteq D(C_\Lambda)$ solves
the weak Laplace equation for $u_0 = 0$ and yields steady-state output $P_{KI}(\lambda) \psi_0$. -/
theorem FeedbackStabilizable.resolvent_stateFeedback_weakLaplace
    {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) (psi0 : X) :
    stab.IsWeakLaplaceState (starRingEnd ℂ lambda) 0 psi0
      (LinearPMap.resolvent stab.stateFeedbackGenerator lambda psi0) := by
  intro phi
  set x2 : X := LinearPMap.resolvent stab.stateFeedbackGenerator lambda psi0
  have hx2 : x2 ∈ stab.stateFeedbackGenerator.domain :=
    LinearPMap.resolvent_mem_domain hlambda psi0
  have hweak := stab.stateFeedback_generator_weak ⟨x2, hx2⟩ phi
  have hres : stab.stateFeedbackGenerator ⟨x2, hx2⟩ = lambda • x2 - psi0 :=
    LinearPMap.apply_resolvent hlambda psi0
  simp only [← stab.stateFeedbackGenerator_def] at hweak
  rw [hres, inner_sub_left, inner_smul_left] at hweak
  simp only [zero_add]
  linear_combination hweak

/-- **Harmonic steady-state theorem (`lines 635–643`)**: for $u_0 \in U$, $\psi_0 \in X$, and
$\omega \in \mathbb{R}$, combining the input response $x_1$ and $x_2 = R(i\omega, A_K) \psi_0$
yields $x_0 = x_1 + x_2 \in D(C_\Lambda)$ with harmonic steady-state output
$y_0 = C_\Lambda x_0 + D(K_0 x_0 + u_0) = P_K(i\omega) u_0 + P_{KI}(i\omega) \psi_0$. -/
theorem FeedbackStabilizable.harmonic_steady_state_output
    {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys) (ω : ℝ)
    (u0 : U) (psi0 : X) {x1 : X}
    (hx1 : stab.IsWeakLaplaceState (starRingEnd ℂ ((ω : ℂ) * Complex.I)) u0 0 x1) :
    let x2 : X := LinearPMap.resolvent stab.stateFeedbackGenerator
      ((ω : ℂ) * Complex.I) psi0
    let x0 : X := x1 + x2
    ∃ hx0 : x0 ∈ sys.obsLambda.domain,
      sys.obsLambda ⟨x0, hx0⟩ + sys.feedthrough (stab.K0 x0 + u0) =
        stab.transferFunPK ((ω : ℂ) * Complex.I) u0 +
          stab.transferFunPKI ((ω : ℂ) * Complex.I) psi0 := by
  have hω : (ω : ℂ) * Complex.I ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator :=
    stab.imaginary_mem_resolventSet_stateFeedback ω
  obtain ⟨hx1_dom, hPK⟩ := stab.transferFunPK_spec hω u0 x1 (fun phi ↦ by
    have h := hx1 phi; simp only [inner_zero_left, add_zero] at h; exact h)
  set x2 : X := LinearPMap.resolvent stab.stateFeedbackGenerator ((ω : ℂ) * Complex.I) psi0
  have hx2_dom : x2 ∈ sys.obsLambda.domain :=
    stab.stateFeedback_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hω psi0)
  refine ⟨sys.obsLambda.domain.add_mem hx1_dom hx2_dom, ?_⟩
  have hsub : (⟨x1 + x2, sys.obsLambda.domain.add_mem hx1_dom hx2_dom⟩ : sys.obsLambda.domain) =
      ⟨x1, hx1_dom⟩ + ⟨x2, hx2_dom⟩ := rfl
  rw [hsub, LinearPMap.map_add, stab.transferFunPKI_spec hω psi0, hPK]
  simp only [← stab.stateFeedbackGenerator_def]
  have hfeed : stab.K0 (x1 + x2) + u0 = (stab.K0 x1 + u0) + stab.K0 x2 := by
    rw [map_add]; abel
  rw [hfeed, map_add]; abel

/-- Pure distributed-input harmonic steady state ($u_0 = 0$): $x_0 = R(i\omega, A_K) \psi_0 \in
D(A_K) \subseteq D(C_\Lambda)$ yields steady-state output $y_0 = P_{KI}(i\omega) \psi_0$. -/
theorem FeedbackStabilizable.steady_state_output_of_stateInput
    {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys) (ω : ℝ) (psi0 : X) :
    let x0 : X := LinearPMap.resolvent stab.stateFeedbackGenerator
      ((ω : ℂ) * Complex.I) psi0
    ∃ hx0 : x0 ∈ sys.obsLambda.domain,
      sys.obsLambda ⟨x0, hx0⟩ + sys.feedthrough (stab.K0 x0) =
        stab.transferFunPKI ((ω : ℂ) * Complex.I) psi0 := by
  have hω := stab.imaginary_mem_resolventSet_stateFeedback ω
  refine ⟨stab.stateFeedback_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hω psi0), ?_⟩
  rw [stab.transferFunPKI_spec hω psi0]
  simp only [← stab.stateFeedbackGenerator_def]

end GeneralTransferApproach

/-! ### 2. Abstract Boundary Control Systems (`Remark 4.1`, `\eqref{eq:PKBVP}`) -/

section BoundaryControlSystem

variable {X U U_d Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Abstract Boundary Control System $(\mathcal{A}, \mathcal{B}, \mathcal{B}_d, \mathcal{C})$
(`Remark 4.1`, lines 660–679) realizing a plant
`(A, [B, B_d], C, [D, D_d])` via a formal differential operator $\mathcal{A}$, boundary trace
operators $\mathcal{B}, \mathcal{B}_d$, boundary observation $\mathcal{C}$, and Green's
integration-by-parts identity. -/
structure BoundaryControlSystem (plant : PlantWithDisturbance X U U_d Y) where
  /-- Differential operator $\mathcal{A} : D(\mathcal{A}) \subset X \to X$. -/
  diffOp : X →ₗ.[ℂ] X
  /-- Control boundary trace operator $\mathcal{B} : D(\mathcal{A}) \to U$. -/
  controlTrace : diffOp.domain →ₗ[ℂ] U
  /-- Disturbance boundary trace operator $\mathcal{B}_d : D(\mathcal{A}) \to U_d$. -/
  distTrace : diffOp.domain →ₗ[ℂ] U_d
  /-- Boundary/trace observation operator $\mathcal{C} : D(\mathcal{A}) \to Y$. -/
  obsTrace : diffOp.domain →ₗ[ℂ] Y
  /-- $D(A) = \{x \in D(\mathcal{A}) \mid \mathcal{B} x = 0 \land \mathcal{B}_d x = 0\}$. -/
  domain_A_eq : ∀ x : diffOp.domain,
    (x : X) ∈ plant.generator.domain ↔ controlTrace x = 0 ∧ distTrace x = 0
  /-- $A$ is the restriction of $\mathcal{A}$ to $\ker(\mathcal{B}) \cap \ker(\mathcal{B}_d)$. -/
  apply_A_eq : ∀ (x : diffOp.domain) (hx : (x : X) ∈ plant.generator.domain),
    plant.generator ⟨(x : X), hx⟩ = diffOp x
  /-- Elements of $D(\mathcal{A})$ with $\mathcal{B}_d x = 0$ lie in $D(C_\Lambda)$. -/
  obs_domain_of_distTrace_zero : ∀ x : diffOp.domain,
    distTrace x = 0 → (x : X) ∈ plant.obsLambda.domain
  /-- On $\ker(\mathcal{B}_d)$, $\mathcal{C} x = C_\Lambda x + D(\mathcal{B} x)$. -/
  obs_eq_of_distTrace_zero : ∀ (x : diffOp.domain) (hbd : distTrace x = 0),
    obsTrace x =
      plant.obsLambda ⟨(x : X), obs_domain_of_distTrace_zero x hbd⟩ +
        plant.feedthrough (controlTrace x)
  /-- Abstract Green's integration-by-parts identity on $D(\mathcal{A}) \times D(A^*)$:
  $\langle \mathcal{A} x, \phi \rangle = \langle x, A^* \phi \rangle +
  \langle \mathcal{B} x, B^* \phi \rangle + \langle \mathcal{B}_d x, B_d^* \phi \rangle$. -/
  greens_identity : ∀ (x : diffOp.domain) (phi : plant.generator.adjoint.domain),
    ⟪diffOp x, (phi : X)⟫_ℂ =
      ⟪(x : X), plant.generator.adjoint phi⟫_ℂ +
        ⟪controlTrace x, plant.controlAdj phi⟫_ℂ +
        ⟪distTrace x, plant.distControlAdj phi⟫_ℂ

namespace BoundaryControlSystem

variable {plant : PlantWithDisturbance X U U_d Y} (bcs : BoundaryControlSystem plant)

/-- Static boundary value problem `\eqref{eq:PKBVP}` (`lines 671–675`) for
$x_0 \in D(\mathcal{A})$: $(i\omega - \mathcal{A}) x_0 = \psi_0$,
$\mathcal{B} x_0 = K_0 x_0 + u_0$, $\mathcal{B}_d x_0 = 0$. -/
def IsStaticBVP (stab : FeedbackStabilizable plant.toRegularLinearSystem)
    (ω : ℝ) (u0 : U) (psi0 : X) (x0 : bcs.diffOp.domain) : Prop :=
  ((ω : ℂ) * Complex.I) • (x0 : X) - bcs.diffOp x0 = psi0 ∧
    bcs.controlTrace x0 = stab.K0 (x0 : X) + u0 ∧
    bcs.distTrace x0 = 0

/-- By Green's identity, any solution $x_0 \in D(\mathcal{A})$ of the static BVP
`\eqref{eq:PKBVP}` satisfies the weak Laplace identity against all $\phi \in D(A^*)$. -/
theorem isStaticBVP_weakLaplace
    {stab : FeedbackStabilizable plant.toRegularLinearSystem}
    {ω : ℝ} {u0 : U} {psi0 : X} {x0 : bcs.diffOp.domain}
    (hbvp : bcs.IsStaticBVP stab ω u0 psi0 x0) :
    stab.IsWeakLaplaceState (starRingEnd ℂ ((ω : ℂ) * Complex.I)) u0 psi0 (x0 : X) := by
  intro phi
  obtain ⟨hpde, hbc1, hbc2⟩ := hbvp
  have hgreen := bcs.greens_identity x0 phi
  have hdiff : bcs.diffOp x0 = ((ω : ℂ) * Complex.I) • (x0 : X) - psi0 :=
    eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp hpde).symm
  rw [hdiff, hbc1, hbc2, inner_zero_left, add_zero, inner_sub_left,
    inner_smul_left] at hgreen
  have hcomm : stab.K0 (x0 : X) + u0 = u0 + stab.K0 (x0 : X) := add_comm _ _
  rw [hcomm] at hgreen
  linear_combination hgreen

/-- **Remark 4.1 (`\label{rem:ContrParamBCS}`, lines 668–678)**: if $x_0 \in D(\mathcal{A})$ solves
the boundary value problem `(i\omega - \mathcal{A}) x_0 = \psi_0`,
$\mathcal{B} x_0 = K_0 x_0 + u_0$, $\mathcal{B}_d x_0 = 0$, then
$y_0 = \mathcal{C} x_0 = P_K(i\omega) u_0 + P_{KI}(i\omega) \psi_0$. -/
theorem isStaticBVP_output
    {stab : FeedbackStabilizable plant.toRegularLinearSystem}
    {ω : ℝ} {u0 : U} {psi0 : X} {x0 : bcs.diffOp.domain}
    (hbvp : bcs.IsStaticBVP stab ω u0 psi0 x0)
    (hAK_in_diffOp : ∀ z : stab.stateFeedbackGenerator.domain,
      ∃ hz : (z : X) ∈ bcs.diffOp.domain,
        bcs.diffOp ⟨(z : X), hz⟩ = stab.stateFeedbackGenerator z ∧
        bcs.controlTrace ⟨(z : X), hz⟩ = stab.K0 (z : X) ∧
        bcs.distTrace ⟨(z : X), hz⟩ = 0) :
    bcs.obsTrace x0 =
      stab.transferFunPK ((ω : ℂ) * Complex.I) u0 +
        stab.transferFunPKI ((ω : ℂ) * Complex.I) psi0 := by
  have hω := stab.imaginary_mem_resolventSet_stateFeedback ω
  set x2 : X := LinearPMap.resolvent stab.stateFeedbackGenerator ((ω : ℂ) * Complex.I) psi0
  have hx2_AK : x2 ∈ stab.stateFeedbackGenerator.domain :=
    LinearPMap.resolvent_mem_domain hω psi0
  obtain ⟨hx2_dom, hAx2, hBx2, hBdx2⟩ := hAK_in_diffOp ⟨x2, hx2_AK⟩
  let z2 : bcs.diffOp.domain := ⟨x2, hx2_dom⟩
  let z1 : bcs.diffOp.domain := x0 - z2
  have hz1_bvp : bcs.IsStaticBVP stab ω u0 0 z1 := by
    refine ⟨?_, ?_, ?_⟩
    · have hsub : (z1 : X) = (x0 : X) - x2 := rfl
      rw [hsub, LinearPMap.map_sub, hAx2, LinearPMap.apply_resolvent hω psi0, smul_sub]
      have hpde := hbvp.1
      rw [← sub_eq_zero] at hpde ⊢
      convert hpde using 1
      abel
    · have hsub : (z1 : X) = (x0 : X) - x2 := rfl
      rw [map_sub, hbvp.2.1, hBx2, hsub, map_sub]; abel
    · rw [map_sub, hbvp.2.2, hBdx2, sub_zero]
  have hy1 : bcs.obsTrace z1 = stab.transferFunPK ((ω : ℂ) * Complex.I) u0 := by
    have hweak := bcs.isStaticBVP_weakLaplace hz1_bvp
    obtain ⟨hx1_obs, hpk⟩ := stab.transferFunPK_spec hω u0 (z1 : X) (fun phi ↦ by
      have h := hweak phi; simp only [inner_zero_left, add_zero] at h; exact h)
    have hbd1 : bcs.distTrace z1 = 0 := hz1_bvp.2.2
    have hbc1 : bcs.controlTrace z1 = stab.K0 (z1 : X) + u0 := hz1_bvp.2.1
    rw [bcs.obs_eq_of_distTrace_zero z1 hbd1, hbc1, hpk]
  have hy2 : bcs.obsTrace z2 = stab.transferFunPKI ((ω : ℂ) * Complex.I) psi0 := by
    rw [bcs.obs_eq_of_distTrace_zero z2 hBdx2, hBx2, stab.transferFunPKI_spec hω psi0]
    simp only [← stab.stateFeedbackGenerator_def]
    rfl
  have hx0_split : x0 = z1 + z2 := (sub_add_cancel x0 z2).symm
  rw [hx0_split, map_add, hy1, hy2]

end BoundaryControlSystem

end BoundaryControlSystem

/-! ### 3. Internal Model Operators and the Sylvester Equation (`Remark 4.2`) -/

section InternalModelSylvester

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Product internal model state space $Z_0 = Y \times (Y \times Y)^q$ corresponding to
$Z_0 = \mathbb{C}^{p(2q+1)}$ when $Y = \mathbb{C}^p$ (`Definition 3.1`, line 389). -/
abbrev ProductInternalModelSpace (Y : Type*) (q : ℕ) :=
  Y × (Fin q → Y × Y)

/-- Positive exosystem frequency $\omega_{k+1}$ for $k \in \{0, \dots, q-1\}$. -/
def ExosystemFrequencies.posFreq {q : ℕ} (ω : ExosystemFrequencies q) (k : Fin q) : ℝ :=
  ω.freq ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩

/-- Internal model dynamics operator $G_1 = \mathrm{diag}(0, \omega_1 \Omega, \dots,
\omega_q \Omega) \in \mathcal{L}(Z_0)$ (`Definition 3.1`, lines 391–395). -/
def internalModelG1 {q : ℕ} (ω : ExosystemFrequencies q) :
    ProductInternalModelSpace Y q →L[ℂ] ProductInternalModelSpace Y q where
  toFun z := (0, fun k ↦
    ((ω.posFreq k : ℂ) • (z.2 k).2, -((ω.posFreq k : ℂ) • (z.2 k).1)))
  map_add' z w := by
    refine Prod.ext (add_zero 0).symm (funext fun k ↦ Prod.ext ?_ ?_)
    · simp [smul_add]
    · simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add, smul_add, neg_add_rev, add_comm]
  map_smul' c z := by
    refine Prod.ext (smul_zero c).symm (funext fun k ↦ Prod.ext ?_ ?_)
    · simp [smul_comm c]
    · simp [smul_comm c]
  cont := by
    refine Continuous.prodMk continuous_const (continuous_pi fun k ↦ Continuous.prodMk ?_ ?_)
    · exact ((continuous_apply k).comp continuous_snd).snd.const_smul _
    · exact (((continuous_apply k).comp continuous_snd).fst.const_smul _).neg

omit [CompleteSpace Y] in
@[simp]
theorem internalModelG1_apply_fst {q : ℕ} (ω : ExosystemFrequencies q)
    (z : ProductInternalModelSpace Y q) :
    (internalModelG1 ω z).1 = 0 :=
  rfl

omit [CompleteSpace Y] in
@[simp]
theorem internalModelG1_apply_snd {q : ℕ} (ω : ExosystemFrequencies q)
    (z : ProductInternalModelSpace Y q) (k : Fin q) :
    (internalModelG1 ω z).2 k =
      ((ω.posFreq k : ℂ) • (z.2 k).2, -((ω.posFreq k : ℂ) • (z.2 k).1)) :=
  rfl

omit [CompleteSpace Y] in
/-- Internal model input operator $G_2 = [I, I, 0, \dots, I, 0]^T \in \mathcal{L}(Y, Z_0)$
(`Definition 3.1`, line 398). -/
def internalModelG2 (q : ℕ) :
    Y →L[ℂ] ProductInternalModelSpace Y q where
  toFun y := (y, fun _ ↦ (y, 0))
  map_add' y w := by ext <;> simp
  map_smul' c y := by ext <;> simp
  cont := Continuous.prodMk continuous_id (continuous_pi fun _ ↦ Continuous.prodMk continuous_id
    continuous_const)

omit [CompleteSpace Y] in
@[simp]
theorem internalModelG2_apply_fst (q : ℕ) (y : Y) :
    (internalModelG2 q y).1 = y :=
  rfl

omit [CompleteSpace Y] in
@[simp]
theorem internalModelG2_apply_snd (q : ℕ) (y : Y) (k : Fin q) :
    (internalModelG2 q y).2 k = (y, 0) :=
  rfl

/-- Frequency-$k$ block $H_K^k = \frac{1}{2} \begin{bmatrix} P_{KI}(i\omega_{k+1}) +
P_{KI}(-i\omega_{k+1}) \\ i P_{KI}(i\omega_{k+1}) - i P_{KI}(-i\omega_{k+1}) \end{bmatrix}
\in \mathcal{L}(X, Y \times Y)$ (`lines 376–378`). -/
def internalModelHKBlock {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {q : ℕ} (ω : ExosystemFrequencies q) (k : Fin q) :
    X →L[ℂ] Y × Y :=
  let lamPos : ℂ := (ω.posFreq k : ℂ) * Complex.I
  let lamNeg : ℂ := -lamPos
  ((1 / 2 : ℂ) • (stab.transferFunPKI lamPos + stab.transferFunPKI lamNeg)).prod
    (((1 / 2 : ℂ) * Complex.I) • (stab.transferFunPKI lamPos - stab.transferFunPKI lamNeg))

/-- Internal model state-coupling operator $H_K = [P_{KI}(0), H_K^1, \dots, H_K^q]^T \in
\mathcal{L}(X, Z_0)$ (`Definition 3.1`, lines 408–410). -/
def internalModelHK {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {q : ℕ} (ω : ExosystemFrequencies q) :
    X →L[ℂ] ProductInternalModelSpace Y q where
  toFun x := (stab.transferFunPKI 0 x, fun k ↦ internalModelHKBlock stab ω k x)
  map_add' x w := by ext <;> simp [map_add]
  map_smul' c x := by ext <;> simp [map_smul]
  cont := Continuous.prodMk (stab.transferFunPKI 0).cont
    (continuous_pi fun k ↦ (internalModelHKBlock stab ω k).cont)

@[simp]
theorem internalModelHK_apply_fst {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {q : ℕ} (ω : ExosystemFrequencies q) (x : X) :
    (internalModelHK stab ω x).1 = stab.transferFunPKI 0 x :=
  rfl

@[simp]
theorem internalModelHK_apply_snd {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {q : ℕ} (ω : ExosystemFrequencies q) (x : X)
    (k : Fin q) :
    (internalModelHK stab ω x).2 k = internalModelHKBlock stab ω k x :=
  rfl

/-- **Remark 4.2 (`lines 684–688`)**: on $D(A + B K_0)$, the operator $H_K \in \mathcal{L}(X, Z_0)$
solves the Sylvester equation
$G_1 H_K x = H_K (A + B K_0) x + G_2 (C_\Lambda + D K_0) x$. -/
theorem internalModelHK_sylvester_on_domain {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {q : ℕ} (ω : ExosystemFrequencies q)
    (x : stab.stateFeedbackGenerator.domain) :
    internalModelG1 ω (internalModelHK stab ω (x : X)) =
      internalModelHK stab ω (stab.stateFeedbackGenerator x) +
        internalModelG2 q (stab.stabilizedObs x) := by
  have h0 : (0 : ℂ) ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator := by
    simpa using stab.imaginary_mem_resolventSet_stateFeedback 0
  refine Prod.ext ?_ (funext fun k ↦ ?_)
  · simp only [internalModelG1_apply_fst, Prod.fst_add, internalModelHK_apply_fst,
      internalModelG2_apply_fst, stab.transferFunPKI_apply_generator h0 x, zero_smul, zero_sub]
    exact (neg_add_cancel _).symm
  · set wk : ℂ := (ω.posFreq k : ℂ)
    have hpos : wk * Complex.I ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator :=
      stab.imaginary_mem_resolventSet_stateFeedback (ω.posFreq k)
    have hneg : -(wk * Complex.I) ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator := by
      simpa using stab.imaginary_mem_resolventSet_stateFeedback (-ω.posFreq k)
    set a : Y := stab.transferFunPKI (wk * Complex.I) (x : X)
    set b : Y := stab.transferFunPKI (-(wk * Complex.I)) (x : X)
    set ck : Y := stab.stabilizedObs x
    have hp : stab.transferFunPKI (wk * Complex.I) (stab.stateFeedbackGenerator x) =
        (wk * Complex.I) • a - ck := stab.transferFunPKI_apply_generator hpos x
    have hn : stab.transferFunPKI (-(wk * Complex.I)) (stab.stateFeedbackGenerator x) =
        -(wk * Complex.I) • b - ck := stab.transferFunPKI_apply_generator hneg x
    simp only [internalModelG1_apply_snd, Prod.snd_add, Pi.add_apply,
      internalModelHK_apply_snd, internalModelG2_apply_snd, internalModelHKBlock,
      ContinuousLinearMap.prod_apply, smul_apply, add_apply, sub_apply]
    change (wk • (((1 / 2 : ℂ) * Complex.I) • (a - b)),
        -(wk • ((1 / 2 : ℂ) • (a + b)))) =
      ((1 / 2 : ℂ) • (stab.transferFunPKI (wk * Complex.I) (stab.stateFeedbackGenerator x) +
          stab.transferFunPKI (-(wk * Complex.I)) (stab.stateFeedbackGenerator x)) + ck,
        ((1 / 2 : ℂ) * Complex.I) •
          (stab.transferFunPKI (wk * Complex.I) (stab.stateFeedbackGenerator x) -
            stab.transferFunPKI (-(wk * Complex.I)) (stab.stateFeedbackGenerator x)) + 0)
    rw [hp, hn]
    refine Prod.ext ?_ ?_
    · module
    · dsimp only
      rw [add_zero, smul_sub, smul_sub, smul_sub]
      have hc1 : ((1 / 2 : ℂ) * Complex.I) * (wk * Complex.I) = -((1 / 2 : ℂ) * wk) := by
        calc
          _ = (1 / 2 : ℂ) * wk * (Complex.I * Complex.I) := by ring
          _ = -((1 / 2 : ℂ) * wk) := by rw [Complex.I_mul_I]; ring
      have hc2 : ((1 / 2 : ℂ) * Complex.I) * -(wk * Complex.I) = (1 / 2 : ℂ) * wk := by
        calc
          _ = -((1 / 2 : ℂ) * wk * (Complex.I * Complex.I)) := by ring
          _ = (1 / 2 : ℂ) * wk := by rw [Complex.I_mul_I]; ring
      rw [smul_smul ((1 / 2 : ℂ) * Complex.I) (wk * Complex.I) a,
        smul_smul ((1 / 2 : ℂ) * Complex.I) (-(wk * Complex.I)) b, hc1, hc2]
      module

/-- When $C_\Lambda$ is given by a bounded observation operator $C \in \mathcal{L}(X, Y)$,
$H_K$ satisfies `LinearPMap.SylvesterEquation` for $G_1$ and $A + B K_0$. -/
theorem internalModelHK_sylvesterEquation_ofBounded {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {q : ℕ} (ω : ExosystemFrequencies q)
    (C : X →L[ℂ] Y) (hC : ∀ x : sys.obsLambda.domain, sys.obsLambda x = C (x : X)) :
    LinearPMap.SylvesterEquation
      ((internalModelG1 ω).toLinearMap.toPMap ⊤)
      stab.stateFeedbackGenerator
      (internalModelHK stab ω)
      (internalModelG2 q ∘L (C + sys.feedthrough ∘L stab.K0)) where
  mapsTo_domain _ := trivial
  equation x := by
    change internalModelG1 ω (internalModelHK stab ω (x : X)) -
        internalModelHK stab ω (stab.stateFeedbackGenerator x) =
      internalModelG2 q (C (x : X) + sys.feedthrough (stab.K0 (x : X)))
    rw [internalModelHK_sylvester_on_domain stab ω x, add_sub_cancel_left]
    congr 1
    change sys.obsLambda ⟨(x : X), stab.stateFeedback_domain_le_obsLambda x.property⟩ +
        sys.feedthrough (stab.K0 (x : X)) =
      C (x : X) + sys.feedthrough (stab.K0 (x : X))
    rw [hC]

end InternalModelSylvester

/-! ### 4. Reduction to Simpler Systems (Subsection 4.2) -/

section PerturbationFormulas

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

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

/-- Transfer function $G_K(\lambda) := K_0 R(\lambda, A_{-1}) B \in \mathcal{L}(U, U)$ of
$(A, B, K_0, 0)$ (`line 703`). -/
def transferFunGK {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator) : U →L[ℂ] U :=
  stab.K0 ∘L sys.inputResolvent hA

/-- Right-multiplication relation $P_K(\lambda) (I - G_K(\lambda)) v = P(\lambda) v$ for
$\lambda \in \rho(A) \cap \rho(A + B K_0)$ (`line 700`). -/
theorem transferFunPK_comp_one_sub_GK {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) (v : U) :
    stab.transferFunPK lambda ((1 - transferFunGK stab hA) v) = sys.transferFun lambda v := by
  set xlam : X := sys.inputResolvent hA v
  set u0 : U := (1 - transferFunGK stab hA) v
  have hu0 : u0 + stab.K0 xlam = v := by simp [u0, transferFunGK, xlam]
  obtain ⟨hx1, hPK⟩ := stab.transferFunPK_spec hAK u0 xlam (fun phi ↦ by
    rw [hu0]; exact sys.inputResolvent_weak hA v phi)
  obtain ⟨hx2, hP⟩ := sys.transferOp_spec hA v xlam (sys.inputResolvent_weak hA v)
  have hsub : (⟨xlam, hx1⟩ : sys.obsLambda.domain) = ⟨xlam, hx2⟩ := rfl
  rw [hPK, sys.transferFun_def, hP, hsub, add_comm (stab.K0 xlam) u0, hu0]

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

/-- **Perturbation formula for $P_K(\lambda)$ (`line 700`)**: whenever $I - G_K(\lambda)$ is
invertible (`equiv : U ≃L[ℂ] U` with `(equiv : U →L[ℂ] U) = 1 - transferFunGK stab hA`),
$P_K(\lambda) u_0 = P(\lambda) ((I - G_K(\lambda))^{-1} u_0)$. -/
theorem transferFunPK_eq_transferFun_comp_inv {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator)
    (equiv : U ≃L[ℂ] U)
    (hequiv : (equiv : U →L[ℂ] U) = 1 - transferFunGK stab hA) (u0 : U) :
    stab.transferFunPK lambda u0 = sys.transferFun lambda (equiv.symm u0) := by
  have h := transferFunPK_comp_one_sub_GK stab hA hAK (equiv.symm u0)
  have happly : (1 - transferFunGK stab hA) (equiv.symm u0) = u0 := by
    rw [← hequiv]; exact equiv.apply_symm_apply u0
  rwa [happly] at h

/-- **Perturbation formula for $P_{KI}(\lambda)$ (`line 701`)**: for
$\lambda \in \rho(A) \cap \rho(A + B K_0)$,
$P_{KI}(\lambda) \psi_0 = C_\Lambda R(\lambda, A) \psi_0 +
P_K(\lambda) K_0 R(\lambda, A) \psi_0$. -/
theorem transferFunPKI_eq_obsResolvent_add_transferFunPK
    {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator)
    (hAK : lambda ∈ LinearPMap.resolventSet stab.stateFeedbackGenerator) (psi0 : X) :
    stab.transferFunPKI lambda psi0 =
      sys.obsResolvent lambda psi0 +
        stab.transferFunPK lambda (stab.K0 (LinearPMap.resolvent sys.generator lambda psi0)) := by
  have hwoodbury := resolvent_stateFeedback_perturbation stab hA hAK psi0
  set x : X := LinearPMap.resolvent stab.stateFeedbackGenerator lambda psi0
  set z0 : X := LinearPMap.resolvent sys.generator lambda psi0
  set v : U := stab.K0 x
  set res : X := sys.inputResolvent hA v
  have hv_rel : stab.K0 z0 = (1 - transferFunGK stab hA) v := by
    have hK0 : stab.K0 x = stab.K0 z0 + stab.K0 res := by rw [hwoodbury, map_add]
    simp only [sub_apply, one_apply_eq_self, transferFunGK, ContinuousLinearMap.comp_apply, v]
    change stab.K0 z0 = stab.K0 x - stab.K0 res
    exact eq_sub_of_add_eq hK0.symm
  have hPK_step : stab.transferFunPK lambda (stab.K0 z0) = sys.transferFun lambda v := by
    rw [hv_rel]; exact transferFunPK_comp_one_sub_GK stab hA hAK v
  obtain ⟨hr_dom, hP_v⟩ := sys.transferOp_spec hA v res (sys.inputResolvent_weak hA v)
  have hx_dom : x ∈ sys.obsLambda.domain :=
    stab.stateFeedback_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hAK psi0)
  have hz0_dom : z0 ∈ sys.obsLambda.domain :=
    sys.domain_le_obsLambda (LinearPMap.resolvent_mem_domain hA psi0)
  have hx_sub : (⟨x, hx_dom⟩ : sys.obsLambda.domain) = ⟨z0, hz0_dom⟩ + ⟨res, hr_dom⟩ :=
    Subtype.ext hwoodbury
  rw [stab.transferFunPKI_spec hAK psi0]
  simp only [← stab.stateFeedbackGenerator_def]
  rw [hPK_step, sys.obsResolvent_spec hA psi0, sys.transferFun_def, hP_v]
  change sys.obsLambda ⟨x, hx_dom⟩ + sys.feedthrough v =
    sys.obsLambda ⟨z0, hz0_dom⟩ + (sys.obsLambda ⟨res, hr_dom⟩ + sys.feedthrough v)
  rw [hx_sub, LinearPMap.map_add, add_assoc]

/-- Transfer matrix $\begin{bmatrix} P(\lambda) & C_\Lambda R(\lambda, A) \\
G_K(\lambda) & K_0 R(\lambda, A) \end{bmatrix} \in \mathcal{L}(U \times X, Y \times U)$
of the extended open-loop system `\eqref{eq:ContrParExtSys}` (`lines 705–715`). -/
def extendedOpenLoopTransferFun {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator) :
    (U × X) →L[ℂ] (Y × U) :=
  (sys.transferFun lambda ∘L ContinuousLinearMap.fst ℂ U X +
      sys.obsResolvent lambda ∘L ContinuousLinearMap.snd ℂ U X).prod
    (transferFunGK stab hA ∘L ContinuousLinearMap.fst ℂ U X +
      (stab.K0 ∘L LinearPMap.resolvent sys.generator lambda) ∘L
        ContinuousLinearMap.snd ℂ U X)

@[simp]
theorem extendedOpenLoopTransferFun_apply {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) {lambda : ℂ}
    (hA : lambda ∈ LinearPMap.resolventSet sys.generator) (p : U × X) :
    extendedOpenLoopTransferFun stab hA p =
      (sys.transferFun lambda p.1 + sys.obsResolvent lambda p.2,
        transferFunGK stab hA p.1 +
          stab.K0 (LinearPMap.resolvent sys.generator lambda p.2)) :=
  rfl

end PerturbationFormulas

/-! ### 5. Numerical Approximations and Finite-Rank Truncation (Subsection 4.3) -/

section NumericalApproximations

variable {X U Y Z0 : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0] [CompleteSpace Z0]

/-- Assembled controller output gain $K = [K_1, K_0 + K_1 H_K] \in \mathcal{L}(Z_0 \times X, U)$
(`Definition 3.1`, line 412, and `Subsection 4.3`, line 726). -/
def assembledFeedbackGain (K0 : X →L[ℂ] U) (K1 : Z0 →L[ℂ] U) (HK : X →L[ℂ] Z0) :
    (Z0 × X) →L[ℂ] U :=
  K1 ∘L ContinuousLinearMap.fst ℂ Z0 X + (K0 + K1 ∘L HK) ∘L ContinuousLinearMap.snd ℂ Z0 X

omit [CompleteSpace X] [CompleteSpace U] [CompleteSpace Z0] in
@[simp]
theorem assembledFeedbackGain_apply (K0 : X →L[ℂ] U) (K1 : Z0 →L[ℂ] U) (HK : X →L[ℂ] Z0)
    (p : Z0 × X) :
    assembledFeedbackGain K0 K1 HK p = K1 p.1 + K0 p.2 + K1 (HK p.2) := by
  simp [assembledFeedbackGain, add_assoc]

/-- Perturbation input operator $\begin{bmatrix} B \\ \mathcal{G}_2 D \end{bmatrix}
\begin{bmatrix} 0, & \tilde{K} - K \end{bmatrix}$ appearing in the closed-loop perturbation
splitting (`line 730`). -/
def closedLoopPerturbationOp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (B : U →L[ℂ] X) (G2 : Y →L[ℂ] Z) (D : U →L[ℂ] Y) (K Ktilde : Z →L[ℂ] U) :
    (X × Z) →L[ℂ] (X × Z) :=
  ((B ∘L (Ktilde - K)) ∘L ContinuousLinearMap.snd ℂ X Z).prod
    (((G2 ∘L D) ∘L (Ktilde - K)) ∘L ContinuousLinearMap.snd ℂ X Z)

omit [CompleteSpace X] [CompleteSpace U] [CompleteSpace Y] in
/-- **Closed-loop perturbation splitting (`line 730`)**: replacing $K$ with $\tilde{K}$ in the
closed-loop operator $A_e = \begin{bmatrix} A & B K \\ \mathcal{G}_2 C_\Lambda &
\mathcal{G}_1 + \mathcal{G}_2 D K \end{bmatrix}$ adds
$\begin{bmatrix} B \\ \mathcal{G}_2 D \end{bmatrix}
\begin{bmatrix} 0, & \tilde{K} - K \end{bmatrix}$. -/
theorem closedLoop_perturbation_splitting {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (B : U →L[ℂ] X) (G2 : Y →L[ℂ] Z) (D : U →L[ℂ] Y) (K Ktilde : Z →L[ℂ] U)
    (Ax : X) (G2CLx : Y) (G1z : Z) (p : X × Z) :
    (Ax + B (Ktilde p.2), G2 G2CLx + (G1z + G2 (D (Ktilde p.2)))) =
      (Ax + B (K p.2), G2 G2CLx + (G1z + G2 (D (K p.2)))) +
        closedLoopPerturbationOp B G2 D K Ktilde p := by
  ext <;> simp [closedLoopPerturbationOp, sub_eq_add_neg, add_assoc]

omit [CompleteSpace X] [CompleteSpace U] [CompleteSpace Z0] in
/-- **Operator-norm bound on perturbed gain (`lines 732–735`)**:
$\|\tilde{K} - K\| \le
\|\tilde{K}_1 - K_1\| (1 + \|H_K\|) + \|\tilde{K}_1\| \|\tilde{H}_K - H_K\|$. -/
theorem norm_assembledFeedbackGain_sub_le
    (K0 : X →L[ℂ] U) (K1 K1tilde : Z0 →L[ℂ] U) (HK HKtilde : X →L[ℂ] Z0) :
    ‖assembledFeedbackGain K0 K1tilde HKtilde - assembledFeedbackGain K0 K1 HK‖ ≤
      ‖K1tilde - K1‖ * (1 + ‖HK‖) + ‖K1tilde‖ * ‖HKtilde - HK‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
  intro p
  have hdiff : (assembledFeedbackGain K0 K1tilde HKtilde - assembledFeedbackGain K0 K1 HK) p =
      (K1tilde - K1) p.1 + (K1tilde - K1) (HK p.2) + K1tilde (HKtilde p.2 - HK p.2) := by
    simp only [sub_apply, assembledFeedbackGain_apply, map_sub]; abel
  rw [hdiff]
  have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  calc
    ‖(K1tilde - K1) p.1 + (K1tilde - K1) (HK p.2) + K1tilde (HKtilde p.2 - HK p.2)‖
        ≤ ‖(K1tilde - K1) p.1 + (K1tilde - K1) (HK p.2)‖ +
            ‖K1tilde (HKtilde p.2 - HK p.2)‖ := norm_add_le _ _
    _ ≤ ‖(K1tilde - K1) p.1‖ + ‖(K1tilde - K1) (HK p.2)‖ +
          ‖K1tilde (HKtilde p.2 - HK p.2)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖K1tilde - K1‖ * ‖p.1‖ + ‖K1tilde - K1‖ * ‖HK p.2‖ +
          ‖K1tilde‖ * ‖(HKtilde - HK) p.2‖ := by
          gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖K1tilde - K1‖ * ‖p.1‖ + ‖K1tilde - K1‖ * (‖HK‖ * ‖p.2‖) +
          ‖K1tilde‖ * (‖HKtilde - HK‖ * ‖p.2‖) := by
          gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖K1tilde - K1‖ * ‖p‖ + ‖K1tilde - K1‖ * (‖HK‖ * ‖p‖) +
          ‖K1tilde‖ * (‖HKtilde - HK‖ * ‖p‖) := by gcongr
    _ = (‖K1tilde - K1‖ * (1 + ‖HK‖) + ‖K1tilde‖ * ‖HKtilde - HK‖) * ‖p‖ := by ring

omit [CompleteSpace X] [CompleteSpace U] [CompleteSpace Z0] in
/-- **Robustness under small approximations (`lines 732–735`)**: for every tolerance
$\varepsilon > 0$, there exists $\delta > 0$ such that $\|\tilde{K}_1 - K_1\| < \delta$ and
$\|\tilde{H}_K - H_K\| < \delta$ imply $\|\tilde{K} - K\| < \varepsilon$. -/
theorem exists_delta_norm_assembledFeedbackGain_sub_lt
    (K0 : X →L[ℂ] U) (K1 : Z0 →L[ℂ] U) (HK : X →L[ℂ] Z0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (K1tilde : Z0 →L[ℂ] U) (HKtilde : X →L[ℂ] Z0),
      ‖K1tilde - K1‖ < δ → ‖HKtilde - HK‖ < δ →
      ‖assembledFeedbackGain K0 K1tilde HKtilde - assembledFeedbackGain K0 K1 HK‖ < ε := by
  set M : ℝ := 1 + ‖HK‖ + ‖K1‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  intro K1tilde HKtilde hK1 hHK
  have hK1_le1 : ‖K1tilde - K1‖ ≤ 1 := hK1.le.trans (min_le_left _ _)
  have hK1_norm : ‖K1tilde‖ ≤ ‖K1‖ + 1 := by
    calc
      ‖K1tilde‖ = ‖(K1tilde - K1) + K1‖ := by rw [sub_add_cancel]
      _ ≤ ‖K1tilde - K1‖ + ‖K1‖ := norm_add_le _ _
      _ ≤ 1 + ‖K1‖ := by linarith
      _ = ‖K1‖ + 1 := add_comm _ _
  have hK1_eps : ‖K1tilde - K1‖ ≤ ε / (2 * M) := hK1.le.trans (min_le_right _ _)
  have hHK_eps : ‖HKtilde - HK‖ ≤ ε / (2 * M) := hHK.le.trans (min_le_right _ _)
  calc
    ‖assembledFeedbackGain K0 K1tilde HKtilde - assembledFeedbackGain K0 K1 HK‖
        ≤ ‖K1tilde - K1‖ * (1 + ‖HK‖) + ‖K1tilde‖ * ‖HKtilde - HK‖ :=
          norm_assembledFeedbackGain_sub_le K0 K1 K1tilde HK HKtilde
    _ ≤ (ε / (2 * M)) * (1 + ‖HK‖) + (‖K1‖ + 1) * (ε / (2 * M)) := by gcongr
    _ = ε / 2 := by
          have hM_def : 2 * M = 2 * (1 + ‖HK‖ + ‖K1‖ + 1) := rfl
          rw [hM_def]
          have hpos : 1 + ‖HK‖ + ‖K1‖ + 1 ≠ 0 := by linarith [norm_nonneg HK, norm_nonneg K1]
          field_simp
          ring
    _ < ε := half_lt_self hε

/-- Finite-rank orthogonal projection $P_N x = \sum_{n < N} \langle b_n, x \rangle b_n$ onto the
first $N$ basis vectors of a countable orthonormal basis `b : HilbertBasis ℕ ℂ X`. -/
def orthonormalProjection (b : HilbertBasis ℕ ℂ X) (N : ℕ) : X →L[ℂ] X :=
  ∑ n ∈ Finset.range N, (innerSL ℂ (b n)).smulRight (b n)

omit [CompleteSpace X] in
@[simp]
theorem orthonormalProjection_apply (b : HilbertBasis ℕ ℂ X) (N : ℕ) (x : X) :
    orthonormalProjection b N x = ∑ n ∈ Finset.range N, ⟪b n, x⟫_ℂ • b n := by
  simp [orthonormalProjection]

omit [CompleteSpace X] in
/-- Strong convergence $\|(I - P_N) x\| \to 0$ as $N \to \infty$ for any $x \in X$. -/
theorem tendsto_norm_sub_orthonormalProjection (b : HilbertBasis ℕ ℂ X) (x : X) :
    Tendsto (fun N ↦ ‖x - orthonormalProjection b N x‖) atTop (nhds 0) := by
  have hsum : Tendsto (fun N ↦ orthonormalProjection b N x) atTop (nhds x) := by
    have hr := (b.hasSum_repr x).tendsto_sum_nat
    simpa only [b.repr_apply_apply, orthonormalProjection_apply] using hr
  have hdiff : Tendsto (fun N ↦ x - orthonormalProjection b N x) atTop (nhds (x - x)) :=
    tendsto_const_nhds.sub hsum
  rw [sub_self] at hdiff
  simpa using hdiff.norm

omit [CompleteSpace X] in
/-- $P_N$ is self-adjoint on $X$: $\langle P_N y, x \rangle = \langle y, P_N x \rangle$. -/
theorem inner_orthonormalProjection_left (b : HilbertBasis ℕ ℂ X) (N : ℕ) (y x : X) :
    ⟪orthonormalProjection b N y, x⟫_ℂ = ⟪y, orthonormalProjection b N x⟫_ℂ := by
  simp only [orthonormalProjection_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← inner_conj_symm (b n) y, starRingEnd_self_apply, mul_comm]

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h0 : (0 : ℝ) = 0 + 0 := (add_zero 0).symm
    have hsum : (fun N ↦ ∑ i ∈ insert a s, f i N) = fun N ↦ f a N + ∑ i ∈ s, f i N := by
      ext N; exact Finset.sum_insert ha
    rw [hsum, h0]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- $N$-term orthonormal-basis finite-rank truncation
$T_N x = \sum_{n < N} \langle b_n, x \rangle T(b_n)$ (`line 742`). -/
def approxFiniteRankOp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (b : HilbertBasis ℕ ℂ X) (T : X →L[ℂ] W) (N : ℕ) : X →L[ℂ] W :=
  T ∘L orthonormalProjection b N

omit [CompleteSpace X] in
@[simp]
theorem approxFiniteRankOp_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (b : HilbertBasis ℕ ℂ X) (T : X →L[ℂ] W) (N : ℕ) (x : X) :
    approxFiniteRankOp b T N x = ∑ n ∈ Finset.range N, ⟪b n, x⟫_ℂ • T (b n) := by
  simp [approxFiniteRankOp, map_sum]

/-- **Finite-rank operator-norm convergence (`lines 738–745`)**: for any bounded linear operator
$T \in \mathcal{L}(X, W)$ into a finite-dimensional complex Hilbert space $W$,
$\|T_N - T\| \to 0$ as $N \to \infty$. -/
theorem tendsto_norm_approxFiniteRankOp_sub {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (b : HilbertBasis ℕ ℂ X) (T : X →L[ℂ] W) :
    Tendsto (fun N ↦ ‖approxFiniteRankOp b T N - T‖) atTop (nhds 0) := by
  let e := stdOrthonormalBasis ℂ W
  let t : Fin (Module.finrank ℂ W) → X := fun j ↦
    (InnerProductSpace.toDual ℂ X).symm ((innerSL ℂ (e j)).comp T)
  have ht_spec : ∀ (j : Fin (Module.finrank ℂ W)) (z : X), ⟪e j, T z⟫_ℂ = ⟪t j, z⟫_ℂ := by
    intro j z; simp [t]
  have hbound : ∀ (N : ℕ) (x : X),
      ‖(approxFiniteRankOp b T N - T) x‖ ^ 2 ≤
        (∑ j : Fin (Module.finrank ℂ W), ‖t j - orthonormalProjection b N (t j)‖ ^ 2) *
          ‖x‖ ^ 2 := by
    intro N x
    have hdiff : (approxFiniteRankOp b T N - T) x = -T (x - orthonormalProjection b N x) := by
      simp [approxFiniteRankOp, map_sub]
    rw [hdiff, norm_neg, ← e.repr.norm_map, EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [e.repr_apply_apply, ht_spec j, inner_sub_right,
      ← inner_orthonormalProjection_left b N (t j) x, ← inner_sub_left]
    calc
      ‖⟪t j - orthonormalProjection b N (t j), x⟫_ℂ‖ ^ 2
          ≤ (‖t j - orthonormalProjection b N (t j)‖ * ‖x‖) ^ 2 := by
            gcongr; exact norm_inner_le_norm _ _
      _ = ‖t j - orthonormalProjection b N (t j)‖ ^ 2 * ‖x‖ ^ 2 := by ring
  have hop_bound : ∀ N : ℕ,
      ‖approxFiniteRankOp b T N - T‖ ≤
        Real.sqrt
          (∑ j : Fin (Module.finrank ℂ W), ‖t j - orthonormalProjection b N (t j)‖ ^ 2) := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq := hbound N x
    have hrhs : (∑ j : Fin (Module.finrank ℂ W), ‖t j - orthonormalProjection b N (t j)‖ ^ 2) *
          ‖x‖ ^ 2 =
        (Real.sqrt (∑ j : Fin (Module.finrank ℂ W), ‖t j - orthonormalProjection b N (t j)‖ ^ 2) *
          ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hrhs] at hsq
    nlinarith [norm_nonneg ((approxFiniteRankOp b T N - T) x),
      mul_nonneg (Real.sqrt_nonneg
        (∑ j : Fin (Module.finrank ℂ W), ‖t j - orthonormalProjection b N (t j)‖ ^ 2))
        (norm_nonneg x)]
  have hsum_tendsto : Tendsto
      (fun N ↦ ∑ j : Fin (Module.finrank ℂ W), ‖t j - orthonormalProjection b N (t j)‖ ^ 2)
      atTop (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ by
      simpa using (tendsto_norm_sub_orthonormalProjection b (t j)).pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hsum_tendsto.sqrt) (fun _ ↦ norm_nonneg _) hop_bound

/-- Finite-rank orthonormal-basis truncation of $P_{KI}(\lambda)$ (`lines 738–743`). -/
def approxPKI {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (b : HilbertBasis ℕ ℂ X) (lambda : ℂ) (N : ℕ) :
    X →L[ℂ] Y :=
  approxFiniteRankOp b (stab.transferFunPKI lambda) N

/-- Finite-rank orthonormal-basis truncation $H_K^N$ of $H_K$ (`line 742`). -/
def approxHK {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (b : HilbertBasis ℕ ℂ X)
    {q : ℕ} (ω : ExosystemFrequencies q) (N : ℕ) :
    X →L[ℂ] ProductInternalModelSpace Y q :=
  approxFiniteRankOp b (internalModelHK stab ω) N

/-- Blockwise decomposition of $H_K^N$ in terms of the finite-rank truncations `approxPKI`
at $0$ and $\pm i\omega_k$, confirming that computing $H_K^N$ only requires evaluating
$P_{KI}(\pm i\omega_k) \psi_n$ for $n < N$ (`lines 746–750`). -/
theorem approxHK_eq_block_approxPKI {sys : RegularLinearSystem X U Y}
    (stab : FeedbackStabilizable sys) (b : HilbertBasis ℕ ℂ X)
    {q : ℕ} (ω : ExosystemFrequencies q) (N : ℕ) (x : X) :
    approxHK stab b ω N x =
      (approxPKI stab b 0 N x, fun k ↦
        let lamPos : ℂ := (ω.posFreq k : ℂ) * Complex.I
        let lamNeg : ℂ := -lamPos
        ((1 / 2 : ℂ) • (approxPKI stab b lamPos N x + approxPKI stab b lamNeg N x),
          ((1 / 2 : ℂ) * Complex.I) •
            (approxPKI stab b lamPos N x - approxPKI stab b lamNeg N x))) := by
  refine Prod.ext ?_ (funext fun k ↦ Prod.ext ?_ ?_)
  · simp only [approxHK, approxPKI, approxFiniteRankOp, ContinuousLinearMap.comp_apply,
      internalModelHK_apply_fst]
  · simp only [approxHK, approxPKI, approxFiniteRankOp, ContinuousLinearMap.comp_apply,
      internalModelHK_apply_snd, internalModelHKBlock, ContinuousLinearMap.prod_apply,
      smul_apply, add_apply]
  · simp only [approxHK, approxPKI, approxFiniteRankOp, ContinuousLinearMap.comp_apply,
      internalModelHK_apply_snd, internalModelHKBlock, ContinuousLinearMap.prod_apply,
      smul_apply, sub_apply]

/-- **Convergence of $H_K^N \to H_K$ (`lines 744–745`)**: for finite-dimensional output space $Y$
(such as $Y = \mathbb{C}^p$), $\lim_{N \to \infty} \|H_K^N - H_K\| = 0$. -/
theorem tendsto_norm_approxHK_sub {sys : RegularLinearSystem X U Y} [FiniteDimensional ℂ Y]
    (stab : FeedbackStabilizable sys) (b : HilbertBasis ℕ ℂ X)
    {q : ℕ} (ω : ExosystemFrequencies q) :
    Tendsto (fun N ↦ ‖approxHK stab b ω N - internalModelHK stab ω‖) atTop (nhds 0) := by
  let term (N : ℕ) (k : Fin q) : ℝ :=
    (1 / 2 : ℝ) *
      (‖approxPKI stab b ((ω.posFreq k : ℂ) * Complex.I) N -
          stab.transferFunPKI ((ω.posFreq k : ℂ) * Complex.I)‖ +
        ‖approxPKI stab b (-((ω.posFreq k : ℂ) * Complex.I)) N -
          stab.transferFunPKI (-((ω.posFreq k : ℂ) * Complex.I))‖)
  have hop_bound : ∀ N : ℕ,
      ‖approxHK stab b ω N - internalModelHK stab ω‖ ≤
        ‖approxPKI stab b 0 N - stab.transferFunPKI 0‖ + ∑ k : Fin q, term N k := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hdiff : (approxHK stab b ω N - internalModelHK stab ω) x =
        approxHK stab b ω N x - internalModelHK stab ω x := rfl
    rw [hdiff, approxHK_eq_block_approxPKI, Prod.norm_def, max_le_iff]
    constructor
    · calc
        ‖approxPKI stab b 0 N x - (internalModelHK stab ω x).1‖
            = ‖(approxPKI stab b 0 N - stab.transferFunPKI 0) x‖ := rfl
        _ ≤ ‖approxPKI stab b 0 N - stab.transferFunPKI 0‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      set lamPos : ℂ := (ω.posFreq k : ℂ) * Complex.I
      set lamNeg : ℂ := -lamPos
      set dPos : Y := (approxPKI stab b lamPos N - stab.transferFunPKI lamPos) x
      set dNeg : Y := (approxPKI stab b lamNeg N - stab.transferFunPKI lamNeg) x
      have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have hnorm_halfI : ‖(1 / 2 : ℂ) * Complex.I‖ = 1 / 2 := by norm_num
      have hfst : ‖(1 / 2 : ℂ) • (approxPKI stab b lamPos N x + approxPKI stab b lamNeg N x) -
            ((internalModelHK stab ω x).2 k).1‖ ≤ term N k * ‖x‖ := by
        have heq : (1 / 2 : ℂ) • (approxPKI stab b lamPos N x + approxPKI stab b lamNeg N x) -
              ((internalModelHK stab ω x).2 k).1 = (1 / 2 : ℂ) • (dPos + dNeg) := by
          simp only [internalModelHK_apply_snd, internalModelHKBlock,
            ContinuousLinearMap.prod_apply, smul_apply, add_apply, sub_apply, dPos, dNeg,
            lamPos, lamNeg]
          module
        rw [heq, norm_smul, hnorm_half]
        calc
          (1 / 2 : ℝ) * ‖dPos + dNeg‖
              ≤ (1 / 2 : ℝ) * (‖dPos‖ + ‖dNeg‖) := by gcongr; exact norm_add_le _ _
          _ ≤ (1 / 2 : ℝ) * (‖approxPKI stab b lamPos N - stab.transferFunPKI lamPos‖ * ‖x‖ +
                ‖approxPKI stab b lamNeg N - stab.transferFunPKI lamNeg‖ * ‖x‖) := by
              gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
          _ = term N k * ‖x‖ := by simp only [term]; ring
      have hsnd : ‖((1 / 2 : ℂ) * Complex.I) •
              (approxPKI stab b lamPos N x - approxPKI stab b lamNeg N x) -
            ((internalModelHK stab ω x).2 k).2‖ ≤ term N k * ‖x‖ := by
        have heq : ((1 / 2 : ℂ) * Complex.I) •
              (approxPKI stab b lamPos N x - approxPKI stab b lamNeg N x) -
            ((internalModelHK stab ω x).2 k).2 =
            ((1 / 2 : ℂ) * Complex.I) • (dPos - dNeg) := by
          simp only [internalModelHK_apply_snd, internalModelHKBlock,
            ContinuousLinearMap.prod_apply, smul_apply, sub_apply, dPos, dNeg, lamPos, lamNeg]
          module
        rw [heq, norm_smul, hnorm_halfI]
        calc
          (1 / 2 : ℝ) * ‖dPos - dNeg‖
              ≤ (1 / 2 : ℝ) * (‖dPos‖ + ‖dNeg‖) := by gcongr; exact norm_sub_le _ _
          _ ≤ (1 / 2 : ℝ) * (‖approxPKI stab b lamPos N - stab.transferFunPKI lamPos‖ * ‖x‖ +
                ‖approxPKI stab b lamNeg N - stab.transferFunPKI lamNeg‖ * ‖x‖) := by
              gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
          _ = term N k * ‖x‖ := by simp only [term]; ring
      rw [Prod.norm_def, max_le_iff]
      refine ⟨hfst.trans ?_, hsnd.trans ?_⟩ <;>
      · gcongr
        refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
        exact Finset.single_le_sum (fun j _ ↦ by positivity) (Finset.mem_univ k)
  have hsum_tendsto : Tendsto
      (fun N ↦ ‖approxPKI stab b 0 N - stab.transferFunPKI 0‖ + ∑ k : Fin q, term N k)
      atTop (nhds 0) := by
    have h0 : (0 : ℝ) = 0 + 0 := (add_zero 0).symm
    rw [h0]
    refine (tendsto_norm_approxFiniteRankOp_sub b (stab.transferFunPKI 0)).add ?_
    refine tendsto_finset_sum_zero Finset.univ (fun k N ↦ term N k) fun k _ ↦ ?_
    have hp := tendsto_norm_approxFiniteRankOp_sub b
      (stab.transferFunPKI ((ω.posFreq k : ℂ) * Complex.I))
    have hn := tendsto_norm_approxFiniteRankOp_sub b
      (stab.transferFunPKI (-((ω.posFreq k : ℂ) * Complex.I)))
    simpa only [term, approxPKI, add_zero, mul_zero] using (hp.add hn).const_mul (1 / 2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
    (fun N ↦ norm_nonneg (approxHK stab b ω N - internalModelHK stab ω)) hop_bound

end NumericalApproximations

end Papers.arxiv_2203_09871
