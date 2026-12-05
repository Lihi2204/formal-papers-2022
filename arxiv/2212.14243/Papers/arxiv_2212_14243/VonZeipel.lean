module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niccolò Pilloni and Claudio Saccon, "On an analytical method for the satellite problem revisited",
arXiv:2212.14243 (v1), https://arxiv.org/abs/2212.14243. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2212_14243.SatelliteTorus

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Multi-Parameter Second-Order Von Zeipel Perturbation Expansion

Formalization (under standard Lean axioms) of the multi-parameter Von Zeipel perturbation
expansion in Section 3 (lines 235–547 and 589–677) of Niccolò Pilloni and Claudio Saccon,
*"On an analytical method for the satellite problem revisited"*, `arXiv:2212.14243v1`
(`Satellite_revisited.tex`).

## Main declarations

- **Taylor Quadratic Coefficient Witness**: `taylor_quadratic_coeff_counterexample` (line 260
  erratum witness for $2 \nabla_k^2 \mathcal{H}(v, 0)$ vs
  $\frac{1}{2} \nabla_k^2 \mathcal{H}(v, 0)$).
- **Order-0, Order-1, and Order-2 Matching Conditions
  (`\label{condition-A}`–`\label{condition-C}`)**:
  `partialDerivP`, `partialDerivQ`, `partialDeriv2P`, `partialDeriv2Q`, `truncGenFun`,
  `truncHamH`, `truncHamK`, `truncHamKFull`, `genMomentum`, `genAngle`,
  `vonZeipel_order0_full`, `vonZeipel_order1_full`, `vonZeipel_order2_full_symm`,
  `vonZeipel_order0`, `vonZeipel_order1`, `vonZeipel_order2_symm`, `vonZeipel_order2_single`,
  `vonZeipel_isLittleO_of_conditions`, `vonZeipel_order2_index_typo_counterexample`, and
  `vonZeipel_nonvacuity_witness`.
- **Secular/Periodic & Homological Characterizations
  (`\label{condition-B-S}`–`\label{condition-C-P-2}`)**:
  `vonZeipel_order1_iff_secular_periodic`, `vonZeipel_order1_of_homological`,
  `vonZeipel_order2_iff_secular_periodic`, `vonZeipel_order2_of_homological`.

## Formalization Notes (`arXiv:2212.14243v1`)

- Line 260 writes $2 \nabla_k^2 \mathcal{H}(v, 0)$ instead of
  $\frac{1}{2} \nabla_k^2 \mathcal{H}(v, 0)$ (`taylor_quadratic_coeff_counterexample`).
- Line 478 writes $\partial_{q_i} S_{1,k} \partial_{p_i} \mathcal{H}_{1,k}$ instead of
  $\partial_{q_i} S_{1,k} \partial_{p_i} \mathcal{H}_{1,h}$
  (`vonZeipel_order2_index_typo_counterexample`).
-/

namespace Papers.arxiv_2212_14243

open Set Filter Topology Asymptotics
open scoped Real InnerProductSpace ContDiff Gradient

@[expose] public section
noncomputable section

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### Section 3: Second-Order Multi-Parameter Von Zeipel Perturbation Expansion -/

section VonZeipelExpansion

/-- Counterexample witness for the Taylor quadratic coefficient typo at line 260 of
`arXiv:2212.14243v1`, where $\mathcal{H}_2(v)$ is written as $2 \nabla_k^2 \mathcal{H}(v, 0)$
rather than $\frac{1}{2} \nabla_k^2 \mathcal{H}(v, 0)$. -/
theorem taylor_quadratic_coeff_counterexample :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    deriv (deriv f) 0 = 2 ∧ (∀ x : ℝ, (1 / 2 : ℝ) * deriv (deriv f) 0 * x ^ 2 = f x) ∧
      2 * deriv (deriv f) 0 * (1 : ℝ) ^ 2 ≠ f 1 := by
  dsimp only
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) 0 = 2 := by
    simpa using TauCeti.deriv_deriv_quadratic (0 : ℝ) 0 1 0
  refine ⟨hd2, fun x ↦ by rw [hd2]; ring, ?_⟩; rw [hd2]; norm_num

variable {N M : ℕ}

/-- First partial derivative $\partial_{p_i} f(p)$ along `EuclideanSpace.single i 1`. -/
def partialDerivP (f : Euc N → ℝ) (p : Euc N) (i : Fin N) : ℝ :=
  fderiv ℝ f p (EuclideanSpace.single i 1)

lemma partialDerivP_def (f : Euc N → ℝ) (p : Euc N) (i : Fin N) :
    partialDerivP f p i = fderiv ℝ f p (EuclideanSpace.single i 1) := rfl

/-- First partial derivative $\partial_{q_i} f(p, q)$ in the angle variable. -/
def partialDerivQ (f : Euc N → Euc N → ℝ) (p q : Euc N) (i : Fin N) : ℝ :=
  fderiv ℝ (f p) q (EuclideanSpace.single i 1)

lemma partialDerivQ_def (f : Euc N → Euc N → ℝ) (p q : Euc N) (i : Fin N) :
    partialDerivQ f p q i = fderiv ℝ (f p) q (EuclideanSpace.single i 1) := rfl

/-- Second partial derivative $\frac{\partial^2 f}{\partial p_i \partial p_j}(p)$. -/
def partialDeriv2P (f : Euc N → ℝ) (p : Euc N) (i j : Fin N) : ℝ :=
  fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma partialDeriv2P_def (f : Euc N → ℝ) (p : Euc N) (i j : Fin N) :
    partialDeriv2P f p i j =
      fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Second partial derivative $\frac{\partial^2 f}{\partial q_i \partial q_j}(p, q)$ in the angle
variable. -/
def partialDeriv2Q (f : Euc N → Euc N → ℝ) (p q : Euc N) (i j : Fin N) : ℝ :=
  fderiv ℝ (fderiv ℝ (f p)) q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma partialDeriv2Q_def (f : Euc N → Euc N → ℝ) (p q : Euc N) (i j : Fin N) :
    partialDeriv2Q f p q i j =
      fderiv ℝ (fderiv ℝ (f p)) q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Truncated second-order generating function
$S(P, q, \mathcal{J}) = \langle P, q \rangle + \sum_k S_{1,k}(P, q) J_k +
\sum_{k,h} S_{2,k,h}(P, q) J_k J_h$. -/
def truncGenFun (S1 : Euc N → Euc N → Fin M → ℝ) (S2 : Euc N → Euc N → Fin M → Fin M → ℝ)
    (P q : Euc N) (J : Euc M) : ℝ :=
  ⟪P, q⟫_ℝ + ∑ k : Fin M, S1 P q k * J.ofLp k +
    ∑ k : Fin M, ∑ h : Fin M, S2 P q k h * J.ofLp k * J.ofLp h

lemma truncGenFun_def (S1 : Euc N → Euc N → Fin M → ℝ) (S2 : Euc N → Euc N → Fin M → Fin M → ℝ)
    (P q : Euc N) (J : Euc M) :
    truncGenFun S1 S2 P q J = ⟪P, q⟫_ℝ + ∑ k : Fin M, S1 P q k * J.ofLp k +
      ∑ k : Fin M, ∑ h : Fin M, S2 P q k h * J.ofLp k * J.ofLp h := rfl

/-- Truncated second-order old Hamiltonian $\mathcal{H}(p, q, \mathcal{J})$. -/
def truncHamH (H0 : Euc N → ℝ) (H1 : Euc N → Euc N → Fin M → ℝ)
    (H2 : Euc N → Euc N → Fin M → Fin M → ℝ) (p q : Euc N) (J : Euc M) : ℝ :=
  H0 p + ∑ k : Fin M, H1 p q k * J.ofLp k +
    ∑ k : Fin M, ∑ h : Fin M, H2 p q k h * J.ofLp k * J.ofLp h

lemma truncHamH_def (H0 : Euc N → ℝ) (H1 : Euc N → Euc N → Fin M → ℝ)
    (H2 : Euc N → Euc N → Fin M → Fin M → ℝ) (p q : Euc N) (J : Euc M) :
    truncHamH H0 H1 H2 p q J = H0 p + ∑ k : Fin M, H1 p q k * J.ofLp k +
      ∑ k : Fin M, ∑ h : Fin M, H2 p q k h * J.ofLp k * J.ofLp h := rfl

/-- Truncated second-order new Hamiltonian $\mathcal{K}(P, Q, \mathcal{J})$ with $\mathcal{K}_0$
independent of $Q$. -/
def truncHamK (K0 : Euc N → ℝ) (K1 : Euc N → Euc N → Fin M → ℝ)
    (K2 : Euc N → Euc N → Fin M → Fin M → ℝ) (P Q : Euc N) (J : Euc M) : ℝ :=
  K0 P + ∑ k : Fin M, K1 P Q k * J.ofLp k +
    ∑ k : Fin M, ∑ h : Fin M, K2 P Q k h * J.ofLp k * J.ofLp h

lemma truncHamK_def (K0 : Euc N → ℝ) (K1 : Euc N → Euc N → Fin M → ℝ)
    (K2 : Euc N → Euc N → Fin M → Fin M → ℝ) (P Q : Euc N) (J : Euc M) :
    truncHamK K0 K1 K2 P Q J = K0 P + ∑ k : Fin M, K1 P Q k * J.ofLp k +
      ∑ k : Fin M, ∑ h : Fin M, K2 P Q k h * J.ofLp k * J.ofLp h := rfl

/-- General truncated second-order new Hamiltonian $\mathcal{K}(P, Q, \mathcal{J})$ allowing
$Q$-dependence in $\mathcal{K}_0(P, Q)$ as well as $\mathcal{K}_1(P, Q)$ and
$\mathcal{K}_2(P, Q)$ (lines 371–403 and `\label{condition-A}`–`\label{condition-C}`). -/
def truncHamKFull (K0 : Euc N → Euc N → ℝ) (K1 : Euc N → Euc N → Fin M → ℝ)
    (K2 : Euc N → Euc N → Fin M → Fin M → ℝ) (P Q : Euc N) (J : Euc M) : ℝ :=
  K0 P Q + ∑ k : Fin M, K1 P Q k * J.ofLp k +
    ∑ k : Fin M, ∑ h : Fin M, K2 P Q k h * J.ofLp k * J.ofLp h

lemma truncHamKFull_def (K0 : Euc N → Euc N → ℝ) (K1 : Euc N → Euc N → Fin M → ℝ)
    (K2 : Euc N → Euc N → Fin M → Fin M → ℝ) (P Q : Euc N) (J : Euc M) :
    truncHamKFull K0 K1 K2 P Q J = K0 P Q + ∑ k : Fin M, K1 P Q k * J.ofLp k +
      ∑ k : Fin M, ∑ h : Fin M, K2 P Q k h * J.ofLp k * J.ofLp h := rfl

/-- Momentum map $p(P, q, \mathcal{J}) = \nabla_q S(P, q, \mathcal{J})$. -/
def genMomentum (S1 : Euc N → Euc N → Fin M → ℝ) (S2 : Euc N → Euc N → Fin M → Fin M → ℝ)
    (P q : Euc N) (J : Euc M) : Euc N := gradient (fun q' ↦ truncGenFun S1 S2 P q' J) q

/-- Coordinate map $Q(P, q, \mathcal{J}) = \nabla_P S(P, q, \mathcal{J})$. -/
def genAngle (S1 : Euc N → Euc N → Fin M → ℝ) (S2 : Euc N → Euc N → Fin M → Fin M → ℝ)
    (P q : Euc N) (J : Euc M) : Euc N := gradient (fun P' ↦ truncGenFun S1 S2 P' q J) P

private lemma euclideanSpace_sum_single (v : Euc N) :
    v = ∑ i : Fin N, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v).symm

private lemma fderiv_apply_eq_sum_single {f : Euc N → ℝ} {p : Euc N} (v : Euc N) :
    fderiv ℝ f p v = ∑ i : Fin N, partialDerivP f p i * v.ofLp i := by
  conv_lhs => rw [euclideanSpace_sum_single v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, partialDerivP_def, mul_comm]

private lemma sndFDeriv_apply_eq_sum_single {f : Euc N → ℝ} {p : Euc N} (u v : Euc N) :
    fderiv ℝ (fderiv ℝ f) p u v =
      ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P f p i j * u.ofLp i * v.ofLp j := by
  conv_lhs => rw [euclideanSpace_sum_single u]
  rw [map_sum, sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul]; conv_lhs => rw [euclideanSpace_sum_single v]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, partialDeriv2P_def]; ring

private lemma gradient_ofLp_eq_partialDerivQ {f : Euc N → Euc N → ℝ} {p q : Euc N} (i : Fin N) :
    (gradient (f p) q).ofLp i = partialDerivQ f p q i := by
  have h1 := EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin N) (gradient (f p) q) i
  rw [EuclideanSpace.basisFun_apply, real_inner_comm, inner_gradient_left] at h1
  exact h1.symm

private lemma hasDerivAt_mul_continuousAt_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun t : ℝ ↦ t * g t) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * g (0 + t) - 0 * g 0)) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]; field_simp [ht]
  exact (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hslope.symm

private lemma deriv2_linear_zero {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (c : ℝ) :
    deriv (deriv (fun t ↦ f t + c * g t)) 0 = deriv (deriv f) 0 + c * deriv (deriv g) 0 := by
  have hev : deriv (fun t ↦ f t + c * g t) =ᶠ[𝓝 0] fun t ↦ deriv f t + c * deriv g t := by
    filter_upwards [(hf.of_le one_le_two).eventually (by simp),
      (hg.of_le one_le_two).eventually (by simp)] with t hft hgt
    exact (hft.differentiableAt one_ne_zero).hasDerivAt.add
      ((hgt.differentiableAt one_ne_zero).hasDerivAt.const_mul c) |>.deriv
  have hdf := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact hev.deriv_eq.trans (hdf.hasDerivAt.add (hdg.hasDerivAt.const_mul c)).deriv

private lemma deriv2_add_zero {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun t ↦ f t + g t)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  simpa using deriv2_linear_zero hf hg 1

private lemma deriv2_sub_zero {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun t ↦ f t - g t)) 0 = deriv (deriv f) 0 - deriv (deriv g) 0 := by
  simpa [sub_eq_add_neg] using deriv2_linear_zero hf hg (-1)

private lemma deriv2_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) 0) :
    deriv (deriv (fun t ↦ ∑ i ∈ s, f i t)) 0 = ∑ i ∈ s, deriv (deriv (f i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [deriv2_add_zero (hf x (Finset.mem_insert_self x s))
      (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma gradient_truncGenFun_poly {g0 x : Euc N} {g1 : Euc N → Fin M → ℝ}
    {g2 : Euc N → Fin M → Fin M → ℝ}
    (h1 : ∀ k, DifferentiableAt ℝ (fun y ↦ g1 y k) x)
    (h2 : ∀ k h, DifferentiableAt ℝ (fun y ↦ g2 y k h) x) (J : Euc M) :
    gradient (fun y ↦ ⟪g0, y⟫_ℝ + ∑ k : Fin M, g1 y k * J.ofLp k +
      ∑ k : Fin M, ∑ h : Fin M, g2 y k h * J.ofLp k * J.ofLp h) x =
      g0 + ∑ k : Fin M, J.ofLp k • gradient (fun y ↦ g1 y k) x +
        ∑ k : Fin M, ∑ h : Fin M, (J.ofLp k * J.ofLp h) • gradient (fun y ↦ g2 y k h) x := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  have hd0 := (InnerProductSpace.toDual ℝ (Euc N) g0).hasFDerivAt (x := x)
  have hd1 : HasFDerivAt (fun y ↦ ∑ k : Fin M, g1 y k * J.ofLp k)
      (∑ k : Fin M, J.ofLp k • InnerProductSpace.toDual ℝ _ (gradient (fun y ↦ g1 y k) x)) x :=
    HasFDerivAt.fun_sum fun k _ ↦ (((h1 k).hasGradientAt.hasFDerivAt).mul_const
      (J.ofLp k)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hd2 : HasFDerivAt
      (fun y ↦ ∑ k : Fin M, ∑ h : Fin M, g2 y k h * J.ofLp k * J.ofLp h)
      (∑ k : Fin M, ∑ h : Fin M, (J.ofLp k * J.ofLp h) •
        InnerProductSpace.toDual ℝ _ (gradient (fun y ↦ g2 y k h) x)) x :=
    HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun h _ ↦
      ((((h2 k h).hasGradientAt.hasFDerivAt).mul_const (J.ofLp k)).mul_const
        (J.ofLp h)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  exact ((hd0.add hd1).add hd2).congr_fderiv (by simp only [map_add, map_sum, map_smul])

private lemma genMomentum_eq {S1 : Euc N → Euc N → Fin M → ℝ}
    {S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hS1 : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2 : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q) (J : Euc M) :
    genMomentum S1 S2 P q J = P + ∑ k : Fin M, J.ofLp k • gradient (fun q' ↦ S1 P q' k) q +
      ∑ k : Fin M, ∑ h : Fin M, (J.ofLp k * J.ofLp h) • gradient (fun q' ↦ S2 P q' k h) q :=
  gradient_truncGenFun_poly (g0 := P) hS1 hS2 J

private lemma genAngle_eq {S1 : Euc N → Euc N → Fin M → ℝ}
    {S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hS1 : ∀ k, DifferentiableAt ℝ (fun P' ↦ S1 P' q k) P)
    (hS2 : ∀ k h, DifferentiableAt ℝ (fun P' ↦ S2 P' q k h) P) (J : Euc M) :
    genAngle S1 S2 P q J = q + ∑ k : Fin M, J.ofLp k • gradient (fun P' ↦ S1 P' q k) P +
      ∑ k : Fin M, ∑ h : Fin M, (J.ofLp k * J.ofLp h) • gradient (fun P' ↦ S2 P' q k h) P := by
  have hcomm : (fun P' ↦ truncGenFun S1 S2 P' q J) =
      fun P' ↦ ⟪q, P'⟫_ℝ + ∑ k : Fin M, S1 P' q k * J.ofLp k +
        ∑ k : Fin M, ∑ h : Fin M, S2 P' q k h * J.ofLp k * J.ofLp h :=
    funext fun P' ↦ by simp only [truncGenFun_def, real_inner_comm P' q]
  rw [genAngle, hcomm]; exact gradient_truncGenFun_poly (g0 := q) hS1 hS2 J

private lemma genMomentum_zero {S1 : Euc N → Euc N → Fin M → ℝ}
    {S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hS1 : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2 : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q) :
    genMomentum S1 S2 P q 0 = P := by rw [genMomentum_eq hS1 hS2 0]; simp

private lemma genAngle_zero {S1 : Euc N → Euc N → Fin M → ℝ}
    {S2 : Euc N → Euc N → Fin M → Fin M → ℝ} (P q : Euc N) :
    genAngle S1 S2 P q 0 = q := by
  have h0 : (fun P' ↦ truncGenFun S1 S2 P' q 0) = fun P' ↦ ⟪q, P'⟫_ℝ :=
    funext fun P' ↦ by simp [truncGenFun_def, real_inner_comm]
  rw [genAngle, h0]
  exact ((hasGradientAt_iff_hasFDerivAt ..).mpr
    (InnerProductSpace.toDual ℝ (Euc N) q).hasFDerivAt).gradient

private lemma hasDerivAt_genMomentum_line {S1 : Euc N → Euc N → Fin M → ℝ}
    {S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hS1 : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2 : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q) (v : Euc M) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ genMomentum S1 S2 P q (s • v))
      ((∑ k : Fin M, v.ofLp k • gradient (fun q' ↦ S1 P q' k) q) +
        (2 * t) • (∑ k : Fin M, ∑ h : Fin M,
          (v.ofLp k * v.ofLp h) • gradient (fun q' ↦ S2 P q' k h) q)) t := by
  set a : Euc N := ∑ k : Fin M, v.ofLp k • gradient (fun q' ↦ S1 P q' k) q
  set b : Euc N :=
    ∑ k : Fin M, ∑ h : Fin M, (v.ofLp k * v.ofLp h) • gradient (fun q' ↦ S2 P q' k h) q
  have hfun : (fun s : ℝ ↦ genMomentum S1 S2 P q (s • v)) = fun s ↦ P + s • a + s ^ 2 • b := by
    funext s; rw [genMomentum_eq hS1 hS2 (s • v)]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, a, b, Finset.smul_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ by
        rw [smul_smul]; congr 1; ring
  rw [hfun]
  exact (((hasDerivAt_id' t).smul_const a).const_add P |>.congr_deriv (one_smul ℝ a)).add
    (((hasDerivAt_pow 2 t).smul_const b).congr_deriv (by simp))

private lemma contDiff_genMomentum {S1 : Euc N → Euc N → Fin M → ℝ}
    {S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hS1 : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2 : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q) :
    ContDiff ℝ 3 (fun J : Euc M ↦ genMomentum S1 S2 P q J) := by
  rw [show (fun J : Euc M ↦ genMomentum S1 S2 P q J) = _ from funext (genMomentum_eq hS1 hS2)]
  exact (contDiff_const.add (ContDiff.sum fun k _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.smul contDiff_const)).add
    (ContDiff.sum fun k _ ↦ ContDiff.sum fun h _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.mul
        (EuclideanSpace.proj (𝕜 := ℝ) h).contDiff).smul contDiff_const)

private lemma eq_zero_of_isLittleO_norm_sq_at_zero {f : Euc M → ℝ}
    (hf : f =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2) : f 0 = 0 := by
  have h0 := ((Asymptotics.isLittleO_iff.1 hf) zero_lt_one).self_of_nhds
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    norm_le_zero_iff] at h0
  exact h0

private lemma hasDerivAt_zero_of_isLittleO_norm_sq {f : Euc M → ℝ}
    (hf : f =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2) (v : Euc M) :
    HasDerivAt (fun t : ℝ ↦ f (t • v)) 0 0 := by
  have h0 : f 0 = 0 := eq_zero_of_isLittleO_norm_sq_at_zero hf
  rw [hasDerivAt_iff_isLittleO]; simp only [zero_smul, h0, sub_zero, smul_zero]
  have hc : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
  have hlim : Tendsto (fun t : ℝ ↦ t • v) (𝓝 (0 : ℝ)) (𝓝 (0 : Euc M)) := by
    simpa only [zero_smul] using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
  refine (hf.comp_tendsto hlim).trans_isBigO ?_
  rw [Asymptotics.isBigO_iff]; refine ⟨‖v‖ ^ 2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simp only [Function.comp_apply, Real.norm_eq_abs, norm_smul, mul_pow,
    abs_of_nonneg (mul_nonneg (sq_nonneg |t|) (sq_nonneg ‖v‖))]
  have hsq : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
  nlinarith [sq_nonneg ‖v‖]

private lemma second_deriv_eq_zero_of_isLittleO_norm_sq {f : Euc M → ℝ}
    (hf : f =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2) (v : Euc M)
    (hf_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ f (t • v)) 0) :
    deriv (deriv (fun t : ℝ ↦ f (t • v))) 0 = 0 := by
  set g : ℝ → ℝ := fun t ↦ f (t • v)
  have hg0 : g 0 = 0 := by simpa [g] using eq_zero_of_isLittleO_norm_sq_at_zero hf
  have hg'0 : deriv g 0 = 0 := (hasDerivAt_zero_of_isLittleO_norm_sq hf v).deriv
  have hc_line : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
  have hlim : Tendsto (fun t : ℝ ↦ t • v) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : Euc M)) := by
    have ht : Tendsto (fun t : ℝ ↦ t • v) (𝓝 (0 : ℝ)) (𝓝 (0 : Euc M)) := by
      simpa only [zero_smul] using hc_line.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have hgo : g =o[𝓝[≠] (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
    refine (hf.comp_tendsto hlim).trans_isBigO ?_
    rw [Asymptotics.isBigO_iff]; refine ⟨‖v‖ ^ 2, Filter.Eventually.of_forall fun t ↦ ?_⟩
    simp only [Function.comp_apply, Real.norm_eq_abs, norm_smul, mul_pow, sq_abs,
      abs_of_nonneg (sq_nonneg t), abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖v‖))]
    linarith
  obtain ⟨δ, hδ, hcd_ball⟩ : ∃ δ > 0, ∀ t ∈ Icc (-δ) δ, ContDiffAt ℝ 2 g t := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hf_cd.eventually (by simp))
    refine ⟨ε / 2, half_pos hε, fun t ht ↦ hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  by_contra hne
  set c := |deriv (deriv g) 0| / 8; have hc : 0 < c := by positivity
  obtain ⟨δ₁, hδ₁, hT⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le hcd_ball hc
  obtain ⟨δ₂, hδ₂, hgo_ball⟩ := Metric.mem_nhdsWithin_iff.1 ((Asymptotics.isLittleO_iff.1 hgo) hc)
  set t := min (min δ (δ₁ / 2)) (δ₂ / 2)
  have ht_pos : 0 < t := lt_min (lt_min hδ (half_pos hδ₁)) (half_pos hδ₂)
  have ht_le_δ : t ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have ht_lt_δ₁ : t < δ₁ := by
    have hle : t ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have h1 := hT 0 ⟨by linarith, by linarith⟩ t ⟨by linarith, ht_le_δ⟩
    (by rw [sub_zero, abs_of_pos ht_pos]; exact ht_lt_δ₁)
  rw [TauCeti.taylorWithinEval_univ_two, hg0, hg'0] at h1
  simp only [zero_mul, add_zero, zero_add, sub_zero] at h1
  have ht_mem2 : t ∈ Metric.ball 0 δ₂ ∩ ({0} : Set ℝ)ᶜ :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        linarith [min_le_right (min δ (δ₁ / 2)) (δ₂ / 2)], ht_pos.ne'⟩
  have h2 : |g t| ≤ c * t ^ 2 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using hgo_ball ht_mem2
  have htri : |(1 / 2 : ℝ) * deriv (deriv g) 0 * t ^ 2| ≤
      |g t| + |g t - (1 / 2 : ℝ) * deriv (deriv g) 0 * t ^ 2| := by
    have hsub := abs_sub_le ((1 / 2 : ℝ) * deriv (deriv g) 0 * t ^ 2) (g t) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at hsub; linarith
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (sq_nonneg t)] at htri
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hcontra : (1 / 2 : ℝ) * |deriv (deriv g) 0| ≤ 2 * c := by nlinarith
  simp only [c] at hcontra; linarith [abs_pos.mpr hne]

private lemma truncHamK_indep_line (K0 : Euc N → ℝ) (K1 : Euc N → Fin M → ℝ)
    (K2 : Euc N → Fin M → Fin M → ℝ) (S1 : Euc N → Euc N → Fin M → ℝ)
    (S2 : Euc N → Euc N → Fin M → Fin M → ℝ) (P q : Euc N) (v : Euc M) :
    (fun t : ℝ ↦ truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P
        (genAngle S1 S2 P q (t • v)) (t • v)) =
      fun t ↦ K0 P + (∑ a : Fin M, K1 P a * v.ofLp a) * t +
        (∑ a : Fin M, ∑ b : Fin M, K2 P a b * v.ofLp a * v.ofLp b) * t ^ 2 := by
  funext t; simp only [truncHamK_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Zeroth-order Von Zeipel condition** (`condition-A`, line 445 of `arXiv:2212.14243v1`). -/
theorem vonZeipel_order0 {H0 K0 : Euc N → ℝ} {H1 K1 S1 : Euc N → Euc N → Fin M → ℝ}
    {H2 K2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hS1q : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2q : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q)
    (hHJ : (fun J : Euc M ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamK K0 K1 K2 P (genAngle S1 S2 P q J) J) =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2) :
    K0 P = H0 P := by
  have hval := eq_zero_of_isLittleO_norm_sq_at_zero hHJ
  simp only [truncHamH_def, truncHamK_def, genMomentum_zero hS1q hS2q, genAngle_zero,
    WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hval
  linarith

private lemma hasDerivAt_truncHamH_line_zero {H0 : Euc N → ℝ}
    {H1 S1 : Euc N → Euc N → Fin M → ℝ} {H2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ}
    {P q : Euc N} (hH0 : DifferentiableAt ℝ H0 P)
    (hH1 : ∀ k, ContinuousAt (fun p ↦ H1 p q k) P)
    (hH2 : ∀ k h, ContinuousAt (fun p ↦ H2 p q k h) P)
    (hS1q : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2q : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q) (v : Euc M) :
    HasDerivAt (fun t : ℝ ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q (t • v)) q (t • v))
      ((∑ k : Fin M, (∑ i : Fin N, partialDerivP H0 P i *
          partialDerivQ (fun p q' ↦ S1 p q' k) P q i) * v.ofLp k) +
        ∑ k : Fin M, H1 P q k * v.ofLp k) 0 := by
  set γ : ℝ → Euc N := fun t ↦ genMomentum S1 S2 P q (t • v)
  set a : Euc N := ∑ k : Fin M, v.ofLp k • gradient (fun q' ↦ S1 P q' k) q
  have hγ0 : γ 0 = P := by simp [γ, genMomentum_zero hS1q hS2q]
  have hγ_d : HasDerivAt γ a 0 := by simpa [γ, a] using hasDerivAt_genMomentum_line hS1q hS2q v 0
  have h0_d : HasDerivAt (fun t : ℝ ↦ H0 (γ t)) (fderiv ℝ H0 P a) 0 := by
    have hH0' : DifferentiableAt ℝ H0 (γ 0) := by rwa [hγ0]
    simpa only [Function.comp_def, hγ0] using hH0'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_d
  have h1_d : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin M, H1 (γ t) q k * (t • v).ofLp k)
      (∑ k : Fin M, H1 P q k * v.ofLp k) 0 := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hrew : (fun t : ℝ ↦ H1 (γ t) q k * (t • v).ofLp k) =
        fun t ↦ t * (H1 (γ t) q k * v.ofLp k) :=
      funext fun t ↦ by simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew]; have hc1 : ContinuousAt (fun p ↦ H1 p q k) (γ 0) := hγ0.symm ▸ hH1 k
    simpa [hγ0] using hasDerivAt_mul_continuousAt_zero
      ((ContinuousAt.comp hc1 hγ_d.continuousAt).mul continuousAt_const)
  have h2_d : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin M, ∑ h : Fin M,
      H2 (γ t) q k h * (t • v).ofLp k * (t • v).ofLp h) 0 0 := by
    rw [show (0 : ℝ) = ∑ _k : Fin M, ∑ _h : Fin M, (0 : ℝ) by simp]
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun h _ ↦ ?_
    have hrew : (fun t : ℝ ↦ H2 (γ t) q k h * (t • v).ofLp k * (t • v).ofLp h) =
        fun t ↦ t * (t * (H2 (γ t) q k h * v.ofLp k * v.ofLp h)) :=
      funext fun t ↦ by simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew]; have hc2 : ContinuousAt (fun p ↦ H2 p q k h) (γ 0) := hγ0.symm ▸ hH2 k h
    simpa using hasDerivAt_mul_continuousAt_zero (continuousAt_id.mul
      (((ContinuousAt.comp hc2 hγ_d.continuousAt).mul continuousAt_const).mul continuousAt_const))
  refine ((h0_d.add h1_d).add h2_d).congr_deriv ?_
  rw [add_zero]; congr 1; simp only [a, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_apply_eq_sum_single]
  have hg : ∀ i, (gradient (fun q' ↦ S1 P q' k) q).ofLp i =
      partialDerivQ (fun p q' ↦ S1 p q' k) P q i := fun i ↦
    gradient_ofLp_eq_partialDerivQ (f := fun p q' ↦ S1 p q' k) i
  simp_rw [hg]; ring

/-- **First-order Von Zeipel condition** (`condition-B`, line 448 of `arXiv:2212.14243v1`). -/
theorem vonZeipel_order1 {H0 K0 : Euc N → ℝ} {H1 K1 S1 : Euc N → Euc N → Fin M → ℝ}
    {H2 K2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hH0 : DifferentiableAt ℝ H0 P)
    (hH1 : ∀ k, ContinuousAt (fun p ↦ H1 p q k) P)
    (hH2 : ∀ k h, ContinuousAt (fun p ↦ H2 p q k h) P)
    (hK1 : ∀ k, ContinuousAt (fun Q ↦ K1 P Q k) q)
    (hK2 : ∀ k h, ContinuousAt (fun Q ↦ K2 P Q k h) q)
    (hS1q : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2q : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q)
    (hS1P : ∀ k, DifferentiableAt ℝ (fun P' ↦ S1 P' q k) P)
    (hS2P : ∀ k h, DifferentiableAt ℝ (fun P' ↦ S2 P' q k h) P)
    (hHJ : (fun J : Euc M ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamK K0 K1 K2 P (genAngle S1 S2 P q J) J) =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2)
    (k : Fin M) :
    K1 P q k = (∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S1 p q' k) P q i) +
      H1 P q k := by
  set ek : Euc M := EuclideanSpace.single k 1
  set Qline : ℝ → Euc N := fun t ↦ genAngle S1 S2 P q (t • ek)
  have hQ0 : Qline 0 = q := by simp [Qline, genAngle_zero]
  have hQ_cont0 : ContinuousAt Qline 0 := by simp_rw [Qline, genAngle_eq hS1P hS2P]; fun_prop
  have hH_line := hasDerivAt_truncHamH_line_zero hH0 hH1 hH2 hS1q hS2q ek
  have hK1_line : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin M, K1 P (Qline t) j * (t • ek).ofLp j)
      (K1 P q k) 0 := by
    have hfun : (fun t : ℝ ↦ ∑ j : Fin M, K1 P (Qline t) j * (t • ek).ofLp j) =
        fun t ↦ t * K1 P (Qline t) k := funext fun t ↦ by
      rw [Finset.sum_eq_single k]; · simp [ek, mul_comm]
      · intro j _ hjk; simp [ek, hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hfun]; have hc1 : ContinuousAt (fun Q ↦ K1 P Q k) (Qline 0) := hQ0.symm ▸ hK1 k
    simpa [hQ0] using hasDerivAt_mul_continuousAt_zero (ContinuousAt.comp hc1 hQ_cont0)
  have hK2_line : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin M, ∑ h : Fin M,
      K2 P (Qline t) j h * (t • ek).ofLp j * (t • ek).ofLp h) 0 0 := by
    have hfun : (fun t : ℝ ↦ ∑ j : Fin M, ∑ h : Fin M,
        K2 P (Qline t) j h * (t • ek).ofLp j * (t • ek).ofLp h) =
        fun t ↦ t * (t * K2 P (Qline t) k k) := funext fun t ↦ by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]; · simp [ek]; ring
        · intro h _ hhk; simp [ek, hhk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · intro j _ hjk; simp [ek, hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hfun]; have hc2 : ContinuousAt (fun Q ↦ K2 P Q k k) (Qline 0) := hQ0.symm ▸ hK2 k k
    simpa using hasDerivAt_mul_continuousAt_zero
      (continuousAt_id.mul (ContinuousAt.comp hc2 hQ_cont0))
  have hdiff_line := hH_line.sub (((hasDerivAt_const (0 : ℝ) (K0 P)).add hK1_line).add hK2_line)
  have heq := hdiff_line.unique (hasDerivAt_zero_of_isLittleO_norm_sq hHJ ek)
  have hsum1 : ∑ j : Fin M, (∑ i : Fin N, partialDerivP H0 P i *
      partialDerivQ (fun p q' ↦ S1 p q' j) P q i) * ek.ofLp j =
      ∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S1 p q' k) P q i := by
    rw [Finset.sum_eq_single k]; · simp [ek]
    · intro j _ hjk; simp [ek, hjk]
    · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
  have hsum2 : ∑ j : Fin M, H1 P q j * ek.ofLp j = H1 P q k := by
    rw [Finset.sum_eq_single k]; · simp [ek]
    · intro j _ hjk; simp [ek, hjk]
    · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
  rw [hsum1, hsum2] at heq; linarith

/-- Quadratic coefficient matrix $Q_{k,h}(P, q)$ of $\mathcal{H}(\nabla_q S, q, \mathcal{J})$. -/
private def vzQuadForm (H0 : Euc N → ℝ) (H1 S1 : Euc N → Euc N → Fin M → ℝ)
    (H2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ) (P q : Euc N) (k h : Fin M) : ℝ :=
  (∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S2 p q' k h) P q i) +
    (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 P i j *
      partialDerivQ (fun p q' ↦ S1 p q' k) P q i * partialDerivQ (fun p q' ↦ S1 p q' h) P q j +
    (∑ i : Fin N, partialDerivQ (fun p q' ↦ S1 p q' k) P q i *
      partialDerivP (fun p ↦ H1 p q h) P i) + H2 P q k h

private lemma second_deriv_truncHamH_line {H0 : Euc N → ℝ}
    {H1 S1 : Euc N → Euc N → Fin M → ℝ} {H2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ}
    {P q : Euc N} (hH0 : ContDiffAt ℝ 2 H0 P)
    (hH1 : ∀ k, ContDiffAt ℝ 2 (fun p ↦ H1 p q k) P)
    (hH2 : ∀ k h, ContDiffAt ℝ 2 (fun p ↦ H2 p q k h) P)
    (hS1q : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2q : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q) (v : Euc M) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q (t • v)) q (t • v)) 0 ∧
      deriv (deriv (fun t : ℝ ↦
        truncHamH H0 H1 H2 (genMomentum S1 S2 P q (t • v)) q (t • v))) 0 =
      2 * ∑ k : Fin M, ∑ h : Fin M, vzQuadForm H0 H1 S1 H2 S2 P q k h * v.ofLp k * v.ofLp h := by
  set γ : ℝ → Euc N := fun t ↦ genMomentum S1 S2 P q (t • v)
  set a : Euc N := ∑ k : Fin M, v.ofLp k • gradient (fun q' ↦ S1 P q' k) q
  set b : Euc N :=
    ∑ k : Fin M, ∑ h : Fin M, (v.ofLp k * v.ofLp h) • gradient (fun q' ↦ S2 P q' k h) q
  have hγ_eq : ∀ t : ℝ, γ t = P + t • a + t ^ 2 • b := fun t ↦ by
    simp only [γ, genMomentum_eq hS1q hS2q (t • v), WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      a, b, Finset.smul_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ by
        rw [smul_smul]; congr 1; ring
  have hγ0 : γ 0 = P := by simp [hγ_eq]
  have hγ_cd : ContDiffAt ℝ 2 γ 0 := by
    rw [show γ = fun t : ℝ ↦ P + t • a + t ^ 2 • b from funext hγ_eq]; fun_prop
  have hγ_d0 : HasDerivAt γ a 0 := by
    simpa [γ, a, b] using hasDerivAt_genMomentum_line hS1q hS2q v 0
  have hγ' : deriv γ 0 = a := hγ_d0.deriv
  have hγ'' : iteratedDeriv 2 γ 0 = (2 : ℝ) • b := by
    have hd : deriv γ = fun t : ℝ ↦ a + (2 * t) • b := funext fun t ↦ by
      simpa [γ, a, b] using (hasDerivAt_genMomentum_line hS1q hS2q v t).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).smul_const b).const_add a |>.deriv
  have h0_cd : ContDiffAt ℝ 2 (fun t ↦ H0 (γ t)) 0 := (hγ0.symm ▸ hH0).comp 0 hγ_cd
  have h0_d2 : deriv (deriv (fun t ↦ H0 (γ t))) 0 =
      fderiv ℝ (fderiv ℝ H0) P a a + fderiv ℝ H0 P ((2 : ℝ) • b) := by
    have h := TauCeti.iteratedDeriv_two_comp (hγ0.symm ▸ hH0) hγ_cd
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    simpa [Function.comp_def, hγ0, hγ', hγ''] using h
  have h1_cd : ∀ k, ContDiffAt ℝ 2 (fun t : ℝ ↦ H1 (γ t) q k * (t * v.ofLp k)) 0 := fun k ↦
    ((hγ0.symm ▸ hH1 k).comp 0 hγ_cd).mul (contDiffAt_id.mul contDiffAt_const)
  have h1_d2 : ∀ k, deriv (deriv (fun t : ℝ ↦ H1 (γ t) q k * (t * v.ofLp k))) 0 =
      2 * (fderiv ℝ (fun p ↦ H1 p q k) P a * v.ofLp k) := fun k ↦ by
    have hf1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ H1 (γ t) q k) 0 := (hγ0.symm ▸ hH1 k).comp 0 hγ_cd
    have hg1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t * v.ofLp k) 0 := contDiffAt_id.mul contDiffAt_const
    have hmul := TauCeti.fderiv_fderiv_mul_apply hf1 hg1 1 1
    rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv,
      TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv,
      TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hmul
    simp only [mul_one, one_smul, iteratedDeriv_succ, iteratedDeriv_zero,
      fderiv_apply_one_eq_deriv, zero_mul] at hmul
    have hfd1 : deriv (fun t : ℝ ↦ H1 (γ t) q k) 0 = fderiv ℝ (fun p ↦ H1 p q k) P a := by
      have hdH : DifferentiableAt ℝ (fun p ↦ H1 p q k) (γ 0) :=
        hγ0.symm ▸ (hH1 k).differentiableAt (by norm_num)
      simpa only [Function.comp_def, hγ0] using
        (hdH.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_d0).deriv
    change deriv (deriv ((fun t ↦ H1 (γ t) q k) * (fun t ↦ t * v.ofLp k))) 0 = _
    rw [hmul, show deriv (fun t : ℝ ↦ t * v.ofLp k) 0 = v.ofLp k by simp,
      show deriv (deriv (fun t : ℝ ↦ t * v.ofLp k)) 0 = 0 by simp, hfd1]; ring
  have h2_cd : ∀ k h, ContDiffAt ℝ 2
      (fun t : ℝ ↦ H2 (γ t) q k h * (t * v.ofLp k) * (t * v.ofLp h)) 0 := fun k h ↦
    (((hγ0.symm ▸ hH2 k h).comp 0 hγ_cd).mul (contDiffAt_id.mul contDiffAt_const)).mul
      (contDiffAt_id.mul contDiffAt_const)
  have h2_d2 : ∀ k h, deriv (deriv (fun t : ℝ ↦
      H2 (γ t) q k h * (t * v.ofLp k) * (t * v.ofLp h))) 0 =
      2 * (H2 P q k h * v.ofLp k * v.ofLp h) := fun k h ↦ by
    have hrew : (fun t : ℝ ↦ H2 (γ t) q k h * (t * v.ofLp k) * (t * v.ofLp h)) =
        (fun t : ℝ ↦ H2 (γ t) q k h) * (fun t : ℝ ↦ v.ofLp k * v.ofLp h * t ^ 2) :=
      funext fun t ↦ by simp only [Pi.mul_apply]; ring
    rw [hrew]
    have hf2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ H2 (γ t) q k h) 0 := (hγ0.symm ▸ hH2 k h).comp 0 hγ_cd
    have hg2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ v.ofLp k * v.ofLp h * t ^ 2) 0 :=
      contDiffAt_const.mul (contDiffAt_id.pow 2)
    have hmul := TauCeti.fderiv_fderiv_mul_apply hf2 hg2 1 1
    rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv,
      TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv,
      TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hmul
    simp only [mul_one, one_smul, iteratedDeriv_succ, iteratedDeriv_zero,
      fderiv_apply_one_eq_deriv] at hmul
    have hg2_d1 : deriv (fun t : ℝ ↦ v.ofLp k * v.ofLp h * t ^ 2) 0 = 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (v.ofLp k * v.ofLp h)).deriv.trans (by simp)
    have hg2_d2 : deriv (deriv (fun t : ℝ ↦ v.ofLp k * v.ofLp h * t ^ 2)) 0 =
        2 * (v.ofLp k * v.ofLp h) := by
      simpa using TauCeti.deriv_deriv_quadratic (0 : ℝ) 0 (v.ofLp k * v.ofLp h) 0
    rw [hmul, hg2_d1, hg2_d2, hγ0]; ring
  have hsum1_cd := ContDiffAt.sum (s := Finset.univ) fun k _ ↦ h1_cd k
  have hsum2_cd := ContDiffAt.sum (s := Finset.univ) fun k _ ↦
    ContDiffAt.sum (s := Finset.univ) fun h _ ↦ h2_cd k h
  have htot_eq : (fun t : ℝ ↦ truncHamH H0 H1 H2 (γ t) q (t • v)) =
      fun t ↦ H0 (γ t) + (∑ k : Fin M, H1 (γ t) q k * (t * v.ofLp k)) +
        ∑ k : Fin M, ∑ h : Fin M, H2 (γ t) q k h * (t * v.ofLp k) * (t * v.ofLp h) :=
    funext fun t ↦ by simp [truncHamH_def]
  rw [htot_eq]; refine ⟨(h0_cd.add hsum1_cd).add hsum2_cd, ?_⟩
  rw [deriv2_add_zero (h0_cd.add hsum1_cd) hsum2_cd, deriv2_add_zero h0_cd hsum1_cd,
    deriv2_sum_zero Finset.univ (fun k _ ↦ h1_cd k),
    deriv2_sum_zero Finset.univ (fun k _ ↦ ContDiffAt.sum fun h _ ↦ h2_cd k h)]
  simp_rw [deriv2_sum_zero Finset.univ (fun h _ ↦ h2_cd _ h), h0_d2, h1_d2, h2_d2]
  have hpiece_b : fderiv ℝ H0 P ((2 : ℝ) • b) = 2 * ∑ k : Fin M, ∑ h : Fin M,
      (∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S2 p q' k h) P q i) *
        v.ofLp k * v.ofLp h := by
    rw [map_smul, smul_eq_mul]; congr 1; simp only [b, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [fderiv_apply_eq_sum_single]
    have hg : ∀ i, (gradient (fun q' ↦ S2 P q' k h) q).ofLp i =
        partialDerivQ (fun p q' ↦ S2 p q' k h) P q i := fun i ↦
      gradient_ofLp_eq_partialDerivQ (f := fun p q' ↦ S2 p q' k h) i
    simp_rw [hg, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpiece_aa : fderiv ℝ (fderiv ℝ H0) P a a = 2 * ∑ k : Fin M, ∑ h : Fin M,
      ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 P i j *
        partialDerivQ (fun p q' ↦ S1 p q' k) P q i *
        partialDerivQ (fun p q' ↦ S1 p q' h) P q j) * v.ofLp k * v.ofLp h := by
    rw [sndFDeriv_apply_eq_sum_single]
    have ha_coord : ∀ i : Fin N, a.ofLp i =
        ∑ k : Fin M, v.ofLp k * partialDerivQ (fun p q' ↦ S1 p q' k) P q i := fun i ↦ by
      have hg : ∀ k, (gradient (fun q' ↦ S1 P q' k) q).ofLp i =
          partialDerivQ (fun p q' ↦ S1 p q' k) P q i := fun k ↦
        gradient_ofLp_eq_partialDerivQ (f := fun p q' ↦ S1 p q' k) i
      simp only [a, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, hg]
    have hswap4 : ∀ F : Fin N → Fin N → Fin M → Fin M → ℝ,
        (∑ i, ∑ j, ∑ h, ∑ k, F i j h k) = ∑ k, ∑ h, ∑ i, ∑ j, F i j h k := fun F ↦ by
      have h1 : (∑ p : Fin N × Fin N, ∑ q : Fin M × Fin M, F p.1 p.2 q.1 q.2) =
          ∑ q : Fin M × Fin M, ∑ p : Fin N × Fin N, F p.1 p.2 q.1 q.2 := Finset.sum_comm
      simp_rw [Fintype.sum_prod_type] at h1
      exact h1.trans Finset.sum_comm
    simp_rw [ha_coord, Finset.mul_sum, Finset.sum_mul]
    rw [hswap4]; conv_rhs => simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hpiece_H1 : ∑ k : Fin M, 2 * (fderiv ℝ (fun p ↦ H1 p q k) P a * v.ofLp k) =
      2 * ∑ k : Fin M, ∑ h : Fin M,
        (∑ i : Fin N, partialDerivQ (fun p q' ↦ S1 p q' k) P q i *
          partialDerivP (fun p ↦ H1 p q h) P i) * v.ofLp k * v.ofLp h := by
    rw [← Finset.mul_sum]; congr 1
    have hinner : ∀ h : Fin M, fderiv ℝ (fun p ↦ H1 p q h) P a * v.ofLp h =
        ∑ k : Fin M, (∑ i : Fin N, partialDerivQ (fun p q' ↦ S1 p q' k) P q i *
          partialDerivP (fun p ↦ H1 p q h) P i) * v.ofLp k * v.ofLp h := fun h ↦ by
      simp only [a, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fderiv_apply_eq_sum_single]
      have hg : ∀ i, (gradient (fun q' ↦ S1 P q' k) q).ofLp i =
          partialDerivQ (fun p q' ↦ S1 p q' k) P q i := fun i ↦
        gradient_ofLp_eq_partialDerivQ (f := fun p q' ↦ S1 p q' k) i
      simp_rw [hg, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hinner]; exact Finset.sum_comm
  rw [hpiece_aa, hpiece_b, hpiece_H1]
  simp only [vzQuadForm, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]; ring

private lemma second_deriv_truncHamK_indep_line (K0 : Euc N → ℝ) (K1 : Euc N → Fin M → ℝ)
    (K2 : Euc N → Fin M → Fin M → ℝ) (S1 : Euc N → Euc N → Fin M → ℝ)
    (S2 : Euc N → Euc N → Fin M → Fin M → ℝ) (P q : Euc N) (v : Euc M) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦
        truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q (t • v)) (t • v)) 0 ∧
      deriv (deriv (fun t : ℝ ↦
        truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q (t • v)) (t • v))) 0 =
        2 * ∑ a : Fin M, ∑ b : Fin M, K2 P a b * v.ofLp a * v.ofLp b := by
  rw [truncHamK_indep_line]
  exact ⟨by fun_prop, TauCeti.deriv_deriv_quadratic (K0 P) (∑ a : Fin M, K1 P a * v.ofLp a)
    (∑ a : Fin M, ∑ b : Fin M, K2 P a b * v.ofLp a * v.ofLp b) 0⟩

/-- **Second-order Von Zeipel condition (symmetrized, multi-parameter)** (`condition-C`, line 467
of `arXiv:2212.14243v1`). -/
theorem vonZeipel_order2_symm {H0 K0 : Euc N → ℝ} {H1 S1 : Euc N → Euc N → Fin M → ℝ}
    {K1 : Euc N → Fin M → ℝ} {H2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ}
    {K2 : Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hH0 : ContDiffAt ℝ 2 H0 P)
    (hH1 : ∀ k, ContDiffAt ℝ 2 (fun p ↦ H1 p q k) P)
    (hH2 : ∀ k h, ContDiffAt ℝ 2 (fun p ↦ H2 p q k h) P)
    (hS1q : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2q : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q)
    (hHJ : (fun J : Euc M ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q J) J)
      =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2) (k h : Fin M) :
    K2 P k h + K2 P h k =
      ((∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S2 p q' k h) P q i) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 P i j *
          partialDerivQ (fun p q' ↦ S1 p q' k) P q i *
          partialDerivQ (fun p q' ↦ S1 p q' h) P q j +
        (∑ i : Fin N, partialDerivQ (fun p q' ↦ S1 p q' k) P q i *
          partialDerivP (fun p ↦ H1 p q h) P i) + H2 P q k h) +
      ((∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S2 p q' h k) P q i) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 P i j *
          partialDerivQ (fun p q' ↦ S1 p q' h) P q i *
          partialDerivQ (fun p q' ↦ S1 p q' k) P q j +
        (∑ i : Fin N, partialDerivQ (fun p q' ↦ S1 p q' h) P q i *
          partialDerivP (fun p ↦ H1 p q k) P i) + H2 P q h k) := by
  set B : Fin M → Fin M → ℝ := fun a b ↦ vzQuadForm H0 H1 S1 H2 S2 P q a b - K2 P a b
  have hquad : ∀ v : Euc M, ∑ a : Fin M, ∑ b : Fin M, B a b * v.ofLp a * v.ofLp b = 0 := fun v ↦ by
    obtain ⟨hH_cd, hH_d2⟩ := second_deriv_truncHamH_line hH0 hH1 hH2 hS1q hS2q v
    obtain ⟨hK_cd, hK_d2⟩ := second_deriv_truncHamK_indep_line K0 K1 K2 S1 S2 P q v
    have hdiff_d2 := second_deriv_eq_zero_of_isLittleO_norm_sq hHJ v (hH_cd.sub hK_cd)
    rw [deriv2_sub_zero hH_cd hK_cd, hH_d2, hK_d2] at hdiff_d2
    have hsum_sub : ∑ a : Fin M, ∑ b : Fin M, B a b * v.ofLp a * v.ofLp b =
        (∑ a : Fin M, ∑ b : Fin M, vzQuadForm H0 H1 S1 H2 S2 P q a b * v.ofLp a * v.ofLp b) -
          ∑ a : Fin M, ∑ b : Fin M, K2 P a b * v.ofLp a * v.ofLp b := by
      simp only [B, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hq_single : ∀ a : Fin M, B a a = 0 := fun a ↦ by
    have h1 := hquad (EuclideanSpace.single a 1)
    rw [Finset.sum_eq_single a] at h1
    · rw [Finset.sum_eq_single a] at h1; · simpa using h1
      · exact fun b _ hba ↦ by simp [hba]
      · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
    · exact fun b _ hba ↦ by simp [hba]
    · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
  have hpol : B k h + B h k = 0 := by
    by_cases hkh : k = h
    · subst hkh; rw [hq_single k, add_zero]
    · have hsum := hquad (EuclideanSpace.single k 1 + EuclideanSpace.single h 1)
      simp_rw [show ∀ a : Fin M,
          (EuclideanSpace.single k (1 : ℝ) + EuclideanSpace.single h (1 : ℝ)).ofLp a =
          (if a = k then 1 else 0) + (if a = h then 1 else 0) from fun a ↦ by simp] at hsum
      have hexp : ∑ a : Fin M, ∑ b : Fin M,
          B a b * ((if a = k then (1 : ℝ) else 0) + (if a = h then 1 else 0)) *
            ((if b = k then 1 else 0) + (if b = h then 1 else 0)) =
          B k k + B k h + B h k + B h h := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      rw [hexp, hq_single k, hq_single h] at hsum; linarith
  simp only [B, vzQuadForm] at hpol; linarith

/-- **Single-parameter ($M = 1$) second-order Von Zeipel condition** (`condition-C`, line 467 of
`arXiv:2212.14243v1`). -/
theorem vonZeipel_order2_single {H0 K0 : Euc N → ℝ} {H1 S1 : Euc N → Euc N → Fin 1 → ℝ}
    {K1 : Euc N → Fin 1 → ℝ} {H2 S2 : Euc N → Euc N → Fin 1 → Fin 1 → ℝ}
    {K2 : Euc N → Fin 1 → Fin 1 → ℝ} {P q : Euc N}
    (hH0 : ContDiffAt ℝ 2 H0 P)
    (hH1 : ∀ k, ContDiffAt ℝ 2 (fun p ↦ H1 p q k) P)
    (hH2 : ∀ k h, ContDiffAt ℝ 2 (fun p ↦ H2 p q k h) P)
    (hS1q : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2q : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q)
    (hHJ : (fun J : Euc 1 ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q J) J)
      =o[𝓝 (0 : Euc 1)] fun J ↦ ‖J‖ ^ 2) :
    K2 P 0 0 =
      (∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S2 p q' 0 0) P q i) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 P i j *
          partialDerivQ (fun p q' ↦ S1 p q' 0) P q i *
          partialDerivQ (fun p q' ↦ S1 p q' 0) P q j +
        (∑ i : Fin N, partialDerivQ (fun p q' ↦ S1 p q' 0) P q i *
          partialDerivP (fun p ↦ H1 p q 0) P i) + H2 P q 0 0 := by
  linarith [vonZeipel_order2_symm hH0 hH1 hH2 hS1q hS2q hHJ 0 0]

/-- **Converse sufficiency of the Von Zeipel conditions** (lines 334–481 of
`arXiv:2212.14243v1`). -/
theorem vonZeipel_isLittleO_of_conditions {H0 K0 : Euc N → ℝ}
    {H1 S1 : Euc N → Euc N → Fin M → ℝ} {K1 : Euc N → Fin M → ℝ}
    {H2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {K2 : Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hH0 : ContDiffAt ℝ 3 H0 P)
    (hH1 : ∀ k, ContDiffAt ℝ 3 (fun p ↦ H1 p q k) P)
    (hH2 : ∀ k h, ContDiffAt ℝ 3 (fun p ↦ H2 p q k h) P)
    (hS1q : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2q : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q)
    (hA : K0 P = H0 P)
    (hB : ∀ k : Fin M, K1 P k =
      (∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S1 p q' k) P q i) + H1 P q k)
    (hC : ∀ k h : Fin M, K2 P k h + K2 P h k =
      ((∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S2 p q' k h) P q i) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 P i j *
          partialDerivQ (fun p q' ↦ S1 p q' k) P q i *
          partialDerivQ (fun p q' ↦ S1 p q' h) P q j +
        (∑ i : Fin N, partialDerivQ (fun p q' ↦ S1 p q' k) P q i *
          partialDerivP (fun p ↦ H1 p q h) P i) + H2 P q k h) +
      ((∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S2 p q' h k) P q i) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 P i j *
          partialDerivQ (fun p q' ↦ S1 p q' h) P q i *
          partialDerivQ (fun p q' ↦ S1 p q' k) P q j +
        (∑ i : Fin N, partialDerivQ (fun p q' ↦ S1 p q' h) P q i *
          partialDerivP (fun p ↦ H1 p q k) P i) + H2 P q h k)) :
    (fun J : Euc M ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q J) J)
      =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2 := by
  set F : Euc M → ℝ := fun J ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
    truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q J) J
  have hp0 : genMomentum S1 S2 P q 0 = P := genMomentum_zero hS1q hS2q
  have hp_cd : ContDiffAt ℝ 3 (fun J ↦ genMomentum S1 S2 P q J) 0 :=
    (contDiff_genMomentum hS1q hS2q).contDiffAt
  have hF_cd : ContDiffAt ℝ 3 F 0 := by
    have hH_cd : ContDiffAt ℝ 3 (fun J ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J) 0 :=
      (((hp0.symm ▸ hH0).comp 0 hp_cd).add (ContDiffAt.sum fun k _ ↦
        ((hp0.symm ▸ hH1 k).comp 0 hp_cd).mul
          (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt)).add
        (ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun h _ ↦
          (((hp0.symm ▸ hH2 k h).comp 0 hp_cd).mul
            (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt).mul
            (EuclideanSpace.proj (𝕜 := ℝ) h).contDiff.contDiffAt)
    have hK_cd : ContDiffAt ℝ 3 (fun J : Euc M ↦
        truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q J) J) 0 := by
      have hproj : ∀ k : Fin M, ContDiffAt ℝ 3 (fun J : Euc M ↦ J.ofLp k) 0 :=
        fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
      exact (contDiffAt_const.add (ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul (hproj k))).add
        (ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun h _ ↦
          (contDiffAt_const.mul (hproj k)).mul (hproj h))
    exact hH_cd.sub hK_cd
  have hT := hF_cd.isBigO_sub_taylor_two; simp only [sub_zero] at hT
  have hF0 : F 0 = 0 := by simp [F, truncHamH_def, truncHamK_def, hp0, hA]
  have hF_d1 : ∀ v : Euc M, fderiv ℝ F 0 v = 0 := fun v ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t • v) v 0 :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)
    have hF0' : DifferentiableAt ℝ F ((0 : ℝ) • v) := by
      rw [zero_smul]; exact hF_cd.differentiableAt (by norm_num)
    have hd_line : HasDerivAt (fun t : ℝ ↦ F (t • v)) (fderiv ℝ F 0 v) 0 := by
      simpa only [Function.comp_def, zero_smul] using hF0'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
    have hH_line := hasDerivAt_truncHamH_line_zero (hH0.differentiableAt (by norm_num))
      (fun k ↦ (hH1 k).continuousAt) (fun k h ↦ (hH2 k h).continuousAt) hS1q hS2q v
    have hK_line : HasDerivAt (fun t : ℝ ↦
        truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q (t • v)) (t • v))
        (∑ k : Fin M, K1 P k * v.ofLp k) 0 := by
      rw [truncHamK_indep_line]
      simpa using TauCeti.hasDerivAt_quadratic (K0 P) (∑ k : Fin M, K1 P k * v.ofLp k)
        (∑ k : Fin M, ∑ h : Fin M, K2 P k h * v.ofLp k * v.ofLp h) 0
    rw [hd_line.unique (hH_line.sub hK_line)]; simp only [hB, add_mul, Finset.sum_add_distrib]; ring
  have hF_d2 : ∀ v : Euc M, fderiv ℝ (fderiv ℝ F) 0 v v = 0 := fun v ↦ by
    have h2comp := TauCeti.iteratedDeriv_two_comp (f := F) (γ := fun t : ℝ ↦ t • v) (t := 0)
      (by simpa using hF_cd.of_le (by norm_num)) (contDiffAt_id.smul contDiffAt_const)
    have hγ1 : deriv (fun t : ℝ ↦ t • v) 0 = v :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v)).deriv
    have hγ2 : iteratedDeriv 2 (fun t : ℝ ↦ t • v) 0 = 0 := by
      simpa using congrFun (TauCeti.iteratedDeriv_two_const_add_smul (0 : Euc M) v) 0
    simp only [zero_smul, hγ1, hγ2, map_zero, add_zero, iteratedDeriv_succ, iteratedDeriv_zero,
      Function.comp_def] at h2comp
    rw [← h2comp]
    obtain ⟨hH_cd, hH_d2⟩ := second_deriv_truncHamH_line (hH0.of_le (by norm_num))
      (fun k ↦ (hH1 k).of_le (by norm_num)) (fun k h ↦ (hH2 k h).of_le (by norm_num)) hS1q hS2q v
    obtain ⟨hK_cd, hK_d2⟩ := second_deriv_truncHamK_indep_line K0 K1 K2 S1 S2 P q v
    rw [deriv2_sub_zero hH_cd hK_cd, hH_d2, hK_d2]
    set Q : Fin M → Fin M → ℝ := vzQuadForm H0 H1 S1 H2 S2 P q
    have hswap : ∑ a : Fin M, ∑ b : Fin M, (Q a b - K2 P a b) * v.ofLp a * v.ofLp b =
        ∑ a : Fin M, ∑ b : Fin M, (Q b a - K2 P b a) * v.ofLp a * v.ofLp b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hadd : 2 * ∑ a : Fin M, ∑ b : Fin M, (Q a b - K2 P a b) * v.ofLp a * v.ofLp b =
        ∑ a : Fin M, ∑ b : Fin M,
          ((Q a b + Q b a) - (K2 P a b + K2 P b a)) * v.ofLp a * v.ofLp b := by
      rw [two_mul]; conv_lhs => arg 2; rw [hswap]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hzero : ∀ a b, (Q a b + Q b a) - (K2 P a b + K2 P b a) = 0 := fun a b ↦ by
      have hCab := hC a b; dsimp only [Q, vzQuadForm]; linarith
    simp_rw [hzero, zero_mul, Finset.sum_const_zero] at hadd
    have hsplit : ∑ a : Fin M, ∑ b : Fin M, (Q a b - K2 P a b) * v.ofLp a * v.ofLp b =
        (∑ a : Fin M, ∑ b : Fin M, Q a b * v.ofLp a * v.ofLp b) -
          ∑ a : Fin M, ∑ b : Fin M, K2 P a b * v.ofLp a * v.ofLp b := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hF_bigO : F =O[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 3 :=
    hT.congr_left fun J ↦ by simp [hF0, hF_d1 J, hF_d2 J]
  have hcub : (fun J : Euc M ↦ ‖J‖ ^ 3) =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2 := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : Euc M) hc] with J hJ
    rw [Metric.mem_ball, dist_zero_right] at hJ
    rw [norm_pow, norm_norm, norm_pow, norm_norm, pow_succ]; nlinarith [sq_nonneg ‖J‖]
  exact hF_bigO.trans_isLittleO hcub

/-! ### Section 3: Secular and Periodic Splitting of the First- and Second-Order Conditions -/

private lemma forall_eq_iff_secular_periodic (rhs : Euc N → Euc N → ℝ) (P : Euc N) (c : ℝ) :
    (∀ q, c = rhs P q) ↔ (c = secularPart rhs P ∧ ∀ q, periodicPart rhs P q = 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, hp⟩ q ↦ by
    rw [hs, ← secularPart_add_periodicPart rhs P q, hp, add_zero]⟩
  have hsec : ∀ q, rhs P q = secularPart rhs P :=
    eq_secularPart_iff_indep.mpr fun q₁ q₂ ↦ by rw [← h q₁, ← h q₂]
  exact ⟨(h 0).trans (hsec 0), fun q ↦ by rw [periodicPart_def, hsec q, sub_self]⟩

/-- **Secular/periodic splitting of the first-order condition** (`condition-B-S` and
`condition-B-P`, lines 492–507 of `arXiv:2212.14243v1`). -/
theorem vonZeipel_order1_iff_secular_periodic {H0 : Euc N → ℝ}
    {H1 S1 : Euc N → Euc N → Fin M → ℝ} {K1 : Euc N → Fin M → ℝ} {P : Euc N} (k : Fin M) :
    let rhs : Euc N → Euc N → ℝ := fun p q ↦
      (∑ i : Fin N, partialDerivP H0 p i * partialDerivQ (fun p' q' ↦ S1 p' q' k) p q i) + H1 p q k
    (∀ q, K1 P k = rhs P q) ↔ (K1 P k = secularPart rhs P ∧ ∀ q, periodicPart rhs P q = 0) := by
  intro rhs; exact forall_eq_iff_secular_periodic rhs P (K1 P k)

/-- **Sufficient first-order homological conditions** (`condition-B-S1` and `condition-B-P1`,
lines 538–545 of `arXiv:2212.14243v1`). -/
theorem vonZeipel_order1_of_homological {H0 : Euc N → ℝ}
    {H1 S1 : Euc N → Euc N → Fin M → ℝ} {K1 : Euc N → Fin M → ℝ} {P : Euc N} (k : Fin M)
    (hK1 : K1 P k = secularPart (fun p q ↦ H1 p q k) P)
    (hS1 : ∀ q, (∑ i : Fin N, partialDerivP H0 P i *
        partialDerivQ (fun p' q' ↦ S1 p' q' k) P q i) =
      -periodicPart (fun p q' ↦ H1 p q' k) P q) :
    ∀ q, K1 P k =
      (∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p' q' ↦ S1 p' q' k) P q i) +
        H1 P q k := fun q ↦ by rw [hK1, hS1 q, periodicPart_def]; ring

/-- **Secular/periodic splitting of the second-order condition** (`condition-C-S` and
`condition-C-P`, lines 508–535 of `arXiv:2212.14243v1`). -/
theorem vonZeipel_order2_iff_secular_periodic {H0 : Euc N → ℝ}
    {H1 S1 : Euc N → Euc N → Fin M → ℝ} {H2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ}
    {K2 : Euc N → Fin M → Fin M → ℝ} {P : Euc N} (k h : Fin M) :
    let rhs : Euc N → Euc N → ℝ := fun p q ↦
      (∑ i : Fin N, partialDerivP H0 p i * partialDerivQ (fun p' q' ↦ S2 p' q' k h) p q i) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 p i j *
          partialDerivQ (fun p' q' ↦ S1 p' q' k) p q i *
          partialDerivQ (fun p' q' ↦ S1 p' q' h) p q j +
        (∑ i : Fin N, partialDerivQ (fun p' q' ↦ S1 p' q' k) p q i *
          partialDerivP (fun p' ↦ H1 p' q h) p i) + H2 p q k h
    (∀ q, K2 P k h = rhs P q) ↔ (K2 P k h = secularPart rhs P ∧ ∀ q, periodicPart rhs P q = 0) := by
  intro rhs; exact forall_eq_iff_secular_periodic rhs P (K2 P k h)

/-- **Sufficient second-order homological conditions** (`condition-C-S-2` and `condition-C-P-2`,
lines 642–670 of `arXiv:2212.14243v1`). -/
theorem vonZeipel_order2_of_homological {H0 : Euc N → ℝ}
    {H1 S1 : Euc N → Euc N → Fin M → ℝ} {H2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ}
    {K2 : Euc N → Fin M → Fin M → ℝ} {P : Euc N} (k h : Fin M) :
    let forcing : Euc N → Euc N → ℝ := fun p q ↦
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 p i j *
          partialDerivQ (fun p' q' ↦ S1 p' q' k) p q i *
          partialDerivQ (fun p' q' ↦ S1 p' q' h) p q j +
        (∑ i : Fin N, partialDerivQ (fun p' q' ↦ S1 p' q' k) p q i *
          partialDerivP (fun p' ↦ H1 p' q h) p i) + H2 p q k h
    K2 P k h = secularPart forcing P →
    (∀ q, (∑ i : Fin N, partialDerivP H0 P i *
        partialDerivQ (fun p' q' ↦ S2 p' q' k h) P q i) = -periodicPart forcing P q) →
    ∀ q, K2 P k h =
      (∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p' q' ↦ S2 p' q' k h) P q i) +
        forcing P q := fun hK2 hS2 q ↦ by rw [hK2, hS2 q, periodicPart_def]; ring

/-! ### Section 3: Full $Q$-Dependent $\mathcal{K}_0$ Conditions (`\label{condition-A}`–`C`) -/

private lemma genAngle_eq_genMomentum_swap (S1 : Euc N → Euc N → Fin M → ℝ)
    (S2 : Euc N → Euc N → Fin M → Fin M → ℝ) (P q : Euc N) (J : Euc M) :
    genAngle S1 S2 P q J =
      genMomentum (fun q' P' k ↦ S1 P' q' k) (fun q' P' k h ↦ S2 P' q' k h) q P J := by
  simp only [genAngle, genMomentum]
  congr 1; funext P'; simp only [truncGenFun_def, real_inner_comm P' q]

private lemma truncHamKFull_eq_truncHamH_swap (K0 : Euc N → Euc N → ℝ)
    (K1 S1 : Euc N → Euc N → Fin M → ℝ) (K2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ)
    (P q : Euc N) (J : Euc M) :
    truncHamKFull K0 K1 K2 P (genAngle S1 S2 P q J) J =
      truncHamH (K0 P) (fun Q' _ k ↦ K1 P Q' k) (fun Q' _ k h ↦ K2 P Q' k h)
        (genMomentum (fun q' P' k ↦ S1 P' q' k) (fun q' P' k h ↦ S2 P' q' k h) q P J) P J := by
  rw [← genAngle_eq_genMomentum_swap, truncHamKFull_def, truncHamH_def]

/-- **General zeroth-order Von Zeipel condition with $Q$-dependent $\mathcal{K}_0$**
(`\label{condition-A}`, line 445 of `arXiv:2212.14243v1`): $\mathcal{K}_0(P, q) = \mathcal{H}_0(P)$,
forcing $\mathcal{K}_0$ to be independent of $Q$. -/
theorem vonZeipel_order0_full {H0 : Euc N → ℝ} {K0 : Euc N → Euc N → ℝ}
    {H1 K1 S1 : Euc N → Euc N → Fin M → ℝ}
    {H2 K2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hS1q : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2q : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q)
    (hHJ : (fun J : Euc M ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamKFull K0 K1 K2 P (genAngle S1 S2 P q J) J) =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2) :
    K0 P q = H0 P := by
  have hval := eq_zero_of_isLittleO_norm_sq_at_zero hHJ
  simp only [truncHamH_def, truncHamKFull_def, genMomentum_zero hS1q hS2q, genAngle_zero,
    WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hval
  linarith

/-- **General first-order Von Zeipel condition with $Q$-dependent $\mathcal{K}_0$**
(`\label{condition-B}`, lines 449–454 of `arXiv:2212.14243v1`):
$\sum_i \partial_{Q_i} \mathcal{K}_0 \partial_{P_i} S_{1,k} + \mathcal{K}_{1,k} =
\sum_i \partial_{p_i} \mathcal{H}_0 \partial_{q_i} S_{1,k} + \mathcal{H}_{1,k}$. -/
theorem vonZeipel_order1_full {H0 : Euc N → ℝ} {K0 : Euc N → Euc N → ℝ}
    {H1 K1 S1 : Euc N → Euc N → Fin M → ℝ}
    {H2 K2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hH0 : DifferentiableAt ℝ H0 P)
    (hH1 : ∀ k, ContinuousAt (fun p ↦ H1 p q k) P)
    (hH2 : ∀ k h, ContinuousAt (fun p ↦ H2 p q k h) P)
    (hK0 : DifferentiableAt ℝ (K0 P) q)
    (hK1 : ∀ k, ContinuousAt (fun Q ↦ K1 P Q k) q)
    (hK2 : ∀ k h, ContinuousAt (fun Q ↦ K2 P Q k h) q)
    (hS1q : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2q : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q)
    (hS1P : ∀ k, DifferentiableAt ℝ (fun P' ↦ S1 P' q k) P)
    (hS2P : ∀ k h, DifferentiableAt ℝ (fun P' ↦ S2 P' q k h) P)
    (hHJ : (fun J : Euc M ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamKFull K0 K1 K2 P (genAngle S1 S2 P q J) J) =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2)
    (k : Fin M) :
    (∑ i : Fin N, partialDerivQ K0 P q i * partialDerivP (fun P' ↦ S1 P' q k) P i) + K1 P q k =
      (∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S1 p q' k) P q i) +
        H1 P q k := by
  set ek : Euc M := EuclideanSpace.single k 1
  have hH_line := hasDerivAt_truncHamH_line_zero hH0 hH1 hH2 hS1q hS2q ek
  have hK_line_raw := hasDerivAt_truncHamH_line_zero
    (H0 := K0 P) (H1 := fun Q' _ j ↦ K1 P Q' j) (H2 := fun Q' _ j h ↦ K2 P Q' j h)
    (S1 := fun q' P' j ↦ S1 P' q' j) (S2 := fun q' P' j h ↦ S2 P' q' j h)
    hK0 hK1 hK2 hS1P hS2P ek
  have hK_line : HasDerivAt
      (fun t : ℝ ↦ truncHamKFull K0 K1 K2 P (genAngle S1 S2 P q (t • ek)) (t • ek))
      ((∑ j : Fin M, (∑ i : Fin N, partialDerivQ K0 P q i *
          partialDerivP (fun P' ↦ S1 P' q j) P i) * ek.ofLp j) +
        ∑ j : Fin M, K1 P q j * ek.ofLp j) 0 := by
    have hK_eq : (fun t : ℝ ↦ truncHamKFull K0 K1 K2 P (genAngle S1 S2 P q (t • ek)) (t • ek)) =
        fun t : ℝ ↦ truncHamH (K0 P) (fun Q' _ j ↦ K1 P Q' j) (fun Q' _ j h ↦ K2 P Q' j h)
          (genMomentum (fun q' P' j ↦ S1 P' q' j) (fun q' P' j h ↦ S2 P' q' j h) q P (t • ek))
          P (t • ek) := funext fun t ↦ truncHamKFull_eq_truncHamH_swap K0 K1 S1 K2 S2 P q (t • ek)
    rw [hK_eq]
    refine hK_line_raw.congr_deriv ?_
    simp only [partialDerivP_def, partialDerivQ_def]
  have heq := (hH_line.sub hK_line).unique (hasDerivAt_zero_of_isLittleO_norm_sq hHJ ek)
  have hpick : ∀ f : Fin M → ℝ, ∑ j : Fin M, f j * ek.ofLp j = f k := fun f ↦ by
    rw [Finset.sum_eq_single k]; · simp [ek]
    · intro j _ hjk; simp [ek, hjk]
    · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
  rw [hpick, hpick, hpick, hpick] at heq; linarith

/-- **General second-order Von Zeipel condition with $Q$-dependent $\mathcal{K}_0, \mathcal{K}_1,
\mathcal{K}_2$ (symmetrized)** (`\label{condition-C}`, lines 458–479 of `arXiv:2212.14243v1`),
including the $\partial_{Q_i} \mathcal{K}_0 \partial_{P_i} S_{2,k,h}$,
$\frac{1}{2} \partial_{Q_i Q_j}^2 \mathcal{K}_0 \partial_{P_i} S_{1,k} \partial_{P_j} S_{1,h}$,
and $\partial_{P_i} S_{1,k} \partial_{Q_i} \mathcal{K}_{1,h}$ terms. -/
theorem vonZeipel_order2_full_symm {H0 : Euc N → ℝ} {K0 : Euc N → Euc N → ℝ}
    {H1 K1 S1 : Euc N → Euc N → Fin M → ℝ}
    {H2 K2 S2 : Euc N → Euc N → Fin M → Fin M → ℝ} {P q : Euc N}
    (hH0 : ContDiffAt ℝ 2 H0 P)
    (hH1 : ∀ k, ContDiffAt ℝ 2 (fun p ↦ H1 p q k) P)
    (hH2 : ∀ k h, ContDiffAt ℝ 2 (fun p ↦ H2 p q k h) P)
    (hK0 : ContDiffAt ℝ 2 (K0 P) q)
    (hK1 : ∀ k, ContDiffAt ℝ 2 (fun Q ↦ K1 P Q k) q)
    (hK2 : ∀ k h, ContDiffAt ℝ 2 (fun Q ↦ K2 P Q k h) q)
    (hS1q : ∀ k, DifferentiableAt ℝ (fun q' ↦ S1 P q' k) q)
    (hS2q : ∀ k h, DifferentiableAt ℝ (fun q' ↦ S2 P q' k h) q)
    (hS1P : ∀ k, DifferentiableAt ℝ (fun P' ↦ S1 P' q k) P)
    (hS2P : ∀ k h, DifferentiableAt ℝ (fun P' ↦ S2 P' q k h) P)
    (hHJ : (fun J : Euc M ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamKFull K0 K1 K2 P (genAngle S1 S2 P q J) J) =o[𝓝 (0 : Euc M)] fun J ↦ ‖J‖ ^ 2)
    (k h : Fin M) :
    ((∑ i : Fin N, partialDerivQ K0 P q i * partialDerivP (fun P' ↦ S2 P' q k h) P i) +
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2Q K0 P q i j *
        partialDerivP (fun P' ↦ S1 P' q k) P i *
        partialDerivP (fun P' ↦ S1 P' q h) P j +
      (∑ i : Fin N, partialDerivP (fun P' ↦ S1 P' q k) P i *
        partialDerivQ (fun p Q' ↦ K1 p Q' h) P q i) + K2 P q k h) +
    ((∑ i : Fin N, partialDerivQ K0 P q i * partialDerivP (fun P' ↦ S2 P' q h k) P i) +
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2Q K0 P q i j *
        partialDerivP (fun P' ↦ S1 P' q h) P i *
        partialDerivP (fun P' ↦ S1 P' q k) P j +
      (∑ i : Fin N, partialDerivP (fun P' ↦ S1 P' q h) P i *
        partialDerivQ (fun p Q' ↦ K1 p Q' k) P q i) + K2 P q h k) =
    ((∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S2 p q' k h) P q i) +
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 P i j *
        partialDerivQ (fun p q' ↦ S1 p q' k) P q i *
        partialDerivQ (fun p q' ↦ S1 p q' h) P q j +
      (∑ i : Fin N, partialDerivQ (fun p q' ↦ S1 p q' k) P q i *
        partialDerivP (fun p ↦ H1 p q h) P i) + H2 P q k h) +
    ((∑ i : Fin N, partialDerivP H0 P i * partialDerivQ (fun p q' ↦ S2 p q' h k) P q i) +
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, partialDeriv2P H0 P i j *
        partialDerivQ (fun p q' ↦ S1 p q' h) P q i *
        partialDerivQ (fun p q' ↦ S1 p q' k) P q j +
      (∑ i : Fin N, partialDerivQ (fun p q' ↦ S1 p q' h) P q i *
        partialDerivP (fun p ↦ H1 p q k) P i) + H2 P q h k) := by
  set QK : Fin M → Fin M → ℝ := vzQuadForm (K0 P) (fun Q' _ j ↦ K1 P Q' j)
    (fun q' P' j ↦ S1 P' q' j) (fun Q' _ j l ↦ K2 P Q' j l) (fun q' P' j l ↦ S2 P' q' j l) q P
  set B : Fin M → Fin M → ℝ := fun a b ↦ vzQuadForm H0 H1 S1 H2 S2 P q a b - QK a b
  have hquad : ∀ v : Euc M, ∑ a : Fin M, ∑ b : Fin M, B a b * v.ofLp a * v.ofLp b = 0 := fun v ↦ by
    obtain ⟨hH_cd, hH_d2⟩ := second_deriv_truncHamH_line hH0 hH1 hH2 hS1q hS2q v
    obtain ⟨hK_cd_raw, hK_d2_raw⟩ := second_deriv_truncHamH_line
      (H0 := K0 P) (H1 := fun Q' _ j ↦ K1 P Q' j) (H2 := fun Q' _ j l ↦ K2 P Q' j l)
      (S1 := fun q' P' j ↦ S1 P' q' j) (S2 := fun q' P' j l ↦ S2 P' q' j l)
      hK0 hK1 hK2 hS1P hS2P v
    have hK_cd : ContDiffAt ℝ 2
        (fun t : ℝ ↦ truncHamKFull K0 K1 K2 P (genAngle S1 S2 P q (t • v)) (t • v)) 0 := by
      simpa only [← truncHamKFull_eq_truncHamH_swap] using hK_cd_raw
    have hK_d2 : deriv (deriv (fun t : ℝ ↦
        truncHamKFull K0 K1 K2 P (genAngle S1 S2 P q (t • v)) (t • v))) 0 =
        2 * ∑ a : Fin M, ∑ b : Fin M, QK a b * v.ofLp a * v.ofLp b := by
      simpa only [← truncHamKFull_eq_truncHamH_swap] using hK_d2_raw
    have hdiff_d2 := second_deriv_eq_zero_of_isLittleO_norm_sq hHJ v (hH_cd.sub hK_cd)
    rw [deriv2_sub_zero hH_cd hK_cd, hH_d2, hK_d2] at hdiff_d2
    have hsum_sub : ∑ a : Fin M, ∑ b : Fin M, B a b * v.ofLp a * v.ofLp b =
        (∑ a : Fin M, ∑ b : Fin M, vzQuadForm H0 H1 S1 H2 S2 P q a b * v.ofLp a * v.ofLp b) -
          ∑ a : Fin M, ∑ b : Fin M, QK a b * v.ofLp a * v.ofLp b := by
      simp only [B, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hq_single : ∀ a : Fin M, B a a = 0 := fun a ↦ by
    have h1 := hquad (EuclideanSpace.single a 1)
    rw [Finset.sum_eq_single a] at h1
    · rw [Finset.sum_eq_single a] at h1; · simpa using h1
      · exact fun b _ hba ↦ by simp [hba]
      · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
    · exact fun b _ hba ↦ by simp [hba]
    · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
  have hpol : B k h + B h k = 0 := by
    by_cases hkh : k = h
    · subst hkh; rw [hq_single k, add_zero]
    · have hsum := hquad (EuclideanSpace.single k 1 + EuclideanSpace.single h 1)
      simp_rw [show ∀ a : Fin M,
          (EuclideanSpace.single k (1 : ℝ) + EuclideanSpace.single h (1 : ℝ)).ofLp a =
          (if a = k then 1 else 0) + (if a = h then 1 else 0) from fun a ↦ by simp] at hsum
      have hexp : ∑ a : Fin M, ∑ b : Fin M,
          B a b * ((if a = k then (1 : ℝ) else 0) + (if a = h then 1 else 0)) *
            ((if b = k then 1 else 0) + (if b = h then 1 else 0)) =
          B k k + B k h + B h k + B h h := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      rw [hexp, hq_single k, hq_single h] at hsum; linarith
  change (QK k h + QK h k) =
    vzQuadForm H0 H1 S1 H2 S2 P q k h + vzQuadForm H0 H1 S1 H2 S2 P q h k
  simp only [B] at hpol; linarith

/-! ### Section 3: Index-Typo Counterexample and Non-Vacuity Witness -/

private lemma partialDerivP_fin_one {g : ℝ → ℝ} {p : Euc 1} {c : ℝ}
    (hg : HasDerivAt g c (p.ofLp 0)) :
    partialDerivP (fun x : Euc 1 ↦ g (x.ofLp 0)) p 0 = c := by
  have hfd : HasFDerivAt (fun x : Euc 1 ↦ g (x.ofLp 0))
      (c • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) p :=
    hg.comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  rw [partialDerivP_def, hfd.fderiv]; simp

private lemma partialDeriv2P_fin_one {g g' : ℝ → ℝ} {p : Euc 1} {c : ℝ}
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) (hg' : HasDerivAt g' c (p.ofLp 0)) :
    partialDeriv2P (fun x : Euc 1 ↦ g (x.ofLp 0)) p 0 0 = c := by
  have hf1 : fderiv ℝ (fun x : Euc 1 ↦ g (x.ofLp 0)) =
      fun x ↦ g' (x.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
    funext x
    have hfd : HasFDerivAt (fun y : Euc 1 ↦ g (y.ofLp 0))
        (g' (x.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x :=
      (hg (x.ofLp 0)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    exact hfd.fderiv
  have hfdg' : HasFDerivAt (fun x : Euc 1 ↦ g' (x.ofLp 0))
      (c • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) p :=
    hg'.comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hfd2 : HasFDerivAt
      (fun x : Euc 1 ↦ g' (x.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
      ((c • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) p :=
    hfdg'.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  rw [partialDeriv2P_def, hf1, hfd2.fderiv]; simp

/-- **Erratum witness for the line 478 index typo in `\label{condition-C}`** of
`arXiv:2212.14243v1`: for $N = 1$, $M = 2$, $k = 0$, $h = 1$, taking $\mathcal{H}_0 = 0$,
$\mathcal{H}_{1,0} = 0$, $\mathcal{H}_{1,1}(p, q) = p_0$, $S_{1,0}(P, q) = q_0$, $S_{1,1} = 0$,
$\mathcal{H}_2 = S_2 = 0$, and symmetric $\mathcal{K}_{2,0,1} = \mathcal{K}_{2,1,0} = 1/2$, the
exact identity $\mathcal{H}(\nabla_q S, q, \mathcal{J}) = \mathcal{K}(P, \nabla_P S, \mathcal{J})$
holds, the corrected cross-term $\partial_{q_0} S_{1,0} \partial_{p_0} \mathcal{H}_{1,1} +
\partial_{q_0} S_{1,1} \partial_{p_0} \mathcal{H}_{1,0} = 1$ matches
$\mathcal{K}_{2,0,1} + \mathcal{K}_{2,1,0} = 1$, whereas the printed index-typo expression
$\partial_{q_0} S_{1,k} \partial_{p_0} \mathcal{H}_{1,k}$ evaluates to $0 \neq 1$. -/
theorem vonZeipel_order2_index_typo_counterexample :
    let H0 : Euc 1 → ℝ := fun _ ↦ 0
    let K0 : Euc 1 → ℝ := fun _ ↦ 0
    let H1 : Euc 1 → Euc 1 → Fin 2 → ℝ := fun p _ j ↦ if j = 1 then p.ofLp 0 else 0
    let S1 : Euc 1 → Euc 1 → Fin 2 → ℝ := fun _ q j ↦ if j = 0 then q.ofLp 0 else 0
    let H2 : Euc 1 → Euc 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ 0
    let S2 : Euc 1 → Euc 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ 0
    let K1 : Euc 1 → Fin 2 → ℝ := fun P j ↦ if j = 1 then P.ofLp 0 else 0
    let K2 : Euc 1 → Fin 2 → Fin 2 → ℝ := fun _ a b ↦ if a ≠ b then (1 / 2 : ℝ) else 0
    let P : Euc 1 := WithLp.toLp 2 ![1]
    let q : Euc 1 := 0
    ((fun J : Euc 2 ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q J) J)
      =o[𝓝 (0 : Euc 2)] fun J ↦ ‖J‖ ^ 2) ∧
    (K2 P 0 1 + K2 P 1 0 = 1) ∧
    (partialDerivQ (fun p q' ↦ S1 p q' 0) P q 0 * partialDerivP (fun p ↦ H1 p q 1) P 0 +
      partialDerivQ (fun p q' ↦ S1 p q' 1) P q 0 * partialDerivP (fun p ↦ H1 p q 0) P 0 = 1) ∧
    (partialDerivQ (fun p q' ↦ S1 p q' 0) P q 0 * partialDerivP (fun p ↦ H1 p q 0) P 0 = 0) ∧
    (partialDerivQ (fun p q' ↦ S1 p q' 0) P q 0 * partialDerivP (fun p ↦ H1 p q 0) P 0 +
      partialDerivQ (fun p q' ↦ S1 p q' 1) P q 0 * partialDerivP (fun p ↦ H1 p q 1) P 0 ≠
      K2 P 0 1 + K2 P 1 0) := by
  intro H0 K0 H1 S1 H2 S2 K1 K2 P q
  have hS1q : ∀ j : Fin 2, DifferentiableAt ℝ (fun q' ↦ S1 P q' j) q := fun j ↦ by
    fin_cases j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
    · exact differentiableAt_const 0
  have hS2q : ∀ j l : Fin 2, DifferentiableAt ℝ (fun q' ↦ S2 P q' j l) q := fun _ _ ↦
    differentiableAt_const 0
  have hgrad0 : gradient (fun q' : Euc 1 ↦ S1 P q' 0) q = EuclideanSpace.single (0 : Fin 1) 1 := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hproj : (fun q' : Euc 1 ↦ S1 P q' 0) =
        fun q' ↦ ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), q'⟫_ℝ := funext fun q' ↦ by
      simp [S1, EuclideanSpace.inner_single_left]
    rw [hproj]
    exact (InnerProductSpace.toDual ℝ (Euc 1) (EuclideanSpace.single (0 : Fin 1) 1)).hasFDerivAt
  have hgrad1 : gradient (fun q' : Euc 1 ↦ S1 P q' 1) q = 0 := by
    simp [S1]
  have hgrad2 : ∀ j l : Fin 2, gradient (fun q' : Euc 1 ↦ S2 P q' j l) q = 0 := fun _ _ ↦
    gradient_const q (0 : ℝ)
  have hexact : ∀ J : Euc 2, truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q J) J = 0 := fun J ↦ by
    rw [truncHamH_def, truncHamK_def, genMomentum_eq hS1q hS2q J]
    have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by simp
    simp only [Fin.sum_univ_two, hgrad0, hgrad1, hgrad2, smul_zero, add_zero]
    simp only [H0, K0, H1, K1, H2, K2, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero,
      ne_eq, not_true_eq_false, not_false_eq_true, zero_mul, add_zero, zero_add,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs0]
    ring
  have hHJ : (fun J : Euc 2 ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
      truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q J) J)
      =o[𝓝 (0 : Euc 2)] fun J ↦ ‖J‖ ^ 2 := by
    simp_rw [hexact]; exact Asymptotics.isLittleO_zero _ _
  have hdS0 : partialDerivQ (fun p q' ↦ S1 p q' 0) P q 0 = 1 := by
    simpa [S1, partialDerivQ_def, partialDerivP_def] using
      partialDerivP_fin_one (p := q) (hasDerivAt_id (q.ofLp 0))
  have hdS1 : partialDerivQ (fun p q' ↦ S1 p q' 1) P q 0 = 0 := by
    simp [S1, partialDerivQ_def]
  have hdH0 : partialDerivP (fun p ↦ H1 p q 0) P 0 = 0 := by
    simpa [H1] using partialDerivP_fin_one (p := P) (hasDerivAt_const (P.ofLp 0) (0 : ℝ))
  have hdH1 : partialDerivP (fun p ↦ H1 p q 1) P 0 = 1 := by
    simpa [H1] using partialDerivP_fin_one (p := P) (hasDerivAt_id (P.ofLp 0))
  have hK2 : K2 P 0 1 + K2 P 1 0 = 1 := by norm_num [K2]
  refine ⟨hHJ, hK2, ?_, ?_, ?_⟩
  · rw [hdS0, hdH1, hdS1, hdH0]; norm_num
  · rw [hdS0, hdH0]; norm_num
  · rw [hdS0, hdH0, hdS1, hdH1, hK2]; norm_num

/-- **Concrete non-degenerate non-vacuity witness** instantiating both
`vonZeipel_order1_of_homological` and `vonZeipel_isLittleO_of_conditions` on $N = 1, M = 1$ with
$\mathcal{H}_0(p) = \frac{1}{2} p_0^2$, $\mathcal{H}_{1,0}(p, q) = p_0 \cos q_0$,
$\mathcal{H}_2 = 0$, $\mathcal{K}_0 = \mathcal{H}_0$, $\mathcal{K}_1 = 0$,
$\mathcal{K}_{2,0,0} = -\frac{1}{4}$, $S_{1,0}(P, q) = -\sin q_0$, and
$S_{2,0,0}(P, q) = \frac{1}{8 P_0} \sin(2 q_0)$ at $P = (1)$ and every $q \in \mathbb{R}$. -/
theorem vonZeipel_nonvacuity_witness :
    let H0 : Euc 1 → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.ofLp 0) ^ 2
    let K0 : Euc 1 → ℝ := H0
    let H1 : Euc 1 → Euc 1 → Fin 1 → ℝ := fun p q _ ↦ p.ofLp 0 * Real.cos (q.ofLp 0)
    let K1 : Euc 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let S1 : Euc 1 → Euc 1 → Fin 1 → ℝ := fun _ q _ ↦ -Real.sin (q.ofLp 0)
    let H2 : Euc 1 → Euc 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ 0
    let K2 : Euc 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ -(1 / 4 : ℝ)
    let S2 : Euc 1 → Euc 1 → Fin 1 → Fin 1 → ℝ :=
      fun P q _ _ ↦ (1 / (8 * P.ofLp 0)) * Real.sin (2 * q.ofLp 0)
    let P : Euc 1 := WithLp.toLp 2 ![1]
    (K1 P 0 = secularPart (fun p q ↦ H1 p q 0) P) ∧
    (∀ q : Euc 1, K1 P 0 =
      (∑ i : Fin 1, partialDerivP H0 P i * partialDerivQ (fun p' q' ↦ S1 p' q' 0) P q i) +
        H1 P q 0) ∧
    (∀ q : Euc 1,
      (fun J : Euc 1 ↦ truncHamH H0 H1 H2 (genMomentum S1 S2 P q J) q J -
        truncHamK K0 (fun p _ ↦ K1 p) (fun p _ ↦ K2 p) P (genAngle S1 S2 P q J) J)
      =o[𝓝 (0 : Euc 1)] fun J ↦ ‖J‖ ^ 2) := by
  intro H0 K0 H1 K1 S1 H2 K2 S2 P
  have hP0 : P.ofLp 0 = 1 := rfl
  have hH0_d : partialDerivP H0 P 0 = 1 := by
    have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (P.ofLp 0) (P.ofLp 0) :=
      ((hasDerivAt_pow 2 (P.ofLp 0)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    simpa [H0, hP0] using partialDerivP_fin_one (p := P) hd
  have hH0_d2 : partialDeriv2P H0 P 0 0 = 1 := by
    have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x x := fun x ↦
      ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    simpa [H0] using partialDeriv2P_fin_one (p := P) hd1 (hasDerivAt_id (P.ofLp 0))
  have hS1_d : ∀ q : Euc 1,
      partialDerivQ (fun p' q' ↦ S1 p' q' 0) P q 0 = -Real.cos (q.ofLp 0) := fun q ↦ by
    simpa [S1, partialDerivQ_def, partialDerivP_def] using
      partialDerivP_fin_one (p := q) (Real.hasDerivAt_sin (q.ofLp 0)).neg
  have hS2_d : ∀ q : Euc 1,
      partialDerivQ (fun p' q' ↦ S2 p' q' 0 0) P q 0 = (1 / 4 : ℝ) * Real.cos (2 * q.ofLp 0) :=
    fun q ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ (1 / (8 * P.ofLp 0)) * Real.sin (2 * x))
          ((1 / 4 : ℝ) * Real.cos (2 * q.ofLp 0)) (q.ofLp 0) := by
        have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 (q.ofLp 0) :=
          ((hasDerivAt_id (q.ofLp 0)).const_mul 2).congr_deriv (mul_one 2)
        refine (((Real.hasDerivAt_sin (2 * q.ofLp 0)).comp (q.ofLp 0) h2).const_mul
          (1 / (8 * P.ofLp 0))).congr_deriv ?_
        rw [hP0]; ring
      simpa [S2, partialDerivQ_def, partialDerivP_def] using partialDerivP_fin_one (p := q) hd
  have hH1_d : ∀ q : Euc 1,
      partialDerivP (fun p ↦ H1 p q 0) P 0 = Real.cos (q.ofLp 0) := fun q ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ x * Real.cos (q.ofLp 0)) (Real.cos (q.ofLp 0)) (P.ofLp 0) :=
      ((hasDerivAt_id (P.ofLp 0)).mul_const (Real.cos (q.ofLp 0))).congr_deriv (one_mul _)
    simpa [H1] using partialDerivP_fin_one (p := P) hd
  have hsec : K1 P 0 = secularPart (fun p q ↦ H1 p q 0) P := by
    have hfc : Continuous (fun q : Euc 1 ↦ H1 P q 0) :=
      continuous_const.mul (Real.continuous_cos.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)
    have hfp : Dynamics.IsTwoPiPeriodic (fun q : Euc 1 ↦ H1 P q 0) := fun θ k ↦ by
      have hcoord : (θ + Dynamics.twoPiLatticeVec k).ofLp 0 =
          θ.ofLp 0 + (k 0 : ℝ) * (2 * Real.pi) := by simp [mul_comm]
      dsimp only [H1]; rw [hcoord, Real.cos_add_int_mul_two_pi]
    rw [secularPart_fin_one_eq_intervalIntegral hfc hfp]
    have hint : ∫ q in (0 : ℝ)..(2 * Real.pi), H1 P (WithLp.toLp 2 ![q]) 0 = 0 := by
      simp only [H1, hP0, one_mul, Matrix.cons_val_zero]
      have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt Real.sin (Real.cos q) q :=
        fun q _ ↦ Real.hasDerivAt_sin q
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Real.continuous_cos.intervalIntegrable _ _),
        Real.sin_two_pi, Real.sin_zero, sub_self]
    rw [hint, smul_zero]
  have hord1 : ∀ q : Euc 1, K1 P 0 =
      (∑ i : Fin 1, partialDerivP H0 P i * partialDerivQ (fun p' q' ↦ S1 p' q' 0) P q i) +
        H1 P q 0 :=
    vonZeipel_order1_of_homological (H0 := H0) (H1 := H1) (S1 := S1) (K1 := K1) (P := P) 0 hsec
      fun q ↦ by
        rw [Fin.sum_univ_one, hH0_d, hS1_d q, periodicPart_def, ← hsec]
        simp [K1, H1, hP0]
  refine ⟨hsec, hord1, fun q ↦ ?_⟩
  have hproj_cd : ContDiff ℝ 3 (fun p : Euc 1 ↦ p.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  refine vonZeipel_isLittleO_of_conditions (H0 := H0) (K0 := K0) (H1 := H1) (S1 := S1) (K1 := K1)
    (H2 := H2) (S2 := S2) (K2 := K2) (P := P) (q := q)
    ((contDiff_const.mul (hproj_cd.pow 2)).contDiffAt)
    (fun k ↦ (hproj_cd.mul contDiff_const).contDiffAt)
    (fun _ _ ↦ contDiffAt_const)
    (fun k ↦ ((Real.contDiff_sin.comp hproj_cd).neg.differentiable (by norm_num)).differentiableAt)
    (fun _ _ ↦ (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul hproj_cd))).differentiable (by norm_num) |>.differentiableAt)
    rfl
    (fun k ↦ by fin_cases k; exact hord1 q)
    (fun k h ↦ by
      have hk : k = (0 : Fin 1) := Subsingleton.elim k 0
      have hh : h = (0 : Fin 1) := Subsingleton.elim h 0
      subst hk; subst hh
      simp only [Fin.sum_univ_one, hH0_d, hH0_d2, hS1_d q, hS2_d q, hH1_d q, K2, H2,
        Real.cos_two_mul]
      ring)

end VonZeipelExpansion

end

end

end Papers.arxiv_2212_14243
