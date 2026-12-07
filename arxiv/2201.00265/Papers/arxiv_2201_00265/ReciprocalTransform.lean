module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v5),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Papers.arxiv_2201_00265.Introduction

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 1 (Part II): Lagrangian Flow, Reciprocal Transformation, Ermakov–Pinney, and Ramp

This module formalizes Section 1.5–1.7 (lines 314–415) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v5`).

## Main declarations

* Lagrangian flow: `lagrangianFlowInvariant`,
  `hasDerivAt_lagrangianFlowInvariant`, `hasDerivAt_lagrangianFlowInvariant_eq_zero`,
  `lagrangianFlowInvariant_eq_initial`, `momentum_pos_of_lagrangianFlow`, and
  `rampVelocity_lagrangianFlowInvariant`.
* Reciprocal transformation and PDE:
  `reciprocalVelocity`, `reciprocalPDEResidual`, `IsReciprocalBFamilySolOn`,
  `conservation_of_reciprocal_forward`, `inverse_coords_mixed_partial`,
  `reciprocalPDEResidual_eq_zero_of_reciprocal_coords`,
  `reciprocalVelocity_eq_of_inverse_coords`,
  `reciprocalPDEResidual_eq_zero_of_inverse_coords`,
  `secondConservationLaw_eq_neg_div_two_mul_reciprocalPDEResidual`,
  `secondConservationLaw_function_eq`, `secondConservationLaw_eq_zero_iff`.
* Ermakov–Pinney and Schrödinger representation:
  `ermakovPotential`, `ermakovPinneyResidual`, `IsErmakovPinneySol`,
  `ermakovPinneyResidual_eq_two_mul_sq_mul_sub`,
  `ermakovPinneyResidual_eq_zero_iff_ermakovPotential`, `schrodingerWronskian`,
  `schrodingerWronskian_eq_neg_analyticWronskian`, `hasDerivAt_schrodingerWronskian_eq_zero`,
  `ermakovPinney_of_schrodinger_product`, `deriv_psi_pos_div_eq`, `deriv_psi_neg_div_eq`,
  `hasDerivAt_log_div_psi_eq_inv`, `exists_schrodinger_product_of_pos`.
* Ramp similarity solution and Painlevé III:
  `rampVelocity`, `spacetimeMomentum_rampVelocity`, `bFamilyResidual_rampVelocity`,
  `momentumEquationResidual_rampVelocity`, `painleveIIIRHS`, `IsPainleveIIISol`.

## Source correspondence

`main.tex` (`arXiv:2201.00265v5`, Section 1, lines 314–415):
eq. (1.13) , eq. (1.14) , eq. (1.15) ,
eq. (1.16) , eq. (1.17) , eq. (1.18) ,
eq. (1.19) , eq. (1.20) .

## Formalization Notes

None in Section 1.
-/

public section

noncomputable section

open Filter Set ODE
open scoped ContDiff Topology

namespace Papers.arxiv_2201_00265

/-! ### Private two-variable partial-derivative and Schwarz symmetry helpers -/

private lemma hasDerivAt_const_fst {F : ℝ × ℝ → ℝ} {y t : ℝ}
    (hF : DifferentiableAt ℝ F (y, t)) :
    HasDerivAt (fun z : ℝ ↦ F (z, t)) (fderiv ℝ F (y, t) (1, 0)) y :=
  hF.hasFDerivAt.comp_hasDerivAt (f := fun z : ℝ ↦ (z, t)) y
    ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t))

private lemma hasDerivAt_const_snd {F : ℝ × ℝ → ℝ} {y t : ℝ}
    (hF : DifferentiableAt ℝ F (y, t)) :
    HasDerivAt (fun s : ℝ ↦ F (y, s)) (fderiv ℝ F (y, t) (0, 1)) t :=
  hF.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (y, s)) t
    ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))

private lemma hasDerivAt_fst_of_uncurry {f : ℝ → ℝ → ℝ} {y t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (y, t)) :
    HasDerivAt (fun z : ℝ ↦ f z t) (fderiv ℝ (Function.uncurry f) (y, t) (1, 0)) y :=
  hasDerivAt_const_fst hf

private lemma hasDerivAt_snd_of_uncurry {f : ℝ → ℝ → ℝ} {y t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (y, t)) :
    HasDerivAt (f y) (fderiv ℝ (Function.uncurry f) (y, t) (0, 1)) t :=
  hasDerivAt_const_snd hf

private lemma hasFDerivAt_fderiv_apply {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (v : ℝ × ℝ)
    (hG : DifferentiableAt ℝ (fderiv ℝ G) p) :
    HasFDerivAt (fun q ↦ fderiv ℝ G q v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) p)) p :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hG.hasFDerivAt

private lemma mixed_partials_of_contDiffAt2 {f : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) :
    HasDerivAt (fun s ↦ deriv (fun y ↦ f y s) x)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (0, 1) (1, 0)) t ∧
    HasDerivAt (fun y ↦ deriv (f y) t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (1, 0) (0, 1)) x ∧
    fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (1, 0) (0, 1) := by
  let F : ℝ × ℝ → ℝ := Function.uncurry f
  obtain ⟨U, hU_mem, hU_c2⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hV_open, hxt_mem⟩
  have hF_diff : ∀ p ∈ V, DifferentiableAt ℝ F p := fun p hp ↦
    ((hU_c2.mono hVU p hp).contDiffAt (hV_open.mem_nhds hp)).differentiableAt two_ne_zero
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev_x : (fun s ↦ deriv (fun y ↦ f y s) x) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ F (x, s) (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hV_open.mem_nhds hxt_mem)] with s hs
    exact (hasDerivAt_const_fst (hF_diff (x, s) hs)).deriv
  have hev_t : (fun y ↦ deriv (f y) t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ F (y, t) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hV_open.mem_nhds hxt_mem)] with y hy
    exact (hasDerivAt_const_snd (hF_diff (y, t) hy)).deriv
  have hd_xt : HasDerivAt (fun s ↦ fderiv ℝ F (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (x, t) (0, 1) (1, 0)) t :=
    (hasDerivAt_const_snd (hasFDerivAt_fderiv_apply (1, 0) hDF_diff).differentiableAt).congr_deriv
      (by rw [(hasFDerivAt_fderiv_apply (1, 0) hDF_diff).fderiv]; rfl)
  have hd_tx : HasDerivAt (fun y ↦ fderiv ℝ F (y, t) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (x, t) (1, 0) (0, 1)) x :=
    (hasDerivAt_const_fst (hasFDerivAt_fderiv_apply (0, 1) hDF_diff).differentiableAt).congr_deriv
      (by rw [(hasFDerivAt_fderiv_apply (0, 1) hDF_diff).fderiv]; rfl)
  exact ⟨hd_xt.congr_of_eventuallyEq hev_x, hd_tx.congr_of_eventuallyEq hev_t,
    (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)⟩

/-! ### 1.5 Lagrangian flow conservation $m(q, t) q_x^b = m(x, 0)$ -/

/-- The Lagrangian flow quantity $I(x, t) = m(q(x, t), t)\,q_x(x, t)^b$ along a family of spatial
maps $x \mapsto q(x, t)$. -/
def lagrangianFlowInvariant (b : ℝ) (m q : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  m (q x t) t * (deriv (fun y ↦ q y t) x) ^ b

/-- Definitional formula for `lagrangianFlowInvariant`. -/
theorem lagrangianFlowInvariant_def (b : ℝ) (m q : ℝ → ℝ → ℝ) (x t : ℝ) :
    lagrangianFlowInvariant b m q x t = m (q x t) t * (deriv (fun y ↦ q y t) x) ^ b := by rfl

@[simp, grind =]
theorem lagrangianFlowInvariant_apply (b : ℝ) (m q : ℝ → ℝ → ℝ) (x t : ℝ) :
    lagrangianFlowInvariant b m q x t = m (q x t) t * (deriv (fun y ↦ q y t) x) ^ b := by rfl

/-- **Lagrangian flow conservation**: if $q$ is $C^2$ near $(x, t)$, satisfies
the characteristic flow ODE $q_t = u(q, t)$ near $(x, t)$ with $q_x(x, t) > 0$, $u(\cdot, t)$ is
differentiable at $q(x, t)$, and $m$ is differentiable at $(q(x, t), t)$, then the time derivative
of $m(q(x, t), t)\,q_x(x, t)^b$ equals $(m_t + u m_x + b u_x m)(q(x, t), t)\,q_x(x, t)^b$. -/
theorem hasDerivAt_lagrangianFlowInvariant (b : ℝ) (u m q : ℝ → ℝ → ℝ) (x t : ℝ)
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (x, t))
    (hm : DifferentiableAt ℝ (Function.uncurry m) (q x t, t))
    (hflow : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), deriv (q p.1) p.2 = u (q p.1 p.2) p.2)
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) (q x t))
    (hqx_pos : 0 < deriv (fun y ↦ q y t) x) :
    HasDerivAt (lagrangianFlowInvariant b m q x)
      (momentumEquationResidual b u m (q x t) t * (deriv (fun y ↦ q y t) x) ^ b) t := by
  have hq_diff : DifferentiableAt ℝ (Function.uncurry q) (x, t) :=
    hq.differentiableAt two_ne_zero
  have hqt : HasDerivAt (q x) (u (q x t) t) t := by
    have hqt0 := hasDerivAt_snd_of_uncurry hq_diff
    rwa [← hqt0.deriv, hflow.self_of_nhds] at hqt0
  have hqx_d : HasDerivAt (fun y ↦ q y t) (deriv (fun y ↦ q y t) x) x := by
    have hqx0 := hasDerivAt_fst_of_uncurry hq_diff
    rwa [← hqx0.deriv] at hqx0
  have hm_comp : HasDerivAt (fun s ↦ m (q x s) s)
      (deriv (m (q x t)) t + u (q x t) t * deriv (fun y ↦ m y t) (q x t)) t := by
    have hcurve : HasDerivAt (fun s ↦ (q x s, s)) (u (q x t) t, (1 : ℝ)) t :=
      hqt.prodMk (hasDerivAt_id' t)
    have hcomp := hm.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (q x s, s)) t hcurve
    refine hcomp.congr_deriv ?_
    have hvec : ((u (q x t) t, (1 : ℝ)) : ℝ × ℝ) =
        u (q x t) t • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul,
      ← (hasDerivAt_fst_of_uncurry hm).deriv, ← (hasDerivAt_snd_of_uncurry hm).deriv]
    ring
  have hqxt : HasDerivAt (fun s ↦ deriv (fun y ↦ q y s) x)
      (deriv (fun y ↦ u y t) (q x t) * deriv (fun y ↦ q y t) x) t := by
    rcases mixed_partials_of_contDiffAt2 hq with ⟨hxt, htx, hsymm⟩
    have hev : (fun y ↦ deriv (q y) t) =ᶠ[𝓝 x] fun y ↦ u (q y t) t :=
      (continuousAt_id.prodMk continuousAt_const).eventually hflow
    have huq : deriv (fun y ↦ u (q y t) t) x =
        deriv (fun y ↦ u y t) (q x t) * deriv (fun y ↦ q y t) x := by
      simpa [Function.comp_def] using (hu.hasDerivAt.comp x hqx_d).deriv
    have heq_deriv : fderiv ℝ (fderiv ℝ (Function.uncurry q)) (x, t) (0, 1) (1, 0) =
        deriv (fun y ↦ u y t) (q x t) * deriv (fun y ↦ q y t) x := by
      rw [hsymm, ← htx.deriv, hev.deriv_eq, huq]
    exact heq_deriv ▸ hxt
  have hfn : lagrangianFlowInvariant b m q x =
      fun s ↦ m (q x s) s * (deriv (fun y ↦ q y s) x) ^ b :=
    funext (lagrangianFlowInvariant_apply b m q x)
  rw [hfn]
  refine (hm_comp.fun_mul (hqxt.rpow_const (p := b) (Or.inl hqx_pos.ne'))).congr_deriv ?_
  have hpow : (deriv (fun y ↦ q y t) x) ^ b =
      (deriv (fun y ↦ q y t) x) ^ (b - 1) * deriv (fun y ↦ q y t) x := by
    rw [← Real.rpow_add_one hqx_pos.ne', sub_add_cancel]
  rw [momentumEquationResidual_def, hpow]
  ring

/-- Along a solution of $m_t + u m_x + b u_x m = 0$, the Lagrangian flow quantity
$m(q(x, t), t)\,q_x(x, t)^b$ has zero time derivative. -/
theorem hasDerivAt_lagrangianFlowInvariant_eq_zero (b : ℝ) (u m q : ℝ → ℝ → ℝ) (x t : ℝ)
    (hq : ContDiffAt ℝ 2 (Function.uncurry q) (x, t))
    (hm : DifferentiableAt ℝ (Function.uncurry m) (q x t, t))
    (hflow : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), deriv (q p.1) p.2 = u (q p.1 p.2) p.2)
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) (q x t))
    (hqx_pos : 0 < deriv (fun y ↦ q y t) x)
    (hsol : momentumEquationResidual b u m (q x t) t = 0) :
    HasDerivAt (lagrangianFlowInvariant b m q x) 0 t := by
  simpa [hsol] using hasDerivAt_lagrangianFlowInvariant b u m q x t hq hm hflow hu hqx_pos

/-- If $q(x, 0) = x$ and $m(q(x, t), t)\,q_x(x, t)^b$ has zero time derivative for all $t$, then
$m(q(x, t), t)\,q_x(x, t)^b = m(x, 0)$ for all $t \in \mathbb{R}$. -/
theorem lagrangianFlowInvariant_eq_initial (b : ℝ) (m q : ℝ → ℝ → ℝ) (x : ℝ)
    (hq0 : ∀ y : ℝ, q y 0 = y)
    (hderiv : ∀ s : ℝ, HasDerivAt (lagrangianFlowInvariant b m q x) 0 s) (t : ℝ) :
    m (q x t) t * (deriv (fun y ↦ q y t) x) ^ b = m x 0 := by
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  have hqx0 : deriv (fun y ↦ q y 0) x = 1 := by
    simp_rw [hq0]
    exact deriv_id x
  simpa [lagrangianFlowInvariant_def, hq0 x, hqx0] using hconst

/-- **Preservation of positive momentum**: if $m(q(x, t), t)\,q_x(x, t)^b =
m(x, 0)$ with $m(x, 0) > 0$ and $q_x(x, t) > 0$, then $m(q(x, t), t) > 0$. -/
theorem momentum_pos_of_lagrangianFlow {b : ℝ} {m q : ℝ → ℝ → ℝ} {x t : ℝ}
    (hcons : m (q x t) t * (deriv (fun y ↦ q y t) x) ^ b = m x 0)
    (hm0 : 0 < m x 0) (hqx : 0 < deriv (fun y ↦ q y t) x) :
    0 < m (q x t) t := by
  have hrpow : 0 < (deriv (fun y ↦ q y t) x) ^ b := Real.rpow_pos_of_pos hqx b
  exact pos_of_mul_pos_left (hcons.symm ▸ hm0) hrpow.le

/-! ### 1.6 Reciprocal transformation, Ermakov–Pinney equation, and Schrödinger representation -/

/-- The velocity field $u(X, T) = p(X, T)^b - p(X, T)\,(\log p)_{XT}(X, T)$ in reciprocal
coordinates $(X, T)$. -/
def reciprocalVelocity (b : ℝ) (p : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  (p X T) ^ b - p X T * deriv (fun s ↦ deriv (fun Y ↦ Real.log (p Y s)) X) T

/-- Definitional formula for `reciprocalVelocity`. -/
theorem reciprocalVelocity_def (b : ℝ) (p : ℝ → ℝ → ℝ) (X T : ℝ) :
    reciprocalVelocity b p X T =
      (p X T) ^ b - p X T * deriv (fun s ↦ deriv (fun Y ↦ Real.log (p Y s)) X) T := by rfl

@[simp, grind =]
theorem reciprocalVelocity_apply (b : ℝ) (p : ℝ → ℝ → ℝ) (X T : ℝ) :
    reciprocalVelocity b p X T =
      (p X T) ^ b - p X T * deriv (fun s ↦ deriv (fun Y ↦ Real.log (p Y s)) X) T := by rfl

/-- Pointwise residual of the third-order reciprocal PDE
$\frac{\partial}{\partial T}\bigl(\frac{1}{p}\bigr) +
\frac{\partial}{\partial X}\bigl(p(\log p)_{XT} - p^b\bigr) = 0$. -/
def reciprocalPDEResidual (b : ℝ) (p : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  deriv (fun s ↦ 1 / p X s) T +
    deriv (fun Y ↦ p Y T * deriv (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) Y) T - (p Y T) ^ b) X

/-- Definitional formula for `reciprocalPDEResidual`. -/
theorem reciprocalPDEResidual_def (b : ℝ) (p : ℝ → ℝ → ℝ) (X T : ℝ) :
    reciprocalPDEResidual b p X T =
      deriv (fun s ↦ 1 / p X s) T +
        deriv (fun Y ↦
          p Y T * deriv (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) Y) T - (p Y T) ^ b) X := by rfl

@[simp, grind =]
theorem reciprocalPDEResidual_apply (b : ℝ) (p : ℝ → ℝ → ℝ) (X T : ℝ) :
    reciprocalPDEResidual b p X T =
      deriv (fun s ↦ 1 / p X s) T +
        deriv (fun Y ↦
          p Y T * deriv (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) Y) T - (p Y T) ^ b) X := by rfl

/-- A function $p(X, T)$ solves the third-order reciprocal $b$-family PDE on
$S \subseteq \mathbb{R} \times \mathbb{R}$ if $p > 0$, all derivatives appearing in the PDE
exist on $S$, and `reciprocalPDEResidual b p X T = 0` for all $(X, T) \in S$. -/
def IsReciprocalBFamilySolOn (b : ℝ) (p : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ X T : ℝ, (X, T) ∈ S →
    0 < p X T ∧
      DifferentiableAt ℝ (p X) T ∧
      DifferentiableAt ℝ (fun Y ↦ p Y T) X ∧
      DifferentiableAt ℝ (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) X) T ∧
      DifferentiableAt ℝ
        (fun Y ↦ p Y T * deriv (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) Y) T - (p Y T) ^ b)
        X ∧
      reciprocalPDEResidual b p X T = 0

/-- Definitional formula for `IsReciprocalBFamilySolOn`. -/
theorem isReciprocalBFamilySolOn_def (b : ℝ) (p : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsReciprocalBFamilySolOn b p S =
      (∀ X T : ℝ, (X, T) ∈ S →
        0 < p X T ∧
          DifferentiableAt ℝ (p X) T ∧
          DifferentiableAt ℝ (fun Y ↦ p Y T) X ∧
          DifferentiableAt ℝ (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) X) T ∧
          DifferentiableAt ℝ
            (fun Y ↦
              p Y T * deriv (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) Y) T - (p Y T) ^ b) X ∧
          reciprocalPDEResidual b p X T = 0) := by rfl

@[simp, grind =]
theorem isReciprocalBFamilySolOn_iff {b : ℝ} {p : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} :
    IsReciprocalBFamilySolOn b p S ↔
      ∀ X T : ℝ, (X, T) ∈ S →
        0 < p X T ∧
          DifferentiableAt ℝ (p X) T ∧
          DifferentiableAt ℝ (fun Y ↦ p Y T) X ∧
          DifferentiableAt ℝ (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) X) T ∧
          DifferentiableAt ℝ
            (fun Y ↦
              p Y T * deriv (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) Y) T - (p Y T) ^ b) X ∧
          reciprocalPDEResidual b p X T = 0 := by rfl

/-- **Forward reciprocal coordinate conservation law**: if $X(x, t)$ is $C^2$
near $(x, t)$ and satisfies $X_x = p$ and $X_t = - u p$ near $(x, t)$, then Schwarz symmetry
$X_{xt} = X_{tx}$ yields $p_t + (u p)_x = 0$. -/
theorem conservation_of_reciprocal_forward (X p u : ℝ → ℝ → ℝ) (x t : ℝ)
    (hX : ContDiffAt ℝ 2 (Function.uncurry X) (x, t))
    (hX_x : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, t), deriv (fun y ↦ X y q.2) q.1 = p q.1 q.2)
    (hX_t : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, t), deriv (X q.1) q.2 = -(u q.1 q.2 * p q.1 q.2)) :
    deriv (p x) t + deriv (fun y ↦ u y t * p y t) x = 0 := by
  rcases mixed_partials_of_contDiffAt2 hX with ⟨hxt, htx, hsymm⟩
  have hev_p : p x =ᶠ[𝓝 t] fun s ↦ deriv (fun y ↦ X y s) x := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hX_x] with s hs
    exact hs.symm
  have hev_up : (fun y ↦ u y t * p y t) =ᶠ[𝓝 x] fun y ↦ -deriv (X y) t := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hX_t] with y hy
    change deriv (X y) t = -(u y t * p y t) at hy
    linarith
  rw [hev_p.deriv_eq, hev_up.deriv_eq, hxt.deriv, htx.fun_neg.deriv, hsymm, add_neg_cancel]

/-- **Inverse reciprocal coordinate mixed-partial identity**: if $x(X, T)$ is
$C^2$ near $(X, T)$, $p$ is differentiable and positive at $(X, T)$, and $x_X = 1 / p$ and
$x_T = U$ near $(X, T)$, then $(p^{-1})_T - U_X = 0$ and $p U_X = -(\log p)_T$ at $(X, T)$. -/
theorem inverse_coords_mixed_partial (x p U : ℝ → ℝ → ℝ) (X T : ℝ)
    (hx : ContDiffAt ℝ 2 (Function.uncurry x) (X, T))
    (hp : DifferentiableAt ℝ (Function.uncurry p) (X, T))
    (hp_pos : 0 < p X T)
    (hx_X : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), deriv (fun Y ↦ x Y q.2) q.1 = 1 / p q.1 q.2)
    (hx_T : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), deriv (x q.1) q.2 = U q.1 q.2) :
    deriv (fun s ↦ 1 / p X s) T - deriv (fun Y ↦ U Y T) X = 0 ∧
      p X T * deriv (fun Y ↦ U Y T) X = -deriv (fun s ↦ Real.log (p X s)) T := by
  rcases mixed_partials_of_contDiffAt2 hx with ⟨hxt, htx, hsymm⟩
  have hev_inv : (fun s ↦ 1 / p X s) =ᶠ[𝓝 T] fun s ↦ deriv (fun Y ↦ x Y s) X := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hx_X] with s hs
    exact hs.symm
  have hev_U : (fun Y ↦ U Y T) =ᶠ[𝓝 X] fun Y ↦ deriv (x Y) T := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hx_T] with Y hY
    exact hY.symm
  have h1 : deriv (fun s ↦ 1 / p X s) T = deriv (fun Y ↦ U Y T) X := by
    rw [hev_inv.deriv_eq, hev_U.deriv_eq, hxt.deriv, htx.deriv, hsymm]
  have hp_T := hasDerivAt_snd_of_uncurry hp
  have hinv_d : deriv (fun s ↦ 1 / p X s) T = -deriv (p X) T / (p X T) ^ 2 := by
    rw [((hasDerivAt_const T (1 : ℝ)).fun_div hp_T hp_pos.ne').deriv, ← hp_T.deriv]
    ring
  have hlog_d : deriv (fun s ↦ Real.log (p X s)) T = deriv (p X) T / p X T := by
    rw [(hp_T.log hp_pos.ne').deriv, ← hp_T.deriv]
  refine ⟨sub_eq_zero.mpr h1, ?_⟩
  rw [← h1, hinv_d, hlog_d]
  field_simp [hp_pos.ne']

/-- **Reciprocal third-order PDE from reciprocal coordinates ( $\to$
)**: if $x(X, T)$ is $C^2$ near $(X, T)$ with $x_X = 1 / p$ and
$x_T = \mathrm{reciprocalVelocity}\,b\,p$ near $(X, T)$, then Schwarz symmetry $x_{XT} = x_{TX}$
immediately yields `reciprocalPDEResidual b p X T = 0`. -/
theorem reciprocalPDEResidual_eq_zero_of_reciprocal_coords (b : ℝ) (x p : ℝ → ℝ → ℝ) (X T : ℝ)
    (hx : ContDiffAt ℝ 2 (Function.uncurry x) (X, T))
    (hx_X : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), deriv (fun Y ↦ x Y q.2) q.1 = 1 / p q.1 q.2)
    (hx_T : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T),
      deriv (x q.1) q.2 = reciprocalVelocity b p q.1 q.2) :
    reciprocalPDEResidual b p X T = 0 := by
  rcases mixed_partials_of_contDiffAt2 hx with ⟨hxt, htx, hsymm⟩
  have hev_inv : (fun s ↦ 1 / p X s) =ᶠ[𝓝 T] fun s ↦ deriv (fun Y ↦ x Y s) X := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hx_X] with s hs
    exact hs.symm
  have hev_flux :
      (fun Y ↦ p Y T * deriv (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) Y) T - (p Y T) ^ b)
        =ᶠ[𝓝 X] fun Y ↦ -deriv (x Y) T := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hx_T] with Y hY
    change deriv (x Y) T = reciprocalVelocity b p Y T at hY
    rw [hY, reciprocalVelocity_apply]
    ring
  rw [reciprocalPDEResidual_def, hev_inv.deriv_eq, hev_flux.deriv_eq, hxt.deriv,
    htx.fun_neg.deriv, hsymm, add_neg_cancel]

/-- **Derivation of `reciprocalVelocity` from the reciprocal coordinate transformation**: if $x, p$
are $C^3$ near $(X, T)$ with $p(X, T) > 0$, $u$ is $C^2$ near $(x(X, T), T)$,
$x_X = 1 / p$, $x_T = U$, $u(x(X, T), T) = U(X, T)$, and $m(x(X, T), T) = p(X, T)^b$ near
$(X, T)$, then $U = \mathrm{reciprocalVelocity}\,b\,p$ in a neighborhood of $(X, T)$. -/
theorem reciprocalVelocity_eq_of_inverse_coords (b : ℝ) (x p u U : ℝ → ℝ → ℝ) (X T : ℝ)
    (hx : ContDiffAt ℝ 3 (Function.uncurry x) (X, T))
    (hp : ContDiffAt ℝ 3 (Function.uncurry p) (X, T))
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x X T, T))
    (hp_pos : 0 < p X T)
    (hx_X : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), deriv (fun Y ↦ x Y q.2) q.1 = 1 / p q.1 q.2)
    (hx_T : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), deriv (x q.1) q.2 = U q.1 q.2)
    (hU_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), u (x q.1 q.2) q.2 = U q.1 q.2)
    (hm_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T),
      spacetimeMomentum u (x q.1 q.2) q.2 = (p q.1 q.2) ^ b) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), U q.1 q.2 = reciprocalVelocity b p q.1 q.2 := by
  have hx2 : ContDiffAt ℝ 2 (Function.uncurry x) (X, T) := hx.of_le (by norm_num)
  have hp2 : ContDiffAt ℝ 2 (Function.uncurry p) (X, T) := hp.of_le (by norm_num)
  obtain ⟨Ux, hUx_mem, hUx_c2⟩ := hx2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨Up, hUp_mem, hUp_c2⟩ := hp2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨Wu, hWu_mem, hWu_c2⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hWu_mem with ⟨Wu', hWu'_sub, hWu'_open, hxt_Wu'⟩
  have hWu'_c2 : ContDiffOn ℝ 2 (Function.uncurry u) Wu' := hWu_c2.mono hWu'_sub
  have hall : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T),
      q ∈ Ux ∧ q ∈ Up ∧ 0 < p q.1 q.2 ∧ (x q.1 q.2, q.2) ∈ Wu' ∧
        deriv (fun Y ↦ x Y q.2) q.1 = 1 / p q.1 q.2 ∧
        deriv (x q.1) q.2 = U q.1 q.2 ∧ u (x q.1 q.2) q.2 = U q.1 q.2 ∧
        spacetimeMomentum u (x q.1 q.2) q.2 = (p q.1 q.2) ^ b := by
    have hpos : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), 0 < p q.1 q.2 :=
      hp2.continuousAt.tendsto.eventually (lt_mem_nhds hp_pos)
    have hwu : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), (x q.1 q.2, q.2) ∈ Wu' :=
      (hx2.continuousAt.prodMk continuousAt_snd).eventually (hWu'_open.mem_nhds hxt_Wu')
    exact (((((((eventually_of_mem hUx_mem fun _ h ↦ h).and
      (eventually_of_mem hUp_mem fun _ h ↦ h)).and hpos).and hwu).and hx_X).and hx_T).and
        hU_eq).and hm_eq |>.mono
      fun _ ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases eventually_nhds_iff.mp hall with ⟨V, hVS, hV_open, hXT_V⟩
  let uX : ℝ → ℝ → ℝ := fun z s ↦ fderiv ℝ (Function.uncurry u) (z, s) (1, 0)
  have hx_d_V : ∀ q ∈ V, HasDerivAt (fun Y ↦ x Y q.2) (1 / p q.1 q.2) q.1 := fun q hq ↦ by
    have hxq : ContDiffAt ℝ 2 (Function.uncurry x) q :=
      (hUx_c2 q (hVS q hq).1).contDiffAt (mem_of_superset (hV_open.mem_nhds hq) fun r hr ↦
        (hVS r hr).1)
    have hd := hasDerivAt_fst_of_uncurry (hxq.differentiableAt two_ne_zero)
    exact hd.congr_deriv (by rw [← hd.deriv, (hVS q hq).2.2.2.2.1])
  have hux_eq_V : ∀ q ∈ V, uX (x q.1 q.2) q.2 = -deriv (fun r ↦ Real.log (p q.1 r)) q.2 := by
    intro q hq
    have hVq : V ∈ 𝓝 q := hV_open.mem_nhds hq
    have hxq : ContDiffAt ℝ 2 (Function.uncurry x) q :=
      (hUx_c2 q (hVS q hq).1).contDiffAt (mem_of_superset hVq fun r hr ↦ (hVS r hr).1)
    have hpq : ContDiffAt ℝ 2 (Function.uncurry p) q :=
      (hUp_c2 q (hVS q hq).2.1).contDiffAt (mem_of_superset hVq fun r hr ↦ (hVS r hr).2.1)
    have hpq_pos : 0 < p q.1 q.2 := (hVS q hq).2.2.1
    have hmix := (inverse_coords_mixed_partial x p U q.1 q.2 hxq (hpq.differentiableAt two_ne_zero)
      hpq_pos (eventually_of_mem hVq fun r hr ↦ (hVS r hr).2.2.2.2.1)
      (eventually_of_mem hVq fun r hr ↦ (hVS r hr).2.2.2.2.2.1)).2
    have huq : ContDiffAt ℝ 2 (Function.uncurry u) (x q.1 q.2, q.2) :=
      (hWu'_c2 _ (hVS q hq).2.2.2.1).contDiffAt (hWu'_open.mem_nhds (hVS q hq).2.2.2.1)
    have hU_ev : (fun Y ↦ U Y q.2) =ᶠ[𝓝 q.1] fun Y ↦ u (x Y q.2) q.2 := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hVq] with Y hY
      exact (hVS (Y, q.2) hY).2.2.2.2.2.2.1.symm
    have hux_d : HasDerivAt (fun z ↦ u z q.2) (uX (x q.1 q.2) q.2) (x q.1 q.2) :=
      hasDerivAt_fst_of_uncurry (huq.differentiableAt two_ne_zero)
    have hUX_eq : deriv (fun Y ↦ U Y q.2) q.1 = uX (x q.1 q.2) q.2 * (1 / p q.1 q.2) := by
      rw [hU_ev.deriv_eq]
      simpa [Function.comp_def] using (hux_d.comp q.1 (hx_d_V q hq)).deriv
    rw [hUX_eq] at hmix
    have hmul : p q.1 q.2 * (uX (x q.1 q.2) q.2 * (1 / p q.1 q.2)) = uX (x q.1 q.2) q.2 := by
      field_simp [hpq_pos.ne']
    linarith
  refine eventually_of_mem (hV_open.mem_nhds hXT_V) fun q hq ↦ ?_
  have hVq : V ∈ 𝓝 q := hV_open.mem_nhds hq
  have hpq : ContDiffAt ℝ 2 (Function.uncurry p) q :=
    (hUp_c2 q (hVS q hq).2.1).contDiffAt (mem_of_superset hVq fun r hr ↦ (hVS r hr).2.1)
  have hpq_pos : 0 < p q.1 q.2 := (hVS q hq).2.2.1
  have huq : ContDiffAt ℝ 2 (Function.uncurry u) (x q.1 q.2, q.2) :=
    (hWu'_c2 _ (hVS q hq).2.2.2.1).contDiffAt (hWu'_open.mem_nhds (hVS q hq).2.2.2.1)
  have huX_c1 : ContDiffAt ℝ 1 (Function.uncurry uX) (x q.1 q.2, q.2) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp _
      (huq.fderiv_right (m := 1) (by norm_num))
  have hu_x_ev : (fun z ↦ deriv (fun w ↦ u w q.2) z) =ᶠ[𝓝 (x q.1 q.2)] fun z ↦ uX z q.2 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hWu'_open.mem_nhds (hVS q hq).2.2.2.1)] with z hz
    exact (hasDerivAt_fst_of_uncurry
      (((hWu'_c2 (z, q.2) hz).contDiffAt (hWu'_open.mem_nhds hz)).differentiableAt
        two_ne_zero)).deriv
  have huxx_d : HasDerivAt (fun z ↦ uX z q.2)
      (deriv (deriv (fun w ↦ u w q.2)) (x q.1 q.2)) (x q.1 q.2) := by
    have hd := hasDerivAt_fst_of_uncurry (huX_c1.differentiableAt one_ne_zero)
    exact hd.congr_deriv (by rw [← hd.deriv, hu_x_ev.deriv_eq])
  rcases mixed_partials_of_contDiffAt2 (f := fun Y r ↦ Real.log (p Y r))
      (hpq.log hpq_pos.ne') with ⟨hlog_xt, hlog_tx, hlog_symm⟩
  have hcomp_eq : (fun Y ↦ uX (x Y q.2) q.2) =ᶠ[𝓝 q.1]
      fun Y ↦ -deriv (fun r ↦ Real.log (p Y r)) q.2 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hVq] with Y hY
    exact hux_eq_V (Y, q.2) hY
  have hlhs_d : deriv (fun Y ↦ uX (x Y q.2) q.2) q.1 =
      deriv (deriv (fun w ↦ u w q.2)) (x q.1 q.2) * (1 / p q.1 q.2) := by
    simpa [Function.comp_def] using (huxx_d.comp q.1 (hx_d_V q hq)).deriv
  have hrhs_d : deriv (fun Y ↦ -deriv (fun r ↦ Real.log (p Y r)) q.2) q.1 =
      -deriv (fun r ↦ deriv (fun Z ↦ Real.log (p Z r)) q.1) q.2 := by
    rw [hlog_tx.fun_neg.deriv, ← hlog_symm, ← hlog_xt.deriv]
  have huxx_val : deriv (deriv (fun w ↦ u w q.2)) (x q.1 q.2) =
      -p q.1 q.2 * deriv (fun r ↦ deriv (fun Z ↦ Real.log (p Z r)) q.1) q.2 := by
    have heq : deriv (deriv (fun w ↦ u w q.2)) (x q.1 q.2) * (1 / p q.1 q.2) =
        -deriv (fun r ↦ deriv (fun Z ↦ Real.log (p Z r)) q.1) q.2 := by
      rw [← hlhs_d, hcomp_eq.deriv_eq, hrhs_d]
    calc
      deriv (deriv (fun w ↦ u w q.2)) (x q.1 q.2) =
          p q.1 q.2 * (deriv (deriv (fun w ↦ u w q.2)) (x q.1 q.2) * (1 / p q.1 q.2)) := by
            field_simp [hpq_pos.ne']
      _ = -p q.1 q.2 * deriv (fun r ↦ deriv (fun Z ↦ Real.log (p Z r)) q.1) q.2 := by
            rw [heq]; ring
  have hm_val := (hVS q hq).2.2.2.2.2.2.2
  have hU_val := (hVS q hq).2.2.2.2.2.2.1
  rw [spacetimeMomentum_apply, hU_val, huxx_val] at hm_val
  rw [reciprocalVelocity_apply]
  linarith

/-- **Full inverse-coordinate derivation of the reciprocal $b$-family PDE ( $\to$
)**: given $C^3$ coordinates $x(X, T)$, $p(X, T) > 0$, and $C^2$ velocity $u(x, t)$
satisfying $\mathrm{d}x = \frac{1}{p}\,\mathrm{d}X + U\,\mathrm{d}T$, $u(x(X, T), T) = U(X, T)$,
and $m = u - u_{xx} = p^b$ near $(X, T)$, derive $(p^{-1})_T - U_X = 0$,
$p U_X = -(\log p)_T$, $U = \mathrm{reciprocalVelocity}\,b\,p$ near $(X, T)$, and
`reciprocalPDEResidual b p X T = 0`. -/
theorem reciprocalPDEResidual_eq_zero_of_inverse_coords (b : ℝ) (x p u U : ℝ → ℝ → ℝ) (X T : ℝ)
    (hx : ContDiffAt ℝ 3 (Function.uncurry x) (X, T))
    (hp : ContDiffAt ℝ 3 (Function.uncurry p) (X, T))
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x X T, T))
    (hp_pos : 0 < p X T)
    (hx_X : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), deriv (fun Y ↦ x Y q.2) q.1 = 1 / p q.1 q.2)
    (hx_T : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), deriv (x q.1) q.2 = U q.1 q.2)
    (hU_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), u (x q.1 q.2) q.2 = U q.1 q.2)
    (hm_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T),
      spacetimeMomentum u (x q.1 q.2) q.2 = (p q.1 q.2) ^ b) :
    (deriv (fun s ↦ 1 / p X s) T - deriv (fun Y ↦ U Y T) X = 0) ∧
      (p X T * deriv (fun Y ↦ U Y T) X = -deriv (fun s ↦ Real.log (p X s)) T) ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), U q.1 q.2 = reciprocalVelocity b p q.1 q.2) ∧
      reciprocalPDEResidual b p X T = 0 := by
  have hx2 : ContDiffAt ℝ 2 (Function.uncurry x) (X, T) := hx.of_le (by norm_num)
  have hp1 : DifferentiableAt ℝ (Function.uncurry p) (X, T) :=
    (hp.of_le (m := 2) (by norm_num)).differentiableAt two_ne_zero
  have hmix := inverse_coords_mixed_partial x p U X T hx2 hp1 hp_pos hx_X hx_T
  have hU_recip :=
    reciprocalVelocity_eq_of_inverse_coords b x p u U X T hx hp hu hp_pos hx_X hx_T hU_eq hm_eq
  have hx_T_recip : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T),
      deriv (x q.1) q.2 = reciprocalVelocity b p q.1 q.2 :=
    (hx_T.and hU_recip).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  exact ⟨hmix.1, hmix.2, hU_recip,
    reciprocalPDEResidual_eq_zero_of_reciprocal_coords b x p X T hx2 hx_X hx_T_recip⟩

/-- The Ermakov–Pinney potential
$V(X) = -\frac{1}{2 p(X)} p_{XX}(X) + \frac{1}{4 p(X)^2}\bigl(p_X(X)^2 - 1\bigr)$ associated with a
profile $p : \mathbb{R} \to \mathbb{R}$. -/
def ermakovPotential (p : ℝ → ℝ) (X : ℝ) : ℝ :=
  -(1 / (2 * p X)) * deriv (deriv p) X + (1 / (4 * (p X) ^ 2)) * ((deriv p X) ^ 2 - 1)

/-- Definitional formula for `ermakovPotential`. -/
theorem ermakovPotential_def (p : ℝ → ℝ) (X : ℝ) :
    ermakovPotential p X =
      -(1 / (2 * p X)) * deriv (deriv p) X +
        (1 / (4 * (p X) ^ 2)) * ((deriv p X) ^ 2 - 1) := by rfl

@[simp, grind =]
theorem ermakovPotential_apply (p : ℝ → ℝ) (X : ℝ) :
    ermakovPotential p X =
      -(1 / (2 * p X)) * deriv (deriv p) X +
        (1 / (4 * (p X) ^ 2)) * ((deriv p X) ^ 2 - 1) := by rfl

/-- Pointwise residual $p p_{XX} - \frac{1}{2} p_X^2 + 2 V p^2 + \frac{1}{2}$ of the
Ermakov–Pinney equation. -/
def ermakovPinneyResidual (V p : ℝ → ℝ) (X : ℝ) : ℝ :=
  p X * deriv (deriv p) X - (1 / 2 : ℝ) * (deriv p X) ^ 2 + 2 * V X * (p X) ^ 2 + 1 / 2

/-- Definitional formula for `ermakovPinneyResidual`. -/
theorem ermakovPinneyResidual_def (V p : ℝ → ℝ) (X : ℝ) :
    ermakovPinneyResidual V p X =
      p X * deriv (deriv p) X - (1 / 2 : ℝ) * (deriv p X) ^ 2 +
        2 * V X * (p X) ^ 2 + 1 / 2 := by rfl

@[simp, grind =]
theorem ermakovPinneyResidual_apply (V p : ℝ → ℝ) (X : ℝ) :
    ermakovPinneyResidual V p X =
      p X * deriv (deriv p) X - (1 / 2 : ℝ) * (deriv p X) ^ 2 +
        2 * V X * (p X) ^ 2 + 1 / 2 := by rfl

/-- A function $p : \mathbb{R} \to \mathbb{R}$ solves the Ermakov–Pinney equation
with potential $V : \mathbb{R} \to \mathbb{R}$ on $S \subseteq \mathbb{R}$ if $p$ is twice
differentiable and `ermakovPinneyResidual V p X = 0` for all $X \in S$. -/
def IsErmakovPinneySol (V p : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ X ∈ S, DifferentiableAt ℝ p X ∧ DifferentiableAt ℝ (deriv p) X ∧
    ermakovPinneyResidual V p X = 0

/-- Definitional formula for `IsErmakovPinneySol`. -/
theorem isErmakovPinneySol_def (V p : ℝ → ℝ) (S : Set ℝ) :
    IsErmakovPinneySol V p S =
      (∀ X ∈ S, DifferentiableAt ℝ p X ∧ DifferentiableAt ℝ (deriv p) X ∧
        ermakovPinneyResidual V p X = 0) := by rfl

@[simp, grind =]
theorem isErmakovPinneySol_iff {V p : ℝ → ℝ} {S : Set ℝ} :
    IsErmakovPinneySol V p S ↔
      ∀ X ∈ S, DifferentiableAt ℝ p X ∧ DifferentiableAt ℝ (deriv p) X ∧
        ermakovPinneyResidual V p X = 0 := by rfl

/-- At any point $X$ where $p(X) \ne 0$, the Ermakov–Pinney residual equals
$2 p(X)^2 (V(X) - \mathrm{ermakovPotential}\,p\,X)$. -/
theorem ermakovPinneyResidual_eq_two_mul_sq_mul_sub {V p : ℝ → ℝ} {X : ℝ} (hp : p X ≠ 0) :
    ermakovPinneyResidual V p X = 2 * (p X) ^ 2 * (V X - ermakovPotential p X) := by
  rw [ermakovPinneyResidual_def, ermakovPotential_def]
  field_simp [hp]
  ring

/-- For $p(X) \ne 0$, $p$ satisfies the Ermakov–Pinney equation with potential $V$ at $X$ if and
only if $V(X) = \mathrm{ermakovPotential}\,p\,X$. -/
theorem ermakovPinneyResidual_eq_zero_iff_ermakovPotential {V p : ℝ → ℝ} {X : ℝ} (hp : p X ≠ 0) :
    ermakovPinneyResidual V p X = 0 ↔ V X = ermakovPotential p X := by
  rw [ermakovPinneyResidual_eq_two_mul_sq_mul_sub hp, mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp)), sub_eq_zero]

/-- **Equivalence of the reciprocal third-order PDE and the second conservation law**: in terms of
the jet values $(p, p_X, p_{XX}, p_T, p_{XT}, p_{XXT})$ at a point where $p > 0$ and $b \ne 1$, the
left-hand side of
$\frac{\partial V}{\partial T} + \frac{b}{2(b - 1)} \frac{\partial}{\partial X}(p^{b - 1}) = 0$ is
identically $-\frac{1}{2 p}$ times the left-hand side of
$\frac{\partial}{\partial T}(p^{-1}) + \frac{\partial}{\partial X}\bigl(p(\log p)_{XT} - p^b\bigr)
= 0$. -/
theorem secondConservationLaw_eq_neg_div_two_mul_reciprocalPDEResidual
    (b p pX pXX pT pXT pXXT : ℝ) (hp : 0 < p) :
    let VT := -pXXT / (2 * p) + pXX * pT / (2 * p ^ 2) + pX * pXT / (2 * p ^ 2) -
      (pX ^ 2 - 1) * pT / (2 * p ^ 3)
    let dpb1_X := (b / 2) * p ^ (b - 2) * pX
    let recipLHS := -pT / p ^ 2 + pXXT - pXX * pT / p - pX * pXT / p +
      pX ^ 2 * pT / p ^ 2 - b * p ^ (b - 1) * pX
    VT + dpb1_X = -(1 / (2 * p)) * recipLHS := by
  intro VT dpb1_X recipLHS
  dsimp only [VT, dpb1_X, recipLHS]
  have hrpow : p ^ (b - 1) = p ^ (b - 2) * p := by
    rw [← Real.rpow_add_one hp.ne']
    congr 2
    ring
  rw [hrpow]
  field_simp [hp.ne']
  ring

/-- **Function-level second conservation law**: for $b \ne 1$ and any $C^3$ positive
function $p(X, T)$ near $(X, T)$, the conservation law residual
$V_T + \frac{b}{2(b - 1)} (p^{b - 1})_X$ with $V = \mathrm{ermakovPotential}(p(\cdot, T))$ equals
$-\frac{1}{2 p(X, T)}$ times `reciprocalPDEResidual b p X T`. -/
theorem secondConservationLaw_function_eq {b : ℝ} (hb : b ≠ 1) (p : ℝ → ℝ → ℝ) (X T : ℝ)
    (hp : ContDiffAt ℝ 3 (Function.uncurry p) (X, T)) (hp_pos : 0 < p X T) :
    deriv (fun s ↦ ermakovPotential (fun Y ↦ p Y s) X) T +
        (b / (2 * (b - 1))) * deriv (fun Y ↦ (p Y T) ^ (b - 1)) X =
      -(1 / (2 * p X T)) * reciprocalPDEResidual b p X T := by
  let P : ℝ × ℝ → ℝ := Function.uncurry p
  let pX_fn : ℝ → ℝ → ℝ := fun Y s ↦ fderiv ℝ P (Y, s) (1, 0)
  let pT_fn : ℝ → ℝ → ℝ := fun Y s ↦ fderiv ℝ P (Y, s) (0, 1)
  obtain ⟨U, hU_mem, hU_c3⟩ := hp.contDiffOn (m := 3) le_rfl (by simp)
  have hp_pos_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (X, T), 0 < p q.1 q.2 :=
    hp.continuousAt.tendsto.eventually (lt_mem_nhds hp_pos)
  rcases eventually_nhds_iff.mp ((eventually_of_mem hU_mem fun _ h ↦ h).and hp_pos_ev) with
    ⟨V, hVS, hV_open, hXT_V⟩
  have hV_c3 : ContDiffOn ℝ 3 P V := hU_c3.mono fun q hq ↦ (hVS q hq).1
  have hP_c2 : ContDiffAt ℝ 2 P (X, T) := hp.of_le (by norm_num)
  have hpX_c2 : ContDiffAt ℝ 2 (Function.uncurry pX_fn) (X, T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp _
      (hp.fderiv_right (m := 2) (by norm_num))
  have hpT_c2 : ContDiffAt ℝ 2 (Function.uncurry pT_fn) (X, T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.contDiffAt.comp _
      (hp.fderiv_right (m := 2) (by norm_num))
  have hP_diff_V : ∀ q ∈ V, DifferentiableAt ℝ P q := fun q hq ↦
    ((hV_c3 q hq).contDiffAt (hV_open.mem_nhds hq)).differentiableAt (by norm_num)
  have hpX_V : ∀ q ∈ V, deriv (fun Z ↦ p Z q.2) q.1 = pX_fn q.1 q.2 := fun q hq ↦
    (hasDerivAt_fst_of_uncurry (hP_diff_V q hq)).deriv
  have hpT_V : ∀ q ∈ V, deriv (p q.1) q.2 = pT_fn q.1 q.2 := fun q hq ↦
    (hasDerivAt_snd_of_uncurry (hP_diff_V q hq)).deriv
  rcases mixed_partials_of_contDiffAt2 hP_c2 with ⟨hP_xt, hP_tx, hP_symm⟩
  rcases mixed_partials_of_contDiffAt2 hpX_c2 with ⟨hpX_xt, hpX_tx, hpX_symm⟩
  let p0 := p X T
  let pX0 := pX_fn X T
  let pT0 := pT_fn X T
  let pXX0 := deriv (fun Y ↦ pX_fn Y T) X
  let pXT0 := deriv (pX_fn X) T
  let pXXT0 := fderiv ℝ (fderiv ℝ (Function.uncurry pX_fn)) (X, T) (0, 1) (1, 0)
  have hXT_eq : pXT0 = fderiv ℝ (fderiv ℝ P) (X, T) (0, 1) (1, 0) := by
    have hev : pX_fn X =ᶠ[𝓝 T] fun s ↦ deriv (fun Y ↦ p Y s) X := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hV_open.mem_nhds hXT_V)] with s hs
      exact (hpX_V (X, s) hs).symm
    rw [show pXT0 = deriv (pX_fn X) T from rfl, hev.deriv_eq, hP_xt.deriv]
  have hTX_eq : deriv (fun Y ↦ pT_fn Y T) X = pXT0 := by
    have hev : (fun Y ↦ pT_fn Y T) =ᶠ[𝓝 X] fun Y ↦ deriv (p Y) T := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hV_open.mem_nhds hXT_V)] with Y hY
      exact (hpT_V (Y, T) hY).symm
    rw [hev.deriv_eq, hP_tx.deriv, ← hP_symm, ← hXT_eq]
  have hP_dT : HasDerivAt (p X) pT0 T := hasDerivAt_snd_of_uncurry (hP_diff_V (X, T) hXT_V)
  have hP_dX : HasDerivAt (fun Y ↦ p Y T) pX0 X :=
    hasDerivAt_fst_of_uncurry (hP_diff_V (X, T) hXT_V)
  have hpX_dT : HasDerivAt (pX_fn X) pXT0 T := by
    have hd := hasDerivAt_snd_of_uncurry (hpX_c2.differentiableAt two_ne_zero)
    exact hd.congr_deriv (by rw [← hd.deriv])
  have hpX_dX : HasDerivAt (fun Y ↦ pX_fn Y T) pXX0 X := by
    have hd := hasDerivAt_fst_of_uncurry (hpX_c2.differentiableAt two_ne_zero)
    exact hd.congr_deriv (by rw [← hd.deriv])
  have hpT_dX : HasDerivAt (fun Y ↦ pT_fn Y T) pXT0 X := by
    have hd := hasDerivAt_fst_of_uncurry (hpT_c2.differentiableAt two_ne_zero)
    exact hd.congr_deriv (by rw [← hd.deriv, hTX_eq])
  have hpXX_dT : HasDerivAt (fun s ↦ deriv (deriv (fun Y ↦ p Y s)) X) pXXT0 T := by
    have hev : (fun s ↦ deriv (deriv (fun Y ↦ p Y s)) X) =ᶠ[𝓝 T]
        fun s ↦ deriv (fun Y ↦ pX_fn Y s) X := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hV_open.mem_nhds hXT_V)] with s hs
      have hevY : deriv (fun Z ↦ p Z s) =ᶠ[𝓝 X] fun Y ↦ pX_fn Y s := by
        filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
          (hV_open.mem_nhds hs)] with Y hY
        exact hpX_V (Y, s) hY
      exact hevY.deriv_eq
    exact hpX_xt.congr_of_eventuallyEq hev
  have hVT_eq : deriv (fun s ↦ ermakovPotential (fun Y ↦ p Y s) X) T =
      -pXXT0 / (2 * p0) + pXX0 * pT0 / (2 * p0 ^ 2) + pX0 * pXT0 / (2 * p0 ^ 2) -
        (pX0 ^ 2 - 1) * pT0 / (2 * p0 ^ 3) := by
    have hev_V : (fun s ↦ ermakovPotential (fun Y ↦ p Y s) X) =ᶠ[𝓝 T]
        fun s ↦ -(1 / (2 * p X s)) * deriv (deriv (fun Y ↦ p Y s)) X +
          (1 / (4 * (p X s) ^ 2)) * ((pX_fn X s) ^ 2 - 1) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hV_open.mem_nhds hXT_V)] with s hs
      rw [ermakovPotential_apply, hpX_V (X, s) hs]
    have hd1 : HasDerivAt (fun s ↦ -(1 / (2 * p X s))) (pT0 / (2 * p0 ^ 2)) T := by
      have hinv := (hasDerivAt_const T (1 : ℝ)).fun_div (hP_dT.const_mul 2)
        (mul_ne_zero two_ne_zero hp_pos.ne')
      refine hinv.fun_neg.congr_deriv ?_
      dsimp only [p0, pT0]
      field_simp [hp_pos.ne']
      ring
    have hd2 : HasDerivAt (fun s ↦ 1 / (4 * (p X s) ^ 2)) (-pT0 / (2 * p0 ^ 3)) T := by
      have h4p2 : HasDerivAt (fun s ↦ 4 * (p X s) ^ 2) (4 * (2 * p0 * pT0)) T := by
        simpa [mul_assoc] using (hP_dT.pow 2).const_mul 4
      have hinv := (hasDerivAt_const T (1 : ℝ)).fun_div h4p2
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp_pos.ne'))
      refine hinv.congr_deriv ?_
      dsimp only [p0, pT0]
      field_simp [hp_pos.ne']
      ring
    have hd3 : HasDerivAt (fun s ↦ (pX_fn X s) ^ 2 - 1) (2 * pX0 * pXT0) T := by
      simpa [mul_assoc] using (hpX_dT.pow 2).sub_const 1
    have hdV := (hd1.fun_mul hpXX_dT).fun_add (hd2.fun_mul hd3)
    have hpXX_at : deriv (deriv (fun Y ↦ p Y T)) X = pXX0 := by
      have hevY : deriv (fun Z ↦ p Z T) =ᶠ[𝓝 X] fun Y ↦ pX_fn Y T := by
        filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
          (hV_open.mem_nhds hXT_V)] with Y hY
        exact hpX_V (Y, T) hY
      exact hevY.deriv_eq
    rw [hev_V.deriv_eq, hdV.deriv, hpXX_at]
    dsimp only [p0, pX0, pT0, pXX0, pXT0, pXXT0]
    field_simp [hp_pos.ne']
    ring
  have hdpb1_eq : (b / (2 * (b - 1))) * deriv (fun Y ↦ (p Y T) ^ (b - 1)) X =
      (b / 2) * p0 ^ (b - 2) * pX0 := by
    rw [(hP_dX.rpow_const (p := b - 1) (Or.inl hp_pos.ne')).deriv]
    have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
    have hexp : b - 1 - 1 = b - 2 := by ring
    rw [hexp]
    dsimp only [p0, pX0]
    field_simp [hb1]
  have hrecip_eq : reciprocalPDEResidual b p X T =
      -pT0 / p0 ^ 2 + pXXT0 - pXX0 * pT0 / p0 - pX0 * pXT0 / p0 +
        pX0 ^ 2 * pT0 / p0 ^ 2 - b * p0 ^ (b - 1) * pX0 := by
    have hd_inv : deriv (fun s ↦ 1 / p X s) T = -pT0 / p0 ^ 2 := by
      have hd := (hasDerivAt_const T (1 : ℝ)).fun_div hP_dT hp_pos.ne'
      rw [hd.deriv]
      dsimp only [p0, pT0]
      ring
    have hev_flux :
        (fun Y ↦ p Y T * deriv (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) Y) T - (p Y T) ^ b)
          =ᶠ[𝓝 X]
        fun Y ↦ deriv (pX_fn Y) T - (pX_fn Y T * pT_fn Y T) / p Y T - (p Y T) ^ b := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hV_open.mem_nhds hXT_V)] with Y hY
      have hpY_pos : 0 < p Y T := (hVS (Y, T) hY).2
      have hlog_ev : (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) Y) =ᶠ[𝓝 T]
          fun s ↦ pX_fn Y s / p Y s := by
        filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
          (hV_open.mem_nhds hY)] with s hs
        exact ((hasDerivAt_fst_of_uncurry (hP_diff_V (Y, s) hs)).log (hVS (Y, s) hs).2.ne').deriv
      have hY_c2 : ContDiffAt ℝ 2 (Function.uncurry pX_fn) (Y, T) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp _
          (((hV_c3 (Y, T) hY).contDiffAt (hV_open.mem_nhds hY)).fderiv_right (m := 2)
            (by norm_num))
      have hYt_pX := hasDerivAt_snd_of_uncurry (hY_c2.differentiableAt two_ne_zero)
      have hYt_p := hasDerivAt_snd_of_uncurry (hP_diff_V (Y, T) hY)
      have hlog_dT : deriv (fun s ↦ deriv (fun Z ↦ Real.log (p Z s)) Y) T =
          (deriv (pX_fn Y) T * p Y T - pX_fn Y T * pT_fn Y T) / (p Y T) ^ 2 := by
        rw [hlog_ev.deriv_eq, (hYt_pX.fun_div hYt_p hpY_pos.ne').deriv, hYt_pX.deriv]
      rw [hlog_dT]
      field_simp [hpY_pos.ne']
    have hd_pXTX : HasDerivAt (fun Y ↦ deriv (pX_fn Y) T) pXXT0 X := by
      simpa [pXXT0, hpX_symm] using hpX_tx
    have hd_quot := (hpX_dX.fun_mul hpT_dX).fun_div hP_dX hp_pos.ne'
    have hd_rpow : HasDerivAt (fun Y ↦ (p Y T) ^ b) (b * p0 ^ (b - 1) * pX0) X := by
      simpa [p0, mul_comm, mul_left_comm, mul_assoc] using
        hP_dX.rpow_const (p := b) (Or.inl hp_pos.ne')
    have hd_flux := (hd_pXTX.fun_sub hd_quot).fun_sub hd_rpow
    rw [reciprocalPDEResidual_def, hd_inv, hev_flux.deriv_eq, hd_flux.deriv]
    dsimp only [p0, pX0, pT0, pXX0, pXT0, pXXT0]
    field_simp [hp_pos.ne']
    ring
  rw [hVT_eq, hdpb1_eq, hrecip_eq]
  exact secondConservationLaw_eq_neg_div_two_mul_reciprocalPDEResidual b p0 pX0 pXX0 pT0 pXT0
    pXXT0 hp_pos

/-- Corollary of `secondConservationLaw_function_eq`: for $b \ne 1$ and $C^3$ positive $p$,
$V_T + \frac{b}{2(b - 1)}(p^{b - 1})_X = 0$ at $(X, T)$ if and only if
`reciprocalPDEResidual b p X T = 0`. -/
theorem secondConservationLaw_eq_zero_iff {b : ℝ} (hb : b ≠ 1) (p : ℝ → ℝ → ℝ) (X T : ℝ)
    (hp : ContDiffAt ℝ 3 (Function.uncurry p) (X, T)) (hp_pos : 0 < p X T) :
    deriv (fun s ↦ ermakovPotential (fun Y ↦ p Y s) X) T +
        (b / (2 * (b - 1))) * deriv (fun Y ↦ (p Y T) ^ (b - 1)) X = 0 ↔
      reciprocalPDEResidual b p X T = 0 := by
  rw [secondConservationLaw_function_eq hb p X T hp hp_pos, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hp_pos.ne')))]

/-- The paper's 1D Wronskian convention
$W(\psi_+, \psi_-)(X) = \psi_{+, X}(X)\,\psi_-(X) - \psi_{-, X}(X)\,\psi_+(X)$ (line 364). -/
def schrodingerWronskian (ψ₁ ψ₂ : ℝ → ℝ) (X : ℝ) : ℝ :=
  deriv ψ₁ X * ψ₂ X - deriv ψ₂ X * ψ₁ X

/-- Definitional formula for `schrodingerWronskian`. -/
theorem schrodingerWronskian_def (ψ₁ ψ₂ : ℝ → ℝ) (X : ℝ) :
    schrodingerWronskian ψ₁ ψ₂ X = deriv ψ₁ X * ψ₂ X - deriv ψ₂ X * ψ₁ X := by rfl

@[simp, grind =]
theorem schrodingerWronskian_apply (ψ₁ ψ₂ : ℝ → ℝ) (X : ℝ) :
    schrodingerWronskian ψ₁ ψ₂ X = deriv ψ₁ X * ψ₂ X - deriv ψ₂ X * ψ₁ X := by rfl

/-- Connection with `ODE.analyticWronskian`: `schrodingerWronskian ψ₁ ψ₂ X` is the negative of the
$2 \times 2$ determinant `ODE.analyticWronskian ![ψ₁, ψ₂] X`. -/
theorem schrodingerWronskian_eq_neg_analyticWronskian (ψ₁ ψ₂ : ℝ → ℝ) (X : ℝ) :
    schrodingerWronskian ψ₁ ψ₂ X = -analyticWronskian ![ψ₁, ψ₂] X := by
  rw [schrodingerWronskian_def, analyticWronskian_pair]
  ring

/-- **Abel's Wronskian constancy for the 1D Schrödinger equation**: if $\psi_+$ and $\psi_-$ both
satisfy $(\partial_X^2 + V(X))\psi_\pm = 0$ at $X$, then the derivative of
$W(\psi_+, \psi_-)$ at $X$ is $0$. -/
theorem hasDerivAt_schrodingerWronskian_eq_zero {V ψ₁ ψ₂ : ℝ → ℝ} {X : ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ X) (hdψ₁ : DifferentiableAt ℝ (deriv ψ₁) X)
    (hψ₂ : DifferentiableAt ℝ ψ₂ X) (hdψ₂ : DifferentiableAt ℝ (deriv ψ₂) X)
    (heq₁ : deriv (deriv ψ₁) X + V X * ψ₁ X = 0)
    (heq₂ : deriv (deriv ψ₂) X + V X * ψ₂ X = 0) :
    HasDerivAt (schrodingerWronskian ψ₁ ψ₂) 0 X := by
  have hfn : schrodingerWronskian ψ₁ ψ₂ = fun Y ↦ deriv ψ₁ Y * ψ₂ Y - deriv ψ₂ Y * ψ₁ Y :=
    funext (schrodingerWronskian_apply ψ₁ ψ₂)
  rw [hfn]
  refine ((hdψ₁.hasDerivAt.fun_mul hψ₂.hasDerivAt).sub
    (hdψ₂.hasDerivAt.fun_mul hψ₁.hasDerivAt)).congr_deriv ?_
  linear_combination ψ₂ X * heq₁ - ψ₁ X * heq₂

/-- **Schrödinger product representation of the Ermakov–Pinney equation**: if
$\psi_+$ and $\psi_-$ satisfy the 1D Schrödinger equation $(\partial_X^2 + V)\psi_\pm = 0$ and have
unit squared Wronskian $W(\psi_+, \psi_-)^2 = 1$, then their product $p = \psi_+ \psi_-$ satisfies
the Ermakov–Pinney equation $p p_{XX} - \frac{1}{2} p_X^2 + 2 V p^2 + \frac{1}{2} = 0$. -/
theorem ermakovPinney_of_schrodinger_product {V ψ₁ ψ₂ : ℝ → ℝ} {X : ℝ}
    (hψ₁ : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ ψ₁ Y)
    (hdψ₁ : DifferentiableAt ℝ (deriv ψ₁) X)
    (hψ₂ : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ ψ₂ Y)
    (hdψ₂ : DifferentiableAt ℝ (deriv ψ₂) X)
    (heq₁ : deriv (deriv ψ₁) X + V X * ψ₁ X = 0)
    (heq₂ : deriv (deriv ψ₂) X + V X * ψ₂ X = 0)
    (hW : (schrodingerWronskian ψ₁ ψ₂ X) ^ 2 = 1) :
    ermakovPinneyResidual V (fun Y ↦ ψ₁ Y * ψ₂ Y) X = 0 := by
  have h1X : DifferentiableAt ℝ ψ₁ X := hψ₁.self_of_nhds
  have h2X : DifferentiableAt ℝ ψ₂ X := hψ₂.self_of_nhds
  have hp_deriv_ev :
      deriv (fun Y ↦ ψ₁ Y * ψ₂ Y) =ᶠ[𝓝 X] fun Y ↦ deriv ψ₁ Y * ψ₂ Y + ψ₁ Y * deriv ψ₂ Y := by
    filter_upwards [hψ₁, hψ₂] with Y h1Y h2Y
    exact deriv_mul h1Y h2Y
  have hpX : deriv (fun Y ↦ ψ₁ Y * ψ₂ Y) X = deriv ψ₁ X * ψ₂ X + ψ₁ X * deriv ψ₂ X :=
    hp_deriv_ev.self_of_nhds
  have hpXX :
      deriv (deriv (fun Y ↦ ψ₁ Y * ψ₂ Y)) X =
        deriv (deriv ψ₁) X * ψ₂ X + 2 * deriv ψ₁ X * deriv ψ₂ X + ψ₁ X * deriv (deriv ψ₂) X := by
    have hd : HasDerivAt (fun Y ↦ deriv ψ₁ Y * ψ₂ Y + ψ₁ Y * deriv ψ₂ Y)
        ((deriv (deriv ψ₁) X * ψ₂ X + deriv ψ₁ X * deriv ψ₂ X) +
          (deriv ψ₁ X * deriv ψ₂ X + ψ₁ X * deriv (deriv ψ₂) X)) X :=
      (hdψ₁.hasDerivAt.fun_mul h2X.hasDerivAt).add (h1X.hasDerivAt.fun_mul hdψ₂.hasDerivAt)
    rw [(hd.congr_of_eventuallyEq hp_deriv_ev).deriv]
    ring
  rw [ermakovPinneyResidual_def, hpX, hpXX]
  rw [schrodingerWronskian_def] at hW
  linear_combination (ψ₁ X * ψ₂ X ^ 2) * heq₁ + (ψ₁ X ^ 2 * ψ₂ X) * heq₂ - (1 / 2 : ℝ) * hW

/-- Logarithmic derivative formula $\frac{\psi_{+, X}}{\psi_+} = \frac{p_X + 1}{2 p}$ for the first
Schrödinger wavefunction when $p = \psi_+ \psi_-$ and $W(\psi_+, \psi_-) = 1$ (line 369). -/
theorem deriv_psi_pos_div_eq {ψ₁ ψ₂ : ℝ → ℝ} {X : ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ X) (hψ₂ : DifferentiableAt ℝ ψ₂ X)
    (h1_ne : ψ₁ X ≠ 0) (h2_ne : ψ₂ X ≠ 0)
    (hW : schrodingerWronskian ψ₁ ψ₂ X = 1) :
    let p := fun Y ↦ ψ₁ Y * ψ₂ Y
    deriv ψ₁ X / ψ₁ X = (deriv p X + 1) / (2 * p X) := by
  intro p
  have hpX : deriv p X = deriv ψ₁ X * ψ₂ X + ψ₁ X * deriv ψ₂ X := deriv_mul hψ₁ hψ₂
  dsimp only [p]
  rw [hpX, ← hW, schrodingerWronskian_def]
  field_simp [h1_ne, h2_ne]
  ring

/-- Logarithmic derivative formula $\frac{\psi_{-, X}}{\psi_-} = \frac{p_X - 1}{2 p}$ for the second
Schrödinger wavefunction when $p = \psi_+ \psi_-$ and $W(\psi_+, \psi_-) = 1$ (line 369). -/
theorem deriv_psi_neg_div_eq {ψ₁ ψ₂ : ℝ → ℝ} {X : ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ X) (hψ₂ : DifferentiableAt ℝ ψ₂ X)
    (h1_ne : ψ₁ X ≠ 0) (h2_ne : ψ₂ X ≠ 0)
    (hW : schrodingerWronskian ψ₁ ψ₂ X = 1) :
    let p := fun Y ↦ ψ₁ Y * ψ₂ Y
    deriv ψ₂ X / ψ₂ X = (deriv p X - 1) / (2 * p X) := by
  intro p
  have hpX : deriv p X = deriv ψ₁ X * ψ₂ X + ψ₁ X * deriv ψ₂ X := deriv_mul hψ₁ hψ₂
  dsimp only [p]
  rw [hpX, ← hW, schrodingerWronskian_def]
  field_simp [h1_ne, h2_ne]
  ring

/-- **Hodograph derivative of $\log(\psi_+ / \psi_-)$**: if $p(X) = \psi_+(X)\,\psi_-(X) \ne 0$ and
$W(\psi_+, \psi_-)(X) = 1$, then
$\frac{\mathrm{d}}{\mathrm{d}X} \log\bigl(\frac{\psi_+(X)}{\psi_-(X)}\bigr) = \frac{1}{p(X)}$. -/
theorem hasDerivAt_log_div_psi_eq_inv {ψ₁ ψ₂ : ℝ → ℝ} {X : ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ X) (hψ₂ : DifferentiableAt ℝ ψ₂ X)
    (h1_ne : ψ₁ X ≠ 0) (h2_ne : ψ₂ X ≠ 0)
    (hW : schrodingerWronskian ψ₁ ψ₂ X = 1) :
    HasDerivAt (fun Y ↦ Real.log (ψ₁ Y / ψ₂ Y)) (1 / (ψ₁ X * ψ₂ X)) X := by
  have hdiv : HasDerivAt (fun Y ↦ ψ₁ Y / ψ₂ Y) (1 / (ψ₂ X) ^ 2) X := by
    refine (hψ₁.hasDerivAt.fun_div hψ₂.hasDerivAt h2_ne).congr_deriv ?_
    rw [mul_comm (ψ₁ X) (deriv ψ₂ X), ← schrodingerWronskian_def, hW]
  refine (hdiv.log (div_ne_zero h1_ne h2_ne)).congr_deriv ?_
  field_simp [h1_ne, h2_ne]

/-- **Constructive Schrödinger product converse (, lines 359–370)**: given any
positive twice-differentiable profile $p$ on an open interval $(a, b)$ and basepoint
$X_0 \in (a, b)$, setting $\theta(X) = \frac{1}{2}\int_{X_0}^X \frac{\mathrm{d}s}{p(s)}$,
$\psi_+(X) = \sqrt{p(X)}\,\mathrm{e}^{\theta(X)}$, and
$\psi_-(X) = \sqrt{p(X)}\,\mathrm{e}^{-\theta(X)}$ yields positive twice-differentiable
solutions to $(\partial_X^2 + \mathrm{ermakovPotential}\,p)\psi_\pm = 0$ on $(a, b)$ with
$p = \psi_+ \psi_-$, $W(\psi_+, \psi_-) = 1$, and
`IsErmakovPinneySol (ermakovPotential p) p (Ioo a b)`. -/
theorem exists_schrodinger_product_of_pos {a b X₀ : ℝ} (hX₀ : X₀ ∈ Ioo a b) (p : ℝ → ℝ)
    (hp : ∀ X ∈ Ioo a b, 0 < p X ∧ DifferentiableAt ℝ p X ∧ DifferentiableAt ℝ (deriv p) X) :
    ∃ ψ₁ ψ₂ : ℝ → ℝ,
      (∀ X ∈ Ioo a b,
        0 < ψ₁ X ∧ 0 < ψ₂ X ∧
          ψ₁ X * ψ₂ X = p X ∧
          schrodingerWronskian ψ₁ ψ₂ X = 1 ∧
          DifferentiableAt ℝ ψ₁ X ∧ DifferentiableAt ℝ (deriv ψ₁) X ∧
          DifferentiableAt ℝ ψ₂ X ∧ DifferentiableAt ℝ (deriv ψ₂) X ∧
          deriv (deriv ψ₁) X + ermakovPotential p X * ψ₁ X = 0 ∧
          deriv (deriv ψ₂) X + ermakovPotential p X * ψ₂ X = 0 ∧
          ermakovPinneyResidual (ermakovPotential p) p X = 0) ∧
      IsErmakovPinneySol (ermakovPotential p) p (Ioo a b) := by
  let invp : ℝ → ℝ := fun s ↦ 1 / p s
  let θ : ℝ → ℝ := fun X ↦ (1 / 2 : ℝ) * ∫ s in X₀..X, invp s
  let ψ₁ : ℝ → ℝ := fun X ↦ Real.sqrt (p X) * Real.exp (θ X)
  let ψ₂ : ℝ → ℝ := fun X ↦ Real.sqrt (p X) * Real.exp (-θ X)
  have hinvp_cont : ∀ X ∈ Ioo a b, ContinuousAt invp X := fun X hX ↦
    continuousAt_const.div (hp X hX).2.1.continuousAt (hp X hX).1.ne'
  have hinvp_on : ContinuousOn invp (Ioo a b) := continuousOn_of_forall_continuousAt hinvp_cont
  have hinvp_meas : ∀ X ∈ Ioo a b, StronglyMeasurableAtFilter invp (𝓝 X) :=
    fun X hX ↦ hinvp_on.stronglyMeasurableAtFilter isOpen_Ioo X hX
  have hθ_deriv : ∀ X ∈ Ioo a b, HasDerivAt θ (1 / (2 * p X)) X := by
    intro X hX
    have hint : IntervalIntegrable invp MeasureTheory.volume X₀ X :=
      (hinvp_on.mono (ordConnected_Ioo.uIcc_subset hX₀ hX)).intervalIntegrable
    refine ((intervalIntegral.integral_hasDerivAt_right hint (hinvp_meas X hX)
      (hinvp_cont X hX)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    change (1 / 2 : ℝ) * (1 / p X) = 1 / (2 * p X)
    ring
  have hψ₁_d1 : ∀ X ∈ Ioo a b, HasDerivAt ψ₁ (((deriv p X + 1) / (2 * p X)) * ψ₁ X) X := by
    intro X hX
    have hp_pos := (hp X hX).1
    have hsq_pos : 0 < Real.sqrt (p X) := Real.sqrt_pos.mpr hp_pos
    refine (((hp X hX).2.1.hasDerivAt.sqrt hp_pos.ne').fun_mul
      (hθ_deriv X hX).exp).congr_deriv ?_
    dsimp only [ψ₁]
    field_simp [hp_pos.ne', hsq_pos.ne']
    rw [Real.sq_sqrt hp_pos.le]
    ring
  have hψ₂_d1 : ∀ X ∈ Ioo a b, HasDerivAt ψ₂ (((deriv p X - 1) / (2 * p X)) * ψ₂ X) X := by
    intro X hX
    have hp_pos := (hp X hX).1
    have hsq_pos : 0 < Real.sqrt (p X) := Real.sqrt_pos.mpr hp_pos
    refine (((hp X hX).2.1.hasDerivAt.sqrt hp_pos.ne').fun_mul
      (hθ_deriv X hX).fun_neg.exp).congr_deriv ?_
    dsimp only [ψ₂]
    field_simp [hp_pos.ne', hsq_pos.ne']
    rw [Real.sq_sqrt hp_pos.le]
    ring
  have hprod : ∀ X ∈ Ioo a b, ψ₁ X * ψ₂ X = p X := by
    intro X hX
    dsimp only [ψ₁, ψ₂]
    calc
      Real.sqrt (p X) * Real.exp (θ X) * (Real.sqrt (p X) * Real.exp (-θ X)) =
          (Real.sqrt (p X) * Real.sqrt (p X)) * (Real.exp (θ X) * Real.exp (-θ X)) := by ring
      _ = p X := by
          rw [Real.mul_self_sqrt (hp X hX).1.le, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
  refine ⟨ψ₁, ψ₂, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · have hp_pos := (hp X hX).1
    have hψ₁_pos : 0 < ψ₁ X := mul_pos (Real.sqrt_pos.mpr hp_pos) (Real.exp_pos _)
    have hψ₂_pos : 0 < ψ₂ X := mul_pos (Real.sqrt_pos.mpr hp_pos) (Real.exp_pos _)
    have hW_eq : schrodingerWronskian ψ₁ ψ₂ X = 1 := by
      rw [schrodingerWronskian_def, (hψ₁_d1 X hX).deriv, (hψ₂_d1 X hX).deriv]
      calc
        ((deriv p X + 1) / (2 * p X)) * ψ₁ X * ψ₂ X -
            ((deriv p X - 1) / (2 * p X)) * ψ₂ X * ψ₁ X =
            (2 / (2 * p X)) * (ψ₁ X * ψ₂ X) := by ring
        _ = 1 := by rw [hprod X hX]; field_simp [hp_pos.ne']
    have hψ₁_ev : deriv ψ₁ =ᶠ[𝓝 X] fun Y ↦ ((deriv p Y + 1) / (2 * p Y)) * ψ₁ Y :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hX) fun Y hY ↦ (hψ₁_d1 Y hY).deriv
    have hψ₂_ev : deriv ψ₂ =ᶠ[𝓝 X] fun Y ↦ ((deriv p Y - 1) / (2 * p Y)) * ψ₂ Y :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hX) fun Y hY ↦ (hψ₂_d1 Y hY).deriv
    have h2p : HasDerivAt (fun Y ↦ 2 * p Y) (2 * deriv p X) X :=
      (hp X hX).2.1.hasDerivAt.const_mul 2
    have hdp_d : HasDerivAt (deriv p) (deriv (deriv p) X) X := (hp X hX).2.2.hasDerivAt
    have hd2_1 : HasDerivAt (deriv ψ₁) _ X :=
      (((hdp_d.add_const 1).fun_div h2p (mul_ne_zero two_ne_zero hp_pos.ne')).fun_mul
        (hψ₁_d1 X hX)).congr_of_eventuallyEq hψ₁_ev
    have hd2_2 : HasDerivAt (deriv ψ₂) _ X :=
      (((hdp_d.sub_const 1).fun_div h2p (mul_ne_zero two_ne_zero hp_pos.ne')).fun_mul
        (hψ₂_d1 X hX)).congr_of_eventuallyEq hψ₂_ev
    have heq₁ : deriv (deriv ψ₁) X + ermakovPotential p X * ψ₁ X = 0 := by
      rw [hd2_1.deriv, ermakovPotential_apply]
      field_simp [hp_pos.ne']
      ring
    have heq₂ : deriv (deriv ψ₂) X + ermakovPotential p X * ψ₂ X = 0 := by
      rw [hd2_2.deriv, ermakovPotential_apply]
      field_simp [hp_pos.ne']
      ring
    exact ⟨hψ₁_pos, hψ₂_pos, hprod X hX, hW_eq, (hψ₁_d1 X hX).differentiableAt,
      hd2_1.differentiableAt, (hψ₂_d1 X hX).differentiableAt, hd2_2.differentiableAt,
      heq₁, heq₂, (ermakovPinneyResidual_eq_zero_iff_ermakovPotential hp_pos.ne').mpr rfl⟩
  · exact ⟨(hp X hX).2.1, (hp X hX).2.2,
      (ermakovPinneyResidual_eq_zero_iff_ermakovPotential (hp X hX).1.ne').mpr rfl⟩

/-! ### 1.7 Ramp similarity solution and Painlevé III equation -/

/-- The ramp similarity solution $u(x, t) = \frac{x}{(b + 1) t}$ of the $b$-family PDE. -/
def rampVelocity (b x t : ℝ) : ℝ :=
  x / ((b + 1) * t)

/-- Definitional formula for `rampVelocity`. -/
theorem rampVelocity_def (b x t : ℝ) :
    rampVelocity b x t = x / ((b + 1) * t) := by rfl

@[simp, grind =]
theorem rampVelocity_apply (b x t : ℝ) :
    rampVelocity b x t = x / ((b + 1) * t) := by rfl

private lemma deriv_rampVelocity_x (b x t : ℝ) :
    deriv (fun y ↦ rampVelocity b y t) x = 1 / ((b + 1) * t) :=
  ((hasDerivAt_id' x).div_const ((b + 1) * t)).deriv

private lemma deriv_deriv_rampVelocity_x (b x t : ℝ) :
    deriv (deriv (fun y ↦ rampVelocity b y t)) x = 0 := by
  have hev : deriv (fun y ↦ rampVelocity b y t) = fun _ ↦ 1 / ((b + 1) * t) := by
    ext y; exact deriv_rampVelocity_x b y t
  rw [hev, deriv_const]

/-- Because `rampVelocity` is linear in $x$, its momentum density $m = u - u_{xx}$ coincides
with `rampVelocity`. -/
theorem spacetimeMomentum_rampVelocity (b x t : ℝ) :
    spacetimeMomentum (rampVelocity b) x t = rampVelocity b x t := by
  rw [spacetimeMomentum_def, deriv_deriv_rampVelocity_x, sub_zero]

/-- For $b \ne -1$ and $t \ne 0$, the ramp profile $u(x, t) = \frac{x}{(b + 1)t}$ satisfies the
dispersionless $b$-family PDE. -/
theorem bFamilyResidual_rampVelocity {b x t : ℝ} (hb : b + 1 ≠ 0) (ht : t ≠ 0) :
    bFamilyResidual b (rampVelocity b) x t = 0 := by
  have hbt : (b + 1) * t ≠ 0 := mul_ne_zero hb ht
  have hut : deriv (rampVelocity b x) t = -x / ((b + 1) * t ^ 2) := by
    have hd : HasDerivAt (fun s : ℝ ↦ x / ((b + 1) * s))
        (-x * (b + 1) / ((b + 1) * t) ^ 2) t := by
      refine ((hasDerivAt_const t x).fun_div
        ((hasDerivAt_id' t).const_mul (b + 1)) hbt).congr_deriv ?_
      ring
    change deriv (fun s : ℝ ↦ x / ((b + 1) * s)) t = _
    rw [hd.deriv]
    field_simp [hb, ht]
  have huxxx : deriv (deriv (deriv (fun y ↦ rampVelocity b y t))) x = 0 := by
    have hev : deriv (deriv (fun y ↦ rampVelocity b y t)) = fun _ ↦ 0 := by
      ext y; exact deriv_deriv_rampVelocity_x b y t
    rw [hev, deriv_const]
  have huxxt : deriv (fun s ↦ deriv (deriv (fun y ↦ rampVelocity b y s)) x) t = 0 := by
    simp_rw [deriv_deriv_rampVelocity_x, deriv_const]
  rw [bFamilyResidual_def, hut, huxxt, deriv_rampVelocity_x, deriv_deriv_rampVelocity_x,
    huxxx, rampVelocity_def]
  field_simp [hb, ht]
  ring

/-- For $b \ne -1$ and $t \ne 0$, the ramp profile $u(x, t) = \frac{x}{(b + 1)t}$ satisfies the
momentum density equation with $m = u$. -/
theorem momentumEquationResidual_rampVelocity {b x t : ℝ} (hb : b + 1 ≠ 0) (ht : t ≠ 0) :
    momentumEquationResidual b (rampVelocity b) (spacetimeMomentum (rampVelocity b)) x t = 0 := by
  have hbt : (b + 1) * t ≠ 0 := mul_ne_zero hb ht
  have hut : DifferentiableAt ℝ (rampVelocity b x) t :=
    differentiableAt_const x |>.div (differentiableAt_id.const_mul (b + 1)) hbt
  have huxxt : DifferentiableAt ℝ
      (fun s ↦ deriv (deriv (fun y ↦ rampVelocity b y s)) x) t := by
    simp_rw [deriv_deriv_rampVelocity_x]
    exact differentiableAt_const 0
  have hux : DifferentiableAt ℝ (fun y ↦ rampVelocity b y t) x :=
    differentiableAt_id.div_const ((b + 1) * t)
  have huxxx : DifferentiableAt ℝ (deriv (deriv (fun y ↦ rampVelocity b y t))) x := by
    have hev : deriv (deriv (fun y ↦ rampVelocity b y t)) = fun _ ↦ 0 := by
      ext y; exact deriv_deriv_rampVelocity_x b y t
    rw [hev]
    exact differentiableAt_const 0
  rw [momentumEquationResidual_spacetimeMomentum_eq_bFamilyResidual b (rampVelocity b) x t
    hut huxxt hux huxxx]
  exact bFamilyResidual_rampVelocity hb ht

/-- **Non-constant Lagrangian flow witness on `rampVelocity b`**: for $b + 1 \ne 0$ and $t > 0$,
the explicit characteristic flow $q(x, t) = x\,t^{1 / (b + 1)}$ satisfies $q_x(x, t) > 0$,
the conservation theorem `hasDerivAt_lagrangianFlowInvariant_eq_zero`, and preserves the exact
invariant $m(q(x, t), t)\,q_x(x, t)^b = \frac{x}{b + 1}$. -/
theorem rampVelocity_lagrangianFlowInvariant {b : ℝ} (hb : b + 1 ≠ 0) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    let q : ℝ → ℝ → ℝ := fun y s ↦ y * s ^ (1 / (b + 1))
    0 < deriv (fun y ↦ q y t) x ∧
      HasDerivAt (lagrangianFlowInvariant b (spacetimeMomentum (rampVelocity b)) q x) 0 t ∧
      lagrangianFlowInvariant b (spacetimeMomentum (rampVelocity b)) q x t = x / (b + 1) := by
  intro q
  let m : ℝ → ℝ → ℝ := spacetimeMomentum (rampVelocity b)
  have hqx_eq : deriv (fun y ↦ q y t) x = t ^ (1 / (b + 1)) := by
    have hd : HasDerivAt (fun y ↦ q y t) (1 * t ^ (1 / (b + 1))) x :=
      (hasDerivAt_id' x).mul_const (t ^ (1 / (b + 1)))
    simpa using hd.deriv
  have hqx_pos : 0 < deriv (fun y ↦ q y t) x := by
    rw [hqx_eq]
    exact Real.rpow_pos_of_pos ht (1 / (b + 1))
  have hq_c2 : ContDiffAt ℝ 2 (Function.uncurry q) (x, t) := by
    have hf : Function.uncurry q = fun p : ℝ × ℝ ↦ p.1 * p.2 ^ (1 / (b + 1)) := rfl
    rw [hf]
    exact contDiffAt_fst.mul ((contDiffAt_snd (𝕜 := ℝ)).rpow_const_of_ne ht.ne')
  have hm_diff : DifferentiableAt ℝ (Function.uncurry m) (q x t, t) := by
    have hf : Function.uncurry m = fun p : ℝ × ℝ ↦ p.1 / ((b + 1) * p.2) := by
      ext ⟨y, s⟩
      exact spacetimeMomentum_rampVelocity b y s
    rw [hf]
    fun_prop (disch := exact mul_ne_zero hb ht.ne')
  have hflow : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), deriv (q p.1) p.2 = rampVelocity b (q p.1 p.2) p.2 := by
    filter_upwards [continuousAt_snd.tendsto.eventually (lt_mem_nhds ht)] with p hp
    have hd : HasDerivAt (fun s : ℝ ↦ p.1 * s ^ (1 / (b + 1)))
        (p.1 * ((1 / (b + 1)) * p.2 ^ (1 / (b + 1) - 1))) p.2 :=
      ((Real.hasDerivAt_rpow_const (p := 1 / (b + 1)) (Or.inl hp.ne')).const_mul p.1).congr_deriv
        (by ring)
    change deriv (fun s ↦ p.1 * s ^ (1 / (b + 1))) p.2 =
      (p.1 * p.2 ^ (1 / (b + 1))) / ((b + 1) * p.2)
    rw [hd.deriv]
    have hpow : p.2 ^ (1 / (b + 1)) = p.2 ^ (1 / (b + 1) - 1) * p.2 := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    rw [hpow]
    field_simp [hb, hp.ne']
  have hu : DifferentiableAt ℝ (fun y ↦ rampVelocity b y t) (q x t) :=
    differentiableAt_id.div_const ((b + 1) * t)
  have hderiv := hasDerivAt_lagrangianFlowInvariant_eq_zero b (rampVelocity b) m q x t
    hq_c2 hm_diff hflow hu hqx_pos (momentumEquationResidual_rampVelocity hb ht.ne')
  have hval : lagrangianFlowInvariant b m q x t = x / (b + 1) := by
    dsimp only [m]
    rw [lagrangianFlowInvariant_apply, spacetimeMomentum_rampVelocity, rampVelocity_apply, hqx_eq]
    have hmul : (t ^ (1 / (b + 1))) ^ b = t ^ (b / (b + 1)) := by
      rw [← Real.rpow_mul ht.le]; congr 1; ring
    have hsum : t ^ (1 / (b + 1)) * t ^ (b / (b + 1)) = t := by
      rw [← Real.rpow_add ht, show 1 / (b + 1) + b / (b + 1) = 1 by field_simp [hb]; ring,
        Real.rpow_one]
    dsimp only [q]
    rw [hmul]
    calc
      (x * t ^ (1 / (b + 1))) / ((b + 1) * t) * t ^ (b / (b + 1)) =
          x * (t ^ (1 / (b + 1)) * t ^ (b / (b + 1))) / ((b + 1) * t) := by ring
      _ = x * t / ((b + 1) * t) := by rw [hsum]
      _ = x / (b + 1) := by field_simp [hb, ht.ne']
  exact ⟨hqx_pos, hderiv, hval⟩

/-- Right-hand side
$\frac{1}{w}\bigl(\frac{\mathrm{d}w}{\mathrm{d}\zeta}\bigr)^2 -
\frac{1}{\zeta}\frac{\mathrm{d}w}{\mathrm{d}\zeta} + \frac{1}{\zeta}(\alpha w^2 + \beta) +
\gamma w^3 + \frac{\delta}{w}$ of the third Painlevé equation. -/
def painleveIIIRHS (α β γ δ ζ w w' : ℝ) : ℝ :=
  w' ^ 2 / w - w' / ζ + (α * w ^ 2 + β) / ζ + γ * w ^ 3 + δ / w

/-- Definitional formula for `painleveIIIRHS`. -/
theorem painleveIIIRHS_def (α β γ δ ζ w w' : ℝ) :
    painleveIIIRHS α β γ δ ζ w w' =
      w' ^ 2 / w - w' / ζ + (α * w ^ 2 + β) / ζ + γ * w ^ 3 + δ / w := by rfl

@[simp, grind =]
theorem painleveIIIRHS_apply (α β γ δ ζ w w' : ℝ) :
    painleveIIIRHS α β γ δ ζ w w' =
      w' ^ 2 / w - w' / ζ + (α * w ^ 2 + β) / ζ + γ * w ^ 3 + δ / w := by rfl

/-- A function $w : \mathbb{R} \to \mathbb{R}$ solves the third Painlevé equation
with parameters $(\alpha, \beta, \gamma, \delta)$ on $S \subseteq \mathbb{R}$ if for every
$\zeta \in S$, $\zeta \ne 0$, $w(\zeta) \ne 0$, $w$ is twice differentiable at $\zeta$, and
$w_{\zeta\zeta}(\zeta) =
\mathrm{painleveIIIRHS}\,\alpha\,\beta\,\gamma\,\delta\,\zeta\,(w\,\zeta)\,(w_\zeta\,\zeta)$. -/
def IsPainleveIIISol (α β γ δ : ℝ) (w : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ζ ∈ S, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ DifferentiableAt ℝ w ζ ∧ DifferentiableAt ℝ (deriv w) ζ ∧
    deriv (deriv w) ζ = painleveIIIRHS α β γ δ ζ (w ζ) (deriv w ζ)

/-- Definitional formula for `IsPainleveIIISol`. -/
theorem isPainleveIIISol_def (α β γ δ : ℝ) (w : ℝ → ℝ) (S : Set ℝ) :
    IsPainleveIIISol α β γ δ w S =
      (∀ ζ ∈ S, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ DifferentiableAt ℝ w ζ ∧ DifferentiableAt ℝ (deriv w) ζ ∧
        deriv (deriv w) ζ = painleveIIIRHS α β γ δ ζ (w ζ) (deriv w ζ)) := by rfl

@[simp, grind =]
theorem isPainleveIIISol_iff {α β γ δ : ℝ} {w : ℝ → ℝ} {S : Set ℝ} :
    IsPainleveIIISol α β γ δ w S ↔
      ∀ ζ ∈ S, ζ ≠ 0 ∧ w ζ ≠ 0 ∧ DifferentiableAt ℝ w ζ ∧ DifferentiableAt ℝ (deriv w) ζ ∧
        deriv (deriv w) ζ = painleveIIIRHS α β γ δ ζ (w ζ) (deriv w ζ) := by rfl

end Papers.arxiv_2201_00265

end
