module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A mass
   conservative Eulerian-Lagrangian Runge-Kutta discontinuous Galerkin method for wave equations
   with large time stepping", arXiv:2207.13736 (v1), https://arxiv.org/abs/2207.13736. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13736.HyperbolicSystem1D
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Mass-Conservative ELDG Formulation and Runge–Kutta Time Stepping

Formalizes Section 3.1 Step (3)–(4) (up to the Butcher tableaus and fully discrete RK steps)
of Hong–Qiu (`arXiv:2207.13736v1`).

## Main declarations

* **Continuous weak derivation**:
  * `Papers.arxiv_2207_13736.intervalIntegral_deriv_dynamic`: moving-interval Reynolds
    transport differentiation identity on $[\tilde{x}_L(t), \tilde{x}_R(t)]$.
  * `Papers.arxiv_2207_13736.wave_char_reynolds_integrand`,
    `Papers.arxiv_2207_13736.wave_char_reynolds_weak_ode`,
    `Papers.arxiv_2207_13736.wave_continuous_integral_update`:
    continuous characteristic weak formulation `\eqref{eqn: equation1}`–
    `\eqref{eqn:integralu1continuous}`.
* **Semi-discrete ELDG operators**:
  * `Papers.arxiv_2207_13736.waveCharFlux`,
    `Papers.arxiv_2207_13736.waveInterfaceLFNumFlux`,
    `Papers.arxiv_2207_13736.waveELDGRHS`,
    `Papers.arxiv_2207_13736.waveELDGRHS_const_one`:
    characteristic flux $f^{im}$, interface Lax–Friedrichs flux $\widehat{f^{im}_{j+1/2}}$, and
    semi-discrete operator $L_{im}$ for both $i, m \in \mathrm{Fin}\;2$.
  * `Papers.arxiv_2207_13736.periodicTraceMinus`,
    `Papers.arxiv_2207_13736.periodicTracePlus`,
    `Papers.arxiv_2207_13736.periodicWaveLFNumFlux`:
    periodic boundary trace extraction on `dgSpace` and automatic interface-flux periodicity.
* **Fully discrete RK-ELDG schemes on `dgSpace`**:
  * `Papers.arxiv_2207_13736.ssprk2Tableau`, `Papers.arxiv_2207_13736.rk2MidpointTableau`:
    Runge–Kutta Butcher tableaus (Tables 3.1 and 3.2) via `ButcherTableau`.
  * `Papers.arxiv_2207_13736.forwardEulerWaveStep`,
    `Papers.arxiv_2207_13736.intervalIntegral_forwardEulerWaveStep`,
    `Papers.arxiv_2207_13736.ssprk2WaveStep`,
    `Papers.arxiv_2207_13736.literalSSPRK2WaveStep`,
    `Papers.arxiv_2207_13736.rk2MidpointWaveStep`:
    Forward Euler `\eqref{eq: forward-euler for system}`, repaired and literal SSPRK2
    `\eqref{eq: sspRK2_system}`, and Step (2)(b3) midpoint RK2 scheme (Figure `\ref{iso16}`).

## Source correspondence

* `algorithm_Q.tex`:
  * Sec 3.1 Step (3) (lines 834–928, 1066): `\eqref{eqn: equation1}`–
    `\eqref{eqn:integralu1}`, semi-discrete $L_{11}, L_{12}$, and $u^2_h$ counterpart.
  * Sec 3.1 Step (4) (lines 1167–1256): Forward Euler `\eqref{eq: forward-euler for system}`,
    Table `\ref{Table:SSPRK2ButcherTable}`, `\eqref{eq: sspRK2_system}`, Table
    `\ref{Table:RK2ButcherTable}`, Figure `\ref{iso16}`.

## Formalization Notes

See `README.md#formalization-notes` and `Errata1D.lean` for the proof that literal
`\eqref{eq: sspRK2_system}` (`literalSSPRK2WaveStep`) omits the $t^n$ stage RHS term present in
`ssprk2WaveStep`.
-/

@[expose] public section

namespace Papers.arxiv_2207_13736

open MeasureTheory Set
open scoped Topology

/-! ### Continuous Weak Formulation and Moving-Interval Reynolds Transport -/

section ContinuousWeakDerivation

private lemma hasDerivAt_dynamicEdge_sub (xL0 xR0 tNext nuL nuR t : ℝ) :
    HasDerivAt (fun τ ↦ dynamicEdge xR0 tNext nuR τ - dynamicEdge xL0 tNext nuL τ)
      (nuR - nuL) t :=
  (hasDerivAt_dynamicEdge xR0 tNext nuR t).sub (hasDerivAt_dynamicEdge xL0 tNext nuL t)

/-- **Moving-interval Reynolds transport formula** on $[\tilde{x}_L(t), \tilde{x}_R(t)]$:
for any $C^1$ function $w(x, t)$ and linear characteristic edges
$\tilde{x}_{L,R}(t) = x_{L0, R0} + (t - t^{n+1})\nu_{L,R}$,
$$\frac{d}{dt}\int_{\tilde{x}_L(t)}^{\tilde{x}_R(t)} w(x, t)\,dx =
\int_{\tilde{x}_L(t)}^{\tilde{x}_R(t)} w_t(x, t)\,dx +
\nu_R w(\tilde{x}_R(t), t) - \nu_L w(\tilde{x}_L(t), t).$$ -/
theorem intervalIntegral_deriv_dynamic {xL0 xR0 nuL nuR tNext : ℝ}
    {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 1 (Function.uncurry w)) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in dynamicEdge xL0 tNext nuL τ..dynamicEdge xR0 tNext nuR τ, w x τ)
      ((∫ x in dynamicEdge xL0 tNext nuL t..dynamicEdge xR0 tNext nuR t, deriv (w x) t) +
        (nuR * w (dynamicEdge xR0 tNext nuR t) t - nuL * w (dynamicEdge xL0 tNext nuL t) t))
      t := by
  let xL : ℝ → ℝ := dynamicEdge xL0 tNext nuL
  let xR : ℝ → ℝ := dynamicEdge xR0 tNext nuR
  let d : ℝ → ℝ := fun τ ↦ xR τ - xL τ
  let xMap : ℝ → ℝ → ℝ := fun τ s ↦ xL τ + d τ * s
  let F : ℝ → ℝ → ℝ := fun τ s ↦ w (xMap τ s) τ
  have hg_diff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (Function.uncurry w) p := fun p ↦
    (hw.contDiffAt (x := p)).differentiableAt one_ne_zero
  have hxL_cd : ContDiff ℝ 1 xL := by
    change ContDiff ℝ 1 (fun τ ↦ xL0 + (τ - tNext) * nuL)
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const)
  have hxR_cd : ContDiff ℝ 1 xR := by
    change ContDiff ℝ 1 (fun τ ↦ xR0 + (τ - tNext) * nuR)
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const)
  have hd_cd : ContDiff ℝ 1 d := hxR_cd.sub hxL_cd
  have hxMap_cd : ContDiff ℝ 1 (Function.uncurry xMap) := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ xL p.1) := hxL_cd.comp contDiff_fst
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ d p.1 * p.2) :=
      (hd_cd.comp contDiff_fst).mul contDiff_snd
    exact h1.add h2
  have hF_cd : ContDiff ℝ 1 F.uncurry :=
    hw.comp (hxMap_cd.prodMk contDiff_fst)
  have hF_int_deriv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := F) (x₀ := t) Filter.univ_mem (a := (0 : ℝ)) (b := 1) hF_cd.contDiffOn
  have hfderiv_s_eq : (fun s ↦ fderiv ℝ (fun τ ↦ F τ s) t) =
      fun s ↦ (fderiv ℝ F.uncurry (t, s)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) := by
    funext s
    have h1 : HasFDerivAt (fun τ ↦ (τ, s))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const s t)
    have h2 := (hF_cd.contDiffAt (x := (t, s))).differentiableAt one_ne_zero
    have hcomp := h2.hasFDerivAt.comp t h1
    exact hcomp.fderiv
  have hfderiv_s_cont : Continuous fun s ↦ fderiv ℝ (fun τ ↦ F τ s) t := by
    rw [hfderiv_s_eq]
    exact ((hF_cd.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hI_deriv : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..1, F τ s)
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun τ ↦ F τ s) t 1) t := by
    have hev : (∫ s in (0 : ℝ)..1, fderiv ℝ (fun τ ↦ F τ s) t) 1 =
        ∫ s in (0 : ℝ)..1, fderiv ℝ (fun τ ↦ F τ s) t 1 :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
        (μ := volume) (hfderiv_s_cont.intervalIntegrable 0 1)).symm
    rw [← hev]
    exact hF_int_deriv.hasDerivAt
  have hG_eq : (fun τ ↦ ∫ x in xL τ..xR τ, w x τ) =
      d * fun τ ↦ ∫ s in (0 : ℝ)..1, F τ s := by
    ext τ
    change (∫ x in xL τ..xR τ, w x τ) = d τ • ∫ s in (0 : ℝ)..1, w (xL τ + d τ * s) τ
    rw [intervalIntegral.smul_integral_comp_add_mul (fun x ↦ w x τ) (d τ) (xL τ)]
    simp [d]
  have hd_deriv : HasDerivAt d (nuR - nuL) t :=
    hasDerivAt_dynamicEdge_sub xL0 xR0 tNext nuL nuR t
  have hprod := hd_deriv.mul hI_deriv
  rw [← hG_eq] at hprod
  have hfderiv_F : ∀ s : ℝ, fderiv ℝ (fun τ ↦ F τ s) t 1 =
      (nuL + (nuR - nuL) * s) * fderiv ℝ (Function.uncurry w) (xMap t s, t) (1, 0) +
        deriv (w (xMap t s)) t := fun s ↦ by
    have hx_d : HasDerivAt (fun τ ↦ xMap τ s) (nuL + (nuR - nuL) * s) t :=
      (hasDerivAt_dynamicEdge xL0 tNext nuL t).add (hd_deriv.mul_const s)
    have hp_d : HasDerivAt (fun τ ↦ (xMap τ s, τ)) (nuL + (nuR - nuL) * s, 1) t :=
      hx_d.prodMk (hasDerivAt_id t)
    have hcomp : HasDerivAt (fun τ ↦ F τ s)
        (fderiv ℝ (Function.uncurry w) (xMap t s, t) (nuL + (nuR - nuL) * s, 1)) t :=
      ((hg_diff (xMap t s, t)).hasFDerivAt).comp_hasDerivAt (f := fun τ ↦ (xMap τ s, τ)) t hp_d
    have hdt : HasDerivAt (w (xMap t s))
        (fderiv ℝ (Function.uncurry w) (xMap t s, t) (0, 1)) t := by
      have hp0 : HasDerivAt (fun τ ↦ (xMap t s, τ)) (0, 1) t :=
        (hasDerivAt_const t (xMap t s)).prodMk (hasDerivAt_id t)
      exact ((hg_diff (xMap t s, t)).hasFDerivAt).comp_hasDerivAt
        (f := fun τ ↦ (xMap t s, τ)) t hp0
    have hlin : fderiv ℝ (Function.uncurry w) (xMap t s, t) (nuL + (nuR - nuL) * s, 1) =
        (nuL + (nuR - nuL) * s) * fderiv ℝ (Function.uncurry w) (xMap t s, t) (1, 0) +
          fderiv ℝ (Function.uncurry w) (xMap t s, t) (0, 1) := by
      have hvec : (nuL + (nuR - nuL) * s, (1 : ℝ)) =
          (nuL + (nuR - nuL) * s) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, smul_eq_mul]
    change deriv (fun τ ↦ F τ s) t = _
    rw [hcomp.deriv, hlin, hdt.deriv]
  have hfderiv_cont : Continuous (fderiv ℝ (Function.uncurry w)) :=
    hw.continuous_fderiv one_ne_zero
  have hxMap_t_cont : Continuous (xMap t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hwx_cont : Continuous fun s : ℝ ↦ fderiv ℝ (Function.uncurry w) (xMap t s, t) (1, 0) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hfderiv_cont.comp (hxMap_t_cont.prodMk continuous_const))
  have hwt_cont : Continuous fun s : ℝ ↦ deriv (w (xMap t s)) t := by
    have heq : (fun s : ℝ ↦ deriv (w (xMap t s)) t) =
        fun s ↦ fderiv ℝ (Function.uncurry w) (xMap t s, t) (0, 1) := funext fun s ↦ by
      have hp0 : HasDerivAt (fun τ ↦ (xMap t s, τ)) (0, 1) t :=
        (hasDerivAt_const t (xMap t s)).prodMk (hasDerivAt_id t)
      have hdt := ((hg_diff (xMap t s, t)).hasFDerivAt).comp_hasDerivAt
        (f := fun τ ↦ (xMap t s, τ)) t hp0
      exact hdt.deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      (hfderiv_cont.comp (hxMap_t_cont.prodMk continuous_const))
  have hvw_cont : Continuous fun s : ℝ ↦
      (nuL + (nuR - nuL) * s) * fderiv ℝ (Function.uncurry w) (xMap t s, t) (1, 0) :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul hwx_cont
  have hF_cont : Continuous fun s : ℝ ↦ F t s := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ w p.1 p.2) := hw.continuous
    exact hc.comp (hxMap_t_cont.prodMk continuous_const)
  have hderiv_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ (nuL + (nuR - nuL) * r) * F t r)
        ((nuR - nuL) * F t s +
          d t * ((nuL + (nuR - nuL) * s) *
            fderiv ℝ (Function.uncurry w) (xMap t s, t) (1, 0))) s := fun s _ ↦ by
    have hv : HasDerivAt (fun r ↦ nuL + (nuR - nuL) * r) (nuR - nuL) s :=
      (hasDerivAt_const_mul (nuR - nuL)).const_add nuL
    have hx_s : HasDerivAt (fun r ↦ xMap t r) (d t) s :=
      (hasDerivAt_const_mul (d t)).const_add (xL t)
    have hF_s : HasDerivAt (fun r ↦ F t r)
        (d t * fderiv ℝ (Function.uncurry w) (xMap t s, t) (1, 0)) s := by
      have hp : HasDerivAt (fun r ↦ (xMap t r, t)) (d t, 0) s :=
        hx_s.prodMk (hasDerivAt_const s t)
      have hcomp := ((hg_diff (xMap t s, t)).hasFDerivAt).comp_hasDerivAt
        (f := fun r ↦ (xMap t r, t)) s hp
      have hvec : (d t, (0 : ℝ)) = d t • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [hvec, map_smul, smul_eq_mul] at hcomp
      exact hcomp
    convert (hv.mul hF_s) using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s
    (((hF_cont.intervalIntegrable 0 1).const_mul (nuR - nuL)).add
      ((hvw_cont.intervalIntegrable 0 1).const_mul (d t)))
  have hsplit : (∫ s in (0 : ℝ)..1, fderiv ℝ (fun τ ↦ F τ s) t 1) =
      (∫ s in (0 : ℝ)..1,
          (nuL + (nuR - nuL) * s) * fderiv ℝ (Function.uncurry w) (xMap t s, t) (1, 0)) +
        ∫ s in (0 : ℝ)..1, deriv (w (xMap t s)) t := by
    simp_rw [hfderiv_F]
    exact intervalIntegral.integral_add (hvw_cont.intervalIntegrable 0 1)
      (hwt_cont.intervalIntegrable 0 1)
  have hlin_int :
      (nuR - nuL) * (∫ s in (0 : ℝ)..1, F t s) +
        d t * (∫ s in (0 : ℝ)..1,
          (nuL + (nuR - nuL) * s) * fderiv ℝ (Function.uncurry w) (xMap t s, t) (1, 0)) =
      nuR * w (xR t) t - nuL * w (xL t) t := by
    have hint_add := intervalIntegral.integral_add
      ((hF_cont.intervalIntegrable (μ := volume) 0 1).const_mul (nuR - nuL))
      ((hvw_cont.intervalIntegrable (μ := volume) 0 1).const_mul (d t))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_add
    rw [← hint_add, hftc]
    simp [F, xMap, d]
  have htime_int : d t * (∫ s in (0 : ℝ)..1, deriv (w (xMap t s)) t) =
      ∫ x in xL t..xR t, deriv (w x) t := by
    change d t • (∫ s in (0 : ℝ)..1, deriv (w (xL t + d t * s)) t) = _
    rw [intervalIntegral.smul_integral_comp_add_mul (fun x ↦ deriv (w x) t) (d t) (xL t)]
    simp [d]
  refine hprod.congr_deriv ?_
  rw [hsplit]
  linear_combination hlin_int + htime_int

/-- **Pointwise Reynolds-transport integrand identity** deriving `\eqref{eq: system_f1}`–
`\eqref{eq:leftsystem_f1}` from `\eqref{eqn: equation1}` and `\eqref{eqn: equation2}`:
for any row vector `p(x) ∈ ℝ²`, spatial derivative `p_x(x) ∈ ℝ²`, state `U, U_t, AU, AU_x, F`,
test function `ψ, ψ_t, ψ_x`, and adjoint velocity `α`:
$$\partial_t(p \cdot U\,\psi) + \partial_x(p \cdot (AU)\,\psi) - p_x \cdot (AU)\,\psi -
p \cdot (AU - \alpha U)\,\psi_x = (p \cdot F)\,\psi.$$ -/
theorem wave_char_reynolds_integrand {p p_x U U_t AU AU_x F : Fin 2 → ℝ}
    {ψ ψ_t ψ_x α : ℝ}
    (hpde : (dotProduct p U_t + dotProduct p AU_x) * ψ = dotProduct p F * ψ)
    (hadj : dotProduct p U * (ψ_t + α * ψ_x) = 0) :
    ((dotProduct p U_t * ψ + dotProduct p U * ψ_t) +
      (dotProduct p_x AU * ψ + dotProduct p AU_x * ψ + dotProduct p AU * ψ_x)) -
      dotProduct p_x AU * ψ -
      dotProduct p (AU - α • U) * ψ_x = dotProduct p F * ψ := by
  have hdot : dotProduct p (AU - α • U) = dotProduct p AU - α * dotProduct p U := by
    simp [dotProduct, Fin.sum_univ_two]; ring
  rw [hdot]
  linear_combination hpde + hadj

/-- **Time-differential characteristic weak form `\eqref{eqn1 of v1}` /
`\eqref{eqn2 of v1:continuous}`**: for any $C^1$ fields `p, U`, entrywise $C^1$ matrix `A`,
continuous `F`, and smooth adjoint test function $\psi$ solving
`\eqref{new ELDG adjointsystem1}`, if $U$ satisfies the weak characteristic PDE
$p \cdot (U_t + (AU)_x) = p \cdot F$, then on dynamic interval $\tilde{I}_j^{(m)}(t)$,
$$\frac{d}{dt} \int_{\tilde{x}_L(t)}^{\tilde{x}_R(t)} (p(x) \cdot U(x, t))\,\psi(x, t)\,dx +
[f^{im}\psi]_{\tilde{x}_L(t)}^{\tilde{x}_R(t)} -
\int_{\tilde{x}_L(t)}^{\tilde{x}_R(t)} f^{im}\psi_x\,dx -
\int_{\tilde{x}_L(t)}^{\tilde{x}_R(t)} p_x \cdot (AU)\psi\,dx =
\int_{\tilde{x}_L(t)}^{\tilde{x}_R(t)} (p \cdot F)\psi\,dx,$$
where $f^{im} = p \cdot (AU - \alpha U)$ and $\alpha(\tilde{x}_{L,R}(t), t) = \nu_{L,R}$. -/
theorem wave_char_reynolds_weak_ode {xL0 xR0 nuL nuR tNext : ℝ}
    {p : ℝ → Fin 2 → ℝ} {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {U F : ℝ → ℝ → Fin 2 → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 1 p) (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (hU : ContDiff ℝ 1 (Function.uncurry U)) (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hF : Continuous (Function.uncurry F))
    (hpde : ∀ x t,
      (dotProduct (p x) (deriv (U x) t) +
        dotProduct (p x) (deriv (fun y ↦ (A y).mulVec (U y t)) x)) * ψ x t =
      dotProduct (p x) (F x t) * ψ x t)
    (hadj : ∀ x t,
      dotProduct (p x) (U x t) * (deriv (ψ x) t +
        adjointVelocity xL0 xR0 nuL nuR tNext x t * deriv (fun y ↦ ψ y t) x) = 0)
    {t : ℝ} (hdxt : dynamicEdge xR0 tNext nuR t - dynamicEdge xL0 tNext nuL t ≠ 0) :
    let xLt := dynamicEdge xL0 tNext nuL t
    let xRt := dynamicEdge xR0 tNext nuR t
    let α := fun y ↦ adjointVelocity xL0 xR0 nuL nuR tNext y t
    let flux := fun y ↦ dotProduct (p y) ((A y).mulVec (U y t) - α y • U y t)
    HasDerivAt
      (fun τ ↦ ∫ x in dynamicEdge xL0 tNext nuL τ..dynamicEdge xR0 tNext nuR τ,
        dotProduct (p x) (U x τ) * ψ x τ)
      ((∫ x in xLt..xRt, dotProduct (p x) (F x t) * ψ x t) -
        (flux xRt * ψ xRt t - flux xLt * ψ xLt t) +
        (∫ x in xLt..xRt, flux x * deriv (fun y ↦ ψ y t) x) +
        (∫ x in xLt..xRt, dotProduct (deriv p x) ((A x).mulVec (U x t)) * ψ x t))
      t := by
  intro xLt xRt α flux
  let w : ℝ → ℝ → ℝ := fun x τ ↦ dotProduct (p x) (U x τ) * ψ x τ
  have hp_cd : ∀ k : Fin 2, ContDiff ℝ 1 (fun x ↦ p x k) := contDiff_pi.mp hp
  have hU_cd : ∀ k : Fin 2, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ U q.1 q.2 k) := contDiff_pi.mp hU
  have hw_cd : ContDiff ℝ 1 (Function.uncurry w) := by
    have heq : Function.uncurry w = fun q : ℝ × ℝ ↦
        (p q.1 0 * U q.1 q.2 0 + p q.1 1 * U q.1 q.2 1) * ψ q.1 q.2 := by
      funext ⟨x, τ⟩; simp only [w, Function.uncurry_apply_pair, dotProduct, Fin.sum_univ_two]
    rw [heq]
    have hp0 := (hp_cd 0).comp (contDiff_fst (E := ℝ) (F := ℝ))
    have hp1 := (hp_cd 1).comp (contDiff_fst (E := ℝ) (F := ℝ))
    exact ((hp0.mul (hU_cd 0)).add (hp1.mul (hU_cd 1))).mul hψ
  have hw_deriv_t : ∀ x : ℝ,
      deriv (w x) t = dotProduct (p x) (deriv (U x) t) * ψ x t +
        dotProduct (p x) (U x t) * deriv (ψ x) t := fun x ↦ by
    have hUk : ∀ k : Fin 2, HasDerivAt (fun τ ↦ U x τ k) (deriv (U x) t k) t := fun k ↦ by
      have hdiff : DifferentiableAt ℝ (fun τ ↦ U x τ) t :=
        ((hU.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).differentiableAt one_ne_zero
      have hd := hdiff.hasDerivAt
      rw [hasDerivAt_pi] at hd
      exact hd k
    have hdot_t : HasDerivAt (fun τ ↦ dotProduct (p x) (U x τ))
        (dotProduct (p x) (deriv (U x) t)) t := by
      have h1 : HasDerivAt (fun τ ↦ p x 0 * U x τ 0 + p x 1 * U x τ 1)
          (p x 0 * deriv (U x) t 0 + p x 1 * deriv (U x) t 1) t :=
        ((hUk 0).const_mul (p x 0)).add ((hUk 1).const_mul (p x 1))
      simpa [dotProduct, Fin.sum_univ_two] using h1
    have hψ_t : HasDerivAt (ψ x) (deriv (ψ x) t) t :=
      (((hψ.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).differentiableAt
        one_ne_zero).hasDerivAt
    exact (hdot_t.mul hψ_t).deriv
  have hreynolds := intervalIntegral_deriv_dynamic (xL0 := xL0) (xR0 := xR0)
    (nuL := nuL) (nuR := nuR) (tNext := tNext) hw_cd t
  let g : ℝ → ℝ := fun x ↦ dotProduct (p x) ((A x).mulVec (U x t)) * ψ x t
  let g' : ℝ → ℝ := fun x ↦
    dotProduct (deriv p x) ((A x).mulVec (U x t)) * ψ x t +
      dotProduct (p x) (deriv (fun y ↦ (A y).mulVec (U y t)) x) * ψ x t +
      dotProduct (p x) ((A x).mulVec (U x t)) * deriv (fun y ↦ ψ y t) x
  have hAU_cd : ContDiff ℝ 1 (fun y ↦ (A y).mulVec (U y t)) := by
    rw [contDiff_pi]
    intro r
    have hUt : ∀ k : Fin 2, ContDiff ℝ 1 (fun y ↦ U y t k) := fun k ↦
      (hU_cd k).comp (contDiff_id.prodMk contDiff_const)
    have heq : (fun y ↦ (A y).mulVec (U y t) r) =
        fun y ↦ A y r 0 * U y t 0 + A y r 1 * U y t 1 := by
      ext y; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact ((hA r 0).mul (hUt 0)).add ((hA r 1).mul (hUt 1))
  have hg_deriv : ∀ x ∈ Set.uIcc xLt xRt, HasDerivAt g (g' x) x := fun x _ ↦ by
    have hp_d : HasDerivAt p (deriv p x) x :=
      (hp.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
    have hpk : ∀ k : Fin 2, HasDerivAt (fun y ↦ p y k) (deriv p x k) x := fun k ↦ by
      have hd := hp_d
      rw [hasDerivAt_pi] at hd
      exact hd k
    have hAU_d : HasDerivAt (fun y ↦ (A y).mulVec (U y t))
        (deriv (fun y ↦ (A y).mulVec (U y t)) x) x :=
      (hAU_cd.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
    have hAUk : ∀ r : Fin 2, HasDerivAt (fun y ↦ (A y).mulVec (U y t) r)
        (deriv (fun y ↦ (A y).mulVec (U y t)) x r) x := fun r ↦ by
      have hd := hAU_d
      rw [hasDerivAt_pi] at hd
      exact hd r
    have hdot_d : HasDerivAt (fun y ↦ dotProduct (p y) ((A y).mulVec (U y t)))
        (dotProduct (deriv p x) ((A x).mulVec (U x t)) +
          dotProduct (p x) (deriv (fun y ↦ (A y).mulVec (U y t)) x)) x := by
      have h0 := (hpk 0).mul (hAUk 0)
      have h1 := (hpk 1).mul (hAUk 1)
      convert h0.add h1 using 1
      · ext y; simp [dotProduct, Fin.sum_univ_two]
      · simp [dotProduct, Fin.sum_univ_two]; ring
    have hψ_x : HasDerivAt (fun y ↦ ψ y t) (deriv (fun y ↦ ψ y t) x) x :=
      (((hψ.comp (contDiff_id.prodMk contDiff_const)).contDiffAt).differentiableAt
        one_ne_zero).hasDerivAt
    convert hdot_d.mul hψ_x using 1
    ring
  have hg'_cont : Continuous g' := by
    have hp_d_cont : Continuous (deriv p) := hp.continuous_deriv le_rfl
    have hAU_d_cont : Continuous (deriv fun y ↦ (A y).mulVec (U y t)) :=
      hAU_cd.continuous_deriv le_rfl
    have hψt : ContDiff ℝ 1 (fun y ↦ ψ y t) := hψ.comp (contDiff_id.prodMk contDiff_const)
    have hψ_x_cont : Continuous (deriv fun y ↦ ψ y t) := hψt.continuous_deriv le_rfl
    have hAU_cont : Continuous (fun y ↦ (A y).mulVec (U y t)) := hAU_cd.continuous
    have hp_cont : Continuous p := hp.continuous
    have hψ_cont : Continuous (fun y ↦ ψ y t) := hψt.continuous
    have hdot1 : Continuous (fun x ↦ dotProduct (deriv p x) ((A x).mulVec (U x t))) :=
      (hp_d_cont.dotProduct hAU_cont)
    have hdot2 : Continuous (fun x ↦
        dotProduct (p x) (deriv (fun y ↦ (A y).mulVec (U y t)) x)) :=
      (hp_cont.dotProduct hAU_d_cont)
    have hdot3 : Continuous (fun x ↦ dotProduct (p x) ((A x).mulVec (U x t))) :=
      (hp_cont.dotProduct hAU_cont)
    exact ((hdot1.mul hψ_cont).add (hdot2.mul hψ_cont)).add (hdot3.mul hψ_x_cont)
  have hftc_g :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable _ _)
  have hα_L : α xLt = nuL := adjointVelocity_left hdxt
  have hα_R : α xRt = nuR := adjointVelocity_right hdxt
  have hbd_eq : nuR * w xRt t - nuL * w xLt t =
      -(flux xRt * ψ xRt t - flux xLt * ψ xLt t) + (g xRt - g xLt) := by
    have hR : flux xRt * ψ xRt t = g xRt - nuR * w xRt t := by
      simp only [flux, g, w, hα_R, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hL : flux xLt * ψ xLt t = g xLt - nuL * w xLt t := by
      simp only [flux, g, w, hα_L, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    linarith
  have hF_int : IntervalIntegrable (fun x ↦ dotProduct (p x) (F x t) * ψ x t) volume xLt xRt := by
    have hp_cont : Continuous p := hp.continuous
    have hFt_cont : Continuous (fun x ↦ F x t) := hF.comp (continuous_id.prodMk continuous_const)
    have hψt_cont : Continuous (fun x ↦ ψ x t) :=
      (hψ.comp (contDiff_id.prodMk contDiff_const)).continuous
    exact ((hp_cont.dotProduct hFt_cont).mul hψt_cont).intervalIntegrable _ _
  have hwt_int : IntervalIntegrable (fun x ↦ deriv (w x) t) volume xLt xRt := by
    have heq : (fun x ↦ deriv (w x) t) =
        fun x ↦ fderiv ℝ (Function.uncurry w) (x, t) (0, 1) := funext fun x ↦ by
      have hp0 : HasDerivAt (fun τ ↦ (x, τ)) (0, 1) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      have hd := ((hw_cd.contDiffAt (x := (x, t))).differentiableAt one_ne_zero).hasFDerivAt
      exact (hd.comp_hasDerivAt t hp0).deriv
    rw [heq]
    have hcont : Continuous (fun x ↦ fderiv ℝ (Function.uncurry w) (x, t) (0, 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
        ((hw_cd.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const))
    exact hcont.intervalIntegrable _ _
  have hflux_int : IntervalIntegrable (fun x ↦ flux x * deriv (fun y ↦ ψ y t) x)
      volume xLt xRt := by
    have hα_cont : Continuous α := by
      have hc : (fun y ↦ (-nuL) * ((y - xRt) / (xRt - xLt)) + nuR * ((y - xLt) / (xRt - xLt))) =
          α := rfl
      rw [← hc]
      exact (continuous_const.mul ((continuous_id.sub continuous_const).div_const _)).add
        (continuous_const.mul ((continuous_id.sub continuous_const).div_const _))
    have hUt : ContDiff ℝ 1 (fun y ↦ U y t) := hU.comp (contDiff_id.prodMk contDiff_const)
    have hflux_cont : Continuous flux :=
      hp.continuous.dotProduct (hAU_cd.continuous.sub (hα_cont.smul hUt.continuous))
    have hψ_x_cont : Continuous (deriv fun y ↦ ψ y t) :=
      (hψ.comp (contDiff_id.prodMk contDiff_const)).continuous_deriv le_rfl
    exact (hflux_cont.mul hψ_x_cont).intervalIntegrable _ _
  have hpx_int : IntervalIntegrable
      (fun x ↦ dotProduct (deriv p x) ((A x).mulVec (U x t)) * ψ x t) volume xLt xRt := by
    have hψ_cont : Continuous (fun y ↦ ψ y t) :=
      (hψ.comp (contDiff_id.prodMk contDiff_const)).continuous
    exact (((hp.continuous_deriv le_rfl).dotProduct hAU_cd.continuous).mul
      hψ_cont).intervalIntegrable _ _
  have hint_pt : ∀ x : ℝ,
      deriv (w x) t + g' x - dotProduct (deriv p x) ((A x).mulVec (U x t)) * ψ x t -
        flux x * deriv (fun y ↦ ψ y t) x = dotProduct (p x) (F x t) * ψ x t := fun x ↦ by
    rw [hw_deriv_t x]
    exact wave_char_reynolds_integrand (hpde x t) (hadj x t)
  have hint_eq : (∫ x in xLt..xRt, deriv (w x) t) + (∫ x in xLt..xRt, g' x) -
      (∫ x in xLt..xRt, dotProduct (deriv p x) ((A x).mulVec (U x t)) * ψ x t) -
      (∫ x in xLt..xRt, flux x * deriv (fun y ↦ ψ y t) x) =
      ∫ x in xLt..xRt, dotProduct (p x) (F x t) * ψ x t := by
    rw [← intervalIntegral.integral_add hwt_int (hg'_cont.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub (hwt_int.add (hg'_cont.intervalIntegrable _ _)) hpx_int,
      ← intervalIntegral.integral_sub
        ((hwt_int.add (hg'_cont.intervalIntegrable _ _)).sub hpx_int) hflux_int]
    exact intervalIntegral.integral_congr fun x _ ↦ hint_pt x
  refine hreynolds.congr_deriv ?_
  dsimp only [w]
  rw [hbd_eq, ← hftc_g]
  linarith

/-- **Continuous integral recovery `\eqref{eqn:integralu1continuous}`**: given a moving-domain
weak evolution identity over $[t_{\text{cur}}, t_{\text{next}}]$ for both characteristic families
$m = 0, 1$, summing them and applying `eigPickup_dotProduct_sum` recovers
$\int_{I_j} U_i(x, t_{\text{next}})\,\Psi(x)\,dx$ from the upstream states and space-time
RHS integrals. -/
theorem wave_continuous_integral_update {xL0 xR0 : ℝ} {tCur tNext : ℝ}
    {R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hinv : ∀ x, R x * L x = 1)
    {U : ℝ → ℝ → Fin 2 → ℝ} {Ψ : ℝ → ℝ} {i : Fin 2}
    {W : Fin 2 → ℝ → ℝ} {rhs : Fin 2 → ℝ → ℝ}
    (hW_end : ∀ m : Fin 2, W m tNext =
      ∫ x in xL0..xR0, dotProduct (eigPickupVec (R x) (L x) i m) (U x tNext) * Ψ x)
    (hW_int : ∀ m : Fin 2, ContinuousOn (rhs m) (Set.uIcc tCur tNext))
    (hW_ode : ∀ m : Fin 2, ∀ t ∈ Set.uIcc tCur tNext, HasDerivAt (W m) (rhs m t) t)
    (hU_int : ∀ m : Fin 2, IntervalIntegrable
      (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m) (U x tNext) * Ψ x) volume xL0 xR0) :
    (∫ x in xL0..xR0, U x tNext i * Ψ x) =
      W 0 tCur + (∫ t in tCur..tNext, rhs 0 t) +
      (W 1 tCur + ∫ t in tCur..tNext, rhs 1 t) := by
  have hsum_fun : (fun x ↦ U x tNext i * Ψ x) =
      fun x ↦ dotProduct (eigPickupVec (R x) (L x) i 0) (U x tNext) * Ψ x +
        dotProduct (eigPickupVec (R x) (L x) i 1) (U x tNext) * Ψ x := by
    ext x
    have hdot := eigPickup_dotProduct_sum (hinv x) i (U x tNext)
    rw [← hdot, add_mul]
  rw [hsum_fun, intervalIntegral.integral_add (hU_int 0) (hU_int 1)]
  have hftc : ∀ m : Fin 2, W m tNext - W m tCur = ∫ t in tCur..tNext, rhs m t := fun m ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hW_ode m t ht)
      ((hW_int m).intervalIntegrable)).symm
  have h0 := hftc 0
  have h1 := hftc 1
  rw [hW_end 0] at h0
  rw [hW_end 1] at h1
  linarith

end ContinuousWeakDerivation

/-! ### Semi-Discrete System ELDG Operators and Periodic Boundary Traces -/

section SemiDiscreteOperators

/-- Characteristic moving-mesh flux `f^{im}(x, t; U) = (r^p_{im} l_p^{(m)}) · (A U - α U)`
(`algorithm_Q.tex:884, 924–927`). -/
def waveCharFlux (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (alpha : ℝ → ℝ → ℝ)
    (i m : Fin 2) (U : ℝ → Fin 2 → ℝ) (x t : ℝ) : ℝ :=
  dotProduct (eigPickupVec (R x) (L x) i m) ((A x).mulVec (U x) - alpha x t • U x)

theorem waveCharFlux_def (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (alpha : ℝ → ℝ → ℝ)
    (i m : Fin 2) (U : ℝ → Fin 2 → ℝ) (x t : ℝ) :
    waveCharFlux R L A alpha i m U x t =
      dotProduct (eigPickupVec (R x) (L x) i m) ((A x).mulVec (U x) - alpha x t • U x) :=
  rfl

/-- Interface Lax–Friedrichs numerical flux
$\widehat{f^{im}_{j+1/2}}(U) = (r^p_{im}(x) l_p^{(m)}(x)) \cdot
\widehat{(A U - \nu U)}_{j+1/2}$ (`algorithm_Q.tex:923–928`). -/
noncomputable def waveInterfaceLFNumFlux (R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (A_minus A_plus : Matrix (Fin 2) (Fin 2) ℝ) (xFace nu alpha12 : ℝ)
    (i m : Fin 2) (U_minus U_plus : Fin 2 → ℝ) : ℝ :=
  dotProduct (eigPickupVec (R xFace) (L xFace) i m)
    (nmcLFNumFlux A_plus A_minus nu alpha12 U_minus U_plus)

theorem waveInterfaceLFNumFlux_def (R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (A_minus A_plus : Matrix (Fin 2) (Fin 2) ℝ) (xFace nu alpha12 : ℝ)
    (i m : Fin 2) (U_minus U_plus : Fin 2 → ℝ) :
    waveInterfaceLFNumFlux R L A_minus A_plus xFace nu alpha12 i m U_minus U_plus =
      dotProduct (eigPickupVec (R xFace) (L xFace) i m)
        (nmcLFNumFlux A_plus A_minus nu alpha12 U_minus U_plus) :=
  rfl

/-- Left trace $v^-_{q-1/2}$ of a broken DG function `v ∈ dgSpace k mesh` at interface
`q : Fin (N + 1)` under periodic boundary identification. -/
noncomputable def periodicTraceMinus {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (v : dgSpace k mesh) (q : Fin (N + 1)) : ℝ :=
  if hq : q.val = 0 then
    (cellPoly mesh k ⟨N - 1, Nat.sub_lt mesh.pos Nat.one_pos⟩ v).1
      (mesh.rightEdge ⟨N - 1, Nat.sub_lt mesh.pos Nat.one_pos⟩)
  else
    (cellPoly mesh k ⟨q.val - 1, by omega⟩ v).1 (mesh.rightEdge ⟨q.val - 1, by omega⟩)

/-- Right trace $v^+_{q-1/2}$ of a broken DG function `v ∈ dgSpace k mesh` at interface
`q : Fin (N + 1)` under periodic boundary identification. -/
noncomputable def periodicTracePlus {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (v : dgSpace k mesh) (q : Fin (N + 1)) : ℝ :=
  if hq : q.val < N then
    (cellPoly mesh k ⟨q.val, hq⟩ v).1 (mesh.leftEdge ⟨q.val, hq⟩)
  else
    (cellPoly mesh k ⟨0, mesh.pos⟩ v).1 (mesh.leftEdge ⟨0, mesh.pos⟩)

theorem periodicTraceMinus_zero_eq_last {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (v : dgSpace k mesh) :
    periodicTraceMinus mesh k v ⟨0, Nat.succ_pos N⟩ =
      periodicTraceMinus mesh k v ⟨N, Nat.lt_succ_self N⟩ := by
  have hN : (N : ℕ) ≠ 0 := mesh.pos.ne'
  simp [periodicTraceMinus, hN]

theorem periodicTracePlus_zero_eq_last {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (v : dgSpace k mesh) :
    periodicTracePlus mesh k v ⟨0, Nat.succ_pos N⟩ =
      periodicTracePlus mesh k v ⟨N, Nat.lt_succ_self N⟩ := by
  simp [periodicTracePlus, mesh.pos]

/-- Periodically extended vector function $U_{\text{per}} : \mathbb{R} \to \mathbb{R}^2$ associated
with a broken DG vector `U : Fin 2 → dgSpace k mesh`. -/
noncomputable def periodicWaveVec {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (U : Fin 2 → dgSpace k mesh) (x : ℝ) : Fin 2 → ℝ :=
  fun c ↦ periodicExtend mesh.leftEnd mesh.domainLength (U c).1 x

theorem periodicWaveVec_periodic {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (U : Fin 2 → dgSpace k mesh) (c : Fin 2) :
    Function.Periodic (fun x ↦ periodicWaveVec mesh k U x c) mesh.domainLength :=
  periodicExtend_periodic mesh.leftEnd mesh.domainLength (U c).1

theorem intervalIntegrable_periodicWaveVec {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (U : Fin 2 → dgSpace k mesh) (c : Fin 2) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ periodicWaveVec mesh k U x c) volume a b :=
  intervalIntegrable_periodicExtend_dgSpace mesh k (U c) a b

/-- Interface Lax–Friedrichs numerical flux evaluated across periodic DG cell traces on `mesh`. -/
noncomputable def periodicWaveLFNumFlux {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (nu alpha12 : Fin (N + 1) → ℝ)
    (i m : Fin 2) (U : Fin 2 → dgSpace k mesh) (q : Fin (N + 1)) : ℝ :=
  let xFace := mesh.nodes q
  waveInterfaceLFNumFlux R L (A xFace) (A xFace) xFace (nu q) (alpha12 q) i m
    (fun c ↦ periodicTraceMinus mesh k (U c) q)
    (fun c ↦ periodicTracePlus mesh k (U c) q)

/-- Under periodic coefficients `(R, L, A)`, periodic edge slopes `nu`, and periodic wave-speed
bounds `alpha12`, `periodicWaveLFNumFlux` automatically satisfies periodic boundary identification
at interfaces `0` and `N`. -/
theorem periodicWaveLFNumFlux_zero_eq_last {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    {R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR_per : Function.Periodic R mesh.domainLength)
    (hL_per : Function.Periodic L mesh.domainLength)
    (hA_per : Function.Periodic A mesh.domainLength)
    {nu alpha12 : Fin (N + 1) → ℝ}
    (hnu_per : nu ⟨0, Nat.succ_pos N⟩ = nu ⟨N, Nat.lt_succ_self N⟩)
    (ha_per : alpha12 ⟨0, Nat.succ_pos N⟩ = alpha12 ⟨N, Nat.lt_succ_self N⟩)
    (i m : Fin 2) (U : Fin 2 → dgSpace k mesh) :
    periodicWaveLFNumFlux mesh k R L A nu alpha12 i m U ⟨0, Nat.succ_pos N⟩ =
      periodicWaveLFNumFlux mesh k R L A nu alpha12 i m U ⟨N, Nat.lt_succ_self N⟩ := by
  have hlast_eq : mesh.nodes ⟨N, Nat.lt_succ_self N⟩ =
      mesh.nodes ⟨0, Nat.succ_pos N⟩ + mesh.domainLength := by
    change mesh.rightEnd = mesh.leftEnd + (mesh.rightEnd - mesh.leftEnd)
    ring
  have hR_bd : R (mesh.nodes ⟨N, Nat.lt_succ_self N⟩) = R (mesh.nodes ⟨0, Nat.succ_pos N⟩) := by
    rw [hlast_eq, hR_per]
  have hL_bd : L (mesh.nodes ⟨N, Nat.lt_succ_self N⟩) = L (mesh.nodes ⟨0, Nat.succ_pos N⟩) := by
    rw [hlast_eq, hL_per]
  have hA_bd : A (mesh.nodes ⟨N, Nat.lt_succ_self N⟩) = A (mesh.nodes ⟨0, Nat.succ_pos N⟩) := by
    rw [hlast_eq, hA_per]
  have hm : (fun c ↦ periodicTraceMinus mesh k (U c) ⟨0, Nat.succ_pos N⟩) =
      fun c ↦ periodicTraceMinus mesh k (U c) ⟨N, Nat.lt_succ_self N⟩ :=
    funext fun c ↦ periodicTraceMinus_zero_eq_last mesh k (U c)
  have hp : (fun c ↦ periodicTracePlus mesh k (U c) ⟨0, Nat.succ_pos N⟩) =
      fun c ↦ periodicTracePlus mesh k (U c) ⟨N, Nat.lt_succ_self N⟩ :=
    funext fun c ↦ periodicTracePlus_zero_eq_last mesh k (U c)
  simp only [periodicWaveLFNumFlux, waveInterfaceLFNumFlux_def]
  rw [hR_bd, hL_bd, hA_bd, hnu_per, ha_per, hm, hp]

/-- Semi-discrete ELDG right-hand side operator $L_{im}(U_{\text{dyn}}, U_{\text{bg}}, t,
\tilde{I}_j^{(m)}(t))$ (`algorithm_Q.tex:915–920, 1172–1179`), taking dynamic cell solution
`U_dyn` in the flux terms and background solution `U_bg` in the $(r^p_{im} l_p^{(m)})_x A U$
volume term. -/
noncomputable def waveELDGRHS (xL xR nuL nuR tNext t : ℝ)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ → ℝ → Fin 2 → ℝ) (i m : Fin 2)
    (U_dyn U_bg : ℝ → Fin 2 → ℝ) (fHat_L fHat_R : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  let xLt := dynamicEdge xL tNext nuL t
  let xRt := dynamicEdge xR tNext nuR t
  let ψ := adjointPullback xL xR nuL nuR tNext Ψ
  let α : ℝ → ℝ → ℝ := fun y τ ↦ adjointVelocity xL xR nuL nuR tNext y τ
  (-fHat_R) * ψ xRt t + fHat_L * ψ xLt t +
    (∫ x in xLt..xRt, waveCharFlux R L A α i m U_dyn x t * deriv (fun y ↦ ψ y t) x) +
    (∫ x in xLt..xRt,
      dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x)
        ((A x).mulVec (U_bg x)) * ψ x t) +
    (∫ x in xLt..xRt, dotProduct (eigPickupVec (R x) (L x) i m) (F x t) * ψ x t)

/-- Evaluation of `waveELDGRHS` on constant test function $\Psi \equiv 1$: all $\psi_x$ terms
vanish, leaving only the flux difference, $(r^p_{im} l_p^{(m)})_x A U_{\text{bg}}$ volume term,
and source term. -/
theorem waveELDGRHS_const_one (xL xR nuL nuR tNext t : ℝ)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ → ℝ → Fin 2 → ℝ) (i m : Fin 2)
    (U_dyn U_bg : ℝ → Fin 2 → ℝ) (fHat_L fHat_R : ℝ) :
    waveELDGRHS xL xR nuL nuR tNext t R L A F i m U_dyn U_bg fHat_L fHat_R (fun _ ↦ 1) =
      -(fHat_R - fHat_L) +
        (∫ x in dynamicEdge xL tNext nuL t..dynamicEdge xR tNext nuR t,
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x)
            ((A x).mulVec (U_bg x))) +
        (∫ x in dynamicEdge xL tNext nuL t..dynamicEdge xR tNext nuR t,
          dotProduct (eigPickupVec (R x) (L x) i m) (F x t)) := by
  dsimp only [waveELDGRHS]
  simp_rw [deriv_adjointPullback_const]
  simp only [adjointPullback_const, mul_zero, intervalIntegral.integral_zero, add_zero, mul_one]
  ring

end SemiDiscreteOperators

/-! ### Butcher Tableaus and Fully Discrete RK-ELDG Time Stepping -/

section FullyDiscreteRK

/-- **SSPRK2 Butcher tableau** (Table `\ref{Table:SSPRK2ButcherTable}`, `A = [[0,0],[1,0]]`,
`b = (1/2, 1/2)`, `c = (0, 1)`), instantiated directly by canonical `heunTableau`. -/
noncomputable abbrev ssprk2Tableau : ButcherTableau 2 :=
  heunTableau

theorem ssprk2Tableau_isNodeConsistent : ssprk2Tableau.IsNodeConsistent :=
  heunTableau_isNodeConsistent

theorem ssprk2Tableau_isExplicit : ssprk2Tableau.IsExplicit :=
  heunTableau_isExplicit

theorem ssprk2Tableau_isOrderOne : ssprk2Tableau.IsOrderOne :=
  heunTableau_isOrderOne

theorem ssprk2Tableau_isOrderTwo : ssprk2Tableau.IsOrderTwo :=
  heunTableau_isOrderTwo

/-- **RK2 midpoint Butcher tableau** (Table `\ref{Table:RK2ButcherTable}`, `A = [[0,0],[1/2,0]]`,
`b = (0, 1)`, `c = (0, 1/2)`). -/
noncomputable def rk2MidpointTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 / 2 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1
  nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2

@[simp]
lemma rk2MidpointTableau_matrix_of_le {i j : Fin 2} (hij : i ≤ j) :
    rk2MidpointTableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [rk2MidpointTableau]

@[simp]
lemma rk2MidpointTableau_matrix_one_zero : rk2MidpointTableau.matrix 1 0 = 1 / 2 := rfl

@[simp]
lemma rk2MidpointTableau_weights_zero : rk2MidpointTableau.weights 0 = 0 := rfl

@[simp]
lemma rk2MidpointTableau_weights_one : rk2MidpointTableau.weights 1 = 1 := rfl

@[simp]
lemma rk2MidpointTableau_nodes_zero : rk2MidpointTableau.nodes 0 = 0 := rfl

@[simp]
lemma rk2MidpointTableau_nodes_one : rk2MidpointTableau.nodes 1 = 1 / 2 := rfl

theorem rk2MidpointTableau_isNodeConsistent : rk2MidpointTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp

theorem rk2MidpointTableau_isExplicit : rk2MidpointTableau.IsExplicit :=
  fun _ _ hij ↦ rk2MidpointTableau_matrix_of_le hij

theorem rk2MidpointTableau_isOrderOne : rk2MidpointTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]
  norm_num

theorem rk2MidpointTableau_isOrderTwo : rk2MidpointTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]
  norm_num [Fin.sum_univ_two]

/-- Componentwise $L^2$ projection of periodic DG solution `U : Fin 2 → dgSpace k m` onto a target
mesh `tildeM : Mesh1D N` (Step 1 of `algorithm_Q.tex:1147`). -/
noncomputable def projectWaveToMesh {N : ℕ} (m tildeM : Mesh1D N) (k : ℕ)
    (U : Fin 2 → dgSpace k m) : Fin 2 → dgSpace k tildeM :=
  fun c ↦ l2Proj tildeM k (periodicExtend m.leftEnd m.domainLength (U c).1)
    fun _ ↦ intervalIntegrable_periodicExtend_dgSpace m k (U c) _ _

theorem intervalIntegral_projectWaveToMesh_const_one {N : ℕ} (m tildeM : Mesh1D N) (k : ℕ)
    (U : Fin 2 → dgSpace k m) (c : Fin 2) (j : Fin N) :
    (∫ x in tildeM.leftEdge j..tildeM.rightEdge j, (projectWaveToMesh m tildeM k U c).1 x) =
      ∫ x in tildeM.leftEdge j..tildeM.rightEdge j, periodicWaveVec m k U x c :=
  intervalIntegral_l2Proj_const_one tildeM k _ _ j

/-- Half-step non-crossing property for Step (2)(b3) (`algorithm_Q.tex:1247`): tracking $I_j$
backward from $t_{\text{mid}} = (t_{\text{cur}} + t_{\text{next}}) / 2$ to $t_{\text{cur}}$
is automatically non-crossing whenever $[t_{\text{cur}}, t_{\text{next}}]$ is non-crossing. -/
theorem isNonCrossingMesh_half {N : ℕ} {m : Mesh1D N} {nu : Fin (N + 1) → ℝ}
    {tCur tNext : ℝ} (ht : tCur ≤ tNext) (hnc : IsNonCrossingMesh m nu tCur tNext) :
    IsNonCrossingMesh m nu tCur ((tCur + tNext) / 2) := by
  let tMid := (tCur + tNext) / 2
  have ht_half : tCur ≤ tMid := by dsimp only [tMid]; linarith
  refine isNonCrossingMesh_of_upstream m nu ht_half ?_
  have hmid_mem : tMid ∈ Set.Icc tCur tNext := ⟨ht_half, by dsimp only [tMid]; linarith⟩
  have heq : (fun i : Fin (N + 1) ↦ upstreamEdge (m.nodes i) tMid (nu i) tCur) =
      fun i : Fin (N + 1) ↦ dynamicEdge (m.nodes i) tNext (nu i) tMid := by
    ext i
    simp only [upstreamEdge_def, dynamicEdge_def, tMid]
    ring
  rw [heq]
  exact hnc tMid hmid_mem

private lemma hasDerivAt_adjointPullbackCoord_x (xL xR nuL nuR tNext t x : ℝ) :
    let dxt := dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t
    HasDerivAt (fun y ↦ adjointPullbackCoord xL xR nuL nuR tNext y t)
      (1 - ((-nuL) / dxt + nuR / dxt) * (t - tNext)) x := by
  intro dxt
  let xLt := dynamicEdge xL tNext nuL t
  let xRt := dynamicEdge xR tNext nuR t
  have h1 : HasDerivAt (fun y ↦ (y - xRt) / dxt) (1 / dxt) x :=
    ((hasDerivAt_id x).sub_const xRt).div_const dxt
  have h2 : HasDerivAt (fun y ↦ (y - xLt) / dxt) (1 / dxt) x :=
    ((hasDerivAt_id x).sub_const xLt).div_const dxt
  have hα : HasDerivAt (fun y ↦ adjointVelocity xL xR nuL nuR tNext y t)
      ((-nuL) / dxt + nuR / dxt) x := by
    have hsum := (h1.const_mul (-nuL)).add (h2.const_mul nuR)
    convert hsum using 1
    · ext y; rw [adjointVelocity_def]; dsimp only [Pi.add_apply, xLt, xRt, dxt]
    · ring
  have hsub := (hasDerivAt_id x).sub (hα.mul_const (t - tNext))
  exact hsub

private lemma continuous_adjointPullback_poly {k : ℕ} (xL xR nuL nuR tNext t : ℝ)
    (Ψ : Module.polyFunSubmodule ℝ k) :
    Continuous (fun x ↦ adjointPullback xL xR nuL nuR tNext Ψ.1 x t) := by
  have hΨ : Continuous Ψ.1 :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule Ψ.2).1.continuous
  have hξ : Continuous (fun x ↦ adjointPullbackCoord xL xR nuL nuR tNext x t) := by
    refine continuous_id.sub ((Continuous.mul ?_ continuous_const))
    exact (continuous_const.mul ((continuous_id.sub continuous_const).div_const _)).add
      (continuous_const.mul ((continuous_id.sub continuous_const).div_const _))
  exact hΨ.comp hξ

private lemma differentiable_adjointPullback_poly {k : ℕ} (xL xR nuL nuR tNext t : ℝ)
    (Ψ : Module.polyFunSubmodule ℝ k) :
    Differentiable ℝ (fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ.1 y t) := fun y ↦ by
  have hΨ_diff : Differentiable ℝ Ψ.1 :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule Ψ.2).1
  exact ((hΨ_diff _).hasDerivAt.comp y
    (hasDerivAt_adjointPullbackCoord_x xL xR nuL nuR tNext t y)).differentiableAt

private lemma continuous_deriv_adjointPullback_poly {k : ℕ} (xL xR nuL nuR tNext t : ℝ)
    (Ψ : Module.polyFunSubmodule ℝ k) :
    Continuous (deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ.1 y t)) := by
  have hcd_Ψ : ContDiff ℝ 1 Ψ.1 := contDiff_one_iff_fderiv.mpr
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule Ψ.2)
  have hξ_cd : ContDiff ℝ 1 (fun y ↦ adjointPullbackCoord xL xR nuL nuR tNext y t) := by
    refine contDiff_id.sub ((ContDiff.mul ?_ contDiff_const))
    exact (contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _)).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _))
  exact (hcd_Ψ.comp hξ_cd).continuous_deriv le_rfl

private lemma intervalIntegrable_eigPickup {R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR : ∀ r c : Fin 2, Continuous (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, Continuous (fun x ↦ L x r c))
    (i m : Fin 2) {U : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hU : ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U x c) volume a b) :
    IntervalIntegrable (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m) (U x)) volume a b := by
  have heq : (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m) (U x)) =
      fun x ↦ (R x i m * L x m 0) * U x 0 + (R x i m * L x m 1) * U x 1 := by
    ext x; simp [dotProduct, Fin.sum_univ_two, eigPickupVec_def]
  rw [heq]
  have h0 : Continuous (fun x ↦ R x i m * L x m 0) := (hR i m).mul (hL m 0)
  have h1 : Continuous (fun x ↦ R x i m * L x m 1) := (hR i m).mul (hL m 1)
  exact ((hU 0).continuousOn_mul h0.continuousOn).add ((hU 1).continuousOn_mul h1.continuousOn)

private lemma continuous_deriv_eigPickup {R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c)) (i m : Fin 2) :
    Continuous (deriv (fun y ↦ eigPickupVec (R y) (L y) i m)) := by
  have hcd : ContDiff ℝ 1 (fun y ↦ eigPickupVec (R y) (L y) i m) := by
    rw [contDiff_pi]
    intro c
    exact (hR i m).mul (hL m c)
  exact hcd.continuous_deriv le_rfl

private lemma intervalIntegrable_deriv_eigPickup_mulVec {R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (i m : Fin 2) {U : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hU : ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U x c) volume a b) :
    IntervalIntegrable
      (fun x ↦ dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x) ((A x).mulVec (U x)))
      volume a b := by
  have hd := continuous_deriv_eigPickup hR hL i m
  have hU_mul : ∀ r : Fin 2, IntervalIntegrable (fun x ↦ (A x).mulVec (U x) r) volume a b := by
    intro r
    have heq : (fun x ↦ (A x).mulVec (U x) r) = fun x ↦ A x r 0 * U x 0 + A x r 1 * U x 1 := by
      ext x; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact ((hU 0).continuousOn_mul (hA r 0).continuous.continuousOn).add
      ((hU 1).continuousOn_mul (hA r 1).continuous.continuousOn)
  have heq : (fun x ↦ dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x)
        ((A x).mulVec (U x))) =
      fun x ↦ deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x 0 * (A x).mulVec (U x) 0 +
        deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x 1 * (A x).mulVec (U x) 1 := by
    ext x; simp [dotProduct, Fin.sum_univ_two]
  rw [heq]
  have hd0 : Continuous (fun x ↦ deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x 0) :=
    (continuous_apply 0).comp hd
  have hd1 : Continuous (fun x ↦ deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x 1) :=
    (continuous_apply 1).comp hd
  exact ((hU_mul 0).continuousOn_mul hd0.continuousOn).add
    ((hU_mul 1).continuousOn_mul hd1.continuousOn)

private lemma intervalIntegrable_waveCharFlux {R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR : ∀ r c : Fin 2, Continuous (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, Continuous (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, Continuous (fun x ↦ A x r c))
    (xL xR nuL nuR tNext t : ℝ) (i m : Fin 2) {U : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hU : ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U x c) volume a b) :
    IntervalIntegrable (fun x ↦
      waveCharFlux R L A (fun y τ ↦ adjointVelocity xL xR nuL nuR tNext y τ) i m U x t)
      volume a b := by
  let dxt := dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t
  let xLt := dynamicEdge xL tNext nuL t
  let xRt := dynamicEdge xR tNext nuR t
  have hα : Continuous (fun x ↦ adjointVelocity xL xR nuL nuR tNext x t) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).div_const _)).add
      (continuous_const.mul ((continuous_id.sub continuous_const).div_const _))
  have heq : (fun x ↦
      waveCharFlux R L A (fun y τ ↦ adjointVelocity xL xR nuL nuR tNext y τ) i m U x t) =
      fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m)
        (fun r ↦ A x r 0 * U x 0 + A x r 1 * U x 1 -
          adjointVelocity xL xR nuL nuR tNext x t * U x r) := by
    ext x
    simp [waveCharFlux, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  refine intervalIntegrable_eigPickup hR hL i m fun r ↦ ?_
  have h0 := (hU 0).continuousOn_mul (hA r 0).continuousOn
  have h1 := (hU 1).continuousOn_mul (hA r 1).continuousOn
  have ha := (hU r).continuousOn_mul hα.continuousOn
  exact (h0.add h1).sub ha

/-- Linear functional on `Module.polyFunSubmodule ℝ k` corresponding to the upstream initial
integral $\int_a^b (r^p_{im} l_p^{(m)}) \cdot U(x)\,\psi^{(m)}(x, t_{\text{cur}})\,dx$. -/
noncomputable def waveInitCellLM (k : ℕ) (xL xR nuL nuR tNext tCur a b : ℝ)
    (R L : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (i m : Fin 2) (U : ℝ → Fin 2 → ℝ)
    (hR : ∀ r c : Fin 2, Continuous (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, Continuous (fun x ↦ L x r c))
    (hU : ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U x c) volume a b) :
    Module.polyFunSubmodule ℝ k →ₗ[ℝ] ℝ where
  toFun Ψ := ∫ x in a..b,
    dotProduct (eigPickupVec (R x) (L x) i m) (U x) *
      adjointPullback xL xR nuL nuR tNext Ψ.1 x tCur
  map_add' Ψ₁ Ψ₂ := by
    have h1 := (intervalIntegrable_eigPickup hR hL i m hU).mul_continuousOn
      (continuous_adjointPullback_poly xL xR nuL nuR tNext tCur Ψ₁).continuousOn
    have h2 := (intervalIntegrable_eigPickup hR hL i m hU).mul_continuousOn
      (continuous_adjointPullback_poly xL xR nuL nuR tNext tCur Ψ₂).continuousOn
    have heq : (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m) (U x) *
        adjointPullback xL xR nuL nuR tNext (Ψ₁ + Ψ₂).1 x tCur) =
        fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m) (U x) *
            adjointPullback xL xR nuL nuR tNext Ψ₁.1 x tCur +
          dotProduct (eigPickupVec (R x) (L x) i m) (U x) *
            adjointPullback xL xR nuL nuR tNext Ψ₂.1 x tCur := by
      ext x; simp [adjointPullback_def, mul_add]
    rw [heq, intervalIntegral.integral_add h1 h2]
  map_smul' c Ψ := by
    have heq : (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m) (U x) *
        adjointPullback xL xR nuL nuR tNext (c • Ψ).1 x tCur) =
        fun x ↦ c * (dotProduct (eigPickupVec (R x) (L x) i m) (U x) *
          adjointPullback xL xR nuL nuR tNext Ψ.1 x tCur) := by
      ext x; simp [adjointPullback_def]; ring
    rw [heq, intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul]

/-- Linear functional on `Module.polyFunSubmodule ℝ k` corresponding to one evaluation of the
semi-discrete operator `waveELDGRHS`. -/
noncomputable def waveRHSCellLM (k : ℕ) (xL xR nuL nuR tNext t : ℝ)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ → ℝ → Fin 2 → ℝ) (i m : Fin 2)
    (U_dyn U_bg : ℝ → Fin 2 → ℝ) (fHat_L fHat_R : ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (hF : Continuous (fun x ↦ F x t))
    (hU_dyn : ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U_dyn x c) volume
      (dynamicEdge xL tNext nuL t) (dynamicEdge xR tNext nuR t))
    (hU_bg : ∀ c : Fin 2, IntervalIntegrable (fun x ↦ U_bg x c) volume
      (dynamicEdge xL tNext nuL t) (dynamicEdge xR tNext nuR t)) :
    Module.polyFunSubmodule ℝ k →ₗ[ℝ] ℝ where
  toFun Ψ := waveELDGRHS xL xR nuL nuR tNext t R L A F i m U_dyn U_bg fHat_L fHat_R Ψ.1
  map_add' Ψ₁ Ψ₂ := by
    have hflux_int := intervalIntegrable_waveCharFlux (fun r c ↦ (hR r c).continuous)
      (fun r c ↦ (hL r c).continuous) (fun r c ↦ (hA r c).continuous)
      xL xR nuL nuR tNext t i m hU_dyn
    have hpx_int := intervalIntegrable_deriv_eigPickup_mulVec hR hL hA i m hU_bg
    have hF_int : IntervalIntegrable (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m) (F x t))
        volume (dynamicEdge xL tNext nuL t) (dynamicEdge xR tNext nuR t) :=
      intervalIntegrable_eigPickup (fun r c ↦ (hR r c).continuous)
        (fun r c ↦ (hL r c).continuous) i m fun c ↦
        ((continuous_apply c).comp hF).intervalIntegrable _ _
    have hfa1 := hflux_int.mul_continuousOn
      (continuous_deriv_adjointPullback_poly xL xR nuL nuR tNext t Ψ₁).continuousOn
    have hfa2 := hflux_int.mul_continuousOn
      (continuous_deriv_adjointPullback_poly xL xR nuL nuR tNext t Ψ₂).continuousOn
    have hpa1 := hpx_int.mul_continuousOn
      (continuous_adjointPullback_poly xL xR nuL nuR tNext t Ψ₁).continuousOn
    have hpa2 := hpx_int.mul_continuousOn
      (continuous_adjointPullback_poly xL xR nuL nuR tNext t Ψ₂).continuousOn
    have hFa1 := hF_int.mul_continuousOn
      (continuous_adjointPullback_poly xL xR nuL nuR tNext t Ψ₁).continuousOn
    have hFa2 := hF_int.mul_continuousOn
      (continuous_adjointPullback_poly xL xR nuL nuR tNext t Ψ₂).continuousOn
    have hd_add : ∀ x,
        deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext (Ψ₁ + Ψ₂).1 y t) x =
          deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ₁.1 y t) x +
            deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ₂.1 y t) x := fun x ↦ by
      have hsum : (fun y ↦ adjointPullback xL xR nuL nuR tNext (Ψ₁ + Ψ₂).1 y t) =
          (fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ₁.1 y t) +
            fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ₂.1 y t := rfl
      rw [hsum]
      exact deriv_add (differentiable_adjointPullback_poly xL xR nuL nuR tNext t Ψ₁ x)
        (differentiable_adjointPullback_poly xL xR nuL nuR tNext t Ψ₂ x)
    dsimp only [waveELDGRHS]
    have heq1 : (fun x ↦ waveCharFlux R L A (fun y τ ↦ adjointVelocity xL xR nuL nuR tNext y τ)
          i m U_dyn x t * deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext (Ψ₁ + Ψ₂).1 y t) x) =
        fun x ↦ waveCharFlux R L A (fun y τ ↦ adjointVelocity xL xR nuL nuR tNext y τ)
            i m U_dyn x t * deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ₁.1 y t) x +
          waveCharFlux R L A (fun y τ ↦ adjointVelocity xL xR nuL nuR tNext y τ)
            i m U_dyn x t * deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ₂.1 y t) x := by
      ext x; rw [hd_add x, mul_add]
    have heq2 : (fun x ↦ dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x)
          ((A x).mulVec (U_bg x)) * adjointPullback xL xR nuL nuR tNext (Ψ₁ + Ψ₂).1 x t) =
        fun x ↦ dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x)
            ((A x).mulVec (U_bg x)) * adjointPullback xL xR nuL nuR tNext Ψ₁.1 x t +
          dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x)
            ((A x).mulVec (U_bg x)) * adjointPullback xL xR nuL nuR tNext Ψ₂.1 x t := by
      ext x; simp [adjointPullback_def, mul_add]
    have heq3 : (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m) (F x t) *
          adjointPullback xL xR nuL nuR tNext (Ψ₁ + Ψ₂).1 x t) =
        fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m) (F x t) *
            adjointPullback xL xR nuL nuR tNext Ψ₁.1 x t +
          dotProduct (eigPickupVec (R x) (L x) i m) (F x t) *
            adjointPullback xL xR nuL nuR tNext Ψ₂.1 x t := by
      ext x; simp [adjointPullback_def, mul_add]
    rw [heq1, heq2, heq3, intervalIntegral.integral_add hfa1 hfa2,
      intervalIntegral.integral_add hpa1 hpa2, intervalIntegral.integral_add hFa1 hFa2]
    simp [adjointPullback_def]
    ring
  map_smul' c Ψ := by
    have hd_smul : ∀ x,
        deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext (c • Ψ).1 y t) x =
          c * deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ.1 y t) x := fun x ↦ by
      have hmul : (fun y ↦ adjointPullback xL xR nuL nuR tNext (c • Ψ).1 y t) =
          fun y ↦ c * adjointPullback xL xR nuL nuR tNext Ψ.1 y t := rfl
      rw [hmul, deriv_const_mul _
        (differentiable_adjointPullback_poly xL xR nuL nuR tNext t Ψ x)]
    dsimp only [waveELDGRHS]
    have heq1 : (fun x ↦ waveCharFlux R L A (fun y τ ↦ adjointVelocity xL xR nuL nuR tNext y τ)
          i m U_dyn x t * deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext (c • Ψ).1 y t) x) =
        fun x ↦ c * (waveCharFlux R L A (fun y τ ↦ adjointVelocity xL xR nuL nuR tNext y τ)
          i m U_dyn x t * deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ.1 y t) x) := by
      ext x; rw [hd_smul x]; ring
    have heq2 : (fun x ↦ dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x)
          ((A x).mulVec (U_bg x)) * adjointPullback xL xR nuL nuR tNext (c • Ψ).1 x t) =
        fun x ↦ c * (dotProduct (deriv (fun y ↦ eigPickupVec (R y) (L y) i m) x)
          ((A x).mulVec (U_bg x)) * adjointPullback xL xR nuL nuR tNext Ψ.1 x t) := by
      ext x; simp [adjointPullback_def]; ring
    have heq3 : (fun x ↦ dotProduct (eigPickupVec (R x) (L x) i m) (F x t) *
          adjointPullback xL xR nuL nuR tNext (c • Ψ).1 x t) =
        fun x ↦ c * (dotProduct (eigPickupVec (R x) (L x) i m) (F x t) *
          adjointPullback xL xR nuL nuR tNext Ψ.1 x t) := by
      ext x; simp [adjointPullback_def]; ring
    rw [heq1, heq2, heq3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp [adjointPullback_def, RingHom.id_apply]
    ring

/-- Assembles a vector DG state `Fin 2 → dgSpace k m` from componentwise/cellwise variational
functionals `ℓ : Fin 2 → Fin N → Module.polyFunSubmodule ℝ k →ₗ[ℝ] ℝ` via
`FiniteElement.l2RieszRepLM` and `FiniteElement.assembleBrokenPoly`. -/
noncomputable def waveStepOfFunctional {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (ℓ : Fin 2 → Fin N → Module.polyFunSubmodule ℝ k →ₗ[ℝ] ℝ) : Fin 2 → dgSpace k m :=
  fun i ↦ FiniteElement.assembleBrokenPoly volume k m.cell m.measurableSet_cell
    m.pairwise_aeDisjoint_cell fun j ↦
      FiniteElement.l2RieszRepLM volume k (m.isCompact_cell j) (m.interior_cell_nonempty j) (ℓ i j)

theorem intervalIntegral_waveStepOfFunctional {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (ℓ : Fin 2 → Fin N → Module.polyFunSubmodule ℝ k →ₗ[ℝ] ℝ)
    (i : Fin 2) (j : Fin N) (Ψ : Module.polyFunSubmodule ℝ k) :
    (∫ x in m.leftEdge j..m.rightEdge j, (waveStepOfFunctional m k ℓ i).1 x * Ψ.1 x) =
      ℓ i j Ψ := by
  rw [m.intervalIntegral_eq_setIntegral_cell,
    FiniteElement.setIntegral_eq_cellPolyRep volume k m.cell j (m.interior_cell_nonempty j)
      (waveStepOfFunctional m k ℓ i) (fun x y ↦ y * Ψ.1 x)]
  change ∫ x in m.cell j,
    (cellPoly m k j (waveStepOfFunctional m k ℓ i)).1 x * Ψ.1 x = ℓ i j Ψ
  have hcell : cellPoly m k j (waveStepOfFunctional m k ℓ i) =
      FiniteElement.l2RieszRepLM volume k (m.isCompact_cell j) (m.interior_cell_nonempty j)
        (ℓ i j) := by
    rw [cellPoly_def]
    exact FiniteElement.cellPolyRep_assembleBrokenPoly volume k m.cell m.measurableSet_cell
      m.pairwise_aeDisjoint_cell _ j (m.interior_cell_nonempty j)
  rw [hcell]
  exact FiniteElement.setIntegral_l2RieszRepLM_mul volume k (m.isCompact_cell j)
    (m.interior_cell_nonempty j) (ℓ i j) Ψ

/-- **Single-evaluation ELDG cell linear functional**: covers both Forward Euler (`tEval = tCur`,
`U_bg_rhs = U`, `U_dyn = projectWaveToMesh ... U`) and Step (2)(b3)(ii) of RK2 midpoint
(`tEval = tMid`, `U_bg_rhs = U_mid`, `U_dyn = projectWaveToMesh ... U_mid`). -/
noncomputable def singleEvalWaveCellLM {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    {tEval : ℝ} (htEval : tEval ∈ Set.Icc tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (F : ℝ → ℝ → Fin 2 → ℝ) (hF : Continuous (Function.uncurry F))
    (alpha12 : Fin 2 → Fin (N + 1) → ℝ)
    (U_init U_bg_rhs : Fin 2 → dgSpace k m)
    (i : Fin 2) (j : Fin N) : Module.polyFunSubmodule ℝ k →ₗ[ℝ] ℝ :=
  ∑ q : Fin 2,
    let up := upstreamMesh m (nu q) ht (hnc q)
    let dyn := dynamicMesh m (nu q) (hnc q) tEval htEval
    let U_proj := projectWaveToMesh m dyn k U_bg_rhs
    let fHat := periodicWaveLFNumFlux dyn k R L A (nu q) (alpha12 q) i q U_proj
    waveInitCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext tCur
        (up.leftEdge j) (up.rightEdge j) R L i q (periodicWaveVec m k U_init)
        (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
        (fun c ↦ intervalIntegrable_periodicWaveVec m k U_init c _ _) +
      (tNext - tCur) •
        waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext
          tEval R L A F i q (periodicWaveVec dyn k U_proj) (periodicWaveVec m k U_bg_rhs)
          (fHat j.castSucc) (fHat j.succ) hR hL hA
          (hF.comp (continuous_id.prodMk continuous_const))
          (fun c ↦ intervalIntegrable_periodicWaveVec dyn k U_proj c _ _)
          (fun c ↦ intervalIntegrable_periodicWaveVec m k U_bg_rhs c _ _)

/-- **Fully discrete Forward-Euler ELDG update `\eqref{eq: forward-euler for system}`**: advances
$U_h^n \in V_h^k \times V_h^k$ from $t^n$ to $t^{n+1}$ on background mesh `m`. -/
noncomputable def forwardEulerWaveStep {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (F : ℝ → ℝ → Fin 2 → ℝ) (hF : Continuous (Function.uncurry F))
    (alpha12 : Fin 2 → Fin (N + 1) → ℝ) (U : Fin 2 → dgSpace k m) : Fin 2 → dgSpace k m :=
  waveStepOfFunctional m k (singleEvalWaveCellLM m k nu ht hnc ⟨le_rfl, ht⟩ R L A hR hL hA
    F hF alpha12 U U)

/-- Exact discrete variational characterization `\eqref{eq: forward-euler for system}` of
`forwardEulerWaveStep` on every cell $I_j$ and test polynomial $\Psi \in P^k(I_j)$. -/
theorem intervalIntegral_forwardEulerWaveStep {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (F : ℝ → ℝ → Fin 2 → ℝ) (hF : Continuous (Function.uncurry F))
    (alpha12 : Fin 2 → Fin (N + 1) → ℝ) (U : Fin 2 → dgSpace k m)
    (i : Fin 2) (j : Fin N) (Ψ : Module.polyFunSubmodule ℝ k) :
    (∫ x in m.leftEdge j..m.rightEdge j,
      (forwardEulerWaveStep m k nu ht hnc R L A hR hL hA F hF alpha12 U i).1 x * Ψ.1 x) =
      ∑ q : Fin 2,
        let up := upstreamMesh m (nu q) ht (hnc q)
        let U_proj := projectWaveToMesh m up k U
        let fHat := periodicWaveLFNumFlux up k R L A (nu q) (alpha12 q) i q U_proj
        (∫ x in up.leftEdge j..up.rightEdge j,
          dotProduct (eigPickupVec (R x) (L x) i q) (periodicWaveVec m k U x) *
            adjointPullback (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ)
              tNext Ψ.1 x tCur) +
        (tNext - tCur) *
          waveELDGRHS (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext tCur
            R L A F i q (periodicWaveVec up k U_proj) (periodicWaveVec m k U)
            (fHat j.castSucc) (fHat j.succ) Ψ.1 := by
  exact intervalIntegral_waveStepOfFunctional m k _ i j Ψ

/-- **Repaired SSPRK2 ELDG update** matching Table `\ref{Table:SSPRK2ButcherTable}`: uses the
Forward-Euler stage $U^{(1)} = U_h(t^{(1)})$ at $t^{(1)} = t^{n+1}$ and averages both stage
right-hand sides $\tfrac12 \Delta t L(t^n) + \tfrac12 \Delta t L(t^{n+1})$ (see
`README.md#formalization-notes` for
the missing $t^n$ stage RHS term in literal `\eqref{eq: sspRK2_system}`). -/
noncomputable def ssprk2WaveStep {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (F : ℝ → ℝ → Fin 2 → ℝ) (hF : Continuous (Function.uncurry F))
    (alpha12 : Fin 2 → Fin (N + 1) → ℝ) (U : Fin 2 → dgSpace k m) : Fin 2 → dgSpace k m :=
  let U1 := forwardEulerWaveStep m k nu ht hnc R L A hR hL hA F hF alpha12 U
  waveStepOfFunctional m k fun i j ↦
    ∑ q : Fin 2,
      let up := upstreamMesh m (nu q) ht (hnc q)
      let U_proj := projectWaveToMesh m up k U
      let fHat0 := periodicWaveLFNumFlux up k R L A (nu q) (alpha12 q) i q U_proj
      let fHat1 := periodicWaveLFNumFlux m k R L A (nu q) (alpha12 q) i q U1
      let dt := tNext - tCur
      waveInitCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext tCur
          (up.leftEdge j) (up.rightEdge j) R L i q (periodicWaveVec m k U)
          (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
          (fun c ↦ intervalIntegrable_periodicWaveVec m k U c _ _) +
        (dt / 2) •
          waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext
            tCur R L A F i q (periodicWaveVec up k U_proj) (periodicWaveVec m k U)
            (fHat0 j.castSucc) (fHat0 j.succ) hR hL hA
            (hF.comp (continuous_id.prodMk continuous_const))
            (fun c ↦ intervalIntegrable_periodicWaveVec up k U_proj c _ _)
            (fun c ↦ intervalIntegrable_periodicWaveVec m k U c _ _) +
        (dt / 2) •
          waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext
            tNext R L A F i q (periodicWaveVec m k U1) (periodicWaveVec m k U1)
            (fHat1 j.castSucc) (fHat1 j.succ) hR hL hA
            (hF.comp (continuous_id.prodMk continuous_const))
            (fun c ↦ by
              simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
                (m.leftEdge j) (m.rightEdge j))
            (fun c ↦ by
              simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
                (m.leftEdge j) (m.rightEdge j))

/-- **Literal printed `\eqref{eq: sspRK2_system}`** (`algorithm_Q.tex:1233–1234`), preserved for
explicit disproof against first-order ODE consistency in `Errata1D.lean` and
`README.md#formalization-notes`: omits the
$(0.5 \Delta t)\,L_{im}(U_h^{(m)}(t^n), t^n, I_j^{\star,(m)})$ term. -/
noncomputable def literalSSPRK2WaveStep {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (F : ℝ → ℝ → Fin 2 → ℝ) (hF : Continuous (Function.uncurry F))
    (alpha12 : Fin 2 → Fin (N + 1) → ℝ) (U : Fin 2 → dgSpace k m) : Fin 2 → dgSpace k m :=
  let U1 := forwardEulerWaveStep m k nu ht hnc R L A hR hL hA F hF alpha12 U
  waveStepOfFunctional m k fun i j ↦
    ∑ q : Fin 2,
      let up := upstreamMesh m (nu q) ht (hnc q)
      let fHat1 := periodicWaveLFNumFlux m k R L A (nu q) (alpha12 q) i q U1
      waveInitCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext tCur
          (up.leftEdge j) (up.rightEdge j) R L i q (periodicWaveVec m k U)
          (fun r c ↦ (hR r c).continuous) (fun r c ↦ (hL r c).continuous)
          (fun c ↦ intervalIntegrable_periodicWaveVec m k U c _ _) +
        ((tNext - tCur) / 2) •
          waveRHSCellLM k (m.leftEdge j) (m.rightEdge j) (nu q j.castSucc) (nu q j.succ) tNext
            tNext R L A F i q (periodicWaveVec m k U1) (periodicWaveVec m k U1)
            (fHat1 j.castSucc) (fHat1 j.succ) hR hL hA
            (hF.comp (continuous_id.prodMk continuous_const))
            (fun c ↦ by
              simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
                (m.leftEdge j) (m.rightEdge j))
            (fun c ↦ by
              simpa [dynamicEdge_at_tNext] using intervalIntegrable_periodicWaveVec m k U1 c
                (m.leftEdge j) (m.rightEdge j))

/-- **Step (2)(b3) RK2 midpoint ELDG update** (Table `\ref{Table:RK2ButcherTable}` and Figure
`\ref{iso16}`, `algorithm_Q.tex:1245–1252`):
1. Advances `U_mid` to the background mesh $I_j$ at $t^{(1)} = (t^n + t^{n+1}) / 2$ via
   Forward Euler on the green half-step dynamic mesh $\tilde{I}_{j,(1)}^{(m)}$.
2. Evaluates `singleEvalWaveCellLM` at $t^{(1)}$ using $U_h^{(m)}(t^{(1)})$ projected onto the
   blue intermediate mesh $\tilde{I}_j^{(m)}(t^{(1)})$ and $U_{\text{mid}}$ on $I_j$. -/
noncomputable def rk2MidpointWaveStep {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (nu : Fin 2 → Fin (N + 1) → ℝ) {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hnc : ∀ q : Fin 2, IsNonCrossingMesh m (nu q) tCur tNext)
    (R L A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hR : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ R x r c))
    (hL : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ L x r c))
    (hA : ∀ r c : Fin 2, ContDiff ℝ 1 (fun x ↦ A x r c))
    (F : ℝ → ℝ → Fin 2 → ℝ) (hF : Continuous (Function.uncurry F))
    (alpha12 : Fin 2 → Fin (N + 1) → ℝ) (U : Fin 2 → dgSpace k m) : Fin 2 → dgSpace k m :=
  let tMid := (tCur + tNext) / 2
  have ht_half : tCur ≤ tMid := by dsimp only [tMid]; linarith
  have htMid_mem : tMid ∈ Set.Icc tCur tNext := ⟨ht_half, by dsimp only [tMid]; linarith⟩
  let U_mid := forwardEulerWaveStep m k nu ht_half (fun q ↦ isNonCrossingMesh_half ht (hnc q))
    R L A hR hL hA F hF alpha12 U
  waveStepOfFunctional m k (singleEvalWaveCellLM m k nu ht hnc htMid_mem R L A hR hL hA
    F hF alpha12 U U_mid)

end FullyDiscreteRK

end Papers.arxiv_2207_13736
