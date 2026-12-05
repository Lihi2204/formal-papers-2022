module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.RiemannEstimates
public import Papers.arxiv_2212_11072.RiccatiIdentities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exterior Bootstrap Estimates and Characteristic Damping Bounds (`arXiv:2212.11072v2`)

Quantitative initial-data perturbation bounds, the slab-independent continuity/bootstrap argument
controlling $(u, v, c(u), p'(u), r, s)$ on exterior acoustic domains $\Omega_{\pm, x_0}(t)$ and
$\Omega(t)$, the scalar integral Riccati blow-up comparison theorem, and characteristic $L^1$
damping-derivative estimates in `arXiv:2212.11072v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_11072.initRiemannConst`,
  `Papers.arxiv_2212_11072.initPerturbEps0`,
  `Papers.arxiv_2212_11072.perturbedInitU_bounds_of_le_initPerturbEps0`,
  `Papers.arxiv_2212_11072.lagrangianSoundSpeed_perturbedInitU_bounds`,
  `Papers.arxiv_2212_11072.abs_riemannR_add_abs_riemannS_perturbedInit_le`,
  `Papers.arxiv_2212_11072.riemannPhi_zero_le_of_perturbedInit`: quantitative $t = 0$ bounds for
  perturbed initial data $(1 + \varepsilon\varphi, \varepsilon\psi)$.
- `Papers.arxiv_2212_11072.smallInitRiemannDelta`,
  `Papers.arxiv_2212_11072.bootstrapEps0`, `Papers.arxiv_2212_11072.bootstrapConst`,
  `Papers.arxiv_2212_11072.bootstrap_estimates_slab_plus_of_small_riemann_init`,
  `Papers.arxiv_2212_11072.bootstrap_estimates_slab_minus_of_small_riemann_init`,
  `Papers.arxiv_2212_11072.bootstrap_estimates_slab_plus`,
  `Papers.arxiv_2212_11072.bootstrap_estimates_slab_minus`,
  `Papers.arxiv_2212_11072.bootstrap_estimates_slab_zero`,
  `Papers.arxiv_2212_11072.abs_deriv_lagrangianPressure_le_of_mem_Icc`: $T$-independent
  exterior continuity/bootstrap bounds and uniform pressure-derivative bounds.
- `Papers.arxiv_2212_11072.riccati_integral_blowup_bound`: scalar integral Riccati blow-up
  comparison bound.
- `Papers.arxiv_2212_11072.abs_damping_le_of_isSeparatedDampingBound`,
  `Papers.arxiv_2212_11072.integral_damping_derivs_charCurvePlus_le`,
  `Papers.arxiv_2212_11072.integral_damping_derivs_charCurveMinus_le`: pointwise $L^\infty$
  damping bound and uniform characteristic $L^1$ bounds on $|a| + |a_t| + |a_x|$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.11072v2`):
- Lines 187–203 (Remark 1.3): `smallInitRiemannDelta`,
  `bootstrap_estimates_slab_plus_of_small_riemann_init`,
  `bootstrap_estimates_slab_minus_of_small_riemann_init`.
- Pressure-derivative bounds on `[1/2, 2]` (`\eqref{bo1}`–`\eqref{u-a}`):
  `abs_deriv_lagrangianPressure_le_of_mem_Icc`,
  `abs_deriv_lagrangianPressure_le_on_exteriorDomainPlus`,
  `abs_deriv_lagrangianPressure_le_on_exteriorDomainMinus`,
  `abs_deriv_lagrangianPressure_le_on_exteriorDomain`.
- Lines 1417–1425 (§5.1 Lemma 5.1 `\label{s-es}`, `\eqref{u-a}`–`\eqref{rs-e}`):
  `initRiemannConst`, `initPerturbEps0`, `bootstrapEps0`, `bootstrapConst`,
  `bootstrap_estimates_slab_plus`, `bootstrap_estimates_slab_minus`,
  `bootstrap_estimates_slab_zero`.
- Lines 1445–1492 (§5.2): `integral_damping_derivs_charCurvePlus_le`,
  `integral_damping_derivs_charCurveMinus_le`, `riccati_integral_blowup_bound`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Initial-Data Perturbation Bounds at $t = 0$ -/

section InitialDataBounds

/-- Explicit positive constant controlling $|r(u_0(x), v_0(x))| + |s(u_0(x), v_0(x))|$ in terms
of $\varepsilon$ for perturbed initial data $u_0 = 1 + \varepsilon\varphi$,
$v_0 = \varepsilon\psi$, depending only on $(\gamma, \|\varphi\|_{L^\infty},
\|\psi\|_{L^\infty})$. -/
def initRiemannConst (γ normPhiLinf normPsiLinf : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ ((γ + 1) / 2) * normPhiLinf + 2 * normPsiLinf + 1

/-- Explicit positive threshold on $\varepsilon$ ensuring $u_0 \in [1/2, 3/2]$,
$c(1)/2 \le c(u_0) \le 2 c(1)$, and $|r_0| + |s_0| \le \mathrm{smallRiemannDelta}\,\gamma$ for
perturbed initial data $(1 + \varepsilon\varphi, \varepsilon\psi)$. -/
def initPerturbEps0 (γ normPhiLinf normPsiLinf : ℝ) : ℝ :=
  min (1 / (2 * (normPhiLinf + 1)))
    (smallRiemannDelta γ / initRiemannConst γ normPhiLinf normPsiLinf)

/-- Defining equation for `initRiemannConst`. -/
theorem initRiemannConst_def (γ normPhiLinf normPsiLinf : ℝ) :
    initRiemannConst γ normPhiLinf normPsiLinf =
      2 * (2 : ℝ) ^ ((γ + 1) / 2) * normPhiLinf + 2 * normPsiLinf + 1 := by rfl

/-- Defining equation for `initPerturbEps0`. -/
theorem initPerturbEps0_def (γ normPhiLinf normPsiLinf : ℝ) :
    initPerturbEps0 γ normPhiLinf normPsiLinf =
      min (1 / (2 * (normPhiLinf + 1)))
        (smallRiemannDelta γ / initRiemannConst γ normPhiLinf normPsiLinf) := by rfl

/-- Strict positivity of `initRiemannConst` for nonnegative $L^\infty$ bounds. -/
theorem initRiemannConst_pos (γ : ℝ) {normPhiLinf normPsiLinf : ℝ}
    (hφ : 0 ≤ normPhiLinf) (hψ : 0 ≤ normPsiLinf) :
    0 < initRiemannConst γ normPhiLinf normPsiLinf := by
  rw [initRiemannConst_def]
  have hpow : 0 < (2 : ℝ) ^ ((γ + 1) / 2) := Real.rpow_pos_of_pos two_pos _
  positivity

/-- Strict positivity of `initPerturbEps0` for $\gamma > 1$ and nonnegative $L^\infty$ bounds. -/
theorem initPerturbEps0_pos {γ normPhiLinf normPsiLinf : ℝ} (hγ : 1 < γ)
    (hφ : 0 ≤ normPhiLinf) (hψ : 0 ≤ normPsiLinf) :
    0 < initPerturbEps0 γ normPhiLinf normPsiLinf := by
  rw [initPerturbEps0_def]
  exact lt_min (div_pos one_pos (by linarith))
    (div_pos (smallRiemannDelta_pos hγ) (initRiemannConst_pos γ hφ hψ))

private lemma abs_lagrangianEnthalpyAux_sub_one_le {γ u : ℝ} (hγ : 1 < γ)
    (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
    |lagrangianEnthalpyAux γ u - lagrangianEnthalpyAux γ 1| ≤
      (2 : ℝ) ^ ((γ + 1) / 2) * |u - 1| := by
  have hlip : ∀ ξ ∈ Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (lagrangianEnthalpyAux γ) (-lagrangianSoundSpeed γ ξ) (Icc (1 / 2) 2) ξ ∧
        ‖-lagrangianSoundSpeed γ ξ‖ ≤ (2 : ℝ) ^ ((γ + 1) / 2) := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := by linarith [hξ.1]
    refine ⟨(hasDerivAt_lagrangianEnthalpyAux hγ hξ_pos).hasDerivWithinAt, ?_⟩
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (lagrangianSoundSpeed_pos hξ_pos),
      lagrangianSoundSpeed_def]
    calc ξ ^ (-(γ + 1) / 2)
      _ ≤ (1 / 2 : ℝ) ^ (-(γ + 1) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hξ.1 (by linarith)
      _ = (2 : ℝ) ^ ((γ + 1) / 2) := by
          rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
          congr 1; ring
  have h1_mem : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hmvt := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ξ hξ ↦ (hlip ξ hξ).1) (fun ξ hξ ↦ (hlip ξ hξ).2) h1_mem hu
  simpa only [Real.norm_eq_abs] using hmvt

private lemma abs_riemann_perturbedInit_component_le {γ ε : ℝ} {φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (2 * (linfRealNorm φ + 1))) (x : ℝ) :
    (1 / 2 : ℝ) ≤ perturbedInitU ε φ x ∧ perturbedInitU ε φ x ≤ 3 / 2 ∧
      |riemannR γ (perturbedInitU ε φ x) (perturbedInitV ε ψ x)| ≤
        ((2 : ℝ) ^ ((γ + 1) / 2) * linfRealNorm φ + linfRealNorm ψ) * ε ∧
      |riemannS γ (perturbedInitU ε φ x) (perturbedInitV ε ψ x)| ≤
        ((2 : ℝ) ^ ((γ + 1) / 2) * linfRealNorm φ + linfRealNorm ψ) * ε := by
  have hφ_nn := linfRealNorm_nonneg φ
  have hφ_abs : |φ x| ≤ linfRealNorm φ := hφ.abs_le_linfRealNorm x
  have hψ_abs : |ψ x| ≤ linfRealNorm ψ := hψ.abs_le_linfRealNorm x
  have hεφ : ε * |φ x| ≤ 1 / 2 := by
    have h1 : ε * (linfRealNorm φ + 1) ≤ 1 / 2 := by
      have hpos : 0 < 2 * (linfRealNorm φ + 1) := by linarith
      calc ε * (linfRealNorm φ + 1)
        _ ≤ 1 / (2 * (linfRealNorm φ + 1)) * (linfRealNorm φ + 1) := by gcongr
        _ = 1 / 2 := by field_simp [hpos.ne']
    nlinarith
  have hu_lo : (1 / 2 : ℝ) ≤ perturbedInitU ε φ x := by
    rw [perturbedInitU_def]; linarith [(abs_le.mp (by rwa [abs_mul, abs_of_nonneg hε0] :
      |ε * φ x| ≤ 1 / 2)).1]
  have hu_hi : perturbedInitU ε φ x ≤ 3 / 2 := by
    rw [perturbedInitU_def]; linarith [(abs_le.mp (by rwa [abs_mul, abs_of_nonneg hε0] :
      |ε * φ x| ≤ 1 / 2)).2]
  have hη := abs_lagrangianEnthalpyAux_sub_one_le hγ ⟨hu_lo, by linarith⟩
  have hu_sub : |perturbedInitU ε φ x - 1| ≤ linfRealNorm φ * ε := by
    rw [perturbedInitU_def, add_sub_cancel_left, abs_mul, abs_of_nonneg hε0]
    nlinarith
  have hv_abs : |perturbedInitV ε ψ x| ≤ linfRealNorm ψ * ε := by
    rw [perturbedInitV_def, abs_mul, abs_of_nonneg hε0]
    nlinarith
  have hpow_nn : 0 ≤ (2 : ℝ) ^ ((γ + 1) / 2) := (Real.rpow_pos_of_pos two_pos _).le
  have hη' : |lagrangianEnthalpyAux γ (perturbedInitU ε φ x) - lagrangianEnthalpyAux γ 1| ≤
      (2 : ℝ) ^ ((γ + 1) / 2) * (linfRealNorm φ * ε) :=
    hη.trans (mul_le_mul_of_nonneg_left hu_sub hpow_nn)
  have hr : |riemannR γ (perturbedInitU ε φ x) (perturbedInitV ε ψ x)| ≤
      ((2 : ℝ) ^ ((γ + 1) / 2) * linfRealNorm φ + linfRealNorm ψ) * ε := by
    have heq : riemannR γ (perturbedInitU ε φ x) (perturbedInitV ε ψ x) =
        perturbedInitV ε ψ x -
          (lagrangianEnthalpyAux γ (perturbedInitU ε φ x) - lagrangianEnthalpyAux γ 1) := by
      rw [riemannR_def, lagrangianEnthalpyAux_one]; ring
    rw [heq]
    calc |perturbedInitV ε ψ x -
          (lagrangianEnthalpyAux γ (perturbedInitU ε φ x) - lagrangianEnthalpyAux γ 1)|
      _ ≤ |perturbedInitV ε ψ x| +
            |lagrangianEnthalpyAux γ (perturbedInitU ε φ x) - lagrangianEnthalpyAux γ 1| :=
          abs_sub _ _
      _ ≤ ((2 : ℝ) ^ ((γ + 1) / 2) * linfRealNorm φ + linfRealNorm ψ) * ε := by linarith
  have hs : |riemannS γ (perturbedInitU ε φ x) (perturbedInitV ε ψ x)| ≤
      ((2 : ℝ) ^ ((γ + 1) / 2) * linfRealNorm φ + linfRealNorm ψ) * ε := by
    have heq : riemannS γ (perturbedInitU ε φ x) (perturbedInitV ε ψ x) =
        perturbedInitV ε ψ x +
          (lagrangianEnthalpyAux γ (perturbedInitU ε φ x) - lagrangianEnthalpyAux γ 1) := by
      rw [riemannS_def, lagrangianEnthalpyAux_one]; ring
    rw [heq]
    calc |perturbedInitV ε ψ x +
          (lagrangianEnthalpyAux γ (perturbedInitU ε φ x) - lagrangianEnthalpyAux γ 1)|
      _ ≤ |perturbedInitV ε ψ x| +
            |lagrangianEnthalpyAux γ (perturbedInitU ε φ x) - lagrangianEnthalpyAux γ 1| :=
          abs_add_le _ _
      _ ≤ ((2 : ℝ) ^ ((γ + 1) / 2) * linfRealNorm φ + linfRealNorm ψ) * ε := by linarith
  exact ⟨hu_lo, hu_hi, hr, hs⟩

/-- Pointwise specific-volume enclosure $1/2 \le u_0(x) \le 3/2$ for perturbed initial data when
$0 < \varepsilon \le \mathrm{initPerturbEps0}\,\gamma\,\|\varphi\|_{L^\infty}\,
\|\psi\|_{L^\infty}$. -/
theorem perturbedInitU_bounds_of_le_initPerturbEps0 {γ ε : ℝ} {φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ initPerturbEps0 γ (linfRealNorm φ) (linfRealNorm ψ)) (x : ℝ) :
    (1 / 2 : ℝ) ≤ perturbedInitU ε φ x ∧ perturbedInitU ε φ x ≤ 3 / 2 := by
  have h := abs_riemann_perturbedInit_component_le hγ hφ hψ hε0.le (hε.trans (min_le_left _ _)) x
  exact ⟨h.1, h.2.1⟩

/-- Pointwise Riemann-invariant bound
$|r(u_0(x), v_0(x))| + |s(u_0(x), v_0(x))| \le \mathrm{initRiemannConst}\,\gamma\,
\|\varphi\|_{L^\infty}\,\|\psi\|_{L^\infty} \cdot \varepsilon$ for perturbed initial data. -/
theorem abs_riemannR_add_abs_riemannS_perturbedInit_le {γ ε : ℝ} {φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ initPerturbEps0 γ (linfRealNorm φ) (linfRealNorm ψ)) (x : ℝ) :
    |riemannR γ (perturbedInitU ε φ x) (perturbedInitV ε ψ x)| +
        |riemannS γ (perturbedInitU ε φ x) (perturbedInitV ε ψ x)| ≤
      initRiemannConst γ (linfRealNorm φ) (linfRealNorm ψ) * ε := by
  have h := abs_riemann_perturbedInit_component_le hγ hφ hψ hε0.le (hε.trans (min_le_left _ _)) x
  rw [initRiemannConst_def]; linarith [h.2.2.1, h.2.2.2]

/-- Initial sound-speed enclosure $c(1)/2 \le c(u_0(x)) \le 2 c(1)$ for perturbed initial data when
$0 < \varepsilon \le \mathrm{initPerturbEps0}\,\gamma\,\|\varphi\|_{L^\infty}\,
\|\psi\|_{L^\infty}$. -/
theorem lagrangianSoundSpeed_perturbedInitU_bounds {γ ε : ℝ} {φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ initPerturbEps0 γ (linfRealNorm φ) (linfRealNorm ψ)) (x : ℝ) :
    lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (perturbedInitU ε φ x) ∧
      lagrangianSoundSpeed γ (perturbedInitU ε φ x) ≤ 2 * lagrangianSoundSpeed γ 1 := by
  have hu_pos : 0 < perturbedInitU ε φ x :=
    by linarith [(perturbedInitU_bounds_of_le_initPerturbEps0 hγ hφ hψ hε0 hε x).1]
  have hC_pos := initRiemannConst_pos γ (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ)
  have hrs : |riemannR γ (perturbedInitU ε φ x) (perturbedInitV ε ψ x)| +
      |riemannS γ (perturbedInitU ε φ x) (perturbedInitV ε ψ x)| ≤ smallRiemannDelta γ := by
    refine (abs_riemannR_add_abs_riemannS_perturbedInit_le hγ hφ hψ hε0 hε x).trans ?_
    calc initRiemannConst γ (linfRealNorm φ) (linfRealNorm ψ) * ε
      _ ≤ initRiemannConst γ (linfRealNorm φ) (linfRealNorm ψ) *
            (smallRiemannDelta γ / initRiemannConst γ (linfRealNorm φ) (linfRealNorm ψ)) :=
          mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hC_pos.le
      _ = smallRiemannDelta γ := by field_simp [hC_pos.ne']
  have hb := lagrangianSoundSpeed_bounds_of_abs_add_le_smallRiemannDelta hγ hrs
  rwa [specificVolumeOfRiemann_riemann hγ hu_pos] at hb

private lemma setSupNorm_riemann_zero_le_of_perturbedInit {γ ε : ℝ} {φ ψ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : S.Nonempty) (hγ : 1 < γ)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ initPerturbEps0 γ (linfRealNorm φ) (linfRealNorm ψ))
    (hu0 : u 0 = perturbedInitU ε φ) (hv0 : v 0 = perturbedInitV ε ψ) :
    setSupNorm S (fun x ↦ riemannR γ (u 0 x) (v 0 x)) +
        setSupNorm S (fun x ↦ riemannS γ (u 0 x) (v 0 x)) ≤
      initRiemannConst γ (linfRealNorm φ) (linfRealNorm ψ) * ε := by
  have hr : setSupNorm S (fun x ↦ riemannR γ (u 0 x) (v 0 x)) ≤
      ((2 : ℝ) ^ ((γ + 1) / 2) * linfRealNorm φ + linfRealNorm ψ) * ε :=
    setSupNorm_le_of_forall_le hS fun x _ ↦ by
      rw [hu0, hv0]
      exact (abs_riemann_perturbedInit_component_le hγ hφ hψ hε0.le
        (hε.trans (min_le_left _ _)) x).2.2.1
  have hs : setSupNorm S (fun x ↦ riemannS γ (u 0 x) (v 0 x)) ≤
      ((2 : ℝ) ^ ((γ + 1) / 2) * linfRealNorm φ + linfRealNorm ψ) * ε :=
    setSupNorm_le_of_forall_le hS fun x _ ↦ by
      rw [hu0, hv0]
      exact (abs_riemann_perturbedInit_component_le hγ hφ hψ hε0.le
        (hε.trans (min_le_left _ _)) x).2.2.2
  rw [initRiemannConst_def]; linarith

/-- Initial two-sided Riemann-invariant supremum bound $\Phi(0) \le C_{\mathrm{init}} \varepsilon$
for perturbed initial data. -/
theorem riemannPhi_zero_le_of_perturbedInit {γ ε : ℝ} {φ ψ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ initPerturbEps0 γ (linfRealNorm φ) (linfRealNorm ψ))
    (hu0 : u 0 = perturbedInitU ε φ) (hv0 : v 0 = perturbedInitV ε ψ) :
    riemannPhi γ u v 0 ≤ initRiemannConst γ (linfRealNorm φ) (linfRealNorm ψ) * ε := by
  rw [riemannPhi_def]
  exact setSupNorm_riemann_zero_le_of_perturbedInit (exteriorDomain_nonempty γ u 0)
    hγ hφ hψ hε0 hε hu0 hv0

/-- Initial right-exterior Riemann-invariant supremum bound
$\Phi_{+, x_0}(0) \le C_{\mathrm{init}} \varepsilon$ for perturbed initial data. -/
theorem riemannPhiPlus_zero_le_of_perturbedInit {γ ε : ℝ} {φ ψ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ initPerturbEps0 γ (linfRealNorm φ) (linfRealNorm ψ))
    (hu0 : u 0 = perturbedInitU ε φ) (hv0 : v 0 = perturbedInitV ε ψ) (x₀ : ℝ) :
    riemannPhiPlus γ u v x₀ 0 ≤ initRiemannConst γ (linfRealNorm φ) (linfRealNorm ψ) * ε := by
  rw [riemannPhiPlus_def]
  exact setSupNorm_riemann_zero_le_of_perturbedInit (exteriorDomainPlus_nonempty γ u x₀ 0)
    hγ hφ hψ hε0 hε hu0 hv0

/-- Initial left-exterior Riemann-invariant supremum bound
$\Phi_{-, x_0}(0) \le C_{\mathrm{init}} \varepsilon$ for perturbed initial data. -/
theorem riemannPhiMinus_zero_le_of_perturbedInit {γ ε : ℝ} {φ ψ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ initPerturbEps0 γ (linfRealNorm φ) (linfRealNorm ψ))
    (hu0 : u 0 = perturbedInitU ε φ) (hv0 : v 0 = perturbedInitV ε ψ) (x₀ : ℝ) :
    riemannPhiMinus γ u v x₀ 0 ≤ initRiemannConst γ (linfRealNorm φ) (linfRealNorm ψ) * ε := by
  rw [riemannPhiMinus_def]
  exact setSupNorm_riemann_zero_le_of_perturbedInit (exteriorDomainMinus_nonempty γ u x₀ 0)
    hγ hφ hψ hε0 hε hu0 hv0

end InitialDataBounds

/-! ### 2. Continuity / Bootstrap Argument on Any Slab $[0, T]$ -/

section SlabBootstrap

/-- Explicit initial Riemann-invariant smallness threshold
$\delta_0(\gamma, C_a) = \mathrm{smallRiemannDelta}\,\gamma / \mathrm{riemannBoundConst}\,\gamma\,
C_a > 0$ closing the slab-independent exterior continuity argument. -/
def smallInitRiemannDelta (γ Ca : ℝ) : ℝ :=
  smallRiemannDelta γ / riemannBoundConst γ Ca

/-- Defining equation for `smallInitRiemannDelta`. -/
theorem smallInitRiemannDelta_def (γ Ca : ℝ) :
    smallInitRiemannDelta γ Ca = smallRiemannDelta γ / riemannBoundConst γ Ca := by rfl

/-- Strict positivity of `smallInitRiemannDelta γ Ca` for $\gamma > 1$. -/
theorem smallInitRiemannDelta_pos {γ : ℝ} (hγ : 1 < γ) (Ca : ℝ) :
    0 < smallInitRiemannDelta γ Ca :=
  div_pos (smallRiemannDelta_pos hγ) (riemannBoundConst_pos γ Ca)

/-- Explicit $T$-independent smallness threshold $\varepsilon_0(\gamma, C_a, \|\varphi\|_{L^\infty},
\|\psi\|_{L^\infty}) > 0$ closing the exterior bootstrap argument on arbitrary slabs $[0, T]$. -/
def bootstrapEps0 (γ Ca normPhiLinf normPsiLinf : ℝ) : ℝ :=
  min (1 / (2 * (normPhiLinf + 1)))
    (smallRiemannDelta γ /
      (riemannBoundConst γ Ca * initRiemannConst γ normPhiLinf normPsiLinf))

/-- Explicit $T$-independent constant $C(\gamma, C_a, \|\varphi\|_{L^\infty},
\|\psi\|_{L^\infty}) > 0$ controlling $|u - 1|$, $|v|$, and $|r| + |s|$ by $C \varepsilon$ on
exterior domains over arbitrary slabs $[0, T]$. -/
def bootstrapConst (γ Ca normPhiLinf normPsiLinf : ℝ) : ℝ :=
  max 1 (smallRiemannLipConst γ) *
    (riemannBoundConst γ Ca * initRiemannConst γ normPhiLinf normPsiLinf)

/-- Defining equation for `bootstrapEps0`. -/
theorem bootstrapEps0_def (γ Ca normPhiLinf normPsiLinf : ℝ) :
    bootstrapEps0 γ Ca normPhiLinf normPsiLinf =
      min (1 / (2 * (normPhiLinf + 1)))
        (smallRiemannDelta γ /
          (riemannBoundConst γ Ca * initRiemannConst γ normPhiLinf normPsiLinf)) := by rfl

/-- Defining equation for `bootstrapConst`. -/
theorem bootstrapConst_def (γ Ca normPhiLinf normPsiLinf : ℝ) :
    bootstrapConst γ Ca normPhiLinf normPsiLinf =
      max 1 (smallRiemannLipConst γ) *
        (riemannBoundConst γ Ca * initRiemannConst γ normPhiLinf normPsiLinf) := by rfl

/-- Strict positivity of `bootstrapEps0` for $\gamma > 1$ and nonnegative
$\|\varphi\|_{L^\infty}, \|\psi\|_{L^\infty}$ (for all $C_a \in \mathbb{R}$). -/
theorem bootstrapEps0_pos {γ normPhiLinf normPsiLinf : ℝ} (hγ : 1 < γ) (Ca : ℝ)
    (hφ : 0 ≤ normPhiLinf) (hψ : 0 ≤ normPsiLinf) :
    0 < bootstrapEps0 γ Ca normPhiLinf normPsiLinf := by
  rw [bootstrapEps0_def]
  exact lt_min (div_pos one_pos (by linarith))
    (div_pos (smallRiemannDelta_pos hγ)
      (mul_pos (riemannBoundConst_pos γ Ca) (initRiemannConst_pos γ hφ hψ)))

/-- Strict positivity of `bootstrapConst` for nonnegative $\|\varphi\|_{L^\infty},
\|\psi\|_{L^\infty}$ (for all $\gamma, C_a \in \mathbb{R}$). -/
theorem bootstrapConst_pos (γ Ca : ℝ) {normPhiLinf normPsiLinf : ℝ}
    (hφ : 0 ≤ normPhiLinf) (hψ : 0 ≤ normPsiLinf) :
    0 < bootstrapConst γ Ca normPhiLinf normPsiLinf := by
  rw [bootstrapConst_def]
  exact mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    (mul_pos (riemannBoundConst_pos γ Ca) (initRiemannConst_pos γ hφ hψ))

private lemma soundSpeed_time_lip_on_slab {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ y : ℝ,
      |lagrangianSoundSpeed γ (u t y) - lagrangianSoundSpeed γ (u s y)| ≤ L * |t - s| := by
  obtain ⟨δ₁, hδ₁, hlo⟩ := hsol.exists_lower_bound
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hsol.isClassicalEulerDampedSolOn.exists_bound
  let Lc : ℝ := (γ + 1) / 2 * δ₁ ^ (-(γ + 3) / 2)
  have hLc_nn : 0 ≤ Lc :=
    mul_nonneg (div_nonneg (by linarith) two_pos.le) (Real.rpow_nonneg hδ₁.le _)
  refine ⟨Lc * M₀, mul_nonneg hLc_nn hM₀_nn, fun t ht s hs y ↦ ?_⟩
  have hlip_c : |lagrangianSoundSpeed γ (u t y) - lagrangianSoundSpeed γ (u s y)| ≤
      Lc * |u t y - u s y| := by
    have hmvt := (convex_Ici δ₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ hξ ↦ (hasDerivAt_lagrangianSoundSpeed (hδ₁.trans_le hξ)).hasDerivWithinAt)
      (fun ξ hξ ↦ by
        have hξ_pos : 0 < ξ := hδ₁.trans_le hξ
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
          abs_of_pos (by linarith : 0 < γ + 1), show |(2 : ℝ)| = 2 by norm_num,
          abs_of_pos (Real.rpow_pos_of_pos hξ_pos _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hδ₁ hξ (by linarith)) (div_nonneg (by linarith) two_pos.le))
      (hlo s hs y) (hlo t ht y)
    simpa only [Real.norm_eq_abs] using hmvt
  have hlip_u : |u t y - u s y| ≤ M₀ * |t - s| := by
    rcases eq_or_lt_of_le hsol.isClassicalEulerDampedSolOn.nonneg with rfl | hT_pos
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      simp
    · have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ ↦ hsol.isClassicalEulerDampedSolOn.hasDerivWithinAt_u_time hT_pos hτ y)
        (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using (hM₀ τ hτ y).2.2.1) hs ht
      simpa only [Real.norm_eq_abs] using hmvt
  calc |lagrangianSoundSpeed γ (u t y) - lagrangianSoundSpeed γ (u s y)|
    _ ≤ Lc * |u t y - u s y| := hlip_c
    _ ≤ Lc * (M₀ * |t - s|) := mul_le_mul_of_nonneg_left hlip_u hLc_nn
    _ = Lc * M₀ * |t - s| := by ring

private lemma exteriorDomainPlus_antitone {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (x₀ : ℝ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    exteriorDomainPlus γ u x₀ t ⊆ exteriorDomainPlus γ u x₀ s := by
  intro y hy
  rw [mem_exteriorDomainPlus_iff] at hy ⊢
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have hstep : charCurvePlus γ u 0 x₀ s ≤ charCurvePlus γ u 0 x₀ t := by
    rw [← charCurvePlus_comp hsol h0 ht hs x₀]
    exact charCurvePlus_le_self_of_le hsol hs.1 hst ht.2 _
  exact hstep.trans hy

private lemma exteriorDomainMinus_antitone {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (x₀ : ℝ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    exteriorDomainMinus γ u x₀ t ⊆ exteriorDomainMinus γ u x₀ s := by
  intro y hy
  rw [mem_exteriorDomainMinus_iff] at hy ⊢
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have hstep : charCurveMinus γ u 0 x₀ t ≤ charCurveMinus γ u 0 x₀ s := by
    rw [← charCurveMinus_comp hsol h0 ht hs x₀]
    exact self_le_charCurveMinus_of_le hsol hs.1 hst ht.2 _
  exact hy.trans hstep

private lemma soundSpeed_continuity_bootstrap {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    {D : ℝ → Set ℝ}
    (hD_anti : ∀ {s t}, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → D t ⊆ D s)
    (hinit : ∀ y ∈ D 0,
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u 0 y) ∧
        lagrangianSoundSpeed γ (u 0 y) ≤ 2 * lagrangianSoundSpeed γ 1)
    (hupgrade : ∀ T₁ ∈ Icc 0 T,
      (∀ τ ∈ Icc 0 T₁, ∀ y ∈ D τ,
        lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u τ y) ∧
          lagrangianSoundSpeed γ (u τ y) ≤ 4 * lagrangianSoundSpeed γ 1) →
      ∀ τ ∈ Icc 0 T₁, ∀ y ∈ D τ,
        lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u τ y) ∧
          lagrangianSoundSpeed γ (u τ y) ≤ 2 * lagrangianSoundSpeed γ 1) :
    ∀ τ ∈ Icc 0 T, ∀ y ∈ D τ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u τ y) ∧
        lagrangianSoundSpeed γ (u τ y) ≤ 4 * lagrangianSoundSpeed γ 1 := by
  have hT : 0 ≤ T := hsol.isClassicalEulerDampedSolOn.nonneg
  have hc1_pos : 0 < lagrangianSoundSpeed γ 1 := lagrangianSoundSpeed_pos one_pos
  obtain ⟨L, hL_nn, hlip⟩ := soundSpeed_time_lip_on_slab hγ hsol
  let S : Set ℝ := {t₁ ∈ Icc 0 T | ∀ τ ∈ Icc 0 t₁, ∀ y ∈ D τ,
    lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u τ y) ∧
      lagrangianSoundSpeed γ (u τ y) ≤ 4 * lagrangianSoundSpeed γ 1}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, fun τ hτ y hy ↦ by
    obtain rfl : τ = 0 := le_antisymm hτ.2 hτ.1
    have h0 := hinit y hy
    exact ⟨by linarith, by linarith⟩⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  let T₁ : ℝ := sSup S
  have hT₁_mem : T₁ ∈ Icc 0 T := ⟨le_csSup hS_bdd h0S, csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
  have hT₁_in_S : T₁ ∈ S := by
    refine ⟨hT₁_mem, fun τ hτ y hy ↦ ?_⟩
    rcases lt_or_eq_of_le hτ.2 with hlt | rfl
    · obtain ⟨s, hsS, hτs⟩ := exists_lt_of_lt_csSup hS_ne hlt
      exact hsS.2 τ ⟨hτ.1, hτs.le⟩ y hy
    · rcases eq_or_lt_of_le hT₁_mem.1 with h0eq | hT₁_pos
      · rw [← h0eq] at hy ⊢; exact h0S.2 0 ⟨le_rfl, le_rfl⟩ y hy
      · have h_close : ∀ ε > 0,
            lagrangianSoundSpeed γ 1 / 4 - ε ≤ lagrangianSoundSpeed γ (u T₁ y) ∧
              lagrangianSoundSpeed γ (u T₁ y) ≤ 4 * lagrangianSoundSpeed γ 1 + ε := by
          intro ε hε
          let δ : ℝ := min T₁ (ε / (L + 1))
          have hδ_pos : 0 < δ := lt_min hT₁_pos (div_pos hε (by linarith))
          obtain ⟨s, hsS, hs_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : T₁ - δ < T₁)
          have hs_le : s ≤ T₁ := le_csSup hS_bdd hsS
          have hy_s : y ∈ D s := hD_anti hsS.1 hT₁_mem hs_le hy
          have hs_b := hsS.2 s ⟨hsS.1.1, le_rfl⟩ y hy_s
          have hdiff : |lagrangianSoundSpeed γ (u T₁ y) - lagrangianSoundSpeed γ (u s y)| ≤ ε := by
            have hd := hlip T₁ hT₁_mem s hsS.1 y
            have hts : |T₁ - s| ≤ ε / (L + 1) := by
              rw [abs_of_nonneg (by linarith)]
              exact (by linarith : T₁ - s ≤ δ).trans (min_le_right _ _)
            calc |lagrangianSoundSpeed γ (u T₁ y) - lagrangianSoundSpeed γ (u s y)|
              _ ≤ L * |T₁ - s| := hd
              _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hts hL_nn
              _ ≤ (L + 1) * (ε / (L + 1)) := by gcongr; linarith
              _ = ε := by field_simp [(by linarith : (0 : ℝ) < L + 1).ne']
          obtain ⟨hlo_d, hhi_d⟩ := abs_le.mp hdiff
          exact ⟨by linarith, by linarith⟩
        exact ⟨le_of_forall_pos_le_add fun ε hε ↦ by linarith [(h_close ε hε).1],
          le_of_forall_pos_le_add fun ε hε ↦ (h_close ε hε).2⟩
  have hT₁_eq : T₁ = T := by
    by_contra hne
    have hT₁_lt : T₁ < T := lt_of_le_of_ne hT₁_mem.2 hne
    have hstrict := hupgrade T₁ hT₁_mem hT₁_in_S.2
    let η : ℝ := min ((T - T₁) / 2) (lagrangianSoundSpeed γ 1 / (4 * (L + 1)))
    have hη_pos : 0 < η :=
      lt_min (half_pos (sub_pos.mpr hT₁_lt)) (div_pos hc1_pos (by linarith))
    let T₂ : ℝ := T₁ + η
    have hη_le : η ≤ (T - T₁) / 2 := min_le_left _ _
    have hT₂_mem : T₂ ∈ Icc 0 T := ⟨by linarith [hT₁_mem.1], by linarith⟩
    have hT₂_in_S : T₂ ∈ S := by
      refine ⟨hT₂_mem, fun τ hτ y hy ↦ ?_⟩
      rcases le_or_gt τ T₁ with hle | hgt
      · exact hT₁_in_S.2 τ ⟨hτ.1, hle⟩ y hy
      · have hτ_mem : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hT₂_mem.2⟩
        have hy_T₁ : y ∈ D T₁ := hD_anti hT₁_mem hτ_mem hgt.le hy
        have hT₁_b := hstrict T₁ ⟨hT₁_mem.1, le_rfl⟩ y hy_T₁
        have hdiff : |lagrangianSoundSpeed γ (u τ y) - lagrangianSoundSpeed γ (u T₁ y)| ≤
            lagrangianSoundSpeed γ 1 / 4 := by
          have hd := hlip τ hτ_mem T₁ hT₁_mem y
          have hts : |τ - T₁| ≤ lagrangianSoundSpeed γ 1 / (4 * (L + 1)) := by
            rw [abs_of_nonneg (by linarith)]
            exact (by linarith [hτ.2] : τ - T₁ ≤ η).trans (min_le_right _ _)
          calc |lagrangianSoundSpeed γ (u τ y) - lagrangianSoundSpeed γ (u T₁ y)|
            _ ≤ L * |τ - T₁| := hd
            _ ≤ L * (lagrangianSoundSpeed γ 1 / (4 * (L + 1))) :=
                mul_le_mul_of_nonneg_left hts hL_nn
            _ ≤ (L + 1) * (lagrangianSoundSpeed γ 1 / (4 * (L + 1))) := by gcongr; linarith
            _ = lagrangianSoundSpeed γ 1 / 4 := by field_simp [(by linarith : (0 : ℝ) < L + 1).ne']
        obtain ⟨hlo_d, hhi_d⟩ := abs_le.mp hdiff
        exact ⟨by linarith, by linarith⟩
    have hle : T₂ ≤ T₁ := le_csSup hS_bdd hT₂_in_S
    linarith
  rw [hT₁_eq] at hT₁_in_S
  exact hT₁_in_S.2

private lemma state_bounds_of_riemann_small {γ u v δ : ℝ} (hγ : 1 < γ) (hu_pos : 0 < u)
    (hrs_le : |riemannR γ u v| + |riemannS γ u v| ≤ δ) (hδ : δ ≤ smallRiemannDelta γ) :
    lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ u ∧
      lagrangianSoundSpeed γ u ≤ 2 * lagrangianSoundSpeed γ 1 ∧
      u ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u - 1| ≤ smallRiemannLipConst γ * δ ∧
      |v| ≤ δ ∧
      |riemannR γ u v| + |riemannS γ u v| ≤ δ := by
  have hsm := hrs_le.trans hδ
  have hu_rec : specificVolumeOfRiemann γ (riemannR γ u v) (riemannS γ u v) = u :=
    specificVolumeOfRiemann_riemann hγ hu_pos v
  have hc := lagrangianSoundSpeed_bounds_of_abs_add_le_smallRiemannDelta hγ hsm
  have hu_icc := specificVolumeOfRiemann_mem_Icc_of_abs_add_le_smallRiemannDelta hγ hsm
  have hu_dev := abs_specificVolumeOfRiemann_sub_one_le_of_abs_add_le_smallRiemannDelta hγ hsm
  rw [hu_rec] at hc hu_icc hu_dev
  have hv_le : |v| ≤ δ := by
    have hv_eq : v = (riemannR γ u v + riemannS γ u v) / 2 := by
      linarith [riemannR_add_riemannS γ u v]
    rw [hv_eq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hadd := abs_add_le (riemannR γ u v) (riemannS γ u v)
    linarith [abs_nonneg (riemannR γ u v), abs_nonneg (riemannS γ u v)]
  exact ⟨hc.1, hc.2, hu_icc,
    hu_dev.trans (mul_le_mul_of_nonneg_left hrs_le (smallRiemannLipConst_pos γ).le), hv_le, hrs_le⟩

/-- Slab-independent right-exterior bootstrap estimates for small initial Riemann-invariant data:
whenever $x_0 \ge 0$ and $\Phi_{+, x_0}(0) \le \mathrm{smallInitRiemannDelta}\,\gamma\,C_a$, any
vacuum-separated classical Euler solution on $[0, T]$ obeys uniform sound-speed, specific-volume,
velocity, and Riemann-invariant bounds on $\Omega_{+, x_0}(t)$ for all $t \in [0, T]$. -/
theorem bootstrap_estimates_slab_plus_of_small_riemann_init {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hinit : riemannPhiPlus γ u v x₀ 0 ≤ smallInitRiemannDelta γ Ca) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ exteriorDomainPlus γ u x₀ t,
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
      lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧
      u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u t x - 1| ≤
        smallRiemannLipConst γ * (riemannBoundConst γ Ca * riemannPhiPlus γ u v x₀ 0) ∧
      |v t x| ≤ riemannBoundConst γ Ca * riemannPhiPlus γ u v x₀ 0 ∧
      |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
        riemannBoundConst γ Ca * riemannPhiPlus γ u v x₀ 0 := by
  have hC_pos := riemannBoundConst_pos γ Ca
  have hC_ge1 := one_le_riemannBoundConst γ ha.ca_nonneg
  have hδ_le : riemannBoundConst γ Ca * riemannPhiPlus γ u v x₀ 0 ≤ smallRiemannDelta γ := by
    calc riemannBoundConst γ Ca * riemannPhiPlus γ u v x₀ 0
      _ ≤ riemannBoundConst γ Ca * (smallRiemannDelta γ / riemannBoundConst γ Ca) :=
          mul_le_mul_of_nonneg_left hinit hC_pos.le
      _ = smallRiemannDelta γ := by field_simp [hC_pos.ne']
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have hbo1 : ∀ τ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ τ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u τ y) ∧
        lagrangianSoundSpeed γ (u τ y) ≤ 4 * lagrangianSoundSpeed γ 1 := by
    refine soundSpeed_continuity_bootstrap hγ hsol (exteriorDomainPlus_antitone hsol x₀)
      (fun y hy ↦ ?_) (fun T₁ hT₁ hloc τ hτ y hy ↦ ?_)
    · have hrs := (abs_riemannR_add_abs_riemannS_le_riemannPhiPlus hγ hsol h0_mem hy).trans
        (hinit.trans (div_le_self (smallRiemannDelta_pos hγ).le hC_ge1))
      have hb := state_bounds_of_riemann_small hγ (hsol.isClassicalEulerDampedSolOn.u_pos h0_mem y)
        hrs le_rfl
      exact ⟨hb.1, hb.2.1⟩
    · have hsub_sol := hsol.mono hT₁.1 hT₁.2
      have hΦ_le := riemannPhiPlus_le_on_exteriorDomainPlus hγ ha hsub_sol hx₀
        (fun σ hσ z hz ↦ (hloc σ hσ z hz).1) hτ
      have hrs := (abs_riemannR_add_abs_riemannS_le_riemannPhiPlus hγ hsub_sol hτ hy).trans hΦ_le
      have hb := state_bounds_of_riemann_small hγ
        (hsub_sol.isClassicalEulerDampedSolOn.u_pos hτ y) hrs hδ_le
      exact ⟨hb.1, hb.2.1⟩
  intro t ht x hx
  have hΦ_le := riemannPhiPlus_le_on_exteriorDomainPlus hγ ha hsol hx₀
    (fun σ hσ y hy ↦ (hbo1 σ hσ y hy).1) ht
  have hrs := (abs_riemannR_add_abs_riemannS_le_riemannPhiPlus hγ hsol ht hx).trans hΦ_le
  exact state_bounds_of_riemann_small hγ (hsol.isClassicalEulerDampedSolOn.u_pos ht x) hrs hδ_le

/-- Slab-independent left-exterior bootstrap estimates for small initial Riemann-invariant data:
whenever $x_0 \le 0$ and $\Phi_{-, x_0}(0) \le \mathrm{smallInitRiemannDelta}\,\gamma\,C_a$, any
vacuum-separated classical Euler solution on $[0, T]$ obeys uniform sound-speed, specific-volume,
velocity, and Riemann-invariant bounds on $\Omega_{-, x_0}(t)$ for all $t \in [0, T]$. -/
theorem bootstrap_estimates_slab_minus_of_small_riemann_init {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : x₀ ≤ 0)
    (hinit : riemannPhiMinus γ u v x₀ 0 ≤ smallInitRiemannDelta γ Ca) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ exteriorDomainMinus γ u x₀ t,
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
      lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧
      u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u t x - 1| ≤
        smallRiemannLipConst γ * (riemannBoundConst γ Ca * riemannPhiMinus γ u v x₀ 0) ∧
      |v t x| ≤ riemannBoundConst γ Ca * riemannPhiMinus γ u v x₀ 0 ∧
      |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
        riemannBoundConst γ Ca * riemannPhiMinus γ u v x₀ 0 := by
  have hC_pos := riemannBoundConst_pos γ Ca
  have hC_ge1 := one_le_riemannBoundConst γ ha.ca_nonneg
  have hδ_le : riemannBoundConst γ Ca * riemannPhiMinus γ u v x₀ 0 ≤ smallRiemannDelta γ := by
    calc riemannBoundConst γ Ca * riemannPhiMinus γ u v x₀ 0
      _ ≤ riemannBoundConst γ Ca * (smallRiemannDelta γ / riemannBoundConst γ Ca) :=
          mul_le_mul_of_nonneg_left hinit hC_pos.le
      _ = smallRiemannDelta γ := by field_simp [hC_pos.ne']
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have hbo1 : ∀ τ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ τ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u τ y) ∧
        lagrangianSoundSpeed γ (u τ y) ≤ 4 * lagrangianSoundSpeed γ 1 := by
    refine soundSpeed_continuity_bootstrap hγ hsol (exteriorDomainMinus_antitone hsol x₀)
      (fun y hy ↦ ?_) (fun T₁ hT₁ hloc τ hτ y hy ↦ ?_)
    · have hrs := (abs_riemannR_add_abs_riemannS_le_riemannPhiMinus hγ hsol h0_mem hy).trans
        (hinit.trans (div_le_self (smallRiemannDelta_pos hγ).le hC_ge1))
      have hb := state_bounds_of_riemann_small hγ (hsol.isClassicalEulerDampedSolOn.u_pos h0_mem y)
        hrs le_rfl
      exact ⟨hb.1, hb.2.1⟩
    · have hsub_sol := hsol.mono hT₁.1 hT₁.2
      have hΦ_le := riemannPhiMinus_le_on_exteriorDomainMinus hγ ha hsub_sol hx₀
        (fun σ hσ z hz ↦ (hloc σ hσ z hz).1) hτ
      have hrs := (abs_riemannR_add_abs_riemannS_le_riemannPhiMinus hγ hsub_sol hτ hy).trans hΦ_le
      have hb := state_bounds_of_riemann_small hγ
        (hsub_sol.isClassicalEulerDampedSolOn.u_pos hτ y) hrs hδ_le
      exact ⟨hb.1, hb.2.1⟩
  intro t ht x hx
  have hΦ_le := riemannPhiMinus_le_on_exteriorDomainMinus hγ ha hsol hx₀
    (fun σ hσ y hy ↦ (hbo1 σ hσ y hy).1) ht
  have hrs := (abs_riemannR_add_abs_riemannS_le_riemannPhiMinus hγ hsol ht hx).trans hΦ_le
  exact state_bounds_of_riemann_small hγ (hsol.isClassicalEulerDampedSolOn.u_pos ht x) hrs hδ_le

private lemma bootstrapEps0_le_initPerturbEps0 {γ Ca normPhiLinf normPsiLinf : ℝ}
    (hγ : 1 < γ) (hCa : 0 ≤ Ca) (hφ : 0 ≤ normPhiLinf) (hψ : 0 ≤ normPsiLinf) :
    bootstrapEps0 γ Ca normPhiLinf normPsiLinf ≤ initPerturbEps0 γ normPhiLinf normPsiLinf := by
  rw [bootstrapEps0_def, initPerturbEps0_def]
  refine min_le_min_left _ ?_
  have hC_ge1 := one_le_riemannBoundConst γ hCa
  have hI_pos := initRiemannConst_pos γ hφ hψ
  exact div_le_div_of_nonneg_left (smallRiemannDelta_pos hγ).le hI_pos
    (by nlinarith)

private lemma bootstrap_bounds_scale_of_perturbedInit {γ Ca ε normPhi normPsi Φ₀ u_val v_val : ℝ}
    (hφ : 0 ≤ normPhi) (hψ : 0 ≤ normPsi) (hε0 : 0 < ε)
    (hε : ε ≤ bootstrapEps0 γ Ca normPhi normPsi)
    (hΦ₀ : Φ₀ ≤ initRiemannConst γ normPhi normPsi * ε)
    (hb : Φ₀ ≤ smallInitRiemannDelta γ Ca →
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ u_val ∧
      lagrangianSoundSpeed γ u_val ≤ 2 * lagrangianSoundSpeed γ 1 ∧
      u_val ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u_val - 1| ≤ smallRiemannLipConst γ * (riemannBoundConst γ Ca * Φ₀) ∧
      |v_val| ≤ riemannBoundConst γ Ca * Φ₀ ∧
      |riemannR γ u_val v_val| + |riemannS γ u_val v_val| ≤ riemannBoundConst γ Ca * Φ₀) :
    lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ u_val ∧
    lagrangianSoundSpeed γ u_val ≤ 2 * lagrangianSoundSpeed γ 1 ∧
    u_val ∈ Icc (1 / 2 : ℝ) 2 ∧
    |u_val - 1| ≤ bootstrapConst γ Ca normPhi normPsi * ε ∧
    |v_val| ≤ bootstrapConst γ Ca normPhi normPsi * ε ∧
    |riemannR γ u_val v_val| + |riemannS γ u_val v_val| ≤
      bootstrapConst γ Ca normPhi normPsi * ε := by
  have hC_pos := riemannBoundConst_pos γ Ca
  have hI_pos := initRiemannConst_pos γ hφ hψ
  have hsmall : Φ₀ ≤ smallInitRiemannDelta γ Ca := by
    rw [smallInitRiemannDelta_def]
    refine hΦ₀.trans ?_
    calc initRiemannConst γ normPhi normPsi * ε
      _ ≤ initRiemannConst γ normPhi normPsi *
            (smallRiemannDelta γ / (riemannBoundConst γ Ca * initRiemannConst γ normPhi normPsi)) :=
          mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hI_pos.le
      _ = smallRiemannDelta γ / riemannBoundConst γ Ca := by field_simp [hI_pos.ne', hC_pos.ne']
  obtain ⟨hc1, hc2, hu_icc, hu_dev, hv_b, hrs_b⟩ := hb hsmall
  have hCI_nn : 0 ≤ riemannBoundConst γ Ca * initRiemannConst γ normPhi normPsi * ε := by
    positivity
  have hprod : riemannBoundConst γ Ca * Φ₀ ≤
      riemannBoundConst γ Ca * initRiemannConst γ normPhi normPsi * ε := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΦ₀ hC_pos.le
  have hprod_boot : riemannBoundConst γ Ca * Φ₀ ≤ bootstrapConst γ Ca normPhi normPsi * ε := by
    rw [bootstrapConst_def, mul_assoc]
    exact hprod.trans (le_mul_of_one_le_left hCI_nn (le_max_left _ _))
  refine ⟨hc1, hc2, hu_icc, ?_, hv_b.trans hprod_boot, hrs_b.trans hprod_boot⟩
  calc |u_val - 1|
    _ ≤ smallRiemannLipConst γ *
          (riemannBoundConst γ Ca * initRiemannConst γ normPhi normPsi * ε) :=
        hu_dev.trans (mul_le_mul_of_nonneg_left hprod (smallRiemannLipConst_pos γ).le)
    _ ≤ max 1 (smallRiemannLipConst γ) *
          (riemannBoundConst γ Ca * initRiemannConst γ normPhi normPsi * ε) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hCI_nn
    _ = bootstrapConst γ Ca normPhi normPsi * ε := by rw [bootstrapConst_def]; ring

/-- Slab-independent right-exterior bootstrap estimates for perturbed initial data
$(1 + \varepsilon\varphi, \varepsilon\psi)$ and any $x_0 \ge 0$ (covering both $x_0 > 0$ and
$x_0 = 0$). -/
theorem bootstrap_estimates_slab_plus {γ ε : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    {φ ψ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ exteriorDomainPlus γ u x₀ t,
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
      lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧
      u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u t x - 1| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
      |v t x| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
      |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
        bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε := by
  have hε_init := hε.trans
    (bootstrapEps0_le_initPerturbEps0 hγ ha.ca_nonneg (linfRealNorm_nonneg φ)
      (linfRealNorm_nonneg ψ))
  have hPhi0 := riemannPhiPlus_zero_le_of_perturbedInit hγ hφ hψ hε0 hε_init
    (funext hu.isClassicalEulerDampedSolOn.init_u) (funext hu.isClassicalEulerDampedSolOn.init_v) x₀
  exact fun t ht x hx ↦ bootstrap_bounds_scale_of_perturbedInit (linfRealNorm_nonneg φ)
    (linfRealNorm_nonneg ψ) hε0 hε hPhi0
    (fun hsm ↦ bootstrap_estimates_slab_plus_of_small_riemann_init hγ ha hu hx₀ hsm t ht x hx)

/-- Slab-independent left-exterior bootstrap estimates for perturbed initial data
$(1 + \varepsilon\varphi, \varepsilon\psi)$ and any $x_0 \le 0$ (covering both $x_0 < 0$ and
$x_0 = 0$). -/
theorem bootstrap_estimates_slab_minus {γ ε : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    {φ ψ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v)
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ exteriorDomainMinus γ u x₀ t,
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
      lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧
      u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u t x - 1| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
      |v t x| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
      |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
        bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε := by
  have hε_init := hε.trans
    (bootstrapEps0_le_initPerturbEps0 hγ ha.ca_nonneg (linfRealNorm_nonneg φ)
      (linfRealNorm_nonneg ψ))
  have hPhi0 := riemannPhiMinus_zero_le_of_perturbedInit hγ hφ hψ hε0 hε_init
    (funext hu.isClassicalEulerDampedSolOn.init_u) (funext hu.isClassicalEulerDampedSolOn.init_v) x₀
  exact fun t ht x hx ↦ bootstrap_bounds_scale_of_perturbedInit (linfRealNorm_nonneg φ)
    (linfRealNorm_nonneg ψ) hε0 hε hPhi0
    (fun hsm ↦ bootstrap_estimates_slab_minus_of_small_riemann_init hγ ha hu hx₀ hsm t ht x hx)

/-- Slab-independent two-sided exterior bootstrap estimates on $\Omega(t)$ for perturbed initial
data $(1 + \varepsilon\varphi, \varepsilon\psi)$. -/
theorem bootstrap_estimates_slab_zero {γ ε : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    {φ ψ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ exteriorDomain γ u t,
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
      lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧
      u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u t x - 1| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
      |v t x| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
      |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
        bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε := by
  intro t ht x hx
  rw [exteriorDomain_eq_union] at hx
  exact hx.elim
    (bootstrap_estimates_slab_plus hγ ha hφ hψ hε0 hε hu le_rfl t ht x)
    (bootstrap_estimates_slab_minus hγ ha hφ hψ hε0 hε hu le_rfl t ht x)

/-- Uniform pressure-derivative bound $|p'(u)| \le 2^{\gamma + 1}$ for $\gamma > 1$ and
$u \in [1/2, 2]$. -/
theorem abs_deriv_lagrangianPressure_le_of_mem_Icc {γ u : ℝ} (hγ : 1 < γ)
    (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
    |deriv (lagrangianPressure γ) u| ≤ (2 : ℝ) ^ (γ + 1) := by
  have hu_pos : 0 < u := by linarith [hu.1]
  rw [deriv_lagrangianPressure (by positivity) hu_pos, abs_neg,
    abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
  calc u ^ (-(γ + 1))
    _ ≤ (1 / 2 : ℝ) ^ (-(γ + 1)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1 (by linarith)
    _ = (2 : ℝ) ^ (γ + 1) := by
        rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_neg]

/-- Uniform pressure-derivative bound $|p'(u(t, x))| \le 2^{\gamma + 1}$ on the right exterior
acoustic domain $\Omega_{+, x_0}(t)$ ($x_0 \ge 0$). -/
theorem abs_deriv_lagrangianPressure_le_on_exteriorDomainPlus {γ ε : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} {φ ψ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ}
    (hx : x ∈ exteriorDomainPlus γ u x₀ t) :
    |deriv (lagrangianPressure γ) (u t x)| ≤ (2 : ℝ) ^ (γ + 1) :=
  abs_deriv_lagrangianPressure_le_of_mem_Icc hγ
    (bootstrap_estimates_slab_plus hγ ha hφ hψ hε0 hε hu hx₀ t ht x hx).2.2.1

/-- Uniform pressure-derivative bound $|p'(u(t, x))| \le 2^{\gamma + 1}$ on the left exterior
acoustic domain $\Omega_{-, x_0}(t)$ ($x_0 \le 0$). -/
theorem abs_deriv_lagrangianPressure_le_on_exteriorDomainMinus {γ ε : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} {φ ψ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v)
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ}
    (hx : x ∈ exteriorDomainMinus γ u x₀ t) :
    |deriv (lagrangianPressure γ) (u t x)| ≤ (2 : ℝ) ^ (γ + 1) :=
  abs_deriv_lagrangianPressure_le_of_mem_Icc hγ
    (bootstrap_estimates_slab_minus hγ ha hφ hψ hε0 hε hu hx₀ t ht x hx).2.2.1

/-- Uniform pressure-derivative bound $|p'(u(t, x))| \le 2^{\gamma + 1}$ on the two-sided exterior
acoustic domain $\Omega(t)$. -/
theorem abs_deriv_lagrangianPressure_le_on_exteriorDomain {γ ε : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} {φ ψ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ exteriorDomain γ u t) :
    |deriv (lagrangianPressure γ) (u t x)| ≤ (2 : ℝ) ^ (γ + 1) :=
  abs_deriv_lagrangianPressure_le_of_mem_Icc hγ
    (bootstrap_estimates_slab_zero hγ ha hφ hψ hε0 hε hu t ht x hx).2.2.1

end SlabBootstrap

/-! ### 3. Integral Riccati Blow-Up Comparison Lemma -/

section RiccatiBlowUpComparison

private lemma riccati_strict_subsolution {T A B a t₁ : ℝ} {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 T)) (hB : 0 < B)
    (hF_le : ∀ t ∈ Icc 0 T, F t ≤ -A - B * ∫ τ in (0 : ℝ)..t, (F τ) ^ 2)
    (ht₁ : t₁ ∈ Icc 0 T) (hABt₁ : A * B * t₁ < 1) (ha0 : 0 < a) (haA : a < A) :
    ∀ s ∈ Icc 0 t₁, a / (1 - a * B * s) < -F s := by
  let q : ℝ → ℝ := fun s ↦ a / (1 - a * B * s)
  have hden_pos : ∀ s ∈ Icc 0 t₁, 0 < 1 - a * B * s := fun s hs ↦ by
    have h1 : a * B * s ≤ A * B * t₁ :=
      calc a * B * s ≤ A * B * s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haA.le hB.le) hs.1
        _ ≤ A * B * t₁ := mul_le_mul_of_nonneg_left hs.2 (by nlinarith)
    linarith
  have hq_cont : ContinuousOn q (Icc 0 t₁) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun s hs ↦ (hden_pos s hs).ne'
  have hq_eq : ∀ s ∈ Icc 0 t₁, q s = a + B * ∫ τ in (0 : ℝ)..s, (q τ) ^ 2 := by
    intro s hs
    have hqd : ∀ τ ∈ uIcc (0 : ℝ) s, HasDerivAt q (B * (q τ) ^ 2) τ := by
      intro τ hτ; rw [uIcc_of_le hs.1] at hτ
      have hden : 1 - a * B * τ ≠ 0 := (hden_pos τ ⟨hτ.1, hτ.2.trans hs.2⟩).ne'
      have hd := ((((hasDerivAt_id τ).const_mul (a * B)).const_sub 1).inv hden).const_mul a
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
        simp [q, div_eq_mul_inv])).congr_deriv ?_
      dsimp only [q, id]; field_simp [hden]
    have hq_int : IntervalIntegrable (fun τ ↦ B * (q τ) ^ 2) volume 0 s :=
      ((continuousOn_const.mul (hq_cont.pow 2)).mono
        (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have hftc := integral_eq_sub_of_hasDerivAt hqd hq_int
    rw [intervalIntegral.integral_const_mul] at hftc
    have hq0 : q 0 = a := by simp [q]
    linarith
  by_contra hnot
  push Not at hnot
  let E : Set ℝ := Icc 0 t₁ ∩ (fun s ↦ q s + F s) ⁻¹' Ici 0
  have hE_ne : E.Nonempty := by
    obtain ⟨s, hs, hle⟩ := hnot
    exact ⟨s, hs, by change (0 : ℝ) ≤ q s + F s; linarith⟩
  have hh_cont : ContinuousOn (fun s ↦ q s + F s) (Icc 0 t₁) :=
    hq_cont.add (hF_cont.mono (Icc_subset_Icc_right ht₁.2))
  have hE_closed : IsClosed E :=
    hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hE_comp : IsCompact E := isCompact_Icc.of_isClosed_subset hE_closed (fun _ hs ↦ hs.1)
  obtain ⟨tStar, htStar_E, htStar_min⟩ := hE_comp.exists_isMinOn hE_ne continuousOn_id
  have htStar_le : -F tStar ≤ q tStar := by
    have h0 : (0 : ℝ) ≤ q tStar + F tStar := htStar_E.2
    linarith
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_E.1.1 with h0 | hpos
    · have hF0 := hF_le 0 ⟨le_rfl, ht₁.1.trans ht₁.2⟩
      simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at hF0
      have hq0 : q 0 = a := by simp [q]
      rw [← h0, hq0] at htStar_le
      linarith
    · exact hpos
  have hle_on : ∀ τ ∈ Icc 0 tStar, q τ ≤ -F τ := by
    intro τ hτ
    rcases lt_or_eq_of_le hτ.2 with hlt | hτ_eq
    · by_contra hgt; push Not at hgt
      have hτE : τ ∈ E :=
        ⟨⟨hτ.1, hτ.2.trans htStar_E.1.2⟩, by change (0 : ℝ) ≤ q τ + F τ; linarith⟩
      exact not_le_of_gt hlt (htStar_min hτE)
    · rw [hτ_eq]
      let u : ℕ → ℝ := fun n ↦ tStar * (1 - 1 / ((n : ℝ) + 2))
      have hu_mem : ∀ n : ℕ, u n ∈ Icc 0 t₁ := fun n ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hinv : 1 / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hinv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos one_pos hpos
        exact ⟨mul_nonneg htStar_pos.le (by linarith), by nlinarith [htStar_E.1.2]⟩
      have hu_lt : ∀ n : ℕ, u n < tStar := fun n ↦ by
        have hpos : 0 < 1 / ((n : ℝ) + 2) := div_pos one_pos (by positivity)
        dsimp only [u]; nlinarith
      have hu_le0 : ∀ n : ℕ, q (u n) + F (u n) ≤ 0 := fun n ↦ by
        by_contra hgt; push Not at hgt
        have hmem : u n ∈ E := ⟨hu_mem n, by change (0 : ℝ) ≤ q (u n) + F (u n); linarith⟩
        exact not_le_of_gt (hu_lt n) (htStar_min hmem)
      have hu_tend : Tendsto u atTop (𝓝[Icc 0 t₁] tStar) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hu_mem⟩
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [u] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul tStar
      have hlim : Tendsto (fun n ↦ q (u n) + F (u n)) atTop (𝓝 (q tStar + F tStar)) :=
        (hh_cont tStar htStar_E.1).tendsto.comp hu_tend
      have h0 : q tStar + F tStar ≤ 0 := le_of_tendsto hlim (Eventually.of_forall hu_le0)
      linarith
  have hsq_le : (∫ τ in (0 : ℝ)..tStar, (q τ) ^ 2) ≤ ∫ τ in (0 : ℝ)..tStar, (F τ) ^ 2 := by
    have hsub : uIcc 0 tStar ⊆ Icc 0 t₁ := by
      rw [uIcc_of_le htStar_pos.le]; exact Icc_subset_Icc_right htStar_E.1.2
    refine intervalIntegral.integral_mono_on htStar_pos.le
      ((hq_cont.pow 2).mono hsub).intervalIntegrable
      (((hF_cont.mono (Icc_subset_Icc_right ht₁.2)).pow 2).mono hsub).intervalIntegrable
      fun τ hτ ↦ ?_
    have hq_nn : 0 ≤ q τ := div_nonneg ha0.le (hden_pos τ ⟨hτ.1, hτ.2.trans htStar_E.1.2⟩).le
    have hτ_le := hle_on τ hτ
    nlinarith
  have hFstar := hF_le tStar ⟨htStar_E.1.1, htStar_E.1.2.trans ht₁.2⟩
  have hqstar := hq_eq tStar htStar_E.1
  nlinarith

/-- Scalar integral Riccati blow-up comparison theorem: if $F \in C([0, T])$ ($T \ge 0$) satisfies
$F(t) \le -A - B \int_0^t F(\tau)^2\,\mathrm{d}\tau$ with $A > 0$ and $B > 0$, then $A B T < 1$
and for all $t \in [0, T]$, $0 < 1 - A B t$ and $-F(t) \ge A / (1 - A B t)$. -/
theorem riccati_integral_blowup_bound {T A B : ℝ} {F : ℝ → ℝ}
    (hT : 0 ≤ T) (hF_cont : ContinuousOn F (Icc 0 T)) (hA : 0 < A) (hB : 0 < B)
    (hF_le : ∀ t ∈ Icc 0 T, F t ≤ -A - B * ∫ τ in (0 : ℝ)..t, (F τ) ^ 2) :
    A * B * T < 1 ∧
      ∀ t ∈ Icc 0 T, 0 < 1 - A * B * t ∧ A / (1 - A * B * t) ≤ -F t := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨by norm_num, fun t ht ↦ ?_⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    have hF0 := hF_le 0 ⟨le_rfl, le_rfl⟩
    simp only [intervalIntegral.integral_same, mul_zero, sub_zero, sub_zero, div_one] at hF0 ⊢
    exact ⟨zero_lt_one, by linarith⟩
  have h_pt : ∀ t ∈ Icc 0 T, A * B * t < 1 → A / (1 - A * B * t) ≤ -F t := by
    intro t ht hlt
    let a : ℕ → ℝ := fun n ↦ A * (1 - 1 / ((n : ℝ) + 2))
    have ha_tend : Tendsto a atTop (𝓝 A) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [a] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul A
    have hquot_tend : Tendsto (fun n ↦ a n / (1 - a n * B * t)) atTop
        (𝓝 (A / (1 - A * B * t))) :=
      ha_tend.div (tendsto_const_nhds.sub ((ha_tend.mul_const B).mul_const t)) (by linarith)
    refine le_of_tendsto hquot_tend (Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv_lt : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha0 : 0 < a n := mul_pos hA (by linarith)
    have haA : a n < A := by dsimp only [a]; nlinarith [div_pos one_pos hpos]
    exact (riccati_strict_subsolution hF_cont hB hF_le ht hlt ha0 haA t ⟨ht.1, le_rfl⟩).le
  have hABT : A * B * T < 1 := by
    by_contra hge; push Not at hge
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
    let M' : ℝ := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right M 0
    let tStar : ℝ := (A * B)⁻¹
    have htStar_pos : 0 < tStar := inv_pos.mpr (mul_pos hA hB)
    have htStar_le_T : tStar ≤ T := by
      calc tStar = tStar * 1 := (mul_one _).symm
        _ ≤ tStar * (A * B * T) := mul_le_mul_of_nonneg_left hge htStar_pos.le
        _ = T := by dsimp only [tStar]; field_simp [hA.ne', hB.ne']
    let δ : ℝ := min (tStar / 2) (1 / (2 * B * (M' + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos htStar_pos) (div_pos one_pos (by positivity))
    have hδ_le_half : δ ≤ tStar / 2 := min_le_left _ _
    have hδ_le_inv : δ ≤ 1 / (2 * B * (M' + 1)) := min_le_right _ _
    let t₀ : ℝ := tStar - δ
    have ht₀_mem : t₀ ∈ Icc 0 T := ⟨by linarith, by linarith⟩
    have hden_eq : 1 - A * B * t₀ = A * B * δ := by
      dsimp only [t₀, tStar]; field_simp [hA.ne', hB.ne']; ring
    have hABt₀ : A * B * t₀ < 1 := by linarith [mul_pos (mul_pos hA hB) hδ_pos]
    have hlo := h_pt t₀ ht₀_mem hABt₀
    rw [hden_eq, show A / (A * B * δ) = (B * δ)⁻¹ by field_simp [hA.ne', hB.ne', hδ_pos.ne']]
      at hlo
    have hinv_ge : 2 * (M' + 1) ≤ (B * δ)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (mul_pos hB hδ_pos)]
      calc B * δ ≤ B * (1 / (2 * B * (M' + 1))) := mul_le_mul_of_nonneg_left hδ_le_inv hB.le
        _ = (2 * (M' + 1))⁻¹ := by field_simp [hB.ne']
    have hF_abs : |F t₀| ≤ M' := by
      have hb := hM t₀ ht₀_mem; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left M 0)
    have hneg_le : -F t₀ ≤ M' := by linarith [(abs_le.mp hF_abs).1]
    linarith
  refine ⟨hABT, fun t ht ↦ ?_⟩
  have hlt : A * B * t < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 (mul_pos hA hB).le) hABT
  exact ⟨by linarith, h_pt t ht hlt⟩

end RiccatiBlowUpComparison

/-! ### 4. Characteristic Damping Bounds, Riccati Inequalities, and Slab Lifespan Bounds -/

section CharacteristicDampingAndBlowUp

private lemma continuousOn_deriv_halfSpace_space {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ a p.1 y) p.2) (Ici 0 ×ˢ univ) := by
  have huniq : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  refine ((ha.continuousOn_fderivWithin huniq le_rfl).clm_apply
    (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hdf := (ha.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ (p.1, y)) univ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ _ ↦ ⟨hp.1, mem_univ _⟩
  have hslice := hdf.comp_hasDerivWithinAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt hmap
  change HasDerivWithinAt (fun y ↦ a p.1 y) _ univ p.2 at hslice
  exact (hasDerivWithinAt_univ.mp hslice).deriv

private lemma continuousOn_derivWithin_halfSpace_time {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun s ↦ a s p.2) (Ici 0) p.1) (Ici 0 ×ˢ univ) := by
  have huniq : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  refine ((ha.continuousOn_fderivWithin huniq le_rfl).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  have hdf := (ha.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hmap : MapsTo (fun s : ℝ ↦ (s, p.2)) (Ici (0 : ℝ)) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hslice := hdf.comp_hasDerivWithinAt p.1
    ((hasDerivWithinAt_id p.1 (Ici (0 : ℝ))).prodMk
      (hasDerivWithinAt_const p.1 (Ici (0 : ℝ)) p.2)) hmap
  change HasDerivWithinAt (fun s ↦ a s p.2) _ (Ici 0) p.1 at hslice
  exact hslice.derivWithin (uniqueDiffOn_Ici 0 p.1 hp.1)

/-- Pointwise $L^\infty$ bound $|a(t, x)| \le C_a$ for every $(t, x) \in [0, \infty) \times
\mathbb{R}$ under `IsSeparatedDampingBound a a₁ a₂ Ca`, proved via the fundamental theorem of
calculus along the diagonal ray $s \mapsto (t + s, x + s)$ on $[0, 1]$. -/
theorem abs_damping_le_of_isSeparatedDampingBound {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |a t x| ≤ Ca := by
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1
  let ray : ℝ → ℝ × ℝ := fun s ↦ (t + s, x + s)
  have hray_cont : Continuous ray := (continuous_const.add continuous_id).prodMk
    (continuous_const.add continuous_id)
  have hray_maps : MapsTo ray (Icc (0 : ℝ) 1) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hs ↦ ⟨mem_Ici.mpr (by linarith [hs.1]), mem_univ _⟩
  let g : ℝ → ℝ := fun s ↦ a (t + s) (x + s)
  let g' : ℝ → ℝ := fun r ↦
    derivWithin (fun τ ↦ a τ (x + r)) (Ici 0) (t + r) + deriv (fun y ↦ a (t + r) y) (x + r)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ha_c1.continuousOn.comp hray_cont.continuousOn hray_maps
  have hat_cont : ContinuousOn (fun r ↦ derivWithin (fun τ ↦ a τ (x + r)) (Ici 0) (t + r))
      (Icc 0 1) :=
    (continuousOn_derivWithin_halfSpace_time ha_c1).comp hray_cont.continuousOn hray_maps
  have hax_cont : ContinuousOn (fun r ↦ deriv (fun y ↦ a (t + r) y) (x + r)) (Icc 0 1) :=
    (continuousOn_deriv_halfSpace_space ha_c1).comp hray_cont.continuousOn hray_maps
  have hg'_cont : ContinuousOn g' (Icc 0 1) := hat_cont.add hax_cont
  have hg_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' r) r := by
    intro r hr
    have hr_nn : 0 ≤ t + r := by linarith [hr.1]
    have hdf := (ha_c1.differentiableOn one_ne_zero (t + r, x + r) ⟨hr_nn, mem_univ _⟩)
      |>.hasFDerivWithinAt
    have hm1 : MapsTo (fun τ : ℝ ↦ (τ, x + r)) (Ici (0 : ℝ)) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      fun _ hτ ↦ ⟨hτ, mem_univ _⟩
    have h1 := hdf.comp_hasDerivWithinAt (t + r)
      ((hasDerivWithinAt_id (t + r) (Ici (0 : ℝ))).prodMk
        (hasDerivWithinAt_const (t + r) (Ici (0 : ℝ)) (x + r))) hm1
    change HasDerivWithinAt (fun τ ↦ a τ (x + r)) _ (Ici 0) (t + r) at h1
    have hm2 : MapsTo (fun y : ℝ ↦ (t + r, y)) univ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      fun _ _ ↦ ⟨hr_nn, mem_univ _⟩
    have h2 := hdf.comp_hasDerivWithinAt (x + r)
      ((hasDerivAt_const (x + r) (t + r)).prodMk (hasDerivAt_id (x + r))).hasDerivWithinAt hm2
    change HasDerivWithinAt (fun y ↦ a (t + r) y) _ univ (x + r) at h2
    have hd_ray : HasDerivWithinAt ray (1, 1) (Icc 0 1) r :=
      (((hasDerivAt_id r).const_add t).prodMk ((hasDerivAt_id r).const_add x)).hasDerivWithinAt
    have hchain := (hdf.comp_hasDerivWithinAt r hd_ray hray_maps).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
    refine hchain.congr_deriv ?_
    rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by simp, map_add,
      ← h1.derivWithin (uniqueDiffOn_Ici 0 (t + r) hr_nn), ← (hasDerivWithinAt_univ.mp h2).deriv]
  have hpt_s : ∀ s ∈ Icc (0 : ℝ) 1,
      |a t x| ≤ |g s| + ∫ r in (0 : ℝ)..1,
        (|derivWithin (fun τ ↦ a τ (x + r)) (Ici 0) (t + r)| +
          |deriv (fun y ↦ a (t + r) y) (x + r)|) := by
    intro s hs
    have hftc := integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hg_cont.mono (Icc_subset_Icc_right hs.2))
      (fun r hr ↦ hg_deriv r ⟨hr.1, hr.2.trans_le hs.2⟩)
      ((hg'_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2))
        |>.intervalIntegrable)
    have hg0 : g 0 = a t x := by simp [g]
    have hsub_eq : a t x = g s - ∫ r in (0 : ℝ)..s, g' r := by linarith
    have hint1 : |∫ r in (0 : ℝ)..s, g' r| ≤ ∫ r in (0 : ℝ)..s, |g' r| :=
      intervalIntegral.abs_integral_le_integral_abs hs.1
    have hint2 : (∫ r in (0 : ℝ)..s, |g' r|) ≤ ∫ r in (0 : ℝ)..1, |g' r| := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hg'_cont.abs.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2))
          |>.intervalIntegrable (μ := volume))
        ((hg'_cont.abs.mono (by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1))
          |>.intervalIntegrable (μ := volume))
      have hnn : 0 ≤ ∫ r in s..1, |g' r| :=
        intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ abs_nonneg _
      linarith
    have hint3 : (∫ r in (0 : ℝ)..1, |g' r|) ≤ ∫ r in (0 : ℝ)..1,
        (|derivWithin (fun τ ↦ a τ (x + r)) (Ici 0) (t + r)| +
          |deriv (fun y ↦ a (t + r) y) (x + r)|) :=
      intervalIntegral.integral_mono_on zero_le_one
        (hg'_cont.abs.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
        ((hat_cont.abs.add hax_cont.abs).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
        fun r _ ↦ abs_add_le _ _
    calc |a t x|
      _ = |g s - ∫ r in (0 : ℝ)..s, g' r| := by rw [hsub_eq]
      _ ≤ |g s| + |∫ r in (0 : ℝ)..s, g' r| := abs_sub _ _
      _ ≤ |g s| + ∫ r in (0 : ℝ)..1,
            (|derivWithin (fun τ ↦ a τ (x + r)) (Ici 0) (t + r)| +
              |deriv (fun y ↦ a (t + r) y) (x + r)|) := by linarith
  have havg : |a t x| ≤ ∫ s in (0 : ℝ)..1,
      (|g s| + |derivWithin (fun τ ↦ a τ (x + s)) (Ici 0) (t + s)| +
        |deriv (fun y ↦ a (t + s) y) (x + s)|) := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := volume))
      (((hg_cont.abs.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume)).add
        (intervalIntegrable_const (μ := volume))) hpt_s
    rw [intervalIntegral.integral_const, sub_zero, one_smul,
      intervalIntegral.integral_add
        ((hg_cont.abs.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume))
        (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, sub_zero, one_smul,
      ← intervalIntegral.integral_add
        ((hg_cont.abs.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume))
        (((hat_cont.abs.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume)).add
          ((hax_cont.abs.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume)))]
        at h1
    refine h1.trans_eq (integral_congr fun s _ ↦ by ring)
  have ha₁_cont : ContinuousOn (fun s ↦ a₁ (t + s)) (Icc 0 1) :=
    (isBoundedC1HalfLine_iff.mp ha.boundedC1HalfLine).1.continuousOn.comp
      (continuous_const.add continuous_id).continuousOn fun _ hs ↦ mem_Ici.mpr (by linarith [hs.1])
  have ha₂_cont : ContinuousOn (fun s ↦ a₂ (x + s)) (Icc 0 1) :=
    (ha.boundedC1Real.contDiff.continuous.comp (continuous_const.add continuous_id)).continuousOn
  have hmaj : (∫ s in (0 : ℝ)..1,
      (|g s| + |derivWithin (fun τ ↦ a τ (x + s)) (Ici 0) (t + s)| +
        |deriv (fun y ↦ a (t + s) y) (x + s)|)) ≤
      ∫ s in (0 : ℝ)..1, (a₁ (t + s) + a₂ (x + s)) :=
    intervalIntegral.integral_mono_on zero_le_one
      (((hg_cont.abs.add hat_cont.abs).add hax_cont.abs).mono
        (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      ((ha₁_cont.add ha₂_cont).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      fun s hs ↦ by linarith [ha.pointwise_bound (by linarith [hs.1] : 0 ≤ t + s) (x + s)]
  have hsplit : (∫ s in (0 : ℝ)..1, (a₁ (t + s) + a₂ (x + s))) =
      (∫ τ in t..(t + 1), a₁ τ) + (∫ y in x..(x + 1), a₂ y) := by
    rw [intervalIntegral.integral_add
        ((ha₁_cont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable)
        ((ha₂_cont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable),
      intervalIntegral.integral_comp_add_left a₁ t,
      intervalIntegral.integral_comp_add_left a₂ x, add_zero, add_zero]
  have h1_le : (∫ τ in t..(t + 1), a₁ τ) ≤ ∫ τ in Ici (0 : ℝ), a₁ τ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set ha.integrableOn_a₁
      (ae_restrict_of_forall_mem measurableSet_Ici fun _ hτ ↦ ha.a₁_nonneg (mem_Ici.mp hτ))
      (Eventually.of_forall fun _ hτ ↦ mem_Ici.mpr (by linarith [hτ.1]))
  have h2_le : (∫ y in x..(x + 1), a₂ y) ≤ ∫ y : ℝ, a₂ y := by
    calc (∫ y in x..(x + 1), a₂ y)
      _ = ∫ y in Ioc x (x + 1), a₂ y := intervalIntegral.integral_of_le (by linarith)
      _ ≤ ∫ y in univ, a₂ y := setIntegral_mono_set ha.integrable_a₂.integrableOn
          (Eventually.of_forall ha.a₂_nonneg) (Eventually.of_forall (subset_univ _))
      _ = ∫ y : ℝ, a₂ y := setIntegral_univ
  linarith [ha.integral_add_eq]

private lemma integral_a₂_curve_le_of_ftc {γ Ca t : ℝ} {a₂ Φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (ha₂_cont : Continuous a₂) (ha₂_nn : ∀ x : ℝ, 0 ≤ a₂ x) (ht0 : 0 ≤ t)
    (hΦ_cont : ContinuousOn Φ (Icc 0 t))
    (hc_cont : ContinuousOn (fun σ ↦ lagrangianSoundSpeed γ (u σ (Φ σ))) (Icc 0 t))
    (hc : ∀ σ ∈ Icc 0 t, lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ (Φ σ)))
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Icc 0 t))
    (hderiv : ∀ σ ∈ Ioo 0 t, HasDerivAt F (a₂ (Φ σ) * lagrangianSoundSpeed γ (u σ (Φ σ))) σ)
    (hspace_le : F t - F 0 ≤ Ca) :
    (∫ σ in (0 : ℝ)..t, a₂ (Φ σ)) ≤ 4 / lagrangianSoundSpeed γ 1 * Ca := by
  have hf_cont : ContinuousOn (fun σ ↦ a₂ (Φ σ)) (Icc 0 t) := ha₂_cont.comp_continuousOn hΦ_cont
  have hg_cont := hf_cont.mul hc_cont
  have hftc := integral_eq_sub_of_hasDerivAt_of_le ht0 hF_cont hderiv
    (hg_cont.mono (by rw [uIcc_of_le ht0])).intervalIntegrable
  have hmono : lagrangianSoundSpeed γ 1 / 4 * (∫ σ in (0 : ℝ)..t, a₂ (Φ σ)) ≤
      ∫ σ in (0 : ℝ)..t, a₂ (Φ σ) * lagrangianSoundSpeed γ (u σ (Φ σ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht0
      ((hf_cont.const_mul _).mono (by rw [uIcc_of_le ht0])).intervalIntegrable
      (hg_cont.mono (by rw [uIcc_of_le ht0])).intervalIntegrable
      fun σ hσ ↦ by have h1 := hc σ hσ; have h2 := ha₂_nn (Φ σ); nlinarith
  have hc1_pos : 0 < lagrangianSoundSpeed γ 1 := lagrangianSoundSpeed_pos one_pos
  have hle : lagrangianSoundSpeed γ 1 / 4 * (∫ σ in (0 : ℝ)..t, a₂ (Φ σ)) ≤ Ca :=
    hmono.trans (hftc.le.trans hspace_le)
  calc (∫ σ in (0 : ℝ)..t, a₂ (Φ σ))
    _ = 4 / lagrangianSoundSpeed γ 1 *
          (lagrangianSoundSpeed γ 1 / 4 * ∫ σ in (0 : ℝ)..t, a₂ (Φ σ)) := by
        field_simp [hc1_pos.ne']
    _ ≤ 4 / lagrangianSoundSpeed γ 1 * Ca :=
        mul_le_mul_of_nonneg_left hle (div_nonneg (by norm_num) hc1_pos.le)

private lemma integral_damping_derivs_along_curve {γ Ca t : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ Φ : ℝ → ℝ} (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (ht0 : 0 ≤ t)
    (hΦ_cont : ContinuousOn Φ (Icc 0 t))
    (ha₂_int : (∫ τ in (0 : ℝ)..t, a₂ (Φ τ)) ≤ 4 / lagrangianSoundSpeed γ 1 * Ca) :
    (∫ τ in (0 : ℝ)..t,
        (|a τ (Φ τ)| + |derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ| +
          |deriv (fun z ↦ a τ z) (Φ τ)|)) ≤
      (1 + 4 / lagrangianSoundSpeed γ 1) * Ca := by
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1
  have hpath : MapsTo (fun τ : ℝ ↦ (τ, Φ τ)) (Icc 0 t) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ hτ ↦ ⟨hτ.1, mem_univ _⟩
  have ha_cont : ContinuousOn (fun τ ↦ a τ (Φ τ)) (Icc 0 t) :=
    ha_c1.continuousOn.comp (continuousOn_id.prodMk hΦ_cont) hpath
  have hat_cont : ContinuousOn (fun τ ↦ derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ) (Icc 0 t) :=
    (continuousOn_derivWithin_halfSpace_time ha_c1).comp (continuousOn_id.prodMk hΦ_cont) hpath
  have hax_cont : ContinuousOn (fun τ ↦ deriv (fun z ↦ a τ z) (Φ τ)) (Icc 0 t) :=
    (continuousOn_deriv_halfSpace_space ha_c1).comp (continuousOn_id.prodMk hΦ_cont) hpath
  have ha₁_cont : ContinuousOn a₁ (Icc 0 t) :=
    (isBoundedC1HalfLine_iff.mp ha.boundedC1HalfLine).1.continuousOn.mono Icc_subset_Ici_self
  have ha₂_cont : ContinuousOn (fun τ ↦ a₂ (Φ τ)) (Icc 0 t) :=
    ha.boundedC1Real.contDiff.continuous.comp_continuousOn hΦ_cont
  have hle : (∫ τ in (0 : ℝ)..t,
      (|a τ (Φ τ)| + |derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ| +
        |deriv (fun z ↦ a τ z) (Φ τ)|)) ≤
      ∫ τ in (0 : ℝ)..t, (a₁ τ + a₂ (Φ τ)) :=
    intervalIntegral.integral_mono_on ht0
      (((ha_cont.abs.add hat_cont.abs).add hax_cont.abs).mono
        (by rw [uIcc_of_le ht0])).intervalIntegrable
      ((ha₁_cont.add ha₂_cont).mono (by rw [uIcc_of_le ht0])).intervalIntegrable
      fun τ hτ ↦ by linarith [ha.pointwise_bound hτ.1 (Φ τ)]
  rw [intervalIntegral.integral_add
      ((ha₁_cont.mono (by rw [uIcc_of_le ht0])).intervalIntegrable)
      ((ha₂_cont.mono (by rw [uIcc_of_le ht0])).intervalIntegrable)] at hle
  linarith [ha.intervalIntegral_time_le ht0]

/-- Uniform $L^1$ bound on $|a| + |a_t| + |a_x|$ along the forward characteristic
$x_+(\cdot; 0, x_0)$ under the regional sound-speed lower bound $c(1)/4 \le c(u)$ on
$\Omega_{+, x_0}$. -/
theorem integral_damping_derivs_charCurvePlus_le {γ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ}
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ τ in (0 : ℝ)..t,
        (|a τ (charCurvePlus γ u 0 x₀ τ)| +
          |derivWithin (fun s ↦ a s (charCurvePlus γ u 0 x₀ τ)) (Ici 0) τ| +
          |deriv (fun z ↦ a τ z) (charCurvePlus γ u 0 x₀ τ)|)) ≤
      (1 + 4 / lagrangianSoundSpeed γ 1) * Ca := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let Φ : ℝ → ℝ := charCurvePlus γ u 0 x₀
  have hΦ_cont : ContinuousOn Φ (Icc 0 t) := (continuousOn_charCurvePlus hsol h0 x₀).mono hsub
  have ha₂_cont : Continuous a₂ := ha.boundedC1Real.contDiff.continuous
  let A₂ : ℝ → ℝ := fun y ↦ ∫ ξ in (0 : ℝ)..y, a₂ ξ
  have hA₂_d : ∀ y : ℝ, HasDerivAt A₂ (a₂ y) y :=
    fun y ↦ (ha₂_cont.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hA₂_cont : Continuous A₂ :=
    (show Differentiable ℝ A₂ from fun y ↦ (hA₂_d y).differentiableAt).continuous
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := by
    rw [← DiagonalHyperbolic.spaceTimeSlab_def]; exact hcl.contDiffOn_u.continuousOn
  have ha₂_int : (∫ τ in (0 : ℝ)..t, a₂ (Φ τ)) ≤ 4 / lagrangianSoundSpeed γ 1 * Ca := by
    refine integral_a₂_curve_le_of_ftc ha₂_cont ha.a₂_nonneg ht.1 hΦ_cont
      ((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp
        (hu_cont.comp (continuousOn_id.prodMk hΦ_cont) fun _ hσ ↦ ⟨hsub hσ, mem_univ _⟩)
        fun σ hσ ↦ hcl.u_pos (hsub hσ) (Φ σ))
      (fun σ hσ ↦ hc_lo σ (hsub hσ) (Φ σ) (mem_exteriorDomainPlus_iff.mpr le_rfl))
      (hA₂_cont.comp_continuousOn hΦ_cont)
      (fun σ hσ ↦ (hA₂_d (Φ σ)).comp σ
        ((hasDerivWithinAt_charCurvePlus hsol h0 (Ioo_subset_Icc_self ⟨hσ.1, hσ.2.trans_le ht.2⟩)
          x₀).hasDerivAt (Icc_mem_nhds hσ.1 (hσ.2.trans_le ht.2)))) ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (ha₂_cont.intervalIntegrable (μ := volume) 0 (Φ 0))
      (ha₂_cont.intervalIntegrable (μ := volume) (Φ 0) (Φ t))
    have hdiff : A₂ (Φ t) - A₂ (Φ 0) = ∫ ξ in (Φ 0)..(Φ t), a₂ ξ := by
      dsimp only [A₂] at hadj ⊢; linarith
    change A₂ (Φ t) - A₂ (Φ 0) ≤ Ca
    rw [hdiff]
    have hle_pt : Φ 0 ≤ Φ t := by
      dsimp only [Φ]
      rw [← charCurvePlus_comp hsol h0 ht h0 x₀]
      exact charCurvePlus_le_self_of_le hsol le_rfl ht.1 ht.2 _
    exact ha.intervalIntegral_space_le hle_pt
  exact integral_damping_derivs_along_curve ha ht.1 hΦ_cont ha₂_int

/-- Uniform $L^1$ bound on $|a| + |a_t| + |a_x|$ along the backward characteristic
$x_-(\cdot; 0, x_0)$ under the regional sound-speed lower bound $c(1)/4 \le c(u)$ on
$\Omega_{-, x_0}$. -/
theorem integral_damping_derivs_charCurveMinus_le {γ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ}
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ τ in (0 : ℝ)..t,
        (|a τ (charCurveMinus γ u 0 x₀ τ)| +
          |derivWithin (fun s ↦ a s (charCurveMinus γ u 0 x₀ τ)) (Ici 0) τ| +
          |deriv (fun z ↦ a τ z) (charCurveMinus γ u 0 x₀ τ)|)) ≤
      (1 + 4 / lagrangianSoundSpeed γ 1) * Ca := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let Ψ : ℝ → ℝ := charCurveMinus γ u 0 x₀
  have hΨ_cont : ContinuousOn Ψ (Icc 0 t) := (continuousOn_charCurveMinus hsol h0 x₀).mono hsub
  have ha₂_cont : Continuous a₂ := ha.boundedC1Real.contDiff.continuous
  let A₂ : ℝ → ℝ := fun y ↦ ∫ ξ in (0 : ℝ)..y, a₂ ξ
  have hA₂_d : ∀ y : ℝ, HasDerivAt A₂ (a₂ y) y :=
    fun y ↦ (ha₂_cont.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hA₂_cont : Continuous A₂ :=
    (show Differentiable ℝ A₂ from fun y ↦ (hA₂_d y).differentiableAt).continuous
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := by
    rw [← DiagonalHyperbolic.spaceTimeSlab_def]; exact hcl.contDiffOn_u.continuousOn
  have ha₂_int : (∫ τ in (0 : ℝ)..t, a₂ (Ψ τ)) ≤ 4 / lagrangianSoundSpeed γ 1 * Ca := by
    refine integral_a₂_curve_le_of_ftc ha₂_cont ha.a₂_nonneg ht.1 hΨ_cont
      ((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp
        (hu_cont.comp (continuousOn_id.prodMk hΨ_cont) fun _ hσ ↦ ⟨hsub hσ, mem_univ _⟩)
        fun σ hσ ↦ hcl.u_pos (hsub hσ) (Ψ σ))
      (fun σ hσ ↦ hc_lo σ (hsub hσ) (Ψ σ) (mem_exteriorDomainMinus_iff.mpr le_rfl))
      (hA₂_cont.comp_continuousOn hΨ_cont).neg
      (fun σ hσ ↦ (((hA₂_d (Ψ σ)).comp σ
        ((hasDerivWithinAt_charCurveMinus hsol h0 (Ioo_subset_Icc_self ⟨hσ.1, hσ.2.trans_le ht.2⟩)
          x₀).hasDerivAt (Icc_mem_nhds hσ.1 (hσ.2.trans_le ht.2)))).neg).congr_deriv
        (by dsimp only [Ψ, id_eq]; ring)) ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (ha₂_cont.intervalIntegrable (μ := volume) 0 (Ψ t))
      (ha₂_cont.intervalIntegrable (μ := volume) (Ψ t) (Ψ 0))
    have hdiff : -A₂ (Ψ t) - -A₂ (Ψ 0) = ∫ ξ in (Ψ t)..(Ψ 0), a₂ ξ := by
      dsimp only [A₂] at hadj ⊢; linarith
    change -A₂ (Ψ t) - -A₂ (Ψ 0) ≤ Ca
    rw [hdiff]
    have hle_pt : Ψ t ≤ Ψ 0 := by
      dsimp only [Ψ]
      rw [← charCurveMinus_comp hsol h0 ht h0 x₀]
      exact self_le_charCurveMinus_of_le hsol le_rfl ht.1 ht.2 _
    exact ha.intervalIntegral_space_le hle_pt
  exact integral_damping_derivs_along_curve ha ht.1 hΨ_cont ha₂_int

end CharacteristicDampingAndBlowUp

end Papers.arxiv_2212_11072
