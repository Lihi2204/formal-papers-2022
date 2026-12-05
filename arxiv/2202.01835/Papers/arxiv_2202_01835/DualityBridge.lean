module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andreasson, Markus Kunze, "Static
   Solutions to the Spherically Symmetric Einstein–Vlasov System: A Particle Number–Casimir
   Approach", arXiv:2202.01835, https://arxiv.org/abs/2202.01835, DOI:
   https://doi.org/10.1137/22m1522887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2202_01835.KernelAsymptotics
public import Papers.arxiv_2202_01835.VariationalProblem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Papers.arxiv_2202_01835.SphericalPhaseSpace

/-!
# Phase-Fiber Legendre Duality Bridge and Minimizer Identification

This module proves the phase-fiber Legendre duality bridge for Håkan Andréasson and Markus Kunze,
*Static solutions to the spherically symmetric Einstein-Vlasov system: a particle-number-Casimir
approach* (arXiv:2202.01835), connecting the radial Casimir potential `\Psi(\varepsilon, r)` and
its Legendre--Fenchel transform `\hat{\Psi}(u, r)` to the singular kernel `G(\varepsilon)`, its
conjugate `\hat{G}`, the penalized Lagrangian infimum `\tilde{h}(r, a, \varepsilon)`, and the
constrained minimizer `\chi(\cdot, \cdot; r, a)` on `\Xi_r`. All results are proved under standard
Lean axioms.

## Main declarations

- **Radial and conjugate scaling**: `polytropicPsi_eq_mul_polytropicG`, `polytropicPsiConj`,
  `polytropicPsiConj_eq_mul_polytropicGConj`, `polytropicGConj_eq_mul_polytropicPsiConj`,
  `polytropicPsiConj_neg_density_eq_mul_polytropicGConj`, `polytropicPsiConj_neg_density`.
- **Extended penalized minimization and global concavity**: `chiStarLp_mem_xiSet_of_half_le`,
  `infLagrangianH_eq_of_half_le`, `infLagrangianH_eq_neg_mul_polytropicG_of_half_le`,
  `infLagrangianH_eq_neg_mul_polytropicG`, `bddBelow_image_lagrangianH_xiSet_all`,
  `infLagrangianH_le_lagrangianH`, `concaveOn_infLagrangianH`.
- **Constraint vanishing at the optimal multiplier**: `functionalF_chiStarLp_eq`,
  `hasDerivAt_infLagrangianH_eq_functionalF`, `functionalF_chiStarLp_epsStar`.
- **Dual maximization and attainment**: `polytropicGDerivInv_neg_density_eq_neg_polytropicZeta`,
  `polytropicGDerivInv_neg_density_mem_Icc`, `polytropicGDerivInv_neg_density_mem_Ico`,
  `isMaxOn_infLagrangianH_univ`, `infLagrangianH_lt_of_ne_Icc`, `infLagrangianH_lt_of_ne`,
  `infLagrangianH_zero_of_ge`, `sSup_infLagrangianH_Icc_eq_sSup_univ`,
  `infLagrangianH_at_epsStar_eq`.
- **Minimizer identification and Casimir energy identity**: `chiStarLp_eq_variationalChi`,
  `coeFn_variationalChi_eq_chiStar`, `mul_polytropicCalG_eq_functionalH_variationalChi`,
  `polytropicPsiConj_eq_functionalH_variationalChi`.

## Source correspondence

- Section 3 (, , lines 332--367):
  `polytropicPsi_eq_mul_polytropicG`, `polytropicPsiConj`,
  `polytropicPsiConj_eq_mul_polytropicGConj`, `polytropicGConj_eq_mul_polytropicPsiConj`,
  `polytropicPsiConj_neg_density`.
- Section 5, Lemma `\ref{abw2}` (, lines 1461--1492):
  `polytropicGDerivInv_neg_density_mem_Icc`, `infLagrangianH_eq_neg_mul_polytropicG`,
  `isMaxOn_infLagrangianH_univ`, `infLagrangianH_lt_of_ne_Icc`, `infLagrangianH_lt_of_ne`,
  `infLagrangianH_zero_of_ge`, `sSup_infLagrangianH_Icc_eq_sSup_univ`,
  `infLagrangianH_at_epsStar_eq`.
- Section 5, Lemma `\ref{abw3}` (lines 1494--1581):
  `functionalF_chiStarLp_eq`, `hasDerivAt_infLagrangianH_eq_functionalF`,
  `functionalF_chiStarLp_epsStar`.
- Section 5, Corollary `\ref{mbcor}` (, lines 1583--1614):
  `chiStarLp_eq_variationalChi`, `coeFn_variationalChi_eq_chiStar`.
- Section 5, Corollary `\ref{wolrel}` (lines 1616--1632):
  `mul_polytropicCalG_eq_functionalH_variationalChi`,
  `polytropicPsiConj_eq_functionalH_variationalChi`.

## Formalization Notes

None. Note that at the boundary density `a = 0`, the maximizer `\varepsilon_\ast = \alpha` is
unique on `[\alpha/\sqrt{2}, \alpha]` (`infLagrangianH_lt_of_ne_Icc`), while on `\mathbb{R}` every
`\varepsilon \ge \alpha` attains the supremum `0` (`infLagrangianH_zero_of_ge`); strict global
uniqueness over `\mathbb{R}` holds for `a > 0` (`infLagrangianH_lt_of_ne`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2202_01835

/-! ### Part 1: Radial Scaling and Conjugate Scaling -/

section Scaling

private lemma ereal_coe_mul_le_mul_left {c : ℝ} (hc : 0 < c) {x y : EReal} (h : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  induction x with
  | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact bot_le
  | top =>
    have hy : y = ⊤ := top_unique h
    rw [hy]
  | coe a =>
    induction y with
    | bot => exact absurd h (not_le.2 (EReal.bot_lt_coe a))
    | top => rw [EReal.coe_mul_top_of_pos hc]; exact le_top
    | coe b =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 h) hc.le

private lemma ereal_coe_mul_le_iff {c : ℝ} (hc : 0 < c) {x y : EReal} :
    (c : EReal) * x ≤ y ↔ x ≤ ((c⁻¹ : ℝ) : EReal) * y := by
  constructor
  · intro h
    have h' := ereal_coe_mul_le_mul_left (inv_pos.2 hc) h
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul] at h'
    exact h'
  · intro h
    have h' := ereal_coe_mul_le_mul_left hc h
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at h'
    exact h'

private lemma cutoffLegendre_const_mul {c : ℝ} (hc : 0 < c) (G : ℝ → ℝ) (u : ℝ) :
    cutoffLegendre (fun ε ↦ c * G ε) u = (c : EReal) * cutoffLegendre G (c⁻¹ * u) := by
  refine le_antisymm ?_ ((ereal_coe_mul_le_iff hc).2 ?_)
  · rw [cutoffLegendre_def]
    refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun ε ↦ ?_
    rw [LinearMap.mul_apply']
    rcases lt_or_ge 0 ε with hε | hε
    · rw [cutoffExt_of_pos hε, ← EReal.coe_sub,
        show ε * u - c * G ε = c * (ε * (c⁻¹ * u) - G ε) by field_simp [hc.ne'],
        EReal.coe_mul]
      refine ereal_coe_mul_le_mul_left hc ?_
      have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (cutoffExt G) ε (c⁻¹ * u)
      rw [LinearMap.mul_apply', cutoffExt_of_pos hε, ← EReal.coe_sub] at hle
      rwa [cutoffLegendre_def]
    · rw [cutoffExt_of_nonpos hε, EReal.sub_top]; exact bot_le
  · rw [cutoffLegendre_def]
    refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun ε ↦ ?_
    rw [LinearMap.mul_apply']
    rcases lt_or_ge 0 ε with hε | hε
    · rw [cutoffExt_of_pos hε, ← EReal.coe_sub,
        show ε * (c⁻¹ * u) - G ε = c⁻¹ * (ε * u - c * G ε) by field_simp [hc.ne'],
        EReal.coe_mul]
      refine ereal_coe_mul_le_mul_left (inv_pos.2 hc) ?_
      have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
        (cutoffExt (fun ε ↦ c * G ε)) ε u
      rw [LinearMap.mul_apply', cutoffExt_of_pos hε, ← EReal.coe_sub] at hle
      rwa [cutoffLegendre_def]
    · rw [cutoffExt_of_nonpos hε, EReal.sub_top]; exact bot_le

/-- Radial scaling identity `\Psi(\varepsilon, r) = \frac{4 r^2}{\sigma + 1} G(\varepsilon)` for
`\sigma > -1` and `r > 0`. -/
theorem polytropicPsi_eq_mul_polytropicG {σ : ℝ} (hσ : -1 < σ) (α ε : ℝ) {r : ℝ} (hr : 0 < r) :
    polytropicPsi σ α ε r = (4 * r ^ 2 / (σ + 1)) * polytropicG α σ ε := by
  rw [polytropicPsi_eq_radial_integral hσ α ε hr, polytropicG_def]

/-- Extended-real Legendre--Fenchel conjugate `\hat{\Psi}(u, r)` of `\varepsilon \mapsto
\Psi(\varepsilon, r)` extended by `\top` on `(-\infty, 0]`. -/
noncomputable def polytropicPsiConj (σ α r : ℝ) : ℝ → EReal :=
  cutoffLegendre (fun ε ↦ polytropicPsi σ α ε r)

theorem polytropicPsiConj_def (σ α r : ℝ) :
    polytropicPsiConj σ α r = cutoffLegendre (fun ε ↦ polytropicPsi σ α ε r) := (rfl)

/-- Conjugate scaling identity
`\hat{\Psi}(u, r) = \frac{4 r^2}{\sigma + 1} \hat{G}\bigl(\frac{\sigma + 1}{4 r^2} u\bigr)` for
`\sigma > -1` and `r > 0`. -/
theorem polytropicPsiConj_eq_mul_polytropicGConj {σ : ℝ} (hσ : -1 < σ) (α : ℝ) {r : ℝ}
    (hr : 0 < r) (u : ℝ) :
    polytropicPsiConj σ α r u =
      ((4 * r ^ 2 / (σ + 1) : ℝ) : EReal) *
        polytropicGConj α σ (((σ + 1) / (4 * r ^ 2)) * u) := by
  have hc : 0 < 4 * r ^ 2 / (σ + 1) := div_pos (by positivity) (by linarith)
  have hfun : (fun ε ↦ polytropicPsi σ α ε r) =
      fun ε ↦ (4 * r ^ 2 / (σ + 1)) * polytropicG α σ ε :=
    funext fun ε ↦ polytropicPsi_eq_mul_polytropicG hσ α ε hr
  rw [polytropicPsiConj_def, hfun, cutoffLegendre_const_mul hc, inv_div, polytropicGConj_def]

/-- Inverse conjugate scaling identity
`\hat{G}(u) = \frac{\sigma + 1}{4 r^2} \hat{\Psi}\bigl(\frac{4 r^2}{\sigma + 1} u, r\bigr)` for
`\sigma > -1` and `r > 0`. -/
theorem polytropicGConj_eq_mul_polytropicPsiConj {σ : ℝ} (hσ : -1 < σ) (α : ℝ) {r : ℝ}
    (hr : 0 < r) (u : ℝ) :
    polytropicGConj α σ u =
      (((σ + 1) / (4 * r ^ 2) : ℝ) : EReal) *
        polytropicPsiConj σ α r (((4 * r ^ 2) / (σ + 1)) * u) := by
  have hσ1 : σ + 1 ≠ 0 := by linarith
  have hr2 : 4 * r ^ 2 ≠ 0 := by positivity
  rw [polytropicPsiConj_eq_mul_polytropicGConj hσ α hr, ← mul_assoc, ← EReal.coe_mul,
    show ((σ + 1) / (4 * r ^ 2)) * (4 * r ^ 2 / (σ + 1)) = 1 by field_simp [hσ1, hr2],
    EReal.coe_one, one_mul,
    show ((σ + 1) / (4 * r ^ 2)) * ((4 * r ^ 2) / (σ + 1) * u) = u by field_simp [hσ1, hr2]]

/-- Evaluation of `\hat{\Psi}(-(r^2 / \pi) a, r)` in terms of `\hat{G}(-4 \pi \kappa a)` for
`\sigma > -1` and `r > 0`. -/
theorem polytropicPsiConj_neg_density_eq_mul_polytropicGConj {σ : ℝ} (hσ : -1 < σ) (α : ℝ) {r : ℝ}
    (hr : 0 < r) (a : ℝ) :
    polytropicPsiConj σ α r (-(r ^ 2 / Real.pi) * a) =
      ((4 * r ^ 2 / (σ + 1) : ℝ) : EReal) *
        polytropicGConj α σ (-(4 * Real.pi * casimirKappa σ * a)) := by
  rw [polytropicPsiConj_eq_mul_polytropicGConj hσ α hr]
  congr 2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrne : r ≠ 0 := hr.ne'
  rw [four_pi_mul_casimirKappa σ]
  field_simp [hpi, hrne]

/-- Real-valued evaluation
`\hat{\Psi}(-(r^2 / \pi) a, r) = \frac{4 r^2}{\sigma + 1} \mathcal{G}(4 \pi \kappa a)` for
`\alpha, \sigma, r > 0` and `a \ge 0`. -/
theorem polytropicPsiConj_neg_density {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (ha : 0 ≤ a) :
    polytropicPsiConj σ α r (-(r ^ 2 / Real.pi) * a) =
      (((4 * r ^ 2 / (σ + 1)) * polytropicCalG α σ (4 * Real.pi * casimirKappa σ * a) : ℝ) :
        EReal) := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hs : 0 ≤ 4 * Real.pi * casimirKappa σ * a :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (casimirKappa_pos (by linarith)).le) ha
  rw [polytropicPsiConj_neg_density_eq_mul_polytropicGConj (by linarith) α hr a,
    polytropicGConj_def, ← coe_cutoffCalG_of_nonneg hG hs, ← EReal.coe_mul, polytropicCalG_def]

end Scaling

/-! ### Part 2: Extended Penalized Minimization, Global Lower Bound, and Concavity -/

section ExtendedLagrangian

private lemma one_lt_sqrt_two_local : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt zero_le_one]; norm_num

private lemma sqrt_two_lt_two_local : Real.sqrt 2 < 2 :=
  (Real.sqrt_lt' two_pos).2 (by norm_num)

/-- For `\sigma, \alpha, r > 0` and `\alpha / 2 \le \varepsilon`,
`chiStarLp \sigma \alpha r \varepsilon` lies in `\Xi_r`. -/
theorem chiStarLp_mem_xiSet_of_half_le {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r)
    (hε : α / 2 ≤ ε) : chiStarLp σ α r ε ∈ xiSet σ r := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (half_pos hα) hε
  rw [mem_xiSet_iff]; refine ⟨?_, ?_⟩
  · filter_upwards [coeFn_chiStarLp hσ hα hr hε_pos] with p hp
    dsimp only [Pi.zero_apply]; rw [hp, chiStar_def]; exact polytropicPhi_nonneg _ _
  · filter_upwards [coeFn_chiStarLp hσ hα hr hε_pos] with p hp hge
    rw [hp, chiStar_def]
    have hprod : α ≤ ε * particleWeight r p := by
      calc α = (α / 2) * 2 := by ring
        _ ≤ ε * particleWeight r p := mul_le_mul hε hge zero_le_two hε_pos.le
    exact polytropicPhi_of_le_zero (by linarith) hσ

/-- Young lower bound `-\Psi(\varepsilon, r) - \varepsilon \frac{r^2}{\pi} a \le h(\chi)` on
`\Xi_r` for all `\varepsilon > 0`. -/
theorem neg_polytropicPsi_sub_le_lagrangianH_of_pos {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hr : 0 < r) (a : ℝ) (hε : 0 < ε) {χ : Lp ℝ (lpExp σ) phaseFiberMeasure}
    (hχ : χ ∈ xiSet σ r) :
    -polytropicPsi σ α ε r - ε * (r ^ 2 / Real.pi) * a ≤ lagrangianH σ α r a ε χ := by
  have hσ1 : -1 < σ := by linarith
  have hχ' := mem_xiSet_iff.1 hχ
  rw [lagrangianH_eq_integral_of_mem_xiSet hσ hr α a ε hχ, polytropicPsi_def, ← integral_neg]
  have hint_rhs : Integrable
      (fun p ↦ polytropicLegendreReal σ (χ p) - (α - ε * particleWeight r p) * χ p)
      phaseFiberMeasure :=
    ((integrable_functionalH_integrand_of_mem_xiSet hσ hr α hχ).add
      ((integrable_particleWeight_mul_of_mem_xiSet hσ hr hχ).const_mul ε)).congr (hχ'.1.mono
      fun p hp ↦ by dsimp only [Pi.zero_apply, Pi.add_apply] at hp ⊢; rw [max_eq_left hp]; ring)
  have hle_int : (∫ p, -polytropicPrimitive σ (α - ε * particleWeight r p) ∂phaseFiberMeasure) ≤
      ∫ p, (polytropicLegendreReal σ (χ p) - (α - ε * particleWeight r p) * χ p)
        ∂phaseFiberMeasure :=
    integral_mono_ae (integrable_polytropicPsi_integrand hσ1 hα hε hr).neg hint_rhs
      (hχ'.1.mono fun p hp ↦ neg_polytropicPrimitive_le_polytropicLegendreReal_sub hσ hp _)
  linarith

/-- Evaluation `h(\chi_\ast, r, a, \varepsilon) = -\Psi(\varepsilon, r) - \varepsilon
\frac{r^2}{\pi} a` for all `\alpha / 2 \le \varepsilon`. -/
theorem lagrangianH_chiStarLp_of_half_le {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r)
    (a : ℝ) (hε : α / 2 ≤ ε) :
    lagrangianH σ α r a ε (chiStarLp σ α r ε) =
      -polytropicPsi σ α ε r - ε * (r ^ 2 / Real.pi) * a := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (half_pos hα) hε
  rw [lagrangianH_eq_integral_of_mem_xiSet hσ hr α a ε
      (chiStarLp_mem_xiSet_of_half_le hσ hα hr hε),
    polytropicPsi_def, ← integral_neg]
  congr 1
  refine integral_congr_ae ((coeFn_chiStarLp hσ hα hr hε_pos).mono fun p hp ↦ ?_)
  dsimp only; rw [hp, chiStar_def, polytropicLegendreReal_polytropicPhi_sub hσ]

/-- Infimum evaluation `\tilde{h}(r, a, \varepsilon) = -\Psi(\varepsilon, r) - \varepsilon
\frac{r^2}{\pi} a` for all `\alpha / 2 \le \varepsilon`. -/
theorem infLagrangianH_eq_of_half_le {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r)
    (a : ℝ) (hε : α / 2 ≤ ε) :
    infLagrangianH σ α r a ε = -polytropicPsi σ α ε r - ε * (r ^ 2 / Real.pi) * a := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (half_pos hα) hε
  rw [infLagrangianH_def]
  refine IsLeast.csInf_eq
    ⟨⟨chiStarLp σ α r ε, chiStarLp_mem_xiSet_of_half_le hσ hα hr hε,
      lagrangianH_chiStarLp_of_half_le hσ hα hr a hε⟩, ?_⟩
  rintro _ ⟨_, hχ, rfl⟩
  exact neg_polytropicPsi_sub_le_lagrangianH_of_pos hσ hα hr a hε_pos hχ

/-- Kernel formula `\tilde{h}(r, a, \varepsilon) = -\frac{4 r^2}{\sigma + 1}
(G(\varepsilon) + 4 \pi \kappa a \varepsilon)` for `\alpha / 2 \le \varepsilon`. -/
theorem infLagrangianH_eq_neg_mul_polytropicG_of_half_le {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hr : 0 < r) (a : ℝ) (hε : α / 2 ≤ ε) :
    infLagrangianH σ α r a ε =
      -(4 * r ^ 2 / (σ + 1)) * (polytropicG α σ ε + 4 * Real.pi * casimirKappa σ * a * ε) := by
  rw [infLagrangianH_eq_of_half_le hσ hα hr a hε,
    polytropicPsi_eq_mul_polytropicG (by linarith) α ε hr,
    four_pi_mul_casimirKappa σ]
  have hσ1 : σ + 1 ≠ 0 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hσ1, hpi]
  ring

/-- Kernel formula `\tilde{h}(r, a, \varepsilon) = -\frac{4 r^2}{\sigma + 1}
(G(\varepsilon) + 4 \pi \kappa a \varepsilon)` for `\alpha / \sqrt{2} \le \varepsilon`. -/
theorem infLagrangianH_eq_neg_mul_polytropicG {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r)
    (a : ℝ) (hε : α / Real.sqrt 2 ≤ ε) :
    infLagrangianH σ α r a ε =
      -(4 * r ^ 2 / (σ + 1)) * (polytropicG α σ ε + 4 * Real.pi * casimirKappa σ * a * ε) := by
  have hhalf : α / 2 ≤ ε :=
    (div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.2 two_pos) sqrt_two_lt_two_local.le).trans hε
  exact infLagrangianH_eq_neg_mul_polytropicG_of_half_le hσ hα hr a hhalf

/-- For every `\varepsilon \in \mathbb{R}`, the image
`lagrangianH \sigma \alpha r a \varepsilon '' \Xi_r` is bounded below. -/
theorem bddBelow_image_lagrangianH_xiSet_all {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α a ε : ℝ) :
    BddBelow (lagrangianH σ α r a ε '' xiSet σ r) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ particleWeight r p < 2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ici.preimage measurable_snd).inter
      (isOpen_lt (continuous_particleWeight r) continuous_const).measurableSet
  have hS_fin : phaseFiberMeasure S < ⊤ := phaseFiberMeasure_particleWeight_lt_two_lt_top hr
  set M : ℝ := |α| + 2 * |ε|
  let g : ℝ × ℝ → ℝ := S.indicator fun _ ↦ -polytropicPrimitive σ M
  have hg_int : Integrable g phaseFiberMeasure :=
    (integrable_indicator_iff hS_meas).2 (integrableOn_const hS_fin.ne)
  refine ⟨(∫ p, g p ∂phaseFiberMeasure) - ε * (r ^ 2 / Real.pi) * a, ?_⟩
  rintro _ ⟨χ, hχ, rfl⟩
  have hχ' := mem_xiSet_iff.1 hχ
  rw [lagrangianH_eq_integral_of_mem_xiSet hσ hr α a ε hχ]
  have hint_rhs : Integrable
      (fun p ↦ polytropicLegendreReal σ (χ p) - (α - ε * particleWeight r p) * χ p)
      phaseFiberMeasure :=
    ((integrable_functionalH_integrand_of_mem_xiSet hσ hr α hχ).add
      ((integrable_particleWeight_mul_of_mem_xiSet hσ hr hχ).const_mul ε)).congr (hχ'.1.mono
      fun p hp ↦ by dsimp only [Pi.zero_apply, Pi.add_apply] at hp ⊢; rw [max_eq_left hp]; ring)
  have hle_int : (∫ p, g p ∂phaseFiberMeasure) ≤
      ∫ p, (polytropicLegendreReal σ (χ p) - (α - ε * particleWeight r p) * χ p)
        ∂phaseFiberMeasure := by
    refine integral_mono_ae hg_int hint_rhs ?_
    filter_upwards [ae_snd_nonneg_phaseFiberMeasure, hχ'.1, hχ'.2] with p hp2 hχ_nn hχ_zero
    dsimp only [Pi.zero_apply] at hχ_nn
    by_cases hpS : p ∈ S
    · dsimp only [g]; rw [Set.indicator_of_mem hpS]
      have hαε_le : α - ε * particleWeight r p ≤ M := by
        have h1 : α ≤ |α| := le_abs_self α
        have h2 : -(ε * particleWeight r p) ≤ |ε| * 2 := by
          calc -(ε * particleWeight r p) ≤ |ε * particleWeight r p| := neg_le_abs _
            _ = |ε| * particleWeight r p := by
                rw [abs_mul, abs_of_nonneg (particleWeight_nonneg r p)]
            _ ≤ |ε| * 2 := mul_le_mul_of_nonneg_left hpS.2.le (abs_nonneg ε)
        linarith
      have hsub : polytropicLegendreReal σ (χ p) - M * χ p ≤
          polytropicLegendreReal σ (χ p) - (α - ε * particleWeight r p) * χ p := by
        nlinarith
      exact (neg_polytropicPrimitive_le_polytropicLegendreReal_sub hσ hχ_nn M).trans hsub
    · dsimp only [g]; rw [Set.indicator_of_notMem hpS]
      have hge : 2 ≤ particleWeight r p := by
        by_contra hlt; push Not at hlt; exact hpS ⟨hp2, hlt⟩
      rw [hχ_zero hge, polytropicLegendreReal_zero hσ, mul_zero, sub_zero]
  linarith

/-- For every `\varepsilon \in \mathbb{R}` and `\chi \in \Xi_r`,
`\tilde{h}(r, a, \varepsilon) \le h(\chi, r, a, \varepsilon)`. -/
theorem infLagrangianH_le_lagrangianH {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α a ε : ℝ)
    {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} (hχ : χ ∈ xiSet σ r) :
    infLagrangianH σ α r a ε ≤ lagrangianH σ α r a ε χ := by
  rw [infLagrangianH_def]
  exact csInf_le (bddBelow_image_lagrangianH_xiSet_all hσ hr α a ε) ⟨χ, hχ, rfl⟩

/-- As the pointwise infimum of affine functions of `\varepsilon`,
`\varepsilon \mapsto \tilde{h}(r, a, \varepsilon)` is concave on `\mathbb{R}`. -/
theorem concaveOn_infLagrangianH {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α a : ℝ) :
    ConcaveOn ℝ Set.univ (infLagrangianH σ α r a) := by
  refine ⟨convex_univ, fun ε₁ _ ε₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  rw [infLagrangianH_def (ε := t₁ • ε₁ + t₂ • ε₂)]
  refine le_csInf (Set.Nonempty.image _ ⟨0, zero_mem_xiSet σ r⟩) ?_
  rintro _ ⟨χ, hχ, rfl⟩
  simp only [smul_eq_mul]
  have haff : lagrangianH σ α r a (t₁ * ε₁ + t₂ * ε₂) χ =
      t₁ * lagrangianH σ α r a ε₁ χ + t₂ * lagrangianH σ α r a ε₂ χ := by
    rw [lagrangianH_def, lagrangianH_def, lagrangianH_def]
    calc functionalH σ α χ + (t₁ * ε₁ + t₂ * ε₂) * functionalF σ r a χ
        = (t₁ + t₂) * functionalH σ α χ + (t₁ * ε₁ + t₂ * ε₂) * functionalF σ r a χ := by
            rw [hsum, one_mul]
      _ = t₁ * (functionalH σ α χ + ε₁ * functionalF σ r a χ) +
            t₂ * (functionalH σ α χ + ε₂ * functionalF σ r a χ) := by ring
  rw [haff]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (infLagrangianH_le_lagrangianH hσ hr α a ε₁ hχ) ht₁)
    (mul_le_mul_of_nonneg_left (infLagrangianH_le_lagrangianH hσ hr α a ε₂ hχ) ht₂)

end ExtendedLagrangian

/-! ### Part 3: Constraint Functional at `\chi_\ast` and Envelope Derivative -/

section ConstraintVanishing

/-- Explicit derivative identity
`F(\chi_\ast(\varepsilon), r, a) = -\frac{4 r^2}{\sigma + 1}(G'(\varepsilon) + 4 \pi \kappa a)`
for `\varepsilon \in (0, \alpha]`. -/
theorem functionalF_chiStarLp_eq {α σ r ε : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (hε : ε ∈ Set.Ioc 0 α) (a : ℝ) :
    functionalF σ r a (chiStarLp σ α r ε) =
      -(4 * r ^ 2 / (σ + 1)) *
        (deriv (polytropicG α σ) ε + 4 * Real.pi * casimirKappa σ * a) := by
  rw [functionalF_def]
  set I : ℝ := ∫ ξ in Set.Ioi (0 : ℝ),
    ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) * max (α - ε * Real.sqrt (1 + ξ ^ 2)) 0 ^ σ
  have hint_eq : (∫ p, particleWeight r p * chiStarLp σ α r ε p ∂phaseFiberMeasure) =
      ∫ p, particleWeight r p * chiStar σ α r ε p ∂phaseFiberMeasure := by
    refine integral_congr_ae ((coeFn_chiStarLp hσ hα hr hε.1).mono fun p hp ↦ ?_)
    dsimp only; rw [hp]
  have hk_cont : Continuous (fun u : ℝ ↦ u * polytropicPhi σ (α - ε * u)) :=
    continuous_id.mul ((continuous_polytropicPhi hσ).comp
      (continuous_const.sub (continuous_const.mul continuous_id)))
  have hrad : (∫ p, particleWeight r p * chiStar σ α r ε p ∂phaseFiberMeasure) =
      4 * r ^ 2 * I := by
    have hcomp := integral_comp_particleWeight hr hk_cont.aestronglyMeasurable
    have hfun : (fun p ↦ particleWeight r p * chiStar σ α r ε p) =
        fun p ↦ particleWeight r p * polytropicPhi σ (α - ε * particleWeight r p) :=
      funext fun p ↦ by rw [chiStar_def]
    rw [hfun, hcomp]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    rw [polytropicPhi_def]; ring
  have hderiv : deriv (polytropicG α σ) ε = -(σ + 1) * I :=
    deriv_polytropicG_eq_integral hα hσ hε
  have hσ1 : σ + 1 ≠ 0 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hint_eq, hrad, hderiv, four_pi_mul_casimirKappa σ]
  field_simp [hσ1, hpi]
  ring

/-- Envelope differentiation identity
`\frac{d}{d\varepsilon} \tilde{h}(r, a, \varepsilon) = F(\chi_\ast(\varepsilon), r, a)` on
`(\alpha / 2, \alpha)`. -/
theorem hasDerivAt_infLagrangianH_eq_functionalF {α σ r ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 < r) (a : ℝ) (hε : ε ∈ Set.Ioo (α / 2) α) :
    HasDerivAt (infLagrangianH σ α r a) (functionalF σ r a (chiStarLp σ α r ε)) ε := by
  have hε_pos : 0 < ε := lt_trans (half_pos hα) hε.1
  have hG_deriv : HasDerivAt (polytropicG α σ) (deriv (polytropicG α σ) ε) ε :=
    (hasDerivAt_polytropicG hα hσ hε_pos).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun x ↦ 4 * Real.pi * casimirKappa σ * a * x)
      (4 * Real.pi * casimirKappa σ * a) ε := by
    simpa only [mul_one] using (hasDerivAt_id' ε).const_mul (4 * Real.pi * casimirKappa σ * a)
  have hcomb : HasDerivAt
      (fun x ↦ -(4 * r ^ 2 / (σ + 1)) *
        (polytropicG α σ x + 4 * Real.pi * casimirKappa σ * a * x))
      (-(4 * r ^ 2 / (σ + 1)) *
        (deriv (polytropicG α σ) ε + 4 * Real.pi * casimirKappa σ * a)) ε :=
    (hG_deriv.add hlin).const_mul (-(4 * r ^ 2 / (σ + 1)))
  rw [← functionalF_chiStarLp_eq hα hσ hr ⟨hε_pos, hε.2.le⟩ a] at hcomb
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hε.1] with x hx
  exact infLagrangianH_eq_neg_mul_polytropicG_of_half_le hσ hα hr a hx.le

/-- Vanishing of the energy constraint `F(\chi_\ast(\varepsilon_\ast), r, a) = 0` at
`\varepsilon_\ast = (G')^{-1}(-4 \pi \kappa a)` for all `a \ge 0`. -/
theorem functionalF_chiStarLp_epsStar {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (ha : 0 ≤ a) :
    functionalF σ r a
      (chiStarLp σ α r (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a)))) = 0 := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hu : -(4 * Real.pi * casimirKappa σ * a) ≤ 0 :=
    neg_nonpos.2 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (casimirKappa_pos (by linarith)).le) ha)
  have hmem : polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a)) ∈ Set.Ioc 0 α := by
    rw [polytropicGDerivInv_def]; exact cutoffDerivInv_mem_Ioc hG hu
  rw [functionalF_chiStarLp_eq hα hσ hr hmem a, polytropicGDerivInv_def,
    deriv_cutoffDerivInv_eq hG hu, neg_add_cancel, mul_zero]

end ConstraintVanishing

/-! ### Part 4: Dual Maximization and Attainment Value -/

section DualMaximization

/-- Identification `(G')^{-1}(-4 \pi \kappa a) = -\zeta(a)` for `a \ge 0`. -/
theorem polytropicGDerivInv_neg_density_eq_neg_polytropicZeta {α σ a : ℝ} (hα : 0 < α)
    (hσ : 0 < σ) (ha : 0 ≤ a) :
    polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a)) = -polytropicZeta α σ a := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hs : 0 ≤ 4 * Real.pi * casimirKappa σ * a :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (casimirKappa_pos (by linarith)).le) ha
  rw [polytropicZeta_def, polytropicCalG_def, derivWithin_cutoffCalG_Ici hG hs, neg_neg,
    polytropicGDerivInv_def]

/-- Range inclusion `(G')^{-1}(-4 \pi \kappa a) \in [\alpha / \sqrt{2}, \alpha]` for
`0 \le a \le \mathrm{etaThreshold}(\alpha, \sigma)`. -/
theorem polytropicGDerivInv_neg_density_mem_Icc {α σ a : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a)) ∈
      Set.Icc (α / Real.sqrt 2) α := by
  rw [polytropicGDerivInv_neg_density_eq_neg_polytropicZeta hα hσ ha.1]
  exact neg_polytropicZeta_mem_Icc hα hσ ha

/-- Strict upper inclusion `(G')^{-1}(-4 \pi \kappa a) \in [\alpha / \sqrt{2}, \alpha)` for
`0 < a \le \mathrm{etaThreshold}(\alpha, \sigma)`. -/
theorem polytropicGDerivInv_neg_density_mem_Ico {α σ a : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (ha : a ∈ Set.Ioc 0 (etaThreshold α σ)) :
    polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a)) ∈
      Set.Ico (α / Real.sqrt 2) α := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hu : -(4 * Real.pi * casimirKappa σ * a) < 0 :=
    neg_lt_zero.2 (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (casimirKappa_pos (by linarith))) ha.1)
  refine ⟨(polytropicGDerivInv_neg_density_mem_Icc hα hσ ⟨ha.1.le, ha.2⟩).1, ?_⟩
  rw [polytropicGDerivInv_def]
  exact (cutoffDerivInv_mem_Ioo hG hu).2

/-- Global maximization of `\tilde{h}(r, a, \cdot)` over `\mathbb{R}` at
`\varepsilon_\ast = (G')^{-1}(-4 \pi \kappa a)` for
`a \in [0, \mathrm{etaThreshold}(\alpha, \sigma)]`. -/
theorem isMaxOn_infLagrangianH_univ {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    IsMaxOn (infLagrangianH σ α r a) Set.univ
      (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) := by
  set εs : ℝ := polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))
  have hmem : εs ∈ Set.Icc (α / Real.sqrt 2) α :=
    polytropicGDerivInv_neg_density_mem_Icc hα hσ ha
  have hχ_mem : chiStarLp σ α r εs ∈ xiSet σ r := chiStarLp_mem_xiSet hσ hα hr hmem.1
  have hF0 : functionalF σ r a (chiStarLp σ α r εs) = 0 :=
    functionalF_chiStarLp_epsStar hα hσ hr ha.1
  intro ε _
  calc infLagrangianH σ α r a ε
      ≤ lagrangianH σ α r a ε (chiStarLp σ α r εs) :=
        infLagrangianH_le_lagrangianH hσ hr α a ε hχ_mem
    _ = functionalH σ α (chiStarLp σ α r εs) := by
        rw [lagrangianH_def, hF0, mul_zero, add_zero]
    _ = lagrangianH σ α r a εs (chiStarLp σ α r εs) := by
        rw [lagrangianH_def, hF0, mul_zero, add_zero]
    _ = infLagrangianH σ α r a εs :=
        lagrangianH_chiStarLp_eq_infLagrangianH hσ hα hr a hmem.1

private lemma infLagrangianH_lt_of_half_le_ne {α σ r a ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 < r) (ha : a ∈ Set.Ioc 0 (etaThreshold α σ)) (hε : α / 2 ≤ ε)
    (hne : ε ≠ polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) :
    infLagrangianH σ α r a ε <
      infLagrangianH σ α r a (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  set u : ℝ := -(4 * Real.pi * casimirKappa σ * a)
  set εs : ℝ := polytropicGDerivInv α σ u
  have hu : u < 0 :=
    neg_lt_zero.2 (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (casimirKappa_pos (by linarith))) ha.1)
  have hε_pos : 0 < ε := lt_of_lt_of_le (half_pos hα) hε
  have hmem : εs ∈ Set.Icc (α / Real.sqrt 2) α :=
    polytropicGDerivInv_neg_density_mem_Icc hα hσ ⟨ha.1.le, ha.2⟩
  rw [infLagrangianH_eq_neg_mul_polytropicG_of_half_le hσ hα hr a hε,
    infLagrangianH_eq_neg_mul_polytropicG hσ hα hr a hmem.1]
  have hεs_def : εs = cutoffDerivInv α (polytropicG α σ) u :=
    congrFun (polytropicGDerivInv_def α σ) u
  have hle := mul_sub_le_cutoffDerivInv_mul_sub hG hu hε_pos
  have hne' : ε * u - polytropicG α σ ε ≠
      cutoffDerivInv α (polytropicG α σ) u * u -
        polytropicG α σ (cutoffDerivInv α (polytropicG α σ) u) := fun heq ↦
    hne (hεs_def ▸ (mul_sub_eq_cutoffDerivInv_mul_sub_iff hG hu hε_pos).1 heq)
  have hlt : ε * u - polytropicG α σ ε < εs * u - polytropicG α σ εs := by
    rw [hεs_def]; exact lt_of_le_of_ne hle hne'
  have hc : 0 < 4 * r ^ 2 / (σ + 1) := div_pos (by positivity) (by linarith)
  have hlt' : polytropicG α σ εs + 4 * Real.pi * casimirKappa σ * a * εs <
      polytropicG α σ ε + 4 * Real.pi * casimirKappa σ * a * ε := by
    dsimp only [u] at hlt; linarith
  nlinarith

/-- Strict uniqueness of the maximizer `\varepsilon_\ast` of `\tilde{h}(r, a, \cdot)` on
`[\alpha / \sqrt{2}, \alpha]` for all `a \in [0, \mathrm{etaThreshold}(\alpha, \sigma)]`. -/
theorem infLagrangianH_lt_of_ne_Icc {α σ r a ε : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) (hε : ε ∈ Set.Icc (α / Real.sqrt 2) α)
    (hne : ε ≠ polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) :
    infLagrangianH σ α r a ε <
      infLagrangianH σ α r a (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) := by
  rcases eq_or_lt_of_le ha.1 with rfl | hpos
  · have hεs : polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * 0)) = α := by
      rw [mul_zero, neg_zero, polytropicGDerivInv_def, cutoffDerivInv_of_nonneg le_rfl]
    rw [hεs] at hne ⊢
    have hε_lt : ε < α := lt_of_le_of_ne hε.2 hne
    have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 two_pos)) hε.1
    rw [infLagrangianH_eq_neg_mul_polytropicG hσ hα hr 0 hε.1,
      infLagrangianH_eq_neg_mul_polytropicG hσ hα hr 0
        (div_le_self hα.le one_lt_sqrt_two_local.le),
      polytropicG_of_ge hα (by linarith) le_rfl]
    have hG_pos : 0 < polytropicG α σ ε := polytropicG_pos hα (by linarith) ⟨hε_pos, hε_lt⟩
    have hc : 0 < 4 * r ^ 2 / (σ + 1) := div_pos (by positivity) (by linarith)
    nlinarith
  · have hhalf : α / 2 ≤ ε :=
      (div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.2 two_pos) sqrt_two_lt_two_local.le).trans
        hε.1
    exact infLagrangianH_lt_of_half_le_ne hα hσ hr ⟨hpos, ha.2⟩ hhalf hne

/-- Global strict uniqueness of the maximizer `\varepsilon_\ast` of `\tilde{h}(r, a, \cdot)` over
all of `\mathbb{R}` for `a \in (0, \mathrm{etaThreshold}(\alpha, \sigma)]`. -/
theorem infLagrangianH_lt_of_ne {α σ r a ε : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (ha : a ∈ Set.Ioc 0 (etaThreshold α σ))
    (hne : ε ≠ polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) :
    infLagrangianH σ α r a ε <
      infLagrangianH σ α r a (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) := by
  rcases le_or_gt (α / 2) ε with hge | hlt
  · exact infLagrangianH_lt_of_half_le_ne hα hσ hr ha hge hne
  · set εs : ℝ := polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))
    have hmem : εs ∈ Set.Icc (α / Real.sqrt 2) α :=
      polytropicGDerivInv_neg_density_mem_Icc hα hσ ⟨ha.1.le, ha.2⟩
    have hhalf_lt : α / 2 < εs :=
      lt_of_lt_of_le (div_lt_div_of_pos_left hα (Real.sqrt_pos.2 two_pos) sqrt_two_lt_two_local)
        hmem.1
    have hmid_lt : infLagrangianH σ α r a (α / 2) < infLagrangianH σ α r a εs :=
      infLagrangianH_lt_of_half_le_ne hα hσ hr ha le_rfl hhalf_lt.ne
    have hden : 0 < εs - ε := by linarith
    set t : ℝ := (εs - α / 2) / (εs - ε)
    set s : ℝ := (α / 2 - ε) / (εs - ε)
    have ht : 0 < t := div_pos (by linarith) hden
    have hs : 0 < s := div_pos (by linarith) hden
    have hsum : t + s = 1 := by dsimp only [t, s]; field_simp [hden.ne']; ring
    have hcomb : t • ε + s • εs = α / 2 := by
      simp only [smul_eq_mul]; dsimp only [t, s]; field_simp [hden.ne']; ring
    have hconc := (concaveOn_infLagrangianH hσ hr α a).2 (Set.mem_univ ε) (Set.mem_univ εs)
      ht.le hs.le hsum
    rw [hcomb] at hconc
    simp only [smul_eq_mul] at hconc
    by_contra! hle
    have h1 : infLagrangianH σ α r a εs ≤
        t * infLagrangianH σ α r a ε + s * infLagrangianH σ α r a εs := by
      calc infLagrangianH σ α r a εs
          = (t + s) * infLagrangianH σ α r a εs := by rw [hsum, one_mul]
        _ = t * infLagrangianH σ α r a εs + s * infLagrangianH σ α r a εs := by ring
        _ ≤ t * infLagrangianH σ α r a ε + s * infLagrangianH σ α r a εs :=
            add_le_add (mul_le_mul_of_nonneg_left hle ht.le) le_rfl
    linarith

/-- At zero density `a = 0`, `\tilde{h}(r, 0, \varepsilon) = 0` for every
`\varepsilon \ge \alpha`, so every `\varepsilon \ge \alpha` attains the global supremum `0`. -/
theorem infLagrangianH_zero_of_ge {α σ r ε : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (hε : α ≤ ε) : infLagrangianH σ α r 0 ε = 0 := by
  have hhalf : α / 2 ≤ ε := (half_le_self hα.le).trans hε
  rw [infLagrangianH_eq_neg_mul_polytropicG_of_half_le hσ hα hr 0 hhalf,
    polytropicG_of_ge hα (by linarith) hε]
  ring

/-- Supremum of `\tilde{h}(r, a, \cdot)` on `[\alpha / \sqrt{2}, \alpha]` equals its value at
`\varepsilon_\ast = (G')^{-1}(-4 \pi \kappa a)`. -/
theorem sSup_infLagrangianH_Icc_eq_infLagrangianH_epsStar {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 < r) (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    sSup (infLagrangianH σ α r a '' Set.Icc (α / Real.sqrt 2) α) =
      infLagrangianH σ α r a (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) := by
  refine IsGreatest.csSup_eq ⟨⟨_, polytropicGDerivInv_neg_density_mem_Icc hα hσ ha, rfl⟩, ?_⟩
  rintro _ ⟨ε, _, rfl⟩
  exact isMaxOn_infLagrangianH_univ hα hσ hr ha (Set.mem_univ ε)

/-- Global supremum of `\tilde{h}(r, a, \cdot)` over `\mathbb{R}` equals its value at
`\varepsilon_\ast = (G')^{-1}(-4 \pi \kappa a)`. -/
theorem infLagrangianH_epsStar_eq_sSup_range {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    infLagrangianH σ α r a (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) =
      sSup (Set.range (infLagrangianH σ α r a)) := by
  symm
  refine IsGreatest.csSup_eq ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨ε, rfl⟩
  exact isMaxOn_infLagrangianH_univ hα hσ hr ha (Set.mem_univ ε)

/-- Equivalence of the restricted and global suprema
`\sup_{\varepsilon \in [\alpha / \sqrt{2}, \alpha]} \tilde{h}(r, a, \varepsilon) =
\sup_{\varepsilon \in \mathbb{R}} \tilde{h}(r, a, \varepsilon)`. -/
theorem sSup_infLagrangianH_Icc_eq_sSup_univ {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    sSup (infLagrangianH σ α r a '' Set.Icc (α / Real.sqrt 2) α) =
      sSup (Set.range (infLagrangianH σ α r a)) :=
  (sSup_infLagrangianH_Icc_eq_infLagrangianH_epsStar hα hσ hr ha).trans
    (infLagrangianH_epsStar_eq_sSup_range hα hσ hr ha)

/-- Real-valued dual attainment
`\tilde{h}(r, a, \varepsilon_\ast) = \frac{4 r^2}{\sigma + 1} \mathcal{G}(4 \pi \kappa a)`. -/
theorem infLagrangianH_epsStar_eq_mul_polytropicCalG {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 < r) (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    infLagrangianH σ α r a (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) =
      (4 * r ^ 2 / (σ + 1)) * polytropicCalG α σ (4 * Real.pi * casimirKappa σ * a) := by
  have hmem := polytropicGDerivInv_neg_density_mem_Icc hα hσ ha
  have hs : 0 ≤ 4 * Real.pi * casimirKappa σ * a :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (casimirKappa_pos (by linarith)).le) ha.1
  rw [infLagrangianH_eq_neg_mul_polytropicG hσ hα hr a hmem.1, polytropicCalG_def,
    cutoffCalG_of_nonneg hs, polytropicGDerivInv_def]
  ring

/-- Extended-real dual attainment
`\tilde{h}(r, a, \varepsilon_\ast) = \hat{\Psi}(-(r^2 / \pi) a, r)`. -/
theorem coe_infLagrangianH_epsStar_eq_polytropicPsiConj {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 < r) (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    (infLagrangianH σ α r a (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) :
        EReal) =
      polytropicPsiConj σ α r (-(r ^ 2 / Real.pi) * a) := by
  rw [infLagrangianH_epsStar_eq_mul_polytropicCalG hα hσ hr ha,
    polytropicPsiConj_neg_density hα hσ hr ha.1]

/-- Extended-real dual attainment
`\tilde{h}(r, a, \varepsilon_\ast) = \frac{4 r^2}{\sigma + 1} \hat{G}(-4 \pi \kappa a)`. -/
theorem coe_infLagrangianH_epsStar_eq_mul_polytropicGConj {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 < r) (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    (infLagrangianH σ α r a (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) :
        EReal) =
      ((4 * r ^ 2 / (σ + 1) : ℝ) : EReal) *
        polytropicGConj α σ (-(4 * Real.pi * casimirKappa σ * a)) := by
  rw [coe_infLagrangianH_epsStar_eq_polytropicPsiConj hα hσ hr ha,
    polytropicPsiConj_neg_density_eq_mul_polytropicGConj (by linarith) α hr a]

/-- Bundled dual attainment identities for `\tilde{h}(r, a, \varepsilon_\ast)` expressing the
global supremum in terms of `\hat{\Psi}`, `\mathcal{G}`, and `\hat{G}`. -/
theorem infLagrangianH_at_epsStar_eq {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    let εs := polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))
    infLagrangianH σ α r a εs = sSup (Set.range (infLagrangianH σ α r a)) ∧
      (infLagrangianH σ α r a εs : EReal) = polytropicPsiConj σ α r (-(r ^ 2 / Real.pi) * a) ∧
      infLagrangianH σ α r a εs =
        (4 * r ^ 2 / (σ + 1)) * polytropicCalG α σ (4 * Real.pi * casimirKappa σ * a) ∧
      (infLagrangianH σ α r a εs : EReal) =
        ((4 * r ^ 2 / (σ + 1) : ℝ) : EReal) *
          polytropicGConj α σ (-(4 * Real.pi * casimirKappa σ * a)) :=
  ⟨infLagrangianH_epsStar_eq_sSup_range hα hσ hr ha,
    coe_infLagrangianH_epsStar_eq_polytropicPsiConj hα hσ hr ha,
    infLagrangianH_epsStar_eq_mul_polytropicCalG hα hσ hr ha,
    coe_infLagrangianH_epsStar_eq_mul_polytropicGConj hα hσ hr ha⟩

end DualMaximization

/-! ### Part 5: Minimizer Identification and Casimir Energy Identity -/

section MinimizerIdentification

/-- Exact identification `\chi_\ast(\cdot, \cdot; r, \varepsilon_\ast) = \chi(\cdot, \cdot; r, a)`
in `L^{1 + 1/\sigma}` for all `a \in [0, \mathrm{etaThreshold}(\alpha, \sigma)]`. -/
theorem chiStarLp_eq_variationalChi {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    chiStarLp σ α r (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) =
      variationalChi σ α r a := by
  set εs : ℝ := polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))
  have hmem : εs ∈ Set.Icc (α / Real.sqrt 2) α :=
    polytropicGDerivInv_neg_density_mem_Icc hα hσ ha
  have hF0 : functionalF σ r a (chiStarLp σ α r εs) = 0 :=
    functionalF_chiStarLp_epsStar hα hσ hr ha.1
  have hχ_c : chiStarLp σ α r εs ∈ xiConstraintSet σ r a :=
    mem_xiConstraintSet_iff.2 ⟨chiStarLp_mem_xiSet hσ hα hr hmem.1, hF0⟩
  refine eq_variationalChi_of_isMinOn hσ hr ha.1 hχ_c fun χ hχ ↦ ?_
  have hχ' := mem_xiConstraintSet_iff.1 hχ
  calc functionalH σ α (chiStarLp σ α r εs)
      = lagrangianH σ α r a εs (chiStarLp σ α r εs) := by
          rw [lagrangianH_def, hF0, mul_zero, add_zero]
    _ ≤ lagrangianH σ α r a εs χ := isMinOn_chiStarLp hσ hα hr a hmem.1 hχ'.1
    _ = functionalH σ α χ := by rw [lagrangianH_def, hχ'.2, mul_zero, add_zero]

/-- Almost-everywhere explicit formula `\chi(\cdot, \cdot; r, a) =_{\mathrm{a.e.}}
\chi_\ast(\cdot, \cdot; r, \varepsilon_\ast)` on the phase fiber for
`a \in [0, \mathrm{etaThreshold}(\alpha, \sigma)]`. -/
theorem coeFn_variationalChi_eq_chiStar {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    (variationalChi σ α r a : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure]
      chiStar σ α r (polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))) := by
  have hmem := polytropicGDerivInv_neg_density_mem_Icc hα hσ ha
  have hε_pos : 0 < polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a)) :=
    lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 two_pos)) hmem.1
  rw [← chiStarLp_eq_variationalChi hα hσ hr ha]
  exact coeFn_chiStarLp hσ hα hr hε_pos

/-- Real-valued Casimir energy identity
`\frac{4 r^2}{\sigma + 1} \mathcal{G}(4 \pi \kappa a) = H(\chi(\cdot, \cdot; r, a))` for
`a \in [0, \mathrm{etaThreshold}(\alpha, \sigma)]`. -/
theorem mul_polytropicCalG_eq_functionalH_variationalChi {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 < r) (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    (4 * r ^ 2 / (σ + 1)) * polytropicCalG α σ (4 * Real.pi * casimirKappa σ * a) =
      functionalH σ α (variationalChi σ α r a) := by
  set εs : ℝ := polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * a))
  have hmem := polytropicGDerivInv_neg_density_mem_Icc hα hσ ha
  calc (4 * r ^ 2 / (σ + 1)) * polytropicCalG α σ (4 * Real.pi * casimirKappa σ * a)
      = infLagrangianH σ α r a εs :=
        (infLagrangianH_epsStar_eq_mul_polytropicCalG hα hσ hr ha).symm
    _ = lagrangianH σ α r a εs (chiStarLp σ α r εs) :=
        (lagrangianH_chiStarLp_eq_infLagrangianH hσ hα hr a hmem.1).symm
    _ = lagrangianH σ α r a εs (variationalChi σ α r a) := by
        rw [chiStarLp_eq_variationalChi hα hσ hr ha]
    _ = functionalH σ α (variationalChi σ α r a) := by
        rw [lagrangianH_def, functionalF_variationalChi hσ hr α ha.1, mul_zero, add_zero]

/-- Extended-real Casimir energy identity
`\hat{\Psi}(-(r^2 / \pi) a, r) = H(\chi(\cdot, \cdot; r, a))` for
`a \in [0, \mathrm{etaThreshold}(\alpha, \sigma)]`. -/
theorem polytropicPsiConj_eq_functionalH_variationalChi {α σ r a : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 < r) (ha : a ∈ Set.Icc 0 (etaThreshold α σ)) :
    polytropicPsiConj σ α r (-(r ^ 2 / Real.pi) * a) =
      (functionalH σ α (variationalChi σ α r a) : EReal) := by
  rw [polytropicPsiConj_neg_density hα hσ hr ha.1,
    mul_polytropicCalG_eq_functionalH_variationalChi hα hσ hr ha]

end MinimizerIdentification

end Papers.arxiv_2202_01835
