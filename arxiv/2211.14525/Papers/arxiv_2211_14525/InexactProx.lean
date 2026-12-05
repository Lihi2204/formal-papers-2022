module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa Bednarczuk, Giovanni Bruccola, Gabriele Scrivanti, The Hung Tran, "Calculus rules for proximal
ε-subdifferentials and inexact proximity operators for weakly convex functions", arXiv:2211.14525v2
(2024-04-23), https://arxiv.org/abs/2211.14525. Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_14525.CalculusRules

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inexact Proximity Operators and Type-2 Subdifferential Characterizations

Formalization of the first half of Section 4 of
Bednarczuk–Bruccola–Scrivanti–Tran, *Calculus rules for proximal $\varepsilon$-subdifferentials and
inexact proximity operators for weakly convex functions* (`arXiv:2211.14525v2`), covering
$\varepsilon$-proximal points (`VariationalAnalysis.epsProxSet`), smoothness of the quadratic
penalty $\Vert\cdot - y\Vert^2 / (2\alpha)$, the Type-2 proximal $\varepsilon$-subdifferential
inclusion (Prop. 4, ), and exact, convex, and general-modulus equivalences
for `VariationalAnalysis.epsProxSet`.

## Main declarations

* `Papers.arxiv_2211_14525.hasLipschitzGrad_norm_sub_sq_div`:
  $(1 / \alpha)$-Lipschitz gradient of $x \mapsto \Vert x - y\Vert^2 / (2\alpha)$.
* `Papers.arxiv_2211_14525.smul_sub_mem_proxEpsSubdiff_of_mem_epsProxSet`:
  Type-2 proximal $\varepsilon$-subdifferential inclusion (Prop. 4, ,
  `\eqref{eq:eps:prox_inclusion:kruger}`).
* `Papers.arxiv_2211_14525.mem_proxEpsSubdiff_zero_of_isWeaklyConvexEReal`:
  exact ($\varepsilon = 0$) modulus sharpening for weakly convex functions.
* `Papers.arxiv_2211_14525.mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff`,
  `Papers.arxiv_2211_14525.mem_epsProxSet_iff_smul_sub_mem_proxEpsSubdiff`,
  `Papers.arxiv_2211_14525.mem_epsProxSet_iff_smul_sub_mem_proxEpsSubdiff_zero`:
  exact ($\varepsilon = 0$), general-modulus ($1 / (2\alpha)$), and convex ($\rho = 0$)
  characterizations of `VariationalAnalysis.epsProxSet`.

## Source correspondence

* Definition 8 (, `eccarx.tex` lines 716–726):
  `VariationalAnalysis.epsProxSet`.
* Proposition 4 (, `eccarx.tex` lines 731–766):
  `hasLipschitzGrad_norm_sub_sq_div`,
  `smul_sub_mem_proxEpsSubdiff_of_mem_epsProxSet`,
  `mem_proxEpsSubdiff_zero_of_isWeaklyConvexEReal`,
  `mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff`,
  `mem_epsProxSet_iff_smul_sub_mem_proxEpsSubdiff`,
  `mem_epsProxSet_iff_smul_sub_mem_proxEpsSubdiff_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2211_14525

/-! ### Smoothness, Type-2 inclusion, and equivalences -/

section Type2Approximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic function `x ↦ ‖x - y‖ ^ 2 / (2 * α)` (`α > 0`) has `(1 / α)`-Lipschitz
gradient `x ↦ α⁻¹ • (x - y)` on any real inner product space. -/
theorem hasLipschitzGrad_norm_sub_sq_div {α : ℝ} (hα : 0 < α) (y : H) :
    TauCeti.HasLipschitzGrad (1 / α) (fun x : H ↦ ‖x - y‖ ^ 2 / (2 * α))
      (fun x : H ↦ α⁻¹ • (x - y)) := by
  refine ⟨by positivity, fun x ↦ ?_, fun x z ↦ ?_⟩
  · have hsub : HasFDerivAt (fun w : H ↦ w - y) (ContinuousLinearMap.id ℝ H) x :=
      (hasFDerivAt_id x).sub_const y
    have hnorm : HasFDerivAt (fun w : H ↦ ‖w - y‖ ^ 2)
        ((2 • innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ H)) x := by
      simpa [Function.comp_def] using (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x hsub
    have hsmul : HasFDerivAt (fun w : H ↦ (2 * α)⁻¹ • ‖w - y‖ ^ 2)
        ((2 * α)⁻¹ • ((2 • innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ H))) x :=
      hnorm.const_smul (2 * α)⁻¹
    have heq : (fun w : H ↦ (2 * α)⁻¹ • ‖w - y‖ ^ 2) = fun w : H ↦ ‖w - y‖ ^ 2 / (2 * α) := by
      ext w
      simp [smul_eq_mul, div_eq_inv_mul]
    rw [heq] at hsmul
    refine hsmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
      real_inner_smul_left]
    norm_num
    field_simp [hα.ne']
  · rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα.le),
      one_div]

/-- **Type-2 proximal `ε`-subdifferential inclusion** (`Prop. 4`, ,
`\eqref{eq:eps:prox_inclusion:kruger}`): for `0 ≤ ρ` and `α > 0`,
`xε ∈ VariationalAnalysis.epsProxSet ε α f y` implies
`α⁻¹ • (y - xε) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2 + 1 / (2 * α)) ε f xε`. -/
theorem smul_sub_mem_proxEpsSubdiff_of_mem_epsProxSet {ρ α ε : ℝ} (hρ : 0 ≤ ρ)
    (hα : 0 < α) {f : H → EReal} {y xε : H}
    (hxε : xε ∈ VariationalAnalysis.epsProxSet ε α f y) :
    α⁻¹ • (y - xε) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2 + 1 / (2 * α)) ε f xε := by
  have hfermat : (0 : H) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) ε
      (fun z ↦ ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal) + f z) xε := by
    have hcrit := isEpsCritical_of_isEpsSolution (by positivity : 0 ≤ ρ / 2)
      (VariationalAnalysis.mem_epsProxSet_iff.1 hxε)
    rw [VariationalAnalysis.isEpsCritical_iff] at hcrit
    rwa [show (fun z ↦ ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal) + f z) =
      (fun z ↦ f z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) from funext fun z ↦ add_comm _ _]
  have hsum := proxEpsSubdiff_coe_add_subset_of_hasLipschitzGrad
    (hasLipschitzGrad_norm_sub_sq_div hα y) f ρ ε xε hfermat
  rcases hsum with ⟨_, ⟨rfl⟩, w, hw, hzero⟩
  dsimp only at hzero
  have hweq : w = α⁻¹ • (y - xε) := by
    calc w = -(α⁻¹ • (xε - y)) := eq_neg_of_add_eq_zero_right hzero
      _ = α⁻¹ • (y - xε) := by module
  rw [hweq] at hw
  rw [show ρ / 2 + 1 / (2 * α) = ρ / 2 + 1 / α / 2 by ring]
  exact hw

/-- **Exact (`ε = 0`) modulus sharpening for weakly convex functions**: if `f` never takes `⊥`,
satisfies `VariationalAnalysis.IsWeaklyConvexEReal ρ f`, and
`v ∈ VariationalAnalysis.proxEpsSubdiff C 0 f x₀` for any `C : ℝ`, then
`v ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) 0 f x₀`. -/
theorem mem_proxEpsSubdiff_zero_of_isWeaklyConvexEReal {ρ C : ℝ} {f : H → EReal}
    (hbot : ∀ x : H, f x ≠ ⊥) (hf : VariationalAnalysis.IsWeaklyConvexEReal ρ f) {x₀ v : H}
    (hv : v ∈ VariationalAnalysis.proxEpsSubdiff C 0 f x₀) :
    v ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2) 0 f x₀ := by
  refine ⟨hv.1, hv.2.1, fun x ↦ ?_⟩
  rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
  · rw [hx_top]; exact le_top
  have hx_bot : f x ≠ ⊥ := hbot x
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (f x₀).toReal + ⟪v, x - x₀⟫ - t * C * ‖x - x₀‖ ^ 2 ≤
        (f x).toReal + (1 - t) * (ρ / 2) * ‖x - x₀‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    set z : H := t • x + (1 - t) • x₀
    have hpara := hf.2 x x₀ t (1 - t) ht0.le (sub_nonneg.2 ht1.le) (add_sub_cancel t 1)
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hv.2.1 hv.1,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at hpara
    have hz_top : f z ≠ ⊤ := fun htop ↦ by
      rw [htop] at hpara
      exact EReal.coe_ne_top _ (top_le_iff.1 hpara)
    have hpara_real : (f z).toReal ≤ t * (f x).toReal + (1 - t) * (f x₀).toReal +
        t * (1 - t) * (ρ / 2) * ‖x - x₀‖ ^ 2 := by
      rw [← EReal.coe_toReal hz_top (hbot z), EReal.coe_le_coe_iff] at hpara
      exact hpara
    have hsub := toReal_add_sub_le_toReal_of_mem_proxEpsSubdiff hv hz_top
    have hz_diff : z - x₀ = t • (x - x₀) := by
      dsimp only [z]
      calc t • x + (1 - t) • x₀ - x₀
          = t • x + (1 - t) • x₀ - (t + (1 - t)) • x₀ := by rw [add_sub_cancel, one_smul]
        _ = t • (x - x₀) := by module
    rw [hz_diff, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht0.le, mul_pow, sub_zero] at hsub
    have hmul : t * ((f x₀).toReal + ⟪v, x - x₀⟫ - t * C * ‖x - x₀‖ ^ 2) ≤
        t * ((f x).toReal + (1 - t) * (ρ / 2) * ‖x - x₀‖ ^ 2) := by
      calc t * ((f x₀).toReal + ⟪v, x - x₀⟫ - t * C * ‖x - x₀‖ ^ 2)
          = (f x₀).toReal + (t * ⟪v, x - x₀⟫ - C * (t ^ 2 * ‖x - x₀‖ ^ 2)) -
              (1 - t) * (f x₀).toReal := by ring
        _ ≤ (f z).toReal - (1 - t) * (f x₀).toReal := by linarith
        _ ≤ t * (f x).toReal + (1 - t) * (f x₀).toReal +
              t * (1 - t) * (ρ / 2) * ‖x - x₀‖ ^ 2 - (1 - t) * (f x₀).toReal := by linarith
        _ = t * ((f x).toReal + (1 - t) * (ρ / 2) * ‖x - x₀‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul ht0
  have hlhs_tend : Tendsto
      (fun t : ℝ ↦ (f x₀).toReal + ⟪v, x - x₀⟫ - t * C * ‖x - x₀‖ ^ 2)
      (𝓝[>] 0) (𝓝 ((f x₀).toReal + ⟪v, x - x₀⟫)) := by
    have hcont : Continuous
        (fun t : ℝ ↦ (f x₀).toReal + ⟪v, x - x₀⟫ - t * C * ‖x - x₀‖ ^ 2) := by
      fun_prop
    simpa only [zero_mul, sub_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hrhs_tend : Tendsto
      (fun t : ℝ ↦ (f x).toReal + (1 - t) * (ρ / 2) * ‖x - x₀‖ ^ 2)
      (𝓝[>] 0) (𝓝 ((f x).toReal + (ρ / 2) * ‖x - x₀‖ ^ 2)) := by
    have hcont : Continuous
        (fun t : ℝ ↦ (f x).toReal + (1 - t) * (ρ / 2) * ‖x - x₀‖ ^ 2) := by
      fun_prop
    simpa only [sub_zero, one_mul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hev
  rw [← EReal.coe_toReal hv.2.1 hv.1, ← EReal.coe_toReal hx_top hx_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Exact (`ε = 0`) proximal-point equivalence**: for a `ρ`-weakly convex function `f` never
taking `⊥` and stepsize `α > 0` satisfying `ρ ≤ α⁻¹`,
`x₀ ∈ VariationalAnalysis.epsProxSet 0 α f y` iff
`α⁻¹ • (y - x₀) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2 + 1 / (2 * α)) 0 f x₀`. -/
theorem mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff {ρ α : ℝ} (hα : 0 < α)
    (hstep : ρ ≤ α⁻¹) {f : H → EReal} (hbot : ∀ x : H, f x ≠ ⊥)
    (hf : VariationalAnalysis.IsWeaklyConvexEReal ρ f) (y x₀ : H) :
    x₀ ∈ VariationalAnalysis.epsProxSet 0 α f y ↔
      α⁻¹ • (y - x₀) ∈ VariationalAnalysis.proxEpsSubdiff (ρ / 2 + 1 / (2 * α)) 0 f x₀ := by
  constructor
  · exact smul_sub_mem_proxEpsSubdiff_of_mem_epsProxSet hf.nonneg hα
  · intro hv
    have hv' := mem_proxEpsSubdiff_zero_of_isWeaklyConvexEReal hbot hf hv
    rw [VariationalAnalysis.mem_epsProxSet_iff, VariationalAnalysis.isEpsSolution_iff]
    refine ⟨EReal.add_ne_bot_iff.2 ⟨hv'.1, EReal.coe_ne_bot _⟩,
      EReal.add_ne_top hv'.2.1 (EReal.coe_ne_top _), fun x ↦ ?_⟩
    rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
    · rw [hx_top, EReal.top_add_coe, EReal.top_add_coe]; exact le_top
    have hx_bot := hbot x
    have hineq := toReal_add_sub_le_toReal_of_mem_proxEpsSubdiff hv' hx_top
    rw [real_inner_smul_left, real_inner_comm (x - x₀) (y - x₀), sub_zero] at hineq
    have hpol : ‖x - y‖ ^ 2 - ‖x₀ - y‖ ^ 2 =
        -2 * ⟪x - x₀, y - x₀⟫ + ‖x - x₀‖ ^ 2 := by
      rw [show x - y = (x - x₀) - (y - x₀) by abel,
        norm_sub_sq_real (x - x₀) (y - x₀), norm_sub_rev x₀ y]
      ring
    rw [← EReal.coe_toReal hv'.2.1 hv'.1, ← EReal.coe_toReal hx_top hx_bot,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff]
    have hcoef : 0 ≤ 1 / (2 * α) - ρ / 2 := by
      rw [show 1 / (2 * α) - ρ / 2 = (α⁻¹ - ρ) / 2 by field_simp [hα.ne']]
      exact div_nonneg (sub_nonneg.2 hstep) two_pos.le
    have hsq : 0 ≤ (1 / (2 * α) - ρ / 2) * ‖x - x₀‖ ^ 2 :=
      mul_nonneg hcoef (sq_nonneg _)
    have hid : ‖x - y‖ ^ 2 / (2 * α) - ‖x₀ - y‖ ^ 2 / (2 * α) =
        -(α⁻¹ * ⟪x - x₀, y - x₀⟫) + 1 / (2 * α) * ‖x - x₀‖ ^ 2 := by
      rw [← sub_div, hpol]
      field_simp [hα.ne']
    linarith

/-- **General-modulus `ε`-proximal-point equivalence**: for any `f : H → EReal`, `α > 0`, and
`ε : ℝ`, `xε ∈ VariationalAnalysis.epsProxSet ε α f y` iff
`α⁻¹ • (y - xε) ∈ VariationalAnalysis.proxEpsSubdiff (1 / (2 * α)) ε f xε`. -/
theorem mem_epsProxSet_iff_smul_sub_mem_proxEpsSubdiff {α : ℝ} (hα : 0 < α) (f : H → EReal)
    (ε : ℝ) (y xε : H) :
    xε ∈ VariationalAnalysis.epsProxSet ε α f y ↔
      α⁻¹ • (y - xε) ∈ VariationalAnalysis.proxEpsSubdiff (1 / (2 * α)) ε f xε := by
  simp only [VariationalAnalysis.mem_epsProxSet_iff, VariationalAnalysis.isEpsSolution_iff,
    VariationalAnalysis.mem_proxEpsSubdiff_iff, ne_eq, EReal.add_eq_bot_iff, EReal.coe_ne_bot,
    or_false, EReal.add_eq_top_iff, EReal.coe_ne_top, not_false_eq_true, and_true, and_false]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ forall_congr' fun x ↦ ?_
  induction f x using EReal.rec with
  | bot =>
    rw [EReal.bot_add, EReal.bot_add, le_bot_iff, le_bot_iff,
      ← EReal.coe_toReal htop hbot, ← EReal.coe_add, ← EReal.coe_add]
    simp only [EReal.coe_ne_bot]
  | top =>
    rw [EReal.top_add_coe, EReal.top_add_coe]
    exact ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩
  | coe s =>
    rw [← EReal.coe_toReal htop hbot]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_smul_left]
    rw [real_inner_comm (x - xε) (y - xε)]
    have hpol : ‖x - y‖ ^ 2 - ‖xε - y‖ ^ 2 = -2 * ⟪x - xε, y - xε⟫ + ‖x - xε‖ ^ 2 := by
      rw [show x - y = (x - xε) - (y - xε) by abel,
        norm_sub_sq_real (x - xε) (y - xε), norm_sub_rev xε y]
      ring
    have hid : ‖x - y‖ ^ 2 / (2 * α) - ‖xε - y‖ ^ 2 / (2 * α) =
        -(α⁻¹ * ⟪x - xε, y - xε⟫) + 1 / (2 * α) * ‖x - xε‖ ^ 2 := by
      rw [← sub_div, hpol]
      field_simp [hα.ne']
    constructor <;> intro h <;> linarith

/-- **Convex (`ρ = 0`) `ε`-proximal-point equivalence**: for any `f : H → EReal`, `α > 0`, and
`ε : ℝ`, `xε ∈ VariationalAnalysis.epsProxSet ε α f y` iff
`α⁻¹ • (y - xε) ∈ VariationalAnalysis.proxEpsSubdiff (0 / 2 + 1 / (2 * α)) ε f xε`. -/
theorem mem_epsProxSet_iff_smul_sub_mem_proxEpsSubdiff_zero {α : ℝ} (hα : 0 < α)
    (f : H → EReal) (ε : ℝ) (y xε : H) :
    xε ∈ VariationalAnalysis.epsProxSet ε α f y ↔
      α⁻¹ • (y - xε) ∈
        VariationalAnalysis.proxEpsSubdiff (0 / 2 + 1 / (2 * α)) ε f xε := by
  rw [zero_div, zero_add]
  exact mem_epsProxSet_iff_smul_sub_mem_proxEpsSubdiff hα f ε y xε

end Type2Approximation

end Papers.arxiv_2211_14525

end

end
