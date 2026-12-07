module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei N. Soklakov, "Information Geometry
   of Risks and Returns", arXiv:2206.08753 (v3), https://arxiv.org/abs/2206.08753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08753.Basic
public import Papers.arxiv_2206_08753.VariationalCore
public import PaperLib.InformationTheory.FDivergence.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hedging as Optimal Transfer and Pure Hedging via `φ`-Divergence

Formalization in Lean 4 under standard Lean axioms of Sections 5.1–5.2 and Appendices A.8.1 and
A.8.3–A.8.4 of Andrei N. Soklakov, *Information Geometry of Risks and Returns*
(`arXiv:2206.08753v3`, 2022): cost-optimal hedging via `c`-projection onto the zero-risk manifold,
pure hedging products via Csiszár `φ`-divergence minimization, bridge to
`InformationTheory.fDiv`, monotone-operator determination of the Lagrange multiplier sign and
payoff monotonicity direction, and the optimal value function monotonicity and envelope argument.

## Main declarations

- Cost-optimal hedging (`c`-projection): `transportCost`, `transportCost_def`,
  `transportCost_apply`, `transportCost_self`, `transportCost_nonneg`,
  `transportCost_eq_zero_iff`, `cProjMap`, `cProjMap_def`, `cProjMap_apply`,
  `cProjection_isMin_of_eulerLagrange`, `cProjection_unique_of_strictConvex`,
  `exists_lagrangeMultipliers_cProjection`, `cProjection_payoff_diff_eq`,
  `monotoneOn_cProjMap`, `antitoneOn_cProjMap`, `monotonic_cProjMap`.
- Pure hedging via `φ`-divergence: `phiDivergence`, `phiDivergence_def`, `phiDivergence_apply`,
  `phiDivergence_one`, `phiDivergence_nonneg`, `toReal_fDiv_impliedMeasure_eq_phiDivergence`,
  `pureHedgeMap`, `pureHedgeMap_def`, `pureHedgeMap_apply`, `pureHedge_isMin_of_eulerLagrange`,
  `pureHedge_unique_of_strictConvex`, `fDiv_impliedMeasure_le_of_eulerLagrange`,
  `fDiv_impliedMeasure_eq_of_strictConvex`, `exists_lagrangeMultipliers_pureHedge`,
  `pureHedge_eq_pureHedgeMap`.
- Lagrange multiplier sign, monotonicity direction, and optimal value function envelope:
  `mul_specificRisk_eq_integral_sub_mul_deriv_sub`, `pureHedge_mu_pos_of_risk_pos`,
  `pureHedge_mu_neg_of_risk_neg`, `strictMonoOn_pureHedgeMap_of_risk_pos`,
  `strictAntiOn_pureHedgeMap_of_risk_neg`, `pureHedge_eq_one_of_risk_zero`,
  `phiDivergence_eq_zero_iff_ae_eq_one`, `pureHedge_unconstrained_isMin_one`,
  `pureHedge_value_subgradient`, `pureHedge_value_subgradient_strict`,
  `pureHedge_value_hasDerivAt`, `pureHedge_value_strictMono_pos`,
  `pureHedge_value_strictAnti_neg`.

## Source correspondence

- Section 5.1 and Appendix A.8.1: `transportCost`, `cProjMap`,
  `cProjection_isMin_of_eulerLagrange`, `cProjection_unique_of_strictConvex`,
  `exists_lagrangeMultipliers_cProjection`, `cProjection_payoff_diff_eq`, `monotoneOn_cProjMap`,
  `antitoneOn_cProjMap`, `monotonic_cProjMap`.
- Section 5.2 and
  Appendix A.8.3:
  `phiDivergence`, `toReal_fDiv_impliedMeasure_eq_phiDivergence`, `pureHedgeMap`,
  `pureHedge_isMin_of_eulerLagrange`, `pureHedge_unique_of_strictConvex`,
  `fDiv_impliedMeasure_le_of_eulerLagrange`, `fDiv_impliedMeasure_eq_of_strictConvex`,
  `exists_lagrangeMultipliers_pureHedge`, `pureHedge_eq_pureHedgeMap`.
- Appendix A.8.4:
  `mul_specificRisk_eq_integral_sub_mul_deriv_sub`, `pureHedge_mu_pos_of_risk_pos`,
  `pureHedge_mu_neg_of_risk_neg`, `strictMonoOn_pureHedgeMap_of_risk_pos`,
  `strictAntiOn_pureHedgeMap_of_risk_neg`, `pureHedge_eq_one_of_risk_zero`,
  `phiDivergence_eq_zero_iff_ae_eq_one`, `pureHedge_unconstrained_isMin_one`,
  `pureHedge_value_subgradient`, `pureHedge_value_subgradient_strict`,
  `pureHedge_value_hasDerivAt`, `pureHedge_value_strictMono_pos`,
  `pureHedge_value_strictAnti_neg`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2206_08753

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_withDensity_ofReal_eq {μ m : Measure Ω} {p_m : Ω → ℝ}
    (hm : m = μ.withDensity (fun x ↦ ENNReal.ofReal (p_m x)))
    (hp_meas : AEMeasurable p_m μ) (hp_nonneg : ∀ᵐ x ∂μ, 0 ≤ p_m x) (g : Ω → ℝ) :
    ∫ x, g x ∂m = ∫ x, p_m x * g x ∂μ := by
  rw [hm, ← marketMeasure_def μ (fun _ ↦ p_m) 0]
  exact integral_marketMeasure μ (fun _ ↦ p_m) 0 hp_meas hp_nonneg g

private lemma integrable_mul_of_integrable_withDensity {μ m : Measure Ω} {p_m : Ω → ℝ}
    (hm : m = μ.withDensity (fun x ↦ ENNReal.ofReal (p_m x)))
    (hp_meas : AEMeasurable p_m μ) (hp_nonneg : ∀ᵐ x ∂μ, 0 ≤ p_m x)
    {g : Ω → ℝ} (hg : Integrable g m) :
    Integrable (fun x ↦ p_m x * g x) μ := by
  let p' : Ω → ℝ := hp_meas.mk p_m
  let g₀ : Ω → ℝ := hg.aestronglyMeasurable.mk g
  have hp_eq : (fun x ↦ ENNReal.ofReal (p_m x)) =ᵐ[μ] (fun x ↦ ENNReal.ofReal (p' x)) :=
    hp_meas.ae_eq_mk.mono fun x hx ↦ congrArg ENNReal.ofReal hx
  have hm' : m = μ.withDensity (fun x ↦ ENNReal.ofReal (p' x)) :=
    hm.trans (withDensity_congr_ae hp_eq)
  have hg_ae : g =ᵐ[m] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg_ae_μ : ∀ᵐ x ∂μ, ENNReal.ofReal (p' x) ≠ 0 → g x = g₀ x :=
    (ae_withDensity_iff' hp_meas.measurable_mk.ennreal_ofReal.aemeasurable).mp (hm' ▸ hg_ae)
  have hmul_ae : (fun x ↦ p_m x * g x) =ᵐ[μ] (fun x ↦ p' x * g₀ x) := by
    filter_upwards [hp_nonneg, hp_meas.ae_eq_mk, hg_ae_μ] with x hpx hpm hx
    have hpm' : p' x = p_m x := hpm.symm
    rcases eq_or_lt_of_le hpx with hp0 | hp_pos
    · rw [hpm', ← hp0, zero_mul, zero_mul]
    · have hp'_pos : 0 < p' x := by rwa [hpm']
      rw [hpm', hx (ENNReal.ofReal_ne_zero_iff.mpr hp'_pos)]
  have hmeas : AEStronglyMeasurable (fun x ↦ p' x * g₀ x) μ :=
    hp_meas.measurable_mk.aestronglyMeasurable.mul
      hg.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable
  refine ⟨hmeas.congr hmul_ae.symm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h_en_congr : (fun x ↦ ‖p_m x * g x‖ₑ) =ᵐ[μ] (fun x ↦ ‖p' x * g₀ x‖ₑ) :=
    hmul_ae.mono fun x hx ↦ congrArg (‖·‖ₑ) hx
  have hen_ae : (fun x ↦ ‖p' x * g₀ x‖ₑ) =ᵐ[μ]
      (fun x ↦ ENNReal.ofReal (p' x) * ‖g₀ x‖ₑ) := by
    filter_upwards [hp_nonneg, hp_meas.ae_eq_mk] with x hpx hpm
    have hpm' : p' x = p_m x := hpm.symm
    have hp'_nn : 0 ≤ p' x := by rwa [hpm']
    rw [eNorm_mul, Real.eNorm_eq_ofReal hp'_nn]
  rw [lintegral_congr_ae h_en_congr, lintegral_congr_ae hen_ae]
  have h_mul_fn : (fun x ↦ ENNReal.ofReal (p' x) * ‖g₀ x‖ₑ) =
      (fun x ↦ ENNReal.ofReal (p' x)) * (fun x ↦ ‖g₀ x‖ₑ) := rfl
  rw [h_mul_fn, ← lintegral_withDensity_eq_lintegral_mul₀'
    hp_meas.measurable_mk.ennreal_ofReal.aemeasurable
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm.aemeasurable, ← hm',
    lintegral_congr_ae (hg_ae.symm.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]
  exact hg.2

private lemma integral_mul_log_eq_of_specificRisk_eq {m : Measure Ω} {S H H' : Ω → ℝ} {r : ℝ}
    (hH_nn : ∀ᵐ x ∂m, 0 ≤ H x) (hH'_nn : ∀ᵐ x ∂m, 0 ≤ H' x)
    (hH_price : price m H = 1) (hH'_price : price m H' = 1)
    (hH_risk : specificRisk m S H = r) (hH'_risk : specificRisk m S H' = r) :
    ∫ x, Real.log (S x) * H' x ∂m = ∫ x, Real.log (S x) * H x ∂m := by
  have hH_int : Integrable H m := integrable_of_integral_eq_one hH_price
  have hH'_int : Integrable H' m := integrable_of_integral_eq_one hH'_price
  have h1 : ∫ x, Real.log (S x) ∂(impliedMeasure m H) =
      ∫ x, H x * Real.log (S x) ∂m := by
    rw [integral_impliedMeasure m hH_int.aemeasurable hH_nn, hH_price, div_one]
  have h2 : ∫ x, Real.log (S x) ∂(impliedMeasure m H') =
      ∫ x, H' x * Real.log (S x) ∂m := by
    rw [integral_impliedMeasure m hH'_int.aemeasurable hH'_nn, hH'_price, div_one]
  have h_eq : ∫ x, Real.log (S x) ∂(impliedMeasure m H') =
      ∫ x, Real.log (S x) ∂(impliedMeasure m H) := by
    have hr1 := hH_risk
    have hr2 := hH'_risk
    rw [specificRisk_apply, distRisk_apply] at hr1 hr2
    linarith
  simpa [mul_comm] using h2.symm.trans (h_eq.trans h1)

private lemma specificRisk_eq_of_integral_mul_log_eq {m : Measure Ω} {S H H' : Ω → ℝ} {r : ℝ}
    (hH_nn : ∀ᵐ x ∂m, 0 ≤ H x) (hH'_nn : ∀ᵐ x ∂m, 0 ≤ H' x)
    (hH_price : price m H = 1) (hH'_price : price m H' = 1)
    (hH_risk : specificRisk m S H = r)
    (h_eq : ∫ x, H' x * Real.log (S x) ∂m = ∫ x, H x * Real.log (S x) ∂m) :
    specificRisk m S H' = r := by
  have hH_int : Integrable H m := integrable_of_integral_eq_one hH_price
  have hH'_int : Integrable H' m := integrable_of_integral_eq_one hH'_price
  rw [specificRisk_apply, distRisk_apply,
    integral_impliedMeasure m hH'_int.aemeasurable hH'_nn, hH'_price, div_one, h_eq,
    ← div_one (∫ x, H x * Real.log (S x) ∂m), ← hH_price,
    ← integral_impliedMeasure m hH_int.aemeasurable hH_nn,
    ← distRisk_apply, ← specificRisk_apply, hH_risk]

private lemma strictMonoOn_invFunOn {f : ℝ → ℝ} {D : Set ℝ} (hf : StrictMonoOn f D) :
    StrictMonoOn (Function.invFunOn f D) (f '' D) := by
  intro b₁ hb₁ b₂ hb₂ hb
  by_contra! hle
  have hle_f := hf.monotoneOn (Function.invFunOn_mem hb₂) (Function.invFunOn_mem hb₁) hle
  rw [Function.invFunOn_eq hb₂, Function.invFunOn_eq hb₁] at hle_f
  exact not_lt_of_ge hle_f hb

end Helpers

/-! ### 1. Hedging as Optimal Transfer and `c`-Projection -/

section OptimalTransfer

variable {Ω : Type*}

/-- Local payoff-adjustment map `M_x(s) = (deriv (C x))⁻¹(lam_c + μ_c log s) / p_m(x)`
characterizing the `c`-projection onto the zero-risk manifold. -/
noncomputable def cProjMap (p_m : Ω → ℝ) (C : Ω → ℝ → ℝ) (lam_c μ_c : ℝ)
    (x : Ω) (s : ℝ) : ℝ :=
  Function.invFunOn (deriv (C x)) Set.univ (lam_c + μ_c * Real.log s) / p_m x

/-- Definitional unfolding of `cProjMap`. -/
theorem cProjMap_def (p_m : Ω → ℝ) (C : Ω → ℝ → ℝ) (lam_c μ_c : ℝ) (x : Ω) :
    cProjMap p_m C lam_c μ_c x = fun s ↦
      Function.invFunOn (deriv (C x)) Set.univ (lam_c + μ_c * Real.log s) / p_m x := rfl

/-- Evaluation formula for `cProjMap`. -/
@[simp, grind =]
theorem cProjMap_apply (p_m : Ω → ℝ) (C : Ω → ℝ → ℝ) (lam_c μ_c : ℝ) (x : Ω) (s : ℝ) :
    cProjMap p_m C lam_c μ_c x s =
      Function.invFunOn (deriv (C x)) Set.univ (lam_c + μ_c * Real.log s) / p_m x := rfl

/-- Inversion of the `c`-projection Euler–Lagrange equation expressing `F' x - F x` via
`cProjMap`. -/
theorem cProjection_payoff_diff_eq {p_m : Ω → ℝ} {C : Ω → ℝ → ℝ} {F F' S : Ω → ℝ}
    {lam_c μ_c : ℝ} {x : Ω} (hStrict : StrictMono (deriv (C x))) (hp_ne : p_m x ≠ 0)
    (hEL : deriv (C x) ((F' x - F x) * p_m x) = lam_c + μ_c * Real.log (S x)) :
    F' x - F x = cProjMap p_m C lam_c μ_c x (S x) := by
  rw [cProjMap_apply, ← hEL,
    (hStrict.strictMonoOn Set.univ).injOn.leftInvOn_invFunOn (Set.mem_univ _),
    mul_div_cancel_right₀ _ hp_ne]

/-- Monotonicity of `s ↦ cProjMap p_m C lam_c μ_c x s` when `0 < p_m x`,
`StrictMono (deriv (C x))`, and `0 ≤ μ_c`. -/
theorem monotoneOn_cProjMap {p_m : Ω → ℝ} {C : Ω → ℝ → ℝ} {lam_c μ_c : ℝ} {x : Ω}
    (hp_pos : 0 < p_m x) (hStrict : StrictMono (deriv (C x))) (hμ : 0 ≤ μ_c) :
    MonotoneOn (cProjMap p_m C lam_c μ_c x)
      {s | 0 < s ∧ lam_c + μ_c * Real.log s ∈ Set.range (deriv (C x))} := by
  intro s₁ hs₁ s₂ hs₂ hs
  rw [cProjMap_apply, cProjMap_apply]
  refine div_le_div_of_nonneg_right ?_ hp_pos.le
  exact (strictMonoOn_invFunOn (hStrict.strictMonoOn Set.univ)).monotoneOn
    (Set.image_univ.symm ▸ hs₁.2) (Set.image_univ.symm ▸ hs₂.2)
    (add_le_add_right (mul_le_mul_of_nonneg_left (Real.log_le_log hs₁.1 hs) hμ) lam_c)

/-- Antitonicity of `s ↦ cProjMap p_m C lam_c μ_c x s` when `0 < p_m x`,
`StrictMono (deriv (C x))`, and `μ_c ≤ 0`. -/
theorem antitoneOn_cProjMap {p_m : Ω → ℝ} {C : Ω → ℝ → ℝ} {lam_c μ_c : ℝ} {x : Ω}
    (hp_pos : 0 < p_m x) (hStrict : StrictMono (deriv (C x))) (hμ : μ_c ≤ 0) :
    AntitoneOn (cProjMap p_m C lam_c μ_c x)
      {s | 0 < s ∧ lam_c + μ_c * Real.log s ∈ Set.range (deriv (C x))} := by
  intro s₁ hs₁ s₂ hs₂ hs
  rw [cProjMap_apply, cProjMap_apply]
  refine div_le_div_of_nonneg_right ?_ hp_pos.le
  exact (strictMonoOn_invFunOn (hStrict.strictMonoOn Set.univ)).monotoneOn
    (Set.image_univ.symm ▸ hs₂.2) (Set.image_univ.symm ▸ hs₁.2)
    (add_le_add_right (mul_le_mul_of_nonpos_left (Real.log_le_log hs₁.1 hs) hμ) lam_c)

/-- For `0 < p_m x` and `StrictMono (deriv (C x))`, `s ↦ cProjMap p_m C lam_c μ_c x s` is always
monotonic (`MonotoneOn ∨ AntitoneOn`) on the preimage of `Set.range (deriv (C x))` in `(0, ∞)`. -/
theorem monotonic_cProjMap {p_m : Ω → ℝ} {C : Ω → ℝ → ℝ} (lam_c μ_c : ℝ) {x : Ω}
    (hp_pos : 0 < p_m x) (hStrict : StrictMono (deriv (C x))) :
    MonotoneOn (cProjMap p_m C lam_c μ_c x)
        {s | 0 < s ∧ lam_c + μ_c * Real.log s ∈ Set.range (deriv (C x))} ∨
      AntitoneOn (cProjMap p_m C lam_c μ_c x)
        {s | 0 < s ∧ lam_c + μ_c * Real.log s ∈ Set.range (deriv (C x))} := by
  rcases le_total 0 μ_c with hμ | hμ
  · exact Or.inl (monotoneOn_cProjMap hp_pos hStrict hμ)
  · exact Or.inr (antitoneOn_cProjMap hp_pos hStrict hμ)

variable [MeasurableSpace Ω]

/-- Instantaneous local transport cost `∫ x, C(x, (F'(x) - F(x)) p_m(x)) dμ(x)` of
rebalancing a unit-worth portfolio `F` to `F'` under market density `p_m`. -/
noncomputable def transportCost (μ : Measure Ω) (p_m : Ω → ℝ) (C : Ω → ℝ → ℝ)
    (F F' : Ω → ℝ) : ℝ :=
  ∫ x, C x ((F' x - F x) * p_m x) ∂μ

/-- Definitional unfolding of `transportCost`. -/
theorem transportCost_def (μ : Measure Ω) (p_m : Ω → ℝ) (C : Ω → ℝ → ℝ)
    (F F' : Ω → ℝ) :
    transportCost μ p_m C F F' = ∫ x, C x ((F' x - F x) * p_m x) ∂μ := rfl

/-- Pointwise integral formula for `transportCost`. -/
@[simp, grind =]
theorem transportCost_apply (μ : Measure Ω) (p_m : Ω → ℝ) (C : Ω → ℝ → ℝ)
    (F F' : Ω → ℝ) :
    transportCost μ p_m C F F' = ∫ x, C x ((F' x - F x) * p_m x) ∂μ := rfl

/-- Zero rebalancing incurs zero transport cost when `C x 0 = 0`. -/
theorem transportCost_self (μ : Measure Ω) (p_m : Ω → ℝ) (C : Ω → ℝ → ℝ)
    (hC0 : ∀ x, C x 0 = 0) (F : Ω → ℝ) :
    transportCost μ p_m C F F = 0 := by
  simp [transportCost_apply, hC0]

/-- Nonnegativity of transport cost for nonnegative local cost functions. -/
theorem transportCost_nonneg (μ : Measure Ω) (p_m : Ω → ℝ) (C : Ω → ℝ → ℝ)
    (hC_nn : ∀ x y, 0 ≤ C x y) (F F' : Ω → ℝ) :
    0 ≤ transportCost μ p_m C F F' :=
  integral_nonneg fun x ↦ hC_nn x _

/-- Transport cost vanishes iff `F' =ᵐ[μ] F` when zero-trade cost vanishes, nonzero-trade
cost is strictly positive, and the market density `p_m` is nonzero `μ`-a.e. -/
theorem transportCost_eq_zero_iff {μ : Measure Ω} {p_m : Ω → ℝ} {C : Ω → ℝ → ℝ}
    {F F' : Ω → ℝ} (hC0 : ∀ x, C x 0 = 0) (hC_pos : ∀ x, ∀ y ≠ 0, 0 < C x y)
    (hp_ne : ∀ᵐ x ∂μ, p_m x ≠ 0)
    (h_int : Integrable (fun x ↦ C x ((F' x - F x) * p_m x)) μ) :
    transportCost μ p_m C F F' = 0 ↔ F' =ᵐ[μ] F := by
  have hC_nn : ∀ᵐ x ∂μ, 0 ≤ C x ((F' x - F x) * p_m x) := ae_of_all μ fun x ↦ by
    by_cases hy : (F' x - F x) * p_m x = 0
    · rw [hy, hC0]
    · exact (hC_pos x _ hy).le
  rw [transportCost_apply, integral_eq_zero_iff_of_nonneg_ae hC_nn h_int]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun x hx ↦ by simp [hx, hC0]⟩
  filter_upwards [h, hp_ne] with x hx hpx
  have hy0 : (F' x - F x) * p_m x = 0 := by
    by_contra hne
    exact (hC_pos x _ hne).ne' hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_right hpx)

private lemma cProjection_constraints_of_risk_zero {μ m : Measure Ω} {p_m : Ω → ℝ}
    (hm : m = μ.withDensity (fun x ↦ ENNReal.ofReal (p_m x)))
    (hp_meas : AEMeasurable p_m μ) (hp_nonneg : ∀ᵐ x ∂μ, 0 ≤ p_m x)
    {F' F'' S : Ω → ℝ}
    (hF'_nn : ∀ᵐ x ∂m, 0 ≤ F' x) (hF''_nn : ∀ᵐ x ∂m, 0 ≤ F'' x)
    (hF'_price : price m F' = 1) (hF''_price : price m F'' = 1)
    (hF'_risk : specificRisk m S F' = 0) (hF''_risk : specificRisk m S F'' = 0)
    (hSF'_int : Integrable (fun x ↦ F' x * Real.log (S x)) m)
    (hSF''_int : Integrable (fun x ↦ F'' x * Real.log (S x)) m) :
    (∫ x, p_m x * F'' x ∂μ = ∫ x, p_m x * F' x ∂μ) ∧
      (∫ x, (p_m x * Real.log (S x)) * F'' x ∂μ =
        ∫ x, (p_m x * Real.log (S x)) * F' x ∂μ) ∧
      Integrable (fun x ↦ p_m x * F' x) μ ∧
      Integrable (fun x ↦ p_m x * F'' x) μ ∧
      Integrable (fun x ↦ (p_m x * Real.log (S x)) * F' x) μ ∧
      Integrable (fun x ↦ (p_m x * Real.log (S x)) * F'' x) μ := by
  have hF'_int : Integrable F' m := integrable_of_integral_eq_one hF'_price
  have hF''_int : Integrable F'' m := integrable_of_integral_eq_one hF''_price
  have hg₀_eq : ∫ x, p_m x * F'' x ∂μ = ∫ x, p_m x * F' x ∂μ := by
    rw [← integral_withDensity_ofReal_eq hm hp_meas hp_nonneg,
      ← integral_withDensity_ofReal_eq hm hp_meas hp_nonneg,
      ← price_apply, ← price_apply, hF''_price, hF'_price]
  have hlog_eq : ∫ x, Real.log (S x) * F'' x ∂m = ∫ x, Real.log (S x) * F' x ∂m :=
    integral_mul_log_eq_of_specificRisk_eq hF'_nn hF''_nn hF'_price hF''_price
      hF'_risk hF''_risk
  have hg₁_eq : ∫ x, (p_m x * Real.log (S x)) * F'' x ∂μ =
      ∫ x, (p_m x * Real.log (S x)) * F' x ∂μ := by
    have h1 : (fun x ↦ (p_m x * Real.log (S x)) * F'' x) =
        fun x ↦ p_m x * (Real.log (S x) * F'' x) := by ext x; ring
    have h2 : (fun x ↦ (p_m x * Real.log (S x)) * F' x) =
        fun x ↦ p_m x * (Real.log (S x) * F' x) := by ext x; ring
    rw [h1, h2, ← integral_withDensity_ofReal_eq hm hp_meas hp_nonneg,
      ← integral_withDensity_ofReal_eq hm hp_meas hp_nonneg, hlog_eq]
  have hi₁ : Integrable (fun x ↦ (p_m x * Real.log (S x)) * F' x) μ := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      integrable_mul_of_integrable_withDensity hm hp_meas hp_nonneg hSF'_int
  have hi₂ : Integrable (fun x ↦ (p_m x * Real.log (S x)) * F'' x) μ := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      integrable_mul_of_integrable_withDensity hm hp_meas hp_nonneg hSF''_int
  exact ⟨hg₀_eq, hg₁_eq, integrable_mul_of_integrable_withDensity hm hp_meas hp_nonneg hF'_int,
    integrable_mul_of_integrable_withDensity hm hp_meas hp_nonneg hF''_int, hi₁, hi₂⟩

/-- Global optimality of an Euler–Lagrange `c`-projection minimizing `transportCost` among
unit-price zero-risk payoffs when `C x` is convex. -/
theorem cProjection_isMin_of_eulerLagrange {μ m : Measure Ω} {p_m : Ω → ℝ}
    (hm : m = μ.withDensity (fun x ↦ ENNReal.ofReal (p_m x)))
    (hp_meas : AEMeasurable p_m μ) (hp_nonneg : ∀ᵐ x ∂μ, 0 ≤ p_m x)
    {C : Ω → ℝ → ℝ} {F F' F'' S : Ω → ℝ} {lam_c μ_c : ℝ}
    (hC_conv : ∀ᵐ x ∂μ, ConvexOn ℝ Set.univ (C x))
    (hC_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (C x) ((F' x - F x) * p_m x))
    (hEL : ∀ᵐ x ∂μ, deriv (C x) ((F' x - F x) * p_m x) = lam_c + μ_c * Real.log (S x))
    (hF'_nn : ∀ᵐ x ∂m, 0 ≤ F' x) (hF''_nn : ∀ᵐ x ∂m, 0 ≤ F'' x)
    (hF'_price : price m F' = 1) (hF''_price : price m F'' = 1)
    (hF'_risk : specificRisk m S F' = 0) (hF''_risk : specificRisk m S F'' = 0)
    (hSF'_int : Integrable (fun x ↦ F' x * Real.log (S x)) m)
    (hSF''_int : Integrable (fun x ↦ F'' x * Real.log (S x)) m)
    (hCost'_int : Integrable (fun x ↦ C x ((F' x - F x) * p_m x)) μ)
    (hCost''_int : Integrable (fun x ↦ C x ((F'' x - F x) * p_m x)) μ) :
    transportCost μ p_m C F F' ≤ transportCost μ p_m C F F'' := by
  obtain ⟨hg₀_eq, hg₁_eq, hg₀F, hg₀F', hg₁F, hg₁F'⟩ :=
    cProjection_constraints_of_risk_zero hm hp_meas hp_nonneg hF'_nn hF''_nn
      hF'_price hF''_price hF'_risk hF''_risk hSF'_int hSF''_int
  refine isMin_integral_of_eulerLagrange
    (L := fun x y ↦ C x ((y - F x) * p_m x))
    (L' := fun x y ↦ deriv (C x) ((y - F x) * p_m x) * p_m x)
    (D := Set.univ) (c₀ := lam_c) (c₁ := μ_c) ?_ (ae_of_all μ fun _ ↦ Set.mem_univ _)
    (ae_of_all μ fun _ ↦ Set.mem_univ _) ?_ ?_ hg₀_eq hg₁_eq
    hCost'_int hCost''_int hg₀F hg₀F' hg₁F hg₁F'
  · filter_upwards [hC_conv] with x hcx
    refine ⟨convex_univ, fun y₁ _ y₂ _ u v hu hv huv ↦ ?_⟩
    have haff : ((u • y₁ + v • y₂) - F x) * p_m x =
        u • ((y₁ - F x) * p_m x) + v • ((y₂ - F x) * p_m x) := by
      simp only [smul_eq_mul]
      linear_combination F x * p_m x * huv
    dsimp only
    rw [haff]
    exact hcx.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv
  · filter_upwards [hC_diff] with x hdx
    exact hdx.hasDerivAt.comp (F' x)
      (by simpa using ((hasDerivAt_id (F' x)).sub_const (F x)).mul_const _)
  · filter_upwards [hEL] with x hx
    rw [hx]
    ring

/-- `μ`-a.e. uniqueness of the `c`-projection when `C x` is strictly convex and `0 < p_m x`
`μ`-a.e. -/
theorem cProjection_unique_of_strictConvex {μ m : Measure Ω} {p_m : Ω → ℝ}
    (hm : m = μ.withDensity (fun x ↦ ENNReal.ofReal (p_m x)))
    (hp_meas : AEMeasurable p_m μ) (hp_pos : ∀ᵐ x ∂μ, 0 < p_m x)
    {C : Ω → ℝ → ℝ} {F F' F'' S : Ω → ℝ} {lam_c μ_c : ℝ}
    (hC_sconv : ∀ᵐ x ∂μ, StrictConvexOn ℝ Set.univ (C x))
    (hC_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (C x) ((F' x - F x) * p_m x))
    (hEL : ∀ᵐ x ∂μ, deriv (C x) ((F' x - F x) * p_m x) = lam_c + μ_c * Real.log (S x))
    (hF'_nn : ∀ᵐ x ∂m, 0 ≤ F' x) (hF''_nn : ∀ᵐ x ∂m, 0 ≤ F'' x)
    (hF'_price : price m F' = 1) (hF''_price : price m F'' = 1)
    (hF'_risk : specificRisk m S F' = 0) (hF''_risk : specificRisk m S F'' = 0)
    (hSF'_int : Integrable (fun x ↦ F' x * Real.log (S x)) m)
    (hSF''_int : Integrable (fun x ↦ F'' x * Real.log (S x)) m)
    (hCost'_int : Integrable (fun x ↦ C x ((F' x - F x) * p_m x)) μ)
    (hCost''_int : Integrable (fun x ↦ C x ((F'' x - F x) * p_m x)) μ)
    (hle : transportCost μ p_m C F F'' ≤ transportCost μ p_m C F F') :
    F'' =ᵐ[μ] F' := by
  have hp_nn : ∀ᵐ x ∂μ, 0 ≤ p_m x := hp_pos.mono fun _ h ↦ h.le
  obtain ⟨hg₀_eq, hg₁_eq, hg₀F, hg₀F', hg₁F, hg₁F'⟩ :=
    cProjection_constraints_of_risk_zero hm hp_meas hp_nn hF'_nn hF''_nn
      hF'_price hF''_price hF'_risk hF''_risk hSF'_int hSF''_int
  refine eq_ae_of_isMin_strictConvex_integral
    (L := fun x y ↦ C x ((y - F x) * p_m x))
    (L' := fun x y ↦ deriv (C x) ((y - F x) * p_m x) * p_m x)
    (D := Set.univ) (c₀ := lam_c) (c₁ := μ_c) ?_ (ae_of_all μ fun _ ↦ Set.mem_univ _)
    (ae_of_all μ fun _ ↦ Set.mem_univ _) ?_ ?_ hg₀_eq hg₁_eq
    hCost'_int hCost''_int hg₀F hg₀F' hg₁F hg₁F' hle
  · filter_upwards [hC_sconv, hp_pos] with x hcx hpx
    refine ⟨convex_univ, fun y₁ _ y₂ _ hy u v hu hv huv ↦ ?_⟩
    have hz : (y₁ - F x) * p_m x ≠ (y₂ - F x) * p_m x := fun heq ↦
      hy (sub_left_inj.mp (mul_right_cancel₀ hpx.ne' heq))
    have haff : ((u • y₁ + v • y₂) - F x) * p_m x =
        u • ((y₁ - F x) * p_m x) + v • ((y₂ - F x) * p_m x) := by
      simp only [smul_eq_mul]
      linear_combination F x * p_m x * huv
    dsimp only
    rw [haff]
    exact hcx.2 (Set.mem_univ _) (Set.mem_univ _) hz hu hv huv
  · filter_upwards [hC_diff] with x hdx
    exact hdx.hasDerivAt.comp (F' x)
      (by simpa using ((hasDerivAt_id (F' x)).sub_const (F x)).mul_const _)
  · filter_upwards [hEL] with x hx
    rw [hx]
    ring

/-- Euler–Lagrange necessity for a local minimizer of `transportCost` subject to unit-price and
zero-risk constraints under relative perturbations of a strictly positive payoff `F'`. -/
theorem exists_lagrangeMultipliers_cProjection {μ m : Measure Ω} {p_m : Ω → ℝ}
    (hm : m = μ.withDensity (fun x ↦ ENNReal.ofReal (p_m x)))
    (hp_meas : AEMeasurable p_m μ) (hp_pos : ∀ᵐ x ∂μ, 0 < p_m x)
    {C : Ω → ℝ → ℝ} {F F' S : Ω → ℝ}
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hF'_meas : Measurable F') (hF'_pos : ∀ᵐ x ∂μ, 0 < F' x)
    (hF'_price : price m F' = 1) (hF'_risk : specificRisk m S F' = 0)
    (hSF'_int : Integrable (fun x ↦ F' x * Real.log (S x)) m)
    (hCost'_int : Integrable (fun x ↦ C x ((F' x - F x) * p_m x)) μ)
    (hC_meas : ∀ y, AEStronglyMeasurable (fun x ↦ C x ((y - F x) * p_m x)) μ)
    (hmin : ∀ F'' : Ω → ℝ, Measurable F'' → (∀ᵐ x ∂μ, 0 < F'' x) →
      (∀ᵐ x ∂μ, |F'' x - F' x| ≤ ε₀ * F' x) →
      Integrable (fun x ↦ C x ((F'' x - F x) * p_m x)) μ →
      price m F'' = 1 → specificRisk m S F'' = 0 →
      transportCost μ p_m C F F' ≤ transportCost μ p_m C F F'')
    (hC_deriv : ∀ᵐ x ∂μ, ∀ y ∈ Set.Icc ((1 - ε₀) * F' x) ((1 + ε₀) * F' x),
      HasDerivAt (C x) (deriv (C x) ((y - F x) * p_m x)) ((y - F x) * p_m x))
    (hC'_meas : AEStronglyMeasurable (fun x ↦ deriv (C x) ((F' x - F x) * p_m x)) μ)
    {bound : Ω → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ x ∂μ, ∀ y ∈ Set.Icc ((1 - ε₀) * F' x) ((1 + ε₀) * F' x),
      |deriv (C x) ((y - F x) * p_m x) * p_m x * F' x| ≤ bound x) :
    ∃ lam_c μ_c : ℝ,
      ∀ᵐ x ∂μ, deriv (C x) ((F' x - F x) * p_m x) = lam_c + μ_c * Real.log (S x) := by
  have hp_nn : ∀ᵐ x ∂μ, 0 ≤ p_m x := hp_pos.mono fun _ h ↦ h.le
  have hm_ac : m ≪ μ := hm ▸ marketMeasure_absolutelyContinuous μ (fun _ ↦ p_m) 0
  have hF'_int : Integrable F' m := integrable_of_integral_eq_one hF'_price
  have hg₀F : Integrable (fun x ↦ p_m x * F' x) μ :=
    integrable_mul_of_integrable_withDensity hm hp_meas hp_nn hF'_int
  have hg₁F : Integrable (fun x ↦ (p_m x * Real.log (S x)) * F' x) μ := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      integrable_mul_of_integrable_withDensity hm hp_meas hp_nn hSF'_int
  have hmin' : ∀ F'' : Ω → ℝ, Measurable F'' → (∀ᵐ x ∂μ, 0 < F'' x) →
      (∀ᵐ x ∂μ, |F'' x - F' x| ≤ ε₀ * F' x) →
      Integrable (fun x ↦ C x ((F'' x - F x) * p_m x)) μ →
      ∫ x, p_m x * F'' x ∂μ = ∫ x, p_m x * F' x ∂μ →
      ∫ x, (p_m x * Real.log (S x)) * F'' x ∂μ =
        ∫ x, (p_m x * Real.log (S x)) * F' x ∂μ →
      ∫ x, C x ((F' x - F x) * p_m x) ∂μ ≤
        ∫ x, C x ((F'' x - F x) * p_m x) ∂μ := by
    intro F'' hF''_meas hF''_pos hF''_eps hCost''_int hg₀_eq hg₁_eq
    have hF''_price : price m F'' = 1 := by
      rw [price_apply, integral_withDensity_ofReal_eq hm hp_meas hp_nn, hg₀_eq,
        ← integral_withDensity_ofReal_eq hm hp_meas hp_nn, ← price_apply, hF'_price]
    have h_int_eq : ∫ x, F'' x * Real.log (S x) ∂m = ∫ x, F' x * Real.log (S x) ∂m := by
      rw [integral_withDensity_ofReal_eq hm hp_meas hp_nn,
        integral_withDensity_ofReal_eq hm hp_meas hp_nn]
      simpa [mul_assoc, mul_comm, mul_left_comm] using hg₁_eq
    have hF''_risk : specificRisk m S F'' = 0 :=
      specificRisk_eq_of_integral_mul_log_eq
        (hm_ac (hF'_pos.mono fun _ hx ↦ hx.le)) (hm_ac (hF''_pos.mono fun _ hx ↦ hx.le))
        hF'_price hF''_price hF'_risk h_int_eq
    exact hmin F'' hF''_meas hF''_pos hF''_eps hCost''_int hF''_price hF''_risk
  have hderiv : ∀ᵐ x ∂μ, ∀ y ∈ Set.Icc ((1 - ε₀) * F' x) ((1 + ε₀) * F' x),
      HasDerivAt (fun z ↦ C x ((z - F x) * p_m x))
        (deriv (C x) ((y - F x) * p_m x) * p_m x) y := by
    filter_upwards [hC_deriv] with x hx y hy
    exact (hx y hy).comp y (by simpa using ((hasDerivAt_id y).sub_const (F x)).mul_const _)
  obtain ⟨lam_c, μ_c, hEL⟩ := exists_lagrangeMultipliers_of_isLocalMin_integral μ
    hε₀_pos hε₀_lt hF'_meas hF'_pos hg₀F hg₁F hCost'_int hC_meas hmin' hderiv
    (hC'_meas.mul hp_meas.aestronglyMeasurable) hbound_int hbound
  refine ⟨lam_c, μ_c, ?_⟩
  filter_upwards [hEL, hp_pos] with x hx hpx
  exact mul_right_cancel₀ hpx.ne' (by simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using hx)

end OptimalTransfer

/-! ### 2. Pure Hedging Products via `φ`-Divergence -/

section PureHedging

variable {Ω : Type*}

/-- Optimal pure-hedging payoff profile `H*(s) = (φ')⁻¹(lam_h + μ_h log s)` on `(0, ∞)`. -/
noncomputable def pureHedgeMap (φ : ℝ → ℝ) (lam_h μ_h s : ℝ) : ℝ :=
  Function.invFunOn (deriv φ) (Set.Ioi 0) (lam_h + μ_h * Real.log s)

/-- Definitional unfolding of `pureHedgeMap`. -/
theorem pureHedgeMap_def (φ : ℝ → ℝ) (lam_h μ_h : ℝ) :
    pureHedgeMap φ lam_h μ_h = fun s ↦
      Function.invFunOn (deriv φ) (Set.Ioi 0) (lam_h + μ_h * Real.log s) := rfl

/-- Evaluation formula for `pureHedgeMap`. -/
@[simp, grind =]
theorem pureHedgeMap_apply (φ : ℝ → ℝ) (lam_h μ_h s : ℝ) :
    pureHedgeMap φ lam_h μ_h s =
      Function.invFunOn (deriv φ) (Set.Ioi 0) (lam_h + μ_h * Real.log s) := rfl

/-- Inversion of the pure-hedge Euler–Lagrange equation expressing `H x` via `pureHedgeMap`. -/
theorem pureHedge_eq_pureHedgeMap {φ : ℝ → ℝ} {S H : Ω → ℝ} {lam_h μ_h : ℝ} {x : Ω}
    (hStrict : StrictMonoOn (deriv φ) (Set.Ioi 0)) (hH_pos : 0 < H x)
    (hEL : deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    H x = pureHedgeMap φ lam_h μ_h (S x) := by
  rw [pureHedgeMap_apply, ← hEL, hStrict.injOn.leftInvOn_invFunOn hH_pos]

variable [MeasurableSpace Ω]

/-- Csiszár `φ`-divergence `D_φ(β_H ‖ m) = ∫ x, φ(H(x)) dm(x)` of a unit-worth payoff `H`
with respect to market measure `m`. -/
noncomputable def phiDivergence (m : Measure Ω) (φ : ℝ → ℝ) (H : Ω → ℝ) : ℝ :=
  ∫ x, φ (H x) ∂m

/-- Definitional unfolding of `phiDivergence`. -/
theorem phiDivergence_def (m : Measure Ω) (φ : ℝ → ℝ) (H : Ω → ℝ) :
    phiDivergence m φ H = ∫ x, φ (H x) ∂m := rfl

/-- Pointwise integral formula for `phiDivergence`. -/
@[simp, grind =]
theorem phiDivergence_apply (m : Measure Ω) (φ : ℝ → ℝ) (H : Ω → ℝ) :
    phiDivergence m φ H = ∫ x, φ (H x) ∂m := rfl

/-- Zero `φ`-divergence for the unit payoff `1` when `φ 1 = 0`. -/
theorem phiDivergence_one (m : Measure Ω) {φ : ℝ → ℝ} (hφ1 : φ 1 = 0) :
    phiDivergence m φ (fun _ ↦ 1) = 0 := by
  simp [phiDivergence_apply, hφ1]

private lemma fDiv_impliedMeasure_eq_ofReal_phiDivergence (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    {H : Ω → ℝ} (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_int : Integrable H m)
    (hH_price : price m H = 1) (hφH_int : Integrable (φ ∘ H) m) :
    InformationTheory.fDiv φ (impliedMeasure m H) m = ENNReal.ofReal (phiDivergence m φ H) ∧
      0 ≤ phiDivergence m φ H := by
  have hH_nn : ∀ᵐ x ∂m, 0 ≤ H x := hH_pos.mono fun _ h ↦ h.le
  have : IsProbabilityMeasure (impliedMeasure m H) :=
    isProbabilityMeasure_impliedMeasure m hH_nn (hH_price ▸ zero_lt_one)
  have hβm : impliedMeasure m H ≪ m := impliedMeasure_absolutelyContinuous m H
  set a : ℝ := InformationTheory.fDivSubgrad φ
  have ha : ∀ t > 0, a * (t - 1) ≤ φ t :=
    fun t ht ↦ InformationTheory.fDivSubgrad_spec hφ_cvx hφ1 ht
  have hfDiv_eq : InformationTheory.fDiv φ (impliedMeasure m H) m =
      ∫⁻ x, InformationTheory.fDivShifted φ a ((impliedMeasure m H).rnDeriv m x).toReal ∂m :=
    InformationTheory.fDiv_eq_lintegral_of_subgrad hφ_cvx hφ1 ha hβm
  have hrn : (fun x ↦ ((impliedMeasure m H).rnDeriv m x).toReal) =ᵐ[m] H := by
    filter_upwards [likelihoodPayoff_impliedMeasure m hH_int.aemeasurable hH_nn] with x hx
    rw [likelihoodPayoff_apply, hH_price, div_one] at hx
    exact hx
  have h_ae_shifted :
      (fun x ↦ InformationTheory.fDivShifted φ a ((impliedMeasure m H).rnDeriv m x).toReal) =ᵐ[m]
        fun x ↦ ENNReal.ofReal (φ (H x) - a * (H x - 1)) := by
    filter_upwards [hrn, hH_pos] with x hrx hpx
    rw [hrx, InformationTheory.fDivShifted_of_pos φ a hpx]
  let g : Ω → ℝ := fun x ↦ φ (H x) - a * (H x - 1)
  have hg_int : Integrable g m :=
    hφH_int.sub ((hH_int.sub (integrable_const 1)).const_mul a)
  have hg_nn : ∀ᵐ x ∂m, 0 ≤ g x :=
    hH_pos.mono fun x hx ↦ sub_nonneg.mpr (ha (H x) hx)
  have h_lint : InformationTheory.fDiv φ (impliedMeasure m H) m =
      ENNReal.ofReal (∫ x, g x ∂m) := by
    rw [hfDiv_eq, lintegral_congr_ae h_ae_shifted,
      ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  have h_int_g : ∫ x, g x ∂m = phiDivergence m φ H := by
    have hH1 : ∫ x, H x - 1 ∂m = 0 := by
      rw [integral_sub hH_int (integrable_const 1), ← price_apply, hH_price]
      simp
    have hsub := integral_sub hφH_int ((hH_int.sub (integrable_const 1)).const_mul a)
    change ∫ x, g x ∂m = ∫ x, φ (H x) ∂m - ∫ x, a * (H x - 1) ∂m at hsub
    rw [hsub, integral_const_mul, hH1, mul_zero, sub_zero, phiDivergence_apply]
  exact ⟨h_lint.trans (congrArg ENNReal.ofReal h_int_g), h_int_g ▸ integral_nonneg_of_ae hg_nn⟩

/-- Bridge between `InformationTheory.fDiv φ (impliedMeasure m H) m` and
`phiDivergence m φ H`, establishing nonnegativity of `phiDivergence m φ H`. -/
theorem toReal_fDiv_impliedMeasure_eq_phiDivergence (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    {H : Ω → ℝ} (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_int : Integrable H m)
    (hH_price : price m H = 1) (hφH_int : Integrable (φ ∘ H) m) :
    (InformationTheory.fDiv φ (impliedMeasure m H) m).toReal = phiDivergence m φ H ∧
      0 ≤ phiDivergence m φ H := by
  obtain ⟨h_eq, h_nn⟩ :=
    fDiv_impliedMeasure_eq_ofReal_phiDivergence m hφ_cvx hφ1 hH_pos hH_int hH_price hφH_int
  exact ⟨h_eq ▸ ENNReal.toReal_ofReal h_nn, h_nn⟩

/-- Nonnegativity of `phiDivergence m φ H` for unit-price positive payoffs when `φ` is convex on
`(0, ∞)` and `φ 1 = 0`. -/
theorem phiDivergence_nonneg (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    {H : Ω → ℝ} (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_int : Integrable H m)
    (hH_price : price m H = 1) (hφH_int : Integrable (φ ∘ H) m) :
    0 ≤ phiDivergence m φ H :=
  (toReal_fDiv_impliedMeasure_eq_phiDivergence m hφ_cvx hφ1 hH_pos hH_int hH_price hφH_int).2

private lemma pureHedge_constraints_prep {m : Measure Ω} {S H H' : Ω → ℝ} {r : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH'_pos : ∀ᵐ x ∂m, 0 < H' x)
    (hH_price : price m H = 1) (hH'_price : price m H' = 1)
    (hH_risk : specificRisk m S H = r) (hH'_risk : specificRisk m S H' = r)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hSH'_int : Integrable (fun x ↦ H' x * Real.log (S x)) m) :
    (∫ x, 1 * H' x ∂m = ∫ x, 1 * H x ∂m) ∧
      (∫ x, Real.log (S x) * H' x ∂m = ∫ x, Real.log (S x) * H x ∂m) ∧
      Integrable (fun x ↦ 1 * H x) m ∧ Integrable (fun x ↦ 1 * H' x) m ∧
      Integrable (fun x ↦ Real.log (S x) * H x) m ∧
      Integrable (fun x ↦ Real.log (S x) * H' x) m := by
  have hH_int : Integrable H m := integrable_of_integral_eq_one hH_price
  have hH'_int : Integrable H' m := integrable_of_integral_eq_one hH'_price
  have hg₀_eq : ∫ x, 1 * H' x ∂m = ∫ x, 1 * H x ∂m := by
    simpa [price_apply] using hH'_price.trans hH_price.symm
  have hg₁_eq : ∫ x, Real.log (S x) * H' x ∂m = ∫ x, Real.log (S x) * H x ∂m :=
    integral_mul_log_eq_of_specificRisk_eq (hH_pos.mono fun _ h ↦ h.le)
      (hH'_pos.mono fun _ h ↦ h.le) hH_price hH'_price hH_risk hH'_risk
  exact ⟨hg₀_eq, hg₁_eq, by simpa using hH_int, by simpa using hH'_int,
    by simpa [mul_comm] using hSH_int, by simpa [mul_comm] using hSH'_int⟩

/-- Global optimality of an Euler–Lagrange pure hedge minimizing `phiDivergence m φ` among
unit-price payoffs with specific risk `r` when `φ` is convex on `(0, ∞)`. -/
theorem pureHedge_isMin_of_eulerLagrange (m : Measure Ω)
    {φ : ℝ → ℝ} (hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0))
    {S H H' : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH'_pos : ∀ᵐ x ∂m, 0 < H' x)
    (hH_price : price m H = 1) (hH'_price : price m H' = 1)
    (hH_risk : specificRisk m S H = r) (hH'_risk : specificRisk m S H' = r)
    (hφH_int : Integrable (fun x ↦ φ (H x)) m)
    (hφH'_int : Integrable (fun x ↦ φ (H' x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hSH'_int : Integrable (fun x ↦ H' x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    phiDivergence m φ H ≤ phiDivergence m φ H' := by
  obtain ⟨hg₀_eq, hg₁_eq, hg₀F, hg₀F', hg₁F, hg₁F'⟩ :=
    pureHedge_constraints_prep hH_pos hH'_pos hH_price hH'_price hH_risk hH'_risk
      hSH_int hSH'_int
  exact isMin_integral_of_eulerLagrange
    (L := fun _ y ↦ φ y) (L' := fun _ y ↦ deriv φ y) (D := Set.Ioi 0)
    (ae_of_all m fun _ ↦ hφ_cvx) hH_pos hH'_pos
    (hH_pos.mono fun x hx ↦ (hφ_diff.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt)
    (hEL.mono fun x hx ↦ by simpa using hx)
    hg₀_eq hg₁_eq hφH_int hφH'_int hg₀F hg₀F' hg₁F hg₁F'

/-- `m`-a.e. uniqueness of the pure hedge minimizing `phiDivergence m φ` subject to `price m H = 1`
and `specificRisk m S H = r` when `φ` is strictly convex on `(0, ∞)`. -/
theorem pureHedge_unique_of_strictConvex (m : Measure Ω)
    {φ : ℝ → ℝ} (hφ_sconv : StrictConvexOn ℝ (Set.Ioi 0) φ)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0))
    {S H H' : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH'_pos : ∀ᵐ x ∂m, 0 < H' x)
    (hH_price : price m H = 1) (hH'_price : price m H' = 1)
    (hH_risk : specificRisk m S H = r) (hH'_risk : specificRisk m S H' = r)
    (hφH_int : Integrable (fun x ↦ φ (H x)) m)
    (hφH'_int : Integrable (fun x ↦ φ (H' x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hSH'_int : Integrable (fun x ↦ H' x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x))
    (hle : phiDivergence m φ H' ≤ phiDivergence m φ H) :
    H' =ᵐ[m] H := by
  obtain ⟨hg₀_eq, hg₁_eq, hg₀F, hg₀F', hg₁F, hg₁F'⟩ :=
    pureHedge_constraints_prep hH_pos hH'_pos hH_price hH'_price hH_risk hH'_risk
      hSH_int hSH'_int
  exact eq_ae_of_isMin_strictConvex_integral
    (L := fun _ y ↦ φ y) (L' := fun _ y ↦ deriv φ y) (D := Set.Ioi 0)
    (ae_of_all m fun _ ↦ hφ_sconv) hH_pos hH'_pos
    (hH_pos.mono fun x hx ↦ (hφ_diff.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt)
    (hEL.mono fun x hx ↦ by simpa using hx)
    hg₀_eq hg₁_eq hφH_int hφH'_int hg₀F hg₀F' hg₁F hg₁F' hle

/-- Global optimality of an Euler–Lagrange pure hedge minimizing
`InformationTheory.fDiv φ (impliedMeasure m ·) m` among unit-price payoffs with specific risk `r`
when `φ` is convex on `(0, ∞)` and `φ 1 = 0`. -/
theorem fDiv_impliedMeasure_le_of_eulerLagrange (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0))
    {S H H' : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH'_pos : ∀ᵐ x ∂m, 0 < H' x)
    (hH_price : price m H = 1) (hH'_price : price m H' = 1)
    (hH_risk : specificRisk m S H = r) (hH'_risk : specificRisk m S H' = r)
    (hφH_int : Integrable (fun x ↦ φ (H x)) m)
    (hφH'_int : Integrable (fun x ↦ φ (H' x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hSH'_int : Integrable (fun x ↦ H' x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    InformationTheory.fDiv φ (impliedMeasure m H) m ≤
      InformationTheory.fDiv φ (impliedMeasure m H') m := by
  obtain ⟨h_eq, _⟩ := fDiv_impliedMeasure_eq_ofReal_phiDivergence m hφ_cvx hφ1 hH_pos
    (integrable_of_integral_eq_one hH_price) hH_price hφH_int
  obtain ⟨h_eq', _⟩ := fDiv_impliedMeasure_eq_ofReal_phiDivergence m hφ_cvx hφ1 hH'_pos
    (integrable_of_integral_eq_one hH'_price) hH'_price hφH'_int
  rw [h_eq, h_eq']
  exact ENNReal.ofReal_le_ofReal (pureHedge_isMin_of_eulerLagrange m hφ_cvx hφ_diff hH_pos hH'_pos
    hH_price hH'_price hH_risk hH'_risk hφH_int hφH'_int hSH_int hSH'_int hEL)

/-- `m`-a.e. uniqueness of the pure hedge minimizing
`InformationTheory.fDiv φ (impliedMeasure m ·) m` subject to `price m H = 1` and
`specificRisk m S H = r` when `φ` is strictly convex on `(0, ∞)` and `φ 1 = 0`. -/
theorem fDiv_impliedMeasure_eq_of_strictConvex (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_sconv : StrictConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0))
    {S H H' : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH'_pos : ∀ᵐ x ∂m, 0 < H' x)
    (hH_price : price m H = 1) (hH'_price : price m H' = 1)
    (hH_risk : specificRisk m S H = r) (hH'_risk : specificRisk m S H' = r)
    (hφH_int : Integrable (fun x ↦ φ (H x)) m)
    (hφH'_int : Integrable (fun x ↦ φ (H' x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hSH'_int : Integrable (fun x ↦ H' x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x))
    (hle : InformationTheory.fDiv φ (impliedMeasure m H') m ≤
      InformationTheory.fDiv φ (impliedMeasure m H) m) :
    H' =ᵐ[m] H := by
  have hφ_cvx := hφ_sconv.convexOn
  obtain ⟨h_eq, h_nn⟩ := fDiv_impliedMeasure_eq_ofReal_phiDivergence m hφ_cvx hφ1 hH_pos
    (integrable_of_integral_eq_one hH_price) hH_price hφH_int
  obtain ⟨h_eq', _⟩ := fDiv_impliedMeasure_eq_ofReal_phiDivergence m hφ_cvx hφ1 hH'_pos
    (integrable_of_integral_eq_one hH'_price) hH'_price hφH'_int
  rw [h_eq, h_eq'] at hle
  exact pureHedge_unique_of_strictConvex m hφ_sconv hφ_diff hH_pos hH'_pos hH_price hH'_price
    hH_risk hH'_risk hφH_int hφH'_int hSH_int hSH'_int hEL
    ((ENNReal.ofReal_le_ofReal_iff h_nn).mp hle)

/-- Euler–Lagrange necessity for a local minimizer of `phiDivergence m φ` subject to unit-price
and specific-risk constraints under relative perturbations of a strictly positive payoff `H`. -/
theorem exists_lagrangeMultipliers_pureHedge (m : Measure Ω)
    {φ : ℝ → ℝ} {S H : Ω → ℝ} {r : ℝ}
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hH_meas : Measurable H) (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hH_price : price m H = 1) (hH_risk : specificRisk m S H = r)
    (hφH_int : Integrable (fun x ↦ φ (H x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hmin : ∀ H' : Ω → ℝ, Measurable H' → (∀ᵐ x ∂m, 0 < H' x) →
      (∀ᵐ x ∂m, |H' x - H x| ≤ ε₀ * H x) → Integrable (fun x ↦ φ (H' x)) m →
      price m H' = 1 → specificRisk m S H' = r →
      phiDivergence m φ H ≤ phiDivergence m φ H')
    (hφ_deriv : ∀ᵐ x ∂m,
      ∀ y ∈ Set.Icc ((1 - ε₀) * H x) ((1 + ε₀) * H x), HasDerivAt φ (deriv φ y) y)
    (hφ'_meas : AEStronglyMeasurable (fun x ↦ deriv φ (H x)) m)
    {bound : Ω → ℝ} (hbound_int : Integrable bound m)
    (hbound : ∀ᵐ x ∂m,
      ∀ y ∈ Set.Icc ((1 - ε₀) * H x) ((1 + ε₀) * H x), |deriv φ y * H x| ≤ bound x) :
    ∃ lam_h μ_h : ℝ, ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x) := by
  have hg₀F : Integrable (fun x ↦ (1 : ℝ) * H x) m := by
    simpa using integrable_of_integral_eq_one hH_price
  have hg₁F : Integrable (fun x ↦ Real.log (S x) * H x) m := by
    simpa [mul_comm] using hSH_int
  have hmin' : ∀ H' : Ω → ℝ, Measurable H' → (∀ᵐ x ∂m, 0 < H' x) →
      (∀ᵐ x ∂m, |H' x - H x| ≤ ε₀ * H x) → Integrable (fun x ↦ φ (H' x)) m →
      ∫ x, (1 : ℝ) * H' x ∂m = ∫ x, (1 : ℝ) * H x ∂m →
      ∫ x, Real.log (S x) * H' x ∂m = ∫ x, Real.log (S x) * H x ∂m →
      ∫ x, φ (H x) ∂m ≤ ∫ x, φ (H' x) ∂m := by
    intro H' hH'_meas hH'_pos hH'_eps hφH'_int hg₀_eq hg₁_eq
    have hH'_price : price m H' = 1 := by
      rw [price_apply]
      simpa [← price_apply, hH_price] using hg₀_eq
    have hH'_risk : specificRisk m S H' = r :=
      specificRisk_eq_of_integral_mul_log_eq
        (hH_pos.mono fun _ hx ↦ hx.le) (hH'_pos.mono fun _ hx ↦ hx.le)
        hH_price hH'_price hH_risk (by simpa [mul_comm] using hg₁_eq)
    exact hmin H' hH'_meas hH'_pos hH'_eps hφH'_int hH'_price hH'_risk
  obtain ⟨lam_h, μ_h, hEL⟩ := exists_lagrangeMultipliers_of_isLocalMin_integral m
    hε₀_pos hε₀_lt hH_meas hH_pos hg₀F hg₁F hφH_int
    (fun _ ↦ aestronglyMeasurable_const) hmin' hφ_deriv hφ'_meas hbound_int hbound
  exact ⟨lam_h, μ_h, hEL.mono fun x hx ↦ by simpa using hx⟩

/-! ### 3. Sign of the Lagrange Multiplier and Monotonicity Direction -/

/-- Monotone-operator identity `μ_h * r = ∫ x, (H x - 1) * (φ'(H x) - φ'(1)) dm` connecting the
Lagrange multiplier `μ_h` and target specific risk `r = specificRisk m S H`. -/
theorem mul_specificRisk_eq_integral_sub_mul_deriv_sub (m : Measure Ω)
    [IsProbabilityMeasure m] {φ : ℝ → ℝ} {S H : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hH_nn : ∀ᵐ x ∂m, 0 ≤ H x) (hH_price : price m H = 1)
    (hH_risk : specificRisk m S H = r)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    μ_h * r = ∫ x, (H x - 1) * (deriv φ (H x) - deriv φ 1) ∂m := by
  have hH_int : Integrable H m := integrable_of_integral_eq_one hH_price
  have hr_eq : ∫ x, H x * Real.log (S x) ∂m - ∫ x, Real.log (S x) ∂m = r := by
    rw [← div_one (∫ x, H x * Real.log (S x) ∂m), ← hH_price,
      ← integral_impliedMeasure m hH_int.aemeasurable hH_nn,
      ← distRisk_apply, ← specificRisk_apply, hH_risk]
  have h_ae : (fun x ↦ (H x - 1) * (deriv φ (H x) - deriv φ 1)) =ᵐ[m]
      fun x ↦ (lam_h - deriv φ 1) * (H x - 1) + μ_h * (H x * Real.log (S x) - Real.log (S x)) := by
    filter_upwards [hEL] with x hx
    rw [hx]
    ring
  have h1_int : Integrable (fun x ↦ (lam_h - deriv φ 1) * (H x - 1)) m :=
    (hH_int.sub (integrable_const 1)).const_mul _
  have h2_int : Integrable (fun x ↦ μ_h * (H x * Real.log (S x) - Real.log (S x))) m :=
    (hSH_int.sub hS_int).const_mul μ_h
  have hH_one : ∫ x, H x ∂m - ∫ x, (1 : ℝ) ∂m = 0 := by
    rw [← price_apply, hH_price]
    simp
  rw [integral_congr_ae h_ae, integral_add h1_int h2_int, integral_const_mul,
    integral_const_mul, integral_sub hH_int (integrable_const 1), integral_sub hSH_int hS_int,
    hH_one, mul_zero, zero_add, hr_eq]

private lemma pureHedge_sub_mul_deriv_sub_props {m : Measure Ω} [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn (deriv φ) (Set.Ioi 0))
    {S H : Ω → ℝ} {lam_h μ_h : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_price : price m H = 1)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    0 ≤ μ_h * specificRisk m S H ∧
      (μ_h * specificRisk m S H = 0 → H =ᵐ[m] fun _ ↦ 1) := by
  have hH_int : Integrable H m := integrable_of_integral_eq_one hH_price
  have hid : μ_h * specificRisk m S H =
      ∫ x, (H x - 1) * (deriv φ (H x) - deriv φ 1) ∂m :=
    mul_specificRisk_eq_integral_sub_mul_deriv_sub m (hH_pos.mono fun _ h ↦ h.le)
      hH_price rfl hS_int hSH_int hEL
  have hg_int : Integrable (fun x ↦ (H x - 1) * (deriv φ (H x) - deriv φ 1)) m := by
    refine (((hH_int.sub (integrable_const 1)).const_mul (lam_h - deriv φ 1)).add
      ((hSH_int.sub hS_int).const_mul μ_h)).congr ?_
    filter_upwards [hEL] with x hx
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hx]
    ring
  have hg_nn : ∀ᵐ x ∂m, 0 ≤ (H x - 1) * (deriv φ (H x) - deriv φ 1) := by
    filter_upwards [hH_pos] with x hx
    rcases le_total (H x) 1 with hx1 | hx1
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx1)
        (sub_nonpos.mpr (hφ_mono.monotoneOn hx zero_lt_one hx1))
    · exact mul_nonneg (sub_nonneg.mpr hx1)
        (sub_nonneg.mpr (hφ_mono.monotoneOn zero_lt_one hx hx1))
  refine ⟨hid ▸ integral_nonneg_of_ae hg_nn, fun h0 ↦ ?_⟩
  have hg_zero : (fun x ↦ (H x - 1) * (deriv φ (H x) - deriv φ 1)) =ᵐ[m] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp (hid ▸ h0)
  filter_upwards [hg_zero, hH_pos] with x hgx hx
  rcases mul_eq_zero.mp hgx with hx1 | hdx
  · exact sub_eq_zero.mp hx1
  · exact hφ_mono.injOn hx zero_lt_one (sub_eq_zero.mp hdx)

private lemma specificRisk_eq_zero_of_ae_eq_one {m : Measure Ω} [IsProbabilityMeasure m]
    {S H : Ω → ℝ} (h_one : H =ᵐ[m] fun _ ↦ 1) :
    specificRisk m S H = 0 := by
  have h_price : price m H = 1 := by
    rw [price_apply, integral_congr_ae h_one, ← price_apply, price_one]
  have himp : impliedMeasure m H = m := by
    rw [impliedMeasure_def, h_price]
    have h_ae : (fun x ↦ ENNReal.ofReal (H x / 1)) =ᵐ[m] fun _ ↦ 1 :=
      h_one.mono fun x hx ↦ by simp [hx]
    rw [withDensity_congr_ae h_ae]
    change m.withDensity 1 = m
    rw [withDensity_one]
  rw [specificRisk_apply, himp, distRisk_self]

/-- When `StrictMonoOn (deriv φ) (Set.Ioi 0)` and required specific risk `r > 0`, the Lagrange
multiplier satisfies `0 < μ_h`. -/
theorem pureHedge_mu_pos_of_risk_pos (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn (deriv φ) (Set.Ioi 0))
    {S H : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_price : price m H = 1)
    (hH_risk : specificRisk m S H = r) (hr_pos : 0 < r)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    0 < μ_h := by
  obtain ⟨h_nn, h_zero⟩ := pureHedge_sub_mul_deriv_sub_props hφ_mono hH_pos hH_price
    hS_int hSH_int hEL
  rw [hH_risk] at h_nn h_zero
  by_contra! hle
  have hmul0 : μ_h * r = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg hle hr_pos.le) h_nn
  have hr0 : specificRisk m S H = 0 := specificRisk_eq_zero_of_ae_eq_one (h_zero hmul0)
  linarith

/-- When `StrictMonoOn (deriv φ) (Set.Ioi 0)` and required specific risk `r < 0`, the Lagrange
multiplier satisfies `μ_h < 0`. -/
theorem pureHedge_mu_neg_of_risk_neg (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn (deriv φ) (Set.Ioi 0))
    {S H : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_price : price m H = 1)
    (hH_risk : specificRisk m S H = r) (hr_neg : r < 0)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    μ_h < 0 := by
  obtain ⟨h_nn, h_zero⟩ := pureHedge_sub_mul_deriv_sub_props hφ_mono hH_pos hH_price
    hS_int hSH_int hEL
  rw [hH_risk] at h_nn h_zero
  by_contra! hge
  have hmul0 : μ_h * r = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hge hr_neg.le) h_nn
  have hr0 : specificRisk m S H = 0 := specificRisk_eq_zero_of_ae_eq_one (h_zero hmul0)
  linarith

/-- When `StrictMonoOn (deriv φ) (Set.Ioi 0)` and `0 < r`, `pureHedgeMap φ lam_h μ_h` is strictly
increasing on `{s | 0 < s ∧ lam_h + μ_h * Real.log s ∈ (deriv φ) '' Set.Ioi 0}`. -/
theorem strictMonoOn_pureHedgeMap_of_risk_pos (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn (deriv φ) (Set.Ioi 0))
    {S H : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_price : price m H = 1)
    (hH_risk : specificRisk m S H = r) (hr_pos : 0 < r)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    StrictMonoOn (pureHedgeMap φ lam_h μ_h)
      {s | 0 < s ∧ lam_h + μ_h * Real.log s ∈ (deriv φ) '' Set.Ioi 0} := by
  have hμ_pos : 0 < μ_h := pureHedge_mu_pos_of_risk_pos m hφ_mono hH_pos hH_price hH_risk
    hr_pos hS_int hSH_int hEL
  intro s₁ hs₁ s₂ hs₂ hs
  rw [pureHedgeMap_apply, pureHedgeMap_apply]
  exact strictMonoOn_invFunOn hφ_mono hs₁.2 hs₂.2
    (add_lt_add_right (mul_lt_mul_of_pos_left (Real.log_lt_log hs₁.1 hs) hμ_pos) lam_h)

/-- When `StrictMonoOn (deriv φ) (Set.Ioi 0)` and `r < 0`, `pureHedgeMap φ lam_h μ_h` is strictly
decreasing on `{s | 0 < s ∧ lam_h + μ_h * Real.log s ∈ (deriv φ) '' Set.Ioi 0}`. -/
theorem strictAntiOn_pureHedgeMap_of_risk_neg (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn (deriv φ) (Set.Ioi 0))
    {S H : Ω → ℝ} {lam_h μ_h r : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_price : price m H = 1)
    (hH_risk : specificRisk m S H = r) (hr_neg : r < 0)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    StrictAntiOn (pureHedgeMap φ lam_h μ_h)
      {s | 0 < s ∧ lam_h + μ_h * Real.log s ∈ (deriv φ) '' Set.Ioi 0} := by
  have hμ_neg : μ_h < 0 := pureHedge_mu_neg_of_risk_neg m hφ_mono hH_pos hH_price hH_risk
    hr_neg hS_int hSH_int hEL
  intro s₁ hs₁ s₂ hs₂ hs
  rw [pureHedgeMap_apply, pureHedgeMap_apply]
  exact strictMonoOn_invFunOn hφ_mono hs₂.2 hs₁.2
    (add_lt_add_right (mul_lt_mul_of_neg_left (Real.log_lt_log hs₁.1 hs) hμ_neg) lam_h)

/-- When required specific risk vanishes (`r = 0`), any Euler–Lagrange pure hedge satisfies
`H =ᵐ[m] fun _ ↦ 1`. -/
theorem pureHedge_eq_one_of_risk_zero (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn (deriv φ) (Set.Ioi 0))
    {S H : Ω → ℝ} {lam_h μ_h : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_price : price m H = 1)
    (hH_risk : specificRisk m S H = 0)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    H =ᵐ[m] fun _ ↦ 1 := by
  obtain ⟨_, h_zero⟩ := pureHedge_sub_mul_deriv_sub_props hφ_mono hH_pos hH_price
    hS_int hSH_int hEL
  exact h_zero (by rw [hH_risk, mul_zero])

/-! ### 4. Optimal Value Function Monotonicity and Envelope Argument -/

private lemma pureHedge_subgradient_gap {m : Measure Ω} {φ : ℝ → ℝ}
    (hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0))
    {S H H' : Ω → ℝ} {lam_h μ_h r r' : ℝ} (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hH'_pos : ∀ᵐ x ∂m, 0 < H' x) (hH_price : price m H = 1) (hH'_price : price m H' = 1)
    (hH_risk : specificRisk m S H = r) (hH'_risk : specificRisk m S H' = r')
    (hφH_int : Integrable (fun x ↦ φ (H x)) m) (hφH'_int : Integrable (fun x ↦ φ (H' x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hSH'_int : Integrable (fun x ↦ H' x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    let gap : Ω → ℝ := fun x ↦ φ (H' x) - (φ (H x) + (lam_h + μ_h * Real.log (S x)) * (H' x - H x))
    Integrable gap m ∧ (∀ᵐ x ∂m, 0 ≤ gap x) ∧
      ∫ x, gap x ∂m = phiDivergence m φ H' - (phiDivergence m φ H + μ_h * (r' - r)) := by
  have hH_int := integrable_of_integral_eq_one hH_price
  have hH'_int := integrable_of_integral_eq_one hH'_price
  have hdiff : ∫ x, H' x * Real.log (S x) ∂m - ∫ x, H x * Real.log (S x) ∂m = r' - r := by
    rw [specificRisk_apply, distRisk_apply, integral_impliedMeasure m hH_int.aemeasurable
      (hH_pos.mono fun _ h ↦ h.le), hH_price, div_one] at hH_risk
    rw [specificRisk_apply, distRisk_apply, integral_impliedMeasure m hH'_int.aemeasurable
      (hH'_pos.mono fun _ h ↦ h.le), hH'_price, div_one] at hH'_risk; linarith
  have hi₀ : Integrable (fun x ↦ lam_h * (H' x - H x)) m := (hH'_int.sub hH_int).const_mul lam_h
  have hi₁ : Integrable (fun x ↦ μ_h * (H' x * Real.log (S x) - H x * Real.log (S x))) m :=
    (hSH'_int.sub hSH_int).const_mul μ_h
  have hrew : (fun x ↦ (lam_h + μ_h * Real.log (S x)) * (H' x - H x)) = fun x ↦
      lam_h * (H' x - H x) + μ_h * (H' x * Real.log (S x) - H x * Real.log (S x)) := by ext x; ring
  have hΔ_int : Integrable (fun x ↦ (lam_h + μ_h * Real.log (S x)) * (H' x - H x)) m :=
    hrew ▸ hi₀.add hi₁
  have hlhs_int : Integrable (fun x ↦ φ (H x) + (lam_h + μ_h * Real.log (S x)) * (H' x - H x)) m :=
    hφH_int.add hΔ_int
  refine ⟨hφH'_int.sub hlhs_int, ?_, by
    dsimp only
    rw [integral_sub hφH'_int hlhs_int, integral_add hφH_int hΔ_int, hrew, integral_add hi₀ hi₁,
      integral_const_mul, integral_const_mul, integral_sub hH'_int hH_int,
      integral_sub hSH'_int hSH_int, ← price_apply m H', ← price_apply m H, hH'_price, hH_price,
      sub_self, mul_zero, zero_add, hdiff, ← phiDivergence_apply, ← phiDivergence_apply]⟩
  filter_upwards [hH_pos, hH'_pos, hEL] with x hx hx' hxEL
  rw [← hxEL]; have hd := hφ_diff.differentiableAt (Ioi_mem_nhds hx)
  rcases lt_trichotomy (H x) (H' x) with hlt | heq | hgt
  · have h := hφ_cvx.deriv_le_slope hx hx' hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h; linarith
  · simp [heq]
  · have h := hφ_cvx.slope_le_deriv hx' hx hgt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h; linarith

/-- For strictly convex `φ` on `(0, ∞)` with `φ 1 = 0`, `phiDivergence m φ H = 0 ↔ H =ᵐ[m] 1`. -/
theorem phiDivergence_eq_zero_iff_ae_eq_one (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_sconv : StrictConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    {H : Ω → ℝ} (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_price : price m H = 1)
    (hφH_int : Integrable (fun x ↦ φ (H x)) m) :
    phiDivergence m φ H = 0 ↔ H =ᵐ[m] fun _ ↦ 1 := by
  refine ⟨fun h0 ↦ ?_, fun h_one ↦ by
    rw [phiDivergence_apply, integral_congr_ae (h_one.mono fun x hx ↦ congrArg φ hx),
      ← phiDivergence_apply, phiDivergence_one m hφ1]⟩
  set a : ℝ := InformationTheory.fDivSubgrad φ
  have ha : ∀ t > 0, a * (t - 1) ≤ φ t := fun t ht ↦
    InformationTheory.fDivSubgrad_spec hφ_sconv.convexOn hφ1 ht
  have hH_int := integrable_of_integral_eq_one hH_price
  have ha_int : Integrable (fun x ↦ a * (H x - 1)) m :=
    (hH_int.sub (integrable_const 1)).const_mul a
  have hg_zero : (fun x ↦ φ (H x) - a * (H x - 1)) =ᵐ[m] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hH_pos.mono fun x hx ↦ sub_nonneg.mpr (ha (H x) hx))
      (hφH_int.sub ha_int)).mp <| by
        rw [integral_sub hφH_int ha_int, integral_const_mul,
          integral_sub hH_int (integrable_const 1), ← price_apply m H, hH_price, integral_const,
          probReal_univ, one_smul, sub_self, mul_zero, sub_zero, ← phiDivergence_apply, h0]
  filter_upwards [hH_pos, hg_zero] with x hx hgx
  by_contra hne
  have hlt : φ ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • H x) <
      (1 / 2 : ℝ) • φ 1 + (1 / 2 : ℝ) • φ (H x) :=
    hφ_sconv.2 zero_lt_one hx (Ne.symm hne) (by norm_num) (by norm_num) (by norm_num)
  have hle := ha _ (show (0 : ℝ) < (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • H x by
    simp only [smul_eq_mul]; positivity)
  simp only [smul_eq_mul, hφ1, mul_zero, zero_add] at hlt hle
  simp only [Pi.zero_apply] at hgx; linarith

/-- Risk-unconstrained `φ`-divergence minimization (`price m H = 1`): `H = 1` achieves global
minimum `0` and has `specificRisk m S (fun _ ↦ 1) = 0`. -/
theorem pureHedge_unconstrained_isMin_one (m : Measure Ω) [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    {S H : Ω → ℝ} (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH_price : price m H = 1)
    (hφH_int : Integrable (fun x ↦ φ (H x)) m) :
    phiDivergence m φ (fun _ ↦ 1) = 0 ∧ phiDivergence m φ (fun _ ↦ 1) ≤ phiDivergence m φ H ∧
      specificRisk m S (fun _ ↦ 1) = 0 :=
  ⟨phiDivergence_one m hφ1, (phiDivergence_one m hφ1).symm ▸ phiDivergence_nonneg m hφ_cvx hφ1
    hH_pos (integrable_of_integral_eq_one hH_price) hH_price hφH_int, specificRisk_one m S⟩

/-- Subgradient inequality: `phiDivergence m φ H + μ_h * (r' - r) ≤ phiDivergence m φ H'`. -/
theorem pureHedge_value_subgradient (m : Measure Ω) {φ : ℝ → ℝ}
    (hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0))
    {S H H' : Ω → ℝ} {lam_h μ_h r r' : ℝ} (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hH'_pos : ∀ᵐ x ∂m, 0 < H' x) (hH_price : price m H = 1) (hH'_price : price m H' = 1)
    (hH_risk : specificRisk m S H = r) (hH'_risk : specificRisk m S H' = r')
    (hφH_int : Integrable (fun x ↦ φ (H x)) m) (hφH'_int : Integrable (fun x ↦ φ (H' x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hSH'_int : Integrable (fun x ↦ H' x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) :
    phiDivergence m φ H + μ_h * (r' - r) ≤ phiDivergence m φ H' := by
  obtain ⟨_, hgap_nn, hgap_eq⟩ := pureHedge_subgradient_gap hφ_cvx hφ_diff hH_pos hH'_pos
    hH_price hH'_price hH_risk hH'_risk hφH_int hφH'_int hSH_int hSH'_int hEL
  linarith [integral_nonneg_of_ae hgap_nn]

/-- Strict subgradient inequality when `φ` is strictly convex on `(0, ∞)` and `¬ (H' =ᵐ[m] H)`. -/
theorem pureHedge_value_subgradient_strict (m : Measure Ω) {φ : ℝ → ℝ}
    (hφ_sconv : StrictConvexOn ℝ (Set.Ioi 0) φ) (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0))
    {S H H' : Ω → ℝ} {lam_h μ_h r r' : ℝ} (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hH'_pos : ∀ᵐ x ∂m, 0 < H' x) (hH_price : price m H = 1) (hH'_price : price m H' = 1)
    (hH_risk : specificRisk m S H = r) (hH'_risk : specificRisk m S H' = r')
    (hφH_int : Integrable (fun x ↦ φ (H x)) m) (hφH'_int : Integrable (fun x ↦ φ (H' x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hSH'_int : Integrable (fun x ↦ H' x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x)) (hne : ¬ H' =ᵐ[m] H) :
    phiDivergence m φ H + μ_h * (r' - r) < phiDivergence m φ H' := by
  obtain ⟨hgap_int, hgap_nn, hgap_eq⟩ := pureHedge_subgradient_gap hφ_sconv.convexOn hφ_diff
    hH_pos hH'_pos hH_price hH'_price hH_risk hH'_risk hφH_int hφH'_int hSH_int hSH'_int hEL
  by_contra! hle
  have hgap_ae := (integral_eq_zero_iff_of_nonneg_ae hgap_nn hgap_int).mp
    (le_antisymm (by linarith) (integral_nonneg_of_ae hgap_nn))
  apply hne; filter_upwards [hH_pos, hH'_pos, hEL, hgap_ae] with x hx hx' hxEL hxg
  by_contra hxne; have hd := hφ_diff.differentiableAt (Ioi_mem_nhds hx)
  simp only [Pi.zero_apply, ← hxEL] at hxg
  rcases (Ne.symm hxne).lt_or_gt with hlt | hgt
  · have h := hφ_sconv.deriv_lt_slope hx hx' hlt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at h; linarith
  · have h := hφ_sconv.slope_lt_deriv hx' hx hgt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at h; linarith

/-- Envelope theorem (`μ_h = d L*_H / dr`): if `V r = phiDivergence m φ H` at an Euler–Lagrange
minimizer `H`, `V` is upper-bounded by feasible `φ`-divergences near `r`, and `V` is differentiable
at `r`, then `HasDerivAt V μ_h r` (hence `deriv V r = μ_h`). -/
theorem pureHedge_value_hasDerivAt (m : Measure Ω) {φ : ℝ → ℝ}
    (hφ_cvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0))
    {S H : Ω → ℝ} {V : ℝ → ℝ} {lam_h μ_h r : ℝ} (hH_pos : ∀ᵐ x ∂m, 0 < H x)
    (hH_price : price m H = 1) (hH_risk : specificRisk m S H = r)
    (hφH_int : Integrable (fun x ↦ φ (H x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam_h + μ_h * Real.log (S x))
    (hVr : V r = phiDivergence m φ H)
    (hV_att : ∀ᶠ r' in 𝓝 r, ∃ H' : Ω → ℝ, (∀ᵐ x ∂m, 0 < H' x) ∧ price m H' = 1 ∧
      specificRisk m S H' = r' ∧ Integrable (fun x ↦ φ (H' x)) m ∧
      Integrable (fun x ↦ H' x * Real.log (S x)) m ∧ phiDivergence m φ H' ≤ V r')
    (hV_diff : DifferentiableAt ℝ V r) : HasDerivAt V μ_h r := by
  have hloc : IsLocalMin (fun r' : ℝ ↦ V r' - μ_h * (r' - r)) r := by
    filter_upwards [hV_att] with r' ⟨H', hH'_pos, hH'_price, hH'_risk, hφH'_int, hSH'_int, hle⟩
    linarith [pureHedge_value_subgradient m hφ_cvx hφ_diff hH_pos hH'_pos hH_price hH'_price
      hH_risk hH'_risk hφH_int hφH'_int hSH_int hSH'_int hEL]
  have hd : HasDerivAt (fun r' : ℝ ↦ V r' - μ_h * (r' - r)) (deriv V r - μ_h) r := by
    simpa [mul_one] using hV_diff.hasDerivAt.fun_sub (((hasDerivAt_id r).sub_const r).const_mul μ_h)
  exact (sub_eq_zero.mp (hloc.hasDerivAt_eq_zero hd)) ▸ hV_diff.hasDerivAt

private lemma pureHedge_value_lt_of_mul_nonneg {m : Measure Ω} [IsProbabilityMeasure m]
    {φ : ℝ → ℝ} (hφ_sconv : StrictConvexOn ℝ (Set.Ioi 0) φ)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0)) {S H H' : Ω → ℝ} {lam μ r r' : ℝ}
    (hH_pos : ∀ᵐ x ∂m, 0 < H x) (hH'_pos : ∀ᵐ x ∂m, 0 < H' x) (hH_price : price m H = 1)
    (hH'_price : price m H' = 1) (hH_risk : specificRisk m S H = r)
    (hH'_risk : specificRisk m S H' = r') (h_mul : 0 ≤ r * (r' - r)) (hne : r' ≠ r)
    (hφH_int : Integrable (fun x ↦ φ (H x)) m) (hφH'_int : Integrable (fun x ↦ φ (H' x)) m)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH_int : Integrable (fun x ↦ H x * Real.log (S x)) m)
    (hSH'_int : Integrable (fun x ↦ H' x * Real.log (S x)) m)
    (hEL : ∀ᵐ x ∂m, deriv φ (H x) = lam + μ * Real.log (S x)) :
    phiDivergence m φ H < phiDivergence m φ H' := by
  have hφ_mono := hφ_sconv.strictMonoOn_deriv fun x hx ↦ hφ_diff.differentiableAt (Ioi_mem_nhds hx)
  have hsub := pureHedge_value_subgradient m hφ_sconv.convexOn hφ_diff hH_pos hH'_pos hH_price
    hH'_price hH_risk hH'_risk hφH_int hφH'_int hSH_int hSH'_int hEL
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hμ := pureHedge_mu_neg_of_risk_neg m hφ_mono hH_pos hH_price hH_risk hr_neg hS_int
      hSH_int hEL
    have : r' < r := lt_of_le_of_ne (by nlinarith) hne; nlinarith
  · have h0_eq : phiDivergence m φ H = phiDivergence m φ (fun _ ↦ 1) := integral_congr_ae
      ((pureHedge_eq_one_of_risk_zero m hφ_mono hH_pos hH_price hH_risk hS_int hSH_int hEL).mono
        fun x hx ↦ congrArg φ hx)
    have hlt := pureHedge_value_subgradient_strict m hφ_sconv hφ_diff (lam_h := deriv φ 1)
      (μ_h := 0) (ae_of_all m fun _ ↦ zero_lt_one) hH'_pos (price_one m) hH'_price
      (specificRisk_one m S) hH'_risk (integrable_const (φ 1)) hφH'_int (by simpa using hS_int)
      hSH'_int (ae_of_all m fun _ ↦ by ring)
      (fun hae ↦ hne (hH'_risk ▸ specificRisk_eq_zero_of_ae_eq_one hae))
    linarith
  · have hμ := pureHedge_mu_pos_of_risk_pos m hφ_mono hH_pos hH_price hH_risk hr_pos hS_int
      hSH_int hEL
    have : r < r' := lt_of_le_of_ne (by nlinarith) hne.symm; nlinarith

/-- Strict monotonicity of the optimal `φ`-divergence for `0 ≤ r₁ < r₂`. -/
theorem pureHedge_value_strictMono_pos (m : Measure Ω) [IsProbabilityMeasure m] {φ : ℝ → ℝ}
    (hφ_sconv : StrictConvexOn ℝ (Set.Ioi 0) φ) (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0))
    {S H₁ H₂ : Ω → ℝ} {lam₁ μ₁ r₁ r₂ : ℝ} (hH₁_pos : ∀ᵐ x ∂m, 0 < H₁ x)
    (hH₂_pos : ∀ᵐ x ∂m, 0 < H₂ x) (hH₁_price : price m H₁ = 1) (hH₂_price : price m H₂ = 1)
    (hH₁_risk : specificRisk m S H₁ = r₁) (hH₂_risk : specificRisk m S H₂ = r₂)
    (hr₁_nn : 0 ≤ r₁) (hr_lt : r₁ < r₂) (hφH₁_int : Integrable (fun x ↦ φ (H₁ x)) m)
    (hφH₂_int : Integrable (fun x ↦ φ (H₂ x)) m) (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH₁_int : Integrable (fun x ↦ H₁ x * Real.log (S x)) m)
    (hSH₂_int : Integrable (fun x ↦ H₂ x * Real.log (S x)) m)
    (hEL₁ : ∀ᵐ x ∂m, deriv φ (H₁ x) = lam₁ + μ₁ * Real.log (S x)) :
    phiDivergence m φ H₁ < phiDivergence m φ H₂ :=
  pureHedge_value_lt_of_mul_nonneg hφ_sconv hφ_diff hH₁_pos hH₂_pos hH₁_price hH₂_price hH₁_risk
    hH₂_risk (mul_nonneg hr₁_nn (sub_pos.mpr hr_lt).le) hr_lt.ne' hφH₁_int hφH₂_int hS_int
    hSH₁_int hSH₂_int hEL₁

/-- Strict antitonicity of the optimal `φ`-divergence for `r₁ < r₂ ≤ 0`. -/
theorem pureHedge_value_strictAnti_neg (m : Measure Ω) [IsProbabilityMeasure m] {φ : ℝ → ℝ}
    (hφ_sconv : StrictConvexOn ℝ (Set.Ioi 0) φ) (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi 0))
    {S H₁ H₂ : Ω → ℝ} {lam₂ μ₂ r₁ r₂ : ℝ} (hH₁_pos : ∀ᵐ x ∂m, 0 < H₁ x)
    (hH₂_pos : ∀ᵐ x ∂m, 0 < H₂ x) (hH₁_price : price m H₁ = 1) (hH₂_price : price m H₂ = 1)
    (hH₁_risk : specificRisk m S H₁ = r₁) (hH₂_risk : specificRisk m S H₂ = r₂)
    (hr_lt : r₁ < r₂) (hr₂_np : r₂ ≤ 0) (hφH₁_int : Integrable (fun x ↦ φ (H₁ x)) m)
    (hφH₂_int : Integrable (fun x ↦ φ (H₂ x)) m) (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hSH₁_int : Integrable (fun x ↦ H₁ x * Real.log (S x)) m)
    (hSH₂_int : Integrable (fun x ↦ H₂ x * Real.log (S x)) m)
    (hEL₂ : ∀ᵐ x ∂m, deriv φ (H₂ x) = lam₂ + μ₂ * Real.log (S x)) :
    phiDivergence m φ H₂ < phiDivergence m φ H₁ :=
  pureHedge_value_lt_of_mul_nonneg hφ_sconv hφ_diff hH₂_pos hH₁_pos hH₂_price hH₁_price hH₂_risk
    hH₁_risk (mul_nonneg_of_nonpos_of_nonpos hr₂_np (sub_neg.mpr hr_lt).le) hr_lt.ne hφH₂_int
    hφH₁_int hS_int hSH₂_int hSH₁_int hEL₂

end PureHedging

end Papers.arxiv_2206_08753

end
