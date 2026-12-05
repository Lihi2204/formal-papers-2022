module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piernicola Bettiol, Carlo Mariconda,
   "Uniform boundedness for the optimal controls of a discontinuous, non-convex Bolza problem",
   arXiv:2201.06158, https://arxiv.org/abs/2201.06158. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06158.GrowthDefs

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Counterexample Witnesses for Section 2 and Section 3 Statement Discrepancies

Self-contained one-dimensional Bolza counterexamples on `EuclideanSpace ℝ (Fin 1)` under standard
Lean axioms illustrating the statement discrepancies recorded for Sections 2 and 3 of P. Bettiol
and C. Mariconda, *Uniform boundedness for the optimal controls of a discontinuous, non--convex
Bolza problem* (`arXiv:2201.06158v1`).

## Main declarations

* `Papers.arxiv_2201_06158.errata_conditionS_requires_domainPropagation`: extended-real Bolza
  problem satisfying `BasicAssumptions`, `IsStarShapedDom`, `ConditionSLiteralWitness`, lower
  semicontinuity on `domLambda`, and radial domain openness whose global minimizer admits no
  $W^{1,1}$ radial-subgradient multiplier because domain-propagating `ConditionS` fails.
* `Papers.arxiv_2201_06158.errata_superlinear_ae_vs_everywhere`: finite-valued Lagrangian on
  `[0, 1]` satisfying `BasicAssumptions` and `IsSuperlinear` where `ConditionG` fails at $s = 0$.
* `Papers.arxiv_2201_06158.errata_superlinear_without_upper_bound_fails_conditionG`: autonomous
  finite-valued Borel Lagrangian $\Lambda(s, y, u) = \|u\|^2 + \|y\|^{-1}$ ($y \neq 0$), $\|u\|^2$
  ($y = 0$), satisfying `BasicAssumptions`, `ConditionSWitness`, and everywhere superlinearity, yet
  failing `ConditionG` because $\Lambda$ is unbounded on $\|w\| = r_0, \|y\| \le K$.
* `Papers.arxiv_2201_06158.errata_sup_highPValues_requires_everywhere_starShaped`: Lagrangian on
  `[0, 1]` satisfying `BasicAssumptions`, a.e.-in-$s$ `IsStarShapedDom`, everywhere linear growth
  below, and uniform boundedness on $([0, 1] \times B_K \times B_1) \cap \mathrm{Dom}(\Lambda)$,
  for which `sSup (highPValues 0 1 Λ univ K 1) = ⊤` at $s = 0$.
* `Papers.arxiv_2201_06158.errata_conditionH_infty_fails_prop313_and_prop317`: autonomous
  radially convex extended-real Lagrangian satisfying `BasicAssumptions`, `IsStarShapedDom`,
  `ConditionSWitness`, `ConditionG`, and `IsBoundedOnWellInside` for all `χ : DistKind`, whose
  radial $r$- and $\mu$-subgradients diverge inside `{‖u‖ < c, distChi .infty ≥ ρ}`.
* `Papers.arxiv_2201_06158.errata_conditionH_fails_prop318_euclid_control`: autonomous extended
  Lagrangian $\Lambda(u) = u^2 + (1 + u)^{-1} - 1$ ($u > -1$), $+\infty$ ($u \le -1$), satisfying
  `BasicAssumptions`, `IsStarShapedDom`, `ConditionSWitness`, `ConditionG`,
  `IsBoundedOnWellInside` for `.euclid` and `.control`, lower semicontinuity, and open positive
  rays, yet failing `ConditionH` for every $B \ge 0$, $\delta \in [0, 1)$, and $\chi : DistKind$.

## Source correspondence

* Section 2.2, Condition `(S)`: `errata_conditionS_requires_domainPropagation`.
* Section 3.2, Proposition 3.3: `errata_superlinear_ae_vs_everywhere`,
  `errata_superlinear_without_upper_bound_fails_conditionG`.
* Section 3.4, Proposition 3.15(2): `errata_sup_highPValues_requires_everywhere_starShaped`.
* Section 3.4, Proposition 3.15(1), Lemma 3.17, and Proposition 3.18:
  `errata_conditionH_infty_fails_prop313_and_prop317`,
  `errata_sInf_lowPValues_eq_bot_and_not_conditionH_infty`,
  `errata_conditionH_fails_prop318_euclid_control`.

## Formalization notes

* Section 2.2, Condition `(S)`: literal Condition `(S)` without local domain propagation does
  not suffice for existence of a $W^{1,1}$ Du Bois--Reymond--Erdmann multiplier.
* Section 3.2, Proposition 3.3: `IsSuperlinear` holds for a.e. $s \in [t_0, T]$,
  whereas `ConditionG` quantifies over every $s \in [t_0, T]$, and sphere finiteness without
  uniform boundedness on $[t_0, T] \times B_K^n \times \{\|w\| = r_0\}$ does not prevent
  $\partial_\mu$-subgradients from tending to $+\infty$ as $y \to 0$.
* Section 3.4, Proposition 3.15(2): bounding `highPValues` from above requires
  star-shapedness of $\mathrm{Dom}(\Lambda)$ at every $s \in [t_0, T]$, not only a.e. $s$.
* Section 3.4, Proposition 3.15(1), Lemma 3.17, and Proposition 3.18:
  for $\chi = \infty$, $\mathrm{dist}_\infty(\omega, \mathrm{Dom}(\Lambda)^c) = +\infty$ on all of
  $\mathrm{Dom}(\Lambda)$, so boundedness of $\Lambda$ does not bound radial subgradients; for
  $\chi \in \{e, u\}$ in the extended-valued case, `sInf (lowPValues ... ρ)` can diverge to
  $-\infty$ as $\rho \to 0^+$ when `(H)` requires a $\rho$-uniform gap.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology OptimalControl
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_06158

section Helpers

private def fin1Equiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun v := v.ofLp 0
  invFun r := WithLp.toLp 2 fun _ ↦ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs, abs_abs]; rfl

private lemma abs_fin1Equiv (v : EuclideanSpace ℝ (Fin 1)) : |fin1Equiv v| = ‖v‖ := by
  rw [← Real.norm_eq_abs, fin1Equiv.norm_map]

private lemma norm_fin1Equiv_symm (r : ℝ) : ‖fin1Equiv.symm r‖ = |r| := by
  rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

private lemma deriv_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (y : ℝ → E) (s : ℝ) : deriv (L ∘ y) s = L (deriv y s) := by
  by_cases h : DifferentiableAt ℝ y s
  · exact (L.hasFDerivAt.comp_hasDerivAt s h.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt (L.comp_differentiableAt_iff.not.mpr h),
      deriv_zero_of_not_differentiableAt h, map_zero]

private lemma memW11_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) {t T : ℝ} {y : ℝ → E} (hy : MemW11 t T y) : MemW11 t T (L ∘ y) := by
  rw [memW11_iff] at hy ⊢
  refine ⟨L.lipschitzWith.comp_absolutelyContinuousOnInterval hy.1, ?_⟩
  rw [show deriv (L ∘ y) = fun s ↦ L (deriv y s) from funext (deriv_comp_linearIsometryEquiv L y)]
  exact L.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hy.2

private lemma basicAssumptions_id_zero {d : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal}
    (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hlg : HasLinearGrowthBelow 0 1 Λ univ 1 d)
    (hΛ0 : ∀ s (x : EuclideanSpace ℝ (Fin 1)), Λ s x 0 = (0 : EReal)) :
    BasicAssumptions 0 1 Λ (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
      univ univ (fun _ ↦ (0 : EReal)) 1 1 d := by
  rw [basicAssumptions_iff]
  refine ⟨zero_lt_one, hnb, hmeas, measurable_const, zero_le_one,
    fun y ↦ le_trans ContinuousLinearMap.norm_id_le (by linarith [norm_nonneg y]),
    univ_nonempty, by rw [isControlCone_iff]; intro _ _ _ _; exact mem_univ _,
    fun _ ↦ by simp, ⟨0, by simp⟩, hlg, fun t _ x _ ↦ ⟨fun _ ↦ x, fun _ ↦ 0, ?_⟩⟩
  rw [isBolzaAdmissible_iff, memW11_iff]
  refine ⟨⟨(LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩,
    measurable_const.aemeasurable, Eventually.of_forall fun _ ↦ by simp [deriv_const'], rfl,
    Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦ mem_univ _, ?_⟩
  · simp only [deriv_const']; exact MemLp.zero
  · rw [bolzaCost_def]
    have hfun : (fun s ↦ Λ s x (0 : EuclideanSpace ℝ (Fin 1))) = fun _ ↦ ((0 : ℝ) : EReal) :=
      funext fun s ↦ by simpa using hΛ0 s x
    rw [hfun, erealSetIntegral_coe_eq_integral integrableOn_zero]; simp

private lemma basicAssumptions_id_of_ae_zero_le {d : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal}
    (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hlg : HasLinearGrowthBelow 0 1 Λ univ 1 d)
    (hΛ0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), Λ s x 0 ≤ (c : EReal)) :
    BasicAssumptions 0 1 Λ (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
      univ univ (fun _ ↦ (0 : EReal)) 1 1 d := by
  rw [basicAssumptions_iff]
  refine ⟨zero_lt_one, hnb, hmeas, measurable_const, zero_le_one,
    fun y ↦ le_trans ContinuousLinearMap.norm_id_le (by linarith [norm_nonneg y]),
    univ_nonempty, by rw [isControlCone_iff]; intro _ _ _ _; exact mem_univ _,
    fun _ ↦ by simp, ⟨0, by simp⟩, hlg, fun t ht x _ ↦ ⟨fun _ ↦ x, fun _ ↦ 0, ?_⟩⟩
  rw [isBolzaAdmissible_iff, memW11_iff]
  refine ⟨⟨(LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩,
    measurable_const.aemeasurable, Eventually.of_forall fun _ ↦ by simp [deriv_const'], rfl,
    Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦ mem_univ _, ?_⟩
  · simp only [deriv_const']; exact MemLp.zero
  · obtain ⟨c, hc_ae⟩ := hΛ0 x
    have hsub : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht.1
    have hc_sub : ∀ᵐ s ∂volume.restrict (Icc t 1), Λ s x 0 ≤ (c : EReal) :=
      ae_restrict_of_ae_restrict_of_subset hsub hc_ae
    rcases (hasLinearGrowthBelow_iff 0 1 Λ univ 1 d).mp hlg with ⟨_, _, hlg_ae⟩
    have hneg₁ :
        ∫⁻ s in Icc t 1, (-Λ s x (0 : EuclideanSpace ℝ (Fin 1))).toENNReal ∂volume < ⊤ := by
      have hle : ∫⁻ s in Icc t 1, (-Λ s x (0 : EuclideanSpace ℝ (Fin 1))).toENNReal ∂volume ≤
          ∫⁻ _ in Icc t 1, ENNReal.ofReal d ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hlg_ae] with s hs
        have hbd : ((-d : ℝ) : EReal) ≤ Λ s x 0 := by
          simpa using hs x 0 (mem_univ _)
        have hneg : -Λ s x (0 : EuclideanSpace ℝ (Fin 1)) ≤ (d : EReal) := by
          simpa [EReal.neg_le_neg_iff] using EReal.neg_le_neg_iff.mpr hbd
        simpa [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hneg
      refine lt_of_le_of_lt hle ?_
      rw [setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hneg₂ : ∫⁻ _ in Icc t 1, (-(c : EReal)).toENNReal ∂volume < ⊤ := by
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal, setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [bolzaCost_def, add_zero]
    have hmono := erealSetIntegral_mono_ae hc_sub hneg₁ hneg₂
    have hconst : erealSetIntegral (fun _ ↦ (c : EReal)) t 1 =
        (((1 - t) * c : ℝ) : EReal) := by
      rw [erealSetIntegral_coe_eq_integral
        (integrableOn_const (C := c) (hs := measure_Icc_lt_top.ne))]
      simp [Real.volume_real_Icc_of_le ht.2]
    exact lt_of_le_of_lt (hmono.trans_eq hconst) (EReal.coe_lt_top _)

private lemma isBolzaAdmissible_comp_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E ≃ₗᵢ[ℝ] F) {ΛE : ℝ → E → E → EReal} {ΛF : ℝ → F → F → EReal}
    (hΛ : ∀ s y u, ΛF s (L y) (L u) = ΛE s y u) {y u : ℝ → E}
    (hadm : IsBolzaAdmissible 0 1 ΛE (fun _ ↦ ContinuousLinearMap.id ℝ E)
      univ univ (fun _ ↦ (0 : EReal)) 0 y u) :
    IsBolzaAdmissible 0 1 ΛF (fun _ ↦ ContinuousLinearMap.id ℝ F)
      univ univ (fun _ ↦ (0 : EReal)) 0 (L ∘ y) (L ∘ u) := by
  rw [isBolzaAdmissible_iff] at hadm ⊢
  refine ⟨memW11_comp_linearIsometryEquiv L hadm.1,
    L.continuous.measurable.comp_aemeasurable hadm.2.1, ?_, ?_,
    Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦ mem_univ _, ?_⟩
  · filter_upwards [hadm.2.2.1] with s hs
    rw [deriv_comp_linearIsometryEquiv L y s, hs]; simp
  · simp [hadm.2.2.2.1]
  · have hcost := hadm.2.2.2.2.2.2
    rw [bolzaCost_def] at hcost ⊢
    have hfun : (fun s ↦ ΛF s ((L ∘ y) s) ((L ∘ u) s)) = fun s ↦ ΛE s (y s) (u s) :=
      funext fun s ↦ hΛ s (y s) (u s)
    rwa [hfun]

end Helpers

section Erratum1ConditionS

/-- Counterexample on `[0, 1]` with one-dimensional state and control spaces showing that literal
time-Lipschitz Condition `(S)` (`ConditionSLiteralWitness`), together with `BasicAssumptions`,
`IsStarShapedDom`, lower semicontinuity on `domLambda`, and radial domain openness, does not
imply domain-propagating `ConditionS` and fails to yield a $W^{1,1}([0, 1])$ radial-subgradient
multiplier for a global Bolza minimizer. -/
theorem errata_conditionS_requires_domainPropagation :
    let φ : ℝ → ℝ := fun r ↦ min (r ^ 2) ((r - 3) ^ 2 - 1)
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun s _ u ↦ if s ≤ 1 / 2 ∨ ‖u‖ < 1 then (φ (u.ofLp 0) : EReal) else ⊤
    let b : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
    let y_star : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ WithLp.toLp 2 fun _ ↦ if s ≤ 1 / 2 then 3 * s else 3 / 2
    let u_star : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ WithLp.toLp 2 fun _ ↦ if s ≤ 1 / 2 then 3 else 0
    BasicAssumptions 0 1 Λ b univ univ g 1 1 5 ∧
      IsStarShapedDom 0 1 Λ ∧
      ConditionSLiteralWitness 0 1 Λ 0 0 (fun _ ↦ 0) 1 ∧
      ¬ ConditionS 0 1 Λ ∧
      IsBolzaMin 0 1 Λ b univ univ g 0 y_star u_star ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ →
        LowerSemicontinuousWithinAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Λ q.1 y q.2)
          (Icc 0 1 ×ˢ univ) (s, u)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ →
        IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) ∧
      ¬ ∃ p : ℝ → ℝ, MemW11 0 1 p ∧
        ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
          p s ∈ radialMuSubdiff Λ s (y_star s) (u_star s) := by
  intro φ Λ b g y_star u_star
  obtain ⟨hnb₀, _, hlg₀, hSlit₀, hmin₀, hlsc₀, hopen₀, hnotp₀⟩ :=
    OptimalControl.not_duBoisReymond_without_domainPropagation
  set Λ₀ : ℝ → ℝ → ℝ → EReal := fun s _ u ↦ if s ≤ 1 / 2 ∨ |u| < 1 then (φ u : EReal) else ⊤
  set y₀ : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then 3 * s else 3 / 2
  set u₀ : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then 3 else 0
  have hy_star_eq : y_star = fin1Equiv.symm ∘ y₀ := rfl
  have hu_star_eq : u_star = fin1Equiv.symm ∘ u₀ := rfl
  have hΛ_eq : ∀ s y u, Λ s y u = Λ₀ s (fin1Equiv y) (fin1Equiv u) := by
    intro s y u; dsimp only [Λ, Λ₀]; rw [abs_fin1Equiv]; rfl
  have hΛ_symm : ∀ s y u, Λ s (fin1Equiv.symm y) (fin1Equiv.symm u) = Λ₀ s y u := by
    intro s y u; rw [hΛ_eq s (fin1Equiv.symm y) (fin1Equiv.symm u)]; simp
  have hφ_cont : Continuous φ :=
    (continuous_id.pow 2).min (((continuous_id.sub continuous_const).pow 2).sub continuous_const)
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (Measurable.ite
      ((measurableSet_Iic.preimage continuous_fst.measurable).union
        (measurableSet_Iio.preimage (continuous_norm.comp continuous_snd.snd).measurable))
      (measurable_coe_real_ereal.comp
        (hφ_cont.measurable.comp
          (fin1Equiv.continuous.measurable.comp continuous_snd.snd.measurable)))
      measurable_const)
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 1 5 := by
    rw [hasLinearGrowthBelow_iff] at hlg₀ ⊢
    refine ⟨hlg₀.1, hlg₀.2.1, hlg₀.2.2.mono fun s hs y u _ ↦ ?_⟩
    rw [hΛ_eq s y u]
    simpa [Real.norm_eq_abs, abs_fin1Equiv] using hs (fin1Equiv y) (fin1Equiv u) (mem_univ _)
  refine ⟨basicAssumptions_id_zero
      (fun s y u ↦ by rw [hΛ_eq s y u]; exact hnb₀ s (fin1Equiv y) (fin1Equiv u)) hmeas hlg
      (fun s _ ↦ by
        have h0lt : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ < 1 := by simp
        have h0 : (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
        dsimp only [Λ, φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h0lt) h, h0]
        exact EReal.coe_eq_zero.mpr (by norm_num)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isStarShapedDom_iff]
    refine Eventually.of_forall fun s y u hfin r hr hr1 ↦ ?_
    have hcond : s ≤ 1 / 2 ∨ ‖u‖ < 1 := by
      by_contra hnot; dsimp only [Λ] at hfin
      exact (lt_irrefl ⊤) (ite_eq_right_iff.mpr (fun h ↦ absurd h hnot) ▸ hfin)
    have hcond_r : s ≤ 1 / 2 ∨ ‖r • u‖ < 1 := hcond.imp id fun hu ↦ by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg u) hr1) hu
    dsimp only [Λ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond_r h]; exact EReal.coe_lt_top _
  · rw [conditionSLiteralWitness_iff] at hSlit₀ ⊢
    refine ⟨hSlit₀.1, hSlit₀.2.1, hSlit₀.2.2.1, hSlit₀.2.2.2.1, ?_⟩
    filter_upwards [hSlit₀.2.2.2.2] with s hs s₁ hs₁ s₂ hs₂ y u hfin₁ hfin₂
    rw [hΛ_eq s₁ y u] at hfin₁ ⊢; rw [hΛ_eq s₂ y u] at hfin₂ ⊢; rw [hΛ_eq s y u]
    simpa [Real.norm_eq_abs, abs_fin1Equiv] using
      hs s₁ hs₁ s₂ hs₂ (fin1Equiv y) (fin1Equiv u) hfin₁ hfin₂
  · rintro hS
    rw [conditionS_iff] at hS
    rcases hS with ⟨κ, A, γ, ε_star, hSw⟩
    rw [conditionSWitness_iff] at hSw
    have hε : 0 < ε_star := hSw.2.2.1
    set δ : ℝ := min (1 / 2) (ε_star / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_eps : δ ≤ ε_star / 2 := min_le_right _ _
    have hae_sub := ae_restrict_of_ae_restrict_of_subset
      (fun s (hs : s ∈ Icc (1 / 2 - δ) (1 / 2)) ↦
        (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s ∈ Icc 0 1))
      hSw.2.2.2.2
    have hex : ∃ s ∈ Icc (1 / 2 - δ) (1 / 2),
        ∀ s₁ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc 0 1,
        ∀ s₂ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc 0 1,
        ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ → Λ s₁ y u < ⊤ ∧ Λ s₂ y u < ⊤ ∧
          |(Λ s₂ y u).toReal - (Λ s₁ y u).toReal| ≤
            (κ * (Λ s y u).toReal + A * ‖u‖ + γ s) * |s₂ - s₁| := by
      by_contra hnone
      have hae_false : ∀ᵐ s ∂volume.restrict (Icc (1 / 2 - δ) (1 / 2)), False := by
        filter_upwards [hae_sub, ae_restrict_mem measurableSet_Icc] with s hs hsmem
        exact hnone ⟨s, hsmem, hs⟩
      rw [ae_iff] at hae_false
      simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae_false
      have hvol_pos : 0 < volume (Icc (1 / 2 - δ) (1 / 2)) := by
        rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith
      exact hvol_pos.ne' hae_false
    rcases hex with ⟨s, hsmem, hs_prop⟩
    set s₁ : ℝ := 1 / 2 + δ
    have hs₁_eq : s₁ = 1 / 2 + δ := rfl
    have hs₁_mem : s₁ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc 0 1 :=
      ⟨⟨by linarith [hs₁_eq, hsmem.2, hδ_pos, hε], by linarith [hs₁_eq, hsmem.1, hδ_eps]⟩,
        ⟨by linarith [hs₁_eq, hδ_pos], by linarith [hs₁_eq, hδ_half]⟩⟩
    set u₃ : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm 3
    have hu₃_norm : ‖u₃‖ = 3 := by rw [norm_fin1Equiv_symm]; norm_num
    have hfin_s : Λ s 0 u₃ < ⊤ := by
      dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hsmem.2) h]
      exact EReal.coe_lt_top _
    have hfin_s₁ : Λ s₁ 0 u₃ < ⊤ := (hs_prop s₁ hs₁_mem s₁ hs₁_mem 0 u₃ hfin_s).1
    have htop_s₁ : Λ s₁ 0 u₃ = ⊤ := by
      dsimp only [Λ]
      exact ite_eq_right_iff.mpr fun hcond ↦
        hcond.elim (fun hle ↦ by linarith [hs₁_eq, hδ_pos]) (fun hlt ↦ by linarith [hu₃_norm])
    exact (lt_irrefl ⊤) (htop_s₁ ▸ hfin_s₁)
  · rw [hy_star_eq, hu_star_eq]; rw [isBolzaMin_iff] at hmin₀ ⊢
    refine ⟨isBolzaAdmissible_comp_equiv fin1Equiv.symm hΛ_symm hmin₀.1, fun y u hadm ↦ ?_⟩
    have hle := hmin₀.2 (fin1Equiv ∘ y) (fin1Equiv ∘ u)
      (isBolzaAdmissible_comp_equiv fin1Equiv (fun s y' u' ↦ (hΛ_eq s y' u').symm) hadm)
    rw [bolzaCost_def, bolzaCost_def] at hle ⊢
    have hf₁ : (fun s ↦ Λ s ((fin1Equiv.symm ∘ y₀) s) ((fin1Equiv.symm ∘ u₀) s)) =
        fun s ↦ Λ₀ s (y₀ s) (u₀ s) := funext fun s ↦ hΛ_symm s (y₀ s) (u₀ s)
    have hf₂ : (fun s ↦ Λ s (y s) (u s)) =
        fun s ↦ Λ₀ s ((fin1Equiv ∘ y) s) ((fin1Equiv ∘ u) s) :=
      funext fun s ↦ hΛ_eq s (y s) (u s)
    rwa [hf₁, hf₂]
  · intro s hs y u hfin
    rw [hΛ_eq s y u] at hfin
    have hlsc := hlsc₀ s hs (fin1Equiv y) (fin1Equiv u) hfin
    intro c hc; dsimp only at hc; rw [hΛ_eq s y u] at hc
    have hcont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (q.1, fin1Equiv q.2)) :=
      continuous_fst.prodMk (fin1Equiv.continuous.comp continuous_snd)
    have htend : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (q.1, fin1Equiv q.2))
        (𝓝[Icc 0 1 ×ˢ univ] (s, u)) (𝓝[Icc 0 1 ×ˢ univ] (s, fin1Equiv u)) :=
      hcont.continuousAt.continuousWithinAt.tendsto_nhdsWithin fun q hq ↦ ⟨hq.1, mem_univ _⟩
    filter_upwards [htend.eventually (hlsc c hc)] with q hq
    rwa [hΛ_eq q.1 y q.2]
  · intro s hs y u hfin
    rw [hΛ_eq s y u] at hfin
    convert hopen₀ s hs (fin1Equiv y) (fin1Equiv u) hfin using 1
    ext r; simp only [Set.mem_ofPred_eq]; rw [hΛ_eq s y (r • u), map_smul, smul_eq_mul]
  · rw [hy_star_eq, hu_star_eq]
    rintro ⟨p, hp_w11, hp_ae⟩
    refine hnotp₀ ⟨p, hp_w11, hp_ae.mono fun s hps ↦ ?_⟩
    rw [mem_radialMuSubdiff_iff] at hps ⊢
    have h_u : ∀ μ : ℝ, Λ s ((fin1Equiv.symm ∘ y₀) s) (μ⁻¹ • (fin1Equiv.symm ∘ u₀) s) =
        Λ₀ s (y₀ s) (μ⁻¹ • u₀ s) := fun μ ↦ by
      rw [hΛ_eq s ((fin1Equiv.symm ∘ y₀) s) (μ⁻¹ • (fin1Equiv.symm ∘ u₀) s)]
      simp [map_smul, smul_eq_mul]
    have h1 := h_u 1; simp only [inv_one, one_smul] at h1
    rw [← h1]
    exact ⟨hps.1, hps.2.1, fun μ hμ ↦ by rw [← h_u μ]; exact hps.2.2 μ hμ⟩

end Erratum1ConditionS

section Erratum2Superlinearity

/-- Counterexample on `[0, 1]` with one-dimensional state and control spaces showing that
almost-everywhere superlinearity (`IsSuperlinear` with $\Theta(r) = r^2$) together with
`BasicAssumptions` and everywhere-finiteness on `[0, 1]` does not imply `ConditionG`, because
modifying $\Lambda(0, y, u)$ on the null set $\{0\}$ to the convex Huber function leaves
$-1 \in \mathrm{radialMuSubdiff}\ \Lambda\ 0\ 0\ u$ for all $\|u\| > 1$. -/
theorem errata_superlinear_ae_vs_everywhere :
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u ↦ if ‖u‖ ≤ 1 then ‖u‖ ^ 2 else 2 * ‖u‖ - 1
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun s _ u ↦ if 0 < s then ((‖u‖ ^ 2 : ℝ) : EReal) else (φ u : EReal)
    let b : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
    BasicAssumptions 0 1 Λ b univ univ g 1 1 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), (s, y, u) ∈ domLambda 0 1 Λ) ∧
      IsSuperlinear 0 1 Λ univ (fun r ↦ r ^ 2) ∧
      ¬ ConditionG 0 1 Λ univ := by
  intro φ Λ b g
  have hφ_cont : Continuous φ :=
    Continuous.if_le (continuous_norm.pow 2)
      ((continuous_const.mul continuous_norm).sub continuous_const)
      continuous_norm continuous_const fun u hu ↦ by rw [hu]; norm_num
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (Measurable.ite
      (measurableSet_Ioi.preimage continuous_fst.measurable)
      (measurable_coe_real_ereal.comp ((continuous_norm.pow 2).comp continuous_snd.snd).measurable)
      (measurable_coe_real_ereal.comp (hφ_cont.comp continuous_snd.snd).measurable))
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 1 1 := by
    rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, zero_le_one, Eventually.of_forall fun s y u _ ↦ ?_⟩
    dsimp only [Λ, φ]
    split_ifs <;> exact EReal.coe_le_coe_iff.mpr (by nlinarith [norm_nonneg u])
  refine ⟨basicAssumptions_id_zero
      (fun _ _ _ ↦ by dsimp only [Λ]; split_ifs <;> exact EReal.coe_ne_bot _) hmeas hlg
      (fun _ _ ↦ by dsimp only [Λ, φ]; rw [norm_zero]; split_ifs <;> norm_num at *),
    fun s hs _ _ ↦ (mem_domLambda_iff 0 1 Λ _).mpr
      ⟨hs, by dsimp only [Λ]; split_ifs <;> exact EReal.coe_lt_top _⟩,
    ?_, ?_⟩
  · rw [isSuperlinear_iff]
    refine ⟨?_, tendsto_atTop_mono' atTop ?_ tendsto_id⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ 0} = 0)] with s hs0 hsI _ _ _
      have hspos : 0 < s := lt_of_le_of_ne hsI.1 (Ne.symm hs0)
      dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hspos h]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [id_eq, sq, mul_div_cancel_right₀ r hr.ne']
  · rw [conditionG_iff]
    intro hG
    obtain ⟨R, _, hR_spec⟩ := hG 0 le_rfl (-2)
    set r₀ : ℝ := max R 2
    have hr₀_ge_R : R ≤ r₀ := le_max_left _ _
    have hr₀_gt_1 : 1 < r₀ := lt_of_lt_of_le one_lt_two (le_max_right _ _)
    set u : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm r₀
    have hu_norm : ‖u‖ = r₀ := by rw [norm_fin1Equiv_symm, abs_of_pos (by linarith)]
    have hsub : (-1 : ℝ) ∈ radialMuSubdiff Λ 0 0 u := by
      rw [mem_radialMuSubdiff_iff]
      have hnot_le : ¬ ‖u‖ ≤ 1 := not_le.mpr (hu_norm ▸ hr₀_gt_1)
      have hΛ0 : Λ 0 0 u = ((2 * r₀ - 1 : ℝ) : EReal) := by
        dsimp only [Λ, φ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le, hu_norm]
      rw [hΛ0]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun μ hμ ↦ ?_⟩
      have hΛμ : Λ 0 0 (μ⁻¹ • u) = (φ (μ⁻¹ • u) : EReal) := by
        dsimp only [Λ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)
      rw [hΛμ, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      dsimp only [φ]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), hu_norm]
      split_ifs with hle
      · rw [show (μ⁻¹ * r₀) ^ 2 * μ = r₀ ^ 2 / μ by field_simp [hμ.ne'], le_div_iff₀ hμ]
        nlinarith [sq_nonneg (r₀ - μ)]
      · field_simp [hμ.ne']; ring_nf; exact le_rfl
    have hfin : Λ 0 0 u < ⊤ := by
      dsimp only [Λ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
      exact EReal.coe_lt_top _
    have hle := hR_spec 0 ⟨le_rfl, zero_le_one⟩ 0 (Metric.mem_closedBall_self le_rfl)
      u (mem_univ _) (hu_norm ▸ hr₀_ge_R) hfin (-1) hsub
    linarith

end Erratum2Superlinearity

section Erratum3ConditionHInfty

/-- Counterexample on `[0, 1]` with one-dimensional state and control spaces showing that the
autonomous radially convex extended-real Lagrangian $\Lambda(s, y, u) = 1 - \sqrt{1 - \|u\|}$
(`\|u\| < 1`), $+\infty$ (`\|u\| \ge 1`), satisfies `BasicAssumptions`, `IsStarShapedDom`,
`ConditionSWitness`, `ConditionG`, and `IsBoundedOnWellInside` for every `χ : DistKind`
(`.euclid`, `.control`, and `.infty`), while for `χ = .infty` its radial $r$-subgradients are
unbounded on `{‖y‖ + ‖u‖ ≤ 1, distChi .infty ≥ 1}` and its radial $\mu$-subgradients are
unbounded below on `{‖u‖ < c, distChi .infty ≥ ρ}` for every $c \ge 1$ and $\rho > 0$. -/
theorem errata_conditionH_infty_fails_prop313_and_prop317 :
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun _ _ u ↦ if ‖u‖ < 1 then ((1 - Real.sqrt (1 - ‖u‖) : ℝ) : EReal) else ⊤
    let b : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
    BasicAssumptions 0 1 Λ b univ univ g 1 1 1 ∧
      IsStarShapedDom 0 1 Λ ∧
      ConditionSWitness 0 1 Λ 0 0 (fun _ ↦ 0) 1 ∧
      ConditionG 0 1 Λ univ ∧
      (∀ χ : DistKind, IsBoundedOnWellInside 0 1 Λ χ) ∧
      (¬ ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)),
        ‖y‖ + ‖u‖ ≤ 1 → Λ s y u < ⊤ → ENNReal.ofReal 1 ≤ distChi Λ 0 1 .infty (s, y, u) →
        ∀ q ∈ radialRSubdiff Λ s y u, |q| ≤ M) ∧
      (∀ c : ℝ, 1 ≤ c → ∀ ρ : ℝ, 0 < ρ → ∀ L : ℝ,
        ∃ u : EuclideanSpace ℝ (Fin 1),
          ‖u‖ < c ∧ Λ 0 0 u < ⊤ ∧ ENNReal.ofReal ρ ≤ distChi Λ 0 1 .infty (0, 0, u) ∧
          ∃ p ∈ radialMuSubdiff Λ 0 0 u, p < L) := by
  intro Λ b g
  have hnb : ∀ s y u, Λ s y u ≠ ⊥ := fun _ _ _ ↦ by
    dsimp only [Λ]; split_ifs <;> [exact EReal.coe_ne_bot _; exact top_ne_bot]
  have hnorm_cont : Continuous
      (fun p : ℝ × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦ ‖p.2.2‖) :=
    continuous_norm.comp continuous_snd.snd
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (Measurable.ite
      (measurableSet_Iio.preimage hnorm_cont.measurable)
      (measurable_coe_real_ereal.comp
        (continuous_const.sub
          (Real.continuous_sqrt.comp (continuous_const.sub hnorm_cont))).measurable)
      measurable_const)
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 1 1 := by
    rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, zero_le_one, Eventually.of_forall fun _ _ u _ ↦ ?_⟩
    dsimp only [Λ]; split_ifs with hu1
    · rw [EReal.coe_le_coe_iff]
      linarith [Real.sqrt_le_one.mpr (by linarith [norm_nonneg u] : 1 - ‖u‖ ≤ 1)]
    · exact le_top
  have hfin_lt1 : ∀ s y (u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ → ‖u‖ < 1 := by
    intro s y u hfin; by_contra hnot; dsimp only [Λ] at hfin
    exact (lt_irrefl ⊤) (ite_eq_right_iff.mpr (fun h ↦ absurd h hnot) ▸ hfin)
  have hdist_infty : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)),
      Λ s y u < ⊤ → distChi Λ 0 1 .infty (s, y, u) = ⊤ := by
    intro s hs y u hfin
    rw [distChi_def, top_le_iff.symm]; refine le_sInf ?_
    rintro _ ⟨ω', _, hnotdom, rfl⟩
    have hne : (s, y, u) ≠ ω' := fun heq ↦
      hnotdom (heq ▸ (mem_domLambda_iff 0 1 Λ _).mpr ⟨hs, hfin⟩)
    rw [distChiPair_infty, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hex_boundary : ∀ B₀ : ℝ, 1 ≤ B₀ →
      ∃ u : EuclideanSpace ℝ (Fin 1), ‖u‖ < 1 ∧ Λ 0 0 u < ⊤ ∧
        distChi Λ 0 1 .infty (0, 0, u) = ⊤ ∧
        (∃ q ∈ radialRSubdiff Λ 0 0 u, B₀ ≤ q) ∧
        (∃ p ∈ radialMuSubdiff Λ 0 0 u, p ≤ 1 - B₀) := by
    intro B₀ hB₀
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀
    set a : ℝ := min (1 / 4) (3 / (8 * B₀))
    have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
    have ha_quart : a ≤ 1 / 4 := min_le_left _ _
    have ha_bound : a ≤ 3 / (8 * B₀) := min_le_right _ _
    set r₀ : ℝ := 1 - a ^ 2
    set u : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm r₀
    have hr₀_ge : 3 / 4 ≤ r₀ := by dsimp [r₀]; nlinarith
    have hr₀_lt1 : r₀ < 1 := by dsimp [r₀]; nlinarith
    have hu_norm : ‖u‖ = r₀ := by rw [norm_fin1Equiv_symm, abs_of_pos (by linarith)]
    have hΛu : Λ 0 0 u = ((1 - a : ℝ) : EReal) := by
      dsimp only [Λ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hu_norm ▸ hr₀_lt1) h, hu_norm,
        show 1 - r₀ = a ^ 2 by dsimp [r₀]; ring, Real.sqrt_sq ha_pos.le]
    have hfin : Λ 0 0 u < ⊤ := by rw [hΛu]; exact EReal.coe_lt_top _
    have hR : r₀ / (2 * a) ∈ radialRSubdiff Λ 0 0 u := by
      rw [mem_radialRSubdiff_iff, hΛu]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun t ht ↦ ?_⟩
      dsimp only [Λ]; rw [norm_smul, Real.norm_of_nonneg ht.le, hu_norm]
      split_ifs with htr1
      · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        set b_sq : ℝ := Real.sqrt (1 - t * r₀)
        have hb_sq : b_sq ^ 2 = 1 - t * r₀ := Real.sq_sqrt (by linarith)
        have hdiff : (t - 1) * (r₀ / (2 * a)) = (a ^ 2 - b_sq ^ 2) / (2 * a) := by
          rw [show (t - 1) * (r₀ / (2 * a)) = ((t - 1) * r₀) / (2 * a) by ring,
            show (t - 1) * r₀ = a ^ 2 - b_sq ^ 2 by rw [hb_sq]; dsimp [r₀]; ring]
        rw [hdiff]
        have hdiv : (a ^ 2 - b_sq ^ 2) / (2 * a) ≤ a - b_sq := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * a)]; nlinarith [sq_nonneg (a - b_sq)]
        linarith
      · exact le_top
    have hMu : (1 - a) - r₀ / (2 * a) ∈ radialMuSubdiff Λ 0 0 u := by
      rw [mem_radialMuSubdiff_iff_mem_radialRSubdiff (hnb 0 0), hΛu, EReal.toReal_coe]
      rwa [show 1 - a - (1 - a - r₀ / (2 * a)) = r₀ / (2 * a) by ring]
    have hq_ge : B₀ ≤ r₀ / (2 * a) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * a)]
      have hmul := mul_le_mul_of_nonneg_right ha_bound hB₀_pos.le
      have hsimp : 3 / (8 * B₀) * B₀ = 3 / 8 := by field_simp [hB₀_pos.ne']
      linarith
    exact ⟨u, hu_norm ▸ hr₀_lt1, hfin, hdist_infty 0 ⟨le_rfl, zero_le_one⟩ 0 u hfin,
      ⟨r₀ / (2 * a), hR, hq_ge⟩, ⟨(1 - a) - r₀ / (2 * a), hMu, by linarith⟩⟩
  refine ⟨basicAssumptions_id_zero hnb hmeas hlg (fun _ _ ↦ by
      dsimp only [Λ]; rw [norm_zero]; split_ifs <;> norm_num at *),
    ?_, conditionSWitness_of_autonomous (fun y u ↦ Λ 0 y u) (fun _ _ _ _ ↦ rfl) zero_lt_one,
    ?_, ?_, ?_, ?_⟩
  · rw [isStarShapedDom_iff]
    refine Eventually.of_forall fun s y u hfin r hr hr1 ↦ ?_
    have hlt : ‖r • u‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg u) hr1) (hfin_lt1 s y u hfin)
    dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; exact EReal.coe_lt_top _
  · rw [conditionG_iff]
    exact fun _ _ _ ↦ ⟨1, zero_lt_one, fun s _ y _ u _ hu1 hfin _ _ ↦
      absurd (hfin_lt1 s y u hfin) (not_lt.mpr hu1)⟩
  · intro χ; rw [isBoundedOnWellInside_iff]
    refine fun _ _ _ _ ↦ ⟨1, zero_le_one, fun s _ y u _ hfin _ ↦ ?_⟩
    have hu1 : ‖u‖ < 1 := hfin_lt1 s y u hfin
    dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu1 h, EReal.toReal_coe]
    have hle1 : Real.sqrt (1 - ‖u‖) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [norm_nonneg u])
    rw [abs_of_nonneg (by linarith)]
    linarith [Real.sqrt_nonneg (1 - ‖u‖)]
  · rintro ⟨M, hM⟩
    obtain ⟨u, hu_lt1, hfin, hdist, ⟨q, hq_mem, hq_ge⟩, _⟩ :=
      hex_boundary (max 1 (M + 1)) (le_max_left _ _)
    have hq_le := hM 0 ⟨le_rfl, zero_le_one⟩ 0 u (by simp [hu_lt1.le]) hfin
      (by rw [hdist]; exact le_top) q hq_mem
    have hq_nn : 0 ≤ q := le_trans zero_le_one (le_trans (le_max_left _ _) hq_ge)
    rw [abs_of_nonneg hq_nn] at hq_le
    linarith [le_max_right 1 (M + 1)]
  · intro c hc ρ _ L
    obtain ⟨u, hu_lt1, hfin, hdist, _, ⟨p, hp_mem, hp_le⟩⟩ :=
      hex_boundary (max 1 (2 - L)) (le_max_left _ _)
    exact ⟨u, lt_of_lt_of_le hu_lt1 hc, hfin, by rw [hdist]; exact le_top,
      p, hp_mem, by linarith [le_max_right 1 (2 - L)]⟩

/-- Direct corollary of `errata_conditionH_infty_fails_prop313_and_prop317` on `lowPValues` and
`ConditionH`: for the same autonomous radially convex Lagrangian satisfying `ConditionS`,
`ConditionG`, and `IsBoundedOnWellInside` for every `χ : DistKind`,
`sInf (lowPValues 0 1 Λ univ .infty 0 c ρ) = ⊥` for every `c ≥ 1` and `ρ > 0`, and
`¬ ConditionH 0 1 Λ univ 1 1 0 0 .infty`. -/
theorem errata_sInf_lowPValues_eq_bot_and_not_conditionH_infty :
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun _ _ u ↦ if ‖u‖ < 1 then ((1 - Real.sqrt (1 - ‖u‖) : ℝ) : EReal) else ⊤
    (∀ c : ℝ, 1 ≤ c → ∀ ρ : ℝ, 0 < ρ →
      sInf (lowPValues 0 1 Λ univ .infty 0 c ρ) = ⊥) ∧
    ¬ ConditionH 0 1 Λ univ 1 1 0 0 .infty := by
  intro Λ
  have herr := errata_conditionH_infty_fails_prop313_and_prop317
  have hbot : ∀ c : ℝ, 1 ≤ c → ∀ ρ : ℝ, 0 < ρ →
      sInf (lowPValues 0 1 Λ univ .infty 0 c ρ) = ⊥ := by
    intro c hc ρ hρ
    cases hs : sInf (lowPValues 0 1 Λ univ .infty 0 c ρ) with
    | bot => rfl
    | top =>
      obtain ⟨u, hu_c, hfin, hdist, p, hp_mem, _⟩ := herr.2.2.2.2.2.2 c hc ρ hρ 0
      have hmem : (p : EReal) ∈ lowPValues 0 1 Λ univ .infty 0 c ρ := by
        rw [mem_lowPValues_iff]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, Metric.mem_closedBall_self le_rfl, u, mem_univ u,
          hu_c, hfin, hdist, p, hp_mem, rfl⟩
      have hle := sInf_le hmem
      rw [hs] at hle
      exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top p)
    | coe r =>
      obtain ⟨u, hu_c, hfin, hdist, p, hp_mem, hp_lt⟩ := herr.2.2.2.2.2.2 c hc ρ hρ r
      have hmem : (p : EReal) ∈ lowPValues 0 1 Λ univ .infty 0 c ρ := by
        rw [mem_lowPValues_iff]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, Metric.mem_closedBall_self le_rfl, u, mem_univ u,
          hu_c, hfin, hdist, p, hp_mem, rfl⟩
      have hle := sInf_le hmem
      rw [hs, EReal.coe_le_coe_iff] at hle
      linarith
  refine ⟨hbot, ?_⟩
  rw [conditionH_iff]
  rintro ⟨κ, A, γ, ε_star, hH⟩
  rw [conditionHWitness_iff] at hH
  obtain ⟨νbar, _, c, hc, hgap⟩ := hH.2 0 le_rfl
  have hc1 : 1 < c := by
    have : cParam 0 1 1 1 0 = 1 := by simp [cParam_apply]
    linarith
  have hlt := hgap 1 zero_lt_one
  rw [hbot c hc1.le 1 zero_lt_one] at hlt
  exact not_lt_bot hlt

end Erratum3ConditionHInfty

section Erratum2bSuperlinearUpperBound

/-- Counterexample on `[0, 1]` with one-dimensional state and control spaces showing that
everywhere superlinearity ($\Lambda(s, y, u) \ge \|u\|^2$ for all $(s, y, u)$) together with
`BasicAssumptions`, `IsStarShapedDom`, `ConditionSWitness`, and everywhere finiteness on `[0, 1]`
does not imply `ConditionG` when $\Lambda(s, y, w)$ is unbounded on $\|w\| = r_0, \|y\| \le K$:
taking $\Lambda(s, y, u) = \|u\|^2 + \|y\|^{-1}$ ($y \neq 0$) and $\|u\|^2$ ($y = 0$),
every point $(0, y_R, u_R)$ with $u_R = R$ and $y_R = (R^2 + 1)^{-1}$ has $1 \in
\mathrm{radialMuSubdiff}\ \Lambda\ 0\ y_R\ u_R$. -/
theorem errata_superlinear_without_upper_bound_fails_conditionG :
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun _ y u ↦ ((‖u‖ ^ 2 + ‖y‖⁻¹ : ℝ) : EReal)
    let b :=
      fun (_ : EuclideanSpace ℝ (Fin 1)) ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
    BasicAssumptions 0 1 Λ b univ univ g 1 1 1 ∧
      IsStarShapedDom 0 1 Λ ∧
      ConditionSWitness 0 1 Λ 0 0 (fun _ ↦ 0) 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), (s, y, u) ∈ domLambda 0 1 Λ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)),
        ((‖u‖ ^ 2 : ℝ) : EReal) ≤ Λ s y u) ∧
      IsSuperlinear 0 1 Λ univ (fun r ↦ r ^ 2) ∧
      ¬ ConditionG 0 1 Λ univ := by
  intro Λ b g
  have hnb : ∀ s y u, Λ s y u ≠ ⊥ := fun _ _ _ ↦ EReal.coe_ne_bot _
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (measurable_coe_real_ereal.comp
      (((continuous_norm.pow 2).comp continuous_snd.snd).measurable.add
        ((continuous_norm.comp continuous_snd.fst).measurable.inv)))
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 1 1 := by
    rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, zero_le_one, Eventually.of_forall fun _ y u _ ↦ ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hinv : 0 ≤ ‖y‖⁻¹ := inv_nonneg.mpr (norm_nonneg y)
    nlinarith [norm_nonneg u, sq_nonneg (2 * ‖u‖ - 1)]
  refine ⟨basicAssumptions_id_of_ae_zero_le hnb hmeas hlg
      (fun x ↦ ⟨‖x‖⁻¹, Eventually.of_forall fun _ ↦ by simp [Λ]⟩),
    by rw [isStarShapedDom_iff]; exact Eventually.of_forall fun _ _ _ _ _ _ _ ↦ EReal.coe_lt_top _,
    conditionSWitness_of_autonomous (fun y u ↦ Λ 0 y u) (fun _ _ _ _ ↦ rfl) zero_lt_one,
    fun _ hs _ _ ↦ (mem_domLambda_iff 0 1 Λ _).mpr ⟨hs, EReal.coe_lt_top _⟩,
    fun _ _ y u ↦
      EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg y))),
    ?_, ?_⟩
  · rw [isSuperlinear_iff]
    refine ⟨Eventually.of_forall fun _ y u _ ↦
        EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg y))),
      tendsto_atTop_mono' atTop ?_ tendsto_id⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [id_eq, sq, mul_div_cancel_right₀ r hr.ne']
  · rw [conditionG_iff]
    intro hG
    obtain ⟨R, _, hR_spec⟩ := hG 1 zero_le_one 0
    set r_u : ℝ := max R 1
    have hr_u_ge1 : 1 ≤ r_u := le_max_right R 1
    set u : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm r_u
    set y : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm ((r_u ^ 2 + 1)⁻¹)
    have hu_norm : ‖u‖ = r_u := by rw [norm_fin1Equiv_symm, abs_of_pos (by linarith)]
    have hy_pos : 0 < (r_u ^ 2 + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hy_norm : ‖y‖ = (r_u ^ 2 + 1)⁻¹ := by
      rw [norm_fin1Equiv_symm, abs_of_pos hy_pos]
    have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hy_norm]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hsub : (1 : ℝ) ∈ radialMuSubdiff Λ 0 y u := by
      rw [mem_radialMuSubdiff_iff]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun μ hμ ↦ ?_⟩
      dsimp only [Λ]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), hu_norm, hy_norm, inv_inv,
        ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hsq : 0 ≤ r_u ^ 2 * (μ - 1) ^ 2 / μ := by positivity
      have hid : ((μ⁻¹ * r_u) ^ 2 + (r_u ^ 2 + 1)) * μ -
          (r_u ^ 2 + (r_u ^ 2 + 1) + (μ - 1) * 1) = r_u ^ 2 * (μ - 1) ^ 2 / μ := by
        field_simp [hμ.ne']; ring
      linarith
    have hle := hR_spec 0 ⟨le_rfl, zero_le_one⟩ y hy_mem u (mem_univ _)
      (hu_norm ▸ le_max_left R 1) (EReal.coe_lt_top _) 1 hsub
    linarith

end Erratum2bSuperlinearUpperBound

section Erratum3bSupHighPValues

/-- Counterexample on `[0, 1]` with one-dimensional state and control spaces showing that
bounding `highPValues` from above requires star-shapedness of $\mathrm{Dom}(\Lambda)$ at every
$s \in [t_0, T]$, not only for a.e. $s$: taking $\Lambda(s, y, u) = \|u\|^2$ for $s > 0$ and
$\Lambda(0, y, u) = 2$ if $\|u\| = 2$, $+\infty$ otherwise, satisfies `BasicAssumptions`,
`IsStarShapedDom` (a.e.), everywhere linear growth below, and boundedness on
$([0, 1] \times \overline{B}_K \times \overline{B}_1) \cap \mathrm{Dom}(\Lambda)$, yet
`sSup (highPValues 0 1 Λ univ K 1) = ⊤` for every $K \ge 0$. -/
theorem errata_sup_highPValues_requires_everywhere_starShaped :
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun s _ u ↦ if 0 < s then ((‖u‖ ^ 2 : ℝ) : EReal)
        else if ‖u‖ = 2 then (2 : EReal) else ⊤
    let b : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
    BasicAssumptions 0 1 Λ b univ univ g 1 1 2 ∧
      IsStarShapedDom 0 1 Λ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)),
        ((‖u‖ - 2 : ℝ) : EReal) ≤ Λ s y u) ∧
      (∀ K : ℝ, 0 ≤ K → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) K,
        ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          Λ s y w < ⊤ → |(Λ s y w).toReal| ≤ 1 ∧ (Λ s y w).toReal ≤ 1) ∧
      (∀ K : ℝ, 0 ≤ K → sSup (highPValues 0 1 Λ univ K 1) = ⊤) := by
  intro Λ b g
  have hnb : ∀ s y u, Λ s y u ≠ ⊥ := fun _ _ _ ↦ by
    dsimp only [Λ]
    split_ifs <;> [exact EReal.coe_ne_bot _; exact EReal.coe_ne_bot _; exact top_ne_bot]
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (Measurable.ite
      (measurableSet_Ioi.preimage continuous_fst.measurable)
      (measurable_coe_real_ereal.comp ((continuous_norm.pow 2).comp continuous_snd.snd).measurable)
      (Measurable.ite
        ((measurableSet_singleton (2 : ℝ)).preimage
          (continuous_norm.comp continuous_snd.snd).measurable)
        measurable_const measurable_const))
  have hlg_all : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)),
      ((‖u‖ - 2 : ℝ) : EReal) ≤ Λ s y u := by
    intro s _ _ u
    dsimp only [Λ]
    split_ifs with hs hu2
    · rw [EReal.coe_le_coe_iff]; nlinarith [norm_nonneg u, sq_nonneg (2 * ‖u‖ - 1)]
    · rw [hu2]; norm_num
    · exact le_top
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 1 2 := by
    rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, by norm_num, (ae_restrict_mem measurableSet_Icc).mono fun s hs y u _ ↦ ?_⟩
    simpa using hlg_all s hs y u
  have hΛ0_ae : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), Λ s x 0 ≤ (c : EReal) := by
    intro x
    refine ⟨0, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ 0} = 0)] with s hs0 hsI
    have hspos : 0 < s := lt_of_le_of_ne hsI.1 (Ne.symm hs0)
    dsimp only [Λ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hspos h]
    simp
  refine ⟨basicAssumptions_id_of_ae_zero_le hnb hmeas hlg hΛ0_ae, ?_, hlg_all, ?_, ?_⟩
  · rw [isStarShapedDom_iff, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ 0} = 0)] with s hs0 hsI y u _ r _ _
    have hspos : 0 < s := lt_of_le_of_ne hsI.1 (Ne.symm hs0)
    dsimp only [Λ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hspos h]
    exact EReal.coe_lt_top _
  · intro K _ s _ y _ w hw hfin
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hspos : 0 < s := by
      by_contra hnot
      have hw2 : ‖w‖ ≠ 2 := by linarith
      dsimp only [Λ] at hfin
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        ite_eq_right_iff.mpr fun h ↦ absurd h hw2] at hfin
      exact (lt_irrefl ⊤) hfin
    dsimp only [Λ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hspos h, EReal.toReal_coe]
    have hsq1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact ⟨hsq1, hsq1⟩
  · intro K hK
    set u₀ : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm 2
    have hu₀_norm : ‖u₀‖ = 2 := by rw [norm_fin1Equiv_symm]; norm_num
    have hΛu₀ : Λ 0 0 u₀ = (2 : EReal) := by
      dsimp only [Λ]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
        ite_eq_left_iff.mpr fun h ↦ absurd hu₀_norm h]
    have hmem : ∀ p : ℝ, (p : EReal) ∈ highPValues 0 1 Λ univ K 1 := by
      intro p
      rw [mem_highPValues_iff]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, Metric.mem_closedBall_self hK, u₀, mem_univ _,
        by linarith [hu₀_norm], by rw [hΛu₀]; exact EReal.coe_lt_top _, p, ?_, rfl⟩
      rw [mem_radialMuSubdiff_iff]
      refine ⟨by rw [hΛu₀]; exact EReal.coe_ne_bot _, by rw [hΛu₀]; exact EReal.coe_ne_top _,
        fun μ hμ ↦ ?_⟩
      by_cases hμ1 : μ = 1
      · subst hμ1; simp [hΛu₀]
      · have hnorm_ne : ‖μ⁻¹ • u₀‖ ≠ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), hu₀_norm]
          intro heq
          apply hμ1
          have : μ⁻¹ * 2 = 2 := heq
          have : μ * (μ⁻¹ * 2) = μ * 2 := congrArg (μ * ·) this
          rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul] at this
          linarith
        have htop : Λ 0 0 (μ⁻¹ • u₀) = ⊤ := by
          dsimp only [Λ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
            ite_eq_right_iff.mpr fun h ↦ absurd h hnorm_ne]
        rw [htop, EReal.top_mul_coe_of_pos hμ]
        exact le_top
    cases hs : sSup (highPValues 0 1 Λ univ K 1) with
    | top => rfl
    | bot =>
      have hle := le_sSup (hmem 0)
      rw [hs] at hle
      exact absurd hle (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe r =>
      have hle := le_sSup (hmem (r + 1))
      rw [hs, EReal.coe_le_coe_iff] at hle
      linarith

end Erratum3bSupHighPValues

section Erratum3cProp318EuclidControl

private def prop318F (r : ℝ) : ℝ := r ^ 2 + (1 + r)⁻¹ - 1

private def prop318P (r : ℝ) : ℝ := -r ^ 2 - r ^ 2 / (1 + r) ^ 2

private lemma prop318_radial_identity {r μ : ℝ} (hr : -1 < r) (hμ : 0 < μ) (hμr : 0 < μ + r) :
    prop318F (μ⁻¹ * r) * μ - (prop318F r + (μ - 1) * prop318P r) =
      (μ - 1) ^ 2 * r ^ 2 * (1 / μ + 1 / ((1 + r) ^ 2 * (μ + r))) := by
  have h1r : 1 + r ≠ 0 := by linarith
  have h1μr : 1 + μ⁻¹ * r ≠ 0 := by
    have heq : 1 + μ⁻¹ * r = (μ + r) / μ := by field_simp [hμ.ne']
    rw [heq]
    exact div_ne_zero hμr.ne' hμ.ne'
  dsimp only [prop318F, prop318P]
  field_simp [hμ.ne', h1r, hμr.ne', h1μr]
  ring

private lemma prop318_mem_radialMuSubdiff {s : ℝ} {y u : EuclideanSpace ℝ (Fin 1)}
    (hr : -1 < u.ofLp 0) :
    prop318P (u.ofLp 0) ∈
      radialMuSubdiff
        (fun _ _ w ↦ if -1 < w.ofLp 0
          then ((w.ofLp 0 ^ 2 + (1 + w.ofLp 0)⁻¹ - 1 : ℝ) : EReal) else ⊤)
        s y u := by
  set r : ℝ := u.ofLp 0
  rw [mem_radialMuSubdiff_iff]
  have hΛu : (if -1 < u.ofLp 0
      then ((u.ofLp 0 ^ 2 + (1 + u.ofLp 0)⁻¹ - 1 : ℝ) : EReal) else ⊤) =
      (prop318F r : EReal) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hr h
  rw [hΛu]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun μ hμ ↦ ?_⟩
  have hsmul : (μ⁻¹ • u).ofLp 0 = μ⁻¹ * r := rfl
  rw [hsmul]
  by_cases hμr : -1 < μ⁻¹ * r
  · have hpos : 0 < μ + r := by
      have hmul : μ * (-1) < μ * (μ⁻¹ * r) := mul_lt_mul_of_pos_left hμr hμ
      rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul] at hmul
      linarith
    change (prop318F r : EReal) + ((μ - 1 : ℝ) : EReal) * (prop318P r : EReal) ≤
      (if -1 < μ⁻¹ * r then (prop318F (μ⁻¹ * r) : EReal) else ⊤) * (μ : EReal)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hμr h, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hnn : 0 ≤ (μ - 1) ^ 2 * r ^ 2 * (1 / μ + 1 / ((1 + r) ^ 2 * (μ + r))) := by
      have h1 : 0 < 1 + r := by linarith
      positivity
    linarith [prop318_radial_identity hr hμ hpos]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hμr, EReal.top_mul_coe_of_pos hμ]
    exact le_top

private lemma prop318_eq_of_mem_radialMuSubdiff {s : ℝ} {y u : EuclideanSpace ℝ (Fin 1)} {p : ℝ}
    (hr : -1 < u.ofLp 0)
    (hp : p ∈
      radialMuSubdiff
        (fun _ _ w ↦ if -1 < w.ofLp 0
          then ((w.ofLp 0 ^ 2 + (1 + w.ofLp 0)⁻¹ - 1 : ℝ) : EReal) else ⊤)
        s y u) :
    p = prop318P (u.ofLp 0) := by
  set r : ℝ := u.ofLp 0
  set p₀ : ℝ := prop318P r
  set C : ℝ := r ^ 2 * (2 + 2 / (1 + r) ^ 3)
  have h1r : 0 < 1 + r := by linarith
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  rw [mem_radialMuSubdiff_iff] at hp
  have hΛu : (if -1 < u.ofLp 0
      then ((u.ofLp 0 ^ 2 + (1 + u.ofLp 0)⁻¹ - 1 : ℝ) : EReal) else ⊤) =
      (prop318F r : EReal) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hr h
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ε ≤ (1 + r) / 2 → |p - p₀| ≤ ε * C := by
    intro ε hε hε_half hε_r
    have hμ₁_pos : 0 < 1 + ε := by linarith
    have hμ₁_r_pos : 0 < (1 + ε) + r := by linarith
    have hμ₁_inv : -1 < (1 + ε)⁻¹ * r := by
      have hlt : -(1 + ε) < r := by linarith
      calc -1 = (1 + ε)⁻¹ * -(1 + ε) := by field_simp [hμ₁_pos.ne']
        _ < (1 + ε)⁻¹ * r := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hμ₁_pos)
    have h1 := hp.2.2 (1 + ε) hμ₁_pos
    rw [hΛu] at h1
    have hsmul₁ : ((1 + ε)⁻¹ • u).ofLp 0 = (1 + ε)⁻¹ * r := rfl
    change (prop318F r : EReal) + ((1 + ε - 1 : ℝ) : EReal) * (p : EReal) ≤
      (if -1 < ((1 + ε)⁻¹ • u).ofLp 0
        then (prop318F (((1 + ε)⁻¹ • u).ofLp 0) : EReal) else ⊤) * ((1 + ε : ℝ) : EReal) at h1
    rw [hsmul₁, ite_eq_left_iff.mpr fun h ↦ absurd hμ₁_inv h, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have hid₁ := prop318_radial_identity hr hμ₁_pos hμ₁_r_pos
    have hstep₁ : ε * (p - p₀) ≤
        ε ^ 2 * r ^ 2 * (1 / (1 + ε) + 1 / ((1 + r) ^ 2 * ((1 + ε) + r))) := by
      linarith
    have hterm₁ : 1 / (1 + ε) + 1 / ((1 + r) ^ 2 * ((1 + ε) + r)) ≤ 2 + 2 / (1 + r) ^ 3 := by
      have ha : 1 / (1 + ε) ≤ 2 := by rw [div_le_iff₀ hμ₁_pos]; linarith
      have hb : 1 / ((1 + r) ^ 2 * ((1 + ε) + r)) ≤ 2 / (1 + r) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (1 + r)]
      linarith
    have hub_ε : ε * (p - p₀) ≤ ε * (ε * C) := by
      have hmul := mul_le_mul_of_nonneg_left hterm₁ (by positivity : 0 ≤ ε ^ 2 * r ^ 2)
      calc ε * (p - p₀) ≤ ε ^ 2 * r ^ 2 * (1 / (1 + ε) + 1 / ((1 + r) ^ 2 * ((1 + ε) + r))) :=
            hstep₁
        _ ≤ ε ^ 2 * r ^ 2 * (2 + 2 / (1 + r) ^ 3) := hmul
        _ = ε * (ε * C) := by dsimp only [C]; ring
    have hub : p - p₀ ≤ ε * C := (mul_le_mul_iff_right₀ hε).mp hub_ε
    have hμ₂_ge : 1 / 2 ≤ 1 - ε := by linarith
    have hμ₂_pos : 0 < 1 - ε := by linarith
    have hμ₂_r_ge : (1 + r) / 2 ≤ (1 - ε) + r := by linarith
    have hμ₂_r_pos : 0 < (1 - ε) + r := by linarith
    have hμ₂_inv : -1 < (1 - ε)⁻¹ * r := by
      have hlt : -(1 - ε) < r := by linarith
      calc -1 = (1 - ε)⁻¹ * -(1 - ε) := by field_simp [hμ₂_pos.ne']
        _ < (1 - ε)⁻¹ * r := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hμ₂_pos)
    have h2 := hp.2.2 (1 - ε) hμ₂_pos
    rw [hΛu] at h2
    have hsmul₂ : ((1 - ε)⁻¹ • u).ofLp 0 = (1 - ε)⁻¹ * r := rfl
    change (prop318F r : EReal) + ((1 - ε - 1 : ℝ) : EReal) * (p : EReal) ≤
      (if -1 < ((1 - ε)⁻¹ • u).ofLp 0
        then (prop318F (((1 - ε)⁻¹ • u).ofLp 0) : EReal) else ⊤) * ((1 - ε : ℝ) : EReal) at h2
    rw [hsmul₂, ite_eq_left_iff.mpr fun h ↦ absurd hμ₂_inv h, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    have hid₂ := prop318_radial_identity hr hμ₂_pos hμ₂_r_pos
    have hstep₂ : ε * (p₀ - p) ≤
        ε ^ 2 * r ^ 2 * (1 / (1 - ε) + 1 / ((1 + r) ^ 2 * ((1 - ε) + r))) := by
      linarith
    have hterm₂ : 1 / (1 - ε) + 1 / ((1 + r) ^ 2 * ((1 - ε) + r)) ≤ 2 + 2 / (1 + r) ^ 3 := by
      have ha : 1 / (1 - ε) ≤ 2 := by rw [div_le_iff₀ hμ₂_pos]; linarith
      have hb : 1 / ((1 + r) ^ 2 * ((1 - ε) + r)) ≤ 2 / (1 + r) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (1 + r)]
      linarith
    have hlb_ε : ε * (p₀ - p) ≤ ε * (ε * C) := by
      have hmul := mul_le_mul_of_nonneg_left hterm₂ (by positivity : 0 ≤ ε ^ 2 * r ^ 2)
      calc ε * (p₀ - p) ≤ ε ^ 2 * r ^ 2 * (1 / (1 - ε) + 1 / ((1 + r) ^ 2 * ((1 - ε) + r))) :=
            hstep₂
        _ ≤ ε ^ 2 * r ^ 2 * (2 + 2 / (1 + r) ^ 3) := hmul
        _ = ε * (ε * C) := by dsimp only [C]; ring
    have hlb : -(ε * C) ≤ p - p₀ := by linarith [(mul_le_mul_iff_right₀ hε).mp hlb_ε]
    exact abs_le.mpr ⟨hlb, hub⟩
  by_contra hne
  have hpos : 0 < |p - p₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε : ℝ := min (1 / 2) (min ((1 + r) / 2) (|p - p₀| / (2 * (C + 1))))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hle := hbound ε hε_pos (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hε_C : ε ≤ |p - p₀| / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hlt : ε * C < |p - p₀| := by
    have h1 : ε * C ≤ |p - p₀| / (2 * (C + 1)) * C := mul_le_mul_of_nonneg_right hε_C hC_nn
    have h2 : |p - p₀| / (2 * (C + 1)) * C = (|p - p₀| / 2) * (C / (C + 1)) := by field_simp
    have h3 : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h4 : (|p - p₀| / 2) * (C / (C + 1)) < |p - p₀| / 2 :=
      mul_lt_of_lt_one_right (by linarith) h3
    linarith
  linarith

/-- Counterexample on `[0, 1]` with one-dimensional state and control spaces showing that for
extended-valued Lagrangians, Condition `(G)` together with `BasicAssumptions`, `IsStarShapedDom`,
`ConditionSWitness`, `IsBoundedOnWellInside` (for `.euclid` and `.control`), lower semicontinuity
on `domLambda`, and open positive rays does not imply `ConditionH` for any `χ ∈ {.euclid,
.control, .infty}`: taking $\Lambda(s, y, u) = u^2 + (1 + u)^{-1} - 1$ for $u > -1$ and $+\infty$
for $u \le -1$, $\inf \mathrm{lowPValues}(\chi, 0, c, \rho) \to -\infty$ as $\rho \to 0^+$. -/
theorem errata_conditionH_fails_prop318_euclid_control :
    let Λ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun _ _ w ↦ if -1 < w.ofLp 0
        then ((w.ofLp 0 ^ 2 + (1 + w.ofLp 0)⁻¹ - 1 : ℝ) : EReal) else ⊤
    let b : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let g : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
    BasicAssumptions 0 1 Λ b univ univ g 1 1 2 ∧
      IsStarShapedDom 0 1 Λ ∧
      ConditionSWitness 0 1 Λ 0 0 (fun _ ↦ 0) 1 ∧
      ConditionG 0 1 Λ univ ∧
      IsBoundedOnWellInside 0 1 Λ .euclid ∧
      IsBoundedOnWellInside 0 1 Λ .control ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ →
        LowerSemicontinuousWithinAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Λ q.1 y q.2)
          (Icc 0 1 ×ˢ univ) (s, u)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (y u : EuclideanSpace ℝ (Fin 1)), Λ s y u < ⊤ →
        IsOpen {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤}) ∧
      (∀ B δ : ℝ, 0 ≤ B → δ ∈ Ico (0 : ℝ) 1 → ∀ χ : DistKind,
        ¬ ConditionH 0 1 Λ univ 1 2 B δ χ) := by
  intro Λ b g
  have hnb : ∀ s y w, Λ s y w ≠ ⊥ := fun _ _ _ ↦ by
    dsimp only [Λ]; split_ifs <;> [exact EReal.coe_ne_bot _; exact top_ne_bot]
  have hr_cont : Continuous
      (fun p : ℝ × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦ p.2.2.ofLp 0) :=
    fin1Equiv.continuous.comp continuous_snd.snd
  have hF_meas : Measurable (fun r : ℝ ↦ prop318F r) :=
    (measurable_id.pow_const 2).add ((measurable_const.add measurable_id).inv) |>.sub
      measurable_const
  have hmeas : LebesgueBorelMeasurable Λ :=
    lebesgueBorelMeasurable_of_measurable (Measurable.ite
      (measurableSet_Ioi.preimage hr_cont.measurable)
      (measurable_coe_real_ereal.comp (hF_meas.comp hr_cont.measurable))
      measurable_const)
  have hlg : HasLinearGrowthBelow 0 1 Λ univ 1 2 := by
    rw [hasLinearGrowthBelow_iff]
    refine ⟨zero_lt_one, by norm_num, Eventually.of_forall fun _ _ u _ ↦ ?_⟩
    dsimp only [Λ]; split_ifs with hu
    · rw [EReal.coe_le_coe_iff]
      have hpos_inv : 0 ≤ (1 + u.ofLp 0)⁻¹ := inv_nonneg.mpr (by linarith)
      have hnorm : ‖u‖ = |u.ofLp 0| := (abs_fin1Equiv u).symm
      nlinarith [hnorm, sq_abs (u.ofLp 0), sq_nonneg (2 * |u.ofLp 0| - 1)]
    · exact le_top
  have hΛ_lt_top_iff : ∀ s y (w : EuclideanSpace ℝ (Fin 1)), Λ s y w < ⊤ ↔ -1 < w.ofLp 0 := by
    intro s y w
    refine ⟨fun hfin ↦ ?_, fun hr ↦ ?_⟩
    · by_contra hnot; dsimp only [Λ] at hfin
      exact (lt_irrefl ⊤) (ite_eq_right_iff.mpr (fun h ↦ absurd h hnot) ▸ hfin)
    · dsimp only [Λ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]; exact EReal.coe_lt_top _
  have hbnd_control : IsBoundedOnWellInside 0 1 Λ .control := by
    rw [isBoundedOnWellInside_iff]
    intro C ρ hC hρ
    refine ⟨C ^ 2 + ρ⁻¹ + 1, by positivity, fun s hs y u hyu hfin hdist ↦ ?_⟩
    have hr : -1 < u.ofLp 0 := (hΛ_lt_top_iff s y u).mp hfin
    have hnot_dom : (s, y, fin1Equiv.symm (-1)) ∉ domLambda 0 1 Λ := by
      rw [mem_domLambda_iff]
      intro hdom
      have hlt := (hΛ_lt_top_iff s y (fin1Equiv.symm (-1))).mp hdom.2
      change (-1 : ℝ) < -1 at hlt
      linarith
    have hdist_le : distChi Λ 0 1 .control (s, y, u) ≤ ENNReal.ofReal (u.ofLp 0 + 1) := by
      rw [distChi_def]
      refine sInf_le ⟨(s, y, fin1Equiv.symm (-1)), hs, hnot_dom, ?_⟩
      rw [distChiPair_control, ite_eq_left ⟨rfl, rfl⟩]
      have hu_diff : ‖u - fin1Equiv.symm (-1)‖ = u.ofLp 0 + 1 := by
        have : u - fin1Equiv.symm (-1) = fin1Equiv.symm (u.ofLp 0 + 1) := by
          ext i; fin_cases i; change u.ofLp 0 - (-1 : ℝ) = u.ofLp 0 + 1; ring
        rw [this, norm_fin1Equiv_symm, abs_of_pos (by linarith)]
      rw [hu_diff]
    have hρ_le : ρ ≤ u.ofLp 0 + 1 :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (hdist.trans hdist_le)
    have huC : |u.ofLp 0| ≤ C := by
      change |fin1Equiv u| ≤ C
      rw [abs_fin1Equiv]
      linarith [norm_nonneg y]
    have hu_sq : u.ofLp 0 ^ 2 ≤ C ^ 2 := by
      nlinarith [sq_abs (u.ofLp 0), abs_nonneg (u.ofLp 0)]
    have hinv_le : (1 + u.ofLp 0)⁻¹ ≤ ρ⁻¹ :=
      (inv_le_inv₀ (by linarith) hρ).mpr (by linarith)
    dsimp only [Λ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, EReal.toReal_coe, abs_le]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (1 + u.ofLp 0)⁻¹ := inv_nonneg.mpr (by linarith)
      nlinarith [sq_nonneg (u.ofLp 0), inv_nonneg.mpr hρ.le]
    · linarith
  have hbnd_euclid : IsBoundedOnWellInside 0 1 Λ .euclid := by
    rw [isBoundedOnWellInside_iff]
    intro C ρ hC hρ
    obtain ⟨M, hM, hM_spec⟩ :=
      (isBoundedOnWellInside_iff 0 1 Λ .control).mp hbnd_control C ρ hC hρ
    exact ⟨M, hM, fun s hs y u hyu hfin hdist ↦
      hM_spec s hs y u hyu hfin (hdist.trans (distChi_euclid_le_control Λ 0 1 _))⟩
  have hnot_euclid :
      ∀ B δ : ℝ, 0 ≤ B → δ ∈ Ico (0 : ℝ) 1 → ¬ ConditionH 0 1 Λ univ 1 2 B δ .euclid := by
    intro B δ hB hδ
    rw [conditionH_iff]
    rintro ⟨κ, A, γ, ε_star, hH⟩
    rw [conditionHWitness_iff] at hH
    obtain ⟨νbar, hνbar, c, hc, hgap⟩ := hH.2 0 le_rfl
    have hc_gt1 : 1 < c := by
      have hc2 : 2 ≤ cParam δ 1 1 2 B := by
        rw [cParam_apply]
        have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
        rw [one_mul, le_div_iff₀ h1δ]
        linarith
      linarith
    set u_hi : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm νbar
    have hu_hi_norm : ‖u_hi‖ = νbar := by rw [norm_fin1Equiv_symm, abs_of_pos hνbar]
    have hu_hi_gt : -1 < u_hi.ofLp 0 := by change -1 < νbar; linarith
    have hmem_hi : (prop318P νbar : EReal) ∈ highPValues 0 1 Λ univ 0 νbar := by
      rw [mem_highPValues_iff]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, Metric.mem_closedBall_self le_rfl, u_hi, mem_univ _,
        hu_hi_norm.ge, (hΛ_lt_top_iff 0 0 u_hi).mpr hu_hi_gt, prop318P νbar,
        prop318_mem_radialMuSubdiff hu_hi_gt, rfl⟩
    set M₀ : ℝ := prop318P νbar + phiParam 0 1 κ A 1 2 γ B
    have hM₀_le : (M₀ : EReal) ≤
        sSup (highPValues 0 1 Λ univ 0 νbar) + (phiParam 0 1 κ A 1 2 γ B : EReal) := by
      rw [show (M₀ : EReal) = (prop318P νbar : EReal) + (phiParam 0 1 κ A 1 2 γ B : EReal) from
        EReal.coe_add _ _]
      exact add_le_add (le_sSup hmem_hi) le_rfl
    set ρ₁ : ℝ := min (1 / 2) (1 / (4 * max (1 - M₀) 1))
    have hρ₁_pos : 0 < ρ₁ := lt_min (by norm_num) (by positivity)
    have hρ₁_half : ρ₁ ≤ 1 / 2 := min_le_left _ _
    have hρ₁_bound : ρ₁ ≤ 1 / (4 * max (1 - M₀) 1) := min_le_right _ _
    set u_lo : EuclideanSpace ℝ (Fin 1) := fin1Equiv.symm (-1 + ρ₁)
    have hr_lo : u_lo.ofLp 0 = -1 + ρ₁ := rfl
    have hu_lo_gt : -1 < u_lo.ofLp 0 := by rw [hr_lo]; linarith
    have hu_lo_lt_c : ‖u_lo‖ < c := by
      rw [norm_fin1Equiv_symm, abs_of_nonpos (by linarith)]
      linarith
    have hdist_lo : ENNReal.ofReal ρ₁ ≤ distChi Λ 0 1 .euclid (0, 0, u_lo) := by
      rw [distChi_def]
      refine le_sInf ?_
      rintro _ ⟨⟨s', y', u'⟩, hs', hnot_dom, rfl⟩
      have hu'_le : u'.ofLp 0 ≤ -1 := by
        by_contra hlt
        exact hnot_dom
          ((mem_domLambda_iff 0 1 Λ _).mpr ⟨hs', (hΛ_lt_top_iff s' y' u').mpr (not_le.mp hlt)⟩)
      rw [distChiPair_euclid]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub_ge : ρ₁ ≤ |u_lo.ofLp 0 - u'.ofLp 0| := by
        rw [abs_of_nonneg (by linarith [hr_lo, hu'_le])]
        linarith [hr_lo, hu'_le]
      have hnorm_ge : ρ₁ ≤ ‖u_lo - u'‖ := by
        have heq : ‖u_lo - u'‖ = |u_lo.ofLp 0 - u'.ofLp 0| := by
          rw [← abs_fin1Equiv]; rfl
        linarith
      exact le_trans hnorm_ge (Real.le_sqrt_of_sq_le (by
        nlinarith [sq_nonneg (0 - s'), sq_nonneg ‖(0 : EuclideanSpace ℝ (Fin 1)) - y'‖]))
    have hmem_lo : (prop318P (-1 + ρ₁) : EReal) ∈ lowPValues 0 1 Λ univ .euclid 0 c ρ₁ := by
      rw [mem_lowPValues_iff]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, Metric.mem_closedBall_self le_rfl, u_lo, mem_univ _,
        hu_lo_lt_c, (hΛ_lt_top_iff 0 0 u_lo).mpr hu_lo_gt, hdist_lo, prop318P (-1 + ρ₁),
        prop318_mem_radialMuSubdiff hu_lo_gt, rfl⟩
    have hP_lt_M₀ : prop318P (-1 + ρ₁) < M₀ := by
      dsimp only [prop318P]
      have hr_sq : 1 / 4 ≤ (-1 + ρ₁) ^ 2 := by nlinarith
      have h1r_eq : 1 + (-1 + ρ₁) = ρ₁ := by ring
      rw [h1r_eq]
      have hρ₁_sq : ρ₁ ^ 2 ≤ ρ₁ := by nlinarith
      have hdiv_ge : 4 * max (1 - M₀) 1 ≤ 1 / ρ₁ := by
        rw [le_div_iff₀ hρ₁_pos]
        have h1 := mul_le_mul_of_nonneg_right hρ₁_bound (by positivity : 0 ≤ 4 * max (1 - M₀) 1)
        rwa [mul_comm, one_div_mul_cancel (by positivity)] at h1
      have hinv_sq : 1 / ρ₁ ≤ 1 / ρ₁ ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hρ₁_pos) hρ₁_sq
      have hquot : (-1 + ρ₁) ^ 2 / ρ₁ ^ 2 ≥ max (1 - M₀) 1 := by
        calc max (1 - M₀) 1 = (1 / 4) * (4 * max (1 - M₀) 1) := by ring
          _ ≤ (1 / 4) * (1 / ρ₁) := by linarith
          _ ≤ (-1 + ρ₁) ^ 2 * (1 / ρ₁) := mul_le_mul_of_nonneg_right hr_sq (by positivity)
          _ ≤ (-1 + ρ₁) ^ 2 * (1 / ρ₁ ^ 2) := mul_le_mul_of_nonneg_left hinv_sq (sq_nonneg _)
          _ = (-1 + ρ₁) ^ 2 / ρ₁ ^ 2 := by ring
      linarith [le_max_left (1 - M₀) 1, le_max_right (1 - M₀) 1]
    have hbot_lt := hgap ρ₁ hρ₁_pos
    have hcontra := lt_of_le_of_lt hM₀_le (lt_of_lt_of_le hbot_lt (sInf_le hmem_lo))
    rw [EReal.coe_lt_coe_iff] at hcontra
    linarith
  refine ⟨basicAssumptions_id_zero hnb hmeas hlg (fun _ _ ↦ by
      have h0 : (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 := rfl
      dsimp only [Λ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [h0]) h, h0]
      norm_num),
    ?_, conditionSWitness_of_autonomous (fun y u ↦ Λ 0 y u) (fun _ _ _ _ ↦ rfl) zero_lt_one,
    ?_, hbnd_euclid, hbnd_control, ?_, ?_, ?_⟩
  · rw [isStarShapedDom_iff]
    refine Eventually.of_forall fun s y u hfin r hr hr1 ↦ ?_
    have hu : -1 < u.ofLp 0 := (hΛ_lt_top_iff s y u).mp hfin
    rw [hΛ_lt_top_iff s y (r • u)]
    change -1 < r * u.ofLp 0
    rcases le_total 0 (u.ofLp 0) with hnn | hneg
    · nlinarith
    · nlinarith
  · rw [conditionG_iff]
    intro K _ M
    refine ⟨Real.sqrt (max (-M) 0) + 1, by positivity, fun s _ y _ u _ huR hfin p hp ↦ ?_⟩
    have hr : -1 < u.ofLp 0 := (hΛ_lt_top_iff s y u).mp hfin
    rw [prop318_eq_of_mem_radialMuSubdiff hr hp]
    set R : ℝ := Real.sqrt (max (-M) 0) + 1
    have hR_nn : 0 ≤ R := by positivity
    have hnorm : |u.ofLp 0| = ‖u‖ := abs_fin1Equiv u
    have hsq : max (-M) 0 ≤ u.ofLp 0 ^ 2 := by
      have h1 : Real.sqrt (max (-M) 0) ≤ |u.ofLp 0| := by linarith
      calc max (-M) 0 = (Real.sqrt (max (-M) 0)) ^ 2 := (Real.sq_sqrt (le_max_right _ _)).symm
        _ ≤ |u.ofLp 0| ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (max (-M) 0)]) h1
        _ = u.ofLp 0 ^ 2 := sq_abs _
    dsimp only [prop318P]
    have hdiv_nn : 0 ≤ u.ofLp 0 ^ 2 / (1 + u.ofLp 0) ^ 2 := by positivity
    linarith [le_max_left (-M) 0]
  · intro s _ y u hfin c hc
    have hu : -1 < u.ofLp 0 := (hΛ_lt_top_iff s y u).mp hfin
    dsimp only [Λ] at hc
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h] at hc
    have hcont_r : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2.ofLp 0) (s, u) :=
      (fin1Equiv.continuous.comp continuous_snd).continuousAt
    have h1 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 1) in 𝓝 (s, u), -1 < q.2.ofLp 0 :=
      hcont_r.preimage_mem_nhds (Ioi_mem_nhds hu)
    have hcont_F : ContinuousAt
        (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (prop318F (q.2.ofLp 0) : EReal)) (s, u) := by
      refine continuous_coe_real_ereal.continuousAt.comp ?_
      have hden : 1 + u.ofLp 0 ≠ 0 := by linarith
      exact (((hcont_r.pow 2).add ((continuousAt_const.add hcont_r).inv₀ hden)).sub
        continuousAt_const)
    have h2 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 1) in 𝓝 (s, u),
        c < (prop318F (q.2.ofLp 0) : EReal) :=
      hcont_F.preimage_mem_nhds (Ioi_mem_nhds hc)
    filter_upwards [(h1.and h2).filter_mono nhdsWithin_le_nhds] with q ⟨hq1, hq2⟩
    dsimp only [Λ]
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd hq1 h]
  · intro s _ y u _
    have hset : {r : ℝ | 0 < r ∧ Λ s y (r • u) < ⊤} =
        {r : ℝ | 0 < r} ∩ {r : ℝ | -1 < r * u.ofLp 0} := by
      ext r; simp only [mem_ofPred_eq, mem_inter_iff, hΛ_lt_top_iff]; rfl
    rw [hset]
    exact isOpen_Ioi.inter (isOpen_Ioi.preimage (continuous_id.mul continuous_const))
  · intro B δ hB hδ χ
    cases χ with
    | euclid => exact hnot_euclid B δ hB hδ
    | control => exact fun h ↦ hnot_euclid B δ hB hδ (ConditionH.euclid_of_control h)
    | infty =>
      exact fun h ↦
        hnot_euclid B δ hB hδ (ConditionH.euclid_of_control (ConditionH.control_of_infty h))

end Erratum3cProp318EuclidControl

end Papers.arxiv_2201_06158

end
