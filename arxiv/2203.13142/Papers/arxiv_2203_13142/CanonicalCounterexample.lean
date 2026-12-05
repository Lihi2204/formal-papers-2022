module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.CanonicalCoordinates

/-!
# Counterexample: Non-Simple Interior Critical Point in `M₀`

This module formalizes an explicit point `nonSimpleCounterexamplePt : WCoordM0` in the open
Dubrovin-Frobenius manifold `M₀` admitting a double interior critical point of `λ̄` at `z = 1 / 2`,
together with an explicit nonzero kernel vector showing that the canonical-coordinate isomorphism
`Ψ` (`canonicalPsi`) fails to be injective without the generic `SimpleCritPts` hypothesis.

## Main declarations

* `Papers.arxiv_2203_13142.nonSimpleCounterexampleWCoord`: the coordinate triple
  `(z + z²/10 - z³/10, 0, log (1 / 160))`.
* `Papers.arxiv_2203_13142.nonSimpleCounterexamplePt`: verified element of `WCoordM0`.
* `Papers.arxiv_2203_13142.not_simpleCritPts_nonSimpleCounterexamplePt`: proof that
  `λ̄''(1/2) = 0`.
* `Papers.arxiv_2203_13142.not_injective_canonicalPsi_nonSimpleCounterexamplePt`: explicit
  nonzero vector in `ker (canonicalPsi nonSimpleCounterexamplePt)`.

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §3.2–3.5: sharp counterexample for
  unguarded Proposition 3.3 / Corollary 3.4 / Proposition 3.12 without `SimpleCritPts`.

## Formalization notes

See `Papers/arxiv_2203_13142/README.md` (`## Formalization Notes`, Note 1).
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set TauCeti Topology TopologicalSpace
open scoped Real ENNReal

/-- Explicit `(w, v, u)`-coordinate triple `(z + z²/10 - z³/10, 0, log(1/160))` in `M₀` admitting a
double interior critical point of `λ̄` at `z = 1/2`. -/
def nonSimpleCounterexampleWCoord : WCoordPoint :=
  ⟨coordZ + (1 / 10 : ℂ) • coordZ ^ 2 - (1 / 10 : ℂ) • coordZ ^ 3, 0,
    Complex.log (1 / 160 : ℂ)⟩

private lemma exp_counterexample_u :
    Complex.exp nonSimpleCounterexampleWCoord.u = (1 / 160 : ℂ) :=
  Complex.exp_log (by norm_num)

private lemma projLe_counterexample_w : projLe 0 nonSimpleCounterexampleWCoord.w = 0 :=
  laurentCoeff_ext fun k ↦ by
    have hp2 : coordZ ^ 2 = coordZPow 2 := (coordZPow_natCast 2).symm
    have hp3 : coordZ ^ 3 = coordZPow 3 := (coordZPow_natCast 3).symm
    rw [laurentCoeff_projLe, map_zero]
    split_ifs with hk
    · rw [nonSimpleCounterexampleWCoord, hp2, hp3]
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
    · rfl

private lemma projGe_counterexample_w :
    projGe 1 nonSimpleCounterexampleWCoord.w = nonSimpleCounterexampleWCoord.w := by
  have h := projGe_add_projLe_sub_one 1 nonSimpleCounterexampleWCoord.w
  rw [sub_self, projLe_counterexample_w, add_zero] at h
  exact h

private lemma wCoordLambda_counterexample :
    wCoordLambda nonSimpleCounterexampleWCoord = coordZ - (1 / 160 : ℂ) • coordZInv := by
  rw [wCoordLambda_def, projLe_counterexample_w, exp_counterexample_u]
  simp [nonSimpleCounterexampleWCoord]

private lemma wCoordBarLambda_counterexample :
    wCoordBarLambda nonSimpleCounterexampleWCoord =
      (1 / 10 : ℂ) • coordZ ^ 2 - (1 / 10 : ℂ) • coordZ ^ 3 + (1 / 160 : ℂ) • coordZInv := by
  rw [wCoordBarLambda_def, projGe_counterexample_w, exp_counterexample_u]
  simp only [nonSimpleCounterexampleWCoord, map_zero, add_zero]; abel

private lemma deriv_counterexample_w :
    derivCircle nonSimpleCounterexampleWCoord.w =
      1 + (1 / 5 : ℂ) • coordZ - (3 / 10 : ℂ) • coordZ ^ 2 := by
  have h2 : derivCircle (coordZ ^ 2) = (2 : ℂ) • coordZ := by
    rw [← coordZPow_natCast 2, derivCircle_coordZPow]; simp
  have h3 : derivCircle (coordZ ^ 3) = (3 : ℂ) • coordZ ^ 2 := by
    rw [← coordZPow_natCast 3, derivCircle_coordZPow,
      show ((3 : ℕ) : ℤ) - 1 = ((2 : ℕ) : ℤ) by rfl, coordZPow_natCast]
    simp
  rw [nonSimpleCounterexampleWCoord, map_sub, map_add, derivCircle_coordZ, derivCircle.map_smul,
    derivCircle.map_smul, h2, h3, smul_smul, smul_smul]
  norm_num

private lemma deriv_counterexample_lam :
    derivCircle (wCoordLambda nonSimpleCounterexampleWCoord) =
      1 + (1 / 160 : ℂ) • coordZInv ^ 2 := by
  rw [wCoordLambda_counterexample, map_sub, derivCircle_coordZ, derivCircle.map_smul,
    derivCircle_coordZInv, smul_neg, sub_neg_eq_add]

private lemma deriv2_counterexample_lam :
    derivCircle (derivCircle (wCoordLambda nonSimpleCounterexampleWCoord)) =
      (-(1 / 80 : ℂ)) • coordZInv ^ 3 := by
  have hp2 : coordZInv ^ 2 = coordZPow (-2) := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_pow _ _ hz, evalCircle_coordZInv hz, evalCircle_coordZPow _ hz,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  have hp3 : coordZInv ^ 3 = coordZPow (-3) := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_pow _ _ hz, evalCircle_coordZInv hz, evalCircle_coordZPow _ hz,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  rw [deriv_counterexample_lam, map_add, derivCircle.map_one_eq_zero, zero_add,
    derivCircle.map_smul, hp2, derivCircle_coordZPow, smul_smul, show (-2 - 1 : ℤ) = -3 by rfl,
    ← hp3]
  congr 1; norm_num

private lemma deriv_counterexample_barLam :
    derivCircle (wCoordBarLambda nonSimpleCounterexampleWCoord) =
      (1 / 5 : ℂ) • coordZ - (3 / 10 : ℂ) • coordZ ^ 2 - (1 / 160 : ℂ) • coordZInv ^ 2 := by
  have h2 : derivCircle (coordZ ^ 2) = (2 : ℂ) • coordZ := by
    rw [← coordZPow_natCast 2, derivCircle_coordZPow]; simp
  have h3 : derivCircle (coordZ ^ 3) = (3 : ℂ) • coordZ ^ 2 := by
    rw [← coordZPow_natCast 3, derivCircle_coordZPow,
      show ((3 : ℕ) : ℤ) - 1 = ((2 : ℕ) : ℤ) by rfl, coordZPow_natCast]
    simp
  rw [wCoordBarLambda_counterexample, map_add, map_sub, derivCircle.map_smul, derivCircle.map_smul,
    derivCircle.map_smul, h2, h3, derivCircle_coordZInv, smul_smul, smul_smul, smul_neg,
    ← sub_eq_add_neg]
  norm_num

private lemma deriv2_counterexample_barLam :
    derivCircle (derivCircle (wCoordBarLambda nonSimpleCounterexampleWCoord)) =
      algebraMap ℂ HolomorphicCircle (1 / 5 : ℂ) - (3 / 5 : ℂ) • coordZ +
        (1 / 80 : ℂ) • coordZInv ^ 3 := by
  have h2 : derivCircle (coordZ ^ 2) = (2 : ℂ) • coordZ := by
    rw [← coordZPow_natCast 2, derivCircle_coordZPow]; simp
  have hp2 : coordZInv ^ 2 = coordZPow (-2) := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_pow _ _ hz, evalCircle_coordZInv hz, evalCircle_coordZPow _ hz,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  have hp3 : coordZInv ^ 3 = coordZPow (-3) := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_pow _ _ hz, evalCircle_coordZInv hz, evalCircle_coordZPow _ hz,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  rw [deriv_counterexample_barLam, map_sub, map_sub, derivCircle.map_smul, derivCircle.map_smul,
    derivCircle.map_smul, derivCircle_coordZ, h2, hp2, derivCircle_coordZPow, smul_smul, smul_smul,
    show (-2 - 1 : ℤ) = -3 by rfl, ← hp3, ← Algebra.algebraMap_eq_smul_one]
  refine evalCircle_ext fun z hz ↦ ?_
  simp only [evalCircle_add, evalCircle_sub, evalCircle_smul, evalCircle_algebraMap _ hz,
    evalCircle_coordZ hz, evalCircle_pow _ _ hz, evalCircle_coordZInv hz]
  push_cast; ring

private lemma norm_sub_ne_zero_of_lt {a b : ℂ} (h : ‖b‖ < ‖a‖) : a + b ≠ 0 := by
  intro heq
  have h1 : ‖a‖ = ‖b‖ := by
    have : a = -b := eq_neg_of_add_eq_zero_left heq
    rw [this, norm_neg]
  linarith

private lemma counterexample_poly_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + (1 / 10 : ℂ) * z - (1 / 10 : ℂ) * z ^ 2 ≠ 0 := by
  have hlt : ‖(1 / 10 : ℂ) * z - (1 / 10 : ℂ) * z ^ 2‖ < ‖(1 : ℂ)‖ := by
    have h1 : ‖(1 / 10 : ℂ) * z - (1 / 10 : ℂ) * z ^ 2‖ ≤
        ‖(1 / 10 : ℂ) * z‖ + ‖(1 / 10 : ℂ) * z ^ 2‖ := norm_sub_le _ _
    simp only [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat] at h1 ⊢
    nlinarith [norm_nonneg z]
  simpa [add_sub_assoc] using norm_sub_ne_zero_of_lt hlt

private lemma isInM0_counterexample :
    IsInM0 (wCoordToManifold nonSimpleCounterexampleWCoord) := by
  have hT1 : CondT1 (wCoordToManifold nonSimpleCounterexampleWCoord) := by
    rw [condT1_iff, todaBarLambda_wCoordToManifold, laurentCoeff_neg_one_wCoordBarLambda,
      exp_counterexample_u]
    norm_num
  have hT2 : CondT2 (wCoordToManifold nonSimpleCounterexampleWCoord) := condT2_iff.mpr fun z hz ↦ by
    rw [todaW_wCoordToManifold, deriv_counterexample_w]
    simp only [evalCircle_sub, evalCircle_add, evalCircle_one hz, evalCircle_smul,
      evalCircle_coordZ hz, evalCircle_pow _ _ hz]
    have hlt : ‖(1 / 5 : ℂ) * z - (3 / 10 : ℂ) * z ^ 2‖ < ‖(1 : ℂ)‖ := by
      have h1 := norm_sub_le ((1 / 5 : ℂ) * z) ((3 / 10 : ℂ) * z ^ 2)
      simp only [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat,
        mem_unitCircle_iff.mp hz, one_pow, mul_one] at h1 ⊢
      linarith
    simpa [add_sub_assoc] using norm_sub_ne_zero_of_lt hlt
  have hT3 : CondT3 (wCoordToManifold nonSimpleCounterexampleWCoord) := by
    rw [condT3_iff]
    refine ⟨fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · rw [todaW_wCoordToManifold, nonSimpleCounterexampleWCoord] at heq
      simp only [evalCircle_sub, evalCircle_add, evalCircle_coordZ hz₁, evalCircle_coordZ hz₂,
        evalCircle_smul, evalCircle_pow _ _ hz₁, evalCircle_pow _ _ hz₂] at heq
      have hfac : (z₁ - z₂) * (1 + ((1 / 10 : ℂ) * (z₁ + z₂) -
          (1 / 10 : ℂ) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2))) = 0 := by linear_combination heq
      have hlt : ‖(1 / 10 : ℂ) * (z₁ + z₂) - (1 / 10 : ℂ) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)‖ <
          ‖(1 : ℂ)‖ := by
        have h1 := norm_sub_le ((1 / 10 : ℂ) * (z₁ + z₂))
          ((1 / 10 : ℂ) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2))
        have h2 : ‖z₁ + z₂‖ ≤ 2 := by
          have := norm_add_le z₁ z₂
          rw [mem_unitCircle_iff.mp hz₁, mem_unitCircle_iff.mp hz₂] at this; linarith
        have h3 : ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2‖ ≤ 3 := by
          have ha := norm_add_le (z₁ ^ 2 + z₁ * z₂) (z₂ ^ 2)
          have hb := norm_add_le (z₁ ^ 2) (z₁ * z₂)
          simp only [norm_pow, norm_mul, mem_unitCircle_iff.mp hz₁,
            mem_unitCircle_iff.mp hz₂] at ha hb
          linarith
        simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat] at h1 ⊢
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (norm_sub_ne_zero_of_lt hlt))
    · rw [todaW_wCoordToManifold, nonSimpleCounterexampleWCoord]
      simp only [evalCircle_sub, evalCircle_add, evalCircle_coordZ hz, evalCircle_smul,
        evalCircle_pow _ _ hz]
      rw [show z + (1 / 10 : ℂ) * z ^ 2 - (1 / 10 : ℂ) * z ^ 3 =
          z * (1 + (1 / 10 : ℂ) * z - (1 / 10 : ℂ) * z ^ 2) by ring]
      exact mul_ne_zero (ne_zero_of_mem_unitCircle hz)
        (counterexample_poly_ne_zero (mem_unitCircle_iff.mp hz).le)
    · let W : ℂ → ℂ := fun z ↦ z + (1 / 10 : ℂ) * z ^ 2 - (1 / 10 : ℂ) * z ^ 3
      let G : ℂ → ℂ := fun z ↦ 1 + (1 / 10 : ℂ) * z - (1 / 10 : ℂ) * z ^ 2
      let q : ℂ → ℂ := fun z ↦ ((1 / 10 : ℂ) - (1 / 5 : ℂ) * z) / G z
      have hW_eq : evalCircle (todaW (wCoordToManifold nonSimpleCounterexampleWCoord)) ∘
          circleMap 0 1 = fun θ ↦ W (circleMap 0 1 θ) := funext fun θ ↦ by
        have hS := circleMap_mem_unitCircle θ
        simp only [Function.comp_apply, todaW_wCoordToManifold, nonSimpleCounterexampleWCoord,
          evalCircle_sub, evalCircle_add, evalCircle_coordZ hS, evalCircle_smul,
          evalCircle_pow _ _ hS, W]
      have hdW : ∀ z : ℂ,
          HasDerivAt W (1 + (1 / 5 : ℂ) * z - (3 / 10 : ℂ) * z ^ 2) z := fun z ↦ by
        have h2 : HasDerivAt (fun ζ : ℂ ↦ (1 / 10 : ℂ) * ζ ^ 2)
            ((1 / 10 : ℂ) * (2 * z ^ 1)) z := (hasDerivAt_pow 2 z).const_mul _
        have h3 : HasDerivAt (fun ζ : ℂ ↦ (1 / 10 : ℂ) * ζ ^ 3)
            ((1 / 10 : ℂ) * (3 * z ^ 2)) z := (hasDerivAt_pow 3 z).const_mul _
        have hsum : HasDerivAt W
            (1 + (1 / 10 : ℂ) * (2 * z ^ 1) - (1 / 10 : ℂ) * (3 * z ^ 2)) z :=
          ((hasDerivAt_id z).add h2).sub h3
        convert hsum using 1; ring
      have hdcomp : ∀ θ : ℝ, HasDerivAt (fun t ↦ W (circleMap 0 1 t))
          ((1 + (1 / 5 : ℂ) * circleMap 0 1 θ - (3 / 10 : ℂ) * (circleMap 0 1 θ) ^ 2) *
            deriv (circleMap 0 1) θ) θ := fun θ ↦ by
        have h := (hdW (circleMap 0 1 θ)).scomp θ (hasDerivAt_circleMap 0 1 θ)
        rw [← deriv_circleMap 0 1 θ, smul_eq_mul, mul_comm] at h
        exact h
      have havoid : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), W (circleMap 0 1 θ) ≠ 0 := fun θ _ ↦ by
        have hS := circleMap_mem_unitCircle θ
        dsimp only [W]
        rw [show circleMap 0 1 θ + (1 / 10 : ℂ) * circleMap 0 1 θ ^ 2 -
            (1 / 10 : ℂ) * circleMap 0 1 θ ^ 3 =
            circleMap 0 1 θ * G (circleMap 0 1 θ) by dsimp [G]; ring]
        exact mul_ne_zero (ne_zero_of_mem_unitCircle hS)
          (counterexample_poly_ne_zero (mem_unitCircle_iff.mp hS).le)
      have hcontW : Continuous (fun θ : ℝ ↦ W (circleMap 0 1 θ)) := by
        dsimp only [W]; fun_prop
      have hcontD : Continuous (fun θ : ℝ ↦ deriv (fun t ↦ W (circleMap 0 1 t)) θ) := by
        have hdeq : (fun θ : ℝ ↦ deriv (fun t ↦ W (circleMap 0 1 t)) θ) =
            fun θ ↦ (1 + (1 / 5 : ℂ) * circleMap 0 1 θ - (3 / 10 : ℂ) * circleMap 0 1 θ ^ 2) *
              (circleMap 0 1 θ * Complex.I) := funext fun θ ↦ by
          rw [(hdcomp θ).deriv, deriv_circleMap]
        rw [hdeq]; fun_prop
      have hint := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
        hcontW.continuousOn havoid (hcontD.intervalIntegrable _ _)
      rw [hW_eq, TauCeti.Contour.windingNumber_eq_integral_of_avoidance
        hcontW.continuousOn havoid hint]
      have hq_an : AnalyticOnNhd ℂ q closedUnitDisc :=
        (analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).div
          ((analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).sub
            (analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)))
          (fun z hz ↦ counterexample_poly_ne_zero (mem_closedUnitDisc_iff.mp hz))
      let qC : HolomorphicCircle := ofFunCircle q (hq_an.mono unitCircle_subset_closedUnitDisc)
      have hq_mem : qC ∈ holomorphicD0Submodule := by
        have h := (holomorphicD0AlgEquiv (holomorphicGerms.ofFun q hq_an)).2
        simpa [holomorphicD0AlgEquiv_apply_coe, holomorphicGerms.restrict_ofFun, ofFunCircle_def,
          qC] using h
      have hcirc : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (W (circleMap 0 1 θ) - 0)⁻¹ * deriv (fun t ↦ W (circleMap 0 1 t)) θ) =
          ∮ z in C(0, 1), z ^ (-(-1 : ℤ) - 1) * evalCircle (coordZInv + qC) z := by
        rw [circleIntegral]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hS := circleMap_mem_unitCircle θ
        have hz0 := ne_zero_of_mem_unitCircle hS
        have hG0 := counterexample_poly_ne_zero (mem_unitCircle_iff.mp hS).le
        rw [(hdcomp θ).deriv, sub_zero, show -(-1 : ℤ) - 1 = 0 by omega, zpow_zero, one_mul,
          evalCircle_add, evalCircle_coordZInv hS, evalCircle_ofFunCircle _ _ hS, smul_eq_mul]
        dsimp only [W, q, G] at hG0 ⊢
        have hWfac : circleMap 0 1 θ + (1 / 10 : ℂ) * circleMap 0 1 θ ^ 2 -
            (1 / 10 : ℂ) * circleMap 0 1 θ ^ 3 =
            circleMap 0 1 θ * (1 + (1 / 10 : ℂ) * circleMap 0 1 θ -
              (1 / 10 : ℂ) * circleMap 0 1 θ ^ 2) := by ring
        have hG10 : (10 : ℂ) + circleMap 0 1 θ - circleMap 0 1 θ ^ 2 ≠ 0 :=
          fun h ↦ hG0 (by linear_combination (1 / 10 : ℂ) * h)
        rw [hWfac]; field_simp [hz0, hG0, hG10]; ring
      rw [hcirc, ← laurentCoeff_def (-1) (coordZInv + qC), map_add, laurentCoeff_coordZInv,
        ite_eq_left_iff.mpr (by intro h; exact absurd rfl h),
        (mem_holomorphicD0Submodule_iff.mp hq_mem) (-1) (by omega), add_zero]
  have hT4 : CondT4 (wCoordToManifold nonSimpleCounterexampleWCoord) :=
      condT4_iff.mpr fun z hz ↦ by
    rw [derivCircle_todaSigma _ hT2,
      evalCircle_divCircle _ (isNonvanishingOnCircle_iff.mpr fun w hw ↦ by
        rw [evalCircle_pow _ _ hw]; exact pow_ne_zero 2 (condT2_iff.mp hT2 w hw)) hz,
      div_ne_zero_iff]
    refine ⟨?_, by rw [evalCircle_pow _ _ hz]; exact pow_ne_zero 2 (condT2_iff.mp hT2 z hz)⟩
    rw [todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold, deriv2_counterexample_lam,
      deriv_counterexample_lam, deriv2_counterexample_barLam, deriv_counterexample_barLam]
    simp only [evalCircle_sub, evalCircle_mul, evalCircle_add, evalCircle_one hz, evalCircle_smul,
      evalCircle_pow _ _ hz, evalCircle_coordZ hz, evalCircle_coordZInv hz,
      evalCircle_algebraMap _ hz]
    have hzn : ‖z‖ = 1 := mem_unitCircle_iff.mp hz
    have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hzn, inv_one]
    let A : ℂ := -((1 / 5 : ℂ) - (3 / 5 : ℂ) * z)
    let bl1 : ℂ := (1 / 5 : ℂ) * z - (3 / 10 : ℂ) * z ^ 2 - (1 / 160 : ℂ) * z⁻¹ ^ 2
    let bl2 : ℂ := (1 / 5 : ℂ) - (3 / 5 : ℂ) * z + (1 / 80 : ℂ) * z⁻¹ ^ 3
    let R : ℂ := -((1 / 80 : ℂ) * z⁻¹ ^ 3 + (1 / 160 : ℂ) * z⁻¹ ^ 2 * bl2 +
      (1 / 80 : ℂ) * z⁻¹ ^ 3 * bl1)
    have hA : (2 / 5 : ℝ) ≤ ‖A‖ := by
      have h1 := norm_sub_norm_le ((3 / 5 : ℂ) * z) (1 / 5 : ℂ)
      have h2 : ‖(3 / 5 : ℂ) * z - 1 / 5‖ = ‖A‖ := by
        dsimp only [A]; rw [show -((1 / 5 : ℂ) - (3 / 5 : ℂ) * z) = (3 / 5 : ℂ) * z - 1 / 5 by ring]
      simp only [h2, norm_mul, norm_div, norm_one, Complex.norm_ofNat, hzn, mul_one] at h1
      linarith
    have hbl1 : ‖bl1‖ ≤ 1 := by
      have h1 := norm_sub_le ((1 / 5 : ℂ) * z - (3 / 10 : ℂ) * z ^ 2) ((1 / 160 : ℂ) * z⁻¹ ^ 2)
      have h2 := norm_sub_le ((1 / 5 : ℂ) * z) ((3 / 10 : ℂ) * z ^ 2)
      simp only [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, hzn, hzi, one_pow,
        mul_one] at h1 h2
      linarith
    have hbl2 : ‖bl2‖ ≤ 1 := by
      have h1 := norm_add_le ((1 / 5 : ℂ) - (3 / 5 : ℂ) * z) ((1 / 80 : ℂ) * z⁻¹ ^ 3)
      have h2 := norm_sub_le (1 / 5 : ℂ) ((3 / 5 : ℂ) * z)
      simp only [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, hzn, hzi, one_pow,
        mul_one] at h1 h2
      linarith
    have hR : ‖R‖ < ‖A‖ := by
      have h1 : ‖R‖ = ‖(1 / 80 : ℂ) * z⁻¹ ^ 3 + (1 / 160 : ℂ) * z⁻¹ ^ 2 * bl2 +
          (1 / 80 : ℂ) * z⁻¹ ^ 3 * bl1‖ := norm_neg _
      have h2 := norm_add_le ((1 / 80 : ℂ) * z⁻¹ ^ 3 + (1 / 160 : ℂ) * z⁻¹ ^ 2 * bl2)
        ((1 / 80 : ℂ) * z⁻¹ ^ 3 * bl1)
      have h3 := norm_add_le ((1 / 80 : ℂ) * z⁻¹ ^ 3) ((1 / 160 : ℂ) * z⁻¹ ^ 2 * bl2)
      simp only [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, hzi, one_pow,
        mul_one] at h2 h3
      linarith
    have hrew : -(1 / 80 : ℂ) * z⁻¹ ^ 3 * bl1 - (1 + (1 / 160 : ℂ) * z⁻¹ ^ 2) * bl2 = A + R := by
      dsimp only [A, R, bl1, bl2]; ring
    exact hrew ▸ norm_sub_ne_zero_of_lt hR
  have hT5 : CondT5 (wCoordToManifold nonSimpleCounterexampleWCoord) := condT5_iff.mpr fun z hz ↦ by
    have hzn : ‖z‖ = 1 := mem_unitCircle_iff.mp hz
    have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hzn, inv_one]
    rw [todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold, deriv_counterexample_lam,
      deriv_counterexample_barLam]
    simp only [evalCircle_add, evalCircle_sub, evalCircle_one hz, evalCircle_smul,
      evalCircle_coordZ hz, evalCircle_pow _ _ hz, evalCircle_coordZInv hz]
    refine ⟨norm_sub_ne_zero_of_lt (by
        simp only [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, hzi, one_pow,
          mul_one]; norm_num), ?_⟩
    have hA : (1 / 10 : ℝ) ≤ ‖(1 / 5 : ℂ) * z - (3 / 10 : ℂ) * z ^ 2‖ := by
      have h1 := norm_sub_norm_le ((3 / 10 : ℂ) * z ^ 2) ((1 / 5 : ℂ) * z)
      rw [norm_sub_rev] at h1
      simp only [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, hzn, one_pow,
        mul_one] at h1
      linarith
    have hB : ‖-((1 / 160 : ℂ) * z⁻¹ ^ 2)‖ < ‖(1 / 5 : ℂ) * z - (3 / 10 : ℂ) * z ^ 2‖ := by
      simp only [norm_neg, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, hzi,
        one_pow, mul_one]
      linarith
    simpa [sub_eq_add_neg] using norm_sub_ne_zero_of_lt hB
  exact isInM0_iff.mpr ⟨hT1, hT2, hT3, hT4, hT5⟩

/-- The non-simple counterexample point bundled as an element of `WCoordM0`. -/
def nonSimpleCounterexamplePt : WCoordM0 :=
  ⟨nonSimpleCounterexampleWCoord, isInM0_counterexample⟩

private lemma nonSimpleCounterexamplePt_toWCoord :
    nonSimpleCounterexamplePt.toWCoordPoint = nonSimpleCounterexampleWCoord := rfl

private lemma evalBarLambda_counterexample_eq {z : ℂ} (hz : z ≠ 0 ∧ ‖z‖ ≤ 1) :
    evalBarLambda nonSimpleCounterexamplePt z =
      (1 / 10 : ℂ) * z ^ 2 - (1 / 10 : ℂ) * z ^ 3 + (1 / 160 : ℂ) * z⁻¹ := by
  let f : poleD0Submodule := ⟨wCoordBarLambda nonSimpleCounterexamplePt.toWCoordPoint,
    wCoordBarLambda_mem_poleD0 _⟩
  let φ : ℂ → ℂ := fun w ↦ (1 / 10 : ℂ) * w ^ 3 - (1 / 10 : ℂ) * w ^ 4 + (1 / 160 : ℂ)
  have hφ : AnalyticOnNhd ℂ φ closedUnitDisc :=
    ((analyticOnNhd_const.mul (analyticOnNhd_id.pow 3)).sub
      (analyticOnNhd_const.mul (analyticOnNhd_id.pow 4))).add analyticOnNhd_const
  have hcz : coordZ * f.1 = ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc) :=
    evalCircle_ext fun w hw ↦ by
      have hw0 := ne_zero_of_mem_unitCircle hw
      simp only [f, nonSimpleCounterexamplePt_toWCoord, wCoordBarLambda_counterexample,
        evalCircle_mul, evalCircle_coordZ hw, evalCircle_add, evalCircle_sub, evalCircle_smul,
        evalCircle_pow _ _ hw, evalCircle_coordZInv hw, evalCircle_ofFunCircle _ _ hw, φ]
      field_simp [hw0]
  obtain ⟨_, R, _, _, _, _, hR1, _, hser⟩ := exists_annulus_hasLaurentSeries (coordZ * f.1)
  have hP : AnalyticOnNhd ℂ (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f.1)) 0)
      closedUnitDisc := hser.analyticOnNhd_laurentPosPart.mono fun w hw ↦ by
    rw [mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr
      ((mem_closedUnitDisc_iff.mp hw).trans_lt hR1)
  have hPeq : ofFunCircle (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f.1)) 0)
      (hP.mono unitCircle_subset_closedUnitDisc) = coordZ * f.1 := laurentCoeff_ext fun k ↦ by
    rw [laurentCoeff_ofFunCircle,
      hser.hasFPowerSeriesOnBall_laurentPosPart.hasLaurentSeriesOnAnnulus.circleLaurentCoeff_eq
        zero_lt_one ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr hR1) k]
    by_cases hk : 0 ≤ k
    · simp [hk, coeff_laurentPosPowerSeries, Int.toNat_of_nonneg hk]
    · simp [hk, (mem_holomorphicD0Submodule_iff.mp
        (mem_poleD0Submodule_iff_coordZ_mul.mp f.2)) k (by omega)]
  have hgerm :
      holomorphicGerms.ofFun (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f.1)) 0) hP =
        holomorphicGerms.ofFun φ hφ := holomorphicD0AlgEquiv.injective (Subtype.ext (by
    rw [holomorphicD0AlgEquiv_apply_coe, holomorphicD0AlgEquiv_apply_coe,
      holomorphicGerms.restrict_ofFun, holomorphicGerms.restrict_ofFun, ← ofFunCircle_def,
      ← ofFunCircle_def, hPeq, hcz]))
  have hev := congrArg (holomorphicGerms.eval z (mem_closedUnitDisc_iff.mpr hz.2)) hgerm
  simp only [holomorphicGerms.eval_ofFun] at hev
  rw [evalBarLambda_def, evalPoleD0Fun_def]
  change z⁻¹ * laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f.1)) 0 z = _
  rw [hev]
  dsimp only [φ]; field_simp [hz.1]

private lemma deriv_evalBarLambda_counterexample_eq {z : ℂ} (hz : z ≠ 0 ∧ ‖z‖ < 1) :
    deriv (evalBarLambda nonSimpleCounterexamplePt) z =
      (1 / 5 : ℂ) * z - (3 / 10 : ℂ) * z ^ 2 - (1 / 160 : ℂ) * z⁻¹ ^ 2 := by
  have hev : evalBarLambda nonSimpleCounterexamplePt =ᶠ[𝓝 z]
      fun w ↦ (1 / 10 : ℂ) * w ^ 2 - (1 / 10 : ℂ) * w ^ 3 + (1 / 160 : ℂ) * w⁻¹ := by
    filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨mem_ball_zero_iff.mpr hz.2, hz.1⟩]
      with w ⟨hw1, hw0⟩
    exact evalBarLambda_counterexample_eq ⟨hw0, (mem_ball_zero_iff.mp hw1).le⟩
  have hd : HasDerivAt
      (fun w : ℂ ↦ (1 / 10 : ℂ) * w ^ 2 - (1 / 10 : ℂ) * w ^ 3 + (1 / 160 : ℂ) * w⁻¹)
      ((1 / 10 : ℂ) * (2 * z ^ 1) - (1 / 10 : ℂ) * (3 * z ^ 2) +
        (1 / 160 : ℂ) * -(z ^ 2)⁻¹) z :=
    (((hasDerivAt_pow 2 z).const_mul _).sub ((hasDerivAt_pow 3 z).const_mul _)).add
      ((hasDerivAt_inv hz.1).const_mul _)
  rw [hev.deriv_eq, hd.deriv]; field_simp [hz.1]; ring

/-- `1/2` is an interior critical point of `λ̄` at `nonSimpleCounterexamplePt`. -/
theorem half_mem_barLambdaCritSet_counterexample :
    (1 / 2 : ℂ) ∈ barLambdaCritSet nonSimpleCounterexamplePt := by
  have h12 : (1 / 2 : ℂ) ≠ 0 ∧ ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [mem_barLambdaCritSet_iff, deriv_evalBarLambda_counterexample_eq h12]
  exact ⟨h12.1, h12.2.le, by norm_num⟩

/-- The second derivative of `λ̄` vanishes at `1/2`, so `nonSimpleCounterexamplePt` fails
`SimpleCritPts`. -/
theorem deriv_deriv_evalBarLambda_counterexample_half :
    deriv (deriv (evalBarLambda nonSimpleCounterexamplePt)) (1 / 2) = 0 := by
  have h12 : (1 / 2 : ℂ) ≠ 0 ∧ ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hev : deriv (evalBarLambda nonSimpleCounterexamplePt) =ᶠ[𝓝 (1 / 2 : ℂ)]
      fun w ↦ (1 / 5 : ℂ) * w - (3 / 10 : ℂ) * w ^ 2 - (1 / 160 : ℂ) * w⁻¹ ^ 2 := by
    filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨mem_ball_zero_iff.mpr h12.2, h12.1⟩]
      with w ⟨hw1, hw0⟩
    exact deriv_evalBarLambda_counterexample_eq ⟨hw0, mem_ball_zero_iff.mp hw1⟩
  have hd : HasDerivAt
      (fun w : ℂ ↦ (1 / 5 : ℂ) * w - (3 / 10 : ℂ) * w ^ 2 - (1 / 160 : ℂ) * (w ^ 2)⁻¹)
      0 (1 / 2) := by
    have h1 := (hasDerivAt_id (1 / 2 : ℂ)).const_mul (1 / 5 : ℂ)
    have h2 := (hasDerivAt_pow 2 (1 / 2 : ℂ)).const_mul (3 / 10 : ℂ)
    have h3 := ((hasDerivAt_pow 2 (1 / 2 : ℂ)).fun_inv (by norm_num)).const_mul (1 / 160 : ℂ)
    convert (h1.fun_sub h2).fun_sub h3 using 1
    · ext w; rfl
    · simp; norm_num
  have hev' : deriv (evalBarLambda nonSimpleCounterexamplePt) =ᶠ[𝓝 (1 / 2 : ℂ)]
      fun w ↦ (1 / 5 : ℂ) * w - (3 / 10 : ℂ) * w ^ 2 - (1 / 160 : ℂ) * (w ^ 2)⁻¹ :=
    hev.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw, inv_pow]
  rw [hev'.deriv_eq, hd.deriv]

/-- `nonSimpleCounterexamplePt` lies in `M₀` yet fails `SimpleCritPts`. -/
theorem not_simpleCritPts_nonSimpleCounterexamplePt :
    ¬ SimpleCritPts nonSimpleCounterexamplePt := fun hsim ↦
  (simpleCritPts_iff.mp hsim).2 (1 / 2) half_mem_barLambdaCritSet_counterexample
    deriv_deriv_evalBarLambda_counterexample_half

private lemma lambdaCritSet_counterexample_eq_empty :
    lambdaCritSet nonSimpleCounterexamplePt = ∅ := by
  ext z; simp only [mem_lambdaCritSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hz1 hcrit
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz1
  let f : simplePoleDInftySubmodule := ⟨wCoordLambda nonSimpleCounterexamplePt.toWCoordPoint,
    wCoordLambda_mem_simplePoleDInfty _⟩
  let φ : ℂ → ℂ := fun w ↦ 1 - (1 / 160 : ℂ) * w ^ 2
  have hφ : AnalyticOnNhd ℂ φ closedUnitDisc :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.pow 2))
  have hcz : coordZ * invCompCircle f.1 =
      ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc) :=
    evalCircle_ext fun w hw ↦ by
      have hw0 := ne_zero_of_mem_unitCircle hw
      simp only [f, nonSimpleCounterexamplePt_toWCoord, wCoordLambda_counterexample, evalCircle_mul,
        evalCircle_coordZ hw, evalCircle_invCompCircle _ hw, evalCircle_sub,
        evalCircle_coordZ (inv_mem_unitCircle_iff.mpr hw),
        evalCircle_smul, evalCircle_coordZInv (inv_mem_unitCircle_iff.mpr hw), inv_inv,
        evalCircle_ofFunCircle _ _ hw, φ]
      field_simp [hw0]
  have hev_lam : ∀ w : ℂ, 1 ≤ ‖w‖ → evalLambda nonSimpleCounterexamplePt w =
      w - (1 / 160 : ℂ) * w⁻¹ := fun w hw ↦ by
    have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
    obtain ⟨_, R, _, _, _, _, hR1, _, hser⟩ :=
      exists_annulus_hasLaurentSeries (coordZ * invCompCircle f.1)
    have hP : AnalyticOnNhd ℂ
        (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * invCompCircle f.1)) 0)
        closedUnitDisc := hser.analyticOnNhd_laurentPosPart.mono fun ζ hζ ↦ by
      rw [mem_eball, edist_dist, dist_zero_right]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr
        ((mem_closedUnitDisc_iff.mp hζ).trans_lt hR1)
    have hPeq : ofFunCircle
        (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * invCompCircle f.1)) 0)
        (hP.mono unitCircle_subset_closedUnitDisc) = coordZ * invCompCircle f.1 :=
      laurentCoeff_ext fun k ↦ by
        rw [laurentCoeff_ofFunCircle,
          hser.hasFPowerSeriesOnBall_laurentPosPart.hasLaurentSeriesOnAnnulus.circleLaurentCoeff_eq
            zero_lt_one ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr hR1) k]
        by_cases hk : 0 ≤ k
        · simp [hk, coeff_laurentPosPowerSeries, Int.toNat_of_nonneg hk]
        · simp [hk, (mem_holomorphicD0Submodule_iff.mp
            (mem_poleD0Submodule_iff_coordZ_mul.mp
              (invCompCircle_mem_poleD0_of_simplePoleDInfty f))) k (by omega)]
    have hgerm : holomorphicGerms.ofFun
        (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * invCompCircle f.1)) 0) hP =
        holomorphicGerms.ofFun φ hφ := holomorphicD0AlgEquiv.injective (Subtype.ext (by
      rw [holomorphicD0AlgEquiv_apply_coe, holomorphicD0AlgEquiv_apply_coe,
        holomorphicGerms.restrict_ofFun, holomorphicGerms.restrict_ofFun, ← ofFunCircle_def,
        ← ofFunCircle_def, hPeq, hcz]))
    have hwi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
    have hev := congrArg (holomorphicGerms.eval w⁻¹ (mem_closedUnitDisc_iff.mpr hwi)) hgerm
    simp only [holomorphicGerms.eval_ofFun] at hev
    rw [evalLambda_def, evalSimplePoleDInftyFun_def, evalPoleD0Fun_def, inv_inv]
    change w * laurentPosPart (fun n ↦ laurentCoeff n (coordZ * invCompCircle f.1)) 0 w⁻¹ = _
    rw [hev]; dsimp only [φ]; field_simp [hw0]
  have hz1' : 1 < ‖z‖ := lambdaCritSet_subset_one_lt_norm nonSimpleCounterexamplePt z
    (mem_lambdaCritSet_iff.mpr ⟨hz1, hcrit⟩)
  have hevf : evalLambda nonSimpleCounterexamplePt =ᶠ[𝓝 z] fun w ↦ w - (1 / 160 : ℂ) * w⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz1'] with w hw
    exact hev_lam w hw.le
  have hd : HasDerivAt (fun w : ℂ ↦ w - (1 / 160 : ℂ) * w⁻¹)
      (1 - (1 / 160 : ℂ) * -(z ^ 2)⁻¹) z :=
    (hasDerivAt_id z).sub ((hasDerivAt_inv hz0).const_mul _)
  rw [hevf.deriv_eq, hd.deriv] at hcrit
  have hlt : ‖(1 / 160 : ℂ) * (z ^ 2)⁻¹‖ < ‖(1 : ℂ)‖ := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_inv, norm_pow]
    have hsq : (1 : ℝ) < ‖z‖ ^ 2 := by nlinarith
    have hinv : (‖z‖ ^ 2)⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hsq))
    linarith
  exact norm_sub_ne_zero_of_lt hlt (by linear_combination hcrit)

private def counterexampleXm : HolomorphicCircle :=
  (1 + (1 / 160 : ℂ) • coordZInv ^ 2) *
    ((2 : ℂ) • (coordZ * ratDivZSub (1 / 2 : ℂ) (by norm_num)))

private def counterexampleXp : HolomorphicCircle :=
  (-(3 / 10 : ℂ)) • (coordZInv * (coordZ - algebraMap ℂ HolomorphicCircle (1 / 2)) *
    (coordZ ^ 2 + (1 / 3 : ℂ) • coordZ + algebraMap ℂ HolomorphicCircle (1 / 12)))

private lemma counterexampleXm_mem : counterexampleXm ∈ holomorphicDInftySubmodule := by
  let φ : ℂ → ℂ := fun w ↦ (1 + (1 / 160 : ℂ) * w ^ 2) / (1 - (1 / 2 : ℂ) * w)
  have hφ : AnalyticOnNhd ℂ φ closedUnitDisc :=
    (analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_id.pow 2))).div
      (analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id))
      fun w hw ↦ sub_ne_zero.mpr fun h ↦ by
        have h1 : ‖(1 / 2 : ℂ) * w‖ ≤ 1 / 2 := by
          rw [norm_mul]; have := mem_closedUnitDisc_iff.mp hw
          simp only [norm_div, norm_one, Complex.norm_ofNat]; linarith
        rw [← h, norm_one] at h1; linarith
  have hinv : invCompCircle counterexampleXm =
      ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc) := evalCircle_ext fun w hw ↦ by
    have hw0 := ne_zero_of_mem_unitCircle hw
    have hden1 : w⁻¹ - 1 / 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := congrArg norm h
      rw [norm_inv, mem_unitCircle_iff.mp hw, inv_one] at this; norm_num at this
    have hden2 : 1 - (1 / 2 : ℂ) * w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have h1 : ‖(1 / 2 : ℂ) * w‖ = 1 := by rw [← h, norm_one]
      rw [norm_mul, mem_unitCircle_iff.mp hw, mul_one] at h1; norm_num at h1
    rw [evalCircle_invCompCircle _ hw, evalCircle_ofFunCircle _ _ hw]
    dsimp only [counterexampleXm, φ]
    simp only [evalCircle_mul, evalCircle_add, evalCircle_one (inv_mem_unitCircle_iff.mpr hw),
      evalCircle_smul, evalCircle_pow _ _ (inv_mem_unitCircle_iff.mpr hw),
      evalCircle_coordZInv (inv_mem_unitCircle_iff.mpr hw),
      evalCircle_coordZ (inv_mem_unitCircle_iff.mpr hw),
      evalCircle_ratDivZSub _ _ (inv_mem_unitCircle_iff.mpr hw), inv_inv]
    field_simp [hw0, hden1, hden2]
  have hD0 : invCompCircle counterexampleXm ∈ holomorphicD0Submodule := by
    rw [hinv]
    have h := (holomorphicD0AlgEquiv (holomorphicGerms.ofFun φ hφ)).2
    simpa [holomorphicD0AlgEquiv_apply_coe, holomorphicGerms.restrict_ofFun,
      ofFunCircle_def] using h
  exact mem_holomorphicDInftySubmodule_iff.mpr fun k hk ↦ by
    rw [show k = -(-k) by omega, ← laurentCoeff_invCompCircle]
    exact (mem_holomorphicD0Submodule_iff.mp hD0) (-k) (by omega)

private lemma counterexampleXp_mem : counterexampleXp ∈ poleD0Submodule := by
  let ψ : ℂ → ℂ := fun z ↦ -(3 / 10 : ℂ) * (z - 1 / 2) * (z ^ 2 + (1 / 3 : ℂ) * z + 1 / 12)
  have hψ : AnalyticOnNhd ℂ ψ closedUnitDisc :=
    ((analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const)).mul
      (((analyticOnNhd_id.pow 2).add (analyticOnNhd_const.mul analyticOnNhd_id)).add
        analyticOnNhd_const))
  have hcz : coordZ * counterexampleXp =
      ofFunCircle ψ (hψ.mono unitCircle_subset_closedUnitDisc) := evalCircle_ext fun z hz ↦ by
    have hz0 := ne_zero_of_mem_unitCircle hz
    dsimp only [counterexampleXp, ψ]
    simp only [evalCircle_mul, evalCircle_coordZ hz, evalCircle_smul, evalCircle_coordZInv hz,
      evalCircle_sub, evalCircle_add, evalCircle_algebraMap _ hz, evalCircle_pow _ _ hz,
      evalCircle_ofFunCircle _ _ hz]
    field_simp [hz0]
  rw [mem_poleD0Submodule_iff_coordZ_mul, hcz]
  have h := (holomorphicD0AlgEquiv (holomorphicGerms.ofFun ψ hψ)).2
  simpa [holomorphicD0AlgEquiv_apply_coe, holomorphicGerms.restrict_ofFun, ofFunCircle_def] using h

/-- Explicit nonzero tangent vector in `ker (canonicalPsi nonSimpleCounterexamplePt)`. -/
def nonSimpleCounterexampleKerVec : TodaWTangent :=
  pairToWTangentEquiv nonSimpleCounterexamplePt.u
    (⟨counterexampleXm, counterexampleXm_mem⟩, ⟨counterexampleXp, counterexampleXp_mem⟩)

/-- The kernel vector `nonSimpleCounterexampleKerVec` is nonzero. -/
theorem nonSimpleCounterexampleKerVec_ne_zero : nonSimpleCounterexampleKerVec ≠ 0 := by
  intro h0
  have h1S : (1 : ℂ) ∈ unitCircle := mem_unitCircle_iff.mpr norm_one
  have hpair : (⟨counterexampleXm, counterexampleXm_mem⟩,
      ⟨counterexampleXp, counterexampleXp_mem⟩) = (0 : TodaTangent) :=
    (pairToWTangentEquiv nonSimpleCounterexamplePt.u).injective
      (by simpa [nonSimpleCounterexampleKerVec] using h0)
  have hXp0 : counterexampleXp = 0 := congrArg (fun p : TodaTangent ↦ p.2.1) hpair
  have hev := congrArg (fun g ↦ evalCircle g 1) hXp0
  dsimp only [counterexampleXp] at hev
  simp only [evalCircle_smul, evalCircle_mul, evalCircle_coordZInv h1S, evalCircle_sub,
    evalCircle_add, evalCircle_coordZ h1S, evalCircle_algebraMap _ h1S, evalCircle_pow _ _ h1S,
    evalCircle_zero] at hev
  norm_num at hev

/-- `canonicalPsi nonSimpleCounterexamplePt` annihilates `nonSimpleCounterexampleKerVec`. -/
theorem canonicalPsi_nonSimpleCounterexampleKerVec :
    canonicalPsi nonSimpleCounterexamplePt nonSimpleCounterexampleKerVec = 0 := by
  have hsymm : (pairToWTangentEquiv nonSimpleCounterexamplePt.u).symm
      nonSimpleCounterexampleKerVec =
      (⟨counterexampleXm, counterexampleXm_mem⟩, ⟨counterexampleXp, counterexampleXp_mem⟩) :=
    (pairToWTangentEquiv nonSimpleCounterexamplePt.u).symm_apply_apply _
  refine Prod.ext ?_ (Prod.ext (funext fun z ↦ ?_) (funext fun z ↦ ?_))
  · have hdw : derivCircle nonSimpleCounterexamplePt.w *
        (canonicalPsi nonSimpleCounterexamplePt nonSimpleCounterexampleKerVec).1 =
        derivCircle (wCoordLambda nonSimpleCounterexampleWCoord) * counterexampleXp -
          derivCircle (wCoordBarLambda nonSimpleCounterexampleWCoord) * counterexampleXm := by
      have hlam_add : derivCircle (wCoordLambda nonSimpleCounterexampleWCoord) +
          derivCircle (wCoordBarLambda nonSimpleCounterexampleWCoord) =
          derivCircle nonSimpleCounterexamplePt.w := by
        have hw := todaW_wCoordToManifold nonSimpleCounterexampleWCoord
        rw [todaW_def, todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold] at hw
        rw [← map_add, hw]; rfl
      have hsig : derivCircle nonSimpleCounterexamplePt.w *
          wCoordSigma nonSimpleCounterexamplePt =
          derivCircle (wCoordLambda nonSimpleCounterexampleWCoord) := by
        rw [wCoordSigma_def, todaSigma_def, todaLambda_wCoordToManifold, todaW_wCoordToManifold]
        exact mul_divCircle_cancel _ (derivW_nonvanishing nonSimpleCounterexamplePt)
      have hxm : counterexampleXm = nonSimpleCounterexampleKerVec.1 - counterexampleXp := by
        have h1 := congrArg (fun p : TodaTangent ↦ p.1.1) hsymm
        have h2 := congrArg (fun p : TodaTangent ↦ p.2.1) hsymm
        have hp := projGe_add_projLe_sub_one 1 nonSimpleCounterexampleKerVec.1
        simp only [sub_self] at hp
        rw [pairToWTangentEquiv_symm_fst] at h1
        rw [pairToWTangentEquiv_symm_snd] at h2
        dsimp only at h1 h2
        linear_combination hp - h1 - h2
      have hpsi : (canonicalPsi nonSimpleCounterexamplePt nonSimpleCounterexampleKerVec).1 =
          (wCoordSigma nonSimpleCounterexamplePt - 1) * nonSimpleCounterexampleKerVec.1 +
            counterexampleXp := by
        have h2 := congrArg (fun p : TodaTangent ↦ p.2.1) hsymm
        rw [pairToWTangentEquiv_symm_snd] at h2
        dsimp only at h2
        rw [canonicalPsi_fst]; linear_combination h2
      calc derivCircle nonSimpleCounterexamplePt.w *
            (canonicalPsi nonSimpleCounterexamplePt nonSimpleCounterexampleKerVec).1
          = (derivCircle nonSimpleCounterexamplePt.w * wCoordSigma nonSimpleCounterexamplePt -
              derivCircle nonSimpleCounterexamplePt.w) * nonSimpleCounterexampleKerVec.1 +
              derivCircle nonSimpleCounterexamplePt.w * counterexampleXp := by
            rw [hpsi]; ring
        _ = (derivCircle (wCoordLambda nonSimpleCounterexampleWCoord) -
              (derivCircle (wCoordLambda nonSimpleCounterexampleWCoord) +
                derivCircle (wCoordBarLambda nonSimpleCounterexampleWCoord))) *
              nonSimpleCounterexampleKerVec.1 +
            (derivCircle (wCoordLambda nonSimpleCounterexampleWCoord) +
              derivCircle (wCoordBarLambda nonSimpleCounterexampleWCoord)) * counterexampleXp := by
            rw [hsig, hlam_add]
        _ = derivCircle (wCoordLambda nonSimpleCounterexampleWCoord) * counterexampleXp -
              derivCircle (wCoordBarLambda nonSimpleCounterexampleWCoord) *
                (nonSimpleCounterexampleKerVec.1 - counterexampleXp) := by ring
        _ = derivCircle (wCoordLambda nonSimpleCounterexampleWCoord) * counterexampleXp -
              derivCircle (wCoordBarLambda nonSimpleCounterexampleWCoord) * counterexampleXm := by
            rw [hxm]
    have hdiff : derivCircle (wCoordLambda nonSimpleCounterexampleWCoord) * counterexampleXp -
        derivCircle (wCoordBarLambda nonSimpleCounterexampleWCoord) * counterexampleXm = 0 :=
      evalCircle_ext fun z hz ↦ by
        have hz0 := ne_zero_of_mem_unitCircle hz
        have hz2 : z - 1 / 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          have := mem_unitCircle_iff.mp hz; rw [h] at this; norm_num at this
        rw [deriv_counterexample_lam, deriv_counterexample_barLam]
        dsimp only [counterexampleXm, counterexampleXp]
        simp only [evalCircle_sub, evalCircle_mul, evalCircle_add, evalCircle_one hz,
          evalCircle_smul, evalCircle_pow _ _ hz, evalCircle_coordZ hz, evalCircle_coordZInv hz,
          evalCircle_algebraMap _ hz, evalCircle_ratDivZSub _ _ hz, evalCircle_zero]
        field_simp [hz0, hz2]; ring
    rw [hdiff] at hdw
    refine evalCircle_ext fun z hz ↦ ?_
    have hev := congrArg (fun g ↦ evalCircle g z) hdw
    rw [evalCircle_mul, evalCircle_zero] at hev
    rw [Prod.fst_zero, evalCircle_zero]
    exact (mul_eq_zero.mp hev).resolve_left
      (isNonvanishingOnCircle_iff.mp (derivW_nonvanishing nonSimpleCounterexamplePt) z hz)
  · let z0 : ℂ := z.1
    have hz_emp : z0 ∈ lambdaCritSet nonSimpleCounterexamplePt := z.2
    rw [lambdaCritSet_counterexample_eq_empty] at hz_emp
    exact absurd hz_emp (notMem_empty _)
  · rw [canonicalPsi_snd_snd, dBarUDiscrete_apply, dBarLambda_apply]
    have h2 : ((pairToWTangentEquiv nonSimpleCounterexamplePt.u).symm
        nonSimpleCounterexampleKerVec).2 = ⟨counterexampleXp, counterexampleXp_mem⟩ :=
      congrArg Prod.snd hsymm
    rw [h2]
    let ψ : ℂ → ℂ := fun w ↦ -(3 / 10 : ℂ) * (w - 1 / 2) * (w ^ 2 + (1 / 3 : ℂ) * w + 1 / 12)
    have hψ : AnalyticOnNhd ℂ ψ closedUnitDisc :=
      (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const)).mul
        (((analyticOnNhd_id.pow 2).add (analyticOnNhd_const.mul analyticOnNhd_id)).add
          analyticOnNhd_const)
    have hcz : coordZ * counterexampleXp =
        ofFunCircle ψ (hψ.mono unitCircle_subset_closedUnitDisc) := evalCircle_ext fun w hw ↦ by
      have hw0 := ne_zero_of_mem_unitCircle hw
      dsimp only [counterexampleXp, ψ]
      simp only [evalCircle_mul, evalCircle_coordZ hw, evalCircle_smul, evalCircle_coordZInv hw,
        evalCircle_sub, evalCircle_add, evalCircle_algebraMap _ hw, evalCircle_pow _ _ hw,
        evalCircle_ofFunCircle _ _ hw]
      field_simp [hw0]
    obtain ⟨_, R, _, _, _, _, hR1, _, hser⟩ :=
      exists_annulus_hasLaurentSeries (coordZ * counterexampleXp)
    have hP : AnalyticOnNhd ℂ
        (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * counterexampleXp)) 0)
        closedUnitDisc := hser.analyticOnNhd_laurentPosPart.mono fun w hw ↦ by
      rw [mem_eball, edist_dist, dist_zero_right]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr
        ((mem_closedUnitDisc_iff.mp hw).trans_lt hR1)
    have hPeq : ofFunCircle
        (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * counterexampleXp)) 0)
        (hP.mono unitCircle_subset_closedUnitDisc) = coordZ * counterexampleXp :=
      laurentCoeff_ext fun k ↦ by
        rw [laurentCoeff_ofFunCircle,
          hser.hasFPowerSeriesOnBall_laurentPosPart.hasLaurentSeriesOnAnnulus.circleLaurentCoeff_eq
            zero_lt_one ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr hR1) k]
        by_cases hk : 0 ≤ k
        · simp [hk, coeff_laurentPosPowerSeries, Int.toNat_of_nonneg hk]
        · simp [hk, (mem_holomorphicD0Submodule_iff.mp
            (mem_poleD0Submodule_iff_coordZ_mul.mp counterexampleXp_mem)) k (by omega)]
    have hgerm : holomorphicGerms.ofFun
        (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * counterexampleXp)) 0) hP =
        holomorphicGerms.ofFun ψ hψ := holomorphicD0AlgEquiv.injective (Subtype.ext (by
      rw [holomorphicD0AlgEquiv_apply_coe, holomorphicD0AlgEquiv_apply_coe,
        holomorphicGerms.restrict_ofFun, holomorphicGerms.restrict_ofFun, ← ofFunCircle_def,
        ← ofFunCircle_def, hPeq, hcz]))
    have hz' := mem_barLambdaCritSet_iff.mp z.2
    have hzn := barLambdaCritSet_subset_norm_lt_one nonSimpleCounterexamplePt z.1 z.2
    have hev := congrArg (holomorphicGerms.eval z.1 (mem_closedUnitDisc_iff.mpr hz'.2.1)) hgerm
    simp only [holomorphicGerms.eval_ofFun] at hev
    rw [evalPoleD0_apply, evalPoleD0Fun_def, hev]
    have hcrit := hz'.2.2
    rw [deriv_evalBarLambda_counterexample_eq ⟨hz'.1, hzn.2⟩] at hcrit
    have hz2 : (z.1⁻¹) ^ 2 * z.1 ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hz'.1, one_pow]
    have hfac : -(3 / 10 : ℂ) * (z.1 - 1 / 2) ^ 2 * (z.1 ^ 2 + (1 / 3 : ℂ) * z.1 + 1 / 12) = 0 := by
      linear_combination z.1 ^ 2 * hcrit + (1 / 160 : ℂ) * hz2
    have hψ0 : ψ z.1 = 0 := by
      dsimp only [ψ]
      rcases mul_eq_zero.mp hfac with h12 | hq
      · rcases mul_eq_zero.mp h12 with hc | hsq
        · norm_num at hc
        · have hz12 : z.1 - 1 / 2 = 0 := sq_eq_zero_iff.mp hsq
          rw [hz12, mul_zero, zero_mul]
      · rw [hq, mul_zero]
    rw [hψ0, mul_zero]; rfl

/-- Refutation of unguarded Proposition 3.3 / Corollary 3.4: `canonicalPsi` fails to be injective
at `nonSimpleCounterexamplePt ∈ M₀`. -/
theorem not_injective_canonicalPsi_nonSimpleCounterexamplePt :
    ¬ Function.Injective (canonicalPsi nonSimpleCounterexamplePt) := fun hinj ↦
  nonSimpleCounterexampleKerVec_ne_zero
    (hinj (canonicalPsi_nonSimpleCounterexampleKerVec.trans (map_zero _).symm))

end Papers.arxiv_2203_13142
