module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Vielma-Leal, Ademir Pastor,
   "Exact Controllability and Stabilization for Linear Dispersive PDE’s on the Two-Dimensional
   Torus", arXiv:2210.09130, https://arxiv.org/abs/2210.09130, DOI:
   https://doi.org/10.1137/22m1529361. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09130.ModelCounterexamples
public import Papers.arxiv_2210_09130.Stabilization

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 6 Applications, Remark 4.8 Realization, and Joint Non-Vacuity Witnesses

Exact controllability, bounded linear steering, HUM observability modulo spatial mean, arbitrary
rapid stabilization in `H_p^s(𝕋²)` (`s ≥ 0`), and `L_p^2(𝕋²)` dissipative stabilization via
`K = -G^*` for all four concrete 2D periodic dispersive PDE models of Section 6 of
`arXiv:2210.09130`, proved under standard Lean axioms:

1. **Subsection 6.1 (Zakharov–Kuznetsov, `\eqref{LZK}`)**:
   `∂_t u + ∂_x Δ u = G h` for `T > 2π`.
2. **Subsection 6.2 (2D Benjamin–Ono, `\eqref{2DBO}`)**:
   `∂_t u - ℋ^{(x)} ∂_x ∂_y u = G h` for `T > 2π` (under `(H2)` with unbounded multiplicity).
3. **Subsection 6.3 (BOZK, `\eqref{BOZK}`)**:
   `∂_t u - ℋ^{(x)} ∂_x² u + ∂_x ∂_y² u = G h` for `T > 2π`.
4. **Subsection 6.4 (Dispersion-generalized BOZK, `\eqref{DGBOZK}`)**:
   `∂_t u - D_x^α ∂_x u + ∂_x ∂_y² u = G h`, valid for `T > 2π` at positive integer exponents
   `α = m ≥ 1`, valid for general `α > 0` under explicit `γ > 0` and `T > 2π / γ'`, together with
   the non-integer `α > 0` spectral-gap errata disproofs (`L1642–1643`).
5. **Remark 4.8 concrete realization**: `cantorSuperlinearSymbol` achieves `γ' = ⊤` and hence
   arbitrary positive-time (`T > 0`) controllability, observability, and stabilization.
6. **Joint non-vacuity witnesses**: Explicit simultaneous instantiation on `canonicalStripWeight`,
   `s = 1` / `s = 0`, `T = 9 > 2π`, and distinct equal-mean Fourier states `u₀ ≠ u₁`.

## Main declarations

* Controlled solution predicate:
  `Papers.arxiv_2210_09130.IsUniqueControlledSolution`.
* Zakharov–Kuznetsov (Subsection 6.1): `Papers.arxiv_2210_09130.zk_exactControllability`,
  `Papers.arxiv_2210_09130.zk_steering_and_observability`,
  `Papers.arxiv_2210_09130.zk_rapidStabilization`,
  `Papers.arxiv_2210_09130.zk_dampingStabilization`.
* 2D Benjamin–Ono (Subsection 6.2): `Papers.arxiv_2210_09130.bo2d_exactControllability`,
  `Papers.arxiv_2210_09130.bo2d_steering_and_observability`,
  `Papers.arxiv_2210_09130.bo2d_rapidStabilization`,
  `Papers.arxiv_2210_09130.bo2d_dampingStabilization`.
* BOZK (Subsection 6.3): `Papers.arxiv_2210_09130.bozk_exactControllability`,
  `Papers.arxiv_2210_09130.bozk_steering_and_observability`,
  `Papers.arxiv_2210_09130.bozk_rapidStabilization`,
  `Papers.arxiv_2210_09130.bozk_dampingStabilization`.
* Dispersion-generalized BOZK (Subsection 6.4):
  `Papers.arxiv_2210_09130.dgbozk_natCast_exactControllability`,
  `Papers.arxiv_2210_09130.dgbozk_natCast_steering_and_observability`,
  `Papers.arxiv_2210_09130.dgbozk_natCast_rapidStabilization`,
  `Papers.arxiv_2210_09130.dgbozk_natCast_dampingStabilization`,
  `Papers.arxiv_2210_09130.dgbozk_exactControllability_of_gap`,
  `Papers.arxiv_2210_09130.dgbozk_rapidStabilization_of_gap`,
  `Papers.arxiv_2210_09130.dgbozk_dampingStabilization_of_gap`,
  `Papers.arxiv_2210_09130.dgbozk_noninteger_gap_obstructions`.
* Remark 4.8 & non-vacuity witnesses:
  `Papers.arxiv_2210_09130.cantorSuperlinear_arbitrary_horizon`,
  `Papers.arxiv_2210_09130.zk_joint_nonvacuity_witness`,
  `Papers.arxiv_2210_09130.bo2d_joint_nonvacuity_witness`.

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Section 4 Remark 4.8
  (`L1396–1398`) and Section 6: Subsections 6.1 (`\eqref{LZK}`,
  `L1460–1486`), 6.2 (`\eqref{2DBO}`, `L1502–1531`), 6.3 (`\eqref{BOZK}`, `L1545–1580`), and 6.4
  (`\eqref{DGBOZK}`, `L1592–1643`).

## Formalization Notes

* Subsection 6.4 (`L1642–1643`) asserts exact controllability and stabilization for all `α > 0`
  at any `T > 2π` without verifying `γ > 0` or `γ' ≥ 1`; `dgbozk_noninteger_gap_obstructions`
  collects the `α = 1/2`, arbitrary-small-`γ'`, and `γ = 0` disproofs, while the `natCast` and
  `*_of_gap` theorems provide the sharp valid statements.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2210_09130

/-! ### 0. Controlled Solution Predicate and Horizon Threshold Helpers -/

/-- Unique continuous controlled mild/classical solution predicate for `\eqref{pcont1}` on
`[0, T]` with initial datum `u(0) = u₀` and forcing `G(h)`. -/
def IsUniqueControlledSolution {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r)
    (s : ℝ) (T : ℝ) (u₀ : TorusSobolev2 s)
    (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)))
    (u : ℝ → TorusSobolev2 s) : Prop :=
  let hinc : s - r ≤ s := by linarith [hb.one_le_order]
  ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
  (∀ t ∈ Set.Icc 0 T, inclusion hinc (u t) = inclusion hinc u₀ +
    ∫ τ in (0 : ℝ)..t, (dxL b hb s (u τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) ∧
  (∀ v : ℝ → TorusSobolev2 s, ContinuousOn v (Set.Icc 0 T) → v 0 = u₀ →
    (∀ t ∈ Set.Icc 0 T, inclusion hinc (v t) = inclusion hinc u₀ +
      ∫ τ in (0 : ℝ)..t, (dxL b hb s (v τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) →
    ∀ t ∈ Set.Icc 0 T, v t = u t)

theorem isUniqueControlledSolution_def {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r)
    (s : ℝ) (T : ℝ) (u₀ : TorusSobolev2 s)
    (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)))
    (u : ℝ → TorusSobolev2 s) :
    IsUniqueControlledSolution hg₁ hg₂ b hb s T u₀ h u ↔
      let hinc : s - r ≤ s := by linarith [hb.one_le_order]
      ContinuousOn u (Set.Icc 0 T) ∧ u 0 = u₀ ∧
      (∀ t ∈ Set.Icc 0 T, inclusion hinc (u t) = inclusion hinc u₀ +
        ∫ τ in (0 : ℝ)..t,
          (dxL b hb s (u τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) ∧
      (∀ v : ℝ → TorusSobolev2 s, ContinuousOn v (Set.Icc 0 T) → v 0 = u₀ →
        (∀ t ∈ Set.Icc 0 T, inclusion hinc (v t) = inclusion hinc u₀ +
          ∫ τ in (0 : ℝ)..t,
            (dxL b hb s (v τ) + inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))) →
        ∀ t ∈ Set.Icc 0 T, v t = u t) := by rfl

private theorem two_pi_div_one_lt_iff {T : ℝ} :
    ENNReal.ofReal (2 * Real.pi) / 1 < ENNReal.ofReal T ↔ 2 * Real.pi < T := by
  rw [two_pi_div_lt_iff, one_mul]
  exact ⟨fun ⟨hT, hlt⟩ ↦ (ENNReal.ofReal_lt_ofReal_iff hT).1 hlt,
    fun hT ↦ ⟨Real.two_pi_pos.trans hT,
      (ENNReal.ofReal_lt_ofReal_iff (Real.two_pi_pos.trans hT)).2 hT⟩⟩

private theorem coeff_controlledEvolution_eq {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r)
    (s : ℝ) {T : ℝ} (hT : 0 < T) (u₀ : TorusSobolev2 s)
    (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)))
    {f : ℝ → ℤ × ℤ → ℂ}
    (hf : ∀ τ k, (dxL b hb s (controlledEvolution hg₁ hg₂ b s u₀ h τ)).coeff k = f τ k)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : ℤ × ℤ) :
    (controlledEvolution hg₁ hg₂ b s u₀ h t).coeff k =
      u₀.coeff k + ∫ τ in (0 : ℝ)..t, (f τ k + (stripOpG hg₁ hg₂ s (h τ)).coeff k) := by
  let hinc : s - r ≤ s := by linarith [hb.one_le_order]
  let u := controlledEvolution hg₁ hg₂ b s u₀ h
  obtain ⟨hu_cont, _, hu_pde, _⟩ := wellPosedness_controlled hg₁ hg₂ b hb s hT u₀ h
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) := ⟨by simp⟩
  have hh_int : IntegrableOn h (Set.Icc 0 T) volume := (Lp.memLp h).integrable one_le_two
  have hdx_int : IntervalIntegrable (fun τ ↦ dxL b hb s (u τ)) volume 0 t :=
    ((dxL b hb s).continuous.comp_continuousOn
      (hu_cont.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hB_int : IntervalIntegrable
      (fun τ ↦ inclusion hinc (stripOpG hg₁ hg₂ s (h τ))) volume 0 t := by
    have huIcc : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
    have hc : IntegrableOn (fun τ ↦ inclusion hinc (stripOpG hg₁ hg₂ s (h τ)))
        (Set.uIcc 0 t) volume := by
      simpa only [IntegrableOn, ContinuousLinearMap.comp_apply] using
        ((inclusion hinc).comp (stripOpG hg₁ hg₂ s)).integrable_comp (hh_int.mono_set huIcc)
    exact IntegrableOn.intervalIntegrable hc
  have hpde := congrArg (coeffCLM (s - r) k) (hu_pde t ht)
  rw [map_add, intervalIntegral.integral_add hdx_int hB_int, map_add,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (coeffCLM (s - r) k) hdx_int,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (coeffCLM (s - r) k) hB_int] at hpde
  simp only [coeffCLM_apply, inclusion_coeff] at hpde
  rw [hpde]
  congr 1
  have h1 : IntervalIntegrable (fun τ ↦ (dxL b hb s (u τ)).coeff k) volume 0 t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, coeffCLM_apply] using
      (((coeffCLM (s - r) k).comp (dxL b hb s)).continuous.comp_continuousOn
        (hu_cont.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have h2 : IntervalIntegrable (fun τ ↦ (stripOpG hg₁ hg₂ s (h τ)).coeff k) volume 0 t := by
    have huIcc : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
    have hc : IntegrableOn (fun τ ↦ (stripOpG hg₁ hg₂ s (h τ)).coeff k)
        (Set.uIcc 0 t) volume := by
      simpa only [IntegrableOn, ContinuousLinearMap.comp_apply, coeffCLM_apply] using
        ((coeffCLM s k).comp (stripOpG hg₁ hg₂ s)).integrable_comp (hh_int.mono_set huIcc)
    exact IntegrableOn.intervalIntegrable hc
  rw [← intervalIntegral.integral_add h1 h2]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [hf τ k]

/-! ### 1. Zakharov–Kuznetsov (ZK) Equation (Subsection 6.1) -/

/-- **Subsection 6.1 (`\eqref{LZK}`, `L1460–1486`)**: Exact controllability of the linear
Zakharov–Kuznetsov equation `∂_t u + ∂_x Δ u = G(h)` in `H_p^s(𝕋²)` (`s ≥ 0`) at any horizon
`T > 2π`, with control constant `ν > 0` independent of `g₁`, `u₀`, and `u₁`. -/
theorem zk_exactControllability {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (s : ℝ)
    (hs : 0 ≤ s) {T : ℝ} (hT : 2 * Real.pi < T) :
    ∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (u₀ u₁ : TorusSobolev2 s),
      u₀.coeff (0, 0) = u₁.coeff (0, 0) →
      ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        let u := controlledEvolution hg₁ hg₂ zkSymbol s u₀ h
        IsUniqueControlledSolution hg₁ hg₂ zkSymbol isOrderMultiplier_zkSymbol s T u₀ h u ∧
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℤ × ℤ, (u t).coeff k = u₀.coeff k +
          ∫ τ in (0 : ℝ)..t, (-(partialX (s - 2) (laplacian2D s (u τ))).coeff k +
            (stripOpG hg₁ hg₂ s (h τ)).coeff k)) ∧
        u T = u₁ ∧ ‖h‖ ≤ ν * (‖u₀‖ + ‖u₁‖) := by
  have hT_gap : ENNReal.ofReal (2 * Real.pi) /
      asymptoticEigenvalueGap (dispersionEigenvalue zkSymbol) < ENNReal.ofReal T := by
    rw [asymptoticEigenvalueGap_zkSymbol, two_pi_div_one_lt_iff]; exact hT
  have hγ : 0 < eigenvalueGap (dispersionEigenvalue zkSymbol) := by
    rw [eigenvalueGap_zkSymbol]; exact zero_lt_one
  obtain ⟨ν, hν, hctrl⟩ := exactControllability_H3 isOrderMultiplier_zkSymbol hypH3_zkSymbol hγ
    hg₂ s hs hT_gap
  refine ⟨ν, hν, fun hg₁ u₀ u₁ hmean ↦ ?_⟩
  obtain ⟨h, hcont, hu0, hpde, huniq, hT_eq, hnorm⟩ := hctrl hg₁ u₀ u₁ hmean
  exact ⟨h, ⟨hcont, hu0, hpde, huniq⟩, fun t ht k ↦
    coeff_controlledEvolution_eq hg₁ hg₂ zkSymbol isOrderMultiplier_zkSymbol s
      (Real.two_pi_pos.trans hT) u₀ h
      (fun τ j ↦ dxL_zkSymbol_eq_neg_partialX_laplacian2D s _ j) ht k,
    hT_eq, hnorm⟩

/-- **Subsection 6.1 (Corollaries 4.5 & 4.7 for ZK)**: Bounded linear steering operators and
zero-mean HUM observability for `zkSymbol` at any horizon `T > 2π`. -/
theorem zk_steering_and_observability {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (s : ℝ)
    (hs : 0 ≤ s) {T : ℝ} (hT : 2 * Real.pi < T) :
    (∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁),
      ∃ Φ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
          Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
          controlledEvolution hg₁ hg₂ zkSymbol s u₀ (Φ (u₀, u₁)) T = u₁) ∧
        (∀ u₀ u₁ : TorusSobolev2 s, ‖Φ (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖))) ∧
    (∃ δ > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (φ : TorusSobolev2 s),
      φ ∈ zeroMeanSubspace s → δ ^ 2 * ‖φ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T, ‖(stripOpG hg₁ hg₂ s).adjoint
          (((dispersiveGroup zkSymbol s).unitaryCLM
            (isUnitary_dispersiveGroup zkSymbol s) (-t)).adjoint φ)‖ ^ 2) := by
  have hT_gap : ENNReal.ofReal (2 * Real.pi) /
      asymptoticEigenvalueGap (dispersionEigenvalue zkSymbol) < ENNReal.ofReal T := by
    rw [asymptoticEigenvalueGap_zkSymbol, two_pi_div_one_lt_iff]; exact hT
  have hγ : 0 < eigenvalueGap (dispersionEigenvalue zkSymbol) := by
    rw [eigenvalueGap_zkSymbol]; exact zero_lt_one
  exact ⟨steeringOperator_H3 hypH3_zkSymbol hγ hg₂ s hs hT_gap,
    observability_zeroMean_H3 hypH3_zkSymbol hγ hg₂ s hs hT_gap⟩

/-- **Subsection 6.1 (Theorem 1.4 for ZK, `L1485–1486`)**: Arbitrary-rate rapid exponential
stabilization modulo conserved spatial mean for the linear ZK equation in `H_p^s(𝕋²)`. -/
theorem zk_rapidStabilization {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : TorusSobolev2 s →L[ℂ] TorusSobolev2 s, ∃ M > 0, ∀ u₀ : TorusSobolev2 s,
      let u := fun t ↦ (closedLoopFeedbackSemigroup hg₁ hg₂ zkSymbol s K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ zkSymbol isOrderMultiplier_zkSymbol s K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧
        ‖u t - constSobolev s (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam * t) * ‖u₀ - constSobolev s (u₀.coeff (0, 0))‖ :=
  rapidStabilization_H3 isOrderMultiplier_zkSymbol hypH3_zkSymbol
    (by rw [eigenvalueGap_zkSymbol]; exact zero_lt_one) hg₁ hg₂ s hs hlam

/-- **Subsection 6.1 (Remark 1.5 for ZK)**: Exponential stabilization in `L_p^2(𝕋²)` via the
simple dissipative feedback `K = -G^*` (`dampingFeedback`). -/
theorem zk_dampingStabilization {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) :
    let K := dampingFeedback hg₁ hg₂
    ∃ lam₀ > 0, ∃ M > 0, ∀ u₀ : TorusSobolev2 0,
      let u := fun t ↦ (closedLoopFeedbackSemigroup hg₁ hg₂ zkSymbol 0 K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ zkSymbol isOrderMultiplier_zkSymbol 0 K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧ ‖u t‖ ≤ ‖u₀‖ ∧
        ‖u t - constSobolev 0 (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam₀ * t) * ‖u₀ - constSobolev 0 (u₀.coeff (0, 0))‖ :=
  dampingStabilization_H3 isOrderMultiplier_zkSymbol hypH3_zkSymbol
    (by rw [eigenvalueGap_zkSymbol]; exact zero_lt_one) hg₁ hg₂

/-! ### 2. Two-Dimensional Benjamin–Ono (2D-BO) Equation (Subsection 6.2) -/

/-- **Subsection 6.2 (`\eqref{2DBO}`, `L1502–1531`)**: Exact controllability of the linear 2D
Benjamin–Ono equation `∂_t u - ℋ^{(x)} ∂_x ∂_y u = G(h)` in `H_p^s(𝕋²)` (`s ≥ 0`) at any horizon
`T > 2π`, under `(H2)` with constant `ν > 0` independent of `g₂`, `u₀`, and `u₁`. -/
theorem bo2d_exactControllability {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (s : ℝ)
    (hs : 0 ≤ s) {T : ℝ} (hT : 2 * Real.pi < T) :
    ∃ ν > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (u₀ u₁ : TorusSobolev2 s),
      u₀.coeff (0, 0) = u₁.coeff (0, 0) →
      ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        let u := controlledEvolution hg₁ hg₂ bo2dSymbol s u₀ h
        IsUniqueControlledSolution hg₁ hg₂ bo2dSymbol isOrderMultiplier_bo2dSymbol s T u₀ h u ∧
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℤ × ℤ, (u t).coeff k = u₀.coeff k +
          ∫ τ in (0 : ℝ)..t,
            ((hilbertTransformX (s - 1 - 1) (partialX (s - 1) (partialY s (u τ)))).coeff k +
              (stripOpG hg₁ hg₂ s (h τ)).coeff k)) ∧
        u T = u₁ ∧ ‖h‖ ≤ ν * (‖u₀‖ + ‖u₁‖) := by
  have hT_gap : ENNReal.ofReal (2 * Real.pi) /
      asymptoticEigenvalueGap (dispersionEigenvalue bo2dSymbol) < ENNReal.ofReal T := by
    rw [asymptoticEigenvalueGap_bo2dSymbol, two_pi_div_one_lt_iff]; exact hT
  have hγ : 0 < eigenvalueGap (dispersionEigenvalue bo2dSymbol) := by
    rw [eigenvalueGap_bo2dSymbol]; exact zero_lt_one
  obtain ⟨ν, hν, hctrl⟩ := exactControllability_H2 isOrderMultiplier_bo2dSymbol hypH2_bo2dSymbol hγ
    hg₁ s hs hT_gap
  refine ⟨ν, hν, fun hg₂ u₀ u₁ hmean ↦ ?_⟩
  obtain ⟨h, hcont, hu0, hpde, huniq, hT_eq, hnorm⟩ := hctrl hg₂ u₀ u₁ hmean
  exact ⟨h, ⟨hcont, hu0, hpde, huniq⟩, fun t ht k ↦
    coeff_controlledEvolution_eq hg₁ hg₂ bo2dSymbol isOrderMultiplier_bo2dSymbol s
      (Real.two_pi_pos.trans hT) u₀ h
      (fun τ j ↦ dxL_bo2dSymbol_eq_hilbertTransformX_partialX_partialY s _ j) ht k,
    hT_eq, hnorm⟩

/-- **Subsection 6.2 (Corollaries 4.5 & 4.7 for 2D-BO)**: Bounded linear steering operators and
zero-mean HUM observability for `bo2dSymbol` at any horizon `T > 2π`. -/
theorem bo2d_steering_and_observability {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (s : ℝ)
    (hs : 0 ≤ s) {T : ℝ} (hT : 2 * Real.pi < T) :
    (∃ ν > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂),
      ∃ Φ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
          Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
          controlledEvolution hg₁ hg₂ bo2dSymbol s u₀ (Φ (u₀, u₁)) T = u₁) ∧
        (∀ u₀ u₁ : TorusSobolev2 s, ‖Φ (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖))) ∧
    (∃ δ > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (φ : TorusSobolev2 s),
      φ ∈ zeroMeanSubspace s → δ ^ 2 * ‖φ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T, ‖(stripOpG hg₁ hg₂ s).adjoint
          (((dispersiveGroup bo2dSymbol s).unitaryCLM
            (isUnitary_dispersiveGroup bo2dSymbol s) (-t)).adjoint φ)‖ ^ 2) := by
  have hT_gap : ENNReal.ofReal (2 * Real.pi) /
      asymptoticEigenvalueGap (dispersionEigenvalue bo2dSymbol) < ENNReal.ofReal T := by
    rw [asymptoticEigenvalueGap_bo2dSymbol, two_pi_div_one_lt_iff]; exact hT
  have hγ : 0 < eigenvalueGap (dispersionEigenvalue bo2dSymbol) := by
    rw [eigenvalueGap_bo2dSymbol]; exact zero_lt_one
  exact ⟨steeringOperator_H2 hypH2_bo2dSymbol hγ hg₁ s hs hT_gap,
    observability_zeroMean_H2 hypH2_bo2dSymbol hγ hg₁ s hs hT_gap⟩

/-- **Subsection 6.2 (Theorem 1.4 for 2D-BO, `L1517–1530`)**: Arbitrary-rate rapid exponential
stabilization modulo conserved spatial mean for the linear 2D-BO equation in `H_p^s(𝕋²)`. -/
theorem bo2d_rapidStabilization {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : TorusSobolev2 s →L[ℂ] TorusSobolev2 s, ∃ M > 0, ∀ u₀ : TorusSobolev2 s,
      let u :=
        fun t ↦ (closedLoopFeedbackSemigroup hg₁ hg₂ bo2dSymbol s K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ bo2dSymbol isOrderMultiplier_bo2dSymbol s K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧
        ‖u t - constSobolev s (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam * t) * ‖u₀ - constSobolev s (u₀.coeff (0, 0))‖ :=
  rapidStabilization_H2 isOrderMultiplier_bo2dSymbol hypH2_bo2dSymbol
    (by rw [eigenvalueGap_bo2dSymbol]; exact zero_lt_one) hg₁ hg₂ s hs hlam

/-- **Subsection 6.2 (Remark 1.5 for 2D-BO)**: Exponential stabilization in `L_p^2(𝕋²)` via the
simple dissipative feedback `K = -G^*`. -/
theorem bo2d_dampingStabilization {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) :
    let K := dampingFeedback hg₁ hg₂
    ∃ lam₀ > 0, ∃ M > 0, ∀ u₀ : TorusSobolev2 0,
      let u :=
        fun t ↦ (closedLoopFeedbackSemigroup hg₁ hg₂ bo2dSymbol 0 K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ bo2dSymbol isOrderMultiplier_bo2dSymbol 0 K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧ ‖u t‖ ≤ ‖u₀‖ ∧
        ‖u t - constSobolev 0 (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam₀ * t) * ‖u₀ - constSobolev 0 (u₀.coeff (0, 0))‖ :=
  dampingStabilization_H2 isOrderMultiplier_bo2dSymbol hypH2_bo2dSymbol
    (by rw [eigenvalueGap_bo2dSymbol]; exact zero_lt_one) hg₁ hg₂

/-! ### 3. Benjamin–Ono–Zakharov–Kuznetsov (BOZK) Equation (Subsection 6.3) -/

/-- **Subsection 6.3 (`\eqref{BOZK}`, `L1545–1580`)**: Exact controllability of the linear BOZK
equation `∂_t u - ℋ^{(x)} ∂_x² u + ∂_x ∂_y² u = G(h)` in `H_p^s(𝕋²)` (`s ≥ 0`) at any horizon
`T > 2π`, with control constant `ν > 0` independent of `g₁`, `u₀`, and `u₁`. -/
theorem bozk_exactControllability {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (s : ℝ)
    (hs : 0 ≤ s) {T : ℝ} (hT : 2 * Real.pi < T) :
    ∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (u₀ u₁ : TorusSobolev2 s),
      u₀.coeff (0, 0) = u₁.coeff (0, 0) →
      ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        let u := controlledEvolution hg₁ hg₂ bozkSymbol s u₀ h
        IsUniqueControlledSolution hg₁ hg₂ bozkSymbol isOrderMultiplier_bozkSymbol s T u₀ h u ∧
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℤ × ℤ, (u t).coeff k = u₀.coeff k +
          ∫ τ in (0 : ℝ)..t,
            ((hilbertTransformX (s - 1 - 1) (partialX (s - 1) (partialX s (u τ)))).coeff k -
              (partialX (s - 1 - 1) (partialY (s - 1) (partialY s (u τ)))).coeff k +
              (stripOpG hg₁ hg₂ s (h τ)).coeff k)) ∧
        u T = u₁ ∧ ‖h‖ ≤ ν * (‖u₀‖ + ‖u₁‖) := by
  have hT_gap : ENNReal.ofReal (2 * Real.pi) /
      asymptoticEigenvalueGap (dispersionEigenvalue bozkSymbol) < ENNReal.ofReal T := by
    rw [asymptoticEigenvalueGap_bozkSymbol, two_pi_div_one_lt_iff]; exact hT
  have hγ : 0 < eigenvalueGap (dispersionEigenvalue bozkSymbol) := by
    rw [eigenvalueGap_bozkSymbol]; exact zero_lt_one
  obtain ⟨ν, hν, hctrl⟩ := exactControllability_H3 isOrderMultiplier_bozkSymbol hypH3_bozkSymbol hγ
    hg₂ s hs hT_gap
  refine ⟨ν, hν, fun hg₁ u₀ u₁ hmean ↦ ?_⟩
  obtain ⟨h, hcont, hu0, hpde, huniq, hT_eq, hnorm⟩ := hctrl hg₁ u₀ u₁ hmean
  exact ⟨h, ⟨hcont, hu0, hpde, huniq⟩, fun t ht k ↦
    coeff_controlledEvolution_eq hg₁ hg₂ bozkSymbol isOrderMultiplier_bozkSymbol s
      (Real.two_pi_pos.trans hT) u₀ h
      (fun τ j ↦ dxL_bozkSymbol_eq_hilbertTransformX_partialX_sq_sub s _ j) ht k,
    hT_eq, hnorm⟩

/-- **Subsection 6.3 (Corollaries 4.5 & 4.7 for BOZK)**: Bounded linear steering operators and
zero-mean HUM observability for `bozkSymbol` at any horizon `T > 2π`. -/
theorem bozk_steering_and_observability {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (s : ℝ)
    (hs : 0 ≤ s) {T : ℝ} (hT : 2 * Real.pi < T) :
    (∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁),
      ∃ Φ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
          Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
          controlledEvolution hg₁ hg₂ bozkSymbol s u₀ (Φ (u₀, u₁)) T = u₁) ∧
        (∀ u₀ u₁ : TorusSobolev2 s, ‖Φ (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖))) ∧
    (∃ δ > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (φ : TorusSobolev2 s),
      φ ∈ zeroMeanSubspace s → δ ^ 2 * ‖φ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T, ‖(stripOpG hg₁ hg₂ s).adjoint
          (((dispersiveGroup bozkSymbol s).unitaryCLM
            (isUnitary_dispersiveGroup bozkSymbol s) (-t)).adjoint φ)‖ ^ 2) := by
  have hT_gap : ENNReal.ofReal (2 * Real.pi) /
      asymptoticEigenvalueGap (dispersionEigenvalue bozkSymbol) < ENNReal.ofReal T := by
    rw [asymptoticEigenvalueGap_bozkSymbol, two_pi_div_one_lt_iff]; exact hT
  have hγ : 0 < eigenvalueGap (dispersionEigenvalue bozkSymbol) := by
    rw [eigenvalueGap_bozkSymbol]; exact zero_lt_one
  exact ⟨steeringOperator_H3 hypH3_bozkSymbol hγ hg₂ s hs hT_gap,
    observability_zeroMean_H3 hypH3_bozkSymbol hγ hg₂ s hs hT_gap⟩

/-- **Subsection 6.3 (Theorem 1.4 for BOZK, `L1579–1580`)**: Arbitrary-rate rapid exponential
stabilization modulo conserved spatial mean for the linear BOZK equation in `H_p^s(𝕋²)`. -/
theorem bozk_rapidStabilization {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : TorusSobolev2 s →L[ℂ] TorusSobolev2 s, ∃ M > 0, ∀ u₀ : TorusSobolev2 s,
      let u :=
        fun t ↦ (closedLoopFeedbackSemigroup hg₁ hg₂ bozkSymbol s K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ bozkSymbol isOrderMultiplier_bozkSymbol s K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧
        ‖u t - constSobolev s (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam * t) * ‖u₀ - constSobolev s (u₀.coeff (0, 0))‖ :=
  rapidStabilization_H3 isOrderMultiplier_bozkSymbol hypH3_bozkSymbol
    (by rw [eigenvalueGap_bozkSymbol]; exact zero_lt_one) hg₁ hg₂ s hs hlam

/-- **Subsection 6.3 (Remark 1.5 for BOZK)**: Exponential stabilization in `L_p^2(𝕋²)` via the
simple dissipative feedback `K = -G^*`. -/
theorem bozk_dampingStabilization {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) :
    let K := dampingFeedback hg₁ hg₂
    ∃ lam₀ > 0, ∃ M > 0, ∀ u₀ : TorusSobolev2 0,
      let u :=
        fun t ↦ (closedLoopFeedbackSemigroup hg₁ hg₂ bozkSymbol 0 K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ bozkSymbol isOrderMultiplier_bozkSymbol 0 K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧ ‖u t‖ ≤ ‖u₀‖ ∧
        ‖u t - constSobolev 0 (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam₀ * t) * ‖u₀ - constSobolev 0 (u₀.coeff (0, 0))‖ :=
  dampingStabilization_H3 isOrderMultiplier_bozkSymbol hypH3_bozkSymbol
    (by rw [eigenvalueGap_bozkSymbol]; exact zero_lt_one) hg₁ hg₂

/-! ### 4. Dispersion-Generalized BOZK (dgBOZK) Equation (Subsection 6.4) -/

/-- **Subsection 6.4 (valid integer case, `α = m ≥ 1`)**: Exact controllability of the linear
dgBOZK equation `∂_t u - D_x^m ∂_x u + ∂_x ∂_y² u = G(h)` in `H_p^s(𝕋²)` (`s ≥ 0`) at any horizon
`T > 2π`, where `γ = γ' = 1`. -/
theorem dgbozk_natCast_exactControllability {m : ℕ} (hm : 1 ≤ m) {g₂ : Circle2Pi → ℝ}
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {T : ℝ} (hT : 2 * Real.pi < T) :
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    ∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (u₀ u₁ : TorusSobolev2 s),
      u₀.coeff (0, 0) = u₁.coeff (0, 0) →
      ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        let b := dgbozkSymbol (m : ℝ)
        let hb := isOrderMultiplier_dgbozkSymbol hm_pos
        let u := controlledEvolution hg₁ hg₂ b s u₀ h
        IsUniqueControlledSolution hg₁ hg₂ b hb s T u₀ h u ∧
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℤ × ℤ, (u t).coeff k = u₀.coeff k +
          ∫ τ in (0 : ℝ)..t,
            ((fracDerivX hm_pos (s - 1) (partialX s (u τ))).coeff k -
              (partialX (s - 1 - 1) (partialY (s - 1) (partialY s (u τ)))).coeff k +
              (stripOpG hg₁ hg₂ s (h τ)).coeff k)) ∧
        u T = u₁ ∧ ‖h‖ ≤ ν * (‖u₀‖ + ‖u₁‖) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  obtain ⟨hb, hH3, hγ_eq, hγ'_eq⟩ := eigenvalueGap_dgbozkSymbol_natCast hm
  have hT_gap : ENNReal.ofReal (2 * Real.pi) /
      asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol (m : ℝ))) < ENNReal.ofReal T := by
    rw [hγ'_eq, two_pi_div_one_lt_iff]; exact hT
  have hγ : 0 < eigenvalueGap (dispersionEigenvalue (dgbozkSymbol (m : ℝ))) := by
    rw [hγ_eq]; exact zero_lt_one
  obtain ⟨ν, hν, hctrl⟩ := exactControllability_H3 hb hH3 hγ hg₂ s hs hT_gap
  refine ⟨ν, hν, fun hg₁ u₀ u₁ hmean ↦ ?_⟩
  obtain ⟨h, hcont, hu0, hpde, huniq, hT_eq, hnorm⟩ := hctrl hg₁ u₀ u₁ hmean
  exact ⟨h, ⟨hcont, hu0, hpde, huniq⟩, fun t ht k ↦
    coeff_controlledEvolution_eq hg₁ hg₂ (dgbozkSymbol (m : ℝ))
      (isOrderMultiplier_dgbozkSymbol hm_pos) s (Real.two_pi_pos.trans hT) u₀ h
      (fun τ j ↦ dxL_dgbozkSymbol_eq_fracDerivX_partialX_sub_partialX_partialY_sq hm_pos s _ j)
      ht k,
    hT_eq, hnorm⟩

/-- **Subsection 6.4 (valid integer case, Corollaries 4.5 & 4.7)**: Bounded linear steering and
zero-mean HUM observability for `dgbozkSymbol m` (`1 ≤ m`) at any `T > 2π`. -/
theorem dgbozk_natCast_steering_and_observability {m : ℕ} (hm : 1 ≤ m) {g₂ : Circle2Pi → ℝ}
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {T : ℝ} (hT : 2 * Real.pi < T) :
    (∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁),
      ∃ Φ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
          Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
          controlledEvolution hg₁ hg₂ (dgbozkSymbol (m : ℝ)) s u₀ (Φ (u₀, u₁)) T = u₁) ∧
        (∀ u₀ u₁ : TorusSobolev2 s, ‖Φ (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖))) ∧
    (∃ δ > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (φ : TorusSobolev2 s),
      φ ∈ zeroMeanSubspace s → δ ^ 2 * ‖φ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T, ‖(stripOpG hg₁ hg₂ s).adjoint
          (((dispersiveGroup (dgbozkSymbol (m : ℝ)) s).unitaryCLM
            (isUnitary_dispersiveGroup (dgbozkSymbol (m : ℝ)) s) (-t)).adjoint φ)‖ ^ 2) := by
  obtain ⟨_, hH3, hγ_eq, hγ'_eq⟩ := eigenvalueGap_dgbozkSymbol_natCast hm
  have hT_gap : ENNReal.ofReal (2 * Real.pi) /
      asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol (m : ℝ))) < ENNReal.ofReal T := by
    rw [hγ'_eq, two_pi_div_one_lt_iff]; exact hT
  have hγ : 0 < eigenvalueGap (dispersionEigenvalue (dgbozkSymbol (m : ℝ))) := by
    rw [hγ_eq]; exact zero_lt_one
  exact ⟨steeringOperator_H3 hH3 hγ hg₂ s hs hT_gap,
    observability_zeroMean_H3 hH3 hγ hg₂ s hs hT_gap⟩

/-- **Subsection 6.4 (valid integer case, Theorem 1.4)**: Rapid exponential stabilization modulo
spatial mean for `dgbozkSymbol m` (`1 ≤ m`) at any decay rate `λ > 0`. -/
theorem dgbozk_natCast_rapidStabilization {m : ℕ} (hm : 1 ≤ m) {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {lam : ℝ}
    (hlam : 0 < lam) :
    let b := dgbozkSymbol (m : ℝ)
    let hb := isOrderMultiplier_dgbozkSymbol (Nat.cast_pos.2 hm)
    ∃ K : TorusSobolev2 s →L[ℂ] TorusSobolev2 s, ∃ M > 0, ∀ u₀ : TorusSobolev2 s,
      let u := fun t ↦ (closedLoopFeedbackSemigroup hg₁ hg₂ b s K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ b hb s K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧
        ‖u t - constSobolev s (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam * t) * ‖u₀ - constSobolev s (u₀.coeff (0, 0))‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  obtain ⟨_, hH3, hγ_eq, _⟩ := eigenvalueGap_dgbozkSymbol_natCast hm
  exact rapidStabilization_H3 (isOrderMultiplier_dgbozkSymbol hm_pos) hH3
    (by rw [hγ_eq]; exact zero_lt_one) hg₁ hg₂ s hs hlam

/-- **Subsection 6.4 (valid integer case, Remark 1.5)**: `L_p^2(𝕋²)` dissipative stabilization via
`K = -G^*` for `dgbozkSymbol m` (`1 ≤ m`). -/
theorem dgbozk_natCast_dampingStabilization {m : ℕ} (hm : 1 ≤ m) {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) :
    let b := dgbozkSymbol (m : ℝ)
    let hb := isOrderMultiplier_dgbozkSymbol (Nat.cast_pos.2 hm)
    let K := dampingFeedback hg₁ hg₂
    ∃ lam₀ > 0, ∃ M > 0, ∀ u₀ : TorusSobolev2 0,
      let u := fun t ↦ (closedLoopFeedbackSemigroup hg₁ hg₂ b 0 K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ b hb 0 K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧ ‖u t‖ ≤ ‖u₀‖ ∧
        ‖u t - constSobolev 0 (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam₀ * t) * ‖u₀ - constSobolev 0 (u₀.coeff (0, 0))‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  obtain ⟨_, hH3, hγ_eq, _⟩ := eigenvalueGap_dgbozkSymbol_natCast hm
  exact dampingStabilization_H3 (isOrderMultiplier_dgbozkSymbol hm_pos) hH3
    (by rw [hγ_eq]; exact zero_lt_one) hg₁ hg₂

/-- **Subsection 6.4 (sharp general-`α` controllability under gap hypotheses)**: For arbitrary
`α > 0`, exact controllability of `\eqref{DGBOZK}` holds whenever `γ(dgbozkSymbol α) > 0` and
`T > 2π / γ'(dgbozkSymbol α)`. -/
theorem dgbozk_exactControllability_of_gap {α : ℝ} (hα : 0 < α)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)))
    {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) /
      asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)) < ENNReal.ofReal T) :
    ∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (u₀ u₁ : TorusSobolev2 s),
      u₀.coeff (0, 0) = u₁.coeff (0, 0) →
      ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        let b := dgbozkSymbol α
        let hb := isOrderMultiplier_dgbozkSymbol hα
        let u := controlledEvolution hg₁ hg₂ b s u₀ h
        IsUniqueControlledSolution hg₁ hg₂ b hb s T u₀ h u ∧
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℤ × ℤ, (u t).coeff k = u₀.coeff k +
          ∫ τ in (0 : ℝ)..t,
            ((fracDerivX hα (s - 1) (partialX s (u τ))).coeff k -
              (partialX (s - 1 - 1) (partialY (s - 1) (partialY s (u τ)))).coeff k +
              (stripOpG hg₁ hg₂ s (h τ)).coeff k)) ∧
        u T = u₁ ∧ ‖h‖ ≤ ν * (‖u₀‖ + ‖u₁‖) := by
  obtain ⟨ν, hν, hctrl⟩ := exactControllability_H3 (isOrderMultiplier_dgbozkSymbol hα)
    (hypH3_dgbozkSymbol hα) hγ hg₂ s hs hT
  refine ⟨ν, hν, fun hg₁ u₀ u₁ hmean ↦ ?_⟩
  obtain ⟨h, hcont, hu0, hpde, huniq, hT_eq, hnorm⟩ := hctrl hg₁ u₀ u₁ hmean
  exact ⟨h, ⟨hcont, hu0, hpde, huniq⟩, fun t ht k ↦
    coeff_controlledEvolution_eq hg₁ hg₂ (dgbozkSymbol α) (isOrderMultiplier_dgbozkSymbol hα) s
      (two_pi_div_lt_iff.1 hT).1 u₀ h
      (fun τ j ↦ dxL_dgbozkSymbol_eq_fracDerivX_partialX_sub_partialX_partialY_sq hα s _ j) ht k,
    hT_eq, hnorm⟩

/-- **Subsection 6.4 (sharp general-`α` rapid stabilization under gap hypotheses)**: Rapid
exponential stabilization modulo mean for `dgbozkSymbol α` (`α > 0`) whenever `γ > 0`. -/
theorem dgbozk_rapidStabilization_of_gap {α : ℝ} (hα : 0 < α)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)))
    {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂)
    (s : ℝ) (hs : 0 ≤ s) {lam : ℝ} (hlam : 0 < lam) :
    let b := dgbozkSymbol α
    let hb := isOrderMultiplier_dgbozkSymbol hα
    ∃ K : TorusSobolev2 s →L[ℂ] TorusSobolev2 s, ∃ M > 0, ∀ u₀ : TorusSobolev2 s,
      let u := fun t ↦ (closedLoopFeedbackSemigroup hg₁ hg₂ b s K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ b hb s K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧
        ‖u t - constSobolev s (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam * t) * ‖u₀ - constSobolev s (u₀.coeff (0, 0))‖ :=
  rapidStabilization_H3 (isOrderMultiplier_dgbozkSymbol hα) (hypH3_dgbozkSymbol hα) hγ
    hg₁ hg₂ s hs hlam

/-- **Subsection 6.4 (sharp general-`α` `L²` damping stabilization under gap hypotheses)**: `L_p^2`
dissipative stabilization via `K = -G^*` for `dgbozkSymbol α` (`α > 0`) whenever `γ > 0`. -/
theorem dgbozk_dampingStabilization_of_gap {α : ℝ} (hα : 0 < α)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)))
    {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) :
    let b := dgbozkSymbol α
    let hb := isOrderMultiplier_dgbozkSymbol hα
    let K := dampingFeedback hg₁ hg₂
    ∃ lam₀ > 0, ∃ M > 0, ∀ u₀ : TorusSobolev2 0,
      let u := fun t ↦ (closedLoopFeedbackSemigroup hg₁ hg₂ b 0 K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ b hb 0 K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧ ‖u t‖ ≤ ‖u₀‖ ∧
        ‖u t - constSobolev 0 (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam₀ * t) * ‖u₀ - constSobolev 0 (u₀.coeff (0, 0))‖ :=
  dampingStabilization_H3 (isOrderMultiplier_dgbozkSymbol hα) (hypH3_dgbozkSymbol hα) hγ hg₁ hg₂

/-- **Subsection 6.4 errata summary (`L1642–1643` of `arXiv:2210.09130`)**: While `dgbozkSymbol`
satisfies `(H3)` for all `α > 0`, the uniform `T > 2π` controllability/stabilization conclusion
fails at non-integer exponents: (1) at `α = 1/2`, `γ' ≤ 3 - 2√2 < 1` and `T = 3π > 2π` fails
`2π < γ' T`; (2) for every `T₀ > 0`, some `α > 0` satisfies `γ' T₀ < 2π`; and (3) some
`α ∈ [1/2, 1]` has `γ = 0`. -/
theorem dgbozk_noninteger_gap_obstructions :
    (asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol (1 / 2))) ≤
        ENNReal.ofReal (3 - 2 * Real.sqrt 2) ∧
      ENNReal.ofReal (3 - 2 * Real.sqrt 2) < 1 ∧
      ¬ (ENNReal.ofReal (2 * Real.pi) <
        asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol (1 / 2))) *
          ENNReal.ofReal (3 * Real.pi))) ∧
    (∀ T₀ : ℝ, 0 < T₀ → ∃ α > 0,
      asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)) * ENNReal.ofReal T₀ <
        ENNReal.ofReal (2 * Real.pi)) ∧
    (∃ α ∈ Set.Icc (1 / 2 : ℝ) 1,
      eigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)) = 0) :=
  ⟨asymptoticEigenvalueGap_dgbozkSymbol_half,
    fun _ hT₀ ↦ exists_dgbozkSymbol_time_threshold_violation hT₀,
    exists_eigenvalueGap_dgbozkSymbol_eq_zero⟩

/-! ### 5. Remark 4.8 Concrete Superlinear Realization (`γ' = ⊤`, Any `T > 0`) -/

/-- **Remark 4.8 (`L1396–1398`) concrete realization**: For `cantorSuperlinearSymbol` (`r = 5`,
`(H3)`, `γ > 0`, `γ' = ⊤`), exact controllability, bounded linear steering, zero-mean HUM
observability, rapid exponential stabilization at any rate `λ > 0`, and `L_p^2(𝕋²)` dissipative
stabilization all hold at **every** positive time horizon `T > 0`. -/
theorem cantorSuperlinear_arbitrary_horizon {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {T : ℝ} (hT : 0 < T) {lam : ℝ}
    (hlam : 0 < lam) :
    (∃ ν > 0, ∀ {g₁' : Circle2Pi → ℝ} (hg₁' : IsStripWeight g₁') (u₀ u₁ : TorusSobolev2 s),
      u₀.coeff (0, 0) = u₁.coeff (0, 0) →
      ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        let u := controlledEvolution hg₁' hg₂ cantorSuperlinearSymbol s u₀ h
        IsUniqueControlledSolution hg₁' hg₂ cantorSuperlinearSymbol
          isOrderMultiplier_cantorSuperlinearSymbol s T u₀ h u ∧
        u T = u₁ ∧ ‖h‖ ≤ ν * (‖u₀‖ + ‖u₁‖)) ∧
    (∃ ν > 0, ∀ {g₁' : Circle2Pi → ℝ} (hg₁' : IsStripWeight g₁'),
      ∃ Φ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
          Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
          controlledEvolution hg₁' hg₂ cantorSuperlinearSymbol s u₀ (Φ (u₀, u₁)) T = u₁) ∧
        (∀ u₀ u₁ : TorusSobolev2 s, ‖Φ (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖))) ∧
    (∃ δ > 0, ∀ {g₁' : Circle2Pi → ℝ} (hg₁' : IsStripWeight g₁') (φ : TorusSobolev2 s),
      φ ∈ zeroMeanSubspace s → δ ^ 2 * ‖φ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T, ‖(stripOpG hg₁' hg₂ s).adjoint
          (((dispersiveGroup cantorSuperlinearSymbol s).unitaryCLM
            (isUnitary_dispersiveGroup cantorSuperlinearSymbol s) (-t)).adjoint φ)‖ ^ 2) ∧
    (∃ K : TorusSobolev2 s →L[ℂ] TorusSobolev2 s, ∃ M > 0, ∀ u₀ : TorusSobolev2 s,
      let u := fun t ↦
        (closedLoopFeedbackSemigroup hg₁ hg₂ cantorSuperlinearSymbol s K).realOperator t u₀
      IsUniqueClosedLoopSolution hg₁ hg₂ cantorSuperlinearSymbol
        isOrderMultiplier_cantorSuperlinearSymbol s K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧
        ‖u t - constSobolev s (u₀.coeff (0, 0))‖ ≤
          M * Real.exp (-lam * t) * ‖u₀ - constSobolev s (u₀.coeff (0, 0))‖) ∧
    (let K := dampingFeedback hg₁ hg₂
      ∃ lam₀ > 0, ∃ M > 0, ∀ u₀ : TorusSobolev2 0,
        let u := fun t ↦
          (closedLoopFeedbackSemigroup hg₁ hg₂ cantorSuperlinearSymbol 0 K).realOperator t u₀
        IsUniqueClosedLoopSolution hg₁ hg₂ cantorSuperlinearSymbol
          isOrderMultiplier_cantorSuperlinearSymbol 0 K u₀ u ∧
        ∀ t : ℝ, 0 ≤ t → (u t).coeff (0, 0) = u₀.coeff (0, 0) ∧ ‖u t‖ ≤ ‖u₀‖ ∧
          ‖u t - constSobolev 0 (u₀.coeff (0, 0))‖ ≤
            M * Real.exp (-lam₀ * t) * ‖u₀ - constSobolev 0 (u₀.coeff (0, 0))‖) := by
  have hdiv : ENNReal.ofReal (2 * Real.pi) /
      asymptoticEigenvalueGap (dispersionEigenvalue cantorSuperlinearSymbol) < ENNReal.ofReal T :=
    two_pi_div_lt_of_infinite_gap asymptoticEigenvalueGap_cantorSuperlinearSymbol hT
  have hso := steering_and_observability_of_infinite_gap_H3 hypH3_cantorSuperlinearSymbol
    eigenvalueGap_cantorSuperlinearSymbol_pos asymptoticEigenvalueGap_cantorSuperlinearSymbol
    hg₂ s hs hT
  refine ⟨?_, hso.1, hso.2,
    rapidStabilization_H3 isOrderMultiplier_cantorSuperlinearSymbol hypH3_cantorSuperlinearSymbol
      eigenvalueGap_cantorSuperlinearSymbol_pos hg₁ hg₂ s hs hlam,
    dampingStabilization_H3 isOrderMultiplier_cantorSuperlinearSymbol hypH3_cantorSuperlinearSymbol
      eigenvalueGap_cantorSuperlinearSymbol_pos hg₁ hg₂⟩
  obtain ⟨ν, hν, hctrl⟩ := exactControllability_H3 isOrderMultiplier_cantorSuperlinearSymbol
    hypH3_cantorSuperlinearSymbol eigenvalueGap_cantorSuperlinearSymbol_pos hg₂ s hs hdiv
  exact ⟨ν, hν, fun hg₁' u₀ u₁ hmean ↦ by
    obtain ⟨h, hcont, hu0, hpde, huniq, hT_eq, hnorm⟩ := hctrl hg₁' u₀ u₁ hmean
    exact ⟨h, ⟨hcont, hu0, hpde, huniq⟩, hT_eq, hnorm⟩⟩

/-! ### 6. Joint Non-Vacuity Witnesses on Canonical Strip Weights and Distinct Modes -/

/-- **Joint non-vacuity witness (ZK, `s = 1` & `L²`, `T = 9 > 2π`)**: Simultaneously instantiates
`g₁ = g₂ = canonicalStripWeight`, distinct equal-mean non-zero-mean states `u₀ ≠ u₁` with spatial
mean `1`, exact controllability over `[0, 9]`, rapid exponential stabilization at rate `λ = 1`, and
`L²` dissipative stabilization via `K = -G^*`. -/
theorem zk_joint_nonvacuity_witness :
    let g := canonicalStripWeight
    let u₀ : TorusSobolev2 1 := constSobolev 1 1 + psiMode 1 (1, 0)
    let u₁ : TorusSobolev2 1 := constSobolev 1 1 + psiMode 1 (2, 1)
    let v₀ : TorusSobolev2 0 := constSobolev 0 1 + psiMode 0 (1, 0)
    IsStripWeight g ∧ u₀ ≠ u₁ ∧ u₀.coeff (0, 0) = u₁.coeff (0, 0) ∧
    (u₀ - constSobolev 1 (u₀.coeff (0, 0)) ≠ 0) ∧
    (∃ h : Lp (TorusSobolev2 1) 2 (volume.restrict (Set.Icc 0 (9 : ℝ))),
      let u := controlledEvolution isStripWeight_canonicalStripWeight
        isStripWeight_canonicalStripWeight zkSymbol 1 u₀ h
      IsUniqueControlledSolution isStripWeight_canonicalStripWeight
        isStripWeight_canonicalStripWeight zkSymbol isOrderMultiplier_zkSymbol
        1 9 u₀ h u ∧ u 9 = u₁) ∧
    (∃ K : TorusSobolev2 1 →L[ℂ] TorusSobolev2 1, ∃ M > 0,
      let u := fun t ↦ (closedLoopFeedbackSemigroup isStripWeight_canonicalStripWeight
        isStripWeight_canonicalStripWeight zkSymbol 1 K).realOperator t u₀
      IsUniqueClosedLoopSolution isStripWeight_canonicalStripWeight
        isStripWeight_canonicalStripWeight zkSymbol isOrderMultiplier_zkSymbol
        1 K u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → ‖u t - constSobolev 1 1‖ ≤ M * Real.exp (-t) * ‖psiMode 1 (1, 0)‖) ∧
    (let K := dampingFeedback isStripWeight_canonicalStripWeight isStripWeight_canonicalStripWeight
      ∃ lam₀ > 0, ∃ M > 0,
        let u := fun t ↦ (closedLoopFeedbackSemigroup isStripWeight_canonicalStripWeight
          isStripWeight_canonicalStripWeight zkSymbol 0 K).realOperator t v₀
        IsUniqueClosedLoopSolution isStripWeight_canonicalStripWeight
          isStripWeight_canonicalStripWeight zkSymbol isOrderMultiplier_zkSymbol
          0 K v₀ u ∧
        ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ ‖v₀‖ ∧
          ‖u t - constSobolev 0 1‖ ≤ M * Real.exp (-lam₀ * t) * ‖psiMode 0 (1, 0)‖) := by
  have hT9 : 2 * Real.pi < (9 : ℝ) := by linarith [Real.pi_lt_four]
  let g := canonicalStripWeight
  let u₀ : TorusSobolev2 1 := constSobolev 1 1 + psiMode 1 (1, 0)
  let u₁ : TorusSobolev2 1 := constSobolev 1 1 + psiMode 1 (2, 1)
  let v₀ : TorusSobolev2 0 := constSobolev 0 1 + psiMode 0 (1, 0)
  have hne : u₀ ≠ u₁ := fun h ↦ by
    have hc := congrArg (fun w : TorusSobolev2 1 ↦ w.coeff (1, 0)) h
    simp [u₀, u₁, one_div] at hc
  have hmean : u₀.coeff (0, 0) = u₁.coeff (0, 0) := by simp [u₀, u₁]
  have hnonz : u₀ - constSobolev 1 (u₀.coeff (0, 0)) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun w : TorusSobolev2 1 ↦ w.coeff (1, 0)) h
    simp [u₀, one_div] at hc
  obtain ⟨_, _, hctrl⟩ := zk_exactControllability isStripWeight_canonicalStripWeight 1 zero_le_one
    hT9
  obtain ⟨h, hsol, _, h9, _⟩ := hctrl isStripWeight_canonicalStripWeight u₀ u₁ hmean
  obtain ⟨K, M, hM, hrap⟩ := zk_rapidStabilization isStripWeight_canonicalStripWeight
    isStripWeight_canonicalStripWeight 1 zero_le_one one_pos
  obtain ⟨hsolK, hdecK⟩ := hrap u₀
  obtain ⟨lam₀, hlam₀, M₀, hM₀, hdamp⟩ := zk_dampingStabilization
    isStripWeight_canonicalStripWeight isStripWeight_canonicalStripWeight
  obtain ⟨hsolD, hdecD⟩ := hdamp v₀
  refine ⟨isStripWeight_canonicalStripWeight, hne, hmean, hnonz, ⟨h, hsol, h9⟩, ⟨K, M, hM, hsolK,
    fun t ht ↦ ?_⟩, ⟨lam₀, hlam₀, M₀, hM₀, hsolD, fun t ht ↦ ?_⟩⟩
  · have h1 := (hdecK t ht).2
    simpa [u₀, one_mul] using h1
  · have h1 := (hdecD t ht).2
    simpa [v₀] using h1

/-- **Joint non-vacuity witness (`(H2)` 2D-BO, `s = 1`, `T = 9 > 2π`)**: Instantiates
`bo2d_exactControllability` and `bo2d_rapidStabilization` on `canonicalStripWeight` and distinct
equal-mean states `u₀ ≠ u₁`. -/
theorem bo2d_joint_nonvacuity_witness :
    let u₀ : TorusSobolev2 1 := constSobolev 1 1 + psiMode 1 (1, 0)
    let u₁ : TorusSobolev2 1 := constSobolev 1 1 + psiMode 1 (2, 1)
    u₀ ≠ u₁ ∧
    (∃ h : Lp (TorusSobolev2 1) 2 (volume.restrict (Set.Icc 0 (9 : ℝ))),
      controlledEvolution isStripWeight_canonicalStripWeight isStripWeight_canonicalStripWeight
        bo2dSymbol 1 u₀ h 9 = u₁) ∧
    (∃ K : TorusSobolev2 1 →L[ℂ] TorusSobolev2 1, ∃ M > 0, ∀ t : ℝ, 0 ≤ t →
      ‖(closedLoopFeedbackSemigroup isStripWeight_canonicalStripWeight
        isStripWeight_canonicalStripWeight bo2dSymbol 1 K).realOperator t u₀ -
          constSobolev 1 1‖ ≤ M * Real.exp (-t) * ‖psiMode 1 (1, 0)‖) := by
  have hT9 : 2 * Real.pi < (9 : ℝ) := by linarith [Real.pi_lt_four]
  let u₀ : TorusSobolev2 1 := constSobolev 1 1 + psiMode 1 (1, 0)
  let u₁ : TorusSobolev2 1 := constSobolev 1 1 + psiMode 1 (2, 1)
  have hne : u₀ ≠ u₁ := fun h ↦ by
    have hc := congrArg (fun w : TorusSobolev2 1 ↦ w.coeff (1, 0)) h
    simp [u₀, u₁, one_div] at hc
  have hmean : u₀.coeff (0, 0) = u₁.coeff (0, 0) := by simp [u₀, u₁]
  obtain ⟨_, _, hctrl⟩ := bo2d_exactControllability isStripWeight_canonicalStripWeight 1
    zero_le_one hT9
  obtain ⟨h, _, _, h9, _⟩ := hctrl isStripWeight_canonicalStripWeight u₀ u₁ hmean
  obtain ⟨K, M, hM, hrap⟩ := bo2d_rapidStabilization isStripWeight_canonicalStripWeight
    isStripWeight_canonicalStripWeight 1 zero_le_one one_pos
  obtain ⟨_, hdecK⟩ := hrap u₀
  exact ⟨hne, ⟨h, h9⟩, ⟨K, M, hM, fun t ht ↦ by simpa [u₀, one_mul] using (hdecK t ht).2⟩⟩

end Papers.arxiv_2210_09130
