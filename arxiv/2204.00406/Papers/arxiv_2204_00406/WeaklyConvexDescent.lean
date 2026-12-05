module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00406.Defs
public import Papers.arxiv_2204_00406.StochasticProcess
public import Papers.arxiv_2204_00406.SubproblemInexactness

import Papers.arxiv_2204_00406.AuxiliaryVariance
import Papers.arxiv_2204_00406.ProximalAndConjugate

/-!
# Weakly Convex One-Step and Expected Epoch Descent for SNSPP

Formalizes the deterministic one-step descent inequalities and expected epoch descent for
`arXiv:2204.00406` (`v1`, Section 5.1 and Appendix B, `spp_article.tex:552-586, 1015-1280`)
under standard Lean axioms:

* Deterministic one-step variable-metric proximal inequality (`eqn:starting_point`,
  `weaklyConvexOneStepRaw_le`) and Young-inequality decomposition (`eq:esti-prep`,
  `weaklyConvexOneStepYoung_le`).
* Epoch anchor deviation sum bound (`eq:vr-sumsum`, `sum_sq_norm_sub_anchor_le`), step-size
  thresholds (`weaklyConvexHatAlphaInv`, `weaklyConvexHatAlpha`), variance-error multiplier
  (`weaklyConvexNuBar`), `MemLp`/`Integrable` helper bounds (`memLp_lipschitzWith_comp`,
  `integrable_norm_sub_sq_of_memLp`), and expected epoch objective descent
  (`eqn:for_complexity_cor`, `epoch_expected_descent`).
* Note: `spp_article.tex:1251` rearranges `ν³_k ≤ 0` into
  `1 / α ≥ (M̄ + L̄) m / (m - (1 - η̄)) + L̄ m / √(2 b)` (verified in
  `appendixB_nu3_le_zero_of_step_bound`), while `(1 - η̄) / (m α) ≤ (1 - η̄) / α` (for
  `m ≥ 1` and `η̄ ∈ (0, 1)`) yields `ν³_k ≤ 0` directly from `α ≤ α̂`. When `lBar = 0`,
  `weaklyConvexNuBar` uses `2 m / (1 - η̄)` while matching `spp_article.tex:1259` verbatim
  whenever `0 < lBar`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator InnerProductSpace
  RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Deterministic One-Step Descent (`eqn:starting_point` and `eq:esti-prep`) -/

section DeterministicOneStep

private lemma phi_detProxUpdate_ne_top {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) :
    P.phi (detProxUpdate P MA α x) ≠ ⊤ := by
  rw [detProxUpdate_eq_proximalMap P MA hα x]
  exact TauCeti.apply_proximalMap_ne_top P.phi_proper P.phi_convex P.phi_lsc hα _

/-- Deterministic one-step variable-metric proximal inequality (`eqn:starting_point`,
`spp_article.tex:1033-1066`) relating `x⁺ = snsppUpdate ... ξ` and
`x̄ = detProxUpdate P MA α x`. -/
theorem weaklyConvexOneStepRaw_le {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) {L : ℝ} (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {α : ℝ≥0} (hα : 0 < α) (κ : Fin b → Fin N)
    {x xTilde xPlus : EuclideanSpace ℝ (Fin n)}
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hxPlus : xPlus = snsppUpdate P MA.gamma α κ x xTilde ξ) (hx_dom : P.phi x ≠ ⊤) :
    let barX := detProxUpdate P MA α x
    let w :=
      batchAdjointCLM P κ ξ - (sampledM P MA.gamma κ).toEuclideanLin x + vrShift P κ xTilde
    psiObjReal P xPlus ≤
      psiObjReal P x + ⟪gradFFull P x - gradFFull P barX, barX - x⟫_ℝ +
        ⟪gradFFull P x - w, xPlus - barX⟫_ℝ -
        (1 / 2 : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) (barX - x) ^ 2 -
        (1 / (2 * (α : ℝ))) * ‖barX - x‖ ^ 2 +
        (1 / 2 : ℝ) * (L - (α : ℝ)⁻¹) * ‖xPlus - x‖ ^ 2 -
        (1 / (2 * (α : ℝ))) * ‖xPlus - barX‖ ^ 2 := by
  intro barX w
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hbar_dom : P.phi barX ≠ ⊤ := phi_detProxUpdate_ne_top P MA hα x
  have hest1 := hL.apply_le_add_inner_add_div_norm_sq x xPlus
  have hxPlus_prox : xPlus = TauCeti.proximalMap P.phi α (x - (α : ℝ) • w) := by
    rw [hxPlus, snsppUpdate_apply]; congr 1
    simp only [w, hatVShift_apply, smul_add, smul_sub]; abel
  have hest2 := three_point_proximalMap_sub_le P.phi_proper P.phi_convex P.phi_lsc hα
    x w barX hbar_dom
  dsimp only at hest2; rw [← hxPlus_prox, norm_sub_rev x barX] at hest2
  let wBar := gradFFull P barX + (fullM P MA.gamma).toEuclideanLin (barX - x)
  have hbar_prox : barX = TauCeti.proximalMap P.phi α (x - (α : ℝ) • wBar) := by
    dsimp only [barX]; rw [detProxUpdate_eq_proximalMap P MA hα x]; congr 1
    simp only [wBar, smul_add]; abel
  have hest3 := three_point_proximalMap_sub_le P.phi_proper P.phi_convex P.phi_lsc hα
    x wBar x hx_dom
  dsimp only at hest3
  rw [← hbar_prox, sub_self, norm_zero, zero_pow two_ne_zero, zero_sub] at hest3
  have hMN_norm : ⟪(fullM P MA.gamma).toEuclideanLin (barX - x), barX - x⟫_ℝ =
      Matrix.weightedNorm (fullM P MA.gamma) (barX - x) ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef (fullM_posSemidef_and_norm_le MA).1, real_inner_comm]
  have hwBar_inner : -⟪wBar, barX - x⟫_ℝ =
      -⟪gradFFull P barX, barX - x⟫_ℝ -
        Matrix.weightedNorm (fullM P MA.gamma) (barX - x) ^ 2 := by
    simp only [wBar, inner_add_left, hMN_norm]; ring
  have hgrad_split : ⟪gradFFull P x, xPlus - x⟫_ℝ - ⟪w, xPlus - barX⟫_ℝ -
      ⟪gradFFull P barX, barX - x⟫_ℝ =
      ⟪gradFFull P x - gradFFull P barX, barX - x⟫_ℝ +
        ⟪gradFFull P x - w, xPlus - barX⟫_ℝ := by
    have hvec : xPlus - x = (xPlus - barX) + (barX - x) := by abel
    rw [hvec, inner_add_right, inner_sub_left, inner_sub_left]; ring
  have hquad_alpha :
      (1 / (2 * (α : ℝ))) * (‖barX - x‖ ^ 2 - ‖xPlus - x‖ ^ 2 - ‖xPlus - barX‖ ^ 2) +
        (1 / (2 * (α : ℝ))) * (-‖barX - x‖ ^ 2 - ‖barX - x‖ ^ 2) + (L / 2) * ‖xPlus - x‖ ^ 2 =
      -(1 / (2 * (α : ℝ))) * ‖barX - x‖ ^ 2 + (1 / 2 : ℝ) * (L - (α : ℝ)⁻¹) * ‖xPlus - x‖ ^ 2 -
        (1 / (2 * (α : ℝ))) * ‖xPlus - barX‖ ^ 2 := by field_simp [hα'.ne']; ring
  have hMN_nn : 0 ≤ (1 / 2 : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) (barX - x) ^ 2 := by
    positivity
  rw [psiObjReal_apply, psiObjReal_apply]; linarith

private lemma young_scaled_le {c σ : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) (a b : ℝ) :
    c * a * b ≤ (c * σ / 2) * a ^ 2 + (c / (2 * σ)) * b ^ 2 := by
  have hmul : 2 * σ * (c * a * b) ≤ c * σ ^ 2 * a ^ 2 + c * b ^ 2 := by
    nlinarith [mul_nonneg hc (sq_nonneg (σ * a - b))]
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (by positivity : (0 : ℝ) < 2 * σ).le)
  have heq1 : (2 * σ)⁻¹ * (2 * σ * (c * a * b)) = c * a * b := by field_simp [hσ.ne']
  have heq2 : (2 * σ)⁻¹ * (c * σ ^ 2 * a ^ 2 + c * b ^ 2) =
      (c * σ / 2) * a ^ 2 + (c / (2 * σ)) * b ^ 2 := by field_simp [hσ.ne']
  linarith

private lemma young_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ : 0 < σ) (u v : E) :
    ⟪u, v⟫_ℝ ≤ (σ / 2) * ‖u‖ ^ 2 + (1 / (2 * σ)) * ‖v‖ ^ 2 := by
  have h := (real_inner_le_norm u v).trans
    (by simpa only [one_mul] using young_scaled_le zero_le_one hσ ‖u‖ ‖v‖)
  simpa only [one_mul] using h

private lemma inner_T3_le {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (hb : 0 < b) (κ : Fin b → Fin N)
    {σ₃ σ₄ : ℝ} (hσ₃ : 0 < σ₃) (hσ₄ : 0 < σ₄) (x barX xPlus : EuclideanSpace ℝ (Fin n)) :
    let T₃ := -(sampledM P MA.gamma κ).toEuclideanLin (xPlus - x) -
      (sampledGradF P κ xPlus - sampledGradF P κ x)
    ⟪T₃, xPlus - barX⟫_ℝ ≤
      (mBar P MA / (2 * σ₃) + lBar P MA / (2 * σ₄)) * ‖xPlus - barX‖ ^ 2 +
        (lBar P MA * σ₄ / 2) * ‖xPlus - x‖ ^ 2 + (mBar P MA * σ₃ / 2) * ‖barX - x‖ ^ 2 := by
  intro T₃
  have hM := sampledM_posSemidef_and_norm_le MA hb κ
  set M_S := sampledM P MA.gamma κ
  have hM_split : M_S.toEuclideanLin (xPlus - x) =
      M_S.toEuclideanLin (xPlus - barX) + M_S.toEuclideanLin (barX - x) := by
    rw [← map_add]; congr 1; abel
  have hM_nn : 0 ≤ ⟪M_S.toEuclideanLin (xPlus - barX), xPlus - barX⟫_ℝ := by
    rw [real_inner_comm, ← Matrix.weightedNorm_sq_of_posSemidef hM.1]; exact sq_nonneg _
  have hM_cross := (((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right (hM.2.2.1 (barX - x)) (norm_nonneg _))).trans
    (young_scaled_le (mBar_nonneg MA) hσ₃ ‖barX - x‖ ‖xPlus - barX‖)
  have hg_cross := (((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right
      ((hasLipschitzGrad_sampledF MA hb κ).lipschitz xPlus x) (norm_nonneg _))).trans
    (young_scaled_le (lBar_nonneg MA) hσ₄ ‖xPlus - x‖ ‖xPlus - barX‖)
  have hinner_eq : ⟪T₃, xPlus - barX⟫_ℝ =
      -⟪M_S.toEuclideanLin (xPlus - barX), xPlus - barX⟫_ℝ -
        ⟪M_S.toEuclideanLin (barX - x), xPlus - barX⟫_ℝ -
        ⟪sampledGradF P κ xPlus - sampledGradF P κ x, xPlus - barX⟫_ℝ := by
    simp only [T₃, M_S, hM_split, inner_sub_left, inner_add_left, inner_neg_left]; ring
  linarith

/-- Pointwise Young-inequality one-step bound (`eq:esti-prep`, `spp_article.tex:1069-1105`) for
arbitrary positive parameters `σ₁, σ₂, σ₃, σ₄, σ₅ > 0`. -/
theorem weaklyConvexOneStepYoung_le {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) {L : ℝ} (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {α : ℝ≥0} (hα : 0 < α) {ε : ℝ} (hb : 0 < b) (κ : Fin b → Fin N)
    {x xTilde xPlus : EuclideanSpace ℝ (Fin n)}
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hstep : IsInexactSNSSPStep P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ)
    (hx_dom : P.phi x ≠ ⊤)
    {σ₁ σ₂ σ₃ σ₄ σ₅ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσ₃ : 0 < σ₃)
    (hσ₄ : 0 < σ₄) (hσ₅ : 0 < σ₅) :
    let barX := detProxUpdate P MA α x
    let nu1 := L + mBar P MA * σ₃ / 2 - 1 / (2 * (α : ℝ))
    let nu2 := (1 / 2 : ℝ) * (L + lBar P MA * σ₄ - 1 / (α : ℝ))
    let nu3 := (1 / 2 : ℝ) *
      (1 / σ₁ + 1 / σ₂ + mBar P MA / σ₃ + lBar P MA / σ₄ + 1 / σ₅ - 1 / (α : ℝ))
    let nu4 := (1 / 2 : ℝ) * (σ₁ + σ₂ * (α : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2) *
      (aBar P / (muStar MA ^ 2 * (b : ℝ)))
    psiObjReal P xPlus - psiObjReal P x ≤
      (σ₅ / 2) * ‖gradFFull P x - vrGrad P κ x xTilde‖ ^ 2 +
        nu1 * ‖barX - x‖ ^ 2 + nu2 * ‖xPlus - x‖ ^ 2 +
        nu3 * ‖barX - xPlus‖ ^ 2 + nu4 * ε ^ 2 := by
  intro barX nu1 nu2 nu3 nu4
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hμ : 0 < muStar MA := muStar_pos MA
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  obtain ⟨hxPlus, xiExact, hxiExact, hnorm⟩ := (isInexactSNSSPStep_iff ..).mp hstep
  have hε : 0 ≤ ε :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (ξ - xiExact)).trans hnorm) (inv_pos.mpr hμ)
  set hatXPlus := snsppUpdate P MA.gamma α κ x xTilde xiExact
  have hM_lin : (sampledM P MA.gamma κ).toEuclideanLin hatXPlus =
      ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
        MA.gamma (κ j) • (P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin hatXPlus) := by
    rw [sampledM_apply, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, Matrix.mul_toEuclideanLin_apply]
  have hAdj : batchAdjointCLM P κ xiExact =
      sampledGradF P κ hatXPlus + (sampledM P MA.gamma κ).toEuclideanLin hatXPlus := by
    rw [batchAdjointCLM_apply, sampledGradF_apply, hM_lin]
    simp_rw [hxiExact, map_add, map_smul, Finset.sum_add_distrib, smul_add]
  let T₁ := -batchAdjointCLM P κ (ξ - xiExact)
  let T₂ := -(sampledM P MA.gamma κ).toEuclideanLin (hatXPlus - xPlus) -
    (sampledGradF P κ hatXPlus - sampledGradF P κ xPlus)
  let T₃ := -(sampledM P MA.gamma κ).toEuclideanLin (xPlus - x) -
    (sampledGradF P κ xPlus - sampledGradF P κ x)
  let w := batchAdjointCLM P κ ξ - (sampledM P MA.gamma κ).toEuclideanLin x + vrShift P κ xTilde
  have hw_decomp :
      gradFFull P x - w = T₁ + T₂ + T₃ + (gradFFull P x - vrGrad P κ x xTilde) := by
    have hxi_split : batchAdjointCLM P κ ξ =
        batchAdjointCLM P κ (ξ - xiExact) + batchAdjointCLM P κ xiExact := by
      rw [← map_add, sub_add_cancel]
    dsimp only [T₁, T₂, T₃, w]
    rw [hxi_split, hAdj, vrShift_apply, vrGrad_apply]; simp only [map_sub]; abel
  have hT₁_sq : ‖T₁‖ ^ 2 ≤ (aBar P / (muStar MA ^ 2 * (b : ℝ))) * ε ^ 2 := by
    have h1 : ‖T₁‖ ≤ Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ)) * ε := by
      rw [show T₁ = -batchAdjointCLM P κ (ξ - xiExact) from rfl, norm_neg]
      exact norm_batchAdjointCLM_sub_le P hμ hb hnorm
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (aBar_nonneg P), Real.sq_sqrt hb'.le]
  have hT₂_sq : ‖T₂‖ ^ 2 ≤
      (α : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2 *
        (aBar P / (muStar MA ^ 2 * (b : ℝ))) * ε ^ 2 := by
    have hM := sampledM_posSemidef_and_norm_le MA hb κ
    have hlip := (hasLipschitzGrad_sampledF MA hb κ).lipschitz hatXPlus xPlus
    have herr := norm_snsppUpdate_sub_exact_le P hα hμ hb hxPlus hnorm
    rw [norm_sub_rev xPlus hatXPlus] at herr
    have h1 : ‖T₂‖ ≤ (lBar P MA + mBar P MA) *
        ((α : ℝ) * Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ)) * ε) := by
      calc ‖T₂‖ ≤ ‖(sampledM P MA.gamma κ).toEuclideanLin (hatXPlus - xPlus)‖ +
              ‖sampledGradF P κ hatXPlus - sampledGradF P κ xPlus‖ := by
            simpa only [T₂, norm_neg] using norm_sub_le
              (-(sampledM P MA.gamma κ).toEuclideanLin (hatXPlus - xPlus))
              (sampledGradF P κ hatXPlus - sampledGradF P κ xPlus)
        _ ≤ (lBar P MA + mBar P MA) * ‖hatXPlus - xPlus‖ := by
          linarith [hM.2.2.1 (hatXPlus - xPlus)]
        _ ≤ _ := mul_le_mul_of_nonneg_left herr (add_nonneg (lBar_nonneg MA) (mBar_nonneg MA))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    simp only [mul_pow, div_pow, Real.sq_sqrt (aBar_nonneg P), Real.sq_sqrt hb'.le]
    ring
  have hgrad_diff : ⟪gradFFull P x - gradFFull P barX, barX - x⟫_ℝ ≤ L * ‖barX - x‖ ^ 2 := by
    calc ⟪gradFFull P x - gradFFull P barX, barX - x⟫_ℝ
        ≤ (L * ‖x - barX‖) * ‖barX - x‖ :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hL.lipschitz x barX) (norm_nonneg _))
      _ = L * ‖barX - x‖ ^ 2 := by rw [norm_sub_rev x barX]; ring
  have hy1 := young_inner_le hσ₁ T₁ (xPlus - barX)
  have hy2 := young_inner_le hσ₂ T₂ (xPlus - barX)
  have hy5 := young_inner_le hσ₅ (gradFFull P x - vrGrad P κ x xTilde) (xPlus - barX)
  have hy3 := inner_T3_le MA hb κ hσ₃ hσ₄ x barX xPlus
  dsimp only at hy3
  have hw_inner : ⟪gradFFull P x - w, xPlus - barX⟫_ℝ =
      ⟪T₁, xPlus - barX⟫_ℝ + ⟪T₂, xPlus - barX⟫_ℝ + ⟪T₃, xPlus - barX⟫_ℝ +
        ⟪gradFFull P x - vrGrad P κ x xTilde, xPlus - barX⟫_ℝ := by
    rw [hw_decomp, inner_add_left, inner_add_left, inner_add_left]
  have hraw := weaklyConvexOneStepRaw_le MA hL hα κ hxPlus hx_dom
  dsimp only at hraw
  have hMN_nn : 0 ≤ (1 / 2 : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) (barX - x) ^ 2 := by
    positivity
  have hT1_mul := mul_le_mul_of_nonneg_left hT₁_sq (by positivity : 0 ≤ σ₁ / 2)
  have hT2_mul := mul_le_mul_of_nonneg_left hT₂_sq (by positivity : 0 ≤ σ₂ / 2)
  have hnorm_rev : ‖xPlus - barX‖ ^ 2 = ‖barX - xPlus‖ ^ 2 := by rw [norm_sub_rev]
  have hcoef :
      L * ‖barX - x‖ ^ 2 + (mBar P MA * σ₃ / 2) * ‖barX - x‖ ^ 2 -
        (1 / (2 * (α : ℝ))) * ‖barX - x‖ ^ 2 +
        ((1 / 2 : ℝ) * (L - (α : ℝ)⁻¹) * ‖xPlus - x‖ ^ 2 +
          (lBar P MA * σ₄ / 2) * ‖xPlus - x‖ ^ 2) +
        ((1 / (2 * σ₁)) * ‖xPlus - barX‖ ^ 2 + (1 / (2 * σ₂)) * ‖xPlus - barX‖ ^ 2 +
          (mBar P MA / (2 * σ₃) + lBar P MA / (2 * σ₄)) * ‖xPlus - barX‖ ^ 2 +
          (1 / (2 * σ₅)) * ‖xPlus - barX‖ ^ 2 - (1 / (2 * (α : ℝ))) * ‖xPlus - barX‖ ^ 2) +
        ((σ₁ / 2) * ((aBar P / (muStar MA ^ 2 * (b : ℝ))) * ε ^ 2) +
          (σ₂ / 2) * ((α : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2 *
            (aBar P / (muStar MA ^ 2 * (b : ℝ))) * ε ^ 2)) =
      nu1 * ‖barX - x‖ ^ 2 + nu2 * ‖xPlus - x‖ ^ 2 + nu3 * ‖barX - xPlus‖ ^ 2 + nu4 * ε ^ 2 := by
    rw [hnorm_rev]; simp only [nu1, nu2, nu3, nu4, one_div]; ring
  linarith

private lemma weaklyConvexOneStepYoung_zero_var_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {α : ℝ≥0} (hα : 0 < α) {ε : ℝ} (hb : 0 < b) (κ : Fin b → Fin N)
    {x xTilde xPlus : EuclideanSpace ℝ (Fin n)}
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hstep : IsInexactSNSSPStep P MA.gamma α ε (muStar MA) κ x xTilde xPlus ξ)
    (hx_dom : P.phi x ≠ ⊤) (hvar0 : gradFFull P x - vrGrad P κ x xTilde = 0)
    {σ₁ σ₂ σ₃ σ₄ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσ₃ : 0 < σ₃) (hσ₄ : 0 < σ₄) :
    let barX := detProxUpdate P MA α x
    let nu1 := L + mBar P MA * σ₃ / 2 - 1 / (2 * (α : ℝ))
    let nu2 := (1 / 2 : ℝ) * (L + lBar P MA * σ₄ - 1 / (α : ℝ))
    let nu3 := (1 / 2 : ℝ) *
      (1 / σ₁ + 1 / σ₂ + mBar P MA / σ₃ + lBar P MA / σ₄ - 1 / (α : ℝ))
    let nu4 := (1 / 2 : ℝ) * (σ₁ + σ₂ * (α : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2) *
      (aBar P / (muStar MA ^ 2 * (b : ℝ)))
    psiObjReal P xPlus - psiObjReal P x ≤
      nu1 * ‖barX - x‖ ^ 2 + nu2 * ‖xPlus - x‖ ^ 2 + nu3 * ‖barX - xPlus‖ ^ 2 + nu4 * ε ^ 2 := by
  intro barX nu1 nu2 nu3 nu4
  have hlim : Tendsto (fun k : ℕ ↦
      nu1 * ‖barX - x‖ ^ 2 + nu2 * ‖xPlus - x‖ ^ 2 +
        (nu3 + (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1))) * ‖barX - xPlus‖ ^ 2 + nu4 * ε ^ 2)
      atTop (𝓝 (nu1 * ‖barX - x‖ ^ 2 + nu2 * ‖xPlus - x‖ ^ 2 +
        nu3 * ‖barX - xPlus‖ ^ 2 + nu4 * ε ^ 2)) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hadd : Tendsto (fun k : ℕ ↦ nu3 + (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 nu3) := by
      simpa using tendsto_const_nhds.add hinv
    exact (tendsto_const_nhds.add (hadd.mul tendsto_const_nhds)).add tendsto_const_nhds
  refine ge_of_tendsto' hlim fun k ↦ ?_
  have h1 := weaklyConvexOneStepYoung_le MA hL hα hb κ hstep hx_dom hσ₁ hσ₂ hσ₃ hσ₄
    (by positivity : (0 : ℝ) < (k : ℝ) + 1)
  dsimp only at h1; rw [hvar0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h1
  refine h1.trans_eq ?_; simp only [nu3]; ring

end DeterministicOneStep

/-! ### Epoch Variance Sum, Step-Size Thresholds, and Expected Epoch Descent -/

section EpochDescent

private lemma two_mul_sum_range_nat_cast (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add]; push_cast; linarith

/-- Epoch anchor deviation sum bound (`eq:vr-sumsum`, `spp_article.tex:1223-1236`), valid for all
`m : ℕ` (including `m = 1`, where both sides vanish). -/
theorem sum_sq_norm_sub_anchor_le {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (m : ℕ) :
    ∑ k ∈ Finset.range m, ‖x k - x 0‖ ^ 2 ≤
      ((m : ℝ) * ((m : ℝ) - 1) / 2) * ∑ i ∈ Finset.range (m - 1), ‖x (i + 1) - x i‖ ^ 2 := by
  have hterm : ∀ k ∈ Finset.range m,
      ‖x k - x 0‖ ^ 2 ≤ (k : ℝ) * ∑ i ∈ Finset.range (m - 1), ‖x (i + 1) - x i‖ ^ 2 := by
    intro k hk
    have htri : ‖x k - x 0‖ ≤ ∑ i ∈ Finset.range k, ‖x (i + 1) - x i‖ := by
      rw [← Finset.sum_range_sub x k]; exact norm_sum_le _ _
    have hcs : (∑ i ∈ Finset.range k, (1 : ℝ) * ‖x (i + 1) - x i‖) ^ 2 ≤
        (∑ _i ∈ Finset.range k, (1 : ℝ) ^ 2) * ∑ i ∈ Finset.range k, ‖x (i + 1) - x i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x (i + 1) - x i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    have hsub : ∑ i ∈ Finset.range k, ‖x (i + 1) - x i‖ ^ 2 ≤
        ∑ i ∈ Finset.range (m - 1), ‖x (i + 1) - x i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
        (fun _ _ _ ↦ sq_nonneg _)
    calc ‖x k - x 0‖ ^ 2 ≤ (∑ i ∈ Finset.range k, ‖x (i + 1) - x i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (k : ℝ) * ∑ i ∈ Finset.range k, ‖x (i + 1) - x i‖ ^ 2 := hcs
      _ ≤ (k : ℝ) * ∑ i ∈ Finset.range (m - 1), ‖x (i + 1) - x i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg k)
  calc ∑ k ∈ Finset.range m, ‖x k - x 0‖ ^ 2
      ≤ ∑ k ∈ Finset.range m, (k : ℝ) * ∑ i ∈ Finset.range (m - 1), ‖x (i + 1) - x i‖ ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range m, (k : ℝ)) * ∑ i ∈ Finset.range (m - 1), ‖x (i + 1) - x i‖ ^ 2 := by
        rw [← Finset.sum_mul]
    _ = ((m : ℝ) * ((m : ℝ) - 1) / 2) * ∑ i ∈ Finset.range (m - 1), ‖x (i + 1) - x i‖ ^ 2 := by
        congr 1; linarith [two_mul_sum_range_nat_cast m]

/-- Inverse step-size threshold `1 / α̂` for the weakly convex case (`thm:general_case`,
`spp_article.tex:564, 1256`). -/
def weaklyConvexHatAlphaInv (L lBar mBar : ℝ) (innerLen b : ℕ) (ηBar : ℝ) : ℝ :=
  ηBar⁻¹ *
    max (2 * L + mBar) ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar + max L mBar)

/-- Unfolded definition of `weaklyConvexHatAlphaInv`. -/
theorem weaklyConvexHatAlphaInv_def (L lBar mBar : ℝ) (innerLen b : ℕ) (ηBar : ℝ) :
    weaklyConvexHatAlphaInv L lBar mBar innerLen b ηBar =
      ηBar⁻¹ * max (2 * L + mBar)
        ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar + max L mBar) := by rfl

@[simp, grind =]
theorem weaklyConvexHatAlphaInv_apply (L lBar mBar : ℝ) (innerLen b : ℕ) (ηBar : ℝ) :
    weaklyConvexHatAlphaInv L lBar mBar innerLen b ηBar =
      ηBar⁻¹ * max (2 * L + mBar)
        ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar + max L mBar) := by rfl

/-- Step-size threshold `α̂` for the weakly convex case (`thm:general_case`,
`spp_article.tex:564, 1256`). -/
def weaklyConvexHatAlpha (L lBar mBar : ℝ) (innerLen b : ℕ) (ηBar : ℝ) : ℝ :=
  (weaklyConvexHatAlphaInv L lBar mBar innerLen b ηBar)⁻¹

/-- Unfolded definition of `weaklyConvexHatAlpha`. -/
theorem weaklyConvexHatAlpha_def (L lBar mBar : ℝ) (innerLen b : ℕ) (ηBar : ℝ) :
    weaklyConvexHatAlpha L lBar mBar innerLen b ηBar =
      (weaklyConvexHatAlphaInv L lBar mBar innerLen b ηBar)⁻¹ := by rfl

@[simp, grind =]
theorem weaklyConvexHatAlpha_apply (L lBar mBar : ℝ) (innerLen b : ℕ) (ηBar : ℝ) :
    weaklyConvexHatAlpha L lBar mBar innerLen b ηBar =
      (weaklyConvexHatAlphaInv L lBar mBar innerLen b ηBar)⁻¹ := by rfl

/-- Equivalence between `α ≤ weaklyConvexHatAlpha ...` and the division-free step-size bound
`α * max (2 * L + mBar) ((1 + m / √(2b)) * lBar + max L mBar) ≤ ηBar` when `0 < ηBar` and the
maximum is strictly positive. -/
theorem le_weaklyConvexHatAlpha_iff {α L lBar mBar ηBar : ℝ} {innerLen b : ℕ}
    (hη : 0 < ηBar)
    (hmax : 0 < max (2 * L + mBar)
      ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar + max L mBar)) :
    α ≤ weaklyConvexHatAlpha L lBar mBar innerLen b ηBar ↔
      α * max (2 * L + mBar)
        ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar + max L mBar) ≤ ηBar := by
  set M := max (2 * L + mBar)
    ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar + max L mBar)
  rw [weaklyConvexHatAlpha_apply, weaklyConvexHatAlphaInv_apply]
  change α ≤ (ηBar⁻¹ * M)⁻¹ ↔ α * M ≤ ηBar
  have hinv_eq : (ηBar⁻¹ * M)⁻¹ = ηBar / M := by field_simp [hη.ne', hmax.ne']
  rw [hinv_eq, le_div_iff₀ hmax]

/-- Subproblem error multiplier `ν̄` (`spp_article.tex:1259`), matching
`(1 / 2) * (m / (1 - η̄) + √(2b) * (1 + M̄ / L̄)) * (Ā / (μ_*^2 b))` whenever `0 < L̄` and
extending to `2 m / (1 - η̄) * (Ā / (μ_*^2 b))` when `L̄ = 0`. -/
def weaklyConvexNuBar {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (innerLen b : ℕ) (ηBar : ℝ) : ℝ :=
  if 0 < lBar P MA then
    (1 / 2 : ℝ) * ((innerLen : ℝ) / (1 - ηBar) +
      Real.sqrt (2 * (b : ℝ)) * (1 + mBar P MA / lBar P MA)) *
      (aBar P / (muStar MA ^ 2 * (b : ℝ)))
  else
    (2 * (innerLen : ℝ) / (1 - ηBar)) * (aBar P / (muStar MA ^ 2 * (b : ℝ)))

/-- Unfolded definition of `weaklyConvexNuBar`. -/
theorem weaklyConvexNuBar_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (innerLen b : ℕ) (ηBar : ℝ) :
    weaklyConvexNuBar P MA innerLen b ηBar =
      if 0 < lBar P MA then
        (1 / 2 : ℝ) * ((innerLen : ℝ) / (1 - ηBar) +
          Real.sqrt (2 * (b : ℝ)) * (1 + mBar P MA / lBar P MA)) *
          (aBar P / (muStar MA ^ 2 * (b : ℝ)))
      else
        (2 * (innerLen : ℝ) / (1 - ηBar)) * (aBar P / (muStar MA ^ 2 * (b : ℝ))) := by rfl

/-- Exact formula for `weaklyConvexNuBar` when `0 < lBar P MA` (`spp_article.tex:1259`). -/
@[simp, grind =]
theorem weaklyConvexNuBar_eq_of_lBar_pos {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (innerLen b : ℕ) (ηBar : ℝ) (hl : 0 < lBar P MA) :
    weaklyConvexNuBar P MA innerLen b ηBar =
      (1 / 2 : ℝ) * ((innerLen : ℝ) / (1 - ηBar) +
        Real.sqrt (2 * (b : ℝ)) * (1 + mBar P MA / lBar P MA)) *
        (aBar P / (muStar MA ^ 2 * (b : ℝ))) := by
  rw [weaklyConvexNuBar_def, ite_eq_left_iff.mpr fun h ↦ absurd hl h]

/-- Nonnegativity of `weaklyConvexNuBar` for `ηBar < 1`. -/
theorem weaklyConvexNuBar_nonneg {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (innerLen b : ℕ) {ηBar : ℝ} (hη : ηBar < 1) :
    0 ≤ weaklyConvexNuBar P MA innerLen b ηBar := by
  have h1η : 0 < 1 - ηBar := sub_pos.mpr hη
  have ha : 0 ≤ aBar P := aBar_nonneg P
  have hm : 0 ≤ mBar P MA := mBar_nonneg MA
  have hl : 0 ≤ lBar P MA := lBar_nonneg MA
  rw [weaklyConvexNuBar_def]; split_ifs <;> positivity

/-- Composition of a `MemLp 2` random variable with a `LipschitzWith` map remains `MemLp 2`. -/
theorem memLp_lipschitzWith_comp {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) {X : Ω → E} (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ f (X ω)) 2 μ := by
  have haes : AEStronglyMeasurable (fun ω ↦ f (X ω)) μ :=
    hf.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hdom : MemLp (fun ω ↦ ‖f 0‖ + (K : ℝ) * ‖X ω‖) 2 μ :=
    (memLp_const _).add (hX.norm.const_mul _)
  refine hdom.of_le_mul (c := 1) haes (.of_forall fun ω ↦ ?_)
  rw [one_mul]
  have hd := hf.dist_le_mul (X ω) 0; rw [dist_eq_norm, dist_eq_norm, sub_zero] at hd
  have htri : ‖f (X ω)‖ ≤ ‖f 0‖ + ‖f (X ω) - f 0‖ := by
    have h := norm_add_le (f 0) (f (X ω) - f 0); rw [add_sub_cancel] at h; exact h
  exact htri.trans ((add_le_add_right hd _).trans (Real.le_norm_self _))

/-- Squared norm difference of two `MemLp 2` random variables is integrable. -/
theorem integrable_norm_sub_sq_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] {X Y : Ω → E} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) μ :=
  (hX.sub hY).integrable_norm_pow (by norm_num)

private lemma expected_oneStep_branch {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {L : ℝ}
    (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {innerLen : ℕ} (innerLen_pos : 0 < innerLen)
    {α : ℕ → ℕ → ℝ≥0} (α_pos : ∀ s k, 0 < α s k)
    (hb_pos : 0 < b) (hb_le : b ≤ N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le .optionI μ ℱ)
    (ε : ℕ → ℕ → ℝ) (htol : ∀ s k ω, run.tol s k ω = ε s k)
    {ηBar : ℝ} (hη : ηBar ∈ Set.Ioo (0 : ℝ) 1)
    (hstep_sz : ∀ s k, (α s k : ℝ) *
      max (2 * L + mBar P MA)
        ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA)) ≤ ηBar)
    (s k : ℕ) (hk : k < innerLen) :
    let σ₅ : ℝ := if 2 ≤ innerLen ∧ 0 < lBar P MA then
      Real.sqrt (2 * (b : ℝ)) / (lBar P MA * ((innerLen : ℝ) - 1)) else 1
    let nu2 : ℝ := (1 / 2 : ℝ) * (L + lBar P MA - 1 / (α s k : ℝ))
    ∫ ω, psiObjReal P (run.xInner s (k + 1) ω) ∂μ -
        ∫ ω, psiObjReal P (run.xInner s k ω) ∂μ ≤
      (σ₅ / 2) * (lBar P MA ^ 2 / (b : ℝ)) *
        ∫ ω, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂μ -
        ((1 - ηBar) / 2) * ((α s k : ℝ)⁻¹ *
          ∫ ω, ‖detProxUpdate P MA (α s k) (run.xInner s k ω) - run.xInner s k ω‖ ^ 2 ∂μ) +
        nu2 * ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ +
        weaklyConvexNuBar P MA innerLen b ηBar * (α s k : ℝ) * (ε s k) ^ 2 := by
  intro σ₅ nu2
  have hα' : (0 : ℝ) < α s k := NNReal.coe_pos.mpr (α_pos s k)
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hsq2b : 0 < Real.sqrt (2 * (b : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hm_pos : (0 : ℝ) < innerLen := Nat.cast_pos.mpr innerLen_pos
  have hm_ge1 : (1 : ℝ) ≤ innerLen := by exact_mod_cast innerLen_pos
  have h1η : 0 < 1 - ηBar := sub_pos.mpr hη.2
  have hbranch1 : (α s k : ℝ) * (2 * L + mBar P MA) ≤ ηBar :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hα'.le).trans (hstep_sz s k)
  have hbranch2 : (α s k : ℝ) *
      ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA)) ≤ ηBar :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hα'.le).trans (hstep_sz s k)
  obtain ⟨hxInner_lp, hxTilde_lp, hxInner_int, _⟩ := run.memLp_of_detTol ε htol
  have hnu1_le : L + mBar P MA * 1 / 2 - 1 / (2 * (α s k : ℝ)) ≤
      -((1 - ηBar) / 2) * (α s k : ℝ)⁻¹ := by
    have hA : L + mBar P MA * 1 / 2 - 1 / (2 * (α s k : ℝ)) =
        ((α s k : ℝ) * (2 * L + mBar P MA) - 1) / (2 * (α s k : ℝ)) := by field_simp [hα'.ne']
    have hB : ((α s k : ℝ) * (2 * L + mBar P MA) - 1) / (2 * (α s k : ℝ)) ≤
        (ηBar - 1) / (2 * (α s k : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine hA.trans_le (hB.trans_eq ?_); field_simp [hα'.ne']; ring
  let barX : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ detProxUpdate P MA (α s k) (run.xInner s k ω)
  have hbar_lp := memLp_lipschitzWith_comp (lipschitzWith_detProxUpdate P MA (α_pos s k))
    (hxInner_lp s k hk.le)
  have hint_bar := integrable_norm_sub_sq_of_memLp hbar_lp (hxInner_lp s k hk.le)
  have hint_step := integrable_norm_sub_sq_of_memLp
    (hxInner_lp s (k + 1) (Nat.succ_le_of_lt hk)) (hxInner_lp s k hk.le)
  have hint_anc := integrable_norm_sub_sq_of_memLp (hxInner_lp s k hk.le) (hxTilde_lp s)
  have hint_var : Integrable (fun ω ↦
      ‖gradFFull P (run.xInner s k ω) -
        vrGrad P (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω)‖ ^ 2) μ := by
    simpa only [norm_sub_rev] using
      integrable_norm_vrGrad_sub_sq_of_memLp MA (hxInner_lp s k hk.le) (hxTilde_lp s)
        ((run.S_meas s k).mono (ℱ.le _) le_rfl)
  have hσ₅ : 0 < σ₅ := by
    dsimp only [σ₅]; split_ifs with h
    · have : (2 : ℝ) ≤ innerLen := by exact_mod_cast h.1
      exact div_pos hsq2b (mul_pos h.2 (by linarith))
    · exact zero_lt_one
  have hpt : ∀ ω, psiObjReal P (run.xInner s (k + 1) ω) - psiObjReal P (run.xInner s k ω) ≤
      (σ₅ / 2) * ‖gradFFull P (run.xInner s k ω) -
        vrGrad P (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω)‖ ^ 2 -
        ((1 - ηBar) / 2) * ((α s k : ℝ)⁻¹ * ‖barX ω - run.xInner s k ω‖ ^ 2) +
        nu2 * ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 +
        weaklyConvexNuBar P MA innerLen b ηBar * (α s k : ℝ) * (ε s k) ^ 2 := by
    by_cases hl_pos : 0 < lBar P MA
    · let σ₁ : ℝ := (innerLen : ℝ) * (α s k : ℝ) / (1 - ηBar)
      let σ₂ : ℝ := Real.sqrt (2 * (b : ℝ)) / (lBar P MA * ηBar)
      have hσ₁ : 0 < σ₁ := by positivity
      have hσ₂ : 0 < σ₂ := div_pos hsq2b (mul_pos hl_pos hη.1)
      have h1s1 : 1 / σ₁ ≤ (1 - ηBar) / (α s k : ℝ) := by
        have heq : 1 / σ₁ = ((1 - ηBar) / (α s k : ℝ)) / (innerLen : ℝ) := by
          simp only [σ₁]; field_simp [hα'.ne', hm_pos.ne', h1η.ne']
        exact heq.le.trans (div_le_self (by positivity) hm_ge1)
      have h1s2 : 1 / σ₂ ≤ lBar P MA / Real.sqrt (2 * (b : ℝ)) := by
        have heq : 1 / σ₂ = lBar P MA * ηBar / Real.sqrt (2 * (b : ℝ)) := by
          simp only [σ₂]; field_simp [hsq2b.ne', hl_pos.ne', hη.1.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hl_pos.le hη.2.le) hsq2b.le
      have hnu4_le : (1 / 2 : ℝ) * (σ₁ + σ₂ * (α s k : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2) *
          (aBar P / (muStar MA ^ 2 * (b : ℝ))) ≤
          weaklyConvexNuBar P MA innerLen b ηBar * (α s k : ℝ) := by
        rw [weaklyConvexNuBar_eq_of_lBar_pos P MA innerLen b ηBar hl_pos]
        have hlm_le : (α s k : ℝ) * (lBar P MA + mBar P MA) ≤ ηBar := by
          have h1 : lBar P MA + mBar P MA ≤
              (1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA) := by
            have : 0 ≤ (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ)) * lBar P MA := by positivity
            linarith [le_max_right L (mBar P MA)]
          exact (mul_le_mul_of_nonneg_left h1 hα'.le).trans hbranch2
        have hs2_eq : σ₂ * (α s k : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2 =
            Real.sqrt (2 * (b : ℝ)) * (1 + mBar P MA / lBar P MA) *
              ((α s k : ℝ) * (lBar P MA + mBar P MA) / ηBar) * (α s k : ℝ) := by
          simp only [σ₂]; field_simp [hl_pos.ne', hη.1.ne']
        have hs2_le : σ₂ * (α s k : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2 ≤
            Real.sqrt (2 * (b : ℝ)) * (1 + mBar P MA / lBar P MA) * (α s k : ℝ) := by
          rw [hs2_eq]
          have hcoef_nn : 0 ≤ Real.sqrt (2 * (b : ℝ)) * (1 + mBar P MA / lBar P MA) := by
            positivity [mBar_nonneg MA]
          calc _ ≤ Real.sqrt (2 * (b : ℝ)) * (1 + mBar P MA / lBar P MA) * 1 * (α s k : ℝ) := by
                gcongr; exact (div_le_one hη.1).mpr hlm_le
            _ = _ := by ring
        have ha_nn : 0 ≤ aBar P / (muStar MA ^ 2 * (b : ℝ)) := by positivity [aBar_nonneg P]
        calc (1 / 2 : ℝ) * (σ₁ + σ₂ * (α s k : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2) *
                (aBar P / (muStar MA ^ 2 * (b : ℝ)))
            ≤ (1 / 2 : ℝ) * (((innerLen : ℝ) / (1 - ηBar)) * (α s k : ℝ) +
                Real.sqrt (2 * (b : ℝ)) * (1 + mBar P MA / lBar P MA) * (α s k : ℝ)) *
                (aBar P / (muStar MA ^ 2 * (b : ℝ))) := by
              gcongr; simp only [σ₁]; ring_nf; exact le_rfl
          _ = _ := by ring
      by_cases hm2 : 2 ≤ innerLen
      · have hnu3_le : (1 / 2 : ℝ) *
            (1 / σ₁ + 1 / σ₂ + mBar P MA / 1 + lBar P MA / 1 + 1 / σ₅ - 1 / (α s k : ℝ)) ≤ 0 := by
          have h1s5 : 1 / σ₅ ≤ lBar P MA * ((innerLen : ℝ) - 1) / Real.sqrt (2 * (b : ℝ)) := by
            have hcond : 2 ≤ innerLen ∧ 0 < lBar P MA := ⟨hm2, hl_pos⟩
            have hσ₅_eq : σ₅ = Real.sqrt (2 * (b : ℝ)) / (lBar P MA * ((innerLen : ℝ) - 1)) := by
              dsimp only [σ₅]; exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
            rw [hσ₅_eq, one_div_div]
          have hrest : 1 / σ₂ + mBar P MA / 1 + lBar P MA / 1 + 1 / σ₅ ≤
              (1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA) := by
            have hm_le : mBar P MA ≤ max L (mBar P MA) := le_max_right _ _
            have halg : lBar P MA / Real.sqrt (2 * (b : ℝ)) + mBar P MA + lBar P MA +
                lBar P MA * ((innerLen : ℝ) - 1) / Real.sqrt (2 * (b : ℝ)) =
                (1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + mBar P MA := by
              field_simp [hsq2b.ne']; ring
            linarith [show mBar P MA / 1 = mBar P MA by ring,
              show lBar P MA / 1 = lBar P MA by ring]
          have hrest_alpha : 1 / σ₂ + mBar P MA / 1 + lBar P MA / 1 + 1 / σ₅ ≤
              ηBar / (α s k : ℝ) := by
            rw [le_div_iff₀ hα', mul_comm]
            exact (mul_le_mul_of_nonneg_left hrest hα'.le).trans hbranch2
          have htot : (1 - ηBar) / (α s k : ℝ) + ηBar / (α s k : ℝ) - 1 / (α s k : ℝ) = 0 := by
            field_simp [hα'.ne']; ring
          linarith
        intro ω
        have hstep_ω := run.step_spec s k ω hk; rw [htol s k ω] at hstep_ω
        have hy := weaklyConvexOneStepYoung_le MA hL (α_pos s k) hb_pos (run.S s k ω)
          hstep_ω (run.phi_xInner_ne_top s k ω hk.le) hσ₁ hσ₂ zero_lt_one zero_lt_one hσ₅
        dsimp only at hy
        have hbar_term := mul_le_mul_of_nonneg_right hnu1_le (sq_nonneg ‖barX ω - run.xInner s k ω‖)
        have hnu3_term := mul_nonpos_of_nonpos_of_nonneg hnu3_le
          (sq_nonneg ‖barX ω - run.xInner s (k + 1) ω‖)
        have hnu4_term := mul_le_mul_of_nonneg_right hnu4_le (sq_nonneg (ε s k))
        rw [show (1 / 2 : ℝ) * (L + lBar P MA * 1 - 1 / (α s k : ℝ)) = nu2 by
          simp only [nu2]; ring] at hy
        linarith [show -((1 - ηBar) / 2) * (α s k : ℝ)⁻¹ * ‖barX ω - run.xInner s k ω‖ ^ 2 =
          -((1 - ηBar) / 2) * ((α s k : ℝ)⁻¹ * ‖barX ω - run.xInner s k ω‖ ^ 2) by ring]
      · have hm_eq1 : innerLen = 1 := by omega
        have hk0 : k = 0 := by omega
        have hnu3_le : (1 / 2 : ℝ) *
            (1 / σ₁ + 1 / σ₂ + mBar P MA / 1 + lBar P MA / 1 - 1 / (α s k : ℝ)) ≤ 0 := by
          have hrest : 1 / σ₂ + mBar P MA / 1 + lBar P MA / 1 ≤
              (1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA) := by
            have hm_le : mBar P MA ≤ max L (mBar P MA) := le_max_right _ _
            have halg : lBar P MA / Real.sqrt (2 * (b : ℝ)) + mBar P MA + lBar P MA =
                (1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + mBar P MA := by
              rw [hm_eq1, Nat.cast_one]; ring
            linarith [show mBar P MA / 1 = mBar P MA by ring,
              show lBar P MA / 1 = lBar P MA by ring]
          have hrest_alpha : 1 / σ₂ + mBar P MA / 1 + lBar P MA / 1 ≤ ηBar / (α s k : ℝ) := by
            rw [le_div_iff₀ hα', mul_comm]
            exact (mul_le_mul_of_nonneg_left hrest hα'.le).trans hbranch2
          have htot : (1 - ηBar) / (α s k : ℝ) + ηBar / (α s k : ℝ) - 1 / (α s k : ℝ) = 0 := by
            field_simp [hα'.ne']; ring
          linarith
        intro ω
        have hvar0 : gradFFull P (run.xInner s k ω) -
            vrGrad P (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω) = 0 := by
          rw [hk0, run.xInner_zero s ω, vrGrad_apply, sub_self, zero_add, sub_self]
        have hstep_ω := run.step_spec s k ω hk; rw [htol s k ω] at hstep_ω
        have hy := weaklyConvexOneStepYoung_zero_var_le MA hL (α_pos s k) hb_pos (run.S s k ω)
          hstep_ω (run.phi_xInner_ne_top s k ω hk.le) hvar0 hσ₁ hσ₂ zero_lt_one zero_lt_one
        dsimp only at hy
        have hbar_term := mul_le_mul_of_nonneg_right hnu1_le (sq_nonneg ‖barX ω - run.xInner s k ω‖)
        have hnu3_term := mul_nonpos_of_nonpos_of_nonneg hnu3_le
          (sq_nonneg ‖barX ω - run.xInner s (k + 1) ω‖)
        have hnu4_term := mul_le_mul_of_nonneg_right hnu4_le (sq_nonneg (ε s k))
        have hvar_nn : 0 ≤ (σ₅ / 2) * ‖gradFFull P (run.xInner s k ω) -
            vrGrad P (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω)‖ ^ 2 := by positivity
        rw [show (1 / 2 : ℝ) * (L + lBar P MA * 1 - 1 / (α s k : ℝ)) = nu2 by
          simp only [nu2]; ring] at hy
        linarith [show -((1 - ηBar) / 2) * (α s k : ℝ)⁻¹ * ‖barX ω - run.xInner s k ω‖ ^ 2 =
          -((1 - ηBar) / 2) * ((α s k : ℝ)⁻¹ * ‖barX ω - run.xInner s k ω‖ ^ 2) by ring]
    · have hl_eq : lBar P MA = 0 := le_antisymm (not_lt.mp hl_pos) (lBar_nonneg MA)
      have hbranch2_m : (α s k : ℝ) * mBar P MA ≤ ηBar := by
        have h1 : mBar P MA ≤
            (1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA) := by
          rw [hl_eq]; simp
        exact (mul_le_mul_of_nonneg_left (h1.trans (le_max_right _ _)) hα'.le).trans (hstep_sz s k)
      let σ₁ : ℝ := 2 * (innerLen : ℝ) * (α s k : ℝ) / (1 - ηBar)
      have hσ₁ : 0 < σ₁ := by positivity
      have hnu3_le : (1 / 2 : ℝ) *
          (1 / σ₁ + 1 / σ₁ + mBar P MA / 1 + lBar P MA / 1 - 1 / (α s k : ℝ)) ≤ 0 := by
        have h1s1 : 1 / σ₁ + 1 / σ₁ ≤ (1 - ηBar) / (α s k : ℝ) := by
          have heq : 1 / σ₁ + 1 / σ₁ = ((1 - ηBar) / (α s k : ℝ)) / (innerLen : ℝ) := by
            simp only [σ₁]; field_simp [hα'.ne', hm_pos.ne', h1η.ne']; norm_num
          exact heq.le.trans (div_le_self (by positivity) hm_ge1)
        have hm_le : mBar P MA / 1 + lBar P MA / 1 ≤ ηBar / (α s k : ℝ) := by
          rw [hl_eq, le_div_iff₀ hα', mul_comm]; simpa using hbranch2_m
        have htot : (1 - ηBar) / (α s k : ℝ) + ηBar / (α s k : ℝ) - 1 / (α s k : ℝ) = 0 := by
          field_simp [hα'.ne']; ring
        linarith
      have hnu4_le : (1 / 2 : ℝ) * (σ₁ + σ₁ * (α s k : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2) *
          (aBar P / (muStar MA ^ 2 * (b : ℝ))) ≤
          weaklyConvexNuBar P MA innerLen b ηBar * (α s k : ℝ) := by
        have hsq_le : (α s k : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2 ≤ 1 := by
          rw [hl_eq, zero_add, ← mul_pow]
          have h1 : (α s k : ℝ) * mBar P MA ≤ 1 := hbranch2_m.trans hη.2.le
          nlinarith [mul_nonneg hα'.le (mBar_nonneg MA)]
        have ha_nn : 0 ≤ aBar P / (muStar MA ^ 2 * (b : ℝ)) := by positivity [aBar_nonneg P]
        calc (1 / 2 : ℝ) * (σ₁ + σ₁ * (α s k : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2) *
                (aBar P / (muStar MA ^ 2 * (b : ℝ)))
            = (1 / 2 : ℝ) * (σ₁ + σ₁ * ((α s k : ℝ) ^ 2 * (lBar P MA + mBar P MA) ^ 2)) *
                (aBar P / (muStar MA ^ 2 * (b : ℝ))) := by ring
          _ ≤ (1 / 2 : ℝ) * (σ₁ + σ₁ * 1) * (aBar P / (muStar MA ^ 2 * (b : ℝ))) := by gcongr
          _ = weaklyConvexNuBar P MA innerLen b ηBar * (α s k : ℝ) := by
                rw [weaklyConvexNuBar_def, ite_eq_right_iff.mpr fun h ↦ absurd h hl_pos]
                simp only [σ₁]; ring
      intro ω
      have hvar0 : gradFFull P (run.xInner s k ω) -
          vrGrad P (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω) = 0 := by
        rw [← norm_le_zero_iff]
        have hfull := (hasLipschitzGrad_fFull MA).2.lipschitz (run.xInner s k ω) (run.xTilde s ω)
        have hsamp := (hasLipschitzGrad_sampledF MA hb_pos (run.S s k ω)).lipschitz
          (run.xInner s k ω) (run.xTilde s ω)
        rw [hl_eq, zero_mul] at hfull hsamp
        have heq : gradFFull P (run.xInner s k ω) -
            vrGrad P (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω) =
            (gradFFull P (run.xInner s k ω) - gradFFull P (run.xTilde s ω)) -
              (sampledGradF P (run.S s k ω) (run.xInner s k ω) -
                sampledGradF P (run.S s k ω) (run.xTilde s ω)) := by
          rw [vrGrad_apply]; abel
        rw [heq]; linarith [norm_sub_le (gradFFull P (run.xInner s k ω) -
          gradFFull P (run.xTilde s ω))
          (sampledGradF P (run.S s k ω) (run.xInner s k ω) -
            sampledGradF P (run.S s k ω) (run.xTilde s ω))]
      have hstep_ω := run.step_spec s k ω hk; rw [htol s k ω] at hstep_ω
      have hy := weaklyConvexOneStepYoung_zero_var_le MA hL (α_pos s k) hb_pos (run.S s k ω)
        hstep_ω (run.phi_xInner_ne_top s k ω hk.le) hvar0 hσ₁ hσ₁ zero_lt_one zero_lt_one
      dsimp only at hy
      have hbar_term := mul_le_mul_of_nonneg_right hnu1_le (sq_nonneg ‖barX ω - run.xInner s k ω‖)
      have hnu3_term := mul_nonpos_of_nonpos_of_nonneg hnu3_le
        (sq_nonneg ‖barX ω - run.xInner s (k + 1) ω‖)
      have hnu4_term := mul_le_mul_of_nonneg_right hnu4_le (sq_nonneg (ε s k))
      have hvar_nn : 0 ≤ (σ₅ / 2) * ‖gradFFull P (run.xInner s k ω) -
          vrGrad P (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω)‖ ^ 2 := by positivity
      rw [show (1 / 2 : ℝ) * (L + lBar P MA * 1 - 1 / (α s k : ℝ)) = nu2 by simp only [nu2]; ring]
        at hy
      linarith [show -((1 - ηBar) / 2) * (α s k : ℝ)⁻¹ * ‖barX ω - run.xInner s k ω‖ ^ 2 =
        -((1 - ηBar) / 2) * ((α s k : ℝ)⁻¹ * ‖barX ω - run.xInner s k ω‖ ^ 2) by ring]
  have hint_sub := (hint_var.const_mul (σ₅ / 2)).sub
    ((hint_bar.const_mul (α s k : ℝ)⁻¹).const_mul ((1 - ηBar) / 2))
  have hint_rhs := (hint_sub.add (hint_step.const_mul nu2)).add
    (integrable_const (weaklyConvexNuBar P MA innerLen b ηBar * (α s k : ℝ) * (ε s k) ^ 2))
  have hint_le := integral_mono
    ((hxInner_int s (k + 1) (Nat.succ_le_of_lt hk)).sub (hxInner_int s k hk.le)) hint_rhs hpt
  have hadd1 := integral_add (hint_sub.add (hint_step.const_mul nu2))
    (integrable_const (weaklyConvexNuBar P MA innerLen b ηBar * (α s k : ℝ) * (ε s k) ^ 2))
  have hadd2 := integral_add hint_sub (hint_step.const_mul nu2)
  have hsub1 := integral_sub (hint_var.const_mul (σ₅ / 2))
    ((hint_bar.const_mul (α s k : ℝ)⁻¹).const_mul ((1 - ηBar) / 2))
  dsimp only [Pi.sub_apply, Pi.add_apply] at hint_le hadd1 hadd2 hsub1
  rw [integral_sub (hxInner_int s (k + 1) (Nat.succ_le_of_lt hk)) (hxInner_int s k hk.le),
    hadd1, hadd2, hsub1, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hint_le
  have hcond_var := condExp_norm_vrGrad_sub_sq_cor_c1_lipschitz MA hb_pos
    (ℱ.le (s * innerLen + k)) (run.xInner_meas s k hk.le)
    ((run.xTilde_meas s).mono (ℱ.mono (Nat.le_add_right _ _)) le_rfl)
    ((run.S_meas s k).mono (ℱ.le _) le_rfl) (run.S_indep s k)
    (Or.inl ⟨run.S_law s k, rfl⟩)
    (integrable_norm_vrGrad_sub_sq_of_memLp MA (hxInner_lp s k hk.le) (hxTilde_lp s)
      ((run.S_meas s k).mono (ℱ.le _) le_rfl))
  have hvar_int_le : ∫ ω, ‖gradFFull P (run.xInner s k ω) -
      vrGrad P (run.S s k ω) (run.xInner s k ω) (run.xTilde s ω)‖ ^ 2 ∂μ ≤
      (lBar P MA ^ 2 / (b : ℝ)) * ∫ ω, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂μ := by
    have h1 := integral_mono_ae integrable_condExp (hint_anc.const_mul _) hcond_var
    rw [integral_condExp (ℱ.le (s * innerLen + k)), integral_const_mul] at h1
    simpa only [norm_sub_rev (vrGrad _ _ _ _), mul_one] using h1
  have hvar_mul := mul_le_mul_of_nonneg_left hvar_int_le (by positivity : 0 ≤ σ₅ / 2)
  linarith

/-- Expected epoch objective descent (`eqn:for_complexity_cor`, `spp_article.tex:1278-1279`)
under Option I (`x̃^{s+1} = x^{s,m}`) and deterministic tolerances `tol s k ω = ε s k`. -/
theorem epoch_expected_descent {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) {L : ℝ} (hL : TauCeti.HasLipschitzGrad L (fFull P) (gradFFull P))
    {innerLen : ℕ} (innerLen_pos : 0 < innerLen)
    {α : ℕ → ℕ → ℝ≥0} (α_pos : ∀ s k, 0 < α s k)
    (hb_pos : 0 < b) (hb_le : b ≤ N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le .optionI μ ℱ)
    (ε : ℕ → ℕ → ℝ) (htol : ∀ s k ω, run.tol s k ω = ε s k)
    {ηBar : ℝ} (hη : ηBar ∈ Set.Ioo (0 : ℝ) 1)
    (hstep_sz : ∀ s k, (α s k : ℝ) *
      max (2 * L + mBar P MA)
        ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA)) ≤ ηBar)
    (s : ℕ) :
    let tau1 := ∑ k ∈ Finset.range innerLen, (α s k : ℝ)⁻¹ *
      ∫ ω, ‖detProxUpdate P MA (α s k) (run.xInner s k ω) - run.xInner s k ω‖ ^ 2 ∂μ
    let tau2 := ∑ k ∈ Finset.range innerLen, (α s k : ℝ)⁻¹ *
      ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ
    ∫ ω, psiObjReal P (run.xTilde (s + 1) ω) ∂μ - ∫ ω, psiObjReal P (run.xTilde s ω) ∂μ ≤
      -((1 - ηBar) / 2) * (tau1 + tau2) +
        weaklyConvexNuBar P MA innerLen b ηBar *
          ∑ k ∈ Finset.range innerLen, (α s k : ℝ) * (ε s k) ^ 2 := by
  intro tau1 tau2
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hsq2b : 0 < Real.sqrt (2 * (b : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hm_pos : (0 : ℝ) < innerLen := Nat.cast_pos.mpr innerLen_pos
  have h1η : 0 < 1 - ηBar := sub_pos.mpr hη.2
  have htele : ∫ ω, psiObjReal P (run.xTilde (s + 1) ω) ∂μ - ∫ ω, psiObjReal P (run.xTilde s ω) ∂μ =
      ∑ k ∈ Finset.range innerLen,
        (∫ ω, psiObjReal P (run.xInner s (k + 1) ω) ∂μ -
          ∫ ω, psiObjReal P (run.xInner s k ω) ∂μ) := by
    rw [Finset.sum_range_sub (fun k ↦ ∫ ω, psiObjReal P (run.xInner s k ω) ∂μ) innerLen]
    congr 1
    · exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [run.xTilde_succ s ω, snsppOuterOptionI_apply])
    · exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [run.xInner_zero s ω])
  rw [htele]
  obtain ⟨hxInner_lp, hxTilde_lp, _, _⟩ := run.memLp_of_detTol ε htol
  let σ₅ : ℝ := if 2 ≤ innerLen ∧ 0 < lBar P MA then
    Real.sqrt (2 * (b : ℝ)) / (lBar P MA * ((innerLen : ℝ) - 1)) else 1
  let nu2 : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (L + lBar P MA - 1 / (α s k : ℝ))
  have hsum_k := Finset.sum_le_sum fun k (hk : k ∈ Finset.range innerLen) ↦
    expected_oneStep_branch MA hL innerLen_pos α_pos hb_pos hb_le run ε htol hη
      hstep_sz s k (Finset.mem_range.mp hk)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_k
  have hanc_eq : ∑ k ∈ Finset.range innerLen, ∫ ω, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂μ =
      ∫ ω, ∑ k ∈ Finset.range innerLen, ‖run.xInner s k ω - run.xInner s 0 ω‖ ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun k hk ↦
      integrable_norm_sub_sq_of_memLp (hxInner_lp s k (Finset.mem_range.mp hk).le) (hxTilde_lp s)]
    exact integral_congr_ae (.of_forall fun ω ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [run.xInner_zero s ω])
  have hanc_le : ∑ k ∈ Finset.range innerLen, ∫ ω, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂μ ≤
      ((innerLen : ℝ) * ((innerLen : ℝ) - 1) / 2) *
        ∑ k ∈ Finset.range innerLen, ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ := by
    rw [hanc_eq]
    have hsub_range := integral_mono
      (integrable_finsetSum _ fun k hk ↦
        integrable_norm_sub_sq_of_memLp (hxInner_lp s k (Finset.mem_range.mp hk).le)
          (hxInner_lp s 0 (Nat.zero_le _)))
      ((integrable_finsetSum _ fun k hk ↦
        integrable_norm_sub_sq_of_memLp
          (hxInner_lp s (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
          (hxInner_lp s k (Finset.mem_range.mp hk).le)).const_mul
        ((innerLen : ℝ) * ((innerLen : ℝ) - 1) / 2))
      fun ω ↦ (sum_sq_norm_sub_anchor_le (fun k ↦ run.xInner s k ω) innerLen).trans
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
            (fun _ _ _ ↦ sq_nonneg _))
          (div_nonneg (mul_nonneg hm_pos.le
            (sub_nonneg.mpr (by exact_mod_cast innerLen_pos : (1 : ℝ) ≤ innerLen))) zero_le_two))
    rwa [integral_const_mul, integral_finsetSum _ fun k hk ↦
      integrable_norm_sub_sq_of_memLp
        (hxInner_lp s (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
        (hxInner_lp s k (Finset.mem_range.mp hk).le)] at hsub_range
  have hσ₅_nn : 0 ≤ σ₅ := by
    dsimp only [σ₅]; split_ifs with h
    · have : (2 : ℝ) ≤ innerLen := by exact_mod_cast h.1
      exact (div_pos hsq2b (mul_pos h.2 (by linarith))).le
    · exact zero_le_one
  have hvar_comb : (σ₅ / 2) * (lBar P MA ^ 2 / (b : ℝ)) *
      ∑ k ∈ Finset.range innerLen, ∫ ω, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂μ ≤
      ((lBar P MA * (innerLen : ℝ)) / (2 * Real.sqrt (2 * (b : ℝ)))) *
        ∑ k ∈ Finset.range innerLen, ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ := by
    have hmul1 := mul_le_mul_of_nonneg_left hanc_le
      (mul_nonneg (div_nonneg hσ₅_nn zero_le_two) (div_nonneg (sq_nonneg (lBar P MA)) hb'.le))
    have hsum_step_nn : 0 ≤ ∑ k ∈ Finset.range innerLen,
        ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hcoef_le : (σ₅ / 2) * (lBar P MA ^ 2 / (b : ℝ)) *
        ((innerLen : ℝ) * ((innerLen : ℝ) - 1) / 2) ≤
        (lBar P MA * (innerLen : ℝ)) / (2 * Real.sqrt (2 * (b : ℝ))) := by
      dsimp only [σ₅]; split_ifs with h
      · have : (2 : ℝ) ≤ innerLen := by exact_mod_cast h.1
        have hm1 : (0 : ℝ) < (innerLen : ℝ) - 1 := by linarith
        have hb_pos_eq : lBar P MA ^ 2 / (b : ℝ) =
            2 * lBar P MA ^ 2 / Real.sqrt (2 * (b : ℝ)) ^ 2 := by
          calc lBar P MA ^ 2 / (b : ℝ) = 2 * lBar P MA ^ 2 / (2 * (b : ℝ)) := by ring
            _ = 2 * lBar P MA ^ 2 / Real.sqrt (2 * (b : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]
        have heq : (Real.sqrt (2 * (b : ℝ)) / (lBar P MA * ((innerLen : ℝ) - 1)) / 2) *
            (lBar P MA ^ 2 / (b : ℝ)) * ((innerLen : ℝ) * ((innerLen : ℝ) - 1) / 2) =
            (lBar P MA * (innerLen : ℝ)) / (2 * Real.sqrt (2 * (b : ℝ))) := by
          rw [hb_pos_eq]; field_simp [h.2.ne', hm1.ne', hsq2b.ne']
        exact heq.le
      · push Not at h
        rcases le_or_gt innerLen 1 with hm1 | hm2
        · have hm_eq1 : innerLen = 1 := by omega
          subst hm_eq1; simp only [Nat.cast_one, sub_self, mul_zero, zero_div]
          positivity [lBar_nonneg MA]
        · have hl_eq : lBar P MA = 0 := le_antisymm (h hm2) (lBar_nonneg MA)
          rw [hl_eq]; simp
    calc (σ₅ / 2) * (lBar P MA ^ 2 / (b : ℝ)) *
          ∑ k ∈ Finset.range innerLen, ∫ ω, ‖run.xInner s k ω - run.xTilde s ω‖ ^ 2 ∂μ
        ≤ (σ₅ / 2) * (lBar P MA ^ 2 / (b : ℝ)) *
            (((innerLen : ℝ) * ((innerLen : ℝ) - 1) / 2) *
              ∑ k ∈ Finset.range innerLen,
                ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ) := hmul1
      _ = ((σ₅ / 2) * (lBar P MA ^ 2 / (b : ℝ)) *
            ((innerLen : ℝ) * ((innerLen : ℝ) - 1) / 2)) *
            ∑ k ∈ Finset.range innerLen,
              ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef_le hsum_step_nn
  have hnu2_le (k : ℕ) :
      (lBar P MA * (innerLen : ℝ)) / (2 * Real.sqrt (2 * (b : ℝ))) + nu2 k ≤
        -((1 - ηBar) / 2) * (α s k : ℝ)⁻¹ := by
    have hα' : (0 : ℝ) < α s k := NNReal.coe_pos.mpr (α_pos s k)
    have hbr : (α s k : ℝ) *
        ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + L) ≤ ηBar := by
      have h1 : (1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + L ≤
          (1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + max L (mBar P MA) := by
        linarith [le_max_left L (mBar P MA)]
      exact (mul_le_mul_of_nonneg_left (h1.trans (le_max_right _ _)) hα'.le).trans (hstep_sz s k)
    have h1 : (lBar P MA * (innerLen : ℝ)) / (2 * Real.sqrt (2 * (b : ℝ))) + nu2 k =
        ((α s k : ℝ) * ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + L) - 1) /
          (2 * (α s k : ℝ)) := by
      simp only [nu2]; field_simp [hα'.ne', hsq2b.ne']; ring
    have h2 : ((α s k : ℝ) * ((1 + (innerLen : ℝ) / Real.sqrt (2 * (b : ℝ))) * lBar P MA + L) - 1) /
        (2 * (α s k : ℝ)) ≤ (ηBar - 1) / (2 * (α s k : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine h1.trans_le (h2.trans_eq ?_); field_simp [hα'.ne']; ring
  have hstep_comb :
      ((lBar P MA * (innerLen : ℝ)) / (2 * Real.sqrt (2 * (b : ℝ)))) *
        ∑ k ∈ Finset.range innerLen, ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ +
        ∑ k ∈ Finset.range innerLen,
          nu2 k * ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ ≤
      -((1 - ηBar) / 2) * tau2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    dsimp only [tau2]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (hnu2_le k)
      (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖run.xInner s (k + 1) ω - run.xInner s k ω‖)
    linarith [show ((lBar P MA * (innerLen : ℝ)) / (2 * Real.sqrt (2 * (b : ℝ))) + nu2 k) *
      ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ =
      (lBar P MA * (innerLen : ℝ)) / (2 * Real.sqrt (2 * (b : ℝ))) *
        ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ +
      nu2 k * ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ by ring,
      show -((1 - ηBar) / 2) * (α s k : ℝ)⁻¹ *
        ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ =
        -((1 - ηBar) / 2) * ((α s k : ℝ)⁻¹ *
          ∫ ω, ‖run.xInner s (k + 1) ω - run.xInner s k ω‖ ^ 2 ∂μ) by ring]
  have heps_eq : ∑ k ∈ Finset.range innerLen,
      weaklyConvexNuBar P MA innerLen b ηBar * (α s k : ℝ) * (ε s k) ^ 2 =
      weaklyConvexNuBar P MA innerLen b ηBar *
        ∑ k ∈ Finset.range innerLen, (α s k : ℝ) * (ε s k) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  dsimp only [σ₅] at hvar_comb
  dsimp only [nu2] at hstep_comb
  dsimp only [tau1, tau2] at hstep_comb ⊢
  rw [Finset.sum_sub_distrib]
  linarith

end EpochDescent

end Papers.arxiv_2204_00406
