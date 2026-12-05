module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.Defs
public import Papers.arxiv_2211_17155.Considerations
public import Papers.arxiv_2211_17155.HilbertExamples
public import Papers.arxiv_2211_17155.EmpiricalChaining
public import PaperLib.Probability.GaussianTail.SudakovMinoration
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Metric Entropy Bounds in NPC and Hilbert Spaces

This module formalizes Propositions 3 and 4 from Section 4.3 of Ho Yun and Byeong U. Park,
*Exponential concentration for geometric-median-of-means in non-positive curvature spaces*
(`arXiv:2211.17155`), under standard Lean axioms:

- **Proposition 3**: On a `CAT(0)` metric space, the metric-ball
  entropy condition `(B1')` together with the variance inequality `(A2)` for $\eta = d^\alpha$
  ($\alpha \in (1, 2]$) implies weak VC-type empirical entropy `(B1)` with
  $A = A_1^{\alpha - 1}$ and $D = D_1 / (\alpha - 1)$ (`prop_npc_cover`), and in particular
  with $A = A_1$ and $D = D_1$ for $\eta = d^2$ (`prop_npc_cover_dist_sq`).
- **Repaired Proposition 4**: For $\eta = d^2$ on a separable real
  Hilbert space, constructive finite Sudakov minoration yields curvature entropy `(B2)` with
  $A = \mathrm{sudakovConst}^{-2}$ and $\zeta = 1$ for both the empirical $L^2(P_n)$ class
  (`prop_hilb_cover_empirical`) and the population $L^2(P)$ class (`prop_hilb_cover_population`).

## Source correspondence

Corresponds to `Med-Mean-arXiv.tex`, Section 4.3
(`\label{prop_npc_cover}`, and Appendix proofs).

## Formalization Notes

Proposition 4 in `arXiv:2211.17155` states the constant
$1 / (32 \tau^2)$, which is false already in one dimension (e.g. symmetric Bernoulli on
$\{-1, 1\}$ at $\tau = 0.99$ requires at least $2$ covering balls, so $\log 2 > 1 / (32 \tau^2)$).
We prove the genuine constructive Sudakov constant `1 / ProbabilityTheory.sudakovConst ^ 2`.
-/

public section

namespace Papers.arxiv_2211_17155

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### Covering Number Helpers from Separated Bounds and Zero-Diameter Sets -/

section CoveringHelpers

private lemma exists_set_encard_eq_externalCoveringNumber {α : Type*} [PseudoEMetricSpace α]
    {ε : ℝ≥0} {A : Set α} (h : externalCoveringNumber ε A ≠ ⊤) :
    ∃ C : Set α, C.Finite ∧ IsCover ε A C ∧ C.encard = externalCoveringNumber ε A := by
  simp only [externalCoveringNumber, ne_eq, iInf_eq_top, encard_eq_top_iff, not_forall,
    not_infinite] at h
  obtain ⟨C', hC'_cover, hC'_fin⟩ := h
  have : Nonempty { s : Set α // IsCover ε A s } := ⟨C', hC'_cover⟩
  obtain ⟨C, hC⟩ :=
    ENat.exists_eq_iInf fun s : { s : Set α // IsCover ε A s } ↦ (s : Set α).encard
  exact ⟨C, Set.encard_lt_top_iff.mp (hC ▸ iInf_lt_top.mpr ⟨⟨C', hC'_cover⟩,
    Set.encard_lt_top_iff.mpr hC'_fin⟩), C.2, by rw [hC, iInf_subtype]; rfl⟩

/-- If a nonempty subset `S` of a pseudometric space satisfies `Real.log N ≤ B` for every
finite `r`-separated tuple in `S` (`r > 0`), then its external `r`-covering number is finite and
its logarithm is at most `B`. -/
theorem externalCoveringNumber_le_of_separated_bound {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hS : S.Nonempty) {r B : ℝ} (hr : 0 < r)
    (hsep : ∀ (N : ℕ) [NeZero N] (f : Fin N → α),
      (∀ i, f i ∈ S) → (∀ i j, i ≠ j → r ≤ dist (f i) (f j)) → Real.log N ≤ B) :
    externalCoveringNumber (Real.toNNReal r) S ≠ ⊤ ∧
      Real.log ((externalCoveringNumber (Real.toNNReal r) S).toNat : ℝ) ≤ B := by
  have hsep_of_isSep : ∀ {C : Set α}, C ⊆ S → IsSeparated (Real.toNNReal r) C →
      ∀ (N : ℕ) [NeZero N] (f : Fin N → α),
        (∀ i, f i ∈ C) → Function.Injective f → Real.log N ≤ B := fun hCS hC N _ f hfC hfi ↦
    hsep N f (fun i ↦ hCS (hfC i)) fun i j hij ↦ by
      have hed : (Real.toNNReal r : ℝ≥0∞) < edist (f i) (f j) := hC (hfC i) (hfC j) (hfi.ne hij)
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr.le] at hed
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hed).le
  have hpack_ne : packingNumber (Real.toNNReal r) S ≠ ⊤ := fun htop ↦ by
    set M : ℕ := Nat.ceil (Real.exp B) + 1
    have : NeZero M := ⟨(Nat.succ_pos _).ne'⟩
    have hB_lt : B < Real.log (M : ℝ) := (Real.log_exp B).symm ▸ Real.log_lt_log (Real.exp_pos B)
      (by have := Nat.le_ceil (Real.exp B); simp only [M, Nat.cast_add, Nat.cast_one]; linarith)
    have hlt := htop ▸ ENat.natCast_lt_top M
    simp only [packingNumber, lt_iSup_iff] at hlt
    obtain ⟨C, hCS, hCsep, hM_lt⟩ := hlt
    obtain ⟨f, hfC, hfi⟩ := (Set.le_encard_iff_exists_fin_injective C M).mp hM_lt.le
    exact absurd (hsep_of_isSep hCS hCsep M f hfC hfi) (not_le.mpr hB_lt)
  obtain ⟨C_p, hC_p_sub, _, hC_p_sep, hC_p_encard⟩ := exists_set_encard_eq_packingNumber hpack_ne
  set N : ℕ := (packingNumber (Real.toNNReal r) S).toNat
  have : NeZero N := ⟨(ENat.toNat_pos (packingNumber_pos_iff.mpr hS).ne' hpack_ne).ne'⟩
  obtain ⟨f, hfC, hfi⟩ := (Set.le_encard_iff_exists_fin_injective C_p N).mp
    (by rw [hC_p_encard, ENat.natCast_toNat hpack_ne])
  obtain ⟨hne, hnat_le⟩ := enat_ne_top_and_toNat_le_of_le
    ((externalCoveringNumber_le_coveringNumber (Real.toNNReal r) S).trans
      (coveringNumber_le_packingNumber (Real.toNNReal r) S)) hpack_ne
  have hext_pos : (0 : ℝ) < ((externalCoveringNumber (Real.toNNReal r) S).toNat : ℝ) :=
    Nat.cast_pos.mpr (ENat.toNat_pos (externalCoveringNumber_pos_iff.mpr hS).ne' hne)
  exact ⟨hne, (Real.log_le_log hext_pos hnat_le).trans
    (hsep_of_isSep hC_p_sub hC_p_sep N f hfC hfi)⟩

/-- If `S` is nonempty and has zero pairwise distances (`∀ x ∈ S, ∀ y ∈ S, dist x y = 0`), then
its external `0`-covering number is at most `1` and its logarithm is at most any `B ≥ 0`. -/
theorem externalCoveringNumber_le_of_ediam_zero {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hS : S.Nonempty) {B : ℝ} (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0) :
    externalCoveringNumber 0 S ≠ ⊤ ∧
      Real.log ((externalCoveringNumber 0 S).toNat : ℝ) ≤ B := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hcov : IsCover 0 S {x₀} := fun y hy ↦ ⟨x₀, Set.mem_singleton _,
    by change edist y x₀ ≤ (0 : ℝ≥0); simp [edist_dist, hdiam y hy x₀ hx₀]⟩
  have hle1 : externalCoveringNumber 0 S ≤ 1 :=
    hcov.externalCoveringNumber_le_encard.trans_eq (Set.encard_singleton x₀)
  obtain ⟨hne, hnat⟩ := enat_ne_top_and_toNat_le_of_le hle1 (by simp : (1 : ℕ∞) ≠ ⊤)
  exact ⟨hne, (Real.log_nonpos (Nat.cast_nonneg _) (by simpa using hnat)).trans hB⟩

end CoveringHelpers

/-! ### Proposition 3: Weak VC Entropy in $\mathrm{CAT}(0)$ Spaces -/

section NPCCover

/-- Under `HasMetricBallEntropy xStar A₁ D₁`, the scaling constant satisfies `1 ≤ A₁`. -/
theorem hasMetricBallEntropy_one_le_A₁ {M : Type*} [PseudoMetricSpace M]
    {xStar : M} {A₁ D₁ : ℝ} (hB1' : HasMetricBallEntropy xStar A₁ D₁) : 1 ≤ A₁ := by
  obtain ⟨hA1, hD1, hcov⟩ := hasMetricBallEntropy_iff.mp hB1'
  obtain ⟨hne, hle⟩ := hcov 1 1 zero_lt_one le_rfl
  have h1 : (1 : ℝ) ≤ A₁ ^ D₁ := (Nat.one_le_cast.mpr (ENat.toNat_pos
    (externalCoveringNumber_pos_iff.mpr ⟨xStar, mem_closedBall_self zero_le_one⟩).ne' hne)).trans
    (hle.trans_eq (by simp))
  by_contra hlt; push Not at hlt; linarith [Real.rpow_lt_one hA1.le hlt hD1]

/-- **Proposition 3**: On any `CAT(0)` metric space, for
$\eta = d^\alpha$ with $\alpha \in (1, 2]$, the variance inequality `(A2)` (for any $(K, \beta)$)
and metric-ball entropy `(B1')` with $(A_1, D_1)$ imply weak VC-type empirical entropy `(B1)` with
$A = A_1^{\alpha - 1}$ and $D = D_1 / (\alpha - 1)$. -/
theorem prop_npc_cover {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {α K β A₁ D₁ : ℝ} {xStar : M} (hP2 : HasFiniteDistanceMoment 2 P)
    (hα : α ∈ Set.Ioc (1 : ℝ) 2)
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hA2 : HasVarianceInequality P (fun u v ↦ dist u v ^ α) (powerGrowth α) xStar K β)
    (hB1' : HasMetricBallEntropy xStar A₁ D₁) :
    HasWeakVCEntropy P (fun u v ↦ dist u v ^ α) xStar K β
      (A₁ ^ (α - 1)) (D₁ / (α - 1)) := by
  have hα₁ : 0 < α - 1 := sub_pos.mpr hα.1
  have hα_pos : 0 < α := by linarith [hα.1]
  have hA1_ge1 : 1 ≤ A₁ := hasMetricBallEntropy_one_le_A₁ hB1'
  obtain ⟨hA1_pos, hD1_pos, hball⟩ := hasMetricBallEntropy_iff.mp hB1'
  obtain ⟨hK_pos, hβ_pos, _, hvar⟩ := hasVarianceInequality_iff.mp hA2
  have hx_int := (isGeneralFrechetMean_iff.mp hxStar).1
  have hx_min : ∀ x : M, ∫ y, dist xStar y ^ α ∂P ≤ ∫ y, dist x y ^ α ∂P := fun x ↦ by
    simpa only [frechetObjective_apply] using (isGeneralFrechetMean_iff.mp hxStar).2 x
  rw [hasWeakVCEntropy_iff]
  refine ⟨Real.rpow_pos_of_pos hA1_pos _, div_pos hD1_pos hα₁, fun δ hδ n _ X τ hτ hτ_le ↦ ?_⟩
  set M_n : ℝ := empiricalL2Dist X (frechetEnvelope P K β δ) 0
  have hM_nn : 0 ≤ M_n := empiricalL2Dist_nonneg X _ 0
  set Kδ_sqrt : ℝ := √(K * δ ^ β)
  have hKδ_pos : 0 < Kδ_sqrt := Real.sqrt_pos.mpr (mul_pos hK_pos (Real.rpow_pos_of_pos hδ β))
  have hcoef_pos : 0 < α * (2 : ℝ) ^ (-α + 1) := mul_pos hα_pos (Real.rpow_pos_of_pos zero_lt_two _)
  set R : ℝ := (Kδ_sqrt / (α * (2 : ℝ) ^ (-α + 1))) ^ (1 / (α - 1))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hKδ_pos hcoef_pos) _
  have hR_pow : R ^ (α - 1) = Kδ_sqrt / (α * (2 : ℝ) ^ (-α + 1)) := by
    dsimp only [R]
    rw [← Real.rpow_mul (div_pos hKδ_pos hcoef_pos).le, one_div_mul_cancel hα₁.ne', Real.rpow_one]
  have hcd_lip : ∀ x c : M,
      empiricalL2Dist X (centeredDiff P (fun u v ↦ dist u v ^ α) xStar x)
          (centeredDiff P (fun u v ↦ dist u v ^ α) xStar c) ≤ (dist x c / R) ^ (α - 1) * M_n :=
    fun x c ↦ by
    have hpt : ∀ y : M,
        |centeredDiff P (fun u v ↦ dist u v ^ α) xStar x y -
            centeredDiff P (fun u v ↦ dist u v ^ α) xStar c y| ≤
          (dist x c / R) ^ (α - 1) * frechetEnvelope P K β δ y := fun y ↦ by
      rw [show centeredDiff P (fun u v ↦ dist u v ^ α) xStar x y -
            centeredDiff P (fun u v ↦ dist u v ^ α) xStar c y =
          centeredDiff P (fun u v ↦ dist u v ^ α) c x y by
        simp only [centeredDiff_apply, centeredFunctional_apply]; ring,
        centeredDiff_eq_integral (hx_int x) (hx_int c) y]
      have hquad_int :
          Integrable (fun z ↦ dist x y ^ α - dist x z ^ α - dist c y ^ α + dist c z ^ α) P := by
        rw [show (fun z ↦ dist x y ^ α - dist x z ^ α - dist c y ^ α + dist c z ^ α) =
            fun z ↦ (dist x y ^ α - dist c y ^ α) - (dist x z ^ α - dist c z ^ α) by ext; ring]
        exact (integrable_const _).sub ((hx_int x).sub (hx_int c))
      have hbound : |∫ z, (dist x y ^ α - dist x z ^ α - dist c y ^ α + dist c z ^ α) ∂P| ≤
          2 * powerGrowth α x c * ∫ z, dist y z ∂P :=
        abs_integral_le_integral_abs.trans <| (integral_mono hquad_int.abs
          ((hP2.integrable_dist y).const_mul _)
          fun z ↦ abs_quadruple_le (hasQuadrupleInequality_dist_rpow hα) x c y z).trans_eq
          (integral_const_mul _ _)
      refine hbound.trans_eq ?_
      rw [frechetEnvelope_apply, powerGrowth_apply, Real.div_rpow dist_nonneg hR_pos.le, hR_pow]
      change 2 * (α * (2 : ℝ) ^ (-α + 1) * dist x c ^ (α - 1)) * ∫ z, dist y z ∂P =
        dist x c ^ (α - 1) / (Kδ_sqrt / (α * (2 : ℝ) ^ (-α + 1))) *
          (2 * Kδ_sqrt * ∫ z, dist y z ∂P)
      field_simp [hKδ_pos.ne', hcoef_pos.ne']
    have hsq_sum : empiricalExpectation X
          (fun y ↦ (centeredDiff P (fun u v ↦ dist u v ^ α) xStar x y -
            centeredDiff P (fun u v ↦ dist u v ^ α) xStar c y) ^ 2) ≤
        ((dist x c / R) ^ (α - 1)) ^ 2 *
          empiricalExpectation X (fun y ↦ (frechetEnvelope P K β δ y - 0) ^ 2) := by
      rw [← empiricalExpectation_const_mul]; refine empiricalExpectation_mono fun i ↦ ?_
      rw [sub_zero, ← sq_abs (centeredDiff _ _ _ _ _ - _), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt (X i)) 2
    rw [empiricalL2Dist_def]
    exact (Real.sqrt_le_sqrt hsq_sum).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Real.rpow_nonneg (div_nonneg dist_nonneg hR_pos.le) _)]; rfl)
  have hsub_ball : frechetSublevel P (fun u v ↦ dist u v ^ α) xStar δ ⊆ closedBall xStar R :=
    fun x hx ↦ by
    rw [mem_frechetSublevel] at hx
    have hex : 0 ≤ ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P := by
      rw [integral_sub (hx_int x) (hx_int xStar)]; linarith [hx_min x]
    have hvx : powerGrowth α x xStar ^ 2 ≤ Kδ_sqrt ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hK_pos.le (Real.rpow_nonneg hδ.le β))]
      exact (hvar x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hex hx hβ_pos.le) hK_pos.le)
    have hpg := (Real.le_sqrt_of_sq_le hvx).trans_eq (Real.sqrt_sq hKδ_pos.le)
    rw [powerGrowth_apply] at hpg
    have hpow_le : dist x xStar ^ (α - 1) ≤ R ^ (α - 1) := by rwa [hR_pow, le_div_iff₀' hcoef_pos]
    simpa only [← Real.rpow_mul dist_nonneg, ← Real.rpow_mul hR_pos.le,
      mul_one_div_cancel hα₁.ne', Real.rpow_one, mem_closedBall] using Real.rpow_le_rpow
      (Real.rpow_nonneg dist_nonneg _) hpow_le (one_div_nonneg.mpr hα₁.le)
  set S : Set (EmpiricalL2 X) :=
    toEmpiricalL2 X '' frechetFunctionClass P (fun u v ↦ dist u v ^ α) xStar δ
  rcases hM_nn.eq_or_lt with hM0 | _
  · have hcover0 : IsCover 0 S {toEmpiricalL2 X 0} := by
      rintro _ ⟨f, hf, rfl⟩; rw [mem_frechetFunctionClass] at hf; rcases hf with ⟨x, _, rfl⟩
      refine ⟨toEmpiricalL2 X 0, Set.mem_singleton _, ?_⟩
      change edist _ _ ≤ (0 : ℝ≥0)
      rw [← centeredDiff_self P (fun u v ↦ dist u v ^ α) xStar, edist_dist, dist_toEmpiricalL2,
        ENNReal.coe_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
      exact (hcd_lip x xStar).trans_eq (by simp [← hM0])
    have hle1 : externalCoveringNumber (Real.toNNReal (τ * M_n)) S ≤ 1 := by
      rw [show Real.toNNReal (τ * M_n) = 0 by simp [← hM0]]
      exact hcover0.externalCoveringNumber_le_encard.trans_eq (Set.encard_singleton _)
    obtain ⟨hne, htoNat⟩ := enat_ne_top_and_toNat_le_of_le hle1 (by simp : (1 : ℕ∞) ≠ ⊤)
    exact ⟨hne, htoNat.trans (by simpa using Real.one_le_rpow ((one_le_div hτ).mpr
      (hτ_le.trans (Real.one_le_rpow hA1_ge1 hα₁.le))) (div_pos hD1_pos hα₁).le)⟩
  · set τ' : ℝ := τ ^ (1 / (α - 1)) * R
    have hτ'_pos : 0 < τ' := mul_pos (Real.rpow_pos_of_pos hτ _) hR_pos
    have hτ'_le : τ' ≤ R :=
      mul_le_of_le_one_left hR_pos.le (Real.rpow_le_one hτ.le hτ_le (one_div_nonneg.mpr hα₁.le))
    obtain ⟨hne_ball, hle_ball⟩ := hball R τ' hτ'_pos hτ'_le
    obtain ⟨C₀, _, hC₀_cover, hC₀_encard⟩ := exists_set_encard_eq_externalCoveringNumber hne_ball
    let φ : M → EmpiricalL2 X := fun c ↦
      toEmpiricalL2 X (centeredDiff P (fun u v ↦ dist u v ^ α) xStar c)
    have hC_cover : IsCover (Real.toNNReal (τ * M_n)) S (φ '' C₀) := by
      rintro _ ⟨f, hf, rfl⟩; rw [mem_frechetFunctionClass] at hf; rcases hf with ⟨x, hx, rfl⟩
      obtain ⟨c, hcC₀, hdist⟩ := hC₀_cover (hsub_ball hx)
      refine ⟨φ c, Set.mem_image_of_mem φ hcC₀, ?_⟩
      change edist _ _ ≤ (Real.toNNReal (τ * M_n) : ℝ≥0∞)
      rw [edist_dist, dist_toEmpiricalL2]
      have hdx : dist x c ≤ τ' := by
        have h' : (edist x c).toReal ≤ (Real.toNNReal τ' : ℝ) :=
          (ENNReal.toReal_le_toReal (edist_ne_top x c) ENNReal.coe_ne_top).mpr hdist
        rwa [← dist_edist, Real.coe_toNNReal τ' hτ'_pos.le] at h'
      have hdiv_le : (dist x c / R) ^ (α - 1) ≤ τ :=
        (Real.rpow_le_rpow (div_nonneg dist_nonneg hR_pos.le)
          (div_le_div_of_nonneg_right hdx hR_pos.le) hα₁.le).trans_eq <| by
            dsimp only [τ']
            rw [mul_div_cancel_right₀ _ hR_pos.ne', ← Real.rpow_mul hτ.le,
              one_div_mul_cancel hα₁.ne', Real.rpow_one]
      exact (ENNReal.ofReal_le_ofReal ((hcd_lip x c).trans
        (mul_le_mul_of_nonneg_right hdiv_le hM_nn))).trans_eq
        (by rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (mul_nonneg hτ.le hM_nn)])
    have hcov_le := hC_cover.externalCoveringNumber_le_encard.trans
      ((Set.encard_image_le φ C₀).trans_eq hC₀_encard)
    obtain ⟨hne, hnat_le⟩ := enat_ne_top_and_toNat_le_of_le hcov_le hne_ball
    refine ⟨hne, hnat_le.trans (hle_ball.trans_eq ?_)⟩
    rw [show A₁ * R / τ' = A₁ / τ ^ (1 / (α - 1)) by dsimp only [τ']; field_simp [hR_pos.ne'],
      Real.div_rpow hA1_pos.le (Real.rpow_pos_of_pos hτ _).le,
      Real.div_rpow (Real.rpow_pos_of_pos hA1_pos _).le hτ.le]
    congr 1 <;> [rw [← Real.rpow_mul hA1_pos.le, mul_div_cancel₀ D₁ hα₁.ne'];
      rw [← Real.rpow_mul hτ.le, one_div_mul_eq_div]]

/-- Specialization of `prop_npc_cover` to $\eta = d^2$ ($\alpha = 2$, $K = 1$, $\beta = 1$),
deriving `(A2)` automatically from `catZero_hasVarianceInequality_dist_sq`. -/
theorem prop_npc_cover_dist_sq {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {A₁ D₁ : ℝ} {xStar : M} (hP2 : HasFiniteDistanceMoment 2 P)
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB1' : HasMetricBallEntropy xStar A₁ D₁) :
    HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A₁ D₁ := by
  have heq : (fun u v : M ↦ dist u v ^ (2 : ℝ)) = fun u v ↦ dist u v ^ 2 :=
    funext₂ fun u v ↦ Real.rpow_two (dist u v)
  have hA2 : HasVarianceInequality P (fun u v ↦ dist u v ^ (2 : ℝ)) (powerGrowth 2) xStar 1 1 := by
    rw [heq, show powerGrowth (2 : ℝ) = (dist : M → M → ℝ) from funext₂ powerGrowth_two]
    exact catZero_hasVarianceInequality_dist_sq hxStar
  have hres := prop_npc_cover hP2 ⟨by norm_num, le_rfl⟩ (by rwa [heq]) hA2 hB1'
  rwa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, div_one, heq] at hres

end NPCCover

/-! ### Repaired Proposition 4: Sudakov Curvature Entropy in Real Hilbert Spaces -/

section HilbertCover

section HilbertHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [OpensMeasurableSpace H]
  {P : Measure H} [IsProbabilityMeasure P]

/-- Jensen's norm inequality around the Bochner mean: $d(y, \mathbb{E}[Z]) \le
\int d(y, z)\, \mathrm{d}P(z)$. -/
theorem hilb_dist_bochnerMean_le_integral_dist (hP2 : HasFiniteDistanceMoment 2 P) (y : H) :
    dist y (∫ z, z ∂P) ≤ ∫ z, dist y z ∂P := by
  have heq : y - ∫ z, z ∂P = ∫ z, (y - z) ∂P := by
    rw [integral_sub (integrable_const y) (hilb_bochner_integrable hP2), integral_const,
      probReal_univ, one_smul]
  rw [dist_eq_norm, heq]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [dist_eq_norm])

private lemma four_mul_delta_mul_dist_sq_le_frechetEnvelope_sq
    (hP2 : HasFiniteDistanceMoment 2 P) {δ : ℝ} (hδ : 0 ≤ δ) (y : H) :
    4 * δ * dist y (∫ z, z ∂P) ^ 2 ≤ frechetEnvelope P 1 1 δ y ^ 2 := by
  rw [frechetEnvelope_apply, Real.rpow_one, one_mul,
    show 4 * δ * dist y (∫ z, z ∂P) ^ 2 = (2 * √δ * dist y (∫ z, z ∂P)) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hδ]; ring]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (hilb_dist_bochnerMean_le_integral_dist hP2 y) (by positivity)) 2

/-- In a separable real Hilbert space with finite second distance moment, every centered difference
function around the Bochner mean belongs to `L^2(P)`. -/
theorem memLp_centeredDiff_hilb (hP2 : HasFiniteDistanceMoment 2 P) (x : H) :
    MemLp (centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) x) 2 P := by
  set xStar : H := ∫ y, y ∂P
  rw [show centeredDiff P (fun u v ↦ dist u v ^ 2) xStar x =
      fun y ↦ 2 * ⟪x - xStar, xStar - y⟫_ℝ from funext (hilb_centeredDiff_eq hP2 x)]
  have hmeas : AEStronglyMeasurable (fun y : H ↦ 2 * ⟪x - xStar, xStar - y⟫_ℝ) P :=
    (Continuous.measurable (continuous_const.mul
      (continuous_const.inner (continuous_const.sub continuous_id)))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine ((hP2.integrable_dist_sq xStar).const_mul (4 * ‖x - xStar‖ ^ 2)).mono'
    (hmeas.pow 2) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs ⟪x - xStar, xStar - y⟫_ℝ]
  have hcs : |⟪x - xStar, xStar - y⟫_ℝ| ≤ ‖x - xStar‖ * dist xStar y := by
    simpa [dist_eq_norm] using abs_real_inner_le_norm (x - xStar) (xStar - y)
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hcs 2]

/-- Every function in the localized centered-difference class around the Bochner mean belongs to
`L^2(P)`. -/
theorem memLp_frechetFunctionClass_hilb (hP2 : HasFiniteDistanceMoment 2 P) (δ : ℝ)
    {f : H → ℝ} (hf : f ∈ frechetFunctionClass P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) δ) :
    MemLp f 2 P := by
  rw [mem_frechetFunctionClass] at hf; rcases hf with ⟨x, _, rfl⟩
  exact memLp_centeredDiff_hilb hP2 x

end HilbertHelpers

/-- The `Lp ℝ 2 P` image of the localized centered-difference class $\mathcal{F}_\eta(\delta)$
around the Bochner mean in a normed space. -/
noncomputable def hilbFunctionClassLp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] (P : Measure H) (δ : ℝ) : Set (Lp ℝ 2 P) :=
  {g : Lp ℝ 2 P |
    ∃ f ∈ frechetFunctionClass P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) δ, (g : H → ℝ) =ᵐ[P] f}

/-- Definitional expansion of `hilbFunctionClassLp`. -/
theorem hilbFunctionClassLp_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] (P : Measure H) (δ : ℝ) :
    hilbFunctionClassLp P δ = {g : Lp ℝ 2 P |
      ∃ f ∈ frechetFunctionClass P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) δ,
        (g : H → ℝ) =ᵐ[P] f} := by rfl

/-- Membership characterization for `hilbFunctionClassLp`. -/
@[simp] theorem mem_hilbFunctionClassLp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] {P : Measure H} {δ : ℝ} {g : Lp ℝ 2 P} :
    g ∈ hilbFunctionClassLp P δ ↔
      ∃ f ∈ frechetFunctionClass P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) δ,
        (g : H → ℝ) =ᵐ[P] f := by rfl

/-- Characterization of `hilbFunctionClassLp` as the `MemLp.toLp` range over `frechetSublevel`. -/
theorem hilbFunctionClassLp_eq_range_toLp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
    [OpensMeasurableSpace H] {P : Measure H} [IsProbabilityMeasure P]
    (hP2 : HasFiniteDistanceMoment 2 P) (δ : ℝ) :
    hilbFunctionClassLp P δ =
      Set.range fun x : frechetSublevel P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) δ ↦
        (memLp_centeredDiff_hilb hP2 x.1).toLp
          (centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) x.1) := by
  ext g; rw [mem_hilbFunctionClassLp, Set.mem_range]
  constructor
  · rintro ⟨f, hf, hgae⟩
    rw [mem_frechetFunctionClass] at hf; rcases hf with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, Lp.ext ((MemLp.coeFn_toLp (memLp_centeredDiff_hilb hP2 x)).trans hgae.symm)⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨centeredDiff P (fun u v ↦ dist u v ^ 2) (∫ y, y ∂P) x,
      mem_frechetFunctionClass.mpr ⟨x, hx, rfl⟩,
      MemLp.coeFn_toLp (memLp_centeredDiff_hilb hP2 x)⟩

section GaussianWidthHelpers

private lemma memLp_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (k : ι) :
    MemLp (fun g : ι → ℝ ↦ g k) 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k)

private lemma integrable_eval_mul_pi_gaussianReal {ι : Type*} [Fintype ι] (k j : ι) :
    Integrable (fun g : ι → ℝ ↦ g k * g j) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (memLp_eval_pi_gaussianReal k).integrable_mul (memLp_eval_pi_gaussianReal j)

private lemma integral_eval_mul_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k j : ι) :
    ∫ g, g k * g j ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = if k = j then 1 else 0 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k
  by_cases hkj : k = j
  · subst hkj; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simpa [sq] using ((integral_map hmp.measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])).trans
      (by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj]
    have hind : iIndepFun (fun i (g : ι → ℝ) ↦ g i) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    rw [(hind.indepFun hkj).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply k).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      (show ∫ g, g k ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 from
        (integral_map hmp.measurable.aemeasurable continuous_id.aestronglyMeasurable).symm.trans
          (by rw [hmp.map_eq]; exact integral_id_gaussianReal)), zero_mul]

private lemma log_card_le_of_inner_factor {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] [Fintype ι]
    (A : Fin N → ι → ℝ) (u : Fin N → H) (v : ι → H) {c R τ M : ℝ}
    (hc : 0 ≤ c) (hτ : 0 < τ) (hM : 0 < M) (hu : ∀ i, ‖u i‖ ≤ R)
    (hsep : ∀ i j : Fin N, i ≠ j → (τ * M) ^ 2 ≤ ∑ a : ι, (A i a - A j a) ^ 2)
    (hA : ∀ (i : Fin N) (g : ι → ℝ),
      ∑ a : ι, A i a * g a = c * ⟪u i, ∑ a : ι, g a • v a⟫_ℝ)
    (hv : c ^ 2 * R ^ 2 * ∑ a : ι, ‖v a‖ ^ 2 ≤ M ^ 2) :
    Real.log (N : ℝ) ≤ (1 / (sudakovConst * τ)) ^ 2 := by
  classical
  let μ_pi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let S_g : (ι → ℝ) → ℝ := fun g ↦ ‖∑ a : ι, g a • v a‖
  have hSg_sq_eq : ∀ g : ι → ℝ, S_g g ^ 2 = ∑ a : ι, ∑ b : ι, (g a * g b) * ⟪v a, v b⟫_ℝ :=
    fun g ↦ by
    dsimp only [S_g]; rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [inner_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hSg_sq_int : Integrable (fun g ↦ S_g g ^ 2) μ_pi := by
    simp_rw [hSg_sq_eq]
    exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_eval_mul_pi_gaussianReal a b).mul_const _
  have hSg_int : Integrable S_g μ_pi :=
    ((memLp_two_iff_integrable_sq (by fun_prop : Continuous S_g).aestronglyMeasurable).mpr
      hSg_sq_int).integrable one_le_two
  have hSg_sq_eval : ∫ g, S_g g ^ 2 ∂μ_pi = ∑ a : ι, ‖v a‖ ^ 2 := by
    simp_rw [hSg_sq_eq]
    rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_eval_mul_pi_gaussianReal a b).mul_const _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦
      (integrable_eval_mul_pi_gaussianReal a b).mul_const _]
    have hterm : ∀ b : ι, (∫ g, (g a * g b) * ⟪v a, v b⟫_ℝ ∂μ_pi) =
        if b = a then ‖v a‖ ^ 2 else 0 := fun b ↦ by
      rw [integral_mul_const, integral_eval_mul_pi_gaussianReal a b]
      by_cases hba : b = a <;> simp [hba, Ne.symm]
    change (∑ b : ι, ∫ g, (g a * g b) * ⟪v a, v b⟫_ℝ ∂μ_pi) = _
    simp_rw [hterm]; simp
  have hj_Sg : (∫ g, S_g g ∂μ_pi) ^ 2 ≤ ∑ a : ι, ‖v a‖ ^ 2 := by
    have hj := ConvexOn.map_integral_le (convexOn_pow 2) (continuousOn_id.pow 2) isClosed_Ici
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hSg_int hSg_sq_int
    exact (by simpa only [Function.comp_apply] using hj :
      (∫ g, S_g g ∂μ_pi) ^ 2 ≤ ∫ g, S_g g ^ 2 ∂μ_pi).trans_eq hSg_sq_eval
  have hpt : ∀ g : ι → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ∑ a : ι, A i a * g a) ≤
        c * R * S_g g := fun g ↦ Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
    rw [hA i g]
    calc c * ⟪u i, ∑ a : ι, g a • v a⟫_ℝ ≤ c * (‖u i‖ * S_g g) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm (u i) _) hc
      _ ≤ c * (R * S_g g) := by gcongr; exact hu i
      _ = c * R * S_g g := by ring
  have hsup_int : Integrable (fun g : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ∑ a : ι, A i a * g a) μ_pi := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ (integrable_finsetSum Finset.univ fun a _ ↦
        ((memLp_eval_pi_gaussianReal a).integrable one_le_two).const_mul (A i a)).abs).mono'
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
        (by fun_prop : Continuous fun g : ι → ℝ ↦ ∑ a : ι, A i a * g a)).aestronglyMeasurable
      (Eventually.of_forall fun g ↦ ?_)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun i : Fin N ↦ ∑ a : ι, A i a * g a
    rw [Real.norm_eq_abs, hi₀]
    exact Finset.single_le_sum (f := fun i ↦ |∑ a : ι, A i a * g a|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
  have hG_le : (∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
      ∑ a : ι, A i a * g a) ∂μ_pi) ^ 2 ≤ M ^ 2 := by
    have hG_lin := (integral_mono hsup_int (hSg_int.const_mul _) hpt).trans_eq
      (integral_const_mul _ _)
    have hG_sq := pow_le_pow_left₀ (integral_sup'_linear_pi_gaussianReal_nonneg A) hG_lin 2
    exact (hG_sq.trans_eq (by ring)).trans <|
      (mul_le_mul_of_nonneg_left hj_Sg (by positivity)).trans hv
  have hsud := log_card_le_div_sq_of_separated_pi_gaussianReal A (mul_pos hτ hM) hsep
  rw [Fintype.card_fin, div_pow] at hsud
  exact hsud.trans <| (div_le_div_of_nonneg_right hG_le (sq_nonneg _)).trans_eq (by
    rw [div_pow]; field_simp [hM.ne', hτ.ne', sudakovConst_pos.ne'])

end GaussianWidthHelpers

section HilbertMainCovers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [OpensMeasurableSpace H]
  {P : Measure H} [IsProbabilityMeasure P]

/-- **Repaired Proposition 4 (`\label{prop_hilb_cover}`, empirical version)**: On any separable
real Hilbert space with finite second distance moment, $\eta = d^2$ satisfies `HasCurvatureEntropy`
at the Bochner mean with $K = 1$, $\beta = 1$, $A = \mathrm{sudakovConst}^{-2}$, and $\zeta = 1$. -/
theorem prop_hilb_cover_empirical (hP2 : HasFiniteDistanceMoment 2 P) :
    HasCurvatureEntropy P (fun u v : H ↦ dist u v ^ 2) (∫ y, y ∂P) 1 1
      (1 / sudakovConst ^ 2) 1 := by
  set xStar : H := ∫ y, y ∂P
  rw [hasCurvatureEntropy_iff]
  refine ⟨div_pos one_pos (sq_pos_of_pos sudakovConst_pos), one_pos, fun δ hδ n _ X τ hτ _ ↦ ?_⟩
  rw [show (2 * (1 : ℝ)) = 2 by ring, Real.rpow_two]
  set M_n : ℝ := empiricalL2Dist X (frechetEnvelope P 1 1 δ) 0
  have hM_nn : 0 ≤ M_n := empiricalL2Dist_nonneg X _ 0
  set S : Set (EmpiricalL2 X) :=
    toEmpiricalL2 X '' frechetFunctionClass P (fun u v ↦ dist u v ^ 2) xStar δ
  have hS_ne : S.Nonempty :=
    ⟨toEmpiricalL2 X 0, 0, zero_mem_frechetFunctionClass P _ xStar hδ.le, rfl⟩
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · have hle_env : ∀ f ∈ frechetFunctionClass P (fun u v ↦ dist u v ^ 2) xStar δ,
        empiricalL2Dist X f 0 ≤ M_n := fun f hf ↦ by
      dsimp only [M_n]; rw [empiricalL2Dist_def, empiricalL2Dist_def]
      refine Real.sqrt_le_sqrt (empiricalExpectation_mono fun i ↦ ?_)
      simp only [Pi.zero_apply, sub_zero]
      rw [← sq_abs (f (X i)), ← sq_abs (frechetEnvelope P 1 1 δ (X i))]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_apply_le_frechetEnvelope hP2
        hilb_hasQuadrupleInequality (hilb_hasVarianceInequality_bochnerMean hP2)
        (hilb_isGeneralFrechetMean_bochnerMean hP2) hf (X i)).trans
        (le_abs_self (frechetEnvelope P 1 1 δ (X i)))) 2
    rw [show Real.toNNReal (τ * M_n) = 0 by simp [← hM0]]
    refine externalCoveringNumber_le_of_ediam_zero hS_ne (by positivity) fun u hu v hv ↦ ?_
    rcases hu with ⟨f, hf, rfl⟩; rcases hv with ⟨g, hg, rfl⟩; rw [dist_toEmpiricalL2]
    exact le_antisymm ((empiricalL2Dist_triangle X f 0 g).trans ((add_le_add (hle_env f hf)
      (empiricalL2Dist_comm X 0 g ▸ hle_env g hg)).trans_eq (by simp [← hM0])))
      (empiricalL2Dist_nonneg X f g)
  · rw [show (1 / sudakovConst ^ 2) / τ ^ 2 = (1 / (sudakovConst * τ)) ^ 2 by ring]
    refine externalCoveringNumber_le_of_separated_bound hS_ne (mul_pos hτ hMpos) ?_
    intro N _ f hfS hsep
    choose φ hφ_mem hφ_eq using fun i : Fin N ↦ hfS i
    choose x hx_mem hx_eq using fun i : Fin N ↦ mem_frechetFunctionClass.mp (hφ_mem i)
    have hx_ball : ∀ i : Fin N, ‖x i - xStar‖ ≤ √δ := fun i ↦ by
      rw [← dist_eq_norm, ← mem_closedBall, ← hilb_frechetSublevel_eq hP2 hδ.le]; exact hx_mem i
    let A : Fin N → Fin n → ℝ := fun i k ↦ (2 / √(n : ℝ)) * ⟪x i - xStar, xStar - X k⟫_ℝ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hsep_A : ∀ i j : Fin N, i ≠ j → (τ * M_n) ^ 2 ≤ ∑ k : Fin n, (A i k - A j k) ^ 2 :=
      fun i j hij ↦ by
      have hsq : ∑ k : Fin n, (A i k - A j k) ^ 2 = dist (f i) (f j) ^ 2 := by
        rw [← hφ_eq i, ← hx_eq i, ← hφ_eq j, ← hx_eq j, dist_toEmpiricalL2, empiricalL2Dist_sq,
          empiricalExpectation_def, Fintype.card_fin]
        have hterm : ∀ k : Fin n, (A i k - A j k) ^ 2 = (n : ℝ)⁻¹ *
            (centeredDiff P (fun u v ↦ dist u v ^ 2) xStar (x i) (X k) -
              centeredDiff P (fun u v ↦ dist u v ^ 2) xStar (x j) (X k)) ^ 2 := fun k ↦ by
          rw [hilb_centeredDiff_eq hP2 (x i) (X k), hilb_centeredDiff_eq hP2 (x j) (X k)]
          dsimp only [A]; rw [← mul_sub, mul_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring
        simp_rw [hterm, ← Finset.mul_sum]
      exact hsq ▸ pow_le_pow_left₀ (by positivity) (hsep i j hij) 2
    have hA_eq : ∀ (i : Fin N) (g : Fin n → ℝ), ∑ k : Fin n, A i k * g k =
        (2 / √(n : ℝ)) * ⟪x i - xStar, ∑ k : Fin n, g k • (xStar - X k)⟫_ℝ := fun i g ↦ by
      rw [inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [A]; rw [real_inner_smul_right]; ring
    have hv_le : (2 / √(n : ℝ)) ^ 2 * (√δ) ^ 2 * ∑ k : Fin n, ‖xStar - X k‖ ^ 2 ≤ M_n ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hδ.le]
      dsimp only [M_n]; rw [empiricalL2Dist_sq, empiricalExpectation_def, Fintype.card_fin]
      simp_rw [Pi.zero_apply, sub_zero, ← dist_eq_norm, dist_comm xStar]
      rw [show (2 ^ 2 / (n : ℝ)) * δ * ∑ k : Fin n, dist (X k) xStar ^ 2 =
          (n : ℝ)⁻¹ * ∑ k : Fin n, 4 * δ * dist (X k) xStar ^ 2 by rw [← Finset.mul_sum]; ring]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
        four_mul_delta_mul_dist_sq_le_frechetEnvelope_sq hP2 hδ.le (X k)) (by positivity)
    exact log_card_le_of_inner_factor A (fun i ↦ x i - xStar) (fun k ↦ xStar - X k)
      (by positivity) hτ hMpos hx_ball hsep_A hA_eq hv_le

/-- **Repaired Proposition 4 (`\label{prop_hilb_cover}`, population version)**: On any separable
real Hilbert space with finite second distance moment, for $\delta > 0$ and $\tau \in (0, 1]$, the
logarithm of the external $\tau \|H_{\delta, d^2}\|_{2, P}$-covering number of the $L^2(P)$
centered-difference class `hilbFunctionClassLp P δ` is at most
$\mathrm{sudakovConst}^{-2} / \tau^2$. -/
theorem prop_hilb_cover_population (hP2 : HasFiniteDistanceMoment 2 P) {δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 0 < τ) (_hτ_le : τ ≤ 1) :
    externalCoveringNumber
        (Real.toNNReal (τ * ‖(memLp_frechetEnvelope P hP2 1 1 δ).toLp (frechetEnvelope P 1 1 δ)‖))
        (hilbFunctionClassLp P δ) ≠ ⊤ ∧
      Real.log ((externalCoveringNumber
          (Real.toNNReal (τ *
            ‖(memLp_frechetEnvelope P hP2 1 1 δ).toLp (frechetEnvelope P 1 1 δ)‖))
          (hilbFunctionClassLp P δ)).toNat : ℝ) ≤
        (1 / sudakovConst ^ 2) / τ ^ 2 := by
  set xStar : H := ∫ y, y ∂P
  set H_δ : H → ℝ := frechetEnvelope P 1 1 δ
  set M_P : ℝ := ‖(memLp_frechetEnvelope P hP2 1 1 δ).toLp H_δ‖
  have hM_nn : 0 ≤ M_P := norm_nonneg _
  have hMP_sq : M_P ^ 2 = ∫ y, H_δ y ^ 2 ∂P := by
    simpa only [M_P, Real.norm_eq_abs, sq_abs] using
      (memLp_frechetEnvelope P hP2 1 1 δ).norm_toLp_sq
  have hSP_ne : (hilbFunctionClassLp P δ).Nonempty :=
    ⟨0, 0, zero_mem_frechetFunctionClass P _ xStar hδ.le, Lp.coeFn_zero ℝ 2 P⟩
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · rw [show Real.toNNReal (τ * M_P) = 0 by simp [← hM0]]
    refine externalCoveringNumber_le_of_ediam_zero hSP_ne (by positivity) fun g₁ hg₁ g₂ hg₂ ↦ ?_
    have hnorm0 : ∀ g ∈ hilbFunctionClassLp P δ, ‖g‖ = 0 := fun g hg ↦ by
      rw [mem_hilbFunctionClassLp] at hg; rcases hg with ⟨f, hf, hgae⟩
      refine sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _))
      calc ‖g‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 ∂P := (Lp.integral_norm_sq_eq_norm_sq g).symm
        _ = ∫ y, f y ^ 2 ∂P := integral_congr_ae (by
            filter_upwards [hgae] with y hy; rw [hy, Real.norm_eq_abs, sq_abs])
        _ ≤ ∫ y, H_δ y ^ 2 ∂P := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
            sq_nonneg _) (memLp_frechetEnvelope P hP2 1 1 δ).integrable_sq
            (Eventually.of_forall fun y ↦ by
              dsimp only; rw [← sq_abs (f y), ← sq_abs (H_δ y)]
              exact pow_le_pow_left₀ (abs_nonneg _) ((abs_apply_le_frechetEnvelope hP2
                hilb_hasQuadrupleInequality (hilb_hasVarianceInequality_bochnerMean hP2)
                (hilb_isGeneralFrechetMean_bochnerMean hP2) hf y).trans (le_abs_self _)) 2)
        _ = 0 := by rw [← hMP_sq, ← hM0, sq, mul_zero]
    exact le_antisymm ((dist_triangle g₁ 0 g₂).trans_eq (by
      rw [dist_zero_right, dist_zero_left, hnorm0 g₁ hg₁, hnorm0 g₂ hg₂, add_zero])) dist_nonneg
  · rw [show (1 / sudakovConst ^ 2) / τ ^ 2 = (1 / (sudakovConst * τ)) ^ 2 by ring]
    refine externalCoveringNumber_le_of_separated_bound hSP_ne (mul_pos hτ hMpos) ?_
    intro N _ g hgS hsep
    have hrange : ∀ i : Fin N, ∃ x ∈ frechetSublevel P (fun u v ↦ dist u v ^ 2) xStar δ,
        (memLp_centeredDiff_hilb hP2 x).toLp (centeredDiff P (fun u v ↦ dist u v ^ 2) xStar x) =
          g i := fun i ↦ by
      have hi := hgS i; rw [hilbFunctionClassLp_eq_range_toLp hP2 δ, Set.mem_range] at hi
      obtain ⟨⟨x, hx⟩, hxeq⟩ := hi; exact ⟨x, hx, hxeq⟩
    choose x hx_mem hx_eq using hrange
    have hx_ball : ∀ i : Fin N, ‖x i - xStar‖ ≤ √δ := fun i ↦ by
      rw [← dist_eq_norm, ← mem_closedBall, ← hilb_frechetSublevel_eq hP2 hδ.le]; exact hx_mem i
    have hdist_cov : ∀ i j : Fin N,
        dist (g i) (g j) ^ 2 = 4 * hilbCovariance P xStar (x i - x j) (x i - x j) := fun i j ↦ by
      rw [dist_eq_norm, ← Lp.integral_norm_sq_eq_norm_sq (g i - g j),
        ← hilb_centeredDiff_l2_sq_eq hP2 (x i) (x j)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (g i) (g j),
        hx_eq i ▸ (memLp_centeredDiff_hilb hP2 (x i)).coeFn_toLp,
        hx_eq j ▸ (memLp_centeredDiff_hilb hP2 (x j)).coeFn_toLp] with z hsub hi hj
      rw [hsub, Pi.sub_apply, hi, hj, Real.norm_eq_abs, sq_abs]
    let V : Submodule ℝ H := Submodule.span ℝ (Set.range fun i : Fin N ↦ x i - xStar)
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    let T : H →L[ℝ] H := hilbCovOp hP2 xStar
    have hT_pos : T.IsPositive := ContinuousLinearMap.isPositive_def.mpr
      ⟨isSymmetric_hilbCovOp hP2 xStar, fun u ↦ by
        simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, T,
          inner_hilbCovOp_left]; exact hilbCovariance_nonneg P xStar u⟩
    let T_V : V →L[ℝ] V := V.orthogonalProjectionOnto ∘L T ∘L V.subtypeL
    have hTV_pos : T_V.IsPositive := hT_pos.orthogonalProjectionOnto_comp V
    have hTV_symm : (T_V : V →ₗ[ℝ] V).IsSymmetric := hTV_pos.toLinearMap.isSymmetric
    have hTV_cov : ∀ u : V, ⟪(T_V : V →ₗ[ℝ] V) u, u⟫_ℝ = hilbCovariance P xStar (u : H) (u : H) :=
      fun u ↦ by
      dsimp only [T_V, T]; rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
        Submodule.subtypeL_apply, inner_hilbCovOp_left]
    set m : ℕ := Module.finrank ℝ V
    let e : OrthonormalBasis (Fin m) ℝ V := hTV_symm.eigenvectorBasis rfl
    let lam : Fin m → ℝ := hTV_symm.eigenvalues rfl
    have hlam_nn : ∀ a : Fin m, 0 ≤ lam a := fun a ↦
      _root_.eigenvalue_nonneg_of_nonneg (hTV_symm.hasEigenvalue_eigenvalues rfl a)
        (fun u ↦ hTV_pos.toLinearMap.re_inner_nonneg_right u)
    have hcov_V : ∀ u : V,
        hilbCovariance P xStar (u : H) (u : H) = ∑ a : Fin m, lam a * ⟪e a, u⟫_ℝ ^ 2 := fun u ↦ by
      rw [← hTV_cov u, ← e.repr.inner_map_map ((T_V : V →ₗ[ℝ] V) u) u, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hrep : e.repr ((T_V : V →ₗ[ℝ] V) u) a = lam a * e.repr u a :=
        hTV_symm.eigenvectorBasis_apply_self_apply rfl u a
      rw [Real.inner_apply, hrep, e.repr_apply_apply u a]; ring
    let A : Fin N → Fin m → ℝ := fun i a ↦ 2 * √(lam a) * ⟪((e a : V) : H), x i - xStar⟫_ℝ
    have hsep_A : ∀ i j : Fin N, i ≠ j → (τ * M_P) ^ 2 ≤ ∑ a : Fin m, (A i a - A j a) ^ 2 :=
      fun i j hij ↦ by
      have hsq : ∑ a : Fin m, (A i a - A j a) ^ 2 = dist (g i) (g j) ^ 2 := by
        rw [hdist_cov i j]
        let u_ij : V :=
          ⟨x i - xStar, Submodule.subset_span ⟨i, rfl⟩⟩ -
            ⟨x j - xStar, Submodule.subset_span ⟨j, rfl⟩⟩
        have hu_coe : (u_ij : H) = x i - x j := by simp [u_ij]
        rw [← hu_coe, hcov_V u_ij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp only [A]
        rw [← mul_sub, ← inner_sub_right,
          show (x i - xStar) - (x j - xStar) = (u_ij : H) by rw [hu_coe]; abel,
          mul_pow, mul_pow, Real.sq_sqrt (hlam_nn a), ← Submodule.coe_inner V (e a) u_ij]; ring
      exact hsq ▸ pow_le_pow_left₀ (by positivity) (hsep i j hij) 2
    let v : Fin m → H := fun a ↦ √(lam a) • ((e a : V) : H)
    have hA_eq : ∀ (i : Fin N) (z : Fin m → ℝ),
        ∑ a : Fin m, A i a * z a = 2 * ⟪x i - xStar, ∑ a : Fin m, z a • v a⟫_ℝ := fun i z ↦ by
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp only [A, v]
      rw [real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (x i - xStar) ((e a : V) : H)]; ring
    have he_ortho : Orthonormal ℝ (fun a : Fin m ↦ ((e a : V) : H)) :=
      orthonormal_iff_ite.mpr fun a b ↦ orthonormal_iff_ite.mp e.orthonormal a b
    have hv_le : 2 ^ 2 * (√δ) ^ 2 * ∑ a : Fin m, ‖v a‖ ^ 2 ≤ M_P ^ 2 := by
      have hv_norm : ∀ a : Fin m, ‖v a‖ ^ 2 = lam a := fun a ↦ by
        dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (hlam_nn a), show ‖((e a : V) : H)‖ = ‖e a‖ from rfl, e.orthonormal.1 a]
        ring
      have hlam_eq : ∀ a : Fin m, lam a = ∫ y, ⟪((e a : V) : H), y - xStar⟫_ℝ ^ 2 ∂P :=
        fun a ↦ by
        have he_eig : (T_V : V →ₗ[ℝ] V) (e a) = lam a • e a := by
          simp [e, lam, RCLike.ofReal_real_eq_id]
        have h1 : lam a = ⟪(T_V : V →ₗ[ℝ] V) (e a), e a⟫_ℝ := by
          rw [he_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 a,
            one_pow, mul_one]
        rw [h1, hTV_cov (e a), hilbCovariance_apply]; simp_rw [sq]
      have hint_e : ∀ a : Fin m, Integrable (fun y ↦ ⟪((e a : V) : H), y - xStar⟫_ℝ ^ 2) P :=
        fun a ↦ (hP2.integrable_dist_sq xStar).mono'
          ((Continuous.measurable ((continuous_const.inner
            (continuous_id.sub continuous_const)).pow 2)).aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            have hcs := abs_real_inner_le_norm ((e a : V) : H) (y - xStar)
            rw [show ‖((e a : V) : H)‖ = ‖e a‖ from rfl, e.orthonormal.1 a, one_mul,
              ← dist_eq_norm, dist_comm] at hcs
            exact pow_le_pow_left₀ (abs_nonneg _) hcs 2)
      rw [Real.sq_sqrt hδ.le, show (2 : ℝ) ^ 2 * δ * ∑ a : Fin m, ‖v a‖ ^ 2 =
        4 * δ * ∑ a : Fin m, ‖v a‖ ^ 2 by ring]
      simp_rw [hv_norm, hlam_eq]
      rw [← integral_finsetSum Finset.univ fun a _ ↦ hint_e a, ← integral_const_mul, hMP_sq]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
        (memLp_frechetEnvelope P hP2 1 1 δ).integrable_sq (Eventually.of_forall fun y ↦ ?_)
      have hbessel : ∑ a : Fin m, ⟪((e a : V) : H), y - xStar⟫_ℝ ^ 2 ≤ dist y xStar ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs, dist_eq_norm] using
          he_ortho.sum_inner_products_le (y - xStar) (s := Finset.univ)
      exact (mul_le_mul_of_nonneg_left hbessel (by positivity)).trans
        (four_mul_delta_mul_dist_sq_le_frechetEnvelope_sq hP2 hδ.le y)
    exact log_card_le_of_inner_factor A (fun i ↦ x i - xStar) v
      zero_le_two hτ hMpos hx_ball hsep_A hA_eq hv_le

end HilbertMainCovers

end HilbertCover

end Papers.arxiv_2211_17155

end
