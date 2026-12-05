module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana C. Briozzo, Colin Rogers, Domingo
   A. Tarzia, "A Class of Moving Boundary Problems with a Source Term. Application of a
   Reciprocal Transformation", arXiv:2207.08907, https://arxiv.org/abs/2207.08907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08907.Defs
public import Papers.arxiv_2207_08907.CanonicalConnection
public import Papers.arxiv_2207_08907.ReciprocalCalculus
public import Papers.arxiv_2207_08907.ReciprocalTransformation
public import Papers.arxiv_2207_08907.ReciprocalInverse
public import Papers.arxiv_2207_08907.SimilarityODE
public import Papers.arxiv_2207_08907.SimilaritySolution
public import Papers.arxiv_2207_08907.ExplicitParametric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 Counterexamples and Intended-Domain Non-Vacuity

This module proves the exact vanishing `H(t) = 0` (`t > 0`) of the repaired similarity source
auxiliary function (`similarityEvolutionAuxCorrected_eq_zero`), formalizes counterexamples to the
literal printed equations `(4.21)(ii)` (`\eqref{c41}`), `(4.22)` (`\eqref{c51}`), and unconstrained
boundary ordering/invertibility in Theorem 4.5 (`main.tex:499–535`), and constructs an explicit
non-vacuity witness satisfying all three coupled PDE systems (`IsStefanSolution`,
`IsBurgersMovingBoundarySolution`, and `IsEvolutionSourceSolutionFrom 1`) together with `C^3`/`C^2`
open-neighborhood regularity and impossibility of `IsEvolutionSourceSolution`.

## Main declarations

* `Papers.arxiv_2207_08907.similarityEvolutionAuxCorrected_eq_zero`
* `Papers.arxiv_2207_08907.printed_eq_4_21_bc_ii_counterexample`
* `Papers.arxiv_2207_08907.printed_eq_4_22_x0_integral_counterexample`
* `Papers.arxiv_2207_08907.theorem_4_5_order_and_invertibility_counterexample`
* `Papers.arxiv_2207_08907.nonvacuous_full_chain_similarity`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08907

open Filter MeasureTheory Set
open scoped Topology

private lemma exists_interval_slice_of_Icc_ce {a b t : ℝ} {U : Set (ℝ × ℝ)}
    (hab : a ≤ b) (hU_open : IsOpen U) (hU_sub : ∀ x ∈ Icc a b, (x, t) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Ioo (a - r) (b + r) ⊆ (fun z : ℝ ↦ (z, t)) ⁻¹' U := by
  obtain ⟨r, hr_pos, hthick⟩ := isCompact_Icc.exists_thickening_subset_open
    (hU_open.preimage (continuous_id.prodMk continuous_const)) hU_sub
  refine ⟨r, hr_pos, fun x hx ↦ hthick (Metric.mem_thickening_iff.mpr ?_)⟩
  rcases lt_or_ge x a with hxa | hxa
  · exact ⟨a, left_mem_Icc.mpr hab, by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxa)]; linarith [hx.1]⟩
  · rcases lt_or_ge b x with hbx | hbx
    · exact ⟨b, right_mem_Icc.mpr hab, by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbx)]; linarith [hx.2]⟩
    · exact ⟨x, ⟨hxa, hbx⟩, by simpa using hr_pos⟩

private lemma intervalIntegrable_cont_slice_ce {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {a b t : ℝ}
    (hab : a ≤ b) (hU_open : IsOpen U) (hU_sub : ∀ y ∈ Icc a b, (y, t) ∈ U)
    (hf_reg : ContDiffOn ℝ 2 (Function.uncurry f) U) :
    (ContinuousOn (fun u ↦ f u t) (Icc a b)) ∧
      (∀ u ∈ Icc a b, StronglyMeasurableAtFilter (fun w ↦ f w t) (𝓝 u)) ∧
      (∀ u ∈ Icc a b, ContinuousAt (fun w ↦ f w t) u) := by
  obtain ⟨r, _, hsub⟩ := exists_interval_slice_of_Icc_ce hab hU_open hU_sub
  have hf_I : ContinuousOn (fun z ↦ f z t) (Ioo (a - r) (b + r)) :=
    hf_reg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz ↦ hsub hz)
  refine ⟨hf_I.mono fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    fun u hu ↦ hf_I.stronglyMeasurableAtFilter isOpen_Ioo u ⟨by linarith [hu.1],
      by linarith [hu.2]⟩,
    fun u hu ↦ hf_I.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], by linarith [hu.2]⟩)⟩

private lemma similarity_xStar_contDiffAt {δ q L0 Tm0 : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0) :
    let γ := similarityRoot hq hL0 hTm0
    let L : ℝ → ℝ := fun τ ↦ L0 * Real.sqrt τ
    let Tm : ℝ → ℝ := fun τ ↦ Tm0 * Real.sqrt τ
    let S : ℝ → ℝ := similarityStefanBoundary γ
    let xStar := stefanToBurgers δ (stefanCumulativeC L Tm S) (similarityStefanTemp q L0 γ) S
    ∀ τ, 0 < τ → ∀ y ∈ Icc 0 (S τ), ContDiffAt ℝ 3 (Function.uncurry xStar) (y, τ) := by
  intro γ L Tm S xStar τ hτ y hy
  have hyU : (y, τ) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ 0 < similarityTheta q L0 Tm0 γ p.1 p.2} :=
    ⟨hτ, similarityTheta_pos hq hL0 hTm0 hLT hτ hy⟩
  exact (contDiffOn_similarity_xStar hδ (y, τ) hyU).contDiffAt
    ((isOpen_similarityThetaPosDomain q L0 Tm0 γ).mem_nhds hyU)

/-- Exact vanishing of the corrected similarity auxiliary integrand `H(t)` (`\eqref{ache1}`). -/
theorem similarityEvolutionAuxCorrected_eq_zero {δ q L0 Tm0 : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0)
    (hJac : L0 * (L0 - Tm0) * similarityRoot hq hL0 hTm0 ^ 2 < Tm0 ^ 2) :
    let γ := similarityRoot hq hL0 hTm0
    let L : ℝ → ℝ := fun t ↦ L0 * Real.sqrt t; let Tm : ℝ → ℝ := fun t ↦ Tm0 * Real.sqrt t
    let S := similarityStefanBoundary γ
    let xStar := stefanToBurgers δ (stefanCumulativeC L Tm S) (similarityStefanTemp q L0 γ) S
    ∀ t, 0 < t → similarityEvolutionAuxCorrected δ L0 Tm0 γ
      (burgersToEvolutionPsi xStar S) (burgersLeftBoundary xStar)
      (burgersRightBoundary xStar S) t = 0 := by
  intro γ L Tm S xStar t ht
  let C := stefanCumulativeC L Tm S; let Ψ := burgersToEvolutionPsi xStar S
  let X0 := burgersLeftBoundary xStar; let X1 := burgersRightBoundary xStar S
  have hSim := similarity_stefan_to_burgers hδ hq hL0 hTm0 hLT
  have hC_lin := hSim.2.1; have hx_eq := hSim.2.2
  have hEvol := (theorem_4_5 zero_lt_one hδ hq hL0 hTm0 hLT hJac).1
  have hx_at : ∀ y ∈ Icc 0 (S t), ContDiffAt ℝ 2 (Function.uncurry xStar) (y, t) := fun y hy ↦
    (similarity_xStar_contDiffAt hδ hq hL0 hTm0 hLT t ht y hy).of_le (by norm_num)
  have hx_y_pos := similarity_x_y_pos hδ hq hL0 hTm0 hLT hJac
  have hΨ1_ne : Ψ (X1 t) t ≠ 0 :=
    hEvol.hΨ_nonzero t ht (X1 t) (right_mem_Icc.mpr (hEvol.hX_lt t ht).le)
  have hxy0 : deriv (fun z ↦ xStar z t) 0 = 1 / Ψ (X0 t) t := by
    dsimp only [Ψ, X0]; rw [burgersLeftBoundary_of_pos ht,
      burgersToEvolutionPsi_apply (hx_y_pos t ht) (left_mem_Icc.mpr (hSim.1.hS_pos t ht).le),
      one_div_one_div]
  have hxy1 : deriv (fun z ↦ xStar z t) (S t) = 1 / Ψ (X1 t) t := by
    dsimp only [Ψ, X1]; rw [burgersRightBoundary_of_pos ht,
      burgersToEvolutionPsi_apply (hx_y_pos t ht) (right_mem_Icc.mpr (hSim.1.hS_pos t ht).le),
      one_div_one_div]
  have hd_int := hasDerivAt_neg_delta_integral_xStar_of_at (L := L) (Tm := Tm) (C := C) ht hδ.ne'
    (hSim.1.hC_pos t ht).ne' (mul_ne_zero hL0.ne' (Real.sqrt_pos.mpr ht).ne') hΨ1_ne hx_at
    (hSim.1.hS_pos t ht) (hSim.1.hS_diff t ht) (fun y hy ↦ hSim.1.hburgers y t hy)
    (hSim.1.hbc_S_flux t ht) (hSim.1.hbc_S_val t ht) (burgersLeftBoundary_of_pos ht)
    (burgersRightBoundary_of_pos ht) hxy0 hxy1
  have hconst_int : ∀ τ, 0 < τ → -δ * ∫ σ in (0 : ℝ)..S τ, xStar σ τ =
      -δ * ∫ u in (0 : ℝ)..(2 * γ), similarityXStarParametric δ q L0 Tm0 γ u 1 := fun τ hτ ↦ by
    have hst : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
    have hscale_T : ∀ u : ℝ, similarityStefanTemp q L0 γ (Real.sqrt τ * u) τ =
        Real.sqrt τ * similarityStefanTemp q L0 γ u 1 := fun u ↦ by
      rw [similarityStefanTemp_eq_profile q L0 γ (Real.sqrt τ * u) hτ,
        similarityStefanTemp_eq_profile q L0 γ u zero_lt_one]
      simp only [Real.sqrt_one]
      rw [show Real.sqrt τ * u / (2 * Real.sqrt τ) = u / (2 * 1) by field_simp [hst]]; ring
    have hscale_Θ : ∀ u : ℝ, similarityTheta q L0 Tm0 γ (Real.sqrt τ * u) τ =
        τ * similarityTheta q L0 Tm0 γ u 1 := fun u ↦ by
      simp only [similarityTheta_def, Real.sqrt_one]
      rw [show Real.sqrt τ * u / (2 * Real.sqrt τ) = u / (2 * 1) by field_simp [hst],
        show (Real.sqrt τ * u) ^ 2 / (4 * τ) = u ^ 2 / (4 * 1) by
          rw [mul_pow, hsq]; field_simp [hτ.ne']]; ring
    have hscale_x : ∀ u : ℝ, similarityXStarParametric δ q L0 Tm0 γ (Real.sqrt τ * u) τ =
        (Real.sqrt τ)⁻¹ * similarityXStarParametric δ q L0 Tm0 γ u 1 := fun u ↦ by
      simp only [similarityXStarParametric_def]
      rw [hscale_T u, hscale_Θ u]
      have hsq' : τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ.le).symm
      rw [show τ * similarityTheta q L0 Tm0 γ u 1 =
        Real.sqrt τ * Real.sqrt τ * similarityTheta q L0 Tm0 γ u 1 by nth_rw 1 [hsq']]
      field_simp [hst]
    rw [intervalIntegral.integral_congr fun σ _ ↦ hx_eq σ τ hτ]
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun σ ↦ similarityXStarParametric δ q L0 Tm0 γ σ τ) (a := (0 : ℝ)) (b := 2 * γ) hst
    rw [mul_zero, show Real.sqrt τ * (2 * γ) = S τ by
      simp only [S, similarityStefanBoundary_def]; ring] at hsub
    have hmul : ∫ σ in (0 : ℝ)..S τ, similarityXStarParametric δ q L0 Tm0 γ σ τ =
        Real.sqrt τ * ∫ u in (0 : ℝ)..(2 * γ),
          similarityXStarParametric δ q L0 Tm0 γ (Real.sqrt τ * u) τ := by
      have h1 := congrArg (fun z ↦ Real.sqrt τ * z) hsub; dsimp only [smul_eq_mul] at h1
      rw [← mul_assoc, mul_inv_cancel₀ hst, one_mul] at h1; exact h1.symm
    rw [hmul, intervalIntegral.integral_congr fun u _ ↦ hscale_x u,
      intervalIntegral.integral_const_mul, ← mul_assoc (Real.sqrt τ), mul_inv_cancel₀ hst, one_mul]
  have hd_zero : HasDerivAt (fun τ ↦ -δ * ∫ σ in (0 : ℝ)..S τ, xStar σ τ) 0 t :=
    (hasDerivAt_const t _).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun τ hτ ↦ hconst_int τ hτ)
  have haux_zero : evolutionSourceAux δ L Tm C Ψ X0 X1 t = 0 := hd_int.unique hd_zero
  have hC_step : evolutionSourceAux δ L Tm C Ψ X0 X1 t =
      evolutionSourceAux δ L Tm (fun r ↦ γ * (L0 - Tm0) * r) Ψ X0 X1 t := by
    dsimp only [C]; simp only [evolutionSourceAux_def]; rw [hC_lin t ht]
  rw [← evolutionSourceAux_similarity_eq δ L0 Tm0 γ Ψ X0 X1 ht, ← hC_step, haux_zero]

/-- Counterexample refuting the literal `\eqref{c41}(ii)` equation `(4.21)(ii)` (`main.tex:505`)
for the parametric solution `(Ψ, X0*, X1*)` of `theorem_4_5`. -/
theorem printed_eq_4_21_bc_ii_counterexample {δ q L0 Tm0 : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0)
    (hJac : L0 * (L0 - Tm0) * similarityRoot hq hL0 hTm0 ^ 2 < Tm0 ^ 2) :
    let γ := similarityRoot hq hL0 hTm0
    let S := similarityStefanBoundary γ
    let C := stefanCumulativeC (fun t ↦ L0 * Real.sqrt t) (fun t ↦ Tm0 * Real.sqrt t) S
    let xStar := stefanToBurgers δ C (similarityStefanTemp q L0 γ) S
    let Ψ := burgersToEvolutionPsi xStar S; let X0 := burgersLeftBoundary xStar
    let X1 := burgersRightBoundary xStar S
    ∀ t, 0 < t →
      Real.exp (∫ τ in (0 : ℝ)..t, similarityEvolutionAuxCorrected δ L0 Tm0 γ Ψ X0 X1 τ) = 1 ∧
        1 / Ψ (X0 t) t - δ * X0 t ^ 2 ≠
          -q * Real.exp (∫ τ in (0 : ℝ)..t, similarityEvolutionAuxCorrected δ L0 Tm0 γ Ψ X0 X1 τ) /
            (δ * (γ * (L0 - Tm0) * t)) := by
  intro γ S C xStar Ψ X0 X1 t ht
  have hH_zero := similarityEvolutionAuxCorrected_eq_zero hδ hq hL0 hTm0 hLT hJac
  have hexp_one :
      Real.exp (∫ τ in (0 : ℝ)..t, similarityEvolutionAuxCorrected δ L0 Tm0 γ Ψ X0 X1 τ) = 1 := by
    have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t →
        similarityEvolutionAuxCorrected δ L0 Tm0 γ Ψ X0 X1 τ = 0 := by
      rw [uIoc_of_le ht.le]; exact Filter.Eventually.of_forall fun τ hτ ↦ hH_zero τ hτ.1
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero, Real.exp_zero]
  refine ⟨hexp_one, ?_⟩; rw [hexp_one, mul_one]
  have hSim := similarity_stefan_to_burgers hδ hq hL0 hTm0 hLT
  have hC_lin := hSim.2.1; have hx_y_pos := similarity_x_y_pos hδ hq hL0 hTm0 hLT hJac
  have hΘ_zero : hopfColePotential C (similarityStefanTemp q L0 γ) S 0 t = q * t := by
    dsimp only [C]; rw [hopfColePotential_def, hC_lin t ht, ← hopfColePotential_def,
      hopfColePotential_similarity_eq q L0 Tm0 γ 0 ht]
    exact similarityTheta_zero_eq (similarityRoot_pos hq hL0 hTm0) (similarityRoot_eq hq hL0 hTm0) t
  have hx_left : X0 t = xStar 0 t := burgersLeftBoundary_of_pos ht
  have hψ_left : 1 / Ψ (X0 t) t = deriv (fun z ↦ xStar z t) 0 := by
    dsimp only [Ψ]; rw [hx_left, burgersToEvolutionPsi_apply (hx_y_pos t ht)
      (left_mem_Icc.mpr (hSim.1.hS_pos t ht).le), one_div_one_div]
  have hΦ_eq : C t * Real.exp (-δ * ∫ σ in S t..0, xStar σ t) = q * t := by
    have hΦ_pos : ∀ y ∈ Icc 0 (S t), 0 < hopfColePotential C (similarityStefanTemp q L0 γ) S y t :=
      fun y hy ↦ by
        dsimp only [C]; rw [hopfColePotential_def, hC_lin t ht, ← hopfColePotential_def,
          hopfColePotential_similarity_eq q L0 Tm0 γ y ht]
        exact similarityTheta_pos hq hL0 hTm0 hLT ht hy
    obtain ⟨hx_cont, hx_meas, hx_cat⟩ := intervalIntegrable_cont_slice_ce (hSim.1.hS_pos t ht).le
      (isOpen_similarityThetaPosDomain q L0 Tm0 γ)
      (fun y hy ↦ ⟨ht, similarityTheta_pos hq hL0 hTm0 hLT ht hy⟩)
      ((contDiffOn_similarity_xStar hδ).of_le (by norm_num))
    have huIcc : uIcc (S t) 0 = Icc 0 (S t) := uIcc_of_ge (hSim.1.hS_pos t ht).le
    have hT_cont : Continuous (fun w ↦ similarityStefanTemp q L0 γ w t) :=
      (contDiff_space_of_contDiffOn (contDiffOn_similarityStefanTemp q L0 γ) ht).continuous
    have hT_eq : ∀ u ∈ uIcc (S t) 0, burgersToStefan δ C xStar S u t =
        similarityStefanTemp q L0 γ u t := fun u hu ↦
      burgersToStefan_stefanToBurgers hδ hT_cont.continuousOn
        (fun w _ ↦ hT_cont.stronglyMeasurableAtFilter volume (𝓝 w)) (fun w _ ↦ hT_cont.continuousAt)
        fun w hw ↦ hΦ_pos w (huIcc ▸ uIcc_subset_uIcc_left hu hw)
    have hΦ_inv := hopfColePotential_burgersToStefan (δ := δ) (C := C)
      (hx_cont.mono (huIcc ▸ subset_rfl)) (fun u hu ↦ hx_meas u (huIcc ▸ hu))
      (fun u hu ↦ hx_cat u (huIcc ▸ hu))
    simp only [hopfColePotential_def] at hΦ_inv hΘ_zero
    rw [intervalIntegral.integral_congr hT_eq] at hΦ_inv; linarith
  have hCne : C t ≠ 0 := (hSim.1.hC_pos t ht).ne'; have hqt : q * t ≠ 0 := mul_ne_zero hq.ne' ht.ne'
  have hexp_val : Real.exp (δ * ∫ σ in S t..0, xStar σ t) = C t / (q * t) := by
    have h1 : C t * (Real.exp (δ * ∫ σ in S t..0, xStar σ t))⁻¹ = q * t := by
      simpa [Real.exp_neg, mul_neg] using hΦ_eq
    rw [mul_inv_eq_iff_eq_mul₀ (Real.exp_ne_zero _)] at h1; rw [eq_div_iff hqt]; linarith
  have hbc0 : deriv (fun z ↦ xStar z t) 0 - δ * xStar 0 t ^ 2 =
      -q * Real.exp (δ * ∫ σ in S t..0, xStar σ t) / (δ * C t) := hSim.1.hbc_zero t ht
  have hLHS : 1 / Ψ (X0 t) t - δ * X0 t ^ 2 = -(1 / (δ * t)) := by
    rw [hψ_left, hx_left, hbc0, hexp_val]; field_simp [hδ.ne', hCne, ht.ne', hq.ne']
  rw [hLHS]; intro heq
  have hγ_pos : 0 < γ := similarityRoot_pos hq hL0 hTm0
  have hLT_pos : 0 < L0 - Tm0 := sub_pos.mpr hLT
  have hmul := congrArg (fun z ↦ z * (-δ * (γ * (L0 - Tm0) * t))) heq
  have h1 : -(1 / (δ * t)) * (-δ * (γ * (L0 - Tm0) * t)) = γ * (L0 - Tm0) := by
    field_simp [hδ.ne', ht.ne']
  have h2 : -q / (δ * (γ * (L0 - Tm0) * t)) * (-δ * (γ * (L0 - Tm0) * t)) = q := by
    field_simp [hδ.ne', hγ_pos.ne', hLT_pos.ne', ht.ne']
  rw [h1, h2] at hmul
  have hL0γ : L0 * γ < q := by linarith [(lt_div_iff₀ hL0).mp (similarityRoot_lt hq hL0 hTm0)]
  have hTmγ : 0 ≤ Tm0 * γ := mul_nonneg hTm0 hγ_pos.le; linarith

/-- Counterexample refuting integrability down to `t = 0` in `\eqref{c51}` (`(4.22)`,
`main.tex:509`). -/
theorem printed_eq_4_22_x0_integral_counterexample {δ q L0 Tm0 : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hLT : Tm0 < L0)
    (hJac : L0 * (L0 - Tm0) * similarityRoot hq hL0 hTm0 ^ 2 < Tm0 ^ 2) :
    let γ := similarityRoot hq hL0 hTm0
    let L : ℝ → ℝ := fun t ↦ L0 * Real.sqrt t; let Tm : ℝ → ℝ := fun t ↦ Tm0 * Real.sqrt t
    let S : ℝ → ℝ := similarityStefanBoundary γ; let C := stefanCumulativeC L Tm S
    let xStar := stefanToBurgers δ C (similarityStefanTemp q L0 γ) S
    let Ψ := burgersToEvolutionPsi xStar S; let X0 := burgersLeftBoundary xStar
    let g : ℝ → ℝ := fun τ ↦
      deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 + 2 * δ * (X0 τ / Ψ (X0 τ) τ)
    (∀ τ, 0 < τ → g τ = similarityC0 q L0 Tm0 γ / (2 * δ) * τ ^ (-(3 / 2 : ℝ))) ∧
      (∀ t, 0 < t → ¬ IntervalIntegrable g volume 0 t) ∧
      (∀ t, 0 < t → ∀ ε, 0 < ε → ε ≤ t →
        ∫ τ in ε..t, g τ =
          similarityC0 q L0 Tm0 γ / (δ * Real.sqrt ε) -
            similarityC0 q L0 Tm0 γ / (δ * Real.sqrt t)) ∧
      (∀ t, 0 < t → Tendsto (fun ε ↦ ∫ τ in ε..t, g τ) (𝓝[>] 0) Filter.atTop) := by
  intro γ L Tm S C xStar Ψ X0 g
  have hThm := theorem_4_5 zero_lt_one hδ hq hL0 hTm0 hLT hJac
  have hEvol := hThm.1; have hX0_eq := hThm.2.2.2.1
  have hC0_pos : 0 < similarityC0 q L0 Tm0 γ := by
    have hγ := similarityRoot_pos hq hL0 hTm0
    rw [similarityC0_eq_of_root hγ (similarityRoot_eq hq hL0 hTm0)]
    have hnum : 0 < q - L0 * γ := by linarith [(lt_div_iff₀ hL0).mp (similarityRoot_lt hq hL0 hTm0)]
    have hA_pos : 0 < similarityStefanCoeffA q L0 γ := by
      simp only [similarityStefanCoeffA_def]
      exact div_pos hnum (mul_pos (by positivity) (TauCeti.Real.erf_pos hγ))
    positivity
  have hX0_deriv : ∀ τ, 0 < τ →
      HasDerivAt X0 (-(similarityC0 q L0 Tm0 γ / (2 * δ) * τ ^ (-(3 / 2 : ℝ)))) τ := fun τ hτ ↦ by
    have hcongr : (fun r : ℝ ↦ (similarityC0 q L0 Tm0 γ / δ) * r ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 τ] X0 := by
      filter_upwards [Ioi_mem_nhds hτ] with r hr
      change _ = burgersLeftBoundary _ r; rw [hX0_eq r hr, Real.sqrt_eq_rpow, Real.rpow_neg hr.le]
      ring
    have hrpow : HasDerivAt (fun r : ℝ ↦ (similarityC0 q L0 Tm0 γ / δ) * r ^ (-(1 / 2 : ℝ)))
        ((similarityC0 q L0 Tm0 γ / δ) * (-(1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ) - 1))) τ :=
      (Real.hasStrictDerivAt_rpow_const (Or.inl hτ.ne')).hasDerivAt.const_mul _
    refine (hrpow.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) := by
    have hSim := similarity_stefan_to_burgers hδ hq hL0 hTm0 hLT
    have hx_y_pos := similarity_x_y_pos hδ hq hL0 hTm0 hLT hJac
    have hx_at := similarity_xStar_contDiffAt hδ hq hL0 hTm0 hLT
    have hcongr_gb : EqOn g (fun τ ↦ -(deriv (fun z ↦ deriv (fun w ↦ xStar w τ) z) 0 -
        2 * δ * xStar 0 τ * deriv (fun z ↦ xStar z τ) 0)) (Ioi (0 : ℝ)) := fun τ (hτ : 0 < τ) ↦ by
      have h0_mem : (0 : ℝ) ∈ Icc 0 (S τ) := left_mem_Icc.mpr (hSim.1.hS_pos τ hτ).le
      have hX0_at : X0 τ = xStar 0 τ := burgersLeftBoundary_of_pos hτ
      have hx0_mem : X0 τ ∈ Icc (xStar 0 τ) (xStar (S τ) τ) := by
        rw [hX0_at]
        have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 (S τ))
          (fun y hy ↦ (hSim.1.hx_y_diff τ hτ y hy).continuousAt.continuousWithinAt)
          (fun y hy ↦ hx_y_pos τ hτ y (interior_subset hy))
        exact left_mem_Icc.mpr (hm (left_mem_Icc.mpr (hSim.1.hS_pos τ hτ).le)
          (right_mem_Icc.mpr (hSim.1.hS_pos τ hτ).le) (hSim.1.hS_pos τ hτ)).le
      have hxy0 : Ψ (X0 τ) τ = 1 / deriv (fun z ↦ xStar z τ) 0 := by
        dsimp only [Ψ, X0]; rw [burgersLeftBoundary_of_pos hτ,
          burgersToEvolutionPsi_apply (hx_y_pos τ hτ) h0_mem]
      have hdΨ0 : deriv (fun z ↦ Ψ z τ) (X0 τ) =
          -deriv (fun z ↦ deriv (fun w ↦ xStar w τ) z) 0 * Ψ (X0 τ) τ ^ 3 := by
        have hSτ := hSim.1.hS_pos τ hτ; have hpos := hx_y_pos τ hτ
        obtain ⟨hy_mem, _⟩ :=
          spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S) hSτ.le hpos hx0_mem
        set y₀ := spatialInvOn xStar (fun _ ↦ 0) S (X0 τ) τ
        have hy₀_eq : y₀ = 0 := by
          dsimp only [y₀]; rw [hX0_at]; exact spatialInvOn_left_inv hpos h0_mem
        have hd_inv := hasDerivAt_spatialInvOn_space_of_at (a := fun _ ↦ 0) (b := S) hSτ.le
          (fun u hu ↦ contDiffAt_space ((hx_at τ hτ u hu).of_le (by norm_num))) hpos hx0_mem
        have hd_comp := (hasDerivAt_space_of_at
          ((contDiffAt_partial_space (n := 2) (hx_at τ hτ y₀ hy_mem)).of_le one_le_two)).comp
          (X0 τ) hd_inv
        have hinv := hd_comp.inv (hpos y₀ hy_mem).ne'
        have heqΨ : (fun z ↦ Ψ z τ) =
            ((fun z ↦ deriv (fun w ↦ xStar w τ) z) ∘
              fun z ↦ spatialInvOn xStar (fun _ ↦ 0) S z τ)⁻¹ := by
          ext z; simp only [Ψ, burgersToEvolutionPsi_def, Pi.inv_apply, Function.comp_apply,
            one_div]
        rw [← heqΨ] at hinv
        have hinv_deriv : HasDerivAt (fun z ↦ Ψ z τ)
            (-deriv (fun z ↦ deriv (fun w ↦ xStar w τ) z) y₀ *
              (deriv (fun z ↦ xStar z τ) y₀)⁻¹ ^ 3) (X0 τ) := by
          refine hinv.congr_deriv ?_
          change -(deriv (fun z ↦ deriv (fun w ↦ xStar w τ) z) y₀ *
              (1 / deriv (fun w ↦ xStar w τ) y₀)) / deriv (fun w ↦ xStar w τ) y₀ ^ 2 = _
          field_simp [(hpos y₀ hy_mem).ne']
        rw [hinv_deriv.deriv, hy₀_eq, hxy0]; ring
      have h1_ne : (1 / deriv (fun z ↦ xStar z τ) 0) ^ 3 ≠ 0 :=
        pow_ne_zero 3 (one_div_ne_zero (hx_y_pos τ hτ 0 h0_mem).ne')
      dsimp only [g]; rw [hdΨ0, hxy0, hX0_at, mul_div_cancel_right₀ _ h1_ne,
        div_div_eq_mul_div, div_one]; ring
    refine ContinuousOn.congr ?_ hcongr_gb
    intro τ (hτ : 0 < τ)
    have h03 := hx_at τ hτ 0 (left_mem_Icc.mpr (hSim.1.hS_pos τ hτ).le)
    have hxy2 := contDiffAt_partial_space (n := 2) h03
    have hc0 := ((h03.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp τ
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
    have hc1 :=
      ((hxy2.of_le one_le_two).comp τ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
    have hc2 := ((contDiffAt_partial_space (n := 1) hxy2).comp τ
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
    exact (hc2.sub ((continuousAt_const.mul hc0).mul hc1)).neg.continuousWithinAt
  have hg_eq : ∀ τ, 0 < τ → g τ = similarityC0 q L0 Tm0 γ / (2 * δ) * τ ^ (-(3 / 2 : ℝ)) := by
    intro τ hτ
    have hd_int : HasDerivAt (fun r ↦ -∫ s in (1 : ℝ)..r, g s) (-g τ) τ :=
      (intervalIntegral.integral_hasDerivAt_right (hg_cont.mono fun s (hs : s ∈ uIcc (1 : ℝ) τ) ↦
          lt_of_lt_of_le (lt_min zero_lt_one hτ) hs.1).intervalIntegrable
        (hg_cont.stronglyMeasurableAtFilter isOpen_Ioi τ hτ)
        (hg_cont.continuousAt (isOpen_Ioi.mem_nhds hτ))).neg
    have hd_X0' : HasDerivAt X0 (-g τ) τ := by
      refine (hd_int.const_add (X0 1)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hτ] with r hr
      change X0 r = X0 1 + -∫ s in (1 : ℝ)..r, g s; linarith [hEvol.hX0_int r hr]
    linarith [(hX0_deriv τ hτ).unique hd_X0']
  have h_sub_formula : ∀ {t ε : ℝ}, 0 < t → 0 < ε → ε ≤ t →
      ∫ τ in ε..t, g τ = similarityC0 q L0 Tm0 γ / (δ * Real.sqrt ε) -
          similarityC0 q L0 Tm0 γ / (δ * Real.sqrt t) := fun {t ε} ht hε hεt ↦ by
    have h_int : IntervalIntegrable g volume ε t := (hg_cont.mono fun τ (hτ : τ ∈ uIcc ε t) ↦
      lt_of_lt_of_le (lt_min hε ht) hτ.1).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ (hτ : τ ∈ uIcc ε t) ↦ hX0_deriv τ (lt_of_lt_of_le (lt_min hε ht) hτ.1))
      (h_int.neg.congr (fun τ (hτ : τ ∈ uIoc ε t) ↦ by
        rw [uIoc_of_le hεt] at hτ; change -g τ = _; rw [hg_eq τ (hε.trans hτ.1)]))
    rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_congr
      (fun τ (hτ : τ ∈ uIcc ε t) ↦ hg_eq τ (lt_of_lt_of_le (lt_min hε ht) hτ.1))] at hftc
    have hX0t : X0 t = similarityC0 q L0 Tm0 γ / (δ * Real.sqrt t) := hX0_eq t ht
    have hX0e : X0 ε = similarityC0 q L0 Tm0 γ / (δ * Real.sqrt ε) := hX0_eq ε hε
    linarith
  refine ⟨hg_eq, ?_, fun t ht ε hε hεt ↦ h_sub_formula ht hε hεt, ?_⟩
  · intro t ht h_int
    have hpow_int : IntegrableOn (fun τ : ℝ ↦ τ ^ (-(3 / 2 : ℝ))) (Ioo (0 : ℝ) t) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
      refine (h_int.const_mul (2 * δ / similarityC0 q L0 Tm0 γ)).congr fun τ hτ ↦ ?_
      rw [uIoc_of_le ht.le] at hτ; rw [hg_eq τ hτ.1]; field_simp [hδ.ne', hC0_pos.ne']
    have h_iff := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mp hpow_int; norm_num at h_iff
  · intro t ht
    have hsqrt_tendsto : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
      have hsc := Real.continuous_sqrt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
      rw [ContinuousWithinAt, Real.sqrt_zero] at hsc
      exact tendsto_nhdsWithin_iff.mpr
        ⟨hsc, eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ Real.sqrt_pos.mpr hr⟩
    have hinv_tendsto : Tendsto (fun ε : ℝ ↦ (similarityC0 q L0 Tm0 γ / δ) * (Real.sqrt ε)⁻¹)
          (𝓝[>] 0) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (div_pos hC0_pos hδ)
        (tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto)
    have hsub_tendsto : Tendsto (fun ε : ℝ ↦ (similarityC0 q L0 Tm0 γ / δ) * (Real.sqrt ε)⁻¹ -
        similarityC0 q L0 Tm0 γ / (δ * Real.sqrt t)) (𝓝[>] 0) Filter.atTop := by
      rw [Filter.tendsto_atTop] at hinv_tendsto ⊢
      exact fun b ↦ (hinv_tendsto (b + similarityC0 q L0 Tm0 γ / (δ * Real.sqrt t))).mono
        fun _ hε ↦ by linarith
    refine hsub_tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε; rw [h_sub_formula ht hε.1 hε.2.le]; ring

private lemma erf_ge_one_half_at_one : (1 / 2 : ℝ) ≤ TauCeti.Real.erf 1 := by
  rw [TauCeti.Real.erf_def]
  have hπ_lt : Real.sqrt Real.pi < 2 := (Real.sqrt_lt_sqrt Real.pi_pos.le
    (by linarith [Real.pi_lt_four])).trans_eq (Real.sqrt_sq (by norm_num))
  have hexp_13 : (1 / 3 : ℝ) < Real.exp (-1 : ℝ) := by
    rw [Real.exp_neg]; exact (one_div_lt_one_div_of_lt (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_three])).trans_eq (inv_eq_one_div _).symm
  have h34 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) ^ 2)]
  have hint_exp : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume a b :=
    fun a b ↦ (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable a b
  have hA : (3 / 8 : ℝ) ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-t ^ 2) := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      intervalIntegrable_const (hint_exp 0 (1 / 2)) fun t (ht : t ∈ Icc 0 (1 / 2)) ↦
        h34.trans (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h; linarith
  have hB : (1 / 6 : ℝ) ≤ ∫ t in (1 / 2 : ℝ)..1, Real.exp (-t ^ 2) := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
      intervalIntegrable_const (hint_exp (1 / 2) 1) fun t (ht : t ∈ Icc (1 / 2) 1) ↦
        hexp_13.le.trans (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint_exp 0 (1 / 2))
    (hint_exp (1 / 2) 1)
  have hfac : 1 < 2 / Real.sqrt Real.pi := by
    rw [one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)]; exact hπ_lt
  have hmul := mul_le_mul hfac.le (by linarith : (13 : ℝ) / 24 ≤
    ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2))
    (by norm_num) (by positivity)
  linarith

/-- Counterexample refuting unconstrained boundary ordering `X0*(t) < X1*(t)` and Jacobian
invertibility `similarityJacobianDenom > 0` in Theorem 4.5 (`main.tex:499–535`) when the sharp
condition `L0 * (L0 - Tm0) * γ^2 < Tm0^2` fails. -/
theorem theorem_4_5_order_and_invertibility_counterexample :
    (let γ := similarityRoot (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (le_refl 0)
     ∀ {δ t : ℝ}, 0 < δ → 0 < t →
      similarityX1 δ 2 0 γ t < similarityX0 δ 1 2 0 γ t ∧
        similarityJacobianDenom 1 2 0 γ (similarityStefanBoundary γ t) t < 0) ∧
    (let γ := similarityRoot (by norm_num : (0 : ℝ) < 40) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) ≤ 1)
     1 < γ ∧ γ < 2 ∧ ∀ {δ t : ℝ}, 0 < δ → 0 < t →
        similarityX1 δ 2 1 γ t < similarityX0 δ 40 2 1 γ t ∧
          0 < similarityJacobianDenom 40 2 1 γ 0 t ∧
          similarityJacobianDenom 40 2 1 γ (similarityStefanBoundary γ t) t < 0 ∧
          ∃ y0 ∈ Ioo 0 (similarityStefanBoundary γ t),
            similarityJacobianDenom 40 2 1 γ y0 t = 0) := by
  refine ⟨?_, ?_⟩
  · intro γ δ t hδ ht
    have hγ := similarityRoot_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) le_rfl
    have hγ_lt := similarityRoot_lt (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) le_rfl
    have hC0_pos : 0 < similarityC0 1 2 0 γ := by
      rw [similarityC0_eq_of_root hγ (similarityRoot_eq (by norm_num) (by norm_num) le_rfl)]
      have hA_pos : 0 < similarityStefanCoeffA 1 2 γ := by
        simp only [similarityStefanCoeffA_def]
        exact div_pos (by linarith) (mul_pos (by positivity) (TauCeti.Real.erf_pos hγ))
      positivity
    have hX1_zero : similarityX1 δ 2 0 γ t = 0 := by simp [similarityX1_def]
    have hX0_pos : 0 < similarityX0 δ 1 2 0 γ t := by
      rw [similarityX0_eq δ 1 2 0 γ ht]; exact div_pos hC0_pos (mul_pos hδ (Real.sqrt_pos.mpr ht))
    refine ⟨by linarith, ?_⟩
    rw [similarityJacobianDenom_scale 1 2 0 γ (similarityStefanBoundary γ t) ht]
    have hdiv : similarityStefanBoundary γ t / Real.sqrt t = 2 * γ := by
      simp only [similarityStefanBoundary_def]; field_simp [(Real.sqrt_pos.mpr ht).ne']
    rw [hdiv, similarityJacobianDenom_def,
      similarityJacobianDenom_unit_at_boundary (by norm_num) (by norm_num) le_rfl]
    exact mul_neg_of_pos_of_neg ht (by nlinarith [sq_pos_of_pos hγ])
  · intro γ
    have hγ := similarityRoot_pos (by norm_num : (0 : ℝ) < 40) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) ≤ 1)
    have hGF := similarityRoot_eq (by norm_num : (0 : ℝ) < 40) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) ≤ 1)
    have hmono : StrictMonoOn (fun x ↦ transcendentalF 2 1 x - transcendentalG 40 2 x) (Ici 0) :=
      fun x hx y hy hxy ↦ sub_lt_sub
        (transcendentalF_strictMonoOn (by norm_num) (by norm_num) hx hy hxy)
        (transcendentalG_strictAnti 40 (by norm_num) hxy)
    have h_one : transcendentalF 2 1 1 < transcendentalG 40 2 1 := by
      simp only [transcendentalF_def, transcendentalG_def]
      have hπ : Real.sqrt Real.pi < 2 := (Real.sqrt_lt_sqrt Real.pi_pos.le
        (by linarith [Real.pi_lt_four])).trans_eq (Real.sqrt_sq (by norm_num))
      have ha : (1 / 2 + 2 * (1 : ℝ) ^ 2) * Real.exp ((1 : ℝ) ^ 2) < 5 / 2 * 3 := by
        norm_num; nlinarith [Real.exp_one_lt_three]
      have hc : Real.sqrt Real.pi * TauCeti.Real.erf 1 < 2 := by
        nlinarith [TauCeti.Real.erf_lt_one 1, Real.sqrt_pos.mpr Real.pi_pos,
          TauCeti.Real.erf_pos (by norm_num : (0 : ℝ) < 1)]
      have hb : 0 ≤ Real.sqrt Real.pi * TauCeti.Real.erf 1 :=
        mul_nonneg (by positivity) (TauCeti.Real.erf_nonneg (by norm_num))
      nlinarith [Real.exp_pos (1 : ℝ)]
    have h_two : transcendentalG 40 2 2 < transcendentalF 2 1 2 := by
      simp only [transcendentalF_def, transcendentalG_def]
      have hexp4 : (16 : ℝ) < Real.exp ((2 : ℝ) ^ 2) := by
        have h4 : Real.exp ((2 : ℝ) ^ 2) = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        have hs1 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith [Real.exp_one_gt_two]
        nlinarith
      have hπ : (3 : ℝ) / 2 < Real.sqrt Real.pi :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)).symm.trans_lt
          (Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith [Real.pi_gt_three]))
      have herf2 : (1 / 2 : ℝ) ≤ TauCeti.Real.erf 2 :=
        erf_ge_one_half_at_one.trans (TauCeti.Real.strictMono_erf (by norm_num)).le
      have h1 : (136 : ℝ) < (1 / 2 + 2 * (2 : ℝ) ^ 2) * Real.exp ((2 : ℝ) ^ 2) :=
        (by norm_num : (136 : ℝ) = (1 / 2 + 2 * (2 : ℝ) ^ 2) * 16).trans_lt
          (mul_lt_mul_of_pos_left hexp4 (by norm_num))
      have h2 : (3 : ℝ) / 4 < Real.sqrt Real.pi * TauCeti.Real.erf 2 := by nlinarith
      nlinarith
    have hγ_gt : 1 < γ := by
      by_contra hle; push Not at hle; linarith [hmono.monotoneOn hγ.le (by norm_num) hle]
    have hγ_lt : γ < 2 := by
      by_contra hge; push Not at hge; linarith [hmono.monotoneOn (by norm_num) hγ.le hge]
    refine ⟨hγ_gt, hγ_lt, fun {δ t} hδ ht ↦ ?_⟩
    have h_sqrt_pi_lt : Real.sqrt Real.pi < 9 / 5 := (Real.sqrt_lt_sqrt Real.pi_pos.le
      (by linarith [Real.pi_lt_d2])).trans_eq (Real.sqrt_sq (by norm_num))
    have hA_gt : (20 : ℝ) < similarityStefanCoeffA 40 2 γ := by
      simp only [similarityStefanCoeffA_def]
      have herf_pos : 0 < Real.sqrt Real.pi * TauCeti.Real.erf γ :=
        mul_pos (by positivity) (TauCeti.Real.erf_pos hγ)
      have herf_lt : Real.sqrt Real.pi * TauCeti.Real.erf γ < 9 / 5 := by
        nlinarith [TauCeti.Real.erf_lt_one γ, Real.sqrt_pos.mpr Real.pi_pos]
      rw [lt_div_iff₀ herf_pos]; nlinarith
    have hC0_gt : (1 : ℝ) < similarityC0 40 2 1 γ := by
      rw [similarityC0_eq_of_root hγ hGF]; linarith
    have hC1_lt : similarityC1 2 1 γ < (1 : ℝ) := by
      simp only [similarityC1_def]; rw [div_lt_one (by linarith)]; linarith
    have hX_ord : similarityX1 δ 2 1 γ t < similarityX0 δ 40 2 1 γ t := by
      rw [similarityX1_eq, similarityX0_eq δ 40 2 1 γ ht]
      exact div_lt_div_of_pos_right (hC1_lt.trans hC0_gt) (mul_pos hδ (Real.sqrt_pos.mpr ht))
    have hD_zero : 0 < similarityJacobianDenom 40 2 1 γ 0 t := by
      rw [similarityJacobianDenom_scale 40 2 1 γ 0 ht, zero_div]
      refine mul_pos ht ?_; simp only [similarityJacobianDenom_def]
      rw [deriv_similarityStefanTemp_y 40 2 γ 0 zero_lt_one, zero_div, deriv_similarityProfile,
        TauCeti.Real.erf_zero, mul_zero, mul_zero, zero_add,
        similarityTheta_zero_eq hγ hGF 1, remark_4_4_fixedFaceTemp 40 2 γ 1, Real.sqrt_one, mul_one]
      have hA_eq : 2 * (40 - 2 * γ) / (Real.sqrt Real.pi * TauCeti.Real.erf γ) =
          2 * similarityStefanCoeffA 40 2 γ := by simp only [similarityStefanCoeffA_def]; ring
      rw [hA_eq]; nlinarith
    have hD_end : similarityJacobianDenom 40 2 1 γ (similarityStefanBoundary γ t) t < 0 := by
      rw [similarityJacobianDenom_scale 40 2 1 γ (similarityStefanBoundary γ t) ht]
      have hdiv : similarityStefanBoundary γ t / Real.sqrt t = 2 * γ := by
        simp only [similarityStefanBoundary_def]; field_simp [(Real.sqrt_pos.mpr ht).ne']
      rw [hdiv, similarityJacobianDenom_def,
        similarityJacobianDenom_unit_at_boundary (by norm_num) (by norm_num) (by norm_num)]
      exact mul_neg_of_pos_of_neg ht (by nlinarith)
    have hS_pos : 0 < similarityStefanBoundary γ t := by
      simp only [similarityStefanBoundary_def]; positivity
    have hD_cont : Continuous (fun y ↦ similarityJacobianDenom 40 2 1 γ y t) := by
      have heq_f : (fun y ↦ similarityJacobianDenom 40 2 1 γ y t) =
          fun y ↦ (similarityStefanCoeffA 40 2 γ *
              (Real.sqrt Real.pi * TauCeti.Real.erf (y / (2 * Real.sqrt t))) - 40) *
            similarityTheta 40 2 1 γ y t + similarityStefanTemp 40 2 γ y t ^ 2 := by
        ext y; simp only [similarityJacobianDenom_def]
        rw [deriv_similarityStefanTemp_y 40 2 γ y ht, deriv_similarityProfile]; ring
      rw [heq_f]
      exact (((continuous_const.mul (continuous_const.mul
        (TauCeti.Real.continuous_erf.comp (continuous_id.div_const _)))).sub continuous_const).mul
        (contDiff_space_of_contDiffOn (contDiffOn_similarityTheta 40 2 1 γ) ht).continuous).add
        ((contDiff_space_of_contDiffOn (contDiffOn_similarityStefanTemp 40 2 γ)
          ht).continuous.pow 2)
    obtain ⟨y0, hy0_mem, hy0_eq⟩ := intermediate_value_Icc' hS_pos.le hD_cont.continuousOn
      (⟨hD_end.le, hD_zero.le⟩ : (0 : ℝ) ∈ Icc _ _)
    refine ⟨hX_ord, hD_zero, hD_end, y0,
      ⟨lt_of_le_of_ne hy0_mem.1 (fun h ↦ by rw [← h] at hy0_eq; linarith),
       lt_of_le_of_ne hy0_mem.2 (fun h ↦ by rw [h] at hy0_eq; linarith)⟩, hy0_eq⟩

private lemma sqrt_pi_mul_erf_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt Real.pi * TauCeti.Real.erf x ≤ 2 * x := by
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [TauCeti.Real.erf_def, show Real.sqrt Real.pi * (2 / Real.sqrt Real.pi *
      ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) = 2 * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) by
    field_simp [hπ]]
  have hint_le := intervalIntegral.integral_mono_on hx
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 x)
    (intervalIntegrable_const (μ := volume)) fun _ _ ↦ Real.exp_le_one_iff.mpr (by nlinarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hint_le; linarith

private lemma similarityRoot_1_2_1_bounds :
    let γ := similarityRoot (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) ≤ 1)
    1 / 4 < γ ∧ γ < 1 / 3 := by
  intro γ
  have hγ : 0 < γ := similarityRoot_pos (by norm_num) (by norm_num) (by norm_num)
  have hGF := similarityRoot_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1)
  have hmono : StrictMonoOn (fun x ↦ transcendentalF 2 1 x - transcendentalG 1 2 x) (Ici 0) :=
    fun x hx y hy hxy ↦ sub_lt_sub
      (transcendentalF_strictMonoOn (by norm_num) (by norm_num) hx hy hxy)
      (transcendentalG_strictAnti 1 (by norm_num) hxy)
  have h14 : transcendentalF 2 1 (1 / 4) < transcendentalG 1 2 (1 / 4) := by
    simp only [transcendentalF_def, transcendentalG_def]
    have h2 : (15 : ℝ) / 16 < (Real.exp ((1 / 4 : ℝ) ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_lt_exp (by norm_num : -((1 / 4 : ℝ) ^ 2) ≠ 0)]
    have hexp_ub : Real.exp ((1 / 4 : ℝ) ^ 2) < 16 / 15 := by
      have h3 := (inv_lt_inv₀ (inv_pos.mpr (Real.exp_pos _)) (by norm_num)).mpr h2
      rw [inv_inv] at h3; linarith
    have herf_ub := sqrt_pi_mul_erf_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have herf_nonneg : 0 ≤ Real.sqrt Real.pi * TauCeti.Real.erf (1 / 4) :=
      mul_nonneg (by positivity) (TauCeti.Real.erf_nonneg (by norm_num))
    nlinarith [Real.exp_pos ((1 / 4 : ℝ) ^ 2)]
  have h13 : transcendentalG 1 2 (1 / 3) < transcendentalF 2 1 (1 / 3) := by
    simp only [transcendentalF_def, transcendentalG_def]
    have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
    have hexp_lb : (10 : ℝ) / 9 < Real.exp ((1 / 3 : ℝ) ^ 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : ((1 / 3 : ℝ) ^ 2) ≠ 0)]
    have hexp_89 : (8 : ℝ) / 9 < Real.exp (-(1 / 9 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 9 : ℝ) ≠ 0)]
    have hint_ge := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (intervalIntegrable_const (μ := volume))
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 (1 / 3))
      fun t ht ↦ le_trans hexp_89.le (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_ge
    have herf_lb : (16 : ℝ) / 27 ≤ Real.sqrt Real.pi * TauCeti.Real.erf (1 / 3) := by
      rw [TauCeti.Real.erf_def, show Real.sqrt Real.pi * (2 / Real.sqrt Real.pi *
          ∫ t in (0 : ℝ)..(1 / 3 : ℝ), Real.exp (-t ^ 2)) =
          2 * ∫ t in (0 : ℝ)..(1 / 3 : ℝ), Real.exp (-t ^ 2) by field_simp [hπ]]
      linarith
    nlinarith [Real.exp_pos ((1 / 3 : ℝ) ^ 2)]
  exact ⟨by by_contra hle; push Not at hle; linarith [hmono.monotoneOn hγ.le (by norm_num) hle],
    by by_contra hge; push Not at hge; linarith [hmono.monotoneOn (by norm_num) hγ.le hge]⟩

/-- Intended-domain non-vacuity witness for the complete three-problem chain on `q = 1, L0 = 2`,
`Tm0 = 1, δ = 1, t0 = 1`, including `C^3` / `C^2` open-neighborhood regularity and impossibility
of `IsEvolutionSourceSolution`. -/
theorem nonvacuous_full_chain_similarity :
    ∃ (L Tm C : ℝ → ℝ) (T xStar Ψ : ℝ → ℝ → ℝ) (S X0 X1 : ℝ → ℝ),
      IsStefanSolution 1 L Tm T S ∧ IsBurgersMovingBoundarySolution 1 1 L Tm C xStar S ∧
      IsEvolutionSourceSolutionFrom 1 1 1 L Tm C Ψ X0 X1 ∧
      ¬ IsEvolutionSourceSolution 1 1 L Tm C Ψ X0 X1 ∧
      (∀ t, 0 < t → 0 < S t) ∧ (∀ t, 0 < t → 0 < C t) ∧
      (∀ t, 0 < t → X0 t < X1 t) ∧
      (∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), 0 < Ψ xStarVal t) ∧
      (∃ U : Set (ℝ × ℝ), IsOpen U ∧
        (∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), (y, t) ∈ U) ∧
        ContDiffOn ℝ 3 (Function.uncurry xStar) U) ∧
      (∃ V : Set (ℝ × ℝ), IsOpen V ∧
        (∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), (xStarVal, t) ∈ V) ∧
        ContDiffOn ℝ 2 (Function.uncurry Ψ) V) := by
  have ht0 : (0 : ℝ) < 1 := zero_lt_one; have hq : (0 : ℝ) < 1 := zero_lt_one
  have hL0 : (0 : ℝ) < 2 := two_pos; have hTm0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hLT : (1 : ℝ) < 2 := one_lt_two; have hδ : (0 : ℝ) < 1 := zero_lt_one
  set γ := similarityRoot hq hL0 hTm0
  have hJac : (2 : ℝ) * (2 - 1) * γ ^ 2 < 1 ^ 2 := by
    have ⟨_, hγ_lt⟩ := similarityRoot_1_2_1_bounds
    have hγ_pos : 0 < γ := similarityRoot_pos hq hL0 hTm0; nlinarith
  have hStefan := theorem_4_1_existence hq hL0 hTm0
  have hSim := similarity_stefan_to_burgers hδ hq hL0 hTm0 hLT
  have hThm := theorem_4_5 ht0 hδ hq hL0 hTm0 hLT hJac
  have hBurgers := hSim.1; have hEvol := hThm.1
  let L : ℝ → ℝ := fun t ↦ 2 * Real.sqrt t; let Tm : ℝ → ℝ := fun t ↦ 1 * Real.sqrt t
  let S : ℝ → ℝ := similarityStefanBoundary γ; let C := stefanCumulativeC L Tm S
  let xStar := stefanToBurgers 1 C (similarityStefanTemp 1 2 γ) S
  let Ψ := burgersToEvolutionPsi xStar S
  let X0 := burgersLeftBoundary xStar; let X1 := burgersRightBoundary xStar S
  have hx_y_pos := similarity_x_y_pos hδ hq hL0 hTm0 hLT hJac
  have hU_sub : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t),
      (y, t) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ 0 < similarityTheta 1 2 1 γ p.1 p.2} :=
    fun t ht y hy ↦ ⟨ht, similarityTheta_pos hq hL0 hTm0 hLT ht hy⟩
  have hx_reg3 : ContDiffOn ℝ 3 (Function.uncurry xStar)
      {p : ℝ × ℝ | 0 < p.2 ∧ 0 < similarityTheta 1 2 1 γ p.1 p.2} :=
    contDiffOn_similarity_xStar hδ
  have hNotZero : ¬ IsEvolutionSourceSolution 1 1 L Tm C Ψ X0 X1 :=
    not_isEvolutionSourceSolution_of_burgers_on hBurgers (isOpen_similarityThetaPosDomain 1 2 1 γ)
      hU_sub (hx_reg3.of_le (by norm_num)) hx_y_pos
  have hΨ_pos : ∀ t, 0 < t → ∀ xStarVal ∈ Icc (X0 t) (X1 t), 0 < Ψ xStarVal t := by
    intro t ht xStarVal hx; dsimp only [Ψ]; rw [burgersToEvolutionPsi_def]
    obtain ⟨hy_mem, _⟩ := spatialInvOn_mem_and_apply (a := fun _ ↦ 0) (b := S)
      (hStefan.hS_pos t ht).le (hx_y_pos t ht) (by
        change xStarVal ∈ Icc (burgersLeftBoundary xStar t) (burgersRightBoundary xStar S t) at hx
        rwa [burgersLeftBoundary_of_pos ht, burgersRightBoundary_of_pos ht] at hx)
    exact one_div_pos.mpr (hx_y_pos t ht _ hy_mem)
  have hΨ_reg2 := contDiffOn_burgersToEvolutionPsi_of_on hStefan.hS_pos
    (contDiffOn_similarityStefanBoundary γ) (isOpen_similarityThetaPosDomain 1 2 1 γ)
    hU_sub hx_reg3 hx_y_pos
  exact ⟨L, Tm, C, similarityStefanTemp 1 2 γ, xStar, Ψ, S, X0, X1,
    hStefan, hBurgers, hEvol, hNotZero, hStefan.hS_pos, hBurgers.hC_pos, hEvol.hX_lt, hΨ_pos,
    ⟨_, isOpen_similarityThetaPosDomain 1 2 1 γ, hU_sub, hx_reg3⟩, hΨ_reg2⟩

end Papers.arxiv_2207_08907
