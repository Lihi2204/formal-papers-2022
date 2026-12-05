/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Formalization of "Convergence rate of the (1+1)-evolution strategy on locally strongly
convex functions with lipschitz continuous gradient" (arXiv:2209.12467, CC BY 4.0) by
Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma,
   Youhei Akimoto, "Convergence rate of the (1+1)-evolution strategy on locally strongly convex
   functions with lipschitz continuous gradient", arXiv:2209.12467 (v1),
   https://arxiv.org/abs/2209.12467, DOI: https://doi.org/10.1109/TEVC.2023.3266955. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12467.Defs
public import Papers.arxiv_2209_12467.BasicProperties
public import Papers.arxiv_2209_12467.FirstOrderBounds

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Success Probability Bounds and Step-Size Regimes for the (1+1)-ES

Formalizes Section III.C (`subsec:Success probability`, L849–1104) and Appendix E
(`apdx:lemma:successprobability`, `apdx:cor:successprobability`, `apdx:lemma:cases`, L2839–3370) of
Morinaga, Fukuchi, Sakuma, and Akimoto (`arXiv:2209.12467v1`): Lemma 4 (`lemma:successprobability`)
and strict variants, Corollary 2 (`cor:successprobability`) with monotonicity and uniform `supVStd`
bounds, and Lemma 5 (`lemma:cases`).

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

/-! ### Definitions of Success Probability, Normalized Step-Size, and Threshold Functions -/

/-- One-step success probability `Pr[f(m + σ z) ≤ f(m)]` under `z ~ 𝒩(0, I_d)` (Eq. 18, L853). -/
noncomputable def successProb {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) : ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | f (θ.1 + esSigma θ • z) ≤ f θ.1}

/-- Definitional equation for `successProb`. -/
lemma successProb_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) :
    successProb f θ =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | f (θ.1 + esSigma θ • z) ≤ f θ.1} := by rfl

/-- Normalized step-size `σ̄ = σ · 𝔼[𝒬_z(θ)] / ‖∇ f(m)‖` (Lemma 4, L862). -/
noncomputable def normSigma {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) : ℝ :=
  esSigma θ * meanQ f θ / ‖gradient f θ.1‖

/-- Definitional equation for `normSigma`. -/
lemma normSigma_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) :
    normSigma f θ = esSigma θ * meanQ f θ / ‖gradient f θ.1‖ := by rfl

/-- Parametric upper-regime threshold `B_θ^high(q; ε)` (Eq. `eq:b_high_q_e`, L3040). -/
noncomputable def bHighEps {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d)
    (q ε : ℝ) : ℝ :=
  2 * stdNormalInvCdf (1 - (q + (1 / ε ^ 2) * vStd f θ)) / (1 + ε)

/-- Definitional equation for `bHighEps`. -/
lemma bHighEps_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) (q ε : ℝ) :
    bHighEps f θ q ε =
      2 * stdNormalInvCdf (1 - (q + (1 / ε ^ 2) * vStd f θ)) / (1 + ε) := by rfl

/-- State-dependent small-step threshold `B_θ^high(q)` (Corollary 2, Eq. `eq:cor:b_high`, L895). -/
noncomputable def bHigh {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) (q : ℝ) : ℝ :=
  sSup ((fun ε ↦ bHighEps f θ q ε) '' Set.Ioi (√(2 / (1 - 2 * q) * vStd f θ)))

/-- Definitional equation for `bHigh`. -/
lemma bHigh_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) (q : ℝ) :
    bHigh f θ q =
      sSup ((fun ε ↦ bHighEps f θ q ε) '' Set.Ioi (√(2 / (1 - 2 * q) * vStd f θ))) := by rfl

/-- Parametric lower-regime threshold `B_θ^low(q; ε)` (Eq. `eq:b_low_q_e`, L3124). -/
noncomputable def bLowEps {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d)
    (q ε : ℝ) : ℝ :=
  2 * stdNormalInvCdf (1 - (q - (1 / ε ^ 2) * vStd f θ)) / (1 - ε)

/-- Definitional equation for `bLowEps`. -/
lemma bLowEps_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) (q ε : ℝ) :
    bLowEps f θ q ε =
      2 * stdNormalInvCdf (1 - (q - (1 / ε ^ 2) * vStd f θ)) / (1 - ε) := by rfl

/-- State-dependent large-step threshold `B_θ^low(q)` (Corollary 2, Eq. `eq:cor:b_low`, L917). -/
noncomputable def bLow {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) (q : ℝ) : ℝ :=
  sInf ((fun ε ↦ bLowEps f θ q ε) '' Set.Ioo (√(1 / q * vStd f θ)) 1)

/-- Definitional equation for `bLow`. -/
lemma bLow_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) (q : ℝ) :
    bLow f θ q = sInf ((fun ε ↦ bLowEps f θ q ε) '' Set.Ioo (√(1 / q * vStd f θ)) 1) := by rfl

/-- Uniform small-step threshold `B_inf^high(q) = inf_{θ ∈ Θ_0} B_θ^high(q)` (Lemma 5, L943). -/
noncomputable def bInfHigh {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ) : ℝ :=
  sInf ((fun θ ↦ bHigh f θ q) '' esStateZero d)

/-- Definitional equation for `bInfHigh`. -/
lemma bInfHigh_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ) :
    bInfHigh f q = sInf ((fun θ ↦ bHigh f θ q) '' esStateZero d) := by rfl

/-- Uniform large-step threshold `B_sup^low(q) = sup_{θ ∈ Θ_0} B_θ^low(q)` (Lemma 5, L943). -/
noncomputable def bSupLow {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ) : ℝ :=
  sSup ((fun θ ↦ bLow f θ q) '' esStateZero d)

/-- Definitional equation for `bSupLow`. -/
lemma bSupLow_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ) :
    bSupLow f q = sSup ((fun θ ↦ bLow f θ q) '' esStateZero d) := by rfl

/-- Admissible target-probability interval `I_q` (Lemma 5(i), Eq. `eq:def_Iq`, L1013). -/
noncomputable def intervalIq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Set ℝ :=
  Set.Ioo (max (supVStd f)
    (sSup {q : ℝ | q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ kappaInf f * √(2 / Real.pi) ≤ bSupLow f q}))
    (1 / 2)

/-- Definitional equation for `intervalIq`. -/
lemma intervalIq_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    intervalIq f = Set.Ioo (max (supVStd f)
      (sSup {q : ℝ | q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ kappaInf f * √(2 / Real.pi) ≤ bSupLow f q}))
      (1 / 2) := by rfl

/-- Upper probability interval `I_q^high(q^low)` (Lemma 5(ii), Eq. `eq:def_qhigh`, L1039). -/
noncomputable def intervalIqHigh {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (qLow : ℝ) : Set ℝ :=
  Set.Ioo (sSup ((fun θ ↦ sSup {q : ℝ | q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    bLow f θ qLow ≤ (p.αUp / p.αDown) * bHigh f θ q}) '' esStateZero d)) (1 / 2)

/-- Definitional equation for `intervalIqHigh`. -/
lemma intervalIqHigh_def {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ) (qLow : ℝ) :
    intervalIqHigh p f qLow = Set.Ioo (sSup ((fun θ ↦ sSup {q : ℝ | q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      bLow f θ qLow ≤ (p.αUp / p.αDown) * bHigh f θ q}) '' esStateZero d)) (1 / 2) := by rfl

/-- Reasonable-step lower success probability bound `Q` (Lemma 5(iii), Eq. `eq:def_Q`, L1074). -/
noncomputable def constQ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (qLow : ℝ) : ℝ :=
  sInf {q : ℝ | q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ bInfHigh f q < bSupLow f qLow}

/-- Definitional equation for `constQ`. -/
lemma constQ_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (qLow : ℝ) :
    constQ f qLow =
      sInf {q : ℝ | q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ bInfHigh f q < bSupLow f qLow} := by rfl

/-! ### Elementary Properties and Lemma 4 (`lemma:successprobability`) -/

variable {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma pos_of_mem_esStateZero {θ : ESState d} (hθ : θ ∈ esStateZero d) : 0 < d := by
  by_contra h; obtain rfl : d = 0 := Nat.eq_zero_of_not_pos h
  exact mem_esStateZero.mp hθ (Subsingleton.elim _ _)

private lemma esStateZero_nonempty (hd : 0 < d) : (esStateZero d).Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ (1 : ℝ))
  exact ⟨(e₀, 0), mem_esStateZero.mpr fun h ↦ by
    have h0 : e₀ ⟨0, hd⟩ = 0 := by rw [show e₀ = 0 from h]; rfl
    simp [e₀] at h0⟩

private lemma stdGaussian_open_pos {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsOpen W) (hne : W.Nonempty) : 0 < stdGaussian (EuclideanSpace ℝ (Fin d)) W := by
  obtain ⟨x, hx⟩ := hne
  exact (Measure.mem_support_iff_forall x).mp
    (by rw [TauCeti.Probability.support_stdGaussian]; trivial) W (hW.mem_nhds hx)

private lemma continuous_gradProj (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : EuclideanSpace ℝ (Fin d)) : Continuous (gradProj f m) := by
  rw [show gradProj f m = fun z ↦ ⟪z, gradient f m⟫_ℝ / ‖gradient f m‖ from
    funext (gradProj_def f m)]; fun_prop

private lemma continuous_quadRem (hf : SatisfiesAsm1 L U f) (θ : ESState d) :
    Continuous (quadRem f θ) := by
  rw [show quadRem f θ = fun z ↦ (2 / esSigma θ ^ 2) *
    (f (θ.1 + esSigma θ • z) - f θ.1 - ⟪gradient f θ.1, esSigma θ • z⟫_ℝ) from
    funext (quadRem_def f θ)]
  have := hf.contDiff.continuous; fun_prop

/-- Nonnegativity `0 ≤ successProb f θ`. -/
lemma successProb_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) :
    0 ≤ successProb f θ := by rw [successProb_def]; exact measureReal_nonneg

/-- Upper bound `successProb f θ ≤ 1`. -/
lemma successProb_le_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) :
    successProb f θ ≤ 1 := by
  rw [successProb_def]; exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

/-- Positivity `0 < normSigma f θ` for `θ ∈ Θ₀` under Assumption 1. -/
lemma normSigma_pos (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    0 < normSigma f θ := by
  rw [normSigma_def]
  exact div_pos (mul_pos (esSigma_pos θ) (meanQ_pos (pos_of_mem_esStateZero hθ) hf θ))
    (hf.norm_gradient_pos (mem_esStateZero.mp hθ))

private lemma success_iff_gradProj_le {θ : ESState d} (hf : SatisfiesAsm1 L U f)
    (hθ : θ ∈ esStateZero d) (z : EuclideanSpace ℝ (Fin d)) :
    f (θ.1 + esSigma θ • z) ≤ f θ.1 ↔
      gradProj f θ.1 z ≤ -(1 / 2) * normSigma f θ * (quadRem f θ z / meanQ f θ) := by
  have hσ := esSigma_pos θ; have hg := hf.norm_gradient_pos (mem_esStateZero.mp hθ)
  have hm := meanQ_pos (pos_of_mem_esStateZero hθ) hf θ
  have hident : esSigma θ * ‖gradient f θ.1‖ *
      (gradProj f θ.1 z - (-(1 / 2) * normSigma f θ * (quadRem f θ z / meanQ f θ))) =
      f (θ.1 + esSigma θ • z) - f θ.1 := by
    rw [sub_eq_gradProj_add_quadRem hf hθ z, normSigma_def]; field_simp [hσ.ne', hg.ne', hm.ne']
    ring
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hnp : esSigma θ * ‖gradient f θ.1‖ *
        (gradProj f θ.1 z - (-(1 / 2) * normSigma f θ * (quadRem f θ z / meanQ f θ))) ≤ 0 := by
      linarith
    linarith [nonpos_of_mul_nonpos_right hnp (mul_pos hσ hg)]
  · have hnp := mul_nonpos_of_nonneg_of_nonpos (mul_pos hσ hg).le (by linarith :
      gradProj f θ.1 z - (-(1 / 2) * normSigma f θ * (quadRem f θ z / meanQ f θ)) ≤ 0)
    linarith

private lemma measureReal_gradProj_le (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) (c : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {z | gradProj f θ.1 z ≤ c} = stdNormalCdf c := by
  rw [(hasLaw_gradProj_stdGaussian hf hθ).measureReal_eq (p := fun y : ℝ ↦ y ≤ c) measurableSet_Iic,
    Set.Iic_def, ← cdf_eq_real, stdNormalCdf_def]

private lemma measureReal_quadRem_ratio_dev_le (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {ε : ℝ} (hε : 0 < ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {z | ε ≤ |quadRem f θ z / meanQ f θ - 1|} ≤ (1 / ε ^ 2) * vStd f θ := by
  have hm := meanQ_pos (pos_of_mem_esStateZero hθ) hf θ
  have hset : {z : EuclideanSpace ℝ (Fin d) | ε ≤ |quadRem f θ z / meanQ f θ - 1|} =
      {z | ε * meanQ f θ ≤ |quadRem f θ z -
        ∫ w, quadRem f θ w ∂stdGaussian (EuclideanSpace ℝ (Fin d))|} := by
    ext z; change ε ≤ |quadRem f θ z / meanQ f θ - 1| ↔
      ε * meanQ f θ ≤ |quadRem f θ z - ∫ w, quadRem f θ w ∂stdGaussian (EuclideanSpace ℝ (Fin d))|
    rw [← meanQ_def, show quadRem f θ z / meanQ f θ - 1 = (quadRem f θ z - meanQ f θ) / meanQ f θ by
      field_simp [hm.ne'], abs_div, abs_of_pos hm, le_div_iff₀ hm]
  rw [hset, Measure.real_def]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq (memLp_two_quadRem hf θ) (mul_pos hε hm))
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hle
  exact hle.trans_eq (by rw [← varQ_def, vStd_def]; field_simp [hε.ne', hm.ne'])

private lemma succSet_subset_union (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) (ε : ℝ) :
    {z : EuclideanSpace ℝ (Fin d) | f (θ.1 + esSigma θ • z) ≤ f θ.1} ⊆
      {z | gradProj f θ.1 z ≤ -(1 / 2) * normSigma f θ * (1 - ε)} ∪
        {z | ε ≤ |quadRem f θ z / meanQ f θ - 1|} := fun z hz ↦ by
  by_cases hz2 : ε ≤ |quadRem f θ z / meanQ f θ - 1|
  · exact Or.inr hz2
  · have h1 := (success_iff_gradProj_le hf hθ z).mp hz; have h2 := (abs_lt.mp (not_le.mp hz2)).1
    exact Or.inl (by change gradProj f θ.1 z ≤ _; nlinarith [normSigma_pos hf hθ])

private lemma exists_ray_witness (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {r : ℝ} (hr : 0 < r) :
    ∃ z, 0 < gradProj f θ.1 z ∧ ‖z‖ ^ 2 = r := by
  have hg := hf.norm_gradient_pos (mem_esStateZero.mp hθ)
  let s : ℝ := √r / ‖gradient f θ.1‖; have hs : 0 < s := div_pos (Real.sqrt_pos.mpr hr) hg
  refine ⟨s • gradient f θ.1, ?_, ?_⟩
  · rw [gradProj_def, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show s * ‖gradient f θ.1‖ ^ 2 / ‖gradient f θ.1‖ = √r by dsimp only [s]; field_simp [hg.ne']]
    exact Real.sqrt_pos.mpr hr
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, div_mul_cancel₀ _ hg.ne', Real.sq_sqrt hr.le]

/-- Strict lower bound in Lemma 4 (`lemma:successprobability`) for `θ ∈ Θ₀` and `ε > 0`. -/
theorem lemma_successprobability_lower_strict (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {ε : ℝ} (hε : 0 < ε) :
    stdNormalCdf (-(1 / 2) * normSigma f θ * (1 + ε)) - (1 / ε ^ 2) * vStd f θ <
      successProb f θ := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hd := pos_of_mem_esStateZero hθ; have hm := meanQ_pos hd hf θ
  have hns := normSigma_pos hf hθ
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ quadRem f θ z / meanQ f θ
  have hB_cont : Continuous B := (continuous_quadRem hf θ).div_const _
  let E : Set (EuclideanSpace ℝ (Fin d)) := {z | f (θ.1 + esSigma θ • z) ≤ f θ.1}
  let G₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | -(1 / 2) * normSigma f θ * (1 + ε) < gradProj f θ.1 z}
  let G₂ : Set (EuclideanSpace ℝ (Fin d)) := {z | ε ≤ |B z - 1|}
  have hG₂_meas : MeasurableSet G₂ :=
    measurableSet_le measurable_const ((hB_cont.sub continuous_const).abs).measurable
  have hsub : Eᶜ ⊆ G₁ ∪ G₂ := fun z hz ↦ by
    by_cases hz2 : ε ≤ |B z - 1|
    · exact Or.inr hz2
    · have h1 := not_le.mp (mt (success_iff_gradProj_le hf hθ z).mpr hz)
      have h2 := (abs_lt.mp (not_le.mp hz2)).2
      exact Or.inl (by change _ < gradProj f θ.1 z; nlinarith)
  let W : Set (EuclideanSpace ℝ (Fin d)) := {z | 0 < gradProj f θ.1 z ∧ 1 + ε < B z}
  have hW_open : IsOpen W := (isOpen_lt continuous_const (continuous_gradProj f θ.1)).inter
    (isOpen_lt continuous_const hB_cont)
  have hW_sub : W ⊆ G₁ ∩ G₂ := fun z ⟨hz1, hz2⟩ ↦
    ⟨lt_trans (by nlinarith) hz1, (by linarith : ε ≤ B z - 1).trans (le_abs_self _)⟩
  have hW_ne : W.Nonempty := by
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    obtain ⟨z, hz1, hz2⟩ := exists_ray_witness hf hθ
      (r := (2 + ε) * ((d : ℝ) * U) / L) (by positivity [hf.L_pos, hf.U_pos])
    refine ⟨z, hz1, ?_⟩; change 1 + ε < quadRem f θ z / meanQ f θ; rw [lt_div_iff₀ hm]
    have hLz : L * ‖z‖ ^ 2 = (2 + ε) * ((d : ℝ) * U) := by rw [hz2]; field_simp [hf.L_pos.ne']
    nlinarith [(quadRem_bounds hf θ z).1, (lemma_variance_mean hf θ).2, mul_pos hdR hf.U_pos]
  have hinter_pos : 0 < μ.real (G₁ ∩ G₂) :=
    (ENNReal.toReal_pos (stdGaussian_open_pos hW_open hW_ne).ne' (measure_ne_top _ _)).trans_le
      (measureReal_mono hW_sub)
  have hE_meas : MeasurableSet E := measurableSet_le (hf.contDiff.continuous.comp
    (continuous_const.add (continuous_id.const_smul (esSigma θ)))).measurable measurable_const
  have hG₁_val : μ.real G₁ = 1 - stdNormalCdf (-(1 / 2) * normSigma f θ * (1 + ε)) := by
    rw [show G₁ = {z | gradProj f θ.1 z ≤ -(1 / 2) * normSigma f θ * (1 + ε)}ᶜ by ext; simp [G₁],
      probReal_compl_eq_one_sub (measurableSet_le (continuous_gradProj f θ.1).measurable
        measurable_const), measureReal_gradProj_le hf hθ]
  have hEc : μ.real Eᶜ = 1 - successProb f θ := by
    rw [successProb_def]; exact probReal_compl_eq_one_sub hE_meas
  linarith [measureReal_union_add_inter (μ := μ) (s := G₁) hG₂_meas, measureReal_mono (μ := μ) hsub,
    measureReal_quadRem_ratio_dev_le hf hθ hε]

/-- Strict upper bound in Lemma 4 (`lemma:successprobability`) for `θ ∈ Θ₀` and `0 < ε < 1`. -/
theorem lemma_successprobability_upper_strict (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    successProb f θ <
      stdNormalCdf (-(1 / 2) * normSigma f θ * (1 - ε)) + (1 / ε ^ 2) * vStd f θ := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hd := pos_of_mem_esStateZero hθ; have hm := meanQ_pos hd hf θ
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ quadRem f θ z / meanQ f θ
  have hB_cont : Continuous B := (continuous_quadRem hf θ).div_const _
  let E : Set (EuclideanSpace ℝ (Fin d)) := {z | f (θ.1 + esSigma θ • z) ≤ f θ.1}
  let H₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | gradProj f θ.1 z ≤ -(1 / 2) * normSigma f θ * (1 - ε)}
  let G₂ : Set (EuclideanSpace ℝ (Fin d)) := {z | ε ≤ |B z - 1|}
  let W : Set (EuclideanSpace ℝ (Fin d)) := {z | 0 < gradProj f θ.1 z ∧ B z < 1 - ε}
  have hW_open : IsOpen W := (isOpen_lt continuous_const (continuous_gradProj f θ.1)).inter
    (isOpen_lt hB_cont continuous_const)
  have hW_sub : W ⊆ (H₁ ∪ G₂) \ E := fun z ⟨hz1, hz2⟩ ↦
    ⟨Or.inr ((by linarith : ε ≤ -(B z - 1)).trans (neg_le_abs _)), fun hzE ↦ by
      have hB_nn : 0 ≤ B z := div_nonneg
        ((mul_nonneg hf.L_pos.le (sq_nonneg _)).trans (quadRem_bounds hf θ z).1) hm.le
      nlinarith [(success_iff_gradProj_le hf hθ z).mp hzE, normSigma_pos hf hθ]⟩
  have hW_ne : W.Nonempty := by
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; have h1e : 0 < 1 - ε := sub_pos.mpr hε1
    obtain ⟨z, hz1, hz2⟩ := exists_ray_witness hf hθ
      (r := (1 - ε) * ((d : ℝ) * L) / (2 * U)) (by positivity [hf.L_pos, hf.U_pos])
    refine ⟨z, hz1, ?_⟩; change quadRem f θ z / meanQ f θ < 1 - ε; rw [div_lt_iff₀ hm]
    have hUz : U * ‖z‖ ^ 2 = (1 - ε) * ((d : ℝ) * L) / 2 := by rw [hz2]; field_simp [hf.U_pos.ne']
    nlinarith [(quadRem_bounds hf θ z).2, (lemma_variance_mean hf θ).1, mul_pos hdR hf.L_pos]
  have hdiff_pos : 0 < μ.real ((H₁ ∪ G₂) \ E) :=
    (ENNReal.toReal_pos (stdGaussian_open_pos hW_open hW_ne).ne' (measure_ne_top _ _)).trans_le
      (measureReal_mono hW_sub)
  have hE_meas : MeasurableSet E := measurableSet_le (hf.contDiff.continuous.comp
    (continuous_const.add (continuous_id.const_smul (esSigma θ)))).measurable measurable_const
  rw [successProb_def]
  linarith [measureReal_sdiff (μ := μ) (succSet_subset_union hf hθ ε) hE_meas,
    measureReal_union_le (μ := μ) H₁ G₂,
    measureReal_gradProj_le hf hθ (-(1 / 2) * normSigma f θ * (1 - ε)),
    measureReal_quadRem_ratio_dev_le hf hθ hε]

/-- Lemma 4 (`lemma:successprobability`, L859–880): two-sided Gaussian CDF + Chebyshev bounds on
the candidate success probability for all `θ ∈ Θ₀` and `ε > 0`. -/
theorem lemma_successprobability (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {ε : ℝ} (hε : 0 < ε) :
    stdNormalCdf (-(1 / 2) * normSigma f θ * (1 + ε)) - (1 / ε ^ 2) * vStd f θ ≤
        successProb f θ ∧
      successProb f θ ≤
        stdNormalCdf (-(1 / 2) * normSigma f θ * (1 - ε)) + (1 / ε ^ 2) * vStd f θ := by
  refine ⟨(lemma_successprobability_lower_strict hf hθ hε).le, ?_⟩; rw [successProb_def]
  exact (measureReal_mono (succSet_subset_union hf hθ ε)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_gradProj_le hf hθ _).le
      (measureReal_quadRem_ratio_dev_le hf hθ hε)))

/-! ### Corollary 2 (`cor:successprobability`), Monotonicity, and Uniform `supVStd` Bounds -/

private lemma continuousOn_invCdf_div {s : Set ℝ} {u denom : ℝ → ℝ}
    (hu : ContinuousOn u s) (hm : Set.MapsTo u s (Set.Ioo 0 1))
    (hd : ContinuousOn denom s) (hne : ∀ x ∈ s, denom x ≠ 0) :
    ContinuousOn (fun x ↦ 2 * stdNormalInvCdf (u x) / denom x) s :=
  (continuousOn_const.mul (continuousOn_stdNormalInvCdf.comp hu hm)).div hd hne

private lemma bHighEps_arg_bounds {v q ε : ℝ} (hv : 0 < v) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hε : √(2 / (1 - 2 * q) * v) < ε) :
    1 / 2 < 1 - (q + (1 / ε ^ 2) * v) ∧ 1 - (q + (1 / ε ^ 2) * v) < 1 - q ∧ 0 < ε := by
  have h12q : 0 < 1 - 2 * q := by linarith [hq.2]
  have hε₀_pos : 0 < √(2 / (1 - 2 * q) * v) := Real.sqrt_pos.mpr (by positivity)
  have hε_pos : 0 < ε := hε₀_pos.trans hε
  have hsq : 2 / (1 - 2 * q) * v < ε ^ 2 :=
    (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (1 - 2 * q) * v)) ▸
      pow_lt_pow_left₀ hε hε₀_pos.le two_ne_zero
  rw [div_mul_eq_mul_div, div_lt_iff₀ h12q] at hsq
  have hterm_lt : (1 / ε ^ 2) * v < (1 - 2 * q) / 2 := by
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (sq_pos_of_pos hε_pos) two_pos]; linarith
  have : 0 < (1 / ε ^ 2) * v := by positivity
  exact ⟨by linarith, by linarith, hε_pos⟩

private lemma bHighEps_pos_and_lt (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {q ε : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hε : ε ∈ Set.Ioi (√(2 / (1 - 2 * q) * vStd f θ))) :
    0 < bHighEps f θ q ε ∧ bHighEps f θ q ε < 2 * stdNormalInvCdf (1 - q) := by
  obtain ⟨hu_lo, hu_hi, hε_pos⟩ :=
    bHighEps_arg_bounds (vStd_pos (pos_of_mem_esStateZero hθ) hf θ) hq hε
  have hinv_pos := stdNormalInvCdf_pos hu_lo (by linarith [hq.1])
  have hinv_lt := strictMonoOn_stdNormalInvCdf ⟨by linarith, by linarith [hq.1]⟩
    ⟨by linarith [hq.2], by linarith [hq.1]⟩ hu_hi
  rw [bHighEps_def]
  exact ⟨div_pos (by linarith) (by linarith),
    (div_lt_iff₀ (by linarith : 0 < 1 + ε)).mpr (by nlinarith)⟩

/-- Pointwise bound `bHighEps f θ q ε ≤ bHigh f θ q` for `ε > √(2 / (1 - 2 q) · 𝒱_std)`. -/
lemma bHighEps_le_bHigh (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    {q ε : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hε : ε ∈ Set.Ioi (√(2 / (1 - 2 * q) * vStd f θ))) :
    bHighEps f θ q ε ≤ bHigh f θ q := by
  rw [bHigh_def]; refine le_csSup ⟨2 * stdNormalInvCdf (1 - q), ?_⟩ ⟨ε, hε, rfl⟩
  rintro _ ⟨ε', hε', rfl⟩; exact (bHighEps_pos_and_lt hf hθ hq hε').2.le

/-- Positivity `0 < B_θ^high(q)` for `q ∈ (0, 1 / 2)` and `θ ∈ Θ₀` (Corollary 2, L902). -/
theorem bHigh_pos (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < bHigh f θ q := by
  have hε₁ : √(2 / (1 - 2 * q) * vStd f θ) + 1 ∈ Set.Ioi (√(2 / (1 - 2 * q) * vStd f θ)) := by
    rw [Set.mem_Ioi]; linarith
  exact (bHighEps_pos_and_lt hf hθ hq hε₁).1.trans_le (bHighEps_le_bHigh hf hθ hq hε₁)

/-- Upper bound `B_θ^high(q) ≤ 2 Φ⁻¹(1 - q)` for `q ∈ (0, 1 / 2)` (Corollary 2, L903). -/
theorem bHigh_le (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    bHigh f θ q ≤ 2 * stdNormalInvCdf (1 - q) := by
  rw [bHigh_def]; refine csSup_le (Set.nonempty_Ioi.image _) ?_
  rintro _ ⟨ε, hε, rfl⟩; exact (bHighEps_pos_and_lt hf hθ hq hε).2.le

/-- Attainment of the supremum in `B_θ^high(q)` (Appendix E.2, L3045). -/
theorem exists_bHigh_eq_bHighEps (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ ε ∈ Set.Ioi (√(2 / (1 - 2 * q) * vStd f θ)), bHigh f θ q = bHighEps f θ q ε := by
  have hv := vStd_pos (pos_of_mem_esStateZero hθ) hf θ
  have h12q : 0 < 1 - 2 * q := by linarith [hq.2]
  set ε₀ : ℝ := √(2 / (1 - 2 * q) * vStd f θ)
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  have hε₀_sq : ε₀ ^ 2 = 2 / (1 - 2 * q) * vStd f θ := Real.sq_sqrt (by positivity)
  have hb₀ : bHighEps f θ q ε₀ = 0 := by
    rw [bHighEps_def, show 1 - (q + (1 / ε₀ ^ 2) * vStd f θ) = 1 / 2 by
      rw [hε₀_sq]; field_simp [h12q.ne', hv.ne']; ring, stdNormalInvCdf_half, mul_zero, zero_div]
  let ε₁ : ℝ := ε₀ + 1
  have hε₁_mem : ε₁ ∈ Set.Ioi ε₀ := by rw [Set.mem_Ioi]; dsimp only [ε₁]; linarith
  set M : ℝ := bHighEps f θ q ε₁; have hM_pos : 0 < M := (bHighEps_pos_and_lt hf hθ hq hε₁_mem).1
  let R : ℝ := max ε₁ (2 * stdNormalInvCdf (1 - q) / M)
  have hε₀_le_R : ε₀ ≤ R := (by dsimp only [ε₁]; linarith : ε₀ ≤ ε₁).trans (le_max_left _ _)
  have hcont : ContinuousOn (bHighEps f θ q) (Set.Icc ε₀ R) := by
    rw [show bHighEps f θ q = fun x ↦ 2 * stdNormalInvCdf (1 - (q + (1 / x ^ 2) * vStd f θ)) /
      (1 + x) from funext (bHighEps_def f θ q)]
    refine continuousOn_invCdf_div (continuousOn_const.sub (continuousOn_const.add
      ((continuousOn_const.div (continuousOn_pow 2) fun ε (hε : ε ∈ Set.Icc ε₀ R) ↦
        pow_ne_zero 2 (hε₀_pos.trans_le hε.1).ne').mul continuousOn_const)))
      (fun ε hε ↦ ?_) (continuousOn_const.add continuousOn_id)
      (fun ε hε ↦ by linarith [hε.1, hε₀_pos])
    have hterm_le : (1 / ε ^ 2) * vStd f θ ≤ (1 - 2 * q) / 2 :=
      (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (sq_pos_of_pos hε₀_pos)
        (pow_le_pow_left₀ hε₀_pos.le hε.1 2)) hv.le).trans_eq
        (by rw [hε₀_sq]; field_simp [h12q.ne', hv.ne'])
    have := mul_pos (one_div_pos.mpr (sq_pos_of_pos (hε₀_pos.trans_le hε.1))) hv
    exact ⟨by linarith, by linarith [hq.1]⟩
  obtain ⟨ε_star, hε_star_Icc, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hε₀_le_R) hcont
  have hM_le : M ≤ bHighEps f θ q ε_star := hmax ⟨by dsimp only [ε₁]; linarith, le_max_left _ _⟩
  have hε_star_gt : ε₀ < ε_star := lt_of_le_of_ne hε_star_Icc.1 fun heq ↦ by
    rw [← heq, hb₀] at hM_le; linarith
  refine ⟨ε_star, hε_star_gt, le_antisymm ?_ (bHighEps_le_bHigh hf hθ hq hε_star_gt)⟩
  rw [bHigh_def]; refine csSup_le (Set.nonempty_Ioi.image _) ?_; rintro _ ⟨ε, hε, rfl⟩
  by_cases hεR : ε ≤ R
  · exact hmax ⟨hε.le, hεR⟩
  · push Not at hεR; obtain ⟨hu_lo, hu_hi, _⟩ := bHighEps_arg_bounds hv hq hε
    have hinv_le := (strictMonoOn_stdNormalInvCdf ⟨by linarith, by linarith [hq.1]⟩
      ⟨by linarith [hq.2], by linarith [hq.1]⟩ hu_hi).le
    have hMR : 2 * stdNormalInvCdf (1 - q) ≤ R * M := (div_le_iff₀ hM_pos).mp (le_max_right _ _)
    refine (?_ : bHighEps f θ q ε ≤ M).trans hM_le
    rw [bHighEps_def, div_le_iff₀ (by linarith : 0 < 1 + ε)]; nlinarith

/-- Corollary 2, Part 1 (`cor:successprobability`, Eq. `eq:cor:successprobability:large`, L905):
for `q ∈ (0, 1 / 2)` and `θ ∈ Θ₀`, `σ̄ ≤ B_θ^high(q)` implies `q < Pr[f(m + σ z) ≤ f(m)]`. -/
theorem cor_successprobability_large (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ : normSigma f θ ≤ bHigh f θ q) : q < successProb f θ := by
  obtain ⟨ε, hε, hmax⟩ := exists_bHigh_eq_bHighEps hf hθ hq
  have hv := vStd_pos (pos_of_mem_esStateZero hθ) hf θ
  obtain ⟨hu_lo, _, hε_pos⟩ := bHighEps_arg_bounds hv hq hε
  rw [hmax, bHighEps_def, le_div_iff₀ (by linarith : 0 < 1 + ε)] at hσ
  have hle_inv : (1 / 2) * normSigma f θ * (1 + ε) ≤
      stdNormalInvCdf (1 - (q + (1 / ε ^ 2) * vStd f θ)) := by linarith
  have hcdf_le := (le_stdNormalInvCdf_iff (by linarith)
    (by have := mul_pos (one_div_pos.mpr (sq_pos_of_pos hε_pos)) hv; linarith [hq.1])).mp hle_inv
  have hneg : stdNormalCdf (-(1 / 2) * normSigma f θ * (1 + ε)) =
      1 - stdNormalCdf ((1 / 2) * normSigma f θ * (1 + ε)) := by
    rw [show -(1 / 2) * normSigma f θ * (1 + ε) = -((1 / 2) * normSigma f θ * (1 + ε)) by ring,
      stdNormalCdf_neg]
  exact (by linarith : q ≤ stdNormalCdf (-(1 / 2) * normSigma f θ * (1 + ε)) -
    (1 / ε ^ 2) * vStd f θ).trans_lt (lemma_successprobability_lower_strict hf hθ hε_pos)

private lemma sqrt_one_div_mul_vStd_lt_one {v q : ℝ} (hv : 0 < v) (hq : q ∈ Set.Ioo v (1 / 2)) :
    √(1 / q * v) < 1 := by
  rw [Real.sqrt_lt' zero_lt_one, one_pow, one_div_mul_eq_div, div_lt_one (hv.trans hq.1)]
  exact hq.1

private lemma bLowEps_arg_bounds {v q ε : ℝ} (hv : 0 < v) (hq : q ∈ Set.Ioo v (1 / 2))
    (hε : ε ∈ Set.Ioo (√(1 / q * v)) 1) :
    1 - q < 1 - (q - (1 / ε ^ 2) * v) ∧ 1 - (q - (1 / ε ^ 2) * v) < 1 ∧ 0 < ε := by
  have hq_pos : 0 < q := hv.trans hq.1
  have hε₁_pos : 0 < √(1 / q * v) := Real.sqrt_pos.mpr (by positivity)
  have hε_pos : 0 < ε := hε₁_pos.trans hε.1
  have hsq : 1 / q * v < ε ^ 2 :=
    (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / q * v)) ▸
      pow_lt_pow_left₀ hε.1 hε₁_pos.le two_ne_zero
  rw [one_div_mul_eq_div, div_lt_iff₀ hq_pos] at hsq
  have hterm_lt : (1 / ε ^ 2) * v < q := by
    rw [one_div_mul_eq_div, div_lt_iff₀ (sq_pos_of_pos hε_pos)]; linarith
  have : 0 < (1 / ε ^ 2) * v := by positivity
  exact ⟨by linarith, by linarith, hε_pos⟩

private lemma two_invCdf_lt_bLowEps (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {q ε : ℝ} (hq : q ∈ Set.Ioo (vStd f θ) (1 / 2))
    (hε : ε ∈ Set.Ioo (√(1 / q * vStd f θ)) 1) :
    2 * stdNormalInvCdf (1 - q) < bLowEps f θ q ε := by
  have hv := vStd_pos (pos_of_mem_esStateZero hθ) hf θ
  obtain ⟨hw_lo, hw_hi, _⟩ := bLowEps_arg_bounds hv hq hε
  have hinv_pos : 0 < stdNormalInvCdf (1 - q) :=
    stdNormalInvCdf_pos (by linarith [hq.2]) (by linarith [hv, hq.1])
  have hinv_lt := strictMonoOn_stdNormalInvCdf ⟨by linarith [hq.2], by linarith [hv, hq.1]⟩
    ⟨by linarith [hq.2], hw_hi⟩ hw_lo
  rw [bLowEps_def, lt_div_iff₀ (by linarith [hε.2] : 0 < 1 - ε)]
  nlinarith [hε.1, Real.sqrt_nonneg (1 / q * vStd f θ)]

/-- Pointwise bound `bLow f θ q ≤ bLowEps f θ q ε` for `ε ∈ (√((1 / q) 𝒱_std), 1)`. -/
lemma bLow_le_bLowEps (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    {q ε : ℝ} (hq : q ∈ Set.Ioo (vStd f θ) (1 / 2))
    (hε : ε ∈ Set.Ioo (√(1 / q * vStd f θ)) 1) :
    bLow f θ q ≤ bLowEps f θ q ε := by
  rw [bLow_def]; refine csInf_le ⟨2 * stdNormalInvCdf (1 - q), ?_⟩ ⟨ε, hε, rfl⟩
  rintro _ ⟨ε', hε', rfl⟩; exact (two_invCdf_lt_bLowEps hf hθ hq hε').le

/-- Lower bound `2 Φ⁻¹(1 - q) ≤ B_θ^low(q)` for `q ∈ (𝒱_std, 1 / 2)` (Corollary 2, L925). -/
theorem le_bLow (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    {q : ℝ} (hq : q ∈ Set.Ioo (vStd f θ) (1 / 2)) :
    2 * stdNormalInvCdf (1 - q) ≤ bLow f θ q := by
  have hv := vStd_pos (pos_of_mem_esStateZero hθ) hf θ; rw [bLow_def]
  refine le_csInf ((Set.nonempty_Ioo.mpr (sqrt_one_div_mul_vStd_lt_one hv hq)).image _) ?_
  rintro _ ⟨ε, hε, rfl⟩; exact (two_invCdf_lt_bLowEps hf hθ hq hε).le

/-- Positivity `0 < B_θ^low(q)` for `q ∈ (𝒱_std, 1 / 2)` and `θ ∈ Θ₀` (Corollary 2, L924). -/
theorem bLow_pos (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    {q : ℝ} (hq : q ∈ Set.Ioo (vStd f θ) (1 / 2)) : 0 < bLow f θ q := by
  have hv := vStd_pos (pos_of_mem_esStateZero hθ) hf θ
  have hinv_pos : 0 < stdNormalInvCdf (1 - q) :=
    stdNormalInvCdf_pos (by linarith [hq.2]) (by linarith [hv, hq.1])
  exact (mul_pos two_pos hinv_pos).trans_le (le_bLow hf hθ hq)

/-- Attainment of the infimum in `B_θ^low(q)` (Appendix E.2, L3130). -/
theorem exists_bLow_eq_bLowEps (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {q : ℝ} (hq : q ∈ Set.Ioo (vStd f θ) (1 / 2)) :
    ∃ ε ∈ Set.Ioo (√(1 / q * vStd f θ)) 1, bLow f θ q = bLowEps f θ q ε := by
  have hv := vStd_pos (pos_of_mem_esStateZero hθ) hf θ; have hq_pos : 0 < q := hv.trans hq.1
  set ε₁ : ℝ := √(1 / q * vStd f θ)
  have hε₁_pos : 0 < ε₁ := Real.sqrt_pos.mpr (mul_pos (one_div_pos.mpr hq_pos) hv)
  have hε₁_lt_one : ε₁ < 1 := sqrt_one_div_mul_vStd_lt_one hv hq
  let ε_mid : ℝ := (ε₁ + 1) / 2
  have hε_mid_mem : ε_mid ∈ Set.Ioo ε₁ 1 :=
    ⟨by dsimp only [ε_mid]; linarith only [hε₁_lt_one],
     by dsimp only [ε_mid]; linarith only [hε₁_lt_one]⟩
  set M : ℝ := bLowEps f θ q ε_mid
  have hinv_pos : 0 < stdNormalInvCdf (1 - q) :=
    stdNormalInvCdf_pos (by linarith only [hq.2]) (by linarith only [hq_pos])
  have hM_pos : 0 < M :=
    (mul_pos two_pos hinv_pos).trans (two_invCdf_lt_bLowEps hf hθ hq hε_mid_mem)
  set c : ℝ := min (1 - stdNormalCdf ((M + 1) / 2)) (q / 2)
  have hc_pos : 0 < c := lt_min (sub_pos.mpr (stdNormalCdf_lt_one _)) (by linarith only [hq_pos])
  have hqc_pos : 0 < q - c := by
    have hle := min_le_right (1 - stdNormalCdf ((M + 1) / 2)) (q / 2)
    linarith only [hle, hq_pos]
  set a : ℝ := min ε_mid (√(1 / (q - c) * vStd f θ))
  set b : ℝ := max ε_mid (1 - 2 * stdNormalInvCdf (1 - q) / (M + 1))
  have ha_gt : ε₁ < a := lt_min hε_mid_mem.1 (Real.sqrt_lt_sqrt
    (mul_nonneg (one_div_nonneg.mpr hq_pos.le) hv.le)
    (mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hqc_pos (by linarith only [hc_pos])) hv))
  have hdiv_pos : 0 < 2 * stdNormalInvCdf (1 - q) / (M + 1) :=
    div_pos (mul_pos two_pos hinv_pos) (by linarith only [hM_pos])
  have hb_lt : b < 1 := max_lt hε_mid_mem.2 (sub_lt_self 1 hdiv_pos)
  have h1q_pos : 0 < 1 - q := by linarith only [hq.2]
  have hcont : ContinuousOn (bLowEps f θ q) (Set.Icc a b) := by
    rw [show bLowEps f θ q = fun x ↦ 2 * stdNormalInvCdf (1 - (q - (1 / x ^ 2) * vStd f θ)) /
      (1 - x) from funext (bLowEps_def f θ q)]
    refine continuousOn_invCdf_div (continuousOn_const.sub (continuousOn_const.sub
      ((continuousOn_const.div (continuousOn_pow 2) fun ε (hε : ε ∈ Set.Icc a b) ↦
        pow_ne_zero 2 ((hε₁_pos.trans ha_gt).trans_le hε.1).ne').mul continuousOn_const)))
      (fun ε hε ↦ ?_) (continuousOn_const.sub continuousOn_id)
      (fun ε hε ↦ by linarith only [hε.2, hb_lt])
    obtain ⟨hw_lo, hw_hi, _⟩ := bLowEps_arg_bounds hv hq ⟨ha_gt.trans_le hε.1, hε.2.trans_lt hb_lt⟩
    exact ⟨h1q_pos.trans hw_lo, hw_hi⟩
  obtain ⟨ε_star, hε_star_Icc, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr ((min_le_left _ _).trans (le_max_left _ _))) hcont
  have hε_star_mem : ε_star ∈ Set.Ioo ε₁ 1 :=
    ⟨ha_gt.trans_le hε_star_Icc.1, hε_star_Icc.2.trans_lt hb_lt⟩
  have hle_M : bLowEps f θ q ε_star ≤ M := hmin ⟨min_le_left _ _, le_max_left _ _⟩
  refine ⟨ε_star, hε_star_mem, le_antisymm (bLow_le_bLowEps hf hθ hq hε_star_mem) ?_⟩
  rw [bLow_def]; refine le_csInf ((Set.nonempty_Ioo.mpr hε₁_lt_one).image _) ?_
  rintro _ ⟨ε, hε, rfl⟩; dsimp only
  by_cases hεa : ε < a
  · obtain ⟨hw_lo, hw_hi, hε_pos⟩ := bLowEps_arg_bounds hv hq hε
    have hsq : ε ^ 2 < 1 / (q - c) * vStd f θ :=
      (Real.sq_sqrt (mul_pos (div_pos one_pos hqc_pos) hv).le) ▸
        pow_lt_pow_left₀ (hεa.trans_le (min_le_right _ _)) hε_pos.le two_ne_zero
    rw [one_div_mul_eq_div, lt_div_iff₀ hqc_pos] at hsq
    have hqc_lt : q - c < (1 / ε ^ 2) * vStd f θ := by
      rw [one_div_mul_eq_div, lt_div_iff₀ (sq_pos_of_pos hε_pos)]; linarith only [hsq]
    have hle_c : stdNormalCdf ((M + 1) / 2) ≤ 1 - c := by
      have hc1 : c ≤ 1 - stdNormalCdf ((M + 1) / 2) := min_le_left _ _
      linarith only [hc1]
    have hinv_ge := (le_stdNormalInvCdf_iff (h1q_pos.trans hw_lo) hw_hi).mpr
      (hle_c.trans (sub_lt_sub_left (sub_lt_comm.mp hqc_lt) 1).le)
    refine hle_M.trans ?_
    rw [bLowEps_def, le_div_iff₀ (by linarith only [hε.2] : 0 < 1 - ε)]
    nlinarith only [hinv_ge, hε_pos, hε.2, hM_pos]
  · by_cases hεb : b < ε
    · obtain ⟨hw_lo, hw_hi, _⟩ := bLowEps_arg_bounds hv hq hε
      have hinv_le := strictMonoOn_stdNormalInvCdf ⟨h1q_pos, by linarith only [hq_pos]⟩
        ⟨h1q_pos.trans hw_lo, hw_hi⟩ hw_lo
      have hb_ge : 1 - 2 * stdNormalInvCdf (1 - q) / (M + 1) ≤ b := le_max_right _ _
      have hdiv_lt : 1 - ε < 2 * stdNormalInvCdf (1 - q) / (M + 1) :=
        sub_lt_comm.mp (hb_ge.trans_lt hεb)
      have h1e_lt := (lt_div_iff₀ (by linarith only [hM_pos] : 0 < M + 1)).mp hdiv_lt
      refine hle_M.trans ?_
      rw [bLowEps_def, le_div_iff₀ (by linarith only [hε.2] : 0 < 1 - ε)]
      nlinarith only [hinv_le, h1e_lt, hε.2]
    · exact hmin ⟨not_lt.mp hεa, not_lt.mp hεb⟩

/-- Corollary 2, Part 2 (`cor:successprobability`, Eq. `eq:cor:successprobability:small`, L928):
for `q ∈ (𝒱_std, 1 / 2)` and `θ ∈ Θ₀`, `B_θ^low(q) ≤ σ̄` implies `Pr[f(m + σ z) ≤ f(m)] < q`. -/
theorem cor_successprobability_small (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {q : ℝ} (hq : q ∈ Set.Ioo (vStd f θ) (1 / 2))
    (hσ : bLow f θ q ≤ normSigma f θ) : successProb f θ < q := by
  obtain ⟨ε, hε, hmin⟩ := exists_bLow_eq_bLowEps hf hθ hq
  obtain ⟨_, hw_hi, hε_pos⟩ :=
    bLowEps_arg_bounds (vStd_pos (pos_of_mem_esStateZero hθ) hf θ) hq hε
  rw [hmin, bLowEps_def, div_le_iff₀ (by linarith [hε.2] : 0 < 1 - ε)] at hσ
  have hinv_le : stdNormalInvCdf (1 - (q - (1 / ε ^ 2) * vStd f θ)) ≤
      (1 / 2) * normSigma f θ * (1 - ε) := by linarith
  have hle_cdf := (stdNormalInvCdf_le_iff (by linarith [hq.2]) hw_hi).mp hinv_le
  have hneg : stdNormalCdf (-(1 / 2) * normSigma f θ * (1 - ε)) =
      1 - stdNormalCdf ((1 / 2) * normSigma f θ * (1 - ε)) := by
    rw [show -(1 / 2) * normSigma f θ * (1 - ε) = -((1 / 2) * normSigma f θ * (1 - ε)) by ring,
      stdNormalCdf_neg]
  exact (lemma_successprobability_upper_strict hf hθ hε_pos hε.2).trans_le (by linarith)

private lemma bHigh_div_le_bHigh {q₁ q₂ v ε : ℝ} (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) (hq₁ : q₁ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hq₂ : q₂ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hq₁₂ : q₁ ≤ q₂) (hv : vStd f θ ≤ v)
    (hε : √(2 / (1 - 2 * q₂) * v) < ε) :
    2 * stdNormalInvCdf (1 - (q₂ + (1 / ε ^ 2) * v)) / (1 + ε) ≤ bHigh f θ q₁ := by
  have hvθ_pos := vStd_pos (pos_of_mem_esStateZero hθ) hf θ; have hv_pos := hvθ_pos.trans_le hv
  have hdiv_nn := (div_pos two_pos (by linarith [hq₂.2] : 0 < 1 - 2 * q₂)).le
  have hε₁ : ε ∈ Set.Ioi (√(2 / (1 - 2 * q₁) * vStd f θ)) :=
    lt_of_le_of_lt (Real.sqrt_le_sqrt (mul_le_mul (div_le_div_of_nonneg_left zero_le_two
      (by linarith [hq₂.2]) (by linarith)) hv hvθ_pos.le hdiv_nn)) hε
  obtain ⟨hu₂_lo, _, hε_pos⟩ := bHighEps_arg_bounds hv_pos hq₂ hε
  have htθ_pos := mul_pos (one_div_pos.mpr (sq_pos_of_pos hε_pos)) hvθ_pos
  have hterm_le := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 1 / ε ^ 2)
  have hle_inv := strictMonoOn_stdNormalInvCdf.monotoneOn ⟨by linarith, by linarith [hq₁.1]⟩
    ⟨by linarith, by linarith [hq₁.1]⟩
    (by linarith : 1 - (q₂ + (1 / ε ^ 2) * v) ≤ 1 - (q₁ + (1 / ε ^ 2) * vStd f θ))
  refine (?_ : _ ≤ bHighEps f θ q₁ ε).trans (bHighEps_le_bHigh hf hθ hq₁ hε₁)
  rw [bHighEps_def]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Antitonicity of `B_θ^high` on `(0, 1 / 2)` for `θ ∈ Θ₀`. -/
lemma bHigh_antitone (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    AntitoneOn (bHigh f θ) (Set.Ioo (0 : ℝ) (1 / 2)) := fun q₁ hq₁ q₂ hq₂ hq₁₂ ↦ by
  rw [bHigh_def]; refine csSup_le (Set.nonempty_Ioi.image _) ?_; rintro _ ⟨ε, hε₂, rfl⟩
  dsimp only; rw [bHighEps_def]; exact bHigh_div_le_bHigh hf hθ hq₁ hq₂ hq₁₂ le_rfl hε₂

private lemma bLow_le_div_of_le {q₁ q₂ v ε : ℝ} (hf : SatisfiesAsm1 L U f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) (hv : vStd f θ ≤ v) (hq₁ : q₁ ∈ Set.Ioo v (1 / 2))
    (hq₂ : q₂ ∈ Set.Ioo (vStd f θ) (1 / 2)) (hq₁₂ : q₁ ≤ q₂)
    (hε : ε ∈ Set.Ioo (√(1 / q₁ * v)) 1) :
    bLow f θ q₂ ≤ 2 * stdNormalInvCdf (1 - (q₁ - (1 / ε ^ 2) * v)) / (1 - ε) := by
  have hvθ_pos := vStd_pos (pos_of_mem_esStateZero hθ) hf θ; have hv_pos := hvθ_pos.trans_le hv
  have hε₂ : ε ∈ Set.Ioo (√(1 / q₂ * vStd f θ)) 1 :=
    ⟨lt_of_le_of_lt (Real.sqrt_le_sqrt (mul_le_mul (one_div_le_one_div_of_le (hv_pos.trans hq₁.1)
      hq₁₂) hv hvθ_pos.le (one_div_nonneg.mpr (hv_pos.trans hq₁.1).le))) hε.1, hε.2⟩
  obtain ⟨_, hw₁_hi, _⟩ := bLowEps_arg_bounds hv_pos hq₁ hε
  obtain ⟨_, hw₂_hi, _⟩ := bLowEps_arg_bounds hvθ_pos hq₂ hε₂
  have hterm_le := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 1 / ε ^ 2)
  have hle_inv := strictMonoOn_stdNormalInvCdf.monotoneOn ⟨by linarith [hq₂.2], hw₂_hi⟩
    ⟨by linarith [hq₁.2], hw₁_hi⟩
    (by linarith : 1 - (q₂ - (1 / ε ^ 2) * vStd f θ) ≤ 1 - (q₁ - (1 / ε ^ 2) * v))
  refine (bLow_le_bLowEps hf hθ hq₂ hε₂).trans ?_
  rw [bLowEps_def]; exact div_le_div_of_nonneg_right (by linarith) (by linarith [hε.2])

/-- Antitonicity of `B_θ^low` on `(𝒱_std, 1 / 2)` for `θ ∈ Θ₀`. -/
lemma bLow_antitone (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    AntitoneOn (bLow f θ) (Set.Ioo (vStd f θ) (1 / 2)) := fun q₁ hq₁ q₂ hq₂ hq₁₂ ↦ by
  have hv := vStd_pos (pos_of_mem_esStateZero hθ) hf θ; rw [bLow_def f θ q₁]
  refine le_csInf ((Set.nonempty_Ioo.mpr (sqrt_one_div_mul_vStd_lt_one hv hq₁)).image _) ?_
  rintro _ ⟨ε, hε₁, rfl⟩; dsimp only; rw [bLowEps_def]
  exact bLow_le_div_of_le hf hθ le_rfl hq₁ hq₂ hq₁₂ hε₁

/-- Pointwise bound `B_inf^high(q) ≤ B_θ^high(q)` for `θ ∈ Θ₀` and `q ∈ (0, 1 / 2)`. -/
lemma bInfHigh_le_bHigh (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) : bInfHigh f q ≤ bHigh f θ q := by
  rw [bInfHigh_def]; refine csInf_le ⟨0, ?_⟩ ⟨θ, hθ, rfl⟩
  rintro _ ⟨θ', hθ', rfl⟩; exact (bHigh_pos hf hθ' hq).le

/-- Upper bound `B_inf^high(q) ≤ 2 Φ⁻¹(1 - q)` for `q ∈ (0, 1 / 2)`. -/
lemma bInfHigh_le_two_invCdf (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) : bInfHigh f q ≤ 2 * stdNormalInvCdf (1 - q) := by
  obtain ⟨θ₀, hθ₀⟩ := esStateZero_nonempty hd
  exact (bInfHigh_le_bHigh hf hθ₀ hq).trans (bHigh_le hf hθ₀ hq)

/-- Uniform lower bound on `B_inf^high(q)` for `v ≥ supVStd f` and `ε > √(2 / (1 - 2 q) · v)`. -/
lemma div_le_bInfHigh_of_supVStd_le (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {q v ε : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hv_ge : supVStd f ≤ v)
    (hε : √(2 / (1 - 2 * q) * v) < ε) :
    2 * stdNormalInvCdf (1 - (q + (1 / ε ^ 2) * v)) / (1 + ε) ≤ bInfHigh f q := by
  rw [bInfHigh_def]; refine le_csInf ((esStateZero_nonempty hd).image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact bHigh_div_le_bHigh hf hθ hq hq le_rfl ((vStd_le_supVStd hf hθ).trans hv_ge) hε

/-- Uniform lower bound on `B_inf^high(q)` in terms of `supVStd f`. -/
lemma div_le_bInfHigh (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {q ε : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε : √(2 / (1 - 2 * q) * supVStd f) < ε) :
    2 * stdNormalInvCdf (1 - (q + (1 / ε ^ 2) * supVStd f)) / (1 + ε) ≤ bInfHigh f q :=
  div_le_bInfHigh_of_supVStd_le hd hf hq le_rfl hε

/-- Strict positivity `0 < B_inf^high(q)` for all `q ∈ (0, 1 / 2)`. -/
lemma bInfHigh_pos (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < bInfHigh f q := by
  let ε : ℝ := √(2 / (1 - 2 * q) * supVStd f) + 1
  have hε : √(2 / (1 - 2 * q) * supVStd f) < ε := by dsimp only [ε]; linarith
  obtain ⟨hu_lo, _, hε_pos⟩ := bHighEps_arg_bounds (supVStd_pos hd hf) hq hε
  have ht_pos := mul_pos (one_div_pos.mpr (sq_pos_of_pos hε_pos)) (supVStd_pos hd hf)
  have hinv_pos := stdNormalInvCdf_pos hu_lo (by linarith [hq.1])
  exact (div_pos (by linarith) (by linarith)).trans_le (div_le_bInfHigh hd hf hq hε)

/-- Antitonicity of `B_inf^high` on `(0, 1 / 2)`. -/
lemma bInfHigh_antitone (hd : 0 < d) (hf : SatisfiesAsm1 L U f) :
    AntitoneOn (bInfHigh f) (Set.Ioo (0 : ℝ) (1 / 2)) := fun q₁ hq₁ q₂ hq₂ hq₁₂ ↦ by
  rw [bInfHigh_def f q₁]; refine le_csInf ((esStateZero_nonempty hd).image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact (bInfHigh_le_bHigh hf hθ hq₂).trans (bHigh_antitone hf hθ hq₁ hq₂ hq₁₂)

/-- Pointwise bound `B_θ^low(q) ≤ B_sup^low(q)` for `θ ∈ Θ₀` and `q ∈ (supVStd f, 1 / 2)`. -/
lemma bLow_le_bSupLow (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    {q : ℝ} (hq : q ∈ Set.Ioo (supVStd f) (1 / 2)) : bLow f θ q ≤ bSupLow f q := by
  have hlt1 := sqrt_one_div_mul_vStd_lt_one (supVStd_pos (pos_of_mem_esStateZero hθ) hf) hq
  let ε : ℝ := (√(1 / q * supVStd f) + 1) / 2
  have hε : ε ∈ Set.Ioo (√(1 / q * supVStd f)) 1 :=
    ⟨by dsimp only [ε]; linarith, by dsimp only [ε]; linarith⟩
  rw [bSupLow_def]
  refine le_csSup ⟨2 * stdNormalInvCdf (1 - (q - (1 / ε ^ 2) * supVStd f)) / (1 - ε), ?_⟩
    ⟨θ, hθ, rfl⟩
  rintro _ ⟨θ', hθ', rfl⟩
  exact bLow_le_div_of_le hf hθ' (vStd_le_supVStd hf hθ') hq
    ⟨(vStd_le_supVStd hf hθ').trans_lt hq.1, hq.2⟩ le_rfl hε

/-- Lower bound `2 Φ⁻¹(1 - q) ≤ B_sup^low(q)` for `q ∈ (supVStd f, 1 / 2)`. -/
lemma two_invCdf_le_bSupLow (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {q : ℝ}
    (hq : q ∈ Set.Ioo (supVStd f) (1 / 2)) : 2 * stdNormalInvCdf (1 - q) ≤ bSupLow f q := by
  obtain ⟨θ₀, hθ₀⟩ := esStateZero_nonempty hd
  exact (le_bLow hf hθ₀ ⟨(vStd_le_supVStd hf hθ₀).trans_lt hq.1, hq.2⟩).trans
    (bLow_le_bSupLow hf hθ₀ hq)

/-- Positivity `0 < B_sup^low(q)` for `q ∈ (supVStd f, 1 / 2)`. -/
lemma bSupLow_pos (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {q : ℝ}
    (hq : q ∈ Set.Ioo (supVStd f) (1 / 2)) : 0 < bSupLow f q := by
  obtain ⟨θ₀, hθ₀⟩ := esStateZero_nonempty hd
  exact (bLow_pos hf hθ₀ ⟨(vStd_le_supVStd hf hθ₀).trans_lt hq.1, hq.2⟩).trans_le
    (bLow_le_bSupLow hf hθ₀ hq)

/-- Uniform upper bound on `B_sup^low(q)` for `v ≥ supVStd f` and `ε ∈ (√((1 / q) v), 1)`. -/
lemma bSupLow_le_div_of_supVStd_le (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {q v ε : ℝ}
    (hv_ge : supVStd f ≤ v) (hq : q ∈ Set.Ioo v (1 / 2))
    (hε : ε ∈ Set.Ioo (√(1 / q * v)) 1) :
    bSupLow f q ≤ 2 * stdNormalInvCdf (1 - (q - (1 / ε ^ 2) * v)) / (1 - ε) := by
  rw [bSupLow_def]; refine csSup_le ((esStateZero_nonempty hd).image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have hle := (vStd_le_supVStd hf hθ).trans hv_ge
  exact bLow_le_div_of_le hf hθ hle hq ⟨hle.trans_lt hq.1, hq.2⟩ le_rfl hε

/-- Uniform upper bound on `B_sup^low(q)` in terms of `supVStd f`. -/
lemma bSupLow_le_div (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {q ε : ℝ}
    (hq : q ∈ Set.Ioo (supVStd f) (1 / 2)) (hε : ε ∈ Set.Ioo (√(1 / q * supVStd f)) 1) :
    bSupLow f q ≤ 2 * stdNormalInvCdf (1 - (q - (1 / ε ^ 2) * supVStd f)) / (1 - ε) :=
  bSupLow_le_div_of_supVStd_le hd hf le_rfl hq hε

/-- Antitonicity of `B_sup^low` on `(supVStd f, 1 / 2)`. -/
lemma bSupLow_antitone (hd : 0 < d) (hf : SatisfiesAsm1 L U f) :
    AntitoneOn (bSupLow f) (Set.Ioo (supVStd f) (1 / 2)) := fun q₁ hq₁ q₂ hq₂ hq₁₂ ↦ by
  rw [bSupLow_def f q₂]; refine csSup_le ((esStateZero_nonempty hd).image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩; have hle := vStd_le_supVStd hf hθ
  exact (bLow_antitone hf hθ ⟨hle.trans_lt hq₁.1, hq₁.2⟩ ⟨hle.trans_lt hq₂.1, hq₂.2⟩ hq₁₂).trans
    (bLow_le_bSupLow hf hθ hq₁)

/-! ### Lemma 5 (`lemma:cases`): Admissible Probability Intervals and Step-Size Regimes -/

private lemma two_div_sqrt_two_pi : 2 / √(2 * Real.pi) = √(2 / Real.pi) := by
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  have hsqrt2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']; linarith

/-- Under Assumption 2 (`SatisfiesAsm2`), `sup_{θ ∈ Θ_0} 𝒱_std < 1 / 8` (Appendix E.3, L3190). -/
lemma supVStd_lt_one_eighth (hf2 : SatisfiesAsm2 f) : supVStd f < 1 / 8 := by
  have h := satisfiesAsm2_iff.mp hf2
  have hcdf_lt := stdNormalCdf_lt_one (kappaInf f / 2 * (1 / √(2 * Real.pi)))
  linarith [min_le_left (stdNormalCdf (kappaInf f / 2 * (1 / √(2 * Real.pi))) - 1 / 2)
    (1 - stdNormalCdf (kappaInf f / 2 * (3 / √(2 * Real.pi))))]

/-- Sufficient condition for `qLow ∈ intervalIq f` via antitonicity of `bSupLow`. -/
lemma mem_intervalIq_of_bSupLow_lt (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {q₀ qLow : ℝ}
    (hq₀ : q₀ ∈ Set.Ioo (supVStd f) (1 / 2)) (hb : bSupLow f q₀ < kappaInf f * √(2 / Real.pi))
    (hlt : q₀ < qLow) (hhi : qLow < 1 / 2) : qLow ∈ intervalIq f := by
  rw [intervalIq_def, Set.mem_Ioo]
  refine ⟨max_lt (hq₀.1.trans hlt) (lt_of_le_of_lt ?_ hlt), hhi⟩
  refine Real.sSup_le (fun q ⟨hq_Ioo, hq_ge⟩ ↦ ?_) ((supVStd_pos hd hf).trans hq₀.1).le
  by_contra hgt; push Not at hgt
  linarith [bSupLow_antitone hd hf hq₀ ⟨hq₀.1.trans hgt, hq_Ioo.2⟩ hgt.le]

/-- Lemma 5(i) (`lemma:cases`, L1011–1035; proof L3188–3235): `I_q` is a nonempty subset of
`(0, 1 / 2)`. -/
theorem lemma_cases_i (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (hf2 : SatisfiesAsm2 f) :
    (intervalIq f).Nonempty ∧ intervalIq f ⊆ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hv_pos := supVStd_pos hd hf
  have hsub : intervalIq f ⊆ Set.Ioo (0 : ℝ) (1 / 2) := fun q hq ↦ by
    rw [intervalIq_def, Set.mem_Ioo] at hq
    exact ⟨(hv_pos.trans_le (le_max_left _ _)).trans hq.1, hq.2⟩
  set c₁ : ℝ := kappaInf f / 2 * (1 / √(2 * Real.pi))
  have h4v : 4 * supVStd f < stdNormalCdf c₁ - 1 / 2 := by
    have := satisfiesAsm2_iff.mp hf2
    linarith [min_le_left (stdNormalCdf c₁ - 1 / 2)
      (1 - stdNormalCdf (kappaInf f / 2 * (3 / √(2 * Real.pi))))]
  have hcdf_lt := stdNormalCdf_lt_one c₁
  set m : ℝ := max (4 * supVStd f) (1 - stdNormalCdf c₁ + 4 * supVStd f)
  have hm_lt : m < 1 / 2 := max_lt (by linarith) (by linarith)
  let q₀ : ℝ := (m + 1 / 2) / 2
  have hm_lt_q₀ : m < q₀ := by dsimp only [q₀]; linarith
  have hq₀_gt4v : 4 * supVStd f < q₀ := (le_max_left _ _).trans_lt hm_lt_q₀
  have hq₀_gt_cdf : 1 - stdNormalCdf c₁ + 4 * supVStd f < q₀ := (le_max_right _ _).trans_lt hm_lt_q₀
  have hq₀_lt : q₀ < 1 / 2 := by dsimp only [q₀]; linarith
  have hq₀_Ioo : q₀ ∈ Set.Ioo (supVStd f) (1 / 2) :=
    ⟨(by linarith : supVStd f < 4 * supVStd f).trans hq₀_gt4v, hq₀_lt⟩
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (√(1 / q₀ * supVStd f)) 1 :=
    ⟨(Real.sqrt_lt' (by norm_num)).mpr (by rw [one_div_mul_eq_div,
      div_lt_iff₀ (hv_pos.trans hq₀_Ioo.1)]; linarith), by norm_num⟩
  have hb := bSupLow_le_div hd hf hq₀_Ioo hε
  have hinv_lt : stdNormalInvCdf (1 - q₀ + 4 * supVStd f) < c₁ := by
    rw [← stdNormalInvCdf_stdNormalCdf c₁]
    exact strictMonoOn_stdNormalInvCdf ⟨by linarith, by linarith⟩
      ⟨stdNormalCdf_pos c₁, hcdf_lt⟩ (by linarith)
  have h4c₁ : 4 * c₁ = kappaInf f * √(2 / Real.pi) := by
    rw [show 4 * c₁ = kappaInf f * (2 / √(2 * Real.pi)) by dsimp only [c₁]; ring,
      two_div_sqrt_two_pi]
  have hb_lt : bSupLow f q₀ < kappaInf f * √(2 / Real.pi) := by
    rw [show 2 * stdNormalInvCdf (1 - (q₀ - (1 / (1 / 2 : ℝ) ^ 2) * supVStd f)) / (1 - 1 / 2) =
      4 * stdNormalInvCdf (1 - q₀ + 4 * supVStd f) by
      rw [show 1 - (q₀ - (1 / (1 / 2 : ℝ) ^ 2) * supVStd f) = 1 - q₀ + 4 * supVStd f by ring]
      ring] at hb; linarith
  exact ⟨⟨(q₀ + 1 / 2) / 2, mem_intervalIq_of_bSupLow_lt hd hf hq₀_Ioo hb_lt
    (by linarith) (by linarith)⟩, hsub⟩

/-- Membership in `intervalIq f` implies `supVStd f < qLow`, `qLow < 1 / 2`, and
`bSupLow f qLow < κ_inf √(2 / π)`. -/
lemma mem_intervalIq_bounds (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {qLow : ℝ}
    (hqLow : qLow ∈ intervalIq f) :
    supVStd f < qLow ∧ qLow < 1 / 2 ∧ bSupLow f qLow < kappaInf f * √(2 / Real.pi) := by
  rw [intervalIq_def, Set.mem_Ioo, max_lt_iff] at hqLow; refine ⟨hqLow.1.1, hqLow.2, ?_⟩
  by_contra hnot; push Not at hnot
  have hle : qLow ≤ sSup {q : ℝ | q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      kappaInf f * √(2 / Real.pi) ≤ bSupLow f q} :=
    le_csSup ⟨1 / 2, fun _ hq ↦ hq.1.2.le⟩ ⟨⟨(supVStd_pos hd hf).trans hqLow.1.1, hqLow.2⟩, hnot⟩
  linarith [hqLow.1.2]

/-- Explicit sufficient condition `Φ((α_↓ / α_↑) Φ⁻¹(q^low)) < q < 1 / 2` for
`q ∈ I_q^high(q^low)` (Appendix E.3, L3285–3296). -/
lemma mem_intervalIqHigh_of_gt (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (p : ESParams)
    {qLow q : ℝ} (hqLow : qLow ∈ intervalIq f)
    (hq_lo : stdNormalCdf ((p.αDown / p.αUp) * stdNormalInvCdf qLow) < q) (hq_hi : q < 1 / 2) :
    q ∈ intervalIqHigh p f qLow := by
  obtain ⟨hv_lt, hqLow_hi, _⟩ := mem_intervalIq_bounds hd hf hqLow
  have hqLow_pos : 0 < qLow := (supVStd_pos hd hf).trans hv_lt
  set qBar : ℝ := stdNormalCdf ((p.αDown / p.αUp) * stdNormalInvCdf qLow)
  have hinv_qBar : stdNormalInvCdf (1 - qBar) =
      (p.αDown / p.αUp) * stdNormalInvCdf (1 - qLow) := by
    rw [show 1 - qBar = stdNormalCdf ((p.αDown / p.αUp) * stdNormalInvCdf (1 - qLow)) by
      rw [stdNormalInvCdf_one_sub hqLow_pos (by linarith), mul_neg, stdNormalCdf_neg],
      stdNormalInvCdf_stdNormalCdf]
  rw [intervalIqHigh_def, Set.mem_Ioo]
  refine ⟨lt_of_le_of_lt (csSup_le ((esStateZero_nonempty hd).image _) ?_) hq_lo, hq_hi⟩
  rintro _ ⟨θ, hθ, rfl⟩
  refine Real.sSup_le (fun q' ⟨hq'_Ioo, hq'_le⟩ ↦ ?_) (stdNormalCdf_pos _).le
  have hlow_ge := le_bLow hf hθ ⟨(vStd_le_supVStd hf hθ).trans_lt hv_lt, hqLow_hi⟩
  have hmul : 2 * stdNormalInvCdf (1 - qBar) ≤ 2 * stdNormalInvCdf (1 - q') := by
    rw [hinv_qBar]
    calc 2 * ((p.αDown / p.αUp) * stdNormalInvCdf (1 - qLow))
        = (p.αDown / p.αUp) * (2 * stdNormalInvCdf (1 - qLow)) := by ring
      _ ≤ (p.αDown / p.αUp) * ((p.αUp / p.αDown) * bHigh f θ q') :=
          mul_le_mul_of_nonneg_left (hlow_ge.trans hq'_le) (div_pos p.αDown_pos p.αUp_pos).le
      _ = bHigh f θ q' := by field_simp [p.αDown_pos.ne', p.αUp_pos.ne']
      _ ≤ 2 * stdNormalInvCdf (1 - q') := bHigh_le hf hθ hq'_Ioo
  by_contra hgt; push Not at hgt
  have := strictMonoOn_stdNormalInvCdf ⟨by linarith [hq'_Ioo.2], by linarith [hq'_Ioo.1]⟩
    ⟨by linarith [stdNormalCdf_lt_one ((p.αDown / p.αUp) * stdNormalInvCdf qLow)],
      by linarith [stdNormalCdf_pos ((p.αDown / p.αUp) * stdNormalInvCdf qLow)]⟩
    (by linarith : 1 - q' < 1 - qBar)
  linarith

/-- Every `I_q^high(q^low)` is contained in `(0, 1 / 2)`. -/
lemma intervalIqHigh_subset_Ioo (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ) (qLow : ℝ) :
    intervalIqHigh p f qLow ⊆ Set.Ioo (0 : ℝ) (1 / 2) := fun _ hq ↦ by
  rw [intervalIqHigh_def, Set.mem_Ioo] at hq
  refine ⟨(Real.sSup_nonneg ?_).trans_lt hq.1, hq.2⟩
  rintro _ ⟨_, _, rfl⟩; exact Real.sSup_nonneg fun _ hq' ↦ hq'.1.1.le

/-- Lemma 5(ii) (`lemma:cases`, L1037–1054; proof L3281–3296): for `q^low ∈ I_q`,
`I_q^high(q^low)` is a nonempty subset of `(0, 1 / 2)`. -/
theorem lemma_cases_ii (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (p : ESParams) {qLow : ℝ}
    (hqLow : qLow ∈ intervalIq f) :
    (intervalIqHigh p f qLow).Nonempty ∧ intervalIqHigh p f qLow ⊆ Set.Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨hv_lt, hqLow_hi, _⟩ := mem_intervalIq_bounds hd hf hqLow
  set qBar : ℝ := stdNormalCdf ((p.αDown / p.αUp) * stdNormalInvCdf qLow)
  have hqBar_lt : qBar < 1 / 2 := by
    rw [← stdNormalCdf_zero]
    exact strictMono_stdNormalCdf (mul_neg_of_pos_of_neg (div_pos p.αDown_pos p.αUp_pos)
      (stdNormalInvCdf_neg ((supVStd_pos hd hf).trans hv_lt) hqLow_hi))
  exact ⟨⟨(qBar + 1 / 2) / 2, mem_intervalIqHigh_of_gt hd hf p hqLow (by linarith) (by linarith)⟩,
    intervalIqHigh_subset_Ioo p f qLow⟩

/-- Pointwise separation `(α_↑ / α_↓) B_θ^high(q^high) < B_θ^low(q^low)` for
`q^high ∈ I_q^high(q^low)` and `θ ∈ Θ₀`. -/
lemma bHigh_lt_bLow_of_mem_intervalIqHigh {p : ESParams} {qLow qHigh : ℝ}
    (hqHigh : qHigh ∈ intervalIqHigh p f qLow) {θ : ESState d} (hθ : θ ∈ esStateZero d) :
    (p.αUp / p.αDown) * bHigh f θ qHigh < bLow f θ qLow := by
  have hqHigh_Ioo := intervalIqHigh_subset_Ioo p f qLow hqHigh
  rw [intervalIqHigh_def, Set.mem_Ioo] at hqHigh; by_contra hnot; push Not at hnot
  let S₂ : ESState d → Set ℝ := fun θ' ↦ {q : ℝ | q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    bLow f θ' qLow ≤ (p.αUp / p.αDown) * bHigh f θ' q}
  have hmem_θ : qHigh ≤ sSup (S₂ θ) := le_csSup ⟨1 / 2, fun _ hq ↦ hq.1.2.le⟩ ⟨hqHigh_Ioo, hnot⟩
  have hle_sup : sSup (S₂ θ) ≤ sSup ((fun θ' ↦ sSup (S₂ θ')) '' esStateZero d) := by
    refine le_csSup ⟨1 / 2, ?_⟩ ⟨θ, hθ, rfl⟩
    rintro _ ⟨_, _, rfl⟩; exact Real.sSup_le (fun _ hq ↦ hq.1.2.le) (by norm_num)
  linarith [hqHigh.1]

/-- Uniform separation `(α_↑ / α_↓) B_inf^high(q^high) < B_sup^low(q^low)` for `q^low ∈ I_q` and
`q^high ∈ I_q^high(q^low)`. -/
lemma bInfHigh_lt_bSupLow_of_mem_intervalIqHigh (hd : 0 < d) (hf : SatisfiesAsm1 L U f)
    {p : ESParams} {qLow qHigh : ℝ} (hqLow : qLow ∈ intervalIq f)
    (hqHigh : qHigh ∈ intervalIqHigh p f qLow) :
    (p.αUp / p.αDown) * bInfHigh f qHigh < bSupLow f qLow := by
  obtain ⟨θ₀, hθ₀⟩ := esStateZero_nonempty hd
  obtain ⟨hv_lt, hqLow_hi, _⟩ := mem_intervalIq_bounds hd hf hqLow
  calc (p.αUp / p.αDown) * bInfHigh f qHigh
      ≤ (p.αUp / p.αDown) * bHigh f θ₀ qHigh := mul_le_mul_of_nonneg_left
        (bInfHigh_le_bHigh hf hθ₀ (intervalIqHigh_subset_Ioo p f qLow hqHigh))
        (div_pos p.αUp_pos p.αDown_pos).le
    _ < bLow f θ₀ qLow := bHigh_lt_bLow_of_mem_intervalIqHigh hqHigh hθ₀
    _ ≤ bSupLow f qLow := bLow_le_bSupLow hf hθ₀ ⟨hv_lt, hqLow_hi⟩

private lemma bInfHigh_lt_bSupLow_of_gt (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {qLow q' : ℝ}
    (hqLow : qLow ∈ intervalIq f) (hlt : qLow < q') (hhi : q' < 1 / 2) :
    q' ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ bInfHigh f q' < bSupLow f qLow := by
  obtain ⟨hv_lt, hqLow_hi, _⟩ := mem_intervalIq_bounds hd hf hqLow
  have hq'_Ioo : q' ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨((supVStd_pos hd hf).trans hv_lt).trans hlt, hhi⟩
  refine ⟨hq'_Ioo, (bInfHigh_le_two_invCdf hd hf hq'_Ioo).trans_lt (lt_of_lt_of_le ?_
    (two_invCdf_le_bSupLow hd hf ⟨hv_lt, hqLow_hi⟩))⟩
  have hpos := (supVStd_pos hd hf).trans hv_lt
  have := strictMonoOn_stdNormalInvCdf ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith : 1 - q' < 1 - qLow)
  linarith

/-- Upper bound `Q ≤ q^low` for `q^low ∈ I_q`. -/
lemma constQ_le_self (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {qLow : ℝ}
    (hqLow : qLow ∈ intervalIq f) : constQ f qLow ≤ qLow := by
  obtain ⟨_, hqLow_hi, _⟩ := mem_intervalIq_bounds hd hf hqLow
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let q' : ℝ := min ((qLow + 1 / 2) / 2) (qLow + δ / 2)
  have hlt : qLow < q' := lt_min (by linarith) (by linarith)
  have hhi : q' < 1 / 2 := (min_le_left ((qLow + 1 / 2) / 2) (qLow + δ / 2)).trans_lt (by linarith)
  have hle : constQ f qLow ≤ q' := by
    rw [constQ_def]
    exact csInf_le ⟨0, fun _ hq ↦ hq.1.1.le⟩ (bInfHigh_lt_bSupLow_of_gt hd hf hqLow hlt hhi)
  exact (hle.trans (min_le_right _ _)).trans_lt (by linarith)

/-- Lower bound criterion on `Q`: if `q₀ ∈ (0, 1 / 2)` satisfies
`B_sup^low(q^low) ≤ B_inf^high(q₀)`, then `q₀ ≤ Q`. -/
lemma le_constQ_of_bSupLow_le_bInfHigh (hd : 0 < d) (hf : SatisfiesAsm1 L U f) {qLow q₀ : ℝ}
    (hqLow : qLow ∈ intervalIq f) (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hle : bSupLow f qLow ≤ bInfHigh f q₀) : q₀ ≤ constQ f qLow := by
  obtain ⟨_, hqLow_hi, _⟩ := mem_intervalIq_bounds hd hf hqLow
  have hne := bInfHigh_lt_bSupLow_of_gt hd hf hqLow (q' := (qLow + 1 / 2) / 2)
    (by linarith) (by linarith)
  rw [constQ_def]; refine le_csInf ⟨(qLow + 1 / 2) / 2, hne⟩ fun q ⟨hq_Ioo, hq_lt⟩ ↦ ?_
  by_contra hgt; push Not at hgt; linarith [bInfHigh_antitone hd hf hq_Ioo hq₀ hgt.le]

/-- Lemma 5(iii) (`lemma:cases`, Eq. `eq:def_Q`, L1073–1086; proof L3311–3350): for
`q^low ∈ I_q`, `0 < Q < 1 / 2`. -/
theorem lemma_cases_iii (hd : 0 < d) (hf : SatisfiesAsm1 L U f) (hf2 : SatisfiesAsm2 f)
    {qLow : ℝ} (hqLow : qLow ∈ intervalIq f) :
    0 < constQ f qLow ∧ constQ f qLow < 1 / 2 := by
  obtain ⟨_, hqLow_hi, hbSup_lt⟩ := mem_intervalIq_bounds hd hf hqLow
  refine ⟨?_, (constQ_le_self hd hf hqLow).trans_lt hqLow_hi⟩
  have hv_pos := supVStd_pos hd hf; have hv_lt := supVStd_lt_one_eighth hf2
  set c₂ : ℝ := kappaInf f / 2 * (3 / √(2 * Real.pi))
  have h4v : 4 * supVStd f < 1 - stdNormalCdf c₂ := by
    have := satisfiesAsm2_iff.mp hf2
    linarith [min_le_right (stdNormalCdf (kappaInf f / 2 * (1 / √(2 * Real.pi))) - 1 / 2)
      (1 - stdNormalCdf c₂)]
  let q₀ : ℝ := min (1 / 2 - 4 * supVStd f) (1 - stdNormalCdf c₂ - 4 * supVStd f) / 2
  have hq₀_pos : 0 < q₀ := div_pos (lt_min (by linarith) (by linarith)) two_pos
  have hq₀_lt_v : q₀ < 1 / 2 - 4 * supVStd f :=
    (div_lt_self (lt_min (by linarith) (by linarith)) one_lt_two).trans_le (min_le_left _ _)
  have hq₀_lt_c : q₀ < 1 - stdNormalCdf c₂ - 4 * supVStd f :=
    (div_lt_self (lt_min (by linarith) (by linarith)) one_lt_two).trans_le (min_le_right _ _)
  have hq₀_Ioo : q₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hq₀_pos, by linarith⟩
  have h12q₀ : 0 < 1 - 2 * q₀ := by linarith
  have hε : √(2 / (1 - 2 * q₀) * supVStd f) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num), div_mul_eq_mul_div, div_lt_iff₀ h12q₀]; linarith
  have hb := div_le_bInfHigh hd hf hq₀_Ioo hε
  have hinv_gt : c₂ < stdNormalInvCdf (1 - q₀ - 4 * supVStd f) := by
    rw [← stdNormalInvCdf_stdNormalCdf c₂]
    exact strictMonoOn_stdNormalInvCdf ⟨stdNormalCdf_pos c₂, stdNormalCdf_lt_one c₂⟩
      ⟨by linarith [stdNormalCdf_pos c₂], by linarith⟩ (by linarith)
  have h43c₂ : (4 / 3) * c₂ = kappaInf f * √(2 / Real.pi) := by
    rw [show (4 / 3) * c₂ = kappaInf f * (2 / √(2 * Real.pi)) by dsimp only [c₂]; ring,
      two_div_sqrt_two_pi]
  have hb_ge : kappaInf f * √(2 / Real.pi) ≤ bInfHigh f q₀ := by
    rw [show 2 * stdNormalInvCdf (1 - (q₀ + (1 / (1 / 2 : ℝ) ^ 2) * supVStd f)) / (1 + 1 / 2) =
      (4 / 3) * stdNormalInvCdf (1 - q₀ - 4 * supVStd f) by
      rw [show 1 - (q₀ + (1 / (1 / 2 : ℝ) ^ 2) * supVStd f) = 1 - q₀ - 4 * supVStd f by ring]
      ring] at hb; linarith
  exact hq₀_pos.trans_le (le_constQ_of_bSupLow_le_bInfHigh hd hf hqLow hq₀_Ioo
    (hbSup_lt.le.trans hb_ge))

/-- Lemma 5(iv) (`lemma:cases`, Eq. `eq:lemma:toosmall`, L1092–1094; proof L3352–3355): if
`σ̄ < B_inf^high(q^high)` for `q^high ∈ (0, 1 / 2)` and `θ ∈ Θ₀`, then
`q^high ≤ Pr[f(m + σ z) ≤ f(m)]`. -/
theorem lemma_cases_iv (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    {qHigh : ℝ} (hqHigh : qHigh ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hσ : normSigma f θ < bInfHigh f qHigh) :
    qHigh ≤ successProb f θ :=
  (cor_successprobability_large hf hθ hqHigh (hσ.le.trans (bInfHigh_le_bHigh hf hθ hqHigh))).le

/-- Lemma 5(v) (`lemma:cases`, Eq. `eq:lemma:toolarge`, L1096–1098; proof L3357–3362): if
`B_sup^low(q^low) < σ̄` for `q^low ∈ I_q` and `θ ∈ Θ₀`, then
`Pr[f(m + σ z) ≤ f(m)] ≤ q^low`. -/
theorem lemma_cases_v (hf : SatisfiesAsm1 L U f) {θ : ESState d} (hθ : θ ∈ esStateZero d)
    {qLow : ℝ} (hqLow : qLow ∈ intervalIq f) (hσ : bSupLow f qLow < normSigma f θ) :
    successProb f θ ≤ qLow := by
  obtain ⟨hv_lt, hqLow_hi, _⟩ := mem_intervalIq_bounds (pos_of_mem_esStateZero hθ) hf hqLow
  exact (cor_successprobability_small hf hθ
    ⟨(vStd_le_supVStd hf hθ).trans_lt hv_lt, hqLow_hi⟩
    ((bLow_le_bSupLow hf hθ ⟨hv_lt, hqLow_hi⟩).trans hσ.le)).le

/-- Lemma 5(vi) (`lemma:cases`, Eq. `eq:lemma:reasonable`, L1100–1102; proof L3364–3369): if
`σ̄ ≤ B_sup^low(q^low)` for `q^low ∈ I_q` and `θ ∈ Θ₀`, then `Q ≤ Pr[f(m + σ z) ≤ f(m)]`. -/
theorem lemma_cases_vi (hf : SatisfiesAsm1 L U f) (hf2 : SatisfiesAsm2 f) {θ : ESState d}
    (hθ : θ ∈ esStateZero d) {qLow : ℝ} (hqLow : qLow ∈ intervalIq f)
    (hσ : normSigma f θ ≤ bSupLow f qLow) : constQ f qLow ≤ successProb f θ := by
  obtain ⟨hQ_pos, hQ_lt⟩ := lemma_cases_iii (pos_of_mem_esStateZero hθ) hf hf2 hqLow
  by_contra hlt; push Not at hlt
  have hsp_nn := successProb_nonneg f θ; let q' : ℝ := (successProb f θ + constQ f qLow) / 2
  have hq'_Ioo : q' ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨by dsimp only [q']; linarith, by dsimp only [q']; linarith⟩
  have hge : bSupLow f qLow ≤ bInfHigh f q' := by
    by_contra hlt_b; push Not at hlt_b
    have hle_q' : constQ f qLow ≤ q' := by
      rw [constQ_def]; exact csInf_le ⟨0, fun _ hq ↦ hq.1.1.le⟩ ⟨hq'_Ioo, hlt_b⟩
    dsimp only [q'] at hle_q'; linarith
  have hgt := cor_successprobability_large hf hθ hq'_Ioo
    (hσ.trans (hge.trans (bInfHigh_le_bHigh hf hθ hq'_Ioo)))
  dsimp only [q'] at hgt; linarith

/-- Existence of `q^low ∈ I_q` and `q^high ∈ I_q^high(q^low)` bracketing `p_target` whenever
`p_target ∈ I_q` (Definition 4, Eq. `eq:ptarget_condition`, L1332–1338). -/
theorem exists_qLow_qHigh_of_mem_intervalIq (hd : 0 < d) (hf : SatisfiesAsm1 L U f)
    (p : ESParams) (hp : p.pTarget ∈ intervalIq f) :
    ∃ qLow qHigh, qLow ∈ intervalIq f ∧ qHigh ∈ intervalIqHigh p f qLow ∧
      qLow < p.pTarget ∧ p.pTarget < qHigh := by
  rw [intervalIq_def, Set.mem_Ioo] at hp
  set a : ℝ := max (supVStd f)
    (sSup {q : ℝ | q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ kappaInf f * √(2 / Real.pi) ≤ bSupLow f q})
  let qLow : ℝ := (a + p.pTarget) / 2
  have hqLow_mem : qLow ∈ intervalIq f := by
    rw [intervalIq_def, Set.mem_Ioo]
    exact ⟨by dsimp only [qLow, a]; linarith [hp.1], by dsimp only [qLow]; linarith [hp.1, hp.2]⟩
  obtain ⟨⟨q₀, hq₀⟩, _⟩ := lemma_cases_ii hd hf p hqLow_mem
  rw [intervalIqHigh_def, Set.mem_Ioo] at hq₀
  set b : ℝ := sSup ((fun θ ↦ sSup {q : ℝ | q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    bLow f θ qLow ≤ (p.αUp / p.αDown) * bHigh f θ q}) '' esStateZero d)
  have hmax_lt : max b p.pTarget < 1 / 2 := max_lt (hq₀.1.trans hq₀.2) hp.2
  let qHigh : ℝ := (max b p.pTarget + 1 / 2) / 2
  have hqHigh_mem : qHigh ∈ intervalIqHigh p f qLow := by
    rw [intervalIqHigh_def, Set.mem_Ioo]
    exact ⟨(le_max_left b p.pTarget).trans_lt (by dsimp only [qHigh]; linarith),
      by dsimp only [qHigh]; linarith⟩
  exact ⟨qLow, qHigh, hqLow_mem, hqHigh_mem, by dsimp only [qLow]; linarith [hp.1],
    (le_max_right b p.pTarget).trans_lt (by dsimp only [qHigh]; linarith)⟩

end Papers.arxiv_2209_12467
