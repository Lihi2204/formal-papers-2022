module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Vishaal Krishnan,
   Fabio Pasqualetti, "Data-Driven Feedback Linearization using the Koopman Generator",
   arXiv:2210.05046 (v1), https://arxiv.org/abs/2210.05046. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2210_05046.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Koopman Generator Equivalence, Brunovsky Normal Form, and Input-Output Example

This module formalizes Section II of `arXiv:2210.05046v1` under standard Lean axioms, covering
the equivalence between the Lie derivative and the `L²` infinitesimal generator of the Koopman
semigroup, the model-based feedback-linearizing transformation into controllable/observable
Brunovsky canonical form, and the three-dimensional nonlinear example illustrating input-output
versus full-state feedback linearizability.

## Main declarations

* `Papers.«arxiv-2210.05046».hasDerivWithinAt_koopmanOp_zero`,
  `Papers.«arxiv-2210.05046».tendsto_koopmanOp_diffQuotient_lieDeriv`: pointwise right-hand
  differentiability of the Koopman composition family at `t = 0` with derivative `lieDeriv f φ`.
* `Papers.«arxiv-2210.05046».lieDeriv_ae_eq_of_hasKoopmanGeneratorL2`: almost-everywhere
  agreement between `lieDeriv f φ` and any `L²(X)` Koopman generator `Lφ` on an open set `X`.
* `Papers.«arxiv-2210.05046».hasKoopmanGeneratorL2_lieDeriv_of_lipschitzOnWith`,
  `Papers.«arxiv-2210.05046».hasKoopmanGeneratorL2_iff_ae_eq_lieDeriv`: existence and complete
  `L²(X)` characterization of the Koopman generator for a Lipschitz vector field on a bounded
  open state domain `X`.
* `Papers.«arxiv-2210.05046».lieDeriv_linearComb_left`: `C⁰`-module linearity of `lieDeriv` in
  functional linear combinations of vector fields.
* `Papers.«arxiv-2210.05046».hasDerivAt_stateTransform_eq_brunovsky`,
  `Papers.«arxiv-2210.05046».isControllable_brunovsky`,
  `Papers.«arxiv-2210.05046».brunovskyC`,
  `Papers.«arxiv-2210.05046».isObservable_brunovsky`: feedback linearization into Brunovsky
  normal form together with controllability and observability of the canonical pair.
* `Papers.«arxiv-2210.05046».example1F`, `Papers.«arxiv-2210.05046».example1G`,
  `Papers.«arxiv-2210.05046».example1Output`,
  `Papers.«arxiv-2210.05046».adVecField_example1_one`,
  `Papers.«arxiv-2210.05046».adVecField_example1_eq_zero_of_two_le`,
  `Papers.«arxiv-2210.05046».lieBracket_example1G_adVecField_one`,
  `Papers.«arxiv-2210.05046».example1_lieBracket_mem_span`,
  `Papers.«arxiv-2210.05046».example1_rank_eq_one_on_x2_axis`,
  `Papers.«arxiv-2210.05046».example1_rank_ne_two_at_e2`,
  `Papers.«arxiv-2210.05046».example1_finrank_span_eq_two_iff`,
  `Papers.«arxiv-2210.05046».example1_finrank_all_adVecField_le_two`,
  `Papers.«arxiv-2210.05046».example1_finrank_all_adVecField_lt_finrank`,
  `Papers.«arxiv-2210.05046».example1_hasRelativeDegreeOn_two`: complete Lie-algebraic and
  relative-degree analysis of the three-dimensional nonlinear example.

## Source correspondence

* `main_2.tex` (`arXiv:2210.05046v1`):
  - Subsection II-A (`\label{lemma:Koopman-lieder}`, lines 421–526):
    `hasDerivWithinAt_koopmanOp_zero`, `tendsto_koopmanOp_diffQuotient_lieDeriv`,
    `lieDeriv_ae_eq_of_hasKoopmanGeneratorL2`,
    `hasKoopmanGeneratorL2_lieDeriv_of_lipschitzOnWith`,
    `hasKoopmanGeneratorL2_iff_ae_eq_lieDeriv`, `lieDeriv_linearComb_left`.
  - Subsection II-B (`\label{eqn:FL-transform}`, `\label{eqn:lin-sys-FL}`, lines 527–569):
    `hasDerivAt_stateTransform_eq_brunovsky`, `isControllable_brunovsky`, `brunovskyC`,
    `isObservable_brunovsky`.
  - Subsection II-B Example 1 (lines 571–580): `example1F`, `example1G`, `example1Output`,
    `adVecField_example1_one`, `adVecField_example1_eq_zero_of_two_le`,
    `lieBracket_example1G_adVecField_one`, `example1_lieBracket_mem_span`,
    `example1_rank_eq_one_on_x2_axis`, `example1_rank_ne_two_at_e2`,
    `example1_finrank_span_eq_two_iff`, `example1_finrank_all_adVecField_le_two`,
    `example1_finrank_all_adVecField_lt_finrank`, `example1_hasRelativeDegreeOn_two`.

## Formalization notes

* Line 579 of `main_2.tex` (`arXiv:2210.05046v1`) asserts that the distribution
  `Δ(x) = span {g(x), ad_f g(x)}` in Example 1 has rank `2` for all `x ∈ ℝ³`. Along the entire
  `x₂`-axis `x = (0, s, 0)`, `g(x) = (0, -2s, 0) = -s • (0, 2, 0) = -s • ad_f g(x)`, so
  `dim Δ(x) = 1` (`example1_rank_eq_one_on_x2_axis`, `example1_rank_ne_two_at_e2`); rank `2`
  holds if and only if `x₀ ≠ 0 ∨ x₂ ≠ 0` (`example1_finrank_span_eq_two_iff`). Since
  `dim Δ(x) ≤ 2 < 3` everywhere, the downstream conclusion that the system is uncontrollable
  and only input-output feedback linearizable remains valid. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_05046

open Set Filter Matrix MeasureTheory
open scoped Topology ContDiff NNReal ENNReal

/-! ### 1. Pointwise and `L²` Koopman generator equivalence -/

section KoopmanGenerator

/-- Right-hand derivative of the Koopman trajectory `t ↦ (K_t φ)(x)` at `t = 0` equals the Lie
derivative `(L_f φ)(x)` for any differentiable observable `φ` and `x ∈ X`. -/
theorem hasDerivWithinAt_koopmanOp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {X : Set E} {s : E → ℝ → E} {φ : E → ℝ} {x : E}
    (hs : IsAutonomousFlowOn f X s) (hx : x ∈ X) (hφ : DifferentiableAt ℝ φ x) :
    HasDerivWithinAt (fun t ↦ koopmanOp s t φ x) (lieDeriv f φ x) (Set.Ici 0) 0 := by
  obtain ⟨hs0, _, hsd⟩ := isAutonomousFlowOn_iff.mp hs x hx
  have hsd0 : HasDerivWithinAt (s x) (f x) (Set.Ici 0) 0 := by simpa [hs0] using hsd 0 le_rfl
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ x) (s x 0) := hs0.symm ▸ hφ.hasFDerivAt
  simpa only [Function.comp_def, koopmanOp_apply, lieDeriv_apply] using
    hφ0.comp_hasDerivWithinAt 0 hsd0

/-- Pointwise convergence of the right-hand Koopman difference quotients to `(L_f φ)(x)` as
`h → 0⁺`. -/
theorem tendsto_koopmanOp_diffQuotient_lieDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {X : Set E} {s : E → ℝ → E} {φ : E → ℝ} {x : E}
    (hs : IsAutonomousFlowOn f X s) (hx : x ∈ X) (hφ : DifferentiableAt ℝ φ x) :
    Tendsto (fun h : ℝ ↦ |h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x) - lieDeriv f φ x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_koopmanOp_zero hs hx hφ)
  have hset : (Set.Ici (0 : ℝ) \ {0}) = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  have hsl : slope (fun t ↦ koopmanOp s t φ x) 0 =
      fun h : ℝ ↦ h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x) := by
    ext h; simp [slope_def_field, div_eq_inv_mul]
  rw [hset, hsl] at hslope
  have hsub : Tendsto (fun h : ℝ ↦ h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x) -
      lieDeriv f φ x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hslope.sub_const (lieDeriv f φ x)
  simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp hsub

/-- Pointwise `C⁰`-linearity of the Lie derivative in functional linear combinations
`k₁ • f₁ + k₂ • f₂` of vector fields. -/
theorem lieDeriv_linearComb_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k₁ k₂ : E → ℝ) (f₁ f₂ : E → E) (φ : E → ℝ) (x : E) :
    lieDeriv (fun y ↦ k₁ y • f₁ y + k₂ y • f₂ y) φ x =
      k₁ x * lieDeriv f₁ φ x + k₂ x * lieDeriv f₂ φ x := by
  change lieDeriv ((fun y ↦ k₁ y • f₁ y) + (fun y ↦ k₂ y • f₂ y)) φ x = _
  rw [lieDeriv_add_left, lieDeriv_smul_left, lieDeriv_smul_left]

/-- On an open domain `X ⊆ ℝⁿ`, if `φ` is `C¹` on `X` and `Lφ` is an `L²(X)` Koopman generator
for an autonomous flow `s` of `f`, then `lieDeriv f φ` agrees with `Lφ` almost everywhere on
`X`. -/
theorem lieDeriv_ae_eq_of_hasKoopmanGeneratorL2 {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {s : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {φ Lφ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hX : IsOpen X) (hs : IsAutonomousFlowOn f X s)
    (hφ : ContDiffOn ℝ 1 φ X) (hgen : HasKoopmanGeneratorL2 s X φ Lφ) :
    lieDeriv f φ =ᵐ[MeasureTheory.volume.restrict X] Lφ := by
  let μ := MeasureTheory.volume.restrict X
  let q : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun h x ↦ h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x)
  have hinm : TendstoInMeasure μ q (𝓝[>] (0 : ℝ)) Lφ :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (by positivity)
      (hasKoopmanGeneratorL2_iff.mp hgen).2.2.2
  obtain ⟨ns, hns_lim, hns_ae⟩ := hinm.exists_seq_tendsto_ae'
  filter_upwards [ae_restrict_mem hX.measurableSet, hns_ae] with x hx hx_lim
  have hφx : DifferentiableAt ℝ φ x :=
    (hφ.differentiableOn one_ne_zero).differentiableAt (hX.mem_nhds hx)
  have hsub : Tendsto (fun h : ℝ ↦ q h x - lieDeriv f φ x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa [q, Real.norm_eq_abs] using tendsto_koopmanOp_diffQuotient_lieDeriv hs hx hφx)
  have hpt : Tendsto (fun h : ℝ ↦ q h x) (𝓝[>] (0 : ℝ)) (𝓝 (lieDeriv f φ x)) := by
    simpa using hsub.add_const (lieDeriv f φ x)
  exact tendsto_nhds_unique (hpt.comp hns_lim) hx_lim

private lemma continuousOn_flow_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {X : Set E} {s : E → ℝ → E}
    (hs : IsAutonomousFlowOn f X s) {x : E} (hx : x ∈ X) (b : ℝ) :
    ContinuousOn (s x) (Set.Icc 0 b) := fun t ht ↦
  ((isAutonomousFlowOn_iff.mp hs x hx).2.2 t ht.1).continuousWithinAt.mono Set.Icc_subset_Ici_self

private lemma continuousOn_flow_state {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {X : Set E} {s : E → ℝ → E} {K : ℝ≥0}
    (hf : LipschitzOnWith K f X) (hs : IsAutonomousFlowOn f X s) {h : ℝ} (hh : 0 ≤ h) :
    ContinuousOn (fun x ↦ s x h) X := by
  refine (LipschitzOnWith.of_dist_le_mul
    (K := ⟨Real.exp (K * h), (Real.exp_pos _).le⟩) fun x hx y hy ↦ ?_).continuousOn
  obtain ⟨hsx0, hsx_mem, hsx_d⟩ := isAutonomousFlowOn_iff.mp hs x hx
  obtain ⟨hsy0, hsy_mem, hsy_d⟩ := isAutonomousFlowOn_iff.mp hs y hy
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ ↦ f) (s := fun _ ↦ X) (K := K) (a := 0) (b := h) (δ := dist x y)
    (fun _ _ ↦ hf) (continuousOn_flow_Icc hs hx h)
    (fun t ht ↦ (hsx_d t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)) (fun t ht ↦ hsx_mem t ht.1)
    (continuousOn_flow_Icc hs hy h)
    (fun t ht ↦ (hsy_d t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)) (fun t ht ↦ hsy_mem t ht.1)
    (by simp [hsx0, hsy0]) h ⟨hh, le_rfl⟩
  rw [sub_zero] at hdist
  exact hdist.trans_eq (mul_comm _ _)

private lemma norm_koopman_diffQuotient_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X U : Set (EuclideanSpace ℝ (Fin n))}
    {s : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hs : IsAutonomousFlowOn f X s) (hU : IsOpen U) (hXU : X ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) (hM : ∀ y ∈ X, ‖lieDeriv f φ y‖ ≤ M)
    {h : ℝ} (hh : 0 < h) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    ‖h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x)‖ ≤ M := by
  obtain ⟨_, hs_mem, hs_deriv⟩ := isAutonomousFlowOn_iff.mp hs x hx
  have hcont_comp : ContinuousOn (fun t ↦ φ (s x t)) (Set.Icc 0 h) :=
    hφ.continuousOn.comp (continuousOn_flow_Icc hs hx h) (fun t ht ↦ hXU (hs_mem t ht.1))
  have hderiv_comp : ∀ t ∈ Set.Ico 0 h,
      HasDerivWithinAt (fun τ ↦ φ (s x τ)) (lieDeriv f φ (s x t)) (Set.Ici t) t := by
    intro t ht
    have hφ_diff : DifferentiableAt ℝ φ (s x t) :=
      (hφ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hXU (hs_mem t ht.1)))
    have hst_deriv := (hs_deriv t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)
    simpa only [Function.comp_def, lieDeriv_apply] using
      hφ_diff.hasFDerivAt.comp_hasDerivWithinAt t hst_deriv
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment
    hcont_comp hderiv_comp (fun t ht ↦ hM (s x t) (hs_mem t ht.1)) h ⟨hh.le, le_rfl⟩
  rw [sub_zero] at hmvt
  rw [koopmanOp_apply, koopmanOp_apply, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  exact (inv_mul_le_iff₀ hh).mpr (by simpa [mul_comm] using hmvt)

/-- For a Lipschitz vector field `f` on a bounded open set `X ⊆ ℝⁿ` and an observable `φ` that is
`C¹` on an open neighborhood `U` of `closure X`, the Lie derivative `lieDeriv f φ` is an `L²(X)`
infinitesimal generator of the Koopman family `{K_t}_{t ≥ 0}`. -/
theorem hasKoopmanGeneratorL2_lieDeriv_of_lipschitzOnWith {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X U : Set (EuclideanSpace ℝ (Fin n))}
    {s : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hX : IsOpen X) (hbdd : Bornology.IsBounded X) (hf : LipschitzOnWith K f X)
    (hs : IsAutonomousFlowOn f X s) (hU : IsOpen U) (hcl : closure X ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) :
    HasKoopmanGeneratorL2 s X φ (lieDeriv f φ) := by
  let μ := MeasureTheory.volume.restrict X
  have hfin : Fact (MeasureTheory.volume X < (⊤ : ℝ≥0∞)) := ⟨hbdd.measure_lt_top⟩
  have hXU : X ⊆ U := subset_closure.trans hcl
  obtain ⟨Rx, hRx_pos, hRx⟩ := hbdd.exists_pos_norm_le
  have hex_Mf : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ y ∈ X, ‖f y‖ ≤ Mf := by
    by_cases hXne : X.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hXne
      refine ⟨‖f x₀‖ + (K : ℝ) * (2 * Rx), by positivity, fun y hy ↦ ?_⟩
      have hd : dist (f y) (f x₀) ≤ (K : ℝ) * dist y x₀ := hf.dist_le_mul y hy x₀ hx₀
      have hdy : dist y x₀ ≤ 2 * Rx := by
        rw [dist_eq_norm]
        exact (norm_sub_le y x₀).trans ((add_le_add (hRx y hy) (hRx x₀ hx₀)).trans_eq (by ring))
      have hnorm : ‖f y‖ ≤ ‖f x₀‖ + dist (f y) (f x₀) := by
        rw [dist_eq_norm]; exact norm_le_insert' (f y) (f x₀)
      exact hnorm.trans (add_le_add_right (hd.trans
        (mul_le_mul_of_nonneg_left hdy (NNReal.coe_nonneg K))) _)
    · exact ⟨0, le_rfl, fun y hy ↦ absurd ⟨y, hy⟩ hXne⟩
  obtain ⟨Mf, hMf_nonneg, hMf⟩ := hex_Mf
  have hfdU : ContinuousOn (fderiv ℝ φ) U := by
    have hfdW : ContDiffOn ℝ (0 : ℕ∞) (fderivWithin ℝ φ U) U :=
      hφ.fderivWithin hU.uniqueDiffOn (by simp)
    exact hfdW.continuousOn.congr fun y hy ↦ (fderivWithin_of_isOpen hU hy).symm
  obtain ⟨Mφ, hMφ⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn (hfdU.mono hcl)
  let M : ℝ := max 0 (max 0 Mφ * Mf)
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  have hlie_bound : ∀ y ∈ X, ‖lieDeriv f φ y‖ ≤ M := by
    intro y hy
    have h1 : ‖fderiv ℝ φ y‖ ≤ max 0 Mφ := (hMφ y (subset_closure hy)).trans (le_max_right _ _)
    calc
      ‖lieDeriv f φ y‖ = ‖fderiv ℝ φ y (f y)‖ := by rw [lieDeriv_apply]
      _ ≤ ‖fderiv ℝ φ y‖ * ‖f y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max 0 Mφ * Mf := mul_le_mul h1 (hMf y hy) (norm_nonneg _) (le_max_left _ _)
      _ ≤ M := le_max_right _ _
  have hlie_aesm : AEStronglyMeasurable (lieDeriv f φ) μ :=
    (((hfdU.mono hXU).clm_apply hf.continuousOn).congr
      fun y _ ↦ lieDeriv_apply f φ y).aestronglyMeasurable hX.measurableSet
  have hlie_memLp : MemLp (lieDeriv f φ) 2 μ := by
    refine MemLp.of_bound hlie_aesm M ?_
    filter_upwards [ae_restrict_mem hX.measurableSet] with y hy using hlie_bound y hy
  let q : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun h x ↦ h⁻¹ * (koopmanOp s h φ x - koopmanOp s 0 φ x)
  have hq_aesm : ∀ {h : ℝ}, 0 < h → AEStronglyMeasurable (q h) μ := by
    intro h hh
    have hmaps (t : ℝ) (ht : 0 ≤ t) : Set.MapsTo (fun x ↦ s x t) X U :=
      fun x hx ↦ hXU ((isAutonomousFlowOn_iff.mp hs x hx).2.1 t ht)
    have hcont_raw : ContinuousOn (fun x ↦ h⁻¹ * (φ (s x h) - φ (s x 0))) X :=
      continuousOn_const.mul
        ((hφ.continuousOn.comp (continuousOn_flow_state hf hs hh.le) (hmaps h hh.le)).sub
          (hφ.continuousOn.comp (continuousOn_flow_state hf hs le_rfl) (hmaps 0 le_rfl)))
    have hcont_q : ContinuousOn (q h) X :=
      hcont_raw.congr fun x _ ↦ by simp [q, koopmanOp_apply]
    exact hcont_q.aestronglyMeasurable hX.measurableSet
  have hq_memLp : ∀ᶠ h in 𝓝[>] (0 : ℝ), MemLp (q h) 2 μ := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    refine MemLp.of_bound (hq_aesm hh) M ?_
    filter_upwards [ae_restrict_mem hX.measurableSet] with x hx
      using norm_koopman_diffQuotient_le hs hU hXU hφ hlie_bound hh hx
  refine hasKoopmanGeneratorL2_iff.mpr ⟨hX.measurableSet, hlie_memLp, hq_memLp, ?_⟩
  let C : ℝ≥0∞ := (ENNReal.ofReal (2 * M)) ^ (2 : ℝ)
  have hC_ne_top : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hlint : Tendsto (fun h : ℝ ↦ ∫⁻ x, ‖q h x - lieDeriv f φ x‖ₑ ^ (2 : ℝ) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdom := MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence'
      (μ := μ) (l := 𝓝[>] (0 : ℝ)) (F := fun h x ↦ ‖q h x - lieDeriv f φ x‖ₑ ^ (2 : ℝ))
      (f := fun _ ↦ 0) (bound := fun _ ↦ C) ?_ ?_ ?_ ?_
    · simpa using hdom
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (ENNReal.continuous_rpow_const (y := (2 : ℝ))).measurable.comp_aemeasurable
        ((hq_aesm hh).sub hlie_aesm).eNorm
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards [ae_restrict_mem hX.measurableSet] with x hx
      have hdiff : ‖q h x - lieDeriv f φ x‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans ((add_le_add
          (norm_koopman_diffQuotient_le hs hU hXU hφ hlie_bound hh hx)
          (hlie_bound x hx)).trans_eq (by ring))
      rw [← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdiff) (by positivity)
    · rw [MeasureTheory.lintegral_const]
      exact ENNReal.mul_ne_top hC_ne_top (MeasureTheory.measure_ne_top μ Set.univ)
    · filter_upwards [ae_restrict_mem hX.measurableSet] with x hx
      have hφx : DifferentiableAt ℝ φ x :=
        (hφ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hXU hx))
      have hnorm0 : Tendsto (fun h : ℝ ↦ ENNReal.ofReal ‖q h x - lieDeriv f φ x‖)
          (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.tendsto_ofReal (by
          simpa [q, Real.norm_eq_abs] using tendsto_koopmanOp_diffQuotient_lieDeriv hs hx hφx)
      have henorm0 : Tendsto (fun h : ℝ ↦ ‖q h x - lieDeriv f φ x‖ₑ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [ofReal_norm, ENNReal.ofReal_zero] using hnorm0
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2)]
        using ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp henorm0
  have hrpow_half : Tendsto (fun z : ℝ≥0∞ ↦ z ^ (1 / (2 : ℝ))) (𝓝 0) (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      using (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0
  refine (hrpow_half.comp hlint).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have heq := MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (p := 2) (by norm_num) (by norm_num) ((hq_aesm hh).sub hlie_aesm)
  have htoReal : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [htoReal] at heq
  exact heq.symm

/-- Complete `L²(X)` characterization of Koopman generators for Lipschitz flows on bounded open
domains: `Lφ` generates `{K_t}_{t ≥ 0}` in `L²(X)` if and only if `Lφ ∈ L²(X)` and
`Lφ =ᵐ[volume.restrict X] lieDeriv f φ`. -/
theorem hasKoopmanGeneratorL2_iff_ae_eq_lieDeriv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X U : Set (EuclideanSpace ℝ (Fin n))}
    {s : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {φ Lφ : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hX : IsOpen X) (hbdd : Bornology.IsBounded X) (hf : LipschitzOnWith K f X)
    (hs : IsAutonomousFlowOn f X s) (hU : IsOpen U) (hcl : closure X ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) :
    HasKoopmanGeneratorL2 s X φ Lφ ↔
      MeasureTheory.MemLp Lφ 2 (MeasureTheory.volume.restrict X) ∧
        Lφ =ᵐ[MeasureTheory.volume.restrict X] lieDeriv f φ := by
  have hexist := hasKoopmanGeneratorL2_lieDeriv_of_lipschitzOnWith hX hbdd hf hs hU hcl hφ
  constructor
  · intro hgen
    exact ⟨(hasKoopmanGeneratorL2_iff.mp hgen).2.1,
      (lieDeriv_ae_eq_of_hasKoopmanGeneratorL2 hX hs
        (hφ.mono (subset_closure.trans hcl)) hgen).symm⟩
  · rintro ⟨hmem, hae⟩
    obtain ⟨hmeas, _, hq_mem, hq_tend⟩ := hasKoopmanGeneratorL2_iff.mp hexist
    refine hasKoopmanGeneratorL2_iff.mpr ⟨hmeas, hmem, hq_mem, hq_tend.congr fun h ↦ ?_⟩
    refine MeasureTheory.eLpNorm_congr_ae ?_
    filter_upwards [hae] with x hx using by rw [hx]

end KoopmanGenerator

/-! ### 2. Model-based feedback linearization and Brunovsky canonical form -/

section BrunovskyLinearization

/-- Under a relative-degree-`r` output `h` and the linearizing feedback law
`u = α(x) + β(x) v`, trajectories of the control-affine system `ẋ = f(x) + u g(x)` map via
`z = stateTransform f r h x` to solutions of the Brunovsky chain `ż = A z + B v`. -/
theorem hasDerivAt_stateTransform_eq_brunovsky {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → E} {X : Set E} {r : ℕ} {h : E → ℝ} {x : ℝ → E} {v : ℝ → ℝ}
    {t : ℝ} (hU : IsOpen X) (hr : HasRelativeDegreeOn f g X r h)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f X) (hh : ContDiffOn ℝ (r : ℕ) h X)
    (hx : x t ∈ X)
    (hxd : HasDerivAt x (controlAffineSys f g (x t)
      (linearizingAlpha f g r h (x t) + linearizingBeta f g r h (x t) * v t)) t) :
    HasDerivAt (fun τ ↦ stateTransform f r h (x τ))
      (brunovskyA r *ᵥ stateTransform f r h (x t) + (brunovskyB r *ᵥ fun _ ↦ v t)) t := by
  rw [hasDerivAt_pi]
  intro i
  obtain ⟨_, hr_zero, hr_ne⟩ := hasRelativeDegreeOn_iff.mp hr
  have hi_smooth : ContDiffOn ℝ (1 : ℕ) ((lieDeriv f)^[(i : ℕ)] h) X := by
    refine contDiffOn_lieDeriv_iterate hU 1 (i : ℕ) (hf.of_le ?_) (hh.of_le ?_) <;>
    · norm_cast; omega
  have hi_diff : DifferentiableAt ℝ ((lieDeriv f)^[(i : ℕ)] h) (x t) :=
    (hi_smooth.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  let ut : ℝ := linearizingAlpha f g r h (x t) + linearizingBeta f g r h (x t) * v t
  have hcomp : HasDerivAt (fun τ ↦ stateTransform f r h (x τ) i)
      (fderiv ℝ ((lieDeriv f)^[(i : ℕ)] h) (x t) (controlAffineSys f g (x t) ut)) t := by
    simpa only [Function.comp_def, stateTransform_apply] using
      hi_diff.hasFDerivAt.comp_hasDerivAt t hxd
  refine hcomp.congr_deriv ?_
  rw [controlAffineSys_apply, map_add, map_smul, smul_eq_mul, ← lieDeriv_apply, ← lieDeriv_apply,
    ← lieDeriv_iterate_succ_apply, Pi.add_apply, brunovskyA_mulVec_apply]
  have hb : (brunovskyB r *ᵥ fun _ : Fin 1 ↦ v t) i =
      if (i : ℕ) + 1 = r then v t else 0 := by
    simp only [mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, brunovskyB_apply]
    split_ifs <;> ring
  rw [hb]
  rcases lt_or_eq_of_le (Nat.add_one_le_of_lt i.2) with hlt | heq
  · rw [dite_eq_left_of_eq_true (eq_true hlt),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc (ne_of_lt hlt)),
      hr_zero (i : ℕ) hlt (x t) hx, stateTransform_apply]
    ring
  · have hlt : ¬ ((i : ℕ) + 1 < r) := by omega
    have hi_eq : (i : ℕ) = r - 1 := by omega
    have hlg_ne : lieDeriv g ((lieDeriv f)^[r - 1] h) (x t) ≠ 0 := hr_ne (x t) hx
    rw [dite_eq_right_of_eq_false (eq_false hlt), ite_eq_left_iff.mpr (fun hc ↦ absurd heq hc),
      zero_add]
    dsimp only [ut]
    rw [hi_eq, linearizingAlpha_apply, linearizingBeta_apply, show r - 1 + 1 = r by omega]
    field_simp [hlg_ne]
    ring

private lemma brunovskyA_mulVec_single {r : ℕ} {m : ℕ} (hm : m + 1 < r) :
    brunovskyA r *ᵥ Pi.single (⟨m + 1, hm⟩ : Fin r) (1 : ℝ) =
      Pi.single (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin r) (1 : ℝ) := by
  ext i
  rw [brunovskyA_mulVec_apply]
  split_ifs with hi
  · by_cases him : (i : ℕ) = m
    · rw [show (⟨(i : ℕ) + 1, hi⟩ : Fin r) = ⟨m + 1, hm⟩ from Fin.ext (by dsimp; omega),
        show i = ⟨m, Nat.lt_of_succ_lt hm⟩ from Fin.ext him,
        Pi.single_eq_same, Pi.single_eq_same]
    · have h1 : (⟨(i : ℕ) + 1, hi⟩ : Fin r) ≠ ⟨m + 1, hm⟩ := fun hc ↦ him (by
        have hval := congrArg Fin.val hc; dsimp at hval; omega)
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne (fun hc ↦ him (congrArg Fin.val hc))]
  · have h2 : i ≠ ⟨m, Nat.lt_of_succ_lt hm⟩ := fun hc ↦ by
      have hval := congrArg Fin.val hc; dsimp at hval; omega
    rw [Pi.single_eq_of_ne h2]

private lemma brunovsky_pow_mul_B_mulVec_one {r k : ℕ} (hk : k < r) :
    ((brunovskyA r) ^ k * brunovskyB r) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) =
      Pi.single (⟨r - 1 - k, by omega⟩ : Fin r) (1 : ℝ) := by
  induction k with
  | zero =>
    ext i
    simp only [pow_zero, Matrix.one_mul, mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, brunovskyB_apply, mul_one, Nat.sub_zero]
    split_ifs with hi
    · rw [show i = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega), Pi.single_eq_same]
    · have hine : i ≠ ⟨r - 1, by omega⟩ := fun hc ↦ hi (by
        have hval := congrArg Fin.val hc; dsimp at hval; omega)
      rw [Pi.single_eq_of_ne hine]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hk),
      show (⟨r - 1 - k, by omega⟩ : Fin r) = ⟨(r - 1 - (k + 1)) + 1, by omega⟩ from
        Fin.ext (by dsimp; omega),
      brunovskyA_mulVec_single]

/-- The `r`-dimensional Brunovsky canonical pair `(brunovskyA r, brunovskyB r)` is controllable
for every `r : ℕ`. -/
theorem isControllable_brunovsky (r : ℕ) :
    Matrix.IsControllable (brunovskyA r) (brunovskyB r) := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro z _
  have hz : z = ∑ j : Fin r, z j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hz]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (z j) ?_
  have hj_lt : (j : ℕ) < r := j.2
  have hsingle := brunovsky_pow_mul_B_mulVec_one (r := r) (k := r - 1 - (j : ℕ)) (by omega)
  rw [show (⟨r - 1 - (r - 1 - (j : ℕ)), by omega⟩ : Fin r) = j from Fin.ext (by dsimp; omega)]
    at hsingle
  rw [← hsingle]
  exact Matrix.pow_mul_mulVec_mem_reachableSubmodule (brunovskyA r) (brunovskyB r)
    (r - 1 - (j : ℕ)) (fun _ ↦ 1)

/-- The `1 × r` Brunovsky output matrix `C = [1, 0, ..., 0]` selecting the first chain
coordinate. -/
def brunovskyC (r : ℕ) : Matrix (Fin 1) (Fin r) ℝ :=
  Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0

theorem brunovskyC_def (r : ℕ) :
    brunovskyC r = Matrix.of fun (_ : Fin 1) (j : Fin r) ↦ if (j : ℕ) = 0 then (1 : ℝ) else 0 :=
  by rfl

@[simp, grind =]
theorem brunovskyC_apply (r : ℕ) (i : Fin 1) (j : Fin r) :
    brunovskyC r i j = if (j : ℕ) = 0 then 1 else 0 := by rfl

private lemma brunovskyA_pow_mulVec_apply {r : ℕ} (k : ℕ) (z : Fin r → ℝ) (i : Fin r) :
    (((brunovskyA r) ^ k) *ᵥ z) i = if h : (i : ℕ) + k < r then z ⟨(i : ℕ) + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, brunovskyA_mulVec_apply]
    split_ifs with h1 h2
    · rw [ih ⟨(i : ℕ) + 1, h1⟩]
      split_ifs with h3
      · exact congrArg z (Fin.ext (by dsimp; omega))
      · dsimp at h3; omega
    · rw [ih ⟨(i : ℕ) + 1, h1⟩]
      split_ifs with h3
      · dsimp at h3; omega
      · rfl
    · omega
    · rfl

private lemma brunovskyC_mulVec_zero {r : ℕ} (w : Fin r → ℝ) (hr : 0 < r) :
    (brunovskyC r *ᵥ w) 0 = w ⟨0, hr⟩ := by
  simp only [mulVec, dotProduct, brunovskyC_apply]
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · simp
  · intro m _ hm
    simp [show (m : ℕ) ≠ 0 from fun hc ↦ hm (Fin.ext hc)]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- The `r`-dimensional Brunovsky canonical pair `(brunovskyA r, brunovskyC r)` is observable
for every `r : ℕ`. -/
theorem isObservable_brunovsky (r : ℕ) :
    Matrix.IsObservable (brunovskyA r) (brunovskyC r) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro z hz
  ext j
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) j.2
  have hj := congrFun (hz (j : ℕ)) 0
  rw [← Matrix.mulVec_mulVec, brunovskyC_mulVec_zero _ hr, brunovskyA_pow_mulVec_apply] at hj
  split_ifs at hj with hlt
  · simpa only [Nat.zero_add, Fin.eta, Pi.zero_apply] using hj
  · exact absurd (by simp [j.2]) hlt

end BrunovskyLinearization

/-! ### 3. Three-dimensional input-output feedback linearizable example and rank analysis -/

section Example1

/-- Drift vector field `f(x) = (2 x₂², -1, 0)` on `ℝ³`. -/
noncomputable def example1F (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * (x 2) ^ 2, -1, 0]

theorem example1F_def :
    example1F = fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![2 * (x 2) ^ 2, -1, 0] := by
  rfl

@[simp, grind =]
theorem example1F_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example1F x = WithLp.toLp 2 ![2 * (x 2) ^ 2, -1, 0] := by rfl

/-- Control vector field `g(x) = (-x₀, -2 x₁, (1/2) x₂)` on `ℝ³`. -/
noncomputable def example1G (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-x 0, -2 * x 1, (1 / 2 : ℝ) * x 2]

theorem example1G_def :
    example1G = fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![-x 0, -2 * x 1, (1 / 2 : ℝ) * x 2] := by rfl

@[simp, grind =]
theorem example1G_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example1G x = WithLp.toLp 2 ![-x 0, -2 * x 1, (1 / 2 : ℝ) * x 2] := by rfl

/-- Output observable `h(x) = x₀ x₂²` yielding relative degree `2` away from `x₂ = 0`. -/
def example1Output (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 * (x 2) ^ 2

theorem example1Output_def :
    example1Output = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 * (x 2) ^ 2 := by rfl

@[simp, grind =]
theorem example1Output_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example1Output x = x 0 * (x 2) ^ 2 := by rfl

private lemma hasFDerivAt_coord_sq (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y i) ^ 2)
      ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)
  convert hp.mul hp using 1
  · ext y; simp [Pi.mul_apply, sq]
  · ext w; simp; ring

private lemma hasFDerivAt_toLp_fin3
    {φ₀ φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {d₀ d₁ d₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 3)}
    (h0 : HasFDerivAt φ₀ d₀ x) (h1 : HasFDerivAt φ₁ d₁ x) (h2 : HasFDerivAt φ₂ d₂ x) :
    HasFDerivAt (fun y ↦ (WithLp.toLp 2 ![φ₀ y, φ₁ y, φ₂ y] : EuclideanSpace ℝ (Fin 3)))
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![d₀, d₁, d₂])) x := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x ?_
  rw [hasFDerivAt_pi]
  intro i; fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

private lemma fderiv_example1F_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ example1F x v = WithLp.toLp 2 ![4 * x 2 * v 2, 0, 0] := by
  have hF : HasFDerivAt example1F
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(2 : ℝ) • ((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)), 0, 0])) x := by
    rw [example1F_def]
    exact hasFDerivAt_toLp_fin3 ((hasFDerivAt_coord_sq 2 x).const_mul 2)
      (hasFDerivAt_const (-1 : ℝ) x) (hasFDerivAt_const (0 : ℝ) x)
  rw [hF.fderiv]
  ext i; fin_cases i
  · simp; ring
  · simp
  · simp

private lemma fderiv_example1G_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ example1G x v = WithLp.toLp 2 ![-v 0, -2 * v 1, (1 / 2 : ℝ) * v 2] := by
  have hp (i : Fin 3) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)
  have hG : HasFDerivAt example1G
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3),
            (-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3),
            (1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)])) x := by
    rw [example1G_def]
    exact hasFDerivAt_toLp_fin3 (hp 0).neg ((hp 1).const_mul (-2)) ((hp 2).const_mul (1 / 2))
  rw [hG.fderiv]
  ext i; fin_cases i <;> simp

/-- First Lie-bracket iterate `ad_{example1F} example1G x = (-4 x₂², 2, 0)`. -/
theorem adVecField_example1_one (x : EuclideanSpace ℝ (Fin 3)) :
    adVecField example1F example1G 1 x = WithLp.toLp 2 ![-4 * (x 2) ^ 2, 2, 0] := by
  rw [adVecField_succ, adVecField_zero, VectorField.lieBracket_eq]
  dsimp only
  rw [fderiv_example1G_apply, fderiv_example1F_apply]
  ext i; fin_cases i
  · simp; ring
  · simp
  · simp

private lemma fderiv_adVecField_example1_one_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (adVecField example1F example1G 1) x v =
      WithLp.toLp 2 ![-8 * x 2 * v 2, 0, 0] := by
  have heq : adVecField example1F example1G 1 =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-4 * (y 2) ^ 2, 2, 0] :=
    funext adVecField_example1_one
  rw [heq, (hasFDerivAt_toLp_fin3 ((hasFDerivAt_coord_sq 2 x).const_mul (-4))
    (hasFDerivAt_const (2 : ℝ) x) (hasFDerivAt_const (0 : ℝ) x)).fderiv]
  ext i; fin_cases i
  · simp; ring
  · simp
  · simp

/-- All iterated Lie brackets `ad_{example1F}^k example1G` vanish identically for `k ≥ 2`. -/
theorem adVecField_example1_eq_zero_of_two_le {k : ℕ} (hk : 2 ≤ k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    adVecField example1F example1G k x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have htwo : adVecField example1F example1G 2 = 0 := by
    ext y i
    rw [show (2 : ℕ) = 1 + 1 from rfl, adVecField_succ, VectorField.lieBracket_eq]
    dsimp only
    rw [fderiv_adVecField_example1_one_apply, fderiv_example1F_apply, adVecField_example1_one]
    fin_cases i <;> simp
  clear hk
  induction m generalizing x with
  | zero => rw [Nat.add_zero, htwo]; rfl
  | succ m ih =>
    have hprev : adVecField example1F example1G (2 + m) = 0 := funext ih
    rw [← Nat.add_assoc, adVecField_succ, hprev, VectorField.lieBracket_eq]
    simp

/-- Lie bracket `[g, ad_f g](x) = 2 • ad_f g(x)` at every `x ∈ ℝ³`. -/
theorem lieBracket_example1G_adVecField_one (x : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ example1G (adVecField example1F example1G 1) x =
      (2 : ℝ) • adVecField example1F example1G 1 x := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [fderiv_adVecField_example1_one_apply, fderiv_example1G_apply, adVecField_example1_one]
  ext i; fin_cases i
  · simp; ring
  · simp
  · simp

/-- Involutivity of `{example1G, ad_{example1F} example1G}`: the Lie bracket of any two
generators belongs pointwise to `span {g(x), ad_f g(x)}`. -/
theorem example1_lieBracket_mem_span
    {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ ({example1G, adVecField example1F example1G 1} : Set _))
    (hw : w ∈ ({example1G, adVecField example1F example1G 1} : Set _))
    (x : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ v w x ∈
      Submodule.span ℝ {example1G x, adVecField example1F example1G 1 x} := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · simp
  · rw [lieBracket_example1G_adVecField_one]
    exact Submodule.smul_mem _ 2
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [VectorField.lieBracket_swap, lieBracket_example1G_adVecField_one]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ 2
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · simp

/-- Along the `x₂`-axis `x = (0, s, 0)`, the distribution `span {g(x), ad_f g(x)}` drops rank
from `2` to `1`. -/
theorem example1_rank_eq_one_on_x2_axis (s : ℝ) :
    Module.finrank ℝ (Submodule.span ℝ
      {example1G (WithLp.toLp 2 ![0, s, 0]),
        adVecField example1F example1G 1 (WithLp.toLp 2 ![0, s, 0])}) = 1 := by
  set x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, s, 0]
  have hcol : example1G x = (-s) • adVecField example1F example1G 1 x := by
    rw [example1G_apply, adVecField_example1_one]
    ext i; fin_cases i
    · simp [x]
    · simp [x]; ring
    · simp [x]
  have hspan : Submodule.span ℝ {example1G x, adVecField example1F example1G 1 x} =
      Submodule.span ℝ {adVecField example1F example1G 1 x} := by
    refine le_antisymm ?_ (Submodule.span_mono (Set.subset_insert _ _))
    rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · rw [hcol]
      exact Submodule.smul_mem _ (-s) (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.subset_span (Set.mem_singleton _)
  have hne : adVecField example1F example1G 1 x ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
    rw [adVecField_example1_one] at h1
    norm_num at h1
  rw [hspan, finrank_span_singleton hne]

/-- Explicit counterexample at `x = (0, 1, 0)` where `dim span {g(x), ad_f g(x)} = 1 ≠ 2`. -/
theorem example1_rank_ne_two_at_e2 :
    Module.finrank ℝ (Submodule.span ℝ
      {example1G (WithLp.toLp 2 ![0, 1, 0]),
        adVecField example1F example1G 1 (WithLp.toLp 2 ![0, 1, 0])}) ≠ 2 := by
  rw [example1_rank_eq_one_on_x2_axis 1]
  decide

private lemma range_pair_fin2 {V : Type*} (a b : V) :
    Set.range ![a, b] = {a, b} := by
  ext v
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Sharp rank characterization for `Δ(x) = span {g(x), ad_f g(x)}`: the distribution has rank
`2` at `x ∈ ℝ³` if and only if `x 0 ≠ 0 ∨ x 2 ≠ 0`. -/
theorem example1_finrank_span_eq_two_iff (x : EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (Submodule.span ℝ {example1G x, adVecField example1F example1G 1 x}) = 2 ↔
      x 0 ≠ 0 ∨ x 2 ≠ 0 := by
  constructor
  · intro hrank
    by_contra hnor
    push Not at hnor
    obtain ⟨hx0, hx2⟩ := hnor
    have hx_eq : x = WithLp.toLp 2 ![0, x 1, 0] := by
      ext i; fin_cases i <;> simp [hx0, hx2]
    rw [hx_eq, example1_rank_eq_one_on_x2_axis (x 1)] at hrank
    omega
  · intro hor
    have hli : LinearIndependent ℝ ![example1G x, adVecField example1F example1G 1 x] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hcoord (j : Fin 3) :
          c 0 * example1G x j + c 1 * adVecField example1F example1G 1 x j = 0 := by
        simpa [Fin.sum_univ_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) hc
      have hc0 : c 0 = 0 := by
        have h2 := hcoord 2
        rw [example1G_apply, adVecField_example1_one] at h2
        have h2' : c 0 * ((1 / 2 : ℝ) * x 2) = 0 := by simpa using h2
        rcases hor with hx0 | hx2
        · by_cases hx2' : x 2 = 0
          · have h0 := hcoord 0
            rw [example1G_apply, adVecField_example1_one] at h0
            have h0' : c 0 * (-x 0) = 0 := by simpa [hx2'] using h0
            exact (mul_eq_zero.mp h0').resolve_right fun hnx0 ↦ hx0 (neg_eq_zero.mp hnx0)
          · exact (mul_eq_zero.mp h2').resolve_right fun hhalf ↦ hx2' (by linarith)
        · exact (mul_eq_zero.mp h2').resolve_right fun hhalf ↦ hx2 (by linarith)
      have hc1 : c 1 = 0 := by
        have h1 := hcoord 1
        rw [example1G_apply, adVecField_example1_one, hc0] at h1
        have h1' : c 1 * 2 = 0 := by simpa using h1
        linarith
      fin_cases i
      · exact hc0
      · exact hc1
    rw [← range_pair_fin2, finrank_span_eq_card hli, Fintype.card_fin]

/-- At every state `x ∈ ℝ³`, the full accessibility span of `{ad_f^k g(x) | k : ℕ}` has dimension
at most `2`. -/
theorem example1_finrank_all_adVecField_le_two (x : EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : ℕ ↦ adVecField example1F example1G k x))
      ≤ 2 := by
  have hsub : Submodule.span ℝ (Set.range fun k : ℕ ↦ adVecField example1F example1G k x) ≤
      Submodule.span ℝ {example1G x, adVecField example1F example1G 1 x} := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with _ | _ | k
    · change adVecField example1F example1G 0 x ∈ _
      rw [adVecField_zero]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · change adVecField example1F example1G (k + 2) x ∈ _
      rw [adVecField_example1_eq_zero_of_two_le (Nat.le_add_left 2 k) x]
      exact Submodule.zero_mem _
  have hcard : Module.finrank ℝ
      (Submodule.span ℝ {example1G x, adVecField example1F example1G 1 x}) ≤ 2 := by
    classical
    rw [← range_pair_fin2]
    exact (finrank_range_le_card _).trans (by simp)
  exact (Submodule.finrank_mono hsub).trans hcard

/-- Strict rank deficiency `dim span {ad_f^k g(x) | k : ℕ} < finrank ℝ ℝ³` at every `x ∈ ℝ³`,
establishing non-controllability. -/
theorem example1_finrank_all_adVecField_lt_finrank (x : EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : ℕ ↦ adVecField example1F example1G k x))
      < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  have hle := example1_finrank_all_adVecField_le_two x
  rw [finrank_euclideanSpace_fin]
  omega

private lemma fderiv_example1Output_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ example1Output x v = (x 2) ^ 2 * v 0 + 2 * x 0 * x 2 * v 2 := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)
  have hmul := hp0.mul (hasFDerivAt_coord_sq 2 x)
  have heq : ((fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) *
      fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2) ^ 2) = example1Output := by
    ext y; simp [Pi.mul_apply, example1Output_apply]
  rw [heq] at hmul
  rw [hmul.fderiv]
  simp; ring

private lemma lieDeriv_example1F_output (x : EuclideanSpace ℝ (Fin 3)) :
    lieDeriv example1F example1Output x = 2 * (x 2) ^ 4 := by
  rw [lieDeriv_apply, fderiv_example1Output_apply, example1F_apply]
  simp; ring

private lemma lieDeriv_example1G_output (x : EuclideanSpace ℝ (Fin 3)) :
    lieDeriv example1G example1Output x = 0 := by
  rw [lieDeriv_apply, fderiv_example1Output_apply, example1G_apply]
  simp; ring

/-- The observable `example1Output x = x₀ x₂²` has relative degree `2` on the open dense domain
`{x ∈ ℝ³ | x₂ ≠ 0}`, demonstrating input-output feedback linearizability. -/
theorem example1_hasRelativeDegreeOn_two :
    HasRelativeDegreeOn example1F example1G {x : EuclideanSpace ℝ (Fin 3) | x 2 ≠ 0} 2
      example1Output := by
  rw [hasRelativeDegreeOn_iff]
  refine ⟨by decide, fun k hk x _ ↦ ?_, fun x hx ↦ ?_⟩
  · obtain rfl : k = 0 := by omega
    exact lieDeriv_example1G_output x
  · change lieDeriv example1G (lieDeriv example1F example1Output) x ≠ 0
    rw [funext lieDeriv_example1F_output, lieDeriv_apply]
    have hsq := hasFDerivAt_coord_sq 2 x
    have hpow4 := (hsq.mul hsq).const_mul (2 : ℝ)
    have hfn : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        2 * (((fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 2) ^ 2) *
          fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 2) ^ 2) y)) =
        fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * (y 2) ^ 4 := by
      ext y; simp [Pi.mul_apply]; ring
    rw [hfn] at hpow4
    rw [hpow4.fderiv, example1G_apply]
    have hval : ((2 : ℝ) • ((x 2 ^ 2) • ((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) +
        (x 2 ^ 2) • ((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))))
        (WithLp.toLp 2 ![-x 0, -2 * x 1, (1 / 2 : ℝ) * x 2]) = 4 * (x 2) ^ 4 := by
      simp; ring
    rw [hval]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hx)

end Example1

end Papers.arxiv_2210_05046
