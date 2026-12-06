module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00035.DimensionPressure

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Stopping-Cut Conditional Expectation Identity, Martingale Property, and L² Boundedness

Building on `Papers.«arxiv-2208.00035».DimensionPressure`, this module proves the stopping-cut
conditional expectation identity $Y_n = \sum_{w \in \mathcal{I}_n} t_w$ a.s., the martingale
property of $\{Y_n\}$ with respect to $\mathscr{F}_n$, and the uniform $L^2$-boundedness
$\sup_{n \in \mathbb{N}} \mathbb{E}[Y_n^2] < \infty$ (`arXiv:2208.00035`).

## Main declarations

* `Papers.«arxiv-2208.00035».integral_sum_subStoppingSet_relWeight`,
  `Papers.«arxiv-2208.00035».condScaleSum_ae_eq_levelSum`: stopping-cut identity
  $Y_n = \sum_{w \in \mathcal{I}_n} t_w$ a.s.
* `Papers.«arxiv-2208.00035».martingale_levelSum`,
  `Papers.«arxiv-2208.00035».martingale_condScaleSum`: martingale property with respect to
  `levelFiltration`.
* `Papers.«arxiv-2208.00035».integral_sum_wordWeight_sq`,
  `Papers.«arxiv-2208.00035».exists_bound_integral_sq_levelSum`,
  `Papers.«arxiv-2208.00035».bddAbove_range_integral_sq_condScaleSum`,
  `Papers.«arxiv-2208.00035».iSup_ennreal_integral_sq_condScaleSum_lt_top`: uniform
  $L^2$-boundedness.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - `\label{key id 2}` and `\label{Yn formula}` (lines 799--824):
    `integral_sum_subStoppingSet_relWeight`, `condScaleSum_ae_eq_levelSum`.
  - `\label{martingale}` (lines 832--845): `martingale_levelSum`, `martingale_condScaleSum`.
  - `\label{L2 bounded}` and `\label{conditional yn+1}` (lines 859--899):
    `integral_sum_wordWeight_sq`, `exists_bound_integral_sq_levelSum`,
    `bddAbove_range_integral_sq_condScaleSum`, `iSup_ennreal_integral_sq_condScaleSum_lt_top`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Independence from the level filtration, stopping-cut identity, and martingales -/

section MartingaleProperty

variable {m : ℕ} {Θ : Type*} [mΘ : MeasurableSpace Θ]

/-- Measurability of `Y u` relative to `levelFiltration Y n` whenever `|u| < n`. -/
lemma measurable_eval_levelFiltration {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    (hY : ∀ u, Measurable (Y u)) {n : ℕ} {u : List (Fin m)} (hu : u.length < n) :
    Measurable[levelFiltration Y n] (Y u) := by
  refine Measurable.of_comap_le (le_inf (hY u).comap_le ?_)
  exact le_iSup_of_le ⟨u, hu⟩ le_rfl

/-- `wordWeight P μ Y w` is strongly measurable with respect to `levelFiltration Y n` whenever
`|w| ≤ n`. -/
theorem stronglyMeasurable_wordWeight_levelFiltration (P : UnitPartition m) (μ : Measure Θ)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (hY : ∀ u, Measurable (Y u)) {n : ℕ}
    {w : List (Fin m)} (hw : w.length ≤ n) :
    StronglyMeasurable[levelFiltration Y n] (wordWeight P μ Y w) := by
  have hm : Measurable[levelFiltration Y n] (wordWeight P μ Y w) := by
    have heq : wordWeight P μ Y w = fun θ ↦
        (∏ k : Fin w.length, stepRatio Y (w.take k.1) w[k.1] θ) *
          P.wordLen w ^ (boxDimExp P μ Y - 1) := by
      ext θ
      rw [wordWeight_def, wordHeight_eq_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have htake : w.take (k.1 + 1) = w.take k.1 ++ [w[k.1]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem k.2, Option.toList_some]
      rw [htake, wordRatio_append_singleton]
    rw [heq]
    refine Measurable.mul_const (Finset.measurable_fun_prod _ fun k _ ↦ ?_) _
    have hlt : (w.take k.1).length < n := by
      rw [List.length_take_of_le k.2.le]
      exact lt_of_lt_of_le k.2 hw
    exact @measurable_stepRatio m Θ (levelFiltration Y n) Y (w.take k.1) w[k.1]
      (measurable_eval_levelFiltration hY hlt)
  exact hm.stronglyMeasurable

/-- The level sum `levelSum P μ Y n` is strongly measurable with respect to
`levelFiltration Y n`. -/
theorem stronglyMeasurable_levelSum (P : UnitPartition m) (μ : Measure Θ)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (hY : ∀ u, Measurable (Y u)) (n : ℕ) :
    StronglyMeasurable[levelFiltration Y n] (levelSum P μ Y n) := by
  have heq : levelSum P μ Y n = ∑ w ∈ wordsOfLength m n, wordWeight P μ Y w := by
    ext θ; simp [levelSum_def]
  rw [heq]
  exact Finset.stronglyMeasurable_sum (wordsOfLength m n) fun w hw ↦
    stronglyMeasurable_wordWeight_levelFiltration P μ hY (mem_wordsOfLength.mp hw).le

/-- `levelSum P μ Y` is strongly adapted to `levelFiltration Y`. -/
theorem stronglyAdapted_levelSum (P : UnitPartition m) (μ : Measure Θ)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} (hY : ∀ u, Measurable (Y u)) :
    StronglyAdapted (levelFiltration Y) (levelSum P μ Y) :=
  fun n ↦ stronglyMeasurable_levelSum P μ hY n

theorem integrable_wordWeight (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (w : List (Fin m)) :
    Integrable (wordWeight P μ Y w) μ := by
  have hm : Measurable (wordWeight P μ Y w) :=
    (measurable_wordHeight w (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).mul_const _
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (wordWeight_nonneg P μ Y w θ)]
  exact wordWeight_le_one P w θ

theorem integrable_wordWeight_sq (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (w : List (Fin m)) :
    Integrable (fun θ ↦ wordWeight P μ Y w θ ^ 2) μ := by
  have hm : Measurable (fun θ ↦ wordWeight P μ Y w θ ^ 2) :=
    ((measurable_wordHeight w
      (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).mul_const _).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (wordWeight_nonneg P μ Y w θ) (wordWeight_le_one P w θ)

theorem integrable_relWordWeight (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (u v : List (Fin m)) :
    Integrable (relWordWeight P μ Y u v) μ := by
  have hm : Measurable (relWordWeight P μ Y u v) :=
    (Finset.measurable_fun_prod _ fun k _ ↦ measurable_stepRatio _ _
      (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) _)).mul_const _
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (relWordWeight_nonneg P μ Y u v θ)]
  exact relWordWeight_le_one P u v θ

theorem integrable_subStopRelWeight (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (n : ℕ) (γ : List (Fin m)) :
    Integrable (subStopRelWeight P μ Y n γ) μ :=
  integrable_relWordWeight P (γ.take n) (γ.drop n)

theorem integrable_scaleSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (n : ℕ) :
    Integrable (scaleSum P μ Y n) μ :=
  integrable_finsetSum _ fun w _ ↦ integrable_wordWeight P w

theorem integrable_levelSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (n : ℕ) :
    Integrable (levelSum P μ Y n) μ :=
  integrable_finsetSum _ fun w _ ↦ integrable_wordWeight P w

theorem integrable_levelSum_sq (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (n : ℕ) :
    Integrable (fun θ ↦ levelSum P μ Y n θ ^ 2) μ := by
  have hm : Measurable (fun θ ↦ levelSum P μ Y n θ ^ 2) :=
    (Finset.measurable_fun_sum _ fun w _ ↦
      (measurable_wordHeight w
        (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).mul_const _).pow_const 2
  have hle : ∀ θ, ‖levelSum P μ Y n θ ^ 2‖ ≤ ((wordsOfLength m n).card : ℝ) ^ 2 := by
    intro θ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum : levelSum P μ Y n θ ≤ ((wordsOfLength m n).card : ℝ) := by
      calc levelSum P μ Y n θ
          = ∑ w ∈ wordsOfLength m n, wordWeight P μ Y w θ := rfl
        _ ≤ ∑ _w ∈ wordsOfLength m n, (1 : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ wordWeight_le_one P w θ
        _ = ((wordsOfLength m n).card : ℝ) := by simp
    have hnonneg : 0 ≤ levelSum P μ Y n θ :=
      Finset.sum_nonneg fun w _ ↦ wordWeight_nonneg P μ Y w θ
    exact pow_le_pow_left₀ hnonneg hsum 2
  exact Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all μ hle)

theorem integrable_scaleSum_sq (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (n : ℕ) :
    Integrable (fun θ ↦ scaleSum P μ Y n θ ^ 2) μ := by
  have hm : Measurable (fun θ ↦ scaleSum P μ Y n θ ^ 2) :=
    (Finset.measurable_fun_sum _ fun w _ ↦
      (measurable_wordHeight w
        (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).mul_const _).pow_const 2
  have hle : ∀ θ, ‖scaleSum P μ Y n θ ^ 2‖ ≤ ((P.scaleStoppingSet n).card : ℝ) ^ 2 := by
    intro θ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum : scaleSum P μ Y n θ ≤ ((P.scaleStoppingSet n).card : ℝ) := by
      calc scaleSum P μ Y n θ
          = ∑ w ∈ P.scaleStoppingSet n, wordWeight P μ Y w θ := rfl
        _ ≤ ∑ _w ∈ P.scaleStoppingSet n, (1 : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ wordWeight_le_one P w θ
        _ = ((P.scaleStoppingSet n).card : ℝ) := by simp
    have hnonneg : 0 ≤ scaleSum P μ Y n θ :=
      Finset.sum_nonneg fun w _ ↦ wordWeight_nonneg P μ Y w θ
    exact pow_le_pow_left₀ hnonneg hsum 2
  exact Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all μ hle)

/-- The $\sigma$-algebra generated by all random vectors indexed by words in a subset $S$ is
independent of `levelFiltration Y n` whenever $S$ contains only words of length $\ge n$. -/
lemma indep_iSup_comap_levelFiltration {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsStatSelfAffineProcess μ Y]
    {S : Set (List (Fin m))} {n : ℕ} (hS : ∀ u ∈ S, n ≤ u.length) :
    Indep (⨆ u ∈ S, MeasurableSpace.comap (Y u) inferInstance) (levelFiltration Y n) μ := by
  have hle : ∀ u : List (Fin m), MeasurableSpace.comap (Y u) inferInstance ≤ mΘ :=
    fun u ↦ (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) u).comap_le
  have hind : iIndep (fun u : List (Fin m) ↦ MeasurableSpace.comap (Y u) inferInstance) μ :=
    IsStatSelfAffineProcess.iIndepFun.iIndep
  have hdisj : Disjoint S {u : List (Fin m) | u.length < n} :=
    Set.disjoint_left.mpr fun u huS huLt ↦ (not_lt_of_ge (hS u huS)) huLt
  have hind_sup : Indep (⨆ u ∈ S, MeasurableSpace.comap (Y u) inferInstance)
      (⨆ u ∈ {u : List (Fin m) | u.length < n}, MeasurableSpace.comap (Y u) inferInstance) μ :=
    indep_iSup_of_disjoint hle hind hdisj
  refine indep_of_indep_of_le_right hind_sup ?_
  refine le_trans inf_le_right (iSup_le fun ⟨u, hu⟩ ↦ ?_)
  exact le_iSup_of_le u (le_iSup_of_le hu le_rfl)

/-- If `f` is measurable with respect to `⨆ u ∈ S, comap (Y u)` with `∀ u ∈ S, n ≤ |u|`, then `f`
is independent of `levelFiltration Y n` and hence `μ[f | levelFiltration Y n] =ᵐ[μ] fun _ ↦ μ[f]`.
-/
lemma condExp_eq_const_of_measurable_iSup_ge {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] {S : Set (List (Fin m))} {n : ℕ}
    (hS : ∀ u ∈ S, n ≤ u.length) {f : Θ → ℝ}
    (hf : Measurable[⨆ u ∈ S, MeasurableSpace.comap (Y u) inferInstance] f) :
    μ[f | levelFiltration Y n] =ᵐ[μ] fun _ ↦ ∫ θ, f θ ∂μ := by
  have hle₁ : (⨆ u ∈ S, MeasurableSpace.comap (Y u) inferInstance) ≤ mΘ :=
    iSup₂_le fun u _ ↦ (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) u).comap_le
  exact condExp_indep_eq hle₁ ((levelFiltration Y).le n) hf.stronglyMeasurable
    (indep_iSup_comap_levelFiltration hS)

omit mΘ in
lemma measurable_stepRatio_comap {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    {u : List (Fin m)} (i : Fin m) :
    Measurable[MeasurableSpace.comap (Y u) inferInstance] (stepRatio Y u i) :=
  @measurable_stepRatio m Θ (MeasurableSpace.comap (Y u) inferInstance) Y u i
    (Measurable.of_comap_le le_rfl)

lemma measurable_relWordWeight_iSup (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (u v : List (Fin m)) :
    Measurable[⨆ z ∈ {z : List (Fin m) | u <+: z}, MeasurableSpace.comap (Y z) inferInstance]
      (relWordWeight P μ Y u v) := by
  refine Measurable.mul_const (Finset.measurable_fun_prod _ fun k _ ↦ ?_) _
  have hm : Measurable[MeasurableSpace.comap (Y (u ++ v.take k.1)) inferInstance]
      (stepRatio Y (u ++ v.take k.1) v[k.1]) := measurable_stepRatio_comap v[k.1]
  refine hm.mono ?_ le_rfl
  exact le_iSup_of_le (u ++ v.take k.1) (le_iSup_of_le ⟨v.take k.1, rfl⟩ le_rfl)

lemma measurable_sum_subStopRelWeight_iSup (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (n : ℕ) {w : List (Fin m)}
    (hw : w ∈ wordsOfLength m n) :
    Measurable[⨆ z ∈ {z : List (Fin m) | w <+: z}, MeasurableSpace.comap (Y z) inferInstance]
      (fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ) := by
  refine Finset.measurable_fun_sum _ fun γ hγ ↦ ?_
  have htake : γ.take n = w := ((P.mem_subStoppingSet_iff_take_eq hw).mp hγ).2
  have heq : subStopRelWeight P μ Y n γ = relWordWeight P μ Y w (γ.drop n) := by
    ext θ; rw [subStopRelWeight_def, htake]
  rw [heq]
  exact measurable_relWordWeight_iSup P μ Y w (γ.drop n)

/-- Identical distribution between `relWordWeight P μ Y u v` and `wordWeight P μ Y v`. -/
theorem identDistrib_relWordWeight (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsStatSelfAffineProcess μ Y] (u v : List (Fin m)) :
    IdentDistrib (relWordWeight P μ Y u v) (wordWeight P μ Y v) μ μ := by
  have hinj₁ : Function.Injective (fun k : Fin v.length ↦ u ++ v.take k.1) := by
    intro a b hab
    have hlen := congrArg List.length hab
    simp only [List.length_append, List.length_take, Nat.min_eq_left a.2.le,
      Nat.min_eq_left b.2.le] at hlen
    exact Fin.ext (by omega)
  have hinj₂ : Function.Injective (fun k : Fin v.length ↦ v.take k.1) := by
    intro a b hab
    have hlen := congrArg List.length hab
    simp only [List.length_take, Nat.min_eq_left a.2.le, Nat.min_eq_left b.2.le] at hlen
    exact Fin.ext hlen
  have hind₁ : iIndepFun (fun (k : Fin v.length) θ ↦ Y (u ++ v.take k.1) θ) μ :=
    IsStatSelfAffineProcess.iIndepFun.precomp hinj₁
  have hind₂ : iIndepFun (fun (k : Fin v.length) θ ↦ Y (v.take k.1) θ) μ :=
    IsStatSelfAffineProcess.iIndepFun.precomp hinj₂
  have hid_coord : ∀ k : Fin v.length,
      IdentDistrib (fun θ ↦ Y (u ++ v.take k.1) θ) (fun θ ↦ Y (v.take k.1) θ) μ μ := fun k ↦
    (IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) _).trans
      (IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) _).symm
  have hid_pi : IdentDistrib (fun θ (k : Fin v.length) ↦ Y (u ++ v.take k.1) θ)
      (fun θ (k : Fin v.length) ↦ Y (v.take k.1) θ) μ μ :=
    IdentDistrib.pi hid_coord hind₁ hind₂
  let φ : (Fin v.length → Fin (m - 1) → ℝ) → ℝ := fun f ↦
    (∏ k : Fin v.length, stepRatio (fun _ (x : Fin (m - 1) → ℝ) j ↦ x j) [] v[k.1] (f k)) *
      P.wordLen v ^ (boxDimExp P μ Y - 1)
  have hφ : Measurable φ :=
    (Finset.measurable_fun_prod _ fun k _ ↦
      (measurable_stepRatio [] v[k.1] measurable_id).comp (measurable_pi_apply k)).mul_const _
  have hcomp := hid_pi.comp hφ
  have hL : φ ∘ (fun θ (k : Fin v.length) ↦ Y (u ++ v.take k.1) θ) =
      relWordWeight P μ Y u v := by
    ext θ
    simp only [Function.comp_apply, φ, relWordWeight_def, stepRatio_def, stepSignedRatio_def,
      extCoord_def]
  have hR : φ ∘ (fun θ (k : Fin v.length) ↦ Y (v.take k.1) θ) =
      wordWeight P μ Y v := by
    ext θ
    rw [Function.comp_apply, ← relWordWeight_nil_left, relWordWeight_def]
    simp only [φ, stepRatio_def, stepSignedRatio_def, extCoord_def, List.nil_append]
  rwa [hL, hR] at hcomp

/-- Product expectation $\mathbb{E}[t_v] = \prod_{k=0}^{|v|-1} p_{v_k}$. -/
theorem integral_wordWeight_eq_prod (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsStatSelfAffineProcess μ Y] (v : List (Fin m)) :
    ∫ θ, wordWeight P μ Y v θ ∂μ =
      ∏ k : Fin v.length,
        (∫ θ, baseRatio Y v[k.1] θ ∂μ) * P.len v[k.1] ^ (boxDimExp P μ Y - 1) := by
  have hinj : Function.Injective (fun k : Fin v.length ↦ v.take k.1) := by
    intro a b hab
    have hlen := congrArg List.length hab
    simp only [List.length_take, Nat.min_eq_left a.2.le, Nat.min_eq_left b.2.le] at hlen
    exact Fin.ext hlen
  let f : Fin v.length → Θ → ℝ := fun k θ ↦
    stepRatio Y (v.take k.1) v[k.1] θ * P.len v[k.1] ^ (boxDimExp P μ Y - 1)
  have hind : iIndepFun f μ :=
    (iIndepFun_stepRatio (Y := Y) (μ := μ) (fun k : Fin v.length ↦ v.take k.1) hinj
      (fun k ↦ v[k.1])).comp (fun k x ↦ x * P.len v[k.1] ^ (boxDimExp P μ Y - 1))
      fun _ ↦ measurable_id.mul_const _
  have hmeas_f : ∀ k : Fin v.length, AEStronglyMeasurable (f k) μ := fun k ↦
    ((measurable_stepRatio (v.take k.1) v[k.1]
      (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) _)).mul_const _).aestronglyMeasurable
  have hprod_eq : wordWeight P μ Y v = fun θ ↦ ∏ k : Fin v.length, f k θ := by
    ext θ
    rw [wordWeight_def, wordHeight_eq_prod, P.wordLen_def]
    have hlen_prod : (v.map P.len).prod = ∏ k : Fin v.length, P.len v[k.1] := by
      clear f hind hmeas_f hinj
      induction v with
      | nil => simp
      | cons a u ih =>
        rw [List.map_cons, List.prod_cons, ih]
        simp only [List.length_cons]
        rw [Fin.prod_univ_succ]
        simp
    have hrpow_prod : (∏ k : Fin v.length, P.len v[k.1]) ^ (boxDimExp P μ Y - 1) =
        ∏ k : Fin v.length, P.len v[k.1] ^ (boxDimExp P μ Y - 1) := by
      clear f hind hmeas_f hlen_prod hinj
      induction (Finset.univ : Finset (Fin v.length)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (P.len_nonneg _) (Finset.prod_nonneg fun k _ ↦ P.len_nonneg _), ih]
    rw [hlen_prod, hrpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have htake : v.take (k.1 + 1) = v.take k.1 ++ [v[k.1]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem k.2, Option.toList_some]
    rw [htake, wordRatio_append_singleton]
  rw [hprod_eq, hind.integral_fun_prod_eq_prod_integral hmeas_f]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [integral_mul_const, integral_stepRatio_eq]

/-- Expectation of the relative stopping sum over $Q_n(w)$ equals $1$:
$\mathbb{E}\bigl[\sum_{\gamma \in Q_n(w)} \tilde{t}_\gamma\bigr] = 1$ for every
$w \in \mathcal{I}_n$. -/
theorem integral_sum_subStoppingSet_relWeight (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] {n : ℕ} {w : List (Fin m)} (hw : w ∈ wordsOfLength m n) :
    ∫ θ, (∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ) ∂μ = 1 := by
  have hsum_int : ∫ θ, (∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ) ∂μ =
      ∑ γ ∈ P.subStoppingSet n w, ∫ θ, subStopRelWeight P μ Y n γ θ ∂μ :=
    integral_finsetSum _ fun γ _ ↦ integrable_subStopRelWeight P n γ
  rw [hsum_int]
  have hrew : ∀ γ ∈ P.subStoppingSet n w,
      ∫ θ, subStopRelWeight P μ Y n γ θ ∂μ =
        ∫ θ, wordWeight P μ Y (γ.drop n) θ ∂μ := fun γ hγ ↦ by
    have htake : γ.take n = w := ((P.mem_subStoppingSet_iff_take_eq hw).mp hγ).2
    have heq : subStopRelWeight P μ Y n γ = relWordWeight P μ Y w (γ.drop n) := by
      ext θ; rw [subStopRelWeight_def, htake]
    rw [heq]
    exact (identDistrib_relWordWeight P w (γ.drop n)).integral_eq
  rw [Finset.sum_congr rfl hrew]
  have hbij : ∑ γ ∈ P.subStoppingSet n w, ∫ θ, wordWeight P μ Y (γ.drop n) θ ∂μ =
      ∑ v ∈ suffixCut (P.scaleStoppingSet n) w, ∫ θ, wordWeight P μ Y v θ ∂μ := by
    rw [P.sum_subStoppingSet_eq_sum_suffixCut n w]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hlen : w.length = n := mem_wordsOfLength.mp hw
    simp [hlen]
  rw [hbij]
  have hprod : ∀ v : List (Fin m),
      ∫ θ, wordWeight P μ Y v θ ∂μ = ∏ k : Fin v.length, branchProb P μ Y v[k.1] :=
    fun v ↦ integral_wordWeight_eq_prod P v
  simp_rw [hprod]
  exact sum_fin_prod_of_isStoppingCut P.pos (sum_branchProb P)
    (P.isStoppingCut_suffixCut_scaleStoppingSet hw)

/-- Key identity (`condScaleSum_ae_eq_levelSum`):
$Y_n = \mathbb{E}[X_n \mid \mathscr{F}_n] = \sum_{w \in \mathcal{I}_n} t_w$ almost everywhere. -/
theorem condScaleSum_ae_eq_levelSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (n : ℕ) :
    condScaleSum P μ Y n =ᵐ[μ] levelSum P μ Y n := by
  have hdecomp : scaleSum P μ Y n = ∑ w ∈ wordsOfLength m n,
      (wordWeight P μ Y w * fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ) := by
    ext θ
    simp only [Finset.sum_apply, Pi.mul_apply]
    exact scaleSum_eq_sum_wordsOfLength P μ Y n θ
  have hint_term : ∀ w ∈ wordsOfLength m n,
      Integrable (wordWeight P μ Y w *
        fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ) μ := by
    intro w hw
    have hsum_int : Integrable
        (fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ) μ :=
      integrable_finsetSum _ fun γ _ ↦ integrable_subStopRelWeight P n γ
    have hind : (wordWeight P μ Y w) ⟂ᵢ[μ]
        (fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ) := by
      have h1 : Measurable[levelFiltration Y n] (wordWeight P μ Y w) :=
        (stronglyMeasurable_wordWeight_levelFiltration P μ
          (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))
          (mem_wordsOfLength.mp hw).le).measurable
      have h2 := measurable_sum_subStopRelWeight_iSup P μ Y n hw
      have hind_sig := indep_iSup_comap_levelFiltration (μ := μ) (Y := Y)
        (S := {z : List (Fin m) | w <+: z}) (n := n) fun z hz ↦ by
        simpa [mem_wordsOfLength.mp hw] using hz.length_le
      exact indep_of_indep_of_le hind_sig h2.comap_le h1.comap_le |>.symm
    exact hind.integrable_mul (integrable_wordWeight P w) hsum_int
  have h1 : condScaleSum P μ Y n =ᵐ[μ]
      ∑ w ∈ wordsOfLength m n, μ[wordWeight P μ Y w *
        fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ |
        levelFiltration Y n] := by
    rw [condScaleSum_def, hdecomp]
    exact condExp_finsetSum hint_term (levelFiltration Y n)
  refine h1.trans ?_
  have hterm_eq : ∀ w ∈ wordsOfLength m n,
      μ[wordWeight P μ Y w * fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ |
        levelFiltration Y n] =ᵐ[μ] wordWeight P μ Y w := by
    intro w hw
    have hsm := stronglyMeasurable_wordWeight_levelFiltration P μ
      (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) (mem_wordsOfLength.mp hw).le
    have hsum_int : Integrable
        (fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ) μ :=
      integrable_finsetSum _ fun γ _ ↦ integrable_subStopRelWeight P n γ
    have hpull := condExp_mul_of_stronglyMeasurable_left hsm (hint_term w hw) hsum_int
    have hce_sum : μ[fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ |
        levelFiltration Y n] =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      have hconst := condExp_eq_const_of_measurable_iSup_ge (μ := μ) (Y := Y)
        (S := {z : List (Fin m) | w <+: z}) (n := n)
        (fun z hz ↦ by simpa [mem_wordsOfLength.mp hw] using hz.length_le)
        (measurable_sum_subStopRelWeight_iSup P μ Y n hw)
      filter_upwards [hconst] with θ hθ
      rwa [integral_sum_subStoppingSet_relWeight P hw] at hθ
    filter_upwards [hpull, hce_sum] with θ hθ1 hθ2
    simp only [Pi.mul_apply] at hθ1
    rw [hθ1, hθ2, mul_one]
  have hall : ∀ᵐ θ ∂μ, ∀ w ∈ wordsOfLength m n,
      μ[wordWeight P μ Y w * fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ |
        levelFiltration Y n] θ = wordWeight P μ Y w θ :=
    (eventually_all_finset (wordsOfLength m n)).mpr fun w hw ↦ hterm_eq w hw
  filter_upwards [hall] with θ hθ
  simp only [Finset.sum_apply, levelSum_def]
  exact Finset.sum_congr rfl hθ

/-- `{∑_{w ∈ I_n} t_w}` is a martingale with respect to `levelFiltration Y`. -/
theorem martingale_levelSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    Martingale (levelSum P μ Y) (levelFiltration Y) μ := by
  refine martingale_nat (stronglyAdapted_levelSum P μ
    (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)))
    (fun n ↦ integrable_levelSum P n) fun n ↦ ?_
  have hsucc : levelSum P μ Y (n + 1) = ∑ w ∈ wordsOfLength m n,
      (wordWeight P μ Y w *
        fun θ ↦ ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) := by
    ext θ
    simp only [Finset.sum_apply, Pi.mul_apply]
    exact levelSum_succ P μ Y n θ
  have hint_term : ∀ w ∈ wordsOfLength m n,
      Integrable (wordWeight P μ Y w *
        fun θ ↦ ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) μ := by
    intro w hw
    have hsm := stronglyMeasurable_wordWeight_levelFiltration P μ
      (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) (mem_wordsOfLength.mp hw).le
    have hind_step : (wordWeight P μ Y w) ⟂ᵢ[μ]
        (fun θ ↦ ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) := by
      have hm1 : Measurable[levelFiltration Y n] (wordWeight P μ Y w) := hsm.measurable
      have hm2 : Measurable[⨆ z ∈ ({w} : Set (List (Fin m))),
          MeasurableSpace.comap (Y z) inferInstance]
          (fun θ ↦ ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) := by
        refine Finset.measurable_fun_sum _ fun i _ ↦ Measurable.mul_const ?_ _
        exact (measurable_stepRatio_comap i).mono
          (le_iSup_of_le w (le_iSup_of_le (Set.mem_singleton w) le_rfl)) le_rfl
      have hind_sig := indep_iSup_comap_levelFiltration (μ := μ) (Y := Y)
        (S := {w}) (n := n) fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz, mem_wordsOfLength.mp hw]
      exact (indep_of_indep_of_le hind_sig hm2.comap_le hm1.comap_le).symm
    have hsum_int : Integrable
        (fun θ ↦ ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) μ :=
      integrable_finsetSum _ fun i _ ↦
        ((identDistrib_stepRatio w i).symm.integrable_snd (integrable_baseRatio i)).mul_const _
    exact hind_step.integrable_mul (integrable_wordWeight P w) hsum_int
  have h1 : μ[levelSum P μ Y (n + 1) | levelFiltration Y n] =ᵐ[μ]
      ∑ w ∈ wordsOfLength m n, μ[wordWeight P μ Y w *
        fun θ ↦ ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1) |
        levelFiltration Y n] := by
    rw [hsucc]
    exact condExp_finsetSum hint_term (levelFiltration Y n)
  have hterm_eq : ∀ w ∈ wordsOfLength m n,
      μ[wordWeight P μ Y w *
        fun θ ↦ ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1) |
        levelFiltration Y n] =ᵐ[μ] wordWeight P μ Y w := by
    intro w hw
    have hsm := stronglyMeasurable_wordWeight_levelFiltration P μ
      (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) (mem_wordsOfLength.mp hw).le
    have hsum_int : Integrable
        (fun θ ↦ ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) μ :=
      integrable_finsetSum _ fun i _ ↦
        ((identDistrib_stepRatio w i).symm.integrable_snd (integrable_baseRatio i)).mul_const _
    have hpull := condExp_mul_of_stronglyMeasurable_left hsm (hint_term w hw) hsum_int
    have hm2 : Measurable[⨆ z ∈ ({w} : Set (List (Fin m))),
        MeasurableSpace.comap (Y z) inferInstance]
        (fun θ ↦ ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) := by
      refine Finset.measurable_fun_sum _ fun i _ ↦ Measurable.mul_const ?_ _
      exact (measurable_stepRatio_comap i).mono
        (le_iSup_of_le w (le_iSup_of_le (Set.mem_singleton w) le_rfl)) le_rfl
    have hce_sum := condExp_eq_const_of_measurable_iSup_ge (μ := μ) (Y := Y)
      (S := {w}) (n := n) (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz, mem_wordsOfLength.mp hw])
      hm2
    have hint_sum : ∫ θ, (∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) ∂μ =
        1 := by
      rw [integral_finsetSum _ fun i _ ↦
        ((identDistrib_stepRatio w i).symm.integrable_snd (integrable_baseRatio i)).mul_const _]
      simp_rw [integral_mul_const, integral_stepRatio_eq]
      exact sum_branchProb P
    filter_upwards [hpull, hce_sum] with θ hθ1 hθ2
    simp only [Pi.mul_apply] at hθ1
    rw [hθ1, hθ2, hint_sum, mul_one]
  have hall : ∀ᵐ θ ∂μ, ∀ w ∈ wordsOfLength m n,
      μ[wordWeight P μ Y w *
        fun θ ↦ ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1) |
        levelFiltration Y n] θ = wordWeight P μ Y w θ :=
    (eventually_all_finset (wordsOfLength m n)).mpr fun w hw ↦ hterm_eq w hw
  refine (h1.trans ?_).symm
  filter_upwards [hall] with θ hθ
  simp only [Finset.sum_apply, levelSum_def]
  exact Finset.sum_congr rfl hθ

/-- `{Y_n}` (`condScaleSum P μ Y`) is a martingale with respect to `levelFiltration Y`. -/
theorem martingale_condScaleSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    Martingale (condScaleSum P μ Y) (levelFiltration Y) μ :=
  (martingale_levelSum P).congr (fun _ ↦ stronglyMeasurable_condExp)
    fun n ↦ (condScaleSum_ae_eq_levelSum P n).symm

end MartingaleProperty

/-! ### Uniform L² boundedness of the martingale -/

section L2Boundedness

variable {m : ℕ} {Θ : Type*} [mΘ : MeasurableSpace Θ]

/-- Exact product identity for the second moment sum across level-$n$ words:
$\sum_{w \in \mathcal{I}_n} \mathbb{E}[t_w^2] = \alpha^n$. -/
theorem integral_sum_wordWeight_sq (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (n : ℕ) :
    ∑ w ∈ wordsOfLength m n, ∫ θ, wordWeight P μ Y w θ ^ 2 ∂μ = l2DecayFactor P μ Y ^ n := by
  induction n with
  | zero => simp [wordWeight_nil]
  | succ n ih =>
    rw [sum_wordsOfLength_succ, pow_succ, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hlen_w : w.length = n := mem_wordsOfLength.mp hw
    have hsm := stronglyMeasurable_wordWeight_levelFiltration P μ
      (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) hlen_w.le
    have hint_w2 : Integrable (fun θ ↦ wordWeight P μ Y w θ ^ 2) μ := integrable_wordWeight_sq P w
    have hrew : ∀ i : Fin m, ∫ θ, wordWeight P μ Y (w ++ [i]) θ ^ 2 ∂μ =
        (∫ θ, wordWeight P μ Y w θ ^ 2 ∂μ) *
          ((∫ θ, baseRatio Y i θ ^ 2 ∂μ) * P.len i ^ (2 * (boxDimExp P μ Y - 1))) := by
      intro i
      have hind_step : (fun θ ↦ wordWeight P μ Y w θ ^ 2) ⟂ᵢ[μ]
          (fun θ ↦ (stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) ^ 2) := by
        have hm1 : Measurable[levelFiltration Y n] (fun θ ↦ wordWeight P μ Y w θ ^ 2) :=
          hsm.measurable.pow_const 2
        have hm2 : Measurable[⨆ z ∈ ({w} : Set (List (Fin m))),
            MeasurableSpace.comap (Y z) inferInstance]
            (fun θ ↦ (stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) ^ 2) := by
          have hm_step : Measurable[MeasurableSpace.comap (Y w) inferInstance] (stepRatio Y w i) :=
            @measurable_stepRatio m Θ (MeasurableSpace.comap (Y w) inferInstance) Y w i
              (Measurable.of_comap_le le_rfl)
          exact ((hm_step.mul_const _).pow_const 2).mono
            (le_iSup_of_le w (le_iSup_of_le (Set.mem_singleton w) le_rfl)) le_rfl
        have hind_sig := indep_iSup_comap_levelFiltration (μ := μ) (Y := Y) (S := {w}) (n := n)
          fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz, hlen_w]
        exact (indep_of_indep_of_le hind_sig hm2.comap_le hm1.comap_le).symm
      have hint_s2 :
          Integrable (fun θ ↦ (stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) ^ 2) μ := by
        have hm : Measurable (fun θ ↦ (stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) ^ 2) :=
          ((measurable_stepRatio w i
            (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) w)).mul_const _).pow_const 2
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun θ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hs1 : stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1) ≤ 1 := by
          have ha := stepRatio_le_one Y w i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) w θ)
          have hl := Real.rpow_le_one (P.len_nonneg i) (P.len_le_one i)
            (sub_nonneg.mpr (one_le_boxDimExp (μ := μ) (Y := Y) P))
          exact (mul_le_mul ha hl (Real.rpow_nonneg (P.len_nonneg i) _) zero_le_one).trans_eq
            (one_mul 1)
        exact pow_le_one₀ (mul_nonneg (stepRatio_nonneg _ _ _ _)
          (Real.rpow_nonneg (P.len_nonneg i) _)) hs1
      have hmul_eq : (fun θ ↦ wordWeight P μ Y (w ++ [i]) θ ^ 2) =
          (fun θ ↦ wordWeight P μ Y w θ ^ 2) *
            (fun θ ↦ (stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) ^ 2) := by
        ext θ
        rw [Pi.mul_apply, wordWeight_append_singleton, mul_pow]
      rw [hmul_eq, hind_step.integral_mul_eq_mul_integral hint_w2.aestronglyMeasurable
        hint_s2.aestronglyMeasurable]
      congr 1
      have hsq_step : (fun θ ↦ (stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)) ^ 2) =
          fun θ ↦ stepRatio Y w i θ ^ 2 * P.len i ^ (2 * (boxDimExp P μ Y - 1)) := by
        ext θ
        rw [mul_pow, ← Real.rpow_two (P.len i ^ (boxDimExp P μ Y - 1)),
          ← Real.rpow_mul (P.len_nonneg i), mul_comm _ 2]
      rw [hsq_step, integral_mul_const]
      congr 1
      exact (identDistrib_stepRatio w i).sq.integral_eq
    calc ∑ i : Fin m, ∫ θ, wordWeight P μ Y (w ++ [i]) θ ^ 2 ∂μ
        = ∑ i : Fin m, (∫ θ, wordWeight P μ Y w θ ^ 2 ∂μ) *
            ((∫ θ, baseRatio Y i θ ^ 2 ∂μ) * P.len i ^ (2 * (boxDimExp P μ Y - 1))) :=
          Finset.sum_congr rfl fun i _ ↦ hrew i
      _ = (∫ θ, wordWeight P μ Y w θ ^ 2 ∂μ) *
            ∑ i : Fin m, (∫ θ, baseRatio Y i θ ^ 2 ∂μ) * P.len i ^ (2 * (boxDimExp P μ Y - 1)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (∫ θ, wordWeight P μ Y w θ ^ 2 ∂μ) * l2DecayFactor P μ Y := by
          rw [l2DecayFactor_eq_sum]

/-- Uniform $L^2$ bound for `levelSum P μ Y`: $\exists B,\, \forall n,\, \mathbb{E}[Y_n^2] \le B$.
-/
theorem exists_bound_integral_sq_levelSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∃ B : ℝ, ∀ n : ℕ, ∫ θ, levelSum P μ Y n θ ^ 2 ∂μ ≤ B := by
  let C : ℝ := ∫ θ, (∑ i : Fin m, baseRatio Y i θ * P.len i ^ (boxDimExp P μ Y - 1)) ^ 2 ∂μ
  have hstep : ∀ n : ℕ,
      ∫ θ, levelSum P μ Y (n + 1) θ ^ 2 ∂μ ≤
        ∫ θ, levelSum P μ Y n θ ^ 2 ∂μ + C * l2DecayFactor P μ Y ^ n := by
    intro n
    let g : List (Fin m) → Θ → ℝ := fun w θ ↦
      ∑ i : Fin m, stepRatio Y w i θ * P.len i ^ (boxDimExp P μ Y - 1)
    have hg_meas : ∀ w : List (Fin m),
        Measurable[⨆ z ∈ ({w} : Set (List (Fin m))),
          MeasurableSpace.comap (Y z) inferInstance] (g w) := fun w ↦ by
      refine Finset.measurable_fun_sum _ fun i _ ↦ Measurable.mul_const ?_ _
      exact (measurable_stepRatio_comap i).mono
        (le_iSup_of_le w (le_iSup_of_le (Set.mem_singleton w) le_rfl)) le_rfl
    have hg_int : ∀ w : List (Fin m), Integrable (g w) μ := fun w ↦
      integrable_finsetSum _ fun i _ ↦
        ((identDistrib_stepRatio w i).symm.integrable_snd (integrable_baseRatio i)).mul_const _
    have hg_int_sq : ∀ w : List (Fin m), Integrable (fun θ ↦ g w θ ^ 2) μ := fun w ↦ by
      have hm : Measurable (fun θ ↦ g w θ ^ 2) :=
        (Finset.measurable_fun_sum _ fun i _ ↦
          (measurable_stepRatio w i
            (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) w)).mul_const _).pow_const 2
      refine Integrable.of_bound hm.aestronglyMeasurable ((m : ℝ) ^ 2) (ae_of_all μ fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hg_nonneg : 0 ≤ g w θ := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (stepRatio_nonneg _ _ _ _) (Real.rpow_nonneg (P.len_nonneg i) _)
      have hg_le : g w θ ≤ (m : ℝ) := by
        calc g w θ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have ha := stepRatio_le_one Y w i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) w θ)
              have hl := Real.rpow_le_one (P.len_nonneg i) (P.len_le_one i)
                (sub_nonneg.mpr (one_le_boxDimExp (μ := μ) (Y := Y) P))
              exact (mul_le_mul ha hl (Real.rpow_nonneg (P.len_nonneg i) _) zero_le_one).trans_eq
                (one_mul 1)
          _ = (m : ℝ) := by simp
      exact pow_le_pow_left₀ hg_nonneg hg_le 2
    have hg_mean : ∀ w : List (Fin m), ∫ θ, g w θ ∂μ = 1 := fun w ↦ by
      rw [integral_finsetSum _ fun i _ ↦
        ((identDistrib_stepRatio w i).symm.integrable_snd (integrable_baseRatio i)).mul_const _]
      simp_rw [integral_mul_const, integral_stepRatio_eq]
      exact sum_branchProb P
    have hg_sq_eq : ∀ w : List (Fin m), ∫ θ, g w θ ^ 2 ∂μ = C := fun w ↦ by
      let φ : (Fin (m - 1) → ℝ) → ℝ := fun v ↦
        (∑ i : Fin m,
          stepRatio (fun _ (x : Fin (m - 1) → ℝ) j ↦ x j) [] i v *
            P.len i ^ (boxDimExp P μ Y - 1)) ^ 2
      have hφ : Measurable φ :=
        (Finset.measurable_fun_sum _ fun i _ ↦
          (measurable_stepRatio [] i measurable_id).mul_const _).pow_const 2
      have hid := (IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) w).comp hφ
      have hL : φ ∘ Y w = fun θ ↦ g w θ ^ 2 := by
        ext θ
        simp only [Function.comp_apply, φ, g, stepRatio_def, stepSignedRatio_def, extCoord_def]
      have hR : φ ∘ Y [] = fun θ ↦
          (∑ i : Fin m, baseRatio Y i θ * P.len i ^ (boxDimExp P μ Y - 1)) ^ 2 := by
        ext θ
        simp only [Function.comp_apply, φ, baseRatio_def, stepRatio_def, stepSignedRatio_def,
          extCoord_def]
      rw [← hL]
      change ∫ θ, (φ ∘ Y w) θ ∂μ = C
      rw [hid.integral_eq, hR]
    have hsucc_sq : (fun θ ↦ levelSum P μ Y (n + 1) θ ^ 2) =
        fun θ ↦ ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
          (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * (g u θ * g v θ) := by
      ext θ
      rw [levelSum_succ, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [g]
      ring
    have hint_uv : ∀ u ∈ wordsOfLength m n, ∀ v ∈ wordsOfLength m n,
        Integrable (fun θ ↦ (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * (g u θ * g v θ)) μ := by
      intro u _ v _
      have hm_u : Measurable (wordWeight P μ Y u) :=
        (measurable_wordHeight u
          (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).mul_const _
      have hm_v : Measurable (wordWeight P μ Y v) :=
        (measurable_wordHeight v
          (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).mul_const _
      have hm_gu : Measurable (g u) := Finset.measurable_fun_sum _ fun i _ ↦
        (measurable_stepRatio u i
          (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) u)).mul_const _
      have hm_gv : Measurable (g v) := Finset.measurable_fun_sum _ fun i _ ↦
        (measurable_stepRatio v i
          (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) v)).mul_const _
      refine Integrable.of_bound
        (((hm_u.mul hm_v).mul (hm_gu.mul hm_gv)).aestronglyMeasurable) ((m : ℝ) ^ 2)
        (ae_of_all μ fun θ ↦ ?_)
      have h1 : 0 ≤ wordWeight P μ Y u θ * wordWeight P μ Y v θ :=
        mul_nonneg (wordWeight_nonneg P μ Y u θ) (wordWeight_nonneg P μ Y v θ)
      have h2 : wordWeight P μ Y u θ * wordWeight P μ Y v θ ≤ 1 :=
        (mul_le_mul (wordWeight_le_one P u θ) (wordWeight_le_one P v θ)
          (wordWeight_nonneg P μ Y v θ) zero_le_one).trans_eq (one_mul 1)
      have h3 : 0 ≤ g u θ := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (stepRatio_nonneg _ _ _ _) (Real.rpow_nonneg (P.len_nonneg i) _)
      have h4 : 0 ≤ g v θ := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (stepRatio_nonneg _ _ _ _) (Real.rpow_nonneg (P.len_nonneg i) _)
      have h5 : g u θ ≤ (m : ℝ) := by
        calc g u θ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have ha := stepRatio_le_one Y u i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) u θ)
              have hl := Real.rpow_le_one (P.len_nonneg i) (P.len_le_one i)
                (sub_nonneg.mpr (one_le_boxDimExp (μ := μ) (Y := Y) P))
              exact (mul_le_mul ha hl (Real.rpow_nonneg (P.len_nonneg i) _) zero_le_one).trans_eq
                (one_mul 1)
          _ = (m : ℝ) := by simp
      have h6 : g v θ ≤ (m : ℝ) := by
        calc g v θ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have ha := stepRatio_le_one Y v i θ (IsStatSelfAffineProcess.mem_Icc (μ := μ) v θ)
              have hl := Real.rpow_le_one (P.len_nonneg i) (P.len_le_one i)
                (sub_nonneg.mpr (one_le_boxDimExp (μ := μ) (Y := Y) P))
              exact (mul_le_mul ha hl (Real.rpow_nonneg (P.len_nonneg i) _) zero_le_one).trans_eq
                (one_mul 1)
          _ = (m : ℝ) := by simp
      rw [Real.norm_of_nonneg (mul_nonneg h1 (mul_nonneg h3 h4))]
      have h34 : g u θ * g v θ ≤ (m : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul h5 h6 h4 (by positivity)
      exact (mul_le_mul h2 h34 (mul_nonneg h3 h4) zero_le_one).trans_eq (one_mul _)
    have hint_outer : ∀ u ∈ wordsOfLength m n,
        Integrable (fun θ ↦ ∑ v ∈ wordsOfLength m n,
          (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * (g u θ * g v θ)) μ :=
      fun u hu ↦ integrable_finsetSum _ fun v hv ↦ hint_uv u hu v hv
    rw [hsucc_sq, integral_finsetSum _ hint_outer]
    have hinner_eq :
        ∑ u ∈ wordsOfLength m n, ∫ θ, (∑ v ∈ wordsOfLength m n,
          (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * (g u θ * g v θ)) ∂μ =
        ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
          ∫ θ, (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * (g u θ * g v θ) ∂μ :=
      Finset.sum_congr rfl fun u hu ↦
        integral_finsetSum _ fun v hv ↦ hint_uv u hu v hv
    rw [hinner_eq]
    have hsplit_eq : ∀ u ∈ wordsOfLength m n, ∀ v ∈ wordsOfLength m n,
        ∫ θ, (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * (g u θ * g v θ) ∂μ =
          if u = v then (∫ θ, wordWeight P μ Y u θ ^ 2 ∂μ) * C
          else ∫ θ, wordWeight P μ Y u θ * wordWeight P μ Y v θ ∂μ := by
      intro u hu v hv
      have hlen_u : u.length = n := mem_wordsOfLength.mp hu
      have hlen_v : v.length = n := mem_wordsOfLength.mp hv
      have hm_uv : Measurable[levelFiltration Y n]
          (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y v θ) :=
        ((stronglyMeasurable_wordWeight_levelFiltration P μ
          (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) hlen_u.le).measurable).mul
          ((stronglyMeasurable_wordWeight_levelFiltration P μ
            (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) hlen_v.le).measurable)
      split_ifs with huv
      · subst huv
        have hind : (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y u θ) ⟂ᵢ[μ]
            (fun θ ↦ g u θ * g u θ) := by
          have hm2 : Measurable[⨆ z ∈ ({u} : Set (List (Fin m))),
              MeasurableSpace.comap (Y z) inferInstance] (fun θ ↦ g u θ * g u θ) :=
            (hg_meas u).mul (hg_meas u)
          have hind_sig := indep_iSup_comap_levelFiltration (μ := μ) (Y := Y)
            (S := {u}) (n := n) fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz, hlen_u]
          exact (indep_of_indep_of_le hind_sig hm2.comap_le hm_uv.comap_le).symm
        have hm_uu : AEStronglyMeasurable (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y u θ) μ :=
          (hm_uv.mono ((levelFiltration Y).le n) le_rfl).aestronglyMeasurable
        have hm_gg : AEStronglyMeasurable (fun θ ↦ g u θ * g u θ) μ := by
          simpa [sq] using (hg_int_sq u).aestronglyMeasurable
        rw [hind.integral_fun_mul_eq_mul_integral hm_uu hm_gg]
        simp_rw [← sq, hg_sq_eq u]
      · have hle_mΘ : ∀ z : List (Fin m), MeasurableSpace.comap (Y z) inferInstance ≤ mΘ :=
          fun z ↦ (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) z).comap_le
        have hind_i := IsStatSelfAffineProcess.iIndepFun (μ := μ) (Y := Y).iIndep
        have hind_fn : Indep (levelFiltration Y n)
            (MeasurableSpace.comap (fun θ ↦ g u θ * g v θ) inferInstance) μ := by
          have hind_s : Indep (levelFiltration Y n)
              (⨆ z ∈ ({u, v} : Set (List (Fin m))),
                MeasurableSpace.comap (Y z) inferInstance) μ := by
            have hdisj : Disjoint ({u, v} : Set (List (Fin m)))
                {z : List (Fin m) | z.length < n} :=
              Set.disjoint_left.mpr fun z hz (hlt : z.length < n) ↦ by
                rcases hz with rfl | rfl <;> omega
            refine (indep_of_indep_of_le_right (indep_iSup_of_disjoint hle_mΘ hind_i hdisj) ?_).symm
            refine le_trans inf_le_right (iSup_le fun ⟨z, hz⟩ ↦ ?_)
            exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)
          have hm_uv_g : Measurable[⨆ z ∈ ({u, v} : Set (List (Fin m))),
              MeasurableSpace.comap (Y z) inferInstance] (fun θ ↦ g u θ * g v θ) := by
            have hgu : Measurable[⨆ z ∈ ({u, v} : Set (List (Fin m))),
                MeasurableSpace.comap (Y z) inferInstance] (g u) :=
              (hg_meas u).mono (iSup₂_le fun z hz ↦ by
                rw [Set.mem_singleton_iff.mp hz]
                exact le_iSup_of_le u (le_iSup_of_le (Or.inl rfl) le_rfl)) le_rfl
            have hgv : Measurable[⨆ z ∈ ({u, v} : Set (List (Fin m))),
                MeasurableSpace.comap (Y z) inferInstance] (g v) :=
              (hg_meas v).mono (iSup₂_le fun z hz ↦ by
                rw [Set.mem_singleton_iff.mp hz]
                exact le_iSup_of_le v (le_iSup_of_le (Or.inr rfl) le_rfl)) le_rfl
            exact hgu.mul hgv
          exact indep_of_indep_of_le_right hind_s hm_uv_g.comap_le
        have hind_fun : (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y v θ) ⟂ᵢ[μ]
            (fun θ ↦ g u θ * g v θ) :=
          indep_of_indep_of_le_left hind_fn hm_uv.comap_le
        have hind_g : (g u) ⟂ᵢ[μ] (g v) := by
          have hdisj : Disjoint ({u} : Set (List (Fin m))) ({v} : Set (List (Fin m))) :=
            Set.disjoint_singleton.mpr huv
          exact indep_of_indep_of_le (indep_iSup_of_disjoint hle_mΘ hind_i hdisj)
            (hg_meas u).comap_le (hg_meas v).comap_le
        have hm_uu : AEStronglyMeasurable
            (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y v θ) μ :=
          (hm_uv.mono ((levelFiltration Y).le n) le_rfl).aestronglyMeasurable
        have hm_gg : AEStronglyMeasurable (fun θ ↦ g u θ * g v θ) μ :=
          ((hg_int u).aestronglyMeasurable).mul ((hg_int v).aestronglyMeasurable)
        rw [hind_fun.integral_fun_mul_eq_mul_integral hm_uu hm_gg,
          hind_g.integral_fun_mul_eq_mul_integral (hg_int u).aestronglyMeasurable
            (hg_int v).aestronglyMeasurable,
          hg_mean u, hg_mean v, mul_one, mul_one]
    calc ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
            ∫ θ, (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * (g u θ * g v θ) ∂μ
        = ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
            if u = v then (∫ θ, wordWeight P μ Y u θ ^ 2 ∂μ) * C
            else ∫ θ, wordWeight P μ Y u θ * wordWeight P μ Y v θ ∂μ := by
          refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦
            hsplit_eq u hu v hv
      _ ≤ ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
            ((if u = v then (∫ θ, wordWeight P μ Y u θ ^ 2 ∂μ) * C else 0) +
              ∫ θ, wordWeight P μ Y u θ * wordWeight P μ Y v θ ∂μ) := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs with huv
          · refine le_add_of_nonneg_right ?_
            exact integral_nonneg fun θ ↦ mul_nonneg (wordWeight_nonneg _ _ _ _ _)
              (wordWeight_nonneg _ _ _ _ _)
          · rw [zero_add]
      _ = (∑ u ∈ wordsOfLength m n, (∫ θ, wordWeight P μ Y u θ ^ 2 ∂μ) * C) +
            ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
              ∫ θ, wordWeight P μ Y u θ * wordWeight P μ Y v θ ∂μ := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          simp [hu]
      _ = C * l2DecayFactor P μ Y ^ n + ∫ θ, levelSum P μ Y n θ ^ 2 ∂μ := by
          congr 1
          · rw [← Finset.sum_mul, integral_sum_wordWeight_sq P n, mul_comm]
          · have hint_w : ∀ u ∈ wordsOfLength m n, ∀ v ∈ wordsOfLength m n,
                Integrable (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y v θ) μ := by
              intro u _ v _
              have hm_w : Measurable (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y v θ) :=
                ((measurable_wordHeight u
                  (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).mul_const _).mul
                  ((measurable_wordHeight v
                    (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).mul_const _)
              refine Integrable.of_bound hm_w.aestronglyMeasurable 1 (ae_of_all μ fun θ ↦ ?_)
              rw [Real.norm_of_nonneg (mul_nonneg (wordWeight_nonneg _ _ _ _ _)
                (wordWeight_nonneg _ _ _ _ _))]
              exact (mul_le_mul (wordWeight_le_one P u θ) (wordWeight_le_one P v θ)
                (wordWeight_nonneg _ _ _ _ _) zero_le_one).trans_eq (one_mul 1)
            have hsq : (fun θ ↦ levelSum P μ Y n θ ^ 2) = fun θ ↦
                ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
                  wordWeight P μ Y u θ * wordWeight P μ Y v θ := by
              ext θ; simp_rw [levelSum_def, sq, Finset.sum_mul, Finset.mul_sum]
            rw [hsq, integral_finsetSum _ fun u hu ↦
              integrable_finsetSum _ fun v hv ↦ hint_w u hu v hv]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            exact (integral_finsetSum _ fun v hv ↦ hint_w u hu v hv).symm
      _ = ∫ θ, levelSum P μ Y n θ ^ 2 ∂μ + C * l2DecayFactor P μ Y ^ n := add_comm _ _
  let α : ℝ := l2DecayFactor P μ Y
  have hα0 : 0 ≤ α := l2DecayFactor_nonneg P
  have hα1 : α < 1 := l2DecayFactor_lt_one (μ := μ) (Y := Y) P
  have hbound_n : ∀ n : ℕ,
      ∫ θ, levelSum P μ Y n θ ^ 2 ∂μ ≤ 1 + C / (1 - α) := by
    have hsum_le : ∀ n : ℕ,
        ∫ θ, levelSum P μ Y n θ ^ 2 ∂μ ≤ 1 + C * ∑ k ∈ Finset.range n, α ^ k := by
      intro n
      induction n with
      | zero => simp [levelSum_zero]
      | succ n ih =>
        calc ∫ θ, levelSum P μ Y (n + 1) θ ^ 2 ∂μ
            ≤ ∫ θ, levelSum P μ Y n θ ^ 2 ∂μ + C * α ^ n := hstep n
          _ ≤ (1 + C * ∑ k ∈ Finset.range n, α ^ k) + C * α ^ n := add_le_add ih le_rfl
          _ = 1 + C * ∑ k ∈ Finset.range (n + 1), α ^ k := by
              rw [Finset.sum_range_succ]; ring
    intro n
    have hgeom : ∑ k ∈ Finset.range n, α ^ k ≤ (1 - α)⁻¹ := by
      rw [geom_sum_eq (ne_of_lt hα1)]
      have hsub : 0 < 1 - α := sub_pos.mpr hα1
      rw [← neg_div_neg_eq (α ^ n - 1) (α - 1), neg_sub, neg_sub, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα0 n)) hsub.le
    calc ∫ θ, levelSum P μ Y n θ ^ 2 ∂μ
        ≤ 1 + C * ∑ k ∈ Finset.range n, α ^ k := hsum_le n
      _ ≤ 1 + C * (1 - α)⁻¹ := by gcongr
      _ = 1 + C / (1 - α) := by rw [div_eq_mul_inv]
  exact ⟨1 + C / (1 - α), hbound_n⟩

/-- Boundedness of the second-moment sequence `n ↦ ∫ (condScaleSum P μ Y n θ)^2 ∂μ`. -/
theorem bddAbove_range_integral_sq_condScaleSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    BddAbove (Set.range fun n : ℕ ↦ ∫ θ, condScaleSum P μ Y n θ ^ 2 ∂μ) := by
  obtain ⟨B, hB⟩ := exists_bound_integral_sq_levelSum (μ := μ) (Y := Y) P
  refine ⟨B, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  have hsq : (fun θ ↦ condScaleSum P μ Y n θ ^ 2) =ᵐ[μ] (fun θ ↦ levelSum P μ Y n θ ^ 2) := by
    filter_upwards [condScaleSum_ae_eq_levelSum (μ := μ) (Y := Y) P n] with θ hθ
    rw [hθ]
  rw [integral_congr_ae hsq]
  exact hB n

/-- Finite supremum $\sup_n \mathbb{E}[Y_n^2] < \infty$ in `ℝ≥0∞`. -/
theorem iSup_ennreal_integral_sq_condScaleSum_lt_top (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    (⨆ n : ℕ, ENNReal.ofReal (∫ θ, condScaleSum P μ Y n θ ^ 2 ∂μ)) < ⊤ := by
  obtain ⟨B, hB⟩ := bddAbove_range_integral_sq_condScaleSum (μ := μ) (Y := Y) P
  refine lt_of_le_of_lt (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hB ⟨n, rfl⟩))
    ENNReal.ofReal_lt_top

end L2Boundedness

end Papers.arxiv_2208_00035

