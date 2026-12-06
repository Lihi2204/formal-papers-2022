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

public import Papers.arxiv_2208_00035.Martingale

import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Exponential L² Scale Approximation Between Stopping Sums and Level Sums

This module proves the quantitative exponential $L^2$ approximation bound
$\mathbb{E}[(X_n - Y_n)^2] \le C \alpha^n$ between the scale stopping-set sum $X_n$ (`scaleSum`)
and the conditional expectation $Y_n = \mathbb{E}[X_n \mid \mathscr{F}_n]$ (`condScaleSum`) via
the longest-common-prefix variance decomposition (`arXiv:2208.00035`).

## Main declarations

* `Papers.«arxiv-2208.00035».exists_pos_integral_scaleSum_sub_condScaleSum_sq_le`,
  `Papers.«arxiv-2208.00035».exists_pos_integral_scaleSum_sub_levelSum_sq_le`: exponential $L^2$
  error decay $\mathbb{E}[(X_n - Y_n)^2] \le C \alpha^n$.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - `\label{estimation}`, `\label{eq:L2-estimate}`, `\label{eq:the big one}`,
    `\label{the ugly one}`, and `\label{the last one}` (lines 909--1009):
    `exists_pos_integral_scaleSum_sub_condScaleSum_sq_le`,
    `exists_pos_integral_scaleSum_sub_levelSum_sq_le`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Exponential L² approximation between scaleSum and condScaleSum -/

section ScaleApproximation

variable {m : ℕ} {Θ : Type*} [mΘ : MeasurableSpace Θ]

private lemma integrable_sum_subStopRelWeight_sq (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (n : ℕ) (w : List (Fin m)) :
    Integrable (fun θ ↦ (∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ - 1) ^ 2) μ := by
  have hm : Measurable (fun θ ↦
      (∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ - 1) ^ 2) :=
    ((Finset.measurable_fun_sum _ fun γ _ ↦
      (Finset.measurable_fun_prod _ fun _ _ ↦ measurable_stepRatio _ _
        (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) _)).mul_const _).sub_const
      1).pow_const 2
  have hle : ∀ θ, ‖(∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ - 1) ^ 2‖ ≤
      (((P.subStoppingSet n w).card : ℝ) + 1) ^ 2 := by
    intro θ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnonneg : 0 ≤ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ :=
      Finset.sum_nonneg fun γ _ ↦ subStopRelWeight_nonneg P μ Y n γ θ
    have hle_card : ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ ≤
        ((P.subStoppingSet n w).card : ℝ) :=
      (Finset.sum_le_sum fun γ _ ↦ subStopRelWeight_le_one P n γ θ).trans_eq (by simp)
    have habs : |∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ - 1| ≤
        ((P.subStoppingSet n w).card : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all μ hle)

/-- Uniform constant
$C' := 1 + \sum_{k, l} \frac{\mathbb{E}[a_k a_l]}{\mathbb{E}[a_k]\mathbb{E}[a_l]}$
(using Lean's `0 / 0 = 0` convention when an interior index satisfies $\mathbb{E}[a_k] = 0$). -/
private noncomputable def crossRatioConst
    (μ : Measure Θ) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) : ℝ :=
  1 + ∑ k : Fin m, ∑ l : Fin m,
    (∫ θ, baseRatio Y k θ * baseRatio Y l θ ∂μ) /
      ((∫ θ, baseRatio Y k θ ∂μ) * (∫ θ, baseRatio Y l θ ∂μ))

private lemma crossRatioConst_pos
    (μ : Measure Θ) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) :
    0 < crossRatioConst μ Y := by
  have hsum_nonneg : 0 ≤ ∑ k : Fin m, ∑ l : Fin m,
      (∫ θ, baseRatio Y k θ * baseRatio Y l θ ∂μ) /
        ((∫ θ, baseRatio Y k θ ∂μ) * (∫ θ, baseRatio Y l θ ∂μ)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg
      (integral_nonneg fun _ ↦ mul_nonneg (baseRatio_nonneg _ _ _) (baseRatio_nonneg _ _ _))
      (mul_nonneg (integral_nonneg fun _ ↦ baseRatio_nonneg _ _ _)
        (integral_nonneg fun _ ↦ baseRatio_nonneg _ _ _))
  unfold crossRatioConst; linarith

private lemma integral_baseRatio_mul_le_crossRatioConst
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (k l : Fin m) :
    ∫ θ, baseRatio Y k θ * baseRatio Y l θ ∂μ ≤
      crossRatioConst μ Y * ((∫ θ, baseRatio Y k θ ∂μ) * (∫ θ, baseRatio Y l θ ∂μ)) := by
  have hk_nonneg : 0 ≤ ∫ θ, baseRatio Y k θ ∂μ := integral_nonneg fun _ ↦ baseRatio_nonneg _ _ _
  have hl_nonneg : 0 ≤ ∫ θ, baseRatio Y l θ ∂μ := integral_nonneg fun _ ↦ baseRatio_nonneg _ _ _
  by_cases hpos : 0 < (∫ θ, baseRatio Y k θ ∂μ) * (∫ θ, baseRatio Y l θ ∂μ)
  · let t : Fin m → Fin m → ℝ := fun a b ↦
      (∫ θ, baseRatio Y a θ * baseRatio Y b θ ∂μ) /
        ((∫ θ, baseRatio Y a θ ∂μ) * (∫ θ, baseRatio Y b θ ∂μ))
    have hterm_nonneg : ∀ a b : Fin m, 0 ≤ t a b := fun _ _ ↦ div_nonneg
      (integral_nonneg fun _ ↦ mul_nonneg (baseRatio_nonneg _ _ _) (baseRatio_nonneg _ _ _))
      (mul_nonneg (integral_nonneg fun _ ↦ baseRatio_nonneg _ _ _)
        (integral_nonneg fun _ ↦ baseRatio_nonneg _ _ _))
    have h1 : t k l ≤ ∑ b : Fin m, t k b :=
      Finset.single_le_sum (fun b _ ↦ hterm_nonneg k b) (Finset.mem_univ l)
    have h2 : ∑ b : Fin m, t k b ≤ ∑ a : Fin m, ∑ b : Fin m, t a b :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hterm_nonneg a b)
        (Finset.mem_univ k)
    refine (div_le_iff₀ hpos).mp ?_
    unfold crossRatioConst; change t k l ≤ 1 + ∑ a : Fin m, ∑ b : Fin m, t a b
    linarith [h1.trans h2]
  · have hmul_zero : (∫ θ, baseRatio Y k θ ∂μ) * (∫ θ, baseRatio Y l θ ∂μ) = 0 :=
      le_antisymm (not_lt.mp hpos) (mul_nonneg hk_nonneg hl_nonneg)
    rcases mul_eq_zero.mp hmul_zero with hk0 | hl0
    · have hae := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all μ fun _ ↦ baseRatio_nonneg _ _ _) (integrable_baseRatio k)).mp hk0
      have hae_mul : (fun θ ↦ baseRatio Y k θ * baseRatio Y l θ) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hae] with θ hθ; simp [hθ]
      rw [integral_congr_ae hae_mul, integral_zero, hk0, zero_mul, mul_zero]
    · have hae := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all μ fun _ ↦ baseRatio_nonneg _ _ _) (integrable_baseRatio l)).mp hl0
      have hae_mul : (fun θ ↦ baseRatio Y k θ * baseRatio Y l θ) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hae] with θ hθ; simp [hθ]
      rw [integral_congr_ae hae_mul, integral_zero, hl0, mul_zero, mul_zero]

private lemma integrable_relWordWeight_mul_relWordWeight (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (u₁ v₁ u₂ v₂ : List (Fin m)) :
    Integrable (fun θ ↦ relWordWeight P μ Y u₁ v₁ θ * relWordWeight P μ Y u₂ v₂ θ) μ := by
  have hm : Measurable (fun θ ↦ relWordWeight P μ Y u₁ v₁ θ * relWordWeight P μ Y u₂ v₂ θ) :=
    ((Finset.measurable_fun_prod _ fun _ _ ↦ measurable_stepRatio _ _
      (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) _)).mul_const _).mul
      ((Finset.measurable_fun_prod _ fun _ _ ↦ measurable_stepRatio _ _
        (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) _)).mul_const _)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (relWordWeight_nonneg _ _ _ _ _ _)
    (relWordWeight_nonneg _ _ _ _ _ _))]
  exact (mul_le_mul (relWordWeight_le_one P u₁ v₁ θ) (relWordWeight_le_one P u₂ v₂ θ)
    (relWordWeight_nonneg _ _ _ _ _ _) zero_le_one).trans_eq (one_mul 1)

private lemma prod_branchProb_eq_list_prod (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) (v : List (Fin m)) :
    ∏ k : Fin v.length, branchProb P μ Y v[k.1] = (v.map (branchProb P μ Y)).prod := by
  induction v with
  | nil => simp
  | cons a u ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    change (∏ k : Fin (u.length + 1), branchProb P μ Y (a :: u)[k.1]) = _
    rw [Fin.prod_univ_succ]
    rfl

private lemma integral_relWordWeight_eq_prod_branchProb (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsStatSelfAffineProcess μ Y] (u v : List (Fin m)) :
    ∫ θ, relWordWeight P μ Y u v θ ∂μ = ∏ k : Fin v.length, branchProb P μ Y v[k.1] := by
  rw [(identDistrib_relWordWeight P u v).integral_eq]
  exact integral_wordWeight_eq_prod P v

private lemma relWordWeight_drop_split (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) {w γ σ : List (Fin m)}
    (hw : w <+: γ) (hγ : γ <+: σ) (θ : Θ) :
    relWordWeight P μ Y w (σ.drop w.length) θ =
      relWordWeight P μ Y w (γ.drop w.length) θ * relWordWeight P μ Y γ (σ.drop γ.length) θ := by
  rcases hw with ⟨u, rfl⟩
  rcases hγ with ⟨t, rfl⟩
  have h1 : ((w ++ u) ++ t).drop w.length = u ++ t := by rw [List.append_assoc, List.drop_left]
  have h2 : (w ++ u).drop w.length = u := List.drop_left
  have h3 : ((w ++ u) ++ t).drop (w ++ u).length = t := List.drop_left
  rw [h1, h2, h3, relWordWeight_def, relWordWeight_def, relWordWeight_def, P.wordLen_append,
    Real.mul_rpow (P.wordLen_nonneg _) (P.wordLen_nonneg _)]
  have hprod :
      ∏ k : Fin (u ++ t).length, stepRatio Y (w ++ (u ++ t).take k.1) (u ++ t)[k.1] θ =
        (∏ k : Fin u.length, stepRatio Y (w ++ u.take k.1) u[k.1] θ) *
        (∏ k : Fin t.length, stepRatio Y ((w ++ u) ++ t.take k.1) t[k.1] θ) := by
    have hlen : u.length + t.length = (u ++ t).length := by simp
    rw [← Fin.prod_congr' _ hlen, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [Fin.cast, Fin.val_castAdd]
      rw [List.take_append_of_le_length k.2.le, List.getElem_append_left k.2]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [Fin.cast, Fin.val_natAdd]
      have hge : u.length ≤ u.length + k.1 := Nat.le_add_right _ _
      rw [List.take_append, List.take_of_length_le hge, List.getElem_append_right hge]
      simp_rw [Nat.add_sub_cancel_left, List.append_assoc]
  rw [hprod]; ring

private lemma relWordWeight_split_first_letter (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) {γ σ : List (Fin m)}
    (hγσ : γ <+: σ) (hlt : γ.length < σ.length) (θ : Θ) :
    relWordWeight P μ Y γ (σ.drop γ.length) θ =
      (stepRatio Y γ (σ[γ.length]'hlt) θ * P.len (σ[γ.length]'hlt) ^ (boxDimExp P μ Y - 1)) *
        relWordWeight P μ Y (γ ++ [σ[γ.length]'hlt]) (σ.drop (γ.length + 1)) θ := by
  rcases hγσ with ⟨t, rfl⟩
  have hdrop : (γ ++ t).drop γ.length = t := List.drop_left
  have ht_ne : t ≠ [] := by intro h; simp [h] at hlt
  have ht_pos : 0 < t.length := List.length_pos_of_ne_nil ht_ne
  have hdrop1 : (γ ++ t).drop (γ.length + 1) = t.drop 1 := by
    rw [List.drop_append, List.drop_of_length_le (Nat.le_succ _), List.nil_append,
      Nat.add_sub_cancel_left]
  have hget : (γ ++ t)[γ.length]'(by simpa using hlt) = t[0]'ht_pos := by simp
  rw [hdrop, hdrop1]
  have hcons : t = [t[0]'ht_pos] ++ t.drop 1 := by
    cases t with
    | nil => exact absurd rfl ht_ne
    | cons a s => simp
  conv_lhs => rw [hcons]
  rw [relWordWeight_def, relWordWeight_def, P.wordLen_append, P.wordLen_singleton,
    Real.mul_rpow (P.len_nonneg _) (P.wordLen_nonneg _)]
  have hlen : 1 + (t.drop 1).length = ([t[0]'ht_pos] ++ t.drop 1).length := by
    simp only [List.length_append, List.length_singleton, List.length_drop]
  have hprod :
      ∏ k : Fin ([t[0]'ht_pos] ++ t.drop 1).length,
          stepRatio Y (γ ++ ([t[0]'ht_pos] ++ t.drop 1).take k.1)
            ([t[0]'ht_pos] ++ t.drop 1)[k.1] θ =
        stepRatio Y γ (t[0]'ht_pos) θ *
          ∏ k : Fin (t.drop 1).length,
            stepRatio Y ((γ ++ [t[0]'ht_pos]) ++ (t.drop 1).take k.1) (t.drop 1)[k.1] θ := by
    rw [← Fin.prod_congr' _ hlen, Fin.prod_univ_add, Fin.prod_univ_one]
    congr 1
    · simp [Fin.cast]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [Fin.cast, Fin.val_natAdd, List.cons_append, List.nil_append]
      have htake : (t[0]'ht_pos :: t.drop 1).take (1 + k.1) =
          [t[0]'ht_pos] ++ (t.drop 1).take k.1 := by
        rw [Nat.add_comm 1 k.1, List.take_succ_cons, List.cons_append, List.nil_append]
      have hlen_lt : 1 + k.1 < (t[0]'ht_pos :: t.drop 1).length := by
        rw [List.length_cons]; omega
      have hget_k : (t[0]'ht_pos :: t.drop 1)[1 + k.1]'hlen_lt = (t.drop 1)[k.1] := by
        simp [Nat.add_comm 1 k.1]
      rw [htake, List.append_assoc]
      refine congrArg (fun x ↦ stepRatio Y (γ ++ t[0]'ht_pos :: List.take k.1 (t.drop 1)) x θ)
        hget_k
  rw [hprod, hget]; ring

private lemma subStopRelWeight_lcp_integral_le (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] {n : ℕ} {w γ σ τ : List (Fin m)}
    (hw : w ∈ wordsOfLength m n) (hγ : γ ∈ P.ancestorSet n w)
    (hst : (σ, τ) ∈ P.lcpPairs n w γ) :
    ∫ θ, subStopRelWeight P μ Y n σ θ * subStopRelWeight P μ Y n τ θ ∂μ ≤
      crossRatioConst μ Y * (∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ) *
        ((∏ k : Fin (σ.drop γ.length).length, branchProb P μ Y (σ.drop γ.length)[k.1]) *
         (∏ k : Fin (τ.drop γ.length).length, branchProb P μ Y (τ.drop γ.length)[k.1])) := by
  have hlen_w : w.length = n := mem_wordsOfLength.mp hw
  have hw_pre_γ : w <+: γ := P.isPrefix_of_mem_ancestorSet hw hγ
  have hσ_take : σ.take n = w :=
    ((P.mem_subStoppingSet_iff_take_eq hw).mp (P.mem_lcpPairs_iff.mp hst).1).2
  have hτ_take : τ.take n = w :=
    ((P.mem_subStoppingSet_iff_take_eq hw).mp (P.mem_lcpPairs_iff.mp hst).2.1).2
  have hγσ : γ <+: σ := (P.mem_subStoppingSet_iff.mp
    (P.fst_mem_subStoppingSet_of_mem_lcpPairs hst)).2
  have hγτ : γ <+: τ := (P.mem_subStoppingSet_iff.mp
    (P.snd_mem_subStoppingSet_of_mem_lcpPairs hst)).2
  have hlt_σ : γ.length < σ.length := P.length_lt_fst_of_mem_lcpPairs hst
  have hlt_τ : γ.length < τ.length := P.length_lt_snd_of_mem_lcpPairs hst
  have hne_step : σ[γ.length]'hlt_σ ≠ τ[γ.length]'hlt_τ :=
    P.getElem_fst_ne_getElem_snd_of_mem_lcpPairs hst
  let i₁ : Fin m := σ[γ.length]'hlt_σ
  let i₂ : Fin m := τ[γ.length]'hlt_τ
  let Rγ : Θ → ℝ := fun θ ↦ relWordWeight P μ Y w (γ.drop n) θ ^ 2
  let A : Θ → ℝ := fun θ ↦
    (stepRatio Y γ i₁ θ * P.len i₁ ^ (boxDimExp P μ Y - 1)) *
      (stepRatio Y γ i₂ θ * P.len i₂ ^ (boxDimExp P μ Y - 1))
  let B₁ : Θ → ℝ := relWordWeight P μ Y (γ ++ [i₁]) (σ.drop (γ.length + 1))
  let B₂ : Θ → ℝ := relWordWeight P μ Y (γ ++ [i₂]) (τ.drop (γ.length + 1))
  have hsplit_prod : (fun θ ↦ subStopRelWeight P μ Y n σ θ * subStopRelWeight P μ Y n τ θ) =
      fun θ ↦ Rγ θ * A θ * B₁ θ * B₂ θ := by
    ext θ
    rw [subStopRelWeight_def, subStopRelWeight_def, hσ_take, hτ_take, ← hlen_w,
      relWordWeight_drop_split P μ Y hw_pre_γ hγσ θ,
      relWordWeight_split_first_letter P μ Y hγσ hlt_σ θ,
      relWordWeight_drop_split P μ Y hw_pre_γ hγτ θ,
      relWordWeight_split_first_letter P μ Y hγτ hlt_τ θ]
    simp only [hlen_w, Rγ, A, B₁, B₂, i₁, i₂]
    ring
  have hle_mΘ : ∀ z : List (Fin m), MeasurableSpace.comap (Y z) inferInstance ≤ mΘ :=
    fun z ↦ (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) z).comap_le
  have hind_i := IsStatSelfAffineProcess.iIndepFun (μ := μ) (Y := Y).iIndep
  let S₀ : Set (List (Fin m)) := {z | z.length < γ.length}
  let S₁ : Set (List (Fin m)) := {γ}
  let S₂ : Set (List (Fin m)) := {z | γ ++ [i₁] <+: z}
  let S₃ : Set (List (Fin m)) := {z | γ ++ [i₂] <+: z}
  have hmeas_Rγ : Measurable[⨆ z ∈ S₀, MeasurableSpace.comap (Y z) inferInstance] Rγ := by
    refine (Measurable.mul_const (Finset.measurable_fun_prod _ fun k _ ↦ ?_) _).pow_const 2
    have hdrop_len : (γ.drop n).length = γ.length - n := List.length_drop
    have htake_len : ((γ.drop n).take k.1).length = k.1 := List.length_take_of_le k.2.le
    have hk_lt : k.1 < γ.length - n := hdrop_len ▸ k.2
    have hlen_lt : (w ++ (γ.drop n).take k.1).length < γ.length := by
      rw [List.length_append, htake_len, hlen_w]; omega
    exact (measurable_stepRatio_comap (γ.drop n)[k.1]).mono
      (le_iSup_of_le (w ++ (γ.drop n).take k.1) (le_iSup_of_le hlen_lt le_rfl)) le_rfl
  have hmeas_A : Measurable[⨆ z ∈ S₁, MeasurableSpace.comap (Y z) inferInstance] A :=
    (((measurable_stepRatio_comap i₁).mul_const _).mul
      ((measurable_stepRatio_comap i₂).mul_const _)).mono
      (le_iSup_of_le γ (le_iSup_of_le (Set.mem_singleton γ) le_rfl)) le_rfl
  have hmeas_B₁ : Measurable[⨆ z ∈ S₂, MeasurableSpace.comap (Y z) inferInstance] B₁ :=
    measurable_relWordWeight_iSup P μ Y (γ ++ [i₁]) (σ.drop (γ.length + 1))
  have hmeas_B₂ : Measurable[⨆ z ∈ S₃, MeasurableSpace.comap (Y z) inferInstance] B₂ :=
    measurable_relWordWeight_iSup P μ Y (γ ++ [i₂]) (τ.drop (γ.length + 1))
  have hd_012_3 : Disjoint (S₀ ∪ S₁ ∪ S₂) S₃ := by
    rw [Set.disjoint_left]
    intro z hz hz3
    have hlen3 : γ.length + 1 ≤ z.length := by simpa using hz3.length_le
    rcases hz with (hz0 | hz1) | hz2
    · exact not_lt_of_ge (Nat.le_trans (Nat.le_succ _) hlen3) hz0
    · rw [Set.mem_singleton_iff.mp hz1] at hlen3; omega
    · rcases hz2 with ⟨a, ha⟩; rcases hz3 with ⟨b, hb⟩
      have heq : (γ ++ [i₁]) ++ a = (γ ++ [i₂]) ++ b := ha.trans hb.symm
      have hget : ((γ ++ [i₁]) ++ a)[γ.length]? = ((γ ++ [i₂]) ++ b)[γ.length]? :=
        congrArg (fun l : List (Fin m) ↦ l[γ.length]?) heq
      rw [List.append_assoc, List.getElem?_append_right le_rfl,
        List.append_assoc, List.getElem?_append_right le_rfl] at hget
      simp only [Nat.sub_self, List.cons_append, List.nil_append, List.getElem?_cons_zero,
        Option.some.injEq] at hget
      exact hne_step hget
  have hd_01_2 : Disjoint (S₀ ∪ S₁) S₂ := by
    rw [Set.disjoint_left]
    intro z hz hz2
    have hlen2 : γ.length + 1 ≤ z.length := by simpa using hz2.length_le
    rcases hz with hz0 | hz1
    · exact not_lt_of_ge (Nat.le_trans (Nat.le_succ _) hlen2) hz0
    · rw [Set.mem_singleton_iff.mp hz1] at hlen2; omega
  have hd_0_1 : Disjoint S₀ S₁ := by
    rw [Set.disjoint_left]
    intro z (hz0 : z.length < γ.length) hz1
    rw [Set.mem_singleton_iff.mp hz1] at hz0; exact lt_irrefl _ hz0
  have hm_Rγ_B : AEStronglyMeasurable Rγ μ :=
    (hmeas_Rγ.mono (iSup₂_le fun z _ ↦ hle_mΘ z) le_rfl).aestronglyMeasurable
  have hm_A_B : AEStronglyMeasurable A μ :=
    (hmeas_A.mono (iSup₂_le fun z _ ↦ hle_mΘ z) le_rfl).aestronglyMeasurable
  have hm_B1_B : AEStronglyMeasurable B₁ μ :=
    (hmeas_B₁.mono (iSup₂_le fun z _ ↦ hle_mΘ z) le_rfl).aestronglyMeasurable
  have hm_B2_B : AEStronglyMeasurable B₂ μ :=
    (hmeas_B₂.mono (iSup₂_le fun z _ ↦ hle_mΘ z) le_rfl).aestronglyMeasurable
  have hind_012_3 : (fun θ ↦ Rγ θ * A θ * B₁ θ) ⟂ᵢ[μ] B₂ := by
    have hm_012 : Measurable[⨆ z ∈ S₀ ∪ S₁ ∪ S₂, MeasurableSpace.comap (Y z) inferInstance]
        (fun θ ↦ Rγ θ * A θ * B₁ θ) :=
      ((hmeas_Rγ.mono (iSup₂_le fun z hz ↦
        le_iSup_of_le z (le_iSup_of_le (Or.inl (Or.inl hz)) le_rfl)) le_rfl).mul
        (hmeas_A.mono (iSup₂_le fun z hz ↦
          le_iSup_of_le z (le_iSup_of_le (Or.inl (Or.inr hz)) le_rfl)) le_rfl)).mul
        (hmeas_B₁.mono (iSup₂_le fun z hz ↦
          le_iSup_of_le z (le_iSup_of_le (Or.inr hz) le_rfl)) le_rfl)
    exact indep_of_indep_of_le (indep_iSup_of_disjoint hle_mΘ hind_i hd_012_3)
      hm_012.comap_le hmeas_B₂.comap_le
  have hind_01_2 : (fun θ ↦ Rγ θ * A θ) ⟂ᵢ[μ] B₁ := by
    have hm_01 : Measurable[⨆ z ∈ S₀ ∪ S₁, MeasurableSpace.comap (Y z) inferInstance]
        (fun θ ↦ Rγ θ * A θ) :=
      (hmeas_Rγ.mono (iSup₂_le fun z hz ↦
        le_iSup_of_le z (le_iSup_of_le (Or.inl hz) le_rfl)) le_rfl).mul
        (hmeas_A.mono (iSup₂_le fun z hz ↦
          le_iSup_of_le z (le_iSup_of_le (Or.inr hz) le_rfl)) le_rfl)
    exact indep_of_indep_of_le (indep_iSup_of_disjoint hle_mΘ hind_i hd_01_2)
      hm_01.comap_le hmeas_B₁.comap_le
  have hind_0_1 : Rγ ⟂ᵢ[μ] A :=
    indep_of_indep_of_le (indep_iSup_of_disjoint hle_mΘ hind_i hd_0_1)
      hmeas_Rγ.comap_le hmeas_A.comap_le
  have hfactor :
      ∫ θ, subStopRelWeight P μ Y n σ θ * subStopRelWeight P μ Y n τ θ ∂μ =
        (∫ θ, Rγ θ ∂μ) * (∫ θ, A θ ∂μ) * (∫ θ, B₁ θ ∂μ) * (∫ θ, B₂ θ ∂μ) := by
    rw [hsplit_prod,
      hind_012_3.integral_fun_mul_eq_mul_integral ((hm_Rγ_B.mul hm_A_B).mul hm_B1_B) hm_B2_B,
      hind_01_2.integral_fun_mul_eq_mul_integral (hm_Rγ_B.mul hm_A_B) hm_B1_B,
      hind_0_1.integral_fun_mul_eq_mul_integral hm_Rγ_B hm_A_B]
  have hA_eq : ∫ θ, A θ ∂μ =
      (∫ θ, baseRatio Y i₁ θ * baseRatio Y i₂ θ ∂μ) *
        P.len i₁ ^ (boxDimExp P μ Y - 1) * P.len i₂ ^ (boxDimExp P μ Y - 1) := by
    let ψ : (Fin (m - 1) → ℝ) → ℝ := fun v ↦
      stepRatio (fun _ (x : Fin (m - 1) → ℝ) j ↦ x j) [] i₁ v *
        stepRatio (fun _ (x : Fin (m - 1) → ℝ) j ↦ x j) [] i₂ v
    have hψ : Measurable ψ :=
      (measurable_stepRatio [] i₁ measurable_id).mul (measurable_stepRatio [] i₂ measurable_id)
    have hid := (IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) γ).comp hψ
    have hL : ψ ∘ Y γ = fun θ ↦ stepRatio Y γ i₁ θ * stepRatio Y γ i₂ θ := by
      ext θ; simp only [Function.comp_apply, ψ, stepRatio_def, stepSignedRatio_def, extCoord_def]
    have hR : ψ ∘ Y [] = fun θ ↦ baseRatio Y i₁ θ * baseRatio Y i₂ θ := by
      ext θ
      simp only [Function.comp_apply, ψ, baseRatio_def, stepRatio_def, stepSignedRatio_def,
        extCoord_def]
    have hA_rew : A = fun θ ↦ (stepRatio Y γ i₁ θ * stepRatio Y γ i₂ θ) *
        (P.len i₁ ^ (boxDimExp P μ Y - 1) * P.len i₂ ^ (boxDimExp P μ Y - 1)) := by
      ext θ; dsimp only [A]; ring
    rw [hA_rew, integral_mul_const, ← hL]
    change (∫ θ, (ψ ∘ Y γ) θ ∂μ) * _ = _
    rw [hid.integral_eq, hR]; ring
  have hA_le : ∫ θ, A θ ∂μ ≤ crossRatioConst μ Y * (branchProb P μ Y i₁ * branchProb P μ Y i₂) := by
    rw [hA_eq]
    have hlen1 : 0 ≤ P.len i₁ ^ (boxDimExp P μ Y - 1) := Real.rpow_nonneg (P.len_nonneg _) _
    have hlen2 : 0 ≤ P.len i₂ ^ (boxDimExp P μ Y - 1) := Real.rpow_nonneg (P.len_nonneg _) _
    have hc := integral_baseRatio_mul_le_crossRatioConst (μ := μ) (Y := Y) i₁ i₂
    calc (∫ θ, baseRatio Y i₁ θ * baseRatio Y i₂ θ ∂μ) *
            P.len i₁ ^ (boxDimExp P μ Y - 1) * P.len i₂ ^ (boxDimExp P μ Y - 1)
        ≤ (crossRatioConst μ Y * ((∫ θ, baseRatio Y i₁ θ ∂μ) * (∫ θ, baseRatio Y i₂ θ ∂μ))) *
            P.len i₁ ^ (boxDimExp P μ Y - 1) * P.len i₂ ^ (boxDimExp P μ Y - 1) := by gcongr
      _ = crossRatioConst μ Y * (branchProb P μ Y i₁ * branchProb P μ Y i₂) := by
          simp only [branchProb_def]; ring
  have hB1_eq : ∫ θ, B₁ θ ∂μ =
      ∏ k : Fin (σ.drop (γ.length + 1)).length, branchProb P μ Y (σ.drop (γ.length + 1))[k.1] :=
    integral_relWordWeight_eq_prod_branchProb P _ _
  have hB2_eq : ∫ θ, B₂ θ ∂μ =
      ∏ k : Fin (τ.drop (γ.length + 1)).length, branchProb P μ Y (τ.drop (γ.length + 1))[k.1] :=
    integral_relWordWeight_eq_prod_branchProb P _ _
  have hprod_cons : ∀ {s : List (Fin m)} {i : Fin m} (h : γ.length < s.length),
      s[γ.length]'h = i →
      branchProb P μ Y i *
        (∏ k : Fin (s.drop (γ.length + 1)).length,
          branchProb P μ Y (s.drop (γ.length + 1))[k.1]) =
        ∏ k : Fin (s.drop γ.length).length, branchProb P μ Y (s.drop γ.length)[k.1] := by
    intro s i h hi
    have hdrop_cons : s.drop γ.length = i :: s.drop (γ.length + 1) := by
      rw [← hi]; exact List.drop_eq_getElem_cons h
    rw [prod_branchProb_eq_list_prod, prod_branchProb_eq_list_prod, hdrop_cons, List.map_cons,
      List.prod_cons]
  have hRγ_nonneg : 0 ≤ ∫ θ, Rγ θ ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hB1_nonneg : 0 ≤ ∫ θ, B₁ θ ∂μ := integral_nonneg fun _ ↦ relWordWeight_nonneg _ _ _ _ _ _
  have hB2_nonneg : 0 ≤ ∫ θ, B₂ θ ∂μ := integral_nonneg fun _ ↦ relWordWeight_nonneg _ _ _ _ _ _
  rw [hfactor]
  calc (∫ θ, Rγ θ ∂μ) * (∫ θ, A θ ∂μ) * (∫ θ, B₁ θ ∂μ) * (∫ θ, B₂ θ ∂μ)
      ≤ (∫ θ, Rγ θ ∂μ) * (crossRatioConst μ Y * (branchProb P μ Y i₁ * branchProb P μ Y i₂)) *
          (∫ θ, B₁ θ ∂μ) * (∫ θ, B₂ θ ∂μ) := by gcongr
    _ = crossRatioConst μ Y * (∫ θ, Rγ θ ∂μ) *
          ((branchProb P μ Y i₁ * (∫ θ, B₁ θ ∂μ)) *
           (branchProb P μ Y i₂ * (∫ θ, B₂ θ ∂μ))) := by ring
    _ = crossRatioConst μ Y * (∫ θ, Rγ θ ∂μ) *
          ((∏ k : Fin (σ.drop γ.length).length, branchProb P μ Y (σ.drop γ.length)[k.1]) *
           (∏ k : Fin (τ.drop γ.length).length, branchProb P μ Y (τ.drop γ.length)[k.1])) := by
        rw [hB1_eq, hB2_eq, hprod_cons hlt_σ rfl, hprod_cons hlt_τ rfl]

private lemma sum_subStoppingSet_branchProb_prod (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] {n : ℕ} {w γ : List (Fin m)} (hγ : γ ∈ P.ancestorSet n w) :
    ∑ σ ∈ P.subStoppingSet n γ,
      ∏ k : Fin (σ.drop γ.length).length, branchProb P μ Y (σ.drop γ.length)[k.1] = 1 := by
  rw [P.sum_subStoppingSet_eq_sum_suffixCut n γ]
  have hrew : ∀ v ∈ suffixCut (P.scaleStoppingSet n) γ,
      (∏ k : Fin ((γ ++ v).drop γ.length).length,
        branchProb P μ Y ((γ ++ v).drop γ.length)[k.1]) =
      ∏ k : Fin v.length, branchProb P μ Y v[k.1] := fun v _ ↦ by
    rw [prod_branchProb_eq_list_prod, prod_branchProb_eq_list_prod, List.drop_left]
  rw [Finset.sum_congr rfl hrew]
  exact sum_fin_prod_of_isStoppingCut P.pos (sum_branchProb P)
    (P.isStoppingCut_suffixCut_of_mem_ancestorSet hγ)

private lemma sum_ancestorSet_relWordWeight_sq_le (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] {n : ℕ} {w : List (Fin m)} (hw : w ∈ wordsOfLength m n) :
    ∑ γ ∈ P.ancestorSet n w, ∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ ≤
      1 / (1 - l2DecayFactor P μ Y) := by
  let α : ℝ := l2DecayFactor P μ Y
  have hα0 : 0 ≤ α := l2DecayFactor_nonneg P
  have hα1 : α < 1 := l2DecayFactor_lt_one (μ := μ) (Y := Y) P
  have hlen_w : w.length = n := mem_wordsOfLength.mp hw
  let N : ℕ := P.scaleMaxDepth n
  have hsub_anc : P.ancestorSet n w ⊆
      (Finset.Icc n (max n N)).biUnion fun j ↦
        (wordsOfLength m (j - n)).image fun u ↦ w ++ u := by
    intro γ hγ
    rcases P.mem_ancestorSet_iff.mp hγ with ⟨hn_le, _⟩
    have hlen_le : γ.length ≤ N := P.length_le_scaleMaxDepth_of_mem_ancestorSet hγ
    have hw_pre : w <+: γ := P.isPrefix_of_mem_ancestorSet hw hγ
    refine Finset.mem_biUnion.mpr ⟨γ.length,
      Finset.mem_Icc.mpr ⟨hn_le, hlen_le.trans (le_max_right n N)⟩,
      Finset.mem_image.mpr ⟨γ.drop n, ?_, ?_⟩⟩
    · rw [mem_wordsOfLength, List.length_drop]
    · rcases hw_pre with ⟨t, rfl⟩; simp [hlen_w]
  have hdisj :
      (Finset.Icc n (max n N) : Set ℕ).PairwiseDisjoint
        fun j ↦ (wordsOfLength m (j - n)).image fun u ↦ w ++ u := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint ((wordsOfLength m (j₁ - n)).image fun u ↦ w ++ u)
      ((wordsOfLength m (j₂ - n)).image fun u ↦ w ++ u)
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨u₂, hu₂, heq⟩
    rcases Finset.mem_Icc.mp hj₁ with ⟨hn1, _⟩
    rcases Finset.mem_Icc.mp hj₂ with ⟨hn2, _⟩
    have h1 : (w ++ u₁).length = j₁ := by
      rw [List.length_append, hlen_w, mem_wordsOfLength.mp hu₁]; omega
    have h2 : (w ++ u₂).length = j₂ := by
      rw [List.length_append, hlen_w, mem_wordsOfLength.mp hu₂]; omega
    exact hne (by rw [← h1, ← heq, h2])
  calc ∑ γ ∈ P.ancestorSet n w, ∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ
      ≤ ∑ γ ∈ (Finset.Icc n (max n N)).biUnion (fun j ↦
            (wordsOfLength m (j - n)).image fun u ↦ w ++ u),
          ∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_anc fun _ _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _
    _ = ∑ j ∈ Finset.Icc n (max n N),
          ∑ γ ∈ (wordsOfLength m (j - n)).image (fun u ↦ w ++ u),
            ∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ :=
        Finset.sum_biUnion hdisj
    _ = ∑ j ∈ Finset.Icc n (max n N),
          ∑ u ∈ wordsOfLength m (j - n), ∫ θ, wordWeight P μ Y u θ ^ 2 ∂μ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ List.append_cancel_left h)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← hlen_w, List.drop_left]
        exact (identDistrib_relWordWeight P w u).sq.integral_eq
    _ = ∑ j ∈ Finset.Icc n (max n N), α ^ (j - n) := by
        refine Finset.sum_congr rfl fun j _ ↦ integral_sum_wordWeight_sq P (j - n)
    _ = ∑ k ∈ Finset.range (max n N + 1 - n), α ^ k := by
        refine Finset.sum_bij (fun j _ ↦ j - n)
          (fun j hj ↦ Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hj with ⟨_, h2⟩; omega))
          (fun j₁ hj₁ j₂ hj₂ _ ↦ by
            rcases Finset.mem_Icc.mp hj₁ with ⟨h1, _⟩
            rcases Finset.mem_Icc.mp hj₂ with ⟨h2, _⟩; omega)
          (fun k hk ↦ ⟨n + k, Finset.mem_Icc.mpr ⟨Nat.le_add_right n k,
            by have := Finset.mem_range.mp hk; omega⟩, Nat.add_sub_cancel_left n k⟩)
          (fun _ _ ↦ rfl)
    _ ≤ (1 - α)⁻¹ := by
        rw [geom_sum_eq (ne_of_lt hα1)]
        have hsub : 0 < 1 - α := sub_pos.mpr hα1
        rw [← neg_div_neg_eq (α ^ _ - 1) (α - 1), neg_sub, neg_sub, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα0 _)) hsub.le
    _ = 1 / (1 - α) := (one_div _).symm

private lemma subStopSum_var_le (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] {n : ℕ} {w : List (Fin m)} (hw : w ∈ wordsOfLength m n) :
    ∫ θ, (∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ - 1) ^ 2 ∂μ ≤
      crossRatioConst μ Y / (1 - l2DecayFactor P μ Y) := by
  let α : ℝ := l2DecayFactor P μ Y
  let C' : ℝ := crossRatioConst μ Y
  have hC'_pos : 0 < C' := crossRatioConst_pos μ Y
  let S : Θ → ℝ := fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ
  have hS_int : Integrable S μ :=
    integrable_finsetSum _ fun γ _ ↦ integrable_subStopRelWeight P n γ
  have hS_int_sq : Integrable (fun θ ↦ (S θ - 1) ^ 2) μ := integrable_sum_subStopRelWeight_sq P n w
  have hS_mean : ∫ θ, S θ ∂μ = 1 := integral_sum_subStoppingSet_relWeight P hw
  have hS2_int : Integrable (fun θ ↦ S θ ^ 2) μ := by
    have heq : (fun θ ↦ S θ ^ 2) = fun θ ↦ (S θ - 1) ^ 2 + 2 * S θ - 1 := by ext θ; ring
    rw [heq]
    exact (hS_int_sq.add (hS_int.const_mul 2)).sub (integrable_const 1)
  have hvar_eq : ∫ θ, (S θ - 1) ^ 2 ∂μ = ∫ θ, S θ ^ 2 ∂μ - 1 := by
    have heq : (fun θ ↦ (S θ - 1) ^ 2) = fun θ ↦ (S θ ^ 2 - 2 * S θ) + 1 := by ext θ; ring
    have hsub_int : ∫ θ, (S θ ^ 2 - 2 * S θ) ∂μ = ∫ θ, S θ ^ 2 ∂μ - ∫ θ, 2 * S θ ∂μ :=
      integral_sub hS2_int (hS_int.const_mul 2)
    have hadd_int : ∫ θ, ((S θ ^ 2 - 2 * S θ) + 1) ∂μ =
        (∫ θ, (S θ ^ 2 - 2 * S θ) ∂μ) + ∫ _ : Θ, (1 : ℝ) ∂μ :=
      integral_add (hS2_int.sub (hS_int.const_mul 2)) (integrable_const 1)
    rw [heq, hadd_int, hsub_int, integral_const_mul, hS_mean, integral_const]
    simp [measureReal_def]; ring
  have hS2_expand : (fun θ ↦ S θ ^ 2) = fun θ ↦
      (∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ ^ 2) +
        ∑ st ∈ (P.subStoppingSet n w ×ˢ P.subStoppingSet n w).filter (fun st ↦ st.1 ≠ st.2),
          subStopRelWeight P μ Y n st.1 θ * subStopRelWeight P μ Y n st.2 θ := by
    ext θ
    have hsq2 : S θ ^ 2 =
        ∑ st ∈ P.subStoppingSet n w ×ˢ P.subStoppingSet n w,
          subStopRelWeight P μ Y n st.1 θ * subStopRelWeight P μ Y n st.2 θ := by
      rw [sq, Finset.sum_mul]
      have hmul : ∀ i ∈ P.subStoppingSet n w,
          subStopRelWeight P μ Y n i θ * S θ =
            ∑ j ∈ P.subStoppingSet n w,
              subStopRelWeight P μ Y n i θ * subStopRelWeight P μ Y n j θ := fun i _ ↦
        Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl hmul, ← Finset.sum_product']
    rw [hsq2, ← Finset.sum_filter_add_sum_filter_not
      (P.subStoppingSet n w ×ˢ P.subStoppingSet n w) (fun st ↦ st.1 = st.2)]
    congr 1
    have hdiag :
        ∑ st ∈ (P.subStoppingSet n w ×ˢ P.subStoppingSet n w).filter (fun st ↦ st.1 = st.2),
          subStopRelWeight P μ Y n st.1 θ * subStopRelWeight P μ Y n st.2 θ =
        ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ ^ 2 := by
      have hfilt : (P.subStoppingSet n w ×ˢ P.subStoppingSet n w).filter (fun st ↦ st.1 = st.2) =
          (P.subStoppingSet n w).image (fun γ ↦ (γ, γ)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro ⟨γ, hγ, h⟩; cases h; exact ⟨⟨hγ, hγ⟩, rfl⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).1)]
      exact Finset.sum_congr rfl fun γ _ ↦ (sq _).symm
    exact hdiag
  have hdiag_le :
      ∫ θ, (∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ ^ 2) ∂μ ≤ 1 := by
    have hint_diag : ∀ γ ∈ P.subStoppingSet n w,
        Integrable (fun θ ↦ subStopRelWeight P μ Y n γ θ ^ 2) μ := fun γ _ ↦ by
      simp_rw [sq]
      exact integrable_relWordWeight_mul_relWordWeight P (γ.take n) (γ.drop n)
        (γ.take n) (γ.drop n)
    rw [integral_finsetSum _ hint_diag]
    have hsum_eq :
        ∑ γ ∈ P.subStoppingSet n w, ∫ θ, subStopRelWeight P μ Y n γ θ ∂μ = ∫ θ, S θ ∂μ :=
      (integral_finsetSum (P.subStoppingSet n w) fun γ _ ↦
        integrable_subStopRelWeight P n γ).symm
    have hdiag_le_sum :
        ∑ γ ∈ P.subStoppingSet n w, ∫ θ, subStopRelWeight P μ Y n γ θ ^ 2 ∂μ ≤
          ∑ γ ∈ P.subStoppingSet n w, ∫ θ, subStopRelWeight P μ Y n γ θ ∂μ := by
      refine Finset.sum_le_sum fun γ hγ ↦ integral_mono (hint_diag γ hγ)
        (integrable_subStopRelWeight (μ := μ) (Y := Y) P n γ) fun θ ↦ ?_
      have h0 := subStopRelWeight_nonneg P μ Y n γ θ
      have h1 := subStopRelWeight_le_one (μ := μ) (Y := Y) P n γ θ
      nlinarith
    exact hdiag_le_sum.trans (hsum_eq.trans hS_mean).le
  have hoff_int : ∀ st ∈ (P.subStoppingSet n w ×ˢ P.subStoppingSet n w).filter
      (fun st ↦ st.1 ≠ st.2),
      Integrable (fun θ ↦
        subStopRelWeight P μ Y n st.1 θ * subStopRelWeight P μ Y n st.2 θ) μ :=
    fun st _ ↦ integrable_relWordWeight_mul_relWordWeight P (st.1.take n) (st.1.drop n)
      (st.2.take n) (st.2.drop n)
  have hint_diag_sum :
      Integrable (fun θ ↦ ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ ^ 2) μ :=
    integrable_finsetSum _ fun γ _ ↦ by
      simp_rw [sq]
      exact integrable_relWordWeight_mul_relWordWeight P (γ.take n) (γ.drop n)
        (γ.take n) (γ.drop n)
  have hvar_le_off :
      ∫ θ, (S θ - 1) ^ 2 ∂μ ≤
        ∑ γ ∈ P.ancestorSet n w, ∑ st ∈ P.lcpPairs n w γ,
          ∫ θ, subStopRelWeight P μ Y n st.1 θ * subStopRelWeight P μ Y n st.2 θ ∂μ := by
    rw [hvar_eq, hS2_expand, integral_add hint_diag_sum (integrable_finsetSum _ hoff_int),
      integral_finsetSum _ hoff_int, P.sum_offDiag_subStoppingSet_eq_sum_ancestorSet hw]
    linarith
  have hlcp_est : ∀ γ ∈ P.ancestorSet n w,
      ∑ st ∈ P.lcpPairs n w γ,
        ∫ θ, subStopRelWeight P μ Y n st.1 θ * subStopRelWeight P μ Y n st.2 θ ∂μ ≤
      C' * ∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ := by
    intro γ hγ
    calc ∑ st ∈ P.lcpPairs n w γ,
            ∫ θ, subStopRelWeight P μ Y n st.1 θ * subStopRelWeight P μ Y n st.2 θ ∂μ
        ≤ ∑ st ∈ P.lcpPairs n w γ,
            C' * (∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ) *
              ((∏ k : Fin (st.1.drop γ.length).length,
                branchProb P μ Y (st.1.drop γ.length)[k.1]) *
               (∏ k : Fin (st.2.drop γ.length).length,
                branchProb P μ Y (st.2.drop γ.length)[k.1])) :=
          Finset.sum_le_sum fun st hst ↦ subStopRelWeight_lcp_integral_le P hw hγ hst
      _ ≤ ∑ st ∈ P.subStoppingSet n γ ×ˢ P.subStoppingSet n γ,
            C' * (∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ) *
              ((∏ k : Fin (st.1.drop γ.length).length,
                branchProb P μ Y (st.1.drop γ.length)[k.1]) *
               (∏ k : Fin (st.2.drop γ.length).length,
                branchProb P μ Y (st.2.drop γ.length)[k.1])) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (P.lcpPairs_subset_product_subStoppingSet n w γ) fun st _ _ ↦ ?_
          refine mul_nonneg (mul_nonneg hC'_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)) ?_
          exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ branchProb_nonneg P _)
            (Finset.prod_nonneg fun _ _ ↦ branchProb_nonneg P _)
      _ = C' * (∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ) *
            ((∑ σ ∈ P.subStoppingSet n γ,
              ∏ k : Fin (σ.drop γ.length).length, branchProb P μ Y (σ.drop γ.length)[k.1]) *
             (∑ τ ∈ P.subStoppingSet n γ,
              ∏ k : Fin (τ.drop γ.length).length, branchProb P μ Y (τ.drop γ.length)[k.1])) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
      _ = C' * (∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ) := by
          rw [sum_subStoppingSet_branchProb_prod P hγ, mul_one, mul_one]
  calc ∫ θ, (S θ - 1) ^ 2 ∂μ
      ≤ ∑ γ ∈ P.ancestorSet n w, ∑ st ∈ P.lcpPairs n w γ,
          ∫ θ, subStopRelWeight P μ Y n st.1 θ * subStopRelWeight P μ Y n st.2 θ ∂μ :=
        hvar_le_off
    _ ≤ ∑ γ ∈ P.ancestorSet n w, C' * ∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ :=
        Finset.sum_le_sum fun γ hγ ↦ hlcp_est γ hγ
    _ = C' * ∑ γ ∈ P.ancestorSet n w, ∫ θ, relWordWeight P μ Y w (γ.drop n) θ ^ 2 ∂μ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C' * (1 / (1 - α)) :=
        mul_le_mul_of_nonneg_left (sum_ancestorSet_relWordWeight_sq_le P hw) hC'_pos.le
    _ = C' / (1 - α) := by ring

/-- Exponential $L^2$ approximation estimate (`estimation`):
there exists $C > 0$ such that $\mathbb{E}[(X_n - Y_n)^2] \le C \alpha^n$ for all $n$. -/
theorem exists_pos_integral_scaleSum_sub_condScaleSum_sq_le (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ∫ θ, (scaleSum P μ Y n θ - condScaleSum P μ Y n θ) ^ 2 ∂μ ≤
        C * l2DecayFactor P μ Y ^ n := by
  let α : ℝ := l2DecayFactor P μ Y
  have hα1 : α < 1 := l2DecayFactor_lt_one (μ := μ) (Y := Y) P
  let C : ℝ := crossRatioConst μ Y / (1 - α)
  have hC_pos : 0 < C := div_pos (crossRatioConst_pos μ Y) (sub_pos.mpr hα1)
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  let S : List (Fin m) → Θ → ℝ := fun w θ ↦
    ∑ γ ∈ P.subStoppingSet n w, subStopRelWeight P μ Y n γ θ
  have hS_int : ∀ w : List (Fin m), Integrable (S w) μ := fun w ↦
    integrable_finsetSum _ fun γ _ ↦ integrable_subStopRelWeight P n γ
  have hS_int_sq : ∀ w : List (Fin m), Integrable (fun θ ↦ (S w θ - 1) ^ 2) μ := fun w ↦
    integrable_sum_subStopRelWeight_sq P n w
  have hS_meas : ∀ w ∈ wordsOfLength m n,
      Measurable[⨆ z ∈ {z : List (Fin m) | w <+: z},
        MeasurableSpace.comap (Y z) inferInstance] (S w) := fun w hw ↦
    measurable_sum_subStopRelWeight_iSup P μ Y n hw
  have hS_mean : ∀ w ∈ wordsOfLength m n, ∫ θ, S w θ ∂μ = 1 := fun w hw ↦
    integral_sum_subStoppingSet_relWeight P hw
  have hdiff_eq : (fun θ ↦ (scaleSum P μ Y n θ - condScaleSum P μ Y n θ) ^ 2) =ᵐ[μ]
      fun θ ↦ ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
        (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * ((S u θ - 1) * (S v θ - 1)) := by
    filter_upwards [condScaleSum_ae_eq_levelSum (μ := μ) (Y := Y) P n] with θ hθ
    have hsub : scaleSum P μ Y n θ - condScaleSum P μ Y n θ =
        ∑ w ∈ wordsOfLength m n, wordWeight P μ Y w θ * (S w θ - 1) := by
      rw [hθ, scaleSum_eq_sum_wordsOfLength, levelSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_; dsimp only [S]; ring
    rw [hsub, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hint_uv : ∀ u ∈ wordsOfLength m n, ∀ v ∈ wordsOfLength m n,
      Integrable (fun θ ↦
        (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * ((S u θ - 1) * (S v θ - 1))) μ := by
    intro u _ v _
    have hm_u : Measurable (wordWeight P μ Y u) :=
      (measurable_wordHeight u (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).mul_const _
    have hm_v : Measurable (wordWeight P μ Y v) :=
      (measurable_wordHeight v (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))).mul_const _
    have hm_S : ∀ w, Measurable (fun θ ↦ S w θ - 1) := fun w ↦
      (Finset.measurable_fun_sum _ fun γ _ ↦
        (Finset.measurable_fun_prod _ fun _ _ ↦ measurable_stepRatio _ _
          (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) _)).mul_const _).sub_const 1
    let M : ℝ := ((P.subStoppingSet n u).card + 1 : ℝ) * ((P.subStoppingSet n v).card + 1 : ℝ)
    refine Integrable.of_bound (((hm_u.mul hm_v).mul ((hm_S u).mul (hm_S v))).aestronglyMeasurable)
      M (ae_of_all μ fun θ ↦ ?_)
    have h1 : |wordWeight P μ Y u θ * wordWeight P μ Y v θ| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (wordWeight_nonneg _ _ _ _ _) (wordWeight_nonneg _ _ _ _ _))]
      exact (mul_le_mul (wordWeight_le_one P u θ) (wordWeight_le_one P v θ)
        (wordWeight_nonneg _ _ _ _ _) zero_le_one).trans_eq (one_mul 1)
    have hSu : |S u θ - 1| ≤ ((P.subStoppingSet n u).card : ℝ) + 1 := by
      have h0 : 0 ≤ S u θ := Finset.sum_nonneg fun γ _ ↦ subStopRelWeight_nonneg _ _ _ _ _ _
      have hcard : S u θ ≤ ((P.subStoppingSet n u).card : ℝ) :=
        (Finset.sum_le_sum fun γ _ ↦ subStopRelWeight_le_one P n γ θ).trans_eq (by simp)
      rw [abs_le]; constructor <;> linarith
    have hSv : |S v θ - 1| ≤ ((P.subStoppingSet n v).card : ℝ) + 1 := by
      have h0 : 0 ≤ S v θ := Finset.sum_nonneg fun γ _ ↦ subStopRelWeight_nonneg _ _ _ _ _ _
      have hcard : S v θ ≤ ((P.subStoppingSet n v).card : ℝ) :=
        (Finset.sum_le_sum fun γ _ ↦ subStopRelWeight_le_one P n γ θ).trans_eq (by simp)
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul h1 (by rw [abs_mul]; exact mul_le_mul hSu hSv (abs_nonneg _) (by positivity))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hterm_eq : ∀ u ∈ wordsOfLength m n, ∀ v ∈ wordsOfLength m n,
      ∫ θ, (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * ((S u θ - 1) * (S v θ - 1)) ∂μ =
        if u = v then (∫ θ, wordWeight P μ Y u θ ^ 2 ∂μ) * ∫ θ, (S u θ - 1) ^ 2 ∂μ
        else 0 := by
    intro u hu v hv
    have hlen_u : u.length = n := mem_wordsOfLength.mp hu
    have hlen_v : v.length = n := mem_wordsOfLength.mp hv
    have hm_uv : Measurable[levelFiltration Y n]
        (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y v θ) :=
      ((stronglyMeasurable_wordWeight_levelFiltration P μ
        (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) hlen_u.le).measurable).mul
        ((stronglyMeasurable_wordWeight_levelFiltration P μ
          (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y)) hlen_v.le).measurable)
    have hle_mΘ : ∀ z : List (Fin m), MeasurableSpace.comap (Y z) inferInstance ≤ mΘ :=
      fun z ↦ (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) z).comap_le
    have hind_i := IsStatSelfAffineProcess.iIndepFun (μ := μ) (Y := Y).iIndep
    split_ifs with huv
    · subst huv
      have hm_S2 : Measurable[⨆ z ∈ {z : List (Fin m) | u <+: z},
          MeasurableSpace.comap (Y z) inferInstance] (fun θ ↦ (S u θ - 1) ^ 2) :=
        ((hS_meas u hu).sub_const 1).pow_const 2
      have hind_sig := indep_iSup_comap_levelFiltration (μ := μ) (Y := Y)
        (S := {z : List (Fin m) | u <+: z}) (n := n) fun z hz ↦ by
        simpa [hlen_u] using hz.length_le
      have hind : (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y u θ) ⟂ᵢ[μ]
          (fun θ ↦ (S u θ - 1) ^ 2) :=
        (indep_of_indep_of_le hind_sig hm_S2.comap_le hm_uv.comap_le).symm
      have hm_uu : AEStronglyMeasurable (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y u θ) μ :=
        (hm_uv.mono ((levelFiltration Y).le n) le_rfl).aestronglyMeasurable
      have hm_s2 : AEStronglyMeasurable (fun θ ↦ (S u θ - 1) ^ 2) μ :=
        (hS_int_sq u).aestronglyMeasurable
      have hsq1 : (fun θ ↦ (wordWeight P μ Y u θ * wordWeight P μ Y u θ) *
            ((S u θ - 1) * (S u θ - 1))) =
          (fun θ ↦ (wordWeight P μ Y u θ * wordWeight P μ Y u θ) * (S u θ - 1) ^ 2) := by
        ext θ; ring
      rw [hsq1, hind.integral_fun_mul_eq_mul_integral hm_uu hm_s2]
      simp_rw [← sq]
    · have hdisj_pref : Disjoint {z : List (Fin m) | u <+: z} {z : List (Fin m) | v <+: z} := by
        rw [Set.disjoint_left]
        intro z ⟨a, ha⟩ ⟨b, hb⟩
        have hlen_a : (u ++ a).take n = u := by
          rw [List.take_append_of_le_length hlen_u.ge, ← hlen_u, List.take_length]
        have hlen_b : (v ++ b).take n = v := by
          rw [List.take_append_of_le_length hlen_v.ge, ← hlen_v, List.take_length]
        have heq : u ++ a = v ++ b := ha.trans hb.symm
        rw [heq, hlen_b] at hlen_a
        exact huv hlen_a.symm
      have hdisj_n : Disjoint ({z : List (Fin m) | u <+: z} ∪ {z : List (Fin m) | v <+: z})
          {z : List (Fin m) | z.length < n} := by
        rw [Set.disjoint_left]
        intro z hz (hlt : z.length < n)
        rcases hz with hz | hz
        · exact not_lt_of_ge (by simpa [hlen_u] using hz.length_le) hlt
        · exact not_lt_of_ge (by simpa [hlen_v] using hz.length_le) hlt
      have hind_fn : (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y v θ) ⟂ᵢ[μ]
          (fun θ ↦ (S u θ - 1) * (S v θ - 1)) := by
        have hind_sig : Indep (levelFiltration Y n)
            (⨆ z ∈ ({z : List (Fin m) | u <+: z} ∪ {z : List (Fin m) | v <+: z}),
              MeasurableSpace.comap (Y z) inferInstance) μ := by
          refine (indep_of_indep_of_le_right (indep_iSup_of_disjoint hle_mΘ hind_i hdisj_n) ?_).symm
          refine le_trans inf_le_right (iSup_le fun ⟨z, hz⟩ ↦ ?_)
          exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)
        have hm_Suv : Measurable[⨆ z ∈ ({z : List (Fin m) | u <+: z} ∪
            {z : List (Fin m) | v <+: z}), MeasurableSpace.comap (Y z) inferInstance]
            (fun θ ↦ (S u θ - 1) * (S v θ - 1)) :=
          (((hS_meas u hu).sub_const 1).mono
            (iSup₂_le fun z hz ↦ le_iSup_of_le z (le_iSup_of_le (Or.inl hz) le_rfl)) le_rfl).mul
            (((hS_meas v hv).sub_const 1).mono
              (iSup₂_le fun z hz ↦ le_iSup_of_le z (le_iSup_of_le (Or.inr hz) le_rfl)) le_rfl)
        exact indep_of_indep_of_le hind_sig hm_uv.comap_le hm_Suv.comap_le
      have hind_S : (fun θ ↦ S u θ - 1) ⟂ᵢ[μ] (fun θ ↦ S v θ - 1) :=
        indep_of_indep_of_le (indep_iSup_of_disjoint hle_mΘ hind_i hdisj_pref)
          ((hS_meas u hu).sub_const 1).comap_le ((hS_meas v hv).sub_const 1).comap_le
      have hm_uu : AEStronglyMeasurable
          (fun θ ↦ wordWeight P μ Y u θ * wordWeight P μ Y v θ) μ :=
        (hm_uv.mono ((levelFiltration Y).le n) le_rfl).aestronglyMeasurable
      have hm_Su : AEStronglyMeasurable (fun θ ↦ S u θ - 1) μ :=
        ((hS_int u).sub (integrable_const 1)).aestronglyMeasurable
      have hm_Sv : AEStronglyMeasurable (fun θ ↦ S v θ - 1) μ :=
        ((hS_int v).sub (integrable_const 1)).aestronglyMeasurable
      have hint_Su : ∫ θ, (S u θ - 1) ∂μ = 0 := by
        rw [integral_sub (hS_int u) (integrable_const 1), hS_mean u hu, integral_const]; simp
      rw [hind_fn.integral_fun_mul_eq_mul_integral hm_uu (hm_Su.mul hm_Sv),
        hind_S.integral_fun_mul_eq_mul_integral hm_Su hm_Sv, hint_Su, zero_mul, mul_zero]
  rw [integral_congr_ae hdiff_eq,
    integral_finsetSum _ fun u hu ↦ integrable_finsetSum _ fun v hv ↦ hint_uv u hu v hv]
  have hinner_eq :
      ∑ u ∈ wordsOfLength m n, ∫ θ, (∑ v ∈ wordsOfLength m n,
        (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * ((S u θ - 1) * (S v θ - 1))) ∂μ =
      ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
        ∫ θ, (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * ((S u θ - 1) * (S v θ - 1)) ∂μ :=
    Finset.sum_congr rfl fun u hu ↦ integral_finsetSum _ fun v hv ↦ hint_uv u hu v hv
  rw [hinner_eq]
  calc ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
          ∫ θ, (wordWeight P μ Y u θ * wordWeight P μ Y v θ) * ((S u θ - 1) * (S v θ - 1)) ∂μ
      = ∑ u ∈ wordsOfLength m n, ∑ v ∈ wordsOfLength m n,
          (if u = v then (∫ θ, wordWeight P μ Y u θ ^ 2 ∂μ) * ∫ θ, (S u θ - 1) ^ 2 ∂μ else 0) :=
        Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hterm_eq u hu v hv
    _ = ∑ u ∈ wordsOfLength m n,
          (∫ θ, wordWeight P μ Y u θ ^ 2 ∂μ) * ∫ θ, (S u θ - 1) ^ 2 ∂μ :=
        Finset.sum_congr rfl fun u hu ↦ by simp [hu]
    _ ≤ ∑ u ∈ wordsOfLength m n, (∫ θ, wordWeight P μ Y u θ ^ 2 ∂μ) * C :=
        Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (subStopSum_var_le P hu)
          (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = C * α ^ n := by rw [← Finset.sum_mul, integral_sum_wordWeight_sq P n, mul_comm]

/-- Level-sum version of the exponential $L^2$ approximation estimate:
there exists $C > 0$ such that
$\mathbb{E}[(X_n - \sum_{w \in \mathcal{I}_n} t_w)^2] \le C \alpha^n$ for all $n$. -/
theorem exists_pos_integral_scaleSum_sub_levelSum_sq_le (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ∫ θ, (scaleSum P μ Y n θ - levelSum P μ Y n θ) ^ 2 ∂μ ≤
        C * l2DecayFactor P μ Y ^ n := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_integral_scaleSum_sub_condScaleSum_sq_le (μ := μ) (Y := Y) P
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hsq : (fun θ ↦ (scaleSum P μ Y n θ - levelSum P μ Y n θ) ^ 2) =ᵐ[μ]
      (fun θ ↦ (scaleSum P μ Y n θ - condScaleSum P μ Y n θ) ^ 2) := by
    filter_upwards [condScaleSum_ae_eq_levelSum (μ := μ) (Y := Y) P n] with θ hθ
    rw [hθ]
  rw [integral_congr_ae hsq]
  exact hbound n

end ScaleApproximation

end Papers.arxiv_2208_00035
