module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su-Chan Park, Joachim Krug, Léo Touzo,
   Peter Mörters, "Branching with selection and mutation I: Mutant fitness of Fr\'echet type",
   arXiv:2212.02631, https://arxiv.org/abs/2212.02631, DOI:
   https://doi.org/10.1007/s10955-023-03125-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02631.UpperBoundCore

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Upper Bound for `MMM` and `FMM` (`Th:mainup`, `Eq:tbd`, and `Eq:main2`)

Formalizes the asymptotic-probability upper envelope `Th:mainup` (`thMainup_tagged`,
`thMainup_mmm`), the `MMM` double-logarithmic upper bound `Eq:tbd` (`eqTbd_tagged`, `eqTbd_mmm`,
`eqTbd_tagged_limsup`, `eqTbd_mmm_limsup`), and the unconditional almost-sure upper-bound theorems
`Eq:main2` for both `MMM` (`eqMain2_mmm`, `eqMain2_mmm_limsup`) and `FMM` (`eqMain2_fmm`,
`eqMain2_fmm_limsup`) from `arXiv:2212.02631` (`fre_arxiv.tex`) under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2212_02631

open TauCeti.Probability (markovChainLaw)

/-! ### 1. Bad-Event Decomposition and `Th:mainup` -/

section MainUpperTheorem

private def errUp (α ε : ℝ) (β : unitInterval) (f : ℝ) : ℝ :=
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  (T : ℝ) * f ^ (-(ε / α)) +
    2 / ((1 - (β : ℝ)) ^ 2 * f) +
    2 * (nHat : ℝ) * (2 * T + nHat : ℝ) * f ^ (-(ε / 4)) +
    2 * (2 * T + nHat : ℝ) * f ^ (-(ε / 2)) +
    2 * f ^ (-(ε / α)) +
    2 * (nHat : ℝ) * f ^ (-(ε / 8))

private lemma errUp_nonneg (α ε : ℝ) (β : unitInterval) {f : ℝ} (hf : 0 ≤ f) :
    0 ≤ errUp α ε β f := by
  dsimp only [errUp]
  have h1β : 0 ≤ (1 - (β : ℝ)) ^ 2 := sq_nonneg _
  positivity

private lemma errUp_eq_sum (α ε : ℝ) (β : unitInterval) (f : ℝ) :
    let α' := upAlpha' α ε
    let T := timeLag α'
    let nHat := upNHat α ε
    (T : ℝ) * f ^ (-(ε / α)) +
      (2 / ((1 - (β : ℝ)) ^ 2 * f) +
        2 * (nHat : ℝ) * (2 * T + nHat : ℝ) * f ^ (-(ε / 4)) +
        2 * (2 * T + nHat : ℝ) * f ^ (-(ε / 2))) +
      (2 * f ^ (-(ε / α)) + 2 * (nHat : ℝ) * f ^ (-(ε / 8))) = errUp α ε β f := by
  dsimp only [errUp]; ring

private lemma tendsto_errUp {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (β : unitInterval)
    (hβ₁ : (β : ℝ) < 1) : Tendsto (errUp α ε β) atTop (𝓝 0) := by
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  have h1 := (tendsto_rpow_neg_atTop (div_pos hε hα)).const_mul (T : ℝ)
  have h2 : Tendsto (fun f : ℝ ↦ 2 / ((1 - (β : ℝ)) ^ 2 * f)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (sq_pos_of_pos (sub_pos.mpr hβ₁)))
  have h3 := (tendsto_rpow_neg_atTop (by positivity : 0 < ε / 4)).const_mul
    (2 * (nHat : ℝ) * (2 * T + nHat : ℝ))
  have h4 := (tendsto_rpow_neg_atTop (by positivity : 0 < ε / 2)).const_mul
    (2 * (2 * T + nHat : ℝ))
  have h5 := (tendsto_rpow_neg_atTop (div_pos hε hα)).const_mul 2
  have h6 := (tendsto_rpow_neg_atTop (by positivity : 0 < ε / 8)).const_mul (2 * (nHat : ℝ))
  change Tendsto (fun f : ℝ ↦ (T : ℝ) * f ^ (-(ε / α)) +
    2 / ((1 - (β : ℝ)) ^ 2 * f) +
    2 * (nHat : ℝ) * (2 * T + nHat : ℝ) * f ^ (-(ε / 4)) +
    2 * (2 * T + nHat : ℝ) * f ^ (-(ε / 2)) +
    2 * f ^ (-(ε / α)) +
    2 * (nHat : ℝ) * f ^ (-(ε / 8))) atTop (𝓝 0)
  simpa only [mul_zero, add_zero] using ((((h1.add h2).add h3).add h4).add h5).add h6

private lemma kappa_lower_at_lag {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (n m₀ : ℕ) :
    1 + nu (upAlpha' α ε) * (m₀ : ℝ) ≤
      upKappa (upAlpha' α ε) (upDelta α ε) n (timeLag (upAlpha' α ε) + m₀) := by
  have hα' := upAlpha'_pos hα hε
  have hsub : ((timeLag (upAlpha' α ε) + m₀ : ℕ) : ℝ) - (timeLag (upAlpha' α ε) : ℝ) =
      (m₀ : ℝ) := by
    push_cast; ring
  refine (by linarith [Real.add_one_le_exp (nu (upAlpha' α ε) * (m₀ : ℝ))] :
    1 + nu (upAlpha' α ε) * (m₀ : ℝ) ≤ Real.exp (nu (upAlpha' α ε) * (m₀ : ℝ))).trans ?_
  have hle := exp_nu_sub_le_upKappa hα' (upDelta_pos α ε).le n (timeLag (upAlpha' α ε) + m₀)
  rwa [hsub] at hle

private lemma rpow_neg_mul_kappa_le {α ε f c : ℝ} (hα : 0 < α) (hε : 0 < ε) (hf : 1 ≤ f)
    (hc : 0 ≤ c) (k m₀ : ℕ) :
    f ^ (-c * upKappa (upAlpha' α ε) (upDelta α ε) k (timeLag (upAlpha' α ε) + m₀)) ≤
      f ^ (-c) * (f ^ (-(c * nu (upAlpha' α ε)))) ^ m₀ := by
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  rw [← Real.rpow_natCast (f ^ (-(c * nu (upAlpha' α ε)))) m₀, ← Real.rpow_mul hf0.le,
    ← Real.rpow_add hf0]
  refine Real.rpow_le_rpow_of_exponent_le hf ?_
  have hmul := mul_le_mul_of_nonpos_left (kappa_lower_at_lag hα hε k m₀) (neg_nonpos.mpr hc)
  linarith

private def upGoodAll (α ε : ℝ) (β : unitInterval) (f : ℝ) : Set (ℕ → TaggedMmmState) :=
  {ω | ∀ k : ℕ, ω k ∈ GoodState α ε β f k}

private def upBadZero (α ε : ℝ) (β : unitInterval) (f : ℝ) : Set (ℕ → TaggedMmmState) :=
  {ω | ω 0 ∉ GoodState α ε β f 0}

private def upBadValid (α ε f : ℝ) (k : ℕ) : Set (ℕ → TaggedMmmState) :=
  Preorder.frestrictLe k ⁻¹' {p | p ⟨k, Finset.mem_Iic.2 le_rfl⟩ ∈ ValidTaggedSet α ε f k} ∩
    shiftPath k ⁻¹' {η | η 1 ∉ ValidTaggedSet α ε f (k + 1)}

private def upBadInit (α ε : ℝ) (β : unitInterval) (f : ℝ) (r : ℕ) :
    Set (ℕ → TaggedMmmState) :=
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  {ω | ∃ j ≥ 1, upGamma α α' Δ f nHat r ^ (T - r - 1) * f ^ (ε * upChi α' r / α) *
    ((1 - (β : ℝ)) * upGamma α α' Δ f nHat r * f ^ (ε * upChi α' r / α)) ^ j <
    (classCount r 0 (ω j) : ℝ)}

private def upBBirth (α ε f : ℝ) (m₀ n : ℕ) : Set (ℕ → TaggedMmmState) :=
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  if n = 0 then
    {η | (theta T nHat (T + m₀) : ℝ) * f ^ upChi α' (T + m₀) <
      (classCount 0 (m₀ + 1) (η 1) : ℝ)}
  else if n ≤ nHat then
    {η | upBirthK α ε f n (T + m₀) < (classCount n (m₀ + 1) (η 1) : ℝ)}
  else
    {η | classCount (nHat + 1) (m₀ + 1) (η 1) ≠ 0}

private def upBadBirth (α ε : ℝ) (β : unitInterval) (f : ℝ) (m₀ n : ℕ) :
    Set (ℕ → TaggedMmmState) :=
  Preorder.frestrictLe m₀ ⁻¹' {p | p ⟨m₀, Finset.mem_Iic.2 le_rfl⟩ ∈ GoodState α ε β f m₀} ∩
    shiftPath m₀ ⁻¹' upBBirth α ε f m₀ n

private def upBTail (α ε : ℝ) (β : unitInterval) (f : ℝ) (m₀ n : ℕ) :
    Set (ℕ → TaggedMmmState) :=
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  if n = 0 then
    {η | ∃ j ≥ 1,
      (theta T nHat (T + m₀) : ℝ) * f ^ upChi α' (T + m₀) *
        f ^ (ε * upKappa α' Δ 0 (T + m₀) / α) *
        ((1 - (β : ℝ)) * upThreshold α α' ε Δ f 0 (T + m₀) *
          f ^ (ε * upKappa α' Δ 0 (T + m₀) / α)) ^ j <
        (classCount 0 (m₀ + 1) (η j) : ℝ)}
  else if n ≤ nHat then
    {η | ∃ j ≥ 1,
      upBirthK α ε f n (T + m₀) * f ^ (ε * upKappa α' Δ (n - 1) (T + m₀) / 8) *
        ((1 - (β : ℝ)) * upThreshold α α' ε Δ f n (T + m₀) *
          f ^ (ε * upKappa α' Δ n (T + m₀) / α)) ^ j <
        (classCount n (m₀ + 1) (η j) : ℝ)}
  else
    {η | ∃ j ≥ 1, classCount (nHat + 1) (m₀ + 1) (η j) ≠ 0}

private def upBadTail (α ε : ℝ) (β : unitInterval) (f : ℝ) (m₀ n : ℕ) :
    Set (ℕ → TaggedMmmState) :=
  Preorder.frestrictLe (m₀ + 1) ⁻¹'
      {p | p ⟨m₀ + 1, Finset.mem_Iic.2 le_rfl⟩ ∈ GoodState α ε β f (m₀ + 1)} ∩
    shiftPath (m₀ + 1) ⁻¹' upBTail α ε β f m₀ n

private lemma upBBirth_zero {α ε f : ℝ} {m₀ : ℕ} :
    upBBirth α ε f m₀ 0 =
      {η | (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) + m₀) : ℝ) *
          f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) + m₀) <
        (classCount 0 (m₀ + 1) (η 1) : ℝ)} := by
  dsimp only [upBBirth]; exact ite_eq_left rfl

private lemma upBBirth_mid {α ε f : ℝ} (m₀ n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ upNHat α ε) :
    upBBirth α ε f m₀ n =
      {η | upBirthK α ε f n (timeLag (upAlpha' α ε) + m₀) <
        (classCount n (m₀ + 1) (η 1) : ℝ)} := by
  dsimp only [upBBirth]; rw [ite_eq_right (Nat.ne_of_gt hn1), ite_eq_left hn2]

private lemma upBBirth_top {α ε f : ℝ} {m₀ : ℕ} :
    upBBirth α ε f m₀ (upNHat α ε + 1) =
      {η | classCount (upNHat α ε + 1) (m₀ + 1) (η 1) ≠ 0} := by
  dsimp only [upBBirth]
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]

private lemma upBTail_zero {α ε : ℝ} {β : unitInterval} {f : ℝ} {m₀ : ℕ} :
    upBTail α ε β f m₀ 0 =
      {η | ∃ j ≥ 1,
        (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) + m₀) : ℝ) *
          f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) + m₀) *
          f ^ (ε * upKappa (upAlpha' α ε) (upDelta α ε) 0
            (timeLag (upAlpha' α ε) + m₀) / α) *
          ((1 - (β : ℝ)) * upThreshold α (upAlpha' α ε) ε (upDelta α ε) f 0
              (timeLag (upAlpha' α ε) + m₀) *
            f ^ (ε * upKappa (upAlpha' α ε) (upDelta α ε) 0
              (timeLag (upAlpha' α ε) + m₀) / α)) ^ j <
          (classCount 0 (m₀ + 1) (η j) : ℝ)} := by
  dsimp only [upBTail]; exact ite_eq_left rfl

private lemma upBTail_mid {α ε : ℝ} (β : unitInterval) {f : ℝ} (m₀ n : ℕ) (hn1 : 1 ≤ n)
    (hn2 : n ≤ upNHat α ε) :
    upBTail α ε β f m₀ n =
      {η | ∃ j ≥ 1,
        upBirthK α ε f n (timeLag (upAlpha' α ε) + m₀) *
          f ^ (ε * upKappa (upAlpha' α ε) (upDelta α ε) (n - 1)
            (timeLag (upAlpha' α ε) + m₀) / 8) *
          ((1 - (β : ℝ)) * upThreshold α (upAlpha' α ε) ε (upDelta α ε) f n
              (timeLag (upAlpha' α ε) + m₀) *
            f ^ (ε * upKappa (upAlpha' α ε) (upDelta α ε) n
              (timeLag (upAlpha' α ε) + m₀) / α)) ^ j <
          (classCount n (m₀ + 1) (η j) : ℝ)} := by
  dsimp only [upBTail]; rw [ite_eq_right (Nat.ne_of_gt hn1), ite_eq_left hn2]

private lemma upBTail_top {α ε : ℝ} {β : unitInterval} {f : ℝ} {m₀ : ℕ} :
    upBTail α ε β f m₀ (upNHat α ε + 1) =
      {η | ∃ j ≥ 1, classCount (upNHat α ε + 1) (m₀ + 1) (η j) ≠ 0} := by
  dsimp only [upBTail]
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]

private lemma sum_geom_half (c : ℝ) (hc : 0 ≤ c) :
    (∑' m₀ : ℕ, ENNReal.ofReal (c * (1 / 2) ^ m₀)) = ENNReal.ofReal (2 * c) := by
  have hs : Summable (fun m₀ : ℕ ↦ c * (1 / 2 : ℝ) ^ m₀) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left c
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m₀ ↦ by positivity) hs, tsum_mul_left,
    tsum_geometric_two, mul_comm c 2]

private lemma taggedMmmLaw_eval1 (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α ε f : ℝ) (k : ℕ) (s : TaggedMmmState) :
    (inhomMarkovChainLaw (Measure.dirac s)
        (fun j ↦ taggedMmmKernel β μ α ε f (k + j))).map (fun η ↦ η 1) =
      taggedMmmKernel β μ α ε f k s := by
  rw [inhomMarkovChainLaw_map_eval (Measure.dirac s) _ 1, inhomMarginal_succ,
    inhomMarginal_zero, Measure.dirac_bind (Kernel.measurable _)]
  simp

private lemma measurableSet_forall_classCount_le (n k : ℕ) (g : ℕ → ℝ) :
    MeasurableSet {η : ℕ → TaggedMmmState | ∀ j ≥ 1, (classCount n k (η j) : ℝ) ≤ g j} := by
  have heq : {η : ℕ → TaggedMmmState | ∀ j ≥ 1, (classCount n k (η j) : ℝ) ≤ g j} =
      ⋂ j : {j : ℕ // 1 ≤ j}, (fun η ↦ (classCount n k (η j.1) : ℝ)) ⁻¹' Set.Iic (g j.1) := by
    ext; simp
  exact heq ▸ MeasurableSet.iInter fun j ↦ (Measurable.of_discrete.comp
    ((measurable_classCount n k).comp (measurable_pi_apply j.1))) measurableSet_Iic

private lemma upBadZero_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (α ε : ℝ)
    (β : unitInterval) {f : ℝ} (hf0 : 0 ≤ f) :
    taggedMmmLaw β μ α ε f (upBadZero α ε β f) = 0 := by
  have hm0 : MeasurableSet (GoodState α ε β f 0)ᶜ := (measurableSet_goodState α ε β f 0).compl
  rw [show upBadZero α ε β f = (fun ω : ℕ → TaggedMmmState ↦ ω 0) ⁻¹' (GoodState α ε β f 0)ᶜ
      from rfl, ← Measure.map_apply (measurable_pi_apply 0) hm0, taggedMmmLaw_apply,
    inhomMarkovChainLaw_map_eval_zero, Measure.dirac_apply' _ hm0,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (goodState_tildeInit α ε β hf0))]

private lemma upBadValid_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (α ε : ℝ)
    (β : unitInterval) (f : ℝ) (k : ℕ) :
    taggedMmmLaw β μ α ε f (upBadValid α ε f k) = 0 := by
  have hA : MeasurableSet {p : Π _ : Finset.Iic k, TaggedMmmState |
      p ⟨k, Finset.mem_Iic.2 le_rfl⟩ ∈ ValidTaggedSet α ε f k} :=
    (measurableSet_validTaggedSet α ε f k).preimage (measurable_pi_apply _)
  have hB : MeasurableSet {η : ℕ → TaggedMmmState | η 1 ∉ ValidTaggedSet α ε f (k + 1)} :=
    (measurableSet_validTaggedSet α ε f (k + 1)).compl.preimage (measurable_pi_apply 1)
  have hr := inhomMarkovChainLaw_real_prefix_inter_shift_le_const
    (Measure.dirac (tildeInit α ε f)) (taggedMmmKernel β μ α ε f) k hA hB le_rfl fun p hp ↦ ?_
  · rw [← taggedMmmLaw_apply] at hr
    exact (measureReal_eq_zero_iff).mp (le_antisymm hr measureReal_nonneg)
  · let s := p ⟨k, Finset.mem_Iic.2 le_rfl⟩
    have hm_compl : MeasurableSet (ValidTaggedSet α ε f (k + 1))ᶜ :=
      (measurableSet_validTaggedSet α ε f (k + 1)).compl
    rw [Measure.real_def, show {η : ℕ → TaggedMmmState | η 1 ∉ ValidTaggedSet α ε f (k + 1)} =
          (fun η : ℕ → TaggedMmmState ↦ η 1) ⁻¹' (ValidTaggedSet α ε f (k + 1))ᶜ from rfl,
        ← Measure.map_apply (measurable_pi_apply 1) hm_compl,
        taggedMmmLaw_eval1, taggedMmmKernel_validTaggedSet_compl_eq_zero β μ α ε f k hp,
        ENNReal.toReal_zero]

private lemma upBadInit_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {ε : ℝ} (hε : 0 < ε) (β : unitInterval) (f : ℝ) (hf1 : 1 < f) (hf_ea : 2 ≤ f ^ (ε / α))
    (r : ℕ) :
    taggedMmmLaw β μ α ε f (upBadInit α ε β f r) ≤ ENNReal.ofReal (f ^ (-(ε / α))) := by
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  have hα' := upAlpha'_pos hα hε
  have hf0 : 0 < f := zero_lt_one.trans hf1
  let P := taggedMmmLaw β μ α ε f
  let b := upGamma α α' Δ f nHat r
  let K₀ := b ^ (T - r - 1)
  let B := f ^ (ε * upChi α' r / α)
  let K := K₀ * B
  have hb_nn : 0 ≤ b := upGamma_nonneg hf0.le _ _ _ _ _
  have hK₀_pos : 0 < K₀ := pow_pos
    (by dsimp [b]; rw [upGamma_apply]; exact Real.rpow_pos_of_pos hf0 _) _
  have h1chi : 1 ≤ upChi α' r := one_le_upChi hα' r
  have hB_ge : 2 ≤ B := hf_ea.trans (Real.rpow_le_rpow_of_exponent_le hf1.le
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hε.le h1chi) hα.le))
  have hB_gt1 : 1 < B := by linarith
  have hK_pos : 0 < K := mul_pos hK₀_pos (by linarith)
  have hbd := taggedMmm_nonmut_bound β μ α ε f r 0 (tildeInit α ε f)
    (invBound_zero_of_validTaggedSet (validTaggedSet_tildeInit α ε f)) hK₀_pos.le
    (classCount_tildeInit_le α ε hf0.le r) hB_gt1 hK_pos
  have hgood_meas := measurableSet_forall_classCount_le r 0
    (fun j ↦ K * ((1 - (β : ℝ)) * max b 0 * B) ^ j)
  have hcompl_eq : upBadInit α ε β f r = ({ω : ℕ → TaggedMmmState |
      ∀ j ≥ 1, (classCount r 0 (ω j) : ℝ) ≤ K * ((1 - (β : ℝ)) * max b 0 * B) ^ j})ᶜ := by
    ext ω; simp only [upBadInit, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
      exists_prop, max_eq_left hb_nn]; rfl
  have hreal : P.real (upBadInit α ε β f r) ≤ f ^ (-(ε / α)) := by
    rw [hcompl_eq, show P = inhomMarkovChainLaw (Measure.dirac (tildeInit α ε f))
        (fun j ↦ taggedMmmKernel β μ α ε f (0 + j)) from by simp [P, taggedMmmLaw_apply],
      probReal_compl_eq_one_sub hgood_meas]
    have hdiv_le : K₀ / (K * (B - 1)) ≤ B⁻¹ := by
      have h1 : 1 ≤ B - 1 := by linarith
      calc K₀ / (K * (B - 1)) = 1 / (B * (B - 1)) := by
            dsimp [K]; field_simp [hK₀_pos.ne']
        _ ≤ 1 / (B * 1) := by gcongr
        _ = B⁻¹ := by simp
    have hB_inv : B⁻¹ ≤ f ^ (-(ε / α)) := by
      rw [Real.rpow_neg hf0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hf0 _) (Real.rpow_le_rpow_of_exponent_le hf1.le
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right hε.le h1chi) hα.le))
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma upBadBirth_union_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    (β : unitInterval) (hβ₁ : (β : ℝ) < 1) {ε : ℝ} (hε : 0 < ε)
    {R₀ f : ℝ} (hR₀ : ∀ b : ℝ, R₀ ≤ b → μ.real (Set.Ioi b) ≤ b ^ (-α * (1 - ε / (2 * (1 + ε)))))
    (hf1 : 1 < f) (hf_e8 : 2 ≤ f ^ (ε / 8)) (hf_nu : 2 ≤ f ^ nu (upAlpha' α ε))
    (hf_enu8 : 2 ≤ f ^ (ε * nu (upAlpha' α ε) / 8))
    (hf_ena4 : 4 ≤ f ^ (ε * nu (upAlpha' α ε) / 4))
    (hf_enu2 : 4 ≤ f ^ (ε * nu (upAlpha' α ε) / 2))
    (hf_R0 : R₀ ≤ f ^ ((1 + ε) / α)) :
    (taggedMmmLaw β μ α ε f) (⋃ m₀ : ℕ, upBadBirth α ε β f m₀ 0 ∪
        (⋃ n ∈ Finset.Icc 1 (upNHat α ε), upBadBirth α ε β f m₀ n) ∪
        upBadBirth α ε β f m₀ (upNHat α ε + 1)) ≤
      ENNReal.ofReal (2 / ((1 - (β : ℝ)) ^ 2 * f) +
        2 * (upNHat α ε : ℝ) * (2 * timeLag (upAlpha' α ε) + upNHat α ε : ℝ) * f ^ (-(ε / 4)) +
        2 * (2 * timeLag (upAlpha' α ε) + upNHat α ε : ℝ) * f ^ (-(ε / 2))) := by
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  have hT := one_le_timeLag α'
  have hα' := upAlpha'_pos hα hε
  have hnu := nu_pos hα'
  have h1β : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ₁
  let ε₀ : ℝ := ε / (2 * (1 + ε))
  have hf0 : 0 < f := zero_lt_one.trans hf1
  let P := taggedMmmLaw β μ α ε f
  let BBirth := upBBirth α ε f
  let BadBirth := upBadBirth α ε β f
  have hBBirth_meas (m₀ n : ℕ) : MeasurableSet (BBirth m₀ n) := by
    dsimp only [BBirth, upBBirth]
    split_ifs
    · have hm : Measurable (fun η : ℕ → TaggedMmmState ↦ (classCount 0 (m₀ + 1) (η 1) : ℝ)) :=
        (Measurable.of_discrete (f := fun c : ℕ ↦ (c : ℝ))).comp
          ((measurable_classCount 0 (m₀ + 1)).comp (measurable_pi_apply 1))
      exact hm measurableSet_Ioi
    · have hm : Measurable (fun η : ℕ → TaggedMmmState ↦ (classCount n (m₀ + 1) (η 1) : ℝ)) :=
        (Measurable.of_discrete (f := fun c : ℕ ↦ (c : ℝ))).comp
          ((measurable_classCount n (m₀ + 1)).comp (measurable_pi_apply 1))
      exact hm measurableSet_Ioi
    · exact ((measurable_classCount (nHat + 1) (m₀ + 1)).comp (measurable_pi_apply 1))
        (measurableSet_singleton 0).compl
  have hBadBirth_zero_p (m₀ : ℕ) :
      P (BadBirth m₀ 0) ≤ ENNReal.ofReal ((1 / ((1 - (β : ℝ)) ^ 2 * f)) * (1 / 2) ^ m₀) := by
    have hA : MeasurableSet {p : Π _ : Finset.Iic m₀, TaggedMmmState |
        p ⟨m₀, Finset.mem_Iic.2 le_rfl⟩ ∈ GoodState α ε β f m₀} :=
      (measurableSet_goodState α ε β f m₀).preimage (measurable_pi_apply _)
    have hC0 : 0 ≤ (1 / ((1 - (β : ℝ)) ^ 2 * f)) * (1 / 2) ^ m₀ := by positivity
    have hreal := inhomMarkovChainLaw_real_prefix_inter_shift_le_const
      (Measure.dirac (tildeInit α ε f)) (taggedMmmKernel β μ α ε f) m₀ hA
      (hBBirth_meas m₀ 0) hC0 fun p hp ↦ ?_
    · rw [← taggedMmmLaw_apply] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hreal
    · let s := p ⟨m₀, Finset.mem_Iic.2 le_rfl⟩
      have hfit := totalFitness_le_of_goodState β hα hε hf1.le hf_e8 hf_enu8 m₀ hp
      let K := (theta T nHat (T + m₀) : ℝ) * f ^ upChi α' (T + m₀)
      have hth1 : (1 : ℝ) ≤ (theta T nHat (T + m₀) : ℝ) :=
        Nat.one_le_cast.mpr (theta_pos hT _)
      have hchi_ge : 1 + nu α' * (m₀ : ℝ) ≤ upChi α' (T + m₀) := by
        rw [upChi_apply]
        have h1 : 1 + nu α' * ((T + m₀ : ℕ) : ℝ) ≤ Real.exp (nu α' * ((T + m₀ : ℕ) : ℝ)) := by
          linarith [Real.add_one_le_exp (nu α' * ((T + m₀ : ℕ) : ℝ))]
        have h2 : nu α' * (m₀ : ℝ) ≤ nu α' * ((T + m₀ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by push_cast; linarith) hnu.le
        linarith
      have hK_ge : f * (2 : ℝ) ^ m₀ ≤ K := by
        have hpow_ge : (2 : ℝ) ^ m₀ ≤ (f ^ nu α') ^ m₀ := pow_le_pow_left₀ zero_le_two hf_nu m₀
        have hchi_rpow : f * (f ^ nu α') ^ m₀ ≤ f ^ upChi α' (T + m₀) := by
          rw [← Real.rpow_natCast (f ^ nu α') m₀, ← Real.rpow_mul hf0.le,
            show f * f ^ (nu α' * (m₀ : ℝ)) = f ^ (1 : ℝ) * f ^ (nu α' * (m₀ : ℝ)) from by
              rw [Real.rpow_one], ← Real.rpow_add hf0]
          exact Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith)
        exact (mul_le_mul_of_nonneg_left hpow_ge hf0.le).trans
          (hchi_rpow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hf0.le _) hth1))
      have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK_ge
      have hYK : (β : ℝ) * totalFitness (mmmUntag m₀ s) < K := by
        have h1 : (β : ℝ) * totalFitness (mmmUntag m₀ s) ≤ (β : ℝ) * K :=
          mul_le_mul_of_nonneg_left hfit (unitInterval.nonneg β)
        have h2 : (β : ℝ) * K < 1 * K := mul_lt_mul_of_pos_right hβ₁ hK_pos
        linarith
      have hcheb := taggedMmmKernel_real_classCount_gt_le_chebyshev β μ α ε f m₀ 0 s hYK
      have hpre : BBirth m₀ 0 = (fun η : ℕ → TaggedMmmState ↦ η 1) ⁻¹'
          {s' | K < (classCount 0 (m₀ + 1) s' : ℝ)} := by
        rw [show BBirth m₀ 0 = upBBirth α ε f m₀ 0 from rfl, upBBirth_zero]; rfl
      have hm_oi : MeasurableSet {s' : TaggedMmmState | K < (classCount 0 (m₀ + 1) s' : ℝ)} :=
        (Measurable.of_discrete (f := fun c : ℕ ↦ (c : ℝ))).comp
          (measurable_classCount 0 (m₀ + 1)) measurableSet_Ioi
      rw [hpre, ← map_measureReal_apply (measurable_pi_apply 1) hm_oi, taggedMmmLaw_eval1]
      refine hcheb.trans ?_
      have hY_le : (β : ℝ) * totalFitness (mmmUntag m₀ s) ≤ K :=
        (mul_le_of_le_one_left (totalFitness_nonneg _) β.2.2).trans hfit
      have hKmY : (1 - (β : ℝ)) * K ≤ K - (β : ℝ) * totalFitness (mmmUntag m₀ s) := by
        have : (β : ℝ) * totalFitness (mmmUntag m₀ s) ≤ (β : ℝ) * K :=
          mul_le_mul_of_nonneg_left hfit (unitInterval.nonneg β)
        linarith
      have hsq : ((1 - (β : ℝ)) * K) ^ 2 ≤ (K - (β : ℝ) * totalFitness (mmmUntag m₀ s)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h1β.le hK_pos.le) hKmY 2
      have hKne : K ≠ 0 := hK_pos.ne'
      have hbne : 1 - (β : ℝ) ≠ 0 := h1β.ne'
      calc (β : ℝ) * totalFitness (mmmUntag m₀ s) /
              (K - (β : ℝ) * totalFitness (mmmUntag m₀ s)) ^ 2
          ≤ K / ((1 - (β : ℝ)) * K) ^ 2 :=
            div_le_div₀ hK_pos.le hY_le (sq_pos_of_pos (mul_pos h1β hK_pos)) hsq
        _ = 1 / ((1 - (β : ℝ)) ^ 2 * K) := by
            field_simp [hKne, hbne]
        _ ≤ 1 / ((1 - (β : ℝ)) ^ 2 * (f * (2 : ℝ) ^ m₀)) := by
            gcongr
        _ = (1 / ((1 - (β : ℝ)) ^ 2 * f)) * (1 / 2) ^ m₀ := by
            rw [one_div_pow]; field_simp [hbne, hf0.ne']
  have hBadBirth_mid_p (m₀ n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ nHat) :
      P (BadBirth m₀ n) ≤ ENNReal.ofReal ((2 * T + nHat : ℝ) * f ^ (-(ε / 4)) * (1 / 2) ^ m₀) := by
    have hA : MeasurableSet {p : Π _ : Finset.Iic m₀, TaggedMmmState |
        p ⟨m₀, Finset.mem_Iic.2 le_rfl⟩ ∈ GoodState α ε β f m₀} :=
      (measurableSet_goodState α ε β f m₀).preimage (measurable_pi_apply _)
    have hC0 : 0 ≤ (2 * T + nHat : ℝ) * f ^ (-(ε / 4)) * (1 / 2) ^ m₀ := by positivity
    have hreal := inhomMarkovChainLaw_real_prefix_inter_shift_le_const
      (Measure.dirac (tildeInit α ε f)) (taggedMmmKernel β μ α ε f) m₀ hA
      (hBBirth_meas m₀ n) hC0 fun p hp ↦ ?_
    · rw [← taggedMmmLaw_apply] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hreal
    · let s := p ⟨m₀, Finset.mem_Iic.2 le_rfl⟩
      have hfit := totalFitness_le_of_goodState β hα hε hf1.le hf_e8 hf_enu8 m₀ hp
      let K := upBirthK α ε f n (T + m₀)
      have hK_pos : 0 < K := upBirthK_pos hf0 α ε n (T + m₀)
      have hpre : BBirth m₀ n = (fun η : ℕ → TaggedMmmState ↦ η 1) ⁻¹'
          {s' | K < (classCount n (m₀ + 1) s' : ℝ)} := by
        rw [show BBirth m₀ n = upBBirth α ε f m₀ n from rfl, upBBirth_mid _ _ hn1 hn2]; rfl
      have hm_oi : MeasurableSet {s' : TaggedMmmState | K < (classCount n (m₀ + 1) s' : ℝ)} :=
        (Measurable.of_discrete (f := fun c : ℕ ↦ (c : ℝ))).comp
          (measurable_classCount n (m₀ + 1)) measurableSet_Ioi
      rw [hpre, ← map_measureReal_apply (measurable_pi_apply 1) hm_oi, taggedMmmLaw_eval1]
      refine (taggedMmmKernel_real_classCount_gt_le_markov β μ α ε f m₀ n s hK_pos).trans ?_
      have htm_eq : T - 1 + (m₀ + 1) = T + m₀ := by omega
      have hS_sub : {x : ℝ | upClassOf α α' ε Δ f (T - 1 + (m₀ + 1)) x = n} ⊆
          Set.Ioi (upThreshold α α' ε Δ f (n - 1) (T + m₀)) := by
        intro x hx
        rw [Set.mem_ofPred_eq, htm_eq, upClassOf_eq_of_mem_Icc hn1 hn2
          (strictMono_upThreshold hα hα' hε (upDelta_pos α ε) hf1 (T + m₀))] at hx
        exact hx.1
      have h0T_eq : upThreshold α α' ε Δ f 0 T = f ^ ((1 + ε) / α) := by
        dsimp only [T]
        rw [upThreshold_apply, upKappa_zero]; simp
      have hR0_le : R₀ ≤ upThreshold α α' ε Δ f (n - 1) (T + m₀) :=
        hf_R0.trans (h0T_eq ▸ upThreshold_zero_le hα hα' hε.le (upDelta_pos α ε).le hf1.le (n - 1)
          (Nat.le_add_right T m₀))
      have hμ_le : μ.real {x : ℝ | upClassOf α α' ε Δ f (T - 1 + (m₀ + 1)) x = n} ≤
          f ^ (-(1 + ε / 2) * upKappa α' Δ (n - 1) (T + m₀)) := by
        refine (measureReal_mono hS_sub).trans ((hR₀ _ hR0_le).trans_eq ?_)
        rw [upThreshold_apply, ← Real.rpow_mul hf0.le]
        congr 1; have h1e : 1 + ε ≠ 0 := by linarith
        field_simp [hα.ne', h1e]; ring
      have hY_le : (β : ℝ) * totalFitness (mmmUntag m₀ s) ≤
          (theta T nHat (T + m₀) : ℝ) * f ^ upChi α' (T + m₀) :=
        (mul_le_of_le_one_left (totalFitness_nonneg _) β.2.2).trans hfit
      have hprod : (β : ℝ) * totalFitness (mmmUntag m₀ s) *
            μ.real {x : ℝ | upClassOf α α' ε Δ f (T - 1 + (m₀ + 1)) x = n} / K ≤
          (theta T nHat (T + m₀) : ℝ) * f ^ (-(ε / 4) * upKappa α' Δ (n - 1) (T + m₀)) := by
        have hnum : (β : ℝ) * totalFitness (mmmUntag m₀ s) *
              μ.real {x : ℝ | upClassOf α α' ε Δ f (T - 1 + (m₀ + 1)) x = n} ≤
            (theta T nHat (T + m₀) : ℝ) * f ^ upChi α' (T + m₀) *
              f ^ (-(1 + ε / 2) * upKappa α' Δ (n - 1) (T + m₀)) :=
          mul_le_mul hY_le hμ_le measureReal_nonneg (by positivity)
        refine (div_le_div_of_nonneg_right hnum hK_pos.le).trans_eq ?_
        dsimp [K]
        rw [upBirthK_apply, mul_assoc, mul_div_assoc, ← Real.rpow_add hf0, ← Real.rpow_sub hf0]
        congr 2; ring
      have hth_le : (theta T nHat (T + m₀) : ℝ) ≤ (2 : ℝ) ^ m₀ * (2 * T + nHat : ℝ) := by
        exact_mod_cast theta_le_pow_mul T nHat m₀
      have hrpow_le : f ^ (-(ε / 4) * upKappa α' Δ (n - 1) (T + m₀)) ≤
          f ^ (-(ε / 4)) * (f ^ (-(ε * nu α' / 4))) ^ m₀ := by
        have h1 := rpow_neg_mul_kappa_le hα hε hf1.le (by positivity : 0 ≤ ε / 4) (n - 1) m₀
        rwa [show ε / 4 * nu (upAlpha' α ε) = ε * nu (upAlpha' α ε) / 4 by ring] at h1
      have hinv4 : f ^ (-(ε * nu α' / 4)) ≤ 1 / 4 := by
        rw [Real.rpow_neg hf0.le, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hf_ena4
      calc (β : ℝ) * totalFitness (mmmUntag m₀ s) *
              μ.real {x : ℝ | upClassOf α α' ε Δ f (T - 1 + (m₀ + 1)) x = n} / K
          ≤ (theta T nHat (T + m₀) : ℝ) * f ^ (-(ε / 4) * upKappa α' Δ (n - 1) (T + m₀)) := hprod
        _ ≤ ((2 : ℝ) ^ m₀ * (2 * T + nHat : ℝ)) *
              (f ^ (-(ε / 4)) * (f ^ (-(ε * nu α' / 4))) ^ m₀) :=
            mul_le_mul hth_le hrpow_le (Real.rpow_nonneg hf0.le _) (by positivity)
        _ = (2 * T + nHat : ℝ) * f ^ (-(ε / 4)) * (2 * f ^ (-(ε * nu α' / 4))) ^ m₀ := by
            rw [mul_pow]; ring
        _ ≤ (2 * T + nHat : ℝ) * f ^ (-(ε / 4)) * (1 / 2) ^ m₀ := by
            gcongr; linarith
  have hBadBirth_top_p (m₀ : ℕ) :
      P (BadBirth m₀ (nHat + 1)) ≤
        ENNReal.ofReal ((2 * T + nHat : ℝ) * f ^ (-(ε / 2)) * (1 / 2) ^ m₀) := by
    have hA : MeasurableSet {p : Π _ : Finset.Iic m₀, TaggedMmmState |
        p ⟨m₀, Finset.mem_Iic.2 le_rfl⟩ ∈ GoodState α ε β f m₀} :=
      (measurableSet_goodState α ε β f m₀).preimage (measurable_pi_apply _)
    have hC0 : 0 ≤ (2 * T + nHat : ℝ) * f ^ (-(ε / 2)) * (1 / 2) ^ m₀ := by positivity
    have hreal := inhomMarkovChainLaw_real_prefix_inter_shift_le_const
      (Measure.dirac (tildeInit α ε f)) (taggedMmmKernel β μ α ε f) m₀ hA
      (hBBirth_meas m₀ (nHat + 1)) hC0 fun p hp ↦ ?_
    · rw [← taggedMmmLaw_apply] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hreal
    · let s := p ⟨m₀, Finset.mem_Iic.2 le_rfl⟩
      have hfit := totalFitness_le_of_goodState β hα hε hf1.le hf_e8 hf_enu8 m₀ hp
      have hpre : BBirth m₀ (nHat + 1) = (fun η : ℕ → TaggedMmmState ↦ η 1) ⁻¹'
          {s' | classCount (nHat + 1) (m₀ + 1) s' ≠ 0} := by
        rw [show BBirth m₀ (nHat + 1) = upBBirth α ε f m₀ (nHat + 1) from rfl, upBBirth_top]; rfl
      rw [hpre, ← map_measureReal_apply (measurable_pi_apply 1)
          ((measurable_classCount (nHat + 1) (m₀ + 1)) (measurableSet_singleton 0).compl),
        taggedMmmLaw_eval1]
      refine (taggedMmmKernel_real_classCount_ne_zero_le β μ α ε f m₀ (nHat + 1) s).trans ?_
      have htm_eq : T - 1 + (m₀ + 1) = T + m₀ := by omega
      have hS_sub : {x : ℝ | upClassOf α α' ε Δ f (T - 1 + (m₀ + 1)) x = nHat + 1} ⊆
          Set.Ioi (upThreshold α α' ε Δ f nHat (T + m₀)) := by
        intro x hx
        rw [Set.mem_ofPred_eq, htm_eq, upClassOf_eq_succ_iff
          (strictMono_upThreshold hα hα' hε (upDelta_pos α ε) hf1 (T + m₀)).monotone] at hx
        exact hx
      have h0T_eq : upThreshold α α' ε Δ f 0 T = f ^ ((1 + ε) / α) := by
        dsimp only [T]
        rw [upThreshold_apply, upKappa_zero]; simp
      have hR0_le : R₀ ≤ upThreshold α α' ε Δ f nHat (T + m₀) :=
        hf_R0.trans (h0T_eq ▸ upThreshold_zero_le hα hα' hε.le (upDelta_pos α ε).le hf1.le nHat
          (Nat.le_add_right T m₀))
      have hμ_le : μ.real {x : ℝ | upClassOf α α' ε Δ f (T - 1 + (m₀ + 1)) x = nHat + 1} ≤
          f ^ (-(1 + ε / 2) * upChi α' (T + m₀)) := by
        refine (measureReal_mono hS_sub).trans ((hR₀ _ hR0_le).trans_eq ?_)
        dsimp only [α', Δ, nHat]
        rw [upThreshold_apply, upKappa_upNHat, ← Real.rpow_mul hf0.le]
        congr 1; have h1e : 1 + ε ≠ 0 := by linarith
        field_simp [hα.ne', h1e]; ring
      have hY_le : (β : ℝ) * totalFitness (mmmUntag m₀ s) ≤
          (theta T nHat (T + m₀) : ℝ) * f ^ upChi α' (T + m₀) :=
        (mul_le_of_le_one_left (totalFitness_nonneg _) β.2.2).trans hfit
      have hprod : (β : ℝ) * totalFitness (mmmUntag m₀ s) *
            μ.real {x : ℝ | upClassOf α α' ε Δ f (T - 1 + (m₀ + 1)) x = nHat + 1} ≤
          (theta T nHat (T + m₀) : ℝ) * f ^ (-(ε / 2) * upChi α' (T + m₀)) := by
        refine (mul_le_mul hY_le hμ_le measureReal_nonneg (by positivity)).trans_eq ?_
        rw [mul_assoc, ← Real.rpow_add hf0]; congr 2; ring
      have hth_le : (theta T nHat (T + m₀) : ℝ) ≤ (2 : ℝ) ^ m₀ * (2 * T + nHat : ℝ) := by
        exact_mod_cast theta_le_pow_mul T nHat m₀
      have hrpow_le : f ^ (-(ε / 2) * upChi α' (T + m₀)) ≤
          f ^ (-(ε / 2)) * (f ^ (-(ε * nu α' / 2))) ^ m₀ := by
        have h1 := rpow_neg_mul_kappa_le hα hε hf1.le (by positivity : 0 ≤ ε / 2) nHat m₀
        rw [upKappa_upNHat] at h1
        simpa only [show ε / 2 * nu (upAlpha' α ε) = ε * nu (upAlpha' α ε) / 2 by ring] using h1
      have hinv2 : f ^ (-(ε * nu α' / 2)) ≤ 1 / 4 := by
        rw [Real.rpow_neg hf0.le, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hf_enu2
      calc (β : ℝ) * totalFitness (mmmUntag m₀ s) *
              μ.real {x : ℝ | upClassOf α α' ε Δ f (T - 1 + (m₀ + 1)) x = nHat + 1}
          ≤ (theta T nHat (T + m₀) : ℝ) * f ^ (-(ε / 2) * upChi α' (T + m₀)) := hprod
        _ ≤ ((2 : ℝ) ^ m₀ * (2 * T + nHat : ℝ)) *
              (f ^ (-(ε / 2)) * (f ^ (-(ε * nu α' / 2))) ^ m₀) :=
            mul_le_mul hth_le hrpow_le (Real.rpow_nonneg hf0.le _) (by positivity)
        _ = (2 * T + nHat : ℝ) * f ^ (-(ε / 2)) * (2 * f ^ (-(ε * nu α' / 2))) ^ m₀ := by
            rw [mul_pow]; ring
        _ ≤ (2 * T + nHat : ℝ) * f ^ (-(ε / 2)) * (1 / 2) ^ m₀ := by
            gcongr; linarith
  have h_birth : (∑' m₀ : ℕ, (ENNReal.ofReal ((1 / ((1 - (β : ℝ)) ^ 2 * f)) * (1 / 2) ^ m₀) +
        (nHat : ℝ≥0∞) * ENNReal.ofReal ((2 * T + nHat : ℝ) * f ^ (-(ε / 4)) * (1 / 2) ^ m₀) +
        ENNReal.ofReal ((2 * T + nHat : ℝ) * f ^ (-(ε / 2)) * (1 / 2) ^ m₀))) =
      ENNReal.ofReal (2 / ((1 - (β : ℝ)) ^ 2 * f) +
        2 * (nHat : ℝ) * (2 * T + nHat : ℝ) * f ^ (-(ε / 4)) +
        2 * (2 * T + nHat : ℝ) * f ^ (-(ε / 2))) := by
    have hterm_eq : ∀ m₀ : ℕ,
        ENNReal.ofReal ((1 / ((1 - (β : ℝ)) ^ 2 * f)) * (1 / 2) ^ m₀) +
          (nHat : ℝ≥0∞) * ENNReal.ofReal ((2 * T + nHat : ℝ) * f ^ (-(ε / 4)) * (1 / 2) ^ m₀) +
          ENNReal.ofReal ((2 * T + nHat : ℝ) * f ^ (-(ε / 2)) * (1 / 2) ^ m₀) =
        ENNReal.ofReal ((1 / ((1 - (β : ℝ)) ^ 2 * f) +
          (nHat : ℝ) * (2 * T + nHat : ℝ) * f ^ (-(ε / 4)) +
          (2 * T + nHat : ℝ) * f ^ (-(ε / 2))) * (1 / 2) ^ m₀) := fun m₀ ↦ by
      rw [← ENNReal.ofReal_natCast nHat, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    simp_rw [hterm_eq]
    rw [sum_geom_half _ (by positivity)]
    congr 1; ring
  refine (measure_iUnion_le _).trans ((tsum_le_tsum fun m₀ ↦ ?_).trans_eq h_birth)
  refine (measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (hBadBirth_zero_p m₀)
      ((measure_biUnion_finset_le _ _).trans ?_))) (hBadBirth_top_p m₀))
  refine (Finset.sum_le_sum fun n hn ↦
    hBadBirth_mid_p m₀ n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2).trans_eq ?_
  simp [Nat.card_Icc]

private lemma upBadTail_union_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    (β : unitInterval) {ε : ℝ} (hε : 0 < ε) {f : ℝ} (hf1 : 1 < f) (hf_ea : 2 ≤ f ^ (ε / α))
    (hf_ena : 2 ≤ f ^ (ε * nu (upAlpha' α ε) / α))
    (hf_enu8 : 2 ≤ f ^ (ε * nu (upAlpha' α ε) / 8)) :
    (taggedMmmLaw β μ α ε f) (⋃ m₀ : ℕ, upBadTail α ε β f m₀ 0 ∪
        (⋃ n ∈ Finset.Icc 1 (upNHat α ε), upBadTail α ε β f m₀ n) ∪
        upBadTail α ε β f m₀ (upNHat α ε + 1)) ≤
      ENNReal.ofReal (2 * f ^ (-(ε / α)) + 2 * (upNHat α ε : ℝ) * f ^ (-(ε / 8))) := by
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  have hT := one_le_timeLag α'
  have hα' := upAlpha'_pos hα hε
  have hnu := nu_pos hα'
  have hf0 : 0 < f := zero_lt_one.trans hf1
  let P := taggedMmmLaw β μ α ε f
  let BTail := upBTail α ε β f
  let BadTail := upBadTail α ε β f
  have hBTail_meas (m₀ n : ℕ) : MeasurableSet (BTail m₀ n) := by
    dsimp only [BTail, upBTail]
    split_ifs
    · have heq : {η : ℕ → TaggedMmmState | ∃ j ≥ 1,
            (theta T nHat (T + m₀) : ℝ) * f ^ upChi α' (T + m₀) *
              f ^ (ε * upKappa α' Δ 0 (T + m₀) / α) *
              ((1 - (β : ℝ)) * upThreshold α α' ε Δ f 0 (T + m₀) *
                f ^ (ε * upKappa α' Δ 0 (T + m₀) / α)) ^ j <
              (classCount 0 (m₀ + 1) (η j) : ℝ)} =
          ⋃ j : {j : ℕ // 1 ≤ j}, (fun η ↦ (classCount 0 (m₀ + 1) (η j.1) : ℝ)) ⁻¹'
            Set.Ioi ((theta T nHat (T + m₀) : ℝ) * f ^ upChi α' (T + m₀) *
              f ^ (ε * upKappa α' Δ 0 (T + m₀) / α) *
              ((1 - (β : ℝ)) * upThreshold α α' ε Δ f 0 (T + m₀) *
                f ^ (ε * upKappa α' Δ 0 (T + m₀) / α)) ^ j.1) := by ext; simp
      exact heq ▸ MeasurableSet.iUnion fun j ↦ (Measurable.of_discrete.comp
        ((measurable_classCount 0 (m₀ + 1)).comp (measurable_pi_apply j.1))) measurableSet_Ioi
    · have heq : {η : ℕ → TaggedMmmState | ∃ j ≥ 1,
            upBirthK α ε f n (T + m₀) * f ^ (ε * upKappa α' Δ (n - 1) (T + m₀) / 8) *
              ((1 - (β : ℝ)) * upThreshold α α' ε Δ f n (T + m₀) *
                f ^ (ε * upKappa α' Δ n (T + m₀) / α)) ^ j <
              (classCount n (m₀ + 1) (η j) : ℝ)} =
          ⋃ j : {j : ℕ // 1 ≤ j}, (fun η ↦ (classCount n (m₀ + 1) (η j.1) : ℝ)) ⁻¹'
            Set.Ioi (upBirthK α ε f n (T + m₀) * f ^ (ε * upKappa α' Δ (n - 1) (T + m₀) / 8) *
              ((1 - (β : ℝ)) * upThreshold α α' ε Δ f n (T + m₀) *
                f ^ (ε * upKappa α' Δ n (T + m₀) / α)) ^ j.1) := by ext; simp
      exact heq ▸ MeasurableSet.iUnion fun j ↦ (Measurable.of_discrete.comp
        ((measurable_classCount n (m₀ + 1)).comp (measurable_pi_apply j.1))) measurableSet_Ioi
    · have heq : {η : ℕ → TaggedMmmState | ∃ j ≥ 1, classCount (nHat + 1) (m₀ + 1) (η j) ≠ 0} =
          ⋃ j : {j : ℕ // 1 ≤ j}, (fun η ↦ classCount (nHat + 1) (m₀ + 1) (η j.1)) ⁻¹'
            {0}ᶜ := by ext; simp
      exact heq ▸ MeasurableSet.iUnion fun j ↦ ((measurable_classCount (nHat + 1) (m₀ + 1)).comp
        (measurable_pi_apply j.1)) (measurableSet_singleton 0).compl
  have hBadTail_zero_p (m₀ : ℕ) :
      P (BadTail m₀ 0) ≤ ENNReal.ofReal (f ^ (-(ε / α)) * (1 / 2) ^ m₀) := by
    have hA : MeasurableSet {p : Π _ : Finset.Iic (m₀ + 1), TaggedMmmState |
        p ⟨m₀ + 1, Finset.mem_Iic.2 le_rfl⟩ ∈ GoodState α ε β f (m₀ + 1)} :=
      (measurableSet_goodState α ε β f (m₀ + 1)).preimage (measurable_pi_apply _)
    have hC0 : 0 ≤ f ^ (-(ε / α)) * (1 / 2) ^ m₀ := by positivity
    have hreal := inhomMarkovChainLaw_real_prefix_inter_shift_le_const
      (Measure.dirac (tildeInit α ε f)) (taggedMmmKernel β μ α ε f) (m₀ + 1) hA
      (hBTail_meas m₀ 0) hC0 fun p hp ↦ ?_
    · rw [← taggedMmmLaw_apply] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hreal
    · let s := p ⟨m₀ + 1, Finset.mem_Iic.2 le_rfl⟩
      have hp' := (mem_goodState_iff _ _ _ _ _ _).mp hp
      have htm_eq : T - 1 + (m₀ + 1) = T + m₀ := by omega
      have hs_inv : s ∈ invBound 0 (m₀ + 1) (upThreshold α α' ε Δ f 0 (T + m₀)) :=
        htm_eq ▸ invBound_of_validTaggedSet_of_le hp'.1 (Nat.le_add_left 1 m₀) (Nat.zero_le _)
      let b := upThreshold α α' ε Δ f 0 (T + m₀)
      let K₀ := (theta T nHat (T + m₀) : ℝ) * f ^ upChi α' (T + m₀)
      let B := f ^ (ε * upKappa α' Δ 0 (T + m₀) / α)
      let K := K₀ * B
      have hK₀_pos : 0 < K₀ := by
        have : 1 ≤ theta T nHat (T + m₀) := theta_pos hT _
        have : (1 : ℝ) ≤ (theta T nHat (T + m₀) : ℝ) := by exact_mod_cast this
        positivity
      have hκ_ge := kappa_lower_at_lag hα hε 0 m₀
      have hκ_ge1 : 1 ≤ upKappa α' Δ 0 (T + m₀) :=
        (le_add_of_nonneg_right (mul_nonneg hnu.le (Nat.cast_nonneg _))).trans hκ_ge
      have hB_ge : 2 ≤ B := hf_ea.trans (Real.rpow_le_rpow_of_exponent_le hf1.le
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right hε.le hκ_ge1) hα.le))
      have hB_gt1 : 1 < B := by linarith
      have hK_pos : 0 < K := mul_pos hK₀_pos (by linarith)
      have hlen : (classCount 0 (m₀ + 1) s : ℝ) ≤ K₀ := by
        have hc := (hp'.2.2 (m₀ + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m₀, le_rfl⟩)).1
        rw [zeroBound_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, htm_eq] at hc
        exact hc
      have hbd := taggedMmm_nonmut_bound β μ α ε f 0 (m₀ + 1) s hs_inv hK₀_pos.le hlen hB_gt1 hK_pos
      have hgood_meas := measurableSet_forall_classCount_le 0 (m₀ + 1)
        (fun j ↦ K * ((1 - (β : ℝ)) * max b 0 * B) ^ j)
      have hcompl_eq : BTail m₀ 0 = ({η : ℕ → TaggedMmmState |
          ∀ j ≥ 1, (classCount 0 (m₀ + 1) (η j) : ℝ) ≤
            K * ((1 - (β : ℝ)) * max b 0 * B) ^ j})ᶜ := by
        ext η
        have hb_nn : 0 ≤ b := upThreshold_nonneg hf0.le _ _ _ _ _ _
        rw [show BTail m₀ 0 = upBTail α ε β f m₀ 0 from rfl, upBTail_zero]
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, exists_prop,
          max_eq_left hb_nn]; rfl
      rw [hcompl_eq, probReal_compl_eq_one_sub hgood_meas]
      have hdiv_le : K₀ / (K * (B - 1)) ≤ B⁻¹ := by
        have h1 : 1 ≤ B - 1 := by linarith
        calc K₀ / (K * (B - 1)) = 1 / (B * (B - 1)) := by dsimp [K]; field_simp [hK₀_pos.ne']
          _ ≤ 1 / (B * 1) := by gcongr
          _ = B⁻¹ := by simp
      have hBinv : B⁻¹ ≤ f ^ (-(ε / α)) * (1 / 2) ^ m₀ := by
        rw [show B⁻¹ = f ^ (-(ε / α) * upKappa α' Δ 0 (T + m₀)) from by
            dsimp [B]; rw [← Real.rpow_neg hf0.le]; congr 1; ring]
        have hrpow := rpow_neg_mul_kappa_le hα hε hf1.le (div_nonneg hε.le hα.le) 0 m₀
        refine hrpow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m₀)
          (Real.rpow_nonneg hf0.le _))
        rw [Real.rpow_neg hf0.le]
        have hinv : (f ^ (ε / α * nu (upAlpha' α ε)))⁻¹ ≤ 1 / 2 := by
          rw [show ε / α * nu (upAlpha' α ε) = ε * nu α' / α by dsimp [α']; ring]
          simpa only [one_div] using inv_anti₀ zero_lt_two hf_ena
        exact hinv
      linarith
  have hBadTail_mid_p (m₀ n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ nHat) :
      P (BadTail m₀ n) ≤ ENNReal.ofReal (f ^ (-(ε / 8)) * (1 / 2) ^ m₀) := by
    have hA : MeasurableSet {p : Π _ : Finset.Iic (m₀ + 1), TaggedMmmState |
        p ⟨m₀ + 1, Finset.mem_Iic.2 le_rfl⟩ ∈ GoodState α ε β f (m₀ + 1)} :=
      (measurableSet_goodState α ε β f (m₀ + 1)).preimage (measurable_pi_apply _)
    have hC0 : 0 ≤ f ^ (-(ε / 8)) * (1 / 2) ^ m₀ := by positivity
    have hreal := inhomMarkovChainLaw_real_prefix_inter_shift_le_const
      (Measure.dirac (tildeInit α ε f)) (taggedMmmKernel β μ α ε f) (m₀ + 1) hA
      (hBTail_meas m₀ n) hC0 fun p hp ↦ ?_
    · rw [← taggedMmmLaw_apply] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hreal
    · let s := p ⟨m₀ + 1, Finset.mem_Iic.2 le_rfl⟩
      have hp' := (mem_goodState_iff _ _ _ _ _ _).mp hp
      have htm_eq : T - 1 + (m₀ + 1) = T + m₀ := by omega
      have hs_inv : s ∈ invBound n (m₀ + 1) (upThreshold α α' ε Δ f n (T + m₀)) :=
        htm_eq ▸ invBound_of_validTaggedSet_of_le hp'.1 (Nat.le_add_left 1 m₀) hn2
      let b := upThreshold α α' ε Δ f n (T + m₀)
      let K₀ := upBirthK α ε f n (T + m₀)
      let B := f ^ (ε * upKappa α' Δ n (T + m₀) / α)
      let F := f ^ (ε * upKappa α' Δ (n - 1) (T + m₀) / 8)
      let K := K₀ * F
      have hK₀_pos : 0 < K₀ := upBirthK_pos hf0 α ε n (T + m₀)
      have hF_pos : 0 < F := Real.rpow_pos_of_pos hf0 _
      have hκ_ge := kappa_lower_at_lag hα hε (n - 1) m₀
      have hκn_ge := kappa_lower_at_lag hα hε n m₀
      have hκn_ge1 : 1 ≤ upKappa α' Δ n (T + m₀) :=
        (le_add_of_nonneg_right (mul_nonneg hnu.le (Nat.cast_nonneg _))).trans hκn_ge
      have hB_ge : 2 ≤ B := hf_ea.trans (Real.rpow_le_rpow_of_exponent_le hf1.le
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right hε.le hκn_ge1) hα.le))
      have hB_gt1 : 1 < B := by linarith
      have hK_pos : 0 < K := mul_pos hK₀_pos hF_pos
      have hlen : (classCount n (m₀ + 1) s : ℝ) ≤ K₀ := by
        have hc := (hp'.2.2 (m₀ + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m₀, le_rfl⟩)).2.1 n
          (Finset.mem_Icc.mpr ⟨hn1, hn2⟩)
        rw [midBound_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, htm_eq] at hc
        exact hc
      have hbd := taggedMmm_nonmut_bound β μ α ε f n (m₀ + 1) s hs_inv hK₀_pos.le hlen hB_gt1 hK_pos
      have hgood_meas := measurableSet_forall_classCount_le n (m₀ + 1)
        (fun j ↦ K * ((1 - (β : ℝ)) * max b 0 * B) ^ j)
      have hcompl_eq : BTail m₀ n = ({η : ℕ → TaggedMmmState |
          ∀ j ≥ 1, (classCount n (m₀ + 1) (η j) : ℝ) ≤
            K * ((1 - (β : ℝ)) * max b 0 * B) ^ j})ᶜ := by
        ext η
        have hb_nn : 0 ≤ b := upThreshold_nonneg hf0.le _ _ _ _ _ _
        rw [show BTail m₀ n = upBTail α ε β f m₀ n from rfl, upBTail_mid _ _ _ hn1 hn2]
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, exists_prop,
          max_eq_left hb_nn]; rfl
      rw [hcompl_eq, probReal_compl_eq_one_sub hgood_meas]
      have hdiv_le : K₀ / (K * (B - 1)) ≤ F⁻¹ := by
        have h1 : 1 ≤ B - 1 := by linarith
        calc K₀ / (K * (B - 1)) = 1 / (F * (B - 1)) := by dsimp [K]; field_simp [hK₀_pos.ne']
          _ ≤ 1 / (F * 1) := by gcongr
          _ = F⁻¹ := by simp
      have hFinv : F⁻¹ ≤ f ^ (-(ε / 8)) * (1 / 2) ^ m₀ := by
        rw [show F⁻¹ = f ^ (-(ε / 8) * upKappa α' Δ (n - 1) (T + m₀)) from by
            dsimp [F]; rw [← Real.rpow_neg hf0.le]; congr 1; ring]
        have hrpow := rpow_neg_mul_kappa_le hα hε hf1.le (by positivity : 0 ≤ ε / 8) (n - 1) m₀
        refine hrpow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m₀)
          (Real.rpow_nonneg hf0.le _))
        rw [Real.rpow_neg hf0.le]
        have hinv : (f ^ (ε / 8 * nu (upAlpha' α ε)))⁻¹ ≤ 1 / 2 := by
          rw [show ε / 8 * nu (upAlpha' α ε) = ε * nu α' / 8 by dsimp [α']; ring]
          simpa only [one_div] using inv_anti₀ zero_lt_two hf_enu8
        exact hinv
      linarith
  have hBadTail_top_p (m₀ : ℕ) : P (BadTail m₀ (nHat + 1)) = 0 := by
    have hA : MeasurableSet {p : Π _ : Finset.Iic (m₀ + 1), TaggedMmmState |
        p ⟨m₀ + 1, Finset.mem_Iic.2 le_rfl⟩ ∈ GoodState α ε β f (m₀ + 1)} :=
      (measurableSet_goodState α ε β f (m₀ + 1)).preimage (measurable_pi_apply _)
    have hreal := inhomMarkovChainLaw_real_prefix_inter_shift_le_const
      (Measure.dirac (tildeInit α ε f)) (taggedMmmKernel β μ α ε f) (m₀ + 1) hA
      (hBTail_meas m₀ (nHat + 1)) le_rfl fun p hp ↦ ?_
    · rw [← taggedMmmLaw_apply] at hreal
      exact (measureReal_eq_zero_iff).mp (le_antisymm hreal measureReal_nonneg)
    · let s := p ⟨m₀ + 1, Finset.mem_Iic.2 le_rfl⟩
      have hp' := (mem_goodState_iff _ _ _ _ _ _).mp hp
      have h0 : classCount (nHat + 1) (m₀ + 1) s = 0 :=
        (hp'.2.2 (m₀ + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m₀, le_rfl⟩)).2.2
      have hbd := taggedMmm_nonmut_bound β μ α ε f (nHat + 1) (m₀ + 1) s
        (invBound_of_classCount_eq_zero h0 0) le_rfl (by rw [h0, Nat.cast_zero])
        (by norm_num : (1 : ℝ) < 2) zero_lt_one
      have hgood_meas := measurableSet_forall_classCount_le (nHat + 1) (m₀ + 1)
        (fun j ↦ 1 * ((1 - (β : ℝ)) * max 0 0 * 2) ^ j)
      have hcompl_eq : BTail m₀ (nHat + 1) = ({η : ℕ → TaggedMmmState |
          ∀ j ≥ 1, (classCount (nHat + 1) (m₀ + 1) (η j) : ℝ) ≤
            1 * ((1 - (β : ℝ)) * max 0 0 * 2) ^ j})ᶜ := by
        ext η
        rw [show BTail m₀ (nHat + 1) = upBTail α ε β f m₀ (nHat + 1) from rfl, upBTail_top]
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
        constructor
        · rintro ⟨j, hj, hne⟩
          have hpow0 : 1 * ((1 - (β : ℝ)) * max 0 0 * 2) ^ j = 0 := by
            simp [zero_pow (by omega : j ≠ 0)]
          exact ⟨j, hj, by rw [hpow0]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)⟩
        · rintro ⟨j, hj, hlt⟩
          have hpow0 : 1 * ((1 - (β : ℝ)) * max 0 0 * 2) ^ j = 0 := by
            simp [zero_pow (by omega : j ≠ 0)]
          rw [hpow0, Nat.cast_pos] at hlt
          exact ⟨j, hj, hlt.ne'⟩
      rw [hcompl_eq, probReal_compl_eq_one_sub hgood_meas]
      linarith
  have h_tail : (∑' m₀ : ℕ, (ENNReal.ofReal (f ^ (-(ε / α)) * (1 / 2) ^ m₀) +
        (nHat : ℝ≥0∞) * ENNReal.ofReal (f ^ (-(ε / 8)) * (1 / 2) ^ m₀) + 0)) =
      ENNReal.ofReal (2 * f ^ (-(ε / α)) + 2 * (nHat : ℝ) * f ^ (-(ε / 8))) := by
    have hterm_eq : ∀ m₀ : ℕ,
        ENNReal.ofReal (f ^ (-(ε / α)) * (1 / 2) ^ m₀) +
          (nHat : ℝ≥0∞) * ENNReal.ofReal (f ^ (-(ε / 8)) * (1 / 2) ^ m₀) + 0 =
        ENNReal.ofReal ((f ^ (-(ε / α)) + (nHat : ℝ) * f ^ (-(ε / 8))) * (1 / 2) ^ m₀) :=
      fun m₀ ↦ by
        rw [add_zero, ← ENNReal.ofReal_natCast nHat, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    simp_rw [hterm_eq]
    rw [sum_geom_half _ (by positivity)]
    congr 1; ring
  refine (measure_iUnion_le _).trans ((tsum_le_tsum fun m₀ ↦ ?_).trans_eq h_tail)
  refine (measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (hBadTail_zero_p m₀)
      ((measure_biUnion_finset_le _ _).trans ?_))) (hBadTail_top_p m₀).le)
  refine (Finset.sum_le_sum fun n hn ↦
    hBadTail_mid_p m₀ n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2).trans_eq ?_
  simp [Nat.card_Icc]

private lemma upGoodAll_compl_subset (α ε : ℝ) (β : unitInterval) (f : ℝ) :
    (upGoodAll α ε β f)ᶜ ⊆
      upBadZero α ε β f ∪ (⋃ k : ℕ, upBadValid α ε f k) ∪
        (⋃ r ∈ Finset.range (timeLag (upAlpha' α ε)), upBadInit α ε β f r) ∪
        (⋃ m₀ : ℕ, upBadBirth α ε β f m₀ 0 ∪
          (⋃ n ∈ Finset.Icc 1 (upNHat α ε), upBadBirth α ε β f m₀ n) ∪
          upBadBirth α ε β f m₀ (upNHat α ε + 1)) ∪
        (⋃ m₀ : ℕ, upBadTail α ε β f m₀ 0 ∪
          (⋃ n ∈ Finset.Icc 1 (upNHat α ε), upBadTail α ε β f m₀ n) ∪
          upBadTail α ε β f m₀ (upNHat α ε + 1)) := by
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  let GoodAll := upGoodAll α ε β f
  let BadZero := upBadZero α ε β f
  let BadValid := upBadValid α ε f
  let BadInit := upBadInit α ε β f
  let BadBirth := upBadBirth α ε β f
  let BadTail := upBadTail α ε β f
  suffices hsub : GoodAllᶜ ⊆
      BadZero ∪ (⋃ k : ℕ, BadValid k) ∪ (⋃ r ∈ Finset.range T, BadInit r) ∪
        (⋃ m₀ : ℕ, BadBirth m₀ 0 ∪ (⋃ n ∈ Finset.Icc 1 nHat, BadBirth m₀ n) ∪
          BadBirth m₀ (nHat + 1)) ∪
        (⋃ m₀ : ℕ, BadTail m₀ 0 ∪ (⋃ n ∈ Finset.Icc 1 nHat, BadTail m₀ n) ∪
          BadTail m₀ (nHat + 1)) from hsub
  · intro ω hω
    classical
    have hex : ∃ k : ℕ, ω k ∉ GoodState α ε β f k := by
      simpa only [GoodAll, upGoodAll, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] using hω
    let k₀ := Nat.find hex
    have hk₀_bad : ω k₀ ∉ GoodState α ε β f k₀ := Nat.find_spec hex
    have hk₀_min : ∀ j < k₀, ω j ∈ GoodState α ε β f j := fun j hj ↦
      not_not.mp (Nat.find_min hex hj)
    rcases Nat.eq_zero_or_pos k₀ with hk0 | hk_pos
    · exact Or.inl (Or.inl (Or.inl (Or.inl (by change ω 0 ∉ GoodState α ε β f 0; rwa [← hk0]))))
    · let k := k₀ - 1
      have hk_succ : k + 1 = k₀ := Nat.sub_add_cancel hk_pos
      have hgk : ω k ∈ GoodState α ε β f k := hk₀_min k (by omega)
      have hk_bad : ω (k + 1) ∉ GoodState α ε β f (k + 1) := hk_succ ▸ hk₀_bad
      by_cases hv : ω (k + 1) ∈ ValidTaggedSet α ε f (k + 1)
      · by_cases hi : ∀ r < T, (classCount r 0 (ω (k + 1)) : ℝ) ≤
            upGamma α α' Δ f nHat r ^ (T - r - 1) * f ^ (ε * upChi α' r / α) *
              ((1 - (β : ℝ)) * upGamma α α' Δ f nHat r * f ^ (ε * upChi α' r / α)) ^ (k + 1)
        · have hnot_mut : ∃ k_m ∈ Finset.Icc 1 (k + 1), ¬ (
              (classCount 0 k_m (ω (k + 1)) : ℝ) ≤ zeroBound α ε β f k_m (k + 1) ∧
              (∀ n ∈ Finset.Icc 1 nHat,
                (classCount n k_m (ω (k + 1)) : ℝ) ≤ midBound α ε β f n k_m (k + 1)) ∧
              classCount (nHat + 1) k_m (ω (k + 1)) = 0) := by
            by_contra hall
            push Not at hall
            refine hk_bad ((mem_goodState_iff _ _ _ _ _ _).mpr ⟨hv, fun r hr ↦ ?_, hall⟩)
            rw [initBound_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
            exact hi r hr
          obtain ⟨k_m, hk_m, hbad_km⟩ := hnot_mut
          have hk_m_mem := Finset.mem_Icc.mp hk_m
          have hT := one_le_timeLag α'
          have htm_eq : T - 1 + k_m = T + (k_m - 1) := by omega
          rcases eq_or_lt_of_le hk_m_mem.2 with rfl | hk_lt
          · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))
            have htm : T - 1 + (k + 1) = T + k := by omega
            have hzb : zeroBound α ε β f (k + 1) (k + 1) =
                (theta T nHat (T + k) : ℝ) * f ^ upChi α' (T + k) := by
              rw [zeroBound_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, htm]
            have hmb (n : ℕ) : midBound α ε β f n (k + 1) (k + 1) =
                upBirthK α ε f n (T + k) := by
              rw [midBound_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, htm]
            by_cases h0 : (classCount 0 (k + 1) (ω (k + 1)) : ℝ) ≤
                (theta T nHat (T + k) : ℝ) * f ^ upChi α' (T + k)
            · by_cases hm : ∀ n ∈ Finset.Icc 1 nHat,
                  (classCount n (k + 1) (ω (k + 1)) : ℝ) ≤ upBirthK α ε f n (T + k)
              · refine Or.inr ⟨hgk, ?_⟩
                rw [Set.mem_preimage, upBBirth_top, Set.mem_ofPred_eq, shiftPath_apply]
                exact fun hc ↦ hbad_km ⟨hzb.symm ▸ h0, fun n hn ↦ (hmb n).symm ▸ hm n hn, hc⟩
              · push Not at hm; obtain ⟨n, hn, hng⟩ := hm
                have hn_mem := Finset.mem_Icc.mp hn
                refine Or.inl (Or.inr (Set.mem_biUnion hn ⟨hgk, ?_⟩))
                rw [Set.mem_preimage, upBBirth_mid _ _ hn_mem.1 hn_mem.2, Set.mem_ofPred_eq,
                  shiftPath_apply]
                exact hng
            · refine Or.inl (Or.inl ⟨hgk, ?_⟩)
              rw [Set.mem_preimage, upBBirth_zero, Set.mem_ofPred_eq, shiftPath_apply]
              exact not_le.mp h0
          · refine Or.inr (Set.mem_iUnion.mpr ⟨k_m - 1, ?_⟩)
            have hg_km : ω (k_m - 1 + 1) ∈ GoodState α ε β f (k_m - 1 + 1) := by
              rw [Nat.sub_add_cancel hk_m_mem.1]; exact hk₀_min k_m (by omega)
            have hne : k_m ≠ k + 1 := hk_lt.ne
            let j := k + 1 - k_m
            have hj1 : 1 ≤ j := by omega
            have hkm_eq : k_m - 1 + 1 = k_m := Nat.sub_add_cancel hk_m_mem.1
            have hj_eq' : k_m + j = k + 1 := by omega
            have hzb : zeroBound α ε β f k_m (k + 1) =
                (theta T nHat (T + (k_m - 1)) : ℝ) * f ^ upChi α' (T + (k_m - 1)) *
                  f ^ (ε * upKappa α' Δ 0 (T + (k_m - 1)) / α) *
                  ((1 - (β : ℝ)) * upThreshold α α' ε Δ f 0 (T + (k_m - 1)) *
                    f ^ (ε * upKappa α' Δ 0 (T + (k_m - 1)) / α)) ^ j := by
              rw [zeroBound_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, htm_eq]
            have hmb (n : ℕ) : midBound α ε β f n k_m (k + 1) =
                upBirthK α ε f n (T + (k_m - 1)) *
                  f ^ (ε * upKappa α' Δ (n - 1) (T + (k_m - 1)) / 8) *
                  ((1 - (β : ℝ)) * upThreshold α α' ε Δ f n (T + (k_m - 1)) *
                    f ^ (ε * upKappa α' Δ n (T + (k_m - 1)) / α)) ^ j := by
              rw [midBound_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, htm_eq]
            by_cases h0 : (classCount 0 k_m (ω (k + 1)) : ℝ) ≤ zeroBound α ε β f k_m (k + 1)
            · by_cases hm : ∀ n ∈ Finset.Icc 1 nHat,
                  (classCount n k_m (ω (k + 1)) : ℝ) ≤ midBound α ε β f n k_m (k + 1)
              · refine Or.inr ⟨hg_km, ?_⟩
                rw [Set.mem_preimage, upBTail_top, Set.mem_ofPred_eq]
                refine ⟨j, hj1, fun hc ↦ hbad_km ⟨h0, hm, ?_⟩⟩
                rw [shiftPath_apply, hkm_eq, hj_eq'] at hc; exact hc
              · push Not at hm; obtain ⟨n, hn, hng⟩ := hm
                have hn_mem := Finset.mem_Icc.mp hn
                rw [hmb n] at hng
                refine Or.inl (Or.inr (Set.mem_biUnion hn ⟨hg_km, ?_⟩))
                rw [Set.mem_preimage, upBTail_mid _ _ _ hn_mem.1 hn_mem.2, Set.mem_ofPred_eq]
                refine ⟨j, hj1, ?_⟩
                rw [shiftPath_apply, hkm_eq, hj_eq']; exact hng
            · have h0' := not_le.mp h0
              rw [hzb] at h0'
              refine Or.inl (Or.inl ⟨hg_km, ?_⟩)
              rw [Set.mem_preimage, upBTail_zero, Set.mem_ofPred_eq]
              refine ⟨j, hj1, ?_⟩
              rw [shiftPath_apply, hkm_eq, hj_eq']; exact h0'
        · push Not at hi; obtain ⟨r, hr, hrg⟩ := hi
          refine Or.inl (Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hr) ?_)))
          exact ⟨k + 1, Nat.le_add_left 1 k, hrg⟩
      · refine Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩))))
        · exact ((mem_goodState_iff _ _ _ _ _ _).mp hgk).1
        · simpa only [Set.mem_preimage, Set.mem_ofPred_eq, shiftPath_apply] using hv

private lemma taggedMmmLaw_goodAll_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ)
    (hα : 0 < α) {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₁ : (β : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f₀ : ℝ, 1 < f₀ ∧ ∀ f : ℝ, f₀ ≤ f →
      1 - errUp α ε β f ≤ (taggedMmmLaw β μ α ε f).real
        {ω | ∀ k : ℕ, ω k ∈ GoodState α ε β f k} := by
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  have hα' := upAlpha'_pos hα hε
  have hnu := nu_pos hα'
  let ε₀ : ℝ := ε / (2 * (1 + ε))
  have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (eventually_measureReal_Ioi_le_rpow μ hα hμ hε₀)
  have hev : ∀ᶠ f : ℝ in atTop,
      2 ≤ f ∧ 2 ≤ f ^ (ε / 8) ∧ 2 ≤ f ^ (nu α') ∧ 2 ≤ f ^ (ε / α) ∧
        2 ≤ f ^ (ε * nu α' / α) ∧ 4 ≤ f ^ (ε * nu α' / 4) ∧ R₀ ≤ f ^ ((1 + ε) / α) := by
    refine (eventually_ge_atTop 2).and
      (((tendsto_rpow_atTop (by positivity : 0 < ε / 8)).eventually_ge_atTop 2)
      |>.and ((tendsto_rpow_atTop hnu).eventually_ge_atTop 2
      |>.and ((tendsto_rpow_atTop (div_pos hε hα)).eventually_ge_atTop 2
      |>.and ((tendsto_rpow_atTop (div_pos (mul_pos hε hnu) hα)).eventually_ge_atTop 2
      |>.and ((tendsto_rpow_atTop (by positivity : 0 < ε * nu α' / 4)).eventually_ge_atTop 4
      |>.and ((tendsto_rpow_atTop (div_pos (by linarith) hα)).eventually_ge_atTop R₀))))))
  obtain ⟨f₀, hf₀⟩ := eventually_atTop.mp hev
  refine ⟨max f₀ 2, by linarith [le_max_right f₀ 2], fun f hff₀ ↦ ?_⟩
  obtain ⟨hf2, hf_e8, hf_nu, hf_ea, hf_ena, hf_ena4, hf_R0⟩ := hf₀ f ((le_max_left f₀ 2).trans hff₀)
  have hf1 : 1 < f := by linarith
  have hf0 : 0 < f := zero_lt_one.trans hf1
  have hf_enu8 : 2 ≤ f ^ (ε * nu α' / 8) := by
    have hsq : f ^ (ε * nu α' / 4) = (f ^ (ε * nu α' / 8)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hf0.le]; congr 1; ring
    have h4 : (2 : ℝ) ^ 2 ≤ (f ^ (ε * nu α' / 8)) ^ 2 := by linarith
    exact (sq_le_sq₀ zero_le_two (Real.rpow_nonneg hf0.le _)).mp h4
  have hf_enu2 : 4 ≤ f ^ (ε * nu α' / 2) :=
    hf_ena4.trans (Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [mul_pos hε hnu]))
  let P := taggedMmmLaw β μ α ε f
  let GoodAll := upGoodAll α ε β f
  have hGoodAll : MeasurableSet GoodAll := by
    have heq : GoodAll = ⋂ k : ℕ, (fun ω : ℕ → TaggedMmmState ↦ ω k) ⁻¹' GoodState α ε β f k := by
      ext ω; simp [GoodAll, upGoodAll]
    exact heq ▸ MeasurableSet.iInter fun k ↦ (measurableSet_goodState α ε β f k).preimage
      (measurable_pi_apply k)
  have hP_zero : P (upBadZero α ε β f) = 0 := upBadZero_eq_zero μ α ε β hf0.le
  have hP_valid : P (⋃ k : ℕ, upBadValid α ε f k) = 0 :=
    measure_iUnion_null (upBadValid_eq_zero μ α ε β f)
  have hP_init : P (⋃ r ∈ Finset.range T, upBadInit α ε β f r) ≤
      ENNReal.ofReal ((T : ℝ) * f ^ (-(ε / α))) := by
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun r _ ↦ upBadInit_le μ α hα hε β f hf1 hf_ea r).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hP_birth := upBadBirth_union_le μ α hα β hβ₁ hε hR₀ hf1 hf_e8 hf_nu hf_enu8 hf_ena4
    hf_enu2 hf_R0
  have hP_tail := upBadTail_union_le μ α hα β hε hf1 hf_ea hf_ena hf_enu8
  have hP_le : P GoodAllᶜ ≤ ENNReal.ofReal (errUp α ε β f) := by
    refine (measure_mono (upGoodAll_compl_subset α ε β f)).trans ?_
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (measure_union_le _ _) hP_tail).trans ?_
    refine (add_le_add (add_le_add (measure_union_le _ _) hP_birth) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (measure_union_le _ _) hP_init) le_rfl)
      le_rfl).trans ?_
    have hnn1 : 0 ≤ (T : ℝ) * f ^ (-(ε / α)) := by positivity
    have hnn2 : 0 ≤ 2 / ((1 - (β : ℝ)) ^ 2 * f) +
        2 * (nHat : ℝ) * (2 * T + nHat : ℝ) * f ^ (-(ε / 4)) +
        2 * (2 * T + nHat : ℝ) * f ^ (-(ε / 2)) := by positivity
    have hnn3 : 0 ≤ 2 * f ^ (-(ε / α)) + 2 * (nHat : ℝ) * f ^ (-(ε / 8)) := by positivity
    rw [hP_zero, hP_valid, zero_add, zero_add,
      ← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3]
    exact ENNReal.ofReal_le_ofReal (errUp_eq_sum α ε β f).le
  have hcompl_real : P.real GoodAllᶜ ≤ errUp α ε β f := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le
    rwa [← Measure.real_def, ENNReal.toReal_ofReal (errUp_nonneg α ε β hf0.le)] at h
  rw [probReal_compl_eq_one_sub hGoodAll] at hcompl_real
  dsimp only [P, GoodAll, upGoodAll] at hcompl_real
  linarith

/-- `Th:mainup` for the tagged shifted `MMM` chain: for every `ε > 0` and `β < 1`, setting
`α' = α / (1 + 3 * ε)`, the probability that
`popSize (mmmUntag k (ω k)) ≤ θ_{T + k} f^{χ'_{T - 1 + k}}` simultaneously for all `k ≥ 1`
converges to `1` as `f → ∞`. -/
theorem thMainup_tagged {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₁ : (β : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun f : ℝ ↦ (taggedMmmLaw β μ α ε f).real
        {ω | ∀ k ≥ 1, (popSize (mmmUntag k (ω k)) : ℝ) ≤
          (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) + k) : ℝ) *
            f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k)})
      atTop (𝓝 1) := by
  obtain ⟨f₀, _, hf₀⟩ := taggedMmmLaw_goodAll_bound α hα hμ β hβ₁ hε
  let α' := upAlpha' α ε
  have hα' := upAlpha'_pos hα hε
  have hnu := nu_pos hα'
  have hev : ∀ᶠ f : ℝ in atTop, f₀ ≤ f ∧ 1 ≤ f ∧ 2 ≤ f ^ (ε / 8) ∧ 2 ≤ f ^ (ε * nu α' / 8) :=
    (eventually_ge_atTop f₀).and ((eventually_ge_atTop 1).and
      (((tendsto_rpow_atTop (by positivity : 0 < ε / 8)).eventually_ge_atTop 2)
      |>.and ((tendsto_rpow_atTop (by positivity : 0 < ε * nu α' / 8)).eventually_ge_atTop 2)))
  have hlow : Tendsto (fun f : ℝ ↦ 1 - errUp α ε β f) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_errUp hα hε β hβ₁)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hev.mono fun f ⟨hf, hf1, hfe8, hfenu⟩ ↦ (hf₀ f hf).trans (measureReal_mono fun ω hω k hk ↦
      popSize_le_of_goodState β hα hε hf1 hfe8 hfenu hk (hω k)))
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- `Th:mainup` (`Eq:tbd`) for the homogeneous `MMM` chain started from
`mmmUntag 0 (tildeInit α ε f)`. -/
theorem thMainup_mmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₁ : (β : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun f : ℝ ↦ (markovChainLaw (Measure.dirac (mmmUntag 0 (tildeInit α ε f)))
          (mmmStepKernel β μ)).real
        {ω | ∀ k ≥ 1, (popSize (ω k) : ℝ) ≤
          (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) + k) : ℝ) *
            f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k)})
      atTop (𝓝 1) := by
  have hmeas_E (f : ℝ) : MeasurableSet
      {ω : ℕ → PopState | ∀ k ≥ 1, (popSize (ω k) : ℝ) ≤
        (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) + k) : ℝ) *
          f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k)} := by
    have heq : {ω : ℕ → PopState | ∀ k ≥ 1, (popSize (ω k) : ℝ) ≤
          (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) + k) : ℝ) *
            f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k)} =
        ⋂ k : {k : ℕ // 1 ≤ k}, (fun ω ↦ (popSize (ω k.1) : ℝ)) ⁻¹'
          Set.Iic ((theta (timeLag (upAlpha' α ε)) (upNHat α ε)
            (timeLag (upAlpha' α ε) + k.1) : ℝ) *
            f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k.1)) := by ext; simp
    exact heq ▸ MeasurableSet.iInter fun k ↦ (Measurable.of_discrete.comp
      (measurable_popSize.comp (measurable_pi_apply k.1))) measurableSet_Iic
  have hπ : Measurable (fun (ω : ℕ → TaggedMmmState) (k : ℕ) ↦ mmmUntag k (ω k)) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_mmmUntag k).comp (measurable_pi_apply k)
  refine (thMainup_tagged α hα hμ β hβ₁ hε).congr fun f ↦ ?_
  rw [← taggedMmmLaw_map_mmmUntag β μ α ε f, map_measureReal_apply hπ (hmeas_E f)]; rfl

end MainUpperTheorem

/-! ### 2. Double-Logarithmic Upper Bounds (`Eq:tbd` and `Eq:main2`) -/

section MainUpperBounds

private def GoodUpperRate (r : ℝ) : Set (ℕ → PopState) :=
  {ω | ∀ᶠ t : ℕ in atTop, Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) ≤ r}

private lemma measurableSet_goodUpperRate (r : ℝ) : MeasurableSet (GoodUpperRate r) := by
  have heq : GoodUpperRate r = ⋃ N : ℕ, ⋂ t : {t : ℕ // N ≤ t},
      (fun ω : ℕ → PopState ↦ Real.log (Real.log (popSize (ω t.1) : ℝ)) / (t.1 : ℝ)) ⁻¹'
        Set.Iic r := by
    ext ω
    simp only [GoodUpperRate, Set.mem_ofPred_eq, eventually_atTop, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Iic, Subtype.forall]
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun t ↦
    ((((Measurable.of_discrete (f := fun c : ℕ ↦ (c : ℝ))).comp
      (measurable_popSize.comp (measurable_pi_apply t.1))).log).log.div_const
        (t.1 : ℝ)) measurableSet_Iic

private lemma goodUpperRate_anti_of_popDom {r : ℝ} (hr : 0 < r) {ω₁ ω₂ : ℕ → PopState}
    (hdom : ∀ t : ℕ, PopDom (ω₁ t) (ω₂ t)) (hω₂ : ω₂ ∈ GoodUpperRate r) :
    ω₁ ∈ GoodUpperRate r := by
  filter_upwards [eventually_ge_atTop 1, hω₂] with t ht h2
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  by_cases hlog1 : Real.log (popSize (ω₁ t) : ℝ) ≤ 1
  · have hlog2_le : Real.log (Real.log (popSize (ω₁ t) : ℝ)) ≤ 0 := by
      rcases le_or_gt (popSize (ω₁ t)) 1 with hn | hn
      · have : popSize (ω₁ t) = 0 ∨ popSize (ω₁ t) = 1 := by omega
        rcases this with h | h <;> simp only [h, Nat.cast_zero, Nat.cast_one, Real.log_zero,
          Real.log_one, le_refl]
      · have h1n : (1 : ℝ) < (popSize (ω₁ t) : ℝ) := by exact_mod_cast hn
        exact Real.log_nonpos (Real.log_pos h1n).le hlog1
    exact (div_nonpos_of_nonpos_of_nonneg hlog2_le ht_pos.le).trans hr.le
  · have hlog1_gt : 1 < Real.log (popSize (ω₁ t) : ℝ) := not_le.mp hlog1
    have hlog1_pos : 0 < Real.log (popSize (ω₁ t) : ℝ) := zero_lt_one.trans hlog1_gt
    have hn1_gt1 : (1 : ℝ) < (popSize (ω₁ t) : ℝ) := by
      by_contra hle
      have : popSize (ω₁ t) = 0 ∨ popSize (ω₁ t) = 1 := by
        have : (popSize (ω₁ t) : ℝ) ≤ 1 := not_lt.mp hle
        have : popSize (ω₁ t) ≤ 1 := by exact_mod_cast this
        omega
      rcases this with h | h <;> simp only [h, Nat.cast_zero, Nat.cast_one, Real.log_zero,
        Real.log_one] at hlog1_gt <;> linarith
    have hn_le : (popSize (ω₁ t) : ℝ) ≤ (popSize (ω₂ t) : ℝ) :=
      Nat.cast_le.mpr (popSize_le_of_popDom (hdom t))
    have hlog1_le : Real.log (popSize (ω₁ t) : ℝ) ≤ Real.log (popSize (ω₂ t) : ℝ) :=
      Real.log_le_log (zero_lt_one.trans hn1_gt1) hn_le
    have hlog2_le : Real.log (Real.log (popSize (ω₁ t) : ℝ)) ≤
        Real.log (Real.log (popSize (ω₂ t) : ℝ)) :=
      Real.log_le_log hlog1_pos hlog1_le
    exact (div_le_div_of_nonneg_right hlog2_le ht_pos.le).trans h2

private lemma log_log_le_nu_eventually_of_popSize_le {α' f ν'' : ℝ} (hα' : 0 < α') (hf : 1 < f)
    (hν'' : nu α' < ν'') (nHat : ℕ) {ω : ℕ → PopState}
    (hω : ∀ k ≥ 1, (popSize (ω k) : ℝ) ≤
      (theta (timeLag α') nHat (timeLag α' + k) : ℝ) * f ^ upChi α' (timeLag α' - 1 + k)) :
    ω ∈ GoodUpperRate ν'' := by
  let T := timeLag α'
  have hT := one_le_timeLag α'
  have hnu := nu_pos hα'
  have hν''_pos : 0 < ν'' := hnu.trans hν''
  have hlogf_pos : 0 < Real.log f := Real.log_pos hf
  let C₀ : ℝ := Real.exp (nu α' * (T - 1 : ℝ)) * Real.log f + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hlim_lin : Tendsto (fun k : ℕ ↦
      ((k : ℝ) * Real.log 2 + Real.log (2 * T + nHat : ℝ)) / Real.exp (nu α' * (k : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hsc : Tendsto (fun k : ℕ ↦ nu α' * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hnu
    have ht1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log 2 / Real.exp (nu α' * (k : ℝ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, pow_one, mul_zero] using
        ((h1.comp hsc).const_mul (Real.log 2 / nu α')).congr fun k ↦ by
          dsimp only [Function.comp_def]; rw [pow_one, Real.exp_neg]; field_simp [hnu.ne']
    have ht2 : Tendsto (fun k : ℕ ↦ Real.log (2 * T + nHat : ℝ) / Real.exp (nu α' * (k : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp hsc)
    simpa only [add_div, add_zero] using ht1.add ht2
  have hev_lin : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) * Real.log 2 + Real.log (2 * T + nHat : ℝ) ≤ Real.exp (nu α' * (k : ℝ)) :=
    (hlim_lin.eventually (ge_mem_nhds zero_lt_one)).mono fun k hk ↦
      (div_le_one (Real.exp_pos _)).mp hk
  have hlim_rate : Tendsto (fun k : ℕ ↦ Real.log C₀ / (k : ℝ) + nu α') atTop (𝓝 (nu α')) := by
    simpa using ((tendsto_const_nhds (x := Real.log C₀)).div_atTop
      tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  have hev_rate : ∀ᶠ k : ℕ in atTop, Real.log C₀ / (k : ℝ) + nu α' ≤ ν'' :=
    hlim_rate.eventually (ge_mem_nhds hν'')
  filter_upwards [eventually_ge_atTop 1, hev_lin, hev_rate] with k hk hlin hrate
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_cases hlog1 : Real.log (popSize (ω k) : ℝ) ≤ 1
  · have hlog2_le : Real.log (Real.log (popSize (ω k) : ℝ)) ≤ 0 := by
      rcases le_or_gt (popSize (ω k)) 1 with hn | hn
      · have : popSize (ω k) = 0 ∨ popSize (ω k) = 1 := by omega
        rcases this with h | h <;> simp only [h, Nat.cast_zero, Nat.cast_one, Real.log_zero,
          Real.log_one, le_refl]
      · exact Real.log_nonpos (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < _)).le hlog1
    exact (div_nonpos_of_nonpos_of_nonneg hlog2_le hk_pos.le).trans hν''_pos.le
  · have hlog1_gt : 1 < Real.log (popSize (ω k) : ℝ) := not_le.mp hlog1
    have hlog1_pos : 0 < Real.log (popSize (ω k) : ℝ) := zero_lt_one.trans hlog1_gt
    have hn1_gt1 : (1 : ℝ) < (popSize (ω k) : ℝ) := by
      by_contra hle
      have : popSize (ω k) = 0 ∨ popSize (ω k) = 1 := by
        have : (popSize (ω k) : ℝ) ≤ 1 := not_lt.mp hle
        have : popSize (ω k) ≤ 1 := by exact_mod_cast this
        omega
      rcases this with h | h <;> simp only [h, Nat.cast_zero, Nat.cast_one, Real.log_zero,
        Real.log_one] at hlog1_gt <;> linarith
    let M : ℝ := ((2 : ℝ) ^ k * (2 * T + nHat : ℝ)) * f ^ upChi α' (T - 1 + k)
    have h2Tn_pos : (0 : ℝ) < (2 * T + nHat : ℝ) := by positivity
    have hM_ge : (popSize (ω k) : ℝ) ≤ M := by
      refine (hω k hk).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (zero_lt_one.trans hf).le _))
      exact_mod_cast theta_le_pow_mul T nHat k
    have hlogM_eq : Real.log M =
        (k : ℝ) * Real.log 2 + Real.log (2 * T + nHat : ℝ) + upChi α' (T - 1 + k) * Real.log f := by
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (zero_lt_one.trans hf) _).ne',
        Real.log_mul (by positivity) h2Tn_pos.ne', Real.log_pow,
        Real.log_rpow (zero_lt_one.trans hf)]
    have hchi_eq : upChi α' (T - 1 + k) =
        Real.exp (nu α' * (T - 1 : ℝ)) * Real.exp (nu α' * (k : ℝ)) := by
      rw [upChi_apply, ← Real.exp_add]; congr 1
      rw [Nat.cast_add, Nat.cast_sub hT, Nat.cast_one]; ring
    have hlogM_le : Real.log M ≤ C₀ * Real.exp (nu α' * (k : ℝ)) := by
      rw [hlogM_eq, hchi_eq]
      dsimp [C₀]; nlinarith [Real.exp_pos (nu α' * (k : ℝ))]
    have hlog_pos_M : 0 < Real.log (popSize (ω k) : ℝ) := hlog1_pos
    have hlog1_le_M : Real.log (popSize (ω k) : ℝ) ≤ Real.log M :=
      Real.log_le_log (zero_lt_one.trans hn1_gt1) hM_ge
    have hlog2_le_M : Real.log (Real.log (popSize (ω k) : ℝ)) ≤
        Real.log (C₀ * Real.exp (nu α' * (k : ℝ))) :=
      Real.log_le_log hlog1_pos (hlog1_le_M.trans hlogM_le)
    rw [Real.log_mul hC₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog2_le_M
    exact (div_le_div_of_nonneg_right hlog2_le_M hk_pos.le).trans
      ((by rw [add_div, mul_div_cancel_right₀ _ hk_pos.ne'] :
        (Real.log C₀ + nu α' * (k : ℝ)) / (k : ℝ) = Real.log C₀ / (k : ℝ) + nu α') ▸ hrate)

/-- `Eq:tbd` for the tagged shifted `MMM` chain: for any `ε > 0`, `β < 1`, and any `α'' < α' =
α / (1 + 3 * ε)`, the probability that `∀ᶠ k in atTop, log (log (popSize (mmmUntag k (ω k)))) /
k ≤ nu α''` converges to `1` as `f → ∞`. -/
theorem eqTbd_tagged {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₁ : (β : ℝ) < 1)
    {ε α'' : ℝ} (hε : 0 < ε) (hα'' : 0 < α'') (hlt : α'' < upAlpha' α ε) :
    Tendsto (fun f : ℝ ↦ (taggedMmmLaw β μ α ε f).real
        {ω | ∀ᶠ k : ℕ in atTop,
          Real.log (Real.log (popSize (mmmUntag k (ω k)) : ℝ)) / (k : ℝ) ≤ nu α''})
      atTop (𝓝 1) := by
  have hα' := upAlpha'_pos hα hε
  have hnu_lt : nu (upAlpha' α ε) < nu α'' := nu_strictAnti hα'' hα' hlt
  have hmono_ev : ∀ᶠ f : ℝ in atTop,
      (taggedMmmLaw β μ α ε f).real {ω | ∀ k ≥ 1, (popSize (mmmUntag k (ω k)) : ℝ) ≤
        (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) + k) : ℝ) *
          f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k)} ≤
      (taggedMmmLaw β μ α ε f).real {ω | ∀ᶠ k : ℕ in atTop,
        Real.log (Real.log (popSize (mmmUntag k (ω k)) : ℝ)) / (k : ℝ) ≤ nu α''} :=
    (eventually_gt_atTop (1 : ℝ)).mono fun f hf ↦ measureReal_mono fun ω hω ↦
      log_log_le_nu_eventually_of_popSize_le hα' hf hnu_lt (upNHat α ε)
        (ω := fun k ↦ mmmUntag k (ω k)) hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (thMainup_tagged α hα hμ β hβ₁ hε)
    tendsto_const_nhds hmono_ev (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- `Eq:tbd` for the homogeneous `MMM` chain started from `mmmUntag 0 (tildeInit α ε f)`. -/
theorem eqTbd_mmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₁ : (β : ℝ) < 1)
    {ε α'' : ℝ} (hε : 0 < ε) (hα'' : 0 < α'') (hlt : α'' < upAlpha' α ε) :
    Tendsto (fun f : ℝ ↦ (markovChainLaw (Measure.dirac (mmmUntag 0 (tildeInit α ε f)))
          (mmmStepKernel β μ)).real
        {ω | ∀ᶠ k : ℕ in atTop,
          Real.log (Real.log (popSize (ω k) : ℝ)) / (k : ℝ) ≤ nu α''})
      atTop (𝓝 1) := by
  have hπ : Measurable (fun (ω : ℕ → TaggedMmmState) (k : ℕ) ↦ mmmUntag k (ω k)) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_mmmUntag k).comp (measurable_pi_apply k)
  refine (eqTbd_tagged α hα hμ β hβ₁ hε hα'' hlt).congr fun f ↦ ?_
  change _ = (markovChainLaw (Measure.dirac (mmmUntag 0 (tildeInit α ε f)))
    (mmmStepKernel β μ)).real (GoodUpperRate (nu α''))
  rw [← taggedMmmLaw_map_mmmUntag β μ α ε f,
    map_measureReal_apply hπ (measurableSet_goodUpperRate (nu α''))]; rfl

/-- `Eq:tbd` (`EReal` `limsup` form) for the tagged shifted `MMM` chain. -/
theorem eqTbd_tagged_limsup {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₁ : (β : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun f : ℝ ↦ (taggedMmmLaw β μ α ε f).real
        {ω | Filter.limsup
          (fun k : ℕ ↦ ((Real.log (Real.log (popSize (mmmUntag k (ω k)) : ℝ)) / (k : ℝ) : ℝ) :
            EReal)) atTop ≤ (nu (upAlpha' α ε) : EReal)})
      atTop (𝓝 1) := by
  have hα' := upAlpha'_pos hα hε
  have hmono_ev : ∀ᶠ f : ℝ in atTop,
      (taggedMmmLaw β μ α ε f).real {ω | ∀ k ≥ 1, (popSize (mmmUntag k (ω k)) : ℝ) ≤
        (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) + k) : ℝ) *
          f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k)} ≤
      (taggedMmmLaw β μ α ε f).real {ω | Filter.limsup
        (fun k : ℕ ↦ ((Real.log (Real.log (popSize (mmmUntag k (ω k)) : ℝ)) / (k : ℝ) : ℝ) :
          EReal)) atTop ≤ (nu (upAlpha' α ε) : EReal)} :=
    (eventually_gt_atTop (1 : ℝ)).mono fun f hf ↦ measureReal_mono fun ω hω ↦ by
      by_contra hnot
      obtain ⟨ν'', hν''_lo, hν''_hi⟩ := EReal.exists_between_coe_real (not_le.mp hnot)
      have hev := log_log_le_nu_eventually_of_popSize_le hα' hf
        (EReal.coe_lt_coe_iff.mp hν''_lo) (upNHat α ε) (ω := fun k ↦ mmmUntag k (ω k)) hω
      have hle : Filter.limsup (fun k : ℕ ↦
          ((Real.log (Real.log (popSize (mmmUntag k (ω k)) : ℝ)) / (k : ℝ) : ℝ) : EReal))
          atTop ≤ (ν'' : EReal) :=
        Filter.limsup_le_of_le (h := hev.mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk)
      exact absurd (hle.trans_lt hν''_hi) (lt_irrefl _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (thMainup_tagged α hα hμ β hβ₁ hε)
    tendsto_const_nhds hmono_ev (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- `Eq:tbd` (`EReal` `limsup` form) for the homogeneous `MMM` chain started from
`mmmUntag 0 (tildeInit α ε f)`. -/
theorem eqTbd_mmm_limsup {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₁ : (β : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun f : ℝ ↦ (markovChainLaw (Measure.dirac (mmmUntag 0 (tildeInit α ε f)))
          (mmmStepKernel β μ)).real
        {ω | Filter.limsup
          (fun k : ℕ ↦ ((Real.log (Real.log (popSize (ω k) : ℝ)) / (k : ℝ) : ℝ) : EReal))
          atTop ≤ (nu (upAlpha' α ε) : EReal)})
      atTop (𝓝 1) := by
  have hmeas_E : MeasurableSet {ω : ℕ → PopState | Filter.limsup
      (fun k : ℕ ↦ ((Real.log (Real.log (popSize (ω k) : ℝ)) / (k : ℝ) : ℝ) : EReal))
      atTop ≤ (nu (upAlpha' α ε) : EReal)} := by
    have heq : {ω : ℕ → PopState | Filter.limsup
          (fun k : ℕ ↦ ((Real.log (Real.log (popSize (ω k) : ℝ)) / (k : ℝ) : ℝ) : EReal))
          atTop ≤ (nu (upAlpha' α ε) : EReal)} =
        ⋂ N : ℕ, {ω | ∀ᶠ k : ℕ in atTop,
          Real.log (Real.log (popSize (ω k) : ℝ)) / (k : ℝ) ≤
            nu (upAlpha' α ε) + 1 / ((N : ℝ) + 1)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; constructor
      · intro h N
        have hlt : Filter.limsup (fun k : ℕ ↦
            ((Real.log (Real.log (popSize (ω k) : ℝ)) / (k : ℝ) : ℝ) : EReal)) atTop <
            ((nu (upAlpha' α ε) + 1 / ((N : ℝ) + 1) : ℝ) : EReal) :=
          h.trans_lt (EReal.coe_lt_coe_iff.mpr
            (by linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]))
        exact (Filter.eventually_lt_of_limsup_lt hlt).mono fun _ hk ↦
          (EReal.coe_lt_coe_iff.mp hk).le
      · intro h; by_contra hnot
        obtain ⟨y, hy1, hy2⟩ := EReal.exists_between_coe_real (not_le.mp hnot)
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy1))
        have hle := Filter.limsup_le_of_le (h := (h N).mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk)
        have hy_le : ((nu (upAlpha' α ε) + 1 / ((N : ℝ) + 1) : ℝ) : EReal) ≤ (y : EReal) :=
          EReal.coe_le_coe_iff.mpr (by linarith)
        exact absurd (hle.trans hy_le) (not_le.mpr hy2)
    exact heq ▸ MeasurableSet.iInter fun N ↦ measurableSet_goodUpperRate _
  have hπ : Measurable (fun (ω : ℕ → TaggedMmmState) (k : ℕ) ↦ mmmUntag k (ω k)) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_mmmUntag k).comp (measurable_pi_apply k)
  refine (eqTbd_tagged_limsup α hα hμ β hβ₁ hε).congr fun f ↦ ?_
  rw [← taggedMmmLaw_map_mmmUntag β μ α ε f, map_measureReal_apply hπ hmeas_E]; rfl

/-- `Eq:main2` for `MMM`: for every `0 < α' < α`, `β < 1`, and any initial fitness `f : ℝ`,
almost surely `∀ᶠ t in atTop, Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) ≤ nu α'`. -/
theorem eqMain2_mmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {α' : ℝ}
    (hα'_pos : 0 < α') (hα' : α' < α) {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L)
    (β : unitInterval) (hβ₁ : (β : ℝ) < 1) (f : ℝ) :
    ∀ᵐ ω ∂(mmmLaw β μ f),
      ∀ᶠ t : ℕ in atTop, Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) ≤ nu α' := by
  let α'' : ℝ := (α' + α) / 2
  have hα'α'' : α' < α'' := by dsimp [α'']; linarith
  have hα''α : α'' < α := by dsimp [α'']; linarith
  have hα''_pos : 0 < α'' := hα'_pos.trans hα'α''
  let ε : ℝ := (α / α'' - 1) / 3
  have hε : 0 < ε := by
    have : 1 < α / α'' := (one_lt_div hα''_pos).mpr hα''α
    dsimp [ε]; linarith
  have hα_eq : upAlpha' α ε = α'' := by
    rw [upAlpha'_apply]
    have h13 : 1 + 3 * ε = α / α'' := by dsimp [ε]; ring
    rw [h13, div_div_cancel₀ hα.ne']
  have hm_compl : (mmmLaw β μ f).real (GoodUpperRate (nu α'))ᶜ = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    have htbd := eqTbd_mmm α hα hμ β hβ₁ hε hα'_pos (hα_eq ▸ hα'α'')
    have hev_p : ∀ᶠ f_δ : ℝ in atTop,
        1 - δ ≤ (markovChainLaw (Measure.dirac (mmmUntag 0 (tildeInit α ε f_δ)))
          (mmmStepKernel β μ)).real (GoodUpperRate (nu α')) :=
      htbd.eventually (le_mem_nhds (by linarith))
    have hexp_pos : 0 < upChi α'' (timeLag α'' - 1) / α :=
      div_pos (upChi_pos α'' _) hα
    have hev_gam : ∀ᶠ f_δ : ℝ in atTop,
        max f 0 ≤ upGamma α α'' (upDelta α ε) f_δ (upNHat α ε) (timeLag α'' - 1) := by
      have hlim := tendsto_rpow_atTop hexp_pos
      refine (hlim.eventually_ge_atTop (max f 0)).mono fun f_δ hf_δ ↦ ?_
      simpa only [upGamma_apply, ← hα_eq, upKappa_upNHat] using hf_δ
    obtain ⟨f_δ, hgam, hp⟩ := (hev_gam.and hev_p).exists
    have hdom : PopDom [(f, false)] (mmmUntag 0 (tildeInit α ε f_δ)) := by
      refine popDom_trans (popDom_singleton_le (le_max_left f 0)) ?_
      exact popDom_singleton_of_mem (le_max_right f 0) (mem_mmmUntag_zero_tildeInit_last α ε f_δ)
        (hα_eq ▸ hgam)
    have hmono := mmmLaw_real_le_markovChainLaw_of_popDom_of_mono β μ f hdom
      (measurableSet_goodUpperRate (nu α')).compl (measurableSet_goodUpperRate (nu α')).compl
      fun hd h1 h2 ↦ h1 (goodUpperRate_anti_of_popDom (nu_pos hα'_pos) hd h2)
    have hcompl_rhs : (markovChainLaw (Measure.dirac (mmmUntag 0 (tildeInit α ε f_δ)))
          (mmmStepKernel β μ)).real (GoodUpperRate (nu α'))ᶜ ≤ δ := by
      rw [probReal_compl_eq_one_sub (measurableSet_goodUpperRate (nu α'))]; linarith
    exact hmono.trans hcompl_rhs
  exact ae_iff.mpr ((measureReal_eq_zero_iff).mp hm_compl)

/-- `Eq:main2` for `FMM`: for every `0 < α' < α`, `β < 1`, and any initial fitness `f : ℝ`,
almost surely `∀ᶠ t in atTop, Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) ≤ nu α'`. -/
theorem eqMain2_fmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {α' : ℝ}
    (hα'_pos : 0 < α') (hα' : α' < α) {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L)
    (β : unitInterval) (hβ₁ : (β : ℝ) < 1) (f : ℝ) :
    ∀ᵐ ω ∂(fmmLaw β μ f),
      ∀ᶠ t : ℕ in atTop, Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) ≤ nu α' := by
  have hm_mmm : (mmmLaw β μ f).real (GoodUpperRate (nu α'))ᶜ = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (eqMain2_mmm α hα hα'_pos hα' hμ β hβ₁ f)
  have hm_fmm : (fmmLaw β μ f).real (GoodUpperRate (nu α'))ᶜ = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    have hle := fmmLaw_real_le_mmmLaw_of_mono β μ f (measurableSet_goodUpperRate (nu α')).compl
      (measurableSet_goodUpperRate (nu α')).compl
      fun hd h1 h2 ↦ h1 (goodUpperRate_anti_of_popDom (nu_pos hα'_pos) hd h2)
    linarith
  exact ae_iff.mpr ((measureReal_eq_zero_iff).mp hm_fmm)

/-- `Eq:main2` (`EReal` `limsup` form) for `MMM`. -/
theorem eqMain2_mmm_limsup {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {α' : ℝ} (hα'_pos : 0 < α') (hα' : α' < α) {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₁ : (β : ℝ) < 1) (f : ℝ) :
    ∀ᵐ ω ∂(mmmLaw β μ f),
      Filter.limsup
        (fun t : ℕ ↦ ((Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) : ℝ) : EReal)) atTop ≤
        (nu α' : EReal) :=
  (eqMain2_mmm α hα hα'_pos hα' hμ β hβ₁ f).mono fun _ hω ↦
    Filter.limsup_le_of_le (h := hω.mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht)

/-- `Eq:main2` (`EReal` `limsup` form) for `FMM`. -/
theorem eqMain2_fmm_limsup {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {α' : ℝ} (hα'_pos : 0 < α') (hα' : α' < α) {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₁ : (β : ℝ) < 1) (f : ℝ) :
    ∀ᵐ ω ∂(fmmLaw β μ f),
      Filter.limsup
        (fun t : ℕ ↦ ((Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) : ℝ) : EReal)) atTop ≤
        (nu α' : EReal) :=
  (eqMain2_fmm α hα hα'_pos hα' hμ β hβ₁ f).mono fun _ hω ↦
    Filter.limsup_le_of_le (h := hω.mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht)

end MainUpperBounds

end Papers.arxiv_2212_02631

end
