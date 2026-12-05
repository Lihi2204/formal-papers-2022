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

public import Papers.arxiv_2212_02631.LowerBoundSetup
public import Papers.arxiv_2212_02631.NuAndRecursion

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Lower Bound for `FMM` and `MMM` (`Th:mainlow`, `Eq:mainl`, and `Eq:main1`)

Formalizes the lower-bound fitness/count thresholds `lowW`, `lowN`, and `lowU`, the uniform
probability lower bound `Th:mainlow` for both `FMM` and `MMM` (`thMainlow_fmm`, `thMainlow_mmm`),
the large-initial-fitness asymptotic double-logarithmic lower bound `Eq:mainl` (`eqMainl_fmm`,
`eqMainl_mmm`), and the conditional almost-sure lower bound on survival `Eq:main1` (`eqMain1_fmm`,
`eqMain1_mmm`, and their `EReal` `liminf` forms `eqMain1_fmm_liminf`, `eqMain1_mmm_liminf`) from
`arXiv:2212.02631` (`fre_arxiv.tex`) under standard Lean axioms.

## Main declarations

- **Threshold sequences**: `lowW`, `lowN`, `lowU`.
- **`Th:mainlow`**: `thMainlow_fmm`, `thMainlow_mmm`.
- **`Eq:mainl` and `Eq:main1`**: `eqMainl_fmm`, `eqMainl_mmm`, `eqMain1_fmm`, `eqMain1_mmm`,
  `eqMain1_fmm_liminf`, `eqMain1_mmm_liminf`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2212_02631

open TauCeti.Probability (markovChainLaw)

/-! ### 1. Lower-Bound Thresholds and Deterministic Core (`Th:mainlow`) -/

section Thresholds

/-- Fitness threshold `w_i` used in the lower-bound proof (`w_0 = f`,
`w_i = f ^ ((1 - ε) * χ'_i / α)` for `i ≥ 1` with `α' = α / (1 - 2 * ε)`). -/
def lowW (α ε f : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then f
  else f ^ ((1 - ε) * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α)

/-- Definitional unfolding of `lowW`. -/
theorem lowW_def :
    lowW = fun α ε f i ↦
      if i = 0 then f
      else f ^ ((1 - ε) * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α) := by
  rfl

/-- Pointwise evaluation of `lowW`. -/
@[simp, grind =]
theorem lowW_apply (α ε f : ℝ) (i : ℕ) :
    lowW α ε f i =
      if i = 0 then f
      else f ^ ((1 - ε) * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α) := by
  rfl

/-- At `i = 0`, `lowW α ε f 0 = f`. -/
theorem lowW_zero (α ε f : ℝ) : lowW α ε f 0 = f := by
  rw [lowW_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- For `1 ≤ i`, `lowW α ε f i = f ^ ((1 - ε) * χ'_i / α)`. -/
theorem lowW_of_pos (α ε f : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    lowW α ε f i =
      f ^ ((1 - ε) * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α) := by
  rw [lowW_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Lineage count growth threshold `n_i` (`n_0 = f ^ (1 / 2)`,
`n_i = f ^ ((1 - 2 * ε) * χ'_i / α)` for `i ≥ 1`). -/
def lowN (α ε f : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then f ^ (1 / 2 : ℝ)
  else f ^ ((1 - 2 * ε) * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α)

/-- Definitional unfolding of `lowN`. -/
theorem lowN_def :
    lowN = fun α ε f i ↦
      if i = 0 then f ^ (1 / 2 : ℝ)
      else f ^ ((1 - 2 * ε) * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α) := by
  rfl

/-- Pointwise evaluation of `lowN`. -/
@[simp, grind =]
theorem lowN_apply (α ε f : ℝ) (i : ℕ) :
    lowN α ε f i =
      if i = 0 then f ^ (1 / 2 : ℝ)
      else f ^ ((1 - 2 * ε) * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α) := by
  rfl

/-- At `i = 0`, `lowN α ε f 0 = f ^ (1 / 2)`. -/
theorem lowN_zero (α ε f : ℝ) : lowN α ε f 0 = f ^ (1 / 2 : ℝ) := by
  rw [lowN_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- For `1 ≤ i`, `lowN α ε f i = f ^ ((1 - 2 * ε) * χ'_i / α)`. -/
theorem lowN_of_pos (α ε f : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    lowN α ε f i =
      f ^ ((1 - 2 * ε) * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α) := by
  rw [lowN_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Ratio `U_i = lowN α ε f i / lowW α ε f i`. -/
def lowU (α ε f : ℝ) (i : ℕ) : ℝ :=
  lowN α ε f i / lowW α ε f i

/-- Definitional unfolding of `lowU`. -/
theorem lowU_def : lowU = fun α ε f i ↦ lowN α ε f i / lowW α ε f i := by rfl

/-- Pointwise evaluation of `lowU`. -/
@[simp, grind =]
theorem lowU_apply (α ε f : ℝ) (i : ℕ) :
    lowU α ε f i = lowN α ε f i / lowW α ε f i := by rfl

private lemma halfSeq_pos (n : ℕ) (hn : 1 ≤ n) : 0 < (n : ℝ) / 2 := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

private lemma tendsto_halfSeq_mul_exp_neg {α' : ℝ} (hα' : 0 < α') :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / 2) * Real.exp (-nu α' * (n : ℝ))) atTop (𝓝 0) := by
  have hnu : 0 < nu α' := nu_pos hα'
  have h_real : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h_scale : Tendsto (fun n : ℕ ↦ nu α' * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hnu
  have h_comp := (h_real.comp h_scale).div_const (2 * nu α')
  simp only [Function.comp_def, pow_one, zero_div] at h_comp
  refine h_comp.congr fun n ↦ ?_
  have hnu_ne : nu α' ≠ 0 := hnu.ne'
  field_simp

private lemma half_le_chi_halfSeq {α' : ℝ} {i : ℕ} (hi : 1 ≤ i) :
    1 / 2 ≤ chi α' (fun n : ℕ ↦ (n : ℝ) / 2) i := by
  calc (1 : ℝ) / 2 ≤ (i : ℝ) / 2 := by
        have : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi
        linarith
    _ ≤ chi α' (fun n : ℕ ↦ (n : ℝ) / 2) i := le_chi_self (a := fun n : ℕ ↦ (n : ℝ) / 2) hi

private lemma lowW_pos {f : ℝ} (hf : 0 < f) (α ε : ℝ) (i : ℕ) : 0 < lowW α ε f i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa [lowW_zero] using hf
  · rw [lowW_of_pos α ε f hi]; exact Real.rpow_pos_of_pos hf _

private lemma lowN_pos {f : ℝ} (hf : 0 < f) (α ε : ℝ) (i : ℕ) : 0 < lowN α ε f i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [lowN_zero]; exact Real.rpow_pos_of_pos hf _
  · rw [lowN_of_pos α ε f hi]; exact Real.rpow_pos_of_pos hf _

private lemma lowN_lt_lowW {α ε f : ℝ} (hα : 0 < α) (hε₀ : 0 < ε) (hf : 1 < f) (i : ℕ) :
    lowN α ε f i < lowW α ε f i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [lowN_zero, lowW_zero, ← Real.rpow_one f]
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hf (by norm_num : (1 / 2 : ℝ) < 1)
  · rw [lowN_of_pos α ε f hi, lowW_of_pos α ε f hi]
    refine Real.rpow_lt_rpow_of_exponent_lt hf ?_
    have hchi := chi_pos halfSeq_pos (α / (1 - 2 * ε)) hi
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hchi) hα

private lemma lowW_one_le_of_pos {α ε f : ℝ} (hα : 0 < α) (hε₁ : ε < 1 / 2) (hf : 1 ≤ f)
    {i : ℕ} (hi : 1 ≤ i) : lowW α ε f 1 ≤ lowW α ε f i := by
  rw [lowW_of_pos α ε f le_rfl, lowW_of_pos α ε f hi]
  refine Real.rpow_le_rpow_of_exponent_le hf ?_
  have h1e : 0 ≤ 1 - ε := by linarith
  have hchi : chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) 1 ≤
      chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i := by
    rw [chi_one]; simpa only [Nat.cast_one] using half_le_chi_halfSeq hi
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hchi h1e) hα.le

private lemma lowU_eq_rpow_of_pos (α ε : ℝ) {f : ℝ} (hf : 0 < f) {i : ℕ} (hi : 1 ≤ i) :
    lowU α ε f i =
      f ^ (-ε * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α) := by
  rw [lowU_apply, lowN_of_pos α ε f hi, lowW_of_pos α ε f hi, ← Real.rpow_sub hf]
  congr 1; ring

private lemma lowU_le_lowU_one {α ε f : ℝ} (hα : 0 < α) (hε₀ : 0 < ε) (hf : 1 ≤ f)
    {i : ℕ} (hi : 1 ≤ i) : lowU α ε f i ≤ lowU α ε f 1 := by
  have hf0 : 0 < f := lt_of_lt_of_le zero_lt_one hf
  rw [lowU_eq_rpow_of_pos α ε hf0 hi, lowU_eq_rpow_of_pos α ε hf0 le_rfl]
  refine Real.rpow_le_rpow_of_exponent_le hf ?_
  have hchi : chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) 1 ≤
      chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i := by
    rw [chi_one]; simpa only [Nat.cast_one] using half_le_chi_halfSeq hi
  refine div_le_div_of_nonneg_right ?_ hα.le
  nlinarith

private lemma lowW_le_lowW_of_le {α ε : ℝ} (hα : 0 < α) (hε₁ : ε < 1 / 2)
    {f₀ f : ℝ} (hf₀ : 0 < f₀) (hf : f₀ ≤ f) (i : ℕ) :
    lowW α ε f₀ i ≤ lowW α ε f i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa [lowW_zero] using hf
  · rw [lowW_of_pos α ε f₀ hi, lowW_of_pos α ε f hi]
    have hnonneg : 0 ≤ (1 - ε) * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α :=
      div_nonneg (mul_nonneg (by linarith) (chi_nonneg (fun n hn ↦ (halfSeq_pos n hn).le) _ i))
        hα.le
    exact Real.rpow_le_rpow hf₀.le hf hnonneg

private lemma lowU_le_lowU_of_le {α ε : ℝ} (hα : 0 < α) (hε₀ : 0 < ε)
    {f₀ f : ℝ} (hf₀ : 0 < f₀) (hf : f₀ ≤ f) (i : ℕ) :
    lowU α ε f i ≤ lowU α ε f₀ i := by
  have hf_pos : 0 < f := lt_of_lt_of_le hf₀ hf
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [lowU_apply, lowN_zero, lowW_zero, lowU_apply, lowN_zero, lowW_zero]
    rw [show f ^ (1 / 2 : ℝ) / f = f ^ (-(1 / 2 : ℝ)) by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one f, ← Real.rpow_add hf_pos]; norm_num,
      show f₀ ^ (1 / 2 : ℝ) / f₀ = f₀ ^ (-(1 / 2 : ℝ)) by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one f₀, ← Real.rpow_add hf₀]; norm_num]
    exact Real.rpow_le_rpow_of_nonpos hf₀ hf (by norm_num)
  · rw [lowU_eq_rpow_of_pos α ε hf_pos hi, lowU_eq_rpow_of_pos α ε hf₀ hi]
    have hnonpos : -ε * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α ≤ 0 := by
      have hchi := chi_nonneg (fun n hn ↦ (halfSeq_pos n hn).le) (α / (1 - 2 * ε)) i
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hchi)
        hα.le
    exact Real.rpow_le_rpow_of_nonpos hf₀ hf hnonpos

private def PrefixLower (α : ℝ) (β : unitInterval) (ε f : ℝ) (T' m : ℕ) :
    Set (Π _ : Finset.Iic m, TaggedFmmState) :=
  {p | p ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ = [(f, 0)] ∧
    (∀ t : Finset.Iic m, ∀ u ∈ p t, u.2 ≤ t.1) ∧
    (∀ t : Finset.Iic m, ((p t).filter (fun u ↦ decide (u.2 == t.1))).length ≤ 1) ∧
    (∀ t : Finset.Iic m, ∀ j ≤ t.1, ∀ u ∈ p t, u.2 = j → lowW α ε f j ≤ u.1) ∧
    (∀ t : Finset.Iic m, lowW α ε f t.1 ≤ genMaxMutant t.1 (p t)) ∧
    (∀ t : Finset.Iic m, ∀ j < t.1, t.1 ≤ j + T' →
      ((1 - (β : ℝ)) * lowN α ε f j) ^ (t.1 - j) ≤ (lineageCount j (p t) : ℝ))}

private lemma measurableSet_prefixLower (α : ℝ) (β : unitInterval) (ε f : ℝ) (T' m : ℕ) :
    MeasurableSet (PrefixLower α β ε f T' m) := by
  let S1 : Set (Π _ : Finset.Iic m, TaggedFmmState) :=
    (fun p ↦ p ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩) ⁻¹' {s | s = [(f, 0)]}
  let S2 : Set (Π _ : Finset.Iic m, TaggedFmmState) :=
    ⋂ t : Finset.Iic m, (fun p ↦ p t) ⁻¹' {s | ∀ u ∈ s, u.2 ≤ t.1}
  let S3 : Set (Π _ : Finset.Iic m, TaggedFmmState) :=
    ⋂ t : Finset.Iic m, (fun p ↦ lineageCount t.1 (p t)) ⁻¹' Set.Iic 1
  let S4 : Set (Π _ : Finset.Iic m, TaggedFmmState) :=
    ⋂ t : Finset.Iic m, ⋂ j : Finset.Iic t.1,
      (fun p ↦ p t) ⁻¹' {s | ∀ u ∈ s, u.2 = j.1 → lowW α ε f j.1 ≤ u.1}
  let S5 : Set (Π _ : Finset.Iic m, TaggedFmmState) :=
    ⋂ t : Finset.Iic m, (fun p ↦ genMaxMutant t.1 (p t)) ⁻¹' Set.Ici (lowW α ε f t.1)
  let S6 : Set (Π _ : Finset.Iic m, TaggedFmmState) :=
    ⋂ t : Finset.Iic m, ⋂ j : {j : ℕ // j < t.1 ∧ t.1 ≤ j + T'},
      (fun p ↦ (lineageCount j.1 (p t) : ℝ)) ⁻¹'
        Set.Ici (((1 - (β : ℝ)) * lowN α ε f j.1) ^ (t.1 - j.1))
  have hm1 : MeasurableSet S1 :=
    (measurableSet_list_eq_singleton (f, (0 : ℕ))).preimage (measurable_pi_apply _)
  have hm2 : MeasurableSet S2 := MeasurableSet.iInter fun t ↦
    (measurableSet_forall_mem_list (measurable_snd measurableSet_Iic)).preimage
      (measurable_pi_apply t)
  have hm3 : MeasurableSet S3 := MeasurableSet.iInter fun t ↦
    ((measurable_lineageCount t.1).comp (measurable_pi_apply t)) measurableSet_Iic
  have hm4 : MeasurableSet S4 := by
    refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun j ↦ ?_
    have hm_u : MeasurableSet {u : ℝ × ℕ | u.2 = j.1 → lowW α ε f j.1 ≤ u.1} := by
      rw [show {u : ℝ × ℕ | u.2 = j.1 → lowW α ε f j.1 ≤ u.1} =
          {u : ℝ × ℕ | u.2 = j.1}ᶜ ∪ (Set.Ici (lowW α ε f j.1) ×ˢ {j.1}) by
        ext ⟨x, g⟩; simp [imp_iff_not_or]; tauto]
      exact (measurable_snd (measurableSet_singleton j.1)).compl.union
        (measurableSet_Ici.prod (measurableSet_singleton j.1))
    exact (measurableSet_forall_mem_list hm_u).preimage (measurable_pi_apply t)
  have hm5 : MeasurableSet S5 := MeasurableSet.iInter fun t ↦
    ((measurable_genMaxMutant t.1).comp (measurable_pi_apply t)) measurableSet_Ici
  have hm6 : MeasurableSet S6 := MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun j ↦
    ((Measurable.of_discrete.comp (measurable_lineageCount j.1)).comp
      (measurable_pi_apply t)) measurableSet_Ici
  have hEq : PrefixLower α β ε f T' m = S1 ∩ S2 ∩ S3 ∩ S4 ∩ S5 ∩ S6 := by
    ext p
    dsimp only [PrefixLower, S1, S2, S3, S4, S5, S6]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_Iic, Set.mem_Ici, Finset.mem_Iic, Subtype.forall, lineageCount_apply]
    exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩,
        fun t a hta u hu huj ↦ h4 t a hta u hu huj⟩, h5⟩,
        fun t ht j hjt ↦ h6 t ht j hjt.1 hjt.2⟩,
      fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ ↦ ⟨h1, h2, h3,
        fun t a hta u hu huj ↦ h4 t a hta u hu huj,
        h5, fun t ht j hjt hle ↦ h6 t ht j ⟨hjt, hle⟩⟩⟩
  exact hEq ▸ ((((hm1.inter hm2).inter hm3).inter hm4).inter hm5).inter hm6

private lemma popSize_ge_of_good {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε₁ : ε < 1 / 2)
    (β : unitInterval) {f : ℝ} (hf : 1 ≤ f) {T' : ℕ}
    (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) t < T')
    {ω : ℕ → TaggedFmmState}
    (hA : ∀ i : ℕ, ∀ k ∈ Finset.Icc 1 T',
      ((1 - (β : ℝ)) * lowN α ε f i) ^ k ≤ (lineageCount i (ω (i + k)) : ℝ)) :
    ∀ t ≥ 1,
      (1 - (β : ℝ)) ^ t *
          f ^ (chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) t) ≤
        (popSize (fmmUntag t (ω t)) : ℝ) := by
  intro t ht
  let α' := α / (1 - 2 * ε)
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
  let i := maxIndex α' a t
  have hi_lt : i < t := maxIndex_lt ht
  have hgap : t - i < T' := hT' t ht
  have hk_mem : t - i ∈ Finset.Icc 1 T' := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcount := hA i (t - i) hk_mem
  rw [Nat.add_sub_cancel' hi_lt.le] at hcount
  have hpop : (lineageCount i (ω t) : ℝ) ≤ (popSize (fmmUntag t (ω t)) : ℝ) := by
    exact_mod_cast (lineageCount_le_length i (ω t)).trans (popSize_fmmUntag t (ω t)).symm.le
  refine le_trans ?_ (hcount.trans hpop)
  have h1β₀ : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr β.2.2
  have h1β₁ : 1 - (β : ℝ) ≤ 1 := sub_le_self _ (unitInterval.nonneg β)
  have hpow_le : (1 - (β : ℝ)) ^ t ≤ (1 - (β : ℝ)) ^ (t - i) :=
    pow_le_pow_of_le_one h1β₀ h1β₁ (Nat.sub_le t i)
  have htchi := tildeChiNat_maxIndex (α := α') (a := a) ht
  rcases Nat.eq_zero_or_pos i with hi0 | hi_pos
  · change tildeChiNat α' a i t = chi α' a t at htchi
    rw [hi0, tildeChiNat_zero] at htchi
    rw [hi0, tsub_zero, lowN_zero, mul_pow, ← Real.rpow_natCast (f ^ (1 / 2 : ℝ)) t,
      ← Real.rpow_mul (zero_le_one.trans hf)]
    have hexp : (1 / 2 : ℝ) * (t : ℝ) = chi α' a t := by rw [← htchi]; dsimp [a]; ring
    rw [hexp]
  · change tildeChiNat α' a i t = chi α' a t at htchi
    rw [tildeChiNat_of_pos α' a hi_pos t] at htchi
    have hlowN : lowN α ε f i = f ^ (chi α' a i / α') := by
      change lowN α ε f i = f ^ (chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / α')
      rw [lowN_of_pos α ε f hi_pos]
      congr 1
      have h12 : 1 - 2 * ε ≠ 0 := by linarith
      dsimp [α']; field_simp [hα.ne', h12]
    rw [hlowN, mul_pow, ← Real.rpow_natCast (f ^ (chi α' a i / α')) (t - i),
      ← Real.rpow_mul (zero_le_one.trans hf)]
    have hexp : chi α' a i / α' * ((t - i : ℕ) : ℝ) = chi α' a t := by
      rw [← htchi, Nat.cast_sub hi_lt.le]; ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (zero_le_one.trans hf) _)

private lemma totalFitness_ge_of_mem_prefixLower {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) (β : unitInterval) {f : ℝ} (hf : 1 ≤ f) {T' : ℕ}
    (hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) t < T')
    {i : ℕ} (hi : 1 ≤ i) {p : Π _ : Finset.Iic (i - 1), TaggedFmmState}
    (hp : p ∈ PrefixLower α β ε f T' (i - 1)) :
    (1 - (β : ℝ)) ^ i * f ^ (chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i) ≤
      ((p ⟨i - 1, Finset.mem_Iic.2 le_rfl⟩).map (fun u ↦ max u.1 0)).sum := by
  let α' := α / (1 - 2 * ε)
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
  let s := p ⟨i - 1, Finset.mem_Iic.2 le_rfl⟩
  rw [← totalFitness_fmmUntag (i - 1) s]
  have h1β₀ : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr β.2.2
  have h1β₁ : 1 - (β : ℝ) ≤ 1 := sub_le_self _ (unitInterval.nonneg β)
  have hf₀ : 0 < f := lt_of_lt_of_le zero_lt_one hf
  have hmul_le : ∀ j ≤ i - 1, (lineageCount j s : ℝ) * lowW α ε f j ≤
      totalFitness (fmmUntag (i - 1) s) := fun j hj ↦
    lineageCount_mul_le_totalFitness_of_forall_le fun u hu huj ↦
      hp.2.2.2.1 ⟨i - 1, Finset.mem_Iic.2 le_rfl⟩ j hj u hu huj
  rcases Nat.eq_or_lt_of_le hi with rfl | hi2
  · have hs0 : s = [(f, 0)] := hp.1
    rw [totalFitness_fmmUntag, hs0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      max_eq_left (zero_le_one.trans hf), pow_one]
    rw [show chi α' a 1 = (1 / 2 : ℝ) by rw [chi_one]; simp [a]]
    have hrpow : f ^ (1 / 2 : ℝ) ≤ f := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hf (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hf₀.le _) h1β₁).trans hrpow
  · let j := maxIndex α' a i
    have hj_lt : j < i := maxIndex_lt hi
    have hgap : i - j < T' := hT' i hi
    have htchi := tildeChiNat_maxIndex (α := α') (a := a) hi
    rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
    · rw [hj0, tsub_zero] at hgap
      have hline := hp.2.2.2.2.2 ⟨i - 1, Finset.mem_Iic.2 le_rfl⟩ 0 (by change 0 < i - 1; omega)
        (by change i - 1 ≤ 0 + T'; omega)
      have hfit := (mul_le_mul_of_nonneg_right hline (lowW_pos hf₀ α ε 0).le).trans
        (hmul_le 0 (Nat.zero_le _))
      refine le_trans ?_ hfit
      change tildeChiNat α' a j i = chi α' a i at htchi
      rw [hj0, tildeChiNat_zero] at htchi
      rw [tsub_zero, lowN_zero, lowW_zero, mul_pow,
        ← Real.rpow_natCast (f ^ (1 / 2 : ℝ)) (i - 1),
        ← Real.rpow_mul hf₀.le, mul_assoc, ← Real.rpow_add_one hf₀.ne']
      have hpow_le : (1 - (β : ℝ)) ^ i ≤ (1 - (β : ℝ)) ^ (i - 1) :=
        pow_le_pow_of_le_one h1β₀ h1β₁ (Nat.sub_le i 1)
      have hexp : chi α' a i ≤ 1 / 2 * ((i - 1 : ℕ) : ℝ) + 1 := by
        rw [← htchi, Nat.cast_sub hi]; dsimp [a]; linarith
      exact mul_le_mul hpow_le (Real.rpow_le_rpow_of_exponent_le hf hexp)
        (Real.rpow_nonneg hf₀.le _) (pow_nonneg h1β₀ _)
    · change tildeChiNat α' a j i = chi α' a i at htchi
      rw [tildeChiNat_of_pos α' a hj_pos i] at htchi
      rcases Nat.eq_or_lt_of_le (show j ≤ i - 1 by omega) with hj_eq | hj_lt'
      · have hcount_pos : 1 ≤ lineageCount (i - 1) s := by
          have hgen_pos : 0 < genMaxMutant (i - 1) s :=
            (lowW_pos hf₀ α ε (i - 1)).trans_le (hp.2.2.2.2.1 ⟨i - 1, Finset.mem_Iic.2 le_rfl⟩)
          have hs_filt :=
            filter_eq_singleton_genMaxMutant (hp.2.2.1 ⟨i - 1, Finset.mem_Iic.2 le_rfl⟩) hgen_pos
          rw [lineageCount_apply, hs_filt, List.length_singleton]
        have hfit : lowW α ε f (i - 1) ≤ totalFitness (fmmUntag (i - 1) s) := by
          have h1 : (1 : ℝ) ≤ (lineageCount (i - 1) s : ℝ) := by exact_mod_cast hcount_pos
          calc lowW α ε f (i - 1) = (1 : ℝ) * lowW α ε f (i - 1) := (one_mul _).symm
            _ ≤ (lineageCount (i - 1) s : ℝ) * lowW α ε f (i - 1) :=
                mul_le_mul_of_nonneg_right h1 (lowW_pos hf₀ α ε (i - 1)).le
            _ ≤ totalFitness (fmmUntag (i - 1) s) := hmul_le (i - 1) le_rfl
        refine le_trans ?_ hfit
        rw [lowW_of_pos α ε f (by omega : 1 ≤ i - 1)]
        have h1β_pow : (1 - (β : ℝ)) ^ i ≤ 1 := pow_le_one₀ h1β₀ h1β₁
        have hchi_eq : chi α' a i = (1 - 2 * ε) * chi α' a (i - 1) / α := by
          rw [← htchi, hj_eq, Nat.cast_sub hi]
          have h12 : 1 - 2 * ε ≠ 0 := by linarith
          dsimp [α']; field_simp; ring
        have hexp : chi α' a i ≤ (1 - ε) * chi α' a (i - 1) / α := by
          rw [hchi_eq]
          have hchi_nn : 0 ≤ chi α' a (i - 1) :=
            chi_nonneg (fun n hn ↦ (halfSeq_pos n hn).le) _ _
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hchi_nn)
            hα.le
        exact (mul_le_of_le_one_left (Real.rpow_nonneg hf₀.le _) h1β_pow).trans
          (Real.rpow_le_rpow_of_exponent_le hf hexp)
      · have hline := hp.2.2.2.2.2 ⟨i - 1, Finset.mem_Iic.2 le_rfl⟩ j
          (by change j < i - 1; exact hj_lt') (by change i - 1 ≤ j + T'; omega)
        have hfit := (mul_le_mul_of_nonneg_right hline (lowW_pos hf₀ α ε j).le).trans
          (hmul_le j hj_lt'.le)
        refine le_trans ?_ hfit
        have hpow_le : (1 - (β : ℝ)) ^ i ≤ (1 - (β : ℝ)) ^ (i - 1 - j) :=
          pow_le_pow_of_le_one h1β₀ h1β₁ (by omega)
        have hlowN_eq : lowN α ε f j = f ^ (chi α' a j / α') := by
          change lowN α ε f j =
            f ^ (chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) j / α')
          rw [lowN_of_pos α ε f hj_pos]
          congr 1
          have h12 : 1 - 2 * ε ≠ 0 := by linarith
          dsimp [α']; field_simp [hα.ne', h12]
        have hlowW_ge : lowN α ε f j ≤ lowW α ε f j := by
          rcases eq_or_lt_of_le hf with rfl | hf1
          · rw [lowN_of_pos _ _ _ hj_pos, lowW_of_pos _ _ _ hj_pos,
              Real.one_rpow, Real.one_rpow]
          · exact (lowN_lt_lowW hα hε₀ hf1 j).le
        calc (1 - (β : ℝ)) ^ i * f ^ (chi α' a i)
            ≤ (1 - (β : ℝ)) ^ (i - 1 - j) * f ^ (chi α' a i) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hf₀.le _)
          _ = (1 - (β : ℝ)) ^ (i - 1 - j) * ((lowN α ε f j) ^ (i - 1 - j) * lowN α ε f j) := by
              congr 1
              rw [hlowN_eq, ← Real.rpow_natCast (f ^ (chi α' a j / α')) (i - 1 - j),
                ← Real.rpow_mul hf₀.le, ← Real.rpow_add hf₀]
              congr 1
              rw [← htchi, Nat.cast_sub (by omega : j ≤ i - 1), Nat.cast_sub hi]
              ring
          _ = ((1 - (β : ℝ)) * lowN α ε f j) ^ (i - 1 - j) * lowN α ε f j := by
              rw [mul_pow, mul_assoc]
          _ ≤ ((1 - (β : ℝ)) * lowN α ε f j) ^ (i - 1 - j) * lowW α ε f j :=
              mul_le_mul_of_nonneg_left hlowW_ge
                (pow_nonneg (mul_nonneg h1β₀ (lowN_pos hf₀ α ε j).le) _)

private def lowTerm (α : ℝ) (β : unitInterval) (ε f : ℝ) (T' i : ℕ) : ℝ :=
  (T' : ℝ) * (1 - lowU α ε f i) ^ (-2 : ℝ) / ((1 - (β : ℝ)) * lowW α ε f i - 1) +
    if i = 0 then 0
    else Real.exp (-(β : ℝ) * (1 - (β : ℝ)) ^ i *
      f ^ (ε * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / 2))

private lemma validAll_prefix_mem_prefixLower (α ε : ℝ) (β : unitInterval) {f : ℝ} (hf₀ : 0 < f)
    (T' m : ℕ) {ω : ℕ → TaggedFmmState}
    (h0 : ω 0 = [(f, 0)])
    (hV : ∀ t : ℕ, (∀ u ∈ ω t, u.2 ≤ t) ∧
      ((ω t).filter (fun u ↦ decide (u.2 == t))).length ≤ 1)
    (hInh : ∀ t : ℕ, ∀ u ∈ ω (t + 1), u.2 ≤ t → ∃ v ∈ ω t, v.2 = u.2 ∧ u.1 = v.1)
    (hB : ∀ t ≤ m, lowW α ε f t ≤ genMaxMutant t (ω t))
    (hA : ∀ t ≤ m, ∀ j < t, t ≤ j + T' →
      ((1 - (β : ℝ)) * lowN α ε f j) ^ (t - j) ≤ (lineageCount j (ω t) : ℝ)) :
    Preorder.frestrictLe m ω ∈ PrefixLower α β ε f T' m := by
  refine ⟨h0, fun t ↦ (hV t.1).1, fun t ↦ (hV t.1).2, ?_,
    fun t ↦ hB t.1 (Finset.mem_Iic.1 t.2),
    fun t j hjt hle ↦ hA t.1 (Finset.mem_Iic.1 t.2) j hjt hle⟩
  have hfit : ∀ t ≤ m, ∀ j ≤ t, ∀ u ∈ ω t, u.2 = j → lowW α ε f j ≤ u.1 := by
    intro t
    induction t with
    | zero =>
      intro _ j hj u hu huj
      rw [h0, List.mem_singleton] at hu
      subst hu
      obtain rfl : j = 0 := by omega
      rw [lowW_zero]
    | succ t ih =>
      intro htm j hj u hu huj
      rcases Nat.eq_or_lt_of_le ((hV (t + 1)).1 u hu) with hu_eq | hu_lt
      · obtain rfl : j = t + 1 := huj.symm.trans hu_eq
        have hw_pos : 0 < lowW α ε f (t + 1) := lowW_pos hf₀ α ε (t + 1)
        have hgen_pos : 0 < genMaxMutant (t + 1) (ω (t + 1)) :=
          hw_pos.trans_le (hB (t + 1) htm)
        have hs_filt := filter_eq_singleton_genMaxMutant (hV (t + 1)).2 hgen_pos
        have hum : u ∈ [(genMaxMutant (t + 1) (ω (t + 1)), t + 1)] :=
          hs_filt ▸ List.mem_filter.mpr ⟨hu, by simp [hu_eq]⟩
        rw [List.mem_singleton] at hum
        have h1 : u.1 = genMaxMutant (t + 1) (ω (t + 1)) := congrArg Prod.fst hum
        exact h1 ▸ hB (t + 1) htm
      · have hu_le : u.2 ≤ t := by omega
        obtain ⟨v, hv, hvu2, hvu1⟩ := hInh t u hu hu_le
        rw [hvu1]
        exact ih (Nat.le_of_succ_le htm) j (huj ▸ hvu2 ▸ hu_le) v hv (hvu2.trans huj)
  intro t
  exact hfit t.1 (Finset.mem_Iic.1 t.2)

private lemma low_exp_alg (α ε c : ℝ) (hα : α ≠ 0) (hε : 1 - ε ≠ 0) :
    -(1 - ε / 2) * c = ((1 - ε) * c / α) * (-α * (1 + ε / (2 - 2 * ε))) := by
  have h2 : 2 - 2 * ε ≠ 0 := fun h ↦ hε (by linarith)
  field_simp; ring

private lemma taggedFmmLaw_badB_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) (β : unitInterval) (hβ₁ : (β : ℝ) < 1) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {f R₁ : ℝ} (hf1 : 1 < f) {T' : ℕ}
    (hT' : ∀ t : ℕ, 1 ≤ t →
      t - maxIndex (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) t < T')
    (hR₁ : ∀ b : ℝ, R₁ ≤ b → b ^ (-α * (1 + ε / (2 - 2 * ε))) ≤ μ.real (Set.Ioi b))
    {i : ℕ} (hi : 1 ≤ i) (hw_R1 : R₁ ≤ lowW α ε f i) :
    (taggedFmmLaw β μ f).real
        (Preorder.frestrictLe (i - 1) ⁻¹' PrefixLower α β ε f T' (i - 1) ∩
          {ω : ℕ → TaggedFmmState | lowW α ε f i ≤ genMaxMutant i (ω i)}ᶜ) ≤
      Real.exp (-(β : ℝ) * (1 - (β : ℝ)) ^ i *
        f ^ (ε * chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) i / 2)) := by
  let α' := α / (1 - 2 * ε)
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
  have hf0 : 0 < f := zero_lt_one.trans hf1
  let B_mut : Set (ℕ → TaggedFmmState) := {η | genMaxMutant i (η 1) < lowW α ε f i}
  have hB_mut : MeasurableSet B_mut :=
    ((measurable_genMaxMutant i).comp (measurable_pi_apply 1)) measurableSet_Iio
  have hBadB_eq :
      Preorder.frestrictLe (i - 1) ⁻¹' PrefixLower α β ε f T' (i - 1) ∩
          {ω : ℕ → TaggedFmmState | lowW α ε f i ≤ genMaxMutant i (ω i)}ᶜ =
        Preorder.frestrictLe (i - 1) ⁻¹' PrefixLower α β ε f T' (i - 1) ∩
          shiftPath (i - 1) ⁻¹' B_mut := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_le, B_mut, shiftPath_apply, Nat.sub_add_cancel hi]
  rw [hBadB_eq, taggedFmmLaw_apply]
  refine inhomMarkovChainLaw_real_prefix_inter_shift_le_const (Measure.dirac [(f, 0)])
    (taggedFmmKernel β μ) (i - 1) (measurableSet_prefixLower α β ε f T' (i - 1)) hB_mut
    (Real.exp_pos _).le fun p hp ↦ ?_
  let s := p ⟨i - 1, Finset.mem_Iic.2 le_rfl⟩
  let Q_step := inhomMarkovChainLaw (Measure.dirac s)
    (fun k ↦ taggedFmmKernel β μ ((i - 1) + k))
  have hQ_eval1 : Q_step.map (fun η ↦ η 1) = taggedFmmKernel β μ (i - 1) s := by
    dsimp only [Q_step]
    rw [inhomMarkovChainLaw_map_eval, inhomMarginal_succ, inhomMarginal_zero,
      Measure.dirac_bind (Kernel.measurable _), add_zero]
  have hsub_compl : B_mut ⊆ (fun η : ℕ → TaggedFmmState ↦ η 1) ⁻¹'
      {s' : TaggedFmmState | lowW α ε f i < genMaxMutant i s'}ᶜ := fun η hη ↦ by
    simp only [B_mut, Set.mem_ofPred_eq] at hη
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]; exact hη.le
  have htail_one : (taggedFmmKernel β μ (i - 1) s).real
        {s' : TaggedFmmState | lowW α ε f i < genMaxMutant i s'}ᶜ =
      Real.exp (-((β : ℝ) * (s.map (fun u ↦ max u.1 0)).sum *
        μ.real (Set.Ioi (lowW α ε f i)))) := by
    rw [show {s' : TaggedFmmState | lowW α ε f i < genMaxMutant i s'} =
        genMaxMutant i ⁻¹' Set.Ioi (lowW α ε f i) from rfl,
      probReal_compl_eq_one_sub (measurable_genMaxMutant i measurableSet_Ioi)]
    have htail_i := taggedFmmKernel_real_lt_genMaxMutant β μ s (i - 1)
      (lowW_pos hf0 α ε i).le
    rw [Nat.sub_add_cancel hi] at htail_i
    change 1 - (taggedFmmKernel β μ (i - 1) s).real
      {s' : TaggedFmmState | lowW α ε f i < genMaxMutant i s'} = _
    linarith only [htail_i]
  have hG_rpow : f ^ (-(1 - ε / 2) * chi α' a i) =
      (lowW α ε f i) ^ (-α * (1 + ε / (2 - 2 * ε))) := by
    rw [lowW_of_pos α ε f hi, ← Real.rpow_mul hf0.le]
    exact congrArg (f ^ ·) (low_exp_alg α ε (chi α' a i) hα.ne' (by linarith only [hε₁]))
  have hs_fit := totalFitness_ge_of_mem_prefixLower hα hε₀ hε₁ β hf1.le hT' hi hp
  have hprod_le : (β : ℝ) * (1 - (β : ℝ)) ^ i * f ^ (ε * chi α' a i / 2) ≤
      (β : ℝ) * (s.map (fun u ↦ max u.1 0)).sum * μ.real (Set.Ioi (lowW α ε f i)) := by
    have hmul_eq : (β : ℝ) * (1 - (β : ℝ)) ^ i * f ^ (ε * chi α' a i / 2) =
        (β : ℝ) * ((1 - (β : ℝ)) ^ i * f ^ (chi α' a i)) * f ^ (-(1 - ε / 2) * chi α' a i) := by
      rw [mul_assoc (β : ℝ), mul_assoc (β : ℝ), mul_assoc ((1 - (β : ℝ)) ^ i),
        ← Real.rpow_add hf0]
      congr 3; ring
    rw [hmul_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs_fit (unitInterval.nonneg β))
      (hG_rpow ▸ hR₁ _ hw_R1) (Real.rpow_nonneg hf0.le _)
      (mul_nonneg (unitInterval.nonneg β)
        ((mul_nonneg (pow_nonneg (sub_nonneg.mpr hβ₁.le) _)
          (Real.rpow_nonneg hf0.le _)).trans hs_fit))
  calc Q_step.real B_mut
      ≤ Q_step.real ((fun η : ℕ → TaggedFmmState ↦ η 1) ⁻¹'
          {s' : TaggedFmmState | lowW α ε f i < genMaxMutant i s'}ᶜ) :=
        measureReal_mono hsub_compl
    _ = (taggedFmmKernel β μ (i - 1) s).real
          {s' : TaggedFmmState | lowW α ε f i < genMaxMutant i s'}ᶜ := by
        rw [← map_measureReal_apply (measurable_pi_apply 1)
          (measurable_genMaxMutant i measurableSet_Ioi).compl, hQ_eval1]
    _ = Real.exp (-((β : ℝ) * (s.map (fun u ↦ max u.1 0)).sum *
          μ.real (Set.Ioi (lowW α ε f i)))) := htail_one
    _ ≤ Real.exp (-(β : ℝ) * (1 - (β : ℝ)) ^ i * f ^ (ε * chi α' a i / 2)) :=
        Real.exp_le_exp.mpr (by linarith only [hprod_le])

private lemma lowTerm_props {α : ℝ} (hα : 0 < α) (β : unitInterval) (hβ₀ : 0 < (β : ℝ))
    (hβ₁ : (β : ℝ) < 1) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (T' : ℕ) {f₀ f : ℝ}
    (hf₀_1 : 1 < f₀) (hf : f₀ ≤ f) (hf_pow : (2 / (1 - (β : ℝ))) ^ (4 / ε) ≤ f)
    (hcrit₀ : ∀ i : ℕ, 2 ≤ (1 - (β : ℝ)) * lowW α ε f₀ i)
    (hcrit : ∀ i : ℕ, 2 ≤ (1 - (β : ℝ)) * lowW α ε f i)
    (hu_half₀ : ∀ i : ℕ, lowU α ε f₀ i ≤ 1 / 2)
    (hu_half : ∀ i : ℕ, lowU α ε f i ≤ 1 / 2) :
    (∀ i : ℕ, 0 ≤ lowTerm α β ε f T' i) ∧
    (∀ i : ℕ, lowTerm α β ε f T' i ≤ lowTerm α β ε f₀ T' i) ∧
    Summable (lowTerm α β ε f T') := by
  let α' := α / (1 - 2 * ε)
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
  have h1β : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ₁
  have hf₀_pos : 0 < f₀ := zero_lt_one.trans hf₀_1
  have hf1 : 1 < f := hf₀_1.trans_le hf
  have hf0 : 0 < f := zero_lt_one.trans hf1
  have hnonneg : ∀ i : ℕ, 0 ≤ lowTerm α β ε f T' i := fun i ↦ by
    have h1u : 0 < 1 - lowU α ε f i := by linarith only [hu_half i]
    have hw1 : 1 ≤ (1 - (β : ℝ)) * lowW α ε f i - 1 := by linarith only [hcrit i]
    dsimp only [lowTerm]
    split_ifs <;> positivity
  have hmono : ∀ i : ℕ, lowTerm α β ε f T' i ≤ lowTerm α β ε f₀ T' i := fun i ↦ by
    have h1u_f : 0 < 1 - lowU α ε f i := by linarith only [hu_half i]
    have h1u_0 : 0 < 1 - lowU α ε f₀ i := by linarith only [hu_half₀ i]
    have h1u_le : 1 - lowU α ε f₀ i ≤ 1 - lowU α ε f i :=
      sub_le_sub_left (lowU_le_lowU_of_le hα hε₀ hf₀_pos hf i) 1
    have hrpow : (1 - lowU α ε f i) ^ (-2 : ℝ) ≤ (1 - lowU α ε f₀ i) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1u_f.le,
        Real.rpow_neg h1u_0.le, Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (sq_pos_of_pos h1u_0) (by nlinarith only [h1u_0, h1u_le])
    have hw_0 : 1 ≤ (1 - (β : ℝ)) * lowW α ε f₀ i - 1 := by linarith only [hcrit₀ i]
    have hw_le : (1 - (β : ℝ)) * lowW α ε f₀ i - 1 ≤ (1 - (β : ℝ)) * lowW α ε f i - 1 := by
      have := lowW_le_lowW_of_le hα hε₁ hf₀_pos hf i; nlinarith only [h1β, this]
    have hterm1 : (T' : ℝ) * (1 - lowU α ε f i) ^ (-2 : ℝ) /
          ((1 - (β : ℝ)) * lowW α ε f i - 1) ≤
        (T' : ℝ) * (1 - lowU α ε f₀ i) ^ (-2 : ℝ) /
          ((1 - (β : ℝ)) * lowW α ε f₀ i - 1) := by gcongr
    refine add_le_add hterm1 ?_
    split_ifs
    · exact le_rfl
    · refine Real.exp_le_exp.mpr ?_
      have hchi_nn : 0 ≤ ε * chi α' a i / 2 :=
        div_nonneg (mul_nonneg hε₀.le (chi_nonneg (fun n hn ↦ (halfSeq_pos n hn).le) _ i))
          zero_le_two
      have hfp : f₀ ^ (ε * chi α' a i / 2) ≤ f ^ (ε * chi α' a i / 2) :=
        Real.rpow_le_rpow hf₀_pos.le hf hchi_nn
      have hcoef : 0 ≤ (β : ℝ) * (1 - (β : ℝ)) ^ i :=
        mul_nonneg (unitInterval.nonneg β) (pow_nonneg h1β.le _)
      nlinarith only [hfp, hcoef]
  refine ⟨hnonneg, hmono, ?_⟩
  let r₁ : ℝ := (f ^ ((1 - ε) / (2 * α)))⁻¹
  have hr₁_gt : 1 < f ^ ((1 - ε) / (2 * α)) :=
    Real.one_lt_rpow hf1 (div_pos (by linarith only [hε₁]) (by positivity))
  let r₂ : ℝ := Real.exp (-(β : ℝ))
  have hgeom : Summable fun i : ℕ ↦ (8 * (T' : ℝ) / (1 - (β : ℝ))) * r₁ ^ i + r₂ ^ i :=
    ((summable_geometric_of_lt_one (inv_nonneg.mpr (by positivity))
        (inv_lt_one_of_one_lt₀ hr₁_gt)).mul_left _).add
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
  refine Summable.of_nonneg_of_le hnonneg (fun i ↦ ?_) hgeom
  have h1u : (1 - lowU α ε f i) ^ (-2 : ℝ) ≤ 4 := by
    have hpos : 0 < 1 - lowU α ε f i := by linarith only [hu_half i]
    have hhalf : (1 / 2 : ℝ) ≤ 1 - lowU α ε f i := by linarith only [hu_half i]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4)
      (by nlinarith only [hhalf] : (1 / 4 : ℝ) ≤ (1 - lowU α ε f i) ^ 2)).trans_eq (by norm_num)
  have hden : (1 - (β : ℝ)) * lowW α ε f i / 2 ≤ (1 - (β : ℝ)) * lowW α ε f i - 1 := by
    linarith only [hcrit i]
  have hterm1 : (T' : ℝ) * (1 - lowU α ε f i) ^ (-2 : ℝ) /
        ((1 - (β : ℝ)) * lowW α ε f i - 1) ≤
      (8 * (T' : ℝ) / (1 - (β : ℝ))) * r₁ ^ i := by
    have hw_ge : f ^ ((1 - ε) * (i : ℝ) / (2 * α)) ≤ lowW α ε f i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [lowW_zero]; simpa using hf1.le
      · rw [lowW_of_pos α ε f hi]
        refine Real.rpow_le_rpow_of_exponent_le hf1.le ?_
        have hchi : (i : ℝ) / 2 ≤ chi α' a i := le_chi_self (a := a) hi
        have hmul := mul_le_mul_of_nonneg_left hchi (show 0 ≤ 1 - ε by linarith only [hε₁])
        calc (1 - ε) * (i : ℝ) / (2 * α) = (1 - ε) * ((i : ℝ) / 2) / α := by ring
          _ ≤ (1 - ε) * chi α' a i / α := div_le_div_of_nonneg_right hmul hα.le
    have hr₁_pow : r₁ ^ i = (f ^ ((1 - ε) * (i : ℝ) / (2 * α)))⁻¹ := by
      dsimp [r₁]
      rw [inv_pow, ← Real.rpow_natCast (f ^ ((1 - ε) / (2 * α))) i, ← Real.rpow_mul hf0.le]
      congr 2; ring
    have hden_pos : 0 < (1 - (β : ℝ)) * lowW α ε f i / 2 := by
      have := lowW_pos hf0 α ε i; positivity
    calc (T' : ℝ) * (1 - lowU α ε f i) ^ (-2 : ℝ) / ((1 - (β : ℝ)) * lowW α ε f i - 1)
        ≤ (T' : ℝ) * 4 / ((1 - (β : ℝ)) * lowW α ε f i / 2) := by gcongr
      _ = (8 * (T' : ℝ) / (1 - (β : ℝ))) * (lowW α ε f i)⁻¹ := by
          have := (lowW_pos hf0 α ε i).ne'; field_simp; ring
      _ ≤ (8 * (T' : ℝ) / (1 - (β : ℝ))) * (f ^ ((1 - ε) * (i : ℝ) / (2 * α)))⁻¹ := by gcongr
      _ = (8 * (T' : ℝ) / (1 - (β : ℝ))) * r₁ ^ i := by rw [hr₁_pow]
  refine add_le_add hterm1 ?_
  split_ifs with hi0
  · positivity
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have h2f : 2 ≤ (1 - (β : ℝ)) * f ^ (ε / 4) := by
      have hpow : 2 / (1 - (β : ℝ)) ≤ f ^ (ε / 4) := by
        have h1 : (2 / (1 - (β : ℝ))) = ((2 / (1 - (β : ℝ))) ^ (4 / ε)) ^ (ε / 4) := by
          rw [← Real.rpow_mul (by positivity),
            show (4 / ε) * (ε / 4) = 1 by field_simp [hε₀.ne'], Real.rpow_one]
        exact h1 ▸ Real.rpow_le_rpow (by positivity) hf_pow (by positivity)
      exact (div_le_iff₀' h1β).mp hpow
    have hchi : (i : ℝ) / 2 ≤ chi α' a i := le_chi_self (a := a) hi1
    have hpow_ge : (i : ℝ) ≤ (1 - (β : ℝ)) ^ i * f ^ (ε * chi α' a i / 2) := by
      calc (i : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le
        _ ≤ ((1 - (β : ℝ)) * f ^ (ε / 4)) ^ i := pow_le_pow_left₀ zero_le_two h2f i
        _ = (1 - (β : ℝ)) ^ i * f ^ (ε * (i : ℝ) / 4) := by
            rw [mul_pow, ← Real.rpow_natCast (f ^ (ε / 4)) i, ← Real.rpow_mul hf0.le]
            congr 2; ring
        _ ≤ (1 - (β : ℝ)) ^ i * f ^ (ε * chi α' a i / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hf1.le (by nlinarith only [hε₀, hchi]))
              (pow_nonneg h1β.le i)
    calc Real.exp (-(β : ℝ) * (1 - (β : ℝ)) ^ i * f ^ (ε * chi α' a i / 2))
        ≤ Real.exp (-(β : ℝ) * (i : ℝ)) :=
          Real.exp_le_exp.mpr (by rw [mul_assoc (-(β : ℝ))]; nlinarith only [hβ₀, hpow_ge])
      _ = r₂ ^ i := by dsimp only [r₂]; rw [← Real.exp_nat_mul]; congr 1; ring

private lemma taggedFmmLaw_lower_sum_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    let α' := α / (1 - 2 * ε)
    let a : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
    ∃ T' : ℕ, 1 ≤ T' ∧
      (∀ t : ℕ, 1 ≤ t → t - maxIndex α' a t < T') ∧
      ∃ f₀ : ℝ, 1 < f₀ ∧
        (∀ f : ℝ, f₀ ≤ f →
          (∀ i : ℕ, 0 ≤ lowTerm α β ε f T' i) ∧
          (∀ i : ℕ, lowTerm α β ε f T' i ≤ lowTerm α β ε f₀ T' i) ∧
          Summable (lowTerm α β ε f T') ∧
          1 - ∑' i : ℕ, lowTerm α β ε f T' i ≤
            (fmmLaw β μ f).real
              {ω | ∀ t ≥ 1, (1 - (β : ℝ)) ^ t * f ^ (chi α' a t) ≤ (popSize (ω t) : ℝ)}) := by
  let α' := α / (1 - 2 * ε)
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
  have hα' : 0 < α' := div_pos hα (by linarith)
  obtain ⟨B_lag, hB_lag⟩ :=
    exists_bound_sub_maxIndex hα' halfSeq_pos (tendsto_halfSeq_mul_exp_neg hα')
  let T' := B_lag + 1
  have hT'_pos : 1 ≤ T' := by omega
  have hT' : ∀ t : ℕ, 1 ≤ t → t - maxIndex α' a t < T' := fun t ht ↦ by
    dsimp only [a]; have := hB_lag t ht; omega
  let ε₀ : ℝ := ε / (2 - 2 * ε)
  have hε₀_pos : 0 < ε₀ := div_pos hε₀ (by linarith)
  have htail := eventually_rpow_le_measureReal_Ioi μ hα hμ hε₀_pos
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp htail
  have h1β : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ₁
  let M : ℝ := max 2 (max R₁ (max (2 / (1 - (β : ℝ))) ((2 / (1 - (β : ℝ))) ^ (4 / ε))))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMR₁ : R₁ ≤ M := le_max_of_le_right (le_max_left _ _)
  have hMβ : 2 / (1 - (β : ℝ)) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hMpow : (2 / (1 - (β : ℝ))) ^ (4 / ε) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  let p_exp : ℝ := min 1 (min ((1 - ε) / (2 * α)) (ε / (2 * α)))
  have hp_pos : 0 < p_exp :=
    lt_min zero_lt_one
      (lt_min (div_pos (by linarith) (by positivity)) (div_pos hε₀ (by positivity)))
  let f₀ : ℝ := max (M ^ (1 / p_exp)) 4 ^ 2
  have hf₀_4 : 4 < f₀ := by
    have h4 : 4 ≤ max (M ^ (1 / p_exp)) 4 := le_max_right _ _
    nlinarith
  have hf₀_1 : 1 < f₀ := by linarith
  have hM_le_f₀_rpow : ∀ {q : ℝ}, p_exp ≤ q → M ≤ f₀ ^ q := fun {q} hq ↦ by
    have hf₀_ge : M ^ (1 / p_exp) ≤ f₀ := by
      have hle : M ^ (1 / p_exp) ≤ max (M ^ (1 / p_exp)) 4 := le_max_left _ _
      have h1 : 1 ≤ max (M ^ (1 / p_exp)) 4 := le_trans (by norm_num) (le_max_right _ _)
      exact hle.trans (by nlinarith)
    have hMp : M = (M ^ (1 / p_exp)) ^ p_exp := by
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hf₀p : (M ^ (1 / p_exp)) ^ p_exp ≤ f₀ ^ p_exp :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hf₀_ge hp_pos.le
    exact hMp ▸ hf₀p.trans (Real.rpow_le_rpow_of_exponent_le hf₀_1.le hq)
  have hf₀_M : M ≤ f₀ := (hM_le_f₀_rpow (min_le_left _ _)).trans_eq (Real.rpow_one f₀)
  have hf₀_w1 : M ≤ lowW α ε f₀ 1 := by
    rw [lowW_of_pos α ε f₀ le_rfl, chi_one, Nat.cast_one,
      show (1 - ε) * (1 / 2 : ℝ) / α = (1 - ε) / (2 * α) by ring]
    exact hM_le_f₀_rpow ((min_le_right _ _).trans (min_le_left _ _))
  have hf₀_u1 : M ≤ (lowU α ε f₀ 1)⁻¹ := by
    rw [lowU_eq_rpow_of_pos α ε (zero_lt_one.trans hf₀_1) le_rfl, chi_one, Nat.cast_one,
      ← Real.rpow_neg (zero_le_one.trans hf₀_1.le),
      show -(-ε * (1 / 2 : ℝ) / α) = ε / (2 * α) by ring]
    exact hM_le_f₀_rpow ((min_le_right _ _).trans (min_le_right _ _))
  have hu_half_all : ∀ g : ℝ, f₀ ≤ g → ∀ i : ℕ, lowU α ε g i ≤ 1 / 2 := fun g hg i ↦ by
    have hg1 : 1 < g := hf₀_1.trans_le hg
    have hg0 : 0 < g := zero_lt_one.trans hg1
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [lowU_apply, lowN_zero, lowW_zero]
      have h4g : 4 ≤ g := hf₀_4.le.trans hg
      have hsq : g ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * g := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
        nlinarith
      exact (div_le_iff₀ hg0).mpr (by linarith)
    · have hui : lowU α ε g i ≤ lowU α ε f₀ 1 :=
        (lowU_le_lowU_one hα hε₀ hg1.le hi).trans
          (lowU_le_lowU_of_le hα hε₀ (zero_lt_one.trans hf₀_1) hg 1)
      have hu1 : lowU α ε f₀ 1 ≤ 1 / 2 := by
        have hpos : 0 < lowU α ε f₀ 1 :=
          div_pos (lowN_pos (zero_lt_one.trans hf₀_1) _ _ _)
            (lowW_pos (zero_lt_one.trans hf₀_1) _ _ _)
        have h2 : (2 : ℝ) ≤ (lowU α ε f₀ 1)⁻¹ := hM2.trans hf₀_u1
        simpa using inv_anti₀ zero_lt_two h2
      exact hui.trans hu1
  have hcrit_all : ∀ g : ℝ, f₀ ≤ g → ∀ i : ℕ, 2 ≤ (1 - (β : ℝ)) * lowW α ε g i :=
    fun g hg i ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [lowW_zero]; exact (div_le_iff₀' h1β).mp (hMβ.trans (hf₀_M.trans hg))
      · have hwi : M ≤ lowW α ε g i :=
          hf₀_w1.trans ((lowW_le_lowW_of_le hα hε₁ (zero_lt_one.trans hf₀_1) hg 1).trans
            (lowW_one_le_of_pos hα hε₁ (hf₀_1.trans_le hg).le hi))
        exact (div_le_iff₀' h1β).mp (hMβ.trans hwi)
  refine ⟨T', hT'_pos, hT', f₀, hf₀_1, fun f hf ↦ ?_⟩
  have hf1 : 1 < f := hf₀_1.trans_le hf
  have hf0 : 0 < f := zero_lt_one.trans hf1
  have hcrit := hcrit_all f hf
  have hu_half := hu_half_all f hf
  obtain ⟨hnonneg, hmono, hsumm⟩ := lowTerm_props hα β hβ₀ hβ₁ hε₀ hε₁ T' hf₀_1 hf
    (hMpow.trans (hf₀_M.trans hf)) (hcrit_all f₀ le_rfl) hcrit (hu_half_all f₀ le_rfl) hu_half
  refine ⟨hnonneg, hmono, hsumm, ?_⟩
  let P := taggedFmmLaw β μ f
  let B_ev : ℕ → Set (ℕ → TaggedFmmState) := fun i ↦ {ω | lowW α ε f i ≤ genMaxMutant i (ω i)}
  let A_ev : ℕ → Set (ℕ → TaggedFmmState) := fun i ↦ {ω | ∀ k ∈ Finset.Icc 1 T',
    ((1 - (β : ℝ)) * lowN α ε f i) ^ k ≤ (lineageCount i (ω (i + k)) : ℝ)}
  have hB_meas : ∀ i, MeasurableSet (B_ev i) := fun i ↦
    ((measurable_genMaxMutant i).comp (measurable_pi_apply i)) measurableSet_Ici
  have hA_meas : ∀ i, MeasurableSet (A_ev i) := fun i ↦ by
    rw [show A_ev i = ⋂ k : {k : ℕ // k ∈ Finset.Icc 1 T'},
        (fun ω : ℕ → TaggedFmmState ↦ (lineageCount i (ω (i + k.1)) : ℝ)) ⁻¹'
          Set.Ici (((1 - (β : ℝ)) * lowN α ε f i) ^ k.1) by ext; simp [A_ev]]
    exact MeasurableSet.iInter fun k ↦
      (Measurable.of_discrete.comp ((measurable_lineageCount i).comp
        (measurable_pi_apply (i + k.1)))) measurableSet_Ici
  let GoodAB : Set (ℕ → TaggedFmmState) := ⋂ i : ℕ, (B_ev i ∩ A_ev i)
  have hGoodAB : MeasurableSet GoodAB :=
    MeasurableSet.iInter fun i ↦ (hB_meas i).inter (hA_meas i)
  let E_tgt : Set (ℕ → TaggedFmmState) :=
    {ω | ∀ t ≥ 1, (1 - (β : ℝ)) ^ t * f ^ (chi α' a t) ≤ (popSize (fmmUntag t (ω t)) : ℝ)}
  have hsub_tgt : GoodAB ⊆ E_tgt := fun ω hω ↦
    popSize_ge_of_good hα hε₁ β hf1.le hT' fun i k hk ↦ (Set.mem_iInter.mp hω i).2 k hk
  let ValidAll : Set (ℕ → TaggedFmmState) :=
    {ω | ω 0 = [(f, 0)] ∧
      (∀ t : ℕ, (∀ u ∈ ω t, u.2 ≤ t) ∧
        ((ω t).filter (fun u ↦ decide (u.2 == t))).length ≤ 1) ∧
      (∀ t : ℕ, ∀ u ∈ ω (t + 1), u.2 ≤ t → ∃ v ∈ ω t, v.2 = u.2 ∧ u.1 = v.1)}
  have hValid_null : P ValidAllᶜ = 0 := ae_iff.mp (taggedFmmLaw_ae_valid β μ f)
  let BadA : ℕ → Set (ℕ → TaggedFmmState) :=
    fun i ↦ Preorder.frestrictLe i ⁻¹' PrefixLower α β ε f T' i ∩ (A_ev i)ᶜ
  let BadB : ℕ → Set (ℕ → TaggedFmmState) :=
    fun i ↦ Preorder.frestrictLe (i - 1) ⁻¹' PrefixLower α β ε f T' (i - 1) ∩ (B_ev i)ᶜ
  have hcover : ValidAll ∩ GoodABᶜ ⊆
      ⋃ i : ℕ, (BadA i ∪ if i = 0 then ∅ else BadB i) := by
    intro ω ⟨hval, hnot⟩
    have hnot' : ∃ i : ℕ, ¬ (ω ∈ B_ev i ∧ ω ∈ A_ev i) := by
      simpa only [GoodAB, Set.mem_compl_iff, Set.mem_iInter, Set.mem_inter_iff,
        not_forall] using hnot
    classical
    let i₀ := Nat.find hnot'
    have hi₀_spec : ¬ (ω ∈ B_ev i₀ ∧ ω ∈ A_ev i₀) := Nat.find_spec hnot'
    have hi₀_min : ∀ j < i₀, ω ∈ B_ev j ∧ ω ∈ A_ev j := fun j hj ↦
      not_not.mp (Nat.find_min hnot' hj)
    refine Set.mem_iUnion.mpr ⟨i₀, ?_⟩
    by_cases hBi₀ : ω ∈ B_ev i₀
    · refine Or.inl ⟨?_, fun hA ↦ hi₀_spec ⟨hBi₀, hA⟩⟩
      exact validAll_prefix_mem_prefixLower α ε β hf0 T' i₀ hval.1 hval.2.1 hval.2.2
        (fun t ht ↦ by
          rcases Nat.eq_or_lt_of_le ht with rfl | hlt
          exacts [hBi₀, (hi₀_min t hlt).1])
        (fun t ht j hjt _ ↦ by
          simpa only [Nat.add_sub_cancel' hjt.le] using
            (hi₀_min j (hjt.trans_le ht)).2 (t - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · have hi₀_pos : 1 ≤ i₀ := by
        by_contra h0
        have hi₀0 : i₀ = 0 := by omega
        rw [hi₀0] at hBi₀
        apply hBi₀; rw [Set.mem_ofPred_eq, hval.1, lowW_zero]
        exact le_genMaxMutant_of_mem (u := (f, 0)) List.mem_cons_self rfl
      refine Or.inr ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      refine ⟨?_, hBi₀⟩
      exact validAll_prefix_mem_prefixLower α ε β hf0 T' (i₀ - 1) hval.1 hval.2.1 hval.2.2
        (fun t ht ↦ (hi₀_min t (by omega)).1)
        (fun t ht j hjt _ ↦ by
          simpa only [Nat.add_sub_cancel' hjt.le] using
            (hi₀_min j (by omega)).2 (t - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hBadA_bound : ∀ i : ℕ,
      P.real (BadA i) ≤
        (T' : ℝ) * (1 - lowU α ε f i) ^ (-2 : ℝ) / ((1 - (β : ℝ)) * lowW α ε f i - 1) := by
    intro i
    let B_gw : Set (ℕ → TaggedFmmState) := {η | ∀ k ∈ Finset.Icc 1 T',
      ((1 - (β : ℝ)) * lowN α ε f i) ^ k ≤ (lineageCount i (η k) : ℝ)}ᶜ
    have hB_gw : MeasurableSet B_gw := by
      rw [← MeasurableSet.compl_iff, show B_gwᶜ = ⋂ k : {k : ℕ // k ∈ Finset.Icc 1 T'},
          (fun η : ℕ → TaggedFmmState ↦ (lineageCount i (η k.1) : ℝ)) ⁻¹'
            Set.Ici (((1 - (β : ℝ)) * lowN α ε f i) ^ k.1) by ext; simp [B_gw]]
      exact MeasurableSet.iInter fun k ↦
        (Measurable.of_discrete.comp ((measurable_lineageCount i).comp
          (measurable_pi_apply k.1))) measurableSet_Ici
    have hBadA_eq : BadA i =
        Preorder.frestrictLe i ⁻¹' PrefixLower α β ε f T' i ∩ shiftPath i ⁻¹' B_gw := by
      ext ω; simp [BadA, B_gw, A_ev, shiftPath_apply]
    have hC0 : 0 ≤ (T' : ℝ) * (1 - lowU α ε f i) ^ (-2 : ℝ) /
        ((1 - (β : ℝ)) * lowW α ε f i - 1) := by
      have h1u : 0 < 1 - lowU α ε f i := by linarith only [hu_half i]
      have hw1 : 1 ≤ (1 - (β : ℝ)) * lowW α ε f i - 1 := by linarith only [hcrit i]
      positivity
    dsimp only [P]
    rw [hBadA_eq, taggedFmmLaw_apply]
    refine inhomMarkovChainLaw_real_prefix_inter_shift_le_const (Measure.dirac [(f, 0)])
      (taggedFmmKernel β μ) i (measurableSet_prefixLower α β ε f T' i) hB_gw hC0 fun p hp ↦ ?_
    let s := p ⟨i, Finset.mem_Iic.2 le_rfl⟩
    have hwW : lowW α ε f i ≤ genMaxMutant i s := hp.2.2.2.2.1 ⟨i, Finset.mem_Iic.2 le_rfl⟩
    have hgw := inhomMarkovChainLaw_taggedFmmKernel_lineage_gw_lower_bound β μ hβ₁ T'
      (lowN_pos hf0 α ε i) (lowN_lt_lowW hα hε₀ hf1 i) hwW (by linarith only [hcrit i])
      (hp.2.1 ⟨i, Finset.mem_Iic.2 le_rfl⟩) (filter_eq_singleton_genMaxMutant
        (hp.2.2.1 ⟨i, Finset.mem_Iic.2 le_rfl⟩) ((lowW_pos hf0 α ε i).trans_le hwW))
    rw [show {η : ℕ → TaggedFmmState | ∀ k ∈ Finset.Icc 1 T',
          ((1 - (β : ℝ)) * lowN α ε f i) ^ k ≤ (lineageCount i (η k) : ℝ)} = B_gwᶜ by
        ext; simp [B_gw], probReal_compl_eq_one_sub hB_gw] at hgw
    change (inhomMarkovChainLaw (Measure.dirac s)
      (fun k ↦ taggedFmmKernel β μ (i + k))).real B_gw ≤ _
    simpa only [lowU_apply] using (by linarith only [hgw] :
      (inhomMarkovChainLaw (Measure.dirac s) (fun k ↦ taggedFmmKernel β μ (i + k))).real B_gw ≤
        (T' : ℝ) * (1 - lowN α ε f i / lowW α ε f i) ^ (-2 : ℝ) /
          ((1 - (β : ℝ)) * lowW α ε f i - 1))
  have hBadB_bound : ∀ i : ℕ, 1 ≤ i →
      P.real (BadB i) ≤
        Real.exp (-(β : ℝ) * (1 - (β : ℝ)) ^ i * f ^ (ε * chi α' a i / 2)) := fun i hi ↦
    taggedFmmLaw_badB_bound μ hα β hβ₁ hε₀ hε₁ hf1 hT' hR₁ hi
      (hMR₁.trans (hf₀_w1.trans ((lowW_le_lowW_of_le hα hε₁ (zero_lt_one.trans hf₀_1) hf 1).trans
        (lowW_one_le_of_pos hα hε₁ hf1.le hi))))
  have hGoodAB_compl : P GoodABᶜ ≤ ENNReal.ofReal (∑' i : ℕ, lowTerm α β ε f T' i) := by
    have hP_le : P GoodABᶜ ≤ ∑' i : ℕ, ENNReal.ofReal (lowTerm α β ε f T' i) := by
      calc P GoodABᶜ
          ≤ P (ValidAll ∩ GoodABᶜ) + P ValidAllᶜ :=
            (measure_mono fun ω hω ↦ by_cases (fun hv ↦ Or.inl ⟨hv, hω⟩) Or.inr).trans
              (measure_union_le _ _)
        _ = P (ValidAll ∩ GoodABᶜ) := by rw [hValid_null, add_zero]
        _ ≤ P (⋃ i : ℕ, (BadA i ∪ if i = 0 then ∅ else BadB i)) := measure_mono hcover
        _ ≤ ∑' i : ℕ, P (BadA i ∪ if i = 0 then ∅ else BadB i) := measure_iUnion_le _
        _ ≤ ∑' i : ℕ, ENNReal.ofReal (lowTerm α β ε f T' i) := by
            refine tsum_le_tsum fun i ↦ (measure_union_le _ _).trans ?_
            have h1u : 0 < 1 - lowU α ε f i := by linarith only [hu_half i]
            have hw1 : 1 ≤ (1 - (β : ℝ)) * lowW α ε f i - 1 := by linarith only [hcrit i]
            rw [lowTerm, ENNReal.ofReal_add (by positivity) (by split_ifs <;> positivity)]
            refine add_le_add ?_ ?_
            · rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
              exact ENNReal.ofReal_le_ofReal (hBadA_bound i)
            · rcases Nat.eq_zero_or_pos i with rfl | hi
              · simp
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne',
                  ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne',
                  ← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
                exact ENNReal.ofReal_le_ofReal (hBadB_bound i hi)
    exact hP_le.trans_eq (ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm).symm
  have hGoodAB_real : 1 - ∑' i : ℕ, lowTerm α β ε f T' i ≤ P.real GoodAB := by
    have hcompl_real : P.real GoodABᶜ ≤ ∑' i : ℕ, lowTerm α β ε f T' i := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hGoodAB_compl
      rwa [← Measure.real_def, ENNReal.toReal_ofReal (tsum_nonneg hnonneg)] at h
    rw [probReal_compl_eq_one_sub hGoodAB] at hcompl_real; linarith only [hcompl_real]
  have hP_tgt : P.real GoodAB ≤ P.real E_tgt := measureReal_mono hsub_tgt
  have hmap_eq : P.real E_tgt = (fmmLaw β μ f).real
      {ω | ∀ t ≥ 1, (1 - (β : ℝ)) ^ t * f ^ (chi α' a t) ≤ (popSize (ω t) : ℝ)} := by
    have hE_fmm : MeasurableSet {ω : ℕ → PopState | ∀ t ≥ 1,
        (1 - (β : ℝ)) ^ t * f ^ (chi α' a t) ≤ (popSize (ω t) : ℝ)} := by
      rw [show {ω : ℕ → PopState | ∀ t ≥ 1,
            (1 - (β : ℝ)) ^ t * f ^ (chi α' a t) ≤ (popSize (ω t) : ℝ)} =
          ⋂ t : {t : ℕ // 1 ≤ t}, (fun ω : ℕ → PopState ↦ (popSize (ω t.1) : ℝ)) ⁻¹'
            Set.Ici ((1 - (β : ℝ)) ^ t.1 * f ^ (chi α' a t.1)) by ext; simp]
      exact MeasurableSet.iInter fun t ↦
        (Measurable.of_discrete.comp (measurable_popSize.comp (measurable_pi_apply t.1)))
          measurableSet_Ici
    have hπ : Measurable (fun (ω : ℕ → TaggedFmmState) (t : ℕ) ↦ fmmUntag t (ω t)) :=
      measurable_pi_iff.mpr fun t ↦ (measurable_fmmUntag t).comp (measurable_pi_apply t)
    rw [show E_tgt = (fun ω t ↦ fmmUntag t (ω t)) ⁻¹' {ω | ∀ t ≥ 1,
        (1 - (β : ℝ)) ^ t * f ^ (chi α' a t) ≤ (popSize (ω t) : ℝ)} from rfl,
      ← map_measureReal_apply hπ hE_fmm]
    exact congrArg (fun ν : Measure (ℕ → PopState) ↦ ν.real _) (taggedFmmLaw_map_fmmUntag β μ f)
  exact (hGoodAB_real.trans hP_tgt).trans_eq hmap_eq

private lemma tendsto_lowTerm_atTop (α : ℝ) (hα : 0 < α) (β : unitInterval) (hβ₀ : 0 < (β : ℝ))
    (hβ₁ : (β : ℝ) < 1) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (T' i : ℕ) :
    Tendsto (fun f : ℝ ↦ lowTerm α β ε f T' i) atTop (𝓝 0) := by
  let α' := α / (1 - 2 * ε)
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
  have h1β : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ₁
  have h_w_atTop : Tendsto (fun f : ℝ ↦ lowW α ε f i) atTop atTop := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact tendsto_id.congr fun f ↦ (lowW_zero α ε f).symm
    · have hexp : 0 < (1 - ε) * chi α' a i / α :=
        div_pos (mul_pos (by linarith) (chi_pos halfSeq_pos _ hi)) hα
      simpa only [lowW_of_pos α ε _ hi] using tendsto_rpow_atTop hexp
  have h_u_zero : Tendsto (fun f : ℝ ↦ lowU α ε f i) atTop (𝓝 0) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hfn : (fun f : ℝ ↦ lowU α ε f 0) =ᶠ[atTop] fun f : ℝ ↦ f ^ (-(1 / 2 : ℝ)) :=
        (eventually_gt_atTop (0 : ℝ)).mono fun f hf ↦ by
          dsimp only
          rw [lowU_apply, lowN_zero, lowW_zero, div_eq_mul_inv, ← Real.rpow_neg_one f,
            ← Real.rpow_add hf]
          norm_num
      exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' hfn.symm
    · have hexp : 0 < ε * chi α' a i / α :=
        div_pos (mul_pos hε₀ (chi_pos halfSeq_pos _ hi)) hα
      have hfn : (fun f : ℝ ↦ lowU α ε f i) =ᶠ[atTop]
          fun f : ℝ ↦ f ^ (-(ε * chi α' a i / α)) :=
        (eventually_gt_atTop (0 : ℝ)).mono fun f hf ↦ by
          dsimp only; rw [lowU_eq_rpow_of_pos α ε hf hi]; congr 1; ring
      exact (tendsto_rpow_neg_atTop hexp).congr' hfn.symm
  have h_num : Tendsto (fun f : ℝ ↦ (T' : ℝ) * (1 - lowU α ε f i) ^ (-2 : ℝ)) atTop
      (𝓝 (T' : ℝ)) := by
    have h1 : Tendsto (fun f : ℝ ↦ 1 - lowU α ε f i) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h_u_zero
    have h2 : Tendsto (fun f : ℝ ↦ (1 - lowU α ε f i) ^ (-2 : ℝ)) atTop
        (𝓝 ((1 : ℝ) ^ (-2 : ℝ))) :=
      (Real.continuousAt_rpow_const (1 : ℝ) (-2 : ℝ) (Or.inl one_ne_zero)).tendsto.comp h1
    rw [Real.one_rpow] at h2
    simpa using h2.const_mul (T' : ℝ)
  have h_den : Tendsto (fun f : ℝ ↦ (1 - (β : ℝ)) * lowW α ε f i - 1) atTop atTop :=
    (h_w_atTop.const_mul_atTop h1β).atTop_add tendsto_const_nhds
  have h_term1 : Tendsto (fun f : ℝ ↦ (T' : ℝ) * (1 - lowU α ε f i) ^ (-2 : ℝ) /
      ((1 - (β : ℝ)) * lowW α ε f i - 1)) atTop (𝓝 0) :=
    h_num.div_atTop h_den
  have h_term2 : Tendsto (fun f : ℝ ↦ if i = 0 then 0
      else Real.exp (-(β : ℝ) * (1 - (β : ℝ)) ^ i * f ^ (ε * chi α' a i / 2))) atTop (𝓝 0) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne']
      have hexp : 0 < ε * chi α' a i / 2 :=
        div_pos (mul_pos hε₀ (chi_pos halfSeq_pos _ hi)) zero_lt_two
      have hpow : Tendsto (fun f : ℝ ↦ f ^ (ε * chi α' a i / 2)) atTop atTop :=
        tendsto_rpow_atTop hexp
      have hcoef : 0 < (β : ℝ) * (1 - (β : ℝ)) ^ i := mul_pos hβ₀ (pow_pos h1β i)
      have hneg : Tendsto (fun f : ℝ ↦ -((β : ℝ) * (1 - (β : ℝ)) ^ i * f ^ (ε * chi α' a i / 2)))
          atTop atBot :=
        tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop hcoef)
      refine (Real.tendsto_exp_atBot.comp hneg).congr fun f ↦ ?_
      simp [mul_assoc]
  simpa [lowTerm] using h_term1.add h_term2

/-- `Th:mainlow` for `FMM`: for any `0 < ε < 1 / 2`, with `α' = α / (1 - 2 * ε)` and
`χ'_t = chi α' (fun n ↦ n / 2) t`, the probability that `popSize (ω t) ≥ (1 - β)^t * f^{χ'_t}`
simultaneously for all `t ≥ 1` converges to `1` as `f → ∞`. -/
theorem thMainlow_fmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₀ : 0 < (β : ℝ))
    (hβ₁ : (β : ℝ) < 1) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    Tendsto (fun f : ℝ ↦ (fmmLaw β μ f).real
        {ω | ∀ t ≥ 1,
          (1 - (β : ℝ)) ^ t * f ^ (chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) t) ≤
            (popSize (ω t) : ℝ)})
      atTop (𝓝 1) := by
  obtain ⟨T', _, _, f₀, _, hf₀⟩ :=
    taggedFmmLaw_lower_sum_bound μ hα hμ β hβ₀ hβ₁ hε₀ hε₁
  have hsum_f₀ : Summable (lowTerm α β ε f₀ T') := (hf₀ f₀ le_rfl).2.2.1
  have hbound_ev : ∀ᶠ f in atTop, ∀ i : ℕ, ‖lowTerm α β ε f T' i‖ ≤ lowTerm α β ε f₀ T' i :=
    (eventually_ge_atTop f₀).mono fun f hf i ↦ by
      rw [Real.norm_of_nonneg ((hf₀ f hf).1 i)]
      exact (hf₀ f hf).2.1 i
  have hlim_sum : Tendsto (fun f : ℝ ↦ ∑' i : ℕ, lowTerm α β ε f T' i) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ ↦ (0 : ℝ)) hsum_f₀
      (tendsto_lowTerm_atTop α hα β hβ₀ hβ₁ ε hε₀ hε₁ T') hbound_ev
  have hlow : Tendsto (fun f : ℝ ↦ 1 - ∑' i : ℕ, lowTerm α β ε f T' i) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hlim_sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  exact (eventually_ge_atTop f₀).mono fun f hf ↦ (hf₀ f hf).2.2.2

/-- `Th:mainlow` for `MMM`: the identical simultaneous population-size lower bound holds for
`mmmLaw` by `FMM ≤ MMM` stochastic domination (`fmmLaw_real_forall_ge_le_mmmLaw`). -/
theorem thMainlow_mmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₀ : 0 < (β : ℝ))
    (hβ₁ : (β : ℝ) < 1) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    Tendsto (fun f : ℝ ↦ (mmmLaw β μ f).real
        {ω | ∀ t ≥ 1,
          (1 - (β : ℝ)) ^ t * f ^ (chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) t) ≤
            (popSize (ω t) : ℝ)})
      atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (thMainlow_fmm α hα hμ β hβ₀ hβ₁ hε₀ hε₁) tendsto_const_nhds
    (Eventually.of_forall fun f ↦ fmmLaw_real_forall_ge_le_mmmLaw β μ f _)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

end Thresholds

/-! ### 2. Double-Logarithmic Lower Bounds (`Eq:mainl` and `Eq:main1`) -/

section MainLowerBounds

private def GoodRate (r : ℝ) : Set (ℕ → PopState) :=
  {ω | ∀ᶠ t : ℕ in atTop, r ≤ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)}

private lemma measurableSet_goodRate (r : ℝ) : MeasurableSet (GoodRate r) := by
  have hEq : GoodRate r = ⋃ N : ℕ, ⋂ t : {t : ℕ // N ≤ t},
      (fun ω : ℕ → PopState ↦ Real.log (Real.log (popSize (ω t.1) : ℝ)) / (t.1 : ℝ)) ⁻¹'
        Set.Ici r := by
    ext ω
    simp only [GoodRate, Set.mem_ofPred_eq, eventually_atTop, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Ici, Subtype.forall]
  rw [hEq]
  refine MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun t ↦ ?_
  exact (((Measurable.of_discrete.comp (measurable_popSize.comp
    (measurable_pi_apply t.1))).log).log.div_const (t.1 : ℝ)) measurableSet_Ici

private lemma log_log_ge_nu_eventually_of_rpow_ge {α₁ α₂ f : ℝ} (hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂)
    (hf : 1 < f) {c : ℝ} (hc₀ : 0 < c) {X : ℕ → ℝ}
    (hX : ∀ t ≥ 1, c ^ t * f ^ (chi α₁ (fun n : ℕ ↦ (n : ℝ) / 2) t) ≤ X t) :
    ∀ᶠ t : ℕ in atTop, nu α₂ ≤ Real.log (Real.log (X t)) / (t : ℝ) := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
  have hnu_lt : nu α₂ < nu α₁ := nu_strictAnti hα₁ (hα₁.trans hα₁₂) hα₁₂
  let ν_mid : ℝ := (nu α₂ + nu α₁) / 2
  have hν₂ : nu α₂ < ν_mid := by dsimp [ν_mid]; linarith
  have hν₁ : ν_mid < nu α₁ := by dsimp [ν_mid]; linarith
  have hν_pos : 0 < ν_mid := (nu_pos (hα₁.trans hα₁₂)).trans hν₂
  have hlim_chi := tendsto_log_chi_div hα₁ halfSeq_pos (tendsto_halfSeq_mul_exp_neg hα₁)
  have hev_chi : ∀ᶠ t : ℕ in atTop, ν_mid < Real.log (chi α₁ a t) / (t : ℝ) :=
    hlim_chi.eventually (lt_mem_nhds hν₁)
  have hlogf_pos : 0 < Real.log f := Real.log_pos hf
  have hlim_t : Tendsto (fun t : ℕ ↦ (t : ℝ) * Real.log c / Real.exp (ν_mid * (t : ℝ)))
      atTop (𝓝 0) := by
    have h_comp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hν_pos)).const_mul (Real.log c / ν_mid)
    simp only [Function.comp_def, pow_one, mul_zero] at h_comp
    refine h_comp.congr fun t ↦ ?_
    rw [Real.exp_neg]
    have hν_ne : ν_mid ≠ 0 := hν_pos.ne'
    field_simp
  have hev_small : ∀ᶠ t : ℕ in atTop,
      (t : ℝ) * Real.log c / Real.exp (ν_mid * (t : ℝ)) ≥ -(Real.log f / 2) :=
    hlim_t.eventually (le_mem_nhds (by linarith))
  have hev_big : ∀ᶠ t : ℕ in atTop,
      1 < (Real.log f / 2) * Real.exp (ν_mid * (t : ℝ)) :=
    ((Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hν_pos)).const_mul_atTop
      (half_pos hlogf_pos)).eventually_gt_atTop 1
  have hlim_const : Tendsto (fun t : ℕ ↦ Real.log (Real.log f / 2) / (t : ℝ) + ν_mid)
      atTop (𝓝 ν_mid) := by
    simpa using ((tendsto_const_nhds (x := Real.log (Real.log f / 2))).div_atTop
      tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := ν_mid))
  have hev_rate : ∀ᶠ t : ℕ in atTop, nu α₂ ≤ Real.log (Real.log f / 2) / (t : ℝ) + ν_mid :=
    hlim_const.eventually (le_mem_nhds hν₂)
  filter_upwards [eventually_ge_atTop 1, hev_chi, hev_small, hev_big, hev_rate] with
    t ht hchi_gt hsmall hbig hrate
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hexp_lt : Real.exp (ν_mid * (t : ℝ)) < chi α₁ a t :=
    (Real.lt_log_iff_exp_lt (chi_pos halfSeq_pos α₁ ht)).mp ((lt_div_iff₀ ht_pos).mp hchi_gt)
  have hct_pos : 0 < c ^ t * f ^ (chi α₁ a t) := by positivity
  have hlog_X : Real.log (c ^ t * f ^ (chi α₁ a t)) ≤ Real.log (X t) :=
    Real.log_le_log hct_pos (hX t ht)
  have hlog_eq : Real.log (c ^ t * f ^ (chi α₁ a t)) =
      (t : ℝ) * Real.log c + chi α₁ a t * Real.log f := by
    rw [Real.log_mul (pow_ne_zero t hc₀.ne') (Real.rpow_pos_of_pos (zero_lt_one.trans hf) _).ne',
      Real.log_pow, Real.log_rpow (zero_lt_one.trans hf)]
  have hlog_mid : (Real.log f / 2) * Real.exp (ν_mid * (t : ℝ)) ≤ Real.log (X t) := by
    have hmul : (t : ℝ) * Real.log c ≥ -(Real.log f / 2) * Real.exp (ν_mid * (t : ℝ)) :=
      (le_div_iff₀ (Real.exp_pos _)).mp hsmall
    have hchi_mul : Real.exp (ν_mid * (t : ℝ)) * Real.log f ≤ chi α₁ a t * Real.log f :=
      mul_le_mul_of_nonneg_right hexp_lt.le hlogf_pos.le
    linarith [hlog_X, hlog_eq]
  have hlog2 : Real.log ((Real.log f / 2) * Real.exp (ν_mid * (t : ℝ))) ≤
      Real.log (Real.log (X t)) :=
    Real.log_le_log (by positivity) hlog_mid
  rw [Real.log_mul (half_pos hlogf_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog2
  have hdiv :
      Real.log (Real.log f / 2) / (t : ℝ) + ν_mid ≤ Real.log (Real.log (X t)) / (t : ℝ) := by
    rw [div_add' _ _ _ ht_pos.ne']
    exact div_le_div_of_nonneg_right hlog2 ht_pos.le
  exact hrate.trans hdiv

private lemma eqMainl_of_mainlow (α : ℝ) (hα : 0 < α) {α' : ℝ} (hα' : α < α')
    (β : unitInterval) (hβ₁ : (β : ℝ) < 1) (P : ℝ → Measure (ℕ → PopState))
    (hP : ∀ f, IsProbabilityMeasure (P f))
    (hlow : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      Tendsto (fun f : ℝ ↦ (P f).real {ω | ∀ t ≥ 1,
        (1 - (β : ℝ)) ^ t * f ^ (chi (α / (1 - 2 * ε)) (fun n : ℕ ↦ (n : ℝ) / 2) t) ≤
          (popSize (ω t) : ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun f : ℝ ↦ (P f).real (GoodRate (nu α'))) atTop (𝓝 1) := by
  let α₁ : ℝ := (α + α') / 2
  have hαα₁ : α < α₁ := by dsimp [α₁]; linarith
  have hα₁α' : α₁ < α' := by dsimp [α₁]; linarith
  have hα₁_pos : 0 < α₁ := hα.trans hαα₁
  let ε : ℝ := (1 - α / α₁) / 2
  have hε₀ : 0 < ε := by
    have : α / α₁ < 1 := (div_lt_one hα₁_pos).mpr hαα₁
    dsimp [ε]; linarith
  have hε₁ : ε < 1 / 2 := by
    have : 0 < α / α₁ := div_pos hα hα₁_pos
    dsimp [ε]; linarith
  have hα_eq : α / (1 - 2 * ε) = α₁ := by
    have h12 : 1 - 2 * ε = α / α₁ := by dsimp [ε]; ring
    rw [h12, div_div_cancel₀ hα.ne']
  have h1β : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ₁
  have hmono_ev : ∀ᶠ f : ℝ in atTop,
      (P f).real {ω | ∀ t ≥ 1,
        (1 - (β : ℝ)) ^ t * f ^ (chi α₁ (fun n : ℕ ↦ (n : ℝ) / 2) t) ≤ (popSize (ω t) : ℝ)} ≤
        (P f).real (GoodRate (nu α')) :=
    (eventually_gt_atTop (1 : ℝ)).mono fun f hf ↦ measureReal_mono fun ω hω ↦
      log_log_ge_nu_eventually_of_rpow_ge hα₁_pos hα₁α' hf h1β hω
  have hlow' := hlow hε₀ hε₁
  simp_rw [hα_eq] at hlow'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow' tendsto_const_nhds hmono_ev
    (Eventually.of_forall fun f ↦ by let := hP f; exact measureReal_le_one)

/-- `Eq:mainl` for `FMM`: for every `α' > α`, the probability that
`liminf (log (log (popSize (ω t))) / t) ≥ nu α'` converges to `1` as `f → ∞`. -/
theorem eqMainl_fmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {α' : ℝ}
    (hα' : α < α') {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) :
    Tendsto (fun f : ℝ ↦ (fmmLaw β μ f).real
        {ω | ∀ᶠ t : ℕ in atTop, nu α' ≤ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)})
      atTop (𝓝 1) :=
  eqMainl_of_mainlow α hα hα' β hβ₁ (fmmLaw β μ) (fun _ ↦ inferInstance)
    (fun hε₀ hε₁ ↦ thMainlow_fmm α hα hμ β hβ₀ hβ₁ hε₀ hε₁)

/-- `Eq:mainl` for `MMM`: for every `α' > α`, the probability that
`liminf (log (log (popSize (ω t))) / t) ≥ nu α'` converges to `1` as `f → ∞`. -/
theorem eqMainl_mmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {α' : ℝ}
    (hα' : α < α') {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) :
    Tendsto (fun f : ℝ ↦ (mmmLaw β μ f).real
        {ω | ∀ᶠ t : ℕ in atTop, nu α' ≤ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)})
      atTop (𝓝 1) :=
  eqMainl_of_mainlow α hα hα' β hβ₁ (mmmLaw β μ) (fun _ ↦ inferInstance)
    (fun hε₀ hε₁ ↦ thMainlow_mmm α hα hμ β hβ₀ hβ₁ hε₀ hε₁)

private lemma goodRate_of_shiftPath {α_mid α' : ℝ} (hα_mid : 0 < α_mid) (hlt : α_mid < α')
    (s : ℕ) {ω : ℕ → PopState} (h : shiftPath s ω ∈ GoodRate (nu α_mid)) :
    ω ∈ GoodRate (nu α') := by
  have hnu_pos : 0 < nu α_mid := nu_pos hα_mid
  have hnu_lt : nu α' < nu α_mid := nu_strictAnti hα_mid (hα_mid.trans hlt) hlt
  have hlim_ratio : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((s + k : ℕ) : ℝ)) * nu α_mid)
      atTop (𝓝 (nu α_mid)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((s + k : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hsub : (fun k : ℕ ↦ (1 : ℝ) - (s : ℝ) / ((s + k : ℕ) : ℝ)) =ᶠ[atTop]
          fun k : ℕ ↦ (k : ℝ) / ((s + k : ℕ) : ℝ) :=
        (eventually_ge_atTop 1).mono fun k hk ↦ by
          have hsk : ((s + k : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast; field_simp; ring
      refine Tendsto.congr' hsub ?_
      have h0 : Tendsto (fun k : ℕ ↦ (s : ℝ) / ((s + k : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (Nat.le_add_left · s) tendsto_id))
      simpa using tendsto_const_nhds.sub h0
    simpa using h1.mul_const (nu α_mid)
  have hev_rat : ∀ᶠ k : ℕ in atTop, nu α' ≤ ((k : ℝ) / ((s + k : ℕ) : ℝ)) * nu α_mid :=
    hlim_ratio.eventually (le_mem_nhds hnu_lt)
  dsimp only [GoodRate] at h
  simp only [Set.mem_ofPred_eq, shiftPath_apply] at h
  have hcomb : ∀ᶠ k : ℕ in atTop,
      nu α' ≤ Real.log (Real.log (popSize (ω (s + k)) : ℝ)) / ((s + k : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, h, hev_rat] with k hk1 hk_rate hk_rat
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hsk_pos : (0 : ℝ) < (s + k : ℕ) := by positivity
    have hlog_pos : 0 < Real.log (Real.log (popSize (ω (s + k)) : ℝ)) :=
      lt_of_lt_of_le (mul_pos hnu_pos hk_pos) ((le_div_iff₀ hk_pos).mp hk_rate)
    have hdiv_eq : Real.log (Real.log (popSize (ω (s + k)) : ℝ)) / ((s + k : ℕ) : ℝ) =
        ((k : ℝ) / ((s + k : ℕ) : ℝ)) *
          (Real.log (Real.log (popSize (ω (s + k)) : ℝ)) / (k : ℝ)) := by
      field_simp
    rw [hdiv_eq]
    exact hk_rat.trans (mul_le_mul_of_nonneg_left hk_rate (div_nonneg hk_pos.le hsk_pos.le))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hcomb
  exact eventually_atTop.mpr ⟨s + K, fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
    exact hK k (by omega)⟩

private lemma goodRate_mono_of_popDom {r : ℝ} (hr : 0 < r) {ω₁ ω₂ : ℕ → PopState}
    (hdom : ∀ t : ℕ, PopDom (ω₁ t) (ω₂ t)) (hω₁ : ω₁ ∈ GoodRate r) : ω₂ ∈ GoodRate r := by
  filter_upwards [eventually_ge_atTop 1, hω₁] with t ht h1
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hlog2_pos : 0 < Real.log (Real.log (popSize (ω₁ t) : ℝ)) :=
    lt_of_lt_of_le (mul_pos hr ht_pos) ((le_div_iff₀ ht_pos).mp h1)
  have hpop_ge1 : 1 ≤ (popSize (ω₁ t) : ℝ) := by
    by_contra hlt
    have h0 : popSize (ω₁ t) = 0 := by
      have : (popSize (ω₁ t) : ℝ) < 1 := not_le.mp hlt
      exact_mod_cast (by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this) :
        popSize (ω₁ t) = 0)
    rw [h0, Nat.cast_zero, Real.log_zero, Real.log_zero] at hlog2_pos
    exact lt_irrefl 0 hlog2_pos
  have hlog1_nn : 0 ≤ Real.log (popSize (ω₁ t) : ℝ) := Real.log_nonneg hpop_ge1
  have hlog1_gt1 : 1 < Real.log (popSize (ω₁ t) : ℝ) := by
    by_contra hle
    have hlog2_le : Real.log (Real.log (popSize (ω₁ t) : ℝ)) ≤ 0 := by
      rcases eq_or_lt_of_le hlog1_nn with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le (not_lt.mp hle)
    linarith
  have hlog1_pos : 0 < Real.log (popSize (ω₁ t) : ℝ) := zero_lt_one.trans hlog1_gt1
  have hpop_gt1 : 1 < (popSize (ω₁ t) : ℝ) := (Real.log_pos_iff (by linarith)).mp hlog1_pos
  have hpop_le : (popSize (ω₁ t) : ℝ) ≤ (popSize (ω₂ t) : ℝ) :=
    Nat.cast_le.mpr (popSize_le_of_popDom (hdom t))
  have hlog1_le : Real.log (popSize (ω₁ t) : ℝ) ≤ Real.log (popSize (ω₂ t) : ℝ) :=
    Real.log_le_log (zero_lt_one.trans hpop_gt1) hpop_le
  have hlog2_le : Real.log (Real.log (popSize (ω₁ t) : ℝ)) ≤
      Real.log (Real.log (popSize (ω₂ t) : ℝ)) :=
    Real.log_le_log hlog1_pos hlog1_le
  exact h1.trans (div_le_div_of_nonneg_right hlog2_le ht_pos.le)

private lemma eqMain1_of_stepKernel (α : ℝ) (hα : 0 < α) {α' : ℝ} (hα' : α < α') (f : ℝ)
    (κ : Kernel PopState PopState) [IsMarkovKernel κ]
    (hnull : (markovChainLaw (Measure.dirac [(f, false)]) κ).real
      (survivalEvent ∩ {ω | ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x}) = 0)
    (hdom_mono : ∀ M : ℝ, ∀ s : PopState, PopDom [(M, false)] s →
      ∀ {E₁ E₂ : Set (ℕ → PopState)}, MeasurableSet E₁ → MeasurableSet E₂ →
        (∀ {ω₁ ω₂ : ℕ → PopState}, (∀ t : ℕ, PopDom (ω₁ t) (ω₂ t)) → ω₁ ∈ E₁ → ω₂ ∈ E₂) →
        (markovChainLaw (Measure.dirac [(M, false)]) κ).real E₁ ≤
          (markovChainLaw (Measure.dirac s) κ).real E₂)
    (hl : ∀ α_mid : ℝ, α < α_mid →
      Tendsto (fun M : ℝ ↦
        (markovChainLaw (Measure.dirac [(M, false)]) κ).real (GoodRate (nu α_mid))) atTop (𝓝 1)) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac [(f, false)]) κ),
      ω ∈ survivalEvent →
        ∀ᶠ t : ℕ in atTop, nu α' ≤ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) := by
  let P := markovChainLaw (Measure.dirac [(f, false)]) κ
  let α_mid : ℝ := (α + α') / 2
  have hαα_mid : α < α_mid := by dsimp [α_mid]; linarith
  have hα_mid_pos : 0 < α_mid := hα.trans hαα_mid
  have hα_mid_lt : α_mid < α' := by dsimp [α_mid]; linarith
  have hP_compl_zero : P.real (survivalEvent ∩ (GoodRate (nu α'))ᶜ) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    have hev_M : ∀ᶠ M : ℝ in atTop,
        1 - δ ≤ (markovChainLaw (Measure.dirac [(M, false)]) κ).real (GoodRate (nu α_mid)) :=
      (hl α_mid hαα_mid).eventually (le_mem_nhds (show 1 - δ < 1 by linarith))
    obtain ⟨M, hM0, hM⟩ := ((eventually_ge_atTop (0 : ℝ)).and hev_M).exists
    have hM_compl :
        (markovChainLaw (Measure.dirac [(M, false)]) κ).real (GoodRate (nu α_mid))ᶜ ≤ δ := by
      rw [probReal_compl_eq_one_sub (measurableSet_goodRate _)]; linarith
    let FirstHitPrefix (s : ℕ) : Set (Π _ : Finset.Iic s, PopState) :=
      {p | (∀ j : Finset.Iic s, j.1 < s → maxMutant (p j) ≤ M) ∧
        M < maxMutant (p ⟨s, Finset.mem_Iic.2 le_rfl⟩)}
    have hFHP_meas : ∀ s : ℕ, MeasurableSet (FirstHitPrefix s) := fun s ↦ by
      rw [show FirstHitPrefix s =
          (⋂ j : {j : Finset.Iic s // j.1 < s},
            (fun p : Π _ : Finset.Iic s, PopState ↦ maxMutant (p j.1)) ⁻¹' Set.Iic M) ∩
          ((fun p : Π _ : Finset.Iic s, PopState ↦
              maxMutant (p ⟨s, Finset.mem_Iic.2 le_rfl⟩)) ⁻¹' Set.Ioi M) by
        ext p; simp [FirstHitPrefix]]
      exact (MeasurableSet.iInter fun j ↦
        (measurable_maxMutant.comp (measurable_pi_apply j.1)) measurableSet_Iic).inter
        ((measurable_maxMutant.comp (measurable_pi_apply _)) measurableSet_Ioi)
    let E_s : ℕ → Set (ℕ → PopState) := fun s ↦ Preorder.frestrictLe s ⁻¹' FirstHitPrefix s
    have hEs_meas : ∀ s : ℕ, MeasurableSet (E_s s) := fun s ↦
      (hFHP_meas s).preimage (Preorder.measurable_frestrictLe s)
    have hEs_disj : Pairwise (Function.onFun Disjoint E_s) := fun s₁ s₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [E_s, Set.mem_preimage, Preorder.frestrictLe_apply, FirstHitPrefix,
          Set.mem_ofPred_eq] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [h1.2, h2.1 ⟨s₁, Finset.mem_Iic.2 hlt.le⟩ hlt]
        · linarith [h2.2, h1.1 ⟨s₂, Finset.mem_Iic.2 hgt.le⟩ hgt]
    have hsub_union : survivalEvent ∩ (GoodRate (nu α'))ᶜ ⊆
        (⋃ s : ℕ, E_s s ∩ (GoodRate (nu α'))ᶜ) ∪
          (survivalEvent ∩ {ω | ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x}) := by
      intro ω ⟨hsurv, hbad⟩
      by_cases hex : ∃ t : ℕ, M < maxMutant (ω t)
      · classical
        refine Or.inl (Set.mem_iUnion.mpr ⟨Nat.find hex,
          ⟨fun j hj ↦ not_lt.mp (Nat.find_min hex hj), Nat.find_spec hex⟩, hbad⟩)
      · push Not at hex; exact Or.inr ⟨hsurv, M, hex⟩
    have hstep_le : ∀ s : ℕ,
        P.real (E_s s ∩ (GoodRate (nu α'))ᶜ) ≤ δ * P.real (E_s s) := fun s ↦ by
      have hsub_shift : E_s s ∩ (GoodRate (nu α'))ᶜ ⊆
          E_s s ∩ shiftPath s ⁻¹' (GoodRate (nu α_mid))ᶜ := fun ω ⟨hE, hbad⟩ ↦
        ⟨hE, fun hsh ↦ hbad (goodRate_of_shiftPath hα_mid_pos hα_mid_lt s hsh)⟩
      refine (measureReal_mono hsub_shift).trans ?_
      refine markovChainLaw_real_prefix_inter_shift_le (Measure.dirac [(f, false)]) κ s
        (hFHP_meas s) (measurableSet_goodRate _).compl hδ.le fun p hp ↦ ?_
      have hmono := hdom_mono M (p ⟨s, Finset.mem_Iic.2 le_rfl⟩)
        (popDom_singleton_of_lt_maxMutant hM0 hp.2)
        (measurableSet_goodRate (nu α_mid)) (measurableSet_goodRate (nu α_mid))
        fun hdom hω₁ ↦ goodRate_mono_of_popDom (nu_pos hα_mid_pos) hdom hω₁
      rw [probReal_compl_eq_one_sub (measurableSet_goodRate _)]
      linarith [hM_compl, probReal_compl_eq_one_sub (measurableSet_goodRate (nu α_mid))
        (μ := markovChainLaw (Measure.dirac [(M, false)]) κ)]
    have hEs_sum_enn : ∑' s : ℕ, P (E_s s) ≤ 1 := by
      rw [← MeasureTheory.measure_iUnion hEs_disj hEs_meas]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hEs_summ : Summable fun s : ℕ ↦ P.real (E_s s) :=
      ENNReal.summable_toReal (hEs_sum_enn.trans_lt ENNReal.one_lt_top).ne
    have hEs_sum_le : ∑' s : ℕ, P.real (E_s s) ≤ 1 := by
      have h_eq : ∑' s : ℕ, P.real (E_s s) = (∑' s : ℕ, P (E_s s)).toReal := by
        simp only [Measure.real_def]
        exact (ENNReal.tsum_toReal_eq (fun s ↦ measure_ne_top P _)).symm
      rw [h_eq]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hEs_sum_enn).trans_eq ENNReal.toReal_one
    have hterm_summ : Summable fun s : ℕ ↦ P.real (E_s s ∩ (GoodRate (nu α'))ᶜ) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hstep_le (hEs_summ.mul_left δ)
    have hP_null_enn : P (survivalEvent ∩ {ω | ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x}) = 0 :=
      (measureReal_eq_zero_iff).mp hnull
    have hP_cov :
        P (survivalEvent ∩ (GoodRate (nu α'))ᶜ) ≤ ∑' s : ℕ, P (E_s s ∩ (GoodRate (nu α'))ᶜ) := by
      calc P (survivalEvent ∩ (GoodRate (nu α'))ᶜ)
          ≤ P ((⋃ s : ℕ, E_s s ∩ (GoodRate (nu α'))ᶜ) ∪
              (survivalEvent ∩ {ω | ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x})) :=
            measure_mono hsub_union
        _ ≤ P (⋃ s : ℕ, E_s s ∩ (GoodRate (nu α'))ᶜ) +
              P (survivalEvent ∩ {ω | ∃ x : ℝ, ∀ t : ℕ, maxMutant (ω t) ≤ x}) :=
            measure_union_le _ _
        _ = P (⋃ s : ℕ, E_s s ∩ (GoodRate (nu α'))ᶜ) := by rw [hP_null_enn, add_zero]
        _ ≤ ∑' s : ℕ, P (E_s s ∩ (GoodRate (nu α'))ᶜ) := measure_iUnion_le _
    have hP_real :
        P.real (survivalEvent ∩ (GoodRate (nu α'))ᶜ) ≤
          ∑' s : ℕ, P.real (E_s s ∩ (GoodRate (nu α'))ᶜ) := by
      have hne : ∑' s : ℕ, P (E_s s ∩ (GoodRate (nu α'))ᶜ) ≠ ⊤ := by
        have h_eq : ∑' s : ℕ, P (E_s s ∩ (GoodRate (nu α'))ᶜ) =
            ∑' s : ℕ, ENNReal.ofReal (P.real (E_s s ∩ (GoodRate (nu α'))ᶜ)) :=
          tsum_congr fun s ↦ by rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hterm_summ]
        exact ENNReal.ofReal_ne_top
      have h1 := ENNReal.toReal_mono hne hP_cov
      rwa [ENNReal.tsum_toReal_eq fun s ↦ measure_ne_top P _] at h1
    calc P.real (survivalEvent ∩ (GoodRate (nu α'))ᶜ)
        ≤ ∑' s : ℕ, P.real (E_s s ∩ (GoodRate (nu α'))ᶜ) := hP_real
      _ ≤ ∑' s : ℕ, δ * P.real (E_s s) :=
          hterm_summ.tsum_le_tsum hstep_le (hEs_summ.mul_left δ)
      _ = δ * ∑' s : ℕ, P.real (E_s s) := tsum_mul_left
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hEs_sum_le hδ.le
      _ = δ := mul_one δ
  have hP_null : P (survivalEvent ∩ (GoodRate (nu α'))ᶜ) = 0 :=
    (measureReal_eq_zero_iff).mp hP_compl_zero
  have hae : ∀ᵐ ω ∂P, ω ∉ survivalEvent ∩ (GoodRate (nu α'))ᶜ :=
    ae_iff.mpr (by
      rwa [show {a : ℕ → PopState | ¬(a ∉ survivalEvent ∩ (GoodRate (nu α'))ᶜ)} =
          survivalEvent ∩ (GoodRate (nu α'))ᶜ by ext; simp])
  exact hae.mono fun ω hω hs ↦ by_contra fun hbad ↦ hω ⟨hs, hbad⟩

/-- `Eq:main1` for `FMM`: almost surely on survival,
`∀ᶠ t in atTop, nu α' ≤ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)` for every `α' > α`.
-/
theorem eqMain1_fmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {α' : ℝ}
    (hα' : α < α') {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) (f : ℝ) :
    ∀ᵐ ω ∂(fmmLaw β μ f), ω ∈ survivalEvent →
      ∀ᶠ t : ℕ in atTop, nu α' ≤ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) := by
  rw [fmmLaw_apply]
  exact eqMain1_of_stepKernel α hα hα' f (fmmStepKernel β μ)
    ((fmmLaw_apply β μ f).symm ▸ fmm_survival_inter_bounded_maxMutant_real_eq_zero β μ hβ₀
      (measureReal_Ioi_pos_of_hasRegularlyVaryingRightTail hμ) f)
    (fun M s hdom _ _ hE₁ hE₂ hmono ↦
      (fmmLaw_apply β μ M).symm ▸ fmmLaw_real_le_markovChainLaw_of_popDom_of_mono β μ M hdom
        hE₁ hE₂ hmono)
    (fun α_mid hlt ↦ by
      simpa only [fmmLaw_apply, GoodRate] using eqMainl_fmm α hα hlt hμ β hβ₀ hβ₁)

/-- `Eq:main1` for `MMM`: almost surely on survival,
`∀ᶠ t in atTop, nu α' ≤ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)` for every `α' > α`.
-/
theorem eqMain1_mmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {α' : ℝ}
    (hα' : α < α') {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) (f : ℝ) :
    ∀ᵐ ω ∂(mmmLaw β μ f), ω ∈ survivalEvent →
      ∀ᶠ t : ℕ in atTop, nu α' ≤ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) := by
  rw [mmmLaw_apply]
  exact eqMain1_of_stepKernel α hα hα' f (mmmStepKernel β μ)
    ((mmmLaw_apply β μ f).symm ▸ mmm_survival_inter_bounded_maxMutant_real_eq_zero β μ hβ₀
      (measureReal_Ioi_pos_of_hasRegularlyVaryingRightTail hμ) f)
    (fun M s hdom _ _ hE₁ hE₂ hmono ↦
      (mmmLaw_apply β μ M).symm ▸ mmmLaw_real_le_markovChainLaw_of_popDom_of_mono β μ M hdom
        hE₁ hE₂ hmono)
    (fun α_mid hlt ↦ by
      simpa only [mmmLaw_apply, GoodRate] using eqMainl_mmm α hα hlt hμ β hβ₀ hβ₁)

/-- `Eq:main1` (`EReal` `liminf` form) for `FMM`. -/
theorem eqMain1_fmm_liminf {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {α' : ℝ} (hα' : α < α') {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L)
    (β : unitInterval) (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) (f : ℝ) :
    ∀ᵐ ω ∂(fmmLaw β μ f), ω ∈ survivalEvent →
      (nu α' : EReal) ≤
        Filter.liminf
          (fun t : ℕ ↦ ((Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) : ℝ) : EReal))
          atTop :=
  (eqMain1_fmm α hα hα' hμ β hβ₀ hβ₁ f).mono fun _ hω hs ↦
    Filter.le_liminf_of_le (h := (hω hs).mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht)

/-- `Eq:main1` (`EReal` `liminf` form) for `MMM`. -/
theorem eqMain1_mmm_liminf {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {α' : ℝ} (hα' : α < α') {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L)
    (β : unitInterval) (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) (f : ℝ) :
    ∀ᵐ ω ∂(mmmLaw β μ f), ω ∈ survivalEvent →
      (nu α' : EReal) ≤
        Filter.liminf
          (fun t : ℕ ↦ ((Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) : ℝ) : EReal))
          atTop :=
  (eqMain1_mmm α hα hα' hμ β hβ₀ hβ₁ f).mono fun _ hω hs ↦
    Filter.le_liminf_of_le (h := (hω hs).mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht)

end MainLowerBounds

end Papers.arxiv_2212_02631

end
