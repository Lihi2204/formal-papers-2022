module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Naby Ndiaye, El Houcine Bergou,
   Mounir Ghogho, Hajar El Hammouti, "Age-of-Updates Optimization for UAV-assisted Networks",
   arXiv:2209.05370, https://arxiv.org/abs/2209.05370. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2209_05370.AgeOfUpdates
public import Papers.arxiv_2209_05370.ProblemFormulation

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Joint Association and Position Scheduling (JAS) Algorithm

This module formalizes the probabilistic association procedures (**U2B** and **I2U**) and the
finite-horizon joint association realization of Algorithm 1 (**JAS**) from Section V of
*Age-of-Updates Optimization for UAV-assisted Networks* (`arXiv:2209.05370`).

## Main declarations

* **U2B procedure**: `Papers.arxiv_2209_05370.unitUniformMeasure`,
  `Papers.arxiv_2209_05370.u2bEvent`, `Papers.arxiv_2209_05370.u2bIndicator`,
  `Papers.arxiv_2209_05370.u2bEvent_prob`, `Papers.arxiv_2209_05370.u2bIndicator_isBernoulli`.
* **I2U procedure**: `Papers.arxiv_2209_05370.i2uWeights`, `Papers.arxiv_2209_05370.i2uPmf`,
  `Papers.arxiv_2209_05370.i2uIndicator`, `Papers.arxiv_2209_05370.i2uIndicator_isBernoulli`,
  `Papers.arxiv_2209_05370.quantizedVirtualList`, `Papers.arxiv_2209_05370.uniformListPmf`,
  `Papers.arxiv_2209_05370.exampleVirtualList` (`U = 3`, `a_i^* = (0.3, 0.2, 0.1)`).
* **JAS (Algorithm 1)**: `Papers.arxiv_2209_05370.JasSample`,
  `Papers.arxiv_2209_05370.jasMeasure`, `Papers.arxiv_2209_05370.jasDeviceUavIndicator`,
  `Papers.arxiv_2209_05370.jasUavBsIndicator`,
  `Papers.arxiv_2209_05370.jasJointIndicator_iIndepFun`,
  `Papers.arxiv_2209_05370.jas_expected_deviceUavAoU_succ`,
  `Papers.arxiv_2209_05370.jas_expected_globalAoU_eq`,
  `Papers.arxiv_2209_05370.jas_sum_expected_globalAoU_eq_objective`.

## Source correspondence

* Section V (U2B, I2U, and Algorithm 1 JAS): formalized across sections `U2B`, `I2U`, and `JAS`
  matching the main declarations above.

## Formalization Notes

None for Section V (the U2B, I2U, and JAS scheduling procedures formalized in this module).
-/

@[expose] public section

namespace Papers.arxiv_2209_05370

open MeasureTheory ProbabilityTheory

section U2B

/-- Uniform probability measure on `[0, 1] ⊂ ℝ`, obtained by restricting Lebesgue measure. -/
noncomputable def unitUniformMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
/-- Unfolding lemma for `unitUniformMeasure`. -/
theorem unitUniformMeasure_def :
    unitUniformMeasure = MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- The uniform `[0, 1]` measure `unitUniformMeasure` is a probability measure. -/
theorem unitUniformMeasure_isProbability : IsProbabilityMeasure unitUniformMeasure :=
  ⟨by rw [unitUniformMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]⟩

/-- Thresholding event `{x : ℝ | x < b}` used by the U2B procedure to link a UAV to the BS. -/
def u2bEvent (b : ℝ) : Set ℝ := Set.Iio b
/-- Unfolding lemma for `u2bEvent`. -/
theorem u2bEvent_def (b : ℝ) : u2bEvent b = Set.Iio b := rfl
/-- Membership characterization for `u2bEvent`. -/
@[simp, grind =] lemma mem_u2bEvent_iff {b x : ℝ} : x ∈ u2bEvent b ↔ x < b := Iff.rfl

/-- Indicator random variable of the U2B association event `{x | x < b}` on `ℝ`. -/
noncomputable def u2bIndicator (b : ℝ) : ℝ → ℝ := (u2bEvent b).indicator (fun _ => 1)
/-- Unfolding lemma for `u2bIndicator`. -/
theorem u2bIndicator_def (b : ℝ) : u2bIndicator b = (u2bEvent b).indicator (fun _ => 1) := rfl
/-- Pointwise evaluation of `u2bIndicator`. -/
@[simp, grind =] lemma u2bIndicator_apply (b x : ℝ) :
    u2bIndicator b x = if x < b then 1 else 0 := by
  simp [u2bIndicator, u2bEvent, Set.indicator_apply]
/-- Measurability of the U2B threshold indicator `u2bIndicator b`. -/
lemma u2bIndicator_measurable (b : ℝ) : Measurable (u2bIndicator b) :=
  measurable_const.indicator measurableSet_Iio

/-- Under `unitUniformMeasure`, the U2B event has probability `b` whenever `0 ≤ b ≤ 1`. -/
theorem u2bEvent_prob {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    unitUniformMeasure.real (u2bEvent b) = b := by
  change (unitUniformMeasure (u2bEvent b)).toReal = b
  rw [unitUniformMeasure_def, u2bEvent_def, Measure.restrict_apply measurableSet_Iio]
  rw [show Set.Iio b ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) b by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨hxb, hx0, _⟩ => ⟨hx0, hxb⟩, fun ⟨hx0, hxb⟩ => ⟨hxb, hx0, hxb.le.trans hb1⟩⟩,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hb0]

/-- For `0 ≤ b ≤ 1`, `u2bIndicator b` is a Bernoulli indicator with parameter `b`. -/
theorem u2bIndicator_isBernoulli {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsBernoulliIndicator (u2bIndicator b) b unitUniformMeasure :=
  ⟨u2bIndicator_measurable b, fun x => by by_cases hx : x < b <;> simp [hx], by
    change ∫ x, (u2bEvent b).indicator (1 : ℝ → ℝ) x ∂unitUniformMeasure = b
    rw [u2bEvent_def, integral_indicator_one measurableSet_Iio]; exact u2bEvent_prob hb0 hb1⟩

end U2B

section I2U

/-- Categorical weights on `Option U` for the I2U procedure (`none` = no UAV). -/
def i2uWeights {U : Type*} [Fintype U] (a : U → ℝ) : Option U → ℝ
  | none => 1 - ∑ u : U, a u
  | some u => a u
/-- Weight assigned by `i2uWeights` to the non-association outcome `none`. -/
@[simp, grind =] lemma i2uWeights_none {U : Type*} [Fintype U] (a : U → ℝ) :
    i2uWeights a none = 1 - ∑ u : U, a u := rfl
/-- Weight assigned by `i2uWeights` to UAV `u`. -/
@[simp, grind =] lemma i2uWeights_some {U : Type*} [Fintype U] (a : U → ℝ) (u : U) :
    i2uWeights a (some u) = a u := rfl

/-- Categorical PMF on `Option U` implementing the I2U rule for `a` (`0 ≤ a u`, `∑ u, a u ≤ 1`). -/
noncomputable def i2uPmf {U : Type*} [Fintype U] (a : U → ℝ)
    (ha₀ : ∀ u, 0 ≤ a u) (ha₁ : ∑ u : U, a u ≤ 1) : PMF (Option U) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (i2uWeights a x)) (by
    rw [Fintype.sum_option, i2uWeights_none]; simp only [i2uWeights_some]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => ha₀ u),
      ← ENNReal.ofReal_add (sub_nonneg.mpr ha₁) (Finset.sum_nonneg fun u _ => ha₀ u)]; simp)
/-- Probability mass assigned by `i2uPmf` to `some u`. -/
@[simp] theorem i2uPmf_some_eq {U : Type*} [Fintype U] {a : U → ℝ} (ha₀ : ∀ u, 0 ≤ a u)
    (ha₁ : ∑ u : U, a u ≤ 1) (u : U) : i2uPmf a ha₀ ha₁ (some u) = ENNReal.ofReal (a u) := rfl
/-- Probability mass assigned by `i2uPmf` to the non-association outcome `none`. -/
@[simp] theorem i2uPmf_none_eq {U : Type*} [Fintype U] {a : U → ℝ} (ha₀ : ∀ u, 0 ≤ a u)
    (ha₁ : ∑ u : U, a u ≤ 1) : i2uPmf a ha₀ ha₁ none = ENNReal.ofReal (1 - ∑ u : U, a u) := rfl

/-- Binary indicator `1_{ω = some u}` extracting UAV-`u` association from an I2U draw. -/
def i2uIndicator {U : Type*} [DecidableEq U] (u : U) (ω : Option U) : ℝ :=
  if ω = some u then 1 else 0
/-- Unfolding lemma for `i2uIndicator`. -/
theorem i2uIndicator_def {U : Type*} [DecidableEq U] (u : U) (ω : Option U) :
    i2uIndicator u ω = if ω = some u then 1 else 0 := rfl
/-- Evaluation of `i2uIndicator` on `some v`. -/
@[simp, grind =] lemma i2uIndicator_some {U : Type*} [DecidableEq U] (u v : U) :
    i2uIndicator u (some v) = if v = u then 1 else 0 := by simp [i2uIndicator]
/-- Evaluation of `i2uIndicator` on `none`. -/
@[simp, grind =] lemma i2uIndicator_none {U : Type*} [DecidableEq U] (u : U) :
    i2uIndicator u none = 0 := by simp [i2uIndicator]

/-- Any single I2U draw associates the IoT device with at most one UAV. -/
theorem i2uIndicator_sum_le_one {U : Type*} [Fintype U] [DecidableEq U] (ω : Option U) :
    ∑ u : U, i2uIndicator u ω ≤ 1 := by cases ω with | none => simp | some _ => simp

/-- Under `(i2uPmf a ha₀ ha₁).toMeasure` with the discrete measurable space on `Option U`,
`if ω = some u then 1 else 0` is Bernoulli(`a u`). -/
theorem i2uIndicator_isBernoulli {U : Type*} [Fintype U] [DecidableEq U]
    {a : U → ℝ} (ha₀ : ∀ u, 0 ≤ a u) (ha₁ : ∑ u : U, a u ≤ 1) (u : U) :
    let : MeasurableSpace (Option U) := ⊤
    IsBernoulliIndicator (fun ω : Option U => if ω = some u then (1 : ℝ) else 0)
      (a u) (i2uPmf a ha₀ ha₁).toMeasure := by
  let : MeasurableSpace (Option U) := ⊤
  exact ⟨measurable_from_top,
    fun ω => by by_cases h : ω = some u <;> simp [h],
    by rw [PMF.integral_eq_sum]; simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ↓reduceIte,
       Finset.sum_ite_eq', Finset.mem_univ, i2uPmf_some_eq, ENNReal.toReal_ofReal (ha₀ u)]⟩

/-- Virtual list for quantized I2U (`counts u` copies of `some u`, `noneCount` of `none`). -/
noncomputable def quantizedVirtualList {U : Type*} [Fintype U]
    (counts : U → ℕ) (noneCount : ℕ) : List (Option U) :=
  (Finset.univ.toList.flatMap fun u => List.replicate (counts u) (some u)) ++
    List.replicate noneCount none
/-- Unfolding lemma for `quantizedVirtualList`. -/
theorem quantizedVirtualList_def {U : Type*} [Fintype U] (counts : U → ℕ) (noneCount : ℕ) :
    quantizedVirtualList counts noneCount = (Finset.univ.toList.flatMap fun u =>
      List.replicate (counts u) (some u)) ++ List.replicate noneCount none := rfl

private lemma list_sum_map_toList {U : Type*} [Fintype U] (f : U → ℕ) :
    (Finset.univ.toList.map f).sum = ∑ u : U, f u := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Total length of `quantizedVirtualList counts noneCount` is `(∑ u, counts u) + noneCount`. -/
theorem quantizedVirtualList_length {U : Type*} [Fintype U] (counts : U → ℕ) (noneCount : ℕ) :
    (quantizedVirtualList counts noneCount).length = (∑ u : U, counts u) + noneCount := by
  rw [quantizedVirtualList_def, List.length_append, List.length_flatMap, List.length_replicate]
  simp only [List.length_replicate]; rw [list_sum_map_toList]

/-- Multiplicity of `some u` in `quantizedVirtualList counts noneCount` is `counts u`. -/
theorem quantizedVirtualList_count_some {U : Type*} [Fintype U] [DecidableEq U]
    (counts : U → ℕ) (noneCount : ℕ) (u : U) :
    (quantizedVirtualList counts noneCount).count (some u) = counts u := by
  rw [quantizedVirtualList_def, List.count_append]
  have h_flat : ∀ l : List U, l.Nodup → (l.flatMap fun v =>
      List.replicate (counts v) (some v)).count (some u) = if u ∈ l then counts u else 0 :=
    fun l hl => by induction l with | nil => simp | cons v t ih =>
      rw [List.nodup_cons] at hl; rw [List.flatMap_cons, List.count_append, ih hl.2]
      by_cases huv : u = v
      · subst huv; simp [hl.1]
      · simp [List.count_replicate, Ne.symm huv, huv]
  simp [List.count_replicate, h_flat _ (Finset.nodup_toList Finset.univ)]

/-- Multiplicity of `none` in `quantizedVirtualList counts noneCount` is `noneCount`. -/
theorem quantizedVirtualList_count_none {U : Type*} [Fintype U] [DecidableEq U]
    (counts : U → ℕ) (noneCount : ℕ) :
    (quantizedVirtualList counts noneCount).count none = noneCount := by
  rw [quantizedVirtualList_def, List.count_append, List.count_eq_zero.mpr (by simp), zero_add]
  simp

/-- Uniform probability mass function obtained by sampling uniformly from a nonempty list `L`. -/
noncomputable def uniformListPmf {α : Type*} (L : List α) (hL : 0 < L.length) : PMF α :=
  (PMF.ofFintype (fun _ : Fin L.length => ((L.length : ENNReal))⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hL.ne')
      (ENNReal.natCast_ne_top L.length))).map (fun j => L[j])

private lemma sum_beq_fin_eq_count {α : Type*} [BEq α] [LawfulBEq α] (L : List α) (x : α)
    (c : ENNReal) :
    (∑ j : Fin L.length, if x == L[j] then c else 0) = (L.count x : ENNReal) * c := by
  induction L with | nil => simp | cons a t ih =>
    change (∑ j : Fin (t.length + 1), if x == (a :: t)[j] then c else 0) = _; rw [Fin.sum_univ_succ]
    change (if x == a then c else 0) + (∑ j : Fin t.length, if x == t[j] then c else 0) = _
    rw [ih, List.count_cons]; by_cases hax : a = x
    · subst hax; simp [add_mul, add_comm]
    · simp [beq_false_of_ne hax, beq_false_of_ne (Ne.symm hax)]

/-- Probability assigned to `x` by `uniformListPmf L hL` is `(L.count x : ENNReal) / L.length`. -/
theorem uniformListPmf_apply {α : Type*} [BEq α] [LawfulBEq α] (L : List α) (hL : 0 < L.length)
    (x : α) : uniformListPmf L hL x = (L.count x : ENNReal) / L.length := by
  classical
  rw [uniformListPmf, PMF.map_apply, tsum_fintype]; simp only [PMF.ofFintype_apply, div_eq_mul_inv]
  have hsum : (∑ j : Fin L.length, if x = L[j] then (L.length : ENNReal)⁻¹ else 0) =
      ∑ j : Fin L.length, if x == L[j] then (L.length : ENNReal)⁻¹ else 0 :=
    Finset.sum_congr rfl fun j _ => by by_cases h : x = L[j] <;> simp [h]
  rw [hsum, sum_beq_fin_eq_count]

/-- Uniform sampling from `quantizedVirtualList counts noneCount` realizes `i2uPmf a ha₀ ha₁`
whenever `a u = counts u / ((∑ v, counts v) + noneCount)`. -/
theorem uniformListPmf_quantizedVirtualList_eq_i2uPmf {U : Type*} [Fintype U]
    (counts : U → ℕ) (noneCount : ℕ) (hPos : 0 < (∑ u : U, counts u) + noneCount)
    {a : U → ℝ} (ha₀ : ∀ u, 0 ≤ a u) (ha₁ : ∑ u : U, a u ≤ 1)
    (ha_eq : ∀ u, a u = (counts u : ℝ) / (((∑ v : U, counts v : ℕ) + noneCount : ℕ) : ℝ)) :
    uniformListPmf (quantizedVirtualList counts noneCount)
        (by rw [quantizedVirtualList_length]; exact hPos) = i2uPmf a ha₀ ha₁ := by
  let : DecidableEq U := Classical.typeDecidableEq U; let N : ℕ := (∑ u : U, counts u) + noneCount
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hPos
  ext x; rw [uniformListPmf_apply, quantizedVirtualList_length counts noneCount]
  cases x with
  | some u => rw [quantizedVirtualList_count_some, i2uPmf_some_eq, ha_eq u,
      ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  | none =>
    rw [quantizedVirtualList_count_none, i2uPmf_none_eq]
    have hnone_real : 1 - ∑ u : U, a u = (noneCount : ℝ) / (N : ℝ) := by
      rw [show ∑ u : U, a u = ((∑ u : U, counts u : ℕ) : ℝ) / (N : ℝ) by
        simp_rw [ha_eq, ← Finset.sum_div]; norm_cast]
      have hN_eq : (N : ℝ) = ((∑ u : U, counts u : ℕ) : ℝ) + (noneCount : ℝ) := by simp [N]
      field_simp [hN_pos.ne']; linarith
    rw [hnone_real, ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]

/-- Explicit virtual multiset from the I2U illustration (`U = 3`, `(3, 2, 1)`, `noneCount = 4`). -/
noncomputable def exampleVirtualList : List (Option (Fin 3)) := quantizedVirtualList ![3, 2, 1] 4
/-- Total size (`10`) and multiplicities (`3, 2, 1, 4`) of `exampleVirtualList`. -/
theorem exampleVirtualList_counts :
    exampleVirtualList.length = 10 ∧ exampleVirtualList.count (some 0) = 3 ∧
      exampleVirtualList.count (some 1) = 2 ∧ exampleVirtualList.count (some 2) = 1 ∧
      exampleVirtualList.count none = 4 := by
  refine ⟨by rw [exampleVirtualList, quantizedVirtualList_length, Fin.sum_univ_three]; norm_num,
    ?_, ?_, ?_, by rw [exampleVirtualList, quantizedVirtualList_count_none]⟩ <;>
  · rw [exampleVirtualList, quantizedVirtualList_count_some]; rfl

/-- Association probability vector `(0.3, 0.2, 0.1)` from the I2U illustration. -/
noncomputable def exampleI2uProbs : Fin 3 → ℝ := ![3 / 10, 2 / 10, 1 / 10]
/-- Nonnegativity and sub-stochasticity of `exampleI2uProbs`. -/
theorem exampleI2uProbs_valid :
    (∀ u : Fin 3, 0 ≤ exampleI2uProbs u) ∧ ∑ u : Fin 3, exampleI2uProbs u ≤ 1 :=
  ⟨fun u => by fin_cases u <;> norm_num [exampleI2uProbs],
   by rw [Fin.sum_univ_three]; norm_num [exampleI2uProbs]⟩

/-- Uniform sampling from `exampleVirtualList` coincides with `i2uPmf exampleI2uProbs`. -/
theorem exampleVirtualList_pmf_eq_i2uPmf :
    uniformListPmf exampleVirtualList (by rw [exampleVirtualList_counts.1]; norm_num) =
      i2uPmf exampleI2uProbs exampleI2uProbs_valid.1 exampleI2uProbs_valid.2 := by
  refine uniformListPmf_quantizedVirtualList_eq_i2uPmf ![3, 2, 1] 4 (by norm_num)
    exampleI2uProbs_valid.1 exampleI2uProbs_valid.2 fun u => ?_
  fin_cases u <;> norm_num [exampleI2uProbs, Fin.sum_univ_three]

end I2U

section JAS

/-- Sample outcome of the finite-horizon Joint Association and Position Scheduling (JAS)
realization across slots `0, ..., K`. -/
@[ext] structure JasSample (I U : Type*) (K : ℕ) where
  /-- I2U association draw for slot `k` and IoT device `i`. -/
  deviceChoice : Fin (K + 1) → I → Option U
  /-- U2B uniform draw in `[0, 1]` for slot `k` and UAV `u`. -/
  uavDraw : Fin (K + 1) → U → ℝ

/-- Equivalence between `JasSample I U K` and the product sample space. -/
def jasSampleEquiv (I U : Type*) (K : ℕ) :
    JasSample I U K ≃ (Fin (K + 1) → I → Option U) × (Fin (K + 1) → U → ℝ) where
  toFun s := (s.deviceChoice, s.uavDraw); invFun p := ⟨p.1, p.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by cases p; rfl

/-- Canonical measurable space on `JasSample I U K`. -/
instance instMeasurableSpaceJasSample (I U : Type*) (K : ℕ) :
    MeasurableSpace (JasSample I U K) :=
  let : MeasurableSpace (Option U) := ⊤; MeasurableSpace.comap (jasSampleEquiv I U K) inferInstance

private def jasSampleMeasurableEquiv (I U : Type*) (K : ℕ) :
    @MeasurableEquiv (JasSample I U K) ((Fin (K + 1) → I → Option U) × (Fin (K + 1) → U → ℝ))
      (instMeasurableSpaceJasSample I U K) (let : MeasurableSpace (Option U) := ⊤; inferInstance) :=
  let : MeasurableSpace (Option U) := ⊤
  { toEquiv := jasSampleEquiv I U K, measurable_toFun := comap_measurable _,
    measurable_invFun := fun s ⟨t, ht, hst⟩ => by
      rwa [show (jasSampleEquiv I U K).symm ⁻¹' s = t by ext p; rw [← hst]; simp [jasSampleEquiv]] }

/-- Joint product probability measure on `JasSample I U K` realizing independent per-slot I2U
draws (`i2uPmf`) and independent per-slot U2B draws (`unitUniformMeasure`). -/
noncomputable def jasMeasure {I U : Type*} [Fintype I] [Fintype U] (K : ℕ)
    (a : I → U → ℕ → ℝ) (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) : Measure (JasSample I U K) :=
  let : MeasurableSpace (Option U) := ⊤
  let μI2U : Measure (Fin (K + 1) → I → Option U) :=
    Measure.pi fun k : Fin (K + 1) => Measure.pi fun i : I =>
      (i2uPmf (fun u => a i u k.1) (fun u => ha₀ i u k.1 (Nat.le_of_lt_succ k.2))
        (ha₁ i k.1 (Nat.le_of_lt_succ k.2))).toMeasure
  let μU2B : Measure (Fin (K + 1) → U → ℝ) := Measure.pi fun _ => Measure.pi fun _ =>
    unitUniformMeasure
  (μI2U.prod μU2B).map (jasSampleEquiv I U K).symm

/-- The joint JAS measure `jasMeasure` is a probability measure. -/
theorem jasMeasure_isProbability {I U : Type*} [Fintype I] [Fintype U] (K : ℕ)
    {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) :
    IsProbabilityMeasure (jasMeasure K a ha₀ ha₁) := by
  let : MeasurableSpace (Option U) := ⊤
  have : IsProbabilityMeasure unitUniformMeasure := unitUniformMeasure_isProbability
  have hme_symm : Measurable (jasSampleEquiv I U K).symm :=
    (jasSampleMeasurableEquiv I U K).symm.measurable
  exact ⟨by rw [jasMeasure, Measure.map_apply hme_symm .univ, Set.preimage_univ, measure_univ]⟩

/-- Finite-horizon truncation of `p : ℕ → ℝ`, matching `p` for `m ≤ K` and `0` for `m > K`. -/
def horizonTruncProb (K : ℕ) (p : ℕ → ℝ) (m : ℕ) : ℝ := if m ≤ K then p m else 0
/-- Within `m ≤ K`, `horizonTruncProb K p m` agrees with `p m`. -/
@[simp] lemma horizonTruncProb_of_le {K : ℕ} (p : ℕ → ℝ) {m : ℕ} (hm : m ≤ K) :
    horizonTruncProb K p m = p m := by simp [horizonTruncProb, hm]
/-- Beyond `K < m`, `horizonTruncProb K p m` vanishes. -/
@[simp] lemma horizonTruncProb_of_gt {K : ℕ} (p : ℕ → ℝ) {m : ℕ} (hm : K < m) :
    horizonTruncProb K p m = 0 := by simp [horizonTruncProb, Nat.not_le_of_gt hm]

/-- Device-to-UAV association indicator `A_{i,u}[m]` on `JasSample I U K` (zero for `m > K`). -/
def jasDeviceUavIndicator {I U : Type*} [DecidableEq U] (K : ℕ) (i : I) (u : U) :
    ℕ → JasSample I U K → ℝ
  | m, ω => if h : m ≤ K then
      if ω.deviceChoice ⟨m, Nat.lt_succ_of_le h⟩ i = some u then 1 else 0 else 0
/-- Evaluation of `jasDeviceUavIndicator` within `m ≤ K`. -/
@[simp] lemma jasDeviceUavIndicator_of_le {I U : Type*} [DecidableEq U] {K : ℕ} (i : I) (u : U)
    {m : ℕ} (hm : m ≤ K) (ω : JasSample I U K) : jasDeviceUavIndicator K i u m ω =
      if ω.deviceChoice ⟨m, Nat.lt_succ_of_le hm⟩ i = some u then 1 else 0 := by
  simp [jasDeviceUavIndicator, hm]
/-- Evaluation of `jasDeviceUavIndicator` beyond `K < m`. -/
@[simp] lemma jasDeviceUavIndicator_of_gt {I U : Type*} [DecidableEq U] {K : ℕ} (i : I) (u : U)
    {m : ℕ} (hm : K < m) (ω : JasSample I U K) :
    jasDeviceUavIndicator K i u m ω = 0 := by simp [jasDeviceUavIndicator, Nat.not_le_of_gt hm]

/-- UAV-to-BS association indicator `B_u[m]` on `JasSample I U K` (zero for `m > K`). -/
noncomputable def jasUavBsIndicator {I U : Type*} (K : ℕ) (b : U → ℕ → ℝ) (u : U) :
    ℕ → JasSample I U K → ℝ
  | m, ω => if h : m ≤ K then u2bIndicator (b u m) (ω.uavDraw ⟨m, Nat.lt_succ_of_le h⟩ u) else 0
/-- Evaluation of `jasUavBsIndicator` within `m ≤ K`. -/
@[simp] lemma jasUavBsIndicator_of_le {I U : Type*} {K : ℕ} (b : U → ℕ → ℝ) (u : U)
    {m : ℕ} (hm : m ≤ K) (ω : JasSample I U K) : jasUavBsIndicator K b u m ω =
      u2bIndicator (b u m) (ω.uavDraw ⟨m, Nat.lt_succ_of_le hm⟩ u) := by
  simp [jasUavBsIndicator, hm]
/-- Evaluation of `jasUavBsIndicator` beyond `K < m`. -/
@[simp] lemma jasUavBsIndicator_of_gt {I U : Type*} {K : ℕ} (b : U → ℕ → ℝ) (u : U)
    {m : ℕ} (hm : K < m) (ω : JasSample I U K) :
    jasUavBsIndicator K b u m ω = 0 := by simp [jasUavBsIndicator, Nat.not_le_of_gt hm]

/-- At every sample point `ω` and slot `m`, `jasDeviceUavIndicator` chooses at most one UAV. -/
theorem jasDeviceUavIndicator_sum_le_one {I U : Type*} [Fintype U] [DecidableEq U]
    (K : ℕ) (i : I) (m : ℕ) (ω : JasSample I U K) :
    ∑ u : U, jasDeviceUavIndicator K i u m ω ≤ 1 := by
  by_cases hm : m ≤ K
  · simp only [jasDeviceUavIndicator_of_le i _ hm]
    simpa [i2uIndicator] using i2uIndicator_sum_le_one (ω.deviceChoice ⟨m, Nat.lt_succ_of_le hm⟩ i)
  · simp [jasDeviceUavIndicator_of_gt i _ (Nat.lt_of_not_ge hm)]

private lemma measurable_deviceChoice {I U : Type*} (K : ℕ) (k : Fin (K + 1)) (i : I) :
    let : MeasurableSpace (Option U) := ⊤
    Measurable (fun s : JasSample I U K => s.deviceChoice k i) := by
  let : MeasurableSpace (Option U) := ⊤
  exact (show Measurable (fun p : (Fin (K + 1) → I → Option U) × (Fin (K + 1) → U → ℝ) =>
    p.1 k i) from by fun_prop).comp (jasSampleMeasurableEquiv I U K).measurable
private lemma measurable_uavDraw {I U : Type*} (K : ℕ) (k : Fin (K + 1)) (u : U) :
    Measurable (fun s : JasSample I U K => s.uavDraw k u) := by
  let : MeasurableSpace (Option U) := ⊤
  exact (show Measurable (fun p : (Fin (K + 1) → I → Option U) × (Fin (K + 1) → U → ℝ) =>
    p.2 k u) from by fun_prop).comp (jasSampleMeasurableEquiv I U K).measurable

private lemma jas_map_deviceChoice {I U : Type*} [Fintype I] [Fintype U] (K : ℕ)
    {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) (k : Fin (K + 1)) (i : I) :
    let : MeasurableSpace (Option U) := ⊤
    (jasMeasure K a ha₀ ha₁).map (fun s : JasSample I U K => s.deviceChoice k i) =
      (i2uPmf (fun u => a i u k.1) (fun u => ha₀ i u k.1 (Nat.le_of_lt_succ k.2))
        (ha₁ i k.1 (Nat.le_of_lt_succ k.2))).toMeasure := by
  let : MeasurableSpace (Option U) := ⊤
  have : IsProbabilityMeasure unitUniformMeasure := unitUniformMeasure_isProbability
  let μslot : Fin (K + 1) → Measure (I → Option U) := fun k' => Measure.pi fun i' : I =>
    (i2uPmf (fun u => a i' u k'.1) (fun u => ha₀ i' u k'.1 (Nat.le_of_lt_succ k'.2))
      (ha₁ i' k'.1 (Nat.le_of_lt_succ k'.2))).toMeasure
  let μU2B : Measure (Fin (K + 1) → U → ℝ) := Measure.pi fun _ => Measure.pi fun _ =>
    unitUniformMeasure
  have hme_symm : Measurable (jasSampleEquiv I U K).symm :=
    (jasSampleMeasurableEquiv I U K).symm.measurable
  change Measure.map (fun s : JasSample I U K => s.deviceChoice k i)
    (((Measure.pi μslot).prod μU2B).map (jasSampleEquiv I U K).symm) = _
  rw [Measure.map_map (measurable_deviceChoice K k i) hme_symm]
  have hm1 : Measurable (fun g : Fin (K + 1) → I → Option U => g k) := measurable_pi_apply k
  have hm2 : Measurable (fun f : I → Option U => f i) := measurable_pi_apply i
  rw [show (fun s : JasSample I U K => s.deviceChoice k i) ∘ (jasSampleEquiv I U K).symm =
      (fun f : I → Option U => f i) ∘ (fun g : Fin (K + 1) → I → Option U => g k) ∘
        Prod.fst from rfl, ← Measure.map_map hm2 (hm1.comp measurable_fst),
    ← Measure.map_map hm1 measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
    (measurePreserving_eval μslot k).map_eq, (measurePreserving_eval _ i).map_eq]

private lemma jas_map_uavDraw {I U : Type*} [Fintype I] [Fintype U] (K : ℕ)
    {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) (k : Fin (K + 1)) (u : U) :
    (jasMeasure K a ha₀ ha₁).map (fun s : JasSample I U K => s.uavDraw k u) =
      unitUniformMeasure := by
  let : MeasurableSpace (Option U) := ⊤
  have : IsProbabilityMeasure unitUniformMeasure := unitUniformMeasure_isProbability
  let μslotU : Fin (K + 1) → Measure (U → ℝ) := fun _ => Measure.pi fun _ : U => unitUniformMeasure
  have hme_symm : Measurable (jasSampleEquiv I U K).symm :=
    (jasSampleMeasurableEquiv I U K).symm.measurable
  rw [jasMeasure, Measure.map_map (measurable_uavDraw K k u) hme_symm]
  have hm1 : Measurable (fun g : Fin (K + 1) → U → ℝ => g k) := measurable_pi_apply k
  have hm2 : Measurable (fun f : U → ℝ => f u) := measurable_pi_apply u
  rw [show (fun s : JasSample I U K => s.uavDraw k u) ∘ (jasSampleEquiv I U K).symm =
      (fun f : U → ℝ => f u) ∘ (fun g : Fin (K + 1) → U → ℝ => g k) ∘ Prod.snd from rfl,
    ← Measure.map_map hm2 (hm1.comp measurable_snd), ← Measure.map_map hm1 measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, (measurePreserving_eval μslotU k).map_eq,
    (measurePreserving_eval _ u).map_eq]

private lemma jasDeviceUavIndicator_measurable {I U : Type*} [DecidableEq U] (K : ℕ)
    (i : I) (u : U) (m : ℕ) : Measurable (jasDeviceUavIndicator K i u m : JasSample I U K → ℝ) := by
  by_cases hm : m ≤ K
  · let : MeasurableSpace (Option U) := ⊤
    rw [show (jasDeviceUavIndicator K i u m : JasSample I U K → ℝ) =
      (fun x : Option U => if x = some u then (1 : ℝ) else 0) ∘
        (fun s : JasSample I U K => s.deviceChoice ⟨m, Nat.lt_succ_of_le hm⟩ i) by
      ext s; simp [jasDeviceUavIndicator_of_le i u hm]]
    exact measurable_from_top.comp (measurable_deviceChoice K _ i)
  · rw [show (jasDeviceUavIndicator K i u m : JasSample I U K → ℝ) = fun _ => 0 by
      ext s; simp [jasDeviceUavIndicator_of_gt i u (Nat.lt_of_not_ge hm)]]; exact measurable_const

private lemma jasUavBsIndicator_measurable {I U : Type*} (K : ℕ) (b : U → ℕ → ℝ) (u : U)
    (m : ℕ) : Measurable (jasUavBsIndicator K b u m : JasSample I U K → ℝ) := by
  by_cases hm : m ≤ K
  · rw [show (jasUavBsIndicator K b u m : JasSample I U K → ℝ) = u2bIndicator (b u m) ∘
      (fun s : JasSample I U K => s.uavDraw ⟨m, Nat.lt_succ_of_le hm⟩ u) by
      ext s; simp [jasUavBsIndicator_of_le b u hm]]
    exact (u2bIndicator_measurable (b u m)).comp (measurable_uavDraw K _ u)
  · rw [show (jasUavBsIndicator K b u m : JasSample I U K → ℝ) = fun _ => 0 by
      ext s; simp [jasUavBsIndicator_of_gt b u (Nat.lt_of_not_ge hm)]]; exact measurable_const

/-- For `m : ℕ`, `jasDeviceUavIndicator K i u m` is Bernoulli(`horizonTruncProb K (a i u) m`). -/
theorem jasDeviceUavIndicator_isBernoulli_trunc {I U : Type*} [Fintype I] [Fintype U]
    [DecidableEq U] (K : ℕ) {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) (i : I) (u : U) (m : ℕ) :
    IsBernoulliIndicator (jasDeviceUavIndicator K i u m) (horizonTruncProb K (a i u) m)
      (jasMeasure K a ha₀ ha₁) := by
  refine ⟨jasDeviceUavIndicator_measurable K i u m, fun ω => ?_, ?_⟩
  · by_cases hm : m ≤ K
    · simp only [jasDeviceUavIndicator_of_le i u hm]
      by_cases hω : ω.deviceChoice ⟨m, Nat.lt_succ_of_le hm⟩ i = some u <;> simp [hω]
    · simp [jasDeviceUavIndicator_of_gt i u (Nat.lt_of_not_ge hm)]
  · by_cases hm : m ≤ K
    · rw [horizonTruncProb_of_le (a i u) hm]; let : MeasurableSpace (Option U) := ⊤
      have : MeasurableSingletonClass (Option U) := ⟨fun _ => trivial⟩
      let k₀ : Fin (K + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      let ind : Option U → ℝ := fun x => if x = some u then 1 else 0
      rw [show ∫ ω, jasDeviceUavIndicator K i u m ω ∂(jasMeasure K a ha₀ ha₁) =
          ∫ ω, ind (ω.deviceChoice k₀ i) ∂(jasMeasure K a ha₀ ha₁) from integral_congr_ae
        (ae_of_all _ fun ω => by simp [jasDeviceUavIndicator_of_le i u hm, ind, k₀]),
        ← integral_map (measurable_deviceChoice K k₀ i).aemeasurable
        measurable_from_top.aestronglyMeasurable, jas_map_deviceChoice K ha₀ ha₁ k₀ i]
      exact (i2uIndicator_isBernoulli (fun u' => ha₀ i u' k₀.1 (Nat.le_of_lt_succ k₀.2))
        (ha₁ i k₀.1 (Nat.le_of_lt_succ k₀.2)) u).integral_eq
    · rw [horizonTruncProb_of_gt (a i u) (Nat.lt_of_not_ge hm)]; simp [Nat.lt_of_not_ge hm]
/-- Within `m ≤ K`, `jasDeviceUavIndicator K i u m` is Bernoulli(`a i u m`). -/
theorem jasDeviceUavIndicator_isBernoulli {I U : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    (K : ℕ) {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) (i : I) (u : U) {m : ℕ} (hm : m ≤ K) :
    IsBernoulliIndicator (jasDeviceUavIndicator K i u m) (a i u m) (jasMeasure K a ha₀ ha₁) := by
  simpa [horizonTruncProb_of_le (a i u) hm] using
    jasDeviceUavIndicator_isBernoulli_trunc K ha₀ ha₁ i u m

/-- For every `m : ℕ`, `jasUavBsIndicator K b u m` is Bernoulli(`horizonTruncProb K (b u) m`). -/
theorem jasUavBsIndicator_isBernoulli_trunc {I U : Type*} [Fintype I] [Fintype U] (K : ℕ)
    {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) {b : U → ℕ → ℝ}
    (hb₀ : ∀ u k, k ≤ K → 0 ≤ b u k) (hb₁ : ∀ u k, k ≤ K → b u k ≤ 1) (u : U) (m : ℕ) :
    IsBernoulliIndicator (jasUavBsIndicator K b u m) (horizonTruncProb K (b u) m)
      (jasMeasure K a ha₀ ha₁) := by
  refine ⟨jasUavBsIndicator_measurable K b u m, fun ω => ?_, ?_⟩
  · by_cases hm : m ≤ K
    · simp only [jasUavBsIndicator_of_le b u hm, u2bIndicator_apply]
      by_cases hω : ω.uavDraw ⟨m, Nat.lt_succ_of_le hm⟩ u < b u m <;> simp [hω]
    · simp [jasUavBsIndicator_of_gt b u (Nat.lt_of_not_ge hm)]
  · by_cases hm : m ≤ K
    · rw [horizonTruncProb_of_le (b u) hm]; let k₀ : Fin (K + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      rw [show ∫ ω, jasUavBsIndicator K b u m ω ∂(jasMeasure K a ha₀ ha₁) =
          ∫ ω, u2bIndicator (b u m) (ω.uavDraw k₀ u) ∂(jasMeasure K a ha₀ ha₁) from
        integral_congr_ae (ae_of_all _ fun ω => by simp [jasUavBsIndicator_of_le b u hm, k₀]),
        ← integral_map (measurable_uavDraw K k₀ u).aemeasurable
        (u2bIndicator_measurable (b u m)).aestronglyMeasurable, jas_map_uavDraw K ha₀ ha₁ k₀ u]
      exact (u2bIndicator_isBernoulli (hb₀ u m hm) (hb₁ u m hm)).integral_eq
    · rw [horizonTruncProb_of_gt (b u) (Nat.lt_of_not_ge hm)]; simp [Nat.lt_of_not_ge hm]
/-- Within `m ≤ K`, `jasUavBsIndicator K b u m` is Bernoulli(`b u m`). -/
theorem jasUavBsIndicator_isBernoulli {I U : Type*} [Fintype I] [Fintype U] (K : ℕ)
    {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) {b : U → ℕ → ℝ}
    (hb₀ : ∀ u k, k ≤ K → 0 ≤ b u k) (hb₁ : ∀ u k, k ≤ K → b u k ≤ 1)
    (u : U) {m : ℕ} (hm : m ≤ K) :
    IsBernoulliIndicator (jasUavBsIndicator K b u m) (b u m) (jasMeasure K a ha₀ ha₁) := by
  simpa [horizonTruncProb_of_le (b u) hm] using
    jasUavBsIndicator_isBernoulli_trunc K ha₀ ha₁ hb₀ hb₁ u m

private lemma iIndepFun_option_prod {ι Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : ι → Ω₁ → ℝ} {g : Ω₂ → ℝ} (hf_indep : iIndepFun f μ₁) :
    iIndepFun (fun x : Option ι => Option.elim x (fun p : Ω₁ × Ω₂ => g p.2)
      (fun i (p : Ω₁ × Ω₂) => f i p.1)) (μ₁.prod μ₂) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let h : Option ι → Ω₁ × Ω₂ → ℝ := fun x => Option.elim x (fun p => g p.2) (fun i p => f i p.1)
  let S₁ : Finset ι := S.preimage some (fun _ _ _ _ hij => Option.some.inj hij)
  have hmeas_some : ∀ i, (μ₁.prod μ₂) (h (some i) ⁻¹' sets (some i)) =
      μ₁ (f i ⁻¹' sets (some i)) := fun i => by
    rw [show h (some i) ⁻¹' sets (some i) = (f i ⁻¹' sets (some i)) ×ˢ Set.univ by
      ext ⟨_, _⟩; simp [h], Measure.prod_prod, measure_univ, mul_one]
  have hmeas_none : (μ₁.prod μ₂) (h none ⁻¹' sets none) = μ₂ (g ⁻¹' sets none) := by
    rw [show h none ⁻¹' sets none = Set.univ ×ˢ (g ⁻¹' sets none) by ext ⟨_, _⟩; simp [h],
      Measure.prod_prod, measure_univ, one_mul]
  have hinter : (⋂ x ∈ S, h x ⁻¹' sets x) =
      (⋂ i ∈ S₁, f i ⁻¹' sets (some i)) ×ˢ (if none ∈ S then g ⁻¹' sets none else Set.univ) := by
    ext ⟨p₁, p₂⟩; split_ifs with hn <;>
      simp only [Set.mem_iInter, Set.mem_prod, Set.mem_preimage, Set.mem_univ, and_true]
    · refine ⟨fun hp => ⟨fun i hi => by simpa [h] using hp (some i) (Finset.mem_preimage.mp hi),
          by simpa [h] using hp none hn⟩, fun ⟨hp₁, hp₂⟩ x hx => ?_⟩
      cases x with | none => simpa [h] using hp₂ | some i =>
        simpa [h] using hp₁ i (Finset.mem_preimage.mpr hx)
    · refine ⟨fun hp i hi => by simpa [h] using hp (some i) (Finset.mem_preimage.mp hi),
          fun hp x hx => ?_⟩
      cases x with | none => exact False.elim (hn hx) | some i =>
        simpa [h] using hp i (Finset.mem_preimage.mpr hx)
  rw [hinter, Measure.prod_prod, hf_indep.measure_inter_preimage_eq_mul S₁
    (fun i hi => hsets (some i) (Finset.mem_preimage.mp hi))]
  by_cases hn : none ∈ S
  · have hS_split : S = insert none (S₁.image some) := by
      ext x; cases x with | none => simp [hn] | some i =>
        simpa [S₁] using Finset.mem_preimage.symm
    simp only [hn, ↓reduceIte]; rw [hS_split, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ hij => Option.some.inj hij), hmeas_none, mul_comm]
    exact congrArg (μ₂ (g ⁻¹' sets none) * ·) (Finset.prod_congr rfl fun i _ => (hmeas_some i).symm)
  · have hS_split : S = S₁.image some := by
      ext x; cases x with | none => simp [hn] | some i =>
        simpa [S₁] using Finset.mem_preimage.symm
    simp only [hn, ↓reduceIte, measure_univ, mul_one]; rw [hS_split,
      Finset.prod_image (fun _ _ _ _ hij => Option.some.inj hij)]
    exact Finset.prod_congr rfl fun i _ => (hmeas_some i).symm

private lemma iIndepFun_optionNat_extend {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (K : ℕ) {φ : Option ℕ → Ω → ℝ}
    (h_zero : ∀ m, K < m → φ (some m) = fun _ => 0)
    (h_core : iIndepFun (fun y : Option (Fin (K + 1)) => φ (Option.map Fin.val y)) μ) :
    iIndepFun φ μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  by_cases h_emp : ∃ x ∈ S, φ x ⁻¹' sets x = ∅
  · rcases h_emp with ⟨x, hxS, hx_emp⟩
    have hinter_emp : (⋂ y ∈ S, φ y ⁻¹' sets y) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω =>
      by have := Set.mem_iInter₂.mp hω x hxS; rwa [hx_emp] at this
    rw [hinter_emp, measure_empty, Finset.prod_eq_zero hxS (by rw [hx_emp, measure_empty])]
  · push Not at h_emp
    have h_tail : ∀ x ∈ S, (∀ y : Option (Fin (K + 1)), Option.map Fin.val y ≠ x) →
        φ x ⁻¹' sets x = Set.univ := fun x hxS hx_not => by
      cases x with | none => exact False.elim (hx_not none rfl) | some m =>
        have hm_gt : K < m := by
          by_contra hm_le; exact hx_not (some ⟨m, Nat.lt_succ_of_le (Nat.le_of_not_gt hm_le)⟩) rfl
        obtain ⟨ω, hω⟩ := h_emp (some m) hxS
        have h0 : (0 : ℝ) ∈ sets (some m) := by
          have hφ0 : φ (some m) ω = 0 := congrFun (h_zero m hm_gt) ω; simpa [hφ0] using hω
        ext ω'; simp [congrFun (h_zero m hm_gt) ω', h0]
    let S' : Finset (Option (Fin (K + 1))) := Finset.univ.filter (fun y => Option.map Fin.val y ∈ S)
    have hinj : Function.Injective (Option.map (Fin.val : Fin (K + 1) → ℕ)) :=
      Option.map_injective Fin.val_injective
    have hinter_eq : (⋂ x ∈ S, φ x ⁻¹' sets x) =
        ⋂ y ∈ S', φ (Option.map Fin.val y) ⁻¹' sets (Option.map Fin.val y) := by
      ext ω; simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, S']
      refine ⟨fun h y hy => h _ hy, fun h x hxS => ?_⟩
      by_cases hx : ∃ y : Option (Fin (K + 1)), Option.map Fin.val y = x
      · rcases hx with ⟨y, rfl⟩; exact h y hxS
      · push Not at hx; rw [h_tail x hxS hx]; exact Set.mem_univ ω
    have hS'_sub : S'.image (Option.map Fin.val) ⊆ S := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
    have hprod_eq : ∏ x ∈ S, μ (φ x ⁻¹' sets x) =
        ∏ y ∈ S', μ (φ (Option.map Fin.val y) ⁻¹' sets (Option.map Fin.val y)) := by
      rw [← Finset.prod_sdiff hS'_sub]
      rw [Finset.prod_eq_one fun x hx => by
        have hxS := (Finset.mem_sdiff.mp hx).1; have hxIm := (Finset.mem_sdiff.mp hx).2
        rw [h_tail x hxS fun y hy => hxIm (Finset.mem_image.mpr
          ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy ▸ hxS⟩, hy⟩), measure_univ],
        one_mul, Finset.prod_image (fun _ _ _ _ h => hinj h)]
    rw [hinter_eq, hprod_eq]
    exact h_core.measure_inter_preimage_eq_mul S'
      (fun y hy => hsets (Option.map Fin.val y) (Finset.mem_filter.mp hy).2)

private lemma iIndepFun_comp_equiv {ι Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} (e : Ω₂ ≃ᵐ Ω₁) {ψ : ι → Ω₁ → ℝ} (hψ : ∀ y, Measurable (ψ y))
    (h : iIndepFun ψ μ) : iIndepFun (fun y => ψ y ∘ e) (μ.map e.symm) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  have h_inv : ∀ t : Set Ω₁, e.symm ⁻¹' (e ⁻¹' t) = t := fun t => by ext p; simp
  have hinter_m : MeasurableSet (⋂ y ∈ S, ψ y ⁻¹' sets y) :=
    MeasurableSet.biInter S.countable_toSet fun y hy => (hsets y hy).preimage (hψ y)
  rw [show (⋂ y ∈ S, (ψ y ∘ e) ⁻¹' sets y) = e ⁻¹' (⋂ y ∈ S, ψ y ⁻¹' sets y) by ext s; simp,
    Measure.map_apply e.symm.measurable (e.measurable hinter_m), h_inv,
    Finset.prod_congr rfl fun y hy => by
      rw [show (ψ y ∘ e) ⁻¹' sets y = e ⁻¹' (ψ y ⁻¹' sets y) by ext s; simp,
        Measure.map_apply e.symm.measurable (e.measurable ((hsets y hy).preimage (hψ y))), h_inv]]
  exact h.measure_inter_preimage_eq_mul S hsets

/-- Under `jasMeasure`, for every `i`, `u`, and `k`, the combined family
`Option.elim x (jasUavBsIndicator K b u k) (jasDeviceUavIndicator K i u)` is mutually
independent across `x : Option ℕ`. -/
theorem jasJointIndicator_iIndepFun {I U : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    (K : ℕ) {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) (b : U → ℕ → ℝ) (i : I) (u : U) (k : ℕ) :
    iIndepFun (fun x : Option ℕ =>
      Option.elim x (jasUavBsIndicator K b u k) (jasDeviceUavIndicator K i u))
      (jasMeasure K a ha₀ ha₁) := by
  have : IsProbabilityMeasure (jasMeasure K a ha₀ ha₁) := jasMeasure_isProbability K ha₀ ha₁
  let φ : Option ℕ → JasSample I U K → ℝ :=
    fun x => Option.elim x (jasUavBsIndicator K b u k) (jasDeviceUavIndicator K i u)
  refine iIndepFun_optionNat_extend K
    (fun m hm => by ext s; simp [jasDeviceUavIndicator_of_gt i u hm]) ?_
  let : MeasurableSpace (Option U) := ⊤
  have : IsProbabilityMeasure unitUniformMeasure := unitUniformMeasure_isProbability
  let μI2U : Measure (Fin (K + 1) → I → Option U) :=
    Measure.pi fun k' : Fin (K + 1) => Measure.pi fun i' : I =>
      (i2uPmf (fun u' => a i' u' k'.1) (fun u' => ha₀ i' u' k'.1 (Nat.le_of_lt_succ k'.2))
        (ha₁ i' k'.1 (Nat.le_of_lt_succ k'.2))).toMeasure
  let μU2B : Measure (Fin (K + 1) → U → ℝ) := Measure.pi fun _ => Measure.pi fun _ =>
    unitUniformMeasure
  let f : Fin (K + 1) → (Fin (K + 1) → I → Option U) → ℝ := fun m p =>
    if p m i = some u then 1 else 0
  have hf_indep : iIndepFun f μI2U := iIndepFun_pi
    (X := fun _ (q : I → Option U) => if q i = some u then (1 : ℝ) else 0)
    (fun _ => (show Measurable ((fun x : Option U => if x = some u then (1 : ℝ) else 0) ∘
      (fun q : I → Option U => q i)) from
        measurable_from_top.comp (measurable_pi_apply i)).aemeasurable)
  let g : (Fin (K + 1) → U → ℝ) → ℝ := fun p =>
    if h : k ≤ K then u2bIndicator (b u k) (p ⟨k, Nat.lt_succ_of_le h⟩ u) else 0
  let ψ : Option (Fin (K + 1)) →
      ((Fin (K + 1) → I → Option U) × (Fin (K + 1) → U → ℝ)) → ℝ :=
    fun y p => Option.elim y (fun q => g q.2) (fun m q => f m q.1) p
  have hg_meas : Measurable g := by
    by_cases hk : k ≤ K
    · rw [show g = fun p => u2bIndicator (b u k) (p ⟨k, Nat.lt_succ_of_le hk⟩ u) by
        ext p; simp [g, hk]]
      exact (u2bIndicator_measurable (b u k)).comp ((measurable_pi_apply u).comp
        (measurable_pi_apply (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (K + 1))))
    · rw [show g = fun _ => 0 by ext p; simp [g, hk]]; exact measurable_const
  have hψ_meas : ∀ y, Measurable (ψ y) := by
    rintro (_ | m)
    · exact hg_meas.comp measurable_snd
    · have hm1 : Measurable (fun q : Fin (K + 1) → I → Option U => q m) := measurable_pi_apply m
      have hm2 : Measurable (fun q : I → Option U => q i) := measurable_pi_apply i
      exact (measurable_from_top (f := fun x : Option U => if x = some u then (1 : ℝ) else 0)).comp
        (hm2.comp (hm1.comp measurable_fst))
  have hcomp_eq : (fun y : Option (Fin (K + 1)) => φ (Option.map Fin.val y)) =
      fun y => ψ y ∘ (jasSampleMeasurableEquiv I U K) := by
    ext y s; cases y with
    | none => by_cases hk : k ≤ K <;>
        [simp [φ, ψ, g, hk, jasSampleMeasurableEquiv, jasSampleEquiv];
         simp [φ, ψ, g, hk, jasSampleMeasurableEquiv, jasSampleEquiv,
           jasUavBsIndicator_of_gt b u (Nat.lt_of_not_ge hk)]]
    | some m => simp [φ, ψ, f, jasSampleMeasurableEquiv, jasSampleEquiv,
        jasDeviceUavIndicator_of_le i u (Nat.le_of_lt_succ m.2)]
  rw [hcomp_eq]; exact iIndepFun_comp_equiv (jasSampleMeasurableEquiv I U K) hψ_meas
    (iIndepFun_option_prod (μ₂ := μU2B) (g := g) hf_indep)

/-- Under `jasMeasure`, `jasDeviceUavIndicator K i u` is mutually independent across `ℕ`. -/
theorem jasDeviceUavIndicator_iIndepFun {I U : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    (K : ℕ) {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) (b : U → ℕ → ℝ) (i : I) (u : U) :
    iIndepFun (jasDeviceUavIndicator K i u) (jasMeasure K a ha₀ ha₁) :=
  (jasJointIndicator_iIndepFun K ha₀ ha₁ b i u 0).precomp (g := some) (Option.some_injective ℕ)

/-- Under JAS, the device-to-UAV AoU expectation recurrence holds for `m ≤ K`. -/
theorem jas_expected_deviceUavAoU_succ {I U : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    (K : ℕ) {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) (i : I) (u : U) {m : ℕ} (hm : m ≤ K) :
    ∫ ω, deviceUavAoU (jasDeviceUavIndicator K i u) (m + 1) ω ∂(jasMeasure K a ha₀ ha₁) =
      (∫ ω, deviceUavAoU (jasDeviceUavIndicator K i u) m ω ∂(jasMeasure K a ha₀ ha₁) + 1) *
        (1 - a i u m) := by
  have : IsProbabilityMeasure (jasMeasure K a ha₀ ha₁) := jasMeasure_isProbability K ha₀ ha₁
  simpa [horizonTruncProb_of_le (a i u) hm] using expected_deviceUavAoU_succ
    (jasDeviceUavIndicator K) (fun i' u' n => horizonTruncProb K (a i' u') n) i u m
    (fun n => jasDeviceUavIndicator_isBernoulli_trunc K ha₀ ha₁ i u n)
    (jasDeviceUavIndicator_iIndepFun K ha₀ ha₁ (fun _ _ => 0) i u)

/-- Under JAS, the unconditional global AoU expectation formula holds for `k ≤ K`. -/
theorem jas_expected_globalAoU_eq {I U : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    (K : ℕ) {a : I → U → ℕ → ℝ} (ha₀ : ∀ i u k, k ≤ K → 0 ≤ a i u k)
    (ha₁ : ∀ i k, k ≤ K → ∑ u : U, a i u k ≤ 1) {b : U → ℕ → ℝ}
    (hb₀ : ∀ u k, k ≤ K → 0 ≤ b u k) (hb₁ : ∀ u k, k ≤ K → b u k ≤ 1) {k : ℕ} (hk : k ≤ K) :
    ∫ ω, globalAoU (fun i u => deviceUavAoU (jasDeviceUavIndicator K i u))
        (jasDeviceUavIndicator K) (jasUavBsIndicator K b) k ω ∂(jasMeasure K a ha₀ ha₁) =
      ∑ u : U, ∑ i : I,
        ((∫ ω, deviceUavAoU (jasDeviceUavIndicator K i u) (k - 1) ω
            ∂(jasMeasure K a ha₀ ha₁)) * a i u (k - 1) + (1 - b u k) -
          (∫ ω, deviceUavAoU (jasDeviceUavIndicator K i u) (k - 1) ω
            ∂(jasMeasure K a ha₀ ha₁)) * a i u (k - 1) * b u k) := by
  have : IsProbabilityMeasure (jasMeasure K a ha₀ ha₁) := jasMeasure_isProbability K ha₀ ha₁
  simpa [horizonTruncProb_of_le _ ((Nat.sub_le k 1).trans hk), horizonTruncProb_of_le _ hk] using
    expected_globalAoU_eq (jasDeviceUavIndicator K) (jasUavBsIndicator K b)
      (fun i u m => horizonTruncProb K (a i u) m) (fun u m => horizonTruncProb K (b u) m) k
      (fun i u m => jasDeviceUavIndicator_isBernoulli_trunc K ha₀ ha₁ i u m)
      (fun u => jasUavBsIndicator_isBernoulli_trunc K ha₀ ha₁ hb₀ hb₁ u k)
      (fun i u => jasJointIndicator_iIndepFun K ha₀ ha₁ b i u k)

/-- Summing `jas_expected_globalAoU_eq` over `k ∈ Finset.Icc 1 net.K` matches
`expectedAoUObjective` evaluated at the expected device-to-UAV AoU trajectory under JAS. -/
theorem jas_sum_expected_globalAoU_eq_objective {I U : Type*} [Fintype I] [Fintype U]
    [DecidableEq U] (net : UavNetwork I U) (sched : Schedule I U)
    (ha₀ : ∀ i u k, k ≤ net.K → 0 ≤ sched.a i u k)
    (ha₁ : ∀ i k, k ≤ net.K → ∑ u : U, sched.a i u k ≤ 1)
    (hb₀ : ∀ u k, k ≤ net.K → 0 ≤ sched.b u k)
    (hb₁ : ∀ u k, k ≤ net.K → sched.b u k ≤ 1) :
    ∑ k ∈ Finset.Icc 1 net.K,
        ∫ ω, globalAoU (fun i u => deviceUavAoU (jasDeviceUavIndicator net.K i u))
          (jasDeviceUavIndicator net.K) (jasUavBsIndicator net.K sched.b) k ω
          ∂(jasMeasure net.K sched.a ha₀ ha₁) =
      expectedAoUObjective net
        (fun i u m => ∫ ω, deviceUavAoU (jasDeviceUavIndicator net.K i u) m ω
          ∂(jasMeasure net.K sched.a ha₀ ha₁)) sched := by
  rw [expectedAoUObjective_def]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact jas_expected_globalAoU_eq net.K ha₀ ha₁ hb₀ hb₁ (Finset.mem_Icc.mp hk).2

end JAS

section BenchmarkExample
/-- Non-degenerate device-to-UAV probability schedule on `Fin 2 × Fin 2` over horizon `K = 2`. -/
noncomputable def sampleJasA (i u : Fin 2) : ℕ → ℝ
  | 0 => if i = u then 1 / 2 else 1 / 4 | 1 => 1 / 3 | _ => 1 / 5
/-- Non-degenerate UAV-to-BS probability schedule on `Fin 2` over horizon `K = 2`. -/
noncomputable def sampleJasB (u : Fin 2) : ℕ → ℝ
  | 0 => if u = 0 then 3 / 4 else 1 / 2 | 1 => if u = 0 then 2 / 3 else 1 / 3 | _ => 1 / 2
/-- Validity (`0 ≤ a` and `∑ u, a ≤ 1`) of `sampleJasA`. -/
theorem sampleJasA_valid : (∀ i u k, k ≤ 2 → 0 ≤ sampleJasA i u k) ∧
    (∀ i k, k ≤ 2 → ∑ u : Fin 2, sampleJasA i u k ≤ 1) :=
  ⟨fun i u k _ => by
    rcases k with _ | _ | k <;> fin_cases i <;> fin_cases u <;> norm_num [sampleJasA],
   fun i k _ => by
    rcases k with _ | _ | k <;> fin_cases i <;> norm_num [sampleJasA, Fin.sum_univ_two]⟩
/-- Validity (`0 ≤ b ≤ 1`) of `sampleJasB`. -/
theorem sampleJasB_valid : (∀ u k, k ≤ 2 → 0 ≤ sampleJasB u k) ∧
    (∀ u k, k ≤ 2 → sampleJasB u k ≤ 1) :=
  ⟨fun u k _ => by rcases k with _ | _ | k <;> fin_cases u <;> norm_num [sampleJasB],
   fun u k _ => by rcases k with _ | _ | k <;> fin_cases u <;> norm_num [sampleJasB]⟩
/-- Closed-form expected device-to-UAV AoU at slot `1` on the benchmark JAS space. -/
theorem sampleJas_expected_deviceUavAoU_one (i u : Fin 2) :
    ∫ ω, deviceUavAoU (jasDeviceUavIndicator 2 i u) 1 ω
        ∂(jasMeasure 2 sampleJasA sampleJasA_valid.1 sampleJasA_valid.2) =
      1 - sampleJasA i u 0 := by
  simpa using jas_expected_deviceUavAoU_succ 2 sampleJasA_valid.1 sampleJasA_valid.2
    i u (m := 0) (by decide)
/-- Verification of `jas_expected_globalAoU_eq` at slot `k = 2` on the benchmark JAS space. -/
theorem sampleJas_expected_globalAoU_two :
    ∫ ω, globalAoU (fun i u => deviceUavAoU (jasDeviceUavIndicator 2 i u))
        (jasDeviceUavIndicator 2) (jasUavBsIndicator 2 sampleJasB) 2 ω
        ∂(jasMeasure 2 sampleJasA sampleJasA_valid.1 sampleJasA_valid.2) = 29 / 12 := by
  rw [jas_expected_globalAoU_eq 2 sampleJasA_valid.1 sampleJasA_valid.2
    sampleJasB_valid.1 sampleJasB_valid.2 (k := 2) (by decide)]
  simp only [Nat.reduceSub, sampleJas_expected_deviceUavAoU_one, Fin.sum_univ_two, Fin.isValue,
    sampleJasA, sampleJasB]; norm_num
end BenchmarkExample
end Papers.arxiv_2209_05370
