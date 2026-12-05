module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ingebretson, "The Hausdorff and
   packing measure of some digital expansions", arXiv:2204.04725,
   https://arxiv.org/abs/2204.04725, DOI: https://doi.org/10.4064/aa220124-25-11. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04725.Defs

/-!
# Self-Similar Measure, Blow-Up Density, and Extremal Density Functionals

Natural self-similar probability measure $\mu$ on $C(n, l)$, basic-interval mass formulas,
reflection invariance, the set density $d(U) = \mu(U) / |U|^{s(n, l)}$, the finite-word blow-up
principle, and the maximal/minimal interval and level-$k$ basic-union density functionals studied
in Daniel Ingebretson, *The Hausdorff and packing measure of some digital expansions*
(`arXiv:2204.04725`), verified under standard Lean axioms.

## Main declarations

* **Self-similar measure $\mu$**:
  `Papers.arxiv_2204_04725.digitMeasure`,
  `Papers.arxiv_2204_04725.isProbabilityMeasure_digitMeasure`,
  `Papers.arxiv_2204_04725.nullSingletonClass_digitMeasure`,
  `Papers.arxiv_2204_04725.digitMeasure_digitCantorSet_compl`,
  `Papers.arxiv_2204_04725.digitMeasure_digitCantorSet`,
  `Papers.arxiv_2204_04725.digitMeasure_Icc_zero_digitSup`,
  `Papers.arxiv_2204_04725.digitMeasure_Ioi_digitSup`,
  `Papers.arxiv_2204_04725.digitMeasure_eq_sum_map`,
  `Papers.arxiv_2204_04725.digitMeasure_image_digitIFS`,
  `Papers.arxiv_2204_04725.digitMeasure_image_wordMap`,
  `Papers.arxiv_2204_04725.digitMeasure_basicInterval`,
  `Papers.arxiv_2204_04725.map_reflection_digitMeasure`,
  `Papers.arxiv_2204_04725.digitMeasure_image_reflection`.
* **Set density and blow-up / reflection invariance**:
  `Papers.arxiv_2204_04725.digitDensity`,
  `Papers.arxiv_2204_04725.digitDensity_nonneg`,
  `Papers.arxiv_2204_04725.digitDensity_levelUnion`,
  `Papers.arxiv_2204_04725.diam_wordMap_digitIFS_image`,
  `Papers.arxiv_2204_04725.digitDensity_image_wordMap`,
  `Papers.arxiv_2204_04725.digitDensity_image_digitIFS`,
  `Papers.arxiv_2204_04725.digitDensity_image_reflection`.
* **Extremal density functionals ($d_{\max}$, $\mathfrak{B}_k$, $d_{\mathrm{mc}}$)**:
  `Papers.arxiv_2204_04725.IsSubintervalIcc`,
  `Papers.arxiv_2204_04725.maximalIntervalDensity`,
  `Papers.arxiv_2204_04725.basicUnion`,
  `Papers.arxiv_2204_04725.basicUnionSet`,
  `Papers.arxiv_2204_04725.maxBasicDensity`,
  `Papers.arxiv_2204_04725.isGreatest_maxBasicDensity`,
  `Papers.arxiv_2204_04725.IsCenteredSubinterval`,
  `Papers.arxiv_2204_04725.minimalCenteredDensity`.

## Source correspondence

* `main.tex` (`arXiv:2204.04725`):
  * , , ,  (Section 2,
    lines 107–203): `digitMeasure`, `digitMeasure_eq_sum_map`, `digitDensity`,
    `maximalIntervalDensity`, `basicUnionSet`, `maxBasicDensity`, `digitMeasure_basicInterval`,
    `digitDensity_image_digitIFS`, `digitDensity_image_wordMap`, `minimalCenteredDensity`.
  *  (Section 3, lines 227–252): `digitDensity_levelUnion`.
  *  (Section 4, lines 503–607): `map_reflection_digitMeasure`,
    `digitMeasure_image_reflection`, `digitDensity_image_reflection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04725

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Natural Self-Similar Measure $\mu$ -/

section MeasureAPI

/-- The natural self-similar probability measure $\mu$ supported on $C(n, l)$. -/
noncomputable def digitMeasure (n l : ℕ) : Measure ℝ :=
  Dynamics.naturalSelfSimilarMeasure (digitIFS n l) (fun _ ↦ (l : ℝ)⁻¹) (digitDim n l)

lemma digitMeasure_def (n l : ℕ) :
    digitMeasure n l =
      Dynamics.naturalSelfSimilarMeasure (digitIFS n l) (fun _ ↦ (l : ℝ)⁻¹) (digitDim n l) := by
  rfl

/-- `digitMeasure n l` is a probability measure for $n > 0$ and $l > 1$. -/
theorem isProbabilityMeasure_digitMeasure {n l : ℕ} (hn : 0 < n) (hl : 1 < l) :
    IsProbabilityMeasure (digitMeasure n l) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [digitMeasure_def]
  exact Dynamics.isProbabilityMeasure_naturalSelfSimilarMeasure
    (isContractingSimilarity_digitIFS hl) (sum_rpow_digitDim_eq_one hn hl)

/-- `digitMeasure n l` has no atoms for $n \ge 2$ and $n \le l$. -/
theorem nullSingletonClass_digitMeasure {n l : ℕ} (hn : 2 ≤ n) (hl : n ≤ l) :
    NullSingletonClass (digitMeasure n l) := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [digitMeasure_def]
  exact Dynamics.nullSingletonClass_naturalSelfSimilarMeasure
    (isContractingSimilarity_digitIFS hl1) (mapsTo_digitIFS_Icc hl)
    (digitDim_pos hn hl1) (sum_rpow_digitDim_eq_one (by omega) hl1) (satisfiesOSC_digitIFS hl)

/-- `digitMeasure n l` assigns zero mass to $C(n, l)^c$. -/
theorem digitMeasure_digitCantorSet_compl {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    digitMeasure n l (digitCantorSet n l)ᶜ = 0 := by
  have : NeZero n := ⟨hn.ne'⟩; rw [digitCantorSet_eq_attractor hl1 hl, digitMeasure_def]
  exact Dynamics.naturalSelfSimilarMeasure_attractor_compl
    (isContractingSimilarity_digitIFS hl1) (digitDim n l)

/-- `digitMeasure n l` assigns zero mass to $[0, 1]^c$. -/
theorem digitMeasure_Icc_zero_one_compl {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    digitMeasure n l (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [digitMeasure_def]
  exact Dynamics.naturalSelfSimilarMeasure_Icc_compl
    (isContractingSimilarity_digitIFS hl1) (mapsTo_digitIFS_Icc hl) (digitDim n l)

/-- `digitMeasure n l` assigns full mass $1$ to $C(n, l)$. -/
theorem digitMeasure_digitCantorSet {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    digitMeasure n l (digitCantorSet n l) = 1 := by
  have _ := isProbabilityMeasure_digitMeasure hn hl1
  have hsum := measure_add_measure_compl (isClosed_digitCantorSet hl1 hl).measurableSet
    (μ := digitMeasure n l)
  rw [measure_univ, digitMeasure_digitCantorSet_compl hn hl1 hl, add_zero] at hsum; exact hsum

/-- `digitMeasure n l` assigns full mass $1$ to $[0, r(n, l)]$. -/
theorem digitMeasure_Icc_zero_digitSup {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    digitMeasure n l (Set.Icc 0 (digitSup n l)) = 1 := by
  have _ := isProbabilityMeasure_digitMeasure hn hl1
  exact le_antisymm prob_le_one ((digitMeasure_digitCantorSet hn hl1 hl).symm.trans_le
    (measure_mono (digitCantorSet_subset_Icc_zero_digitSup hn hl1 hl)))

/-- `digitMeasure n l` assigns zero mass to $(r(n, l), \infty)$. -/
theorem digitMeasure_Ioi_digitSup {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    digitMeasure n l (Set.Ioi (digitSup n l)) = 0 :=
  measure_mono_null (t := (digitCantorSet n l)ᶜ)
    (fun _ hx hxC ↦ not_lt.mpr (digitCantorSet_subset_Icc_zero_digitSup hn hl1 hl hxC).2 hx)
    (digitMeasure_digitCantorSet_compl hn hl1 hl)

/-- `digitMeasure n l` assigns zero mass to $(-\infty, 0)$. -/
theorem digitMeasure_Iio_zero {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    digitMeasure n l (Set.Iio (0 : ℝ)) = 0 :=
  measure_mono_null (t := (Set.Icc (0 : ℝ) 1)ᶜ)
    (fun _ hx hxIcc ↦ not_lt.mpr hxIcc.1 hx)
    (digitMeasure_Icc_zero_one_compl hn hl1 hl)

/-- Self-similarity $\mu = \sum_{i \in \mathrm{Fin}\,n} n^{-1} (\phi_i)_* \mu$ ($n > 0, l > 1$). -/
theorem digitMeasure_eq_sum_map {n l : ℕ} (hn : 0 < n) (hl : 1 < l) :
    digitMeasure n l = ∑ i : Fin n, (n : ℝ≥0∞)⁻¹ • (digitMeasure n l).map (digitIFS n l i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hμ := Dynamics.naturalSelfSimilarMeasure_eq_sum_map
    (isContractingSimilarity_digitIFS (n := n) hl) (sum_rpow_digitDim_eq_one hn hl)
  have hwt : ENNReal.ofReal (((l : ℝ)⁻¹) ^ digitDim n l) = (n : ℝ≥0∞)⁻¹ := by
    rw [inv_rpow_digitDim hn hl, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
      ENNReal.ofReal_natCast]
  simpa only [digitMeasure_def, hwt] using hμ

private noncomputable def digitIFS_homeomorph (n l : ℕ) (hl : 1 < l) (i : Fin n) : ℝ ≃ₜ ℝ where
  toFun := digitIFS n l i
  invFun y := (l : ℝ) * y - i
  left_inv x := by
    have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hl).ne'
    simp [digitIFS_apply, mul_div_cancel₀ _ hl0]
  right_inv y := by
    have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hl).ne'
    rw [digitIFS_apply, div_eq_mul_inv, show (l : ℝ) * y - i + i = (l : ℝ) * y by ring,
      mul_comm (l : ℝ) y, mul_assoc, mul_inv_cancel₀ hl0, mul_one]
  continuous_toFun := (isContractingSimilarity_digitIFS hl i).continuous
  continuous_invFun := (continuous_const.mul continuous_id).sub continuous_const

/-- Single-step blow-up scaling: $\mu(\phi_i(S)) = n^{-1} \mu(S)$ for $S \subseteq [0, 1]$. -/
theorem digitMeasure_image_digitIFS {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    (i : Fin n) {S : Set ℝ} (hS : S ⊆ Set.Icc (0 : ℝ) 1) :
    digitMeasure n l (digitIFS n l i '' S) = (n : ℝ≥0∞)⁻¹ * digitMeasure n l S := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have _ := isProbabilityMeasure_digitMeasure hn hl1
  have hne_0 : (l : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hl1).ne'
  have heval : digitMeasure n l (digitIFS n l i '' S) = ∑ j : Fin n, (n : ℝ≥0∞)⁻¹ *
      ((digitMeasure n l).map (digitIFS n l j)) (digitIFS n l i '' S) := by
    conv_lhs => rw [digitMeasure_eq_sum_map hn hl1]
    rw [Dynamics.finset_sum_measure_apply]; simp only [smul_apply, smul_eq_mul]
  rw [heval]; refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · rw [show digitIFS n l j = (digitIFS_homeomorph n l hl1 j).toMeasurableEquiv from rfl,
      (digitIFS_homeomorph n l hl1 j).toMeasurableEquiv.measurableEmbedding.map_apply]
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · exact absurd (Subsingleton.elim j i) hji
    · have _ := nullSingletonClass_digitMeasure hn2 hl
      have hsub : (digitIFS_homeomorph n l hl1 j).toMeasurableEquiv ⁻¹' (digitIFS n l i '' S) ⊆
          ({0, 1} : Set ℝ) ∪ (Set.Icc (0 : ℝ) 1)ᶜ := by
        intro y hy; by_cases hyIcc : y ∈ Set.Icc (0 : ℝ) 1
        · left; rcases hy with ⟨x, hx, hxy⟩; have hxIcc := hS hx
          have hxy' : digitIFS n l j y = digitIFS n l i x := hxy.symm
          rw [digitIFS_apply, digitIFS_apply, div_eq_div_iff hne_0 hne_0] at hxy'
          have hlin : y + j = x + i := mul_right_cancel₀ hne_0 hxy'
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
          · right; exact le_antisymm hyIcc.2
              (by linarith [hxIcc.1,
                show (j : ℝ) + 1 ≤ i by exact_mod_cast Nat.succ_le_of_lt hlt])
          · left; exact le_antisymm
              (by linarith [hxIcc.2,
                show (i : ℝ) + 1 ≤ j by exact_mod_cast Nat.succ_le_of_lt hgt])
              hyIcc.1
        · exact Or.inr hyIcc
      have hnull : digitMeasure n l (({0, 1} : Set ℝ) ∪ (Set.Icc (0 : ℝ) 1)ᶜ) = 0 :=
        measure_union_null (measure_union_null (measure_singleton 0) (measure_singleton 1))
          (digitMeasure_Icc_zero_one_compl hn hl1 hl)
      rw [measure_mono_null hsub hnull, mul_zero]
  · rw [show digitIFS n l i = (digitIFS_homeomorph n l hl1 i).toMeasurableEquiv from rfl,
      (digitIFS_homeomorph n l hl1 i).toMeasurableEquiv.measurableEmbedding.map_apply]
    change (n : ℝ≥0∞)⁻¹ * digitMeasure n l
      ((digitIFS_homeomorph n l hl1 i) ⁻¹' ((digitIFS_homeomorph n l hl1 i) '' S)) = _
    rw [(digitIFS_homeomorph n l hl1 i).preimage_image]

/-- Finite-word blow-up scaling identity: for $n > 0$, $1 < l$, $n \le l$,
$w \in (\mathrm{Fin}\,n)^*$, and $S \subseteq [0, 1]$, $\mu(\phi_w(S)) = n^{-|w|} \mu(S)$. -/
theorem digitMeasure_image_wordMap {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    (w : Dynamics.Word (Fin n)) {S : Set ℝ} (hS : S ⊆ Set.Icc (0 : ℝ) 1) :
    digitMeasure n l (Dynamics.wordMap (digitIFS n l) w '' S) =
      (n : ℝ≥0∞)⁻¹ ^ w.length * digitMeasure n l S := by
  induction w with
  | nil => simp
  | cons i u ih =>
    have hu_sub : Dynamics.wordMap (digitIFS n l) u '' S ⊆ Set.Icc (0 : ℝ) 1 :=
      (Set.image_mono hS).trans (Dynamics.wordMap_image_subset_of_maps
        (fun j ↦ (mapsTo_digitIFS_Icc hl j).image_subset) u)
    rw [Dynamics.wordMap_cons, Set.image_comp,
      digitMeasure_image_digitIFS hn hl1 hl i hu_sub, ih, List.length_cons, pow_succ', mul_assoc]

/-- Exact $\mu$-measure of a basic interval: $\mu(\phi_w([0, 1])) = n^{-|w|}$ for $n > 0$,
$1 < l$, and $n \le l$. -/
theorem digitMeasure_basicInterval {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    (w : Dynamics.Word (Fin n)) :
    digitMeasure n l (basicInterval n l w) = (n : ℝ≥0∞)⁻¹ ^ w.length := by
  have _ := isProbabilityMeasure_digitMeasure hn hl1
  have hμ_Icc : digitMeasure n l (Set.Icc (0 : ℝ) 1) = 1 := by
    have hsum := measure_add_measure_compl (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      (μ := digitMeasure n l)
    rw [measure_univ, digitMeasure_Icc_zero_one_compl hn hl1 hl, add_zero] at hsum; exact hsum
  rw [basicInterval_def, digitMeasure_image_wordMap hn hl1 hl w Set.Subset.rfl, hμ_Icc, mul_one]

/-- Reflection invariance of `digitMeasure`:
$(x \mapsto r(n, l) - x)_* \mu = \mu$ for $n > 0$ and $l > 1$. -/
theorem map_reflection_digitMeasure {n l : ℕ} (hn : 0 < n) (hl : 1 < l) :
    (digitMeasure n l).map (fun x ↦ digitSup n l - x) = digitMeasure n l := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; let ρ : ℝ → ℝ := fun x ↦ digitSup n l - x
  have hρ_meas : Measurable ρ := (continuous_const.sub continuous_id).measurable
  have _ := isProbabilityMeasure_digitMeasure hn hl
  have hν_prob : IsProbabilityMeasure ((digitMeasure n l).map ρ) :=
    (Measure.isProbabilityMeasure_map_iff hρ_meas.aemeasurable).mpr inferInstance
  rw [digitMeasure_def] at hν_prob ⊢
  refine Dynamics.eq_naturalSelfSimilarMeasure_of_eq_sum_map
    (isContractingSimilarity_digitIFS (n := n) hl) (sum_rpow_digitDim_eq_one hn hl) ?_
  rw [← digitMeasure_def]
  have hcomm : ∀ i : Fin n, digitIFS n l i ∘ ρ = ρ ∘ digitIFS n l (Fin.rev i) := by
    intro i; ext x; simp only [Function.comp_apply, ρ, digitIFS_eq_digitIFSMap]
    have hrefl := digitSup_sub_digitIFSMap (n := n) hl (Fin.rev i).isLt x
    rw [show n - 1 - (Fin.rev i : ℕ) = (i : ℕ) by rw [Fin.val_rev]; omega] at hrefl; linarith
  have hμ_eq := Dynamics.naturalSelfSimilarMeasure_eq_sum_map
    (isContractingSimilarity_digitIFS (n := n) hl) (sum_rpow_digitDim_eq_one hn hl)
  change (digitMeasure n l).map ρ = ∑ i : Fin n, ENNReal.ofReal (((l : ℝ)⁻¹) ^ digitDim n l) •
      ((digitMeasure n l).map ρ).map (digitIFS n l i)
  ext A hA; rw [Measure.map_apply hρ_meas hA, Dynamics.finset_sum_measure_apply]
  have hterm : ∀ i : Fin n, (ENNReal.ofReal (((l : ℝ)⁻¹) ^ digitDim n l) •
        ((digitMeasure n l).map ρ).map (digitIFS n l i)) A =
      (ENNReal.ofReal (((l : ℝ)⁻¹) ^ digitDim n l) •
        (digitMeasure n l).map (digitIFS n l (Fin.rev i))) (ρ ⁻¹' A) := fun i ↦ by
    have hi := (isContractingSimilarity_digitIFS hl i).continuous.measurable
    have hrev := (isContractingSimilarity_digitIFS hl (Fin.rev i)).continuous.measurable
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply hi hA,
      Measure.map_apply hρ_meas (hi hA), Measure.map_apply hrev (hρ_meas hA),
      ← Set.preimage_comp, ← Set.preimage_comp, hcomm i]
  simp_rw [hterm]
  have hsum_rev : ∑ i : Fin n, (ENNReal.ofReal (((l : ℝ)⁻¹) ^ digitDim n l) •
      (digitMeasure n l).map (digitIFS n l i.rev)) (ρ ⁻¹' A) =
      ∑ i : Fin n, (ENNReal.ofReal (((l : ℝ)⁻¹) ^ digitDim n l) •
      (digitMeasure n l).map (digitIFS n l i)) (ρ ⁻¹' A) :=
    Equiv.sum_comp Fin.revPerm fun i : Fin n ↦ (ENNReal.ofReal (((l : ℝ)⁻¹) ^ digitDim n l) •
      (digitMeasure n l).map (digitIFS n l i)) (ρ ⁻¹' A)
  rw [hsum_rev]
  conv_lhs => rw [digitMeasure_def, hμ_eq, Dynamics.finset_sum_measure_apply]
  simp only [digitMeasure_def]

/-- Set-level reflection invariance $\mu((x \mapsto r(n, l) - x)'' S) = \mu(S)$ for $n > 0$,
$l > 1$. -/
theorem digitMeasure_image_reflection {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (S : Set ℝ) :
    digitMeasure n l ((fun x ↦ digitSup n l - x) '' S) = digitMeasure n l S := by
  let ρ : ℝ ≃ₜ ℝ :=
    { toFun := fun x ↦ digitSup n l - x, invFun := fun x ↦ digitSup n l - x
      left_inv := fun _ ↦ by ring, right_inv := fun _ ↦ by ring
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  calc digitMeasure n l ((fun x ↦ digitSup n l - x) '' S)
      = ((digitMeasure n l).map ρ.toMeasurableEquiv) (ρ '' S) := by
          rw [show (digitMeasure n l).map ρ.toMeasurableEquiv = digitMeasure n l from
            map_reflection_digitMeasure hn hl]; rfl
    _ = digitMeasure n l (ρ.toMeasurableEquiv ⁻¹' (ρ '' S)) :=
        ρ.toMeasurableEquiv.measurableEmbedding.map_apply (digitMeasure n l) (ρ '' S)
    _ = digitMeasure n l S := by
        rw [show (ρ.toMeasurableEquiv ⁻¹' (ρ '' S)) = ρ ⁻¹' (ρ '' S) from rfl, ρ.preimage_image]

end MeasureAPI

/-! ### Section 2: Set Density and Blow-Up Principle -/

section DensityAPI

/-- The $s(n, l)$-density $d(U) = \mu(U) / |U|^{s(n, l)}$ of a subset $U \subseteq \mathbb{R}$. -/
noncomputable def digitDensity (n l : ℕ) (U : Set ℝ) : ℝ :=
  (digitMeasure n l U).toReal / (Metric.diam U) ^ (digitDim n l)

lemma digitDensity_def (n l : ℕ) (U : Set ℝ) :
    digitDensity n l U = (digitMeasure n l U).toReal / (Metric.diam U) ^ (digitDim n l) := by rfl

/-- Nonnegativity $0 \le d(U)$ of `digitDensity`. -/
theorem digitDensity_nonneg (n l : ℕ) (U : Set ℝ) : 0 ≤ digitDensity n l U := by
  rw [digitDensity_def]
  exact div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg Metric.diam_nonneg _)

/-- Exact density of the level-$k$ union: $d(O_k) = |O_k|^{-s(n, l)}$ for $n > 0$, $1 < l$, and
$n \le l$. -/
theorem digitDensity_levelUnion {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) (k : ℕ) :
    digitDensity n l (levelUnion n l k) =
      (Metric.diam (levelUnion n l k)) ^ (-digitDim n l) := by
  have _ := isProbabilityMeasure_digitMeasure hn hl1
  have hμ_Ok : digitMeasure n l (levelUnion n l k) = 1 :=
    le_antisymm prob_le_one
      ((digitMeasure_digitCantorSet hn hl1 hl).symm.trans_le
        (measure_mono (digitCantorSet_subset_levelUnion hl1 hl k)))
  rw [digitDensity_def, hμ_Ok, ENNReal.toReal_one, one_div, Real.rpow_neg Metric.diam_nonneg]

/-- Diameter scaling $|\phi_w(U)| = l^{-|w|} |U|$ for bounded subsets $U \subseteq \mathbb{R}$. -/
theorem diam_wordMap_digitIFS_image {n l : ℕ} (hl : 1 < l)
    (w : Dynamics.Word (Fin n)) {U : Set ℝ} (hU_bdd : Bornology.IsBounded U) :
    Metric.diam (Dynamics.wordMap (digitIFS n l) w '' U) =
      (l : ℝ)⁻¹ ^ w.length * Metric.diam U := by
  have hsim := isContractingSimilarity_digitIFS (n := n) hl
  have hpow_pos : 0 < (l : ℝ)⁻¹ ^ w.length := by positivity
  have hdist : ∀ x y : ℝ, dist (Dynamics.wordMap (digitIFS n l) w x)
      (Dynamics.wordMap (digitIFS n l) w y) = (l : ℝ)⁻¹ ^ w.length * dist x y := fun x y ↦ by
    rw [Dynamics.IsContractingSimilarity.dist_wordMap hsim w x y, Dynamics.wordProd_const]
  have himg_bdd :=
    (Dynamics.lipschitzWith_wordMap (fun i ↦ (hsim i).lipschitzWith) w).isBounded_image hU_bdd
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (mul_nonneg hpow_pos.le Metric.diam_nonneg)
    fun a ha b hb ↦ by
      obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb; rw [hdist]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hU_bdd hx hy) hpow_pos.le) ?_
  have hU_diam : Metric.diam U ≤
      ((l : ℝ)⁻¹ ^ w.length)⁻¹ * Metric.diam (Dynamics.wordMap (digitIFS n l) w '' U) :=
    Metric.diam_le_of_forall_dist_le (mul_nonneg (inv_nonneg.mpr hpow_pos.le) Metric.diam_nonneg)
      fun x hx y hy ↦ by
        rw [show dist x y = ((l : ℝ)⁻¹ ^ w.length)⁻¹ *
            dist (Dynamics.wordMap (digitIFS n l) w x) (Dynamics.wordMap (digitIFS n l) w y) by
          rw [hdist x y, ← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]]
        exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem himg_bdd
          (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)) (inv_nonneg.mpr hpow_pos.le)
  exact (mul_le_mul_of_nonneg_left hU_diam hpow_pos.le).trans_eq
    (by rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul])

/-- Blow-up principle for finite words: $d(\phi_w(U)) = d(U)$ whenever $n > 0$, $1 < l$,
$n \le l$, and $U \subseteq [0, 1]$. -/
theorem digitDensity_image_wordMap {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    (w : Dynamics.Word (Fin n)) {U : Set ℝ} (hU : U ⊆ Set.Icc (0 : ℝ) 1) :
    digitDensity n l (Dynamics.wordMap (digitIFS n l) w '' U) = digitDensity n l U := by
  have _ := isProbabilityMeasure_digitMeasure hn hl1
  have hμ_scale : (digitMeasure n l (Dynamics.wordMap (digitIFS n l) w '' U)).toReal =
      (n : ℝ)⁻¹ ^ w.length * (digitMeasure n l U).toReal := by
    rw [digitMeasure_image_wordMap hn hl1 hl w hU, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hdiam_scale : (Metric.diam (Dynamics.wordMap (digitIFS n l) w '' U)) ^ digitDim n l =
      (n : ℝ)⁻¹ ^ w.length * (Metric.diam U) ^ digitDim n l := by
    rw [diam_wordMap_digitIFS_image hl1 w ((Metric.isBounded_Icc 0 1).subset hU),
      Real.mul_rpow (by positivity) Metric.diam_nonneg,
      ← Real.rpow_natCast ((l : ℝ)⁻¹) w.length, ← Real.rpow_mul (by positivity),
      mul_comm (w.length : ℝ) (digitDim n l), Real.rpow_mul (by positivity),
      inv_rpow_digitDim hn hl1, Real.rpow_natCast]
  rw [digitDensity_def, digitDensity_def, hμ_scale, hdiam_scale,
    mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hn.ne')))]

/-- Single-step blow-up principle: $d(\phi_i(U)) = d(U)$ for $n > 0$, $1 < l$, $n \le l$,
$i \in \mathrm{Fin}\,n$, and $U \subseteq [0, 1]$. -/
theorem digitDensity_image_digitIFS {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    (i : Fin n) {U : Set ℝ} (hU : U ⊆ Set.Icc (0 : ℝ) 1) :
    digitDensity n l (digitIFS n l i '' U) = digitDensity n l U := by
  simpa [Dynamics.wordMap_singleton] using digitDensity_image_wordMap hn hl1 hl [i] hU

/-- Reflection invariance of density: $d((x \mapsto r(n, l) - x) '' U) = d(U)$ for $n > 0$,
$l > 1$, and any subset $U \subseteq \mathbb{R}$. -/
theorem digitDensity_image_reflection {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (U : Set ℝ) :
    digitDensity n l ((fun x ↦ digitSup n l - x) '' U) = digitDensity n l U := by
  have hiso : Isometry (fun x : ℝ ↦ digitSup n l - x) := fun x y ↦ by
    simp only [edist_dist, Real.dist_eq]
    exact congrArg ENNReal.ofReal (by rw [show digitSup n l - x - (digitSup n l - y) =
      -(x - y) by ring, abs_neg])
  rw [digitDensity_def, digitDensity_def, digitMeasure_image_reflection hn hl U, hiso.diam_image]

end DensityAPI

/-! ### Section 3: Extremal Interval and Basic-Union Density Functionals -/

section ExtremalDensityFunctionals

/-- Predicate stating that $U \subseteq [0, 1]$ is a nondegenerate closed subinterval $[a, b]$ with
$0 \le a < b \le 1$. -/
def IsSubintervalIcc (U : Set ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ U = Set.Icc a b

lemma isSubintervalIcc_def (U : Set ℝ) :
    IsSubintervalIcc U = (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ U = Set.Icc a b) := by rfl

@[simp, grind =]
lemma isSubintervalIcc_iff {U : Set ℝ} :
    IsSubintervalIcc U ↔ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ U = Set.Icc a b := by rfl

/-- Every `IsSubintervalIcc` lies in $[0, 1]$. -/
lemma IsSubintervalIcc.subset_Icc {U : Set ℝ} (hU : IsSubintervalIcc U) :
    U ⊆ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a, b, ha, _, hb, rfl⟩ := isSubintervalIcc_iff.mp hU
  exact Set.Icc_subset_Icc ha hb

/-- Every `IsSubintervalIcc` has strictly positive diameter. -/
lemma IsSubintervalIcc.diam_pos {U : Set ℝ} (hU : IsSubintervalIcc U) :
    0 < Metric.diam U := by
  obtain ⟨a, b, _, hab, _, rfl⟩ := isSubintervalIcc_iff.mp hU
  rw [Real.diam_Icc hab.le]; linarith

/-- $[0, 1]$ itself satisfies `IsSubintervalIcc`. -/
lemma isSubintervalIcc_zero_one : IsSubintervalIcc (Set.Icc (0 : ℝ) 1) := by
  exact isSubintervalIcc_iff.mpr ⟨0, 1, le_rfl, zero_lt_one, le_rfl, rfl⟩

/-- Maximal closed-interval density
$d_{\max} = \sup \{ d(U) : U \subseteq [0, 1] \text{ nondegenerate closed interval} \}$. -/
noncomputable def maximalIntervalDensity (n l : ℕ) : ℝ :=
  sSup (digitDensity n l '' {U : Set ℝ | IsSubintervalIcc U})

lemma maximalIntervalDensity_def (n l : ℕ) :
    maximalIntervalDensity n l = sSup (digitDensity n l '' {U : Set ℝ | IsSubintervalIcc U}) := by
  rfl

/-- Union $\bigcup_{w \in S} \phi_w([0, 1])$ of basic intervals indexed by a finite set of words. -/
noncomputable def basicUnion (n l : ℕ) (S : Finset (Dynamics.Word (Fin n))) : Set ℝ :=
  ⋃ w ∈ S, basicInterval n l w

lemma basicUnion_def (n l : ℕ) (S : Finset (Dynamics.Word (Fin n))) :
    basicUnion n l S = ⋃ w ∈ S, basicInterval n l w := by rfl

@[simp, grind =]
lemma mem_basicUnion_iff {n l : ℕ} {S : Finset (Dynamics.Word (Fin n))} {x : ℝ} :
    x ∈ basicUnion n l S ↔ ∃ w ∈ S, x ∈ basicInterval n l w := by
  simp [basicUnion_def]

/-- Marion's family $\mathfrak{B}_k$ of all nonempty unions of level-$k$ basic intervals. -/
def basicUnionSet (n l k : ℕ) : Set (Set ℝ) :=
  {U : Set ℝ | ∃ S : Finset (Dynamics.Word (Fin n)),
    S.Nonempty ∧ S ⊆ Dynamics.wordsOfLengthFinset (Fin n) k ∧ U = basicUnion n l S}

lemma basicUnionSet_def (n l k : ℕ) :
    basicUnionSet n l k =
      {U : Set ℝ | ∃ S : Finset (Dynamics.Word (Fin n)),
        S.Nonempty ∧ S ⊆ Dynamics.wordsOfLengthFinset (Fin n) k ∧ U = basicUnion n l S} := by rfl

@[simp, grind =]
lemma mem_basicUnionSet_iff {n l k : ℕ} {U : Set ℝ} :
    U ∈ basicUnionSet n l k ↔
      ∃ S : Finset (Dynamics.Word (Fin n)),
        S.Nonempty ∧ S ⊆ Dynamics.wordsOfLengthFinset (Fin n) k ∧ U = basicUnion n l S := by
  rfl

/-- Finiteness of the level-$k$ basic-union family $\mathfrak{B}_k$. -/
theorem finite_basicUnionSet (n l k : ℕ) : (basicUnionSet n l k).Finite := by
  refine ((Dynamics.wordsOfLengthFinset (Fin n) k).powerset.finite_toSet.image
    (basicUnion n l)).subset ?_
  intro U hU
  obtain ⟨S, _, hS, rfl⟩ := mem_basicUnionSet_iff.mp hU
  exact ⟨S, Finset.mem_powerset.mpr hS, rfl⟩

/-- For $n > 0$, $O_k \in \mathfrak{B}_k$. -/
theorem levelUnion_mem_basicUnionSet {n l : ℕ} (hn : 0 < n) (k : ℕ) :
    levelUnion n l k ∈ basicUnionSet n l k := by
  rw [mem_basicUnionSet_iff]
  exact ⟨Dynamics.wordsOfLengthFinset (Fin n) k,
    ⟨List.replicate k ⟨0, hn⟩, Dynamics.mem_wordsOfLengthFinset_iff.mpr List.length_replicate⟩,
    Finset.Subset.refl _, (levelUnion_def n l k).trans (basicUnion_def n l _).symm⟩

/-- Nonemptiness of $\mathfrak{B}_k$ for $n > 0$. -/
theorem nonempty_basicUnionSet {n l : ℕ} (hn : 0 < n) (k : ℕ) :
    (basicUnionSet n l k).Nonempty :=
  ⟨levelUnion n l k, levelUnion_mem_basicUnionSet hn k⟩

/-- Maximum density $\max \{ d(U) : U \in \mathfrak{B}_k \}$ over level-$k$ basic unions. -/
noncomputable def maxBasicDensity (n l k : ℕ) : ℝ :=
  sSup (digitDensity n l '' basicUnionSet n l k)

lemma maxBasicDensity_def (n l k : ℕ) :
    maxBasicDensity n l k = sSup (digitDensity n l '' basicUnionSet n l k) := by rfl

/-- For $n > 0$, `maxBasicDensity n l k` is the greatest element of
`{ d(U) : U ∈ basicUnionSet n l k }`. -/
theorem isGreatest_maxBasicDensity {n l : ℕ} (hn : 0 < n) (k : ℕ) :
    IsGreatest (digitDensity n l '' basicUnionSet n l k) (maxBasicDensity n l k) := by
  have hfin : (digitDensity n l '' basicUnionSet n l k).Finite :=
    (finite_basicUnionSet n l k).image _
  have hne : (digitDensity n l '' basicUnionSet n l k).Nonempty :=
    (nonempty_basicUnionSet hn k).image _
  rw [maxBasicDensity_def]
  exact ⟨hne.csSup_mem hfin, fun _ hx ↦ le_csSup hfin.bddAbove hx⟩

/-- Predicate stating that $U \subseteq [0, 1]$ is a nondegenerate closed subinterval $[a, b]$
whose midpoint $(a + b) / 2$ belongs to $K$. -/
def IsCenteredSubinterval (K U : Set ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ (a + b) / 2 ∈ K ∧ U = Set.Icc a b

lemma isCenteredSubinterval_def (K U : Set ℝ) :
    IsCenteredSubinterval K U =
      (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ (a + b) / 2 ∈ K ∧ U = Set.Icc a b) := by rfl

@[simp, grind =]
lemma isCenteredSubinterval_iff {K U : Set ℝ} :
    IsCenteredSubinterval K U ↔
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ (a + b) / 2 ∈ K ∧ U = Set.Icc a b := by rfl

/-- Every `IsCenteredSubinterval K U` is an `IsSubintervalIcc U`. -/
lemma IsCenteredSubinterval.isSubintervalIcc {K U : Set ℝ} (hU : IsCenteredSubinterval K U) :
    IsSubintervalIcc U := by
  obtain ⟨a, b, ha, hab, hb, _, rfl⟩ := isCenteredSubinterval_iff.mp hU
  exact isSubintervalIcc_iff.mpr ⟨a, b, ha, hab, hb, rfl⟩

/-- Minimal centered density
$d_{\mathrm{mc}} = \inf \{ d(U) : U \subseteq [0, 1] \text{ closed interval centered in }
C(n, l) \}$. -/
noncomputable def minimalCenteredDensity (n l : ℕ) : ℝ :=
  sInf (digitDensity n l '' {U : Set ℝ | IsCenteredSubinterval (digitCantorSet n l) U})

lemma minimalCenteredDensity_def (n l : ℕ) :
    minimalCenteredDensity n l =
      sInf (digitDensity n l '' {U : Set ℝ | IsCenteredSubinterval (digitCantorSet n l) U}) := by
  rfl

/-- Lower boundedness of the centered-subinterval densities by $0$. -/
lemma bddBelow_centeredSubinterval_digitDensity (n l : ℕ) :
    BddBelow (digitDensity n l '' {U : Set ℝ | IsCenteredSubinterval (digitCantorSet n l) U}) :=
  ⟨0, by rintro _ ⟨U, _, rfl⟩; exact digitDensity_nonneg n l U⟩

end ExtremalDensityFunctionals

end Papers.arxiv_2204_04725

end
