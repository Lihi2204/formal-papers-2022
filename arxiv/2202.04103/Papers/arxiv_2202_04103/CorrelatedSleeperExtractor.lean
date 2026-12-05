module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.CorrelatedSleeperDefs

import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extractor Decoupling Maps for the Correlated Sleeper Problem

Formalizes the extractor $E_n : [0, 1] \to \mathrm{Fin}\, n \times [0, 1]$, addition modulo $n$
($\oplus_n$), Appendix A.1 tensor decoupling, decoupling maps
`extractPair2`/`extractPair1_3`/`extractPair2_3`, and strategy evaluation.

## Main declarations

- `Papers.arxiv_2202_04103.extractor`, `addMod`, `measurePreserving_extractor`,
  `uniformFintype_map_addMod`, `measurePreserving_skewAddMod`, `measurePreserving_addMod_pair`,
  `measurePreserving_addMod_triple1`, `measurePreserving_addMod_triple2`, `extractPair2`,
  `extractPair1_3`, `extractPair2_3`, `extractedSleeperStrategy`,
  `isMeasurableFiber_extractedSleeperStrategy`, `sleeperMarginal_det_comp_extractor`,
  `sleeperDist1_det_comp_extractor`, `sleeperDist2_det_comp_extractor`.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`,
App. A.1): $E_n$ (`extractor`), $\oplus_n$ (`addMod`),
(`extractedSleeperStrategy`),  (`measurePreserving_extractor`),
 (`uniformFintype_map_addMod`, `measurePreserving_addMod_*`),
 (`extractPair2`, `extractPair1_3`, `extractPair2_3`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

section ExtractorAndAddMod

/-- Base-`n` interval extractor $E_n : [0, 1] \to \mathrm{Fin}\,n \times [0, 1]$ sending
$\alpha < 1$ to $(\lfloor n\alpha \rfloor, n\alpha - \lfloor n\alpha \rfloor)$ and `1` to
`(n - 1, 1)`. -/
def extractor (n : ℕ) (hn : 0 < n) (x : unitInterval) : Fin n × unitInterval :=
  if hx : (x : ℝ) = 1 then (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, (1 : unitInterval))
  else (⟨Nat.floor ((n : ℝ) * x), Nat.cast_lt.mp <|
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) x.2.1)).trans_lt
        (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hn) (lt_of_le_of_ne x.2.2 hx))⟩,
    ⟨(n : ℝ) * x - Nat.floor ((n : ℝ) * x), sub_nonneg.mpr
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) x.2.1)),
      sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one ((n : ℝ) * x)).le⟩)

/-- Definitional unfolding of `extractor`. -/
theorem extractor_def (n : ℕ) (hn : 0 < n) :
    extractor n hn = fun (x : unitInterval) ↦
      if hx : (x : ℝ) = 1 then (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, (1 : unitInterval))
      else (⟨Nat.floor ((n : ℝ) * x), Nat.cast_lt.mp <|
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) x.2.1)).trans_lt
            (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hn) (lt_of_le_of_ne x.2.2 hx))⟩,
        ⟨(n : ℝ) * x - Nat.floor ((n : ℝ) * x), sub_nonneg.mpr
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) x.2.1)),
          sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one ((n : ℝ) * x)).le⟩) := by rfl

/-- First coordinate value of `extractor`. -/
@[simp, grind =] theorem extractor_fst_apply (n : ℕ) (hn : 0 < n) (x : unitInterval) :
    ((extractor n hn x).1 : ℕ) = if (x : ℝ) = 1 then n - 1 else Nat.floor ((n : ℝ) * x) := by
  by_cases hx : (x : ℝ) = 1 <;> simp [extractor_def, hx]

/-- Second coordinate value of `extractor`. -/
@[simp, grind =] theorem extractor_snd_apply (n : ℕ) (hn : 0 < n) (x : unitInterval) :
    ((extractor n hn x).2 : ℝ) =
      if (x : ℝ) = 1 then 1 else (n : ℝ) * x - Nat.floor ((n : ℝ) * x) := by
  by_cases hx : (x : ℝ) = 1 <;> simp [extractor_def, hx]

/-- Addition modulo `n` on `Fin n` ($\oplus_n$). -/
def addMod (n : ℕ) (i j : Fin n) : Fin n := ⟨((i : ℕ) + (j : ℕ)) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional unfolding of `addMod`. -/
theorem addMod_def (n : ℕ) (i j : Fin n) :
    addMod n i j = ⟨((i : ℕ) + (j : ℕ)) % n, Nat.mod_lt _ i.pos⟩ := by rfl

/-- Pointwise evaluation of `addMod`. -/
@[simp, grind =] theorem addMod_apply (n : ℕ) (i j : Fin n) :
    ((addMod n i j : Fin n) : ℕ) = ((i : ℕ) + (j : ℕ)) % n := by rfl

end ExtractorAndAddMod

section ExtractorMeasurePreserving

private lemma uniformFintype_toMeasure_apply {γ : Type*} [Fintype γ] [Nonempty γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (s : Set γ) [DecidablePred (· ∈ s)] :
    (PMF.uniformFintype γ).toMeasure s =
      ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) * (Fintype.card γ : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_fintype]; simp_rw [Set.indicator_apply, PMF.uniformFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

private lemma extractor_fst_eq_set (n : ℕ) (hn : 0 < n) (i : Fin n) :
    {x : unitInterval | (extractor n hn x).1 = i} =
      (if i.1 + 1 = n then {(1 : unitInterval)} else (∅ : Set unitInterval)) ∪
        (((fun x : unitInterval ↦ (n : ℝ) * x) ⁻¹' Set.Ico (i.1 : ℝ) ((i.1 : ℝ) + 1)) ∩
          {(1 : unitInterval)}ᶜ) := by
  classical
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_Ico, Set.mem_compl_iff, Set.mem_singleton_iff]
  by_cases hx1 : (x : ℝ) = 1
  · simp only [show x = 1 from Subtype.ext hx1, not_true_eq_false, and_false, or_false]
    split_ifs with hlast
    · simp only [Set.mem_singleton_iff]; exact ⟨fun _ ↦ trivial, fun _ ↦ by ext; simp; omega⟩
    · simp only [Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hlast (by have hv := congrArg Fin.val h; simp at hv; omega)
  · have hxne : x ≠ 1 := fun h ↦ hx1 (congrArg Subtype.val h)
    have hnn : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) x.2.1
    rw [show (x ∈ if i.1 + 1 = n then ({1} : Set unitInterval) else ∅) ↔ False by
        split_ifs <;> simp [hxne], false_or, and_iff_left hxne]
    refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · have hfl : Nat.floor ((n : ℝ) * x) = i.1 := by simpa [hx1] using congrArg Fin.val h
      exact ⟨hfl ▸ Nat.floor_le hnn, by simpa [hfl] using Nat.lt_floor_add_one ((n : ℝ) * x)⟩
    · ext; simp only [extractor_fst_apply, hx1, ↓reduceIte]
      exact (Nat.floor_eq_iff hnn).mpr ⟨hlo, hhi⟩

/-- The extractor $E_n : [0, 1] \to \mathrm{Fin}\,n \times [0, 1]$ is measurable. -/
theorem measurable_extractor (n : ℕ) (hn : 0 < n) : Measurable (extractor n hn) := by
  classical
  have hfst : Measurable (fun x : unitInterval ↦ (extractor n hn x).1) := fun s _ ↦ by
    rw [show (fun x : unitInterval ↦ (extractor n hn x).1) ⁻¹' s =
        ⋃ (i : Fin n) (_ : i ∈ s), {x : unitInterval | (extractor n hn x).1 = i} by ext x; simp]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ ?_
    rw [extractor_fst_eq_set n hn i]
    exact MeasurableSet.union (by split_ifs <;> [exact measurableSet_singleton 1; exact .empty])
      (((measurable_const.mul measurable_subtype_coe) measurableSet_Ico).inter
        (measurableSet_singleton 1).compl)
  have hfun : (fun x : unitInterval ↦ ((extractor n hn x).2 : ℝ)) =
      fun x ↦ if x = 1 then (1 : ℝ) else (n : ℝ) * x - (((extractor n hn x).1 : ℕ) : ℝ) := by
    ext x; by_cases hx : (x : ℝ) = 1
    · simp [show x = 1 from Subtype.ext hx]
    · simp [hx, show x ≠ 1 from fun h ↦ hx (congrArg Subtype.val h)]
  have hsnd : Measurable (fun x : unitInterval ↦ ((extractor n hn x).2 : ℝ)) := by
    rw [hfun]
    exact Measurable.ite (measurableSet_singleton (1 : unitInterval)) measurable_const
      ((measurable_const.mul measurable_subtype_coe).sub
        ((measurable_from_top (f := fun i : Fin n ↦ ((i : ℕ) : ℝ))).comp hfst))
  exact hfst.prodMk hsnd.subtype_mk

private lemma extractor_preimage_singleton_Iic (n : ℕ) (hn : 0 < n) (i : Fin n)
    (b : unitInterval) :
    (volume : Measure unitInterval) ((extractor n hn) ⁻¹' ({i} ×ˢ Set.Iic b)) =
      (n : ℝ≥0∞)⁻¹ * (volume : Measure unitInterval) (Set.Iic b) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi1 : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  rw [← measure_sdiff_null (measure_singleton (1 : unitInterval)), unitInterval.volume_apply,
    unitInterval.volume_Iic]
  by_cases hb1 : (b : ℝ) = 1
  · have himg : Subtype.val '' (((extractor n hn) ⁻¹' ({i} ×ˢ Set.Iic b)) \ {1}) =
        Set.Ico ((i.1 : ℝ) / n) (((i.1 : ℝ) + 1) / n) \ {1} := by
      ext y; constructor
      · rintro ⟨x, ⟨⟨h1, _⟩, hxne⟩, rfl⟩
        have hx1 : (x : ℝ) ≠ 1 := fun h ↦ hxne (Subtype.ext h)
        have hfl : Nat.floor ((n : ℝ) * x) = i.1 := by simpa [hx1] using congrArg Fin.val h1
        exact ⟨⟨(div_le_iff₀' hn0).mpr (hfl ▸ Nat.floor_le (mul_nonneg hn0.le x.2.1)),
          (lt_div_iff₀' hn0).mpr (by simpa [hfl] using Nat.lt_floor_add_one ((n : ℝ) * x))⟩, hx1⟩
      · rintro ⟨⟨hlo, hhi⟩, hy1⟩; rw [Set.mem_singleton_iff] at hy1
        have hym : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hn0.le) hlo,
          le_trans hhi.le ((div_le_one hn0).mpr hi1)⟩
        have hfl : Nat.floor ((n : ℝ) * y) = i.1 := (Nat.floor_eq_iff (mul_nonneg hn0.le hym.1)).mpr
          ⟨(div_le_iff₀' hn0).mp hlo, (lt_div_iff₀' hn0).mp hhi⟩
        exact ⟨⟨y, hym⟩, ⟨⟨by ext; simp [hy1, hfl],
          by rw [Set.mem_Iic, ← Subtype.coe_le_coe, hb1]; exact (extractor n hn ⟨y, hym⟩).2.2.2⟩,
          fun h ↦ hy1 (congrArg Subtype.val h)⟩, rfl⟩
    rw [himg, measure_sdiff_null (measure_singleton (1 : ℝ)), Real.volume_Ico, hb1,
      ENNReal.ofReal_one, mul_one, show ((i.1 : ℝ) + 1) / n - (i.1 : ℝ) / n = (n : ℝ)⁻¹ by
        field_simp [hn0.ne']; ring, ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_natCast]
  · have himg : Subtype.val '' (((extractor n hn) ⁻¹' ({i} ×ˢ Set.Iic b)) \ {1}) =
        Set.Icc ((i.1 : ℝ) / n) (((i.1 : ℝ) + b) / n) := by
      ext y; constructor
      · rintro ⟨x, ⟨⟨h1, h2⟩, hxne⟩, rfl⟩
        have hx1 : (x : ℝ) ≠ 1 := fun h ↦ hxne (Subtype.ext h)
        have hfl : Nat.floor ((n : ℝ) * x) = i.1 := by simpa [hx1] using congrArg Fin.val h1
        have hsnd : (n : ℝ) * x - i.1 ≤ (b : ℝ) := by
          simpa [extractor_snd_apply, hx1, hfl] using Subtype.coe_le_coe.mpr h2
        exact ⟨(div_le_iff₀' hn0).mpr (hfl ▸ Nat.floor_le (mul_nonneg hn0.le x.2.1)),
          (le_div_iff₀' hn0).mpr (by linarith)⟩
      · rintro ⟨hlo, hhi⟩
        have hb_lt : (b : ℝ) < 1 := lt_of_le_of_ne b.2.2 hb1
        have hy_lt1 : y < 1 := lt_of_le_of_lt hhi ((div_lt_one hn0).mpr (by linarith))
        have hym : y ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hn0.le) hlo, hy_lt1.le⟩
        have hfl : Nat.floor ((n : ℝ) * y) = i.1 := (Nat.floor_eq_iff (mul_nonneg hn0.le hym.1)).mpr
          ⟨(div_le_iff₀' hn0).mp hlo, by linarith [(le_div_iff₀' hn0).mp hhi]⟩
        exact ⟨⟨y, hym⟩, ⟨⟨by ext; simp [hy_lt1.ne, hfl], by
          rw [Set.mem_Iic, ← Subtype.coe_le_coe, extractor_snd_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hy_lt1.ne), hfl]
          exact sub_le_iff_le_add'.mpr ((le_div_iff₀' hn0).mp hhi)⟩,
          fun h ↦ hy_lt1.ne (congrArg Subtype.val h)⟩, rfl⟩
    rw [himg, Real.volume_Icc, show ((i.1 : ℝ) + b) / n - (i.1 : ℝ) / n = (n : ℝ)⁻¹ * b by
        field_simp [hn0.ne']; ring, ENNReal.ofReal_mul (inv_nonneg.mpr hn0.le),
      ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_natCast]

/-- **Eq.**: the interval extractor $E_n$ pushes the Lebesgue
probability measure on `[0, 1]` forward to `U_n × volume` on `Fin n × [0, 1]`. -/
theorem measurePreserving_extractor (n : ℕ) (hn : 0 < n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    MeasurePreserving (extractor n hn) (volume : Measure unitInterval)
      (((PMF.uniformFintype (Fin n)).toMeasure).prod (volume : Measure unitInterval)) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hm := measurable_extractor n hn
  have hslice : ∀ i : Fin n,
      Measure.map (fun x : unitInterval ↦ (extractor n hn x).2)
          ((volume : Measure unitInterval).restrict {x | (extractor n hn x).1 = i}) =
        (n : ℝ≥0∞)⁻¹ • (volume : Measure unitInterval) := fun i ↦ by
    refine Measure.ext_of_Iic _ _ fun b ↦ ?_
    rw [Measure.map_apply hm.snd measurableSet_Iic,
      Measure.restrict_apply (hm.snd measurableSet_Iic),
      show (fun x ↦ (extractor n hn x).2) ⁻¹' Set.Iic b ∩ {x | (extractor n hn x).1 = i} =
        (extractor n hn) ⁻¹' ({i} ×ˢ Set.Iic b) by ext x; simp [and_comm],
      extractor_preimage_singleton_Iic n hn i b, smul_apply, smul_eq_mul]
  refine ⟨hm, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  have hdisj : (↑(Finset.univ.filter (· ∈ s)) : Set (Fin n)).PairwiseDisjoint
      (fun i ↦ (extractor n hn) ⁻¹' ({i} ×ˢ t)) := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.1.symm.trans h2.1)
  rw [Measure.map_apply hm (hs.prod ht), show (extractor n hn) ⁻¹' (s ×ˢ t) =
      ⋃ i ∈ Finset.univ.filter (· ∈ s), (extractor n hn) ⁻¹' ({i} ×ˢ t) by ext x; simp,
    measure_biUnion_finset hdisj fun i _ ↦ hm ((measurableSet_singleton i).prod ht)]
  have hterm : ∀ i : Fin n, (volume : Measure unitInterval) ((extractor n hn) ⁻¹' ({i} ×ˢ t)) =
      (n : ℝ≥0∞)⁻¹ * (volume : Measure unitInterval) t := fun i ↦ by
    have hs_eq := congrArg (fun μ : Measure unitInterval ↦ μ t) (hslice i)
    rwa [Measure.map_apply hm.snd ht, Measure.restrict_apply (hm.snd ht),
      show (fun x ↦ (extractor n hn x).2) ⁻¹' t ∩ {x : unitInterval | (extractor n hn x).1 = i} =
        (extractor n hn) ⁻¹' ({i} ×ˢ t) by ext x; simp [and_comm]] at hs_eq
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  rw [uniformFintype_toMeasure_apply s, Fintype.card_fin]

end ExtractorMeasurePreserving

section AddModInvariance

private def addModEquiv (n : ℕ) (j : Fin n) : Fin n ≃ Fin n where
  toFun i := addMod n i j
  invFun k := addMod n k ⟨(n - j.1) % n, Nat.mod_lt _ j.pos⟩
  left_inv i := by
    ext; simp only [addMod_apply]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc, Nat.add_sub_of_le j.2.le, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  right_inv k := by
    ext; simp only [addMod_apply]
    rw [Nat.mod_add_mod, add_right_comm k.1, Nat.add_mod_mod, add_assoc, Nat.add_sub_of_le j.2.le,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.2]

private lemma addMod_comm (n : ℕ) (i j : Fin n) : addMod n i j = addMod n j i := by
  ext; simp [addMod_def, add_comm]

/-- **Eq.**: adding a fixed offset `j` modulo `n` preserves the
uniform distribution `PMF.uniformFintype (Fin n)`. -/
theorem uniformFintype_map_addMod (n : ℕ) (hn : 0 < n) (j : Fin n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (PMF.uniformFintype (Fin n)).map (fun i ↦ addMod n i j) = PMF.uniformFintype (Fin n) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; ext k
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_eq_single ((addModEquiv n j).symm k) fun i hi ↦ ?_]
  · have h : addMod n ((addModEquiv n j).symm k) j = k := (addModEquiv n j).apply_symm_apply k
    simp [h, PMF.uniformFintype_apply]
  · simp [show k ≠ addMod n i j from
      fun h ↦ hi ((Equiv.eq_symm_apply (addModEquiv n j)).mpr h.symm)]

private lemma uniformFintype_prod_toMeasure {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    (PMF.uniformFintype α).toMeasure.prod (PMF.uniformFintype β).toMeasure =
      (PMF.uniformFintype (α × β)).toMeasure := by
  classical
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [uniformFintype_toMeasure_apply (s ×ˢ t), uniformFintype_toMeasure_apply s,
    uniformFintype_toMeasure_apply t, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    show (Finset.univ.filter (· ∈ s ×ˢ t)).card =
      (Finset.univ.filter (· ∈ s)).card * (Finset.univ.filter (· ∈ t)).card by
      rw [← Finset.card_product]; congr 1; ext p; simp, Nat.cast_mul]; ring

private lemma measurePreserving_uniformFintype_equiv {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (e : X ≃ X) :
    MeasurePreserving e (PMF.uniformFintype X).toMeasure (PMF.uniformFintype X).toMeasure := by
  classical
  refine ⟨measurable_of_countable e, ?_⟩; ext s hs
  rw [Measure.map_apply (measurable_of_countable e) hs,
    uniformFintype_toMeasure_apply, uniformFintype_toMeasure_apply]
  congr 2; exact Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ by simpa using hx)
    (fun _ _ _ _ h ↦ e.injective h) fun y hy ↦ ⟨e.symm y, by simpa using hy, by simp⟩

private lemma measurePreserving_snd_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] :
    MeasurePreserving (Prod.snd : α × β → β) (μ.prod ν) ν := by
  refine ⟨measurable_snd, ?_⟩; ext s hs
  rw [Measure.map_apply measurable_snd hs, Measure.prod_apply (measurable_snd hs)]
  simp [show ∀ a : α, Prod.mk a ⁻¹' (Prod.snd ⁻¹' s) = s from fun _ ↦ rfl]

/-- Bijective skew-shift `(i₀, i₁) ↦ (i₀, addMod n i₀ i₁)` preserves `U_n × U_n`. -/
theorem measurePreserving_skewAddMod (n : ℕ) (hn : 0 < n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    MeasurePreserving (fun p : Fin n × Fin n ↦ (p.1, addMod n p.1 p.2))
      ((PMF.uniformFintype (Fin n)).toMeasure.prod (PMF.uniformFintype (Fin n)).toMeasure)
      ((PMF.uniformFintype (Fin n)).toMeasure.prod (PMF.uniformFintype (Fin n)).toMeasure) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; dsimp only; rw [uniformFintype_prod_toMeasure]
  exact measurePreserving_uniformFintype_equiv
    { toFun := fun p ↦ (p.1, addMod n p.1 p.2)
      invFun := fun p ↦ (p.1, (addModEquiv n p.1).symm p.2)
      left_inv := fun p ↦ Prod.ext rfl (by
        dsimp; rw [addMod_comm]; exact (addModEquiv n p.1).symm_apply_apply p.2)
      right_inv := fun p ↦ Prod.ext rfl (by
        dsimp; rw [addMod_comm]; exact (addModEquiv n p.1).apply_symm_apply p.2) }

/-- Pairwise modular sum `(i₀, i₁) ↦ addMod n i₀ i₁` preserves `U_n × U_n → U_n`. -/
theorem measurePreserving_addMod_pair (n : ℕ) (hn : 0 < n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    MeasurePreserving (fun p : Fin n × Fin n ↦ addMod n p.1 p.2)
      ((PMF.uniformFintype (Fin n)).toMeasure.prod (PMF.uniformFintype (Fin n)).toMeasure)
      (PMF.uniformFintype (Fin n)).toMeasure :=
  (measurePreserving_snd_prob _ _).comp (measurePreserving_skewAddMod n hn)

private lemma measurePreserving_addMod_triple_of_equiv (n : ℕ) (hn : 0 < n)
    (e : Fin n × Fin n × Fin n ≃ Fin n × Fin n × Fin n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    MeasurePreserving (fun q : Fin n × Fin n × Fin n ↦ (e q).2)
      ((PMF.uniformFintype (Fin n)).toMeasure.prod
        ((PMF.uniformFintype (Fin n)).toMeasure.prod (PMF.uniformFintype (Fin n)).toMeasure))
      (PMF.uniformFintype (Fin n × Fin n)).toMeasure := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  let _ : Nonempty (Fin n × Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩)⟩
  refine (measurePreserving_snd_prob (PMF.uniformFintype (Fin n)).toMeasure
    (PMF.uniformFintype (Fin n × Fin n)).toMeasure).comp ?_
  rw [uniformFintype_prod_toMeasure (α := Fin n) (β := Fin n),
    uniformFintype_prod_toMeasure (α := Fin n) (β := Fin n × Fin n)]
  exact measurePreserving_uniformFintype_equiv e

/-- Three-fold modular map `(i₀, i₁, i₂) ↦ (addMod n i₀ i₁, addMod n i₀ i₂)` preserves
`U_n × (U_n × U_n) → U_{n × n}`. -/
theorem measurePreserving_addMod_triple1 (n : ℕ) (hn : 0 < n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    MeasurePreserving (fun q : Fin n × Fin n × Fin n ↦ (addMod n q.1 q.2.1, addMod n q.1 q.2.2))
      ((PMF.uniformFintype (Fin n)).toMeasure.prod
        ((PMF.uniformFintype (Fin n)).toMeasure.prod (PMF.uniformFintype (Fin n)).toMeasure))
      (PMF.uniformFintype (Fin n × Fin n)).toMeasure :=
  measurePreserving_addMod_triple_of_equiv n hn
    { toFun := fun q ↦ (q.1, addMod n q.1 q.2.1, addMod n q.1 q.2.2)
      invFun := fun q ↦ (q.1, (addModEquiv n q.1).symm q.2.1, (addModEquiv n q.1).symm q.2.2)
      left_inv := fun ⟨i₀, i₁, i₂⟩ ↦ congrArg (i₀, ·) (by
        dsimp; rw [addMod_comm n i₀ i₁, addMod_comm n i₀ i₂]
        exact Prod.ext ((addModEquiv n i₀).symm_apply_apply i₁)
          ((addModEquiv n i₀).symm_apply_apply i₂))
      right_inv := fun ⟨i₀, j₁, j₂⟩ ↦ congrArg (i₀, ·) (by
        dsimp; rw [addMod_comm n i₀ _, addMod_comm n i₀ _]
        exact Prod.ext ((addModEquiv n i₀).apply_symm_apply j₁)
          ((addModEquiv n i₀).apply_symm_apply j₂)) }

/-- Symmetric three-fold modular map `(i₀, i₁, i₂) ↦ (addMod n i₀ i₂, addMod n i₁ i₂)` preserves
`U_n × (U_n × U_n) → U_{n × n}`. -/
theorem measurePreserving_addMod_triple2 (n : ℕ) (hn : 0 < n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    MeasurePreserving (fun q : Fin n × Fin n × Fin n ↦ (addMod n q.1 q.2.2, addMod n q.2.1 q.2.2))
      ((PMF.uniformFintype (Fin n)).toMeasure.prod
        ((PMF.uniformFintype (Fin n)).toMeasure.prod (PMF.uniformFintype (Fin n)).toMeasure))
      (PMF.uniformFintype (Fin n × Fin n)).toMeasure :=
  measurePreserving_addMod_triple_of_equiv n hn
    { toFun := fun q ↦ (q.2.2, addMod n q.1 q.2.2, addMod n q.2.1 q.2.2)
      invFun := fun q ↦ ((addModEquiv n q.1).symm q.2.1, (addModEquiv n q.1).symm q.2.2, q.1)
      left_inv := fun ⟨i₀, i₁, i₂⟩ ↦ Prod.ext ((addModEquiv n i₂).symm_apply_apply i₀)
        (Prod.ext ((addModEquiv n i₂).symm_apply_apply i₁) rfl)
      right_inv := fun ⟨i₂, j₁, j₂⟩ ↦ congrArg (i₂, ·) <|
        Prod.ext ((addModEquiv n i₂).apply_symm_apply j₁) ((addModEquiv n i₂).apply_symm_apply j₂) }

end AddModInvariance

section DecouplingMaps

/-- Two-input extractor decoupling map `SourceSpace 2 → Fin n × SourceSpace 2`. -/
def extractPair2 (n : ℕ) (hn : 0 < n) (x : SourceSpace 2) : Fin n × SourceSpace 2 :=
  (addMod n (extractor n hn (x 0)).1 (extractor n hn (x 1)).1,
   ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2])

/-- Definitional unfolding of `extractPair2`. -/
theorem extractPair2_def (n : ℕ) (hn : 0 < n) (x : SourceSpace 2) :
    extractPair2 n hn x = (addMod n (extractor n hn (x 0)).1 (extractor n hn (x 1)).1,
      ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2]) := by rfl

/-- First coordinate of `extractPair2`. -/
@[simp, grind =] theorem extractPair2_fst (n : ℕ) (hn : 0 < n) (x : SourceSpace 2) :
    (extractPair2 n hn x).1 = addMod n (extractor n hn (x 0)).1 (extractor n hn (x 1)).1 := by rfl

/-- Second coordinate of `extractPair2`. -/
@[simp, grind =] theorem extractPair2_snd (n : ℕ) (hn : 0 < n) (x : SourceSpace 2) :
    (extractPair2 n hn x).2 = ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2] := by rfl

/-- Three-input decoupling map for `sleeperDist1`. -/
def extractPair1_3 (n : ℕ) (hn : 0 < n) (x : SourceSpace 3) : (Fin n × Fin n) × SourceSpace 3 :=
  ((addMod n (extractor n hn (x 0)).1 (extractor n hn (x 1)).1,
    addMod n (extractor n hn (x 0)).1 (extractor n hn (x 2)).1),
   ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2, (extractor n hn (x 2)).2])

/-- Definitional unfolding of `extractPair1_3`. -/
theorem extractPair1_3_def (n : ℕ) (hn : 0 < n) (x : SourceSpace 3) :
    extractPair1_3 n hn x = ((addMod n (extractor n hn (x 0)).1 (extractor n hn (x 1)).1,
        addMod n (extractor n hn (x 0)).1 (extractor n hn (x 2)).1),
      ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2, (extractor n hn (x 2)).2]) := by rfl

/-- First coordinate of `extractPair1_3`. -/
@[simp, grind =] theorem extractPair1_3_fst (n : ℕ) (hn : 0 < n) (x : SourceSpace 3) :
    (extractPair1_3 n hn x).1 = (addMod n (extractor n hn (x 0)).1 (extractor n hn (x 1)).1,
      addMod n (extractor n hn (x 0)).1 (extractor n hn (x 2)).1) := by rfl

/-- Second coordinate of `extractPair1_3`. -/
@[simp, grind =] theorem extractPair1_3_snd (n : ℕ) (hn : 0 < n) (x : SourceSpace 3) :
    (extractPair1_3 n hn x).2 =
      ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2, (extractor n hn (x 2)).2] := by rfl

/-- Three-input decoupling map for `sleeperDist2`. -/
def extractPair2_3 (n : ℕ) (hn : 0 < n) (x : SourceSpace 3) : (Fin n × Fin n) × SourceSpace 3 :=
  ((addMod n (extractor n hn (x 0)).1 (extractor n hn (x 2)).1,
    addMod n (extractor n hn (x 1)).1 (extractor n hn (x 2)).1),
   ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2, (extractor n hn (x 2)).2])

/-- Definitional unfolding of `extractPair2_3`. -/
theorem extractPair2_3_def (n : ℕ) (hn : 0 < n) (x : SourceSpace 3) :
    extractPair2_3 n hn x = ((addMod n (extractor n hn (x 0)).1 (extractor n hn (x 2)).1,
        addMod n (extractor n hn (x 1)).1 (extractor n hn (x 2)).1),
      ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2, (extractor n hn (x 2)).2]) := by rfl

/-- First coordinate of `extractPair2_3`. -/
@[simp, grind =] theorem extractPair2_3_fst (n : ℕ) (hn : 0 < n) (x : SourceSpace 3) :
    (extractPair2_3 n hn x).1 = (addMod n (extractor n hn (x 0)).1 (extractor n hn (x 2)).1,
      addMod n (extractor n hn (x 1)).1 (extractor n hn (x 2)).1) := by rfl

/-- Second coordinate of `extractPair2_3`. -/
@[simp, grind =] theorem extractPair2_3_snd (n : ℕ) (hn : 0 < n) (x : SourceSpace 3) :
    (extractPair2_3 n hn x).2 =
      ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2, (extractor n hn (x 2)).2] := by rfl

private lemma measurePreserving_prodAssoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μα : Measure α) (μβ : Measure β) (μγ : Measure γ)
    [SFinite μα] [SFinite μβ] [SFinite μγ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ)
      ((μα.prod μβ).prod μγ) (μα.prod (μβ.prod μγ)) :=
  ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩

private lemma measurePreserving_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ)
    [SFinite μα] [SFinite μβ] [SFinite μγ] [SFinite μδ] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μα.prod μβ).prod (μγ.prod μδ)) ((μα.prod μγ).prod (μβ.prod μδ)) :=
  have sw : MeasurePreserving (MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β)
      (μβ.prod μγ) (μγ.prod μβ) := ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
  (measurePreserving_prodAssoc μα μγ (μβ.prod μδ)).symm.comp
    (((MeasurePreserving.id μα).prod (measurePreserving_prodAssoc μγ μβ μδ)).comp <|
      ((MeasurePreserving.id μα).prod (sw.prod (MeasurePreserving.id μδ))).comp <|
        ((MeasurePreserving.id μα).prod (measurePreserving_prodAssoc μβ μγ μδ).symm).comp
          (measurePreserving_prodAssoc μα μβ (μγ.prod μδ)))

/-- **Eq. / two-source decoupling**: `extractPair2` pushes
`sourceMeasure 2` forward to `U_n × sourceMeasure 2`. -/
theorem measurePreserving_extractPair2 (n : ℕ) (hn : 0 < n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    MeasurePreserving (extractPair2 n hn) (sourceMeasure 2)
      (((PMF.uniformFintype (Fin n)).toMeasure).prod (sourceMeasure 2)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfin2 : MeasurePreserving MeasurableEquiv.finTwoArrow (sourceMeasure 2)
      ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) := by
    rw [sourceMeasure_def]; exact measurePreserving_finTwoArrow (volume : Measure unitInterval)
  rw [← show (Prod.map (fun p : Fin n × Fin n ↦ addMod n p.1 p.2)
        ⇑MeasurableEquiv.finTwoArrow.symm) ∘ (fun p : (Fin n × unitInterval) ×
          (Fin n × unitInterval) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
        (Prod.map (extractor n hn) (extractor n hn)) ∘ ⇑MeasurableEquiv.finTwoArrow =
        extractPair2 n hn by funext x; exact Prod.ext rfl (by funext i; fin_cases i <;> rfl)]
  exact ((measurePreserving_addMod_pair n hn).prod hfin2.symm).comp <|
    (measurePreserving_prodProdProdComm _ _ _ _).comp <|
      ((measurePreserving_extractor n hn).prod (measurePreserving_extractor n hn)).comp hfin2

private lemma measurePreserving_extractTriple_of (n : ℕ) (hn : 0 < n)
    (g : Fin n × Fin n × Fin n → Fin n × Fin n)
    (hg : let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
      MeasurePreserving g ((PMF.uniformFintype (Fin n)).toMeasure.prod
        ((PMF.uniformFintype (Fin n)).toMeasure.prod (PMF.uniformFintype (Fin n)).toMeasure))
        (PMF.uniformFintype (Fin n × Fin n)).toMeasure) :
    let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    MeasurePreserving (fun x : SourceSpace 3 ↦
        (g ((extractor n hn (x 0)).1, (extractor n hn (x 1)).1, (extractor n hn (x 2)).1),
         ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2, (extractor n hn (x 2)).2]))
      (sourceMeasure 3)
      (((PMF.uniformFintype (Fin n × Fin n)).toMeasure).prod (sourceMeasure 3)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have hfin3 : MeasurePreserving (TauCeti.finThreeArrow (β := unitInterval)) (sourceMeasure 3)
      ((volume : Measure unitInterval).prod
        ((volume : Measure unitInterval).prod (volume : Measure unitInterval))) := by
    rw [sourceMeasure_def]; exact TauCeti.measurePreserving_finThreeArrow _
  rw [← show (Prod.map g ⇑(TauCeti.finThreeArrow (β := unitInterval)).symm) ∘
        (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
        Prod.map id (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
        Prod.map (extractor n hn) (Prod.map (extractor n hn) (extractor n hn)) ∘
        ⇑(TauCeti.finThreeArrow (β := unitInterval)) = fun x : SourceSpace 3 ↦
          (g ((extractor n hn (x 0)).1, (extractor n hn (x 1)).1, (extractor n hn (x 2)).1),
           ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2, (extractor n hn (x 2)).2]) by
      funext x; simp only [Function.comp_apply, Prod.map_apply, id_eq, TauCeti.finThreeArrow_apply,
        TauCeti.finThreeArrow_symm_apply]]
  exact (hg.prod hfin3.symm).comp <| (measurePreserving_prodProdProdComm _ _ _ _).comp <|
    ((MeasurePreserving.id ((PMF.uniformFintype (Fin n)).toMeasure.prod
        (volume : Measure unitInterval))).prod (measurePreserving_prodProdProdComm _ _ _ _)).comp
      (((measurePreserving_extractor n hn).prod
        ((measurePreserving_extractor n hn).prod (measurePreserving_extractor n hn))).comp hfin3)

/-- Three-source decoupling for `sleeperDist1`. -/
theorem measurePreserving_extractPair1_3 (n : ℕ) (hn : 0 < n) :
    let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    MeasurePreserving (extractPair1_3 n hn) (sourceMeasure 3)
      (((PMF.uniformFintype (Fin n × Fin n)).toMeasure).prod (sourceMeasure 3)) :=
  measurePreserving_extractTriple_of n hn
    (fun q ↦ (addMod n q.1 q.2.1, addMod n q.1 q.2.2)) (measurePreserving_addMod_triple1 n hn)

/-- Three-source decoupling for `sleeperDist2`. -/
theorem measurePreserving_extractPair2_3 (n : ℕ) (hn : 0 < n) :
    let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    MeasurePreserving (extractPair2_3 n hn) (sourceMeasure 3)
      (((PMF.uniformFintype (Fin n × Fin n)).toMeasure).prod (sourceMeasure 3)) :=
  measurePreserving_extractTriple_of n hn
    (fun q ↦ (addMod n q.1 q.2.2, addMod n q.2.1 q.2.2)) (measurePreserving_addMod_triple2 n hn)

end DecouplingMaps

section StrategyEvaluation

/-- Deterministic strategy `f_det` constructed from `a₁ : Fin n → SourceSpace 2 → Fin 2` via
`extractPair2`. -/
def extractedSleeperStrategy (n : ℕ) (hn : 0 < n)
    (a₁ : Fin n → SourceSpace 2 → Fin 2) (x : SourceSpace 2) : Fin 2 :=
  a₁ (addMod n (extractor n hn (x 0)).1 (extractor n hn (x 1)).1)
    ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2]

/-- Definitional unfolding of `extractedSleeperStrategy`. -/
theorem extractedSleeperStrategy_def (n : ℕ) (hn : 0 < n) (a₁ : Fin n → SourceSpace 2 → Fin 2) :
    extractedSleeperStrategy n hn a₁ = fun x ↦
      a₁ (addMod n (extractor n hn (x 0)).1 (extractor n hn (x 1)).1)
        ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2] := by rfl

/-- Pointwise evaluation of `extractedSleeperStrategy`. -/
@[simp, grind =] theorem extractedSleeperStrategy_apply (n : ℕ) (hn : 0 < n)
    (a₁ : Fin n → SourceSpace 2 → Fin 2) (x : SourceSpace 2) :
    extractedSleeperStrategy n hn a₁ x =
      a₁ (addMod n (extractor n hn (x 0)).1 (extractor n hn (x 1)).1)
        ![(extractor n hn (x 0)).2, (extractor n hn (x 1)).2] := by rfl

/-- Fiber-measurability of `extractedSleeperStrategy`. -/
theorem isMeasurableFiber_extractedSleeperStrategy (n : ℕ) (hn : 0 < n)
    (a₁ : Fin n → SourceSpace 2 → Fin 2) (ha₁ : ∀ i : Fin n, IsMeasurableFiber (a₁ i)) :
    IsMeasurableFiber (extractedSleeperStrategy n hn a₁) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; rw [isMeasurableFiber_iff]; intro b
  rw [show {x : SourceSpace 2 | extractedSleeperStrategy n hn a₁ x = b} =
    extractPair2 n hn ⁻¹' (⋃ i : Fin n, {i} ×ˢ {y : SourceSpace 2 | a₁ i y = b}) by ext x; simp]
  exact (measurePreserving_extractPair2 n hn).measurable <| MeasurableSet.iUnion fun i ↦
    (measurableSet_singleton i).prod ((isMeasurableFiber_iff (a₁ i)).mp (ha₁ i) b)

private lemma prod_uniformFintype_iUnion_integral {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (f : ι → Ω → ℝ) (hf : ∀ i, f i = (A i).indicator (fun _ ↦ (1 : ℝ))) :
    (((PMF.uniformFintype ι).toMeasure.prod μ) (⋃ i : ι, ({i} : Set ι) ×ˢ A i)).toReal =
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ∫ y, f i y ∂μ := by
  classical
  rw [show (⋃ i : ι, ({i} : Set ι) ×ˢ A i) =
      ⋃ i ∈ (Finset.univ : Finset ι), ({i} : Set ι) ×ˢ A i by simp,
    measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨hi, _⟩ ⟨hj, _⟩ ↦
      hij (hi.symm.trans hj)) fun i _ ↦ (measurableSet_singleton i).prod (hA i)]
  simp_rw [Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, ← Finset.mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hf i, integral_indicator (hA i), integral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

/-- Exact evaluation of `sleeperMarginal` on an extracted deterministic strategy. -/
theorem sleeperMarginal_det_comp_extractor (n : ℕ) (hn : 0 < n)
    (a₁ : Fin n → SourceSpace 2 → Fin 2) (ha₁ : ∀ i : Fin n, IsMeasurableFiber (a₁ i))
    (b : Fin 2) :
    (sleeperMarginal (fun x ↦ PMF.pure (extractedSleeperStrategy n hn a₁ x))
        (isMeasurableFiber_extractedSleeperStrategy n hn a₁ ha₁).isMeasurableSleeperStrategy
        b).toReal =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        ∫ y : SourceSpace 2, (if a₁ i y = b then (1 : ℝ) else 0) ∂(sourceMeasure 2) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A : Fin n → Set (SourceSpace 2) := fun i ↦ {y : SourceSpace 2 | a₁ i y = b}
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ (isMeasurableFiber_iff (a₁ i)).mp (ha₁ i) b
  rw [sleeperMarginal_pure (isMeasurableFiber_extractedSleeperStrategy n hn a₁ ha₁),
    show {x : SourceSpace 2 | extractedSleeperStrategy n hn a₁ x = b} =
      extractPair2 n hn ⁻¹' (⋃ i : Fin n, ({i} : Set (Fin n)) ×ˢ A i) by ext x; simp [A],
    (measurePreserving_extractPair2 n hn).measure_preimage
      (MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hA i)).nullMeasurableSet,
    prod_uniformFintype_iUnion_integral (sourceMeasure 2) A hA
      (fun i y ↦ if a₁ i y = b then (1 : ℝ) else 0) fun i ↦ by
        ext y; by_cases h : a₁ i y = b <;> simp [A, h], Fintype.card_fin]

private lemma sleeperDist_det_comp_core (n : ℕ) (hn : 0 < n)
    (a₁ : Fin n → SourceSpace 2 → Fin 2) (ha₁ : ∀ i : Fin n, IsMeasurableFiber (a₁ i))
    (Φ : SourceSpace 3 → (Fin n × Fin n) × SourceSpace 3)
    (hΦ : let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
      MeasurePreserving Φ (sourceMeasure 3)
        (((PMF.uniformFintype (Fin n × Fin n)).toMeasure).prod (sourceMeasure 3)))
    (i₁ i₂ j₁ j₂ : Fin 3) (b₁ b₂ : Fin 2)
    (hmatch : ∀ x : SourceSpace 3,
      (extractedSleeperStrategy n hn a₁ ![x i₁, x i₂] = b₁ ∧
        extractedSleeperStrategy n hn a₁ ![x j₁, x j₂] = b₂) ↔
      (a₁ (Φ x).1.1 ![(Φ x).2 i₁, (Φ x).2 i₂] = b₁ ∧
        a₁ (Φ x).1.2 ![(Φ x).2 j₁, (Φ x).2 j₂] = b₂)) :
    (sourceMeasure 3 {x : SourceSpace 3 |
      extractedSleeperStrategy n hn a₁ ![x i₁, x i₂] = b₁ ∧
        extractedSleeperStrategy n hn a₁ ![x j₁, x j₂] = b₂}).toReal =
      (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n × Fin n,
        ∫ y : SourceSpace 3,
          (if a₁ u.1 ![y i₁, y i₂] = b₁ then (1 : ℝ) else 0) *
            (if a₁ u.2 ![y j₁, y j₂] = b₂ then (1 : ℝ) else 0) ∂(sourceMeasure 3) := by
  classical
  let _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩; dsimp only at hΦ
  have hπ : ∀ k m : Fin 3, Measurable (fun y : SourceSpace 3 ↦ ![y k, y m]) :=
    fun k m ↦ measurable_pi_iff.mpr fun t ↦ by fin_cases t <;> exact measurable_pi_apply _
  let A : (Fin n × Fin n) → Set (SourceSpace 3) :=
    fun u ↦ {y : SourceSpace 3 | a₁ u.1 ![y i₁, y i₂] = b₁ ∧ a₁ u.2 ![y j₁, y j₂] = b₂}
  have hA : ∀ u, MeasurableSet (A u) := fun u ↦
    (hπ i₁ i₂ ((isMeasurableFiber_iff (a₁ u.1)).mp (ha₁ u.1) b₁)).inter
      (hπ j₁ j₂ ((isMeasurableFiber_iff (a₁ u.2)).mp (ha₁ u.2) b₂))
  rw [show {x : SourceSpace 3 | extractedSleeperStrategy n hn a₁ ![x i₁, x i₂] = b₁ ∧
        extractedSleeperStrategy n hn a₁ ![x j₁, x j₂] = b₂} =
      Φ ⁻¹' (⋃ u : Fin n × Fin n, ({u} : Set (Fin n × Fin n)) ×ˢ A u) by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff, hmatch x, A]
    exact ⟨fun h ↦ ⟨(Φ x).1, rfl, h⟩, fun ⟨u, hu, h⟩ ↦ by rwa [hu]⟩,
    hΦ.measure_preimage
      (MeasurableSet.iUnion fun u ↦ (measurableSet_singleton u).prod (hA u)).nullMeasurableSet,
    prod_uniformFintype_iUnion_integral (sourceMeasure 3) A hA
      (fun u y ↦ (if a₁ u.1 ![y i₁, y i₂] = b₁ then (1 : ℝ) else 0) *
        (if a₁ u.2 ![y j₁, y j₂] = b₂ then (1 : ℝ) else 0))
      (fun u ↦ by ext y; by_cases h1 : a₁ u.1 ![y i₁, y i₂] = b₁ <;>
        by_cases h2 : a₁ u.2 ![y j₁, y j₂] = b₂ <;> simp [A, h1, h2]),
    Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow]

/-- Exact evaluation of `sleeperDist1` on an extracted deterministic strategy. -/
theorem sleeperDist1_det_comp_extractor (n : ℕ) (hn : 0 < n)
    (a₁ : Fin n → SourceSpace 2 → Fin 2) (ha₁ : ∀ i : Fin n, IsMeasurableFiber (a₁ i))
    (b₁ b₂ : Fin 2) :
    (sleeperDist1 (fun x ↦ PMF.pure (extractedSleeperStrategy n hn a₁ x))
        (isMeasurableFiber_extractedSleeperStrategy n hn a₁ ha₁).isMeasurableSleeperStrategy
        (b₁, b₂)).toReal =
      (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n × Fin n,
        ∫ y : SourceSpace 3,
          (if a₁ u.1 ![y 0, y 1] = b₁ then (1 : ℝ) else 0) *
            (if a₁ u.2 ![y 0, y 2] = b₂ then (1 : ℝ) else 0) ∂(sourceMeasure 3) := by
  rw [sleeperDist1_pure (isMeasurableFiber_extractedSleeperStrategy n hn a₁ ha₁)]
  exact sleeperDist_det_comp_core n hn a₁ ha₁ (extractPair1_3 n hn)
    (measurePreserving_extractPair1_3 n hn) 0 1 0 2 b₁ b₂ fun x ↦ by simp

/-- Exact evaluation of `sleeperDist2` on an extracted deterministic strategy. -/
theorem sleeperDist2_det_comp_extractor (n : ℕ) (hn : 0 < n)
    (a₁ : Fin n → SourceSpace 2 → Fin 2) (ha₁ : ∀ i : Fin n, IsMeasurableFiber (a₁ i))
    (b₁ b₂ : Fin 2) :
    (sleeperDist2 (fun x ↦ PMF.pure (extractedSleeperStrategy n hn a₁ x))
        (isMeasurableFiber_extractedSleeperStrategy n hn a₁ ha₁).isMeasurableSleeperStrategy
        (b₁, b₂)).toReal =
      (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n × Fin n,
        ∫ y : SourceSpace 3,
          (if a₁ u.1 ![y 0, y 2] = b₁ then (1 : ℝ) else 0) *
            (if a₁ u.2 ![y 1, y 2] = b₂ then (1 : ℝ) else 0) ∂(sourceMeasure 3) := by
  rw [sleeperDist2_pure (isMeasurableFiber_extractedSleeperStrategy n hn a₁ ha₁)]
  exact sleeperDist_det_comp_core n hn a₁ ha₁ (extractPair2_3 n hn)
    (measurePreserving_extractPair2_3 n hn) 0 2 1 2 b₁ b₂ fun x ↦ by simp

end StrategyEvaluation

end Papers.arxiv_2202_04103
