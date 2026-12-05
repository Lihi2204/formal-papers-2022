module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chungan Ji, Dasheng Wei, "On the number of
   certain Galois extensions of local fields", arXiv:2207.06575,
   https://arxiv.org/abs/2207.06575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.MassFormula.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.IntermediateField

import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Relrank
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.IntervalCases
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
import TauCeti.MeasureTheory.Group.LocalFieldScaling
import TauCeti.NumberTheory.LocalField.Different.Eisenstein
import TauCeti.NumberTheory.LocalField.Eisenstein.PowerBasis
import TauCeti.NumberTheory.LocalField.FiniteExtension.SquareClass
import TauCeti.NumberTheory.LocalField.MassFormula.Countable
import TauCeti.NumberTheory.LocalField.MassFormula.Eisenstein.Basic
import TauCeti.NumberTheory.LocalField.MassFormula.Eisenstein.Region
import TauCeti.NumberTheory.LocalField.MassFormula.Finite
import TauCeti.NumberTheory.LocalField.MassFormula.Integral
import TauCeti.NumberTheory.LocalField.MassFormula.Main
import TauCeti.NumberTheory.LocalField.MassFormula.RootCount
import TauCeti.NumberTheory.LocalField.MassFormula.Total
import TauCeti.NumberTheory.LocalField.MassFormula.Weight
import TauCeti.NumberTheory.LocalField.NatCastValuation
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuativeRel.Basic

/-!
# Mass-formula degree-3 and degree-4 subextension counts over local fields

This module computes the exact counts of subextensions of degree `3` and degree `4` inside a
separable closure of a local field `F`, using Serre's mass formula and box-partition root-count
integration over Eisenstein coefficient space.

## Main declarations

* `Papers.«arxiv-2207.06575».isTamelyRamified_of_finrank_eq_three` and
  `Papers.«arxiv-2207.06575».ncard_setOf_finrank_eq_three_of_not_dvd`: when the residue
  characteristic of `F` does not divide `3`, every degree-`3` subextension of `SeparableClosure F`
  is tamely ramified, and there are `4` such subextensions (`1` unramified and `3` totally
  ramified).
* `Papers.«arxiv-2207.06575».ncard_totallyRamifiedOfDegree_three` and
  `Papers.«arxiv-2207.06575».ncard_setOf_finrank_eq_three_of_padicThree`: for a finite extension
  `F / ℚ_[3]` with absolute ramification index `e` and residue cardinality `q`, there are
  `9 * q ^ e - 6` totally ramified cubic subextensions and `9 * q ^ e - 5` cubic subextensions
  in total.
* `Papers.«arxiv-2207.06575».ncard_totallyRamifiedOfDegree_four`,
  `Papers.«arxiv-2207.06575».ncard_setOf_finrank_eq_four_inertiaDegree_eq_two`, and
  `Papers.«arxiv-2207.06575».ncard_setOf_finrank_eq_four_of_padicTwo`: for a finite extension
  `F / ℚ_[2]` with absolute ramification index `e` and residue cardinality `q`, there are
  `16 * q ^ (3 * e) - 8 * q ^ (2 * e) - 4` totally ramified quartic subextensions,
  `4 * q ^ (2 * e) - 2` quartic subextensions of inertia degree `2`, and
  `16 * q ^ (3 * e) - 4 * q ^ (2 * e) - 5` quartic subextensions in total.

## Source correspondence

Formalizes the subextension-counting arguments from Section 3 (tame degree `3` and `p = 3` mass
formula) and Section 4 (`p = 2` degree `4` mass formula and `f = 2` square-class count) of
C. Ji and D. Wei, *On the number of certain Galois extensions of local fields*
(`arXiv:2207.06575v1`).
-/

public section
noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField Polynomial MeasureTheory TauCeti
open TauCeti.Polynomial (monicOfCoeff map_monicOfCoeff monic_monicOfCoeff natDegree_monicOfCoeff
  coeff_monicOfCoeff coeff_monicOfCoeff_self)
open scoped IntermediateField ENNReal Pointwise

namespace Papers.arxiv_2207_06575

/-! ### General finiteness and prime-degree dichotomy helpers -/

section Helpers

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- When `(n : F) ≠ 0`, the set `totallyRamifiedOfDegree F n` is finite. -/
theorem finite_totallyRamifiedOfDegree_of_ne_zero {n : ℕ} (hnF : (n : F) ≠ 0) :
    (totallyRamifiedOfDegree F n).Finite := by
  refine (tsum_one_div_natCard_residueField_pow_wildExponent_ne_top_iff_finite hnF).1 ?_
  rw [tsum_one_div_natCard_residueField_pow_wildExponent]
  exact ENNReal.natCast_ne_top n

/-- For a finite extension `F / ℚ_[p]` with `p ≠ 3`, the residue characteristic of `F` does not
divide `3`. -/
theorem not_dvd_three_of_finitePadicExtension {p : ℕ} [Fact p.Prime] [FinitePadicExtension F p]
    (hp : p ≠ 3) : ¬ ringChar 𝓀[F] ∣ 3 := by
  have hcp : CharP 𝓀[F] p := charP_residueField F p
  rw [ringChar.eq 𝓀[F] p]
  exact fun hdvd ↦ hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 hdvd)

private theorem inertiaDegree_dichotomy {n : ℕ} (hn : 0 < n)
    {L : IntermediateField F (SeparableClosure F)} (hL : Module.finrank F L = n) :
    L.inertiaDegree ∣ n ∧
      (L.inertiaDegree = 1 → L ∈ totallyRamifiedOfDegree F n) ∧
      (L.inertiaDegree = n → L = unramifiedExtension F (SeparableClosure F) n) := by
  have : Module.Finite F L := Module.finite_of_finrank_pos (hL ▸ hn)
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) L
  let _ := finiteIntermediateFieldTopology F (SeparableClosure F) L
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) L
  have := finiteIntermediateField_valuativeExtension F (SeparableClosure F) L
  have hef := ramificationIndex_mul_inertiaDegree F L
  rw [hL] at hef
  refine ⟨?_, fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [IntermediateField.inertiaDegree_eq]; exact Dvd.intro_left _ hef
  · rw [IntermediateField.inertiaDegree_eq] at hf
    exact mem_totallyRamifiedOfDegree_iff.2 ⟨hL, (L.isTotallyRamified_iff).2
      ((isTotallyRamified_iff_inertiaDegree_eq_one F L).2 hf)⟩
  · rw [IntermediateField.inertiaDegree_eq] at hf
    have : IsUnramified F L :=
      (isUnramified_iff_inertiaDegree_eq_finrank F L).2 (hf.trans hL.symm)
    simpa only [hL] using L.eq_unramifiedExtension_finrank

/-- A degree-`3` subextension of `SeparableClosure F` is either totally ramified of degree `3` or
the canonical unramified extension of degree `3`. -/
theorem mem_totallyRamifiedOfDegree_or_eq_unramifiedExtension_of_finrank_eq_three
    {L : IntermediateField F (SeparableClosure F)} (hL : Module.finrank F L = 3) :
    L ∈ totallyRamifiedOfDegree F 3 ∨ L = unramifiedExtension F (SeparableClosure F) 3 := by
  obtain ⟨hdvd, h1, h3⟩ := inertiaDegree_dichotomy (by decide) hL
  rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with hf1 | hf3
  · exact Or.inl (h1 hf1)
  · exact Or.inr (h3 hf3)

/-- Every degree-`3` subextension of `SeparableClosure F` is tamely ramified (for any compatible
local-field structure) when the residue characteristic does not divide `3`. -/
theorem isTamelyRamified_of_finrank_eq_three' (h3 : ¬ ringChar 𝓀[F] ∣ 3)
    {L : IntermediateField F (SeparableClosure F)} (hL : Module.finrank F L = 3)
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension F L] :
    IsTamelyRamified F L := by
  rw [isTamelyRamified_iff]
  have hef := ramificationIndex_mul_inertiaDegree F L
  rw [hL] at hef
  exact fun h ↦ h3 (h.trans (Dvd.intro (inertiaDegree F L) hef))

/-- Every degree-`3` subextension of `SeparableClosure F` is tamely ramified for its canonical
local-field structure when the residue characteristic does not divide `3`. -/
theorem isTamelyRamified_of_finrank_eq_three (h3 : ¬ ringChar 𝓀[F] ∣ 3)
    (L : IntermediateField F (SeparableClosure F)) (hL : Module.finrank F L = 3) :
    have : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
    let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) L
    let _ := finiteIntermediateFieldTopology F (SeparableClosure F) L
    have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) L
    IsTamelyRamified F L := by
  have : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) L
  let _ := finiteIntermediateFieldTopology F (SeparableClosure F) L
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) L
  have := finiteIntermediateField_valuativeExtension F (SeparableClosure F) L
  exact isTamelyRamified_of_finrank_eq_three' h3 hL

/-- The unramified cubic extension is not in `totallyRamifiedOfDegree F 3`. -/
theorem unramifiedExtension_three_notMem_totallyRamifiedOfDegree :
    unramifiedExtension F (SeparableClosure F) 3 ∉ totallyRamifiedOfDegree F 3 := by
  intro hmem
  have h1 := eq_one_of_mem_totallyRamifiedOfDegree_of_le_maximalUnramifiedExtension hmem
    (unramifiedExtension_le_maximalUnramifiedExtension F (SeparableClosure F) 3)
  omega

/-- The set of degree-`3` subextensions of `SeparableClosure F` is `totallyRamifiedOfDegree F 3`
together with `unramifiedExtension F (SeparableClosure F) 3`. -/
theorem setOf_finrank_eq_three_eq :
    {L : IntermediateField F (SeparableClosure F) | Module.finrank F L = 3} =
      insert (unramifiedExtension F (SeparableClosure F) 3) (totallyRamifiedOfDegree F 3) := by
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  refine ⟨fun hL ↦
    (mem_totallyRamifiedOfDegree_or_eq_unramifiedExtension_of_finrank_eq_three hL).symm, ?_⟩
  rintro (rfl | hL)
  · exact finrank_unramifiedExtension (by decide)
  · exact (mem_totallyRamifiedOfDegree_iff.1 hL).1

/-- When the residue characteristic of `F` does not divide `3`, the set of degree-`3`
subextensions of `SeparableClosure F` is finite. -/
theorem finite_setOf_finrank_eq_three_of_not_dvd (h3 : ¬ ringChar 𝓀[F] ∣ 3) :
    {L : IntermediateField F (SeparableClosure F) | Module.finrank F L = 3}.Finite := by
  rw [setOf_finrank_eq_three_eq]
  refine Set.Finite.insert _ ?_
  have henc := encard_totallyRamifiedOfDegree_of_not_dvd (K := F) h3
  exact Set.encard_ne_top_iff.1 (by rw [henc]; exact ENat.natCast_ne_top 3)

/-- When the residue characteristic of `F` does not divide `3`, there are `4` degree-`3`
subextensions of `SeparableClosure F`: one unramified and three totally ramified. -/
theorem ncard_setOf_finrank_eq_three_of_not_dvd (h3 : ¬ ringChar 𝓀[F] ∣ 3) :
    {L : IntermediateField F (SeparableClosure F) | Module.finrank F L = 3}.ncard = 4 := by
  have henc := encard_totallyRamifiedOfDegree_of_not_dvd (K := F) h3
  have hfin_tr : (totallyRamifiedOfDegree F 3).Finite :=
    Set.encard_ne_top_iff.1 (by rw [henc]; exact ENat.natCast_ne_top 3)
  have hncard_tr : (totallyRamifiedOfDegree F 3).ncard = 3 := by
    rw [← hfin_tr.cast_ncard_eq] at henc
    exact_mod_cast henc
  rw [setOf_finrank_eq_three_eq,
    Set.ncard_insert_of_notMem unramifiedExtension_three_notMem_totallyRamifiedOfDegree hfin_tr,
    hncard_tr]

/-- For a finite extension `F / ℚ_[p]` with `p ≠ 3`, there are `4` degree-`3` subextensions of
`SeparableClosure F`. -/
theorem ncard_setOf_finrank_eq_three_of_finitePadicExtension_ne {p : ℕ} [Fact p.Prime]
    [FinitePadicExtension F p] (hp : p ≠ 3) :
    {L : IntermediateField F (SeparableClosure F) | Module.finrank F L = 3}.ncard = 4 :=
  ncard_setOf_finrank_eq_three_of_not_dvd (not_dvd_three_of_finitePadicExtension hp)

private theorem inertiaDegree_unramifiedExtension (f : ℕ) (hf : 0 < f) :
    (unramifiedExtension F (SeparableClosure F) f).inertiaDegree = f := by
  let E := unramifiedExtension F (SeparableClosure F) f
  have : Module.Finite F E :=
    finiteDimensional_unramifiedExtension (K := F) (Ω := SeparableClosure F) f
  rw [IntermediateField.inertiaDegree_eq]
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) E
  let _ := finiteIntermediateFieldTopology F (SeparableClosure F) E
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) E
  have := finiteIntermediateField_valuativeExtension F (SeparableClosure F) E
  have : IsUnramified F E := isUnramified_unramifiedExtension
  rw [IsUnramified.inertiaDegree_eq_finrank]
  exact finrank_unramifiedExtension hf.ne'

end Helpers

/-! ### Shared box-partition and mass-formula root-count engine -/

section BoxEngine

private theorem enat_coe_min (a b : ℕ) : min (a : ℕ∞) (b : ℕ∞) = ((min a b : ℕ) : ℕ∞) := by
  simp only [min_def, Nat.cast_le]
  split_ifs <;> rfl

private noncomputable def coeffAddVal (F : Type*) [Field F] [ValuativeRel F]
    [IsDiscreteValuationRing 𝒪[F]] (x : F) : ℕ∞ := by
  classical
  exact if hx : x ∈ 𝒪[F] then IsDiscreteValuationRing.addVal 𝒪[F] ⟨x, hx⟩ else 0

private theorem coeffAddVal_of_mem {F : Type*} [Field F] [ValuativeRel F]
    [IsDiscreteValuationRing 𝒪[F]] {x : F} (hx : x ∈ 𝒪[F]) :
    coeffAddVal F x = IsDiscreteValuationRing.addVal 𝒪[F] ⟨x, hx⟩ := by
  classical
  exact dite_eq_left hx

private def boxSet (F : Type*) [Field F] [ValuativeRel F] {n : ℕ} (g : Fin n → ℕ) :
    Set (Fin n → F) :=
  Set.univ.pi fun i ↦ ((↑) : 𝒪[F] → F) '' ↑(𝓂[F] ^ g i)

private theorem mem_boxSet_iff {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} {g : Fin n → ℕ}
    {a : Fin n → F} :
    a ∈ boxSet F g ↔ ∀ i, a i ∈ ((↑) : 𝒪[F] → F) '' ↑(𝓂[F] ^ g i) := by
  simp [boxSet]

private theorem one_le_coeffAddVal_of_mem_eisensteinSet {F : Type*} [Field F] [ValuativeRel F]
    [IsDiscreteValuationRing 𝒪[F]] {n : ℕ} {a : Fin n → F} (ha : a ∈ eisensteinSet F n)
    (i : Fin n) :
    (1 : ℕ∞) ≤ coeffAddVal F (a i) := by
  have hi : a i ∈ 𝒪[F] := mem_integerBox.1 (eisensteinSet_subset_integerBox n ha) i
  rw [coeffAddVal_of_mem hi, ← Nat.cast_one,
    ← TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, pow_one]
  exact (valuation F).mem_maximalIdeal_iff.2 ((mem_eisensteinSet.1 ha).1 i)

private theorem mem_eisensteinSet_inter_boxSet_iff {F : Type*} [Field F] [ValuativeRel F]
    [IsDiscreteValuationRing 𝒪[F]] {n : ℕ} {g : Fin n → ℕ} {a : Fin n → F} :
    a ∈ eisensteinSet F n ∩ boxSet F g ↔
      a ∈ eisensteinSet F n ∧ ∀ i, (g i : ℕ∞) ≤ coeffAddVal F (a i) := by
  refine ⟨fun ⟨ha, hbox⟩ ↦ ⟨ha, fun i ↦ ?_⟩, fun ⟨ha, hle⟩ ↦ ⟨ha, mem_boxSet_iff.2 fun i ↦ ?_⟩⟩
  · have hi : a i ∈ 𝒪[F] := mem_integerBox.1 (eisensteinSet_subset_integerBox n ha) i
    obtain ⟨c, hc, hca⟩ := (mem_boxSet_iff.1 hbox) i
    rw [show c = ⟨a i, hi⟩ from Subtype.ext hca] at hc
    rw [coeffAddVal_of_mem hi]
    exact TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.1 hc
  · have hi : a i ∈ 𝒪[F] := mem_integerBox.1 (eisensteinSet_subset_integerBox n ha) i
    have hle' := hle i
    rw [coeffAddVal_of_mem hi] at hle'
    exact ⟨⟨a i, hi⟩,
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.2 hle', rfl⟩

private theorem sum_update_of_eq_one {n : ℕ} (hn : 0 < n) (g : Fin n → ℕ)
    (hg0 : g ⟨0, hn⟩ = 1) :
    ∑ i, Function.update g ⟨0, hn⟩ 2 i = (∑ i, g i) + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ _),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ ⟨0, hn⟩), hg0]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

private theorem eisensteinSet_inter_boxSet_eq_sdiff {F : Type*} [Field F] [ValuativeRel F]
    [IsDiscreteValuationRing 𝒪[F]] {n : ℕ} (hn : 0 < n) (g : Fin n → ℕ)
    (hg1 : ∀ i, 1 ≤ g i) :
    eisensteinSet F n ∩ boxSet F g = boxSet F g \ boxSet F (Function.update g ⟨0, hn⟩ 2) := by
  have h1 : boxSet F (fun _ : Fin n ↦ 1) =
      Set.univ.pi fun _ : Fin n ↦ ((↑) : 𝒪[F] → F) '' ↑𝓂[F] := by simp [boxSet]
  rw [eisensteinSet_eq_sdiff hn, ← h1]
  have hsub : boxSet F g ⊆ boxSet F (fun _ ↦ 1) := univ_pi_image_maximalIdeal_pow_subset hg1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨_, hnot⟩, hag⟩
    refine ⟨hag, fun hupd ↦ hnot (Set.mem_univ_pi.2 fun i ↦ ?_)⟩
    rcases eq_or_ne i ⟨0, hn⟩ with rfl | hi
    · simpa [Function.update_self] using (mem_boxSet_iff.1 hupd) ⟨0, hn⟩
    · rw [Function.update_of_ne hi]; exact (mem_boxSet_iff.1 (hsub hag)) i
  · rintro ⟨hag, hnot⟩
    refine ⟨⟨hsub hag, fun hupd ↦ hnot (mem_boxSet_iff.2 fun i ↦ ?_)⟩, hag⟩
    rcases eq_or_ne i ⟨0, hn⟩ with rfl | hi
    · simpa [Function.update_self] using (Set.mem_univ_pi.1 hupd) ⟨0, hn⟩
    · rw [Function.update_of_ne hi]; exact (mem_boxSet_iff.1 hag) i

private theorem measurableSet_eisensteinSet_inter_boxSet {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    [MeasurableSpace (Fin n → F)] [OpensMeasurableSpace (Fin n → F)] (g : Fin n → ℕ) :
    MeasurableSet (eisensteinSet F n ∩ boxSet F g) :=
  measurableSet_eisensteinSet.inter (measurableSet_univ_pi_image_maximalIdeal_pow g)

private theorem measure_eisensteinSet_inter_boxSet {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] (μ : Measure (Fin n → F))
    [μ.IsAddLeftInvariant] (hμ : μ (integerBox F (Fin n)) = 1) (g : Fin n → ℕ)
    (hg0 : g ⟨0, hn⟩ = 1) (hg1 : ∀ i, 1 ≤ g i) :
    μ (eisensteinSet F n ∩ boxSet F g) =
      1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (∑ i, g i) * (1 - 1 / (Nat.card 𝓀[F] : ℝ≥0∞)) := by
  let g' := Function.update g ⟨0, hn⟩ 2
  have hle : g ≤ g' := le_update_iff.2 ⟨by omega, fun _ _ ↦ le_rfl⟩
  have h1 : μ (boxSet F g) = 1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (∑ i, g i) := by
    simpa [boxSet, hμ] using Measure.measure_univ_pi_image_maximalIdeal_pow μ g
  have h2 : μ (boxSet F g') = 1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (∑ i, g' i) := by
    simpa [boxSet, hμ] using Measure.measure_univ_pi_image_maximalIdeal_pow μ g'
  rw [sum_update_of_eq_one hn g hg0] at h2
  have hq : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [eisensteinSet_inter_boxSet_eq_sdiff hn g hg1]
  dsimp only [boxSet] at h1 h2 ⊢
  rw [measure_sdiff (univ_pi_image_maximalIdeal_pow_subset hle)
    (measurableSet_univ_pi_image_maximalIdeal_pow g').nullMeasurableSet
    (h2 ▸ ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero _ hq)), h1, h2]
  simp only [one_div]
  rw [ENNReal.mul_sub fun _ _ ↦ ENNReal.inv_ne_top.2 (pow_ne_zero _ hq), mul_one, pow_succ,
    ENNReal.mul_inv (.inl (pow_ne_zero _ hq)) (.inr hq)]

private theorem one_div_pow_sub_one_div_pow_succ {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (s : ℕ) :
    1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ s - 1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (s + 1) =
      ((Nat.card 𝓀[F] - 1 : ℕ) : ℝ≥0∞) * (1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (s + 1)) := by
  set q : ℕ := Nat.card 𝓀[F]
  have hq1 : 1 ≤ q := Nat.card_pos
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hqt : (q : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top q
  have hsplit : (q : ℝ≥0∞) = ((q - 1 : ℕ) : ℝ≥0∞) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hq1).symm
  have hleft : 1 / (q : ℝ≥0∞) ^ s =
      ((q - 1 : ℕ) : ℝ≥0∞) * (1 / (q : ℝ≥0∞) ^ (s + 1)) + 1 / (q : ℝ≥0∞) ^ (s + 1) := by
    calc
      1 / (q : ℝ≥0∞) ^ s = (q : ℝ≥0∞) / (q : ℝ≥0∞) ^ (s + 1) := by
        rw [pow_succ', one_div, div_eq_mul_inv,
          ENNReal.mul_inv (.inl hq0) (.inr (pow_ne_zero _ hq0)),
          ← mul_assoc, ENNReal.mul_inv_cancel hq0 hqt, one_mul]
      _ = (((q - 1 : ℕ) : ℝ≥0∞) + 1) * (1 / (q : ℝ≥0∞) ^ (s + 1)) := by
        rw [hsplit, div_eq_mul_inv, one_div]
      _ = ((q - 1 : ℕ) : ℝ≥0∞) * (1 / (q : ℝ≥0∞) ^ (s + 1)) + 1 / (q : ℝ≥0∞) ^ (s + 1) := by
        rw [add_mul, one_mul]
  rw [hleft, ENNReal.add_sub_cancel_right
    (ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero _ hq0))]

private theorem measure_eisensteinSet_inter_boxSet_sdiff {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)] (μ : Measure (Fin n → F))
    [μ.IsAddLeftInvariant] (hμ : μ (integerBox F (Fin n)) = 1) (g h : Fin n → ℕ)
    (hgh : g ≤ h) (hg0 : g ⟨0, hn⟩ = 1) (hh0 : h ⟨0, hn⟩ = 1) (hg1 : ∀ i, 1 ≤ g i)
    (hsum : ∑ i, h i = (∑ i, g i) + 1) :
    μ ((eisensteinSet F n ∩ boxSet F g) \ (eisensteinSet F n ∩ boxSet F h)) =
      ((Nat.card 𝓀[F] - 1 : ℕ) : ℝ≥0∞) * (1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (∑ i, h i)) *
        (1 - 1 / (Nat.card 𝓀[F] : ℝ≥0∞)) := by
  have hm1 := measure_eisensteinSet_inter_boxSet hn μ hμ g hg0 hg1
  have hm2 := measure_eisensteinSet_inter_boxSet hn μ hμ h hh0 (fun i ↦ (hg1 i).trans (hgh i))
  have hlt : μ (eisensteinSet F n ∩ boxSet F h) ≠ ∞ := by
    rw [hm2]
    exact ENNReal.mul_ne_top
      (ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')))
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have hsub : eisensteinSet F n ∩ boxSet F h ⊆ eisensteinSet F n ∩ boxSet F g := by
    dsimp only [boxSet]
    exact Set.inter_subset_inter_right _ (univ_pi_image_maximalIdeal_pow_subset hgh)
  rw [measure_sdiff hsub (measurableSet_eisensteinSet_inter_boxSet h).nullMeasurableSet hlt,
    hm1, hm2, hsum,
    ← ENNReal.sub_mul (fun _ _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
    one_div_pow_sub_one_div_pow_succ]

private theorem one_div_pow_eq_pow_mul_one_div_pow {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {s a m : ℕ} (h : s + a = m) :
    1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ s =
      ((Nat.card 𝓀[F] ^ a : ℕ) : ℝ≥0∞) * (1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ m) := by
  have hq0 : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hqt : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [← h, pow_add, one_div, one_div,
    ENNReal.mul_inv (.inl (pow_ne_zero _ hq0)) (.inl (ENNReal.pow_ne_top hqt)),
    mul_comm ((Nat.card 𝓀[F] : ℝ≥0∞) ^ s)⁻¹, ← mul_assoc, Nat.cast_pow,
    ENNReal.mul_inv_cancel (pow_ne_zero _ hq0) (ENNReal.pow_ne_top hqt), one_mul]

private theorem one_div_natCard_pow_mul_one_sub_ne_zero {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (m : ℕ) :
    1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ m * (1 - 1 / (Nat.card 𝓀[F] : ℝ≥0∞)) ≠ 0 := by
  have hq : (1 : ℝ≥0∞) < Nat.card 𝓀[F] := by exact_mod_cast Finite.one_lt_card
  refine mul_ne_zero (ENNReal.div_pos one_ne_zero
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))).ne' (tsub_pos_of_lt ?_).ne'
  rwa [one_div, ENNReal.inv_lt_one]

private theorem one_div_natCard_pow_mul_one_sub_ne_top {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (m : ℕ) :
    1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ m * (1 - 1 / (Nat.card 𝓀[F] : ℝ≥0∞)) ≠ ∞ := by
  have hq : (1 : ℝ≥0∞) ≤ Nat.card 𝓀[F] := by exact_mod_cast Nat.card_pos
  exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [one_div]; exact ENNReal.inv_le_one.2 (one_le_pow₀ hq)))
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)

private theorem card_filter_wildExponent_eq_of_partition {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 0 < n)
    (hnF : (n : F) ≠ 0) [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
    (μ : Measure (Fin n → F)) [μ.IsAddHaarMeasure] (hμ : μ (integerBox F (Fin n)) = 1)
    (discBox : (Fin n → F) → ℕ∞)
    (hLdisc : ∀ L ∈ totallyRamifiedOfDegree F n, ∀ a ∈ eisensteinSet F n,
      L.rootCount a ≠ 0 → discBox a = L.discriminantExponent)
    (E : Set (Fin n → F)) (k c : ℕ)
    (hEsub : E ⊆ eisensteinSet F n) (hEmeas : MeasurableSet E)
    (hEiff : ∀ a ∈ eisensteinSet F n, a ∈ E ↔ discBox a = (k + (n - 1) : ℕ))
    (hEmeasVal : μ E =
      (c : ℝ≥0∞) * (1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (k + n) *
        (1 - 1 / (Nat.card 𝓀[F] : ℝ≥0∞)))) :
    ((finite_totallyRamifiedOfDegree_of_ne_zero hnF).toFinset.filter
      (fun L ↦ L.wildExponent = k)).card = n * c := by
  classical
  have hfin := finite_totallyRamifiedOfDegree_of_ne_zero hnF
  set T := hfin.toFinset
  have hAE : ∀ᵐ a ∂μ.restrict E,
      ∑' L : totallyRamifiedOfDegree F n, (L.1.rootCount a : ℝ≥0∞) = n :=
    ae_mono (Measure.restrict_mono hEsub le_rfl) (ae_tsum_rootCount_eq μ)
  have hcount : Countable (totallyRamifiedOfDegree F n) :=
    (countable_totallyRamifiedOfDegree hn (K := F)).to_subtype
  have hmeas_L (L : totallyRamifiedOfDegree F n) :
      AEMeasurable (fun a ↦ (L.1.rootCount a : ℝ≥0∞)) (μ.restrict E) :=
    (aemeasurable_rootCount_restrict_eisensteinSet μ L.2).mono_measure
      (Measure.restrict_mono hEsub le_rfl)
  have htotal :
      ∑' L : totallyRamifiedOfDegree F n, ∫⁻ a in E, (L.1.rootCount a : ℝ≥0∞) ∂μ =
        (n : ℝ≥0∞) * μ E := by
    rw [← lintegral_tsum hmeas_L, lintegral_congr_ae hAE]; simp
  have hL_eval (L : IntermediateField F (SeparableClosure F))
      (hL : L ∈ totallyRamifiedOfDegree F n) :
      ∫⁻ a in E, (L.rootCount a : ℝ≥0∞) ∂μ =
        if L.wildExponent = k then
          1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (k + n) * (1 - 1 / (Nat.card 𝓀[F] : ℝ≥0∞))
        else 0 := by
    have hdk : L.discriminantExponent = L.wildExponent + (n - 1) := by
      have h := IntermediateField.wildExponent_add_eq_discriminantExponent_add_one hL; omega
    split_ifs with hLk
    · have hind :
          E.indicator (fun a ↦ (L.rootCount a : ℝ≥0∞)) =
            (eisensteinSet F n).indicator (fun a ↦ (L.rootCount a : ℝ≥0∞)) := by
        ext a
        by_cases haE : a ∈ E
        · simp [haE, hEsub haE]
        · by_cases ha : a ∈ eisensteinSet F n
          · have h0 : L.rootCount a = 0 := by
              by_contra hrc
              have hw := hLdisc L hL a ha hrc
              rw [hdk, hLk] at hw
              exact haE ((hEiff a ha).2 hw)
            simp [haE, ha, h0]
          · simp [haE, ha]
      rw [← lintegral_indicator hEmeas, hind, lintegral_indicator measurableSet_eisensteinSet,
        L.lintegral_rootCount hL μ hμ, hdk, hLk, show k + (n - 1) + 1 = k + n by omega]
    · have hzero : Set.EqOn (fun a ↦ (L.rootCount a : ℝ≥0∞)) 0 E := by
        intro a haE; by_contra hrc
        have hw1 := (hEiff a (hEsub haE)).1 haE
        have hw2 := hLdisc L hL a (hEsub haE) (by simpa using hrc)
        rw [hw1, Nat.cast_inj, hdk] at hw2; exact hLk (by omega)
      rw [setLIntegral_congr_fun hEmeas hzero]; simp
  have hlhs :
      ∑' L : totallyRamifiedOfDegree F n, ∫⁻ a in E, (L.1.rootCount a : ℝ≥0∞) ∂μ =
        ((T.filter (fun L ↦ L.wildExponent = k)).card : ℝ≥0∞) *
          (1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (k + n) * (1 - 1 / (Nat.card 𝓀[F] : ℝ≥0∞))) := by
    let g : IntermediateField F (SeparableClosure F) → ℝ≥0∞ :=
      fun L ↦ ∫⁻ a in E, (L.rootCount a : ℝ≥0∞) ∂μ
    have hcoe : totallyRamifiedOfDegree F n = (T : Set _) := hfin.coe_toFinset.symm
    change ∑' L : totallyRamifiedOfDegree F n, g L.1 = _
    rw [tsum_subtype (totallyRamifiedOfDegree F n) g, hcoe, ← tsum_subtype (T : Set _) g,
      Finset.tsum_subtype' T g,
      Finset.sum_congr rfl fun L hL ↦ hL_eval L ((Set.Finite.mem_toFinset hfin).1 hL)]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    dsimp only [T]
  have hcast :
      ((n * c : ℕ) : ℝ≥0∞) * (1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (k + n) *
          (1 - 1 / (Nat.card 𝓀[F] : ℝ≥0∞))) =
        ((T.filter (fun L ↦ L.wildExponent = k)).card : ℝ≥0∞) *
          (1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (k + n) * (1 - 1 / (Nat.card 𝓀[F] : ℝ≥0∞))) := by
    rw [Nat.cast_mul, mul_assoc, ← hEmeasVal, ← htotal, hlhs]
  have hmul := (ENNReal.mul_left_inj (one_div_natCard_pow_mul_one_sub_ne_zero (F := F) (k + n))
    (one_div_natCard_pow_mul_one_sub_ne_top (F := F) (k + n))).1 hcast
  dsimp only [T] at hmul
  exact (Nat.cast_inj (R := ℝ≥0∞)).1 hmul.symm

private theorem card_filter_wildExponent_eq_sdiff {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 0 < n)
    (hnF : (n : F) ≠ 0) [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
    (μ : Measure (Fin n → F)) [μ.IsAddHaarMeasure] (hμ : μ (integerBox F (Fin n)) = 1)
    (discBox : (Fin n → F) → ℕ∞)
    (hLdisc : ∀ L ∈ totallyRamifiedOfDegree F n, ∀ a ∈ eisensteinSet F n,
      L.rootCount a ≠ 0 → discBox a = L.discriminantExponent)
    (g h : Fin n → ℕ) (k a : ℕ)
    (hgh : g ≤ h) (hg0 : g ⟨0, hn⟩ = 1) (hh0 : h ⟨0, hn⟩ = 1) (hg1 : ∀ i, 1 ≤ g i)
    (hsum : ∑ i, h i = (∑ i, g i) + 1) (ha_exp : (∑ i, h i) + a = k + n)
    (hiff : ∀ x ∈ eisensteinSet F n,
      x ∈ (eisensteinSet F n ∩ boxSet F g) \ (eisensteinSet F n ∩ boxSet F h) ↔
        discBox x = (k + (n - 1) : ℕ)) :
    ((finite_totallyRamifiedOfDegree_of_ne_zero hnF).toFinset.filter
      (fun L ↦ L.wildExponent = k)).card = n * ((Nat.card 𝓀[F] - 1) * Nat.card 𝓀[F] ^ a) := by
  have hm := measure_eisensteinSet_inter_boxSet_sdiff hn μ hμ g h hgh hg0 hh0 hg1 hsum
  rw [one_div_pow_eq_pow_mul_one_div_pow (F := F) ha_exp] at hm
  have hm' :
      μ ((eisensteinSet F n ∩ boxSet F g) \ (eisensteinSet F n ∩ boxSet F h)) =
        (((Nat.card 𝓀[F] - 1) * Nat.card 𝓀[F] ^ a : ℕ) : ℝ≥0∞) *
          (1 / (Nat.card 𝓀[F] : ℝ≥0∞) ^ (k + n) * (1 - 1 / (Nat.card 𝓀[F] : ℝ≥0∞))) := by
    rw [hm, Nat.cast_mul]; ring
  exact card_filter_wildExponent_eq_of_partition hn hnF μ hμ discBox hLdisc
    ((eisensteinSet F n ∩ boxSet F g) \ (eisensteinSet F n ∩ boxSet F h))
    k ((Nat.card 𝓀[F] - 1) * Nat.card 𝓀[F] ^ a)
    (Set.sdiff_subset.trans Set.inter_subset_left)
    ((measurableSet_eisensteinSet_inter_boxSet g).diff
      (measurableSet_eisensteinSet_inter_boxSet h))
    hiff hm'

private theorem discriminantExponent_eq_iInf_of_rootCount_ne_zero {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    {L : IntermediateField F (SeparableClosure F)} (hL : L ∈ totallyRamifiedOfDegree F n)
    {a : Fin n → F} (ha : a ∈ eisensteinSet F n) (hrc : L.rootCount a ≠ 0) :
    (L.discriminantExponent : ℕ∞) =
      ⨅ i : Fin n, n • IsDiscreteValuationRing.addVal 𝒪[F]
        ((monicOfCoeff (fun j : Fin n ↦
          (⟨a j, mem_integerBox.1 (eisensteinSet_subset_integerBox n ha) j⟩ : 𝒪[F]))).coeff
            ((i : ℕ) + 1) * ((i : ℕ) + 1 : 𝒪[F])) + (i : ℕ) := by
  let b : Fin n → 𝒪[F] := fun j ↦
    ⟨a j, mem_integerBox.1 (eisensteinSet_subset_integerBox n ha) j⟩
  let f : 𝒪[F][X] := monicOfCoeff b
  have hfmap : f.map (algebraMap 𝒪[F] F) = monicOfCoeff a := by rw [map_monicOfCoeff]; rfl
  obtain ⟨g, hgmap, hge⟩ := mem_eisensteinSet_iff_exists_isEisensteinAt.1 ha
  have hfe : f.IsEisensteinAt 𝓂[F] :=
    (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective 𝒪[F] F)
      (hgmap.trans hfmap.symm)) ▸ hge
  have hdeg : f.natDegree = n := natDegree_monicOfCoeff b
  have hpos : 0 < ((monicOfCoeff a).aroots L).card := Nat.pos_of_ne_zero (by
    simpa [IntermediateField.rootCount_def] using hrc)
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
  let x : SeparableClosure F := L.val z
  have hx : aeval x (f.map (algebraMap 𝒪[F] F)) = 0 := by
    rw [hfmap]
    change aeval (L.val z) (monicOfCoeff a) = 0
    rw [aeval_algHom_apply, (mem_aroots.1 hz).2, map_zero]
  have hFx_mem := adjoin_mem_totallyRamifiedOfDegree_of_eisenstein hfe hdeg hx
  have := (mem_totallyRamifiedOfDegree_iff.1 hL).2.finite
  have hFx_eq : F⟮x⟯ = L := IntermediateField.eq_of_le_of_finrank_eq
    (IntermediateField.adjoin_simple_le_iff.2 z.2)
    ((mem_totallyRamifiedOfDegree_iff.1 hFx_mem).1.trans
      (mem_totallyRamifiedOfDegree_iff.1 hL).1.symm)
  rw [← hFx_eq]
  refine (natCast_discriminantExponent_adjoin_eq_iInf_of_eisenstein hfe hx).trans ?_
  have hsc (y : ℕ∞) : f.natDegree • y = n • y := by rw [hdeg]
  refine le_antisymm (le_iInf fun j ↦ ?_) (le_iInf fun i ↦ ?_)
  · exact (iInf_le _ (⟨j.1, hdeg.symm ▸ j.2⟩ : Fin f.natDegree)).trans_eq
      (by dsimp only; rw [hsc])
  · exact (iInf_le _ (⟨i.1, hdeg ▸ i.2⟩ : Fin n)).trans_eq
      (by dsimp only; rw [← hsc])

end BoxEngine

/-! ### Geometric-series summation helpers -/

section SumHelpers

private theorem sum_range_three_mul (e : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (3 * e), f k =
      ∑ j ∈ Finset.range e, (f (3 * j) + f (3 * j + 1) + f (3 * j + 2)) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_range_succ]
    simp only [zero_add, add_zero]

private theorem sum_range_four_mul (n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (4 * n), f k =
      ∑ j ∈ Finset.range n, (f (4 * j) + f (4 * j + 1) + f (4 * j + 2) + f (4 * j + 3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, Finset.sum_range_succ]
    simp only [zero_add, add_zero]

private theorem sum_geom_sub_one (q e : ℕ) (hq : 1 ≤ q) :
    ∑ j ∈ Finset.range e, (q - 1) * q ^ j = q ^ e - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have h1 : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq
    have hmul : (q - 1) * q ^ e = q * q ^ e - q ^ e := by rw [Nat.sub_mul, one_mul]
    have hle : q ^ e ≤ q * q ^ e := Nat.le_mul_of_pos_left _ hq
    rw [hmul]; omega

private theorem sum_geom_even_add_odd (q e : ℕ) (hq : 1 ≤ q) :
    ∑ j ∈ Finset.range e, ((q - 1) * q ^ (2 * j) + (q - 1) * q ^ (2 * j + 1)) =
      q ^ (2 * e) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ q ^ (2 * e) := Nat.one_le_pow _ _ hq
    have hpow1 : q ^ (2 * e + 1) = q * q ^ (2 * e) := by rw [pow_succ']
    have hpow2 : q ^ (2 * (e + 1)) = q * q * q ^ (2 * e) := by
      rw [Nat.mul_succ, pow_add, pow_two]; ring
    have hle : q ^ (2 * e) ≤ q * q * q ^ (2 * e) := Nat.le_mul_of_pos_left _ (by nlinarith)
    have hterm : (q - 1) * q ^ (2 * e) + (q - 1) * q ^ (2 * e + 1) =
        q ^ (2 * (e + 1)) - q ^ (2 * e) := by
      rw [hpow1, hpow2]; zify [hq, hle]; ring
    have hle' : q ^ (2 * e) ≤ q ^ (2 * (e + 1)) := by rwa [hpow2]
    rw [hterm]; omega

private theorem sum_geom_shift (q s e : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range e, (q - 1) * q ^ (s + r) = q ^ (s + e) - q ^ s := by
  have h1 : ∑ r ∈ Finset.range e, (q - 1) * q ^ (s + r) =
      q ^ s * ∑ r ∈ Finset.range e, (q - 1) * q ^ r := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_add]; ring
  rw [h1, sum_geom_sub_one q e hq, Nat.mul_sub_left_distrib, mul_one, ← pow_add]

end SumHelpers

/-! ### The `p = 3` degree-3 count -/

section PadicThree

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [FinitePadicExtension F 3]

private noncomputable def discBox3 (a : Fin 3 → F) : ℕ∞ :=
  min (3 * (absoluteRamificationIndex F 3 : ℕ∞) + 2)
    (min (3 * coeffAddVal F (a 2) + 1) (3 * coeffAddVal F (a 1)))

private theorem addVal_two_eq_zero_of_padicThree :
    IsDiscreteValuationRing.addVal 𝒪[F] (2 : 𝒪[F]) = 0 := by
  have hcp : CharP 𝓀[F] 3 := charP_residueField F 3
  have hunit : IsUnit (2 : 𝒪[F]) := by
    simpa using (IsLocalRing.isUnit_natCast_iff_not_dvd (R := 𝒪[F]) (n := 2)).2
      (by rw [ringChar.eq 𝓀[F] 3]; decide)
  exact IsDiscreteValuationRing.addVal_eq_zero_iff.2 hunit

private theorem addVal_three_eq_of_padicThree :
    IsDiscreteValuationRing.addVal 𝒪[F] (3 : 𝒪[F]) =
      (absoluteRamificationIndex F 3 : ℕ∞) := by
  have : CharZero F := FinitePadicExtension.charZero F 3
  have h1 := TauCeti.IsDiscreteValuationRing.addVal_natCast F 3 (by norm_num)
  rw [← absoluteRamificationIndex_eq_natCastValuation F 3] at h1
  exact_mod_cast h1

private theorem discBox3_eq_discriminantExponent {L : IntermediateField F (SeparableClosure F)}
    (hL : L ∈ totallyRamifiedOfDegree F 3) {a : Fin 3 → F} (ha : a ∈ eisensteinSet F 3)
    (hrc : L.rootCount a ≠ 0) :
    discBox3 F a = (L.discriminantExponent : ℕ∞) := by
  have hd := discriminantExponent_eq_iInf_of_rootCount_ne_zero hL ha hrc
  have h1 : a 1 ∈ 𝒪[F] := mem_integerBox.1 (eisensteinSet_subset_integerBox 3 ha) 1
  have h2 : a 2 ∈ 𝒪[F] := mem_integerBox.1 (eisensteinSet_subset_integerBox 3 ha) 2
  set b : Fin 3 → 𝒪[F] := fun j ↦
    ⟨a j, mem_integerBox.1 (eisensteinSet_subset_integerBox 3 ha) j⟩
  have ht (i : Fin 3) :
      3 • IsDiscreteValuationRing.addVal 𝒪[F]
          ((monicOfCoeff b).coeff ((i : ℕ) + 1) * ((i : ℕ) + 1 : 𝒪[F])) + (i : ℕ) =
        ![3 * coeffAddVal F (a 1), 3 * coeffAddVal F (a 2) + 1,
          3 * (absoluteRamificationIndex F 3 : ℕ∞) + 2] i := by
    fin_cases i
    · dsimp only
      simp only [Nat.cast_zero, zero_add, add_zero, mul_one,
        coeff_monicOfCoeff b ⟨1, by decide⟩, nsmul_eq_mul, coeffAddVal_of_mem h1]; rfl
    · dsimp only
      simp only [Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat,
        coeff_monicOfCoeff b ⟨2, by decide⟩, IsDiscreteValuationRing.addVal_mul,
        addVal_two_eq_zero_of_padicThree F, add_zero, coeffAddVal_of_mem h2, nsmul_eq_mul]; rfl
    · dsimp only
      rw [show (2 : ℕ) + 1 = 3 by rfl, show ((2 : ℕ) : 𝒪[F]) + 1 = 3 by norm_num,
        coeff_monicOfCoeff_self b, one_mul, addVal_three_eq_of_padicThree F, nsmul_eq_mul]
      simp
  rw [hd]; symm; refine le_antisymm ?_ ?_
  · exact le_min ((iInf_le _ (2 : Fin 3)).trans_eq (ht 2))
      (le_min ((iInf_le _ (1 : Fin 3)).trans_eq (ht 1)) ((iInf_le _ (0 : Fin 3)).trans_eq (ht 0)))
  · refine le_iInf fun i ↦ ?_; rw [ht i]; fin_cases i
    · exact min_le_of_right_le (min_le_right _ _)
    · exact min_le_of_right_le (min_le_left _ _)
    · exact min_le_left _ _

private theorem discBox3_eq_iff (e : ℕ) (v1 v2 : ℕ∞) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) (k : ℕ) :
    min (3 * (e : ℕ∞) + 2) (min (3 * v2 + 1) (3 * v1)) = ((k + 2 : ℕ) : ℕ∞) ↔
      (k = 3 * e ∧ ((e + 1 : ℕ) : ℕ∞) ≤ v1 ∧ ((e + 1 : ℕ) : ℕ∞) ≤ v2) ∨
      (k < 3 * e ∧ k % 3 = 1 ∧
        ((k / 3 + 1 : ℕ) : ℕ∞) ≤ v1 ∧ ((k / 3 + 1 : ℕ) : ℕ∞) ≤ v2 ∧
        v1 < ((k / 3 + 2 : ℕ) : ℕ∞)) ∨
      (k < 3 * e ∧ k % 3 = 2 ∧
        ((k / 3 + 2 : ℕ) : ℕ∞) ≤ v1 ∧ ((k / 3 + 1 : ℕ) : ℕ∞) ≤ v2 ∧
        v2 < ((k / 3 + 2 : ℕ) : ℕ∞)) := by
  cases v1 using ENat.recTopCoe <;> cases v2 using ENat.recTopCoe
  · simp [ENat.mul_top (by decide : (3 : ℕ∞) ≠ 0)]; norm_cast; omega
  · simp [ENat.mul_top (by decide : (3 : ℕ∞) ≠ 0)]
    norm_cast at hv2 ⊢; simp only [enat_coe_min, Nat.cast_inj]; omega
  · simp [ENat.mul_top (by decide : (3 : ℕ∞) ≠ 0)]
    norm_cast at hv1 ⊢; simp only [enat_coe_min, Nat.cast_inj]; omega
  · norm_cast at hv1 hv2 ⊢; simp only [enat_coe_min, Nat.cast_inj]; omega

/-- **Totally ramified cubic extensions of a `3`-adic local field**: for a finite extension
`F / ℚ_[3]` with absolute ramification index `e` and residue cardinality `q`, there are
`9 * q ^ e - 6` totally ramified cubic extensions inside a separable closure. -/
theorem ncard_totallyRamifiedOfDegree_three :
    (totallyRamifiedOfDegree F 3).ncard =
      9 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 3 - 6 := by
  have : CharZero F := FinitePadicExtension.charZero F 3
  have h3F : (3 : F) ≠ 0 := by norm_num
  have hfin := finite_totallyRamifiedOfDegree_of_ne_zero h3F
  let T := hfin.toFinset
  let : MeasurableSpace (Fin 3 → F) := borel _
  have : BorelSpace (Fin 3 → F) := ⟨rfl⟩
  let B : TopologicalSpace.PositiveCompacts (Fin 3 → F) :=
    ⟨⟨integerBox F (Fin 3), isCompact_integerBox⟩, by
      rw [isOpen_integerBox.interior_eq]; exact ⟨0, by simp⟩⟩
  let μ : Measure (Fin 3 → F) := Measure.addHaarMeasure B
  have hμ : μ (integerBox F (Fin 3)) = 1 := Measure.addHaarMeasure_self
  set e := absoluteRamificationIndex F 3
  set q := Nat.card 𝓀[F]
  have he1 : 1 ≤ e := absoluteRamificationIndex_pos F 3
  have hstep := card_filter_wildExponent_eq_of_partition (F := F) (n := 3) (by decide) h3F μ hμ
    (discBox3 F) (fun L hL a ha hrc ↦ discBox3_eq_discriminantExponent F hL ha hrc)
  have hsdiff := card_filter_wildExponent_eq_sdiff (F := F) (n := 3) (by decide) h3F μ hμ
    (discBox3 F) (fun L hL a ha hrc ↦ discBox3_eq_discriminantExponent F hL ha hrc)
  have heq_iff (a : Fin 3 → F) (ha : a ∈ eisensteinSet F 3) (k : ℕ) :
      discBox3 F a = ((k + 2 : ℕ) : ℕ∞) ↔ _ :=
    discBox3_eq_iff e (coeffAddVal F (a 1)) (coeffAddVal F (a 2))
      (one_le_coeffAddVal_of_mem_eisensteinSet ha 1)
      (one_le_coeffAddVal_of_mem_eisensteinSet ha 2) k
  have hN_top : (T.filter (fun L ↦ L.wildExponent = 3 * e)).card = 3 * q ^ e := by
    let g : Fin 3 → ℕ := ![1, e + 1, e + 1]
    have hgsum : ∑ i, g i = 2 * e + 3 := by simp [g, Fin.sum_univ_three]; omega
    have hm := measure_eisensteinSet_inter_boxSet (F := F) (n := 3) (by decide) μ hμ g rfl
      (fun i ↦ by fin_cases i <;> simp [g])
    rw [hgsum, one_div_pow_eq_pow_mul_one_div_pow (F := F) (a := e) (m := 3 * e + 3)
      (by omega), mul_assoc] at hm
    refine hstep (eisensteinSet F 3 ∩ boxSet F g) (3 * e) (q ^ e)
      Set.inter_subset_left (measurableSet_eisensteinSet_inter_boxSet g) ?_ hm
    intro a ha
    rw [mem_eisensteinSet_inter_boxSet_iff, and_iff_right ha,
      show (3 * e + (3 - 1) : ℕ) = 3 * e + 2 by rfl, heq_iff a ha]
    have hv0 := one_le_coeffAddVal_of_mem_eisensteinSet ha 0
    simp only [g, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, Nat.cast_one, hv0, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h2, _⟩) <;> [exact ⟨h1, h2⟩; omega; omega]
  have hN_zero (j : ℕ) (hj : j < e) :
      (T.filter (fun L ↦ L.wildExponent = 3 * j)).card = 0 := by
    have hm : μ ∅ = ((0 : ℕ) : ℝ≥0∞) *
        (1 / (q : ℝ≥0∞) ^ (3 * j + 3) * (1 - 1 / (q : ℝ≥0∞))) := by simp
    refine hstep ∅ (3 * j) 0 (Set.empty_subset _) MeasurableSet.empty ?_ hm
    intro a ha
    rw [show (3 * j + (3 - 1) : ℕ) = 3 * j + 2 by rfl, heq_iff a ha (3 * j)]
    simp only [Set.mem_empty_iff_false, Nat.mul_mod_right, false_iff]; omega
  have hN_one (j : ℕ) (hj : j < e) :
      (T.filter (fun L ↦ L.wildExponent = 3 * j + 1)).card = 3 * ((q - 1) * q ^ j) := by
    refine hsdiff ![1, j + 1, j + 1] ![1, j + 2, j + 1] (3 * j + 1) j
      (fun i ↦ by fin_cases i <;> simp) rfl rfl
      (fun i ↦ by fin_cases i <;> simp) (by simp [Fin.sum_univ_three]; omega)
      (by simp [Fin.sum_univ_three]; omega) ?_
    intro a ha
    rw [Set.mem_sdiff, mem_eisensteinSet_inter_boxSet_iff, mem_eisensteinSet_inter_boxSet_iff,
      and_iff_right ha, and_iff_right ha, show (3 * j + 1 + (3 - 1) : ℕ) = 3 * j + 1 + 2 by rfl,
      heq_iff a ha]
    have hv0 := one_le_coeffAddVal_of_mem_eisensteinSet ha 0
    rw [show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega]
    constructor
    · rintro ⟨hg, hnot⟩
      have h1 := hg 1; have h2 := hg 2; dsimp at h1 h2
      have hlt : coeffAddVal F (a 1) < ((j + 2 : ℕ) : ℕ∞) := by
        by_contra hge
        exact hnot fun i ↦ by fin_cases i <;> [exact hv0; exact not_lt.1 hge; exact h2]
      exact Or.inr (Or.inl ⟨by omega, rfl, h1, h2, hlt⟩)
    · rintro (⟨h0, _⟩ | ⟨_, _, h1, h2, hlt⟩ | ⟨_, h0, _⟩) <;>
        first | omega | exact ⟨fun i ↦ by fin_cases i <;> [exact hv0; exact h1; exact h2],
          fun hh ↦ (not_le_of_gt hlt) (hh 1)⟩
  have hN_two (j : ℕ) (hj : j < e) :
      (T.filter (fun L ↦ L.wildExponent = 3 * j + 2)).card = 3 * ((q - 1) * q ^ j) := by
    refine hsdiff ![1, j + 2, j + 1] ![1, j + 2, j + 2] (3 * j + 2) j
      (fun i ↦ by fin_cases i <;> simp) rfl rfl
      (fun i ↦ by fin_cases i <;> simp) (by simp [Fin.sum_univ_three]; omega)
      (by simp [Fin.sum_univ_three]; omega) ?_
    intro a ha
    rw [Set.mem_sdiff, mem_eisensteinSet_inter_boxSet_iff, mem_eisensteinSet_inter_boxSet_iff,
      and_iff_right ha, and_iff_right ha, show (3 * j + 2 + (3 - 1) : ℕ) = 3 * j + 2 + 2 by rfl,
      heq_iff a ha]
    have hv0 := one_le_coeffAddVal_of_mem_eisensteinSet ha 0
    rw [show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]
    constructor
    · rintro ⟨hg, hnot⟩
      have h1 := hg 1; have h2 := hg 2; dsimp at h1 h2
      have hlt : coeffAddVal F (a 2) < ((j + 2 : ℕ) : ℕ∞) := by
        by_contra hge
        exact hnot fun i ↦ by fin_cases i <;> [exact hv0; exact h1; exact not_lt.1 hge]
      exact Or.inr (Or.inr ⟨by omega, rfl, h1, h2, hlt⟩)
    · rintro (⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, h1, h2, hlt⟩) <;>
        first | omega | exact ⟨fun i ↦ by fin_cases i <;> [exact hv0; exact h1; exact h2],
          fun hh ↦ (not_le_of_gt hlt) (hh 2)⟩
  have hbound : ∀ L ∈ T, L.wildExponent ∈ Finset.range (3 * e + 1) := by
    intro L hLT
    have hle := IntermediateField.wildExponent_le_mul_natCastValuation
      ((Set.Finite.mem_toFinset hfin).1 hLT) h3F
    rw [← absoluteRamificationIndex_eq_natCastValuation F 3] at hle
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hle)
  have hsum_T := Finset.card_eq_sum_card_fiberwise hbound
  rw [Finset.sum_range_succ, sum_range_three_mul, hN_top] at hsum_T
  have hsum_j :
      ∑ j ∈ Finset.range e,
          ((T.filter (fun L ↦ L.wildExponent = 3 * j)).card +
            (T.filter (fun L ↦ L.wildExponent = 3 * j + 1)).card +
            (T.filter (fun L ↦ L.wildExponent = 3 * j + 2)).card) =
        6 * ∑ j ∈ Finset.range e, (q - 1) * q ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [hN_zero j hj', hN_one j hj', hN_two j hj']; ring
  have hq1 : 1 ≤ q := Nat.card_pos
  have hqe : 2 ≤ q ^ e :=
    le_trans (Finite.one_lt_card : 1 < q) (Nat.le_self_pow (by omega : e ≠ 0) q)
  rw [hsum_j, sum_geom_sub_one q e hq1] at hsum_T
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  change T.card = 9 * q ^ e - 6
  rw [hsum_T]; omega

/-- **All cubic extensions of a `3`-adic local field**: for a finite extension `F / ℚ_[3]` with
absolute ramification index `e` and residue cardinality `q`, there are `9 * q ^ e - 5` cubic
subextensions inside a separable closure (`1` unramified and `9 * q ^ e - 6` totally ramified). -/
theorem ncard_setOf_finrank_eq_three_of_padicThree :
    {L : IntermediateField F (SeparableClosure F) | Module.finrank F L = 3}.ncard =
      9 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 3 - 5 := by
  have : CharZero F := FinitePadicExtension.charZero F 3
  have hfin : (totallyRamifiedOfDegree F 3).Finite :=
    finite_totallyRamifiedOfDegree_of_ne_zero (by norm_num)
  have hqe : 2 ≤ Nat.card 𝓀[F] ^ absoluteRamificationIndex F 3 :=
    le_trans (Finite.one_lt_card : 1 < Nat.card 𝓀[F])
      (Nat.le_self_pow (Nat.ne_of_gt (absoluteRamificationIndex_pos F 3)) _)
  rw [setOf_finrank_eq_three_eq,
    Set.ncard_insert_of_notMem unramifiedExtension_three_notMem_totallyRamifiedOfDegree hfin,
    ncard_totallyRamifiedOfDegree_three]
  omega

end PadicThree

/-! ### The `p = 2` degree-4 count -/

section PadicTwo

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]

private noncomputable def discBox4 (a : Fin 4 → F) : ℕ∞ :=
  min (8 * (absoluteRamificationIndex F 2 : ℕ∞) + 3)
    (min (4 * coeffAddVal F (a 3) + 2)
      (min (4 * coeffAddVal F (a 2) + 4 * (absoluteRamificationIndex F 2 : ℕ∞) + 1)
        (4 * coeffAddVal F (a 1))))

private theorem addVal_three_eq_zero_of_padicTwo :
    IsDiscreteValuationRing.addVal 𝒪[F] (3 : 𝒪[F]) = 0 := by
  have hcp : CharP 𝓀[F] 2 := charP_residueField F 2
  have hunit : IsUnit (3 : 𝒪[F]) := by
    simpa using (IsLocalRing.isUnit_natCast_iff_not_dvd (R := 𝒪[F]) (n := 3)).2
      (by rw [ringChar.eq 𝓀[F] 2]; decide)
  exact IsDiscreteValuationRing.addVal_eq_zero_iff.2 hunit

private theorem addVal_two_eq_of_padicTwo :
    IsDiscreteValuationRing.addVal 𝒪[F] (2 : 𝒪[F]) =
      (absoluteRamificationIndex F 2 : ℕ∞) := by
  have : CharZero F := FinitePadicExtension.charZero F 2
  have h1 := TauCeti.IsDiscreteValuationRing.addVal_natCast F 2 (by norm_num)
  rw [← absoluteRamificationIndex_eq_natCastValuation F 2] at h1
  exact_mod_cast h1

private theorem addVal_four_eq_of_padicTwo :
    IsDiscreteValuationRing.addVal 𝒪[F] (4 : 𝒪[F]) =
      (2 * absoluteRamificationIndex F 2 : ℕ∞) := by
  rw [show (4 : 𝒪[F]) = 2 * 2 by ring, IsDiscreteValuationRing.addVal_mul,
    addVal_two_eq_of_padicTwo F]
  norm_cast; omega

private theorem discBox4_eq_discriminantExponent {L : IntermediateField F (SeparableClosure F)}
    (hL : L ∈ totallyRamifiedOfDegree F 4) {a : Fin 4 → F} (ha : a ∈ eisensteinSet F 4)
    (hrc : L.rootCount a ≠ 0) :
    discBox4 F a = (L.discriminantExponent : ℕ∞) := by
  have hd := discriminantExponent_eq_iInf_of_rootCount_ne_zero hL ha hrc
  have h1 : a 1 ∈ 𝒪[F] := mem_integerBox.1 (eisensteinSet_subset_integerBox 4 ha) 1
  have h2 : a 2 ∈ 𝒪[F] := mem_integerBox.1 (eisensteinSet_subset_integerBox 4 ha) 2
  have h3 : a 3 ∈ 𝒪[F] := mem_integerBox.1 (eisensteinSet_subset_integerBox 4 ha) 3
  set b : Fin 4 → 𝒪[F] := fun j ↦
    ⟨a j, mem_integerBox.1 (eisensteinSet_subset_integerBox 4 ha) j⟩
  have ht (i : Fin 4) :
      4 • IsDiscreteValuationRing.addVal 𝒪[F]
          ((monicOfCoeff b).coeff ((i : ℕ) + 1) * ((i : ℕ) + 1 : 𝒪[F])) + (i : ℕ) =
        ![4 * coeffAddVal F (a 1),
          4 * coeffAddVal F (a 2) + 4 * (absoluteRamificationIndex F 2 : ℕ∞) + 1,
          4 * coeffAddVal F (a 3) + 2,
          8 * (absoluteRamificationIndex F 2 : ℕ∞) + 3] i := by
    fin_cases i
    · dsimp only
      simp only [Nat.cast_zero, zero_add, add_zero, mul_one,
        coeff_monicOfCoeff b ⟨1, by decide⟩, nsmul_eq_mul, coeffAddVal_of_mem h1]; rfl
    · dsimp only
      simp only [Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat,
        coeff_monicOfCoeff b ⟨2, by decide⟩, IsDiscreteValuationRing.addVal_mul,
        addVal_two_eq_of_padicTwo F, coeffAddVal_of_mem h2, nsmul_eq_mul, mul_add, add_assoc]; rfl
    · dsimp only
      rw [show (2 : ℕ) + 1 = 3 by rfl, show ((2 : ℕ) : 𝒪[F]) + 1 = 3 by norm_num,
        coeff_monicOfCoeff b ⟨3, by decide⟩, IsDiscreteValuationRing.addVal_mul,
        addVal_three_eq_zero_of_padicTwo F, add_zero, nsmul_eq_mul,
        show b ⟨3, by decide⟩ = ⟨a 3, h3⟩ from rfl, ← coeffAddVal_of_mem h3]
      simp
    · dsimp only
      rw [show (3 : ℕ) + 1 = 4 by rfl, show ((3 : ℕ) : 𝒪[F]) + 1 = 4 by norm_num,
        coeff_monicOfCoeff_self b, one_mul, addVal_four_eq_of_padicTwo F, nsmul_eq_mul]
      push_cast; simp; ring
  rw [hd]; symm; refine le_antisymm ?_ ?_
  · exact le_min ((iInf_le _ (3 : Fin 4)).trans_eq (ht 3))
      (le_min ((iInf_le _ (2 : Fin 4)).trans_eq (ht 2))
        (le_min ((iInf_le _ (1 : Fin 4)).trans_eq (ht 1))
          ((iInf_le _ (0 : Fin 4)).trans_eq (ht 0))))
  · refine le_iInf fun i ↦ ?_; rw [ht i]; fin_cases i
    · exact min_le_of_right_le (min_le_of_right_le (min_le_right _ _))
    · exact min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
    · exact min_le_of_right_le (min_le_left _ _)
    · exact min_le_left _ _

private theorem discBox4_eq_iff (e : ℕ) (v1 v2 v3 : ℕ∞)
    (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) (hv3 : 1 ≤ v3) (k : ℕ) :
    min (8 * (e : ℕ∞) + 3)
        (min (4 * v3 + 2) (min (4 * v2 + 4 * (e : ℕ∞) + 1) (4 * v1))) = ((k + 3 : ℕ) : ℕ∞) ↔
      (k = 8 * e ∧ ((2 * e + 1 : ℕ) : ℕ∞) ≤ v1 ∧ ((e + 1 : ℕ) : ℕ∞) ≤ v2 ∧
        ((2 * e + 1 : ℕ) : ℕ∞) ≤ v3) ∨
      (k < 8 * e ∧ k % 4 = 1 ∧
        ((k / 4 + 1 : ℕ) : ℕ∞) ≤ v1 ∧ ((max 1 (k / 4 + 1 - e) : ℕ) : ℕ∞) ≤ v2 ∧
        ((k / 4 + 1 : ℕ) : ℕ∞) ≤ v3 ∧ v1 < ((k / 4 + 2 : ℕ) : ℕ∞)) ∨
      (k < 8 * e ∧ k % 4 = 2 ∧ e ≤ k / 4 ∧
        ((k / 4 + 2 : ℕ) : ℕ∞) ≤ v1 ∧ ((max 1 (k / 4 + 1 - e) : ℕ) : ℕ∞) ≤ v2 ∧
        ((k / 4 + 1 : ℕ) : ℕ∞) ≤ v3 ∧ v2 < ((max 1 (k / 4 + 2 - e) : ℕ) : ℕ∞)) ∨
      (k < 8 * e ∧ k % 4 = 3 ∧
        ((k / 4 + 2 : ℕ) : ℕ∞) ≤ v1 ∧ ((max 1 (k / 4 + 2 - e) : ℕ) : ℕ∞) ≤ v2 ∧
        ((k / 4 + 1 : ℕ) : ℕ∞) ≤ v3 ∧ v3 < ((k / 4 + 2 : ℕ) : ℕ∞)) := by
  cases v1 using ENat.recTopCoe <;>
    cases v2 using ENat.recTopCoe <;>
    cases v3 using ENat.recTopCoe
  · simp [ENat.mul_top (by decide : (4 : ℕ∞) ≠ 0)]; norm_cast; omega
  · simp [ENat.mul_top (by decide : (4 : ℕ∞) ≠ 0)]
    norm_cast at hv3 ⊢; simp only [enat_coe_min, Nat.cast_inj]; omega
  · simp [ENat.mul_top (by decide : (4 : ℕ∞) ≠ 0)]
    norm_cast at hv2 ⊢; simp only [enat_coe_min, Nat.cast_inj]; omega
  · simp [ENat.mul_top (by decide : (4 : ℕ∞) ≠ 0)]
    norm_cast at hv2 hv3 ⊢; simp only [enat_coe_min, Nat.cast_inj]; omega
  · simp [ENat.mul_top (by decide : (4 : ℕ∞) ≠ 0)]
    norm_cast at hv1 ⊢; simp only [enat_coe_min, Nat.cast_inj]; omega
  · simp [ENat.mul_top (by decide : (4 : ℕ∞) ≠ 0)]
    norm_cast at hv1 hv3 ⊢; simp only [enat_coe_min, Nat.cast_inj]; omega
  · simp [ENat.mul_top (by decide : (4 : ℕ∞) ≠ 0)]
    norm_cast at hv1 hv2 ⊢; simp only [enat_coe_min, Nat.cast_inj]; omega
  · norm_cast at hv1 hv2 hv3 ⊢; simp only [enat_coe_min, Nat.cast_inj]; omega

/-- **Totally ramified quartic extensions of a `2`-adic local field**: for a finite extension
`F / ℚ_[2]` with absolute ramification index `e` and residue cardinality `q`, there are
`16 * q ^ (3 * e) - 8 * q ^ (2 * e) - 4` totally ramified quartic extensions inside a separable
closure. -/
theorem ncard_totallyRamifiedOfDegree_four :
    (totallyRamifiedOfDegree F 4).ncard =
      16 * Nat.card 𝓀[F] ^ (3 * absoluteRamificationIndex F 2) -
        8 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) - 4 := by
  have : CharZero F := FinitePadicExtension.charZero F 2
  have h4F : (4 : F) ≠ 0 := by norm_num
  have hfin := finite_totallyRamifiedOfDegree_of_ne_zero h4F
  let T := hfin.toFinset
  let : MeasurableSpace (Fin 4 → F) := borel _
  have : BorelSpace (Fin 4 → F) := ⟨rfl⟩
  let B : TopologicalSpace.PositiveCompacts (Fin 4 → F) :=
    ⟨⟨integerBox F (Fin 4), isCompact_integerBox⟩, by
      rw [isOpen_integerBox.interior_eq]; exact ⟨0, by simp⟩⟩
  let μ : Measure (Fin 4 → F) := Measure.addHaarMeasure B
  have hμ : μ (integerBox F (Fin 4)) = 1 := Measure.addHaarMeasure_self
  set e := absoluteRamificationIndex F 2
  set q := Nat.card 𝓀[F]
  have he1 : 1 ≤ e := absoluteRamificationIndex_pos F 2
  have hstep := card_filter_wildExponent_eq_of_partition (F := F) (n := 4) (by decide) h4F μ hμ
    (discBox4 F) (fun L hL a ha hrc ↦ discBox4_eq_discriminantExponent F hL ha hrc)
  have hsdiff := card_filter_wildExponent_eq_sdiff (F := F) (n := 4) (by decide) h4F μ hμ
    (discBox4 F) (fun L hL a ha hrc ↦ discBox4_eq_discriminantExponent F hL ha hrc)
  have heq_iff (a : Fin 4 → F) (ha : a ∈ eisensteinSet F 4) (k : ℕ) :
      discBox4 F a = ((k + 3 : ℕ) : ℕ∞) ↔ _ :=
    discBox4_eq_iff e (coeffAddVal F (a 1)) (coeffAddVal F (a 2)) (coeffAddVal F (a 3))
      (one_le_coeffAddVal_of_mem_eisensteinSet ha 1)
      (one_le_coeffAddVal_of_mem_eisensteinSet ha 2)
      (one_le_coeffAddVal_of_mem_eisensteinSet ha 3) k
  have hN_top : (T.filter (fun L ↦ L.wildExponent = 8 * e)).card = 4 * q ^ (3 * e) := by
    let g : Fin 4 → ℕ := ![1, 2 * e + 1, e + 1, 2 * e + 1]
    have hgsum : ∑ i, g i = 5 * e + 4 := by simp [g, Fin.sum_univ_four]; omega
    have hm := measure_eisensteinSet_inter_boxSet (F := F) (n := 4) (by decide) μ hμ g rfl
      (fun i ↦ by fin_cases i <;> simp [g])
    rw [hgsum, one_div_pow_eq_pow_mul_one_div_pow (F := F) (a := 3 * e) (m := 8 * e + 4)
      (by omega), mul_assoc] at hm
    refine hstep (eisensteinSet F 4 ∩ boxSet F g) (8 * e) (q ^ (3 * e))
      Set.inter_subset_left (measurableSet_eisensteinSet_inter_boxSet g) ?_ hm
    intro a ha
    rw [mem_eisensteinSet_inter_boxSet_iff, and_iff_right ha,
      show (8 * e + (4 - 1) : ℕ) = 8 * e + 3 by rfl, heq_iff a ha]
    have hv0 := one_le_coeffAddVal_of_mem_eisensteinSet ha 0
    simp only [g, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, Nat.cast_one, hv0, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact Or.inl ⟨h1, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩) <;>
        [exact ⟨h1, h2, h3⟩; omega; omega; omega]
  have hN_zero (j : ℕ) (hj : j < 2 * e) :
      (T.filter (fun L ↦ L.wildExponent = 4 * j)).card = 0 := by
    refine hstep ∅ (4 * j) 0 (Set.empty_subset _) MeasurableSet.empty ?_ (by simp)
    intro a ha
    rw [show (4 * j + (4 - 1) : ℕ) = 4 * j + 3 by rfl, heq_iff a ha]
    simp only [Set.mem_empty_iff_false, Nat.mul_mod_right, false_iff]; omega
  have hN_one_lo (j : ℕ) (hj : j < e) :
      (T.filter (fun L ↦ L.wildExponent = 4 * j + 1)).card = 4 * ((q - 1) * q ^ (2 * j)) := by
    refine hsdiff ![1, j + 1, 1, j + 1] ![1, j + 2, 1, j + 1] (4 * j + 1) (2 * j)
      (fun i ↦ by fin_cases i <;> simp) rfl rfl
      (fun i ↦ by fin_cases i <;> simp) (by simp [Fin.sum_univ_four]; omega)
      (by simp [Fin.sum_univ_four]; omega) ?_
    intro a ha
    rw [Set.mem_sdiff, mem_eisensteinSet_inter_boxSet_iff, mem_eisensteinSet_inter_boxSet_iff,
      and_iff_right ha, and_iff_right ha, show (4 * j + 1 + (4 - 1) : ℕ) = 4 * j + 1 + 3 by rfl,
      heq_iff a ha]
    have hv0 := one_le_coeffAddVal_of_mem_eisensteinSet ha 0
    have hv2 := one_le_coeffAddVal_of_mem_eisensteinSet ha 2
    rw [show (4 * j + 1) / 4 = j by omega, show (4 * j + 1) % 4 = 1 by omega,
      show max 1 (j + 1 - e) = 1 by omega]
    constructor
    · rintro ⟨hg, hnot⟩
      have h1 := hg 1; have h3 := hg 3; dsimp at h1 h3
      have hlt : coeffAddVal F (a 1) < ((j + 2 : ℕ) : ℕ∞) := by
        by_contra hge
        exact hnot fun i ↦ by fin_cases i <;> [exact hv0; exact not_lt.1 hge; exact hv2; exact h3]
      exact Or.inr (Or.inl ⟨by omega, rfl, h1, hv2, h3, hlt⟩)
    · rintro (⟨h0, _⟩ | ⟨_, _, h1, _, h3, hlt⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩) <;>
        first | omega | exact ⟨fun i ↦ by
          fin_cases i <;> [exact hv0; exact h1; exact hv2; exact h3],
          fun hh ↦ (not_le_of_gt hlt) (hh 1)⟩
  have hN_one_hi (j : ℕ) (hj1 : e ≤ j) (hj2 : j < 2 * e) :
      (T.filter (fun L ↦ L.wildExponent = 4 * j + 1)).card = 4 * ((q - 1) * q ^ (j + e)) := by
    refine hsdiff ![1, j + 1, j + 1 - e, j + 1] ![1, j + 2, j + 1 - e, j + 1]
      (4 * j + 1) (j + e) (fun i ↦ by fin_cases i <;> simp) rfl rfl
      (fun i ↦ by fin_cases i <;> simp; omega) (by simp [Fin.sum_univ_four]; omega)
      (by simp [Fin.sum_univ_four]; omega) ?_
    intro a ha
    rw [Set.mem_sdiff, mem_eisensteinSet_inter_boxSet_iff, mem_eisensteinSet_inter_boxSet_iff,
      and_iff_right ha, and_iff_right ha, show (4 * j + 1 + (4 - 1) : ℕ) = 4 * j + 1 + 3 by rfl,
      heq_iff a ha]
    have hv0 := one_le_coeffAddVal_of_mem_eisensteinSet ha 0
    rw [show (4 * j + 1) / 4 = j by omega, show (4 * j + 1) % 4 = 1 by omega,
      show max 1 (j + 1 - e) = j + 1 - e by omega]
    constructor
    · rintro ⟨hg, hnot⟩
      have h1 := hg 1; have h2 := hg 2; have h3 := hg 3; dsimp at h1 h2 h3
      have hlt : coeffAddVal F (a 1) < ((j + 2 : ℕ) : ℕ∞) := by
        by_contra hge
        exact hnot fun i ↦ by fin_cases i <;> [exact hv0; exact not_lt.1 hge; exact h2; exact h3]
      exact Or.inr (Or.inl ⟨by omega, rfl, h1, h2, h3, hlt⟩)
    · rintro (⟨h0, _⟩ | ⟨_, _, h1, h2, h3, hlt⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩) <;>
        first | omega | exact ⟨fun i ↦ by
          fin_cases i <;> [exact hv0; exact h1; exact h2; exact h3],
          fun hh ↦ (not_le_of_gt hlt) (hh 1)⟩
  have hN_two_lo (j : ℕ) (hj : j < e) :
      (T.filter (fun L ↦ L.wildExponent = 4 * j + 2)).card = 0 := by
    refine hstep ∅ (4 * j + 2) 0 (Set.empty_subset _) MeasurableSet.empty ?_ (by simp)
    intro a ha
    rw [show (4 * j + 2 + (4 - 1) : ℕ) = 4 * j + 2 + 3 by rfl, heq_iff a ha]
    simp only [Set.mem_empty_iff_false, false_iff]; omega
  have hN_two_hi (j : ℕ) (hj1 : e ≤ j) (hj2 : j < 2 * e) :
      (T.filter (fun L ↦ L.wildExponent = 4 * j + 2)).card = 4 * ((q - 1) * q ^ (j + e)) := by
    refine hsdiff ![1, j + 2, j + 1 - e, j + 1] ![1, j + 2, j + 2 - e, j + 1]
      (4 * j + 2) (j + e) (fun i ↦ by fin_cases i <;> simp; omega) rfl rfl
      (fun i ↦ by fin_cases i <;> simp; omega) (by simp [Fin.sum_univ_four]; omega)
      (by simp [Fin.sum_univ_four]; omega) ?_
    intro a ha
    rw [Set.mem_sdiff, mem_eisensteinSet_inter_boxSet_iff, mem_eisensteinSet_inter_boxSet_iff,
      and_iff_right ha, and_iff_right ha, show (4 * j + 2 + (4 - 1) : ℕ) = 4 * j + 2 + 3 by rfl,
      heq_iff a ha]
    have hv0 := one_le_coeffAddVal_of_mem_eisensteinSet ha 0
    rw [show (4 * j + 2) / 4 = j by omega, show (4 * j + 2) % 4 = 2 by omega,
      show max 1 (j + 1 - e) = j + 1 - e by omega, show max 1 (j + 2 - e) = j + 2 - e by omega]
    constructor
    · rintro ⟨hg, hnot⟩
      have h1 := hg 1; have h2 := hg 2; have h3 := hg 3; dsimp at h1 h2 h3
      have hlt : coeffAddVal F (a 2) < ((j + 2 - e : ℕ) : ℕ∞) := by
        by_contra hge
        exact hnot fun i ↦ by fin_cases i <;> [exact hv0; exact h1; exact not_lt.1 hge; exact h3]
      exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl, hj1, h1, h2, h3, hlt⟩))
    · rintro (⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, _, h1, h2, h3, hlt⟩ | ⟨_, h0, _⟩) <;>
        first | omega | exact ⟨fun i ↦ by
          fin_cases i <;> [exact hv0; exact h1; exact h2; exact h3],
          fun hh ↦ (not_le_of_gt hlt) (hh 2)⟩
  have hN_three_lo (j : ℕ) (hj : j < e) :
      (T.filter (fun L ↦ L.wildExponent = 4 * j + 3)).card =
        4 * ((q - 1) * q ^ (2 * j + 1)) := by
    refine hsdiff ![1, j + 2, 1, j + 1] ![1, j + 2, 1, j + 2] (4 * j + 3) (2 * j + 1)
      (fun i ↦ by fin_cases i <;> simp) rfl rfl
      (fun i ↦ by fin_cases i <;> simp) (by simp [Fin.sum_univ_four]; omega)
      (by simp [Fin.sum_univ_four]; omega) ?_
    intro a ha
    rw [Set.mem_sdiff, mem_eisensteinSet_inter_boxSet_iff, mem_eisensteinSet_inter_boxSet_iff,
      and_iff_right ha, and_iff_right ha, show (4 * j + 3 + (4 - 1) : ℕ) = 4 * j + 3 + 3 by rfl,
      heq_iff a ha]
    have hv0 := one_le_coeffAddVal_of_mem_eisensteinSet ha 0
    have hv2 := one_le_coeffAddVal_of_mem_eisensteinSet ha 2
    rw [show (4 * j + 3) / 4 = j by omega, show (4 * j + 3) % 4 = 3 by omega,
      show max 1 (j + 2 - e) = 1 by omega]
    constructor
    · rintro ⟨hg, hnot⟩
      have h1 := hg 1; have h3 := hg 3; dsimp at h1 h3
      have hlt : coeffAddVal F (a 3) < ((j + 2 : ℕ) : ℕ∞) := by
        by_contra hge
        exact hnot fun i ↦ by fin_cases i <;> [exact hv0; exact h1; exact hv2; exact not_lt.1 hge]
      exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl, h1, hv2, h3, hlt⟩))
    · rintro (⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, h1, _, h3, hlt⟩) <;>
        first | omega | exact ⟨fun i ↦ by
          fin_cases i <;> [exact hv0; exact h1; exact hv2; exact h3],
          fun hh ↦ (not_le_of_gt hlt) (hh 3)⟩
  have hN_three_hi (j : ℕ) (hj1 : e ≤ j) (hj2 : j < 2 * e) :
      (T.filter (fun L ↦ L.wildExponent = 4 * j + 3)).card = 4 * ((q - 1) * q ^ (j + e)) := by
    refine hsdiff ![1, j + 2, j + 2 - e, j + 1] ![1, j + 2, j + 2 - e, j + 2]
      (4 * j + 3) (j + e) (fun i ↦ by fin_cases i <;> simp) rfl rfl
      (fun i ↦ by fin_cases i <;> simp; omega) (by simp [Fin.sum_univ_four]; omega)
      (by simp [Fin.sum_univ_four]; omega) ?_
    intro a ha
    rw [Set.mem_sdiff, mem_eisensteinSet_inter_boxSet_iff, mem_eisensteinSet_inter_boxSet_iff,
      and_iff_right ha, and_iff_right ha, show (4 * j + 3 + (4 - 1) : ℕ) = 4 * j + 3 + 3 by rfl,
      heq_iff a ha]
    have hv0 := one_le_coeffAddVal_of_mem_eisensteinSet ha 0
    rw [show (4 * j + 3) / 4 = j by omega, show (4 * j + 3) % 4 = 3 by omega,
      show max 1 (j + 2 - e) = j + 2 - e by omega]
    constructor
    · rintro ⟨hg, hnot⟩
      have h1 := hg 1; have h2 := hg 2; have h3 := hg 3; dsimp at h1 h2 h3
      have hlt : coeffAddVal F (a 3) < ((j + 2 : ℕ) : ℕ∞) := by
        by_contra hge
        exact hnot fun i ↦ by fin_cases i <;> [exact hv0; exact h1; exact h2; exact not_lt.1 hge]
      exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl, h1, h2, h3, hlt⟩))
    · rintro (⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, h1, h2, h3, hlt⟩) <;>
        first | omega | exact ⟨fun i ↦ by
          fin_cases i <;> [exact hv0; exact h1; exact h2; exact h3],
          fun hh ↦ (not_le_of_gt hlt) (hh 3)⟩
  have hbound : ∀ L ∈ T, L.wildExponent ∈ Finset.range (8 * e + 1) := by
    intro L hLT
    have hle := IntermediateField.wildExponent_le_mul_natCastValuation
      ((Set.Finite.mem_toFinset hfin).1 hLT) h4F
    have hval4 : natCastValuation F 4 h4F = 2 * e := by
      have hp := natCastValuation_pow (K := F) (n := 2) 2 (by norm_num)
      rw [← absoluteRamificationIndex_eq_natCastValuation F 2] at hp; exact hp
    rw [hval4] at hle
    exact Finset.mem_range.2 (by dsimp only [e] at hle ⊢; omega)
  have hsum_T := Finset.card_eq_sum_card_fiberwise hbound
  rw [Finset.sum_range_succ, show 8 * e = 4 * (2 * e) by ring, sum_range_four_mul,
    show 4 * (2 * e) = 8 * e by ring, hN_top,
    show 2 * e = e + e by ring, Finset.sum_range_add] at hsum_T
  have hsum_lo :
      ∑ j ∈ Finset.range e,
          ((T.filter (fun L ↦ L.wildExponent = 4 * j)).card +
            (T.filter (fun L ↦ L.wildExponent = 4 * j + 1)).card +
            (T.filter (fun L ↦ L.wildExponent = 4 * j + 2)).card +
            (T.filter (fun L ↦ L.wildExponent = 4 * j + 3)).card) =
        4 * ∑ j ∈ Finset.range e, ((q - 1) * q ^ (2 * j) + (q - 1) * q ^ (2 * j + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hN_zero j (by have := Finset.mem_range.1 hj; omega), hN_one_lo j (Finset.mem_range.1 hj),
      hN_two_lo j (Finset.mem_range.1 hj), hN_three_lo j (Finset.mem_range.1 hj)]; ring
  have hsum_hi :
      ∑ r ∈ Finset.range e,
          ((T.filter (fun L ↦ L.wildExponent = 4 * (e + r))).card +
            (T.filter (fun L ↦ L.wildExponent = 4 * (e + r) + 1)).card +
            (T.filter (fun L ↦ L.wildExponent = 4 * (e + r) + 2)).card +
            (T.filter (fun L ↦ L.wildExponent = 4 * (e + r) + 3)).card) =
        12 * ∑ r ∈ Finset.range e, (q - 1) * q ^ (2 * e + r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_range.1 hr
    rw [hN_zero (e + r) (by omega), hN_one_hi (e + r) (by omega) (by omega),
      hN_two_hi (e + r) (by omega) (by omega), hN_three_hi (e + r) (by omega) (by omega),
      show e + r + e = 2 * e + r by ring]; ring
  have hq1 : 1 ≤ q := Nat.card_pos
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hq2e : 4 ≤ q ^ (2 * e) :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (le_trans (Nat.pow_le_pow_left hq2 2)
      (Nat.pow_le_pow_right hq1 (by omega)))
  have hq3e : 2 * q ^ (2 * e) ≤ q ^ (3 * e) := by
    have hqe : 2 ≤ q ^ e := le_trans hq2 (Nat.le_self_pow (by omega : e ≠ 0) q)
    rw [show 3 * e = e + 2 * e by ring, pow_add]; exact Nat.mul_le_mul_right _ hqe
  rw [hsum_lo, hsum_hi, sum_geom_even_add_odd q e hq1, sum_geom_shift q (2 * e) e hq1,
    show 2 * e + e = 3 * e by ring] at hsum_T
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  change T.card = 16 * q ^ (3 * e) - 8 * q ^ (2 * e) - 4
  rw [hsum_T]; omega

private theorem ncard_quadratic_intermediateField_eq {U : Type*} [Field U] [NeZero (2 : U)]
    {Ω : Type*} [Field Ω] [Algebra U Ω] [IsSepClosed Ω]
    (hcard : Nat.card (MultiplicativeSquareClassGroup U) ≠ 0) :
    {M : IntermediateField U Ω | Module.finrank U M = 2}.ncard =
      Nat.card (MultiplicativeSquareClassGroup U) - 1 := by
  classical
  have : NeZero (2 : Ω) := NeZero.nat_of_injective (algebraMap U Ω).injective
  let quadField (c : MultiplicativeSquareClassGroup U) : IntermediateField U Ω :=
    let u := (squareClassHom_surjective (K := U) c).choose
    let x := (IsSepClosed.exists_pow_nat_eq (algebraMap U Ω (u : U)) 2).choose
    U⟮x⟯
  have hquad_spec (c : MultiplicativeSquareClassGroup U) :
      ∃ u : Uˣ, squareClassHom u = c ∧
        ∃ x : Ω, x ^ 2 = algebraMap U Ω (u : U) ∧ quadField c = U⟮x⟯ := by
    let u := (squareClassHom_surjective (K := U) c).choose
    exact ⟨u, (squareClassHom_surjective (K := U) c).choose_spec,
      (IsSepClosed.exists_pow_nat_eq (algebraMap U Ω (u : U)) 2).choose,
      (IsSepClosed.exists_pow_nat_eq (algebraMap U Ω (u : U)) 2).choose_spec, rfl⟩
  have hquad_inj : Set.InjOn quadField {c | c ≠ 1} := by
    intro c _ d _ hcd
    obtain ⟨u, hu, x, hx, hcx⟩ := hquad_spec c
    obtain ⟨v, hv, y, hy, hdy⟩ := hquad_spec d
    rw [hcx, hdy] at hcd
    have hsq : IsSquare (u * v) := Units.isSquare_coe_iff.1 (by
      simpa [Units.val_mul] using
        TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hx hy hcd)
    rw [← hu, ← hv, squareClassHom_eq_iff]
    exact (squareClass_eq_iff_isSquare_mul u v).2 hsq
  have hquad_img :
      quadField '' {c | c ≠ 1} = {M : IntermediateField U Ω | Module.finrank U M = 2} := by
    ext M; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨c, hc1, rfl⟩
      obtain ⟨u, hu, x, hx, hcx⟩ := hquad_spec c; rw [hcx]
      have hns : ¬ IsSquare (u : U) := fun hsq ↦
        hc1 (hu ▸ (squareClassHom_eq_one_iff u).2 (Units.isSquare_coe_iff.1 hsq))
      exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hx hns
    · intro hM
      obtain ⟨x, -, hxb, ⟨a, hx⟩, hMx⟩ :=
        TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two hM
      have ha0 : a ≠ 0 := by
        rintro rfl; have hx0 : x = 0 := by simpa using hx
        exact hxb (by rw [hx0]; exact zero_mem _)
      have hans : ¬ IsSquare a := by
        rintro ⟨t, rfl⟩
        have hfac : (x + algebraMap U Ω t) * (x - algebraMap U Ω t) = 0 := by
          rw [← sq_sub_sq, hx, map_mul, ← sq, sub_self]
        rcases mul_eq_zero.1 hfac with hadd | hsub
        · exact hxb (IntermediateField.mem_bot.2 ⟨-t, by
            rw [map_neg]; exact (add_eq_zero_iff_eq_neg.1 hadd).symm⟩)
        · exact hxb (IntermediateField.mem_bot.2 ⟨t, (sub_eq_zero.1 hsub).symm⟩)
      let u : Uˣ := Units.mk0 a ha0
      have hcu : squareClassHom u ≠ 1 := by
        rw [ne_eq, squareClassHom_eq_one_iff, ← Units.isSquare_coe_iff]; exact hans
      obtain ⟨u', hu', x', hx', hcx'⟩ := hquad_spec (squareClassHom u)
      refine ⟨squareClassHom u, hcu, ?_⟩
      have hsq : IsSquare ((u' : U) * (u : U)) := by
        rw [← Units.val_mul, Units.isSquare_coe_iff, ← squareClass_eq_iff_isSquare_mul,
          ← squareClassHom_eq_iff, hu']
      rw [hcx', ← hMx]
      exact TauCeti.IntermediateField.adjoin_simple_eq_of_isSquare_mul hx' hx u'.ne_zero ha0 hsq
  have hfin_sq : Finite (MultiplicativeSquareClassGroup U) := Nat.finite_of_card_ne_zero hcard
  have hset : ({c : MultiplicativeSquareClassGroup U | c ≠ 1} : Set _) = Set.univ \ {1} := by
    ext c; simp
  rw [← hquad_img, hquad_inj.ncard_image, hset,
    Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ]

/-- The set of quartic subextensions of `SeparableClosure F` having inertia degree `2` has
cardinality `4 * q ^ (2 * e) - 2`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`. -/
theorem ncard_setOf_finrank_eq_four_inertiaDegree_eq_two :
    {L : IntermediateField F (SeparableClosure F) |
        Module.finrank F L = 4 ∧ L.inertiaDegree = 2}.ncard =
      4 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) - 2 := by
  have : CharZero F := FinitePadicExtension.charZero F 2
  let U := unramifiedExtension F (SeparableClosure F) 2
  have hU_finrank : Module.finrank F U = 2 := finrank_unramifiedExtension (by decide)
  have : FiniteDimensional F U :=
    finiteDimensional_unramifiedExtension (K := F) (Ω := SeparableClosure F) 2
  have : CharZero U := charZero_of_injective_algebraMap (algebraMap F U).injective
  have : NeZero (2 : U) := ⟨by norm_num⟩
  have hU4 : U ≤ unramifiedExtension F (SeparableClosure F) 4 :=
    unramifiedExtension_le_of_dvd (by decide) (by decide)
  let M4 : IntermediateField U (SeparableClosure F) := IntermediateField.extendScalars hU4
  let Q : Set (IntermediateField U (SeparableClosure F)) := {M | Module.finrank U M = 2}
  let S : Set (IntermediateField F (SeparableClosure F)) :=
    {L | Module.finrank F L = 4 ∧ L.inertiaDegree = 2}
  have hU_inertia : U.inertiaDegree = 2 := inertiaDegree_unramifiedExtension 2 (by decide)
  have h4_inertia : (unramifiedExtension F (SeparableClosure F) 4).inertiaDegree = 4 :=
    inertiaDegree_unramifiedExtension 4 (by decide)
  have hM4_mem : M4 ∈ Q := by
    have hrel := IntermediateField.finrank_bot_mul_relfinrank hU4
    have hU2 : Module.finrank F (unramifiedExtension F (SeparableClosure F) 2) = 2 := hU_finrank
    have h4 : Module.finrank F (unramifiedExtension F (SeparableClosure F) 4) = 4 :=
      finrank_unramifiedExtension (by decide)
    rw [IntermediateField.relfinrank_eq_finrank_of_le hU4, hU2, h4] at hrel
    have hmul : 2 * Module.finrank U M4 = 4 := hrel
    change Module.finrank U M4 = 2; omega
  have hcard_sq : Nat.card (MultiplicativeSquareClassGroup U) =
      4 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) := by
    have h := card_squareClass_eq_four_mul_pow_finrank (by norm_num : (2 : F) ≠ 0) U
    rw [hU_finrank, ← absoluteRamificationIndex_eq_natCastValuation F 2, ← pow_mul,
      mul_comm (absoluteRamificationIndex F 2) 2] at h; exact h
  have hcard_ne : Nat.card (MultiplicativeSquareClassGroup U) ≠ 0 := by
    have hqpos : 0 < Nat.card 𝓀[F] := Nat.card_pos
    rw [hcard_sq]; positivity
  have hQ_ncard : Q.ncard = 4 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) - 1 := by
    rw [show Q = {M : IntermediateField U (SeparableClosure F) | Module.finrank U M = 2} from rfl,
      ncard_quadratic_intermediateField_eq hcard_ne, hcard_sq]
  have hRS_inj : Function.Injective (fun M : IntermediateField U (SeparableClosure F) ↦
      M.restrictScalars F) := IntermediateField.restrictScalars_injective F
  have hRS_img : (fun M : IntermediateField U (SeparableClosure F) ↦ M.restrictScalars F) ''
      (Q \ {M4}) = S := by
    ext L; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Q, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨M, ⟨hM, hne⟩, rfl⟩
      have hUL : U ≤ M.restrictScalars F := fun x hx ↦ M.algebraMap_mem ⟨x, hx⟩
      have hMEq : IntermediateField.extendScalars hUL = M :=
        IntermediateField.restrictScalars_injective F
          (IntermediateField.extendScalars_restrictScalars hUL)
      have hfinM : Module.finrank F (M.restrictScalars F) = 4 := by
        have hrel := IntermediateField.finrank_bot_mul_relfinrank hUL
        rw [IntermediateField.relfinrank_eq_finrank_of_le hUL, hMEq, hU_finrank, hM] at hrel
        exact hrel.symm
      refine ⟨hfinM, ?_⟩
      have : Module.Finite F (M.restrictScalars F) := Module.finite_of_finrank_pos (by omega)
      let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) (M.restrictScalars F)
      let _ := finiteIntermediateFieldTopology F (SeparableClosure F) (M.restrictScalars F)
      have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F)
        (M.restrictScalars F)
      have := finiteIntermediateField_valuativeExtension F (SeparableClosure F)
        (M.restrictScalars F)
      have h2dvd : 2 ∣ (M.restrictScalars F).inertiaDegree := by
        let ι := IntermediateField.inclusion hUL; let _ := ι.toAlgebra
        have : IsScalarTower F U (M.restrictScalars F) := .of_algebraMap_eq fun _ ↦ rfl
        let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) U
        let _ := finiteIntermediateFieldTopology F (SeparableClosure F) U
        have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) U
        have := finiteIntermediateField_valuativeExtension F (SeparableClosure F) U
        have : ValuativeExtension U (M.restrictScalars F) := ι.valuativeExtension
        rw [IntermediateField.inertiaDegree_eq,
          inertiaDegree_tower (K := F) (L := U) (M.restrictScalars F),
          ← IntermediateField.inertiaDegree_eq, hU_inertia]
        exact dvd_mul_right _ _
      have hdvd4 : (M.restrictScalars F).inertiaDegree ∣ 4 := by
        rw [IntermediateField.inertiaDegree_eq]
        exact Dvd.intro_left (ramificationIndex F (M.restrictScalars F))
          ((ramificationIndex_mul_inertiaDegree F (M.restrictScalars F)).trans hfinM)
      have hcases : (M.restrictScalars F).inertiaDegree = 2 ∨
          (M.restrictScalars F).inertiaDegree = 4 := by
        have hpos : 0 < (M.restrictScalars F).inertiaDegree :=
          IntermediateField.inertiaDegree_pos (M.restrictScalars F)
        have hle : (M.restrictScalars F).inertiaDegree ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
        obtain ⟨k, hk⟩ := h2dvd; omega
      rcases hcases with hf2 | hf4
      · exact hf2
      · exfalso; apply hne
        have : IsUnramified F (M.restrictScalars F) := by
          rw [isUnramified_iff_inertiaDegree_eq_finrank, ← IntermediateField.inertiaDegree_eq, hf4,
            hfinM]
        have hEq : M.restrictScalars F = unramifiedExtension F (SeparableClosure F) 4 := by
          simpa only [hfinM] using (M.restrictScalars F).eq_unramifiedExtension_finrank
        exact IntermediateField.restrictScalars_injective F
          (hEq.trans (IntermediateField.extendScalars_restrictScalars hU4).symm)
    · rintro ⟨hL4, hLf2⟩
      have : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
      have hUL : U ≤ L := by simpa [U, hLf2] using L.unramifiedExtension_inertiaDegree_le
      let M : IntermediateField U (SeparableClosure F) := IntermediateField.extendScalars hUL
      have hML : M.restrictScalars F = L := IntermediateField.extendScalars_restrictScalars hUL
      refine ⟨M, ⟨?_, ?_⟩, hML⟩
      · have hrel := IntermediateField.finrank_bot_mul_relfinrank hUL
        rw [IntermediateField.relfinrank_eq_finrank_of_le hUL] at hrel
        change Module.finrank F U * Module.finrank U M = Module.finrank F L at hrel
        rw [hU_finrank, hL4] at hrel; change Module.finrank U M = 2; omega
      · intro hMM4
        have hL4' : L = unramifiedExtension F (SeparableClosure F) 4 := by
          rw [← hML, hMM4, IntermediateField.extendScalars_restrictScalars]
        rw [hL4', h4_inertia] at hLf2; omega
  change S.ncard = _
  rw [← hRS_img, hRS_inj.injOn.ncard_image, Set.ncard_sdiff_singleton_of_mem hM4_mem, hQ_ncard]
  omega

/-- **All quartic extensions of a `2`-adic local field**: for a finite extension `F / ℚ_[2]` with
absolute ramification index `e` and residue cardinality `q`, there are
`16 * q ^ (3 * e) - 4 * q ^ (2 * e) - 5` quartic subextensions inside a separable closure (`1`
unramified, `4 * q ^ (2 * e) - 2` of inertia degree `2`, and
`16 * q ^ (3 * e) - 8 * q ^ (2 * e) - 4` totally ramified). -/
theorem ncard_setOf_finrank_eq_four_of_padicTwo :
    {L : IntermediateField F (SeparableClosure F) | Module.finrank F L = 4}.ncard =
      16 * Nat.card 𝓀[F] ^ (3 * absoluteRamificationIndex F 2) -
        4 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) - 5 := by
  have : CharZero F := FinitePadicExtension.charZero F 2
  set e := absoluteRamificationIndex F 2
  set q := Nat.card 𝓀[F]
  let S1 := totallyRamifiedOfDegree F 4
  let S2 : Set (IntermediateField F (SeparableClosure F)) :=
    {L | Module.finrank F L = 4 ∧ L.inertiaDegree = 2}
  let E4 := unramifiedExtension F (SeparableClosure F) 4
  have hS_eq :
      {L : IntermediateField F (SeparableClosure F) | Module.finrank F L = 4} =
        insert E4 (S1 ∪ S2) := by
    ext L; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_union, S1, S2]; constructor
    · intro hL4
      have : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
      obtain ⟨hdvd, h1, h4⟩ := inertiaDegree_dichotomy (by decide) hL4
      have hpos : 0 < L.inertiaDegree := IntermediateField.inertiaDegree_pos L
      have hcases : L.inertiaDegree = 1 ∨ L.inertiaDegree = 2 ∨ L.inertiaDegree = 4 := by
        have hle : L.inertiaDegree ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        rcases hdvd with ⟨k, hk⟩; interval_cases L.inertiaDegree <;> omega
      rcases hcases with hf1 | hf2 | hf4
      · exact Or.inr (Or.inl (h1 hf1))
      · exact Or.inr (Or.inr ⟨hL4, hf2⟩)
      · exact Or.inl (h4 hf4)
    · rintro (rfl | hL | hL)
      · exact finrank_unramifiedExtension (by decide)
      · exact (mem_totallyRamifiedOfDegree_iff.1 hL).1
      · exact hL.1
  have hS1_fin : S1.Finite := finite_totallyRamifiedOfDegree_of_ne_zero (by norm_num)
  have hq1 : 1 ≤ q := Nat.card_pos
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have he1 : 1 ≤ e := absoluteRamificationIndex_pos F 2
  have hq2e : 4 ≤ q ^ (2 * e) :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (le_trans (Nat.pow_le_pow_left hq2 2)
      (Nat.pow_le_pow_right hq1 (by omega)))
  have hq3e : 2 * q ^ (2 * e) ≤ q ^ (3 * e) := by
    have hqe : 2 ≤ q ^ e := le_trans hq2 (Nat.le_self_pow (by omega : e ≠ 0) q)
    rw [show 3 * e = e + 2 * e by ring, pow_add]; exact Nat.mul_le_mul_right _ hqe
  have hS2_fin : S2.Finite := Set.finite_of_ncard_ne_zero (by
    rw [ncard_setOf_finrank_eq_four_inertiaDegree_eq_two F]; change 4 * q ^ (2 * e) - 2 ≠ 0; omega)
  have hdisj12 : Disjoint S1 S2 := by
    refine Set.disjoint_left.2 fun L hL1 hL2 ↦ ?_
    have hL1' := mem_totallyRamifiedOfDegree_iff.1 hL1
    have := hL1'.2.finite
    have hf1 : L.inertiaDegree = 1 := by
      rw [IntermediateField.inertiaDegree_eq]
      let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) L
      let _ := finiteIntermediateFieldTopology F (SeparableClosure F) L
      have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) L
      have := finiteIntermediateField_valuativeExtension F (SeparableClosure F) L
      exact ((IntermediateField.isTotallyRamified_iff L).1 hL1'.2).inertiaDegree_eq_one
    have hL2' : L.inertiaDegree = 2 := hL2.2
    rw [hf1] at hL2'; omega
  have hE4_notMem : E4 ∉ S1 ∪ S2 := by
    rintro (h1 | h2)
    · have h := eq_one_of_mem_totallyRamifiedOfDegree_of_le_maximalUnramifiedExtension h1
        (unramifiedExtension_le_maximalUnramifiedExtension F (SeparableClosure F) 4)
      omega
    · have hf4 := inertiaDegree_unramifiedExtension (F := F) 4 (by decide)
      have h2' : E4.inertiaDegree = 2 := h2.2
      rw [hf4] at h2'; omega
  rw [hS_eq, Set.ncard_insert_of_notMem hE4_notMem (hS1_fin.union hS2_fin),
    Set.ncard_union_eq hdisj12 hS1_fin hS2_fin,
    ncard_totallyRamifiedOfDegree_four F,
    ncard_setOf_finrank_eq_four_inertiaDegree_eq_two F]
  change (16 * q ^ (3 * e) - 8 * q ^ (2 * e) - 4) + (4 * q ^ (2 * e) - 2) + 1 =
    16 * q ^ (3 * e) - 4 * q ^ (2 * e) - 5
  omega

end PadicTwo

end Papers.arxiv_2207_06575

end
