module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C Paulson, "Wetzel: Formalisation
   of an Undecidable Problem Linked to the Continuum Hypothesis", arXiv:2205.03159,
   https://arxiv.org/abs/2205.03159, DOI: https://doi.org/10.1007/978-3-031-16681-5_6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03159.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Wetzel's Problem: The `¬CH` Case

This module formalizes Section 3 (`main.tex:223-282`) of Lawrence C. Paulson, *"Wetzel:
Formalisation of an Undecidable Problem Linked to the Continuum Hypothesis"* (`arXiv:2205.03159`).

## Main results

* `Papers.arxiv_2205_03159.countable_eq_of_analyticOnNhd_ne`: Two distinct entire analytic
  functions on `ℂ` agree on at most countably many points (`main.tex:263-267`).
* `Papers.arxiv_2205_03159.exists_uncountable_eval_of_uncountable_analytic`: Under `ℵ₁ < 𝔠`,
  every uncountable family of entire analytic functions takes at least `ℵ₁` distinct values at
  some point `z₀ : ℂ` (`main.tex:241`).
* `Papers.arxiv_2205_03159.erdos_wetzel_nonCH`: Under `ℵ₁ < 𝔠`, every Wetzel family is
  countable (`proposition Erdos_Wetzel_nonCH`, `main.tex:234-237`).
* `Papers.arxiv_2205_03159.erdos_wetzel_of_continuum_ne_aleph_one`: Equivalent statement
  assuming `𝔠 ≠ ℵ₁`.
-/

public section

namespace Papers.arxiv_2205_03159

open scoped Cardinal Ordinal Topology

/-- Two distinct entire analytic functions on `ℂ` agree on at most countably many points
(`main.tex:263-267`). By the identity principle (`AnalyticOnNhd.eq_of_frequently_eq`), every
coincidence point is isolated, and a discrete subset of a second-countable space is countable. -/
theorem countable_eq_of_analyticOnNhd_ne {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ) (hne : f ≠ g) :
    {z : ℂ | f z = g z}.Countable := by
  let S : Set ℂ := {z : ℂ | f z = g z}
  have hisol : ∀ z₀ ∈ S, ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ U ∩ S = {z₀} := by
    intro z₀ hz₀
    have hnotfreq : ¬ ∃ᶠ z in 𝓝[≠] z₀, f z = g z :=
      fun hfreq ↦ hne (hf.eq_of_frequently_eq hg hfreq)
    rw [Filter.not_frequently, eventually_nhdsWithin_iff] at hnotfreq
    obtain ⟨U, hUsub, hUopen, hz₀U⟩ := mem_nhds_iff.mp hnotfreq
    refine ⟨U, hUopen, hz₀U, Set.Subset.antisymm ?_ ?_⟩
    · intro z ⟨hzU, hzS⟩
      by_contra hne'
      exact hUsub hzU hne' hzS
    · rintro z rfl
      exact ⟨hz₀U, hz₀⟩
  obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis ℂ
  choose U hUopen hzU hUinter using hisol
  have hmemB : ∀ z : S, ∃ b ∈ B, z.1 ∈ b ∧ b ⊆ U z.1 z.2 := fun z ↦
    hBbasis.exists_subset_of_mem_open (hzU z.1 z.2) (hUopen z.1 z.2)
  choose b hbB hzb hbsub using hmemB
  have hinj : Function.Injective (fun z : S ↦ (⟨b z, hbB z⟩ : B)) := by
    intro z₁ z₂ hEq
    have hbEq : b z₁ = b z₂ := congrArg Subtype.val hEq
    have hmem : z₂.1 ∈ U z₁.1 z₁.2 ∩ S := ⟨hbsub z₁ (hbEq ▸ hzb z₂), z₂.2⟩
    rw [hUinter z₁.1 z₁.2] at hmem
    exact Subtype.ext hmem.symm
  have : Countable B := hBcount.to_subtype
  exact Set.countable_coe_iff.mp hinj.countable

/-- Contrapositive core of Section 3 (`main.tex:241-281`): if `F` is an uncountable family of
entire analytic functions and `ℵ₁ < 𝔠`, then there exists `z₀ : ℂ` where the set of values
`{f z₀ | f ∈ F}` has cardinality at least `ℵ₁`. -/
theorem exists_uncountable_eval_of_uncountable_analytic {F : Set (ℂ → ℂ)}
    (hA : ∀ f ∈ F, AnalyticOnNhd ℂ f Set.univ) (hF : ¬ F.Countable)
    (hNCH : (ℵ₁ : Cardinal.{0}) < 𝔠) :
    ∃ z₀ : ℂ, (ℵ₁ : Cardinal.{0}) ≤ Cardinal.mk ((fun f : ℂ → ℂ ↦ f z₀) '' F) := by
  -- Step 1: Select an `ω₁`-indexed injective family `φ` inside `F` (`main.tex:247-253`).
  have hFcard : (ℵ₁ : Cardinal.{0}) ≤ Cardinal.mk F := by
    rw [Cardinal.aleph_one_le_iff]
    exact lt_of_not_ge (fun hle ↦ hF (Cardinal.le_aleph0_iff_set_countable.mp hle))
  let I := Ordinal.ToType (ω₁ : Ordinal.{0})
  have hIcard : Cardinal.mk I = ℵ₁ := by
    simp only [I, Cardinal.mk_toType, Ordinal.card_omega]
  have hle : Cardinal.mk I ≤ Cardinal.mk F := hIcard.symm ▸ hFcard
  obtain ⟨φ⟩ := (Cardinal.le_def I F).mp hle
  -- Step 2: Form the coincidence sets `S α β = {z | φ α z = φ β z}` for `α < β < ω₁`
  -- (`main.tex:256-267`) and their union `SS` (`main.tex:269-272`).
  let P := {p : I × I // p.1 < p.2}
  let S : P → Set ℂ := fun p ↦ {z : ℂ | (φ p.1.1).1 z = (φ p.1.2).1 z}
  let SS : Set ℂ := ⋃ p : P, S p
  have hScount : ∀ p : P, Cardinal.mk (S p) ≤ ℵ₀ := by
    intro p
    refine Cardinal.le_aleph0_iff_set_countable.mpr ?_
    refine countable_eq_of_analyticOnNhd_ne (hA _ (φ p.1.1).2) (hA _ (φ p.1.2).2) ?_
    intro hEq
    exact (ne_of_lt p.2) (φ.injective (Subtype.ext hEq))
  -- Step 3: Bound `#SS ≤ ℵ₁`, then use `ℵ₁ < 𝔠 = #ℂ` to find `z₀ ∉ SS` (`main.tex:274-279`).
  have hPcard : Cardinal.mk P ≤ ℵ₁ := by
    calc Cardinal.mk P
        ≤ Cardinal.mk (I × I) := Cardinal.mk_subtype_le _
      _ = Cardinal.mk I * Cardinal.mk I := (Cardinal.mul_def I I).symm
      _ = ℵ₁ * ℵ₁ := by rw [hIcard]
      _ = ℵ₁ := by rw [Cardinal.aleph_mul_aleph, max_self]
  have hSScard : Cardinal.mk SS ≤ ℵ₁ := by
    calc Cardinal.mk SS
        ≤ Cardinal.sum (fun p : P ↦ Cardinal.mk (S p)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : P ↦ (ℵ₀ : Cardinal.{0})) := Cardinal.sum_le_sum _ _ hScount
      _ = Cardinal.mk P * ℵ₀ := Cardinal.sum_const' P ℵ₀
      _ ≤ ℵ₁ * ℵ₀ := mul_le_mul_left hPcard ℵ₀
      _ = ℵ₁ := Cardinal.aleph_mul_aleph0 1
  have hSSne : SS ≠ Set.univ := by
    intro hUniv
    have hlt : Cardinal.mk SS < Cardinal.mk (Set.univ : Set ℂ) := by
      rw [Cardinal.mk_univ_complex]
      exact lt_of_le_of_lt hSScard hNCH
    rw [hUniv] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ ∉ SS := by
    by_contra hall
    push Not at hall
    exact hSSne (Set.eq_univ_iff_forall.mpr hall)
  -- Step 4: At `z₀ ∉ SS`, the values `φ α z₀` are pairwise distinct (`main.tex:281`).
  refine ⟨z₀, ?_⟩
  let ψ : I → ((fun f : ℂ → ℂ ↦ f z₀) '' F) :=
    fun α ↦ ⟨(φ α).1 z₀, ⟨(φ α).1, (φ α).2, rfl⟩⟩
  have hψinj : Function.Injective ψ := by
    intro α β hEq
    by_contra hne
    have hval : (φ α).1 z₀ = (φ β).1 z₀ := congrArg Subtype.val hEq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hz₀ (Set.mem_iUnion.mpr ⟨⟨(α, β), hlt⟩, hval⟩)
    · exact hz₀ (Set.mem_iUnion.mpr ⟨⟨(β, α), hgt⟩, hval.symm⟩)
  rw [← hIcard]
  exact Cardinal.mk_le_of_injective hψinj

/-- Erdős's theorem in the `¬CH` case (`proposition Erdos_Wetzel_nonCH`, `main.tex:234-237`):
if `ℵ₁ < 𝔠`, then every Wetzel family of entire analytic functions is countable. -/
theorem erdos_wetzel_nonCH {F : Set (ℂ → ℂ)} (hW : IsWetzel F)
    (hNCH : (ℵ₁ : Cardinal.{0}) < 𝔠) : F.Countable := by
  by_contra hF
  obtain ⟨z₀, hz₀⟩ := exists_uncountable_eval_of_uncountable_analytic hW.1 hF hNCH
  have hle : Cardinal.mk ((fun f : ℂ → ℂ ↦ f z₀) '' F) ≤ ℵ₀ :=
    Cardinal.le_aleph0_iff_set_countable.mpr (hW.countable_eval z₀)
  exact not_lt_of_ge (hz₀.trans hle) Cardinal.aleph0_lt_aleph_one

/-- Corollary: assuming `𝔠 ≠ ℵ₁`, every Wetzel family is countable. -/
theorem erdos_wetzel_of_continuum_ne_aleph_one {F : Set (ℂ → ℂ)} (hW : IsWetzel F)
    (hNCH : Cardinal.continuum.{0} ≠ Cardinal.aleph.{0} 1) : F.Countable :=
  erdos_wetzel_nonCH hW (continuum_ne_aleph_one_iff.mp hNCH)

end Papers.arxiv_2205_03159

end
