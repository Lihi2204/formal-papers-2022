module

/- Source paper attribution (adapted work):
Title: Saturation of multidimensional 0-1 matrices
Authors: Shen-Fu Tsai
Source: arXiv:2208.12682 (v1), https://arxiv.org/abs/2208.12682v1
Copyright: Copyright (c) 2022 Shen-Fu Tsai
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2208_12682.Defs
public import Papers.arxiv_2208_12682.Basics
public import Papers.arxiv_2208_12682.Extremal

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Push

/-!
# Cross-Section Isolation Lower Bound for Multidimensional 0-1 Matrix Semisaturation

Cross-section isolation and the `Ω(n^{d - d'})` semisaturation lower bound from Section 4
(`\label{lemma:only}`, lines 117–126) of Shen-Fu Tsai,
*Saturation of multidimensional 0-1 matrices* (`arXiv:2208.12682v1`):

* `ZeroOneMatrix.IsUniqueOneInCrossSectionsOfDim`,
  `ZeroOneMatrix.isUniqueOneInCrossSectionsOfDim_iff_card_ne`: uniqueness of a `1`-entry across
  all `d'`-dimensional cross sections containing it and its coordinatewise Hamming-distance
  characterization.
* `ZeroOneMatrix.le_mul_ssatUnif_of_not_exists_uniqueOne`: exact finite double-counting bound
  `n ^ d ≤ ssatUnif n P * (1 + d.choose d' * (n ^ d' - 1))`.
* `ZeroOneMatrix.pow_isBigO_ssatUnif`: asymptotic lower bound `ssat(n; P, d) = Ω(n^{d - d'})`
  expressed as `(fun n ↦ (n : ℝ) ^ (d - d')) =O[Filter.atTop] (fun n ↦ (ssatUnif n P : ℝ))`.
* `ZeroOneMatrix.exists_pow_isBigO_ssatUnif_dim_three`: concrete 3-dimensional witness on the
  `2 × 2 × 2` all-ones pattern achieving `ssat(n; P, 3) = Ω(n)`.
-/

namespace Papers.arxiv_2208_12682

public section

open scoped Finset

namespace ZeroOneMatrix

section CrossSectionIsolationLowerBound

variable {d : ℕ} {l : Fin d → ℕ}

/-- A `1`-entry `o` of `P` is the unique `1`-entry in every `d'`-dimensional cross section of `P`
containing `o`. -/
def IsUniqueOneInCrossSectionsOfDim (P : ZeroOneMatrix l) (d' : ℕ)
    (o : ∀ i : Fin d, Fin (l i)) : Prop :=
  P o = true ∧ ∀ L : CrossSection l, L.dim = d' → o ∈ L → ∀ y ∈ L, P y = true → y = o

theorem isUniqueOneInCrossSectionsOfDim_def (P : ZeroOneMatrix l) (d' : ℕ)
    (o : ∀ i : Fin d, Fin (l i)) :
    IsUniqueOneInCrossSectionsOfDim P d' o ↔
      P o = true ∧ ∀ L : CrossSection l, L.dim = d' → o ∈ L → ∀ y ∈ L, P y = true → y = o :=
  Iff.rfl

/-- Coordinatewise characterization of `IsUniqueOneInCrossSectionsOfDim P d' o` for `d' ≤ d`:
`P o = true`, and every other `1`-entry `y ≠ o` of `P` differs from `o` in strictly more than `d'`
coordinates. -/
theorem isUniqueOneInCrossSectionsOfDim_iff_card_ne {P : ZeroOneMatrix l} {d' : ℕ}
    (hd' : d' ≤ d) {o : ∀ i : Fin d, Fin (l i)} :
    IsUniqueOneInCrossSectionsOfDim P d' o ↔
      P o = true ∧
        ∀ y, P y = true → y ≠ o → d' < #(Finset.univ.filter fun i : Fin d ↦ o i ≠ y i) := by
  rw [isUniqueOneInCrossSectionsOfDim_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h y hyP hyne
    by_contra hle
    push Not at hle
    obtain ⟨L, hdim, hoL, hyL⟩ :=
      (CrossSection.exists_crossSection_dim_eq_and_mem_iff hd').mpr hle
    exact hyne (h L hdim hoL y hyL hyP)
  · intro h L hdim hoL y hyL hyP
    by_contra hyne
    have hgt := h y hyP hyne
    have hle : #(Finset.univ.filter fun i : Fin d ↦ o i ≠ y i) ≤ d' :=
      (CrossSection.exists_crossSection_dim_eq_and_mem_iff hd').mp ⟨L, hdim, hoL, hyL⟩
    omega

private lemma card_crossSection_neighbors_le {n d' : ℕ} (hd' : d' ≤ d) (x : Fin d → Fin n) :
    #(Finset.univ.filter fun z : Fin d → Fin n ↦
        z ≠ x ∧ #(Finset.univ.filter fun i : Fin d ↦ x i ≠ z i) ≤ d') ≤
      d.choose d' * (n ^ d' - 1) := by
  let Ssets : Finset (Finset (Fin d)) :=
    (Finset.univ : Finset (Fin d)).powersetCard (d - d')
  let secOf : Finset (Fin d) → CrossSection (fun _ : Fin d ↦ n) := fun S ↦
    ⟨S, fun i ↦ x i.1⟩
  have hsub :
      (Finset.univ.filter fun z : Fin d → Fin n ↦
          z ≠ x ∧ #(Finset.univ.filter fun i : Fin d ↦ x i ≠ z i) ≤ d') ⊆
        Ssets.biUnion fun S ↦ (secOf S).toFinset.erase x := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨L, hdim, hxL, hzL⟩ :=
      (CrossSection.exists_crossSection_dim_eq_and_mem_iff hd').mpr hz.2
    have hsum := L.dim_add_card_fixedDims
    have hcard : #L.fixedDims = d - d' := by omega
    refine Finset.mem_biUnion.mpr ⟨L.fixedDims, ?_, ?_⟩
    · simp [Ssets, hcard]
    · rw [Finset.mem_erase]
      refine ⟨hz.1, CrossSection.mem_toFinset.mpr (CrossSection.mem_iff.mpr fun i ↦ ?_)⟩
      exact (CrossSection.mem_iff.mp hzL i).trans (CrossSection.mem_iff.mp hxL i).symm
  have hS_card : #Ssets = d.choose d' := by
    simp only [Ssets, Finset.card_powersetCard, Finset.card_fin]; exact Nat.choose_symm hd'
  calc
    #(Finset.univ.filter fun z : Fin d → Fin n ↦
        z ≠ x ∧ #(Finset.univ.filter fun i : Fin d ↦ x i ≠ z i) ≤ d') ≤
        ∑ S ∈ Ssets, #((secOf S).toFinset.erase x) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ Ssets, (n ^ d' - 1) := by
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have hx_mem : x ∈ (secOf S).toFinset :=
        CrossSection.mem_toFinset.mpr (CrossSection.mem_iff.mpr fun _ ↦ rfl)
      have hdim : (secOf S).dim = d' := by
        have hScard : #S = d - d' := (Finset.mem_powersetCard.mp hS).2
        rw [CrossSection.dim_def]; dsimp only [secOf]; omega
      rw [Finset.card_erase_of_mem hx_mem, (secOf S).card_toFinset_unif, hdim]
    _ = d.choose d' * (n ^ d' - 1) := by rw [Finset.sum_const, hS_card, smul_eq_mul]

/-- Exact finite double-counting lower bound on `ssatUnif`: if `d' < d` and no `1`-entry of `P` is
the unique `1`-entry in every `d'`-dimensional cross section containing it, then
`n ^ d ≤ ssatUnif n P * (1 + d.choose d' * (n ^ d' - 1))` for every `n : ℕ`. -/
theorem le_mul_ssatUnif_of_not_exists_uniqueOne {P : ZeroOneMatrix l} {d' : ℕ}
    (hd' : d' < d) (hno : ¬ ∃ o, IsUniqueOneInCrossSectionsOfDim P d' o) (n : ℕ) :
    n ^ d ≤ ssatUnif n P * (1 + d.choose d' * (n ^ d' - 1)) := by
  obtain ⟨M, hM, hw⟩ := exists_isSemisaturating_weight_eq_ssat (fun _ : Fin d ↦ n) P
  rw [ssatUnif_def, ← hw]
  let ones : Finset (Fin d → Fin n) := Finset.univ.filter fun x ↦ M x = true
  let zeros : Finset (Fin d → Fin n) := Finset.univ.filter fun z ↦ M z = false
  have hpart : #ones + #zeros = n ^ d := by
    have h :=
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x : Fin d → Fin n ↦ M x = true)
    simpa [ones, zeros, Bool.not_eq_true] using h
  have hzeros_sub :
      zeros ⊆ ones.biUnion fun x ↦
        Finset.univ.filter fun z : Fin d → Fin n ↦
          z ≠ x ∧ #(Finset.univ.filter fun i : Fin d ↦ x i ≠ z i) ≤ d' := by
    intro z hz
    have hzM : M z = false := by simpa [zeros] using hz
    obtain ⟨o, hpm⟩ := hM.exists_potentiallyMatches hzM
    obtain ⟨-, hoP, φ, hφo, hφrest⟩ := potentiallyMatches_iff.mp hpm
    have hnot_uniq : ¬ IsUniqueOneInCrossSectionsOfDim P d' o := fun hu ↦ hno ⟨o, hu⟩
    rw [isUniqueOneInCrossSectionsOfDim_iff_card_ne hd'.le] at hnot_uniq
    push Not at hnot_uniq
    obtain ⟨y, hyP, hyne, hcard_le⟩ := hnot_uniq hoP
    let x : Fin d → Fin n := φ.applyPoint y
    have hxM : M x = true := hφrest y hyP hyne
    have hzx_ne : z ≠ x := by
      rw [← hφo]
      exact fun heq ↦ hyne (φ.applyPoint_injective heq.symm)
    have hdiff_eq :
        (Finset.univ.filter fun i : Fin d ↦ x i ≠ z i) =
          Finset.univ.filter fun i : Fin d ↦ o i ≠ y i := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, ← hφo, GridEmb.applyPoint_apply]
      exact ⟨fun h h' ↦ h (congrArg (φ i) h'.symm), fun h h' ↦ h ((φ i).injective h').symm⟩
    refine Finset.mem_biUnion.mpr ⟨x, ?_, ?_⟩
    · simp [ones, hxM]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hzx_ne, hdiff_eq ▸ hcard_le⟩
  have hzeros_card : #zeros ≤ #ones * (d.choose d' * (n ^ d' - 1)) := by
    calc
      #zeros ≤ #(ones.biUnion fun x ↦
          Finset.univ.filter fun z : Fin d → Fin n ↦
            z ≠ x ∧ #(Finset.univ.filter fun i : Fin d ↦ x i ≠ z i) ≤ d') :=
        Finset.card_le_card hzeros_sub
      _ ≤ ∑ x ∈ ones, #(Finset.univ.filter fun z : Fin d → Fin n ↦
            z ≠ x ∧ #(Finset.univ.filter fun i : Fin d ↦ x i ≠ z i) ≤ d') :=
        Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ ones, d.choose d' * (n ^ d' - 1) :=
        Finset.sum_le_sum fun x _ ↦ card_crossSection_neighbors_le hd'.le x
      _ = #ones * (d.choose d' * (n ^ d' - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
  rw [weight_def]
  change n ^ d ≤ #ones * (1 + d.choose d' * (n ^ d' - 1))
  calc
    n ^ d = #ones + #zeros := hpart.symm
    _ ≤ #ones + #ones * (d.choose d' * (n ^ d' - 1)) := Nat.add_le_add_left hzeros_card _
    _ = #ones * (1 + d.choose d' * (n ^ d' - 1)) := by rw [Nat.mul_add, Nat.mul_one]

/-- Cross-section isolation lower bound on semisaturation: if `d' < d` and a nonzero `d`-dimensional
0-1 matrix `P` has no `1`-entry that is the unique `1`-entry in every `d'`-dimensional cross
section of `P` containing it, then `ssat(n; P, d) = Ω(n^{d - d'})`, expressed via
`Asymptotics.IsBigO` as
`(fun n ↦ (n : ℝ) ^ (d - d')) =O[Filter.atTop] (fun n ↦ (ssatUnif n P : ℝ))`. -/
theorem pow_isBigO_ssatUnif {P : ZeroOneMatrix l} {d' : ℕ} (hd' : d' < d) (hP : IsNonzero P)
    (hno : ¬ ∃ o, IsUniqueOneInCrossSectionsOfDim P d' o) :
    (fun n : ℕ ↦ (n : ℝ) ^ (d - d')) =O[Filter.atTop] (fun n : ℕ ↦ (ssatUnif n P : ℝ)) := by
  obtain ⟨x₀, _⟩ := isNonzero_iff.mp hP
  have hl0 : 0 < l ⟨0, Nat.zero_lt_of_lt hd'⟩ := (x₀ ⟨0, Nat.zero_lt_of_lt hd'⟩).pos
  refine Asymptotics.IsBigO.of_bound ((1 + d.choose d' : ℕ) : ℝ) ?_
  refine Filter.eventually_atTop.mpr ⟨l ⟨0, Nat.zero_lt_of_lt hd'⟩, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hl0 hn
  have hpow_pos : 0 < n ^ d' := Nat.pow_pos hn_pos
  have hbase := le_mul_ssatUnif_of_not_exists_uniqueOne hd' hno n
  have hstep :
      1 + d.choose d' * (n ^ d' - 1) ≤ (1 + d.choose d') * n ^ d' := by
    calc
      1 + d.choose d' * (n ^ d' - 1) ≤ n ^ d' + d.choose d' * n ^ d' :=
        Nat.add_le_add hpow_pos (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = (1 + d.choose d') * n ^ d' := by rw [Nat.add_mul, Nat.one_mul]
  have hmul :
      n ^ (d - d') * n ^ d' ≤ ((1 + d.choose d') * ssatUnif n P) * n ^ d' := by
    calc
      n ^ (d - d') * n ^ d' = n ^ (d - d' + d') := (Nat.pow_add n (d - d') d').symm
      _ = n ^ d := by rw [Nat.sub_add_cancel hd'.le]
      _ ≤ ssatUnif n P * (1 + d.choose d' * (n ^ d' - 1)) := hbase
      _ ≤ ssatUnif n P * ((1 + d.choose d') * n ^ d') := Nat.mul_le_mul_left _ hstep
      _ = ((1 + d.choose d') * ssatUnif n P) * n ^ d' := by ring
  have hcancel : n ^ (d - d') ≤ (1 + d.choose d') * ssatUnif n P :=
    Nat.le_of_mul_le_mul_right hmul hpow_pos
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hcancel

/-- Intended-domain non-vacuity witness in dimension `d = 3`: the `2 × 2 × 2` all-ones pattern
`onesMatrix (fun _ : Fin 3 ↦ 2)` is nonzero and has no `1`-entry that is unique in every
`2`-dimensional cross section containing it, giving `ssat(n; P, 3) = Ω(n)`. -/
theorem exists_pow_isBigO_ssatUnif_dim_three :
    ∃ P : ZeroOneMatrix (fun _ : Fin 3 ↦ 2),
      IsNonzero P ∧ (¬ ∃ o, IsUniqueOneInCrossSectionsOfDim P 2 o) ∧
        ((fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (ssatUnif n P : ℝ))) := by
  let P : ZeroOneMatrix (fun _ : Fin 3 ↦ 2) := onesMatrix (fun _ : Fin 3 ↦ 2)
  have hnz : IsNonzero P := ⟨fun _ ↦ ⟨0, Nat.zero_lt_two⟩, rfl⟩
  have hno : ¬ ∃ o, IsUniqueOneInCrossSectionsOfDim P 2 o := by
    rintro ⟨o, ho⟩
    have hcard := (isUniqueOneInCrossSectionsOfDim_iff_card_ne (by decide : 2 ≤ 3)).mp ho
    let y : Fin 3 → Fin 2 := fun i ↦ if i = 0 then ⟨1 - (o 0 : ℕ), by omega⟩ else o i
    have hyne : y ≠ o := by
      intro heq
      have h0 : (y 0 : ℕ) = (o 0 : ℕ) := congrArg Fin.val (congrFun heq 0)
      have ho0 : (o 0 : ℕ) < 2 := (o 0).isLt
      simp only [y, ↓reduceIte] at h0
      omega
    have hgt := hcard.2 y rfl hyne
    have hsub : (Finset.univ.filter fun i : Fin 3 ↦ o i ≠ y i) ⊆ ({0} : Finset (Fin 3)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_singleton]
      by_contra hi0
      exact hi (by simp [y, hi0])
    have hle : #(Finset.univ.filter fun i : Fin 3 ↦ o i ≠ y i) ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
    omega
  refine ⟨P, hnz, hno, ?_⟩
  simpa using pow_isBigO_ssatUnif (by decide : 2 < 3) hnz hno

end CrossSectionIsolationLowerBound

end ZeroOneMatrix

end

end Papers.arxiv_2208_12682
