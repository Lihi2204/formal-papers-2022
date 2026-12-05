module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Local Max-Entropy and Free
   Energy Principles Solved by Belief Propagation", arXiv:2207.00841 (v1),
   https://arxiv.org/abs/2207.00841. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Papers.arxiv_2207_00841.SheafComplex

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Local Statistical Systems: Homology of Global Energy and Bethe–Kikuchi Homotopy

This module builds on `Papers.arxiv_2207_00841.SheafComplex` to prove the homological
characterization of global energy conservation and the combinatorial Bethe–Kikuchi homotopy:

1. **Global energy homology on intersection-closed hypergraphs**:
   `mem_homologyClass_iff_globalEnergy_eq` establishes that two `0`-chains
   `v, h \in C_0(K, \mathbb{R}^E)` lie in the same homology class `[h]` if and only if their
   global energies `H_\Omega` coincide on all global microstates.
2. **Zeta and Möbius transforms**: `zetaTransform`, `moebiusTransform`,
   `moebiusTransform_zetaTransform`, `zetaTransform_moebiusTransform`, and their dual transforms
   `zetaAdjoint` and `moebiusAdjoint` (`pairing0_zetaAdjoint_eq`, `pairing0_moebiusAdjoint_eq`).
3. **Bethe–Kikuchi overcounting and homotopy**: `betheKikuchiCoeff`
   (`sum_betheKikuchiCoeff_eq_one`), `betheKikuchiMul`, `globalEnergy_eq_sum_betheKikuchiCoeff`,
   the explicit linear flux homotopy `homotopyFlux` proving `lemma1_homotopy`
   `betheKikuchiMul_sub_moebius_eq_boundary_comp`, the dual homotopy `homotopyFluxAdjoint`
   (`betheKikuchiMul_sub_moebiusAdjoint_eq`), and mean-energy exactness on consistent densities
   `pairing0_betheKikuchiMul_zeta_eq`.

## Main declarations

* `Papers.arxiv_2207_00841.mem_homologyClass_iff_globalEnergy_eq`.
* `Papers.arxiv_2207_00841.zetaTransform`, `Papers.arxiv_2207_00841.moebiusTransform`,
  `Papers.arxiv_2207_00841.moebiusTransform_zetaTransform`,
  `Papers.arxiv_2207_00841.zetaTransform_moebiusTransform`,
  `Papers.arxiv_2207_00841.zetaAdjoint`, `Papers.arxiv_2207_00841.moebiusAdjoint`,
  `Papers.arxiv_2207_00841.pairing0_zetaAdjoint_eq`,
  `Papers.arxiv_2207_00841.pairing0_moebiusAdjoint_eq`.
* `Papers.arxiv_2207_00841.betheKikuchiCoeff`,
  `Papers.arxiv_2207_00841.sum_betheKikuchiCoeff_eq_one`,
  `Papers.arxiv_2207_00841.betheKikuchiMul`,
  `Papers.arxiv_2207_00841.globalEnergy_eq_sum_betheKikuchiCoeff`,
  `Papers.arxiv_2207_00841.homotopyFlux`, `Papers.arxiv_2207_00841.lemma1_homotopy`,
  `Papers.arxiv_2207_00841.betheKikuchiMul_sub_moebius_eq_boundary_comp`,
  `Papers.arxiv_2207_00841.homotopyFluxAdjoint`,
  `Papers.arxiv_2207_00841.betheKikuchiMul_sub_moebiusAdjoint_eq`,
  `Papers.arxiv_2207_00841.pairing0_betheKikuchiMul_zeta_eq`.

## Source correspondence

* `section1.tex`,
  `section3.tex`, in `arXiv:2207.00841v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_00841

private lemma dite_dec_congr' {P : Prop} {α : Type*} (d1 d2 : Decidable P)
    (t : P → α) (e : ¬ P → α) : @dite α P d1 t e = @dite α P d2 t e := by
  rw [Subsingleton.elim d1 d2]

private lemma sum_ite_le_Icc' {α M : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [Fintype α] [DecidableLE α] [AddCommMonoid M] (c a : α) (f : α → M) :
    (∑ b : α, if c ≤ b then (if b ≤ a then f b else 0) else 0) =
      ∑ b ∈ Finset.Icc c a, f b := by
  have h1 : (∑ b : α, if c ≤ b then (if b ≤ a then f b else 0) else 0) =
      ∑ b : α, if c ≤ b ∧ b ≤ a then f b else 0 :=
    Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp_all
  rw [h1, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext b; simp [Finset.mem_Icc]) fun _ _ ↦ rfl

private lemma sum_Icc_mu_left_real' {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [Fintype α] [DecidableEq α] [DecidableLE α] (c a : α) :
    (∑ b : α, if c ≤ b then (if b ≤ a then (IncidenceAlgebra.mu ℤ b a : ℝ) else 0) else 0) =
      if c = a then 1 else 0 := by
  rw [sum_ite_le_Icc']
  have hcast : ((∑ b ∈ Finset.Icc c a, IncidenceAlgebra.mu ℤ b a : ℤ) : ℝ) =
      if c = a then 1 else 0 := by
    rw [IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) c a]; split_ifs <;> simp
  simpa using hcast

private lemma sum_Icc_mu_right_real' {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [Fintype α] [DecidableEq α] [DecidableLE α] (c a : α) :
    (∑ b : α, if c ≤ b then (if b ≤ a then (IncidenceAlgebra.mu ℤ c b : ℝ) else 0) else 0) =
      if c = a then 1 else 0 := by
  rw [sum_ite_le_Icc']
  have hcast : ((∑ b ∈ Finset.Icc c a, IncidenceAlgebra.mu ℤ c b : ℤ) : ℝ) =
      if c = a then 1 else 0 := by
    rw [IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) c a]; split_ifs <;> simp
  simpa using hcast

private lemma sum_regionEdge_eq' {Ω : Type*} (K : Finset (Finset Ω)) [DecidableEq Ω]
    (F : RegionEdge K → ℝ) :
    (∑ e : RegionEdge K, F e) =
      ∑ a : K, ∑ b : K, if h : b.1 ⊂ a.1 then F ⟨(a, b), h⟩ else 0 := by
  have h1 : (∑ e : RegionEdge K, F e) =
      ∑ p ∈ (Finset.univ : Finset (K × K)).filter (fun p ↦ p.2.1 ⊂ p.1.1),
        if h : p.2.1 ⊂ p.1.1 then F ⟨p, h⟩ else 0 :=
    Finset.sum_bij (fun e _ ↦ e.1) (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ ↦ by
        split_ifs with h
        · rfl
        · exact absurd e.2 h)
  have h2 : (∑ p ∈ (Finset.univ : Finset (K × K)).filter (fun p ↦ p.2.1 ⊂ p.1.1),
        if h : p.2.1 ⊂ p.1.1 then F ⟨p, h⟩ else 0) =
      ∑ p : K × K, if h : p.2.1 ⊂ p.1.1 then F ⟨p, h⟩ else 0 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp_all
  rw [h1, h2, Fintype.sum_prod_type]

section GlobalEnergyHomology

variable {Ω : Type*} [DecidableEq Ω]

private def extZero {E : Ω → Type*} [∀ i, DecidableEq (E i)]
    {U : Finset Ω} (x₀ : RegionState E U) {b a : Finset Ω} (hba : b ⊆ a)
    (f : RegionState E b → ℝ) : RegionState E a → ℝ :=
  fun y ↦ if ∀ i : a, (hiU : i.1 ∈ U) → i.1 ∉ b → y i = x₀ ⟨i.1, hiU⟩
    then f (restrictState hba y) else 0

private lemma extZero_zero {E : Ω → Type*} [∀ i, DecidableEq (E i)]
    {U : Finset Ω} (x₀ : RegionState E U) {b a : Finset Ω} (hba : b ⊆ a) :
    extZero x₀ hba (0 : RegionState E b → ℝ) = 0 := by ext y; simp [extZero]

private lemma extZero_self {E : Ω → Type*} [∀ i, DecidableEq (E i)]
    {U : Finset Ω} (x₀ : RegionState E U) {a : Finset Ω} (h : a ⊆ a)
    (f : RegionState E a → ℝ) : extZero x₀ h f = f := by ext y; simp [extZero, restrictState_self]

private lemma extZero_smul {E : Ω → Type*} [∀ i, DecidableEq (E i)]
    {U : Finset Ω} (x₀ : RegionState E U) {b a : Finset Ω} (hba : b ⊆ a)
    (c : ℝ) (f : RegionState E b → ℝ) :
    extZero x₀ hba (c • f) = c • extZero x₀ hba f := by
  ext y; simp only [extZero, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma extZero_sum {E : Ω → Type*} [∀ i, DecidableEq (E i)]
    {U : Finset Ω} (x₀ : RegionState E U) {b a : Finset Ω} (hba : b ⊆ a)
    {ι : Type*} (s : Finset ι) (g : ι → RegionState E b → ℝ) :
    extZero x₀ hba (∑ i ∈ s, g i) = ∑ i ∈ s, extZero x₀ hba (g i) := by
  ext y; simp only [extZero, Finset.sum_apply]; split_ifs <;> simp

private lemma extZero_comp {E : Ω → Type*} [∀ i, DecidableEq (E i)]
    {U : Finset Ω} (x₀ : RegionState E U) {c b a : Finset Ω} (hcb : c ⊆ b) (hba : b ⊆ a)
    (f : RegionState E c → ℝ) :
    extZero x₀ hba (extZero x₀ hcb f) = extZero x₀ (hcb.trans hba) f := by
  ext y; simp only [extZero, restrictState_comp]
  by_cases h1 : ∀ i : a, (hiU : i.1 ∈ U) → i.1 ∉ b → y i = x₀ ⟨i.1, hiU⟩
  · rw [ite_eq_left h1]
    by_cases h2 : ∀ j : b, (hjU : j.1 ∈ U) → j.1 ∉ c →
        restrictState hba y j = x₀ ⟨j.1, hjU⟩
    · have h3 : ∀ i : a, (hiU : i.1 ∈ U) → i.1 ∉ c → y i = x₀ ⟨i.1, hiU⟩ := fun i hiU hic ↦ by
        by_cases hib : i.1 ∈ b
        · exact h2 ⟨i.1, hib⟩ hiU hic
        · exact h1 i hiU hib
      rw [ite_eq_left h2, ite_eq_left h3]
    · have h3 : ¬ (∀ i : a, (hiU : i.1 ∈ U) → i.1 ∉ c → y i = x₀ ⟨i.1, hiU⟩) :=
        fun h ↦ h2 (fun j hjU hjc ↦ h ⟨j.1, hba j.2⟩ hjU hjc)
      rw [ite_eq_right h2, ite_eq_right h3]
  · have h3 : ¬ (∀ i : a, (hiU : i.1 ∈ U) → i.1 ∉ c → y i = x₀ ⟨i.1, hiU⟩) :=
      fun h ↦ h1 (fun i hiU hib ↦ h i hiU (fun hic ↦ hib (hcb hic)))
    rw [ite_eq_right h1, ite_eq_right h3]

private lemma extZero_inter_marginalProj_of_le {E : Ω → Type*} [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] {U : Finset Ω} (x₀ : RegionState E U) {a b : Finset Ω}
    (hab : a ⊆ b) (f : RegionState E a → ℝ) :
    extZero x₀ Finset.inter_subset_left (marginalProj Finset.inter_subset_right f) =
      extZero x₀ hab f := by
  have hmarg : marginalProj (Finset.inter_subset_right : b ∩ a ⊆ a) f =
      fun w : RegionState E (b ∩ a) ↦
        f (fun i : a ↦ w ⟨i.1, Finset.mem_inter.mpr ⟨hab i.2, i.2⟩⟩) := by
    ext w; rw [marginalProj_apply]
    let w₀ : RegionState E a := fun i : a ↦ w ⟨i.1, Finset.mem_inter.mpr ⟨hab i.2, i.2⟩⟩
    rw [Finset.sum_eq_single w₀]
    · exact ite_eq_left (by ext j; rfl)
    · intro y _ hy
      exact ite_eq_right fun heq ↦
        hy (by ext i; exact congr_fun heq ⟨i.1, Finset.mem_inter.mpr ⟨hab i.2, i.2⟩⟩)
    · intro hnot; exact absurd (Finset.mem_univ w₀) hnot
  ext z; simp only [extZero, hmarg]
  by_cases hz1 : ∀ i : b, (hiU : i.1 ∈ U) → i.1 ∉ b ∩ a → z i = x₀ ⟨i.1, hiU⟩
  · have hz2 : ∀ i : b, (hiU : i.1 ∈ U) → i.1 ∉ a → z i = x₀ ⟨i.1, hiU⟩ :=
      fun i hiU hia ↦ hz1 i hiU (fun h ↦ hia (Finset.mem_inter.mp h).2)
    rw [ite_eq_left hz1, ite_eq_left hz2]; rfl
  · have hz2 : ¬ (∀ i : b, (hiU : i.1 ∈ U) → i.1 ∉ a → z i = x₀ ⟨i.1, hiU⟩) :=
      fun h ↦ hz1 (fun i hiU hba_i ↦ h i hiU (fun hia ↦ hba_i (Finset.mem_inter.mpr ⟨i.2, hia⟩)))
    rw [ite_eq_right hz1, ite_eq_right hz2]

private lemma marginalProj_extZero {E : Ω → Type*} [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] {U : Finset Ω} (x₀ : RegionState E U) {c d a : Finset Ω}
    (hca : c ⊆ a) (hda : d ⊆ a) (haU : a ⊆ U) (f : RegionState E d → ℝ) :
    marginalProj hca (extZero x₀ hda f) =
      extZero x₀ Finset.inter_subset_left (marginalProj Finset.inter_subset_right f) := by
  ext z; simp only [marginalProj_apply, extZero]
  split_ifs with hz
  · have hfilt1 :
        (∑ y : RegionState E a, if restrictState hca y = z then
          (if ∀ i : a, (hiU : i.1 ∈ U) → i.1 ∉ d → y i = x₀ ⟨i.1, hiU⟩
            then f (restrictState hda y) else 0) else 0) =
        ∑ y ∈ Finset.univ.filter (fun y : RegionState E a ↦
          restrictState hca y = z ∧
            ∀ i : a, (hiU : i.1 ∈ U) → i.1 ∉ d → y i = x₀ ⟨i.1, hiU⟩),
          f (restrictState hda y) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp_all
    have hfilt2 :
        (∑ w : RegionState E d,
          if restrictState Finset.inter_subset_right w =
            restrictState Finset.inter_subset_left z then f w else 0) =
        ∑ w ∈ Finset.univ.filter (fun w : RegionState E d ↦
          restrictState Finset.inter_subset_right w =
            restrictState Finset.inter_subset_left z), f w := by rw [Finset.sum_filter]
    refine hfilt1.trans (Eq.trans ?_ hfilt2.symm)
    refine Finset.sum_bij (fun y _ ↦ restrictState hda y) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      ext j; exact congr_fun hy.1 ⟨j.1, Finset.inter_subset_left j.2⟩
    · intro y₁ hy₁ y₂ hy₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      ext i; by_cases hid : i.1 ∈ d
      · exact congr_fun heq ⟨i.1, hid⟩
      · rw [hy₁.2 i (haU i.2) hid, hy₂.2 i (haU i.2) hid]
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨fun i ↦ if hid : i.1 ∈ d then w ⟨i.1, hid⟩ else x₀ ⟨i.1, haU i.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun i hiU hid ↦ dite_eq_right hid⟩
        ext i
        by_cases hid : i.1 ∈ d
        · change (if hid' : i.1 ∈ d then w ⟨i.1, hid'⟩ else x₀ ⟨i.1, haU (hca i.2)⟩) = _
          rw [dite_eq_left hid]; exact congr_fun hw ⟨i.1, Finset.mem_inter.mpr ⟨i.2, hid⟩⟩
        · change (if hid' : i.1 ∈ d then w ⟨i.1, hid'⟩ else x₀ ⟨i.1, haU (hca i.2)⟩) = _
          rw [dite_eq_right hid, hz i (haU (hca i.2)) (fun h ↦ hid (Finset.mem_inter.mp h).2)]
      · ext j; exact dite_eq_left j.2
  · simp only [not_forall] at hz
    obtain ⟨i₀, hi₀U, hi₀_inter, hi₀_ne⟩ := hz
    have hi₀_not_d : i₀.1 ∉ d := fun h ↦ hi₀_inter (Finset.mem_inter.mpr ⟨i₀.2, h⟩)
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with hyc hyd
    · exfalso; apply hi₀_ne
      calc z i₀ = restrictState hca y i₀ := by rw [hyc]
        _ = y ⟨i₀.1, hca i₀.2⟩ := rfl
        _ = x₀ ⟨i₀.1, hi₀U⟩ := hyd ⟨i₀.1, hca i₀.2⟩ hi₀U hi₀_not_d
    · rfl
    · rfl

private lemma sum_mu_inf_eq_zero_of_lt (K : Finset (Finset Ω)) (hK : IsIntersectionClosed K)
    {c a : K} (hca : c < a) (e : K) (hec : e ≤ c) :
    (∑ d : K, if d ≤ a ∧ (⟨c.1 ∩ d.1, hK c.1 c.2 d.1 d.2⟩ : K) = e then
      IncidenceAlgebra.mu ℤ d a else 0) = 0 := by
  let F : K → ℤ := fun e' ↦
    ∑ d : K, if d ≤ a ∧ (⟨c.1 ∩ d.1, hK c.1 c.2 d.1 d.2⟩ : K) = e' then
      IncidenceAlgebra.mu ℤ d a else 0
  have hsum_icc : ∀ e₀ : K, e₀ ≤ c → (∑ e' ∈ Finset.Icc e₀ c, F e') = 0 := by
    intro e₀ he₀c
    simp only [F]; rw [Finset.sum_comm]
    have hinner :
        (∑ d : K, ∑ e' ∈ Finset.Icc e₀ c,
          if d ≤ a ∧ (⟨c.1 ∩ d.1, hK c.1 c.2 d.1 d.2⟩ : K) = e' then
            IncidenceAlgebra.mu ℤ d a else 0) =
        ∑ d : K, if e₀ ≤ d then (if d ≤ a then IncidenceAlgebra.mu ℤ d a else 0) else 0 := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      let md : K := ⟨c.1 ∩ d.1, hK c.1 c.2 d.1 d.2⟩
      have hmem : md ∈ Finset.Icc e₀ c ↔ e₀ ≤ d := by
        rw [Finset.mem_Icc]
        have hsub : e₀ ≤ md ↔ e₀ ≤ d := by
          change e₀.1 ⊆ c.1 ∩ d.1 ↔ e₀.1 ⊆ d.1
          rw [Finset.subset_inter_iff]; exact and_iff_right he₀c
        rw [hsub]; exact and_iff_left Finset.inter_subset_left
      by_cases hda : d ≤ a <;> by_cases he₀d : e₀ ≤ d
      · rw [ite_eq_left he₀d, ite_eq_left hda, Finset.sum_eq_single md]
        · simp [md, hda]
        · intro e' _ he'; exact ite_eq_right fun (h : d ≤ a ∧ md = e') ↦ he' h.2.symm
        · intro hnot; exact absurd (hmem.mpr he₀d) hnot
      · rw [ite_eq_right he₀d]
        exact Finset.sum_eq_zero fun e' he' ↦
          ite_eq_right fun (h : d ≤ a ∧ md = e') ↦ he₀d (hmem.mp (h.2 ▸ he'))
      · rw [ite_eq_left he₀d, ite_eq_right hda]
        exact Finset.sum_eq_zero fun e' _ ↦ ite_eq_right fun (h : d ≤ a ∧ md = e') ↦ hda h.1
      · rw [ite_eq_right he₀d]
        exact Finset.sum_eq_zero fun e' _ ↦ ite_eq_right fun (h : d ≤ a ∧ md = e') ↦ hda h.1
    rw [hinner, sum_ite_le_Icc', IncidenceAlgebra.sum_Icc_mu_left e₀ a,
      ite_eq_right (ne_of_lt (lt_of_le_of_lt he₀c hca))]
  have hstrong : ∀ n : ℕ, ∀ e' : K, (he'c : e' ≤ c) → (c.1 \ e'.1).card = n → F e' = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro e' he'c hn
      have htot := hsum_icc e' he'c
      rw [← Finset.add_sum_erase (Finset.Icc e' c) F (Finset.left_mem_Icc.mpr he'c),
        Finset.Icc_erase_left] at htot
      have htail : (∑ x ∈ Finset.Ioc e' c, F x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_Ioc] at hx
        have hss : c.1 \ x.1 ⊂ c.1 \ e'.1 := by
          rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff (fun _ h ↦ h) hx.1.le)]
          obtain ⟨i, hi_x, hi_e⟩ := Finset.exists_of_ssubset hx.1
          exact ⟨i, Finset.mem_sdiff.mpr ⟨hx.2 hi_x, hi_e⟩, fun h ↦ (Finset.mem_sdiff.mp h).2 hi_x⟩
        exact ih (c.1 \ x.1).card (hn ▸ Finset.card_lt_card hss) x hx.2 rfl
      rw [htail, add_zero] at htot; exact htot
  exact hstrong (c.1 \ e.1).card e hec rfl

private lemma exists_biUnion_density_of_mem_consistentDensities
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (hK : IsIntersectionClosed K) {p : C0Dual K E} (hp : p ∈ consistentDensities K E) :
    ∃ P₀ : RegionState E (K.biUnion id) → ℝ,
      ∀ a : K, marginalProj (Finset.subset_biUnion_of_mem id a.2) P₀ = p a := by
  classical
  let U : Finset Ω := K.biUnion id
  have haU : ∀ a : K, a.1 ⊆ U := fun a ↦ Finset.subset_biUnion_of_mem id a.2
  let x₀ : RegionState E U := fun i ↦ Classical.arbitrary (E i.1)
  let q : C0Dual K E := fun a y ↦
    ∑ d : K, if hda : d.1 ⊆ a.1 then
      (IncidenceAlgebra.mu ℤ d a : ℝ) * extZero x₀ hda (p d) y else 0
  have hq_eq : ∀ a : K, q a = ∑ d : K, if hda : d.1 ⊆ a.1 then
      (IncidenceAlgebra.mu ℤ d a : ℝ) • extZero x₀ hda (p d) else 0 := fun a ↦ by
    ext y; simp only [q, Finset.sum_apply, dite_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  have hq_zero : ∀ a c : K, (hca : c < a) → marginalProj hca.le (q a) = 0 := by
    intro a c hca
    ext z; rw [hq_eq a, map_sum, Finset.sum_apply]
    have hterm : ∀ d : K,
        (marginalProj hca.le (if hda : d.1 ⊆ a.1 then
          (IncidenceAlgebra.mu ℤ d a : ℝ) • extZero x₀ hda (p d) else 0)) z =
        ∑ e : K, if hec : e ≤ c then
          (if d ≤ a ∧ (⟨c.1 ∩ d.1, hK c.1 c.2 d.1 d.2⟩ : K) = e then
            (IncidenceAlgebra.mu ℤ d a : ℝ) else 0) * extZero x₀ hec (p e) z else 0 := by
      intro d
      let md : K := ⟨c.1 ∩ d.1, hK c.1 c.2 d.1 d.2⟩
      have hmdc : md ≤ c := Finset.inter_subset_left
      have hrhs :
          (∑ e : K, if hec : e ≤ c then
            (if d ≤ a ∧ md = e then (IncidenceAlgebra.mu ℤ d a : ℝ) else 0) *
              extZero x₀ hec (p e) z else 0) =
          if d ≤ a then (IncidenceAlgebra.mu ℤ d a : ℝ) * extZero x₀ hmdc (p md) z else 0 := by
        rw [Finset.sum_eq_single md]
        · simp [hmdc, md]
        · intro e _ hemd; by_cases hec : e ≤ c <;> simp [hec, hemd.symm]
        · intro hnot; exact absurd (Finset.mem_univ md) hnot
      rw [hrhs]
      by_cases hda : d.1 ⊆ a.1
      · have hda' : d ≤ a := hda
        have hmarg_eq : marginalProj (Finset.inter_subset_right : c.1 ∩ d.1 ⊆ d.1) (p d) = p md :=
          consistentDensities_marginal_eq K E hp (a := d) (b := md) Finset.inter_subset_right
        rw [dite_eq_left hda, ite_eq_left hda', map_smul,
          marginalProj_extZero x₀ hca.le hda (haU a), hmarg_eq]; rfl
      · have hda' : ¬ (d ≤ a) := hda
        rw [dite_eq_right hda, ite_eq_right hda', map_zero, Pi.zero_apply]
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hec : e ≤ c
    · simp only [hec, ↓reduceDIte, ← Finset.sum_mul]
      have hcast :
          ((∑ d : K, if d ≤ a ∧ (⟨c.1 ∩ d.1, hK c.1 c.2 d.1 d.2⟩ : K) = e then
            IncidenceAlgebra.mu ℤ d a else 0 : ℤ) : ℝ) = 0 := by
        rw [sum_mu_inf_eq_zero_of_lt K hK hca e hec, Int.cast_zero]
      have hmu0 :
          (∑ d : K, if d ≤ a ∧ (⟨c.1 ∩ d.1, hK c.1 c.2 d.1 d.2⟩ : K) = e then
            (IncidenceAlgebra.mu ℤ d a : ℝ) else 0) = 0 := by
        simpa [apply_ite (Int.cast : ℤ → ℝ)] using hcast
      rw [hmu0, zero_mul]
    · simp [hec]
  let P₀ : RegionState E U → ℝ := ∑ a : K, extZero x₀ (haU a) (q a)
  refine ⟨P₀, fun b ↦ ?_⟩
  simp only [P₀, map_sum]
  have hstep1 :
      (∑ a : K, marginalProj (haU b) (extZero x₀ (haU a) (q a))) =
      ∑ a : K, if hab : a ≤ b then extZero x₀ hab (q a) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [marginalProj_extZero x₀ (haU b) (haU a) (fun _ hx ↦ hx)]
    let ma : K := ⟨b.1 ∩ a.1, hK b.1 b.2 a.1 a.2⟩
    by_cases hab : a ≤ b
    · rw [dite_eq_left hab]; exact extZero_inter_marginalProj_of_le x₀ hab (q a)
    · rw [dite_eq_right hab]
      have hlt : ma < a := lt_of_le_of_ne Finset.inter_subset_right fun hma ↦
        hab (by change a.1 ⊆ b.1; rw [← Subtype.ext_iff.mp hma]; exact Finset.inter_subset_left)
      rw [hq_zero a ma hlt]; exact extZero_zero x₀ Finset.inter_subset_left
  rw [hstep1]
  have hstep2 :
      (∑ a : K, if hab : a ≤ b then extZero x₀ hab (q a) else 0) =
      ∑ a : K, ∑ d : K, if hab : a ≤ b then
        (if hda : d ≤ a then (IncidenceAlgebra.mu ℤ d a : ℝ) •
          extZero x₀ (hda.trans hab) (p d) else 0) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hab : a ≤ b
    · rw [dite_eq_left hab, hq_eq a, extZero_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hda : d ≤ a
      · have hda' : d.1 ⊆ a.1 := hda
        rw [dite_eq_left hda', dite_eq_left hab, dite_eq_left hda, extZero_smul, extZero_comp]
      · have hda' : ¬ (d.1 ⊆ a.1) := hda
        rw [dite_eq_right hda', dite_eq_left hab, dite_eq_right hda, extZero_zero]
    · ext z; rw [dite_eq_right hab]; simp [hab]
  rw [hstep2, Finset.sum_comm, Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single b]
    · simp [IncidenceAlgebra.mu_self, extZero_self]
    · intro a _ hab'
      split_ifs with hab hba
      · exact absurd (le_antisymm hab hba) hab'
      · rfl
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ b) hnot
  · intro d _ hdb'
    by_cases hdb : d ≤ b
    · have hsum_icc :
          (∑ a : K, if hab : a ≤ b then
            (if hda : d ≤ a then (IncidenceAlgebra.mu ℤ d a : ℝ) •
              extZero x₀ (hda.trans hab) (p d) else 0) else 0) =
          (∑ a : K, if d ≤ a then (if a ≤ b then (IncidenceAlgebra.mu ℤ d a : ℝ) else 0) else 0) •
            extZero x₀ hdb (p d) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun a _ ↦ by
          by_cases hab : a ≤ b <;> by_cases hda : d ≤ a <;> simp [hab, hda]
      rw [hsum_icc, sum_Icc_mu_right_real' d b, ite_eq_right hdb', zero_smul]
    · exact Finset.sum_eq_zero fun a _ ↦ by
        split_ifs with hab hda
        · exact absurd (hda.trans hab) hdb
        · rfl
        · rfl
  · intro hnot; exact absurd (Finset.mem_univ b) hnot

/-- Global energy conservation characterizes homology classes on intersection-closed hypergraphs:
`v \in [h]` if and only if `\sum_{a \in K} v_a(x|_a) = \sum_{a \in K} h_a(x|_a)` for every
global microstate `x`. -/
theorem mem_homologyClass_iff_globalEnergy_eq (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Finite (E i)] [∀ i, Nonempty (E i)] (hK : IsIntersectionClosed K)
    (h v : C0 K E) :
    v ∈ homologyClass K E h ↔ globalEnergy K E v = globalEnergy K E h := by
  classical
  let _ : ∀ i, Fintype (E i) := fun i ↦ Fintype.ofFinite (E i)
  constructor
  · rintro ⟨φ, rfl⟩
    ext x; rw [globalEnergy_add, Pi.add_apply, globalEnergy_boundary_eq_zero, add_zero]
  · intro hv
    rw [mem_homologyClass_iff]
    have hdiff : v - h ∈ LinearMap.range (boundary K E) := by
      rw [mem_range_boundary_iff_forall_pairing0_eq_zero]
      intro p hp
      obtain ⟨P₀, hP₀_marg⟩ := exists_biUnion_density_of_mem_consistentDensities K E hK hp
      let U : Finset Ω := K.biUnion id
      let x₀ : (i : Ω) → E i := fun i ↦ Classical.arbitrary (E i)
      let embedU : RegionState E U → (i : Ω) → E i :=
        fun z i ↦ if hiU : i ∈ U then z ⟨i, hiU⟩ else x₀ i
      rw [pairing0_apply]
      calc
        (∑ a : K, ∑ x_a : RegionState E a.1, p a x_a * (v - h) a x_a)
            = ∑ a : K, ∑ x_a : RegionState E a.1,
                marginalProj (Finset.subset_biUnion_of_mem id a.2) P₀ x_a * (v - h) a x_a :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x_a _ ↦ by rw [hP₀_marg a]
        _ = ∑ a : K, ∑ z : RegionState E U,
              P₀ z * (v - h) a (restrictState (Finset.subset_biUnion_of_mem id a.2) z) :=
              Finset.sum_congr rfl fun a _ ↦ by
                simpa [extendObservable_apply] using
                  sum_marginalProj_mul_eq (Finset.subset_biUnion_of_mem id a.2) P₀ ((v - h) a)
        _ = ∑ z : RegionState E U, P₀ z * globalEnergy K E (v - h) (embedU z) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [globalEnergy_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hres : restrictGlobal (embedU z) a.1 =
                  restrictState (Finset.subset_biUnion_of_mem id a.2) z := by
                ext i; exact dite_eq_left (Finset.subset_biUnion_of_mem id a.2 i.2)
              rw [hres]
        _ = 0 := Finset.sum_eq_zero fun z _ ↦ by
              rw [globalEnergy_sub, hv, sub_self, Pi.zero_apply, mul_zero]
    obtain ⟨φ, hφ⟩ := hdiff
    exact ⟨φ, eq_add_of_sub_eq' hφ.symm⟩

end GlobalEnergyHomology

section ZetaAndMoebius

variable {Ω : Type*}

private lemma sum_dite_subset_cancel [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (w : K → K → K → ℝ)
    (hw_self : w = (fun _ b a ↦ (IncidenceAlgebra.mu ℤ b a : ℝ)) ∨
      w = (fun c b _ ↦ (IncidenceAlgebra.mu ℤ c b : ℝ)))
    (H : C0 K E) (a : K) (x_a : RegionState E a.1) :
    (∑ b : K, if hba : b.1 ⊆ a.1 then
      ∑ c : K, if hcb : c.1 ⊆ b.1 then
        w c b a * H c (restrictState hcb (restrictState hba x_a)) else 0 else 0) = H a x_a := by
  have hpull : ∀ b : K,
      (if hba : b.1 ⊆ a.1 then ∑ c : K, if hcb : c.1 ⊆ b.1 then
        w c b a * H c (restrictState hcb (restrictState hba x_a)) else 0 else 0) =
      ∑ c : K, if hba : b.1 ⊆ a.1 then (if hcb : c.1 ⊆ b.1 then
        w c b a * H c (restrictState (hcb.trans hba) x_a) else 0) else 0 := fun b ↦ by
    by_cases hba : b.1 ⊆ a.1 <;> simp [hba, restrictState_comp]
  simp_rw [hpull]; rw [Finset.sum_comm, Finset.sum_eq_single a]
  · have ha_sum :
        (∑ b : K, if hba : b.1 ⊆ a.1 then (if hab : a.1 ⊆ b.1 then
          w a b a * H a (restrictState (hab.trans hba) x_a) else 0) else 0) =
        (∑ b : K, if a ≤ b then (if b ≤ a then w a b a else 0) else 0) * H a x_a := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by
        by_cases hba : b ≤ a <;> by_cases hab : a ≤ b <;> simp [hba, hab, restrictState_self]
    rw [ha_sum]
    rcases hw_self with rfl | rfl
    · rw [sum_Icc_mu_left_real' a a, ite_eq_left rfl, one_mul]
    · rw [sum_Icc_mu_right_real' a a, ite_eq_left rfl, one_mul]
  · intro c _ hca_ne
    by_cases hca : c.1 ⊆ a.1
    · have hc_sum :
          (∑ b : K, if hba : b.1 ⊆ a.1 then (if hcb : c.1 ⊆ b.1 then
            w c b a * H c (restrictState (hcb.trans hba) x_a) else 0) else 0) =
          (∑ b : K, if c ≤ b then (if b ≤ a then w c b a else 0) else 0) *
            H c (restrictState hca x_a) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ ↦ by
          by_cases hba : b ≤ a <;> by_cases hcb : c ≤ b <;> simp [hba, hcb]
      rw [hc_sum]
      rcases hw_self with rfl | rfl
      · rw [sum_Icc_mu_left_real' c a, ite_eq_right hca_ne, zero_mul]
      · rw [sum_Icc_mu_right_real' c a, ite_eq_right hca_ne, zero_mul]
    · exact Finset.sum_eq_zero fun b _ ↦ by
        split_ifs with hba hcb
        · exact absurd (hcb.trans hba) hca
        · rfl
        · rfl
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Zeta transform `\zeta : C_0(K, \mathbb{R}^E) \xrightarrow{\sim} C_0(K, \mathbb{R}^E)`,
given by `(\zeta h)_a(x_a) = \sum_{b \subseteq a} h_b(x_{a|b})`. -/
noncomputable def zetaTransform (K : Finset (Finset Ω)) (E : Ω → Type*) :
    C0 K E ≃ₗ[ℝ] C0 K E where
  toFun h a x_a :=
    let : DecidableEq Ω := Classical.decEq Ω
    ∑ b : K, if hba : b.1 ⊆ a.1 then h b (restrictState hba x_a) else 0
  map_add' h₁ h₂ := by
    classical
    ext a x_a
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by by_cases hba : b.1 ⊆ a.1 <;> simp [hba]
  map_smul' r h := by
    classical
    ext a x_a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by by_cases hba : b.1 ⊆ a.1 <;> simp [hba]
  invFun H a x_a :=
    let : DecidableEq Ω := Classical.decEq Ω
    ∑ b : K, if hba : b.1 ⊆ a.1 then
      (IncidenceAlgebra.mu ℤ b a : ℝ) * H b (restrictState hba x_a) else 0
  left_inv h := by
    classical
    ext a x_a
    have hc := sum_dite_subset_cancel K E (fun _ b a ↦ (IncidenceAlgebra.mu ℤ b a : ℝ))
      (Or.inl rfl) h a x_a
    refine Eq.trans ?_ hc
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hba : b.1 ⊆ a.1
    · rw [dite_eq_left hba, dite_eq_left hba, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by by_cases hcb : c.1 ⊆ b.1 <;> simp [hcb]
    · rw [dite_eq_right hba, dite_eq_right hba]
  right_inv H := by
    classical
    ext a x_a
    have hc := sum_dite_subset_cancel K E (fun c b _ ↦ (IncidenceAlgebra.mu ℤ c b : ℝ))
      (Or.inr rfl) H a x_a
    refine Eq.trans ?_ hc
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hba : b.1 ⊆ a.1 <;> simp [hba]

@[simp, grind =]
theorem zetaTransform_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (h : C0 K E) (a : K) (x_a : RegionState E a.1) :
    zetaTransform K E h a x_a =
      ∑ b : K, if hba : b.1 ⊆ a.1 then h b (restrictState hba x_a) else 0 :=
  Finset.sum_congr rfl fun _ _ ↦ dite_dec_congr' _ _ _ _

/-- Möbius transform
`\mu = \zeta^{-1} : C_0(K, \mathbb{R}^E) \xrightarrow{\sim} C_0(K, \mathbb{R}^E)`,
given by `(\mu H)_a(x_a) = \sum_{b \subseteq a} \mu_{b \to a} H_b(x_{a|b})`. -/
noncomputable def moebiusTransform [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    C0 K E ≃ₗ[ℝ] C0 K E where
  toFun H a x_a :=
    ∑ b : K, if hba : b.1 ⊆ a.1 then
      (IncidenceAlgebra.mu ℤ b a : ℝ) * H b (restrictState hba x_a) else 0
  map_add' H₁ H₂ := by
    ext a x_a; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp [mul_add]
  map_smul' r H := by
    ext a x_a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp [mul_left_comm]
  invFun h := zetaTransform K E h
  left_inv H := by
    ext a x_a; dsimp only; rw [zetaTransform_apply]
    exact sum_dite_subset_cancel K E (fun c b _ ↦ (IncidenceAlgebra.mu ℤ c b : ℝ))
      (Or.inr rfl) H a x_a
  right_inv h := by
    ext a x_a; dsimp only
    have hc := sum_dite_subset_cancel K E (fun _ b a ↦ (IncidenceAlgebra.mu ℤ b a : ℝ))
      (Or.inl rfl) h a x_a
    refine Eq.trans ?_ hc; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hba : b.1 ⊆ a.1
    · rw [dite_eq_left hba, dite_eq_left hba, zetaTransform_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by by_cases hcb : c.1 ⊆ b.1 <;> simp [hcb]
    · rw [dite_eq_right hba, dite_eq_right hba]

@[simp, grind =]
theorem moebiusTransform_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (H : C0 K E) (a : K) (x_a : RegionState E a.1) :
    moebiusTransform K E H a x_a =
      ∑ b : K, if hba : b.1 ⊆ a.1 then
        (IncidenceAlgebra.mu ℤ b a : ℝ) * H b (restrictState hba x_a) else 0 := rfl

@[simp]
theorem moebiusTransform_zetaTransform [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) (h : C0 K E) :
    moebiusTransform K E (zetaTransform K E h) = h := (moebiusTransform K E).right_inv h

@[simp]
theorem zetaTransform_moebiusTransform [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) (H : C0 K E) :
    zetaTransform K E (moebiusTransform K E H) = H := (moebiusTransform K E).left_inv H

@[simp]
theorem zetaTransform_symm_eq [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*) :
    (zetaTransform K E).symm = moebiusTransform K E :=
  LinearEquiv.ext fun H ↦ (zetaTransform K E).injective (by simp)

private lemma pairing0_upperSum_eq [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (w : K → K → ℝ) (p : C0Dual K E) (h : C0 K E) :
    pairing0 K E (fun b x_b ↦ ∑ a : K, if hba : b.1 ⊆ a.1 then
      w b a * marginalProj hba (p a) x_b else 0) h =
    pairing0 K E p (fun a x_a ↦ ∑ b : K, if hba : b.1 ⊆ a.1 then
      w b a * h b (restrictState hba x_a) else 0) := by
  classical
  simp only [pairing0_apply]
  have h1 :
      (∑ b : K, ∑ x_b : RegionState E b.1,
        (∑ a : K, if hba : b.1 ⊆ a.1 then w b a * marginalProj hba (p a) x_b else 0) * h b x_b) =
      ∑ b : K, ∑ a : K, if hba : b.1 ⊆ a.1 then
        w b a * (∑ x_b : RegionState E b.1, marginalProj hba (p a) x_b * h b x_b) else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with hba
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x_b _ ↦ by ring
    · simp
  rw [h1, Finset.sum_comm]
  have h2 :
      (∑ a : K, ∑ b : K, if hba : b.1 ⊆ a.1 then
        w b a * (∑ x_b : RegionState E b.1, marginalProj hba (p a) x_b * h b x_b) else 0) =
      ∑ a : K, ∑ b : K, if hba : b.1 ⊆ a.1 then
        w b a * (∑ x_a : RegionState E a.1, p a x_a * h b (restrictState hba x_a)) else 0 :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      split_ifs with hba
      · congr 1; simpa [extendObservable_apply] using sum_marginalProj_mul_eq hba (p a) (h b)
      · rfl
  rw [h2]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hp : ∀ b : K, (if hba : b.1 ⊆ a.1 then
      w b a * ∑ x_a : RegionState E a.1, p a x_a * h b (restrictState hba x_a) else 0) =
      ∑ x_a : RegionState E a.1, if hba : b.1 ⊆ a.1 then
        p a x_a * (w b a * h b (restrictState hba x_a)) else 0 := fun b ↦ by
    split_ifs with hba
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x_a _ ↦ by ring
    · simp
  simp_rw [hp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x_a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp

private lemma zetaAdjoint_left_inv_aux [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) :
    (fun b x_b ↦ ∑ a : K, if hba : b.1 ⊆ a.1 then
      (IncidenceAlgebra.mu ℤ b a : ℝ) * marginalProj hba
        (fun x' ↦ ∑ a' : K, if hba' : a.1 ⊆ a'.1 then marginalProj hba' (p a') x' else 0) x_b
      else 0) = p := by
  refine sub_eq_zero.mp (eq_zero_of_forall_pairing0_eq_zero K E fun h ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  let p' : C0Dual K E := fun a x' ↦
    ∑ a' : K, if hba' : a.1 ⊆ a'.1 then marginalProj hba' (p a') x' else 0
  have h1 := pairing0_upperSum_eq K E (fun b a ↦ (IncidenceAlgebra.mu ℤ b a : ℝ)) p' h
  have h2 := pairing0_upperSum_eq K E (fun _ _ ↦ 1) p (moebiusTransform K E h)
  have hp' : (fun b x_b ↦ ∑ a : K, if hba : b.1 ⊆ a.1 then
      1 * marginalProj hba (p a) x_b else 0) = p' := by
    ext b x_b; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  have hzeta : (fun a x_a ↦ ∑ b : K, if hba : b.1 ⊆ a.1 then
      1 * moebiusTransform K E h b (restrictState hba x_a) else 0) =
      zetaTransform K E (moebiusTransform K E h) := by
    ext a x_a; rw [zetaTransform_apply]; exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  rw [hp', hzeta, zetaTransform_moebiusTransform] at h2; exact h1.trans h2

private lemma zetaAdjoint_right_inv_aux [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (q : C0Dual K E) :
    (fun b x_b ↦ ∑ a : K, if hba : b.1 ⊆ a.1 then
      marginalProj hba (fun x' ↦ ∑ a' : K, if hba' : a.1 ⊆ a'.1 then
        (IncidenceAlgebra.mu ℤ a a' : ℝ) * marginalProj hba' (q a') x' else 0) x_b
      else 0) = q := by
  refine sub_eq_zero.mp (eq_zero_of_forall_pairing0_eq_zero K E fun h ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  let q' : C0Dual K E := fun a x' ↦
    ∑ a' : K, if hba' : a.1 ⊆ a'.1 then
      (IncidenceAlgebra.mu ℤ a a' : ℝ) * marginalProj hba' (q a') x' else 0
  have h1 := pairing0_upperSum_eq K E (fun _ _ ↦ 1) q' h
  have h2 := pairing0_upperSum_eq K E (fun b a ↦ (IncidenceAlgebra.mu ℤ b a : ℝ)) q
    (zetaTransform K E h)
  have h1a : (fun (b : K) x_b ↦ ∑ a : K, if hba : b.1 ⊆ a.1 then
      marginalProj hba (q' a) x_b else 0) =
      fun (b : K) x_b ↦ ∑ a : K, if hba : b.1 ⊆ a.1 then
        1 * marginalProj hba (q' a) x_b else 0 := by
    ext b x_b; exact Finset.sum_congr rfl fun a _ ↦ by by_cases hba : b.1 ⊆ a.1 <;> simp [hba]
  have h1b : (fun (a : K) x_a ↦ ∑ b : K, if hba : b.1 ⊆ a.1 then
      1 * h b (restrictState hba x_a) else 0) = zetaTransform K E h := by
    ext a x_a; rw [zetaTransform_apply]; exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  have h2a : (fun (b : K) x_b ↦ ∑ a : K, if hba : b.1 ⊆ a.1 then
      (IncidenceAlgebra.mu ℤ b a : ℝ) * marginalProj hba (q a) x_b else 0) = q' := rfl
  have h2b : (fun (a : K) x_a ↦ ∑ b : K, if hba : b.1 ⊆ a.1 then
      (IncidenceAlgebra.mu ℤ b a : ℝ) * zetaTransform K E h b (restrictState hba x_a) else 0) =
      moebiusTransform K E (zetaTransform K E h) := rfl
  rw [h1a, h1, h1b, ← h2a, h2, h2b, moebiusTransform_zetaTransform]

/-- Adjoint zeta transform
`\zeta^* : C_0(K, \mathbb{R}^E)^* \xrightarrow{\sim} C_0(K, \mathbb{R}^E)^*`,
given by `(\zeta^* p)_b = \sum_{a \supseteq b} \pi_*^{a \to b} p_a`. -/
noncomputable def zetaAdjoint (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] : C0Dual K E ≃ₗ[ℝ] C0Dual K E where
  toFun p b x_b :=
    let : DecidableEq Ω := Classical.decEq Ω
    ∑ a : K, if hba : b.1 ⊆ a.1 then marginalProj hba (p a) x_b else 0
  map_add' p₁ p₂ := by
    classical
    ext b x_b
    simp only [Pi.add_apply, map_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases hba : b.1 ⊆ a.1 <;> simp [hba]
  map_smul' r p := by
    classical
    ext b x_b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases hba : b.1 ⊆ a.1 <;> simp [hba]
  invFun q b x_b :=
    let : DecidableEq Ω := Classical.decEq Ω
    ∑ a : K, if hba : b.1 ⊆ a.1 then
      (IncidenceAlgebra.mu ℤ b a : ℝ) * marginalProj hba (q a) x_b else 0
  left_inv p := by
    classical
    refine Eq.trans ?_ (zetaAdjoint_left_inv_aux K E p)
    ext b x_b
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases hba : b.1 ⊆ a.1 <;> simp [hba]
  right_inv q := by
    classical
    refine Eq.trans ?_ (zetaAdjoint_right_inv_aux K E q)
    ext b x_b
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases hba : b.1 ⊆ a.1 <;> simp [hba]

@[simp, grind =]
theorem zetaAdjoint_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) (b : K) (x_b : RegionState E b.1) :
    zetaAdjoint K E p b x_b =
      ∑ a : K, if hba : b.1 ⊆ a.1 then marginalProj hba (p a) x_b else 0 :=
  Finset.sum_congr rfl fun _ _ ↦ dite_dec_congr' _ _ _ _

/-- Adjoint Möbius transform `\mu^* = (\zeta^*)^{-1} : C_0(K, \mathbb{R}^E)^* \xrightarrow{\sim}
C_0(K, \mathbb{R}^E)^*`. -/
noncomputable def moebiusAdjoint [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] : C0Dual K E ≃ₗ[ℝ] C0Dual K E where
  toFun q b x_b :=
    ∑ a : K, if hba : b.1 ⊆ a.1 then
      (IncidenceAlgebra.mu ℤ b a : ℝ) * marginalProj hba (q a) x_b else 0
  map_add' q₁ q₂ := by
    ext b x_b; simp only [Pi.add_apply, map_add]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp [mul_add]
  map_smul' r q := by
    ext b x_b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp [mul_left_comm]
  invFun p := zetaAdjoint K E p
  left_inv q := by
    refine Eq.trans ?_ (zetaAdjoint_right_inv_aux K E q)
    ext b x_b; dsimp only; exact zetaAdjoint_apply K E _ b x_b
  right_inv p := by
    refine Eq.trans ?_ (zetaAdjoint_left_inv_aux K E p)
    ext b x_b; dsimp only
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with hba
    · exact congr_arg _ (congr_fun
        (congr_arg (marginalProj hba) (funext fun x' ↦ zetaAdjoint_apply K E p a x')) x_b)
    · rfl

@[simp, grind =]
theorem moebiusAdjoint_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (q : C0Dual K E) (b : K) (x_b : RegionState E b.1) :
    moebiusAdjoint K E q b x_b =
      ∑ a : K, if hba : b.1 ⊆ a.1 then
        (IncidenceAlgebra.mu ℤ b a : ℝ) * marginalProj hba (q a) x_b else 0 := rfl

/-- Adjointness of `zetaAdjoint` and `zetaTransform` under `pairing0`. -/
theorem pairing0_zetaAdjoint_eq (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) (h : C0 K E) :
    pairing0 K E (zetaAdjoint K E p) h = pairing0 K E p (zetaTransform K E h) := by
  classical
  have hp : zetaAdjoint K E p = fun b x_b ↦ ∑ a : K, if hba : b.1 ⊆ a.1 then
      1 * marginalProj hba (p a) x_b else 0 := by
    ext b x_b; rw [zetaAdjoint_apply]; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  have hh : (fun a x_a ↦ ∑ b : K, if hba : b.1 ⊆ a.1 then
      1 * h b (restrictState hba x_a) else 0) = zetaTransform K E h := by
    ext a x_a; rw [zetaTransform_apply]; exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  rw [hp, pairing0_upperSum_eq, hh]

/-- Adjointness of `moebiusAdjoint` and `moebiusTransform` under `pairing0`. -/
theorem pairing0_moebiusAdjoint_eq [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (q : C0Dual K E) (h : C0 K E) :
    pairing0 K E (moebiusAdjoint K E q) h = pairing0 K E q (moebiusTransform K E h) :=
  pairing0_upperSum_eq K E (fun b a ↦ (IncidenceAlgebra.mu ℤ b a : ℝ)) q h

@[simp]
theorem moebiusAdjoint_zetaAdjoint [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) :
    moebiusAdjoint K E (zetaAdjoint K E p) = p := (moebiusAdjoint K E).right_inv p

@[simp]
theorem zetaAdjoint_moebiusAdjoint [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (q : C0Dual K E) :
    zetaAdjoint K E (moebiusAdjoint K E q) = q := (moebiusAdjoint K E).left_inv q

@[simp]
theorem zetaAdjoint_symm_eq [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] : (zetaAdjoint K E).symm = moebiusAdjoint K E :=
  LinearEquiv.ext fun q ↦ (zetaAdjoint K E).injective (by simp)

/-- Bethe–Kikuchi overcounting coefficients `c_b = \sum_{a \supseteq b} \mu_{b \to a}`. -/
def betheKikuchiCoeff [DecidableEq Ω] (K : Finset (Finset Ω)) (b : K) : ℤ :=
  ∑ a : K, if b ≤ a then IncidenceAlgebra.mu ℤ b a else 0

theorem betheKikuchiCoeff_def [DecidableEq Ω] (K : Finset (Finset Ω)) (b : K) :
    betheKikuchiCoeff K b = ∑ a : K, if b ≤ a then IncidenceAlgebra.mu ℤ b a else 0 := rfl

/-- Inclusion–exclusion identity for Bethe–Kikuchi coefficients:
`\sum_{a \supseteq b} c_a = 1` for every `b \in K`. -/
theorem sum_betheKikuchiCoeff_eq_one [DecidableEq Ω] (K : Finset (Finset Ω)) (b : K) :
    (∑ a : K, if b ≤ a then betheKikuchiCoeff K a else 0) = 1 := by
  simp only [betheKikuchiCoeff_def]
  have hpull : ∀ a : K,
      (if b ≤ a then ∑ c : K, if a ≤ c then IncidenceAlgebra.mu ℤ a c else 0 else 0) =
      ∑ c : K, if b ≤ a then (if a ≤ c then IncidenceAlgebra.mu ℤ a c else 0) else 0 :=
    fun a ↦ by split_ifs <;> simp
  simp_rw [hpull]; rw [Finset.sum_comm]
  have hinner :
      (∑ c : K, ∑ a : K, if b ≤ a then (if a ≤ c then IncidenceAlgebra.mu ℤ a c else 0) else 0) =
      ∑ c : K, if b = c then 1 else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hbc : b ≤ c
    · rw [sum_ite_le_Icc' b c (fun a ↦ IncidenceAlgebra.mu ℤ a c),
        IncidenceAlgebra.sum_Icc_mu_left b c]
    · have hne : b ≠ c := fun h ↦ hbc (le_of_eq h)
      rw [ite_eq_right hne]
      exact Finset.sum_eq_zero fun a _ ↦ by
        split_ifs with hba hac
        · exact absurd (hba.trans hac) hbc
        · rfl
        · rfl
  rw [hinner]; simp

/-- Pointwise multiplication by Bethe–Kikuchi coefficients `c : C_0(K, \mathbb{R}^E) \to
C_0(K, \mathbb{R}^E)`. -/
def betheKikuchiMul (K : Finset (Finset Ω)) (E : Ω → Type*) [DecidableEq Ω] :
    C0 K E →ₗ[ℝ] C0 K E where
  toFun h a x := (betheKikuchiCoeff K a : ℝ) * h a x
  map_add' h₁ h₂ := by ext a x; simp [mul_add]
  map_smul' r h := by ext a x; simp [mul_left_comm]

@[simp, grind =]
theorem betheKikuchiMul_apply (K : Finset (Finset Ω)) (E : Ω → Type*) [DecidableEq Ω]
    (h : C0 K E) (a : K) (x : RegionState E a.1) :
    betheKikuchiMul K E h a x = (betheKikuchiCoeff K a : ℝ) * h a x := rfl

/-- Self-adjointness of `betheKikuchiMul` under `pairing0`. -/
theorem pairing0_betheKikuchiMul_eq [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (q : C0Dual K E) (h : C0 K E) :
    pairing0 K E (betheKikuchiMul K E q) h = pairing0 K E q (betheKikuchiMul K E h) := by
  simp only [pairing0_apply, betheKikuchiMul_apply]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Bethe–Kikuchi global energy identity:
`\sum_{a \in K} h_a(x|_a) = \sum_{b \in K} c_b (\zeta h)_b(x|_b)`. -/
theorem globalEnergy_eq_sum_betheKikuchiCoeff [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) (h : C0 K E) (x : (i : Ω) → E i) :
    globalEnergy K E h x =
      ∑ b : K, (betheKikuchiCoeff K b : ℝ) * (zetaTransform K E h) b (restrictGlobal x b.1) := by
  simp only [globalEnergy_apply, zetaTransform_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsum :
      (∑ b : K, (betheKikuchiCoeff K b : ℝ) *
        (if hab : a.1 ⊆ b.1 then h a (restrictState hab (restrictGlobal x b.1)) else 0)) =
      (∑ b : K, if a ≤ b then (betheKikuchiCoeff K b : ℝ) else 0) * h a (restrictGlobal x a.1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a.1 ⊆ b.1
    · have hab' : a ≤ b := hab; rw [dite_eq_left hab, ite_eq_left hab']; rfl
    · have hab' : ¬ (a ≤ b) := hab; rw [dite_eq_right hab, ite_eq_right hab', mul_zero, zero_mul]
  rw [hsum]
  have hcast : ((∑ b : K, if a ≤ b then betheKikuchiCoeff K b else 0 : ℤ) : ℝ) = 1 := by
    rw [sum_betheKikuchiCoeff_eq_one K a, Int.cast_one]
  have hone : (∑ b : K, if a ≤ b then (betheKikuchiCoeff K b : ℝ) else 0) = 1 := by
    simpa [apply_ite (Int.cast : ℤ → ℝ)] using hcast
  rw [hone, one_mul]

/-- Explicit linear homotopy flux `\Psi : C_0(K, \mathbb{R}^E) \to C_1(K, \mathbb{R}^E)`,
defined by `\Psi(H)_{a \to b}(x_b) = \mu_{b \to a} H_b(x_b)`. -/
def homotopyFlux (K : Finset (Finset Ω)) (E : Ω → Type*) [DecidableEq Ω] :
    C0 K E →ₗ[ℝ] C1 K E where
  toFun H e x_b := (IncidenceAlgebra.mu ℤ e.1.2 e.1.1 : ℝ) * H e.1.2 x_b
  map_add' H₁ H₂ := by ext e x_b; simp [mul_add]
  map_smul' r H := by ext e x_b; simp [mul_left_comm]

@[simp, grind =]
theorem homotopyFlux_apply (K : Finset (Finset Ω)) (E : Ω → Type*) [DecidableEq Ω]
    (H : C0 K E) (e : RegionEdge K) (x_b : RegionState E e.1.2.1) :
    homotopyFlux K E H e x_b = (IncidenceAlgebra.mu ℤ e.1.2 e.1.1 : ℝ) * H e.1.2 x_b := rfl

/-- Combinatorial homotopy identity: `c H - \mu H = \delta \Psi(H)` for every `H \in C_0`. -/
theorem lemma1_homotopy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (H : C0 K E) :
    betheKikuchiMul K E H - moebiusTransform K E H = boundary K E (homotopyFlux K E H) := by
  ext b x_b
  rw [Pi.sub_apply, Pi.sub_apply, betheKikuchiMul_apply, moebiusTransform_apply, boundary_apply]
  simp only [homotopyFlux_apply]
  have hc :
      (betheKikuchiCoeff K b : ℝ) * H b x_b =
      H b x_b + ∑ a ∈ Finset.univ.erase b, if h : b.1 ⊂ a.1 then
        (IncidenceAlgebra.mu ℤ b a : ℝ) * H b x_b else 0 := by
    rw [betheKikuchiCoeff_def, Int.cast_sum, Finset.sum_mul,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
    simp only [Int.cast_ite, Int.cast_zero, le_refl, ↓reduceIte, IncidenceAlgebra.mu_self,
      Int.cast_one, one_mul]
    congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : b.1 ≠ a.1 := Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp ha).1.symm
    by_cases hba : b.1 ⊆ a.1
    · have hba' : b ≤ a := hba; rw [ite_eq_left hba', dite_eq_left (lt_of_le_of_ne hba hne)]
    · have hba' : ¬ (b ≤ a) := hba
      rw [ite_eq_right hba', dite_eq_right (fun h : b.1 ⊂ a.1 ↦ hba h.le), zero_mul]
  have hb_self : b.1 ⊆ b.1 := fun _ hx ↦ hx
  have hmu :
      (∑ c : K, if hcb : c.1 ⊆ b.1 then
        (IncidenceAlgebra.mu ℤ c b : ℝ) * H c (restrictState hcb x_b) else 0) =
      H b x_b + ∑ c ∈ Finset.univ.erase b, if h : c.1 ⊂ b.1 then
        (IncidenceAlgebra.mu ℤ c b : ℝ) * H c (restrictState h.le x_b) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b),
      dite_eq_left hb_self, IncidenceAlgebra.mu_self, Int.cast_one, restrictState_self, one_mul]
    congr 1; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hne : c.1 ≠ b.1 := Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hc).1
    by_cases hcb : c.1 ⊆ b.1
    · rw [dite_eq_left hcb, dite_eq_left (ssubset_iff_subset_ne.mpr ⟨hcb, hne⟩)]
    · rw [dite_eq_right hcb, dite_eq_right (fun h : c.1 ⊂ b.1 ↦ hcb h.le)]
  have hbound1 :
      (∑ a : K, if h : b.1 ⊂ a.1 then (IncidenceAlgebra.mu ℤ b a : ℝ) * H b x_b else 0) =
      ∑ a ∈ Finset.univ.erase b,
        if h : b.1 ⊂ a.1 then (IncidenceAlgebra.mu ℤ b a : ℝ) * H b x_b else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]; simp
  have hbound2 :
      (∑ c : K, if h : c.1 ⊂ b.1 then
        (IncidenceAlgebra.mu ℤ c b : ℝ) * H c (restrictState h.le x_b) else 0) =
      ∑ c ∈ Finset.univ.erase b,
        if h : c.1 ⊂ b.1 then
          (IncidenceAlgebra.mu ℤ c b : ℝ) * H c (restrictState h.le x_b) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]; simp
  rw [hc, hmu, hbound1, hbound2]; ring

/-- Operator form of the combinatorial homotopy identity: `c - \mu = \delta \circ \Psi`. -/
theorem betheKikuchiMul_sub_moebius_eq_boundary_comp [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) :
    betheKikuchiMul K E - (moebiusTransform K E : C0 K E →ₗ[ℝ] C0 K E) =
      (boundary K E).comp (homotopyFlux K E) :=
  LinearMap.ext fun H ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]; exact lemma1_homotopy K E H

/-- Adjoint homotopy flux `\Psi^* : C_1(K, \mathbb{R}^E)^* \to C_0(K, \mathbb{R}^E)^*`. -/
def homotopyFluxAdjoint (K : Finset (Finset Ω)) (E : Ω → Type*) [DecidableEq Ω] :
    C1Dual K E →ₗ[ℝ] C0Dual K E where
  toFun r b x_b :=
    ∑ a : K, if h : b.1 ⊂ a.1 then (IncidenceAlgebra.mu ℤ b a : ℝ) * r ⟨(a, b), h⟩ x_b else 0
  map_add' r₁ r₂ := by
    ext b x_b; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp [mul_add]
  map_smul' c r := by
    ext b x_b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp [mul_left_comm]

@[simp, grind =]
theorem homotopyFluxAdjoint_apply (K : Finset (Finset Ω)) (E : Ω → Type*) [DecidableEq Ω]
    (r : C1Dual K E) (b : K) (x_b : RegionState E b.1) :
    homotopyFluxAdjoint K E r b x_b =
      ∑ a : K, if h : b.1 ⊂ a.1 then
        (IncidenceAlgebra.mu ℤ b a : ℝ) * r ⟨(a, b), h⟩ x_b else 0 := rfl

/-- Adjointness of `homotopyFluxAdjoint` and `homotopyFlux`. -/
theorem pairing1_homotopyFlux_eq [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (r : C1Dual K E) (H : C0 K E) :
    pairing1 K E r (homotopyFlux K E H) = pairing0 K E (homotopyFluxAdjoint K E r) H := by
  simp only [pairing1_apply, homotopyFlux_apply, pairing0_apply, homotopyFluxAdjoint_apply]
  rw [sum_regionEdge_eq', Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h
  · exact Finset.sum_congr rfl fun x_b _ ↦ by ring
  · simp

/-- Dual homotopy identity: `c q - \mu^* q = \Psi^*(d q)` for every `q \in C_0^*`. -/
theorem betheKikuchiMul_sub_moebiusAdjoint_eq [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (q : C0Dual K E) :
    betheKikuchiMul K E q - moebiusAdjoint K E q = homotopyFluxAdjoint K E (coboundary K E q) := by
  refine sub_eq_zero.mp (eq_zero_of_forall_pairing0_eq_zero K E fun H ↦ ?_)
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero,
    pairing0_betheKikuchiMul_eq, pairing0_moebiusAdjoint_eq, ← map_sub, lemma1_homotopy,
    ← pairing1_coboundary_eq_pairing0_boundary, pairing1_homotopyFlux_eq]

/-- For any cocycle `q` (`dq = 0`), `c q = \mu^* q`. -/
theorem betheKikuchiMul_eq_moebiusAdjoint_of_coboundary_eq_zero [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] {q : C0Dual K E}
    (hq : coboundary K E q = 0) : betheKikuchiMul K E q = moebiusAdjoint K E q := by
  have hsub := betheKikuchiMul_sub_moebiusAdjoint_eq K E q
  rw [hq, map_zero, sub_eq_zero] at hsub; exact hsub

/-- For any consistent density `q \in \Ker(d)`, `c q = \mu^* q`. -/
theorem betheKikuchiMul_eq_moebiusAdjoint_of_mem_consistentDensities [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] {q : C0Dual K E}
    (hq : q ∈ consistentDensities K E) : betheKikuchiMul K E q = moebiusAdjoint K E q :=
  betheKikuchiMul_eq_moebiusAdjoint_of_coboundary_eq_zero K E
    ((mem_consistentDensities_iff K E q).mp hq)

/-- For any cocycle `q` (`dq = 0`), `\zeta^*(c q) = q`. -/
theorem zetaAdjoint_betheKikuchiMul_eq_of_coboundary_eq_zero [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] {q : C0Dual K E}
    (hq : coboundary K E q = 0) : zetaAdjoint K E (betheKikuchiMul K E q) = q := by
  rw [betheKikuchiMul_eq_moebiusAdjoint_of_coboundary_eq_zero K E hq, zetaAdjoint_moebiusAdjoint]

/-- For any consistent density `q \in \Ker(d)`, `\zeta^*(c q) = q`. -/
theorem zetaAdjoint_betheKikuchiMul_eq_of_mem_consistentDensities [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] {q : C0Dual K E}
    (hq : q ∈ consistentDensities K E) : zetaAdjoint K E (betheKikuchiMul K E q) = q :=
  zetaAdjoint_betheKikuchiMul_eq_of_coboundary_eq_zero K E
    ((mem_consistentDensities_iff K E q).mp hq)

/-- Exactness of Bethe–Kikuchi mean energy on consistent densities:
`\langle p, c \zeta h \rangle = \langle p, h \rangle` for all `p \in \Ker(d)`. -/
theorem pairing0_betheKikuchiMul_zeta_eq [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] {p : C0Dual K E}
    (hp : p ∈ consistentDensities K E) (h : C0 K E) :
    pairing0 K E p (betheKikuchiMul K E (zetaTransform K E h)) = pairing0 K E p h := by
  rw [← pairing0_betheKikuchiMul_eq, ← pairing0_zetaAdjoint_eq,
    zetaAdjoint_betheKikuchiMul_eq_of_mem_consistentDensities K E hp]

end ZetaAndMoebius

end Papers.arxiv_2207_00841
