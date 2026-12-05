module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.PseudoChaoticLemma

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Characterization of $\mathcal{P}^{T,M}$ and Bounded-Intensity Counting Processes

Formalizes Section 3.3 (`\label{th:characpseudo}`, Remark 3.13, `\label{th:pseudochaoticcounting}`,
`\label{eq:DH}`, `\label{eq:ckcounting}`) of Hillairet and Réveillac, *On the chaotic expansion for
counting processes* (`arXiv:2209.01972`), under standard Lean axioms:

- Coefficient extraction and uniqueness of pseudo-chaotic expansions (Remark 3.13):
  `pseudoChaosCoeffTM_factorialIntTM_eq`,
  `ae_eq_pseudoChaosCoeffTM_of_hasPseudoChaoticExpansionTM`, `ae_eq_of_hasPseudoChaoticExpansionTM`.
- Partial pseudo-chaotic sums (`pseudoChaosPartialSumTM`), finite Möbius inversion for
  window-invariant functionals (`pseudoChaosPartialSumTM_eq_sub_empty_of_window`,
  `tendsto_pseudoChaosPartialSumTM_pointwise`), exact $L^2(\mathbb{P})$ characterization of
  $\mathcal{P}^{T,M}$ (`hasSum_chaosKernel_of_mem_pseudoChaoticSetTM`,
  `mem_pseudoChaoticSetTM_iff_charac`), and sharp $L^2$-convergent sufficient conditions
  (`hasPseudoChaoticExpansionTM_of_window_coeff_bound`,
  `hasPseudoChaoticExpansionTM_of_window_exp_bound`).
- Pseudo-chaotic expansion and explicit kernel formula for bounded-intensity counting processes
  (Theorem 3.14): `hasPseudoChaoticExpansionTM_boundedCountingTM`,
  `iterDiff_boundedCountingTM_of_strictMono`, `pseudoChaosCoeffTM_boundedCountingTM_eq`,
  `pseudoChaosCoeffTM_boundedCountingTM_one`, `ae_pseudoChaosCoeffTM_boundedCountingTM_eq`,
  `theorem_pseudochaotic_counting`.

## Main declarations

- `Papers.«arxiv-2209.01972».pseudoChaosCoeffTM_factorialIntTM_eq`,
  `Papers.«arxiv-2209.01972».ae_eq_pseudoChaosCoeffTM_of_hasPseudoChaoticExpansionTM`,
  `Papers.«arxiv-2209.01972».ae_eq_of_hasPseudoChaoticExpansionTM`.
- `Papers.«arxiv-2209.01972».pseudoChaosPartialSumTM`,
  `Papers.«arxiv-2209.01972».pseudoChaosPartialSumTM_eq_sub_empty_of_window`,
  `Papers.«arxiv-2209.01972».hasSum_chaosKernel_of_mem_pseudoChaoticSetTM`,
  `Papers.«arxiv-2209.01972».mem_pseudoChaoticSetTM_iff_charac`,
  `Papers.«arxiv-2209.01972».hasPseudoChaoticExpansionTM_of_window_coeff_bound`,
  `Papers.«arxiv-2209.01972».hasPseudoChaoticExpansionTM_of_window_exp_bound`.
- `Papers.«arxiv-2209.01972».hasPseudoChaoticExpansionTM_boundedCountingTM`,
  `Papers.«arxiv-2209.01972».iterDiff_boundedCountingTM_of_strictMono`,
  `Papers.«arxiv-2209.01972».pseudoChaosCoeffTM_boundedCountingTM_eq`,
  `Papers.«arxiv-2209.01972».theorem_pseudochaotic_counting`.

## Source correspondence

- `main.tex`:
  - `\label{th:characpseudo}` (`main.tex:621-670`): `hasSum_chaosKernel_of_mem_pseudoChaoticSetTM`,
    `mem_pseudoChaoticSetTM_iff_charac`, `hasPseudoChaoticExpansionTM_of_window_coeff_bound`,
    `hasPseudoChaoticExpansionTM_of_window_exp_bound`.
  - Remark 3.13 (`main.tex:672-674`): `ae_eq_pseudoChaosCoeffTM_of_hasPseudoChaoticExpansionTM`,
    `ae_eq_of_hasPseudoChaoticExpansionTM`.
  - `\label{th:pseudochaoticcounting}`, `\label{eq:ckcounting}`, `\label{eq:DH}`
    (`main.tex:679-710`): `iterDiff_boundedCountingTM_of_strictMono`,
    `pseudoChaosCoeffTM_boundedCountingTM_eq`, `theorem_pseudochaotic_counting`.

## Formalization notes

See `README.md#formalization-notes` for the converse of Theorem 3.12 (`\label{th:characpseudo}`,
`main.tex:621-670`), where `eq:expectationsumagain` alone implies pointwise a.s. stabilization of
`pseudoChaosPartialSumTM` on window-invariant functionals but not $L^2(\mathbb{P})$ convergence
without an additional integrability or growth bound such as
`hasPseudoChaoticExpansionTM_of_window_coeff_bound`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Combinatorial Alternating Sums and Uniqueness (Remark 3.13) -/

private lemma sum_neg_one_pow_card_powerset {α : Type*} [DecidableEq α] (T : Finset α) :
    (∑ K ∈ T.powerset, (-1 : ℝ) ^ K.card) = if T = ∅ then 1 else 0 := by
  have hprod : (∏ _x ∈ T, (1 + (-1 : ℝ))) = ∑ K ∈ T.powerset, (-1 : ℝ) ^ K.card := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun K _ ↦ by simp
  rw [← hprod, add_neg_cancel, Finset.prod_const]
  by_cases hT : T = ∅
  · simp [hT]
  · simp [hT, zero_pow (Finset.card_eq_zero.not.mpr hT)]

private lemma sum_neg_one_pow_sub_card_superset {α : Type*} [DecidableEq α]
    {A S : Finset α} (hAS : A ⊆ S) :
    (∑ J ∈ S.powerset.filter (A ⊆ ·), (-1 : ℝ) ^ (S.card - J.card)) =
      if A = S then 1 else 0 := by
  have hbij : (∑ J ∈ S.powerset.filter (A ⊆ ·), (-1 : ℝ) ^ (S.card - J.card)) =
      ∑ K ∈ (S \ A).powerset, (-1 : ℝ) ^ K.card := by
    refine Finset.sum_bij (fun J _ ↦ S \ J) ?_ ?_ ?_ ?_
    · intro J hJ
      rw [Finset.mem_filter, Finset.mem_powerset] at hJ
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hJ.2
    · intro J₁ hJ₁ J₂ hJ₂ heq
      rw [Finset.mem_filter, Finset.mem_powerset] at hJ₁ hJ₂
      have h1 : S \ (S \ J₁) = J₁ := Finset.sdiff_sdiff_eq_self hJ₁.1
      have h2 : S \ (S \ J₂) = J₂ := Finset.sdiff_sdiff_eq_self hJ₂.1
      rw [← h1, ← h2, heq]
    · intro K hK
      rw [Finset.mem_powerset] at hK
      refine ⟨S \ K, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro a ha
        rw [Finset.mem_sdiff]
        exact ⟨hAS ha, fun haK ↦ (Finset.mem_sdiff.mp (hK haK)).2 ha⟩
      · exact Finset.sdiff_sdiff_eq_self (hK.trans Finset.sdiff_subset)
    · intro J hJ
      rw [Finset.mem_filter, Finset.mem_powerset] at hJ
      rw [Finset.card_sdiff_of_subset hJ.1]
  rw [hbij, sum_neg_one_pow_card_powerset]
  have hiff : S \ A = ∅ ↔ A = S := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ Finset.Subset.antisymm hAS h, fun h ↦ h ▸ Finset.Subset.rfl⟩
  exact if_congr hiff rfl rfl

private lemma sum_neg_one_pow_card_sub_superset {α : Type*} [DecidableEq α]
    {B S : Finset α} (hBS : B ⊆ S) :
    (∑ A ∈ S.powerset.filter (B ⊆ ·), (-1 : ℝ) ^ (A.card - B.card)) =
      if B = S then 1 else 0 := by
  have hbij : (∑ A ∈ S.powerset.filter (B ⊆ ·), (-1 : ℝ) ^ (A.card - B.card)) =
      ∑ K ∈ (S \ B).powerset, (-1 : ℝ) ^ K.card := by
    refine Finset.sum_bij (fun A _ ↦ A \ B) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hA.1 Finset.Subset.rfl
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
      rw [← Finset.union_sdiff_of_subset hA₁.2, ← Finset.union_sdiff_of_subset hA₂.2, heq]
    · intro K hK
      rw [Finset.mem_powerset] at hK
      refine ⟨B ∪ K, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hBS (hK.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      · exact Finset.union_sdiff_cancel_left (Disjoint.mono_right hK Finset.disjoint_sdiff)
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      rw [Finset.card_sdiff_of_subset hA.2]
  rw [hbij, sum_neg_one_pow_card_powerset]
  have hiff : S \ B = ∅ ↔ B = S := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ Finset.Subset.antisymm hBS h, fun h ↦ h ▸ Finset.Subset.rfl⟩
  exact if_congr hiff rfl rfl

private lemma pts_inter_rectTM_addFinset_of_disjoint {T M : ℝ≥0} {k : ℕ}
    {x : Fin k → SpaceX} (hx_rect : ∀ i, x i ∈ rectTM T M) (J : Finset (Fin k))
    {ω : ConfigX} (hdisj : ω.pts ∩ rectTM T M = ∅) :
    (addFinset x J ω).pts ∩ rectTM T M = x '' (J : Set (Fin k)) := by
  ext z
  simp only [addFinset_def, PointConfig.pts_union, Set.mem_inter_iff, Set.mem_union,
    Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨hz | ⟨i, hi, rfl⟩, hzR⟩
    · exfalso; have : z ∈ ω.pts ∩ rectTM T M := ⟨hz, hzR⟩; rw [hdisj] at this; exact this
    · exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Or.inr ⟨i, hi, rfl⟩, hx_rect i⟩

private lemma iterDiff_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι) (x : Fin n → SpaceX)
    (F : ι → ConfigX → ℝ) (ω : ConfigX) :
    iterDiff x (fun η ↦ ∑ j ∈ s, F j η) ω = ∑ j ∈ s, iterDiff x (F j) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [iterDiff_eq_sum_powerset]; simp
  | insert a t hat ih => simp_rw [Finset.sum_insert hat]; rw [iterDiff_add, ih]

/-- Pointwise evaluation of `iterDiff x` on `(1 / j!) * factorialIntTM T M j h` at a configuration
`ω` disjoint from `rectTM T M`: it extracts `h x` if `j = k` and vanishes otherwise. -/
theorem iterDiff_factorialIntTM_of_disjoint {T M : ℝ≥0} {j k : ℕ}
    {h : (Fin j → SpaceX) → ℝ} (hh_symm : IsSymmetricFun h)
    {x : Fin k → SpaceX} (hx_inj : Function.Injective x) (hx_rect : ∀ i, x i ∈ rectTM T M)
    {ω : ConfigX} (hdisj : ω.pts ∩ rectTM T M = ∅) :
    iterDiff x (fun η ↦ (1 / (j.factorial : ℝ)) * factorialIntTM T M j h η) ω =
      if hjk : j = k then h (x ∘ Fin.cast hjk) else 0 := by
  classical
  rw [iterDiff_const_mul, iterDiff_eq_sum_powerset]
  let Inj : Finset (Fin j → Fin k) := Finset.univ.filter Function.Injective
  have hfac_J : ∀ J : Finset (Fin k),
      factorialIntTM T M j h (addFinset x J ω) =
        ∑ ι ∈ Inj, if Finset.image ι Finset.univ ⊆ J then h (x ∘ ι) else 0 := fun J ↦ by
    rw [factorialIntTM_def, pts_inter_rectTM_addFinset_of_disjoint hx_rect J hdisj]
    let toDT : {ι : Fin j → Fin k // Function.Injective ι ∧ Finset.image ι Finset.univ ⊆ J} →
        distinctTuples j (x '' (J : Set (Fin k))) := fun ι ↦
      ⟨x ∘ ι.1, mem_distinctTuples_iff.mpr
        ⟨hx_inj.comp ι.2.1, by
          rintro z ⟨a, rfl⟩
          exact ⟨ι.1 a, ι.2.2 (Finset.mem_image_of_mem _ (Finset.mem_univ a)), rfl⟩⟩⟩
    let e : {ι : Fin j → Fin k // Function.Injective ι ∧ Finset.image ι Finset.univ ⊆ J} ≃
        distinctTuples j (x '' (J : Set (Fin k))) :=
      { toFun := toDT
        invFun := fun u ↦
          let ι : Fin j → Fin k := fun a ↦
            ((mem_distinctTuples_iff.mp u.2).2 ⟨a, rfl⟩).choose
          have hι_mem : ∀ a, ι a ∈ J := fun a ↦
            ((mem_distinctTuples_iff.mp u.2).2 ⟨a, rfl⟩).choose_spec.1
          have hι_eq : ∀ a, x (ι a) = u.1 a := fun a ↦
            ((mem_distinctTuples_iff.mp u.2).2 ⟨a, rfl⟩).choose_spec.2
          ⟨ι, fun a b hab ↦ (mem_distinctTuples_iff.mp u.2).1 (by rw [← hι_eq a, ← hι_eq b, hab]),
            fun i hi ↦ by
              rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
              exact hι_mem a⟩
        left_inv := fun ι ↦ by
          apply Subtype.ext; funext a
          exact hx_inj ((mem_distinctTuples_iff.mp (toDT ι).2).2 ⟨a, rfl⟩).choose_spec.2
        right_inv := fun u ↦ by
          apply Subtype.ext; funext a
          exact ((mem_distinctTuples_iff.mp u.2).2 ⟨a, rfl⟩).choose_spec.2 }
    rw [← e.tsum_eq, tsum_fintype]
    change (∑ ι : {ι : Fin j → Fin k // Function.Injective ι ∧ Finset.image ι Finset.univ ⊆ J},
      h (x ∘ ι.1)) = _
    have hsum_sub :
        (∑ ι : {ι : Fin j → Fin k // Function.Injective ι ∧ Finset.image ι Finset.univ ⊆ J},
            h (x ∘ ι.1)) =
          ∑ ι ∈ Inj.filter (fun ι ↦ Finset.image ι Finset.univ ⊆ J), h (x ∘ ι) := by
      let e' : {ι : Fin j → Fin k // Function.Injective ι ∧ Finset.image ι Finset.univ ⊆ J} ≃
          ↑(Inj.filter (fun ι ↦ Finset.image ι Finset.univ ⊆ J)) :=
        Equiv.subtypeEquivRight fun ι ↦ by
          simp only [Inj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Fintype.sum_equiv e' _ (fun ι ↦ h (x ∘ ι.1)) fun _ ↦ rfl).trans
        (Finset.sum_coe_sort _ (fun ι ↦ h (x ∘ ι)))
    rw [hsum_sub, Finset.sum_filter]
  have hinner : ∀ ι ∈ Inj,
      (∑ J : Finset (Fin k), (-1 : ℝ) ^ (k - J.card) *
          if Finset.image ι Finset.univ ⊆ J then h (x ∘ ι) else 0) =
        if j = k then h (x ∘ ι) else 0 := fun ι hι ↦ by
    have hι_inj : Function.Injective ι := (Finset.mem_filter.mp hι).2
    have hrewrite :
        (∑ J : Finset (Fin k), (-1 : ℝ) ^ (k - J.card) *
            if Finset.image ι Finset.univ ⊆ J then h (x ∘ ι) else 0) =
          h (x ∘ ι) * ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter
            (Finset.image ι Finset.univ ⊆ ·), (-1 : ℝ) ^ (k - J.card) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      have hpow : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by ext J; simp
      rw [hpow]
      refine Finset.sum_congr rfl fun J _ ↦ by split_ifs <;> ring
    rw [hrewrite]
    have hcard_univ : (Finset.univ : Finset (Fin k)).card = k := by simp
    have hsum_alt := sum_neg_one_pow_sub_card_superset
      (A := Finset.image ι Finset.univ) (S := (Finset.univ : Finset (Fin k)))
      (Finset.subset_univ _)
    rw [hcard_univ] at hsum_alt
    rw [hsum_alt]
    have hcard_im : (Finset.image ι Finset.univ).card = j := by
      rw [Finset.card_image_of_injective _ hι_inj, Finset.card_fin]
    have heq_iff : Finset.image ι Finset.univ = Finset.univ ↔ j = k :=
      ⟨fun hU ↦ by rw [← hcard_im, hU, Finset.card_fin],
        fun hjk ↦ Finset.eq_univ_of_card _ (by rw [hcard_im, hjk, Fintype.card_fin])⟩
    rw [if_congr heq_iff rfl rfl]
    split_ifs <;> ring
  have hsum_eq : (∑ J : Finset (Fin k), (-1 : ℝ) ^ (k - J.card) *
        factorialIntTM T M j h (addFinset x J ω)) =
      ∑ ι ∈ Inj, if j = k then h (x ∘ ι) else 0 := by
    simp_rw [hfac_J, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl hinner
  rw [hsum_eq]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, ↓reduceDIte, Fin.cast_refl, Function.comp_id]
    have hsymm_ι : ∀ ι ∈ Inj, h (x ∘ ι) = h x := fun ι hι ↦ by
      have hbij : Function.Bijective ι :=
        (Finite.injective_iff_bijective (f := ι)).mp (Finset.mem_filter.mp hι).2
      exact isSymmetricFun_iff.mp hh_symm (Equiv.ofBijective ι hbij) x
    rw [Finset.sum_congr rfl hsymm_ι, Finset.sum_const, nsmul_eq_mul]
    have hcard_inj : Inj.card = j.factorial := by
      have hcard_eq : Inj.card = Fintype.card (Equiv.Perm (Fin j)) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ι ↦ Equiv.ofBijective ι.1
              ((Finite.injective_iff_bijective (f := ι.1)).mp (Finset.mem_filter.mp ι.2).2)
            invFun := fun σ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl }
      rw [hcard_eq, Fintype.card_perm, Fintype.card_fin]
    rw [hcard_inj]
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
  · simp [hjk]

/-- Orthogonality of `pseudoChaosCoeffTM` on `factorialIntTM`: for symmetric `h` of order `j`,
`pseudoChaosCoeffTM T M k ((1 / j!) * factorialIntTM T M j h) x` equals `h (x ∘ Fin.cast hjk)` if
`hjk : j = k` and `0` otherwise, for every injective tuple `x` in `rectTM T M`. -/
theorem pseudoChaosCoeffTM_factorialIntTM_eq (T M : ℝ≥0) {j k : ℕ}
    {h : (Fin j → SpaceX) → ℝ} (hh_symm : IsSymmetricFun h)
    {x : Fin k → SpaceX} (hx_inj : Function.Injective x) (hx_rect : ∀ i, x i ∈ rectTM T M) :
    pseudoChaosCoeffTM T M k (fun ω ↦ (1 / (j.factorial : ℝ)) * factorialIntTM T M j h ω) x =
      if hjk : j = k then h (x ∘ Fin.cast hjk) else 0 := by
  rw [pseudoChaosCoeffTM_apply]
  have hcongr : (fun ω ↦ vanishingDensity T M ω *
        iterDiff x (fun η ↦ (1 / (j.factorial : ℝ)) * factorialIntTM T M j h η) ω) =
      fun ω ↦ vanishingDensity T M ω * (if hjk : j = k then h (x ∘ Fin.cast hjk) else 0) :=
    funext fun ω ↦ by
      by_cases h0 : canonN ω (rectTM T M) = 0
      · have hdisj : ω.pts ∩ rectTM T M = ∅ := by
          rwa [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M), ENat.toENNReal_eq_zero,
            Set.encard_eq_zero] at h0
        rw [iterDiff_factorialIntTM_of_disjoint hh_symm hx_inj hx_rect hdisj]
      · rw [vanishingDensity_eq_zero_of_ne_zero h0, zero_mul, zero_mul]
  rw [hcongr, integral_mul_const, integral_vanishingDensity, one_mul]

/-- **Remark 3.13 (Uniqueness of pseudo-chaotic coefficients)**: if `F` has pseudo-chaotic
expansion with kernels `g`, then for every `k ≥ 1`, `g k =ᵐ[rectMeasureTM T M k]
pseudoChaosCoeffTM T M k F`. -/
theorem ae_eq_pseudoChaosCoeffTM_of_hasPseudoChaoticExpansionTM (T M : ℝ≥0) {F : ConfigX → ℝ}
    {g : ∀ j : ℕ, (Fin j → SpaceX) → ℝ} (hF : HasPseudoChaoticExpansionTM T M F g)
    {k : ℕ} (hk : 1 ≤ k) :
    g k =ᵐ[rectMeasureTM T M k] pseudoChaosCoeffTM T M k F := by
  rw [hasPseudoChaoticExpansionTM_iff] at hF
  rcases hF with ⟨hF_mem, hg_prop, hconv⟩
  have hF_mem' := hF_mem
  rw [MemL2TM_def] at hF_mem'
  let S (N : ℕ) (ω : ConfigX) : ℝ :=
    ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) * factorialIntTM T M j (g j) ω
  have hS_meas : ∀ N, Measurable (S N) := fun N ↦ Finset.measurable_sum _ fun j hj ↦
    measurable_const.mul
      (measurable_factorialIntTM T M j (hg_prop j (Finset.mem_Icc.mp hj).1).2.1)
  have hS_lp : ∀ N, MemLp (S N) 2 poissonP := fun N ↦ memLp_finsetSum _ fun j hj ↦
    (memLp_factorialIntTM_two T M j (hg_prop j (Finset.mem_Icc.mp hj).1).2.1
      (hg_prop j (Finset.mem_Icc.mp hj).1).2.2).const_mul _
  have hcoeff_S : ∀ N, k ≤ N → ∀ x : Fin k → SpaceX,
      Function.Injective x → (∀ i, x i ∈ rectTM T M) →
      pseudoChaosCoeffTM T M k (S N) x = g k x := fun N hN x hx_inj hx_rect ↦ by
    rw [pseudoChaosCoeffTM_apply]
    have hcongr : (fun ω ↦ vanishingDensity T M ω * iterDiff x (S N) ω) =
        fun ω ↦ vanishingDensity T M ω * g k x := funext fun ω ↦ by
      by_cases h0 : canonN ω (rectTM T M) = 0
      · have hdisj : ω.pts ∩ rectTM T M = ∅ := by
          rwa [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M), ENat.toENNReal_eq_zero,
            Set.encard_eq_zero] at h0
        have hiter : iterDiff x (S N) ω = g k x := by
          dsimp only [S]
          rw [iterDiff_finset_sum]
          have hterm : ∀ j ∈ Finset.Icc 1 N,
              iterDiff x (fun η ↦ (1 / (j.factorial : ℝ)) * factorialIntTM T M j (g j) η) ω =
                if j = k then g k x else 0 := fun j hj ↦ by
            rw [iterDiff_factorialIntTM_of_disjoint (hg_prop j (Finset.mem_Icc.mp hj).1).1
              hx_inj hx_rect hdisj]
            split_ifs with hjk
            · subst hjk; simp
            · rfl
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp [Finset.mem_Icc, hk, hN]
        rw [hiter]
      · rw [vanishingDensity_eq_zero_of_ne_zero h0, zero_mul, zero_mul]
    rw [hcongr, integral_mul_const, integral_vanishingDensity, one_mul]
  have hconv_sub : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ S N ω - F ω) 2 poissonP) atTop (𝓝 0) := by
    refine hconv.congr fun N ↦ ?_
    rw [← eLpNorm_neg]
    exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [S, Pi.neg_apply])
  have ht := tendsto_eLpNorm_pseudoChaosCoeffTM T M k hS_meas hS_lp hF_mem'.1 hF_mem'.2.1 hconv_sub
  have hev : (fun N : ℕ ↦ eLpNorm (fun x ↦ pseudoChaosCoeffTM T M k (S N) x -
      pseudoChaosCoeffTM T M k F x) 2 (rectMeasureTM T M k)) =ᶠ[atTop]
      fun _ ↦ eLpNorm (fun x ↦ g k x - pseudoChaosCoeffTM T M k F x) 2 (rectMeasureTM T M k) := by
    refine eventually_atTop.mpr ⟨k, fun N hN ↦ eLpNorm_congr_ae ?_⟩
    filter_upwards [ae_rectMeasureTM_injective_and_mem T M k] with x ⟨hx_inj, hx_rect⟩
    rw [hcoeff_S N hN x hx_inj hx_rect]
  have hnorm0 : eLpNorm (fun x ↦ g k x - pseudoChaosCoeffTM T M k F x) 2
      (rectMeasureTM T M k) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) ht
  have hsub0 := (eLpNorm_eq_zero_iff (by norm_num)).mp hnorm0
  filter_upwards [hsub0] with x hx
  exact sub_eq_zero.mp hx

/-- **Uniqueness of pseudo-chaotic expansions (Remark 3.13)**: any two pseudo-chaotic expansions of
the same functional `F` have `rectMeasureTM`-almost everywhere equal kernels of every order
`k ≥ 1`. -/
theorem ae_eq_of_hasPseudoChaoticExpansionTM (T M : ℝ≥0) {F : ConfigX → ℝ}
    {g₁ g₂ : ∀ j : ℕ, (Fin j → SpaceX) → ℝ}
    (h1 : HasPseudoChaoticExpansionTM T M F g₁) (h2 : HasPseudoChaoticExpansionTM T M F g₂)
    {k : ℕ} (hk : 1 ≤ k) :
    g₁ k =ᵐ[rectMeasureTM T M k] g₂ k :=
  (ae_eq_pseudoChaosCoeffTM_of_hasPseudoChaoticExpansionTM T M h1 hk).trans
    (ae_eq_pseudoChaosCoeffTM_of_hasPseudoChaoticExpansionTM T M h2 hk).symm

/-! ### 2. Partial Pseudo-Chaotic Sums, Finite Möbius Inversion, and Theorem 3.12 -/

/-- Truncated $K$-th partial sum of the canonical pseudo-chaotic expansion of `F`:
$\sum_{k=1}^{K} \frac{1}{k!} \int_{\Delta_k^{T,M}} c_k(x)\,N(dx)$. -/
def pseudoChaosPartialSumTM (T M : ℝ≥0) (K : ℕ) (F : ConfigX → ℝ) (ω : ConfigX) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    (1 / (k.factorial : ℝ)) * factorialIntTM T M k (pseudoChaosCoeffTM T M k F) ω

/-- Definitional unfolding of `pseudoChaosPartialSumTM`. -/
lemma pseudoChaosPartialSumTM_def (T M : ℝ≥0) (K : ℕ) (F : ConfigX → ℝ) :
    pseudoChaosPartialSumTM T M K F = fun ω ↦
      ∑ k ∈ Finset.Icc 1 K,
        (1 / (k.factorial : ℝ)) * factorialIntTM T M k (pseudoChaosCoeffTM T M k F) ω := (rfl)

@[simp, grind =] theorem pseudoChaosPartialSumTM_apply (T M : ℝ≥0) (K : ℕ) (F : ConfigX → ℝ)
    (ω : ConfigX) :
    pseudoChaosPartialSumTM T M K F ω =
      ∑ k ∈ Finset.Icc 1 K,
        (1 / (k.factorial : ℝ)) * factorialIntTM T M k (pseudoChaosCoeffTM T M k F) ω := (rfl)

/-- Measurability of `pseudoChaosPartialSumTM T M K F` when `F` is measurable. -/
@[fun_prop] theorem measurable_pseudoChaosPartialSumTM (T M : ℝ≥0) (K : ℕ) {F : ConfigX → ℝ}
    (hF : Measurable F) : Measurable (pseudoChaosPartialSumTM T M K F) := by
  rw [pseudoChaosPartialSumTM_def]
  exact Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_factorialIntTM T M k (measurable_pseudoChaosCoeffTM T M k hF))

/-- $L^2(\mathbb{P})$-integrability of `pseudoChaosPartialSumTM T M K F` for
$F \in L^2(\mathbb{P})$. -/
theorem memLp_pseudoChaosPartialSumTM_two (T M : ℝ≥0) (K : ℕ) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    MemLp (pseudoChaosPartialSumTM T M K F) 2 poissonP := by
  rw [pseudoChaosPartialSumTM_def]
  exact memLp_finsetSum _ fun k _ ↦
    (memLp_factorialIntTM_two T M k (measurable_pseudoChaosCoeffTM T M k hF)
      (memLp_pseudoChaosCoeffTM_two T M k hF hF2)).const_mul _

/-- For a window-invariant functional `F`, its pseudo-chaotic kernel on `rectTM T M` reduces to
the iterated difference evaluated at `PointConfig.empty`. -/
theorem pseudoChaosCoeffTM_eq_iterDiff_empty_of_window {T M : ℝ≥0} {F : ConfigX → ℝ}
    (hwin : ∀ ω, F (ω.window (rectTM T M)) = F ω) {k : ℕ} {x : Fin k → SpaceX}
    (hx : ∀ i, x i ∈ rectTM T M) :
    pseudoChaosCoeffTM T M k F x = iterDiff x F PointConfig.empty := by
  rw [pseudoChaosCoeffTM_apply]
  have hemp : PointConfig.empty.pts ∩ rectTM T M = ∅ := by simp
  have hcongr : (fun ω ↦ vanishingDensity T M ω * iterDiff x F ω) =
      fun ω ↦ vanishingDensity T M ω * iterDiff x F PointConfig.empty := funext fun ω ↦ by
    by_cases h0 : canonN ω (rectTM T M) = 0
    · have hdisj : ω.pts ∩ rectTM T M = ∅ := by
        rwa [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M), ENat.toENNReal_eq_zero,
          Set.encard_eq_zero] at h0
      rw [iterDiff_eq_sum_powerset, iterDiff_eq_sum_powerset]
      congr 1
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      congr 1
      rw [← hwin (addFinset x J ω), ← hwin (addFinset x J PointConfig.empty)]
      congr 1
      ext z
      simp only [PointConfig.pts_window, pts_inter_rectTM_addFinset_of_disjoint hx J hdisj,
        pts_inter_rectTM_addFinset_of_disjoint hx J hemp]
    · rw [vanishingDensity_eq_zero_of_ne_zero h0, zero_mul, zero_mul]
  rw [hcongr, integral_mul_const, integral_vanishingDensity, one_mul]

/-- For a window-invariant functional `F`, $\mathbb{E}[L^{T,M} F] = F(\emptyset)$. -/
theorem integral_vanishingDensity_mul_eq_empty_of_window {T M : ℝ≥0} {F : ConfigX → ℝ}
    (hwin : ∀ ω, F (ω.window (rectTM T M)) = F ω) :
    (∫ ω, vanishingDensity T M ω * F ω ∂poissonP) = F PointConfig.empty := by
  have h0 := pseudoChaosCoeffTM_eq_iterDiff_empty_of_window hwin (k := 0) (x := Fin.elim0)
    (fun i ↦ Fin.elim0 i)
  rw [pseudoChaosCoeffTM_apply] at h0
  simpa only [iterDiff_zero] using h0

private lemma sigma_equiv_ext {α : Type*} {k : ℕ} {P : Finset α → Prop}
    {A B : {s : Finset α // P s}} {e₁ : Fin k ≃ A.1} {e₂ : Fin k ≃ B.1}
    (hAB : A.1 = B.1) (he : ∀ i, (e₁ i).1 = (e₂ i).1) :
    (⟨A, e₁⟩ : Σ s : {s : Finset α // P s}, Fin k ≃ s.1) = ⟨B, e₂⟩ := by
  cases A with | mk A hA =>
  cases B with | mk B hB =>
  dsimp only at hAB
  subst hAB
  congr 1
  ext i
  exact he i

private def distinctTuplesEquivPowersetCard {T M : ℝ≥0} (k : ℕ) (ω : ConfigX) :
    let S := (ω.finite_inter (isBounded_rectTM T M)).toFinset
    distinctTuples k (ω.pts ∩ rectTM T M) ≃ Σ A : S.powersetCard k, (Fin k ≃ A.1) := by
  classical
  intro S
  refine
    { toFun := fun u ↦
        let A : Finset SpaceX := Finset.image u.1 Finset.univ
        have hAS : A ⊆ S := fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
          exact (ω.finite_inter (isBounded_rectTM T M)).mem_toFinset.mpr
            ((mem_distinctTuples_iff.mp u.2).2 ⟨i, rfl⟩)
        have hAcard : A.card = k := by
          rw [Finset.card_image_of_injective _ (mem_distinctTuples_iff.mp u.2).1, Finset.card_fin]
        let f : Fin k → A := fun i ↦ ⟨u.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        have hf_bij : Function.Bijective f := by
          refine ⟨fun i j hij ↦ (mem_distinctTuples_iff.mp u.2).1 (congrArg Subtype.val hij),
            fun ⟨z, hz⟩ ↦ ?_⟩
          rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
          exact ⟨i, rfl⟩
        ⟨⟨A, Finset.mem_powersetCard.mpr ⟨hAS, hAcard⟩⟩, Equiv.ofBijective f hf_bij⟩
      invFun := fun ⟨A, e⟩ ↦
        ⟨fun i ↦ (e i).1, mem_distinctTuples_iff.mpr
          ⟨fun i j hij ↦ e.injective (Subtype.ext hij), by
            rintro z ⟨i, rfl⟩
            exact (ω.finite_inter (isBounded_rectTM T M)).mem_toFinset.mp
              ((Finset.mem_powersetCard.mp A.2).1 (e i).2)⟩⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun ⟨⟨A, hA⟩, e⟩ ↦ by
        refine sigma_equiv_ext ?_ (fun _ ↦ rfl)
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩ }

/-- **Finite Möbius inversion for window-invariant functionals**: for every configuration `ω` and
every `K ≥ |ω ∩ ([0, T] × [0, M])|`, the `K`-th pseudo-chaotic partial sum equals
`F ω - F PointConfig.empty`. -/
theorem pseudoChaosPartialSumTM_eq_sub_empty_of_window {T M : ℝ≥0} {F : ConfigX → ℝ}
    (hwin : ∀ ω, F (ω.window (rectTM T M)) = F ω) (ω : ConfigX) {K : ℕ}
    (hK : (ω.pts ∩ rectTM T M).ncard ≤ K) :
    pseudoChaosPartialSumTM T M K F ω = F ω - F PointConfig.empty := by
  classical
  let hfin := ω.finite_inter (isBounded_rectTM T M)
  let S : Finset SpaceX := hfin.toFinset
  have hS_card : S.card ≤ K := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin]
  let mobius (A : Finset SpaceX) : ℝ :=
    ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) * F (ω.window (B : Set SpaceX))
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      (1 / (k.factorial : ℝ)) * factorialIntTM T M k (pseudoChaosCoeffTM T M k F) ω =
        ∑ A ∈ S.powersetCard k, mobius A := fun k hk ↦ by
    rw [factorialIntTM_def,
      ← (distinctTuplesEquivPowersetCard (T := T) (M := M) k ω).symm.tsum_eq,
      tsum_fintype, Fintype.sum_sigma]
    have hfiber : ∀ A : S.powersetCard k,
        (∑ e : Fin k ≃ A.1,
            pseudoChaosCoeffTM T M k F (fun i ↦ (e i).1)) =
          (k.factorial : ℝ) * mobius A.1 := fun A ↦ by
      have hconst : ∀ e : Fin k ≃ A.1,
          pseudoChaosCoeffTM T M k F (fun i ↦ (e i).1) = mobius A.1 := fun e ↦ by
        have hrect : ∀ i : Fin k, (e i).1 ∈ rectTM T M := fun i ↦
          (hfin.mem_toFinset.mp ((Finset.mem_powersetCard.mp A.2).1 (e i).2)).2
        rw [pseudoChaosCoeffTM_eq_iterDiff_empty_of_window hwin hrect, iterDiff_eq_sum_powerset]
        dsimp only [mobius]
        refine Finset.sum_bij (fun J _ ↦ Finset.image (fun i ↦ (e i).1) J) ?_ ?_ ?_ ?_
        · intro J _
          rw [Finset.mem_powerset]
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
          exact (e i).2
        · intro J₁ _ J₂ _ heq
          have hinj : Function.Injective (fun i : Fin k ↦ (e i).1) :=
            Subtype.val_injective.comp e.injective
          ext i
          constructor
          · intro hi
            have hmem : (e i).1 ∈ Finset.image (fun i ↦ (e i).1) J₂ :=
              heq ▸ Finset.mem_image_of_mem _ hi
            rcases Finset.mem_image.mp hmem with ⟨j, hj, hij⟩
            exact hinj hij ▸ hj
          · intro hi
            have hmem : (e i).1 ∈ Finset.image (fun i ↦ (e i).1) J₁ :=
              heq.symm ▸ Finset.mem_image_of_mem _ hi
            rcases Finset.mem_image.mp hmem with ⟨j, hj, hij⟩
            exact hinj hij ▸ hj
        · intro B hB
          rw [Finset.mem_powerset] at hB
          refine ⟨Finset.univ.filter (fun i : Fin k ↦ (e i).1 ∈ B), Finset.mem_univ _, ?_⟩
          ext z
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hz
            refine ⟨e.symm ⟨z, hB hz⟩, ?_, ?_⟩ <;> simp [hz]
        · intro J _
          have hinj : Function.Injective (fun i : Fin k ↦ (e i).1) :=
            Subtype.val_injective.comp e.injective
          have hcardA : A.1.card = k := (Finset.mem_powersetCard.mp A.2).2
          have hcardJ : (Finset.image (fun i : Fin k ↦ (e i).1) J).card = J.card :=
            Finset.card_image_of_injective _ hinj
          have hcfg : addFinset (fun i : Fin k ↦ (e i).1) J PointConfig.empty =
              ω.window (Finset.image (fun i : Fin k ↦ (e i).1) J : Set SpaceX) := by
            ext z
            simp only [addFinset_def, PointConfig.pts_union, PointConfig.pts_empty,
              Set.empty_union, PointConfig.pts_window, Set.mem_inter_iff, Finset.coe_image,
              Set.mem_image, Finset.mem_coe]
            refine ⟨fun ⟨i, hi, hz⟩ ↦ ⟨?_, i, hi, hz⟩, fun h ↦ h.2⟩
            rw [← hz]
            exact (hfin.mem_toFinset.mp ((Finset.mem_powersetCard.mp A.2).1 (e i).2)).1
          rw [hcardA, hcardJ, hcfg]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_e : Fintype.card (Fin k ≃ A.1) = k.factorial := by
        have hA_card : Fintype.card A.1 = k := by
          rw [Fintype.card_coe, (Finset.mem_powersetCard.mp A.2).2]
        rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hA_card])),
          Fintype.card_fin]
      rw [hcard_e]
    change (1 / (k.factorial : ℝ)) * (∑ A : S.powersetCard k,
        ∑ e : Fin k ≃ A.1, pseudoChaosCoeffTM T M k F (fun i ↦ (e i).1)) = _
    simp_rw [hfiber, ← Finset.mul_sum]
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← mul_assoc, one_div_mul_cancel hk0, one_mul, Finset.sum_coe_sort]
  rw [pseudoChaosPartialSumTM_apply, Finset.sum_congr rfl hterm]
  have hbiUnion : (Finset.Icc 1 K).biUnion (fun k ↦ S.powersetCard k) = S.powerset.erase ∅ := by
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.mem_erase,
      Finset.mem_powerset]
    constructor
    · rintro ⟨k, ⟨hk1, _⟩, hAS, hAk⟩
      exact ⟨Finset.card_eq_zero.not.mp (by omega), hAS⟩
    · rintro ⟨hAne, hAS⟩
      refine ⟨A.card, ⟨Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
        hAne)), (Finset.card_le_card hAS).trans hS_card⟩, hAS, rfl⟩
  rw [← Finset.sum_biUnion (S.pairwise_disjoint_powersetCard.set_pairwise _), hbiUnion,
    Finset.sum_erase_eq_sub (Finset.empty_mem_powerset S)]
  have hm_empty : mobius ∅ = F PointConfig.empty := by
    dsimp only [mobius]
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
      pow_zero, one_mul, Finset.coe_empty]
    congr 1; ext z; simp
  have hm_sum : (∑ A ∈ S.powerset, mobius A) = F ω := by
    dsimp only [mobius]
    have hswap : (∑ A ∈ S.powerset, ∑ B ∈ A.powerset,
          (-1 : ℝ) ^ (A.card - B.card) * F (ω.window (B : Set SpaceX))) =
        ∑ B ∈ S.powerset, F (ω.window (B : Set SpaceX)) *
          ∑ A ∈ S.powerset.filter (B ⊆ ·), (-1 : ℝ) ^ (A.card - B.card) := by
      have h1 : ∀ A ∈ S.powerset, (∑ B ∈ A.powerset,
            (-1 : ℝ) ^ (A.card - B.card) * F (ω.window (B : Set SpaceX))) =
          ∑ B ∈ S.powerset, if B ⊆ A then
            (-1 : ℝ) ^ (A.card - B.card) * F (ω.window (B : Set SpaceX)) else 0 := fun A hA ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext B
        simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun hBA ↦ ⟨hBA.trans (Finset.mem_powerset.mp hA), hBA⟩, fun h ↦ h.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> ring
    rw [hswap]
    have hinner : ∀ B ∈ S.powerset,
        F (ω.window (B : Set SpaceX)) *
            (∑ A ∈ S.powerset.filter (B ⊆ ·), (-1 : ℝ) ^ (A.card - B.card)) =
          if B = S then F (ω.window (S : Set SpaceX)) else 0 := fun B hB ↦ by
      rw [sum_neg_one_pow_card_sub_superset (Finset.mem_powerset.mp hB)]
      split_ifs with hBS
      · subst hBS; ring
      · ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp only [Finset.mem_powerset, Finset.Subset.rfl, ↓reduceIte]
    rw [← hwin ω]
    congr 1; ext z
    simp only [PointConfig.pts_window, Set.mem_inter_iff, Finset.mem_coe, S, hfin.mem_toFinset]
    tauto
  rw [hm_sum, hm_empty]

/-- Pointwise stabilization of `pseudoChaosPartialSumTM` for window-invariant `F` with
$\mathbb{E}[L^{T,M} F] = 0$. -/
theorem pseudoChaosPartialSumTM_eq_of_window {T M : ℝ≥0} {F : ConfigX → ℝ}
    (hwin : ∀ ω, F (ω.window (rectTM T M)) = F ω)
    (h0 : (∫ ω, vanishingDensity T M ω * F ω ∂poissonP) = 0)
    (ω : ConfigX) {K : ℕ} (hK : (ω.pts ∩ rectTM T M).ncard ≤ K) :
    pseudoChaosPartialSumTM T M K F ω = F ω := by
  have hempty : F PointConfig.empty = 0 :=
    (integral_vanishingDensity_mul_eq_empty_of_window hwin).symm.trans h0
  rw [pseudoChaosPartialSumTM_eq_sub_empty_of_window hwin ω hK, hempty, sub_zero]

/-- Pointwise convergence of `pseudoChaosPartialSumTM T M K F ω → F ω` for every `ω : ConfigX`,
whenever `F` is window-invariant and $\mathbb{E}[L^{T,M} F] = 0$. -/
theorem tendsto_pseudoChaosPartialSumTM_pointwise {T M : ℝ≥0} {F : ConfigX → ℝ}
    (hwin : ∀ ω, F (ω.window (rectTM T M)) = F ω)
    (h0 : (∫ ω, vanishingDensity T M ω * F ω ∂poissonP) = 0) (ω : ConfigX) :
    Tendsto (fun K : ℕ ↦ pseudoChaosPartialSumTM T M K F ω) atTop (𝓝 (F ω)) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr
    ⟨(ω.pts ∩ rectTM T M).ncard, fun _ hK ↦
      (pseudoChaosPartialSumTM_eq_of_window hwin h0 ω hK).symm⟩)

/-- Equivalence between the alternating chaos-kernel sum identity
(`\label{eq:expectationsumagain}`) and vanishing $\mathbb{Q}^{T,M}$-expectation
$\mathbb{E}[L^{T,M} F] = 0$ for $F \in L^2(\mathbb{P})$. -/
theorem hasSum_chaosKernel_eq_integral_iff_integral_vanishingDensity_eq_zero (T M : ℝ≥0)
    {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F x ∂rectMeasureTM T M (m + 1))
      (∫ ω, F ω ∂poissonP) ↔
      (∫ ω, vanishingDensity T M ω * F ω ∂poissonP) = 0 := by
  have hsum := (hasSum_chaosKernel_rectMeasureTM_vanishingDensity T M hF hF2).neg
  have hterm : (fun m : ℕ ↦ -(((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F x ∂rectMeasureTM T M (m + 1))) =
      fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F x ∂rectMeasureTM T M (m + 1) :=
    funext fun m ↦ by rw [pow_succ]; ring
  have hint_eq : -(∫ ω, F ω * (vanishingDensity T M ω - 1) ∂poissonP) =
      (∫ ω, F ω ∂poissonP) - ∫ ω, vanishingDensity T M ω * F ω ∂poissonP := by
    have hmul : (fun ω ↦ F ω * (vanishingDensity T M ω - 1)) =
        fun ω ↦ vanishingDensity T M ω * F ω - F ω := funext fun ω ↦ by ring
    have hint1 : Integrable (fun ω ↦ vanishingDensity T M ω * F ω) poissonP :=
      (memLp_vanishingDensity_two T M).integrable_mul hF2
    rw [hmul, integral_sub hint1 (hF2.integrable one_le_two)]
    ring
  rw [hterm, hint_eq] at hsum
  constructor
  · intro h
    have heq := hsum.unique h
    linarith
  · intro h0
    rwa [h0, sub_zero] at hsum

private lemma factorialIntTM_ae_eq_of_ae_eq (T M : ℝ≥0) (j : ℕ)
    {f g : (Fin j → SpaceX) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hae : f =ᵐ[rectMeasureTM T M j] g) :
    factorialIntTM T M j f =ᵐ[poissonP] factorialIntTM T M j g := by
  let G : (Fin j → SpaceX) × ConfigX → ℝ := fun p ↦ |f p.1 - g p.1|
  have hGm : Measurable G := continuous_abs.measurable.comp ((hf.sub hg).comp measurable_fst)
  have hae_prod : (fun p : (Fin j → SpaceX) × ConfigX ↦ G (p.1, addPoints p.1 p.2)) =ᵐ[
      (rectMeasureTM T M j).prod poissonP] 0 := by
    have hfst : ∀ᵐ p ∂(rectMeasureTM T M j).prod poissonP, f p.1 = g p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae
    filter_upwards [hfst] with p hp
    simp [G, hp]
  have hint_prod : Integrable (fun p : (Fin j → SpaceX) × ConfigX ↦ G (p.1, addPoints p.1 p.2))
      ((rectMeasureTM T M j).prod poissonP) :=
    (integrable_zero _ _ _).congr hae_prod.symm
  obtain ⟨hint_abs, heq_abs⟩ := mecke_factorialIntTM T M j hGm hint_prod
  have hzero_int : (∫ ω, factorialIntTM T M j (fun x ↦ |f x - g x|) ω ∂poissonP) = 0 := by
    rw [heq_abs, ← integral_prod _ hint_prod, integral_eq_zero_of_ae hae_prod]
  have hnn : ∀ ω, 0 ≤ factorialIntTM T M j (fun x ↦ |f x - g x|) ω := fun ω ↦ by
    rw [factorialIntTM_def]; exact tsum_nonneg fun _ ↦ abs_nonneg _
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hint_abs).mp hzero_int
  filter_upwards [hae0] with ω hω
  classical
  have := (finite_distinctTuples_rectTM T M j ω).to_subtype
  have := Fintype.ofFinite (distinctTuples j (ω.pts ∩ rectTM T M))
  have hle : |factorialIntTM T M j f ω - factorialIntTM T M j g ω| ≤
      factorialIntTM T M j (fun x ↦ |f x - g x|) ω := by
    rw [← factorialIntTM_sub, factorialIntTM_def, factorialIntTM_def, tsum_fintype, tsum_fintype]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [hω] at hle
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- **Theorem 3.12 (Forward direction, `\label{th:characpseudo}`)**: every $F \in \mathcal{P}^{T,M}$
belongs to $L^{2,T,M}(\Omega)$ and satisfies the alternating chaos-kernel sum identity
`\label{eq:expectationsumagain}`. -/
theorem hasSum_chaosKernel_of_mem_pseudoChaoticSetTM (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF : F ∈ pseudoChaoticSetTM T M) :
    MemL2TM T M F ∧
      HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
          ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F x ∂rectMeasureTM T M (m + 1))
        (∫ ω, F ω ∂poissonP) := by
  rw [mem_pseudoChaoticSetTM_iff] at hF
  rcases hF with ⟨g, hg⟩
  have hg' := hasPseudoChaoticExpansionTM_iff T M F g |>.mp hg
  have hF_mem : MemL2TM T M F := hg'.1
  have hF_mem' := hF_mem
  rw [MemL2TM_def] at hF_mem'
  refine ⟨hF_mem, ?_⟩
  rw [hasSum_chaosKernel_eq_integral_iff_integral_vanishingDensity_eq_zero T M hF_mem'.1
    hF_mem'.2.1]
  exact (integral_vanishingMeasure_eq_zero_of_hasPseudoChaoticExpansionTM T M hg).2

/-- Every $F \in \mathcal{P}^{T,M}$ admits the canonical pseudo-chaotic expansion with kernels
`pseudoChaosCoeffTM T M k F` (`\label{eq:pseudodecompositionck}`, `\label{eq:ck}`). -/
theorem hasPseudoChaoticExpansionTM_pseudoChaosCoeffTM_of_mem (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF : F ∈ pseudoChaoticSetTM T M) :
    HasPseudoChaoticExpansionTM T M F (fun k ↦ pseudoChaosCoeffTM T M k F) := by
  rw [mem_pseudoChaoticSetTM_iff] at hF
  rcases hF with ⟨g, hg⟩
  have hg' := (hasPseudoChaoticExpansionTM_iff T M F g).mp hg
  have hF_mem : MemL2TM T M F := hg'.1
  have hF_mem' := hF_mem
  rw [MemL2TM_def] at hF_mem'
  rw [hasPseudoChaoticExpansionTM_iff]
  refine ⟨hF_mem, fun k _ ↦ ⟨isSymmetricFun_pseudoChaosCoeffTM T M k F,
    measurable_pseudoChaosCoeffTM T M k hF_mem'.1,
    memLp_pseudoChaosCoeffTM_two T M k hF_mem'.1 hF_mem'.2.1⟩, ?_⟩
  have hae_j : ∀ j : ℕ, 1 ≤ j →
      factorialIntTM T M j (g j) =ᵐ[poissonP]
        factorialIntTM T M j (pseudoChaosCoeffTM T M j F) := fun j hj ↦
    factorialIntTM_ae_eq_of_ae_eq T M j (hg'.2.1 j hj).2.1
      (measurable_pseudoChaosCoeffTM T M j hF_mem'.1)
      (ae_eq_pseudoChaosCoeffTM_of_hasPseudoChaoticExpansionTM T M hg hj)
  have hae_all : ∀ᵐ ω ∂poissonP, ∀ j : ℕ, 1 ≤ j →
      factorialIntTM T M j (g j) ω = factorialIntTM T M j (pseudoChaosCoeffTM T M j F) ω := by
    rw [ae_all_iff]; intro j
    by_cases hj : 1 ≤ j
    · filter_upwards [hae_j j hj] with ω hω _; exact hω
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hj
  refine hg'.2.2.congr fun N ↦ eLpNorm_congr_ae ?_
  filter_upwards [hae_all] with ω hω
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hω j (Finset.mem_Icc.mp hj).1]

/-- **Exact $L^2(\mathbb{P})$ characterization of $\mathcal{P}^{T,M}$ (repaired Theorem 3.12)**:
$F \in \mathcal{P}^{T,M}$ if and only if $F \in L^{2,T,M}(\Omega)$, `\label{eq:expectationsumagain}`
holds, and the canonical partial sums `pseudoChaosPartialSumTM T M K F` converge to `F` in
$L^2(\mathbb{P})$. -/
theorem mem_pseudoChaoticSetTM_iff_charac (T M : ℝ≥0) (F : ConfigX → ℝ) :
    F ∈ pseudoChaoticSetTM T M ↔
      MemL2TM T M F ∧
      HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
          ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F x ∂rectMeasureTM T M (m + 1))
        (∫ ω, F ω ∂poissonP) ∧
      Tendsto (fun K : ℕ ↦ eLpNorm (fun ω ↦ F ω - pseudoChaosPartialSumTM T M K F ω) 2 poissonP)
        atTop (𝓝 0) := by
  constructor
  · intro hF
    obtain ⟨hmem, hsum⟩ := hasSum_chaosKernel_of_mem_pseudoChaoticSetTM T M hF
    have hexp := (hasPseudoChaoticExpansionTM_iff _ _ _ _).mp
      (hasPseudoChaoticExpansionTM_pseudoChaosCoeffTM_of_mem T M hF)
    exact ⟨hmem, hsum, hexp.2.2⟩
  · rintro ⟨hmem, _, hconv⟩
    have hmem' := hmem
    rw [MemL2TM_def] at hmem'
    rw [mem_pseudoChaoticSetTM_iff]
    refine ⟨fun k ↦ pseudoChaosCoeffTM T M k F, ?_⟩
    rw [hasPseudoChaoticExpansionTM_iff]
    exact ⟨hmem, fun k _ ↦ ⟨isSymmetricFun_pseudoChaosCoeffTM T M k F,
        measurable_pseudoChaosCoeffTM T M k hmem'.1,
        memLp_pseudoChaosCoeffTM_two T M k hmem'.1 hmem'.2.1⟩,
      hconv⟩

/-- Exponential moments of the count `|ω ∩ ([0, T] × [0, M])|` lie in $L^2(\mathbb{P})$: for every
`A ≥ 0`, `ω ↦ (1 + A) ^ (ω.pts ∩ rectTM T M).ncard` is in $L^2(\mathbb{P})$. -/
theorem memLp_pow_ncard_rectTM_two (T M : ℝ≥0) {A : ℝ} (hA : 0 ≤ A) :
    MemLp (fun ω : ConfigX ↦ (1 + A) ^ (ω.pts ∩ rectTM T M).ncard) 2 poissonP := by
  have hst := memLp_stochasticExpTM_two T M (h := fun _ ↦ A) measurable_const
    ⟨A, fun _ ↦ by rw [abs_of_nonneg hA]⟩
  have hconst := hst.const_mul (Real.exp (∫ _z in rectTM T M, A ∂lebesgueX))
  refine hconst.ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [stochasticExpTM_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    Finset.prod_const, Set.ncard_eq_toFinset_card _ (ω.finite_inter (isBounded_rectTM T M))]

/-- **Sharp $L^2$-convergent sufficient condition (repaired converse of Theorem 3.12)**: if `F` is
measurable, in $L^2(\mathbb{P})$, window-invariant on `rectTM T M`, satisfies
$\mathbb{E}[L^{T,M} F] = 0$, and its pseudo-chaotic kernels grow at most exponentially
(`|c_k(x)| ≤ C * A ^ k`), then `F` admits the canonical pseudo-chaotic expansion in
$L^2(\mathbb{P})$. -/
theorem hasPseudoChaoticExpansionTM_of_window_coeff_bound (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP)
    (hwin : ∀ ω, F (ω.window (rectTM T M)) = F ω)
    (h0 : (∫ ω, vanishingDensity T M ω * F ω ∂poissonP) = 0)
    (hbound : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ k, 1 ≤ k → ∀ x : Fin k → SpaceX,
      (∀ i, x i ∈ rectTM T M) → |pseudoChaosCoeffTM T M k F x| ≤ C * A ^ k) :
    HasPseudoChaoticExpansionTM T M F (fun k ↦ pseudoChaosCoeffTM T M k F) := by
  obtain ⟨C, A, hC, hA, hbd⟩ := hbound
  have hmem : MemL2TM T M F := memL2TM_of_window_measurable hF hF2 hwin
  rw [hasPseudoChaoticExpansionTM_iff]
  refine ⟨hmem, fun k _ ↦ ⟨isSymmetricFun_pseudoChaosCoeffTM T M k F,
    measurable_pseudoChaosCoeffTM T M k hF, memLp_pseudoChaosCoeffTM_two T M k hF hF2⟩, ?_⟩
  let dom (ω : ConfigX) : ℝ :=
    2 * (F ω) ^ 2 + 2 * (C * (1 + A) ^ (ω.pts ∩ rectTM T M).ncard) ^ 2
  have hdom_int : Integrable dom poissonP :=
    (hF2.integrable_sq.const_mul 2).add
      (((memLp_pow_ncard_rectTM_two T M hA).const_mul C).integrable_sq.const_mul 2)
  have hpartial_le : ∀ K ω,
      |pseudoChaosPartialSumTM T M K F ω| ≤ C * (1 + A) ^ (ω.pts ∩ rectTM T M).ncard := by
    intro K ω
    classical
    let hfin := ω.finite_inter (isBounded_rectTM T M)
    let S : Finset SpaceX := hfin.toFinset
    have hncard : (ω.pts ∩ rectTM T M).ncard = S.card :=
      Set.ncard_eq_toFinset_card _ hfin
    rw [pseudoChaosPartialSumTM_apply]
    calc |∑ k ∈ Finset.Icc 1 K,
            (1 / (k.factorial : ℝ)) * factorialIntTM T M k (pseudoChaosCoeffTM T M k F) ω|
        ≤ ∑ k ∈ Finset.Icc 1 K,
            |(1 / (k.factorial : ℝ)) * factorialIntTM T M k (pseudoChaosCoeffTM T M k F) ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, C * ((S.card.choose k : ℝ) * A ^ k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k.factorial : ℝ))]
          have := (finite_distinctTuples_rectTM T M k ω).to_subtype
          have := Fintype.ofFinite (distinctTuples k (ω.pts ∩ rectTM T M))
          have hfac_le : |factorialIntTM T M k (pseudoChaosCoeffTM T M k F) ω| ≤
              ((S.card.choose k * k.factorial : ℕ) : ℝ) * (C * A ^ k) := by
            rw [factorialIntTM_def, tsum_fintype]
            calc |∑ u : distinctTuples k (ω.pts ∩ rectTM T M), pseudoChaosCoeffTM T M k F u.1|
                ≤ ∑ u : distinctTuples k (ω.pts ∩ rectTM T M),
                    |pseudoChaosCoeffTM T M k F u.1| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _u : distinctTuples k (ω.pts ∩ rectTM T M), C * A ^ k :=
                  Finset.sum_le_sum fun u _ ↦ hbd k hk1 u.1 fun i ↦
                    ((mem_distinctTuples_iff.mp u.2).2 ⟨i, rfl⟩).2
              _ = (Fintype.card (distinctTuples k (ω.pts ∩ rectTM T M)) : ℝ) * (C * A ^ k) := by
                  simp
              _ = ((S.card.choose k * k.factorial : ℕ) : ℝ) * (C * A ^ k) := by
                  congr 1; norm_cast
                  rw [Fintype.card_congr (distinctTuplesEquivPowersetCard (T := T) (M := M) k ω),
                    Fintype.card_sigma]
                  have hfe : ∀ B : S.powersetCard k, Fintype.card (Fin k ≃ B.1) = k.factorial :=
                    fun B ↦ by
                      have hB : Fintype.card B.1 = k := by
                        rw [Fintype.card_coe, (Finset.mem_powersetCard.mp B.2).2]
                      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hB])),
                        Fintype.card_fin]
                  simp_rw [hfe, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
                    Finset.card_powersetCard, smul_eq_mul]
                  rfl
          calc (1 / (k.factorial : ℝ)) * |factorialIntTM T M k (pseudoChaosCoeffTM T M k F) ω|
              ≤ (1 / (k.factorial : ℝ)) *
                  (((S.card.choose k * k.factorial : ℕ) : ℝ) * (C * A ^ k)) :=
                mul_le_mul_of_nonneg_left hfac_le (by positivity)
            _ = C * ((S.card.choose k : ℝ) * A ^ k) := by
                push_cast
                have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
                field_simp
      _ = C * ∑ k ∈ Finset.Icc 1 K, (S.card.choose k : ℝ) * A ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ C * ∑ k ∈ Finset.range (S.card + 1), (S.card.choose k : ℝ) * A ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          have hsub : (∑ k ∈ Finset.Icc 1 K, (S.card.choose k : ℝ) * A ^ k) =
              ∑ k ∈ (Finset.Icc 1 K).filter (· ≤ S.card), (S.card.choose k : ℝ) * A ^ k := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk' ↦ ?_
            have hgt : S.card < k := by
              simp only [Finset.mem_filter, not_and, not_le] at hk'
              exact hk' (by assumption)
            simp [Nat.choose_eq_zero_of_lt hgt]
          rw [hsub]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2
      _ = C * (1 + A) ^ (ω.pts ∩ rectTM T M).ncard := by
          rw [hncard, add_comm 1 A, add_pow]
          simp [mul_comm]
  have hint_sq_tendsto :
      Tendsto (fun K : ℕ ↦ ∫ ω, (F ω - pseudoChaosPartialSumTM T M K F ω) ^ 2 ∂poissonP)
        atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂poissonP by simp]
    refine tendsto_integral_of_dominated_convergence dom
      (fun K ↦ ((hF.sub (measurable_pseudoChaosPartialSumTM T M K hF)).pow_const
        2).aestronglyMeasurable)
      hdom_int
      (fun K ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hbdK := hpartial_le K ω
        have hsq : (pseudoChaosPartialSumTM T M K F ω) ^ 2 ≤
            (C * (1 + A) ^ (ω.pts ∩ rectTM T M).ncard) ^ 2 := by
          rw [← sq_abs (pseudoChaosPartialSumTM T M K F ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) hbdK 2
        dsimp only [dom]
        nlinarith [sq_nonneg (F ω + pseudoChaosPartialSumTM T M K F ω)])
      (Filter.Eventually.of_forall fun ω ↦ by
        have ht := (tendsto_const_nhds (x := F ω)).sub
          (tendsto_pseudoChaosPartialSumTM_pointwise hwin h0 ω)
        rw [sub_self] at ht
        simpa using ht.pow 2)
  have hnorm_eq : ∀ K : ℕ, eLpNorm (fun ω ↦ F ω - pseudoChaosPartialSumTM T M K F ω) 2 poissonP =
      ENNReal.ofReal (∫ ω, (F ω - pseudoChaosPartialSumTM T M K F ω) ^ 2 ∂poissonP) ^
        (1 / 2 : ℝ) := fun K ↦
    eLpNorm_two_sq_eq_integral_sq
      (hF.sub (measurable_pseudoChaosPartialSumTM T M K hF)).aestronglyMeasurable
      (hF2.sub (memLp_pseudoChaosPartialSumTM_two T M K hF hF2))
  simp_rw [← pseudoChaosPartialSumTM_apply, hnorm_eq]
  have ht2 := (ENNReal.continuous_ofReal.tendsto 0).comp hint_sq_tendsto
  rw [ENNReal.ofReal_zero] at ht2
  have ht3 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp ht2
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at ht3

/-- Corollary of `hasPseudoChaoticExpansionTM_of_window_coeff_bound`: if `F` is measurable,
window-invariant on `rectTM T M`, satisfies $\mathbb{E}[L^{T,M} F] = 0$, and grows at most
exponentially in `|ω ∩ ([0, T] × [0, M])|`, then `F` admits the canonical pseudo-chaotic
expansion in $L^2(\mathbb{P})$. -/
theorem hasPseudoChaoticExpansionTM_of_window_exp_bound (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP)
    (hwin : ∀ ω, F (ω.window (rectTM T M)) = F ω)
    (h0 : (∫ ω, vanishingDensity T M ω * F ω ∂poissonP) = 0)
    (hbound : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ ω : ConfigX,
      |F ω| ≤ C * R ^ (ω.pts ∩ rectTM T M).ncard) :
    HasPseudoChaoticExpansionTM T M F (fun k ↦ pseudoChaosCoeffTM T M k F) := by
  obtain ⟨C, R, hC, hR, hbd⟩ := hbound
  refine hasPseudoChaoticExpansionTM_of_window_coeff_bound T M hF hF2 hwin h0
    ⟨C, 1 + max R 1, hC, by positivity, fun k _ x hx ↦ ?_⟩
  rw [pseudoChaosCoeffTM_eq_iterDiff_empty_of_window hwin hx, iterDiff_eq_sum_powerset]
  let R' : ℝ := max R 1
  have hR'_ge1 : 1 ≤ R' := le_max_right R 1
  have hR_le : R ≤ R' := le_max_left R 1
  calc |∑ J : Finset (Fin k), (-1 : ℝ) ^ (k - J.card) * F (addFinset x J PointConfig.empty)|
      ≤ ∑ J : Finset (Fin k), |(-1 : ℝ) ^ (k - J.card) * F (addFinset x J PointConfig.empty)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ J : Finset (Fin k), |F (addFinset x J PointConfig.empty)| := by
        refine Finset.sum_congr rfl fun J _ ↦ by simp [abs_mul]
    _ ≤ ∑ J : Finset (Fin k), C * R' ^ J.card := by
        refine Finset.sum_le_sum fun J _ ↦ (hbd (addFinset x J PointConfig.empty)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hC
        have hnc : ((addFinset x J PointConfig.empty).pts ∩ rectTM T M).ncard ≤ J.card := by
          rw [pts_inter_rectTM_addFinset_of_disjoint hx J (by simp)]
          calc (x '' (J : Set (Fin k))).ncard ≤ (J : Set (Fin k)).ncard :=
                Set.ncard_image_le J.finite_toSet
            _ = J.card := Set.ncard_coe_finset J
        exact (pow_le_pow_left₀ hR hR_le _).trans (pow_le_pow_right₀ hR'_ge1 hnc)
    _ = C * ∑ J : Finset (Fin k), R' ^ J.card := by rw [← Finset.mul_sum]
    _ = C * (1 + R') ^ k := by
        congr 1
        have hprod : (∏ _i : Fin k, (1 + R')) = ∑ J : Finset (Fin k), R' ^ J.card := by
          rw [Finset.prod_one_add]
          have hpow : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by ext J; simp
          rw [hpow]
          exact Finset.sum_congr rfl fun J _ ↦ by simp
        rw [← hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 3. Theorem 3.14: Pseudo-Chaotic Expansion of Bounded-Intensity Counting Processes -/

/-- Helper deriving both `rectTM T M`-window invariance and strict-past `Iio s ×ˢ univ`-window
invariance from `(Iio s ×ˢ Icc 0 M)`-window invariance (such as `hawkesTruncLambda_window_Iio_Icc`).
-/
theorem window_rectTM_and_Iio_of_window_Iio_Icc {T M : ℝ≥0} {lam : ℝ≥0 → ConfigX → ℝ}
    (h : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (Set.Iio s ×ˢ Set.Icc 0 M)) = lam s ω) :
    (∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (rectTM T M)) = lam s ω) ∧
      (∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (Set.Iio s ×ˢ Set.univ)) = lam s ω) := by
  refine ⟨fun s hs ω ↦ ?_, fun s hs ω ↦ ?_⟩
  · rw [← h s hs (ω.window (rectTM T M)), PointConfig.window_window]
    have hinter : rectTM T M ∩ (Set.Iio s ×ˢ Set.Icc 0 M) = Set.Iio s ×ˢ Set.Icc 0 M := by
      ext z; simp only [mem_rectTM_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_Iio, Set.mem_Icc,
        zero_le, true_and]
      exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨⟨hz.1.le.trans hs, hz.2⟩, hz⟩⟩
    rw [hinter, h s hs ω]
  · rw [← h s hs (ω.window (Set.Iio s ×ˢ Set.univ)), PointConfig.window_window]
    have hinter : (Set.Iio s ×ˢ Set.univ) ∩ (Set.Iio s ×ˢ Set.Icc 0 M) =
        Set.Iio s ×ˢ Set.Icc 0 M := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Iio, Set.mem_univ, Set.mem_Icc,
        zero_le, true_and, and_true]
      tauto
    rw [hinter, h s hs ω]

/-- Existence of the canonical pseudo-chaotic expansion for any bounded-intensity counting process
`boundedCountingTM T M lam` with measurable, `rectTM T M`-window-invariant intensity `lam`. -/
theorem hasPseudoChaoticExpansionTM_boundedCountingTM (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hlam_meas : Measurable (Function.uncurry lam))
    (hwin : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (rectTM T M)) = lam s ω) :
    HasPseudoChaoticExpansionTM T M (boundedCountingTM T M lam)
      (fun k ↦ pseudoChaosCoeffTM T M k (boundedCountingTM T M lam)) := by
  refine hasPseudoChaoticExpansionTM_of_window_exp_bound T M
    (measurable_boundedCountingTM T M hlam_meas)
    (memLp_boundedCountingTM_two T M hlam_meas)
    (boundedCountingTM_window T M hwin)
    (by simp_rw [vanishingDensity_mul_boundedCountingTM_eq_zero]; exact integral_zero _ _)
    ⟨1, 2, zero_le_one, by norm_num, fun ω ↦ ?_⟩
  rw [one_mul, abs_of_nonneg (boundedCountingTM_nonneg T M lam ω)]
  have hle := boundedCountingTM_le_canonN T M lam ω
  have hfin := ω.finite_inter (isBounded_rectTM T M)
  have hcanon : (canonN ω (rectTM T M)).toReal = ((ω.pts ∩ rectTM T M).ncard : ℝ) := by
    rw [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M),
      hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.toReal_natCast,
      Set.ncard_eq_toFinset_card _ hfin]
  rw [hcanon] at hle
  have hnat : (ω.pts ∩ rectTM T M).ncard ≤ 2 ^ (ω.pts ∩ rectTM T M).ncard :=
    Nat.le_of_lt Nat.lt_two_pow_self
  exact hle.trans (by exact_mod_cast hnat)

private lemma addFinset_window_Iio_insert_of_not_lt {n : ℕ} {x : Fin n → SpaceX}
    {s : ℝ≥0} {j : Fin n} (hj : ¬ (x j).1 < s) (J : Finset (Fin n)) (ω : ConfigX) :
    (addFinset x (insert j J) ω).window (Set.Iio s ×ˢ Set.univ) =
      (addFinset x J ω).window (Set.Iio s ×ˢ Set.univ) := by
  ext z
  simp only [PointConfig.pts_window, addFinset_def, PointConfig.pts_union, Set.mem_inter_iff,
    Set.mem_union, Finset.coe_insert, Set.image_insert_eq, Set.mem_insert_iff, Finset.coe_image,
    Set.mem_image, Finset.mem_coe, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]
  constructor
  · rintro ⟨hz | rfl | ⟨i, hi, rfl⟩, hzs⟩
    · exact ⟨Or.inl hz, hzs⟩
    · exact absurd hzs hj
    · exact ⟨Or.inr ⟨i, hi, rfl⟩, hzs⟩
  · rintro ⟨hz | ⟨i, hi, rfl⟩, hzs⟩
    · exact ⟨Or.inl hz, hzs⟩
    · exact ⟨Or.inr (Or.inr ⟨i, hi, rfl⟩), hzs⟩

private lemma addFinset_map_castSucc_pc {n : ℕ} (x : Fin (n + 1) → SpaceX)
    (K : Finset (Fin n)) (ω : ConfigX) :
    addFinset x (K.map Fin.castSuccEmb) ω = addFinset (Fin.init x) K ω := by
  ext z
  simp only [addFinset_def, PointConfig.pts_union, Set.mem_union, Finset.coe_image, Finset.coe_map,
    Fin.coe_castSuccEmb, Set.mem_image, Finset.mem_coe, Fin.init_def]
  constructor
  · rintro (hz | ⟨j, ⟨i, hi, rfl⟩, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (hz | ⟨i, hi, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨i.castSucc, ⟨i, hi, rfl⟩, rfl⟩

/-- **Equation `\label{eq:DH}` (`main.tex:706`)**: iterated Malliavin derivative of
`boundedCountingTM T M lam` along a strictly time-ordered tuple `x : Fin (k + 1) → SpaceX` in
`(0, T] × [0, M]` disjoint from `ω.pts`. -/
theorem iterDiff_boundedCountingTM_of_strictMono {T M : ℝ≥0} {lam : ℝ≥0 → ConfigX → ℝ}
    (hpred : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (Set.Iio s ×ˢ Set.univ)) = lam s ω)
    {k : ℕ} {x : Fin (k + 1) → SpaceX} (hpos : ∀ i, 0 < (x i).1)
    (hrect : ∀ i, x i ∈ rectTM T M) (hmono : StrictMono (fun i ↦ (x i).1))
    {ω : ConfigX} (hnot : ∀ i, x i ∉ ω.pts) :
    iterDiff x (boundedCountingTM T M lam) ω =
      iterDiff (Fin.init x)
        (fun η ↦ if ((x (Fin.last k)).2 : ℝ) ≤ lam (x (Fin.last k)).1 η then (1 : ℝ) else 0) ω +
      ∑' z : (ω.pts ∩ rectTM T M : Set SpaceX),
        if (0 : ℝ≥0) < z.1.1 then
          iterDiff x (fun η ↦ if (z.1.2 : ℝ) ≤ lam z.1.1 η then (1 : ℝ) else 0) ω
        else 0 := by
  classical
  let φ (z : SpaceX) (η : ConfigX) : ℝ := if (z.2 : ℝ) ≤ lam z.1 η then 1 else 0
  let ψ (z : SpaceX) (η : ConfigX) : ℝ :=
    if (0 : ℝ≥0) < z.1 ∧ (z.2 : ℝ) ≤ lam z.1 η then 1 else 0
  have hx_inj : Function.Injective x := fun i j hij ↦
    hmono.injective (congrArg Prod.fst hij)
  have hfin := ω.finite_inter (isBounded_rectTM T M)
  have := hfin.to_subtype
  have := Fintype.ofFinite (ω.pts ∩ rectTM T M : Set SpaceX)
  have hsplit_J : ∀ J : Finset (Fin (k + 1)),
      boundedCountingTM T M lam (addFinset x J ω) =
        (∑ i ∈ J, φ (x i) (addFinset x J ω)) +
          ∑ z : (ω.pts ∩ rectTM T M : Set SpaceX), ψ z.1 (addFinset x J ω) := fun J ↦ by
    let f : SpaceX → ℝ := fun z ↦ ψ z (addFinset x J ω)
    have hpts : (addFinset x J ω).pts ∩ rectTM T M =
        (Finset.image x J : Set SpaceX) ∪ (ω.pts ∩ rectTM T M) := by
      ext z
      simp only [addFinset_def, PointConfig.pts_union, Set.mem_inter_iff, Set.mem_union,
        Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨hz, hzR⟩ ↦ hz.elim (fun h ↦ Or.inr ⟨h, hzR⟩) Or.inl,
        fun h ↦ h.elim (fun ⟨i, hi, heq⟩ ↦ ⟨Or.inr ⟨i, hi, heq⟩, heq ▸ hrect i⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩)⟩
    have hdisj : Disjoint (Finset.image x J : Set SpaceX) (ω.pts ∩ rectTM T M) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz1) with ⟨i, _, rfl⟩
        exact hnot i hz2.1
    have hsum1 : Summable ((Finset.image x J : Set SpaceX).indicator f) :=
      summable_of_ne_finset_zero (s := Finset.image x J) fun z hz ↦
        Set.indicator_of_notMem (Finset.mem_coe.not.mpr hz) f
    have hsum2 : Summable ((ω.pts ∩ rectTM T M).indicator f) :=
      summable_of_ne_finset_zero (s := hfin.toFinset) fun z hz ↦
        Set.indicator_of_notMem (hfin.mem_toFinset.not.mp hz) f
    rw [boundedCountingTM_apply,
      tsum_subtype ((addFinset x J ω).pts ∩ rectTM T M) f, hpts,
      Set.indicator_union_of_disjoint hdisj f, Summable.tsum_add hsum1 hsum2,
      ← tsum_subtype (ω.pts ∩ rectTM T M) f]
    congr 1
    · rw [tsum_eq_sum (s := Finset.image x J) fun z hz ↦
          Set.indicator_of_notMem (Finset.mem_coe.not.mpr hz) f,
        Finset.sum_congr rfl fun z hz ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hz) f,
        Finset.sum_image fun a _ b _ hab ↦ hx_inj hab]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [f, ψ, φ]; simp [hpos i]
    · exact tsum_fintype _
  rw [iterDiff_eq_sum_powerset]
  simp_rw [hsplit_J, mul_add, Finset.sum_add_distrib]
  congr 1
  · have hswap : (∑ J : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - J.card) *
          ∑ i ∈ J, φ (x i) (addFinset x J ω)) =
        ∑ i : Fin (k + 1), ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (k + 1)) ↦ i ∈ J),
          (-1 : ℝ) ^ (k + 1 - J.card) * φ (x i) (addFinset x J ω) := by
      have h1 : ∀ J : Finset (Fin (k + 1)),
          (-1 : ℝ) ^ (k + 1 - J.card) * (∑ i ∈ J, φ (x i) (addFinset x J ω)) =
            ∑ i : Fin (k + 1), if i ∈ J then
              (-1 : ℝ) ^ (k + 1 - J.card) * φ (x i) (addFinset x J ω) else 0 := fun J ↦ by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp) (fun _ _ ↦ rfl)
      rw [Finset.sum_congr rfl (fun J _ ↦ h1 J), Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
    rw [hswap]
    have hvanish : ∀ i : Fin (k + 1), i ≠ Fin.last k →
        (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (k + 1)) ↦ i ∈ J),
          (-1 : ℝ) ^ (k + 1 - J.card) * φ (x i) (addFinset x J ω)) = 0 := fun i hi ↦ by
      let S_i := Finset.univ.filter (fun J : Finset (Fin (k + 1)) ↦ i ∈ J)
      rw [← Finset.sum_filter_add_sum_filter_not S_i (fun J ↦ Fin.last k ∈ J)]
      have hlt : (x i).1 < (x (Fin.last k)).1 := hmono (Fin.lt_last_iff_ne_last.mpr hi)
      have hnotlt : ¬ (x (Fin.last k)).1 < (x i).1 := not_lt.mpr hlt.le
      have hpair : (∑ J ∈ S_i.filter (fun J ↦ Fin.last k ∈ J),
            (-1 : ℝ) ^ (k + 1 - J.card) * φ (x i) (addFinset x J ω)) =
          - ∑ J ∈ S_i.filter (fun J ↦ Fin.last k ∉ J),
            (-1 : ℝ) ^ (k + 1 - J.card) * φ (x i) (addFinset x J ω) := by
        rw [← Finset.sum_neg_distrib]
        symm
        refine Finset.sum_bij (fun J _ ↦ insert (Fin.last k) J) ?_ ?_ ?_ ?_
        · intro J hJ
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
          exact ⟨Finset.mem_insert_of_mem hJ.1, Finset.mem_insert_self _ _⟩
        · intro J₁ hJ₁ J₂ hJ₂ heq
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hJ₁ hJ₂
          have := congrArg (fun K ↦ K.erase (Fin.last k)) heq
          simpa [Finset.erase_insert hJ₁.2, Finset.erase_insert hJ₂.2] using this
        · intro J hJ
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
          refine ⟨J.erase (Fin.last k), ?_, Finset.insert_erase hJ.2⟩
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Finset.mem_erase.mpr ⟨hi, hJ.1⟩, Finset.notMem_erase _ _⟩
        · intro J hJ
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
          have hcard_lt : J.card < k + 1 := by
            have hss : J ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun hU ↦
              hJ.2 (hU ▸ Finset.mem_univ _))
            simpa using Finset.card_lt_card hss
          have hcard_ins : (insert (Fin.last k) J).card = J.card + 1 :=
            Finset.card_insert_of_notMem hJ.2
          have hexp : k + 1 - J.card = (k + 1 - (insert (Fin.last k) J).card) + 1 := by omega
          have hphi : φ (x i) (addFinset x (insert (Fin.last k) J) ω) =
              φ (x i) (addFinset x J ω) := by
            dsimp only [φ]
            have hT : (x i).1 ≤ T := (mem_rectTM_iff.mp (hrect i)).1
            rw [← hpred (x i).1 hT (addFinset x (insert (Fin.last k) J) ω),
              ← hpred (x i).1 hT (addFinset x J ω),
              addFinset_window_Iio_insert_of_not_lt hnotlt J ω]
          rw [hphi, hexp, pow_succ]; ring
      rw [hpair, neg_add_cancel]
    rw [Finset.sum_eq_single (Fin.last k) (fun i _ hi ↦ hvanish i hi)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [iterDiff_eq_sum_powerset]
    symm
    refine Finset.sum_bij (fun K _ ↦ insert (Fin.last k) (K.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
    · intro K _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_insert_self _ _
    · intro K₁ _ K₂ _ heq
      have hnot₁ : Fin.last k ∉ K₁.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
        intro i _; exact Fin.castSucc_ne_last i
      have hnot₂ : Fin.last k ∉ K₂.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
        intro i _; exact Fin.castSucc_ne_last i
      have her := congrArg (fun K ↦ K.erase (Fin.last k)) heq
      rw [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at her
      exact Finset.map_injective Fin.castSuccEmb her
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      let K : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.castSucc ∈ J)
      refine ⟨K, Finset.mem_univ _, ?_⟩
      ext j
      simp only [K, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.coe_castSuccEmb]
      refine Fin.lastCases (by simp [hJ]) (fun i ↦ by simp [Fin.castSucc_ne_last i]) j
    · intro K _
      have hnotK : Fin.last k ∉ K.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
        intro i _; exact Fin.castSucc_ne_last i
      have hcard : (insert (Fin.last k) (K.map Fin.castSuccEmb)).card = K.card + 1 := by
        rw [Finset.card_insert_of_notMem hnotK, Finset.card_map]
      have hphi : φ (x (Fin.last k))
          (addFinset x (insert (Fin.last k) (K.map Fin.castSuccEmb)) ω) =
          φ (x (Fin.last k)) (addFinset (Fin.init x) K ω) := by
        dsimp only [φ]
        have hT : (x (Fin.last k)).1 ≤ T := (mem_rectTM_iff.mp (hrect (Fin.last k))).1
        rw [← hpred (x (Fin.last k)).1 hT (addFinset x (insert (Fin.last k)
            (K.map Fin.castSuccEmb)) ω),
          ← hpred (x (Fin.last k)).1 hT (addFinset (Fin.init x) K ω),
          addFinset_window_Iio_insert_of_not_lt (lt_irrefl _) (K.map Fin.castSuccEmb) ω,
          addFinset_map_castSucc_pc]
      rw [hcard, Nat.add_sub_add_right, hphi]
  · rw [tsum_fintype]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : (0 : ℝ≥0) < z.1.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, iterDiff_eq_sum_powerset]
      exact Finset.sum_congr rfl fun J _ ↦ by dsimp only [ψ, φ]; simp [hz]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      exact Finset.sum_eq_zero fun J _ ↦ by dsimp only [ψ]; simp [hz]

/-- Specialization of `iterDiff_boundedCountingTM_of_strictMono` on configurations with no points in
`rectTM T M` (`canonN ω (rectTM T M) = 0`). -/
theorem iterDiff_boundedCountingTM_of_disjoint {T M : ℝ≥0} {lam : ℝ≥0 → ConfigX → ℝ}
    (hpred : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (Set.Iio s ×ˢ Set.univ)) = lam s ω)
    {k : ℕ} {x : Fin (k + 1) → SpaceX} (hpos : ∀ i, 0 < (x i).1)
    (hrect : ∀ i, x i ∈ rectTM T M) (hmono : StrictMono (fun i ↦ (x i).1))
    {ω : ConfigX} (hdisj : ω.pts ∩ rectTM T M = ∅) :
    iterDiff x (boundedCountingTM T M lam) ω =
      iterDiff (Fin.init x)
        (fun η ↦ if ((x (Fin.last k)).2 : ℝ) ≤ lam (x (Fin.last k)).1 η then (1 : ℝ) else 0) ω := by
  have hnot : ∀ i, x i ∉ ω.pts := fun i hi ↦ by
    have : x i ∈ ω.pts ∩ rectTM T M := ⟨hi, hrect i⟩
    rw [hdisj] at this; exact this
  rw [iterDiff_boundedCountingTM_of_strictMono hpred hpos hrect hmono hnot]
  have hempty : IsEmpty (ω.pts ∩ rectTM T M : Set SpaceX) := ⟨fun z ↦ by rw [hdisj] at z; exact z.2⟩
  simp

/-- **Equation `\label{eq:ckcounting}` (`main.tex:688`)**: explicit formula for the `(k + 1)`-th
pseudo-chaotic coefficient of `boundedCountingTM T M lam` at every tuple `x` in `(0, T] × [0, M]`
with pairwise distinct event times. -/
theorem pseudoChaosCoeffTM_boundedCountingTM_eq (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hpred : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (Set.Iio s ×ˢ Set.univ)) = lam s ω)
    {k : ℕ} {x : Fin (k + 1) → SpaceX} (hpos : ∀ i, 0 < (x i).1)
    (hrect : ∀ i, x i ∈ rectTM T M) (hinj_fst : Function.Injective (fun i ↦ (x i).1)) :
    pseudoChaosCoeffTM T M (k + 1) (boundedCountingTM T M lam) x =
      ∫ ω, vanishingDensity T M ω *
        iterDiff (Fin.init (orderByTime x))
          (fun η ↦ if (((orderByTime x) (Fin.last k)).2 : ℝ) ≤
            lam ((orderByTime x) (Fin.last k)).1 η then (1 : ℝ) else 0) ω ∂poissonP := by
  rw [← (isSymmetricFun_pseudoChaosCoeffTM T M (k + 1)
    (boundedCountingTM T M lam)).apply_orderByTime x, pseudoChaosCoeffTM_apply]
  have hpos' : ∀ i, 0 < (orderByTime x i).1 := fun i ↦ by
    rw [orderByTime_eq_comp_perm]; exact hpos (orderByTimePerm x i)
  have hrect' : ∀ i, orderByTime x i ∈ rectTM T M := fun i ↦ by
    rw [orderByTime_eq_comp_perm]; exact hrect (orderByTimePerm x i)
  have hmono' : StrictMono (fun i ↦ (orderByTime x i).1) :=
    (monotone_fst_orderByTime x).strictMono_of_injective (by
      rw [orderByTime_eq_comp_perm]; exact hinj_fst.comp (orderByTimePerm x).injective)
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  by_cases h0 : canonN ω (rectTM T M) = 0
  · have hdisj : ω.pts ∩ rectTM T M = ∅ := by
      rwa [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M), ENat.toENNReal_eq_zero,
        Set.encard_eq_zero] at h0
    rw [iterDiff_boundedCountingTM_of_disjoint hpred hpos' hrect' hmono' hdisj]
  · rw [vanishingDensity_eq_zero_of_ne_zero h0, zero_mul, zero_mul]

/-- First-order (`k = 1`) specialization of `pseudoChaosCoeffTM_boundedCountingTM_eq`:
$c_1(t, \theta) = \mathbb{E}[L^{T,M} \mathbf{1}_{\theta \le \lambda_t}]$. -/
theorem pseudoChaosCoeffTM_boundedCountingTM_one (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hpred : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (Set.Iio s ×ˢ Set.univ)) = lam s ω)
    {x : Fin 1 → SpaceX} (hpos : 0 < (x 0).1) (hrect : x 0 ∈ rectTM T M) :
    pseudoChaosCoeffTM T M 1 (boundedCountingTM T M lam) x =
      ∫ ω, vanishingDensity T M ω *
        (if ((x 0).2 : ℝ) ≤ lam (x 0).1 ω then (1 : ℝ) else 0) ∂poissonP := by
  have h := pseudoChaosCoeffTM_boundedCountingTM_eq T M hpred (k := 0) (x := x)
    (fun i ↦ by rw [Fin.eq_zero i]; exact hpos)
    (fun i ↦ by rw [Fin.eq_zero i]; exact hrect)
    (fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j])
  rw [h]
  have hord : orderByTime x (Fin.last 0) = x 0 := by
    rw [orderByTime_eq_comp_perm, Function.comp_apply, Fin.eq_zero (orderByTimePerm x _)]
  simp_rw [iterDiff_zero, hord]

private lemma lebesgueX_fst_eq_zero (t : ℝ≥0) :
    lebesgueX {z : SpaceX | z.1 = t} = 0 := by
  have heq : {z : SpaceX | z.1 = t} = {t} ×ˢ Set.univ := by ext z; simp
  rw [heq, lebesgueX_def, Measure.prod_prod, measure_singleton, zero_mul]

/-- Almost every tuple under `rectMeasureTM T M j` has strictly positive event times, lies in
`(rectTM T M)^j`, and has pairwise distinct event times. -/
theorem ae_rectMeasureTM_pos_and_injective_fst (T M : ℝ≥0) (j : ℕ) :
    ∀ᵐ x ∂rectMeasureTM T M j,
      (∀ i, 0 < (x i).1) ∧ (∀ i, x i ∈ rectTM T M) ∧ Function.Injective (fun i ↦ (x i).1) := by
  have hpos_sp : ∀ᵐ x ∂spaceMeasure j, ∀ i : Fin j, 0 < (x i).1 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    rcases j with _ | d
    · exact Fin.elim0 i
    · rw [ae_iff]
      have hset : {x : Fin (d + 1) → SpaceX | ¬ 0 < (x i).1} =
          {x : Fin (d + 1) → SpaceX | (x i).1 = 0} := by ext x; simp [pos_iff_ne_zero]
      rw [hset]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ SpaceX) i
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ lebesgueX) i
      have hms : MeasurableSet {x : Fin (d + 1) → SpaceX | (x i).1 = 0} :=
        measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i)) measurable_const
      have hpre : e.symm ⁻¹' {x : Fin (d + 1) → SpaceX | (x i).1 = 0} =
          {z : SpaceX | z.1 = 0} ×ˢ Set.univ := by
        ext ⟨z, y⟩; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      rw [spaceMeasure_def, ← hmp.symm.measure_preimage hms.nullMeasurableSet, hpre,
        Measure.prod_prod, lebesgueX_fst_eq_zero, zero_mul]
  have hinj_sp : ∀ᵐ x ∂spaceMeasure j, Function.Injective (fun i : Fin j ↦ (x i).1) := by
    have hall : ∀ p : Fin j × Fin j, ∀ᵐ x ∂spaceMeasure j,
        p.1 ≠ p.2 → (x p.1).1 ≠ (x p.2).1 := by
      rintro ⟨i, l⟩
      by_cases hil : i = l
      · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne hil)
      · have hae : ∀ᵐ x ∂spaceMeasure j, (x i).1 ≠ (x l).1 := by
          rw [ae_iff]
          simp only [not_ne_iff]
          rcases j with _ | d
          · exact Fin.elim0 i
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hil)
            let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ SpaceX) i
            have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ lebesgueX) i
            have hms : MeasurableSet {x : Fin (d + 1) → SpaceX |
                (x i).1 = (x (i.succAbove l')).1} :=
              measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i))
                (measurable_fst.comp (measurable_pi_apply _))
            have hpre : e.symm ⁻¹' {x : Fin (d + 1) → SpaceX |
                (x i).1 = (x (i.succAbove l')).1} =
                {p : SpaceX × (Fin d → SpaceX) | p.1.1 = (p.2 l').1} := by
              ext ⟨z, y⟩; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
            have hms2 : MeasurableSet {p : SpaceX × (Fin d → SpaceX) | p.1.1 = (p.2 l').1} :=
              measurableSet_eq_fun (measurable_fst.comp measurable_fst)
                (measurable_fst.comp ((measurable_pi_apply l').comp measurable_snd))
            rw [spaceMeasure_def, ← hmp.symm.measure_preimage hms.nullMeasurableSet, hpre,
              Measure.prod_apply_symm hms2]
            have hsec : ∀ y : Fin d → SpaceX,
                (fun z : SpaceX ↦ (z, y)) ⁻¹'
                  {p : SpaceX × (Fin d → SpaceX) | p.1.1 = (p.2 l').1} =
                  {z : SpaceX | z.1 = (y l').1} := fun y ↦ by ext z; simp
            simp_rw [hsec, lebesgueX_fst_eq_zero]; simp
        filter_upwards [hae] with x hx _ using hx
    filter_upwards [ae_all_iff.mpr hall] with x hx i l heq
    by_contra hne; exact hx (i, l) hne heq
  have hmem_box : ∀ᵐ x ∂(spaceMeasure j).restrict (rectBox T M j), ∀ i, x i ∈ rectTM T M := by
    filter_upwards [ae_restrict_mem (measurableSet_rectBox T M j)] with x hx i
    exact (mem_rectBox_iff.mp hx) i
  rw [rectMeasureTM_eq_restrict_rectBox]
  exact (ae_restrict_of_ae hpos_sp).and (hmem_box.and (ae_restrict_of_ae hinj_sp))

/-- Almost-everywhere version of `pseudoChaosCoeffTM_boundedCountingTM_eq` under
`rectMeasureTM T M (k + 1)`. -/
theorem ae_pseudoChaosCoeffTM_boundedCountingTM_eq (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hpred : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (Set.Iio s ×ˢ Set.univ)) = lam s ω)
    (k : ℕ) :
    ∀ᵐ x ∂rectMeasureTM T M (k + 1),
      pseudoChaosCoeffTM T M (k + 1) (boundedCountingTM T M lam) x =
        ∫ ω, vanishingDensity T M ω *
          iterDiff (Fin.init (orderByTime x))
            (fun η ↦ if (((orderByTime x) (Fin.last k)).2 : ℝ) ≤
              lam ((orderByTime x) (Fin.last k)).1 η then (1 : ℝ) else 0) ω ∂poissonP := by
  filter_upwards [ae_rectMeasureTM_pos_and_injective_fst T M (k + 1)] with x ⟨hpos, hrect, hinj⟩
  exact pseudoChaosCoeffTM_boundedCountingTM_eq T M hpred hpos hrect hinj

/-- **Theorem 3.14 (`\label{th:pseudochaoticcounting}`)**: any counting process `boundedCountingTM
T M lam` with measurable, `rectTM T M`-window-invariant, strictly-predictable intensity `lam`
belongs to $\mathcal{P}^{T,M}$, admits the canonical pseudo-chaotic expansion with kernels
`pseudoChaosCoeffTM T M k (boundedCountingTM T M lam)`, and its kernels satisfy
`\label{eq:ckcounting}` at every tuple in `(0, T] × [0, M]` with distinct event times (and
`rectMeasureTM`-almost everywhere). -/
theorem theorem_pseudochaotic_counting (T M : ℝ≥0) {lam : ℝ≥0 → ConfigX → ℝ}
    (hlam_meas : Measurable (Function.uncurry lam))
    (hwin : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (rectTM T M)) = lam s ω)
    (hpred : ∀ s ≤ T, ∀ ω : ConfigX, lam s (ω.window (Set.Iio s ×ˢ Set.univ)) = lam s ω) :
    HasPseudoChaoticExpansionTM T M (boundedCountingTM T M lam)
        (fun k ↦ pseudoChaosCoeffTM T M k (boundedCountingTM T M lam)) ∧
      boundedCountingTM T M lam ∈ pseudoChaoticSetTM T M ∧
      (∀ (k : ℕ) (x : Fin (k + 1) → SpaceX),
        (∀ i, 0 < (x i).1) → (∀ i, x i ∈ rectTM T M) →
        Function.Injective (fun i ↦ (x i).1) →
        pseudoChaosCoeffTM T M (k + 1) (boundedCountingTM T M lam) x =
          ∫ ω, vanishingDensity T M ω *
            iterDiff (Fin.init (orderByTime x))
              (fun η ↦ if (((orderByTime x) (Fin.last k)).2 : ℝ) ≤
                lam ((orderByTime x) (Fin.last k)).1 η then (1 : ℝ) else 0) ω ∂poissonP) ∧
      (∀ k : ℕ, ∀ᵐ x ∂rectMeasureTM T M (k + 1),
        pseudoChaosCoeffTM T M (k + 1) (boundedCountingTM T M lam) x =
          ∫ ω, vanishingDensity T M ω *
            iterDiff (Fin.init (orderByTime x))
              (fun η ↦ if (((orderByTime x) (Fin.last k)).2 : ℝ) ≤
                lam ((orderByTime x) (Fin.last k)).1 η then (1 : ℝ) else 0) ω ∂poissonP) :=
  have hexp := hasPseudoChaoticExpansionTM_boundedCountingTM T M hlam_meas hwin
  ⟨hexp, (mem_pseudoChaoticSetTM_iff T M _).mpr ⟨_, hexp⟩,
    fun _ _ hpos hrect hinj ↦ pseudoChaosCoeffTM_boundedCountingTM_eq T M hpred hpos hrect hinj,
    fun k ↦ ae_pseudoChaosCoeffTM_boundedCountingTM_eq T M hpred k⟩

end Papers.arxiv_2209_01972
