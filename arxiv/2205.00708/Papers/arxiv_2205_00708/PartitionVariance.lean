module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2205_00708.PartitionOrder

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fintype

/-!
# Partition Variance Bound for Hoeffding Tensors

Establishes the exponential path-count upper bound `partitionPathCount P Q ≤ exp s` and the
resulting quadratic variance bound over partial-injective restrictions for Hoeffding tensors.

## Main declarations

- `Papers.«arxiv-2205.00708».partitionPathCount_le_exp`: path count upper bound `exp s`.
- `Papers.«arxiv-2205.00708».quadrupleSet`, `abs_sum_hoeffding_quad_le`,
  `sum_hoeffding_quad_le`, `hoeffding_quad_nontrivial_witness`: main quadratic variance bound and
  nontrivial positive witness.

## Source correspondence

- `Tensors-v3.tex`: `\label{p5.1}`, `\label{e5.1}`,
  `\label{f5.5}`, `\label{subsec5.7}`–`\label{subsec5.8}` (`\label{e5.18}`–`\label{e5.24}`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2205_00708

/-! ## Estimating the Number of Paths -/

section PathCountBound
variable {s : ℕ}
private def cellPathWeight (P : PairPartition s) (Y : Finset (Bool × Fin s)) : ℕ :=
  if ∃ X ∈ P.parts, X ⊆ Y ∧ 2 ≤ X.card then 1 else Y.card - 1
private lemma exists_unique_large_part_of_partitionLe {P Q : PairPartition s}
    (h : PartitionLe Q P) : ∀ Y ∈ Q.parts, ∀ X₁ ∈ P.parts, ∀ X₂ ∈ P.parts,
      X₁ ⊆ Y → X₂ ⊆ Y → 2 ≤ X₁.card → 2 ≤ X₂.card → X₁ = X₂ := by
  induction h with
  | refl =>
    intro Y hY X₁ hX₁ X₂ hX₂ hsub₁ hsub₂ _ _
    obtain ⟨u₁, hu₁⟩ := P.nonempty_of_mem_parts hX₁; obtain ⟨u₂, hu₂⟩ := P.nonempty_of_mem_parts hX₂
    exact (P.eq_of_mem_parts hX₁ hY hu₁ (hsub₁ hu₁)).trans
      (P.eq_of_mem_parts hX₂ hY hu₂ (hsub₂ hu₂)).symm
  | tail hle hstep ih =>
    rename_i R S
    obtain ⟨hR, Z, hZ, _, rfl⟩ := (partitionStep_iff_exists_mergeMinSingleton S R).1 hstep
    obtain ⟨u, hcell, _, _⟩ := exists_minSingletonCell hR
    intro Y hY X₁ hX₁ X₂ hX₂ hsub₁ hsub₂ hc₁ hc₂
    obtain ⟨A₁, hA₁, hXA₁⟩ := partitionLe_refines hle hX₁
    obtain ⟨A₂, hA₂, hXA₂⟩ := partitionLe_refines hle hX₂
    have hAne : ∀ {A X}, X ⊆ A → 2 ≤ X.card → A ≠ minSingletonCell R := fun hXA hc heq ↦ by
      have := hc.trans (card_le_card hXA); rw [heq, hcell] at this; simp at this
    have hAY : ∀ {X A}, X ∈ P.parts → A ∈ R.parts → X ⊆ A → X ⊆ Y → A ⊆ Y := by
      intro X A hX hA hXA hXY; obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts hX
      obtain ⟨Y', hY', hAY'⟩ := partitionStep_refines hstep hA
      exact ((mergeMinSingleton R Z hR hZ).eq_of_mem_parts hY hY' (hXY hw) (hAY' (hXA hw))).symm ▸
        hAY'
    have hAeq : A₁ = A₂ := by
      rcases mem_insert.1 hY with rfl | hY'
      · have hsubZ : ∀ A ∈ R.parts, A ≠ minSingletonCell R → A ⊆ Z ∪ minSingletonCell R →
            A = Z := fun A hA hAne' hAZ ↦ by
          obtain ⟨w, hw⟩ := R.nonempty_of_mem_parts hA
          rcases mem_union.1 (hAZ hw) with hwZ | hwM
          · exact R.eq_of_mem_parts hA hZ hw hwZ
          · exact absurd (R.eq_of_mem_parts hA (minSingletonCell_mem_parts hR) hw hwM) hAne'
        exact (hsubZ A₁ hA₁ (hAne hXA₁ hc₁) (hAY hX₁ hA₁ hXA₁ hsub₁)).trans
          (hsubZ A₂ hA₂ (hAne hXA₂ hc₂) (hAY hX₂ hA₂ hXA₂ hsub₂)).symm
      · have hYR := (mem_erase.1 (mem_erase.1 hY').2).2
        obtain ⟨w₁, hw₁⟩ := R.nonempty_of_mem_parts hA₁
        obtain ⟨w₂, hw₂⟩ := R.nonempty_of_mem_parts hA₂
        exact (R.eq_of_mem_parts hA₁ hYR hw₁ (hAY hX₁ hA₁ hXA₁ hsub₁ hw₁)).trans
          (R.eq_of_mem_parts hA₂ hYR hw₂ (hAY hX₂ hA₂ hXA₂ hsub₂ hw₂)).symm
    exact ih A₁ hA₁ X₁ hX₁ X₂ hX₂ hXA₁ (hAeq ▸ hXA₂) hc₁ hc₂
private lemma merge_union_subset_part {P Q : PairPartition s} (hP : P ∉ finalPartitions s)
    {X : Finset (Bool × Fin s)} (hX : X ∈ P.parts) {u : Bool × Fin s}
    (hM : minSingletonCell P = {u}) (hle : PartitionLe Q (mergeMinSingleton P X hP hX)) :
    X ∪ minSingletonCell P ⊆ Q.part u := by
  obtain ⟨Z, hZ, hsub⟩ := partitionLe_refines hle (mem_insert_self _ _)
  exact (Q.eq_of_mem_parts hZ (Q.part_mem.2 (mem_univ u))
    (hsub (mem_union_right _ (hM ▸ mem_singleton_self u))) (Q.mem_part (mem_univ u))) ▸ hsub
private lemma card_union_minSingleton_ge_two {P : PairPartition s} (hP : P ∉ finalPartitions s)
    {X : Finset (Bool × Fin s)} (hX : X ∈ P.parts) (hne : X ≠ minSingletonCell P)
    {u : Bool × Fin s} (hM : minSingletonCell P = {u}) : 2 ≤ (X ∪ minSingletonCell P).card := by
  have hd : Disjoint X (minSingletonCell P) := P.disjoint hX (minSingletonCell_mem_parts hP) hne
  rw [card_union_of_disjoint hd, hM, card_singleton]
  have := card_pos.2 (P.nonempty_of_mem_parts hX); omega
private lemma partitionPathCount_le_prod_cellPathWeight {P Q : PairPartition s}
    (hQ : Q ∈ succFinPartitions P) :
    partitionPathCount P Q ≤ ∏ Y ∈ Q.parts, cellPathWeight P Y := by
  classical
  induction hn : P.parts.card using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    obtain ⟨hle, hQfin⟩ := mem_succFinPartitions_iff.1 hQ
    by_cases hPQ : P = Q
    · subst hPQ; rw [partitionPathCount_self]
      refine le_of_eq (prod_eq_one fun Y hY ↦ ?_).symm
      have hex : ∃ X ∈ P.parts, X ⊆ Y ∧ 2 ≤ X.card :=
        ⟨Y, hY, subset_rfl, mem_finalPartitions_iff.1 hQfin Y hY⟩
      simp [cellPathWeight, hex]
    · have hPnf : P ∉ finalPartitions s := fun hPfin ↦ by
        cases hle using Relation.ReflTransGen.head_induction_on with
        | refl => exact hPQ rfl | head hstep _ => exact hstep.1 hPfin
      obtain ⟨u, hM, _, _⟩ := exists_minSingletonCell hPnf
      let Y₀ := Q.part u; have hY₀ : Y₀ ∈ Q.parts := Q.part_mem.2 (mem_univ u)
      let activeR := (succOnePartitions P).filter fun R ↦ PartitionLe Q R
      have hsum_eq : partitionPathCount P Q = ∑ R ∈ activeR, partitionPathCount R Q := by
        rw [partitionPathCount_eq_sum_succOne hPQ]; symm
        refine sum_subset (filter_subset _ _) fun R hR hnot ↦
          partitionPathCount_eq_zero_of_not_le fun hleR ↦ hnot (mem_filter.2 ⟨hR, hleR⟩)
      have hbound_R : ∀ R ∈ activeR,
          partitionPathCount R Q ≤ ∏ Y ∈ Q.parts.erase Y₀, cellPathWeight P Y := fun R hR ↦ by
        have hstep := mem_succOnePartitions_iff.1 (mem_filter.1 hR).1
        have hQle := (mem_filter.1 hR).2
        obtain ⟨_, X₂, hX₂, hne, rfl⟩ := (partitionStep_iff_exists_mergeMinSingleton R P).1 hstep
        have hUY₀ := merge_union_subset_part hPnf hX₂ hM hQle; have := partitionStep_card hstep
        have hih := ih (mergeMinSingleton P X₂ hPnf hX₂).parts.card (by omega)
          (mem_succFinPartitions_iff.2 ⟨hQle, hQfin⟩) rfl
        have hY₀w : cellPathWeight (mergeMinSingleton P X₂ hPnf hX₂) Y₀ = 1 := by
          have hex : ∃ X ∈ (mergeMinSingleton P X₂ hPnf hX₂).parts, X ⊆ Y₀ ∧ 2 ≤ X.card :=
            ⟨_, mem_insert_self _ _, hUY₀, card_union_minSingleton_ge_two hPnf hX₂ hne hM⟩
          simp [cellPathWeight, hex]
        rw [← mul_prod_erase Q.parts _ hY₀, hY₀w, one_mul] at hih
        refine hih.trans_eq (prod_congr rfl fun Y hY ↦ ?_)
        have hdisj := Q.disjoint (mem_erase.1 hY).2 hY₀ (mem_erase.1 hY).1
        simp only [cellPathWeight]; refine if_congr ⟨?_, ?_⟩ rfl rfl
        · rintro ⟨X, hX, hXY, hc⟩; rcases mem_insert.1 hX with rfl | hX'
          · exact absurd (Q.mem_part (mem_univ u)) (disjoint_left.1 hdisj (hXY (mem_union_right _
                (hM ▸ mem_singleton_self u))))
          · exact ⟨X, (mem_erase.1 (mem_erase.1 hX').2).2, hXY, hc⟩
        · rintro ⟨X, hX, hXY, hc⟩
          have hneX₂ : X ≠ X₂ := fun h ↦ by
            obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts hX₂
            exact disjoint_left.1 hdisj (hXY (h.symm ▸ hw)) (hUY₀ (mem_union_left _ hw))
          have hneM : X ≠ minSingletonCell P := fun h ↦ disjoint_left.1 hdisj
            (hXY (h.symm ▸ hM ▸ mem_singleton_self u)) (Q.mem_part (mem_univ u))
          exact ⟨X, mem_insert_of_mem (mem_erase.2 ⟨hneM, mem_erase.2 ⟨hneX₂, hX⟩⟩), hXY, hc⟩
      have hcard_active : activeR.card ≤ cellPathWeight P Y₀ := by
        unfold cellPathWeight; split_ifs with hlarge
        · obtain ⟨Xbig, hXbig, hXbigY₀, hXbigC⟩ := hlarge
          refine card_le_one.2 fun R₁ hR₁ R₂ hR₂ ↦ ?_
          have hEqBig : ∀ R ∈ activeR, R = mergeMinSingleton P Xbig hPnf hXbig := fun R hR ↦ by
            obtain ⟨_, X, hX, hne, rfl⟩ := (partitionStep_iff_exists_mergeMinSingleton R P).1
              (mem_succOnePartitions_iff.1 (mem_filter.1 hR).1)
            have hleX := (mem_filter.1 hR).2; suffices X = Xbig by subst this; rfl
            by_contra hneB; have hneB' : Xbig ≠ X := fun h ↦ hneB h.symm
            have hXbig_neM : Xbig ≠ minSingletonCell P := fun h ↦ by
              rw [h, hM] at hXbigC; simp at hXbigC
            have hEq := exists_unique_large_part_of_partitionLe hleX Y₀ hY₀
              (X ∪ minSingletonCell P) (mem_insert_self _ _) Xbig
              (mem_insert_of_mem (mem_erase.2 ⟨hXbig_neM, mem_erase.2 ⟨hneB', hXbig⟩⟩))
              (merge_union_subset_part hPnf hX hM hleX) hXbigY₀
              (card_union_minSingleton_ge_two hPnf hX hne hM) hXbigC
            obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts hX
            exact hneB (P.eq_of_mem_parts hX hXbig hw (hEq ▸ mem_union_left _ hw))
          exact (hEqBig R₁ hR₁).trans (hEqBig R₂ hR₂).symm
        · push Not at hlarge
          have hmap : ∀ R ∈ activeR, ∃ v ∈ Y₀.erase u,
              ∃ (hX : ({v} : Finset (Bool × Fin s)) ∈ P.parts),
                R = mergeMinSingleton P {v} hPnf hX := fun R hR ↦ by
            obtain ⟨_, X₂, hX₂, hne, rfl⟩ := (partitionStep_iff_exists_mergeMinSingleton R P).1
              (mem_succOnePartitions_iff.1 (mem_filter.1 hR).1)
            have hX₂Y₀ : X₂ ⊆ Y₀ := subset_union_left.trans
              (merge_union_subset_part hPnf hX₂ hM (mem_filter.1 hR).2)
            have := hlarge X₂ hX₂ hX₂Y₀; have := card_pos.2 (P.nonempty_of_mem_parts hX₂)
            obtain ⟨v, rfl⟩ := card_eq_one.1 (by omega : X₂.card = 1)
            exact ⟨v, mem_erase.2 ⟨fun h ↦ hne (by rw [h, hM]),
              hX₂Y₀ (mem_singleton_self v)⟩, hX₂, rfl⟩
          choose fv hfv using hmap
          have hinj : activeR.card ≤ (Y₀.erase u).card :=
            card_le_card_of_injOn (fun R ↦ if hR : R ∈ activeR then fv R hR else u) (fun R hR ↦ by
                have hR' : R ∈ activeR := hR
                simpa only [mem_coe, hR', ↓reduceDIte] using (hfv R hR').1)
              (fun R₁ hR₁ R₂ hR₂ heq ↦ by
                have h1 : R₁ ∈ activeR := hR₁; have h2 : R₂ ∈ activeR := hR₂
                simp only [h1, h2, ↓reduceDIte] at heq
                obtain ⟨_, hX₁, hEq₁⟩ := hfv R₁ h1; obtain ⟨_, hX₂, hEq₂⟩ := hfv R₂ h2
                rw [hEq₁, hEq₂]; congr 1; exact congrArg singleton heq)
          rwa [card_erase_of_mem (Q.mem_part (mem_univ u))] at hinj
      rw [hsum_eq, ← mul_prod_erase Q.parts _ hY₀]
      exact ((sum_le_sum hbound_R).trans_eq (by simp)).trans (Nat.mul_le_mul_right _ hcard_active)
/-- For every partition `P` and every final successor `Q ∈ SuccFin(P)`,
`partitionPathCount P Q ≤ Real.exp s`. -/
theorem partitionPathCount_le_exp (P Q : PairPartition s) (hQ : Q ∈ succFinPartitions P) :
    (partitionPathCount P Q : ℝ) ≤ Real.exp s := by
  have hQfin := (mem_succFinPartitions_iff.1 hQ).2
  have hcast : (partitionPathCount P Q : ℝ) ≤ ∏ Y ∈ Q.parts, (cellPathWeight P Y : ℝ) := by
    exact_mod_cast partitionPathCount_le_prod_cellPathWeight hQ
  have hle_exp : ∏ Y ∈ Q.parts, (cellPathWeight P Y : ℝ) ≤
      Real.exp ((∑ Y ∈ Q.parts, (cellPathWeight P Y : ℝ)) / Real.exp 1) := by
    rw [sum_div, Real.exp_sum]
    refine prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun Y _ ↦ ?_
    have he := Real.exp_pos 1
    have h1 : (cellPathWeight P Y : ℝ) / Real.exp 1 ≤
        Real.exp ((cellPathWeight P Y : ℝ) / Real.exp 1 - 1) := by
      linarith [Real.add_one_le_exp ((cellPathWeight P Y : ℝ) / Real.exp 1 - 1)]
    have h2 := mul_le_mul_of_nonneg_right h1 he.le
    rwa [div_mul_cancel₀ _ he.ne', ← Real.exp_add, sub_add_cancel] at h2
  have hsum_real : (∑ Y ∈ Q.parts, (cellPathWeight P Y : ℝ)) ≤ (2 * s : ℝ) := by
    have hsum_nat : ∑ Y ∈ Q.parts, cellPathWeight P Y ≤ 2 * s :=
      (sum_le_sum fun Y hY ↦ by
        have := (mem_finalPartitions_iff.1 hQfin) Y hY
        unfold cellPathWeight; split_ifs <;> omega).trans_eq
        (Q.sum_card_parts.trans (by simp [Fintype.card_prod]))
    exact_mod_cast hsum_nat
  have hdiv : (∑ Y ∈ Q.parts, (cellPathWeight P Y : ℝ)) / Real.exp 1 ≤ (s : ℝ) := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  exact hcast.trans (hle_exp.trans (Real.exp_le_exp.2 hdiv))

end PathCountBound

/-! ## Quadratic Variance Bound and Non-Vacuity Witnesses -/

section MainVarianceBound
variable {s n : ℕ}
/-- Index set `M_{t, r}` of quadruples `(i, j, p, q) ∈ ([n]^s_Inj)^4` with `t ⊑ i`, `t ⊑ j`,
`(i, j) ~ (p, q)`, and `|Im(i) ∩ Im(j)| = r`. -/
noncomputable def quadrupleSet (t : Fin s → Option (Fin n)) (r : ℕ) :
    Finset ((Fin s → Fin n) × (Fin s → Fin n) × (Fin s → Fin n) × (Fin s → Fin n)) := by
  classical
  exact univ.filter fun x ↦ Injective x.1 ∧ Injective x.2.1 ∧
    Injective x.2.2.1 ∧ Injective x.2.2.2 ∧
    ExtendsPartial t x.1 ∧ ExtendsPartial t x.2.1 ∧
    (∃ π : Equiv.Perm (Fin n), x.2.2.1 = π ∘ x.1 ∧ x.2.2.2 = π ∘ x.2.1) ∧
    (univ.image x.1 ∩ univ.image x.2.1).card = r
@[simp, grind =] lemma mem_quadrupleSet_iff {t : Fin s → Option (Fin n)} {r : ℕ}
    {x : (Fin s → Fin n) × (Fin s → Fin n) × (Fin s → Fin n) × (Fin s → Fin n)} :
    x ∈ quadrupleSet t r ↔ Injective x.1 ∧ Injective x.2.1 ∧ Injective x.2.2.1 ∧ Injective x.2.2.2 ∧
      ExtendsPartial t x.1 ∧ ExtendsPartial t x.2.1 ∧
      (∃ π : Equiv.Perm (Fin n), x.2.2.1 = π ∘ x.1 ∧ x.2.2.2 = π ∘ x.2.1) ∧
      (univ.image x.1 ∩ univ.image x.2.1).card = r := by
  classical simp [quadrupleSet]
/-- Cells of `P` contained in `{b} × Fin s` (`𝒳₀(P)` for `b = false`, `𝒳₁(P)` for `b = true`). -/
def sideParts (b : Bool) (P : PairPartition s) : Finset (Finset (Bool × Fin s)) :=
  P.parts.filter fun X ↦ ∀ u ∈ X, u.1 = b
private lemma two_mul_card_sideParts_le {t : Fin s → Option (Fin n)} {r : ℕ}
    {P Q : PairPartition s} (hP : P ∈ initialPartitions t r) (hQ : Q ∈ succFinPartitions P)
    (b : Bool) : 2 * (sideParts b Q).card ≤ s - r := by
  obtain ⟨i, j, hi, hj, hinter, _, _, rfl⟩ := mem_initialPartitions_iff.1 hP
  obtain ⟨hle, hQfin⟩ := mem_succFinPartitions_iff.1 hQ
  let fi : Fin s → Fin n := if b then j else i
  let fj : Fin s → Fin n := if b then i else j
  have hfi : Injective fi := by cases b <;> assumption
  have hcard_fi : (univ.image fi).card = s := by
    rw [card_image_of_injective _ hfi, card_univ, Fintype.card_fin]
  have hinter' : (univ.image fi ∩ univ.image fj).card = r := by
    cases b <;> [exact hinter; simpa only [fi, fj, ↓reduceIte, inter_comm] using hinter]
  let freeS := univ.filter fun a : Fin s ↦ fi a ∉ univ.image fj
  have hfree_card : freeS.card = s - r := by
    have hsdiff := card_sdiff_add_card_inter (univ.image fi) (univ.image fj)
    rw [hcard_fi, hinter'] at hsdiff
    have hbij : freeS.card = (univ.image fi \ univ.image fj).card := card_bij (fun a _ ↦ fi a)
      (fun a ha ↦ mem_sdiff.2 ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.1 ha).2⟩)
      (fun _ _ _ _ h ↦ hfi h) (fun v hv ↦ by
        obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv; obtain ⟨a, _, rfl⟩ := mem_image.1 hv1
        exact ⟨a, mem_filter.2 ⟨mem_univ _, hv2⟩, rfl⟩)
    omega
  have hsub : (sideParts b Q).biUnion id ⊆ freeS.image (fun a ↦ (b, a)) := by
    intro u hu; obtain ⟨Y, hY, huY⟩ := mem_biUnion.1 hu
    have hYQ := (mem_filter.1 hY).1; have hYb := (mem_filter.1 hY).2; have hu1 := hYb u huY
    refine mem_image.2 ⟨u.2, mem_filter.2 ⟨mem_univ _, fun him ↦ ?_⟩, Prod.ext hu1.symm rfl⟩
    obtain ⟨c, _, hfc⟩ := mem_image.1 him
    obtain ⟨Z, hZ, hPZ⟩ := partitionLe_refines hle
      ((tuplePairPartition i j).part_mem.2 (mem_univ u))
    have hZY : Z = Y :=
      Q.eq_of_mem_parts hZ hYQ (hPZ ((tuplePairPartition i j).mem_part (mem_univ u))) huY
    have hmemP : (!b, c) ∈ (tuplePairPartition i j).part u := by
      rw [mem_part_tuplePairPartition_iff]; rcases u with ⟨b1, a⟩; simp only at hu1; subst hu1
      cases b1 <;> simpa [fi, fj, tuplePairVal_def] using hfc.symm
    have hnb := hYb (!b, c) (hZY ▸ hPZ hmemP); cases b <;> simp at hnb
  calc 2 * (sideParts b Q).card = ∑ _Y ∈ sideParts b Q, 2 := by simp [mul_comm]
    _ ≤ ((sideParts b Q).biUnion id).card := (sum_le_sum fun Y hY ↦
        (mem_finalPartitions_iff.1 hQfin) Y (mem_filter.1 hY).1).trans_eq
        (card_biUnion (Q.disjoint.subset (filter_subset _ _))).symm
    _ ≤ s - r := (card_le_card hsub).trans (card_image_le.trans_eq hfree_card)
private lemma sum_decodeSide_le (b : Bool) {Q : PairPartition s} (A : Finset (Q.parts → Fin n))
    (Pred : (Fin s → Fin n) → Prop) [DecidablePred Pred]
    (hA : ∀ f ∈ A, Pred (if b then decodeRight f else decodeLeft f))
    (h : (Fin s → Fin n) → ℝ) (hh : ∀ i, 0 ≤ h i) :
    ∑ f ∈ A, h (if b then decodeRight f else decodeLeft f) ≤
      (n : ℝ) ^ (sideParts (!b) Q).card * ∑ i ∈ univ.filter Pred, h i := by
  let dec : (Q.parts → Fin n) → (Fin s → Fin n) := fun f ↦ if b then decodeRight f else decodeLeft f
  rw [← sum_fiberwise_of_maps_to (g := dec) (t := univ.filter Pred)
    (fun f hf ↦ mem_filter.2 ⟨mem_univ _, hA f hf⟩), mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hcongr : ∑ f ∈ A.filter (fun f ↦ dec f = i), h (dec f) =
      ((A.filter (fun f ↦ dec f = i)).card : ℝ) * h i := by
    rw [sum_congr rfl fun f hf ↦ by rw [(mem_filter.1 hf).2], sum_const, nsmul_eq_mul]
  rw [show ∑ f ∈ A.filter (fun f ↦ dec f = i), h (if b then decodeRight f else decodeLeft f) =
    ((A.filter (fun f ↦ dec f = i)).card : ℝ) * h i from hcongr]
  refine mul_le_mul_of_nonneg_right ?_ (hh i)
  have hcard : (A.filter (fun f ↦ dec f = i)).card ≤ n ^ (sideParts (!b) Q).card :=
    (card_le_card_of_injOn (fun f (X : sideParts (!b) Q) ↦ f ⟨X.1, (mem_filter.1 X.2).1⟩)
      (fun _ _ ↦ mem_univ _) fun f₁ hf₁ f₂ hf₂ heq ↦ by
        have h1 : dec f₁ = i := (mem_filter.1 (mem_coe.1 hf₁)).2
        have h2 : dec f₂ = i := (mem_filter.1 (mem_coe.1 hf₂)).2
        funext X; by_cases hX : X.1 ∈ sideParts (!b) Q
        · exact congrFun heq ⟨X.1, hX⟩
        · rw [sideParts, mem_filter] at hX; push Not at hX; obtain ⟨u, huX, hu1⟩ := hX X.2
          have hub : u.1 = b := by cases hb : b <;> cases hu : u.1 <;> simp_all
          have hu_eq : (b, u.2) = u := Prod.ext hub.symm rfl
          have hsub : (⟨Q.part (b, u.2), Q.part_mem.2 (mem_univ _)⟩ : Q.parts) = X :=
            Subtype.ext (Q.part_eq_of_mem X.2 (hu_eq ▸ huX))
          cases b <;> simpa [dec, decodeLeft_apply, decodeRight_apply, hsub] using
            congrFun (h1.trans h2.symm) u.2).trans_eq (by simp)
  exact_mod_cast hcard
private lemma card_initialPartitions_le (t : Fin s → Option (Fin n)) (r : ℕ) :
    (initialPartitions t r).card ≤ (s.descFactorial r) ^ 2 := by
  classical
  let T : Finset (Σ A : Finset (Fin s), A ↪ Fin s) :=
    ((univ : Finset (Fin s)).powersetCard r).sigma fun _ ↦ univ
  have hTcard : T.card = s.choose r * s.descFactorial r := by
    rw [card_sigma, sum_congr rfl fun A hA ↦ by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
        (mem_powersetCard.1 hA).2], sum_const, card_powersetCard,
      card_univ, Fintype.card_fin, smul_eq_mul]
  have hmap : ∀ P ∈ initialPartitions t r, ∃ (x : Σ A : Finset (Fin s), A ↪ Fin s), x ∈ T ∧
        ∀ u v : Fin s, P.part (false, u) = P.part (true, v) ↔ ∃ hu : u ∈ x.1, x.2 ⟨u, hu⟩ = v := by
    intro P hP; obtain ⟨i, j, hi, hj, hinter, _, _, rfl⟩ := mem_initialPartitions_iff.1 hP
    let A := univ.filter fun u : Fin s ↦ i u ∈ univ.image j
    have hAcard : A.card = r := hinter ▸ card_bij (fun u _ ↦ i u)
      (fun u hu ↦ mem_inter.2 ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.1 hu).2⟩)
      (fun _ _ _ _ h ↦ hi h) (fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := mem_inter.1 hy; obtain ⟨u, _, rfl⟩ := mem_image.1 hy1
        exact ⟨u, mem_filter.2 ⟨mem_univ _, hy2⟩, rfl⟩)
    choose f hf using fun u : A ↦ show ∃ v : Fin s, j v = i u.1 from by
      obtain ⟨v, _, hv⟩ := mem_image.1 (mem_filter.1 u.2).2; exact ⟨v, hv⟩
    refine ⟨⟨A, ⟨f, fun u₁ u₂ h ↦ Subtype.ext <|
      hi ((hf u₁).symm.trans ((congrArg j h).trans (hf u₂)))⟩⟩, mem_sigma.2
      ⟨mem_powersetCard.2 ⟨subset_univ _, hAcard⟩, mem_univ _⟩, fun u v ↦ ?_⟩
    rw [tuplePairPartition_part_eq_iff, tuplePairVal_false, tuplePairVal_true]
    refine ⟨fun huv ↦ ?_, fun ⟨huA, hfv⟩ ↦ hfv ▸ (hf ⟨u, huA⟩).symm⟩
    have huA : u ∈ A := mem_filter.2 ⟨mem_univ _, huv ▸ mem_image_of_mem _ (mem_univ v)⟩
    exact ⟨huA, hj ((hf ⟨u, huA⟩).trans huv)⟩
  choose F hF using hmap
  let dflt : Σ A : Finset (Fin s), A ↪ Fin s := ⟨∅, ⟨fun x ↦ absurd x.2 (notMem_empty _),
      fun x _ _ ↦ absurd x.2 (notMem_empty _)⟩⟩
  have hle : (initialPartitions t r).card ≤ T.card :=
    card_le_card_of_injOn (fun P ↦ if hP : P ∈ initialPartitions t r then F P hP else dflt)
      (fun P hP ↦ by
        have hP' : P ∈ initialPartitions t r := hP
        simpa only [mem_coe, hP', ↓reduceDIte] using (hF P hP').1)
      (fun P₁ hP₁ P₂ hP₂ heq ↦ by
        have hp1 : P₁ ∈ initialPartitions t r := hP₁; have hp2 : P₂ ∈ initialPartitions t r := hP₂
        simp only [hp1, hp2, ↓reduceDIte] at heq
        obtain ⟨i₁, j₁, hi₁, hj₁, _, _, _, rfl⟩ := mem_initialPartitions_iff.1 hp1
        obtain ⟨i₂, j₂, hi₂, hj₂, _, _, _, rfl⟩ := mem_initialPartitions_iff.1 hp2
        rw [tuplePairPartition_eq_iff]; rintro ⟨_ | _, a⟩ ⟨_ | _, b⟩
        · simp [hi₁.eq_iff, hi₂.eq_iff]
        · rw [← tuplePairPartition_part_eq_iff, ← tuplePairPartition_part_eq_iff,
            (hF _ hp1).2 a b, (hF _ hp2).2 a b, heq]
        · rw [eq_comm, ← tuplePairPartition_part_eq_iff, eq_comm (a := tuplePairVal i₂ j₂ _),
            ← tuplePairPartition_part_eq_iff, (hF _ hp1).2 b a, (hF _ hp2).2 b a, heq]
        · simp [hj₁.eq_iff, hj₂.eq_iff])
  calc (initialPartitions t r).card ≤ s.choose r * s.descFactorial r := hTcard ▸ hle
    _ ≤ (s.descFactorial r) ^ 2 :=
        (Nat.mul_le_mul_right _ (Nat.choose_le_descFactorial s r)).trans_eq (sq _).symm
private lemma card_parts_initialPartition {t : Fin s → Option (Fin n)} {r : ℕ} {P : PairPartition s}
    (hP : P ∈ initialPartitions t r) : P.parts.card = 2 * s - r := by
  obtain ⟨i, j, hi, hj, hinter, _, _, rfl⟩ := mem_initialPartitions_iff.1 hP
  have hcard : (tuplePairPartition i j).parts.card = (univ.image i ∪ univ.image j).card :=
    card_bij (fun X hX ↦ tuplePairCode i j ⟨X, hX⟩) (fun X hX ↦ by
        obtain ⟨u, hu⟩ := (tuplePairPartition i j).nonempty_of_mem_parts hX
        rw [tuplePairCode_apply_of_mem i j ⟨X, hX⟩ hu]; rcases u with ⟨_ | _, a⟩
        · exact mem_union_left _ (mem_image_of_mem _ (mem_univ a))
        · exact mem_union_right _ (mem_image_of_mem _ (mem_univ a)))
      (fun _ _ _ _ h ↦ congrArg Subtype.val (tuplePairCode_injective i j h)) (fun y hy ↦ by
        rcases mem_union.1 hy with hy1 | hy2
        · obtain ⟨a, _, rfl⟩ := mem_image.1 hy1
          exact ⟨_, (tuplePairPartition i j).part_mem.2 (mem_univ (false, a)),
            tuplePairCode_apply_of_mem i j ⟨_, (tuplePairPartition i j).part_mem.2 (mem_univ _)⟩
              ((tuplePairPartition i j).mem_part (mem_univ _))⟩
        · obtain ⟨a, _, rfl⟩ := mem_image.1 hy2
          exact ⟨_, (tuplePairPartition i j).part_mem.2 (mem_univ (true, a)),
            tuplePairCode_apply_of_mem i j ⟨_, (tuplePairPartition i j).part_mem.2 (mem_univ _)⟩
              ((tuplePairPartition i j).mem_part (mem_univ _))⟩)
  have hu := card_union_add_card_inter (univ.image i) (univ.image j)
  rw [hcard]; rw [card_image_of_injective _ hi, card_image_of_injective _ hj,
    card_univ, Fintype.card_fin, hinter] at hu; omega
private lemma card_succFinPartitions_le (P : PairPartition s) :
    (succFinPartitions P).card ≤ (P.parts.card - 1).factorial := by
  induction hn : P.parts.card using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    by_cases hfin : P ∈ finalPartitions s
    · rw [succFinPartitions_of_mem_final hfin, card_singleton]; exact Nat.factorial_pos _
    · have h2 : 2 ≤ P.parts.card := by
        obtain ⟨u, _, huP, _⟩ := exists_minSingletonCell hfin
        have hsum : ∑ X ∈ P.parts, X.card = 2 * s := by
          rw [P.sum_card_parts, card_univ, Fintype.card_prod]; simp
        by_contra hlt; have hpos := card_pos.2 ⟨{u}, huP⟩
        obtain ⟨Y, hYeq⟩ := card_eq_one.1 (by omega : P.parts.card = 1)
        have hYu : Y = {u} := (mem_singleton.1 (hYeq ▸ huP)).symm
        rw [hYeq, hYu, sum_singleton, card_singleton] at hsum; omega
      have hsub : succFinPartitions P ⊆ (succOnePartitions P).biUnion succFinPartitions := by
        intro Q hQ; obtain ⟨hle, hQf⟩ := mem_succFinPartitions_iff.1 hQ
        cases hle using Relation.ReflTransGen.head_induction_on with
        | refl => exact absurd hQf hfin
        | head hstep hle' => exact mem_biUnion.2 ⟨_, mem_succOnePartitions_iff.2 hstep,
            mem_succFinPartitions_iff.2 ⟨hle', hQf⟩⟩
      have hcard_one : (succOnePartitions P).card = P.parts.card - 1 := by
        rw [← card_erase_of_mem (minSingletonCell_mem_parts hfin)]; symm
        refine card_bij (fun X hX ↦ mergeMinSingleton P X hfin (mem_erase.1 hX).2)
          (fun X hX ↦ mem_succOnePartitions_iff.2 <|
            (partitionStep_iff_exists_mergeMinSingleton _ _).2
              ⟨hfin, X, (mem_erase.1 hX).2, (mem_erase.1 hX).1, rfl⟩)
          (fun A hA B hB h ↦ mergeMinSingleton_inj hfin (mem_erase.1 hA).2
            (mem_erase.1 hB).2 (mem_erase.1 hA).1 (mem_erase.1 hB).1 h) (fun Q hQ ↦ by
              obtain ⟨_, X₂, hX₂, hne, rfl⟩ :=
                (partitionStep_iff_exists_mergeMinSingleton Q P).1 (mem_succOnePartitions_iff.1 hQ)
              exact ⟨X₂, mem_erase.2 ⟨hne, hX₂⟩, rfl⟩)
      rw [← hn]
      calc (succFinPartitions P).card ≤ ∑ R ∈ succOnePartitions P, (succFinPartitions R).card :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _R ∈ succOnePartitions P, (P.parts.card - 2).factorial := sum_le_sum fun R hR ↦ by
            have := partitionStep_card (mem_succOnePartitions_iff.1 hR)
            have := ih R.parts.card (by omega) R rfl
            rwa [show R.parts.card - 1 = P.parts.card - 2 by omega] at this
        _ = (P.parts.card - 1).factorial := by
            rw [sum_const, hcard_one, smul_eq_mul,
              show P.parts.card - 1 = (P.parts.card - 2) + 1 by omega, Nat.factorial_succ]
private lemma sum_quadrupleSet_eq_sum_initialPartitions (t : Fin s → Option (Fin n)) (r : ℕ)
    (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) :
    ∑ x ∈ quadrupleSet t r, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2 =
      ∑ P ∈ initialPartitions t r, ∑ f ∈ restrictedCodes t P, ∑ g ∈ injLabelings P n,
        ξ (decodeLeft f) (decodeLeft g) * ξ (decodeRight f) (decodeRight g) := by
  rw [← sum_fiberwise_of_maps_to (g := fun x ↦ tuplePairPartition x.1 x.2.1)
    (t := initialPartitions t r) fun x hx ↦ by
      obtain ⟨hi, hj, _, _, hti, htj, _, hinter⟩ := mem_quadrupleSet_iff.1 hx
      exact mem_initialPartitions_iff.2 ⟨x.1, x.2.1, hi, hj, hinter, hti, htj, rfl⟩]
  refine sum_congr rfl fun P hP ↦ ?_; rw [← sum_product']; symm
  refine sum_bij (fun fg _ ↦
    (decodeLeft fg.1, decodeRight fg.1, decodeLeft fg.2, decodeRight fg.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨f, g⟩ hfg
    rw [mem_product, mem_restrictedCodes_iff, mem_injLabelings_iff] at hfg
    obtain ⟨⟨hf, htfL, htfR⟩, hg⟩ := hfg
    obtain ⟨i₀, j₀, hi₀, hj₀, hinter₀, _, _, hP₀⟩ := mem_initialPartitions_iff.1 hP
    have hPf := tuplePairPartition_decode hf; have hPg := tuplePairPartition_decode hg
    obtain ⟨π₁, hπ₁i, hπ₁j⟩ := (exists_perm_comp_eq_iff_tuplePairPartition_eq i₀ j₀
      (decodeLeft f) (decodeRight f)).2 (hP₀.trans hPf.symm)
    obtain ⟨π₂, hπ₂i, hπ₂j⟩ := (exists_perm_comp_eq_iff_tuplePairPartition_eq i₀ j₀
      (decodeLeft g) (decodeRight g)).2 (hP₀.trans hPg.symm)
    have hinter : (univ.image (decodeLeft f) ∩ univ.image (decodeRight f)).card = r := by
      rw [hπ₁i, hπ₁j, image_comp, image_comp, ← image_inter _ _ π₁.injective,
        card_image_of_injective _ π₁.injective, hinter₀]
    exact mem_filter.2 ⟨mem_quadrupleSet_iff.2 ⟨hπ₁i ▸ π₁.injective.comp hi₀,
      hπ₁j ▸ π₁.injective.comp hj₀, hπ₂i ▸ π₂.injective.comp hi₀, hπ₂j ▸ π₂.injective.comp hj₀,
      htfL, htfR, (exists_perm_comp_eq_iff_tuplePairPartition_eq _ _ _ _).2 (hPf.trans hPg.symm),
      hinter⟩, hPf⟩
  · intro ⟨f₁, g₁⟩ _ ⟨f₂, g₂⟩ _ heq; simp only [Prod.mk.injEq] at heq
    exact Prod.ext (decode_injective (Prod.ext heq.1 heq.2.1))
      (decode_injective (Prod.ext heq.2.2.1 heq.2.2.2))
  · intro ⟨i, j, p, q⟩ hx; obtain ⟨hxq, hPij⟩ := mem_filter.1 hx
    obtain ⟨_, _, _, _, hti, htj, hequiv, _⟩ := mem_quadrupleSet_iff.1 hxq
    obtain ⟨f, hf, hfi, hfj⟩ := exists_injLabeling_decode hPij
    obtain ⟨g, hg, hgp, hgq⟩ := exists_injLabeling_decode
      (((exists_perm_comp_eq_iff_tuplePairPartition_eq i j p q).1 hequiv).symm.trans hPij)
    exact ⟨(f, g), mem_product.2 ⟨mem_restrictedCodes_iff.2
      ⟨mem_injLabelings_iff.1 hf, hfi.symm ▸ hti, hfj.symm ▸ htj⟩, hg⟩,
      by simp [hfi, hfj, hgp, hgq]⟩
private lemma abs_sum_initialPartition_le (hs : 1 ≤ s) (hsn : s ≤ n)
    (t : Fin s → Option (Fin n)) (r : ℕ) (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (hξ₁ : ∀ (k : Fin s) (i p₀ : Fin s → Fin n), ∑ x : Fin n, ξ (update i k x) p₀ = 0)
    (hξ₂ : ∀ (k : Fin s) (i₀ p : Fin s → Fin n), ∑ x : Fin n, ξ i₀ (update p k x) = 0)
    {P : PairPartition s} (hP : P ∈ initialPartitions t r) :
    |∑ f ∈ restrictedCodes t P, ∑ g ∈ injLabelings P n,
        ξ (decodeLeft f) (decodeLeft g) * ξ (decodeRight f) (decodeRight g)| ≤
      Real.exp (2 * s) * (n : ℝ) ^ (s - r) * ((succFinPartitions P).card : ℝ) ^ 2 *
        ∑ i ∈ univ.filter (fun i ↦ ∀ a v, t a = some v → i a = v),
          ∑ p : Fin s → Fin n, ξ i p ^ 2 := by
  set S_ξ : ℝ := ∑ i ∈ univ.filter (fun i ↦ ∀ a v, t a = some v → i a = v),
    ∑ p : Fin s → Fin n, ξ i p ^ 2
  have hS_nonneg : 0 ≤ S_ξ := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hPadm : P ∈ admissiblePartitions t r :=
    mem_admissiblePartitions_iff.2 ⟨P, hP, partitionLe_refl P⟩
  have hexp : ∑ f ∈ restrictedCodes t P, ∑ g ∈ injLabelings P n,
        ξ (decodeLeft f) (decodeLeft g) * ξ (decodeRight f) (decodeRight g) =
      ∑ Q ∈ succFinPartitions P, ∑ S ∈ succFinPartitions P,
        ((-1 : ℝ) ^ (P.parts.card - Q.parts.card) * (partitionPathCount P Q : ℝ)) *
        ((-1 : ℝ) ^ (P.parts.card - S.parts.card) * (partitionPathCount P S : ℝ)) *
        ∑ x ∈ restrictedCodes t Q ×ˢ injLabelings S n,
          ξ (decodeLeft x.1) (decodeLeft x.2) * ξ (decodeRight x.1) (decodeRight x.2) := by
    rw [sum_comm,
      sum_congr rfl fun g _ ↦ sum_restrictedCodes_eq_sum_succFinPartitions hξ₁ hPadm _ _,
      sum_comm]
    refine sum_congr rfl fun Q _ ↦ ?_
    rw [← mul_sum, sum_comm,
      sum_congr rfl fun f' _ ↦ sum_injLabelings_eq_sum_succFinPartitions hξ₂ P _ _,
      sum_comm, mul_sum]
    refine sum_congr rfl fun S _ ↦ by rw [← mul_sum, ← mul_assoc, sum_product]
  rw [hexp]
  have hQS : ∀ Q ∈ succFinPartitions P, ∀ S ∈ succFinPartitions P,
      |((-1 : ℝ) ^ (P.parts.card - Q.parts.card) * (partitionPathCount P Q : ℝ)) *
        ((-1 : ℝ) ^ (P.parts.card - S.parts.card) * (partitionPathCount P S : ℝ)) *
        ∑ x ∈ restrictedCodes t Q ×ˢ injLabelings S n,
          ξ (decodeLeft x.1) (decodeLeft x.2) * ξ (decodeRight x.1) (decodeRight x.2)| ≤
        Real.exp (2 * s) * (n : ℝ) ^ (s - r) * S_ξ := by
    intro Q hQ S hS
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    have hα : (partitionPathCount P Q : ℝ) * (partitionPathCount P S : ℝ) ≤ Real.exp (2 * s) :=
      (mul_le_mul (partitionPathCount_le_exp P Q hQ) (partitionPathCount_le_exp P S hS)
        (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; ring_nf)
    have hCS : |∑ x ∈ restrictedCodes t Q ×ˢ injLabelings S n,
          ξ (decodeLeft x.1) (decodeLeft x.2) * ξ (decodeRight x.1) (decodeRight x.2)| ≤
        √(∑ x ∈ restrictedCodes t Q ×ˢ injLabelings S n, ξ (decodeLeft x.1) (decodeLeft x.2) ^ 2) *
        √(∑ x ∈ restrictedCodes t Q ×ˢ injLabelings S n,
            ξ (decodeRight x.1) (decodeRight x.2) ^ 2) := by
      calc |∑ x ∈ restrictedCodes t Q ×ˢ injLabelings S n,
              ξ (decodeLeft x.1) (decodeLeft x.2) * ξ (decodeRight x.1) (decodeRight x.2)|
          ≤ ∑ x ∈ restrictedCodes t Q ×ˢ injLabelings S n,
              |ξ (decodeLeft x.1) (decodeLeft x.2)| * |ξ (decodeRight x.1) (decodeRight x.2)| := by
            simpa only [abs_mul] using abs_sum_le_sum_abs
              (fun x : (Q.parts → Fin n) × (S.parts → Fin n) ↦
                ξ (decodeLeft x.1) (decodeLeft x.2) * ξ (decodeRight x.1) (decodeRight x.2))
              (restrictedCodes t Q ×ˢ injLabelings S n)
        _ ≤ √(∑ x ∈ restrictedCodes t Q ×ˢ injLabelings S n,
                ξ (decodeLeft x.1) (decodeLeft x.2) ^ 2) *
              √(∑ x ∈ restrictedCodes t Q ×ˢ injLabelings S n,
                ξ (decodeRight x.1) (decodeRight x.2) ^ 2) := by
            simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt
              (restrictedCodes t Q ×ˢ injLabelings S n)
              (fun x ↦ |ξ (decodeLeft x.1) (decodeLeft x.2)|)
              (fun x ↦ |ξ (decodeRight x.1) (decodeRight x.2)|)
    have hL2 : ∀ b : Bool, ∑ x ∈ restrictedCodes t Q ×ˢ injLabelings S n,
          ξ (if b then decodeRight x.1 else decodeLeft x.1)
            (if b then decodeRight x.2 else decodeLeft x.2) ^ 2 ≤
        (n : ℝ) ^ ((sideParts (!b) Q).card + (sideParts (!b) S).card) * S_ξ := fun b ↦ by
      rw [sum_product]
      calc ∑ f' ∈ restrictedCodes t Q, ∑ g' ∈ injLabelings S n,
              ξ (if b then decodeRight f' else decodeLeft f')
                (if b then decodeRight g' else decodeLeft g') ^ 2
          ≤ ∑ f' ∈ restrictedCodes t Q, (n : ℝ) ^ (sideParts (!b) S).card *
              ∑ p : Fin s → Fin n, ξ (if b then decodeRight f' else decodeLeft f') p ^ 2 :=
            sum_le_sum fun f' _ ↦ by
              simpa using sum_decodeSide_le b (injLabelings S n) (fun _ ↦ True) (fun _ _ ↦ trivial)
                (fun p ↦ ξ (if b then decodeRight f' else decodeLeft f') p ^ 2)
                (fun _ ↦ sq_nonneg _)
        _ ≤ (n : ℝ) ^ (sideParts (!b) S).card * ((n : ℝ) ^ (sideParts (!b) Q).card * S_ξ) := by
            rw [← mul_sum]; exact mul_le_mul_of_nonneg_left
              (sum_decodeSide_le b (restrictedCodes t Q) (ExtendsPartial t)
                (fun f' hf' ↦ by cases b <;> [exact (mem_restrictedCodes_iff.1 hf').2.1;
                  exact (mem_restrictedCodes_iff.1 hf').2.2])
                (fun i ↦ ∑ p : Fin s → Fin n, ξ i p ^ 2)
                (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
        _ = (n : ℝ) ^ ((sideParts (!b) Q).card + (sideParts (!b) S).card) * S_ξ := by
            rw [pow_add]; ring
    have hsqrt_prod : √((n : ℝ) ^ ((sideParts true Q).card + (sideParts true S).card) * S_ξ) *
          √((n : ℝ) ^ ((sideParts false Q).card + (sideParts false S).card) * S_ξ) ≤
        (n : ℝ) ^ (s - r) * S_ξ := by
      rw [← Real.sqrt_mul (by positivity)]
      have hpow : (n : ℝ) ^ ((sideParts true Q).card + (sideParts true S).card +
          ((sideParts false Q).card + (sideParts false S).card)) ≤ (n : ℝ) ^ (2 * (s - r)) :=
        pow_le_pow_right₀ (by exact_mod_cast hs.trans hsn) (by
          have := two_mul_card_sideParts_le hP hQ false
          have := two_mul_card_sideParts_le hP hQ true
          have := two_mul_card_sideParts_le hP hS false
          have := two_mul_card_sideParts_le hP hS true; omega)
      have hle' : (n : ℝ) ^ ((sideParts true Q).card + (sideParts true S).card) * S_ξ *
          ((n : ℝ) ^ ((sideParts false Q).card + (sideParts false S).card) * S_ξ) ≤
          ((n : ℝ) ^ (s - r) * S_ξ) ^ 2 :=
        (by rw [pow_add]; ring : _ = (n : ℝ) ^ ((sideParts true Q).card + (sideParts true S).card +
            ((sideParts false Q).card + (sideParts false S).card)) * S_ξ ^ 2).trans_le
          ((mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans_eq
            (by rw [mul_pow, ← pow_mul, mul_comm (s - r) 2]))
      exact (Real.sqrt_le_sqrt hle').trans_eq (Real.sqrt_sq (by positivity))
    exact (mul_le_mul hα (hCS.trans ((mul_le_mul (Real.sqrt_le_sqrt (by simpa using hL2 false))
      (Real.sqrt_le_sqrt (by simpa using hL2 true)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans hsqrt_prod)) (abs_nonneg _)
      (Real.exp_nonneg _)).trans_eq (by ring)
  exact ((abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun Q hQ ↦ (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun S hS ↦ hQS Q hQ S hS)).trans_eq (by simp only [sum_const, nsmul_eq_mul]; ring)
/-- Quadratic variance bound (absolute-value form) for a Hoeffding tensor `ξ` over `M_{t, r}`:
for `1 ≤ s ≤ n`, any partial map `t : Fin s → Option (Fin n)`, and any `r ≤ s`,
`|∑ x ∈ M_{t, r}, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2| ≤
exp(2s) ((2s)!)^2 n^{s - r} ∑_{i : t ⊑ i} ∑_p ξ(i, p)^2`. -/
theorem abs_sum_hoeffding_quad_le (hs : 1 ≤ s) (hsn : s ≤ n) (t : Fin s → Option (Fin n)) (r : ℕ)
    (hr : r ≤ s) (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (hξ₁ : ∀ (k : Fin s) (i p₀ : Fin s → Fin n), ∑ x : Fin n, ξ (update i k x) p₀ = 0)
    (hξ₂ : ∀ (k : Fin s) (i₀ p : Fin s → Fin n), ∑ x : Fin n, ξ i₀ (update p k x) = 0) :
    |∑ x ∈ quadrupleSet t r, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2| ≤
      Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2 * (n : ℝ) ^ (s - r) *
        ∑ i ∈ univ.filter (fun i ↦ ∀ a v, t a = some v → i a = v),
          ∑ p : Fin s → Fin n, ξ i p ^ 2 := by
  set S_ξ : ℝ := ∑ i ∈ univ.filter (fun i ↦ ∀ a v, t a = some v → i a = v),
    ∑ p : Fin s → Fin n, ξ i p ^ 2
  have hS_nonneg : 0 ≤ S_ξ := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcomb : ((initialPartitions t r).card : ℝ) * (((2 * s - r - 1).factorial : ℝ) ^ 2) ≤
      ((2 * s).factorial : ℝ) ^ 2 := by
    have h1 : s.descFactorial r * (2 * s - r - 1).factorial ≤ (2 * s).factorial :=
      (Nat.mul_le_mul (Nat.descFactorial_le r (show s ≤ 2 * s by omega))
        (Nat.factorial_le (m := 2 * s - r - 1) (n := 2 * s - r) (by omega))).trans_eq
        (by rw [Nat.mul_comm]; exact Nat.factorial_mul_descFactorial (n := 2 * s) (by omega))
    exact_mod_cast (Nat.mul_le_mul_right ((2 * s - r - 1).factorial ^ 2)
      (card_initialPartitions_le t r)).trans
      ((Nat.mul_pow _ _ _).symm ▸ Nat.pow_le_pow_left h1 2)
  rw [sum_quadrupleSet_eq_sum_initialPartitions]
  calc |∑ P ∈ initialPartitions t r, ∑ f ∈ restrictedCodes t P, ∑ g ∈ injLabelings P n,
          ξ (decodeLeft f) (decodeLeft g) * ξ (decodeRight f) (decodeRight g)|
      ≤ ∑ P ∈ initialPartitions t r,
          Real.exp (2 * s) * (n : ℝ) ^ (s - r) * (((2 * s - r - 1).factorial : ℝ) ^ 2) * S_ξ :=
        (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun P hP ↦
          (abs_sum_initialPartition_le hs hsn t r ξ hξ₁ hξ₂ hP).trans <|
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
              exact_mod_cast Nat.pow_le_pow_left
                (card_parts_initialPartition hP ▸ card_succFinPartitions_le P) 2) (by positivity))
              hS_nonneg
    _ = Real.exp (2 * s) *
          (((initialPartitions t r).card : ℝ) * (((2 * s - r - 1).factorial : ℝ) ^ 2)) *
          (n : ℝ) ^ (s - r) * S_ξ := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2 * (n : ℝ) ^ (s - r) * S_ξ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg _)) (by positivity)) hS_nonneg
/-- Signed corollary of `abs_sum_hoeffding_quad_le`. -/
theorem sum_hoeffding_quad_le (hs : 1 ≤ s) (hsn : s ≤ n) (t : Fin s → Option (Fin n)) (r : ℕ)
    (hr : r ≤ s) (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (hξ₁ : ∀ (k : Fin s) (i p₀ : Fin s → Fin n), ∑ x : Fin n, ξ (update i k x) p₀ = 0)
    (hξ₂ : ∀ (k : Fin s) (i₀ p : Fin s → Fin n), ∑ x : Fin n, ξ i₀ (update p k x) = 0) :
    ∑ x ∈ quadrupleSet t r, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2 ≤
      Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2 * (n : ℝ) ^ (s - r) *
        ∑ i ∈ univ.filter (fun i ↦ ∀ a v, t a = some v → i a = v), ∑ p : Fin s → Fin n, ξ i p ^ 2 :=
  (le_abs_self _).trans (abs_sum_hoeffding_quad_le hs hsn t r hr ξ hξ₁ hξ₂)
/-- Non-vacuity witness on `[Nontrivial]` `Fin 2` (`s = 1, n = 2, r = 0`): exhibits a Hoeffding
tensor `ξ` with strictly positive quadratic sum over `M_{∅, 0}`, plus positive and negative
witnesses for `IsPartialInj` and `PartitionStep`. -/
theorem hoeffding_quad_nontrivial_witness : (∃ ξ : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℝ,
      (∀ (k : Fin 1) (i p₀ : Fin 1 → Fin 2), ∑ x : Fin 2, ξ (update i k x) p₀ = 0) ∧
      (∀ (k : Fin 1) (i₀ p : Fin 1 → Fin 2), ∑ x : Fin 2, ξ i₀ (update p k x) = 0) ∧
      0 < |∑ x ∈ quadrupleSet (fun _ : Fin 1 ↦ (none : Option (Fin 2))) 0,
            ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2|) ∧
    (∃ t : Fin 2 → Option (Fin 2), IsPartialInj t) ∧
    (∃ t : Fin 2 → Option (Fin 2), ¬ IsPartialInj t) ∧
    (∃ P Q : PairPartition 1, PartitionStep Q P) ∧
    (∃ P Q : PairPartition 1, ¬ PartitionStep Q P) := by
  refine ⟨?_, ⟨fun _ ↦ none, fun _ _ _ h ↦ by cases h⟩,
    ⟨fun _ ↦ some 0, fun h ↦ by cases h 0 1 0 rfl rfl⟩, ?_, ?_⟩
  · let ξ : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℝ :=
      fun i p ↦ (if i 0 = 0 then (1 : ℝ) else -1) * (if p 0 = 0 then (1 : ℝ) else -1)
    refine ⟨ξ, fun k i p₀ ↦ by fin_cases k; simp [ξ, Fin.sum_univ_two],
      fun k i₀ p ↦ by fin_cases k; simp [ξ, Fin.sum_univ_two], ?_⟩
    have hmem : (fun _ : Fin 1 ↦ (0 : Fin 2), fun _ : Fin 1 ↦ (1 : Fin 2),
        fun _ : Fin 1 ↦ (0 : Fin 2), fun _ : Fin 1 ↦ (1 : Fin 2)) ∈
        quadrupleSet (fun _ : Fin 1 ↦ (none : Option (Fin 2))) 0 := by
      rw [mem_quadrupleSet_iff]
      refine ⟨injective_of_subsingleton _, injective_of_subsingleton _,
        injective_of_subsingleton _, injective_of_subsingleton _,
        ?_, ?_, ⟨Equiv.refl _, rfl, rfl⟩, by decide⟩ <;> intro _ _ h <;> cases h
    have hterm : ∀ x ∈ quadrupleSet (fun _ : Fin 1 ↦ (none : Option (Fin 2))) 0,
        0 ≤ ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2 := fun x hx ↦ by
      obtain ⟨_, _, _, _, _, _, ⟨π, hp, hq⟩, hinter⟩ := mem_quadrupleSet_iff.1 hx
      have hne_ij : x.1 0 ≠ x.2.1 0 := fun heq ↦ by
        have hm1 : x.1 0 ∈ univ.image x.1 := mem_image_of_mem _ (mem_univ 0)
        have hm2 : x.1 0 ∈ univ.image x.2.1 := heq.symm ▸ mem_image_of_mem _ (mem_univ 0)
        have := card_pos.2 ⟨x.1 0, mem_inter.2 ⟨hm1, hm2⟩⟩; omega
      have hsign : ∀ a b : Fin 2, a ≠ b →
          (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then 1 else -1) = -1 := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all
      have h1 := hsign _ _ hne_ij
      have h2 := hsign _ _ (show x.2.2.1 0 ≠ x.2.2.2 0 from by
        rw [hp, hq]; exact fun h ↦ hne_ij (π.injective h))
      have : ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2 =
          ((if x.1 0 = 0 then (1 : ℝ) else -1) * (if x.2.1 0 = 0 then 1 else -1)) *
          ((if x.2.2.1 0 = 0 then (1 : ℝ) else -1) * (if x.2.2.2 0 = 0 then 1 else -1)) := by
        simp only [ξ]; ring
      rw [this, h1, h2]; norm_num
    have h1 : (1 : ℝ) ≤ ∑ x ∈ quadrupleSet (fun _ : Fin 1 ↦ (none : Option (Fin 2))) 0,
        ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2 := by simpa [ξ] using single_le_sum hterm hmem
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · refine ⟨⊥, ⊤, ?_⟩
    have hnf : (⊥ : PairPartition 1) ∉ finalPartitions 1 := by
      rw [mem_finalPartitions_iff]; push Not
      exact ⟨{(false, 0)}, Finpartition.mem_bot_iff.2 ⟨(false, 0), mem_univ _, rfl⟩, by simp⟩
    have hM : minSingletonCell (⊥ : PairPartition 1) = {(false, 0)} := by
      obtain ⟨⟨_ | _, a⟩, hu', _, hmin⟩ := exists_minSingletonCell hnf
      · fin_cases a; exact hu'
      · fin_cases a; exfalso
        have hle := hmin (false, 0) (Finpartition.mem_bot_iff.2 ⟨(false, 0), mem_univ _, rfl⟩)
        simp only [Prod.Lex.toLex_le_toLex, Bool.true_eq_false, false_and, or_false] at hle
        exact absurd hle (by decide)
    have hneU : (univ : Finset (Bool × Fin 1)) ≠ ∅ := by decide
    refine ⟨hnf, univ, by simp [Top.top, hneU], {(true, 0)},
      Finpartition.mem_bot_iff.2 ⟨(true, 0), mem_univ _, rfl⟩,
      by rw [hM]; decide, by rw [hM]; ext ⟨_ | _, a⟩ <;> fin_cases a <;> simp,
      fun X hX hne ↦ absurd (mem_singleton.1 (Finpartition.parts_top_subset _ hX)) hne⟩
  · exact ⟨⊤, ⊤, fun h ↦ h.1 (mem_finalPartitions_iff.2 fun X hX ↦ by
      rw [mem_singleton.1 (Finpartition.parts_top_subset _ hX)]; simp [Fintype.card_prod])⟩
end MainVarianceBound
end Papers.arxiv_2205_00708
