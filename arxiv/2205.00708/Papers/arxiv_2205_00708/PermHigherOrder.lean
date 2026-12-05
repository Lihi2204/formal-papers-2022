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

public import Papers.arxiv_2205_00708.PermExchangeablePair

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Factorial.BigOperators
import Papers.arxiv_2205_00708.PartitionVariance

/-!
# Higher-Order Permutation Variance Bounds

Establishes the higher-order exchangeable-pair variance estimates (`l7.2`) for order-`s` Hoeffding
tensors evaluated on the canonical transposition exchangeable pair `(π₁, π₂)` on `PermPairSpace n`,
together with an active `[Nontrivial]` witness on `Fin 2`.

## Main declarations

- Higher-order variance bounds (`l7.2`): `integral_permWStatTerm_sq_le`,
  `integral_permWStatTerm_sub_sq_le`.
- Active `[Nontrivial]` witness on `Fin 2`: `permPair_nontrivial_witness`.

## Source correspondence

- `Tensors-v3.tex`:
  `\label{sec7}` (`\label{l7.2}`, `\label{e7.7}`–`\label{e7.18}`).

## Formalization notes

- In `\label{e7.18}` (`Tensors-v3.tex`, lines 1438–1445), the
  double-count of `r ∈ {|Im(t)|, ..., s}` wrote `s - 1` (for `|dom(t)| = 1`) and `s - 2` (for
  `|dom(t)| = 2`) instead of `s` and `s - 1`; the corrected count gives
  `2 (n - 1) s^2 + s (s - 1)^2`, for which the final constant `24 s^4 e^{2s} ((2s)!)^2` in
  `\label{e7.8}` remains valid for every `s ≥ 2` and `n ≥ 4 s^2`.
- In `\label{l7.2}` (`Tensors-v3.tex`, line 1354), plugging the
  raw `(e5.1)` bound directly into `(e7.11)` would lose a factor of `s + 1`; using the sharper
  per-`r` bound `(s.descFactorial r * (2s - r - 1)!)^2 ≤ ((2s)!)^2 / (4 s^2)` from `(e5.23)`
  recovers `\label{e7.7}` cleanly without the extra `s + 1`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Higher-Order Variance Bounds (`l7.2`) -/

section PartitionHelpers

variable {n s : ℕ}

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j ∧ a j ≤ 1) : 1 - ∑ j ∈ S, a j ≤ ∏ j ∈ S, (1 - a j) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have hx' := ha x (mem_insert_self x S)
    have hS : ∀ j ∈ S, 0 ≤ a j ∧ a j ≤ 1 := fun j hj ↦ ha j (mem_insert_of_mem hj)
    have hprod_nn : 0 ≤ ∏ j ∈ S, (1 - a j) := prod_nonneg fun j hj ↦ sub_nonneg.mpr (hS j hj).2
    have hS_nn : 0 ≤ ∑ j ∈ S, a j := sum_nonneg fun j hj ↦ (hS j hj).1
    have ih' := ih hS; nlinarith [mul_nonneg hx'.1 hS_nn, sub_nonneg.mpr hx'.2]

private lemma factorial_div_factorial_le (hn : 1 ≤ n) {k : ℕ} (hk : k ^ 2 ≤ n) :
    ((n - k).factorial : ℝ) / (n.factorial : ℝ) ≤ 2 / (n : ℝ) ^ k := by
  have hkn : k ≤ n := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) k) hk
  have hfac : ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hkn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc_eq : (n.descFactorial k : ℝ) / (n : ℝ) ^ k =
      ∏ j ∈ range k, (1 - (j : ℝ) / (n : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show (n : ℝ) ^ k = ∏ _j ∈ range k, (n : ℝ) by simp, ← prod_div_distrib]
    refine prod_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub ((mem_range.mp hj).trans_le hkn).le]; field_simp [hn0]
  have hsum_le : ∑ j ∈ range k, (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [← sum_div]
    have hsum_nat : 2 * ∑ j ∈ range k, j = k * (k - 1) := by
      simpa [Nat.mul_comm] using sum_range_id_mul_two k
    have hsum_real : 2 * (∑ j ∈ range k, (j : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hsum_nat
      rcases k with _ | k' <;> [simp; (simp [Nat.cast_sum] at h ⊢; linarith)]
    have hk2 : (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hnum : (∑ j ∈ range k, (j : ℝ)) ≤ (n : ℝ) / 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; linarith
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ j ∈ range k, (1 - (j : ℝ) / (n : ℝ)) := by
    have ha : ∀ j ∈ range k, 0 ≤ (j : ℝ) / (n : ℝ) ∧ (j : ℝ) / (n : ℝ) ≤ 1 := fun j hj ↦
      ⟨by positivity, div_le_one_of_le₀
        (by exact_mod_cast ((mem_range.mp hj).trans_le hkn).le) (by positivity)⟩
    linarith [prod_one_sub_ge_one_sub_sum (range k) (fun j ↦ (j : ℝ) / (n : ℝ)) ha]
  rw [← hdesc_eq, le_div_iff₀ (by positivity)] at hprod_ge
  have hdesc_ge : (n : ℝ) ^ k / 2 ≤ (n.descFactorial k : ℝ) := by linarith
  have hdesc_pos : (0 : ℝ) < (n.descFactorial k : ℝ) := lt_of_lt_of_le (by positivity) hdesc_ge
  have hinv : ((n - k).factorial : ℝ) / (n.factorial : ℝ) = (n.descFactorial k : ℝ)⁻¹ := by
    rw [← hfac]; field_simp [hdesc_pos.ne']
  rw [hinv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hdesc_pos]; linarith

private def domCard (t : Fin s → Option (Fin n)) : ℕ :=
  (univ.filter fun a : Fin s ↦ (t a).isSome).card

private lemma domCard_le_card_inter {t : Fin s → Option (Fin n)} {i j : Fin s → Fin n}
    (hi : Function.Injective i) (hti : ExtendsPartial t i) (htj : ExtendsPartial t j) :
    domCard t ≤ (univ.image i ∩ univ.image j).card := by
  refine card_le_card_of_injOn i (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ hi h)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (mem_filter.mp ha).2
  exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ a), mem_image.mpr ⟨a, mem_univ a,
    ((extendsPartial_iff.mp htj) a v hv).trans ((extendsPartial_iff.mp hti) a v hv).symm⟩⟩

private lemma card_inter_le (i j : Fin s → Fin n) : (univ.image i ∩ univ.image j).card ≤ s :=
  (card_le_card inter_subset_left).trans (card_image_le.trans (by simp))

private def sideParts' (b : Bool) (P : PairPartition s) : Finset (Finset (Bool × Fin s)) :=
  P.parts.filter fun X ↦ ∀ u ∈ X, u.1 = b

private lemma card_initialPartitions_none_le (r : ℕ) :
    (initialPartitions (fun _ : Fin s ↦ (none : Option (Fin n))) r).card ≤
      (s.descFactorial r) ^ 2 := by
  classical
  let t : Fin s → Option (Fin n) := fun _ ↦ none
  let T : Finset (Σ A : Finset (Fin s), A ↪ Fin s) :=
    ((univ : Finset (Fin s)).powersetCard r).sigma fun _ ↦ univ
  have hTcard : T.card = s.choose r * s.descFactorial r := by
    rw [card_sigma, sum_congr rfl fun A hA ↦ by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
        (mem_powersetCard.mp hA).2], sum_const, card_powersetCard,
      card_univ, Fintype.card_fin, smul_eq_mul]
  have hmap : ∀ P ∈ initialPartitions t r, ∃ (x : Σ A : Finset (Fin s), A ↪ Fin s), x ∈ T ∧
      ∀ u v : Fin s, P.part (false, u) = P.part (true, v) ↔ ∃ hu : u ∈ x.1, x.2 ⟨u, hu⟩ = v := by
    intro P hP; obtain ⟨i, j, hi, hj, hinter, _, _, rfl⟩ := mem_initialPartitions_iff.mp hP
    let A := univ.filter fun u : Fin s ↦ i u ∈ univ.image j
    have hAcard : A.card = r := hinter ▸ card_bij (fun u _ ↦ i u)
      (fun u hu ↦ mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ hi h) (fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := mem_inter.mp hy; obtain ⟨u, _, rfl⟩ := mem_image.mp hy1
        exact ⟨u, mem_filter.mpr ⟨mem_univ _, hy2⟩, rfl⟩)
    choose f hf using fun u : A ↦ show ∃ v : Fin s, j v = i u.1 from by
      obtain ⟨v, _, hv⟩ := mem_image.mp (mem_filter.mp u.2).2; exact ⟨v, hv⟩
    refine ⟨⟨A, ⟨f, fun u₁ u₂ h ↦ Subtype.ext <|
      hi ((hf u₁).symm.trans ((congrArg j h).trans (hf u₂)))⟩⟩, mem_sigma.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hAcard⟩, mem_univ _⟩, fun u v ↦ ?_⟩
    rw [tuplePairPartition_part_eq_iff, tuplePairVal_false, tuplePairVal_true]
    refine ⟨fun huv ↦ ?_, fun ⟨huA, hfv⟩ ↦ hfv ▸ (hf ⟨u, huA⟩).symm⟩
    have huA : u ∈ A := mem_filter.mpr ⟨mem_univ _, huv ▸ mem_image_of_mem _ (mem_univ v)⟩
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
        obtain ⟨i₁, j₁, hi₁, hj₁, _, _, _, rfl⟩ := mem_initialPartitions_iff.mp hp1
        obtain ⟨i₂, j₂, hi₂, hj₂, _, _, _, rfl⟩ := mem_initialPartitions_iff.mp hp2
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

private lemma card_parts_initialPartition_none {r : ℕ} {P : PairPartition s}
    (hP : P ∈ initialPartitions (fun _ : Fin s ↦ (none : Option (Fin n))) r) :
    P.parts.card = 2 * s - r := by
  obtain ⟨i, j, hi, hj, hinter, _, _, rfl⟩ := mem_initialPartitions_iff.mp hP
  have hcard : (tuplePairPartition i j).parts.card = (univ.image i ∪ univ.image j).card :=
    card_bij (fun X hX ↦ tuplePairCode i j ⟨X, hX⟩) (fun X hX ↦ by
        obtain ⟨u, hu⟩ := (tuplePairPartition i j).nonempty_of_mem_parts hX
        rw [tuplePairCode_apply_of_mem i j ⟨X, hX⟩ hu]; rcases u with ⟨_ | _, a⟩
        · exact mem_union_left _ (mem_image_of_mem _ (mem_univ a))
        · exact mem_union_right _ (mem_image_of_mem _ (mem_univ a)))
      (fun _ _ _ _ h ↦ congrArg Subtype.val (tuplePairCode_injective i j h)) (fun y hy ↦ by
        rcases mem_union.mp hy with hy1 | hy2
        · obtain ⟨a, _, rfl⟩ := mem_image.mp hy1
          exact ⟨_, (tuplePairPartition i j).part_mem.mpr (mem_univ (false, a)),
            tuplePairCode_apply_of_mem i j
              ⟨_, (tuplePairPartition i j).part_mem.mpr (mem_univ _)⟩
              ((tuplePairPartition i j).mem_part (mem_univ _))⟩
        · obtain ⟨a, _, rfl⟩ := mem_image.mp hy2
          exact ⟨_, (tuplePairPartition i j).part_mem.mpr (mem_univ (true, a)),
            tuplePairCode_apply_of_mem i j
              ⟨_, (tuplePairPartition i j).part_mem.mpr (mem_univ _)⟩
              ((tuplePairPartition i j).mem_part (mem_univ _))⟩)
  have hu := card_union_add_card_inter (univ.image i) (univ.image j)
  rw [← hcard, card_image_of_injective _ hi, card_image_of_injective _ hj,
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
        by_contra hlt; have hpos := card_pos.mpr ⟨{u}, huP⟩
        obtain ⟨Y, hYeq⟩ := card_eq_one.mp (by omega : P.parts.card = 1)
        have hYu : Y = {u} := (mem_singleton.mp (hYeq ▸ huP)).symm
        rw [hYeq, hYu, sum_singleton, card_singleton] at hsum; omega
      have hsub : succFinPartitions P ⊆ (succOnePartitions P).biUnion succFinPartitions := by
        intro Q hQ; obtain ⟨hle, hQf⟩ := mem_succFinPartitions_iff.mp hQ
        cases hle using Relation.ReflTransGen.head_induction_on with
        | refl => exact absurd hQf hfin
        | head hstep hle' => exact mem_biUnion.mpr ⟨_, mem_succOnePartitions_iff.mpr hstep,
            mem_succFinPartitions_iff.mpr ⟨hle', hQf⟩⟩
      have hcard_one : (succOnePartitions P).card = P.parts.card - 1 := by
        rw [← card_erase_of_mem (minSingletonCell_mem_parts hfin)]; symm
        refine card_bij (fun X hX ↦ mergeMinSingleton P X hfin (mem_erase.mp hX).2)
          (fun X hX ↦ mem_succOnePartitions_iff.mpr <|
            (partitionStep_iff_exists_mergeMinSingleton _ _).mpr
              ⟨hfin, X, (mem_erase.mp hX).2, (mem_erase.mp hX).1, rfl⟩)
          (fun A hA B hB h ↦ mergeMinSingleton_inj hfin (mem_erase.mp hA).2
            (mem_erase.mp hB).2 (mem_erase.mp hA).1 (mem_erase.mp hB).1 h)
          (fun Q hQ ↦ by
            obtain ⟨_, X₂, hX₂, hne, rfl⟩ :=
              (partitionStep_iff_exists_mergeMinSingleton Q P).mp (mem_succOnePartitions_iff.mp hQ)
            exact ⟨X₂, mem_erase.mpr ⟨hne, hX₂⟩, rfl⟩)
      rw [← hn]
      calc (succFinPartitions P).card ≤ ∑ R ∈ succOnePartitions P, (succFinPartitions R).card :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _R ∈ succOnePartitions P, (P.parts.card - 2).factorial := sum_le_sum fun R hR ↦ by
            have := partitionStep_card (mem_succOnePartitions_iff.mp hR)
            have hih := ih R.parts.card (by omega) R rfl
            rwa [show R.parts.card - 1 = P.parts.card - 2 by omega] at hih
        _ = (P.parts.card - 1).factorial := by
            rw [sum_const, hcard_one, smul_eq_mul,
              show P.parts.card - 1 = (P.parts.card - 2) + 1 by omega, Nat.factorial_succ]

private lemma two_mul_card_sideParts'_none_le {r : ℕ} {P Q : PairPartition s}
    (hP : P ∈ initialPartitions (fun _ : Fin s ↦ (none : Option (Fin n))) r)
    (hQ : Q ∈ succFinPartitions P) (b : Bool) : 2 * (sideParts' b Q).card ≤ s - r := by
  obtain ⟨i, j, hi, hj, hinter, _, _, rfl⟩ := mem_initialPartitions_iff.mp hP
  obtain ⟨hle, hQfin⟩ := mem_succFinPartitions_iff.mp hQ
  let fi : Fin s → Fin n := if b then j else i; let fj : Fin s → Fin n := if b then i else j
  have hfi : Function.Injective fi := by cases b <;> assumption
  have hinter' : (univ.image fi ∩ univ.image fj).card = r := by
    cases b <;> [exact hinter; simpa only [fi, fj, ↓reduceIte, inter_comm] using hinter]
  let freeS := univ.filter fun a : Fin s ↦ fi a ∉ univ.image fj
  have hfree_card : freeS.card = s - r := by
    have hsdiff := card_sdiff_add_card_inter (univ.image fi) (univ.image fj)
    rw [card_image_of_injective _ hfi, card_univ, Fintype.card_fin, hinter'] at hsdiff
    have hbij : freeS.card = (univ.image fi \ univ.image fj).card := card_bij (fun a _ ↦ fi a)
      (fun a ha ↦ mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h ↦ hfi h) (fun v hv ↦ by
        obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv; obtain ⟨a, _, rfl⟩ := mem_image.mp hv1
        exact ⟨a, mem_filter.mpr ⟨mem_univ _, hv2⟩, rfl⟩)
    omega
  have hsub : (sideParts' b Q).biUnion id ⊆ freeS.image (fun a ↦ (b, a)) := by
    intro u hu; obtain ⟨Y, hY, huY⟩ := mem_biUnion.mp hu
    have hYQ := (mem_filter.mp hY).1; have hYb := (mem_filter.mp hY).2; have hu1 := hYb u huY
    refine mem_image.mpr ⟨u.2, mem_filter.mpr ⟨mem_univ _, fun him ↦ ?_⟩, Prod.ext hu1.symm rfl⟩
    obtain ⟨c, _, hfc⟩ := mem_image.mp him
    obtain ⟨Z, hZ, hPZ⟩ := partitionLe_refines hle
      ((tuplePairPartition i j).part_mem.mpr (mem_univ u))
    have hZY : Z = Y :=
      Q.eq_of_mem_parts hZ hYQ (hPZ ((tuplePairPartition i j).mem_part (mem_univ u))) huY
    have hmemP : (!b, c) ∈ (tuplePairPartition i j).part u := by
      rw [mem_part_tuplePairPartition_iff]; rcases u with ⟨b1, a⟩; simp only at hu1; subst hu1
      cases b1 <;> simpa [fi, fj, tuplePairVal_def] using hfc.symm
    have hnb := hYb (!b, c) (hZY ▸ hPZ hmemP); cases b <;> simp at hnb
  calc 2 * (sideParts' b Q).card = ∑ _Y ∈ sideParts' b Q, 2 := by simp [mul_comm]
    _ ≤ ((sideParts' b Q).biUnion id).card := (sum_le_sum fun Y hY ↦
        (mem_finalPartitions_iff.mp hQfin) Y (mem_filter.mp hY).1).trans_eq
        (card_biUnion (Q.disjoint.subset (filter_subset _ _))).symm
    _ ≤ s - r := (card_le_card hsub).trans (card_image_le.trans_eq hfree_card)

private lemma sum_injLabelings_decode_le (b : Bool) (Q : PairPartition s)
    (h : (Fin s → Fin n) → ℝ) (hh : ∀ i, 0 ≤ h i) :
    ∑ f ∈ injLabelings Q n, h (if b then decodeRight f else decodeLeft f) ≤
      (n : ℝ) ^ (sideParts' (!b) Q).card * ∑ i : Fin s → Fin n, h i := by
  let dec : (Q.parts → Fin n) → (Fin s → Fin n) := fun f ↦ if b then decodeRight f else decodeLeft f
  rw [← sum_fiberwise_of_maps_to (g := dec) (t := (univ : Finset (Fin s → Fin n)))
    (fun _ _ ↦ mem_univ _), mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hcongr : ∑ f ∈ (injLabelings Q n).filter (fun f ↦ dec f = i), h (dec f) =
      (((injLabelings Q n).filter (fun f ↦ dec f = i)).card : ℝ) * h i := by
    rw [sum_congr rfl fun f hf ↦ by rw [(mem_filter.mp hf).2], sum_const, nsmul_eq_mul]
  rw [show ∑ f ∈ (injLabelings Q n).filter (fun f ↦ dec f = i),
      h (if b then decodeRight f else decodeLeft f) =
    (((injLabelings Q n).filter (fun f ↦ dec f = i)).card : ℝ) * h i from hcongr]
  refine mul_le_mul_of_nonneg_right ?_ (hh i)
  have hcard : ((injLabelings Q n).filter (fun f ↦ dec f = i)).card ≤
      n ^ (sideParts' (!b) Q).card :=
    (card_le_card_of_injOn (fun f (X : sideParts' (!b) Q) ↦ f ⟨X.1, (mem_filter.mp X.2).1⟩)
      (fun _ _ ↦ mem_univ _) fun f₁ hf₁ f₂ hf₂ heq ↦ by
        have h1 : dec f₁ = i := (mem_filter.mp (mem_coe.mp hf₁)).2
        have h2 : dec f₂ = i := (mem_filter.mp (mem_coe.mp hf₂)).2
        funext X; by_cases hX : X.1 ∈ sideParts' (!b) Q
        · exact congrFun heq ⟨X.1, hX⟩
        · rw [sideParts', mem_filter] at hX; push Not at hX; obtain ⟨u, huX, hu1⟩ := hX X.2
          have hub : u.1 = b := by cases hb : b <;> cases hu : u.1 <;> simp_all
          have hu_eq : (b, u.2) = u := Prod.ext hub.symm rfl
          have hsub : (⟨Q.part (b, u.2), Q.part_mem.mpr (mem_univ _)⟩ : Q.parts) = X :=
            Subtype.ext (Q.part_eq_of_mem X.2 (hu_eq ▸ huX))
          cases b <;> simpa [dec, decodeLeft_apply, decodeRight_apply, hsub] using
            congrFun (h1.trans h2.symm) u.2).trans_eq (by simp)
  exact_mod_cast hcard

private lemma abs_sum_hoeffding_quad_none_sharp_le (hs : 1 ≤ s) (hsn : s ≤ n) (r : ℕ)
    (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (hξ₁ : ∀ (k : Fin s) (i p₀ : Fin s → Fin n), ∑ x : Fin n, ξ (Function.update i k x) p₀ = 0)
    (hξ₂ : ∀ (k : Fin s) (i₀ p : Fin s → Fin n), ∑ x : Fin n, ξ i₀ (Function.update p k x) = 0) :
    |∑ x ∈ quadrupleSet (fun _ : Fin s ↦ (none : Option (Fin n))) r,
        ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2| ≤
      Real.exp (2 * s) * ((s.descFactorial r * (2 * s - r - 1).factorial : ℝ) ^ 2) *
        (n : ℝ) ^ (s - r) * ∑ i : Fin s → Fin n, ∑ p : Fin s → Fin n, ξ i p ^ 2 := by
  let t : Fin s → Option (Fin n) := fun _ ↦ none
  set β : ℝ := ∑ i : Fin s → Fin n, ∑ p : Fin s → Fin n, ξ i p ^ 2
  have hβ_nn : 0 ≤ β := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_eq : ∑ x ∈ quadrupleSet t r, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2 =
      ∑ P ∈ initialPartitions t r, ∑ f ∈ injLabelings P n, ∑ g ∈ injLabelings P n,
        ξ (decodeLeft f) (decodeLeft g) * ξ (decodeRight f) (decodeRight g) := by
    rw [← sum_fiberwise_of_maps_to (g := fun x ↦ tuplePairPartition x.1 x.2.1)
      (t := initialPartitions t r) fun x hx ↦ by
        obtain ⟨hi, hj, _, _, hti, htj, _, hinter⟩ := mem_quadrupleSet_iff.mp hx
        exact mem_initialPartitions_iff.mpr ⟨x.1, x.2.1, hi, hj, hinter, hti, htj, rfl⟩]
    refine sum_congr rfl fun P hP ↦ ?_; rw [← sum_product']; symm
    refine sum_bij (fun fg _ ↦
        (decodeLeft fg.1, decodeRight fg.1, decodeLeft fg.2, decodeRight fg.2)) ?_ ?_ ?_
      (fun _ _ ↦ rfl)
    · rintro ⟨f, g⟩ hfg; rw [mem_product, mem_injLabelings_iff, mem_injLabelings_iff] at hfg
      obtain ⟨hf, hg⟩ := hfg
      obtain ⟨i₀, j₀, hi₀, hj₀, hinter₀, _, _, hP₀⟩ := mem_initialPartitions_iff.mp hP
      have hPf := tuplePairPartition_decode hf; have hPg := tuplePairPartition_decode hg
      obtain ⟨π₁, hπ₁i, hπ₁j⟩ := (exists_perm_comp_eq_iff_tuplePairPartition_eq i₀ j₀
        (decodeLeft f) (decodeRight f)).mpr (hP₀.trans hPf.symm)
      obtain ⟨π₂, hπ₂i, hπ₂j⟩ := (exists_perm_comp_eq_iff_tuplePairPartition_eq i₀ j₀
        (decodeLeft g) (decodeRight g)).mpr (hP₀.trans hPg.symm)
      have hinter : (univ.image (decodeLeft f) ∩ univ.image (decodeRight f)).card = r := by
        rw [hπ₁i, hπ₁j, image_comp, image_comp, ← image_inter _ _ π₁.injective,
          card_image_of_injective _ π₁.injective, hinter₀]
      have htriv : ∀ u : Fin s → Fin n, ExtendsPartial t u := fun _ ↦
        extendsPartial_iff.mpr fun _ _ hv ↦ by simp [t] at hv
      exact mem_filter.mpr ⟨mem_quadrupleSet_iff.mpr ⟨hπ₁i ▸ π₁.injective.comp hi₀,
        hπ₁j ▸ π₁.injective.comp hj₀, hπ₂i ▸ π₂.injective.comp hi₀, hπ₂j ▸ π₂.injective.comp hj₀,
        htriv _, htriv _,
        (exists_perm_comp_eq_iff_tuplePairPartition_eq _ _ _ _).mpr (hPf.trans hPg.symm),
        hinter⟩, hPf⟩
    · intro ⟨f₁, g₁⟩ _ ⟨f₂, g₂⟩ _ heq; simp only [Prod.mk.injEq] at heq
      exact Prod.ext (decode_injective (Prod.ext heq.1 heq.2.1))
        (decode_injective (Prod.ext heq.2.2.1 heq.2.2.2))
    · intro ⟨i, j, p, q⟩ hx; obtain ⟨hxq, hPij⟩ := mem_filter.mp hx
      obtain ⟨_, _, _, _, _, _, hequiv, _⟩ := mem_quadrupleSet_iff.mp hxq
      obtain ⟨f, hf, hfi, hfj⟩ := exists_injLabeling_decode hPij
      obtain ⟨g, hg, hgp, hgq⟩ := exists_injLabeling_decode
        (((exists_perm_comp_eq_iff_tuplePairPartition_eq i j p q).mp hequiv).symm.trans hPij)
      exact ⟨(f, g), mem_product.mpr ⟨hf, hg⟩, by simp [hfi, hfj, hgp, hgq]⟩
  have hP_bound : ∀ P ∈ initialPartitions t r,
      |∑ f ∈ injLabelings P n, ∑ g ∈ injLabelings P n,
        ξ (decodeLeft f) (decodeLeft g) * ξ (decodeRight f) (decodeRight g)| ≤
      Real.exp (2 * s) * (n : ℝ) ^ (s - r) * (((2 * s - r - 1).factorial : ℝ) ^ 2) * β := by
    intro P hP
    have hPadm : P ∈ admissiblePartitions t r :=
      mem_admissiblePartitions_iff.mpr ⟨P, hP, partitionLe_refl P⟩
    have hrest_eq : ∀ Q : PairPartition s, restrictedCodes t Q = injLabelings Q n := fun Q ↦ by
      ext f; simp [mem_restrictedCodes_iff, mem_injLabelings_iff, t]
    have hexp : ∑ f ∈ injLabelings P n, ∑ g ∈ injLabelings P n,
          ξ (decodeLeft f) (decodeLeft g) * ξ (decodeRight f) (decodeRight g) =
        ∑ Q ∈ succFinPartitions P, ∑ S ∈ succFinPartitions P,
          ((-1 : ℝ) ^ (P.parts.card - Q.parts.card) * (partitionPathCount P Q : ℝ)) *
          ((-1 : ℝ) ^ (P.parts.card - S.parts.card) * (partitionPathCount P S : ℝ)) *
          ∑ x ∈ injLabelings Q n ×ˢ injLabelings S n,
            ξ (decodeLeft x.1) (decodeLeft x.2) * ξ (decodeRight x.1) (decodeRight x.2) := by
      rw [sum_comm, sum_congr rfl fun g _ ↦ by
        simpa only [hrest_eq] using sum_restrictedCodes_eq_sum_succFinPartitions hξ₁ hPadm _ _,
        sum_comm]
      refine sum_congr rfl fun Q _ ↦ ?_
      rw [← mul_sum, sum_comm,
        sum_congr rfl fun f' _ ↦ sum_injLabelings_eq_sum_succFinPartitions hξ₂ P _ _,
        sum_comm, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by rw [← mul_sum, ← mul_assoc, sum_product]
    rw [hexp]
    have hQS : ∀ Q ∈ succFinPartitions P, ∀ S ∈ succFinPartitions P,
        |((-1 : ℝ) ^ (P.parts.card - Q.parts.card) * (partitionPathCount P Q : ℝ)) *
          ((-1 : ℝ) ^ (P.parts.card - S.parts.card) * (partitionPathCount P S : ℝ)) *
          ∑ x ∈ injLabelings Q n ×ˢ injLabelings S n,
            ξ (decodeLeft x.1) (decodeLeft x.2) * ξ (decodeRight x.1) (decodeRight x.2)| ≤
          Real.exp (2 * s) * (n : ℝ) ^ (s - r) * β := by
      intro Q hQ S hS
      let PQS := injLabelings Q n ×ˢ injLabelings S n
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      have hα : (partitionPathCount P Q : ℝ) * (partitionPathCount P S : ℝ) ≤ Real.exp (2 * s) :=
        (mul_le_mul (partitionPathCount_le_exp P Q hQ) (partitionPathCount_le_exp P S hS)
          (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; ring_nf)
      have hCS : |∑ x ∈ PQS, ξ (decodeLeft x.1) (decodeLeft x.2) *
            ξ (decodeRight x.1) (decodeRight x.2)| ≤
          √(∑ x ∈ PQS, ξ (decodeLeft x.1) (decodeLeft x.2) ^ 2) *
          √(∑ x ∈ PQS, ξ (decodeRight x.1) (decodeRight x.2) ^ 2) :=
        ((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ ↦ abs_mul _ _)).trans <| by
          simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt PQS
            (fun x ↦ |ξ (decodeLeft x.1) (decodeLeft x.2)|)
            (fun x ↦ |ξ (decodeRight x.1) (decodeRight x.2)|)
      have hL2 : ∀ b : Bool, ∑ x ∈ PQS, ξ (if b then decodeRight x.1 else decodeLeft x.1)
            (if b then decodeRight x.2 else decodeLeft x.2) ^ 2 ≤
          (n : ℝ) ^ ((sideParts' (!b) Q).card + (sideParts' (!b) S).card) * β := fun b ↦ by
        rw [sum_product]
        calc ∑ f' ∈ injLabelings Q n, ∑ g' ∈ injLabelings S n,
                ξ (if b then decodeRight f' else decodeLeft f')
                  (if b then decodeRight g' else decodeLeft g') ^ 2
            ≤ ∑ f' ∈ injLabelings Q n, (n : ℝ) ^ (sideParts' (!b) S).card *
                ∑ p : Fin s → Fin n, ξ (if b then decodeRight f' else decodeLeft f') p ^ 2 :=
              sum_le_sum fun f' _ ↦ sum_injLabelings_decode_le b S
                (fun p ↦ ξ (if b then decodeRight f' else decodeLeft f') p ^ 2)
                (fun _ ↦ sq_nonneg _)
          _ ≤ (n : ℝ) ^ (sideParts' (!b) S).card * ((n : ℝ) ^ (sideParts' (!b) Q).card * β) := by
              rw [← mul_sum]; exact mul_le_mul_of_nonneg_left
                (sum_injLabelings_decode_le b Q (fun i ↦ ∑ p : Fin s → Fin n, ξ i p ^ 2)
                  (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
          _ = (n : ℝ) ^ ((sideParts' (!b) Q).card + (sideParts' (!b) S).card) * β := by
              rw [pow_add]; ring
      let eT := (sideParts' true Q).card + (sideParts' true S).card
      let eF := (sideParts' false Q).card + (sideParts' false S).card
      have hsqrt_prod : √((n : ℝ) ^ eT * β) * √((n : ℝ) ^ eF * β) ≤ (n : ℝ) ^ (s - r) * β := by
        rw [← Real.sqrt_mul (by positivity)]
        have hpow : (n : ℝ) ^ (eT + eF) ≤ (n : ℝ) ^ (2 * (s - r)) :=
          pow_le_pow_right₀ (by exact_mod_cast hs.trans hsn) (by
            have := two_mul_card_sideParts'_none_le hP hQ false
            have := two_mul_card_sideParts'_none_le hP hQ true
            have := two_mul_card_sideParts'_none_le hP hS false
            have := two_mul_card_sideParts'_none_le hP hS true; omega)
        have hle' : (n : ℝ) ^ eT * β * ((n : ℝ) ^ eF * β) ≤ ((n : ℝ) ^ (s - r) * β) ^ 2 :=
          (by rw [pow_add]; ring : _ = (n : ℝ) ^ (eT + eF) * β ^ 2).trans_le
            ((mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans_eq
              (by rw [mul_pow, ← pow_mul, mul_comm (s - r) 2]))
        exact (Real.sqrt_le_sqrt hle').trans_eq (Real.sqrt_sq (by positivity))
      exact (mul_le_mul hα (hCS.trans ((mul_le_mul (Real.sqrt_le_sqrt (by simpa using hL2 false))
        (Real.sqrt_le_sqrt (by simpa using hL2 true)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans hsqrt_prod)) (abs_nonneg _) (Real.exp_nonneg _)).trans_eq
        (by ring)
    have hsucc_card : ((succFinPartitions P).card : ℝ) ^ 2 ≤
        ((2 * s - r - 1).factorial : ℝ) ^ 2 := by
      have hnat : (succFinPartitions P).card ^ 2 ≤ (2 * s - r - 1).factorial ^ 2 :=
        Nat.pow_le_pow_left (card_parts_initialPartition_none hP ▸ card_succFinPartitions_le P) 2
      exact_mod_cast hnat
    calc |∑ Q ∈ succFinPartitions P, ∑ S ∈ succFinPartitions P, _|
        ≤ Real.exp (2 * s) * (n : ℝ) ^ (s - r) * ((succFinPartitions P).card : ℝ) ^ 2 * β :=
          ((abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun Q hQ ↦
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS ↦ hQS Q hQ S hS)).trans_eq
            (by simp only [sum_const, nsmul_eq_mul]; ring)
      _ ≤ Real.exp (2 * s) * (n : ℝ) ^ (s - r) * (((2 * s - r - 1).factorial : ℝ) ^ 2) * β := by
          gcongr
  rw [hsum_eq]
  have hI : ((initialPartitions t r).card : ℝ) ≤ (s.descFactorial r : ℝ) ^ 2 := by
    exact_mod_cast card_initialPartitions_none_le r
  calc |∑ P ∈ initialPartitions t r, _|
      ≤ Real.exp (2 * s) * ((initialPartitions t r).card : ℝ) *
          (((2 * s - r - 1).factorial : ℝ) ^ 2) * (n : ℝ) ^ (s - r) * β :=
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun P hP ↦ hP_bound P hP)).trans_eq
          (by simp only [sum_const, nsmul_eq_mul]; ring)
    _ ≤ Real.exp (2 * s) * ((s.descFactorial r : ℝ) ^ 2) *
          (((2 * s - r - 1).factorial : ℝ) ^ 2) * (n : ℝ) ^ (s - r) * β := by gcongr
    _ = Real.exp (2 * s) * ((s.descFactorial r * (2 * s - r - 1).factorial : ℝ) ^ 2) *
          (n : ℝ) ^ (s - r) * β := by ring

private def ptSingle (a : Fin s) (v : Fin n) : Fin s → Option (Fin n) :=
  fun c ↦ if c = a then some v else none

private def ptPair (a₁ a₂ : Fin s) (l₁ l₂ : Fin n) : Fin s → Option (Fin n) :=
  fun c ↦ if c = a₁ then some l₁ else if c = a₂ then some l₂ else none

private lemma domCard_ptSingle (a : Fin s) (v : Fin n) : domCard (ptSingle a v) = 1 := by
  have hf : univ.filter (fun c : Fin s ↦ (ptSingle a v c).isSome) = {a} := by
    ext c; rw [mem_filter]; by_cases h : c = a <;> simp [ptSingle, h]
  simp [domCard, hf]

private lemma domCard_ptPair {a₁ a₂ : Fin s} (ha : a₁ ≠ a₂) (l₁ l₂ : Fin n) :
    domCard (ptPair a₁ a₂ l₁ l₂) = 2 := by
  have hf : univ.filter (fun c : Fin s ↦ (ptPair a₁ a₂ l₁ l₂ c).isSome) = {a₁, a₂} := by
    ext c; rw [mem_filter]
    by_cases h1 : c = a₁ <;> by_cases h2 : c = a₂ <;> simp [ptPair, h1, h2, ha.symm]
  simp [domCard, hf, card_pair ha]

private lemma ptSingle_inj {l₁ l₂ : Fin n} (hl : l₁ ≠ l₂) :
    Function.Injective (fun ab : Fin s × Bool ↦ ptSingle ab.1 (if ab.2 then l₂ else l₁)) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq; have hv := congrFun heq a₁
  have ha : a₁ = a₂ := by by_contra hne; simp [ptSingle, hne] at hv
  subst ha
  exact Prod.ext rfl (by cases b₁ <;> cases b₂ <;> simp [ptSingle, hl, hl.symm] at hv ⊢)

private lemma ptPair_injOn {l₁ l₂ : Fin n} (hl : l₁ ≠ l₂) :
    Set.InjOn (fun p : Fin s × Fin s ↦ ptPair p.1 p.2 l₁ l₂)
      ((univ.filter fun p : Fin s × Fin s ↦ p.1 ≠ p.2) : Set (Fin s × Fin s)) := by
  intro ⟨a₁, a₂⟩ h1 ⟨b₁, b₂⟩ _ heq
  have h1' : a₁ ≠ a₂ := (mem_filter.mp (mem_coe.mp h1)).2
  have hv1 := congrFun heq a₁; have hv2 := congrFun heq a₂
  simp only [ptPair, ↓reduceIte, h1'.symm] at hv1 hv2
  have ha1 : a₁ = b₁ := by
    by_contra hne; by_cases h2b : a₁ = b₂
    · subst h2b; simp [hne, hl] at hv1
    · simp [hne, h2b] at hv1
  have ha2 : a₂ = b₂ := by
    by_contra hne; by_cases h1b : a₂ = b₁
    · subst h1b; simp [hl.symm] at hv2
    · simp [hne, h1b] at hv2
  exact Prod.ext ha1 ha2

private noncomputable def pairPartInj (s n : ℕ) (l₁ l₂ : Fin n) :
    Finset (Fin s → Option (Fin n)) := by
  classical
  exact ((univ : Finset (Fin s × Bool)).image fun ab ↦ ptSingle ab.1 (if ab.2 then l₂ else l₁)) ∪
    ((univ.filter fun p : Fin s × Fin s ↦ p.1 ≠ p.2).image fun p ↦ ptPair p.1 p.2 l₁ l₂)

private lemma disjoint_pairPartInj_union (l₁ l₂ : Fin n) :
    Disjoint ((univ : Finset (Fin s × Bool)).image fun ab ↦ ptSingle ab.1 (if ab.2 then l₂ else l₁))
      ((univ.filter fun p : Fin s × Fin s ↦ p.1 ≠ p.2).image fun p ↦ ptPair p.1 p.2 l₁ l₂) :=
  disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.mp h1
    obtain ⟨⟨a₁, a₂⟩, hp, heq⟩ := mem_image.mp h2
    have h1' := domCard_ptSingle a (if b then l₂ else l₁)
    have h2' := domCard_ptPair (mem_filter.mp hp).2 l₁ l₂
    dsimp only at heq h2'; rw [heq, h1'] at h2'; omega

private lemma card_offDiag_fin (s : ℕ) :
    (univ.filter fun p : Fin s × Fin s ↦ p.1 ≠ p.2).card = s * (s - 1) := by
  rw [card_filter, Fintype.sum_prod_type]
  have hrow : ∀ a : Fin s, (∑ b : Fin s, if a ≠ b then 1 else 0) = s - 1 := fun a ↦ by
    rw [← card_filter, show univ.filter (fun b : Fin s ↦ a ≠ b) = univ.erase a by
        ext b; simp [ne_comm], card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  simp_rw [hrow, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private lemma card_pairPartInj {l₁ l₂ : Fin n} (hl : l₁ ≠ l₂) :
    (pairPartInj s n l₁ l₂).card = s * (s + 1) := by
  classical
  rw [pairPartInj, card_union_of_disjoint (disjoint_pairPartInj_union l₁ l₂),
    card_image_of_injective _ (ptSingle_inj hl), card_image_of_injOn (ptPair_injOn hl),
    card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_offDiag_fin]
  cases s with | zero => simp | succ s' => simp only [Nat.add_sub_cancel]; ring

private lemma extendsPartial_ptSingle_iff (a : Fin s) (v : Fin n) (i : Fin s → Fin n) :
    ExtendsPartial (ptSingle a v) i ↔ i a = v := by
  simp only [extendsPartial_iff, ptSingle]
  exact ⟨fun h ↦ h a v (by simp), fun h c w hc ↦ by
    split_ifs at hc with hca; simp only [Option.some.injEq] at hc; exact hca ▸ hc ▸ h⟩

private lemma extendsPartial_ptPair_iff {a₁ a₂ : Fin s} (ha : a₁ ≠ a₂) (l₁ l₂ : Fin n)
    (i : Fin s → Fin n) : ExtendsPartial (ptPair a₁ a₂ l₁ l₂) i ↔ i a₁ = l₁ ∧ i a₂ = l₂ := by
  simp only [extendsPartial_iff, ptPair]
  refine ⟨fun h ↦ ⟨h a₁ l₁ (by simp), h a₂ l₂ (by simp [ha.symm])⟩, fun ⟨h1, h2⟩ c w hc ↦ ?_⟩
  split_ifs at hc with hc1 hc2 <;> simp only [Option.some.injEq] at hc
  · exact hc1 ▸ hc ▸ h1
  · exact hc2 ▸ hc ▸ h2

private lemma sum_pairPartInj_inclusion_exclusion {l₁ l₂ : Fin n} (hl : l₁ ≠ l₂)
    (g : (Fin s → Fin n) → ℝ) :
    ∑ i ∈ (injTupleSet n s).filter (fun i ↦ ∃ a : Fin s, i a = l₁ ∨ i a = l₂), g i =
      ∑ t ∈ pairPartInj s n l₁ l₂, (-1 : ℝ) ^ (domCard t + 1) *
        ∑ i ∈ (injTupleSet n s).filter (ExtendsPartial t), g i := by
  classical
  let offDiag := univ.filter fun p : Fin s × Fin s ↦ p.1 ≠ p.2
  rw [pairPartInj, sum_union (disjoint_pairPartInj_union l₁ l₂),
    sum_image (g := fun ab : Fin s × Bool ↦ ptSingle ab.1 (if ab.2 then l₂ else l₁))
      (fun _ _ _ _ h ↦ ptSingle_inj hl h),
    sum_image (g := fun p : Fin s × Fin s ↦ ptPair p.1 p.2 l₁ l₂) (ptPair_injOn hl)]
  have hs1 : ∑ ab : Fin s × Bool,
        (-1 : ℝ) ^ (domCard (ptSingle ab.1 (if ab.2 then l₂ else l₁)) + 1) *
        ∑ i ∈ (injTupleSet n s).filter
          (ExtendsPartial (ptSingle ab.1 (if ab.2 then l₂ else l₁))), g i =
      ∑ i ∈ injTupleSet n s, ((∑ a : Fin s, if i a = l₁ then (1 : ℝ) else 0) +
        (∑ a : Fin s, if i a = l₂ then (1 : ℝ) else 0)) * g i := by
    simp_rw [domCard_ptSingle, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul,
      extendsPartial_ptSingle_iff, sum_filter]
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [sum_add_distrib, sum_comm, sum_comm (s := (univ : Finset (Fin s))), ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hrow : ∀ v : Fin n, (∑ a : Fin s, if i a = v then g i else 0) =
        (∑ a : Fin s, if i a = v then (1 : ℝ) else 0) * g i := fun v ↦ by
      rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hrow l₂, hrow l₁]; ring
  have hs2 : ∑ p ∈ offDiag, (-1 : ℝ) ^ (domCard (ptPair p.1 p.2 l₁ l₂) + 1) *
        ∑ i ∈ (injTupleSet n s).filter (ExtendsPartial (ptPair p.1 p.2 l₁ l₂)), g i =
      -∑ i ∈ injTupleSet n s,
        (∑ p ∈ offDiag, if i p.1 = l₁ ∧ i p.2 = l₂ then (1 : ℝ) else 0) * g i := by
    have hterm : ∀ p ∈ offDiag, (-1 : ℝ) ^ (domCard (ptPair p.1 p.2 l₁ l₂) + 1) *
          ∑ i ∈ (injTupleSet n s).filter (ExtendsPartial (ptPair p.1 p.2 l₁ l₂)), g i =
        -(∑ i ∈ injTupleSet n s, (if i p.1 = l₁ ∧ i p.2 = l₂ then (1 : ℝ) else 0) * g i) := by
      intro p hp; have ha : p.1 ≠ p.2 := (mem_filter.mp hp).2
      rw [domCard_ptPair ha, show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num, neg_one_mul, sum_filter]
      congr 1; refine sum_congr rfl fun i _ ↦ ?_
      simp only [extendsPartial_ptPair_iff ha]; split_ifs <;> ring
    rw [sum_congr rfl hterm, sum_neg_distrib, sum_comm]
    congr 1; exact sum_congr rfl fun i _ ↦ (sum_mul _ _ _).symm
  rw [hs1, hs2, ← sub_eq_add_neg, ← sum_sub_distrib]
  have hpt : ∀ i ∈ injTupleSet n s,
      ((∑ a : Fin s, if i a = l₁ then (1 : ℝ) else 0) +
        (∑ a : Fin s, if i a = l₂ then (1 : ℝ) else 0)) * g i -
      (∑ p ∈ offDiag, if i p.1 = l₁ ∧ i p.2 = l₂ then (1 : ℝ) else 0) * g i =
      if ∃ a : Fin s, i a = l₁ ∨ i a = l₂ then g i else 0 := by
    intro i hi; have hi_inj : Function.Injective i := mem_injTupleSet.mp hi
    have hind : ∀ v : Fin n, (∑ a : Fin s, if i a = v then (1 : ℝ) else 0) =
        if ∃ a : Fin s, i a = v then (1 : ℝ) else 0 := fun v ↦ by
      by_cases hv : ∃ a : Fin s, i a = v
      · obtain ⟨a₀, ha₀⟩ := hv
        rw [ite_eq_left ⟨a₀, ha₀⟩, sum_eq_single a₀
            (fun a _ ha ↦ ite_eq_right fun h ↦ ha (hi_inj (h.trans ha₀.symm)))
            (fun h ↦ absurd (mem_univ _) h), ite_eq_left ha₀]
      · rw [ite_eq_right hv]; exact sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hv ⟨a, h⟩
    have hoff : (∑ p ∈ offDiag, if i p.1 = l₁ ∧ i p.2 = l₂ then (1 : ℝ) else 0) =
        (∑ a : Fin s, if i a = l₁ then (1 : ℝ) else 0) *
          (∑ b : Fin s, if i b = l₂ then (1 : ℝ) else 0) := by
      have hsub : ∑ p ∈ offDiag, (if i p.1 = l₁ ∧ i p.2 = l₂ then (1 : ℝ) else 0) =
          ∑ p : Fin s × Fin s, (if i p.1 = l₁ ∧ i p.2 = l₂ then (1 : ℝ) else 0) :=
        sum_subset (filter_subset _ _) fun p _ hp ↦ by
          have heq : p.1 = p.2 := by
            simp only [offDiag, mem_filter, mem_univ, true_and, not_not] at hp; exact hp
          exact ite_eq_right fun ⟨h1, h2⟩ ↦ hl (h1.symm.trans (heq ▸ h2))
      rw [hsub, sum_mul]; simp_rw [mul_sum]; rw [← Fintype.sum_prod_type']
      exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp_all
    rw [hoff, hind l₁, hind l₂]
    by_cases h1 : ∃ a₁ : Fin s, i a₁ = l₁ <;> by_cases h2 : ∃ a₂ : Fin s, i a₂ = l₂
    · obtain ⟨a₁, ha₁⟩ := h1; rw [ite_eq_left ⟨a₁, ha₁⟩, ite_eq_left h2,
        ite_eq_left ⟨a₁, Or.inl ha₁⟩]; ring
    · obtain ⟨a₁, ha₁⟩ := h1; rw [ite_eq_left ⟨a₁, ha₁⟩, ite_eq_right h2,
        ite_eq_left ⟨a₁, Or.inl ha₁⟩]; ring
    · obtain ⟨a₂, ha₂⟩ := h2; rw [ite_eq_right h1, ite_eq_left ⟨a₂, ha₂⟩,
        ite_eq_left ⟨a₂, Or.inr ha₂⟩]; ring
    · have hn12 : ¬∃ a : Fin s, i a = l₁ ∨ i a = l₂ := fun ⟨a, ha⟩ ↦
        ha.elim (fun h ↦ h1 ⟨a, h⟩) (fun h ↦ h2 ⟨a, h⟩)
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hn12]; ring
  rw [sum_congr rfl hpt, ← sum_filter]

private lemma doubleCount_pairPartInj_le (hs : 2 ≤ s) (hn : 1 ≤ n)
    (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) :
    ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, ∑ t ∈ pairPartInj s n l₁ l₂,
        ∑ _r ∈ Icc (domCard t) s,
          ∑ i ∈ univ.filter (ExtendsPartial t), ∑ p : Fin s → Fin n, ξ i p ^ 2 ≤
      (2 * ((n : ℝ) - 1) * (s : ℝ) ^ 2 + (s : ℝ) * ((s : ℝ) - 1) ^ 2) *
        ∑ i : Fin s → Fin n, ∑ p : Fin s → Fin n, ξ i p ^ 2 := by
  classical
  let F : (Fin s → Fin n) → ℝ := fun i ↦ ∑ p : Fin s → Fin n, ξ i p ^ 2
  set β : ℝ := ∑ i : Fin s → Fin n, F i
  let offDiag : Finset (Fin s × Fin s) := univ.filter fun p ↦ p.1 ≠ p.2
  let s1 (a : Fin s) (l : Fin n) : ℝ := ∑ i ∈ univ.filter (fun i ↦ i a = l), F i
  let s2 (p : Fin s × Fin s) (l₁ l₂ : Fin n) : ℝ :=
    ∑ i ∈ univ.filter (fun i ↦ i p.1 = l₁ ∧ i p.2 = l₂), F i
  have hsplit_pair : ∀ (l₁ l₂ : Fin n) (_hl : l₁ ≠ l₂),
      ∑ t ∈ pairPartInj s n l₁ l₂, ∑ _r ∈ Icc (domCard t) s,
        ∑ i ∈ univ.filter (ExtendsPartial t), F i =
      (s : ℝ) * ∑ ab ∈ (univ : Finset (Fin s × Bool)), s1 ab.1 (if ab.2 then l₂ else l₁) +
      ((s : ℝ) - 1) * ∑ p ∈ offDiag, s2 p l₁ l₂ := fun l₁ l₂ hl ↦ by
    rw [pairPartInj, sum_union (disjoint_pairPartInj_union l₁ l₂),
      sum_image (g := fun ab : Fin s × Bool ↦ ptSingle ab.1 (if ab.2 then l₂ else l₁))
        (fun _ _ _ _ h ↦ ptSingle_inj hl h),
      sum_image (g := fun p : Fin s × Fin s ↦ ptPair p.1 p.2 l₁ l₂) (ptPair_injOn hl),
      mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
      have hcard : (Icc (domCard (ptSingle a (if b then l₂ else l₁))) s).card = s := by
        rw [domCard_ptSingle, Nat.card_Icc]; omega
      simp_rw [sum_const, nsmul_eq_mul, hcard, extendsPartial_ptSingle_iff]; rfl
    · refine sum_congr rfl fun ⟨a₁, a₂⟩ hp ↦ ?_
      have ha : a₁ ≠ a₂ := (mem_filter.mp hp).2
      have hcard : ((Icc (domCard (ptPair a₁ a₂ l₁ l₂)) s).card : ℝ) = (s : ℝ) - 1 := by
        rw [domCard_ptPair ha, Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [sum_const, nsmul_eq_mul, hcard, extendsPartial_ptPair_iff ha]; rfl
  have hsum1 : ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, (s : ℝ) *
        ∑ ab ∈ (univ : Finset (Fin s × Bool)), s1 ab.1 (if ab.2 then l₂ else l₁) =
      2 * ((n : ℝ) - 1) * (s : ℝ) ^ 2 * β := by
    have hconst_l : ∀ a : Fin s, ∑ l : Fin n, ∑ _l' ∈ univ.erase l, s1 a l = ((n : ℝ) - 1) * β :=
      fun a ↦ by
        calc ∑ l : Fin n, ∑ _l' ∈ univ.erase l, s1 a l
            = ((n : ℝ) - 1) * ∑ l : Fin n, s1 a l := by
              rw [mul_sum]; refine sum_congr rfl fun l _ ↦ ?_
              rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
          _ = ((n : ℝ) - 1) * β := by
              congr 1; exact sum_fiberwise_of_maps_to (s := univ) (g := fun i : Fin s → Fin n ↦ i a)
                (t := univ) (fun _ _ ↦ mem_univ _) F
    have hinner_ab : ∀ ab : Fin s × Bool, ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁,
        s1 ab.1 (if ab.2 then l₂ else l₁) = ((n : ℝ) - 1) * β := by
      rintro ⟨a, _ | _⟩
      · exact hconst_l a
      · rw [sum_comm' (t' := univ) (s' := fun l₂ ↦ univ.erase l₂)
          (by intro l₁ l₂; simp [mem_erase, ne_comm])]
        exact hconst_l a
    simp_rw [← mul_sum]
    have hsw : ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, ∑ ab : Fin s × Bool,
          s1 ab.1 (if ab.2 then l₂ else l₁) =
        ∑ ab : Fin s × Bool, ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁,
          s1 ab.1 (if ab.2 then l₂ else l₁) :=
      (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
    rw [hsw, sum_congr rfl fun ab _ ↦ hinner_ab ab]
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hsum2 : ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, ((s : ℝ) - 1) * ∑ p ∈ offDiag, s2 p l₁ l₂ ≤
      (s : ℝ) * ((s : ℝ) - 1) ^ 2 * β := by
    have hoff_card : (offDiag.card : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
      rw [card_offDiag_fin, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    have hinner_p : ∀ p : Fin s × Fin s,
        ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, s2 p l₁ l₂ ≤ β := fun p ↦ by
      calc ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, s2 p l₁ l₂
          ≤ ∑ l₁ : Fin n, ∑ l₂ : Fin n, s2 p l₁ l₂ :=
            sum_le_sum fun _ _ ↦ sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
              fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
        _ = ∑ l : Fin n × Fin n, ∑ i ∈ univ.filter (fun i ↦ (i p.1, i p.2) = l), F i := by
            rw [← Fintype.sum_prod_type']
            exact sum_congr rfl fun _ _ ↦ sum_congr (by ext i; simp [Prod.ext_iff]) fun _ _ ↦ rfl
        _ = β := sum_fiberwise_of_maps_to (s := univ) (g := fun i : Fin s → Fin n ↦ (i p.1, i p.2))
            (t := univ) (fun _ _ ↦ mem_univ _) F
    simp_rw [← mul_sum]
    have hs_sub_nn : (0 : ℝ) ≤ (s : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
      linarith
    calc ((s : ℝ) - 1) * ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, ∑ p ∈ offDiag, s2 p l₁ l₂
        = ((s : ℝ) - 1) * ∑ p ∈ offDiag, ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, s2 p l₁ l₂ := by
          congr 1; rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
      _ ≤ ((s : ℝ) - 1) * ∑ _p ∈ offDiag, β :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ hinner_p p) hs_sub_nn
      _ = (s : ℝ) * ((s : ℝ) - 1) ^ 2 * β := by rw [sum_const, nsmul_eq_mul, hoff_card]; ring
  calc ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, ∑ t ∈ pairPartInj s n l₁ l₂,
          ∑ _r ∈ Icc (domCard t) s, ∑ i ∈ univ.filter (ExtendsPartial t), F i
      = (∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, (s : ℝ) *
            ∑ ab ∈ (univ : Finset (Fin s × Bool)), s1 ab.1 (if ab.2 then l₂ else l₁)) +
        (∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, ((s : ℝ) - 1) * ∑ p ∈ offDiag, s2 p l₁ l₂) := by
          simp_rw [← sum_add_distrib]
          exact sum_congr rfl fun l₁ _ ↦ sum_congr rfl fun l₂ hl₂ ↦
            hsplit_pair l₁ l₂ (mem_erase.mp hl₂).1.symm
    _ ≤ 2 * ((n : ℝ) - 1) * (s : ℝ) ^ 2 * β + (s : ℝ) * ((s : ℝ) - 1) ^ 2 * β := by
        rw [hsum1]; gcongr
    _ = (2 * ((n : ℝ) - 1) * (s : ℝ) ^ 2 + (s : ℝ) * ((s : ℝ) - 1) ^ 2) * β := by ring

end PartitionHelpers

section Lemma72

variable {n s : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

private lemma integral_perm_mul_sum_extendsPartial
    (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) {t : Fin s → Option (Fin n)} :
    ∑ i ∈ (injTupleSet n s).filter (ExtendsPartial t),
      ∑ j ∈ (injTupleSet n s).filter (ExtendsPartial t),
        ∫ π, ξ i (π ∘ i) * ξ j (π ∘ j) ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∑ r ∈ Icc (domCard t) s, (((n - (2 * s - r)).factorial : ℝ) / (n.factorial : ℝ)) *
        ∑ x ∈ quadrupleSet t r, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2 := by
  classical
  let equivPairs (i j : Fin s → Fin n) :=
    (univ : Finset ((Fin s → Fin n) × (Fin s → Fin n))).filter
      fun pq ↦ ∃ π₀ : Equiv.Perm (Fin n), pq.1 = π₀ ∘ i ∧ pq.2 = π₀ ∘ j
  have hpair : ∀ i ∈ (injTupleSet n s).filter (ExtendsPartial t),
      ∀ j ∈ (injTupleSet n s).filter (ExtendsPartial t),
      (∫ π, ξ i (π ∘ i) * ξ j (π ∘ j) ∂Equiv.Perm.uniformMeasure (Fin n)) =
        (((n - (2 * s - (univ.image i ∩ univ.image j).card)).factorial : ℝ) / (n.factorial : ℝ)) *
          ∑ pq ∈ equivPairs i j, ξ i pq.1 * ξ j pq.2 := by
    intro i hi j hj
    have hi_inj : Function.Injective i := mem_injTupleSet.mp (mem_filter.mp hi).1
    have hj_inj : Function.Injective j := mem_injTupleSet.mp (mem_filter.mp hj).1
    rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin]
    have hfib : ∑ π : Equiv.Perm (Fin n), ξ i (π ∘ i) * ξ j (π ∘ j) =
        ∑ pq ∈ equivPairs i j,
          ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) ↦ (π ∘ i, π ∘ j) = pq),
            ξ i pq.1 * ξ j pq.2 := by
      rw [← sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) ↦ (π ∘ i, π ∘ j))
        (t := equivPairs i j) (fun π _ ↦ mem_filter.mpr ⟨mem_univ _, π, rfl, rfl⟩)]
      refine sum_congr rfl fun pq _ ↦ sum_congr rfl fun π hπ ↦ ?_
      have hEq := (mem_filter.mp hπ).2; rw [← congrArg Prod.fst hEq, ← congrArg Prod.snd hEq]
    have hU_card : (univ.image i ∪ univ.image j).card =
        2 * s - (univ.image i ∩ univ.image j).card := by
      have hu := card_union_add_card_inter (univ.image i) (univ.image j)
      rw [card_image_of_injective _ hi_inj, card_image_of_injective _ hj_inj,
        card_univ, Fintype.card_fin] at hu; omega
    have hterm : ∀ pq ∈ equivPairs i j,
        (∑ _π ∈ univ.filter (fun π : Equiv.Perm (Fin n) ↦ (π ∘ i, π ∘ j) = pq),
          ξ i pq.1 * ξ j pq.2) =
          (((n - (2 * s - (univ.image i ∩ univ.image j).card)).factorial : ℝ)) *
            (ξ i pq.1 * ξ j pq.2) := by
      rintro ⟨p, q⟩ hpq; obtain ⟨π₀, hp, hq⟩ := (mem_filter.mp hpq).2; dsimp only at hp hq ⊢
      subst hp hq
      have hfilt : univ.filter (fun π : Equiv.Perm (Fin n) ↦ (π ∘ i, π ∘ j) = (π₀ ∘ i, π₀ ∘ j)) =
          univ.filter (fun π : Equiv.Perm (Fin n) ↦
            ∀ x ∈ univ.image i ∪ univ.image j, π x = π₀ x) := by
        ext π; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, mem_union, mem_image]
        exact ⟨fun ⟨h1, h2⟩ x hx ↦ hx.elim (fun ⟨a, ha⟩ ↦ ha ▸ congrFun h1 a)
            (fun ⟨a, ha⟩ ↦ ha ▸ congrFun h2 a),
          fun hx ↦ ⟨funext fun a ↦ hx (i a) (Or.inl ⟨a, rfl⟩),
            funext fun a ↦ hx (j a) (Or.inr ⟨a, rfl⟩)⟩⟩
      have hcard_filt : (univ.filter (fun π : Equiv.Perm (Fin n) ↦
            ∀ x ∈ univ.image i ∪ univ.image j, π x = π₀ x)).card =
          (n - (2 * s - (univ.image i ∩ univ.image j).card)).factorial := by
        have h := Equiv.Perm.card_filter_eqOn_finset (univ.image i ∪ univ.image j) π₀
          π₀.injective.injOn
        rw [Fintype.card_fin, hU_card] at h; convert h
      rw [sum_const, nsmul_eq_mul, hfilt, hcard_filt]
    rw [hfib, sum_congr rfl hterm, ← mul_sum, ← mul_assoc, div_eq_mul_inv,
      mul_comm _ (n.factorial : ℝ)⁻¹]
  rw [sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ hpair i hi j hj, ← sum_product']
  let S :=
    (injTupleSet n s).filter (ExtendsPartial t) ×ˢ (injTupleSet n s).filter (ExtendsPartial t)
  rw [← sum_fiberwise_of_maps_to (s := S)
    (g := fun ij : (Fin s → Fin n) × (Fin s → Fin n) ↦ (univ.image ij.1 ∩ univ.image ij.2).card)
    (t := Icc (domCard t) s) (fun ij hij ↦ by
      rw [mem_product, mem_filter, mem_filter] at hij
      exact mem_Icc.mpr ⟨domCard_le_card_inter (mem_injTupleSet.mp hij.1.1) hij.1.2 hij.2.2,
        card_inter_le ij.1 ij.2⟩)]
  refine sum_congr rfl fun r _ ↦ ?_
  have hconst : ∀ ij ∈ S.filter (fun ij ↦ (univ.image ij.1 ∩ univ.image ij.2).card = r),
      (((n - (2 * s - (univ.image ij.1 ∩ univ.image ij.2).card)).factorial : ℝ) /
        (n.factorial : ℝ)) * ∑ pq ∈ equivPairs ij.1 ij.2, ξ ij.1 pq.1 * ξ ij.2 pq.2 =
      (((n - (2 * s - r)).factorial : ℝ) / (n.factorial : ℝ)) *
        ∑ pq ∈ equivPairs ij.1 ij.2, ξ ij.1 pq.1 * ξ ij.2 pq.2 := fun ij hij ↦ by
    rw [(mem_filter.mp hij).2]
  rw [sum_congr rfl hconst, ← mul_sum]; congr 1
  rw [sum_sigma' (s := S.filter (fun ij ↦ (univ.image ij.1 ∩ univ.image ij.2).card = r))
    (t := fun ij ↦ equivPairs ij.1 ij.2) (f := fun ij pq ↦ ξ ij.1 pq.1 * ξ ij.2 pq.2)]
  refine sum_bij (fun x _ ↦ (x.1.1, x.1.2, x.2.1, x.2.2)) (fun ⟨⟨i, j⟩, ⟨p, q⟩⟩ hx ↦ ?_)
    (fun ⟨⟨i₁, j₁⟩, ⟨p₁, q₁⟩⟩ _ ⟨⟨i₂, j₂⟩, ⟨p₂, q₂⟩⟩ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext (Prod.ext heq.1 heq.2.1) (heq_of_eq (Prod.ext heq.2.2.1 heq.2.2.2)))
    (fun ⟨i, j, p, q⟩ hx ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_sigma, mem_filter, mem_product, mem_filter, mem_filter] at hx
    obtain ⟨⟨⟨hi, hj⟩, hr⟩, hpq⟩ := hx; obtain ⟨π₀, hp, hq⟩ := (mem_filter.mp hpq).2
    exact mem_quadrupleSet_iff.mpr ⟨mem_injTupleSet.mp hi.1, mem_injTupleSet.mp hj.1,
      hp ▸ π₀.injective.comp (mem_injTupleSet.mp hi.1),
      hq ▸ π₀.injective.comp (mem_injTupleSet.mp hj.1), hi.2, hj.2, ⟨π₀, hp, hq⟩, hr⟩
  · rw [mem_quadrupleSet_iff] at hx; obtain ⟨hi, hj, _, _, hti, htj, hπ, hr⟩ := hx
    exact ⟨⟨(i, j), (p, q)⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_injTupleSet.mpr hi, hti⟩, mem_filter.mpr ⟨mem_injTupleSet.mpr hj, htj⟩⟩,
      hr⟩, mem_filter.mpr ⟨mem_univ _, hπ⟩⟩, rfl⟩

/-- Lemma `l7.2` (`(e7.7)`): for `1 ≤ s` and `4 * s^2 ≤ n`,
`E[Ξ_s^2] ≤ 2 e^{2s} ((2s)!)^2 β_s / n^s`. -/
theorem integral_permWStatTerm_sq_le (hs : 1 ≤ s) (hn : 4 * s ^ 2 ≤ n)
    {ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ) :
    ∫ x, permWStatTerm ξ (permPairPi₁ x) ^ 2 ∂(permPairMeasure n) ≤
      2 * Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2 *
        ((∑ i : Fin s → Fin n, ∑ p : Fin s → Fin n, ξ i p ^ 2) / (n : ℝ) ^ s) := by
  have hn1 : 1 ≤ n := by nlinarith
  have hsn : s ≤ n := by nlinarith
  let t : Fin s → Option (Fin n) := fun _ ↦ none
  have hdom0 : domCard t = 0 := by simp [domCard, t]
  have hmap : ∫ x, permWStatTerm ξ (permPairPi₁ x) ^ 2 ∂(permPairMeasure n) =
      ∫ π, permWStatTerm ξ π ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) := by
    rw [← map_permPairPi₁ hn1, integral_map measurable_permPairPi₁.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [hmap]
  have hexp : ∫ π, permWStatTerm ξ π ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∑ i ∈ (injTupleSet n s).filter (ExtendsPartial t),
        ∑ j ∈ (injTupleSet n s).filter (ExtendsPartial t),
          ∫ π, ξ i (π ∘ i) * ξ j (π ∘ j) ∂Equiv.Perm.uniformMeasure (Fin n) := by
    have hfilt : (injTupleSet n s).filter (ExtendsPartial t) = injTupleSet n s := by
      ext i; simp [extendsPartial_iff, t]
    rw [hfilt]; simp_rw [permWStatTerm_apply, sq, sum_mul, mul_sum]
    rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
    exact sum_congr rfl fun _ _ ↦
      integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)
  rw [hexp, integral_perm_mul_sum_extendsPartial ξ, hdom0]
  have hξ_upd := (isHoeffdingTensor_iff_sum_update (by omega : 0 < n)).mp hξ
  set β : ℝ := ∑ i : Fin s → Fin n, ∑ p : Fin s → Fin n, ξ i p ^ 2
  have hβ_nn : 0 ≤ β := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c0 : ℝ := Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2
  have hcomb : ∀ r ∈ Icc 0 s,
      2 * s * (s.descFactorial r * (2 * s - r - 1).factorial) ≤ (2 * s).factorial := by
    intro r hr; rw [mem_Icc] at hr
    rcases r with _ | r'
    · simp only [Nat.descFactorial_zero, Nat.sub_zero, one_mul]
      exact (Nat.mul_factorial_pred (by omega : 2 * s ≠ 0)).le
    · have h1 : 2 * s.descFactorial (r' + 1) ≤ (2 * s).descFactorial (r' + 1) := by
        have h2s : 2 * s.descFactorial (r' + 1) =
            2 * ((s - 1 + 1) * (s - 1).descFactorial r') := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, Nat.succ_descFactorial_succ]
        have h2s' : (2 * s).descFactorial (r' + 1) =
            (2 * s - 1 + 1) * (2 * s - 1).descFactorial r' := by
          conv_lhs => rw [show 2 * s = (2 * s - 1) + 1 by omega, Nat.succ_descFactorial_succ]
        rw [h2s, h2s', ← Nat.mul_assoc]
        exact Nat.mul_le_mul (by omega) (Nat.descFactorial_le r' (by omega))
      have h2 : s * (2 * s - (r' + 1) - 1).factorial ≤ (2 * s - (r' + 1)).factorial :=
        (Nat.mul_le_mul_right _ (by omega : s ≤ 2 * s - (r' + 1))).trans_eq
          (Nat.mul_factorial_pred (by omega))
      calc 2 * s * (s.descFactorial (r' + 1) * (2 * s - (r' + 1) - 1).factorial)
          = (2 * s.descFactorial (r' + 1)) * (s * (2 * s - (r' + 1) - 1).factorial) := by ring
        _ ≤ (2 * s).descFactorial (r' + 1) * (2 * s - (r' + 1)).factorial := Nat.mul_le_mul h1 h2
        _ = (2 * s).factorial := by
            rw [Nat.mul_comm]; exact Nat.factorial_mul_descFactorial (by omega)
  have hterm : ∀ r ∈ Icc 0 s,
      (((n - (2 * s - r)).factorial : ℝ) / (n.factorial : ℝ)) *
        ∑ x ∈ quadrupleSet t r, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2 ≤
      2 * c0 / (4 * (s : ℝ) ^ 2) * (β / (n : ℝ) ^ s) := by
    intro r hr; have hr' := (mem_Icc.mp hr).2
    have hfac := factorial_div_factorial_le hn1 (k := 2 * s - r)
      ((Nat.pow_le_pow_left (by omega : 2 * s - r ≤ 2 * s) 2).trans
        (by calc (2 * s) ^ 2 = 4 * s ^ 2 := by ring
          _ ≤ n := hn))
    have hquad := abs_sum_hoeffding_quad_none_sharp_le hs hsn r ξ
      (fun k i p₀ ↦ (hξ_upd k i p₀).1) (fun k i₀ p ↦ (hξ_upd k i₀ p).2)
    have hpow : (2 / (n : ℝ) ^ (2 * s - r)) * (n : ℝ) ^ (s - r) = 2 / (n : ℝ) ^ s := by
      rw [show 2 * s - r = s + (s - r) by omega, pow_add]; field_simp [hn0]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hcomb_real : ((s.descFactorial r * (2 * s - r - 1).factorial : ℝ) ^ 2) ≤
        ((2 * s).factorial : ℝ) ^ 2 / (4 * (s : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity), show ((s.descFactorial r *
          (2 * s - r - 1).factorial : ℝ) ^ 2) * (4 * (s : ℝ) ^ 2) =
          (2 * (s : ℝ) * (s.descFactorial r * (2 * s - r - 1).factorial : ℝ)) ^ 2 by ring]
      exact_mod_cast Nat.pow_le_pow_left (hcomb r hr) 2
    calc (((n - (2 * s - r)).factorial : ℝ) / (n.factorial : ℝ)) *
          ∑ x ∈ quadrupleSet t r, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2
        ≤ (((n - (2 * s - r)).factorial : ℝ) / (n.factorial : ℝ)) *
          |∑ x ∈ quadrupleSet t r, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ (2 / (n : ℝ) ^ (2 * s - r)) * (Real.exp (2 * s) *
            ((s.descFactorial r * (2 * s - r - 1).factorial : ℝ) ^ 2) * (n : ℝ) ^ (s - r) * β) :=
          mul_le_mul hfac hquad (abs_nonneg _) (by positivity)
      _ = Real.exp (2 * s) * ((s.descFactorial r * (2 * s - r - 1).factorial : ℝ) ^ 2) *
            (2 / (n : ℝ) ^ s * β) := by rw [← hpow]; ring
      _ ≤ Real.exp (2 * s) * (((2 * s).factorial : ℝ) ^ 2 / (4 * (s : ℝ) ^ 2)) *
            (2 / (n : ℝ) ^ s * β) := by gcongr
      _ = 2 * c0 / (4 * (s : ℝ) ^ 2) * (β / (n : ℝ) ^ s) := by simp only [c0]; ring
  calc ∑ r ∈ Icc 0 s, _
      ≤ ∑ _r ∈ Icc 0 s, 2 * c0 / (4 * (s : ℝ) ^ 2) * (β / (n : ℝ) ^ s) := sum_le_sum hterm
    _ = ((s : ℝ) + 1) / (4 * (s : ℝ) ^ 2) * (2 * c0 * (β / (n : ℝ) ^ s)) := by
        simp only [sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
    _ ≤ 1 * (2 * c0 * (β / (n : ℝ) ^ s)) := by
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have hfrac : ((s : ℝ) + 1) / (4 * (s : ℝ) ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have hc0 : 0 ≤ c0 := by positivity
        gcongr
    _ = 2 * Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2 * (β / (n : ℝ) ^ s) := by
        simp only [c0]; ring

/-- Lemma `l7.2` (`(e7.8)`): for `2 ≤ s` and `4 * s^2 ≤ n`,
`E[(Ξ_s - Ξ'_s)^2] ≤ 24 s^4 e^{2s} ((2s)!)^2 β_s / n^{s + 1}`. -/
theorem integral_permWStatTerm_sub_sq_le (hs : 2 ≤ s) (hn : 4 * s ^ 2 ≤ n)
    {ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ} (hξ : IsHoeffdingTensor ξ) :
    ∫ x, (permWStatTerm ξ (permPairPi₁ x) - permWStatTerm ξ (permPairPi₂ x)) ^ 2
      ∂(permPairMeasure n) ≤
      24 * (s : ℝ) ^ 4 * Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2 *
        ((∑ i : Fin s → Fin n, ∑ p : Fin s → Fin n, ξ i p ^ 2) / (n : ℝ) ^ (s + 1)) := by
  have hs1 : 1 ≤ s := by omega
  have hn1 : 1 ≤ n := by nlinarith
  have hsn : s ≤ n := by nlinarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F3 (l₁ l₂ : Fin n) : Finset (Fin s → Fin n) :=
    (injTupleSet n s).filter fun i ↦ ∃ a : Fin s, i a = l₁ ∨ i a = l₂
  let G (l₁ l₂ : Fin n) (π : Equiv.Perm (Fin n)) : ℝ := (∑ i ∈ F3 l₁ l₂, ξ i (π ∘ i)) ^ 2
  let Fξ : (Fin s → Fin n) → ℝ := fun i ↦ ∑ p : Fin s → Fin n, ξ i p ^ 2
  let W (t : Fin s → Option (Fin n)) : ℝ := ∑ i ∈ univ.filter (ExtendsPartial t), Fξ i
  let T (t : Fin s → Option (Fin n)) (π : Equiv.Perm (Fin n)) : ℝ :=
    (∑ i ∈ (injTupleSet n s).filter (ExtendsPartial t), ξ i (π ∘ i)) ^ 2
  let c0 : ℝ := Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2
  have hc0 : 0 ≤ c0 := by positivity
  have hdiff_sub : ∀ x : PermPairSpace n,
      (permWStatTerm ξ (permPairPi₁ x) - permWStatTerm ξ (permPairPi₂ x)) ^ 2 ≤
        if x.2.1 = x.2.2 then 0 else
          2 * G x.2.1 x.2.2 (permPairPi₁ x) + 2 * G x.2.1 x.2.2 (permPairPi₂ x) := by
    intro ⟨π, l₁, l₂⟩; simp only [permPairPi₁_apply, permPairPi₂_apply, G]
    by_cases h12 : l₁ = l₂
    · subst h12; simp
    · rw [ite_eq_right h12, permWStatTerm_apply, permWStatTerm_apply, ← sum_sub_distrib]
      have hzero : ∀ i ∈ injTupleSet n s, i ∉ F3 l₁ l₂ →
          ξ i (π ∘ i) - ξ i ((π * Equiv.swap l₁ l₂) ∘ i) = 0 := by
        intro i hi hni; simp only [F3, mem_filter, hi, true_and, not_exists, not_or] at hni
        have hcomp : (π * Equiv.swap l₁ l₂) ∘ i = π ∘ i := funext fun a ↦ by
          simp [Equiv.swap_apply_of_ne_of_ne (hni a).1 (hni a).2]
        rw [hcomp, sub_self]
      rw [← sum_subset (filter_subset _ _) hzero, sum_sub_distrib]
      nlinarith [sq_nonneg ((∑ i ∈ F3 l₁ l₂, ξ i (π ∘ i)) +
        (∑ i ∈ F3 l₁ l₂, ξ i ((π * Equiv.swap l₁ l₂) ∘ i)))]
  have hpair_eq : (∫ x : PermPairSpace n,
        (if x.2.1 = x.2.2 then (0 : ℝ) else G x.2.1 x.2.2 (permPairPi₂ x)) ∂(permPairMeasure n)) =
      ∫ x : PermPairSpace n,
        (if x.2.1 = x.2.2 then (0 : ℝ) else G x.2.1 x.2.2 (permPairPi₁ x))
        ∂(permPairMeasure n) := by
    let g : PermPairSpace n → ℝ := fun p ↦ if p.2.1 = p.2.2 then 0 else G p.2.1 p.2.2 p.1
    have hg_meas : Measurable g := measurable_of_countable _
    calc ∫ x, g (permPairPi₂ x, (permPairI₁ x, permPairI₂ x)) ∂(permPairMeasure n)
        = ∫ y, g y ∂((permPairMeasure n).map
            fun x ↦ (permPairPi₂ x, (permPairI₁ x, permPairI₂ x))) :=
          (integral_map (measurable_of_countable _).aemeasurable hg_meas.aestronglyMeasurable).symm
      _ = ∫ y, g y ∂((permPairMeasure n).map
            fun x ↦ (permPairPi₁ x, (permPairI₁ x, permPairI₂ x))) := by
          rw [map_permPairPi₁_indices_eq_permPairPi₂_indices]
      _ = ∫ x, g (permPairPi₁ x, (permPairI₁ x, permPairI₂ x)) ∂(permPairMeasure n) :=
          integral_map (measurable_of_countable _).aemeasurable hg_meas.aestronglyMeasurable
  have hstep1 : ∫ x, (permWStatTerm ξ (permPairPi₁ x) - permWStatTerm ξ (permPairPi₂ x)) ^ 2
        ∂(permPairMeasure n) ≤
      (4 / (n : ℝ) ^ 2) * ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁,
        ∫ π, G l₁ l₂ π ∂Equiv.Perm.uniformMeasure (Fin n) := by
    have hsplit_int : (∫ x : PermPairSpace n, (if x.2.1 = x.2.2 then (0 : ℝ) else
          2 * G x.2.1 x.2.2 (permPairPi₁ x) + 2 * G x.2.1 x.2.2 (permPairPi₂ x))
          ∂(permPairMeasure n)) = 4 * ∫ x : PermPairSpace n,
          (if x.2.1 = x.2.2 then (0 : ℝ) else G x.2.1 x.2.2 (permPairPi₁ x))
          ∂(permPairMeasure n) := by
      have hfn : (fun x : PermPairSpace n ↦ if x.2.1 = x.2.2 then (0 : ℝ) else
            2 * G x.2.1 x.2.2 (permPairPi₁ x) + 2 * G x.2.1 x.2.2 (permPairPi₂ x)) =
          (fun x ↦ 2 * (if x.2.1 = x.2.2 then (0 : ℝ) else G x.2.1 x.2.2 (permPairPi₁ x)) +
            2 * (if x.2.1 = x.2.2 then (0 : ℝ) else G x.2.1 x.2.2 (permPairPi₂ x))) := by
        ext x; split_ifs <;> ring
      rw [hfn, integral_add (integrable_permPairMeasure _) (integrable_permPairMeasure _),
        integral_const_mul, integral_const_mul, hpair_eq]; ring
    refine ((integral_mono (integrable_permPairMeasure _) (integrable_permPairMeasure _)
      hdiff_sub).trans_eq hsplit_int).trans_eq ?_
    rw [integral_permPairMeasure hn1]; dsimp only [permPairPi₁_apply]
    have hswap_sum : (∑ π : Equiv.Perm (Fin n), ∑ l₁ : Fin n, ∑ l₂ : Fin n,
          if l₁ = l₂ then (0 : ℝ) else G l₁ l₂ π) =
        ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, ∑ π : Equiv.Perm (Fin n), G l₁ l₂ π := by
      rw [sum_comm]; refine sum_congr rfl fun l₁ _ ↦ ?_
      rw [sum_comm, ← add_sum_erase univ _ (mem_univ l₁)]
      simp only [↓reduceIte, sum_const_zero, zero_add]
      exact sum_congr rfl fun l₂ hl₂ ↦ sum_congr rfl fun _ _ ↦
        ite_eq_right fun h ↦ absurd h.symm (mem_erase.mp hl₂).1
    rw [hswap_sum]
    have hnf0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hint_u : ∀ l₁ l₂ : Fin n, (∑ π : Equiv.Perm (Fin n), G l₁ l₂ π) =
        (n.factorial : ℝ) * ∫ π, G l₁ l₂ π ∂Equiv.Perm.uniformMeasure (Fin n) := fun l₁ l₂ ↦ by
      rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin]; field_simp [hnf0]
    simp_rw [hint_u, ← mul_sum]; field_simp [hn0, hnf0]
  have hξ_upd := (isHoeffdingTensor_iff_sum_update (by omega : 0 < n)).mp hξ
  set β : ℝ := ∑ i : Fin s → Fin n, Fξ i
  have hβ_nn : 0 ≤ β := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hstep2 : ∀ l₁ : Fin n, ∀ l₂ ∈ univ.erase l₁,
      ∫ π, G l₁ l₂ π ∂Equiv.Perm.uniformMeasure (Fin n) ≤
        2 * (s : ℝ) * ((s : ℝ) + 1) * c0 / (n : ℝ) ^ s *
          ∑ t ∈ pairPartInj s n l₁ l₂, ∑ _r ∈ Icc (domCard t) s, W t := by
    intro l₁ l₂ hl₂; have hl : l₁ ≠ l₂ := (mem_erase.mp hl₂).1.symm
    have hcs : ∀ π : Equiv.Perm (Fin n), G l₁ l₂ π ≤
        ((s : ℝ) * ((s : ℝ) + 1)) * ∑ t ∈ pairPartInj s n l₁ l₂, T t π := fun π ↦ by
      dsimp only [G, T]; rw [sum_pairPartInj_inclusion_exclusion hl (fun i ↦ ξ i (π ∘ i))]
      have hle := sq_sum_le_card_mul_sum_sq (s := pairPartInj s n l₁ l₂)
        (f := fun t ↦ (-1 : ℝ) ^ (domCard t + 1) *
          ∑ i ∈ (injTupleSet n s).filter (ExtendsPartial t), ξ i (π ∘ i))
      rw [card_pairPartInj hl, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hle
      refine hle.trans_eq ?_; congr 1
      exact sum_congr rfl fun _ _ ↦ by rw [mul_pow, ← pow_mul]; norm_num
    have hint_cs : ∫ π, G l₁ l₂ π ∂Equiv.Perm.uniformMeasure (Fin n) ≤
        ((s : ℝ) * ((s : ℝ) + 1)) * ∑ t ∈ pairPartInj s n l₁ l₂,
          ∫ π, T t π ∂Equiv.Perm.uniformMeasure (Fin n) :=
      (integral_mono (Equiv.Perm.integrable_uniformMeasure _)
        (Equiv.Perm.integrable_uniformMeasure _) hcs).trans_eq (by
          rw [integral_const_mul,
            integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)])
    refine hint_cs.trans ?_
    have hterm_t : ∀ t ∈ pairPartInj s n l₁ l₂,
        ∫ π, T t π ∂Equiv.Perm.uniformMeasure (Fin n) ≤
        2 * c0 / (n : ℝ) ^ s * ∑ _r ∈ Icc (domCard t) s, W t := by
      intro t _
      have hsq : ∫ π, T t π ∂Equiv.Perm.uniformMeasure (Fin n) =
          ∑ i ∈ (injTupleSet n s).filter (ExtendsPartial t),
            ∑ j ∈ (injTupleSet n s).filter (ExtendsPartial t),
              ∫ π, ξ i (π ∘ i) * ξ j (π ∘ j) ∂Equiv.Perm.uniformMeasure (Fin n) := by
        simp_rw [T, sq, sum_mul, mul_sum]
        rw [integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)]
        exact sum_congr rfl fun _ _ ↦
          integral_finsetSum _ (fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _)
      rw [hsq, integral_perm_mul_sum_extendsPartial ξ, mul_sum]
      refine sum_le_sum fun r hr ↦ ?_; have hr' := (mem_Icc.mp hr).2
      have hfac := factorial_div_factorial_le hn1 (k := 2 * s - r)
        ((Nat.pow_le_pow_left (by omega : 2 * s - r ≤ 2 * s) 2).trans
          (by calc (2 * s) ^ 2 = 4 * s ^ 2 := by ring
            _ ≤ n := hn))
      have hquad := abs_sum_hoeffding_quad_le hs1 hsn t r hr' ξ
        (fun k i p₀ ↦ (hξ_upd k i p₀).1) (fun k i₀ p ↦ (hξ_upd k i₀ p).2)
      have hpow : (2 / (n : ℝ) ^ (2 * s - r)) * (n : ℝ) ^ (s - r) = 2 / (n : ℝ) ^ s := by
        rw [show 2 * s - r = s + (s - r) by omega, pow_add]; field_simp [hn0]
      calc (((n - (2 * s - r)).factorial : ℝ) / (n.factorial : ℝ)) *
            ∑ x ∈ quadrupleSet t r, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2
          ≤ (((n - (2 * s - r)).factorial : ℝ) / (n.factorial : ℝ)) *
            |∑ x ∈ quadrupleSet t r, ξ x.1 x.2.2.1 * ξ x.2.1 x.2.2.2| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ (2 / (n : ℝ) ^ (2 * s - r)) * (c0 * (n : ℝ) ^ (s - r) *
              ∑ i ∈ univ.filter (fun i ↦ ∀ a v, t a = some v → i a = v), Fξ i) :=
            mul_le_mul hfac hquad (abs_nonneg _) (by positivity)
        _ = c0 * ((2 / (n : ℝ) ^ (2 * s - r)) * (n : ℝ) ^ (s - r)) * W t := by
            simp only [W, extendsPartial_iff]; ring
        _ = 2 * c0 / (n : ℝ) ^ s * W t := by rw [hpow]; ring
    exact (mul_le_mul_of_nonneg_left (sum_le_sum hterm_t) (by positivity)).trans_eq
      (by rw [← mul_sum]; ring)
  have hpoly : 8 * (s : ℝ) * ((s : ℝ) + 1) *
        (2 * ((n : ℝ) - 1) * (s : ℝ) ^ 2 + (s : ℝ) * ((s : ℝ) - 1) ^ 2) ≤
      24 * (s : ℝ) ^ 4 * (n : ℝ) := by
    rcases eq_or_lt_of_le hs with rfl | hs3
    · norm_num; linarith
    · have hs3_r : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
      have hn_r : 4 * (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : ((s : ℝ) + 1) * ((s : ℝ) - 1) ^ 2 ≤ (s : ℝ) ^ 3 := by nlinarith
      have h2a : 4 * (s : ℝ) ^ 3 ≤ (s : ℝ) * ((s : ℝ) - 2) * (4 * (s : ℝ) ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg (s : ℝ))
          (show (0 : ℝ) ≤ (s : ℝ) * ((s : ℝ) - 3) by nlinarith)]
      have h2b : (s : ℝ) * ((s : ℝ) - 2) * (4 * (s : ℝ) ^ 2) ≤
          (s : ℝ) * ((s : ℝ) - 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_r (by nlinarith)
      have h3 : 0 ≤ (s : ℝ) * ((s : ℝ) - 2) * (n : ℝ) + 2 * (s : ℝ) * ((s : ℝ) + 1) -
          ((s : ℝ) + 1) * ((s : ℝ) - 1) ^ 2 := by
        linarith [h1, h2a, h2b, show (0 : ℝ) ≤ (s : ℝ) ^ 3 by positivity,
          show (0 : ℝ) ≤ 2 * (s : ℝ) * ((s : ℝ) + 1) by positivity]
      have hdiff : 24 * (s : ℝ) ^ 4 * (n : ℝ) - 8 * (s : ℝ) * ((s : ℝ) + 1) *
          (2 * ((n : ℝ) - 1) * (s : ℝ) ^ 2 + (s : ℝ) * ((s : ℝ) - 1) ^ 2) =
          8 * (s : ℝ) ^ 2 * ((s : ℝ) * ((s : ℝ) - 2) * (n : ℝ) + 2 * (s : ℝ) * ((s : ℝ) + 1) -
            ((s : ℝ) + 1) * ((s : ℝ) - 1) ^ 2) := by ring
      linarith [hdiff, mul_nonneg (show (0 : ℝ) ≤ 8 * (s : ℝ) ^ 2 by positivity) h3]
  calc ∫ x, (permWStatTerm ξ (permPairPi₁ x) - permWStatTerm ξ (permPairPi₂ x)) ^ 2
        ∂(permPairMeasure n)
      ≤ (4 / (n : ℝ) ^ 2) * ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁,
          ∫ π, G l₁ l₂ π ∂Equiv.Perm.uniformMeasure (Fin n) := hstep1
    _ ≤ (4 / (n : ℝ) ^ 2) * ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁,
          (2 * (s : ℝ) * ((s : ℝ) + 1) * c0 / (n : ℝ) ^ s *
            ∑ t ∈ pairPartInj s n l₁ l₂, ∑ _r ∈ Icc (domCard t) s, W t) := by
        gcongr with l₁ _ l₂ hl₂; exact hstep2 l₁ l₂ hl₂
    _ = c0 / (n : ℝ) ^ (s + 2) * (8 * (s : ℝ) * ((s : ℝ) + 1) *
          ∑ l₁ : Fin n, ∑ l₂ ∈ univ.erase l₁, ∑ t ∈ pairPartInj s n l₁ l₂,
            ∑ _r ∈ Icc (domCard t) s, W t) := by
        simp_rw [← mul_sum]; rw [pow_add]; ring
    _ ≤ c0 / (n : ℝ) ^ (s + 2) * (8 * (s : ℝ) * ((s : ℝ) + 1) *
          ((2 * ((n : ℝ) - 1) * (s : ℝ) ^ 2 + (s : ℝ) * ((s : ℝ) - 1) ^ 2) * β)) := by
        gcongr; exact doubleCount_pairPartInj_le hs hn1 ξ
    _ ≤ c0 / (n : ℝ) ^ (s + 2) * (24 * (s : ℝ) ^ 4 * (n : ℝ) * β) := by
        have hmul : 8 * (s : ℝ) * ((s : ℝ) + 1) *
              ((2 * ((n : ℝ) - 1) * (s : ℝ) ^ 2 + (s : ℝ) * ((s : ℝ) - 1) ^ 2) * β) ≤
            (24 * (s : ℝ) ^ 4 * (n : ℝ)) * β := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hpoly hβ_nn
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 24 * (s : ℝ) ^ 4 * Real.exp (2 * s) * ((2 * s).factorial : ℝ) ^ 2 *
          (β / (n : ℝ) ^ (s + 1)) := by
        simp only [c0]; rw [pow_succ]; field_simp [hn0]; ring

end Lemma72

/-! ## Active `[Nontrivial]` Witness -/

section Witnesses

/-- Active `[Nontrivial]` witness on `Fin 2` verifying exchangeability of `permPairMeasure 2`
and the order-one variance, regression, difference-square, and cubic bounds (`l7.1`). -/
theorem permPair_nontrivial_witness :
    ∃ (_ : MeasurableSpace (Equiv.Perm (Fin 2)))
      (_ : MeasurableSingletonClass (Equiv.Perm (Fin 2)))
      (ξ₁ : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℝ),
      IsHoeffdingTensor ξ₁ ∧
      (∑ i : Fin 1 → Fin 2, ∑ p : Fin 1 → Fin 2, ξ₁ i p ^ 2 = (2 : ℝ) - 1) ∧
      IsExchangeablePair (permPairMeasure 2) permPairPi₁ permPairPi₂ ∧
      IsExchangeablePair (permPairMeasure 2)
        (fun x ↦ permWStatTerm ξ₁ (permPairPi₁ x)) (fun x ↦ permWStatTerm ξ₁ (permPairPi₂ x)) ∧
      permWStatTerm ξ₁ (1 : Equiv.Perm (Fin 2)) ≠ 0 ∧
      (∫ x, permWStatTerm ξ₁ (permPairPi₁ x) ^ 2 ∂(permPairMeasure 2) = 1) ∧
      ((permPairMeasure 2)[fun x ↦ permWStatTerm ξ₁ (permPairPi₁ x) -
          permWStatTerm ξ₁ (permPairPi₂ x) | MeasurableSpace.comap permPairPi₁ inferInstance]
        =ᵐ[permPairMeasure 2] fun x ↦ (2 / (2 : ℝ)) * permWStatTerm ξ₁ (permPairPi₁ x)) ∧
      (∫ x, (permWStatTerm ξ₁ (permPairPi₁ x) - permWStatTerm ξ₁ (permPairPi₂ x)) ^ 2
        ∂(permPairMeasure 2) = 4 / (2 : ℝ)) ∧
      (∫ x, |permWStatTerm ξ₁ (permPairPi₁ x) - permWStatTerm ξ₁ (permPairPi₂ x)| ^ 3
        ∂(permPairMeasure 2) ≤
        64 * (∑ i : Fin 1 → Fin 2, ∑ p : Fin 1 → Fin 2, |ξ₁ i p| ^ 3) / (2 : ℝ) ^ 2) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin 2)) := ⟨fun _ ↦ trivial⟩
  let ξ₁ : (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℝ :=
    fun i p ↦ (if i 0 = 0 then (1 / 2 : ℝ) else -1 / 2) * (if p 0 = 0 then 1 else -1)
  have hξ : IsHoeffdingTensor ξ₁ := by
    rw [isHoeffdingTensor_iff_sum_update (by omega : 0 < 2)]
    intro r i₀ p₀; fin_cases r
    exact ⟨by simp [ξ₁, Fin.sum_univ_two]; split_ifs <;> norm_num,
      by simp [ξ₁, Fin.sum_univ_two]⟩
  have hβ : ∑ i : Fin 1 → Fin 2, ∑ p : Fin 1 → Fin 2, ξ₁ i p ^ 2 = (2 : ℝ) - 1 := by
    have hsum : ∀ f : (Fin 1 → Fin 2) → ℝ, ∑ i : Fin 1 → Fin 2, f i =
        f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
      intro f; rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm f, Fin.sum_univ_two]
      rfl
    simp_rw [hsum]; norm_num [ξ₁]
  have hne0 : permWStatTerm ξ₁ (1 : Equiv.Perm (Fin 2)) ≠ 0 := by
    rw [permWStatTerm_one_eq_sum]; simp [Fin.sum_univ_two, ξ₁]; norm_num
  exact ⟨⊤, inferInstance, ξ₁, hξ, hβ, isExchangeablePair_permPair,
    isExchangeablePair_permWStatTerm ξ₁, hne0,
    integral_permWStatTerm_one_sq (le_refl 2) hξ hβ,
    condExp_permWStatTerm_one_sub (by omega : 1 ≤ 2) hξ,
    integral_permWStatTerm_one_sub_sq (le_refl 2) hξ hβ,
    integral_permWStatTerm_one_sub_abs_cube_le (by omega : 1 ≤ 2) ξ₁⟩

end Witnesses

end Papers.arxiv_2205_00708
