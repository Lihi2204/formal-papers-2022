module

public import Papers.arxiv_2203_08714.SmallX

import Papers.arxiv_2203_08714.Cert11To12
import Papers.arxiv_2203_08714.Cert13
import Papers.arxiv_2203_08714.Cert14
import Papers.arxiv_2203_08714.Cert15
import Papers.arxiv_2203_08714.Cert16
import Papers.arxiv_2203_08714.Cert17B
import Papers.arxiv_2203_08714.Cert18B
import Papers.arxiv_2203_08714.Cert19D
import Papers.arxiv_2203_08714.Cert1To10
import Papers.arxiv_2203_08714.Cert20D
import Papers.arxiv_2203_08714.TreeAdjCert

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Dołęga, Jonathan Novak, "Procesi's
   Conjecture on the Formanek-Weingarten Function is False", arXiv:2203.08714,
   https://arxiv.org/abs/2203.08714, DOI: https://doi.org/10.5802/crmath.391. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Refutation of Procesi's Conjecture, Failure Sets `G_d`, and Open Question

This module formalizes Section 1, the `d = 6` dictionary monotonicity
example of Section 2, and all results of Section 3 of Maciej Dołęga and Jonathan Novak, *Procesi's
Conjecture on the Formanek-Weingarten Function is False* (`main.tex`,
`arXiv:2203.08714`):

1. **Interval properties and Procesi's conjecture**: continuity and
   positive rational values of $M_\alpha(x)$ on $(0, 1/(d - 1))$, `ProcesiMonotoneAt`, and
   `ProcesiConjecture`.
2. **Monotonicity for `d ≤ 12` and `d = 6`**: `procesiMonotoneAt_of_le_twelve`, Procesi's `d ≤ 8`
   range, and strict decrease down `partitionsSix`.
3. **Refutation at `d = 13`, uniqueness, and `G_d` for `13 ≤ d ≤ 20`**: `not_procesiConjecture`,
   `isLeast_thirteen_not_procesiMonotoneAt`, `failureSet`, exact sets `G_13`, `G_14`, `G_15`,
   `G_16`, global uniqueness at `d = 13`, exact counts `|G_d|` for `0 ≤ d ≤ 20`, and strict growth
   on `12 ≤ d ≤ 20`.
4. **Long monotone interval at `d = 20` and open Question**: exact
   intersection `((1, 2^2, 4, 11), (2, 5, 13)] ∩ G_20 = {(2, 5, 13)}`, `> 10x` expected interval
   length, `not_exists_procesiGT_one`, and `ProcesiBisQuestion`.

## Main declarations

- `Papers.arxiv_2203_08714.ProcesiMonotoneAt`, `Papers.arxiv_2203_08714.ProcesiConjecture`,
  `Papers.arxiv_2203_08714.failureSet`.
- `Papers.arxiv_2203_08714.procesiMonotoneAt_of_le_twelve`,
  `Papers.arxiv_2203_08714.pairwise_gt_series_partitionsSix`,
  `Papers.arxiv_2203_08714.not_procesiConjecture`,
  `Papers.arxiv_2203_08714.isLeast_thirteen_not_procesiMonotoneAt`.
- `Papers.arxiv_2203_08714.failureSet_thirteen`,
  `Papers.arxiv_2203_08714.unique_pair_not_procesiGT_thirteen`,
  `Papers.arxiv_2203_08714.failureSet_fourteen`, `Papers.arxiv_2203_08714.failureSet_fifteen`,
  `Papers.arxiv_2203_08714.failureSet_sixteen`.
- `Papers.arxiv_2203_08714.not_procesiMonotoneAt_of_thirteen_le_twenty`,
  `Papers.arxiv_2203_08714.strictMonoOn_card_failureSet_Icc_12_20`.
- `Papers.arxiv_2203_08714.part20_interval_inter_failureSet`,
  `Papers.arxiv_2203_08714.part20_interval_proportion_gt_ten_mul_expected`,
  `Papers.arxiv_2203_08714.ProcesiBisQuestion`.

## Source correspondence

`main.tex` (`arXiv:2203.08714`):
- Section 1 (lines 181--200): `continuousOn_and_pos_rat_monotoneWalkSeries_Ioo`,
  `ProcesiMonotoneAt`, `ProcesiConjecture`.
- Section 2 (`d = 6` table, lines 210--230): `procesiMonotoneAt_six`,
  `pairwise_gt_series_partitionsSix`.
- Section 3 (`d ≤ 20`, `d = 13`, `G_{14}`--`G_{16}`, `d = 20`, and ,
  lines 305--355): `procesiMonotoneAt_of_le_twelve`, `not_procesiConjecture`,
  `isLeast_thirteen_not_procesiMonotoneAt`, `failureSet`,
  `failureSet_thirteen`--`failureSet_sixteen`, `unique_pair_not_procesiGT_thirteen`,
  `not_procesiMonotoneAt_of_thirteen_le_twenty`, `strictMonoOn_card_failureSet_Icc_12_20`,
  `part20_interval_inter_failureSet`, `part20_interval_proportion_gt_ten_mul_expected`,
  `exists_monotone_interval_twenty_gt_ten_mul_expected`, `not_exists_procesiGT_one`,
  `ProcesiBisQuestion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08714

/-! ### 1. Interval regularity and Procesi's conjecture -/

/-- On `(0, 1 / (d - 1))` (`2 ≤ d`), `α.monotoneWalkSeries` is continuous and takes strictly
positive rational values. -/
theorem continuousOn_and_pos_rat_monotoneWalkSeries_Ioo {d : ℕ} (hd : 2 ≤ d)
    (α : d.Partition) :
    ContinuousOn α.monotoneWalkSeries (Set.Ioo (0 : ℝ) (1 / ((d : ℝ) - 1))) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) (1 / ((d : ℝ) - 1)), 0 < α.monotoneWalkSeries x ∧
        ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / ((d : ℝ) - 1)) →
          ∃ r : ℚ, 0 < r ∧ α.monotoneWalkSeries (q : ℝ) = (r : ℝ) :=
  ⟨α.continuousOn_monotoneWalkSeries_Ioo hd, fun _ hx ↦
    ⟨α.monotoneWalkSeries_pos_of_mem_Ioo hd hx,
      fun _ hq ↦ exists_pos_rat_monotoneWalkSeries_eq_of_mem_Ioo hd α hq⟩⟩

/-- Procesi monotonicity at rank `d`: whenever `ProcesiGT α β`,
`β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ))`. -/
def ProcesiMonotoneAt (d : ℕ) : Prop :=
  ∀ α β : d.Partition, ProcesiGT α β →
    β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ))

/-- Defining equivalence for `ProcesiMonotoneAt`. -/
@[simp] theorem procesiMonotoneAt_def (d : ℕ) :
    ProcesiMonotoneAt d ↔ ∀ α β : d.Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ)) := by rfl

/-- **Procesi's conjecture:** for every positive degree `d ≥ 1`,
`M_α(1/d)` strictly decreases in Procesi's lexicographic order. -/
def ProcesiConjecture : Prop := ∀ d : ℕ, 1 ≤ d → ProcesiMonotoneAt d

/-- Defining equivalence for `ProcesiConjecture`. -/
@[simp] theorem procesiConjecture_def :
    ProcesiConjecture ↔ ∀ d : ℕ, 1 ≤ d → ProcesiMonotoneAt d := by rfl

/-- Procesi monotonicity holds vacuously at `d = 0`. -/
theorem procesiMonotoneAt_zero : ProcesiMonotoneAt 0 :=
  fun α β h ↦ absurd (Subsingleton.elim α β ▸ (procesiGT_def α β).mp h) (dictLT_irrefl _)

/-! ### 2. Monotonicity up to `d ≤ 12` and the `d = 6` dictionary list -/

/-- Procesi monotonicity holds for every degree `d ≤ 12` (certified via the join--cut equations). -/
theorem procesiMonotoneAt_of_le_twelve : ∀ {d : ℕ}, d ≤ 12 → ProcesiMonotoneAt d
  | 0, _ => procesiMonotoneAt_zero
  | 1, _ => fun α β h ↦ absurd (Subsingleton.elim α β ▸ (procesiGT_def α β).mp h) (dictLT_irrefl _)
  | 2, _ => procesiMonotoneAt_2
  | 3, _ => procesiMonotoneAt_3
  | 4, _ => procesiMonotoneAt_4
  | 5, _ => procesiMonotoneAt_5
  | 6, _ => procesiMonotoneAt_6
  | 7, _ => procesiMonotoneAt_7
  | 8, _ => procesiMonotoneAt_8
  | 9, _ => procesiMonotoneAt_9
  | 10, _ => procesiMonotoneAt_10
  | 11, _ => procesiMonotoneAt_11
  | 12, _ => procesiMonotoneAt_12

/-- Procesi monotonicity holds for all `d ≤ 8` tabulated by Procesi. -/
theorem procesiMonotoneAt_of_le_eight {d : ℕ} (hd : d ≤ 8) : ProcesiMonotoneAt d :=
  procesiMonotoneAt_of_le_twelve (by omega)

/-- Procesi monotonicity holds at `d = 6`. -/
theorem procesiMonotoneAt_six : ProcesiMonotoneAt 6 :=
  procesiMonotoneAt_of_le_twelve (by decide)

/-- The numbers `M_α(1/6)` strictly decrease as `α` moves down the `11`-element dictionary list
`partitionsSix` of Section 2. -/
theorem pairwise_gt_series_partitionsSix :
    (partitionsSix.map fun α ↦ α.monotoneWalkSeries (1 / (6 : ℝ))).Pairwise (· > ·) :=
  (List.pairwise_map (R := (· > ·))).mpr
    (pairwise_dictLT_partitionsSix.imp fun h ↦
      procesiMonotoneAt_six _ _ ((procesiGT_def _ _).mpr h))

/-! ### 3. Consecutive failure set `G_d`, `d = 13` refutation, and `13 ≤ d ≤ 20` -/

/-- Consecutive failure set $G_d := \{ \alpha \vdash d : M_\alpha(1/d) < M_{\alpha^+}(1/d) \}$ at
rank `d`. -/
noncomputable def failureSet (d : ℕ) : Finset d.Partition := by
  classical
  exact Finset.univ.filter fun α ↦ ∃ β : d.Partition,
    IsDictSucc α β ∧ α.monotoneWalkSeries (1 / (d : ℝ)) < β.monotoneWalkSeries (1 / (d : ℝ))

/-- Membership characterization for `failureSet d`. -/
theorem mem_failureSet_iff {d : ℕ} {α : d.Partition} :
    α ∈ failureSet d ↔ ∃ β : d.Partition, IsDictSucc α β ∧
      α.monotoneWalkSeries (1 / (d : ℝ)) < β.monotoneWalkSeries (1 / (d : ℝ)) := by
  classical
  simp [failureSet]

/-- Equivalent `dictSucc?` membership characterization for `failureSet d`. -/
theorem mem_failureSet_iff_dictSucc? {d : ℕ} {α : d.Partition} :
    α ∈ failureSet d ↔ ∃ β : d.Partition, dictSucc? α = some β ∧
      α.monotoneWalkSeries (1 / (d : ℝ)) < β.monotoneWalkSeries (1 / (d : ℝ)) := by
  simp only [mem_failureSet_iff, isDictSucc_iff_dictSucc?]

/-- When `ProcesiMonotoneAt d` holds, the consecutive failure set `failureSet d` is empty. -/
theorem failureSet_eq_empty_of_procesiMonotoneAt {d : ℕ} (h : ProcesiMonotoneAt d) :
    failureSet d = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro α hα
  obtain ⟨β, hsucc, hlt⟩ := mem_failureSet_iff.mp hα
  exact lt_asymm hlt (h α β ((procesiGT_def α β).mpr hsucc.dictLT))

/-- `failureSet d = ∅` for all `d ≤ 12`. -/
theorem failureSet_eq_empty_of_le_twelve {d : ℕ} (hd : d ≤ 12) : failureSet d = ∅ :=
  failureSet_eq_empty_of_procesiMonotoneAt (procesiMonotoneAt_of_le_twelve hd)

/-- `(failureSet d).card = 0` for all `d ≤ 12`. -/
theorem card_failureSet_eq_zero_of_le_twelve {d : ℕ} (hd : d ≤ 12) : (failureSet d).card = 0 := by
  rw [failureSet_eq_empty_of_le_twelve hd, Finset.card_empty]

private lemma card_failureSet_eq_of_adjCount {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    {c : ℕ} (hc : (ascPartsTree d).adjCount
      (fun a b ↦ decide (t.getInt a < t.getInt b)) = c) :
    (failureSet d).card = c := by
  classical
  have hfilter : failureSet d = Finset.univ.filter (fun α : d.Partition ↦
      ∃ β : d.Partition, dictSucc? α = some β ∧
        α.monotoneWalkSeries (1 / (d : ℝ)) < β.monotoneWalkSeries (1 / (d : ℝ))) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_failureSet_iff_dictSucc?
  rw [hfilter, card_filter_eq_treeAdjCount hD t ht _ (fun _ ↦ Iff.rfl), hc]

private lemma failureSet_eq_of_adjKeys_eq {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    {ks : List (List ℕ)} (hks : (ascPartsTree d).adjKeys
      (fun a b ↦ decide (t.getInt a < t.getInt b)) = ks)
    (ps : List d.Partition) (hps : ps.map ascParts = ks) :
    failureSet d = ps.toFinset := by
  ext α
  rw [List.mem_toFinset, mem_failureSet_iff_dictSucc?, ← mem_treeAdjKeys_iff hD t ht α, hks, ← hps,
    List.mem_map_of_injective ascParts_injective]

private lemma not_procesiMonotoneAt_of_card_failureSet_pos {d : ℕ}
    (hpos : 0 < (failureSet d).card) : ¬ ProcesiMonotoneAt d := fun hm ↦ by
  rw [failureSet_eq_empty_of_procesiMonotoneAt hm, Finset.card_empty] at hpos
  omega

/-- Exact failure set at `d = 13`: `G_13 = {(1^6, 7)}`. -/
theorem failureSet_thirteen : failureSet 13 = {part13One6Seven} := by
  simpa using failureSet_eq_of_adjKeys_eq certDenom_13_pos certTrie_13 certTrie_13_sound
    adjKeys_13_eq [part13One6Seven] (by simp)

/-- Exact failure count at `d = 13`: `|G_13| = 1`. -/
theorem card_failureSet_thirteen : (failureSet 13).card = 1 :=
  card_failureSet_eq_of_adjCount certDenom_13_pos certTrie_13 certTrie_13_sound adjCount_13_eq

/-- There exists a unique consecutive violating partition in `13.Partition`. -/
theorem existsUnique_failureSet_thirteen : ∃! α : (13 : ℕ).Partition, α ∈ failureSet 13 :=
  ⟨part13One6Seven, by simp [failureSet_thirteen], fun _ h ↦ by
    simpa [failureSet_thirteen] using h⟩

/-- Global uniqueness at `d = 13`: `(part13One6Seven, part13One5Two4)` is the unique pair `(α, β)`
with `ProcesiGT α β` failing `M_β(1/13) < M_α(1/13)`. -/
theorem unique_pair_not_procesiGT_thirteen {α β : (13 : ℕ).Partition} (hgt : ProcesiGT α β)
    (hle : α.monotoneWalkSeries (1 / (13 : ℝ)) ≤ β.monotoneWalkSeries (1 / (13 : ℝ))) :
    α = part13One6Seven ∧ β = part13One5Two4 := by
  by_contra hne
  exact not_lt_of_ge hle (unique_pair_violation_13 hgt hne)

/-- Exact Section 3 rational evaluation and strict reversal for `(1^6, 7)` and `(1^5, 2^4)` at
`d = 13`. -/
theorem thirteen_exact_counterexample :
    ProcesiGT part13One6Seven part13One5Two4 ∧
      IsDictSucc part13One6Seven part13One5Two4 ∧
      part13One6Seven.monotoneWalkSeries (1 / (13 : ℝ)) =
        ((13 : ℝ) ^ 13 / ((Nat.factorial 13 : ℝ) ^ 2)) *
          ((30132115571 : ℝ) / (1149266300 : ℝ)) ∧
      part13One5Two4.monotoneWalkSeries (1 / (13 : ℝ)) =
        ((13 : ℝ) ^ 13 / ((Nat.factorial 13 : ℝ) ^ 2)) *
          ((426729597219 : ℝ) / (16089728200 : ℝ)) ∧
      part13One6Seven.monotoneWalkSeries (1 / (13 : ℝ)) <
        part13One5Two4.monotoneWalkSeries (1 / (13 : ℝ)) :=
  ⟨(procesiGT_def _ _).mpr dictLT_part13One6Seven_part13One5Two4,
    isDictSucc_part13One6Seven_part13One5Two4,
    monotoneWalkSeries_part13One6Seven_eq,
    monotoneWalkSeries_part13One5Two4_eq,
    monotoneWalkSeries_part13One6Seven_lt_part13One5Two4⟩

/-- Procesi monotonicity fails at `d = 13`. -/
theorem not_procesiMonotoneAt_thirteen : ¬ ProcesiMonotoneAt 13 :=
  fun h ↦ lt_asymm monotoneWalkSeries_part13One6Seven_lt_part13One5Two4
    (h part13One6Seven part13One5Two4
      ((procesiGT_def _ _).mpr dictLT_part13One6Seven_part13One5Two4))

/-- **Minimality of `d = 13`:** `13` is the least degree `d` at which `ProcesiMonotoneAt d` fails.
-/
theorem isLeast_thirteen_not_procesiMonotoneAt :
    IsLeast {d : ℕ | ¬ ProcesiMonotoneAt d} 13 :=
  ⟨not_procesiMonotoneAt_thirteen, fun d hd ↦ by
    by_contra hlt
    exact hd (procesiMonotoneAt_of_le_twelve (by omega))⟩

/-- **Disproof of Procesi's conjecture:** `ProcesiConjecture` is false. -/
theorem not_procesiConjecture : ¬ ProcesiConjecture :=
  fun h ↦ not_procesiMonotoneAt_thirteen (h 13 (by decide))

/-- Exact failure set `G_{14} = {(1^7, 7), (1^5, 2, 7), (1^5, 9)}` at `d = 14`. -/
theorem failureSet_fourteen :
    failureSet 14 =
      [ ofAscParts 14 [1, 1, 1, 1, 1, 1, 1, 7] (by decide) (by decide) (by decide),
        ofAscParts 14 [1, 1, 1, 1, 1, 2, 7] (by decide) (by decide) (by decide),
        ofAscParts 14 [1, 1, 1, 1, 1, 9] (by decide) (by decide) (by decide) ].toFinset :=
  failureSet_eq_of_adjKeys_eq certDenom_14_pos certTrie_14 certTrie_14_sound adjKeys_14_eq _
    (by simp)

/-- Exact failure set `G_{15} = {(1^8, 7), (1^6, 2, 7), (1^6, 9), (1^4, 11), (1^3, 2, 10),
(1^3, 3, 9)}` at `d = 15`. -/
theorem failureSet_fifteen :
    failureSet 15 =
      [ ofAscParts 15 [1, 1, 1, 1, 1, 1, 1, 1, 7] (by decide) (by decide) (by decide),
        ofAscParts 15 [1, 1, 1, 1, 1, 1, 2, 7] (by decide) (by decide) (by decide),
        ofAscParts 15 [1, 1, 1, 1, 1, 1, 9] (by decide) (by decide) (by decide),
        ofAscParts 15 [1, 1, 1, 1, 11] (by decide) (by decide) (by decide),
        ofAscParts 15 [1, 1, 1, 2, 10] (by decide) (by decide) (by decide),
        ofAscParts 15 [1, 1, 1, 3, 9] (by decide) (by decide) (by decide) ].toFinset :=
  failureSet_eq_of_adjKeys_eq certDenom_15_pos certTrie_15 certTrie_15_sound adjKeys_15_eq _
    (by simp)

/-- Exact failure set `G_{16}` (`11` partitions) at `d = 16`. -/
theorem failureSet_sixteen :
    failureSet 16 =
      [ ofAscParts 16 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5]
          (by decide) (by decide) (by decide),
        ofAscParts 16 [1, 1, 1, 1, 1, 1, 1, 1, 1, 7] (by decide) (by decide) (by decide),
        ofAscParts 16 [1, 1, 1, 1, 1, 1, 1, 2, 7] (by decide) (by decide) (by decide),
        ofAscParts 16 [1, 1, 1, 1, 1, 1, 1, 9] (by decide) (by decide) (by decide),
        ofAscParts 16 [1, 1, 1, 1, 1, 1, 10] (by decide) (by decide) (by decide),
        ofAscParts 16 [1, 1, 1, 1, 1, 2, 2, 7] (by decide) (by decide) (by decide),
        ofAscParts 16 [1, 1, 1, 1, 1, 11] (by decide) (by decide) (by decide),
        ofAscParts 16 [1, 1, 1, 1, 2, 10] (by decide) (by decide) (by decide),
        ofAscParts 16 [1, 1, 1, 1, 3, 9] (by decide) (by decide) (by decide),
        ofAscParts 16 [1, 1, 1, 13] (by decide) (by decide) (by decide),
        ofAscParts 16 [1, 4, 11] (by decide) (by decide) (by decide) ].toFinset :=
  failureSet_eq_of_adjKeys_eq certDenom_16_pos certTrie_16 certTrie_16_sound adjKeys_16_eq _
    (by simp)

/-- Exact failure count `|G_{14}| = 3`. -/
theorem card_failureSet_fourteen : (failureSet 14).card = 3 :=
  card_failureSet_eq_of_adjCount certDenom_14_pos certTrie_14 certTrie_14_sound adjCount_14_eq
/-- Exact failure count `|G_{15}| = 6`. -/
theorem card_failureSet_fifteen : (failureSet 15).card = 6 :=
  card_failureSet_eq_of_adjCount certDenom_15_pos certTrie_15 certTrie_15_sound adjCount_15_eq
/-- Exact failure count `|G_{16}| = 11`. -/
theorem card_failureSet_sixteen : (failureSet 16).card = 11 :=
  card_failureSet_eq_of_adjCount certDenom_16_pos certTrie_16 certTrie_16_sound adjCount_16_eq
/-- Exact failure count `|G_{17}| = 18`. -/
theorem card_failureSet_seventeen : (failureSet 17).card = 18 :=
  card_failureSet_eq_of_adjCount certDenom_17_pos certTrie_17 certTrie_17_sound adjCount_17_eq
/-- Exact failure count `|G_{18}| = 23`. -/
theorem card_failureSet_eighteen : (failureSet 18).card = 23 :=
  card_failureSet_eq_of_adjCount certDenom_18_pos certTrie_18 certTrie_18_sound adjCount_18_eq
/-- Exact failure count `|G_{19}| = 34`. -/
theorem card_failureSet_nineteen : (failureSet 19).card = 34 :=
  card_failureSet_eq_of_adjCount certDenom_19_pos certTrie_19 certTrie_19_sound adjCount_19_eq
/-- Exact failure count `|G_{20}| = 45`. -/
theorem card_failureSet_twenty : (failureSet 20).card = 45 :=
  card_failureSet_eq_of_adjCount certDenom_20_pos certTrie_20 certTrie_20_sound adjCount_20_eq

/-- Procesi's conjecture fails for every degree `13 ≤ d ≤ 20`. -/
theorem not_procesiMonotoneAt_of_thirteen_le_twenty {d : ℕ} (hd1 : 13 ≤ d) (hd2 : d ≤ 20) :
    ¬ ProcesiMonotoneAt d := by
  have h : d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_procesiMonotoneAt_thirteen
  · exact not_procesiMonotoneAt_of_card_failureSet_pos (by rw [card_failureSet_fourteen]; decide)
  · exact not_procesiMonotoneAt_of_card_failureSet_pos (by rw [card_failureSet_fifteen]; decide)
  · exact not_procesiMonotoneAt_of_card_failureSet_pos (by rw [card_failureSet_sixteen]; decide)
  · exact not_procesiMonotoneAt_of_card_failureSet_pos (by rw [card_failureSet_seventeen]; decide)
  · exact not_procesiMonotoneAt_of_card_failureSet_pos (by rw [card_failureSet_eighteen]; decide)
  · exact not_procesiMonotoneAt_of_card_failureSet_pos (by rw [card_failureSet_nineteen]; decide)
  · exact not_procesiMonotoneAt_of_card_failureSet_pos (by rw [card_failureSet_twenty]; decide)

private def failCountVal : ℕ → ℕ
  | 13 => 1 | 14 => 3 | 15 => 6 | 16 => 11 | 17 => 18 | 18 => 23 | 19 => 34 | 20 => 45
  | _ => 0

private lemma card_failureSet_eq_failCountVal (d : ℕ) (hd : d ≤ 20) :
    (failureSet d).card = failCountVal d := by
  interval_cases d
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_eq_zero_of_le_twelve (by decide)
  · exact card_failureSet_thirteen
  · exact card_failureSet_fourteen
  · exact card_failureSet_fifteen
  · exact card_failureSet_sixteen
  · exact card_failureSet_seventeen
  · exact card_failureSet_eighteen
  · exact card_failureSet_nineteen
  · exact card_failureSet_twenty

private lemma failCountVal_step_lt {d : ℕ} (hd1 : 12 ≤ d) (hd2 : d < 20) :
    failCountVal d < failCountVal (d + 1) := by
  interval_cases d <;> decide

private lemma failCountVal_step_le {d : ℕ} (hd : d < 20) :
    failCountVal d ≤ failCountVal (d + 1) := by
  interval_cases d <;> decide

private lemma failCountVal_mono : ∀ {k a : ℕ}, a + k ≤ 20 → failCountVal a ≤ failCountVal (a + k)
  | 0, _, _ => le_rfl
  | k + 1, a, h =>
    (failCountVal_mono (k := k) (a := a) (by omega)).trans (failCountVal_step_le (by omega))

/-- The consecutive failure count `|G_d|` strictly increases across `12 ≤ d ≤ 20`
(`0 < 1 < 3 < 6 < 11 < 18 < 23 < 34 < 45`). -/
theorem strictMonoOn_card_failureSet_Icc_12_20 :
    StrictMonoOn (fun d ↦ (failureSet d).card) (Set.Icc 12 20) := by
  intro a ha b hb hab
  dsimp only
  rw [card_failureSet_eq_failCountVal a ha.2, card_failureSet_eq_failCountVal b hb.2]
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - (a + 1), by omega⟩
  exact (failCountVal_step_lt ha.1 (by have := hb.2; omega)).trans_le
    (failCountVal_mono (a := a + 1) (k := k) (by have := hb.2; omega))

/-- The consecutive failure count `|G_d|` is weakly increasing for all `d ≤ 20`. -/
theorem monotoneOn_card_failureSet_Iic_20 :
    MonotoneOn (fun d ↦ (failureSet d).card) (Set.Iic 20) := by
  intro a ha b hb hab
  dsimp only
  rw [card_failureSet_eq_failCountVal a ha, card_failureSet_eq_failCountVal b hb]
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  exact failCountVal_mono hb

/-! ### 4. The `d = 20` long monotone interval and open question -/

/-- `(1, 2^2, 4, 11)` belongs to `G_{20}`. -/
theorem part20IntervalLo_mem_failureSet : part20IntervalLo ∈ failureSet 20 :=
  mem_failureSet_iff_dictSucc?.mpr part20IntervalLo_fails_succ

/-- `(2, 5, 13)` belongs to `G_{20}`. -/
theorem part20IntervalHi_mem_failureSet : part20IntervalHi ∈ failureSet 20 :=
  mem_failureSet_iff_dictSucc?.mpr part20IntervalHi_fails_succ

/-- `M_α(1/20)` strictly decreases along the `151`-element half-open dictionary interval
`((1, 2^2, 4, 11), (2, 5, 13)]`. -/
theorem part20_interval_monotone :
    ∀ α β : (20 : ℕ).Partition,
      DictLT part20IntervalLo α → DictLT α β → DictLE β part20IntervalHi →
      β.monotoneWalkSeries (1 / (20 : ℝ)) < α.monotoneWalkSeries (1 / (20 : ℝ)) :=
  interval_lt_20

/-- Exact intersection of the long `d = 20` interval with `G_{20}`:
`((1, 2^2, 4, 11), (2, 5, 13)] ∩ G_{20} = {(2, 5, 13)}`. -/
theorem part20_interval_inter_failureSet :
    (Finset.univ.filter fun α : (20 : ℕ).Partition ↦
        DictLT part20IntervalLo α ∧ DictLE α part20IntervalHi) ∩ failureSet 20 =
      {part20IntervalHi} := by
  ext γ
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun ⟨⟨hlo, hhi⟩, hfail⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hlt : DictLT γ part20IntervalHi := dictLT_iff_dictLE_and_ne.mpr ⟨hhi, hne⟩
    obtain ⟨δ, hsucc, hser⟩ := mem_failureSet_iff.mp hfail
    have hδ : DictLE δ part20IntervalHi := by
      by_contra hnot
      exact hsucc.not_between ⟨hlt, not_dictLE.mp hnot⟩
    exact lt_asymm hser (part20_interval_monotone γ δ hlo hsucc.dictLT hδ)
  · subst h
    exact ⟨⟨dictLT_part20IntervalLo_part20IntervalHi, dictLE_refl _⟩,
      part20IntervalHi_mem_failureSet⟩

/-- At `d = 20`, the relative length `151 / 627` of `((1, 2^2, 4, 11), (2, 5, 13)]` exceeds
ten times the expected proportion `1 / |G_{20}| = 1 / 45`. -/
theorem part20_interval_proportion_gt_ten_mul_expected :
    10 * (1 / ((failureSet 20).card : ℝ)) <
      ((Finset.univ.filter fun α : (20 : ℕ).Partition ↦
        DictLT part20IntervalLo α ∧ DictLE α part20IntervalHi).card : ℝ) /
        (Fintype.card (20 : ℕ).Partition : ℝ) := by
  rw [card_failureSet_twenty, card_part20_interval_oc, card_partition_twenty]
  norm_num

/-- Closed-interval formulation at `d = 20`: `[(1, 2^2, 4, 11)^+, (2, 5, 13)]` has cardinality
`151`, strictly decreasing values `M_α(1/20)`, and relative length `> 10 / |G_{20}|`. -/
theorem exists_monotone_interval_twenty_gt_ten_mul_expected :
    ∃ α₂₀ β₂₀ : (20 : ℕ).Partition, ProcesiGT α₂₀ β₂₀ ∧
      (∀ α β : (20 : ℕ).Partition, DictLE α₂₀ α → ProcesiGT α β → DictLE β β₂₀ →
        β.monotoneWalkSeries (1 / (20 : ℝ)) < α.monotoneWalkSeries (1 / (20 : ℝ))) ∧
      10 * (1 / ((failureSet 20).card : ℝ)) <
        ((Finset.univ.filter fun γ : (20 : ℕ).Partition ↦
          DictLE α₂₀ γ ∧ DictLE γ β₂₀).card : ℝ) / (Fintype.card (20 : ℕ).Partition : ℝ) := by
  let loSucc := ofAscParts 20 [1, 2, 2, 5, 5, 5] (by decide) (by decide) (by decide)
  have hsucc : IsDictSucc part20IntervalLo loSucc := by
    rw [isDictSucc_iff_dictSucc?, dictSucc?_eq_some_iff, ascParts_part20IntervalLo,
      ascParts_ofAscParts]
    rfl
  have hequiv : ∀ γ : (20 : ℕ).Partition, DictLT part20IntervalLo γ ↔ DictLE loSucc γ :=
    fun γ ↦ ⟨fun h ↦ by
      rcases dictLT_trichotomy γ loSucc with hlt | rfl | hgt
      · exact absurd ⟨h, hlt⟩ (hsucc.not_between)
      · exact dictLE_refl _
      · exact hgt.dictLE, fun h ↦ by
      rcases dictLE_def loSucc γ |>.mp h with rfl | hlt
      · exact hsucc.dictLT
      · exact hsucc.dictLT.trans hlt⟩
  have hgt : ProcesiGT loSucc part20IntervalHi := by
    rw [procesiGT_def, dictLT_def, ascParts_ofAscParts, ascParts_part20IntervalHi]
    exact List.Lex.rel (by decide)
  refine ⟨loSucc, part20IntervalHi, hgt, fun α β hα hαβ hβ ↦
      part20_interval_monotone α β ((hequiv α).mpr hα) ((procesiGT_def α β).mp hαβ) hβ, ?_⟩
  have hfilt : (Finset.univ.filter fun γ : (20 : ℕ).Partition ↦ DictLE loSucc γ ∧
      DictLE γ part20IntervalHi) =
      Finset.univ.filter fun γ : (20 : ℕ).Partition ↦
        DictLT part20IntervalLo γ ∧ DictLE γ part20IntervalHi := by
    ext γ; simp [hequiv γ]
  rw [hfilt]
  exact part20_interval_proportion_gt_ten_mul_expected

/-- At `d = 1`, `|\mathcal{P}_1| = 1`, so there is no pair `α > β` in `1.Partition`. -/
theorem not_exists_procesiGT_one : ¬ ∃ α β : (1 : ℕ).Partition, ProcesiGT α β := by
  rintro ⟨α, β, h⟩
  exact absurd (Subsingleton.elim α β ▸ (procesiGT_def α β).mp h) (dictLT_irrefl _)

/-- **Open Question:** does there exist an absolute constant `C > 0`
such that every degree `d ≥ 2` admits a closed dictionary interval `[α^d, β^d]` of relative length
`| [α^d, β^d] | / | \mathcal{P}_d | ≥ C` along which `M_α(1/d)` strictly decreases? (The `d ≥ 2`
restriction omits `d = 1`, where `|\mathcal{P}_1| = 1` admits no pair `α > β`; see
`not_exists_procesiGT_one`.) -/
def ProcesiBisQuestion : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d →
    ∃ αd βd : d.Partition, ProcesiGT αd βd ∧
      (∀ α β : d.Partition, DictLE αd α → ProcesiGT α β → DictLE β βd →
        β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ))) ∧
      C ≤ ((Finset.univ.filter fun γ : d.Partition ↦
        DictLE αd γ ∧ DictLE γ βd).card : ℝ) / (Fintype.card d.Partition : ℝ)

/-- Defining equivalence for `ProcesiBisQuestion`. -/
@[simp] theorem procesiBisQuestion_def :
    ProcesiBisQuestion ↔
      ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d →
        ∃ αd βd : d.Partition, ProcesiGT αd βd ∧
          (∀ α β : d.Partition, DictLE αd α → ProcesiGT α β → DictLE β βd →
            β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ))) ∧
          C ≤ ((Finset.univ.filter fun γ : d.Partition ↦
            DictLE αd γ ∧ DictLE γ βd).card : ℝ) / (Fintype.card d.Partition : ℝ) := by rfl

end Papers.arxiv_2203_08714
