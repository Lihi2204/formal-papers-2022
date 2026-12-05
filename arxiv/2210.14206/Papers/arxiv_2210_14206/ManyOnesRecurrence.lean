module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Zoe
   Markman, Izah Tahir, Amanda Verga, "On Flattened Parking Functions", arXiv:2210.14206,
   https://arxiv.org/abs/2210.14206. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14206.FlattenedPerms
public import Papers.arxiv_2210_14206.InsertionDefs

import Papers.arxiv_2210_14206.RBellBijection
import Papers.arxiv_2210_14206.WordOps

/-!
# Section 4.2: Binomial and First-Run Recurrences for $\mathbf{1}_r$-Insertion Flattened Words

This module formalizes the binomial recurrence, first-run recurrence, and Erratum #4 counterexample
for $\mathbf{1}_r$-insertion flattened parking functions from Section 4.2 of Elder, Harris,
Markman, Tahir, and Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`), using standard
Lean axioms.

## Main declarations

* `flatWordsCast`, `wordMultiset_insertAt`, `wordMultiset_removeAt`, `entry_bounds_ms`,
  `eq_of_apply_eq_of_two_le_ms`, `apply_zero_eq_one_ms`, `card_filter_eq_one_ms`,
  `apply_zero_eq_one_of_mem_flatInsertionPF_oneMultiset`, `flatInsCountRuns_eq_zero_of_zero`:
  shared multiset, length-cast, and boundary lemmas for $\mathbf{1}_r$-insertion words.
* `flatInsCountRuns_oneMultiset_rec_binom`: constructive
  binomial recurrence splitting on whether the first run contains multiple ones or a single one.
* `flatInsCountRuns_oneMultiset_two_four_three`,
  `flatInsCountRuns_oneMultiset_ne_paper_rOnesRecurs_rhs`,
  `flatInsCountRuns_oneMultiset_rec_firstRun`: counterexample
  $f(\mathbf{1}_2; 4, 3) = 18 \neq 20$ and repaired first-run recurrence.

## Source correspondence

* `main.tex`: Section 4.2, lines 805–849 (`\label{Thm:rOnesRecurs}`,
  `\eqref{eq:r1s_first_rec}`) and lines 959–985.

## Formalization Notes

* **Erratum #4 (`\label{Thm:rOnesRecurs}`, `\eqref{eq:r1s_first_rec}`, `main.tex` line 808)**:
  Choosing $n - m$ elements from $\{2, \dots, n\}$ leaves $(n - 1) - (n - m) = m - 1$ elements for
  the remaining runs, so the second sum factor is $f_{m - 1, k - 1}$ rather than $f_{m, k - 1}$
  (at $n = 4, r = 2, k = 3$, $f(\mathbf{1}_2; 4, 3) = 18 \neq 20$).
-/

namespace Papers.arxiv_2210_14206

public section

/-! ### Foundational multiset, length-cast, and boundary lemmas -/

private lemma count_finset_val_nat (s : Finset ℕ) (z : ℕ) :
    s.val.count z = if z ∈ s then 1 else 0 := by
  split_ifs with hz
  · exact le_antisymm (Multiset.nodup_iff_count_le_one.mp s.nodup z)
      (Multiset.one_le_count_iff_mem.mpr hz)
  · exact Multiset.count_eq_zero.mpr hz

/-- Inserting `x` at position `p` adds `x` to `wordMultiset w`. -/
theorem wordMultiset_insertAt {m : ℕ} (p : Fin (m + 1)) (x : ℕ) (w : Fin m → ℕ) :
    wordMultiset (insertAt p x w) = x ::ₘ wordMultiset w := by
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert p (Finset.univ.map p.succAboveEmb) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff,
      Fin.succAboveEmb_apply]
    exact (Fin.eq_self_or_eq_succAbove p i).imp_right fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩
  rw [wordMultiset_def, huniv, Finset.insert_val_of_notMem (by simp [Fin.succAbove_ne]),
    Multiset.map_cons, insertAt_apply_same, Finset.map_val, Multiset.map_map]
  exact congrArg (x ::ₘ ·) (Multiset.map_congr rfl fun j _ ↦ insertAt_apply_succAbove p x w j)

/-- Removing position `p` splits `w p` out of `wordMultiset w`. -/
theorem wordMultiset_removeAt {m : ℕ} (p : Fin (m + 1)) (w : Fin (m + 1) → ℕ) :
    w p ::ₘ wordMultiset (removeAt p w) = wordMultiset w := by
  conv_rhs => rw [← insertAt_removeAt p w]
  exact (wordMultiset_insertAt p (w p) (removeAt p w)).symm

/-- Every entry of a word with multiset `{1, …, n} + oneMultiset r` lies in `[1, max n 1]`. -/
theorem entry_bounds_ms {m n r : ℕ} {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + oneMultiset r) (i : Fin m) :
    1 ≤ w i ∧ w i ≤ max n 1 := by
  have hm : w i ∈ (Finset.Icc 1 n).val + oneMultiset r := hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩
  rcases Multiset.mem_add.mp hm with hI | hone
  · obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp (Finset.mem_val.mp hI)
    exact ⟨h1, hn.trans (le_max_left n 1)⟩
  · obtain ⟨_, heq⟩ := mem_oneMultiset.mp hone; rw [heq]; exact ⟨le_rfl, le_max_right n 1⟩

/-- Entries at least `2` appear at most once in a word with multiset `{1, …, n} + oneMultiset r`. -/
theorem eq_of_apply_eq_of_two_le_ms {m n r : ℕ} {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + oneMultiset r)
    {i j : Fin m} (h2 : 2 ≤ w i) (hij : w i = w j) : i = j := by
  by_contra hne
  have hcnt : 2 ≤ (wordMultiset w).count (w i) := by
    rw [count_wordMultiset]
    exact Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩, hne⟩
  rw [hms, Multiset.count_add, count_finset_val_nat, count_oneMultiset] at hcnt
  simp only [show w i ≠ 1 by omega, ↓reduceIte] at hcnt
  split_ifs at hcnt <;> omega

/-- A positive-length flattened word with multiset `{1, …, n} + oneMultiset r` starts with `1`. -/
theorem apply_zero_eq_one_ms {m n r : ℕ} {w : Fin (m + 1) → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + oneMultiset r) (hflat : IsFlattened w) :
    w 0 = 1 := by
  have hlen : m + 1 = n + r := by
    have hc := congrArg Multiset.card hms
    rw [card_wordMultiset, Multiset.card_add, Finset.card_val, Nat.card_Icc,
      card_oneMultiset] at hc; omega
  have h1mem : 1 ∈ wordMultiset w := by
    rw [hms, Multiset.mem_add]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr (mem_oneMultiset.mpr ⟨by omega, rfl⟩)
    · exact Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
  obtain ⟨j, hj⟩ := mem_wordMultiset.mp h1mem
  exact le_antisymm ((apply_zero_le_of_isFlattened hflat j).trans_eq hj) (entry_bounds_ms hms 0).1

/-- For `1 ≤ n`, a word with multiset `{1, …, n} + oneMultiset r` has `r + 1` ones. -/
theorem card_filter_eq_one_ms {m n r : ℕ} (hn : 1 ≤ n) {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + oneMultiset r) :
    (Finset.univ.filter fun t ↦ w t = 1).card = r + 1 := by
  rw [← count_wordMultiset, hms, Multiset.count_add, count_finset_val_nat, count_oneMultiset]
  simp only [Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ↓reduceIte]; omega

/-- Reindexing a word by `Fin.cast h` preserves `wordMultiset`. -/
theorem wordMultiset_comp_cast_eq {m₁ m₂ : ℕ} (h : m₁ = m₂) (w : Fin m₂ → ℕ) :
    wordMultiset (w ∘ Fin.cast h) = wordMultiset w := by subst h; rfl

/-- Transport `flatInsertionPFOfRuns n (oneMultiset r) k` along a length equality `m = n + r`. -/
def flatWordsCast (n r k m : ℕ) (hm : m = n + (oneMultiset r).card) :
    Finset (Fin m → ℕ) :=
  (flatInsertionPFOfRuns n (oneMultiset r) k).map
    ⟨fun w ↦ w ∘ Fin.cast hm, fun w₁ w₂ h ↦ funext fun i ↦ by
      have := congrFun h (Fin.cast hm.symm i); simpa using this⟩

/-- Definitional expansion of `flatWordsCast`. -/
theorem flatWordsCast_def (n r k m : ℕ) (hm : m = n + (oneMultiset r).card) :
    flatWordsCast n r k m hm =
      (flatInsertionPFOfRuns n (oneMultiset r) k).map
        ⟨fun w ↦ w ∘ Fin.cast hm, fun w₁ w₂ h ↦ funext fun i ↦ by
          have := congrFun h (Fin.cast hm.symm i); simpa using this⟩ := by rfl

private lemma flatWordsCast_rfl (n r k : ℕ) :
    flatWordsCast n r k (n + (oneMultiset r).card) rfl =
      flatInsertionPFOfRuns n (oneMultiset r) k := by
  ext w; simp only [flatWordsCast_def, Finset.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hw ↦ ⟨w, hw, rfl⟩⟩

/-- Membership characterization of `flatWordsCast`. -/
@[simp, grind =]
theorem mem_flatWordsCast {n r k m : ℕ} {hm : m = n + (oneMultiset r).card}
    {w : Fin m → ℕ} :
    w ∈ flatWordsCast n r k m hm ↔
      wordMultiset w = (Finset.Icc 1 n).val + oneMultiset r ∧
        IsFlattened w ∧ runCount w = k := by
  subst hm
  rw [flatWordsCast_rfl, mem_flatInsertionPFOfRuns, mem_insertionParkingFunctions_iff_wordMultiset]

/-- Cardinality of `flatWordsCast` equals `flatInsCountRuns (oneMultiset r) n k`. -/
@[simp, grind =]
theorem card_flatWordsCast (n r k m : ℕ) (hm : m = n + (oneMultiset r).card) :
    (flatWordsCast n r k m hm).card = flatInsCountRuns (oneMultiset r) n k := by
  rw [flatWordsCast_def, Finset.card_map, flatInsCountRuns_def]

/-- Filtered cardinality transport between `flatInsertionPFOfRuns` and `flatWordsCast`. -/
theorem card_filter_flatWordsCast {n r k m : ℕ} (hm : m = n + (oneMultiset r).card)
    (P : (Fin (n + (oneMultiset r).card) → ℕ) → Prop) [DecidablePred P]
    (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (hPQ : ∀ w, Q (w ∘ Fin.cast hm) ↔ P w) :
    ((flatInsertionPFOfRuns n (oneMultiset r) k).filter P).card =
      ((flatWordsCast n r k m hm).filter Q).card := by
  subst hm; rw [flatWordsCast_rfl]; congr 1; ext w
  simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ (hPQ w).symm

private lemma card_filter_flatWordsCast_eq {n r k m₁ m₂ : ℕ}
    (h : m₁ = m₂) (hm₂ : m₂ = n + (oneMultiset r).card)
    (P : (Fin m₁ → ℕ) → Prop) [DecidablePred P] (Q : (Fin m₂ → ℕ) → Prop) [DecidablePred Q]
    (hPQ : ∀ w : Fin m₂ → ℕ, P (w ∘ Fin.cast h) ↔ Q w) :
    ((flatWordsCast n r k m₂ hm₂).filter Q).card =
      ((flatWordsCast n r k m₁ (h.trans hm₂)).filter P).card := by
  subst h; congr 1; ext w; simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ (hPQ w).symm

/-- Reindexing by `Fin.cast` preserves `EndsWith`. -/
@[simp, grind =]
theorem endsWith_comp_cast {m₁ m₂ : ℕ} (hm : m₁ = m₂) (w : Fin m₂ → ℕ) (x : ℕ) :
    EndsWith (w ∘ Fin.cast hm) x ↔ EndsWith w x := by subst hm; rfl

/-- Reindexing by `Fin.cast` preserves `ContainsSubword3`. -/
@[simp, grind =]
theorem containsSubword3_comp_cast {m₁ m₂ : ℕ} (hm : m₁ = m₂) (w : Fin m₂ → ℕ)
    (a b c : ℕ) :
    ContainsSubword3 (w ∘ Fin.cast hm) a b c ↔ ContainsSubword3 w a b c := by subst hm; rfl

private lemma orderEmbOfFin_mk_zero_eq_one {S : Finset ℕ} {t : ℕ} (hS : S.card = t)
    (ht : 0 < t) (h1 : 1 ∈ S) (hle : ∀ x ∈ S, 1 ≤ x) :
    S.orderEmbOfFin hS ⟨0, ht⟩ = 1 := by
  have hm0 : S.orderEmbOfFin hS ⟨0, ht⟩ ∈ S := Finset.orderEmbOfFin_mem S hS ⟨0, ht⟩
  obtain ⟨j, hj⟩ : 1 ∈ Set.range (S.orderEmbOfFin hS) := by
    rw [Finset.range_orderEmbOfFin]; exact h1
  have h0j : S.orderEmbOfFin hS ⟨0, ht⟩ ≤ S.orderEmbOfFin hS j :=
    (S.orderEmbOfFin hS).monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
  exact le_antisymm (hj ▸ h0j) (hle _ hm0)

/-- A bijection `f : S → T` with inverse `g : T → S` maps `S.val` to `T.val`. -/
theorem map_finset_val_eq_of_bij {S T : Finset ℕ} {f g : ℕ → ℕ}
    (hf : ∀ x ∈ S, f x ∈ T) (hg : ∀ y ∈ T, g y ∈ S)
    (hgf : ∀ x ∈ S, g (f x) = x) (hfg : ∀ y ∈ T, f (g y) = y) :
    S.val.map f = T.val := by
  ext z
  by_cases hz : z ∈ T
  · rw [count_finset_val_nat, ite_eq_left_iff.mpr (fun h ↦ absurd hz h), Multiset.count_map]
    have hfilt : (S.filter fun a ↦ z = f a) = {g z} := by
      ext a; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨haS, haz⟩ ↦ haz ▸ (hgf a haS).symm,
        fun hag ↦ hag ▸ ⟨hg z hz, (hfg z hz).symm⟩⟩
    rw [← Finset.filter_val, hfilt]; simp
  · rw [count_finset_val_nat, ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
    refine Multiset.count_eq_zero.mpr fun hz' ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz'
    exact hz (hf a (Finset.mem_val.mp ha))

/-- Every flattened $\mathbf{1}_r$-insertion parking function of positive length begins with `1`. -/
theorem apply_zero_eq_one_of_mem_flatInsertionPF_oneMultiset {n r : ℕ}
    {w : Fin (n + (oneMultiset r).card) → ℕ}
    (hw : w ∈ flatInsertionPF n (oneMultiset r)) (hpos : 0 < n + (oneMultiset r).card) :
    w ⟨0, hpos⟩ = 1 := by
  obtain ⟨hwins, hflat⟩ := mem_flatInsertionPF.mp hw
  have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp hwins
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = n + (oneMultiset r).card := ⟨n + (oneMultiset r).card - 1, by omega⟩
  exact (congrArg w (Fin.ext rfl)).trans
    (apply_zero_eq_one_ms ((wordMultiset_comp_cast_eq hm w).trans hms)
      ((isFlattened_comp_cast hm w).mpr hflat))

/-- There are no $\mathcal{S}$-insertion flattened parking functions of positive length with `0`
runs. -/
theorem flatInsCountRuns_eq_zero_of_zero {S : Multiset ℕ} {n : ℕ} (hpos : 0 < n + S.card) :
    flatInsCountRuns S n 0 = 0 := by
  rw [flatInsCountRuns_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  exact Nat.lt_irrefl 0 ((mem_flatInsertionPFOfRuns.mp hw).2.2 ▸ runCount_pos_of_pos hpos w)

/-! ### Binomial recurrence -/

section BinomialRecurrence

private lemma card_insert_sdiff_Icc {n i : ℕ} (hn : 1 ≤ n) {A : Finset ℕ}
    (hAsub : A ⊆ Finset.Icc 2 n) (hAcard : A.card = i) :
    (insert 1 ((Finset.Icc 2 n) \ A)).card = n - i := by
  have h1not : 1 ∉ (Finset.Icc 2 n) \ A := fun h ↦ by
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).1; omega
  have hle : i ≤ (Finset.Icc 2 n).card := hAcard ▸ Finset.card_le_card hAsub
  rw [Finset.card_insert_of_notMem h1not, Finset.card_sdiff_of_subset hAsub, Nat.card_Icc, hAcard]
  rw [Nat.card_Icc] at hle; omega

private def finsetOrderMap {S T : Finset ℕ} {t : ℕ} (hS : S.card = t) (hT : T.card = t)
    (x : ℕ) : ℕ :=
  if hx : x ∈ S then T.orderEmbOfFin hT ((S.orderIsoOfFin hS).symm ⟨x, hx⟩) else 0

private lemma finsetOrderMap_mem {S T : Finset ℕ} {t : ℕ} (hS : S.card = t) (hT : T.card = t)
    {x : ℕ} (hx : x ∈ S) : finsetOrderMap hS hT x ∈ T := by
  simp only [finsetOrderMap, hx, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem T hT _

private lemma finsetOrderMap_strictMonoOn {S T : Finset ℕ} {t : ℕ} (hS : S.card = t)
    (hT : T.card = t) : StrictMonoOn (finsetOrderMap hS hT) S := fun x hx y hy hxy ↦ by
  have hx' : x ∈ S := hx; have hy' : y ∈ S := hy
  simp only [finsetOrderMap, hx', hy', ↓reduceDIte]
  exact (T.orderEmbOfFin hT).strictMono
    ((S.orderIsoOfFin hS).symm.strictMono (Subtype.mk_lt_mk.mpr hxy))

private lemma finsetOrderMap_symm {S T : Finset ℕ} {t : ℕ} (hS : S.card = t) (hT : T.card = t)
    {x : ℕ} (hx : x ∈ S) : finsetOrderMap hT hS (finsetOrderMap hS hT x) = x := by
  have hy : finsetOrderMap hS hT x ∈ T := finsetOrderMap_mem hS hT hx
  conv_lhs => rw [finsetOrderMap]
  simp only [hy, ↓reduceDIte]
  simp only [finsetOrderMap, hx, ↓reduceDIte]
  change ((S.orderIsoOfFin hS) ((T.orderIsoOfFin hT).symm
    ((T.orderIsoOfFin hT) ((S.orderIsoOfFin hS).symm ⟨x, hx⟩))) : ℕ) = x
  simp

private lemma finsetOrderMap_val {S T : Finset ℕ} {t : ℕ} (hS : S.card = t) (hT : T.card = t) :
    S.val.map (finsetOrderMap hS hT) = T.val :=
  map_finset_val_eq_of_bij (fun _ ↦ finsetOrderMap_mem hS hT) (fun _ ↦ finsetOrderMap_mem hT hS)
    (fun _ ↦ finsetOrderMap_symm hS hT) (fun _ ↦ finsetOrderMap_symm hT hS)

private lemma finsetOrderMap_one {S T : Finset ℕ} {t : ℕ} (hS : S.card = t) (hT : T.card = t)
    (ht : 0 < t) (h1S : 1 ∈ S) (hleS : ∀ x ∈ S, 1 ≤ x) (h1T : 1 ∈ T) (hleT : ∀ y ∈ T, 1 ≤ y) :
    finsetOrderMap hS hT 1 = 1 := by
  have hS0 : (S.orderIsoOfFin hS).symm ⟨1, h1S⟩ = ⟨0, ht⟩ :=
    (S.orderIsoOfFin hS).injective (by
      rw [OrderIso.apply_symm_apply]
      exact Subtype.ext (orderEmbOfFin_mk_zero_eq_one hS ht h1S hleS).symm)
  simp only [finsetOrderMap, h1S, ↓reduceDIte, hS0]
  exact orderEmbOfFin_mk_zero_eq_one hT ht h1T hleT

private lemma add_insert_sdiff_oneMultiset {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {A : Finset ℕ} (hAsub : A ⊆ Finset.Icc 2 n) :
    (insert 1 A).val + ((insert 1 ((Finset.Icc 2 n) \ A)).val + oneMultiset (r - 1)) =
      (Finset.Icc 1 n).val + oneMultiset r := by
  ext z
  simp only [Multiset.count_add, count_finset_val_nat, count_oneMultiset, Finset.mem_insert,
    Finset.mem_sdiff, Finset.mem_Icc]
  by_cases hz1 : z = 1
  · subst hz1; simp only [le_refl, hn, and_self, true_or, ↓reduceIte]; omega
  · simp only [hz1, false_or, ↓reduceIte, add_zero]
    by_cases hzA : z ∈ A
    · have hzI := Finset.mem_Icc.mp (hAsub hzA)
      simp [hzA, show 1 ≤ z ∧ z ≤ n from ⟨by omega, hzI.2⟩]
    · simp only [hzA, not_false_eq_true, and_true]
      by_cases hz2 : 2 ≤ z ∧ z ≤ n
      · simp [hz2, show 1 ≤ z ∧ z ≤ n by omega]
      · simp [hz2, show ¬ (1 ≤ z ∧ z ≤ n) from fun ⟨_, hzn⟩ ↦ hz2 ⟨by omega, hzn⟩]

private lemma wordMultiset_append {a b : ℕ} (u : Fin a → ℕ) (v : Fin b → ℕ) :
    wordMultiset (Fin.append u v) = wordMultiset u + wordMultiset v := by
  have huniv : (Finset.univ : Finset (Fin (a + b))) =
      (Finset.univ.map (Fin.castAddEmb b)).disjUnion (Finset.univ.map (Fin.natAddEmb a))
        (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx₁
          obtain ⟨j, _, heq⟩ := Finset.mem_map.mp hx₂
          have := congrArg Fin.val heq; simp at this; omega) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_disjUnion, Finset.mem_map, true_and, true_iff]
    exact Fin.addCases (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) x
  rw [wordMultiset_def, huniv, Finset.disjUnion_val, Multiset.map_add, Finset.map_val,
    Finset.map_val, Multiset.map_map, Multiset.map_map]
  congr 1 <;> [ext z; ext z] <;> simp [wordMultiset_def]

private lemma wordMultiset_orderEmbOfFin {S : Finset ℕ} {t : ℕ} (hS : S.card = t) :
    wordMultiset (fun j ↦ (S.orderEmbOfFin hS j : ℕ)) = S.val := by
  have heq : (Finset.univ : Finset (Fin t)).map
      ⟨fun j ↦ S.orderEmbOfFin hS j, fun _ _ h ↦ (S.orderEmbOfFin hS).injective h⟩ = S := by
    ext z; simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change (∃ j, (S.orderEmbOfFin hS j : ℕ) = z) ↔ _
    rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
  exact (Finset.map_val _ Finset.univ).symm.trans (congrArg Finset.val heq)

/-- Binomial recurrence for $\mathbf{1}_r$-insertion flattened parking functions: for `1 ≤ n`,
`1 ≤ r`, and `1 ≤ k`, splitting on whether the first run contains multiple ones or a single one
gives
$f(\mathbf{1}_r; n, k) = f(\mathbf{1}_{r - 1}; n, k) +
\sum_{i = 1}^{n - 1} \binom{n - 1}{i} f(\mathbf{1}_{r - 1}; n - i, k - 1)$. -/
theorem flatInsCountRuns_oneMultiset_rec_binom {n r k : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hk : 1 ≤ k) :
    flatInsCountRuns (oneMultiset r) n k =
      flatInsCountRuns (oneMultiset (r - 1)) n k +
        ∑ i ∈ Finset.Icc 1 (n - 1),
          Nat.choose (n - 1) i * flatInsCountRuns (oneMultiset (r - 1)) (n - i) (k - 1) := by
  let m := n + r - 2
  have hm1 : m + 1 = n + (oneMultiset (r - 1)).card := by rw [card_oneMultiset]; dsimp [m]; omega
  have hm2 : m + 2 = n + (oneMultiset r).card := by rw [card_oneMultiset]; dsimp [m]; omega
  rw [← card_flatWordsCast n r k (m + 2) hm2,
    ← Finset.card_filter_add_card_filter_not (fun w : Fin (m + 2) → ℕ ↦ w 1 = 1)]
  congr 1
  · rw [← card_flatWordsCast n (r - 1) k (m + 1) hm1]; symm
    refine Finset.card_bij (fun u _ ↦ insertAt 0 1 u)
      (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ (insertAt_inj.mp h).2) (fun w hw ↦ ?_)
    · obtain ⟨hms, hflat, hrun⟩ := mem_flatWordsCast.mp hu
      have hu0 : u 0 = 1 := apply_zero_eq_one_ms hms hflat
      have hms_ins : wordMultiset (insertAt 0 1 u) = (Finset.Icc 1 n).val + oneMultiset r := by
        rw [wordMultiset_insertAt, hms]
        conv_rhs => rw [show r = (r - 1) + 1 by omega, oneMultiset_succ, Multiset.add_cons]
      refine Finset.mem_filter.mpr ⟨mem_flatWordsCast.mpr
        ⟨hms_ins, isFlattened_insertAt_zero_of_le hu0.symm.le hflat,
         (runCount_insertAt_zero_of_le hu0.symm.le).trans hrun⟩, ?_⟩
      change insertAt 0 1 u (0 : Fin (m + 1)).succ = 1
      rw [insertAt_apply_of_gt (Fin.succ_pos 0)]; exact hu0
    · obtain ⟨hw_mem, hw1⟩ := Finset.mem_filter.mp hw
      obtain ⟨hms, hflat, hrun⟩ := mem_flatWordsCast.mp hw_mem
      have hw0 : w 0 = 1 := apply_zero_eq_one_ms hms hflat
      let u : Fin (m + 1) → ℕ := removeAt 0 w
      have hu0 : u 0 = 1 := (removeAt_apply 0 w 0).trans hw1
      have hins : insertAt 0 1 u = w := by have h := insertAt_removeAt 0 w; rwa [hw0] at h
      have hms_u : wordMultiset u = (Finset.Icc 1 n).val + oneMultiset (r - 1) := by
        have hrem := wordMultiset_removeAt 0 w
        rw [hw0, hms, show r = (r - 1) + 1 by omega, oneMultiset_succ, Multiset.add_cons] at hrem
        exact (Multiset.cons_inj_right 1).mp hrem
      exact ⟨u, mem_flatWordsCast.mpr ⟨hms_u,
        (isFlattened_insertAt_zero_iff_of_eq hu0.symm).mp (hins ▸ hflat),
        (runCount_insertAt_zero_of_le hu0.symm.le).symm.trans (hins ▸ hrun)⟩, hins⟩
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · have hempty : ((flatWordsCast n r 1 (m + 2) hm2).filter fun w ↦ ¬ w 1 = 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨hw_mem, hne1⟩ := Finset.mem_filter.mp hw
        obtain ⟨hms, _, hrun⟩ := mem_flatWordsCast.mp hw_mem
        have hmono : Monotone w := (runCount_eq_one_iff_monotone (by omega) w).mp hrun
        have hsub0 : (Finset.univ.filter fun t : Fin (m + 2) ↦ w t = 1) ⊆ {0} := fun t ht ↦ by
          rw [Finset.mem_singleton]; by_contra htz
          have h1t : (1 : Fin (m + 2)) ≤ t :=
            Fin.le_def.mpr (by
              simp only [Fin.val_one]
              exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne htz))
          exact hne1 (le_antisymm ((hmono h1t).trans_eq (Finset.mem_filter.mp ht).2)
            (entry_bounds_ms hms 1).1)
        have hle1 := (card_filter_eq_one_ms hn hms).symm.trans_le
          ((Finset.card_le_card hsub0).trans_eq (Finset.card_singleton 0))
        omega
      rw [hempty, Finset.card_empty]; symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have := (Finset.mem_Icc.mp hi).2
      rw [Nat.sub_self, flatInsCountRuns_eq_zero_of_zero (by rw [card_oneMultiset]; omega),
        mul_zero]
    · have hpart : ((flatWordsCast n r k (m + 2) hm2).filter fun w ↦ ¬ w 1 = 1).card =
          ∑ i ∈ Finset.Icc 1 (n - 1),
            ((flatWordsCast n r k (m + 2) hm2).filter fun w ↦
              firstRunLen w = i + 1 ∧ ¬ w 1 = 1).card := by
        have hmaps : Set.MapsTo (fun w : Fin (m + 2) → ℕ ↦ firstRunLen w - 1)
            ↑((flatWordsCast n r k (m + 2) hm2).filter fun w ↦ ¬ w 1 = 1)
            ↑(Finset.Icc 1 (n - 1)) := by
          intro w hw
          obtain ⟨hw_mem, hne1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
          obtain ⟨hms, hflat, _⟩ := mem_flatWordsCast.mp hw_mem
          have hge : 2 ≤ firstRunLen w := two_le_firstRunLen_of_isFlattened hflat
          let R1 := (Finset.univ.filter fun t : Fin (m + 2) ↦ runIndex w t = 1).erase 0
          have h0mem : (0 : Fin (m + 2)) ∈ Finset.univ.filter (fun t ↦ runIndex w t = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, runIndex_zero w⟩
          have hR1_card : R1.card = firstRunLen w - 1 :=
            (Finset.card_erase_of_mem h0mem).trans (by rw [← firstRunLen_def])
          have h2_of_mem : ∀ t ∈ R1, 2 ≤ w t := fun t ht ↦ by
            obtain ⟨htz, ht_ri⟩ := Finset.mem_erase.mp ht
            have h1t : (1 : Fin (m + 2)) ≤ t :=
              Fin.le_def.mpr (by
                simp only [Fin.val_one]
                exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne htz))
            have hri1 := (runIndex_eq_one_iff_lt_firstRunLen w 1).mpr
              (by simp only [Fin.val_one]; omega)
            have hle := le_of_runIndex_eq h1t (hri1.trans (Finset.mem_filter.mp ht_ri).2.symm)
            have := (entry_bounds_ms hms 1).1; omega
          have hR1_inj : Set.InjOn w R1 := fun t₁ ht₁ _ _ heq ↦
            eq_of_apply_eq_of_two_le_ms hms (h2_of_mem t₁ ht₁) heq
          have hR1_sub : R1.image w ⊆ Finset.Icc 2 n := fun z hz ↦ by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
            have hb := entry_bounds_ms hms t; have := h2_of_mem t ht
            exact Finset.mem_Icc.mpr ⟨this, by omega⟩
          have hle_card := (Finset.card_image_of_injOn hR1_inj).symm ▸ Finset.card_le_card hR1_sub
          rw [Nat.card_Icc, hR1_card] at hle_card
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
        ext w; simp only [Finset.mem_filter]
        refine ⟨fun ⟨⟨hr, hne⟩, hlen⟩ ↦ ⟨hr, ?_, hne⟩, fun ⟨hr, hlen, hne⟩ ↦ ⟨⟨hr, hne⟩, by omega⟩⟩
        have := two_le_firstRunLen_of_isFlattened (mem_flatWordsCast.mp hr).2.1; omega
      rw [hpart]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, hin1⟩ := Finset.mem_Icc.mp hi
      let b := n - i + r - 2
      have hb1 : b + 1 = (n - i) + (oneMultiset (r - 1)).card := by
        rw [card_oneMultiset]; dsimp [b]; omega
      have hLM : (i + 1) + (b + 1) = m + 2 := by dsimp [b, m]; omega
      have hcard_Icc : (Finset.Icc 2 n).card = n - 1 := by rw [Nat.card_Icc]; omega
      have hCcard : (Finset.Icc 1 (n - i)).card = n - i := by rw [Nat.card_Icc]; omega
      rw [← hcard_Icc, ← Finset.card_powersetCard,
        ← card_flatWordsCast (n - i) (r - 1) (k - 1) (b + 1) hb1, ← Finset.card_product,
        card_filter_flatWordsCast_eq hLM hm2
          (fun w ↦ firstRunLen w = i + 1 ∧ ¬ w ⟨1, by omega⟩ = 1) _
          (fun w ↦ by
            simp only [firstRunLen_comp_cast, Function.comp_apply]
            rw [show Fin.cast hLM ⟨1, by omega⟩ = (1 : Fin (m + 2)) from Fin.ext rfl])]
      symm
      refine Finset.card_bij
        (fun p hp ↦
          let hApow := Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1
          let hA1 : (insert 1 p.1).card = i + 1 := by
            have h1not : 1 ∉ p.1 := fun h1 ↦ by have := (Finset.mem_Icc.mp (hApow.1 h1)).1; omega
            rw [Finset.card_insert_of_notMem h1not, hApow.2]
          Fin.append (fun t ↦ (insert 1 p.1).orderEmbOfFin hA1 t)
            (finsetOrderMap hCcard (card_insert_sdiff_Icc hn hApow.1 hApow.2) ∘ p.2))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun w hw ↦ ?_)
      · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hp1
        obtain ⟨hms_u, huflat, hurun⟩ := mem_flatWordsCast.mp hp2
        have h1notA : 1 ∉ p.1 := fun h1 ↦ by have := (Finset.mem_Icc.mp (hAsub h1)).1; omega
        have hA1 : (insert 1 p.1).card = i + 1 := by
          rw [Finset.card_insert_of_notMem h1notA, hAcard]
        have hBcard := card_insert_sdiff_Icc hn hAsub hAcard
        let u_pref : Fin (i + 1) → ℕ := fun t ↦ (insert 1 p.1).orderEmbOfFin hA1 t
        let f := finsetOrderMap hCcard hBcard
        let v_suf : Fin (b + 1) → ℕ := f ∘ p.2
        have hu_mono : Monotone u_pref := fun a c hac ↦
          ((insert 1 p.1).orderEmbOfFin hA1).monotone hac
        have hu0 : u_pref 0 = 1 :=
          orderEmbOfFin_mk_zero_eq_one hA1 (Nat.succ_pos i) (Finset.mem_insert_self 1 p.1)
            fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hA
              · exact le_rfl
              · have := (Finset.mem_Icc.mp (hAsub hA)).1; omega
        have hu1_gt : 1 < u_pref ⟨1, by omega⟩ :=
          hu0.symm.trans_lt (((insert 1 p.1).orderEmbOfFin hA1).strictMono
            (Fin.mk_lt_mk.mpr Nat.one_pos))
        have hp2_bounds : ∀ j, p.2 j ∈ Finset.Icc 1 (n - i) := fun j ↦ by
          have hb' := entry_bounds_ms hms_u j
          rw [max_eq_left (by omega)] at hb'; exact Finset.mem_Icc.mpr hb'
        have hf1 : f 1 = 1 := finsetOrderMap_one hCcard hBcard (by omega)
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (fun _ hx ↦ (Finset.mem_Icc.mp hx).1)
          (Finset.mem_insert_self 1 _) (fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hs
            · exact le_rfl
            · have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hs).1).1; omega)
        have hv0 : v_suf 0 = 1 := by
          change f (p.2 0) = 1; rw [apply_zero_eq_one_ms hms_u huflat, hf1]
        have hlt_uv : v_suf 0 < u_pref (Fin.last i) :=
          hv0.trans_lt (lt_of_lt_of_le hu1_gt (hu_mono (Fin.le_last _)))
        have hf_mono : StrictMonoOn f (Set.range p.2) :=
          (finsetOrderMap_strictMonoOn hCcard hBcard).mono fun _ ⟨j, hj⟩ ↦ hj ▸ hp2_bounds j
        have hms_all : wordMultiset (Fin.append u_pref v_suf) =
            (Finset.Icc 1 n).val + oneMultiset r := by
          rw [wordMultiset_append, wordMultiset_orderEmbOfFin hA1]
          have hms_suf : wordMultiset v_suf =
              (insert 1 ((Finset.Icc 2 n) \ p.1)).val + oneMultiset (r - 1) := by
            rw [wordMultiset_def, ← Multiset.map_map, ← wordMultiset_def, hms_u, Multiset.map_add,
              finsetOrderMap_val hCcard hBcard, oneMultiset_def, Multiset.map_replicate, hf1,
              ← oneMultiset_def]
          rw [hms_suf]; exact add_insert_sdiff_oneMultiset hn hr hAsub
        refine Finset.mem_filter.mpr ⟨mem_flatWordsCast.mpr ⟨hms_all,
          isFlattened_append_of_monotone hu_mono
            (by change u_pref 0 ≤ v_suf 0; rw [hu0, hv0]) hlt_uv
            ((isFlattened_comp_strictMonoOn hf_mono).mpr huflat),
          by rw [runCount_append_of_lt hlt_uv,
               (runCount_eq_one_iff_monotone (Nat.succ_pos i) u_pref).mpr hu_mono,
               runCount_comp_strictMonoOn hf_mono, hurun]; omega⟩,
          firstRunLen_append_of_monotone_of_lt hu_mono hlt_uv, ?_⟩
        rw [show (⟨1, _⟩ : Fin ((i + 1) + (b + 1))) = Fin.castAdd (b + 1) ⟨1, by omega⟩ from
          Fin.ext rfl, Fin.append_left]
        exact ne_of_gt hu1_gt
      · dsimp only at heq
        obtain ⟨hp1_1, hp1_2⟩ := Finset.mem_product.mp hp₁
        obtain ⟨hp2_1, hp2_2⟩ := Finset.mem_product.mp hp₂
        obtain ⟨hA1_sub, hA1_card⟩ := Finset.mem_powersetCard.mp hp1_1
        obtain ⟨hA2_sub, hA2_card⟩ := Finset.mem_powersetCard.mp hp2_1
        have h1not1 : 1 ∉ p₁.1 := fun h ↦ by have := (Finset.mem_Icc.mp (hA1_sub h)).1; omega
        have h1not2 : 1 ∉ p₂.1 := fun h ↦ by have := (Finset.mem_Icc.mp (hA2_sub h)).1; omega
        have hins1 : (insert 1 p₁.1).card = i + 1 := by
          rw [Finset.card_insert_of_notMem h1not1, hA1_card]
        have hins2 : (insert 1 p₂.1).card = i + 1 := by
          rw [Finset.card_insert_of_notMem h1not2, hA2_card]
        have hpref_eq : ∀ t : Fin (i + 1),
            ((insert 1 p₁.1).orderEmbOfFin hins1 t : ℕ) =
              ((insert 1 p₂.1).orderEmbOfFin hins2 t : ℕ) := fun t ↦ by
          simpa only [Fin.append_left] using congrFun heq (Fin.castAdd (b + 1) t)
        have hins_eq : insert 1 p₁.1 = insert 1 p₂.1 := by
          ext z
          rw [show (z ∈ insert 1 p₁.1) ↔ z ∈ Set.range ((insert 1 p₁.1).orderEmbOfFin hins1) by
              rw [Finset.range_orderEmbOfFin, Finset.mem_coe],
            show (z ∈ insert 1 p₂.1) ↔ z ∈ Set.range ((insert 1 p₂.1).orderEmbOfFin hins2) by
              rw [Finset.range_orderEmbOfFin, Finset.mem_coe]]
          simp only [Set.mem_range, hpref_eq]
        have hA_eq : p₁.1 = p₂.1 := by
          simpa only [Finset.erase_insert h1not1, Finset.erase_insert h1not2] using
            congrArg (fun S : Finset ℕ ↦ S.erase 1) hins_eq
        rcases p₁ with ⟨A₁, u₁⟩; rcases p₂ with ⟨A₂, u₂⟩
        dsimp only at hA_eq; subst hA_eq
        refine Prod.ext rfl (funext fun j ↦ ?_)
        have hj := congrFun heq (Fin.natAdd (i + 1) j)
        simp only [Fin.append_right, Function.comp_apply] at hj
        have hb₁ := entry_bounds_ms (mem_flatWordsCast.mp hp1_2).1 j
        have hb₂ := entry_bounds_ms (mem_flatWordsCast.mp hp2_2).1 j
        rw [max_eq_left (by omega)] at hb₁ hb₂
        have hBcard := card_insert_sdiff_Icc hn hA1_sub hA1_card
        rw [← finsetOrderMap_symm hCcard hBcard (Finset.mem_Icc.mpr hb₁), hj,
          finsetOrderMap_symm hCcard hBcard (Finset.mem_Icc.mpr hb₂)]
      · obtain ⟨hw_mem, hlen, hne1⟩ := Finset.mem_filter.mp hw
        obtain ⟨hms, hwflat, hwrun⟩ := mem_flatWordsCast.mp hw_mem
        let u_pref : Fin (i + 1) → ℕ := fun t ↦ w (Fin.castAdd (b + 1) t)
        let v_suf : Fin (b + 1) → ℕ := fun s ↦ w (Fin.natAdd (i + 1) s)
        have happ : Fin.append u_pref v_suf = w :=
          funext fun x ↦ Fin.addCases (fun _ ↦ by simp [u_pref]) (fun _ ↦ by simp [v_suf]) x
        obtain ⟨hu_mono, hlt_uv⟩ := monotone_and_lt_of_firstRunLen_append_eq (happ.symm ▸ hlen)
        have hu0 : u_pref 0 = 1 :=
          (congrArg w (Fin.ext rfl)).trans (apply_zero_eq_one_ms hms hwflat)
        have hu1_gt : 1 < u_pref ⟨1, by omega⟩ :=
          lt_of_le_of_ne (hu0.symm.trans_le (hu_mono (Fin.zero_le ⟨1, by omega⟩))) (Ne.symm hne1)
        have hu_gt_one : ∀ t : Fin (i + 1), 1 ≤ t.1 → 2 ≤ u_pref t := fun t ht ↦ by
          have := hu1_gt.trans_le (hu_mono (Fin.le_def.mpr ht)); omega
        have hu_inj : Function.Injective u_pref := fun t₁ t₂ heq ↦ by
          rcases Nat.eq_zero_or_pos t₁.1 with ht₁0 | ht₁p <;>
            rcases Nat.eq_zero_or_pos t₂.1 with ht₂0 | ht₂p
          · exact Fin.ext (ht₁0.trans ht₂0.symm)
          · have := hu_gt_one t₂ ht₂p; rw [(Fin.ext ht₁0 : t₁ = 0), hu0] at heq; omega
          · have := hu_gt_one t₁ ht₁p; rw [(Fin.ext ht₂0 : t₂ = 0), hu0] at heq; omega
          · have hidx := eq_of_apply_eq_of_two_le_ms hms (hu_gt_one t₁ ht₁p) heq
            exact Fin.ext (by simpa using congrArg Fin.val hidx)
        let A_all : Finset ℕ := Finset.univ.image u_pref
        let A : Finset ℕ := A_all.erase 1
        have h1_mem : 1 ∈ A_all := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hu0⟩
        have hins_A : insert 1 A = A_all := Finset.insert_erase h1_mem
        have hAall_card : A_all.card = i + 1 := by
          rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
        have hAcard : A.card = i := by
          have hc := Finset.card_erase_of_mem h1_mem
          change A.card = A_all.card - 1 at hc; rw [hc, hAall_card]; rfl
        have hAsub : A ⊆ Finset.Icc 2 n := fun z hz ↦ by
          obtain ⟨hne1_z, hz_img⟩ := Finset.mem_erase.mp hz
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz_img
          have hb := entry_bounds_ms hms (Fin.castAdd (b + 1) t)
          rw [max_eq_left hn] at hb; have : 1 ≤ u_pref t := hb.1
          exact Finset.mem_Icc.mpr ⟨by omega, hb.2⟩
        have hu_strict : StrictMono u_pref := hu_mono.strictMono_of_injective hu_inj
        have hinsA_card : (insert 1 A).card = i + 1 := by
          rw [Finset.card_insert_of_notMem (Finset.notMem_erase 1 A_all), hAcard]
        have hu_eq_emb : u_pref = fun t ↦ (insert 1 A).orderEmbOfFin hinsA_card t := by
          have hrange : Set.range (OrderEmbedding.ofStrictMono u_pref hu_strict) =
              Set.range ((insert 1 A).orderEmbOfFin hinsA_card) := by
            rw [Finset.range_orderEmbOfFin, hins_A]; ext z; simp [A_all]
          exact funext fun t ↦ DFunLike.congr_fun
            ((OrderEmbedding.ofStrictMono u_pref hu_strict).eq_of_range_eq hrange) t
        have hms_u : wordMultiset u_pref = (insert 1 A).val :=
          hu_eq_emb ▸ wordMultiset_orderEmbOfFin hinsA_card
        have hms_split : wordMultiset u_pref + wordMultiset v_suf =
            (Finset.Icc 1 n).val + oneMultiset r := by rw [← wordMultiset_append, happ, hms]
        have hms_v : wordMultiset v_suf =
            (insert 1 ((Finset.Icc 2 n) \ A)).val + oneMultiset (r - 1) :=
          add_left_cancel (hms_u ▸ hms_split.trans (add_insert_sdiff_oneMultiset hn hr hAsub).symm)
        have hv_mem_B : ∀ s : Fin (b + 1), v_suf s ∈ insert 1 ((Finset.Icc 2 n) \ A) := fun s ↦ by
          have hm_s : v_suf s ∈ (insert 1 ((Finset.Icc 2 n) \ A)).val + oneMultiset (r - 1) :=
            hms_v ▸ mem_wordMultiset.mpr ⟨s, rfl⟩
          rcases Multiset.mem_add.mp hm_s with hB | hone
          · exact Finset.mem_val.mp hB
          · obtain ⟨_, heq⟩ := mem_oneMultiset.mp hone; rw [heq]; exact Finset.mem_insert_self 1 _
        have hBcard := card_insert_sdiff_Icc hn hAsub hAcard
        let g := finsetOrderMap hBcard hCcard
        let u_out : Fin (b + 1) → ℕ := g ∘ v_suf
        have hg_mono : StrictMonoOn g (Set.range v_suf) :=
          (finsetOrderMap_strictMonoOn hBcard hCcard).mono fun _ ⟨s, hs⟩ ↦
            hs ▸ Finset.mem_coe.mpr (hv_mem_B s)
        have hv_flat : IsFlattened v_suf :=
          isFlattened_right_of_append_of_lt hlt_uv (happ.symm ▸ hwflat)
        have hv_run : runCount v_suf = k - 1 := by
          have hrc := runCount_append_of_lt hlt_uv
          rw [happ, hwrun, (runCount_eq_one_iff_monotone (Nat.succ_pos i) u_pref).mpr hu_mono]
            at hrc; omega
        have hg1 : g 1 = 1 := finsetOrderMap_one hBcard hCcard (by omega)
          (Finset.mem_insert_self 1 _) (fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hs
            · exact le_rfl
            · have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hs).1).1; omega)
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (fun _ hx ↦ (Finset.mem_Icc.mp hx).1)
        have hms_u_out : wordMultiset u_out =
            (Finset.Icc 1 (n - i)).val + oneMultiset (r - 1) := by
          rw [wordMultiset_def, ← Multiset.map_map, ← wordMultiset_def, hms_v, Multiset.map_add,
            finsetOrderMap_val hBcard hCcard, oneMultiset_def, Multiset.map_replicate, hg1,
            ← oneMultiset_def]
        refine ⟨(A, u_out), Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩,
           mem_flatWordsCast.mpr ⟨hms_u_out,
             (isFlattened_comp_strictMonoOn hg_mono).mpr hv_flat,
             (runCount_comp_strictMonoOn hg_mono).trans hv_run⟩⟩, ?_⟩
        dsimp only
        have hv_rec : finsetOrderMap hCcard hBcard ∘ u_out = v_suf :=
          funext fun s ↦ finsetOrderMap_symm hBcard hCcard (hv_mem_B s)
        rw [← hu_eq_emb, hv_rec, happ]

end BinomialRecurrence

/-! ### First-run recurrence and Erratum #4 counterexample -/

/-- Concrete evaluation $f(\mathbf{1}_2; 4, 3) = 18$. -/
theorem flatInsCountRuns_oneMultiset_two_four_three :
    flatInsCountRuns (oneMultiset 2) 4 3 = 18 := by
  rw [flatInsCountRuns_oneMultiset_eq_rkBellCount 2 3 2, rkBellCount_two_three_two]

/-- Counterexample at $(n, r, k) = (4, 2, 3)$ showing that $f(\mathbf{1}_2; 4, 3) = 18$, whereas
evaluating the formula with `flattenedPermCount m (k - 1)` instead of
`flattenedPermCount (m - 1) (k - 1)` in the second sum gives $20$. -/
theorem flatInsCountRuns_oneMultiset_ne_paper_rOnesRecurs_rhs :
    flatInsCountRuns (oneMultiset 2) 4 3 ≠
      ∑ m ∈ Finset.Icc 1 (4 - 1), ∑ i ∈ Finset.Icc 1 2,
          Nat.choose (4 - 1) (m - 1) * flatInsCountRuns (oneMultiset (2 - i)) m (3 - 1) +
        ∑ m ∈ Finset.Icc 1 (4 - 1),
          (Nat.choose (4 - 1) (m - 1) - 1) * flattenedPermCount m (3 - 1) := by
  have hrhs : (∑ m ∈ Finset.Icc 1 (4 - 1), ∑ i ∈ Finset.Icc 1 2,
        Nat.choose (4 - 1) (m - 1) * flatInsCountRuns (oneMultiset (2 - i)) m (3 - 1) +
      ∑ m ∈ Finset.Icc 1 (4 - 1),
        (Nat.choose (4 - 1) (m - 1) - 1) * flattenedPermCount m (3 - 1)) = 20 := by
    have hIcc3 : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc3, hIcc2]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    have h11 : flatInsCountRuns (oneMultiset 1) 1 2 = 0 := by
      rw [oneMultiset_one, flatInsCountRuns_singleton_one_two_eq_eulerianNumber]; decide
    have h12 : flatInsCountRuns (oneMultiset 1) 2 2 = 1 := by
      rw [oneMultiset_one, flatInsCountRuns_singleton_one_two_eq_eulerianNumber]; decide
    have h13 : flatInsCountRuns (oneMultiset 1) 3 2 = 4 := by
      rw [oneMultiset_one, flatInsCountRuns_singleton_one_two_eq_eulerianNumber]; decide
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, show 4 - 1 = 3 by rfl,
      flatInsCountRuns_zero_eq_flattenedPermCount, h11, h12, h13,
      show flattenedPermCount 1 2 = 0 from flattenedPermCount_eq_zero_of_lt (by decide),
      flattenedPermCount_two_two, flattenedPermCount_three_two]
    decide
  rw [flatInsCountRuns_oneMultiset_two_four_three, hrhs]; decide

/-- Repaired first-run recurrence for $\mathbf{1}_r$-insertion flattened parking functions: for all
`1 ≤ n`, `2 ≤ k`, and all `r : ℕ`,
$f(\mathbf{1}_r; n, k) = \sum_{m = 1}^{n - 1} \sum_{i = 1}^{r} \binom{n - 1}{m - 1}
f(\mathbf{1}_{r - i}; m, k - 1) + \sum_{m = 1}^{n - 1} \bigl(\binom{n - 1}{m - 1} - 1\bigr)
f_{m - 1, k - 1}$. -/
theorem flatInsCountRuns_oneMultiset_rec_firstRun {n r k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    flatInsCountRuns (oneMultiset r) n k =
      ∑ m ∈ Finset.Icc 1 (n - 1), ∑ i ∈ Finset.Icc 1 r,
          Nat.choose (n - 1) (m - 1) * flatInsCountRuns (oneMultiset (r - i)) m (k - 1) +
        ∑ m ∈ Finset.Icc 1 (n - 1),
          (Nat.choose (n - 1) (m - 1) - 1) * flattenedPermCount (m - 1) (k - 1) := by
  induction r with
  | zero =>
    have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    simp only [hIcc0, Finset.sum_empty, Finset.sum_const_zero, zero_add,
      flatInsCountRuns_zero_eq_flattenedPermCount]
    by_cases hkn : k < n
    · rw [flattenedPermCount_rec_firstRun hk hkn]
      have hsplit : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, Nat.choose_zero_right, Nat.sub_self,
        zero_mul, zero_add]
      refine Finset.sum_bij (fun m _ ↦ m + 1)
        (fun m hm ↦ by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
                       exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun m' hm' ↦ by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm'
                         exact ⟨m' - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun m _ ↦ by rw [Nat.add_sub_cancel])
    · rw [flattenedPermCount_eq_zero_of_two_mul_sub_one_gt (by omega)]; symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
      rw [flattenedPermCount_eq_zero_of_lt (by omega), mul_zero]
  | succ r ih =>
    rw [flatInsCountRuns_oneMultiset_rec_binom hn (Nat.succ_pos r) (by omega),
      Nat.succ_sub_one, ih]
    have hreindex : (∑ j ∈ Finset.Icc 1 (n - 1),
        Nat.choose (n - 1) j * flatInsCountRuns (oneMultiset r) (n - j) (k - 1)) =
        ∑ m ∈ Finset.Icc 1 (n - 1),
          Nat.choose (n - 1) (m - 1) * flatInsCountRuns (oneMultiset r) m (k - 1) :=
      Finset.sum_bij (fun j _ ↦ n - j)
        (fun j hj ↦ by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
                       exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun j₁ hj₁ j₂ hj₂ _ ↦ by
          have := (Finset.mem_Icc.mp hj₁).2; have := (Finset.mem_Icc.mp hj₂).2; omega)
        (fun m hm ↦ by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
                       exact ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
          rw [show n - j - 1 = (n - 1) - j by omega, ← Nat.choose_symm h2])
    rw [hreindex]
    have hcomb : ∀ m ∈ Finset.Icc 1 (n - 1),
        (∑ i ∈ Finset.Icc 1 (r + 1),
          Nat.choose (n - 1) (m - 1) * flatInsCountRuns (oneMultiset (r + 1 - i)) m (k - 1)) =
        Nat.choose (n - 1) (m - 1) * flatInsCountRuns (oneMultiset r) m (k - 1) +
          ∑ i ∈ Finset.Icc 1 r,
            Nat.choose (n - 1) (m - 1) * flatInsCountRuns (oneMultiset (r - i)) m (k - 1) := by
      intro m _
      have hsplit : Finset.Icc 1 (r + 1) = insert 1 (Finset.Icc 2 (r + 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.add_sub_cancel]
      congr 1
      exact Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
                       exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ hi₁ i₂ hi₂ _ ↦ by
          have := (Finset.mem_Icc.mp hi₁).1; have := (Finset.mem_Icc.mp hi₂).1; omega)
        (fun j hj ↦ by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
                       exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ by have := (Finset.mem_Icc.mp hi).1; rw [show r + 1 - i = r - (i - 1) by omega])
    rw [Finset.sum_congr rfl hcomb, Finset.sum_add_distrib]; omega

end

end Papers.arxiv_2210_14206
