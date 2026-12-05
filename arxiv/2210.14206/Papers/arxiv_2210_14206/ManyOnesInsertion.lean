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

public import Papers.arxiv_2210_14206.ManyOnesRecurrence

import Papers.arxiv_2210_14206.WordOps

/-!
# Section 4.2: Max-Entry Subword Partition and Three-Term Recurrence

This module formalizes the max-entry 4-subset partition, the counterexample word `11312` for
Erratum #5, and the constructive three-term recurrence for $\mathbf{1}_r$-insertion flattened
parking functions from Section 4.2 of Elder, Harris, Markman, Tahir, and Verga,
*On Flattened Parking Functions* (`arXiv:2210.14206`), using standard Lean axioms.

## Main declarations

* `mem_flatInsertionPFOfRuns_11312`, `containsSubword3_11312`, `not_paper_Rdisjointunion_11312`,
  `maxEndSubset`, `maxBetweenOnesSubset`, `maxAscentSubset`, `maxDescentSubset`,
  `disjoint_maxSubsets`, `union_maxSubsets_eq_flatInsertionPFOfRuns`: counterexample word
  $11312$ and repaired 4-subset partition.
* `card_maxEnd_union_maxDescent`, `card_maxAscentSubset`, `card_maxBetweenOnesSubset`,
  `flatInsCountRuns_oneMultiset_succ_rec`: constructive enumerations
  and the three-term recurrence for $f(\mathbf{1}_r; n + 1, k)$.

## Source correspondence

* `main.tex`: Section 4.2, lines 853–955.

## Formalization Notes

* **Erratum #5 (`\label{prop:Rdisjointunion}`, `main.tex` lines 866–877)**:
  Case (2) tests containment of the contiguous subword $1(n + 1)1$ rather than prefix $1(n + 1)1$
  when $r \ge 2$ (witnessed by $11312 \in \mathrm{flat}_2(\mathcal{PF}_3(\mathbf{1}_2))$).
-/

namespace Papers.arxiv_2210_14206

public section

/-! ### Max-entry 4-subset partition, counterexample `11312`, and three-term recurrence -/

section MaxEntryPartition

/-- The word `11312` belongs to $\mathrm{flat}_2(\mathcal{PF}_3(\mathbf{1}_2))$. -/
theorem mem_flatInsertionPFOfRuns_11312 :
    (![1, 1, 3, 1, 2] : Fin (3 + (oneMultiset 2).card) → ℕ) ∈
      flatInsertionPFOfRuns 3 (oneMultiset 2) 2 := by
  have hms : wordMultiset (![1, 1, 3, 1, 2] : Fin 5 → ℕ) =
      (Finset.Icc 1 3).val + oneMultiset 2 := by decide
  have hf : IsFlattened (![1, 1, 3, 1, 2] : Fin 5 → ℕ) := by decide
  have hr : runCount (![1, 1, 3, 1, 2] : Fin 5 → ℕ) = 2 := by decide
  exact mem_flatInsertionPFOfRuns.mpr
    ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms, hf, hr⟩

/-- The word `11312` contains the contiguous subword `131` at index `1`. -/
theorem containsSubword3_11312 :
    ContainsSubword3 (![1, 1, 3, 1, 2] : Fin (3 + (oneMultiset 2).card) → ℕ) 1 3 1 :=
  ⟨⟨1, by decide⟩, by decide, rfl, rfl, rfl⟩

/-- Counterexample word `11312` for $(n, r, k) = (2, 2, 2)$: it neither ends with `3`, nor begins
with `131`, nor contains any contiguous subword `a3b` with `a < b` or `b < a`. -/
theorem not_paper_Rdisjointunion_11312 :
    let w : Fin (3 + (oneMultiset 2).card) → ℕ := ![1, 1, 3, 1, 2]
    ¬ EndsWith w 3 ∧
      ¬ BeginsWith3 w 1 3 1 ∧
      ¬ (∃ a b, a < b ∧ ContainsSubword3 w a 3 b) ∧
      ¬ (∃ a b, b < a ∧ ContainsSubword3 w a 3 b) := by
  dsimp only
  have he : ¬ EndsWith (![1, 1, 3, 1, 2] : Fin 5 → ℕ) 3 := by decide
  have hb : ¬ BeginsWith3 (![1, 1, 3, 1, 2] : Fin 5 → ℕ) 1 3 1 := by decide
  have hsub : ∀ {a b : ℕ},
      ContainsSubword3 (![1, 1, 3, 1, 2] : Fin 5 → ℕ) a 3 b → a = 1 ∧ b = 1 := by
    rintro a b ⟨⟨k, hk⟩, hi, rfl, h3, rfl⟩
    dsimp only at hi
    rcases k with _ | _ | _ | k
    · rw [show (⟨0 + 1, _⟩ : Fin 5) = 1 from rfl] at h3; cases h3
    · exact ⟨rfl, rfl⟩
    · rw [show (⟨2 + 1, _⟩ : Fin 5) = 3 from rfl] at h3; cases h3
    · omega
  refine ⟨he, hb, ?_, ?_⟩
  · rintro ⟨a, b, hlt, hc⟩; obtain ⟨rfl, rfl⟩ := hsub hc; omega
  · rintro ⟨a, b, hlt, hc⟩; obtain ⟨rfl, rfl⟩ := hsub hc; omega

/-- Subset of $\mathrm{flat}_k(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$ consisting of words ending with
`n + 1`. -/
def maxEndSubset (n r k : ℕ) : Finset (Fin (n + 1 + (oneMultiset r).card) → ℕ) :=
  (flatInsertionPFOfRuns (n + 1) (oneMultiset r) k).filter fun w ↦ EndsWith w (n + 1)

/-- Subset of $\mathrm{flat}_k(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$ consisting of words containing
the contiguous subword `1 (n + 1) 1`. -/
def maxBetweenOnesSubset (n r k : ℕ) : Finset (Fin (n + 1 + (oneMultiset r).card) → ℕ) :=
  (flatInsertionPFOfRuns (n + 1) (oneMultiset r) k).filter fun w ↦ ContainsSubword3 w 1 (n + 1) 1

/-- Subset of $\mathrm{flat}_k(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$ consisting of words containing
a contiguous subword `a (n + 1) b` with `a < b`. -/
noncomputable def maxAscentSubset (n r k : ℕ) : Finset (Fin (n + 1 + (oneMultiset r).card) → ℕ) :=
  @Finset.filter _ (fun w ↦ ∃ a b, a < b ∧ ContainsSubword3 w a (n + 1) b)
    (Classical.decPred _) (flatInsertionPFOfRuns (n + 1) (oneMultiset r) k)

/-- Subset of $\mathrm{flat}_k(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$ consisting of words containing
a contiguous subword `a (n + 1) b` with `b < a`. -/
noncomputable def maxDescentSubset (n r k : ℕ) :
    Finset (Fin (n + 1 + (oneMultiset r).card) → ℕ) :=
  @Finset.filter _ (fun w ↦ ∃ a b, b < a ∧ ContainsSubword3 w a (n + 1) b)
    (Classical.decPred _) (flatInsertionPFOfRuns (n + 1) (oneMultiset r) k)

theorem maxEndSubset_def (n r k : ℕ) :
    maxEndSubset n r k =
      (flatInsertionPFOfRuns (n + 1) (oneMultiset r) k).filter fun w ↦ EndsWith w (n + 1) := by rfl

theorem maxBetweenOnesSubset_def (n r k : ℕ) :
    maxBetweenOnesSubset n r k =
      (flatInsertionPFOfRuns (n + 1) (oneMultiset r) k).filter fun w ↦
        ContainsSubword3 w 1 (n + 1) 1 := by rfl

theorem maxAscentSubset_def (n r k : ℕ) :
    maxAscentSubset n r k =
      @Finset.filter _ (fun w ↦ ∃ a b, a < b ∧ ContainsSubword3 w a (n + 1) b)
        (Classical.decPred _) (flatInsertionPFOfRuns (n + 1) (oneMultiset r) k) := by rfl

theorem maxDescentSubset_def (n r k : ℕ) :
    maxDescentSubset n r k =
      @Finset.filter _ (fun w ↦ ∃ a b, b < a ∧ ContainsSubword3 w a (n + 1) b)
        (Classical.decPred _) (flatInsertionPFOfRuns (n + 1) (oneMultiset r) k) := by rfl

@[simp, grind =]
theorem mem_maxEndSubset {n r k : ℕ} {w : Fin (n + 1 + (oneMultiset r).card) → ℕ} :
    w ∈ maxEndSubset n r k ↔
      w ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset r) k ∧ EndsWith w (n + 1) := by
  simp [maxEndSubset_def]

@[simp, grind =]
theorem mem_maxBetweenOnesSubset {n r k : ℕ} {w : Fin (n + 1 + (oneMultiset r).card) → ℕ} :
    w ∈ maxBetweenOnesSubset n r k ↔
      w ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset r) k ∧ ContainsSubword3 w 1 (n + 1) 1 := by
  simp [maxBetweenOnesSubset_def]

@[simp, grind =]
theorem mem_maxAscentSubset {n r k : ℕ} {w : Fin (n + 1 + (oneMultiset r).card) → ℕ} :
    w ∈ maxAscentSubset n r k ↔
      w ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset r) k ∧
        ∃ a b, a < b ∧ ContainsSubword3 w a (n + 1) b := by
  simp [maxAscentSubset_def]

@[simp, grind =]
theorem mem_maxDescentSubset {n r k : ℕ} {w : Fin (n + 1 + (oneMultiset r).card) → ℕ} :
    w ∈ maxDescentSubset n r k ↔
      w ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset r) k ∧
        ∃ a b, b < a ∧ ContainsSubword3 w a (n + 1) b := by
  simp [maxDescentSubset_def]

private lemma exists_max_pos_ms {m n r : ℕ} (hn : 1 ≤ n) (hm : 0 < m) {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 (n + 1)).val + oneMultiset r) (hflat : IsFlattened w) :
    ∃ p : Fin m, w p = n + 1 ∧ 0 < p.1 ∧ ∀ j, w j = n + 1 → j = p := by
  have hmem : n + 1 ∈ wordMultiset w := by
    rw [hms, Multiset.mem_add]
    exact Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  obtain ⟨p, hp⟩ := mem_wordMultiset.mp hmem
  have hp0 : 0 < p.1 := by
    by_contra hpz
    obtain ⟨m', hm'⟩ : ∃ m', m' + 1 = m := ⟨m - 1, by omega⟩
    have hw0 : (w ∘ Fin.cast hm') 0 = 1 :=
      apply_zero_eq_one_ms ((wordMultiset_comp_cast_eq hm' w).trans hms)
        ((isFlattened_comp_cast hm' w).mpr hflat)
    have hp1 : w p = 1 := (congrArg w (Fin.ext (Nat.eq_zero_of_not_pos hpz))).trans hw0
    omega
  exact ⟨p, hp, hp0, fun j hj ↦ eq_of_apply_eq_of_two_le_ms hms (by omega) (hj.trans hp.symm)⟩

private lemma exists_max_of_runs {n r k : ℕ} (hn : 1 ≤ n)
    {w : Fin (n + 1 + (oneMultiset r).card) → ℕ}
    (hw : w ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset r) k) :
    ∃ p, w p = n + 1 ∧ 0 < p.1 ∧ ∀ j, w j = n + 1 → j = p :=
  exists_max_pos_ms hn (by omega)
    (mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPFOfRuns.mp hw).1)
    (mem_flatInsertionPFOfRuns.mp hw).2.1

private lemma subword3_max_eq {m n a b : ℕ} {w : Fin m → ℕ} {p : Fin m} (hp0 : 0 < p.1)
    (huniq : ∀ j, w j = n + 1 → j = p) (hc : ContainsSubword3 w a (n + 1) b) :
    ∃ hlt : p.1 + 1 < m, a = w ⟨p.1 - 1, by omega⟩ ∧ b = w ⟨p.1 + 1, hlt⟩ := by
  obtain ⟨i, hi, rfl, hm, rfl⟩ := hc
  have hip : i.1 + 1 = p.1 := congrArg Fin.val (huniq _ hm)
  exact ⟨by omega, congrArg w (Fin.ext (by dsimp only; omega)),
    congrArg w (Fin.ext (by dsimp only; omega))⟩

private lemma endsWith_max_eq {m n : ℕ} {w : Fin m → ℕ} {p : Fin m}
    (huniq : ∀ j, w j = n + 1 → j = p) (he : EndsWith w (n + 1)) : p.1 = m - 1 :=
  (congrArg Fin.val (huniq _ he.2)).symm

/-- For `1 ≤ n`, the four max-entry subsets of $\mathrm{flat}_k(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$
are pairwise disjoint. -/
theorem disjoint_maxSubsets {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) :
    Disjoint (maxEndSubset n r k) (maxBetweenOnesSubset n r k) ∧
      Disjoint (maxEndSubset n r k) (maxAscentSubset n r k) ∧
      Disjoint (maxEndSubset n r k) (maxDescentSubset n r k) ∧
      Disjoint (maxBetweenOnesSubset n r k) (maxAscentSubset n r k) ∧
      Disjoint (maxBetweenOnesSubset n r k) (maxDescentSubset n r k) ∧
      Disjoint (maxAscentSubset n r k) (maxDescentSubset n r k) := by
  have hend_sub : ∀ {w a b}, w ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset r) k →
      EndsWith w (n + 1) → ContainsSubword3 w a (n + 1) b → False := fun hw he hc ↦ by
    obtain ⟨p, _, hp0, huniq⟩ := exists_max_of_runs hn hw
    have := endsWith_max_eq huniq he; obtain ⟨hlt, _⟩ := subword3_max_eq hp0 huniq hc; omega
  have hsub_eq : ∀ {w a₁ b₁ a₂ b₂}, w ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset r) k →
      ContainsSubword3 w a₁ (n + 1) b₁ → ContainsSubword3 w a₂ (n + 1) b₂ →
      a₁ = a₂ ∧ b₁ = b₂ := fun hw hc₁ hc₂ ↦ by
    obtain ⟨p, _, hp0, huniq⟩ := exists_max_of_runs hn hw
    obtain ⟨_, rfl, rfl⟩ := subword3_max_eq hp0 huniq hc₁
    obtain ⟨_, h1, h2⟩ := subword3_max_eq hp0 huniq hc₂; exact ⟨h1.symm, h2.symm⟩
  refine ⟨Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hend_sub (mem_maxEndSubset.mp hw₁).1 (mem_maxEndSubset.mp hw₁).2
        (mem_maxBetweenOnesSubset.mp hw₂).2,
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      obtain ⟨_, _, _, _, hc⟩ := mem_maxAscentSubset.mp hw₂
      exact hend_sub (mem_maxEndSubset.mp hw₁).1 (mem_maxEndSubset.mp hw₁).2 hc,
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      obtain ⟨_, _, _, _, hc⟩ := mem_maxDescentSubset.mp hw₂
      exact hend_sub (mem_maxEndSubset.mp hw₁).1 (mem_maxEndSubset.mp hw₁).2 hc,
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      obtain ⟨hw, hc₁⟩ := mem_maxBetweenOnesSubset.mp hw₁
      obtain ⟨_, a, b, hab, hc₂⟩ := mem_maxAscentSubset.mp hw₂
      obtain ⟨ha, hb⟩ := hsub_eq hw hc₁ hc₂; omega,
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      obtain ⟨hw, hc₁⟩ := mem_maxBetweenOnesSubset.mp hw₁
      obtain ⟨_, a, b, hba, hc₂⟩ := mem_maxDescentSubset.mp hw₂
      obtain ⟨ha, hb⟩ := hsub_eq hw hc₁ hc₂; omega,
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      obtain ⟨hw, a₁, b₁, hlt₁, hc₁⟩ := mem_maxAscentSubset.mp hw₁
      obtain ⟨_, a₂, b₂, hlt₂, hc₂⟩ := mem_maxDescentSubset.mp hw₂
      obtain ⟨rfl, rfl⟩ := hsub_eq hw hc₁ hc₂; omega⟩

/-- Repaired four-subset decomposition of $\mathrm{flat}_k(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$ for
`1 ≤ n`. -/
theorem union_maxSubsets_eq_flatInsertionPFOfRuns {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) :
    maxEndSubset n r k ∪ maxBetweenOnesSubset n r k ∪
        maxAscentSubset n r k ∪ maxDescentSubset n r k =
      flatInsertionPFOfRuns (n + 1) (oneMultiset r) k := by
  refine Finset.Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · simp only [Finset.mem_union, mem_maxEndSubset, mem_maxBetweenOnesSubset, mem_maxAscentSubset,
      mem_maxDescentSubset] at hw
    rcases hw with (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · have hms :=
      mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPFOfRuns.mp hw).1
    obtain ⟨p, hp, hp0, _⟩ := exists_max_of_runs hn hw
    simp only [Finset.mem_union, mem_maxEndSubset, mem_maxBetweenOnesSubset, mem_maxAscentSubset,
      mem_maxDescentSubset]
    by_cases hlast : p.1 + 1 = n + 1 + (oneMultiset r).card
    · left; left; left; refine ⟨hw, by omega, ?_⟩
      convert hp using 2; exact Fin.ext (by dsimp only; omega)
    · have hlt : p.1 + 1 < n + 1 + (oneMultiset r).card := by have := p.isLt; omega
      let i₀ : Fin (n + 1 + (oneMultiset r).card) := ⟨p.1 - 1, by omega⟩
      let i₂ : Fin (n + 1 + (oneMultiset r).card) := ⟨p.1 + 1, hlt⟩
      have hc : ContainsSubword3 w (w i₀) (n + 1) (w i₂) :=
        ⟨i₀, by dsimp only [i₀]; omega, rfl, by
          convert hp using 2; exact Fin.ext (by dsimp only [i₀]; omega),
         congrArg w (Fin.ext (by dsimp only [i₀, i₂]; omega))⟩
      rcases lt_trichotomy (w i₀) (w i₂) with hab | heq | hba
      · left; right; exact ⟨hw, w i₀, w i₂, hab, hc⟩
      · left; left; right
        have h1 : w i₀ = 1 := by
          have := (entry_bounds_ms hms i₀).1; by_contra hne1
          have hidx := eq_of_apply_eq_of_two_le_ms hms (by omega) heq
          have := congrArg Fin.val hidx; dsimp only [i₀, i₂] at this; omega
        rw [h1, ← heq, h1] at hc; exact ⟨hw, hc⟩
      · right; exact ⟨hw, w i₀, w i₂, hba, hc⟩

private lemma cons_max_Icc_val (n : ℕ) :
    (n + 1) ::ₘ (Finset.Icc 1 n).val = (Finset.Icc 1 (n + 1)).val := by
  have heq : insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← heq, Finset.insert_val_of_notMem (by simp)]

/-! #### Enumeration of `maxEndSubset ∪ maxDescentSubset` -/

private def lastOfRunIndex {m : ℕ} (u : Fin (m + 1) → ℕ) (idx : ℕ) : Fin (m + 1) :=
  if h : (Finset.univ.filter fun t ↦ runIndex u t = idx).Nonempty then
    (Finset.univ.filter fun t ↦ runIndex u t = idx).max' h
  else 0

private lemma lastOfRunIndex_eq_of_isMax {m : ℕ} {u : Fin (m + 1) → ℕ} {idx : ℕ} {q : Fin (m + 1)}
    (hq : runIndex u q = idx) (hmax : ∀ t, runIndex u t = idx → t ≤ q) :
    lastOfRunIndex u idx = q := by
  have hne : (Finset.univ.filter fun t ↦ runIndex u t = idx).Nonempty :=
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  simp only [lastOfRunIndex, hne, ↓reduceDIte]
  exact le_antisymm (Finset.max'_le _ _ _ fun t ht ↦ hmax t (Finset.mem_filter.mp ht).2)
    (Finset.le_max' _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩))

private lemma runIndex_lastOfRunIndex {m : ℕ} {u : Fin (m + 1) → ℕ} {idx : ℕ}
    (h1 : 1 ≤ idx) (hle : idx ≤ runCount u) :
    runIndex u (lastOfRunIndex u idx) = idx ∧
      ∀ t, runIndex u t = idx → t ≤ lastOfRunIndex u idx := by
  obtain ⟨t₀, ht₀⟩ := exists_runIndex_eq u h1 hle
  have hne : (Finset.univ.filter fun t ↦ runIndex u t = idx).Nonempty :=
    ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  simp only [lastOfRunIndex, hne, ↓reduceDIte]
  exact ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hne)).2,
    fun t ht ↦ Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩

/-- Inserting `n + 1` at the end of each of the `k` runs bijects with the union of words ending in
`n + 1` and words containing `a (n + 1) b` with `b < a`: for `1 ≤ n`,
$|\text{case (1)} \cup \text{case (4)}| = k \cdot f(\mathbf{1}_r; n, k)$. -/
theorem card_maxEnd_union_maxDescent {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) :
    (maxEndSubset n r k ∪ maxDescentSubset n r k).card =
      k * flatInsCountRuns (oneMultiset r) n k := by
  classical
  let m := n + r - 1
  have hm1 : m + 1 = n + (oneMultiset r).card := by rw [card_oneMultiset]; dsimp [m]; omega
  have hm2 : m + 2 = n + 1 + (oneMultiset r).card := by rw [card_oneMultiset]; dsimp [m]; omega
  have hunion_eq : maxEndSubset n r k ∪ maxDescentSubset n r k =
      (flatInsertionPFOfRuns (n + 1) (oneMultiset r) k).filter fun w ↦
        EndsWith w (n + 1) ∨ ∃ a b, b < a ∧ ContainsSubword3 w a (n + 1) b := by
    ext w; simp [mem_maxEndSubset, mem_maxDescentSubset, and_or_left]
  rw [hunion_eq, card_filter_flatWordsCast hm2 _
    (fun w ↦ EndsWith w (n + 1) ∨ ∃ a b, b < a ∧ ContainsSubword3 w a (n + 1) b)
    (fun w ↦ by simp only [endsWith_comp_cast, containsSubword3_comp_cast]),
    show k * flatInsCountRuns (oneMultiset r) n k =
      ((Finset.univ : Finset (Fin k)) ×ˢ flatWordsCast n r k (m + 1) hm1).card by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_flatWordsCast]]
  symm
  refine Finset.card_bij
    (fun p _ ↦ insertAt (lastOfRunIndex p.2 (p.1.1 + 1)).succ (n + 1) p.2)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun w hw ↦ ?_)
  · obtain ⟨_, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hms, huflat, hurun⟩ := mem_flatWordsCast.mp hp2
    have hult : ∀ t, p.2 t < n + 1 := fun t ↦ by
      have hb := entry_bounds_ms hms t; rw [max_eq_left hn] at hb; omega
    let q := lastOfRunIndex p.2 (p.1.1 + 1)
    obtain ⟨hq_ri, hq_max⟩ := runIndex_lastOfRunIndex (u := p.2) (Nat.succ_pos p.1.1) (by omega)
    have hend : q.1 + 1 = m + 1 ∨ ∃ h : q.1 + 1 < m + 1, p.2 ⟨q.1 + 1, h⟩ < p.2 q := by
      by_cases hlast : q.1 + 1 = m + 1
      · exact Or.inl hlast
      · right
        have hlt : q.1 + 1 < m + 1 := by have := q.isLt; omega
        refine ⟨hlt, ?_⟩
        let t₀ : Fin m := ⟨q.1, by omega⟩
        have hcs : t₀.castSucc = q := Fin.ext rfl
        have hsc : t₀.succ = ⟨q.1 + 1, hlt⟩ := Fin.ext rfl
        rw [← hsc, ← hcs, ← isRunStart_succ_iff]; by_contra hnr
        have hstep := runIndex_succ p.2 t₀
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnr), hcs, hq_ri] at hstep
        have hle := hq_max t₀.succ hstep
        rw [hsc, Fin.le_def] at hle; change q.1 + 1 ≤ q.1 at hle; omega
    have hms_ins : wordMultiset (insertAt q.succ (n + 1) p.2) =
        (Finset.Icc 1 (n + 1)).val + oneMultiset r := by
      rw [wordMultiset_insertAt, hms, ← Multiset.cons_add, cons_max_Icc_val]
    refine Finset.mem_filter.mpr ⟨mem_flatWordsCast.mpr ⟨hms_ins,
      (isFlattened_insertAt_succ_of_endRun hult hend).mpr huflat,
      (runCount_insertAt_succ_of_endRun hult hend).trans hurun⟩, ?_⟩
    rcases hend with hlast | ⟨hlt, hwlt⟩
    · exact Or.inl ⟨Nat.succ_pos _, by
        rw [show (⟨m + 2 - 1, _⟩ : Fin (m + 2)) = q.succ from Fin.ext (by simp; omega),
          insertAt_apply_same]⟩
    · have hi_lt : q.castSucc.1 + 2 < m + 2 := by simp; omega
      refine Or.inr ⟨p.2 q, p.2 ⟨q.1 + 1, hlt⟩, hwlt, q.castSucc, hi_lt,
        insertAt_apply_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self q.1)) _ _, ?_, ?_⟩
      · rw [show (⟨q.castSucc.1 + 1, _⟩ : Fin (m + 2)) = q.succ from Fin.ext rfl,
          insertAt_apply_same]
      · rw [insertAt_apply_of_gt (Fin.lt_def.mpr (by simp) : q.succ < ⟨q.castSucc.1 + 2, hi_lt⟩)]
        exact congrArg p.2 (Fin.ext (by simp))
  · obtain ⟨_, hp1_2⟩ := Finset.mem_product.mp hp₁
    obtain ⟨_, hp2_2⟩ := Finset.mem_product.mp hp₂
    let q₁ := lastOfRunIndex p₁.2 (p₁.1.1 + 1)
    let q₂ := lastOfRunIndex p₂.2 (p₂.1.1 + 1)
    have hq_eq : q₁ = q₂ := by
      have hv := congrFun heq q₁.succ
      change insertAt q₁.succ (n + 1) p₁.2 q₁.succ = insertAt q₂.succ (n + 1) p₂.2 q₁.succ at hv
      rw [insertAt_apply_same] at hv
      rcases Fin.eq_self_or_eq_succAbove q₂.succ q₁.succ with hsame | ⟨j, hj⟩
      · exact Fin.succ_injective _ hsame
      · rw [hj, insertAt_apply_succAbove] at hv
        have hb := entry_bounds_ms (mem_flatWordsCast.mp hp2_2).1 j
        rw [max_eq_left hn] at hb; omega
    change insertAt q₁.succ (n + 1) p₁.2 = insertAt q₂.succ (n + 1) p₂.2 at heq
    have hu_eq : p₁.2 = p₂.2 := (insertAt_inj.mp (hq_eq ▸ heq)).2
    rcases p₁ with ⟨j₁, u₁⟩; rcases p₂ with ⟨j₂, u₂⟩
    dsimp only [q₁, q₂] at hu_eq hq_eq; subst hu_eq
    obtain ⟨_, _, hurun⟩ := mem_flatWordsCast.mp hp1_2
    have hri₁ := (runIndex_lastOfRunIndex (u := u₁) (Nat.succ_pos j₁.1)
      (by rw [hurun]; exact j₁.isLt)).1
    have hri₂ := (runIndex_lastOfRunIndex (u := u₁) (Nat.succ_pos j₂.1)
      (by rw [hurun]; exact j₂.isLt)).1
    exact Prod.ext (Fin.ext (Nat.succ.inj (hri₁.symm.trans (hq_eq ▸ hri₂)))) rfl
  · obtain ⟨hw_mem, hcond⟩ := Finset.mem_filter.mp hw
    obtain ⟨hms, hwflat, hwrun⟩ := mem_flatWordsCast.mp hw_mem
    obtain ⟨p, hp, hp0, huniq⟩ := exists_max_pos_ms hn (Nat.succ_pos _) hms hwflat
    let q : Fin (m + 1) := ⟨p.1 - 1, by have := p.isLt; omega⟩
    have hwq : w q.succ = n + 1 := (congrArg w (Fin.ext (by simp [q]; omega) : q.succ = p)).trans hp
    let u : Fin (m + 1) → ℕ := removeAt q.succ w
    have hins : insertAt q.succ (n + 1) u = w := by
      have h := insertAt_removeAt q.succ w; rwa [hwq] at h
    have hms_u : wordMultiset u = (Finset.Icc 1 n).val + oneMultiset r := by
      have hrem := wordMultiset_removeAt q.succ w
      rw [hwq, hms, ← cons_max_Icc_val, Multiset.cons_add] at hrem
      exact (Multiset.cons_inj_right (n + 1)).mp hrem
    have hult : ∀ t, u t < n + 1 := fun t ↦ by
      have hb := entry_bounds_ms hms_u t; rw [max_eq_left hn] at hb; omega
    have hend : q.1 + 1 = m + 1 ∨ ∃ h : q.1 + 1 < m + 1, u ⟨q.1 + 1, h⟩ < u q := by
      rcases hcond with he | ⟨a, b, hba, hc⟩
      · have := endsWith_max_eq huniq he; exact Or.inl (by dsimp [q]; omega)
      · obtain ⟨hlt, rfl, rfl⟩ := subword3_max_eq hp0 huniq hc
        have hlt' : q.1 + 1 < m + 1 := by dsimp [q]; omega
        refine Or.inr ⟨hlt', ?_⟩
        have huq : u q = w ⟨p.1 - 1, by omega⟩ := by
          simp only [u, removeAt_apply]
          rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
          exact congrArg w (Fin.ext (by simp [q]))
        have huq1 : u ⟨q.1 + 1, hlt'⟩ = w ⟨p.1 + 1, hlt⟩ := by
          simp only [u, removeAt_apply]
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))]
          exact congrArg w (Fin.ext (by simp [q]; omega))
        rwa [huq, huq1]
    have huflat : IsFlattened u :=
      (isFlattened_insertAt_succ_of_endRun hult hend).mp (hins ▸ hwflat)
    have hurun : runCount u = k :=
      (runCount_insertAt_succ_of_endRun hult hend).symm.trans (hins ▸ hwrun)
    have hri_pos := one_le_runIndex u q
    have hri_le : runIndex u q ≤ k := hurun ▸ runIndex_le_runCount u q
    let j : Fin k := ⟨runIndex u q - 1, by omega⟩
    have hj_eq : j.1 + 1 = runIndex u q := by dsimp [j]; omega
    have hq_max : ∀ t : Fin (m + 1), runIndex u t = j.1 + 1 → t ≤ q := fun t ht ↦ by
      rw [hj_eq] at ht; by_contra hgt
      have hqt : q < t := lt_of_not_ge hgt
      rcases hend with hlast | ⟨hlt, hwlt⟩
      · have := t.isLt; omega
      · have hrs : IsRunStart u ⟨q.1 + 1, hlt⟩ := by
          rw [show (⟨q.1 + 1, hlt⟩ : Fin (m + 1)) = (⟨q.1, by omega⟩ : Fin m).succ from Fin.ext rfl,
            isRunStart_succ_iff]
          exact hwlt
        exact (runIndex_eq_iff_of_le (le_of_lt hqt)).mp ht.symm ⟨q.1 + 1, hlt⟩
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self q.1))
          (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hqt))) hrs
    refine ⟨(j, u), Finset.mem_product.mpr
      ⟨Finset.mem_univ j, mem_flatWordsCast.mpr ⟨hms_u, huflat, hurun⟩⟩, ?_⟩
    dsimp only; rw [lastOfRunIndex_eq_of_isMax hj_eq.symm hq_max, hins]

/-! #### Two-element insertion after an index (`insertPairAfter`) -/

private def insertPairAfter {m : ℕ} {α : Type*} (q : Fin (m + 1)) (x y : α)
    (u : Fin (m + 1) → α) : Fin (m + 3) → α :=
  insertAt q.succ.castSucc x (insertAt q.succ y u)

private def pairSuccEmb {m : ℕ} (q : Fin (m + 1)) : Fin (m + 1) ↪o Fin (m + 3) :=
  (Fin.succAboveOrderEmb q.succ).trans (Fin.succAboveOrderEmb q.succ.castSucc)

private lemma pairSuccEmb_val {m : ℕ} (q s : Fin (m + 1)) :
    (pairSuccEmb q s).1 = if s ≤ q then s.1 else s.1 + 2 := by
  change (q.succ.castSucc.succAbove (q.succ.succAbove s)).1 = if s ≤ q then s.1 else s.1 + 2
  split_ifs with hsq
  · have hle := Fin.le_def.mp hsq
    have hs1 : q.succ.succAbove s = s.castSucc :=
      Fin.succAbove_of_castSucc_lt q.succ s (Fin.lt_def.mpr (by simp; omega))
    rw [hs1, Fin.succAbove_of_castSucc_lt q.succ.castSucc s.castSucc
      (Fin.lt_def.mpr (by simp; omega))]
    rfl
  · have hqs := Fin.lt_def.mp (lt_of_not_ge hsq)
    have hs1 : q.succ.succAbove s = s.succ :=
      Fin.succAbove_of_le_castSucc q.succ s (Fin.le_def.mpr (by simp; omega))
    rw [hs1, Fin.succAbove_of_le_castSucc q.succ.castSucc s.succ
      (Fin.le_def.mpr (by simp; omega))]
    rfl

private lemma pairSuccEmb_ne_fst {m : ℕ} (q s : Fin (m + 1)) :
    pairSuccEmb q s ≠ q.succ.castSucc := Fin.succAbove_ne q.succ.castSucc _

private lemma pairSuccEmb_ne_snd {m : ℕ} (q s : Fin (m + 1)) :
    pairSuccEmb q s ≠ q.succ.succ := fun h ↦ by
  change q.succ.castSucc.succAbove (q.succ.succAbove s) = _ at h
  rw [← Fin.succAbove_of_le_castSucc q.succ.castSucc q.succ le_rfl] at h
  exact Fin.succAbove_ne q.succ s (Fin.succAbove_right_injective h)

private lemma insertPairAfter_pairSuccEmb {m : ℕ} {α : Type*} (q : Fin (m + 1)) (x y : α)
    (u : Fin (m + 1) → α) (s : Fin (m + 1)) :
    insertPairAfter q x y u (pairSuccEmb q s) = u s := by simp [insertPairAfter, pairSuccEmb]

private lemma insertPairAfter_fst {m : ℕ} {α : Type*} (q : Fin (m + 1)) (x y : α)
    (u : Fin (m + 1) → α) : insertPairAfter q x y u q.succ.castSucc = x := by simp [insertPairAfter]

private lemma insertPairAfter_snd {m : ℕ} {α : Type*} (q : Fin (m + 1)) (x y : α)
    (u : Fin (m + 1) → α) : insertPairAfter q x y u q.succ.succ = y := by
  rw [insertPairAfter, ← Fin.succAbove_of_le_castSucc q.succ.castSucc q.succ le_rfl,
    insertAt_apply_succAbove, insertAt_apply_same]

private lemma containsSubword3_insertPairAfter {m : ℕ} {α : Type*} (q : Fin (m + 1)) (x y : α)
    (u : Fin (m + 1) → α) : ContainsSubword3 (insertPairAfter q x y u) (u q) x y := by
  have hv : (pairSuccEmb q q).1 = q.1 := by
    rw [pairSuccEmb_val, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
  refine ⟨pairSuccEmb q q, by rw [hv]; exact Nat.add_lt_add_right q.isLt 2,
    insertPairAfter_pairSuccEmb q x y u q, ?_, ?_⟩
  · rw [show (⟨(pairSuccEmb q q).1 + 1, _⟩ : Fin (m + 3)) = q.succ.castSucc from
      Fin.ext (by simp [hv]), insertPairAfter_fst]
  · rw [show (⟨(pairSuccEmb q q).1 + 2, _⟩ : Fin (m + 3)) = q.succ.succ from
      Fin.ext (by simp [hv]), insertPairAfter_snd]

private lemma eq_fst_or_snd_or_pairSuccEmb {m : ℕ} (q : Fin (m + 1)) (t : Fin (m + 3)) :
    t = q.succ.castSucc ∨ t = q.succ.succ ∨ ∃ s, t = pairSuccEmb q s := by
  rcases Fin.eq_self_or_eq_succAbove q.succ.castSucc t with rfl | ⟨j, rfl⟩
  · exact Or.inl rfl
  · rcases Fin.eq_self_or_eq_succAbove q.succ j with rfl | ⟨s, rfl⟩
    · exact Or.inr (Or.inl (Fin.succAbove_of_le_castSucc q.succ.castSucc q.succ le_rfl))
    · exact Or.inr (Or.inr ⟨s, rfl⟩)

private lemma insertPairAfter_removeAt {m : ℕ} {α : Type*} {q : Fin (m + 1)} {x y : α}
    {w : Fin (m + 3) → α} (hx : w q.succ.castSucc = x) (hy : w q.succ.succ = y) :
    insertPairAfter q x y (removeAt q.succ (removeAt q.succ.castSucc w)) = w := by
  have hrem_y : removeAt q.succ.castSucc w q.succ = y := by
    rw [removeAt_apply, Fin.succAbove_of_le_castSucc q.succ.castSucc q.succ le_rfl, hy]
  rw [insertPairAfter, ← hrem_y, insertAt_removeAt, ← hx, insertAt_removeAt]

private lemma insertPairAfter_eq_iff_of_lt {m : ℕ} {q₁ q₂ : Fin (m + 1)} {x y₁ y₂ : ℕ}
    {u₁ u₂ : Fin (m + 1) → ℕ} (hy₂ : y₂ < x) (hu₂ : ∀ s, u₂ s < x)
    (heq : insertPairAfter q₁ x y₁ u₁ = insertPairAfter q₂ x y₂ u₂) :
    q₁ = q₂ ∧ y₁ = y₂ ∧ u₁ = u₂ := by
  have hq : q₁ = q₂ := by
    have hv := congrFun heq q₁.succ.castSucc; rw [insertPairAfter_fst] at hv
    rcases eq_fst_or_snd_or_pairSuccEmb q₂ q₁.succ.castSucc with h1 | h2 | ⟨s, hs⟩
    · exact Fin.succ_injective _ (Fin.castSucc_injective _ h1)
    · rw [h2, insertPairAfter_snd] at hv; omega
    · rw [hs, insertPairAfter_pairSuccEmb] at hv; have := hu₂ s; omega
  subst hq
  refine ⟨rfl, ?_, funext fun s ↦ ?_⟩
  · have hv := congrFun heq q₁.succ.succ; rwa [insertPairAfter_snd, insertPairAfter_snd] at hv
  · have hv := congrFun heq (pairSuccEmb q₁ s)
    rwa [insertPairAfter_pairSuccEmb, insertPairAfter_pairSuccEmb] at hv

private lemma extract_insertPairAfter_of_subword3 {m n r a b : ℕ} (hn : 1 ≤ n)
    {w : Fin (m + 3) → ℕ} (hms : wordMultiset w = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hwflat : IsFlattened w) (hc : ContainsSubword3 w a (n + 1) b) :
    ∃ (q : Fin (m + 1)) (u' : Fin (m + 1) → ℕ),
      insertPairAfter q (n + 1) b u' = w ∧ u' q = a ∧
        (∀ s, u' s = w (pairSuccEmb q s)) ∧
        w q.succ.castSucc = n + 1 ∧ w q.succ.succ = b ∧
        (∀ j, w j = n + 1 → j = q.succ.castSucc) := by
  obtain ⟨p, hp, hp0, huniq⟩ := exists_max_pos_ms hn (Nat.succ_pos _) hms hwflat
  obtain ⟨hlt, ha, hb⟩ := subword3_max_eq hp0 huniq hc
  let q : Fin (m + 1) := ⟨p.1 - 1, by omega⟩
  let u' : Fin (m + 1) → ℕ := removeAt q.succ (removeAt q.succ.castSucc w)
  have hq_fst : q.succ.castSucc = p := Fin.ext (by simp [q]; omega)
  have hq_snd : q.succ.succ = ⟨p.1 + 1, hlt⟩ := Fin.ext (by simp [q]; omega)
  have hq_emb : pairSuccEmb q q = ⟨p.1 - 1, by omega⟩ :=
    Fin.ext (by rw [pairSuccEmb_val, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)])
  have hw_fst : w q.succ.castSucc = n + 1 := hq_fst ▸ hp
  have hw_snd : w q.succ.succ = b := (congrArg w hq_snd).trans hb.symm
  have hins : insertPairAfter q (n + 1) b u' = w := insertPairAfter_removeAt hw_fst hw_snd
  refine ⟨q, u', hins, ?_, fun s ↦ by rw [← hins, insertPairAfter_pairSuccEmb], hw_fst, hw_snd,
    fun j hj ↦ (huniq j hj).trans hq_fst.symm⟩
  rw [← insertPairAfter_pairSuccEmb q (n + 1) b u' q, hins, hq_emb]; exact ha.symm

private lemma runStartFinset_insertPairAfter {m : ℕ} {α : Type*} [LinearOrder α]
    {q : Fin (m + 1)} {x y : α} {u : Fin (m + 1) → α} (hqx : u q < x) (hyx : y < x)
    (hpost : ∀ h : q.1 + 1 < m + 1, u q ≤ u ⟨q.1 + 1, h⟩ ∧ y ≤ u ⟨q.1 + 1, h⟩) :
    runStartFinset (insertPairAfter q x y u) =
      insert q.succ.succ ((runStartFinset u).map (pairSuccEmb q).toEmbedding) := by
  ext t
  simp only [mem_runStartFinset, Finset.mem_insert, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  rcases eq_fst_or_snd_or_pairSuccEmb q t with rfl | rfl | ⟨s, rfl⟩
  · have hne1 : q.succ.castSucc ≠ q.succ.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
    simp only [hne1, pairSuccEmb_ne_fst q, and_false, exists_false, or_self, iff_false]
    have hsucc : q.succ.castSucc = q.castSucc.succ := Fin.ext rfl
    have hcs : q.castSucc.castSucc = pairSuccEmb q q :=
      Fin.ext (by rw [pairSuccEmb_val, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; simp)
    rw [hsucc, isRunStart_succ_iff, ← hsucc, insertPairAfter_fst, hcs, insertPairAfter_pairSuccEmb]
    exact not_lt_of_gt hqx
  · simp only [true_or, iff_true, isRunStart_succ_iff, insertPairAfter_snd, insertPairAfter_fst]
    exact hyx
  · rw [or_iff_right (pairSuccEmb_ne_snd q s),
      show (∃ a, IsRunStart u a ∧ pairSuccEmb q a = pairSuccEmb q s) ↔ IsRunStart u s from
        ⟨fun ⟨_, ha, h⟩ ↦ (pairSuccEmb q).injective h ▸ ha, fun hs ↦ ⟨s, hs, rfl⟩⟩]
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
    · rw [show pairSuccEmb q 0 = 0 from Fin.ext (by
        rw [pairSuccEmb_val, ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.zero_le q) h)]; simp)]
      exact ⟨fun _ ↦ isRunStart_zero u, fun _ ↦ isRunStart_zero _⟩
    · by_cases hsq : j.succ ≤ q
      · have hjq : j.castSucc ≤ q := (Fin.castSucc_le_succ j).trans hsq
        have h1 : pairSuccEmb q j.succ = j.castSucc.castSucc.succ :=
          Fin.ext (by rw [pairSuccEmb_val, ite_eq_left_iff.mpr (fun h ↦ absurd hsq h)]; simp)
        have h2 : j.castSucc.castSucc.castSucc = pairSuccEmb q j.castSucc :=
          Fin.ext (by rw [pairSuccEmb_val, ite_eq_left_iff.mpr (fun h ↦ absurd hjq h)]; simp)
        rw [h1, isRunStart_succ_iff, isRunStart_succ_iff, ← h1, h2, insertPairAfter_pairSuccEmb,
          insertPairAfter_pairSuccEmb]
      · have hqj : q ≤ j.castSucc :=
          Fin.le_def.mpr (Nat.le_of_lt_succ (Fin.lt_def.mp (lt_of_not_ge hsq)))
        have h1 : pairSuccEmb q j.succ = j.succ.succ.succ :=
          Fin.ext (by rw [pairSuccEmb_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hsq)]; simp)
        rcases eq_or_lt_of_le hqj with heq | hgt
        · have hqm : q.1 + 1 < m + 1 := by rw [heq]; exact j.succ.isLt
          rw [h1, isRunStart_succ_iff, isRunStart_succ_iff, ← h1,
            show j.succ.succ.castSucc = q.succ.succ from Fin.ext (by simp [heq]),
            insertPairAfter_pairSuccEmb, insertPairAfter_snd, ← heq,
            show j.succ = ⟨q.1 + 1, hqm⟩ from Fin.ext (by simp [heq])]
          exact ⟨fun hlt ↦ absurd hlt (not_lt_of_ge (hpost hqm).2),
            fun hlt ↦ absurd hlt (not_lt_of_ge (hpost hqm).1)⟩
        · rw [h1, isRunStart_succ_iff, isRunStart_succ_iff, ← h1,
            show j.succ.succ.castSucc = pairSuccEmb q j.castSucc from
              Fin.ext (by rw [pairSuccEmb_val, ite_eq_right_iff.mpr
                (fun h ↦ absurd h (not_le_of_gt hgt))]; simp),
            insertPairAfter_pairSuccEmb, insertPairAfter_pairSuccEmb]

private lemma runCount_insertPairAfter {m : ℕ} {α : Type*} [LinearOrder α]
    {q : Fin (m + 1)} {x y : α} {u : Fin (m + 1) → α} (hqx : u q < x) (hyx : y < x)
    (hpost : ∀ h : q.1 + 1 < m + 1, u q ≤ u ⟨q.1 + 1, h⟩ ∧ y ≤ u ⟨q.1 + 1, h⟩) :
    runCount (insertPairAfter q x y u) = runCount u + 1 := by
  have hnot : q.succ.succ ∉ (runStartFinset u).map (pairSuccEmb q).toEmbedding := by
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, not_exists, not_and]
    exact fun s _ ↦ pairSuccEmb_ne_snd q s
  rw [runCount_def, runStartFinset_insertPairAfter hqx hyx hpost,
    Finset.card_insert_of_notMem hnot, Finset.card_map, ← runCount_def]

private lemma isFlattened_insertPairAfter {m : ℕ} {α : Type*} [LinearOrder α]
    {q : Fin (m + 1)} {x y : α} {u : Fin (m + 1) → α} (hqx : u q < x) (hyx : y < x)
    (hpost : ∀ h : q.1 + 1 < m + 1, u q ≤ u ⟨q.1 + 1, h⟩ ∧ y ≤ u ⟨q.1 + 1, h⟩)
    (huy : u q ≤ y) (hgt : ∀ s : Fin (m + 1), q < s → IsRunStart u s → y ≤ u s) :
    IsFlattened (insertPairAfter q x y u) ↔ IsFlattened u := by
  constructor
  · intro hflat a b ha hb hab
    have hmem : ∀ c, IsRunStart u c → pairSuccEmb q c ∈ runStartFinset (insertPairAfter q x y u) :=
      fun c hc ↦ by
        rw [runStartFinset_insertPairAfter hqx hyx hpost]
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨c, mem_runStartFinset.mpr hc, rfl⟩)
    simpa only [insertPairAfter_pairSuccEmb] using
      hflat (mem_runStartFinset.mp (hmem a ha)) (mem_runStartFinset.mp (hmem b hb))
        ((pairSuccEmb q).monotone hab)
  · intro huflat i j hi hj hij
    have hi' := mem_runStartFinset.mpr hi; have hj' := mem_runStartFinset.mpr hj
    rw [runStartFinset_insertPairAfter hqx hyx hpost, Finset.mem_insert, Finset.mem_map] at hi' hj'
    rcases hi' with rfl | ⟨a, ha, rfl⟩ <;> rcases hj' with rfl | ⟨b, hb, rfl⟩
    · exact le_rfl
    · change insertPairAfter q x y u q.succ.succ ≤ insertPairAfter q x y u (pairSuccEmb q b)
      rw [insertPairAfter_snd, insertPairAfter_pairSuccEmb]
      have hqb : q < b := by
        by_contra hnb; have hbq := not_lt.mp hnb; have hv := Fin.le_def.mp hij
        simp only [RelEmbedding.coe_toEmbedding] at hv
        rw [pairSuccEmb_val, ite_eq_left_iff.mpr (fun h ↦ absurd hbq h)] at hv
        have := Fin.le_def.mp hbq; simp at hv; omega
      exact hgt b hqb (mem_runStartFinset.mp hb)
    · change insertPairAfter q x y u (pairSuccEmb q a) ≤ insertPairAfter q x y u q.succ.succ
      rw [insertPairAfter_pairSuccEmb, insertPairAfter_snd]
      have haq : a ≤ q := by
        by_contra hna; have hv := Fin.le_def.mp hij
        simp only [RelEmbedding.coe_toEmbedding] at hv
        rw [pairSuccEmb_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hna)] at hv
        have := Fin.lt_def.mp (lt_of_not_ge hna); simp at hv; omega
      exact (apply_le_of_isFlattened_of_isRunStart huflat (mem_runStartFinset.mp ha) haq).trans huy
    · change insertPairAfter q x y u (pairSuccEmb q a) ≤ insertPairAfter q x y u (pairSuccEmb q b)
      rw [insertPairAfter_pairSuccEmb, insertPairAfter_pairSuccEmb]
      exact huflat (mem_runStartFinset.mp ha) (mem_runStartFinset.mp hb)
        ((pairSuccEmb q).le_iff_le.mp hij)

/-! #### Constructive enumeration of `maxAscentSubset` -/

private lemma cons_shiftAbove_Icc_val {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    (i + 1) ::ₘ (Finset.Icc 1 (n - 1)).val.map (shiftAbove i) = (Finset.Icc 1 n).val := by
  have hbij : (Finset.Icc 1 (n - 1)).val.map (shiftAbove i) =
      ((Finset.Icc 1 n).erase (i + 1)).val :=
    map_finset_val_eq_of_bij
      (fun x hx ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
        refine Finset.mem_erase.mpr ⟨shiftAbove_ne_succ i x, Finset.mem_Icc.mpr ?_⟩
        rw [shiftAbove_apply]; split_ifs <;> omega)
      (fun y hy ↦ by
        obtain ⟨hne, hyI⟩ := Finset.mem_erase.mp hy; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hyI
        rw [Finset.mem_Icc, unshiftAbove_apply]; split_ifs <;> omega)
      (fun x _ ↦ unshiftAbove_shiftAbove i x)
      (fun _ hy ↦ shiftAbove_unshiftAbove (Finset.mem_erase.mp hy).1)
  rw [hbij, Finset.erase_val, Multiset.cons_erase
    (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))]

private def lastLePos {m : ℕ} (u : Fin (m + 1) → ℕ) (i : ℕ) : Fin (m + 1) :=
  if h : (Finset.univ.filter fun t ↦ u t ≤ i).Nonempty then
    (Finset.univ.filter fun t ↦ u t ≤ i).max' h
  else 0

private lemma lastLePos_eq_of_isMax {m : ℕ} {u : Fin (m + 1) → ℕ} {i : ℕ} {q : Fin (m + 1)}
    (hq : u q ≤ i) (hmax : ∀ t, u t ≤ i → t ≤ q) : lastLePos u i = q := by
  have hne : (Finset.univ.filter fun t ↦ u t ≤ i).Nonempty :=
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  simp only [lastLePos, hne, ↓reduceDIte]
  exact le_antisymm (Finset.max'_le _ _ _ fun t ht ↦ hmax t (Finset.mem_filter.mp ht).2)
    (Finset.le_max' _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩))

/-- Constructive enumeration of words containing `a (n + 1) b` with `a < b`: for `1 ≤ n` and
`1 ≤ k`, $|\text{case (3)}| = (n - 1) \cdot f(\mathbf{1}_r; n - 1, k - 1)$. -/
theorem card_maxAscentSubset {n r k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (maxAscentSubset n r k).card =
      (n - 1) * flatInsCountRuns (oneMultiset r) (n - 1) (k - 1) := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hempty : maxAscentSubset 1 r k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
      obtain ⟨hruns, a, b, hab, i, hi, rfl, hm, rfl⟩ := mem_maxAscentSubset.mp hw
      have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp
        (mem_flatInsertionPFOfRuns.mp hruns).1
      have ha_bd := entry_bounds_ms hms i; have hb_bd := entry_bounds_ms hms ⟨i.1 + 2, hi⟩
      have hne2 : ∀ t : Fin (1 + 1 + (oneMultiset r).card), t ≠ ⟨i.1 + 1, by omega⟩ → w t ≠ 2 :=
        fun t ht h2 ↦ ht (eq_of_apply_eq_of_two_le_ms hms (by omega) (h2.trans hm.symm))
      have := hne2 i (by intro h; have := congrArg Fin.val h; simp at this)
      have := hne2 ⟨i.1 + 2, hi⟩ (by intro h; have := congrArg Fin.val h; simp at this)
      omega
    rw [hempty, Finset.card_empty, Nat.sub_self, zero_mul]
  · let m := n + r - 2
    have hm1 : m + 1 = (n - 1) + (oneMultiset r).card := by rw [card_oneMultiset]; dsimp [m]; omega
    have hm3 : m + 3 = n + 1 + (oneMultiset r).card := by rw [card_oneMultiset]; dsimp [m]; omega
    rw [maxAscentSubset_def, card_filter_flatWordsCast hm3 _
      (fun w ↦ ∃ a b, a < b ∧ ContainsSubword3 w a (n + 1) b)
      (fun w ↦ by simp only [containsSubword3_comp_cast]),
      show (n - 1) * flatInsCountRuns (oneMultiset r) (n - 1) (k - 1) =
        (Finset.Icc 1 (n - 1) ×ˢ flatWordsCast (n - 1) r (k - 1) (m + 1) hm1).card by
        rw [Finset.card_product, Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega,
          card_flatWordsCast]]
    symm
    refine Finset.card_bij
      (fun p _ ↦
        let u' := shiftAbove p.1 ∘ p.2
        insertPairAfter (lastLePos u' p.1) (n + 1) (p.1 + 1) u')
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun w hw ↦ ?_)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hi1, hin1⟩ := Finset.mem_Icc.mp hp1
      obtain ⟨hms, huflat, hurun⟩ := mem_flatWordsCast.mp hp2
      let i₀ := p.1
      let u' : Fin (m + 1) → ℕ := shiftAbove i₀ ∘ p.2
      have hne : (Finset.univ.filter fun t : Fin (m + 1) ↦ u' t ≤ i₀).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change shiftAbove i₀ (p.2 0) ≤ i₀
          rw [apply_zero_eq_one_ms hms huflat, shiftAbove_apply]; split_ifs <;> omega⟩⟩
      let q := lastLePos u' i₀
      have hq_def : q = (Finset.univ.filter fun t ↦ u' t ≤ i₀).max' hne := by
        simp only [q, lastLePos, hne, ↓reduceDIte]
      have hq_le : u' q ≤ i₀ := by
        rw [hq_def]; exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hgt_q : ∀ s : Fin (m + 1), q < s → i₀ + 2 ≤ u' s := fun s hqs ↦ by
        have hnot : ¬ u' s ≤ i₀ := fun hle ↦ not_le_of_gt (hq_def ▸ hqs)
          (Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
        have := shiftAbove_ne_succ i₀ (p.2 s); change u' s ≠ i₀ + 1 at this; omega
      have hpost : ∀ h : q.1 + 1 < m + 1,
          u' q ≤ u' ⟨q.1 + 1, h⟩ ∧ i₀ + 1 ≤ u' ⟨q.1 + 1, h⟩ := fun h ↦ by
        have := hgt_q ⟨q.1 + 1, h⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self q.1))
        exact ⟨by omega, by omega⟩
      have hms_ins : wordMultiset (insertPairAfter q (n + 1) (i₀ + 1) u') =
          (Finset.Icc 1 (n + 1)).val + oneMultiset r := by
        rw [insertPairAfter, wordMultiset_insertAt, wordMultiset_insertAt, wordMultiset_def,
          ← Multiset.map_map, ← wordMultiset_def, hms, Multiset.map_add, oneMultiset_def,
          Multiset.map_replicate,
          show shiftAbove i₀ 1 = 1 by rw [shiftAbove_apply]; split_ifs <;> omega,
          ← oneMultiset_def, ← Multiset.cons_add, cons_shiftAbove_Icc_val hi1 hin1,
          ← Multiset.cons_add, cons_max_Icc_val]
      exact Finset.mem_filter.mpr ⟨mem_flatWordsCast.mpr ⟨hms_ins,
        (isFlattened_insertPairAfter (by omega) (by omega) hpost (by omega)
          (fun s hqs _ ↦ by have := hgt_q s hqs; omega)).mpr
            ((isFlattened_comp_shiftAbove i₀).mpr huflat),
        (runCount_insertPairAfter (by omega) (by omega) hpost).trans
          (by rw [runCount_comp_shiftAbove, hurun]; omega)⟩,
        u' q, i₀ + 1, by omega, containsSubword3_insertPairAfter q (n + 1) (i₀ + 1) u'⟩
    · dsimp only at heq
      obtain ⟨hp2_1, hp2_2⟩ := Finset.mem_product.mp hp₂
      have hy₂ : p₂.1 + 1 < n + 1 := by have := (Finset.mem_Icc.mp hp2_1).2; omega
      have hu₂ : ∀ s, (shiftAbove p₂.1 ∘ p₂.2) s < n + 1 := fun s ↦ by
        have hb := entry_bounds_ms (mem_flatWordsCast.mp hp2_2).1 s
        rw [max_eq_left (by omega)] at hb
        change shiftAbove p₂.1 (p₂.2 s) < n + 1; rw [shiftAbove_apply]; split_ifs <;> omega
      obtain ⟨_, hy_eq, hu'_eq⟩ := insertPairAfter_eq_iff_of_lt hy₂ hu₂ heq
      rcases p₁ with ⟨i₁, u₁⟩; rcases p₂ with ⟨i₂, u₂⟩
      have hi_eq : i₁ = i₂ := Nat.succ.inj hy_eq; subst hi_eq
      exact Prod.ext rfl (funext fun j ↦ (shiftAbove_strictMono i₁).injective (congrFun hu'_eq j))
    · obtain ⟨hw_mem, a, b, hab, hc⟩ := Finset.mem_filter.mp hw
      obtain ⟨hms, hwflat, hwrun⟩ := mem_flatWordsCast.mp hw_mem
      obtain ⟨q, u', hins, hu'q_eq, hu'_apply, hw_fst, hw_snd, huniq_q⟩ :=
        extract_insertPairAfter_of_subword3 hn hms hwflat hc
      have ha_ge1 : 1 ≤ a := hu'q_eq ▸ (hu'_apply q ▸ (entry_bounds_ms hms _).1)
      have hb_le : b ≤ n := by
        have hbd := hw_snd ▸ (entry_bounds_ms hms q.succ.succ).2
        rw [max_eq_left (by omega)] at hbd
        have hne : b ≠ n + 1 := fun h ↦ by
          have := congrArg Fin.val (huniq_q q.succ.succ (hw_snd.trans h)); simp at this
        omega
      let i := b - 1
      have hi_mem : i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hb_eq : b = i + 1 := by omega
      have hins' : insertPairAfter q (n + 1) (i + 1) u' = w := hb_eq ▸ hins
      have hu'q_le : u' q ≤ i := by omega
      have hu'_ne : ∀ s, u' s ≠ i + 1 := fun s hs ↦ by
        rw [hu'_apply] at hs
        have hidx := eq_of_apply_eq_of_two_le_ms hms (i := pairSuccEmb q s) (j := q.succ.succ)
          (by omega) (hs.trans (hb_eq ▸ hw_snd.symm))
        exact pairSuccEmb_ne_snd q s hidx
      have hgt_q : ∀ s : Fin (m + 1), q < s → i + 2 ≤ u' s := fun s hqs ↦ by
        have hrs_snd : IsRunStart w q.succ.succ := by
          rw [isRunStart_succ_iff, hw_fst, hw_snd]; omega
        have hle_idx : q.succ.succ ≤ pairSuccEmb q s := by
          rw [Fin.le_def, pairSuccEmb_val,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hqs))]
          have := Fin.lt_def.mp hqs; simp; omega
        have hle_val := apply_le_of_isFlattened_of_isRunStart hwflat hrs_snd hle_idx
        rw [hw_snd, ← hu'_apply] at hle_val; have := hu'_ne s; omega
      have hpost : ∀ h : q.1 + 1 < m + 1,
          u' q ≤ u' ⟨q.1 + 1, h⟩ ∧ i + 1 ≤ u' ⟨q.1 + 1, h⟩ := fun h ↦ by
        have := hgt_q ⟨q.1 + 1, h⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self q.1))
        exact ⟨by omega, by omega⟩
      have hu'flat : IsFlattened u' :=
        (isFlattened_insertPairAfter (by omega) (by omega) hpost (by omega)
          (fun s hqs _ ↦ by have := hgt_q s hqs; omega)).mp (hins' ▸ hwflat)
      have hu'run : runCount u' = k - 1 := by
        have hrc := runCount_insertPairAfter (q := q) (x := n + 1) (y := i + 1) (u := u')
          (by omega) (by omega) hpost
        rw [hins', hwrun] at hrc; omega
      let u : Fin (m + 1) → ℕ := unshiftAbove (i + 1) ∘ u'
      have hshift_u : shiftAbove i ∘ u = u' := funext fun s ↦ shiftAbove_unshiftAbove (hu'_ne s)
      have hms_u' : wordMultiset u' =
          (Finset.Icc 1 (n - 1)).val.map (shiftAbove i) + oneMultiset r := by
        have hms_ins := congrArg wordMultiset hins'
        rw [insertPairAfter, wordMultiset_insertAt, wordMultiset_insertAt, hms,
          ← cons_max_Icc_val,
          ← cons_shiftAbove_Icc_val (Finset.mem_Icc.mp hi_mem).1 (Finset.mem_Icc.mp hi_mem).2,
          Multiset.cons_add, Multiset.cons_add] at hms_ins
        exact (Multiset.cons_inj_right (i + 1)).mp ((Multiset.cons_inj_right (n + 1)).mp hms_ins)
      have hms_u : wordMultiset u = (Finset.Icc 1 (n - 1)).val + oneMultiset r := by
        rw [wordMultiset_def, ← Multiset.map_map, ← wordMultiset_def, hms_u', Multiset.map_add,
          Multiset.map_map]
        congr 1
        · conv_rhs => rw [← Multiset.map_id' (Finset.Icc 1 (n - 1)).val]
          exact Multiset.map_congr rfl fun x _ ↦ unshiftAbove_shiftAbove i x
        · rw [oneMultiset_def, Multiset.map_replicate,
            show unshiftAbove (i + 1) 1 = 1 by rw [unshiftAbove_apply]; split_ifs <;> omega,
            ← oneMultiset_def]
      refine ⟨(i, u), Finset.mem_product.mpr ⟨hi_mem, mem_flatWordsCast.mpr
        ⟨hms_u, (isFlattened_comp_unshiftAbove hu'_ne).mpr hu'flat,
         (runCount_comp_unshiftAbove hu'_ne).trans hu'run⟩⟩, ?_⟩
      dsimp only
      rw [hshift_u, lastLePos_eq_of_isMax hu'q_le fun t ht ↦ by
        by_contra hgt; have := hgt_q t (lt_of_not_ge hgt); omega, hins']

/-! #### Constructive enumeration of `maxBetweenOnesSubset` -/

private def nthOnePos {m r : ℕ} (u : Fin (m + 1) → ℕ) (j : Fin r) : Fin (m + 1) :=
  if h : (Finset.univ.filter fun t ↦ u t = 1).card = r then
    (Finset.univ.filter fun t ↦ u t = 1).orderEmbOfFin h j
  else 0

/-- Constructive enumeration of words containing `1 (n + 1) 1`: for `1 ≤ n` and `1 ≤ k`,
$|\text{case (2)}| = r \cdot f(\mathbf{1}_{r - 1}; n, k - 1)$. -/
theorem card_maxBetweenOnesSubset {n r k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (maxBetweenOnesSubset n r k).card =
      r * flatInsCountRuns (oneMultiset (r - 1)) n (k - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hempty : maxBetweenOnesSubset n 0 k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
      obtain ⟨hruns, i, hi, ha, _, hb⟩ := mem_maxBetweenOnesSubset.mp hw
      have hcnt := card_filter_eq_one_ms (by omega)
        (mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPFOfRuns.mp hruns).1)
      have hgt1 : 1 < (Finset.univ.filter fun t ↦ w t = 1).card :=
        Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
          ⟨i.1 + 2, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
          fun h ↦ by have := congrArg Fin.val h; simp at this⟩
      omega
    rw [hempty, Finset.card_empty, zero_mul]
  · let m := n + r - 2
    have hm1 : m + 1 = n + (oneMultiset (r - 1)).card := by rw [card_oneMultiset]; dsimp [m]; omega
    have hm3 : m + 3 = n + 1 + (oneMultiset r).card := by rw [card_oneMultiset]; dsimp [m]; omega
    rw [maxBetweenOnesSubset_def, card_filter_flatWordsCast hm3 _
      (fun w ↦ ContainsSubword3 w 1 (n + 1) 1)
      (fun w ↦ by simp only [containsSubword3_comp_cast]),
      show r * flatInsCountRuns (oneMultiset (r - 1)) n (k - 1) =
        ((Finset.univ : Finset (Fin r)) ×ˢ flatWordsCast n (r - 1) (k - 1) (m + 1) hm1).card by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_flatWordsCast]]
    symm
    refine Finset.card_bij
      (fun p _ ↦ insertPairAfter (nthOnePos p.2 p.1) (n + 1) 1 p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun w hw ↦ ?_)
    · obtain ⟨_, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hms, huflat, hurun⟩ := mem_flatWordsCast.mp hp2
      have hcard1 : (Finset.univ.filter fun t : Fin (m + 1) ↦ p.2 t = 1).card = r := by
        have := card_filter_eq_one_ms hn hms; omega
      let q := nthOnePos p.2 p.1
      have hq1 : p.2 q = 1 := by
        simp only [q, nthOnePos, hcard1, ↓reduceDIte]
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hcard1 p.1)).2
      have huge1 : ∀ s, 1 ≤ p.2 s := fun s ↦ (entry_bounds_ms hms s).1
      have hpost : ∀ h : q.1 + 1 < m + 1,
          p.2 q ≤ p.2 ⟨q.1 + 1, h⟩ ∧ 1 ≤ p.2 ⟨q.1 + 1, h⟩ := fun h ↦
        ⟨hq1.le.trans (huge1 _), huge1 _⟩
      have hms_ins : wordMultiset (insertPairAfter q (n + 1) 1 p.2) =
          (Finset.Icc 1 (n + 1)).val + oneMultiset r := by
        rw [insertPairAfter, wordMultiset_insertAt, wordMultiset_insertAt, hms,
          ← Multiset.add_cons, ← oneMultiset_succ, show r - 1 + 1 = r by omega,
          ← Multiset.cons_add, cons_max_Icc_val]
      refine Finset.mem_filter.mpr ⟨mem_flatWordsCast.mpr ⟨hms_ins,
        (isFlattened_insertPairAfter (by omega) (by omega) hpost hq1.le
          (fun s _ _ ↦ huge1 s)).mpr huflat,
        (runCount_insertPairAfter (by omega) (by omega) hpost).trans (by omega)⟩, ?_⟩
      have hc := containsSubword3_insertPairAfter q (n + 1) 1 p.2; rwa [hq1] at hc
    · obtain ⟨_, hp1_2⟩ := Finset.mem_product.mp hp₁
      obtain ⟨_, hp2_2⟩ := Finset.mem_product.mp hp₂
      have hu₂ : ∀ s, p₂.2 s < n + 1 := fun s ↦ by
        have hb := entry_bounds_ms (mem_flatWordsCast.mp hp2_2).1 s
        rw [max_eq_left hn] at hb; omega
      obtain ⟨hq_eq, _, hu_eq⟩ := insertPairAfter_eq_iff_of_lt (by omega) hu₂ heq
      rcases p₁ with ⟨j₁, u₁⟩; rcases p₂ with ⟨j₂, u₂⟩
      dsimp only at hu_eq hq_eq; subst hu_eq
      have hc₁ : (Finset.univ.filter fun t : Fin (m + 1) ↦ u₁ t = 1).card = r :=
        (card_filter_eq_one_ms hn (mem_flatWordsCast.mp hp1_2).1).trans (Nat.sub_add_cancel hr)
      simp only [nthOnePos, hc₁, ↓reduceDIte] at hq_eq
      exact Prod.ext (((Finset.univ.filter fun t ↦ u₁ t = 1).orderEmbOfFin hc₁).injective hq_eq) rfl
    · obtain ⟨hw_mem, hc⟩ := Finset.mem_filter.mp hw
      obtain ⟨hms, hwflat, hwrun⟩ := mem_flatWordsCast.mp hw_mem
      obtain ⟨q, u, hins, huq1, _, _, _, _⟩ := extract_insertPairAfter_of_subword3 hn hms hwflat hc
      have hms_u : wordMultiset u = (Finset.Icc 1 n).val + oneMultiset (r - 1) := by
        have hms_ins := congrArg wordMultiset hins
        rw [insertPairAfter, wordMultiset_insertAt, wordMultiset_insertAt, hms,
          ← cons_max_Icc_val, Multiset.cons_add,
          show r = (r - 1) + 1 by omega, oneMultiset_succ, Multiset.add_cons] at hms_ins
        exact (Multiset.cons_inj_right 1).mp ((Multiset.cons_inj_right (n + 1)).mp hms_ins)
      have huge1 : ∀ s, 1 ≤ u s := fun s ↦ (entry_bounds_ms hms_u s).1
      have hpost : ∀ h : q.1 + 1 < m + 1,
          u q ≤ u ⟨q.1 + 1, h⟩ ∧ 1 ≤ u ⟨q.1 + 1, h⟩ := fun h ↦
        ⟨huq1.le.trans (huge1 _), huge1 _⟩
      have huflat : IsFlattened u :=
        (isFlattened_insertPairAfter (by omega) (by omega) hpost huq1.le (fun s _ _ ↦ huge1 s)).mp
          (hins ▸ hwflat)
      have hurun : runCount u = k - 1 := by
        have hrc := runCount_insertPairAfter (q := q) (x := n + 1) (y := 1) (u := u)
          (by omega) (by omega) hpost
        rw [hins, hwrun] at hrc; omega
      have hcard1 : (Finset.univ.filter fun t : Fin (m + 1) ↦ u t = 1).card = r := by
        have := card_filter_eq_one_ms hn hms_u; omega
      obtain ⟨j, hj⟩ : q ∈ Set.range
          ((Finset.univ.filter fun t : Fin (m + 1) ↦ u t = 1).orderEmbOfFin hcard1) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huq1⟩)
      refine ⟨(j, u), Finset.mem_product.mpr
        ⟨Finset.mem_univ j, mem_flatWordsCast.mpr ⟨hms_u, huflat, hurun⟩⟩, ?_⟩
      simp only [nthOnePos, hcard1, ↓reduceDIte, hj, hins]

/-- Three-term recurrence for $\mathbf{1}_r$-insertion flattened parking functions: for `1 ≤ n`,
`1 ≤ k`, and all `r : ℕ`,
$f(\mathbf{1}_r; n + 1, k) = k f(\mathbf{1}_r; n, k) + (n - 1) f(\mathbf{1}_r; n - 1, k - 1) +
r f(\mathbf{1}_{r - 1}; n, k - 1)$. -/
theorem flatInsCountRuns_oneMultiset_succ_rec {n r k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    flatInsCountRuns (oneMultiset r) (n + 1) k =
      k * flatInsCountRuns (oneMultiset r) n k +
        (n - 1) * flatInsCountRuns (oneMultiset r) (n - 1) (k - 1) +
        r * flatInsCountRuns (oneMultiset (r - 1)) n (k - 1) := by
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_maxSubsets hn r k
  have hunion : (maxEndSubset n r k ∪ maxDescentSubset n r k) ∪
      maxAscentSubset n r k ∪ maxBetweenOnesSubset n r k =
      flatInsertionPFOfRuns (n + 1) (oneMultiset r) k := by
    rw [← union_maxSubsets_eq_flatInsertionPFOfRuns hn r k]
    ext w; simp only [Finset.mem_union]; tauto
  have hd_a : Disjoint (maxEndSubset n r k ∪ maxDescentSubset n r k) (maxAscentSubset n r k) :=
    Finset.disjoint_union_left.mpr ⟨hd13, hd34.symm⟩
  have hd_b : Disjoint ((maxEndSubset n r k ∪ maxDescentSubset n r k) ∪ maxAscentSubset n r k)
      (maxBetweenOnesSubset n r k) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd12, hd24.symm⟩, hd23.symm⟩
  rw [flatInsCountRuns_def, ← hunion, Finset.card_union_of_disjoint hd_b,
    Finset.card_union_of_disjoint hd_a, card_maxEnd_union_maxDescent hn r k,
    card_maxAscentSubset hn hk, card_maxBetweenOnesSubset hn hk]

end MaxEntryPartition

end

end Papers.arxiv_2210_14206
