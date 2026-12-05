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

public import Papers.arxiv_2210_14206.ManyOnesInsertion
public import Papers.arxiv_2210_14206.RBellBijection

/-!
# Section 4.1: The Case $r = 1$ of $1$-Insertion Flattened Parking Functions

This module formalizes the enumerative recurrences, equinumerosity with flattened permutations,
max-entry four-subset partition, constructive subset counts, and concrete `n + 1 = 4, k = 3`
example for $1$-insertion flattened parking functions ($\mathrm{flat}_k(\mathcal{PF}_n(\{1\}))$)
from Section 4.1 of Elder, Harris, Markman, Tahir, and Verga, *On Flattened Parking Functions*
(`arXiv:2210.14206`), using standard Lean axioms.

## Main declarations

* **Nabawanda et al. three-term recurrence**:
  * `flattenedPermCount_succ_rec`, `flattenedPermCount_rec_threeTerm`:
    $f_{n, k} = k f_{n - 1, k} + (n - 2) f_{n - 2, k - 1}$.
* **Equinumerosity and binomial recurrence**:
  * `flatInsertionPFOfRunsZeroEquiv`, `flatInsertionPFOfRunsSingletonOneEquiv`,
    `flatInsCountRuns_singleton_one_eq_flattenedPermCount`: explicit bijection and cardinality
    equality $f(\{1\}; n, k) = f_{n + 1, k}$ (`\label{thm:Ones_gen_func_recurs}` consequence).
  * `flatInsCountRuns_singleton_one_rec_binom`, `flatInsCountRuns_singleton_one_binom_rec`:
    $f(\{1\}; n + 1, k) = f_{n + 1, k} + \sum_{i = 1}^n \binom{n}{i} f_{n - i + 1, k - 1}$.
* **First-run recurrence for `{1}`-insertion**:
  * `flatInsCountRuns_singleton_one_rec_firstRun`,
    `flatInsCountRuns_singleton_one_rec_firstRun_sub`:
    $f(\{1\}; n, k) = \sum_{m = 1}^{n - 1} (\binom{n}{m} - 1) f_{m, k - 1}$ and the intermediate
    complementary-indexed sum.
* **Max-entry 4-subset partition and three-term recurrence**:
  * `containsSubword3_one_max_one_iff_beginsWith3`, `maxBeginsBetweenOnesSubset`,
    `maxBeginsBetweenOnesSubset_eq_maxBetweenOnesSubset`, `disjoint_oneInsertion_maxSubsets`,
    `union_oneInsertion_maxSubsets_eq`.
  * `card_oneInsertion_maxEnd_union_maxDescent`,
    `card_oneInsertion_maxAscentSubset`,
    `card_maxBeginsBetweenOnesSubset`,
    `flatInsCountRuns_singleton_one_succ_rec`, `flatInsCountRuns_singleton_one_rec_threeTerm`.
* **Concrete example at `n + 1 = 4`, `k = 3`**:
  * `flatInsCountRuns_singleton_one_three_three`, `flatInsCountRuns_singleton_one_two_two`,
    `flatInsCountRuns_singleton_one_four_three`, `flatInsertionPFOfRuns_two_singleton_one_two`,
    `maxEndSubset_three_one_three`, `maxBeginsBetweenOnesSubset_three_three`,
    `maxAscentSubset_three_one_three`, `maxDescentSubset_three_one_three`,
    `flatInsertionPFOfRuns_four_singleton_one_three`.

## Source correspondence

* `main.tex`: Section 4.1, lines 520–739 (`\label{thm:thm1with1one}`, Example
  lines 609–623).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_14206

public section

/-! ### Nabawanda et al. three-term recurrence for flattened permutations -/

/-- Three-term recurrence for flattened permutations: for `2 ≤ n` and `1 ≤ k`,
$f_{n, k} = k f_{n - 1, k} + (n - 2) f_{n - 2, k - 1}$. -/
theorem flattenedPermCount_succ_rec {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    flattenedPermCount n k =
      k * flattenedPermCount (n - 1) k + (n - 2) * flattenedPermCount (n - 2) (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hrec := flatInsCountRuns_oneMultiset_succ_rec (r := 0) hm hk
  simp only [Nat.zero_mul, add_zero, flatInsCountRuns_zero_eq_flattenedPermCount] at hrec
  rw [hrec, Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]

/-- Three-term recurrence for flattened permutations under `1 ≤ k < n`:
$f_{n, k} = k f_{n - 1, k} + (n - 2) f_{n - 2, k - 1}$. -/
theorem flattenedPermCount_rec_threeTerm {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    flattenedPermCount n k =
      k * flattenedPermCount (n - 1) k + (n - 2) * flattenedPermCount (n - 2) (k - 1) :=
  flattenedPermCount_succ_rec (by omega) hk

/-! ### Equinumerosity with flattened permutations and binomial recurrence -/

private lemma isRunStart_perm_shift {n m : ℕ} (h : m = n) (σ : Equiv.Perm (Fin n)) (i : Fin m) :
    IsRunStart (fun j : Fin m ↦ (σ (Fin.cast h j) : ℕ) + 1) i ↔
      IsRunStart (σ : Fin n → Fin n) (Fin.cast h i) := by
  simp only [isRunStart_iff, Fin.val_cast, Nat.add_lt_add_iff_right, Fin.lt_def]
  rfl

/-- Explicit bijection between `flatInsertionPFOfRuns n (oneMultiset 0) k` and
`flattenedPermsOfRuns n k`. -/
noncomputable def flatInsertionPFOfRunsZeroEquiv (n k : ℕ) :
    {w // w ∈ flatInsertionPFOfRuns n (oneMultiset 0) k} ≃
      {σ // σ ∈ flattenedPermsOfRuns n k} := by
  have hlen : n + (oneMultiset 0).card = n := by simp
  refine
    { toFun := fun w ↦
        have hwins := (mem_flatInsertionPFOfRuns.mp w.2).1
        have hflat := (mem_flatInsertionPFOfRuns.mp w.2).2.1
        have hrun := (mem_flatInsertionPFOfRuns.mp w.2).2.2
        have hw_ms : wordMultiset w.1 = (Finset.Icc 1 n).val := by
          simpa [oneMultiset_zero] using mem_insertionParkingFunctions_iff_wordMultiset.mp hwins
        have hw_bounds : ∀ i : Fin (n + (oneMultiset 0).card), 1 ≤ w.1 i ∧ w.1 i ≤ n := fun i ↦
          Finset.mem_Icc.mp (Finset.mem_val.mp (hw_ms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩))
        let g : Fin n → Fin n := fun j ↦
          ⟨w.1 (Fin.cast hlen.symm j) - 1, by have := hw_bounds (Fin.cast hlen.symm j); omega⟩
        have hg_inj : Function.Injective g := fun j₁ j₂ hgj ↦ by
          have heq : w.1 (Fin.cast hlen.symm j₁) = w.1 (Fin.cast hlen.symm j₂) := by
            have := congrArg Fin.val hgj; dsimp only [g] at this
            have := (hw_bounds (Fin.cast hlen.symm j₁)).1
            have := (hw_bounds (Fin.cast hlen.symm j₂)).1; omega
          by_contra hne
          have hne' : Fin.cast hlen.symm j₁ ≠ Fin.cast hlen.symm j₂ :=
            fun h ↦ hne (Fin.cast_injective hlen.symm h)
          have hcnt : 2 ≤ (wordMultiset w.1).count (w.1 (Fin.cast hlen.symm j₁)) := by
            rw [count_wordMultiset]
            exact Finset.one_lt_card.mpr
              ⟨Fin.cast hlen.symm j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
               Fin.cast hlen.symm j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩, hne'⟩
          have hcnt1 : (wordMultiset w.1).count (w.1 (Fin.cast hlen.symm j₁)) ≤ 1 := by
            rw [hw_ms]; exact Multiset.nodup_iff_count_le_one.mp (Finset.Icc 1 n).nodup _
          omega
        let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g
          (Finite.injective_iff_bijective.mp hg_inj)
        have hσ_eq : (fun i : Fin (n + (oneMultiset 0).card) ↦ (σ (Fin.cast hlen i) : ℕ) + 1) =
            w.1 := funext fun i ↦ by
          have hb := hw_bounds i
          change (g (Fin.cast hlen i) : ℕ) + 1 = w.1 i
          have hcc : Fin.cast hlen.symm (Fin.cast hlen i) = i := Fin.ext rfl
          dsimp only [g]; rw [hcc]; omega
        ⟨σ, mem_flattenedPermsOfRuns.mpr ⟨fun a b ha hb hab ↦ by
          rw [← hσ_eq] at hflat
          have ha' := (isRunStart_perm_shift hlen σ (Fin.cast hlen.symm a)).mpr (by simpa using ha)
          have hb' := (isRunStart_perm_shift hlen σ (Fin.cast hlen.symm b)).mpr (by simpa using hb)
          exact Nat.le_of_succ_le_succ (hflat ha' hb' hab), by
          rw [← hrun, ← hσ_eq, runCount_def, runCount_def]
          symm
          exact Finset.card_bij (fun i _ ↦ Fin.cast hlen i)
            (fun i hi ↦ mem_runStartFinset.mpr
              ((isRunStart_perm_shift hlen σ i).mp (mem_runStartFinset.mp hi)))
            (fun _ _ _ _ h ↦ Fin.cast_injective hlen h)
            (fun j hj ↦ ⟨Fin.cast hlen.symm j, mem_runStartFinset.mpr
              ((isRunStart_perm_shift hlen σ _).mpr (by simpa using mem_runStartFinset.mp hj)),
              by ext; simp⟩)⟩⟩
      invFun := fun σ ↦
        have hflat := (mem_flattenedPermsOfRuns.mp σ.2).1
        have hrun := (mem_flattenedPermsOfRuns.mp σ.2).2
        let w : Fin (n + (oneMultiset 0).card) → ℕ :=
          fun i ↦ (σ.1 (Fin.cast hlen i) : ℕ) + 1
        have hw_mem : w ∈ insertionParkingFunctions n (oneMultiset 0) := by
          refine mem_insertionParkingFunctions_iff_wordMultiset.mpr ?_
          have hms_eq : (Finset.Icc 1 n).val + oneMultiset 0 = (Finset.Icc 1 n).val := by
            rw [oneMultiset_zero, add_zero]
          rw [hms_eq, wordMultiset_def]
          have hcast : w = (fun x : Fin n ↦ (x : ℕ) + 1) ∘ (σ.1 ∘ Fin.cast hlen) := rfl
          rw [hcast]
          have hmap : (Finset.univ : Finset (Fin (n + (oneMultiset 0).card))).val.map
              ((fun x : Fin n ↦ (x : ℕ) + 1) ∘ (σ.1 ∘ Fin.cast hlen)) =
              (Finset.univ : Finset (Fin n)).val.map (fun x : Fin n ↦ (x : ℕ) + 1) := by
            rw [← Multiset.map_map]; congr 1
            let e : Fin (n + (oneMultiset 0).card) ≃ Fin n :=
              (Fin.castOrderIso hlen).toEquiv.trans σ.1
            have hset : (Finset.univ : Finset (Fin (n + (oneMultiset 0).card))).map e.toEmbedding =
                Finset.univ := by ext j; simp
            simpa [Finset.map_val, e] using congrArg Finset.val hset
          rw [hmap]
          have hIcc : (Finset.univ : Finset (Fin n)).map
              ⟨fun j : Fin n ↦ (j : ℕ) + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩ =
              Finset.Icc 1 n := by
            ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
            exact ⟨fun ⟨j, hj⟩ ↦ by have := j.isLt; change (j : ℕ) + 1 = x at hj; omega,
              fun ⟨h1, hn⟩ ↦ ⟨⟨x - 1, by omega⟩, by change (x - 1) + 1 = x; omega⟩⟩
          exact (Finset.map_val ⟨fun j : Fin n ↦ (j : ℕ) + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩
            Finset.univ).symm.trans (congrArg Finset.val hIcc)
        have hw_flat : IsFlattened w := fun i j hi hj hij ↦ by
          rw [isRunStart_perm_shift hlen σ.1 i] at hi
          rw [isRunStart_perm_shift hlen σ.1 j] at hj
          exact Nat.succ_le_succ (hflat hi hj hij)
        have hw_run : runCount w = k := by
          rw [← hrun, runCount_def, runCount_def]
          exact Finset.card_bij (fun i _ ↦ Fin.cast hlen i)
            (fun i hi ↦ mem_runStartFinset.mpr
              ((isRunStart_perm_shift hlen σ.1 i).mp (mem_runStartFinset.mp hi)))
            (fun _ _ _ _ h ↦ Fin.cast_injective hlen h)
            (fun j hj ↦ ⟨Fin.cast hlen.symm j, mem_runStartFinset.mpr
              ((isRunStart_perm_shift hlen σ.1 _).mpr (by simpa using mem_runStartFinset.mp hj)),
              by ext; simp⟩)
        ⟨w, mem_flatInsertionPFOfRuns.mpr ⟨hw_mem, hw_flat, hw_run⟩⟩
      left_inv := fun w ↦ Subtype.ext <| funext fun i ↦ by
        have hwins := (mem_flatInsertionPFOfRuns.mp w.2).1
        have hw_ms : wordMultiset w.1 = (Finset.Icc 1 n).val := by
          simpa [oneMultiset_zero] using mem_insertionParkingFunctions_iff_wordMultiset.mp hwins
        have hw_bounds : ∀ t : Fin (n + (oneMultiset 0).card), 1 ≤ w.1 t ∧ w.1 t ≤ n := fun t ↦
          Finset.mem_Icc.mp (Finset.mem_val.mp (hw_ms ▸ mem_wordMultiset.mpr ⟨t, rfl⟩))
        have hb := hw_bounds i
        change ((w.1 (Fin.cast hlen.symm (Fin.cast hlen i)) - 1 : ℕ)) + 1 = w.1 i
        have hcc : Fin.cast hlen.symm (Fin.cast hlen i) = i := Fin.ext rfl
        rw [hcc]; omega
      right_inv := fun σ ↦ Subtype.ext <| Equiv.ext fun j ↦ by
        simp only [Equiv.ofBijective_apply]
        apply Fin.ext
        change ((σ.1 (Fin.cast hlen (Fin.cast hlen.symm j)) : ℕ) + 1) - 1 = (σ.1 j : ℕ)
        have hcc : Fin.cast hlen (Fin.cast hlen.symm j) = j := Fin.ext rfl
        rw [hcc]; omega }

/-- Explicit bijection between `flatInsertionPFOfRuns n {1} k` and `flattenedPermsOfRuns (n + 1) k`
for all `n, k : ℕ`. -/
noncomputable def flatInsertionPFOfRunsSingletonOneEquiv (n k : ℕ) :
    {w // w ∈ flatInsertionPFOfRuns n {1} k} ≃
      {σ // σ ∈ flattenedPermsOfRuns (n + 1) k} :=
  match n, k with
  | n, 0 =>
    let : IsEmpty {w // w ∈ flatInsertionPFOfRuns n {1} 0} :=
      ⟨fun w ↦ by
        have hpos := runCount_pos_of_pos (by simp : 0 < n + ({1} : Multiset ℕ).card) w.1
        rw [(mem_flatInsertionPFOfRuns.mp w.2).2.2] at hpos
        exact Nat.lt_irrefl 0 hpos⟩
    let : IsEmpty {σ // σ ∈ flattenedPermsOfRuns (n + 1) 0} :=
      ⟨fun σ ↦ by
        have hpos := runCount_pos_of_pos (Nat.succ_pos n) (σ.1 : Fin (n + 1) → Fin (n + 1))
        rw [(mem_flattenedPermsOfRuns.mp σ.2).2] at hpos
        exact Nat.lt_irrefl 0 hpos⟩
    Equiv.equivOfIsEmpty _ _
  | 0, 1 =>
    let w₀ : Fin (0 + ({1} : Multiset ℕ).card) → ℕ := fun _ ↦ 1
    have hw₀ : w₀ ∈ flatInsertionPFOfRuns 0 {1} 1 := by
      refine mem_flatInsertionPFOfRuns.mpr ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr ?_,
        isFlattened_one _, by decide⟩
      simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.empty_val, zero_add]
      decide
    have hσ₀ : (1 : Equiv.Perm (Fin 1)) ∈ flattenedPermsOfRuns 1 1 :=
      mem_flattenedPermsOfRuns.mpr ⟨isFlattened_one _, by decide⟩
    { toFun := fun _ ↦ ⟨1, hσ₀⟩
      invFun := fun _ ↦ ⟨w₀, hw₀⟩
      left_inv := fun w ↦ Subtype.ext <| funext fun i ↦ by
        have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp
          (mem_flatInsertionPFOfRuns.mp w.2).1
        simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.empty_val, zero_add] at hms
        have hm : w.1 i ∈ ({1} : Multiset ℕ) := by
          have hmem : w.1 i ∈ wordMultiset w.1 := mem_wordMultiset.mpr ⟨i, rfl⟩
          rwa [hms] at hmem
        exact (Multiset.mem_singleton.mp hm).symm
      right_inv := fun σ ↦ Subtype.ext <| Equiv.ext fun i ↦ by
        exact Fin.ext (by have := (σ.1 i).isLt; have := ((1 : Equiv.Perm (Fin 1)) i).isLt; omega) }
  | 0, j + 2 =>
    let : IsEmpty {w // w ∈ flatInsertionPFOfRuns 0 {1} (j + 2)} :=
      ⟨fun w ↦ by
        have hle := runCount_le w.1
        rw [(mem_flatInsertionPFOfRuns.mp w.2).2.2] at hle
        simp at hle⟩
    let : IsEmpty {σ // σ ∈ flattenedPermsOfRuns 1 (j + 2)} :=
      ⟨fun σ ↦ by
        have hle := runCount_le (σ.1 : Fin 1 → Fin 1)
        rw [(mem_flattenedPermsOfRuns.mp σ.2).2] at hle
        omega⟩
    Equiv.equivOfIsEmpty _ _
  | m + 1, j + 1 =>
    let e₁ : {w // w ∈ flatInsertionPFOfRuns (m + 1) {1} (j + 1)} ≃
        {w // w ∈ flatInsertionPFOfRuns (m + 1) (oneMultiset 1) (j + 1)} :=
      { toFun := fun w ↦ ⟨w.1, by
          have hw := mem_flatInsertionPFOfRuns.mp w.2
          refine mem_flatInsertionPFOfRuns.mpr
            ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr ?_, hw.2.1, hw.2.2⟩
          exact (mem_insertionParkingFunctions_iff_wordMultiset.mp hw.1).trans
            (congrArg ((Finset.Icc 1 (m + 1)).val + ·) oneMultiset_one.symm)⟩
        invFun := fun w ↦ ⟨w.1, by
          have hw := mem_flatInsertionPFOfRuns.mp w.2
          refine mem_flatInsertionPFOfRuns.mpr
            ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr ?_, hw.2.1, hw.2.2⟩
          exact (mem_insertionParkingFunctions_iff_wordMultiset.mp hw.1).trans
            (congrArg ((Finset.Icc 1 (m + 1)).val + ·) oneMultiset_one)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    e₁.trans ((rkBellPartitionsEquiv j m 1).symm.trans
      ((Equiv.subtypeEquivRight fun P ↦ by simp).trans
        ((rkBellPartitionsEquiv j (m + 1) 0).trans
          (flatInsertionPFOfRunsZeroEquiv (m + 2) (j + 1)))))

/-- Equinumerosity of `1`-insertion flattened parking functions and flattened permutations:
$f(\{1\}; n, k) = f_{n + 1, k}$ for all `n, k : ℕ`. -/
theorem flatInsCountRuns_singleton_one_eq_flattenedPermCount (n k : ℕ) :
    flatInsCountRuns {1} n k = flattenedPermCount (n + 1) k := by
  rw [flatInsCountRuns_def, flattenedPermCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (flatInsertionPFOfRunsSingletonOneEquiv n k)

/-- Binomial recurrence for `{1}`-insertion flattened parking functions: for `1 ≤ n` and `1 ≤ k`,
$f(\{1\}; n + 1, k) = f_{n + 1, k} + \sum_{i = 1}^{n} \binom{n}{i} f_{n - i + 1, k - 1}$. -/
theorem flatInsCountRuns_singleton_one_rec_binom {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    flatInsCountRuns {1} (n + 1) k =
      flattenedPermCount (n + 1) k +
        ∑ i ∈ Finset.Icc 1 n, Nat.choose n i * flattenedPermCount (n - i + 1) (k - 1) := by
  have hrec := flatInsCountRuns_oneMultiset_rec_binom (n := n + 1) (r := 1) (k := k)
    (le_trans hn (Nat.le_succ n)) le_rfl hk
  rw [oneMultiset_one, Nat.sub_self, Nat.add_sub_cancel,
    flatInsCountRuns_zero_eq_flattenedPermCount] at hrec
  rw [hrec]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  rw [flatInsCountRuns_zero_eq_flattenedPermCount, show n + 1 - i = n - i + 1 by omega]

/-- Binomial recurrence for `{1}`-insertion flattened parking functions under `1 ≤ k < n`:
$f(\{1\}; n + 1, k) = f_{n + 1, k} + \sum_{i = 1}^{n} \binom{n}{i} f_{n - i + 1, k - 1}$. -/
theorem flatInsCountRuns_singleton_one_binom_rec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    flatInsCountRuns {1} (n + 1) k =
      flattenedPermCount (n + 1) k +
        ∑ i ∈ Finset.Icc 1 n, Nat.choose n i * flattenedPermCount (n - i + 1) (k - 1) :=
  flatInsCountRuns_singleton_one_rec_binom (hk.trans hkn.le) hk

/-! ### First-run recurrence for `{1}`-insertion flattened parking functions -/

/-- First-run recurrence for `{1}`-insertion flattened parking functions: for `2 ≤ k < n`,
$f(\{1\}; n, k) = \sum_{m = 1}^{n - 1} \bigl(\binom{n}{m} - 1\bigr) f_{m, k - 1}$. -/
theorem flatInsCountRuns_singleton_one_rec_firstRun {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    flatInsCountRuns {1} n k =
      ∑ m ∈ Finset.Icc 1 (n - 1), (Nat.choose n m - 1) * flattenedPermCount m (k - 1) := by
  rw [flatInsCountRuns_singleton_one_eq_flattenedPermCount,
    flattenedPermCount_rec_firstRun hk (by omega : k < n + 1),
    show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega]

/-- Complementary-indexed form of the first-run recurrence for `{1}`-insertion flattened parking
functions: for `2 ≤ k < n`,
$f(\{1\}; n, k) = \sum_{m = 1}^{n - 1} \bigl(\binom{n}{m} - 1\bigr) f_{n - m, k - 1}$. -/
theorem flatInsCountRuns_singleton_one_rec_firstRun_sub {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    flatInsCountRuns {1} n k =
      ∑ m ∈ Finset.Icc 1 (n - 1),
        (Nat.choose n m - 1) * flattenedPermCount (n - m) (k - 1) := by
  rw [flatInsCountRuns_singleton_one_rec_firstRun hk hkn]
  refine Finset.sum_bij (fun m _ ↦ n - m)
    (fun m hm ↦ by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
                   exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun m₁ hm₁ m₂ hm₂ _ ↦ by
      have := (Finset.mem_Icc.mp hm₁).2; have := (Finset.mem_Icc.mp hm₂).2; omega)
    (fun m' hm' ↦ by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm'
                     exact ⟨n - m', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun m hm ↦ by
      obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hm
      rw [Nat.choose_symm (by omega), show n - (n - m) = m by omega])

/-! ### Max-entry 4-subset partition and three-term recurrence for $r = 1$ -/

/-- In any word `w ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset 1) k` with `1 ≤ n`, `w` contains
only two ones and starts with `1`, so containing the contiguous subword `1 (n + 1) 1` is
equivalent to beginning with `1 (n + 1) 1`. -/
theorem containsSubword3_one_max_one_iff_beginsWith3 {n k : ℕ} (hn : 1 ≤ n)
    {w : Fin (n + 1 + (oneMultiset 1).card) → ℕ}
    (hw : w ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset 1) k) :
    ContainsSubword3 w 1 (n + 1) 1 ↔ BeginsWith3 w 1 (n + 1) 1 := by
  refine ⟨fun hc ↦ ?_, BeginsWith3.containsSubword3⟩
  obtain ⟨i, hi, hi1, hmid, hi2⟩ := hc
  have hpos : 0 < n + 1 + (oneMultiset 1).card := by omega
  have hw0 : w ⟨0, hpos⟩ = 1 :=
    apply_zero_eq_one_of_mem_flatInsertionPF_oneMultiset
      (mem_flatInsertionPF.mpr ⟨(mem_flatInsertionPFOfRuns.mp hw).1,
        (mem_flatInsertionPFOfRuns.mp hw).2.1⟩) hpos
  have hcnt : (Finset.univ.filter fun t ↦ w t = 1).card = 2 := by
    have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp
      (mem_flatInsertionPFOfRuns.mp hw).1
    simpa using card_filter_eq_one_ms (by omega : 1 ≤ n + 1) hms
  have hi_zero : i.1 = 0 := by
    by_contra hne
    have h0eq : (0 : Fin (n + 1 + (oneMultiset 1).card)) = ⟨0, hpos⟩ := rfl
    have hsub : ({0, i, ⟨i.1 + 2, hi⟩} : Finset (Fin (n + 1 + (oneMultiset 1).card))) ⊆
        Finset.univ.filter fun t ↦ w t = 1 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0eq ▸ hw0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩
    have hne0i : (0 : Fin (n + 1 + (oneMultiset 1).card)) ≠ i :=
      fun h ↦ hne (congrArg Fin.val h).symm
    have hne02 : (0 : Fin (n + 1 + (oneMultiset 1).card)) ≠ ⟨i.1 + 2, hi⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this
    have hnei2 : i ≠ ⟨i.1 + 2, hi⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this
    have hnot0 : (0 : Fin (n + 1 + (oneMultiset 1).card)) ∉ ({i, ⟨i.1 + 2, hi⟩} : Finset _) := by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne0i, hne02⟩
    have hcard3 :
        ({0, i, ⟨i.1 + 2, hi⟩} : Finset (Fin (n + 1 + (oneMultiset 1).card))).card = 3 := by
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_pair hnei2]
    have h3le := hcard3 ▸ (Finset.card_le_card hsub).trans_eq hcnt
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · convert hi1 using 2; exact Fin.ext hi_zero.symm
  · convert hmid using 2; exact Fin.ext (by dsimp only; omega)
  · convert hi2 using 2; exact Fin.ext (by dsimp only; omega)

/-- Subset of $\mathrm{flat}_k(\mathcal{PF}_{n + 1}(\{1\}))$ consisting of words beginning with
the three-letter prefix `1 (n + 1) 1`. -/
def maxBeginsBetweenOnesSubset (n k : ℕ) :
    Finset (Fin (n + 1 + ({1} : Multiset ℕ).card) → ℕ) :=
  (flatInsertionPFOfRuns (n + 1) {1} k).filter fun w ↦ BeginsWith3 w 1 (n + 1) 1

/-- Definitional expansion of `maxBeginsBetweenOnesSubset`. -/
theorem maxBeginsBetweenOnesSubset_def (n k : ℕ) :
    maxBeginsBetweenOnesSubset n k =
      (flatInsertionPFOfRuns (n + 1) {1} k).filter fun w ↦ BeginsWith3 w 1 (n + 1) 1 := by
  rfl

/-- Membership characterization for `maxBeginsBetweenOnesSubset`. -/
@[simp, grind =]
theorem mem_maxBeginsBetweenOnesSubset {n k : ℕ}
    {w : Fin (n + 1 + ({1} : Multiset ℕ).card) → ℕ} :
    w ∈ maxBeginsBetweenOnesSubset n k ↔
      w ∈ flatInsertionPFOfRuns (n + 1) {1} k ∧ BeginsWith3 w 1 (n + 1) 1 := by
  simp [maxBeginsBetweenOnesSubset_def]

private lemma mem_flatInsertionPFOfRuns_oneMultiset_one_iff {n k : ℕ}
    {w : Fin (n + ({1} : Multiset ℕ).card) → ℕ} :
    w ∈ flatInsertionPFOfRuns n (oneMultiset 1) k ↔ w ∈ flatInsertionPFOfRuns n {1} k := by
  let w' : Fin (n + (oneMultiset 1).card) → ℕ := w
  change w' ∈ flatInsertionPFOfRuns n (oneMultiset 1) k ↔ w ∈ flatInsertionPFOfRuns n {1} k
  constructor
  · intro hw
    have h := mem_flatInsertionPFOfRuns.mp hw
    refine mem_flatInsertionPFOfRuns.mpr
      ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr ?_, h.2.1, h.2.2⟩
    exact (mem_insertionParkingFunctions_iff_wordMultiset.mp h.1).trans
      (congrArg ((Finset.Icc 1 n).val + ·) oneMultiset_one)
  · intro hw
    have h := mem_flatInsertionPFOfRuns.mp hw
    refine mem_flatInsertionPFOfRuns.mpr
      ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr ?_, h.2.1, h.2.2⟩
    exact (mem_insertionParkingFunctions_iff_wordMultiset.mp h.1).trans
      (congrArg ((Finset.Icc 1 n).val + ·) oneMultiset_one.symm)

/-- For `r = 1` and `1 ≤ n`, `maxBeginsBetweenOnesSubset n k` equals
`maxBetweenOnesSubset n 1 k`. -/
theorem maxBeginsBetweenOnesSubset_eq_maxBetweenOnesSubset {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    maxBeginsBetweenOnesSubset n k = maxBetweenOnesSubset n 1 k := by
  ext w
  let w' : Fin (n + 1 + (oneMultiset 1).card) → ℕ := w
  have h1 : w ∈ maxBeginsBetweenOnesSubset n k ↔
      w ∈ flatInsertionPFOfRuns (n + 1) {1} k ∧ BeginsWith3 w 1 (n + 1) 1 :=
    mem_maxBeginsBetweenOnesSubset
  have h2 : w' ∈ maxBetweenOnesSubset n 1 k ↔
      w' ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset 1) k ∧
        ContainsSubword3 w' 1 (n + 1) 1 :=
    mem_maxBetweenOnesSubset
  change w ∈ maxBeginsBetweenOnesSubset n k ↔ w' ∈ maxBetweenOnesSubset n 1 k
  rw [h1, h2]
  exact ⟨fun ⟨hw, hb⟩ ↦
      ⟨mem_flatInsertionPFOfRuns_oneMultiset_one_iff.mpr hw, hb.containsSubword3⟩,
    fun ⟨hw, hc⟩ ↦
      ⟨mem_flatInsertionPFOfRuns_oneMultiset_one_iff.mp hw,
        (containsSubword3_one_max_one_iff_beginsWith3 hn hw).mp hc⟩⟩

/-- For `1 ≤ n`, the four max-entry subsets of $\mathrm{flat}_k(\mathcal{PF}_{n + 1}(\{1\}))$ are
pairwise disjoint. -/
theorem disjoint_oneInsertion_maxSubsets {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Disjoint (maxEndSubset n 1 k) (maxBeginsBetweenOnesSubset n k) ∧
      Disjoint (maxEndSubset n 1 k) (maxAscentSubset n 1 k) ∧
      Disjoint (maxEndSubset n 1 k) (maxDescentSubset n 1 k) ∧
      Disjoint (maxBeginsBetweenOnesSubset n k) (maxAscentSubset n 1 k) ∧
      Disjoint (maxBeginsBetweenOnesSubset n k) (maxDescentSubset n 1 k) ∧
      Disjoint (maxAscentSubset n 1 k) (maxDescentSubset n 1 k) := by
  rw [maxBeginsBetweenOnesSubset_eq_maxBetweenOnesSubset hn k]
  exact disjoint_maxSubsets hn 1 k

/-- For `1 ≤ n`, the four max-entry subsets partition
$\mathrm{flat}_k(\mathcal{PF}_{n + 1}(\{1\}))$. -/
theorem union_oneInsertion_maxSubsets_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    maxEndSubset n 1 k ∪ maxBeginsBetweenOnesSubset n k ∪
        maxAscentSubset n 1 k ∪ maxDescentSubset n 1 k =
      flatInsertionPFOfRuns (n + 1) {1} k := by
  have hpart := union_maxSubsets_eq_flatInsertionPFOfRuns hn 1 k
  rw [← maxBeginsBetweenOnesSubset_eq_maxBetweenOnesSubset hn k] at hpart
  ext w
  let w' : Fin (n + 1 + (oneMultiset 1).card) → ℕ := w
  have hw_mem : w' ∈ maxEndSubset n 1 k ∪ maxBeginsBetweenOnesSubset n k ∪
      maxAscentSubset n 1 k ∪ maxDescentSubset n 1 k ↔
      w' ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset 1) k := by rw [hpart]
  exact hw_mem.trans mem_flatInsertionPFOfRuns_oneMultiset_one_iff

/-- Enumeration of cases `(1)` and `(4)` for `{1}`-insertion: for `1 ≤ n`,
$\lvert\text{case (1)} \cup \text{case (4)}\rvert = k \cdot f(\{1\}; n, k)$. -/
theorem card_oneInsertion_maxEnd_union_maxDescent {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (maxEndSubset n 1 k ∪ maxDescentSubset n 1 k).card = k * flatInsCountRuns {1} n k := by
  rw [card_maxEnd_union_maxDescent hn 1 k, oneMultiset_one]

/-- Enumeration of case `(3)` for `{1}`-insertion: for `1 ≤ n` and `1 ≤ k`,
$\lvert\text{case (3)}\rvert = (n - 1) \cdot f(\{1\}; n - 1, k - 1)$. -/
theorem card_oneInsertion_maxAscentSubset {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (maxAscentSubset n 1 k).card = (n - 1) * flatInsCountRuns {1} (n - 1) (k - 1) := by
  rw [card_maxAscentSubset hn hk, oneMultiset_one]

/-- Enumeration of case `(2)` for `{1}`-insertion: for `1 ≤ n` and `1 ≤ k`,
$\lvert\text{case (2)}\rvert = f_{n, k - 1}$. -/
theorem card_maxBeginsBetweenOnesSubset {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (maxBeginsBetweenOnesSubset n k).card = flattenedPermCount n (k - 1) := by
  have hcard : (maxBeginsBetweenOnesSubset n k).card = (maxBetweenOnesSubset n 1 k).card :=
    congrArg Finset.card (maxBeginsBetweenOnesSubset_eq_maxBetweenOnesSubset hn k)
  rw [hcard, card_maxBetweenOnesSubset hn hk, Nat.sub_self, one_mul,
    flatInsCountRuns_zero_eq_flattenedPermCount]

/-- Three-term recurrence for `{1}`-insertion flattened parking functions: for `1 ≤ n` and
`1 ≤ k`,
$f(\{1\}; n + 1, k) = k \cdot f(\{1\}; n, k) + (n - 1) \cdot f(\{1\}; n - 1, k - 1) +
f_{n, k - 1}$. -/
theorem flatInsCountRuns_singleton_one_succ_rec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    flatInsCountRuns {1} (n + 1) k =
      k * flatInsCountRuns {1} n k + (n - 1) * flatInsCountRuns {1} (n - 1) (k - 1) +
        flattenedPermCount n (k - 1) := by
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_oneInsertion_maxSubsets hn k
  rw [maxBeginsBetweenOnesSubset_eq_maxBetweenOnesSubset hn k] at hd12 hd23 hd24
  have hd_a : Disjoint (maxEndSubset n 1 k ∪ maxDescentSubset n 1 k) (maxAscentSubset n 1 k) :=
    Finset.disjoint_union_left.mpr ⟨hd13, hd34.symm⟩
  have hd_b : Disjoint ((maxEndSubset n 1 k ∪ maxDescentSubset n 1 k) ∪ maxAscentSubset n 1 k)
      (maxBetweenOnesSubset n 1 k) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd12, hd24.symm⟩, hd23.symm⟩
  have hunion' : (maxEndSubset n 1 k ∪ maxDescentSubset n 1 k) ∪
      maxAscentSubset n 1 k ∪ maxBetweenOnesSubset n 1 k =
      maxEndSubset n 1 k ∪ maxBetweenOnesSubset n 1 k ∪
        maxAscentSubset n 1 k ∪ maxDescentSubset n 1 k := by
    ext w
    simp only [Finset.mem_union]
    tauto
  have hpart_card : (flatInsertionPFOfRuns (n + 1) {1} k).card =
      (flatInsertionPFOfRuns (n + 1) (oneMultiset 1) k).card := by
    rw [← flatInsCountRuns_def, ← flatInsCountRuns_def, oneMultiset_one]
  have hcard_union : (flatInsertionPFOfRuns (n + 1) {1} k).card =
      (maxEndSubset n 1 k ∪ maxDescentSubset n 1 k).card + (maxAscentSubset n 1 k).card +
        (maxBeginsBetweenOnesSubset n k).card := by
    have hcard_b := congrArg Finset.card (maxBeginsBetweenOnesSubset_eq_maxBetweenOnesSubset hn k)
    rw [hpart_card, ← union_maxSubsets_eq_flatInsertionPFOfRuns hn 1 k, ← hunion',
      Finset.card_union_of_disjoint hd_b, Finset.card_union_of_disjoint hd_a, hcard_b]
    rfl
  rw [flatInsCountRuns_def, hcard_union, card_oneInsertion_maxEnd_union_maxDescent hn k,
    card_oneInsertion_maxAscentSubset hn hk, card_maxBeginsBetweenOnesSubset hn hk]

/-- Three-term recurrence for `{1}`-insertion flattened parking functions under `1 ≤ k < n`:
$f(\{1\}; n + 1, k) = k \cdot f(\{1\}; n, k) + (n - 1) \cdot f(\{1\}; n - 1, k - 1) +
f_{n, k - 1}$. -/
theorem flatInsCountRuns_singleton_one_rec_threeTerm {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    flatInsCountRuns {1} (n + 1) k =
      k * flatInsCountRuns {1} n k + (n - 1) * flatInsCountRuns {1} (n - 1) (k - 1) +
        flattenedPermCount n (k - 1) :=
  flatInsCountRuns_singleton_one_succ_rec (hk.trans hkn.le) hk

/-! ### Concrete example at `n + 1 = 4`, `k = 3` -/

/-- Concrete evaluation $f(\{1\}; 3, 3) = 0$. -/
theorem flatInsCountRuns_singleton_one_three_three : flatInsCountRuns {1} 3 3 = 0 := by
  rw [flatInsCountRuns_singleton_one_eq_flattenedPermCount]
  exact flattenedPermCount_eq_zero_of_two_mul_sub_one_gt (by decide)

/-- Concrete evaluation $f(\{1\}; 2, 2) = 1$. -/
theorem flatInsCountRuns_singleton_one_two_two : flatInsCountRuns {1} 2 2 = 1 := by
  rw [flatInsCountRuns_singleton_one_eq_flattenedPermCount, flattenedPermCount_three_two]

/-- Concrete evaluation $f(\{1\}; 4, 3) = 3$. -/
theorem flatInsCountRuns_singleton_one_four_three : flatInsCountRuns {1} 4 3 = 3 := by
  rw [flatInsCountRuns_singleton_one_succ_rec (by decide) (by decide),
    flatInsCountRuns_singleton_one_three_three, flatInsCountRuns_singleton_one_two_two,
    flattenedPermCount_three_two]

/-- The unique element of $\mathrm{flat}_2(\mathcal{PF}_2(\{1\}))$ is `121`. -/
theorem flatInsertionPFOfRuns_two_singleton_one_two :
    flatInsertionPFOfRuns 2 {1} 2 =
      {(![1, 2, 1] : Fin (2 + ({1} : Multiset ℕ).card) → ℕ)} := by
  have hms : wordMultiset (![1, 2, 1] : Fin 3 → ℕ) = (Finset.Icc 1 2).val + {1} := by decide
  have hf : IsFlattened (![1, 2, 1] : Fin 3 → ℕ) := by decide
  have hr : runCount (![1, 2, 1] : Fin 3 → ℕ) = 2 := by decide
  have hw : (![1, 2, 1] : Fin (2 + ({1} : Multiset ℕ).card) → ℕ) ∈
      flatInsertionPFOfRuns 2 {1} 2 :=
    mem_flatInsertionPFOfRuns.mpr
      ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms, hf, hr⟩
  have hsub : ({(![1, 2, 1] : Fin (2 + ({1} : Multiset ℕ).card) → ℕ)} : Finset _) ⊆
      flatInsertionPFOfRuns 2 {1} 2 := Finset.singleton_subset_iff.mpr hw
  have hcard : (flatInsertionPFOfRuns 2 {1} 2).card ≤
      ({(![1, 2, 1] : Fin (2 + ({1} : Multiset ℕ).card) → ℕ)} : Finset _).card := by
    rw [Finset.card_singleton, ← flatInsCountRuns_def, flatInsCountRuns_singleton_one_two_two]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma maxEnd_union_maxDescent_three_one_three_eq_empty :
    maxEndSubset 3 1 3 ∪ maxDescentSubset 3 1 3 = ∅ := by
  rw [← Finset.card_eq_zero, card_oneInsertion_maxEnd_union_maxDescent (by decide) 3,
    flatInsCountRuns_singleton_one_three_three, mul_zero]

/-- In $\mathrm{flat}_3(\mathcal{PF}_4(\{1\}))$, there are no words ending in `4`. -/
theorem maxEndSubset_three_one_three : maxEndSubset 3 1 3 = ∅ :=
  (Finset.union_eq_empty.mp maxEnd_union_maxDescent_three_one_three_eq_empty).1

/-- In $\mathrm{flat}_3(\mathcal{PF}_4(\{1\}))$, there are no words containing `a 4 b` with `a > b`.
-/
theorem maxDescentSubset_three_one_three : maxDescentSubset 3 1 3 = ∅ :=
  (Finset.union_eq_empty.mp maxEnd_union_maxDescent_three_one_three_eq_empty).2

/-- In $\mathrm{flat}_3(\mathcal{PF}_4(\{1\}))$, the unique word beginning with `141` is `14132`.
-/
theorem maxBeginsBetweenOnesSubset_three_three :
    maxBeginsBetweenOnesSubset 3 3 =
      {(![1, 4, 1, 3, 2] : Fin (3 + 1 + ({1} : Multiset ℕ).card) → ℕ)} := by
  have hms : wordMultiset (![1, 4, 1, 3, 2] : Fin 5 → ℕ) = (Finset.Icc 1 4).val + {1} := by
    decide
  have hf : IsFlattened (![1, 4, 1, 3, 2] : Fin 5 → ℕ) := by decide
  have hr : runCount (![1, 4, 1, 3, 2] : Fin 5 → ℕ) = 3 := by decide
  have hb : BeginsWith3 (![1, 4, 1, 3, 2] : Fin 5 → ℕ) 1 4 1 := by decide
  have hw_mem : (![1, 4, 1, 3, 2] : Fin (3 + 1 + ({1} : Multiset ℕ).card) → ℕ) ∈
      maxBeginsBetweenOnesSubset 3 3 :=
    mem_maxBeginsBetweenOnesSubset.mpr
      ⟨mem_flatInsertionPFOfRuns.mpr
        ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms, hf, hr⟩, hb⟩
  have hsub : ({(![1, 4, 1, 3, 2] : Fin (3 + 1 + ({1} : Multiset ℕ).card) → ℕ)} : Finset _) ⊆
      maxBeginsBetweenOnesSubset 3 3 := Finset.singleton_subset_iff.mpr hw_mem
  have hcard : (maxBeginsBetweenOnesSubset 3 3).card ≤
      ({(![1, 4, 1, 3, 2] : Fin (3 + 1 + ({1} : Multiset ℕ).card) → ℕ)} : Finset _).card := by
    rw [Finset.card_singleton, card_maxBeginsBetweenOnesSubset (by decide) (by decide),
      flattenedPermCount_three_two]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- In $\mathrm{flat}_3(\mathcal{PF}_4(\{1\}))$, the words containing `a 4 b` with `a < b` are
precisely `13142` and `12143`. -/
theorem maxAscentSubset_three_one_three :
    maxAscentSubset 3 1 3 =
      {(![1, 3, 1, 4, 2] : Fin (3 + 1 + (oneMultiset 1).card) → ℕ),
       (![1, 2, 1, 4, 3] : Fin (3 + 1 + (oneMultiset 1).card) → ℕ)} := by
  have hms₂ : wordMultiset (![1, 3, 1, 4, 2] : Fin 5 → ℕ) =
      (Finset.Icc 1 4).val + oneMultiset 1 := by decide
  have hf₂ : IsFlattened (![1, 3, 1, 4, 2] : Fin 5 → ℕ) := by decide
  have hr₂ : runCount (![1, 3, 1, 4, 2] : Fin 5 → ℕ) = 3 := by decide
  have hms₃ : wordMultiset (![1, 2, 1, 4, 3] : Fin 5 → ℕ) =
      (Finset.Icc 1 4).val + oneMultiset 1 := by decide
  have hf₃ : IsFlattened (![1, 2, 1, 4, 3] : Fin 5 → ℕ) := by decide
  have hr₃ : runCount (![1, 2, 1, 4, 3] : Fin 5 → ℕ) = 3 := by decide
  have hw₂_mem : (![1, 3, 1, 4, 2] : Fin (3 + 1 + (oneMultiset 1).card) → ℕ) ∈
      maxAscentSubset 3 1 3 :=
    mem_maxAscentSubset.mpr
      ⟨mem_flatInsertionPFOfRuns.mpr
        ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms₂, hf₂, hr₂⟩,
       1, 2, by decide, ⟨⟨2, by decide⟩, by decide, rfl, rfl, rfl⟩⟩
  have hw₃_mem : (![1, 2, 1, 4, 3] : Fin (3 + 1 + (oneMultiset 1).card) → ℕ) ∈
      maxAscentSubset 3 1 3 :=
    mem_maxAscentSubset.mpr
      ⟨mem_flatInsertionPFOfRuns.mpr
        ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms₃, hf₃, hr₃⟩,
       1, 3, by decide, ⟨⟨2, by decide⟩, by decide, rfl, rfl, rfl⟩⟩
  have hne : (![1, 3, 1, 4, 2] : Fin (3 + 1 + (oneMultiset 1).card) → ℕ) ≠
      ![1, 2, 1, 4, 3] := fun h ↦ by
    have h1 := congrFun h 1
    simp at h1
  have hsub : ({(![1, 3, 1, 4, 2] : Fin (3 + 1 + (oneMultiset 1).card) → ℕ),
      ![1, 2, 1, 4, 3]} : Finset _) ⊆ maxAscentSubset 3 1 3 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hw₂_mem
    · rw [Finset.mem_singleton.mp hw']; exact hw₃_mem
  have hcard : (maxAscentSubset 3 1 3).card ≤
      ({(![1, 3, 1, 4, 2] : Fin (3 + 1 + (oneMultiset 1).card) → ℕ),
        ![1, 2, 1, 4, 3]} : Finset _).card := by
    rw [Finset.card_pair hne, card_oneInsertion_maxAscentSubset (by decide) (by decide),
      flatInsCountRuns_singleton_one_two_two]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- Explicit enumeration of $\mathrm{flat}_3(\mathcal{PF}_4(\{1\})) = \{14132, 13142, 12143\}$.
-/
theorem flatInsertionPFOfRuns_four_singleton_one_three :
    flatInsertionPFOfRuns 4 {1} 3 =
      {(![1, 4, 1, 3, 2] : Fin (4 + ({1} : Multiset ℕ).card) → ℕ),
       (![1, 3, 1, 4, 2] : Fin (4 + ({1} : Multiset ℕ).card) → ℕ),
       (![1, 2, 1, 4, 3] : Fin (4 + ({1} : Multiset ℕ).card) → ℕ)} := by
  rw [← union_oneInsertion_maxSubsets_eq (by decide : 1 ≤ 3) 3,
    maxEndSubset_three_one_three, maxBeginsBetweenOnesSubset_three_three,
    maxAscentSubset_three_one_three, maxDescentSubset_three_one_three]
  simp only [Finset.union_empty]
  rfl

end

end Papers.arxiv_2210_14206
