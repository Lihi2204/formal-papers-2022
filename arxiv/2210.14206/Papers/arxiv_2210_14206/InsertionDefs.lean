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

public import Papers.arxiv_2210_14206.Defs

/-!
# Insertion Parking Functions and $(r, k)$-Bell Set Partitions

This module defines $\mathcal{S}$-insertion words, $\mathcal{S}$-insertion parking functions,
flattened $\mathcal{S}$-insertion parking functions, the all-ones multiset $\mathbf{1}_r$,
zero-indexed transport, and the set-partition families $T(n, k)$, $B(n, r)$, and $B_k(n, r)$ from
Elder, Harris, Markman, Tahir, and Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`).

## Main declarations

* **$\mathcal{S}$-insertion parking functions**:
  * `wordMultiset`, `insertionWords`, `insertionParkingFunctions`,
    `mem_insertionParkingFunctions_iff_wordMultiset`,
    `entry_bounds_of_mem_insertionParkingFunctions`.
  * `flatInsertionPF`, `flatInsertionPFOfRuns`, `flatInsCount`, `flatInsCountRuns`,
    `flatInsCountRuns_eq_zero_of_lt`, `sum_flatInsCountRuns_eq_flatInsCount`.
  * `oneMultiset`, `toZeroIndexed`, `flatInsCountRuns_zero_eq_flattenedPermCount`.
* **Set partitions and $(r, k)$-Bell numbers**:
  * `setPartitionsGeTwo`, `setPartitionGeTwoCount`, `rBellPartitions`, `rkBellPartitions`,
    `rBellCount`, `rkBellCount`, `sum_rkBellCount_eq_rBellCount`.
* **Concrete witnesses**:
  * `mem_insertionWords_witness_1112`, `mem_insertionWords_witness_1121`,
    `mem_insertionWords_witness_1211`, `not_mem_insertionWords_witness_2111`.

## Source correspondence

* `main.tex`:
  * Section 1 & Section 3 (`\label{def:S_Insertion_Parking_Fun}`, lines 187–204, 276–312):
    $\mathcal{S}$-insertion words,
    $\mathcal{S}$-insertion parking functions, flattened subsets, and `toZeroIndexed`.
  * Section 4.1 (lines 756–768): set partitions $T(n, k)$ with $k$ blocks of size at least $2$.
  * Section 4.2 (`\label{def:k_r_bell}`, lines 988–1005): $r$-Bell and $(r, k)$-Bell set partitions
    and numbers $B(n, r)$ and $B_k(n, r)$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_14206

/-! ### Tiny kernel-reducible multiset and indexing definitions -/

section ExposeInsertion

@[expose] public section

/-- The multiset of entries appearing in a word `w : Fin m → ℕ`. -/
def wordMultiset {m : ℕ} (w : Fin m → ℕ) : Multiset ℕ := Finset.univ.val.map w

/-- The multiset $\mathbf{1}_r = \{1, \dots, 1\}$ consisting of `r` copies of `1`. -/
def oneMultiset (r : ℕ) : Multiset ℕ := Multiset.replicate r 1

/-- Shift a one-indexed word `w : Fin m → ℕ` with entries in `{1, …, m}` down by `1` to a
zero-indexed word `Fin m → Fin m`. -/
def toZeroIndexed {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ m) : Fin m → Fin m :=
  fun i ↦ ⟨w i - 1, by have := (hw i).1; have := (hw i).2; omega⟩

end

end ExposeInsertion

public section

/-! ### $\mathcal{S}$-insertion parking functions and one-multisets -/

theorem wordMultiset_def {m : ℕ} (w : Fin m → ℕ) : wordMultiset w = Finset.univ.val.map w := rfl

@[simp, grind =]
theorem card_wordMultiset {m : ℕ} (w : Fin m → ℕ) : (wordMultiset w).card = m := by
  simp [wordMultiset_def]

@[simp, grind =]
theorem mem_wordMultiset {m : ℕ} {w : Fin m → ℕ} {x : ℕ} :
    x ∈ wordMultiset w ↔ ∃ i : Fin m, w i = x := by simp [wordMultiset_def]

@[simp, grind =]
theorem count_wordMultiset {m : ℕ} (w : Fin m → ℕ) (x : ℕ) :
    (wordMultiset w).count x = (Finset.univ.filter fun i : Fin m ↦ w i = x).card := by
  rw [wordMultiset_def, Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 2; ext i; exact eq_comm

@[simp, grind =]
theorem wordMultiset_comp_equiv {m : ℕ} (w : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    wordMultiset (w ∘ σ) = wordMultiset w := by
  ext x
  simp only [count_wordMultiset, Function.comp_apply]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ σ.injective h) (fun i hi ↦ ⟨σ.symm i, by simpa using hi, by simp⟩)

private lemma le_fold_max_of_mem {S : Multiset ℕ} {x : ℕ} (hx : x ∈ S) :
    x ≤ S.fold max 0 := by
  induction S using Multiset.induction_on with
  | empty => simp at hx
  | cons a s ih =>
    rw [Multiset.fold_cons_left]
    rcases Multiset.mem_cons.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

private lemma apply_lt_bound_of_insertion {n : ℕ} {S : Multiset ℕ}
    {π : Equiv.Perm (Fin n)} {w : Fin (n + S.card) → ℕ}
    (hw : ∃ (I : Finset (Fin (n + S.card))) (hI : I.card = n),
      (∀ j : Fin n, w (I.orderEmbOfFin hI j) = (π j : ℕ) + 1) ∧ Iᶜ.val.map w = S)
    (i : Fin (n + S.card)) :
    w i < max n (S.fold max 0) + 1 := by
  obtain ⟨I, hI, hwI, hwIc⟩ := hw
  by_cases hi : i ∈ I
  · have hmem : i ∈ Set.range (I.orderEmbOfFin hI) := by
      rw [Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨j, rfl⟩ := hmem
    rw [hwI j]
    have := (π j).isLt; have : n ≤ max n (S.fold max 0) := le_max_left _ _; omega
  · have hle : w i ≤ S.fold max 0 :=
      le_fold_max_of_mem (hwIc ▸ Multiset.mem_map_of_mem w (Finset.mem_compl.mpr hi))
    have : S.fold max 0 ≤ max n (S.fold max 0) := le_max_right _ _; omega

/-- The finset $\mathcal{I}(\mathcal{S}, \pi)$ of words `w : Fin (n + S.card) → ℕ` formed by
inserting the elements of the multiset `S` into the one-line word `(π 0 + 1) … (π (n - 1) + 1)`
of `π : Equiv.Perm (Fin n)` in all possible positions. -/
def insertionWords (n : ℕ) (S : Multiset ℕ) (π : Equiv.Perm (Fin n)) :
    Finset (Fin (n + S.card) → ℕ) :=
  ((Finset.univ : Finset (Fin (n + S.card) → Fin (max n (S.fold max 0) + 1))).map
    ⟨fun f i ↦ (f i).1, fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)⟩).filter
    fun w ↦ ∃ (I : Finset (Fin (n + S.card))) (hI : I.card = n),
      (∀ j : Fin n, w (I.orderEmbOfFin hI j) = (π j : ℕ) + 1) ∧ Iᶜ.val.map w = S

theorem insertionWords_def (n : ℕ) (S : Multiset ℕ) (π : Equiv.Perm (Fin n)) :
    insertionWords n S π =
      ((Finset.univ : Finset (Fin (n + S.card) → Fin (max n (S.fold max 0) + 1))).map
        ⟨fun f i ↦ (f i).1, fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)⟩).filter
        fun w ↦ ∃ (I : Finset (Fin (n + S.card))) (hI : I.card = n),
          (∀ j : Fin n, w (I.orderEmbOfFin hI j) = (π j : ℕ) + 1) ∧ Iᶜ.val.map w = S := by rfl

/-- Exact membership characterization for `insertionWords`: `w` belongs to
`insertionWords n S π` iff some `n`-element index subset `I` carries the one-indexed permutation
`π + 1` in order while `Iᶜ` carries the multiset `S`. -/
@[simp, grind =]
theorem mem_insertionWords_iff {n : ℕ} {S : Multiset ℕ} {π : Equiv.Perm (Fin n)}
    {w : Fin (n + S.card) → ℕ} :
    w ∈ insertionWords n S π ↔
      ∃ (I : Finset (Fin (n + S.card))) (hI : I.card = n),
        (∀ j : Fin n, w (I.orderEmbOfFin hI j) = (π j : ℕ) + 1) ∧ Iᶜ.val.map w = S := by
  rw [insertionWords_def, Finset.mem_filter, Finset.mem_map]
  exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦
    ⟨⟨fun i ↦ ⟨w i, apply_lt_bound_of_insertion hw i⟩, Finset.mem_univ _, by rfl⟩, hw⟩⟩

/-- The finset $\mathcal{PF}_n(\mathcal{S}) = \bigcup_{\pi \in \mathfrak{S}_n}
\mathcal{I}(\mathcal{S}, \pi)$ of $\mathcal{S}$-insertion parking functions. -/
def insertionParkingFunctions (n : ℕ) (S : Multiset ℕ) : Finset (Fin (n + S.card) → ℕ) :=
  Finset.univ.biUnion (insertionWords n S)

theorem insertionParkingFunctions_def (n : ℕ) (S : Multiset ℕ) :
    insertionParkingFunctions n S = Finset.univ.biUnion (insertionWords n S) := by rfl

@[simp, grind =]
theorem mem_insertionParkingFunctions_iff {n : ℕ} {S : Multiset ℕ}
    {w : Fin (n + S.card) → ℕ} :
    w ∈ insertionParkingFunctions n S ↔
      ∃ π : Equiv.Perm (Fin n), w ∈ insertionWords n S π := by
  simp [insertionParkingFunctions_def]

private lemma map_val_eq_Icc_of_orderEmbOfFin {n m : ℕ} {w : Fin m → ℕ}
    {I : Finset (Fin m)} (hI : I.card = n) {π : Equiv.Perm (Fin n)}
    (hwI : ∀ j : Fin n, w (I.orderEmbOfFin hI j) = (π j : ℕ) + 1) :
    I.val.map w = (Finset.Icc 1 n).val := by
  have hImap : I = (Finset.univ : Finset (Fin n)).map (I.orderEmbOfFin hI).toEmbedding := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change x ∈ I ↔ x ∈ Set.range (I.orderEmbOfFin hI)
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
  have hvalI : I.val = Finset.univ.val.map (I.orderEmbOfFin hI) :=
    (congrArg Finset.val hImap).trans (Finset.map_val _ _)
  have hperm : (Finset.univ : Finset (Fin n)).map π.toEmbedding = Finset.univ := by ext j; simp
  have hvalπ : Finset.univ.val.map π = Finset.univ.val :=
    (Finset.map_val π.toEmbedding Finset.univ).symm.trans (congrArg Finset.val hperm)
  have hIcc : (Finset.univ : Finset (Fin n)).map
      ⟨fun j : Fin n ↦ j.1 + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩ = Finset.Icc 1 n := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨h1, hn⟩ ↦ ⟨⟨x - 1, by omega⟩, ?_⟩⟩
    · change j.1 + 1 = x at hj; exact ⟨by omega, by have := j.isLt; omega⟩
    · change (x - 1) + 1 = x; omega
  have hvalIcc : Finset.univ.val.map (fun j : Fin n ↦ j.1 + 1) = (Finset.Icc 1 n).val :=
    (Finset.map_val ⟨fun j : Fin n ↦ j.1 + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩
      Finset.univ).symm.trans (congrArg Finset.val hIcc)
  calc
    I.val.map w = Finset.univ.val.map (w ∘ I.orderEmbOfFin hI) := by rw [hvalI, Multiset.map_map]
    _ = Finset.univ.val.map (fun j : Fin n ↦ (π j : ℕ) + 1) := by congr 1; funext j; exact hwI j
    _ = (Finset.univ.val.map π).map (fun j : Fin n ↦ j.1 + 1) := by rw [Multiset.map_map]; rfl
    _ = (Finset.Icc 1 n).val := by rw [hvalπ, hvalIcc]

private lemma wordMultiset_split_compl {m : ℕ} (w : Fin m → ℕ) (I : Finset (Fin m)) :
    wordMultiset w = I.val.map w + Iᶜ.val.map w := by
  have hval : (Finset.univ : Finset (Fin m)).val = I.val + Iᶜ.val := by
    rw [← Finset.union_compl I, ← Finset.disjUnion_eq_union I Iᶜ disjoint_compl_right]; rfl
  rw [wordMultiset_def, hval, Multiset.map_add]

/-- **Multiset characterization of $\mathcal{S}$-insertion parking functions**: a word
`w : Fin (n + S.card) → ℕ` belongs to `insertionParkingFunctions n S` if and only if its multiset
of entries equals `{1, …, n} + S`. -/
theorem mem_insertionParkingFunctions_iff_wordMultiset {n : ℕ} {S : Multiset ℕ}
    {w : Fin (n + S.card) → ℕ} :
    w ∈ insertionParkingFunctions n S ↔ wordMultiset w = (Finset.Icc 1 n).val + S := by
  rw [mem_insertionParkingFunctions_iff]
  constructor
  · rintro ⟨π, hw⟩
    obtain ⟨I, hI, hwI, hwIc⟩ := mem_insertionWords_iff.mp hw
    rw [wordMultiset_split_compl w I, map_val_eq_Icc_of_orderEmbOfFin hI hwI, hwIc]
  · intro hw
    have hfib : ∀ v ∈ Finset.Icc 1 n,
        (Finset.univ.filter fun i : Fin (n + S.card) ↦ w i = v).Nonempty := fun v hv ↦ by
      have hmem : v ∈ wordMultiset w := hw.symm ▸ Multiset.mem_add.mpr (Or.inl hv)
      obtain ⟨i, hi⟩ := mem_wordMultiset.mp hmem
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let pick : ∀ v : ℕ, v ∈ Finset.Icc 1 n → Fin (n + S.card) :=
      fun v hv ↦ (Finset.univ.filter fun i : Fin (n + S.card) ↦ w i = v).min' (hfib v hv)
    have hpick_eq : ∀ v (hv : v ∈ Finset.Icc 1 n), w (pick v hv) = v := fun v hv ↦
      (Finset.mem_filter.mp (Finset.min'_mem _ (hfib v hv))).2
    let I : Finset (Fin (n + S.card)) := (Finset.Icc 1 n).attach.image fun x ↦ pick x.1 x.2
    have hinj : Set.InjOn (fun x : {v // v ∈ Finset.Icc 1 n} ↦ pick x.1 x.2)
        (Finset.Icc 1 n).attach := by
      intro x _ y _ hxy; dsimp only at hxy
      exact Subtype.ext (by rw [← hpick_eq x.1 x.2, hxy, hpick_eq y.1 y.2])
    have hI : I.card = n := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach, Nat.card_Icc]; omega
    have hw_mem_I : ∀ i ∈ I, w i ∈ Finset.Icc 1 n := by
      intro i hi; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi; rw [hpick_eq x.1 x.2]; exact x.2
    have hw_inj_I : ∀ i₁ ∈ I, ∀ i₂ ∈ I, w i₁ = w i₂ → i₁ = i₂ := by
      intro i₁ hi₁ i₂ hi₂ heq
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hi₂
      have hx : x₁ = x₂ := Subtype.ext (by rw [← hpick_eq x₁.1 x₁.2, heq, hpick_eq x₂.1 x₂.2])
      rw [hx]
    let g : Fin n → Fin n := fun j ↦
      let hmem := Finset.mem_Icc.mp (hw_mem_I _ (I.orderEmbOfFin_mem hI j))
      ⟨w (I.orderEmbOfFin hI j) - 1, by omega⟩
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ hgj
      have h1 := Finset.mem_Icc.mp (hw_mem_I _ (I.orderEmbOfFin_mem hI j₁))
      have h2 := Finset.mem_Icc.mp (hw_mem_I _ (I.orderEmbOfFin_mem hI j₂))
      have hv : w (I.orderEmbOfFin hI j₁) = w (I.orderEmbOfFin hI j₂) := by
        have hsub : w (I.orderEmbOfFin hI j₁) - 1 = w (I.orderEmbOfFin hI j₂) - 1 :=
          congrArg Fin.val hgj
        omega
      exact (I.orderEmbOfFin hI).injective
        (hw_inj_I _ (I.orderEmbOfFin_mem hI j₁) _ (I.orderEmbOfFin_mem hI j₂) hv)
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hwI : ∀ j : Fin n, w (I.orderEmbOfFin hI j) = (π j : ℕ) + 1 := fun j ↦ by
      have h1 := (Finset.mem_Icc.mp (hw_mem_I _ (I.orderEmbOfFin_mem hI j))).1
      change w (I.orderEmbOfFin hI j) = (g j).1 + 1; dsimp only [g]; omega
    have hwIc : Iᶜ.val.map w = S := by
      have hsplit := wordMultiset_split_compl w I
      rw [hw, map_val_eq_Icc_of_orderEmbOfFin hI hwI] at hsplit
      exact add_left_cancel hsplit.symm
    exact ⟨π, mem_insertionWords_iff.mpr ⟨I, hI, hwI, hwIc⟩⟩

/-- When every element of `S` lies in `{1, …, n + 1}`, every word in
`insertionParkingFunctions n S` has all entries in `{1, …, n + S.card}`. -/
theorem entry_bounds_of_mem_insertionParkingFunctions {n : ℕ} {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n + 1) {w : Fin (n + S.card) → ℕ}
    (hw : w ∈ insertionParkingFunctions n S) (i : Fin (n + S.card)) :
    1 ≤ w i ∧ w i ≤ n + S.card := by
  have hmem : w i ∈ (Finset.Icc 1 n).val + S := by
    rw [← mem_insertionParkingFunctions_iff_wordMultiset.mp hw]
    exact mem_wordMultiset.mpr ⟨i, rfl⟩
  rcases Multiset.mem_add.mp hmem with hIcc | hs
  · obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp (Finset.mem_val.mp hIcc)
    exact ⟨h1, hn.trans (Nat.le_add_right n S.card)⟩
  · obtain ⟨h1, hn1⟩ := hS (w i) hs
    exact ⟨h1, hn1.trans (Nat.add_le_add_left (Multiset.card_pos_iff_exists_mem.mpr ⟨w i, hs⟩) n)⟩

/-- The finset $\mathrm{flat}(\mathcal{PF}_n(\mathcal{S}))$ of $\mathcal{S}$-insertion flattened
parking functions. -/
def flatInsertionPF (n : ℕ) (S : Multiset ℕ) : Finset (Fin (n + S.card) → ℕ) :=
  (insertionParkingFunctions n S).filter IsFlattened

theorem flatInsertionPF_def (n : ℕ) (S : Multiset ℕ) :
    flatInsertionPF n S = (insertionParkingFunctions n S).filter IsFlattened := by rfl

@[simp, grind =]
theorem mem_flatInsertionPF {n : ℕ} {S : Multiset ℕ} {w : Fin (n + S.card) → ℕ} :
    w ∈ flatInsertionPF n S ↔ w ∈ insertionParkingFunctions n S ∧ IsFlattened w := by
  simp [flatInsertionPF_def]

/-- The finset $\mathrm{flat}_k(\mathcal{PF}_n(\mathcal{S}))$ of $\mathcal{S}$-insertion flattened
parking functions with `k` runs. -/
def flatInsertionPFOfRuns (n : ℕ) (S : Multiset ℕ) (k : ℕ) : Finset (Fin (n + S.card) → ℕ) :=
  (flatInsertionPF n S).filter fun w ↦ runCount w = k

theorem flatInsertionPFOfRuns_def (n : ℕ) (S : Multiset ℕ) (k : ℕ) :
    flatInsertionPFOfRuns n S k = (flatInsertionPF n S).filter fun w ↦ runCount w = k := by rfl

@[simp, grind =]
theorem mem_flatInsertionPFOfRuns {n : ℕ} {S : Multiset ℕ} {k : ℕ}
    {w : Fin (n + S.card) → ℕ} :
    w ∈ flatInsertionPFOfRuns n S k ↔
      w ∈ insertionParkingFunctions n S ∧ IsFlattened w ∧ runCount w = k := by
  simp only [flatInsertionPFOfRuns_def, Finset.mem_filter, mem_flatInsertionPF, and_assoc]

/-- The cardinality $f(\mathcal{S}; n) = \lvert\mathrm{flat}(\mathcal{PF}_n(\mathcal{S}))\rvert$ of
$\mathcal{S}$-insertion flattened parking functions. -/
def flatInsCount (S : Multiset ℕ) (n : ℕ) : ℕ := (flatInsertionPF n S).card

theorem flatInsCount_def (S : Multiset ℕ) (n : ℕ) :
    flatInsCount S n = (flatInsertionPF n S).card := by rfl

/-- The cardinality $f(\mathcal{S}; n, k) =
\lvert\mathrm{flat}_k(\mathcal{PF}_n(\mathcal{S}))\rvert$ of $\mathcal{S}$-insertion flattened
parking functions with `k` runs. -/
def flatInsCountRuns (S : Multiset ℕ) (n k : ℕ) : ℕ := (flatInsertionPFOfRuns n S k).card

theorem flatInsCountRuns_def (S : Multiset ℕ) (n k : ℕ) :
    flatInsCountRuns S n k = (flatInsertionPFOfRuns n S k).card := by rfl

/-- If `n + S.card < k`, there are no `S`-insertion flattened parking functions of length
`n + S.card` with `k` runs. -/
theorem flatInsCountRuns_eq_zero_of_lt (S : Multiset ℕ) {n k : ℕ} (hk : n + S.card < k) :
    flatInsCountRuns S n k = 0 := by
  rw [flatInsCountRuns_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have hle := runCount_le w
  rw [(mem_flatInsertionPFOfRuns.mp hw).2.2] at hle
  omega

/-- Summing `flatInsCountRuns S n k` over `k ∈ Finset.range (n + S.card + 1)` recovers
`flatInsCount S n`. -/
theorem sum_flatInsCountRuns_eq_flatInsCount (S : Multiset ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + S.card + 1), flatInsCountRuns S n k = flatInsCount S n := by
  simp only [flatInsCountRuns_def, flatInsCount_def, flatInsertionPFOfRuns_def]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := fun w : Fin (n + S.card) → ℕ ↦ runCount w)
    (s := flatInsertionPF n S) (t := Finset.range (n + S.card + 1))
    fun w _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (runCount_le w))).symm

theorem oneMultiset_def (r : ℕ) : oneMultiset r = Multiset.replicate r 1 := by rfl

@[simp, grind =]
theorem card_oneMultiset (r : ℕ) : (oneMultiset r).card = r := Multiset.card_replicate r 1

@[simp, grind =]
theorem mem_oneMultiset {r x : ℕ} : x ∈ oneMultiset r ↔ r ≠ 0 ∧ x = 1 := Multiset.mem_replicate

@[simp, grind =] theorem oneMultiset_zero : oneMultiset 0 = 0 := by rfl

theorem oneMultiset_one : oneMultiset 1 = {1} := by rfl

theorem oneMultiset_succ (r : ℕ) : oneMultiset (r + 1) = 1 ::ₘ oneMultiset r :=
  Multiset.replicate_succ 1 r

theorem oneMultiset_add (r s : ℕ) : oneMultiset (r + s) = oneMultiset r + oneMultiset s :=
  Multiset.replicate_add r s 1

@[simp, grind =]
theorem count_oneMultiset (r x : ℕ) :
    (oneMultiset r).count x = if x = 1 then r else 0 := by
  rw [oneMultiset_def, Multiset.count_replicate]; simp [eq_comm]

theorem toZeroIndexed_def {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ m) :
    toZeroIndexed w hw = fun i ↦ ⟨w i - 1, by have := (hw i).1; have := (hw i).2; omega⟩ := by rfl

theorem toZeroIndexed_apply {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ m) (i : Fin m) :
    toZeroIndexed w hw i = ⟨w i - 1, by have := (hw i).1; have := (hw i).2; omega⟩ := by rfl

@[simp, grind =]
theorem val_toZeroIndexed_apply {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ m)
    (i : Fin m) : (toZeroIndexed w hw i : ℕ) = w i - 1 := by rfl

@[simp, grind =]
theorem toZeroIndexed_eq_iff {m : ℕ} {w₁ w₂ : Fin m → ℕ}
    (hw₁ : ∀ i, 1 ≤ w₁ i ∧ w₁ i ≤ m) (hw₂ : ∀ i, 1 ≤ w₂ i ∧ w₂ i ≤ m) :
    toZeroIndexed w₁ hw₁ = toZeroIndexed w₂ hw₂ ↔ w₁ = w₂ := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hi : w₁ i - 1 = w₂ i - 1 := congrArg Fin.val (congrFun h i)
  have := (hw₁ i).1; have := (hw₂ i).1; omega

@[simp, grind =]
theorem isRunStart_toZeroIndexed {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ m)
    (i : Fin m) : IsRunStart (toZeroIndexed w hw) i ↔ IsRunStart w i := by
  have hcomp : (Fin.val ∘ toZeroIndexed w hw) = (fun x : ℕ ↦ x - 1) ∘ w := by rfl
  have hmono : StrictMonoOn (fun x : ℕ ↦ x - 1) (Set.range w) := by
    rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hlt; dsimp only; have := (hw i₁).1; have := (hw i₂).1; omega
  rw [← isRunStart_comp_strictMono Fin.val_strictMono (toZeroIndexed w hw) i, hcomp,
    isRunStart_comp_strictMonoOn hmono i]

@[simp, grind =]
theorem runStartFinset_toZeroIndexed {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ m) :
    runStartFinset (toZeroIndexed w hw) = runStartFinset w := by ext i; simp

@[simp, grind =]
theorem runCount_toZeroIndexed {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ m) :
    runCount (toZeroIndexed w hw) = runCount w := by simp [runCount_def]

@[simp, grind =]
theorem runIndex_toZeroIndexed {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ m)
    (i : Fin m) : runIndex (toZeroIndexed w hw) i = runIndex w i := by
  simp [runIndex_def]

@[simp, grind =]
theorem isFlattened_toZeroIndexed {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ m) :
    IsFlattened (toZeroIndexed w hw) ↔ IsFlattened w := by
  have hcomp : (Fin.val ∘ toZeroIndexed w hw) = (fun x : ℕ ↦ x - 1) ∘ w := by rfl
  have hmono : StrictMonoOn (fun x : ℕ ↦ x - 1) (Set.range w) := by
    rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hlt; dsimp only; have := (hw i₁).1; have := (hw i₂).1; omega
  rw [← isFlattened_comp_strictMono Fin.val_strictMono (toZeroIndexed w hw), hcomp,
    isFlattened_comp_strictMonoOn hmono]

private lemma isRunStart_perm_shift_iff {n m : ℕ} (h : m = n) (σ : Equiv.Perm (Fin n))
    (i : Fin m) :
    IsRunStart (fun j : Fin m ↦ (σ (Fin.cast h j) : ℕ) + 1) i ↔
      IsRunStart (σ : Fin n → Fin n) (Fin.cast h i) := by
  simp only [isRunStart_iff, Fin.val_cast, Nat.add_lt_add_iff_right, Fin.lt_def]
  rfl

/-- When `S = 0` (`oneMultiset 0`), `flatInsCountRuns (oneMultiset 0) n k` equals the flattened
permutation count `flattenedPermCount n k`. -/
theorem flatInsCountRuns_zero_eq_flattenedPermCount (n k : ℕ) :
    flatInsCountRuns (oneMultiset 0) n k = flattenedPermCount n k := by
  rw [flatInsCountRuns_def, flattenedPermCount_def]
  have hlen : n + (oneMultiset 0).card = n := by simp
  symm
  refine Finset.card_bij
    (fun (σ : Equiv.Perm (Fin n)) _ ↦
      fun i : Fin (n + (oneMultiset 0).card) ↦ (σ (Fin.cast hlen i) : ℕ) + 1)
    (fun σ hσ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ ?_) (fun w hw ↦ ?_)
  · obtain ⟨hflat, hrun⟩ := mem_flattenedPermsOfRuns.mp hσ
    have hflat' : IsFlattened
        (fun i : Fin (n + (oneMultiset 0).card) ↦ (σ (Fin.cast hlen i) : ℕ) + 1) := by
      intro i j hi hj hij
      rw [isRunStart_perm_shift_iff hlen σ i] at hi
      rw [isRunStart_perm_shift_iff hlen σ j] at hj
      exact Nat.succ_le_succ (hflat hi hj hij)
    have hrun' : runCount
        (fun i : Fin (n + (oneMultiset 0).card) ↦ (σ (Fin.cast hlen i) : ℕ) + 1) = k := by
      rw [← hrun, runCount_def, runCount_def]
      refine Finset.card_bij (fun i _ ↦ Fin.cast hlen i)
        (fun i hi ↦ mem_runStartFinset.mpr
          ((isRunStart_perm_shift_iff hlen σ i).mp (mem_runStartFinset.mp hi)))
        (fun _ _ _ _ h ↦ Fin.cast_injective hlen h)
        (fun j hj ↦ ⟨Fin.cast hlen.symm j, mem_runStartFinset.mpr
          ((isRunStart_perm_shift_iff hlen σ _).mpr (by simpa using mem_runStartFinset.mp hj)),
          by ext; simp⟩)
    have hmem : (fun i : Fin (n + (oneMultiset 0).card) ↦ (σ (Fin.cast hlen i) : ℕ) + 1) ∈
        insertionParkingFunctions n (oneMultiset 0) := by
      refine mem_insertionParkingFunctions_iff_wordMultiset.mpr ?_
      have hone : (Finset.Icc 1 n).val + oneMultiset 0 = (Finset.Icc 1 n).val := by
        rw [oneMultiset_zero, add_zero]
      rw [hone]
      have hcast : (fun i : Fin (n + (oneMultiset 0).card) ↦ (σ (Fin.cast hlen i) : ℕ) + 1) =
          (fun x : Fin n ↦ (x : ℕ) + 1) ∘ (σ ∘ Fin.cast hlen) := by rfl
      rw [wordMultiset_def, hcast]
      have hmap : (Finset.univ : Finset (Fin (n + (oneMultiset 0).card))).val.map
          ((fun x : Fin n ↦ (x : ℕ) + 1) ∘ (σ ∘ Fin.cast hlen)) =
          (Finset.univ : Finset (Fin n)).val.map (fun x : Fin n ↦ (x : ℕ) + 1) := by
        rw [← Multiset.map_map]
        congr 1
        let e : Fin (n + (oneMultiset 0).card) ≃ Fin n := (Fin.castOrderIso hlen).toEquiv.trans σ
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
    exact mem_flatInsertionPFOfRuns.mpr ⟨hmem, hflat', hrun'⟩
  · ext i
    have hi := congrFun h (Fin.cast hlen.symm i)
    simpa [Fin.cast_cast, Fin.cast_eq_self] using Nat.succ.inj hi
  · obtain ⟨hwins, hflat, hrun⟩ := mem_flatInsertionPFOfRuns.mp hw
    have hw_ms : wordMultiset w = (Finset.Icc 1 n).val := by
      simpa [oneMultiset_zero] using mem_insertionParkingFunctions_iff_wordMultiset.mp hwins
    have hw_bounds : ∀ i : Fin (n + (oneMultiset 0).card), 1 ≤ w i ∧ w i ≤ n := fun i ↦ by
      have hm : w i ∈ (Finset.Icc 1 n).val := hw_ms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩
      exact Finset.mem_Icc.mp (Finset.mem_val.mp hm)
    let g : Fin n → Fin n := fun j ↦
      ⟨w (Fin.cast hlen.symm j) - 1, by have := hw_bounds (Fin.cast hlen.symm j); omega⟩
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ hgj
      have heq : w (Fin.cast hlen.symm j₁) = w (Fin.cast hlen.symm j₂) := by
        have := congrArg Fin.val hgj; dsimp only [g] at this
        have := (hw_bounds (Fin.cast hlen.symm j₁)).1
        have := (hw_bounds (Fin.cast hlen.symm j₂)).1
        omega
      by_contra hne
      have hne' : Fin.cast hlen.symm j₁ ≠ Fin.cast hlen.symm j₂ :=
        fun h ↦ hne (Fin.cast_injective hlen.symm h)
      have hcnt : 2 ≤ (wordMultiset w).count (w (Fin.cast hlen.symm j₁)) := by
        rw [count_wordMultiset]
        exact Finset.one_lt_card.mpr ⟨Fin.cast hlen.symm j₁, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl⟩, Fin.cast hlen.symm j₂,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩, hne'⟩
      have hcnt1 : (wordMultiset w).count (w (Fin.cast hlen.symm j₁)) ≤ 1 := by
        rw [hw_ms]
        exact Multiset.nodup_iff_count_le_one.mp (Finset.Icc 1 n).nodup _
      omega
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hσ_eq : (fun i : Fin (n + (oneMultiset 0).card) ↦ (σ (Fin.cast hlen i) : ℕ) + 1) = w := by
      funext i
      have hb := hw_bounds i
      change (g (Fin.cast hlen i) : ℕ) + 1 = w i
      dsimp only [g]
      have hcc : Fin.cast hlen.symm (Fin.cast hlen i) = i := Fin.ext rfl
      rw [hcc]
      omega
    refine ⟨σ, mem_flattenedPermsOfRuns.mpr ⟨?_, ?_⟩, hσ_eq⟩
    · intro a b ha hb hab
      rw [← hσ_eq] at hflat
      have ha' := (isRunStart_perm_shift_iff hlen σ (Fin.cast hlen.symm a)).mpr (by simpa using ha)
      have hb' := (isRunStart_perm_shift_iff hlen σ (Fin.cast hlen.symm b)).mpr (by simpa using hb)
      exact Nat.le_of_succ_le_succ (hflat ha' hb' hab)
    · rw [← hrun, ← hσ_eq, runCount_def, runCount_def]
      symm
      refine Finset.card_bij (fun i _ ↦ Fin.cast hlen i)
        (fun i hi ↦ mem_runStartFinset.mpr
          ((isRunStart_perm_shift_iff hlen σ i).mp (mem_runStartFinset.mp hi)))
        (fun _ _ _ _ h ↦ Fin.cast_injective hlen h)
        (fun j hj ↦ ⟨Fin.cast hlen.symm j, mem_runStartFinset.mpr
          ((isRunStart_perm_shift_iff hlen σ _).mpr (by simpa using mem_runStartFinset.mp hj)),
          by ext; simp⟩)

/-! ### Set partitions and $(r, k)$-Bell numbers -/

/-- The finset of set partitions of `Fin n` having exactly `k` blocks of cardinality at least `2`.
-/
def setPartitionsGeTwo (n k : ℕ) : Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
  Finset.univ.filter fun P ↦ (P.parts.filter fun B ↦ 2 ≤ B.card).card = k

theorem setPartitionsGeTwo_def (n k : ℕ) :
    setPartitionsGeTwo n k =
      Finset.univ.filter fun P ↦ (P.parts.filter fun B ↦ 2 ≤ B.card).card = k := by rfl

@[simp, grind =]
theorem mem_setPartitionsGeTwo {n k : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ setPartitionsGeTwo n k ↔ (P.parts.filter fun B ↦ 2 ≤ B.card).card = k := by
  simp [setPartitionsGeTwo_def]

/-- The number $T(n, k)$ of set partitions of `Fin n` with `k` blocks of size at least `2`. -/
def setPartitionGeTwoCount (n k : ℕ) : ℕ := (setPartitionsGeTwo n k).card

theorem setPartitionGeTwoCount_def (n k : ℕ) :
    setPartitionGeTwoCount n k = (setPartitionsGeTwo n k).card := by rfl

/-- The finset of $r$-Bell set partitions of `Fin (n + r)`, where the first `r` elements
`0, …, r - 1` lie in pairwise distinct blocks. -/
def rBellPartitions (n r : ℕ) : Finset (Finpartition (Finset.univ : Finset (Fin (n + r)))) :=
  Finset.univ.filter fun P ↦
    ∀ i j : Fin r, i ≠ j →
      P.part ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left r n)⟩ ≠
        P.part ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left r n)⟩

theorem rBellPartitions_def (n r : ℕ) :
    rBellPartitions n r =
      Finset.univ.filter fun P ↦
        ∀ i j : Fin r, i ≠ j →
          P.part ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left r n)⟩ ≠
            P.part ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left r n)⟩ := by rfl

@[simp, grind =]
theorem mem_rBellPartitions {n r : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin (n + r)))} :
    P ∈ rBellPartitions n r ↔
      ∀ i j : Fin r, i ≠ j →
        P.part ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left r n)⟩ ≠
          P.part ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left r n)⟩ := by
  simp [rBellPartitions_def]

@[simp, grind =]
theorem rBellPartitions_zero (n : ℕ) : rBellPartitions n 0 = Finset.univ := by
  ext P; simp only [mem_rBellPartitions, Finset.mem_univ, iff_true]; exact fun i ↦ Fin.elim0 i

@[simp, grind =]
theorem rBellPartitions_one (n : ℕ) : rBellPartitions n 1 = Finset.univ := by
  ext P
  simp only [mem_rBellPartitions, Finset.mem_univ, iff_true]
  exact fun i j hij ↦ absurd (Subsingleton.elim i j) hij

/-- The finset of $(r, k)$-Bell set partitions of `Fin (n + r)`: partitions with the first `r`
elements in distinct blocks and exactly `k` blocks of size at least `2`. -/
def rkBellPartitions (k n r : ℕ) : Finset (Finpartition (Finset.univ : Finset (Fin (n + r)))) :=
  (rBellPartitions n r).filter fun P ↦ (P.parts.filter fun B ↦ 2 ≤ B.card).card = k

theorem rkBellPartitions_def (k n r : ℕ) :
    rkBellPartitions k n r =
      (rBellPartitions n r).filter fun P ↦ (P.parts.filter fun B ↦ 2 ≤ B.card).card = k := by rfl

@[simp, grind =]
theorem mem_rkBellPartitions {k n r : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin (n + r)))} :
    P ∈ rkBellPartitions k n r ↔
      P ∈ rBellPartitions n r ∧ (P.parts.filter fun B ↦ 2 ≤ B.card).card = k := by
  simp [rkBellPartitions_def]

@[simp, grind =]
theorem rkBellPartitions_one (k n : ℕ) :
    rkBellPartitions k n 1 = setPartitionsGeTwo (n + 1) k := by ext P; simp

@[simp, grind =]
theorem rkBellPartitions_zero_right (k n : ℕ) :
    rkBellPartitions k n 0 = setPartitionsGeTwo n k := by
  ext P; rw [mem_rkBellPartitions, rBellPartitions_zero]; simp

/-- The $r$-Bell number $B(n, r)$, counting set partitions of `Fin (n + r)` with the first `r`
elements in distinct blocks. -/
def rBellCount (n r : ℕ) : ℕ := (rBellPartitions n r).card

theorem rBellCount_def (n r : ℕ) : rBellCount n r = (rBellPartitions n r).card := by rfl

/-- The $(r, k)$-Bell number $B_k(n, r)$, counting set partitions of `Fin (n + r)` with the first
`r` elements in distinct blocks and exactly `k` blocks of size at least `2`. -/
def rkBellCount (k n r : ℕ) : ℕ := (rkBellPartitions k n r).card

theorem rkBellCount_def (k n r : ℕ) :
    rkBellCount k n r = (rkBellPartitions k n r).card := by rfl

@[simp, grind =]
theorem rkBellCount_one (k n : ℕ) : rkBellCount k n 1 = setPartitionGeTwoCount (n + 1) k := by
  simp [rkBellCount_def, setPartitionGeTwoCount_def]

@[simp, grind =]
theorem rkBellCount_zero_right (k n : ℕ) :
    rkBellCount k n 0 = setPartitionGeTwoCount n k := by
  simp [rkBellCount_def, setPartitionGeTwoCount_def]

/-- Summing the $(r, k)$-Bell numbers $B_k(n, r)$ over `0 ≤ k ≤ n + r` recovers the $r$-Bell
number $B(n, r)$. -/
theorem sum_rkBellCount_eq_rBellCount (n r : ℕ) :
    ∑ k ∈ Finset.range (n + r + 1), rkBellCount k n r = rBellCount n r := by
  rw [rBellCount_def]
  simp only [rkBellCount_def, rkBellPartitions_def]
  refine (Finset.card_eq_sum_card_fiberwise
    (f := fun P : Finpartition (Finset.univ : Finset (Fin (n + r))) ↦
      (P.parts.filter fun B ↦ 2 ≤ B.card).card)
    (s := rBellPartitions n r) (t := Finset.range (n + r + 1)) fun P _ ↦ ?_).symm
  rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
  calc
    (P.parts.filter fun B ↦ 2 ≤ B.card).card ≤ P.parts.card := Finset.card_filter_le _ _
    _ ≤ (⊥ : Finpartition (Finset.univ : Finset (Fin (n + r)))).parts.card :=
      Finpartition.card_mono bot_le
    _ = n + r := by rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]

/-! ### Concrete witnesses -/

private lemma orderEmbOfFin_pair {m : ℕ} {a b : Fin m} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin m)).card = 2) :
    ({a, b} : Finset (Fin m)).orderEmbOfFin hcard 0 = a ∧
      ({a, b} : Finset (Fin m)).orderEmbOfFin hcard 1 = b := by
  have h0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin m)) hcard 0
  have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin m)) hcard 1
  have hlt : ({a, b} : Finset (Fin m)).orderEmbOfFin hcard 0 <
      ({a, b} : Finset (Fin m)).orderEmbOfFin hcard 1 :=
    (({a, b} : Finset (Fin m)).orderEmbOfFin hcard).strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> omega

private lemma mem_insertionWords_fin2_one_of_pair (w : Fin 4 → ℕ) (a b : Fin 4) (hab : a < b)
    (ha : w a = 1) (hb : w b = 2)
    (hc : ({a, b}ᶜ : Finset (Fin 4)).val.map w = oneMultiset 2) :
    (show Fin (2 + (oneMultiset 2).card) → ℕ from w) ∈ insertionWords 2 (oneMultiset 2) 1 := by
  have hcard : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair (ne_of_lt hab)
  obtain ⟨he0, he1⟩ := orderEmbOfFin_pair hab hcard
  refine mem_insertionWords_iff.mpr ⟨{a, b}, hcard, fun j ↦ ?_, hc⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · change w (({a, b} : Finset (Fin 4)).orderEmbOfFin hcard 0) = 1; rw [he0, ha]
  · rw [Subsingleton.elim j' 0]
    change w (({a, b} : Finset (Fin 4)).orderEmbOfFin hcard 1) = 2; rw [he1, hb]

/-- Concrete witness $1112 \in \mathcal{I}(\{1, 1\}, 12)$. -/
theorem mem_insertionWords_witness_1112 :
    (show Fin (2 + (oneMultiset 2).card) → ℕ from ![1, 1, 1, 2]) ∈
      insertionWords 2 (oneMultiset 2) 1 :=
  mem_insertionWords_fin2_one_of_pair ![1, 1, 1, 2] 2 3 (by decide) rfl rfl (by decide)

/-- Concrete witness $1121 \in \mathcal{I}(\{1, 1\}, 12)$. -/
theorem mem_insertionWords_witness_1121 :
    (show Fin (2 + (oneMultiset 2).card) → ℕ from ![1, 1, 2, 1]) ∈
      insertionWords 2 (oneMultiset 2) 1 :=
  mem_insertionWords_fin2_one_of_pair ![1, 1, 2, 1] 1 2 (by decide) rfl rfl (by decide)

/-- Concrete witness $1211 \in \mathcal{I}(\{1, 1\}, 12)$. -/
theorem mem_insertionWords_witness_1211 :
    (show Fin (2 + (oneMultiset 2).card) → ℕ from ![1, 2, 1, 1]) ∈
      insertionWords 2 (oneMultiset 2) 1 :=
  mem_insertionWords_fin2_one_of_pair ![1, 2, 1, 1] 0 1 (by decide) rfl rfl (by decide)

/-- Negative witness $2111 \notin \mathcal{I}(\{1, 1\}, 12)$: `1` does not precede `2`. -/
theorem not_mem_insertionWords_witness_2111 :
    (show Fin (2 + (oneMultiset 2).card) → ℕ from ![2, 1, 1, 1]) ∉
      insertionWords 2 (oneMultiset 2) 1 := by
  intro hmem
  obtain ⟨I, hI, hwI, _⟩ := mem_insertionWords_iff.mp hmem
  have h1 : (show Fin (2 + (oneMultiset 2).card) → ℕ from ![2, 1, 1, 1])
      (I.orderEmbOfFin hI 1) = 2 := hwI 1
  have hlt : (I.orderEmbOfFin hI 0).1 < (I.orderEmbOfFin hI 1).1 :=
    (I.orderEmbOfFin hI).strictMono (by decide)
  have hpos : 0 < (I.orderEmbOfFin hI 1).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hbound : (I.orderEmbOfFin hI 1).1 < 4 := (I.orderEmbOfFin hI 1).isLt
  have hne : ∀ i : Fin 4, 0 < i.1 → (![2, 1, 1, 1] : Fin 4 → ℕ) i ≠ 2 := by decide
  exact hne ⟨(I.orderEmbOfFin hI 1).1, hbound⟩ hpos h1

end

end Papers.arxiv_2210_14206
