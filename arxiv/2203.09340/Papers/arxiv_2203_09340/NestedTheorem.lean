module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v1),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2203_09340.TreeLabeling
public import Papers.arxiv_2203_09340.Zeckendorf

/-!
# Main Nested-Recurrence Theorem and Generalized Conolly Tree Theorem

Lean 4 formalization of the canonical initial-condition threshold `t = firstLeafLabel a s a_k`,
all boundary and well-definedness invariants for the nested argument operator `nestedArg`, the
main nested-recurrence generation theorem (`thm:main`, Section 3), and the generalized Conolly
binary-tree specialization (`thm:contree`, Subsection 1.1) from Nathan Fox, *Connecting Slow
Solutions to Nested Recurrences with Linear Recurrent Sequences* (`arXiv:2203.09340v1`).

## Main declarations

* `exists_leafCount_eq`, `firstLeafLabel`,
  `leafCount_firstLeafLabel`, `firstLeafLabel_eq_iff`,
  `firstLeafLabel_eq_sInf`, `firstLeafLabel_strictMono`:
  surjectivity of `leafCount a s` on positive integers and the canonical minimum index `t` solving
  `L_{T,s}(t) = N`.
* `add_totalLambda_le_firstLeafLabel_order`,
  `shift_add_two_le_nestedArg_leafCount`,
  `one_le_nestedArg_leafCount`,
  `nestedArg_leafCount_lt`: boundary and well-definedness bounds on `t` and on
  `R(L_{T,s}, n, d, s, ℓ)` for `n > t`, `0 ≤ ℓ < Λ`, and `0 ≤ d ≤ μ_ℓ`.
* `leafCountOfType_eq_leafCount_nestedArg`,
  `leafCount_rec_of_gt_firstLeafLabel`,
  `leafCount_isNestedRecSolution`,
  `eq_leafCount_of_isNestedRecSolution`,
  `isNestedRecSolution_leafCount_iff`: main nested-recurrence theorem (`thm:main`)
  showing that `C_a` with initial conditions `L_{T,s}(1), ..., L_{T,s}(t)` uniquely generates
  `(L_{T,s}(n))_{n ≥ 1}`.
* `firstLeafLabel_conolly`,
  `leafCount_conolly_eq_genConolly`,
  `leafCount_conolly_eq`,
  `leafCount_conolly_zero_eq_conollySeq`,
  `leafCount_conolly_one_eq_tannySeq`: generalized Conolly binary-tree theorem
  (`thm:contree`) and specializations to the Conolly and Tanny sequences.

## Source correspondence

* Subsection 1.1 (`ss:tree`, lines 252–328): `leafCount_conolly_eq_genConolly`
  (`thm:contree`), `leafCount_conolly_zero_eq_conollySeq`,
  `leafCount_conolly_one_eq_tannySeq`.
* Subsection 2.1 and Section 3 (`TreeStuff.tex`, lines 85–89, 388–390, 493–537):
  `firstLeafLabel`, `shift_add_two_le_nestedArg_leafCount`,
  `one_le_nestedArg_leafCount`,
  `leafCountOfType_eq_leafCount_nestedArg`,
  `leafCount_isNestedRecSolution`,
  `eq_leafCount_of_isNestedRecSolution`,
  `isNestedRecSolution_leafCount_iff` (`thm:main`).

## Formalization Notes

None in theorem statements (in the proof prose of `thm:main` at `TreeStuff.tex`, line 507,
"Suppose `n > a_k`" is a minor typographical slip for "Suppose `n > t`", where `t` is the minimum
index with `L_{T,s}(t) = a_k` specified in the statement).
-/

@[expose] public section

namespace Papers.arxiv_2203_09340

open SkeletonNode

/-! ### 1. Canonical Threshold `firstLeafLabel` and Prefix Leaf Counts -/

section FirstLeafLabel

private def prefixLeaves (a : LinearRecSpec) (j : ℕ) : Finset (SkeletonNode a) :=
  (prefixNodes a j).toFinset.filter (fun v ↦ v.isLeaf)

private theorem mem_prefixLeaves_iff {a : LinearRecSpec} {j : ℕ} {v : SkeletonNode a} :
    v ∈ prefixLeaves a j ↔ v.subskeletonIndex ≤ j ∧ v.isLeaf := by
  simp only [prefixLeaves, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff]

private theorem leaf0_mem_prefixLeaves (a : LinearRecSpec) (j : ℕ) :
    (.leaf0 : SkeletonNode a) ∈ prefixLeaves a j :=
  mem_prefixLeaves_iff.mpr ⟨Nat.zero_le j, trivial⟩

private theorem trailingZeros_cons_eq_zeroTailLength (h : ℕ) (hh : h ≠ 0) (q : List ℕ) :
    trailingZeros (h :: q) = zeroTailLength q := by
  induction q using List.reverseRecOn with
  | nil => simp only [trailingZeros_singleton, hh, ↓reduceIte, zeroTailLength_nil]
  | append_singleton p x ih =>
    cases x with
    | zero =>
      rw [← List.cons_append, trailingZeros_append_zero, zeroTailLength_append_zero, ih]
    | succ k =>
      rw [← List.cons_append, trailingZeros_append_ne_zero _ (Nat.succ_ne_zero k),
        zeroTailLength_append_succ]

private theorem isPath_finiteTree_iff_isAZeckWord (a : LinearRecSpec) (m : ℕ)
    (r : Fin (a.totalLambda - 1)) {p : List ℕ} (hp_len : p.length ≤ m) :
    IsPath (finiteTree a m) p ↔ IsAZeckWord a ((r.1 + 1) :: p) := by
  have h2 := a.two_le_totalLambda
  have hr_lt : r.1 + 1 < a.totalLambda := by have := r.2; omega
  induction p using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ ↦ (isAZeckWord_singleton_iff a (r.1 + 1)).mpr ⟨Nat.succ_pos _, hr_lt⟩,
      fun _ ↦ isPath_nil _⟩
  | append_singleton q l ih =>
    have hq_lt : q.length < m := by
      rw [List.length_append, List.length_singleton] at hp_len
      omega
    have hq_le : q.length ≤ m := hq_lt.le
    constructor
    · intro hp
      obtain ⟨hq, hl_lt⟩ := lt_children_length_of_isPath_append_singleton hp
      have hnl : ¬ (subtreeAt (finiteTree a m) q hq).IsLeaf := by
        rw [isLeaf_subtreeAt_finiteTree_iff]; omega
      rw [children_length_subtreeAt_finiteTree a m hq hnl] at hl_lt
      have hw_q : IsAZeckWord a ((r.1 + 1) :: q) := (ih hq_le).mp hq
      rw [← List.cons_append, isAZeckWord_append_singleton_iff hw_q l,
        trailingZeros_cons_eq_zeroTailLength _ (Nat.succ_ne_zero _) q]
      exact hl_lt
    · intro hw
      have hw' : IsAZeckWord a (((r.1 + 1) :: q) ++ [l]) := by simpa using hw
      have hw_q : IsAZeckWord a ((r.1 + 1) :: q) := by
        simpa [List.take_left] using hw'.take (Nat.succ_pos q.length) (by simp)
      have hq : IsPath (finiteTree a m) q := (ih hq_le).mpr hw_q
      have hnl : ¬ (subtreeAt (finiteTree a m) q hq).IsLeaf := by
        rw [isLeaf_subtreeAt_finiteTree_iff]; omega
      have hl_lt : l < (subtreeAt (finiteTree a m) q hq).children.length := by
        rw [children_length_subtreeAt_finiteTree a m hq hnl,
          ← trailingZeros_cons_eq_zeroTailLength (r.1 + 1) (Nat.succ_ne_zero _) q]
        exact (isAZeckWord_append_singleton_iff hw_q l).mp hw'
      exact isPath_append_singleton hq hl_lt

private def leafToDigits {a : LinearRecSpec} : SkeletonNode a → List ℕ
  | .copy _ r p _ => (r.1 + 1) :: p
  | _ => []

private theorem isAZeckWord_leafToDigits {a : LinearRecSpec} {j : ℕ} {v : SkeletonNode a}
    (hv : v ∈ (prefixLeaves a j).erase .leaf0) :
    IsAZeckWord a (leafToDigits v) ∧ (leafToDigits v).length ≤ j := by
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
  obtain ⟨hidx, hvl⟩ := mem_prefixLeaves_iff.mp hmem
  cases v with
  | leaf0 => exact absurd rfl hne
  | supernode => simp at hvl
  | copy m r p hp =>
    simp only [subskeletonIndex_copy] at hidx
    simp only [isLeaf_copy] at hvl
    refine ⟨(isPath_finiteTree_iff_isAZeckWord a m r hvl.le).mp hp, ?_⟩
    simp [leafToDigits, hvl, hidx]

private theorem card_prefixLeaves (a : LinearRecSpec) (j : ℕ) :
    (prefixLeaves a j).card = a.seq j := by
  have herase : ((prefixLeaves a j).erase .leaf0).card = (wordFinsetLe a j).card := by
    refine Finset.card_bij
      (fun v hv ↦ (⟨leafToDigits v, (isAZeckWord_leafToDigits hv).1⟩ : AZeckWord a)) ?_ ?_ ?_
    · intro v hv
      exact mem_wordFinsetLe.mpr (isAZeckWord_leafToDigits hv).2
    · intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨hne₁, hm₁⟩ := Finset.mem_erase.mp hv₁
      obtain ⟨hne₂, hm₂⟩ := Finset.mem_erase.mp hv₂
      obtain ⟨_, hvl₁⟩ := mem_prefixLeaves_iff.mp hm₁
      obtain ⟨_, hvl₂⟩ := mem_prefixLeaves_iff.mp hm₂
      cases v₁ with
      | leaf0 => exact absurd rfl hne₁
      | supernode => simp at hvl₁
      | copy m₁ r₁ p₁ hp₁ =>
        cases v₂ with
        | leaf0 => exact absurd rfl hne₂
        | supernode => simp at hvl₂
        | copy m₂ r₂ p₂ hp₂ =>
          have hdig := congrArg AZeckWord.digits heq
          simp only [leafToDigits, List.cons.injEq, Nat.add_right_cancel_iff] at hdig
          obtain ⟨hr_eq, rfl⟩ := hdig
          have hr : r₁ = r₂ := Fin.ext hr_eq
          have hm : m₁ = m₂ := hvl₁.symm.trans hvl₂
          subst hr; subst hm; rfl
    · intro w hw
      have hlen_w : w.digits.length ≤ j := mem_wordFinsetLe.mp hw
      obtain ⟨h, p, hdig⟩ := List.exists_cons_of_ne_nil w.isAZeck.ne_nil
      have hcons : IsAZeckWord a (h :: p) := hdig ▸ w.isAZeck
      obtain ⟨hh0, hhl, _⟩ := (isAZeckWord_cons_iff a h p).mp hcons
      let r : Fin (a.totalLambda - 1) := ⟨h - 1, by omega⟩
      have hr_add : r.1 + 1 = h := Nat.sub_add_cancel hh0
      have hp : IsPath (finiteTree a p.length) p :=
        (isPath_finiteTree_iff_isAZeckWord a p.length r le_rfl).mpr (by rwa [hr_add])
      refine ⟨.copy p.length r p hp, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨by simp, mem_prefixLeaves_iff.mpr ⟨?_, rfl⟩⟩
        rw [hdig, List.length_cons] at hlen_w
        simpa using hlen_w
      · ext1
        simp [leafToDigits, hr_add, hdig]
  have hadd := Finset.card_erase_add_one (leaf0_mem_prefixLeaves a j)
  rw [herase, card_wordFinsetLe] at hadd
  have h1 := a.one_le_seq j
  omega

private theorem leafCount_eq_card_filter (a : LinearRecSpec) (s m : ℕ) :
    leafCount a s m =
      ((prefixNodes a m).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ m)).card := by
  have hset :
      ({v : SkeletonNode a | v.isLeaf ∧ v.cumWeight a s ≤ m} : Set (SkeletonNode a)) =
        ↑((prefixNodes a m).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ m)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset,
      mem_prefixNodes_iff]
    exact ⟨fun ⟨hl, hc⟩ ↦ ⟨(subskeletonIndex_le_cumWeight a s v).trans hc, hl, hc⟩,
      fun ⟨_, hl, hc⟩ ↦ ⟨hl, hc⟩⟩
  rw [leafCount_eq_ncard, hset, Set.ncard_coe_finset]

private theorem add_one_le_seq (a : LinearRecSpec) (n : ℕ) : n + 1 ≤ a.seq n := by
  induction n with
  | zero => rw [Nat.cast_zero, a.seq_le_zero le_rfl]
  | succ n ih =>
    have hlt : a.seq (n : ℕ) < a.seq (n + 1 : ℕ) := a.seq_strictMono_nat (Nat.lt_succ_self n)
    omega

/-- Every positive integer `N ≥ 1` is attained by `leafCount a s` at some positive index `n ≥ 1`. -/
theorem exists_leafCount_eq (a : LinearRecSpec) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ leafCount a s n = N := by
  set z := (prefixLeaves a N).max' ⟨.leaf0, leaf0_mem_prefixLeaves a N⟩
  set M := z.cumWeight a s
  have hM1 : 1 ≤ M := by
    have hle : (.leaf0 : SkeletonNode a) ≤ z := leaf0_le z
    have hcw := cumWeight_mono a s hle
    rw [cumWeight_leaf0] at hcw
    exact hcw
  have hsub : prefixLeaves a N ⊆
      (prefixNodes a M).toFinset.filter (fun v ↦ v.isLeaf ∧ v.cumWeight a s ≤ M) := by
    intro v hv
    obtain ⟨_, hvl⟩ := mem_prefixLeaves_iff.mp hv
    have hvc : v.cumWeight a s ≤ M := cumWeight_mono a s (Finset.le_max' _ v hv)
    exact Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((mem_prefixNodes_iff M v).mpr
        ((subskeletonIndex_le_cumWeight a s v).trans hvc)), hvl, hvc⟩
  have hle_M : N ≤ leafCount a s M := by
    have hcard := Finset.card_le_card hsub
    rw [card_prefixLeaves, ← leafCount_eq_card_filter] at hcard
    exact (Nat.le_add_right N 1).trans ((add_one_le_seq a N).trans hcard)
  obtain ⟨n, hn1, _, hfn⟩ := (leafCount_isSlowSeq a s).exists_eq_of_le hM1 hN hle_M
  exact ⟨n, hn1, hfn⟩

/-- Every natural number `N : ℕ` belongs to the range of `leafCount a s`. -/
theorem exists_leafCount_eq_nat (a : LinearRecSpec) (s N : ℕ) :
    ∃ n : ℕ, leafCount a s n = N := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hpos
  · exact ⟨0, leafCount_zero a s⟩
  · obtain ⟨n, _, hfn⟩ := exists_leafCount_eq a s hpos
    exact ⟨n, hfn⟩

/-- Minimum index `t : ℕ` such that `leafCount a s t = N`. -/
def firstLeafLabel (a : LinearRecSpec) (s N : ℕ) : ℕ :=
  Nat.find (exists_leafCount_eq_nat a s N)

/-- Definitional equality for `firstLeafLabel`. -/
theorem firstLeafLabel_def (a : LinearRecSpec) (s N : ℕ) :
    firstLeafLabel a s N = Nat.find (exists_leafCount_eq_nat a s N) :=
  rfl

/-- At `firstLeafLabel a s N`, `leafCount a s` attains `N`. -/
@[simp]
theorem leafCount_firstLeafLabel (a : LinearRecSpec) (s N : ℕ) :
    leafCount a s (firstLeafLabel a s N) = N :=
  Nat.find_spec (exists_leafCount_eq_nat a s N)

/-- `firstLeafLabel a s N` is less than or equal to every index `n` with `leafCount a s n = N`. -/
theorem firstLeafLabel_le_of_leafCount_eq {a : LinearRecSpec} {s N n : ℕ}
    (h : leafCount a s n = N) : firstLeafLabel a s N ≤ n :=
  Nat.find_min' (exists_leafCount_eq_nat a s N) h

/-- For `N ≥ 1`, the threshold `firstLeafLabel a s N` is positive. -/
theorem one_le_firstLeafLabel (a : LinearRecSpec) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ firstLeafLabel a s N := by
  by_contra hlt
  have h0 : firstLeafLabel a s N = 0 := by omega
  have heq := leafCount_firstLeafLabel a s N
  rw [h0, leafCount_zero] at heq
  omega

/-- Every index `n < firstLeafLabel a s N` has `leafCount a s n < N`. -/
theorem leafCount_lt_of_lt_firstLeafLabel {a : LinearRecSpec} {s N n : ℕ}
    (hn : n < firstLeafLabel a s N) : leafCount a s n < N := by
  have hne : leafCount a s n ≠ N := Nat.find_min (exists_leafCount_eq_nat a s N) hn
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN1
  · exfalso
    have h0 := firstLeafLabel_le_of_leafCount_eq (leafCount_zero a s)
    omega
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
    · rw [leafCount_zero]; exact hN1
    · by_contra hge
      have hgt : N ≤ leafCount a s n := Nat.le_of_not_lt hge
      obtain ⟨m, _, hmn, hfm⟩ := (leafCount_isSlowSeq a s).exists_eq_of_le hn1 hN1 hgt
      have hmin := firstLeafLabel_le_of_leafCount_eq hfm
      omega

/-- Galois-connection characterization: `firstLeafLabel a s N ≤ n ↔ N ≤ leafCount a s n`. -/
theorem firstLeafLabel_le_iff (a : LinearRecSpec) (s N n : ℕ) :
    firstLeafLabel a s N ≤ n ↔ N ≤ leafCount a s n := by
  constructor
  · intro hle
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN1
    · exact Nat.zero_le _
    · have h1 := one_le_firstLeafLabel a s hN1
      have hmono := (leafCount_isSlowSeq a s).mono h1 hle
      rwa [leafCount_firstLeafLabel] at hmono
  · intro hge
    by_contra hgt
    exact not_lt_of_ge hge (leafCount_lt_of_lt_firstLeafLabel (Nat.lt_of_not_ge hgt))

/-- Strict upper-bound characterization: `n < firstLeafLabel a s N ↔ leafCount a s n < N`. -/
theorem lt_firstLeafLabel_iff (a : LinearRecSpec) (s N n : ℕ) :
    n < firstLeafLabel a s N ↔ leafCount a s n < N := by
  rw [← not_le, firstLeafLabel_le_iff, not_le]

/-- Exact minimality characterization of `firstLeafLabel a s N`. -/
theorem firstLeafLabel_eq_iff (a : LinearRecSpec) (s N t : ℕ) :
    firstLeafLabel a s N = t ↔ leafCount a s t = N ∧ ∀ m < t, leafCount a s m < N := by
  constructor
  · rintro rfl
    exact ⟨leafCount_firstLeafLabel a s N, fun _ hm ↦ leafCount_lt_of_lt_firstLeafLabel hm⟩
  · rintro ⟨ht, hlt⟩
    refine le_antisymm (firstLeafLabel_le_of_leafCount_eq ht) ?_
    by_contra hgt
    have := hlt _ (Nat.lt_of_not_ge hgt)
    rw [leafCount_firstLeafLabel] at this
    exact lt_irrefl N this

/-- Characterization of `firstLeafLabel a s N` via `sInf` on `ℕ`. -/
theorem firstLeafLabel_eq_sInf (a : LinearRecSpec) (s N : ℕ) :
    firstLeafLabel a s N = sInf {n : ℕ | leafCount a s n = N} := by
  have hne : ({n : ℕ | leafCount a s n = N} : Set ℕ).Nonempty := exists_leafCount_eq_nat a s N
  exact le_antisymm (firstLeafLabel_le_of_leafCount_eq (Nat.sInf_mem hne))
    (Nat.sInf_le (leafCount_firstLeafLabel a s N))

/-- `N ↦ firstLeafLabel a s N` is strictly increasing on `ℕ`. -/
theorem firstLeafLabel_strictMono (a : LinearRecSpec) (s : ℕ) :
    StrictMono (firstLeafLabel a s) := by
  intro M N hMN
  rw [lt_firstLeafLabel_iff, leafCount_firstLeafLabel]
  exact hMN

/-- `N ↦ firstLeafLabel a s N` is monotone on `ℕ`. -/
theorem firstLeafLabel_mono (a : LinearRecSpec) (s : ℕ) :
    Monotone (firstLeafLabel a s) :=
  (firstLeafLabel_strictMono a s).monotone

@[simp]
theorem firstLeafLabel_zero (a : LinearRecSpec) (s : ℕ) :
    firstLeafLabel a s 0 = 0 :=
  Nat.eq_zero_of_le_zero (firstLeafLabel_le_of_leafCount_eq (leafCount_zero a s))

@[simp]
theorem firstLeafLabel_one (a : LinearRecSpec) (s : ℕ) :
    firstLeafLabel a s 1 = 1 := by
  rw [firstLeafLabel_eq_iff]
  refine ⟨(leafCount_isSlowSeq a s).one_eq, fun m hm ↦ ?_⟩
  have hm0 : m = 0 := by omega
  rw [hm0, leafCount_zero]
  exact zero_lt_one

@[simp]
theorem firstLeafLabel_two (a : LinearRecSpec) (s : ℕ) :
    firstLeafLabel a s 2 = s + 2 := by
  rw [firstLeafLabel_eq_iff]
  refine ⟨leafCount_s_add_two a s, fun m hm ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
  · rw [leafCount_zero]; omega
  · rw [leafCount_init a s hm1 (by omega)]; omega

/-- Every leaf `v` in sub-skeletons `0` through `j` has cumulative weight at most
`firstLeafLabel a s (a.seq j)`. -/
theorem cumWeight_le_firstLeafLabel_seq (a : LinearRecSpec) (s j : ℕ) {v : SkeletonNode a}
    (hvl : v.isLeaf) (hvi : v.subskeletonIndex ≤ j) :
    v.cumWeight a s ≤ firstLeafLabel a s (a.seq j) := by
  set t := firstLeafLabel a s (a.seq j)
  by_contra hgt
  have hlt_cw : t < v.cumWeight a s := Nat.lt_of_not_ge hgt
  have hsub :
      (prefixNodes a t).toFinset.filter (fun u ↦ u.isLeaf ∧ u.cumWeight a s ≤ t) ⊆
        (prefixLeaves a j).erase v := by
    intro u hu
    obtain ⟨_, hul, huc⟩ := Finset.mem_filter.mp hu
    have hne : u ≠ v := fun heq ↦ by rw [heq] at huc; omega
    have hle_uv : u ≤ v := by
      by_contra hvu
      have hcw := cumWeight_mono a s (le_of_not_ge hvu)
      omega
    exact Finset.mem_erase.mpr
      ⟨hne, mem_prefixLeaves_iff.mpr ⟨(subskeletonIndex_le_of_le hle_uv).trans hvi, hul⟩⟩
  have hcard := Finset.card_le_card hsub
  have hv_mem : v ∈ prefixLeaves a j := mem_prefixLeaves_iff.mpr ⟨hvi, hvl⟩
  have herase := Finset.card_erase_add_one hv_mem
  rw [← leafCount_eq_card_filter, leafCount_firstLeafLabel] at hcard
  rw [card_prefixLeaves] at herase
  omega

end FirstLeafLabel

/-! ### 2. Boundary and Well-Definedness Lemmas for `nestedArg` -/

section BoundaryLemmas

private theorem two_le_leafCount_iff (a : LinearRecSpec) (s m : ℕ) :
    2 ≤ leafCount a s m ↔ s + 2 ≤ m := by
  constructor
  · intro h
    by_contra hlt
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · rw [leafCount_zero] at h; omega
    · rw [leafCount_init a s hm1 (by omega)] at h; omega
  · intro hm
    exact (leafCount_s_add_two a s).symm.le.trans
      ((leafCount_isSlowSeq a s).mono (by omega : 1 ≤ s + 2) hm)

private theorem s_add_two_le_cumWeight_of_isLeaf {a : LinearRecSpec} (s : ℕ)
    {v : SkeletonNode a} (hvl : v.isLeaf) (hne : v ≠ .leaf0) :
    s + 2 ≤ v.cumWeight a s := by
  rw [← two_le_leafCount_iff a s]
  set M := v.cumWeight a s
  have hsub : ({.leaf0, v} : Finset (SkeletonNode a)) ⊆
      (prefixNodes a M).toFinset.filter (fun u ↦ u.isLeaf ∧ u.cumWeight a s ≤ M) := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · have hcw : (.leaf0 : SkeletonNode a).cumWeight a s ≤ M := cumWeight_mono a s (leaf0_le v)
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_prefixNodes_iff M .leaf0).mpr (Nat.zero_le M)), trivial, hcw⟩
    · exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_prefixNodes_iff M u).mpr
          (subskeletonIndex_le_cumWeight a s u)), hvl, le_rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne.symm, ← leafCount_eq_card_filter] at hcard
  exact hcard

private theorem cumWeight_add_card_le {a : LinearRecSpec} (s : ℕ) (u : SkeletonNode a)
    (F : Finset (SkeletonNode a)) (hF : F.Nonempty)
    (hgt : ∀ x ∈ F, u < x ∧ ¬ x.isSupernode) :
    u.cumWeight a s + F.card ≤ (F.max' hF).cumWeight a s := by
  induction hn : F.card generalizing F with
  | zero => exact absurd (Finset.card_pos.mpr hF) (by omega)
  | succ c ih =>
    set xmax := F.max' hF
    have hxmax : xmax ∈ F := Finset.max'_mem F hF
    have hxmax_gt := hgt xmax hxmax
    cases c with
    | zero =>
      have hlt := cumWeight_lt_of_lt_of_not_isSupernode a s hxmax_gt.1 hxmax_gt.2
      omega
    | succ c' =>
      set F' := F.erase xmax
      have hcard' : F'.card = c' + 1 := by
        have := Finset.card_erase_add_one hxmax
        dsimp only [F']
        omega
      have hF' : F'.Nonempty := Finset.card_pos.mp (by omega)
      have hgt' : ∀ x ∈ F', u < x ∧ ¬ x.isSupernode :=
        fun x hx ↦ hgt x (Finset.mem_of_mem_erase hx)
      have ih_le := ih F' hF' hgt' hcard'
      set ymax := F'.max' hF'
      have hymax_mem : ymax ∈ F' := Finset.max'_mem F' hF'
      have hymax_lt : ymax < xmax :=
        lt_of_le_of_ne (Finset.le_max' F ymax (Finset.mem_of_mem_erase hymax_mem))
          (Finset.ne_of_mem_erase hymax_mem)
      have hstep := cumWeight_lt_of_lt_of_not_isSupernode a s hymax_lt hxmax_gt.2
      omega

private theorem cumWeight_le_pruned_of_unpruneNode_le {a : LinearRecSpec} (s : ℕ)
    {w : SkeletonNode a} {m : ℕ} (hm : 1 ≤ m)
    (hu : (unpruneNode a w).cumWeight a s ≤ m - 1) :
    w.cumWeight a s ≤ m - s - leafCount a s (m - 1) := by
  set u := unpruneNode a w
  have hu_nl : ¬ u.isLeaf := not_isLeaf_unpruneNode a w
  set A := (prefixNodes a (m - 1)).toFinset.filter (fun x ↦ x.isLeaf ∧ x.cumWeight a s ≤ m - 1)
  have hA_card : leafCount a s (m - 1) = A.card := leafCount_eq_card_filter a s (m - 1)
  set A₁ := A.filter (fun x ↦ x < u)
  set A₂ := A.filter (fun x ↦ ¬ x < u)
  have hsplit : A.card = A₁.card + A₂.card :=
    (Finset.card_filter_add_card_filter_not (fun x ↦ x < u)).symm
  have hA₁_eq : A₁ = u.leavesLt a := by
    ext x
    simp only [A₁, A, Finset.mem_filter, List.mem_toFinset, mem_prefixNodes_iff, mem_leavesLt]
    constructor
    · rintro ⟨⟨_, hxl, _⟩, hlt⟩
      exact ⟨hlt, hxl⟩
    · rintro ⟨hlt, hxl⟩
      have hxc : x.cumWeight a s ≤ m - 1 := (cumWeight_mono a s hlt.le).trans hu
      exact ⟨⟨(subskeletonIndex_le_cumWeight a s x).trans hxc, hxl, hxc⟩, hlt⟩
  have hA₂_bound : u.cumWeight a s + A₂.card ≤ m - 1 := by
    by_cases hA₂ : A₂.Nonempty
    · have hgt : ∀ x ∈ A₂, u < x ∧ ¬ x.isSupernode := by
        intro x hx
        obtain ⟨hxA, hnlt⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, hxl, _⟩ := Finset.mem_filter.mp hxA
        have hne : x ≠ u := fun heq ↦ hu_nl (heq ▸ hxl)
        have hns : ¬ x.isSupernode := by cases x <;> simp at hxl ⊢
        exact ⟨lt_of_le_of_ne (le_of_not_gt hnlt) hne.symm, hns⟩
      have hchain := cumWeight_add_card_le s u A₂ hA₂ hgt
      have hmax_mem : A₂.max' hA₂ ∈ A := (Finset.mem_filter.mp (Finset.max'_mem A₂ hA₂)).1
      have hmax_cw : (A₂.max' hA₂).cumWeight a s ≤ m - 1 := (Finset.mem_filter.mp hmax_mem).2.2
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA₂, Finset.card_empty]
      omega
  have hunp := cumWeight_unpruneNode a s w
  change u.cumWeight a s + 1 = w.cumWeight a s + s + (u.leavesLt a).card at hunp
  rw [hA_card, hsplit, hA₁_eq]
  omega

/-- For every admissible specification `a` and shift `s`, the canonical threshold
`firstLeafLabel a s (a.seq a.order)` is at least `s + a.totalLambda`. -/
theorem add_totalLambda_le_firstLeafLabel_order (a : LinearRecSpec) (s : ℕ) :
    s + a.totalLambda ≤ firstLeafLabel a s (a.seq a.order) := by
  have h2 := a.two_le_totalLambda
  have hord : 1 ≤ a.order := Nat.succ_le_of_lt a.order_pos
  let f : {i : ℕ // i ∈ Finset.range (a.totalLambda - 1)} → SkeletonNode a :=
    fun i ↦ .copy 0 ⟨i.1, Finset.mem_range.mp i.2⟩ [] (isPath_nil _)
  let F : Finset (SkeletonNode a) := (Finset.range (a.totalLambda - 1)).attach.image f
  have hcard : F.card = a.totalLambda - 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      simp only [f, copy.injEq, Fin.mk.injEq, true_and, and_true] at hxy
      exact Subtype.ext hxy
  have hF : F.Nonempty := Finset.card_pos.mp (by omega)
  have hgt : ∀ x ∈ F, (.supernode 0 : SkeletonNode a) < x ∧ ¬ x.isSupernode := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨supernode_lt_copy 0 _ _ _, by simp [f]⟩
  have hchain := cumWeight_add_card_le s (.supernode 0) F hF hgt
  rw [cumWeight_supernode_zero, hcard] at hchain
  obtain ⟨imax, _, hmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem F hF)
  have hmax_le : (F.max' hF).cumWeight a s ≤ firstLeafLabel a s (a.seq a.order) := by
    rw [← hmax_eq]
    exact cumWeight_le_firstLeafLabel_seq a s a.order (by simp [f])
      (by simp only [f, subskeletonIndex_copy]; omega)
  omega

private theorem isPath_replicate_zero (a : LinearRecSpec) (m : ℕ) :
    IsPath (finiteTree a m) (List.replicate m 0) := by
  rw [isPath_def, finiteTree_def, subtreeAt?_finiteSpine_replicate_zero a m le_rfl]
  rfl

private def firstSubskeletonLeaf (a : LinearRecSpec) (m : ℕ) : SkeletonNode a :=
  .copy m ⟨0, Nat.sub_pos_of_lt a.two_le_totalLambda⟩
    (List.replicate m 0) (isPath_replicate_zero a m)

private theorem compareList_replicate_lt_succ (m : ℕ) :
    compareList (List.replicate m 0) (List.replicate (m + 1) 0) = .lt := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ, compareList_cons_cons,
      Nat.compare_eq_eq.mpr rfl]
    exact ih

private theorem cumWeight_firstSubskeletonLeaf_step (a : LinearRecSpec) (s m' : ℕ) {m : ℕ}
    (hm : (firstSubskeletonLeaf a (m' + 1)).cumWeight a s ≤ m) :
    (firstSubskeletonLeaf a m').cumWeight a s ≤ m - s - leafCount a s (m - 1) := by
  have hs2 : s + 2 ≤ (firstSubskeletonLeaf a (m' + 1)).cumWeight a s :=
    s_add_two_le_cumWeight_of_isLeaf s (by simp [firstSubskeletonLeaf])
      (by simp [firstSubskeletonLeaf])
  have hlt_node : unpruneNode a (firstSubskeletonLeaf a m') < firstSubskeletonLeaf a (m' + 1) := by
    simp only [firstSubskeletonLeaf, unpruneNode_copy]
    exact lt_copy_iff_of_eq.mpr (Or.inr ⟨rfl, compareList_replicate_lt_succ m'⟩)
  have hlt_cw :
      (unpruneNode a (firstSubskeletonLeaf a m')).cumWeight a s <
        (firstSubskeletonLeaf a (m' + 1)).cumWeight a s :=
    cumWeight_lt_of_lt_of_not_isSupernode a s hlt_node (by simp [firstSubskeletonLeaf])
  exact cumWeight_le_pruned_of_unpruneNode_le s (by omega) (by omega)

private theorem cumWeight_firstSubskeletonLeaf_order_le (a : LinearRecSpec) (s : ℕ)
    (hord : 2 ≤ a.order) {n l : ℕ}
    (htn : firstLeafLabel a s (a.seq a.order) < n) (hl : l < a.totalLambda) :
    (firstSubskeletonLeaf a (a.order - 1)).cumWeight a s ≤ n - l := by
  set t := firstLeafLabel a s (a.seq a.order)
  set m₀ := a.order - 1
  have hm₀1 : 1 ≤ m₀ := by omega
  have h2 := a.two_le_totalLambda
  rcases eq_or_lt_of_le h2 with htot2 | htot3
  · have hv_le : (firstSubskeletonLeaf a m₀).cumWeight a s ≤ t :=
      cumWeight_le_firstLeafLabel_seq a s a.order (by simp [firstSubskeletonLeaf])
        (by simp only [firstSubskeletonLeaf, subskeletonIndex_copy]; omega)
    omega
  · set L := a.totalLambda - 2
    have hL1 : 1 ≤ L := by omega
    let rootNode : {i : ℕ // i ∈ Finset.range L} → SkeletonNode a :=
      fun i ↦ .copy m₀ ⟨i.1 + 1, by have := Finset.mem_range.mp i.2; omega⟩ [] (isPath_nil _)
    let leafNode : {i : ℕ // i ∈ Finset.range L} → SkeletonNode a :=
      fun i ↦ .copy m₀ ⟨i.1 + 1, by have := Finset.mem_range.mp i.2; omega⟩
        (List.replicate m₀ 0) (isPath_replicate_zero a m₀)
    let F₁ : Finset (SkeletonNode a) := (Finset.range L).attach.image rootNode
    let F₂ : Finset (SkeletonNode a) := (Finset.range L).attach.image leafNode
    have hcard₁ : F₁.card = L := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro x y hxy
        simp only [rootNode, copy.injEq, Fin.mk.injEq, Nat.add_right_cancel_iff, true_and,
          and_true] at hxy
        exact Subtype.ext hxy
    have hcard₂ : F₂.card = L := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro x y hxy
        simp only [leafNode, copy.injEq, Fin.mk.injEq, Nat.add_right_cancel_iff, true_and,
          and_true] at hxy
        exact Subtype.ext hxy
    have hdisj : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hx₂
      simp only [rootNode, leafNode, copy.injEq] at heq
      have hlen := congrArg List.length heq.2.2
      simp only [List.length_replicate, List.length_nil] at hlen
      omega
    let F := F₁ ∪ F₂
    have hcard : F.card = 2 * L := by
      rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]; omega
    have hF : F.Nonempty := Finset.card_pos.mp (by omega)
    have hgt : ∀ x ∈ F, firstSubskeletonLeaf a m₀ < x ∧ ¬ x.isSupernode := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₁
        exact ⟨lt_copy_iff_of_eq.mpr (Or.inl (Nat.succ_pos _)), by simp [rootNode]⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₂
        exact ⟨lt_copy_iff_of_eq.mpr (Or.inl (Nat.succ_pos _)), by simp [leafNode]⟩
    let z : SkeletonNode a :=
      .copy m₀ ⟨L, by omega⟩ (List.replicate m₀ 0) (isPath_replicate_zero a m₀)
    have hz_le_t : z.cumWeight a s ≤ t :=
      cumWeight_le_firstLeafLabel_seq a s a.order (by simp [z])
        (by simp only [z, subskeletonIndex_copy]; omega)
    have hle_z : ∀ x ∈ F, x ≤ z := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₁
        have hi := Finset.mem_range.mp i.2
        rcases lt_or_eq_of_le (by omega : i.1 + 1 ≤ L) with hlt | heq
        · exact (lt_copy_iff_of_eq.mpr (Or.inl hlt)).le
        · refine (lt_copy_iff_of_eq.mpr (Or.inr ⟨Fin.ext heq, ?_⟩)).le
          obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₀ ≠ 0)
          rw [hm', List.replicate_succ]; rfl
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₂
        have hi := Finset.mem_range.mp i.2
        rcases lt_or_eq_of_le (by omega : i.1 + 1 ≤ L) with hlt | heq
        · exact (lt_copy_iff_of_eq.mpr (Or.inl hlt)).le
        · have hfin : (⟨i.1 + 1, by omega⟩ : Fin (a.totalLambda - 1)) = ⟨L, by omega⟩ :=
            Fin.ext heq
          simp only [leafNode, z, hfin, le_rfl]
    have hmax_le_z : (F.max' hF).cumWeight a s ≤ z.cumWeight a s :=
      cumWeight_mono a s (hle_z _ (Finset.max'_mem F hF))
    have hchain := cumWeight_add_card_le s (firstSubskeletonLeaf a m₀) F hF hgt
    rw [hcard] at hchain
    omega

/-- For every `n > firstLeafLabel a s (a.seq a.order)`, `0 ≤ l < Λ`, and `0 ≤ d < μ_l`,
`nestedArg (liftNat (leafCount a s)) n d s l ≥ s + 2`. -/
theorem shift_add_two_le_nestedArg_leafCount (a : LinearRecSpec) (s : ℕ) {n l d : ℕ}
    (htn : firstLeafLabel a s (a.seq a.order) < n)
    (hl : l < a.totalLambda) (hd : d < a.mu l) :
    (s : ℤ) + 2 ≤ nestedArg (liftNat (leafCount a s)) n d s l := by
  have ht_low := add_totalLambda_le_firstLeafLabel_order a s
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt a.order_pos) with hord1 | hord2
  · have hmu_le := a.mu_le_order l
    have hd0 : d = 0 := by omega
    subst hd0
    rw [nestedArg_zero]
    omega
  · set m₀ := a.order - 1
    have hd_le : d ≤ m₀ := by
      have := a.mu_le_order l
      omega
    suffices hinv : ∀ j ≤ m₀,
        ((firstSubskeletonLeaf a (m₀ - j)).cumWeight a s : ℤ) ≤
          nestedArg (liftNat (leafCount a s)) n j s l by
      have hs2 : s + 2 ≤ (firstSubskeletonLeaf a (m₀ - d)).cumWeight a s :=
        s_add_two_le_cumWeight_of_isLeaf s (by simp [firstSubskeletonLeaf])
          (by simp [firstSubskeletonLeaf])
      exact (by exact_mod_cast hs2 : (s : ℤ) + 2 ≤ _).trans (hinv d hd_le)
    intro j hj
    induction j with
    | zero =>
      rw [Nat.sub_zero, nestedArg_zero]
      have h0 := cumWeight_firstSubskeletonLeaf_order_le a s hord2 htn hl
      dsimp only [m₀]
      omega
    | succ j ih =>
      have hj_le : j ≤ m₀ := Nat.le_of_succ_le hj
      have ih_j := ih hj_le
      set R := nestedArg (liftNat (leafCount a s)) n j s l
      have hs2_j : s + 2 ≤ (firstSubskeletonLeaf a (m₀ - j)).cumWeight a s :=
        s_add_two_le_cumWeight_of_isLeaf s (by simp [firstSubskeletonLeaf])
          (by simp [firstSubskeletonLeaf])
      have hR_pos : (s : ℤ) + 2 ≤ R := (by exact_mod_cast hs2_j : (s : ℤ) + 2 ≤ _).trans ih_j
      set M := R.natAbs
      have hRM : R = (M : ℤ) := by omega
      have hcw_le_M : (firstSubskeletonLeaf a (m₀ - j)).cumWeight a s ≤ M := by omega
      have hm_eq : m₀ - j = (m₀ - (j + 1)) + 1 := by omega
      rw [hm_eq] at hcw_le_M
      have hstep := cumWeight_firstSubskeletonLeaf_step a s (m₀ - (j + 1)) hcw_le_M
      have hsub_le := leafCount_le_sub a s (n := M - 1) (by omega)
      rw [nestedArg_succ]
      change _ ≤ R - s - liftNat (leafCount a s) (R - 1)
      rw [hRM, show (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) by omega, liftNat_natCast]
      omega

/-- Every nested argument `nestedArg (liftNat (leafCount a s)) n d s l` for `n > t`,
`0 ≤ l < Λ`, and `0 ≤ d ≤ μ_l` is at least `1`. -/
theorem one_le_nestedArg_leafCount (a : LinearRecSpec) (s : ℕ) {n l d : ℕ}
    (htn : firstLeafLabel a s (a.seq a.order) < n)
    (hl : l < a.totalLambda) (hd : d ≤ a.mu l) :
    1 ≤ nestedArg (liftNat (leafCount a s)) n d s l := by
  rcases lt_or_eq_of_le hd with hlt | rfl
  · have hs2 := shift_add_two_le_nestedArg_leafCount a s htn hl hlt
    omega
  · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (a.mu_pos l).ne'
    rw [hd', nestedArg_succ]
    have hs2 := shift_add_two_le_nestedArg_leafCount a s htn hl (by omega : d' < a.mu l)
    set R := nestedArg (liftNat (leafCount a s)) n d' s l
    set M := R.natAbs
    have hRM : R = (M : ℤ) := by omega
    have hsub_le := leafCount_le_sub a s (n := M - 1) (by omega)
    rw [hRM, show (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) by omega, liftNat_natCast]
    omega

/-- At positive nesting depth `d ≥ 1` and `n > firstLeafLabel a s (a.seq a.order)`,
`nestedArg (liftNat (leafCount a s)) n d s l < n`. -/
theorem nestedArg_leafCount_lt (a : LinearRecSpec) (s l : ℕ) {n d : ℕ}
    (htn : firstLeafLabel a s (a.seq a.order) < n) (hd : 1 ≤ d) :
    nestedArg (liftNat (leafCount a s)) n d s l < n := by
  have ht_low := add_totalLambda_le_firstLeafLabel_order a s
  have h2 := a.two_le_totalLambda
  exact nestedArg_strict_lt (leafCount a s)
    (fun _ hm ↦ (leafCount_isSlowSeq a s).one_le hm) (by omega) hd

end BoundaryLemmas

/-! ### 3. Main Nested-Recurrence Theorem (`thm:main`, Section 3) -/

section MainTheorem

/-- Iterated pruning identity along `nestedArg`: for `n > firstLeafLabel a s (a.seq a.order)`,
`0 ≤ l < Λ`, and `0 ≤ d ≤ μ_l`, pruning `n - l` exactly `d` times reduces the trailing-zero run
length from `μ_l` to `μ_l - d`. -/
theorem zeroRunLeafCount_sub_eq_zeroRunLeafCount_nestedArg (a : LinearRecSpec) (s : ℕ)
    {n l d : ℕ} (htn : firstLeafLabel a s (a.seq a.order) < n)
    (hl : l < a.totalLambda) (hd : d ≤ a.mu l) :
    zeroRunLeafCount a s (a.mu l) (n - l) =
      zeroRunLeafCount a s (a.mu l - d)
        (Int.natAbs (nestedArg (liftNat (leafCount a s)) n d s l)) := by
  induction d with
  | zero =>
    have hs2 := shift_add_two_le_nestedArg_leafCount a s htn hl (a.mu_pos l)
    rw [nestedArg_zero] at hs2 ⊢
    have hna : Int.natAbs ((n : ℤ) - l) = n - l := by omega
    rw [Nat.sub_zero, hna]
  | succ d ih =>
    have hd_lt : d < a.mu l := Nat.lt_of_succ_le hd
    rw [ih hd_lt.le]
    have hs2 := shift_add_two_le_nestedArg_leafCount a s htn hl hd_lt
    set R := nestedArg (liftNat (leafCount a s)) n d s l
    set M := R.natAbs
    have hRM : R = (M : ℤ) := by omega
    have hsub_le := leafCount_le_sub a s (n := M - 1) (by omega)
    have hnext :
        Int.natAbs (nestedArg (liftNat (leafCount a s)) n (d + 1) s l) =
          M - s - leafCount a s (M - 1) := by
      rw [nestedArg_succ]
      change Int.natAbs (R - s - liftNat (leafCount a s) (R - 1)) = _
      rw [hRM, show (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) by omega, liftNat_natCast]
      omega
    have hmu_eq : a.mu l - d = (a.mu l - (d + 1)) + 1 := by omega
    rw [hmu_eq, hnext]
    exact prune_zeroRunLeaf_card a s (a.mu l - (d + 1)) (by omega : s + 2 ≤ M)

/-- For every `n > firstLeafLabel a s (a.seq a.order)` and `0 ≤ l < Λ`, the Type-`l` leaf count
`leafCountOfType a s l n` equals `leafCount a s` evaluated at `R(L_{T,s}, n, μ_l, s, l)`. -/
theorem leafCountOfType_eq_leafCount_nestedArg (a : LinearRecSpec) (s : ℕ) {n l : ℕ}
    (htn : firstLeafLabel a s (a.seq a.order) < n) (hl : l < a.totalLambda) :
    leafCountOfType a s l n =
      leafCount a s (Int.natAbs (nestedArg (liftNat (leafCount a s)) n (a.mu l) s l)) := by
  have hs2 := shift_add_two_le_nestedArg_leafCount a s htn hl (a.mu_pos l)
  rw [nestedArg_zero] at hs2
  rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl1
  · have hsn : s + 2 ≤ n := by omega
    have hsub_le := leafCount_le_sub a s (n := n - 1) (by omega)
    rw [leafCountOfType_zero a s hsn, a.mu_zero, nestedArg_succ, nestedArg_zero]
    simp only [Nat.cast_zero, sub_zero]
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, liftNat_natCast]
    congr 1
    omega
  · rw [leafCountOfType_eq_zeroRunLeafCount a s hl1 hl (by omega),
      zeroRunLeafCount_sub_eq_zeroRunLeafCount_nestedArg a s htn hl le_rfl,
      Nat.sub_self, zeroRunLeafCount_zero]

/-- For `n > firstLeafLabel a s (a.seq a.order)`, `leafCount a s n` satisfies the nested
recurrence `∑_{l=0}^{Λ-1} L_{T,s}(R(L_{T,s}, n, μ_l, s, l))`. -/
theorem leafCount_rec_of_gt_firstLeafLabel (a : LinearRecSpec) (s : ℕ) {n : ℕ}
    (htn : firstLeafLabel a s (a.seq a.order) < n) :
    leafCount a s n =
      ∑ l ∈ Finset.range a.totalLambda,
        leafCount a s (Int.natAbs (nestedArg (liftNat (leafCount a s)) n (a.mu l) s l)) := by
  rw [leafCount_eq_sum_leafCountOfType a s n]
  exact Finset.sum_congr rfl fun l hl ↦
    leafCountOfType_eq_leafCount_nestedArg a s htn (Finset.mem_range.mp hl)

/-- The leaf-counting sequence `leafCount a s` solves the nested recurrence `C_a` with initial
conditions `leafCount a s 1` through `leafCount a s (firstLeafLabel a s (a.seq a.order))`. -/
theorem leafCount_isNestedRecSolution (a : LinearRecSpec) (s : ℕ) :
    IsNestedRecSolution a s (firstLeafLabel a s (a.seq a.order))
      (leafCount a s) (leafCount a s) := by
  rw [isNestedRecSolution_def]
  exact ⟨fun _ _ _ ↦ rfl, fun n htn ↦
    ⟨fun l hl d hd ↦ one_le_nestedArg_leafCount a s htn hl hd,
      leafCount_rec_of_gt_firstLeafLabel a s htn⟩⟩

/-- Any sequence `C : ℕ → ℕ` solving `IsNestedRecSolution` with initial conditions `leafCount a s`
up to `firstLeafLabel a s (a.seq a.order)` agrees with `leafCount a s` on all `n ≥ 1`. -/
theorem eq_leafCount_of_isNestedRecSolution {a : LinearRecSpec} {s : ℕ} {C : ℕ → ℕ}
    (h : IsNestedRecSolution a s (firstLeafLabel a s (a.seq a.order)) (leafCount a s) C)
    {n : ℕ} (hn : 1 ≤ n) : C n = leafCount a s n :=
  eq_of_isNestedRecSolution h (leafCount_isNestedRecSolution a s)
    (fun _ hm _ ↦ (leafCount_isSlowSeq a s).one_le hm) hn

/-- Exact characterization: `C` solves the nested recurrence `C_a` with initial conditions
`leafCount a s 1` through `leafCount a s (firstLeafLabel a s (a.seq a.order))` if and only if
`C n = leafCount a s n` for every `n ≥ 1`. -/
theorem isNestedRecSolution_leafCount_iff (a : LinearRecSpec) (s : ℕ) (C : ℕ → ℕ) :
    IsNestedRecSolution a s (firstLeafLabel a s (a.seq a.order)) (leafCount a s) C ↔
      ∀ n, 1 ≤ n → C n = leafCount a s n := by
  constructor
  · exact fun h n hn ↦ eq_leafCount_of_isNestedRecSolution h hn
  · intro hC
    rw [isNestedRecSolution_def]
    refine ⟨fun n hn _ ↦ hC n hn, fun n htn ↦ ?_⟩
    have harg_eq : ∀ l < a.totalLambda, ∀ d ≤ a.mu l,
        nestedArg (liftNat C) n d s l = nestedArg (liftNat (leafCount a s)) n d s l := by
      intro l hl d hd
      induction d with
      | zero => rfl
      | succ d ih =>
        have hd_lt : d < a.mu l := Nat.lt_of_succ_le hd
        have hprev := ih hd_lt.le
        have hs2 := shift_add_two_le_nestedArg_leafCount a s htn hl hd_lt
        set R := nestedArg (liftNat (leafCount a s)) n d s l
        rw [nestedArg_succ, nestedArg_succ, hprev]
        change R - s - liftNat C (R - 1) = R - s - liftNat (leafCount a s) (R - 1)
        rw [liftNat_of_nonneg C (by omega), liftNat_of_nonneg (leafCount a s) (by omega),
          hC (R - 1).natAbs (by omega)]
    refine ⟨fun l hl d hd ↦ ?_, ?_⟩
    · rw [harg_eq l hl d hd]
      exact one_le_nestedArg_leafCount a s htn hl hd
    · rw [hC n (by have := one_le_firstLeafLabel a s (a.one_le_seq a.order); omega),
        leafCount_rec_of_gt_firstLeafLabel a s htn]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlt := Finset.mem_range.mp hl
      have hpos := one_le_nestedArg_leafCount a s htn hlt le_rfl
      rw [harg_eq l hlt (a.mu l) le_rfl, (hC _ (by omega)).symm]

end MainTheorem

/-! ### 4. Generalized Conolly Binary-Tree Theorem (`thm:contree`, Subsection 1.1) -/

section ConollyTree

/-- For `LinearRecSpec.conolly = [2]` and shift `s`, the canonical threshold
`firstLeafLabel LinearRecSpec.conolly s a_k` equals `s + 2`. -/
theorem firstLeafLabel_conolly (s : ℕ) :
    firstLeafLabel LinearRecSpec.conolly s
      (LinearRecSpec.conolly.seq LinearRecSpec.conolly.order) = s + 2 := by
  have hord : LinearRecSpec.conolly.order = 1 := rfl
  have htot : LinearRecSpec.conolly.totalLambda = 2 := by decide
  rw [hord, Nat.cast_one, LinearRecSpec.seq_one_eq_totalLambda, htot, firstLeafLabel_two]

/-- For every shift `s : ℕ` and positive integer `n ≥ 1`, the leaf-counting sequence of the full
binary tree skeleton `LinearRecSpec.conolly` equals `genConolly s n`. -/
theorem leafCount_conolly_eq_genConolly (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    leafCount LinearRecSpec.conolly s n = genConolly s n := by
  have hsol := leafCount_isNestedRecSolution LinearRecSpec.conolly s
  rw [firstLeafLabel_conolly s] at hsol
  have hsol' : IsNestedRecSolution LinearRecSpec.conolly s (s + 2)
      (fun m ↦ if m ≤ s + 1 then 1 else 2) (leafCount LinearRecSpec.conolly s) := by
    rw [isNestedRecSolution_def] at hsol ⊢
    refine ⟨fun m hm1 hms2 ↦ ?_, hsol.2⟩
    split_ifs with hle
    · exact leafCount_init LinearRecSpec.conolly s hm1 hle
    · have hm_eq : m = s + 2 := by omega
      rw [hm_eq]
      exact leafCount_s_add_two LinearRecSpec.conolly s
  exact eq_genConolly_of_isNestedRecSolution hsol' hn

/-- Functional identity `leafCount LinearRecSpec.conolly s = genConolly s` on all `ℕ`. -/
theorem leafCount_conolly_eq (s : ℕ) :
    leafCount LinearRecSpec.conolly s = genConolly s := by
  ext n
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
  · rw [leafCount_zero, genConolly_zero]
  · exact leafCount_conolly_eq_genConolly s hn1

/-- At `s = 0`, `leafCount LinearRecSpec.conolly 0 n = conollySeq n` for all `n ≥ 1`. -/
theorem leafCount_conolly_zero_eq_conollySeq {n : ℕ} (hn : 1 ≤ n) :
    leafCount LinearRecSpec.conolly 0 n = conollySeq n :=
  leafCount_conolly_eq_genConolly 0 hn

/-- At `s = 1`, `leafCount LinearRecSpec.conolly 1 n = tannySeq n` for all `n ≥ 1`. -/
theorem leafCount_conolly_one_eq_tannySeq {n : ℕ} (hn : 1 ≤ n) :
    leafCount LinearRecSpec.conolly 1 n = tannySeq n :=
  leafCount_conolly_eq_genConolly 1 hn

end ConollyTree

end Papers.arxiv_2203_09340

end
