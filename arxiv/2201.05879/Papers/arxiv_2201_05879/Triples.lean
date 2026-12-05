module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, Alexei Vernitski,
   "Orientation-preserving and orientation-reversing mappings: a new description",
   arXiv:2201.05879v1, https://arxiv.org/abs/2201.05879v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Circular.ZMod
public import Papers.arxiv_2201_05879.Defs

/-!
# Describing Orientation Mappings with Oriented Triples

This module formalizes Section 2 of Peter M. Higgins and Alexei Vernitski,
*Orientation-preserving and orientation-reversing mappings: a new description*
(`arXiv:2201.05879v1`), characterizing orientation-preserving and orientation-reversing
transformations on $\mathrm{Fin}\,n$ via their action on oriented triples and connecting triple
orientation to Mathlib's circular betweenness relation `btw`.

## Main declarations

- `isCyclicSeq_triple_iff`, `isAntiCyclicSeq_triple_iff`,
  `isCyclicSeq_triple_iff_btw`, `isAntiCyclicSeq_triple_iff_btw`,
  `Papers.arxiv_2201_05879.isAntiCyclicSeq_and_not_isCyclicSeq_triple_of_gt`,
  `Papers.arxiv_2201_05879.isCyclicSeq_and_not_isAntiCyclicSeq_triple_of_lt`,
  `Papers.arxiv_2201_05879.isCyclicSeq_triple_finRotate`,
  `isCyclicSeq_triple_right_finRotate`: circular-order bridge for triples over
  linear orders and $\mathrm{Fin}\,n$.
- `Papers.arxiv_2201_05879.IsOrientationPreserving.triple_orientation`,
  `Papers.arxiv_2201_05879.IsOrientationReversing.triple_orientation`,
  `Papers.arxiv_2201_05879.sameOrientation_triple_of_isOrientationPreserving`,
  `Papers.arxiv_2201_05879.sameOrientation_triple_reverse_of_isOrientationReversing`: unconditional
  forward triple-orientation preservation and reversal.
- `Papers.arxiv_2201_05879.alternatingModTwo`,
  `Papers.arxiv_2201_05879.not_isOrientationPreserving_alternatingModTwo`,
  `Papers.arxiv_2201_05879.not_isOrientationReversing_alternatingModTwo`,
  `Papers.arxiv_2201_05879.not_mem_orientationSet_alternatingModTwo`,
  `Papers.arxiv_2201_05879.card_image_alternatingModTwo`,
  `Papers.arxiv_2201_05879.alternatingModTwo_triple_both_orientations`,
  `exists_op_and_or_eq_alternatingModTwo_on_triple`: rank-$2$ counterexample on
  $\mathrm{Fin}\,4$ showing that triple conditions alone cannot exclude non-oriented rank-$2$
  transformations when $n \ge 4$.
- `Papers.arxiv_2201_05879.exists_cyclic_triple_not_isCyclicSeq_of_not_isOrientationPreserving`,
  `Papers.arxiv_2201_05879.exists_cyclic_triple_not_isAntiCyclicSeq_of_not_isOrientationReversing`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_btw`,
  `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple`,
  `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_btw`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple_of_three_le_card`,
  `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple_of_three_le_card`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple_of_mem_orientationSet`,
  `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple_of_mem_orientationSet`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple_of_le_three`,
  `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple_of_le_three`,
  `forall_triple_preserve_iff`, `forall_triple_reverse_iff`:
  contrapositive triple witnesses, sharp repaired equivalences under $|\mathrm{im}(\alpha)| \ne 2$,
  domain specializations, and unconditional classifications over all $\alpha : \mathrm{Fin}\,n \to
  \mathrm{Fin}\,n$.

## Source correspondence

- `Orientation-preserving-version-January-2022.tex`, Section 2,
  `\label{thm:triples}`, forward direction (lines 115–122):
  `Papers.arxiv_2201_05879.IsOrientationPreserving.triple_orientation`,
  `Papers.arxiv_2201_05879.IsOrientationReversing.triple_orientation`,
  `Papers.arxiv_2201_05879.sameOrientation_triple_of_isOrientationPreserving`,
  `Papers.arxiv_2201_05879.sameOrientation_triple_reverse_of_isOrientationReversing`.
- `Orientation-preserving-version-January-2022.tex`, Section 2,
  `\label{thm:triples}`, converse argument (lines 124–166):
  `Papers.arxiv_2201_05879.exists_cyclic_triple_not_isCyclicSeq_of_not_isOrientationPreserving`,
  `Papers.arxiv_2201_05879.exists_cyclic_triple_not_isAntiCyclicSeq_of_not_isOrientationReversing`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_btw`,
  `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple`,
  `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_btw`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple_of_three_le_card`,
  `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple_of_three_le_card`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple_of_mem_orientationSet`,
  `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple_of_mem_orientationSet`,
  `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple_of_le_three`,
  `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple_of_le_three`,
  `Papers.arxiv_2201_05879.forall_triple_preserve_iff`,
  `Papers.arxiv_2201_05879.forall_triple_reverse_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2201_05879

/-! ### Circular-order bridge for triples -/

section LinearOrderTriples

variable {α : Type*} [LinearOrder α]

/-- Over a linear order, a triple `[i, j, k]` is cyclic if and only if one of its three cyclic
rotations is non-decreasing: $(i \le j \land j \le k) \lor (j \le k \land k \le i) \lor
(k \le i \land i \le j)$. -/
theorem isCyclicSeq_triple_iff (i j k : α) :
    IsCyclicSeq [i, j, k] ↔ (i ≤ j ∧ j ≤ k) ∨ (j ≤ k ∧ k ≤ i) ∨ (k ≤ i ∧ i ≤ j) := by
  rw [isCyclicSeq_iff_exists_rotate_isChain]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, ?_⟩
  · rw [← List.rotate_mod [i, j, k] r] at hr
    have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
    change ([i, j, k].rotate (r % 3)).IsChain (· ≤ ·) at hr
    rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h0 | h1 | h2
    · rw [h0] at hr; exact Or.inl (by simpa using hr)
    · rw [h1] at hr; exact Or.inr (Or.inl (by simpa using hr))
    · rw [h2] at hr; exact Or.inr (Or.inr (by simpa using hr))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, by simp [h1, h2]⟩
    · exact ⟨1, by simp [h1, h2]⟩
    · exact ⟨2, by simp [h1, h2]⟩

/-- Over a linear order, a triple `[i, j, k]` is anti-cyclic if and only if one of its three cyclic
rotations is non-increasing: $(k \le j \land j \le i) \lor (j \le i \land i \le k) \lor
(i \le k \land k \le j)$. -/
theorem isAntiCyclicSeq_triple_iff (i j k : α) :
    IsAntiCyclicSeq [i, j, k] ↔ (k ≤ j ∧ j ≤ i) ∨ (j ≤ i ∧ i ≤ k) ∨ (i ≤ k ∧ k ≤ j) := by
  rw [← isCyclicSeq_reverse_iff]
  exact isCyclicSeq_triple_iff k j i

/-- A strictly decreasing triple $i > j > k$ over a linear order is anti-cyclic and not cyclic. -/
theorem isAntiCyclicSeq_and_not_isCyclicSeq_triple_of_gt {i j k : α} (hij : j < i) (hjk : k < j) :
    IsAntiCyclicSeq [i, j, k] ∧ ¬ IsCyclicSeq [i, j, k] := by
  rw [isAntiCyclicSeq_triple_iff, isCyclicSeq_triple_iff]
  refine ⟨Or.inl ⟨le_of_lt hjk, le_of_lt hij⟩, ?_⟩
  rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h3⟩)
  · exact not_lt_of_ge h1 hij
  · exact not_lt_of_ge h1 hjk
  · exact not_lt_of_ge h3 hij

/-- A strictly increasing triple $i < j < k$ over a linear order is cyclic and not anti-cyclic. -/
theorem isCyclicSeq_and_not_isAntiCyclicSeq_triple_of_lt {i j k : α} (hij : i < j) (hjk : j < k) :
    IsCyclicSeq [i, j, k] ∧ ¬ IsAntiCyclicSeq [i, j, k] := by
  have h := isAntiCyclicSeq_and_not_isCyclicSeq_triple_of_gt hjk hij
  rwa [← isAntiCyclicSeq_reverse_iff [i, j, k], ← isCyclicSeq_reverse_iff [i, j, k]]

end LinearOrderTriples

section FinTriples

/-- On $\mathrm{Fin}\,n$, a triple `[i, j, k]` is cyclic if and only if `btw i j k` holds in the
standard circular order on $\mathrm{Fin}\,n$. -/
theorem isCyclicSeq_triple_iff_btw {n : ℕ} (i j k : Fin n) :
    IsCyclicSeq [i, j, k] ↔ btw i j k :=
  (isCyclicSeq_triple_iff i j k).trans Fin.btw_iff.symm

/-- On $\mathrm{Fin}\,n$, a triple `[i, j, k]` is anti-cyclic if and only if `btw k j i` holds in
the standard circular order on $\mathrm{Fin}\,n$. -/
theorem isAntiCyclicSeq_triple_iff_btw {n : ℕ} (i j k : Fin n) :
    IsAntiCyclicSeq [i, j, k] ↔ btw k j i :=
  (isAntiCyclicSeq_triple_iff i j k).trans Fin.btw_iff.symm

/-- For any $i, x \in \mathrm{Fin}\,n$, the triple `[i, finRotate n i, x]` starting with the
cyclically adjacent pair $(i, i + 1 \bmod n)$ is cyclic. -/
theorem isCyclicSeq_triple_finRotate {n : ℕ} (i x : Fin n) :
    IsCyclicSeq [i, finRotate n i, x] := by
  rcases n with _ | m
  · exact i.elim0
  rw [isCyclicSeq_triple_iff]
  by_cases hi : i = Fin.last m
  · subst hi
    rw [finRotate_last]
    exact Or.inr (Or.inl ⟨Fin.zero_le x, Fin.le_last x⟩)
  · have hcoe : (finRotate (m + 1) i : ℕ) = i.val + 1 := coe_finRotate_of_ne_last hi
    have hle : i ≤ finRotate (m + 1) i := Fin.le_def.mpr (by omega)
    rcases le_or_gt (finRotate (m + 1) i) x with h1 | h2
    · exact Or.inl ⟨hle, h1⟩
    · exact Or.inr (Or.inr ⟨Fin.le_def.mpr (by rw [Fin.lt_def, hcoe] at h2; omega), hle⟩)

/-- For any $i, x \in \mathrm{Fin}\,n$, the triple `[x, i, finRotate n i]` ending with the
cyclically adjacent pair $(i, i + 1 \bmod n)$ is cyclic. -/
theorem isCyclicSeq_triple_right_finRotate {n : ℕ} (i x : Fin n) :
    IsCyclicSeq [x, i, finRotate n i] := by
  simpa using
    (isCyclicSeq_rotate_iff [i, finRotate n i, x] 2).mpr (isCyclicSeq_triple_finRotate i x)

end FinTriples

/-! ### Unconditional forward direction on triples -/

section ForwardTriples

/-- Every orientation-preserving transformation on $\mathrm{Fin}\,n$ maps cyclic triples to cyclic
triples and anti-cyclic triples to anti-cyclic triples. -/
theorem IsOrientationPreserving.triple_orientation {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationPreserving α) (i j k : Fin n) :
    (IsCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) ∧
      (IsAntiCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) :=
  ⟨fun hc ↦ hα.map_isCyclicSeq hc, fun ha ↦ hα.map_isAntiCyclicSeq ha⟩

/-- Every orientation-reversing transformation on $\mathrm{Fin}\,n$ maps cyclic triples to
anti-cyclic triples and anti-cyclic triples to cyclic triples. -/
theorem IsOrientationReversing.triple_orientation {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationReversing α) (i j k : Fin n) :
    (IsCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) ∧
      (IsAntiCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) :=
  ⟨fun hc ↦ hα.map_isCyclicSeq hc, fun ha ↦ hα.map_isAntiCyclicSeq ha⟩

/-- If $\alpha \in \mathcal{OP}_n$ and the image triple $[\alpha(i), \alpha(j), \alpha(k)]$ has
three distinct entries, then $[\alpha(i), \alpha(j), \alpha(k)]$ and $[i, j, k]$ have the same
unique orientation. -/
theorem sameOrientation_triple_of_isOrientationPreserving {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationPreserving α) {i j k : Fin n}
    (hcard : 3 ≤ ([α i, α j, α k]).toFinset.card) :
    SameOrientation [α i, α j, α k] [i, j, k] :=
  sameOrientation_map_of_isOrientationPreserving hα (isOrientedSeq_triple i j k) hcard

/-- If $\alpha \in \mathcal{OR}_n$ and the image triple $[\alpha(i), \alpha(j), \alpha(k)]$ has
three distinct entries, then $[\alpha(i), \alpha(j), \alpha(k)]$ and the reversed triple
$[k, j, i]$ have the same unique orientation. -/
theorem sameOrientation_triple_reverse_of_isOrientationReversing {n : ℕ} {α : Fin n → Fin n}
    (hα : IsOrientationReversing α) {i j k : Fin n}
    (hcard : 3 ≤ ([α i, α j, α k]).toFinset.card) :
    SameOrientation [α i, α j, α k] [k, j, i] :=
  sameOrientation_map_reverse_of_isOrientationReversing hα (isOrientedSeq_triple i j k) hcard

end ForwardTriples

/-! ### Rank-2 counterexample on `Fin 4` -/

section CounterexampleFin4

private lemma triple_both_orientations_of_card_image_le_two {n : ℕ} {α : Fin n → Fin n}
    (hcard : (Finset.univ.image α).card ≤ 2) (i j k : Fin n) :
    IsCyclicSeq [α i, α j, α k] ∧ IsAntiCyclicSeq [α i, α j, α k] := by
  have hsub : ([α i, α j, α k]).toFinset ⊆ Finset.univ.image α := by
    intro y hy
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem α (Finset.mem_univ _)
  have hle : ([α i, α j, α k]).toFinset.card ≤ 2 := (Finset.card_le_card hsub).trans hcard
  have hiff := isCyclicSeq_iff_isAntiCyclicSeq_of_card_toFinset_le_two hle
  rcases (isOrientedSeq_iff.mp (isOrientedSeq_triple (α i) (α j) (α k))) with hc | ha
  · exact ⟨hc, hiff.mp hc⟩
  · exact ⟨hiff.mpr ha, ha⟩

/-- The alternating rank-$2$ transformation $0 \mapsto 0, 1 \mapsto 1, 2 \mapsto 0, 3 \mapsto 1$ on
$\mathrm{Fin}\,4$. -/
def alternatingModTwo : Fin 4 → Fin 4 := ![0, 1, 0, 1]

lemma alternatingModTwo_def : alternatingModTwo = ![0, 1, 0, 1] := rfl

@[simp, grind =] lemma alternatingModTwo_zero : alternatingModTwo 0 = 0 := rfl
@[simp, grind =] lemma alternatingModTwo_one : alternatingModTwo 1 = 1 := rfl
@[simp, grind =] lemma alternatingModTwo_two : alternatingModTwo 2 = 0 := rfl
@[simp, grind =] lemma alternatingModTwo_three : alternatingModTwo 3 = 1 := rfl

private lemma map_finRange_alternatingModTwo :
    (List.finRange 4).map alternatingModTwo = [0, 1, 0, 1] := by
  decide

private lemma not_isOrientedSeq_map_alternatingModTwo :
    ¬ IsOrientedSeq ((List.finRange 4).map alternatingModTwo) := by
  rw [map_finRange_alternatingModTwo]
  exact not_isOrientedSeq_quadruple_of_zig_zag (by decide) (by decide) (by decide) (by decide)

/-- The alternating transformation `alternatingModTwo` on $\mathrm{Fin}\,4$ is not
orientation-preserving. -/
theorem not_isOrientationPreserving_alternatingModTwo :
    ¬ IsOrientationPreserving alternatingModTwo := by
  rw [isOrientationPreserving_iff]
  exact fun hc ↦ not_isOrientedSeq_map_alternatingModTwo (isOrientedSeq_iff.mpr (Or.inl hc))

/-- The alternating transformation `alternatingModTwo` on $\mathrm{Fin}\,4$ is not
orientation-reversing. -/
theorem not_isOrientationReversing_alternatingModTwo :
    ¬ IsOrientationReversing alternatingModTwo := by
  rw [isOrientationReversing_iff]
  exact fun ha ↦ not_isOrientedSeq_map_alternatingModTwo (isOrientedSeq_iff.mpr (Or.inr ha))

/-- The alternating transformation `alternatingModTwo` does not belong to
$\mathcal{P}_4 = \mathcal{OP}_4 \cup \mathcal{OR}_4$. -/
theorem not_mem_orientationSet_alternatingModTwo :
    alternatingModTwo ∉ orientationSet 4 := by
  intro h
  rcases mem_orientationSet_iff.mp h with hp | hr
  · exact not_isOrientationPreserving_alternatingModTwo hp
  · exact not_isOrientationReversing_alternatingModTwo hr

/-- The image of `alternatingModTwo` has cardinality $2$. -/
theorem card_image_alternatingModTwo :
    (Finset.univ.image alternatingModTwo).card = 2 := by
  decide

/-- For every triple $(i, j, k)$ in $\mathrm{Fin}\,4$, the image triple under `alternatingModTwo`
is simultaneously cyclic and anti-cyclic. -/
theorem alternatingModTwo_triple_both_orientations (i j k : Fin 4) :
    IsCyclicSeq [alternatingModTwo i, alternatingModTwo j, alternatingModTwo k] ∧
      IsAntiCyclicSeq [alternatingModTwo i, alternatingModTwo j, alternatingModTwo k] :=
  triple_both_orientations_of_card_image_le_two card_image_alternatingModTwo.le i j k

private lemma isOP_and_isOR_fin4_of_rot {β : Fin 4 → Fin 4} (k₁ k₂ : ℕ)
    (h₁ : (((List.finRange 4).map β).rotate k₁).IsChain (· ≤ ·))
    (h₂ : (((List.finRange 4).map β).rotate k₂).IsChain (· ≥ ·)) :
    IsOrientationPreserving β ∧ IsOrientationReversing β :=
  ⟨isOrientationPreserving_iff.mpr ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨k₁, h₁⟩),
    isOrientationReversing_iff.mpr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨k₂, h₂⟩)⟩

private lemma eq_alternatingModTwo_of_zero_ne {x : Fin 4} (hx : (0 : Fin 4) ≠ x) :
    (![1, 1, 0, 1] : Fin 4 → Fin 4) x = alternatingModTwo x := by
  rcases x with ⟨_ | _ | _ | _ | _, hlt⟩
  · exact absurd rfl hx
  · rfl
  · rfl
  · rfl
  · omega

private lemma eq_alternatingModTwo_of_one_ne {x : Fin 4} (hx : (1 : Fin 4) ≠ x) :
    (![0, 0, 0, 1] : Fin 4 → Fin 4) x = alternatingModTwo x := by
  rcases x with ⟨_ | _ | _ | _ | _, hlt⟩
  · rfl
  · exact absurd rfl hx
  · rfl
  · rfl
  · omega

private lemma eq_alternatingModTwo_of_two_ne {x : Fin 4} (hx : (2 : Fin 4) ≠ x) :
    (![0, 1, 1, 1] : Fin 4 → Fin 4) x = alternatingModTwo x := by
  rcases x with ⟨_ | _ | _ | _ | _, hlt⟩
  · rfl
  · rfl
  · exact absurd rfl hx
  · rfl
  · omega

private lemma eq_alternatingModTwo_of_three_ne {x : Fin 4} (hx : (3 : Fin 4) ≠ x) :
    (![0, 1, 0, 0] : Fin 4 → Fin 4) x = alternatingModTwo x := by
  rcases x with ⟨_ | _ | _ | _ | _, hlt⟩
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hx
  · omega

/-- On every triple $(i, j, k)$ in $\mathrm{Fin}\,4$, `alternatingModTwo` agrees pointwise with
some transformation $\beta \in \mathcal{OP}_4 \cap \mathcal{OR}_4$; consequently, no purely
triple-based condition can separate `alternatingModTwo` from $\mathcal{OP}_4 \cap \mathcal{OR}_4$.
-/
theorem exists_op_and_or_eq_alternatingModTwo_on_triple (i j k : Fin 4) :
    ∃ β : Fin 4 → Fin 4, IsOrientationPreserving β ∧ IsOrientationReversing β ∧
      β i = alternatingModTwo i ∧ β j = alternatingModTwo j ∧ β k = alternatingModTwo k := by
  have hcard_lt : ({i, j, k} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    have hle : ({i, j, k} : Finset (Fin 4)).card ≤ 3 :=
      (Finset.card_insert_le i {j, k}).trans (Nat.succ_le_succ Finset.card_le_two)
    simpa using Nat.lt_of_le_of_lt hle (by decide : 3 < 4)
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  obtain ⟨hmi, hmj, hmk⟩ := hm
  rcases m with ⟨_ | _ | _ | _ | _, hlt⟩
  · refine ⟨![1, 1, 0, 1], ?_⟩
    obtain ⟨hop, hor⟩ := isOP_and_isOR_fin4_of_rot (β := ![1, 1, 0, 1]) 2 3 (by decide) (by decide)
    exact ⟨hop, hor, eq_alternatingModTwo_of_zero_ne hmi,
      eq_alternatingModTwo_of_zero_ne hmj, eq_alternatingModTwo_of_zero_ne hmk⟩
  · refine ⟨![0, 0, 0, 1], ?_⟩
    obtain ⟨hop, hor⟩ := isOP_and_isOR_fin4_of_rot (β := ![0, 0, 0, 1]) 0 3 (by decide) (by decide)
    exact ⟨hop, hor, eq_alternatingModTwo_of_one_ne hmi,
      eq_alternatingModTwo_of_one_ne hmj, eq_alternatingModTwo_of_one_ne hmk⟩
  · refine ⟨![0, 1, 1, 1], ?_⟩
    obtain ⟨hop, hor⟩ := isOP_and_isOR_fin4_of_rot (β := ![0, 1, 1, 1]) 0 1 (by decide) (by decide)
    exact ⟨hop, hor, eq_alternatingModTwo_of_two_ne hmi,
      eq_alternatingModTwo_of_two_ne hmj, eq_alternatingModTwo_of_two_ne hmk⟩
  · refine ⟨![0, 1, 0, 0], ?_⟩
    obtain ⟨hop, hor⟩ := isOP_and_isOR_fin4_of_rot (β := ![0, 1, 0, 0]) 2 1 (by decide) (by decide)
    exact ⟨hop, hor, eq_alternatingModTwo_of_three_ne hmi,
      eq_alternatingModTwo_of_three_ne hmj, eq_alternatingModTwo_of_three_ne hmk⟩
  · omega

end CounterexampleFin4

/-! ### Sharp repaired triple characterizations of `OP_n` and `OR_n` -/

section RepairedTheorem3

private lemma val_finRotate {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | m
  · exact i.elim0
  rw [coe_finRotate]
  split_ifs with hi
  · subst hi; simp
  · have hilt : i.val < m := Fin.val_lt_last hi
    rw [Nat.mod_eq_of_lt (by omega)]

private lemma exists_two_descents_of_not_isOrientationPreserving {n : ℕ} {α : Fin n → Fin n}
    (hα : ¬ IsOrientationPreserving α) :
    ∃ i j : Fin n, i ≠ j ∧ α (finRotate n i) < α i ∧ α (finRotate n j) < α j := by
  rw [isOrientationPreserving_iff, isCyclicSeq_iff, Set.not_subsingleton_iff] at hα
  obtain ⟨u, hu, v, hv, huv⟩ := hα
  have hn : 0 < n := by simpa using u.pos
  let i : Fin n := ⟨u.val, by simpa using u.isLt⟩
  let j : Fin n := ⟨v.val, by simpa using v.isLt⟩
  have hij : i ≠ j := fun h ↦ huv (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
  have hstep : ∀ w : Fin ((List.finRange n).map α).length,
      ((List.finRange n).map α)[(w.val + 1) % ((List.finRange n).map α).length]'(
        Nat.mod_lt _ w.pos) = α (finRotate n ⟨w.val, by simpa using w.isLt⟩) := by
    intro w
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
    congr 1
    ext
    exact (val_finRotate ⟨w.val, by simpa using w.isLt⟩).symm
  have hcurr : ∀ w : Fin ((List.finRange n).map α).length,
      ((List.finRange n).map α)[w.val] = α ⟨w.val, by simpa using w.isLt⟩ := by
    intro w
    simp only [List.getElem_map, List.getElem_finRange]
    congr 1
  refine ⟨i, j, hij, ?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, hstep u, hcurr u] using hu
  · simpa only [Set.mem_ofPred_eq, hstep v, hcurr v] using hv

private lemma isCyclicSeq_five_or_swap {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hji' : j ≠ finRotate n i) (hij' : i ≠ finRotate n j)
    (hki : k ≠ i) (hki' : k ≠ finRotate n i) (hkj : k ≠ j) (hkj' : k ≠ finRotate n j) :
    IsCyclicSeq [i, finRotate n i, k, j, finRotate n j] ∨
      IsCyclicSeq [j, finRotate n j, k, i, finRotate n i] := by
  wlog hij_lt : i < j generalizing i j
  · exact (this hij.symm hij' hji' hkj hkj' hki hki'
      (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)).symm
  rcases n with _ | m
  · exact i.elim0
  set i' := finRotate (m + 1) i
  set j' := finRotate (m + 1) j
  have hi_ne_last : i ≠ Fin.last m := ne_of_lt (lt_of_lt_of_le hij_lt (Fin.le_last j))
  have hi'_val : i'.val = i.val + 1 := coe_finRotate_of_ne_last hi_ne_last
  have hii'_le : i ≤ i' := Fin.le_def.mpr (by omega)
  have hj_ne_i' : j.val ≠ i'.val := fun h ↦ hji' (Fin.ext h)
  have hi'j_lt : i' < j := Fin.lt_def.mpr (by rw [Fin.lt_def] at hij_lt; omega)
  by_cases hmid : i' < k ∧ k < j
  · refine Or.inl ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ?_)
    by_cases hj_last : j = Fin.last m
    · refine ⟨4, ?_⟩
      have hj'0 : j' = 0 := by simp [j', hj_last]
      simp [hj'0, hii'_le, le_of_lt hmid.1, le_of_lt hmid.2]
    · refine ⟨0, ?_⟩
      have hj'_val : j'.val = j.val + 1 := coe_finRotate_of_ne_last hj_last
      have hjj'_le : j ≤ j' := Fin.le_def.mpr (by omega)
      simp [hii'_le, le_of_lt hmid.1, le_of_lt hmid.2, hjj'_le]
  · refine Or.inr ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ?_)
    have hk_out : k.val < i.val ∨ j.val < k.val := by
      have hki_v : k.val ≠ i.val := Fin.val_ne_of_ne hki
      have hki'_v : k.val ≠ i'.val := Fin.val_ne_of_ne hki'
      have hkj_v : k.val ≠ j.val := Fin.val_ne_of_ne hkj
      simp only [Fin.lt_def] at hmid
      omega
    by_cases hj_last : j = Fin.last m
    · have hk_lt_i : k < i := Fin.lt_def.mpr (by
        rcases hk_out with hlt | hgt
        · exact hlt
        · exfalso; have := k.isLt; simp [hj_last] at hgt; omega)
      have hj'0 : j' = 0 := by simp [j', hj_last]
      refine ⟨1, ?_⟩
      simp [hj'0, le_of_lt hk_lt_i, hii'_le, hj_last, Fin.le_last i']
    · have hj'_val : j'.val = j.val + 1 := coe_finRotate_of_ne_last hj_last
      have hjj'_le : j ≤ j' := Fin.le_def.mpr (by omega)
      rcases hk_out with hlt | hgt
      · refine ⟨2, ?_⟩
        simp [Fin.le_def.mpr (le_of_lt hlt), hii'_le, le_of_lt hi'j_lt, hjj'_le]
      · have hkj'_v : k.val ≠ j'.val := Fin.val_ne_of_ne hkj'
        have hj'k_le : j' ≤ k := Fin.le_def.mpr (by omega)
        refine ⟨3, ?_⟩
        simp [hii'_le, le_of_lt hi'j_lt, hjj'_le, hj'k_le]

private lemma nodup_triple_of_gt {m : ℕ} {a b c : Fin m} (hab : b < a) (hbc : c < b) :
    [a, b, c].Nodup := by
  simp [ne_of_gt hab, ne_of_gt (lt_trans hbc hab), ne_of_gt hbc]

private lemma exists_cyclic_triple_gt_of_case3 {n : ℕ} {α : Fin n → Fin n} {i j k : Fin n}
    (h5 : IsCyclicSeq [i, finRotate n i, k, j, finRotate n j])
    (hi : α (finRotate n i) < α i)
    (hij'α : α (finRotate n i) = α (finRotate n j))
    (hk1 : α k ≠ α i) (hk2 : α k ≠ α (finRotate n i)) :
    ∃ r s t : Fin n, IsCyclicSeq [r, s, t] ∧ α t < α s ∧ α s < α r := by
  rcases lt_or_gt_of_ne hk1 with hk_lt | hk_gt
  · rcases lt_or_gt_of_ne hk2 with hk_lt' | hk_gt'
    · exact ⟨i, finRotate n i, k, isCyclicSeq_triple_finRotate i k, hk_lt', hi⟩
    · have hsub : [i, k, finRotate n j].Sublist [i, finRotate n i, k, j, finRotate n j] := by
        simp
      exact ⟨i, k, finRotate n j, h5.sublist hsub, hij'α ▸ hk_gt', hk_lt⟩
  · exact ⟨k, i, finRotate n i, isCyclicSeq_triple_right_finRotate i k, hi, hk_gt⟩

/-- If $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ has image of size at least $3$ and is not
orientation-preserving, then there exists a cyclic triple $[r, s, t]$ whose image
$[\alpha(r), \alpha(s), \alpha(t)]$ has pairwise distinct entries, is anti-cyclic, and is not
cyclic. -/
theorem exists_cyclic_triple_not_isCyclicSeq_of_not_isOrientationPreserving {n : ℕ}
    {α : Fin n → Fin n} (hcard : 3 ≤ (Finset.univ.image α).card)
    (hα : ¬ IsOrientationPreserving α) :
    ∃ r s t : Fin n, IsCyclicSeq [r, s, t] ∧ [α r, α s, α t].Nodup ∧
      IsAntiCyclicSeq [α r, α s, α t] ∧ ¬ IsCyclicSeq [α r, α s, α t] := by
  suffices hgt : ∃ r s t : Fin n, IsCyclicSeq [r, s, t] ∧ α t < α s ∧ α s < α r by
    obtain ⟨r, s, t, hc, hts, hsr⟩ := hgt
    obtain ⟨ha, hnc⟩ := isAntiCyclicSeq_and_not_isCyclicSeq_triple_of_gt hsr hts
    exact ⟨r, s, t, hc, nodup_triple_of_gt hsr hts, ha, hnc⟩
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_descents_of_not_isOrientationPreserving hα
  rcases lt_trichotomy (α i) (α j) with hij_lt | hijα | hji_lt
  · exact ⟨j, i, finRotate n i, isCyclicSeq_triple_right_finRotate i j, hi, hij_lt⟩
  · rcases lt_trichotomy (α (finRotate n i)) (α (finRotate n j)) with hij'_lt | hij'α | hji'_lt
    · exact ⟨j, finRotate n j, finRotate n i,
        isCyclicSeq_triple_finRotate j (finRotate n i), hij'_lt, hj⟩
    · have hnot_sub : ¬ Finset.univ.image α ⊆ {α i, α (finRotate n i)} := by
        intro hsub
        have hle2 : (Finset.univ.image α).card ≤ 2 :=
          (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      obtain ⟨y, hy_mem, hy_not⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy_mem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
      obtain ⟨hk1, hk2⟩ := hy_not
      have hji' : j ≠ finRotate n i := fun h ↦ ne_of_gt hi (hijα.trans (congrArg α h))
      have hij' : i ≠ finRotate n j := fun h ↦ ne_of_gt hj (hijα.symm.trans (congrArg α h))
      have hki : k ≠ i := fun h ↦ hk1 (congrArg α h)
      have hki' : k ≠ finRotate n i := fun h ↦ hk2 (congrArg α h)
      have hkj : k ≠ j := fun h ↦ hk1 (hijα ▸ congrArg α h)
      have hkj' : k ≠ finRotate n j := fun h ↦ hk2 (hij'α ▸ congrArg α h)
      rcases isCyclicSeq_five_or_swap hij hji' hij' hki hki' hkj hkj' with h5 | h5'
      · exact exists_cyclic_triple_gt_of_case3 h5 hi hij'α hk1 hk2
      · exact exists_cyclic_triple_gt_of_case3 h5' hj hij'α.symm
          (hijα ▸ hk1) (hij'α ▸ hk2)
    · exact ⟨i, finRotate n i, finRotate n j,
        isCyclicSeq_triple_finRotate i (finRotate n j), hji'_lt, hi⟩
  · exact ⟨i, j, finRotate n j, isCyclicSeq_triple_right_finRotate j i, hj, hji_lt⟩

/-- If $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ has image of size at least $3$ and is not
orientation-reversing, then there exists a cyclic triple $[r, s, t]$ whose image
$[\alpha(r), \alpha(s), \alpha(t)]$ has pairwise distinct entries, is cyclic, and is not
anti-cyclic. -/
theorem exists_cyclic_triple_not_isAntiCyclicSeq_of_not_isOrientationReversing {n : ℕ}
    {α : Fin n → Fin n} (hcard : 3 ≤ (Finset.univ.image α).card)
    (hα : ¬ IsOrientationReversing α) :
    ∃ r s t : Fin n, IsCyclicSeq [r, s, t] ∧ [α r, α s, α t].Nodup ∧
      IsCyclicSeq [α r, α s, α t] ∧ ¬ IsAntiCyclicSeq [α r, α s, α t] := by
  let β : Fin n → Fin n := Fin.rev ∘ α
  have hcardβ : 3 ≤ (Finset.univ.image β).card := by
    have himg : Finset.univ.image β = (Finset.univ.image α).image Fin.rev := by
      ext y; simp [β]
    rw [himg, Finset.card_image_of_injective _ Fin.rev_injective]
    exact hcard
  have hnotβ : ¬ IsOrientationPreserving β := by
    intro hβ
    apply hα
    rw [isOrientationReversing_iff]
    have hrev := (isOrientationReversing_rev n).map_isCyclicSeq (isOrientationPreserving_iff.mp hβ)
    have hmap : ((List.finRange n).map β).map Fin.rev = (List.finRange n).map α := by
      rw [List.map_map]; congr 1; ext x; simp [β]
    rwa [hmap] at hrev
  obtain ⟨r, s, t, hc, hnodupβ, haβ, hncβ⟩ :=
    exists_cyclic_triple_not_isCyclicSeq_of_not_isOrientationPreserving hcardβ hnotβ
  have hmap_triple : [β r, β s, β t].map Fin.rev = [α r, α s, α t] := by
    simp [β]
  have hcα : IsCyclicSeq [α r, α s, α t] := by
    rw [← hmap_triple]
    exact (isOrientationReversing_rev n).map_isAntiCyclicSeq haβ
  have hnodupα : [α r, α s, α t].Nodup := by
    rw [← hmap_triple]
    exact hnodupβ.map Fin.rev_injective
  have hnaα : ¬ IsAntiCyclicSeq [α r, α s, α t] := fun haα ↦
    hncβ (by simpa [β] using (isOrientationReversing_rev n).map_isAntiCyclicSeq haα)
  exact ⟨r, s, t, hc, hnodupα, hcα, hnaα⟩

private lemma isOrientationPreserving_and_reversing_of_card_image_le_one {n : ℕ}
    {α : Fin n → Fin n} (hcard : (Finset.univ.image α).card ≤ 1) :
    IsOrientationPreserving α ∧ IsOrientationReversing α := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨isOrientationPreserving_iff.mpr (by simp), isOrientationReversing_iff.mpr (by simp)⟩
  · let z : Fin n := ⟨0, hn⟩
    have hconst : α = fun _ ↦ α z := funext fun x ↦
      Finset.card_le_one.mp hcard (α x) (Finset.mem_image_of_mem α (Finset.mem_univ x))
        (α z) (Finset.mem_image_of_mem α (Finset.mem_univ z))
    rw [hconst]
    exact ⟨isOrientationPreserving_const (α z), isOrientationReversing_const (α z)⟩

/-- For any $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ with $|\mathrm{im}(\alpha)| \ne 2$,
$\alpha$ is orientation-preserving if and only if it preserves both cyclic and anti-cyclic
orientations on every triple. -/
theorem isOrientationPreserving_iff_forall_triple {n : ℕ} {α : Fin n → Fin n}
    (hcard : (Finset.univ.image α).card ≠ 2) :
    IsOrientationPreserving α ↔
      ∀ i j k : Fin n,
        (IsCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) ∧
          (IsAntiCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) := by
  refine ⟨fun hα i j k ↦ hα.triple_orientation i j k, fun h ↦ ?_⟩
  rcases (by omega : (Finset.univ.image α).card ≤ 1 ∨ 3 ≤ (Finset.univ.image α).card) with
    hle | hge
  · exact (isOrientationPreserving_and_reversing_of_card_image_le_one hle).1
  · by_contra hnot
    obtain ⟨r, s, t, hc, _, _, hnc⟩ :=
      exists_cyclic_triple_not_isCyclicSeq_of_not_isOrientationPreserving hge hnot
    exact hnc ((h r s t).1 hc)

/-- For any $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ with $|\mathrm{im}(\alpha)| \ne 2$,
$\alpha$ is orientation-preserving if and only if it preserves circular betweenness `btw` on all
triples in $\mathrm{Fin}\,n$. -/
theorem isOrientationPreserving_iff_forall_btw {n : ℕ} {α : Fin n → Fin n}
    (hcard : (Finset.univ.image α).card ≠ 2) :
    IsOrientationPreserving α ↔ ∀ i j k : Fin n, btw i j k → btw (α i) (α j) (α k) := by
  rw [isOrientationPreserving_iff_forall_triple hcard]
  refine ⟨fun h i j k hbtw ↦ ?_, fun h i j k ↦ ⟨fun hc ↦ ?_, fun ha ↦ ?_⟩⟩
  · exact (isCyclicSeq_triple_iff_btw (α i) (α j) (α k)).mp
      ((h i j k).1 ((isCyclicSeq_triple_iff_btw i j k).mpr hbtw))
  · exact (isCyclicSeq_triple_iff_btw (α i) (α j) (α k)).mpr
      (h i j k ((isCyclicSeq_triple_iff_btw i j k).mp hc))
  · exact (isAntiCyclicSeq_triple_iff_btw (α i) (α j) (α k)).mpr
      (h k j i ((isAntiCyclicSeq_triple_iff_btw i j k).mp ha))

/-- For any $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ with $|\mathrm{im}(\alpha)| \ne 2$,
$\alpha$ is orientation-reversing if and only if it reverses cyclic and anti-cyclic orientations on
every triple. -/
theorem isOrientationReversing_iff_forall_triple {n : ℕ} {α : Fin n → Fin n}
    (hcard : (Finset.univ.image α).card ≠ 2) :
    IsOrientationReversing α ↔
      ∀ i j k : Fin n,
        (IsCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) ∧
          (IsAntiCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) := by
  refine ⟨fun hα i j k ↦ hα.triple_orientation i j k, fun h ↦ ?_⟩
  rcases (by omega : (Finset.univ.image α).card ≤ 1 ∨ 3 ≤ (Finset.univ.image α).card) with
    hle | hge
  · exact (isOrientationPreserving_and_reversing_of_card_image_le_one hle).2
  · by_contra hnot
    obtain ⟨r, s, t, hc, _, _, hna⟩ :=
      exists_cyclic_triple_not_isAntiCyclicSeq_of_not_isOrientationReversing hge hnot
    exact hna ((h r s t).1 hc)

/-- For any $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ with $|\mathrm{im}(\alpha)| \ne 2$,
$\alpha$ is orientation-reversing if and only if it reverses circular betweenness `btw` on all
triples in $\mathrm{Fin}\,n$. -/
theorem isOrientationReversing_iff_forall_btw {n : ℕ} {α : Fin n → Fin n}
    (hcard : (Finset.univ.image α).card ≠ 2) :
    IsOrientationReversing α ↔ ∀ i j k : Fin n, btw i j k → btw (α k) (α j) (α i) := by
  rw [isOrientationReversing_iff_forall_triple hcard]
  refine ⟨fun h i j k hbtw ↦ ?_, fun h i j k ↦ ⟨fun hc ↦ ?_, fun ha ↦ ?_⟩⟩
  · exact (isAntiCyclicSeq_triple_iff_btw (α i) (α j) (α k)).mp
      ((h i j k).1 ((isCyclicSeq_triple_iff_btw i j k).mpr hbtw))
  · exact (isAntiCyclicSeq_triple_iff_btw (α i) (α j) (α k)).mpr
      (h i j k ((isCyclicSeq_triple_iff_btw i j k).mp hc))
  · exact (isCyclicSeq_triple_iff_btw (α i) (α j) (α k)).mpr
      (h k j i ((isAntiCyclicSeq_triple_iff_btw i j k).mp ha))

/-- For any $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ with $|\mathrm{im}(\alpha)| \ge 3$,
$\alpha$ is orientation-preserving if and only if it preserves triple orientations. -/
theorem isOrientationPreserving_iff_forall_triple_of_three_le_card {n : ℕ} {α : Fin n → Fin n}
    (hcard : 3 ≤ (Finset.univ.image α).card) :
    IsOrientationPreserving α ↔
      ∀ i j k : Fin n,
        (IsCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) ∧
          (IsAntiCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) :=
  isOrientationPreserving_iff_forall_triple (by omega)

/-- For any $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ with $|\mathrm{im}(\alpha)| \ge 3$,
$\alpha$ is orientation-reversing if and only if it reverses triple orientations. -/
theorem isOrientationReversing_iff_forall_triple_of_three_le_card {n : ℕ} {α : Fin n → Fin n}
    (hcard : 3 ≤ (Finset.univ.image α).card) :
    IsOrientationReversing α ↔
      ∀ i j k : Fin n,
        (IsCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) ∧
          (IsAntiCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) :=
  isOrientationReversing_iff_forall_triple (by omega)

/-- Within $\mathcal{P}_n = \mathcal{OP}_n \cup \mathcal{OR}_n$, $\alpha$ is
orientation-preserving if and only if it preserves triple orientations. -/
theorem isOrientationPreserving_iff_forall_triple_of_mem_orientationSet {n : ℕ}
    {α : Fin n → Fin n} (hP : α ∈ orientationSet n) :
    IsOrientationPreserving α ↔
      ∀ i j k : Fin n,
        (IsCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) ∧
          (IsAntiCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) := by
  by_cases hcard : (Finset.univ.image α).card = 2
  · have hmem : (α : Function.End (Fin n)) ∈
        orientationPreservingSet n ∩ orientationReversingSet n := by
      rw [orientationPreservingSet_inter_orientationReversingSet]
      exact ⟨hP, hcard.le⟩
    have hop : IsOrientationPreserving α := mem_orientationPreservingSet_iff.mp hmem.1
    exact ⟨fun _ i j k ↦ hop.triple_orientation i j k, fun _ ↦ hop⟩
  · exact isOrientationPreserving_iff_forall_triple hcard

/-- Within $\mathcal{P}_n = \mathcal{OP}_n \cup \mathcal{OR}_n$, $\alpha$ is
orientation-reversing if and only if it reverses triple orientations. -/
theorem isOrientationReversing_iff_forall_triple_of_mem_orientationSet {n : ℕ}
    {α : Fin n → Fin n} (hP : α ∈ orientationSet n) :
    IsOrientationReversing α ↔
      ∀ i j k : Fin n,
        (IsCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) ∧
          (IsAntiCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) := by
  by_cases hcard : (Finset.univ.image α).card = 2
  · have hmem : (α : Function.End (Fin n)) ∈
        orientationPreservingSet n ∩ orientationReversingSet n := by
      rw [orientationPreservingSet_inter_orientationReversingSet]
      exact ⟨hP, hcard.le⟩
    have hor : IsOrientationReversing α := mem_orientationReversingSet_iff.mp hmem.2
    exact ⟨fun _ i j k ↦ hor.triple_orientation i j k, fun _ ↦ hor⟩
  · exact isOrientationReversing_iff_forall_triple hcard

private lemma mem_orientationSet_of_le_three {n : ℕ} (hn : n ≤ 3) (α : Fin n → Fin n) :
    α ∈ orientationSet n := by
  refine mem_orientationSet_iff.mpr ?_
  rw [isOrientationPreserving_iff, isOrientationReversing_iff, ← isOrientedSeq_iff]
  rcases n with _ | _ | _ | _ | _
  · simp
  · simp [List.finRange_succ]
  · simp [List.finRange_succ]
  · simpa [List.finRange_succ] using isOrientedSeq_triple (α 0) (α 1) (α 2)
  · omega

/-- For $n \le 3$, $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is orientation-preserving if and
only if it preserves triple orientations (unconditionally, with no rank restriction). -/
theorem isOrientationPreserving_iff_forall_triple_of_le_three {n : ℕ} {α : Fin n → Fin n}
    (hn : n ≤ 3) :
    IsOrientationPreserving α ↔
      ∀ i j k : Fin n,
        (IsCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) ∧
          (IsAntiCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) :=
  isOrientationPreserving_iff_forall_triple_of_mem_orientationSet
    (mem_orientationSet_of_le_three hn α)

/-- For $n \le 3$, $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is orientation-reversing if and
only if it reverses triple orientations (unconditionally, with no rank restriction). -/
theorem isOrientationReversing_iff_forall_triple_of_le_three {n : ℕ} {α : Fin n → Fin n}
    (hn : n ≤ 3) :
    IsOrientationReversing α ↔
      ∀ i j k : Fin n,
        (IsCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) ∧
          (IsAntiCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) :=
  isOrientationReversing_iff_forall_triple_of_mem_orientationSet
    (mem_orientationSet_of_le_three hn α)

/-- Unconditional classification over all $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$: $\alpha$
preserves cyclic and anti-cyclic orientations on every triple if and only if $\alpha$ is
orientation-preserving or $|\mathrm{im}(\alpha)| = 2$. -/
theorem forall_triple_preserve_iff {n : ℕ} (α : Fin n → Fin n) :
    (∀ i j k : Fin n,
      (IsCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k]) ∧
        (IsAntiCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k])) ↔
      IsOrientationPreserving α ∨ (Finset.univ.image α).card = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hcard : (Finset.univ.image α).card = 2
    · exact Or.inr hcard
    · exact Or.inl ((isOrientationPreserving_iff_forall_triple hcard).mpr h)
  · rintro (hα | hcard) i j k
    · exact hα.triple_orientation i j k
    · have hb := triple_both_orientations_of_card_image_le_two hcard.le i j k
      exact ⟨fun _ ↦ hb.1, fun _ ↦ hb.2⟩

/-- Unconditional classification over all $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$: $\alpha$
reverses cyclic and anti-cyclic orientations on every triple if and only if $\alpha$ is
orientation-reversing or $|\mathrm{im}(\alpha)| = 2$. -/
theorem forall_triple_reverse_iff {n : ℕ} (α : Fin n → Fin n) :
    (∀ i j k : Fin n,
      (IsCyclicSeq [i, j, k] → IsAntiCyclicSeq [α i, α j, α k]) ∧
        (IsAntiCyclicSeq [i, j, k] → IsCyclicSeq [α i, α j, α k])) ↔
      IsOrientationReversing α ∨ (Finset.univ.image α).card = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hcard : (Finset.univ.image α).card = 2
    · exact Or.inr hcard
    · exact Or.inl ((isOrientationReversing_iff_forall_triple hcard).mpr h)
  · rintro (hα | hcard) i j k
    · exact hα.triple_orientation i j k
    · have hb := triple_both_orientations_of_card_image_le_two hcard.le i j k
      exact ⟨fun _ ↦ hb.2, fun _ ↦ hb.1⟩

end RepairedTheorem3

end Papers.arxiv_2201_05879

end
