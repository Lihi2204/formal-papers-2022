module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harigovind V R, Pramod P Nair, "On The
   Diameter of Pancake Graphs", arXiv:2204.08184, https://arxiv.org/abs/2204.08184. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Pancake.Basic
public import PaperLib.Combinatorics.SimpleGraph.Pancake.Pancyclic
public import PaperLib.Combinatorics.SimpleGraph.Pancake.PancyclicFour

import Mathlib.Tactic.FinCases

/-!
# Pancake Graphs: Action, Generator Words, Adjacency Blocks, and Small Diameters

Foundational paper-specific definitions and results for Harigovind V R and Pramod P Nair,
*On The Diameter of Pancake Graphs* (`arXiv:2204.08184v1`), covering the Abstract, Introduction,
and Literary Review (`Gates1979` adjacency/block/free-position terminology and small-order values
of Table 1):

1. **Prefix-reversal action and shortest generator words**: Equation (1) for the right action of
   `prefixRev n k` (`prefixRev_mul_action_eq`), shortest generating flip-word characterization of
   graph distance (`dist_pancakeGraph_eq_sInf_flipWord`) and diameter
   (`diam_pancakeGraph_eq_sSup_flipWord`), and the structural properties of `pancakeGraph n`
   (looplessness, `(n - 1)`-regularity, connectivity, vertex-transitivity, hierarchical copy
   decomposition, `P_3 ≃g cycleGraph 6`, Hamiltonicity, and pancyclicity).
2. **Gates--Papadimitriou adjacency, blocks, and free entries**: `IsAdjPair`, `IsBlock`, and
   `IsFreePos` together with concrete witnesses, plus the linear non-circular breakpoint bound
   `linearBreakpoints_le_dist_one` and `linearBreakpoints_le_diam`.
3. **Exact small-order diameters (`Table 1`, `n = 2, 3, 4, 5`)**: `diam_pancakeGraph_two`,
   `diam_pancakeGraph_three`, `diam_pancakeGraph_four`, and `diam_pancakeGraph_five`.

## Main declarations

* `Papers.arxiv_2204_08184.IsFlipWord`, `Papers.arxiv_2204_08184.prefixRev_mul_action_eq`,
  `Papers.arxiv_2204_08184.exists_walk_length_eq_pancakeGraph_iff_flipWord`,
  `Papers.arxiv_2204_08184.dist_pancakeGraph_eq_sInf_flipWord`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_eq_sSup_dist_one`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_eq_sSup_flipWord`,
  `Papers.arxiv_2204_08184.pancakeGraph_basic_properties`,
  `Papers.arxiv_2204_08184.pancakeGraph_hierarchical_and_cycle_properties`.
* `Papers.arxiv_2204_08184.IsAdjPair`, `Papers.arxiv_2204_08184.IsBlock`,
  `Papers.arxiv_2204_08184.IsFreePos`, `Papers.arxiv_2204_08184.isBlock_one_fin5`,
  `Papers.arxiv_2204_08184.isFreePos_and_wrapAdj_fin5`,
  `Papers.arxiv_2204_08184.valExt`,
  `Papers.arxiv_2204_08184.linearBreakpoints`,
  `Papers.arxiv_2204_08184.linearBreakpoints_one`,
  `Papers.arxiv_2204_08184.linearBreakpoints_mul_prefixRev_le`,
  `Papers.arxiv_2204_08184.linearBreakpoints_le_dist_one`,
  `Papers.arxiv_2204_08184.linearBreakpoints_le_diam`.
* `Papers.arxiv_2204_08184.diam_pancakeGraph_two`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_three`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_four`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_five`.

## Source correspondence

Corresponds to `Harigovind.tex` (`arXiv:2204.08184v1`):
* Abstract & Introduction (lines 14--24): `IsFlipWord`, `prefixRev_mul_action_eq`,
  `dist_pancakeGraph_eq_sInf_flipWord`, `diam_pancakeGraph_eq_sSup_flipWord`,
  `pancakeGraph_basic_properties`, `pancakeGraph_hierarchical_and_cycle_properties`.
* Literary Review (`Gates1979` definitions, lines 27--30): `IsAdjPair`, `IsBlock`, `IsFreePos`,
  `isBlock_one_fin5`, `isFreePos_and_wrapAdj_fin5`.
* Table 1 (, `n = 2, 3, 4, 5`): `diam_pancakeGraph_two`,
  `diam_pancakeGraph_three`, `diam_pancakeGraph_four`, `diam_pancakeGraph_five`.
  (Background inequalities (2)--(5) and supercomputer-verified Table 1 values for `6 ≤ n ≤ 19`
  are external literature citations not formalized here.)

## Formalization Notes

None in the sections formalized by this module.
-/

@[expose] public section

namespace Papers.arxiv_2204_08184

open SimpleGraph Equiv.Perm

/-! ### 1. Equation (1), Flip Words, and Structural Graph Properties -/

section ActionAndFlipWords

/-- Predicate characterizing valid prefix-reversal generator lists in `S_n` (`2 ≤ k ≤ n` for every
entry `k`). -/
def IsFlipWord (n : ℕ) (L : List ℕ) : Prop :=
  ∀ k ∈ L, 2 ≤ k ∧ k ≤ n

/-- Definitional expansion of `IsFlipWord`. -/
theorem isFlipWord_def (n : ℕ) (L : List ℕ) :
    IsFlipWord n L = ∀ k ∈ L, 2 ≤ k ∧ k ≤ n := rfl

/-- Membership characterization of `IsFlipWord`. -/
@[simp, grind =]
theorem isFlipWord_iff {n : ℕ} {L : List ℕ} :
    IsFlipWord n L ↔ ∀ k ∈ L, 2 ≤ k ∧ k ≤ n := Iff.rfl

/-- Decidability of the flip-word predicate `IsFlipWord`. -/
instance instDecidableIsFlipWord (n : ℕ) (L : List ℕ) : Decidable (IsFlipWord n L) :=
  decidable_of_iff (∀ k ∈ L, 2 ≤ k ∧ k ≤ n) (isFlipWord_iff (n := n) (L := L)).symm

/-- The empty list `[]` is a valid flip word in `S_n`. -/
theorem isFlipWord_nil (n : ℕ) : IsFlipWord n [] := by
  simp

/-- Cons characterization of `IsFlipWord`. -/
theorem isFlipWord_cons {n k : ℕ} {L : List ℕ} :
    IsFlipWord n (k :: L) ↔ (2 ≤ k ∧ k ≤ n) ∧ IsFlipWord n L := by
  simp

/-- Right multiplication by `prefixRev n k` (`k ≤ n`) reverses the first `k` entries of the
one-line notation of `π` and fixes the remaining `n - k` entries. -/
theorem prefixRev_mul_action_eq {n k : ℕ} (hk : k ≤ n) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (π * prefixRev n k) i =
      if h : i.val < k then π ⟨k - 1 - i.val, by omega⟩ else π i := by
  rw [Equiv.Perm.mul_apply]
  split_ifs with h
  · have hmin : i.val < min k n := by omega
    rw [prefixRev_apply_lt hmin]
    simp [min_eq_left hk]
  · have hmin : min k n ≤ i.val := by omega
    rw [prefixRev_apply_ge hmin]

private lemma exists_flipWord_of_walk {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (p : (pancakeGraph n).Walk u v) :
    ∃ L : List ℕ, L.length = p.length ∧ IsFlipWord n L ∧ prefixRevProd n L = u⁻¹ * v := by
  induction p with
  | nil => exact ⟨[], rfl, isFlipWord_nil n, by simp⟩
  | @cons u w v hadj q ih =>
    obtain ⟨k, hk2, hkn, rfl⟩ := pancakeGraph_adj.mp hadj
    obtain ⟨L, hlen, hword, hprod⟩ := ih
    refine ⟨k :: L, by simp [hlen], isFlipWord_cons.mpr ⟨⟨hk2, hkn⟩, hword⟩, ?_⟩
    rw [prefixRevProd_cons, hprod, mul_inv_rev, prefixRev_inv,
      ← mul_assoc (prefixRev n k) (prefixRev n k * u⁻¹) v, ← mul_assoc (prefixRev n k),
      prefixRev_sq, one_mul]

/-- Walks of length `m` between `u` and `v` in `pancakeGraph n` correspond bijectively in length
to flip words `L` of length `m` multiplying to `u⁻¹ * v`. -/
theorem exists_walk_length_eq_pancakeGraph_iff_flipWord {n : ℕ} {u v : Equiv.Perm (Fin n)}
    {m : ℕ} :
    (∃ p : (pancakeGraph n).Walk u v, p.length = m) ↔
      ∃ L : List ℕ, L.length = m ∧ IsFlipWord n L ∧ prefixRevProd n L = u⁻¹ * v := by
  constructor
  · rintro ⟨p, rfl⟩
    exact exists_flipWord_of_walk p
  · rintro ⟨L, rfl, hword, hprod⟩
    have hend : u * prefixRevProd n L = v := by
      rw [hprod, mul_inv_cancel_left]
    refine ⟨(pancakeWalkOfFlips n u L (isFlipWord_iff.mp hword)).copy rfl hend, ?_⟩
    rw [Walk.length_copy, length_pancakeWalkOfFlips]

/-- Distance in `pancakeGraph n` equals the minimum length of a prefix-reversal generator word
for `u⁻¹ * v`. -/
theorem dist_pancakeGraph_eq_sInf_flipWord (n : ℕ) (u v : Equiv.Perm (Fin n)) :
    (pancakeGraph n).dist u v =
      sInf {m : ℕ | ∃ L : List ℕ, IsFlipWord n L ∧ L.length = m ∧ prefixRevProd n L = u⁻¹ * v} := by
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨p, hp⟩ := (connected_pancakeGraph n u v).exists_walk_length_eq_dist
      obtain ⟨L, hlen, hword, hprod⟩ :=
        exists_walk_length_eq_pancakeGraph_iff_flipWord.mp ⟨p, hp⟩
      exact ⟨(pancakeGraph n).dist u v, L, hword, hlen, hprod⟩
    · rintro m ⟨L, hword, rfl, hprod⟩
      obtain ⟨p, hp⟩ :=
        exists_walk_length_eq_pancakeGraph_iff_flipWord.mpr ⟨L, rfl, hword, hprod⟩
      rw [← hp]
      exact SimpleGraph.dist_le p
  · refine Nat.sInf_le ?_
    obtain ⟨p, hp⟩ := (connected_pancakeGraph n u v).exists_walk_length_eq_dist
    obtain ⟨L, hlen, hword, hprod⟩ :=
      exists_walk_length_eq_pancakeGraph_iff_flipWord.mp ⟨p, hp⟩
    exact ⟨L, hword, hlen, hprod⟩

/-- Left multiplication preserves graph distance in `pancakeGraph n`. -/
theorem dist_pancakeGraph_mul_left (n : ℕ) (a u v : Equiv.Perm (Fin n)) :
    (pancakeGraph n).dist (a * u) (a * v) = (pancakeGraph n).dist u v := by
  simpa using (pancakeGraphMulLeftIso n a).dist_eq u v

/-- Diameter of `pancakeGraph n` equals the maximum distance from the identity permutation `1`. -/
theorem diam_pancakeGraph_eq_sSup_dist_one (n : ℕ) :
    (pancakeGraph n).diam =
      sSup {m : ℕ | ∃ π : Equiv.Perm (Fin n), (pancakeGraph n).dist 1 π = m} := by
  let S : Set ℕ := {m : ℕ | ∃ π : Equiv.Perm (Fin n), (pancakeGraph n).dist 1 π = m}
  have hne : S.Nonempty := ⟨0, 1, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨(pancakeGraph n).diam, ?_⟩
    rintro m ⟨π, rfl⟩
    exact dist_le_diam (ediam_pancakeGraph_ne_top n)
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := (pancakeGraph n).exists_dist_eq_diam
    rw [← huv]
    refine le_csSup hbdd ⟨u⁻¹ * v, ?_⟩
    simpa [mul_inv_cancel_left] using (dist_pancakeGraph_mul_left n u 1 (u⁻¹ * v)).symm
  · exact csSup_le hne fun m ⟨π, hπ⟩ ↦ hπ ▸ dist_le_diam (ediam_pancakeGraph_ne_top n)

/-- Diameter of `pancakeGraph n` equals the maximum over `π ∈ S_n` of the shortest generating
flip-word length for `π`. -/
theorem diam_pancakeGraph_eq_sSup_flipWord (n : ℕ) :
    (pancakeGraph n).diam =
      sSup {m : ℕ | ∃ π : Equiv.Perm (Fin n),
        sInf {k : ℕ | ∃ L : List ℕ, IsFlipWord n L ∧ L.length = k ∧
          prefixRevProd n L = π} = m} := by
  rw [diam_pancakeGraph_eq_sSup_dist_one]
  congr 1
  ext m
  simp [dist_pancakeGraph_eq_sInf_flipWord]

/-- Structural properties of `pancakeGraph n`: loopless, `(n - 1)`-regular, connected, and
vertex-transitive via left multiplication in `S_n`. -/
theorem pancakeGraph_basic_properties (n : ℕ) :
    (∀ π : Equiv.Perm (Fin n), ¬(pancakeGraph n).Adj π π) ∧
      (1 : Equiv.Perm (Fin n)) ∉ prefixRevSet n ∧
      (pancakeGraph n).IsRegularOfDegree (n - 1) ∧
      (pancakeGraph n).Connected ∧
      (∀ u v : Equiv.Perm (Fin n), ∃ φ : pancakeGraph n ≃g pancakeGraph n, φ u = v) :=
  ⟨fun π ↦ (pancakeGraph n).loopless.irrefl π, one_notMem_prefixRevSet n,
    isRegularOfDegree_pancakeGraph n, connected_pancakeGraph n, pancakeGraph_vertexTransitive n⟩

/-- Hierarchical copy decomposition into `n + 1` vertex-disjoint copies of `pancakeGraph n`,
isomorphism `pancakeGraph 3 ≃g cycleGraph 6`, Hamiltonicity (`n ≥ 3`), and pancyclicity (`n ≥ 3`,
all cycle lengths `6 ≤ L ≤ n!`). -/
theorem pancakeGraph_hierarchical_and_cycle_properties :
    (∀ n : ℕ,
      (∀ c : Fin (n + 1), Nonempty ((pancakeCopy c).coe ≃g pancakeGraph n)) ∧
      (∀ c₁ c₂ : Fin (n + 1), c₁ ≠ c₂ →
        Disjoint (pancakeCopy c₁).verts (pancakeCopy c₂).verts) ∧
      (∀ π : Equiv.Perm (Fin (n + 1)), ∃ c : Fin (n + 1), π ∈ (pancakeCopy c).verts)) ∧
      Nonempty (pancakeGraph 3 ≃g cycleGraph 6) ∧
      (∀ n ≥ 3, (pancakeGraph n).IsHamiltonian) ∧
      (∀ n ≥ 3, ∀ L, 6 ≤ L → L ≤ Nat.factorial n →
        ∃ (v : Equiv.Perm (Fin n)) (c : (pancakeGraph n).Walk v v),
          c.IsCycle ∧ c.length = L) := by
  refine ⟨fun n ↦ ⟨fun c ↦ ⟨pancakeCopyCoeIso c⟩, fun _ _ h ↦ disjoint_pancakeCopy_verts h,
    exists_mem_verts_pancakeCopy⟩, pancakeGraph_three_iso_cycleGraph_six,
    fun n hn ↦ isHamiltonian_pancakeGraph hn, fun n hn L h6 hL ↦ ?_⟩
  obtain ⟨c, hc, hlen⟩ := exists_isCycle_pancakeGraph_at hn 1 h6 hL
  exact ⟨1, c, hc, hlen⟩

end ActionAndFlipWords

/-! ### 2. Gates--Papadimitriou Adjacency, Blocks, Free Entries, and Linear Breakpoints -/

section AdjacencyAndBreakpoints

/-- Gates--Papadimitriou adjacency `(j, j + 1)` in a permutation `π : Equiv.Perm (Fin n)`:
`j + 1 < n` and either `|(π j : ℤ) - π (j + 1)| = 1` or `{π j, π (j + 1)} = {0, n - 1}`. -/
def IsAdjPair (n : ℕ) (π : Equiv.Perm (Fin n)) (j : ℕ) : Prop :=
  ∃ hj : j + 1 < n,
    Int.natAbs ((π ⟨j, by omega⟩ : ℤ) - (π ⟨j + 1, hj⟩ : ℤ)) = 1 ∨
      ((π ⟨j, by omega⟩).val = 0 ∧ (π ⟨j + 1, hj⟩).val = n - 1) ∨
      ((π ⟨j, by omega⟩).val = n - 1 ∧ (π ⟨j + 1, hj⟩).val = 0)

/-- Definitional expansion of `IsAdjPair`. -/
theorem isAdjPair_def (n : ℕ) (π : Equiv.Perm (Fin n)) (j : ℕ) :
    IsAdjPair n π j =
      ∃ hj : j + 1 < n,
        Int.natAbs ((π ⟨j, by omega⟩ : ℤ) - (π ⟨j + 1, hj⟩ : ℤ)) = 1 ∨
          ((π ⟨j, by omega⟩).val = 0 ∧ (π ⟨j + 1, hj⟩).val = n - 1) ∨
          ((π ⟨j, by omega⟩).val = n - 1 ∧ (π ⟨j + 1, hj⟩).val = 0) := rfl

@[simp, grind =]
theorem isAdjPair_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {j : ℕ} :
    IsAdjPair n π j ↔
      ∃ hj : j + 1 < n,
        Int.natAbs ((π ⟨j, by omega⟩ : ℤ) - (π ⟨j + 1, hj⟩ : ℤ)) = 1 ∨
          ((π ⟨j, by omega⟩).val = 0 ∧ (π ⟨j + 1, hj⟩).val = n - 1) ∨
          ((π ⟨j, by omega⟩).val = n - 1 ∧ (π ⟨j + 1, hj⟩).val = 0) := Iff.rfl

/-- Decidability of Gates--Papadimitriou adjacency `IsAdjPair`. -/
instance instDecidableIsAdjPair (n : ℕ) (π : Equiv.Perm (Fin n)) (j : ℕ) :
    Decidable (IsAdjPair n π j) :=
  if h : j + 1 < n then
    decidable_of_iff
      (Int.natAbs ((π ⟨j, by omega⟩ : ℤ) - (π ⟨j + 1, h⟩ : ℤ)) = 1 ∨
        ((π ⟨j, by omega⟩).val = 0 ∧ (π ⟨j + 1, h⟩).val = n - 1) ∨
        ((π ⟨j, by omega⟩).val = n - 1 ∧ (π ⟨j + 1, h⟩).val = 0))
      ⟨fun h1 ↦ ⟨h, h1⟩, fun ⟨_, h1⟩ ↦ h1⟩
  else
    isFalse fun ⟨h1, _⟩ ↦ h h1

/-- A *block* of `π : Equiv.Perm (Fin n)` is a nontrivial consecutive interval `[a, b]`
(`a < b < n`) in which every adjacent pair `(j, j + 1)` is a Gates--Papadimitriou adjacency. -/
def IsBlock (n : ℕ) (π : Equiv.Perm (Fin n)) (a b : ℕ) : Prop :=
  a < b ∧ b < n ∧ ∀ j, a ≤ j → j < b → IsAdjPair n π j

/-- Definitional expansion of `IsBlock`. -/
theorem isBlock_def (n : ℕ) (π : Equiv.Perm (Fin n)) (a b : ℕ) :
    IsBlock n π a b = (a < b ∧ b < n ∧ ∀ j, a ≤ j → j < b → IsAdjPair n π j) := rfl

@[simp, grind =]
theorem isBlock_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {a b : ℕ} :
    IsBlock n π a b ↔ a < b ∧ b < n ∧ ∀ j, a ≤ j → j < b → IsAdjPair n π j := Iff.rfl

/-- An entry `π j` (`j < n`) is *free* in `π : Equiv.Perm (Fin n)` when neither `(j - 1, j)` (if
`0 < j`) nor `(j, j + 1)` (if `j + 1 < n`) is a Gates--Papadimitriou adjacency. -/
def IsFreePos (n : ℕ) (π : Equiv.Perm (Fin n)) (j : ℕ) : Prop :=
  j < n ∧ (0 < j → ¬IsAdjPair n π (j - 1)) ∧ (j + 1 < n → ¬IsAdjPair n π j)

/-- Definitional expansion of `IsFreePos`. -/
theorem isFreePos_def (n : ℕ) (π : Equiv.Perm (Fin n)) (j : ℕ) :
    IsFreePos n π j =
      (j < n ∧ (0 < j → ¬IsAdjPair n π (j - 1)) ∧ (j + 1 < n → ¬IsAdjPair n π j)) := rfl

@[simp, grind =]
theorem isFreePos_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {j : ℕ} :
    IsFreePos n π j ↔
      j < n ∧ (0 < j → ¬IsAdjPair n π (j - 1)) ∧ (j + 1 < n → ¬IsAdjPair n π j) := Iff.rfl

/-- In the identity permutation on `Fin 5`, `[0, 4]` is a block and no entry is free. -/
theorem isBlock_one_fin5 :
    IsBlock 5 (1 : Equiv.Perm (Fin 5)) 0 4 ∧ ∀ j, ¬IsFreePos 5 (1 : Equiv.Perm (Fin 5)) j := by
  refine ⟨⟨by omega, by omega, fun j hj0 hj4 ↦ ?_⟩, fun j ⟨hj5, hleft, hright⟩ ↦ ?_⟩
  · refine ⟨by omega, Or.inl ?_⟩
    simp only [Equiv.Perm.one_apply, Fin.val_mk]
    omega
  · by_cases hj4 : j + 1 < 5
    · refine hright hj4 ⟨hj4, Or.inl ?_⟩
      simp only [Equiv.Perm.one_apply, Fin.val_mk]
      omega
    · have hj4' : j = 4 := by omega
      subst hj4'
      refine hleft (by omega) ⟨by omega, Or.inl ?_⟩
      simp only [Equiv.Perm.one_apply, Fin.val_mk]
      omega

/-- Concrete `Fin 5` witnesses for free positions (`IsFreePos`) and circular wrap-around
adjacencies `{0, 4}` (`IsAdjPair`). -/
theorem isFreePos_and_wrapAdj_fin5 :
    (∃ (π : Equiv.Perm (Fin 5)) (j : ℕ), IsFreePos 5 π j) ∧
      (∃ (σ : Equiv.Perm (Fin 5)) (j : ℕ),
        IsAdjPair 5 σ j ∧
          ∃ hj : j + 1 < 5,
            ((σ ⟨j, by omega⟩).val = 0 ∧ (σ ⟨j + 1, hj⟩).val = 4) ∨
              ((σ ⟨j, by omega⟩).val = 4 ∧ (σ ⟨j + 1, hj⟩).val = 0)) := by
  let π : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 4
  refine ⟨⟨π, 3, isFreePos_iff.mpr ⟨by omega, fun _ ↦ by decide, fun _ ↦ by decide⟩⟩,
    ⟨π, 1, by decide, by omega, Or.inr ⟨by decide, by decide⟩⟩⟩

/-- Extended one-line value of `π : Equiv.Perm (Fin n)` appending the sentinel `n` at index `n`. -/
def valExt {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (π ⟨i, h⟩).val else i

/-- Definitional expansion of `valExt`. -/
theorem valExt_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) :
    valExt π i = if h : i < n then (π ⟨i, h⟩).val else i := rfl

@[simp, grind =]
theorem valExt_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    valExt π i = (π ⟨i, hi⟩).val := by
  simp [valExt_def, hi]

@[simp, grind =]
theorem valExt_ge {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : n ≤ i) :
    valExt π i = i := by
  simp [valExt_def, Nat.not_lt.mpr hi]

/-- Number of linear (non-circular) breakpoints of `π` in `(π(0), ..., π(n-1), n)`, counting
indices `i < n` with `|(valExt π i : ℤ) - valExt π (i + 1)| ≠ 1`. -/
def linearBreakpoints (n : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i ∈ Finset.range n,
    if Int.natAbs ((valExt π i : ℤ) - (valExt π (i + 1) : ℤ)) = 1 then 0 else 1

/-- Definitional expansion of `linearBreakpoints`. -/
theorem linearBreakpoints_def (n : ℕ) (π : Equiv.Perm (Fin n)) :
    linearBreakpoints n π =
      ∑ i ∈ Finset.range n,
        if Int.natAbs ((valExt π i : ℤ) - (valExt π (i + 1) : ℤ)) = 1 then 0 else 1 := rfl

/-- The identity permutation has `0` linear breakpoints. -/
@[simp]
theorem linearBreakpoints_one (n : ℕ) : linearBreakpoints n 1 = 0 := by
  rw [linearBreakpoints_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  split_ifs with h
  · rfl
  · exfalso
    apply h
    by_cases hi1 : i + 1 < n
    · rw [valExt_lt _ hi_lt, valExt_lt _ hi1]
      simp only [Equiv.Perm.one_apply, Fin.val_mk]
      omega
    · rw [valExt_lt _ hi_lt, valExt_ge _ (by omega)]
      simp only [Equiv.Perm.one_apply, Fin.val_mk]
      omega

/-- Applying a single prefix reversal `prefixRev n k` (`k ≤ n`) increases `linearBreakpoints` by at
most `1`. -/
theorem linearBreakpoints_mul_prefixRev_le {n k : ℕ} (hk : k ≤ n) (π : Equiv.Perm (Fin n)) :
    linearBreakpoints n (π * prefixRev n k) ≤ linearBreakpoints n π + 1 := by
  by_cases hk2 : k < 2
  · have hpr : prefixRev n k = 1 := by
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl <;> simp
    rw [hpr, mul_one]
    exact Nat.le_succ _
  · have hk1 : 1 ≤ k := by omega
    let bp : Equiv.Perm (Fin n) → ℕ → ℕ := fun σ i ↦
      if Int.natAbs ((valExt σ i : ℤ) - (valExt σ (i + 1) : ℤ)) = 1 then 0 else 1
    have hsplit (σ : Equiv.Perm (Fin n)) :
        linearBreakpoints n σ =
          (∑ i ∈ Finset.range (k - 1), bp σ i) + bp σ (k - 1) +
            ∑ i ∈ Finset.Ico k n, bp σ i := by
      have h1 : Finset.range k = Finset.range (k - 1) ∪ {k - 1} := by
        have h : k = (k - 1) + 1 := by omega
        conv_lhs => rw [h, Finset.range_add_one]
        rw [Finset.insert_eq, Finset.union_comm]
      have h2 : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [linearBreakpoints_def, h2, Finset.sum_union, h1, Finset.sum_union]
      · simp [bp, add_assoc]
      · simp
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_Ico] at hx2
        omega
    have hleft :
        (∑ i ∈ Finset.range (k - 1), bp (π * prefixRev n k) i) =
          ∑ i ∈ Finset.range (k - 1), bp π i := by
      refine Finset.sum_bij (fun i _ ↦ k - 2 - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨k - 2 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        have hi_lt : i < n := by omega
        have hi1_lt : i + 1 < n := by omega
        have hj_lt : k - 2 - i < n := by omega
        have hj1_lt : k - 2 - i + 1 < n := by omega
        dsimp only [bp]
        rw [valExt_lt _ hi_lt, valExt_lt _ hi1_lt, valExt_lt _ hj_lt, valExt_lt _ hj1_lt]
        rw [prefixRev_mul_action_eq hk π ⟨i, hi_lt⟩, prefixRev_mul_action_eq hk π ⟨i + 1, hi1_lt⟩]
        simp only [show i < k by omega, show i + 1 < k by omega, ↓reduceDIte]
        have hidx1 : (⟨k - 1 - i, by omega⟩ : Fin n) = ⟨k - 2 - i + 1, hj1_lt⟩ := by
          ext; simp; omega
        have hidx2 : (⟨k - 1 - (i + 1), by omega⟩ : Fin n) = ⟨k - 2 - i, hj_lt⟩ := by
          ext; simp; omega
        rw [hidx1, hidx2, ← Int.natAbs_neg, neg_sub]
    have hright :
        (∑ i ∈ Finset.Ico k n, bp (π * prefixRev n k) i) =
          ∑ i ∈ Finset.Ico k n, bp π i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      dsimp only [bp]
      have heq1 : valExt (π * prefixRev n k) i = valExt π i := by
        rw [valExt_lt _ hi.2, valExt_lt _ hi.2, prefixRev_mul_action_eq hk]
        simp [show ¬ i < k by omega]
      have heq2 : valExt (π * prefixRev n k) (i + 1) = valExt π (i + 1) := by
        by_cases hi1 : i + 1 < n
        · rw [valExt_lt _ hi1, valExt_lt _ hi1, prefixRev_mul_action_eq hk]
          simp [show ¬ i + 1 < k by omega]
        · rw [valExt_ge _ (by omega), valExt_ge _ (by omega)]
      rw [heq1, heq2]
    have hmid : bp (π * prefixRev n k) (k - 1) ≤ 1 := by
      dsimp only [bp]
      split_ifs <;> omega
    rw [hsplit (π * prefixRev n k), hsplit π, hleft, hright]
    omega

/-- `linearBreakpoints n π` lower-bounds the graph distance from `1` to `π` in `pancakeGraph n`. -/
theorem linearBreakpoints_le_dist_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    linearBreakpoints n π ≤ (pancakeGraph n).dist 1 π := by
  obtain ⟨p, hp⟩ := (connected_pancakeGraph n 1 π).exists_walk_length_eq_dist
  rw [← hp]
  clear hp
  suffices hgen : ∀ u v : Equiv.Perm (Fin n), ∀ q : (pancakeGraph n).Walk u v,
      linearBreakpoints n v ≤ linearBreakpoints n u + q.length by
    simpa using hgen 1 π p
  intro u v q
  induction q with
  | nil => simp
  | @cons u w v hadj r ih =>
    obtain ⟨k, _, hk, rfl⟩ := pancakeGraph_adj.mp hadj
    have hstep := linearBreakpoints_mul_prefixRev_le hk u
    simp only [Walk.length_cons]
    omega

/-- `linearBreakpoints n π` lower-bounds `(pancakeGraph n).diam`. -/
theorem linearBreakpoints_le_diam (n : ℕ) (π : Equiv.Perm (Fin n)) :
    linearBreakpoints n π ≤ (pancakeGraph n).diam :=
  (linearBreakpoints_le_dist_one n π).trans (dist_le_diam (ediam_pancakeGraph_ne_top n))

end AdjacencyAndBreakpoints

/-! ### 3. Exact Small-Order Diameters for Table 1 (`n = 2, 3, 4, 5`) -/

section SmallOrderDiameters

private lemma dist_pancakeGraph_one_le_of_word {n : ℕ} {π : Equiv.Perm (Fin n)}
    (L : List ℕ) (hword : IsFlipWord n L) (hprod : prefixRevProd n L = π) :
    (pancakeGraph n).dist 1 π ≤ L.length := by
  obtain ⟨p, hp⟩ :=
    (exists_walk_length_eq_pancakeGraph_iff_flipWord (u := 1) (v := π)).mpr
      ⟨L, rfl, hword, by rw [inv_one, one_mul]; exact hprod⟩
  rw [← hp]
  exact SimpleGraph.dist_le p

private lemma dist_pancakeGraph_one_le_add_of_mul_prefixRev {n k : ℕ} {π : Equiv.Perm (Fin n)}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (d : ℕ)
    (hd : (pancakeGraph n).dist 1 (π * prefixRev n k) ≤ d) :
    (pancakeGraph n).dist 1 π ≤ d + 1 := by
  have hadj : (pancakeGraph n).Adj π (π * prefixRev n k) :=
    pancakeGraph_adj.mpr ⟨k, hk2, hkn, rfl⟩
  have htri := (connected_pancakeGraph n).dist_triangle (u := 1) (v := π * prefixRev n k) (w := π)
  have hsymm : (pancakeGraph n).dist (π * prefixRev n k) π = 1 :=
    dist_eq_one_iff_adj.mpr hadj.symm
  omega

private lemma dist_pancakeGraph_one_le_embedLast {n : ℕ} {σ : Equiv.Perm (Fin n)} {d : ℕ}
    (hd : (pancakeGraph n).dist 1 σ ≤ d) :
    (pancakeGraph (n + 1)).dist 1 (embedLast σ) ≤ d := by
  obtain ⟨p, hp⟩ := (connected_pancakeGraph n 1 σ).exists_walk_length_eq_dist
  have h0 : (pancakeEmbed (Fin.last n)).toHom 1 = 1 := by
    ext i
    induction i using Fin.lastCases <;> simp
  have h1 : (pancakeEmbed (Fin.last n)).toHom σ = embedLast σ := by
    rw [RelEmbedding.coe_toRelHom, pancakeEmbed_apply, Equiv.swap_self]
    rfl
  let q := (p.map (pancakeEmbed (Fin.last n)).toHom).copy h0 h1
  have hq : (pancakeGraph (n + 1)).dist 1 (embedLast σ) ≤ q.length := SimpleGraph.dist_le q
  have hlen : q.length = (pancakeGraph n).dist 1 σ :=
    (Walk.length_copy _ h0 h1).trans ((Walk.length_map _ _).trans hp)
  omega

private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma perm_fin_three_cases (τ : Equiv.Perm (Fin 3)) :
    τ = 1 ∨ τ = prefixRevProd 3 [2] ∨ τ = prefixRevProd 3 [3] ∨
      τ = prefixRevProd 3 [2, 3] ∨ τ = prefixRevProd 3 [3, 2] ∨
      τ = prefixRevProd 3 [2, 3, 2] := by
  have h01 : τ 0 ≠ τ 1 := fun h ↦ absurd (τ.injective h) (by decide)
  have h02 : τ 0 ≠ τ 2 := fun h ↦ absurd (τ.injective h) (by decide)
  have h12 : τ 1 ≠ τ 2 := fun h ↦ absurd (τ.injective h) (by decide)
  rcases fin_three_cases (τ 0) with h0 | h0 | h0 <;>
    rcases fin_three_cases (τ 1) with h1 | h1 | h1 <;>
    rcases fin_three_cases (τ 2) with h2 | h2 | h2
  all_goals
    first
    | exact absurd (h0.trans h1.symm) h01
    | exact absurd (h0.trans h2.symm) h02
    | exact absurd (h1.trans h2.symm) h12
    | (left; ext i; rcases fin_three_cases i with rfl | rfl | rfl;
        (rw [h0]; decide); (rw [h1]; decide); (rw [h2]; decide))
    | (right; left; ext i; rcases fin_three_cases i with rfl | rfl | rfl;
        (rw [h0]; decide); (rw [h1]; decide); (rw [h2]; decide))
    | (right; right; left; ext i; rcases fin_three_cases i with rfl | rfl | rfl;
        (rw [h0]; decide); (rw [h1]; decide); (rw [h2]; decide))
    | (right; right; right; left; ext i; rcases fin_three_cases i with rfl | rfl | rfl;
        (rw [h0]; decide); (rw [h1]; decide); (rw [h2]; decide))
    | (right; right; right; right; left; ext i; rcases fin_three_cases i with rfl | rfl | rfl;
        (rw [h0]; decide); (rw [h1]; decide); (rw [h2]; decide))
    | (right; right; right; right; right; ext i; rcases fin_three_cases i with rfl | rfl | rfl;
        (rw [h0]; decide); (rw [h1]; decide); (rw [h2]; decide))

private lemma pancakeGraph_three_le_two_or_eq (σ : Equiv.Perm (Fin 3)) :
    (pancakeGraph 3).dist 1 σ ≤ 2 ∨ σ = prefixRevProd 3 [2, 3, 2] := by
  rcases perm_fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · left; simp
  · left; exact (dist_pancakeGraph_one_le_of_word [2] (by decide) rfl).trans (by decide)
  · left; exact (dist_pancakeGraph_one_le_of_word [3] (by decide) rfl).trans (by decide)
  · left; exact (dist_pancakeGraph_one_le_of_word [2, 3] (by decide) rfl).trans (by decide)
  · left; exact (dist_pancakeGraph_one_le_of_word [3, 2] (by decide) rfl).trans (by decide)
  · exact Or.inr rfl

private lemma exists_embedLast_of_apply_last {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hlast : π (Fin.last n) = Fin.last n) :
    ∃ σ : Equiv.Perm (Fin n), embedLast σ = π := by
  obtain ⟨σ, hσ⟩ := exists_pancakeEmbed_eq π
  rw [hlast, pancakeEmbed_apply, Equiv.swap_self] at hσ
  change 1 * embedLast σ = π at hσ
  rw [one_mul] at hσ
  exact ⟨σ, hσ⟩

/-- The diameter of `pancakeGraph 2` equals `1`. -/
theorem diam_pancakeGraph_two : (pancakeGraph 2).diam = 1 :=
  SimpleGraph.diam_pancakeGraph_two

/-- The diameter of `pancakeGraph 3` equals `3`. -/
theorem diam_pancakeGraph_three : (pancakeGraph 3).diam = 3 :=
  SimpleGraph.diam_pancakeGraph_three

/-- The diameter of `pancakeGraph 4` equals `4`. -/
theorem diam_pancakeGraph_four : (pancakeGraph 4).diam = 4 := by
  have hge : 4 ≤ (pancakeGraph 4).diam := by
    have hbp : linearBreakpoints 4 (prefixRevProd 4 [2, 4, 3, 2]) = 4 := by decide
    exact hbp ▸ linearBreakpoints_le_diam 4 (prefixRevProd 4 [2, 4, 3, 2])
  have hle : (pancakeGraph 4).diam ≤ 4 := by
    rw [diam_pancakeGraph_eq_sSup_dist_one]
    refine csSup_le ⟨0, 1, by simp⟩ ?_
    rintro m ⟨π, rfl⟩
    have hj : ∃ j : Fin 4, π j = 3 := ⟨π.symm 3, π.apply_symm_apply 3⟩
    obtain ⟨j, hj⟩ := hj
    fin_cases j
    · have hlast : (π * prefixRev 4 4) (Fin.last 3) = Fin.last 3 := by
        rw [Equiv.Perm.mul_apply, show prefixRev 4 4 (Fin.last 3) = (0 : Fin 4) by decide]
        exact hj
      obtain ⟨σ, hσ⟩ := exists_embedLast_of_apply_last hlast
      have h3 : (pancakeGraph 4).dist 1 (π * prefixRev 4 4) ≤ 3 := by
        rw [← hσ]
        refine dist_pancakeGraph_one_le_embedLast ?_
        simpa [diam_pancakeGraph_three] using
          dist_le_diam (ediam_pancakeGraph_ne_top 3) (u := 1) (v := σ)
      exact dist_pancakeGraph_one_le_add_of_mul_prefixRev (by omega) (by omega) 3 h3
    · have hlast : (π * prefixRev 4 2 * prefixRev 4 4) (Fin.last 3) = Fin.last 3 := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          show prefixRev 4 2 (prefixRev 4 4 (Fin.last 3)) = (1 : Fin 4) by decide]
        exact hj
      obtain ⟨σ, hσ⟩ := exists_embedLast_of_apply_last hlast
      rcases pancakeGraph_three_le_two_or_eq σ with hle2 | rfl
      · have h2 : (pancakeGraph 4).dist 1 (π * prefixRev 4 2 * prefixRev 4 4) ≤ 2 :=
          hσ ▸ dist_pancakeGraph_one_le_embedLast hle2
        exact dist_pancakeGraph_one_le_add_of_mul_prefixRev (by omega) (by omega) 3
          (dist_pancakeGraph_one_le_add_of_mul_prefixRev (by omega) (by omega) 2 h2)
      · have hπ : π = prefixRevProd 4 [4, 2, 3] := by
          have h1 : π = embedLast (prefixRevProd 3 [2, 3, 2]) * prefixRev 4 4 * prefixRev 4 2 := by
            calc
              π = π * prefixRev 4 2 * prefixRev 4 4 * prefixRev 4 4 * prefixRev 4 2 := by
                simp [mul_assoc, prefixRev_sq]
              _ = _ := by rw [hσ]
          rw [h1]
          ext i
          fin_cases i <;> decide
        exact (dist_pancakeGraph_one_le_of_word [4, 2, 3] (by decide) hπ.symm).trans (by decide)
    · have hlast : (π * prefixRev 4 3 * prefixRev 4 4) (Fin.last 3) = Fin.last 3 := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          show prefixRev 4 3 (prefixRev 4 4 (Fin.last 3)) = (2 : Fin 4) by decide]
        exact hj
      obtain ⟨σ, hσ⟩ := exists_embedLast_of_apply_last hlast
      rcases pancakeGraph_three_le_two_or_eq σ with hle2 | rfl
      · have h2 : (pancakeGraph 4).dist 1 (π * prefixRev 4 3 * prefixRev 4 4) ≤ 2 :=
          hσ ▸ dist_pancakeGraph_one_le_embedLast hle2
        exact dist_pancakeGraph_one_le_add_of_mul_prefixRev (by omega) (by omega) 3
          (dist_pancakeGraph_one_le_add_of_mul_prefixRev (by omega) (by omega) 2 h2)
      · have hπ : π = prefixRevProd 4 [4, 3, 2] := by
          have h1 : π = embedLast (prefixRevProd 3 [2, 3, 2]) * prefixRev 4 4 * prefixRev 4 3 := by
            calc
              π = π * prefixRev 4 3 * prefixRev 4 4 * prefixRev 4 4 * prefixRev 4 3 := by
                simp [mul_assoc, prefixRev_sq]
              _ = _ := by rw [hσ]
          rw [h1]
          ext i
          fin_cases i <;> decide
        exact (dist_pancakeGraph_one_le_of_word [4, 3, 2] (by decide) hπ.symm).trans (by decide)
    · obtain ⟨σ, hσ⟩ := exists_embedLast_of_apply_last hj
      rw [← hσ]
      have hd3 : (pancakeGraph 3).dist 1 σ ≤ 3 := by
        simpa [diam_pancakeGraph_three] using
          dist_le_diam (ediam_pancakeGraph_ne_top 3) (u := 1) (v := σ)
      exact (dist_pancakeGraph_one_le_embedLast hd3).trans (by omega)
  omega

private def tup3Perm (idx : Fin 6) : Equiv.Perm (Fin 3) :=
  match idx with
  | 0 => 1
  | 1 => prefixRevProd 3 [2]
  | 2 => prefixRevProd 3 [3]
  | 3 => prefixRevProd 3 [2, 3]
  | 4 => prefixRevProd 3 [3, 2]
  | 5 => prefixRevProd 3 [2, 3, 2]

private lemma exists_tup3Perm (τ : Equiv.Perm (Fin 3)) : ∃ idx : Fin 6, tup3Perm idx = τ := by
  rcases perm_fin_three_cases τ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

private def shortWord4 (c : Fin 4) (idx : Fin 6) : List ℕ :=
  match c.val, idx.val with
  | 0, 0 => []
  | 0, 1 => [4, 2, 3]
  | 0, 2 => [4, 3, 2]
  | 0, 3 => [4, 2]
  | 0, 4 => [4, 3]
  | 0, 5 => [4]
  | 1, 0 => [4, 3, 4]
  | 1, 1 => [3, 2, 4]
  | 1, 2 => [2, 4, 2]
  | 1, 3 => []
  | 1, 4 => [2, 4]
  | 1, 5 => [2, 4, 3]
  | 2, 0 => [4, 2, 4]
  | 2, 1 => [3, 4, 3]
  | 2, 2 => [2, 3, 4]
  | 2, 3 => [3, 4]
  | 2, 4 => []
  | 2, 5 => [3, 4, 2]
  | 3, 0 => []
  | 3, 1 => [2]
  | 3, 2 => [3]
  | 3, 3 => [2, 3]
  | 3, 4 => [3, 2]
  | 3, 5 => [2, 3, 2]
  | _, _ => []

private lemma pancakeGraph_four_le_three_or_exc (σ : Equiv.Perm (Fin 4)) :
    (pancakeGraph 4).dist 1 σ ≤ 3 ∨
      σ = prefixRevProd 4 [2, 3, 2, 4] ∨
      σ = prefixRevProd 4 [2, 3, 4, 2] ∨
      σ = prefixRevProd 4 [2, 4, 3, 2] := by
  obtain ⟨τ, hτ⟩ := exists_pancakeEmbed_eq σ
  obtain ⟨idx, rfl⟩ := exists_tup3Perm τ
  have hcheck :
      ∀ (c₀ : Fin 4) (i₀ : Fin 6),
        (shortWord4 c₀ i₀).length ≤ 3 ∧ IsFlipWord 4 (shortWord4 c₀ i₀) ∧
          (prefixRevProd 4 (shortWord4 c₀ i₀) = pancakeEmbed c₀ (tup3Perm i₀) ∨
            pancakeEmbed c₀ (tup3Perm i₀) = prefixRevProd 4 [2, 3, 2, 4] ∨
            pancakeEmbed c₀ (tup3Perm i₀) = prefixRevProd 4 [2, 3, 4, 2] ∨
            pancakeEmbed c₀ (tup3Perm i₀) = prefixRevProd 4 [2, 4, 3, 2]) := by
    intro c₀ i₀
    fin_cases c₀ <;> fin_cases i₀ <;>
      refine ⟨by decide, by decide, ?_⟩ <;>
      (first
      | (left; ext x; fin_cases x <;> decide)
      | (right; left; ext x; fin_cases x <;> decide)
      | (right; right; left; ext x; fin_cases x <;> decide)
      | (right; right; right; ext x; fin_cases x <;> decide))
  rcases hcheck (σ (Fin.last 3)) idx with ⟨hlen, hword, hmatch | h1 | h2 | h3⟩
  · left
    rw [← hτ]
    exact (dist_pancakeGraph_one_le_of_word (shortWord4 (σ (Fin.last 3)) idx) hword hmatch).trans
      hlen
  · exact Or.inr (Or.inl (hτ.symm.trans h1))
  · exact Or.inr (Or.inr (Or.inl (hτ.symm.trans h2)))
  · exact Or.inr (Or.inr (Or.inr (hτ.symm.trans h3)))

/-- The diameter of `pancakeGraph 5` equals `5`. -/
theorem diam_pancakeGraph_five : (pancakeGraph 5).diam = 5 := by
  have hge : 5 ≤ (pancakeGraph 5).diam := by
    have hbp : linearBreakpoints 5 (prefixRevProd 5 [2, 3, 5, 3, 2]) = 5 := by decide
    exact hbp ▸ linearBreakpoints_le_diam 5 (prefixRevProd 5 [2, 3, 5, 3, 2])
  have hle : (pancakeGraph 5).diam ≤ 5 := by
    rw [diam_pancakeGraph_eq_sSup_dist_one]
    refine csSup_le ⟨0, 1, by simp⟩ ?_
    rintro m ⟨π, rfl⟩
    have hj : ∃ j : Fin 5, π j = 4 := ⟨π.symm 4, π.apply_symm_apply 4⟩
    obtain ⟨j, hj⟩ := hj
    have hstep (k : ℕ) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
        (hjpos : prefixRev 5 k (prefixRev 5 5 (Fin.last 4)) = j) (w1 w2 w3 : List ℕ)
        (hw1 : w1.length ≤ 5 ∧ IsFlipWord 5 w1 ∧
          prefixRevProd 5 w1 =
            embedLast (prefixRevProd 4 [2, 3, 2, 4]) * prefixRev 5 5 * prefixRev 5 k)
        (hw2 : w2.length ≤ 5 ∧ IsFlipWord 5 w2 ∧
          prefixRevProd 5 w2 =
            embedLast (prefixRevProd 4 [2, 3, 4, 2]) * prefixRev 5 5 * prefixRev 5 k)
        (hw3 : w3.length ≤ 5 ∧ IsFlipWord 5 w3 ∧
          prefixRevProd 5 w3 =
            embedLast (prefixRevProd 4 [2, 4, 3, 2]) * prefixRev 5 5 * prefixRev 5 k) :
        (pancakeGraph 5).dist 1 π ≤ 5 := by
      have hlast : (π * prefixRev 5 k * prefixRev 5 5) (Fin.last 4) = Fin.last 4 := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hjpos]
        exact hj
      obtain ⟨σ, hσ⟩ := exists_embedLast_of_apply_last hlast
      have hπeq : π = embedLast σ * prefixRev 5 5 * prefixRev 5 k := by
        calc
          π = π * prefixRev 5 k * prefixRev 5 5 * prefixRev 5 5 * prefixRev 5 k := by
            simp [mul_assoc, prefixRev_sq]
          _ = embedLast σ * prefixRev 5 5 * prefixRev 5 k := by rw [hσ]
      rcases pancakeGraph_four_le_three_or_exc σ with hle3 | rfl | rfl | rfl
      · have h3 : (pancakeGraph 5).dist 1 (π * prefixRev 5 k * prefixRev 5 5) ≤ 3 :=
          hσ ▸ dist_pancakeGraph_one_le_embedLast hle3
        exact dist_pancakeGraph_one_le_add_of_mul_prefixRev hk2 (by omega) 4
          (dist_pancakeGraph_one_le_add_of_mul_prefixRev (by omega) (by omega) 3 h3)
      · exact (dist_pancakeGraph_one_le_of_word w1 hw1.2.1 (hw1.2.2.trans hπeq.symm)).trans hw1.1
      · exact (dist_pancakeGraph_one_le_of_word w2 hw2.2.1 (hw2.2.2.trans hπeq.symm)).trans hw2.1
      · exact (dist_pancakeGraph_one_le_of_word w3 hw3.2.1 (hw3.2.2.trans hπeq.symm)).trans hw3.1
    fin_cases j
    · have hlast : (π * prefixRev 5 5) (Fin.last 4) = Fin.last 4 := by
        rw [Equiv.Perm.mul_apply, show prefixRev 5 5 (Fin.last 4) = (0 : Fin 5) by decide]
        exact hj
      obtain ⟨σ, hσ⟩ := exists_embedLast_of_apply_last hlast
      have h4 : (pancakeGraph 5).dist 1 (π * prefixRev 5 5) ≤ 4 := by
        rw [← hσ]
        refine dist_pancakeGraph_one_le_embedLast ?_
        simpa [diam_pancakeGraph_four] using
          dist_le_diam (ediam_pancakeGraph_ne_top 4) (u := 1) (v := σ)
      exact dist_pancakeGraph_one_le_add_of_mul_prefixRev (by omega) (by omega) 4 h4
    · exact hstep 2 (by omega) (by omega) (by decide)
        [3, 4, 5, 3, 4] [4, 3, 5, 3, 4] [3, 5, 3, 4]
        ⟨by decide, by decide, by ext i; fin_cases i <;> decide⟩
        ⟨by decide, by decide, by ext i; fin_cases i <;> decide⟩
        ⟨by decide, by decide, by ext i; fin_cases i <;> decide⟩
    · exact hstep 3 (by omega) (by omega) (by decide)
        [2, 4, 5, 2, 4] [2, 5, 2, 4] [2, 3, 5, 3, 2]
        ⟨by decide, by decide, by ext i; fin_cases i <;> decide⟩
        ⟨by decide, by decide, by ext i; fin_cases i <;> decide⟩
        ⟨by decide, by decide, by ext i; fin_cases i <;> decide⟩
    · exact hstep 4 (by omega) (by omega) (by decide)
        [4, 5, 4, 2] [2, 5, 4, 2, 3] [3, 5, 4, 3, 2]
        ⟨by decide, by decide, by ext i; fin_cases i <;> decide⟩
        ⟨by decide, by decide, by ext i; fin_cases i <;> decide⟩
        ⟨by decide, by decide, by ext i; fin_cases i <;> decide⟩
    · obtain ⟨σ, hσ⟩ := exists_embedLast_of_apply_last hj
      rw [← hσ]
      have hd4 : (pancakeGraph 4).dist 1 σ ≤ 4 := by
        simpa [diam_pancakeGraph_four] using
          dist_le_diam (ediam_pancakeGraph_ne_top 4) (u := 1) (v := σ)
      exact (dist_pancakeGraph_one_le_embedLast hd4).trans (by omega)
  omega

end SmallOrderDiameters

end Papers.arxiv_2204_08184
