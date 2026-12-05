module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Zantema, "Complexity of Simon's
   problem in classical sense", arXiv:2211.01776, https://arxiv.org/abs/2211.01776. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2211_01776.GF2LinearAlgebra
public import Papers.arxiv_2211_01776.OBDD
public import Papers.arxiv_2211_01776.OBDDReduce
public import Papers.arxiv_2211_01776.SymmetrySpace
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Bottom-Up Symmetry Basis Algorithm for Ordered BDDs (Theorem 3)

Formalizes the main algorithmic theorem (Theorem 3, `simonarx.tex:324-360`) and worked example
(`simonarx.tex:364-404`) of Hans Zantema, *"Complexity of Simon's problem in classical sense"*
(`arXiv:2211.01776`).

To handle both arbitrary (possibly unreduced) ordered BDDs and skipped-variable edges uniformly,
the algorithm first runs Bryant's bottom-up reduction `OBDD.reduce` and then executes the
bottom-up dynamic program in fixed ambient dimension `n` (recording bases of `V(u) ⊆ 𝔽₂^n` and
shift witnesses `s_{u,v} ∈ V(u, v) ⊆ 𝔽₂^n`). Polynomial-time multi-tape Turing machine
certificates live in `Papers.arxiv_2211_01776.OBDDPolyTime`.

## Main definitions

* `Papers.arxiv_2211_01776.gf2SetBit`: set coordinate `i` of a fixed-width bit vector to `b`.
* `Papers.arxiv_2211_01776.rawSymmetryDP`, `Papers.arxiv_2211_01776.rawSymmetryBasis`:
  bottom-up dynamic program computing bases of `V(u)` and shift witnesses `s_{u,v}`.
* `Papers.arxiv_2211_01776.OBDD.symmetryBasis`: symmetry basis of any `B : OBDD n m`.
* `Papers.arxiv_2211_01776.zantemaExampleOBDD`,
  `Papers.arxiv_2211_01776.skippedVarExampleOBDD`: worked ROBDD examples from Section 4.

## Main results

* `Papers.arxiv_2211_01776.OBDD.symmetryBasis_isListBasis`: **Theorem 3** — for every
  ordered BDD `B : OBDD n m`, `B.symmetryBasis` is a linearly independent basis of
  `symmetrySubspace B.eval`.
* `Papers.arxiv_2211_01776.OBDD.symmetryBasis_nonempty_iff`: `B.eval` has a nonzero symmetry
  vector if and only if `B.symmetryBasis ≠ []`.
* `Papers.arxiv_2211_01776.symmetryBasis_of_linearOrder`: arbitrary `LinearOrder` variable
  ordering corollary.
* `Papers.arxiv_2211_01776.zantemaExampleOBDD_symmetryBasis`,
  `Papers.arxiv_2211_01776.skippedVarExampleOBDD_basis`: verified worked examples.
-/

public section

namespace Papers.arxiv_2211_01776

open Cslib Cslib.BitString

/-! ### Bit-update helper and basis extension lemma -/

/-- Normalize `v` to length `n` and set bit `i` to `b`. -/
@[expose] def gf2SetBit (n : ℕ) (v : List Bool) (i : ℕ) (b : Bool) : List Bool :=
  (gf2Norm n v).set i b

theorem gf2SetBit_eq_set (n : ℕ) (v : List Bool) (i : ℕ) (b : Bool) :
    gf2SetBit n v i b = (gf2Norm n v).set i b := rfl

theorem length_gf2SetBit (n : ℕ) (v : List Bool) (i : ℕ) (b : Bool) :
    (gf2SetBit n v i b).length = n := by
  simp [gf2SetBit, length_gf2Norm]

theorem listToZMod2_gf2SetBit {n : ℕ} (v : List Bool) (i : Fin n) (b : Bool) :
    listToZMod2 n (gf2SetBit n v i.val b) =
      Function.update (listToZMod2 n v) i (boolToZMod2 b) := by
  ext k
  rw [listToZMod2_apply, gf2SetBit]
  have hlen : (gf2Norm n v).length = n := length_gf2Norm n v
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self, List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_set_self]
  · rw [Function.update_of_ne hk, List.getD_eq_getElem _ _ (by simp [hlen]),
      List.getElem_set_ne (fun heq => hk (Fin.ext heq.symm)),
      ← List.getD_eq_getElem _ _ (by omega), ← listToZMod2_apply, listToZMod2_gf2Norm]

theorem zmod2ToBitString_listToZMod2_gf2SetBit {n : ℕ} (v : List Bool) (i : Fin n) (b : Bool) :
    zmod2ToBitString (listToZMod2 n (gf2SetBit n v i.val b)) =
      Function.update (zmod2ToBitString (listToZMod2 n v)) i b := by
  rw [listToZMod2_gf2SetBit]
  ext k
  by_cases hk : k = i
  · subst hk; simp [zmod2ToBitString_apply]
  · simp [zmod2ToBitString_apply, Function.update, hk]

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Any `IsListBasis` in `Fin n → ZMod 2` has length at most `n`. -/
theorem IsListBasis.length_le {n : ℕ} {rows : List (List Bool)}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsListBasis n rows V) :
    rows.length ≤ n := by
  have hle := h.2.1.fintype_card_le_finrank
  simpa only [Fintype.card_fin, Module.finrank_fin_fun] using hle

/-- Adjoining a vector `s1 ∈ V` with `s1 i = 1` to a basis `b0` of `V ⊓ {s | s i = 0}` yields a
basis of `V`. -/
theorem isListBasis_cons_of_coord {n : ℕ} {b0 : List (List Bool)} {s1 : List Bool}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n}
    (hb0 : IsListBasis n b0 (V ⊓ coordZeroSubspace i))
    (hs1_len : s1.length = n)
    (hs1_mem : listToZMod2 n s1 ∈ V)
    (hs1_coord : listToZMod2 n s1 i = 1) :
    IsListBasis n (s1 :: b0) V := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hs1_len
    · exact hb0.1 v hv'
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcoord := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    change ∑ x : Fin (b0.length + 1), g x * listToZMod2 n (s1 :: b0)[x] i = 0 at hcoord
    rw [Fin.sum_univ_succ] at hcoord
    have hrest : ∑ j : Fin b0.length, g j.succ * listToZMod2 n (s1 :: b0)[j.succ] i = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hmem : listToZMod2 n b0[j] ∈ V ⊓ coordZeroSubspace i := by
        rw [← hb0.2.2]
        exact listToZMod2_mem_listSpan_of_mem (List.getElem_mem j.isLt)
      have hzero : listToZMod2 n b0[j] i = 0 := hmem.2
      change g j.succ * listToZMod2 n b0[j] i = 0
      rw [hzero, mul_zero]
    rw [hrest, add_zero] at hcoord
    change g 0 * listToZMod2 n s1 i = 0 at hcoord
    rw [hs1_coord, mul_one] at hcoord
    have hrest_vec : ∑ j : Fin b0.length, g j.succ • listToZMod2 n b0[j] = 0 := by
      change ∑ x : Fin (b0.length + 1), g x • listToZMod2 n (s1 :: b0)[x] = 0 at hg
      rw [Fin.sum_univ_succ, hcoord, zero_smul, zero_add] at hg
      exact hg
    have hlin := Fintype.linearIndependent_iff.mp hb0.2.1 (fun j => g j.succ) hrest_vec
    intro k
    refine Fin.cases hcoord hlin k
  · apply le_antisymm
    · rw [listSpan_le_iff]
      intro k
      refine Fin.cases hs1_mem (fun j => ?_) k
      have hmem : listToZMod2 n b0[j] ∈ V ⊓ coordZeroSubspace i := by
        rw [← hb0.2.2]
        exact listToZMod2_mem_listSpan_of_mem (List.getElem_mem j.isLt)
      exact hmem.1
    · intro x hx
      have hle_b0 : listSpan n b0 ≤ listSpan n (s1 :: b0) := by
        rw [listSpan_le_iff]
        intro j
        exact listToZMod2_mem_listSpan_of_mem (List.mem_cons_of_mem s1 (List.getElem_mem j.isLt))
      have hs1_in : listToZMod2 n s1 ∈ listSpan n (s1 :: b0) :=
        listToZMod2_mem_listSpan_of_mem (List.mem_cons_self ..)
      by_cases hxi : x i = 0
      · exact hle_b0 (by rw [hb0.2.2]; exact ⟨hx, hxi⟩)
      · have hxi1 : x i = 1 := (zmod2_eq_zero_or_one (x i)).resolve_left hxi
        have hsum_mem : x + listToZMod2 n s1 ∈ V ⊓ coordZeroSubspace i := by
          refine ⟨Submodule.add_mem V hx hs1_mem, ?_⟩
          change x + listToZMod2 n s1 ∈ coordZeroSubspace i
          rw [mem_coordZeroSubspace_iff, Pi.add_apply, hxi1, hs1_coord]
          decide
        have hsum_in : x + listToZMod2 n s1 ∈ listSpan n (s1 :: b0) :=
          hle_b0 (by rwa [hb0.2.2])
        have hadd := Submodule.add_mem _ hsum_in hs1_in
        simpa only [add_assoc, zmod2_add_self, add_zero] using hadd

/-! ### Executable bottom-up symmetry DP on raw OBDDs -/

/-- Combine shift witnesses for a pair of child nodes via `gf2AffineInter` and set bit `v` to
`b`. Returns `none` if either child shift witness is `none` or the affine intersection is empty. -/
@[expose] def rawAffineShift (n v : ℕ) (b : Bool) (bases : List (List (List Bool)))
    (shifts : List (List (Option (List Bool)))) (a₁ a₂ b₁ b₂ : ℕ) : Option (List Bool) :=
  ((shifts.getD a₁ []).getD a₂ none).elim none fun s₁ =>
    ((shifts.getD b₁ []).getD b₂ none).elim none fun s₂ =>
      (gf2AffineInter n s₁ (bases.getD a₁ []) s₂ (bases.getD b₁ [])).elim none fun s =>
        some (gf2SetBit n s v b)

theorem rawAffineShift_eq (n v : ℕ) (b : Bool) (bases : List (List (List Bool)))
    (shifts : List (List (Option (List Bool)))) (a₁ a₂ b₁ b₂ : ℕ) :
    rawAffineShift n v b bases shifts a₁ a₂ b₁ b₂ =
      ((shifts.getD a₁ []).getD a₂ none).elim none fun s₁ =>
        ((shifts.getD b₁ []).getD b₂ none).elim none fun s₂ =>
          (gf2AffineInter n s₁ (bases.getD a₁ []) s₂ (bases.getD b₁ [])).elim none fun s =>
            some (gf2SetBit n s v b) := rfl

/-- Initial `(bases, shifts)` table for `k` internal nodes (indices `0, 1` are leaves `false`,
`true`, and `j + 2` is internal node `j`). -/
@[expose] def rawSymmetryInit (n k : ℕ) :
    List (List (List Bool)) × List (List (Option (List Bool))) :=
  let bases := List.replicate (k + 2) (BitString.listSingles n)
  let shifts := (List.range (k + 2)).map fun r₁ =>
    (List.range (k + 2)).map fun r₂ =>
      if r₁ == r₂ then some (List.replicate n false) else none
  (bases, shifts)

theorem rawSymmetryInit_fst (n k : ℕ) :
    (rawSymmetryInit n k).1 = List.replicate (k + 2) (BitString.listSingles n) := rfl

theorem rawSymmetryInit_snd (n k : ℕ) :
    (rawSymmetryInit n k).2 =
      (List.range (k + 2)).map fun r₁ =>
        (List.range (k + 2)).map fun r₂ =>
          if r₁ == r₂ then some (List.replicate n false) else none := rfl

/-- Single level step of the bottom-up symmetry DP at variable `v`. -/
@[expose] def rawSymmetryStep (n : ℕ) (nodes : List (ℕ × ℕ × ℕ))
    (st : List (List (List Bool)) × List (List (Option (List Bool)))) (v : ℕ) :
    List (List (List Bool)) × List (List (Option (List Bool))) :=
  let k := nodes.length
  let bases' := (List.range (k + 2)).map fun r =>
    if r < 2 then st.1.getD r []
    else
      let nd := nodes.getD (r - 2) (0, 0, 0)
      if nd.1 == v then
        let b0 := gf2RestrictZero n v
          (gf2InterBasis n (st.1.getD nd.2.1 []) (st.1.getD nd.2.2 []))
        ((st.2.getD nd.2.1 []).getD nd.2.2 none).elim b0 fun s =>
          gf2SetBit n s v true :: b0
      else st.1.getD r []
  let shifts' := (List.range (k + 2)).map fun r₁ =>
    (List.range (k + 2)).map fun r₂ =>
      if r₁ == r₂ then some (List.replicate n false)
      else if r₁ < 2 || r₂ < 2 then (st.2.getD r₁ []).getD r₂ none
      else
        let nd₁ := nodes.getD (r₁ - 2) (0, 0, 0)
        let nd₂ := nodes.getD (r₂ - 2) (0, 0, 0)
        if nd₁.1 == v && nd₂.1 == v then
          let opt0 := rawAffineShift n v false st.1 st.2 nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2
          let opt1 := rawAffineShift n v true st.1 st.2 nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1
          opt0.elim opt1 some
        else (st.2.getD r₁ []).getD r₂ none
  (bases', shifts')

theorem rawSymmetryStep_fst (n : ℕ) (nodes : List (ℕ × ℕ × ℕ))
    (st : List (List (List Bool)) × List (List (Option (List Bool)))) (v : ℕ) :
    (rawSymmetryStep n nodes st v).1 =
      (List.range (nodes.length + 2)).map fun r =>
        if r < 2 then st.1.getD r []
        else
          let nd := nodes.getD (r - 2) (0, 0, 0)
          if nd.1 == v then
            let b0 := gf2RestrictZero n v
              (gf2InterBasis n (st.1.getD nd.2.1 []) (st.1.getD nd.2.2 []))
            ((st.2.getD nd.2.1 []).getD nd.2.2 none).elim b0 fun s =>
              gf2SetBit n s v true :: b0
          else st.1.getD r [] := rfl

theorem rawSymmetryStep_snd (n : ℕ) (nodes : List (ℕ × ℕ × ℕ))
    (st : List (List (List Bool)) × List (List (Option (List Bool)))) (v : ℕ) :
    (rawSymmetryStep n nodes st v).2 =
      (List.range (nodes.length + 2)).map fun r₁ =>
        (List.range (nodes.length + 2)).map fun r₂ =>
          if r₁ == r₂ then some (List.replicate n false)
          else if r₁ < 2 || r₂ < 2 then (st.2.getD r₁ []).getD r₂ none
          else
            let nd₁ := nodes.getD (r₁ - 2) (0, 0, 0)
            let nd₂ := nodes.getD (r₂ - 2) (0, 0, 0)
            if nd₁.1 == v && nd₂.1 == v then
              let opt0 := rawAffineShift n v false st.1 st.2 nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2
              let opt1 := rawAffineShift n v true st.1 st.2 nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1
              opt0.elim opt1 some
            else (st.2.getD r₁ []).getD r₂ none := rfl

/-- Run the bottom-up symmetry DP for `v = n - 1` down to `0`. -/
@[expose] def rawSymmetryDP (n : ℕ) (nodes : List (ℕ × ℕ × ℕ)) :
    List (List (List Bool)) × List (List (Option (List Bool))) :=
  ((List.range n).reverse).foldl (rawSymmetryStep n nodes) (rawSymmetryInit n nodes.length)

/-- Compute the symmetry basis of a reduced raw OBDD by intersecting the output-node bases. -/
@[expose] def rawSymmetryBasisReduced (n : ℕ) (nodes : List (ℕ × ℕ × ℕ)) (outputs : List ℕ) :
    List (List Bool) :=
  let bases := (rawSymmetryDP n nodes).1
  outputs.foldl (fun acc r => gf2InterBasis n acc (bases.getD r [])) (BitString.listSingles n)

/-- Full symmetry basis algorithm on raw OBDDs: reduce via `rawReduceOBDD`, then run
`rawSymmetryBasisReduced`. -/
@[expose] def rawSymmetryBasis (n : ℕ) (nodes : List (ℕ × ℕ × ℕ)) (outputs : List ℕ) :
    List (List Bool) :=
  let red := rawReduceOBDD n nodes outputs
  rawSymmetryBasisReduced n red.1 red.2

/-- **Symmetry basis algorithm for any ordered BDD `B : OBDD n m`** (`simonarx.tex:324-360`). -/
@[expose] def OBDD.symmetryBasis {n m : ℕ} (B : OBDD n m) : List (List Bool) :=
  rawSymmetryBasis n B.rawNodes B.rawOutputs

/-! ### Correctness of the bottom-up symmetry DP on reduced OBDDs -/

/-- Exactness and size invariant of the symmetry DP at threshold level `v`. -/
private def SymDPInv {n m : ℕ} (B : OBDD n m) (v : ℕ)
    (st : List (List (List Bool)) × List (List (Option (List Bool)))) : Prop :=
  st.1.length = B.size + 2 ∧
  (∀ r < B.size + 2,
    (∀ w ∈ st.1.getD r [], w.length = n) ∧ (st.1.getD r []).length ≤ n) ∧
  st.2.length = B.size + 2 ∧
  (∀ row ∈ st.2, row.length = B.size + 2 ∧
    ∀ opt ∈ row, ∀ s, opt = some s → s.length = n) ∧
  (∀ u w : NodeRef B.size, B.level u ≠ B.level w →
    (st.2.getD (encodeRef u) []).getD (encodeRef w) none = none) ∧
  (∀ u : NodeRef B.size, v ≤ B.level u →
    IsListBasis n (st.1.getD (encodeRef u) []) (symmetrySubspace fun x => B.evalNode x u)) ∧
  (∀ u w : NodeRef B.size, v ≤ B.level u → v ≤ B.level w →
    (∀ s, (st.2.getD (encodeRef u) []).getD (encodeRef w) none = some s →
      s.length = n ∧
        zmod2ToBitString (listToZMod2 n s) ∈
          shiftSet (fun x => B.evalNode x u) (fun x => B.evalNode x w)) ∧
    ((st.2.getD (encodeRef u) []).getD (encodeRef w) none = none →
      shiftSet (fun x => B.evalNode x u) (fun x => B.evalNode x w) = ∅))

private theorem symmetrySubspace_leaf {n m : ℕ} (B : OBDD n m) (b : Bool) :
    symmetrySubspace (fun x => B.evalNode x (.leaf b)) = ⊤ := by
  ext s
  simp [mem_symmetrySubspace_iff]

private theorem shiftSet_leaf_same {n m : ℕ} (B : OBDD n m) (b : Bool) :
    (0 : BitString n) ∈ shiftSet (fun x => B.evalNode x (.leaf b))
      (fun x => B.evalNode x (.leaf b)) := by
  simp [mem_shiftSet_iff]

private theorem shiftSet_leaf_ne {n m : ℕ} (B : OBDD n m) {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    shiftSet (fun x => B.evalNode x (.leaf b₁)) (fun x => B.evalNode x (.leaf b₂)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  rw [mem_shiftSet_iff] at hs
  have := hs 0
  simp only [OBDD.evalNode_leaf] at this
  exact h this

private theorem symDPInit_inv {n m : ℕ} (B : OBDD n m) (_hR : B.IsReduced) :
    SymDPInv B n (rawSymmetryInit n B.size) := by
  refine ⟨by simp [rawSymmetryInit], fun r hr => ?_, by simp [rawSymmetryInit],
    fun row hrow => ?_, fun u w hne => ?_, fun u hu => ?_, fun u w hu hw => ?_⟩
  · have hget : (rawSymmetryInit n B.size).1.getD r [] = BitString.listSingles n := by
      unfold rawSymmetryInit
      rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_replicate]
    rw [hget]
    exact ⟨(isListBasis_listSingles n).1, (isListBasis_listSingles n).length_le⟩
  · obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by simp, fun opt hopt s hs => ?_⟩
    obtain ⟨r₂, _, rfl⟩ := List.mem_map.mp hopt
    split_ifs at hs
    · cases hs; simp
  · have hlt1 := encodeRef_lt u
    have hlt2 := encodeRef_lt w
    have hneq : encodeRef u ≠ encodeRef w := fun h => by
      have : u = w := by simpa using congrArg (decodeRef B.size) h
      exact hne (congrArg B.level this)
    unfold rawSymmetryInit
    have houter : ((List.range (B.size + 2)).map fun r₁ =>
        (List.range (B.size + 2)).map fun r₂ =>
          if r₁ == r₂ then some (List.replicate n false) else none).getD (encodeRef u) [] =
        (List.range (B.size + 2)).map fun r₂ =>
          if encodeRef u == r₂ then some (List.replicate n false) else none := by
      rw [List.getD_eq_getElem _ _ (by simp [hlt1]), List.getElem_map, List.getElem_range]
    rw [houter, List.getD_eq_getElem _ _ (by simp [hlt2]), List.getElem_map, List.getElem_range]
    simp [hneq]
  · cases u with
    | leaf b =>
      have hget : (rawSymmetryInit n B.size).1.getD (encodeRef (NodeRef.leaf (k := B.size) b)) [] =
          BitString.listSingles n := by
        have hlt := encodeRef_lt (NodeRef.leaf (k := B.size) b)
        unfold rawSymmetryInit
        rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
      rw [hget, symmetrySubspace_leaf]
      exact isListBasis_listSingles n
    | node i =>
      rw [OBDD.level_node] at hu
      exact absurd (B.var i).isLt (Nat.not_lt.mpr hu)
  · cases u with
    | leaf b₁ =>
      cases w with
      | leaf b₂ =>
        have hlt1 := encodeRef_lt (NodeRef.leaf (k := B.size) b₁)
        have hlt2 := encodeRef_lt (NodeRef.leaf (k := B.size) b₂)
        have hget : ((rawSymmetryInit n B.size).2.getD
            (encodeRef (NodeRef.leaf (k := B.size) b₁)) []).getD
            (encodeRef (NodeRef.leaf (k := B.size) b₂)) none =
            if (encodeRef (NodeRef.leaf (k := B.size) b₁)) ==
                (encodeRef (NodeRef.leaf (k := B.size) b₂)) then
              some (List.replicate n false)
            else none := by
          unfold rawSymmetryInit
          have houter : ((List.range (B.size + 2)).map fun r₁ =>
              (List.range (B.size + 2)).map fun r₂ =>
                if r₁ == r₂ then some (List.replicate n false) else none).getD
                (encodeRef (NodeRef.leaf (k := B.size) b₁)) [] =
              (List.range (B.size + 2)).map fun r₂ =>
                if encodeRef (NodeRef.leaf (k := B.size) b₁) == r₂ then
                  some (List.replicate n false)
                else none := by
            rw [List.getD_eq_getElem _ _ (by simp [hlt1]), List.getElem_map, List.getElem_range]
          rw [houter, List.getD_eq_getElem _ _ (by simp [hlt2]), List.getElem_map,
            List.getElem_range]
        rw [hget]
        cases b₁ <;> cases b₂
        · simp only [encodeRef_leaf_false, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
            forall_eq', List.length_replicate, listToZMod2_replicate_false, map_zero, true_and,
            reduceCtorEq, false_implies, and_true]
          exact shiftSet_leaf_same B false
        · simp only [encodeRef_leaf_false, encodeRef_leaf_true, beq_iff_eq,
            show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, reduceCtorEq, false_implies, forall_const,
            true_and]
          exact shiftSet_leaf_ne B (show false ≠ true by decide)
        · simp only [encodeRef_leaf_true, encodeRef_leaf_false, beq_iff_eq,
            show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, reduceCtorEq, false_implies, forall_const,
            true_and]
          exact shiftSet_leaf_ne B (show true ≠ false by decide)
        · simp only [encodeRef_leaf_true, beq_self_eq_true, ↓reduceIte, Option.some.injEq,
            forall_eq', List.length_replicate, listToZMod2_replicate_false, map_zero, true_and,
            reduceCtorEq, false_implies, and_true]
          exact shiftSet_leaf_same B true
      | node j =>
        rw [OBDD.level_node] at hw
        exact absurd (B.var j).isLt (Nat.not_lt.mpr hw)
    | node i =>
      rw [OBDD.level_node] at hu
      exact absurd (B.var i).isLt (Nat.not_lt.mpr hu)

/-- Characterization of `{s ∈ V(node i) | s (var i) = 0}` in terms of `V(hi i) ∩ V(lo i)`. -/
private theorem symmetrySubspace_node_inter_coordZero {n m : ℕ} (B : OBDD n m) (i : Fin B.size) :
    symmetrySubspace (fun x => B.evalNode x (.node i)) ⊓ coordZeroSubspace (B.var i) =
      (symmetrySubspace (fun x => B.evalNode x (B.hi i)) ⊓
        symmetrySubspace (fun x => B.evalNode x (B.lo i))) ⊓ coordZeroSubspace (B.var i) := by
  ext s
  simp only [Submodule.mem_inf, mem_symmetrySubspace_iff, mem_coordZeroSubspace_iff]
  have hsi_iff : s (B.var i) = 0 ↔ zmod2ToBitString s (B.var i) = false := by
    rw [zmod2ToBitString_apply, zmod2ToBool_eq_false_iff]
  constructor
  · rintro ⟨hs, hsi⟩
    have hsf : zmod2ToBitString s (B.var i) = false := hsi_iff.mp hsi
    refine ⟨⟨fun x => ?_, fun x => ?_⟩, hsi⟩
    · have h1 := hs (Function.update x (B.var i) true)
      rw [OBDD.evalNode_node, OBDD.evalNode_node] at h1
      have hupd : (Function.update x (B.var i) true + zmod2ToBitString s) (B.var i) = true := by
        simp [Pi.add_apply, Bool.add_eq_xor, hsf]
      simp only [Function.update_self, ↓reduceIte, hupd] at h1
      rw [B.evalNode_update_lt _ _ _ _ (B.level_hi_gt i)] at h1
      have hupd2 : Function.update x (B.var i) true + zmod2ToBitString s =
          Function.update (x + zmod2ToBitString s) (B.var i) true := by
        ext k; by_cases hk : k = B.var i
        · subst hk; simp [Pi.add_apply, Bool.add_eq_xor, hsf]
        · simp [Pi.add_apply, Function.update, hk]
      rw [hupd2, B.evalNode_update_lt _ _ _ _ (B.level_hi_gt i)] at h1
      exact h1
    · have h1 := hs (Function.update x (B.var i) false)
      rw [OBDD.evalNode_node, OBDD.evalNode_node] at h1
      have hupd : (Function.update x (B.var i) false + zmod2ToBitString s) (B.var i) = false := by
        simp [Pi.add_apply, Bool.add_eq_xor, hsf]
      simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, hupd] at h1
      rw [B.evalNode_update_lt _ _ _ _ (B.level_lo_gt i)] at h1
      have hupd2 : Function.update x (B.var i) false + zmod2ToBitString s =
          Function.update (x + zmod2ToBitString s) (B.var i) false := by
        ext k; by_cases hk : k = B.var i
        · subst hk; simp [Pi.add_apply, Bool.add_eq_xor, hsf]
        · simp [Pi.add_apply, Function.update, hk]
      rw [hupd2, B.evalNode_update_lt _ _ _ _ (B.level_lo_gt i)] at h1
      exact h1
  · rintro ⟨⟨hhi, hlo⟩, hsi⟩
    have hsf : zmod2ToBitString s (B.var i) = false := hsi_iff.mp hsi
    refine ⟨fun x => ?_, hsi⟩
    rw [OBDD.evalNode_node, OBDD.evalNode_node]
    have hbit : (x + zmod2ToBitString s) (B.var i) = x (B.var i) := by
      simp [Pi.add_apply, Bool.add_eq_xor, hsf]
    rw [hbit]
    split_ifs
    · exact hhi x
    · exact hlo x

/-- Characterization of `s ∈ V(node i)` when `s (var i) = true` in terms of `V(hi i, lo i)`. -/
private theorem mem_symmetrySet_node_of_true {n m : ℕ} (B : OBDD n m) (i : Fin B.size)
    (s : BitString n) (hsi : s (B.var i) = true) :
    s ∈ symmetrySet (fun x => B.evalNode x (.node i)) ↔
      s ∈ shiftSet (fun x => B.evalNode x (B.hi i)) (fun x => B.evalNode x (B.lo i)) := by
  rw [mem_symmetrySet_iff, mem_shiftSet_iff]
  constructor
  · intro hs x
    have h1 := hs (Function.update x (B.var i) true)
    rw [OBDD.evalNode_node, OBDD.evalNode_node] at h1
    have hupd : (Function.update x (B.var i) true + s) (B.var i) = false := by
      simp [Pi.add_apply, Bool.add_eq_xor, hsi]
    simp only [Function.update_self, ↓reduceIte, hupd, Bool.false_eq_true] at h1
    have hupd2 : Function.update x (B.var i) true + s =
        Function.update (x + s) (B.var i) false := by
      ext k; by_cases hk : k = B.var i
      · subst hk; simp [Pi.add_apply, Bool.add_eq_xor, hsi]
      · simp [Pi.add_apply, Function.update, hk]
    rw [hupd2, B.evalNode_update_lt _ _ _ _ (B.level_hi_gt i),
      B.evalNode_update_lt _ _ _ _ (B.level_lo_gt i)] at h1
    exact h1.symm
  · intro hs x
    rw [OBDD.evalNode_node, OBDD.evalNode_node]
    have hbit : (x + s) (B.var i) = !x (B.var i) := by
      simp [Pi.add_apply, Bool.add_eq_xor, hsi]
    rw [hbit]
    cases hx : x (B.var i)
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      have := hs (x + s)
      rwa [BitString.add_cancel_right] at this
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (hs x).symm

/-- Characterization of `s ∈ V(node i, node j)` when `var i = var j` by case on `s (var i)`. -/
private theorem mem_shiftSet_nodes_same_var {n m : ℕ} (B : OBDD n m) {i j : Fin B.size}
    (hvar : B.var i = B.var j) (s : BitString n) :
    (s (B.var i) = false →
      (s ∈ shiftSet (fun x => B.evalNode x (.node i)) (fun x => B.evalNode x (.node j)) ↔
        s ∈ shiftSet (fun x => B.evalNode x (B.hi i)) (fun x => B.evalNode x (B.hi j)) ∧
        s ∈ shiftSet (fun x => B.evalNode x (B.lo i)) (fun x => B.evalNode x (B.lo j)))) ∧
    (s (B.var i) = true →
      (s ∈ shiftSet (fun x => B.evalNode x (.node i)) (fun x => B.evalNode x (.node j)) ↔
        s ∈ shiftSet (fun x => B.evalNode x (B.hi i)) (fun x => B.evalNode x (B.lo j)) ∧
        s ∈ shiftSet (fun x => B.evalNode x (B.lo i)) (fun x => B.evalNode x (B.hi j)))) := by
  constructor
  · intro hsf
    simp only [mem_shiftSet_iff]
    constructor
    · intro hs
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have h1 := hs (Function.update x (B.var i) true)
        rw [OBDD.evalNode_node, OBDD.evalNode_node, ← hvar] at h1
        have hupd : (Function.update x (B.var i) true + s) (B.var i) = true := by
          simp [Pi.add_apply, Bool.add_eq_xor, hsf]
        simp only [Function.update_self, ↓reduceIte, hupd] at h1
        have hupd2 : Function.update x (B.var i) true + s =
            Function.update (x + s) (B.var i) true := by
          ext k; by_cases hk : k = B.var i
          · subst hk; simp [Pi.add_apply, Bool.add_eq_xor, hsf]
          · simp [Pi.add_apply, Function.update, hk]
        rw [hupd2, B.evalNode_update_lt _ _ _ _ (B.level_hi_gt i),
          B.evalNode_update_lt _ _ _ _ (by rw [hvar]; exact B.level_hi_gt j)] at h1
        exact h1
      · have h1 := hs (Function.update x (B.var i) false)
        rw [OBDD.evalNode_node, OBDD.evalNode_node, ← hvar] at h1
        have hupd : (Function.update x (B.var i) false + s) (B.var i) = false := by
          simp [Pi.add_apply, Bool.add_eq_xor, hsf]
        simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, hupd] at h1
        have hupd2 : Function.update x (B.var i) false + s =
            Function.update (x + s) (B.var i) false := by
          ext k; by_cases hk : k = B.var i
          · subst hk; simp [Pi.add_apply, Bool.add_eq_xor, hsf]
          · simp [Pi.add_apply, Function.update, hk]
        rw [hupd2, B.evalNode_update_lt _ _ _ _ (B.level_lo_gt i),
          B.evalNode_update_lt _ _ _ _ (by rw [hvar]; exact B.level_lo_gt j)] at h1
        exact h1
    · rintro ⟨hhi, hlo⟩ x
      rw [OBDD.evalNode_node, OBDD.evalNode_node, ← hvar]
      have hbit : (x + s) (B.var i) = x (B.var i) := by
        simp [Pi.add_apply, Bool.add_eq_xor, hsf]
      rw [hbit]
      split_ifs
      · exact hhi x
      · exact hlo x
  · intro hst
    simp only [mem_shiftSet_iff]
    constructor
    · intro hs
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have h1 := hs (Function.update x (B.var i) true)
        rw [OBDD.evalNode_node, OBDD.evalNode_node, ← hvar] at h1
        have hupd : (Function.update x (B.var i) true + s) (B.var i) = false := by
          simp [Pi.add_apply, Bool.add_eq_xor, hst]
        simp only [Function.update_self, ↓reduceIte, hupd, Bool.false_eq_true] at h1
        have hupd2 : Function.update x (B.var i) true + s =
            Function.update (x + s) (B.var i) false := by
          ext k; by_cases hk : k = B.var i
          · subst hk; simp [Pi.add_apply, Bool.add_eq_xor, hst]
          · simp [Pi.add_apply, Function.update, hk]
        rw [hupd2, B.evalNode_update_lt _ _ _ _ (B.level_hi_gt i),
          B.evalNode_update_lt _ _ _ _ (by rw [hvar]; exact B.level_lo_gt j)] at h1
        exact h1
      · have h1 := hs (Function.update x (B.var i) false)
        rw [OBDD.evalNode_node, OBDD.evalNode_node, ← hvar] at h1
        have hupd : (Function.update x (B.var i) false + s) (B.var i) = true := by
          simp [Pi.add_apply, Bool.add_eq_xor, hst]
        simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, hupd] at h1
        have hupd2 : Function.update x (B.var i) false + s =
            Function.update (x + s) (B.var i) true := by
          ext k; by_cases hk : k = B.var i
          · subst hk; simp [Pi.add_apply, Bool.add_eq_xor, hst]
          · simp [Pi.add_apply, Function.update, hk]
        rw [hupd2, B.evalNode_update_lt _ _ _ _ (B.level_lo_gt i),
          B.evalNode_update_lt _ _ _ _ (by rw [hvar]; exact B.level_hi_gt j)] at h1
        exact h1
    · rintro ⟨hhl, hlh⟩ x
      rw [OBDD.evalNode_node, OBDD.evalNode_node, ← hvar]
      have hbit : (x + s) (B.var i) = !x (B.var i) := by
        simp [Pi.add_apply, Bool.add_eq_xor, hst]
      rw [hbit]
      cases hx : x (B.var i)
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]; exact hlh x
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hhl x

/-- Changing a coordinate strictly below `min(level u, level v)` preserves `shiftSet u v`. -/
private theorem mem_shiftSet_update_lt {n m : ℕ} (B : OBDD n m) {u v : NodeRef B.size}
    {s : BitString n} {k : Fin n} (b : Bool) (hku : k.val < B.level u) (hkv : k.val < B.level v)
    (hs : s ∈ shiftSet (fun x => B.evalNode x u) (fun x => B.evalNode x v)) :
    Function.update s k b ∈ shiftSet (fun x => B.evalNode x u) (fun x => B.evalNode x v) := by
  rw [mem_shiftSet_iff] at hs ⊢
  intro x
  rw [hs x]
  refine B.evalNode_eq_of_eq_above v _ _ fun j hj => ?_
  have hne : j ≠ k := fun h => by subst h; omega
  simp [Pi.add_apply, Function.update, hne]

private theorem rawAffineShift_spec {n m : ℕ} (B : OBDD n m) {v : ℕ}
    {st : List (List (List Bool)) × List (List (Option (List Bool)))}
    (hinv : SymDPInv B (v + 1) st)
    (a₁ a₂ b₁ b₂ : NodeRef B.size) (hv : v < n)
    (ha₁ : v < B.level a₁) (ha₂ : v < B.level a₂)
    (hb₁ : v < B.level b₁) (hb₂ : v < B.level b₂) (b : Bool) :
    let res := rawAffineShift n v b st.1 st.2 (encodeRef a₁) (encodeRef a₂)
      (encodeRef b₁) (encodeRef b₂)
    (∀ s, res = some s →
      s.length = n ∧
      zmod2ToBitString (listToZMod2 n s) ⟨v, hv⟩ = b ∧
      zmod2ToBitString (listToZMod2 n s) ∈
        shiftSet (fun x => B.evalNode x a₁) (fun x => B.evalNode x a₂) ∧
      zmod2ToBitString (listToZMod2 n s) ∈
        shiftSet (fun x => B.evalNode x b₁) (fun x => B.evalNode x b₂)) ∧
    (res = none →
      shiftSet (fun x => B.evalNode x a₁) (fun x => B.evalNode x a₂) ∩
        shiftSet (fun x => B.evalNode x b₁) (fun x => B.evalNode x b₂) = ∅) := by
  obtain ⟨_, _, _, _, _, hbas, hsh⟩ := hinv
  have hA := hsh a₁ a₂ ha₁ ha₂
  have hB := hsh b₁ b₂ hb₁ hb₂
  have hbasA := hbas a₁ ha₁
  have hbasB := hbas b₁ hb₁
  dsimp only [rawAffineShift]
  rcases h1 : (st.2.getD (encodeRef a₁) []).getD (encodeRef a₂) none with _ | s₁
  · simp only [Option.elim_none]
    refine ⟨(fun s h => nomatch h), fun _ => ?_⟩
    rw [hA.2 h1, Set.empty_inter]
  · simp only [Option.elim_some]
    rcases h2 : (st.2.getD (encodeRef b₁) []).getD (encodeRef b₂) none with _ | s₂
    · simp only [Option.elim_none]
      refine ⟨(fun s h => nomatch h), fun _ => ?_⟩
      rw [hB.2 h2, Set.inter_empty]
    · simp only [Option.elim_some]
      have hs₁ := (hA.1 s₁ h1).2
      have hs₂ := (hB.1 s₂ h2).2
      have hcosA := shiftSet_eq_coset hs₁
      have hcosB := shiftSet_eq_coset hs₂
      have haff := gf2AffineInter_spec n s₁ (st.1.getD (encodeRef a₁) [])
        s₂ (st.1.getD (encodeRef b₁) [])
      rcases ha : gf2AffineInter n s₁ (st.1.getD (encodeRef a₁) [])
          s₂ (st.1.getD (encodeRef b₁) []) with _ | s₀
      · simp only [Option.elim_none]
        refine ⟨(fun s h => nomatch h), fun _ => ?_⟩
        rw [Set.eq_empty_iff_forall_notMem]
        intro s ⟨hsa, hsb⟩
        have hno := haff.2.mp ha (bitStringToZMod2 s)
        apply hno
        constructor
        · rw [hbasA.2.2, mem_symmetrySubspace_iff]
          rw [hcosA] at hsa
          obtain ⟨t, ht, rfl⟩ := hsa
          have heq : zmod2ToBitString (bitStringToZMod2 (zmod2ToBitString (listToZMod2 n s₁) + t) +
              listToZMod2 n s₁) = t := by
            rw [map_add, AddEquiv.symm_apply_apply, add_comm (zmod2ToBitString (listToZMod2 n s₁)),
              add_assoc, BitString.add_self, add_zero]
          rw [heq]
          exact mem_symmetrySet_iff.mp ht
        · rw [hbasB.2.2, mem_symmetrySubspace_iff]
          rw [hcosB] at hsb
          obtain ⟨t, ht, rfl⟩ := hsb
          have heq : zmod2ToBitString (bitStringToZMod2 (zmod2ToBitString (listToZMod2 n s₂) + t) +
              listToZMod2 n s₂) = t := by
            rw [map_add, AddEquiv.symm_apply_apply, add_comm (zmod2ToBitString (listToZMod2 n s₂)),
              add_assoc, BitString.add_self, add_zero]
          rw [heq]
          exact mem_symmetrySet_iff.mp ht
      · simp only [Option.elim_some]
        refine ⟨fun s hs => ?_, fun h => absurd h (Option.some_ne_none _)⟩
        cases hs
        obtain ⟨_, hmA, hmB⟩ := haff.1 s₀ ha
        rw [hbasA.2.2, mem_symmetrySubspace_iff] at hmA
        rw [hbasB.2.2, mem_symmetrySubspace_iff] at hmB
        have hmemA : zmod2ToBitString (listToZMod2 n s₀) ∈
            shiftSet (fun x => B.evalNode x a₁) (fun x => B.evalNode x a₂) := by
          rw [hcosA]
          refine ⟨zmod2ToBitString (listToZMod2 n s₀ + listToZMod2 n s₁),
            mem_symmetrySet_iff.mpr hmA, ?_⟩
          dsimp only
          rw [map_add, add_comm (zmod2ToBitString (listToZMod2 n s₀)), ← add_assoc,
            BitString.add_self, zero_add]
        have hmemB : zmod2ToBitString (listToZMod2 n s₀) ∈
            shiftSet (fun x => B.evalNode x b₁) (fun x => B.evalNode x b₂) := by
          rw [hcosB]
          refine ⟨zmod2ToBitString (listToZMod2 n s₀ + listToZMod2 n s₂),
            mem_symmetrySet_iff.mpr hmB, ?_⟩
          dsimp only
          rw [map_add, add_comm (zmod2ToBitString (listToZMod2 n s₀)), ← add_assoc,
            BitString.add_self, zero_add]
        refine ⟨length_gf2SetBit n s₀ v b, ?_, ?_, ?_⟩
        · rw [zmod2ToBitString_listToZMod2_gf2SetBit (i := ⟨v, hv⟩), Function.update_self]
        · rw [zmod2ToBitString_listToZMod2_gf2SetBit (i := ⟨v, hv⟩)]
          exact mem_shiftSet_update_lt B b ha₁ ha₂ hmemA
        · rw [zmod2ToBitString_listToZMod2_gf2SetBit (i := ⟨v, hv⟩)]
          exact mem_shiftSet_update_lt B b hb₁ hb₂ hmemB

private theorem rawSymmetryStep_preserves {n m : ℕ} (B : OBDD n m) (hR : B.IsReduced)
    (v : ℕ) (hv : v < n)
    (st : List (List (List Bool)) × List (List (Option (List Bool))))
    (hinv : SymDPInv B (v + 1) st) :
    SymDPInv B v (rawSymmetryStep n B.rawNodes st v) := by
  have hlenNodes : B.rawNodes.length = B.size := B.length_rawNodes
  obtain ⟨hlen1, hsz1, hlen2, hsz2, hcross, hbas, hsh⟩ := hinv
  have hinvFull : SymDPInv B (v + 1) st := ⟨hlen1, hsz1, hlen2, hsz2, hcross, hbas, hsh⟩
  unfold rawSymmetryStep
  rw [hlenNodes]
  refine ⟨by simp, fun r hr => ?_, by simp, fun row hrow => ?_, fun u w hlevel => ?_,
    fun u hu => ?_, fun u w hu hw => ?_⟩
  · -- Basis size bound
    rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range]
    split_ifs with hr2
    · exact hsz1 r hr
    · have hri : r - 2 < B.size := by omega
      rw [B.getD_rawNodes hri]
      dsimp only
      split_ifs with hvar
      · have hv_eq : (B.var ⟨r - 2, hri⟩).val = v := by simpa using hvar
        set idx : Fin B.size := ⟨r - 2, hri⟩
        have hhi_lvl : v + 1 ≤ B.level (B.hi idx) := by
          have := B.level_hi_gt idx; omega
        have hlo_lvl : v + 1 ≤ B.level (B.lo idx) := by
          have := B.level_lo_gt idx; omega
        have hbas_hi := hbas (B.hi idx) hhi_lvl
        have hbas_lo := hbas (B.lo idx) hlo_lvl
        have hb0_basis : IsListBasis n
            (gf2RestrictZero n v (gf2InterBasis n (st.1.getD (encodeRef (B.hi idx)) [])
              (st.1.getD (encodeRef (B.lo idx)) [])))
            (symmetrySubspace (fun x => B.evalNode x (.node idx)) ⊓
              coordZeroSubspace (B.var idx)) := by
          rw [symmetrySubspace_node_inter_coordZero, ← hbas_hi.2.2, ← hbas_lo.2.2,
            ← (gf2InterBasis_isListBasis n _ _).2.2]
          simpa [hv_eq] using gf2RestrictZero_isListBasis (B.var idx)
            (gf2InterBasis n (st.1.getD (encodeRef (B.hi idx)) [])
              (st.1.getD (encodeRef (B.lo idx)) []))
        rcases hsopt : (st.2.getD (encodeRef (B.hi idx)) []).getD
            (encodeRef (B.lo idx)) none with _ | s
        · simp only [Option.elim_none]
          exact ⟨hb0_basis.1, hb0_basis.length_le⟩
        · simp only [Option.elim_some]
          have hs_mem := ((hsh (B.hi idx) (B.lo idx) hhi_lvl hlo_lvl).1 s hsopt).2
          have hcons_basis : IsListBasis n
              (gf2SetBit n s v true ::
                gf2RestrictZero n v (gf2InterBasis n (st.1.getD (encodeRef (B.hi idx)) [])
                  (st.1.getD (encodeRef (B.lo idx)) [])))
              (symmetrySubspace (fun x => B.evalNode x (.node idx))) := by
            refine isListBasis_cons_of_coord hb0_basis (length_gf2SetBit n s v true) ?_ ?_
            · rw [mem_symmetrySubspace_iff,
                ← mem_symmetrySet_iff (f := fun x => B.evalNode x (.node idx))]
              have hbit : zmod2ToBitString (listToZMod2 n (gf2SetBit n s v true)) (B.var idx) =
                  true := by
                rw [← hv_eq, zmod2ToBitString_listToZMod2_gf2SetBit, Function.update_self]
              rw [mem_symmetrySet_node_of_true B idx _ hbit, ← hv_eq,
                zmod2ToBitString_listToZMod2_gf2SetBit]
              exact mem_shiftSet_update_lt B true (B.level_hi_gt idx) (B.level_lo_gt idx) hs_mem
            · rw [← hv_eq, listToZMod2_gf2SetBit, Function.update_self]; rfl
          exact ⟨hcons_basis.1, hcons_basis.length_le⟩
      · exact hsz1 r hr
  · -- Shift table size bound
    obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by simp, fun opt hopt s hs => ?_⟩
    obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hopt
    have hr₁_lt : r₁ < B.size + 2 := List.mem_range.mp hr₁
    have hr₂_lt : r₂ < B.size + 2 := List.mem_range.mp hr₂
    split_ifs at hs with heq hleaf
    · cases hs; simp
    · have hrow_in : st.2.getD r₁ [] ∈ st.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hopt_in : (st.2.getD r₁ []).getD r₂ none ∈ st.2.getD r₁ [] := by
        have hlr : r₂ < (st.2.getD r₁ []).length := by rw [(hsz2 _ hrow_in).1]; exact hr₂_lt
        rw [List.getD_eq_getElem _ _ hlr]; exact List.getElem_mem hlr
      exact (hsz2 _ hrow_in).2 _ hopt_in s hs
    · have hleaf' : ¬ (r₁ < 2) ∧ ¬ (r₂ < 2) := by
        simpa only [Bool.or_eq_true, decide_eq_true_eq, not_or] using hleaf
      have h1i : r₁ - 2 < B.size := by omega
      have h2i : r₂ - 2 < B.size := by omega
      dsimp only at hs
      rw [B.getD_rawNodes h1i, B.getD_rawNodes h2i] at hs
      split_ifs at hs with hvars
      · have hvars' : (B.var ⟨r₁ - 2, h1i⟩).val = v ∧ (B.var ⟨r₂ - 2, h2i⟩).val = v := by
          simpa only [Bool.and_eq_true, beq_iff_eq] using hvars
        have hv1 : (B.var ⟨r₁ - 2, h1i⟩).val = v := hvars'.1
        have hv2 : (B.var ⟨r₂ - 2, h2i⟩).val = v := hvars'.2
        have hopt0 := rawAffineShift_spec B hinvFull (B.hi ⟨r₁ - 2, h1i⟩) (B.hi ⟨r₂ - 2, h2i⟩)
          (B.lo ⟨r₁ - 2, h1i⟩) (B.lo ⟨r₂ - 2, h2i⟩) hv
          (by rw [← hv1]; exact B.level_hi_gt _) (by rw [← hv2]; exact B.level_hi_gt _)
          (by rw [← hv1]; exact B.level_lo_gt _) (by rw [← hv2]; exact B.level_lo_gt _) false
        have hopt1 := rawAffineShift_spec B hinvFull (B.hi ⟨r₁ - 2, h1i⟩) (B.lo ⟨r₂ - 2, h2i⟩)
          (B.lo ⟨r₁ - 2, h1i⟩) (B.hi ⟨r₂ - 2, h2i⟩) hv
          (by rw [← hv1]; exact B.level_hi_gt _) (by rw [← hv2]; exact B.level_lo_gt _)
          (by rw [← hv1]; exact B.level_lo_gt _) (by rw [← hv2]; exact B.level_hi_gt _) true
        rcases h0c : rawAffineShift n v false st.1 st.2
            (encodeRef (B.hi ⟨r₁ - 2, h1i⟩)) (encodeRef (B.hi ⟨r₂ - 2, h2i⟩))
            (encodeRef (B.lo ⟨r₁ - 2, h1i⟩)) (encodeRef (B.lo ⟨r₂ - 2, h2i⟩)) with _ | s0
        · rw [h0c, Option.elim_none] at hs
          exact (hopt1.1 s hs).1
        · rw [h0c, Option.elim_some] at hs
          cases hs
          exact (hopt0.1 s h0c).1
      · have hrow_in : st.2.getD r₁ [] ∈ st.2 := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hopt_in : (st.2.getD r₁ []).getD r₂ none ∈ st.2.getD r₁ [] := by
          have hlr : r₂ < (st.2.getD r₁ []).length := by rw [(hsz2 _ hrow_in).1]; exact hr₂_lt
          rw [List.getD_eq_getElem _ _ hlr]; exact List.getElem_mem hlr
        exact (hsz2 _ hrow_in).2 _ hopt_in s hs
  · -- Cross-level entries remain `none`
    have hlt1 := encodeRef_lt u
    have hlt2 := encodeRef_lt w
    have heq : encodeRef u ≠ encodeRef w := fun h => by
      have : u = w := by simpa using congrArg (decodeRef B.size) h
      exact hlevel (congrArg B.level this)
    have houter : ((List.range (B.size + 2)).map fun r₁ =>
        (List.range (B.size + 2)).map fun r₂ =>
          if r₁ == r₂ then some (List.replicate n false)
          else if r₁ < 2 || r₂ < 2 then (st.2.getD r₁ []).getD r₂ none
          else
            let nd₁ := B.rawNodes.getD (r₁ - 2) (0, 0, 0)
            let nd₂ := B.rawNodes.getD (r₂ - 2) (0, 0, 0)
            if nd₁.1 == v && nd₂.1 == v then
              let opt0 := rawAffineShift n v false st.1 st.2 nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2
              let opt1 := rawAffineShift n v true st.1 st.2 nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1
              opt0.elim opt1 some
            else (st.2.getD r₁ []).getD r₂ none).getD (encodeRef u) [] =
        (List.range (B.size + 2)).map fun r₂ =>
          if encodeRef u == r₂ then some (List.replicate n false)
          else if encodeRef u < 2 || r₂ < 2 then (st.2.getD (encodeRef u) []).getD r₂ none
          else
            let nd₁ := B.rawNodes.getD (encodeRef u - 2) (0, 0, 0)
            let nd₂ := B.rawNodes.getD (r₂ - 2) (0, 0, 0)
            if nd₁.1 == v && nd₂.1 == v then
              let opt0 := rawAffineShift n v false st.1 st.2 nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2
              let opt1 := rawAffineShift n v true st.1 st.2 nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1
              opt0.elim opt1 some
            else (st.2.getD (encodeRef u) []).getD r₂ none := by
      rw [List.getD_eq_getElem _ _ (by simp [hlt1]), List.getElem_map, List.getElem_range]
    rw [houter, List.getD_eq_getElem _ _ (by simp [hlt2]), List.getElem_map, List.getElem_range]
    simp only [beq_iff_eq, heq, ↓reduceIte]
    by_cases hl : (encodeRef u < 2 || encodeRef w < 2) = true
    · simp only [hl, ↓reduceIte]
      exact hcross u w hlevel
    · rw [ite_eq_right (fun h => absurd h hl)]
      by_cases hvars :
          ((B.rawNodes.getD (encodeRef u - 2) (0, 0, 0)).1 == v &&
            (B.rawNodes.getD (encodeRef w - 2) (0, 0, 0)).1 == v) = true
      · exfalso
        cases u with
        | leaf b =>
          have hb := encodeRef_leaf_lt_two (k := B.size) b
          simp [hb] at hl
        | node i =>
          cases w with
          | leaf b =>
            have hb := encodeRef_leaf_lt_two (k := B.size) b
            simp [hb] at hl
          | node j =>
            have hnd1 : B.rawNodes.getD (encodeRef (NodeRef.node i) - 2) (0, 0, 0) =
                ((B.var i).val, encodeRef (B.hi i), encodeRef (B.lo i)) := by
              rw [encodeRef_node, Nat.add_sub_cancel, B.getD_rawNodes i.isLt]
            have hnd2 : B.rawNodes.getD (encodeRef (NodeRef.node j) - 2) (0, 0, 0) =
                ((B.var j).val, encodeRef (B.hi j), encodeRef (B.lo j)) := by
              rw [encodeRef_node, Nat.add_sub_cancel, B.getD_rawNodes j.isLt]
            rw [hnd1, hnd2] at hvars
            simp only [Bool.and_eq_true, beq_iff_eq] at hvars
            exact hlevel (hvars.1.trans hvars.2.symm)
      · rw [ite_eq_right (fun h => absurd h hvars)]
        exact hcross u w hlevel
  · -- Basis correctness for `u` with `v ≤ B.level u`
    have hlt := encodeRef_lt u
    rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
    cases u with
    | leaf b =>
      have hl : encodeRef (NodeRef.leaf (k := B.size) b) < 2 := encodeRef_leaf_lt_two b
      simp only [hl, ↓reduceIte]
      exact hbas (.leaf b) (by rw [OBDD.level_leaf]; omega)
    | node idx =>
      have hnl : ¬ (idx.val + 2 < 2) := by omega
      simp only [encodeRef_node, hnl, ↓reduceIte, Nat.add_sub_cancel]
      rw [B.getD_rawNodes idx.isLt]
      dsimp only
      by_cases hvar : (B.var idx).val = v
      · simp only [hvar, beq_self_eq_true, ↓reduceIte]
        have hhi_lvl : v + 1 ≤ B.level (B.hi idx) := by have := B.level_hi_gt idx; omega
        have hlo_lvl : v + 1 ≤ B.level (B.lo idx) := by have := B.level_lo_gt idx; omega
        have hbas_hi := hbas (B.hi idx) hhi_lvl
        have hbas_lo := hbas (B.lo idx) hlo_lvl
        have hb0_basis : IsListBasis n
            (gf2RestrictZero n v (gf2InterBasis n (st.1.getD (encodeRef (B.hi idx)) [])
              (st.1.getD (encodeRef (B.lo idx)) [])))
            (symmetrySubspace (fun x => B.evalNode x (.node idx)) ⊓
              coordZeroSubspace (B.var idx)) := by
          rw [symmetrySubspace_node_inter_coordZero, ← hbas_hi.2.2, ← hbas_lo.2.2,
            ← (gf2InterBasis_isListBasis n _ _).2.2]
          simpa [hvar] using gf2RestrictZero_isListBasis (B.var idx)
            (gf2InterBasis n (st.1.getD (encodeRef (B.hi idx)) [])
              (st.1.getD (encodeRef (B.lo idx)) []))
        rcases hsopt : (st.2.getD (encodeRef (B.hi idx)) []).getD
            (encodeRef (B.lo idx)) none with _ | s
        · simp only [Option.elim_none]
          have hempty := (hsh (B.hi idx) (B.lo idx) hhi_lvl hlo_lvl).2 hsopt
          have hsub : symmetrySubspace (fun x => B.evalNode x (.node idx)) ≤
              coordZeroSubspace (B.var idx) := by
            intro w hw
            rw [mem_coordZeroSubspace_iff]
            by_contra hw0
            have hw1 : zmod2ToBitString w (B.var idx) = true := by
              have hw_eq : w (B.var idx) = 1 :=
                (zmod2_eq_zero_or_one (w (B.var idx))).resolve_left hw0
              change zmod2ToBool (w (B.var idx)) = true
              rw [hw_eq]
              decide
            rw [mem_symmetrySubspace_iff,
              ← mem_symmetrySet_iff (f := fun x => B.evalNode x (.node idx)),
              mem_symmetrySet_node_of_true B idx _ hw1, hempty] at hw
            exact hw
          rw [inf_eq_left.mpr hsub] at hb0_basis
          exact hb0_basis
        · simp only [Option.elim_some]
          have hs_mem := ((hsh (B.hi idx) (B.lo idx) hhi_lvl hlo_lvl).1 s hsopt).2
          refine isListBasis_cons_of_coord hb0_basis (length_gf2SetBit n s v true) ?_ ?_
          · rw [mem_symmetrySubspace_iff,
              ← mem_symmetrySet_iff (f := fun x => B.evalNode x (.node idx))]
            have hbit : zmod2ToBitString (listToZMod2 n (gf2SetBit n s v true)) (B.var idx) =
                true := by
              rw [← hvar, zmod2ToBitString_listToZMod2_gf2SetBit, Function.update_self]
            rw [mem_symmetrySet_node_of_true B idx _ hbit, ← hvar,
              zmod2ToBitString_listToZMod2_gf2SetBit]
            exact mem_shiftSet_update_lt B true (B.level_hi_gt idx) (B.level_lo_gt idx) hs_mem
          · rw [← hvar, listToZMod2_gf2SetBit, Function.update_self]; rfl
      · simp only [beq_iff_eq, hvar, ↓reduceIte]
        have hgt : v + 1 ≤ B.level (.node idx) := by rw [OBDD.level_node] at hu ⊢; omega
        exact hbas (.node idx) hgt
  · -- Shift correctness for `u, w` with `v ≤ B.level u`, `v ≤ B.level w`
    have hlt1 := encodeRef_lt u
    have hlt2 := encodeRef_lt w
    have houter : ((List.range (B.size + 2)).map fun r₁ =>
        (List.range (B.size + 2)).map fun r₂ =>
          if r₁ == r₂ then some (List.replicate n false)
          else if r₁ < 2 || r₂ < 2 then (st.2.getD r₁ []).getD r₂ none
          else
            let nd₁ := B.rawNodes.getD (r₁ - 2) (0, 0, 0)
            let nd₂ := B.rawNodes.getD (r₂ - 2) (0, 0, 0)
            if nd₁.1 == v && nd₂.1 == v then
              let opt0 := rawAffineShift n v false st.1 st.2 nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2
              let opt1 := rawAffineShift n v true st.1 st.2 nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1
              opt0.elim opt1 some
            else (st.2.getD r₁ []).getD r₂ none).getD (encodeRef u) [] =
        (List.range (B.size + 2)).map fun r₂ =>
          if encodeRef u == r₂ then some (List.replicate n false)
          else if encodeRef u < 2 || r₂ < 2 then (st.2.getD (encodeRef u) []).getD r₂ none
          else
            let nd₁ := B.rawNodes.getD (encodeRef u - 2) (0, 0, 0)
            let nd₂ := B.rawNodes.getD (r₂ - 2) (0, 0, 0)
            if nd₁.1 == v && nd₂.1 == v then
              let opt0 := rawAffineShift n v false st.1 st.2 nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2
              let opt1 := rawAffineShift n v true st.1 st.2 nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1
              opt0.elim opt1 some
            else (st.2.getD (encodeRef u) []).getD r₂ none := by
      rw [List.getD_eq_getElem _ _ (by simp [hlt1]), List.getElem_map, List.getElem_range]
    rw [houter, List.getD_eq_getElem _ _ (by simp [hlt2]), List.getElem_map, List.getElem_range]
    by_cases heq : encodeRef u = encodeRef w
    · have huw : u = w := by
        have := congrArg (decodeRef B.size) heq
        simpa using this
      subst huw
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨fun s hs => ?_, fun h => absurd h (Option.some_ne_none _)⟩
      cases hs
      refine ⟨by simp, ?_⟩
      rw [listToZMod2_replicate_false, map_zero, mem_shiftSet_iff]
      intro x; rw [add_zero]
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      by_cases hlevel : B.level u = B.level w
      · by_cases hvu : B.level u = v
        · -- Both `u` and `w` are internal nodes at level `v`
          cases u with
          | leaf _ => rw [OBDD.level_leaf] at hvu; omega
          | node i =>
            cases w with
            | leaf _ =>
              rw [OBDD.level_node, OBDD.level_leaf] at hlevel
              rw [OBDD.level_node] at hvu
              omega
            | node j =>
              have hvi : (B.var i).val = v := hvu
              have hvj : (B.var j).val = v := hlevel.symm.trans hvu
              have hvar_ij : B.var i = B.var j := Fin.ext (hvi.trans hvj.symm)
              have hnl : ¬ (i.val + 2 < 2) ∧ ¬ (j.val + 2 < 2) := by omega
              rw [encodeRef_node, encodeRef_node]
              simp only [hnl.1, hnl.2, decide_false, Bool.or_self, Bool.false_eq_true,
                ↓reduceIte, Nat.add_sub_cancel]
              rw [B.getD_rawNodes i.isLt, B.getD_rawNodes j.isLt]
              dsimp only
              simp only [hvi, hvj, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              have hopt0 := rawAffineShift_spec B hinvFull (B.hi i) (B.hi j) (B.lo i) (B.lo j) hv
                (by rw [← hvi]; exact B.level_hi_gt i) (by rw [← hvj]; exact B.level_hi_gt j)
                (by rw [← hvi]; exact B.level_lo_gt i) (by rw [← hvj]; exact B.level_lo_gt j) false
              have hopt1 := rawAffineShift_spec B hinvFull (B.hi i) (B.lo j) (B.lo i) (B.hi j) hv
                (by rw [← hvi]; exact B.level_hi_gt i) (by rw [← hvj]; exact B.level_lo_gt j)
                (by rw [← hvi]; exact B.level_lo_gt i) (by rw [← hvj]; exact B.level_hi_gt j) true
              have hvar_eq : B.var i = ⟨v, hv⟩ := Fin.ext hvi
              rcases h0c : rawAffineShift n v false st.1 st.2 (encodeRef (B.hi i))
                  (encodeRef (B.hi j)) (encodeRef (B.lo i)) (encodeRef (B.lo j)) with _ | s0
              · simp only [Option.elim_none]
                rcases h1c : rawAffineShift n v true st.1 st.2 (encodeRef (B.hi i))
                    (encodeRef (B.lo j)) (encodeRef (B.lo i)) (encodeRef (B.hi j)) with _ | s1
                · refine ⟨(fun s hs => nomatch hs), fun _ => ?_⟩
                  rw [Set.eq_empty_iff_forall_notMem]
                  intro s hs
                  cases hsb : s (B.var i)
                  · have ⟨hA, hB⟩ := ((mem_shiftSet_nodes_same_var B hvar_ij s).1 hsb).mp hs
                    have := hopt0.2 h0c
                    rw [Set.eq_empty_iff_forall_notMem] at this
                    exact this s ⟨hA, hB⟩
                  · have ⟨hA, hB⟩ := ((mem_shiftSet_nodes_same_var B hvar_ij s).2 hsb).mp hs
                    have := hopt1.2 h1c
                    rw [Set.eq_empty_iff_forall_notMem] at this
                    exact this s ⟨hA, hB⟩
                · refine ⟨fun s hs => ?_, fun h => absurd h (Option.some_ne_none _)⟩
                  cases hs
                  obtain ⟨hlen, hbit, hA, hB⟩ := hopt1.1 s1 h1c
                  refine ⟨hlen, ?_⟩
                  rw [← hvar_eq] at hbit
                  exact ((mem_shiftSet_nodes_same_var B hvar_ij _).2 hbit).mpr ⟨hA, hB⟩
              · simp only [Option.elim_some]
                refine ⟨fun s hs => ?_, fun h => absurd h (Option.some_ne_none _)⟩
                cases hs
                obtain ⟨hlen, hbit, hA, hB⟩ := hopt0.1 s0 h0c
                refine ⟨hlen, ?_⟩
                rw [← hvar_eq] at hbit
                exact ((mem_shiftSet_nodes_same_var B hvar_ij _).1 hbit).mpr ⟨hA, hB⟩
        · -- Both `u` and `w` have level `≥ v + 1`
          have hu' : v + 1 ≤ B.level u := by omega
          have hw' : v + 1 ≤ B.level w := by omega
          have hskip : (if (encodeRef u < 2 || encodeRef w < 2) = true then
                (st.2.getD (encodeRef u) []).getD (encodeRef w) none
              else
                let nd₁ := B.rawNodes.getD (encodeRef u - 2) (0, 0, 0)
                let nd₂ := B.rawNodes.getD (encodeRef w - 2) (0, 0, 0)
                if (nd₁.1 == v && nd₂.1 == v) = true then
                  (rawAffineShift n v false st.1 st.2 nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2).elim
                    (rawAffineShift n v true st.1 st.2 nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1) some
                else (st.2.getD (encodeRef u) []).getD (encodeRef w) none) =
              (st.2.getD (encodeRef u) []).getD (encodeRef w) none := by
            split_ifs with hl
            · rfl
            · dsimp only
              split_ifs with hvars
              · cases u with
                | leaf b =>
                  have hb := encodeRef_leaf_lt_two (k := B.size) b
                  simp [hb] at hl
                | node i =>
                  have hnd1 : B.rawNodes.getD (encodeRef (NodeRef.node i) - 2) (0, 0, 0) =
                      ((B.var i).val, encodeRef (B.hi i), encodeRef (B.lo i)) := by
                    rw [encodeRef_node, Nat.add_sub_cancel, B.getD_rawNodes i.isLt]
                  rw [hnd1] at hvars
                  simp only [Bool.and_eq_true, beq_iff_eq] at hvars
                  have : (B.var i).val = v := hvars.1
                  rw [OBDD.level_node] at hu'; omega
              · rfl
          rw [hskip]
          exact hsh u w hu' hw'
      · -- Distinct levels: by Lemma 2(2) for reduced OBDDs, `shiftSet u w = ∅`, and `hcross`
        -- guarantees the table entry remains `none`.
        have hempty := lembdd_part2_of_isReduced hR hlevel
        have hnone : (if (encodeRef u < 2 || encodeRef w < 2) = true then
              (st.2.getD (encodeRef u) []).getD (encodeRef w) none
            else
              let nd₁ := B.rawNodes.getD (encodeRef u - 2) (0, 0, 0)
              let nd₂ := B.rawNodes.getD (encodeRef w - 2) (0, 0, 0)
              if (nd₁.1 == v && nd₂.1 == v) = true then
                (rawAffineShift n v false st.1 st.2 nd₁.2.1 nd₂.2.1 nd₁.2.2 nd₂.2.2).elim
                  (rawAffineShift n v true st.1 st.2 nd₁.2.1 nd₂.2.2 nd₁.2.2 nd₂.2.1) some
              else (st.2.getD (encodeRef u) []).getD (encodeRef w) none) = none := by
          split_ifs with hl
          · exact hcross u w hlevel
          · dsimp only
            split_ifs with hvars
            · exfalso
              cases u with
              | leaf b =>
                have hb := encodeRef_leaf_lt_two (k := B.size) b
                simp [hb] at hl
              | node i =>
                cases w with
                | leaf b =>
                  have hb := encodeRef_leaf_lt_two (k := B.size) b
                  simp [hb] at hl
                | node j =>
                  have hnd1 : B.rawNodes.getD (encodeRef (NodeRef.node i) - 2) (0, 0, 0) =
                      ((B.var i).val, encodeRef (B.hi i), encodeRef (B.lo i)) := by
                    rw [encodeRef_node, Nat.add_sub_cancel, B.getD_rawNodes i.isLt]
                  have hnd2 : B.rawNodes.getD (encodeRef (NodeRef.node j) - 2) (0, 0, 0) =
                      ((B.var j).val, encodeRef (B.hi j), encodeRef (B.lo j)) := by
                    rw [encodeRef_node, Nat.add_sub_cancel, B.getD_rawNodes j.isLt]
                  rw [hnd1, hnd2] at hvars
                  simp only [Bool.and_eq_true, beq_iff_eq] at hvars
                  exact hlevel (hvars.1.trans hvars.2.symm)
            · exact hcross u w hlevel
        rw [hnone]
        exact ⟨(fun s h => nomatch h), fun _ => hempty⟩

private theorem rawSymmetryDP_inv {n m : ℕ} (B : OBDD n m) (hR : B.IsReduced) :
    SymDPInv B 0 (rawSymmetryDP n B.rawNodes) := by
  unfold rawSymmetryDP
  rw [B.length_rawNodes]
  have hrev : ∀ k ≤ n,
      SymDPInv B (n - k) (((List.range n).reverse.take k).foldl
        (rawSymmetryStep n B.rawNodes) (rawSymmetryInit n B.size)) := by
    intro k hk
    induction k with
    | zero => simpa using symDPInit_inv B hR
    | succ k ih =>
      have htake : (List.range n).reverse.take (k + 1) =
          (List.range n).reverse.take k ++ [n - 1 - k] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        congr 1; simp [List.getElem_reverse]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      rw [show n - k = (n - (k + 1)) + 1 by omega] at hprev
      have hnext := rawSymmetryStep_preserves B hR (n - (k + 1)) (by omega) _ hprev
      simpa only [show n - 1 - k = n - (k + 1) by omega] using hnext
  have hthis := hrev n le_rfl
  have htl : (List.range n).reverse.take n = (List.range n).reverse := by
    simpa only [List.length_reverse, List.length_range] using
      List.take_length (l := (List.range n).reverse)
  rw [htl, Nat.sub_self] at hthis
  exact hthis

/-- **Correctness of `rawSymmetryBasisReduced` on any reduced OBDD**. -/
theorem rawSymmetryBasisReduced_isListBasis {n m : ℕ} (B : OBDD n m) (hR : B.IsReduced) :
    IsListBasis n (rawSymmetryBasisReduced n B.rawNodes B.rawOutputs)
      (symmetrySubspace B.eval) := by
  have hdp := rawSymmetryDP_inv B hR
  obtain ⟨_, _, _, _, _, hbas, _⟩ := hdp
  unfold rawSymmetryBasisReduced
  set bases := (rawSymmetryDP n B.rawNodes).1
  have hfold : ∀ (l : List (Fin m)) (acc : List (List Bool))
      (V : Submodule (ZMod 2) (Fin n → ZMod 2)),
      IsListBasis n acc V →
      IsListBasis n
        ((l.map fun o => encodeRef (B.outputs o)).foldl
          (fun a r => gf2InterBasis n a (bases.getD r [])) acc)
        (V ⊓ ⨅ o ∈ l, symmetrySubspace (fun x => B.evalNode x (B.outputs o))) := by
    intro l
    induction l with
    | nil =>
      intro acc V hacc
      simpa using hacc
    | cons o os ih =>
      intro acc V hacc
      simp only [List.map_cons, List.foldl_cons]
      have hnext : IsListBasis n
          (gf2InterBasis n acc (bases.getD (encodeRef (B.outputs o)) []))
          (V ⊓ symmetrySubspace (fun x => B.evalNode x (B.outputs o))) := by
        have ho := hbas (B.outputs o) (Nat.zero_le _)
        rw [← hacc.2.2, ← ho.2.2]
        exact gf2InterBasis_isListBasis n _ _
      have hres := ih _ _ hnext
      have hsubEq : (V ⊓ symmetrySubspace (fun x => B.evalNode x (B.outputs o))) ⊓
          (⨅ o' ∈ os, symmetrySubspace (fun x => B.evalNode x (B.outputs o'))) =
          V ⊓ ⨅ o' ∈ (o :: os), symmetrySubspace (fun x => B.evalNode x (B.outputs o')) := by
        ext s
        simp only [Submodule.mem_inf, Submodule.mem_iInf, List.mem_cons]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, fun o' ho' => ho'.elim (fun he => he ▸ h2) (h3 o')⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, h2 o (Or.inl rfl)⟩, fun o' ho' => h2 o' (Or.inr ho')⟩
      rwa [hsubEq] at hres
  have hmain := hfold (List.finRange m) (BitString.listSingles n) ⊤ (isListBasis_listSingles n)
  rw [show ((List.finRange m).map fun o => encodeRef (B.outputs o)) = B.rawOutputs from rfl]
    at hmain
  have hsub : (⊤ ⊓ ⨅ o ∈ List.finRange m,
      symmetrySubspace (fun x => B.evalNode x (B.outputs o))) =
      symmetrySubspace B.eval := by
    rw [top_inf_eq, symmetrySubspace_pi]
    ext s
    simp [List.mem_finRange, OBDD.eval_apply]
  rwa [hsub] at hmain

/-! ### Theorem 3 (`simonarx.tex:324-360`) and corollaries -/

/-- **Theorem 3 (`simonarx.tex:324-327`)**: For any ordered BDD `B : OBDD n m` (reduced or
unreduced, with respect to `Fin n` ordered by `<`), `B.symmetryBasis` is a linearly independent
basis of the symmetry subspace `V(B.eval) ⊆ 𝔽₂^n`. -/
theorem OBDD.symmetryBasis_isListBasis {n m : ℕ} (B : OBDD n m) :
    IsListBasis n B.symmetryBasis (symmetrySubspace B.eval) := by
  unfold OBDD.symmetryBasis rawSymmetryBasis
  dsimp only
  rw [← B.rawNodes_reduce, ← B.rawOutputs_reduce, ← B.eval_reduce]
  exact rawSymmetryBasisReduced_isListBasis B.reduce B.reduce_isReduced

/-- Decision corollary of Theorem 3: `B.eval` admits a nonzero symmetry vector if and only if
`B.symmetryBasis` is nonempty. -/
theorem OBDD.symmetryBasis_nonempty_iff {n m : ℕ} (B : OBDD n m) :
    (∃ s : BitString n, s ≠ 0 ∧ s ∈ symmetrySet B.eval) ↔ B.symmetryBasis ≠ [] := by
  have hb := B.symmetryBasis_isListBasis
  rw [exists_ne_zero_mem_symmetrySet_iff, ne_eq, finrank_eq_zero_iff, ← ne_eq, ← hb.2.2]
  constructor
  · intro hne hnil
    apply hne
    rw [hnil, listSpan_nil]
  · intro hne hbot
    have h0 : B.symmetryBasis.length = 0 := by
      by_contra hpos
      have hlt : 0 < B.symmetryBasis.length := Nat.pos_of_ne_zero hpos
      have hmem : listToZMod2 n B.symmetryBasis[0] ∈ listSpan n B.symmetryBasis :=
        listToZMod2_mem_listSpan_of_mem (List.getElem_mem hlt)
      rw [hbot, Submodule.mem_bot] at hmem
      have hzero := hb.2.1.ne_zero ⟨0, hlt⟩
      exact hzero hmem
    exact hne (List.eq_nil_of_length_eq_zero h0)

/-- **Arbitrary `LinearOrder` corollary of Theorem 3 (`simonarx.tex:325`)**: Given any finite
linearly ordered set of variables `(ι, <)` with `|ι| = n`, ordering `ι` via the canonical order
isomorphism `e : Fin n ≃o ι` transfers Theorem 3 verbatim to `(ι → Bool) → BitString m`. -/
theorem symmetryBasis_of_linearOrder {ι : Type*} [Fintype ι] [LinearOrder ι] {n m : ℕ}
    (hcard : Fintype.card ι = n) (B : OBDD n m) :
    let e := Fintype.orderIsoFinOfCardEq ι hcard
    IsListBasis n B.symmetryBasis
      (symmetrySubspace (fun x : BitString n => B.eval x)) ∧
    ∀ s : BitString n, s ∈ symmetrySet B.eval ↔
      ∀ x : ι → Bool, B.eval (fun i => x (e i)) =
        B.eval (fun i => xor (x (e i)) (s i)) := by
  refine ⟨B.symmetryBasis_isListBasis, fun s => ?_⟩
  rw [mem_symmetrySet_iff]
  constructor
  · intro hs x
    have h1 := hs (fun i => x (Fintype.orderIsoFinOfCardEq ι hcard i))
    have hsum : (fun i => x (Fintype.orderIsoFinOfCardEq ι hcard i)) + s =
        fun i => xor (x (Fintype.orderIsoFinOfCardEq ι hcard i)) (s i) := by
      funext i; simp [Pi.add_apply, Bool.add_eq_xor]
    rw [hsum] at h1
    exact h1.symm
  · intro hs x
    have h1 := hs (fun j => x ((Fintype.orderIsoFinOfCardEq ι hcard).symm j))
    have hsum : (fun i => x ((Fintype.orderIsoFinOfCardEq ι hcard).symm
          (Fintype.orderIsoFinOfCardEq ι hcard i))) + s =
        fun i => xor (x ((Fintype.orderIsoFinOfCardEq ι hcard).symm
          (Fintype.orderIsoFinOfCardEq ι hcard i))) (s i) := by
      funext i; simp [Pi.add_apply, Bool.add_eq_xor]
    simp only [OrderIso.symm_apply_apply] at h1
    have hsum' : x + s = fun i => xor (x i) (s i) := by
      funext i; simp [Pi.add_apply, Bool.add_eq_xor]
    rw [hsum']
    exact h1.symm

/-! ### Worked examples from Section 4 (`simonarx.tex:265-283, 364-404`) -/

/-- Zantema's worked ROBDD example on `p < q < r` (`simonarx.tex:265-283, 364-404`):
5 internal nodes `0 = p`, `1 = q1`, `2 = q2`, `3 = r1`, `4 = r2` with `p(q1, q2)`, `q1(r1, 0)`,
`q2(r2, 0)`, `r1(0, 1)`, `r2(1, 0)`. -/
def zantemaExampleOBDD : OBDD 3 1 where
  size := 5
  var
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
    | ⟨4, _⟩ => ⟨2, by omega⟩
  hi
    | ⟨0, _⟩ => .node ⟨1, by omega⟩
    | ⟨1, _⟩ => .node ⟨3, by omega⟩
    | ⟨2, _⟩ => .node ⟨4, by omega⟩
    | ⟨3, _⟩ => .leaf false
    | ⟨4, _⟩ => .leaf true
  lo
    | ⟨0, _⟩ => .node ⟨2, by omega⟩
    | ⟨1, _⟩ => .leaf false
    | ⟨2, _⟩ => .leaf false
    | ⟨3, _⟩ => .leaf true
    | ⟨4, _⟩ => .leaf false
  outputs := fun _ => .node ⟨0, by omega⟩
  hi_lt := by
    intro i j h
    fin_cases i <;> cases h <;> decide
  lo_lt := by
    intro i j h
    fin_cases i <;> cases h; decide

/-- Verification of Zantema's worked example (`simonarx.tex:402-404`): the symmetry basis is the
singleton `[[true, false, true]]`, representing the unique nonzero symmetry `(1, 0, 1)`. -/
theorem zantemaExampleOBDD_symmetryBasis :
    zantemaExampleOBDD.symmetryBasis = [[true, false, true]] := by
  decide

/-- Skipped-variable ROBDD example `f(p_0, p_1, p_2) = (p_0 ↔ p_2)` skipping `p_1`, witnessing
that `V(f) = span {(0, 1, 0), (1, 0, 1)}` has dimension `2` (`OBDD.symmetryBasis` handles
skipped variables directly in ambient dimension `n`). -/
def skippedVarExampleOBDD : OBDD 3 1 where
  size := 3
  var
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨2, by omega⟩
  hi
    | ⟨0, _⟩ => .node ⟨1, by omega⟩
    | ⟨1, _⟩ => .leaf true
    | ⟨2, _⟩ => .leaf false
  lo
    | ⟨0, _⟩ => .node ⟨2, by omega⟩
    | ⟨1, _⟩ => .leaf false
    | ⟨2, _⟩ => .leaf true
  outputs := fun _ => .node ⟨0, by omega⟩
  hi_lt := by
    intro i j h
    fin_cases i <;> cases h; decide
  lo_lt := by
    intro i j h
    fin_cases i <;> cases h; decide

/-- Verification of the skipped-variable ROBDD example: `skippedVarExampleOBDD` is reduced and
its computed symmetry basis has length `2` (spanning the 2-dimensional subspace
`{(0,0,0), (0,1,0), (1,0,1), (1,1,1)}`). -/
theorem skippedVarExampleOBDD_basis :
    skippedVarExampleOBDD.IsReduced ∧
    skippedVarExampleOBDD.symmetryBasis.length = 2 ∧
    IsListBasis 3 skippedVarExampleOBDD.symmetryBasis
      (symmetrySubspace skippedVarExampleOBDD.eval) := by
  refine ⟨?_, by decide, skippedVarExampleOBDD.symmetryBasis_isListBasis⟩
  intro u v huv
  have hfun : ∀ x, skippedVarExampleOBDD.evalNode x u = skippedVarExampleOBDD.evalNode x v :=
    fun x => congrFun huv x
  cases u with
  | leaf b₁ =>
    cases v with
    | leaf b₂ =>
      have h := hfun (fun _ => false)
      simp only [OBDD.evalNode_leaf] at h
      rw [h]
    | node j =>
      fin_cases j
      · have h0 := hfun (fun _ => false); have h1 := hfun (fun k => k.val == 0)
        cases b₁ <;> simp only [skippedVarExampleOBDD, OBDD.evalNode_node,
          OBDD.evalNode_leaf] at h0 h1 <;> simp at h0 h1
      · have h0 := hfun (fun _ => false); have h1 := hfun (fun k => k.val == 2)
        cases b₁ <;> simp only [skippedVarExampleOBDD, OBDD.evalNode_node,
          OBDD.evalNode_leaf] at h0 h1 <;> simp at h0 h1
      · have h0 := hfun (fun _ => false); have h1 := hfun (fun k => k.val == 2)
        cases b₁ <;> simp only [skippedVarExampleOBDD, OBDD.evalNode_node,
          OBDD.evalNode_leaf] at h0 h1 <;> simp at h0 h1
  | node i =>
    cases v with
    | leaf b₂ =>
      fin_cases i
      · have h0 := hfun (fun _ => false); have h1 := hfun (fun k => k.val == 0)
        cases b₂ <;> simp only [skippedVarExampleOBDD, OBDD.evalNode_node,
          OBDD.evalNode_leaf] at h0 h1 <;> simp at h0 h1
      · have h0 := hfun (fun _ => false); have h1 := hfun (fun k => k.val == 2)
        cases b₂ <;> simp only [skippedVarExampleOBDD, OBDD.evalNode_node,
          OBDD.evalNode_leaf] at h0 h1 <;> simp at h0 h1
      · have h0 := hfun (fun _ => false); have h1 := hfun (fun k => k.val == 2)
        cases b₂ <;> simp only [skippedVarExampleOBDD, OBDD.evalNode_node,
          OBDD.evalNode_leaf] at h0 h1 <;> simp at h0 h1
    | node j =>
      fin_cases i <;> fin_cases j
      · rfl
      · have h0 := hfun (fun _ => false)
        simp only [skippedVarExampleOBDD, OBDD.evalNode_node, OBDD.evalNode_leaf] at h0
        simp at h0
      · have h1 := hfun (fun k => k.val == 0)
        simp only [skippedVarExampleOBDD, OBDD.evalNode_node, OBDD.evalNode_leaf] at h1
        simp at h1
      · have h0 := hfun (fun _ => false)
        simp only [skippedVarExampleOBDD, OBDD.evalNode_node, OBDD.evalNode_leaf] at h0
        simp at h0
      · rfl
      · have h0 := hfun (fun _ => false)
        simp only [skippedVarExampleOBDD, OBDD.evalNode_node, OBDD.evalNode_leaf] at h0
        simp at h0
      · have h1 := hfun (fun k => k.val == 0)
        simp only [skippedVarExampleOBDD, OBDD.evalNode_node, OBDD.evalNode_leaf] at h1
        simp at h1
      · have h0 := hfun (fun _ => false)
        simp only [skippedVarExampleOBDD, OBDD.evalNode_node, OBDD.evalNode_leaf] at h0
        simp at h0
      · rfl

end Papers.arxiv_2211_01776
