module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mueller Graf, Daniel Lemire, "Binary
   Fuse Filters: Fast and Smaller Than Xor Filters", arXiv:2201.01174,
   https://arxiv.org/abs/2201.01174, DOI: https://doi.org/10.1145/3510449. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Probability.BitString.LinearHash
public import Papers.arxiv_2201_01174.Parameters
public import Papers.arxiv_2201_01174.Probability
import Mathlib.Tactic.NormNum

/-!
# Binary Fuse Filters: Concrete Non-Degenerate Witnesses and Sharpness Results

This module provides unconditional, concrete, non-degenerate witnesses inhabiting the main
predicates and theorems of the formalization on intended-domain objects (all verified under
standard Lean axioms without `native_decide`):

* `witness3_peelable_and_sound`: a multi-segment 3-wise binary fuse filter (`segmentCount = 4`,
  `segmentLength = 2`, `8`-bit keys and `8`-bit fingerprints) on `5` keys whose peeling cascades
  across four rounds from a single initial degree-1 slot, confirming `IsPeelable`, zero false
  negatives, rejection of an absent key, counter-and-XOR-mask peeling equivalence, and exact
  false-positive probability `1 / 256` under uniform fingerprints.
* `witness4_peelable_and_sound`: a multi-segment 4-wise binary fuse filter (`segmentCount = 5`,
  `segmentLength = 2`) on `4` keys whose peeling cascades from a single degree-1 slot, confirming
  4-wise Algorithm 1 soundness.
* `witness3_twoCore_unpeelable`: a 4-key 3-wise instance with pairwise distinct hyperedges where
  every incident array slot has degree `2`, proving `IsTwoCore`, `¬ IsPeelable`, and
  `buildFilter = none` (sharpness of the peelability condition).
* `witness_twoUniversal_linearHash_fp_one`: an explicit 2-universal linear hash family (reusing
  `Cslib.BitString.LinearHash.isTwoUniversal`) on a peelable 3-wise binary fuse filter whose
  false-positive probability at an absent key `0#8` is `1 > 1 / 256`, establishing sharpness of
  the conditional-uniformity hypothesis in `falsePositive_prob_of_cond_le` relative to bare
  Carter–Wegman 2-universality (`main.tex`, line 176).
-/

public section

namespace Papers.arxiv_2201_01174

open scoped ENNReal

/-! ### 1. Concrete 3-Wise Binary Fuse Filter Witness (Multi-Segment, Cascading Peeling) -/

/-- Multi-segment 3-wise configuration (`arity = 3`, `segmentLength = 2`, `segmentCount = 4`,
`arrayLength = 8`, `startSegmentCount = 2`). -/
@[expose] def cfg3Witness : FuseConfig where
  arity := 3
  segmentLog := 1
  segmentCount := 4
  arity_pos := by omega
  arity_le_segmentCount := by omega

/-- Consecutive-segment 3-wise hash function on `BitVec 8` producing a 4-round cascading peel on
`{1#8, 2#8, 3#8, 4#8, 5#8}`. -/
@[expose] def hash3Witness : FuseHash cfg3Witness (BitVec 8) where
  startSeg x :=
    if x = 3#8 ∨ x = 4#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  offset j x :=
    match j.val with
    | 0 => if x = 3#8 ∨ x = 5#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    | 1 => if x = 2#8 ∨ x = 4#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    | _ => if x = 5#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Non-degenerate 5-key set for the 3-wise witness. -/
@[expose] def keys3WitnessList : List (BitVec 8) :=
  [1#8, 2#8, 3#8, 4#8, 5#8]

/-- Non-degenerate 5-key finite set `{1#8, 2#8, 3#8, 4#8, 5#8}`. -/
@[expose] def keys3Witness : Finset (BitVec 8) :=
  keys3WitnessList.toFinset

/-- Sample 8-bit fingerprint function for the 3-wise witness. -/
@[expose] def fp3Witness (x : BitVec 8) : BitVec 8 :=
  x ^^^ 0xA5#8

/-- Explicit 4-round cascading peeling order for `keys3Witness` under `hash3Witness`:
`5#8 @ slot 1`, then `4#8 @ slot 5`, then `1#8 @ slot 2`, then `3#8 @ slot 6`, then `2#8 @ 0`. -/
@[expose] def order3Witness : List (BitVec 8 × Fin cfg3Witness.arrayLength) :=
  [(5#8, ⟨1, by decide⟩), (4#8, ⟨5, by decide⟩), (1#8, ⟨2, by decide⟩),
   (3#8, ⟨6, by decide⟩), (2#8, ⟨0, by decide⟩)]

/-- `order3Witness` is a valid peeling order for `keys3Witness` under `hash3Witness`. -/
theorem order3Witness_isPeelingOrder :
    IsPeelingOrder hash3Witness keys3Witness order3Witness := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · ext x
    simp [order3Witness, keys3Witness, keys3WitnessList]
    tauto
  · intro p hp
    simp only [order3Witness, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by decide⟩, by decide⟩
    · exact ⟨⟨1, by decide⟩, by decide⟩
    · exact ⟨⟨1, by decide⟩, by decide⟩
    · exact ⟨⟨2, by decide⟩, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide⟩
  · simp only [order3Witness, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, and_true, forall_eq_or_imp, forall_eq]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ ↦ trivial⟩ <;>
      (intro j; fin_cases j <;> decide)

/-- **Concrete 3-Wise Joint Non-Vacuity Theorem**: on `cfg3Witness`, `hash3Witness`,
`keys3Witness` (5 keys across 4 segments), and `fp3Witness`:
1. `keys3Witness` is peelable (`IsPeelable`);
2. `buildFilter` succeeds and produces a filter `bf` with zero false negatives on all 5 keys;
3. `bf` rejects the absent key `6#8 ∉ keys3Witness`;
4. `peelWithXorSlots` returns the exact same stack as `peel`;
5. Under uniform 8-bit fingerprints, the false-positive probability at `6#8` is `1 / 256`. -/
theorem witness3_peelable_and_sound :
    IsPeelable hash3Witness keys3Witness ∧
      (∃ bf : BinaryFuseFilter cfg3Witness (BitVec 8) 8,
        buildFilter hash3Witness fp3Witness keys3Witness = some bf ∧
        (∀ x ∈ keys3Witness, bf.eval x = fp3Witness x ∧ bf.query x = true) ∧
        bf.query 6#8 = false) ∧
      peelWithXorSlots hash3Witness keys3WitnessList = (peel hash3Witness keys3Witness).2 ∧
      (Cslib.Probability.PMF.uniformOfFintype (BitVec 8 → BitVec 8)).toOuterMeasure
        {F : BitVec 8 → BitVec 8 | queryBuilt hash3Witness F keys3Witness 6#8 = true} =
          (2 ^ 8 : ℝ≥0∞)⁻¹ := by
  have hpeel : IsPeelable hash3Witness keys3Witness :=
    isPeelable_of_isPeelingOrder order3Witness_isPeelingOrder
  have hsome : (buildFilter hash3Witness fp3Witness keys3Witness).isSome :=
    (buildFilter_isSome_iff hash3Witness fp3Witness keys3Witness).mpr hpeel
  obtain ⟨bf, hbf⟩ := Option.isSome_iff_exists.mp hsome
  have h6not : (6#8 : BitVec 8) ∉ keys3Witness := by decide
  have h6false : bf.query 6#8 = false := by
    -- Compute `bf` via `buildFilter`: `6#8` maps to `{0, 2, 4}` just like `1#8`, so
    -- `bf.eval 6#8 = bf.eval 1#8 = fp3Witness 1#8 ≠ fp3Witness 6#8`.
    have hlocEq : ∀ j : Fin cfg3Witness.arity,
        hash3Witness.loc j 6#8 = hash3Witness.loc j 1#8 := by decide
    have hevalEq : bf.eval 6#8 = bf.eval 1#8 := by
      have hhb : bf.hash = hash3Witness := buildFilter_hash_eq hbf
      rw [BinaryFuseFilter.eval_eq_xorAt, BinaryFuseFilter.eval_eq_xorAt, hhb]
      exact xorAt_eq_of_loc_eq bf.table hlocEq
    have h1 : bf.eval 1#8 = fp3Witness 1#8 :=
      (buildFilter_no_false_negatives hbf (by decide : (1#8 : BitVec 8) ∈ keys3Witness)).1
    have hfpEq : bf.fingerprint = fp3Witness := buildFilter_fingerprint_eq hbf
    have hne : fp3Witness 1#8 ≠ fp3Witness 6#8 := by decide
    rw [Bool.eq_false_iff]
    intro htrue
    have heq := (BinaryFuseFilter.query_eq_true_iff bf 6#8).mp htrue
    rw [hevalEq, h1, hfpEq] at heq
    exact hne heq
  refine ⟨hpeel, ⟨bf, hbf, fun x hx ↦ buildFilter_no_false_negatives hbf hx, h6false⟩, ?_, ?_⟩
  · exact peelWithXorSlots_eq_peel hash3Witness (by decide : keys3WitnessList.Nodup)
  · exact falsePositive_prob_uniform hash3Witness hpeel h6not

/-! ### 2. Concrete 4-Wise Binary Fuse Filter Witness -/

/-- Multi-segment 4-wise configuration (`arity = 4`, `segmentLength = 2`, `segmentCount = 5`,
`arrayLength = 10`, `startSegmentCount = 2`). -/
@[expose] def cfg4Witness : FuseConfig where
  arity := 4
  segmentLog := 1
  segmentCount := 5
  arity_pos := by omega
  arity_le_segmentCount := by omega

/-- Consecutive-segment 4-wise hash function on `BitVec 8` producing a cascading peel on
`{1#8, 2#8, 3#8, 4#8}`. -/
@[expose] def hash4Witness : FuseHash cfg4Witness (BitVec 8) where
  startSeg x :=
    if x = 3#8 ∨ x = 4#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  offset j x :=
    match j.val with
    | 0 => if x = 3#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    | 1 => if x = 2#8 ∨ x = 4#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    | 2 => if x = 3#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    | _ => if x = 2#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Non-degenerate 4-key finite set `{1#8, 2#8, 3#8, 4#8}` for the 4-wise witness. -/
@[expose] def keys4Witness : Finset (BitVec 8) :=
  {1#8, 2#8, 3#8, 4#8}

/-- Explicit 3-round cascading peeling order for `keys4Witness` under `hash4Witness`. -/
@[expose] def order4Witness : List (BitVec 8 × Fin cfg4Witness.arrayLength) :=
  [(4#8, ⟨5, by decide⟩), (3#8, ⟨8, by decide⟩), (1#8, ⟨2, by decide⟩), (2#8, ⟨0, by decide⟩)]

/-- `order4Witness` is a valid peeling order for `keys4Witness` under `hash4Witness`. -/
theorem order4Witness_isPeelingOrder :
    IsPeelingOrder hash4Witness keys4Witness order4Witness := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · ext x
    simp [order4Witness, keys4Witness]
    tauto
  · intro p hp
    simp only [order4Witness, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨⟨1, by decide⟩, by decide⟩
    · exact ⟨⟨3, by decide⟩, by decide⟩
    · exact ⟨⟨1, by decide⟩, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide⟩
  · simp only [order4Witness, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, and_true, forall_eq_or_imp, forall_eq]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ ↦ trivial⟩ <;>
      (intro j; fin_cases j <;> decide)

/-- **Concrete 4-Wise Joint Non-Vacuity Theorem**: on `cfg4Witness`, `hash4Witness`, and
`keys4Witness`, Algorithm 1 succeeds and produces a 4-wise binary fuse filter satisfying the
4-way XOR identity `H[h₀(x)] ^^^ H[h₁(x)] ^^^ H[h₂(x)] ^^^ H[h₃(x)] = F x` for all `x ∈ S`. -/
theorem witness4_peelable_and_sound :
    IsPeelable hash4Witness keys4Witness ∧
      ∃ bf : BinaryFuseFilter cfg4Witness (BitVec 8) 8,
        buildFilter hash4Witness fp3Witness keys4Witness = some bf ∧
        ∀ x ∈ keys4Witness,
          bf.table (bf.hash.loc ⟨0, by decide⟩ x) ^^^
          bf.table (bf.hash.loc ⟨1, by decide⟩ x) ^^^
          bf.table (bf.hash.loc ⟨2, by decide⟩ x) ^^^
          bf.table (bf.hash.loc ⟨3, by decide⟩ x) = fp3Witness x := by
  have hpeel : IsPeelable hash4Witness keys4Witness :=
    isPeelable_of_isPeelingOrder order4Witness_isPeelingOrder
  have hsome : (buildFilter hash4Witness fp3Witness keys4Witness).isSome :=
    (buildFilter_isSome_iff hash4Witness fp3Witness keys4Witness).mpr hpeel
  obtain ⟨bf, hbf⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨hpeel, bf, hbf, fun x hx ↦ ?_⟩
  exact buildFilter_four_wise_sound rfl hbf hx

/-! ### 3. Concrete Nonempty 2-Core Sharpness Witness (Unpeelable 4-Key Hypergraph) -/

/-- 3-wise hash function on `cfg3Witness` assigning four keys to four pairwise distinct triples
`{0,2,4}`, `{0,3,5}`, `{1,2,5}`, `{1,3,4}` so that every incident slot has degree exactly `2`. -/
@[expose] def hash3TwoCore : FuseHash cfg3Witness (BitVec 8) where
  startSeg _ := ⟨0, by decide⟩
  offset j x :=
    match j.val with
    | 0 => if x = 3#8 ∨ x = 4#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    | 1 => if x = 2#8 ∨ x = 4#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    | _ => if x = 2#8 ∨ x = 3#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- The 4-key set `{1#8, 2#8, 3#8, 4#8}` forming a 2-regular 3-uniform hypergraph under
`hash3TwoCore`. -/
@[expose] def keysTwoCore : Finset (BitVec 8) :=
  {1#8, 2#8, 3#8, 4#8}

/-- **Sharpness Witness for Peelability**: `keysTwoCore` under `hash3TwoCore` is a nonempty
2-core with pairwise distinct key triples, so `¬ IsPeelable` and `buildFilter` returns `none`. -/
theorem witness3_twoCore_unpeelable (F : BitVec 8 → BitVec 8) :
    IsTwoCore hash3TwoCore keysTwoCore ∧
      ¬ IsPeelable hash3TwoCore keysTwoCore ∧
      buildFilter hash3TwoCore F keysTwoCore = none := by
  have hcore : IsTwoCore hash3TwoCore keysTwoCore :=
    isTwoCore_mk (by decide) (by decide)
  have hnotPeel : ¬ IsPeelable hash3TwoCore keysTwoCore := by
    intro hp
    exact hp.not_isTwoCore (Finset.Subset.refl _) hcore
  have hnone : buildFilter hash3TwoCore F keysTwoCore = none := by
    cases hopt : buildFilter hash3TwoCore F keysTwoCore with
    | none => rfl
    | some bf =>
      exfalso
      exact hnotPeel ((buildFilter_isSome_iff hash3TwoCore F keysTwoCore).mp (by simp [hopt]))
  exact ⟨hcore, hnotPeel, hnone⟩

/-! ### 4. Sharpness Witness: Linear 2-Universal Family Has FP Probability `1` at `0#8` -/

/-- Hash function sending key `1#8` to slots `{0, 2, 4}` and key `0#8` to disjoint slots
`{1, 3, 5}` in `cfg3Witness`. -/
@[expose] def hash3DisjointZero : FuseHash cfg3Witness (BitVec 8) where
  startSeg _ := ⟨0, by decide⟩
  offset _ x := if x = 0#8 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Linear 2-universal fingerprint family on `BitVec 8` obtained by conjugating
`Cslib.BitString.LinearHash.hash` via `Cslib.BitString.equivBitVec`. -/
@[expose] def linearBitVecHash (rows : Fin 8 → Cslib.BitString 8) (x : BitVec 8) : BitVec 8 :=
  Cslib.BitString.equivBitVec
    (Cslib.BitString.LinearHash.hash rows (Cslib.BitString.equivBitVec.symm x))

/-- `linearBitVecHash` is Carter–Wegman 2-universal (`Cslib.Probability.IsTwoUniversal`) under the
uniform matrix seed distribution (directly from `Cslib.BitString.LinearHash.isTwoUniversal`). -/
theorem linearBitVecHash_isTwoUniversal :
    Cslib.Probability.IsTwoUniversal
      (Cslib.Probability.PMF.uniformOfFintype (Fin 8 → Cslib.BitString 8))
      linearBitVecHash := by
  have hlin := Cslib.BitString.LinearHash.isTwoUniversal 8 8
  intro x y hxy
  have hxy' : Cslib.BitString.equivBitVec.symm x ≠ Cslib.BitString.equivBitVec.symm y :=
    fun hEq ↦ hxy (Cslib.BitString.equivBitVec.symm.injective hEq)
  have hbound := hlin _ _ hxy'
  have hset : {rows : Fin 8 → Cslib.BitString 8 |
        linearBitVecHash rows x = linearBitVecHash rows y} =
      {rows : Fin 8 → Cslib.BitString 8 |
        Cslib.BitString.LinearHash.hash rows (Cslib.BitString.equivBitVec.symm x) =
        Cslib.BitString.LinearHash.hash rows (Cslib.BitString.equivBitVec.symm y)} := by
    ext rows
    simp only [Set.mem_ofPred_eq, linearBitVecHash]
    exact Cslib.BitString.equivBitVec.injective.eq_iff
  have hcard : Fintype.card (BitVec 8) = Fintype.card (Cslib.BitString 8) :=
    (Fintype.card_congr Cslib.BitString.equivBitVec).symm
  rw [hset, hcard]
  exact hbound

/-- **Sharpness Witness for `main.tex`, line 176 (2-Universality vs. Conditional Uniformity)**:
`linearBitVecHash` is a genuine 2-universal family (`IsTwoUniversal`), and `{1#8}` is peelable
under `hash3DisjointZero`, yet for the absent key `0#8 ∉ {1#8}` every seed causes a false
positive (`eval = 0#8 = linearBitVecHash rows 0#8`), so the false-positive probability is `1`
(strictly exceeding `1 / 2 ^ 8`). -/
theorem witness_twoUniversal_linearHash_fp_one :
    Cslib.Probability.IsTwoUniversal
        (Cslib.Probability.PMF.uniformOfFintype (Fin 8 → Cslib.BitString 8))
        linearBitVecHash ∧
      IsPeelable hash3DisjointZero ({1#8} : Finset (BitVec 8)) ∧
      (0#8 : BitVec 8) ∉ ({1#8} : Finset (BitVec 8)) ∧
      (Cslib.Probability.PMF.uniformOfFintype (Fin 8 → Cslib.BitString 8)).toOuterMeasure
        {rows | queryBuilt hash3DisjointZero (linearBitVecHash rows) {1#8} 0#8 = true} = 1 := by
  have hpeel : IsPeelable hash3DisjointZero ({1#8} : Finset (BitVec 8)) := by
    refine isPeelable_of_isPeelingOrder (order := [(1#8, ⟨0, by decide⟩)]) ?_
    refine ⟨by simp, by ext x; simp, ?_, by simp⟩
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨⟨0, by decide⟩, by decide⟩
  have h0not : (0#8 : BitVec 8) ∉ ({1#8} : Finset (BitVec 8)) := by decide
  have hall : ∀ rows : Fin 8 → Cslib.BitString 8,
      queryBuilt hash3DisjointZero (linearBitVecHash rows) {1#8} 0#8 = true := by
    intro rows
    rw [queryBuilt_eq_true_iff hpeel]
    have hzeroHash : linearBitVecHash rows 0#8 = 0#8 := by
      dsimp only [linearBitVecHash]
      rw [Cslib.BitString.equivBitVec_symm_zero]
      have hlin0 : Cslib.BitString.LinearHash.hash rows (0 : Cslib.BitString 8) = 0 := by
        funext i
        simp [Cslib.BitString.LinearHash.hash]
      rw [hlin0, Cslib.BitString.equivBitVec_zero]
    -- Every primary location in `(peel hash3DisjointZero {1#8}).2` belongs to `locSet 1#8`,
    -- which is disjoint from `locSet 0#8`, so all 3 table entries read by `0#8` remain `0#8`.
    have hlen : (peel hash3DisjointZero ({1#8} : Finset (BitVec 8))).2.length =
        ({1#8} : Finset (BitVec 8)).card := (peel_succeeds_iff _ _).1.mpr hpeel
    have ho := isPeelingOrder_reverse_of_peel_length hash3DisjointZero {1#8} hlen
    have htabZero : ∀ j : Fin cfg3Witness.arity,
        assignTable hash3DisjointZero (linearBitVecHash rows)
          (peel hash3DisjointZero {1#8}).2 (hash3DisjointZero.loc j 0#8) = 0#8 := by
      intro j
      apply assignTable_zero_of_notMem ho
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hpLoc⟩ := hmem
      have hpKey : p.1 = 1#8 := Finset.mem_singleton.mp (peel_keys_mem hash3DisjointZero hpeel hp)
      obtain ⟨j₁, hj₁⟩ := ho.primary_mem p (List.mem_reverse.mpr hp)
      rw [hpKey, hpLoc] at hj₁
      have hne : ∀ a b : Fin cfg3Witness.arity,
          hash3DisjointZero.loc a 1#8 ≠ hash3DisjointZero.loc b 0#8 := by decide
      exact hne j₁ j hj₁
    have hxor0 : xorAt hash3DisjointZero
        (assignTable hash3DisjointZero (linearBitVecHash rows) (peel hash3DisjointZero {1#8}).2)
        0#8 = 0#8 :=
      xorAt_eq_zero_of_forall_zero htabZero
    rw [hxor0, hzeroHash]
  refine ⟨linearBitVecHash_isTwoUniversal, hpeel, h0not, ?_⟩
  have huniv : {rows : Fin 8 → Cslib.BitString 8 |
      queryBuilt hash3DisjointZero (linearBitVecHash rows) {1#8} 0#8 = true} = Set.univ := by
    ext rows
    simp [hall rows]
  rw [huniv, PMF.toOuterMeasure_apply]
  simpa only [Set.indicator_univ] using
    (Cslib.Probability.PMF.uniformOfFintype (Fin 8 → Cslib.BitString 8)).tsum_coe

end Papers.arxiv_2201_01174
