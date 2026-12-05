module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Illanes, Benjamin Vejnar, "The
   hyperspace of non-blockers of singletons, all the possible examples", arXiv:2212.07077,
   https://arxiv.org/abs/2212.07077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07077.ChainGeometry
public import Papers.arxiv_2212_07077.DenseChain
public import Papers.arxiv_2212_07077.HyperspaceNonBlockers

import Mathlib.Data.Nat.Pairing

/-!
# The Chain-Attached Compactum `ChainSpace`: Definition and Subspaces

This module defines the continuum `ChainSpace e he he0` over a zero-slice Hilbert cube embedding
`e : Z → HilbertCube` by attaching countably many one-ended pseudo-arc chains $A_{C_k}$ and
two-ended pseudo-arc chains $B_{U, V}$ inside `Ambient`:

1. **Sequence selection and chain indexing**: `chainCover`, `oneEndSeq`, `boxPosSeq`, `twoEndSeq`,
   disjoint chain index encodings `evenChainIdx` and `oddChainIdx`, and zero-slice avoidance
   witnesses (`hilbertCubeOne_notMem_range`, `exists_mem_closure_cubeBox_notMem_range`).
2. **Closed subset `chainSpaceSet` and compactum `ChainSpace`**: proof that `chainSpaceSet` is
   closed in `Ambient` (`isClosed_chainSpaceSet`), the subtype `ChainSpace e he he0`, and canonical
   `CompactSpace`, `T2Space`, `SecondCountableTopology`, and `Nontrivial` instances.
3. **Base and chain subspaces**: the Hilbert cube slice `qSub` / `qBaseSub`, one-ended piece map
   `oneEndPieceMap` and chain `oneEndChainSub`, two-ended piece map `twoEndPieceMap`, chain
   `twoEndChainSub`, positive/negative half-rays `twoEndPosRaySub` / `twoEndNegRaySub`, and the
   partition theorem `mem_qBaseSub_or_exists_piece`.

## Main declarations

- `chainCover`, `chainCover_isContinuum`, `chainCover_iUnion`, `hilbertCubeOne_notMem_range`,
  `exists_mem_closure_cubeBox_notMem_range`.
- `boxPosSeq`, `twoEndSeq`, `evenChainIdx`, `oddChainIdx`, `oneEndSeq`.
- `chainSpaceSet`, `isClosed_chainSpaceSet`, `ChainSpace`, `instCompactSpaceChainSpace`,
  `instT2SpaceChainSpace`, `instSecondCountableTopologyChainSpace`, `instNontrivialChainSpace`.
- `qSub`, `qBaseSub`, `isEmbedding_qSub`, `isClosed_qBaseSub`.
- `oneEndPieceMap`, `isEmbedding_oneEndPieceMap`, `oneEndChainSub`,
  `oneEndChainSub_disjoint_qBaseSub`.
- `twoEndPieceMap`, `isEmbedding_twoEndPieceMap`, `twoEndChainSub`,
  `twoEndChainSub_disjoint_qBaseSub`, `twoEndPosRaySub`, `twoEndNegRaySub`,
  `mem_qBaseSub_or_exists_piece`.

## Source correspondence

- Specification file: `main.tex`
- Section 2 (Construction of the continuum $X$, copies $A_C$ and $B_{U,V}$, and compactness of $X$):
  `chainCover`, `chainSpaceSet`, `isClosed_chainSpaceSet`, `ChainSpace`,
  `instCompactSpaceChainSpace`, `qSub`, `oneEndPieceMap`, `oneEndChainSub`, `twoEndPieceMap`,
  `twoEndChainSub`, `twoEndPosRaySub`, `twoEndNegRaySub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07077

open Filter Set Topology TopologicalSpace

section ChainSequences

/-- Vanishing-step tail-dense sequence in `closure U.toSet` for a rational cube box `U`. -/
noncomputable def boxPosSeq (U : CubeBox) : ℕ → HilbertCube :=
  (exists_vanishingStep_dense_seq_hilbertCube U.isContinuum_closure_toSet).choose

/-- Every term of `boxPosSeq U` lies in `closure U.toSet`. -/
lemma boxPosSeq_mem (U : CubeBox) (n : ℕ) : boxPosSeq U n ∈ closure U.toSet :=
  (exists_vanishingStep_dense_seq_hilbertCube U.isContinuum_closure_toSet).choose_spec.1 n

/-- Coordinatewise consecutive differences of `boxPosSeq U` tend to `0`. -/
lemma boxPosSeq_step (U : CubeBox) (i : ℕ) :
    Tendsto (fun n : ℕ ↦ |(boxPosSeq U (n + 1) i : ℝ) - (boxPosSeq U n i : ℝ)|) atTop (𝓝 0) :=
  (exists_vanishingStep_dense_seq_hilbertCube U.isContinuum_closure_toSet).choose_spec.2.1 i

/-- Every tail `Set.Ici N` of `boxPosSeq U` is dense in `closure U.toSet`. -/
lemma boxPosSeq_dense (U : CubeBox) (N : ℕ) :
    closure U.toSet ⊆ closure (boxPosSeq U '' Set.Ici N) :=
  (exists_vanishingStep_dense_seq_hilbertCube U.isContinuum_closure_toSet).choose_spec.2.2 N

/-- Two-ended endpoint sequence in `HilbertCube` interpolating `boxPosSeq U` on `n ≥ 0` and
`boxPosSeq V` on `n < 0`. -/
noncomputable def twoEndSeq (U V : CubeBox) (n : ℤ) : HilbertCube :=
  if 0 ≤ n then boxPosSeq U n.toNat else boxPosSeq V (-n - 1).toNat

/-- Value of `twoEndSeq U V` at nonnegative integer indices. -/
@[simp]
lemma twoEndSeq_nonneg (U V : CubeBox) (n : ℕ) :
    twoEndSeq U V (n : ℤ) = boxPosSeq U n := by
  simp [twoEndSeq]

/-- Value of `twoEndSeq U V` at negative integer indices `-(k : ℤ) - 1`. -/
@[simp]
lemma twoEndSeq_neg (U V : CubeBox) (k : ℕ) :
    twoEndSeq U V (-(k : ℤ) - 1) = boxPosSeq V k := by
  have hlt : ¬ (0 : ℤ) ≤ -(k : ℤ) - 1 := by omega
  simp only [twoEndSeq, hlt, ↓reduceIte]
  congr 1
  omega

/-- Even chain index `2 * k` assigned to the `k`-th one-ended chain `A_{C_k}`. -/
def evenChainIdx (k : ℕ) : ℕ :=
  2 * k

/-- Odd chain index `2 * Nat.pair (cubeBoxEncode U) (cubeBoxEncode V) + 1` assigned to the
two-ended chain `B_{U, V}`. -/
noncomputable def oddChainIdx (U V : CubeBox) : ℕ :=
  2 * Nat.pair (cubeBoxEncode U) (cubeBoxEncode V) + 1

/-- Injectivity of `evenChainIdx`. -/
lemma evenChainIdx_injective : Function.Injective evenChainIdx := by
  intro a b h
  dsimp only [evenChainIdx] at h
  omega

/-- Injectivity of `(U, V) ↦ oddChainIdx U V`. -/
lemma oddChainIdx_injective :
    Function.Injective (fun p : CubeBox × CubeBox ↦ oddChainIdx p.1 p.2) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  simp only [oddChainIdx, add_left_inj, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero,
    or_false, Nat.pair_eq_pair] at h
  exact Prod.ext (cubeBoxEncode.injective h.1) (cubeBoxEncode.injective h.2)

/-- Even and odd chain indices are always distinct. -/
lemma evenChainIdx_ne_oddChainIdx (k : ℕ) (U V : CubeBox) :
    evenChainIdx k ≠ oddChainIdx U V := by
  simp only [evenChainIdx, oddChainIdx]
  omega

/-- The countable family of continuum pieces covering `(range e)ᶜ` in `HilbertCube`. -/
noncomputable def chainCover {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    (e : Z → HilbertCube) (he : IsEmbedding e) (he0 : ∀ z : Z, e z 0 = 0) :
    ℕ → Set HilbertCube :=
  (exists_continuumPieces_compl_range e he he0).choose

/-- Each set `chainCover e he he0 k` is a continuum in `HilbertCube`. -/
theorem chainCover_isContinuum {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    (e : Z → HilbertCube) (he : IsEmbedding e) (he0 : ∀ z : Z, e z 0 = 0) (k : ℕ) :
    IsContinuum (chainCover e he he0 k) :=
  (exists_continuumPieces_compl_range e he he0).choose_spec.1 k

/-- The union of `chainCover e he he0` equals `(range e)ᶜ`. -/
theorem chainCover_iUnion {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    (e : Z → HilbertCube) (he : IsEmbedding e) (he0 : ∀ z : Z, e z 0 = 0) :
    (⋃ k : ℕ, chainCover e he he0 k) = (range e)ᶜ :=
  (exists_continuumPieces_compl_range e he he0).choose_spec.2

/-- Vanishing-step tail-dense sequence in `chainCover e he he0 k` indexed by `ℤ` (using
`n.toNat`). -/
noncomputable def oneEndSeq {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    (e : Z → HilbertCube) (he : IsEmbedding e) (he0 : ∀ z : Z, e z 0 = 0) (k : ℕ) (n : ℤ) :
    HilbertCube :=
  (exists_vanishingStep_dense_seq_hilbertCube (chainCover_isContinuum e he he0 k)).choose n.toNat

/-- Every term of `oneEndSeq e he he0 k` lies in `chainCover e he he0 k`. -/
lemma oneEndSeq_mem {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    (e : Z → HilbertCube) (he : IsEmbedding e) (he0 : ∀ z : Z, e z 0 = 0) (k : ℕ) (n : ℤ) :
    oneEndSeq e he he0 k n ∈ chainCover e he he0 k :=
  (exists_vanishingStep_dense_seq_hilbertCube
    (chainCover_isContinuum e he he0 k)).choose_spec.1 n.toNat

/-- Coordinatewise consecutive differences along nonnegative indices of `oneEndSeq` tend to
`0`. -/
lemma oneEndSeq_step {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    (e : Z → HilbertCube) (he : IsEmbedding e) (he0 : ∀ z : Z, e z 0 = 0) (k i : ℕ) :
    Tendsto
      (fun n : ℕ ↦ |(oneEndSeq e he he0 k ((n + 1 : ℕ) : ℤ) i : ℝ) -
        (oneEndSeq e he he0 k (n : ℤ) i : ℝ)|)
      atTop (𝓝 0) :=
  (exists_vanishingStep_dense_seq_hilbertCube
    (chainCover_isContinuum e he he0 k)).choose_spec.2.1 i

/-- Every tail `Set.Ici N` of `oneEndSeq e he he0 k` is dense in `chainCover e he he0 k`. -/
lemma oneEndSeq_dense {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    (e : Z → HilbertCube) (he : IsEmbedding e) (he0 : ∀ z : Z, e z 0 = 0) (k N : ℕ) :
    chainCover e he he0 k ⊆
      closure ((fun n : ℕ ↦ oneEndSeq e he he0 k (n : ℤ)) '' Set.Ici N) :=
  (exists_vanishingStep_dense_seq_hilbertCube
    (chainCover_isContinuum e he he0 k)).choose_spec.2.2 N

/-- Since `e` maps into the zero slice `{x | x 0 = 0}`, `hilbertCubeOne` always lies outside
`range e`. -/
theorem hilbertCubeOne_notMem_range {Z : Type*} (e : Z → HilbertCube)
    (he0 : ∀ z : Z, e z 0 = 0) : hilbertCubeOne ∉ range e := by
  rintro ⟨z, hz⟩
  have h0 : (hilbertCubeOne 0 : ℝ) = (e z 0 : ℝ) := congrArg (fun f ↦ (f 0 : ℝ)) hz.symm
  rw [coe_hilbertCubeOne_apply, he0 z, Set.Icc.coe_zero] at h0
  norm_num at h0

/-- Every closed `CubeBox` contains a point outside the zero-slice image `range e`. -/
theorem exists_mem_closure_cubeBox_notMem_range {Z : Type*} (e : Z → HilbertCube)
    (he0 : ∀ z : Z, e z 0 = 0) (U : CubeBox) :
    ∃ w ∈ closure U.toSet, w ∉ range e := by
  obtain ⟨u, hu⟩ := U.nonempty_toSet
  by_cases hu0 : (u 0 : ℝ) = 0
  · let ε : ℝ := if h : 0 < U.bound then min ((U.upper ⟨0, h⟩ : ℝ) / 2) (1 / 2) else 1 / 2
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with h
      · have hmem := (CubeBox.mem_toSet_iff.mp hu) ⟨0, h⟩
        rw [hu0] at hmem
        exact lt_min (half_pos hmem.2) (by norm_num)
      · norm_num
    have hε_le : ε ≤ 1 := by
      dsimp only [ε]
      split_ifs
      · exact (min_le_right _ _).trans (by norm_num)
      · norm_num
    let u0 : unitInterval := ⟨ε, hε_pos.le, hε_le⟩
    let w : HilbertCube := Function.update u 0 u0
    refine ⟨w, subset_closure ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · rw [CubeBox.mem_toSet_iff]
      intro i
      by_cases hi : (i : ℕ) = 0
      · have hpos : 0 < U.bound := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hi0 : i = ⟨0, hpos⟩ := Fin.ext hi
        rw [hi0]
        have hmem := (CubeBox.mem_toSet_iff.mp hu) ⟨0, hpos⟩
        rw [hu0] at hmem
        have hw0 : (w ((⟨0, hpos⟩ : Fin U.bound) : ℕ) : ℝ) = ε := by simp [w, u0]
        rw [hw0]
        refine ⟨hmem.1.trans hε_pos, ?_⟩
        dsimp only [ε]
        split_ifs
        exact (min_le_left _ _).trans_lt (half_lt_self hmem.2)
      · have hwi : w (i : ℕ) = u (i : ℕ) := Function.update_of_ne hi u0 u
        rw [hwi]
        exact (CubeBox.mem_toSet_iff.mp hu) i
    · have h0 : (w 0 : ℝ) = (e z 0 : ℝ) := congrArg (fun f ↦ (f 0 : ℝ)) hz.symm
      rw [he0 z, Set.Icc.coe_zero] at h0
      have hw0 : (w 0 : ℝ) = ε := by simp [w, u0]
      linarith [hε_pos]
  · refine ⟨u, subset_closure hu, fun ⟨z, hz⟩ ↦ hu0 ?_⟩
    have h0 : (u 0 : ℝ) = (e z 0 : ℝ) := congrArg (fun f ↦ (f 0 : ℝ)) hz.symm
    rwa [he0 z, Set.Icc.coe_zero] at h0

end ChainSequences

section SharedAmbientHelpers

/-- The range of each embedded pseudo-arc piece is closed in `Ambient`. -/
lemma isClosed_range_piece (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) :
    IsClosed (range (chainPieceEmbed m seq n)) := by
  rw [← image_univ]
  exact (isCompact_univ.image (continuous_chainPieceEmbed m seq n)).isClosed

/-- Lower radial bound yields an upper bound on `(m : ℝ) + 1 + |(n : ℝ) + (arcParam y : ℝ)|`. -/
lemma abs_add_arcParam_lt_of_radial_gt {m : ℕ} {seq : ℤ → HilbertCube} {δ : ℝ} (hδ : 0 < δ)
    {n : ℤ} {y : PseudoArc} (hw : δ / 2 < ((chainPieceEmbed m seq n y).2.1 : ℝ)) :
    (m : ℝ) + 1 + |(n : ℝ) + (arcParam y : ℝ)| < 2 / δ := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpos : 0 < (m : ℝ) + 1 + |(n : ℝ) + (arcParam y : ℝ)| := by positivity
  have hw' : δ / 2 < 1 / ((m : ℝ) + 1 + |(n : ℝ) + (arcParam y : ℝ)|) := by
    rw [chainPieceEmbed_r, coe_radial] at hw
    exact hw
  rw [lt_div_iff₀ hpos] at hw'
  rw [lt_div_iff₀ hδ]
  linarith

/-- Any closure point `z` of a bounded-coordinate subset `S ⊆ Ambient` with `(z.2.1 : ℝ) = 0`
lies on the zero slice `qEmbed z.1`. -/
lemma zero_coord_of_closure_chain {S : Set Ambient}
    (hS : ∀ w ∈ S, (w.2.2.1 : ℝ) ≤ (w.2.1 : ℝ) ∧ ∀ i, (w.2.2.2 i : ℝ) ≤ (w.2.1 : ℝ))
    {z : Ambient} (hz : z ∈ closure S) (hzr : (z.2.1 : ℝ) = 0) : z = qEmbed z.1 := by
  have hcl_w : IsClosed {w : Ambient | (w.2.2.1 : ℝ) ≤ (w.2.1 : ℝ)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hcl_p : ∀ i : ℕ, IsClosed {w : Ambient | (w.2.2.2 i : ℝ) ≤ (w.2.1 : ℝ)} := fun i ↦
    isClosed_le (by fun_prop) (by fun_prop)
  have hzw : (z.2.2.1 : ℝ) ≤ (z.2.1 : ℝ) :=
    hcl_w.closure_subset_iff.mpr (fun w hw ↦ (hS w hw).1) hz
  have hzp : ∀ i : ℕ, (z.2.2.2 i : ℝ) ≤ (z.2.1 : ℝ) := fun i ↦
    (hcl_p i).closure_subset_iff.mpr (fun w hw ↦ (hS w hw).2 i) hz
  refine Prod.ext rfl (Prod.ext (Subtype.ext (by simp [hzr])) (Prod.ext (Subtype.ext ?_) ?_))
  · simp [le_antisymm (hzw.trans_eq hzr) (unitInterval.nonneg _)]
  · funext i
    ext
    simp [le_antisymm ((hzp i).trans_eq hzr) (unitInterval.nonneg _)]

end SharedAmbientHelpers

section ChainSpaceDefinition

/-- The union of pseudo-arc pieces forming the two-ended chain `B_{U, V}` in `Ambient`. -/
@[expose]
noncomputable def twoEndSet (U V : CubeBox) : Set Ambient :=
  ⋃ n : ℤ, range (chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n)

/-- Definitional unfolding of `twoEndSet`. -/
lemma twoEndSet_def (U V : CubeBox) :
    twoEndSet U V = ⋃ n : ℤ, range (chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n) :=
  rfl

/-- Membership criterion for `twoEndSet`. -/
lemma mem_twoEndSet_iff {U V : CubeBox} {w : Ambient} :
    w ∈ twoEndSet U V ↔ ∃ n : ℤ, w ∈ range (chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n) :=
  mem_iUnion

/-- The positive half-ray `n ≥ a` of `twoEndSet U V` in `Ambient`. -/
@[expose]
noncomputable def twoEndPosRaySet (U V : CubeBox) (a : ℤ) : Set Ambient :=
  ⋃ n ∈ Set.Ici a, range (chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n)

/-- Definitional unfolding of `twoEndPosRaySet`. -/
lemma twoEndPosRaySet_def (U V : CubeBox) (a : ℤ) :
    twoEndPosRaySet U V a =
      ⋃ n ∈ Set.Ici a, range (chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n) :=
  rfl

/-- Membership criterion for `twoEndPosRaySet`. -/
lemma mem_twoEndPosRaySet_iff {U V : CubeBox} {a : ℤ} {w : Ambient} :
    w ∈ twoEndPosRaySet U V a ↔
      ∃ n ∈ Set.Ici a, w ∈ range (chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n) := by
  rw [twoEndPosRaySet_def]
  simp only [mem_iUnion, exists_prop]

/-- The negative half-ray `n < a` of `twoEndSet U V` in `Ambient`. -/
@[expose]
noncomputable def twoEndNegRaySet (U V : CubeBox) (a : ℤ) : Set Ambient :=
  ⋃ n ∈ Set.Iio a, range (chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n)

/-- Definitional unfolding of `twoEndNegRaySet`. -/
lemma twoEndNegRaySet_def (U V : CubeBox) (a : ℤ) :
    twoEndNegRaySet U V a =
      ⋃ n ∈ Set.Iio a, range (chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n) :=
  rfl

/-- Membership criterion for `twoEndNegRaySet`. -/
lemma mem_twoEndNegRaySet_iff {U V : CubeBox} {a : ℤ} {w : Ambient} :
    w ∈ twoEndNegRaySet U V a ↔
      ∃ n ∈ Set.Iio a, w ∈ range (chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n) := by
  rw [twoEndNegRaySet_def]
  simp only [mem_iUnion, exists_prop]

variable {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
  (e : Z → HilbertCube) (he : IsEmbedding e) (he0 : ∀ z : Z, e z 0 = 0)

/-- The union of pseudo-arc pieces forming the one-ended chain `A_{C_k}` in `Ambient`. -/
@[expose]
noncomputable def oneEndSet (k : ℕ) : Set Ambient :=
  ⋃ n : ℕ, range (chainPieceEmbed (evenChainIdx k) (oneEndSeq e he he0 k) (n : ℤ))

/-- Membership criterion for `oneEndSet`. -/
lemma mem_oneEndSet_iff {k : ℕ} {w : Ambient} :
    w ∈ oneEndSet e he he0 k ↔
      ∃ n : ℕ, w ∈ range (chainPieceEmbed (evenChainIdx k) (oneEndSeq e he he0 k) (n : ℤ)) :=
  mem_iUnion

/-- Rewriting `oneEndSet` as a `Set.Ici (0 : ℤ)` indexed union. -/
lemma oneEndSet_eq_Ici (k : ℕ) :
    oneEndSet e he he0 k =
      ⋃ n ∈ Set.Ici (0 : ℤ), range (chainPieceEmbed (evenChainIdx k) (oneEndSeq e he he0 k) n) := by
  ext z
  simp only [oneEndSet, mem_iUnion, mem_Ici, exists_prop]
  exact ⟨fun ⟨n, hz⟩ ↦ ⟨n, Int.natCast_nonneg n, hz⟩,
    fun ⟨n, hn, hz⟩ ↦ ⟨n.toNat, by simpa [Int.toNat_of_nonneg hn] using hz⟩⟩

/-- The closed subset of `Ambient` consisting of the Hilbert cube base `range qEmbed` together
with all countably many attached one-ended and two-ended chains of pseudo-arcs. -/
@[expose]
noncomputable def chainSpaceSet : Set Ambient :=
  range qEmbed ∪ (⋃ k : ℕ, oneEndSet e he he0 k) ∪
    (⋃ (U : CubeBox) (V : CubeBox) (_ : Disjoint (closure U.toSet) (closure V.toSet)),
      twoEndSet U V)

private lemma mem_chainSpaceSet_twoEnd_iff {w : Ambient} :
    w ∈ (⋃ (U : CubeBox) (V : CubeBox) (_ : Disjoint (closure U.toSet) (closure V.toSet)),
        twoEndSet U V) ↔
      ∃ (U V : CubeBox), Disjoint (closure U.toSet) (closure V.toSet) ∧
        ∃ (n : ℤ) (y : PseudoArc),
          chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n y = w := by
  simp only [twoEndSet, mem_iUnion, mem_range, exists_prop]

private lemma chainSpaceSet_bounds (w : Ambient) (hw : w ∈ chainSpaceSet e he he0) :
    (w.2.2.1 : ℝ) ≤ (w.2.1 : ℝ) ∧ ∀ i : ℕ, (w.2.2.2 i : ℝ) ≤ (w.2.1 : ℝ) := by
  rcases hw with (⟨x, rfl⟩ | hw1) | hw2
  · simp [qEmbed_r, qEmbed_w, qEmbed_p]
  · rcases mem_iUnion.mp hw1 with ⟨k, hk⟩
    rcases (mem_oneEndSet_iff e he he0).mp hk with ⟨n, y, rfl⟩
    exact ⟨chainPieceEmbed_w_le_r _ _ _ _, fun i ↦ chainPieceEmbed_p_le_r _ _ _ _ i⟩
  · rcases (mem_chainSpaceSet_twoEnd_iff).mp hw2 with ⟨U, V, _, n, y, rfl⟩
    exact ⟨chainPieceEmbed_w_le_r _ _ _ _, fun i ↦ chainPieceEmbed_p_le_r _ _ _ _ i⟩

private noncomputable def boxPairOf (p : ℕ) : Option (CubeBox × CubeBox) := by
  classical
  let uv := Nat.unpair p
  exact match Encodable.decode uv.1, Encodable.decode uv.2 with
  | some U, some V =>
    if Disjoint (closure U.toSet) (closure V.toSet) then some (U, V) else none
  | _, _ => none

private lemma boxPairOf_odd (U V : CubeBox) (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    boxPairOf (Nat.pair (cubeBoxEncode U) (cubeBoxEncode V)) = some (U, V) := by
  classical
  unfold boxPairOf
  rw [Nat.unpair_pair]
  simp [cubeBoxEncode_apply, hUV]

private lemma boxPairOf_eq_some_disjoint {p : ℕ} {U V : CubeBox}
    (hbp : boxPairOf p = some (U, V)) : Disjoint (closure U.toSet) (closure V.toSet) := by
  classical
  unfold boxPairOf at hbp
  cases h1 : (Encodable.decode (Nat.unpair p).1 : Option CubeBox) with
  | none => simp [h1] at hbp
  | some u =>
    cases h2 : (Encodable.decode (Nat.unpair p).2 : Option CubeBox) with
    | none => simp [h1, h2] at hbp
    | some v =>
      simp only [h1, h2] at hbp
      split_ifs at hbp with hd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbp)
      exact hd

/-- `chainSpaceSet e he he0` is a closed subset of `Ambient`. -/
theorem isClosed_chainSpaceSet : IsClosed (chainSpaceSet e he he0) := by
  refine closure_subset_iff_isClosed.mp fun z hz ↦ ?_
  by_cases hzr : (z.2.1 : ℝ) = 0
  · rw [zero_coord_of_closure_chain (chainSpaceSet_bounds e he he0) hz hzr]
    exact Or.inl (Or.inl (mem_range_self z.1))
  · have hpos : 0 < (z.2.1 : ℝ) :=
      lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hzr)
    let δ := (z.2.1 : ℝ)
    let O : Set Ambient := {w : Ambient | δ / 2 < (w.2.1 : ℝ)}
    have hOo : IsOpen O := isOpen_lt continuous_const
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    have hz_int : z ∈ closure (chainSpaceSet e he he0 ∩ O) := by
      rw [mem_closure_iff]
      intro U hUo hzU
      obtain ⟨w, hw, hwS⟩ := mem_closure_iff.mp hz (U ∩ O) (hUo.inter hOo) ⟨hzU, half_lt_self hpos⟩
      exact ⟨w, hw.1, hwS, hw.2⟩
    obtain ⟨M, hM⟩ := exists_nat_ge (2 / δ)
    obtain ⟨N, hN⟩ := exists_nat_ge (2 / δ + 1)
    have hM' : 2 / (z.2.1 : ℝ) ≤ (M : ℝ) := hM
    have hN' : 2 / (z.2.1 : ℝ) + 1 ≤ (N : ℝ) := hN
    let pieceOne : Set Ambient :=
      ⋃ k ∈ Finset.range M, ⋃ n ∈ Finset.range (N + 1),
        range (chainPieceEmbed (evenChainIdx k) (oneEndSeq e he he0 k) (n : ℤ))
    let pieceTwo : Set Ambient :=
      ⋃ p ∈ Finset.range M,
        match boxPairOf p with
        | some (U, V) => ⋃ n ∈ Finset.Icc (-(N : ℤ)) N,
            range (chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n)
        | none => ∅
    have hOne_cl : IsClosed pieceOne :=
      (Finset.finite_toSet _).isClosed_biUnion fun k _ ↦
        (Finset.finite_toSet _).isClosed_biUnion fun n _ ↦ isClosed_range_piece _ _ _
    have hTwo_cl : IsClosed pieceTwo := by
      refine (Finset.finite_toSet _).isClosed_biUnion fun p _ ↦ ?_
      cases hbp : boxPairOf p with
      | none => exact isClosed_empty
      | some uv =>
        exact (Finset.finite_toSet _).isClosed_biUnion fun n _ ↦ isClosed_range_piece _ _ _
    have hF_cl : IsClosed (pieceOne ∪ pieceTwo) := hOne_cl.union hTwo_cl
    have hF_sub : pieceOne ∪ pieceTwo ⊆ chainSpaceSet e he he0 := by
      rintro w (hw1 | hw2)
      · rcases mem_iUnion₂.mp hw1 with ⟨k, _, hk⟩
        rcases mem_iUnion₂.mp hk with ⟨n, _, hw_piece⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨k, (mem_oneEndSet_iff e he he0).mpr ⟨n, hw_piece⟩⟩))
      · rcases mem_iUnion₂.mp hw2 with ⟨p, _, hw_p⟩
        cases hbp : boxPairOf p with
        | none => simp [hbp] at hw_p
        | some uv =>
          rw [hbp] at hw_p
          rcases mem_iUnion₂.mp hw_p with ⟨n, _, y, rfl⟩
          exact Or.inr ((mem_chainSpaceSet_twoEnd_iff).mpr
            ⟨uv.1, uv.2, boxPairOf_eq_some_disjoint hbp, n, y, rfl⟩)
    have hsub_F : chainSpaceSet e he he0 ∩ O ⊆ pieceOne ∪ pieceTwo := by
      rintro w ⟨(⟨x, rfl⟩ | hw1) | hw2, hwO⟩
      · have h0 : δ / 2 < (0 : ℝ) := by
          change δ / 2 < ((qEmbed x).2.1 : ℝ) at hwO
          simpa [qEmbed_r] using hwO
        linarith [hpos]
      · rcases mem_iUnion.mp hw1 with ⟨k, hk⟩
        rcases (mem_oneEndSet_iff e he he0).mp hk with ⟨n, y, rfl⟩
        have hr_lt := abs_add_arcParam_lt_of_radial_gt hpos hwO
        push_cast at hr_lt
        have hk_lt : k < M := by
          have hk_real : (k : ℝ) < (M : ℝ) := by
            have := abs_nonneg ((n : ℝ) + (arcParam y : ℝ))
            have hev : (evenChainIdx k : ℝ) = 2 * (k : ℝ) := by simp [evenChainIdx]
            linarith [Nat.cast_nonneg (α := ℝ) k]
          exact_mod_cast hk_real
        have hn_lt : n < N + 1 := by
          have hn_real : (n : ℝ) < (N : ℝ) + 1 := by
            have := unitInterval.nonneg (arcParam y)
            have := le_abs_self ((n : ℝ) + (arcParam y : ℝ))
            have := Nat.cast_nonneg (α := ℝ) (evenChainIdx k)
            linarith
          exact_mod_cast hn_real
        exact Or.inl (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt,
          mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn_lt, y, rfl⟩⟩)
      · rcases (mem_chainSpaceSet_twoEnd_iff).mp hw2 with ⟨U, V, hUV, n, y, rfl⟩
        have hr_lt := abs_add_arcParam_lt_of_radial_gt hpos hwO
        let p := Nat.pair (cubeBoxEncode U) (cubeBoxEncode V)
        have hp_lt : p < M := by
          have hp_real : (p : ℝ) < (M : ℝ) := by
            have := abs_nonneg ((n : ℝ) + (arcParam y : ℝ))
            have hodd : (oddChainIdx U V : ℝ) = 2 * (p : ℝ) + 1 := by simp [oddChainIdx, p]
            linarith [Nat.cast_nonneg (α := ℝ) p]
          exact_mod_cast hp_real
        have hn_ge : -(N : ℤ) ≤ n := by
          have hreal : -(N : ℝ) ≤ (n : ℝ) := by
            have := unitInterval.le_one (arcParam y)
            have := neg_le_abs ((n : ℝ) + (arcParam y : ℝ))
            have := Nat.cast_nonneg (α := ℝ) (oddChainIdx U V)
            linarith
          exact_mod_cast hreal
        have hn_le : n ≤ N := by
          have hreal : (n : ℝ) ≤ (N : ℝ) := by
            have := unitInterval.nonneg (arcParam y)
            have := le_abs_self ((n : ℝ) + (arcParam y : ℝ))
            have := Nat.cast_nonneg (α := ℝ) (oddChainIdx U V)
            linarith
          exact_mod_cast hreal
        refine Or.inr (mem_iUnion₂.mpr ⟨p, Finset.mem_range.mpr hp_lt, ?_⟩)
        rw [boxPairOf_odd U V hUV]
        exact mem_iUnion₂.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn_ge, hn_le⟩, y, rfl⟩
    exact hF_sub (hF_cl.closure_subset_iff.mpr hsub_F hz_int)

/-- The compactum `X` attached to `e : Z → HilbertCube`, constructed as a closed subspace of
`Ambient`. -/
@[expose]
def ChainSpace : Type :=
  { w : Ambient // w ∈ chainSpaceSet e he he0 }

/-- Subspace topology on `ChainSpace e he he0`. -/
instance instTopologicalSpaceChainSpace : TopologicalSpace (ChainSpace e he he0) :=
  inferInstanceAs (TopologicalSpace { w : Ambient // w ∈ chainSpaceSet e he he0 })

/-- `ChainSpace e he he0` is compact. -/
instance instCompactSpaceChainSpace : CompactSpace (ChainSpace e he he0) :=
  isCompact_iff_compactSpace.mp (isClosed_chainSpaceSet e he he0).isCompact

/-- `ChainSpace e he he0` is Hausdorff. -/
instance instT2SpaceChainSpace : T2Space (ChainSpace e he he0) :=
  inferInstanceAs (T2Space { w : Ambient // w ∈ chainSpaceSet e he he0 })

/-- Canonical subspace inclusion `ChainSpace e he he0 → Ambient`. -/
@[expose]
def chainVal (x : ChainSpace e he he0) : Ambient :=
  x.1

/-- Continuity of `chainVal`. -/
@[continuity, fun_prop]
lemma continuous_chainVal : Continuous (chainVal e he he0) :=
  continuous_subtype_val

/-- Injectivity of `chainVal`. -/
lemma chainVal_injective : Function.Injective (chainVal e he he0) :=
  Subtype.val_injective

/-- `chainVal e he he0` is a closed embedding into `Ambient`. -/
lemma isClosedEmbedding_chainVal : IsClosedEmbedding (chainVal e he he0) :=
  (isClosed_chainSpaceSet e he he0).isClosedEmbedding_subtypeVal

/-- `ChainSpace e he he0` is second-countable. -/
instance instSecondCountableTopologyChainSpace :
    SecondCountableTopology (ChainSpace e he he0) :=
  inferInstanceAs (SecondCountableTopology { w : Ambient // w ∈ chainSpaceSet e he he0 })

/-- Canonical embedding of `HilbertCube` into `ChainSpace e he he0`. -/
@[expose]
def qSub (x : HilbertCube) : ChainSpace e he he0 :=
  ⟨qEmbed x, Or.inl (Or.inl (mem_range_self x))⟩

/-- Coercion to `Ambient` of `qSub e he he0 x`. -/
@[simp]
lemma coe_qSub (x : HilbertCube) : (qSub e he he0 x).1 = qEmbed x :=
  rfl

/-- Application of `chainVal` to `qSub`. -/
@[simp]
lemma chainVal_qSub (x : HilbertCube) : chainVal e he he0 (qSub e he he0 x) = qEmbed x :=
  rfl

/-- `qSub` is continuous. -/
@[continuity, fun_prop]
lemma continuous_qSub : Continuous (qSub e he he0) :=
  continuous_qEmbed.subtype_mk _

/-- `qSub` is injective. -/
lemma qSub_injective : Function.Injective (qSub e he he0) := fun _ _ h ↦
  qEmbed_injective (congrArg Subtype.val h)

/-- `qSub` is a topological embedding. -/
theorem isEmbedding_qSub : IsEmbedding (qSub e he he0) :=
  ((continuous_qSub e he he0).isClosedEmbedding (qSub_injective e he he0)).isEmbedding

/-- The Hilbert cube subspace inside `ChainSpace e he he0`. -/
@[expose]
def qBaseSub : Set (ChainSpace e he he0) :=
  range (qSub e he he0)

/-- Membership characterization for `qBaseSub`. -/
lemma mem_qBaseSub_iff {x : ChainSpace e he he0} :
    x ∈ qBaseSub e he he0 ↔ ∃ q : HilbertCube, qSub e he he0 q = x :=
  Iff.rfl

/-- `qBaseSub` is closed in `ChainSpace e he he0`. -/
lemma isClosed_qBaseSub : IsClosed (qBaseSub e he he0) := by
  rw [qBaseSub, ← image_univ]
  exact (isCompact_univ.image (continuous_qSub e he he0)).isClosed

/-- `qBaseSub` is connected in `ChainSpace e he he0`. -/
lemma isConnected_qBaseSub : IsConnected (qBaseSub e he he0) := by
  rw [qBaseSub, ← image_univ]
  exact isConnected_univ.image (qSub e he he0) (continuous_qSub e he he0).continuousOn

/-- `ChainSpace e he he0` is nontrivial, witnessed by `qSub hilbertCubeZero ≠ qSub
hilbertCubeOne`. -/
instance instNontrivialChainSpace : Nontrivial (ChainSpace e he he0) :=
  ⟨⟨qSub e he he0 hilbertCubeZero, qSub e he he0 hilbertCubeOne,
    fun h ↦ hilbertCubeZero_ne_hilbertCubeOne (qSub_injective e he he0 h)⟩⟩

/-- `oneEndSet e he he0 k` is contained in `chainSpaceSet e he he0`. -/
lemma oneEndSet_subset_chainSpaceSet (k : ℕ) :
    oneEndSet e he he0 k ⊆ chainSpaceSet e he he0 := fun _ hz ↦
  Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hz⟩))

/-- `twoEndSet U V` is contained in `chainSpaceSet e he he0` when `U` and `V` have disjoint
closures. -/
lemma twoEndSet_subset_chainSpaceSet (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    twoEndSet U V ⊆ chainSpaceSet e he he0 := by
  intro z hz
  rcases mem_twoEndSet_iff.mp hz with ⟨n, y, rfl⟩
  exact Or.inr ((mem_chainSpaceSet_twoEnd_iff).mpr ⟨U, V, hUV, n, y, rfl⟩)

/-- `twoEndPosRaySet U V a` is contained in `chainSpaceSet e he he0`. -/
lemma twoEndPosRaySet_subset_chainSpaceSet (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (a : ℤ) :
    twoEndPosRaySet U V a ⊆ chainSpaceSet e he he0 := by
  intro _ hz
  rcases mem_twoEndPosRaySet_iff.mp hz with ⟨n, _, y, rfl⟩
  exact twoEndSet_subset_chainSpaceSet e he he0 U V hUV
    (mem_twoEndSet_iff.mpr ⟨n, mem_range_self y⟩)

/-- `twoEndNegRaySet U V a` is contained in `chainSpaceSet e he he0`. -/
lemma twoEndNegRaySet_subset_chainSpaceSet (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (a : ℤ) :
    twoEndNegRaySet U V a ⊆ chainSpaceSet e he he0 := by
  intro _ hz
  rcases mem_twoEndNegRaySet_iff.mp hz with ⟨n, _, y, rfl⟩
  exact twoEndSet_subset_chainSpaceSet e he he0 U V hUV
    (mem_twoEndSet_iff.mpr ⟨n, mem_range_self y⟩)

/-- Embedding of the `n`-th pseudo-arc piece (`n : ℕ`) of the one-ended chain `k` into
`ChainSpace`. -/
@[expose]
noncomputable def oneEndPieceMap (k n : ℕ) (y : PseudoArc) : ChainSpace e he he0 :=
  ⟨chainPieceEmbed (evenChainIdx k) (oneEndSeq e he he0 k) (n : ℤ) y,
    oneEndSet_subset_chainSpaceSet e he he0 k
      ((mem_oneEndSet_iff e he he0).mpr ⟨n, mem_range_self y⟩)⟩

/-- Coercion to `Ambient` of `oneEndPieceMap`. -/
@[simp]
lemma coe_oneEndPieceMap (k n : ℕ) (y : PseudoArc) :
    (oneEndPieceMap e he he0 k n y).1 =
      chainPieceEmbed (evenChainIdx k) (oneEndSeq e he he0 k) (n : ℤ) y :=
  rfl

/-- Application of `chainVal` to `oneEndPieceMap`. -/
@[simp]
lemma chainVal_oneEndPieceMap (k n : ℕ) (y : PseudoArc) :
    chainVal e he he0 (oneEndPieceMap e he he0 k n y) =
      chainPieceEmbed (evenChainIdx k) (oneEndSeq e he he0 k) (n : ℤ) y :=
  rfl

/-- `oneEndPieceMap` is continuous. -/
@[continuity, fun_prop]
lemma continuous_oneEndPieceMap (k n : ℕ) : Continuous (oneEndPieceMap e he he0 k n) :=
  (continuous_chainPieceEmbed _ _ _).subtype_mk _

/-- `oneEndPieceMap` is injective. -/
lemma oneEndPieceMap_injective (k n : ℕ) : Function.Injective (oneEndPieceMap e he he0 k n) :=
  fun _ _ h ↦ chainPieceEmbed_injective _ _ _ (congrArg Subtype.val h)

/-- `oneEndPieceMap` is a topological embedding. -/
theorem isEmbedding_oneEndPieceMap (k n : ℕ) : IsEmbedding (oneEndPieceMap e he he0 k n) :=
  ((continuous_oneEndPieceMap e he he0 k n).isClosedEmbedding
    (oneEndPieceMap_injective e he he0 k n)).isEmbedding

/-- Right-to-left gluing identity on `oneEndPieceMap`. -/
lemma oneEndPieceMap_right_eq_succ_left (k n : ℕ) :
    oneEndPieceMap e he he0 k n pseudoArcRightBase =
      oneEndPieceMap e he he0 k (n + 1) pseudoArcLeftBase :=
  Subtype.ext <| by
    simpa [coe_oneEndPieceMap, Nat.cast_add, Nat.cast_one] using
      chainPieceEmbed_right_eq_succ_left (evenChainIdx k) (oneEndSeq e he he0 k) (n : ℤ)

/-- The one-ended chain `A_{C_k}` as a subset of `ChainSpace e he he0`. -/
@[expose]
noncomputable def oneEndChainSub (k : ℕ) : Set (ChainSpace e he he0) :=
  chainVal e he he0 ⁻¹' (oneEndSet e he he0 k)

/-- Rewriting `oneEndChainSub` as the preimage of `oneEndSet`. -/
lemma oneEndChainSub_eq_preimage (k : ℕ) :
    oneEndChainSub e he he0 k = chainVal e he he0 ⁻¹' (oneEndSet e he he0 k) :=
  rfl

/-- Every point of `range (oneEndPieceMap e he he0 k n)` belongs to `oneEndChainSub e he he0 k`. -/
lemma range_oneEndPieceMap_subset_oneEndChainSub (k n : ℕ) :
    range (oneEndPieceMap e he he0 k n) ⊆ oneEndChainSub e he he0 k := by
  rintro _ ⟨y, rfl⟩
  exact (mem_oneEndSet_iff e he he0).mpr ⟨n, mem_range_self y⟩

/-- `oneEndChainSub` is disjoint from `qBaseSub`. -/
lemma oneEndChainSub_disjoint_qBaseSub (k : ℕ) :
    Disjoint (oneEndChainSub e he he0 k) (qBaseSub e he he0) := by
  refine Set.disjoint_left.mpr fun x h1 ⟨q, hq⟩ ↦ ?_
  have hx1 : x.1 ∈ oneEndSet e he he0 k := h1
  rcases (mem_oneEndSet_iff e he he0).mp hx1 with ⟨n, y, hy⟩
  have hr : 0 < (x.1.2.1 : ℝ) := hy ▸ chainPieceEmbed_r_pos _ _ _ _
  have h0 : (x.1.2.1 : ℝ) = 0 := by
    have hq1 : (qSub e he he0 q).1 = x.1 := congrArg Subtype.val hq
    rw [← hq1, coe_qSub, qEmbed_r]
    rfl
  linarith

/-- Embedding of the `n`-th pseudo-arc piece (`n : ℤ`) of the two-ended chain `B_{U, V}` into
`ChainSpace`. -/
@[expose]
noncomputable def twoEndPieceMap (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ) (y : PseudoArc) :
    ChainSpace e he he0 :=
  ⟨chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n y,
    twoEndSet_subset_chainSpaceSet e he he0 U V hUV (mem_twoEndSet_iff.mpr ⟨n, mem_range_self y⟩)⟩

/-- Coercion to `Ambient` of `twoEndPieceMap`. -/
@[simp]
lemma coe_twoEndPieceMap (U V : CubeBox) (hUV : Disjoint (closure U.toSet) (closure V.toSet))
    (n : ℤ) (y : PseudoArc) :
    (twoEndPieceMap e he he0 U V hUV n y).1 =
      chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n y :=
  rfl

/-- Application of `chainVal` to `twoEndPieceMap`. -/
@[simp]
lemma chainVal_twoEndPieceMap (U V : CubeBox) (hUV : Disjoint (closure U.toSet) (closure V.toSet))
    (n : ℤ) (y : PseudoArc) :
    chainVal e he he0 (twoEndPieceMap e he he0 U V hUV n y) =
      chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n y :=
  rfl

/-- `twoEndPieceMap` is continuous. -/
@[continuity, fun_prop]
lemma continuous_twoEndPieceMap (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ) :
    Continuous (twoEndPieceMap e he he0 U V hUV n) :=
  (continuous_chainPieceEmbed _ _ _).subtype_mk _

/-- `twoEndPieceMap` is injective. -/
lemma twoEndPieceMap_injective (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ) :
    Function.Injective (twoEndPieceMap e he he0 U V hUV n) :=
  fun _ _ h ↦ chainPieceEmbed_injective _ _ _ (congrArg Subtype.val h)

/-- `twoEndPieceMap` is a topological embedding. -/
theorem isEmbedding_twoEndPieceMap (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ) :
    IsEmbedding (twoEndPieceMap e he he0 U V hUV n) :=
  ((continuous_twoEndPieceMap e he he0 U V hUV n).isClosedEmbedding
    (twoEndPieceMap_injective e he he0 U V hUV n)).isEmbedding

/-- Right-to-left gluing identity on `twoEndPieceMap`. -/
lemma twoEndPieceMap_right_eq_succ_left (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ) :
    twoEndPieceMap e he he0 U V hUV n pseudoArcRightBase =
      twoEndPieceMap e he he0 U V hUV (n + 1) pseudoArcLeftBase :=
  Subtype.ext (chainPieceEmbed_right_eq_succ_left (oddChainIdx U V) (twoEndSeq U V) n)

/-- The two-ended chain `B_{U, V}` as a subset of `ChainSpace e he he0`. -/
@[expose]
noncomputable def twoEndChainSub (U V : CubeBox) : Set (ChainSpace e he he0) :=
  chainVal e he he0 ⁻¹' (twoEndSet U V)

/-- Rewriting `twoEndChainSub` as the preimage of `twoEndSet`. -/
lemma twoEndChainSub_eq_preimage (U V : CubeBox) :
    twoEndChainSub e he he0 U V = chainVal e he he0 ⁻¹' (twoEndSet U V) :=
  rfl

/-- Every point of `range (twoEndPieceMap e he he0 U V hUV n)` belongs to `twoEndChainSub`. -/
lemma range_twoEndPieceMap_subset_twoEndChainSub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ) :
    range (twoEndPieceMap e he he0 U V hUV n) ⊆ twoEndChainSub e he he0 U V := by
  rintro _ ⟨y, rfl⟩
  exact mem_twoEndSet_iff.mpr ⟨n, mem_range_self y⟩

/-- `twoEndChainSub` is disjoint from `qBaseSub`. -/
lemma twoEndChainSub_disjoint_qBaseSub (U V : CubeBox) :
    Disjoint (twoEndChainSub e he he0 U V) (qBaseSub e he he0) := by
  refine Set.disjoint_left.mpr fun x h1 ⟨q, hq⟩ ↦ ?_
  have hx1 : x.1 ∈ twoEndSet U V := h1
  rcases mem_twoEndSet_iff.mp hx1 with ⟨n, y, hy⟩
  have hr : 0 < (x.1.2.1 : ℝ) := hy ▸ chainPieceEmbed_r_pos _ _ _ _
  have h0 : (x.1.2.1 : ℝ) = 0 := by
    have hq1 : (qSub e he he0 q).1 = x.1 := congrArg Subtype.val hq
    rw [← hq1, coe_qSub, qEmbed_r]
    rfl
  linarith

/-- Positive half-ray `n ≥ a` of `twoEndChainSub e he he0 U V`. -/
@[expose]
noncomputable def twoEndPosRaySub (U V : CubeBox) (a : ℤ) : Set (ChainSpace e he he0) :=
  chainVal e he he0 ⁻¹' (twoEndPosRaySet U V a)

/-- Rewriting `twoEndPosRaySub` as the preimage of `twoEndPosRaySet`. -/
lemma twoEndPosRaySub_eq_preimage (U V : CubeBox) (a : ℤ) :
    twoEndPosRaySub e he he0 U V a = chainVal e he he0 ⁻¹' (twoEndPosRaySet U V a) :=
  rfl

/-- Negative half-ray `n < a` of `twoEndChainSub e he he0 U V`. -/
@[expose]
noncomputable def twoEndNegRaySub (U V : CubeBox) (a : ℤ) : Set (ChainSpace e he he0) :=
  chainVal e he he0 ⁻¹' (twoEndNegRaySet U V a)

/-- Rewriting `twoEndNegRaySub` as the preimage of `twoEndNegRaySet`. -/
lemma twoEndNegRaySub_eq_preimage (U V : CubeBox) (a : ℤ) :
    twoEndNegRaySub e he he0 U V a = chainVal e he he0 ⁻¹' (twoEndNegRaySet U V a) :=
  rfl

/-- `twoEndPosRaySub U V a` is contained in `twoEndChainSub U V`. -/
lemma twoEndPosRaySub_subset (U V : CubeBox) (a : ℤ) :
    twoEndPosRaySub e he he0 U V a ⊆ twoEndChainSub e he he0 U V := by
  intro x hx
  have hx' : x.1 ∈ twoEndPosRaySet U V a := hx
  rcases mem_twoEndPosRaySet_iff.mp hx' with ⟨n, _, hy⟩
  exact mem_twoEndSet_iff.mpr ⟨n, hy⟩

/-- `twoEndNegRaySub U V a` is contained in `twoEndChainSub U V`. -/
lemma twoEndNegRaySub_subset (U V : CubeBox) (a : ℤ) :
    twoEndNegRaySub e he he0 U V a ⊆ twoEndChainSub e he he0 U V := by
  intro x hx
  have hx' : x.1 ∈ twoEndNegRaySet U V a := hx
  rcases mem_twoEndNegRaySet_iff.mp hx' with ⟨n, _, hy⟩
  exact mem_twoEndSet_iff.mpr ⟨n, hy⟩

/-- Pieces with index `a ≤ n` lie in `twoEndPosRaySub U V a`. -/
lemma twoEndPieceMap_mem_twoEndPosRaySub {U V : CubeBox}
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) {a n : ℤ} (han : a ≤ n)
    (y : PseudoArc) :
    twoEndPieceMap e he he0 U V hUV n y ∈ twoEndPosRaySub e he he0 U V a :=
  mem_twoEndPosRaySet_iff.mpr ⟨n, mem_Ici.mpr han, mem_range_self y⟩

/-- Pieces with index `n < a` lie in `twoEndNegRaySub U V a`. -/
lemma twoEndPieceMap_mem_twoEndNegRaySub {U V : CubeBox}
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) {a n : ℤ} (hna : n < a)
    (y : PseudoArc) :
    twoEndPieceMap e he he0 U V hUV n y ∈ twoEndNegRaySub e he he0 U V a :=
  mem_twoEndNegRaySet_iff.mpr ⟨n, mem_Iio.mpr hna, mem_range_self y⟩

/-- Every point of `ChainSpace e he he0` lies either in `qBaseSub` or in a concrete pseudo-arc
piece of some `oneEndChainSub k` or `twoEndChainSub U V`. -/
theorem mem_qBaseSub_or_exists_piece (x : ChainSpace e he he0) :
    x ∈ qBaseSub e he he0 ∨
      (∃ k n : ℕ, x ∈ range (oneEndPieceMap e he he0 k n)) ∨
      (∃ (U V : CubeBox) (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ),
        x ∈ range (twoEndPieceMap e he he0 U V hUV n)) := by
  rcases x.2 with (⟨q, hq⟩ | hx1) | hx2
  · left
    exact ⟨q, Subtype.ext hq⟩
  · right
    left
    rcases mem_iUnion.mp hx1 with ⟨k, hk⟩
    rcases (mem_oneEndSet_iff e he he0).mp hk with ⟨n, y, hy⟩
    exact ⟨k, n, y, Subtype.ext hy⟩
  · right
    right
    rcases (mem_chainSpaceSet_twoEnd_iff).mp hx2 with ⟨U, V, hUV, n, y, hy⟩
    exact ⟨U, V, hUV, n, y, Subtype.ext hy⟩

/-- Every point of `oneEndChainSub e he he0 k` belongs to `range (oneEndPieceMap e he he0 k n)` for
some `n : ℕ`. -/
lemma mem_oneEndChainSub_iff {k : ℕ} {x : ChainSpace e he he0} :
    x ∈ oneEndChainSub e he he0 k ↔ ∃ n : ℕ, x ∈ range (oneEndPieceMap e he he0 k n) := by
  constructor
  · intro hx
    have hx' : x.1 ∈ oneEndSet e he he0 k := hx
    rcases (mem_oneEndSet_iff e he he0).mp hx' with ⟨n, y, hy⟩
    exact ⟨n, y, Subtype.ext hy⟩
  · rintro ⟨n, y, rfl⟩
    exact (mem_oneEndSet_iff e he he0).mpr ⟨n, mem_range_self y⟩

/-- Every point of `twoEndChainSub e he he0 U V` belongs to
`range (twoEndPieceMap e he he0 U V hUV n)` for some `n : ℤ`. -/
lemma mem_twoEndChainSub_iff {U V : CubeBox} (hUV : Disjoint (closure U.toSet) (closure V.toSet))
    {x : ChainSpace e he he0} :
    x ∈ twoEndChainSub e he he0 U V ↔
      ∃ n : ℤ, x ∈ range (twoEndPieceMap e he he0 U V hUV n) := by
  constructor
  · intro hx
    have hx' : x.1 ∈ twoEndSet U V := hx
    rcases mem_twoEndSet_iff.mp hx' with ⟨n, y, hy⟩
    exact ⟨n, y, Subtype.ext hy⟩
  · rintro ⟨n, y, rfl⟩
    exact mem_twoEndSet_iff.mpr ⟨n, mem_range_self y⟩

/-- Decomposition of `twoEndChainSub U V` into its nonnegative and negative half-rays. -/
lemma twoEndChainSub_eq_pos_union_neg (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    twoEndChainSub e he he0 U V =
      twoEndPosRaySub e he he0 U V 0 ∪ twoEndNegRaySub e he he0 U V 0 := by
  ext x
  constructor
  · intro hx
    rcases (mem_twoEndChainSub_iff e he he0 hUV).mp hx with ⟨n, y, rfl⟩
    rcases le_or_gt 0 n with h | h
    · exact Or.inl (twoEndPieceMap_mem_twoEndPosRaySub e he he0 hUV h y)
    · exact Or.inr (twoEndPieceMap_mem_twoEndNegRaySub e he he0 hUV h y)
  · rintro (hx | hx)
    · exact twoEndPosRaySub_subset e he he0 U V 0 hx
    · exact twoEndNegRaySub_subset e he he0 U V 0 hx

end ChainSpaceDefinition

end Papers.arxiv_2212_07077
