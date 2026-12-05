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

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Binary Fuse Filters: Core Definitions and Structural Properties

This module defines the core mathematical objects of Graf and Lemire's
*Binary Fuse Filters: Fast and Smaller Than Xor Filters* (`arXiv:2201.01174`, Section 3):

* `FuseConfig`: segmented array layout with arity `r ≥ 1`, power-of-two segment length `2 ^ b`,
  and `segmentCount ≥ arity` disjoint segments (lines 239–249, 340, 343).
* `FuseHash`: consecutive-segment `r`-wise hash functions mapping each key to `r` consecutive
  segments of length `2 ^ b`, automatically guaranteeing pairwise distinct array locations,
  window locality of span `r · 2 ^ b`, and exact reduction to `r`-way xor filters when
  `segmentCount = arity` (lines 239–249, 312–313).
* `BinaryFuseFilter`: fingerprint table, `r`-wise XOR evaluation (`eval`), membership query
  (`query`), and storage size in bits (`totalBits`), together with explicit 3-wise and 4-wise
  evaluation identities (lines 208–209, 233, 248).
* `XorSetSlot`: counter-and-XOR-mask implementation of the incidence sets in Algorithm 1 and its
  exact representation invariant and singleton recovery property (lines 292–295).
* `incidentSet`, `IsPeelingOrder`, `IsTwoCore`, and `IsPeelable`: hypergraph incidence sets,
  primary-location peeling orders, nonempty 2-cores, and peelability (lines 216–225, 315–326).
-/

public section

namespace Papers.arxiv_2201_01174

/-! ### Segmented Array Configuration -/

/-- Configuration of an `r`-wise binary fuse filter array (`main.tex`, lines 239–249, 340, 343).
The fingerprint array is partitioned into `segmentCount` disjoint segments, each of power-of-two
length `2 ^ segmentLog`, with at least `arity` segments. -/
@[ext]
structure FuseConfig where
  /-- Number of hash locations per key (`3` for 3-wise, `4` for 4-wise binary fuse filters). -/
  arity : ℕ
  /-- Base-2 logarithm of the power-of-two segment length (`segmentLength = 2 ^ segmentLog`). -/
  segmentLog : ℕ
  /-- Number of disjoint segments partitioning the fingerprint array. -/
  segmentCount : ℕ
  /-- At least one hash location per key. -/
  arity_pos : 0 < arity
  /-- At least `arity` segments so consecutive-segment hashing is well-defined. -/
  arity_le_segmentCount : arity ≤ segmentCount
  deriving DecidableEq

namespace FuseConfig

/-- Power-of-two length of each disjoint segment (`2 ^ cfg.segmentLog`). -/
@[expose] def segmentLength (cfg : FuseConfig) : ℕ :=
  2 ^ cfg.segmentLog

/-- Total number of fingerprint slots in the array (`cfg.segmentCount * cfg.segmentLength`). -/
@[expose] def arrayLength (cfg : FuseConfig) : ℕ :=
  cfg.segmentCount * cfg.segmentLength

/-- `arrayLength` equals `segmentCount * segmentLength`. -/
theorem arrayLength_eq_mul (cfg : FuseConfig) :
    cfg.arrayLength = cfg.segmentCount * cfg.segmentLength := rfl

/-- Number of valid starting segments (`cfg.segmentCount - cfg.arity + 1`). -/
@[expose] def startSegmentCount (cfg : FuseConfig) : ℕ :=
  cfg.segmentCount - cfg.arity + 1

/-- Every segment has strictly positive length. -/
theorem segmentLength_pos (cfg : FuseConfig) : 0 < cfg.segmentLength := by
  exact Nat.two_pow_pos cfg.segmentLog

/-- Every segment count is strictly positive. -/
theorem segmentCount_pos (cfg : FuseConfig) : 0 < cfg.segmentCount :=
  lt_of_lt_of_le cfg.arity_pos cfg.arity_le_segmentCount

/-- The fingerprint array has strictly positive length. -/
theorem arrayLength_pos (cfg : FuseConfig) : 0 < cfg.arrayLength :=
  Nat.mul_pos cfg.segmentCount_pos cfg.segmentLength_pos

/-- There is at least one valid starting segment. -/
theorem startSegmentCount_pos (cfg : FuseConfig) : 0 < cfg.startSegmentCount := by
  exact Nat.succ_pos _

/-- The array length is divisible by the segment length (`main.tex`, lines 340, 343). -/
theorem segmentLength_dvd_arrayLength (cfg : FuseConfig) :
    cfg.segmentLength ∣ cfg.arrayLength :=
  ⟨cfg.segmentCount, mul_comm _ _⟩

/-- The segment index containing array location `i`. -/
@[expose] def segmentOf (cfg : FuseConfig) (i : Fin cfg.arrayLength) : Fin cfg.segmentCount :=
  ⟨i.val / cfg.segmentLength, Nat.div_lt_of_lt_mul (by
    simpa only [arrayLength, mul_comm] using i.isLt)⟩

/-- The offset within its segment of array location `i`. -/
@[expose] def offsetOf (cfg : FuseConfig) (i : Fin cfg.arrayLength) : Fin cfg.segmentLength :=
  ⟨i.val % cfg.segmentLength, Nat.mod_lt _ cfg.segmentLength_pos⟩

/-- Every array index is reconstructed from its segment index and within-segment offset. -/
theorem segmentOf_mul_add_offsetOf (cfg : FuseConfig) (i : Fin cfg.arrayLength) :
    (cfg.segmentOf i).val * cfg.segmentLength + (cfg.offsetOf i).val = i.val := by
  dsimp only [segmentOf, offsetOf]
  rw [mul_comm]
  exact Nat.div_add_mod i.val cfg.segmentLength

/-- Reconstruct an array index from a segment index and a within-segment offset. -/
@[expose] def indexOf (cfg : FuseConfig) (seg : Fin cfg.segmentCount)
    (off : Fin cfg.segmentLength) : Fin cfg.arrayLength :=
  ⟨seg.val * cfg.segmentLength + off.val, by
    have h1 : seg.val + 1 ≤ cfg.segmentCount := seg.isLt
    have h2 : (seg.val + 1) * cfg.segmentLength ≤ cfg.segmentCount * cfg.segmentLength :=
      Nat.mul_le_mul_right _ h1
    have h3 : seg.val * cfg.segmentLength + off.val <
        seg.val * cfg.segmentLength + cfg.segmentLength :=
      Nat.add_lt_add_left off.isLt _
    have h4 : seg.val * cfg.segmentLength + cfg.segmentLength =
        (seg.val + 1) * cfg.segmentLength := by
      rw [Nat.add_mul, Nat.one_mul]
    exact lt_of_lt_of_le (h4 ▸ h3) h2⟩

/-- Taking the segment of `indexOf seg off` recovers `seg`. -/
@[simp]
theorem segmentOf_indexOf (cfg : FuseConfig) (seg : Fin cfg.segmentCount)
    (off : Fin cfg.segmentLength) :
    cfg.segmentOf (cfg.indexOf seg off) = seg := by
  ext
  dsimp only [segmentOf, indexOf]
  rw [mul_comm seg.val cfg.segmentLength, Nat.mul_add_div cfg.segmentLength_pos,
    Nat.div_eq_of_lt off.isLt, Nat.add_zero]

/-- Taking the offset of `indexOf seg off` recovers `off`. -/
@[simp]
theorem offsetOf_indexOf (cfg : FuseConfig) (seg : Fin cfg.segmentCount)
    (off : Fin cfg.segmentLength) :
    cfg.offsetOf (cfg.indexOf seg off) = off := by
  ext
  dsimp only [offsetOf, indexOf]
  rw [mul_comm seg.val cfg.segmentLength, Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]

/-- `indexOf` is the left inverse of `(segmentOf, offsetOf)`. -/
@[simp]
theorem indexOf_segmentOf_offsetOf (cfg : FuseConfig) (i : Fin cfg.arrayLength) :
    cfg.indexOf (cfg.segmentOf i) (cfg.offsetOf i) = i := by
  ext
  exact cfg.segmentOf_mul_add_offsetOf i

end FuseConfig

/-! ### Consecutive-Segment Binary Fuse Hash Functions -/

/-- An `r`-wise consecutive-segment hash family for binary fuse filters (`main.tex`,
lines 239–249, 312–313). Each key `x : U` selects a starting segment
`startSeg x ∈ {0, …, segmentCount - arity}` and `arity` offsets within consecutive
power-of-two segments. -/
@[ext]
structure FuseHash (cfg : FuseConfig) (U : Type*) where
  /-- Index of the first of the `cfg.arity` consecutive segments assigned to key `x`. -/
  startSeg : U → Fin cfg.startSegmentCount
  /-- For each `j : Fin cfg.arity`, the offset within segment `startSeg x + j`. -/
  offset : Fin cfg.arity → U → Fin cfg.segmentLength

namespace FuseHash

variable {cfg : FuseConfig} {U : Type*}

/-- The `j`-th segment index of key `x`, equal to `startSeg x + j`. -/
@[expose] def seg (h : FuseHash cfg U) (j : Fin cfg.arity) (x : U) : Fin cfg.segmentCount :=
  ⟨(h.startSeg x).val + j.val, by
    have hs : (h.startSeg x).val ≤ cfg.segmentCount - cfg.arity :=
      Nat.lt_succ_iff.mp (h.startSeg x).isLt
    have hj : j.val < cfg.arity := j.isLt
    have ha : cfg.arity ≤ cfg.segmentCount := cfg.arity_le_segmentCount
    omega⟩

/-- The `j`-th fingerprint array location of key `x` (`h_j(x)` in Algorithm 1). -/
@[expose] def loc (h : FuseHash cfg U) (j : Fin cfg.arity) (x : U) : Fin cfg.arrayLength :=
  cfg.indexOf (h.seg j x) (h.offset j x)

/-- The `j`-th hash location lies in segment `startSeg x + j` (consecutive segments). -/
theorem segmentOf_loc (h : FuseHash cfg U) (j : Fin cfg.arity) (x : U) :
    cfg.segmentOf (h.loc j x) = h.seg j x :=
  cfg.segmentOf_indexOf (h.seg j x) (h.offset j x)

/-- The numeric segment index of `h.loc j x` is `(h.startSeg x).val + j.val`. -/
theorem segmentOf_loc_val (h : FuseHash cfg U) (j : Fin cfg.arity) (x : U) :
    (cfg.segmentOf (h.loc j x)).val = (h.startSeg x).val + j.val := by
  rw [segmentOf_loc]
  rfl

/-- The within-segment offset of `h.loc j x` is `h.offset j x`. -/
theorem offsetOf_loc (h : FuseHash cfg U) (j : Fin cfg.arity) (x : U) :
    cfg.offsetOf (h.loc j x) = h.offset j x :=
  cfg.offsetOf_indexOf (h.seg j x) (h.offset j x)

/-- The `arity` locations assigned to a key `x` are automatically pairwise distinct
(`main.tex`, lines 239, 312–313). -/
theorem loc_injective (h : FuseHash cfg U) (x : U) :
    Function.Injective (fun j : Fin cfg.arity ↦ h.loc j x) := by
  intro j₁ j₂ hEq
  have hSeg : (cfg.segmentOf (h.loc j₁ x)).val = (cfg.segmentOf (h.loc j₂ x)).val :=
    congrArg (fun p ↦ (cfg.segmentOf p).val) hEq
  rw [segmentOf_loc_val, segmentOf_loc_val] at hSeg
  exact Fin.ext (Nat.add_left_cancel hSeg)

/-- Distinct hash indices map any key `x` to distinct array locations. -/
theorem loc_ne_of_ne (h : FuseHash cfg U) (x : U) {j₁ j₂ : Fin cfg.arity} (hne : j₁ ≠ j₂) :
    h.loc j₁ x ≠ h.loc j₂ x :=
  fun hEq ↦ hne (h.loc_injective x hEq)

/-- Every location of key `x` lies in the contiguous window
`[startSeg x * L, (startSeg x + arity) * L)` of span `arity * L` (`main.tex`, lines 246, 290). -/
theorem loc_mem_window (h : FuseHash cfg U) (j : Fin cfg.arity) (x : U) :
    (h.startSeg x).val * cfg.segmentLength ≤ (h.loc j x).val ∧
      (h.loc j x).val < ((h.startSeg x).val + cfg.arity) * cfg.segmentLength := by
  dsimp only [loc, FuseConfig.indexOf, seg]
  constructor
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  · have h1 : (h.startSeg x).val + j.val + 1 ≤ (h.startSeg x).val + cfg.arity := by
      have := j.isLt
      omega
    have h2 : ((h.startSeg x).val + j.val) * cfg.segmentLength + (h.offset j x).val <
        ((h.startSeg x).val + j.val + 1) * cfg.segmentLength := by
      have hmul : ((h.startSeg x).val + j.val + 1) * cfg.segmentLength =
          ((h.startSeg x).val + j.val) * cfg.segmentLength + cfg.segmentLength := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hmul]
      exact Nat.add_lt_add_left (h.offset j x).isLt _
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ h1)

/-- The distance between any two hash locations of the same key is strictly less than
`arity * segmentLength` (cache locality bound, `main.tex`, lines 246, 290). -/
theorem loc_dist_lt (h : FuseHash cfg U) (j₁ j₂ : Fin cfg.arity) (x : U) :
    |((h.loc j₁ x).val : ℤ) - ((h.loc j₂ x).val : ℤ)| <
      (cfg.arity * cfg.segmentLength : ℤ) := by
  have ⟨h1lo, h1hi⟩ := h.loc_mem_window j₁ x
  have ⟨h2lo, h2hi⟩ := h.loc_mem_window j₂ x
  rw [abs_lt]
  have h1lo' : ((h.startSeg x).val * cfg.segmentLength : ℤ) ≤ ((h.loc j₁ x).val : ℤ) := by
    exact_mod_cast h1lo
  have h1hi' : ((h.loc j₁ x).val : ℤ) <
      (((h.startSeg x).val + cfg.arity) * cfg.segmentLength : ℤ) := by
    exact_mod_cast h1hi
  have h2lo' : ((h.startSeg x).val * cfg.segmentLength : ℤ) ≤ ((h.loc j₂ x).val : ℤ) := by
    exact_mod_cast h2lo
  have h2hi' : ((h.loc j₂ x).val : ℤ) <
      (((h.startSeg x).val + cfg.arity) * cfg.segmentLength : ℤ) := by
    exact_mod_cast h2hi
  constructor <;> nlinarith

/-- When `segmentCount = arity`, every key has starting segment `0`, so the binary fuse filter
reduces identically to the `arity`-way partitioned xor filter (`main.tex`, lines 241–242). -/
theorem startSeg_eq_zero_of_segmentCount_eq_arity (h : FuseHash cfg U)
    (hEq : cfg.segmentCount = cfg.arity) (x : U) :
    (h.startSeg x).val = 0 := by
  have hlt := (h.startSeg x).isLt
  dsimp only [FuseConfig.startSegmentCount] at hlt
  omega

/-- Reduction to xor filter indexing when `segmentCount = arity`: `h.loc j x` is simply
`j * segmentLength + offset j x` (`main.tex`, lines 241–242). -/
theorem loc_val_of_segmentCount_eq_arity (h : FuseHash cfg U)
    (hEq : cfg.segmentCount = cfg.arity) (j : Fin cfg.arity) (x : U) :
    (h.loc j x).val = j.val * cfg.segmentLength + (h.offset j x).val := by
  dsimp only [loc, FuseConfig.indexOf, seg]
  rw [h.startSeg_eq_zero_of_segmentCount_eq_arity hEq x, Nat.zero_add]

/-- The finite set of all `arity` array locations assigned to key `x`. -/
@[expose] def locSet (h : FuseHash cfg U) (x : U) : Finset (Fin cfg.arrayLength) :=
  Finset.univ.image (fun j : Fin cfg.arity ↦ h.loc j x)

/-- Membership in `locSet h x` holds iff `i` is `h.loc j x` for some `j`. -/
theorem mem_locSet_iff (h : FuseHash cfg U) (x : U) (i : Fin cfg.arrayLength) :
    i ∈ h.locSet x ↔ ∃ j : Fin cfg.arity, h.loc j x = i := by
  simp only [locSet, Finset.mem_image, Finset.mem_univ, true_and]

/-- Every key occupies exactly `cfg.arity` distinct array locations. -/
theorem card_locSet (h : FuseHash cfg U) (x : U) :
    (h.locSet x).card = cfg.arity := by
  rw [locSet, Finset.card_image_of_injective _ (h.loc_injective x), Finset.card_fin]

end FuseHash

/-! ### XOR Fold and Binary Fuse Filter Structure -/

/-- Bitwise XOR of a family of values `f : Fin r → W` over any `LawfulXor` type `W`. -/
@[expose] def xorFin {r : ℕ} {W : Type*} [XorOp W] [Zero W] (f : Fin r → W) : W :=
  (List.finRange r).foldl (fun acc j ↦ acc ^^^ f j) 0

/-- `xorFin` of the constant-zero family is `0`. -/
theorem xorFin_zero {r : ℕ} {W : Type*} [XorOp W] [Zero W] [LawfulXor W] :
    xorFin (fun _ : Fin r ↦ (0 : W)) = 0 := by
  dsimp only [xorFin]
  have hgen : ∀ (l : List (Fin r)), l.foldl (fun acc _ ↦ acc ^^^ (0 : W)) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ t ih =>
      rw [List.foldl_cons, LawfulXor.xor_zero]
      exact ih
  exact hgen (List.finRange r)

/-- `xorFin` unfolds to a left fold over `List.finRange r`. -/
theorem xorFin_eq_foldl {r : ℕ} {W : Type*} [XorOp W] [Zero W] (f : Fin r → W) :
    xorFin f = (List.finRange r).foldl (fun acc j ↦ acc ^^^ f j) 0 := rfl

/-- Helper relating `List.foldl` with an arbitrary initial accumulator to `0`. -/
private theorem foldl_xor_acc {α W : Type*} [XorOp W] [Zero W] [LawfulXor W]
    (l : List α) (f : α → W) (init : W) :
    l.foldl (fun acc a ↦ acc ^^^ f a) init = init ^^^ l.foldl (fun acc a ↦ acc ^^^ f a) 0 := by
  induction l generalizing init with
  | nil => simp [xor_zero]
  | cons a t ih =>
    simp only [List.foldl_cons, zero_xor]
    rw [ih (init ^^^ f a), ih (f a), xor_assoc]

/-- `xorFin` agrees with `Finset.fold XorOp.xor 0 f Finset.univ`. -/
theorem xorFin_eq_finset_fold {r : ℕ} {W : Type*} [XorOp W] [Zero W] [LawfulXor W]
    (f : Fin r → W) :
    xorFin f = Finset.univ.fold XorOp.xor 0 f := by
  dsimp only [xorFin]
  have hperm : (List.finRange r : Multiset (Fin r)) = Finset.univ.val := rfl
  have hfold : ∀ (l : List (Fin r)),
      l.foldl (fun acc j ↦ acc ^^^ f j) 0 = (l.map f).foldr XorOp.xor 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.foldl_cons, zero_xor, foldl_xor_acc, ih, List.map_cons, List.foldr_cons]
      rfl
  rw [hfold]
  have hms : (Finset.univ : Finset (Fin r)).fold XorOp.xor 0 f =
      ((Finset.univ : Finset (Fin r)).val.map f).fold XorOp.xor 0 := rfl
  rw [hms, ← hperm, Multiset.map_coe]
  rfl

/-- Replacing one entry of `f : Fin r → W` at index `j₀` XORs `xorFin f` by `f j₀ ^^^ v`. -/
theorem xorFin_update {r : ℕ} {W : Type*} [XorOp W] [Zero W] [LawfulXor W]
    (f : Fin r → W) (j₀ : Fin r) (v : W) :
    xorFin (Function.update f j₀ v) = xorFin f ^^^ f j₀ ^^^ v := by
  rw [xorFin_eq_finset_fold, xorFin_eq_finset_fold]
  have huniv : (Finset.univ : Finset (Fin r)) = insert j₀ (Finset.univ.erase j₀) := by
    rw [Finset.insert_erase (Finset.mem_univ j₀)]
  rw [huniv]
  have hnotmem : j₀ ∉ Finset.univ.erase j₀ := Finset.notMem_erase j₀ _
  rw [Finset.fold_insert hnotmem, Finset.fold_insert hnotmem]
  have hcongr :
      (Finset.univ.erase j₀).fold XorOp.xor 0 (Function.update f j₀ v) =
        (Finset.univ.erase j₀).fold XorOp.xor 0 f := by
    refine Finset.fold_congr fun j hj ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) v f
  rw [hcongr, Function.update_self]
  set rest := (Finset.univ.erase j₀).fold XorOp.xor 0 f
  calc
    v ^^^ rest = (f j₀ ^^^ rest) ^^^ f j₀ ^^^ v := by
      rw [LawfulXor.xor_comm (f j₀) rest, LawfulXor.xor_assoc rest (f j₀) (f j₀),
        LawfulXor.xor_self, LawfulXor.xor_zero, LawfulXor.xor_comm]

/-- Pointwise XOR of two families distributes across `xorFin`. -/
theorem xorFin_xor {r : ℕ} {W : Type*} [XorOp W] [Zero W] [LawfulXor W] (f g : Fin r → W) :
    xorFin (fun j ↦ f j ^^^ g j) = xorFin f ^^^ xorFin g := by
  rw [xorFin_eq_finset_fold, xorFin_eq_finset_fold, xorFin_eq_finset_fold]
  have h := Finset.fold_op_distrib (op := XorOp.xor) (s := Finset.univ)
    (b₁ := (0 : W)) (b₂ := 0) (f := f) (g := g)
  change Finset.fold XorOp.xor ((0 : W) ^^^ 0) (fun x ↦ f x ^^^ g x) Finset.univ =
    Finset.fold XorOp.xor 0 f Finset.univ ^^^ Finset.fold XorOp.xor 0 g Finset.univ at h
  rwa [LawfulXor.xor_zero] at h

/-- Explicit 3-wise formula for `xorFin` (`main.tex`, lines 233, 332). -/
theorem xorFin_three {W : Type*} [XorOp W] [Zero W] [LawfulXor W] (f : Fin 3 → W) :
    xorFin f = f 0 ^^^ f 1 ^^^ f 2 := by
  simp [xorFin, List.finRange, zero_xor]

/-- Explicit 4-wise formula for `xorFin` (`main.tex`, line 248). -/
theorem xorFin_four {W : Type*} [XorOp W] [Zero W] [LawfulXor W] (f : Fin 4 → W) :
    xorFin f = f 0 ^^^ f 1 ^^^ f 2 ^^^ f 3 := by
  simp [xorFin, List.finRange, zero_xor]

/-- XOR aggregate of a table `H` over the `cfg.arity` hash locations of key `x`. -/
@[expose] def xorAt {cfg : FuseConfig} {U W : Type*} [XorOp W] [Zero W]
    (h : FuseHash cfg U) (H : Fin cfg.arrayLength → W) (x : U) : W :=
  xorFin (fun j ↦ H (h.loc j x))

/-- `xorAt` depends only on the table values at `h.loc j x`. -/
theorem xorAt_congr {cfg : FuseConfig} {U W : Type*} [XorOp W] [Zero W]
    {h : FuseHash cfg U} {H₁ H₂ : Fin cfg.arrayLength → W} {x : U}
    (hEq : ∀ j : Fin cfg.arity, H₁ (h.loc j x) = H₂ (h.loc j x)) :
    xorAt h H₁ x = xorAt h H₂ x := by
  dsimp only [xorAt]
  congr 1
  exact funext hEq

/-- If two keys map to the same hash locations, their `xorAt` aggregates coincide. -/
theorem xorAt_eq_of_loc_eq {cfg : FuseConfig} {U W : Type*} [XorOp W] [Zero W]
    {h : FuseHash cfg U} (H : Fin cfg.arrayLength → W) {x y : U}
    (hEq : ∀ j : Fin cfg.arity, h.loc j x = h.loc j y) :
    xorAt h H x = xorAt h H y := by
  dsimp only [xorAt]
  congr 1
  exact funext fun j ↦ congrArg H (hEq j)

/-- If every table entry read by key `x` is `0`, then `xorAt h H x = 0`. -/
theorem xorAt_eq_zero_of_forall_zero {cfg : FuseConfig} {U W : Type*} [XorOp W] [Zero W]
    [LawfulXor W] {h : FuseHash cfg U} {H : Fin cfg.arrayLength → W} {x : U}
    (hz : ∀ j : Fin cfg.arity, H (h.loc j x) = 0) :
    xorAt h H x = 0 := by
  have h0 : xorAt h (fun _ ↦ (0 : W)) x = 0 := xorFin_zero
  exact (xorAt_congr hz).trans h0

/-- Express `xorAt` directly in terms of `xorFin`. -/
theorem xorAt_eq_xorFin {cfg : FuseConfig} {U W : Type*} [XorOp W] [Zero W]
    (h : FuseHash cfg U) (H : Fin cfg.arrayLength → W) (x : U) :
    xorAt h H x = xorFin (fun j ↦ H (h.loc j x)) := rfl

/-- Updating `H` at a location `i = h.loc j₀ x` changes `xorAt h H x` by `H i ^^^ v`. -/
theorem xorAt_update_of_eq {cfg : FuseConfig} {U W : Type*} [XorOp W] [Zero W] [LawfulXor W]
    (h : FuseHash cfg U) (H : Fin cfg.arrayLength → W) (x : U) (j₀ : Fin cfg.arity) (v : W) :
    xorAt h (Function.update H (h.loc j₀ x) v) x =
      xorAt h H x ^^^ H (h.loc j₀ x) ^^^ v := by
  have hfun : (fun j : Fin cfg.arity ↦ Function.update H (h.loc j₀ x) v (h.loc j x)) =
      Function.update (fun j ↦ H (h.loc j x)) j₀ v := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne (h.loc_ne_of_ne x hj)]
  dsimp only [xorAt]
  rw [hfun, xorFin_update]

/-- Updating `H` at a location `i` not among `h.loc j x` leaves `xorAt h H x` unchanged. -/
theorem xorAt_update_of_forall_ne {cfg : FuseConfig} {U W : Type*} [XorOp W] [Zero W]
    (h : FuseHash cfg U) (H : Fin cfg.arrayLength → W) (x : U) {i : Fin cfg.arrayLength}
    (hi : ∀ j : Fin cfg.arity, h.loc j x ≠ i) (v : W) :
    xorAt h (Function.update H i v) x = xorAt h H x := by
  have hfun : (fun j : Fin cfg.arity ↦ Function.update H i v (h.loc j x)) =
      (fun j ↦ H (h.loc j x)) := by
    funext j
    exact Function.update_of_ne (hi j) v H
  dsimp only [xorAt]
  rw [hfun]

/-- A constructed binary fuse filter (`main.tex`, lines 208–209, 233): a consecutive-segment hash
family, a `k`-bit fingerprint function, and the array `H` of `k`-bit words. -/
@[ext]
structure BinaryFuseFilter (cfg : FuseConfig) (U : Type*) (k : ℕ) where
  /-- Consecutive-segment hash functions mapping keys to `cfg.arity` array locations. -/
  hash : FuseHash cfg U
  /-- `k`-bit fingerprint function `F : U → BitVec k`. -/
  fingerprint : U → BitVec k
  /-- Array `H` of `k`-bit fingerprint entries. -/
  table : Fin cfg.arrayLength → BitVec k

namespace BinaryFuseFilter

variable {cfg : FuseConfig} {U : Type*} {k : ℕ}

/-- Retrieve the aggregate XOR of the `cfg.arity` table entries for key `x`. -/
@[expose] def eval (bf : BinaryFuseFilter cfg U k) (x : U) : BitVec k :=
  xorAt bf.hash bf.table x

/-- `bf.eval x` equals `xorAt bf.hash bf.table x`. -/
theorem eval_eq_xorAt (bf : BinaryFuseFilter cfg U k) (x : U) :
    bf.eval x = xorAt bf.hash bf.table x := rfl

/-- Query whether key `x` is reported as present in the filter (`main.tex`, line 233). -/
@[expose] def query (bf : BinaryFuseFilter cfg U k) (x : U) : Bool :=
  decide (bf.eval x = bf.fingerprint x)

/-- Total storage of the fingerprint array in bits (`arrayLength * k`). -/
@[expose] def totalBits (_bf : BinaryFuseFilter cfg U k) : ℕ :=
  cfg.arrayLength * k

/-- Characterization of a positive membership query. -/
theorem query_eq_true_iff (bf : BinaryFuseFilter cfg U k) (x : U) :
    bf.query x = true ↔ bf.eval x = bf.fingerprint x := by
  simp only [query, decide_eq_true_eq]

/-- Explicit 3-wise query evaluation matching `H[h₀(x)] xor H[h₁(x)] xor H[h₂(x)]`
(`main.tex`, lines 233, 332). -/
theorem eval_three {cfg3 : FuseConfig} (h3 : cfg3.arity = 3)
    (bf : BinaryFuseFilter cfg3 U k) (x : U) :
    bf.eval x =
      bf.table (bf.hash.loc ⟨0, by omega⟩ x) ^^^
      bf.table (bf.hash.loc ⟨1, by omega⟩ x) ^^^
      bf.table (bf.hash.loc ⟨2, by omega⟩ x) := by
  cases cfg3 with
  | mk arity segLog segCnt hpos hle =>
    dsimp only at h3
    subst h3
    exact xorFin_three (fun j ↦ bf.table (bf.hash.loc j x))

/-- Explicit 4-wise query evaluation matching `H[h₀(x)] xor H[h₁(x)] xor H[h₂(x)] xor H[h₃(x)]`
(`main.tex`, line 248). -/
theorem eval_four {cfg4 : FuseConfig} (h4 : cfg4.arity = 4)
    (bf : BinaryFuseFilter cfg4 U k) (x : U) :
    bf.eval x =
      bf.table (bf.hash.loc ⟨0, by omega⟩ x) ^^^
      bf.table (bf.hash.loc ⟨1, by omega⟩ x) ^^^
      bf.table (bf.hash.loc ⟨2, by omega⟩ x) ^^^
      bf.table (bf.hash.loc ⟨3, by omega⟩ x) := by
  cases cfg4 with
  | mk arity segLog segCnt hpos hle =>
    dsimp only at h4
    subst h4
    exact xorFin_four (fun j ↦ bf.table (bf.hash.loc j x))

end BinaryFuseFilter

/-! ### Counter-and-XOR-Mask Set Representation (`main.tex`, lines 292–295) -/

/-- Practical counter-and-XOR-mask representation of a set of keys (`main.tex`, lines 292–295).
Adding a key increments `count` and XORs it into `mask`; removing a key decrements `count` and
XORs it out of `mask`; when `count = 1`, `mask` holds the unique key. -/
@[ext]
structure XorSetSlot (α : Type*) where
  /-- Number of keys currently stored in this slot. -/
  count : ℕ
  /-- Bitwise XOR of all keys currently stored in this slot. -/
  mask : α
  deriving DecidableEq

namespace XorSetSlot

section Basic

variable {α : Type*}

/-- Test whether the slot currently represents a singleton set (`count == 1`). -/
@[expose] def isSingleton (slot : XorSetSlot α) : Bool :=
  slot.count == 1

/-- `isSingleton` is Boolean equality `slot.count == 1`. -/
theorem isSingleton_eq_beq (slot : XorSetSlot α) :
    slot.isSingleton = (slot.count == 1) := rfl

/-- When `slot.count = 1`, `slot.isSingleton = true`. -/
theorem isSingleton_eq_true_of_count_eq_one {slot : XorSetSlot α} (h1 : slot.count = 1) :
    slot.isSingleton = true := by
  simp only [isSingleton, h1, beq_self_eq_true]

/-- When `slot.count ≠ 1`, `slot.isSingleton = false`. -/
theorem isSingleton_eq_false_of_count_ne_one {slot : XorSetSlot α} (hne : slot.count ≠ 1) :
    slot.isSingleton = false := by
  simp only [isSingleton]
  exact beq_false_of_ne hne

end Basic

variable {α : Type*} [XorOp α] [Zero α]

/-- Empty slot with counter `0` and mask `0`. -/
@[expose] def empty : XorSetSlot α :=
  ⟨0, 0⟩

/-- Add key `x` by incrementing the counter and XORing `x` into `mask`. -/
@[expose] def add (slot : XorSetSlot α) (x : α) : XorSetSlot α :=
  ⟨slot.count + 1, slot.mask ^^^ x⟩

/-- Remove key `x` by decrementing the counter and XORing `x` with `mask`. -/
@[expose] def remove (slot : XorSetSlot α) (x : α) : XorSetSlot α :=
  ⟨slot.count - 1, slot.mask ^^^ x⟩

/-- Representation invariant: `slot` accurately encodes the finite key set `s`. -/
def Represents [LawfulXor α] (slot : XorSetSlot α) (s : Finset α) : Prop :=
  slot.count = s.card ∧ slot.mask = s.fold XorOp.xor 0 id

/-- Characterization of `Represents` in terms of `count` and `mask`. -/
theorem represents_iff [LawfulXor α] (slot : XorSetSlot α) (s : Finset α) :
    slot.Represents s ↔ slot.count = s.card ∧ slot.mask = s.fold XorOp.xor 0 id :=
  Iff.rfl

/-- A represented slot's counter equals the cardinality of the set. -/
theorem Represents.count_eq [LawfulXor α] {slot : XorSetSlot α} {s : Finset α}
    (hrep : slot.Represents s) :
    slot.count = s.card :=
  hrep.1

/-- A represented slot's mask equals the XOR fold of the set. -/
theorem Represents.mask_eq [LawfulXor α] {slot : XorSetSlot α} {s : Finset α}
    (hrep : slot.Represents s) :
    slot.mask = s.fold XorOp.xor 0 id :=
  hrep.2

/-- The empty slot represents `∅`. -/
theorem represents_empty [LawfulXor α] :
    (empty : XorSetSlot α).Represents ∅ := by
  exact ⟨rfl, rfl⟩

/-- Inserting a fresh key `x ∉ s` preserves the counter-and-XOR-mask representation. -/
theorem represents_add [DecidableEq α] [LawfulXor α] {slot : XorSetSlot α} {s : Finset α}
    {x : α} (hrep : slot.Represents s) (hx : x ∉ s) :
    (slot.add x).Represents (insert x s) := by
  rcases hrep with ⟨hc, hm⟩
  refine ⟨?_, ?_⟩
  · simp only [add, hc, Finset.card_insert_of_notMem hx]
  · simp only [add, hm, Finset.fold_insert hx, id_eq]
    exact LawfulXor.xor_comm _ _

/-- Removing an existing key `x ∈ s` preserves the counter-and-XOR-mask representation. -/
theorem represents_remove [DecidableEq α] [LawfulXor α] {slot : XorSetSlot α} {s : Finset α}
    {x : α} (hrep : slot.Represents s) (hx : x ∈ s) :
    (slot.remove x).Represents (s.erase x) := by
  rcases hrep with ⟨hc, hm⟩
  refine ⟨?_, ?_⟩
  · simp only [remove, hc, Finset.card_erase_of_mem hx]
  · have hins : insert x (s.erase x) = s := Finset.insert_erase hx
    have hfold : s.fold XorOp.xor 0 id = x ^^^ (s.erase x).fold XorOp.xor 0 id := by
      conv_lhs => rw [← hins]
      exact Finset.fold_insert (Finset.notMem_erase x s)
    simp only [remove, hm, hfold]
    rw [LawfulXor.xor_comm x _, xor_cancel_right]

/-- When a represented slot has `count = 1`, `s` is the singleton `{slot.mask}` and `slot.mask`
recovers the unique element (`main.tex`, line 295). -/
theorem eq_singleton_mask_of_represents [LawfulXor α] {slot : XorSetSlot α} {s : Finset α}
    (hrep : slot.Represents s) (h1 : slot.count = 1) :
    s = {slot.mask} := by
  rcases hrep with ⟨hc, hm⟩
  have hcard : s.card = 1 := hc.symm.trans h1
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
  have hmask : slot.mask = a := by
    rw [hm, Finset.fold_singleton, id_eq]
    exact LawfulXor.xor_zero a
  rw [hmask]

/-- Singleton test `slot.isSingleton` matches `s.card = 1` under the representation invariant. -/
theorem isSingleton_eq_true_iff [LawfulXor α] {slot : XorSetSlot α} {s : Finset α}
    (hrep : slot.Represents s) :
    slot.isSingleton = true ↔ s.card = 1 := by
  simp only [isSingleton, beq_iff_eq, hrep.1]

end XorSetSlot

/-! ### Incidence Sets, Peeling Orders, and 2-Cores (`main.tex`, lines 216–225, 315–326) -/

/-- The set of keys in `R` that hash to array location `i` (`c[i]` in Algorithm 1). -/
@[expose] def incidentSet {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U) (R : Finset U)
    (i : Fin cfg.arrayLength) : Finset U :=
  R.filter (fun x ↦ ∃ j : Fin cfg.arity, h.loc j x = i)

/-- Membership characterization of `incidentSet`. -/
theorem mem_incidentSet_iff {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U) (R : Finset U)
    (i : Fin cfg.arrayLength) (x : U) :
    x ∈ incidentSet h R i ↔ x ∈ R ∧ ∃ j : Fin cfg.arity, h.loc j x = i := by
  simp only [incidentSet, Finset.mem_filter]

/-- `incidentSet` on the empty key set is empty. -/
@[simp]
theorem incidentSet_empty {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U)
    (i : Fin cfg.arrayLength) :
    incidentSet h ∅ i = ∅ := by
  simp only [incidentSet, Finset.filter_empty]

/-- Erasing a key `x` from `R` erases `x` from every incidence set `c[i]`. -/
theorem incidentSet_erase {cfg : FuseConfig} {U : Type*} [DecidableEq U] (h : FuseHash cfg U)
    (R : Finset U) (x : U) (i : Fin cfg.arrayLength) :
    incidentSet h (R.erase x) i = (incidentSet h R i).erase x := by
  ext y
  simp only [mem_incidentSet_iff, Finset.mem_erase]
  tauto

/-- Erasing a key `x` that does not hash to `i` leaves `incidentSet h R i` unchanged. -/
theorem incidentSet_erase_of_forall_ne {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (R : Finset U) {x : U} {i : Fin cfg.arrayLength}
    (hi : ∀ j : Fin cfg.arity, h.loc j x ≠ i) :
    incidentSet h (R.erase x) i = incidentSet h R i := by
  rw [incidentSet_erase, Finset.erase_eq_of_notMem]
  intro hmem
  rcases (mem_incidentSet_iff h R i x).mp hmem with ⟨_, j, hj⟩
  exact hi j hj

/-- Monotonicity of incidence sets under key-set inclusion. -/
theorem incidentSet_subset_incidentSet {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U)
    {T R : Finset U} (hTR : T ⊆ R) (i : Fin cfg.arrayLength) :
    incidentSet h T i ⊆ incidentSet h R i :=
  Finset.filter_subset_filter _ hTR

/-- A valid peeling order (`main.tex`, lines 217–218): an ordering `order` of the keys of `S`,
pairing each key `x` with one primary location `i ∈ {h_0(x), …, h_{r-1}(x)}`, such that no later
key in `order` is mapped to the primary location of an earlier key. -/
structure IsPeelingOrder {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (S : Finset U) (order : List (U × Fin cfg.arrayLength)) : Prop where
  /-- Keys appear without duplicates. -/
  keys_nodup : (order.map Prod.fst).Nodup
  /-- The keys in `order` are precisely the elements of `S`. -/
  keys_toFinset : (order.map Prod.fst).toFinset = S
  /-- Each key's primary location is one of its `cfg.arity` hash locations. -/
  primary_mem : ∀ p ∈ order, ∃ j : Fin cfg.arity, h.loc j p.1 = p.2
  /-- No later key hashes to the primary location of an earlier key (`main.tex`, line 218). -/
  no_later_hit : order.Pairwise (fun a b ↦ ∀ j : Fin cfg.arity, h.loc j b.1 ≠ a.2)

/-- Every peeling order assigns pairwise distinct primary locations (injective assignment,
`main.tex`, lines 216, 225). -/
theorem IsPeelingOrder.primary_nodup {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    {h : FuseHash cfg U} {S : Finset U} {order : List (U × Fin cfg.arrayLength)}
    (ho : IsPeelingOrder h S order) :
    (order.map Prod.snd).Nodup := by
  rw [List.nodup_map_iff_inj_on]
  · have hpw := ho.no_later_hit
    rw [List.pairwise_iff_getElem] at hpw
    intro a ha b hb hEq
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
    by_contra hne
    have hidxNe : ia ≠ ib := fun hidx ↦ hne (by subst hidx; rfl)
    rcases lt_or_gt_of_ne hidxNe with hlt | hgt
    · obtain ⟨j, hj⟩ := ho.primary_mem order[ib] (List.getElem_mem hib)
      exact hpw ia ib hia hib hlt j (hj.trans hEq.symm)
    · obtain ⟨j, hj⟩ := ho.primary_mem order[ia] (List.getElem_mem hia)
      exact hpw ib ia hib hia hgt j (hj.trans hEq)
  · exact ho.keys_nodup.of_map _

/-- A peeling order has length equal to `S.card`. -/
theorem IsPeelingOrder.length_eq_card {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    {h : FuseHash cfg U} {S : Finset U} {order : List (U × Fin cfg.arrayLength)}
    (ho : IsPeelingOrder h S order) :
    order.length = S.card := by
  rw [← ho.keys_toFinset, List.toFinset_card_of_nodup ho.keys_nodup, List.length_map]

/-- A nonempty subset `T` of keys forms a 2-core if no array location has degree `1` in `T`
(equivalently, every location incident to `T` is hit by at least `2` keys in `T`). -/
def IsTwoCore {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U) (T : Finset U) : Prop :=
  T.Nonempty ∧ ∀ i : Fin cfg.arrayLength, (incidentSet h T i).card ≠ 1

/-- Construct an `IsTwoCore` proof from nonemptiness and absence of degree-1 locations. -/
theorem isTwoCore_mk {cfg : FuseConfig} {U : Type*} {h : FuseHash cfg U} {T : Finset U}
    (hne : T.Nonempty) (hdeg : ∀ i : Fin cfg.arrayLength, (incidentSet h T i).card ≠ 1) :
    IsTwoCore h T :=
  ⟨hne, hdeg⟩

/-- Every 2-core is nonempty. -/
theorem IsTwoCore.nonempty {cfg : FuseConfig} {U : Type*} {h : FuseHash cfg U} {T : Finset U}
    (hT : IsTwoCore h T) :
    T.Nonempty :=
  hT.1

/-- No array location has degree `1` in a 2-core. -/
theorem IsTwoCore.card_incidentSet_ne_one {cfg : FuseConfig} {U : Type*} {h : FuseHash cfg U}
    {T : Finset U} (hT : IsTwoCore h T) (i : Fin cfg.arrayLength) :
    (incidentSet h T i).card ≠ 1 :=
  hT.2 i

/-- Every location incident to a key in a 2-core `T` is hit by at least two keys in `T`. -/
theorem IsTwoCore.two_le_card_incidentSet {cfg : FuseConfig} {U : Type*} {h : FuseHash cfg U}
    {T : Finset U} (hT : IsTwoCore h T) {x : U} (hx : x ∈ T) (j : Fin cfg.arity) :
    2 ≤ (incidentSet h T (h.loc j x)).card := by
  have hmem : x ∈ incidentSet h T (h.loc j x) :=
    (mem_incidentSet_iff h T (h.loc j x) x).mpr ⟨hx, j, rfl⟩
  have hpos : 0 < (incidentSet h T (h.loc j x)).card := Finset.card_pos.mpr ⟨x, hmem⟩
  have hne1 : (incidentSet h T (h.loc j x)).card ≠ 1 := hT.2 (h.loc j x)
  omega

/-- A key set `S` is peelable under `h` iff it contains no nonempty 2-core. -/
def IsPeelable {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U) (S : Finset U) : Prop :=
  ∀ T : Finset U, T ⊆ S → ¬ IsTwoCore h T

/-- Characterization of `IsPeelable` as the absence of any nonempty 2-core inside `S`. -/
theorem isPeelable_iff {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U) (S : Finset U) :
    IsPeelable h S ↔ ∀ T : Finset U, T ⊆ S → ¬ IsTwoCore h T :=
  Iff.rfl

/-- A peelable key set contains no nonempty 2-core. -/
theorem IsPeelable.not_isTwoCore {cfg : FuseConfig} {U : Type*} {h : FuseHash cfg U}
    {S : Finset U} (hS : IsPeelable h S) {T : Finset U} (hTS : T ⊆ S) :
    ¬ IsTwoCore h T :=
  hS T hTS

/-- Any subset of a peelable key set is peelable. -/
theorem IsPeelable.subset {cfg : FuseConfig} {U : Type*} {h : FuseHash cfg U}
    {S S' : Finset U} (hS : IsPeelable h S) (hsub : S' ⊆ S) :
    IsPeelable h S' :=
  fun T hT ↦ hS T (hT.trans hsub)

/-- The empty key set is vacuously peelable. -/
theorem isPeelable_empty {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U) :
    IsPeelable h ∅ := by
  intro T hT hcore
  exact hcore.1.ne_empty (Finset.subset_empty.mp hT)

end Papers.arxiv_2201_01174
