module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Verified Farkas Branch-and-Bound Checker for `T_{4,4}(9) ≤ 69` (`arXiv:2203.02283`)

This module defines the `Nat`-only branch-and-bound Farkas certificate verifier (`CertLeaf`,
`CertTree`, `TreeState`, `checkState`) and proves its soundness theorem `checkState_sound` under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_02283

/-! ### 1. Fixed-Width Tree Arrays and Subset Tables -/

/-- 16-element flat record for fast kernel projection. -/
structure B16 (α : Type) where
  /-- Entry 0. -/ x0 : α
  /-- Entry 1. -/ x1 : α
  /-- Entry 2. -/ x2 : α
  /-- Entry 3. -/ x3 : α
  /-- Entry 4. -/ x4 : α
  /-- Entry 5. -/ x5 : α
  /-- Entry 6. -/ x6 : α
  /-- Entry 7. -/ x7 : α
  /-- Entry 8. -/ x8 : α
  /-- Entry 9. -/ x9 : α
  /-- Entry 10. -/ x10 : α
  /-- Entry 11. -/ x11 : α
  /-- Entry 12. -/ x12 : α
  /-- Entry 13. -/ x13 : α
  /-- Entry 14. -/ x14 : α
  /-- Entry 15. -/ x15 : α

/-- 8-block record indexing up to 128 elements. -/
structure B8 (α : Type) where
  /-- Block 0. -/ b0 : α
  /-- Block 1. -/ b1 : α
  /-- Block 2. -/ b2 : α
  /-- Block 3. -/ b3 : α
  /-- Block 4. -/ b4 : α
  /-- Block 5. -/ b5 : α
  /-- Block 6. -/ b6 : α
  /-- Block 7. -/ b7 : α

/-- 9-element record indexed by `Fin 9`. -/
structure V9 where
  /-- Entry 0. -/ v0 : Nat := 0
  /-- Entry 1. -/ v1 : Nat := 0
  /-- Entry 2. -/ v2 : Nat := 0
  /-- Entry 3. -/ v3 : Nat := 0
  /-- Entry 4. -/ v4 : Nat := 0
  /-- Entry 5. -/ v5 : Nat := 0
  /-- Entry 6. -/ v6 : Nat := 0
  /-- Entry 7. -/ v7 : Nat := 0
  /-- Entry 8. -/ v8 : Nat := 0

/-- All-zero `B16 Nat` block. -/
@[expose] def zB16 : B16 Nat :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- All-zero `B8 (B16 Nat)`. -/
@[expose] def zB8 : B8 (B16 Nat) :=
  ⟨zB16, zB16, zB16, zB16, zB16, zB16, zB16, zB16⟩

/-- All-zero `V9`. -/
@[expose] def zV9 : V9 := V9.mk 0 0 0 0 0 0 0 0 0

/-- Read entry `r` from a `B16`. -/
@[expose] def b16Get {α : Type} (b : B16 α) (r : Nat) : α :=
  match r with
  | 0 => b.x0 | 1 => b.x1 | 2 => b.x2 | 3 => b.x3
  | 4 => b.x4 | 5 => b.x5 | 6 => b.x6 | 7 => b.x7
  | 8 => b.x8 | 9 => b.x9 | 10 => b.x10 | 11 => b.x11
  | 12 => b.x12 | 13 => b.x13 | 14 => b.x14 | _ => b.x15

/-- Read entry `j` from a `B8 (B16 α)`. -/
@[expose] def b8Get {α : Type} (t : B8 (B16 α)) (j : Nat) : α :=
  let blk := match j / 16 with
    | 0 => t.b0 | 1 => t.b1 | 2 => t.b2 | 3 => t.b3
    | 4 => t.b4 | 5 => t.b5 | 6 => t.b6 | _ => t.b7
  b16Get blk (j % 16)

/-- Write entry `r` in a `B16 Nat`. -/
@[expose] def b16Set (b : B16 Nat) (r v : Nat) : B16 Nat :=
  match r with
  | 0 => { b with x0 := v } | 1 => { b with x1 := v }
  | 2 => { b with x2 := v } | 3 => { b with x3 := v }
  | 4 => { b with x4 := v } | 5 => { b with x5 := v }
  | 6 => { b with x6 := v } | 7 => { b with x7 := v }
  | 8 => { b with x8 := v } | 9 => { b with x9 := v }
  | 10 => { b with x10 := v } | 11 => { b with x11 := v }
  | 12 => { b with x12 := v } | 13 => { b with x13 := v }
  | 14 => { b with x14 := v } | _ => { b with x15 := v }

/-- Write entry `j` in a `B8 (B16 Nat)`. -/
@[expose] def b8Set (t : B8 (B16 Nat)) (j v : Nat) : B8 (B16 Nat) :=
  let r := j % 16
  match j / 16 with
  | 0 => { t with b0 := b16Set t.b0 r v } | 1 => { t with b1 := b16Set t.b1 r v }
  | 2 => { t with b2 := b16Set t.b2 r v } | 3 => { t with b3 := b16Set t.b3 r v }
  | 4 => { t with b4 := b16Set t.b4 r v } | 5 => { t with b5 := b16Set t.b5 r v }
  | 6 => { t with b6 := b16Set t.b6 r v } | _ => { t with b7 := b16Set t.b7 r v }

/-- Read entry `i` from a `V9`. -/
@[expose] def v9Get (a : V9) (i : Nat) : Nat :=
  match i with
  | 0 => a.v0 | 1 => a.v1 | 2 => a.v2 | 3 => a.v3 | 4 => a.v4
  | 5 => a.v5 | 6 => a.v6 | 7 => a.v7 | _ => a.v8

/-- Write entry `i` in a `V9`. -/
@[expose] def v9Set (a : V9) (i v : Nat) : V9 :=
  match i with
  | 0 => { a with v0 := v } | 1 => { a with v1 := v } | 2 => { a with v2 := v }
  | 3 => { a with v3 := v } | 4 => { a with v4 := v } | 5 => { a with v5 := v }
  | 6 => { a with v6 := v } | 7 => { a with v7 := v } | _ => { a with v8 := v }

/-- Precomputed incidence information for a 5-subset `j < 126`. -/
structure JInfo where
  /-- Vertex 0. -/ v0 : Fin 9
  /-- Vertex 1. -/ v1 : Fin 9
  /-- Vertex 2. -/ v2 : Fin 9
  /-- Vertex 3. -/ v3 : Fin 9
  /-- Vertex 4. -/ v4 : Fin 9
  /-- 4-subset index 0. -/ s0 : Fin 126
  /-- 4-subset index 1. -/ s1 : Fin 126
  /-- 4-subset index 2. -/ s2 : Fin 126
  /-- 4-subset index 3. -/ s3 : Fin 126
  /-- 4-subset index 4. -/ s4 : Fin 126
  /-- Disjoint from `{0, 1, 2}`. -/ inN0 : Bool
  /-- Meets `{0, 1, 2, 3, 4}` in 4 vertices. -/ inC4 : Bool
  /-- Contains vertex `8`. -/ has8 : Bool

/-- Single-column contribution `(pos, neg)` to `min_x w_j x_j` for `l ≤ x_j ≤ u`. -/
@[expose] def colTerms (wp wn l u : Nat) : Nat × Nat :=
  if wn ≤ wp then ((wp - wn) * l, 0) else (0, (wn - wp) * u)

/-- Componentwise addition on `Nat × Nat`. -/
@[expose] def addP (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)

/-- Lookup table of 9-bit vertex masks for all 126 `4`-element subsets of `Fin 9`. -/
@[expose] def s4MaskB8 : B8 (B16 Nat) :=
  { b0 := ⟨15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71⟩
    b1 := ⟨75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113⟩
    b2 := ⟨114, 116, 120, 135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166⟩
    b3 := ⟨169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202, 204, 209, 210, 212⟩
    b4 := ⟨216, 225, 226, 228, 232, 240, 263, 267, 269, 270, 275, 277, 278, 281, 282, 284⟩
    b5 := ⟨291, 293, 294, 297, 298, 300, 305, 306, 308, 312, 323, 325, 326, 329, 330, 332⟩
    b6 := ⟨337, 338, 340, 344, 353, 354, 356, 360, 368, 387, 389, 390, 393, 394, 396, 401⟩
    b7 := ⟨402, 404, 408, 417, 418, 420, 424, 432, 449, 450, 452, 456, 464, 480, 0, 0⟩ }

/-- Lookup table of 9-bit vertex masks for all 126 `5`-element subsets of `Fin 9`. -/
@[expose] def s5MaskB8 : B8 (B16 Nat) :=
  { b0 := ⟨31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115⟩
    b1 := ⟨117, 118, 121, 122, 124, 143, 151, 155, 157, 158, 167, 171, 173, 174, 179, 181⟩
    b2 := ⟨182, 185, 186, 188, 199, 203, 205, 206, 211, 213, 214, 217, 218, 220, 227, 229⟩
    b3 := ⟨230, 233, 234, 236, 241, 242, 244, 248, 271, 279, 283, 285, 286, 295, 299, 301⟩
    b4 := ⟨302, 307, 309, 310, 313, 314, 316, 327, 331, 333, 334, 339, 341, 342, 345, 346⟩
    b5 := ⟨348, 355, 357, 358, 361, 362, 364, 369, 370, 372, 376, 391, 395, 397, 398, 403⟩
    b6 := ⟨405, 406, 409, 410, 412, 419, 421, 422, 425, 426, 428, 433, 434, 436, 440, 451⟩
    b7 := ⟨453, 454, 457, 458, 460, 465, 466, 468, 472, 481, 482, 484, 488, 496, 0, 0⟩ }

/-- Precomputed `JInfo` incidence records for all 126 `5`-element subsets of `Fin 9`. -/
@[expose] def jInfoTable : B8 (B16 JInfo) :=
  ⟨
    ⟨
      ⟨0, 1, 2, 3, 4, 0, 1, 2, 3, 4, false, false, false⟩,
      ⟨0, 1, 2, 3, 5, 0, 5, 6, 7, 8, false, true, false⟩,
      ⟨0, 1, 2, 4, 5, 1, 5, 9, 10, 11, false, true, false⟩,
      ⟨0, 1, 3, 4, 5, 2, 6, 9, 12, 13, false, true, false⟩,
      ⟨0, 2, 3, 4, 5, 3, 7, 10, 12, 14, false, true, false⟩,
      ⟨1, 2, 3, 4, 5, 4, 8, 11, 13, 14, false, true, false⟩,
      ⟨0, 1, 2, 3, 6, 0, 15, 16, 17, 18, false, true, false⟩,
      ⟨0, 1, 2, 4, 6, 1, 15, 19, 20, 21, false, true, false⟩,
      ⟨0, 1, 3, 4, 6, 2, 16, 19, 22, 23, false, true, false⟩,
      ⟨0, 2, 3, 4, 6, 3, 17, 20, 22, 24, false, true, false⟩,
      ⟨1, 2, 3, 4, 6, 4, 18, 21, 23, 24, false, true, false⟩,
      ⟨0, 1, 2, 5, 6, 5, 15, 25, 26, 27, false, false, false⟩,
      ⟨0, 1, 3, 5, 6, 6, 16, 25, 28, 29, false, false, false⟩,
      ⟨0, 2, 3, 5, 6, 7, 17, 26, 28, 30, false, false, false⟩,
      ⟨1, 2, 3, 5, 6, 8, 18, 27, 29, 30, false, false, false⟩,
      ⟨0, 1, 4, 5, 6, 9, 19, 25, 31, 32, false, false, false⟩
    ⟩,
    ⟨
      ⟨0, 2, 4, 5, 6, 10, 20, 26, 31, 33, false, false, false⟩,
      ⟨1, 2, 4, 5, 6, 11, 21, 27, 32, 33, false, false, false⟩,
      ⟨0, 3, 4, 5, 6, 12, 22, 28, 31, 34, false, false, false⟩,
      ⟨1, 3, 4, 5, 6, 13, 23, 29, 32, 34, false, false, false⟩,
      ⟨2, 3, 4, 5, 6, 14, 24, 30, 33, 34, false, false, false⟩,
      ⟨0, 1, 2, 3, 7, 0, 35, 36, 37, 38, false, true, false⟩,
      ⟨0, 1, 2, 4, 7, 1, 35, 39, 40, 41, false, true, false⟩,
      ⟨0, 1, 3, 4, 7, 2, 36, 39, 42, 43, false, true, false⟩,
      ⟨0, 2, 3, 4, 7, 3, 37, 40, 42, 44, false, true, false⟩,
      ⟨1, 2, 3, 4, 7, 4, 38, 41, 43, 44, false, true, false⟩,
      ⟨0, 1, 2, 5, 7, 5, 35, 45, 46, 47, false, false, false⟩,
      ⟨0, 1, 3, 5, 7, 6, 36, 45, 48, 49, false, false, false⟩,
      ⟨0, 2, 3, 5, 7, 7, 37, 46, 48, 50, false, false, false⟩,
      ⟨1, 2, 3, 5, 7, 8, 38, 47, 49, 50, false, false, false⟩,
      ⟨0, 1, 4, 5, 7, 9, 39, 45, 51, 52, false, false, false⟩,
      ⟨0, 2, 4, 5, 7, 10, 40, 46, 51, 53, false, false, false⟩
    ⟩,
    ⟨
      ⟨1, 2, 4, 5, 7, 11, 41, 47, 52, 53, false, false, false⟩,
      ⟨0, 3, 4, 5, 7, 12, 42, 48, 51, 54, false, false, false⟩,
      ⟨1, 3, 4, 5, 7, 13, 43, 49, 52, 54, false, false, false⟩,
      ⟨2, 3, 4, 5, 7, 14, 44, 50, 53, 54, false, false, false⟩,
      ⟨0, 1, 2, 6, 7, 15, 35, 55, 56, 57, false, false, false⟩,
      ⟨0, 1, 3, 6, 7, 16, 36, 55, 58, 59, false, false, false⟩,
      ⟨0, 2, 3, 6, 7, 17, 37, 56, 58, 60, false, false, false⟩,
      ⟨1, 2, 3, 6, 7, 18, 38, 57, 59, 60, false, false, false⟩,
      ⟨0, 1, 4, 6, 7, 19, 39, 55, 61, 62, false, false, false⟩,
      ⟨0, 2, 4, 6, 7, 20, 40, 56, 61, 63, false, false, false⟩,
      ⟨1, 2, 4, 6, 7, 21, 41, 57, 62, 63, false, false, false⟩,
      ⟨0, 3, 4, 6, 7, 22, 42, 58, 61, 64, false, false, false⟩,
      ⟨1, 3, 4, 6, 7, 23, 43, 59, 62, 64, false, false, false⟩,
      ⟨2, 3, 4, 6, 7, 24, 44, 60, 63, 64, false, false, false⟩,
      ⟨0, 1, 5, 6, 7, 25, 45, 55, 65, 66, false, false, false⟩,
      ⟨0, 2, 5, 6, 7, 26, 46, 56, 65, 67, false, false, false⟩
    ⟩,
    ⟨
      ⟨1, 2, 5, 6, 7, 27, 47, 57, 66, 67, false, false, false⟩,
      ⟨0, 3, 5, 6, 7, 28, 48, 58, 65, 68, false, false, false⟩,
      ⟨1, 3, 5, 6, 7, 29, 49, 59, 66, 68, false, false, false⟩,
      ⟨2, 3, 5, 6, 7, 30, 50, 60, 67, 68, false, false, false⟩,
      ⟨0, 4, 5, 6, 7, 31, 51, 61, 65, 69, false, false, false⟩,
      ⟨1, 4, 5, 6, 7, 32, 52, 62, 66, 69, false, false, false⟩,
      ⟨2, 4, 5, 6, 7, 33, 53, 63, 67, 69, false, false, false⟩,
      ⟨3, 4, 5, 6, 7, 34, 54, 64, 68, 69, true, false, false⟩,
      ⟨0, 1, 2, 3, 8, 0, 70, 71, 72, 73, false, true, true⟩,
      ⟨0, 1, 2, 4, 8, 1, 70, 74, 75, 76, false, true, true⟩,
      ⟨0, 1, 3, 4, 8, 2, 71, 74, 77, 78, false, true, true⟩,
      ⟨0, 2, 3, 4, 8, 3, 72, 75, 77, 79, false, true, true⟩,
      ⟨1, 2, 3, 4, 8, 4, 73, 76, 78, 79, false, true, true⟩,
      ⟨0, 1, 2, 5, 8, 5, 70, 80, 81, 82, false, false, true⟩,
      ⟨0, 1, 3, 5, 8, 6, 71, 80, 83, 84, false, false, true⟩,
      ⟨0, 2, 3, 5, 8, 7, 72, 81, 83, 85, false, false, true⟩
    ⟩,
    ⟨
      ⟨1, 2, 3, 5, 8, 8, 73, 82, 84, 85, false, false, true⟩,
      ⟨0, 1, 4, 5, 8, 9, 74, 80, 86, 87, false, false, true⟩,
      ⟨0, 2, 4, 5, 8, 10, 75, 81, 86, 88, false, false, true⟩,
      ⟨1, 2, 4, 5, 8, 11, 76, 82, 87, 88, false, false, true⟩,
      ⟨0, 3, 4, 5, 8, 12, 77, 83, 86, 89, false, false, true⟩,
      ⟨1, 3, 4, 5, 8, 13, 78, 84, 87, 89, false, false, true⟩,
      ⟨2, 3, 4, 5, 8, 14, 79, 85, 88, 89, false, false, true⟩,
      ⟨0, 1, 2, 6, 8, 15, 70, 90, 91, 92, false, false, true⟩,
      ⟨0, 1, 3, 6, 8, 16, 71, 90, 93, 94, false, false, true⟩,
      ⟨0, 2, 3, 6, 8, 17, 72, 91, 93, 95, false, false, true⟩,
      ⟨1, 2, 3, 6, 8, 18, 73, 92, 94, 95, false, false, true⟩,
      ⟨0, 1, 4, 6, 8, 19, 74, 90, 96, 97, false, false, true⟩,
      ⟨0, 2, 4, 6, 8, 20, 75, 91, 96, 98, false, false, true⟩,
      ⟨1, 2, 4, 6, 8, 21, 76, 92, 97, 98, false, false, true⟩,
      ⟨0, 3, 4, 6, 8, 22, 77, 93, 96, 99, false, false, true⟩,
      ⟨1, 3, 4, 6, 8, 23, 78, 94, 97, 99, false, false, true⟩
    ⟩,
    ⟨
      ⟨2, 3, 4, 6, 8, 24, 79, 95, 98, 99, false, false, true⟩,
      ⟨0, 1, 5, 6, 8, 25, 80, 90, 100, 101, false, false, true⟩,
      ⟨0, 2, 5, 6, 8, 26, 81, 91, 100, 102, false, false, true⟩,
      ⟨1, 2, 5, 6, 8, 27, 82, 92, 101, 102, false, false, true⟩,
      ⟨0, 3, 5, 6, 8, 28, 83, 93, 100, 103, false, false, true⟩,
      ⟨1, 3, 5, 6, 8, 29, 84, 94, 101, 103, false, false, true⟩,
      ⟨2, 3, 5, 6, 8, 30, 85, 95, 102, 103, false, false, true⟩,
      ⟨0, 4, 5, 6, 8, 31, 86, 96, 100, 104, false, false, true⟩,
      ⟨1, 4, 5, 6, 8, 32, 87, 97, 101, 104, false, false, true⟩,
      ⟨2, 4, 5, 6, 8, 33, 88, 98, 102, 104, false, false, true⟩,
      ⟨3, 4, 5, 6, 8, 34, 89, 99, 103, 104, true, false, true⟩,
      ⟨0, 1, 2, 7, 8, 35, 70, 105, 106, 107, false, false, true⟩,
      ⟨0, 1, 3, 7, 8, 36, 71, 105, 108, 109, false, false, true⟩,
      ⟨0, 2, 3, 7, 8, 37, 72, 106, 108, 110, false, false, true⟩,
      ⟨1, 2, 3, 7, 8, 38, 73, 107, 109, 110, false, false, true⟩,
      ⟨0, 1, 4, 7, 8, 39, 74, 105, 111, 112, false, false, true⟩
    ⟩,
    ⟨
      ⟨0, 2, 4, 7, 8, 40, 75, 106, 111, 113, false, false, true⟩,
      ⟨1, 2, 4, 7, 8, 41, 76, 107, 112, 113, false, false, true⟩,
      ⟨0, 3, 4, 7, 8, 42, 77, 108, 111, 114, false, false, true⟩,
      ⟨1, 3, 4, 7, 8, 43, 78, 109, 112, 114, false, false, true⟩,
      ⟨2, 3, 4, 7, 8, 44, 79, 110, 113, 114, false, false, true⟩,
      ⟨0, 1, 5, 7, 8, 45, 80, 105, 115, 116, false, false, true⟩,
      ⟨0, 2, 5, 7, 8, 46, 81, 106, 115, 117, false, false, true⟩,
      ⟨1, 2, 5, 7, 8, 47, 82, 107, 116, 117, false, false, true⟩,
      ⟨0, 3, 5, 7, 8, 48, 83, 108, 115, 118, false, false, true⟩,
      ⟨1, 3, 5, 7, 8, 49, 84, 109, 116, 118, false, false, true⟩,
      ⟨2, 3, 5, 7, 8, 50, 85, 110, 117, 118, false, false, true⟩,
      ⟨0, 4, 5, 7, 8, 51, 86, 111, 115, 119, false, false, true⟩,
      ⟨1, 4, 5, 7, 8, 52, 87, 112, 116, 119, false, false, true⟩,
      ⟨2, 4, 5, 7, 8, 53, 88, 113, 117, 119, false, false, true⟩,
      ⟨3, 4, 5, 7, 8, 54, 89, 114, 118, 119, true, false, true⟩,
      ⟨0, 1, 6, 7, 8, 55, 90, 105, 120, 121, false, false, true⟩
    ⟩,
    ⟨
      ⟨0, 2, 6, 7, 8, 56, 91, 106, 120, 122, false, false, true⟩,
      ⟨1, 2, 6, 7, 8, 57, 92, 107, 121, 122, false, false, true⟩,
      ⟨0, 3, 6, 7, 8, 58, 93, 108, 120, 123, false, false, true⟩,
      ⟨1, 3, 6, 7, 8, 59, 94, 109, 121, 123, false, false, true⟩,
      ⟨2, 3, 6, 7, 8, 60, 95, 110, 122, 123, false, false, true⟩,
      ⟨0, 4, 6, 7, 8, 61, 96, 111, 120, 124, false, false, true⟩,
      ⟨1, 4, 6, 7, 8, 62, 97, 112, 121, 124, false, false, true⟩,
      ⟨2, 4, 6, 7, 8, 63, 98, 113, 122, 124, false, false, true⟩,
      ⟨3, 4, 6, 7, 8, 64, 99, 114, 123, 124, true, false, true⟩,
      ⟨0, 5, 6, 7, 8, 65, 100, 115, 120, 125, false, false, true⟩,
      ⟨1, 5, 6, 7, 8, 66, 101, 116, 121, 125, false, false, true⟩,
      ⟨2, 5, 6, 7, 8, 67, 102, 117, 122, 125, false, false, true⟩,
      ⟨3, 5, 6, 7, 8, 68, 103, 118, 123, 125, true, false, true⟩,
      ⟨4, 5, 6, 7, 8, 69, 104, 119, 124, 125, true, false, true⟩,
      ⟨0, 1, 2, 3, 4, 0, 1, 2, 3, 4, false, false, false⟩,
      ⟨0, 1, 2, 3, 4, 0, 1, 2, 3, 4, false, false, false⟩
    ⟩
  ⟩

/-- Block 0 (`j ∈ [0, 16)`) dual objective contribution `(pos, neg)` for `dotAll`. -/
@[expose] def dotBlk0 (yS4 : B8 (B16 Nat)) (lb ub : B16 Nat) (ysp ysn : Nat) (yvp yvn : V9)
    (yc4 : Nat) : Nat × Nat :=
  let c0 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v3 + yvp.v4 + ysp + yS4.b0.x0
      + yS4.b0.x1 + yS4.b0.x2 + yS4.b0.x3 + yS4.b0.x4)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v3 + yvn.v4 + ysn) lb.x0 ub.x0
  let c1 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v3 + yvp.v5 + ysp + yc4 + yS4.b0.x0
      + yS4.b0.x5 + yS4.b0.x6 + yS4.b0.x7 + yS4.b0.x8)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v3 + yvn.v5 + ysn) lb.x1 ub.x1
  let c2 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v4 + yvp.v5 + ysp + yc4 + yS4.b0.x1
      + yS4.b0.x5 + yS4.b0.x9 + yS4.b0.x10 + yS4.b0.x11)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v4 + yvn.v5 + ysn) lb.x2 ub.x2
  let c3 := colTerms (yvp.v0 + yvp.v1 + yvp.v3 + yvp.v4 + yvp.v5 + ysp + yc4 + yS4.b0.x2
      + yS4.b0.x6 + yS4.b0.x9 + yS4.b0.x12 + yS4.b0.x13)
    (yvn.v0 + yvn.v1 + yvn.v3 + yvn.v4 + yvn.v5 + ysn) lb.x3 ub.x3
  let c4 := colTerms (yvp.v0 + yvp.v2 + yvp.v3 + yvp.v4 + yvp.v5 + ysp + yc4 + yS4.b0.x3
      + yS4.b0.x7 + yS4.b0.x10 + yS4.b0.x12 + yS4.b0.x14)
    (yvn.v0 + yvn.v2 + yvn.v3 + yvn.v4 + yvn.v5 + ysn) lb.x4 ub.x4
  let c5 := colTerms (yvp.v1 + yvp.v2 + yvp.v3 + yvp.v4 + yvp.v5 + ysp + yc4 + yS4.b0.x4
      + yS4.b0.x8 + yS4.b0.x11 + yS4.b0.x13 + yS4.b0.x14)
    (yvn.v1 + yvn.v2 + yvn.v3 + yvn.v4 + yvn.v5 + ysn) lb.x5 ub.x5
  let c6 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v3 + yvp.v6 + ysp + yc4 + yS4.b0.x0
      + yS4.b0.x15 + yS4.b1.x0 + yS4.b1.x1 + yS4.b1.x2)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v3 + yvn.v6 + ysn) lb.x6 ub.x6
  let c7 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v4 + yvp.v6 + ysp + yc4 + yS4.b0.x1
      + yS4.b0.x15 + yS4.b1.x3 + yS4.b1.x4 + yS4.b1.x5)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v4 + yvn.v6 + ysn) lb.x7 ub.x7
  let c8 := colTerms (yvp.v0 + yvp.v1 + yvp.v3 + yvp.v4 + yvp.v6 + ysp + yc4 + yS4.b0.x2
      + yS4.b1.x0 + yS4.b1.x3 + yS4.b1.x6 + yS4.b1.x7)
    (yvn.v0 + yvn.v1 + yvn.v3 + yvn.v4 + yvn.v6 + ysn) lb.x8 ub.x8
  let c9 := colTerms (yvp.v0 + yvp.v2 + yvp.v3 + yvp.v4 + yvp.v6 + ysp + yc4 + yS4.b0.x3
      + yS4.b1.x1 + yS4.b1.x4 + yS4.b1.x6 + yS4.b1.x8)
    (yvn.v0 + yvn.v2 + yvn.v3 + yvn.v4 + yvn.v6 + ysn) lb.x9 ub.x9
  let c10 := colTerms (yvp.v1 + yvp.v2 + yvp.v3 + yvp.v4 + yvp.v6 + ysp + yc4 + yS4.b0.x4
      + yS4.b1.x2 + yS4.b1.x5 + yS4.b1.x7 + yS4.b1.x8)
    (yvn.v1 + yvn.v2 + yvn.v3 + yvn.v4 + yvn.v6 + ysn) lb.x10 ub.x10
  let c11 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v5 + yvp.v6 + ysp + yS4.b0.x5
      + yS4.b0.x15 + yS4.b1.x9 + yS4.b1.x10 + yS4.b1.x11)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v5 + yvn.v6 + ysn) lb.x11 ub.x11
  let c12 := colTerms (yvp.v0 + yvp.v1 + yvp.v3 + yvp.v5 + yvp.v6 + ysp + yS4.b0.x6
      + yS4.b1.x0 + yS4.b1.x9 + yS4.b1.x12 + yS4.b1.x13)
    (yvn.v0 + yvn.v1 + yvn.v3 + yvn.v5 + yvn.v6 + ysn) lb.x12 ub.x12
  let c13 := colTerms (yvp.v0 + yvp.v2 + yvp.v3 + yvp.v5 + yvp.v6 + ysp + yS4.b0.x7
      + yS4.b1.x1 + yS4.b1.x10 + yS4.b1.x12 + yS4.b1.x14)
    (yvn.v0 + yvn.v2 + yvn.v3 + yvn.v5 + yvn.v6 + ysn) lb.x13 ub.x13
  let c14 := colTerms (yvp.v1 + yvp.v2 + yvp.v3 + yvp.v5 + yvp.v6 + ysp + yS4.b0.x8
      + yS4.b1.x2 + yS4.b1.x11 + yS4.b1.x13 + yS4.b1.x14)
    (yvn.v1 + yvn.v2 + yvn.v3 + yvn.v5 + yvn.v6 + ysn) lb.x14 ub.x14
  let c15 := colTerms (yvp.v0 + yvp.v1 + yvp.v4 + yvp.v5 + yvp.v6 + ysp + yS4.b0.x9
      + yS4.b1.x3 + yS4.b1.x9 + yS4.b1.x15 + yS4.b2.x0)
    (yvn.v0 + yvn.v1 + yvn.v4 + yvn.v5 + yvn.v6 + ysn) lb.x15 ub.x15
  (addP (addP (addP (addP c0 c1) (addP c2 c3)) (addP (addP c4 c5) (addP c6 c7))) (addP (addP
    (addP c8 c9) (addP c10 c11)) (addP (addP c12 c13) (addP c14 c15))))
/-- Block 1 (`j ∈ [16, 32)`) dual objective contribution `(pos, neg)` for `dotAll`. -/
@[expose] def dotBlk1 (yS4 : B8 (B16 Nat)) (lb ub : B16 Nat) (ysp ysn : Nat) (yvp yvn : V9)
    (yc4 : Nat) : Nat × Nat :=
  let c0 := colTerms (yvp.v0 + yvp.v2 + yvp.v4 + yvp.v5 + yvp.v6 + ysp + yS4.b0.x10
      + yS4.b1.x4 + yS4.b1.x10 + yS4.b1.x15 + yS4.b2.x1)
    (yvn.v0 + yvn.v2 + yvn.v4 + yvn.v5 + yvn.v6 + ysn) lb.x0 ub.x0
  let c1 := colTerms (yvp.v1 + yvp.v2 + yvp.v4 + yvp.v5 + yvp.v6 + ysp + yS4.b0.x11
      + yS4.b1.x5 + yS4.b1.x11 + yS4.b2.x0 + yS4.b2.x1)
    (yvn.v1 + yvn.v2 + yvn.v4 + yvn.v5 + yvn.v6 + ysn) lb.x1 ub.x1
  let c2 := colTerms (yvp.v0 + yvp.v3 + yvp.v4 + yvp.v5 + yvp.v6 + ysp + yS4.b0.x12
      + yS4.b1.x6 + yS4.b1.x12 + yS4.b1.x15 + yS4.b2.x2)
    (yvn.v0 + yvn.v3 + yvn.v4 + yvn.v5 + yvn.v6 + ysn) lb.x2 ub.x2
  let c3 := colTerms (yvp.v1 + yvp.v3 + yvp.v4 + yvp.v5 + yvp.v6 + ysp + yS4.b0.x13
      + yS4.b1.x7 + yS4.b1.x13 + yS4.b2.x0 + yS4.b2.x2)
    (yvn.v1 + yvn.v3 + yvn.v4 + yvn.v5 + yvn.v6 + ysn) lb.x3 ub.x3
  let c4 := colTerms (yvp.v2 + yvp.v3 + yvp.v4 + yvp.v5 + yvp.v6 + ysp + yS4.b0.x14
      + yS4.b1.x8 + yS4.b1.x14 + yS4.b2.x1 + yS4.b2.x2)
    (yvn.v2 + yvn.v3 + yvn.v4 + yvn.v5 + yvn.v6 + ysn) lb.x4 ub.x4
  let c5 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v3 + yvp.v7 + ysp + yc4 + yS4.b0.x0
      + yS4.b2.x3 + yS4.b2.x4 + yS4.b2.x5 + yS4.b2.x6)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v3 + yvn.v7 + ysn) lb.x5 ub.x5
  let c6 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v4 + yvp.v7 + ysp + yc4 + yS4.b0.x1
      + yS4.b2.x3 + yS4.b2.x7 + yS4.b2.x8 + yS4.b2.x9)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v4 + yvn.v7 + ysn) lb.x6 ub.x6
  let c7 := colTerms (yvp.v0 + yvp.v1 + yvp.v3 + yvp.v4 + yvp.v7 + ysp + yc4 + yS4.b0.x2
      + yS4.b2.x4 + yS4.b2.x7 + yS4.b2.x10 + yS4.b2.x11)
    (yvn.v0 + yvn.v1 + yvn.v3 + yvn.v4 + yvn.v7 + ysn) lb.x7 ub.x7
  let c8 := colTerms (yvp.v0 + yvp.v2 + yvp.v3 + yvp.v4 + yvp.v7 + ysp + yc4 + yS4.b0.x3
      + yS4.b2.x5 + yS4.b2.x8 + yS4.b2.x10 + yS4.b2.x12)
    (yvn.v0 + yvn.v2 + yvn.v3 + yvn.v4 + yvn.v7 + ysn) lb.x8 ub.x8
  let c9 := colTerms (yvp.v1 + yvp.v2 + yvp.v3 + yvp.v4 + yvp.v7 + ysp + yc4 + yS4.b0.x4
      + yS4.b2.x6 + yS4.b2.x9 + yS4.b2.x11 + yS4.b2.x12)
    (yvn.v1 + yvn.v2 + yvn.v3 + yvn.v4 + yvn.v7 + ysn) lb.x9 ub.x9
  let c10 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v5 + yvp.v7 + ysp + yS4.b0.x5
      + yS4.b2.x3 + yS4.b2.x13 + yS4.b2.x14 + yS4.b2.x15)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v5 + yvn.v7 + ysn) lb.x10 ub.x10
  let c11 := colTerms (yvp.v0 + yvp.v1 + yvp.v3 + yvp.v5 + yvp.v7 + ysp + yS4.b0.x6
      + yS4.b2.x4 + yS4.b2.x13 + yS4.b3.x0 + yS4.b3.x1)
    (yvn.v0 + yvn.v1 + yvn.v3 + yvn.v5 + yvn.v7 + ysn) lb.x11 ub.x11
  let c12 := colTerms (yvp.v0 + yvp.v2 + yvp.v3 + yvp.v5 + yvp.v7 + ysp + yS4.b0.x7
      + yS4.b2.x5 + yS4.b2.x14 + yS4.b3.x0 + yS4.b3.x2)
    (yvn.v0 + yvn.v2 + yvn.v3 + yvn.v5 + yvn.v7 + ysn) lb.x12 ub.x12
  let c13 := colTerms (yvp.v1 + yvp.v2 + yvp.v3 + yvp.v5 + yvp.v7 + ysp + yS4.b0.x8
      + yS4.b2.x6 + yS4.b2.x15 + yS4.b3.x1 + yS4.b3.x2)
    (yvn.v1 + yvn.v2 + yvn.v3 + yvn.v5 + yvn.v7 + ysn) lb.x13 ub.x13
  let c14 := colTerms (yvp.v0 + yvp.v1 + yvp.v4 + yvp.v5 + yvp.v7 + ysp + yS4.b0.x9
      + yS4.b2.x7 + yS4.b2.x13 + yS4.b3.x3 + yS4.b3.x4)
    (yvn.v0 + yvn.v1 + yvn.v4 + yvn.v5 + yvn.v7 + ysn) lb.x14 ub.x14
  let c15 := colTerms (yvp.v0 + yvp.v2 + yvp.v4 + yvp.v5 + yvp.v7 + ysp + yS4.b0.x10
      + yS4.b2.x8 + yS4.b2.x14 + yS4.b3.x3 + yS4.b3.x5)
    (yvn.v0 + yvn.v2 + yvn.v4 + yvn.v5 + yvn.v7 + ysn) lb.x15 ub.x15
  (addP (addP (addP (addP c0 c1) (addP c2 c3)) (addP (addP c4 c5) (addP c6 c7))) (addP (addP
    (addP c8 c9) (addP c10 c11)) (addP (addP c12 c13) (addP c14 c15))))
/-- Block 2 (`j ∈ [32, 48)`) dual objective contribution `(pos, neg)` for `dotAll`. -/
@[expose] def dotBlk2 (yS4 : B8 (B16 Nat)) (lb ub : B16 Nat) (ysp ysn : Nat) (yvp yvn : V9) :
    Nat × Nat :=
  let c0 := colTerms (yvp.v1 + yvp.v2 + yvp.v4 + yvp.v5 + yvp.v7 + ysp + yS4.b0.x11
      + yS4.b2.x9 + yS4.b2.x15 + yS4.b3.x4 + yS4.b3.x5)
    (yvn.v1 + yvn.v2 + yvn.v4 + yvn.v5 + yvn.v7 + ysn) lb.x0 ub.x0
  let c1 := colTerms (yvp.v0 + yvp.v3 + yvp.v4 + yvp.v5 + yvp.v7 + ysp + yS4.b0.x12
      + yS4.b2.x10 + yS4.b3.x0 + yS4.b3.x3 + yS4.b3.x6)
    (yvn.v0 + yvn.v3 + yvn.v4 + yvn.v5 + yvn.v7 + ysn) lb.x1 ub.x1
  let c2 := colTerms (yvp.v1 + yvp.v3 + yvp.v4 + yvp.v5 + yvp.v7 + ysp + yS4.b0.x13
      + yS4.b2.x11 + yS4.b3.x1 + yS4.b3.x4 + yS4.b3.x6)
    (yvn.v1 + yvn.v3 + yvn.v4 + yvn.v5 + yvn.v7 + ysn) lb.x2 ub.x2
  let c3 := colTerms (yvp.v2 + yvp.v3 + yvp.v4 + yvp.v5 + yvp.v7 + ysp + yS4.b0.x14
      + yS4.b2.x12 + yS4.b3.x2 + yS4.b3.x5 + yS4.b3.x6)
    (yvn.v2 + yvn.v3 + yvn.v4 + yvn.v5 + yvn.v7 + ysn) lb.x3 ub.x3
  let c4 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v6 + yvp.v7 + ysp + yS4.b0.x15
      + yS4.b2.x3 + yS4.b3.x7 + yS4.b3.x8 + yS4.b3.x9)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v6 + yvn.v7 + ysn) lb.x4 ub.x4
  let c5 := colTerms (yvp.v0 + yvp.v1 + yvp.v3 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x0
      + yS4.b2.x4 + yS4.b3.x7 + yS4.b3.x10 + yS4.b3.x11)
    (yvn.v0 + yvn.v1 + yvn.v3 + yvn.v6 + yvn.v7 + ysn) lb.x5 ub.x5
  let c6 := colTerms (yvp.v0 + yvp.v2 + yvp.v3 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x1
      + yS4.b2.x5 + yS4.b3.x8 + yS4.b3.x10 + yS4.b3.x12)
    (yvn.v0 + yvn.v2 + yvn.v3 + yvn.v6 + yvn.v7 + ysn) lb.x6 ub.x6
  let c7 := colTerms (yvp.v1 + yvp.v2 + yvp.v3 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x2
      + yS4.b2.x6 + yS4.b3.x9 + yS4.b3.x11 + yS4.b3.x12)
    (yvn.v1 + yvn.v2 + yvn.v3 + yvn.v6 + yvn.v7 + ysn) lb.x7 ub.x7
  let c8 := colTerms (yvp.v0 + yvp.v1 + yvp.v4 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x3
      + yS4.b2.x7 + yS4.b3.x7 + yS4.b3.x13 + yS4.b3.x14)
    (yvn.v0 + yvn.v1 + yvn.v4 + yvn.v6 + yvn.v7 + ysn) lb.x8 ub.x8
  let c9 := colTerms (yvp.v0 + yvp.v2 + yvp.v4 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x4
      + yS4.b2.x8 + yS4.b3.x8 + yS4.b3.x13 + yS4.b3.x15)
    (yvn.v0 + yvn.v2 + yvn.v4 + yvn.v6 + yvn.v7 + ysn) lb.x9 ub.x9
  let c10 := colTerms (yvp.v1 + yvp.v2 + yvp.v4 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x5
      + yS4.b2.x9 + yS4.b3.x9 + yS4.b3.x14 + yS4.b3.x15)
    (yvn.v1 + yvn.v2 + yvn.v4 + yvn.v6 + yvn.v7 + ysn) lb.x10 ub.x10
  let c11 := colTerms (yvp.v0 + yvp.v3 + yvp.v4 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x6
      + yS4.b2.x10 + yS4.b3.x10 + yS4.b3.x13 + yS4.b4.x0)
    (yvn.v0 + yvn.v3 + yvn.v4 + yvn.v6 + yvn.v7 + ysn) lb.x11 ub.x11
  let c12 := colTerms (yvp.v1 + yvp.v3 + yvp.v4 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x7
      + yS4.b2.x11 + yS4.b3.x11 + yS4.b3.x14 + yS4.b4.x0)
    (yvn.v1 + yvn.v3 + yvn.v4 + yvn.v6 + yvn.v7 + ysn) lb.x12 ub.x12
  let c13 := colTerms (yvp.v2 + yvp.v3 + yvp.v4 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x8
      + yS4.b2.x12 + yS4.b3.x12 + yS4.b3.x15 + yS4.b4.x0)
    (yvn.v2 + yvn.v3 + yvn.v4 + yvn.v6 + yvn.v7 + ysn) lb.x13 ub.x13
  let c14 := colTerms (yvp.v0 + yvp.v1 + yvp.v5 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x9
      + yS4.b2.x13 + yS4.b3.x7 + yS4.b4.x1 + yS4.b4.x2)
    (yvn.v0 + yvn.v1 + yvn.v5 + yvn.v6 + yvn.v7 + ysn) lb.x14 ub.x14
  let c15 := colTerms (yvp.v0 + yvp.v2 + yvp.v5 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x10
      + yS4.b2.x14 + yS4.b3.x8 + yS4.b4.x1 + yS4.b4.x3)
    (yvn.v0 + yvn.v2 + yvn.v5 + yvn.v6 + yvn.v7 + ysn) lb.x15 ub.x15
  (addP (addP (addP (addP c0 c1) (addP c2 c3)) (addP (addP c4 c5) (addP c6 c7))) (addP (addP
    (addP c8 c9) (addP c10 c11)) (addP (addP c12 c13) (addP c14 c15))))
/-- Block 3 (`j ∈ [48, 64)`) dual objective contribution `(pos, neg)` for `dotAll`. -/
@[expose] def dotBlk3 (yS4 : B8 (B16 Nat)) (lb ub : B16 Nat) (ysp ysn : Nat) (yvp yvn : V9) (yn0p
    yn0n : Nat) (yc4 : Nat) (y8p y8n : V9) : Nat × Nat :=
  let c0 := colTerms (yvp.v1 + yvp.v2 + yvp.v5 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x11
      + yS4.b2.x15 + yS4.b3.x9 + yS4.b4.x2 + yS4.b4.x3)
    (yvn.v1 + yvn.v2 + yvn.v5 + yvn.v6 + yvn.v7 + ysn) lb.x0 ub.x0
  let c1 := colTerms (yvp.v0 + yvp.v3 + yvp.v5 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x12
      + yS4.b3.x0 + yS4.b3.x10 + yS4.b4.x1 + yS4.b4.x4)
    (yvn.v0 + yvn.v3 + yvn.v5 + yvn.v6 + yvn.v7 + ysn) lb.x1 ub.x1
  let c2 := colTerms (yvp.v1 + yvp.v3 + yvp.v5 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x13
      + yS4.b3.x1 + yS4.b3.x11 + yS4.b4.x2 + yS4.b4.x4)
    (yvn.v1 + yvn.v3 + yvn.v5 + yvn.v6 + yvn.v7 + ysn) lb.x2 ub.x2
  let c3 := colTerms (yvp.v2 + yvp.v3 + yvp.v5 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x14
      + yS4.b3.x2 + yS4.b3.x12 + yS4.b4.x3 + yS4.b4.x4)
    (yvn.v2 + yvn.v3 + yvn.v5 + yvn.v6 + yvn.v7 + ysn) lb.x3 ub.x3
  let c4 := colTerms (yvp.v0 + yvp.v4 + yvp.v5 + yvp.v6 + yvp.v7 + ysp + yS4.b1.x15
      + yS4.b3.x3 + yS4.b3.x13 + yS4.b4.x1 + yS4.b4.x5)
    (yvn.v0 + yvn.v4 + yvn.v5 + yvn.v6 + yvn.v7 + ysn) lb.x4 ub.x4
  let c5 := colTerms (yvp.v1 + yvp.v4 + yvp.v5 + yvp.v6 + yvp.v7 + ysp + yS4.b2.x0
      + yS4.b3.x4 + yS4.b3.x14 + yS4.b4.x2 + yS4.b4.x5)
    (yvn.v1 + yvn.v4 + yvn.v5 + yvn.v6 + yvn.v7 + ysn) lb.x5 ub.x5
  let c6 := colTerms (yvp.v2 + yvp.v4 + yvp.v5 + yvp.v6 + yvp.v7 + ysp + yS4.b2.x1
      + yS4.b3.x5 + yS4.b3.x15 + yS4.b4.x3 + yS4.b4.x5)
    (yvn.v2 + yvn.v4 + yvn.v5 + yvn.v6 + yvn.v7 + ysn) lb.x6 ub.x6
  let c7 := colTerms (yvp.v3 + yvp.v4 + yvp.v5 + yvp.v6 + yvp.v7 + ysp + yn0p + yS4.b2.x2
      + yS4.b3.x6 + yS4.b4.x0 + yS4.b4.x4 + yS4.b4.x5)
    (yvn.v3 + yvn.v4 + yvn.v5 + yvn.v6 + yvn.v7 + ysn + yn0n) lb.x7 ub.x7
  let c8 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v3 + yvp.v8 + ysp + yc4 + y8p.v0
      + y8p.v1 + y8p.v2 + y8p.v3 + yS4.b0.x0 + yS4.b4.x6 + yS4.b4.x7 + yS4.b4.x8 + yS4.b4.x9)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v3 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v2
      + y8n.v3) lb.x8 ub.x8
  let c9 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v4 + yvp.v8 + ysp + yc4 + y8p.v0
      + y8p.v1 + y8p.v2 + y8p.v4 + yS4.b0.x1 + yS4.b4.x6 + yS4.b4.x10 + yS4.b4.x11 + yS4.b4.x12)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v4 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v2
      + y8n.v4) lb.x9 ub.x9
  let c10 := colTerms (yvp.v0 + yvp.v1 + yvp.v3 + yvp.v4 + yvp.v8 + ysp + yc4 + y8p.v0
      + y8p.v1 + y8p.v3 + y8p.v4 + yS4.b0.x2 + yS4.b4.x7 + yS4.b4.x10 + yS4.b4.x13 + yS4.b4.x14)
    (yvn.v0 + yvn.v1 + yvn.v3 + yvn.v4 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v3
      + y8n.v4) lb.x10 ub.x10
  let c11 := colTerms (yvp.v0 + yvp.v2 + yvp.v3 + yvp.v4 + yvp.v8 + ysp + yc4 + y8p.v0
      + y8p.v2 + y8p.v3 + y8p.v4 + yS4.b0.x3 + yS4.b4.x8 + yS4.b4.x11 + yS4.b4.x13 + yS4.b4.x15)
    (yvn.v0 + yvn.v2 + yvn.v3 + yvn.v4 + yvn.v8 + ysn + y8n.v0 + y8n.v2 + y8n.v3
      + y8n.v4) lb.x11 ub.x11
  let c12 := colTerms (yvp.v1 + yvp.v2 + yvp.v3 + yvp.v4 + yvp.v8 + ysp + yc4 + y8p.v1
      + y8p.v2 + y8p.v3 + y8p.v4 + yS4.b0.x4 + yS4.b4.x9 + yS4.b4.x12 + yS4.b4.x14 + yS4.b4.x15)
    (yvn.v1 + yvn.v2 + yvn.v3 + yvn.v4 + yvn.v8 + ysn + y8n.v1 + y8n.v2 + y8n.v3
      + y8n.v4) lb.x12 ub.x12
  let c13 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v5 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v2 + y8p.v5 + yS4.b0.x5 + yS4.b4.x6 + yS4.b5.x0 + yS4.b5.x1 + yS4.b5.x2)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v5 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v2
      + y8n.v5) lb.x13 ub.x13
  let c14 := colTerms (yvp.v0 + yvp.v1 + yvp.v3 + yvp.v5 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v3 + y8p.v5 + yS4.b0.x6 + yS4.b4.x7 + yS4.b5.x0 + yS4.b5.x3 + yS4.b5.x4)
    (yvn.v0 + yvn.v1 + yvn.v3 + yvn.v5 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v3
      + y8n.v5) lb.x14 ub.x14
  let c15 := colTerms (yvp.v0 + yvp.v2 + yvp.v3 + yvp.v5 + yvp.v8 + ysp + y8p.v0 + y8p.v2
      + y8p.v3 + y8p.v5 + yS4.b0.x7 + yS4.b4.x8 + yS4.b5.x1 + yS4.b5.x3 + yS4.b5.x5)
    (yvn.v0 + yvn.v2 + yvn.v3 + yvn.v5 + yvn.v8 + ysn + y8n.v0 + y8n.v2 + y8n.v3
      + y8n.v5) lb.x15 ub.x15
  (addP (addP (addP (addP c0 c1) (addP c2 c3)) (addP (addP c4 c5) (addP c6 c7))) (addP (addP
    (addP c8 c9) (addP c10 c11)) (addP (addP c12 c13) (addP c14 c15))))
/-- Block 4 (`j ∈ [64, 80)`) dual objective contribution `(pos, neg)` for `dotAll`. -/
@[expose] def dotBlk4 (yS4 : B8 (B16 Nat)) (lb ub : B16 Nat) (ysp ysn : Nat) (yvp yvn : V9) (y8p y8n
    : V9) : Nat × Nat :=
  let c0 := colTerms (yvp.v1 + yvp.v2 + yvp.v3 + yvp.v5 + yvp.v8 + ysp + y8p.v1 + y8p.v2
      + y8p.v3 + y8p.v5 + yS4.b0.x8 + yS4.b4.x9 + yS4.b5.x2 + yS4.b5.x4 + yS4.b5.x5)
    (yvn.v1 + yvn.v2 + yvn.v3 + yvn.v5 + yvn.v8 + ysn + y8n.v1 + y8n.v2 + y8n.v3
      + y8n.v5) lb.x0 ub.x0
  let c1 := colTerms (yvp.v0 + yvp.v1 + yvp.v4 + yvp.v5 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v4 + y8p.v5 + yS4.b0.x9 + yS4.b4.x10 + yS4.b5.x0 + yS4.b5.x6 + yS4.b5.x7)
    (yvn.v0 + yvn.v1 + yvn.v4 + yvn.v5 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v4
      + y8n.v5) lb.x1 ub.x1
  let c2 := colTerms (yvp.v0 + yvp.v2 + yvp.v4 + yvp.v5 + yvp.v8 + ysp + y8p.v0 + y8p.v2
      + y8p.v4 + y8p.v5 + yS4.b0.x10 + yS4.b4.x11 + yS4.b5.x1 + yS4.b5.x6 + yS4.b5.x8)
    (yvn.v0 + yvn.v2 + yvn.v4 + yvn.v5 + yvn.v8 + ysn + y8n.v0 + y8n.v2 + y8n.v4
      + y8n.v5) lb.x2 ub.x2
  let c3 := colTerms (yvp.v1 + yvp.v2 + yvp.v4 + yvp.v5 + yvp.v8 + ysp + y8p.v1 + y8p.v2
      + y8p.v4 + y8p.v5 + yS4.b0.x11 + yS4.b4.x12 + yS4.b5.x2 + yS4.b5.x7 + yS4.b5.x8)
    (yvn.v1 + yvn.v2 + yvn.v4 + yvn.v5 + yvn.v8 + ysn + y8n.v1 + y8n.v2 + y8n.v4
      + y8n.v5) lb.x3 ub.x3
  let c4 := colTerms (yvp.v0 + yvp.v3 + yvp.v4 + yvp.v5 + yvp.v8 + ysp + y8p.v0 + y8p.v3
      + y8p.v4 + y8p.v5 + yS4.b0.x12 + yS4.b4.x13 + yS4.b5.x3 + yS4.b5.x6 + yS4.b5.x9)
    (yvn.v0 + yvn.v3 + yvn.v4 + yvn.v5 + yvn.v8 + ysn + y8n.v0 + y8n.v3 + y8n.v4
      + y8n.v5) lb.x4 ub.x4
  let c5 := colTerms (yvp.v1 + yvp.v3 + yvp.v4 + yvp.v5 + yvp.v8 + ysp + y8p.v1 + y8p.v3
      + y8p.v4 + y8p.v5 + yS4.b0.x13 + yS4.b4.x14 + yS4.b5.x4 + yS4.b5.x7 + yS4.b5.x9)
    (yvn.v1 + yvn.v3 + yvn.v4 + yvn.v5 + yvn.v8 + ysn + y8n.v1 + y8n.v3 + y8n.v4
      + y8n.v5) lb.x5 ub.x5
  let c6 := colTerms (yvp.v2 + yvp.v3 + yvp.v4 + yvp.v5 + yvp.v8 + ysp + y8p.v2 + y8p.v3
      + y8p.v4 + y8p.v5 + yS4.b0.x14 + yS4.b4.x15 + yS4.b5.x5 + yS4.b5.x8 + yS4.b5.x9)
    (yvn.v2 + yvn.v3 + yvn.v4 + yvn.v5 + yvn.v8 + ysn + y8n.v2 + y8n.v3 + y8n.v4
      + y8n.v5) lb.x6 ub.x6
  let c7 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v6 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v2 + y8p.v6 + yS4.b0.x15 + yS4.b4.x6 + yS4.b5.x10 + yS4.b5.x11 + yS4.b5.x12)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v6 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v2
      + y8n.v6) lb.x7 ub.x7
  let c8 := colTerms (yvp.v0 + yvp.v1 + yvp.v3 + yvp.v6 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v3 + y8p.v6 + yS4.b1.x0 + yS4.b4.x7 + yS4.b5.x10 + yS4.b5.x13 + yS4.b5.x14)
    (yvn.v0 + yvn.v1 + yvn.v3 + yvn.v6 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v3
      + y8n.v6) lb.x8 ub.x8
  let c9 := colTerms (yvp.v0 + yvp.v2 + yvp.v3 + yvp.v6 + yvp.v8 + ysp + y8p.v0 + y8p.v2
      + y8p.v3 + y8p.v6 + yS4.b1.x1 + yS4.b4.x8 + yS4.b5.x11 + yS4.b5.x13 + yS4.b5.x15)
    (yvn.v0 + yvn.v2 + yvn.v3 + yvn.v6 + yvn.v8 + ysn + y8n.v0 + y8n.v2 + y8n.v3
      + y8n.v6) lb.x9 ub.x9
  let c10 := colTerms (yvp.v1 + yvp.v2 + yvp.v3 + yvp.v6 + yvp.v8 + ysp + y8p.v1 + y8p.v2
      + y8p.v3 + y8p.v6 + yS4.b1.x2 + yS4.b4.x9 + yS4.b5.x12 + yS4.b5.x14 + yS4.b5.x15)
    (yvn.v1 + yvn.v2 + yvn.v3 + yvn.v6 + yvn.v8 + ysn + y8n.v1 + y8n.v2 + y8n.v3
      + y8n.v6) lb.x10 ub.x10
  let c11 := colTerms (yvp.v0 + yvp.v1 + yvp.v4 + yvp.v6 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v4 + y8p.v6 + yS4.b1.x3 + yS4.b4.x10 + yS4.b5.x10 + yS4.b6.x0 + yS4.b6.x1)
    (yvn.v0 + yvn.v1 + yvn.v4 + yvn.v6 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v4
      + y8n.v6) lb.x11 ub.x11
  let c12 := colTerms (yvp.v0 + yvp.v2 + yvp.v4 + yvp.v6 + yvp.v8 + ysp + y8p.v0 + y8p.v2
      + y8p.v4 + y8p.v6 + yS4.b1.x4 + yS4.b4.x11 + yS4.b5.x11 + yS4.b6.x0 + yS4.b6.x2)
    (yvn.v0 + yvn.v2 + yvn.v4 + yvn.v6 + yvn.v8 + ysn + y8n.v0 + y8n.v2 + y8n.v4
      + y8n.v6) lb.x12 ub.x12
  let c13 := colTerms (yvp.v1 + yvp.v2 + yvp.v4 + yvp.v6 + yvp.v8 + ysp + y8p.v1 + y8p.v2
      + y8p.v4 + y8p.v6 + yS4.b1.x5 + yS4.b4.x12 + yS4.b5.x12 + yS4.b6.x1 + yS4.b6.x2)
    (yvn.v1 + yvn.v2 + yvn.v4 + yvn.v6 + yvn.v8 + ysn + y8n.v1 + y8n.v2 + y8n.v4
      + y8n.v6) lb.x13 ub.x13
  let c14 := colTerms (yvp.v0 + yvp.v3 + yvp.v4 + yvp.v6 + yvp.v8 + ysp + y8p.v0 + y8p.v3
      + y8p.v4 + y8p.v6 + yS4.b1.x6 + yS4.b4.x13 + yS4.b5.x13 + yS4.b6.x0 + yS4.b6.x3)
    (yvn.v0 + yvn.v3 + yvn.v4 + yvn.v6 + yvn.v8 + ysn + y8n.v0 + y8n.v3 + y8n.v4
      + y8n.v6) lb.x14 ub.x14
  let c15 := colTerms (yvp.v1 + yvp.v3 + yvp.v4 + yvp.v6 + yvp.v8 + ysp + y8p.v1 + y8p.v3
      + y8p.v4 + y8p.v6 + yS4.b1.x7 + yS4.b4.x14 + yS4.b5.x14 + yS4.b6.x1 + yS4.b6.x3)
    (yvn.v1 + yvn.v3 + yvn.v4 + yvn.v6 + yvn.v8 + ysn + y8n.v1 + y8n.v3 + y8n.v4
      + y8n.v6) lb.x15 ub.x15
  (addP (addP (addP (addP c0 c1) (addP c2 c3)) (addP (addP c4 c5) (addP c6 c7))) (addP (addP
    (addP c8 c9) (addP c10 c11)) (addP (addP c12 c13) (addP c14 c15))))
/-- Block 5 (`j ∈ [80, 96)`) dual objective contribution `(pos, neg)` for `dotAll`. -/
@[expose] def dotBlk5 (yS4 : B8 (B16 Nat)) (lb ub : B16 Nat) (ysp ysn : Nat) (yvp yvn : V9) (yn0p
    yn0n : Nat) (y8p y8n : V9) : Nat × Nat :=
  let c0 := colTerms (yvp.v2 + yvp.v3 + yvp.v4 + yvp.v6 + yvp.v8 + ysp + y8p.v2 + y8p.v3
      + y8p.v4 + y8p.v6 + yS4.b1.x8 + yS4.b4.x15 + yS4.b5.x15 + yS4.b6.x2 + yS4.b6.x3)
    (yvn.v2 + yvn.v3 + yvn.v4 + yvn.v6 + yvn.v8 + ysn + y8n.v2 + y8n.v3 + y8n.v4
      + y8n.v6) lb.x0 ub.x0
  let c1 := colTerms (yvp.v0 + yvp.v1 + yvp.v5 + yvp.v6 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v5 + y8p.v6 + yS4.b1.x9 + yS4.b5.x0 + yS4.b5.x10 + yS4.b6.x4 + yS4.b6.x5)
    (yvn.v0 + yvn.v1 + yvn.v5 + yvn.v6 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v5
      + y8n.v6) lb.x1 ub.x1
  let c2 := colTerms (yvp.v0 + yvp.v2 + yvp.v5 + yvp.v6 + yvp.v8 + ysp + y8p.v0 + y8p.v2
      + y8p.v5 + y8p.v6 + yS4.b1.x10 + yS4.b5.x1 + yS4.b5.x11 + yS4.b6.x4 + yS4.b6.x6)
    (yvn.v0 + yvn.v2 + yvn.v5 + yvn.v6 + yvn.v8 + ysn + y8n.v0 + y8n.v2 + y8n.v5
      + y8n.v6) lb.x2 ub.x2
  let c3 := colTerms (yvp.v1 + yvp.v2 + yvp.v5 + yvp.v6 + yvp.v8 + ysp + y8p.v1 + y8p.v2
      + y8p.v5 + y8p.v6 + yS4.b1.x11 + yS4.b5.x2 + yS4.b5.x12 + yS4.b6.x5 + yS4.b6.x6)
    (yvn.v1 + yvn.v2 + yvn.v5 + yvn.v6 + yvn.v8 + ysn + y8n.v1 + y8n.v2 + y8n.v5
      + y8n.v6) lb.x3 ub.x3
  let c4 := colTerms (yvp.v0 + yvp.v3 + yvp.v5 + yvp.v6 + yvp.v8 + ysp + y8p.v0 + y8p.v3
      + y8p.v5 + y8p.v6 + yS4.b1.x12 + yS4.b5.x3 + yS4.b5.x13 + yS4.b6.x4 + yS4.b6.x7)
    (yvn.v0 + yvn.v3 + yvn.v5 + yvn.v6 + yvn.v8 + ysn + y8n.v0 + y8n.v3 + y8n.v5
      + y8n.v6) lb.x4 ub.x4
  let c5 := colTerms (yvp.v1 + yvp.v3 + yvp.v5 + yvp.v6 + yvp.v8 + ysp + y8p.v1 + y8p.v3
      + y8p.v5 + y8p.v6 + yS4.b1.x13 + yS4.b5.x4 + yS4.b5.x14 + yS4.b6.x5 + yS4.b6.x7)
    (yvn.v1 + yvn.v3 + yvn.v5 + yvn.v6 + yvn.v8 + ysn + y8n.v1 + y8n.v3 + y8n.v5
      + y8n.v6) lb.x5 ub.x5
  let c6 := colTerms (yvp.v2 + yvp.v3 + yvp.v5 + yvp.v6 + yvp.v8 + ysp + y8p.v2 + y8p.v3
      + y8p.v5 + y8p.v6 + yS4.b1.x14 + yS4.b5.x5 + yS4.b5.x15 + yS4.b6.x6 + yS4.b6.x7)
    (yvn.v2 + yvn.v3 + yvn.v5 + yvn.v6 + yvn.v8 + ysn + y8n.v2 + y8n.v3 + y8n.v5
      + y8n.v6) lb.x6 ub.x6
  let c7 := colTerms (yvp.v0 + yvp.v4 + yvp.v5 + yvp.v6 + yvp.v8 + ysp + y8p.v0 + y8p.v4
      + y8p.v5 + y8p.v6 + yS4.b1.x15 + yS4.b5.x6 + yS4.b6.x0 + yS4.b6.x4 + yS4.b6.x8)
    (yvn.v0 + yvn.v4 + yvn.v5 + yvn.v6 + yvn.v8 + ysn + y8n.v0 + y8n.v4 + y8n.v5
      + y8n.v6) lb.x7 ub.x7
  let c8 := colTerms (yvp.v1 + yvp.v4 + yvp.v5 + yvp.v6 + yvp.v8 + ysp + y8p.v1 + y8p.v4
      + y8p.v5 + y8p.v6 + yS4.b2.x0 + yS4.b5.x7 + yS4.b6.x1 + yS4.b6.x5 + yS4.b6.x8)
    (yvn.v1 + yvn.v4 + yvn.v5 + yvn.v6 + yvn.v8 + ysn + y8n.v1 + y8n.v4 + y8n.v5
      + y8n.v6) lb.x8 ub.x8
  let c9 := colTerms (yvp.v2 + yvp.v4 + yvp.v5 + yvp.v6 + yvp.v8 + ysp + y8p.v2 + y8p.v4
      + y8p.v5 + y8p.v6 + yS4.b2.x1 + yS4.b5.x8 + yS4.b6.x2 + yS4.b6.x6 + yS4.b6.x8)
    (yvn.v2 + yvn.v4 + yvn.v5 + yvn.v6 + yvn.v8 + ysn + y8n.v2 + y8n.v4 + y8n.v5
      + y8n.v6) lb.x9 ub.x9
  let c10 := colTerms (yvp.v3 + yvp.v4 + yvp.v5 + yvp.v6 + yvp.v8 + ysp + yn0p + y8p.v3
      + y8p.v4 + y8p.v5 + y8p.v6 + yS4.b2.x2 + yS4.b5.x9 + yS4.b6.x3 + yS4.b6.x7 + yS4.b6.x8)
    (yvn.v3 + yvn.v4 + yvn.v5 + yvn.v6 + yvn.v8 + ysn + yn0n + y8n.v3 + y8n.v4 + y8n.v5
      + y8n.v6) lb.x10 ub.x10
  let c11 := colTerms (yvp.v0 + yvp.v1 + yvp.v2 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v2 + y8p.v7 + yS4.b2.x3 + yS4.b4.x6 + yS4.b6.x9 + yS4.b6.x10 + yS4.b6.x11)
    (yvn.v0 + yvn.v1 + yvn.v2 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v2
      + y8n.v7) lb.x11 ub.x11
  let c12 := colTerms (yvp.v0 + yvp.v1 + yvp.v3 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v3 + y8p.v7 + yS4.b2.x4 + yS4.b4.x7 + yS4.b6.x9 + yS4.b6.x12 + yS4.b6.x13)
    (yvn.v0 + yvn.v1 + yvn.v3 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v3
      + y8n.v7) lb.x12 ub.x12
  let c13 := colTerms (yvp.v0 + yvp.v2 + yvp.v3 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v2
      + y8p.v3 + y8p.v7 + yS4.b2.x5 + yS4.b4.x8 + yS4.b6.x10 + yS4.b6.x12 + yS4.b6.x14)
    (yvn.v0 + yvn.v2 + yvn.v3 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v2 + y8n.v3
      + y8n.v7) lb.x13 ub.x13
  let c14 := colTerms (yvp.v1 + yvp.v2 + yvp.v3 + yvp.v7 + yvp.v8 + ysp + y8p.v1 + y8p.v2
      + y8p.v3 + y8p.v7 + yS4.b2.x6 + yS4.b4.x9 + yS4.b6.x11 + yS4.b6.x13 + yS4.b6.x14)
    (yvn.v1 + yvn.v2 + yvn.v3 + yvn.v7 + yvn.v8 + ysn + y8n.v1 + y8n.v2 + y8n.v3
      + y8n.v7) lb.x14 ub.x14
  let c15 := colTerms (yvp.v0 + yvp.v1 + yvp.v4 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v4 + y8p.v7 + yS4.b2.x7 + yS4.b4.x10 + yS4.b6.x9 + yS4.b6.x15 + yS4.b7.x0)
    (yvn.v0 + yvn.v1 + yvn.v4 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v4
      + y8n.v7) lb.x15 ub.x15
  (addP (addP (addP (addP c0 c1) (addP c2 c3)) (addP (addP c4 c5) (addP c6 c7))) (addP (addP
    (addP c8 c9) (addP c10 c11)) (addP (addP c12 c13) (addP c14 c15))))
/-- Block 6 (`j ∈ [96, 112)`) dual objective contribution `(pos, neg)` for `dotAll`. -/
@[expose] def dotBlk6 (yS4 : B8 (B16 Nat)) (lb ub : B16 Nat) (ysp ysn : Nat) (yvp yvn : V9) (yn0p
    yn0n : Nat) (y8p y8n : V9) : Nat × Nat :=
  let c0 := colTerms (yvp.v0 + yvp.v2 + yvp.v4 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v2
      + y8p.v4 + y8p.v7 + yS4.b2.x8 + yS4.b4.x11 + yS4.b6.x10 + yS4.b6.x15 + yS4.b7.x1)
    (yvn.v0 + yvn.v2 + yvn.v4 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v2 + y8n.v4
      + y8n.v7) lb.x0 ub.x0
  let c1 := colTerms (yvp.v1 + yvp.v2 + yvp.v4 + yvp.v7 + yvp.v8 + ysp + y8p.v1 + y8p.v2
      + y8p.v4 + y8p.v7 + yS4.b2.x9 + yS4.b4.x12 + yS4.b6.x11 + yS4.b7.x0 + yS4.b7.x1)
    (yvn.v1 + yvn.v2 + yvn.v4 + yvn.v7 + yvn.v8 + ysn + y8n.v1 + y8n.v2 + y8n.v4
      + y8n.v7) lb.x1 ub.x1
  let c2 := colTerms (yvp.v0 + yvp.v3 + yvp.v4 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v3
      + y8p.v4 + y8p.v7 + yS4.b2.x10 + yS4.b4.x13 + yS4.b6.x12 + yS4.b6.x15 + yS4.b7.x2)
    (yvn.v0 + yvn.v3 + yvn.v4 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v3 + y8n.v4
      + y8n.v7) lb.x2 ub.x2
  let c3 := colTerms (yvp.v1 + yvp.v3 + yvp.v4 + yvp.v7 + yvp.v8 + ysp + y8p.v1 + y8p.v3
      + y8p.v4 + y8p.v7 + yS4.b2.x11 + yS4.b4.x14 + yS4.b6.x13 + yS4.b7.x0 + yS4.b7.x2)
    (yvn.v1 + yvn.v3 + yvn.v4 + yvn.v7 + yvn.v8 + ysn + y8n.v1 + y8n.v3 + y8n.v4
      + y8n.v7) lb.x3 ub.x3
  let c4 := colTerms (yvp.v2 + yvp.v3 + yvp.v4 + yvp.v7 + yvp.v8 + ysp + y8p.v2 + y8p.v3
      + y8p.v4 + y8p.v7 + yS4.b2.x12 + yS4.b4.x15 + yS4.b6.x14 + yS4.b7.x1 + yS4.b7.x2)
    (yvn.v2 + yvn.v3 + yvn.v4 + yvn.v7 + yvn.v8 + ysn + y8n.v2 + y8n.v3 + y8n.v4
      + y8n.v7) lb.x4 ub.x4
  let c5 := colTerms (yvp.v0 + yvp.v1 + yvp.v5 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v5 + y8p.v7 + yS4.b2.x13 + yS4.b5.x0 + yS4.b6.x9 + yS4.b7.x3 + yS4.b7.x4)
    (yvn.v0 + yvn.v1 + yvn.v5 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v5
      + y8n.v7) lb.x5 ub.x5
  let c6 := colTerms (yvp.v0 + yvp.v2 + yvp.v5 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v2
      + y8p.v5 + y8p.v7 + yS4.b2.x14 + yS4.b5.x1 + yS4.b6.x10 + yS4.b7.x3 + yS4.b7.x5)
    (yvn.v0 + yvn.v2 + yvn.v5 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v2 + y8n.v5
      + y8n.v7) lb.x6 ub.x6
  let c7 := colTerms (yvp.v1 + yvp.v2 + yvp.v5 + yvp.v7 + yvp.v8 + ysp + y8p.v1 + y8p.v2
      + y8p.v5 + y8p.v7 + yS4.b2.x15 + yS4.b5.x2 + yS4.b6.x11 + yS4.b7.x4 + yS4.b7.x5)
    (yvn.v1 + yvn.v2 + yvn.v5 + yvn.v7 + yvn.v8 + ysn + y8n.v1 + y8n.v2 + y8n.v5
      + y8n.v7) lb.x7 ub.x7
  let c8 := colTerms (yvp.v0 + yvp.v3 + yvp.v5 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v3
      + y8p.v5 + y8p.v7 + yS4.b3.x0 + yS4.b5.x3 + yS4.b6.x12 + yS4.b7.x3 + yS4.b7.x6)
    (yvn.v0 + yvn.v3 + yvn.v5 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v3 + y8n.v5
      + y8n.v7) lb.x8 ub.x8
  let c9 := colTerms (yvp.v1 + yvp.v3 + yvp.v5 + yvp.v7 + yvp.v8 + ysp + y8p.v1 + y8p.v3
      + y8p.v5 + y8p.v7 + yS4.b3.x1 + yS4.b5.x4 + yS4.b6.x13 + yS4.b7.x4 + yS4.b7.x6)
    (yvn.v1 + yvn.v3 + yvn.v5 + yvn.v7 + yvn.v8 + ysn + y8n.v1 + y8n.v3 + y8n.v5
      + y8n.v7) lb.x9 ub.x9
  let c10 := colTerms (yvp.v2 + yvp.v3 + yvp.v5 + yvp.v7 + yvp.v8 + ysp + y8p.v2 + y8p.v3
      + y8p.v5 + y8p.v7 + yS4.b3.x2 + yS4.b5.x5 + yS4.b6.x14 + yS4.b7.x5 + yS4.b7.x6)
    (yvn.v2 + yvn.v3 + yvn.v5 + yvn.v7 + yvn.v8 + ysn + y8n.v2 + y8n.v3 + y8n.v5
      + y8n.v7) lb.x10 ub.x10
  let c11 := colTerms (yvp.v0 + yvp.v4 + yvp.v5 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v4
      + y8p.v5 + y8p.v7 + yS4.b3.x3 + yS4.b5.x6 + yS4.b6.x15 + yS4.b7.x3 + yS4.b7.x7)
    (yvn.v0 + yvn.v4 + yvn.v5 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v4 + y8n.v5
      + y8n.v7) lb.x11 ub.x11
  let c12 := colTerms (yvp.v1 + yvp.v4 + yvp.v5 + yvp.v7 + yvp.v8 + ysp + y8p.v1 + y8p.v4
      + y8p.v5 + y8p.v7 + yS4.b3.x4 + yS4.b5.x7 + yS4.b7.x0 + yS4.b7.x4 + yS4.b7.x7)
    (yvn.v1 + yvn.v4 + yvn.v5 + yvn.v7 + yvn.v8 + ysn + y8n.v1 + y8n.v4 + y8n.v5
      + y8n.v7) lb.x12 ub.x12
  let c13 := colTerms (yvp.v2 + yvp.v4 + yvp.v5 + yvp.v7 + yvp.v8 + ysp + y8p.v2 + y8p.v4
      + y8p.v5 + y8p.v7 + yS4.b3.x5 + yS4.b5.x8 + yS4.b7.x1 + yS4.b7.x5 + yS4.b7.x7)
    (yvn.v2 + yvn.v4 + yvn.v5 + yvn.v7 + yvn.v8 + ysn + y8n.v2 + y8n.v4 + y8n.v5
      + y8n.v7) lb.x13 ub.x13
  let c14 := colTerms (yvp.v3 + yvp.v4 + yvp.v5 + yvp.v7 + yvp.v8 + ysp + yn0p + y8p.v3
      + y8p.v4 + y8p.v5 + y8p.v7 + yS4.b3.x6 + yS4.b5.x9 + yS4.b7.x2 + yS4.b7.x6 + yS4.b7.x7)
    (yvn.v3 + yvn.v4 + yvn.v5 + yvn.v7 + yvn.v8 + ysn + yn0n + y8n.v3 + y8n.v4 + y8n.v5
      + y8n.v7) lb.x14 ub.x14
  let c15 := colTerms (yvp.v0 + yvp.v1 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v1
      + y8p.v6 + y8p.v7 + yS4.b3.x7 + yS4.b5.x10 + yS4.b6.x9 + yS4.b7.x8 + yS4.b7.x9)
    (yvn.v0 + yvn.v1 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v1 + y8n.v6
      + y8n.v7) lb.x15 ub.x15
  (addP (addP (addP (addP c0 c1) (addP c2 c3)) (addP (addP c4 c5) (addP c6 c7))) (addP (addP
    (addP c8 c9) (addP c10 c11)) (addP (addP c12 c13) (addP c14 c15))))
/-- Block 7 (`j ∈ [112, 126)`) dual objective contribution `(pos, neg)` for `dotAll`. -/
@[expose] def dotBlk7 (yS4 : B8 (B16 Nat)) (lb ub : B16 Nat) (ysp ysn : Nat) (yvp yvn : V9) (yn0p
    yn0n : Nat) (y8p y8n : V9) : Nat × Nat :=
  let c0 := colTerms (yvp.v0 + yvp.v2 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v2
      + y8p.v6 + y8p.v7 + yS4.b3.x8 + yS4.b5.x11 + yS4.b6.x10 + yS4.b7.x8 + yS4.b7.x10)
    (yvn.v0 + yvn.v2 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v2 + y8n.v6
      + y8n.v7) lb.x0 ub.x0
  let c1 := colTerms (yvp.v1 + yvp.v2 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v1 + y8p.v2
      + y8p.v6 + y8p.v7 + yS4.b3.x9 + yS4.b5.x12 + yS4.b6.x11 + yS4.b7.x9 + yS4.b7.x10)
    (yvn.v1 + yvn.v2 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v1 + y8n.v2 + y8n.v6
      + y8n.v7) lb.x1 ub.x1
  let c2 := colTerms (yvp.v0 + yvp.v3 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v3
      + y8p.v6 + y8p.v7 + yS4.b3.x10 + yS4.b5.x13 + yS4.b6.x12 + yS4.b7.x8 + yS4.b7.x11)
    (yvn.v0 + yvn.v3 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v3 + y8n.v6
      + y8n.v7) lb.x2 ub.x2
  let c3 := colTerms (yvp.v1 + yvp.v3 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v1 + y8p.v3
      + y8p.v6 + y8p.v7 + yS4.b3.x11 + yS4.b5.x14 + yS4.b6.x13 + yS4.b7.x9 + yS4.b7.x11)
    (yvn.v1 + yvn.v3 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v1 + y8n.v3 + y8n.v6
      + y8n.v7) lb.x3 ub.x3
  let c4 := colTerms (yvp.v2 + yvp.v3 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v2 + y8p.v3
      + y8p.v6 + y8p.v7 + yS4.b3.x12 + yS4.b5.x15 + yS4.b6.x14 + yS4.b7.x10 + yS4.b7.x11)
    (yvn.v2 + yvn.v3 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v2 + y8n.v3 + y8n.v6
      + y8n.v7) lb.x4 ub.x4
  let c5 := colTerms (yvp.v0 + yvp.v4 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v4
      + y8p.v6 + y8p.v7 + yS4.b3.x13 + yS4.b6.x0 + yS4.b6.x15 + yS4.b7.x8 + yS4.b7.x12)
    (yvn.v0 + yvn.v4 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v4 + y8n.v6
      + y8n.v7) lb.x5 ub.x5
  let c6 := colTerms (yvp.v1 + yvp.v4 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v1 + y8p.v4
      + y8p.v6 + y8p.v7 + yS4.b3.x14 + yS4.b6.x1 + yS4.b7.x0 + yS4.b7.x9 + yS4.b7.x12)
    (yvn.v1 + yvn.v4 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v1 + y8n.v4 + y8n.v6
      + y8n.v7) lb.x6 ub.x6
  let c7 := colTerms (yvp.v2 + yvp.v4 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v2 + y8p.v4
      + y8p.v6 + y8p.v7 + yS4.b3.x15 + yS4.b6.x2 + yS4.b7.x1 + yS4.b7.x10 + yS4.b7.x12)
    (yvn.v2 + yvn.v4 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v2 + y8n.v4 + y8n.v6
      + y8n.v7) lb.x7 ub.x7
  let c8 := colTerms (yvp.v3 + yvp.v4 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + yn0p + y8p.v3
      + y8p.v4 + y8p.v6 + y8p.v7 + yS4.b4.x0 + yS4.b6.x3 + yS4.b7.x2 + yS4.b7.x11 + yS4.b7.x12)
    (yvn.v3 + yvn.v4 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + yn0n + y8n.v3 + y8n.v4 + y8n.v6
      + y8n.v7) lb.x8 ub.x8
  let c9 := colTerms (yvp.v0 + yvp.v5 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v0 + y8p.v5
      + y8p.v6 + y8p.v7 + yS4.b4.x1 + yS4.b6.x4 + yS4.b7.x3 + yS4.b7.x8 + yS4.b7.x13)
    (yvn.v0 + yvn.v5 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v0 + y8n.v5 + y8n.v6
      + y8n.v7) lb.x9 ub.x9
  let c10 := colTerms (yvp.v1 + yvp.v5 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v1 + y8p.v5
      + y8p.v6 + y8p.v7 + yS4.b4.x2 + yS4.b6.x5 + yS4.b7.x4 + yS4.b7.x9 + yS4.b7.x13)
    (yvn.v1 + yvn.v5 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v1 + y8n.v5 + y8n.v6
      + y8n.v7) lb.x10 ub.x10
  let c11 := colTerms (yvp.v2 + yvp.v5 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + y8p.v2 + y8p.v5
      + y8p.v6 + y8p.v7 + yS4.b4.x3 + yS4.b6.x6 + yS4.b7.x5 + yS4.b7.x10 + yS4.b7.x13)
    (yvn.v2 + yvn.v5 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + y8n.v2 + y8n.v5 + y8n.v6
      + y8n.v7) lb.x11 ub.x11
  let c12 := colTerms (yvp.v3 + yvp.v5 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + yn0p + y8p.v3
      + y8p.v5 + y8p.v6 + y8p.v7 + yS4.b4.x4 + yS4.b6.x7 + yS4.b7.x6 + yS4.b7.x11 + yS4.b7.x13)
    (yvn.v3 + yvn.v5 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + yn0n + y8n.v3 + y8n.v5 + y8n.v6
      + y8n.v7) lb.x12 ub.x12
  let c13 := colTerms (yvp.v4 + yvp.v5 + yvp.v6 + yvp.v7 + yvp.v8 + ysp + yn0p + y8p.v4
      + y8p.v5 + y8p.v6 + y8p.v7 + yS4.b4.x5 + yS4.b6.x8 + yS4.b7.x7 + yS4.b7.x12 + yS4.b7.x13)
    (yvn.v4 + yvn.v5 + yvn.v6 + yvn.v7 + yvn.v8 + ysn + yn0n + y8n.v4 + y8n.v5 + y8n.v6
      + y8n.v7) lb.x13 ub.x13
  (addP (addP (addP c0 (addP c1 c2)) (addP (addP c3 c4) (addP c5 c6))) (addP (addP c7 (addP c8
    c9)) (addP (addP c10 c11) (addP c12 c13))))

/-- Aggregate dual objective contribution `(pos, neg)` across all 126 `5`-subset columns. -/
@[expose] def dotAll (yS4 lb ub : B8 (B16 Nat)) (ysp ysn yn0p yn0n yc4 : Nat)
    (yvp yvn y8p y8n : V9) : Nat × Nat :=
  let p0 := dotBlk0 yS4 lb.b0 ub.b0 ysp ysn yvp yvn yc4
  let p1 := dotBlk1 yS4 lb.b1 ub.b1 ysp ysn yvp yvn yc4
  let p2 := dotBlk2 yS4 lb.b2 ub.b2 ysp ysn yvp yvn
  let p3 := dotBlk3 yS4 lb.b3 ub.b3 ysp ysn yvp yvn yn0p yn0n yc4 y8p y8n
  let p4 := dotBlk4 yS4 lb.b4 ub.b4 ysp ysn yvp yvn y8p y8n
  let p5 := dotBlk5 yS4 lb.b5 ub.b5 ysp ysn yvp yvn yn0p yn0n y8p y8n
  let p6 := dotBlk6 yS4 lb.b6 ub.b6 ysp ysn yvp yvn yn0p yn0n y8p y8n
  let p7 := dotBlk7 yS4 lb.b7 ub.b7 ysp ysn yvp yvn yn0p yn0n y8p y8n
  addP (addP (addP p0 p1) (addP p2 p3)) (addP (addP p4 p5) (addP p6 p7))

/-- Sum of all entries in a `B8 (B16 Nat)`. -/
@[expose] def sumB8 (t : B8 (B16 Nat)) : Nat :=
  let s (b : B16 Nat) :=
    ((b.x0 + b.x1) + (b.x2 + b.x3)) + ((b.x4 + b.x5) + (b.x6 + b.x7)) +
    (((b.x8 + b.x9) + (b.x10 + b.x11)) + ((b.x12 + b.x13) + (b.x14 + b.x15)))
  ((s t.b0 + s t.b1) + (s t.b2 + s t.b3)) + ((s t.b4 + s t.b5) + (s t.b6 + s t.b7))

/-- Sum of entries in a `V9`. -/
@[expose] def sumV9 (a : V9) : Nat :=
  (((a.v0 + a.v1) + (a.v2 + a.v3)) + ((a.v4 + a.v5) + (a.v6 + a.v7))) + a.v8

/-- Dot product of two `V9` vectors. -/
@[expose] def dotV9 (a b : V9) : Nat :=
  (((a.v0 * b.v0 + a.v1 * b.v1) + (a.v2 * b.v2 + a.v3 * b.v3)) +
   ((a.v4 * b.v4 + a.v5 * b.v5) + (a.v6 * b.v6 + a.v7 * b.v7))) + a.v8 * b.v8

/-- Farkas dual multipliers at a leaf of the branch-and-bound tree. -/
structure CertLeaf where
  /-- Multipliers for `S4` covering constraints. -/ yS4 : B8 (B16 Nat) := zB8
  /-- Multiplier for `∑ x ≤ 70`. -/ ysp : Nat := 0
  /-- Multiplier for `∑ x ≥ 70`. -/ ysn : Nat := 0
  /-- Multipliers for `deg v ≥ 35`. -/ yd35 : V9 := zV9
  /-- Multipliers for `deg v ≤ degHi v`. -/ ydhi : V9 := zV9
  /-- Multipliers for `deg v ≥ degLo v`. -/ ydlo : V9 := zV9
  /-- Multiplier for `n0 ≤ n0Hi`. -/ yn0hi : Nat := 0
  /-- Multiplier for `n0 ≥ n0Lo`. -/ yn0lo : Nat := 0
  /-- Multiplier for `c4 ≤ 4`. -/ yc4 : Nat := 0
  /-- Symmetry weight 0 (`d1 ≤ d0`). -/ sym0 : Nat := 0
  /-- Symmetry weight 1 (`d2 ≤ d0`). -/ sym1 : Nat := 0
  /-- Symmetry weight 2 (`d3 ≤ d0`). -/ sym2 : Nat := 0
  /-- Symmetry weight 3 (`d4 ≤ d0`). -/ sym3 : Nat := 0
  /-- Symmetry weight 4 (`d5 ≤ d0`). -/ sym4 : Nat := 0
  /-- Symmetry weight 5 (`d6 ≤ d0`). -/ sym5 : Nat := 0
  /-- Symmetry weight 6 (`d7 ≤ d0`). -/ sym6 : Nat := 0
  /-- Symmetry weight 7 (`d8 ≤ d0`). -/ sym7 : Nat := 0
  /-- Symmetry weight 8 (`d2 ≤ d1`). -/ sym8 : Nat := 0
  /-- Symmetry weight 9 (`Aut(G_T)`). -/ sym9 : Nat := 0
  /-- Symmetry weight 10 (`Aut(G_T)`). -/ sym10 : Nat := 0
  /-- Symmetry weight 11 (`Aut(G_T)`). -/ sym11 : Nat := 0
  /-- Symmetry weight 12 (`K33 d8 ≤ d7`). -/ sym12 : Nat := 0
  /-- Symmetry weight 13 (`K33 d6 ≤ d3`). -/ sym13 : Nat := 0
  /-- Pair-8 weight 0 (`p_{1,8} ≤ p_{0,8}`). -/ p80 : Nat := 0
  /-- Pair-8 weight 1 (`p_{2,8} ≤ p_{1,8}`). -/ p81 : Nat := 0
  /-- Pair-8 weight 2 (`p_{4,8} ≤ p_{3,8}`). -/ p82 : Nat := 0
  /-- Pair-8 weight 3 (`K33 p_{5,8} ≤ p_{4,8}`). -/ p83 : Nat := 0
  /-- Pair-8 weight 4 (`K33 p_{7,8} ≤ p_{6,8}`). -/ p84 : Nat := 0

/-- Branching state bounding variables, vertex degrees, `n0`, and active case flags. -/
structure TreeState where
  /-- Lower bounds on variables. -/ lb : B8 (B16 Nat)
  /-- Upper bounds on variables. -/ ub : B8 (B16 Nat)
  /-- Lower bounds on vertex degrees. -/ degLo : V9
  /-- Upper bounds on vertex degrees. -/ degHi : V9
  /-- Lower bound on `n0`. -/ n0Lo : Nat
  /-- Upper bound on `n0`. -/ n0Hi : Nat
  /-- Whether `35 ≤ deg v` holds. -/ hasNondeg : Bool
  /-- Whether `c4 ≤ 4` holds. -/ c4le4 : Bool
  /-- Symmetry mode: `0` none, `1` `K33`, `2` `Prism`. -/ symMode : Nat
  /-- Whether pair-8 inequalities hold. -/ pair8 : Bool

/-- Check whether a leaf certificate refutes `st`. -/
@[expose] def checkLeaf (st : TreeState) (lf : CertLeaf) : Bool :=
  let okFlags :=
    (lf.yS4.b7.x14 + lf.yS4.b7.x15 == 0) &&
    (st.hasNondeg || sumV9 lf.yd35 == 0) &&
    (st.c4le4 || lf.yc4 == 0) &&
    (st.symMode != 0 || (lf.sym0 + lf.sym1 + lf.sym2 + lf.sym3 + lf.sym4 + lf.sym5 +
      lf.sym6 + lf.sym7 + lf.sym8 + lf.sym9 + lf.sym10 + lf.sym11 + lf.sym12 + lf.sym13 == 0)) &&
    (st.symMode == 1 || (lf.sym12 + lf.sym13 == 0)) &&
    (st.pair8 || (lf.p80 + lf.p81 + lf.p82 + lf.p83 + lf.p84 == 0)) &&
    (st.symMode == 1 || (lf.p83 + lf.p84 == 0))
  let yvp : V9 :=
    { v0 := lf.ydhi.v0
    , v1 := lf.ydhi.v1 + lf.sym0
    , v2 := lf.ydhi.v2 + lf.sym1 + lf.sym8
    , v3 := lf.ydhi.v3 + lf.sym2
    , v4 := lf.ydhi.v4 + lf.sym3 + lf.sym9
    , v5 := lf.ydhi.v5 + lf.sym4 + lf.sym10
    , v6 := lf.ydhi.v6 + lf.sym5 + (if st.symMode == 1 then lf.sym13 else lf.sym11)
    , v7 := lf.ydhi.v7 + lf.sym6 + (if st.symMode == 1 then lf.sym11 else lf.sym9 + lf.sym11)
    , v8 := lf.ydhi.v8 + lf.sym7 + (if st.symMode == 1 then lf.sym12 else lf.sym10 + lf.sym11) }
  let yvn : V9 :=
    { v0 := lf.ydlo.v0 + lf.yd35.v0 +
        (lf.sym0 + lf.sym1 + lf.sym2 + lf.sym3 + lf.sym4 + lf.sym5 + lf.sym6 + lf.sym7)
    , v1 := lf.ydlo.v1 + lf.yd35.v1 + lf.sym8
    , v2 := lf.ydlo.v2 + lf.yd35.v2
    , v3 := lf.ydlo.v3 + lf.yd35.v3 + (if st.symMode == 1 then lf.sym9 + lf.sym13 else lf.sym9 +
      lf.sym11)
    , v4 := lf.ydlo.v4 + lf.yd35.v4 + (if st.symMode == 1 then lf.sym10 else lf.sym10 + lf.sym11)
    , v5 := lf.ydlo.v5 + lf.yd35.v5 + (if st.symMode == 1 then 0 else lf.sym11)
    , v6 := lf.ydlo.v6 + lf.yd35.v6 + (if st.symMode == 1 then lf.sym11 else lf.sym9)
    , v7 := lf.ydlo.v7 + lf.yd35.v7 + (if st.symMode == 1 then lf.sym12 else lf.sym10)
    , v8 := lf.ydlo.v8 + lf.yd35.v8 }
  let y8p : V9 :=
    { v0 := 0, v1 := lf.p80, v2 := lf.p81, v3 := 0, v4 := lf.p82
    , v5 := lf.p83, v6 := 0, v7 := lf.p84, v8 := 0 }
  let y8n : V9 :=
    { v0 := lf.p80, v1 := lf.p81, v2 := 0, v3 := lf.p82, v4 := lf.p83
    , v5 := 0, v6 := lf.p84, v7 := 0, v8 := 0 }
  let d := dotAll lf.yS4 st.lb st.ub lf.ysp lf.ysn lf.yn0hi lf.yn0lo lf.yc4 yvp yvn y8p y8n
  let rhsPos :=
    3 * sumB8 lf.yS4 + 70 * lf.ysp + dotV9 st.degHi lf.ydhi + st.n0Hi * lf.yn0hi + 4 * lf.yc4
  let rhsNeg := 70 * lf.ysn + 35 * sumV9 lf.yd35 + dotV9 st.degLo lf.ydlo + st.n0Lo * lf.yn0lo
  okFlags && decide (d.2 + rhsPos < d.1 + rhsNeg)

/-- Branch-and-bound Farkas certificate tree. -/
inductive CertTree where
  | leaf (lf : CertLeaf)
  | brVar (j k : Nat) (l r : CertTree)
  | brN0 (k : Nat) (l r : CertTree)
  | brDeg (v k : Nat) (l r : CertTree)

/-- Left child state for branching on `x_j ≤ k`. -/
@[expose] def stepVarL (st : TreeState) (j k : Nat) : TreeState :=
  { st with ub := b8Set st.ub j (min (b8Get st.ub j) k) }

/-- Right child state for branching on `k + 1 ≤ x_j`. -/
@[expose] def stepVarR (st : TreeState) (j k : Nat) : TreeState :=
  { st with lb := b8Set st.lb j (max (b8Get st.lb j) (k + 1)) }

/-- Left child state for branching on `n0 ≤ k`. -/
@[expose] def stepN0L (st : TreeState) (k : Nat) : TreeState :=
  { st with n0Hi := min st.n0Hi k }

/-- Right child state for branching on `k + 1 ≤ n0`. -/
@[expose] def stepN0R (st : TreeState) (k : Nat) : TreeState :=
  { st with n0Lo := max st.n0Lo (k + 1) }

/-- Left child state for branching on `deg v ≤ k`. -/
@[expose] def stepDegL (st : TreeState) (v k : Nat) : TreeState :=
  { st with degHi := v9Set st.degHi v (min (v9Get st.degHi v) k) }

/-- Right child state for branching on `k + 1 ≤ deg v`. -/
@[expose] def stepDegR (st : TreeState) (v k : Nat) : TreeState :=
  { st with degLo := v9Set st.degLo v (max (v9Get st.degLo v) (k + 1)) }

/-- Verify a branch-and-bound certificate tree against `st`. -/
@[expose] def checkState (st : TreeState) : CertTree → Bool
  | .leaf lf => checkLeaf st lf
  | .brVar j k l r =>
      decide (j < 126) && checkState (stepVarL st j k) l && checkState (stepVarR st j k) r
  | .brN0 k l r => checkState (stepN0L st k) l && checkState (stepN0R st k) r
  | .brDeg v k l r =>
      decide (v < 9) && checkState (stepDegL st v k) l && checkState (stepDegR st v k) r

theorem checkState_brVar (st : TreeState) (j k : Nat) (hj : j < 126) (l r : CertTree)
    (hl : checkState (stepVarL st j k) l = true)
    (hr : checkState (stepVarR st j k) r = true) :
    checkState st (.brVar j k l r) = true := by
  show (decide (j < 126) && checkState (stepVarL st j k) l &&
    checkState (stepVarR st j k) r) = true
  simp [hj, hl, hr]

theorem checkState_brN0 (st : TreeState) (k : Nat) (l r : CertTree)
    (hl : checkState (stepN0L st k) l = true)
    (hr : checkState (stepN0R st k) r = true) :
    checkState st (.brN0 k l r) = true := by
  show (checkState (stepN0L st k) l && checkState (stepN0R st k) r) = true
  simp [hl, hr]

theorem checkState_brDeg (st : TreeState) (v k : Nat) (hv : v < 9) (l r : CertTree)
    (hl : checkState (stepDegL st v k) l = true)
    (hr : checkState (stepDegR st v k) r = true) :
    checkState st (.brDeg v k l r) = true := by
  show (decide (v < 9) && checkState (stepDegL st v k) l &&
    checkState (stepDegR st v k) r) = true
  simp [hv, hl, hr]

end Papers.arxiv_2203_02283
