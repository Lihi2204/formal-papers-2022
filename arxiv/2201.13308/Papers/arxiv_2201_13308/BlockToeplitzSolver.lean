module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina S. Apanovich, Alexander P. Lyapin,
   Konstantin V. Shadrin, "Solving the Cauchy problem for a three-dimensional difference
   equation in a parallelepiped", arXiv:2201.13308v1, https://arxiv.org/abs/2201.13308v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2201_13308.DifferenceOperator

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block-Toeplitz Layer System, Unique Solvability, and Exact Layer-by-Layer Algorithm

This module formalizes the block-Toeplitz linear system underlying the layer-by-layer method of
Marina S. Apanovich, Alexander P. Lyapin, and Konstantin V. Shadrin, *Solving the Cauchy problem
for a three-dimensional difference equation in a parallelepiped* (`arXiv:2201.13308v1`), proves
Apanovich's unique solvability theorem under the strict diagonal dominance condition (Section 2,
Equation (10)), and verifies the correctness of the repaired layer-by-layer algorithm from
Sections 3–5 (see `README.md#formalization-notes` for details on the Section 5 pseudocode
indexing and block-dimension adjustments).

## Main declarations

- `DifferenceOperator.toeplitzBlock3D`: the `(nx × nx)` banded Toeplitz block `T_k` for block
  offset `k : ℤ` and horizontal stencil `(bx, by_, m, xβ, yβ)`.
- `DifferenceOperator.blockToeplitz3D`: the block-Toeplitz matrix `T` on
  `Fin ny × Fin nx` whose `(r, c)`-th block equals `toeplitzBlock3D bx by_ m xβ yβ c nx (c - r)`.
- `DifferenceOperator.blockToeplitz3D_isStrictlyRowDiagDominant`: strict row diagonal dominance of
  `blockToeplitz3D` from `IsTopLayerDiagDominant3D`.
- `DifferenceOperator.blockToeplitz3D_isStrictlyColDiagDominant`: strict column diagonal dominance
  of `blockToeplitz3D` from `IsTopLayerDiagDominant3D`.
- `DifferenceOperator.blockToeplitz3D_det_ne_zero`, `DifferenceOperator.blockToeplitz3D_isUnit`,
  `DifferenceOperator.blockToeplitz3D_isUnit_of_weakDiagDom`: nonsingularity and invertibility of
  `blockToeplitz3D` over any `NormedField K` under Equation (10) (and under weak dominance with
  `c_{xβ, yβ, m} ≠ 0` via Taussky's theorem).
- `DifferenceOperator.isInteriorXY`, `DifferenceOperator.isInteriorXY_iff`,
  `DifferenceOperator.boundaryMask3D`, `DifferenceOperator.boundaryMask3D_def`,
  `DifferenceOperator.boundaryMask3D_of_interior`,
  `DifferenceOperator.boundaryMask3D_of_not_interior`, `DifferenceOperator.layerRhs3D`:
  interior domain, boundary masking, and known-data right-hand side vector.
- `DifferenceOperator.blockToeplitz3D_mulVec_eq_layerRhs3D_iff`: exact algebraic equivalence between
  the top-layer difference equations `P(δ₁, δ₂, δ₃) f(x, y, z) = g(x, y, z)` and the linear system
  `T *ᵥ u = b`.
- `DifferenceOperator.solveCauchy3D`: the repaired recursive layer-by-layer solver computing the
  unique solution on `parallelepiped3D Bx By` at any layer `z`.
- `DifferenceOperator.solveCauchy3D_isCauchySolution3D`: proof that `solveCauchy3D` satisfies the
  3D Cauchy problem (Equations (8)–(9)).
- `DifferenceOperator.eq_solveCauchy3D_of_isCauchySolution3D`: uniqueness on
  `parallelepiped3D Bx By` of any solution to the 3D Cauchy problem under
  `IsTopLayerDiagDominant3D`.
- `DifferenceOperator.existsUnique_cauchySolution3D`: full existence and uniqueness theorem for the
  3D Cauchy problem (Equations (8)–(9)) under Equation (10) (citing `[22]` in Section 2).
- `DifferenceOperator.existsUnique_cauchySolution3D_of_weakDiagDom`: extension to weak top-layer
  diagonal dominance with `c_{xβ, yβ, m} ≠ 0` on finite parallelepipeds.
- `DifferenceOperator.blockToeplitz3D_size_formula`: algebraic verification of the `sizeTblock`
  formula from Section 5 (lines 616–619).

## Source correspondence

`sn-article.tex` (`arXiv:2201.13308v1`, Sections 2, 3, and 5):
- Section 2, Equation (10) (lines 233–237):
  `DifferenceOperator.blockToeplitz3D_isStrictlyRowDiagDominant`,
  `DifferenceOperator.blockToeplitz3D_det_ne_zero`, `DifferenceOperator.blockToeplitz3D_isUnit`,
  `DifferenceOperator.existsUnique_cauchySolution3D`.
- Section 3 & Section 5 (lines 329–348, 596–746):
  `DifferenceOperator.toeplitzBlock3D`, `DifferenceOperator.blockToeplitz3D`,
  `DifferenceOperator.layerRhs3D`, `DifferenceOperator.blockToeplitz3D_mulVec_eq_layerRhs3D_iff`,
  `DifferenceOperator.solveCauchy3D`, `DifferenceOperator.solveCauchy3D_isCauchySolution3D`,
  `DifferenceOperator.eq_solveCauchy3D_of_isCauchySolution3D`,
  `DifferenceOperator.blockToeplitz3D_size_formula`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2201_13308

namespace DifferenceOperator

/-! ### Block-Toeplitz matrix construction and strict diagonal dominance -/

section BlockToeplitz

variable {K : Type*}

/-- Entry of the top-layer stencil coefficient `c_{ix, iy, m}` at integer offsets
`(dx, dy) = (ix - xβ, iy - yβ)`, returning `0` when `(xβ + dx, yβ + dy)` falls outside
`[0, bx] × [0, by_]`. -/
def topLayerCoeffOffset [Zero K] (bx by_ m xβ yβ : ℕ) (c : ℕ → ℕ → ℕ → K)
    (dx dy : ℤ) : K :=
  let ix : ℤ := (xβ : ℤ) + dx
  let iy : ℤ := (yβ : ℤ) + dy
  if 0 ≤ ix ∧ ix ≤ (bx : ℤ) ∧ 0 ≤ iy ∧ iy ≤ (by_ : ℤ) then
    c ix.toNat iy.toNat m
  else
    0

/-- Definitional expansion of `topLayerCoeffOffset`. -/
theorem topLayerCoeffOffset_def [Zero K] (bx by_ m xβ yβ : ℕ) (c : ℕ → ℕ → ℕ → K)
    (dx dy : ℤ) :
    topLayerCoeffOffset bx by_ m xβ yβ c dx dy =
      if 0 ≤ (xβ : ℤ) + dx ∧ (xβ : ℤ) + dx ≤ (bx : ℤ) ∧
         0 ≤ (yβ : ℤ) + dy ∧ (yβ : ℤ) + dy ≤ (by_ : ℤ) then
        c ((xβ : ℤ) + dx).toNat ((yβ : ℤ) + dy).toNat m
      else 0 := rfl

/-- At zero offset `(0, 0)`, `topLayerCoeffOffset` returns the pivot coefficient `c_{xβ, yβ, m}`
when `xβ ≤ bx` and `yβ ≤ by_`. -/
@[simp, grind =]
theorem topLayerCoeffOffset_zero [Zero K] {bx by_ m xβ yβ : ℕ}
    (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_) (c : ℕ → ℕ → ℕ → K) :
    topLayerCoeffOffset bx by_ m xβ yβ c 0 0 = c xβ yβ m := by
  simp [topLayerCoeffOffset_def, hxβ, hyβ]

/-- Evaluation of `topLayerCoeffOffset` when the shifted coordinates are given as `ℕ` indices
`ix ≤ bx` and `iy ≤ by_`. -/
theorem topLayerCoeffOffset_sub_nat [Zero K] {bx by_ m xβ yβ ix iy : ℕ}
    (hix : ix ≤ bx) (hiy : iy ≤ by_) (c : ℕ → ℕ → ℕ → K) :
    topLayerCoeffOffset bx by_ m xβ yβ c ((ix : ℤ) - (xβ : ℤ)) ((iy : ℤ) - (yβ : ℤ)) =
      c ix iy m := by
  have hx : (xβ : ℤ) + ((ix : ℤ) - (xβ : ℤ)) = (ix : ℤ) := by ring
  have hy : (yβ : ℤ) + ((iy : ℤ) - (yβ : ℤ)) = (iy : ℤ) := by ring
  have hcond :
      0 ≤ (ix : ℤ) ∧ (ix : ℤ) ≤ (bx : ℤ) ∧ 0 ≤ (iy : ℤ) ∧ (iy : ℤ) ≤ (by_ : ℤ) := by omega
  rw [topLayerCoeffOffset_def, hx, hy]
  simp [hcond]

/-- The `(nx × nx)` Toeplitz block `T_{dy}` corresponding to vertical block offset `dy : ℤ`
(Section 4, Equation (22), and Section 5, lines 624–717): its `(i, j)`-entry is
`c_{xβ + (j - i), yβ + dy, m}` (or `0` outside `[0, bx] × [0, by_]`). -/
def toeplitzBlock3D [Zero K] (bx by_ m xβ yβ : ℕ) (c : ℕ → ℕ → ℕ → K) (nx : ℕ) (dy : ℤ) :
    Matrix (Fin nx) (Fin nx) K :=
  Matrix.of fun i j ↦ topLayerCoeffOffset bx by_ m xβ yβ c ((j : ℤ) - (i : ℤ)) dy

/-- Entry formula for `toeplitzBlock3D`. -/
@[simp, grind =]
theorem toeplitzBlock3D_apply [Zero K] (bx by_ m xβ yβ : ℕ) (c : ℕ → ℕ → ℕ → K) (nx : ℕ)
    (dy : ℤ) (i j : Fin nx) :
    toeplitzBlock3D bx by_ m xβ yβ c nx dy i j =
      topLayerCoeffOffset bx by_ m xβ yβ c ((j : ℤ) - (i : ℤ)) dy := rfl

/-- `toeplitzBlock3D` is Toeplitz: entries depend only on the difference `j - i`. -/
theorem toeplitzBlock3D_isToeplitz [Zero K] (bx by_ m xβ yβ : ℕ) (c : ℕ → ℕ → ℕ → K) (nx : ℕ)
    (dy : ℤ) {i₁ j₁ i₂ j₂ : Fin nx} (h : (j₁ : ℤ) - (i₁ : ℤ) = (j₂ : ℤ) - (i₂ : ℤ)) :
    toeplitzBlock3D bx by_ m xβ yβ c nx dy i₁ j₁ =
      toeplitzBlock3D bx by_ m xβ yβ c nx dy i₂ j₂ := by
  simp [toeplitzBlock3D_apply, h]

/-- The block-Toeplitz matrix `T` on `Fin ny × Fin nx` for a single `z`-layer of the 3D Cauchy
problem (Section 4, Equation (21), and Section 5, lines 613–717). Row `(ry, rx)` corresponds to
stencil equation `(rx, ry)` and column `(cy, cx)` corresponds to unknown `(xβ + cx, yβ + cy)`. -/
def blockToeplitz3D [Zero K] (bx by_ m xβ yβ : ℕ) (c : ℕ → ℕ → ℕ → K) (ny nx : ℕ) :
    Matrix (Fin ny × Fin nx) (Fin ny × Fin nx) K :=
  Matrix.of fun r cIdx ↦
    toeplitzBlock3D bx by_ m xβ yβ c nx ((cIdx.1 : ℤ) - (r.1 : ℤ)) r.2 cIdx.2

/-- Entry formula for `blockToeplitz3D`. -/
@[simp, grind =]
theorem blockToeplitz3D_apply [Zero K] (bx by_ m xβ yβ : ℕ) (c : ℕ → ℕ → ℕ → K) (ny nx : ℕ)
    (r cIdx : Fin ny × Fin nx) :
    blockToeplitz3D bx by_ m xβ yβ c ny nx r cIdx =
      topLayerCoeffOffset bx by_ m xβ yβ c
        ((cIdx.2 : ℤ) - (r.2 : ℤ)) ((cIdx.1 : ℤ) - (r.1 : ℤ)) := rfl

/-- Block-Toeplitz property: the `(ry, cy)`-block of `blockToeplitz3D` depends only on
`cy - ry` and equals `toeplitzBlock3D bx by_ m xβ yβ c nx (cy - ry)`. -/
theorem blockToeplitz3D_block [Zero K] (bx by_ m xβ yβ : ℕ) (c : ℕ → ℕ → ℕ → K) (ny nx : ℕ)
    (ry cy : Fin ny) (rx cx : Fin nx) :
    blockToeplitz3D bx by_ m xβ yβ c ny nx (ry, rx) (cy, cx) =
      toeplitzBlock3D bx by_ m xβ yβ c nx ((cy : ℤ) - (ry : ℤ)) rx cx := rfl

/-- Diagonal entries of `blockToeplitz3D` all equal the pivot coefficient `c_{xβ, yβ, m}`. -/
theorem blockToeplitz3D_diag [Zero K] {bx by_ m xβ yβ : ℕ}
    (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_) (c : ℕ → ℕ → ℕ → K) (ny nx : ℕ)
    (idx : Fin ny × Fin nx) :
    blockToeplitz3D bx by_ m xβ yβ c ny nx idx idx = c xβ yβ m := by
  simp [blockToeplitz3D_apply, hxβ, hyβ]

/-- Private filtered bound on off-diagonal row `ℓ₁` sums of `blockToeplitz3D`, used for both the
global strict bound and the boundary-missing Taussky bound. -/
private theorem blockToeplitz3D_offDiagRowSum_le_filter [NormedAddCommGroup K]
    {bx by_ m xβ yβ : ℕ} (c : ℕ → ℕ → ℕ → K) (ny nx : ℕ) (r : Fin ny × Fin nx)
    {P : ℕ × ℕ → Prop} [DecidablePred P]
    (hP : ∀ cIdx : Fin ny × Fin nx, cIdx ≠ r →
      0 ≤ (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) →
      (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ≤ (bx : ℤ) →
      0 ≤ (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) →
      (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ≤ (by_ : ℤ) →
      P (((xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ))).toNat,
         ((yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ))).toNat)) :
    (blockToeplitz3D bx by_ m xβ yβ c ny nx).offDiagRowSum r ≤
      ∑ p ∈ ((Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ)).filter P, ‖c p.1 p.2 m‖ := by
  rw [Matrix.offDiagRowSum_def]
  let S : Finset (Fin ny × Fin nx) :=
    (Finset.univ.erase r).filter fun cIdx ↦
      0 ≤ (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ∧
      (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ≤ (bx : ℤ) ∧
      0 ≤ (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ∧
      (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ≤ (by_ : ℤ)
  have hfilter :
      ∑ cIdx ∈ Finset.univ.erase r, ‖blockToeplitz3D bx by_ m xβ yβ c ny nx r cIdx‖ =
        ∑ cIdx ∈ S, ‖blockToeplitz3D bx by_ m xβ yβ c ny nx r cIdx‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun cIdx hcIdx hnotS ↦ ?_
    have hnot : ¬ (0 ≤ (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ∧
        (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ≤ (bx : ℤ) ∧
        0 ≤ (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ∧
        (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ≤ (by_ : ℤ)) := by
      intro hcond
      exact hnotS (Finset.mem_filter.mpr ⟨hcIdx, hcond⟩)
    rw [blockToeplitz3D_apply, topLayerCoeffOffset_def]
    simp [hnot]
  rw [hfilter]
  let φ : Fin ny × Fin nx → ℕ × ℕ := fun cIdx ↦
    (((xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ))).toNat,
      ((yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ))).toNat)
  have hmaps : ∀ cIdx ∈ S,
      φ cIdx ∈ ((Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ)).filter P := by
    intro cIdx hcIdx
    obtain ⟨herase, hx0, hxb, hy0, hyb⟩ := Finset.mem_filter.mp hcIdx
    have hne : cIdx ≠ r := (Finset.mem_erase.mp herase).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_product.mpr
      ⟨Finset.mem_Iic.mpr ?_, Finset.mem_Iic.mpr ?_⟩⟩, hP cIdx hne hx0 hxb hy0 hyb⟩
    · intro heq
      apply hne
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only [φ] at h1 h2
      have hcx : (cIdx.2 : ℕ) = (r.2 : ℕ) := by omega
      have hcy : (cIdx.1 : ℕ) = (r.1 : ℕ) := by omega
      exact Prod.ext (Fin.ext hcy) (Fin.ext hcx)
    · dsimp only [φ]
      omega
    · dsimp only [φ]
      omega
  have hinj : Set.InjOn φ S := by
    intro a ha b hb heq
    obtain ⟨_, hax0, _, hay0, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hbx0, _, hby0, _⟩ := Finset.mem_filter.mp hb
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [φ] at h1 h2
    have hx : (a.2 : ℕ) = (b.2 : ℕ) := by omega
    have hy : (a.1 : ℕ) = (b.1 : ℕ) := by omega
    exact Prod.ext (Fin.ext hy) (Fin.ext hx)
  calc
    ∑ cIdx ∈ S, ‖blockToeplitz3D bx by_ m xβ yβ c ny nx r cIdx‖
        = ∑ cIdx ∈ S, ‖c (φ cIdx).1 (φ cIdx).2 m‖ := by
          refine Finset.sum_congr rfl fun cIdx hcIdx ↦ ?_
          have hcond := (Finset.mem_filter.mp hcIdx).2
          rw [blockToeplitz3D_apply, topLayerCoeffOffset_def]
          simp [hcond, φ]
    _ = ∑ p ∈ S.image φ, ‖c p.1 p.2 m‖ :=
          (Finset.sum_image (f := fun p : ℕ × ℕ ↦ ‖c p.1 p.2 m‖) hinj).symm
    _ ≤ ∑ p ∈ ((Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ)).filter P,
          ‖c p.1 p.2 m‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _
          intro p hp
          obtain ⟨cIdx, hcIdx, rfl⟩ := Finset.mem_image.mp hp
          exact hmaps cIdx hcIdx

/-- Every off-diagonal row `ℓ₁` norm sum of `blockToeplitz3D` is bounded above by the top-layer
off-pivot coefficient norm sum `∑_{p ≠ (xβ, yβ)} ‖c_{p.1, p.2, m}‖`. -/
theorem blockToeplitz3D_offDiagRowSum_le [NormedAddCommGroup K] {bx by_ m xβ yβ : ℕ}
    (c : ℕ → ℕ → ℕ → K) (ny nx : ℕ) (r : Fin ny × Fin nx) :
    (blockToeplitz3D bx by_ m xβ yβ c ny nx).offDiagRowSum r ≤
      ∑ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), ‖c p.1 p.2 m‖ := by
  simpa using blockToeplitz3D_offDiagRowSum_le_filter c ny nx r (P := fun _ ↦ True)
    (fun _ _ _ _ _ _ ↦ trivial)

/-- Every off-diagonal column `ℓ₁` norm sum of `blockToeplitz3D` is bounded above by the top-layer
off-pivot coefficient norm sum `∑_{p ≠ (xβ, yβ)} ‖c_{p.1, p.2, m}‖`. -/
theorem blockToeplitz3D_offDiagColSum_le [NormedAddCommGroup K] {bx by_ m xβ yβ : ℕ}
    (c : ℕ → ℕ → ℕ → K) (ny nx : ℕ) (cIdx : Fin ny × Fin nx) :
    (blockToeplitz3D bx by_ m xβ yβ c ny nx).offDiagColSum cIdx ≤
      ∑ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), ‖c p.1 p.2 m‖ := by
  rw [Matrix.offDiagColSum_def]
  let S : Finset (Fin ny × Fin nx) :=
    (Finset.univ.erase cIdx).filter fun r ↦
      0 ≤ (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ∧
      (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ≤ (bx : ℤ) ∧
      0 ≤ (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ∧
      (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ≤ (by_ : ℤ)
  have hfilter :
      ∑ r ∈ Finset.univ.erase cIdx, ‖blockToeplitz3D bx by_ m xβ yβ c ny nx r cIdx‖ =
        ∑ r ∈ S, ‖blockToeplitz3D bx by_ m xβ yβ c ny nx r cIdx‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnotS ↦ ?_
    have hnot : ¬ (0 ≤ (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ∧
        (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ≤ (bx : ℤ) ∧
        0 ≤ (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ∧
        (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ≤ (by_ : ℤ)) := by
      intro hcond
      exact hnotS (Finset.mem_filter.mpr ⟨hr, hcond⟩)
    rw [blockToeplitz3D_apply, topLayerCoeffOffset_def]
    simp [hnot]
  rw [hfilter]
  let ψ : Fin ny × Fin nx → ℕ × ℕ := fun r ↦
    (((xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ))).toNat,
      ((yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ))).toNat)
  have hmaps : ∀ r ∈ S, ψ r ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ) := by
    intro r hr
    obtain ⟨herase, hx0, hxb, hy0, hyb⟩ := Finset.mem_filter.mp hr
    have hne : r ≠ cIdx := (Finset.mem_erase.mp herase).1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr ?_,
      Finset.mem_Iic.mpr ?_⟩⟩
    · intro heq
      apply hne
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only [ψ] at h1 h2
      have hrx : (r.2 : ℕ) = (cIdx.2 : ℕ) := by omega
      have hry : (r.1 : ℕ) = (cIdx.1 : ℕ) := by omega
      exact Prod.ext (Fin.ext hry) (Fin.ext hrx)
    · dsimp only [ψ]
      omega
    · dsimp only [ψ]
      omega
  have hinj : Set.InjOn ψ S := by
    intro a ha b hb heq
    obtain ⟨_, hax0, _, hay0, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hbx0, _, hby0, _⟩ := Finset.mem_filter.mp hb
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [ψ] at h1 h2
    have hx : (a.2 : ℕ) = (b.2 : ℕ) := by omega
    have hy : (a.1 : ℕ) = (b.1 : ℕ) := by omega
    exact Prod.ext (Fin.ext hy) (Fin.ext hx)
  calc
    ∑ r ∈ S, ‖blockToeplitz3D bx by_ m xβ yβ c ny nx r cIdx‖
        = ∑ r ∈ S, ‖c (ψ r).1 (ψ r).2 m‖ := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hcond := (Finset.mem_filter.mp hr).2
          rw [blockToeplitz3D_apply, topLayerCoeffOffset_def]
          simp [hcond, ψ]
    _ = ∑ p ∈ S.image ψ, ‖c p.1 p.2 m‖ :=
          (Finset.sum_image (f := fun p : ℕ × ℕ ↦ ‖c p.1 p.2 m‖) hinj).symm
    _ ≤ ∑ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), ‖c p.1 p.2 m‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _
          intro p hp
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
          exact hmaps r hr

/-- Under Apanovich's top-layer diagonal dominance condition (Section 2, Equation (10)), the
block-Toeplitz matrix `blockToeplitz3D` is strictly row diagonally dominant. -/
theorem blockToeplitz3D_isStrictlyRowDiagDominant [NormedAddCommGroup K] {bx by_ m xβ yβ : ℕ}
    (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_) {c : ℕ → ℕ → ℕ → K}
    (hdom : IsTopLayerDiagDominant3D bx by_ m xβ yβ c) (ny nx : ℕ) :
    (blockToeplitz3D bx by_ m xβ yβ c ny nx).IsStrictlyRowDiagDominant := by
  intro r
  rw [blockToeplitz3D_diag hxβ hyβ]
  exact (blockToeplitz3D_offDiagRowSum_le c ny nx r).trans_lt hdom

/-- Under Apanovich's top-layer diagonal dominance condition (Section 2, Equation (10)), the
block-Toeplitz matrix `blockToeplitz3D` is strictly column diagonally dominant. -/
theorem blockToeplitz3D_isStrictlyColDiagDominant [NormedAddCommGroup K] {bx by_ m xβ yβ : ℕ}
    (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_) {c : ℕ → ℕ → ℕ → K}
    (hdom : IsTopLayerDiagDominant3D bx by_ m xβ yβ c) (ny nx : ℕ) :
    (blockToeplitz3D bx by_ m xβ yβ c ny nx).IsStrictlyColDiagDominant := by
  intro cIdx
  rw [blockToeplitz3D_diag hxβ hyβ]
  exact (blockToeplitz3D_offDiagColSum_le c ny nx cIdx).trans_lt hdom

/-- Nonsingularity (`det ≠ 0`) of `blockToeplitz3D` over any `NormedField K` under
Equation (10) (via Levy–Desplanques / Gershgorin). -/
theorem blockToeplitz3D_det_ne_zero [NormedField K] {bx by_ m xβ yβ : ℕ}
    (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_) {c : ℕ → ℕ → ℕ → K}
    (hdom : IsTopLayerDiagDominant3D bx by_ m xβ yβ c) (ny nx : ℕ) :
    (blockToeplitz3D bx by_ m xβ yβ c ny nx).det ≠ 0 :=
  (blockToeplitz3D_isStrictlyRowDiagDominant hxβ hyβ hdom ny nx).det_ne_zero

/-- Invertibility (`IsUnit`) of `blockToeplitz3D` over any `NormedField K` under
Equation (10). -/
theorem blockToeplitz3D_isUnit [NormedField K] {bx by_ m xβ yβ : ℕ}
    (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_) {c : ℕ → ℕ → ℕ → K}
    (hdom : IsTopLayerDiagDominant3D bx by_ m xβ yβ c) (ny nx : ℕ) :
    IsUnit (blockToeplitz3D bx by_ m xβ yβ c ny nx) :=
  (blockToeplitz3D_isStrictlyRowDiagDominant hxβ hyβ hdom ny nx).isUnit

/-- Under weak top-layer diagonal dominance together with the standing pivot hypothesis
`c_{xβ, yβ, m} ≠ 0` (Section 2, line 216), `blockToeplitz3D` remains invertible over any
`NormedField K` on finite parallelepipeds by Taussky's irreducible diagonal-dominance theorem. -/
theorem blockToeplitz3D_isUnit_of_weakDiagDom [NormedField K] {bx by_ m xβ yβ : ℕ}
    (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_) {c : ℕ → ℕ → ℕ → K}
    (hc : c xβ yβ m ≠ 0)
    (hweak : (∑ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), ‖c p.1 p.2 m‖) ≤
      ‖c xβ yβ m‖)
    (ny nx : ℕ) :
    IsUnit (blockToeplitz3D bx by_ m xβ yβ c ny nx) := by
  let T := blockToeplitz3D bx by_ m xβ yβ c ny nx
  have hdom : T.IsRowDiagDominant := by
    intro r
    dsimp only [T]
    rw [blockToeplitz3D_diag hxβ hyβ]
    exact (blockToeplitz3D_offDiagRowSum_le c ny nx r).trans hweak
  refine Matrix.isUnit_of_isRowDiagDominant_of_reachable hdom ?_
  by_cases hzero :
      ∀ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), c p.1 p.2 m = 0
  · intro r
    refine ⟨r, Relation.ReflTransGen.refl, ?_⟩
    have hsum0 : T.offDiagRowSum r ≤ 0 := by
      refine (blockToeplitz3D_offDiagRowSum_le c ny nx r).trans_eq ?_
      exact Finset.sum_eq_zero fun p hp ↦ by rw [hzero p hp, norm_zero]
    rw [blockToeplitz3D_diag hxβ hyβ]
    exact hsum0.trans_lt (norm_pos_iff.mpr hc)
  · push Not at hzero
    obtain ⟨⟨px, py⟩, hp_mem, hpc⟩ := hzero
    have hp_ne : (px, py) ≠ (xβ, yβ) := (Finset.mem_erase.mp hp_mem).1
    have hp_box := Finset.mem_product.mp (Finset.mem_erase.mp hp_mem).2
    have hpx : px ≤ bx := Finset.mem_Iic.mp hp_box.1
    have hpy : py ≤ by_ := Finset.mem_Iic.mp hp_box.2
    let dx : ℤ := (px : ℤ) - (xβ : ℤ)
    let dy : ℤ := (py : ℤ) - (yβ : ℤ)
    have hxy_ne : dx ≠ 0 ∨ dy ≠ 0 := by
      by_cases hdx : dx = 0
      · right
        intro hdy
        exact hp_ne (Prod.ext (by omega) (by omega))
      · exact Or.inl hdx
    let meas : Fin ny × Fin nx → ℕ := fun r ↦
      if 0 < dx then nx - 1 - r.2.1
      else if dx < 0 then r.2.1
      else if 0 < dy then ny - 1 - r.1.1
      else r.1.1
    have hrec : ∀ d (r : Fin ny × Fin nx), meas r = d →
        ∃ k : Fin ny × Fin nx,
          Relation.ReflTransGen T.OffDiagAdj r k ∧ T.offDiagRowSum k < ‖T k k‖ := by
      intro d
      refine Nat.strongRecOn (motive := fun d ↦ ∀ r : Fin ny × Fin nx, meas r = d →
        ∃ k : Fin ny × Fin nx,
          Relation.ReflTransGen T.OffDiagAdj r k ∧ T.offDiagRowSum k < ‖T k k‖) d ?_
      intro d ih r hr_meas
      let rx' : ℤ := (r.2 : ℤ) + dx
      let ry' : ℤ := (r.1 : ℤ) + dy
      by_cases hin : 0 ≤ rx' ∧ rx' < (nx : ℤ) ∧ 0 ≤ ry' ∧ ry' < (ny : ℤ)
      · let r' : Fin ny × Fin nx := (⟨ry'.toNat, by omega⟩, ⟨rx'.toNat, by omega⟩)
        have hne_rr' : r ≠ r' := by
          intro heq
          have h1 := congrArg (fun p : Fin ny × Fin nx ↦ (p.1 : ℕ)) heq
          have h2 := congrArg (fun p : Fin ny × Fin nx ↦ (p.2 : ℕ)) heq
          dsimp only [r'] at h1 h2
          omega
        have hadj : T.OffDiagAdj r r' := by
          rw [Matrix.offDiagAdj_iff]
          refine ⟨hne_rr', ?_⟩
          have hsub_x : (r'.2 : ℤ) - (r.2 : ℤ) = dx := by dsimp [r']; omega
          have hsub_y : (r'.1 : ℤ) - (r.1 : ℤ) = dy := by dsimp [r']; omega
          change blockToeplitz3D bx by_ m xβ yβ c ny nx r r' ≠ 0
          rw [blockToeplitz3D_apply, hsub_x, hsub_y, topLayerCoeffOffset_sub_nat hpx hpy]
          exact hpc
        have hlt_meas : meas r' < d := by
          rw [← hr_meas]
          dsimp only [meas, r']
          have hr1 := r.1.isLt
          have hr2 := r.2.isLt
          split_ifs <;> omega
        obtain ⟨k, hwalk, hstrict⟩ := ih (meas r') hlt_meas r' rfl
        exact ⟨k, Relation.ReflTransGen.head hadj hwalk, hstrict⟩
      · refine ⟨r, Relation.ReflTransGen.refl, ?_⟩
        have hsub :
            T.offDiagRowSum r ≤
              ∑ p ∈ ((Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ)).filter
                (fun p ↦ p ≠ (px, py)), ‖c p.1 p.2 m‖ := by
          refine blockToeplitz3D_offDiagRowSum_le_filter c ny nx r
            (P := fun p ↦ p ≠ (px, py)) fun cIdx _ hx0 hxb hy0 hyb heq ↦ ?_
          apply hin
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          have hcx := cIdx.2.isLt
          have hcy := cIdx.1.isLt
          dsimp only [rx', ry', dx, dy]
          omega
        have hfilter_eq :
            ((Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ)).filter (fun p ↦ p ≠ (px, py)) =
              ((Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ)).erase (px, py) := by
          ext p
          simp [and_comm]
        rw [hfilter_eq] at hsub
        have hadd := Finset.add_sum_erase ((Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ))
          (fun p : ℕ × ℕ ↦ ‖c p.1 p.2 m‖) hp_mem
        have hpos_pxy : 0 < ‖c px py m‖ := norm_pos_iff.mpr hpc
        have hlt_sum :
            T.offDiagRowSum r <
              ∑ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), ‖c p.1 p.2 m‖ := by
          linarith
        have hdiag : T r r = c xβ yβ m := blockToeplitz3D_diag hxβ hyβ c ny nx r
        rw [hdiag]
        exact hlt_sum.trans_le hweak
    exact fun r ↦ hrec (meas r) r rfl

/-- The total number of unknowns on a single layer `z ≥ m`, matching the `sizeTblock` formula in
Section 5 (lines 616–619):
`(By + 1) * (Bx + 1) - (By + 1) * bx - ((Bx + 1) - bx) * by_ = (By + 1 - by_) * (Bx + 1 - bx)`. -/
theorem blockToeplitz3D_size_formula {Bx By bx by_ : ℕ} (hbx : bx ≤ Bx) (hby : by_ ≤ By) :
    (By + 1) * (Bx + 1) - (By + 1) * bx - (Bx + 1 - bx) * by_ =
      (By + 1 - by_) * (Bx + 1 - bx) := by
  zify [hbx, hby, show bx ≤ Bx + 1 by omega, show by_ ≤ By + 1 by omega,
    show (By + 1) * bx ≤ (By + 1) * (Bx + 1) by nlinarith,
    show (Bx + 1 - bx) * by_ ≤ (By + 1) * (Bx + 1) - (By + 1) * bx by
      have h1 : (By + 1) * (Bx + 1) - (By + 1) * bx = (By + 1) * (Bx + 1 - bx) := by
        rw [Nat.mul_sub]
      rw [h1]
      nlinarith]
  ring

end BlockToeplitz

/-! ### Exact layer reduction and the repaired layer-by-layer solver -/

section LayerSolver

variable {K : Type*}

/-- Predicate testing whether a 2D point `(x, y)` lies in the interior unknown rectangle
`[xβ, xβ + (Bx - bx)] × [yβ, yβ + (By - by_)]`. -/
def isInteriorXY (Bx By bx by_ xβ yβ x y : ℕ) : Prop :=
  xβ ≤ x ∧ x + bx ≤ Bx + xβ ∧ yβ ≤ y ∧ y + by_ ≤ By + yβ

/-- Definitional characterization of `isInteriorXY`. -/
theorem isInteriorXY_iff {Bx By bx by_ xβ yβ x y : ℕ} :
    isInteriorXY Bx By bx by_ xβ yβ x y ↔
      xβ ≤ x ∧ x + bx ≤ Bx + xβ ∧ yβ ≤ y ∧ y + by_ ≤ By + yβ := Iff.rfl

/-- Decidability instance for `isInteriorXY`. -/
instance (Bx By bx by_ xβ yβ x y : ℕ) :
    Decidable (isInteriorXY Bx By bx by_ xβ yβ x y) := by
  unfold isInteriorXY
  infer_instance

/-- Relationship between `interior3D` and `isInteriorXY`. -/
theorem mem_interior3D_iff_isInteriorXY {Bx By bx by_ m xβ yβ x y z : ℕ} :
    (x, y, z) ∈ interior3D Bx By bx by_ m xβ yβ ↔
      isInteriorXY Bx By bx by_ xβ yβ x y ∧ m ≤ z := by
  simp [mem_interior3D_iff, isInteriorXY, and_assoc]

/-- The layer-`z` masking function: agrees with `φ` on the horizontal boundary (outside
`isInteriorXY`) and equals `0` on interior unknown points. This matches the paper's convention
`φ(x, y, z) = 0` for `(x, y, z) ∉ L` in Section 3 (line 337). -/
def boundaryMask3D [Zero K] (Bx By bx by_ xβ yβ : ℕ) (φ : ℕ → ℕ → ℕ → K)
    (x y z : ℕ) : K :=
  if isInteriorXY Bx By bx by_ xβ yβ x y then 0 else φ x y z

/-- Definitional expansion of `boundaryMask3D`. -/
theorem boundaryMask3D_def [Zero K] (Bx By bx by_ xβ yβ : ℕ) (φ : ℕ → ℕ → ℕ → K)
    (x y z : ℕ) :
    boundaryMask3D Bx By bx by_ xβ yβ φ x y z =
      if isInteriorXY Bx By bx by_ xβ yβ x y then 0 else φ x y z := rfl

@[simp, grind =]
theorem boundaryMask3D_of_interior [Zero K] {Bx By bx by_ xβ yβ x y : ℕ}
    (φ : ℕ → ℕ → ℕ → K) (z : ℕ) (h : isInteriorXY Bx By bx by_ xβ yβ x y) :
    boundaryMask3D Bx By bx by_ xβ yβ φ x y z = 0 := by
  simp [boundaryMask3D_def, h]

@[simp, grind =]
theorem boundaryMask3D_of_not_interior [Zero K] {Bx By bx by_ xβ yβ x y : ℕ}
    (φ : ℕ → ℕ → ℕ → K) (z : ℕ) (h : ¬ isInteriorXY Bx By bx by_ xβ yβ x y) :
    boundaryMask3D Bx By bx by_ xβ yβ φ x y z = φ x y z := by
  simp [boundaryMask3D_def, h]

/-- The known-data right-hand side vector `b` for solving layer `z + m` from lower layers
`z, …, z + m - 1`, horizontal boundary values `φ(·, ·, z + m)`, and forcing `g(·, ·, z)`.
Row `(ry, rx) : Fin (By + 1 - by_) × Fin (Bx + 1 - bx)` corresponds to stencil base `(rx, ry)`. -/
def layerRhs3D [Ring K] (Bx By bx by_ m xβ yβ : ℕ) (c g φ f : ℕ → ℕ → ℕ → K) (z : ℕ) :
    Fin (By + 1 - by_) × Fin (Bx + 1 - bx) → K :=
  fun r ↦
    g r.2.1 r.1.1 z -
      (∑ j ∈ Finset.range m, sliceOp3D bx by_ c j f r.2.1 r.1.1 (z + j)) -
      sliceOp3D bx by_ c m (boundaryMask3D Bx By bx by_ xβ yβ φ) r.2.1 r.1.1 (z + m)

/-- Definitional expansion of `layerRhs3D`. -/
theorem layerRhs3D_apply [Ring K] (Bx By bx by_ m xβ yβ : ℕ) (c g φ f : ℕ → ℕ → ℕ → K)
    (z : ℕ) (r : Fin (By + 1 - by_) × Fin (Bx + 1 - bx)) :
    layerRhs3D Bx By bx by_ m xβ yβ c g φ f z r =
      g r.2.1 r.1.1 z -
        (∑ j ∈ Finset.range m, sliceOp3D bx by_ c j f r.2.1 r.1.1 (z + j)) -
        sliceOp3D bx by_ c m (boundaryMask3D Bx By bx by_ xβ yβ φ) r.2.1 r.1.1 (z + m) := rfl

/-- Core identity equating the top-layer interior contribution of `sliceOp3D` at stencil base
`(rx, ry)` with the matrix-vector product `(blockToeplitz3D *ᵥ u) (ry, rx)`. -/
theorem blockToeplitz3D_mulVec_eq_interior_slice [CommRing K] {Bx By bx by_ m xβ yβ : ℕ}
    (hbx : bx ≤ Bx) (hby : by_ ≤ By)
    (c f : ℕ → ℕ → ℕ → K) (z : ℕ) (r : Fin (By + 1 - by_) × Fin (Bx + 1 - bx)) :
    (blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx) *ᵥ
      fun cIdx ↦ f (xβ + cIdx.2.1) (yβ + cIdx.1.1) z) r =
    ∑ iy ∈ Finset.Iic by_, ∑ ix ∈ Finset.Iic bx,
      if isInteriorXY Bx By bx by_ xβ yβ (r.2.1 + ix) (r.1.1 + iy) then
        c ix iy m * f (r.2.1 + ix) (r.1.1 + iy) z
      else 0 := by
  rw [Matrix.mulVec, dotProduct]
  let nx := Bx + 1 - bx
  let ny := By + 1 - by_
  let S : Finset (Fin ny × Fin nx) :=
    Finset.univ.filter fun cIdx ↦
      0 ≤ (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ∧
      (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ≤ (bx : ℤ) ∧
      0 ≤ (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ∧
      (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ≤ (by_ : ℤ)
  have hlhs :
      ∑ cIdx : Fin ny × Fin nx,
        blockToeplitz3D bx by_ m xβ yβ c ny nx r cIdx *
          f (xβ + cIdx.2.1) (yβ + cIdx.1.1) z =
      ∑ cIdx ∈ S,
        blockToeplitz3D bx by_ m xβ yβ c ny nx r cIdx *
          f (xβ + cIdx.2.1) (yβ + cIdx.1.1) z := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun cIdx _ hnotS ↦ ?_
    have hnot : ¬ (0 ≤ (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ∧
        (xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ)) ≤ (bx : ℤ) ∧
        0 ≤ (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ∧
        (yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ)) ≤ (by_ : ℤ)) := by
      intro hcond
      exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)
    rw [blockToeplitz3D_apply, topLayerCoeffOffset_def]
    simp [hnot]
  let T : Finset (ℕ × ℕ) :=
    (Finset.Iic by_ ×ˢ Finset.Iic bx).filter fun p ↦
      isInteriorXY Bx By bx by_ xβ yβ (r.2.1 + p.2) (r.1.1 + p.1)
  have hrhs :
      (∑ iy ∈ Finset.Iic by_, ∑ ix ∈ Finset.Iic bx,
        if isInteriorXY Bx By bx by_ xβ yβ (r.2.1 + ix) (r.1.1 + iy) then
          c ix iy m * f (r.2.1 + ix) (r.1.1 + iy) z
        else 0) =
      ∑ p ∈ T, c p.2 p.1 m * f (r.2.1 + p.2) (r.1.1 + p.1) z := by
    rw [← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hlhs, hrhs]
  refine Finset.sum_bij
    (fun cIdx _ ↦
      (((yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ))).toNat,
        ((xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ))).toNat)) ?_ ?_ ?_ ?_
  · intro cIdx hcIdx
    obtain ⟨_, hx0, hxb, hy0, hyb⟩ := Finset.mem_filter.mp hcIdx
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr ?_,
      Finset.mem_Iic.mpr ?_⟩, ?_⟩
    · omega
    · omega
    · have hcx := cIdx.2.isLt
      have hcy := cIdx.1.isLt
      dsimp only [isInteriorXY]
      omega
  · intro a ha b hb heq
    obtain ⟨_, hax0, _, hay0, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hbx0, _, hby0, _⟩ := Finset.mem_filter.mp hb
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hx : (a.2 : ℕ) = (b.2 : ℕ) := by omega
    have hy : (a.1 : ℕ) = (b.1 : ℕ) := by omega
    exact Prod.ext (Fin.ext hy) (Fin.ext hx)
  · intro p hp
    obtain ⟨hprod, hint⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpy, hpx⟩ := Finset.mem_product.mp hprod
    rw [Finset.mem_Iic] at hpy hpx
    dsimp only [isInteriorXY] at hint
    have hcx_lt : r.2.1 + p.2 - xβ < nx := by omega
    have hcy_lt : r.1.1 + p.1 - yβ < ny := by omega
    refine ⟨(⟨r.1.1 + p.1 - yβ, hcy_lt⟩, ⟨r.2.1 + p.2 - xβ, hcx_lt⟩), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · ext <;> dsimp only <;> omega
  · intro cIdx hcIdx
    obtain ⟨_, hx0, hxb, hy0, hyb⟩ := Finset.mem_filter.mp hcIdx
    rw [blockToeplitz3D_apply, topLayerCoeffOffset_def]
    have hx_eq : r.2.1 + ((xβ : ℤ) + ((cIdx.2 : ℤ) - (r.2 : ℤ))).toNat = xβ + cIdx.2.1 := by omega
    have hy_eq : r.1.1 + ((yβ : ℤ) + ((cIdx.1 : ℤ) - (r.1 : ℤ))).toNat = yβ + cIdx.1.1 := by omega
    simp [hx0, hxb, hy0, hyb, hx_eq, hy_eq]

/-- Splitting `sliceOp3D` at the top layer `j = m` into the block-Toeplitz product on interior
unknowns plus the known boundary contribution `boundaryMask3D`. -/
theorem sliceOp3D_top_eq_blockToeplitz_add_boundary [CommRing K] {Bx By bx by_ m xβ yβ : ℕ}
    (hbx : bx ≤ Bx) (hby : by_ ≤ By)
    (c φ f : ℕ → ℕ → ℕ → K) (z : ℕ)
    (hbdr : ∀ x y, x ≤ Bx → y ≤ By → ¬ isInteriorXY Bx By bx by_ xβ yβ x y →
      f x y z = φ x y z)
    (r : Fin (By + 1 - by_) × Fin (Bx + 1 - bx)) :
    sliceOp3D bx by_ c m f r.2.1 r.1.1 z =
      (blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx) *ᵥ
        fun cIdx ↦ f (xβ + cIdx.2.1) (yβ + cIdx.1.1) z) r +
      sliceOp3D bx by_ c m (boundaryMask3D Bx By bx by_ xβ yβ φ) r.2.1 r.1.1 z := by
  rw [blockToeplitz3D_mulVec_eq_interior_slice hbx hby, sliceOp3D_def, sliceOp3D_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun iy hiy ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ix hix ↦ ?_
  rw [Finset.mem_Iic] at hiy hix
  have hr2 := r.2.isLt
  have hr1 := r.1.isLt
  by_cases hint : isInteriorXY Bx By bx by_ xβ yβ (r.2.1 + ix) (r.1.1 + iy)
  · simp [boundaryMask3D, hint]
  · simp only [boundaryMask3D, hint, ite_false, zero_add]
    rw [hbdr (r.2.1 + ix) (r.1.1 + iy) (by omega) (by omega) hint]

/-- Equivalence between the 3D difference equation `eval3D bx by_ m c f rx ry z = g rx ry z`
across all `(rx, ry) ∈ eqDomain3D` at fixed layer `z` and the block-Toeplitz linear system
`T *ᵥ u_{z + m} = layerRhs3D ... z`. -/
theorem blockToeplitz3D_mulVec_eq_layerRhs3D_iff [CommRing K] {Bx By bx by_ m xβ yβ : ℕ}
    (hbx : bx ≤ Bx) (hby : by_ ≤ By)
    (c g φ f : ℕ → ℕ → ℕ → K) (z : ℕ)
    (hbdr : ∀ x y, x ≤ Bx → y ≤ By → ¬ isInteriorXY Bx By bx by_ xβ yβ x y →
      f x y (z + m) = φ x y (z + m)) :
    (∀ x y, (x, y, z) ∈ eqDomain3D Bx By bx by_ → eval3D bx by_ m c f x y z = g x y z) ↔
      blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx) *ᵥ
        (fun cIdx ↦ f (xβ + cIdx.2.1) (yβ + cIdx.1.1) (z + m)) =
      layerRhs3D Bx By bx by_ m xβ yβ c g φ f z := by
  constructor
  · intro heq
    funext r
    have hdom : (r.2.1, r.1.1, z) ∈ eqDomain3D Bx By bx by_ := by
      simp only [mem_eqDomain3D_iff]
      have hr1 := r.1.isLt
      have hr2 := r.2.isLt
      omega
    have hspec := heq r.2.1 r.1.1 hdom
    rw [eval3D_eq_lower_add_top, sliceOp3D_top_eq_blockToeplitz_add_boundary hbx hby
      c φ f (z + m) hbdr r] at hspec
    rw [layerRhs3D_apply]
    linear_combination hspec
  · intro hmat x y hdom
    simp only [mem_eqDomain3D_iff] at hdom
    let r : Fin (By + 1 - by_) × Fin (Bx + 1 - bx) := (⟨y, by omega⟩, ⟨x, by omega⟩)
    have hrow := congrFun hmat r
    rw [eval3D_eq_lower_add_top, sliceOp3D_top_eq_blockToeplitz_add_boundary hbx hby
      c φ f (z + m) hbdr r]
    rw [layerRhs3D_apply] at hrow
    linear_combination hrow

/-- Recursive layer function computing the `z`-th horizontal slice `(x, y) ↦ f(x, y, z)` of
the repaired layer-by-layer solver by well-founded recursion on `z`. -/
noncomputable def solveLayer3D [NormedField K] (Bx By bx by_ m xβ yβ : ℕ)
    (c g φ : ℕ → ℕ → ℕ → K) (z : ℕ) : ℕ → ℕ → K :=
  if z < m then
    fun x' y' ↦ φ x' y' z
  else
    let z₀ : ℕ := z - m
    let prev : ℕ → ℕ → ℕ → K := fun x' y' l ↦
      if l < z then solveLayer3D Bx By bx by_ m xβ yβ c g φ l x' y' else 0
    let T := blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx)
    let b := layerRhs3D Bx By bx by_ m xβ yβ c g φ prev z₀
    let u := T⁻¹ *ᵥ b
    fun x' y' ↦
      if isInteriorXY Bx By bx by_ xβ yβ x' y' then
        if hlt : y' - yβ < By + 1 - by_ ∧ x' - xβ < Bx + 1 - bx then
          u (⟨y' - yβ, hlt.1⟩, ⟨x' - xβ, hlt.2⟩)
        else 0
      else
        φ x' y' z
termination_by z

/-- Recursive layer-by-layer solver for the 3D Cauchy problem (Section 2, Equations (8)–(9)),
repairing the loop ordering and block dimensions of Section 5:
- For `z < m`: `solveCauchy3D ... x y z = φ x y z`.
- For `z ≥ m`: writes `z = z₀ + m`, solves `T *ᵥ u = b(z₀)` via `T⁻¹ *ᵥ b(z₀)` using previously
  computed layers `z₀, …, z₀ + m - 1` and boundary data `φ(·, ·, z)`, sets `f(xβ + cx, yβ + cy, z)`
  to `u(cy, cx)` on `isInteriorXY`, and retains `φ(x, y, z)` outside `isInteriorXY`. -/
noncomputable def solveCauchy3D [NormedField K] (Bx By bx by_ m xβ yβ : ℕ)
    (c g φ : ℕ → ℕ → ℕ → K) (x y z : ℕ) : K :=
  solveLayer3D Bx By bx by_ m xβ yβ c g φ z x y

/-- On initial layers `z < m`, `solveCauchy3D` equals `φ`. -/
theorem solveCauchy3D_of_lt [NormedField K] {Bx By bx by_ m xβ yβ : ℕ}
    (c g φ : ℕ → ℕ → ℕ → K) {x y z : ℕ} (hz : z < m) :
    solveCauchy3D Bx By bx by_ m xβ yβ c g φ x y z = φ x y z := by
  rw [solveCauchy3D, solveLayer3D]
  simp [hz]

/-- On horizontal boundary points (`¬ isInteriorXY`), `solveCauchy3D` equals `φ` for every `z`. -/
theorem solveCauchy3D_of_not_interiorXY [NormedField K] {Bx By bx by_ m xβ yβ : ℕ}
    (c g φ : ℕ → ℕ → ℕ → K) {x y z : ℕ}
    (hnot : ¬ isInteriorXY Bx By bx by_ xβ yβ x y) :
    solveCauchy3D Bx By bx by_ m xβ yβ c g φ x y z = φ x y z := by
  rw [solveCauchy3D, solveLayer3D]
  by_cases hz : z < m
  · simp [hz]
  · simp [hz, hnot]

/-- At layer `z + m`, the interior vector of `solveCauchy3D` equals
`(blockToeplitz3D)⁻¹ *ᵥ layerRhs3D ... z`. -/
theorem solveCauchy3D_interior_eq_inv_mulVec [NormedField K] {Bx By bx by_ m xβ yβ : ℕ}
    (hbx : bx ≤ Bx) (hby : by_ ≤ By)
    (c g φ : ℕ → ℕ → ℕ → K) (z : ℕ)
    (cIdx : Fin (By + 1 - by_) × Fin (Bx + 1 - bx)) :
    solveCauchy3D Bx By bx by_ m xβ yβ c g φ (xβ + cIdx.2.1) (yβ + cIdx.1.1) (z + m) =
      ((blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx))⁻¹ *ᵥ
        layerRhs3D Bx By bx by_ m xβ yβ c g φ
          (solveCauchy3D Bx By bx by_ m xβ yβ c g φ) z) cIdx := by
  rw [solveCauchy3D, solveLayer3D]
  have hnotlt : ¬ z + m < m := by omega
  have hint : isInteriorXY Bx By bx by_ xβ yβ (xβ + cIdx.2.1) (yβ + cIdx.1.1) := by
    have h1 := cIdx.1.isLt
    have h2 := cIdx.2.isLt
    dsimp only [isInteriorXY]
    omega
  have hlt : (yβ + cIdx.1.1) - yβ < By + 1 - by_ ∧ (xβ + cIdx.2.1) - xβ < Bx + 1 - bx := by
    simp
  simp only [hnotlt, ite_false, hint, ite_true]
  rw [show (if h : yβ + cIdx.1.1 - yβ < By + 1 - by_ ∧ xβ + cIdx.2.1 - xβ < Bx + 1 - bx then
        ((blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx))⁻¹ *ᵥ
          layerRhs3D Bx By bx by_ m xβ yβ c g φ
            (fun x' y' l ↦ if l < z + m then solveLayer3D Bx By bx by_ m xβ yβ c g φ l x' y' else 0)
            (z + m - m))
          (⟨yβ + cIdx.1.1 - yβ, h.1⟩, ⟨xβ + cIdx.2.1 - xβ, h.2⟩)
      else 0) =
      ((blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx))⁻¹ *ᵥ
        layerRhs3D Bx By bx by_ m xβ yβ c g φ
          (fun x' y' l ↦ if l < z + m then solveLayer3D Bx By bx by_ m xβ yβ c g φ l x' y' else 0)
          (z + m - m))
        (⟨yβ + cIdx.1.1 - yβ, hlt.1⟩, ⟨xβ + cIdx.2.1 - xβ, hlt.2⟩) by
    split_ifs
    rfl]
  have hfin : (⟨yβ + cIdx.1.1 - yβ, hlt.1⟩, ⟨xβ + cIdx.2.1 - xβ, hlt.2⟩) = cIdx := by
    ext <;> simp
  rw [hfin]
  congr 1
  funext r
  simp only [layerRhs3D_apply, Nat.add_sub_cancel]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp only [sliceOp3D_def]
  refine Finset.sum_congr rfl fun iy _ ↦ Finset.sum_congr rfl fun ix _ ↦ ?_
  have hjl : z + j < z + m := by omega
  simp only [hjl, ite_true]
  rfl

/-- Private existence proof assuming only invertibility (`IsUnit`) of `blockToeplitz3D`. -/
private theorem solveCauchy3D_isCauchySolution3D_of_isUnit [NormedField K]
    {Bx By bx by_ m xβ yβ : ℕ} (hbx : bx ≤ Bx) (hby : by_ ≤ By) {c : ℕ → ℕ → ℕ → K}
    (hunit : IsUnit (blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx)))
    (g φ : ℕ → ℕ → ℕ → K) :
    IsCauchySolution3D Bx By bx by_ m xβ yβ c g φ
      (solveCauchy3D Bx By bx by_ m xβ yβ c g φ) := by
  refine ⟨?_, ?_⟩
  · intro x y z hdomxy
    have hbdr : ∀ x' y', x' ≤ Bx → y' ≤ By → ¬ isInteriorXY Bx By bx by_ xβ yβ x' y' →
        solveCauchy3D Bx By bx by_ m xβ yβ c g φ x' y' (z + m) = φ x' y' (z + m) :=
      fun x' y' _ _ hnot ↦ solveCauchy3D_of_not_interiorXY c g φ hnot
    have hiff := blockToeplitz3D_mulVec_eq_layerRhs3D_iff hbx hby c g φ
      (solveCauchy3D Bx By bx by_ m xβ yβ c g φ) z hbdr
    refine (hiff.mpr ?_) x y hdomxy
    have hvec :
        (fun cIdx : Fin (By + 1 - by_) × Fin (Bx + 1 - bx) ↦
          solveCauchy3D Bx By bx by_ m xβ yβ c g φ (xβ + cIdx.2.1) (yβ + cIdx.1.1) (z + m)) =
        (blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx))⁻¹ *ᵥ
          layerRhs3D Bx By bx by_ m xβ yβ c g φ
            (solveCauchy3D Bx By bx by_ m xβ yβ c g φ) z := by
      funext cIdx
      exact solveCauchy3D_interior_eq_inv_mulVec hbx hby c g φ z cIdx
    have hdet : IsUnit (blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [hvec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · intro x y z hL
    simp only [mem_initialDataSet3D_iff, mem_interior3D_iff_isInteriorXY] at hL
    by_cases hz : z < m
    · exact solveCauchy3D_of_lt c g φ hz
    · have hnot : ¬ isInteriorXY Bx By bx by_ xβ yβ x y := fun hint ↦
        hL.2 ⟨hint, by omega⟩
      exact solveCauchy3D_of_not_interiorXY c g φ hnot

/-- Private uniqueness proof assuming only invertibility (`IsUnit`) of `blockToeplitz3D`. -/
private theorem eq_solveCauchy3D_of_isCauchySolution3D_of_isUnit [NormedField K]
    {Bx By bx by_ m xβ yβ : ℕ} (hbx : bx ≤ Bx) (hby : by_ ≤ By) {c : ℕ → ℕ → ℕ → K}
    (hunit : IsUnit (blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx)))
    {g φ f : ℕ → ℕ → ℕ → K}
    (hf : IsCauchySolution3D Bx By bx by_ m xβ yβ c g φ f)
    {x y z : ℕ} (hPar : (x, y, z) ∈ parallelepiped3D Bx By) :
    f x y z = solveCauchy3D Bx By bx by_ m xβ yβ c g φ x y z := by
  let f₀ := solveCauchy3D Bx By bx by_ m xβ yβ c g φ
  have hf₀ : IsCauchySolution3D Bx By bx by_ m xβ yβ c g φ f₀ :=
    solveCauchy3D_isCauchySolution3D_of_isUnit hbx hby hunit g φ
  suffices h : ∀ k x' y', (x', y', k) ∈ parallelepiped3D Bx By → f x' y' k = f₀ x' y' k from
    h z x y hPar
  intro k
  refine Nat.strongRecOn (motive := fun k ↦ ∀ x' y', (x', y', k) ∈ parallelepiped3D Bx By →
    f x' y' k = f₀ x' y' k) k ?_
  intro n ih x' y' hPar'
  by_cases hn : n < m
  · have hL : (x', y', n) ∈ initialDataSet3D Bx By bx by_ m xβ yβ := by
      simp only [mem_initialDataSet3D_iff, mem_interior3D_iff_isInteriorXY]
      exact ⟨hPar', fun h ↦ by omega⟩
    rw [hf.2 x' y' n hL, hf₀.2 x' y' n hL]
  · by_cases hint : isInteriorXY Bx By bx by_ xβ yβ x' y'
    · let z₀ := n - m
      have hn_eq : z₀ + m = n := by omega
      have hbdr_f : ∀ a b, a ≤ Bx → b ≤ By → ¬ isInteriorXY Bx By bx by_ xβ yβ a b →
          f a b (z₀ + m) = φ a b (z₀ + m) := by
        intro a b ha hb hnot
        exact hf.2 a b (z₀ + m) ⟨⟨ha, hb⟩, fun h ↦ hnot (mem_interior3D_iff_isInteriorXY.mp h).1⟩
      have hbdr_f₀ : ∀ a b, a ≤ Bx → b ≤ By → ¬ isInteriorXY Bx By bx by_ xβ yβ a b →
          f₀ a b (z₀ + m) = φ a b (z₀ + m) := by
        intro a b ha hb hnot
        exact hf₀.2 a b (z₀ + m) ⟨⟨ha, hb⟩, fun h ↦ hnot (mem_interior3D_iff_isInteriorXY.mp h).1⟩
      have hmat_f := (blockToeplitz3D_mulVec_eq_layerRhs3D_iff hbx hby c g φ f z₀
        hbdr_f).mp (fun a b hdom' ↦ hf.1 a b z₀ hdom')
      have hmat_f₀ := (blockToeplitz3D_mulVec_eq_layerRhs3D_iff hbx hby c g φ f₀ z₀
        hbdr_f₀).mp (fun a b hdom' ↦ hf₀.1 a b z₀ hdom')
      have hrhs_eq :
          layerRhs3D Bx By bx by_ m xβ yβ c g φ f z₀ =
            layerRhs3D Bx By bx by_ m xβ yβ c g φ f₀ z₀ := by
        funext r
        simp only [layerRhs3D_apply]
        congr 2
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp only [sliceOp3D_def]
        refine Finset.sum_congr rfl fun iy hiy ↦ Finset.sum_congr rfl fun ix hix ↦ ?_
        rw [Finset.mem_Iic] at hiy hix
        have hr1 := r.1.isLt
        have hr2 := r.2.isLt
        have hlt : z₀ + j < n := by omega
        have hmem : (r.2.1 + ix, r.1.1 + iy, z₀ + j) ∈ parallelepiped3D Bx By := by
          simp only [mem_parallelepiped3D_iff]
          omega
        rw [ih (z₀ + j) hlt (r.2.1 + ix) (r.1.1 + iy) hmem]
      have hmul_eq :
          blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx) *ᵥ
            (fun cIdx ↦ f (xβ + cIdx.2.1) (yβ + cIdx.1.1) (z₀ + m)) =
          blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx) *ᵥ
            (fun cIdx ↦ f₀ (xβ + cIdx.2.1) (yβ + cIdx.1.1) (z₀ + m)) := by
        rw [hmat_f, hmat_f₀, hrhs_eq]
      have hinj :
          Function.Injective
            (blockToeplitz3D bx by_ m xβ yβ c (By + 1 - by_) (Bx + 1 - bx)).mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr hunit
      have hu_eq := hinj hmul_eq
      dsimp only [isInteriorXY] at hint
      let cIdx : Fin (By + 1 - by_) × Fin (Bx + 1 - bx) :=
        (⟨y' - yβ, by omega⟩, ⟨x' - xβ, by omega⟩)
      have hpt := congrFun hu_eq cIdx
      have hx_eq : xβ + cIdx.2.1 = x' := by dsimp [cIdx]; omega
      have hy_eq : yβ + cIdx.1.1 = y' := by dsimp [cIdx]; omega
      simpa only [hx_eq, hy_eq, hn_eq] using hpt
    · have hL : (x', y', n) ∈ initialDataSet3D Bx By bx by_ m xβ yβ := by
        simp only [mem_initialDataSet3D_iff, mem_interior3D_iff_isInteriorXY]
        exact ⟨hPar', fun h ↦ hint h.1⟩
      rw [hf.2 x' y' n hL, hf₀.2 x' y' n hL]

/-- `solveCauchy3D` solves the 3D Cauchy problem (Section 2, Equations (8)–(9)) whenever Apanovich's
strict diagonal dominance condition (Equation (10)) holds. -/
theorem solveCauchy3D_isCauchySolution3D [NormedField K] {Bx By bx by_ m xβ yβ : ℕ}
    (hbx : bx ≤ Bx) (hby : by_ ≤ By) (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_)
    {c : ℕ → ℕ → ℕ → K} (hdom : IsTopLayerDiagDominant3D bx by_ m xβ yβ c)
    (g φ : ℕ → ℕ → ℕ → K) :
    IsCauchySolution3D Bx By bx by_ m xβ yβ c g φ
      (solveCauchy3D Bx By bx by_ m xβ yβ c g φ) :=
  solveCauchy3D_isCauchySolution3D_of_isUnit hbx hby
    (blockToeplitz3D_isUnit hxβ hyβ hdom _ _) g φ

/-- Uniqueness of the 3D Cauchy problem solution on `parallelepiped3D Bx By` under Equation (10):
any solution `f` coincides with `solveCauchy3D` at every point of `Π`. -/
theorem eq_solveCauchy3D_of_isCauchySolution3D [NormedField K] {Bx By bx by_ m xβ yβ : ℕ}
    (hbx : bx ≤ Bx) (hby : by_ ≤ By) (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_)
    {c : ℕ → ℕ → ℕ → K} (hdom : IsTopLayerDiagDominant3D bx by_ m xβ yβ c)
    {g φ f : ℕ → ℕ → ℕ → K}
    (hf : IsCauchySolution3D Bx By bx by_ m xβ yβ c g φ f)
    {x y z : ℕ} (hPar : (x, y, z) ∈ parallelepiped3D Bx By) :
    f x y z = solveCauchy3D Bx By bx by_ m xβ yβ c g φ x y z :=
  eq_solveCauchy3D_of_isCauchySolution3D_of_isUnit hbx hby
    (blockToeplitz3D_isUnit hxβ hyβ hdom _ _) hf hPar

/-- **Apanovich's Unique Solvability Theorem (Section 2, Equation (10))**:
Over any `NormedField K`, if the top-layer coefficients satisfy strict diagonal dominance
`‖c_{xβ, yβ, m}‖ > ∑_{(α₁, α₂) ≠ (xβ, yβ)} ‖c_{α₁, α₂, m}‖`, then the 3D Cauchy problem
(Equations (8)–(9)) admits a solution on `Π = parallelepiped3D Bx By` that is unique on `Π`. -/
theorem existsUnique_cauchySolution3D [NormedField K] {Bx By bx by_ m xβ yβ : ℕ}
    (hbx : bx ≤ Bx) (hby : by_ ≤ By) (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_)
    {c : ℕ → ℕ → ℕ → K} (hdom : IsTopLayerDiagDominant3D bx by_ m xβ yβ c)
    (g φ : ℕ → ℕ → ℕ → K) :
    ∃ f : ℕ → ℕ → ℕ → K,
      IsCauchySolution3D Bx By bx by_ m xβ yβ c g φ f ∧
        ∀ f', IsCauchySolution3D Bx By bx by_ m xβ yβ c g φ f' →
          ∀ x y z, (x, y, z) ∈ parallelepiped3D Bx By → f' x y z = f x y z :=
  ⟨solveCauchy3D Bx By bx by_ m xβ yβ c g φ,
    solveCauchy3D_isCauchySolution3D hbx hby hxβ hyβ hdom g φ,
    fun _ hf' _ _ _ hPar ↦ eq_solveCauchy3D_of_isCauchySolution3D hbx hby hxβ hyβ hdom hf' hPar⟩

/-- Weak-dominance extension of unique solvability on finite parallelepipeds: under the standing
pivot assumption `c_{xβ, yβ, m} ≠ 0` and weak top-layer diagonal dominance `≥`, the 3D Cauchy
problem remains uniquely solvable on `Π = parallelepiped3D Bx By` via Taussky's theorem. -/
theorem existsUnique_cauchySolution3D_of_weakDiagDom [NormedField K] {Bx By bx by_ m xβ yβ : ℕ}
    (hbx : bx ≤ Bx) (hby : by_ ≤ By) (hxβ : xβ ≤ bx) (hyβ : yβ ≤ by_)
    {c : ℕ → ℕ → ℕ → K} (hc : c xβ yβ m ≠ 0)
    (hweak : (∑ p ∈ (Finset.Iic bx ×ˢ Finset.Iic by_).erase (xβ, yβ), ‖c p.1 p.2 m‖) ≤
      ‖c xβ yβ m‖)
    (g φ : ℕ → ℕ → ℕ → K) :
    ∃ f : ℕ → ℕ → ℕ → K,
      IsCauchySolution3D Bx By bx by_ m xβ yβ c g φ f ∧
        ∀ f', IsCauchySolution3D Bx By bx by_ m xβ yβ c g φ f' →
          ∀ x y z, (x, y, z) ∈ parallelepiped3D Bx By → f' x y z = f x y z :=
  let hunit := blockToeplitz3D_isUnit_of_weakDiagDom hxβ hyβ hc hweak (By + 1 - by_) (Bx + 1 - bx)
  ⟨solveCauchy3D Bx By bx by_ m xβ yβ c g φ,
    solveCauchy3D_isCauchySolution3D_of_isUnit hbx hby hunit g φ,
    fun _ hf' _ _ _ hPar ↦
      eq_solveCauchy3D_of_isCauchySolution3D_of_isUnit hbx hby hunit hf' hPar⟩

end LayerSolver

end DifferenceOperator

end Papers.arxiv_2201_13308
