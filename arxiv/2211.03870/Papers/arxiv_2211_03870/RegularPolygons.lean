module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Pach, Gábor Tardos, "Where have all
   the grasshoppers gone?", arXiv:2211.03870, https://arxiv.org/abs/2211.03870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Polygon.Basic
public import Papers.arxiv_2211_03870.CompanionPolygonMatrix
public import Papers.arxiv_2211_03870.ReachabilityAndSimilarity

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Polygon Reconfiguration, Lattice/Area Obstructions, and Short Pentagon Sequence

This module completes the formalization of `arXiv:2211.03870` under standard Lean axioms,
connecting the companion-matrix partial-sum algebra of `CompanionPolygonMatrix` with the
elementary-involution reachability and similarity theory of `ReachabilityAndSimilarity`:

* **Positive regular-polygon reconfiguration ($N \ge 3$, $N \notin \{3, 4, 6\}$)**:
  Every nondegenerate regular $N$-gon in the Euclidean plane with $N \notin \{3, 4, 6\}$ can be
  transformed by a finite sequence of legal grasshopper jumps into a strictly larger similar
  configuration, proved in labeled form (`exists_reachable_isLargerLabeledSimilar_of_isRegular`),
  unlabeled form (`exists_reachable_isLargerSimilar_of_isRegular`), and geometric regular-polygon
  vertex-set/perimeter form (`exists_reachable_vertexSet_larger_regular_of_isRegular`).
* **Impossibility obstructions for $N = 3$, $N = 4$, and $N = 6$, and sharp classification**:
  - For $N = 3$, every single legal jump negates the oriented signed area of a planar triangle and
    therefore preserves `|T.signedArea o|` (`signedArea_jumpMove_three`,
    `abs_signedArea_jumpMove_three`, `abs_signedArea_of_reachable_three`), obstructing enlargement
    for every triangle of nonzero signed area
    (`not_exists_reachable_isLargerSimilar_of_signedArea_ne_zero`) and in particular every
    nondegenerate regular triangle (`not_exists_reachable_isLargerSimilar_of_isRegular_three`).
  - For $N = 4$, the integer lattice `planarIntLattice` ($\mathbb{Z}^2$) has minimum nonzero norm
    $1$, contains `Polygon.unitSquarePolygon` at minimum distance $1$, and obstructs every
    nondegenerate regular $4$-gon (`not_exists_reachable_isLargerSimilar_of_isRegular_four`).
  - For $N = 6$, the triangular lattice `triangularLattice` spanned over $\mathbb{Z}$ by $(1, 0)$
    and $(1/2, \sqrt{3}/2)$ has minimum nonzero norm $1$, contains `Polygon.regular 6 0 1 0` at
    side length $1$, and obstructs every nondegenerate regular $6$-gon
    (`not_exists_reachable_isLargerSimilar_of_isRegular_six`).
  - Combining the positive and negative directions yields the complete classification
    `exists_reachable_isLargerSimilar_of_isRegular_iff` for all $N \ge 3$.
* **Explicit 14-jump sequence for the regular pentagon**:
  The 14-move stationary jump sequence `pentagonShortMoves` multiplies the origin-shifted matrix by
  $A_{14} = I - 2 M^2 - 2 M^3$, which acts on every regular pentagon (of either orientation) as the
  pure homothety centered at vertex `0` with scaling ratio $\sqrt{5} + 2$
  (`execMoves_pentagonShortMoves_eq_homothety`,
  `reachableWithin_fourteen_pentagon_sqrt_five_add_two`).

## Main declarations

* `Papers.arxiv_2211_03870.originShiftedPolygonMatrix_eq_originShiftedMatrix`,
  `exists_reachable_isLargerLabeledSimilar_of_isRegular`,
  `exists_reachable_isLargerSimilar_of_isRegular`,
  `exists_reachable_vertexSet_larger_regular_of_isRegular`.
* `Papers.arxiv_2211_03870.signedArea_jumpMove_three`, `abs_signedArea_jumpMove_three`,
  `abs_signedArea_of_reachable_three`,
  `not_exists_reachable_isLargerSimilar_of_signedArea_ne_zero`,
  `not_exists_reachable_isLargerSimilar_of_isRegular_three`.
* `Papers.arxiv_2211_03870.isSimilar_regular_unit_of_isRegular`, `planarIntLattice`,
  `one_le_norm_of_mem_planarIntLattice`, `isSimilar_unitSquarePolygon_of_isRegular`,
  `not_exists_reachable_isLargerSimilar_of_isRegular_four`.
* `Papers.arxiv_2211_03870.triangularBasisOne`, `triangularBasisTwo`, `triangularLattice`,
  `one_le_norm_of_mem_triangularLattice`, `isSimilar_regular_six_unit_of_isRegular`,
  `not_exists_reachable_isLargerSimilar_of_isRegular_six`,
  `exists_reachable_isLargerSimilar_of_isRegular_iff`,
  `exists_reachable_isLargerLabeledSimilar_of_isRegular_iff`.
* `Papers.arxiv_2211_03870.pentagonShortMoves`, `pentagonShortMatrix`,
  `pentagonShortMatrix_eq_companion_poly`, `execMoves_pentagonShortMoves_eq_homothety`,
  `perimeter_execMoves_pentagonShortMoves`,
  `reachableWithin_fourteen_pentagon_sqrt_five_add_two`,
  `regular_pentagon_and_heptagon_reachability_benchmark`.

## Source correspondence

* Section 1 (`pentagons050823arXiv.tex`, lines 43–61):
  - Lines 43–48 (1994 Moscow Mathematics Olympiad square problem): `planarIntLattice`,
    `one_le_norm_of_mem_planarIntLattice`, `isSimilar_unitSquarePolygon_of_isRegular`,
    `not_exists_reachable_isLargerSimilar_of_isRegular_four`.
  - Lines 50–51 (regular hexagon and arbitrary triangle area invariance):
    `triangularLattice`, `one_le_norm_of_mem_triangularLattice`,
    `not_exists_reachable_isLargerSimilar_of_isRegular_six`, `signedArea_jumpMove_three`,
    `abs_signedArea_jumpMove_three`, `abs_signedArea_of_reachable_three`,
    `not_exists_reachable_isLargerSimilar_of_signedArea_ne_zero`,
    `not_exists_reachable_isLargerSimilar_of_isRegular_three`.
  - Lines 57–61 (Theorem 1.1, ) and Section 4 lines 197–274:
    `exists_reachable_isLargerLabeledSimilar_of_isRegular`,
    `exists_reachable_isLargerSimilar_of_isRegular`,
    `exists_reachable_vertexSet_larger_regular_of_isRegular`,
    `exists_reachable_isLargerSimilar_of_isRegular_iff`.
* Section 5, Remark A (`pentagons050823arXiv.tex`, lines 283–286):
  - Explicit 14-jump sequence $J_{40} J_{43} J_{20} J_{32} J_{41} J_{12} J_{13} J_{31} J_{23}
    J_{13} J_{30} J_{24} J_{14} J_{40}$ with scaling ratio $\sqrt{5} + 2$:
    `pentagonShortMoves`, `length_pentagonShortMoves`, `isLegalMoveList_pentagonShortMoves`,
    `execMoves_pentagonShortMoves_eq_homothety`,
    `reachableWithin_fourteen_pentagon_sqrt_five_add_two`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanGeometry Polynomial

namespace Papers.arxiv_2211_03870

/-! ### Euclidean plane metric, orthogonal action, and regular-polygon similarity helpers -/

private lemma fin_two_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma radius_pos_of_regular_hasNondegenerateEdges {N : ℕ} (hN : 2 ≤ N)
    {c : EuclideanSpace ℝ (Fin 2)} {rad θ₀ : ℝ} (hrad : 0 ≤ rad)
    (hnd : (Polygon.regular N c rad θ₀).HasNondegenerateEdges) :
    0 < rad := by
  have hedge : 0 < (Polygon.regular N c rad θ₀).edgeLength ⟨0, by omega⟩ :=
    (Polygon.hasNondegenerateEdges_iff_edgeLength_pos _).mp hnd ⟨0, by omega⟩
  rw [Polygon.edgeLength_regular hN c hrad θ₀] at hedge
  by_contra! hle
  have h0 : rad = 0 := le_antisymm hle hrad
  subst h0
  norm_num at hedge

private lemma hasNondegenerateEdges_reverse_polygon {P : Type*} {N : ℕ} {C : Polygon P N}
    (hnd : C.HasNondegenerateEdges) : C.reverse.HasNondegenerateEdges := fun i ↦ by
  simp only [Polygon.reverse_apply]
  have h := hnd (-finRotate N i)
  rwa [Fin.finRotate_neg_finRotate, ne_comm] at h

private lemma isLargerLabeledSimilar_translateConfig_iff {d N : ℕ}
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) (X Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsLargerLabeledSimilar (translateConfig v₁ X) (translateConfig v₂ Y) ↔
      IsLargerLabeledSimilar X Y := by
  rw [isLargerLabeledSimilar_iff, isLargerLabeledSimilar_iff]
  constructor
  · rintro ⟨⟨a, b, hab⟩, r, S, u, hr, hS, hY⟩
    refine ⟨⟨a, b, fun h ↦ hab (by simp [h])⟩, r, S,
      u + r • orthogonalMulVec S v₁ - v₂, hr, hS, fun k ↦ ?_⟩
    have hk := hY k
    simp only [translateConfig_apply, orthogonalMulVec_add, smul_add] at hk
    rw [eq_sub_of_add_eq hk]
    abel
  · rintro ⟨⟨a, b, hab⟩, r, S, u, hr, hS, hY⟩
    refine ⟨⟨a, b, fun h ↦ hab (by simpa using h)⟩, r, S,
      u + v₂ - r • orthogonalMulVec S v₁, hr, hS, fun k ↦ ?_⟩
    simp only [translateConfig_apply, hY k, orthogonalMulVec_add, smul_add]
    abel

private lemma orthogonalGroup_fin_two_polar {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    ∃ φ : ℝ, S 0 0 = Real.cos φ ∧ S 1 0 = Real.sin φ ∧
      ((S 0 1 = -Real.sin φ ∧ S 1 1 = Real.cos φ) ∨
        (S 0 1 = Real.sin φ ∧ S 1 1 = -Real.cos φ)) := by
  have hTT : S.transpose * S = 1 := (Matrix.mem_orthogonalGroup_iff' (A := S)).mp hS
  have h00 : S 0 0 ^ 2 + S 1 0 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congrFun (congrFun hTT 0) 0
  have h01 : S 0 0 * S 0 1 + S 1 0 * S 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hTT 0) 1
  have h11 : S 0 1 ^ 2 + S 1 1 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congrFun (congrFun hTT 1) 1
  let z : ℂ := ⟨S 0 0, S 1 0⟩
  have hz_norm_sq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    linarith
  have hz_norm : ‖z‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by rw [hz_norm_sq, one_pow])
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_norm
  have hcos : Real.cos z.arg = S 0 0 := by
    rw [Complex.cos_arg hz_ne, hz_norm, div_one]
  have hsin : Real.sin z.arg = S 1 0 := by
    rw [Complex.sin_arg, hz_norm, div_one]
  refine ⟨z.arg, hcos.symm, hsin.symm, ?_⟩
  have hdet_sq : (S 0 0 * S 1 1 - S 1 0 * S 0 1) ^ 2 = 1 := by
    nlinarith [h00, h01, h11]
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdet_neg1
  · left
    have hsum : (S 0 1 + S 1 0) ^ 2 + (S 1 1 - S 0 0) ^ 2 = 0 := by
      nlinarith [h00, h11, hdet1]
    exact ⟨by nlinarith [sq_nonneg (S 0 1 + S 1 0), sq_nonneg (S 1 1 - S 0 0), hsin],
      by nlinarith [sq_nonneg (S 0 1 + S 1 0), sq_nonneg (S 1 1 - S 0 0), hcos]⟩
  · right
    have hsum : (S 0 1 - S 1 0) ^ 2 + (S 1 1 + S 0 0) ^ 2 = 0 := by
      nlinarith [h00, h11, hdet_neg1]
    exact ⟨by nlinarith [sq_nonneg (S 0 1 - S 1 0), sq_nonneg (S 1 1 + S 0 0), hsin],
      by nlinarith [sq_nonneg (S 0 1 - S 1 0), sq_nonneg (S 1 1 + S 0 0), hcos]⟩

private lemma regular_eq_add_polar {N : ℕ} (c : EuclideanSpace ℝ (Fin 2)) (rad θ₀ : ℝ)
    (k : Fin N) :
    Polygon.regular N c rad θ₀ k =
      c + WithLp.toLp 2 (fun j : Fin 2 ↦
        if j = 0 then rad * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / N)
        else rad * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / N)) := by
  ext j
  rw [Polygon.regular_apply]
  rfl

private lemma isRegular_of_smul_orthogonalMulVec_add_posRegular {N : ℕ}
    {c : EuclideanSpace ℝ (Fin 2)} {rad θ₀ : ℝ} (hrad : 0 ≤ rad)
    {C' : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    {r : ℝ} (hr : 0 ≤ r) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (hC' : ∀ k : Fin N,
      C' k = r • orthogonalMulVec S (Polygon.regular N c rad θ₀ k) + u) :
    C'.IsRegular EuclideanGeometry.stdPlaneOrientation := by
  obtain ⟨φ, hs00, hs10, hcase⟩ := orthogonalGroup_fin_two_polar hS
  let c' : EuclideanSpace ℝ (Fin 2) := r • orthogonalMulVec S c + u
  have hrad' : 0 ≤ r * rad := mul_nonneg hr hrad
  rw [Polygon.isRegular_iff_exists_regular]
  rcases hcase with ⟨hs01, hs11⟩ | ⟨hs01, hs11⟩
  · left
    refine ⟨c', r * rad, φ + θ₀, hrad', Polygon.ext fun k ↦ ?_⟩
    set α : ℝ := θ₀ + 2 * Real.pi * (k : ℕ) / N
    let v : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then rad * Real.cos α else rad * Real.sin α
    have hsplit : C' k = c' + r • orthogonalMulVec S v := by
      rw [hC' k, regular_eq_add_polar, orthogonalMulVec_add, smul_add]
      dsimp [c', v, α]
      abel
    have hang : φ + θ₀ + 2 * Real.pi * (k : ℕ) / N = φ + α := by
      dsimp [α]; ring
    ext i
    rw [hsplit, Polygon.regular_apply, hang]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, orthogonalMulVec_apply, Fin.sum_univ_two, v, one_ne_zero]
      rw [hs00, hs01, Real.cos_add φ α]
      ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, orthogonalMulVec_apply, Fin.sum_univ_two, v]
      rw [hs10, hs11, Real.sin_add φ α]
      ring
  · right
    refine ⟨c', r * rad, φ - θ₀, hrad', Polygon.ext fun k ↦ ?_⟩
    rcases N with _ | m
    · exact k.elim0
    set α : ℝ := θ₀ + 2 * Real.pi * ((-k : Fin (m + 1)) : ℕ) / (m + 1 : ℕ)
    let v : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then rad * Real.cos α else rad * Real.sin α
    have hsplit : C'.reverse k = c' + r • orthogonalMulVec S v := by
      rw [Polygon.reverse_apply, hC' (-k), regular_eq_add_polar, orthogonalMulVec_add, smul_add]
      dsimp [c', v, α]
      abel
    have htrig :
        Real.cos (φ - θ₀ + 2 * Real.pi * (k : ℕ) / (m + 1 : ℕ)) = Real.cos (φ - α) ∧
        Real.sin (φ - θ₀ + 2 * Real.pi * (k : ℕ) / (m + 1 : ℕ)) = Real.sin (φ - α) := by
      by_cases hk0 : k = 0
      · subst hk0
        dsimp [α]
        simp
      · have hN0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hval : ((-k : Fin (m + 1)) : ℕ) = (m + 1) - (k : ℕ) := by
          rw [Fin.val_neg, ite_eq_right hk0]
        have hshift :
            φ - θ₀ + 2 * Real.pi * (k : ℕ) / (m + 1 : ℕ) = (φ - α) + 2 * Real.pi := by
          dsimp [α]
          rw [hval, Nat.cast_sub k.isLt.le]
          field_simp [hN0]
          ring
        rw [hshift, Real.cos_add_two_pi, Real.sin_add_two_pi]
        exact ⟨rfl, rfl⟩
    ext i
    rw [hsplit, Polygon.regular_apply]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, orthogonalMulVec_apply, Fin.sum_univ_two, v, one_ne_zero]
      rw [htrig.1, hs00, hs01, Real.cos_sub φ α]
      ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, orthogonalMulVec_apply, Fin.sum_univ_two, v]
      rw [htrig.2, hs10, hs11, Real.sin_sub φ α]
      ring

private lemma isRegular_of_smul_orthogonalMulVec_add {N : ℕ}
    {C C' : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    {r : ℝ} (hr : 0 ≤ r) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (hC' : ∀ k : Fin N, C' k = r • orthogonalMulVec S (C k) + u) :
    C'.IsRegular EuclideanGeometry.stdPlaneOrientation := by
  rcases Polygon.isRegular_iff_exists_regular.mp hC with
      ⟨c, rad, θ₀, hrad, hpos⟩ | ⟨c, rad, θ₀, hrad, hrev⟩
  · exact isRegular_of_smul_orthogonalMulVec_add_posRegular hrad hr hS u
      (fun k ↦ by rw [hC' k, hpos])
  · rw [← Polygon.isRegular_reverse_iff]
    exact isRegular_of_smul_orthogonalMulVec_add_posRegular hrad hr hS u
      (fun k ↦ by rw [Polygon.reverse_apply, hC' (-k), ← Polygon.reverse_apply, hrev])

private lemma perimeter_eq_mul_of_smul_orthogonalMulVec_add {N : ℕ}
    {C C' : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    {r : ℝ} (hr : 0 ≤ r) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (hC' : ∀ k : Fin N, C' k = r • orthogonalMulVec S (C k) + u) :
    C'.perimeter = r * C.perimeter := by
  rw [Polygon.perimeter_def, Polygon.perimeter_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polygon.edgeLength_def, Polygon.edgeLength_def, hC' i, hC' (finRotate N i),
    dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, ← orthogonalMulVec_sub,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    norm_orthogonalMulVec_of_mem_orthogonalGroup hS]

private lemma perimeter_pos_of_hasNondegenerateEdges {N : ℕ} (hN : 2 ≤ N)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) N} (hnd : C.HasNondegenerateEdges) :
    0 < C.perimeter := by
  have h0 : 0 < C.edgeLength ⟨0, by omega⟩ :=
    (Polygon.hasNondegenerateEdges_iff_edgeLength_pos C).mp hnd ⟨0, by omega⟩
  have hle : 2 * C.edgeLength ⟨0, by omega⟩ ≤ C.perimeter :=
    C.two_mul_edgeLength_le_perimeter ⟨0, by omega⟩
  linarith

/-- Every nondegenerate regular $N$-gon ($N \ge 2$) in `EuclideanSpace ℝ (Fin 2)` is `IsSimilar`
to the canonical unit-circumradius regular $N$-gon `Polygon.regular N 0 1 0`. -/
theorem isSimilar_regular_unit_of_isRegular {N : ℕ} (hN : 2 ≤ N)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    IsSimilar (Polygon.regular N 0 1 0).vertices C.vertices := by
  rw [isSimilar_iff]
  rcases Polygon.isRegular_iff_exists_regular.mp hC with
      ⟨c, rad, θ₀, hrad, rfl⟩ | ⟨c, rad, θ₀, hrad, hrev⟩
  · have hrad_pos : 0 < rad := radius_pos_of_regular_hasNondegenerateEdges hN hrad hnd
    refine ⟨1, rad, planarRotationMatrix θ₀, c, hrad_pos,
      planarRotationMatrix_mem_orthogonalGroup θ₀, fun k ↦ ?_⟩
    ext i
    simp only [Equiv.Perm.one_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      orthogonalMulVec_apply, Fin.sum_univ_two, Polygon.regular_apply, PiLp.zero_apply,
      zero_add, one_mul, Fin.isValue, ↓reduceIte, one_ne_zero]
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, planarRotationMatrix_zero_zero,
        planarRotationMatrix_zero_one, Real.cos_add]
      ring
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, planarRotationMatrix_one_zero,
        planarRotationMatrix_one_one, Real.sin_add]
      ring
  · have hnd_rev : C.reverse.HasNondegenerateEdges := hasNondegenerateEdges_reverse_polygon hnd
    rw [hrev] at hnd_rev
    have hrad_pos : 0 < rad := radius_pos_of_regular_hasNondegenerateEdges hN hrad hnd_rev
    refine ⟨Equiv.neg (Fin N), rad, planarRotationMatrix θ₀, c, hrad_pos,
      planarRotationMatrix_mem_orthogonalGroup θ₀, fun k ↦ ?_⟩
    have hCk : C (-k) = Polygon.regular N c rad θ₀ k := by
      rw [← hrev, Polygon.reverse_apply]
    change C (-k) = _
    rw [hCk]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orthogonalMulVec_apply,
      Fin.sum_univ_two, Polygon.regular_apply, PiLp.zero_apply, zero_add, one_mul,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, planarRotationMatrix_zero_zero,
        planarRotationMatrix_zero_one, Real.cos_add]
      ring
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, planarRotationMatrix_one_zero,
        planarRotationMatrix_one_one, Real.sin_add]
      ring

/-! ### Bridge and positive reconfiguration of regular $N$-gons ($N \notin \{3, 4, 6\}$) -/

/-- For every planar $(n + 1)$-gon `C`, `originShiftedPolygonMatrix C` coincides with
`originShiftedMatrix C.vertices`. -/
@[simp, grind =]
theorem originShiftedPolygonMatrix_eq_originShiftedMatrix {n : ℕ}
    (C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)) :
    originShiftedPolygonMatrix C = originShiftedMatrix C.vertices := by
  ext r j
  rw [originShiftedPolygonMatrix_apply, originShiftedMatrix_apply]

private lemma originShiftedMatrix_ne_zero_of_hasNondegenerateEdges {n : ℕ} (hn : 1 ≤ n)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 1)} (hnd : C.HasNondegenerateEdges) :
    originShiftedMatrix C.vertices ≠ 0 := by
  intro hzero
  have hrot : finRotate (n + 1) 0 = (⟨0, by omega⟩ : Fin n).succ :=
    Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
  apply hnd 0
  rw [hrot]
  ext r
  have hcol := congrFun (congrFun hzero r) ⟨0, by omega⟩
  rw [originShiftedMatrix_apply] at hcol
  simp only [Matrix.zero_apply, PiLp.sub_apply] at hcol
  linarith

/-- Every nondegenerate regular $N$-gon in `EuclideanSpace ℝ (Fin 2)` with $N \ge 3$ and
$N \notin \{3, 4, 6\}$ can reach a strictly larger labeled similar configuration by a finite
sequence of legal jumps. -/
theorem exists_reachable_isLargerLabeledSimilar_of_isRegular {N : ℕ}
    (hN : 3 ≤ N) (hN3 : N ≠ 3) (hN4 : N ≠ 4) (hN6 : N ≠ 6)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    ∃ Q : Fin N → EuclideanSpace ℝ (Fin 2),
      Reachable C.vertices Q ∧ IsLargerLabeledSimilar C.vertices Q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hn4 : 4 ≤ n := by omega
  obtain ⟨A, lam, T, hdetA, hlam, hT, hPA⟩ :=
    exists_unimodular_matrix_one_lt_smul_orthogonalGroup_of_isRegular hn4 hN6 hC hnd
  rw [originShiftedPolygonMatrix_eq_originShiftedMatrix] at hPA
  set P := originShiftedMatrix C.vertices
  have hP : P ≠ 0 := originShiftedMatrix_ne_zero_of_hasNondegenerateEdges (by omega) hnd
  have hlam_abs : 1 < |lam| := by
    rwa [abs_of_pos (zero_lt_one.trans hlam)]
  have hsimP : IsLargerLabeledSimilar (configOfMatrix P)
      (configOfMatrix (P * A.map (Int.castRingHom ℝ))) :=
    (isLargerLabeledSimilar_configOfMatrix_iff hP).mpr ⟨lam, T, hlam_abs, hT, hPA⟩
  obtain ⟨Q₀, hReach₀, hSim₀⟩ :=
    (exists_reachable_isLargerLabeledSimilar_iff P).mpr ⟨A, hdetA, hsimP⟩
  refine ⟨translateConfig (C 0) Q₀, ?_, ?_⟩
  · have htr := hReach₀.translateConfig (C 0)
    rwa [translateConfig_originShiftedMatrix] at htr
  · have hsim_tr :=
      (isLargerLabeledSimilar_translateConfig_iff (C 0) (C 0) (configOfMatrix P) Q₀).mpr hSim₀
    rwa [translateConfig_originShiftedMatrix] at hsim_tr

/-- Every nondegenerate regular $N$-gon in `EuclideanSpace ℝ (Fin 2)` with $N \ge 3$ and
$N \notin \{3, 4, 6\}$ can reach a strictly larger similar configuration by a finite sequence of
legal jumps. -/
theorem exists_reachable_isLargerSimilar_of_isRegular {N : ℕ}
    (hN : 3 ≤ N) (hN3 : N ≠ 3) (hN4 : N ≠ 4) (hN6 : N ≠ 6)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    ∃ Q : Fin N → EuclideanSpace ℝ (Fin 2),
      Reachable C.vertices Q ∧ IsLargerSimilar C.vertices Q := by
  obtain ⟨Q, hReach, hSim⟩ :=
    exists_reachable_isLargerLabeledSimilar_of_isRegular hN hN3 hN4 hN6 hC hnd
  exact ⟨Q, hReach, hSim.isLargerSimilar⟩

/-- Geometric vertex-set and perimeter form of regular-polygon enlargement: for $N \ge 3$ with
$N \notin \{3, 4, 6\}$, the vertices of any nondegenerate regular $N$-gon `C` can reach a
configuration `Q` whose point set is the vertex set of a regular $N$-gon `C'` of strictly larger
perimeter. -/
theorem exists_reachable_vertexSet_larger_regular_of_isRegular {N : ℕ}
    (hN : 3 ≤ N) (hN3 : N ≠ 3) (hN4 : N ≠ 4) (hN6 : N ≠ 6)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    ∃ (Q : Fin N → EuclideanSpace ℝ (Fin 2))
      (C' : Polygon (EuclideanSpace ℝ (Fin 2)) N),
      Reachable C.vertices Q ∧
        C'.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
        C.perimeter < C'.perimeter ∧
        Set.range Q = C'.vertexSet := by
  obtain ⟨Q, hReach, hSim⟩ :=
    exists_reachable_isLargerLabeledSimilar_of_isRegular hN hN3 hN4 hN6 hC hnd
  rcases isLargerLabeledSimilar_iff_pos_scale.mp hSim with ⟨_, r, S, u, hr, hS, hQ⟩
  let C' : Polygon (EuclideanSpace ℝ (Fin 2)) N := ⟨Q⟩
  have hr0 : 0 ≤ r := (zero_lt_one.trans hr).le
  refine ⟨Q, C', hReach, isRegular_of_smul_orthogonalMulVec_add hC hr0 hS u hQ, ?_,
    (Polygon.vertexSet_def C').symm⟩
  have hperim_eq : C'.perimeter = r * C.perimeter :=
    perimeter_eq_mul_of_smul_orthogonalMulVec_add hr0 hS u hQ
  have hperim_pos : 0 < C.perimeter := perimeter_pos_of_hasNondegenerateEdges (by omega) hnd
  rw [hperim_eq]
  nlinarith

/-! ### Signed-area invariance and impossibility for nondegenerate triangles ($N = 3$) -/

/-- Performing any legal jump `i ≠ j` on a planar triangle negates its oriented signed area. -/
theorem signedArea_jumpMove_three (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3)
    {i j : Fin 3} (hij : i ≠ j) :
    (Polygon.mk (jumpMove i j T.vertices)).signedArea EuclideanGeometry.stdPlaneOrientation =
      -T.signedArea EuclideanGeometry.stdPlaneOrientation := by
  rw [Polygon.signedArea_three, Polygon.signedArea_three]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, vsub_eq_sub, jumpMove_self,
      jumpMove_of_ne (by decide : (1 : Fin 3) ≠ 0), jumpMove_of_ne (by decide : (2 : Fin 3) ≠ 0),
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply,
      nsmul_eq_mul]
    ring
  · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, vsub_eq_sub, jumpMove_self,
      jumpMove_of_ne (by decide : (1 : Fin 3) ≠ 0), jumpMove_of_ne (by decide : (2 : Fin 3) ≠ 0),
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply,
      nsmul_eq_mul]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, vsub_eq_sub, jumpMove_self,
      jumpMove_of_ne (by decide : (0 : Fin 3) ≠ 1), jumpMove_of_ne (by decide : (2 : Fin 3) ≠ 1),
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply,
      nsmul_eq_mul]
    ring
  · exact absurd rfl hij
  · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, vsub_eq_sub, jumpMove_self,
      jumpMove_of_ne (by decide : (0 : Fin 3) ≠ 1), jumpMove_of_ne (by decide : (2 : Fin 3) ≠ 1),
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply,
      nsmul_eq_mul]
    ring
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, vsub_eq_sub, jumpMove_self,
      jumpMove_of_ne (by decide : (0 : Fin 3) ≠ 2), jumpMove_of_ne (by decide : (1 : Fin 3) ≠ 2),
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply,
      nsmul_eq_mul]
    ring
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, vsub_eq_sub, jumpMove_self,
      jumpMove_of_ne (by decide : (0 : Fin 3) ≠ 2), jumpMove_of_ne (by decide : (1 : Fin 3) ≠ 2),
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply,
      nsmul_eq_mul]
    ring
  · exact absurd rfl hij

/-- Every single legal jump `i ≠ j` preserves the unsigned area `|T.signedArea o|` of any planar
triangle `T`. -/
theorem abs_signedArea_jumpMove_three (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3)
    {i j : Fin 3} (hij : i ≠ j) :
    |(Polygon.mk (jumpMove i j T.vertices)).signedArea EuclideanGeometry.stdPlaneOrientation| =
      |T.signedArea EuclideanGeometry.stdPlaneOrientation| := by
  rw [signedArea_jumpMove_three T hij, abs_neg]

/-- Any configuration `Q` reachable from the vertices of a planar triangle `T` by legal jumps
determines a triangle of identical unsigned area `|signedArea|`. -/
theorem abs_signedArea_of_reachable_three {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    {Q : Fin 3 → EuclideanSpace ℝ (Fin 2)} (h : Reachable T.vertices Q) :
    |(Polygon.mk Q).signedArea EuclideanGeometry.stdPlaneOrientation| =
      |T.signedArea EuclideanGeometry.stdPlaneOrientation| := by
  rw [reachable_def] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases isLegalStep_iff.mp hstep with ⟨i, j, hij, rfl⟩
    exact (abs_signedArea_jumpMove_three ⟨_⟩ hij).trans ih

private lemma abs_signedArea_perm_three (Q : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (π : Equiv.Perm (Fin 3)) :
    |(Polygon.mk (Q ∘ π)).signedArea EuclideanGeometry.stdPlaneOrientation| =
      |(Polygon.mk Q).signedArea EuclideanGeometry.stdPlaneOrientation| := by
  refine (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp ?_
  rw [sq_abs, sq_abs, Polygon.signedArea_three, Polygon.signedArea_three]
  simp only [Function.comp_apply, vsub_eq_sub,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  have hab : π 0 ≠ π 1 := π.injective.ne (by decide)
  have hac : π 0 ≠ π 2 := π.injective.ne (by decide)
  have hbc : π 1 ≠ π 2 := π.injective.ne (by decide)
  generalize ha : π 0 = a, hb : π 1 = b, hc : π 2 = c
  rw [ha, hb] at hab
  rw [ha, hc] at hac
  rw [hb, hc] at hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; done)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; ring)

private lemma abs_signedArea_of_isLargerSimilar_three
    {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    {Q : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hsim : IsLargerSimilar T.vertices Q) :
    ∃ r : ℝ, 1 < r ∧
      |(Polygon.mk Q).signedArea EuclideanGeometry.stdPlaneOrientation| =
        r ^ 2 * |T.signedArea EuclideanGeometry.stdPlaneOrientation| := by
  rcases isLargerSimilar_iff_pos_scale.mp hsim with ⟨_, π, r, S, u, hr, hS, hQ⟩
  refine ⟨r, hr, ?_⟩
  rw [← abs_signedArea_perm_three Q π]
  have hTT : S.transpose * S = 1 := (Matrix.mem_orthogonalGroup_iff' (A := S)).mp hS
  have hdet_sq : S.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hTT
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    linarith
  have hdet_abs : |S.det| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hdet_sq, one_pow])
  have harea :
      (Polygon.mk (Q ∘ π)).signedArea EuclideanGeometry.stdPlaneOrientation =
        r ^ 2 * S.det * T.signedArea EuclideanGeometry.stdPlaneOrientation := by
    rw [Polygon.signedArea_three, Polygon.signedArea_three, Matrix.det_fin_two]
    have h1 : (Q ∘ π) 1 - (Q ∘ π) 0 = r • orthogonalMulVec S (T 1 - T 0) := by
      simp only [Function.comp_apply, hQ 1, hQ 0, add_sub_add_right_eq_sub,
        ← smul_sub, ← orthogonalMulVec_sub]
    have h2 : (Q ∘ π) 2 - (Q ∘ π) 0 = r • orthogonalMulVec S (T 2 - T 0) := by
      simp only [Function.comp_apply, hQ 2, hQ 0, add_sub_add_right_eq_sub,
        ← smul_sub, ← orthogonalMulVec_sub]
    change 2⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm
        ((Q ∘ π) 1 - (Q ∘ π) 0) ((Q ∘ π) 2 - (Q ∘ π) 0) = _
    rw [h1, h2]
    simp only [vsub_eq_sub, EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
      PiLp.smul_apply, smul_eq_mul, orthogonalMulVec_apply, Fin.sum_univ_two, PiLp.sub_apply]
    ring
  rw [harea, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), hdet_abs, mul_one]

/-- No planar triangle `T` of nonzero signed area can reach a strictly larger similar
configuration via legal jumps. -/
theorem not_exists_reachable_isLargerSimilar_of_signedArea_ne_zero
    {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : T.signedArea EuclideanGeometry.stdPlaneOrientation ≠ 0) :
    ¬∃ Q : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Reachable T.vertices Q ∧ IsLargerSimilar T.vertices Q := by
  rintro ⟨Q, hReach, hSim⟩
  have hinv := abs_signedArea_of_reachable_three hReach
  obtain ⟨r, hr, hscale⟩ := abs_signedArea_of_isLargerSimilar_three hSim
  have hpos : 0 < |T.signedArea EuclideanGeometry.stdPlaneOrientation| := abs_pos.mpr hT
  have hr2 : 1 < r ^ 2 := by nlinarith
  nlinarith

/-- No nondegenerate regular triangle in `EuclideanSpace ℝ (Fin 2)` can reach a strictly larger
similar configuration via legal jumps. -/
theorem not_exists_reachable_isLargerSimilar_of_isRegular_three
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    ¬∃ Q : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Reachable C.vertices Q ∧ IsLargerSimilar C.vertices Q := by
  refine not_exists_reachable_isLargerSimilar_of_signedArea_ne_zero ?_
  rcases Polygon.isRegular_iff_exists_regular.mp hC with
      ⟨c, rad, θ₀, hrad, rfl⟩ | ⟨c, rad, θ₀, hrad, hrev⟩
  · have hrad_pos : 0 < rad := radius_pos_of_regular_hasNondegenerateEdges (by omega) hrad hnd
    rw [Polygon.regular_def]
    exact (Polygon.signedArea_regularOfBasis_pos EuclideanGeometry.stdPlaneOrientation_def.symm
      (by omega : 3 ≤ 3) c hrad_pos θ₀).ne'
  · have hnd_rev : C.reverse.HasNondegenerateEdges := hasNondegenerateEdges_reverse_polygon hnd
    rw [hrev] at hnd_rev
    have hrad_pos : 0 < rad := radius_pos_of_regular_hasNondegenerateEdges (by omega) hrad hnd_rev
    have hpos : 0 < (Polygon.regular 3 c rad θ₀).signedArea
        EuclideanGeometry.stdPlaneOrientation := by
      rw [Polygon.regular_def]
      exact Polygon.signedArea_regularOfBasis_pos EuclideanGeometry.stdPlaneOrientation_def.symm
        (by omega : 3 ≤ 3) c hrad_pos θ₀
    rw [← hrev, Polygon.signedArea_reverse] at hpos
    linarith

/-! ### Planar integer lattice obstruction for regular quadrilaterals ($N = 4$) -/

/-- The planar integer lattice $\mathbb{Z}^2 \subset \mathbb{R}^2$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarIntLattice : AddSubgroup (EuclideanSpace ℝ (Fin 2)) where
  carrier := { v : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 2, ∃ z : ℤ, v r = (z : ℝ) }
  add_mem' := by
    intro u v hu hv r
    obtain ⟨zu, hzu⟩ := hu r
    obtain ⟨zv, hzv⟩ := hv r
    exact ⟨zu + zv, by simp [hzu, hzv]⟩
  zero_mem' := fun _ ↦ ⟨0, by simp⟩
  neg_mem' := by
    intro u hu r
    obtain ⟨zu, hzu⟩ := hu r
    exact ⟨-zu, by simp [hzu]⟩

/-- Definitional expansion of the carrier of `planarIntLattice`. -/
theorem planarIntLattice_def :
    (planarIntLattice : Set (EuclideanSpace ℝ (Fin 2))) =
      { v : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 2, ∃ z : ℤ, v r = (z : ℝ) } := by rfl

/-- Membership characterization for `planarIntLattice`. -/
@[simp, grind =]
theorem mem_planarIntLattice_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarIntLattice ↔ ∀ r : Fin 2, ∃ z : ℤ, v r = (z : ℝ) := by rfl

/-- Every nonzero vector in `planarIntLattice` has Euclidean norm at least `1`. -/
theorem one_le_norm_of_mem_planarIntLattice {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ planarIntLattice) (hne : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨z₀, hz₀⟩ := hv 0
  obtain ⟨z₁, hz₁⟩ := hv 1
  have hzne : z₀ ≠ 0 ∨ z₁ ≠ 0 := by
    by_contra! hboth
    apply hne
    ext r
    fin_cases r <;> simp [hz₀, hz₁, hboth.1, hboth.2]
  have hsq_int : (1 : ℤ) ≤ z₀ ^ 2 + z₁ ^ 2 := by
    rcases hzne with h0 | h1
    · have ha : 1 ≤ |z₀| := Int.one_le_abs h0
      nlinarith [sq_abs z₀, sq_nonneg z₁]
    · have ha : 1 ≤ |z₁| := Int.one_le_abs h1
      nlinarith [sq_nonneg z₀, sq_abs z₁]
  have hsq_real : (1 : ℝ) ≤ ‖v‖ ^ 2 := by
    rw [fin_two_norm_sq, hz₀, hz₁]
    exact_mod_cast hsq_int
  nlinarith [norm_nonneg v]

/-- Every vertex of `Polygon.unitSquarePolygon` belongs to `planarIntLattice`. -/
theorem unitSquarePolygon_mem_planarIntLattice (k : Fin 4) :
    Polygon.unitSquarePolygon k ∈ planarIntLattice := by
  intro r
  fin_cases k <;> fin_cases r
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- Adjacent vertices `0` and `1` of `Polygon.unitSquarePolygon` lie at distance `1`. -/
theorem dist_unitSquarePolygon_zero_one :
    Polygon.unitSquarePolygon 0 ≠ Polygon.unitSquarePolygon 1 ∧
      dist (Polygon.unitSquarePolygon 0) (Polygon.unitSquarePolygon 1) = 1 := by
  have hd_sq : dist (Polygon.unitSquarePolygon 0) (Polygon.unitSquarePolygon 1) ^ 2 = 1 := by
    rw [dist_eq_norm, fin_two_norm_sq]
    simp
  have hd : dist (Polygon.unitSquarePolygon 0) (Polygon.unitSquarePolygon 1) = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [hd_sq, one_pow])
  exact ⟨fun h ↦ by rw [h, dist_self] at hd; norm_num at hd, hd⟩

private lemma isSimilar_unitSquarePolygon_regular_four_unit :
    IsSimilar Polygon.unitSquarePolygon.vertices (Polygon.regular 4 0 1 0).vertices := by
  rw [isSimilar_iff]
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then -1 / Real.sqrt 2 else if j = 0 then 1 / Real.sqrt 2 else -1 / Real.sqrt 2
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun r ↦ if r = 0 then 1 else 0
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero,
        zero_ne_one]
    · field_simp [hsqrt2_ne]; linarith
    · ring
    · ring
    · field_simp [hsqrt2_ne]; linarith
  have hang4 (k : Fin 4) : (2 * Real.pi * (k : ℕ) / (4 : ℕ) : ℝ) = (k : ℕ) * (Real.pi / 2) := by
    push_cast; ring
  have hv4 (k : Fin 4) :
      Real.cos ((k : ℕ) * (Real.pi / 2)) =
        -(Polygon.unitSquarePolygon k 0) - (Polygon.unitSquarePolygon k 1) + 1 ∧
      Real.sin ((k : ℕ) * (Real.pi / 2)) =
        (Polygon.unitSquarePolygon k 0) - (Polygon.unitSquarePolygon k 1) →
      Polygon.regular 4 0 1 0 k =
        Real.sqrt 2 • orthogonalMulVec S (Polygon.unitSquarePolygon k) + u := by
    rintro ⟨hc, hs⟩
    ext r
    rw [Polygon.regular_apply, hang4]
    fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.zero_apply, ↓reduceIte, zero_add, one_mul, hc,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orthogonalMulVec_apply, Fin.sum_univ_two,
        S, u, Matrix.of_apply]
      field_simp [hsqrt2_ne]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.zero_apply, one_ne_zero, ↓reduceIte, zero_add,
        one_mul, hs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orthogonalMulVec_apply,
        Fin.sum_univ_two, S, u, Matrix.of_apply]
      field_simp [hsqrt2_ne]; ring
  refine ⟨1, Real.sqrt 2, S, u, hsqrt2_pos, hS, fun k ↦ hv4 k ?_⟩
  fin_cases k
  · change Real.cos ((0 : ℕ) * (Real.pi / 2)) = _ ∧ Real.sin ((0 : ℕ) * (Real.pi / 2)) = _
    simp
  · change Real.cos ((1 : ℕ) * (Real.pi / 2)) = _ ∧ Real.sin ((1 : ℕ) * (Real.pi / 2)) = _
    simp
  · change Real.cos ((2 : ℕ) * (Real.pi / 2)) =
        -(Polygon.unitSquarePolygon 2 0) - (Polygon.unitSquarePolygon 2 1) + 1 ∧
      Real.sin ((2 : ℕ) * (Real.pi / 2)) =
        (Polygon.unitSquarePolygon 2 0) - (Polygon.unitSquarePolygon 2 1)
    rw [show ((2 : ℕ) * (Real.pi / 2) : ℝ) = Real.pi by push_cast; ring]
    simp
  · change Real.cos ((3 : ℕ) * (Real.pi / 2)) =
        -(Polygon.unitSquarePolygon 3 0) - (Polygon.unitSquarePolygon 3 1) + 1 ∧
      Real.sin ((3 : ℕ) * (Real.pi / 2)) =
        (Polygon.unitSquarePolygon 3 0) - (Polygon.unitSquarePolygon 3 1)
    rw [show ((3 : ℕ) * (Real.pi / 2) : ℝ) = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp

/-- Every nondegenerate regular quadrilateral in `EuclideanSpace ℝ (Fin 2)` is `IsSimilar` to
`Polygon.unitSquarePolygon`. -/
theorem isSimilar_unitSquarePolygon_of_isRegular
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    IsSimilar Polygon.unitSquarePolygon.vertices C.vertices :=
  isSimilar_unitSquarePolygon_regular_four_unit.trans
    (isSimilar_regular_unit_of_isRegular (by omega) hC hnd)

/-- No nondegenerate regular quadrilateral (square) in `EuclideanSpace ℝ (Fin 2)` can reach a
strictly larger similar configuration via legal jumps. -/
theorem not_exists_reachable_isLargerSimilar_of_isRegular_four
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    ¬∃ Q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      Reachable C.vertices Q ∧ IsLargerSimilar C.vertices Q :=
  not_exists_reachable_isLargerSimilar_of_mem_addSubgroup_min_norm zero_lt_one
    (fun _ hv hne ↦ one_le_norm_of_mem_planarIntLattice hv hne)
    unitSquarePolygon_mem_planarIntLattice
    ⟨0, 1, dist_unitSquarePolygon_zero_one⟩
    (isSimilar_unitSquarePolygon_of_isRegular hC hnd)

/-! ### Planar triangular lattice obstruction for regular hexagons ($N = 6$) -/

/-- First generator $e_1 = (1, 0)$ of the planar triangular lattice. -/
noncomputable def triangularBasisOne : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun r ↦ if r = 0 then 1 else 0

/-- Definitional expansion of `triangularBasisOne`. -/
theorem triangularBasisOne_def :
    triangularBasisOne = WithLp.toLp 2 fun r ↦ if r = 0 then 1 else 0 := by rfl

/-- Coordinate evaluation of `triangularBasisOne`. -/
@[simp, grind =]
theorem triangularBasisOne_apply (r : Fin 2) :
    triangularBasisOne r = if r = 0 then 1 else 0 := by rfl

/-- Second generator $e_2 = (1 / 2, \sqrt{3} / 2)$ of the planar triangular lattice. -/
noncomputable def triangularBasisTwo : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun r ↦ if r = 0 then 1 / 2 else Real.sqrt 3 / 2

/-- Definitional expansion of `triangularBasisTwo`. -/
theorem triangularBasisTwo_def :
    triangularBasisTwo =
      WithLp.toLp 2 fun r ↦ if r = 0 then 1 / 2 else Real.sqrt 3 / 2 := by rfl

/-- Coordinate evaluation of `triangularBasisTwo`. -/
@[simp, grind =]
theorem triangularBasisTwo_apply (r : Fin 2) :
    triangularBasisTwo r = if r = 0 then 1 / 2 else Real.sqrt 3 / 2 := by rfl

/-- The planar triangular lattice $\mathbb{Z} e_1 \oplus \mathbb{Z} e_2 \subset \mathbb{R}^2$
generated by $e_1 = (1, 0)$ and $e_2 = (1 / 2, \sqrt{3} / 2)$. -/
noncomputable def triangularLattice : AddSubgroup (EuclideanSpace ℝ (Fin 2)) where
  carrier := { v : EuclideanSpace ℝ (Fin 2) |
    ∃ a b : ℤ, v = a • triangularBasisOne + b • triangularBasisTwo }
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by rw [add_zsmul, add_zsmul]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by rw [neg_zsmul, neg_zsmul, neg_add]⟩

/-- Definitional expansion of the carrier of `triangularLattice`. -/
theorem triangularLattice_def :
    (triangularLattice : Set (EuclideanSpace ℝ (Fin 2))) =
      { v : EuclideanSpace ℝ (Fin 2) |
        ∃ a b : ℤ, v = a • triangularBasisOne + b • triangularBasisTwo } := by rfl

/-- Membership characterization for `triangularLattice`. -/
@[simp, grind =]
theorem mem_triangularLattice_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ triangularLattice ↔
      ∃ a b : ℤ, v = a • triangularBasisOne + b • triangularBasisTwo := by rfl

/-- Quadratic norm identity `‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + a * b + b ^ 2` on
`triangularLattice`. -/
theorem norm_sq_zsmul_triangularBasis (a b : ℤ) :
    ‖a • triangularBasisOne + b • triangularBasisTwo‖ ^ 2 =
      (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [fin_two_norm_sq]
  simp only [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, triangularBasisOne_apply,
    triangularBasisTwo_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  linear_combination ((b : ℝ) ^ 2 / 4) * hsq3

/-- Every nonzero vector in `triangularLattice` has Euclidean norm at least `1`. -/
theorem one_le_norm_of_mem_triangularLattice {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ triangularLattice) (hne : v ≠ 0) : 1 ≤ ‖v‖ := by
  rcases hv with ⟨a, b, rfl⟩
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0
    apply hne
    simp [h0.1, h0.2]
  have hquad_int : (1 : ℤ) ≤ a ^ 2 + a * b + b ^ 2 := by
    have hsum : 2 * (a ^ 2 + a * b + b ^ 2) = a ^ 2 + b ^ 2 + (a + b) ^ 2 := by ring
    rcases hab with ha | hb
    · have ha1 : 1 ≤ |a| := Int.one_le_abs ha
      nlinarith [sq_abs a, sq_nonneg b, sq_nonneg (a + b)]
    · have hb1 : 1 ≤ |b| := Int.one_le_abs hb
      nlinarith [sq_nonneg a, sq_abs b, sq_nonneg (a + b)]
  have hquad_real : (1 : ℝ) ≤ ‖a • triangularBasisOne + b • triangularBasisTwo‖ ^ 2 := by
    rw [norm_sq_zsmul_triangularBasis]
    exact_mod_cast hquad_int
  nlinarith [norm_nonneg (a • triangularBasisOne + b • triangularBasisTwo)]

/-- Every vertex of the unit regular hexagon `Polygon.regular 6 0 1 0` lies in
`triangularLattice`. -/
theorem regular_six_unit_mem_triangularLattice (k : Fin 6) :
    Polygon.regular 6 0 1 0 k ∈ triangularLattice := by
  have hang6 : (2 * Real.pi * (k : ℕ) / (6 : ℕ) : ℝ) = (k : ℕ) * (Real.pi / 3) := by
    push_cast; ring
  have hv (a b : ℤ) :
      Real.cos ((k : ℕ) * (Real.pi / 3)) = (a : ℝ) + (b : ℝ) * (1 / 2) ∧
        Real.sin ((k : ℕ) * (Real.pi / 3)) = (b : ℝ) * (Real.sqrt 3 / 2) →
      Polygon.regular 6 0 1 0 k = a • triangularBasisOne + b • triangularBasisTwo := by
    rintro ⟨hc, hs⟩
    ext r
    rw [Polygon.regular_apply, hang6]
    fin_cases r
    · simp [hc]
    · simp [hs]
  rw [mem_triangularLattice_iff]
  fin_cases k
  · refine ⟨1, 0, hv 1 0 ?_⟩
    change Real.cos ((0 : ℕ) * (Real.pi / 3)) = _ ∧ Real.sin ((0 : ℕ) * (Real.pi / 3)) = _
    simp
  · refine ⟨0, 1, hv 0 1 ?_⟩
    change Real.cos ((1 : ℕ) * (Real.pi / 3)) = _ ∧ Real.sin ((1 : ℕ) * (Real.pi / 3)) = _
    simp [Real.cos_pi_div_three, Real.sin_pi_div_three]
  · refine ⟨-1, 1, hv (-1) 1 ?_⟩
    change Real.cos ((2 : ℕ) * (Real.pi / 3)) = _ ∧ Real.sin ((2 : ℕ) * (Real.pi / 3)) = _
    rw [show ((2 : ℕ) * (Real.pi / 3) : ℝ) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    norm_num
  · refine ⟨-1, 0, hv (-1) 0 ?_⟩
    change Real.cos ((3 : ℕ) * (Real.pi / 3)) = _ ∧ Real.sin ((3 : ℕ) * (Real.pi / 3)) = _
    rw [show ((3 : ℕ) * (Real.pi / 3) : ℝ) = Real.pi by push_cast; ring,
      Real.cos_pi, Real.sin_pi]
    norm_num
  · refine ⟨0, -1, hv 0 (-1) ?_⟩
    change Real.cos ((4 : ℕ) * (Real.pi / 3)) = _ ∧ Real.sin ((4 : ℕ) * (Real.pi / 3)) = _
    rw [show ((4 : ℕ) * (Real.pi / 3) : ℝ) = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    norm_num
  · refine ⟨1, -1, hv 1 (-1) ?_⟩
    change Real.cos ((5 : ℕ) * (Real.pi / 3)) = _ ∧ Real.sin ((5 : ℕ) * (Real.pi / 3)) = _
    rw [show ((5 : ℕ) * (Real.pi / 3) : ℝ) = 2 * Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    constructor <;> ring

/-- Adjacent vertices `0` and `1` of `Polygon.regular 6 0 1 0` are distinct and at distance `1`. -/
theorem dist_regular_six_unit_zero_one :
    Polygon.regular 6 0 1 0 0 ≠ Polygon.regular 6 0 1 0 1 ∧
      dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 1) = 1 := by
  have hrot : finRotate 6 0 = 1 := by decide
  have hd : dist (Polygon.regular 6 0 1 0 0) (Polygon.regular 6 0 1 0 1) = 1 := by
    rw [← hrot, ← Polygon.edgeLength_def,
      Polygon.edgeLength_regular (by omega) 0 zero_le_one 0 0,
      show (Real.pi / (6 : ℕ) : ℝ) = Real.pi / 6 by norm_num, Real.sin_pi_div_six]
    norm_num
  exact ⟨fun h ↦ by rw [h, dist_self] at hd; norm_num at hd, hd⟩

/-- Every nondegenerate regular hexagon in `EuclideanSpace ℝ (Fin 2)` is `IsSimilar` to
`Polygon.regular 6 0 1 0`. -/
theorem isSimilar_regular_six_unit_of_isRegular
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    IsSimilar (Polygon.regular 6 0 1 0).vertices C.vertices :=
  isSimilar_regular_unit_of_isRegular (by omega) hC hnd

/-- No nondegenerate regular hexagon in `EuclideanSpace ℝ (Fin 2)` can reach a strictly larger
similar configuration via legal jumps. -/
theorem not_exists_reachable_isLargerSimilar_of_isRegular_six
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    ¬∃ Q : Fin 6 → EuclideanSpace ℝ (Fin 2),
      Reachable C.vertices Q ∧ IsLargerSimilar C.vertices Q :=
  not_exists_reachable_isLargerSimilar_of_mem_addSubgroup_min_norm zero_lt_one
    (fun _ hv hne ↦ one_le_norm_of_mem_triangularLattice hv hne)
    regular_six_unit_mem_triangularLattice
    ⟨0, 1, dist_regular_six_unit_zero_one⟩
    (isSimilar_regular_six_unit_of_isRegular hC hnd)

/-! ### Complete classification for regular $N$-gons ($N \ge 3$) -/

/-- Sharp complete classification for regular $N$-gons ($N \ge 3$): the vertices of a
nondegenerate regular $N$-gon in `EuclideanSpace ℝ (Fin 2)` can reach a strictly larger similar
configuration via legal jumps if and only if $N \ne 3$, $N \ne 4$, and $N \ne 6$. -/
theorem exists_reachable_isLargerSimilar_of_isRegular_iff {N : ℕ} (hN : 3 ≤ N)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    (∃ Q : Fin N → EuclideanSpace ℝ (Fin 2),
      Reachable C.vertices Q ∧ IsLargerSimilar C.vertices Q) ↔
      N ≠ 3 ∧ N ≠ 4 ∧ N ≠ 6 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact not_exists_reachable_isLargerSimilar_of_isRegular_three hC hnd h
    · rintro rfl
      exact not_exists_reachable_isLargerSimilar_of_isRegular_four hC hnd h
    · rintro rfl
      exact not_exists_reachable_isLargerSimilar_of_isRegular_six hC hnd h
  · rintro ⟨hN3, hN4, hN6⟩
    exact exists_reachable_isLargerSimilar_of_isRegular hN hN3 hN4 hN6 hC hnd

/-- Labeled counterpart of the complete regular $N$-gon classification ($N \ge 3$): reaching a
strictly larger labeled similar configuration is possible if and only if
$N \notin \{3, 4, 6\}$. -/
theorem exists_reachable_isLargerLabeledSimilar_of_isRegular_iff {N : ℕ} (hN : 3 ≤ N)
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    (∃ Q : Fin N → EuclideanSpace ℝ (Fin 2),
      Reachable C.vertices Q ∧ IsLargerLabeledSimilar C.vertices Q) ↔
      N ≠ 3 ∧ N ≠ 4 ∧ N ≠ 6 := by
  constructor
  · rintro ⟨Q, hReach, hSim⟩
    exact (exists_reachable_isLargerSimilar_of_isRegular_iff hN hC hnd).mp
      ⟨Q, hReach, hSim.isLargerSimilar⟩
  · rintro ⟨hN3, hN4, hN6⟩
    exact exists_reachable_isLargerLabeledSimilar_of_isRegular hN hN3 hN4 hN6 hC hnd

/-! ### Explicit 14-jump homothety sequence for the regular pentagon -/

/-- Explicit 14-jump sequence for a regular pentagon (`Fin 5`), keeping piece `0` stationary and
enlarging the pentagon about vertex `0` by the factor $\sqrt{5} + 2$. -/
def pentagonShortMoves : List (Fin 5 × Fin 5) :=
  [(4, 0), (4, 3), (2, 0), (3, 2), (4, 1), (1, 2), (1, 3),
   (3, 1), (2, 3), (1, 3), (3, 0), (2, 4), (1, 4), (4, 0)]

/-- Definitional expansion of `pentagonShortMoves`. -/
theorem pentagonShortMoves_def :
    pentagonShortMoves =
      [(4, 0), (4, 3), (2, 0), (3, 2), (4, 1), (1, 2), (1, 3),
       (3, 1), (2, 3), (1, 3), (3, 0), (2, 4), (1, 4), (4, 0)] := by rfl

/-- The move sequence `pentagonShortMoves` consists of exactly `14` jumps. -/
@[simp]
theorem length_pentagonShortMoves : pentagonShortMoves.length = 14 := by rfl

/-- Every move in `pentagonShortMoves` is a legal jump (`m.1 ≠ m.2`). -/
theorem isLegalMoveList_pentagonShortMoves : IsLegalMoveList pentagonShortMoves := by
  rw [isLegalMoveList_iff]
  decide

private def pentagonShortStationaryMoves : List (Fin 4 × Fin 5) :=
  [(3, 0), (3, 3), (1, 0), (2, 2), (3, 1), (0, 2), (0, 3),
   (2, 1), (1, 3), (0, 3), (2, 0), (1, 4), (0, 4), (3, 0)]

private lemma map_succ_pentagonShortStationaryMoves :
    (pentagonShortStationaryMoves.map fun m ↦ (m.1.succ, m.2)) = pentagonShortMoves := by
  decide

private lemma legal_pentagonShortStationaryMoves :
    ∀ m ∈ pentagonShortStationaryMoves, m.1.succ ≠ m.2 := by
  decide

/-- The $4 \times 4$ integer matrix product of the 14 elementary involutions corresponding to
`pentagonShortMoves`. -/
def pentagonShortMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  (pentagonShortStationaryMoves.map fun m ↦ elementaryInvolution m.1 m.2).prod

/-- Definitional expansion of `pentagonShortMatrix` as a product of 14 elementary involutions. -/
theorem pentagonShortMatrix_def :
    pentagonShortMatrix =
      (([(3, 0), (3, 3), (1, 0), (2, 2), (3, 1), (0, 2), (0, 3),
         (2, 1), (1, 3), (0, 3), (2, 0), (1, 4), (0, 4), (3, 0)] : List (Fin 4 × Fin 5)).map
        fun m ↦ elementaryInvolution m.1 m.2).prod := by rfl

private lemma execMoves_map_succ_configOfMatrix {d n : ℕ}
    (moves : List (Fin n × Fin (n + 1))) (hmoves : ∀ m ∈ moves, m.1.succ ≠ m.2)
    (P : Matrix (Fin d) (Fin n) ℝ) :
    execMoves (moves.map fun m ↦ (m.1.succ, m.2)) (configOfMatrix P) =
      configOfMatrix
        (P * (moves.map fun m ↦ elementaryInvolution m.1 m.2).prod.map (Int.castRingHom ℝ)) := by
  induction moves generalizing P with
  | nil =>
    have h1 : ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)) = 1 := by
      ext r c; simp [Matrix.one_apply]
    rw [List.map_nil, execMoves_nil, List.map_nil, List.prod_nil, h1, Matrix.mul_one]
  | cons m rest ih =>
    have hm : m.1.succ ≠ m.2 := hmoves m List.mem_cons_self
    have hrest : ∀ m' ∈ rest, m'.1.succ ≠ m'.2 :=
      fun m' hm' ↦ hmoves m' (List.mem_cons_of_mem m hm')
    rw [List.map_cons, execMoves_cons, jumpMove_succ_configOfMatrix P hm, ih hrest,
      List.map_cons, List.prod_cons]
    congr 1
    change _ = P * RingHom.mapMatrix (Int.castRingHom ℝ)
      (elementaryInvolution m.1 m.2 * (rest.map fun m' ↦ elementaryInvolution m'.1 m'.2).prod)
    rw [map_mul, Matrix.mul_assoc]
    rfl

/-- Executing `pentagonShortMoves` on `configOfMatrix P` multiplies `P` on the right by
`pentagonShortMatrix`. -/
theorem execMoves_pentagonShortMoves_configOfMatrix {d : ℕ} (P : Matrix (Fin d) (Fin 4) ℝ) :
    execMoves pentagonShortMoves (configOfMatrix P) =
      configOfMatrix (P * pentagonShortMatrix.map (Int.castRingHom ℝ)) := by
  rw [← map_succ_pentagonShortStationaryMoves,
    execMoves_map_succ_configOfMatrix _ legal_pentagonShortStationaryMoves]
  rfl

private lemma elementaryInvolution_mul_apply {n : ℕ} (i : Fin n) (j : Fin (n + 1))
    (B : Matrix (Fin n) (Fin n) ℤ) (r c : Fin n) :
    (elementaryInvolution i j * B) r c =
      if r = i then (if j = i.succ then 2 * B i c else -B i c)
      else if j = r.succ then B r c + 2 * B i c
      else B r c := by
  rw [Matrix.mul_apply]
  by_cases hri : r = i
  · subst hri
    rw [Finset.sum_eq_single r]
    · simp [elementaryInvolution_apply]
    · intro l _ hlr
      simp [elementaryInvolution_apply, hlr, hlr.symm]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  · by_cases hjr : j = r.succ
    · have huniv : (Finset.univ : Finset (Fin n)) =
          insert r (insert i ((Finset.univ.erase i).erase r)) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]; tauto
      rw [huniv, Finset.sum_insert (by simp [hri]), Finset.sum_insert (by simp)]
      have hrest : ∑ l ∈ (Finset.univ.erase i).erase r,
          elementaryInvolution i j r l * B l c = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
          simp [elementaryInvolution_apply, hl.2, Ne.symm hl.1]
      rw [hrest, add_zero]
      simp only [elementaryInvolution_apply, hri, hjr, ↓reduceIte]
      ring
    · rw [Finset.sum_eq_single r]
      · simp [elementaryInvolution_apply, hri, hjr]
      · intro l _ hlr
        by_cases hli : l = i
        · subst hli
          rw [elementaryInvolution_apply, ite_eq_left rfl, ite_eq_right hjr, ite_eq_right hri,
            zero_mul]
        · simp [elementaryInvolution_apply, hli, hlr.symm]
      · exact fun h ↦ absurd (Finset.mem_univ r) h

private def targetPentagonMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => 1  | 0, 1 => 0  | 0, 2 => -2 | 0, 3 => -2
    | 1, 0 => 2  | 1, 1 => 3  | 1, 2 => 2  | 1, 3 => 0
    | 2, 0 => 0  | 2, 1 => 2  | 2, 2 => 3  | 2, 3 => 2
    | _, 0 => -2 | _, 1 => -2 | _, 2 => 0  | _, _ => 1

private lemma pentagonShortMatrix_eq_targetPentagonMatrix :
    pentagonShortMatrix = targetPentagonMatrix := by
  ext k l
  rw [pentagonShortMatrix_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    elementaryInvolution_mul_apply, Matrix.one_apply, targetPentagonMatrix, Matrix.of_apply]
  fin_cases k <;> fin_cases l <;> simp

private lemma targetPentagonMatrix_eq_companion_poly :
    targetPentagonMatrix =
      1 - 2 • (polygonCompanion 4) ^ 2 - 2 • (polygonCompanion 4) ^ 3 := by
  rw [two_smul, two_smul]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [targetPentagonMatrix, Matrix.mul_apply, Fin.sum_univ_four, pow_succ, pow_zero,
      polygonCompanion_apply]

/-- Companion-polynomial identity $A_{14} = I - 2 M^2 - 2 M^3$ for `pentagonShortMatrix`. -/
theorem pentagonShortMatrix_eq_companion_poly :
    pentagonShortMatrix =
      1 - 2 • (polygonCompanion 4) ^ 2 - 2 • (polygonCompanion 4) ^ 3 :=
  pentagonShortMatrix_eq_targetPentagonMatrix.trans targetPentagonMatrix_eq_companion_poly

private lemma planarRotationMatrix_pentagon_poly :
    1 - (2 : ℝ) • (planarRotationMatrix (2 * Real.pi / 5)) ^ 2 -
        (2 : ℝ) • (planarRotationMatrix (2 * Real.pi / 5)) ^ 3 =
      (Real.sqrt 5 + 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hpow2 : (planarRotationMatrix (2 * Real.pi / 5)) ^ 2 =
      planarRotationMatrix (Real.pi - Real.pi / 5) := by
    rw [sq, ← planarRotationMatrix_add]
    congr 1
    ring
  have hpow3 : (planarRotationMatrix (2 * Real.pi / 5)) ^ 3 =
      planarRotationMatrix (Real.pi / 5 + Real.pi) := by
    rw [pow_succ, hpow2, ← planarRotationMatrix_add]
    congr 1
    ring
  rw [hpow2, hpow3]
  ext r c
  fin_cases r <;> fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, smul_eq_mul, planarRotationMatrix_zero_zero, Real.cos_pi_sub,
      Real.cos_add_pi, Real.cos_pi_div_five]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.sub_apply,
      Matrix.one_apply_ne zero_ne_one, Matrix.smul_apply, smul_eq_mul,
      planarRotationMatrix_zero_one, Real.sin_pi_sub, Real.sin_add_pi]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.sub_apply,
      Matrix.one_apply_ne one_ne_zero, Matrix.smul_apply, smul_eq_mul,
      planarRotationMatrix_one_zero, Real.sin_pi_sub, Real.sin_add_pi]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, smul_eq_mul, planarRotationMatrix_one_one, Real.cos_pi_sub,
      Real.cos_add_pi, Real.cos_pi_div_five]
    ring

private lemma originShiftedPolygonMatrix_mul_pentagonShortMatrix_of_isPosRegular
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hC : C.IsPosRegular EuclideanGeometry.stdPlaneOrientation) :
    originShiftedPolygonMatrix C * pentagonShortMatrix.map (Int.castRingHom ℝ) =
      (Real.sqrt 5 + 2) • originShiftedPolygonMatrix C := by
  let f : Polynomial ℤ :=
    1 - (Polynomial.X ^ 2 + Polynomial.X ^ 2) - (Polynomial.X ^ 3 + Polynomial.X ^ 3)
  have hf_comp : Polynomial.aeval (polygonCompanion 4) f = pentagonShortMatrix := by
    rw [pentagonShortMatrix_eq_companion_poly, two_smul, two_smul]
    simp only [f, map_sub, map_add, map_one, map_pow, Polynomial.aeval_X]
  have hf_rot : Polynomial.aeval (planarRotationMatrix (2 * Real.pi / 5))
      (f.map (algebraMap ℤ ℝ)) =
      (Real.sqrt 5 + 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← planarRotationMatrix_pentagon_poly, two_smul, two_smul]
    simp only [f, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow,
      Polynomial.map_X, map_sub, map_add, map_one, map_pow, Polynomial.aeval_X]
  have hinter := originShiftedPolygonMatrix_mul_aeval_polygonCompanion hC f
  rw [hf_comp] at hinter
  have h5 : (2 * Real.pi / ((4 : ℕ) + 1) : ℝ) = 2 * Real.pi / 5 := by norm_num
  rw [h5, hf_rot, Matrix.smul_mul, Matrix.one_mul] at hinter
  exact hinter

private lemma originShiftedPolygonMatrix_mul_pentagonShortMatrix_of_isRegular
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation) :
    originShiftedPolygonMatrix C * pentagonShortMatrix.map (Int.castRingHom ℝ) =
      (Real.sqrt 5 + 2) • originShiftedPolygonMatrix C := by
  rcases Polygon.isRegular_iff.mp hC with hpos | hrev
  · exact originShiftedPolygonMatrix_mul_pentagonShortMatrix_of_isPosRegular hpos
  · let Q : Matrix (Fin 4) (Fin 4) ℤ := (1 : Matrix (Fin 4) (Fin 4) ℤ).submatrix id Fin.rev
    have hQ_sq : Q * Q = 1 := by
      ext k l; fin_cases k <;> fin_cases l <;> decide
    have hQ_comm : Q * pentagonShortMatrix = pentagonShortMatrix * Q := by
      rw [pentagonShortMatrix_eq_targetPentagonMatrix]
      ext k l; fin_cases k <;> fin_cases l <;> decide
    have hCrev : originShiftedPolygonMatrix C.reverse =
        originShiftedPolygonMatrix C * Q.map (Int.castRingHom ℝ) := by
      ext r j
      rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
      · have hneg : (-j.succ : Fin 5) = j.rev.succ := by fin_cases j <;> decide
        have hone : Q j.rev j = 1 := by fin_cases j <;> decide
        simp [Polygon.reverse_apply, hneg, hone]
      · intro k _ hne
        have hzero : Q k j = 0 := by
          fin_cases j <;> fin_cases k <;> first | exact absurd rfl hne | decide
        simp [hzero]
      · exact fun hj ↦ absurd (Finset.mem_univ _) hj
    have hpos_rev := originShiftedPolygonMatrix_mul_pentagonShortMatrix_of_isPosRegular hrev
    rw [hCrev] at hpos_rev
    have hQℝ_sq : Q.map (Int.castRingHom ℝ) * Q.map (Int.castRingHom ℝ) = 1 := by
      have hm : (Q * Q).map (Int.castRingHom ℝ) =
          (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.castRingHom ℝ) :=
        congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.castRingHom ℝ)) hQ_sq
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hm
    have hcommℝ :
        Q.map (Int.castRingHom ℝ) * pentagonShortMatrix.map (Int.castRingHom ℝ) =
          pentagonShortMatrix.map (Int.castRingHom ℝ) * Q.map (Int.castRingHom ℝ) := by
      have hm := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.castRingHom ℝ)) hQ_comm
      rwa [Matrix.map_mul, Matrix.map_mul] at hm
    calc
      originShiftedPolygonMatrix C * pentagonShortMatrix.map (Int.castRingHom ℝ)
        = originShiftedPolygonMatrix C *
            (Q.map (Int.castRingHom ℝ) * Q.map (Int.castRingHom ℝ)) *
            pentagonShortMatrix.map (Int.castRingHom ℝ) := by
            rw [hQℝ_sq, Matrix.mul_one]
      _ = originShiftedPolygonMatrix C * Q.map (Int.castRingHom ℝ) *
            (Q.map (Int.castRingHom ℝ) * pentagonShortMatrix.map (Int.castRingHom ℝ)) := by
            simp only [Matrix.mul_assoc]
      _ = (originShiftedPolygonMatrix C * Q.map (Int.castRingHom ℝ) *
            pentagonShortMatrix.map (Int.castRingHom ℝ)) * Q.map (Int.castRingHom ℝ) := by
            rw [hcommℝ]
            simp only [Matrix.mul_assoc]
      _ = ((Real.sqrt 5 + 2) •
            (originShiftedPolygonMatrix C * Q.map (Int.castRingHom ℝ))) *
            Q.map (Int.castRingHom ℝ) := by
            rw [hpos_rev]
      _ = (Real.sqrt 5 + 2) •
            (originShiftedPolygonMatrix C *
              (Q.map (Int.castRingHom ℝ) * Q.map (Int.castRingHom ℝ))) := by
            simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (Real.sqrt 5 + 2) • originShiftedPolygonMatrix C := by
            rw [hQℝ_sq, Matrix.mul_one]

/-- Executing the 14-jump sequence `pentagonShortMoves` on any regular pentagon `C` (of either
orientation) applies the pure homothety centered at `C 0` of ratio $\sqrt{5} + 2$. -/
theorem execMoves_pentagonShortMoves_eq_homothety
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation) :
    ∀ k : Fin 5,
      execMoves pentagonShortMoves C.vertices k =
        C 0 + (Real.sqrt 5 + 2) • (C k - C 0) := by
  intro k
  have htr : execMoves pentagonShortMoves C.vertices =
      translateConfig (C 0)
        (execMoves pentagonShortMoves
          (configOfMatrix (originShiftedMatrix C.vertices))) := by
    have h0 := execMoves_translateConfig pentagonShortMoves (C 0)
      (configOfMatrix (originShiftedMatrix C.vertices))
    rwa [translateConfig_originShiftedMatrix] at h0
  rw [htr, ← originShiftedPolygonMatrix_eq_originShiftedMatrix,
    execMoves_pentagonShortMoves_configOfMatrix,
    originShiftedPolygonMatrix_mul_pentagonShortMatrix_of_isRegular hC,
    translateConfig_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp
  · ext r
    simp only [configOfMatrix_succ_apply, Matrix.smul_apply, smul_eq_mul,
      originShiftedPolygonMatrix_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    ring

/-- Executing `pentagonShortMoves` on any regular pentagon `C` produces a regular pentagon whose
perimeter equals $(\sqrt{5} + 2)$ times the perimeter of `C`. -/
theorem perimeter_execMoves_pentagonShortMoves
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation) :
    (Polygon.mk (execMoves pentagonShortMoves C.vertices)).IsRegular
        EuclideanGeometry.stdPlaneOrientation ∧
      (Polygon.mk (execMoves pentagonShortMoves C.vertices)).perimeter =
        (Real.sqrt 5 + 2) * C.perimeter := by
  have hr0 : 0 ≤ Real.sqrt 5 + 2 := by positivity
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Matrix.orthogonalGroup (Fin 2) ℝ).one_mem
  let u : EuclideanSpace ℝ (Fin 2) := C 0 - (Real.sqrt 5 + 2) • C 0
  have hform : ∀ k : Fin 5,
      (Polygon.mk (execMoves pentagonShortMoves C.vertices)) k =
        (Real.sqrt 5 + 2) • orthogonalMulVec 1 (C k) + u := fun k ↦ by
    change execMoves pentagonShortMoves C.vertices k = _
    rw [execMoves_pentagonShortMoves_eq_homothety hC k, orthogonalMulVec_one, smul_sub]
    dsimp [u]
    abel
  exact ⟨isRegular_of_smul_orthogonalMulVec_add hC hr0 hS u hform,
    perimeter_eq_mul_of_smul_orthogonalMulVec_add hr0 hS u hform⟩

/-- Every nondegenerate regular pentagon reaches a strictly larger labeled similar configuration of
scale $\sqrt{5} + 2$ in at most `14` legal jumps via `pentagonShortMoves`. -/
theorem reachableWithin_fourteen_pentagon_sqrt_five_add_two
    {C : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hC : C.IsRegular EuclideanGeometry.stdPlaneOrientation)
    (hnd : C.HasNondegenerateEdges) :
    ReachableWithin 14 C.vertices (execMoves pentagonShortMoves C.vertices) ∧
      IsLargerLabeledSimilar C.vertices (execMoves pentagonShortMoves C.vertices) := by
  refine ⟨reachableWithin_iff.mpr ⟨pentagonShortMoves, isLegalMoveList_pentagonShortMoves,
    by simp, rfl⟩, isLargerLabeledSimilar_iff_pos_scale.mpr ⟨⟨0, finRotate 5 0, hnd 0⟩,
      Real.sqrt 5 + 2, 1, C 0 - (Real.sqrt 5 + 2) • C 0, ?_,
      (Matrix.orthogonalGroup (Fin 2) ℝ).one_mem, fun k ↦ ?_⟩⟩
  · linarith [Real.sqrt_nonneg 5]
  · rw [execMoves_pentagonShortMoves_eq_homothety hC k, orthogonalMulVec_one, smul_sub]
    abel

/-! ### Joint non-vacuity benchmark across canonical regular $N$-gons -/

/-- Joint non-vacuity benchmark verifying all main hypotheses and conclusions simultaneously on
the canonical unit regular pentagon `Polygon.regular 5 0 1 0` and unit regular heptagon
`Polygon.regular 7 0 1 0`, alongside the sharp obstructions on $N = 3, 4, 6$. -/
theorem regular_pentagon_and_heptagon_reachability_benchmark :
    ((Polygon.regular 5 0 1 0).IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      (Polygon.regular 5 0 1 0).HasNondegenerateEdges ∧
      ReachableWithin 14 (Polygon.regular 5 0 1 0).vertices
        (execMoves pentagonShortMoves (Polygon.regular 5 0 1 0).vertices) ∧
      IsLargerLabeledSimilar (Polygon.regular 5 0 1 0).vertices
        (execMoves pentagonShortMoves (Polygon.regular 5 0 1 0).vertices)) ∧
    ((Polygon.regular 7 0 1 0).IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      (Polygon.regular 7 0 1 0).HasNondegenerateEdges ∧
      ∃ (Q : Fin 7 → EuclideanSpace ℝ (Fin 2))
        (C' : Polygon (EuclideanSpace ℝ (Fin 2)) 7),
        Reachable (Polygon.regular 7 0 1 0).vertices Q ∧
          C'.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
          (Polygon.regular 7 0 1 0).perimeter < C'.perimeter ∧
          Set.range Q = C'.vertexSet) ∧
    (¬∃ Q, Reachable (Polygon.regular 3 0 1 0).vertices Q ∧
        IsLargerSimilar (Polygon.regular 3 0 1 0).vertices Q) ∧
    (¬∃ Q, Reachable (Polygon.regular 4 0 1 0).vertices Q ∧
        IsLargerSimilar (Polygon.regular 4 0 1 0).vertices Q) ∧
    (¬∃ Q, Reachable (Polygon.regular 6 0 1 0).vertices Q ∧
        IsLargerSimilar (Polygon.regular 6 0 1 0).vertices Q) := by
  have hreg : ∀ N : ℕ, (Polygon.regular N 0 1 0).IsRegular
      EuclideanGeometry.stdPlaneOrientation :=
    fun N ↦ Polygon.isRegular_regular N 0 zero_le_one 0
  have hnd : ∀ {N : ℕ}, 3 ≤ N → (Polygon.regular N 0 1 0).HasNondegenerateEdges :=
    fun hN ↦ (Polygon.isStrictlyPosConvex_regular hN 0 zero_lt_one
      0).isWeaklyPosConvex.hasNondegenerateEdges
  exact ⟨⟨hreg 5, hnd (by omega),
      reachableWithin_fourteen_pentagon_sqrt_five_add_two (hreg 5) (hnd (by omega))⟩,
    ⟨hreg 7, hnd (by omega),
      exists_reachable_vertexSet_larger_regular_of_isRegular (by omega) (by omega) (by omega)
        (by omega) (hreg 7) (hnd (by omega))⟩,
    not_exists_reachable_isLargerSimilar_of_isRegular_three (hreg 3) (hnd (by omega)),
    not_exists_reachable_isLargerSimilar_of_isRegular_four (hreg 4) (hnd (by omega)),
    not_exists_reachable_isLargerSimilar_of_isRegular_six (hreg 6) (hnd (by omega))⟩

end Papers.arxiv_2211_03870
