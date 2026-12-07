module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paige Helms, "An Extremal Property of the Square Lattice", arXiv:2212.01929v2,
https://arxiv.org/abs/2212.01929. Original paper copyright (c) 2022 Paige Helms, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2212_01929.LatticeQuotient
public import Papers.arxiv_2212_01929.ShellSymmetry

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul

/-!
# Theorem 1 and Convex Function Growth Bounds (`arXiv:2212.01929`, Theorem 1 & Section 3.2.3)

Formalization of the main theorem (Theorem 1, eq. `(1)` and the
convex-function inequality) and Section 3.2.3 ("Convex Functions") from Paige Helms, *An Extremal
Property of the Square Lattice* (`arXiv:2212.01929`):

1. **Quadruple and shell distance lower bounds**: Using the `SO(2, ℝ)`-quotiented Iwasawa/QR
   factorization `g = K * U` from `LatticeQuotient.lean`, every quadruple of `π/2`-rotated
   square-lattice points at distance `r` from the deep hole `p = (1/2, 1/2)` satisfies a
   uniform-in-`r` Euclidean distance lower bound controlled by `quotLatticeDist g`, and a strict
   growth inequality for every `g ≠ 1`. Summing over `A_r` yields the linear-distance growth theorem
   with explicit constant `1 / 9` for `quotLatticeDist g ≤ 1`, for
   `so2QuotLatticeDist g ≤ 1 / √2`, and for `upperHalfBasisMatrix x y hy`, as well as a
   fixed-shell local lower bound in the unquotiented basis metric `latticeBasisDist g`.
2. **Convex function growth bounds (Section 3.2.3)**: For `quotLatticeDist g ≤ 1 / 4` (or
   `so2QuotLatticeDist g ≤ 1 / (4 * √2)`), every perturbed shell point stays at strictly positive
   distance from `p`. Combined with one-sided derivative / subgradient inequalities for monotone
   convex functions on `(0, ∞)`, this yields the convex-function inequality of Theorem 1 for right
   derivatives, left derivatives, and `deriv`, without requiring `C²` regularity or Taylor
   expansion.
3. **Joint non-vacuity witness**: An explicit realization on the minimal shell `r = 1 / √2`,
   `g = upperHalfBasisMatrix (1 / 10) 1 one_pos`, and `φ t = t ^ 2`.

## Main declarations

- **Shell-sum helpers**:
  - `Papers.arxiv_2212_01929.sum_squareShellFinset_dist`.
- **Linear distance bounds (Theorem 1, Part 1)**:
  - `Papers.arxiv_2212_01929.orbit_dist_sum_ge`,
    `Papers.arxiv_2212_01929.orbit_dist_sum_gt`,
    `Papers.arxiv_2212_01929.sum_perturbedShellFinset_dist_sub_ge`,
    `Papers.arxiv_2212_01929.theoremOne_linear`,
    `Papers.arxiv_2212_01929.theoremOne_linear_upperHalf`,
    `Papers.arxiv_2212_01929.theoremOne_linear_so2Quot`,
    `Papers.arxiv_2212_01929.strict_sum_perturbedShellFinset_dist`,
    `Papers.arxiv_2212_01929.theoremOne_linear_local_basisDist`.
- **Convex function bounds (Theorem 1, Part 2 & Section 3.2.3)**:
  - `Papers.arxiv_2212_01929.pos_dist_perturbedShellFinset_of_quotLatticeDist_le`,
    `Papers.arxiv_2212_01929.theoremOne_convex_rightDeriv`,
    `Papers.arxiv_2212_01929.theoremOne_convex_leftDeriv`,
    `Papers.arxiv_2212_01929.theoremOne_convex`,
    `Papers.arxiv_2212_01929.theoremOne_convex_upperHalf`,
    `Papers.arxiv_2212_01929.theoremOne_convex_so2Quot`,
    `Papers.arxiv_2212_01929.theoremOne_convex_local_basisDist`.
- **Non-vacuity witness**:
  - `Papers.arxiv_2212_01929.joint_nonvacuity_witness`.

## Source correspondence

- `main.tex`, Theorem 1 (`\label{theorem:theorem}`, eq. `(1)` and
  unnumbered display `(*)` on lines 161–170):
  - Linear Euclidean distance inequality — `theoremOne_linear`, `theoremOne_linear_upperHalf`,
    `theoremOne_linear_so2Quot`, `strict_sum_perturbedShellFinset_dist`,
    `theoremOne_linear_local_basisDist`.
  - Convex-function inequality — `theoremOne_convex_rightDeriv`, `theoremOne_convex_leftDeriv`,
    `theoremOne_convex`, `theoremOne_convex_upperHalf`, `theoremOne_convex_so2Quot`,
    `theoremOne_convex_local_basisDist`.
- `main.tex`, Section 3.2 ("Distance", lines 376–504) and
  Section 3.2.3 ("Convex Functions", lines 506–539):
  - Quadruple distance analysis and non-negative growth on monotone convex functions —
    `orbit_dist_sum_ge`, `orbit_dist_sum_gt`, `sum_perturbedShellFinset_dist_sub_ge`,
    `pos_dist_perturbedShellFinset_of_quotLatticeDist_le`, and the convex subgradient theorems.

## Formalization Notes

- In `main.tex`, Theorem 1 (eq. `(1)`, line 165, and the convex
  display on line 169) writes `≥` without an explicit positive constant, whereas Section 3 (lines
  263, 372, 534, 537) uses `\gtrsim` with an implicit positive constant `c > 0`. In fact, at
  `r = 1 / √2`, `y = 1`, and small `x ≠ 0`, the quadruple distance increase behaves like
  `(1 / √2) x² = (1 / 4) r |A_r| d(Δ, ℤ²)² < r |A_r| d(Δ, ℤ²)²`, so a constant `c < 1` is
  required even on the upper-half-plane chart.
- Moreover, Section 1.2.2/3.1 identifies lattices up to rotation (`SO(2, ℝ) \ SL(2, ℝ)`): for an
  unquotiented rotation `g = rotationMatrix θ`, `quotLatticeDist g = 0` while
  `latticeBasisDist g` is nonzero and the shell difference scales as `|A_r| / r` rather than
  `r |A_r|` as `r → ∞`. Accordingly, we formalize the uniform-in-`r` bounds with explicit constant
  `1 / 9` in terms of both `quotLatticeDist` and the exact `SO(2, ℝ)`-infimum quotient distance
  `so2QuotLatticeDist` (as well as `latticeBasisDist` on `upperHalfBasisMatrix`), the global
  strict inequality `orbit_dist_sum_gt` / `strict_sum_perturbedShellFinset_dist` for all
  `g ≠ 1`, the fixed-shell local `latticeBasisDist` bounds `theoremOne_linear_local_basisDist` /
  `theoremOne_convex_local_basisDist`, and the convex-function inequality via one-sided
  derivatives and subgradients without extra `C²` smoothness hypotheses on `φ`; see
  `Papers/arxiv_2212_01929/README.md` for details.
-/

@[expose] public section

namespace Papers.arxiv_2212_01929

open Matrix
open scoped MatrixGroups

noncomputable section

/-! ### 1. Shell-Sum Helpers -/

/-- Total distance to the deep hole over the unperturbed shell `A_r`. -/
theorem sum_squareShellFinset_dist (r : ℝ) :
    ∑ z ∈ squareShellFinset r, dist z deepHole = (squareShellFinset r).card * r := by
  have hcongr : ∑ z ∈ squareShellFinset r, dist z deepHole =
      ∑ _z ∈ squareShellFinset r, r := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    exact (mem_squareShell_iff.mp (mem_squareShellFinset_iff.mp hz)).2
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

private lemma sum_squareShellFinset_comp (r : ℝ) (φ : ℝ → ℝ) :
    ∑ z ∈ squareShellFinset r, φ (dist z deepHole) = (squareShellFinset r).card * φ r := by
  have hcongr : ∑ z ∈ squareShellFinset r, φ (dist z deepHole) =
      ∑ _z ∈ squareShellFinset r, φ r := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [(mem_squareShell_iff.mp (mem_squareShellFinset_iff.mp hz)).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

private lemma empty_shell_pert_eq (g : SL(2, ℝ)) {r : ℝ}
    (hne : ¬ (squareShellFinset r).Nonempty) :
    squareShellFinset r = ∅ ∧ perturbedShellFinset g r = ∅ := by
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  refine ⟨hne, ?_⟩
  rw [← Finset.card_eq_zero, card_perturbedShellFinset, hne, Finset.card_empty]

/-! ### 2. Matrix-Vector Action Helpers and Quadruple Orbit Identities -/

private def matMulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

@[simp]
private lemma matMulVec_apply_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    matMulVec M v 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
  simp [matMulVec, mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
private lemma matMulVec_apply_one (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    matMulVec M v 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
  simp [matMulVec, mulVec, dotProduct, Fin.sum_univ_two]

private lemma matMulVec_sub (M : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    matMulVec M (u - v) = matMulVec M u - matMulVec M v := by
  ext i; fin_cases i <;> simp <;> ring

private lemma matMulVec_neg (M : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    matMulVec M (-v) = -matMulVec M v := by
  ext i; fin_cases i <;> simp <;> ring

private lemma matMulVec_mul (M N : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    matMulVec (M * N) v = matMulVec M (matMulVec N v) := by
  ext i; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma matMulVec_one (v : EuclideanSpace ℝ (Fin 2)) : matMulVec 1 v = v := by
  ext i; fin_cases i <;> simp

private lemma matMulVec_squareLatticePoint (g : SL(2, ℝ)) (k l : ℤ) :
    matMulVec (g : Matrix (Fin 2) (Fin 2) ℝ) (squareLatticePoint k l) =
      latticePointOfMatrix g k l := by
  ext i; fin_cases i <;> simp

private lemma so2_mul_transpose {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : K * Kᵀ = 1 := by
  obtain ⟨hdiag, hoff, hnorm⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hK
  have hnorm' : K 0 0 ^ 2 + K 1 0 ^ 2 = 1 := by
    rw [hoff, neg_sq] at hnorm; exact hnorm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hdiag, hoff]
  · linear_combination hnorm'
  · ring
  · ring
  · linear_combination hnorm'

private lemma so2_transpose_mem_so2 {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    Kᵀ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  obtain ⟨hdiag, hoff, hnorm⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hK
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨by simpa using hdiag, by simp [hoff], by simpa [hoff] using hnorm⟩

private lemma so2_norm_matMulVec {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖matMulVec K v‖ = ‖v‖ :=
  so2_mul_norm_eq hK v

private lemma dist_latticePointOfMatrix_deepHole_iwasawa (g : SL(2, ℝ))
    (z : EuclideanSpace ℝ (Fin 2)) :
    dist (matMulVec (g : Matrix (Fin 2) (Fin 2) ℝ) z) deepHole =
      ‖matMulVec (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) :
          Matrix (Fin 2) (Fin 2) ℝ) (z - deepHole) +
        (matMulVec (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) :
            Matrix (Fin 2) (Fin 2) ℝ) deepHole -
          matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole)‖ := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := iwasawaRot g
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
  have hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := (iwasawaRot g).2
  have hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = K * U :=
    (iwasawaRot_mul_upperHalfBasisMatrix g).symm
  have hdeep : matMulVec K (matMulVec Kᵀ deepHole) = deepHole := by
    rw [← matMulVec_mul, so2_mul_transpose hK, matMulVec_one]
  rw [dist_eq_norm, hg, matMulVec_mul]
  conv_lhs => rw [← hdeep, ← matMulVec_sub]
  rw [so2_norm_matMulVec hK, matMulVec_sub]
  congr 1
  abel

private lemma orbit_offsets (k l : ℤ) :
    let q₁ := squareLatticePoint k l - deepHole
    let q₂ := squareLatticePoint (1 - l) k - deepHole
    squareLatticePoint (1 - k) (1 - l) - deepHole = -q₁ ∧
      squareLatticePoint l (1 - k) - deepHole = -q₂ := by
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp <;> ring

private lemma orbit_dist_sum_iwasawa_eq (g : SL(2, ℝ)) (k l : ℤ) :
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
    let v₁ := matMulVec U (squareLatticePoint k l - deepHole)
    let v₂ := matMulVec U (squareLatticePoint (1 - l) k - deepHole)
    let w := matMulVec U deepHole - matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole
    dist (latticePointOfMatrix g k l) deepHole +
        dist (latticePointOfMatrix g (1 - l) k) deepHole +
        dist (latticePointOfMatrix g (1 - k) (1 - l)) deepHole +
        dist (latticePointOfMatrix g l (1 - k)) deepHole =
      (‖v₁ + w‖ + ‖-v₁ + w‖) + (‖v₂ + w‖ + ‖-v₂ + w‖) := by
  intro U v₁ v₂ w
  obtain ⟨hq₂, hq₃⟩ := orbit_offsets k l
  have hd0 : dist (latticePointOfMatrix g k l) deepHole = ‖v₁ + w‖ := by
    rw [← matMulVec_squareLatticePoint]; exact dist_latticePointOfMatrix_deepHole_iwasawa g _
  have hd1 : dist (latticePointOfMatrix g (1 - l) k) deepHole = ‖v₂ + w‖ := by
    rw [← matMulVec_squareLatticePoint]; exact dist_latticePointOfMatrix_deepHole_iwasawa g _
  have hd2 : dist (latticePointOfMatrix g (1 - k) (1 - l)) deepHole = ‖-v₁ + w‖ := by
    rw [← matMulVec_squareLatticePoint, dist_latticePointOfMatrix_deepHole_iwasawa, hq₂,
      matMulVec_neg]
  have hd3 : dist (latticePointOfMatrix g l (1 - k)) deepHole = ‖-v₂ + w‖ := by
    rw [← matMulVec_squareLatticePoint, dist_latticePointOfMatrix_deepHole_iwasawa, hq₃,
      matMulVec_neg]
  rw [hd0, hd1, hd2, hd3]
  ring

private lemma norm_orbit_offset_one (k l : ℤ) :
    ‖squareLatticePoint (1 - l) k - deepHole‖ = ‖squareLatticePoint k l - deepHole‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, ← rotStep_squareLatticePoint, dist_rotStep_deepHole]

private lemma upperHalf_pair_norm_sq_sum (x y : ℝ) (hy : 0 < y) (k l : ℤ) :
    let U : Matrix (Fin 2) (Fin 2) ℝ := upperHalfBasisMatrix x y hy
    let q₁ := squareLatticePoint k l - deepHole
    let q₂ := squareLatticePoint (1 - l) k - deepHole
    let r := dist (squareLatticePoint k l) deepHole
    ‖matMulVec U q₁‖ ^ 2 + ‖matMulVec U q₂‖ ^ 2 = r ^ 2 * (2 + (x ^ 2 + (y - 1) ^ 2) / y) := by
  intro U q₁ q₂ r
  have hy_ne : y ≠ 0 := hy.ne'
  have hs_sq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two, dist_squareLatticePoint_deepHole_sq]
  simp only [matMulVec_apply_zero, matMulVec_apply_one, U, q₁, q₂,
    upperHalfBasisMatrix_apply_zero_zero, upperHalfBasisMatrix_apply_zero_one,
    upperHalfBasisMatrix_apply_one_zero, upperHalfBasisMatrix_apply_one_one,
    PiLp.sub_apply, squareLatticePoint_apply_zero, squareLatticePoint_apply_one,
    deepHole_apply_zero, deepHole_apply_one]
  have h1 : (((Real.sqrt y)⁻¹ * ((k : ℝ) - 1 / 2) +
        x * (Real.sqrt y)⁻¹ * ((l : ℝ) - 1 / 2)) ^ 2 +
      (0 * ((k : ℝ) - 1 / 2) + Real.sqrt y * ((l : ℝ) - 1 / 2)) ^ 2) +
      (((Real.sqrt y)⁻¹ * ((1 - l : ℤ) - 1 / 2) +
        x * (Real.sqrt y)⁻¹ * ((k : ℝ) - 1 / 2)) ^ 2 +
      (0 * ((1 - l : ℤ) - 1 / 2) + Real.sqrt y * ((k : ℝ) - 1 / 2)) ^ 2) =
      (((k : ℝ) - 1 / 2) ^ 2 + ((l : ℝ) - 1 / 2) ^ 2) *
        ((1 + x ^ 2) * ((Real.sqrt y) ^ 2)⁻¹ + (Real.sqrt y) ^ 2) := by
    push_cast; ring
  rw [h1, hs_sq]
  field_simp
  ring

private lemma upperHalf_pair_norm_mul_ge (x y : ℝ) (hy : 0 < y) (k l : ℤ) :
    let U : Matrix (Fin 2) (Fin 2) ℝ := upperHalfBasisMatrix x y hy
    let q₁ := squareLatticePoint k l - deepHole
    let q₂ := squareLatticePoint (1 - l) k - deepHole
    let r := dist (squareLatticePoint k l) deepHole
    r ^ 2 ≤ ‖matMulVec U q₁‖ * ‖matMulVec U q₂‖ := by
  intro U q₁ q₂ r
  set v₁ := matMulVec U q₁
  set v₂ := matMulVec U q₂
  have hdet_eq : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = r ^ 2 := by
    have hs_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    rw [dist_squareLatticePoint_deepHole_sq]
    simp only [v₁, v₂, matMulVec_apply_zero, matMulVec_apply_one, U, q₁, q₂,
      upperHalfBasisMatrix_apply_zero_zero, upperHalfBasisMatrix_apply_zero_one,
      upperHalfBasisMatrix_apply_one_zero, upperHalfBasisMatrix_apply_one_one,
      PiLp.sub_apply, squareLatticePoint_apply_zero, squareLatticePoint_apply_one,
      deepHole_apply_zero, deepHole_apply_one]
    push_cast
    field_simp
    ring
  have hlag : ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 =
      (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1) ^ 2 + (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  have hsq : (r ^ 2) ^ 2 ≤ (‖v₁‖ * ‖v₂‖) ^ 2 := by
    rw [mul_pow, hlag, hdet_eq]
    linarith [sq_nonneg (v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private lemma two_mul_upperHalf_pair_sum_ge (g : SL(2, ℝ)) (k l : ℤ) :
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
    let q₁ := squareLatticePoint k l - deepHole
    let q₂ := squareLatticePoint (1 - l) k - deepHole
    let r := dist (squareLatticePoint k l) deepHole
    2 * r * Real.sqrt (4 + quotLatticeDist g ^ 2) ≤
      2 * (‖matMulVec U q₁‖ + ‖matMulVec U q₂‖) := by
  intro U q₁ q₂ r
  set v₁ := matMulVec U q₁
  set v₂ := matMulVec U q₂
  have hx := upperHalf_pair_norm_sq_sum (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) k l
  have hmul := upperHalf_pair_norm_mul_ge (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) k l
  have hqd : quotLatticeDist g ^ 2 ≤
      (iwasawaX g ^ 2 + (iwasawaY g - 1) ^ 2) / iwasawaY g := by
    rw [quotLatticeDist_def]
    exact latticeBasisDist_upperHalfBasisMatrix_sq_le _ _ (iwasawaY_pos g)
  have hsum_sq : (r * Real.sqrt (4 + quotLatticeDist g ^ 2)) ^ 2 ≤ (‖v₁‖ + ‖v₂‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : r ^ 2 * (4 + quotLatticeDist g ^ 2) ≤
        r ^ 2 * (2 + (iwasawaX g ^ 2 + (iwasawaY g - 1) ^ 2) / iwasawaY g) + 2 * r ^ 2 := by
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith [hqd]
    have h2 : (‖v₁‖ + ‖v₂‖) ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + 2 * (‖v₁‖ * ‖v₂‖) := by ring
    nlinarith [hx, hmul]
  have hle : r * Real.sqrt (4 + quotLatticeDist g ^ 2) ≤ ‖v₁‖ + ‖v₂‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsum_sq
  linarith

private lemma pair_triangle_ge (v w : EuclideanSpace ℝ (Fin 2)) :
    2 * ‖v‖ ≤ ‖v + w‖ + ‖-v + w‖ := by
  have hneg : ‖-v + w‖ = ‖v - w‖ := by
    rw [show -v + w = -(v - w) by abel, norm_neg]
  rw [hneg]
  have h2 : 2 * ‖v‖ = ‖(v + w) + (v - w)‖ := by
    rw [show (v + w) + (v - w) = (2 : ℝ) • v by
      rw [two_smul]; abel, norm_smul, Real.norm_ofNat]
  rw [h2]
  exact norm_add_le (v + w) (v - w)

/-! ### 3. Core Quadruple & Shell Euclidean Distance Lower Bounds (Theorem 1, Part 1) -/

/-- Lower bound on the sum of distances to `p` along a `π/2`-rotation quadruple in `g ℤ²`,
uniform over all `g : SL(2, ℝ)` and `(k, l) : ℤ × ℤ`. -/
theorem orbit_dist_sum_ge (g : SL(2, ℝ)) (k l : ℤ) :
    let r := dist (squareLatticePoint k l) deepHole
    4 * r + 2 * r * (Real.sqrt (4 + quotLatticeDist g ^ 2) - 2) ≤
      dist (latticePointOfMatrix g k l) deepHole +
        dist (latticePointOfMatrix g (1 - l) k) deepHole +
        dist (latticePointOfMatrix g (1 - k) (1 - l)) deepHole +
        dist (latticePointOfMatrix g l (1 - k)) deepHole := by
  intro r
  rw [orbit_dist_sum_iwasawa_eq]
  refine le_trans ?_ (add_le_add (pair_triangle_ge _ _) (pair_triangle_ge _ _))
  have hpair := two_mul_upperHalf_pair_sum_ge g k l
  have hid : 4 * r + 2 * r * (Real.sqrt (4 + quotLatticeDist g ^ 2) - 2) =
      2 * r * Real.sqrt (4 + quotLatticeDist g ^ 2) := by ring
  rw [hid]
  linarith

private lemma pair_triangle_strict_of_sq_lt {v w : EuclideanSpace ℝ (Fin 2)}
    (hstrict : (v 0 * w 0 + v 1 * w 1) ^ 2 < ‖v‖ ^ 2 * ‖w‖ ^ 2) :
    2 * ‖v‖ < ‖v + w‖ + ‖-v + w‖ := by
  have hneg : ‖-v + w‖ = ‖v - w‖ := by
    rw [show -v + w = -(v - w) by abel, norm_neg]
  rw [hneg]
  set A := ‖v + w‖
  set B := ‖v - w‖
  have hA_sq : A ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 + 2 * (v 0 * w 0 + v 1 * w 1) := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.add_apply]; ring
  have hB_sq : B ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * (v 0 * w 0 + v 1 * w 1) := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]; ring
  have hAB_sq : (‖v‖ ^ 2 - ‖w‖ ^ 2) ^ 2 < (A * B) ^ 2 := by
    rw [mul_pow, hA_sq, hB_sq]; linarith
  have hAB_lt : ‖v‖ ^ 2 - ‖w‖ ^ 2 < A * B := by
    by_contra hle
    push Not at hle
    have hAB_nonneg : 0 ≤ A * B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq : (A * B) ^ 2 ≤ (‖v‖ ^ 2 - ‖w‖ ^ 2) ^ 2 := by nlinarith
    linarith
  have hsum_sq : (2 * ‖v‖) ^ 2 < (A + B) ^ 2 := by
    have hsum : (A + B) ^ 2 = A ^ 2 + B ^ 2 + 2 * (A * B) := by ring
    linarith
  by_contra hle
  push Not at hle
  have hsq : (A + B) ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (v + w), norm_nonneg (v - w)]
  linarith

private lemma so2_transpose_fix_deepHole_eq_one {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hfix : matMulVec Kᵀ deepHole = deepHole) : K = 1 := by
  obtain ⟨hdiag, hoff, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hK
  have h0 : K 0 0 * (1 / 2 : ℝ) + K 1 0 * (1 / 2 : ℝ) = 1 / 2 := by
    simpa [hoff] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hfix
  have h1 : K 0 1 * (1 / 2 : ℝ) + K 1 1 * (1 / 2 : ℝ) = 1 / 2 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hfix
  have hk00 : K 0 0 = 1 := by linarith
  have hk10 : K 1 0 = 0 := by linarith
  have hk01 : K 0 1 = 0 := by linarith
  have hk11 : K 1 1 = 1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hk00, hk10, hk01, hk11]

private lemma dist_squareLatticePoint_pos (k l : ℤ) :
    0 < dist (squareLatticePoint k l) deepHole :=
  pos_of_mem_squareShellCoords (kl := (k, l)) (mem_squareShellCoords_iff.mpr rfl)

/-- Strict growth of the quadruple distance sum for every non-identity `g : SL(2, ℝ)`. -/
theorem orbit_dist_sum_gt {g : SL(2, ℝ)} (hg : g ≠ 1) (k l : ℤ) :
    let r := dist (squareLatticePoint k l) deepHole
    4 * r <
      dist (latticePointOfMatrix g k l) deepHole +
        dist (latticePointOfMatrix g (1 - l) k) deepHole +
        dist (latticePointOfMatrix g (1 - k) (1 - l)) deepHole +
        dist (latticePointOfMatrix g l (1 - k)) deepHole := by
  intro r
  have hr_pos : 0 < r := dist_squareLatticePoint_pos k l
  by_cases hq : quotLatticeDist g = 0
  · obtain ⟨hx, hy⟩ := (quotLatticeDist_eq_zero_iff g).mp hq
    let K : Matrix (Fin 2) (Fin 2) ℝ := iwasawaRot g
    have hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := (iwasawaRot g).2
    have hU_one : upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx, hy]
    have hU_mat : (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) :
        Matrix (Fin 2) (Fin 2) ℝ) = 1 := congrArg Subtype.val hU_one
    have hgK : (g : Matrix (Fin 2) (Fin 2) ℝ) = K := by
      simpa [K, hU_mat] using (iwasawaRot_mul_upperHalfBasisMatrix g).symm
    have hK_ne : K ≠ 1 := by
      intro h1
      apply hg
      ext i j
      exact (congrFun (congrFun hgK i) j).trans (congrFun (congrFun h1 i) j)
    let q₁ := squareLatticePoint k l - deepHole
    let q₂ := squareLatticePoint (1 - l) k - deepHole
    let w := deepHole - matMulVec Kᵀ deepHole
    have hw_ne : w ≠ 0 := by
      intro hw0
      exact hK_ne (so2_transpose_fix_deepHole_eq_one hK (sub_eq_zero.mp hw0).symm)
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    rw [orbit_dist_sum_iwasawa_eq]
    simp only [hU_mat, matMulVec_one]
    have hq1_norm : ‖q₁‖ = r := (dist_eq_norm _ _).symm
    have hq2_norm : ‖q₂‖ = r := by rw [norm_orbit_offset_one, ← dist_eq_norm]
    have hdot_sum :
        (q₁ 0 * w 0 + q₁ 1 * w 1) ^ 2 + (q₂ 0 * w 0 + q₂ 1 * w 1) ^ 2 =
          r ^ 2 * ‖w‖ ^ 2 := by
      rw [dist_squareLatticePoint_deepHole_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [q₁, q₂, PiLp.sub_apply, squareLatticePoint_apply_zero,
        squareLatticePoint_apply_one, deepHole_apply_zero, deepHole_apply_one]
      push_cast; ring
    have hlt1_or_2 :
        (q₁ 0 * w 0 + q₁ 1 * w 1) ^ 2 < ‖q₁‖ ^ 2 * ‖w‖ ^ 2 ∨
          (q₂ 0 * w 0 + q₂ 1 * w 1) ^ 2 < ‖q₂‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [hq1_norm, hq2_norm]
      by_contra hno
      push Not at hno
      have hpos : 0 < r ^ 2 * ‖w‖ ^ 2 := mul_pos (sq_pos_of_pos hr_pos) hw_pos
      linarith [hno.1, hno.2, hdot_sum]
    have hp1_le := pair_triangle_ge q₁ w
    have hp2_le := pair_triangle_ge q₂ w
    rcases hlt1_or_2 with h1 | h2
    · have hp1_lt := pair_triangle_strict_of_sq_lt h1
      linarith [hq1_norm, hq2_norm]
    · have hp2_lt := pair_triangle_strict_of_sq_lt h2
      linarith [hq1_norm, hq2_norm]
  · have hq_pos : 0 < quotLatticeDist g :=
      lt_of_le_of_ne (quotLatticeDist_nonneg g) (Ne.symm hq)
    have hsq_gt : 2 < Real.sqrt (4 + quotLatticeDist g ^ 2) := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by simp]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hq_pos])
    have hge := orbit_dist_sum_ge g k l
    have hterm : 0 < 2 * r * (Real.sqrt (4 + quotLatticeDist g ^ 2) - 2) := by nlinarith
    linarith

/-- Uniform shell distance lower bound with the exact `√(4 + quotLatticeDist g ^ 2) + 2`
denominator for all `g : SL(2, ℝ)` and all `r : ℝ`. -/
theorem sum_perturbedShellFinset_dist_sub_ge (g : SL(2, ℝ)) (r : ℝ) :
    ((1 : ℝ) / (2 * (Real.sqrt (4 + quotLatticeDist g ^ 2) + 2))) * r *
        (squareShellFinset r).card * quotLatticeDist g ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset g r, dist δ deepHole -
        ∑ z ∈ squareShellFinset r, dist z deepHole := by
  have hsum_orbit :
      ∑ _kl ∈ squareShellCoords r,
          (4 * r + 2 * r * (Real.sqrt (4 + quotLatticeDist g ^ 2) - 2)) ≤
        ∑ kl ∈ squareShellCoords r,
          (dist (latticePointOfMatrix g kl.1 kl.2) deepHole +
            dist (latticePointOfMatrix g (1 - kl.2) kl.1) deepHole +
            dist (latticePointOfMatrix g (1 - kl.1) (1 - kl.2)) deepHole +
            dist (latticePointOfMatrix g kl.2 (1 - kl.1)) deepHole) := by
    refine Finset.sum_le_sum fun kl hkl ↦ ?_
    have hr_kl : dist (squareLatticePoint kl.1 kl.2) deepHole = r :=
      mem_squareShellCoords_iff.mp hkl
    simpa [hr_kl] using orbit_dist_sum_ge g kl.1 kl.2
  rw [← four_mul_sum_perturbedShellFinset g r (fun δ ↦ dist δ deepHole),
    Finset.sum_const, nsmul_eq_mul, ← card_squareShellFinset] at hsum_orbit
  have hident :
      Real.sqrt (4 + quotLatticeDist g ^ 2) - 2 =
        quotLatticeDist g ^ 2 / (Real.sqrt (4 + quotLatticeDist g ^ 2) + 2) := by
    have hden : Real.sqrt (4 + quotLatticeDist g ^ 2) + 2 ≠ 0 := by positivity
    field_simp
    rw [show (Real.sqrt (4 + quotLatticeDist g ^ 2) - 2) *
        (Real.sqrt (4 + quotLatticeDist g ^ 2) + 2) =
        Real.sqrt (4 + quotLatticeDist g ^ 2) ^ 2 - 4 by ring,
      Real.sq_sqrt (by positivity)]
    ring
  rw [hident] at hsum_orbit
  have hlin_eq : (squareShellFinset r).card * (4 * r + 2 * r *
      (quotLatticeDist g ^ 2 / (Real.sqrt (4 + quotLatticeDist g ^ 2) + 2))) =
      4 * ((squareShellFinset r).card * r) +
        4 * (((1 : ℝ) / (2 * (Real.sqrt (4 + quotLatticeDist g ^ 2) + 2))) * r *
          (squareShellFinset r).card * quotLatticeDist g ^ 2) := by
    have hden : Real.sqrt (4 + quotLatticeDist g ^ 2) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hlin_eq, ← sum_squareShellFinset_dist] at hsum_orbit
  linarith

/-- Uniform-in-radius lower bound on the summed Euclidean distance increase: when
`quotLatticeDist g ≤ 1`, the shell difference is bounded below by
`(1 / 9) * r * |A_r| * quotLatticeDist g ^ 2`. -/
theorem theoremOne_linear {g : SL(2, ℝ)} (hg : quotLatticeDist g ≤ 1) (r : ℝ) :
    (1 / 9 : ℝ) * r * (squareShellFinset r).card * quotLatticeDist g ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset g r, dist δ deepHole -
        ∑ z ∈ squareShellFinset r, dist z deepHole := by
  by_cases hne : (squareShellFinset r).Nonempty
  · have hr_pos : 0 < r := pos_of_squareShellFinset_nonempty hne
    have hqd_nonneg : 0 ≤ quotLatticeDist g := quotLatticeDist_nonneg g
    have hqd_sq : quotLatticeDist g ^ 2 ≤ 1 := by nlinarith
    have hsqrt_le : Real.sqrt (4 + quotLatticeDist g ^ 2) ≤ 5 / 2 := by
      rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hden_le : 2 * (Real.sqrt (4 + quotLatticeDist g ^ 2) + 2) ≤ 9 := by linarith
    have hconst_le : (1 / 9 : ℝ) ≤ 1 / (2 * (Real.sqrt (4 + quotLatticeDist g ^ 2) + 2)) :=
      one_div_le_one_div_of_le (by positivity) hden_le
    have hnonneg : 0 ≤ r * (squareShellFinset r).card * quotLatticeDist g ^ 2 := by positivity
    have hmul_le :
        (1 / 9 : ℝ) * r * (squareShellFinset r).card * quotLatticeDist g ^ 2 ≤
          ((1 : ℝ) / (2 * (Real.sqrt (4 + quotLatticeDist g ^ 2) + 2))) * r *
            (squareShellFinset r).card * quotLatticeDist g ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hconst_le hnonneg]
    exact hmul_le.trans (sum_perturbedShellFinset_dist_sub_ge g r)
  · obtain ⟨hsq, hpert⟩ := empty_shell_pert_eq g hne
    simp [hsq, hpert]

/-- Uniform-in-radius Euclidean distance lower bound on the upper-half-plane chart: for
`g = upperHalfBasisMatrix x y hy` with `latticeBasisDist g ≤ 1`, the shell growth bound holds
with the unquotiented `latticeBasisDist` and uniform constant `1 / 9`. -/
theorem theoremOne_linear_upperHalf {x y : ℝ} (hy : 0 < y)
    (hg : latticeBasisDist (upperHalfBasisMatrix x y hy) ≤ 1) (r : ℝ) :
    (1 / 9 : ℝ) * r * (squareShellFinset r).card *
        latticeBasisDist (upperHalfBasisMatrix x y hy) ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset (upperHalfBasisMatrix x y hy) r, dist δ deepHole -
        ∑ z ∈ squareShellFinset r, dist z deepHole := by
  have hq : quotLatticeDist (upperHalfBasisMatrix x y hy) ≤ 1 := by
    rwa [quotLatticeDist_upperHalfBasisMatrix]
  simpa [quotLatticeDist_upperHalfBasisMatrix] using theoremOne_linear hq r

/-- Uniform-in-radius Euclidean distance lower bound in the exact `SO(2, ℝ)`-infimum quotient
distance `so2QuotLatticeDist g` when `so2QuotLatticeDist g ≤ 1 / √2`. -/
theorem theoremOne_linear_so2Quot {g : SL(2, ℝ)}
    (hg : so2QuotLatticeDist g ≤ 1 / Real.sqrt 2) (r : ℝ) :
    (1 / 9 : ℝ) * r * (squareShellFinset r).card * so2QuotLatticeDist g ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset g r, dist δ deepHole -
        ∑ z ∈ squareShellFinset r, dist z deepHole := by
  have hq : quotLatticeDist g ≤ 1 := by
    have h1 := quotLatticeDist_le_sqrt_two_mul_so2QuotLatticeDist g
    have h2 : Real.sqrt 2 * so2QuotLatticeDist g ≤ Real.sqrt 2 * (1 / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg 2)
    have h3 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := mul_one_div_cancel (by positivity)
    linarith
  by_cases hne : (squareShellFinset r).Nonempty
  · have hr_pos : 0 < r := pos_of_squareShellFinset_nonempty hne
    have hsq : so2QuotLatticeDist g ^ 2 ≤ quotLatticeDist g ^ 2 :=
      (sq_le_sq₀ (so2QuotLatticeDist_nonneg g) (quotLatticeDist_nonneg g)).mpr
        (so2QuotLatticeDist_le_quotLatticeDist g)
    have hnonneg : 0 ≤ (1 / 9 : ℝ) * r * (squareShellFinset r).card := by positivity
    exact (mul_le_mul_of_nonneg_left hsq hnonneg).trans (theoremOne_linear hq r)
  · obtain ⟨hsq, hpert⟩ := empty_shell_pert_eq g hne
    simp [hsq, hpert]

/-- Global strict distance growth on any nonempty shell `A_r` for every `g ≠ 1`. -/
theorem strict_sum_perturbedShellFinset_dist {g : SL(2, ℝ)} (hg : g ≠ 1) {r : ℝ}
    (hr : (squareShellFinset r).Nonempty) :
    ∑ z ∈ squareShellFinset r, dist z deepHole <
      ∑ δ ∈ perturbedShellFinset g r, dist δ deepHole := by
  have hcoords_ne : (squareShellCoords r).Nonempty := by
    rw [← Finset.card_pos, ← card_squareShellFinset, Finset.card_pos]
    exact hr
  have hlt_four :
      4 * ∑ z ∈ squareShellFinset r, dist z deepHole <
        4 * ∑ δ ∈ perturbedShellFinset g r, dist δ deepHole := by
    rw [four_mul_sum_perturbedShellFinset g r (fun δ ↦ dist δ deepHole),
      sum_squareShellFinset_dist, card_squareShellFinset,
      show 4 * ((squareShellCoords r).card * r) = ∑ _kl ∈ squareShellCoords r, (4 * r) by
        rw [Finset.sum_const, nsmul_eq_mul]; ring]
    refine Finset.sum_lt_sum_of_nonempty hcoords_ne fun kl hkl ↦ ?_
    have hr_kl : dist (squareLatticePoint kl.1 kl.2) deepHole = r :=
      mem_squareShellCoords_iff.mp hkl
    simpa [hr_kl] using orbit_dist_sum_gt hg kl.1 kl.2
  linarith

/-! ### 4. Fixed-Shell Local `latticeBasisDist` Bounds -/

private lemma matMulVec_sub_one (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    matMulVec (M - 1) v = matMulVec M v - v := by
  ext i
  fin_cases i
  · change matMulVec (M - 1) v 0 = matMulVec M v 0 - v 0
    simp only [matMulVec_apply_zero, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), sub_zero]
    ring
  · change matMulVec (M - 1) v 1 = matMulVec M v 1 - v 1
    simp only [matMulVec_apply_one, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero]
    ring

private lemma matMulVec_sub_id_norm_sq_le (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖matMulVec (M - 1) v‖ ^ 2 ≤
      ((M 0 0 - 1) ^ 2 + M 1 0 ^ 2 + M 0 1 ^ 2 + (M 1 1 - 1) ^ 2) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [matMulVec_apply_zero, matMulVec_apply_one, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero]
  have h0 : ((M 0 0 - 1) * v 0 + M 0 1 * v 1) ^ 2 ≤
      ((M 0 0 - 1) ^ 2 + M 0 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [sq_nonneg ((M 0 0 - 1) * v 1 - M 0 1 * v 0)]
  have h1 : (M 1 0 * v 0 + (M 1 1 - 1) * v 1) ^ 2 ≤
      (M 1 0 ^ 2 + (M 1 1 - 1) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [sq_nonneg (M 1 0 * v 1 - (M 1 1 - 1) * v 0)]
  linarith

private lemma norm_sq_sub_id_basis_sum (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖matMulVec (M - 1) stdBasisZero‖ ^ 2 + ‖matMulVec (M - 1) stdBasisOne‖ ^ 2 =
      (M 0 0 - 1) ^ 2 + M 1 0 ^ 2 + M 0 1 ^ 2 + (M 1 1 - 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [matMulVec_apply_zero, matMulVec_apply_one]
  ring

private lemma so2_sub_id_basis_sum {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ‖matMulVec (K - 1) stdBasisZero‖ ^ 2 + ‖matMulVec (K - 1) stdBasisOne‖ ^ 2 =
      2 * ((K 0 0 - 1) ^ 2 + K 1 0 ^ 2) := by
  obtain ⟨hdiag, hoff, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hK
  rw [norm_sq_sub_id_basis_sum, ← hdiag, hoff]
  ring

private lemma basis_dist_sq_mul_so2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    ((A * B) 0 0 - 1) ^ 2 + (A * B) 1 0 ^ 2 + (A * B) 0 1 ^ 2 + ((A * B) 1 1 - 1) ^ 2 ≤
      2 * ((B 0 0 - 1) ^ 2 + B 1 0 ^ 2 + B 0 1 ^ 2 + (B 1 1 - 1) ^ 2) +
        4 * ((A 0 0 - 1) ^ 2 + A 1 0 ^ 2) := by
  have hcol (e : EuclideanSpace ℝ (Fin 2)) :
      ‖matMulVec (A * B - 1) e‖ ^ 2 ≤
        2 * ‖matMulVec (B - 1) e‖ ^ 2 + 2 * ‖matMulVec (A - 1) e‖ ^ 2 := by
    have hsplit : matMulVec (A * B - 1) e =
        matMulVec A (matMulVec (B - 1) e) + matMulVec (A - 1) e := by
      ext i
      fin_cases i <;>
        simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hsplit]
    have htri :
        ‖matMulVec A (matMulVec (B - 1) e) + matMulVec (A - 1) e‖ ≤
          ‖matMulVec (B - 1) e‖ + ‖matMulVec (A - 1) e‖ := by
      calc
        ‖matMulVec A (matMulVec (B - 1) e) + matMulVec (A - 1) e‖
          ≤ ‖matMulVec A (matMulVec (B - 1) e)‖ + ‖matMulVec (A - 1) e‖ := norm_add_le _ _
        _ = ‖matMulVec (B - 1) e‖ + ‖matMulVec (A - 1) e‖ := by rw [so2_norm_matMulVec hA]
    have hsq :
        ‖matMulVec A (matMulVec (B - 1) e) + matMulVec (A - 1) e‖ ^ 2 ≤
          (‖matMulVec (B - 1) e‖ + ‖matMulVec (A - 1) e‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    nlinarith [sq_nonneg (‖matMulVec (B - 1) e‖ - ‖matMulVec (A - 1) e‖)]
  have hA_sum := so2_sub_id_basis_sum hA
  linarith [hcol stdBasisZero, hcol stdBasisOne, norm_sq_sub_id_basis_sum (A * B),
    norm_sq_sub_id_basis_sum B, hA_sum]

private lemma iwasawaRot_entry_sq_le {g : SL(2, ℝ)} (hd : latticeBasisDist g ≤ 1 / 2) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := iwasawaRot g
    (K 0 0 - 1) ^ 2 + K 1 0 ^ 2 ≤ 2 * latticeBasisDist g ^ 2 := by
  intro K
  set ρ : ℝ := Real.sqrt (g 0 0 ^ 2 + g 1 0 ^ 2)
  have hρ_sq : ρ ^ 2 = g 0 0 ^ 2 + g 1 0 ^ 2 := Real.sq_sqrt (by positivity)
  have hcol_sq : (g 0 0 - 1) ^ 2 + g 1 0 ^ 2 ≤ latticeBasisDist g ^ 2 := by
    rw [latticeBasisDist_sq_eq_entries]
    linarith [sq_nonneg (g 0 1), sq_nonneg (g 1 1 - 1)]
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg _
  have hg00_le : g 0 0 ≤ ρ := by nlinarith [sq_nonneg (g 1 0), hρ_sq]
  have hdiff_id : (ρ - 1) ^ 2 + 2 * (ρ - g 0 0) = (g 0 0 - 1) ^ 2 + g 1 0 ^ 2 := by
    nlinarith [hρ_sq]
  have hρ_sub_sq : (ρ - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h1 : (ρ - 1) ^ 2 ≤ latticeBasisDist g ^ 2 := by linarith [hcol_sq, hdiff_id]
    nlinarith [hd, latticeBasisDist_nonneg g]
  have hρ_ge : 1 / 2 ≤ ρ := by nlinarith [sq_nonneg (ρ - 1)]
  have hK_norm : K 0 0 ^ 2 + K 1 0 ^ 2 = 1 := by
    obtain ⟨_, hoff, hnorm⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp (iwasawaRot g).2
    rw [hoff, neg_sq] at hnorm; exact hnorm
  have hK00_eq : K 0 0 = g 0 0 / ρ := iwasawaRot_apply_zero_zero g
  have hlhs_eq : (K 0 0 - 1) ^ 2 + K 1 0 ^ 2 = 2 * (ρ - g 0 0) / ρ := by
    have h1 : (K 0 0 - 1) ^ 2 + K 1 0 ^ 2 = 2 - 2 * K 0 0 := by linarith [hK_norm]
    rw [h1, hK00_eq]
    have hρ_ne : ρ ≠ 0 := by linarith
    field_simp
  rw [hlhs_eq, div_le_iff₀ (by linarith)]
  have hnum : 2 * (ρ - g 0 0) ≤ latticeBasisDist g ^ 2 := by
    nlinarith [sq_nonneg (ρ - 1), hdiff_id, hcol_sq]
  nlinarith [hρ_ge, hnum]

private lemma quotLatticeDist_sq_le_of_basisDist_le (g : SL(2, ℝ))
    (hd : latticeBasisDist g ≤ 1 / 2) :
    quotLatticeDist g ^ 2 ≤ 10 * latticeBasisDist g ^ 2 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := iwasawaRot g
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
  have hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := (iwasawaRot g).2
  have hKt : Kᵀ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := so2_transpose_mem_so2 hK
  have hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = K * U :=
    (iwasawaRot_mul_upperHalfBasisMatrix g).symm
  have hU_eq : U = Kᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hg, ← Matrix.mul_assoc,
      show Kᵀ * K = 1 by simpa using so2_mul_transpose hKt, Matrix.one_mul]
  have hmul := basis_dist_sq_mul_so2 hKt (g : Matrix (Fin 2) (Fin 2) ℝ)
  rw [← hU_eq, ← latticeBasisDist_sq_eq_entries, ← quotLatticeDist_def,
    ← latticeBasisDist_sq_eq_entries] at hmul
  have hKt_00 : (Kᵀ 0 0 - 1) ^ 2 + Kᵀ 1 0 ^ 2 = (K 0 0 - 1) ^ 2 + K 1 0 ^ 2 := by
    obtain ⟨_, hoff, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hK
    simp [hoff]
  have hK_le := iwasawaRot_entry_sq_le hd
  linarith

private lemma so2_rot_deepHole_norm_sq {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ‖deepHole - matMulVec Kᵀ deepHole‖ ^ 2 = ((K 0 0 - 1) ^ 2 + K 1 0 ^ 2) / 2 := by
  obtain ⟨hdiag, hoff, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hK
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [← hdiag, hoff]
  ring

private lemma upperHalf_deepHole_sub_norm_sq (g : SL(2, ℝ)) :
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
    ‖matMulVec (U - 1) deepHole‖ ^ 2 ≤ quotLatticeDist g ^ 2 / 2 := by
  intro U
  have hdeep : ‖deepHole‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [deepHole_apply_zero, deepHole_apply_one]
    norm_num
  have hm := matMulVec_sub_id_norm_sq_le U deepHole
  have hmat_id :
      (U 0 0 - 1) ^ 2 + U 1 0 ^ 2 + U 0 1 ^ 2 + (U 1 1 - 1) ^ 2 = quotLatticeDist g ^ 2 := by
    rw [quotLatticeDist_def, latticeBasisDist_sq_eq_entries]
  nlinarith [hm, hdeep, hmat_id]

private lemma basisDist_sq_le_w_quot (g : SL(2, ℝ)) :
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
    let w := matMulVec U deepHole - matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole
    latticeBasisDist g ^ 2 ≤ 16 * ‖w‖ ^ 2 + 10 * quotLatticeDist g ^ 2 := by
  intro U w
  let K : Matrix (Fin 2) (Fin 2) ℝ := iwasawaRot g
  have hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := (iwasawaRot g).2
  have hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = K * U :=
    (iwasawaRot_mul_upperHalfBasisMatrix g).symm
  have hmul := basis_dist_sq_mul_so2 hK U
  rw [← hg, ← latticeBasisDist_sq_eq_entries, ← latticeBasisDist_sq_eq_entries,
    ← quotLatticeDist_def] at hmul
  have hp_tri : ‖deepHole - matMulVec Kᵀ deepHole‖ ≤ ‖w‖ + ‖matMulVec (U - 1) deepHole‖ := by
    have hsplit : deepHole - matMulVec Kᵀ deepHole = w - matMulVec (U - 1) deepHole := by
      rw [matMulVec_sub_one]
      change deepHole - matMulVec Kᵀ deepHole =
        (matMulVec U deepHole - matMulVec Kᵀ deepHole) - (matMulVec U deepHole - deepHole)
      abel
    rw [hsplit]
    exact norm_sub_le _ _
  have hp_sq : ‖deepHole - matMulVec Kᵀ deepHole‖ ^ 2 ≤
      2 * ‖w‖ ^ 2 + 2 * ‖matMulVec (U - 1) deepHole‖ ^ 2 := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hp_tri
    nlinarith [sq_nonneg (‖w‖ - ‖matMulVec (U - 1) deepHole‖)]
  linarith [hmul, so2_rot_deepHole_norm_sq hK, hp_sq, upperHalf_deepHole_sub_norm_sq g]

private lemma pair_triangle_sub_ge_of_norm_le {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : 0 < ‖v‖) (hw : ‖w‖ ≤ ‖v‖ / 2) :
    (2 / 5 : ℝ) * (‖v‖ ^ 2 * ‖w‖ ^ 2 - (v 0 * w 0 + v 1 * w 1) ^ 2) / ‖v‖ ^ 3 ≤
      ‖v + w‖ + ‖-v + w‖ - 2 * ‖v‖ := by
  have hneg : ‖-v + w‖ = ‖v - w‖ := by
    rw [show -v + w = -(v - w) by abel, norm_neg]
  rw [hneg]
  set A := ‖v + w‖
  set B := ‖v - w‖
  have hA_sq : A ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 + 2 * (v 0 * w 0 + v 1 * w 1) := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.add_apply]; ring
  have hB_sq : B ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * (v 0 * w 0 + v 1 * w 1) := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]; ring
  have hAB_id : (A * B) ^ 2 - (‖v‖ ^ 2 - ‖w‖ ^ 2) ^ 2 =
      4 * (‖v‖ ^ 2 * ‖w‖ ^ 2 - (v 0 * w 0 + v 1 * w 1) ^ 2) := by
    rw [mul_pow, hA_sq, hB_sq]; ring
  have harea_nonneg : 0 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 - (v 0 * w 0 + v 1 * w 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0 * w 1 - v 1 * w 0)]
  have hAB_ge : ‖v‖ ^ 2 - ‖w‖ ^ 2 ≤ A * B := by
    have hsq : (‖v‖ ^ 2 - ‖w‖ ^ 2) ^ 2 ≤ (A * B) ^ 2 := by linarith [hAB_id, harea_nonneg]
    exact (sq_le_sq₀ (by nlinarith [hw, norm_nonneg w]) (by positivity)).mp hsq
  have hA_le : A ≤ 3 / 2 * ‖v‖ := by linarith [norm_add_le v w]
  have hB_le : B ≤ 3 / 2 * ‖v‖ := by linarith [norm_sub_le v w]
  have hden2_pos : 0 < A * B + (‖v‖ ^ 2 - ‖w‖ ^ 2) := by
    have : 0 < ‖v‖ ^ 2 - ‖w‖ ^ 2 := by nlinarith [hw, norm_nonneg w]
    linarith [hAB_ge]
  have hAB_prod : A * B ≤ (3 / 2 * ‖v‖) * (3 / 2 * ‖v‖) :=
    mul_le_mul hA_le hB_le (norm_nonneg _) (by positivity)
  have hprod_den_le : (A + B + 2 * ‖v‖) * (A * B + (‖v‖ ^ 2 - ‖w‖ ^ 2)) ≤ 20 * ‖v‖ ^ 3 := by
    have hden1_le : A + B + 2 * ‖v‖ ≤ 5 * ‖v‖ := by linarith
    have hden2_le : A * B + (‖v‖ ^ 2 - ‖w‖ ^ 2) ≤ 4 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖w‖]
    linarith [mul_le_mul hden1_le hden2_le hden2_pos.le (by positivity)]
  have hnum_eq :
      (A + B - 2 * ‖v‖) * ((A + B + 2 * ‖v‖) * (A * B + (‖v‖ ^ 2 - ‖w‖ ^ 2))) =
        8 * (‖v‖ ^ 2 * ‖w‖ ^ 2 - (v 0 * w 0 + v 1 * w 1) ^ 2) := by
    have hsum_sq : (A + B) ^ 2 - (2 * ‖v‖) ^ 2 = 2 * (A * B - (‖v‖ ^ 2 - ‖w‖ ^ 2)) := by
      linarith [hA_sq, hB_sq]
    calc
      (A + B - 2 * ‖v‖) * ((A + B + 2 * ‖v‖) * (A * B + (‖v‖ ^ 2 - ‖w‖ ^ 2)))
        = ((A + B) ^ 2 - (2 * ‖v‖) ^ 2) * (A * B + (‖v‖ ^ 2 - ‖w‖ ^ 2)) := by ring
      _ = 2 * ((A * B) ^ 2 - (‖v‖ ^ 2 - ‖w‖ ^ 2) ^ 2) := by rw [hsum_sq]; ring
      _ = 8 * (‖v‖ ^ 2 * ‖w‖ ^ 2 - (v 0 * w 0 + v 1 * w 1) ^ 2) := by rw [hAB_id]; ring
  have hdiff_nonneg : 0 ≤ A + B - 2 * ‖v‖ := by
    have htri := pair_triangle_ge v w
    rw [show ‖-v + w‖ = ‖v - w‖ by rw [show -v + w = -(v - w) by abel, norm_neg]] at htri
    linarith
  have hmul :
      8 * (‖v‖ ^ 2 * ‖w‖ ^ 2 - (v 0 * w 0 + v 1 * w 1) ^ 2) ≤
        (A + B - 2 * ‖v‖) * (20 * ‖v‖ ^ 3) := by
    rw [← hnum_eq]
    exact mul_le_mul_of_nonneg_left hprod_den_le hdiff_nonneg
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma upperHalf_norm_bounds {g : SL(2, ℝ)} (hq : quotLatticeDist g ≤ 1 / 4)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (3 / 4 : ℝ) * ‖v‖ ≤
        ‖matMulVec (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) :
          Matrix (Fin 2) (Fin 2) ℝ) v‖ ∧
      ‖matMulVec (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) :
          Matrix (Fin 2) (Fin 2) ℝ) v‖ ≤ (5 / 4 : ℝ) * ‖v‖ := by
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
  have hdiff : ‖matMulVec (U - 1) v‖ ≤ quotLatticeDist g * ‖v‖ := by
    have hm := matMulVec_sub_id_norm_sq_le U v
    rw [show (U 0 0 - 1) ^ 2 + U 1 0 ^ 2 + U 0 1 ^ 2 + (U 1 1 - 1) ^ 2 = quotLatticeDist g ^ 2 by
      rw [quotLatticeDist_def, latticeBasisDist_sq_eq_entries]] at hm
    rw [← mul_pow] at hm
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (quotLatticeDist_nonneg g) (norm_nonneg v))).mp hm
  have hsub : matMulVec U v = v + matMulVec (U - 1) v := by
    rw [matMulVec_sub_one]; abel
  have hle_diff : ‖matMulVec (U - 1) v‖ ≤ (1 / 4 : ℝ) * ‖v‖ :=
    hdiff.trans (mul_le_mul_of_nonneg_right hq (norm_nonneg v))
  refine ⟨?_, ?_⟩
  · have htri := norm_sub_le (v + matMulVec (U - 1) v) (matMulVec (U - 1) v)
    rw [add_sub_cancel_right, ← hsub] at htri
    linarith
  · rw [hsub]
    linarith [norm_add_le v (matMulVec (U - 1) v)]

private lemma w_norm_le_of_basisDist_lt {g : SL(2, ℝ)} (hd : latticeBasisDist g < 1 / 40) :
    ‖matMulVec (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) :
        Matrix (Fin 2) (Fin 2) ℝ) deepHole -
      matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole‖ ≤ 1 / 10 := by
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
  let w := matMulVec U deepHole - matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole
  have hq_sq := quotLatticeDist_sq_le_of_basisDist_le g (by linarith)
  have hp_norm : ‖deepHole - matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole‖ ≤
      latticeBasisDist g := by
    have hsq : ‖deepHole - matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole‖ ^ 2 ≤
        latticeBasisDist g ^ 2 := by
      linarith [so2_rot_deepHole_norm_sq (iwasawaRot g).2,
        iwasawaRot_entry_sq_le (show latticeBasisDist g ≤ 1 / 2 by linarith)]
    exact (sq_le_sq₀ (norm_nonneg _) (latticeBasisDist_nonneg g)).mp hsq
  have hU_p : ‖matMulVec (U - 1) deepHole‖ ≤ 3 * latticeBasisDist g := by
    have hsq : ‖matMulVec (U - 1) deepHole‖ ^ 2 ≤ (3 * latticeBasisDist g) ^ 2 := by
      nlinarith [upperHalf_deepHole_sub_norm_sq g, hq_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (latticeBasisDist_nonneg g))).mp hsq
  have hw_split : w = matMulVec (U - 1) deepHole +
      (deepHole - matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole) := by
    rw [matMulVec_sub_one]; dsimp only [w]; abel
  change ‖w‖ ≤ 1 / 10
  rw [hw_split]
  linarith [norm_add_le (matMulVec (U - 1) deepHole)
    (deepHole - matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole)]

private lemma upperHalf_transpose_norm_ge {g : SL(2, ℝ)} (hq : quotLatticeDist g ≤ 1 / 4)
    (v : EuclideanSpace ℝ (Fin 2)) :
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
    (3 / 4 : ℝ) * ‖v‖ ≤ ‖matMulVec Uᵀ v‖ := by
  intro U
  have hU_t : ‖matMulVec (Uᵀ - 1) v‖ ≤ quotLatticeDist g * ‖v‖ := by
    have hm := matMulVec_sub_id_norm_sq_le Uᵀ v
    have hmat_id :
        (Uᵀ 0 0 - 1) ^ 2 + Uᵀ 1 0 ^ 2 + Uᵀ 0 1 ^ 2 + (Uᵀ 1 1 - 1) ^ 2 =
          quotLatticeDist g ^ 2 := by
      rw [quotLatticeDist_def, latticeBasisDist_sq_eq_entries]
      simp only [Matrix.transpose_apply]; ring
    rw [hmat_id, ← mul_pow] at hm
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (quotLatticeDist_nonneg g) (norm_nonneg v))).mp hm
  have hsplit : matMulVec Uᵀ v = v + matMulVec (Uᵀ - 1) v := by
    rw [matMulVec_sub_one]; abel
  have htri := norm_sub_le (v + matMulVec (Uᵀ - 1) v) (matMulVec (Uᵀ - 1) v)
  rw [add_sub_cancel_right, ← hsplit] at htri
  nlinarith [norm_nonneg v, hq]

private lemma orbit_dist_sum_sub_w_ge {g : SL(2, ℝ)} (hd : latticeBasisDist g < 1 / 40) (k l : ℤ) :
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
    let w := matMulVec U deepHole - matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole
    let r := dist (squareLatticePoint k l) deepHole
    (72 / 625 : ℝ) * ‖w‖ ^ 2 / r ≤
      (dist (latticePointOfMatrix g k l) deepHole +
        dist (latticePointOfMatrix g (1 - l) k) deepHole +
        dist (latticePointOfMatrix g (1 - k) (1 - l)) deepHole +
        dist (latticePointOfMatrix g l (1 - k)) deepHole) - 4 * r := by
  intro U w r
  have hq_sq := quotLatticeDist_sq_le_of_basisDist_le g (by linarith)
  have hq_le : quotLatticeDist g ≤ 1 / 4 := by
    have hsq : quotLatticeDist g ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      nlinarith [hq_sq, hd, latticeBasisDist_nonneg g]
    exact (sq_le_sq₀ (quotLatticeDist_nonneg g) (by norm_num)).mp hsq
  let q₁ := squareLatticePoint k l - deepHole
  let q₂ := squareLatticePoint (1 - l) k - deepHole
  set v₁ := matMulVec U q₁
  set v₂ := matMulVec U q₂
  have hr_pos : 0 < r := dist_squareLatticePoint_pos k l
  have hr_ge : 1 / Real.sqrt 2 ≤ r :=
    inv_sqrt_two_le_of_squareShellFinset_nonempty
      ⟨squareLatticePoint k l, mem_squareShellFinset_iff.mpr ⟨squareLatticePoint_mem k l, rfl⟩⟩
  have hq1_norm : ‖q₁‖ = r := (dist_eq_norm _ _).symm
  have hq2_norm : ‖q₂‖ = r := by rw [norm_orbit_offset_one, ← dist_eq_norm]
  have hv1 := upperHalf_norm_bounds hq_le q₁
  have hv2 := upperHalf_norm_bounds hq_le q₂
  change 3 / 4 * ‖q₁‖ ≤ ‖v₁‖ ∧ ‖v₁‖ ≤ 5 / 4 * ‖q₁‖ at hv1
  change 3 / 4 * ‖q₂‖ ≤ ‖v₂‖ ∧ ‖v₂‖ ≤ 5 / 4 * ‖q₂‖ at hv2
  rw [hq1_norm] at hv1
  rw [hq2_norm] at hv2
  have hw_bound : ‖w‖ ≤ 1 / 10 := w_norm_le_of_basisDist_lt hd
  have hr_half : 1 / 2 < r := by
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [one_div_lt_one_div_of_lt (by positivity) hsqrt2_lt]
  have hv1_pos : 0 < ‖v₁‖ := by linarith [hv1.1]
  have hv2_pos : 0 < ‖v₂‖ := by linarith [hv2.1]
  have hw_le_v1 : ‖w‖ ≤ ‖v₁‖ / 2 := by linarith [hv1.1, hw_bound, hr_half]
  have hw_le_v2 : ‖w‖ ≤ ‖v₂‖ / 2 := by linarith [hv2.1, hw_bound, hr_half]
  have hp1 := pair_triangle_sub_ge_of_norm_le hv1_pos hw_le_v1
  have hp2 := pair_triangle_sub_ge_of_norm_le hv2_pos hw_le_v2
  let wPerp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-w 1, w 0]
  have hwPerp_norm : ‖wPerp‖ = ‖w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [wPerp]; ring
  let z := matMulVec Uᵀ wPerp
  have hz_norm : (3 / 4 : ℝ) * ‖w‖ ≤ ‖z‖ := by
    rw [← hwPerp_norm]
    exact upperHalf_transpose_norm_ge hq_le wPerp
  have harea_id (u : EuclideanSpace ℝ (Fin 2)) :
      (u 0 * w 1 - u 1 * w 0) ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 - (u 0 * w 0 + u 1 * w 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]; ring
  have harea_sum :
      (‖v₁‖ ^ 2 * ‖w‖ ^ 2 - (v₁ 0 * w 0 + v₁ 1 * w 1) ^ 2) +
          (‖v₂‖ ^ 2 * ‖w‖ ^ 2 - (v₂ 0 * w 0 + v₂ 1 * w 1) ^ 2) =
        r ^ 2 * ‖z‖ ^ 2 := by
    rw [← harea_id v₁, ← harea_id v₂]
    have hdet1 : v₁ 0 * w 1 - v₁ 1 * w 0 = -(q₁ 0 * z 0 + q₁ 1 * z 1) := by
      simp [v₁, z, wPerp]; ring
    have hdet2 : v₂ 0 * w 1 - v₂ 1 * w 0 = -(q₂ 0 * z 0 + q₂ 1 * z 1) := by
      simp [v₂, z, wPerp]; ring
    rw [hdet1, hdet2, neg_sq, neg_sq, dist_squareLatticePoint_deepHole_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [q₁, q₂, PiLp.sub_apply, squareLatticePoint_apply_zero,
      squareLatticePoint_apply_one, deepHole_apply_zero, deepHole_apply_one]
    push_cast; ring
  have hdiv_le (u : EuclideanSpace ℝ (Fin 2)) (hu_pos : 0 < ‖u‖) (hu : ‖u‖ ≤ (5 / 4 : ℝ) * r) :
      (2 / 5 : ℝ) * (‖u‖ ^ 2 * ‖w‖ ^ 2 - (u 0 * w 0 + u 1 * w 1) ^ 2) /
          ((5 / 4 : ℝ) ^ 3 * r ^ 3) ≤
        (2 / 5 : ℝ) * (‖u‖ ^ 2 * ‖w‖ ^ 2 - (u 0 * w 0 + u 1 * w 1) ^ 2) / ‖u‖ ^ 3 := by
    have hcub : ‖u‖ ^ 3 ≤ (5 / 4 : ℝ) ^ 3 * r ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg u) hu 3
    have harea_nn : 0 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 - (u 0 * w 0 + u 1 * w 1) ^ 2 := by
      rw [← harea_id u]; exact sq_nonneg _
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hu_pos 3) hcub
  have hz_sq : (9 / 16 : ℝ) * ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [hz_norm, norm_nonneg w]
  have hcomb :
      (72 / 625 : ℝ) * ‖w‖ ^ 2 / r ≤
        (2 / 5 : ℝ) * (‖v₁‖ ^ 2 * ‖w‖ ^ 2 - (v₁ 0 * w 0 + v₁ 1 * w 1) ^ 2) /
            ((5 / 4 : ℝ) ^ 3 * r ^ 3) +
          (2 / 5 : ℝ) * (‖v₂‖ ^ 2 * ‖w‖ ^ 2 - (v₂ 0 * w 0 + v₂ 1 * w 1) ^ 2) /
            ((5 / 4 : ℝ) ^ 3 * r ^ 3) := by
    rw [← add_div, ← mul_add, harea_sum]
    have hid : (2 / 5 : ℝ) * (r ^ 2 * ‖z‖ ^ 2) / ((5 / 4 : ℝ) ^ 3 * r ^ 3) =
        (128 / 625 : ℝ) * ‖z‖ ^ 2 / r := by
      have hr_ne : r ≠ 0 := hr_pos.ne'
      field_simp; ring
    rw [hid]
    exact div_le_div_of_nonneg_right (by linarith [hz_sq]) hr_pos.le
  rw [orbit_dist_sum_iwasawa_eq]
  have hpairs_sum : 4 * r ≤ 2 * (‖v₁‖ + ‖v₂‖) := by
    have h2 := two_mul_upperHalf_pair_sum_ge g k l
    have hsqrt2 : 2 ≤ Real.sqrt (4 + quotLatticeDist g ^ 2) := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by simp]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (quotLatticeDist g)])
    have : 2 * r * 2 ≤ 2 * r * Real.sqrt (4 + quotLatticeDist g ^ 2) := by nlinarith
    linarith
  linarith [hcomb, hdiv_le v₁ hv1_pos hv1.2, hdiv_le v₂ hv2_pos hv2.2, hp1, hp2, hpairs_sum]

/-- Fixed-shell local Euclidean distance lower bound in the unquotiented basis distance
`latticeBasisDist g`. -/
theorem theoremOne_linear_local_basisDist (r : ℝ) :
    ∃ δ > 0, ∃ c > 0, ∀ g : SL(2, ℝ), latticeBasisDist g < δ →
      c * r * (squareShellFinset r).card * latticeBasisDist g ^ 2 ≤
        ∑ δ' ∈ perturbedShellFinset g r, dist δ' deepHole -
          ∑ z ∈ squareShellFinset r, dist z deepHole := by
  by_cases hne : (squareShellFinset r).Nonempty
  · refine ⟨1 / 40, by norm_num, 1 / (1200 * r ^ 2), ?_, fun g hg ↦ ?_⟩
    · have hr_pos : 0 < r := pos_of_squareShellFinset_nonempty hne
      positivity
    · have hr_ge : 1 / Real.sqrt 2 ≤ r := inv_sqrt_two_le_of_squareShellFinset_nonempty hne
      have hr_pos : 0 < r := pos_of_squareShellFinset_nonempty hne
      have hr_sq_ge : 1 / 2 ≤ r ^ 2 := by
        have hsq : (1 / Real.sqrt 2) ^ 2 ≤ r ^ 2 :=
          (sq_le_sq₀ (by positivity) hr_pos.le).mpr hr_ge
        rwa [div_pow, one_pow, Real.sq_sqrt two_pos.le] at hsq
      have hq_sq := quotLatticeDist_sq_le_of_basisDist_le g (by linarith)
      have hq_le1 : quotLatticeDist g ≤ 1 := by
        have hsq : quotLatticeDist g ^ 2 ≤ 1 ^ 2 := by
          nlinarith [hq_sq, hg, latticeBasisDist_nonneg g]
        exact (sq_le_sq₀ (quotLatticeDist_nonneg g) zero_le_one).mp hsq
      have hlin := theoremOne_linear hq_le1 r
      let U : Matrix (Fin 2) (Fin 2) ℝ :=
        upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
      let w := matMulVec U deepHole - matMulVec (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ deepHole
      have hsum_w :
          (squareShellFinset r).card * ((72 / 625 : ℝ) * ‖w‖ ^ 2 / r) ≤
            4 * (∑ δ' ∈ perturbedShellFinset g r, dist δ' deepHole -
              ∑ z ∈ squareShellFinset r, dist z deepHole) := by
        have hsum_orbit :
            ∑ _kl ∈ squareShellCoords r, ((72 / 625 : ℝ) * ‖w‖ ^ 2 / r) ≤
              ∑ kl ∈ squareShellCoords r,
                ((dist (latticePointOfMatrix g kl.1 kl.2) deepHole +
                  dist (latticePointOfMatrix g (1 - kl.2) kl.1) deepHole +
                  dist (latticePointOfMatrix g (1 - kl.1) (1 - kl.2)) deepHole +
                  dist (latticePointOfMatrix g kl.2 (1 - kl.1)) deepHole) - 4 * r) := by
          refine Finset.sum_le_sum fun kl hkl ↦ ?_
          have hr_kl : dist (squareLatticePoint kl.1 kl.2) deepHole = r :=
            mem_squareShellCoords_iff.mp hkl
          simpa [hr_kl] using orbit_dist_sum_sub_w_ge hg kl.1 kl.2
        rw [Finset.sum_sub_distrib,
          ← four_mul_sum_perturbedShellFinset g r (fun δ ↦ dist δ deepHole),
          Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
          ← card_squareShellFinset] at hsum_orbit
        have h4 : (squareShellFinset r).card * (4 * r) =
            4 * ∑ z ∈ squareShellFinset r, dist z deepHole := by
          rw [sum_squareShellFinset_dist]; ring
        linarith
      have hw_bound :
          (18 / 625 : ℝ) * ‖w‖ ^ 2 / r * (squareShellFinset r).card ≤
            ∑ δ' ∈ perturbedShellFinset g r, dist δ' deepHole -
              ∑ z ∈ squareShellFinset r, dist z deepHole := by
        have hrew : (18 / 625 : ℝ) * ‖w‖ ^ 2 / r * (squareShellFinset r).card =
            ((squareShellFinset r).card * ((72 / 625 : ℝ) * ‖w‖ ^ 2 / r)) / 4 := by ring
        linarith
      have hq_bound :
          (1 / 18 : ℝ) / r * (squareShellFinset r).card * quotLatticeDist g ^ 2 ≤
            (1 / 9 : ℝ) * r * (squareShellFinset r).card * quotLatticeDist g ^ 2 := by
        have hle : (1 / 18 : ℝ) / r ≤ (1 / 9 : ℝ) * r := by
          rw [div_le_iff₀ hr_pos]; linarith
        have hnonneg : 0 ≤ ((squareShellFinset r).card : ℝ) * quotLatticeDist g ^ 2 := by positivity
        nlinarith [hle, hnonneg]
      have havg :
          ((1 / 36 : ℝ) * quotLatticeDist g ^ 2 + (9 / 625 : ℝ) * ‖w‖ ^ 2) / r *
              (squareShellFinset r).card ≤
            ∑ δ' ∈ perturbedShellFinset g r, dist δ' deepHole -
              ∑ z ∈ squareShellFinset r, dist z deepHole := by
        have h1 := hq_bound.trans hlin
        have hrew :
            ((1 / 36 : ℝ) * quotLatticeDist g ^ 2 + (9 / 625 : ℝ) * ‖w‖ ^ 2) / r *
                (squareShellFinset r).card =
              (1 / 2 : ℝ) * ((1 / 18 : ℝ) / r * (squareShellFinset r).card *
                  quotLatticeDist g ^ 2) +
                (1 / 2 : ℝ) * ((18 / 625 : ℝ) * ‖w‖ ^ 2 / r * (squareShellFinset r).card) := by
          ring
        linarith
      have hbasis_comb :
          (1 / 1200 : ℝ) * latticeBasisDist g ^ 2 ≤
            (1 / 36 : ℝ) * quotLatticeDist g ^ 2 + (9 / 625 : ℝ) * ‖w‖ ^ 2 := by
        have hbd := basisDist_sq_le_w_quot g
        nlinarith [sq_nonneg (quotLatticeDist g), sq_nonneg ‖w‖]
      have hfinal :
          1 / (1200 * r ^ 2) * r * (squareShellFinset r).card * latticeBasisDist g ^ 2 ≤
            ((1 / 36 : ℝ) * quotLatticeDist g ^ 2 + (9 / 625 : ℝ) * ‖w‖ ^ 2) / r *
              (squareShellFinset r).card := by
        have hid : 1 / (1200 * r ^ 2) * r * (squareShellFinset r).card * latticeBasisDist g ^ 2 =
            ((1 / 1200 : ℝ) * latticeBasisDist g ^ 2) / r * (squareShellFinset r).card := by
          have hr_ne : r ≠ 0 := hr_pos.ne'
          field_simp
        rw [hid]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hbasis_comb hr_pos.le) (Nat.cast_nonneg _)
      exact hfinal.trans havg
  · refine ⟨1 / 40, by norm_num, 1, by norm_num, fun g _ ↦ ?_⟩
    obtain ⟨hsq', hpert'⟩ := empty_shell_pert_eq g hne
    simp [hsq', hpert']

/-! ### 5. Convex Function Lower Bounds (Theorem 1, Part 2 & Section 3.2.3) -/

/-- When `quotLatticeDist g ≤ 1 / 4`, every perturbed shell point lies at strictly positive
distance from the deep hole `p`, uniformly over all radii `r`. -/
theorem pos_dist_perturbedShellFinset_of_quotLatticeDist_le {g : SL(2, ℝ)}
    (hg : quotLatticeDist g ≤ 1 / 4) (r : ℝ) :
    ∀ δ ∈ perturbedShellFinset g r, 0 < dist δ deepHole := by
  intro δ hδ
  obtain ⟨k, l, _, rfl⟩ := mem_perturbedShell_iff.mp (mem_perturbedShellFinset_iff.mp hδ)
  by_cases hkl : k = 0 ∧ l = 0
  · rcases hkl with ⟨rfl, rfl⟩
    have hz : latticePointOfMatrix g 0 0 = 0 := by ext i; fin_cases i <;> simp
    rw [hz, dist_pos]
    intro h0
    have h0' : (0 : ℝ) = 1 / 2 := by simpa using congrArg (fun v ↦ v 0) h0
    norm_num at h0'
  · have hkl_norm : 1 ≤ ‖squareLatticePoint k l‖ := by
      have hsq_int : (1 : ℤ) ≤ k ^ 2 + l ^ 2 := by
        rcases not_and_or.mp hkl with hk | hl
        · have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
          have : 1 ≤ k ^ 2 := by rw [← sq_abs k]; nlinarith
          linarith [sq_nonneg l]
        · have hl1 : (1 : ℤ) ≤ |l| := Int.one_le_abs hl
          have : 1 ≤ l ^ 2 := by rw [← sq_abs l]; nlinarith
          linarith [sq_nonneg k]
      have hsq : (1 : ℝ) ^ 2 ≤ ‖squareLatticePoint k l‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [squareLatticePoint_apply_zero, squareLatticePoint_apply_one, one_pow]
        exact_mod_cast hsq_int
      exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hsq
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
    have hnorm_eq : ‖latticePointOfMatrix g k l‖ = ‖matMulVec U (squareLatticePoint k l)‖ := by
      have hfac : (g : Matrix (Fin 2) (Fin 2) ℝ) = (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) * U :=
        (iwasawaRot_mul_upperHalfBasisMatrix g).symm
      rw [← matMulVec_squareLatticePoint, hfac, matMulVec_mul]
      exact so2_norm_matMulVec (iwasawaRot g).2 _
    have hU_ge := (upperHalf_norm_bounds hg (squareLatticePoint k l)).1
    change (3 / 4 : ℝ) * ‖squareLatticePoint k l‖ ≤ ‖matMulVec U (squareLatticePoint k l)‖ at hU_ge
    have hp_lt : ‖deepHole‖ < 3 / 4 := by
      have hsq : ‖deepHole‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [deepHole_apply_zero, deepHole_apply_one]
        norm_num
      nlinarith [norm_nonneg deepHole]
    have hpt_ge : 3 / 4 ≤ ‖latticePointOfMatrix g k l‖ := by
      rw [hnorm_eq]; nlinarith [hU_ge, hkl_norm]
    rw [dist_eq_norm]
    linarith [abs_le.mp (abs_norm_sub_norm_le (latticePointOfMatrix g k l) deepHole)]

private lemma leftDeriv_nonneg_of_monotoneOn {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) {r : ℝ} (hr : 0 < r) :
    0 ≤ derivWithin φ (Set.Iio r) r := by
  have hr_int : r ∈ interior (Set.Ioi (0 : ℝ)) := by rwa [interior_Ioi]
  have hlim : Filter.Tendsto (slope φ r) (nhdsWithin r (Set.Iio r))
      (nhds (derivWithin φ (Set.Iio r) r)) :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).mp
      (hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hr_int)
  refine ge_of_tendsto hlim ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht0 htr
  have ht_lt : t < r := htr
  have hφ_le : φ t ≤ φ r := hmono ht0 hr ht_lt.le
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hφ_le) (sub_nonpos.mpr ht_lt.le)

private lemma subgradient_mul_sub_le_of_convexOn {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) φ)
    {r t c : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hc_lo : derivWithin φ (Set.Iio r) r ≤ c) (hc_hi : c ≤ derivWithin φ (Set.Ioi r) r) :
    c * (t - r) ≤ φ t - φ r := by
  have hr_int : r ∈ interior (Set.Ioi (0 : ℝ)) := by rwa [interior_Ioi]
  rcases lt_trichotomy t r with htr | rfl | hrt
  · have hsl : slope φ t r ≤ derivWithin φ (Set.Iio r) r :=
      hconv.slope_le_leftDeriv_of_mem_interior ht hr_int htr
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr htr)] at hsl
    have hmul : φ r - φ t ≤ c * (r - t) :=
      hsl.trans (mul_le_mul_of_nonneg_right hc_lo (sub_nonneg.mpr htr.le))
    linarith
  · simp
  · have hsl : derivWithin φ (Set.Ioi r) r ≤ slope φ r t :=
      hconv.rightDeriv_le_slope_of_mem_interior hr_int ht hrt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hrt)] at hsl
    exact (mul_le_mul_of_nonneg_right hc_hi (sub_nonneg.mpr hrt.le)).trans hsl

private lemma sum_phi_sub_ge_of_subgradient {g : SL(2, ℝ)} {r : ℝ}
    (hpos : ∀ δ ∈ perturbedShellFinset g r, 0 < dist δ deepHole)
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) φ)
    (hr : 0 < r) {c : ℝ} (hc_nonneg : 0 ≤ c)
    (hc_lo : derivWithin φ (Set.Iio r) r ≤ c) (hc_hi : c ≤ derivWithin φ (Set.Ioi r) r)
    {L : ℝ}
    (hL : L ≤ ∑ δ ∈ perturbedShellFinset g r, dist δ deepHole -
      ∑ z ∈ squareShellFinset r, dist z deepHole) :
    c * L ≤ ∑ δ ∈ perturbedShellFinset g r, φ (dist δ deepHole) -
      ∑ z ∈ squareShellFinset r, φ (dist z deepHole) := by
  have hsum_le :
      ∑ δ ∈ perturbedShellFinset g r, (c * (dist δ deepHole - r)) ≤
        ∑ δ ∈ perturbedShellFinset g r, (φ (dist δ deepHole) - φ r) :=
    Finset.sum_le_sum fun δ hδ ↦
      subgradient_mul_sub_le_of_convexOn hconv hr (hpos δ hδ) hc_lo hc_hi
  have hcard : (perturbedShellFinset g r).card = (squareShellFinset r).card :=
    card_perturbedShellFinset g r
  have hL_eq :
      ∑ δ ∈ perturbedShellFinset g r, (c * (dist δ deepHole - r)) =
        c * (∑ δ ∈ perturbedShellFinset g r, dist δ deepHole -
          ∑ z ∈ squareShellFinset r, dist z deepHole) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      sum_squareShellFinset_dist]
  have hR_eq :
      ∑ δ ∈ perturbedShellFinset g r, (φ (dist δ deepHole) - φ r) =
        ∑ δ ∈ perturbedShellFinset g r, φ (dist δ deepHole) -
          ∑ z ∈ squareShellFinset r, φ (dist z deepHole) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      sum_squareShellFinset_comp]
  rw [hL_eq, hR_eq] at hsum_le
  exact (mul_le_mul_of_nonneg_left hL hc_nonneg).trans hsum_le

/-- Convex-function shell growth bound using the right derivative on `(0, ∞)`, valid for every
monotone convex `φ` on `(0, ∞)` without smoothness assumptions when `quotLatticeDist g ≤ 1 / 4`. -/
theorem theoremOne_convex_rightDeriv {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) {g : SL(2, ℝ)} (hg : quotLatticeDist g ≤ 1 / 4) (r : ℝ) :
    (1 / 9 : ℝ) * r * derivWithin φ (Set.Ioi r) r * (squareShellFinset r).card *
        quotLatticeDist g ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset g r, φ (dist δ deepHole) -
        ∑ z ∈ squareShellFinset r, φ (dist z deepHole) := by
  by_cases hne : (squareShellFinset r).Nonempty
  · have hr : 0 < r := pos_of_squareShellFinset_nonempty hne
    have hr_int : r ∈ interior (Set.Ioi (0 : ℝ)) := by rwa [interior_Ioi]
    have hld_nonneg := leftDeriv_nonneg_of_monotoneOn hmono hconv hr
    have hld_le_rd := hconv.leftDeriv_le_rightDeriv_of_mem_interior hr_int
    have hmul := sum_phi_sub_ge_of_subgradient
      (pos_dist_perturbedShellFinset_of_quotLatticeDist_le hg r) hconv hr
      (hld_nonneg.trans hld_le_rd) hld_le_rd le_rfl
      (theoremOne_linear (by linarith : quotLatticeDist g ≤ 1) r)
    linarith [hmul]
  · obtain ⟨hsq, hpert⟩ := empty_shell_pert_eq g hne
    simp [hsq, hpert]

/-- Convex-function shell growth bound using the left derivative on `(0, ∞)`, valid for every
monotone convex `φ` on `(0, ∞)` without smoothness assumptions when `quotLatticeDist g ≤ 1 / 4`. -/
theorem theoremOne_convex_leftDeriv {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) {g : SL(2, ℝ)} (hg : quotLatticeDist g ≤ 1 / 4) (r : ℝ) :
    (1 / 9 : ℝ) * r * derivWithin φ (Set.Iio r) r * (squareShellFinset r).card *
        quotLatticeDist g ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset g r, φ (dist δ deepHole) -
        ∑ z ∈ squareShellFinset r, φ (dist z deepHole) := by
  by_cases hne : (squareShellFinset r).Nonempty
  · have hr : 0 < r := pos_of_squareShellFinset_nonempty hne
    have hr_int : r ∈ interior (Set.Ioi (0 : ℝ)) := by rwa [interior_Ioi]
    have hld_nonneg := leftDeriv_nonneg_of_monotoneOn hmono hconv hr
    have hld_le_rd := hconv.leftDeriv_le_rightDeriv_of_mem_interior hr_int
    have hmul := sum_phi_sub_ge_of_subgradient
      (pos_dist_perturbedShellFinset_of_quotLatticeDist_le hg r) hconv hr
      hld_nonneg le_rfl hld_le_rd
      (theoremOne_linear (by linarith : quotLatticeDist g ≤ 1) r)
    linarith [hmul]
  · obtain ⟨hsq, hpert⟩ := empty_shell_pert_eq g hne
    simp [hsq, hpert]

/-- Uniform-in-radius convex-function shell growth bound using `deriv φ r`: for any monotone
convex `φ` on `(0, ∞)` and `quotLatticeDist g ≤ 1 / 4`, the shell sum growth is bounded below by
`(1 / 9) * r * deriv φ r * |A_r| * quotLatticeDist g ^ 2`. -/
theorem theoremOne_convex {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) {g : SL(2, ℝ)} (hg : quotLatticeDist g ≤ 1 / 4) (r : ℝ) :
    (1 / 9 : ℝ) * r * deriv φ r * (squareShellFinset r).card * quotLatticeDist g ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset g r, φ (dist δ deepHole) -
        ∑ z ∈ squareShellFinset r, φ (dist z deepHole) := by
  by_cases hdiff : DifferentiableAt ℝ φ r
  · rw [← hdiff.derivWithin (uniqueDiffWithinAt_Ioi r)]
    exact theoremOne_convex_rightDeriv hmono hconv hg r
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    simp only [mul_zero, zero_mul]
    by_cases hne : (squareShellFinset r).Nonempty
    · have hr : 0 < r := pos_of_squareShellFinset_nonempty hne
      have hr_int : r ∈ interior (Set.Ioi (0 : ℝ)) := by rwa [interior_Ioi]
      have hrd_nonneg : 0 ≤ derivWithin φ (Set.Ioi r) r :=
        (leftDeriv_nonneg_of_monotoneOn hmono hconv hr).trans
          (hconv.leftDeriv_le_rightDeriv_of_mem_interior hr_int)
      have hnonneg : 0 ≤ (1 / 9 : ℝ) * r * derivWithin φ (Set.Ioi r) r *
          (squareShellFinset r).card * quotLatticeDist g ^ 2 := by positivity
      exact hnonneg.trans (theoremOne_convex_rightDeriv hmono hconv hg r)
    · obtain ⟨hsq, hpert⟩ := empty_shell_pert_eq g hne
      simp [hsq, hpert]

/-- Uniform-in-radius convex-function shell growth bound on the upper-half-plane chart: for
`g = upperHalfBasisMatrix x y hy` with `latticeBasisDist g ≤ 1 / 4`, the convex shell growth
bound holds with the unquotiented `latticeBasisDist`. -/
theorem theoremOne_convex_upperHalf {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) {x y : ℝ} (hy : 0 < y)
    (hg : latticeBasisDist (upperHalfBasisMatrix x y hy) ≤ 1 / 4) (r : ℝ) :
    (1 / 9 : ℝ) * r * deriv φ r * (squareShellFinset r).card *
        latticeBasisDist (upperHalfBasisMatrix x y hy) ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset (upperHalfBasisMatrix x y hy) r, φ (dist δ deepHole) -
        ∑ z ∈ squareShellFinset r, φ (dist z deepHole) := by
  have hq : quotLatticeDist (upperHalfBasisMatrix x y hy) ≤ 1 / 4 := by
    rwa [quotLatticeDist_upperHalfBasisMatrix]
  simpa [quotLatticeDist_upperHalfBasisMatrix] using theoremOne_convex hmono hconv hq r

/-- Uniform-in-radius convex-function shell growth bound in the exact `SO(2, ℝ)`-infimum quotient
distance `so2QuotLatticeDist g` when `so2QuotLatticeDist g ≤ 1 / (4 * √2)`. -/
theorem theoremOne_convex_so2Quot {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) φ) {g : SL(2, ℝ)}
    (hg : so2QuotLatticeDist g ≤ 1 / (4 * Real.sqrt 2)) (r : ℝ) :
    (1 / 9 : ℝ) * r * deriv φ r * (squareShellFinset r).card * so2QuotLatticeDist g ^ 2 ≤
      ∑ δ ∈ perturbedShellFinset g r, φ (dist δ deepHole) -
        ∑ z ∈ squareShellFinset r, φ (dist z deepHole) := by
  have hq : quotLatticeDist g ≤ 1 / 4 := by
    have h1 := quotLatticeDist_le_sqrt_two_mul_so2QuotLatticeDist g
    have h2 : Real.sqrt 2 * so2QuotLatticeDist g ≤ Real.sqrt 2 * (1 / (4 * Real.sqrt 2)) :=
      mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg 2)
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have h3 : Real.sqrt 2 * (1 / (4 * Real.sqrt 2)) = 1 / 4 := by field_simp
    linarith
  by_cases hne : (squareShellFinset r).Nonempty
  · have hr : 0 < r := pos_of_squareShellFinset_nonempty hne
    by_cases hdiff : DifferentiableAt ℝ φ r
    · have hr_int : r ∈ interior (Set.Ioi (0 : ℝ)) := by rwa [interior_Ioi]
      have hrd_nonneg : 0 ≤ derivWithin φ (Set.Ioi r) r :=
        (leftDeriv_nonneg_of_monotoneOn hmono hconv hr).trans
          (hconv.leftDeriv_le_rightDeriv_of_mem_interior hr_int)
      have hderiv_nonneg : 0 ≤ deriv φ r := by
        rwa [← hdiff.derivWithin (uniqueDiffWithinAt_Ioi r)]
      have hsq : so2QuotLatticeDist g ^ 2 ≤ quotLatticeDist g ^ 2 :=
        (sq_le_sq₀ (so2QuotLatticeDist_nonneg g) (quotLatticeDist_nonneg g)).mpr
          (so2QuotLatticeDist_le_quotLatticeDist g)
      have hnonneg : 0 ≤ (1 / 9 : ℝ) * r * deriv φ r * (squareShellFinset r).card := by
        positivity
      exact (mul_le_mul_of_nonneg_left hsq hnonneg).trans (theoremOne_convex hmono hconv hq r)
    · rw [deriv_zero_of_not_differentiableAt hdiff]
      simp only [mul_zero, zero_mul]
      simpa [deriv_zero_of_not_differentiableAt hdiff] using theoremOne_convex hmono hconv hq r
  · obtain ⟨hsq, hpert⟩ := empty_shell_pert_eq g hne
    simp [hsq, hpert]

/-- Fixed-shell local convex-function growth bound in the unquotiented basis metric
`latticeBasisDist g`. -/
theorem theoremOne_convex_local_basisDist (r : ℝ) :
    ∃ δ > 0, ∃ c > 0, ∀ g : SL(2, ℝ), latticeBasisDist g < δ →
      ∀ (φ : ℝ → ℝ), MonotoneOn φ (Set.Ioi 0) → ConvexOn ℝ (Set.Ioi 0) φ →
        c * r * deriv φ r * (squareShellFinset r).card * latticeBasisDist g ^ 2 ≤
          ∑ δ' ∈ perturbedShellFinset g r, φ (dist δ' deepHole) -
            ∑ z ∈ squareShellFinset r, φ (dist z deepHole) := by
  obtain ⟨δ₀, hδ₀, c, hc, hlin⟩ := theoremOne_linear_local_basisDist r
  refine ⟨min δ₀ (1 / 40), lt_min hδ₀ (by norm_num), c, hc, fun g hg φ hmono hconv ↦ ?_⟩
  have hg_lt0 : latticeBasisDist g < δ₀ := hg.trans_le (min_le_left _ _)
  have hg_lt40 : latticeBasisDist g < 1 / 40 := hg.trans_le (min_le_right _ _)
  have hq_sq := quotLatticeDist_sq_le_of_basisDist_le g (by linarith)
  have hq_le : quotLatticeDist g ≤ 1 / 4 := by
    have hsq : quotLatticeDist g ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      nlinarith [hq_sq, hg_lt40, latticeBasisDist_nonneg g]
    exact (sq_le_sq₀ (quotLatticeDist_nonneg g) (by norm_num)).mp hsq
  by_cases hne : (squareShellFinset r).Nonempty
  · have hr : 0 < r := pos_of_squareShellFinset_nonempty hne
    have hr_int : r ∈ interior (Set.Ioi (0 : ℝ)) := by rwa [interior_Ioi]
    have hld_nonneg := leftDeriv_nonneg_of_monotoneOn hmono hconv hr
    have hld_le_rd := hconv.leftDeriv_le_rightDeriv_of_mem_interior hr_int
    have hpos := pos_dist_perturbedShellFinset_of_quotLatticeDist_le hq_le r
    have hlin_g := hlin g hg_lt0
    by_cases hdiff : DifferentiableAt ℝ φ r
    · rw [← hdiff.derivWithin (uniqueDiffWithinAt_Ioi r)]
      have hmul := sum_phi_sub_ge_of_subgradient hpos hconv hr (hld_nonneg.trans hld_le_rd)
        hld_le_rd le_rfl hlin_g
      have hrew :
          c * r * derivWithin φ (Set.Ioi r) r * (squareShellFinset r).card *
              latticeBasisDist g ^ 2 =
            derivWithin φ (Set.Ioi r) r *
              (c * r * (squareShellFinset r).card * latticeBasisDist g ^ 2) := by ring
      rw [hrew]; exact hmul
    · rw [deriv_zero_of_not_differentiableAt hdiff]
      simp only [mul_zero, zero_mul]
      have hrd_nonneg : 0 ≤ derivWithin φ (Set.Ioi r) r := hld_nonneg.trans hld_le_rd
      have hmul := sum_phi_sub_ge_of_subgradient hpos hconv hr hrd_nonneg
        hld_le_rd le_rfl hlin_g
      have hnonneg : 0 ≤ derivWithin φ (Set.Ioi r) r *
          (c * r * (squareShellFinset r).card * latticeBasisDist g ^ 2) := by positivity
      exact hnonneg.trans hmul
  · obtain ⟨hsq, hpert⟩ := empty_shell_pert_eq g hne
    simp [hsq, hpert]

/-! ### 6. Non-Vacuity Witness on the Joint Intended Domain -/

/-- Joint intended-domain non-vacuity witness at `r = 1 / √2`,
`g = upperHalfBasisMatrix (1 / 10) 1 one_pos`, and `φ t = t ^ 2`, witnessing positivity of all
hypotheses and strictly positive shell growth for both Euclidean and convex distances. -/
theorem joint_nonvacuity_witness :
    let r : ℝ := 1 / Real.sqrt 2
    let g : SL(2, ℝ) := upperHalfBasisMatrix (1 / 10) 1 one_pos
    let φ : ℝ → ℝ := fun t ↦ t ^ 2
    0 < r ∧ (squareShellFinset r).card = 4 ∧
      0 < quotLatticeDist g ∧ quotLatticeDist g ≤ 1 / 4 ∧
      MonotoneOn φ (Set.Ioi 0) ∧ ConvexOn ℝ (Set.Ioi 0) φ ∧ 0 < deriv φ r ∧
      0 < ∑ δ ∈ perturbedShellFinset g r, dist δ deepHole -
        ∑ z ∈ squareShellFinset r, dist z deepHole ∧
      0 < ∑ δ ∈ perturbedShellFinset g r, φ (dist δ deepHole) -
        ∑ z ∈ squareShellFinset r, φ (dist z deepHole) := by
  intro r g φ
  have hr : 0 < r := by positivity
  have hcard : (squareShellFinset r).card = 4 := card_squareShellFinset_inv_sqrt_two
  have hqd_eq : quotLatticeDist g = 1 / 10 := by
    rw [quotLatticeDist_upperHalfBasisMatrix,
      ← sq_eq_sq₀ (latticeBasisDist_nonneg _) (by norm_num), latticeBasisDist_sq_eq_entries]
    simp only [upperHalfBasisMatrix_apply_zero_zero, upperHalfBasisMatrix_apply_one_zero,
      upperHalfBasisMatrix_apply_zero_one, upperHalfBasisMatrix_apply_one_one, Real.sqrt_one]
    norm_num
  have hqd_pos : 0 < quotLatticeDist g := by rw [hqd_eq]; norm_num
  have hqd_le : quotLatticeDist g ≤ 1 / 4 := by rw [hqd_eq]; norm_num
  have hmono : MonotoneOn φ (Set.Ioi 0) := by
    intro a ha b _ hab
    have ha0 : 0 ≤ a := le_of_lt ha
    exact (sq_le_sq₀ ha0 (ha0.trans hab)).mpr hab
  have hconv : ConvexOn ℝ (Set.Ioi 0) φ :=
    (convexOn_pow 2).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hderiv : deriv φ r = 2 * r := by simp [φ]
  have hderiv_pos : 0 < deriv φ r := by rw [hderiv]; positivity
  have hlin := theoremOne_linear (by linarith : quotLatticeDist g ≤ 1) r
  have hcvx := theoremOne_convex hmono hconv hqd_le r
  have hlin_pos : 0 < (1 / 9 : ℝ) * r * (squareShellFinset r).card * quotLatticeDist g ^ 2 := by
    rw [hcard, hqd_eq]; positivity
  have hcvx_pos :
      0 < (1 / 9 : ℝ) * r * deriv φ r * (squareShellFinset r).card * quotLatticeDist g ^ 2 := by
    rw [hcard, hqd_eq, hderiv]; positivity
  exact ⟨hr, hcard, hqd_pos, hqd_le, hmono, hconv, hderiv_pos,
    hlin_pos.trans_le hlin, hcvx_pos.trans_le hcvx⟩

end

end Papers.arxiv_2212_01929
