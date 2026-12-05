module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paige Helms, "An Extremal Property of the Square Lattice", arXiv:2212.01929v1,
https://arxiv.org/abs/2212.01929. Original paper copyright (c) 2022 Paige Helms, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2212_01929.Hessian
public import Papers.arxiv_2212_01929.MainTheorem
public import Papers.arxiv_2212_01929.SquaredDistance

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Formalized Counterexamples for Source Discrepancies (`arXiv:2212.01929v1`)

Compiling counterexamples on the canonical lattice, matrix, and shell carriers witnessing each
compiled-source statement divergence documented under `## Formalization Notes` in
`Papers/arxiv_2212_01929/README.md`:

1. `erratum_eq_dist2_const_one`: refutation of Theorem 1 (linear distance display) with unit
   multiplicative constant `1` on `upperHalfBasisMatrix x 1 one_pos` (`x ≠ 0`) and `r = 1 / √2`.
2. `erratum_eq_dist3_const_one`: refutation of Theorem 1 convex inequality with unit constant `1`
   for `φ t = t ^ 2` on `upperHalfBasisMatrix x 1 one_pos` (`x ≠ 0`) and `r = 1 / √2`.
3. `erratum_unquotiented_rotation_nonuniform`: failure of a uniform-in-`r` lower bound using the
   unquotiented basis distance `latticeBasisDist` and fixed `deepHole` on pure rotations
   `rotationMatrix θ`.
4. `erratum_lemma1_rot90CW_apply`: mismatch between the clockwise matrix `rot90CW` in Section 2
   and the relation `R v = w` used in the proof of Lemma 1.
5. `erratum_sqHessianMinEig_bound`: discrepancy in the sign and lower bound for `sqHessianMinEig`
   in Section 3.1.
6. `erratum_distHessianDet_literal_at_one_zero` and `erratum_distHessianMinEig_value`:
   discrepancies in the split determinant display, minimum integer eigenvalue, and minimizing
   corner list in Section 3.2.

## Main declarations

- `Papers.arxiv_2212_01929.erratum_eq_dist2_const_one`
- `Papers.arxiv_2212_01929.erratum_eq_dist3_const_one`
- `Papers.arxiv_2212_01929.erratum_unquotiented_rotation_nonuniform`
- `Papers.arxiv_2212_01929.erratum_lemma1_rot90CW_apply`
- `Papers.arxiv_2212_01929.erratum_sqHessianMinEig_bound`
- `Papers.arxiv_2212_01929.erratum_distHessianDet_literal_at_one_zero`
- `Papers.arxiv_2212_01929.erratum_distHessianMinEig_value`

## Source correspondence

See `## Formalization Notes` in `Papers/arxiv_2212_01929/README.md` for line-by-line citations to
`main.tex` (`arXiv:2212.01929v1`) and the corresponding repaired
theorems in `SquaredDistance`, `Hessian`, and `MainTheorem`.
-/

@[expose] public section

namespace Papers.arxiv_2212_01929

open Matrix
open scoped MatrixGroups

noncomputable section

private lemma upperHalf_shear_basisDist (x : ℝ) :
    latticeBasisDist (upperHalfBasisMatrix x 1 one_pos) = |x| := by
  rw [← sq_eq_sq₀ (latticeBasisDist_nonneg _) (abs_nonneg x), latticeBasisDist_sq_eq_entries]
  simp only [upperHalfBasisMatrix_apply_zero_zero, upperHalfBasisMatrix_apply_one_zero,
    upperHalfBasisMatrix_apply_zero_one, upperHalfBasisMatrix_apply_one_one, Real.sqrt_one,
    inv_one, mul_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, zero_add, sq_abs]

private lemma upperHalf_shear_inv_sqrt_two_sum (x : ℝ) :
    ∑ δ' ∈ perturbedShellFinset (upperHalfBasisMatrix x 1 one_pos) (1 / Real.sqrt 2),
        dist δ' deepHole =
      Real.sqrt 2 + Real.sqrt ((x - 1 / 2) ^ 2 + 1 / 4) +
        Real.sqrt ((x + 1 / 2) ^ 2 + 1 / 4) := by
  rw [sum_perturbedShellFinset_eq_sum_coords, squareShellCoords_inv_sqrt_two]
  have h10 : (1, 0) ∉ ({(0, 1), (1, 1)} : Finset (ℤ × ℤ)) := by decide
  have h01 : (0, 1) ∉ ({(1, 1)} : Finset (ℤ × ℤ)) := by decide
  have h00 : (0, 0) ∉ ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) := by decide
  rw [Finset.sum_insert h00, Finset.sum_insert h10, Finset.sum_insert h01, Finset.sum_singleton]
  have hd (k l : ℤ) :
      dist (latticePointOfMatrix (upperHalfBasisMatrix x 1 one_pos) k l) deepHole =
        Real.sqrt (((k : ℝ) + (l : ℝ) * x - 1 / 2) ^ 2 + ((l : ℝ) - 1 / 2) ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, latticePointOfMatrix_upperHalfBasisMatrix]
    simp [Real.dist_eq, sq_abs]
  rw [hd 0 0, hd 1 0, hd 0 1, hd 1 1]
  have h00_val : Real.sqrt (((0 : ℤ) + (0 : ℤ) * x - 1 / 2) ^ 2 + ((0 : ℤ) - 1 / 2) ^ 2) =
      Real.sqrt 2 / 2 := by
    have hrad : (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * x - 1 / 2) ^ 2 + (((0 : ℤ) : ℝ) - 1 / 2) ^ 2 =
        1 / 2 := by norm_num
    rw [hrad, show (1 / 2 : ℝ) = 1 / 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]; ring
  have h10_val : Real.sqrt (((1 : ℤ) + (0 : ℤ) * x - 1 / 2) ^ 2 + ((0 : ℤ) - 1 / 2) ^ 2) =
      Real.sqrt 2 / 2 := by
    have hrad : (((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * x - 1 / 2) ^ 2 + (((0 : ℤ) : ℝ) - 1 / 2) ^ 2 =
        1 / 2 := by norm_num
    rw [hrad, show (1 / 2 : ℝ) = 1 / 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]; ring
  have h01_val : (((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * x - 1 / 2) ^ 2 + ((1 : ℤ) - 1 / 2) ^ 2 =
      (x - 1 / 2) ^ 2 + 1 / 4 := by
    push_cast; ring
  have h11_val : (((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * x - 1 / 2) ^ 2 + ((1 : ℤ) - 1 / 2) ^ 2 =
      (x + 1 / 2) ^ 2 + 1 / 4 := by
    push_cast; ring
  rw [h00_val, h10_val, h01_val, h11_val]
  ring

/-- Unit-constant counterexample for linear shell distance growth: for every `δ > 0`, on
`r = 1 / √2` and the shear `g = upperHalfBasisMatrix x 1 one_pos` (`0 < |x| < δ`), the Euclidean
shell distance increase is strictly less than `r * |A_r| * latticeBasisDist g ^ 2` (and likewise
with `quotLatticeDist g`). -/
theorem erratum_eq_dist2_const_one :
    ∀ δ > 0, ∃ (r : ℝ) (g : SL(2, ℝ)),
      0 < r ∧ (squareShellFinset r).Nonempty ∧
        0 < latticeBasisDist g ∧ latticeBasisDist g < δ ∧
        quotLatticeDist g < δ ∧
        ∑ δ' ∈ perturbedShellFinset g r, dist δ' deepHole -
          ∑ z ∈ squareShellFinset r, dist z deepHole <
        r * (squareShellFinset r).card * latticeBasisDist g ^ 2 := by
  intro δ hδ
  let x : ℝ := min (δ / 2) 1
  have hx_pos : 0 < x := lt_min (half_pos hδ) one_pos
  have hx_lt : x < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let r : ℝ := 1 / Real.sqrt 2
  let g : SL(2, ℝ) := upperHalfBasisMatrix x 1 one_pos
  have hr_pos : 0 < r := by positivity
  have hcard : (squareShellFinset r).card = 4 := card_squareShellFinset_inv_sqrt_two
  have hne : (squareShellFinset r).Nonempty := by
    rw [← Finset.card_pos, hcard]; norm_num
  have hdist : latticeBasisDist g = x := by
    rw [upperHalf_shear_basisDist, abs_of_pos hx_pos]
  have hqdist : quotLatticeDist g = x := by
    rw [quotLatticeDist_upperHalfBasisMatrix, hdist]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  let a : ℝ := (x - 1 / 2) ^ 2 + 1 / 4
  let b : ℝ := (x + 1 / 2) ^ 2 + 1 / 4
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hsum_ab : a + b = 2 * x ^ 2 + 1 := by simp only [a, b]; ring
  have hab_sq : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 4 * x ^ 2 + 2 := by
    have h2 : 2 * Real.sqrt a * Real.sqrt b ≤ a + b := by
      nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    rw [add_pow_two, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    linarith
  have hrhs_gt : 4 * x ^ 2 + 2 < (Real.sqrt 2 + 2 * Real.sqrt 2 * x ^ 2) ^ 2 := by
    have h4 : 0 < x ^ 4 := pow_pos hx_pos 4
    have h2 : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    have hsq_rhs : (Real.sqrt 2 + 2 * Real.sqrt 2 * x ^ 2) ^ 2 = 2 + 8 * x ^ 2 + 8 * x ^ 4 := by
      calc
        (Real.sqrt 2 + 2 * Real.sqrt 2 * x ^ 2) ^ 2
          = Real.sqrt 2 ^ 2 + 4 * Real.sqrt 2 ^ 2 * x ^ 2 + 4 * Real.sqrt 2 ^ 2 * x ^ 4 := by ring
        _ = 2 + 8 * x ^ 2 + 8 * x ^ 4 := by rw [hsq2]; ring
    linarith [hsq_rhs]
  have hsqrt_lt : Real.sqrt a + Real.sqrt b < Real.sqrt 2 + 2 * Real.sqrt 2 * x ^ 2 := by
    by_contra hle
    push Not at hle
    have hsq_le : (Real.sqrt 2 + 2 * Real.sqrt 2 * x ^ 2) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr hle
    linarith
  have hlhs_eq :
      ∑ δ' ∈ perturbedShellFinset g r, dist δ' deepHole -
          ∑ z ∈ squareShellFinset r, dist z deepHole =
        Real.sqrt a + Real.sqrt b - Real.sqrt 2 := by
    rw [upperHalf_shear_inv_sqrt_two_sum, sum_squareShellFinset_dist, hcard]
    have hr4 : (4 : ℝ) * (1 / Real.sqrt 2) = 2 * Real.sqrt 2 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp; rw [hsq2]; ring
    rw [show (4 : ℕ) * r = 2 * Real.sqrt 2 by simpa [r] using hr4]
    ring
  have hrhs_eq : r * (squareShellFinset r).card * latticeBasisDist g ^ 2 =
      2 * Real.sqrt 2 * x ^ 2 := by
    rw [hcard, hdist]
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    simp only [r]
    field_simp
    rw [hsq2]
    ring
  refine ⟨r, g, hr_pos, hne, by linarith, by linarith, by linarith, ?_⟩
  rw [hlhs_eq, hrhs_eq]
  linarith

/-- Unit-constant counterexample for monotone convex shell growth: for `φ t = t ^ 2` on `(0, ∞)`
and any `δ > 0`, on `r = 1 / √2` and `g = upperHalfBasisMatrix x 1 one_pos` (`0 < x < δ`), the
convex shell growth equals `2 x² < 4 x² = r * deriv φ r * |A_r| * latticeBasisDist g ^ 2`. -/
theorem erratum_eq_dist3_const_one :
    let φ : ℝ → ℝ := fun t ↦ t ^ 2
    MonotoneOn φ (Set.Ioi 0) ∧ ConvexOn ℝ (Set.Ioi 0) φ ∧
      ∀ δ > 0, ∃ (r : ℝ) (g : SL(2, ℝ)),
        0 < r ∧ (squareShellFinset r).Nonempty ∧
          0 < latticeBasisDist g ∧ latticeBasisDist g < δ ∧
          quotLatticeDist g < δ ∧
          ∑ δ' ∈ perturbedShellFinset g r, φ (dist δ' deepHole) -
            ∑ z ∈ squareShellFinset r, φ (dist z deepHole) <
          r * deriv φ r * (squareShellFinset r).card * latticeBasisDist g ^ 2 := by
  intro φ
  have hmono : MonotoneOn φ (Set.Ioi 0) := fun a ha b _ hab ↦
    (sq_le_sq₀ ha.le (ha.le.trans hab)).mpr hab
  have hconv : ConvexOn ℝ (Set.Ioi 0) φ :=
    (convexOn_pow 2).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  refine ⟨hmono, hconv, fun δ hδ ↦ ?_⟩
  let x : ℝ := min (δ / 2) 1
  have hx_pos : 0 < x := lt_min (half_pos hδ) one_pos
  have hx_lt : x < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let r : ℝ := 1 / Real.sqrt 2
  let g : SL(2, ℝ) := upperHalfBasisMatrix x 1 one_pos
  have hr_pos : 0 < r := by positivity
  have hcard : (squareShellFinset r).card = 4 := card_squareShellFinset_inv_sqrt_two
  have hne : (squareShellFinset r).Nonempty := by
    rw [← Finset.card_pos, hcard]; norm_num
  have hdist : latticeBasisDist g = x := by
    rw [upperHalf_shear_basisDist, abs_of_pos hx_pos]
  have hqdist : quotLatticeDist g = x := by
    rw [quotLatticeDist_upperHalfBasisMatrix, hdist]
  have hpert_sq :
      ∑ δ' ∈ perturbedShellFinset g r, φ (dist δ' deepHole) = 2 * x ^ 2 + 2 := by
    rw [sum_perturbedShellFinset_eq_sum_coords, squareShellCoords_inv_sqrt_two]
    have h10 : (1, 0) ∉ ({(0, 1), (1, 1)} : Finset (ℤ × ℤ)) := by decide
    have h01 : (0, 1) ∉ ({(1, 1)} : Finset (ℤ × ℤ)) := by decide
    have h00 : (0, 0) ∉ ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) := by decide
    rw [Finset.sum_insert h00, Finset.sum_insert h10, Finset.sum_insert h01, Finset.sum_singleton]
    have hd_sq (k l : ℤ) :
        dist (latticePointOfMatrix g k l) deepHole ^ 2 =
          ((k : ℝ) + (l : ℝ) * x - 1 / 2) ^ 2 + ((l : ℝ) - 1 / 2) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, latticePointOfMatrix_upperHalfBasisMatrix]
      simp [Real.dist_eq, sq_abs]
    simp only [φ, hd_sq]
    norm_num
    ring
  have hbase_sq : ∑ z ∈ squareShellFinset r, φ (dist z deepHole) = 2 := by
    have hcongr : ∑ z ∈ squareShellFinset r, φ (dist z deepHole) =
        ∑ _z ∈ squareShellFinset r, φ r :=
      Finset.sum_congr rfl fun z hz ↦ by
        rw [(mem_squareShell_iff.mp (mem_squareShellFinset_iff.mp hz)).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
    simp only [φ, r, div_pow, one_pow, Real.sq_sqrt two_pos.le]
    norm_num
  have hderiv : deriv φ r = 2 * r := by simp [φ]
  have hrhs : r * deriv φ r * (squareShellFinset r).card * latticeBasisDist g ^ 2 =
      4 * x ^ 2 := by
    rw [hderiv, hcard, hdist, Nat.cast_ofNat]
    have hsq : r ^ 2 = 1 / 2 := by
      simp only [r, div_pow, one_pow, Real.sq_sqrt two_pos.le]
    calc
      r * (2 * r) * 4 * x ^ 2 = 8 * r ^ 2 * x ^ 2 := by ring
      _ = 4 * x ^ 2 := by rw [hsq]; ring
  refine ⟨r, g, hr_pos, hne, by linarith, by linarith, by linarith, ?_⟩
  rw [hpert_sq, hbase_sq, hrhs]
  nlinarith [sq_pos_of_pos hx_pos]

private lemma rotation_pair_upper_bound (θ r : ℝ) (k l : ℤ)
    (hkl : dist (squareLatticePoint k l) deepHole = r) :
    let g := rotationMatrix θ
    let u := 1 - Real.cos θ
    dist (latticePointOfMatrix g k l) deepHole +
        dist (latticePointOfMatrix g (1 - k) (1 - l)) deepHole ≤
      2 * Real.sqrt (r ^ 2 + u) := by
  intro g u
  set z₁ := latticePointOfMatrix g k l - deepHole
  set z₂ := latticePointOfMatrix g (1 - k) (1 - l) - deepHole
  have hsum_sq : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = 2 * (r ^ 2 + u) := by
    have hr_sq : r ^ 2 = ((k : ℝ) - 1 / 2) ^ 2 + ((l : ℝ) - 1 / 2) ^ 2 := by
      rw [← hkl, dist_squareLatticePoint_deepHole_sq]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [z₁, z₂, g, PiLp.sub_apply, latticePointOfMatrix_apply_zero,
      latticePointOfMatrix_apply_one, rotationMatrix_apply_zero_zero,
      rotationMatrix_apply_zero_one, rotationMatrix_apply_one_zero,
      rotationMatrix_apply_one_one, deepHole_apply_zero, deepHole_apply_one, Int.cast_sub,
      Int.cast_one]
    rw [hr_sq]
    simp only [u]
    linear_combination (2 * ((k : ℝ) ^ 2 - k + l ^ 2 - l + 1)) * hcs
  have hAB_sq : (‖z₁‖ + ‖z₂‖) ^ 2 ≤ (2 * Real.sqrt (r ^ 2 + u)) ^ 2 := by
    have hu0 : 0 ≤ u := sub_nonneg.mpr (Real.cos_le_one θ)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : 2 * ‖z₁‖ * ‖z₂‖ ≤ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
      nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖)]
    nlinarith [hsum_sq]
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Real.cos_le_one θ)
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hAB_sq

private lemma sum_perturbedShellFinset_rotation_upper_bound (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∑ δ' ∈ perturbedShellFinset (rotationMatrix θ) r, dist δ' deepHole -
        ∑ z ∈ squareShellFinset r, dist z deepHole ≤
      (1 / (8 * r)) * (squareShellFinset r).card *
        latticeBasisDist (rotationMatrix θ) ^ 2 := by
  let g := rotationMatrix θ
  let u := 1 - Real.cos θ
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Real.cos_le_one θ)
  have hsqrt_le : 2 * Real.sqrt (r ^ 2 + u) - 2 * r ≤ u / r := by
    have hr_le : r ≤ Real.sqrt (r ^ 2 + u) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hden_ge : 2 * r ≤ Real.sqrt (r ^ 2 + u) + r := by linarith
    have hident : (Real.sqrt (r ^ 2 + u) - r) * (Real.sqrt (r ^ 2 + u) + r) = u := by
      rw [show (Real.sqrt (r ^ 2 + u) - r) * (Real.sqrt (r ^ 2 + u) + r) =
          Real.sqrt (r ^ 2 + u) ^ 2 - r ^ 2 by ring, Real.sq_sqrt (by positivity)]
      ring
    have hdiff : Real.sqrt (r ^ 2 + u) - r ≤ u / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (Real.sqrt (r ^ 2 + u) - r) * (2 * r) ≤
          (Real.sqrt (r ^ 2 + u) - r) * (Real.sqrt (r ^ 2 + u) + r) :=
        mul_le_mul_of_nonneg_left hden_ge (sub_nonneg.mpr hr_le)
      linarith [h1, hident]
    linarith [hdiff, show u / r = 2 * (u / (2 * r)) by ring]
  have hbij : ∑ kl ∈ squareShellCoords r,
        dist (latticePointOfMatrix g (1 - kl.1) (1 - kl.2)) deepHole =
      ∑ kl ∈ squareShellCoords r, dist (latticePointOfMatrix g kl.1 kl.2) deepHole := by
    refine Finset.sum_bij (fun kl _ ↦ (1 - kl.1, 1 - kl.2)) (fun kl hkl ↦ ?_)
      (fun a _ b _ hab ↦ ?_) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_squareShellCoords_iff, ← sq_eq_sq₀ dist_nonneg hr.le,
        dist_squareLatticePoint_deepHole_sq]
      have hkl' := mem_squareShellCoords_iff.mp hkl
      rw [← hkl', dist_squareLatticePoint_deepHole_sq]
      push_cast; ring
    · obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ |>.mp hab
      exact Prod.ext (by omega) (by omega)
    · refine ⟨(1 - b.1, 1 - b.2), ?_, by ext <;> omega⟩
      rw [mem_squareShellCoords_iff, ← sq_eq_sq₀ dist_nonneg hr.le,
        dist_squareLatticePoint_deepHole_sq]
      have hb' := mem_squareShellCoords_iff.mp hb
      rw [← hb', dist_squareLatticePoint_deepHole_sq]
      push_cast; ring
  have hsum_le :
      2 * ∑ δ' ∈ perturbedShellFinset g r, dist δ' deepHole ≤
        ∑ _kl ∈ squareShellCoords r, (2 * Real.sqrt (r ^ 2 + u)) := by
    rw [sum_perturbedShellFinset_eq_sum_coords, two_mul]
    conv_lhs =>
      arg 2
      rw [← hbij]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun kl hkl ↦ ?_
    exact rotation_pair_upper_bound θ r kl.1 kl.2 (mem_squareShellCoords_iff.mp hkl)
  rw [Finset.sum_const, nsmul_eq_mul, ← card_squareShellFinset] at hsum_le
  have hsub_le :
      2 * (∑ δ' ∈ perturbedShellFinset g r, dist δ' deepHole -
          ∑ z ∈ squareShellFinset r, dist z deepHole) ≤
        (squareShellFinset r).card * (u / r) := by
    rw [mul_sub, sum_squareShellFinset_dist]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg (squareShellFinset r).card)
    linarith [hsum_le, hmul]
  have hd_sq : latticeBasisDist g ^ 2 = 4 * u := latticeBasisDist_rotationMatrix_sq θ
  have hrhs_eq :
      2 * ((1 / (8 * r)) * (squareShellFinset r).card * latticeBasisDist g ^ 2) =
        (squareShellFinset r).card * (u / r) := by
    rw [hd_sq]
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
    ring
  linarith [hsub_le, hrhs_eq]

/-- Failure of a uniform-in-`r` constant lower bound for the unquotiented basis metric
`latticeBasisDist` with fixed `deepHole` on pure rotations `rotationMatrix θ`: for any `c > 0`
and `δ > 0`, there exist a nonempty shell `A_r` and a non-identity rotation `g = rotationMatrix θ`
with `0 < latticeBasisDist g < δ` whose shell distance growth is strictly less than
`c * r * |A_r| * latticeBasisDist g ^ 2`. -/
theorem erratum_unquotiented_rotation_nonuniform :
    ∀ c > 0, ∀ δ > 0, ∃ (r : ℝ) (g : SL(2, ℝ)),
      0 < r ∧ (squareShellFinset r).Nonempty ∧
        0 < latticeBasisDist g ∧ latticeBasisDist g < δ ∧
        ∑ δ' ∈ perturbedShellFinset g r, dist δ' deepHole -
          ∑ z ∈ squareShellFinset r, dist z deepHole <
        c * r * (squareShellFinset r).card * latticeBasisDist g ^ 2 := by
  intro c hc δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (8 * c) + 1)
  let k : ℤ := (N : ℤ) + 1
  let r : ℝ := dist (squareLatticePoint k 0) deepHole
  have hr_pos : 0 < r :=
    pos_of_mem_squareShellCoords (kl := (k, 0)) (mem_squareShellCoords_iff.mpr rfl)
  have hr_sq : 1 / (8 * c) < r ^ 2 := by
    have hsq_eq : r ^ 2 = ((k : ℝ) - 1 / 2) ^ 2 + (((0 : ℤ) : ℝ) - 1 / 2) ^ 2 :=
      dist_squareLatticePoint_deepHole_sq k 0
    rw [hsq_eq]
    have hk_ge : (N : ℝ) + 1 / 2 = (k : ℝ) - 1 / 2 := by push_cast [k]; ring
    rw [← hk_ge, Int.cast_zero]
    nlinarith [hN, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hshell_ne : (squareShellFinset r).Nonempty :=
    ⟨squareLatticePoint k 0, mem_squareShellFinset_iff.mpr ⟨squareLatticePoint_mem k 0, rfl⟩⟩
  let θ : ℝ := min (1 / 2) (δ / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hδ)
  have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_lt_pi : θ < Real.pi := by linarith [Real.two_le_pi]
  let g : SL(2, ℝ) := rotationMatrix θ
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
  have hd_pos : 0 < latticeBasisDist g := by
    have hd_sq : 0 < latticeBasisDist g ^ 2 := by
      rw [latticeBasisDist_rotationMatrix_sq]; linarith
    exact lt_of_le_of_ne (latticeBasisDist_nonneg g)
      (fun h ↦ by rw [← h] at hd_sq; norm_num at hd_sq)
  have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (half_pos hθ_pos).le
  have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [h2, hsc]
  have hd_lt : latticeBasisDist g < δ := by
    have hd_sq_le : latticeBasisDist g ^ 2 ≤ 2 * θ ^ 2 := by
      rw [latticeBasisDist_rotationMatrix_sq, hcos_eq]
      have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.two_le_pi])
      nlinarith [sq_le_sq₀ hsin_nonneg (by linarith) |>.mpr hsin_le]
    have h2θ_lt : 2 * θ ^ 2 < δ ^ 2 := by
      have hθ_le_d : θ ≤ δ / 2 := min_le_right _ _
      nlinarith
    exact (sq_lt_sq₀ (latticeBasisDist_nonneg g) hδ.le).mp (lt_of_le_of_lt hd_sq_le h2θ_lt)
  have hub := sum_perturbedShellFinset_rotation_upper_bound θ hr_pos
  have hcoef_lt : 1 / (8 * r) < c * r := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul : 1 / 8 < c * r ^ 2 := by
      have := mul_lt_mul_of_pos_left hr_sq hc
      rwa [show c * (1 / (8 * c)) = 1 / 8 by field_simp] at this
    linarith
  have hcard_pos : (0 : ℝ) < (squareShellFinset r).card := Nat.cast_pos.mpr hshell_ne.card_pos
  have hfac_pos : 0 < ((squareShellFinset r).card : ℝ) * latticeBasisDist g ^ 2 :=
    mul_pos hcard_pos (sq_pos_of_pos hd_pos)
  have hrhs_lt :
      (1 / (8 * r)) * (squareShellFinset r).card * latticeBasisDist g ^ 2 <
        c * r * (squareShellFinset r).card * latticeBasisDist g ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right hcoef_lt hfac_pos]
  exact ⟨r, g, hr_pos, hshell_ne, hd_pos, hd_lt, lt_of_le_of_lt hub hrhs_lt⟩

/-- The clockwise rotation matrix `rot90CW = [[0, 1], [-1, 0]]` sends `(1, 0)` to `(0, -1)`
rather than `(0, 1)`. -/
theorem erratum_lemma1_rot90CW_apply :
    WithLp.toLp 2 (rot90CW *ᵥ stdBasisZero.ofLp) ≠ stdBasisOne := by
  intro h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
  simp [mulVec, dotProduct] at h1
  norm_num at h1

/-- Both `4 - (-1 - √5) / 2` and `(9 - √2 + √5) / 2` strictly exceed the true minimum
`sqHessianMinEig 0 0 = (7 - √5) / 2`. -/
theorem erratum_sqHessianMinEig_bound :
    sqHessianMinEig 0 0 = (7 - Real.sqrt 5) / 2 ∧
      sqHessianMinEig 0 0 ≠ 4 - (-1 - Real.sqrt 5) / 2 ∧
      sqHessianMinEig 0 0 < (9 - Real.sqrt 2 + Real.sqrt 5) / 2 := by
  have hval : sqHessianMinEig 0 0 = (7 - Real.sqrt 5) / 2 := by
    rw [sqHessianMinEig_def, sqHessianDiag_def]
    norm_num
    ring
  have hne : sqHessianMinEig 0 0 ≠ 4 - (-1 - Real.sqrt 5) / 2 := by
    rw [hval]
    have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hlt : sqHessianMinEig 0 0 < (9 - Real.sqrt 2 + Real.sqrt 5) / 2 := by
    rw [hval]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt5 : 2 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  exact ⟨hval, hne, hlt⟩

/-- Distributing a leading minus sign across the split second-half numerator of the Hessian
determinant negates the `2 k² (...)` and `- 2 k (...)` blocks; at `(k, l) = (1, 0)` that split
expression evaluates to `-269 / 8 < 0`, whereas `distHessianDet 1 0 = 19 / 8`. -/
theorem erratum_distHessianDet_literal_at_one_zero :
    let k : ℝ := 1
    let l : ℝ := 0
    let D : ℝ := 1 - 2 * k + 2 * k ^ 2 - 2 * l + 2 * l ^ 2
    let n1 : ℝ := 19 - 192 * k ^ 5 + 64 * k ^ 6 - 82 * l + 194 * l ^ 2 -
      304 * l ^ 3 + 320 * l ^ 4 - 192 * l ^ 5 + 64 * l ^ 6 +
      64 * k ^ 4 * (5 - 3 * l + 3 * l ^ 2)
    let n2 : ℝ := 16 * k ^ 3 * (21 - 26 * l + 24 * l ^ 2) +
      2 * k ^ 2 * (121 - 264 * l + 336 * l ^ 2 - 192 * l ^ 3 + 96 * l ^ 4) -
      2 * k * (49 - 144 * l + 216 * l ^ 2 - 176 * l ^ 3 + 96 * l ^ 4)
    n1 / (8 * D ^ 2) - n2 / (8 * D ^ 2) < 0 ∧ distHessianDet 1 0 = 19 / 8 := by
  refine ⟨?_, ?_⟩
  · norm_num
  · exact (distHessianDet_eq_min_iff 1 0).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- The minimum integer eigenvalue of `distHessianMatrix` is `(9 - √5) / (4 √2) ≈ 1.1957`
(attained at all four unit-square corners `(0, 0), (0, 1), (1, 0), (1, 1)`), differing by the outer
factor `1 / 2` from `(9 - √5) / (2 √2)` and exceeding `0.62`. -/
theorem erratum_distHessianMinEig_value :
    distHessianMinEig 0 0 = (9 - Real.sqrt 5) / (4 * Real.sqrt 2) ∧
      distHessianMinEig 0 0 ≠ (9 - Real.sqrt 5) / (2 * Real.sqrt 2) ∧
      (62 / 100 : ℝ) < distHessianMinEig 0 0 ∧
      distHessianMinEig 0 1 = distHessianMinEig 0 0 ∧
      distHessianMinEig 1 0 = distHessianMinEig 0 0 := by
  have h00 : distHessianMinEig 0 0 = (9 - Real.sqrt 5) / (4 * Real.sqrt 2) :=
    (distHessianMinEig_eq_min_iff 0 0).mpr (Or.inl ⟨rfl, rfl⟩)
  have h01 : distHessianMinEig 0 1 = (9 - Real.sqrt 5) / (4 * Real.sqrt 2) :=
    (distHessianMinEig_eq_min_iff 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h10 : distHessianMinEig 1 0 = (9 - Real.sqrt 5) / (4 * Real.sqrt 2) :=
    (distHessianMinEig_eq_min_iff 1 0).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq5_lt : Real.sqrt 5 < 9 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hnum_pos : 0 < 9 - Real.sqrt 5 := by linarith
  have hne : distHessianMinEig 0 0 ≠ (9 - Real.sqrt 5) / (2 * Real.sqrt 2) := by
    rw [h00]
    intro h
    have hmul := congrArg (· * (4 * Real.sqrt 2)) h
    have hs : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
    field_simp at hmul
    linarith
  have hgt : (62 / 100 : ℝ) < distHessianMinEig 0 0 := by
    rw [h00, lt_div_iff₀ (by positivity)]
    have hsq2_lt : Real.sqrt 2 < 142 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq5_lt' : Real.sqrt 5 < 224 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  exact ⟨h00, hne, hgt, h01.trans h00.symm, h10.trans h00.symm⟩

end

end Papers.arxiv_2212_01929
