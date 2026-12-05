module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.SketchedGram
public import Papers.arxiv_2208_06326.SketchedGramConcentration

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.BorelCantelli
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Finite-Sample and Almost-Sure Sketched Gram Concentration (Proposition 1)

This module proves finite-sample uniform sparse and full-grid bilinear concentration bounds for
`W_t^\top W_z - g(t; z) I_p` (`cpreg.tex:861-916`) together with the almost-sure Proposition 1
(`Prop:WtWz`, `cpreg.tex:375-389`) in both uniform-sparsity and sequence forms, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2208_06326.revRow`, `Papers.arxiv_2208_06326.rev_sketchedDesign_transpose_mul`,
  `Papers.arxiv_2208_06326.expectedGramScale_rev`: row-reversal involution and symmetry of
  `W_t^\top W_z` and `g(t; z)`.
* `Papers.arxiv_2208_06326.exists_prop_WtWz_badEvent_bound`: finite-sample uniform sparse bound
  on `W_t^\top W_z - g(t; z) I_p` over `t ∈ [1, n - 1]` and `u ∈ B_0(ℓ)`.
* `Papers.arxiv_2208_06326.exists_allGrid_wtWz_bilinear_badEvent_bound`,
  `Papers.arxiv_2208_06326.exists_burnInGrid_wtWz_bilinear_badEvent_bound`: full-grid and
  burn-in grid scaled bilinear concentration bounds with factor `√(n / (t (n - t)))`.
* `Papers.arxiv_2208_06326.prop_WtWz_uniform_sparsity`,
  `Papers.arxiv_2208_06326.prop_WtWz`: almost-sure asymptotic Proposition 1
  in uniform-in-sparsity (`∀ ℓ ∈ [1, p]`) and sequence `(v p, ℓ p)` forms.

## Source correspondence

* `cpreg.tex`:
  * Lines 375–389: `prop_WtWz_uniform_sparsity`, `prop_WtWz`.
  * Lines 861–916 (`\label{Prop:WtWz}` proof): `exists_prop_WtWz_badEvent_bound`,
    `exists_allGrid_wtWz_bilinear_badEvent_bound`,
    `exists_burnInGrid_wtWz_bilinear_badEvent_bound`.

## Formalization Notes

None in this module (in `cpreg.tex:903, 913`, the bound has `p` under the square root whereas
`cpreg.tex:386` states `√(ℓ n log p)`, and `cpreg.tex:897` writes `p^{-7}` in place of `p^{-6}`;
the sharp `O(√(ℓ n log p))` and `p^{-6}` bounds of `cpreg.tex:386` are proved here).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Row-Reversal Symmetry and Partial-Gram / Sketched-Gram Identities -/

/-- Row-reversal permutation `i ↦ n - 1 - i` on `Fin n`. -/
def revRow (n : ℕ) : Fin n → Fin n := fun i ↦ ⟨n - 1 - i.val, by omega⟩

@[simp]
theorem revRow_apply (n : ℕ) (i : Fin n) : (revRow n i).val = n - 1 - i.val := by rfl

/-- Row reversal `revRow n` is an involution on `Fin n`. -/
theorem revRow_involutive (n : ℕ) : Function.Involutive (revRow n) := fun i ↦ by
  ext; dsimp [revRow]; omega

/-- Row reversal `revRow n` is injective on `Fin n`. -/
theorem revRow_injective (n : ℕ) : Function.Injective (revRow n) :=
  (revRow_involutive n).injective

private def revPermMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (revRow n) id

private theorem revPermMat_props (n : ℕ) :
    (revPermMat n)ᵀ = revPermMat n ∧ revPermMat n * revPermMat n = 1 ∧
      ∀ {p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ),
        revPermMat n * X = X.submatrix (revRow n) id := by
  have hsym : (revPermMat n)ᵀ = revPermMat n := by
    ext i j; simp only [revPermMat, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    by_cases h : revRow n j = i
    · subst h; simp [revRow_involutive n j]
    · have h' : revRow n i ≠ j := fun hc ↦ h (by rw [← hc, revRow_involutive n])
      simp [h, h']
  have hmul : revPermMat n * revPermMat n = 1 := by
    ext i j
    simp only [revPermMat, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (revRow n i)
      (fun k _ hk ↦ by
        have hk' : revRow n i ≠ k := hk.symm
        simp [hk'])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
    simp [revRow_involutive n i]
  have hact : ∀ {p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ),
      revPermMat n * X = X.submatrix (revRow n) id := fun X ↦ by
    ext i j
    simp only [revPermMat, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (revRow n i)
      (fun k _ hk ↦ by
        have hk' : revRow n i ≠ k := hk.symm
        simp [hk'])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
    simp
  exact ⟨hsym, hmul, fun X ↦ hact X⟩

private theorem revPermMat_conj_signFlipDiag {n s : ℕ} (hsn : s ≤ n) :
    revPermMat n * signFlipDiag n (n - s) * revPermMat n = -signFlipDiag n s := by
  ext i j
  simp only [revPermMat, signFlipDiag_def, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Matrix.diagonal_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single (revRow n j)
    (fun k _ hk ↦ by
      have hk' : revRow n k ≠ j := fun hc ↦ hk (by rw [← hc, revRow_involutive n])
      simp [hk'])
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
  rw [Finset.sum_eq_single (revRow n i)
    (fun l _ hl ↦ by
      have hl' : revRow n i ≠ l := hl.symm
      simp [hl'])
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
  by_cases hij : i = j
  · subst hij
    have hlt : (revRow n i).val < n - s ↔ ¬ i.val < s := by
      dsimp [revRow]; omega
    simp only [revRow_involutive n i, ↓reduceIte, mul_one, hlt]
    split_ifs <;> norm_num
  · have hne : revRow n i ≠ revRow n j := fun h ↦ hij ((revRow_injective n) h)
    simp [hne, hij]

/-- Reversing the rows of `X` reverses time indices `t ↦ n - t`, `z ↦ n - z` while leaving
the canonical sketched Gram product `W_t^\top W_z` invariant whenever `X^\top X` is positive
definite. -/
theorem rev_sketchedDesign_transpose_mul {n p t z : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hpos : (Xᵀ * X).PosDef) (htn : t ≤ n) (hzn : z ≤ n) :
    (sketchedDesign (canonicalSketch (X.submatrix (revRow n) id))
        (X.submatrix (revRow n) id) (n - t))ᵀ *
      sketchedDesign (canonicalSketch (X.submatrix (revRow n) id))
        (X.submatrix (revRow n) id) (n - z) =
      (sketchedDesign (canonicalSketch X) X t)ᵀ * sketchedDesign (canonicalSketch X) X z := by
  set P := revPermMat n
  set Xr := X.submatrix (revRow n) id
  obtain ⟨hPsym, hPP, hPX⟩ := revPermMat_props n
  have hXr_eq : Xr = P * X := (hPX X).symm
  have hgram_eq : Xrᵀ * Xr = Xᵀ * X := by
    rw [hXr_eq, Matrix.transpose_mul, hPsym, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP,
      Matrix.one_mul]
  have hpos_r : (Xrᵀ * Xr).PosDef := hgram_eq ▸ hpos
  have hAr := (isComplementarySketch_canonicalSketch hpos_r).mul_transpose_eq_one_sub hpos_r
  have hA := (isComplementarySketch_canonicalSketch hpos).mul_transpose_eq_one_sub hpos
  have hPsym' : Pᵀ = P := hPsym
  have hPP' : P * P = 1 := hPP
  have hAAt : canonicalSketch Xr * (canonicalSketch Xr)ᵀ =
      P * (canonicalSketch X * (canonicalSketch X)ᵀ) * P := by
    rw [hAr, hA, hgram_eq, hXr_eq]
    calc (1 : Matrix (Fin n) (Fin n) ℝ) - P * X * (Xᵀ * X)⁻¹ * (P * X)ᵀ
        = P * P - P * (X * (Xᵀ * X)⁻¹ * Xᵀ) * P := by
          rw [hPP', Matrix.transpose_mul, hPsym']; simp [Matrix.mul_assoc]
      _ = P * ((1 : Matrix (Fin n) (Fin n) ℝ) - X * (Xᵀ * X)⁻¹ * Xᵀ) * P := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [sketchedDesign_def, sketchedDesign_def, sketchedDesign_def, sketchedDesign_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, signFlipDiag_transpose,
    Matrix.mul_assoc]
  calc Xrᵀ * (signFlipDiag n (n - t) *
        (canonicalSketch Xr * ((canonicalSketch Xr)ᵀ * (signFlipDiag n (n - z) * Xr))))
      = Xᵀ * P * signFlipDiag n (n - t) *
          (P * (canonicalSketch X * (canonicalSketch X)ᵀ) * P) * signFlipDiag n (n - z) *
          (P * X) := by
          rw [← Matrix.mul_assoc (canonicalSketch Xr) (canonicalSketch Xr)ᵀ, hAAt, hXr_eq,
            Matrix.transpose_mul, hPsym']; simp [Matrix.mul_assoc]
    _ = Xᵀ * (P * signFlipDiag n (n - t) * P) * (canonicalSketch X * (canonicalSketch X)ᵀ) *
          (P * signFlipDiag n (n - z) * P) * X := by
          simp [Matrix.mul_assoc]
    _ = Xᵀ * (-signFlipDiag n t) * (canonicalSketch X * (canonicalSketch X)ᵀ) *
          (-signFlipDiag n z) * X := by
          rw [revPermMat_conj_signFlipDiag htn, revPermMat_conj_signFlipDiag hzn]
    _ = Xᵀ * (signFlipDiag n t *
          (canonicalSketch X * ((canonicalSketch X)ᵀ * (signFlipDiag n z * X)))) := by
          simp [Matrix.mul_assoc]

/-- Row-reversal symmetry `g(n - t; n - z) = g(t; z)` for `expectedGramScale` across
`1 ≤ t, z ≤ n - 1`. -/
theorem expectedGramScale_rev {n p z t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n - 1)
    (hz1 : 1 ≤ z) (hzn : z ≤ n - 1) :
    expectedGramScale n p (n - z) (n - t) = expectedGramScale n p z t := by
  have hnt1 : 1 ≤ n - t := by omega
  have hntn : n - t ≤ n - 1 := by omega
  have hnz1 : 1 ≤ n - z := by omega
  have hnzn : n - z ≤ n - 1 := by omega
  rw [expectedGramScale_def, expectedGramScale_def]
  by_cases htz : t ≤ z
  · rcases eq_or_lt_of_le htz with rfl | htz_lt
    · simp only [ht1, le_rfl, and_self, ↓reduceIte, hnt1]
      rw [Nat.cast_sub (by omega : t ≤ n)]; ring
    · have h1 : ¬ (n - t ≤ n - z) := by omega
      have h2 : n - z < n - t := by omega
      simp only [ht1, htz, and_self, ↓reduceIte, h1, and_false, h2, hntn]
      rw [Nat.cast_sub (by omega : z ≤ n), Nat.cast_sub (by omega : t ≤ n)]; ring
  · have hzt : z < t := Nat.lt_of_not_le htz
    have hnt_le : n - t ≤ n - z := by omega
    simp only [htz, and_false, ↓reduceIte, hzt, htn, and_self, hnt1, hnt_le]
    rw [Nat.cast_sub (by omega : z ≤ n), Nat.cast_sub (by omega : t ≤ n)]; ring

private theorem wtWz_decomp_of_posDef {n p t z : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hpos : (Xᵀ * X).PosDef) (ht1 : 1 ≤ t) (htz : t ≤ z) (hzn : z < n) :
    (sketchedDesign (canonicalSketch X) X t)ᵀ * sketchedDesign (canonicalSketch X) X z -
        expectedGramScale n p z t • (1 : Matrix (Fin p) (Fin p) ℝ) =
      (4 * (t : ℝ)) •
        (((1 / (t : ℝ)) • partialGram X 0 t - (1 / (z : ℝ)) • partialGram X 0 z) *
          (partialGram X 0 n)⁻¹ * partialGram X z n) +
      ((4 * (t : ℝ) * (n : ℝ)) / (z : ℝ)) •
        ((4 * (n : ℝ))⁻¹ •
            ((sketchedDesign (canonicalSketch X) X z)ᵀ * sketchedDesign (canonicalSketch X) X z) -
          (((z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3) •
            (1 : Matrix (Fin p) (Fin p) ℝ))) := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hz0 : (z : ℝ) ≠ 0 := by exact_mod_cast (by omega : z ≠ 0)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hcs := isComplementarySketch_canonicalSketch hpos
  have hwtz := sketchedDesign_transpose_mul_of_le hcs hpos htz hzn.le
  have hwzz := sketchedDesign_transpose_mul_of_le hcs hpos le_rfl hzn.le
  have hpn : p ≤ n := by
    by_contra hlt
    have hinj : Function.Injective X.mulVecLin := fun u v huv ↦ by
      by_contra hne
      have hzero : X *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact huv
      have hposv := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 (sub_ne_zero.mpr hne)
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hzero,
        dotProduct_zero] at hposv
      exact lt_irrefl 0 hposv
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle; omega
  have hexp : expectedGramScale n p z t =
      (4 * (t : ℝ) * (n : ℝ) / (z : ℝ)) *
        ((z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3) := by
    rw [expectedGramScale_def]; simp only [ht1, htz, and_self, ↓reduceIte]
    rw [Nat.cast_sub hzn.le, Nat.cast_sub hpn]; field_simp [hz0, hn0]
  rw [hwtz, hwzz, hexp]
  ext j₁ j₂
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    one_div, Matrix.sub_mul, Matrix.smul_mul]
  field_simp [ht0, hz0, hn0]; ring

private theorem wtWz_abs_bilinear_le_of_spectralNorm_lt {n p t z : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hpn : p < n) (ht1 : 1 ≤ t) (htn : t ≤ n - 1) (hzn : z ≤ n)
    (hpos : (Xᵀ * X).PosDef) (hnorm : Matrix.spectralNorm (Xᵀ * X) < 32 * ((n : ℝ) + (p : ℝ)))
    {u v : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) :
    |⟪u, (((sketchedDesign (canonicalSketch X) X t)ᵀ * sketchedDesign (canonicalSketch X) X z) -
        expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ| ≤ 260 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hX_op : Matrix.spectralNorm X ≤ 8 * √(n : ℝ) := by
    have hsq : Matrix.spectralNorm X ^ 2 ≤ (8 * √(n : ℝ)) ^ 2 := by
      rw [← Matrix.spectralNorm_transpose_mul_self, mul_pow, Real.sq_sqrt hn_pos.le]
      have hpn' : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn.le
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
  have horth : (canonicalSketch X).IsOrthonormalCols :=
    (isComplementarySketch_iff.mp (isComplementarySketch_canonicalSketch hpos)).1
  let Wt := sketchedDesign (canonicalSketch X) X t
  let Wz := sketchedDesign (canonicalSketch X) X z
  have hW_inner : ⟪u, (Wtᵀ * Wz).toEuclideanLin v⟫_ℝ =
      ⟪Wt.toEuclideanLin u, Wz.toEuclideanLin v⟫_ℝ := by
    have hmul : (Wtᵀ * Wz).toEuclideanLin v = Wtᵀ.toEuclideanLin (Wz.toEuclideanLin v) := by
      ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp Wtᵀ Wz) i).symm
    rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hW_le : |⟪u, (Wtᵀ * Wz).toEuclideanLin v⟫_ℝ| ≤ 256 * (n : ℝ) := by
    rw [hW_inner]
    have hu_w : ‖Wt.toEuclideanLin u‖ ≤ 8 * √(n : ℝ) :=
      (norm_sketchedDesign_toEuclideanLin_le horth X t u).trans
        ((Matrix.norm_toEuclideanLin_le_spectralNorm X u).trans
          (by nlinarith [mul_le_mul hX_op hu (norm_nonneg u) (by positivity)]))
    have hv_w : ‖Wz.toEuclideanLin v‖ ≤ 8 * √(n : ℝ) :=
      (norm_sketchedDesign_toEuclideanLin_le horth X z v).trans
        ((Matrix.norm_toEuclideanLin_le_spectralNorm X v).trans
          (by rw [hv, mul_one]; exact hX_op))
    calc |⟪Wt.toEuclideanLin u, Wz.toEuclideanLin v⟫_ℝ|
        ≤ ‖Wt.toEuclideanLin u‖ * ‖Wz.toEuclideanLin v‖ := abs_real_inner_le_norm _ _
      _ ≤ (8 * √(n : ℝ)) * (8 * √(n : ℝ)) :=
          mul_le_mul hu_w hv_w (norm_nonneg _) (by positivity)
      _ = 64 * (n : ℝ) := by
          rw [show (8 * √(n : ℝ)) * (8 * √(n : ℝ)) = 64 * (√(n : ℝ)) ^ 2 by ring,
            Real.sq_sqrt hn_pos.le]
      _ ≤ 256 * (n : ℝ) := by linarith
  have hg_le : |expectedGramScale n p z t| ≤ 4 * (n : ℝ) := by
    have hp_lt : (p : ℝ) < (n : ℝ) := by exact_mod_cast hpn
    have hpn_le : (n : ℝ) - (p : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p]
    rw [expectedGramScale_def]
    by_cases htz : t ≤ z
    · simp only [ht1, htz, and_self, ↓reduceIte]
      by_cases hzn : z ≤ n
      · have hz_nn : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
        have hnz_le : (n : ℝ) - (z : ℝ) ≤ (n : ℝ) := by linarith
        have ht_le : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : t ≤ n)
        have hnz_nn : 0 ≤ (n : ℝ) - (z : ℝ) := by
          have : (z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hzn
          linarith
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hn_pos)]
        nlinarith [mul_le_mul ht_le hnz_le hnz_nn hn_pos.le,
          mul_le_mul_of_nonneg_left hpn_le (by positivity : 0 ≤ 4 * (n : ℝ) ^ 2)]
      · have hz_gt : (n : ℝ) < (z : ℝ) := by exact_mod_cast (Nat.lt_of_not_le hzn)
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        have hnp_nn : 0 ≤ (n : ℝ) - (p : ℝ) := by linarith
        have hneg : 4 * (t : ℝ) * ((n : ℝ) - (z : ℝ)) * ((n : ℝ) - (p : ℝ)) / (n : ℝ) ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hnp_nn) (by positivity)
        rw [abs_of_nonpos hneg]; linarith [show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity]
    · have hzt : z < t := Nat.lt_of_not_le htz
      simp only [htz, and_false, ↓reduceIte, hzt, htn, and_self]
      have hnt_le : (n : ℝ) - (t : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hz_le : (z : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : z ≤ n)
      have hnt_nn : 0 ≤ (n : ℝ) - (t : ℝ) := by
        have : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : t ≤ n)
        linarith
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hn_pos)]
      nlinarith [mul_le_mul hz_le hnt_le hnt_nn hn_pos.le,
        mul_le_mul_of_nonneg_left hpn_le (by positivity : 0 ≤ 4 * (n : ℝ) ^ 2)]
  have hlin :
      ((Wtᵀ * Wz) - expectedGramScale n p z t • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin v =
        (Wtᵀ * Wz).toEuclideanLin v - expectedGramScale n p z t • v := by ext i; simp
  rw [hlin, inner_sub_right, inner_smul_right]
  calc |⟪u, (Wtᵀ * Wz).toEuclideanLin v⟫_ℝ - expectedGramScale n p z t * ⟪u, v⟫_ℝ|
      ≤ |⟪u, (Wtᵀ * Wz).toEuclideanLin v⟫_ℝ| + |expectedGramScale n p z t * ⟪u, v⟫_ℝ| :=
        abs_sub _ _
    _ ≤ 256 * (n : ℝ) + 4 * (n : ℝ) := by
        refine add_le_add hW_le ?_
        rw [abs_mul]
        have huv : |⟪u, v⟫_ℝ| ≤ 1 := by
          calc |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * 1 := mul_le_mul hu hv.le (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        exact (mul_le_mul hg_le huv (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    _ = 260 * (n : ℝ) := by ring

/-! ### 2. Finite-Sample Uniform Sparse Bound (`Prop:WtWz`, Non-Asymptotic) -/

private theorem log_p_gt_half {p : ℕ} (hp2 : 2 ≤ p) : (1 / 2 : ℝ) < Real.log (p : ℝ) := by
  have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  exact lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log zero_lt_two h2p)

private theorem exp_neg_mul_le_rpow {p : ℕ} (hp2 : 2 ≤ p) (c : ℝ) :
    Real.exp (-c * Real.log (p : ℝ)) = (p : ℝ) ^ (-c) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [Real.rpow_def_of_pos hp_pos, mul_comm]

private theorem five_exp_p_div_l_pow_le {p ℓ : ℕ} (hp2 : 2 ≤ p) (hℓ1 : 1 ≤ ℓ) :
    (5 * Real.exp 1 * (p : ℝ) / (ℓ : ℝ)) ^ ℓ ≤ (p : ℝ) ^ (5 * (ℓ : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have h16_le : (16 : ℝ) ≤ (p : ℝ) ^ (4 : ℝ) := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (p : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow zero_le_two h2p (by norm_num)
    simpa [show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num] using h1
  have hbase : 5 * Real.exp 1 * (p : ℝ) / (ℓ : ℝ) ≤ (p : ℝ) ^ (5 : ℝ) := by
    have h5e : 5 * Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    have h5e_le : 5 * Real.exp 1 * (p : ℝ) / (ℓ : ℝ) ≤ (p : ℝ) ^ (4 : ℝ) * (p : ℝ) := by
      rw [mul_div_assoc]
      calc (5 * Real.exp 1) * ((p : ℝ) / (ℓ : ℝ))
          ≤ 16 * ((p : ℝ) / (ℓ : ℝ)) := mul_le_mul_of_nonneg_right h5e.le (by positivity)
        _ ≤ 16 * (p : ℝ) :=
            mul_le_mul_of_nonneg_left (div_le_self hp_pos.le (by exact_mod_cast hℓ1)) (by norm_num)
        _ ≤ (p : ℝ) ^ (4 : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right h16_le hp_pos.le
    refine h5e_le.trans_eq ?_
    rw [← Real.rpow_add_one hp_pos.ne']; norm_num
  have hpow := pow_le_pow_left₀ (by positivity) hbase ℓ
  refine hpow.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]

private theorem exists_prop_WtWz_badEvent_le_half {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_wt > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z ℓ : ℕ},
        2 ≤ p → p < n → 1 ≤ ℓ → ℓ ≤ p →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ}, HasLaw X (stdGaussianMatrix n p) μ →
        ∀ {v : EuclideanSpace ℝ (Fin p)}, ‖v‖ = 1 →
        μ.real {ω | ∃ t ∈ Finset.Icc 1 z, ∃ u ∈ sparseUnitBall p ℓ,
          C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) <
            |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
              expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ|} ≤
          5 * Real.exp (-c_exp * (p : ℝ)) + 20 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by
  classical
  obtain ⟨ν_const, hν_pos, c_tail, hc_tail_pos, homega⟩ :=
    exists_gram_inv_and_omegaNu_bound hτ₀ hη₀
  let C_wt : ℝ := max 10400 (8 * ν_const * √11 + 320)
  let c_exp : ℝ := min c_tail 1
  refine ⟨C_wt, by positivity, c_exp, lt_min hc_tail_pos zero_lt_one, ?_⟩
  intro Ω _ μ n p z ℓ hp2 hpn hℓ1 hℓp hη hz_lo hz_hi X hX v hv
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hz_pos_real : (0 : ℝ) < (z : ℝ) := (mul_pos hτ₀ hn_pos).trans_le hz_lo
  have hz1 : 1 ≤ z := Nat.cast_pos.mp hz_pos_real
  have hzn_lt : z < n := by exact_mod_cast (by nlinarith [mul_pos hτ₀ hn_pos] : (z : ℝ) < (n : ℝ))
  have hlog_half : (1 / 2 : ℝ) < Real.log (p : ℝ) := log_p_gt_half hp2
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  let Bad : Set Ω := {ω | ∃ t ∈ Finset.Icc 1 z, ∃ u ∈ sparseUnitBall p ℓ,
    C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) <
      |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
        sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
        expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ|}
  let BadOmegaNu : Set Ω := {ω | ¬ (((X ω)ᵀ * X ω).PosDef ∧
    Matrix.spectralNorm ((partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n) *
      Matrix.spectralNorm (((z : ℝ))⁻¹ • partialGram (X ω) 0 z) ≤ ν_const)}
  have hBadOmegaNu : μ.real BadOmegaNu ≤ 4 * Real.exp (-c_exp * (p : ℝ)) := by
    have h1 := homega hp1 hpn hη hz_lo hz_hi hX
    have hexp : Real.exp (-c_tail * (p : ℝ)) ≤ Real.exp (-c_exp * (p : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left c_tail 1])
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
  let y : ℝ := √(1584 * (ℓ : ℝ) * Real.log (p : ℝ) / (n : ℝ))
  have hsqrt1584 : √(1584 : ℝ) ≤ 40 := by
    rw [show (40 : ℝ) = √(40 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  by_cases hy1 : y ≤ 1
  · have hy_lo : 6 / (n : ℝ) ≤ y := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, Real.sq_sqrt (by positivity), div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
      have h1 : (36 : ℝ) ≤ 1584 * (ℓ : ℝ) * Real.log (p : ℝ) * (n : ℝ) := by
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith [mul_le_mul hℓ_ge1 hlog_half.le (by norm_num) (by positivity)]
      calc (6 : ℝ) ^ 2 * (n : ℝ) = 36 * (n : ℝ) := by ring
        _ ≤ (1584 * (ℓ : ℝ) * Real.log (p : ℝ) * (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hn_pos.le
        _ = 1584 * (ℓ : ℝ) * Real.log (p : ℝ) * (n : ℝ) ^ 2 := by ring
    let BadZ : Set Ω := {ω | ∃ u ∈ sparseUnitBall p ℓ,
      2 * y ≤ |⟪u, (((4 * (n : ℝ))⁻¹ •
        ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z)) -
        (((z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3) •
          (1 : Matrix (Fin p) (Fin p) ℝ))).toEuclideanLin v⟫_ℝ|}
    have hpow_comb : (5 * Real.exp 1 * (p : ℝ) / (ℓ : ℝ)) ^ ℓ *
        Real.exp (-11 * (ℓ : ℝ) * Real.log (p : ℝ)) ≤ (p : ℝ) ^ (-6 : ℝ) := by
      have h1 := five_exp_p_div_l_pow_le hp2 hℓ1
      have h2 : Real.exp (-11 * (ℓ : ℝ) * Real.log (p : ℝ)) = (p : ℝ) ^ (-(11 * (ℓ : ℝ))) := by
        rw [show -11 * (ℓ : ℝ) * Real.log (p : ℝ) = -(11 * (ℓ : ℝ)) * Real.log (p : ℝ) by ring]
        exact exp_neg_mul_le_rpow hp2 (11 * (ℓ : ℝ))
      rw [h2]
      calc (5 * Real.exp 1 * (p : ℝ) / (ℓ : ℝ)) ^ ℓ * (p : ℝ) ^ (-(11 * (ℓ : ℝ)))
          ≤ (p : ℝ) ^ (5 * (ℓ : ℝ)) * (p : ℝ) ^ (-(11 * (ℓ : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp_pos.le _)
        _ = (p : ℝ) ^ (-(6 * (ℓ : ℝ))) := by
            rw [← Real.rpow_add hp_pos]; congr 1; ring
        _ ≤ (p : ℝ) ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    have hBadZ : μ.real BadZ ≤ 16 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by
      have hraw := measureReal_sup_sparseUnitBall_sketchedDesign_gram_bilinear_ge_le hp1 hpn hz1
        hzn_lt hℓ1 hℓp hX hv hy_lo hy1
      have hy_sq : -(n : ℝ) * y ^ 2 / 144 = -11 * (ℓ : ℝ) * Real.log (p : ℝ) := by
        dsimp [y]; rw [Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']; ring
      rw [hy_sq, mul_assoc (16 : ℝ)] at hraw
      have h16 : 16 * ((5 * Real.exp 1 * (p : ℝ) / (ℓ : ℝ)) ^ ℓ *
          Real.exp (-11 * (ℓ : ℝ) * Real.log (p : ℝ))) ≤ 16 * (p : ℝ) ^ (-6 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_comb (by norm_num)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      calc μ.real BadZ ≤ 16 * (p : ℝ) ^ (-6 : ℝ) := hraw.trans h16
        _ ≤ (n : ℝ) * (16 * (p : ℝ) ^ (-6 : ℝ)) := le_mul_of_one_le_left (by positivity) hn_ge1
        _ = 16 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by ring
    obtain ⟨N, hN_sub, hN_card, _, _, hN_abs⟩ :=
      exists_sparseUnitBall_net hℓ1 hℓp (ε := 1 / 2) (by norm_num) (by norm_num)
    rw [show (1 + 2 / (1 / 2 : ℝ)) = 5 by norm_num] at hN_card
    let normU : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun w ↦ if w = 0 then v else ‖w‖⁻¹ • w
    have hnormU_unit : ∀ w : EuclideanSpace ℝ (Fin p), ‖normU w‖ = 1 := fun w ↦ by
      dsimp only [normU]; split_ifs with h0
      · exact hv
      · have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw]
    let x_t : ℕ → ℝ := fun t ↦ ν_const * √(11 * (ℓ : ℝ) * (z : ℝ) * Real.log (p : ℝ)) / (t : ℝ)
    let OmegaNu : Set Ω := {ω |
      Matrix.spectralNorm ((partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n) *
        Matrix.spectralNorm (((z : ℝ))⁻¹ • partialGram (X ω) 0 z) ≤ ν_const}
    let E_pt : ℕ → EuclideanSpace ℝ (Fin p) → Set Ω := fun t u₀ ↦
      {ω | x_t t ≤ ((t : ℝ))⁻¹ *
        |⟪u₀, ((partialGram (X ω) 0 t - ((t : ℝ) / (z : ℝ)) • partialGram (X ω) 0 z) *
          (partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n).toEuclideanLin v⟫_ℝ|}
    let BadS0t_t : ℕ → Set Ω := fun t ↦ ⋃ u₀ ∈ N, E_pt t (normU u₀) ∩ OmegaNu
    let BadS0t : Set Ω := ⋃ t ∈ Finset.Icc 1 z, BadS0t_t t
    have hBadS0t_t : ∀ t ∈ Finset.Icc 1 z, μ.real (BadS0t_t t) ≤ 4 * (p : ℝ) ^ (-6 : ℝ) :=
      fun t ht ↦ by
        obtain ⟨ht1, htz⟩ := Finset.mem_Icc.mp ht
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
        have hxt_nn : 0 ≤ x_t t := by positivity
        have hpt : ∀ u₀ ∈ N, μ.real (E_pt t (normU u₀) ∩ OmegaNu) ≤
            4 * Real.exp (-11 * (ℓ : ℝ) * Real.log (p : ℝ)) := fun u₀ _ ↦ by
          have h4 := measureReal_S0t_S0z_inter_le_four hX hz1 hzn_lt.le ht1 htz
            (hnormU_unit u₀) hv hν_pos hxt_nn
          have hexp_eq : -((t : ℝ) ^ 2 * (x_t t) ^ 2) / ((z : ℝ) * ν_const ^ 2) =
              -11 * (ℓ : ℝ) * Real.log (p : ℝ) := by
            dsimp [x_t]
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
            field_simp [ht_pos.ne', hz_pos_real.ne', hν_pos.ne']
          simpa only [E_pt, OmegaNu, hexp_eq] using h4
        calc μ.real (BadS0t_t t)
            ≤ ∑ u₀ ∈ N, μ.real (E_pt t (normU u₀) ∩ OmegaNu) :=
              measureReal_biUnion_finset_le N _
          _ ≤ ∑ _u₀ ∈ N, 4 * Real.exp (-11 * (ℓ : ℝ) * Real.log (p : ℝ)) :=
              Finset.sum_le_sum hpt
          _ = (N.card : ℝ) * (4 * Real.exp (-11 * (ℓ : ℝ) * Real.log (p : ℝ))) := by simp
          _ ≤ (5 * Real.exp 1 * (p : ℝ) / (ℓ : ℝ)) ^ ℓ *
                (4 * Real.exp (-11 * (ℓ : ℝ) * Real.log (p : ℝ))) :=
              mul_le_mul_of_nonneg_right hN_card (by positivity)
          _ = 4 * ((5 * Real.exp 1 * (p : ℝ) / (ℓ : ℝ)) ^ ℓ *
                Real.exp (-11 * (ℓ : ℝ) * Real.log (p : ℝ))) := by ring
          _ ≤ 4 * (p : ℝ) ^ (-6 : ℝ) := mul_le_mul_of_nonneg_left hpow_comb (by norm_num)
    have hBadS0t : μ.real BadS0t ≤ 4 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by
      have hz_le_n : ((Finset.Icc 1 z).card : ℝ) ≤ (n : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : z + 1 - 1 ≤ n)
      calc μ.real BadS0t
          ≤ ∑ t ∈ Finset.Icc 1 z, μ.real (BadS0t_t t) :=
            measureReal_biUnion_finset_le (Finset.Icc 1 z) _
        _ ≤ ∑ _t ∈ Finset.Icc 1 z, 4 * (p : ℝ) ^ (-6 : ℝ) := Finset.sum_le_sum hBadS0t_t
        _ = ((Finset.Icc 1 z).card : ℝ) * (4 * (p : ℝ) ^ (-6 : ℝ)) := by simp
        _ ≤ (n : ℝ) * (4 * (p : ℝ) ^ (-6 : ℝ)) :=
            mul_le_mul_of_nonneg_right hz_le_n (by positivity)
        _ = 4 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by ring
    have hsub : Bad ⊆ BadOmegaNu ∪ BadZ ∪ BadS0t := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨hnotΩ, hnotZ⟩, hnotS⟩ := hnot
      simp only [BadOmegaNu, Set.mem_ofPred_eq, not_not] at hnotΩ
      obtain ⟨hpos, hnu_le⟩ := hnotΩ
      have hω_nu : ω ∈ OmegaNu := hnu_le
      obtain ⟨t, ht, u, hu, hgt⟩ := hω
      obtain ⟨ht1, htz⟩ := Finset.mem_Icc.mp ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      let A₁ : Matrix (Fin p) (Fin p) ℝ :=
        ((1 / (t : ℝ)) • partialGram (X ω) 0 t - (1 / (z : ℝ)) • partialGram (X ω) 0 z) *
          (partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n
      let A₂ : Matrix (Fin p) (Fin p) ℝ :=
        (4 * (n : ℝ))⁻¹ •
          ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
          (((z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3) •
            (1 : Matrix (Fin p) (Fin p) ℝ))
      have hdecomp_inner : ⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
            expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ =
          (4 * (t : ℝ)) * ⟪u, A₁.toEuclideanLin v⟫_ℝ +
            ((4 * (t : ℝ) * (n : ℝ)) / (z : ℝ)) * ⟪u, A₂.toEuclideanLin v⟫_ℝ := by
        have hm := wtWz_decomp_of_posDef hpos ht1 htz hzn_lt
        rw [hm]
        have hlin :
            ((4 * (t : ℝ)) • A₁ +
                ((4 * (t : ℝ) * (n : ℝ)) / (z : ℝ)) • A₂).toEuclideanLin v =
            (4 * (t : ℝ)) • A₁.toEuclideanLin v +
              ((4 * (t : ℝ) * (n : ℝ)) / (z : ℝ)) • A₂.toEuclideanLin v := by ext j; simp
        rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hA2_bd : |⟪u, A₂.toEuclideanLin v⟫_ℝ| < 2 * y := by
        by_contra hge
        exact hnotZ ⟨u, hu, not_lt.mp hge⟩
      have hterm2_bd : |((4 * (t : ℝ) * (n : ℝ)) / (z : ℝ)) * ⟪u, A₂.toEuclideanLin v⟫_ℝ| ≤
          320 * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
        have hcoeff_nn : 0 ≤ (4 * (t : ℝ) * (n : ℝ)) / (z : ℝ) := by positivity
        have hcoeff_le : (4 * (t : ℝ) * (n : ℝ)) / (z : ℝ) ≤ 4 * (n : ℝ) := by
          rw [div_le_iff₀ hz_pos_real]
          have htz' : (t : ℝ) ≤ (z : ℝ) := by exact_mod_cast htz
          nlinarith
        rw [abs_mul, abs_of_nonneg hcoeff_nn]
        calc ((4 * (t : ℝ) * (n : ℝ)) / (z : ℝ)) * |⟪u, A₂.toEuclideanLin v⟫_ℝ|
            ≤ (4 * (n : ℝ)) * (2 * y) :=
              mul_le_mul hcoeff_le hA2_bd.le (abs_nonneg _) (by positivity)
          _ = 8 * √(1584 * (ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
              dsimp [y]
              rw [show 4 * (n : ℝ) * (2 * √(1584 * (ℓ : ℝ) * Real.log (p : ℝ) / (n : ℝ))) =
                  8 * (√((n : ℝ) ^ 2) * √(1584 * (ℓ : ℝ) * Real.log (p : ℝ) / (n : ℝ))) by
                rw [Real.sqrt_sq hn_pos.le]; ring,
                ← Real.sqrt_mul (sq_nonneg (n : ℝ))]
              congr 2; field_simp [hn_pos.ne']
          _ = (8 * √(1584 : ℝ)) * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
              rw [show 1584 * (ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ) =
                  1584 * ((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) by ring,
                Real.sqrt_mul (by norm_num)]; ring
          _ ≤ (8 * 40) * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
              gcongr
          _ = 320 * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by ring
      have hA1_eq : A₁ = ((t : ℝ))⁻¹ •
          ((partialGram (X ω) 0 t - ((t : ℝ) / (z : ℝ)) • partialGram (X ω) 0 z) *
            (partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n) := by
        have hsub_smul : (1 / (t : ℝ)) • partialGram (X ω) 0 t -
            (1 / (z : ℝ)) • partialGram (X ω) 0 z = ((t : ℝ))⁻¹ •
            (partialGram (X ω) 0 t - ((t : ℝ) / (z : ℝ)) • partialGram (X ω) 0 z) := by
          ext j₁ j₂
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_div]
          field_simp [ht_pos.ne', hz_pos_real.ne']
        dsimp [A₁]; rw [hsub_smul, Matrix.smul_mul, Matrix.smul_mul]
      have hnet_bd : ∀ u₀ ∈ N, |⟪u₀, A₁.toEuclideanLin v⟫_ℝ| ≤ x_t t := fun u₀ hu₀N ↦ by
        by_cases hu0 : u₀ = 0
        · rw [hu0, inner_zero_left, abs_zero]; positivity
        · have hu₀_norm : ‖u₀‖ ≤ 1 :=
            (mem_sparseUnitBall_iff.mp (hN_sub (Finset.mem_coe.mpr hu₀N))).1
          have hnot_pt : ω ∉ E_pt t (normU u₀) ∩ OmegaNu := fun hmem ↦
            hnotS (Set.mem_biUnion ht (Set.mem_biUnion hu₀N hmem))
          have hnot_E : ¬ x_t t ≤ ((t : ℝ))⁻¹ *
              |⟪normU u₀, ((partialGram (X ω) 0 t - ((t : ℝ) / (z : ℝ)) • partialGram (X ω) 0 z) *
                (partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n).toEuclideanLin v⟫_ℝ| :=
            fun hE ↦ hnot_pt ⟨hE, hω_nu⟩
          have hlt_u : |⟪normU u₀, A₁.toEuclideanLin v⟫_ℝ| < x_t t := by
            have hlin : A₁.toEuclideanLin v = ((t : ℝ))⁻¹ •
                ((partialGram (X ω) 0 t - ((t : ℝ) / (z : ℝ)) • partialGram (X ω) 0 z) *
                  (partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n).toEuclideanLin v := by
              rw [hA1_eq]; ext j; simp
            rw [hlin, real_inner_smul_right, abs_mul, abs_inv, abs_of_pos ht_pos]
            exact not_le.mp hnot_E
          have hu_eq : u₀ = ‖u₀‖ • normU u₀ := by
            have hn0 : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
            simp only [normU, hu0, ↓reduceIte, smul_smul, mul_inv_cancel₀ hn0, one_smul]
          calc |⟪u₀, A₁.toEuclideanLin v⟫_ℝ|
              = ‖u₀‖ * |⟪normU u₀, A₁.toEuclideanLin v⟫_ℝ| := by
                conv_lhs => rw [hu_eq, real_inner_smul_left, abs_mul, abs_norm]
            _ ≤ 1 * x_t t := mul_le_mul hu₀_norm hlt_u.le (abs_nonneg _) zero_le_one
            _ = x_t t := one_mul _
      have hu_A1_bd : |⟪u, A₁.toEuclideanLin v⟫_ℝ| ≤ 2 * x_t t := by
        have hdisc := hN_abs A₁ v
        rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hdisc
        have hub : ∀ w ∈ sparseUnitBall p ℓ, |⟪w, A₁.toEuclideanLin v⟫_ℝ| ≤ ‖A₁.toEuclideanLin v‖ :=
          fun w hw ↦ (abs_real_inner_le_norm w _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (mem_sparseUnitBall_iff.mp hw).1)
        have hbdd : BddAbove (Set.range fun w : EuclideanSpace ℝ (Fin p) ↦
            ⨆ (_ : w ∈ sparseUnitBall p ℓ), |⟪w, A₁.toEuclideanLin v⟫_ℝ|) := by
          refine ⟨‖A₁.toEuclideanLin v‖, ?_⟩
          rintro _ ⟨w, rfl⟩
          dsimp only
          by_cases hw : w ∈ sparseUnitBall p ℓ
          · simp only [ciSup_pos hw]; exact hub w hw
          · simp only [ciSup_neg hw, Real.sSup_empty]; exact norm_nonneg _
        have h1 : |⟪u, A₁.toEuclideanLin v⟫_ℝ| ≤
            ⨆ w ∈ sparseUnitBall p ℓ, |⟪w, A₁.toEuclideanLin v⟫_ℝ| := by
          have heq_u : (⨆ (_ : u ∈ sparseUnitBall p ℓ), |⟪u, A₁.toEuclideanLin v⟫_ℝ|) =
              |⟪u, A₁.toEuclideanLin v⟫_ℝ| := by simp only [ciSup_pos hu]
          exact heq_u.symm.trans_le (le_ciSup hbdd u)
        have h2 : (⨆ w ∈ (↑N : Set (EuclideanSpace ℝ (Fin p))), |⟪w, A₁.toEuclideanLin v⟫_ℝ|) ≤
            x_t t := by
          refine ciSup_le fun w ↦ ?_
          by_cases hw : w ∈ (↑N : Set (EuclideanSpace ℝ (Fin p)))
          · simp only [ciSup_pos hw]; exact hnet_bd w (Finset.mem_coe.mp hw)
          · simp only [ciSup_neg hw, Real.sSup_empty]; positivity
        exact h1.trans (hdisc.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
      have hterm1_bd : |(4 * (t : ℝ)) * ⟪u, A₁.toEuclideanLin v⟫_ℝ| ≤
          (8 * ν_const * √11) * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        calc (4 * (t : ℝ)) * |⟪u, A₁.toEuclideanLin v⟫_ℝ|
            ≤ (4 * (t : ℝ)) * (2 * x_t t) :=
              mul_le_mul_of_nonneg_left hu_A1_bd (by positivity)
          _ = 8 * ν_const * √(11 * (ℓ : ℝ) * (z : ℝ) * Real.log (p : ℝ)) := by
              dsimp [x_t]; field_simp [ht_pos.ne']; ring
          _ ≤ 8 * ν_const * √(11 * (ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
              have hz_le_n : (z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hzn_lt.le
              gcongr
          _ = (8 * ν_const * √11) * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
              rw [show 11 * (ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ) =
                  11 * ((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) by ring,
                Real.sqrt_mul (by norm_num)]; ring
      have htot : |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
            expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ| ≤
          C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
        rw [hdecomp_inner]
        refine (abs_add_le _ _).trans ((add_le_add hterm1_bd hterm2_bd).trans ?_)
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
      linarith only [htot, hgt]
    have h4exp : 4 * Real.exp (-c_exp * (p : ℝ)) ≤ 5 * Real.exp (-c_exp * (p : ℝ)) := by
      linarith only [Real.exp_pos (-c_exp * (p : ℝ))]
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
    exact ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl)).trans
        (by linarith only [hBadOmegaNu, hBadZ, hBadS0t, h4exp])
  · have hy_gt : 1 < y := lt_of_not_ge hy1
    let BadSpec : Set Ω := {ω | 32 * ((n : ℝ) + (p : ℝ)) ≤ Matrix.spectralNorm ((X ω)ᵀ * X ω)}
    have hBadSpec : μ.real BadSpec ≤ Real.exp (-c_exp * (p : ℝ)) := by
      have h1 := measureReal_spectralNorm_gram_stdGaussianMatrix_ge_le hn1 hp1 hX
      have hexp : Real.exp (-((n : ℝ) + (p : ℝ))) ≤ Real.exp (-c_exp * (p : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_right c_tail 1])
      exact h1.trans hexp
    have hsub : Bad ⊆ BadOmegaNu ∪ BadSpec := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨hnotΩ, hnotS⟩ := hnot
      simp only [BadOmegaNu, Set.mem_ofPred_eq, not_not] at hnotΩ
      simp only [BadSpec, Set.mem_ofPred_eq, not_le] at hnotS
      obtain ⟨t, ht, u, hu, hgt⟩ := hω
      obtain ⟨ht1, htz⟩ := Finset.mem_Icc.mp ht
      have hdet := wtWz_abs_bilinear_le_of_spectralNorm_lt hpn ht1 (by omega : t ≤ n - 1)
        hzn_lt.le hnotΩ.1 hnotS (mem_sparseUnitBall_iff.mp hu).1 hv
      have hy_sq_eq : y ^ 2 = 1584 * (ℓ : ℝ) * Real.log (p : ℝ) / (n : ℝ) := by
        dsimp [y]; exact Real.sq_sqrt (by positivity)
      have hn_lt : (n : ℝ) < 1584 * (ℓ : ℝ) * Real.log (p : ℝ) := by
        have hsq : 1 < y ^ 2 := by
          rw [← one_pow 2]
          exact pow_lt_pow_left₀ hy_gt zero_le_one (by norm_num)
        rw [hy_sq_eq, one_lt_div hn_pos] at hsq
        exact hsq
      have hn_le_sqrt : (n : ℝ) ≤ 40 * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
        have h1 : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
        have h2 : √(n : ℝ) ≤ √(1584 : ℝ) * √((ℓ : ℝ) * Real.log (p : ℝ)) := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith only [hn_lt])
        calc (n : ℝ) = √(n : ℝ) * √(n : ℝ) := h1
          _ ≤ (√(1584 : ℝ) * √((ℓ : ℝ) * Real.log (p : ℝ))) * √(n : ℝ) :=
              mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
          _ = √(1584 : ℝ) * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
              rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
              congr 2; ring
          _ ≤ 40 * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hsqrt1584 (Real.sqrt_nonneg _)
      have h260 : 260 * (n : ℝ) ≤ C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by
        calc 260 * (n : ℝ) ≤ 260 * (40 * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hn_le_sqrt (by norm_num)
          _ = 10400 * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) := by ring
          _ ≤ C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      linarith only [hdet, h260, hgt]
    have h20nn : 0 ≤ 20 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by positivity
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      ((measureReal_union_le _ _).trans (by linarith only [hBadOmegaNu, hBadSpec, h20nn]))

/-- Finite-sample uniform sparse bilinear concentration for `W_t^\top W_z - g(t; z) I_p` across
all `t ∈ [1, n - 1]` and `u ∈ B_0(ℓ)` (`cpreg.tex:861-916`). -/
theorem exists_prop_WtWz_badEvent_bound {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_wt > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z ℓ : ℕ},
        2 ≤ p → p < n → 1 ≤ ℓ → ℓ ≤ p →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ}, HasLaw X (stdGaussianMatrix n p) μ →
        ∀ {v : EuclideanSpace ℝ (Fin p)}, ‖v‖ = 1 →
        μ.real {ω | ∃ t ∈ Finset.Icc 1 (n - 1), ∃ u ∈ sparseUnitBall p ℓ,
          C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) <
            |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
              expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ|} ≤
          10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by
  obtain ⟨C_wt, hC_wt, c_exp, hc_exp, hhalf⟩ := exists_prop_WtWz_badEvent_le_half hτ₀ hη₀
  refine ⟨C_wt, hC_wt, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z ℓ hp2 hpn hℓ1 hℓp hη hz_lo hz_hi X hX v hv
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hz1 : 1 ≤ z := Nat.cast_pos.mp ((mul_pos hτ₀ hn_pos).trans_le hz_lo)
  have hzn_lt : z < n := by exact_mod_cast (by nlinarith [mul_pos hτ₀ hn_pos] : (z : ℝ) < (n : ℝ))
  let Xr : Ω → Matrix (Fin n) (Fin p) ℝ := fun ω ↦ (X ω).submatrix (revRow n) id
  have hXr : HasLaw Xr (stdGaussianMatrix n p) μ :=
    hasLaw_submatrix_rows_stdGaussianMatrix (revRow_injective n) hX
  let z' : ℕ := n - z
  have hz'_lo : τ₀ * (n : ℝ) ≤ (z' : ℝ) := by
    dsimp [z']; rw [Nat.cast_sub hzn_lt.le]; linarith
  have hz'_hi : (z' : ℝ) ≤ (1 - τ₀) * (n : ℝ) := by
    dsimp [z']; rw [Nat.cast_sub hzn_lt.le]; linarith
  let NullPos : Set Ω := {ω | ¬ ((X ω)ᵀ * X ω).PosDef}
  have hNull_zero : μ.real NullPos = 0 := by
    have hae := ae_posDef_gram_stdGaussianMatrix hpn.le hX
    have h0 : μ NullPos = 0 := by rwa [ae_iff] at hae
    simp [Measure.real, h0]
  let BadLeft : Set Ω := {ω | ∃ t ∈ Finset.Icc 1 z, ∃ u ∈ sparseUnitBall p ℓ,
    C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) <
      |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
        sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
        expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ|}
  let BadRightRev : Set Ω := {ω | ∃ t' ∈ Finset.Icc 1 z', ∃ u ∈ sparseUnitBall p ℓ,
    C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) <
      |⟪u, (((sketchedDesign (canonicalSketch (Xr ω)) (Xr ω) t')ᵀ *
        sketchedDesign (canonicalSketch (Xr ω)) (Xr ω) z') -
        expectedGramScale n p z' t' • 1).toEuclideanLin v⟫_ℝ|}
  have hLeft := hhalf hp2 hpn hℓ1 hℓp hη hz_lo hz_hi hX hv
  have hRight := hhalf hp2 hpn hℓ1 hℓp hη hz'_lo hz'_hi hXr hv
  have hsub : {ω | ∃ t ∈ Finset.Icc 1 (n - 1), ∃ u ∈ sparseUnitBall p ℓ,
      C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) <
        |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
          expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ|} ⊆
      NullPos ∪ (BadLeft ∪ BadRightRev) := by
    intro ω ⟨t, ht, u, hu, hgt⟩
    obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht
    by_cases htz : t ≤ z
    · exact Or.inr (Or.inl ⟨t, Finset.mem_Icc.mpr ⟨ht1, htz⟩, u, hu, hgt⟩)
    · by_cases hpos : ((X ω)ᵀ * X ω).PosDef
      · refine Or.inr (Or.inr ⟨n - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, u, hu, ?_⟩)
        have hW := rev_sketchedDesign_transpose_mul hpos (by omega : t ≤ n) hzn_lt.le
        have hg := expectedGramScale_rev (p := p) ht1 htn hz1 (by omega : z ≤ n - 1)
        dsimp [Xr, z']; rwa [hW, hg]
      · exact Or.inl hpos
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))).trans
      (by linarith))

/-! ### 3. Scaled Full-Grid, Burn-In Grid, and Sparse Vector Helpers -/

/-- Every standard basis vector `e_j` belongs to `sparseUnitBall p ℓ` whenever `1 ≤ ℓ`. -/
theorem single_mem_sparseUnitBall {p ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : Fin p) :
    (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin p)) ∈ sparseUnitBall p ℓ := by
  rw [mem_sparseUnitBall_iff, l0Norm_def]
  refine ⟨by simp, (Finset.card_le_card (t := {j}) fun i hi ↦ ?_).trans (by simpa using hℓ)⟩
  by_contra hne
  exact (mem_l0Support_iff.mp hi)
    (by simp [show i ≠ j from fun h ↦ hne (h ▸ Finset.mem_singleton_self j)])

/-- Deterministic `ℓ_2`-norm bound on `restrictVec S y` from uniform `B_0(ℓ)` inner-product bounds
whenever `S.card ≤ ℓ`. -/
theorem norm_restrictVec_le_of_forall_sparseUnitBall {p ℓ : ℕ} {S : Finset (Fin p)}
    (hS : S.card ≤ ℓ) {y : EuclideanSpace ℝ (Fin p)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u ∈ sparseUnitBall p ℓ, |⟪u, y⟫_ℝ| ≤ B) :
    ‖restrictVec S y‖ ≤ B := by
  by_cases hy0 : restrictVec S y = 0
  · rw [hy0, norm_zero]; exact hB
  · have hpos : 0 < ‖restrictVec S y‖ := norm_pos_iff.mpr hy0
    let u : EuclideanSpace ℝ (Fin p) := ‖restrictVec S y‖⁻¹ • restrictVec S y
    have hu_mem : u ∈ sparseUnitBall p ℓ := mem_sparseUnitBall_iff.mpr ⟨by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'],
      (l0Norm_smul_le _ _).trans ((l0Norm_restrictVec_le S y).trans hS)⟩
    have hinner : ⟪u, y⟫_ℝ = ‖restrictVec S y‖ := by
      have hid : ⟪restrictVec S y, y⟫_ℝ = ‖restrictVec S y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, restrictVec_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hj]
      dsimp only [u]
      rw [real_inner_smul_left, hid, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    exact hinner ▸ (le_abs_self _).trans (h u hu_mem)

/-- Full-grid scaled bilinear concentration bound with factor `√(n / (t (n - t))) ≤ √2` across
`t ∈ [1, n - 1]` (`Prop:WtWz`). -/
theorem exists_allGrid_wtWz_bilinear_badEvent_bound {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_all > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z ℓ : ℕ},
        2 ≤ p → p < n → 1 ≤ ℓ → ℓ ≤ p →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ}, HasLaw X (stdGaussianMatrix n p) μ →
        ∀ {v : EuclideanSpace ℝ (Fin p)}, ‖v‖ = 1 →
        μ.real {ω | ∃ t ∈ Finset.Icc 1 (n - 1), ∃ u ∈ sparseUnitBall p ℓ,
          C_all * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) <
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
                expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ|} ≤
          10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by
  obtain ⟨C_wt, hC_wt, c_exp, hc_exp, hbound⟩ := exists_prop_WtWz_badEvent_bound hτ₀ hη₀
  refine ⟨√2 * C_wt, by positivity, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z ℓ hp2 hpn hℓ1 hℓp hη hz_lo hz_hi X hX v hv
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    (hbound hp2 hpn hℓ1 hℓp hη hz_lo hz_hi hX hv)
  rintro ω ⟨t, ht, u, hu, hgt⟩
  refine ⟨t, ht, u, hu, ?_⟩
  obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht
  have ht_lt : t < n := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := sub_pos.mpr (by exact_mod_cast ht_lt)
  have hnt_ge1 : (1 : ℝ) ≤ (n : ℝ) - (t : ℝ) := by
    rw [← Nat.cast_sub ht_lt.le]; exact_mod_cast (by omega : 1 ≤ n - t)
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have h2tn : (n : ℝ) ≤ 2 * ((t : ℝ) * ((n : ℝ) - (t : ℝ))) := by
    rcases le_or_gt t (n - t) with hle | hgt'
    · have hle' : (t : ℝ) ≤ (n : ℝ) - (t : ℝ) := by
        rw [← Nat.cast_sub ht_lt.le]; exact_mod_cast hle
      nlinarith
    · have hgt'' : (n : ℝ) - (t : ℝ) < (t : ℝ) := by
        rw [← Nat.cast_sub ht_lt.le]; exact_mod_cast hgt'
      nlinarith
  have hsqrt_le : √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) ≤ √2 :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (mul_pos ht_pos hnt_pos)).mpr (by linarith))
  by_contra hle
  have hmul := mul_le_mul hsqrt_le (not_lt.mp hle) (abs_nonneg _) (Real.sqrt_nonneg 2)
  linarith [show √2 * (C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ))) =
    (√2 * C_wt) * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ)) by ring]

/-- Burn-in grid scaled bilinear concentration bound with factor `√(n / (t (n - t)))`, reducing
`√((ℓ : ℝ) * (n : ℝ) * log p)` to `√((ℓ : ℝ) * log p)` on `burnInGrid n α`. -/
theorem exists_burnInGrid_wtWz_bilinear_badEvent_bound {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_wt > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z ℓ : ℕ} {α : ℝ},
        0 < α → α < 1 / 2 →
        2 ≤ p → p < n → 1 ≤ ℓ → ℓ ≤ p →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ}, HasLaw X (stdGaussianMatrix n p) μ →
        ∀ {v : EuclideanSpace ℝ (Fin p)}, ‖v‖ = 1 →
        μ.real {ω | ∃ t ∈ burnInGrid n α, ∃ u ∈ sparseUnitBall p ℓ,
          (C_wt / √(α * (1 - α))) * √((ℓ : ℝ) * Real.log (p : ℝ)) <
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
                expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ|} ≤
          10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by
  obtain ⟨C_wt, hC_wt, c_exp, hc_exp, hbound⟩ := exists_prop_WtWz_badEvent_bound hτ₀ hη₀
  refine ⟨C_wt, hC_wt, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z ℓ α hα0 hα_half hp2 hpn hℓ1 hℓp hη hz_lo hz_hi X hX v hv
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    (hbound hp2 hpn hℓ1 hℓp hη hz_lo hz_hi hX hv)
  rintro ω ⟨t, ht, u, hu, hgt⟩
  refine ⟨t, Finset.mem_Icc.mpr (mem_burnInGrid_iff.mp ht).1, u, hu, ?_⟩
  obtain ⟨⟨ht1, htn⟩, ht_lo, ht_hi⟩ := mem_burnInGrid_iff.mp ht
  have ht_lt : t < n := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := sub_pos.mpr (by exact_mod_cast ht_lt)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hquad : α * (1 - α) * (n : ℝ) ^ 2 ≤ (t : ℝ) * ((n : ℝ) - (t : ℝ)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht_lo) (show 0 ≤ (1 - α) * (n : ℝ) - (t : ℝ) by linarith)]
  have hsqrt_le : √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) ≤
      1 / (√(α * (1 - α)) * √(n : ℝ)) := by
    rw [show 1 / (√(α * (1 - α)) * √(n : ℝ)) = √(1 / (α * (1 - α) * (n : ℝ))) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul hα_prod_pos.le]]
    refine Real.sqrt_le_sqrt ((div_le_div_iff₀ (mul_pos ht_pos hnt_pos) (by positivity)).mpr ?_)
    nlinarith
  by_contra hle
  have hmul := mul_le_mul hsqrt_le (not_lt.mp hle) (abs_nonneg _) (by positivity)
  have heq : (1 / (√(α * (1 - α)) * √(n : ℝ))) *
        (C_wt * √((ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ))) =
      (C_wt / √(α * (1 - α))) * √((ℓ : ℝ) * Real.log (p : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    rw [show (ℓ : ℝ) * (n : ℝ) * Real.log (p : ℝ) = (n : ℝ) * ((ℓ : ℝ) * Real.log (p : ℝ)) by
      ring, Real.sqrt_mul hn_pos.le]
    field_simp [(Real.sqrt_pos.mpr hα_prod_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
  linarith [heq]

/-! ### 4. Almost-Sure Proposition 1 (`Prop:WtWz`, `cpreg.tex:375-389`) -/

private theorem summable_nat_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℕ ↦ (p : ℝ) * Real.exp (-c * (p : ℝ))) := by
  have hdom : ∀ p : ℕ, (p : ℝ) * Real.exp (-c * (p : ℝ)) ≤
      (2 / c) * (Real.exp (-(c / 2))) ^ p := fun p ↦ by
    have hlin : (c / 2) * (p : ℝ) ≤ Real.exp ((c / 2) * (p : ℝ)) := by
      linarith [Real.add_one_le_exp ((c / 2) * (p : ℝ))]
    have hp_le : (p : ℝ) ≤ (2 / c) * Real.exp ((c / 2) * (p : ℝ)) := by
      calc (p : ℝ) = (2 / c) * ((c / 2) * (p : ℝ)) := by field_simp [hc.ne']
        _ ≤ (2 / c) * Real.exp ((c / 2) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
    calc (p : ℝ) * Real.exp (-c * (p : ℝ))
        ≤ (2 / c) * Real.exp ((c / 2) * (p : ℝ)) * Real.exp (-c * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hp_le (Real.exp_nonneg _)
      _ = (2 / c) * Real.exp (-(c / 2) * (p : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = (2 / c) * (Real.exp (-(c / 2))) ^ p := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hlt1 : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact Summable.of_nonneg_of_le (fun p ↦ by positivity) hdom
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hlt1).mul_left (2 / c))

private theorem summable_nat_rpow_neg_four : Summable (fun p : ℕ ↦ (p : ℝ) ^ (-4 : ℝ)) := by
  have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4)
  refine h.congr fun p ↦ ?_
  by_cases hp : p = 0
  · subst hp; norm_num
  · rw [Real.rpow_neg (Nat.cast_nonneg p)]

/-- Uniform-in-sparsity almost-sure Proposition 1: there exists `C > 0`
depending solely on `(τ, η)` such that almost surely for all sufficiently large `p` and all
`ℓ ∈ [1, p]`, `t ∈ [1, n(p) - 1]`, and `u ∈ B_0(ℓ)`,
`|u^\top (W_t^\top W_z - g(t; z) I_p) v_p| ≤ C √(ℓ n(p) log p)`. -/
theorem prop_WtWz_uniform_sparsity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n z : ℕ → ℕ} {τ η : ℝ} (hreg : IsSingleChangepointRegime n z τ η) :
    ∃ C > 0, ∀ (X : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ),
      (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) →
      ∀ (v : (p : ℕ) → EuclideanSpace ℝ (Fin p)), (∀ᶠ p in atTop, ‖v p‖ = 1) →
      ∀ᵐ ω ∂μ, ∀ᶠ p in atTop, ∀ ℓ ∈ Finset.Icc 1 p, ∀ t ∈ Finset.Icc 1 (n p - 1),
        ∀ u ∈ sparseUnitBall p ℓ,
          |⟪u, (((sketchedDesign (canonicalSketch (X p ω)) (X p ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X p ω)) (X p ω) (z p)) -
            expectedGramScale (n p) p (z p) t • 1).toEuclideanLin (v p)⟫_ℝ| ≤
            C * √((ℓ : ℝ) * (n p : ℝ) * Real.log (p : ℝ)) := by
  rcases isSingleChangepointRegime_iff.mp hreg with
    ⟨hτ0, hτ1, hη0, hη1, hreg_ev, hz_lim, hη_lim⟩
  let τ₀ : ℝ := min τ (1 - τ) / 2
  let η₀ : ℝ := η / 2
  have hτ₀_pos : 0 < τ₀ := by dsimp [τ₀]; positivity
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  obtain ⟨C_wt, hC_wt, c_exp, hc_exp, hbound⟩ := exists_prop_WtWz_badEvent_bound hτ₀_pos hη₀_pos
  refine ⟨C_wt, hC_wt, fun X hX v hv ↦ ?_⟩
  have hp_div_n_lim : Tendsto (fun p : ℕ ↦ (p : ℝ) / (n p : ℝ)) atTop (𝓝 (1 - η)) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hη_lim
    refine h1.congr' ?_
    filter_upwards [hreg_ev, eventually_ge_atTop 1] with p hp hp1
    have hn_pos : (0 : ℝ) < (n p : ℝ) := by
      exact_mod_cast (by have := hp.1; omega : 0 < n p)
    field_simp [hn_pos.ne']; ring
  have hratio_ge : ∀ᶠ (p : ℕ) in atTop, (1 - η) / 2 < (p : ℝ) / (n p : ℝ) :=
    (tendsto_order.mp hp_div_n_lim).1 ((1 - η) / 2) (by linarith)
  have hgood : ∀ᶠ p in atTop,
      2 ≤ p ∧ p < n p ∧ η₀ ≤ ((n p : ℝ) - (p : ℝ)) / (n p : ℝ) ∧
      τ₀ * (n p : ℝ) ≤ (z p : ℝ) ∧ (z p : ℝ) ≤ (1 - τ₀) * (n p : ℝ) ∧
      (n p : ℝ) ≤ (2 / (1 - η)) * (p : ℝ) ∧
      IsGaussianDesign (X p) μ ∧ ‖v p‖ = 1 := by
    have hz1 := (tendsto_order.mp hz_lim).1 τ₀ (by dsimp [τ₀]; linarith [min_le_left τ (1 - τ)])
    have hz2 := (tendsto_order.mp hz_lim).2 (1 - τ₀)
      (by dsimp [τ₀]; linarith [min_le_right τ (1 - τ)])
    have hη1' := (tendsto_order.mp hη_lim).1 η₀ (by dsimp [η₀]; linarith)
    filter_upwards [eventually_ge_atTop 2, hreg_ev, hη1', hz1, hz2, hratio_ge, hX, hv]
      with p hp2 hpn hη_ev hz_ev1 hz_ev2 hr_ev hXp hvp
    have hn_pos : (0 : ℝ) < (n p : ℝ) := by
      exact_mod_cast lt_trans (by omega : 0 < p) hpn.1
    refine ⟨hp2, hpn.1, hη_ev.le, (le_div_iff₀ hn_pos).mp hz_ev1.le,
      (div_le_iff₀ hn_pos).mp hz_ev2.le, ?_, hXp, hvp⟩
    have h1 := (le_div_iff₀ hn_pos).mp hr_ev.le
    have hgap : 0 < 1 - η := by linarith
    calc (n p : ℝ) = (2 / (1 - η)) * (((1 - η) / 2) * (n p : ℝ)) := by field_simp [hgap.ne']
      _ ≤ (2 / (1 - η)) * (p : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [Filter.eventually_atTop] at hgood
  obtain ⟨N₀, hN₀⟩ := hgood
  let Bad : ℕ → Set Ω := fun p ↦
    if N₀ ≤ p then
      {ω | ∃ ℓ ∈ Finset.Icc 1 p, ∃ t ∈ Finset.Icc 1 (n p - 1), ∃ u ∈ sparseUnitBall p ℓ,
        C_wt * √((ℓ : ℝ) * (n p : ℝ) * Real.log (p : ℝ)) <
          |⟪u, (((sketchedDesign (canonicalSketch (X p ω)) (X p ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X p ω)) (X p ω) (z p)) -
            expectedGramScale (n p) p (z p) t • 1).toEuclideanLin (v p)⟫_ℝ|}
    else ∅
  have hBad_bound : ∀ p : ℕ, μ.real (Bad p) ≤
      10 * (p : ℝ) * Real.exp (-c_exp * (p : ℝ)) + (80 / (1 - η)) * (p : ℝ) ^ (-4 : ℝ) :=
    fun p ↦ by
      by_cases hpN : N₀ ≤ p
      · obtain ⟨hp2, hpn, hη_ev, hz_ev1, hz_ev2, hn_le, hXp, hvp⟩ := hN₀ p hpN
        have hBad_eq : Bad p = ⋃ ℓ ∈ Finset.Icc 1 p,
            {ω | ∃ t ∈ Finset.Icc 1 (n p - 1), ∃ u ∈ sparseUnitBall p ℓ,
              C_wt * √((ℓ : ℝ) * (n p : ℝ) * Real.log (p : ℝ)) <
                |⟪u, (((sketchedDesign (canonicalSketch (X p ω)) (X p ω) t)ᵀ *
                  sketchedDesign (canonicalSketch (X p ω)) (X p ω) (z p)) -
                  expectedGramScale (n p) p (z p) t • 1).toEuclideanLin (v p)⟫_ℝ|} := by
          ext ω; simp [Bad, hpN]
        have hpt : ∀ ℓ ∈ Finset.Icc 1 p, μ.real
            {ω | ∃ t ∈ Finset.Icc 1 (n p - 1), ∃ u ∈ sparseUnitBall p ℓ,
              C_wt * √((ℓ : ℝ) * (n p : ℝ) * Real.log (p : ℝ)) <
                |⟪u, (((sketchedDesign (canonicalSketch (X p ω)) (X p ω) t)ᵀ *
                  sketchedDesign (canonicalSketch (X p ω)) (X p ω) (z p)) -
                  expectedGramScale (n p) p (z p) t • 1).toEuclideanLin (v p)⟫_ℝ|} ≤
            10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) :=
          fun ℓ hℓ ↦ by
            obtain ⟨hℓ1, hℓp⟩ := Finset.mem_Icc.mp hℓ
            exact hbound hp2 hpn hℓ1 hℓp hη_ev hz_ev1 hz_ev2
              (isGaussianDesign_iff.mp hXp) hvp
        have hcard : ((Finset.Icc 1 p).card : ℝ) ≤ (p : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : p + 1 - 1 ≤ p)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have hrpow : (p : ℝ) * ((p : ℝ) * (p : ℝ) ^ (-6 : ℝ)) = (p : ℝ) ^ (-4 : ℝ) := by
          have hp6 : (p : ℝ) ^ (-6 : ℝ) = ((p : ℝ) ^ 6)⁻¹ := by
            rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
              Real.rpow_natCast]
          have hp4 : (p : ℝ) ^ (-4 : ℝ) = ((p : ℝ) ^ 4)⁻¹ := by
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
              Real.rpow_natCast]
          rw [hp6, hp4]; field_simp [hp_pos.ne']
        have hsum_le : μ.real (Bad p) ≤
            (p : ℝ) * (10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ)) := by
          rw [hBad_eq]
          calc μ.real (⋃ ℓ ∈ Finset.Icc 1 p, _)
              ≤ ∑ ℓ ∈ Finset.Icc 1 p, μ.real _ := measureReal_biUnion_finset_le _ _
            _ ≤ ∑ _ℓ ∈ Finset.Icc 1 p,
                  (10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ)) :=
                Finset.sum_le_sum hpt
            _ = ((Finset.Icc 1 p).card : ℝ) *
                  (10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (p : ℝ) *
                  (10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
        calc μ.real (Bad p)
            ≤ 10 * (p : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
                40 * (p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ (-6 : ℝ)) := by linarith
          _ ≤ 10 * (p : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
                40 * (p : ℝ) * (((2 / (1 - η)) * (p : ℝ)) * (p : ℝ) ^ (-6 : ℝ)) := by gcongr
          _ = 10 * (p : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
                (80 / (1 - η)) * ((p : ℝ) * ((p : ℝ) * (p : ℝ) ^ (-6 : ℝ))) := by ring
          _ = 10 * (p : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
                (80 / (1 - η)) * (p : ℝ) ^ (-4 : ℝ) := by rw [hrpow]
      · simp only [Bad, hpN, ↓reduceIte, measureReal_empty]; positivity
  have hsum : Summable (fun p : ℕ ↦ μ.real (Bad p)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) hBad_bound ?_
    exact (((summable_nat_mul_exp_neg hc_exp).mul_left 10).add
      (summable_nat_rpow_neg_four.mul_left (80 / (1 - η)))).congr fun b ↦ by ring
  have hae : ∀ᵐ ω ∂μ, ∀ᶠ p in atTop, ω ∉ Bad p :=
    ae_eventually_notMem ((tsum_measure_ne_top_iff_summable_measureReal Bad).mpr hsum)
  refine hae.mono fun ω hω ↦ ?_
  filter_upwards [hω, eventually_ge_atTop N₀] with p hp_not hpN ℓ hℓ t ht u hu
  by_contra hgt
  exact hp_not (by simpa only [Bad, hpN, ↓reduceIte] using ⟨ℓ, hℓ, t, ht, u, hu, not_le.mp hgt⟩)

/-- **Proposition 1 (`\label{Prop:WtWz}`, `cpreg.tex:375-389`)**: supremum form matching
`\eqref{Eq:sup-WtWz}` for fixed sequence `v p ∈ S^{p-1}` and `ℓ p ∈ [1, p]`. -/
theorem prop_WtWz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n z : ℕ → ℕ} {τ η : ℝ} (hreg : IsSingleChangepointRegime n z τ η) :
    ∃ C > 0, ∀ (X : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ),
      (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) →
      ∀ (v : (p : ℕ) → EuclideanSpace ℝ (Fin p)), (∀ᶠ p in atTop, ‖v p‖ = 1) →
      ∀ (ℓ : ℕ → ℕ), (∀ᶠ p in atTop, 1 ≤ ℓ p ∧ ℓ p ≤ p) →
      ∀ᵐ ω ∂μ, ∀ᶠ p in atTop, ∀ t ∈ Finset.Icc 1 (n p - 1),
        (⨆ u ∈ sparseUnitBall p (ℓ p),
          ⟪u, (((sketchedDesign (canonicalSketch (X p ω)) (X p ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X p ω)) (X p ω) (z p)) -
            expectedGramScale (n p) p (z p) t • 1).toEuclideanLin (v p)⟫_ℝ) ≤
          C * √((ℓ p : ℝ) * (n p : ℝ) * Real.log (p : ℝ)) := by
  obtain ⟨C, hC, hunif⟩ := prop_WtWz_uniform_sparsity (μ := μ) hreg
  refine ⟨C, hC, fun X hX v hv ℓ hℓ ↦ ?_⟩
  filter_upwards [hunif X hX v hv] with ω hω
  filter_upwards [hω, hℓ, eventually_ge_atTop 2] with p hp ⟨hℓ1, hℓp⟩ hp2 t ht
  refine ciSup_le fun u ↦ ?_
  by_cases hu : u ∈ sparseUnitBall p (ℓ p)
  · simp only [ciSup_pos hu]
    exact (le_abs_self _).trans (hp (ℓ p) (Finset.mem_Icc.mpr ⟨hℓ1, hℓp⟩) t ht u hu)
  · have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    simp only [ciSup_neg hu, Real.sSup_empty]
    positivity

end Papers.arxiv_2208_06326

end
