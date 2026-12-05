module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin, Oleg.
   O. Khamisov, Pavel Dvurechensky, Alexander Gasnikov, "Decentralized convex optimization under
   affine constraints for power systems control", arXiv:2203.16686 (v1),
   https://arxiv.org/abs/2203.16686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16686.Algorithm
public import Papers.arxiv_2203_16686.PowerFlow
public import Papers.arxiv_2203_16686.SmoothnessAndBounds

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Section 7 Weighted Lipschitz Constant, Duality Gap, and Ergodic Convergence Rates

Formalization of Section 7 (`main.tex:686-732`) of D. Yarmoshik, A. Rogozin, O. O. Khamisov,
P. Dvurechensky, and A. Gasnikov, *Decentralized convex optimization under affine constraints for
power systems control* (`arXiv:2203.16686v1`).

## Main declarations

- **Six-block weights and `L_ζ`**: `saddleBlockWeights`, `opWeightedLipschitz`,
  `canonicalOpWeightedLipschitz`, and `distSaddleOp_blockWeightedLipschitz`.
- **Violations and consensus**: `coupledViolation`, `sharedViolation`,
  `inner_coupledViolation_coupledResidual_eq_norm_sq`,
  `inner_sharedViolation_sharedResidual_eq_norm_sq`, and `norm_sub_constSharedCopies_avg_le`.
- **Ergodic saddle gap and repaired rates**: `weightedExtragradient_ballAlg_saddle_gap_le_of_step`,
  `weightedExtragradient_ballAlg_saddle_gap_le`, `residual_bounds_of_saddle_gap`,
  `primalObj_sub_distPrimalObj_le`, `primalObj_sub_distPrimalObj_le_const`, `ballAlgWeightedAvg`,
  `decentralized_ergodic_convergence_rates`, `decentralized_ergodic_convergence_rates_centered`,
  and `decentralized_ergodic_convergence_rates_uncentered`.

## Source correspondence

- Section 7 (`main.tex:686-732`) of `main.tex`
  (`arXiv:2203.16686v1`).

## Formalization Notes

- `main.tex:693` prints `2` instead of `√(2l)` in the consensus terms of `L_ζ` and swaps `M` and `R`
  subscripts (`main.tex:708` repeats `\bz` omitting `\tbz`, and `main.tex:710` omits `^2` on `‖z‖`);
  `opWeightedLipschitz` proves the exact `2 * max ...` constant.
- `main.tex:718` substitutes `z = 0` instead of `z = z*`, and `main.tex:720` prints `3 L_ζ / N`
  (covering centered initialization `3 L_ζ / (2 N)`, while uncentered box initialization yields
  `9 L_ζ / (2 N)`).
- `main.tex:724-727` place `σ_min^+` and `λ_min^+` in the numerator while omitting the gradient-norm
  and RHS-bound denominators (`maxGradNormBx`, `l * maxGradNormTx`, `√(2l) * boundGradY`, and
  `√(2l) * boundGradTx`), using `min_k σ_min^+(A^{k⊤}, C^{k⊤})` instead of `σ_min^+(A^⊤, C^⊤)`, and
  omitting positive parts on inequality residuals. Counterexamples and joint convergence witnesses
  appear in `Papers.«arxiv-2203.16686».Witnesses` and
  `Papers.«arxiv-2203.16686».ConvergenceWitnesses`.
-/

public section

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2203_16686

/-! ### 1. Six-Block Weights and Weighted Lipschitz Constant `L_ζ` -/

section WeightedLipschitz

/-- Six-block inverse-squared-radius weights `(r_x⁻², r_{x̃}⁻², r_z⁻², r_y⁻², r_{ỹ}⁻², r_{z̃}⁻²)`
on `Fin 3 ⊕ Fin 3` (`main.tex:708-711`). -/
noncomputable def saddleBlockWeights (r_x r_tbx r_z r_y r_ty r_tz : ℝ) : Fin 3 ⊕ Fin 3 → ℝ
  | .inl 0 => r_x⁻¹ ^ 2 | .inl 1 => r_tbx⁻¹ ^ 2 | .inl 2 => r_z⁻¹ ^ 2
  | .inr 0 => r_y⁻¹ ^ 2 | .inr 1 => r_ty⁻¹ ^ 2  | .inr 2 => r_tz⁻¹ ^ 2

@[simp, grind =] theorem saddleBlockWeights_inl_zero (r_x r_tbx r_z r_y r_ty r_tz : ℝ) :
    saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inl 0) = r_x⁻¹ ^ 2 := by rfl
@[simp, grind =] theorem saddleBlockWeights_inl_one (r_x r_tbx r_z r_y r_ty r_tz : ℝ) :
    saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inl 1) = r_tbx⁻¹ ^ 2 := by rfl
@[simp, grind =] theorem saddleBlockWeights_inl_two (r_x r_tbx r_z r_y r_ty r_tz : ℝ) :
    saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inl 2) = r_z⁻¹ ^ 2 := by rfl
@[simp, grind =] theorem saddleBlockWeights_inr_zero (r_x r_tbx r_z r_y r_ty r_tz : ℝ) :
    saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr 0) = r_y⁻¹ ^ 2 := by rfl
@[simp, grind =] theorem saddleBlockWeights_inr_one (r_x r_tbx r_z r_y r_ty r_tz : ℝ) :
    saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr 1) = r_ty⁻¹ ^ 2 := by rfl
@[simp, grind =] theorem saddleBlockWeights_inr_two (r_x r_tbx r_z r_y r_ty r_tz : ℝ) :
    saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr 2) = r_tz⁻¹ ^ 2 := by rfl

/-- Positivity of `saddleBlockWeights` whenever all six block radii are strictly positive. -/
theorem saddleBlockWeights_pos {r_x r_tbx r_z r_y r_ty r_tz : ℝ}
    (hrx : 0 < r_x) (hrtbx : 0 < r_tbx) (hrz : 0 < r_z)
    (hry : 0 < r_y) (hrty : 0 < r_ty) (hrtz : 0 < r_tz) :
    ∀ idx : Fin 3 ⊕ Fin 3, 0 < saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz idx
  | .inl 0 => pow_pos (inv_pos.mpr hrx) 2 | .inl 1 => pow_pos (inv_pos.mpr hrtbx) 2
  | .inl 2 => pow_pos (inv_pos.mpr hrz) 2 | .inr 0 => pow_pos (inv_pos.mpr hry) 2
  | .inr 1 => pow_pos (inv_pos.mpr hrty) 2 | .inr 2 => pow_pos (inv_pos.mpr hrtz) 2

theorem blockWeightedNormSq_saddleBlockWeights_primal {l : ℕ} {P : DistributedProgram l}
    (r_x r_tbx r_z r_y r_ty r_tz : ℝ) (u : PrimalState P) :
    Optimization.piLpBlockWeightedNormSq
        (fun i ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inl i)) u =
      (‖u 0‖ / r_x) ^ 2 + (‖u 1‖ / r_tbx) ^ 2 + (‖u 2‖ / r_z) ^ 2 := by
  rw [Optimization.piLpBlockWeightedNormSq_def, Fin.sum_univ_three]
  simp [div_eq_mul_inv, mul_pow]; ring

theorem blockWeightedNormSq_saddleBlockWeights_dual {l : ℕ} {P : DistributedProgram l}
    (r_x r_tbx r_z r_y r_ty r_tz : ℝ) (v : DualState P) :
    Optimization.piLpBlockWeightedNormSq
        (fun j ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr j)) v =
      (‖v 0‖ / r_y) ^ 2 + (‖v 1‖ / r_ty) ^ 2 + (‖v 2‖ / r_tz) ^ 2 := by
  rw [Optimization.piLpBlockWeightedNormSq_def, Fin.sum_univ_three]
  simp [div_eq_mul_inv, mul_pow]; ring

theorem blockWeightedDualNormSq_saddleBlockWeights_primal {l : ℕ} {P : DistributedProgram l}
    (r_x r_tbx r_z r_y r_ty r_tz : ℝ) (u : PrimalState P) :
    Optimization.blockWeightedDualNormSq
        (fun i ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inl i)) u =
      r_x ^ 2 * ‖u 0‖ ^ 2 + r_tbx ^ 2 * ‖u 1‖ ^ 2 + r_z ^ 2 * ‖u 2‖ ^ 2 := by
  rw [Optimization.blockWeightedDualNormSq_def, Fin.sum_univ_three]; simp

theorem blockWeightedDualNormSq_saddleBlockWeights_dual {l : ℕ} {P : DistributedProgram l}
    (r_x r_tbx r_z r_y r_ty r_tz : ℝ) (v : DualState P) :
    Optimization.blockWeightedDualNormSq
        (fun j ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr j)) v =
      r_y ^ 2 * ‖v 0‖ ^ 2 + r_ty ^ 2 * ‖v 1‖ ^ 2 + r_tz ^ 2 * ‖v 2‖ ^ 2 := by
  rw [Optimization.blockWeightedDualNormSq_def, Fin.sum_univ_three]; simp

/-- Block-weighted Lipschitz constant `L_ζ` of `distSaddleOp` (`main.tex:688-695`). -/
noncomputable def opWeightedLipschitz {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) (L : Fin l → ℝ) (r_x r_tbx r_z r_y r_ty r_tz : ℝ) : ℝ :=
  let r_xx := Real.sqrt (r_x ^ 2 + r_tbx ^ 2); let r_yy := Real.sqrt (r_y ^ 2 + r_ty ^ 2)
  2 * max (r_xx ^ 2 * smoothLxx L)
    (Real.sqrt 2 * r_xx * r_yy * smoothLxy P + r_tbx * r_tz * ‖W‖ + r_y * r_z * ‖W‖)

theorem opWeightedLipschitz_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) (L : Fin l → ℝ) (r_x r_tbx r_z r_y r_ty r_tz : ℝ) :
    opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz =
      2 * max (Real.sqrt (r_x ^ 2 + r_tbx ^ 2) ^ 2 * smoothLxx L)
        (Real.sqrt 2 * Real.sqrt (r_x ^ 2 + r_tbx ^ 2) * Real.sqrt (r_y ^ 2 + r_ty ^ 2) *
          smoothLxy P + r_tbx * r_tz * ‖W‖ + r_y * r_z * ‖W‖) := by rfl

theorem opWeightedLipschitz_nonneg {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) {L : Fin l → ℝ} (hL : ∀ k, 0 ≤ L k)
    (r_x r_tbx r_z r_y r_ty r_tz : ℝ) :
    0 ≤ opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz :=
  mul_nonneg (by norm_num) (le_max_of_le_left (mul_nonneg (sq_nonneg _) (smoothLxx_nonneg hL)))

/-- Canonical Section 7 weighted Lipschitz constant using Section 6 radii (`main.tex:689-693`). -/
noncomputable def canonicalOpWeightedLipschitz {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (L : Fin l → ℝ) : ℝ :=
  opWeightedLipschitz P W L (stackedPrivateRadius P) (sharedCopiesRadius P) (consRadiusZ P W)
    (dualRadiusY P gX) (dualRadiusTildeY P gTx) (consRadiusTildeZ P W gTx)

theorem canonicalOpWeightedLipschitz_def {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (L : Fin l → ℝ) :
    canonicalOpWeightedLipschitz P W gX gTx L =
      opWeightedLipschitz P W L (stackedPrivateRadius P) (sharedCopiesRadius P) (consRadiusZ P W)
        (dualRadiusY P gX) (dualRadiusTildeY P gTx) (consRadiusTildeZ P W gTx) := by rfl

theorem canonicalOpWeightedLipschitz_eq {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (L : Fin l → ℝ) :
    canonicalOpWeightedLipschitz P W gX gTx L =
      2 * max (primalCombinedRadius P ^ 2 * smoothLxx L)
        (Real.sqrt 2 * primalCombinedRadius P * dualCombinedRadius P gX gTx * smoothLxy P +
          sharedCopiesRadius P * consRadiusTildeZ P W gTx * ‖W‖ +
          dualRadiusY P gX * consRadiusZ P W * ‖W‖) := by
  rw [canonicalOpWeightedLipschitz_def, opWeightedLipschitz_def, primalCombinedRadius_def,
    dualCombinedRadius_def]

theorem canonicalOpWeightedLipschitz_nonneg {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    {L : Fin l → ℝ} (hL : ∀ k, 0 ≤ L k) : 0 ≤ canonicalOpWeightedLipschitz P W gX gTx L :=
  opWeightedLipschitz_nonneg P W hL _ _ _ _ _ _

private lemma two_weighted_sum_le {r₁ r₂ s₁ s₂ a₁ a₂ c₁ c₂ cmax u₁ u₂ L_val : ℝ}
    (hc₁0 : 0 ≤ c₁) (hc₂0 : 0 ≤ c₂) (hc₁ : c₁ ≤ cmax) (hc₂ : c₂ ≤ cmax)
    (hbound : u₁ ^ 2 + u₂ ^ 2 ≤ L_val ^ 2 * ((s₁ * a₁) ^ 2 + (s₂ * a₂) ^ 2)) :
    r₁ ^ 2 * (c₁ * u₁ ^ 2) + r₂ ^ 2 * (c₂ * u₂ ^ 2) ≤
      cmax * (r₁ ^ 2 + r₂ ^ 2) * (L_val ^ 2 * (s₁ ^ 2 + s₂ ^ 2) * (a₁ ^ 2 + a₂ ^ 2)) := by
  have hcmax : 0 ≤ cmax := hc₁0.trans hc₁
  have hr : r₁ ^ 2 * (c₁ * u₁ ^ 2) + r₂ ^ 2 * (c₂ * u₂ ^ 2) ≤
      cmax * (r₁ ^ 2 + r₂ ^ 2) * (u₁ ^ 2 + u₂ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hc₁ (sq_nonneg u₁),
      mul_le_mul_of_nonneg_right hc₂ (sq_nonneg u₂), sq_nonneg r₁, sq_nonneg r₂,
      mul_nonneg hc₁0 (sq_nonneg u₁), mul_nonneg hc₂0 (sq_nonneg u₂)]
  refine hr.trans (mul_le_mul_of_nonneg_left (hbound.trans ?_) (by positivity))
  rw [mul_assoc (L_val ^ 2)]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (s₁ * a₂ - s₂ * a₁)]) (sq_nonneg _)

private lemma opWeightedLipschitz_scalar_ineq
    {r_x r_tbx r_z r_y r_ty r_tz dx dtx dz dy dty dtz ax atx az ay aty atz : ℝ}
    {dgX dgTx dlocAdj dshAdj dlocRes dshRes dy_c dz_c dtx_c dtz_c L_xx L_xy nW : ℝ}
    (hdx : dx = r_x * ax) (hdtx : dtx = r_tbx * atx) (hdz : dz = r_z * az)
    (hdy : dy = r_y * ay) (hdty : dty = r_ty * aty) (hdtz : dtz = r_tz * atz)
    (hrtbx : 0 ≤ r_tbx) (hrz : 0 ≤ r_z) (hry : 0 ≤ r_y) (hrtz : 0 ≤ r_tz)
    (hLxx : 0 ≤ L_xx) (hLxy : 0 ≤ L_xy) (hnW : 0 ≤ nW)
    (hobj : dgX ^ 2 + dgTx ^ 2 ≤ L_xx ^ 2 * (dx ^ 2 + dtx ^ 2))
    (hadj : dlocAdj ^ 2 + dshAdj ^ 2 ≤ L_xy ^ 2 * (dy ^ 2 + dty ^ 2))
    (hres : dlocRes ^ 2 + dshRes ^ 2 ≤ L_xy ^ 2 * (dx ^ 2 + dtx ^ 2))
    (hdyc : dy_c ^ 2 ≤ nW ^ 2 * dy ^ 2) (hdzc : dz_c ^ 2 ≤ nW ^ 2 * dz ^ 2)
    (hdtxc : dtx_c ^ 2 ≤ nW ^ 2 * dtx ^ 2) (hdtzc : dtz_c ^ 2 ≤ nW ^ 2 * dtz ^ 2) :
    r_x ^ 2 * (2 * dgX ^ 2 + 2 * dlocAdj ^ 2) +
      r_tbx ^ 2 * (3 * dgTx ^ 2 + 3 * dshAdj ^ 2 + 3 * dtz_c ^ 2) + r_z ^ 2 * dy_c ^ 2 +
      (r_y ^ 2 * (2 * dlocRes ^ 2 + 2 * dz_c ^ 2) + r_ty ^ 2 * dshRes ^ 2 + r_tz ^ 2 * dtx_c ^ 2) ≤
      (2 * max (Real.sqrt (r_x ^ 2 + r_tbx ^ 2) ^ 2 * L_xx)
        (Real.sqrt 2 * Real.sqrt (r_x ^ 2 + r_tbx ^ 2) * Real.sqrt (r_y ^ 2 + r_ty ^ 2) * L_xy +
          r_tbx * r_tz * nW + r_y * r_z * nW)) ^ 2 *
        ((ax ^ 2 + atx ^ 2 + az ^ 2) + (ay ^ 2 + aty ^ 2 + atz ^ 2)) := by
  set r_xx := Real.sqrt (r_x ^ 2 + r_tbx ^ 2); set r_yy := Real.sqrt (r_y ^ 2 + r_ty ^ 2)
  have hrxx : r_xx ^ 2 = r_x ^ 2 + r_tbx ^ 2 := Real.sq_sqrt (by positivity)
  have hryy : r_yy ^ 2 = r_y ^ 2 + r_ty ^ 2 := Real.sq_sqrt (by positivity)
  set A := Real.sqrt 2 * r_xx * r_yy * L_xy; set B := r_tbx * r_tz * nW
  set C := r_y * r_z * nW; set M₁ := r_xx ^ 2 * L_xx; set M := max M₁ (A + B + C)
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hA2 : A ^ 2 = 2 * r_xx ^ 2 * r_yy ^ 2 * L_xy ^ 2 := by
    dsimp [A]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  have hobj_b : r_x ^ 2 * (2 * dgX ^ 2) + r_tbx ^ 2 * (3 * dgTx ^ 2) ≤
      3 * M₁ ^ 2 * (ax ^ 2 + atx ^ 2) :=
    (two_weighted_sum_le (s₁ := r_x) (s₂ := r_tbx) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (hdx ▸ hdtx ▸ hobj)).trans_eq (by rw [← hrxx]; dsimp [M₁]; ring)
  have hres_b : r_y ^ 2 * (2 * dlocRes ^ 2) + r_ty ^ 2 * dshRes ^ 2 ≤
      A ^ 2 * (ax ^ 2 + atx ^ 2) := by
    have ht := two_weighted_sum_le (r₁ := r_y) (r₂ := r_ty) (s₁ := r_x) (s₂ := r_tbx)
      (c₁ := 2) (c₂ := 1) (cmax := 2) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (hdx ▸ hdtx ▸ hres)
    simpa only [one_mul] using ht.trans_eq (by rw [← hrxx, ← hryy, hA2]; ring)
  have hadj_b : r_x ^ 2 * (2 * dlocAdj ^ 2) + r_tbx ^ 2 * (3 * dshAdj ^ 2) ≤
      (3 / 2 : ℝ) * A ^ 2 * (ay ^ 2 + aty ^ 2) :=
    (two_weighted_sum_le (r₁ := r_x) (r₂ := r_tbx) (s₁ := r_y) (s₂ := r_ty) (by norm_num)
      (by norm_num) (by norm_num) le_rfl (hdy ▸ hdty ▸ hadj)).trans_eq
      (by rw [← hrxx, ← hryy, hA2]; ring)
  have hcdtx : r_tz ^ 2 * dtx_c ^ 2 ≤ B ^ 2 * (ax ^ 2 + atx ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hdtxc (sq_nonneg r_tz)
    have h2 : r_tz ^ 2 * (nW ^ 2 * dtx ^ 2) = B ^ 2 * atx ^ 2 := by rw [hdtx]; dsimp [B]; ring
    nlinarith only [h1, h2, sq_nonneg (B * ax)]
  have hcdy : r_z ^ 2 * dy_c ^ 2 ≤ C ^ 2 * (ay ^ 2 + aty ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hdyc (sq_nonneg r_z)
    have h2 : r_z ^ 2 * (nW ^ 2 * dy ^ 2) = C ^ 2 * ay ^ 2 := by rw [hdy]; dsimp [C]; ring
    nlinarith only [h1, h2, sq_nonneg (C * aty)]
  have hcdz : r_y ^ 2 * (2 * dz_c ^ 2) ≤ 2 * C ^ 2 * az ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdzc
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg r_y))
    have h2 : r_y ^ 2 * (2 * (nW ^ 2 * dz ^ 2)) = 2 * C ^ 2 * az ^ 2 := by
      rw [hdz]; dsimp [C]; ring
    linarith only [h1, h2]
  have hcdtz : r_tbx ^ 2 * (3 * dtz_c ^ 2) ≤ 3 * B ^ 2 * atz ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdtzc
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg r_tbx))
    have h2 : r_tbx ^ 2 * (3 * (nW ^ 2 * dtz ^ 2)) = 3 * B ^ 2 * atz ^ 2 := by
      rw [hdtz]; dsimp [B]; ring
    linarith only [h1, h2]
  have hm1 : M₁ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
  have hm2 : (A + B + C) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
  have hmix : 0 ≤ 2 * A * B + 2 * A * C + 2 * B * C := by positivity
  have hax : (3 * M₁ ^ 2 + A ^ 2 + B ^ 2) * (ax ^ 2 + atx ^ 2) ≤
      (2 * M) ^ 2 * (ax ^ 2 + atx ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hm1, hm2, hmix, sq_nonneg C]) (by positivity)
  have hay : ((3 / 2 : ℝ) * A ^ 2 + C ^ 2) * (ay ^ 2 + aty ^ 2) ≤
      (2 * M) ^ 2 * (ay ^ 2 + aty ^ 2) :=
    mul_le_mul_of_nonneg_right
      (by nlinarith only [hm2, hmix, sq_nonneg A, sq_nonneg B, sq_nonneg C]) (by positivity)
  have haz : (2 * C ^ 2) * az ^ 2 ≤ (2 * M) ^ 2 * az ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by nlinarith only [hm2, hmix, sq_nonneg A, sq_nonneg B, sq_nonneg C]) (sq_nonneg _)
  have hatz : (3 * B ^ 2) * atz ^ 2 ≤ (2 * M) ^ 2 * atz ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by nlinarith only [hm2, hmix, sq_nonneg A, sq_nonneg B, sq_nonneg C]) (sq_nonneg _)
  change _ ≤ (2 * M) ^ 2 * ((ax ^ 2 + atx ^ 2 + az ^ 2) + (ay ^ 2 + aty ^ 2 + atz ^ 2))
  linarith only [hobj_b, hres_b, hadj_b, hcdtx, hcdy, hcdz, hcdtz, hax, hay, haz, hatz]

private lemma commAction_norm_sq_le {l : ℕ} {ι : Type} [Fintype ι] (W : Matrix (Fin l) (Fin l) ℝ)
    (z : PiLp 2 (fun _ : Fin l ↦ EuclideanSpace ℝ ι)) :
    ‖commAction W z‖ ^ 2 ≤ ‖W‖ ^ 2 * ‖z‖ ^ 2 := by
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_commAction_le W z) 2

private lemma norm_add_two_sq_le {E : Type} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_add_three_sq_le {E : Type} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]

/-- **Block-weighted Lipschitz bound for `distSaddleOp`** (`main.tex:695-714`). -/
theorem distSaddleOp_blockWeightedLipschitz {l : ℕ} {P : DistributedProgram l}
    (W : Matrix (Fin l) (Fin l) ℝ) {L : Fin l → ℝ}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L) {r_x r_tbx r_z r_y r_ty r_tz : ℝ}
    (hrx : 0 < r_x) (hrtbx : 0 < r_tbx) (hrz : 0 < r_z)
    (hry : 0 < r_y) (hrty : 0 < r_ty) (hrtz : 0 < r_tz)
    {u₁ u₂ : PrimalState P} (hu₁x : u₁ 0 ∈ privateBoxSet P) (hu₁tx : u₁ 1 ∈ sharedCopiesBox P)
    (hu₂x : u₂ 0 ∈ privateBoxSet P) (hu₂tx : u₂ 1 ∈ sharedCopiesBox P) (v₁ v₂ : DualState P) :
    let w := saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz
    let L_ζ := opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz
    Optimization.blockWeightedDualNormSq (fun i ↦ w (.inl i))
        (distPrimalGrad P W gX gTx u₁ v₁ - distPrimalGrad P W gX gTx u₂ v₂) +
      Optimization.blockWeightedDualNormSq (fun j ↦ w (.inr j))
        (distDualNegGrad P W u₁ v₁ - distDualNegGrad P W u₂ v₂) ≤
      L_ζ ^ 2 * (Optimization.piLpBlockWeightedNormSq (fun i ↦ w (.inl i)) (u₁ - u₂) +
        Optimization.piLpBlockWeightedNormSq (fun j ↦ w (.inr j)) (v₁ - v₂)) := by
  intro w L_ζ
  rw [blockWeightedDualNormSq_saddleBlockWeights_primal,
    blockWeightedDualNormSq_saddleBlockWeights_dual,
    blockWeightedNormSq_saddleBlockWeights_primal, blockWeightedNormSq_saddleBlockWeights_dual]
  let dgX : PrivateSpace P := WithLp.toLp 2 fun k ↦ gX k (u₁ 0 k) (u₁ 1 k) - gX k (u₂ 0 k) (u₂ 1 k)
  let dgTx : SharedCopies P :=
    WithLp.toLp 2 fun k ↦ gTx k (u₁ 0 k) (u₁ 1 k) - gTx k (u₂ 0 k) (u₂ 1 k)
  let dlocAdj : PrivateSpace P := WithLp.toLp 2 fun k ↦ localAdjoint P k (v₁ 0 k - v₂ 0 k)
  let dshAdj : SharedCopies P := WithLp.toLp 2 fun k ↦ sharedAdjoint P (v₁ 1 k - v₂ 1 k)
  let dlocRes : DistDualSpace l P.m P.h :=
    WithLp.toLp 2 fun k ↦ localResidual P k (u₁ 0 k) - localResidual P k (u₂ 0 k)
  let dshRes : DistDualSpace l P.mShared P.hShared :=
    WithLp.toLp 2 fun k ↦ sharedResidual P (u₁ 1 k) - sharedResidual P (u₂ 1 k)
  have he0 : (distPrimalGrad P W gX gTx u₁ v₁ - distPrimalGrad P W gX gTx u₂ v₂) 0 =
      dgX + dlocAdj := by ext k i; simp [dgX, dlocAdj, localAdjoint_sub]; ring
  have he1 : (distPrimalGrad P W gX gTx u₁ v₁ - distPrimalGrad P W gX gTx u₂ v₂) 1 =
      dgTx + dshAdj + commAction W ((v₁ - v₂) 2) := by
    ext k i; simp [dgTx, dshAdj, sharedAdjoint_sub, commAction_sub]; ring
  have he2 : (distPrimalGrad P W gX gTx u₁ v₁ - distPrimalGrad P W gX gTx u₂ v₂) 2 =
      commAction W ((v₁ - v₂) 0) := by ext k i; simp [commAction_sub]
  have he3 : (distDualNegGrad P W u₁ v₁ - distDualNegGrad P W u₂ v₂) 0 =
      -(dlocRes + commAction W ((u₁ - u₂) 2)) := by ext k r; simp [dlocRes, commAction_sub]; ring
  have he4 : (distDualNegGrad P W u₁ v₁ - distDualNegGrad P W u₂ v₂) 1 = -dshRes := by
    ext k r; simp [dshRes]; ring
  have he5 : (distDualNegGrad P W u₁ v₁ - distDualNegGrad P W u₂ v₂) 2 =
      -commAction W ((u₁ - u₂) 1) := by ext k r; simp [commAction_sub]; ring
  have hb0 := mul_le_mul_of_nonneg_left (norm_add_two_sq_le dgX dlocAdj) (sq_nonneg r_x)
  have hb1 := mul_le_mul_of_nonneg_left
    (norm_add_three_sq_le dgTx dshAdj (commAction W ((v₁ - v₂) 2))) (sq_nonneg r_tbx)
  have hb3 := mul_le_mul_of_nonneg_left
    (norm_add_two_sq_le dlocRes (commAction W ((u₁ - u₂) 2))) (sq_nonneg r_y)
  rw [← he0] at hb0; rw [← he1] at hb1; rw [← norm_neg (dlocRes + _), ← he3] at hb3
  have hb2 : r_z ^ 2 * ‖(distPrimalGrad P W gX gTx u₁ v₁ -
      distPrimalGrad P W gX gTx u₂ v₂) 2‖ ^ 2 = r_z ^ 2 * ‖commAction W ((v₁ - v₂) 0)‖ ^ 2 := by
    rw [he2]
  have hb4 : r_ty ^ 2 * ‖(distDualNegGrad P W u₁ v₁ - distDualNegGrad P W u₂ v₂) 1‖ ^ 2 =
      r_ty ^ 2 * ‖dshRes‖ ^ 2 := by rw [he4, norm_neg]
  have hb5 : r_tz ^ 2 * ‖(distDualNegGrad P W u₁ v₁ - distDualNegGrad P W u₂ v₂) 2‖ ^ 2 =
      r_tz ^ 2 * ‖commAction W ((u₁ - u₂) 1)‖ ^ 2 := by rw [he5, norm_neg]
  have hscal := opWeightedLipschitz_scalar_ineq
    (mul_div_cancel₀ _ hrx.ne').symm (mul_div_cancel₀ _ hrtbx.ne').symm
    (mul_div_cancel₀ _ hrz.ne').symm (mul_div_cancel₀ _ hry.ne').symm
    (mul_div_cancel₀ _ hrty.ne').symm (mul_div_cancel₀ _ hrtz.ne').symm
    hrtbx.le hrz.le hry.le hrtz.le
    (smoothLxx_nonneg hObj.nonneg_L) (smoothLxy_nonneg P) (norm_nonneg W)
    (by simpa only [PiLp.sub_apply] using norm_sq_primalObjGrad_sub_le hObj hu₁x hu₂x hu₁tx hu₂tx)
    (by simpa only [PiLp.sub_apply] using norm_sq_adjoint_sub_le P (v₁ 0) (v₂ 0) (v₁ 1) (v₂ 1))
    (by simpa only [PiLp.sub_apply] using norm_sq_residual_sub_le P (u₁ 0) (u₂ 0) (u₁ 1) (u₂ 1))
    (commAction_norm_sq_le W ((v₁ - v₂) 0)) (commAction_norm_sq_le W ((u₁ - u₂) 2))
    (commAction_norm_sq_le W ((u₁ - u₂) 1)) (commAction_norm_sq_le W ((v₁ - v₂) 2))
  dsimp only [L_ζ]; rw [opWeightedLipschitz_def]
  exact (add_le_add (add_le_add (add_le_add hb0 hb1) hb2.le)
    (add_le_add (add_le_add hb3 hb4.le) hb5.le)).trans hscal

end WeightedLipschitz

/-! ### 2. Constraint Violation Vectors and Consensus Coercivity -/

section ConstraintViolations

private lemma violation_eq_zero_iff {m h : ℕ} (e : Fin m → ℝ) (q : Fin h → ℝ) :
    WithLp.toLp 2 (Sum.elim e (fun j ↦ max (q j) 0)) = 0 ↔ e = 0 ∧ ∀ j, q j ≤ 0 := by
  refine ⟨fun hz ↦ ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨he, hq⟩ ↦ ?_⟩
  · simpa using congr_fun (congrArg WithLp.ofLp hz) (Sum.inl i)
  · have hj := congr_fun (congrArg WithLp.ofLp hz) (Sum.inr j)
    simp only [PiLp.zero_apply, Sum.elim_inr] at hj; exact (le_max_left (q j) 0).trans hj.le
  · ext (i | j) <;> simp [he, max_eq_right (hq _)]

private lemma inner_violation_eq_norm_sq {m h : ℕ} (e : Fin m → ℝ) (q : Fin h → ℝ) :
    ⟪WithLp.toLp 2 (Sum.elim e (fun j ↦ max (q j) 0)), WithLp.toLp 2 (Sum.elim e q)⟫_ℝ =
      ‖WithLp.toLp 2 (Sum.elim e (fun j ↦ max (q j) 0))‖ ^ 2 := by
  rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp [sq])
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
  rcases le_total (q j) 0 with hj | hj
  · simp [max_eq_right hj]
  · rw [max_eq_left hj]; ring

private lemma violation_norm_sq_eq {m h : ℕ} (e : Fin m → ℝ) (q : Fin h → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim e (fun j ↦ max (q j) 0))‖ ^ 2 =
      ‖WithLp.toLp 2 e‖ ^ 2 + ‖posPartVec q‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  rfl

private lemma violation_le_norm {m h : ℕ} (e : Fin m → ℝ) (q : Fin h → ℝ) :
    ‖WithLp.toLp 2 e‖ ≤ ‖WithLp.toLp 2 (Sum.elim e (fun j ↦ max (q j) 0))‖ ∧
      ‖posPartVec q‖ ≤ ‖WithLp.toLp 2 (Sum.elim e (fun j ↦ max (q j) 0))‖ := by
  have hsq := violation_norm_sq_eq e q
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq ▸ le_add_of_nonneg_right
    (sq_nonneg _)), (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq ▸
    le_add_of_nonneg_left (sq_nonneg _))⟩

/-- Stacked coupled violation `(coupledEqResidual P bx, max(coupledIneqResidual P bx, 0))`
in `dualCone P.m P.h`. -/
def coupledViolation {l : ℕ} (P : DistributedProgram l) (bx : PrivateSpace P) :
    EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
  WithLp.toLp 2 (Sum.elim (coupledEqResidual P bx) (fun j ↦ max (coupledIneqResidual P bx j) 0))

theorem coupledViolation_def {l : ℕ} (P : DistributedProgram l) (bx : PrivateSpace P) :
    coupledViolation P bx = WithLp.toLp 2
      (Sum.elim (coupledEqResidual P bx) (fun j ↦ max (coupledIneqResidual P bx j) 0)) := by rfl
@[simp, grind =] theorem coupledViolation_inl {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (i : Fin P.m) :
    coupledViolation P bx (Sum.inl i) = coupledEqResidual P bx i := by rfl
@[simp, grind =] theorem coupledViolation_inr {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) (j : Fin P.h) :
    coupledViolation P bx (Sum.inr j) = max (coupledIneqResidual P bx j) 0 := by rfl
theorem coupledViolation_eq_zero_iff {l : ℕ} (P : DistributedProgram l) (bx : PrivateSpace P) :
    coupledViolation P bx = 0 ↔
      coupledEqResidual P bx = 0 ∧ ∀ j : Fin P.h, coupledIneqResidual P bx j ≤ 0 :=
  violation_eq_zero_iff _ _
theorem coupledViolation_mem_dualCone {l : ℕ} (P : DistributedProgram l) (bx : PrivateSpace P) :
    coupledViolation P bx ∈ dualCone P.m P.h := fun _ ↦ le_max_right _ 0
theorem inner_coupledViolation_coupledResidual_eq_norm_sq {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) :
    ⟪coupledViolation P bx, coupledResidual P bx⟫_ℝ = ‖coupledViolation P bx‖ ^ 2 := by
  rw [show coupledResidual P bx = WithLp.toLp 2
      (Sum.elim (coupledEqResidual P bx) (coupledIneqResidual P bx)) from by ext (i | j) <;> simp]
  exact inner_violation_eq_norm_sq _ _
theorem coupledViolation_norm_sq_eq {l : ℕ} (P : DistributedProgram l) (bx : PrivateSpace P) :
    ‖coupledViolation P bx‖ ^ 2 = ‖WithLp.toLp 2 (coupledEqResidual P bx)‖ ^ 2 +
      ‖posPartVec (coupledIneqResidual P bx)‖ ^ 2 := violation_norm_sq_eq _ _
theorem norm_coupledEqResidual_le_coupledViolation {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) : ‖WithLp.toLp 2 (coupledEqResidual P bx)‖ ≤ ‖coupledViolation P bx‖ :=
  (violation_le_norm _ _).1
theorem norm_posPartVec_coupledIneqResidual_le_coupledViolation {l : ℕ} (P : DistributedProgram l)
    (bx : PrivateSpace P) : ‖posPartVec (coupledIneqResidual P bx)‖ ≤ ‖coupledViolation P bx‖ :=
  (violation_le_norm _ _).2

/-- Stacked shared violation `(sharedEqResidual P tx, max(sharedIneqResidual P tx, 0))`
in `dualCone P.mShared P.hShared`. -/
def sharedViolation {l : ℕ} (P : DistributedProgram l) (tx : SharedSpace P) :
    EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared) :=
  WithLp.toLp 2 (Sum.elim (sharedEqResidual P tx) (fun j ↦ max (sharedIneqResidual P tx j) 0))

theorem sharedViolation_def {l : ℕ} (P : DistributedProgram l) (tx : SharedSpace P) :
    sharedViolation P tx = WithLp.toLp 2
      (Sum.elim (sharedEqResidual P tx) (fun j ↦ max (sharedIneqResidual P tx j) 0)) := by rfl
@[simp, grind =] theorem sharedViolation_inl {l : ℕ} (P : DistributedProgram l)
    (tx : SharedSpace P) (i : Fin P.mShared) :
    sharedViolation P tx (Sum.inl i) = sharedEqResidual P tx i := by rfl
@[simp, grind =] theorem sharedViolation_inr {l : ℕ} (P : DistributedProgram l)
    (tx : SharedSpace P) (j : Fin P.hShared) :
    sharedViolation P tx (Sum.inr j) = max (sharedIneqResidual P tx j) 0 := by rfl
theorem sharedViolation_eq_zero_iff {l : ℕ} (P : DistributedProgram l) (tx : SharedSpace P) :
    sharedViolation P tx = 0 ↔
      sharedEqResidual P tx = 0 ∧ ∀ j : Fin P.hShared, sharedIneqResidual P tx j ≤ 0 :=
  violation_eq_zero_iff _ _
theorem sharedViolation_mem_dualCone {l : ℕ} (P : DistributedProgram l) (tx : SharedSpace P) :
    sharedViolation P tx ∈ dualCone P.mShared P.hShared := fun _ ↦ le_max_right _ 0
theorem inner_sharedViolation_sharedResidual_eq_norm_sq {l : ℕ} (P : DistributedProgram l)
    (tx : SharedSpace P) :
    ⟪sharedViolation P tx, sharedResidual P tx⟫_ℝ = ‖sharedViolation P tx‖ ^ 2 := by
  rw [show sharedResidual P tx = WithLp.toLp 2
      (Sum.elim (sharedEqResidual P tx) (sharedIneqResidual P tx)) from by ext (i | j) <;> simp]
  exact inner_violation_eq_norm_sq _ _
theorem sharedViolation_norm_sq_eq {l : ℕ} (P : DistributedProgram l) (tx : SharedSpace P) :
    ‖sharedViolation P tx‖ ^ 2 = ‖WithLp.toLp 2 (sharedEqResidual P tx)‖ ^ 2 +
      ‖posPartVec (sharedIneqResidual P tx)‖ ^ 2 := violation_norm_sq_eq _ _
theorem norm_sharedEqResidual_le_sharedViolation {l : ℕ} (P : DistributedProgram l)
    (tx : SharedSpace P) : ‖WithLp.toLp 2 (sharedEqResidual P tx)‖ ≤ ‖sharedViolation P tx‖ :=
  (violation_le_norm _ _).1
theorem norm_posPartVec_sharedIneqResidual_le_sharedViolation {l : ℕ} (P : DistributedProgram l)
    (tx : SharedSpace P) : ‖posPartVec (sharedIneqResidual P tx)‖ ≤ ‖sharedViolation P tx‖ :=
  (violation_le_norm _ _).2

/-- Lipschitz continuity of `sharedViolation P` with respect to `‖sharedConMatrix P‖`. -/
theorem norm_sharedViolation_sub_le {l : ℕ} (P : DistributedProgram l) (tx₁ tx₂ : SharedSpace P) :
    ‖sharedViolation P tx₁ - sharedViolation P tx₂‖ ≤ ‖sharedConMatrix P‖ * ‖tx₁ - tx₂‖ := by
  have hsq : ‖sharedViolation P tx₁ - sharedViolation P tx₂‖ ≤
      ‖sharedResidual P tx₁ - sharedResidual P tx₂‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    have habs : |max (sharedIneqResidual P tx₁ j) 0 - max (sharedIneqResidual P tx₂ j) 0| ≤
        |sharedIneqResidual P tx₁ j - sharedIneqResidual P tx₂ j| := by
      rcases le_total (sharedIneqResidual P tx₁ j) 0 with h1 | h1 <;>
        rcases le_total (sharedIneqResidual P tx₂ j) 0 with h2 | h2 <;>
        simp [h1, h2, abs_le] <;> constructor <;>
        linarith [le_abs_self (sharedIneqResidual P tx₁ j - sharedIneqResidual P tx₂ j),
          neg_le_abs (sharedIneqResidual P tx₁ j - sharedIneqResidual P tx₂ j)]
    simpa only [PiLp.sub_apply, sharedViolation_inr, sharedResidual_inr, Real.norm_eq_abs,
      sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hres : sharedResidual P tx₁ - sharedResidual P tx₂ =
      (sharedConMatrix P).toEuclideanLin (tx₁ - tx₂) := by
    rw [sharedResidual_eq_toEuclideanLin_sub, sharedResidual_eq_toEuclideanLin_sub,
      sub_sub_sub_cancel_right, ← map_sub]
  exact hsq.trans (by rw [hres]; exact (sharedConMatrix P).l2_opNorm_mulVec (tx₁ - tx₂))

/-- For `y ∈ dualCone m h`, pairing with `(eqRes, ineqRes)` is bounded above by pairing with its
nonnegative-inequality violation `(eqRes, max ineqRes 0)`. -/
theorem dualCone_inner_residual_le_inner_violation {m h : ℕ}
    {y : EuclideanSpace ℝ (Fin m ⊕ Fin h)} (hy : y ∈ dualCone m h)
    (eqRes : Fin m → ℝ) (ineqRes : Fin h → ℝ) :
    ⟪y, WithLp.toLp 2 (Sum.elim eqRes ineqRes)⟫_ℝ ≤
      ⟪y, WithLp.toLp 2 (Sum.elim eqRes (fun j ↦ max (ineqRes j) 0))⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ by
    simpa [Sum.elim_inr] using mul_le_mul_of_nonneg_right (le_max_left (ineqRes j) 0) (hy j))

/-- Consensus coercivity bound (`‖tbx - const(avg_tx)‖ ≤ ‖commAction W tbx‖ / W.lambdaMinPos`)
on the orthogonal complement of constant vectors (`main.tex:727`, repaired). -/
theorem norm_sub_constSharedCopies_avg_le {l : ℕ} [NeZero l] {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W) (hW_pos : 0 < W.lambdaMinPos)
    (P : DistributedProgram l) (tbx : SharedCopies P) :
    let avg_tx := (l : ℝ)⁻¹ • ∑ k : Fin l, tbx k
    ‖tbx - constSharedCopies P avg_tx‖ ≤ ‖commAction W tbx‖ / W.lambdaMinPos ∧
      ∀ k : Fin l, ‖tbx k - avg_tx‖ ≤ ‖commAction W tbx‖ / W.lambdaMinPos := by
  intro avg_tx; let u := tbx - constSharedCopies P avg_tx
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hsum_u : ∑ k : Fin l, u k = 0 := by
    simp only [u, PiLp.sub_apply, constSharedCopies_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ l, avg_tx, smul_smul,
      mul_inv_cancel₀ hl_pos.ne', one_smul, sub_self]
  have hW_u : commAction W u = commAction W tbx := by
    rw [show u = tbx - constSharedCopies P avg_tx from rfl, commAction_sub,
      commAction_constSharedCopies hW, sub_zero]
  have hcoerc : W.lambdaMinPos * ‖u‖ ^ 2 ≤ ‖u‖ * ‖commAction W tbx‖ :=
    (lambdaMinPos_mul_norm_sq_le_inner_commAction hW hsum_u).trans
      (by rw [hW_u]; exact real_inner_le_norm u (commAction W tbx))
  have hnorm_u : ‖u‖ ≤ ‖commAction W tbx‖ / W.lambdaMinPos := by
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; exact div_nonneg (norm_nonneg _) hW_pos.le
    · have := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      rw [le_div_iff₀ hW_pos, mul_comm]; nlinarith
  exact ⟨hnorm_u, fun k ↦ (PiLp.norm_apply_le u k).trans hnorm_u⟩

/-- Per-agent shared violation bounded by node-averaged shared violation plus consensus error. -/
theorem norm_sharedViolation_apply_le {l : ℕ} [NeZero l] {G : SimpleGraph (Fin l)}
    {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W) (hW_pos : 0 < W.lambdaMinPos)
    (P : DistributedProgram l) (tbx : SharedCopies P) (k : Fin l) :
    ‖sharedViolation P (tbx k)‖ ≤
      ‖sharedViolation P ((l : ℝ)⁻¹ • ∑ j : Fin l, tbx j)‖ +
        ‖sharedConMatrix P‖ * (‖commAction W tbx‖ / W.lambdaMinPos) := by
  let avg_tx := (l : ℝ)⁻¹ • ∑ j : Fin l, tbx j
  have h1 := norm_add_le (sharedViolation P avg_tx)
    (sharedViolation P (tbx k) - sharedViolation P avg_tx)
  rw [add_sub_cancel] at h1
  exact h1.trans (add_le_add le_rfl ((norm_sharedViolation_sub_le P (tbx k) avg_tx).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_constSharedCopies_avg_le hW hW_pos P tbx).2 k)
      (norm_nonneg _))))

private lemma avg_sharedResidual_eq {l : ℕ} [NeZero l] (P : DistributedProgram l)
    (tbx : SharedCopies P) : (l : ℝ)⁻¹ • ∑ k : Fin l, sharedResidual P (tbx k) =
      sharedResidual P ((l : ℝ)⁻¹ • ∑ k : Fin l, tbx k) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  simp_rw [sharedResidual_eq_toEuclideanLin_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ l, ← map_sum, smul_sub, map_smul, smul_smul,
    inv_mul_cancel₀ hl_pos.ne', one_smul]

end ConstraintViolations

/-! ### 3. Ergodic Duality Gap, Objective Suboptimality, and Repaired Convergence Rates -/

section ConvergenceRates

/-- General step-size ergodic saddle-point duality gap bound on `ballAlgSaddleSet` (`main.tex:716`).
-/
theorem weightedExtragradient_ballAlg_saddle_gap_le_of_step {l : ℕ} {P : DistributedProgram l}
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {L : Fin l → ℝ}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L) {r_x r_tbx r_z r_y r_ty r_tz : ℝ}
    (hrx : 0 < r_x) (hrtbx : 0 < r_tbx) (hrz : 0 < r_z)
    (hry : 0 < r_y) (hrty : 0 < r_ty) (hrtz : 0 < r_tz)
    {Rhat_z Rhat_y Rhat_ty Rhat_tz : ℝ}
    (hRz : 0 ≤ Rhat_z) (hRy : 0 ≤ Rhat_y) (hRty : 0 ≤ Rhat_ty) (hRtz : 0 ≤ Rhat_tz)
    {bx₀ : PrivateSpace P} (hbx₀ : bx₀ ∈ privateBoxSet P)
    {tbx₀ : SharedCopies P} (htbx₀ : tbx₀ ∈ sharedCopiesBox P) {γ : ℝ} (hγ : 0 < γ)
    (hγL : γ * opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz ≤ 1) {N : ℕ} (hN : 0 < N) :
    let w := saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz
    let z₀ := decentralizedInit P bx₀ tbx₀
    let K := ballAlgSaddleSet P Rhat_z Rhat_y Rhat_ty Rhat_tz
    let avg := Optimization.weightedExtragradientAvg K w γ (distSaddleOp P W gX gTx) z₀ N
    Optimization.sumLeftPiLp avg ∈ ballAlgPrimalSet P Rhat_z ∧
      Optimization.sumRightPiLp avg ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz ∧
      ∀ u ∈ ballAlgPrimalSet P Rhat_z, ∀ v ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz,
        distSaddlePhi P W (Optimization.sumLeftPiLp avg) v -
            distSaddlePhi P W u (Optimization.sumRightPiLp avg) ≤
          (1 / (2 * γ * (N : ℝ))) *
            Optimization.piLpBlockWeightedNormSq w (z₀ - Optimization.sumJoinPiLp u v) := by
  intro w z₀ K avg
  have hgap := Optimization.weightedExtragradientAvg_saddle_gap_le (H := SaddleBlockType P)
    (isClosed_ballAlgPrimalBlocks P Rhat_z) (isClosed_ballAlgDualBlocks P Rhat_y Rhat_ty Rhat_tz)
    (saddleBlockWeights_pos hrx hrtbx hrz hry hrty hrtz)
    (fun v _ ↦ ballAlgPrimalSet_def P Rhat_z ▸
      convexOn_ballAlgPrimalSet_distSaddlePhi W hObj Rhat_z v)
    (fun u _ ↦ ballAlgDualSet_def P Rhat_y Rhat_ty Rhat_tz ▸
      concaveOn_ballAlgDualSet_distSaddlePhi P W Rhat_y Rhat_ty Rhat_tz u)
    (fun u _ v _ ↦ hasGradientAt_distSaddlePhi_primal hW.isSymm hObj u v)
    (fun u _ v _ ↦ hasGradientAt_neg_distSaddlePhi_dual P hW.isSymm u v)
    (fun u₁ hu₁ v₁ _ u₂ hu₂ v₂ _ ↦ by
      rw [← ballAlgPrimalSet_def, mem_ballAlgPrimalSet_iff] at hu₁ hu₂
      exact distSaddleOp_blockWeightedLipschitz W hObj hrx hrtbx hrz hry hrty hrtz
        hu₁.1 hu₁.2.1 hu₂.1 hu₂.2.1 v₁ v₂)
    (x₀ := mkPrimalState P bx₀ tbx₀ 0) (y₀ := (0 : DualState P))
    (by rw [← ballAlgPrimalSet_def, mem_ballAlgPrimalSet_iff]; simp [hbx₀, htbx₀, hRz])
    (by rw [← ballAlgDualSet_def, mem_ballAlgDualSet_iff]
        exact ⟨fun _ ↦ zero_mem_dualCone _ _, by simp [hRy],
          fun _ ↦ zero_mem_dualCone _ _, by simp [hRty], by simp [hRtz]⟩)
    hγ (opWeightedLipschitz_nonneg P W hObj.nonneg_L r_x r_tbx r_z r_y r_ty r_tz) hγL hN
  have hz₀_eq : Optimization.sumJoinPiLp (H := SaddleBlockType P)
      (mkPrimalState P bx₀ tbx₀ 0) (0 : DualState P) = z₀ := by
    rw [← mkDualState_zero_all P, ← mkSaddleState_def, ← decentralizedInit_def]
  have hF_eq : (fun z : SaddleState P ↦ Optimization.sumJoinPiLp
      (distPrimalGrad P W gX gTx (Optimization.sumLeftPiLp z) (Optimization.sumRightPiLp z))
      (distDualNegGrad P W (Optimization.sumLeftPiLp z) (Optimization.sumRightPiLp z))) =
      distSaddleOp P W gX gTx := funext fun z ↦ (distSaddleOp_def P W gX gTx z).symm
  dsimp only at hgap
  rw [hF_eq, hz₀_eq, ← ballAlgSaddleSet_def, ← ballAlgPrimalSet_def, ← ballAlgDualSet_def] at hgap
  exact ⟨hgap.1, hgap.2.1, fun u hu v hv ↦ by
    rw [← hz₀_eq, blockWeightedNormSq_sumJoinPiLp_sub]; exact hgap.2.2 u hu v hv⟩

/-- Section 7 ergodic saddle-point duality gap (`main.tex:716`) at step size `γ = 1 / L_ζ`. -/
theorem weightedExtragradient_ballAlg_saddle_gap_le {l : ℕ} {P : DistributedProgram l}
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {L : Fin l → ℝ}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L) {r_x r_tbx r_z r_y r_ty r_tz : ℝ}
    (hrx : 0 < r_x) (hrtbx : 0 < r_tbx) (hrz : 0 < r_z)
    (hry : 0 < r_y) (hrty : 0 < r_ty) (hrtz : 0 < r_tz)
    {Rhat_z Rhat_y Rhat_ty Rhat_tz : ℝ}
    (hRz : 0 ≤ Rhat_z) (hRy : 0 ≤ Rhat_y) (hRty : 0 ≤ Rhat_ty) (hRtz : 0 ≤ Rhat_tz)
    {bx₀ : PrivateSpace P} (hbx₀ : bx₀ ∈ privateBoxSet P)
    {tbx₀ : SharedCopies P} (htbx₀ : tbx₀ ∈ sharedCopiesBox P)
    (hL_pos : 0 < opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz) {N : ℕ} (hN : 0 < N) :
    let w := saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz
    let L_ζ := opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz
    let z₀ := decentralizedInit P bx₀ tbx₀
    let K := ballAlgSaddleSet P Rhat_z Rhat_y Rhat_ty Rhat_tz
    let avg := Optimization.weightedExtragradientAvg K w (1 / L_ζ) (distSaddleOp P W gX gTx) z₀ N
    Optimization.sumLeftPiLp avg ∈ ballAlgPrimalSet P Rhat_z ∧
      Optimization.sumRightPiLp avg ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz ∧
      ∀ u ∈ ballAlgPrimalSet P Rhat_z, ∀ v ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz,
        distSaddlePhi P W (Optimization.sumLeftPiLp avg) v -
            distSaddlePhi P W u (Optimization.sumRightPiLp avg) ≤
          (L_ζ / (2 * (N : ℝ))) *
            Optimization.piLpBlockWeightedNormSq w (z₀ - Optimization.sumJoinPiLp u v) := by
  intro w L_ζ z₀ K avg
  have hres := weightedExtragradient_ballAlg_saddle_gap_le_of_step hW hObj hrx hrtbx hrz hry hrty
    hrtz hRz hRy hRty hRtz hbx₀ htbx₀ (div_pos one_pos hL_pos)
    (by rw [one_div_mul_cancel hL_pos.ne']) hN
  refine ⟨hres.1, hres.2.1, fun u hu v hv ↦ (hres.2.2 u hu v hv).trans_eq ?_⟩
  rw [show 1 / (2 * (1 / L_ζ) * (N : ℝ)) = L_ζ / (2 * (N : ℝ)) by field_simp [hL_pos.ne']]

private lemma div_sq_le {a R r : ℝ} (hr : 0 < r) (ha : a ≤ R) (ha0 : 0 ≤ a := by positivity) :
    (a / r) ^ 2 ≤ (R / r) ^ 2 :=
  pow_le_pow_left₀ (div_nonneg ha0 hr.le) (div_le_div_of_nonneg_right ha hr.le) 2

private lemma div_sq_one {a r : ℝ} (hr : 0 < r) (ha : a ≤ r) (ha0 : 0 ≤ a := by positivity) :
    (a / r) ^ 2 ≤ 1 := (div_sq_le hr ha ha0).trans_eq (by rw [div_self hr.ne', one_pow])

private lemma slack_add_dir_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a w : E} {r Rhat : ℝ} (ha : ‖a‖ ≤ r) (hr : r < Rhat) (hw : ‖w‖ ≠ 0) :
    ‖a + (Rhat - r) • ((‖w‖⁻¹ : ℝ) • w)‖ ≤ Rhat :=
  (norm_add_le _ _).trans ((add_le_add ha (by
    rw [norm_smul, Real.norm_of_nonneg (sub_pos.mpr hr).le, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hw, mul_one])).trans_eq
    (by ring))

private lemma constDistDual_slack_norm {l : ℕ} [NeZero l] {m h : ℕ}
    {y : DistDualSpace l m h} {r Rhat : ℝ} (hy : ‖y‖ ≤ r) (hr : r < Rhat)
    {rVec : EuclideanSpace ℝ (Fin m ⊕ Fin h)} (hr_pos : 0 < ‖rVec‖) :
    ‖y + constDistDual l (((Rhat - r) / Real.sqrt l) • ((‖rVec‖⁻¹ : ℝ) • rVec))‖ ≤ Rhat := by
  have hl_pos : (0 : ℝ) < Real.sqrt l := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos l))
  have hΔ : ‖constDistDual l (((Rhat - r) / Real.sqrt l) • ((‖rVec‖⁻¹ : ℝ) • rVec))‖ =
      Rhat - r := by
    rw [norm_constDistDual, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_pos.mpr hr).le
      hl_pos.le), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hr_pos.ne', mul_one, mul_div_cancel₀ _ hl_pos.ne']
  exact (norm_add_le _ _).trans ((add_le_add hy hΔ.le).trans_eq (by ring))

private lemma dual_wn_mk_le {l : ℕ} {P : DistributedProgram l} {r_x r_tbx r_z r_y r_ty r_tz : ℝ}
    {v₀ : DistDualSpace l P.m P.h} {v₁ : DistDualSpace l P.mShared P.hShared}
    {v₂ : SharedCopies P} {B₀ B₁ B₂ : ℝ}
    (h0 : (‖v₀‖ / r_y) ^ 2 ≤ B₀) (h1 : (‖v₁‖ / r_ty) ^ 2 ≤ B₁) (h2 : (‖v₂‖ / r_tz) ^ 2 ≤ B₂) :
    Optimization.piLpBlockWeightedNormSq
        (fun j ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr j))
        (0 - mkDualState P v₀ v₁ v₂) ≤ B₀ + B₁ + B₂ := by
  rw [blockWeightedNormSq_saddleBlockWeights_dual, zero_sub]
  simp only [PiLp.neg_apply, norm_neg, mkDualState_zero, mkDualState_one, mkDualState_two]; linarith

private lemma inner_unit_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E} (hw : ‖w‖ ≠ 0) (c : ℝ) : ⟪c • (‖w‖⁻¹ • w), w⟫_ℝ = c * ‖w‖ := by
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq]; field_simp [hw]

private lemma dual_slack_of_saddle_gap {l : ℕ} {P : DistributedProgram l}
    (W : Matrix (Fin l) (Fin l) ℝ) {r_x r_tbx r_z r_y r_ty r_tz R r c_rate D₀ δ_eff s : ℝ}
    (hc : 0 ≤ c_rate) (hδ_eff : 0 < δ_eff)
    {u0 uStar : PrimalState P} {vStar avg_v v : DualState P} {avg_u : PrimalState P}
    (huStar_wn : Optimization.piLpBlockWeightedNormSq
      (fun i ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inl i)) (u0 - uStar) ≤ D₀)
    (hv_wn : Optimization.piLpBlockWeightedNormSq
      (fun j ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr j)) (0 - v) ≤ 2 + (R / r) ^ 2)
    (hphi_le : distSaddlePhi P W uStar avg_v ≤ distSaddlePhi P W avg_u vStar)
    (hdiff : distSaddlePhi P W avg_u v - distSaddlePhi P W avg_u vStar = δ_eff * s)
    (hgap : distSaddlePhi P W avg_u v - distSaddlePhi P W uStar avg_v ≤ c_rate *
      (Optimization.piLpBlockWeightedNormSq
          (fun i ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inl i)) (u0 - uStar) +
        Optimization.piLpBlockWeightedNormSq
          (fun j ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr j)) (0 - v))) :
    s ≤ c_rate * (D₀ + 2 + (R / r) ^ 2) / δ_eff := by
  have := mul_le_mul_of_nonneg_left (add_le_add huStar_wn hv_wn) hc
  rw [le_div_iff₀ hδ_eff]; linarith

private lemma distSaddlePhi_sub_dual {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) (u : PrimalState P) (v₁ v₂ : DualState P) :
    distSaddlePhi P W u v₁ - distSaddlePhi P W u v₂ =
      ∑ k : Fin l, ⟪(v₁ 0 - v₂ 0) k, localResidual P k (u 0 k)⟫_ℝ +
        ∑ k : Fin l, ⟪(v₁ 1 - v₂ 1) k, sharedResidual P (u 1 k)⟫_ℝ +
        ⟪u 2, commAction W (v₁ 0 - v₂ 0)⟫_ℝ + ⟪v₁ 2 - v₂ 2, commAction W (u 1)⟫_ℝ := by
  rw [distSaddlePhi_def, distSaddlePhi_def, distLagrangian_def, distLagrangian_def,
    commAction_sub, inner_sub_right, inner_sub_left]
  simp_rw [PiLp.sub_apply, inner_sub_left, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

private lemma distSaddlePhi_sub_primal_two {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ) (bx : PrivateSpace P) (tbx : SharedCopies P)
    (bz₁ bz₂ : DistDualSpace l P.m P.h) (v : DualState P) :
    distSaddlePhi P W (mkPrimalState P bx tbx bz₁) v -
      distSaddlePhi P W (mkPrimalState P bx tbx bz₂) v = ⟪bz₁ - bz₂, commAction W (v 0)⟫_ℝ := by
  rw [distSaddlePhi_def, distSaddlePhi_def, distLagrangian_def, distLagrangian_def]
  simp only [mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, inner_sub_left]; ring

/-- **Saddle-Gap-to-Residual Extraction Lemma**: extracts objective suboptimality and all four
repaired constraint/consensus residual bounds from any weighted saddle-gap inequality on
`ballAlgSaddleSet`. -/
theorem residual_bounds_of_saddle_gap {l : ℕ} [NeZero l] {P : DistributedProgram l}
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {r_x r_tbx r_z r_y r_ty r_tz Rhat_z Rhat_y Rhat_ty Rhat_tz c_rate : ℝ}
    (hc : 0 ≤ c_rate) (hrz : 0 < r_z) (hry : 0 < r_y) (hrty : 0 < r_ty) (hrtz : 0 < r_tz)
    (hRz : r_z ≤ Rhat_z) (hRy : r_y ≤ Rhat_y) (hRty : r_ty ≤ Rhat_ty) (hRtz : r_tz ≤ Rhat_tz)
    {bxStar : PrivateSpace P} {txStar : SharedSpace P}
    {bzStar byStar : DistDualSpace l P.m P.h}
    {tbyStar : DistDualSpace l P.mShared P.hShared} {tbzStar : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar byStar tbyStar tbzStar)
    (hbz_le : ‖bzStar‖ ≤ r_z) (hby_le : ‖byStar‖ ≤ r_y)
    (htby_le : ‖tbyStar‖ ≤ r_ty) (htbz_le : ‖tbzStar‖ ≤ r_tz)
    {bx₀ : PrivateSpace P} {tbx₀ : SharedCopies P}
    {avg_u : PrimalState P} {avg_v : DualState P}
    (havg_u : avg_u ∈ ballAlgPrimalSet P Rhat_z)
    (havg_v : avg_v ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz)
    (hgap : ∀ u ∈ ballAlgPrimalSet P Rhat_z, ∀ v ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz,
      distSaddlePhi P W avg_u v - distSaddlePhi P W u avg_v ≤ c_rate *
        (Optimization.piLpBlockWeightedNormSq
            (fun i ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inl i))
            (mkPrimalState P bx₀ tbx₀ 0 - u) +
          Optimization.piLpBlockWeightedNormSq
            (fun j ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr j)) (0 - v))) :
    let D₀ := (‖bx₀ - bxStar‖ / r_x) ^ 2 +
      (‖tbx₀ - constSharedCopies P txStar‖ / r_tbx) ^ 2 + 1
    distPrimalObj P (avg_u 0) (avg_u 1) - primalObj P bxStar txStar ≤ c_rate * D₀ ∧
      (r_y < Rhat_y → ‖coupledViolation P (avg_u 0)‖ ≤
        c_rate * (D₀ + 2 + (Rhat_y / r_y) ^ 2) * Real.sqrt l / (Rhat_y - r_y)) ∧
      (r_ty < Rhat_ty → ‖sharedViolation P ((l : ℝ)⁻¹ • ∑ k : Fin l, avg_u 1 k)‖ ≤
        c_rate * (D₀ + 2 + (Rhat_ty / r_ty) ^ 2) / (Real.sqrt l * (Rhat_ty - r_ty))) ∧
      (r_z < Rhat_z → ‖commAction W (avg_v 0)‖ ≤
        c_rate * (D₀ + 2 + (Rhat_z / r_z) ^ 2) / (Rhat_z - r_z)) ∧
      (r_tz < Rhat_tz → ‖commAction W (avg_u 1)‖ ≤
        c_rate * (D₀ + 2 + (Rhat_tz / r_tz) ^ 2) / (Rhat_tz - r_tz)) := by
  intro D₀
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hsqrt_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl_pos
  let u₀ := mkPrimalState P bx₀ tbx₀ 0
  let uStar := mkPrimalState P bxStar (constSharedCopies P txStar) bzStar
  let vStar := mkDualState P byStar tbyStar tbzStar
  have huStar_ball : uStar ∈ ballAlgPrimalSet P Rhat_z := mem_ballAlgPrimalSet_iff.mpr
    ⟨by simpa [uStar] using hsp.1.1, by simpa [uStar] using hsp.1.2.1,
      by simpa [uStar] using hbz_le.trans hRz⟩
  have hvStar_ball : vStar ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz := mem_ballAlgDualSet_iff.mpr
    ⟨by simpa [vStar] using hsp.2.1.1, by simpa [vStar] using hby_le.trans hRy,
      by simpa [vStar] using hsp.2.1.2.1, by simpa [vStar] using htby_le.trans hRty,
      by simpa [vStar] using htbz_le.trans hRtz⟩
  have halg_sp : uStar ∈ algPrimalSet P ∧ vStar ∈ algDualSet P ∧
      IsSaddlePointOn (algPrimalSet P) (algDualSet P) (distSaddlePhi P W) uStar vStar := by
    rw [isSaddlePointOn_algSet_iff_isDistSaddlePoint]; simpa [uStar, vStar] using hsp
  have hval_star : distSaddlePhi P W uStar vStar = primalObj P bxStar txStar := by
    rw [distSaddlePhi_def]
    simpa [uStar, vStar] using distLagrangian_eq_primalObj_of_isDistSaddlePoint hW hsp
  have hphi_trans : distSaddlePhi P W uStar avg_v ≤ distSaddlePhi P W avg_u vStar :=
    (hval_star ▸ halg_sp.2.2 uStar halg_sp.1 avg_v
      (ballAlgDualSet_subset_algDualSet P _ _ _ havg_v)).trans
      (hval_star ▸ halg_sp.2.2 avg_u (ballAlgPrimalSet_subset_algPrimalSet P _ havg_u)
        vStar halg_sp.2.1)
  have huStar_wn : Optimization.piLpBlockWeightedNormSq
      (fun i ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inl i)) (u₀ - uStar) ≤ D₀ := by
    rw [blockWeightedNormSq_saddleBlockWeights_primal]; simp only [u₀, uStar, PiLp.sub_apply,
      mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, zero_sub, norm_neg]
    linarith only [div_sq_one hrz hbz_le]
  have hobj_ub : distPrimalObj P (avg_u 0) (avg_u 1) - primalObj P bxStar txStar ≤ c_rate * D₀ := by
    have hv0 : (0 : DualState P) ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz :=
      mem_ballAlgDualSet_iff.mpr ⟨fun _ ↦ zero_mem_dualCone _ _, by simpa using hry.le.trans hRy,
        fun _ ↦ zero_mem_dualCone _ _, by simpa using hrty.le.trans hRty,
        by simpa using hrtz.le.trans hRtz⟩
    have hg := hgap uStar huStar_ball 0 hv0
    rw [distSaddlePhi_zero_dual, sub_self, blockWeightedNormSq_saddleBlockWeights_dual] at hg
    simp only [PiLp.zero_apply, norm_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hg
    have hval_le := hval_star ▸ halg_sp.2.2 uStar halg_sp.1 avg_v
      (ballAlgDualSet_subset_algDualSet P _ _ _ havg_v)
    linarith only [hg, hval_le, mul_le_mul_of_nonneg_left huStar_wn hc]
  have hy_bound (hRy_lt : r_y < Rhat_y) : ‖coupledViolation P (avg_u 0)‖ ≤
      c_rate * (D₀ + 2 + (Rhat_y / r_y) ^ 2) * Real.sqrt l / (Rhat_y - r_y) := by
    have hδ : 0 < Rhat_y - r_y := sub_pos.mpr hRy_lt
    by_cases hr0 : coupledViolation P (avg_u 0) = 0
    · rw [hr0, norm_zero]; positivity
    have hr_pos : 0 < ‖coupledViolation P (avg_u 0)‖ := norm_pos_iff.mpr hr0
    let Δby := constDistDual l
      (((Rhat_y - r_y) / Real.sqrt l) • (‖coupledViolation P (avg_u 0)‖⁻¹ •
        coupledViolation P (avg_u 0)))
    let v := mkDualState P (byStar + Δby) tbyStar tbzStar
    have hv0 : ‖byStar + Δby‖ ≤ Rhat_y := constDistDual_slack_norm hby_le hRy_lt hr_pos
    have hv_ball : v ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz := mem_ballAlgDualSet_iff.mpr
      ⟨fun k ↦ by
          rw [show (v 0) k = byStar k + Δby k from by simp [v]]
          exact add_mem_dualCone (hsp.2.1.1 k) (smul_mem_dualCone (by positivity)
            (smul_mem_dualCone (by positivity) (coupledViolation_mem_dualCone P _))),
        by simpa [v] using hv0, by simpa [v] using hsp.2.1.2.1,
        by simpa [v] using htby_le.trans hRty, by simpa [v] using htbz_le.trans hRtz⟩
    have hv_wn : Optimization.piLpBlockWeightedNormSq
        (fun j ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr j)) (0 - v) ≤
        2 + (Rhat_y / r_y) ^ 2 := by
      have hm := dual_wn_mk_le (r_x := r_x) (r_tbx := r_tbx) (r_z := r_z)
        (div_sq_le hry hv0) (div_sq_one hrty htby_le) (div_sq_one hrtz htbz_le)
      dsimp only [v] at hm ⊢; linarith
    have hdiff : distSaddlePhi P W avg_u v - distSaddlePhi P W avg_u vStar =
        ((Rhat_y - r_y) / Real.sqrt l) * ‖coupledViolation P (avg_u 0)‖ := by
      rw [distSaddlePhi_sub_dual]
      simp only [v, vStar, mkDualState_zero, mkDualState_one, mkDualState_two, add_sub_cancel_left,
        sub_self, PiLp.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero]
      rw [commAction_constDistDual hW, inner_zero_right, add_zero]
      simp_rw [Δby, constDistDual_apply, real_inner_smul_left, ← Finset.mul_sum, ← inner_sum,
        show ∑ k : Fin l, localResidual P k (avg_u 0 k) = coupledResidual P (avg_u 0) from rfl,
        inner_coupledViolation_coupledResidual_eq_norm_sq, sq]
      field_simp [hr_pos.ne']
    exact (dual_slack_of_saddle_gap W hc (div_pos hδ hsqrt_pos) huStar_wn hv_wn hphi_trans hdiff
      (hgap uStar huStar_ball v hv_ball)).trans_eq (by field_simp [hδ.ne', hsqrt_pos.ne'])
  have hty_bound (hRty_lt : r_ty < Rhat_ty) :
      ‖sharedViolation P ((l : ℝ)⁻¹ • ∑ k : Fin l, avg_u 1 k)‖ ≤
        c_rate * (D₀ + 2 + (Rhat_ty / r_ty) ^ 2) / (Real.sqrt l * (Rhat_ty - r_ty)) := by
    let avg_tx := (l : ℝ)⁻¹ • ∑ k : Fin l, avg_u 1 k
    have hδ : 0 < Rhat_ty - r_ty := sub_pos.mpr hRty_lt
    by_cases hr0 : sharedViolation P avg_tx = 0
    · rw [show (l : ℝ)⁻¹ • ∑ k : Fin l, avg_u 1 k = avg_tx from rfl, hr0, norm_zero]; positivity
    have hr_pos : 0 < ‖sharedViolation P avg_tx‖ := norm_pos_iff.mpr hr0
    let Δtby := constDistDual l
      (((Rhat_ty - r_ty) / Real.sqrt l) • (‖sharedViolation P avg_tx‖⁻¹ • sharedViolation P avg_tx))
    let v := mkDualState P byStar (tbyStar + Δtby) tbzStar
    have hv1 : ‖tbyStar + Δtby‖ ≤ Rhat_ty := constDistDual_slack_norm htby_le hRty_lt hr_pos
    have hv_ball : v ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz := mem_ballAlgDualSet_iff.mpr
      ⟨by simpa [v] using hsp.2.1.1, by simpa [v] using hby_le.trans hRy,
        fun k ↦ by
          rw [show (v 1) k = tbyStar k + Δtby k from by simp [v]]
          exact add_mem_dualCone (hsp.2.1.2.1 k) (smul_mem_dualCone (by positivity)
            (smul_mem_dualCone (by positivity) (sharedViolation_mem_dualCone P _))),
        by simpa [v] using hv1, by simpa [v] using htbz_le.trans hRtz⟩
    have hv_wn : Optimization.piLpBlockWeightedNormSq
        (fun j ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr j)) (0 - v) ≤
        2 + (Rhat_ty / r_ty) ^ 2 := by
      have hm := dual_wn_mk_le (r_x := r_x) (r_tbx := r_tbx) (r_z := r_z)
        (div_sq_one hry hby_le) (div_sq_le hrty hv1) (div_sq_one hrtz htbz_le)
      dsimp only [v] at hm ⊢; linarith
    have hdiff : distSaddlePhi P W avg_u v - distSaddlePhi P W avg_u vStar =
        (Real.sqrt l * (Rhat_ty - r_ty)) * ‖sharedViolation P avg_tx‖ := by
      rw [distSaddlePhi_sub_dual]
      simp only [v, vStar, mkDualState_zero, mkDualState_one, mkDualState_two, add_sub_cancel_left,
        sub_self, PiLp.zero_apply, commAction_zero, inner_zero_left, inner_zero_right,
        Finset.sum_const_zero, zero_add, add_zero]
      have hsum_res : ∑ k : Fin l, sharedResidual P (avg_u 1 k) =
          (l : ℝ) • sharedResidual P avg_tx := by
        rw [← avg_sharedResidual_eq P (avg_u 1), smul_smul, mul_inv_cancel₀ hl_pos.ne', one_smul]
      simp_rw [Δtby, constDistDual_apply, real_inner_smul_left, ← Finset.mul_sum, ← inner_sum,
        hsum_res, real_inner_smul_right, inner_sharedViolation_sharedResidual_eq_norm_sq, sq]
      rw [show Real.sqrt l = l / Real.sqrt l from by
        rw [eq_div_iff hsqrt_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg l)]]
      field_simp [hr_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg l)]
    exact dual_slack_of_saddle_gap W hc (mul_pos hsqrt_pos hδ) huStar_wn hv_wn hphi_trans hdiff
      (hgap uStar huStar_ball v hv_ball)
  have hz_bound (hRz_lt : r_z < Rhat_z) : ‖commAction W (avg_v 0)‖ ≤
      c_rate * (D₀ + 2 + (Rhat_z / r_z) ^ 2) / (Rhat_z - r_z) := by
    let w := commAction W (avg_v 0); have hδ : 0 < Rhat_z - r_z := sub_pos.mpr hRz_lt
    by_cases hw0 : w = 0
    · rw [show commAction W (avg_v 0) = w from rfl, hw0, norm_zero]; positivity
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u := mkPrimalState P bxStar (constSharedCopies P txStar)
      (bzStar - (Rhat_z - r_z) • (‖w‖⁻¹ • w))
    have hu2 : ‖bzStar - (Rhat_z - r_z) • (‖w‖⁻¹ • w)‖ ≤ Rhat_z := by
      rw [sub_eq_add_neg, ← smul_neg, ← smul_neg, ← norm_neg w]
      exact slack_add_dir_norm hbz_le hRz_lt (by simpa using hw_pos.ne')
    have hu_ball : u ∈ ballAlgPrimalSet P Rhat_z := mem_ballAlgPrimalSet_iff.mpr
      ⟨by simpa [u] using hsp.1.1, by simpa [u] using hsp.1.2.1, by simpa [u] using hu2⟩
    have hu_wn : Optimization.piLpBlockWeightedNormSq
        (fun i ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inl i)) (u₀ - u) ≤
        D₀ - 1 + (Rhat_z / r_z) ^ 2 := by
      rw [blockWeightedNormSq_saddleBlockWeights_primal]; simp only [u₀, u, PiLp.sub_apply,
        mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, zero_sub, norm_neg]
      linarith only [div_sq_le hrz hu2]
    have hvStar_wn : Optimization.piLpBlockWeightedNormSq
        (fun j ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr j)) (0 - vStar) ≤ 3 := by
      have hm := dual_wn_mk_le (r_x := r_x) (r_tbx := r_tbx) (r_z := r_z)
        (div_sq_one hry hby_le) (div_sq_one hrty htby_le) (div_sq_one hrtz htbz_le)
      dsimp only [vStar] at hm ⊢; linarith
    have hgap_u := hgap u hu_ball vStar hvStar_ball
    have hdiff : distSaddlePhi P W uStar avg_v - distSaddlePhi P W u avg_v =
        (Rhat_z - r_z) * ‖w‖ := by
      dsimp only [uStar, u]; rw [distSaddlePhi_sub_primal_two, sub_sub_cancel]
      exact inner_unit_self hw_pos.ne' (Rhat_z - r_z)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hu_wn hvStar_wn) hc
    rw [le_div_iff₀ hδ]; linarith
  have htz_bound (hRtz_lt : r_tz < Rhat_tz) : ‖commAction W (avg_u 1)‖ ≤
      c_rate * (D₀ + 2 + (Rhat_tz / r_tz) ^ 2) / (Rhat_tz - r_tz) := by
    let w := commAction W (avg_u 1); have hδ : 0 < Rhat_tz - r_tz := sub_pos.mpr hRtz_lt
    by_cases hw0 : w = 0
    · rw [show commAction W (avg_u 1) = w from rfl, hw0, norm_zero]; positivity
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let v := mkDualState P byStar tbyStar (tbzStar + (Rhat_tz - r_tz) • (‖w‖⁻¹ • w))
    have hv2 : ‖tbzStar + (Rhat_tz - r_tz) • (‖w‖⁻¹ • w)‖ ≤ Rhat_tz :=
      slack_add_dir_norm htbz_le hRtz_lt hw_pos.ne'
    have hv_ball : v ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz := mem_ballAlgDualSet_iff.mpr
      ⟨by simpa [v] using hsp.2.1.1, by simpa [v] using hby_le.trans hRy,
        by simpa [v] using hsp.2.1.2.1, by simpa [v] using htby_le.trans hRty,
        by simpa [v] using hv2⟩
    have hv_wn : Optimization.piLpBlockWeightedNormSq
        (fun j ↦ saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz (.inr j)) (0 - v) ≤
        2 + (Rhat_tz / r_tz) ^ 2 := by
      have hm := dual_wn_mk_le (r_x := r_x) (r_tbx := r_tbx) (r_z := r_z)
        (div_sq_one hry hby_le) (div_sq_one hrty htby_le) (div_sq_le hrtz hv2)
      dsimp only [v] at hm ⊢; linarith
    have hdiff : distSaddlePhi P W avg_u v - distSaddlePhi P W avg_u vStar =
        (Rhat_tz - r_tz) * ‖w‖ := by
      rw [distSaddlePhi_sub_dual]
      simp only [v, vStar, mkDualState_zero, mkDualState_one, mkDualState_two, add_sub_cancel_left,
        sub_self, PiLp.zero_apply, commAction_zero, inner_zero_right, inner_zero_left,
        Finset.sum_const_zero, zero_add, add_zero]
      exact inner_unit_self hw_pos.ne' (Rhat_tz - r_tz)
    exact dual_slack_of_saddle_gap W hc hδ huStar_wn hv_wn hphi_trans hdiff
      (hgap uStar huStar_ball v hv_ball)
  exact ⟨hobj_ub, hy_bound, hty_bound, hz_bound, htz_bound⟩

private lemma dualCone_inner_coupledResidual_le {l : ℕ} (P : DistributedProgram l)
    {y : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)} (hy : y ∈ dualCone P.m P.h)
    (bx : PrivateSpace P) : ⟪y, coupledResidual P bx⟫_ℝ ≤ ‖y‖ * ‖coupledViolation P bx‖ := by
  rw [show coupledResidual P bx = WithLp.toLp 2
      (Sum.elim (coupledEqResidual P bx) (coupledIneqResidual P bx)) from by ext (i | j) <;> simp]
  exact (dualCone_inner_residual_le_inner_violation hy _ _).trans (by
    simpa [coupledViolation_def] using real_inner_le_norm y (coupledViolation P bx))

private lemma dualCone_inner_sharedResidual_le {l : ℕ} (P : DistributedProgram l)
    {ty : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)}
    (hty : ty ∈ dualCone P.mShared P.hShared) (tx : SharedSpace P) :
    ⟪ty, sharedResidual P tx⟫_ℝ ≤ ‖ty‖ * ‖sharedViolation P tx‖ := by
  rw [show sharedResidual P tx = WithLp.toLp 2
      (Sum.elim (sharedEqResidual P tx) (sharedIneqResidual P tx)) from by ext (i | j) <;> simp]
  exact (dualCone_inner_residual_le_inner_violation hty _ _).trans (by
    simpa [sharedViolation_def] using real_inner_le_norm ty (sharedViolation P tx))

private lemma primalObj_le_distSaddlePhi_of_sp {l : ℕ} [NeZero l] {P : DistributedProgram l}
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {bxStar : PrivateSpace P} {txStar : SharedSpace P}
    {bzStar byStar : DistDualSpace l P.m P.h}
    {tbyStar : DistDualSpace l P.mShared P.hShared} {tbzStar : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar byStar tbyStar tbzStar)
    {avg_u : PrimalState P} (havg_u : avg_u ∈ algPrimalSet P) :
    primalObj P bxStar txStar ≤ distSaddlePhi P W avg_u (mkDualState P byStar tbyStar tbzStar) := by
  have hval : distSaddlePhi P W (mkPrimalState P bxStar (constSharedCopies P txStar) bzStar)
      (mkDualState P byStar tbyStar tbzStar) = primalObj P bxStar txStar := by
    rw [distSaddlePhi_def]
    simpa only [mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, mkDualState_zero,
      mkDualState_one, mkDualState_two, constSharedCopies_apply] using
      distLagrangian_eq_primalObj_of_isDistSaddlePoint hW hsp
  rw [← hval]
  exact (isSaddlePointOn_algSet_iff_isDistSaddlePoint.mpr (by simpa using hsp)).2.2 avg_u havg_u
    _ (mem_algDualSet_iff.mpr (by simpa using hsp.2.1))

/-- Objective suboptimality lower bound (`primalObj* - distPrimalObj(avg) ≤ O(1/N)`) from
constraint and consensus violations at a distributed saddle point. -/
theorem primalObj_sub_distPrimalObj_le {l : ℕ} [NeZero l] {P : DistributedProgram l}
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {bxStar : PrivateSpace P} {txStar : SharedSpace P}
    {bzStar byStar : DistDualSpace l P.m P.h}
    {tbyStar : DistDualSpace l P.mShared P.hShared} {tbzStar : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar byStar tbyStar tbzStar)
    {avg_u : PrimalState P} (havg_u : avg_u ∈ algPrimalSet P) :
    primalObj P bxStar txStar - distPrimalObj P (avg_u 0) (avg_u 1) ≤
      ‖byStar 0‖ * ‖coupledViolation P (avg_u 0)‖ +
        ∑ k : Fin l, ‖tbyStar k‖ * ‖sharedViolation P (avg_u 1 k)‖ +
        ‖tbzStar‖ * ‖commAction W (avg_u 1)‖ := by
  obtain ⟨-, hby_eq, -⟩ := distSaddlePoint_to_centralSaddlePoint hW hsp
  have hle := primalObj_le_distSaddlePhi_of_sp hW hsp havg_u
  rw [distSaddlePhi_def, distLagrangian_def, mkDualState_zero, mkDualState_one, mkDualState_two,
    hby_eq, commAction_constDistDual hW, inner_zero_right, add_zero] at hle
  simp only [constDistDual_apply, Finset.sum_add_distrib] at hle
  have hy_in : ∑ k : Fin l, ⟪byStar 0, localResidual P k (avg_u 0 k)⟫_ℝ ≤
      ‖byStar 0‖ * ‖coupledViolation P (avg_u 0)‖ := by
    rw [← inner_sum]; exact dualCone_inner_coupledResidual_le P (hsp.2.1.1 0) (avg_u 0)
  have hty_in : ∑ k : Fin l, ⟪tbyStar k, sharedResidual P (avg_u 1 k)⟫_ℝ ≤
      ∑ k : Fin l, ‖tbyStar k‖ * ‖sharedViolation P (avg_u 1 k)‖ :=
    Finset.sum_le_sum fun k _ ↦ dualCone_inner_sharedResidual_le P (hsp.2.1.2.1 k) (avg_u 1 k)
  have htz_in := real_inner_le_norm tbzStar (commAction W (avg_u 1))
  rw [distPrimalObj_def]; linarith

/-- Objective suboptimality lower bound at a constant-lifted dual saddle point `(constDistDual y*,
constDistDual (l⁻¹ • ty*), tbz*)`, bounded by node-averaged `sharedViolation`. -/
theorem primalObj_sub_distPrimalObj_le_const {l : ℕ} [NeZero l] {P : DistributedProgram l}
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {bxStar : PrivateSpace P} {txStar : SharedSpace P} {bzStar : DistDualSpace l P.m P.h}
    {yStar : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h)}
    {tyStar : EuclideanSpace ℝ (Fin P.mShared ⊕ Fin P.hShared)} {tbzStar : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar
      (constDistDual l yStar) (constDistDual l ((l : ℝ)⁻¹ • tyStar)) tbzStar)
    {avg_u : PrimalState P} (havg_u : avg_u ∈ algPrimalSet P) :
    primalObj P bxStar txStar - distPrimalObj P (avg_u 0) (avg_u 1) ≤
      ‖yStar‖ * ‖coupledViolation P (avg_u 0)‖ +
        ‖tyStar‖ * ‖sharedViolation P ((l : ℝ)⁻¹ • ∑ k : Fin l, avg_u 1 k)‖ +
        ‖tbzStar‖ * ‖commAction W (avg_u 1)‖ := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hy_cone : yStar ∈ dualCone P.m P.h := by simpa using hsp.2.1.1 0
  have hty_cone : tyStar ∈ dualCone P.mShared P.hShared := by
    have h0 := smul_mem_dualCone hl_pos.le (hsp.2.1.2.1 0)
    rwa [constDistDual_apply, smul_smul, mul_inv_cancel₀ hl_pos.ne', one_smul] at h0
  have hle := primalObj_le_distSaddlePhi_of_sp hW hsp havg_u
  rw [distSaddlePhi_def, distLagrangian_def, mkDualState_zero, mkDualState_one, mkDualState_two,
    commAction_constDistDual hW, inner_zero_right, add_zero] at hle
  simp only [constDistDual_apply, Finset.sum_add_distrib] at hle
  have hy_in : ∑ k : Fin l, ⟪yStar, localResidual P k (avg_u 0 k)⟫_ℝ ≤
      ‖yStar‖ * ‖coupledViolation P (avg_u 0)‖ := by
    rw [← inner_sum]; exact dualCone_inner_coupledResidual_le P hy_cone (avg_u 0)
  have hty_in : ∑ k : Fin l, ⟪(l : ℝ)⁻¹ • tyStar, sharedResidual P (avg_u 1 k)⟫_ℝ ≤
      ‖tyStar‖ * ‖sharedViolation P ((l : ℝ)⁻¹ • ∑ k : Fin l, avg_u 1 k)‖ := by
    rw [← inner_sum, real_inner_smul_left, ← real_inner_smul_right, avg_sharedResidual_eq]
    exact dualCone_inner_sharedResidual_le P hty_cone _
  have htz_in := real_inner_le_norm tbzStar (commAction W (avg_u 1))
  rw [distPrimalObj_def]; linarith

/-- Ergodic half-step average iterate of block-weighted Extragradient on `ballAlgSaddleSet` at
step size `γ = 1 / L_ζ` (`Section 7`, `main.tex:715-716`). -/
noncomputable def ballAlgWeightedAvg {l : ℕ} (P : DistributedProgram l)
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (L : Fin l → ℝ) (r_x r_tbx r_z r_y r_ty r_tz Rhat_z Rhat_y Rhat_ty Rhat_tz : ℝ)
    (bx₀ : PrivateSpace P) (tbx₀ : SharedCopies P) (N : ℕ) : SaddleState P :=
  Optimization.weightedExtragradientAvg (ballAlgSaddleSet P Rhat_z Rhat_y Rhat_ty Rhat_tz)
    (saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz)
    (1 / opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz)
    (distSaddleOp P W gX gTx) (decentralizedInit P bx₀ tbx₀) N

theorem ballAlgWeightedAvg_def {l : ℕ} (P : DistributedProgram l) (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (L : Fin l → ℝ) (r_x r_tbx r_z r_y r_ty r_tz Rhat_z Rhat_y Rhat_ty Rhat_tz : ℝ)
    (bx₀ : PrivateSpace P) (tbx₀ : SharedCopies P) (N : ℕ) :
    ballAlgWeightedAvg P W gX gTx L r_x r_tbx r_z r_y r_ty r_tz Rhat_z Rhat_y Rhat_ty Rhat_tz bx₀
        tbx₀ N =
      Optimization.weightedExtragradientAvg (ballAlgSaddleSet P Rhat_z Rhat_y Rhat_ty Rhat_tz)
        (saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz)
        (1 / opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz)
        (distSaddleOp P W gX gTx) (decentralizedInit P bx₀ tbx₀) N := by rfl

/-- **Main Section 7 Decentralized Ergodic Convergence Theorem** (repaired, general radii
`r_* ≤ Rhat_*`, `main.tex:715-730`). -/
theorem decentralized_ergodic_convergence_rates {l : ℕ} [NeZero l] {P : DistributedProgram l}
    {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ} (hW : IsCommMatrix G W)
    {L : Fin l → ℝ}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L)
    {r_x r_tbx r_z r_y r_ty r_tz Rhat_z Rhat_y Rhat_ty Rhat_tz : ℝ}
    (hrx : 0 < r_x) (hrtbx : 0 < r_tbx) (hrz : 0 < r_z)
    (hry : 0 < r_y) (hrty : 0 < r_ty) (hrtz : 0 < r_tz)
    (hRz : r_z ≤ Rhat_z) (hRy : r_y ≤ Rhat_y) (hRty : r_ty ≤ Rhat_ty) (hRtz : r_tz ≤ Rhat_tz)
    {bxStar : PrivateSpace P} {txStar : SharedSpace P}
    {bzStar byStar : DistDualSpace l P.m P.h}
    {tbyStar : DistDualSpace l P.mShared P.hShared} {tbzStar : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar byStar tbyStar tbzStar)
    (hbz_le : ‖bzStar‖ ≤ r_z) (hby_le : ‖byStar‖ ≤ r_y)
    (htby_le : ‖tbyStar‖ ≤ r_ty) (htbz_le : ‖tbzStar‖ ≤ r_tz)
    {bx₀ : PrivateSpace P} (hbx₀ : bx₀ ∈ privateBoxSet P)
    {tbx₀ : SharedCopies P} (htbx₀ : tbx₀ ∈ sharedCopiesBox P)
    (hL_pos : 0 < opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz) {N : ℕ} (hN : 0 < N) :
    let L_ζ := opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz
    let avg := ballAlgWeightedAvg P W gX gTx L r_x r_tbx r_z r_y r_ty r_tz
      Rhat_z Rhat_y Rhat_ty Rhat_tz bx₀ tbx₀ N
    let avg_u := Optimization.sumLeftPiLp avg
    let avg_v := Optimization.sumRightPiLp avg
    let D₀ := (‖bx₀ - bxStar‖ / r_x) ^ 2 + (‖tbx₀ - constSharedCopies P txStar‖ / r_tbx) ^ 2 + 1
    avg_u ∈ ballAlgPrimalSet P Rhat_z ∧ avg_v ∈ ballAlgDualSet P Rhat_y Rhat_ty Rhat_tz ∧
      distPrimalObj P (avg_u 0) (avg_u 1) - primalObj P bxStar txStar ≤
        (L_ζ / (2 * (N : ℝ))) * D₀ ∧
      (r_y < Rhat_y → ‖coupledViolation P (avg_u 0)‖ ≤
        (L_ζ / (2 * (N : ℝ))) * (D₀ + 2 + (Rhat_y / r_y) ^ 2) * Real.sqrt l / (Rhat_y - r_y)) ∧
      (r_ty < Rhat_ty → ‖sharedViolation P ((l : ℝ)⁻¹ • ∑ k : Fin l, avg_u 1 k)‖ ≤
        (L_ζ / (2 * (N : ℝ))) * (D₀ + 2 + (Rhat_ty / r_ty) ^ 2) /
          (Real.sqrt l * (Rhat_ty - r_ty))) ∧
      (r_z < Rhat_z → ‖commAction W (avg_v 0)‖ ≤
        (L_ζ / (2 * (N : ℝ))) * (D₀ + 2 + (Rhat_z / r_z) ^ 2) / (Rhat_z - r_z)) ∧
      (r_tz < Rhat_tz → ‖commAction W (avg_u 1)‖ ≤
        (L_ζ / (2 * (N : ℝ))) * (D₀ + 2 + (Rhat_tz / r_tz) ^ 2) / (Rhat_tz - r_tz)) := by
  intro L_ζ avg avg_u avg_v D₀
  have hsg := weightedExtragradient_ballAlg_saddle_gap_le hW hObj hrx hrtbx hrz hry hrty hrtz
    (hrz.le.trans hRz) (hry.le.trans hRy) (hrty.le.trans hRty) (hrtz.le.trans hRtz)
    hbx₀ htbx₀ hL_pos hN
  have hres := residual_bounds_of_saddle_gap (r_x := r_x) (r_tbx := r_tbx)
    (c_rate := L_ζ / (2 * (N : ℝ))) hW (div_pos hL_pos (by positivity)).le hrz hry hrty hrtz
    hRz hRy hRty hRtz hsp hbz_le hby_le htby_le htbz_le hsg.1 hsg.2.1 (fun u hu v hv ↦ by
      have hg := hsg.2.2 u hu v hv
      simpa only [decentralizedInit_def, mkSaddleState_def, mkDualState_zero_all,
        blockWeightedNormSq_sumJoinPiLp_sub] using hg)
  exact ⟨hsg.1, hsg.2.1, hres⟩

private lemma doubled_rates_of_raw_bounds {l N : ℕ} (hl : 0 < l) (hN : 0 < N)
    {L_ζ r_z r_y r_ty r_tz D₀ C_init objGap vCoup vSh vCz vCtz : ℝ}
    (hL0 : 0 ≤ L_ζ) (hrz : 0 < r_z) (hry : 0 < r_y) (hrty : 0 < r_ty) (hrtz : 0 < r_tz)
    (hD : D₀ ≤ C_init)
    (hraw : objGap ≤ (L_ζ / (2 * (N : ℝ))) * D₀ ∧
      (r_y < 2 * r_y → vCoup ≤
        (L_ζ / (2 * (N : ℝ))) * (D₀ + 2 + (2 * r_y / r_y) ^ 2) * Real.sqrt l /
          (2 * r_y - r_y)) ∧
      (r_ty < 2 * r_ty → vSh ≤
        (L_ζ / (2 * (N : ℝ))) * (D₀ + 2 + (2 * r_ty / r_ty) ^ 2) /
          (Real.sqrt l * (2 * r_ty - r_ty))) ∧
      (r_z < 2 * r_z → vCz ≤
        (L_ζ / (2 * (N : ℝ))) * (D₀ + 2 + (2 * r_z / r_z) ^ 2) / (2 * r_z - r_z)) ∧
      (r_tz < 2 * r_tz → vCtz ≤
        (L_ζ / (2 * (N : ℝ))) * (D₀ + 2 + (2 * r_tz / r_tz) ^ 2) / (2 * r_tz - r_tz))) :
    objGap ≤ C_init * L_ζ / (2 * (N : ℝ)) ∧
      vCoup ≤ (C_init + 6) * Real.sqrt l * L_ζ / (2 * r_y * (N : ℝ)) ∧
      vSh ≤ (C_init + 6) * L_ζ / (2 * Real.sqrt l * r_ty * (N : ℝ)) ∧
      vCz ≤ (C_init + 6) * L_ζ / (2 * r_z * (N : ℝ)) ∧
      vCtz ≤ (C_init + 6) * L_ζ / (2 * r_tz * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hl)
  have hc : 0 ≤ L_ζ / (2 * (N : ℝ)) := by positivity
  have hdiv {a r q s : ℝ} (hq : 0 < q) (hr : 0 < r) (hs0 : 0 ≤ s)
      (hs : a ≤ (L_ζ / (2 * (N : ℝ))) * (D₀ + 2 + (2 * r / r) ^ 2) * s / (q * (2 * r - r))) :
      a ≤ (C_init + 6) * s * L_ζ / (2 * q * r * (N : ℝ)) := by
    have hD6 : D₀ + 2 + (2 * r / r) ^ 2 ≤ C_init + 6 := by
      rw [mul_div_cancel_right₀ _ hr.ne']; linarith
    have hr1 : 2 * r - r = r := by ring
    refine hs.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD6 hc) hs0) (by rw [hr1]; positivity)).trans_eq ?_)
    rw [hr1]; field_simp [hq.ne', hr.ne', hN_pos.ne']
  refine ⟨hraw.1.trans (by
      rw [show C_init * L_ζ / (2 * (N : ℝ)) = L_ζ / (2 * (N : ℝ)) * C_init by ring]
      exact mul_le_mul_of_nonneg_left hD hc), ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul, mul_one] using hdiv (s := Real.sqrt l) one_pos hry (Real.sqrt_nonneg _)
      (by simpa only [one_mul] using hraw.2.1 (by linarith))
  · simpa only [mul_one] using hdiv (s := 1) hsqrt_pos hrty zero_le_one
      (by simpa only [mul_one] using hraw.2.2.1 (by linarith))
  · simpa only [one_mul, mul_one] using hdiv (s := 1) one_pos hrz zero_le_one
      (by simpa only [one_mul, mul_one] using hraw.2.2.2.1 (by linarith))
  · simpa only [one_mul, mul_one] using hdiv (s := 1) one_pos hrtz zero_le_one
      (by simpa only [one_mul, mul_one] using hraw.2.2.2.2 (by linarith))

/-- **Centered-initialization specialization (`Rhat_* = 2 * r_*`)**: when `‖bx₀ - bx*‖ ≤ r_x` and
`‖tbx₀ - tbx*‖ ≤ r_tbx`, gives `(3 / 2) * L_ζ / N ≤ 3 * L_ζ / N` objective gap (`main.tex:720`)
and `9 / 2` factors for all four residual bounds. -/
theorem decentralized_ergodic_convergence_rates_centered {l : ℕ} [NeZero l]
    {P : DistributedProgram l} {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : IsCommMatrix G W) {L : Fin l → ℝ}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L) {r_x r_tbx r_z r_y r_ty r_tz : ℝ}
    (hrx : 0 < r_x) (hrtbx : 0 < r_tbx) (hrz : 0 < r_z)
    (hry : 0 < r_y) (hrty : 0 < r_ty) (hrtz : 0 < r_tz)
    {bxStar : PrivateSpace P} {txStar : SharedSpace P}
    {bzStar byStar : DistDualSpace l P.m P.h}
    {tbyStar : DistDualSpace l P.mShared P.hShared} {tbzStar : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar byStar tbyStar tbzStar)
    (hbz_le : ‖bzStar‖ ≤ r_z) (hby_le : ‖byStar‖ ≤ r_y)
    (htby_le : ‖tbyStar‖ ≤ r_ty) (htbz_le : ‖tbzStar‖ ≤ r_tz)
    {bx₀ : PrivateSpace P} (hbx₀ : bx₀ ∈ privateBoxSet P)
    {tbx₀ : SharedCopies P} (htbx₀ : tbx₀ ∈ sharedCopiesBox P)
    (hx_init : ‖bx₀ - bxStar‖ ≤ r_x) (htx_init : ‖tbx₀ - constSharedCopies P txStar‖ ≤ r_tbx)
    (hL_pos : 0 < opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz) {N : ℕ} (hN : 0 < N) :
    let L_ζ := opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz
    let avg := ballAlgWeightedAvg P W gX gTx L r_x r_tbx r_z r_y r_ty r_tz
      (2 * r_z) (2 * r_y) (2 * r_ty) (2 * r_tz) bx₀ tbx₀ N
    let avg_u := Optimization.sumLeftPiLp avg
    let avg_v := Optimization.sumRightPiLp avg
    distPrimalObj P (avg_u 0) (avg_u 1) - primalObj P bxStar txStar ≤ 3 * L_ζ / (2 * (N : ℝ)) ∧
      ‖coupledViolation P (avg_u 0)‖ ≤ 9 * Real.sqrt l * L_ζ / (2 * r_y * (N : ℝ)) ∧
      ‖sharedViolation P ((l : ℝ)⁻¹ • ∑ k : Fin l, avg_u 1 k)‖ ≤
        9 * L_ζ / (2 * Real.sqrt l * r_ty * (N : ℝ)) ∧
      ‖commAction W (avg_v 0)‖ ≤ 9 * L_ζ / (2 * r_z * (N : ℝ)) ∧
      ‖commAction W (avg_u 1)‖ ≤ 9 * L_ζ / (2 * r_tz * (N : ℝ)) := by
  have h := decentralized_ergodic_convergence_rates (Rhat_z := 2 * r_z) (Rhat_y := 2 * r_y)
    (Rhat_ty := 2 * r_ty) (Rhat_tz := 2 * r_tz) hW hObj hrx hrtbx hrz hry hrty hrtz
    (by linarith) (by linarith) (by linarith) (by linarith) hsp hbz_le hby_le htby_le htbz_le
    hbx₀ htbx₀ hL_pos hN
  simpa [show ((3 : ℝ) + 6) = 9 by norm_num] using
    doubled_rates_of_raw_bounds (NeZero.pos l) hN hL_pos.le hrz hry hrty hrtz (C_init := 3)
      (by linarith [div_sq_one hrx hx_init, div_sq_one hrtbx htx_init]) h.2.2

/-- **Uncentered-initialization specialization (`Rhat_* = 2 * r_*`)**: for any
`bx₀ ∈ privateBoxSet P` and `tbx₀ ∈ sharedCopiesBox P` with `stackedPrivateRadius P ≤ r_x` and
`sharedCopiesRadius P ≤ r_tbx`, gives `9 * L_ζ / (2 * N)` objective gap and `15 / 2` residual
factors. -/
theorem decentralized_ergodic_convergence_rates_uncentered {l : ℕ} [NeZero l]
    {P : DistributedProgram l} {G : SimpleGraph (Fin l)} {W : Matrix (Fin l) (Fin l) ℝ}
    (hW : IsCommMatrix G W) {L : Fin l → ℝ}
    {gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k))}
    {gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P}
    (hObj : HasSmoothConvexObj P gX gTx L) {r_x r_tbx r_z r_y r_ty r_tz : ℝ}
    (hrx : stackedPrivateRadius P ≤ r_x) (hrx_pos : 0 < r_x)
    (hrtbx : sharedCopiesRadius P ≤ r_tbx) (hrtbx_pos : 0 < r_tbx)
    (hrz : 0 < r_z) (hry : 0 < r_y) (hrty : 0 < r_ty) (hrtz : 0 < r_tz)
    {bxStar : PrivateSpace P} {txStar : SharedSpace P}
    {bzStar byStar : DistDualSpace l P.m P.h}
    {tbyStar : DistDualSpace l P.mShared P.hShared} {tbzStar : SharedCopies P}
    (hsp : IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar byStar tbyStar tbzStar)
    (hbz_le : ‖bzStar‖ ≤ r_z) (hby_le : ‖byStar‖ ≤ r_y)
    (htby_le : ‖tbyStar‖ ≤ r_ty) (htbz_le : ‖tbzStar‖ ≤ r_tz)
    {bx₀ : PrivateSpace P} (hbx₀ : bx₀ ∈ privateBoxSet P)
    {tbx₀ : SharedCopies P} (htbx₀ : tbx₀ ∈ sharedCopiesBox P)
    (hL_pos : 0 < opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz) {N : ℕ} (hN : 0 < N) :
    let L_ζ := opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz
    let avg := ballAlgWeightedAvg P W gX gTx L r_x r_tbx r_z r_y r_ty r_tz
      (2 * r_z) (2 * r_y) (2 * r_ty) (2 * r_tz) bx₀ tbx₀ N
    let avg_u := Optimization.sumLeftPiLp avg
    let avg_v := Optimization.sumRightPiLp avg
    distPrimalObj P (avg_u 0) (avg_u 1) - primalObj P bxStar txStar ≤ 9 * L_ζ / (2 * (N : ℝ)) ∧
      ‖coupledViolation P (avg_u 0)‖ ≤ 15 * Real.sqrt l * L_ζ / (2 * r_y * (N : ℝ)) ∧
      ‖sharedViolation P ((l : ℝ)⁻¹ • ∑ k : Fin l, avg_u 1 k)‖ ≤
        15 * L_ζ / (2 * Real.sqrt l * r_ty * (N : ℝ)) ∧
      ‖commAction W (avg_v 0)‖ ≤ 15 * L_ζ / (2 * r_z * (N : ℝ)) ∧
      ‖commAction W (avg_u 1)‖ ≤ 15 * L_ζ / (2 * r_tz * (N : ℝ)) := by
  have hx2 : ‖bx₀ - bxStar‖ ≤ 2 * r_x :=
    (norm_sub_le _ _).trans (by linarith [norm_le_stackedPrivateRadius hbx₀,
      norm_le_stackedPrivateRadius hsp.1.1])
  have htx2 : ‖tbx₀ - constSharedCopies P txStar‖ ≤ 2 * r_tbx :=
    (norm_sub_le _ _).trans (by linarith [norm_le_sharedCopiesRadius htbx₀,
      norm_le_sharedCopiesRadius hsp.1.2.1])
  have hdx : (‖bx₀ - bxStar‖ / r_x) ^ 2 ≤ 4 :=
    (div_sq_le hrx_pos hx2).trans_eq (by rw [mul_div_cancel_right₀ _ hrx_pos.ne']; norm_num)
  have hdtx : (‖tbx₀ - constSharedCopies P txStar‖ / r_tbx) ^ 2 ≤ 4 :=
    (div_sq_le hrtbx_pos htx2).trans_eq (by rw [mul_div_cancel_right₀ _ hrtbx_pos.ne']; norm_num)
  have h := decentralized_ergodic_convergence_rates (Rhat_z := 2 * r_z) (Rhat_y := 2 * r_y)
    (Rhat_ty := 2 * r_ty) (Rhat_tz := 2 * r_tz) hW hObj hrx_pos hrtbx_pos hrz hry hrty hrtz
    (by linarith) (by linarith) (by linarith) (by linarith) hsp hbz_le hby_le htby_le htbz_le
    hbx₀ htbx₀ hL_pos hN
  simpa [show ((9 : ℝ) + 6) = 15 by norm_num] using
    doubled_rates_of_raw_bounds (NeZero.pos l) hN hL_pos.le hrz hry hrty hrtz (C_init := 9)
      (by linarith) h.2.2

/-- Canonical Section 6 radius form of the coupled violation bound (`main.tex:724`, repaired):
`σ_min^+` sits in the numerator and `maxGradNormBx` in the denominator. -/
theorem coupledViolation_bound_of_dualRadiusY {l : ℕ} [NeZero l] {P : DistributedProgram l}
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (hm_pos : 0 < maxGradNormBx P gX)
    (hσ_pos : 0 < ((coupledConMatrix P)ᵀ).minPosSingularValue)
    {C_num L_ζ : ℝ} {N : ℕ} (hN : 0 < N) {bx : PrivateSpace P}
    (hbound : ‖coupledViolation P bx‖ ≤
      C_num * Real.sqrt l * L_ζ / (2 * dualRadiusY P gX * (N : ℝ))) :
    ‖coupledViolation P bx‖ ≤ C_num * ((coupledConMatrix P)ᵀ).minPosSingularValue * L_ζ /
      (2 * maxGradNormBx P gX * (N : ℝ)) := by
  have hl_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos l))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine hbound.trans_eq ?_; rw [dualRadiusY_def]; field_simp [hm_pos.ne', hσ_pos.ne', hl_pos.ne']

/-- Canonical Section 6 radius form of the node-averaged shared violation bound:
`σ_min^+` sits in the numerator and `l * maxGradNormTx` in the denominator. -/
theorem sharedViolation_bound_of_dualRadiusTildeY {l : ℕ} [NeZero l] {P : DistributedProgram l}
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (hm_pos : 0 < maxGradNormTx P gTx)
    (hσ_pos : 0 < ((sharedConMatrix P)ᵀ).minPosSingularValue)
    {C_num L_ζ : ℝ} {N : ℕ} (hN : 0 < N) {tx : SharedSpace P}
    (hbound : ‖sharedViolation P tx‖ ≤
      C_num * L_ζ / (2 * Real.sqrt l * dualRadiusTildeY P gTx * (N : ℝ))) :
    ‖sharedViolation P tx‖ ≤ C_num * ((sharedConMatrix P)ᵀ).minPosSingularValue * L_ζ /
      (2 * (l : ℝ) * maxGradNormTx P gTx * (N : ℝ)) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hsqrt_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine hbound.trans_eq ?_; rw [dualRadiusTildeY_def]
  field_simp [hm_pos.ne', hσ_pos.ne', hsqrt_pos.ne', hl_pos.ne']
  rw [Real.sq_sqrt hl_pos.le]

/-- Canonical Section 6 radius form of the dual consensus violation bound (`main.tex:726`,
repaired): `W.lambdaMinPos` sits in the numerator and `√(2l) * boundGradY` in the denominator. -/
theorem commAction_by_bound_of_consRadiusZ {l : ℕ} [NeZero l] {P : DistributedProgram l}
    (W : Matrix (Fin l) (Fin l) ℝ) (hM_pos : 0 < boundGradY P) (hW_pos : 0 < W.lambdaMinPos)
    {C_num L_ζ : ℝ} {N : ℕ} (hN : 0 < N) {by_ : DistDualSpace l P.m P.h}
    (hbound : ‖commAction W by_‖ ≤ C_num * L_ζ / (2 * consRadiusZ P W * (N : ℝ))) :
    ‖commAction W by_‖ ≤ C_num * W.lambdaMinPos * L_ζ /
      (2 * Real.sqrt (2 * l) * boundGradY P * (N : ℝ)) := by
  have h2l : 0 < Real.sqrt (2 * l) :=
    Real.sqrt_pos.mpr (mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos l)))
  refine hbound.trans_eq ?_; rw [consRadiusZ_def]
  field_simp [hM_pos.ne', hW_pos.ne', h2l.ne', (Nat.cast_pos.mpr hN).ne']

/-- Canonical Section 6 radius form of the primal consensus violation bound (`main.tex:727`,
repaired): `W.lambdaMinPos` sits in the numerator and `√(2l) * boundGradTx` in the denominator. -/
theorem commAction_tbx_bound_of_consRadiusTildeZ {l : ℕ} [NeZero l] {P : DistributedProgram l}
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (hM_pos : 0 < boundGradTx P gTx) (hW_pos : 0 < W.lambdaMinPos)
    {C_num L_ζ : ℝ} {N : ℕ} (hN : 0 < N) {tbx : SharedCopies P}
    (hbound : ‖commAction W tbx‖ ≤ C_num * L_ζ / (2 * consRadiusTildeZ P W gTx * (N : ℝ))) :
    ‖commAction W tbx‖ ≤ C_num * W.lambdaMinPos * L_ζ /
      (2 * Real.sqrt (2 * l) * boundGradTx P gTx * (N : ℝ)) := by
  have h2l : 0 < Real.sqrt (2 * l) :=
    Real.sqrt_pos.mpr (mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos l)))
  refine hbound.trans_eq ?_; rw [consRadiusTildeZ_def]
  field_simp [hM_pos.ne', hW_pos.ne', h2l.ne', (Nat.cast_pos.mpr hN).ne']

end ConvergenceRates

end Papers.arxiv_2203_16686
