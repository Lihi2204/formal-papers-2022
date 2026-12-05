module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Furuichi, Mohammad Sababheh, Hamid
   Reza Moradi, "Operator inequalities via the triangle inequality", arXiv:2204.07622 (v1),
   https://arxiv.org/abs/2204.07622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.GeometricMean

import PaperLib.Analysis.InnerProductSpace.KatoInequality
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Positive-Operator Weighted Geometric Mean via Strong-Operator Limits

This module develops the Kubo–Ando / Ando–Hiai weighted geometric mean $A \sharp_t B$ and symmetric
geometric mean $A \sharp B = A \sharp_{1/2} B$ for positive bounded operators $0 \le A, B$ on a
complex Hilbert space `H` under standard Lean axioms.

For strictly positive `A` and nonnegative `B`, the positive-definite core formula
`posDefWeightedGeomMean t A B` coincides with $A^{1/2} (A^{-1/2} B A^{-1/2})^t A^{1/2}$ (and with
`TauCeti.geometricMean A B` when $t = 1/2$). To avoid the `Ring.inverse` zero collapse on
non-invertible positive operators, we extend $A \sharp_t B$ to all positive operators $0 \le A, B$
and $t \in [0, 1]$ via the Vigier strong-operator monotone limit of
$(A + (n+1)^{-1} I) \sharp_t (B + (n+1)^{-1} I)$ as $n \to \infty$.

## Main declarations

- `Papers.arxiv_2204_07622.posDefWeightedGeomMean` (with `_def`, `_eq_rpow_sandwich`,
  `_half_eq_geometricMean`, `_mono_right`, `_symm`, `_mono`): weighted geometric mean for positive
  definite operators.
- `Papers.arxiv_2204_07622.operatorWeightedGeomMean`,
  `Papers.arxiv_2204_07622.operatorGeomMean`: Kubo–Ando strong-operator extension $A \sharp_t B$
  and $A \sharp B$ for general positive operators $0 \le A, B$ and $t \in [0, 1]$, together with
  nonnegativity, self-adjointness, convergence, positive-definite agreement, idempotence,
  symmetry, Loewner monotonicity, AM–GM (`two_smul_operatorGeomMean_le_add`), and the
  positive-operator quadratic-form Cauchy–Schwarz inequality
  (`re_inner_operatorGeomMean_le_sqrt`).
- `Papers.arxiv_2204_07622.exists_non_isUnit_operatorGeomMean_self_ne_zero`: non-vacuity
  witness showing a non-invertible rank-one orthogonal projection `P` on
  `EuclideanSpace ℂ (Fin 2)` satisfies `operatorGeomMean P P = P ≠ 0`.

## Source correspondence

- `main.tex` (`arXiv:2204.07622v1`):
  - Section 1, weighted geometric mean definition (Ando–Hiai formula):
    `posDefWeightedGeomMean_eq_rpow_sandwich`, `operatorWeightedGeomMean_eq_rpow_sandwich`.
  - Section 2.2, positive-operator geometric-mean Cauchy–Schwarz inequality:
    `re_inner_operatorGeomMean_le_sqrt`.

## Formalization notes

See `Papers/arxiv_2204_07622/README.md` (`## Formalization Notes`) for package-level notes.
-/

public section

open Filter Topology
open scoped InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2204_07622

section PosDefWeightedGeomMean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive-definite weighted geometric mean `CFC.conjSqrt A ((CFC.conjSqrt A⁻¹ʳ B) ^ t)` of
bounded operators on a complex Hilbert space `H`. Intended for strictly positive `A` and
nonnegative `B`. -/
@[expose]
noncomputable def posDefWeightedGeomMean (t : ℝ) (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.conjSqrt A ((CFC.conjSqrt (Ring.inverse A) B) ^ t)

/-- Unfolding lemma for `posDefWeightedGeomMean`. -/
theorem posDefWeightedGeomMean_def (t : ℝ) (A B : H →L[ℂ] H) :
    posDefWeightedGeomMean t A B = CFC.conjSqrt A ((CFC.conjSqrt (Ring.inverse A) B) ^ t) :=
  rfl

private lemma posDefWeightedGeomMean_nonneg (t : ℝ) (A B : H →L[ℂ] H) :
    0 ≤ posDefWeightedGeomMean t A B :=
  TauCeti.conjSqrt_nonneg A CFC.rpow_nonneg

private lemma sqrt_eq_rpow_half (A : H →L[ℂ] H) :
    CFC.sqrt A = A ^ (1 / 2 : ℝ) :=
  CFC.sqrt_eq_rpow

private lemma sqrt_ringInverse_eq_rpow_neg_half {A : H →L[ℂ] H} (hA : IsStrictlyPositive A) :
    CFC.sqrt (Ring.inverse A) = A ^ (-(1 / 2 : ℝ)) := by
  rw [CFC.sqrt_ringInverse, CFC.sqrt_eq_rpow, CFC.inverse_rpow A (1 / 2) hA]

/-- Explicit `CFC.rpow` sandwich formula for `posDefWeightedGeomMean` when `A` is strictly
positive and `B` is nonnegative:
`posDefWeightedGeomMean t A B = A ^ (1 / 2) * (A ^ (-1 / 2) * B * A ^ (-1 / 2)) ^ t * A ^ (1 / 2)`.
-/
theorem posDefWeightedGeomMean_eq_rpow_sandwich {t : ℝ} {A B : H →L[ℂ] H}
    (hA : IsStrictlyPositive A) (hB : 0 ≤ B) :
    posDefWeightedGeomMean t A B =
      (A ^ (1 / 2 : ℝ)) * ((A ^ (-(1 / 2 : ℝ)) * B * A ^ (-(1 / 2 : ℝ))) ^ t) *
        (A ^ (1 / 2 : ℝ)) := by
  have hCB : 0 ≤ CFC.conjSqrt (Ring.inverse A) B := TauCeti.conjSqrt_nonneg _ hB
  have hCB' : 0 ≤ A ^ (-(1 / 2 : ℝ)) * B * A ^ (-(1 / 2 : ℝ)) := by
    rwa [← sqrt_ringInverse_eq_rpow_neg_half hA, ← CFC.conjSqrt_apply]
  rw [posDefWeightedGeomMean_def, CFC.conjSqrt_apply, CFC.rpow_eq_cfc_real hCB,
    CFC.conjSqrt_apply, sqrt_eq_rpow_half, sqrt_ringInverse_eq_rpow_neg_half hA,
    ← CFC.rpow_eq_cfc_real hCB']

/-- At weight `t = 1 / 2`, `posDefWeightedGeomMean` coincides with `TauCeti.geometricMean`. -/
theorem posDefWeightedGeomMean_half_eq_geometricMean (A B : H →L[ℂ] H) :
    posDefWeightedGeomMean (1 / 2) A B = TauCeti.geometricMean A B := by
  rw [posDefWeightedGeomMean_def, TauCeti.geometricMean_def, CFC.sqrt_eq_rpow]

/-- Right-argument Loewner monotonicity of `posDefWeightedGeomMean` for `t ∈ [0, 1]`. -/
theorem posDefWeightedGeomMean_mono_right {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (A : H →L[ℂ] H) {B₁ B₂ : H →L[ℂ] H} (hB : B₁ ≤ B₂) :
    posDefWeightedGeomMean t A B₁ ≤ posDefWeightedGeomMean t A B₂ := by
  rw [posDefWeightedGeomMean_def, posDefWeightedGeomMean_def]
  exact CFC.conjSqrt_monotone (CFC.monotone_rpow ht (CFC.conjSqrt_monotone hB))

/-- Symmetry of `posDefWeightedGeomMean` under swapping arguments and replacing `t` by `1 - t`
for strictly positive `A` and `B`. -/
theorem posDefWeightedGeomMean_symm {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {A B : H →L[ℂ] H}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    posDefWeightedGeomMean t A B = posDefWeightedGeomMean (1 - t) B A := by
  rcases eq_or_lt_of_le ht.1 with rfl | _
  · rw [sub_zero, posDefWeightedGeomMean_def,
      CFC.rpow_zero _ (TauCeti.conjSqrt_nonneg _ hB.nonneg),
      CFC.conjSqrt_one _ hA.nonneg, posDefWeightedGeomMean_def,
      CFC.rpow_one _ (TauCeti.conjSqrt_nonneg _ hA.nonneg),
      CFC.conjSqrt_conjSqrt_ringInverse _ _ hB]
  rcases eq_or_lt_of_le ht.2 with ht1 | _
  · rw [ht1, sub_self, posDefWeightedGeomMean_def,
      CFC.rpow_one _ (TauCeti.conjSqrt_nonneg _ hB.nonneg),
      CFC.conjSqrt_conjSqrt_ringInverse _ _ hA, posDefWeightedGeomMean_def,
      CFC.rpow_zero _ (TauCeti.conjSqrt_nonneg _ hA.nonneg),
      CFC.conjSqrt_one _ hB.nonneg]
  set A_nh : H →L[ℂ] H := A ^ (-(1 / 2 : ℝ))
  set A_h : H →L[ℂ] H := A ^ (1 / 2 : ℝ)
  set B_nh : H →L[ℂ] H := B ^ (-(1 / 2 : ℝ))
  set B_h : H →L[ℂ] H := B ^ (1 / 2 : ℝ)
  set Y : H →L[ℂ] H := A_nh ∘L B_h
  set U : H →L[ℂ] H := Y† ∘L Y
  set V : H →L[ℂ] H := Y ∘L Y†
  have hA_nh_sa : IsSelfAdjoint A_nh := (CFC.rpow_nonneg (a := A) (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hB_h_sa : IsSelfAdjoint B_h := (CFC.rpow_nonneg (a := B) (y := (1 / 2 : ℝ))).isSelfAdjoint
  have hYadj : Y† = B_h ∘L A_nh := by
    change (A_nh ∘L B_h)† = B_h ∘L A_nh
    rw [ContinuousLinearMap.adjoint_comp, hB_h_sa.adjoint_eq, hA_nh_sa.adjoint_eq]
  have hV_eq : V = CFC.conjSqrt (Ring.inverse A) B := by
    have hB_sq : B_h * B_h = B := by
      rw [← CFC.rpow_add hB.isUnit]; norm_num; exact CFC.rpow_one B hB.nonneg
    calc
      V = (A_nh ∘L B_h) ∘L (B_h ∘L A_nh) := by dsimp only [V]; rw [hYadj]
      _ = A_nh * (B_h * B_h) * A_nh := by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = A_nh * B * A_nh := by rw [hB_sq]
      _ = CFC.conjSqrt (Ring.inverse A) B := by
        rw [CFC.conjSqrt_apply, sqrt_ringInverse_eq_rpow_neg_half hA]
  have hU_eq : U = CFC.conjSqrt B (Ring.inverse A) := by
    have hA_inv : A_nh * A_nh = Ring.inverse A := by
      rw [← CFC.rpow_add hA.isUnit]; norm_num
      exact (CFC.inverse_eq_rpow_neg_one hA).symm
    calc
      U = (B_h ∘L A_nh) ∘L (A_nh ∘L B_h) := by dsimp only [U]; rw [hYadj]
      _ = B_h * (A_nh * A_nh) * B_h := by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = B_h * Ring.inverse A * B_h := by rw [hA_inv]
      _ = CFC.conjSqrt B (Ring.inverse A) := by rw [CFC.conjSqrt_apply, sqrt_eq_rpow_half]
  have hV_pos : IsStrictlyPositive V := by
    rw [hV_eq, CFC.isStrictlyPositive_conjSqrt_iff _ _ hA.ringInverse]
    exact hB
  have hU_pos : IsStrictlyPositive U := by
    rw [hU_eq, CFC.isStrictlyPositive_conjSqrt_iff _ _ hB]
    exact hA.ringInverse
  have hinter : Y ∘L U = V ∘L Y := by
    simp only [U, V, ContinuousLinearMap.comp_assoc]
  have hf_cont : ContinuousOn (fun r : ℝ ↦ r ^ (t - 1)) (spectrum ℝ U ∪ spectrum ℝ V) := by
    refine ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl ?_
    rcases hr with hrU | hrV
    · exact (hU_pos.spectrum_pos hrU).ne'
    · exact (hV_pos.spectrum_pos hrV).ne'
  have hcfc := ContinuousLinearMap.cfc_comp_eq_comp_cfc
    hU_pos.isSelfAdjoint hV_pos.isSelfAdjoint hinter hf_cont
  have hU_rpow : cfc (fun r : ℝ ↦ r ^ (t - 1)) U = U ^ (t - 1) :=
    (CFC.rpow_eq_cfc_real hU_pos.nonneg).symm
  have hV_rpow : cfc (fun r : ℝ ↦ r ^ (t - 1)) V = V ^ (t - 1) :=
    (CFC.rpow_eq_cfc_real hV_pos.nonneg).symm
  rw [hU_rpow, hV_rpow] at hcfc
  have hVt : V ^ t = Y * (U ^ (t - 1)) * Y† := by
    have h1 : V ^ t = V ^ (t - 1) * V := by
      conv_rhs => rhs; rw [← CFC.rpow_one V hV_pos.nonneg]
      rw [← CFC.rpow_add hV_pos.isUnit, sub_add_cancel]
    calc
      V ^ t = (V ^ (t - 1)) * (Y * Y†) := by rw [h1]; rfl
      _ = ((V ^ (t - 1)) ∘L Y) * Y† := by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = (Y ∘L (U ^ (t - 1))) * Y† := by rw [hcfc]
      _ = Y * (U ^ (t - 1)) * Y† := rfl
  have hAY : A_h * Y = B_h := by
    have hmul : A_h * A_nh = 1 := CFC.rpow_mul_rpow_neg (1 / 2) hA
    calc
      A_h * Y = (A_h * A_nh) * B_h := by
        simp only [Y, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = 1 * B_h := by rw [hmul]
      _ = B_h := one_mul _
  have hYA : Y† * A_h = B_h := by
    have hmul : A_nh * A_h = 1 := CFC.rpow_neg_mul_rpow (1 / 2) hA
    calc
      Y† * A_h = B_h * (A_nh * A_h) := by
        simp only [hYadj, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = B_h * 1 := by rw [hmul]
      _ = B_h := mul_one _
  have hU_inv : Ring.inverse U = CFC.conjSqrt (Ring.inverse B) A := by
    rw [hU_eq, CFC.ringInverse_conjSqrt B (Ring.inverse A) hB, Ring.inverse_inverse hA.isUnit]
  have hU_pow : U ^ (t - 1) = (CFC.conjSqrt (Ring.inverse B) A) ^ (1 - t) := by
    rw [← hU_inv, CFC.inverse_eq_rpow_neg_one hU_pos, CFC.rpow_rpow U (-1) (1 - t) hU_pos]
    congr 1; ring
  calc
    posDefWeightedGeomMean t A B = A_h * (V ^ t) * A_h := by
      rw [posDefWeightedGeomMean_def, CFC.conjSqrt_apply, sqrt_eq_rpow_half, ← hV_eq]
    _ = (A_h * Y) * (U ^ (t - 1)) * (Y† * A_h) := by rw [hVt]; simp only [mul_assoc]
    _ = B_h * ((CFC.conjSqrt (Ring.inverse B) A) ^ (1 - t)) * B_h := by
      rw [hAY, hYA, hU_pow]
    _ = posDefWeightedGeomMean (1 - t) B A := by
      dsimp only [B_h]
      rw [posDefWeightedGeomMean_def, CFC.conjSqrt_apply (c := B), sqrt_eq_rpow_half]

/-- Joint Loewner monotonicity of `posDefWeightedGeomMean` for `t ∈ [0, 1]` when `A₁, B₁` are
strictly positive. -/
theorem posDefWeightedGeomMean_mono {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A₁ A₂ B₁ B₂ : H →L[ℂ] H} (hA₁ : IsStrictlyPositive A₁) (hB₁ : IsStrictlyPositive B₁)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    posDefWeightedGeomMean t A₁ B₁ ≤ posDefWeightedGeomMean t A₂ B₂ := by
  have hA₂ : IsStrictlyPositive A₂ := hA₁.of_le hA
  have hB₂ : IsStrictlyPositive B₂ := hB₁.of_le hB
  have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  calc
    posDefWeightedGeomMean t A₁ B₁ ≤ posDefWeightedGeomMean t A₁ B₂ :=
      posDefWeightedGeomMean_mono_right ht A₁ hB
    _ = posDefWeightedGeomMean (1 - t) B₂ A₁ :=
      posDefWeightedGeomMean_symm ht hA₁ hB₂
    _ ≤ posDefWeightedGeomMean (1 - t) B₂ A₂ :=
      posDefWeightedGeomMean_mono_right h1t B₂ hA
    _ = posDefWeightedGeomMean t A₂ B₂ := by
      rw [posDefWeightedGeomMean_symm h1t hB₂ hA₂, sub_sub_cancel]

end PosDefWeightedGeomMean

section VigierLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_sq_sub_le_norm_mul_re_inner {M : ℕ → H →L[ℂ] H}
    (hnonneg : ∀ n, 0 ≤ M n) (hanti : Antitone M) {n m : ℕ} (hnm : n ≤ m) (x : H) :
    ‖(M n - M m) x‖ ^ 2 ≤
      ‖M 0‖ * (RCLike.re ⟪M n x, x⟫_ℂ - RCLike.re ⟪M m x, x⟫_ℂ) := by
  set D : H →L[ℂ] H := M n - M m
  have hD_nonneg : 0 ≤ D := sub_nonneg.mpr (hanti hnm)
  have hD_le : D ≤ M 0 := by
    have hn0 : M n ≤ M 0 := hanti (Nat.zero_le n)
    calc
      M n - M m ≤ M n - 0 := sub_le_sub_left (hnonneg m) (M n)
      _ = M n := sub_zero _
      _ ≤ M 0 := hn0
  have hD_norm : ‖D‖ ≤ ‖M 0‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hD_le hD_nonneg
  set S : H →L[ℂ] H := CFC.sqrt D
  have hS_nonneg : 0 ≤ S := CFC.sqrt_nonneg D
  have hS_sa : IsSelfAdjoint S := hS_nonneg.isSelfAdjoint
  have hS_sq : S * S = D := CFC.sqrt_mul_sqrt_self D hD_nonneg
  have hS_norm_sq : ‖S‖ ^ 2 = ‖D‖ := by
    rw [CFC.norm_sqrt D hD_nonneg, Real.sq_sqrt (norm_nonneg D)]
  have hSx_sq : ‖S x‖ ^ 2 = RCLike.re ⟪D x, x⟫_ℂ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hS_sa.isSymmetric.apply_clm (S x) x,
      ← ContinuousLinearMap.comp_apply (f := S), ← ContinuousLinearMap.mul_def, hS_sq]
  have hDx_re : RCLike.re ⟪D x, x⟫_ℂ = RCLike.re ⟪M n x, x⟫_ℂ - RCLike.re ⟪M m x, x⟫_ℂ := by
    simp [D, inner_sub_left, map_sub]
  have hD_re_nn : 0 ≤ RCLike.re ⟪D x, x⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hD_nonneg).re_inner_nonneg_left x
  calc
    ‖D x‖ ^ 2 = ‖S (S x)‖ ^ 2 := by
      rw [← ContinuousLinearMap.comp_apply (f := S), ← ContinuousLinearMap.mul_def, hS_sq]
    _ ≤ (‖S‖ * ‖S x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm (S x)) 2
    _ = ‖S‖ ^ 2 * ‖S x‖ ^ 2 := by ring
    _ = ‖D‖ * RCLike.re ⟪D x, x⟫_ℂ := by rw [hS_norm_sq, hSx_sq]
    _ ≤ ‖M 0‖ * RCLike.re ⟪D x, x⟫_ℂ := mul_le_mul_of_nonneg_right hD_norm hD_re_nn
    _ = ‖M 0‖ * (RCLike.re ⟪M n x, x⟫_ℂ - RCLike.re ⟪M m x, x⟫_ℂ) := by rw [hDx_re]

private lemma cauchySeq_apply_of_antitone_nonneg {M : ℕ → H →L[ℂ] H}
    (hnonneg : ∀ n, 0 ≤ M n) (hanti : Antitone M) (x : H) :
    CauchySeq (fun n ↦ M n x) := by
  let a : ℕ → ℝ := fun n ↦ RCLike.re ⟪M n x, x⟫_ℂ
  have ha_anti : Antitone a := fun n m hnm ↦ by
    have hD : 0 ≤ M n - M m := sub_nonneg.mpr (hanti hnm)
    have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp hD).re_inner_nonneg_left x
    simpa [a, inner_sub_left, map_sub, sub_nonneg] using hre
  have ha_bdd : BddBelow (Set.range a) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hnonneg n)).re_inner_nonneg_left x⟩
  have ha_cauchy : CauchySeq a := (tendsto_atTop_ciInf ha_anti ha_bdd).cauchySeq
  rw [Metric.cauchySeq_iff] at ha_cauchy ⊢
  intro ε hε
  set δ : ℝ := ε ^ 2 / (‖M 0‖ + 1)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) (by positivity)
  obtain ⟨N, hN⟩ := ha_cauchy δ hδ
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  wlog hnm : n ≤ m generalizing n m
  · rw [dist_comm]
    exact this m hm n hn (le_of_not_ge hnm)
  have hsq : ‖M n x - M m x‖ ^ 2 < ε ^ 2 := by
    have hbound := norm_sq_sub_le_norm_mul_re_inner hnonneg hanti hnm x
    have hdiff_lt : a n - a m < δ := by
      have habs := hN n hn m hm
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ha_anti hnm))] at habs
      exact habs
    have hM0_lt : ‖M 0‖ < ‖M 0‖ + 1 := lt_add_one _
    have hnn : 0 ≤ a n - a m := sub_nonneg.mpr (ha_anti hnm)
    calc
      ‖M n x - M m x‖ ^ 2 = ‖(M n - M m) x‖ ^ 2 := rfl
      _ ≤ ‖M 0‖ * (a n - a m) := hbound
      _ ≤ (‖M 0‖ + 1) * (a n - a m) := mul_le_mul_of_nonneg_right hM0_lt.le hnn
      _ < (‖M 0‖ + 1) * δ := mul_lt_mul_of_pos_left hdiff_lt (by positivity)
      _ = ε ^ 2 := mul_div_cancel₀ _ (by positivity)
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

private lemma exists_strongOperatorLimit_of_antitone_nonneg {M : ℕ → H →L[ℂ] H}
    (hnonneg : ∀ n, 0 ≤ M n) (hanti : Antitone M) :
    ∃ L : H →L[ℂ] H, 0 ≤ L ∧ (∀ n, L ≤ M n) ∧
      ∀ x : H, Tendsto (fun n ↦ M n x) atTop (nhds (L x)) := by
  have hconv : ∀ x : H, ∃ y : H, Tendsto (fun n ↦ M n x) atTop (nhds y) := fun x ↦
    cauchySeq_tendsto_of_complete (cauchySeq_apply_of_antitone_nonneg hnonneg hanti x)
  choose f hf using hconv
  have hf_add : ∀ x y : H, f (x + y) = f x + f y := fun x y ↦
    tendsto_nhds_unique (hf (x + y)) <| by
      simpa only [map_add] using (hf x).add (hf y)
  have hf_smul : ∀ (c : ℂ) (x : H), f (c • x) = c • f x := fun c x ↦
    tendsto_nhds_unique (hf (c • x)) <| by
      simpa only [map_smul] using (hf x).const_smul c
  have hf_bound : ∀ x : H, ‖f x‖ ≤ ‖M 0‖ * ‖x‖ := fun x ↦ by
    have hnorm : Tendsto (fun n ↦ ‖M n x‖) atTop (nhds ‖f x‖) :=
      (hf x).norm
    refine le_of_tendsto hnorm (Eventually.of_forall fun n ↦ ?_)
    have hMn_le : ‖M n‖ ≤ ‖M 0‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (hanti (Nat.zero_le n)) (hnonneg n)
    exact (M n |>.le_opNorm x).trans (mul_le_mul_of_nonneg_right hMn_le (norm_nonneg x))
  let Llin : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul }
  let L : H →L[ℂ] H := Llin.mkContinuous ‖M 0‖ hf_bound
  have hL_tend : ∀ x : H, Tendsto (fun n ↦ M n x) atTop (nhds (L x)) := hf
  have hL_symm : L.IsSymmetric := fun x y ↦ by
    have h1 : Tendsto (fun n ↦ ⟪M n x, y⟫_ℂ) atTop (nhds ⟪L x, y⟫_ℂ) :=
      (hL_tend x).inner tendsto_const_nhds
    have h2 : Tendsto (fun n ↦ ⟪x, M n y⟫_ℂ) atTop (nhds ⟪x, L y⟫_ℂ) :=
      tendsto_const_nhds.inner (hL_tend y)
    have heq : (fun n ↦ ⟪M n x, y⟫_ℂ) = (fun n ↦ ⟪x, M n y⟫_ℂ) := by
      ext n
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hnonneg n)).isSymmetric x y
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hL_nonneg : 0 ≤ L := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨hL_symm, fun x ↦ ?_⟩
    have hre : Tendsto (fun n ↦ RCLike.re ⟪M n x, x⟫_ℂ) atTop (nhds (RCLike.re ⟪L x, x⟫_ℂ)) :=
      RCLike.continuous_re.continuousAt.tendsto.comp ((hL_tend x).inner tendsto_const_nhds)
    exact ge_of_tendsto hre (Eventually.of_forall fun n ↦
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (hnonneg n)).re_inner_nonneg_left x)
  have hL_le : ∀ n : ℕ, L ≤ M n := fun n ↦ by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def]
    refine ⟨(ContinuousLinearMap.nonneg_iff_isPositive.mp (hnonneg n)).isSymmetric.sub hL_symm,
      fun x ↦ ?_⟩
    have hre : Tendsto (fun k ↦ RCLike.re ⟪M k x, x⟫_ℂ) atTop (nhds (RCLike.re ⟪L x, x⟫_ℂ)) :=
      RCLike.continuous_re.continuousAt.tendsto.comp ((hL_tend x).inner tendsto_const_nhds)
    have hle_re : RCLike.re ⟪L x, x⟫_ℂ ≤ RCLike.re ⟪M n x, x⟫_ℂ := by
      refine le_of_tendsto hre ?_
      rw [eventually_atTop]
      refine ⟨n, fun k hk ↦ ?_⟩
      have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr (hanti hk))
      simpa [inner_sub_left, map_sub, sub_nonneg] using hpos.re_inner_nonneg_left x
    simpa [ContinuousLinearMap.reApplyInnerSelf, inner_sub_left, map_sub, sub_nonneg] using hle_re
  exact ⟨L, hL_nonneg, hL_le, hL_tend⟩

private noncomputable def vigierLimit {M : ℕ → H →L[ℂ] H}
    (hnonneg : ∀ n, 0 ≤ M n) (hanti : Antitone M) : H →L[ℂ] H :=
  (exists_strongOperatorLimit_of_antitone_nonneg hnonneg hanti).choose

private lemma vigierLimit_nonneg {M : ℕ → H →L[ℂ] H}
    (hnonneg : ∀ n, 0 ≤ M n) (hanti : Antitone M) :
    0 ≤ vigierLimit hnonneg hanti :=
  (exists_strongOperatorLimit_of_antitone_nonneg hnonneg hanti).choose_spec.1

private lemma tendsto_vigierLimit_apply {M : ℕ → H →L[ℂ] H}
    (hnonneg : ∀ n, 0 ≤ M n) (hanti : Antitone M) (x : H) :
    Tendsto (fun n ↦ M n x) atTop (nhds (vigierLimit hnonneg hanti x)) :=
  (exists_strongOperatorLimit_of_antitone_nonneg hnonneg hanti).choose_spec.2.2 x

end VigierLimit

section OperatorWeightedGeomMean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStrictlyPositive_inv_nat_smul_one (n : ℕ) :
    IsStrictlyPositive (((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  have hnonneg : (0 : H →L[ℂ] H) ≤ ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H) :=
    smul_nonneg hpos.le zero_le_one
  have hu : IsUnit (((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) := by
    have hsmul : (((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) =
        algebraMap ℂ (H →L[ℂ] H) (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Algebra.algebraMap_eq_smul_one]; rfl
    rw [hsmul]
    exact (IsUnit.mk0 (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hpos.ne')).map
      (algebraMap ℂ (H →L[ℂ] H))
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hnonneg, hu⟩

private lemma isStrictlyPositive_add_inv_nat_smul_one {A : H →L[ℂ] H} (hA : 0 ≤ A) (n : ℕ) :
    IsStrictlyPositive (A + ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) :=
  IsStrictlyPositive.nonneg_add hA (isStrictlyPositive_inv_nat_smul_one n)

private lemma antitone_inv_nat_smul_one :
    Antitone (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) := by
  intro n m hnm
  refine smul_le_smul_of_nonneg_right ?_ zero_le_one
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)

private lemma antitone_posDefWeightedGeomMean_eps {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Antitone (fun n : ℕ ↦ posDefWeightedGeomMean t
      (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1)) := by
  intro n m hnm
  have hle_eps := antitone_inv_nat_smul_one (H := H) hnm
  exact posDefWeightedGeomMean_mono ht
    (isStrictlyPositive_add_inv_nat_smul_one hA m)
    (isStrictlyPositive_add_inv_nat_smul_one hB m)
    (add_le_add le_rfl hle_eps)
    (add_le_add le_rfl hle_eps)

/-- Kubo–Ando / Ando–Hiai weighted geometric mean $A \sharp_t B$ of bounded positive operators
$0 \le A, B$ on a complex Hilbert space `H` for $t \in [0, 1]$, defined as the strong-operator
monotone limit of `posDefWeightedGeomMean t (A + (n + 1)⁻¹ • 1) (B + (n + 1)⁻¹ • 1)` as
`n → ∞`. Returns `0` outside `0 ≤ A ∧ 0 ≤ B ∧ t ∈ Set.Icc 0 1`. -/
noncomputable def operatorWeightedGeomMean (t : ℝ) (A B : H →L[ℂ] H) : H →L[ℂ] H := by
  classical
  exact if h : 0 ≤ A ∧ 0 ≤ B ∧ t ∈ Set.Icc (0 : ℝ) 1 then
    vigierLimit
      (fun n ↦ posDefWeightedGeomMean_nonneg t
        (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1))
      (antitone_posDefWeightedGeomMean_eps h.2.2 h.1 h.2.1)
  else 0

/-- Kubo–Ando symmetric geometric mean $A \sharp B = A \sharp_{1/2} B$ of bounded positive
operators on a complex Hilbert space `H`. -/
@[expose]
noncomputable def operatorGeomMean (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  operatorWeightedGeomMean (1 / 2) A B

/-- Unfolding lemma for `operatorGeomMean`. -/
theorem operatorGeomMean_def (A B : H →L[ℂ] H) :
    operatorGeomMean A B = operatorWeightedGeomMean (1 / 2) A B := rfl

/-- `operatorWeightedGeomMean t A B` is always nonnegative. -/
@[simp]
theorem operatorWeightedGeomMean_nonneg (t : ℝ) (A B : H →L[ℂ] H) :
    0 ≤ operatorWeightedGeomMean t A B := by
  classical
  unfold operatorWeightedGeomMean
  split_ifs with h
  · exact vigierLimit_nonneg _ _
  · exact le_rfl

/-- `operatorGeomMean A B` is always nonnegative. -/
@[simp]
theorem operatorGeomMean_nonneg (A B : H →L[ℂ] H) :
    0 ≤ operatorGeomMean A B :=
  operatorWeightedGeomMean_nonneg (1 / 2) A B

/-- `operatorWeightedGeomMean t A B` is always self-adjoint. -/
theorem isSelfAdjoint_operatorWeightedGeomMean (t : ℝ) (A B : H →L[ℂ] H) :
    IsSelfAdjoint (operatorWeightedGeomMean t A B) :=
  (operatorWeightedGeomMean_nonneg t A B).isSelfAdjoint

/-- `operatorGeomMean A B` is always self-adjoint. -/
theorem isSelfAdjoint_operatorGeomMean (A B : H →L[ℂ] H) :
    IsSelfAdjoint (operatorGeomMean A B) :=
  (operatorGeomMean_nonneg A B).isSelfAdjoint

/-- Strong-operator convergence characterizing `operatorWeightedGeomMean t A B`: for `0 ≤ A`,
`0 ≤ B`, and `t ∈ [0, 1]`, `posDefWeightedGeomMean t (A + (n + 1)⁻¹ • 1) (B + (n + 1)⁻¹ • 1) x`
converges to `operatorWeightedGeomMean t A B x` for every `x : H`. -/
theorem tendsto_operatorWeightedGeomMean_apply {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : H) :
    Tendsto (fun n : ℕ ↦ posDefWeightedGeomMean t
      (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) x)
      atTop (nhds (operatorWeightedGeomMean t A B x)) := by
  classical
  have h : 0 ≤ A ∧ 0 ≤ B ∧ t ∈ Set.Icc (0 : ℝ) 1 := ⟨hA, hB, ht⟩
  unfold operatorWeightedGeomMean
  split_ifs
  exact tendsto_vigierLimit_apply _ _ x

private lemma tendsto_add_inv_nat_smul_one (A : H →L[ℂ] H) :
    Tendsto (fun n : ℕ ↦ A + ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) atTop (nhds A) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) atTop (nhds 0) := by
    simpa only [zero_smul, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hnat).smul (tendsto_const_nhds (x := (1 : H →L[ℂ] H)))
  simpa only [add_zero] using tendsto_const_nhds.add h0

omit [CompleteSpace H] in
private lemma tendsto_apply_of_tendsto {F : ℕ → H →L[ℂ] H} {L : H →L[ℂ] H}
    (h : Tendsto F atTop (nhds L)) (x : H) :
    Tendsto (fun n ↦ F n x) atTop (nhds (L x)) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / (‖x‖ + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩
  simp_rw [dist_eq_norm] at hN ⊢
  calc
    ‖F n x - L x‖ = ‖(F n - L) x‖ := rfl
    _ ≤ ‖F n - L‖ * ‖x‖ := (F n - L).le_opNorm x
    _ ≤ ‖F n - L‖ * (‖x‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / (‖x‖ + 1)) * (‖x‖ + 1) := mul_lt_mul_of_pos_right (hN n hn) (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- When `A` is strictly positive and `B` is nonnegative, `operatorWeightedGeomMean t A B` agrees
with `posDefWeightedGeomMean t A B` for all `t ∈ [0, 1]`. -/
theorem operatorWeightedGeomMean_eq_posDefWeightedGeomMean {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : H →L[ℂ] H} (hA : IsStrictlyPositive A) (hB : 0 ≤ B) :
    operatorWeightedGeomMean t A B = posDefWeightedGeomMean t A B := by
  have hA_sqrt : Tendsto (fun n : ℕ ↦ CFC.sqrt (A + ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)))
      atTop (nhds (CFC.sqrt A)) :=
    (CFC.continuousOn_sqrt A hA.nonneg).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_add_inv_nat_smul_one A)
        (Eventually.of_forall fun n ↦ (isStrictlyPositive_add_inv_nat_smul_one hA.nonneg n).nonneg))
  have hA_rpow_nh : Tendsto
      (fun n : ℕ ↦ (A + ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) ^ (-(1 / 2 : ℝ)))
      atTop (nhds (A ^ (-(1 / 2 : ℝ)))) :=
    (CFC.continuousOn_rpow (-(1 / 2 : ℝ)) A hA).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_add_inv_nat_smul_one A)
        (Eventually.of_forall fun n ↦ isStrictlyPositive_add_inv_nat_smul_one hA.nonneg n))
  let C (n : ℕ) : H →L[ℂ] H :=
    CFC.conjSqrt (Ring.inverse (A + ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)))
      (B + ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H))
  let C₀ : H →L[ℂ] H := CFC.conjSqrt (Ring.inverse A) B
  have hC_tend : Tendsto C atTop (nhds C₀) := by
    have hC_eq (n : ℕ) : C n =
        (A + ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) ^ (-(1 / 2 : ℝ)) *
          (B + ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) *
          (A + ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : H →L[ℂ] H)) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [C]
      rw [CFC.conjSqrt_apply,
        sqrt_ringInverse_eq_rpow_neg_half (isStrictlyPositive_add_inv_nat_smul_one hA.nonneg n)]
    have hC₀_eq : C₀ = A ^ (-(1 / 2 : ℝ)) * B * A ^ (-(1 / 2 : ℝ)) := by
      dsimp only [C₀]; rw [CFC.conjSqrt_apply, sqrt_ringInverse_eq_rpow_neg_half hA]
    change Tendsto (fun n : ℕ ↦ C n) atTop (nhds C₀)
    simp_rw [hC_eq]; rw [hC₀_eq]
    exact (hA_rpow_nh.mul (tendsto_add_inv_nat_smul_one B)).mul hA_rpow_nh
  have hC_rpow_tend : Tendsto (fun n : ℕ ↦ C n ^ t) atTop (nhds (C₀ ^ t)) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h1 : (fun n : ℕ ↦ C n ^ (0 : ℝ)) = fun _ ↦ 1 := by
        funext n
        exact CFC.rpow_zero (C n) (TauCeti.conjSqrt_nonneg _
          (isStrictlyPositive_add_inv_nat_smul_one hB n).nonneg)
      rw [h1, CFC.rpow_zero C₀ (TauCeti.conjSqrt_nonneg _ hB)]
      exact tendsto_const_nhds
    · let q : ℝ≥0 := ⟨t, ht.1⟩
      have hq : (0 : ℝ≥0) < q := by exact_mod_cast ht_pos
      have ht_coe : (q : ℝ) = t := rfl
      have hC_nnrpow : (fun n : ℕ ↦ C n ^ t) = fun n : ℕ ↦ C n ^ q := by
        funext n; rw [← ht_coe]; exact (CFC.nnrpow_eq_rpow hq).symm
      rw [hC_nnrpow, ← ht_coe, ← CFC.nnrpow_eq_rpow hq]
      refine (CFC.continuousOn_nnrpow q C₀ (TauCeti.conjSqrt_nonneg _ hB)).tendsto.comp ?_
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hC_tend
        (Eventually.of_forall fun n ↦
          TauCeti.conjSqrt_nonneg _ (isStrictlyPositive_add_inv_nat_smul_one hB n).nonneg)
  have hM_tend : Tendsto (fun n : ℕ ↦ posDefWeightedGeomMean t
      (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1))
      atTop (nhds (posDefWeightedGeomMean t A B)) := by
    have hLHS : (fun n : ℕ ↦ posDefWeightedGeomMean t
        (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1)) =
        fun n : ℕ ↦ CFC.sqrt (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) * (C n ^ t) *
          CFC.sqrt (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) := by
      funext n; rw [posDefWeightedGeomMean_def, CFC.conjSqrt_apply]
    rw [hLHS, posDefWeightedGeomMean_def, CFC.conjSqrt_apply]
    exact (hA_sqrt.mul hC_rpow_tend).mul hA_sqrt
  ext x
  exact tendsto_nhds_unique
    (tendsto_operatorWeightedGeomMean_apply ht hA.nonneg hB x)
    (tendsto_apply_of_tendsto hM_tend x)

/-- When `A` is strictly positive and `B` is nonnegative, `operatorWeightedGeomMean t A B` agrees
with the explicit `CFC.rpow` sandwich formula for all `t ∈ [0, 1]`. -/
theorem operatorWeightedGeomMean_eq_rpow_sandwich {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A B : H →L[ℂ] H} (hA : IsStrictlyPositive A) (hB : 0 ≤ B) :
    operatorWeightedGeomMean t A B =
      (A ^ (1 / 2 : ℝ)) * ((A ^ (-(1 / 2 : ℝ)) * B * A ^ (-(1 / 2 : ℝ))) ^ t) *
        (A ^ (1 / 2 : ℝ)) := by
  rw [operatorWeightedGeomMean_eq_posDefWeightedGeomMean ht hA hB,
    posDefWeightedGeomMean_eq_rpow_sandwich hA hB]

/-- When `A` is strictly positive and `B` is nonnegative, `operatorGeomMean A B` coincides with
`TauCeti.geometricMean A B`. -/
theorem operatorGeomMean_eq_geometricMean {A B : H →L[ℂ] H}
    (hA : IsStrictlyPositive A) (hB : 0 ≤ B) :
    operatorGeomMean A B = TauCeti.geometricMean A B := by
  rw [operatorGeomMean_def,
    operatorWeightedGeomMean_eq_posDefWeightedGeomMean (by norm_num) hA hB,
    posDefWeightedGeomMean_half_eq_geometricMean]

/-- Idempotence of `operatorWeightedGeomMean` for any nonnegative operator `0 ≤ A` and
`t ∈ [0, 1]`, without requiring invertibility. -/
theorem operatorWeightedGeomMean_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {A : H →L[ℂ] H}
    (hA : 0 ≤ A) :
    operatorWeightedGeomMean t A A = A := by
  ext x
  have hconst (n : ℕ) : posDefWeightedGeomMean t
      (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) =
      A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1 := by
    have hpos := isStrictlyPositive_add_inv_nat_smul_one hA n
    rw [posDefWeightedGeomMean_def, CFC.conjSqrt_ringInverse_self _ hpos, CFC.one_rpow,
      CFC.conjSqrt_one _ hpos.nonneg]
  have hpt1 : Tendsto (fun n : ℕ ↦ posDefWeightedGeomMean t
      (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) x)
      atTop (nhds (A x)) := by
    simp_rw [hconst]
    exact tendsto_apply_of_tendsto (tendsto_add_inv_nat_smul_one A) x
  exact tendsto_nhds_unique (tendsto_operatorWeightedGeomMean_apply ht hA hA x) hpt1

/-- Idempotence of `operatorGeomMean` for any nonnegative operator `0 ≤ A`. -/
@[simp]
theorem operatorGeomMean_self {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    operatorGeomMean A A = A :=
  operatorWeightedGeomMean_self (by norm_num) hA

/-- Transpose symmetry of `operatorWeightedGeomMean` for all nonnegative `A, B` and `t ∈ [0, 1]`:
`operatorWeightedGeomMean t A B = operatorWeightedGeomMean (1 - t) B A`. -/
theorem operatorWeightedGeomMean_symm {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    operatorWeightedGeomMean t A B = operatorWeightedGeomMean (1 - t) B A := by
  have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  ext x
  have heq (n : ℕ) :
      posDefWeightedGeomMean t (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) x =
      posDefWeightedGeomMean (1 - t) (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1)
        (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) x := by
    rw [posDefWeightedGeomMean_symm ht
      (isStrictlyPositive_add_inv_nat_smul_one hA n)
      (isStrictlyPositive_add_inv_nat_smul_one hB n)]
  have hpt1 := tendsto_operatorWeightedGeomMean_apply ht hA hB x
  have hpt2 := tendsto_operatorWeightedGeomMean_apply h1t hB hA x
  simp_rw [heq] at hpt1
  exact tendsto_nhds_unique hpt1 hpt2

/-- Commutativity of `operatorGeomMean` for nonnegative operators `0 ≤ A, B`. -/
theorem operatorGeomMean_comm {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    operatorGeomMean A B = operatorGeomMean B A := by
  have h := operatorWeightedGeomMean_symm (t := 1 / 2) (by norm_num) hA hB
  norm_num at h
  exact h

private lemma le_of_forall_re_inner_le {S T : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hle : ∀ x : H, RCLike.re ⟪S x, x⟫_ℂ ≤ RCLike.re ⟪T x, x⟫_ℂ) :
    S ≤ T := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨hT.sub hS, fun x ↦ ?_⟩
  simpa [ContinuousLinearMap.reApplyInnerSelf, inner_sub_left, map_sub, sub_nonneg] using hle x

/-- Joint Loewner monotonicity of `operatorWeightedGeomMean` on nonnegative operators for
`t ∈ [0, 1]`. -/
theorem operatorWeightedGeomMean_mono {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {A₁ A₂ B₁ B₂ : H →L[ℂ] H} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    operatorWeightedGeomMean t A₁ B₁ ≤ operatorWeightedGeomMean t A₂ B₂ := by
  have hA₂ : 0 ≤ A₂ := hA₁.trans hA
  have hB₂ : 0 ≤ B₂ := hB₁.trans hB
  refine le_of_forall_re_inner_le
    (isSelfAdjoint_operatorWeightedGeomMean t A₁ B₁)
    (isSelfAdjoint_operatorWeightedGeomMean t A₂ B₂) fun x ↦ ?_
  have h1 : Tendsto (fun n : ℕ ↦ RCLike.re ⟪posDefWeightedGeomMean t
      (A₁ + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (B₁ + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) x, x⟫_ℂ)
      atTop (nhds (RCLike.re ⟪operatorWeightedGeomMean t A₁ B₁ x, x⟫_ℂ)) :=
    RCLike.continuous_re.continuousAt.tendsto.comp
      ((tendsto_operatorWeightedGeomMean_apply ht hA₁ hB₁ x).inner tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ RCLike.re ⟪posDefWeightedGeomMean t
      (A₂ + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (B₂ + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) x, x⟫_ℂ)
      atTop (nhds (RCLike.re ⟪operatorWeightedGeomMean t A₂ B₂ x, x⟫_ℂ)) :=
    RCLike.continuous_re.continuousAt.tendsto.comp
      ((tendsto_operatorWeightedGeomMean_apply ht hA₂ hB₂ x).inner tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n ↦ ?_)
  have hA_eps : A₁ + ((n + 1 : ℝ)⁻¹ : ℝ) • 1 ≤ A₂ + ((n + 1 : ℝ)⁻¹ : ℝ) • 1 :=
    add_le_add hA le_rfl
  have hB_eps : B₁ + ((n + 1 : ℝ)⁻¹ : ℝ) • 1 ≤ B₂ + ((n + 1 : ℝ)⁻¹ : ℝ) • 1 :=
    add_le_add hB le_rfl
  have hmono := posDefWeightedGeomMean_mono ht
    (isStrictlyPositive_add_inv_nat_smul_one hA₁ n)
    (isStrictlyPositive_add_inv_nat_smul_one hB₁ n) hA_eps hB_eps
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hmono)
  simpa [inner_sub_left, map_sub, sub_nonneg] using hpos.re_inner_nonneg_left x

/-- Operator arithmetic–geometric mean inequality: `2 • operatorGeomMean A B ≤ A + B` for all
nonnegative `0 ≤ A, B`. -/
theorem two_smul_operatorGeomMean_le_add {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (2 : ℝ) • operatorGeomMean A B ≤ A + B := by
  refine le_of_forall_re_inner_le
    ((smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (operatorGeomMean_nonneg A B)).isSelfAdjoint)
    (hA.isSelfAdjoint.add hB.isSelfAdjoint) fun x ↦ ?_
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  let M : ℕ → H →L[ℂ] H := fun n ↦
    posDefWeightedGeomMean (1 / 2) (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1)
  have hM_tend : Tendsto (fun n : ℕ ↦ 2 * RCLike.re ⟪M n x, x⟫_ℂ)
      atTop (nhds (2 * RCLike.re ⟪operatorGeomMean A B x, x⟫_ℂ)) :=
    tendsto_const_nhds.mul <| RCLike.continuous_re.continuousAt.tendsto.comp
      ((tendsto_operatorWeightedGeomMean_apply ht hA hB x).inner tendsto_const_nhds)
  have hR_tend : Tendsto (fun n : ℕ ↦ RCLike.re ⟪((A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) +
      (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1)) x, x⟫_ℂ)
      atTop (nhds (RCLike.re ⟪(A + B) x, x⟫_ℂ)) := by
    have hsum := (tendsto_add_inv_nat_smul_one A).add (tendsto_add_inv_nat_smul_one B)
    exact RCLike.continuous_re.continuousAt.tendsto.comp
      ((tendsto_apply_of_tendsto hsum x).inner tendsto_const_nhds)
  have hle_n : ∀ n : ℕ, 2 * RCLike.re ⟪M n x, x⟫_ℂ ≤
      RCLike.re ⟪((A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) + (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1)) x, x⟫_ℂ := by
    intro n
    have ham := TauCeti.geometricMean_add_geometricMean_le
      (isStrictlyPositive_add_inv_nat_smul_one hA n)
      (isStrictlyPositive_add_inv_nat_smul_one hB n).nonneg
    rw [← posDefWeightedGeomMean_half_eq_geometricMean] at ham
    have hre :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr ham)).re_inner_nonneg_left x
    dsimp only [M]
    simp only [sub_apply, add_apply, inner_sub_left, inner_add_left, map_sub, map_add,
      sub_nonneg] at hre ⊢
    linarith
  have hlim := le_of_tendsto_of_tendsto hM_tend hR_tend (Eventually.of_forall hle_n)
  simpa [smul_apply, ← Complex.coe_smul, inner_smul_left, RCLike.re_to_complex] using hlim

private lemma re_inner_geometricMean_le_sqrt {A B : H →L[ℂ] H}
    (hA : IsStrictlyPositive A) (hB : 0 ≤ B) (x : H) :
    RCLike.re ⟪TauCeti.geometricMean A B x, x⟫_ℂ ≤
      √(RCLike.re ⟪A x, x⟫_ℂ * RCLike.re ⟪B x, x⟫_ℂ) := by
  set R : H →L[ℂ] H := CFC.sqrt A
  set S : H →L[ℂ] H := CFC.sqrt (CFC.conjSqrt (Ring.inverse A) B)
  have hR_sa : IsSelfAdjoint R := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hR_sq : R * R = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hS_sq : S * S = CFC.conjSqrt (Ring.inverse A) B :=
    CFC.sqrt_mul_sqrt_self _ (TauCeti.conjSqrt_nonneg _ hB)
  have hgm : TauCeti.geometricMean A B = R * S * R := by
    rw [TauCeti.geometricMean_def, CFC.conjSqrt_apply]
  have hinner_eq : ⟪TauCeti.geometricMean A B x, x⟫_ℂ = ⟪S (R x), R x⟫_ℂ := by
    rw [hgm, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hR_sa.isSymmetric.apply_clm (S (R x)) x]
  have hRx_sq : ‖R x‖ ^ 2 = RCLike.re ⟪A x, x⟫_ℂ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hR_sa.isSymmetric.apply_clm (R x) x,
      ← ContinuousLinearMap.comp_apply (f := R), ← ContinuousLinearMap.mul_def, hR_sq]
  have hSRx_sq : ‖S (R x)‖ ^ 2 = RCLike.re ⟪B x, x⟫_ℂ := by
    have hconj : R * (S * S) * R = B := by
      rw [hS_sq]
      simpa [CFC.conjSqrt_apply, R] using CFC.conjSqrt_conjSqrt_ringInverse A B hA
    have hmul_app : R ((S * S) (R x)) = (R * (S * S) * R) x := rfl
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hS_sa.isSymmetric.apply_clm (S (R x)) (R x),
      ← ContinuousLinearMap.comp_apply (f := S), ← ContinuousLinearMap.mul_def,
      ← hR_sa.isSymmetric.apply_clm ((S * S) (R x)) x, hmul_app, hconj]
  calc
    RCLike.re ⟪TauCeti.geometricMean A B x, x⟫_ℂ = RCLike.re ⟪S (R x), R x⟫_ℂ := by rw [hinner_eq]
    _ ≤ ‖⟪S (R x), R x⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖S (R x)‖ * ‖R x‖ := norm_inner_le_norm _ _
    _ = √(‖S (R x)‖ ^ 2) * √(‖R x‖ ^ 2) := by
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ = √(‖S (R x)‖ ^ 2 * ‖R x‖ ^ 2) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = √(RCLike.re ⟪A x, x⟫_ℂ * RCLike.re ⟪B x, x⟫_ℂ) := by rw [hSRx_sq, hRx_sq, mul_comm]

private lemma tendsto_re_inner_add_eps (A : H →L[ℂ] H) (x : H) :
    Tendsto (fun n : ℕ ↦ RCLike.re ⟪(A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) x, x⟫_ℂ)
      atTop (nhds (RCLike.re ⟪A x, x⟫_ℂ)) :=
  RCLike.continuous_re.continuousAt.tendsto.comp
    ((tendsto_apply_of_tendsto (tendsto_add_inv_nat_smul_one A) x).inner tendsto_const_nhds)

/-- Positive-operator quadratic-form Cauchy–Schwarz inequality: for all nonnegative operators
`0 ≤ A, B` on a complex Hilbert space `H` and all `x : H`,
`RCLike.re ⟪operatorGeomMean A B x, x⟫_ℂ ≤ √(RCLike.re ⟪A x, x⟫_ℂ * RCLike.re ⟪B x, x⟫_ℂ)`. -/
theorem re_inner_operatorGeomMean_le_sqrt {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (x : H) :
    RCLike.re ⟪operatorGeomMean A B x, x⟫_ℂ ≤
      √(RCLike.re ⟪A x, x⟫_ℂ * RCLike.re ⟪B x, x⟫_ℂ) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hLHS : Tendsto (fun n : ℕ ↦ RCLike.re ⟪posDefWeightedGeomMean (1 / 2)
      (A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) (B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) x, x⟫_ℂ)
      atTop (nhds (RCLike.re ⟪operatorGeomMean A B x, x⟫_ℂ)) :=
    RCLike.continuous_re.continuousAt.tendsto.comp
      ((tendsto_operatorWeightedGeomMean_apply ht hA hB x).inner tendsto_const_nhds)
  have hRHS : Tendsto (fun n : ℕ ↦ √(RCLike.re ⟪(A + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) x, x⟫_ℂ *
      RCLike.re ⟪(B + ((n + 1 : ℝ)⁻¹ : ℝ) • 1) x, x⟫_ℂ))
      atTop (nhds √(RCLike.re ⟪A x, x⟫_ℂ * RCLike.re ⟪B x, x⟫_ℂ)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_re_inner_add_eps A x).mul (tendsto_re_inner_add_eps B x))
  refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [posDefWeightedGeomMean_half_eq_geometricMean]
  exact re_inner_geometricMean_le_sqrt
    (isStrictlyPositive_add_inv_nat_smul_one hA n)
    (isStrictlyPositive_add_inv_nat_smul_one hB n).nonneg x

end OperatorWeightedGeomMean

section Benchmark

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: a rank-one orthogonal projection `P` is
nonnegative (`0 ≤ P`), non-invertible (`¬ IsUnit P`), nonzero (`P ≠ 0`), and satisfies
`operatorGeomMean P P = P ≠ 0` (avoiding the `Ring.inverse` zero collapse). -/
theorem exists_non_isUnit_operatorGeomMean_self_ne_zero :
    ∃ P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ P ∧ ¬ IsUnit P ∧ P ≠ 0 ∧ operatorGeomMean P P = P := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P := InnerProductSpace.rankOne ℂ e₀ e₀
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he_ne (i : Fin 2) : EuclideanSpace.single i (1 : ℂ) ≠ 0 := fun h ↦ by
    have hn : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := horth.1 i
    rw [h, norm_zero] at hn; norm_num at hn
  have hP_nonneg : 0 ≤ P :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP_e₀ : P e₀ = e₀ := by
    rw [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, horth.1 0]; simp
  have hP_e₁ : P e₁ = 0 := by rw [InnerProductSpace.rankOne_apply, horth.2 (by decide), zero_smul]
  have hP_ne : P ≠ 0 := fun h ↦ he_ne 0 (by change e₀ = 0; rw [← hP_e₀, h, zero_apply])
  have hP_not_unit : ¬ IsUnit P := fun hu ↦
    he_ne 1 ((ContinuousLinearMap.isUnit_iff_bijective.mp hu).injective (by rw [hP_e₁, map_zero]))
  exact ⟨P, hP_nonneg, hP_not_unit, hP_ne, operatorGeomMean_self hP_nonneg⟩

end Benchmark

end Papers.arxiv_2204_07622
