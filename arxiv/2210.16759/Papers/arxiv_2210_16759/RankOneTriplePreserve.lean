module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v1), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Papers.arxiv_2210_16759.BanachCartanRigidity
import Papers.arxiv_2210_16759.MoebiusTransforms
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Jordan Triple Preservation of Surjective Linear Isometries

Proves that every surjective `ℂ`-linear isometry `L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H)` between
complex Hilbert spaces preserves the Jordan triple product
`L (X ∘L B† ∘L X) = L X ∘L (L B)† ∘L L X` (`preserves_triple_of_linearIsometryEquiv`) via Cartan
origin-fixing unit-ball rigidity and second-order Möbius asymptotics (`arXiv:2210.16759v1`).

## Main declarations
* `Papers.arxiv_2210_16759.preserves_triple_of_linearIsometryEquiv`

## Source correspondence
* `\label{eq:12}` (Section 2, `main.tex` lines 192–196):
  `preserves_triple_of_linearIsometryEquiv`.
-/

public section

open ContinuousLinearMap InnerProductSpace Metric Set
open scoped ComplexConjugate InnerProductSpace InnerProduct

namespace Papers.arxiv_2210_16759

noncomputable section

local notation "L[" X ", " Y "]" => X →L[ℂ] Y

/-! ### 1. Defect square-root and Neumann perturbation bounds -/

section PerturbationBounds

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma nonneg_one_sub_comp_adjoint {T : L[F, E]} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : L[E, E]) - T ∘L T† :=
  sub_nonneg.mpr (T.self_comp_adjoint_le_one_iff.mpr hT)

private lemma nonneg_one_sub_adjoint_comp {T : L[F, E]} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : L[F, F]) - T† ∘L T := by
  have hTadj : ‖T†‖ ≤ 1 := by simpa only [LinearIsometryEquiv.norm_map] using hT
  simpa only [adjoint_adjoint] using nonneg_one_sub_comp_adjoint hTadj

private lemma norm_one_sub_posSqrt_one_sub_le {M : L[E, E]}
    (hM : 0 ≤ (1 : L[E, E]) - M) :
    ‖(1 : L[E, E]) - (1 - M).posSqrt‖ ≤ ‖M‖ := by
  set S : L[E, E] := (1 - M).posSqrt
  set D : L[E, E] := (1 : L[E, E]) - S
  refine D.opNorm_le_bound (norm_nonneg M) fun x ↦ ?_
  by_cases hDx : D x = 0
  · rw [hDx, norm_zero]; positivity
  · set z : E := D x
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hDx
    have hS_pos : 0 ≤ RCLike.re ⟪S z, z⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (posSqrt_nonneg (1 - M))).re_inner_nonneg_left z
    have hsum_z : z + S z = M x := by
      have hSS : (S ∘L S) x = (1 - M) x := congr(($(posSqrt_comp_posSqrt hM)) x)
      have hz_eq : z = x - S x := rfl
      calc z + S z = (x - S x) + (S x - S (S x)) := by rw [hz_eq, map_sub]
        _ = x - (S ∘L S) x := by abel
        _ = M x := by rw [hSS, sub_apply]; change x - (x - M x) = M x; abel
    have hsq : ‖z‖ ^ 2 ≤ (‖M‖ * ‖x‖) * ‖z‖ := by
      calc ‖z‖ ^ 2 = RCLike.re ⟪z, z⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
        _ ≤ RCLike.re ⟪z, z⟫_ℂ + RCLike.re ⟪S z, z⟫_ℂ := le_add_of_nonneg_right hS_pos
        _ = RCLike.re ⟪z + S z, z⟫_ℂ := by rw [inner_add_left, map_add]
        _ = RCLike.re ⟪M x, z⟫_ℂ := by rw [hsum_z]
        _ ≤ ‖⟪M x, z⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖M x‖ * ‖z‖ := norm_inner_le_norm _ _
        _ ≤ (‖M‖ * ‖x‖) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (M.le_opNorm x) (norm_nonneg z)
    nlinarith

private lemma isUnit_one_sub_of_opNorm_le_half {W : L[E, E]} (hW : ‖W‖ ≤ 1 / 2) :
    IsUnit ((1 : L[E, E]) - W) :=
  (Units.oneSub W (by linarith)).isUnit

private lemma isUnit_one_add_of_opNorm_le_half {W : L[E, E]} (hW : ‖W‖ ≤ 1 / 2) :
    IsUnit ((1 : L[E, E]) + W) := by
  have h := (Units.oneSub (-W) (by rw [norm_neg]; linarith)).isUnit
  change IsUnit ((1 : L[E, E]) - -W) at h
  rwa [sub_neg_eq_add] at h

private lemma norm_ringInverse_one_sub_le_two {W : L[E, E]} (hW : ‖W‖ ≤ 1 / 2) :
    ‖Ring.inverse ((1 : L[E, E]) - W)‖ ≤ 2 := by
  set R : L[E, E] := Ring.inverse ((1 : L[E, E]) - W)
  have hmul : ((1 : L[E, E]) - W) ∘L R = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_of_opNorm_le_half hW)
  refine R.opNorm_le_bound zero_le_two fun y ↦ ?_
  have hy : y = R y - W (R y) := by
    have h1 := congr($hmul y)
    simpa [sub_apply] using h1.symm
  have htri : ‖R y‖ ≤ ‖y‖ + ‖W (R y)‖ := by
    calc ‖R y‖ = ‖(R y - W (R y)) + W (R y)‖ := by rw [sub_add_cancel]
      _ ≤ ‖R y - W (R y)‖ + ‖W (R y)‖ := norm_add_le _ _
      _ = ‖y‖ + ‖W (R y)‖ := by rw [← hy]
  have hWry : ‖W (R y)‖ ≤ (1 / 2) * ‖R y‖ :=
    (W.le_opNorm (R y)).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  linarith

private lemma norm_ringInverse_one_add_le_two {W : L[E, E]} (hW : ‖W‖ ≤ 1 / 2) :
    ‖Ring.inverse ((1 : L[E, E]) + W)‖ ≤ 2 := by
  have h := norm_ringInverse_one_sub_le_two (W := -W) (by rwa [norm_neg])
  change ‖Ring.inverse ((1 : L[E, E]) - -W)‖ ≤ 2 at h
  rwa [sub_neg_eq_add] at h

private lemma norm_ringInverse_one_sub_sub_one_le {W : L[E, E]} (hW : ‖W‖ ≤ 1 / 2) :
    ‖Ring.inverse ((1 : L[E, E]) - W) - 1‖ ≤ 2 * ‖W‖ := by
  set R : L[E, E] := Ring.inverse ((1 : L[E, E]) - W)
  have hmul : R ∘L ((1 : L[E, E]) - W) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_one_sub_of_opNorm_le_half hW)
  have heq : R - 1 = R ∘L W := by
    have h1 : R - R ∘L W = 1 := by
      change R * (1 - W) = 1 at hmul
      rwa [mul_sub, mul_one] at hmul
    calc R - 1 = (R - R ∘L W + R ∘L W) - 1 := by rw [sub_add_cancel]
      _ = (1 + R ∘L W) - 1 := by rw [h1]
      _ = R ∘L W := add_sub_cancel_left 1 (R ∘L W)
  rw [heq]
  exact (opNorm_comp_le R W).trans
    (mul_le_mul_of_nonneg_right (norm_ringInverse_one_sub_le_two hW) (norm_nonneg W))

private lemma norm_ringInverse_one_add_sub_one_sub_le {W : L[E, E]} (hW : ‖W‖ ≤ 1 / 2) :
    ‖Ring.inverse ((1 : L[E, E]) + W) - ((1 : L[E, E]) - W)‖ ≤ 2 * (‖W‖ * ‖W‖) := by
  set R : L[E, E] := Ring.inverse ((1 : L[E, E]) + W)
  have hmul : R ∘L ((1 : L[E, E]) + W) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_one_add_of_opNorm_le_half hW)
  have hprod : ((1 : L[E, E]) + W) ∘L ((1 : L[E, E]) - W) = 1 - W ∘L W := by
    change (1 + W) * (1 - W) = 1 - W * W
    noncomm_ring
  have heq : R - ((1 : L[E, E]) - W) = R ∘L (W ∘L W) := by
    have h1 : R ∘L ((1 : L[E, E]) - W ∘L W) = 1 - W := by
      rw [← hprod, ← comp_assoc, hmul]
      change 1 * (1 - W) = 1 - W
      rw [one_mul]
    have h2 : R - R ∘L (W ∘L W) = 1 - W := by
      change R * (1 - W * W) = 1 - W at h1
      rwa [mul_sub, mul_one] at h1
    calc R - (1 - W) = (R - R ∘L (W ∘L W) + R ∘L (W ∘L W)) - (1 - W) := by rw [sub_add_cancel]
      _ = ((1 - W) + R ∘L (W ∘L W)) - (1 - W) := by rw [h2]
      _ = R ∘L (W ∘L W) := add_sub_cancel_left _ _
  rw [heq]
  calc ‖R ∘L (W ∘L W)‖ ≤ ‖R‖ * ‖W ∘L W‖ := opNorm_comp_le _ _
    _ ≤ 2 * (‖W‖ * ‖W‖) :=
        mul_le_mul (norm_ringInverse_one_add_le_two hW) (opNorm_comp_le W W)
          (norm_nonneg _) zero_le_two

end PerturbationBounds

/-! ### 3. First- and second-order Möbius asymptotics -/

section MoebiusAsymptotics

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma operatorMoebius_first_order_bound
    {B Y : L[K, H]} (hB : ‖B‖ ≤ 1 / 2) (hY : ‖Y‖ ≤ 1 / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    ‖operatorMoebius ((t : ℂ) • B) Y - Y‖ ≤ 16 * t := by
  set b : L[K, H] := (t : ℂ) • B
  have hb_norm : ‖b‖ ≤ t := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
    nlinarith [norm_nonneg B]
  have hbadj_norm : ‖b†‖ ≤ t := by rwa [LinearIsometryEquiv.norm_map]
  have hb_le_one : ‖b‖ ≤ 1 := by linarith
  set SH : L[H, H] := ((1 : L[H, H]) - b ∘L b†).posSqrt
  set SK : L[K, K] := ((1 : L[K, K]) - b† ∘L b).posSqrt
  set IH : L[H, H] := Ring.inverse SH
  set W : L[K, K] := b† ∘L Y
  set IM : L[K, K] := Ring.inverse ((1 : L[K, K]) + W)
  have hMH_norm : ‖b ∘L b†‖ ≤ t ^ 2 :=
    (opNorm_comp_le b (b†)).trans (by nlinarith [norm_nonneg b, norm_nonneg (b†)])
  have hMK_norm : ‖b† ∘L b‖ ≤ t ^ 2 :=
    (opNorm_comp_le (b†) b).trans (by nlinarith [norm_nonneg b, norm_nonneg (b†)])
  have ht_sq_le : t ^ 2 ≤ t := by nlinarith
  have hSH_diff : ‖(1 : L[H, H]) - SH‖ ≤ t ^ 2 :=
    (norm_one_sub_posSqrt_one_sub_le (nonneg_one_sub_comp_adjoint hb_le_one)).trans hMH_norm
  have hSK_diff : ‖(1 : L[K, K]) - SK‖ ≤ t ^ 2 :=
    (norm_one_sub_posSqrt_one_sub_le (nonneg_one_sub_adjoint_comp hb_le_one)).trans hMK_norm
  have hSH_half : ‖(1 : L[H, H]) - SH‖ ≤ 1 / 2 := by linarith
  have hIH_norm : ‖IH‖ ≤ 2 := by
    have h := norm_ringInverse_one_sub_le_two hSH_half
    simpa [IH, sub_sub_cancel] using h
  have hIH_diff : ‖IH - 1‖ ≤ 2 * t ^ 2 := by
    have h := norm_ringInverse_one_sub_sub_one_le hSH_half
    have h' : ‖IH - 1‖ ≤ 2 * ‖(1 : L[H, H]) - SH‖ := by simpa [IH, sub_sub_cancel] using h
    linarith
  have hSK_norm : ‖SK‖ ≤ 2 := by
    have h := norm_sub_le (1 : L[K, K]) ((1 : L[K, K]) - SK)
    rw [sub_sub_cancel] at h
    have h1 : ‖(1 : L[K, K])‖ ≤ 1 := norm_id_le
    linarith
  have hW_norm : ‖W‖ ≤ t :=
    (opNorm_comp_le (b†) Y).trans (by nlinarith [norm_nonneg (b†), norm_nonneg Y])
  have hW_half : ‖W‖ ≤ 1 / 2 := by linarith
  have hIM_norm : ‖IM‖ ≤ 2 := norm_ringInverse_one_add_le_two hW_half
  have hIM_diff : ‖IM - 1‖ ≤ 2 * t := by
    have h := norm_ringInverse_one_add_sub_one_sub_le hW_half
    have htri : ‖IM - 1‖ ≤ ‖IM - ((1 : L[K, K]) - W)‖ + ‖W‖ := by
      calc ‖IM - 1‖ = ‖(IM - (1 - W)) - W‖ := by congr 1; abel
        _ ≤ ‖IM - (1 - W)‖ + ‖W‖ := norm_sub_le _ _
    nlinarith [norm_nonneg W]
  have hYb_norm : ‖Y + b‖ ≤ 1 := (norm_add_le Y b).trans (by linarith)
  have hdecomp : operatorMoebius b Y - Y =
      (IH - 1) ∘L ((Y + b) ∘L IM ∘L SK) +
      (Y + b) ∘L ((IM - 1) ∘L SK) +
      (Y + b) ∘L (SK - 1) + b := by
    rw [operatorMoebius_def]
    change IH ∘L (Y + b) ∘L IM ∘L SK - Y = _
    ext x
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
      map_add, map_sub]
    abel
  have h1 : ‖(IH - 1) ∘L ((Y + b) ∘L IM ∘L SK)‖ ≤ 8 * t ^ 2 := by
    calc ‖(IH - 1) ∘L ((Y + b) ∘L IM ∘L SK)‖
      _ ≤ ‖IH - 1‖ * ‖(Y + b) ∘L IM ∘L SK‖ := opNorm_comp_le _ _
      _ ≤ ‖IH - 1‖ * (‖Y + b‖ * ‖IM ∘L SK‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖IH - 1‖ * (‖Y + b‖ * (‖IM‖ * ‖SK‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (2 * t ^ 2) * (1 * (2 * 2)) := by gcongr
      _ = 8 * t ^ 2 := by ring
  have h2 : ‖(Y + b) ∘L ((IM - 1) ∘L SK)‖ ≤ 4 * t := by
    calc ‖(Y + b) ∘L ((IM - 1) ∘L SK)‖
      _ ≤ ‖Y + b‖ * ‖(IM - 1) ∘L SK‖ := opNorm_comp_le _ _
      _ ≤ ‖Y + b‖ * (‖IM - 1‖ * ‖SK‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * ((2 * t) * 2) := by gcongr
      _ = 4 * t := by ring
  have h3 : ‖(Y + b) ∘L (SK - 1)‖ ≤ t ^ 2 := by
    have hSK_diff' : ‖SK - 1‖ ≤ t ^ 2 := by rwa [norm_sub_rev]
    calc ‖(Y + b) ∘L (SK - 1)‖ ≤ ‖Y + b‖ * ‖SK - 1‖ := opNorm_comp_le _ _
      _ ≤ 1 * t ^ 2 := by gcongr
      _ = t ^ 2 := one_mul _
  rw [hdecomp]
  have htri1 := norm_add_le
    ((IH - 1) ∘L ((Y + b) ∘L IM ∘L SK) + (Y + b) ∘L ((IM - 1) ∘L SK) + (Y + b) ∘L (SK - 1)) b
  have htri2 := norm_add_le
    ((IH - 1) ∘L ((Y + b) ∘L IM ∘L SK) + (Y + b) ∘L ((IM - 1) ∘L SK)) ((Y + b) ∘L (SK - 1))
  have htri3 := norm_add_le
    ((IH - 1) ∘L ((Y + b) ∘L IM ∘L SK)) ((Y + b) ∘L ((IM - 1) ∘L SK))
  linarith

private lemma operatorMoebius_second_order_bound
    {B Y : L[K, H]} (hB : ‖B‖ ≤ 1 / 2) (hY : ‖Y‖ ≤ 1 / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    ‖operatorMoebius ((t : ℂ) • B) Y - (Y + (t : ℂ) • (B - Y ∘L B† ∘L Y))‖ ≤ 16 * t ^ 2 := by
  set b : L[K, H] := (t : ℂ) • B
  have hb_norm : ‖b‖ ≤ t := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
    nlinarith [norm_nonneg B]
  have hbadj_norm : ‖b†‖ ≤ t := by rwa [LinearIsometryEquiv.norm_map]
  have hb_le_one : ‖b‖ ≤ 1 := by linarith
  set SH : L[H, H] := ((1 : L[H, H]) - b ∘L b†).posSqrt
  set SK : L[K, K] := ((1 : L[K, K]) - b† ∘L b).posSqrt
  set IH : L[H, H] := Ring.inverse SH
  set W : L[K, K] := b† ∘L Y
  set IM : L[K, K] := Ring.inverse ((1 : L[K, K]) + W)
  have hMH_norm : ‖b ∘L b†‖ ≤ t ^ 2 :=
    (opNorm_comp_le b (b†)).trans (by nlinarith [norm_nonneg b, norm_nonneg (b†)])
  have hMK_norm : ‖b† ∘L b‖ ≤ t ^ 2 :=
    (opNorm_comp_le (b†) b).trans (by nlinarith [norm_nonneg b, norm_nonneg (b†)])
  have hSH_diff : ‖(1 : L[H, H]) - SH‖ ≤ t ^ 2 :=
    (norm_one_sub_posSqrt_one_sub_le (nonneg_one_sub_comp_adjoint hb_le_one)).trans hMH_norm
  have hSK_diff : ‖(1 : L[K, K]) - SK‖ ≤ t ^ 2 :=
    (norm_one_sub_posSqrt_one_sub_le (nonneg_one_sub_adjoint_comp hb_le_one)).trans hMK_norm
  have hSH_half : ‖(1 : L[H, H]) - SH‖ ≤ 1 / 2 := by nlinarith
  have hIH_norm : ‖IH‖ ≤ 2 := by
    have h := norm_ringInverse_one_sub_le_two hSH_half
    simpa [IH, sub_sub_cancel] using h
  have hIH_diff : ‖IH - 1‖ ≤ 2 * t ^ 2 := by
    have h := norm_ringInverse_one_sub_sub_one_le hSH_half
    have h' : ‖IH - 1‖ ≤ 2 * ‖(1 : L[H, H]) - SH‖ := by simpa [IH, sub_sub_cancel] using h
    linarith
  have hSK_norm : ‖SK‖ ≤ 2 := by
    have h := norm_sub_le (1 : L[K, K]) ((1 : L[K, K]) - SK)
    rw [sub_sub_cancel] at h
    have h1 : ‖(1 : L[K, K])‖ ≤ 1 := norm_id_le
    nlinarith
  have hW_norm : ‖W‖ ≤ t :=
    (opNorm_comp_le (b†) Y).trans (by nlinarith [norm_nonneg (b†), norm_nonneg Y])
  have hW_half : ‖W‖ ≤ 1 / 2 := by linarith
  have hIM_norm : ‖IM‖ ≤ 2 := norm_ringInverse_one_add_le_two hW_half
  have hIM_quad : ‖IM - ((1 : L[K, K]) - W)‖ ≤ 2 * t ^ 2 := by
    have h := norm_ringInverse_one_add_sub_one_sub_le hW_half
    nlinarith [norm_nonneg W]
  have hYb_norm : ‖Y + b‖ ≤ 1 := (norm_add_le Y b).trans (by linarith)
  have h1W_norm : ‖(1 : L[K, K]) - W‖ ≤ 2 := by
    have h1 : ‖(1 : L[K, K])‖ ≤ 1 := norm_id_le
    linarith [norm_sub_le (1 : L[K, K]) W]
  have hlin : Y + (t : ℂ) • (B - Y ∘L B† ∘L Y) = Y + b - Y ∘L W := by
    have hbadj_eq : b† = (t : ℂ) • B† := by
      dsimp only [b]; rw [map_smulₛₗ, Complex.conj_ofReal]
    have hYW : Y ∘L W = (t : ℂ) • (Y ∘L B† ∘L Y) := by
      dsimp only [W]; rw [hbadj_eq]
      change Y ∘L ((t : ℂ) • (B† ∘L Y)) = _
      rw [comp_smul]
    rw [hYW, smul_sub, ← add_sub_assoc]
  have hdecomp : operatorMoebius b Y - (Y + (t : ℂ) • (B - Y ∘L B† ∘L Y)) =
      (IH - 1) ∘L ((Y + b) ∘L IM ∘L SK) +
      (Y + b) ∘L ((IM - ((1 : L[K, K]) - W)) ∘L SK) +
      (Y + b) ∘L (((1 : L[K, K]) - W) ∘L (SK - 1)) -
      b ∘L W := by
    rw [hlin, operatorMoebius_def]
    change IH ∘L (Y + b) ∘L IM ∘L SK - (Y + b - Y ∘L W) = _
    ext x
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
      map_add, map_sub]
    abel
  have h1 : ‖(IH - 1) ∘L ((Y + b) ∘L IM ∘L SK)‖ ≤ 8 * t ^ 2 := by
    calc ‖(IH - 1) ∘L ((Y + b) ∘L IM ∘L SK)‖
      _ ≤ ‖IH - 1‖ * ‖(Y + b) ∘L IM ∘L SK‖ := opNorm_comp_le _ _
      _ ≤ ‖IH - 1‖ * (‖Y + b‖ * ‖IM ∘L SK‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖IH - 1‖ * (‖Y + b‖ * (‖IM‖ * ‖SK‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (2 * t ^ 2) * (1 * (2 * 2)) := by gcongr
      _ = 8 * t ^ 2 := by ring
  have h2 : ‖(Y + b) ∘L ((IM - ((1 : L[K, K]) - W)) ∘L SK)‖ ≤ 4 * t ^ 2 := by
    calc ‖(Y + b) ∘L ((IM - ((1 : L[K, K]) - W)) ∘L SK)‖
      _ ≤ ‖Y + b‖ * ‖(IM - ((1 : L[K, K]) - W)) ∘L SK‖ := opNorm_comp_le _ _
      _ ≤ ‖Y + b‖ * (‖IM - ((1 : L[K, K]) - W)‖ * ‖SK‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * ((2 * t ^ 2) * 2) := by gcongr
      _ = 4 * t ^ 2 := by ring
  have h3 : ‖(Y + b) ∘L (((1 : L[K, K]) - W) ∘L (SK - 1))‖ ≤ 2 * t ^ 2 := by
    have hSK_diff' : ‖SK - 1‖ ≤ t ^ 2 := by rwa [norm_sub_rev]
    calc ‖(Y + b) ∘L (((1 : L[K, K]) - W) ∘L (SK - 1))‖
      _ ≤ ‖Y + b‖ * ‖((1 : L[K, K]) - W) ∘L (SK - 1)‖ := opNorm_comp_le _ _
      _ ≤ ‖Y + b‖ * (‖(1 : L[K, K]) - W‖ * ‖SK - 1‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * (2 * t ^ 2) := by gcongr
      _ = 2 * t ^ 2 := by ring
  have h4 : ‖b ∘L W‖ ≤ t ^ 2 :=
    (opNorm_comp_le b W).trans (by nlinarith [norm_nonneg b, norm_nonneg W])
  rw [hdecomp]
  have htri1 := norm_sub_le
    ((IH - 1) ∘L ((Y + b) ∘L IM ∘L SK) +
      (Y + b) ∘L ((IM - ((1 : L[K, K]) - W)) ∘L SK) +
      (Y + b) ∘L (((1 : L[K, K]) - W) ∘L (SK - 1))) (b ∘L W)
  have htri2 := norm_add_le
    ((IH - 1) ∘L ((Y + b) ∘L IM ∘L SK) +
      (Y + b) ∘L ((IM - ((1 : L[K, K]) - W)) ∘L SK))
    ((Y + b) ∘L (((1 : L[K, K]) - W) ∘L (SK - 1)))
  have htri3 := norm_add_le
    ((IH - 1) ∘L ((Y + b) ∘L IM ∘L SK))
    ((Y + b) ∘L ((IM - ((1 : L[K, K]) - W)) ∘L SK))
  linarith [sq_nonneg t]

private lemma preserves_triple_of_norm_le_half
    (L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H))
    {X B : L[K, H]} (hX : ‖X‖ ≤ 1 / 2) (hB : ‖B‖ ≤ 1 / 2) :
    L (X ∘L B† ∘L X) = L X ∘L (L B)† ∘L L X := by
  let A : L[K, H] := L X
  let B' : L[K, H] := L B
  have hA : ‖A‖ ≤ 1 / 2 := by simpa [A, L.norm_map] using hX
  have hB' : ‖B'‖ ≤ 1 / 2 := by simpa [B', L.norm_map] using hB
  let Φ : L[K, H] → L[K, H] → L[K, H] := fun Y C ↦ C - Y ∘L C† ∘L Y
  have hstep : ∀ {t : ℝ}, 0 < t → t ≤ 1 / 4 → ‖L (Φ X B) - Φ A B'‖ ≤ 48 * t := by
    intro t ht_pos ht4
    let b : L[K, H] := (t : ℂ) • B
    let b' : L[K, H] := (t : ℂ) • B'
    have hLb : L b = b' := map_smul L (t : ℂ) B
    have hb_mem : b ∈ operatorUnitBall H K := by
      rw [mem_operatorUnitBall_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      nlinarith [norm_nonneg B]
    have hb'_mem : b' ∈ operatorUnitBall H K := by
      rw [mem_operatorUnitBall_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      nlinarith [norm_nonneg B']
    let g : L[K, H] → L[K, H] :=
      operatorMoebius (-b') ∘ L ∘ operatorMoebius b ∘ L.symm
    have hL_symm_img : L.symm '' operatorUnitBall H K = operatorUnitBall H K := by
      ext Y; simp only [mem_image, mem_operatorUnitBall_iff]
      refine ⟨?_, fun hY ↦ ⟨L Y, by simpa [L.norm_map] using hY, L.symm_apply_apply Y⟩⟩
      rintro ⟨Z, hZ, rfl⟩; simpa [L.symm.norm_map] using hZ
    have hL_img : L '' operatorUnitBall H K = operatorUnitBall H K := by
      ext Y; simp only [mem_image, mem_operatorUnitBall_iff]
      refine ⟨?_, fun hY ↦ ⟨L.symm Y, by simpa [L.symm.norm_map] using hY, L.apply_symm_apply Y⟩⟩
      rintro ⟨Z, hZ, rfl⟩; simpa [L.norm_map] using hZ
    have hg_bihol :
        Complex.IsBiholomorphicOn g (operatorUnitBall H K) (operatorUnitBall H K) := by
      have h1 : Complex.IsBiholomorphicOn L.symm (operatorUnitBall H K)
          (L.symm '' operatorUnitBall H K) :=
        L.symm.toContinuousLinearEquiv.isBiholomorphicOn (operatorUnitBall H K)
      rw [hL_symm_img] at h1
      have h2 := (isBiholomorphicOn_operatorMoebius hb_mem).comp h1
      have h3 : Complex.IsBiholomorphicOn L (operatorUnitBall H K)
          (L '' operatorUnitBall H K) :=
        L.toContinuousLinearEquiv.isBiholomorphicOn (operatorUnitBall H K)
      rw [hL_img] at h3
      exact (isBiholomorphicOn_operatorMoebius (neg_mem_operatorUnitBall_iff.mpr hb'_mem)).comp
        (h3.comp h2)
    have hg0 : g 0 = 0 := by
      simp [g, operatorMoebius_zero hb_mem, hLb]
    have hg_ball : Complex.IsBiholomorphicOn g (Metric.ball 0 1) (Metric.ball 0 1) := by
      simpa only [operatorUnitBall_def] using hg_bihol
    obtain ⟨Lt, hLt⟩ := exists_linearIsometryEquiv_of_isBiholomorphicOn_unitBall_zero hg_ball hg0
    have hA_mem : A ∈ operatorUnitBall H K :=
      mem_operatorUnitBall_iff.mpr (by linarith)
    have hnA_mem : -A ∈ operatorUnitBall H K :=
      neg_mem_operatorUnitBall_iff.mpr hA_mem
    have hX_mem : X ∈ operatorUnitBall H K :=
      mem_operatorUnitBall_iff.mpr (by linarith)
    have hnX_mem : -X ∈ operatorUnitBall H K :=
      neg_mem_operatorUnitBall_iff.mpr hX_mem
    have hcomm_pos : L (operatorMoebius b X) = operatorMoebius b' (Lt A) := by
      have hgA : operatorMoebius (-b') (L (operatorMoebius b X)) = Lt A := by
        simpa [g, A] using hLt A (by simpa only [operatorUnitBall_def] using hA_mem)
      have hmem : L (operatorMoebius b X) ∈ operatorClosedUnitBall H K := by
        rw [mem_operatorClosedUnitBall_iff, L.norm_map, ← mem_operatorClosedUnitBall_iff,
          ← moebiusAction_moebiusDilation hb_mem X]
        exact (isPseudoUnitary_moebiusDilation hb_mem).mapsTo_moebiusAction_closedBall
          (operatorUnitBall_subset_operatorClosedUnitBall hX_mem)
      have hinv := operatorMoebius_neg_comp (neg_mem_operatorUnitBall_iff.mpr hb'_mem) hmem
      rw [neg_neg, hgA] at hinv; exact hinv.symm
    have hcomm_neg : L (operatorMoebius b (-X)) = operatorMoebius b' (-Lt A) := by
      have hgnA : operatorMoebius (-b') (L (operatorMoebius b (-X))) = -Lt A := by
        have h1 := hLt (-A) (by simpa only [operatorUnitBall_def] using hnA_mem)
        simpa [g, A, map_neg] using h1
      have hmem : L (operatorMoebius b (-X)) ∈ operatorClosedUnitBall H K := by
        rw [mem_operatorClosedUnitBall_iff, L.norm_map, ← mem_operatorClosedUnitBall_iff,
          ← moebiusAction_moebiusDilation hb_mem (-X)]
        exact (isPseudoUnitary_moebiusDilation hb_mem).mapsTo_moebiusAction_closedBall
          (operatorUnitBall_subset_operatorClosedUnitBall hnX_mem)
      have hinv := operatorMoebius_neg_comp (neg_mem_operatorUnitBall_iff.mpr hb'_mem) hmem
      rw [neg_neg, hgnA] at hinv; exact hinv.symm
    have hLtA : ‖Lt A‖ ≤ 1 / 2 := by simpa [Lt.norm_map] using hA
    have hnX : ‖-X‖ ≤ 1 / 2 := by simpa using hX
    have hnLtA : ‖-Lt A‖ ≤ 1 / 2 := by simpa using hLtA
    have h1_pos := operatorMoebius_first_order_bound hB hX ht_pos.le ht4
    have h1_neg := operatorMoebius_first_order_bound hB hnX ht_pos.le ht4
    have h1_pos' := operatorMoebius_first_order_bound hB' hLtA ht_pos.le ht4
    have h1_neg' := operatorMoebius_first_order_bound hB' hnLtA ht_pos.le ht4
    have hLtA_sub_A : ‖Lt A - A‖ ≤ 32 * t := by
      have hL_diff :
          ‖(L (operatorMoebius b X) - L (operatorMoebius b (-X))) - (2 : ℂ) • A‖ ≤ 32 * t := by
        have heq : (L (operatorMoebius b X) - L (operatorMoebius b (-X))) - (2 : ℂ) • A =
            L ((operatorMoebius b X - X) - (operatorMoebius b (-X) - (-X))) := by
          simp only [map_sub, map_neg, A, two_smul]; abel
        rw [heq, L.norm_map]
        exact (norm_sub_le _ _).trans (by linarith)
      have hR_diff :
          ‖(operatorMoebius b' (Lt A) - operatorMoebius b' (-Lt A)) - (2 : ℂ) • Lt A‖ ≤
            32 * t := by
        have heq : (operatorMoebius b' (Lt A) - operatorMoebius b' (-Lt A)) - (2 : ℂ) • Lt A =
            (operatorMoebius b' (Lt A) - Lt A) - (operatorMoebius b' (-Lt A) - (-Lt A)) := by
          simp only [two_smul]; abel
        rw [heq]
        exact (norm_sub_le _ _).trans (by linarith)
      have h2diff : (2 : ℂ) • (Lt A - A) =
          ((L (operatorMoebius b X) - L (operatorMoebius b (-X))) - (2 : ℂ) • A) -
            ((operatorMoebius b' (Lt A) - operatorMoebius b' (-Lt A)) - (2 : ℂ) • Lt A) := by
        rw [hcomm_pos, hcomm_neg, smul_sub]; abel
      have h2norm : 2 * ‖Lt A - A‖ ≤ 64 * t := by
        have h := congrArg norm h2diff
        rw [norm_smul, Complex.norm_ofNat] at h
        linarith [norm_sub_le
          ((L (operatorMoebius b X) - L (operatorMoebius b (-X))) - (2 : ℂ) • A)
          ((operatorMoebius b' (Lt A) - operatorMoebius b' (-Lt A)) - (2 : ℂ) • Lt A)]
      linarith
    have h2_pos := operatorMoebius_second_order_bound hB hX ht_pos.le ht4
    have h2_neg : ‖operatorMoebius b (-X) - (-X + (t : ℂ) • Φ (-X) B)‖ ≤ 16 * t ^ 2 :=
      operatorMoebius_second_order_bound hB hnX ht_pos.le ht4
    have h2_pos' := operatorMoebius_second_order_bound hB' hLtA ht_pos.le ht4
    have h2_neg' : ‖operatorMoebius b' (-Lt A) - (-Lt A + (t : ℂ) • Φ (-Lt A) B')‖ ≤ 16 * t ^ 2 :=
      operatorMoebius_second_order_bound hB' hnLtA ht_pos.le ht4
    have hΦ_negX : Φ (-X) B = Φ X B := by simp [Φ]
    have hΦ_negLt : Φ (-Lt A) B' = Φ (Lt A) B' := by simp [Φ]
    rw [hΦ_negX] at h2_neg
    rw [hΦ_negLt] at h2_neg'
    have hL_sum :
        ‖(L (operatorMoebius b X) + L (operatorMoebius b (-X))) - (2 * t : ℂ) • L (Φ X B)‖ ≤
          32 * t ^ 2 := by
      have heq : (L (operatorMoebius b X) + L (operatorMoebius b (-X))) -
          (2 * t : ℂ) • L (Φ X B) =
          L ((operatorMoebius b X - (X + (t : ℂ) • Φ X B)) +
            (operatorMoebius b (-X) - (-X + (t : ℂ) • Φ X B))) := by
        simp only [map_add, map_sub, map_neg, map_smul, two_mul, add_smul]; abel
      rw [heq, L.norm_map]
      exact (norm_add_le _ _).trans (by linarith)
    have hR_sum :
        ‖(operatorMoebius b' (Lt A) + operatorMoebius b' (-Lt A)) -
          (2 * t : ℂ) • Φ (Lt A) B'‖ ≤ 32 * t ^ 2 := by
      have heq : (operatorMoebius b' (Lt A) + operatorMoebius b' (-Lt A)) -
          (2 * t : ℂ) • Φ (Lt A) B' =
          (operatorMoebius b' (Lt A) - (Lt A + (t : ℂ) • Φ (Lt A) B')) +
            (operatorMoebius b' (-Lt A) - (-Lt A + (t : ℂ) • Φ (Lt A) B')) := by
        rw [two_mul, add_smul]; abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith)
    have h2t_diff : (2 * t : ℂ) • (L (Φ X B) - Φ (Lt A) B') =
        ((operatorMoebius b' (Lt A) + operatorMoebius b' (-Lt A)) -
          (2 * t : ℂ) • Φ (Lt A) B') -
        ((L (operatorMoebius b X) + L (operatorMoebius b (-X))) - (2 * t : ℂ) • L (Φ X B)) := by
      rw [hcomm_pos, hcomm_neg, smul_sub]; abel
    have h2t_norm : (2 * t) * ‖L (Φ X B) - Φ (Lt A) B'‖ ≤ (2 * t) * (32 * t) := by
      have h := congrArg norm h2t_diff
      rw [norm_smul, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le] at h
      have htri := norm_sub_le
        ((operatorMoebius b' (Lt A) + operatorMoebius b' (-Lt A)) - (2 * t : ℂ) • Φ (Lt A) B')
        ((L (operatorMoebius b X) + L (operatorMoebius b (-X))) - (2 * t : ℂ) • L (Φ X B))
      linarith [show (2 * t) * (32 * t) = 64 * t ^ 2 by ring]
    have hΦ_close : ‖L (Φ X B) - Φ (Lt A) B'‖ ≤ 32 * t :=
      le_of_mul_le_mul_left h2t_norm (by positivity)
    have hΦ_pert : ‖Φ (Lt A) B' - Φ A B'‖ ≤ 16 * t := by
      have heq : Φ (Lt A) B' - Φ A B' =
          -((Lt A - A) ∘L B'† ∘L Lt A + A ∘L B'† ∘L (Lt A - A)) := by
        dsimp only [Φ]
        simp only [sub_comp, comp_sub]; abel
      have hBadj' : ‖B'†‖ ≤ 1 / 2 := by rwa [LinearIsometryEquiv.norm_map]
      rw [heq, norm_neg]
      have ht1 : ‖(Lt A - A) ∘L (B'† ∘L Lt A)‖ ≤ 8 * t := by
        calc ‖(Lt A - A) ∘L (B'† ∘L Lt A)‖
          _ ≤ ‖Lt A - A‖ * ‖B'† ∘L Lt A‖ := opNorm_comp_le _ _
          _ ≤ ‖Lt A - A‖ * (‖B'†‖ * ‖Lt A‖) :=
              mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ (32 * t) * ((1 / 2) * (1 / 2)) := by gcongr
          _ = 8 * t := by ring
      have ht2 : ‖A ∘L (B'† ∘L (Lt A - A))‖ ≤ 8 * t := by
        calc ‖A ∘L (B'† ∘L (Lt A - A))‖
          _ ≤ ‖A‖ * ‖B'† ∘L (Lt A - A)‖ := opNorm_comp_le _ _
          _ ≤ ‖A‖ * (‖B'†‖ * ‖Lt A - A‖) :=
              mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ (1 / 2) * ((1 / 2) * (32 * t)) := by gcongr
          _ = 8 * t := by ring
      exact (norm_add_le _ _).trans (by linarith)
    calc ‖L (Φ X B) - Φ A B'‖
      _ = ‖(L (Φ X B) - Φ (Lt A) B') + (Φ (Lt A) B' - Φ A B')‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖L (Φ X B) - Φ (Lt A) B'‖ + ‖Φ (Lt A) B' - Φ A B'‖ := norm_add_le _ _
      _ ≤ 48 * t := by linarith
  have hΦ_eq : L (Φ X B) = Φ A B' := by
    by_contra hne
    set d : ℝ := ‖L (Φ X B) - Φ A B'‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    set t : ℝ := min (1 / 4) (d / 96)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht4 : t ≤ 1 / 4 := min_le_left _ _
    have htd : 48 * t ≤ d / 2 := by
      have h1 : t ≤ d / 96 := min_le_right _ _
      linarith
    linarith [hstep ht_pos ht4]
  have hsub : L B + (-L (X ∘L B† ∘L X)) = L B + (-(L X ∘L (L B)† ∘L L X)) := by
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    simpa [Φ, A, B', map_sub] using hΦ_eq
  exact neg_injective (add_left_cancel hsub)

/-- Every surjective `ℂ`-linear isometry `L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H)` between complex
Hilbert spaces preserves the Jordan triple product `X ∘L B† ∘L X` (`\label{eq:12}`). -/
theorem preserves_triple_of_linearIsometryEquiv
    (L : (K →L[ℂ] H) ≃ₗᵢ[ℂ] (K →L[ℂ] H)) (X B : L[K, H]) :
    L (X ∘L B† ∘L X) = L X ∘L (L B)† ∘L L X := by
  by_cases hX0 : X = 0
  · subst hX0; simp
  by_cases hB0 : B = 0
  · subst hB0; simp
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
  let cX : ℂ := ((2 * ‖X‖ : ℝ) : ℂ)
  let cB : ℂ := ((2 * ‖B‖ : ℝ) : ℂ)
  have hcX_ne : cX ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hcB_ne : cB ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let X₀ : L[K, H] := cX⁻¹ • X
  let B₀ : L[K, H] := cB⁻¹ • B
  have hX₀_norm : ‖X₀‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h : (2 * ‖X‖)⁻¹ * ‖X‖ = 1 / 2 := by field_simp
    linarith
  have hB₀_norm : ‖B₀‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h : (2 * ‖B‖)⁻¹ * ‖B‖ = 1 / 2 := by field_simp
    linarith
  have hX_eq : X = cX • X₀ := (smul_inv_smul₀ hcX_ne X).symm
  have hB_eq : B = cB • B₀ := (smul_inv_smul₀ hcB_ne B).symm
  have hbase := preserves_triple_of_norm_le_half L hX₀_norm hB₀_norm
  rw [hX_eq, hB_eq]
  simp only [map_smulₛₗ, RingHom.id_apply, smul_comp, comp_smul, hbase, smul_smul]

end MoebiusAsymptotics

end

end Papers.arxiv_2210_16759
