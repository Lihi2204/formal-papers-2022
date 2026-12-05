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

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2210_16759.MoebiusTransforms
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Canonical Polar Decomposition and Normal Pseudo-Unitary Operators

Canonical block polar decomposition, contraction parameterization, normality, self-adjointness,
and unitarity characterizations for pseudo-unitary block operators on `WithLp 2 (H × K)` in
`arXiv:2210.16759v1`.

## Main declarations
* `Papers.arxiv_2210_16759.polarB`, `Papers.arxiv_2210_16759.polarU`,
  `Papers.arxiv_2210_16759.polarE`, `Papers.arxiv_2210_16759.polarV`,
  `Papers.arxiv_2210_16759.polarC`, `Papers.arxiv_2210_16759.polarContraction`
* `IsPseudoUnitary.polar_eq`, `polar_unique`, `isPseudoUnitary_iff_exists_contraction_rep`
* `IsPseudoUnitary.isStarNormal_iff`, `IsPseudoUnitary.isSelfAdjoint_iff_of_isStarNormal`
* `IsPseudoUnitary.mem_unitary_iff_polarC_eq_zero`, `isPseudoUnitary_and_mem_unitary_iff`,
  `isPseudoUnitary_and_mem_unitary_euclidean_iff`
* `IsNonUnitaryNormal`, `IsPseudoUnitary.isNonUnitaryNormal_iff`

## Source correspondence
* `\label{p}`, `\label{eq:19}`: `IsPseudoUnitary.polar_eq`,
  `IsPseudoUnitary.polarB_sq_sub_polarC_adj`, `IsPseudoUnitary.polarE_sq_sub_adj_polarC`,
  `IsPseudoUnitary.polarB_comp_polarC_eq`, `isPseudoUnitary_iff_exists_contraction_rep`.
* `\label{P1}`, `\label{c1}`: `IsPseudoUnitary.isStarNormal_iff`,
  `IsPseudoUnitary.isSelfAdjoint_iff_of_isStarNormal`.
* `\label{P3}`, `\label{z}`: `IsPseudoUnitary.mem_unitary_iff_polarC_eq_zero`,
  `isPseudoUnitary_and_mem_unitary_iff`, `isPseudoUnitary_and_mem_unitary_euclidean_iff`.
-/
public section
open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
namespace Papers.arxiv_2210_16759
noncomputable section
local notation "L[" X ", " Y "]" => X →L[ℂ] Y
local notation "Lp₂[" H ", " K "]" => WithLp 2 (H × K)
local notation "End₂[" H ", " K "]" => WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)

/-! ### Private operator-algebra helpers -/
section PolarHelpers
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
private lemma one_comp_eq (f : L[F, E]) : (1 : L[E, E]) ∘L f = f := id_comp f
private lemma comp_one_eq (f : L[F, E]) : f ∘L (1 : L[F, F]) = f := comp_id f
@[simp] private lemma clm_one_apply (x : E) : (1 : L[E, E]) x = x := rfl
private lemma inv_comp_self_comp {P : L[E, E]} (hP : IsUnit P) (X : L[F, E]) :
    Ring.inverse P ∘L (P ∘L X) = X := by
  have h : Ring.inverse P ∘L P = 1 := Ring.inverse_mul_cancel P hP
  rw [← comp_assoc, h, one_comp_eq]
private lemma self_comp_inv_comp {P : L[E, E]} (hP : IsUnit P) (X : L[F, E]) :
    P ∘L (Ring.inverse P ∘L X) = X := by
  have h : P ∘L Ring.inverse P = 1 := Ring.mul_inverse_cancel P hP
  rw [← comp_assoc, h, one_comp_eq]
private lemma comp_self_comp_inv {P : L[E, E]} (hP : IsUnit P) (X : L[E, F]) :
    (X ∘L P) ∘L Ring.inverse P = X := by
  have h : P ∘L Ring.inverse P = 1 := Ring.mul_inverse_cancel P hP; rw [comp_assoc, h, comp_one_eq]
private lemma eq_of_isUnit_comp_left {P : L[E, E]} (hP : IsUnit P) {X Y : L[F, E]}
    (h : P ∘L X = P ∘L Y) : X = Y := by
  rw [← inv_comp_self_comp hP X, h, inv_comp_self_comp hP Y]
end PolarHelpers

section PolarCompleteHelpers
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
private lemma adjoint_zero_eq : (0 : L[F, E])† = 0 := map_zero _
private lemma self_comp_adjoint_nonneg (X : L[F, E]) : 0 ≤ X ∘L X† := by
  simpa only [adjoint_adjoint] using
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self (X†))
private lemma posSqrt_comp_self {P : L[E, E]} (hP : 0 ≤ P) : (P ∘L P).posSqrt = P := by
  have hPsa : P† = P := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).isSelfAdjoint.adjoint_eq
  exact ((ContinuousLinearMap.eq_posSqrt_iff
    (by simpa only [hPsa] using self_comp_adjoint_nonneg P)).mpr ⟨hP, rfl⟩).symm
private lemma commute_posSqrt {A B : L[E, E]} (hA : 0 ≤ A) (h : Commute A B) :
    Commute A.posSqrt B := by rw [posSqrt_eq_sqrt hA, CFC.sqrt_eq_cfc]; exact h.cfc_nnreal _
private lemma one_sub_inv_sandwich {W : L[E, E]} {Q : L[F, E]} (hW : IsUnit W) :
    (1 : L[E, E]) - (Ring.inverse W ∘L Q) ∘L (Ring.inverse W ∘L Q)† =
      Ring.inverse W ∘L (W ∘L W† - Q ∘L Q†) ∘L (Ring.inverse W)† := by
  have hWR : Ring.inverse W ∘L W = 1 := Ring.inverse_mul_cancel W hW
  have hWR_adj : W† ∘L (Ring.inverse W)† = 1 := by
    simpa only [adjoint_comp, adjoint_one] using congrArg ContinuousLinearMap.adjoint hWR
  rw [adjoint_comp, sub_comp, comp_sub]
  have h1 : Ring.inverse W ∘L (W ∘L W†) ∘L (Ring.inverse W)† = 1 := by
    calc Ring.inverse W ∘L (W ∘L W†) ∘L (Ring.inverse W)†
        = (Ring.inverse W ∘L W) ∘L (W† ∘L (Ring.inverse W)†) := by simp only [comp_assoc]
      _ = 1 := by rw [hWR, hWR_adj, comp_one_eq]
  rw [h1]; simp only [comp_assoc]
end PolarCompleteHelpers

/-! ### 1. Canonical polar factors -/
section PolarLeft
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
/-- Canonical upper-left positive polar factor `B = (T₁₁ T₁₁†)^{1/2}`. -/
def polarB (T : End₂[H, K]) : L[H, H] := (blockEntry11 T ∘L (blockEntry11 T)†).posSqrt
lemma polarB_def (T : End₂[H, K]) :
    polarB T = (blockEntry11 T ∘L (blockEntry11 T)†).posSqrt := by rfl
/-- Canonical upper-left unitary polar factor `U = B⁻¹ T₁₁`. -/
def polarU (T : End₂[H, K]) : L[H, H] := Ring.inverse (polarB T) ∘L blockEntry11 T
lemma polarU_def (T : End₂[H, K]) :
    polarU T = Ring.inverse (polarB T) ∘L blockEntry11 T := by rfl
/-- `polarB T` is self-adjoint. -/
@[simp] lemma adjoint_polarB (T : End₂[H, K]) : (polarB T)† = polarB T := adjoint_posSqrt _
/-- `polarB T` is positive. -/
theorem isPositive_polarB (T : End₂[H, K]) :
    (polarB T).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (posSqrt_nonneg _)
end PolarLeft

section PolarRight
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
/-- Canonical lower-right positive polar factor `E = (T₂₂ T₂₂†)^{1/2}`. -/
def polarE (T : End₂[H, K]) : L[K, K] := (blockEntry22 T ∘L (blockEntry22 T)†).posSqrt
lemma polarE_def (T : End₂[H, K]) :
    polarE T = (blockEntry22 T ∘L (blockEntry22 T)†).posSqrt := by rfl
/-- Canonical lower-right unitary polar factor `V = E⁻¹ T₂₂`. -/
def polarV (T : End₂[H, K]) : L[K, K] := Ring.inverse (polarE T) ∘L blockEntry22 T
lemma polarV_def (T : End₂[H, K]) :
    polarV T = Ring.inverse (polarE T) ∘L blockEntry22 T := by rfl
/-- Canonical off-diagonal polar factor `C = T₁₂ V†`. -/
def polarC (T : End₂[H, K]) : L[K, H] := blockEntry12 T ∘L (polarV T)†
lemma polarC_def (T : End₂[H, K]) : polarC T = blockEntry12 T ∘L (polarV T)† := by rfl
/-- `polarE T` is self-adjoint. -/
@[simp] lemma adjoint_polarE (T : End₂[H, K]) : (polarE T)† = polarE T := adjoint_posSqrt _
/-- `polarE T` is positive. -/
theorem isPositive_polarE (T : End₂[H, K]) :
    (polarE T).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (posSqrt_nonneg _)
end PolarRight

/-! ### 2. Polar decomposition, contraction parameterization, and normal structure -/
section PolarDecomposition
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
/-- Canonical strict contraction `A = B⁻¹ C ∈ operatorUnitBall H K` associated to `T`. -/
def polarContraction (T : End₂[H, K]) : L[K, H] := Ring.inverse (polarB T) ∘L polarC T
lemma polarContraction_def (T : End₂[H, K]) :
    polarContraction T = Ring.inverse (polarB T) ∘L polarC T := by rfl
private lemma isUnit_posSqrt_self_comp_adjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X : L[E, E]} (hX : IsUnit X) : IsUnit (X ∘L X†).posSqrt := by
  rw [← isUnit_mul_self_iff]; change IsUnit ((X ∘L X†).posSqrt ∘L (X ∘L X†).posSqrt)
  rw [posSqrt_comp_posSqrt (self_comp_adjoint_nonneg X)]; exact hX.mul hX.star
/-- `polarB T` is invertible for every pseudo-unitary `T`. -/
theorem IsPseudoUnitary.isUnit_polarB {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    IsUnit (polarB T) := isUnit_posSqrt_self_comp_adjoint hT.isUnit_blockEntry11
/-- `polarE T` is invertible for every pseudo-unitary `T`. -/
theorem IsPseudoUnitary.isUnit_polarE {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    IsUnit (polarE T) := isUnit_posSqrt_self_comp_adjoint hT.isUnit_blockEntry22
private lemma mem_unitary_of_posSqrt_inv_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X : L[E, E]} (hX : IsUnit X) : Ring.inverse (X ∘L X†).posSqrt ∘L X ∈ unitary L[E, E] := by
  set P := (X ∘L X†).posSqrt
  have hP_sq : P ∘L P = X ∘L X† := posSqrt_comp_posSqrt (self_comp_adjoint_nonneg X)
  have hPu : IsUnit P := isUnit_posSqrt_self_comp_adjoint hX
  have hP_adj : (Ring.inverse P)† = Ring.inverse P :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_posSqrt _).ringInverse
  have hPL : Ring.inverse P ∘L P = 1 := Ring.inverse_mul_cancel P hPu
  have hPR : P ∘L Ring.inverse P = 1 := Ring.mul_inverse_cancel P hPu
  have hright : (Ring.inverse P ∘L X) * star (Ring.inverse P ∘L X) = 1 := by
    change (Ring.inverse P ∘L X) ∘L (Ring.inverse P ∘L X)† = 1
    rw [adjoint_comp, hP_adj]
    calc (Ring.inverse P ∘L X) ∘L (X† ∘L Ring.inverse P)
        = Ring.inverse P ∘L ((X ∘L X†) ∘L Ring.inverse P) := by simp only [comp_assoc]
      _ = (Ring.inverse P ∘L P) ∘L (P ∘L Ring.inverse P) := by rw [← hP_sq]; simp only [comp_assoc]
      _ = 1 := by rw [hPL, hPR, comp_one_eq]
  obtain ⟨u, hu⟩ : IsUnit (Ring.inverse P ∘L X) := hPu.ringInverse.mul hX
  have hinv_eq : star (Ring.inverse P ∘L X) = ↑u⁻¹ := by
    calc star (Ring.inverse P ∘L X) = (↑u⁻¹ * u) * star (Ring.inverse P ∘L X) := by simp
      _ = ↑u⁻¹ * ((Ring.inverse P ∘L X) * star (Ring.inverse P ∘L X)) := by rw [hu, mul_assoc]
      _ = ↑u⁻¹ := by rw [hright, mul_one]
  exact Unitary.mem_iff.mpr ⟨by rw [hinv_eq, ← hu, Units.inv_mul], hright⟩
/-- `polarU T` is unitary for every pseudo-unitary `T`. -/
theorem IsPseudoUnitary.polarU_mem_unitary {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    polarU T ∈ unitary L[H, H] := mem_unitary_of_posSqrt_inv_mul hT.isUnit_blockEntry11
/-- `polarV T` is unitary for every pseudo-unitary `T`. -/
theorem IsPseudoUnitary.polarV_mem_unitary {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    polarV T ∈ unitary L[K, K] := mem_unitary_of_posSqrt_inv_mul hT.isUnit_blockEntry22
/-- First polar quadratic identity $B^2 - C C^* = I$ (`\label{eq:19}`, `main.tex` line 285). -/
theorem IsPseudoUnitary.polarB_sq_sub_polarC_adj {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    polarB T ∘L polarB T - polarC T ∘L (polarC T)† = 1 := by
  have hVV : (polarV T)† ∘L polarV T = 1 := (Unitary.mem_iff.mp hT.polarV_mem_unitary).1
  rw [polarB_def, posSqrt_comp_posSqrt (self_comp_adjoint_nonneg _), polarC_def, adjoint_comp,
    adjoint_adjoint]
  calc blockEntry11 T ∘L (blockEntry11 T)† -
        (blockEntry12 T ∘L (polarV T)†) ∘L (polarV T ∘L (blockEntry12 T)†)
      = blockEntry11 T ∘L (blockEntry11 T)† -
          blockEntry12 T ∘L ((polarV T)† ∘L polarV T) ∘L (blockEntry12 T)† := by
          simp only [comp_assoc]
    _ = 1 := by rw [hVV, one_comp_eq, (isPseudoUnitary_iff_block_relations.mp hT).2.2.2.1]
/-- Second polar quadratic identity $E^2 - C^* C = I$ (`\label{eq:19}`, `main.tex` line 286). -/
theorem IsPseudoUnitary.polarE_sq_sub_adj_polarC {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    polarE T ∘L polarE T - (polarC T)† ∘L polarC T = 1 := by
  have h2 := (isPseudoUnitary_iff_block_relations.mp hT).2.1
  obtain ⟨hVV1, hVV2⟩ := Unitary.mem_iff.mp hT.polarV_mem_unitary
  change (polarV T)† ∘L polarV T = 1 at hVV1; change polarV T ∘L (polarV T)† = 1 at hVV2
  have hE22 : polarE T ∘L polarV T = blockEntry22 T := self_comp_inv_comp hT.isUnit_polarE _
  have hC12 : polarC T ∘L polarV T = blockEntry12 T := by
    rw [polarC_def, comp_assoc, hVV1, comp_one_eq]
  rw [← hE22, ← hC12] at h2; have hconj := congrArg (fun X ↦ polarV T ∘L X ∘L (polarV T)†) h2
  simp only [adjoint_comp, adjoint_polarE, sub_comp, comp_sub, one_comp_eq] at hconj
  rw [hVV2] at hconj
  calc polarE T ∘L polarE T - (polarC T)† ∘L polarC T
      = ((polarV T ∘L (polarV T)†) ∘L polarE T ∘L polarE T) ∘L (polarV T ∘L (polarV T)†) -
          ((polarV T ∘L (polarV T)†) ∘L (polarC T)† ∘L polarC T) ∘L
            (polarV T ∘L (polarV T)†) := by rw [hVV2]; simp only [one_comp_eq, comp_one_eq]
    _ = 1 := by simpa only [comp_assoc] using hconj
/-- Third polar intertwining identity $B C = C E$ (`\label{eq:19}`, `main.tex` line 287). -/
theorem IsPseudoUnitary.polarB_comp_polarC_eq {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    polarB T ∘L polarC T = polarC T ∘L polarE T := by
  set B := polarB T; set E := polarE T; set C := polarC T
  let X : End₂[H, K] := blockOp 0 C (C†) 0; let Y : End₂[H, K] := blockOp (B ∘L B) 0 0 (E ∘L E)
  have hB0 : 0 ≤ B := posSqrt_nonneg _; have hE0 : 0 ≤ E := posSqrt_nonneg _
  have hBsa : B† = B := adjoint_polarB T; have hEsa : E† = E := adjoint_polarE T
  have hB2_0 : 0 ≤ B ∘L B := by simpa only [hBsa] using self_comp_adjoint_nonneg B
  have hE2_0 : 0 ≤ E ∘L E := by simpa only [hEsa] using self_comp_adjoint_nonneg E
  have hB2 : B ∘L B = 1 + C ∘L C† := sub_eq_iff_eq_add.mp hT.polarB_sq_sub_polarC_adj
  have hE2 : E ∘L E = 1 + C† ∘L C := sub_eq_iff_eq_add.mp hT.polarE_sq_sub_adj_polarC
  have hYX : Y = 1 + X ∘L X := by simp [X, Y, hB2, hE2, ← blockOp_one, ← blockOp_add]
  have hcomm : Commute Y X := by
    rw [Commute, SemiconjBy, hYX]
    change (1 + X * X) * X = X * (1 + X * X)
    rw [add_mul, mul_add, one_mul, mul_one, mul_assoc]
  have hsc : Y.posSqrt ∘L X = X ∘L Y.posSqrt :=
    commute_posSqrt (blockOp_diag_nonneg hB2_0 hE2_0) hcomm
  rw [posSqrt_blockOp_diag hB2_0 hE2_0, posSqrt_comp_self hB0, posSqrt_comp_self hE0] at hsc
  simpa [X] using congrArg blockEntry12 hsc
/-- Adjoint polar intertwining identity $E C^* = C^* B$. -/
theorem IsPseudoUnitary.polarE_comp_polarC_adj {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    polarE T ∘L (polarC T)† = (polarC T)† ∘L polarB T := by
  simpa only [adjoint_comp, adjoint_polarB, adjoint_polarE] using
    (congrArg ContinuousLinearMap.adjoint hT.polarB_comp_polarC_eq).symm
/-- Factorization $B A = C$ for the canonical polar contraction `A = polarContraction T`. -/
theorem IsPseudoUnitary.polarB_comp_polarContraction {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    polarB T ∘L polarContraction T = polarC T := self_comp_inv_comp hT.isUnit_polarB (polarC T)
/-- Factorization $A E = C$ for the canonical polar contraction `A = polarContraction T`. -/
theorem IsPseudoUnitary.polarContraction_comp_polarE {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    polarContraction T ∘L polarE T = polarC T :=
  eq_of_isUnit_comp_left hT.isUnit_polarB
    (by rw [← comp_assoc, hT.polarB_comp_polarContraction]; exact hT.polarB_comp_polarC_eq.symm)
/-- **Canonical polar block decomposition** (`main.tex` lines 278–282). -/
theorem IsPseudoUnitary.polar_eq {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    T = blockOp (polarB T ∘L polarU T) (polarC T ∘L polarV T)
      ((polarC T)† ∘L polarU T) (polarE T ∘L polarV T) := by
  have h3 := (isPseudoUnitary_iff_block_relations.mp hT).2.2.1
  obtain ⟨hVV1, hVV2⟩ := Unitary.mem_iff.mp hT.polarV_mem_unitary
  change (polarV T)† ∘L polarV T = 1 at hVV1; change polarV T ∘L (polarV T)† = 1 at hVV2
  have h11 : polarB T ∘L polarU T = blockEntry11 T := self_comp_inv_comp hT.isUnit_polarB _
  have h22 : polarE T ∘L polarV T = blockEntry22 T := self_comp_inv_comp hT.isUnit_polarE _
  have h12 : polarC T ∘L polarV T = blockEntry12 T := by
    rw [polarC_def, comp_assoc, hVV1, comp_one_eq]
  have h21 : (polarC T)† ∘L polarU T = blockEntry21 T := by
    rw [← h11, ← h12, ← h22, sub_eq_zero] at h3; simp only [adjoint_comp, adjoint_polarE] at h3
    apply eq_of_isUnit_comp_left hT.isUnit_polarE
    have hVleft := congrArg (fun X ↦ polarV T ∘L X) h3
    calc polarE T ∘L ((polarC T)† ∘L polarU T)
        = (polarE T ∘L (polarC T)†) ∘L polarU T := by rw [comp_assoc]
      _ = (polarV T ∘L (polarV T)†) ∘L (((polarC T)† ∘L polarB T) ∘L polarU T) := by
          rw [hVV2, one_comp_eq, hT.polarE_comp_polarC_adj]
      _ = polarV T ∘L (((polarV T)† ∘L polarE T) ∘L blockEntry21 T) := by
          simpa only [comp_assoc] using hVleft
      _ = (polarV T ∘L (polarV T)†) ∘L (polarE T ∘L blockEntry21 T) := by simp only [comp_assoc]
      _ = polarE T ∘L blockEntry21 T := by rw [hVV2, one_comp_eq]
  conv_lhs => rw [← blockOp_blockEntries T]; rw [← h11, ← h12, ← h21, ← h22]
/-- For every pseudo-unitary `T`, `polarContraction T ∈ operatorUnitBall H K`. -/
theorem IsPseudoUnitary.polarContraction_mem_ball {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    polarContraction T ∈ operatorUnitBall H K := by
  rw [mem_operatorUnitBall_iff]
  set A := polarContraction T; set B := polarB T; set R := (Ring.inverse B)†
  have heq : (1 : L[H, H]) - A ∘L A† = Ring.inverse B ∘L R := by
    simp only [A, B, R, polarContraction_def]
    rw [one_sub_inv_sandwich hT.isUnit_polarB, adjoint_polarB,
      hT.polarB_sq_sub_polarC_adj, one_comp_eq]
  have hBinv : B ∘L R = 1 := by
    have h := congrArg ContinuousLinearMap.adjoint (Ring.inverse_mul_cancel B hT.isUnit_polarB)
    change ((Ring.inverse B ∘L B)†) = (1 : L[H, H])† at h
    rwa [adjoint_comp, adjoint_polarB, adjoint_one] at h
  set M : ℝ := 1 + ‖B‖
  have hM1 : 1 ≤ M := by simp only [M]; linarith [norm_nonneg B]
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hM1)
  have hδ_le : 1 / M ^ 2 ≤ 1 := by rw [div_le_one hM2_pos]; nlinarith
  have hδ_pos : 0 < 1 / M ^ 2 := div_pos zero_lt_one hM2_pos
  set r : ℝ := Real.sqrt (1 - 1 / M ^ 2)
  have hr_lt : r < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (sub_nonneg.mpr hδ_le) (by linarith)
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A]
  refine lt_of_le_of_lt ((A†).opNorm_le_bound (Real.sqrt_nonneg _) fun y ↦ ?_) hr_lt
  have h0 := congr(RCLike.re ⟪$heq y, y⟫_ℂ)
  simp only [sub_apply, clm_one_apply, comp_apply, inner_sub_left, map_sub] at h0
  rw [← adjoint_inner_right A, ← adjoint_inner_right (Ring.inverse B)] at h0
  simp only [R, inner_self_eq_norm_sq] at h0
  have hy_le : ‖y‖ ≤ M * ‖R y‖ := by
    calc ‖y‖ = ‖B (R y)‖ := by rw [← comp_apply, hBinv, clm_one_apply]
      _ ≤ ‖B‖ * ‖R y‖ := B.le_opNorm _
      _ ≤ M * ‖R y‖ := by gcongr; simp [M]
  have hk_lb : ‖y‖ ^ 2 / M ^ 2 ≤ ‖R y‖ ^ 2 := (div_le_iff₀' hM2_pos).mpr
    (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hy_le 2)
  have hA_sq : ‖(A†) y‖ ^ 2 ≤ (r * ‖y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hδ_le)]
    have h2 : (1 - 1 / M ^ 2) * ‖y‖ ^ 2 = ‖y‖ ^ 2 - ‖y‖ ^ 2 / M ^ 2 := by ring
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hA_sq
private lemma posSqrt_mul_unitary_adjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {B U : L[E, E]} (hB : B.IsPositive) (hU : U ∈ unitary L[E, E]) :
    ((B ∘L U) ∘L (B ∘L U)†).posSqrt = B := by
  have hUU : U ∘L U† = 1 := (Unitary.mem_iff.mp hU).2
  have hsq : (B ∘L U) ∘L (B ∘L U)† = B ∘L B := by
    rw [adjoint_comp, hB.isSelfAdjoint.adjoint_eq]
    calc (B ∘L U) ∘L (U† ∘L B) = B ∘L (U ∘L U†) ∘L B := by simp only [comp_assoc]
      _ = B ∘L B := by rw [hUU, one_comp_eq]
  rw [hsq, posSqrt_comp_self (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB)]
/-- **Uniqueness of the block polar form** recovering `(B, E, U, V, C)`. -/
theorem polar_unique {T : End₂[H, K]} {B U : L[H, H]} {E V : L[K, K]} {C : L[K, H]}
    (hB : B.IsPositive) (hBu : IsUnit B) (hE : E.IsPositive) (hEu : IsUnit E)
    (hU : U ∈ unitary L[H, H]) (hV : V ∈ unitary L[K, K])
    (hT : T = blockOp (B ∘L U) (C ∘L V) (C† ∘L U) (E ∘L V)) :
    polarB T = B ∧ polarE T = E ∧ polarU T = U ∧ polarV T = V ∧ polarC T = C := by
  have hVV : V ∘L V† = 1 := (Unitary.mem_iff.mp hV).2
  have hpB : polarB T = B := by simpa [polarB_def, hT] using posSqrt_mul_unitary_adjoint hB hU
  have hpE : polarE T = E := by simpa [polarE_def, hT] using posSqrt_mul_unitary_adjoint hE hV
  have hpU : polarU T = U := by
    rw [polarU_def, hpB, hT, blockEntry11_blockOp]; exact inv_comp_self_comp hBu U
  have hpV : polarV T = V := by
    rw [polarV_def, hpE, hT, blockEntry22_blockOp]; exact inv_comp_self_comp hEu V
  exact ⟨hpB, hpE, hpU, hpV, by
    rw [polarC_def, hpV, hT, blockEntry12_blockOp, comp_assoc, hVV, comp_one_eq]⟩
private lemma posSqrt_one_sub_inv_comp_self {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {B : L[E, E]} {C : L[F, E]} (hB0 : 0 ≤ B) (hBu : IsUnit B) (hsq : B ∘L B - C ∘L C† = 1) :
    ((1 : L[E, E]) - (Ring.inverse B ∘L C) ∘L (Ring.inverse B ∘L C)†).posSqrt = Ring.inverse B := by
  have hBsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB0).isSelfAdjoint
  have hBi_adj : (Ring.inverse B)† = Ring.inverse B :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hBsa.ringInverse
  have heq : (1 : L[E, E]) - (Ring.inverse B ∘L C) ∘L (Ring.inverse B ∘L C)† =
      Ring.inverse B ∘L Ring.inverse B := by
    rw [one_sub_inv_sandwich hBu, hBsa.adjoint_eq, hsq, one_comp_eq, hBi_adj]
  have h0 : 0 ≤ (1 : L[E, E]) - (Ring.inverse B ∘L C) ∘L (Ring.inverse B ∘L C)† := by
    rw [heq]; nth_rw 2 [← hBi_adj]; exact self_comp_adjoint_nonneg _
  have hBi0 : 0 ≤ Ring.inverse B := by
    have hBpos : B.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hB0
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hBsa.ringInverse, fun x ↦ ?_⟩
    have hPR : B ∘L Ring.inverse B = 1 := Ring.mul_inverse_cancel B hBu
    have hx : x = B (Ring.inverse B x) := by
      simpa only [comp_apply, clm_one_apply] using (congr($hPR x)).symm
    have hinner : ⟪Ring.inverse B x, x⟫_ℂ = ⟪B (Ring.inverse B x), Ring.inverse B x⟫_ℂ := by
      calc ⟪Ring.inverse B x, x⟫_ℂ
          = ⟪Ring.inverse B x, B (Ring.inverse B x)⟫_ℂ := by conv_rhs => rw [← hx]
        _ = ⟪B (Ring.inverse B x), Ring.inverse B x⟫_ℂ := (hBpos.inner_left_eq_inner_right _ _).symm
    rw [reApplyInnerSelf_apply, hinner]; exact hBpos.re_inner_nonneg_left (Ring.inverse B x)
  exact ((ContinuousLinearMap.eq_posSqrt_iff h0).mpr ⟨hBi0, heq.symm⟩).symm
/-- **General contraction parameterization of pseudo-unitary operators** (`\label{p}`). -/
theorem isPseudoUnitary_iff_exists_contraction_rep {T : End₂[H, K]} :
    IsPseudoUnitary T ↔ ∃ (θ : ℝ) (A : L[K, H]) (U : L[H, H]) (V : L[K, K]),
      A ∈ operatorUnitBall H K ∧ U ∈ unitary L[H, H] ∧ V ∈ unitary L[K, K] ∧
      T = Complex.exp (θ * Complex.I) • (moebiusDilation A ∘L blockOp U 0 0 V) := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · set B := polarB T; set E := polarE T; set U := polarU T; set V := polarV T
    set C := polarC T; set A := polarContraction T
    have hBu : IsUnit B := hT.isUnit_polarB; have hEu : IsUnit E := hT.isUnit_polarE
    have hE_adj : (Ring.inverse E)† = Ring.inverse E :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_posSqrt _).ringInverse
    have hBA : B ∘L A = C := hT.polarB_comp_polarContraction
    have hAE : A ∘L E = C := hT.polarContraction_comp_polarE
    have hAd : A† = Ring.inverse E ∘L C† := by
      have hA_CE : A = C ∘L Ring.inverse E := by rw [← hAE]; exact (comp_self_comp_inv hEu A).symm
      simpa only [adjoint_comp, hE_adj] using congrArg ContinuousLinearMap.adjoint hA_CE
    have hSH : ((1 : L[H, H]) - A ∘L A†).posSqrt = Ring.inverse B :=
      posSqrt_one_sub_inv_comp_self (posSqrt_nonneg _) hBu hT.polarB_sq_sub_polarC_adj
    have hSK : ((1 : L[K, K]) - A† ∘L A).posSqrt = Ring.inverse E := by
      have hA_eq : A = (Ring.inverse E ∘L C†)† := by rw [← hAd, adjoint_adjoint]
      rw [hAd, hA_eq]
      exact posSqrt_one_sub_inv_comp_self (posSqrt_nonneg _) hEu
        (by simpa only [adjoint_adjoint] using hT.polarE_sq_sub_adj_polarC)
    have hEAadj : E ∘L A† = C† := by
      have hE_sa : E† = E := adjoint_polarE T
      simpa only [adjoint_comp, hE_sa] using congrArg ContinuousLinearMap.adjoint hAE
    have hDilation : moebiusDilation A = blockOp B C (C†) E := by
      rw [moebiusDilation_def, hSH, hSK, Ring.inverse_inverse hBu, Ring.inverse_inverse hEu,
        hBA, hEAadj]
    refine ⟨0, A, U, V, hT.polarContraction_mem_ball,
      hT.polarU_mem_unitary, hT.polarV_mem_unitary, ?_⟩
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, hDilation, blockOp_comp_blockOp]
    simpa [B, E, U, V, C] using hT.polar_eq
  · rintro ⟨θ, A, U, V, hA, hU, hV, rfl⟩
    have hsmul : Complex.exp (θ * Complex.I) • (moebiusDilation A ∘L blockOp U 0 0 V) =
        (Complex.exp (θ * Complex.I) • 1) ∘L (moebiusDilation A ∘L blockOp U 0 0 V) :=
      ContinuousLinearMap.ext fun _ ↦ by simp
    rw [hsmul]; exact (isPseudoUnitary_smul_one (Complex.norm_exp_ofReal_mul_I θ)).comp
      ((isPseudoUnitary_moebiusDilation hA).comp (isPseudoUnitary_blockOp_unitary hU hV))
private lemma unitary_conj_two_sq_sub_one_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U B : L[E, E]}
    (hU : U ∈ unitary L[E, E]) (hB0 : 0 ≤ B) :
    U† ∘L ((2 : ℂ) • (B ∘L B) - 1) ∘L U = (2 : ℂ) • (B ∘L B) - 1 ↔ U ∘L B = B ∘L U := by
  obtain ⟨hU1, hU2⟩ := Unitary.mem_iff.mp hU; change U† ∘L U = 1 at hU1; change U ∘L U† = 1 at hU2
  have hBsa : B† = B := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB0).isSelfAdjoint.adjoint_eq
  have hB2_0 : 0 ≤ B ∘L B := by simpa only [hBsa] using self_comp_adjoint_nonneg B
  refine ⟨fun h ↦ ?_, fun hUB ↦ ?_⟩
  · have hmul := congrArg (fun X ↦ U ∘L X) h
    simp only [sub_comp, comp_sub, one_comp_eq, comp_one_eq, comp_smul, smul_comp] at hmul
    have hmul' : (2 : ℂ) • ((U ∘L U†) ∘L (B ∘L B) ∘L U) - (U ∘L U†) ∘L U =
        (2 : ℂ) • (U ∘L (B ∘L B)) - U := by simpa only [comp_assoc] using hmul
    rw [hU2, one_comp_eq, one_comp_eq] at hmul'; have hUB2 : (B ∘L B) ∘L U = U ∘L (B ∘L B) :=
      (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp (sub_left_inj.mp hmul')
    have hcs : (B ∘L B).posSqrt ∘L U = U ∘L (B ∘L B).posSqrt :=
      commute_posSqrt hB2_0 (by exact hUB2)
    rwa [posSqrt_comp_self hB0, eq_comm] at hcs
  · have hUadj_B : U† ∘L B = B ∘L U† := by
      simpa only [adjoint_comp, hBsa] using (congrArg ContinuousLinearMap.adjoint hUB).symm
    simp only [sub_comp, comp_sub, smul_comp, comp_smul, one_comp_eq]
    have h1 : U† ∘L ((B ∘L B) ∘L U) = B ∘L B := by
      calc U† ∘L ((B ∘L B) ∘L U) = (U† ∘L B) ∘L (B ∘L U) := by simp only [comp_assoc]
        _ = B ∘L (U† ∘L U) ∘L B := by rw [hUadj_B, ← hUB]; simp only [comp_assoc]
        _ = B ∘L B := by rw [hU1, one_comp_eq]
    rw [h1, hU1]
/-- **Normality criterion for pseudo-unitary operators** (`\label{P1}`). -/
theorem IsPseudoUnitary.isStarNormal_iff {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    IsStarNormal T ↔ polarU T ∘L polarB T = polarB T ∘L polarU T ∧
      polarU T ∘L polarC T = polarC T ∘L polarV T ∧
      polarV T ∘L polarE T = polarE T ∘L polarV T := by
  set B := polarB T; set E := polarE T; set U := polarU T; set V := polarV T; set C := polarC T
  obtain ⟨hU1, hU2⟩ := Unitary.mem_iff.mp hT.polarU_mem_unitary
  obtain ⟨hV1, hV2⟩ := Unitary.mem_iff.mp hT.polarV_mem_unitary
  change U† ∘L U = 1 at hU1; change U ∘L U† = 1 at hU2
  change V† ∘L V = 1 at hV1; change V ∘L V† = 1 at hV2
  have hBsa : B† = B := adjoint_polarB T; have hEsa : E† = E := adjoint_polarE T
  have hB2 : C ∘L C† = B ∘L B - 1 := by rw [← hT.polarB_sq_sub_polarC_adj]; abel
  have hE2 : C† ∘L C = E ∘L E - 1 := by rw [← hT.polarE_sq_sub_adj_polarC]; abel
  have hBC : C ∘L E = B ∘L C := hT.polarB_comp_polarC_eq.symm
  have hCB : E ∘L C† = C† ∘L B := hT.polarE_comp_polarC_adj
  set P := blockOp B C (C†) E; set W := blockOp U 0 0 V; have hPW : T = P ∘L W := by
    rw [blockOp_comp_blockOp]; simpa [P, W, B, E, U, V, C] using hT.polar_eq
  have hPs : P† = P := by simp [P, hBsa, hEsa]
  have hWW : W ∘L W† = 1 := by simp [W, hU2, hV2]
  have hP2 : P ∘L P = blockOp ((2 : ℂ) • (B ∘L B) - 1) ((2 : ℂ) • (B ∘L C))
      ((2 : ℂ) • (C† ∘L B)) ((2 : ℂ) • (E ∘L E) - 1) := by
    rw [blockOp_comp_blockOp, blockOp_eq_iff, hB2, hE2, hBC, hCB]
    exact ⟨by rw [two_smul]; abel, by rw [two_smul], by rw [two_smul], by rw [two_smul]; abel⟩
  have hTT_star : T ∘L T† = P ∘L P := by
    rw [hPW, adjoint_comp, hPs]
    calc (P ∘L W) ∘L (W† ∘L P) = P ∘L (W ∘L W†) ∘L P := by simp only [comp_assoc]
      _ = P ∘L P := by rw [hWW, one_comp_eq]
  have hT_starT : T† ∘L T = W† ∘L (P ∘L P) ∘L W := by
    rw [hPW, adjoint_comp, hPs]; simp only [comp_assoc]
  rw [_root_.isStarNormal_iff, commute_iff_eq]; change T† ∘L T = T ∘L T† ↔ _
  rw [hT_starT, hTT_star, hP2]
  simp only [W, adjoint_blockOp, adjoint_zero_eq, blockOp_comp_blockOp, zero_comp, comp_zero,
    add_zero, zero_add, blockOp_eq_iff]
  have h11_iff := unitary_conj_two_sq_sub_one_iff (B := B) hT.polarU_mem_unitary (posSqrt_nonneg _)
  have h22_iff := unitary_conj_two_sq_sub_one_iff (B := E) hT.polarV_mem_unitary (posSqrt_nonneg _)
  refine ⟨fun ⟨h11, h12, _, h22⟩ ↦ ?_, fun ⟨hUB, hUC, hVE⟩ ↦ ?_⟩
  · have hUB : U ∘L B = B ∘L U := h11_iff.mp h11
    refine ⟨hUB, eq_of_isUnit_comp_left hT.isUnit_polarB ?_, h22_iff.mp h22⟩
    have hmul := congrArg (fun X ↦ U ∘L X) h12; simp only [comp_smul, smul_comp] at hmul
    have hmul' : (2 : ℂ) • ((U ∘L U†) ∘L B ∘L (C ∘L V)) = (2 : ℂ) • ((U ∘L B) ∘L C) := by
      simpa only [comp_assoc] using hmul
    rw [hU2, one_comp_eq, hUB, comp_assoc] at hmul'
    exact ((smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp hmul').symm
  · have h12 : (U† ∘L ((2 : ℂ) • (B ∘L C))) ∘L V = (2 : ℂ) • (B ∘L C) := by
      simp only [comp_smul, smul_comp]; congr 1
      calc (U† ∘L (B ∘L C)) ∘L V = U† ∘L B ∘L (C ∘L V) := by simp only [comp_assoc]
        _ = (U† ∘L U) ∘L (B ∘L C) := by rw [← hUC, ← comp_assoc B, ← hUB]; simp only [comp_assoc]
        _ = B ∘L C := by rw [hU1, one_comp_eq]
    refine ⟨h11_iff.mpr hUB, h12, ?_, h22_iff.mpr hVE⟩
    simpa only [adjoint_comp, adjoint_adjoint, hBsa, map_smulₛₗ, starRingEnd_apply, star_ofNat,
      comp_assoc] using congrArg ContinuousLinearMap.adjoint h12
/-- **Self-adjointness of normal pseudo-unitary operators** (`\label{c1}`). -/
theorem IsPseudoUnitary.isSelfAdjoint_iff_of_isStarNormal {T : End₂[H, K]} (hT : IsPseudoUnitary T)
    (hN : IsStarNormal T) :
    IsSelfAdjoint T ↔ IsSelfAdjoint (polarU T) ∧ IsSelfAdjoint (polarV T) := by
  obtain ⟨hUB, hUC, hVE⟩ := hT.isStarNormal_iff.mp hN
  have hUadj_B : (polarU T)† ∘L polarB T = polarB T ∘L (polarU T)† := by
    simpa only [adjoint_comp, adjoint_polarB] using (congrArg ContinuousLinearMap.adjoint hUB).symm
  have hVadj_E : (polarV T)† ∘L polarE T = polarE T ∘L (polarV T)† := by
    simpa only [adjoint_comp, adjoint_polarE] using (congrArg ContinuousLinearMap.adjoint hVE).symm
  simp only [ContinuousLinearMap.isSelfAdjoint_iff']
  conv_lhs => rw [hT.polar_eq]; rw [adjoint_blockOp, blockOp_eq_iff]
  simp only [adjoint_comp, adjoint_adjoint, adjoint_polarB, adjoint_polarE]
  refine ⟨fun ⟨h11, _, _, h22⟩ ↦
    ⟨eq_of_isUnit_comp_left hT.isUnit_polarB (hUadj_B.symm.trans h11),
      eq_of_isUnit_comp_left hT.isUnit_polarE (hVadj_E.symm.trans h22)⟩,
    fun ⟨hU, hV⟩ ↦ ⟨by rw [hU, hUB], by rw [hU, hUC], ?_, by rw [hV, hVE]⟩⟩
  simpa only [adjoint_comp, hU, hV] using (congrArg ContinuousLinearMap.adjoint hUC).symm
private lemma blockOp_mem_unitary {W : L[H, H]} {W' : L[K, K]}
    (hW : W ∈ unitary L[H, H]) (hW' : W' ∈ unitary L[K, K]) :
    blockOp W 0 0 W' ∈ unitary (End₂[H, K]) := by
  obtain ⟨hW1, hW2⟩ := Unitary.mem_iff.mp hW; obtain ⟨hW'1, hW'2⟩ := Unitary.mem_iff.mp hW'
  change W† ∘L W = 1 at hW1; change W ∘L W† = 1 at hW2
  change (W')† ∘L W' = 1 at hW'1; change W' ∘L (W')† = 1 at hW'2
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · change (blockOp W 0 0 W')† ∘L blockOp W 0 0 W' = 1; simp [hW1, hW'1]
  · change blockOp W 0 0 W' ∘L (blockOp W 0 0 W')† = 1; simp [hW2, hW'2]
private lemma eq_blockOp_polarUV_of_polarC_eq_zero {T : End₂[H, K]}
    (hT : IsPseudoUnitary T) (hC0 : polarC T = 0) : T = blockOp (polarU T) 0 0 (polarV T) := by
  have hB_sq : polarB T ∘L polarB T = 1 := by simpa [hC0] using hT.polarB_sq_sub_polarC_adj
  have hE_sq : polarE T ∘L polarE T = 1 := by simpa [hC0] using hT.polarE_sq_sub_adj_polarC
  have hB0 : 0 ≤ polarB T := posSqrt_nonneg _; have hE0 : 0 ≤ polarE T := posSqrt_nonneg _
  have hB1 : polarB T = 1 := by rw [← posSqrt_comp_self hB0, hB_sq, posSqrt_one]
  have hE1 : polarE T = 1 := by rw [← posSqrt_comp_self hE0, hE_sq, posSqrt_one]
  simpa [hB1, hE1, hC0, one_comp_eq] using hT.polar_eq
/-- **Unitarity criterion for pseudo-unitary operators** (`\label{P3}`). -/
theorem IsPseudoUnitary.mem_unitary_iff_polarC_eq_zero {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    T ∈ unitary (End₂[H, K]) ↔ polarC T = 0 := by
  refine ⟨fun hu ↦ ?_, fun hC0 ↦ eq_blockOp_polarUV_of_polarC_eq_zero hT hC0 ▸
    blockOp_mem_unitary hT.polarU_mem_unitary hT.polarV_mem_unitary⟩
  have hTT : T† ∘L T = 1 := (Unitary.mem_iff.mp hu).1
  have hT_inv : T ∘L Ring.inverse T = 1 := Ring.mul_inverse_cancel T hT.isUnit
  have hTR : T† = Ring.inverse T := by
    calc T† = T† ∘L (T ∘L Ring.inverse T) := by rw [hT_inv, comp_one_eq]
      _ = (T† ∘L T) ∘L Ring.inverse T := by rw [comp_assoc]
      _ = Ring.inverse T := by rw [hTT, one_comp_eq]
  rw [hT.inverse_eq] at hTR; have h12 := congrArg blockEntry12 hTR; rw [hT.polar_eq] at h12
  simp only [adjoint_blockOp, blockEntry12_blockOp, blockEntry21_blockOp, adjoint_comp,
    adjoint_adjoint] at h12
  have h2 : (2 : ℂ) • ((polarU T)† ∘L polarC T) = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp h12]
  have hUC0 : (polarU T)† ∘L polarC T = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hUU : polarU T ∘L (polarU T)† = 1 := (Unitary.mem_iff.mp hT.polarU_mem_unitary).2
  calc polarC T = (polarU T ∘L (polarU T)†) ∘L polarC T := by rw [hUU, one_comp_eq]
    _ = 0 := by rw [comp_assoc, hUC0, comp_zero]
/-- **Block-diagonal structure of unitary pseudo-unitary operators** (`main.tex` lines 370–387). -/
theorem isPseudoUnitary_and_mem_unitary_iff {T : End₂[H, K]} :
    IsPseudoUnitary T ∧ T ∈ unitary (End₂[H, K]) ↔
      ∃ W ∈ unitary L[H, H], ∃ W' ∈ unitary L[K, K], T = blockOp W 0 0 W' :=
  ⟨fun ⟨hT, hu⟩ ↦ ⟨polarU T, hT.polarU_mem_unitary, polarV T, hT.polarV_mem_unitary,
    eq_blockOp_polarUV_of_polarC_eq_zero hT (hT.mem_unitary_iff_polarC_eq_zero.mp hu)⟩,
    fun ⟨_W, hW, _W', hW', hT⟩ ↦
      hT ▸ ⟨isPseudoUnitary_blockOp_unitary hW hW', blockOp_mem_unitary hW hW'⟩⟩
/-- Finite-dimensional `K = EuclideanSpace ℂ (Fin n)` specialization (`\label{z}`). -/
theorem isPseudoUnitary_and_mem_unitary_euclidean_iff {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} :
    IsPseudoUnitary T ∧ T ∈ unitary (End₂[H, EuclideanSpace ℂ (Fin n)]) ↔
      ∃ U ∈ unitary L[H, H], ∃ V ∈ unitary L[EuclideanSpace ℂ (Fin n), EuclideanSpace ℂ (Fin n)],
        T = blockOp U 0 0 V := isPseudoUnitary_and_mem_unitary_iff
/-- A bounded operator `T` is **non-unitary normal** if normal and not unitary. -/
def IsNonUnitaryNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : L[E, E]) : Prop := IsStarNormal T ∧ T ∉ unitary L[E, E]
lemma isNonUnitaryNormal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : L[E, E]) :
    IsNonUnitaryNormal T = (IsStarNormal T ∧ T ∉ unitary L[E, E]) := by rfl
@[simp, grind =] lemma isNonUnitaryNormal_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : L[E, E]} :
    IsNonUnitaryNormal T ↔ IsStarNormal T ∧ T ∉ unitary L[E, E] := by rfl
/-- Characterization of non-unitary normal pseudo-unitary operators via `polarC T ≠ 0`. -/
theorem IsPseudoUnitary.isNonUnitaryNormal_iff {T : End₂[H, K]} (hT : IsPseudoUnitary T) :
    IsNonUnitaryNormal T ↔ IsStarNormal T ∧ polarC T ≠ 0 := by
  rw [Papers.arxiv_2210_16759.isNonUnitaryNormal_iff, hT.mem_unitary_iff_polarC_eq_zero]
end PolarDecomposition

end
end Papers.arxiv_2210_16759
