module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v4), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Operator Unit Balls and Defect Square-Root Intertwining

Defines the operator unit balls `operatorUnitBall`, `operatorClosedUnitBall`, and
`operatorUnitSphere`, and establishes the defect square-root intertwining identity (`\label{b}`)
together with defect invertibility on the unit ball using `2 × 2` block operators from
`PaperLib.Analysis.InnerProductSpace.BlockOperator` for `arXiv:2210.16759v4`.

## Main declarations
* `Papers.arxiv_2210_16759.operatorUnitBall`,
  `Papers.arxiv_2210_16759.operatorClosedUnitBall`,
  `Papers.arxiv_2210_16759.operatorUnitSphere`
* `Papers.arxiv_2210_16759.blockOp_diag_nonneg`,
  `Papers.arxiv_2210_16759.posSqrt_blockOp_diag`
* `Papers.arxiv_2210_16759.comp_posSqrt_one_sub_adjoint_comp`,
  `Papers.arxiv_2210_16759.comp_posSqrt_one_sub_star_mul`,
  `Papers.arxiv_2210_16759.isUnit_one_add_adjoint_comp`

## Source correspondence
* Section 2 opening (`main.tex` lines 163–168, `\label{b}`): `operatorUnitBall`,
  `operatorClosedUnitBall`, `operatorUnitSphere`, `comp_posSqrt_one_sub_adjoint_comp`,
  `comp_posSqrt_one_sub_star_mul`.
-/

public section
open ContinuousLinearMap Filter Metric Set
open scoped InnerProductSpace InnerProduct Topology
namespace Papers.arxiv_2210_16759
noncomputable section
local notation "L[" X ", " Y "]" => X →L[ℂ] Y
local notation "Lp₂[" H ", " K "]" => WithLp 2 (H × K)
local notation "End₂[" H ", " K "]" => WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)
/-! ### 1. Operator unit ball, closed unit ball, and unit sphere -/
section OperatorBalls
variable (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
/-- The open unit ball $\mathcal{B} = \{A \in B(K, H) : \|A\| < 1\}$. -/
def operatorUnitBall : Set L[K, H] := Metric.ball 0 1
lemma operatorUnitBall_def : operatorUnitBall H K = Metric.ball 0 1 := by rfl
/-- The closed unit ball $\overline{\mathcal{B}} = \{A \in B(K, H) : \|A\| \le 1\}$. -/
def operatorClosedUnitBall : Set L[K, H] := Metric.closedBall 0 1
lemma operatorClosedUnitBall_def : operatorClosedUnitBall H K = Metric.closedBall 0 1 := by rfl
/-- The boundary sphere $\partial\mathcal{B} = \{A \in B(K, H) : \|A\| = 1\}$. -/
def operatorUnitSphere : Set L[K, H] := Metric.sphere 0 1
lemma operatorUnitSphere_def : operatorUnitSphere H K = Metric.sphere 0 1 := by rfl
variable {H K}
@[simp, grind =] lemma mem_operatorUnitBall_iff {A : L[K, H]} :
    A ∈ operatorUnitBall H K ↔ ‖A‖ < 1 := by rw [operatorUnitBall_def, mem_ball_zero_iff]
@[simp, grind =] lemma mem_operatorClosedUnitBall_iff {A : L[K, H]} :
    A ∈ operatorClosedUnitBall H K ↔ ‖A‖ ≤ 1 := by
  rw [operatorClosedUnitBall_def, mem_closedBall_zero_iff]
@[simp, grind =] lemma mem_operatorUnitSphere_iff {A : L[K, H]} :
    A ∈ operatorUnitSphere H K ↔ ‖A‖ = 1 := by rw [operatorUnitSphere_def, mem_sphere_zero_iff_norm]
/-- The closure of `operatorUnitBall H K` is `operatorClosedUnitBall H K`. -/
theorem closure_operatorUnitBall : closure (operatorUnitBall H K) = operatorClosedUnitBall H K :=
  closure_ball (0 : L[K, H]) one_ne_zero
/-- The frontier of `operatorClosedUnitBall H K` is `operatorUnitSphere H K`. -/
theorem frontier_operatorClosedUnitBall :
    frontier (operatorClosedUnitBall H K) = operatorUnitSphere H K :=
  frontier_closedBall (0 : L[K, H]) one_ne_zero
/-- Inclusion `operatorUnitBall H K ⊆ operatorClosedUnitBall H K`. -/
theorem operatorUnitBall_subset_operatorClosedUnitBall :
    operatorUnitBall H K ⊆ operatorClosedUnitBall H K := ball_subset_closedBall
lemma neg_mem_operatorUnitBall_iff {A : L[K, H]} :
    -A ∈ operatorUnitBall H K ↔ A ∈ operatorUnitBall H K := by simp
end OperatorBalls

/-! ### Private operator-algebra helpers -/
section CompleteHelpers
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
private lemma commute_posSqrt {A B : L[E, E]} (hA : 0 ≤ A) (h : Commute A B) :
    Commute A.posSqrt B := by rw [posSqrt_eq_sqrt hA, CFC.sqrt_eq_cfc]; exact h.cfc_nnreal _
private lemma nonneg_one_sub_comp_adjoint {T : L[F, E]} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : L[E, E]) - T ∘L T† :=
  sub_nonneg.mpr (T.self_comp_adjoint_le_one_iff.mpr hT)
private lemma nonneg_one_sub_adjoint_comp {T : L[F, E]} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : L[F, F]) - T† ∘L T := by
  have hTadj : ‖T†‖ ≤ 1 := by simpa only [LinearIsometryEquiv.norm_map] using hT
  simpa only [adjoint_adjoint] using nonneg_one_sub_comp_adjoint hTadj
end CompleteHelpers

/-! ### 2. Defect square root intertwining and invertibility -/
section DefectSqrt
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
/-- A block-diagonal operator with nonnegative diagonal entries is nonnegative. -/
lemma blockOp_diag_nonneg {B : L[H, H]} {E : L[K, K]} (hB : 0 ≤ B) (hE : 0 ≤ E) :
    0 ≤ blockOp B 0 0 E := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hB hE ⊢
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [isSelfAdjoint_blockOp_iff]
    exact ⟨hB.isSelfAdjoint, hE.isSelfAdjoint, (map_zero ContinuousLinearMap.adjoint).symm⟩
  · simp only [reApplyInnerSelf_apply, blockOp_apply, zero_apply, add_zero, zero_add,
      WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, map_add]
    exact add_nonneg (hB.re_inner_nonneg_left x.fst) (hE.re_inner_nonneg_left x.snd)
/-- The positive square root of a nonnegative block-diagonal operator is block-diagonal. -/
lemma posSqrt_blockOp_diag {B : L[H, H]} {E : L[K, K]} (hB : 0 ≤ B) (hE : 0 ≤ E) :
    (blockOp B 0 0 E).posSqrt = blockOp B.posSqrt 0 0 E.posSqrt := by
  refine ((ContinuousLinearMap.eq_posSqrt_iff (blockOp_diag_nonneg hB hE)).mpr
    ⟨blockOp_diag_nonneg (posSqrt_nonneg B) (posSqrt_nonneg E), ?_⟩).symm
  change blockOp B.posSqrt 0 0 E.posSqrt ∘L blockOp B.posSqrt 0 0 E.posSqrt = _
  simp [posSqrt_comp_posSqrt hB, posSqrt_comp_posSqrt hE]
/-- **Defect square-root intertwining** (`\label{b}`) for any contraction `T : K →L[ℂ] H`. -/
theorem comp_posSqrt_one_sub_adjoint_comp {T : L[K, H]} (hT : ‖T‖ ≤ 1) :
    T ∘L ((1 : L[K, K]) - T† ∘L T).posSqrt = ((1 : L[H, H]) - T ∘L T†).posSqrt ∘L T := by
  let X : End₂[H, K] := blockOp 0 T (T†) 0
  let Y : End₂[H, K] := blockOp (1 - T ∘L T†) 0 0 (1 - T† ∘L T)
  have hYX : Y = 1 - X ∘L X := by simp [X, Y, ← blockOp_one, ← blockOp_sub]
  have hcomm : Commute Y X := by
    rw [Commute, SemiconjBy, hYX]
    change (1 - X * X) * X = X * (1 - X * X)
    rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
  have hsc : Y.posSqrt ∘L X = X ∘L Y.posSqrt := commute_posSqrt
    (blockOp_diag_nonneg (nonneg_one_sub_comp_adjoint hT) (nonneg_one_sub_adjoint_comp hT)) hcomm
  rw [posSqrt_blockOp_diag (nonneg_one_sub_comp_adjoint hT) (nonneg_one_sub_adjoint_comp hT)] at hsc
  simpa [X] using (congrArg blockEntry12 hsc).symm
/-- Endomorphism specialization of `comp_posSqrt_one_sub_adjoint_comp` (`\label{b}`). -/
theorem comp_posSqrt_one_sub_star_mul {T : L[H, H]} (hT : ‖T‖ ≤ 1) :
    T ∘L ((1 : L[H, H]) - star T * T).posSqrt = ((1 : L[H, H]) - T * star T).posSqrt ∘L T :=
  comp_posSqrt_one_sub_adjoint_comp hT
/-- For `A ∈ operatorUnitBall H K`, `1 - A ∘L A†` is invertible. -/
theorem isUnit_one_sub_comp_adjoint {A : L[K, H]} (hA : A ∈ operatorUnitBall H K) :
    IsUnit ((1 : L[H, H]) - A ∘L A†) := by
  rw [mem_operatorUnitBall_iff] at hA; refine (Units.oneSub (A ∘L A†) ?_).isUnit
  calc ‖A ∘L A†‖ ≤ ‖A‖ * ‖A†‖ := opNorm_comp_le A (A†)
    _ < 1 := by rw [LinearIsometryEquiv.norm_map]; nlinarith [norm_nonneg A]
/-- For `A ∈ operatorUnitBall H K`, `1 - A† ∘L A` is invertible. -/
theorem isUnit_one_sub_adjoint_comp {A : L[K, H]} (hA : A ∈ operatorUnitBall H K) :
    IsUnit ((1 : L[K, K]) - A† ∘L A) := by
  have hAd : A† ∈ operatorUnitBall K H := by simpa using hA
  simpa only [adjoint_adjoint] using isUnit_one_sub_comp_adjoint hAd
/-- For `A ∈ operatorUnitBall H K`, `(1 - A ∘L A†).posSqrt` is invertible. -/
theorem isUnit_posSqrt_one_sub_comp_adjoint {A : L[K, H]} (hA : A ∈ operatorUnitBall H K) :
    IsUnit ((1 : L[H, H]) - A ∘L A†).posSqrt := by
  rw [← isUnit_mul_self_iff]
  change IsUnit (((1 : L[H, H]) - A ∘L A†).posSqrt ∘L ((1 : L[H, H]) - A ∘L A†).posSqrt)
  rw [posSqrt_comp_posSqrt (nonneg_one_sub_comp_adjoint (mem_operatorUnitBall_iff.mp hA).le)]
  exact isUnit_one_sub_comp_adjoint hA
/-- For `A ∈ operatorUnitBall H K`, `(1 - A† ∘L A).posSqrt` is invertible. -/
theorem isUnit_posSqrt_one_sub_adjoint_comp {A : L[K, H]} (hA : A ∈ operatorUnitBall H K) :
    IsUnit ((1 : L[K, K]) - A† ∘L A).posSqrt := by
  have hAd : A† ∈ operatorUnitBall K H := by simpa using hA
  simpa only [adjoint_adjoint] using isUnit_posSqrt_one_sub_comp_adjoint hAd
/-- Invertibility of `1 + B† ∘L A` on `operatorUnitBall H K × operatorClosedUnitBall H K`. -/
theorem isUnit_one_add_adjoint_comp {B A : L[K, H]} (hB : B ∈ operatorUnitBall H K)
    (hA : A ∈ operatorClosedUnitBall H K) : IsUnit ((1 : L[K, K]) + B† ∘L A) := by
  rw [mem_operatorUnitBall_iff] at hB; rw [mem_operatorClosedUnitBall_iff] at hA
  have hnorm : ‖-(B† ∘L A)‖ < 1 := by
    rw [norm_neg]
    calc ‖B† ∘L A‖ ≤ ‖B†‖ * ‖A‖ := opNorm_comp_le (B†) A
      _ < 1 := by rw [LinearIsometryEquiv.norm_map]; nlinarith [norm_nonneg B, norm_nonneg A]
  have hu : IsUnit ((1 : L[K, K]) - -(B† ∘L A)) := (Units.oneSub (-(B† ∘L A)) hnorm).isUnit
  rwa [sub_neg_eq_add] at hu
end DefectSqrt

end
end Papers.arxiv_2210_16759
