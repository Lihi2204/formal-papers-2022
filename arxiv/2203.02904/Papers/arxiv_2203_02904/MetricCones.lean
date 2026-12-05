module

/- Source paper attribution (adapted work):
Title: Isometric Embeddings of Bounded Metric Spaces into the Gromov-Hausdorff Class
Authors: Alexander O. Ivanov, Alexey A. Tuzhilin
Source: arXiv:2203.02904 (v1), https://arxiv.org/abs/2203.02904
Copyright: Copyright (c) 2022 Alexander O. Ivanov, Alexey A. Tuzhilin
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.LinearAlgebra.AffineSpace.Pointwise
public import Papers.arxiv_2203_02904.Preliminaries
public import Papers.arxiv_2203_02904.ShramovGraph

import Mathlib.Data.PNat.Basic

/-!
# Metric Cones, Pair Spaces, and Clouds

This module formalizes Section 2 (Metric Cones and Clouds) of `arXiv:2203.02904v1`:

1. **The pair space $\mathbb{R}^{\mathcal{N}}$ and generalized half-sup metric**: the real vector
   space `PairSpace I` of functions on $\mathcal{N} = I^{(2)}$ (`OffDiagSym2 I`),
   coordinate access `PairSpace.coord`, finite-dimensional identification with
   $\mathbb{R}^{\binom{n}{2}}$, the generalized half-sup `EMetricSpace` structure, generalized
   supremum norm `PairSpace.esupNorm`, boundedness `PairSpace.IsBoundedVec`, and the
   linear subspace `PairSpace.boundedSubmodule I` ($\mathbb{R}^{\mathcal{N}}_\infty$) with
   finite metric and supremum norm satisfying $\mathrm{dist}(v, 0) = \|v\|_\infty / 2$.
2. **Clouds in $\mathbb{R}^{\mathcal{N}}$**: `PairSpace.cloudSetoid`,
   `PairSpace.cloudOf`, `PairSpace.IsCloud`, identification of the origin cloud with
   $\mathbb{R}^{\mathcal{N}}_\infty$, the affine-coset decomposition $v +
   \mathbb{R}^{\mathcal{N}}_\infty$ of every non-origin cloud for an unbounded $v$, and separation
   of $v$ and $r \cdot v$ into distinct clouds for unbounded $v$ and $r \ne 1$.
3. **The metric cone $C_n$, enumerations, and canonical projection $\pi : C_n \to
   \mathcal{GH}_{[n]}$**: `distanceCone I`, positive scaling invariance, enumeration distance
   vectors `distVec`, induced metric spaces `ConeMetricSpace` and
   `metricSpaceOfCone`, clouds in $\mathcal{GH}_n$ (`ghLeCloudSetoid`,
   `ghLeCloudOf`, `IsGHLeCloud`), the canonical projection
   `coneProj`, fiber characterization, $1$-Lipschitz continuity, and bounded-stratum image
   and disjointness laws relative to $\mathcal{B}_{[n]}$.
4. **Cloud merging under $\pi$ and infinite bijection distortion**: containment of the $\pi$-image
   of every cloud of $\mathbb{R}^{\mathcal{N}}$ in a single cloud of $\mathcal{GH}_n$, the explicit
   re-enumeration of $\mathbb{N}_{> 0}$ (`PosNatSpace`) sending $\{2^{k-1}\}$ to
   $\{2k - 1\}$ at infinite pair-space distance from the identity enumeration with identical
   $\pi$-image, and `PowersOfTwoSpace` versus `PowersOfTwoShiftSpace` at
   Gromov–Hausdorff distance $\le 1 / 2$ with infinite distortion for every bijection.

## Main declarations

- Pair space and bounded subspace: `PairSpace`, `PairSpace.coord`,
  `PairSpace.linearEquivPi`, `PairSpace.linearEquivFinChooseTwo`,
  `PairSpace.esupNorm`, `PairSpace.instEMetricSpace`,
  `PairSpace.two_mul_edist`, `PairSpace.edist_add_left`,
  `PairSpace.edist_smul`, `PairSpace.IsBoundedVec`,
  `PairSpace.boundedSubmodule`,
  `PairSpace.instNormedAddCommGroupBoundedSubmodule`,
  `PairSpace.instNormedSpaceBoundedSubmodule`,
  `PairSpace.norm_boundedSubmodule_eq_esupNorm_div_two`,
  `PairSpace.dist_boundedSubmodule_zero_right_eq_esupNorm_div_two`.
- Clouds in `PairSpace I`: `PairSpace.cloudSetoid`, `PairSpace.cloudOf`,
  `PairSpace.IsCloud`, `PairSpace.cloudOf_zero`,
  `PairSpace.IsCloud.exists_not_isBoundedVec_eq_vadd_boundedSubmodule`,
  `PairSpace.edist_smul_self_eq_top_of_not_isBoundedVec`,
  `PairSpace.cloudOf_ne_cloudOf_smul_of_not_isBoundedVec`.
- Metric cone and canonical projection: `distanceCone`, `smul_mem_distanceCone`,
  `distVec`, `distVec_mem_distanceCone`,
  `two_mul_edist_distVec_eq_mapEDistortion`, `ConeMetricSpace`,
  `metricSpaceOfCone`, `distanceCone_eq_setOf_exists_distVec`,
  `ghLeCloudSetoid`, `ghLeCloudOf`, `IsGHLeCloud`,
  `coneProj`, `coneProj_distVec`, `coneProj_eq_toGHCard_iff`,
  `edist_coneProj_le`, `lipschitzWith_one_coneProj`,
  `image_coneProj_boundedSubmodule`,
  `image_coneProj_cloud_inter_boundedGHCard_eq_empty`.
- Counterexamples: `image_coneProj_cloud_subset_ghLeCloud`, `PosNatSpace`,
  `posNatOddPowEquiv`, `edist_posNatReflVec_posNatOddPowVec_eq_top`,
  `coneProj_posNatReflVec_eq_posNatOddPowVec`, `PowersOfTwoSpace`,
  `PowersOfTwoShiftSpace`, `cardinalMk_powersOfTwoSpace`,
  `cardinalMk_powersOfTwoShiftSpace`, `powersOfTwoCorrespondence`,
  `edistortion_powersOfTwoCorrespondence`,
  `correspondenceEGHDist_powersOfTwo_le_half`,
  `mapEDistortion_equiv_powersOfTwo_eq_top`, `edist_distVec_powersOfTwo_eq_top`.

## Source correspondence

`IsoEmbGHEng.tex` (`arXiv:2203.02904v1`):
- Section 2 pair space, metric cone, enumerations, and finite identification (lines 287–297):
  `PairSpace`, `PairSpace.coord`, `PairSpace.linearEquivFinChooseTwo`,
  `distanceCone`, `smul_mem_distanceCone`, `distVec`,
  `ConeMetricSpace`, `metricSpaceOfCone`,
  `distanceCone_eq_setOf_exists_distVec`.
- Section 2 half-sup metric, supremum norm, and bounded subspace (lines 299–302):
  `PairSpace.instEMetricSpace`, `PairSpace.esupNorm`,
  `PairSpace.two_mul_edist`, `PairSpace.edist_smul`,
  `PairSpace.not_continuousAt_smul_zero_of_esupNorm_eq_top`,
  `PairSpace.IsBoundedVec`, `PairSpace.boundedSubmodule`,
  `PairSpace.instNormedAddCommGroupBoundedSubmodule`,
  `PairSpace.instNormedSpaceBoundedSubmodule`,
  `PairSpace.dist_boundedSubmodule_zero_right_eq_esupNorm_div_two`.
- Section 2 clouds in $\mathbb{R}^{\mathcal{N}}$ and affine coset proposition (lines 301–321):
  `PairSpace.cloudSetoid`, `PairSpace.cloudOf`, `PairSpace.IsCloud`,
  `PairSpace.cloudOf_zero`,
  `PairSpace.IsCloud.exists_not_isBoundedVec_eq_vadd_boundedSubmodule`,
  `PairSpace.edist_smul_self_eq_top_of_not_isBoundedVec`,
  `PairSpace.cloudOf_ne_cloudOf_smul_of_not_isBoundedVec`.
- Section 2 clouds in $\mathcal{GH}$, canonical projection, and
  (lines 323–342): `ghLeCloudSetoid`, `ghLeCloudOf`,
  `IsGHLeCloud`, `ghLeCloudOf_deltaOne`, `coneProj`,
  `coneProj_eq_toGHCard_iff`, `edist_coneProj_le`,
  `lipschitzWith_one_coneProj`.
- Section 2 bounded stratum projection proposition (lines 344–352):
  `image_coneProj_boundedSubmodule`,
  `image_coneProj_cloud_inter_boundedGHCard_eq_empty`.
- Section 2 cloud-merging remark on $\mathbb{N}_{> 0}$ (lines 354–360):
  `image_coneProj_cloud_subset_ghLeCloud`, `PosNatSpace`,
  `posNatOddPowEquiv`, `edist_posNatReflVec_posNatOddPowVec_eq_top`,
  `coneProj_posNatReflVec_eq_posNatOddPowVec`.
- Section 2 infinite bijection-distortion example on powers of two (lines 362–366):
  `PowersOfTwoSpace`, `PowersOfTwoShiftSpace`,
  `cardinalMk_powersOfTwoSpace`, `cardinalMk_powersOfTwoShiftSpace`,
  `powersOfTwoCorrespondence`, `edistortion_powersOfTwoCorrespondence`,
  `correspondenceEGHDist_powersOfTwo_le_half`,
  `mapEDistortion_equiv_powersOfTwo_eq_top`, `edist_distVec_powersOfTwo_eq_top`.

## Formalization Notes

In Section 2 (line 289 of `arXiv:2203.02904v1`), the triangle-inequality display in the definition
of the metric cone $C_n$ contains the typographical misprint $v_{ij} + v_{jk} \ge v_{jk}$ after
quantifying over $ij, jk, ik \in \mathcal{N}$; `distanceCone` formalizes the intended
triangle inequality $v_{ik} \le v_{ij} + v_{jk}$, matching lines 291–293 and Section 3 (line 546).
-/

namespace Papers.arxiv_2203_02904

@[expose] public section

open Metric GromovHausdorff

open scoped ENNReal NNReal Cardinal Topology Pointwise

universe u v

private lemma ennreal_two_mul_le_iff {a b : ℝ≥0∞} : 2 * a ≤ 2 * b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h bot_le⟩
  have hdiv := ENNReal.div_le_div_right h 2
  rwa [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top,
    mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top] at hdiv

private lemma ennreal_two_mul_lt_iff {a b : ℝ≥0∞} : 2 * a < 2 * b ↔ a < b := by
  rw [← not_le, ← not_le, ennreal_two_mul_le_iff]

private lemma nat_add_two_le_two_pow_succ (k : ℕ) : k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ _ _ => rw [pow_succ]; omega


/-! ### 1. The Pair Space $\mathbb{R}^{\mathcal{N}}$, Half-Sup Metric, and Bounded Vectors -/

/-- The real vector space $\mathbb{R}^{\mathcal{N}}$ of functions on the unordered off-diagonal
pair set $\mathcal{N} = I^{(2)}$ (`OffDiagSym2 I`), equipped with the generalized half-sup
extended metric $|v w| = \frac{1}{2} \sup_{p \in \mathcal{N}} |v(p) - w(p)|$. -/
structure PairSpace (I : Type u) : Type u where
  /-- Underlying real-valued function on unordered two-element subsets of `I`. -/
  val : OffDiagSym2 I → ℝ

namespace PairSpace

section LinearStructure

variable {I : Type u}

/-- `FunLike` coercion evaluating an element of `PairSpace I` on `OffDiagSym2 I`. -/
instance instFunLike : FunLike (PairSpace I) (OffDiagSym2 I) ℝ where
  coe := val
  coe_injective := fun v w h ↦ by cases v; cases w; congr

@[simp, grind =] theorem val_eq_coe (v : PairSpace I) : v.val = ⇑v := rfl
@[simp, grind =] theorem mk_apply (f : OffDiagSym2 I → ℝ) (p : OffDiagSym2 I) :
    (⟨f⟩ : PairSpace I) p = f p := rfl

/-- Pointwise extensionality for `PairSpace I`. -/
@[ext] theorem ext {v w : PairSpace I} (h : ∀ p : OffDiagSym2 I, v p = w p) : v = w :=
  DFunLike.ext v w h

/-- Zero vector in `PairSpace I`. -/
instance instZero : Zero (PairSpace I) := ⟨⟨0⟩⟩
/-- Pointwise addition on `PairSpace I`. -/
instance instAdd : Add (PairSpace I) := ⟨fun v w ↦ ⟨v.val + w.val⟩⟩
/-- Pointwise negation on `PairSpace I`. -/
instance instNeg : Neg (PairSpace I) := ⟨fun v ↦ ⟨-v.val⟩⟩
/-- Pointwise subtraction on `PairSpace I`. -/
instance instSub : Sub (PairSpace I) := ⟨fun v w ↦ ⟨v.val - w.val⟩⟩
/-- Pointwise scalar multiplication on `PairSpace I`. -/
instance instSMul {M : Type*} [SMul M ℝ] : SMul M (PairSpace I) := ⟨fun c v ↦ ⟨c • v.val⟩⟩

@[simp, grind =] theorem zero_apply (p : OffDiagSym2 I) : (0 : PairSpace I) p = 0 := rfl
@[simp, grind =] theorem add_apply (v w : PairSpace I) (p : OffDiagSym2 I) :
    (v + w) p = v p + w p := rfl
@[simp, grind =] theorem neg_apply (v : PairSpace I) (p : OffDiagSym2 I) :
    (-v) p = -v p := rfl
@[simp, grind =] theorem sub_apply (v w : PairSpace I) (p : OffDiagSym2 I) :
    (v - w) p = v p - w p := rfl
@[simp, grind =] theorem smul_apply {M : Type*} [SMul M ℝ] (c : M) (v : PairSpace I)
    (p : OffDiagSym2 I) : (c • v) p = c • v p := rfl

/-- Additive commutative group structure on `PairSpace I`. -/
instance instAddCommGroup : AddCommGroup (PairSpace I) where
  add_assoc u v w := ext fun p ↦ add_assoc (u p) (v p) (w p)
  zero_add v := ext fun p ↦ zero_add (v p)
  add_zero v := ext fun p ↦ add_zero (v p)
  nsmul := (· • ·)
  nsmul_zero v := ext fun p ↦ zero_smul ℕ (v p)
  nsmul_succ n v := ext fun p ↦ succ_nsmul (v p) n
  zsmul := (· • ·)
  zsmul_zero' v := ext fun p ↦ zero_smul ℤ (v p)
  zsmul_succ' n v := ext fun p ↦ SubNegMonoid.zsmul_succ' n (v p)
  zsmul_neg' n v := ext fun p ↦ SubNegMonoid.zsmul_neg' n (v p)
  sub_eq_add_neg v w := ext fun p ↦ sub_eq_add_neg (v p) (w p)
  neg_add_cancel v := ext fun p ↦ neg_add_cancel (v p)
  add_comm v w := ext fun p ↦ add_comm (v p) (w p)

/-- Real vector space structure on `PairSpace I`. -/
instance instModule : Module ℝ (PairSpace I) where
  one_smul v := ext fun p ↦ one_smul ℝ (v p)
  mul_smul r s v := ext fun p ↦ mul_smul r s (v p)
  smul_zero r := ext fun _ ↦ smul_zero r
  smul_add r v w := ext fun p ↦ smul_add r (v p) (w p)
  add_smul r s v := ext fun p ↦ add_smul r s (v p)
  zero_smul v := ext fun p ↦ zero_smul ℝ (v p)

/-- Inhabited instance on `PairSpace I` via `0`. -/
instance instInhabited : Inhabited (PairSpace I) := ⟨0⟩
/-- `PairSpace I` is a subsingleton whenever `I` is a subsingleton. -/
instance instSubsingleton [Subsingleton I] : Subsingleton (PairSpace I) :=
  ⟨fun _ _ ↦ ext fun p ↦ IsEmpty.elim inferInstance p⟩

/-- Coordinate $v_{i j} = v(\{i, j\})$ of `v : PairSpace I` at distinct indices `i ≠ j`. -/
def coord (v : PairSpace I) {i j : I} (h : i ≠ j) : ℝ := v (OffDiagSym2.mkOfNe h)
/-- Equational unfolding of `PairSpace.coord`. -/
theorem coord_def (v : PairSpace I) {i j : I} (h : i ≠ j) :
    v.coord h = v (OffDiagSym2.mkOfNe h) := rfl
/-- Symmetry $v_{i j} = v_{j i}$ of `PairSpace.coord`. -/
theorem coord_symm (v : PairSpace I) {i j : I} (h : i ≠ j) : v.coord h = v.coord h.symm :=
  congrArg v (OffDiagSym2.mkOfNe_symm h)

@[simp, grind =] theorem mk_coord (f : OffDiagSym2 I → ℝ) {i j : I} (h : i ≠ j) :
    (⟨f⟩ : PairSpace I).coord h = f (OffDiagSym2.mkOfNe h) := rfl
@[simp, grind =] theorem zero_coord {i j : I} (h : i ≠ j) : (0 : PairSpace I).coord h = 0 := rfl
@[simp, grind =] theorem add_coord (v w : PairSpace I) {i j : I} (h : i ≠ j) :
    (v + w).coord h = v.coord h + w.coord h := rfl
@[simp, grind =] theorem neg_coord (v : PairSpace I) {i j : I} (h : i ≠ j) :
    (-v).coord h = -v.coord h := rfl
@[simp, grind =] theorem sub_coord (v w : PairSpace I) {i j : I} (h : i ≠ j) :
    (v - w).coord h = v.coord h - w.coord h := rfl
@[simp, grind =] theorem smul_coord (c : ℝ) (v : PairSpace I) {i j : I} (h : i ≠ j) :
    (c • v).coord h = c * v.coord h := rfl

/-- Pointwise extensionality for `PairSpace I` on distinct index pairs `i ≠ j`. -/
theorem ext_coord {v w : PairSpace I}
    (h : ∀ {i j : I} (hij : i ≠ j), v.coord hij = w.coord hij) : v = w := by
  ext p; rcases OffDiagSym2.exists_eq_mkOfNe p with ⟨i, j, hij, rfl⟩; exact h hij

variable (I) in
/-- Canonical $\mathbb{R}$-linear equivalence between `PairSpace I` and `OffDiagSym2 I → ℝ`. -/
def linearEquivPi : PairSpace I ≃ₗ[ℝ] (OffDiagSym2 I → ℝ) where
  toLinearMap := ⟨⟨DFunLike.coe, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem linearEquivPi_apply (v : PairSpace I) : linearEquivPi I v = ⇑v := rfl
@[simp, grind =] theorem linearEquivPi_symm_apply (f : OffDiagSym2 I → ℝ) :
    (linearEquivPi I).symm f = ⟨f⟩ := rfl

variable (I) in
/-- Finite-dimensional linear identification between `PairSpace I` and
`Fin ((Fintype.card I).choose 2) → ℝ` ($\mathbb{R}^N$ with $N = \binom{n}{2}$) for finite `I`. -/
noncomputable def linearEquivFinChooseTwo [Fintype I] :
    PairSpace I ≃ₗ[ℝ] (Fin ((Fintype.card I).choose 2) → ℝ) := by
  classical
  let _ : Fintype (OffDiagSym2 I) := Fintype.ofFinite (OffDiagSym2 I)
  exact (linearEquivPi I).trans (LinearEquiv.funCongrLeft ℝ ℝ
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_offDiagSym2])))

end LinearStructure

section EMetricAndSupNorm

variable {I : Type u}

/-- Generalized supremum norm $\|v\|_\infty = \sup_{p \in \mathcal{N}} |v(p)| \in [0, \infty]$ on
`PairSpace I`. -/
noncomputable def esupNorm (v : PairSpace I) : ℝ≥0∞ :=
  ⨆ p : OffDiagSym2 I, ENNReal.ofReal |v p|
/-- Equational unfolding of `PairSpace.esupNorm`. -/
theorem esupNorm_def (v : PairSpace I) :
    v.esupNorm = ⨆ p : OffDiagSym2 I, ENNReal.ofReal |v p| := rfl
@[simp, grind =] theorem esupNorm_zero : (0 : PairSpace I).esupNorm = 0 := by simp [esupNorm_def]
@[simp, grind =] theorem esupNorm_neg (v : PairSpace I) : (-v).esupNorm = v.esupNorm := by
  simp [esupNorm_def]

/-- Pairwise coordinate bound `ENNReal.ofReal |v p| ≤ v.esupNorm`. -/
theorem ofReal_abs_apply_le_esupNorm (v : PairSpace I) (p : OffDiagSym2 I) :
    ENNReal.ofReal |v p| ≤ v.esupNorm := le_iSup (fun q ↦ ENNReal.ofReal |v q|) p

/-- `esupNorm` vanishes if and only if `v = 0`. -/
@[simp, grind =] theorem esupNorm_eq_zero_iff {v : PairSpace I} : v.esupNorm = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ext fun p ↦ ?_, fun h ↦ h ▸ esupNorm_zero⟩
  have hp : ENNReal.ofReal |v p| ≤ 0 := h ▸ ofReal_abs_apply_le_esupNorm v p
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hp))
    (abs_nonneg _))

/-- Triangle inequality for `esupNorm` on `PairSpace I`. -/
theorem esupNorm_add_le (v w : PairSpace I) : (v + w).esupNorm ≤ v.esupNorm + w.esupNorm := by
  rw [esupNorm_def]
  refine iSup_le fun p ↦ (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add (ofReal_abs_apply_le_esupNorm v p) (ofReal_abs_apply_le_esupNorm w p)

/-- Scalar homogeneity of `esupNorm` on `PairSpace I` (with $0 \cdot \infty = 0$ in `ℝ≥0∞`). -/
@[simp, grind =] theorem esupNorm_smul (c : ℝ) (v : PairSpace I) :
    (c • v).esupNorm = ENNReal.ofReal |c| * v.esupNorm := by
  rcases eq_or_ne c 0 with rfl | _
  · simp
  · rw [esupNorm_def, esupNorm_def, ENNReal.mul_iSup]
    exact iSup_congr fun p ↦ by rw [smul_apply, smul_eq_mul, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg c)]

/-- Generalized half-sup extended metric $|v w| = \frac{1}{2} \sup_{p \in \mathcal{N}}
|v(p) - w(p)| \in [0, \infty]$ on `PairSpace I`. -/
noncomputable instance instEMetricSpace : EMetricSpace (PairSpace I) where
  edist v w := (⨆ p : OffDiagSym2 I, edist (v p) (w p)) / 2
  edist_self _ := by simp
  edist_comm _ _ := by simp only [edist_comm]
  edist_triangle u v w := by
    have hsup : (⨆ p : OffDiagSym2 I, edist (u p) (w p)) ≤
        (⨆ p : OffDiagSym2 I, edist (u p) (v p)) +
          (⨆ p : OffDiagSym2 I, edist (v p) (w p)) :=
      iSup_le fun p ↦ (edist_triangle (u p) (v p) (w p)).trans
        (add_le_add (le_iSup (fun q ↦ edist (u q) (v q)) p)
          (le_iSup (fun q ↦ edist (v q) (w q)) p))
    exact (ENNReal.div_le_div_right hsup 2).trans_eq ENNReal.add_div
  eq_of_edist_eq_zero {v w} h := by
    change (⨆ p : OffDiagSym2 I, edist (v p) (w p)) / 2 = 0 at h
    have hsup : (⨆ p : OffDiagSym2 I, edist (v p) (w p)) = 0 :=
      (ENNReal.div_eq_zero_iff.mp h).resolve_right ENNReal.ofNat_ne_top
    exact ext fun p ↦ eq_of_edist_eq_zero <| nonpos_iff_eq_zero.mp <|
      hsup ▸ le_iSup (fun q ↦ edist (v q) (w q)) p

/-- Explicit half-sup formula for `edist` on `PairSpace I`. -/
theorem edist_def (v w : PairSpace I) :
    edist v w = (⨆ p : OffDiagSym2 I, edist (v p) (w p)) / 2 := rfl
/-- Twice the extended distance in `PairSpace I` equals the generalized supremum norm of `v - w`. -/
theorem two_mul_edist (v w : PairSpace I) : 2 * edist v w = (v - w).esupNorm := by
  rw [edist_def, mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, esupNorm_def]
  exact iSup_congr fun p ↦ by rw [edist_dist, Real.dist_eq, sub_apply]
/-- Extended distance in `PairSpace I` equals half the generalized supremum norm of `v - w`. -/
theorem edist_eq_esupNorm_sub_div_two (v w : PairSpace I) : edist v w = (v - w).esupNorm / 2 := by
  rw [← two_mul_edist, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
@[simp, grind =] theorem edist_zero_right (v : PairSpace I) : edist v 0 = v.esupNorm / 2 := by
  rw [edist_eq_esupNorm_sub_div_two, sub_zero]
@[simp, grind =] theorem edist_zero_left (v : PairSpace I) : edist 0 v = v.esupNorm / 2 := by
  rw [edist_comm, edist_zero_right]

/-- Left translation invariance of `edist` on `PairSpace I`. -/
@[simp, grind =] theorem edist_add_left (u v w : PairSpace I) :
    edist (u + v) (u + w) = edist v w := by
  rw [edist_eq_esupNorm_sub_div_two, edist_eq_esupNorm_sub_div_two, add_sub_add_left_eq_sub]
/-- Right translation invariance of `edist` on `PairSpace I`. -/
@[simp, grind =] theorem edist_add_right (v w u : PairSpace I) :
    edist (v + u) (w + u) = edist v w := by
  rw [edist_eq_esupNorm_sub_div_two, edist_eq_esupNorm_sub_div_two, add_sub_add_right_eq_sub]
/-- Left translation by `u : PairSpace I` is an isometry. -/
theorem isometry_add_left (u : PairSpace I) : Isometry (u + ·) := fun v w ↦ edist_add_left u v w
/-- Right translation by `u : PairSpace I` is an isometry. -/
theorem isometry_add_right (u : PairSpace I) : Isometry (· + u) := fun v w ↦ edist_add_right v w u
/-- Negation preserves `edist` on `PairSpace I`. -/
@[simp, grind =] theorem edist_neg (v w : PairSpace I) : edist (-v) (-w) = edist v w := by
  rw [edist_eq_esupNorm_sub_div_two, edist_eq_esupNorm_sub_div_two, neg_sub_neg,
    ← neg_sub, esupNorm_neg]
/-- Scalar homogeneity `edist (c • v) (c • w) = ENNReal.ofReal |c| * edist v w` on `PairSpace I`. -/
@[simp, grind =] theorem edist_smul (c : ℝ) (v w : PairSpace I) :
    edist (c • v) (c • w) = ENNReal.ofReal |c| * edist v w := by
  rw [edist_eq_esupNorm_sub_div_two, edist_eq_esupNorm_sub_div_two, ← smul_sub, esupNorm_smul,
    mul_div_assoc]

/-- Discontinuity at $c = 0$ of scalar multiplication when $\|v\|_\infty = \infty$:
`fun c : ℝ ↦ c • v` is not continuous at `0` in `PairSpace I`. -/
theorem not_continuousAt_smul_zero_of_esupNorm_eq_top {v : PairSpace I} (hv : v.esupNorm = ⊤) :
    ¬ContinuousAt (fun c : ℝ ↦ c • v) 0 := by
  intro hcont
  have hmem : Metric.eball ((0 : ℝ) • v) 1 ∈ 𝓝 ((0 : ℝ) • v) := Metric.eball_mem_nhds _ one_pos
  rcases Metric.mem_nhds_iff.mp (hcont hmem) with ⟨δ, hδ, hsub⟩
  have hlt : edist ((δ / 2) • v) ((0 : ℝ) • v) < 1 :=
    hsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  have hne : ENNReal.ofReal |δ / 2| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (half_pos hδ).ne')).ne'
  rw [zero_smul, edist_zero_right, esupNorm_smul, hv, ENNReal.mul_top hne,
    ENNReal.top_div_of_lt_top ENNReal.ofNat_lt_top] at hlt
  exact not_top_lt hlt

/-- Coordinate difference bound `edist (v p) (w p) ≤ 2 * edist v w`. -/
theorem edist_apply_le_two_mul_edist (v w : PairSpace I) (p : OffDiagSym2 I) :
    edist (v p) (w p) ≤ 2 * edist v w := by
  rw [two_mul_edist, edist_dist, Real.dist_eq, ← sub_apply]
  exact ofReal_abs_apply_le_esupNorm (v - w) p
/-- Coordinate difference bound `edist (v.coord h) (w.coord h) ≤ 2 * edist v w`. -/
theorem edist_coord_le_two_mul_edist (v w : PairSpace I) {i j : I} (h : i ≠ j) :
    edist (v.coord h) (w.coord h) ≤ 2 * edist v w :=
  edist_apply_le_two_mul_edist v w (OffDiagSym2.mkOfNe h)

/-- Strict coordinate bound: if `edist v w < ENNReal.ofReal ε`, then `|v p - w p| < 2 * ε`. -/
theorem abs_sub_lt_two_mul_of_edist_lt_ofReal {v w : PairSpace I} {ε : ℝ}
    (h : edist v w < ENNReal.ofReal ε) (p : OffDiagSym2 I) : |v p - w p| < 2 * ε := by
  have hε : 0 < ε := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  have hlt : ENNReal.ofReal |v p - w p| < ENNReal.ofReal (2 * ε) := calc
    ENNReal.ofReal |v p - w p| = edist (v p) (w p) := by rw [edist_dist, Real.dist_eq]
    _ ≤ 2 * edist v w := edist_apply_le_two_mul_edist v w p
    _ < 2 * ENNReal.ofReal ε := ennreal_two_mul_lt_iff.mpr h
    _ = ENNReal.ofReal (2 * ε) := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
/-- Strict `coord` bound: if `edist v w < ENNReal.ofReal ε`, then
`|v.coord hij - w.coord hij| < 2 * ε` for all `i ≠ j`. -/
theorem abs_coord_sub_lt_two_mul_of_edist_lt_ofReal {v w : PairSpace I} {ε : ℝ}
    (h : edist v w < ENNReal.ofReal ε) {i j : I} (hij : i ≠ j) :
    |v.coord hij - w.coord hij| < 2 * ε :=
  abs_sub_lt_two_mul_of_edist_lt_ofReal h (OffDiagSym2.mkOfNe hij)

/-- Isometric equivalence `PairSpace I ≃ᵢ PairSpace J` induced by `e : I ≃ J`. -/
def isometryEquivCongr {J : Type v} (e : I ≃ J) : PairSpace I ≃ᵢ PairSpace J where
  toFun v := ⟨fun q ↦ v (OffDiagSym2.equivCongr e.symm q)⟩
  invFun w := ⟨fun p ↦ w (OffDiagSym2.equivCongr e p)⟩
  left_inv v := ext fun p ↦ by simp [← OffDiagSym2.equivCongr_symm]
  right_inv w := ext fun q ↦ by simp [← OffDiagSym2.equivCongr_symm]
  isometry_toFun v₁ v₂ := by
    rw [edist_def, edist_def]; congr 1
    exact Equiv.iSup_comp (g := fun p ↦ edist (v₁ p) (v₂ p))
      (OffDiagSym2.equivCongr e.symm)
@[simp, grind =] theorem isometryEquivCongr_coord {J : Type v} (e : I ≃ J) (v : PairSpace I)
    {i j : J} (h : i ≠ j) :
    (isometryEquivCongr e v).coord h = v.coord (e.symm.injective.ne h) := rfl

end EMetricAndSupNorm

section BoundedVectors

variable {I : Type u}

/-- A vector $v \in \mathbb{R}^{\mathcal{N}}$ is bounded if there exists $c > 0$ such that
$|v(p)| < c$ for every two-element subset $p \in \mathcal{N}$. -/
def IsBoundedVec (v : PairSpace I) : Prop := ∃ c > (0 : ℝ), ∀ p : OffDiagSym2 I, |v p| < c
/-- Equational unfolding of `PairSpace.IsBoundedVec`. -/
theorem isBoundedVec_def (v : PairSpace I) :
    v.IsBoundedVec = (∃ c > (0 : ℝ), ∀ p : OffDiagSym2 I, |v p| < c) := rfl

@[simp] theorem isBoundedVec_zero : (0 : PairSpace I).IsBoundedVec :=
  ⟨1, zero_lt_one, fun _ ↦ by simp⟩

/-- `v.IsBoundedVec` holds if and only if `v.esupNorm < ⊤`. -/
theorem isBoundedVec_iff_esupNorm_lt_top {v : PairSpace I} :
    v.IsBoundedVec ↔ v.esupNorm < ⊤ := by
  refine ⟨fun ⟨_, _, hv⟩ ↦ (iSup_le fun p ↦ ENNReal.ofReal_le_ofReal (hv p).le).trans_lt
    ENNReal.ofReal_lt_top, fun htop ↦ ⟨v.esupNorm.toReal + 1, by positivity, fun p ↦ ?_⟩⟩
  linarith [(ENNReal.ofReal_le_iff_le_toReal htop.ne).mp (ofReal_abs_apply_le_esupNorm v p)]

/-- `v.IsBoundedVec` holds if and only if `edist v 0 < ⊤`. -/
theorem isBoundedVec_iff_edist_zero_lt_top {v : PairSpace I} :
    v.IsBoundedVec ↔ edist v 0 < ⊤ := by
  rw [isBoundedVec_iff_esupNorm_lt_top, edist_zero_right, lt_top_iff_ne_top, lt_top_iff_ne_top,
    Ne, Ne, ENNReal.div_eq_top]; simp [ENNReal.ofNat_ne_top]

/-- Two vectors in `PairSpace I` lie at finite extended distance if and only if `v - w` is bounded.
-/
theorem edist_lt_top_iff_sub_isBoundedVec {v w : PairSpace I} :
    edist v w < ⊤ ↔ (v - w).IsBoundedVec := by
  rw [isBoundedVec_iff_esupNorm_lt_top, edist_eq_esupNorm_sub_div_two, lt_top_iff_ne_top,
    lt_top_iff_ne_top, Ne, Ne, ENNReal.div_eq_top]; simp [ENNReal.ofNat_ne_top]

/-- On a finite index type `I`, every vector in `PairSpace I` is bounded. -/
theorem isBoundedVec_of_finite [Finite I] (v : PairSpace I) : v.IsBoundedVec := by
  classical
  let _ : Fintype (OffDiagSym2 I) := Fintype.ofFinite (OffDiagSym2 I)
  let g : OffDiagSym2 I → ℝ≥0 := fun q ↦ ⟨|v q|, abs_nonneg _⟩
  refine ⟨((Finset.univ.sup g : ℝ≥0) : ℝ) + 1, by positivity, fun p ↦ ?_⟩
  exact lt_of_le_of_lt (NNReal.coe_le_coe.mpr (Finset.le_sup (f := g) (Finset.mem_univ p)))
    (lt_add_one _)

/-- On an infinite index type `I`, `PairSpace I` contains unbounded vectors. -/
theorem exists_not_isBoundedVec_of_infinite (I : Type u) [Infinite I] :
    ∃ v : PairSpace I, ¬v.IsBoundedVec := by
  let emb : ℕ ↪ OffDiagSym2 I := Infinite.natEmbedding (OffDiagSym2 I)
  classical
  refine ⟨⟨fun p ↦ if h : ∃ k : ℕ, emb k = p then (h.choose : ℝ) else 0⟩, fun ⟨c, _, hc⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt c
  have hmem : ∃ m : ℕ, emb m = emb k := ⟨k, rfl⟩
  have hk_eq : hmem.choose = k := emb.injective hmem.choose_spec
  have hval : |(if h : ∃ m : ℕ, emb m = emb k then (h.choose : ℝ) else 0)| < c := hc (emb k)
  simp only [hmem, ↓reduceDIte, hk_eq, Nat.abs_cast] at hval; linarith

variable (I) in
/-- The linear subspace $\mathbb{R}^{\mathcal{N}}_\infty \subseteq \mathbb{R}^{\mathcal{N}}$ of all
bounded vectors in `PairSpace I`. -/
def boundedSubmodule : Submodule ℝ (PairSpace I) where
  carrier := {v : PairSpace I | v.IsBoundedVec}
  zero_mem' := isBoundedVec_zero
  add_mem' := @fun v w ⟨c₁, hc₁, hv⟩ ⟨c₂, hc₂, hw⟩ ↦
    ⟨c₁ + c₂, add_pos hc₁ hc₂, fun p ↦ (abs_add_le (v p) (w p)).trans_lt (add_lt_add (hv p) (hw p))⟩
  smul_mem' := @fun r v ⟨c, hc, hv⟩ ↦
    ⟨(|r| + 1) * c, mul_pos (by positivity) hc, fun p ↦ by
      rw [smul_apply, smul_eq_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hv p).le (abs_nonneg r)).trans_lt (by nlinarith)⟩

/-- Equational unfolding of `PairSpace.boundedSubmodule` as a set. -/
theorem coe_boundedSubmodule_def :
    (boundedSubmodule I : Set (PairSpace I)) = {v : PairSpace I | v.IsBoundedVec} := rfl
@[simp, grind =] theorem mem_boundedSubmodule_iff {v : PairSpace I} :
    v ∈ boundedSubmodule I ↔ v.IsBoundedVec := Iff.rfl
/-- Any two elements of `boundedSubmodule I` lie at finite extended distance in `PairSpace I`. -/
theorem edist_lt_top_of_mem_boundedSubmodule {v w : PairSpace I}
    (hv : v ∈ boundedSubmodule I) (hw : w ∈ boundedSubmodule I) : edist v w < ⊤ :=
  edist_lt_top_iff_sub_isBoundedVec.mpr ((boundedSubmodule I).sub_mem hv hw)

/-- Half-supremum norm `‖v‖ = (v.1.esupNorm / 2).toReal = v.1.esupNorm.toReal / 2` on
`↥(boundedSubmodule I)`, making `↥(boundedSubmodule I)` a genuine `NormedAddCommGroup` and
`NormedSpace ℝ` whose metric agrees definitionally with `PairSpace I`. -/
noncomputable instance instNormedAddCommGroupBoundedSubmodule :
    NormedAddCommGroup ↥(boundedSubmodule I) where
  norm v := (v.1.esupNorm / 2).toReal
  toMetricSpace :=
    { toPseudoMetricSpace := PseudoEMetricSpace.toPseudoMetricSpace fun v w ↦
        (edist_lt_top_of_mem_boundedSubmodule v.2 w.2).ne
      eq_of_dist_eq_zero := @fun v w h ↦ by
        change (edist v.1 w.1).toReal = 0 at h
        exact Subtype.ext <| eq_of_edist_eq_zero <|
          ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right
            (edist_lt_top_of_mem_boundedSubmodule v.2 w.2).ne }
  dist_eq v w := by
    change (edist v.1 w.1).toReal = (((-v + w).1).esupNorm / 2).toReal
    rw [edist_eq_esupNorm_sub_div_two, Submodule.coe_add, Submodule.coe_neg,
      show v.1 - w.1 = -(-v.1 + w.1) by abel, esupNorm_neg]

@[simp, grind =] theorem dist_boundedSubmodule_eq (v w : ↥(boundedSubmodule I)) :
    dist v w = (edist v.1 w.1).toReal := rfl

/-- Explicit formula `‖v‖ = v.1.esupNorm.toReal / 2` on `↥(boundedSubmodule I)`. -/
theorem norm_boundedSubmodule_eq_esupNorm_div_two (v : ↥(boundedSubmodule I)) :
    ‖v‖ = v.1.esupNorm.toReal / 2 := by
  change (v.1.esupNorm / 2).toReal = v.1.esupNorm.toReal / 2
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]

/-- Real normed vector space structure on `↥(boundedSubmodule I)`
($\mathbb{R}^{\mathcal{N}}_\infty$). -/
noncomputable instance instNormedSpaceBoundedSubmodule :
    NormedSpace ℝ ↥(boundedSubmodule I) where
  norm_smul_le c v := by
    rw [norm_boundedSubmodule_eq_esupNorm_div_two, norm_boundedSubmodule_eq_esupNorm_div_two,
      Submodule.coe_smul_of_tower, esupNorm_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg c), Real.norm_eq_abs, mul_div_assoc]

/-- Distance from `0` in `↥(boundedSubmodule I)` equals half the coordinate supremum norm
$\|v\|_\infty / 2 = \mathrm{esupNorm}(v).\mathrm{toReal} / 2$. -/
theorem dist_boundedSubmodule_zero_right_eq_esupNorm_div_two
    (v : ↥(boundedSubmodule I)) : dist v 0 = v.1.esupNorm.toReal / 2 := by
  rw [dist_zero_right, norm_boundedSubmodule_eq_esupNorm_div_two]

end BoundedVectors

/-! ### 2. Clouds in $\mathbb{R}^{\mathcal{N}}$ and Affine Coset Decomposition -/

section Clouds

variable {I : Type u}

variable (I) in
/-- Cloud equivalence setoid on `PairSpace I`: two vectors are equivalent iff `edist v w < ⊤`. -/
def cloudSetoid : Setoid (PairSpace I) where
  r v w := edist v w < ⊤
  iseqv := ⟨fun _ ↦ by simp, fun h ↦ by rwa [edist_comm],
    fun h₁ h₂ ↦ (edist_triangle _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)⟩
@[simp, grind =] theorem cloudSetoid_rel_iff {v w : PairSpace I} :
    (cloudSetoid I).r v w ↔ edist v w < ⊤ := Iff.rfl

/-- The cloud $[v] = \{w \in \mathbb{R}^{\mathcal{N}} \mid |v w| < \infty\}$ containing `v`. -/
def cloudOf (v : PairSpace I) : Set (PairSpace I) := {w : PairSpace I | edist v w < ⊤}
/-- Equational unfolding of `PairSpace.cloudOf`. -/
theorem cloudOf_def (v : PairSpace I) : cloudOf v = {w : PairSpace I | edist v w < ⊤} := rfl
@[simp, grind =] theorem mem_cloudOf_iff {v w : PairSpace I} :
    w ∈ cloudOf v ↔ edist v w < ⊤ := Iff.rfl
/-- `cloudOf v` coincides with `boundedComponent v`. -/
theorem cloudOf_eq_boundedComponent (v : PairSpace I) : cloudOf v = boundedComponent v := by
  ext w; simp [boundedComponent, lt_top_iff_ne_top]
/-- Every vector belongs to its own cloud. -/
theorem self_mem_cloudOf (v : PairSpace I) : v ∈ cloudOf v := by simp

/-- Two clouds `cloudOf v` and `cloudOf w` coincide if and only if `edist v w < ⊤`. -/
theorem cloudOf_eq_cloudOf_iff {v w : PairSpace I} :
    cloudOf v = cloudOf w ↔ edist v w < ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Set.ext fun u ↦ ?_⟩
  · have hw := self_mem_cloudOf w; rwa [← h, mem_cloudOf_iff] at hw
  · simp only [mem_cloudOf_iff]
    exact ⟨fun hvu ↦ (edist_triangle w v u).trans_lt
        (ENNReal.add_lt_top.mpr ⟨by rwa [edist_comm], hvu⟩),
      fun hwu ↦ (edist_triangle v w u).trans_lt (ENNReal.add_lt_top.mpr ⟨h, hwu⟩)⟩

/-- Distinct clouds in `PairSpace I` are disjoint. -/
theorem disjoint_cloudOf_of_ne {v w : PairSpace I} (h : cloudOf v ≠ cloudOf w) :
    Disjoint (cloudOf v) (cloudOf w) :=
  Set.disjoint_left.mpr fun u huv huw ↦ h <| cloudOf_eq_cloudOf_iff.mpr <|
    (edist_triangle v u w).trans_lt (ENNReal.add_lt_top.mpr ⟨huv, by rwa [edist_comm]⟩)

/-- Membership in `cloudOf v` is equivalent to `w - v ∈ boundedSubmodule I`. -/
theorem mem_cloudOf_iff_sub_mem_boundedSubmodule {v w : PairSpace I} :
    w ∈ cloudOf v ↔ w - v ∈ boundedSubmodule I := by
  rw [mem_cloudOf_iff, edist_comm, edist_lt_top_iff_sub_isBoundedVec, mem_boundedSubmodule_iff]

/-- Every cloud `cloudOf v` is the affine translate `v +ᵥ boundedSubmodule I`. -/
theorem cloudOf_eq_vadd_boundedSubmodule (v : PairSpace I) :
    cloudOf v = v +ᵥ (boundedSubmodule I : Set (PairSpace I)) := by
  ext w; rw [mem_cloudOf_iff_sub_mem_boundedSubmodule, Set.mem_vadd_set]
  exact ⟨fun h ↦ ⟨w - v, h, by simp only [vadd_eq_add]; abel⟩,
    fun ⟨u, hu, hwu⟩ ↦ by subst hwu; simpa using hu⟩

/-- The cloud containing `0 : PairSpace I` is `boundedSubmodule I`
($\mathbb{R}^{\mathcal{N}}_\infty$). -/
@[simp] theorem cloudOf_zero :
    cloudOf (0 : PairSpace I) = (boundedSubmodule I : Set (PairSpace I)) := by
  rw [cloudOf_eq_vadd_boundedSubmodule, zero_vadd]
/-- `cloudOf v` equals `boundedSubmodule I` if and only if `v` is bounded. -/
theorem cloudOf_eq_boundedSubmodule_iff {v : PairSpace I} :
    cloudOf v = (boundedSubmodule I : Set (PairSpace I)) ↔ v.IsBoundedVec := by
  rw [← cloudOf_zero, cloudOf_eq_cloudOf_iff, isBoundedVec_iff_edist_zero_lt_top]

variable (I) in
/-- Predicate characterizing finite-distance clouds in `PairSpace I`. -/
def IsCloud (A : Set (PairSpace I)) : Prop := ∃ v : PairSpace I, A = cloudOf v
variable (I) in
/-- Equational unfolding of `PairSpace.IsCloud`. -/
theorem isCloud_def (A : Set (PairSpace I)) : IsCloud I A = (∃ v : PairSpace I, A = cloudOf v) :=
  rfl
/-- Every `cloudOf v` satisfies `IsCloud I`. -/
theorem isCloud_cloudOf (v : PairSpace I) : IsCloud I (cloudOf v) := ⟨v, rfl⟩
/-- `boundedSubmodule I` is a cloud in `PairSpace I`. -/
theorem isCloud_boundedSubmodule : IsCloud I (boundedSubmodule I : Set (PairSpace I)) :=
  cloudOf_zero ▸ isCloud_cloudOf (0 : PairSpace I)
/-- Two clouds are disjoint whenever they are distinct sets. -/
theorem IsCloud.disjoint_of_ne {A B : Set (PairSpace I)} (hA : IsCloud I A) (hB : IsCloud I B)
    (hne : A ≠ B) : Disjoint A B := by
  rcases hA with ⟨v, rfl⟩; rcases hB with ⟨w, rfl⟩; exact disjoint_cloudOf_of_ne hne

/-- Every cloud in `PairSpace I` distinct from `boundedSubmodule I` is the underlying set of the
affine coset `v +ᵥ (boundedSubmodule I : AffineSubspace ℝ (PairSpace I))` for an unbounded `v`. -/
theorem IsCloud.exists_not_isBoundedVec_eq_vadd_boundedSubmodule {A : Set (PairSpace I)}
    (hA : IsCloud I A) (hne : A ≠ (boundedSubmodule I : Set (PairSpace I))) :
    ∃ v : PairSpace I, ¬v.IsBoundedVec ∧
      A = ((v +ᵥ (boundedSubmodule I : AffineSubspace ℝ (PairSpace I)) :
        AffineSubspace ℝ (PairSpace I)) : Set (PairSpace I)) := by
  rcases hA with ⟨v, rfl⟩
  refine ⟨v, fun hv ↦ hne (cloudOf_eq_boundedSubmodule_iff.mpr hv), ?_⟩
  rw [AffineSubspace.coe_pointwise_vadd, Submodule.coe_toAffineSubspace]
  exact cloudOf_eq_vadd_boundedSubmodule v

/-- Explicit coset-sum form of `IsCloud.exists_not_isBoundedVec_eq_vadd_boundedSubmodule`. -/
theorem IsCloud.exists_not_isBoundedVec_eq_add_set {A : Set (PairSpace I)}
    (hA : IsCloud I A) (hne : A ≠ (boundedSubmodule I : Set (PairSpace I))) :
    ∃ v : PairSpace I, ¬v.IsBoundedVec ∧
      A = {w : PairSpace I | ∃ u ∈ boundedSubmodule I, w = v + u} := by
  obtain ⟨v, hv, hEq⟩ := hA.exists_not_isBoundedVec_eq_vadd_boundedSubmodule hne
  refine ⟨v, hv, hEq.trans ?_⟩
  ext w
  simp only [AffineSubspace.coe_pointwise_vadd, Submodule.coe_toAffineSubspace, Set.mem_vadd_set,
    SetLike.mem_coe, vadd_eq_add, Set.mem_ofPred_eq]
  exact ⟨fun ⟨u, hu, hwu⟩ ↦ ⟨u, hu, by rw [← hwu, add_comm]⟩,
    fun ⟨u, hu, hwu⟩ ↦ ⟨u, hu, by rw [hwu, add_comm]⟩⟩

/-- For any unbounded vector `v : PairSpace I` and any scalar `r ≠ 1`, `edist (r • v) v = ⊤`. -/
theorem edist_smul_self_eq_top_of_not_isBoundedVec {v : PairSpace I} (hv : ¬v.IsBoundedVec)
    {r : ℝ} (hr : r ≠ 1) : edist (r • v) v = ⊤ := by
  have htop : v.esupNorm = ⊤ := not_lt_top_iff.mp (mt isBoundedVec_iff_esupNorm_lt_top.mpr hv)
  have hc : ENNReal.ofReal |r - 1| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hr))).ne'
  have hsub : r • v - v = (r - 1) • v := by rw [sub_smul, one_smul]
  rw [edist_eq_esupNorm_sub_div_two, hsub, esupNorm_smul, htop, ENNReal.mul_top hc,
    ENNReal.top_div_of_lt_top ENNReal.ofNat_lt_top]

/-- For any unbounded vector `v : PairSpace I` and any scalar `r ≠ 1`, `v` and `r • v` belong to
different clouds of `PairSpace I`. -/
theorem cloudOf_ne_cloudOf_smul_of_not_isBoundedVec {v : PairSpace I} (hv : ¬v.IsBoundedVec)
    {r : ℝ} (hr : r ≠ 1) : cloudOf v ≠ cloudOf (r • v) := by
  rw [Ne, cloudOf_eq_cloudOf_iff, edist_comm, edist_smul_self_eq_top_of_not_isBoundedVec hv hr]
  simp

end Clouds

end PairSpace

/-! ### 3. The Metric Cone $C_n$, Enumerations, and Canonical Projection $\pi : C_n \to
\mathcal{GH}_{[n]}$ -/

section MetricConeAndEnumerations

/-- The metric cone $C_n \subseteq \mathbb{R}^{\mathcal{N}}$ (`PairSpace I`), consisting of all
vectors with strictly positive entries satisfying the triangle inequality on pairwise distinct
triples. -/
def distanceCone (I : Type u) : Set (PairSpace I) :=
  {v : PairSpace I |
    (∀ p : OffDiagSym2 I, 0 < v p) ∧
    (∀ (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      v.coord hik ≤ v.coord hij + v.coord hjk)}
/-- Equational unfolding of `distanceCone`. -/
theorem distanceCone_def (I : Type u) :
    distanceCone I = {v : PairSpace I |
      (∀ p : OffDiagSym2 I, 0 < v p) ∧
      (∀ (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        v.coord hik ≤ v.coord hij + v.coord hjk)} := rfl
@[simp, grind =] theorem mem_distanceCone_iff {I : Type u} {v : PairSpace I} :
    v ∈ distanceCone I ↔
      (∀ p : OffDiagSym2 I, 0 < v p) ∧
      (∀ (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        v.coord hik ≤ v.coord hij + v.coord hjk) := Iff.rfl
/-- Strict positivity of coordinates for `v ∈ distanceCone I`. -/
theorem coord_pos_of_mem_distanceCone {I : Type u} {v : PairSpace I} (hv : v ∈ distanceCone I)
    {i j : I} (h : i ≠ j) : 0 < v.coord h := hv.1 (OffDiagSym2.mkOfNe h)
/-- Triangle inequality on pairwise distinct indices for `v ∈ distanceCone I`. -/
theorem coord_le_add_of_mem_distanceCone {I : Type u} {v : PairSpace I} (hv : v ∈ distanceCone I)
    {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    v.coord hik ≤ v.coord hij + v.coord hjk := hv.2 i j k hij hjk hik
/-- Positive scaling invariance of `distanceCone I`: if `v ∈ distanceCone I` and `0 < c`, then
`c • v ∈ distanceCone I`. -/
theorem smul_mem_distanceCone {I : Type u} {v : PairSpace I} (hv : v ∈ distanceCone I) {c : ℝ}
    (hc : 0 < c) : c • v ∈ distanceCone I :=
  ⟨fun p ↦ mul_pos hc (hv.1 p), fun i j k hij hjk hik ↦ by
    simp only [PairSpace.smul_coord, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hv.2 i j k hij hjk hik) hc.le⟩

/-- Counterexample to the literal printed triangle-inequality display $v_{ij} + v_{jk} \ge v_{jk}$
in Section 2 (line 289 of `arXiv:2203.02904v1`): on `Fin 3`, the strictly positive vector
$v \in \mathrm{PairSpace}(\mathrm{Fin}\,3)$ sending $\{0, 1\} \mapsto 1$, $\{1, 2\} \mapsto 1$, and
$\{0, 2\} \mapsto 3$ satisfies $v(p) > 0$ for all $p$ and $v_{jk} \le v_{ij} + v_{jk}$ for all
pairwise distinct triples $(i, j, k)$, yet $v \notin \mathrm{distanceCone}(\mathrm{Fin}\,3)$
because $v_{02} = 3 > 2 = v_{01} + v_{12}$. -/
theorem exists_pos_not_mem_distanceCone_fin3 :
    ∃ v : PairSpace (Fin 3),
      (∀ p : OffDiagSym2 (Fin 3), 0 < v p) ∧
      (∀ (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k), i ≠ k →
        v.coord hjk ≤ v.coord hij + v.coord hjk) ∧
      v ∉ distanceCone (Fin 3) := by
  let v : PairSpace (Fin 3) := ⟨fun p ↦ if p.1 = s((0 : Fin 3), (2 : Fin 3)) then 3 else 1⟩
  have hpos : ∀ p : OffDiagSym2 (Fin 3), 0 < v p := fun p ↦ by
    dsimp only [v, PairSpace.mk_apply]
    split_ifs <;> norm_num
  refine ⟨v, hpos, fun i j k hij _ _ ↦ ?_, fun hv ↦ ?_⟩
  · have hpos_ij : 0 < v.coord hij := hpos (OffDiagSym2.mkOfNe hij)
    linarith
  · have htri := hv.2 0 1 2 (by decide) (by decide) (by decide)
    have h01 : v.coord (by decide : (0 : Fin 3) ≠ 1) = 1 := by
      change (if s((0 : Fin 3), (1 : Fin 3)) = s((0 : Fin 3), (2 : Fin 3)) then (3 : ℝ) else 1)
        = 1
      split_ifs with h
      · exact absurd h (by decide)
      · rfl
    have h12 : v.coord (by decide : (1 : Fin 3) ≠ 2) = 1 := by
      change (if s((1 : Fin 3), (2 : Fin 3)) = s((0 : Fin 3), (2 : Fin 3)) then (3 : ℝ) else 1)
        = 1
      split_ifs with h
      · exact absurd h (by decide)
      · rfl
    have h02 : v.coord (by decide : (0 : Fin 3) ≠ 2) = 3 := by
      change (if s((0 : Fin 3), (2 : Fin 3)) = s((0 : Fin 3), (2 : Fin 3)) then (3 : ℝ) else 1)
        = 3
      split_ifs with h
      · rfl
      · exact absurd rfl h
    linarith

/-- Distance vector $\rho_X^\eta \in \mathbb{R}^{\mathcal{N}}$ of a pseudometric space `X` with
respect to an enumeration $\eta : I \simeq X$, sending $\{i, j\}$ to
$\mathrm{dist}(\eta(i), \eta(j))$. -/
def distVec {I : Type u} {X : Type v} [PseudoMetricSpace X] (η : I ≃ X) : PairSpace I :=
  ⟨fun p ↦ Sym2.lift ⟨fun i j ↦ dist (η i) (η j), fun i j ↦ dist_comm (η i) (η j)⟩ p.1⟩
/-- Equational unfolding of `distVec`. -/
theorem distVec_def {I : Type u} {X : Type v} [PseudoMetricSpace X] (η : I ≃ X) :
    distVec η =
      ⟨fun p ↦ Sym2.lift ⟨fun i j ↦ dist (η i) (η j), fun i j ↦ dist_comm (η i) (η j)⟩ p.1⟩ := rfl
@[simp, grind =] theorem distVec_mkOfNe {I : Type u} {X : Type v} [PseudoMetricSpace X]
    (η : I ≃ X) {i j : I} (h : i ≠ j) :
    distVec η (OffDiagSym2.mkOfNe h) = dist (η i) (η j) := rfl
@[simp, grind =] theorem distVec_coord {I : Type u} {X : Type v} [PseudoMetricSpace X]
    (η : I ≃ X) {i j : I} (h : i ≠ j) : (distVec η).coord h = dist (η i) (η j) := rfl
/-- Post-composing an enumeration with an `IsometryEquiv` leaves `distVec` unchanged. -/
@[simp, grind =] theorem distVec_trans_isometryEquiv {I : Type u} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (η : I ≃ X) (e : X ≃ᵢ Y) :
    distVec (η.trans e.toEquiv) = distVec η :=
  PairSpace.ext_coord fun {_ _} _ ↦ by simp [e.dist_eq]

/-- For every metric space `X` and enumeration `η : I ≃ X`, `distVec η ∈ distanceCone I`. -/
theorem distVec_mem_distanceCone {I : Type u} {X : Type v} [MetricSpace X] (η : I ≃ X) :
    distVec η ∈ distanceCone I := by
  refine ⟨fun p ↦ ?_, fun i j k _ _ _ ↦ ?_⟩
  · rcases OffDiagSym2.exists_eq_mkOfNe p with ⟨i, j, hij, rfl⟩
    exact dist_pos.mpr (η.injective.ne hij)
  · simpa only [distVec_coord] using dist_triangle (η i) (η j) (η k)

/-- Bijective graph correspondence $\{(x, y) \in X \times Y \mid y = \eta_2(\eta_1^{-1}(x))\}$
associated to enumerations $\eta_1 : I \simeq X$ and $\eta_2 : I \simeq Y$. -/
def enumGraph {I : Type u} {X Y : Type*} (η₁ : I ≃ X) (η₂ : I ≃ Y) : Set (X × Y) :=
  {q : X × Y | q.2 = η₂ (η₁.symm q.1)}
/-- Equational unfolding of `enumGraph`. -/
theorem enumGraph_def {I : Type u} {X Y : Type*} (η₁ : I ≃ X) (η₂ : I ≃ Y) :
    enumGraph η₁ η₂ = {q : X × Y | q.2 = η₂ (η₁.symm q.1)} := rfl
@[simp, grind =] theorem mem_enumGraph_iff {I : Type u} {X Y : Type*} {η₁ : I ≃ X} {η₂ : I ≃ Y}
    {q : X × Y} : q ∈ enumGraph η₁ η₂ ↔ q.2 = η₂ (η₁.symm q.1) := Iff.rfl
/-- `enumGraph η₁ η₂` is a correspondence between `X` and `Y`. -/
theorem isCorrespondence_enumGraph {I : Type u} {X Y : Type*} (η₁ : I ≃ X) (η₂ : I ≃ Y) :
    IsCorrespondence (enumGraph η₁ η₂) :=
  ⟨fun x ↦ ⟨η₂ (η₁.symm x), rfl⟩, fun y ↦ ⟨η₁ (η₂.symm y), by simp⟩⟩

/-- Extended distortion of the graph relation `{q : X × Y | q.2 = f q.1}` equals
`mapEDistortion f`. -/
theorem edistortion_graph_eq_mapEDistortion {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : X → Y) :
    edistortion {q : X × Y | q.2 = f q.1} = mapEDistortion f := by
  refine le_antisymm (edistortion_le_iff.mpr ?_) (mapEDistortion_le_iff.mpr fun x x' ↦
    edist_dist_le_edistortion (R := {q : X × Y | q.2 = f q.1})
      (p := (x, f x)) (q := (x', f x')) rfl rfl)
  rintro ⟨x, y⟩ (hy : y = f x) ⟨x', y'⟩ (hy' : y' = f x')
  rw [hy, hy']; exact edist_dist_le_mapEDistortion f x x'

/-- Twice the extended distance between `distVec η₁` and `distVec η₂` equals the extended map
distortion of the induced bijection `η₁.symm.trans η₂ : X ≃ Y`. -/
theorem two_mul_edist_distVec_eq_mapEDistortion {I : Type u} {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (η₁ : I ≃ X) (η₂ : I ≃ Y) :
    2 * edist (distVec η₁) (distVec η₂) = mapEDistortion (η₁.symm.trans η₂) := by
  rw [PairSpace.two_mul_edist, PairSpace.esupNorm_def]
  refine le_antisymm (iSup_le fun p ↦ ?_) (mapEDistortion_le_iff.mpr fun x x' ↦ ?_)
  · rcases OffDiagSym2.exists_eq_mkOfNe p with ⟨i, j, hij, rfl⟩
    rw [PairSpace.sub_apply, distVec_mkOfNe, distVec_mkOfNe, ← Real.dist_eq, ← edist_dist]
    simpa using edist_dist_le_mapEDistortion (η₁.symm.trans η₂) (η₁ i) (η₁ j)
  · by_cases hxx' : η₁.symm x = η₁.symm x'
    · obtain rfl : x = x' := η₁.symm.injective hxx'; simp
    · simpa [edist_dist, Real.dist_eq] using le_iSup
        (fun p : OffDiagSym2 I ↦ ENNReal.ofReal |(distVec η₁ - distVec η₂) p|)
        (OffDiagSym2.mkOfNe hxx')
/-- Extended distance between `distVec η₁` and `distVec η₂` equals half the extended map distortion
of `η₁.symm.trans η₂`. -/
theorem edist_distVec_eq_half_mapEDistortion {I : Type u} {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (η₁ : I ≃ X) (η₂ : I ≃ Y) :
    edist (distVec η₁) (distVec η₂) = mapEDistortion (η₁.symm.trans η₂) / 2 := by
  rw [← two_mul_edist_distVec_eq_mapEDistortion, mul_comm,
    ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
/-- Twice `edist (distVec η₁) (distVec η₂)` equals the extended distortion of `enumGraph η₁ η₂`. -/
theorem edistortion_enumGraph {I : Type u} {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (η₁ : I ≃ X) (η₂ : I ≃ Y) :
    edistortion (enumGraph η₁ η₂) = 2 * edist (distVec η₁) (distVec η₂) := by
  rw [two_mul_edist_distVec_eq_mapEDistortion, ← edistortion_graph_eq_mapEDistortion]; rfl

/-- `distVec η` is bounded in `PairSpace I` if and only if `X` is a bounded metric space. -/
theorem isBoundedVec_distVec_iff {I : Type u} {X : Type v} [MetricSpace X] (η : I ≃ X) :
    (distVec η).IsBoundedVec ↔ BoundedSpace X := by
  rw [← Bornology.isBounded_univ, isBounded_iff]
  refine ⟨fun ⟨c, hc, hv⟩ ↦ ⟨c, fun x _ y _ ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  · by_cases hxy : η.symm x = η.symm y
    · obtain rfl : x = y := η.symm.injective hxy; simpa using hc.le
    · have hp := hv (OffDiagSym2.mkOfNe hxy)
      rw [distVec_mkOfNe, η.apply_symm_apply, η.apply_symm_apply, abs_of_nonneg dist_nonneg] at hp
      exact hp.le
  · refine ⟨max C 0 + 1, by positivity, fun p ↦ ?_⟩
    rcases OffDiagSym2.exists_eq_mkOfNe p with ⟨i, j, hij, rfl⟩
    rw [distVec_mkOfNe, abs_of_nonneg dist_nonneg]
    exact (hC (Set.mem_univ _) (Set.mem_univ _)).trans_lt
      ((le_max_left C 0).trans_lt (lt_add_one _))

/-- Canonical metric space wrapper around `I` induced by a metric vector `v ∈ distanceCone I`,
with $\mathrm{dist}(\langle i \rangle, \langle j \rangle) = v_{i j}$ for $i \ne j$ and $0$ on the
diagonal. -/
@[ext] structure ConeMetricSpace {I : Type u} (v : PairSpace I) (hv : v ∈ distanceCone I) :
    Type u where
  /-- Underlying element of `I`. -/
  val : I

namespace ConeMetricSpace
variable {I : Type u} {v : PairSpace I} {hv : v ∈ distanceCone I}

/-- Canonical enumeration `I ≃ ConeMetricSpace v hv`. -/
def equivVal (v : PairSpace I) (hv : v ∈ distanceCone I) : I ≃ ConeMetricSpace v hv :=
  ⟨fun i ↦ ⟨i⟩, val, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equivVal_apply (v : PairSpace I) (hv : v ∈ distanceCone I) (i : I) :
    equivVal v hv i = ⟨i⟩ := rfl
@[simp, grind =] theorem equivVal_symm_apply (v : PairSpace I) (hv : v ∈ distanceCone I)
    (x : ConeMetricSpace v hv) : (equivVal v hv).symm x = x.val := rfl
/-- `ConeMetricSpace v hv` is nonempty whenever `I` is nonempty. -/
instance instNonempty [Nonempty I] : Nonempty (ConeMetricSpace v hv) :=
  (equivVal v hv).symm.nonempty_congr.mpr ‹_›
/-- `ConeMetricSpace v hv` is nontrivial whenever `I` is nontrivial. -/
instance instNontrivial [Nontrivial I] : Nontrivial (ConeMetricSpace v hv) :=
  (equivVal v hv).symm.nontrivial

/-- Metric space structure on `ConeMetricSpace v hv` induced by `v ∈ distanceCone I`. -/
noncomputable instance instMetricSpace : MetricSpace (ConeMetricSpace v hv) where
  dist x y := @dite ℝ (x.val = y.val) (Classical.propDecidable _) (fun _ ↦ 0) (fun h ↦ v.coord h)
  dist_self _ := dite_eq_left rfl
  dist_comm x y := by
    by_cases h : x.val = y.val
    · rw [dite_eq_left h, dite_eq_left h.symm]
    · rw [dite_eq_right h, dite_eq_right (Ne.symm h), v.coord_symm h]
  dist_triangle x y z := by
    by_cases hxz : x.val = z.val
    · rw [dite_eq_left hxz]
      have hxy : 0 ≤ @dite ℝ (x.val = y.val) (Classical.propDecidable _) (fun _ ↦ 0)
          (fun h ↦ v.coord h) := by
        split_ifs with h₁; · exact le_rfl
        exact (coord_pos_of_mem_distanceCone hv h₁).le
      have hyz : 0 ≤ @dite ℝ (y.val = z.val) (Classical.propDecidable _) (fun _ ↦ 0)
          (fun h ↦ v.coord h) := by
        split_ifs with h₂; · exact le_rfl
        exact (coord_pos_of_mem_distanceCone hv h₂).le
      exact add_nonneg hxy hyz
    · by_cases hxy : x.val = y.val
      · obtain rfl : x = y := ConeMetricSpace.ext hxy; rw [dite_eq_left rfl, zero_add]
      · by_cases hyz : y.val = z.val
        · obtain rfl : y = z := ConeMetricSpace.ext hyz; rw [dite_eq_left rfl, add_zero]
        · rw [dite_eq_right hxz, dite_eq_right hxy, dite_eq_right hyz]
          exact coord_le_add_of_mem_distanceCone hv hxy hyz hxz
  eq_of_dist_eq_zero {x y} h := by
    change @dite ℝ (x.val = y.val) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun hne ↦ v.coord hne) = 0 at h
    by_contra hne; have hxy : x.val ≠ y.val := fun heq ↦ hne (ConeMetricSpace.ext heq)
    rw [dite_eq_right hxy] at h; exact (coord_pos_of_mem_distanceCone hv hxy).ne' h
@[simp, grind =] theorem dist_eq_of_ne {x y : ConeMetricSpace v hv} (h : x.val ≠ y.val) :
    dist x y = v.coord h := dite_eq_right h
/-- Off-diagonal distance between constructor elements `⟨i⟩` and `⟨j⟩` in `ConeMetricSpace v hv`. -/
@[grind =] theorem dist_mk_of_ne {i j : I} (h : i ≠ j) :
    dist (⟨i⟩ : ConeMetricSpace v hv) ⟨j⟩ = v.coord h := dite_eq_right h
end ConeMetricSpace

/-- The distance vector of `ConeMetricSpace v hv` under its canonical enumeration `equivVal v hv`
recovers `v`. -/
@[simp, grind =] theorem distVec_coneMetricSpace {I : Type u} (v : PairSpace I)
    (hv : v ∈ distanceCone I) : distVec (ConeMetricSpace.equivVal v hv) = v :=
  PairSpace.ext_coord fun {_ _} hij ↦ ConeMetricSpace.dist_mk_of_ne hij
/-- `ConeMetricSpace v hv` is bounded if and only if `v` is a bounded vector in `PairSpace I`. -/
theorem boundedSpace_coneMetricSpace_iff {I : Type u} {v : PairSpace I}
    (hv : v ∈ distanceCone I) : BoundedSpace (ConeMetricSpace v hv) ↔ v.IsBoundedVec := by
  rw [← isBoundedVec_distVec_iff (ConeMetricSpace.equivVal v hv), distVec_coneMetricSpace]

/-- Canonical isometric equivalence `ConeMetricSpace (distVec η) _ ≃ᵢ X` induced by an enumeration
`η : I ≃ X`. -/
noncomputable def isometryEquivConeMetricSpaceDistVec {I : Type u} {X : Type v} [MetricSpace X]
    (η : I ≃ X) : ConeMetricSpace (distVec η) (distVec_mem_distanceCone η) ≃ᵢ X where
  toEquiv := (ConeMetricSpace.equivVal _ _).symm.trans η
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    by_cases hxy : x.val = y.val
    · obtain rfl : x = y := ConeMetricSpace.ext hxy; simp
    · rw [ConeMetricSpace.dist_eq_of_ne hxy, distVec_coord]; rfl
@[simp, grind =] theorem isometryEquivConeMetricSpaceDistVec_apply {I : Type u} {X : Type v}
    [MetricSpace X] (η : I ≃ X) (x : ConeMetricSpace (distVec η) (distVec_mem_distanceCone η)) :
    isometryEquivConeMetricSpaceDistVec η x = η x.val := rfl

/-- Metric space structure induced on any type `Z` from `v ∈ distanceCone I` and an enumeration
`η : I ≃ Z`, setting $\mathrm{dist}(z, z) = 0$ and
$\mathrm{dist}(z, z') = v_{\eta^{-1}(z) \eta^{-1}(z')}$ for $z \ne z'$. -/
@[instance_reducible]
noncomputable def metricSpaceOfCone {I : Type u} {Z : Type v} (v : PairSpace I)
    (hv : v ∈ distanceCone I) (η : I ≃ Z) : MetricSpace Z :=
  MetricSpace.induced (η.symm.trans (ConeMetricSpace.equivVal v hv))
    (η.symm.trans (ConeMetricSpace.equivVal v hv)).injective inferInstance
/-- Off-diagonal distance formula for `metricSpaceOfCone v hv η`. -/
theorem metricSpaceOfCone_dist_of_ne {I : Type u} {Z : Type v} (v : PairSpace I)
    (hv : v ∈ distanceCone I) (η : I ≃ Z) {z z' : Z} (h : z ≠ z') :
    @dist Z (metricSpaceOfCone v hv η).toDist z z' = v.coord (η.symm.injective.ne h) :=
  ConeMetricSpace.dist_mk_of_ne (η.symm.injective.ne h)
/-- Evaluating `distVec η` with respect to `metricSpaceOfCone v hv η` recovers `v`. -/
theorem distVec_metricSpaceOfCone {I : Type u} {Z : Type v} (v : PairSpace I)
    (hv : v ∈ distanceCone I) (η : I ≃ Z) :
    @distVec I Z (metricSpaceOfCone v hv η).toPseudoMetricSpace η = v := by
  let _ : MetricSpace Z := metricSpaceOfCone v hv η
  refine PairSpace.ext_coord fun {_ _} hij ↦ ?_
  rw [distVec_coord, metricSpaceOfCone_dist_of_ne v hv η (η.injective.ne hij)]
  congr 1 <;> exact η.symm_apply_apply _
/-- The metric cone `distanceCone I` consists of all enumeration distance vectors of metric spaces
of the same cardinality as `I`. -/
theorem distanceCone_eq_setOf_exists_distVec (I : Type u) :
    distanceCone I =
      {v : PairSpace I | ∃ (X : Type u) (_ : MetricSpace X) (η : I ≃ X), v = distVec η} := by
  ext v
  refine ⟨fun hv ↦ ⟨ConeMetricSpace v hv, inferInstance, ConeMetricSpace.equivVal v hv,
      (distVec_coneMetricSpace v hv).symm⟩, ?_⟩
  rintro ⟨_, _, η, rfl⟩; exact distVec_mem_distanceCone η
end MetricConeAndEnumerations

/-! ### Clouds in $\mathcal{GH}_n$ and Canonical Projection $\pi : C_n \to \mathcal{GH}_{[n]}$ -/

section GHLeClouds
/-- Cloud equivalence setoid on `GHLe.{u} n`: two spaces are equivalent iff `edist p q < ⊤`. -/
def ghLeCloudSetoid (n : Cardinal.{u}) : Setoid (GHLe.{u} n) where
  r p q := edist p q < ⊤
  iseqv := ⟨fun _ ↦ by simp, fun h ↦ by rwa [edist_comm],
    fun h₁ h₂ ↦ (edist_triangle _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)⟩
@[simp, grind =] theorem ghLeCloudSetoid_rel_iff {n : Cardinal.{u}} {p q : GHLe.{u} n} :
    (ghLeCloudSetoid.{u} n).r p q ↔ edist p q < ⊤ := Iff.rfl
/-- The cloud $\{q \in \mathcal{GH}_n \mid d_{\mathrm{GH}}(p, q) < \infty\}$ containing `p`. -/
def ghLeCloudOf {n : Cardinal.{u}} (p : GHLe.{u} n) : Set (GHLe.{u} n) :=
  {q : GHLe.{u} n | edist p q < ⊤}
/-- Equational unfolding of `ghLeCloudOf`. -/
theorem ghLeCloudOf_def {n : Cardinal.{u}} (p : GHLe.{u} n) :
    ghLeCloudOf p = {q : GHLe.{u} n | edist p q < ⊤} := rfl
@[simp, grind =] theorem mem_ghLeCloudOf_iff {n : Cardinal.{u}} {p q : GHLe.{u} n} :
    q ∈ ghLeCloudOf p ↔ edist p q < ⊤ := Iff.rfl
/-- Predicate characterizing finite-distance clouds in `GHLe.{u} n`. -/
def IsGHLeCloud (n : Cardinal.{u}) (C : Set (GHLe.{u} n)) : Prop :=
  ∃ p : GHLe.{u} n, C = ghLeCloudOf p
/-- Equational unfolding of `IsGHLeCloud`. -/
theorem isGHLeCloud_def (n : Cardinal.{u}) (C : Set (GHLe.{u} n)) :
    IsGHLeCloud.{u} n C = (∃ p : GHLe.{u} n, C = ghLeCloudOf p) := rfl
/-- Every `ghLeCloudOf p` satisfies `IsGHLeCloud n`. -/
theorem isGHLeCloud_ghLeCloudOf {n : Cardinal.{u}} (p : GHLe.{u} n) :
    IsGHLeCloud n (ghLeCloudOf p) := ⟨p, rfl⟩
/-- For $1 \le n$, the cloud of `deltaOne hn` ($\Delta_1$) in `GHLe n` is `BoundedGHLe n`
($\mathcal{B}_n$). -/
@[simp] theorem ghLeCloudOf_deltaOne {n : Cardinal.{u}} (hn : 1 ≤ n) :
    ghLeCloudOf (deltaOne.{u} hn) = BoundedGHLe.{u} n := by
  ext p; rw [mem_ghLeCloudOf_iff, edist_comm, ← mem_boundedGHLe_iff_edist_deltaOne_lt_top hn]
/-- For $1 \le n$, `BoundedGHLe n` ($\mathcal{B}_n$) is a cloud of `GHLe n`. -/
theorem isGHLeCloud_boundedGHLe {n : Cardinal.{u}} (hn : 1 ≤ n) :
    IsGHLeCloud.{u} n (BoundedGHLe.{u} n) :=
  ghLeCloudOf_deltaOne hn ▸ isGHLeCloud_ghLeCloudOf (deltaOne hn)
end GHLeClouds

section CanonicalProjection
/-- Canonical projection $\pi : C_n \to \mathcal{GH}_{[n]}$ sending each `v : distanceCone I` to
the isometry class of `ConeMetricSpace v.1 v.2` in `GHCard n`. -/
noncomputable def coneProj {I : Type u} [Nonempty I] {n : Cardinal.{u}} (hn : #I = n)
    (v : distanceCone I) : GHCard.{u} n :=
  toGHCard (ConeMetricSpace v.1 v.2)
    ((ConeMetricSpace.equivVal v.1 v.2).symm.cardinal_eq.trans hn)
/-- Equational unfolding of `coneProj`. -/
theorem coneProj_def {I : Type u} [Nonempty I] {n : Cardinal.{u}} (hn : #I = n)
    (v : distanceCone I) :
    coneProj hn v = toGHCard (ConeMetricSpace v.1 v.2)
      ((ConeMetricSpace.equivVal v.1 v.2).symm.cardinal_eq.trans hn) := rfl
@[simp, grind =] theorem coe_coneProj {I : Type u} [Nonempty I] {n : Cardinal.{u}} (hn : #I = n)
    (v : distanceCone I) :
    (coneProj hn v : GHLe.{u} n) = toGHLe (ConeMetricSpace v.1 v.2)
      (((ConeMetricSpace.equivVal v.1 v.2).symm.cardinal_eq.trans hn).le) := rfl
/-- Evaluating `coneProj hn` on the enumeration distance vector `distVec η` of `X` yields
`toGHCard X hX`. -/
@[simp, grind =] theorem coneProj_distVec {I : Type u} [Nonempty I] {n : Cardinal.{u}}
    (hn : #I = n) {X : Type u} [MetricSpace X] [Nonempty X] (hX : #X = n) (η : I ≃ X) :
    coneProj hn ⟨distVec η, distVec_mem_distanceCone η⟩ = toGHCard X hX :=
  toGHCard_eq_iff.mpr ⟨isometryEquivConeMetricSpaceDistVec η⟩

/-- Fiber characterization of `coneProj`: `coneProj hn v = toGHCard X hX` if and
only if `v.1 = distVec η` for some enumeration `η : I ≃ X`. -/
theorem coneProj_eq_toGHCard_iff {I : Type u} [Nonempty I] {n : Cardinal.{u}} (hn : #I = n)
    {X : Type u} [MetricSpace X] [Nonempty X] (hX : #X = n) {v : distanceCone I} :
    coneProj hn v = toGHCard X hX ↔ ∃ η : I ≃ X, v.1 = distVec η := by
  refine ⟨fun h ↦ ?_, fun ⟨η, hv⟩ ↦ ?_⟩
  · obtain ⟨e⟩ := toGHCard_eq_iff.mp h
    refine ⟨(ConeMetricSpace.equivVal v.1 v.2).trans e.toEquiv, ?_⟩
    rw [distVec_trans_isometryEquiv, distVec_coneMetricSpace]
  · rw [show v = ⟨distVec η, distVec_mem_distanceCone η⟩ from Subtype.ext hv,
      coneProj_distVec hn hX η]

/-- The canonical projection `coneProj hn : distanceCone I → GHCard n` is
surjective. -/
theorem coneProj_surjective {I : Type u} [Nonempty I] {n : Cardinal.{u}} (hn : #I = n) :
    Function.Surjective (coneProj hn) := by
  intro p
  have hp : #p.1.Rep = n := mem_ghCard_iff.mp p.2
  obtain ⟨η⟩ := Cardinal.eq.mp (hn.trans hp.symm)
  refine ⟨⟨distVec η, distVec_mem_distanceCone η⟩, Subtype.ext ?_⟩
  rw [coe_coneProj]
  exact (toGHLe_eq_iff.mpr ⟨isometryEquivConeMetricSpaceDistVec η⟩).trans
    p.1.toGHLe_rep

/-- Extended distance contraction bound $d_{\mathrm{GH}}(\pi(v), \pi(w)) \le |v w|$ for the
canonical projection `coneProj hn`. -/
theorem edist_coneProj_le {I : Type u} [Nonempty I] {n : Cardinal.{u}} (hn : #I = n)
    (v w : distanceCone I) : edist (coneProj hn v) (coneProj hn w) ≤ edist v.1 w.1 := by
  rw [coneProj_def, coneProj_def, edist_toGHCard, correspondenceEGHDist_def]
  let η₁ := ConeMetricSpace.equivVal v.1 v.2
  let η₂ := ConeMetricSpace.equivVal w.1 w.2
  calc
    (⨅ (R : Set (ConeMetricSpace v.1 v.2 × ConeMetricSpace w.1 w.2)) (_ : IsCorrespondence R),
        edistortion R) / 2
      ≤ edistortion (enumGraph η₁ η₂) / 2 :=
        ENNReal.div_le_div_right
          (iInf₂_le (enumGraph η₁ η₂) (isCorrespondence_enumGraph η₁ η₂)) 2
    _ = edist v.1 w.1 := by
        rw [edistortion_enumGraph, distVec_coneMetricSpace, distVec_coneMetricSpace, mul_comm,
          ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-- The canonical projection $\pi : C_n \to \mathcal{GH}_{[n]}$ (`coneProj hn`) is $1$-Lipschitz.
-/
theorem lipschitzWith_one_coneProj {I : Type u} [Nonempty I] {n : Cardinal.{u}} (hn : #I = n) :
    LipschitzWith 1 (coneProj hn) := fun v w ↦ by
  change edist (coneProj hn v) (coneProj hn w) ≤ ↑(1 : ℝ≥0) * edist v.1 w.1
  rw [ENNReal.coe_one, one_mul]; exact edist_coneProj_le hn v w

/-- Image of $C_n \cap \mathbb{R}^{\mathcal{N}}_\infty$ under `coneProj hn` equals the bounded
stratum $\mathcal{B}_{[n]}$ (`BoundedGHCard n`). -/
theorem image_coneProj_boundedSubmodule {I : Type u} [Nonempty I] {n : Cardinal.{u}}
    (hn : #I = n) :
    (Subtype.val ∘ coneProj hn) '' {v : distanceCone I | v.1 ∈ PairSpace.boundedSubmodule I} =
      BoundedGHCard.{u} n := by
  ext p
  simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq,
    PairSpace.mem_boundedSubmodule_iff]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨v, hv_bdd, rfl⟩
    rw [coe_coneProj, mem_boundedGHCard_toGHLe_iff]
    exact ⟨(ConeMetricSpace.equivVal v.1 v.2).symm.cardinal_eq.trans hn,
      (boundedSpace_coneMetricSpace_iff v.2).mpr hv_bdd⟩
  · rcases mem_boundedGHCard_iff.mp hp with ⟨hp_card, hp_bdd⟩
    have hcard : #p.Rep = n := mem_ghCard_iff.mp hp_card
    have hbdd : BoundedSpace p.Rep := mem_boundedGHLe_iff.mp hp_bdd
    obtain ⟨η⟩ := Cardinal.eq.mp (hn.trans hcard.symm)
    refine ⟨⟨distVec η, distVec_mem_distanceCone η⟩, (isBoundedVec_distVec_iff η).mpr hbdd, ?_⟩
    rw [coe_coneProj]
    exact (toGHLe_eq_iff.mpr ⟨isometryEquivConeMetricSpaceDistVec η⟩).trans
      p.toGHLe_rep

/-- For every cloud $A \subseteq \mathbb{R}^{\mathcal{N}}$ (`PairSpace.IsCloud I A`) distinct from
`PairSpace.boundedSubmodule I`, the `coneProj` image of $C_n \cap A$ is disjoint from
$\mathcal{B}_{[n]}$ (`BoundedGHCard n`). -/
theorem image_coneProj_cloud_inter_boundedGHCard_eq_empty {I : Type u} [Nonempty I]
    {n : Cardinal.{u}} (hn : #I = n) {A : Set (PairSpace I)} (hA : PairSpace.IsCloud I A)
    (hne : A ≠ (PairSpace.boundedSubmodule I : Set (PairSpace I))) :
    ((Subtype.val ∘ coneProj hn) '' {v : distanceCone I | v.1 ∈ A}) ∩
      BoundedGHCard.{u} n = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨⟨v, hvA, rfl⟩, hpB⟩
  simp only [Function.comp_apply, coe_coneProj, mem_boundedGHCard_toGHLe_iff] at hpB
  have hv0 : v.1 ∈ (PairSpace.boundedSubmodule I : Set (PairSpace I)) :=
    (boundedSpace_coneMetricSpace_iff v.2).mp hpB.2
  exact Set.disjoint_left.mp (hA.disjoint_of_ne PairSpace.isCloud_boundedSubmodule hne) hvA hv0

/-- The `coneProj` image of any cloud in `PairSpace I` intersected with `distanceCone I` is
contained in a single cloud of `GHLe n`. -/
theorem image_coneProj_cloud_subset_ghLeCloud {I : Type u} [Nonempty I] {n : Cardinal.{u}}
    (hn : #I = n) {A : Set (PairSpace I)} (hA : PairSpace.IsCloud I A) :
    ∃ C : Set (GHLe.{u} n), IsGHLeCloud n C ∧
      (Subtype.val ∘ coneProj hn) '' {v : distanceCone I | v.1 ∈ A} ⊆ C := by
  rcases hA with ⟨u, rfl⟩
  by_cases hne : ({v : distanceCone I | v.1 ∈ PairSpace.cloudOf u}).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    refine ⟨ghLeCloudOf (coneProj hn v₀).1,
      isGHLeCloud_ghLeCloudOf _, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [Function.comp_apply, mem_ghLeCloudOf_iff]
    change edist (coneProj hn v₀) (coneProj hn v) < ⊤
    exact (edist_coneProj_le hn v₀ v).trans_lt <| (edist_triangle v₀.1 u v.1).trans_lt <|
      ENNReal.add_lt_top.mpr ⟨by rw [edist_comm]; exact hv₀, hv⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : 1 ≤ n := hn ▸ Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero I)
    refine ⟨ghLeCloudOf (deltaOne h1),
      isGHLeCloud_ghLeCloudOf _, ?_⟩
    rw [hne, Set.image_empty]; exact Set.empty_subset _

end CanonicalProjection
end

end Papers.arxiv_2203_02904
