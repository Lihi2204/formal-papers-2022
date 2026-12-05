module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2206_09085.WassersteinHyperspace

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Lipschitz Policy Space and Hilbert–Sobolev Pseudometric

This module defines the Lipschitz feedback policy space `LipPolicy X U` and the
Hilbert–Sobolev distance $d_{\mathcal{L}}(\mu, \nu)$ on genuine `Mathlib` carriers:

1. **Lipschitz control policies**:
   `LipPolicy X U`, `FunLike` coercion, extensionality, continuity, optimal Lipschitz seminorm
   `LipPolicy.lipConst`, constant policies `constPolicy` and `zeroPolicy`, and embedding into
   `C(↥X, ↥U)`.
2. **Hilbert–Sobolev distance $d_{\mathcal{L}}$**:
   `policyExtendZero`, coordinatewise McShane extension `mcShaneExtend`, weak Jacobian
   `weakJacobian`, $L^2$-product embedding `hilbertSobolevEmbed`, and `hilbertSobolevDist` with
   pseudometric properties, extension-independence via Lebesgue density and Rademacher's theorem,
   metric characterization `hilbertSobolevDist_eq_zero_iff_of_closure_interior_eq` when
   `closure (interior (X : Set _)) = X`, box domains `boxDomain` / `unitBoxDomain`, and the
   null-volume counterexample on $X = \{0\}$.

## Main declarations

- `Papers.«arxiv-2206.09085».LipPolicy`, `Papers.«arxiv-2206.09085».LipPolicy.lipConst`,
  `Papers.«arxiv-2206.09085».constPolicy`, `Papers.«arxiv-2206.09085».zeroPolicy`.
- `Papers.«arxiv-2206.09085».policyExtendZero`, `Papers.«arxiv-2206.09085».mcShaneExtend`,
  `Papers.«arxiv-2206.09085».clmToJacobianCLM`, `Papers.«arxiv-2206.09085».weakJacobian`,
  `Papers.«arxiv-2206.09085».hilbertSobolevDist`,
  `Papers.«arxiv-2206.09085».hilbertSobolevDist_sq_eq_integral`,
  `Papers.«arxiv-2206.09085».hilbertSobolevDist_eq_zero_iff_of_closure_interior_eq`,
  `Papers.«arxiv-2206.09085».hilbertSobolevMetricSpace`,
  `Papers.«arxiv-2206.09085».boxDomain`, `Papers.«arxiv-2206.09085».unitBoxDomain`,
  `Papers.«arxiv-2206.09085».not_metricSpace_hilbertSobolevDist_singleton`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Pointwise

namespace Papers.arxiv_2206_09085

/-! ### 1. Lipschitz control policies -/

section LipPolicySection

/-- A Lipschitz continuous feedback policy mapping a compact Euclidean state domain `X` into a
compact Euclidean control domain `U`. -/
structure LipPolicy {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu) where
  /-- Underlying map `↥X → ↥U`. -/
  toFun : ↥X → ↥U
  /-- Existence of a global nonnegative Lipschitz constant. -/
  exists_lipschitzWith : ∃ K : ℝ≥0, LipschitzWith K toFun

namespace LipPolicy

variable {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}

instance : FunLike (LipPolicy X U) ↥X ↥U where
  coe μ := μ.toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

/-- Definitional evaluation lemma for `LipPolicy`. -/
@[simp]
theorem toFun_eq_coe (μ : LipPolicy X U) : μ.toFun = ⇑μ := rfl

/-- Pointwise extensionality for `LipPolicy`. -/
@[ext]
theorem ext {μ ν : LipPolicy X U} (h : ∀ x, μ x = ν x) : μ = ν :=
  DFunLike.ext μ ν h

/-- Every `LipPolicy` admits some `K : ℝ≥0` with `LipschitzWith K μ`. -/
theorem lipschitzWith (μ : LipPolicy X U) : ∃ K : ℝ≥0, LipschitzWith K μ :=
  μ.exists_lipschitzWith

/-- Every `LipPolicy` is continuous. -/
@[continuity, fun_prop]
theorem continuous (μ : LipPolicy X U) : Continuous μ :=
  let ⟨_, hK⟩ := μ.exists_lipschitzWith
  hK.continuous

/-- View a `LipPolicy X U` as an element of `C(↥X, ↥U)`. -/
@[expose] def toContinuousMap (μ : LipPolicy X U) : C(↥X, ↥U) :=
  ⟨μ, μ.continuous⟩

/-- Pointwise evaluation of `toContinuousMap`. -/
@[simp]
theorem toContinuousMap_apply (μ : LipPolicy X U) (x : ↥X) :
    μ.toContinuousMap x = μ x := rfl

/-- `LipPolicy.toContinuousMap` is injective. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap (X := X) (U := U)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- Optimal nonnegative Lipschitz constant of `μ : LipPolicy X U`. -/
@[expose] def lipConst (μ : LipPolicy X U) : ℝ≥0 :=
  ⟨sInf {L : ℝ | 0 ≤ L ∧ ∀ x y, dist (μ x) (μ y) ≤ L * dist x y},
    Real.sInf_nonneg fun _ hL ↦ hL.1⟩

/-- Definitional formula for `lipConst`. -/
theorem lipConst_def (μ : LipPolicy X U) :
    (μ.lipConst : ℝ) = sInf {L : ℝ | 0 ≤ L ∧ ∀ x y, dist (μ x) (μ y) ≤ L * dist x y} := rfl

/-- Any `K`-Lipschitz bound for `μ` bounds `μ.lipConst` from above. -/
theorem lipConst_le_of_lipschitzWith {μ : LipPolicy X U} {K : ℝ≥0} (hK : LipschitzWith K μ) :
    μ.lipConst ≤ K := by
  rw [← NNReal.coe_le_coe, lipConst_def]
  exact csInf_le ⟨0, fun _ hM ↦ hM.1⟩ ⟨K.coe_nonneg, hK.dist_le_mul⟩

/-- Pointwise Lipschitz inequality with the optimal constant `μ.lipConst`. -/
theorem dist_le_lipConst_mul_dist (μ : LipPolicy X U)
    (x y : ↥(X : Set (EuclideanSpace ℝ (Fin nx)))) :
    dist (μ x) (μ y) ≤ (μ.lipConst : ℝ) * dist x y := by
  obtain ⟨K, hK⟩ := μ.exists_lipschitzWith
  have hne : {L : ℝ | 0 ≤ L ∧ ∀ a b, dist (μ a) (μ b) ≤ L * dist a b}.Nonempty :=
    ⟨K, K.coe_nonneg, hK.dist_le_mul⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · have hμ0 : dist (μ x) (μ y) = 0 :=
      le_antisymm (by simpa [← h0] using hK.dist_le_mul x y) dist_nonneg
    simp [hμ0, ← h0]
  · have hdiv : dist (μ x) (μ y) / dist x y ≤ (μ.lipConst : ℝ) := by
      rw [lipConst_def]
      exact le_csInf hne fun L hL ↦ (div_le_iff₀ hpos).mpr (hL.2 x y)
    exact (div_le_iff₀ hpos).mp hdiv

/-- Every `LipPolicy` is `LipschitzWith` with its optimal constant `μ.lipConst`. -/
theorem lipschitzWith_lipConst (μ : LipPolicy X U) : LipschitzWith μ.lipConst μ :=
  LipschitzWith.of_dist_le_mul μ.dist_le_lipConst_mul_dist

/-- Ambient `EuclideanSpace` value map `x ↦ (μ x).1`. -/
@[expose] def valFun (μ : LipPolicy X U)
    (x : ↥(X : Set (EuclideanSpace ℝ (Fin nx)))) : EuclideanSpace ℝ (Fin nu) :=
  (μ x).1

/-- `valFun` evaluation equation. -/
@[simp]
theorem valFun_apply (μ : LipPolicy X U) (x : ↥(X : Set (EuclideanSpace ℝ (Fin nx)))) :
    μ.valFun x = (μ x).1 := rfl

/-- `μ.valFun` is `μ.lipConst`-Lipschitz. -/
theorem lipschitzWith_valFun (μ : LipPolicy X U) : LipschitzWith μ.lipConst μ.valFun :=
  (LipschitzWith.subtype_val _).comp μ.lipschitzWith_lipConst |>.weaken (by simp)

end LipPolicy

/-- Constant control policy taking the fixed control value `u₀ ∈ U` everywhere on `X`. -/
@[expose] def constPolicy {nx nu : ℕ} (X : EuclideanDomain nx) {U : EuclideanDomain nu}
    (u₀ : ↥U) : LipPolicy X U where
  toFun _ := u₀
  exists_lipschitzWith := ⟨0, LipschitzWith.const u₀⟩

/-- Pointwise evaluation of `constPolicy`. -/
@[simp]
theorem constPolicy_apply {nx nu : ℕ} (X : EuclideanDomain nx) {U : EuclideanDomain nu}
    (u₀ : ↥U) (x : ↥X) :
    constPolicy X u₀ x = u₀ := rfl

/-- Optimal Lipschitz constant of a constant policy is `0`. -/
@[simp]
theorem lipConst_constPolicy {nx nu : ℕ} (X : EuclideanDomain nx) {U : EuclideanDomain nu}
    (u₀ : ↥U) :
    (constPolicy X u₀).lipConst = 0 :=
  le_antisymm (LipPolicy.lipConst_le_of_lipschitzWith (LipschitzWith.const u₀)) bot_le

/-- `LipPolicy X U` is always nonempty since `U` is nonempty. -/
theorem nonempty_lipPolicy {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu) :
    Nonempty (LipPolicy X U) := by
  obtain ⟨u₀, hu₀⟩ := U.nonempty
  exact ⟨constPolicy X ⟨u₀, hu₀⟩⟩

/-- The zero control policy when `0 ∈ U`. -/
@[expose] def zeroPolicy {nx nu : ℕ} (X : EuclideanDomain nx) {U : EuclideanDomain nu}
    (h0 : (0 : EuclideanSpace ℝ (Fin nu)) ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))) :
    LipPolicy X U :=
  constPolicy X ⟨0, h0⟩

/-- Pointwise evaluation of `zeroPolicy`. -/
@[simp]
theorem zeroPolicy_apply {nx nu : ℕ} (X : EuclideanDomain nx) {U : EuclideanDomain nu}
    (h0 : (0 : EuclideanSpace ℝ (Fin nu)) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (x : ↥X) :
    (zeroPolicy X h0 x : EuclideanSpace ℝ (Fin nu)) = 0 := rfl

end LipPolicySection

/-! ### 2. Weak Jacobian, Hilbert–Sobolev distance, metric characterization, and counterexample -/

section HilbertSobolevSection

/-- Zero extension of `μ : LipPolicy X U` from `X` to the ambient Euclidean space
`EuclideanSpace ℝ (Fin nx)`. -/
@[expose] def policyExtendZero {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) (x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nu) :=
  by classical exact if hx : x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))) then (μ ⟨x, hx⟩).1 else 0

/-- Evaluation of `policyExtendZero` on `X`. -/
@[simp]
theorem policyExtendZero_of_mem {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) {x : EuclideanSpace ℝ (Fin nx)}
    (hx : x ∈ (X : Set (EuclideanSpace ℝ (Fin nx)))) :
    policyExtendZero μ x = (μ ⟨x, hx⟩).1 := by
  classical
  simp [policyExtendZero, hx]

/-- Evaluation of `policyExtendZero` outside `X`. -/
@[simp]
theorem policyExtendZero_of_notMem {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) {x : EuclideanSpace ℝ (Fin nx)}
    (hx : x ∉ (X : Set (EuclideanSpace ℝ (Fin nx)))) :
    policyExtendZero μ x = 0 := by
  classical
  simp [policyExtendZero, hx]

/-- Canonical coordinatewise McShane extension of `μ : LipPolicy X U` to all of
`EuclideanSpace ℝ (Fin nx)`. -/
@[expose] def mcShaneExtend {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) (x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nu) :=
  WithLp.toLp 2 fun i ↦
    ⨅ y : (X : Set (EuclideanSpace ℝ (Fin nx))), (μ y).1 i + (μ.lipConst : ℝ) * dist x y.1

private theorem coord_sub_le_dist {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    u i - v i ≤ dist u v := by
  have hsq : (u i - v i) ^ 2 ≤ dist u v ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    refine Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (u j) (v j))) (Finset.mem_univ i)
      |>.trans_eq' ?_
    simp [Real.dist_eq, sq_abs]
  calc u i - v i ≤ |u i - v i| := le_abs_self _
    _ = √((u i - v i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(dist u v ^ 2) := Real.sqrt_le_sqrt hsq
    _ = dist u v := Real.sqrt_sq dist_nonneg

private theorem mcShaneExtend_bddBelow {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ : LipPolicy X U) (i : Fin nu)
    (x : EuclideanSpace ℝ (Fin nx)) :
    BddBelow (Set.range fun y : (X : Set (EuclideanSpace ℝ (Fin nx))) ↦
      (μ y).1 i + (μ.lipConst : ℝ) * dist x y.1) := by
  obtain ⟨z₀, hz₀⟩ := X.nonempty
  refine ⟨(μ ⟨z₀, hz₀⟩).1 i - (μ.lipConst : ℝ) * dist x z₀, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hcoord : (μ ⟨z₀, hz₀⟩).1 i - (μ y).1 i ≤ (μ.lipConst : ℝ) * dist z₀ y.1 :=
    (coord_sub_le_dist _ _ i).trans (μ.dist_le_lipConst_mul_dist ⟨z₀, hz₀⟩ y)
  have htri : dist z₀ y.1 ≤ dist x z₀ + dist x y.1 := dist_triangle_left z₀ y.1 x
  have hmul : (μ.lipConst : ℝ) * dist z₀ y.1 ≤ (μ.lipConst : ℝ) * (dist x z₀ + dist x y.1) :=
    mul_le_mul_of_nonneg_left htri μ.lipConst.coe_nonneg
  linarith

/-- On `X`, `mcShaneExtend μ` agrees identically with `policyExtendZero μ`. -/
theorem mcShaneExtend_eq_of_mem {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) {x : EuclideanSpace ℝ (Fin nx)}
    (hx : x ∈ (X : Set (EuclideanSpace ℝ (Fin nx)))) :
    mcShaneExtend μ x = (μ ⟨x, hx⟩).1 := by
  have : Nonempty ↥(X : Set (EuclideanSpace ℝ (Fin nx))) := X.nonempty.to_subtype
  ext i
  simp only [mcShaneExtend, WithLp.ofLp_toLp]
  refine le_antisymm ?_ (le_ciInf fun y ↦ ?_)
  · simpa using ciInf_le (mcShaneExtend_bddBelow μ i x) ⟨x, hx⟩
  · have hcoord : (μ ⟨x, hx⟩).1 i - (μ y).1 i ≤ (μ.lipConst : ℝ) * dist x y.1 :=
      (coord_sub_le_dist _ _ i).trans (μ.dist_le_lipConst_mul_dist ⟨x, hx⟩ y)
    linarith

/-- `mcShaneExtend μ` agrees with `policyExtendZero μ` on `X`. -/
theorem mcShaneExtend_eqOn {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) :
    Set.EqOn (mcShaneExtend μ) (policyExtendZero μ) (X : Set (EuclideanSpace ℝ (Fin nx))) :=
  fun _ hx ↦ (mcShaneExtend_eq_of_mem μ hx).trans (policyExtendZero_of_mem μ hx).symm

private theorem lipschitzWith_mcShaneExtend_coord {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ : LipPolicy X U) (i : Fin nu) :
    LipschitzWith μ.lipConst (fun x ↦ (mcShaneExtend μ x) i) := by
  have : Nonempty ↥(X : Set (EuclideanSpace ℝ (Fin nx))) := X.nonempty.to_subtype
  refine LipschitzWith.of_le_add_mul μ.lipConst fun x y ↦ ?_
  simp only [mcShaneExtend, WithLp.ofLp_toLp]
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun z ↦ ?_
  rw [sub_le_iff_le_add]
  have hle : (μ z).1 i + (μ.lipConst : ℝ) * dist x z.1 ≤
      (μ z).1 i + (μ.lipConst : ℝ) * dist y z.1 + (μ.lipConst : ℝ) * dist x y := by
    have htri : dist x z.1 ≤ dist x y + dist y z.1 := dist_triangle x y z.1
    nlinarith [μ.lipConst.coe_nonneg]
  exact (ciInf_le (mcShaneExtend_bddBelow μ i x) z).trans hle

/-- `mcShaneExtend μ` is globally Lipschitz on `EuclideanSpace ℝ (Fin nx)`. -/
theorem lipschitzWith_mcShaneExtend {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) :
    LipschitzWith ((Real.sqrt nu).toNNReal * μ.lipConst) (mcShaneExtend μ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _), EuclideanSpace.dist_eq]
  have hsq : ∑ i : Fin nu, dist (mcShaneExtend μ x i) (mcShaneExtend μ y i) ^ 2 ≤
      (nu : ℝ) * ((μ.lipConst : ℝ) * dist x y) ^ 2 := by
    calc ∑ i : Fin nu, dist (mcShaneExtend μ x i) (mcShaneExtend μ y i) ^ 2
        ≤ ∑ _i : Fin nu, ((μ.lipConst : ℝ) * dist x y) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ dist_nonneg
            ((lipschitzWith_mcShaneExtend_coord μ i).dist_le_mul x y) 2
      _ = (nu : ℝ) * ((μ.lipConst : ℝ) * dist x y) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc √(∑ i : Fin nu, dist (mcShaneExtend μ x i) (mcShaneExtend μ y i) ^ 2)
      ≤ √((nu : ℝ) * ((μ.lipConst : ℝ) * dist x y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(nu : ℝ) * ((μ.lipConst : ℝ) * dist x y) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (mul_nonneg μ.lipConst.coe_nonneg dist_nonneg)]
    _ = √(nu : ℝ) * (μ.lipConst : ℝ) * dist x y := by ring

/-- `policyExtendZero μ` equals `(X : Set _).indicator (mcShaneExtend μ)`. -/
theorem policyExtendZero_eq_indicator_mcShaneExtend {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ : LipPolicy X U) :
    policyExtendZero μ = (X : Set (EuclideanSpace ℝ (Fin nx))).indicator (mcShaneExtend μ) := by
  ext x
  by_cases hx : x ∈ (X : Set (EuclideanSpace ℝ (Fin nx)))
  · simp [policyExtendZero_of_mem μ hx, mcShaneExtend_eq_of_mem μ hx, Set.indicator_of_mem hx]
  · simp [policyExtendZero_of_notMem μ hx, Set.indicator_of_notMem hx]

/-- `policyExtendZero μ` is Borel measurable. -/
theorem measurable_policyExtendZero {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ : LipPolicy X U) :
    Measurable (policyExtendZero μ) := by
  rw [policyExtendZero_eq_indicator_mcShaneExtend]
  exact (lipschitzWith_mcShaneExtend μ).continuous.measurable.indicator
    X.isCompact.isClosed.measurableSet

/-- `policyExtendZero μ` belongs to $L^2(X)$. -/
theorem memLp_policyExtendZero {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) :
    MemLp (policyExtendZero μ) 2 (volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))) :=
    ⟨by simpa using X.isCompact.measure_lt_top⟩
  obtain ⟨R, hR⟩ := U.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin nu))
  refine MemLp.of_bound (measurable_policyExtendZero μ).aestronglyMeasurable R ?_
  filter_upwards [ae_restrict_mem X.isCompact.isClosed.measurableSet] with x hx
  rw [policyExtendZero_of_mem μ hx]
  simpa [Metric.mem_closedBall, dist_zero_right] using hR (μ ⟨x, hx⟩).2

/-- The $L^2(X)$-class of a Lipschitz policy `μ : LipPolicy X U`. -/
@[expose] def valLp {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) :
    Lp (EuclideanSpace ℝ (Fin nu)) 2 (volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))) :=
  (memLp_policyExtendZero μ).toLp (policyExtendZero μ)

/-- Almost-everywhere representative of `valLp μ` on `X`. -/
theorem valLp_coeFn_ae {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) :
    (valLp μ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)) =ᵐ[
      volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))] policyExtendZero μ :=
  MemLp.coeFn_toLp (memLp_policyExtendZero μ)

/-- Flattened Jacobian coordinate representation of a continuous linear map
`L : EuclideanSpace ℝ (Fin nx) →L[ℝ] EuclideanSpace ℝ (Fin nu)` in
`EuclideanSpace ℝ (Fin nu × Fin nx)`. -/
@[expose] def clmToJacobianCLM (nx nu : ℕ) :
    (EuclideanSpace ℝ (Fin nx) →L[ℝ] EuclideanSpace ℝ (Fin nu)) →L[ℝ]
      EuclideanSpace ℝ (Fin nu × Fin nx) :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ WithLp.toLp 2 fun ij : Fin nu × Fin nx ↦
        L (EuclideanSpace.single ij.2 1) ij.1
      map_add' := fun L₁ L₂ ↦ by ext ij; simp
      map_smul' := fun c L ↦ by ext ij; simp }
    (√(nx : ℝ))
    fun L ↦ by
      have hsq : ‖WithLp.toLp 2 (fun ij : Fin nu × Fin nx ↦
          L (EuclideanSpace.single ij.2 1) ij.1)‖ ^ 2 ≤ (nx : ℝ) * ‖L‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        rw [Fintype.sum_prod_type_right]
        calc ∑ j : Fin nx, ∑ i : Fin nu, (L (EuclideanSpace.single j 1) i) ^ 2
            = ∑ j : Fin nx, ‖L (EuclideanSpace.single j 1)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [EuclideanSpace.real_norm_sq_eq]
          _ ≤ ∑ _j : Fin nx, ‖L‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have h1 : ‖L (EuclideanSpace.single j 1)‖ ≤ ‖L‖ := by
                calc ‖L (EuclideanSpace.single j 1)‖
                    ≤ ‖L‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := L.le_opNorm _
                  _ ≤ ‖L‖ * 1 := by
                      gcongr
                      simp [PiLp.norm_single]
                  _ = ‖L‖ := mul_one _
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = (nx : ℝ) * ‖L‖ ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc ‖WithLp.toLp 2 (fun ij : Fin nu × Fin nx ↦
              L (EuclideanSpace.single ij.2 1) ij.1)‖
          = √(‖WithLp.toLp 2 (fun ij : Fin nu × Fin nx ↦
              L (EuclideanSpace.single ij.2 1) ij.1)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √((nx : ℝ) * ‖L‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(nx : ℝ) * ‖L‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Coordinate evaluation of `clmToJacobianCLM`. -/
@[simp]
theorem clmToJacobianCLM_apply {nx nu : ℕ}
    (L : EuclideanSpace ℝ (Fin nx) →L[ℝ] EuclideanSpace ℝ (Fin nu)) (ij : Fin nu × Fin nx) :
    clmToJacobianCLM nx nu L ij = L (EuclideanSpace.single ij.2 1) ij.1 := rfl

/-- Operator-norm upper bound for `clmToJacobianCLM`. -/
theorem norm_clmToJacobianCLM_le {nx nu : ℕ}
    (L : EuclideanSpace ℝ (Fin nx) →L[ℝ] EuclideanSpace ℝ (Fin nu)) :
    ‖clmToJacobianCLM nx nu L‖ ≤ √(nx : ℝ) * ‖L‖ :=
  ((clmToJacobianCLM nx nu).le_opNorm L).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) (norm_nonneg L))

/-- `clmToJacobianCLM` dominates the operator norm: `‖L‖ ≤ ‖clmToJacobianCLM nx nu L‖`. -/
theorem opNorm_le_norm_clmToJacobianCLM {nx nu : ℕ}
    (L : EuclideanSpace ℝ (Fin nx) →L[ℝ] EuclideanSpace ℝ (Fin nu)) :
    ‖L‖ ≤ ‖clmToJacobianCLM nx nu L‖ := by
  refine L.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  have hx : x = ∑ j : Fin nx, (x j) • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  have hLx : ∀ i : Fin nu, L x i = ∑ j : Fin nx, L (EuclideanSpace.single j 1) i * x j := by
    intro i
    conv_lhs => rw [hx, map_sum]
    simp [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, mul_comm]
  have hsq : ‖L x‖ ^ 2 ≤ ‖clmToJacobianCLM nx nu L‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    calc ∑ i : Fin nu, (L x i) ^ 2
        = ∑ i : Fin nu, (∑ j : Fin nx, L (EuclideanSpace.single j 1) i * x j) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hLx i]
      _ ≤ ∑ i : Fin nu, ((∑ j : Fin nx, (L (EuclideanSpace.single j 1) i) ^ 2) *
            ∑ j : Fin nx, (x j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i : Fin nu, ∑ j : Fin nx, (L (EuclideanSpace.single j 1) i) ^ 2) *
            ∑ j : Fin nx, (x j) ^ 2 := by rw [Finset.sum_mul]
  calc ‖L x‖ = √(‖L x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(‖clmToJacobianCLM nx nu L‖ ^ 2 * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖clmToJacobianCLM nx nu L‖ * ‖x‖ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Weak Jacobian of `μ : LipPolicy X U` at `x : EuclideanSpace ℝ (Fin nx)`, given by the Fréchet
derivative of its canonical McShane extension. -/
@[expose] def weakJacobian {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) (x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nu × Fin nx) :=
  clmToJacobianCLM nx nu (fderiv ℝ (mcShaneExtend μ) x)

/-- Definitional formula for `weakJacobian`. -/
theorem weakJacobian_def {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) (x : EuclideanSpace ℝ (Fin nx)) :
    weakJacobian μ x = clmToJacobianCLM nx nu (fderiv ℝ (mcShaneExtend μ) x) := rfl

private theorem measurable_weakJacobian {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ : LipPolicy X U) :
    Measurable (weakJacobian μ) :=
  (clmToJacobianCLM nx nu).continuous.measurable.comp (measurable_fderiv ℝ (mcShaneExtend μ))

private theorem norm_weakJacobian_le_aux {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ : LipPolicy X U) (x : EuclideanSpace ℝ (Fin nx)) :
    ‖weakJacobian μ x‖ ≤ √(nx : ℝ) * (√(nu : ℝ) * (μ.lipConst : ℝ)) := by
  rw [weakJacobian_def]
  refine (norm_clmToJacobianCLM_le _).trans ?_
  gcongr
  have hlip := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_mcShaneExtend μ) (x₀ := x)
  simpa [NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using hlip

/-- `weakJacobian μ` belongs to $L^2(X)$. -/
theorem memLp_weakJacobian {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ : LipPolicy X U) :
    MemLp (weakJacobian μ) 2 (volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))) :=
    ⟨by simpa using X.isCompact.measure_lt_top⟩
  refine MemLp.of_bound (measurable_weakJacobian μ).aestronglyMeasurable
    (√(nx : ℝ) * (√(nu : ℝ) * (μ.lipConst : ℝ))) ?_
  filter_upwards with x
  exact norm_weakJacobian_le_aux μ x

/-- The $L^2(X)$-class of the weak Jacobian `weakJacobian μ`. -/
@[expose] def gradLp {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) :
    Lp (EuclideanSpace ℝ (Fin nu × Fin nx)) 2
      (volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))) :=
  (memLp_weakJacobian μ).toLp (weakJacobian μ)

/-- Almost-everywhere representative of `gradLp μ` on `X`. -/
theorem gradLp_coeFn_ae {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) :
    (gradLp μ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu × Fin nx)) =ᵐ[
      volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))] weakJacobian μ :=
  MemLp.coeFn_toLp (memLp_weakJacobian μ)

/-- Two ambient functions agreeing on a measurable set `s` have identical Fréchet derivatives
almost everywhere on `s` wherever both are differentiable (by Lebesgue density). -/
private theorem ae_fderiv_eq_of_eqOn {nx nu : ℕ}
    {g h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)}
    {s : Set (EuclideanSpace ℝ (Fin nx))} (hs : MeasurableSet s)
    (heq : Set.EqOn g h s)
    (hd : ∀ᵐ x ∂(volume.restrict s), DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ h x) :
    ∀ᵐ x ∂(volume.restrict s), fderiv ℝ g x = fderiv ℝ h x := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume s, ae_restrict_mem hs, hd]
    with x hx xs ⟨hdg, hdh⟩
  have hdiff : DifferentiableAt ℝ (g - h) x := hdg.sub hdh
  have hsub : fderiv ℝ (g - h) x = fderiv ℝ g x - fderiv ℝ h x :=
    fderiv_sub hdg hdh
  suffices hzero : fderiv ℝ (g - h) x = 0 by
    exact sub_eq_zero.1 (hsub ▸ hzero)
  ext1 z
  rw [zero_apply, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  have hbound : ∀ ε : ℝ, 0 < ε →
      ‖fderiv ℝ (g - h) x z‖ ≤ ε * (‖z‖ + ε) + ‖fderiv ℝ (g - h) x‖ * ε := by
    intro ε hε
    have hball_pos : volume (Metric.closedBall z ε) ≠ 0 :=
      ((Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hε⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
    have hB1 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (s ∩ ({x} + r • Metric.closedBall z ε)).Nonempty :=
      Measure.eventually_nonempty_inter_smul_of_density_one volume s x hx _
        measurableSet_closedBall hball_pos
    obtain ⟨ρ, hρpos, hρ⟩ : ∃ ρ > 0,
        Metric.ball x ρ ⊆ {y | ‖(g - h) y - (g - h) x - fderiv ℝ (g - h) x (y - x)‖ ≤
          ε * ‖y - x‖} :=
      Metric.mem_nhds_iff.1 (hdiff.hasFDerivAt.isLittleO.def hε)
    have hB2 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        {x} + r • Metric.closedBall z ε ⊆ Metric.ball x ρ :=
      nhdsWithin_le_nhds
        (eventually_singleton_add_smul_subset Metric.isBounded_closedBall
          (Metric.ball_mem_nhds x hρpos))
    obtain ⟨r, ⟨y, hys, hy⟩, hrρ, hrpos⟩ := (hB1.and (hB2.and self_mem_nhdsWithin)).exists
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ Metric.closedBall z ε, y = x + r • a := by
      simp only [Set.mem_smul_set, Set.image_add_left, Set.mem_preimage, Set.singleton_add] at hy
      rcases hy with ⟨a, ha, hya⟩
      exact ⟨a, ha, by simp [hya]⟩
    have ha_norm : ‖a‖ ≤ ‖z‖ + ε := by
      calc ‖a‖ = ‖z + (a - z)‖ := by simp
        _ ≤ ‖z‖ + ‖a - z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + ε := by gcongr; exact mem_closedBall_iff_norm.1 ha
    have hdx : (g - h) x = 0 := sub_eq_zero.2 (heq xs)
    have hdy : (g - h) (x + r • a) = 0 := sub_eq_zero.2 (heq hys)
    have hr_bound : r * ‖fderiv ℝ (g - h) x a‖ ≤ r * (ε * (‖z‖ + ε)) := by
      calc r * ‖fderiv ℝ (g - h) x a‖
          = ‖fderiv ℝ (g - h) x (r • a)‖ := by
            simp [map_smul, norm_smul, abs_of_nonneg hrpos.le]
        _ = ‖(g - h) (x + r • a) - (g - h) x - fderiv ℝ (g - h) x ((x + r • a) - x)‖ := by
            simp [hdx, hdy]
        _ ≤ ε * ‖(x + r • a) - x‖ := hρ (hrρ hy)
        _ = r * (ε * ‖a‖) := by
            simp [norm_smul, abs_of_nonneg hrpos.le]; ring
        _ ≤ r * (ε * (‖z‖ + ε)) := by gcongr
    have ha_fderiv : ‖fderiv ℝ (g - h) x a‖ ≤ ε * (‖z‖ + ε) :=
      (mul_le_mul_iff_right₀ hrpos).1 hr_bound
    have hza : ‖z - a‖ ≤ ε := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using ha
    calc ‖fderiv ℝ (g - h) x z‖
        = ‖fderiv ℝ (g - h) x a + fderiv ℝ (g - h) x (z - a)‖ := by
          congr 1; rw [← map_add, add_sub_cancel]
      _ ≤ ‖fderiv ℝ (g - h) x a‖ + ‖fderiv ℝ (g - h) x (z - a)‖ := norm_add_le _ _
      _ ≤ ε * (‖z‖ + ε) + ‖fderiv ℝ (g - h) x‖ * ‖z - a‖ :=
          add_le_add ha_fderiv ((fderiv ℝ (g - h) x).le_opNorm _)
      _ ≤ ε * (‖z‖ + ε) + ‖fderiv ℝ (g - h) x‖ * ε := by gcongr
  have htend : Tendsto (fun ε : ℝ ↦ ε * (‖z‖ + ε) + ‖fderiv ℝ (g - h) x‖ * ε) (𝓝[>] 0)
      (𝓝 (0 * (‖z‖ + 0) + ‖fderiv ℝ (g - h) x‖ * 0)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  simp only [zero_mul, mul_zero, add_zero] at htend
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound ε (Set.mem_Ioi.1 hε))

/-- Any global extension `g` agreeing with `μ` on `X` and differentiable `volume.restrict X`-a.e.
has `clmToJacobianCLM (fderiv ℝ g x) = weakJacobian μ x` `volume.restrict X`-almost everywhere. -/
theorem weakJacobian_ae_eq_of_eqOn {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) {g : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)}
    (heq : Set.EqOn g (policyExtendZero μ) (X : Set (EuclideanSpace ℝ (Fin nx))))
    (hd : ∀ᵐ x ∂(volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))),
      DifferentiableAt ℝ g x) :
    weakJacobian μ =ᵐ[volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))]
      fun x ↦ clmToJacobianCLM nx nu (fderiv ℝ g x) := by
  have hdm : ∀ᵐ x ∂(volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))),
      DifferentiableAt ℝ (mcShaneExtend μ) x :=
    ae_restrict_of_ae (lipschitzWith_mcShaneExtend μ).ae_differentiableAt
  have heq' : Set.EqOn (mcShaneExtend μ) g (X : Set (EuclideanSpace ℝ (Fin nx))) :=
    (mcShaneExtend_eqOn μ).trans heq.symm
  filter_upwards [ae_fderiv_eq_of_eqOn X.isCompact.isClosed.measurableSet heq' (hdm.and hd)]
    with x hx
  simp [weakJacobian_def, hx]

/-- On `interior X`, `weakJacobian μ` equals `clmToJacobianCLM (fderiv ℝ (policyExtendZero μ) x)`
for `volume.restrict (interior X)`-almost every `x`. -/
theorem weakJacobian_ae_eq_on_interior {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ : LipPolicy X U) :
    weakJacobian μ =ᵐ[volume.restrict (interior (X : Set (EuclideanSpace ℝ (Fin nx))))]
      fun x ↦ clmToJacobianCLM nx nu (fderiv ℝ (policyExtendZero μ) x) := by
  filter_upwards [ae_mono Measure.restrict_le_self
      (lipschitzWith_mcShaneExtend μ).ae_differentiableAt,
    ae_restrict_mem isOpen_interior.measurableSet] with x _ hxint
  have hev : mcShaneExtend μ =ᶠ[𝓝 x] policyExtendZero μ :=
    Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hxint)
      fun y hy ↦ mcShaneExtend_eqOn μ (interior_subset hy)
  rw [weakJacobian_def, hev.fderiv_eq]

/-- Embedding of `LipPolicy X U` into the Hilbert product $L^2(X; \mathbb{R}^{n_u}) \times_2
L^2(X; \mathbb{R}^{n_u \times n_x})$. -/
@[expose] def hilbertSobolevEmbed {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) :
    WithLp 2
      (Lp (EuclideanSpace ℝ (Fin nu)) 2
          (volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))) ×
        Lp (EuclideanSpace ℝ (Fin nu × Fin nx)) 2
          (volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx))))) :=
  WithLp.toLp 2 (valLp μ, gradLp μ)

/-- Hilbert–Sobolev distance $d_{\mathcal{L}}(\mu, \nu)$ on `LipPolicy X U`. -/
@[expose] def hilbertSobolevDist {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ ν : LipPolicy X U) : ℝ :=
  dist (hilbertSobolevEmbed μ) (hilbertSobolevEmbed ν)

/-- Definitional formula for `hilbertSobolevDist`. -/
theorem hilbertSobolevDist_def {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ ν : LipPolicy X U) :
    hilbertSobolevDist μ ν = dist (hilbertSobolevEmbed μ) (hilbertSobolevEmbed ν) := rfl

/-- `hilbertSobolevDist` is nonnegative. -/
theorem hilbertSobolevDist_nonneg {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ ν : LipPolicy X U) : 0 ≤ hilbertSobolevDist μ ν :=
  dist_nonneg

/-- `hilbertSobolevDist μ μ = 0`. -/
@[simp]
theorem hilbertSobolevDist_self {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ : LipPolicy X U) : hilbertSobolevDist μ μ = 0 :=
  dist_self _

/-- Symmetry of `hilbertSobolevDist`. -/
theorem hilbertSobolevDist_comm {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (μ ν : LipPolicy X U) : hilbertSobolevDist μ ν = hilbertSobolevDist ν μ :=
  dist_comm _ _

/-- Triangle inequality for `hilbertSobolevDist`. -/
theorem hilbertSobolevDist_triangle {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ η ν : LipPolicy X U) :
    hilbertSobolevDist μ ν ≤ hilbertSobolevDist μ η + hilbertSobolevDist η ν :=
  dist_triangle _ _ _

/-- `PseudoMetricSpace` structure on `LipPolicy X U` induced by `hilbertSobolevDist`. -/
@[expose, instance_reducible]
def hilbertSobolevPseudoMetricSpace {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} : PseudoMetricSpace (LipPolicy X U) :=
  PseudoMetricSpace.induced hilbertSobolevEmbed inferInstance

/-- Scoped Hilbert–Sobolev pseudometric space instance on `LipPolicy X U`. -/
scoped instance instPseudoMetricSpaceLipPolicy {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} : PseudoMetricSpace (LipPolicy X U) :=
  hilbertSobolevPseudoMetricSpace

/-- Under `instPseudoMetricSpaceLipPolicy`, `dist` coincides definitionally with
`hilbertSobolevDist`. -/
theorem dist_lipPolicy_eq_hilbertSobolevDist {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ ν : LipPolicy X U) :
    dist μ ν = hilbertSobolevDist μ ν := rfl

private theorem lp_dist_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {m : Measure α} (f g : Lp E 2 m) :
    dist f g ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂m := by
  rw [dist_eq_norm, norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ)]
  simp only [RCLike.re_to_real]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq]

private theorem hilbertSobolevDist_sq_eq_lp_dist_sq {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ ν : LipPolicy X U) :
    hilbertSobolevDist μ ν ^ 2 = dist (valLp μ) (valLp ν) ^ 2 + dist (gradLp μ) (gradLp ν) ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hilbertSobolevDist_def, WithLp.prod_dist_eq_add hp]
  simp only [hilbertSobolevEmbed, WithLp.toLp_fst, WithLp.toLp_snd, h2, one_div]
  have hnonneg : 0 ≤ dist (valLp μ) (valLp ν) ^ (2 : ℝ) + dist (gradLp μ) (gradLp ν) ^ (2 : ℝ) := by
    positivity
  calc ((dist (valLp μ) (valLp ν) ^ (2 : ℝ) + dist (gradLp μ) (gradLp ν) ^ (2 : ℝ)) ^
          (2⁻¹ : ℝ)) ^ (2 : ℕ)
      = ((dist (valLp μ) (valLp ν) ^ (2 : ℝ) + dist (gradLp μ) (gradLp ν) ^ (2 : ℝ)) ^
          (2⁻¹ : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ = (dist (valLp μ) (valLp ν) ^ (2 : ℝ) + dist (gradLp μ) (gradLp ν) ^ (2 : ℝ)) ^
          ((2⁻¹ : ℝ) * 2) := (Real.rpow_mul hnonneg _ _).symm
    _ = dist (valLp μ) (valLp ν) ^ 2 + dist (gradLp μ) (gradLp ν) ^ 2 := by norm_num

/-- Squared Hilbert–Sobolev distance expressed explicitly as the sum of $L^2(X)$ integrals of the
policy difference and weak Jacobian difference. -/
theorem hilbertSobolevDist_sq_eq_integral {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ ν : LipPolicy X U) :
    hilbertSobolevDist μ ν ^ 2 =
      (∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
        ‖policyExtendZero μ x - policyExtendZero ν x‖ ^ 2) +
      (∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
        ‖weakJacobian μ x - weakJacobian ν x‖ ^ 2) := by
  rw [hilbertSobolevDist_sq_eq_lp_dist_sq]
  congr 1
  · rw [lp_dist_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [valLp_coeFn_ae μ, valLp_coeFn_ae ν] with x hxμ hxν
    rw [hxμ, hxν]
  · rw [lp_dist_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [gradLp_coeFn_ae μ, gradLp_coeFn_ae ν] with x hxμ hxν
    rw [hxμ, hxν]

/-- Explicit square-root integral formula for `hilbertSobolevDist μ ν`. -/
theorem hilbertSobolevDist_eq_sqrt_integral {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ ν : LipPolicy X U) :
    hilbertSobolevDist μ ν = √((∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
        ‖policyExtendZero μ x - policyExtendZero ν x‖ ^ 2) +
      (∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
        ‖weakJacobian μ x - weakJacobian ν x‖ ^ 2)) := by
  rw [← hilbertSobolevDist_sq_eq_integral, Real.sqrt_sq (hilbertSobolevDist_nonneg μ ν)]

/-- Upper bound on the $L^2(X)$ policy integral by `hilbertSobolevDist ^ 2`. -/
theorem integral_policyExtendZero_sub_sq_le {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ ν : LipPolicy X U) :
    ∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
      ‖policyExtendZero μ x - policyExtendZero ν x‖ ^ 2 ≤ hilbertSobolevDist μ ν ^ 2 := by
  rw [hilbertSobolevDist_sq_eq_integral]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Upper bound on the $L^2(X)$ weak Jacobian integral by `hilbertSobolevDist ^ 2`. -/
theorem integral_weakJacobian_sub_sq_le {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ ν : LipPolicy X U) :
    ∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
      ‖weakJacobian μ x - weakJacobian ν x‖ ^ 2 ≤ hilbertSobolevDist μ ν ^ 2 := by
  rw [hilbertSobolevDist_sq_eq_integral]
  exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Integrability of `‖policyExtendZero μ x - policyExtendZero ν x‖ ^ 2` on `X`. -/
theorem integrableOn_policyExtendZero_sub_sq {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ ν : LipPolicy X U) :
    IntegrableOn (fun x ↦ ‖policyExtendZero μ x - policyExtendZero ν x‖ ^ 2)
      (X : Set (EuclideanSpace ℝ (Fin nx))) :=
  ((memLp_policyExtendZero μ).sub (memLp_policyExtendZero ν)).norm.integrable_sq

/-- Integrability of `‖weakJacobian μ x - weakJacobian ν x‖ ^ 2` on `X`. -/
theorem integrableOn_weakJacobian_sub_sq {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (μ ν : LipPolicy X U) :
    IntegrableOn (fun x ↦ ‖weakJacobian μ x - weakJacobian ν x‖ ^ 2)
      (X : Set (EuclideanSpace ℝ (Fin nx))) :=
  ((memLp_weakJacobian μ).sub (memLp_weakJacobian ν)).norm.integrable_sq

/-- When `closure (interior (X : Set _)) = X`, `hilbertSobolevDist` separates distinct Lipschitz
policies: `hilbertSobolevDist μ ν = 0 ↔ μ = ν`. -/
theorem hilbertSobolevDist_eq_zero_iff_of_closure_interior_eq {nx nu : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    (hX : closure (interior (X : Set (EuclideanSpace ℝ (Fin nx)))) =
      (X : Set (EuclideanSpace ℝ (Fin nx))))
    (μ ν : LipPolicy X U) :
    hilbertSobolevDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ hilbertSobolevDist_self μ⟩
  have hval0 : dist (valLp μ) (valLp ν) = 0 := by
    have hsq : dist (valLp μ) (valLp ν) ^ 2 = 0 := by
      have hsum : dist (valLp μ) (valLp ν) ^ 2 + dist (gradLp μ) (gradLp ν) ^ 2 = 0 := by
        rw [← hilbertSobolevDist_sq_eq_lp_dist_sq, h0, zero_pow two_ne_zero]
      nlinarith [sq_nonneg (dist (valLp μ) (valLp ν)), sq_nonneg (dist (gradLp μ) (gradLp ν))]
    exact sq_eq_zero_iff.mp hsq
  have hae : mcShaneExtend μ =ᵐ[volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))]
      mcShaneExtend ν := by
    have hv := Lp.ext_iff.1 (dist_eq_zero.1 hval0)
    have hpol := (valLp_coeFn_ae μ).symm.trans (hv.trans (valLp_coeFn_ae ν))
    filter_upwards [hpol, ae_restrict_mem X.isCompact.isClosed.measurableSet] with x hx hxs
    rwa [mcShaneExtend_eqOn μ hxs, mcShaneExtend_eqOn ν hxs]
  have hset_null : volume ({x | mcShaneExtend μ x ≠ mcShaneExtend ν x} ∩
      interior (X : Set (EuclideanSpace ℝ (Fin nx)))) = 0 := by
    have hsub : {x | mcShaneExtend μ x ≠ mcShaneExtend ν x} ∩
        interior (X : Set (EuclideanSpace ℝ (Fin nx))) ⊆
        {x | mcShaneExtend μ x ≠ mcShaneExtend ν x} ∩
        (X : Set (EuclideanSpace ℝ (Fin nx))) :=
      Set.inter_subset_inter_right _ interior_subset
    refine measure_mono_null hsub ?_
    rwa [← Measure.restrict_apply' X.isCompact.isClosed.measurableSet]
  have hinterior : ∀ x ∈ interior (X : Set (EuclideanSpace ℝ (Fin nx))),
      mcShaneExtend μ x = mcShaneExtend ν x := by
    intro x hx
    by_contra hne
    have hopen_ne : IsOpen {y | mcShaneExtend μ y ≠ mcShaneExtend ν y} :=
      (isClosed_eq (lipschitzWith_mcShaneExtend μ).continuous
        (lipschitzWith_mcShaneExtend ν).continuous).isOpen_compl
    have hopen : IsOpen ({y | mcShaneExtend μ y ≠ mcShaneExtend ν y} ∩
        interior (X : Set (EuclideanSpace ℝ (Fin nx)))) :=
      hopen_ne.inter isOpen_interior
    have hpos := hopen.measure_pos volume ⟨x, hne, hx⟩
    exact hpos.ne' hset_null
  ext1 x
  refine Subtype.ext (eq_of_forall_dist_le fun ε hε ↦ ?_)
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1 (μ.continuous.continuousAt (x := x)) _ hε2
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1 (ν.continuous.continuousAt (x := x)) _ hε2
  have hxcl : x.1 ∈ closure (interior (X : Set (EuclideanSpace ℝ (Fin nx)))) := by
    rw [hX]; exact x.2
  obtain ⟨z, hzint, hzd⟩ := Metric.mem_closure_iff.1 hxcl (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have hzx : z ∈ (X : Set (EuclideanSpace ℝ (Fin nx))) := interior_subset hzint
  have hdistz : dist (⟨z, hzx⟩ : ↥(X : Set _)) x < min δ₁ δ₂ := by rwa [dist_comm]
  have hμ_eq_ν : μ ⟨z, hzx⟩ = ν ⟨z, hzx⟩ :=
    Subtype.ext (by simpa [mcShaneExtend_eq_of_mem μ hzx, mcShaneExtend_eq_of_mem ν hzx]
      using hinterior z hzint)
  have hd1 : dist ((μ ⟨z, hzx⟩).1) ((μ x).1) < ε / 2 :=
    h₁ (hdistz.trans_le (min_le_left _ _))
  have hd2 : dist ((ν ⟨z, hzx⟩).1) ((ν x).1) < ε / 2 :=
    h₂ (hdistz.trans_le (min_le_right _ _))
  exact le_of_lt (by
    calc dist (μ x).1 (ν x).1
        ≤ dist (μ x).1 (μ ⟨z, hzx⟩).1 + dist (ν ⟨z, hzx⟩).1 (ν x).1 := by
          rw [hμ_eq_ν]; exact dist_triangle _ _ _
      _ = dist (μ ⟨z, hzx⟩).1 (μ x).1 + dist (ν ⟨z, hzx⟩).1 (ν x).1 := by
          rw [dist_comm (μ x).1]
      _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
      _ = ε := add_halves ε)

/-- `MetricSpace` structure on `LipPolicy X U` when `closure (interior (X : Set _)) = X`. -/
@[expose, instance_reducible]
def hilbertSobolevMetricSpace {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu}
    (hX : closure (interior (X : Set (EuclideanSpace ℝ (Fin nx)))) =
      (X : Set (EuclideanSpace ℝ (Fin nx)))) : MetricSpace (LipPolicy X U) :=
  { hilbertSobolevPseudoMetricSpace with
    eq_of_dist_eq_zero := fun h ↦
      (hilbertSobolevDist_eq_zero_iff_of_closure_interior_eq hX _ _).1 h }

/-- Box domain $\prod_i [a_i, b_i] \subseteq \mathbb{R}^n$ as a `EuclideanDomain n`. -/
@[expose] def boxDomain {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) : EuclideanDomain n where
  carrier := {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)}
  isCompact' := by
    let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toHomeomorph
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)} =
        e ⁻¹' Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by
      ext x; simp [e, Pi.le_def, forall_and]
    rw [heq]
    exact e.isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  nonempty' := ⟨WithLp.toLp 2 a, fun i ↦ ⟨le_rfl, hab i⟩⟩

/-- Membership characterization for `boxDomain`. -/
@[simp]
theorem mem_boxDomain {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ boxDomain a b hab ↔ ∀ i, x i ∈ Set.Icc (a i) (b i) := Iff.rfl

/-- Non-degenerate box domains satisfy
`closure (interior (boxDomain a b hab)) = boxDomain a b hab`. -/
theorem closure_interior_boxDomain {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    closure (interior (boxDomain a b (fun i ↦ (hab i).le) : Set (EuclideanSpace ℝ (Fin n)))) =
      (boxDomain a b (fun i ↦ (hab i).le) : Set (EuclideanSpace ℝ (Fin n))) := by
  refine Subset.antisymm ((IsClosed.closure_subset_iff
      (boxDomain a b (fun i ↦ (hab i).le)).isCompact.isClosed).2 interior_subset) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let mid : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (a i + b i) / 2
  have hmid_mem : ∀ i, mid i ∈ Set.Ioo (a i) (b i) := fun i ↦ by
    dsimp only [mid, WithLp.ofLp_toLp]
    exact ⟨by linarith [hab i], by linarith [hab i]⟩
  let D := dist x mid + 1
  have hD : 0 < D := by positivity
  let t : ℝ := min (1 / 2) (ε / (2 * D))
  have htpos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let y : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • mid
  have hy_open : {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ∈ Set.Ioo (a i) (b i)} ⊆
      interior (boxDomain a b (fun i ↦ (hab i).le) : Set (EuclideanSpace ℝ (Fin n))) := by
    refine interior_maximal (fun z hz i ↦ Set.Ioo_subset_Icc_self (hz i)) ?_
    let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toHomeomorph
    have heq : {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ∈ Set.Ioo (a i) (b i)} =
        e ⁻¹' Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i) := by
      ext z; simp [e, Set.mem_pi]
    rw [heq]
    exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage e.continuous
  refine ⟨y, hy_open fun i ↦ ?_, ?_⟩
  · have hxi := (mem_boxDomain a b (fun i ↦ (hab i).le) x).1 hx i
    have hmi := hmid_mem i
    have hyi : y i = (1 - t) * x i + t * mid i := by simp [y]
    rw [hyi]
    constructor <;> nlinarith [hxi.1, hxi.2, hmi.1, hmi.2, htpos, ht1]
  · have hdiff : x - y = t • (x - mid) := by
      simp only [y, sub_smul, one_smul, smul_sub]
      abel
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg htpos.le, ← dist_eq_norm]
    have hle : t * dist x mid ≤ (ε / (2 * D)) * D := by
      gcongr
      · exact min_le_right _ _
      · dsimp only [D]; linarith
    have hlt : (ε / (2 * D)) * D < ε := by
      have hDne : D ≠ 0 := hD.ne'
      field_simp
      linarith
    exact hle.trans_lt hlt

/-- Unit cube $[0, 1]^n \subseteq \mathbb{R}^n$ as a `EuclideanDomain n`. -/
@[expose] def unitBoxDomain (n : ℕ) : EuclideanDomain n :=
  boxDomain 0 1 (fun _ ↦ zero_le_one)

/-- Membership characterization for `unitBoxDomain`. -/
@[simp]
theorem mem_unitBoxDomain {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ unitBoxDomain n ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Singleton state domain `{0} ⊆ ℝ` as a `EuclideanDomain 1`. -/
@[expose] def singletonZeroDomain : EuclideanDomain 1 where
  carrier := {0}
  isCompact' := isCompact_singleton
  nonempty' := ⟨0, rfl⟩

/-- Null-volume counterexample on $X = \{0\} \subseteq \mathbb{R}$ and $U = [0, 1]$: distinct
constant policies `0` and `1` satisfy `μ₀ ≠ μ₁` while `hilbertSobolevDist μ₀ μ₁ = 0`. -/
theorem exists_ne_hilbertSobolevDist_eq_zero_singleton :
    ∃ μ₀ μ₁ : LipPolicy singletonZeroDomain (unitBoxDomain 1),
      μ₀ ≠ μ₁ ∧ hilbertSobolevDist μ₀ μ₁ = 0 := by
  let u₀ : ↥(unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))) :=
    ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let u₁ : ↥(unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))) :=
    ⟨WithLp.toLp 2 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  let μ₀ : LipPolicy singletonZeroDomain (unitBoxDomain 1) := constPolicy singletonZeroDomain u₀
  let μ₁ : LipPolicy singletonZeroDomain (unitBoxDomain 1) := constPolicy singletonZeroDomain u₁
  refine ⟨μ₀, μ₁, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun μ : LipPolicy singletonZeroDomain (unitBoxDomain 1) ↦
      (μ ⟨0, Set.mem_singleton 0⟩).1 0) h
    simp only [μ₀, μ₁, constPolicy_apply, u₀, u₁, WithLp.ofLp_zero, Pi.zero_apply,
      WithLp.ofLp_toLp, Pi.one_apply, zero_ne_one] at h0
  · have hvol : (volume.restrict (singletonZeroDomain : Set (EuclideanSpace ℝ (Fin 1)))) = 0 := by
      rw [Measure.restrict_eq_zero]
      change volume ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) = 0
      simp
    rw [hilbertSobolevDist_eq_sqrt_integral, hvol]
    simp

/-- `hilbertSobolevDist` does not satisfy definiteness (`d(μ, ν) = 0 → μ = ν`) on arbitrary
`EuclideanDomain`s (in particular on $X = \{0\}$). -/
theorem not_metricSpace_hilbertSobolevDist_singleton :
    ¬ ∃ m : MetricSpace (LipPolicy singletonZeroDomain (unitBoxDomain 1)),
      ∀ μ ν, @dist _ m.toDist μ ν = hilbertSobolevDist μ ν := by
  rintro ⟨m, hm⟩
  obtain ⟨μ₀, μ₁, hne, h0⟩ := exists_ne_hilbertSobolevDist_eq_zero_singleton
  exact hne (@eq_of_dist_eq_zero _ m μ₀ μ₁ (by rw [hm, h0]))

end HilbertSobolevSection

end Papers.arxiv_2206_09085

end
