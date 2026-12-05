module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Ferber, Taoan Huang, Daochen Zha,
   Martin Schubert, Benoit Steiner, Bistra Dilkina, Yuandong Tian, "SurCo: Learning Linear
   Surrogates For Combinatorial Nonlinear Optimization Problems", arXiv:2210.12547 (v1),
   https://arxiv.org/abs/2210.12547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12547.ConnectedComponentsLipschitz
public import Papers.arxiv_2210_12547.CoveringComplexity
public import Papers.arxiv_2210_12547.Formulation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formalization Notes Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module provides compiling Euclidean-space counterexamples documenting the mathematical
errata in Ferber et al., *SurCo: Learning Linear Surrogates For Combinatorial Nonlinear
Optimization Problems* (`arXiv:2210.12547v1`), together with concrete intended-domain witnesses
for the vertex limitation remark of Section 3.1 and the sample-complexity bounds of Section 4.1,
proved under standard Lean axioms.

## Main declarations

- `twoDimLiteralMinObj`, `xStarMin`, `twoDimExample_origin_isCombinatorialOptSolution`,
  `twoDimExample_min_zero_lipschitz`: counterexample showing that under literal minimization of
  `f(x; y) = (x₀ cos y + x₁ sin y)²` on `twoDimExampleFeasible`, the origin `(0, 0)` is optimal
  for every `y` (and the unique minimizer on `(0, π / 2)` of both `f(·; y)` and the linear
  surrogate `twoDimExampleSurrogate y`), making `x*(y) = 0` `0`-Lipschitz rather than
  infinite-Lipschitz.
- `unitSegment1D`, `φStep`, `componentInterDist_image_φStep`, `exitSupStep_eq_one`: compact 1D
  counterexample satisfying `d_min = 1 > 0` and `κ(φ(Y)) = 2 > 1 = κ(Y)` whose exit supremum
  along the straight path `γ(t) = t` equals `t₀ = 1`, refuting `t₀ < 1`.
- `γSqrt`, `continuousOn_γSqrt`, `not_locallyLipschitz_γSqrt_at_zero`: continuous curve
  `γ(t) = √t` into `unitSegment1D` that fails local Lipschitz continuity at `t₀ = 0`.
- `topologistSineCurve`, `isCompact_topologistSineCurve`, `isConnected_topologistSineCurve`,
  `card_connectedComponents_topologistSineCurve`, `not_joinedIn_topologistSineCurve`: compact
  connected subset of `ℝ²` (`κ(Y) = 1`, finite volume) whose single connected component is not
  path-connected.
- `pInt`, `interiorQuadCost`, `pInt_unique_minimizer_interiorQuadCost`,
  `pInt_notMem_extremePoints_twoDimExampleFeasible`, `no_unique_linearSurrogate_for_pInt`:
  interior nonlinear optimum witness illustrating the Section 3.1 vertex limitation of linear
  surrogates.
- `unitSquare2D`, `volume_unitSquare2D`, `unitSquareGrid4`,
  `unitSquare2D_joint_covering_nonvacuity`: joint intended-domain instantiation of both Section
  4.1 covering-complexity bounds with strictly positive lower bound `N₀(ε) > 0`.

## Source correspondence

- Section 3.1 (`03_methodology.tex:44`, Vertex Limitation of Linear Surrogates):
  `pInt`, `interiorQuadCost`, `pInt_unique_minimizer_interiorQuadCost`,
  `pInt_notMem_extremePoints_twoDimExampleFeasible`, `no_unique_linearSurrogate_for_pInt`.
- Section 4.1 (`04_theoretical_understandings.tex:30-43`, Covering Sample Complexity):
  `unitSquare2D`, `volume_unitSquare2D`, `unitSquareGrid4`,
  `unitSquare2D_joint_covering_nonvacuity`.
- Section 4.2 (`04_theoretical_understandings.tex:106` vs. `02_problem.tex:22-23`):
  `twoDimLiteralMinObj`, `xStarMin`, `twoDimExample_origin_isCombinatorialOptSolution`,
  `twoDimExample_min_zero_lipschitz`.
- Appendix A (`00_main.tex:330-338`, Proof of Theorem ):
  `unitSegment1D`, `φStep`, `exitSupStep_eq_one`, `γSqrt`, `not_locallyLipschitz_γSqrt_at_zero`,
  `topologistSineCurve`, `not_joinedIn_topologistSineCurve`.

## Formalization Notes

See `README.md#formalization-notes` for full details on:
1. Literal minimization vs. intended maximization in the Section 4.2 concrete 2D example
   (`04_theoretical_understandings.tex:106`).
2. Path-connectivity, strict inequality `t₀ < 1`, and local Lipschitz sub-claims in the Appendix A
   proof (`00_main.tex:330-338`).
-/

public section

namespace Papers.arxiv_2210_12547

open MeasureTheory Metric Set
open scoped NNReal ENNReal InnerProductSpace

section TwoDimMinimizationCounterexample

/-- Explicit quadratic objective `f(x; y) = (x₀ cos y + x₁ sin y)²` on `ℝ²` evaluated under
minimization. -/
noncomputable def twoDimLiteralMinObj (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : ℝ :=
  (x 0 * Real.cos y + x 1 * Real.sin y) ^ 2

@[simp]
lemma twoDimLiteralMinObj_apply (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    twoDimLiteralMinObj x y = (x 0 * Real.cos y + x 1 * Real.sin y) ^ 2 := by
  unfold twoDimLiteralMinObj; rfl

/-- `twoDimLiteralMinObj x y` equals the squared inner product
`⟪twoDimExampleSurrogate y, x⟫_ℝ ^ 2`. -/
lemma twoDimLiteralMinObj_eq_inner_sq (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    twoDimLiteralMinObj x y = ⟪twoDimExampleSurrogate y, x⟫_ℝ ^ 2 := by
  rw [twoDimLiteralMinObj_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Constant zero solution map `x*(y) = (0, 0)` for the 2D example under minimization. -/
def xStarMin : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0

@[simp]
lemma xStarMin_apply (y : ℝ) : xStarMin y = 0 := by
  unfold xStarMin; rfl

/-- Origin membership in `twoDimExampleFeasible`. -/
lemma zero_mem_twoDimExampleFeasible : (0 : EuclideanSpace ℝ (Fin 2)) ∈ twoDimExampleFeasible := by
  rw [mem_twoDimExampleFeasible_iff]; simp

/-- Counterexample for the 2D simplex-quadratic problem under minimization:
`(0, 0)` is a global minimizer of `f(x; y) = (x₀ cos y + x₁ sin y)²` on `twoDimExampleFeasible`
for every `y ∈ twoDimExampleDomain` and a linear surrogate minimizer of `twoDimExampleSurrogate y`
for every `y ∈ [0, π / 2]`; moreover, on `(0, π / 2)`, `(0, 0)` is the unique minimizer of both
`f(·; y)` and `⟪twoDimExampleSurrogate y, ·⟫_ℝ` over `twoDimExampleFeasible`. -/
theorem twoDimExample_origin_isCombinatorialOptSolution :
    (∀ y ∈ twoDimExampleDomain,
      IsCombinatorialOptSolution (fun _ ↦ twoDimExampleFeasible) twoDimLiteralMinObj y 0) ∧
    (∀ y ∈ Set.Icc 0 (Real.pi / 2),
      IsLinearSurrogateMinimizer twoDimExampleFeasible (twoDimExampleSurrogate y) 0) ∧
    (∀ y ∈ Set.Ioo 0 (Real.pi / 2),
      (∀ x ∈ twoDimExampleFeasible, twoDimLiteralMinObj x y = 0 → x = 0) ∧
      (∀ x ∈ twoDimExampleFeasible,
        IsLinearSurrogateMinimizer twoDimExampleFeasible
          (twoDimExampleSurrogate y) x → x = 0)) := by
  refine ⟨fun y _ ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [isCombinatorialOptSolution_def]
    exact ⟨zero_mem_twoDimExampleFeasible, fun x' _ ↦ by simp [sq_nonneg]⟩
  · have hcos : 0 ≤ Real.cos y :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
    have hsin : 0 ≤ Real.sin y :=
      Real.sin_nonneg_of_mem_Icc ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
    rw [isLinearSurrogateMinimizer_iff]
    refine ⟨zero_mem_twoDimExampleFeasible, fun x' hx' ↦ ?_⟩
    obtain ⟨hx0, hx1, _⟩ := (mem_twoDimExampleFeasible_iff x').mp hx'
    rw [inner_zero_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, star_trivial,
      twoDimExampleSurrogate_apply_zero, twoDimExampleSurrogate_apply_one]
    positivity
  · have hcos : 0 < Real.cos y :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
    have hsin : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])
    have hzero_of_lin : ∀ x ∈ twoDimExampleFeasible,
        x 0 * Real.cos y + x 1 * Real.sin y ≤ 0 → x = 0 := by
      intro x hx hle
      obtain ⟨hx0, hx1, _⟩ := (mem_twoDimExampleFeasible_iff x).mp hx
      have ht0 : 0 ≤ x 0 * Real.cos y := mul_nonneg hx0 hcos.le
      have ht1 : 0 ≤ x 1 * Real.sin y := mul_nonneg hx1 hsin.le
      have hx0_z : x 0 = 0 := (mul_eq_zero.mp (by linarith : x 0 * Real.cos y = 0)).resolve_right
        hcos.ne'
      have hx1_z : x 1 = 0 := (mul_eq_zero.mp (by linarith : x 1 * Real.sin y = 0)).resolve_right
        hsin.ne'
      ext i; fin_cases i <;> simp [hx0_z, hx1_z]
    refine ⟨fun x hx hsq ↦ hzero_of_lin x hx (sq_eq_zero_iff.mp hsq).le, fun x hx hmin ↦ ?_⟩
    have hle0 : ⟪twoDimExampleSurrogate y, x⟫_ℝ ≤ 0 := by
      simpa using
        ((isLinearSurrogateMinimizer_iff _ _ _).mp hmin).2 0 zero_mem_twoDimExampleFeasible
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hle0
    simp only [dotProduct, Fin.sum_univ_two, star_trivial,
      twoDimExampleSurrogate_apply_zero, twoDimExampleSurrogate_apply_one] at hle0
    exact hzero_of_lin x hx (by linarith)

/-- Under literal minimization, the optimal solution mapping `xStarMin = 0` is `0`-Lipschitz on
`twoDimExampleDomain` and therefore does not have infinite Lipschitz constant. -/
theorem twoDimExample_min_zero_lipschitz :
    LipschitzOnWith 0 xStarMin twoDimExampleDomain ∧
    ¬ HasInfiniteLipschitzOn xStarMin twoDimExampleDomain := by
  refine ⟨lipschitzOnWith_iff_dist_le_mul.mpr fun _ _ _ _ ↦ by simp, fun hinf ↦ ?_⟩
  obtain ⟨y₁, _, y₂, _, hlt⟩ := (hasInfiniteLipschitzOn_iff_forall_real _ _).mp hinf 0
  simp at hlt

end TwoDimMinimizationCounterexample

section AppendixACounterexamples

private lemma card_connectedComponents_eq_one_of_isConnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsConnected S) :
    ENat.card (ConnectedComponents S) = 1 := by
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
  let c₀ : ConnectedComponents S := ConnectedComponents.mk ⟨hS.nonempty.some, hS.nonempty.some_mem⟩
  have hbij : Function.Bijective (fun _ : Unit ↦ c₀) :=
    ⟨fun _ _ _ ↦ rfl, fun c ↦ ⟨(), Subsingleton.elim c₀ c⟩⟩
  rw [← ENat.card_congr (Equiv.ofBijective _ hbij)]
  simp

/-- Compact convex 1D unit segment `Y = [0, 1] ⊆ EuclideanSpace ℝ (Fin 1)`. -/
def unitSegment1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {z | z 0 ∈ Set.Icc (0 : ℝ) 1}

@[simp]
lemma mem_unitSegment1D_iff (z : EuclideanSpace ℝ (Fin 1)) :
    z ∈ unitSegment1D ↔ 0 ≤ z 0 ∧ z 0 ≤ 1 := Iff.rfl

/-- Unit vector `(1) ∈ EuclideanSpace ℝ (Fin 1)`. -/
def e1Fin1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

@[simp]
lemma e1Fin1_apply_zero : e1Fin1 0 = 1 := by unfold e1Fin1; rfl

/-- `unitSegment1D` is compact, convex, connected (`κ(Y) = 1`), and has unit volume. -/
theorem isCompact_unitSegment1D :
    IsCompact unitSegment1D ∧
    Convex ℝ unitSegment1D ∧
    ENat.card (ConnectedComponents unitSegment1D) = 1 ∧
    MeasureTheory.volume unitSegment1D = 1 := by
  have himg : unitSegment1D = (WithLp.toLp 2) '' Set.Icc (0 : Fin 1 → ℝ) 1 := by
    ext z
    simp only [mem_unitSegment1D_iff, Set.mem_image, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one,
      Pi.zero_apply, Pi.one_apply]
    exact ⟨fun h ↦ ⟨z.ofLp, h, rfl⟩, fun ⟨x, hx, hzx⟩ ↦ hzx ▸ hx⟩
  have hcomp : IsCompact unitSegment1D := by
    rw [himg]; exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  have hconv : Convex ℝ unitSegment1D := by
    intro x hx y hy a b ha hb hab
    simp only [mem_unitSegment1D_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hconn : IsConnected unitSegment1D := hconv.isConnected ⟨0, by simp⟩
  have hmeas : MeasurableSet unitSegment1D := hcomp.isClosed.measurableSet
  have hvol : MeasureTheory.volume unitSegment1D = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage hmeas.nullMeasurableSet]
    have hpre : WithLp.toLp 2 ⁻¹' unitSegment1D = Set.Icc (0 : Fin 1 → ℝ) 1 := by
      ext x; simp [unitSegment1D, Pi.le_def]
    rw [hpre, Real.volume_Icc_pi]; simp
  exact ⟨hcomp, hconv, card_connectedComponents_eq_one_of_isConnected hconn, hvol⟩

/-- Discontinuous step map `φStep : ℝ¹ → ℝ¹` sending `z` with `z₀ < 1` to `0` and `z₀ ≥ 1` to
`e1Fin1`. -/
noncomputable def φStep (z : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := by
  classical exact if z 0 < 1 then 0 else e1Fin1

/-- Value of `φStep` when `z 0 < 1`. -/
lemma φStep_of_lt {z : EuclideanSpace ℝ (Fin 1)} (hz : z 0 < 1) : φStep z = 0 := by
  unfold φStep; split_ifs with h
  · rfl
  · exact absurd hz h

/-- Value of `φStep` when `1 ≤ z 0`. -/
lemma φStep_of_ge {z : EuclideanSpace ℝ (Fin 1)} (hz : 1 ≤ z 0) : φStep z = e1Fin1 := by
  unfold φStep; split_ifs with h
  · exact absurd hz (not_le.mpr h)
  · rfl

/-- The image of `unitSegment1D` under `φStep` is `{0, e1Fin1}`, with `d_min = 1` and two
connected components (`κ(φStep(Y)) = 2 > 1`). -/
theorem componentInterDist_image_φStep :
    φStep '' unitSegment1D = {0, e1Fin1} ∧
    componentInterDist (φStep '' unitSegment1D) = 1 ∧
    1 < numConnectedComponents (φStep '' unitSegment1D) ∧
    ENat.card (ConnectedComponents (φStep '' unitSegment1D)) = 2 := by
  have himg : φStep '' unitSegment1D = {0, e1Fin1} := by
    ext w
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, _, rfl⟩
      by_cases hz : z 0 < 1
      · exact Or.inl (φStep_of_lt hz)
      · exact Or.inr (φStep_of_ge (not_lt.mp hz))
    · rintro (rfl | rfl)
      · exact ⟨0, by simp, φStep_of_lt (by simp)⟩
      · exact ⟨e1Fin1, by simp, φStep_of_ge (by simp)⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ φStep '' unitSegment1D := by rw [himg]; simp
  have h1_mem : e1Fin1 ∈ φStep '' unitSegment1D := by rw [himg]; simp
  have hne01 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ e1Fin1 := by
    intro h; have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h; simp at hc
  have hint : φStep '' unitSegment1D ⊆ WithLp.ofLp ⁻¹' intPoints (Fin 1) := by
    intro w hw; rw [himg] at hw
    rcases hw with rfl | rfl <;> rw [Set.mem_preimage, mem_intPoints_iff] <;>
      intro j <;> fin_cases j
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  obtain ⟨hge1, hgt1_cc⟩ :=
    one_le_componentInterDist_of_subset_intPoints hint h0_mem h1_mem hne01
  have hdist01 : dist (0 : EuclideanSpace ℝ (Fin 1)) e1Fin1 = 1 := by
    rw [dist_zero_left, EuclideanSpace.norm_eq]; simp
  let u0 : φStep '' unitSegment1D := ⟨0, h0_mem⟩
  let u1 : φStep '' unitSegment1D := ⟨e1Fin1, h1_mem⟩
  have hclopen_u0 : IsClopen ({u0} : Set (φStep '' unitSegment1D)) := by
    refine ⟨isClosed_singleton, Metric.isOpen_singleton_iff.mpr ⟨1 / 2, by norm_num, fun v hv ↦ ?_⟩⟩
    rcases (himg ▸ v.2 : v.1 ∈ ({0, e1Fin1} : Set _)) with hv0 | hv1
    · exact Subtype.ext hv0
    · exfalso
      have hd : dist v u0 = 1 := by change dist v.1 0 = 1; rw [hv1, dist_comm, hdist01]
      linarith [hv]
  have hcc_ne : (ConnectedComponents.mk u0 : ConnectedComponents (φStep '' unitSegment1D)) ≠
      ConnectedComponents.mk u1 := fun heq ↦
    hne01 (congrArg Subtype.val (Set.mem_singleton_iff.mp
      (hclopen_u0.connectedComponent_subset (Set.mem_singleton u0)
        (ConnectedComponents.coe_eq_coe'.mp heq.symm)))).symm
  have hle1 : componentInterDist (φStep '' unitSegment1D) ≤ 1 := by
    simpa [u0, u1, hdist01] using componentInterDist_le_dist hcc_ne
  let f : Bool → ConnectedComponents (φStep '' unitSegment1D) :=
    fun b ↦ if b then ConnectedComponents.mk u1 else ConnectedComponents.mk u0
  have hbij : Function.Bijective f := by
    refine ⟨fun b₁ b₂ hb ↦ ?_, fun c ↦ ?_⟩
    · cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hcc_ne (by simpa [f] using hb)) |
        exact False.elim (hcc_ne (by simpa [f] using hb.symm))
    · obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe c
      rcases (himg ▸ v.2 : v.1 ∈ ({0, e1Fin1} : Set _)) with hv0 | hv1
      · exact ⟨false, congrArg ConnectedComponents.mk (Subtype.ext hv0.symm)⟩
      · exact ⟨true, congrArg ConnectedComponents.mk (Subtype.ext hv1.symm)⟩
  have hcard2 : ENat.card (ConnectedComponents (φStep '' unitSegment1D)) = 2 := by
    rw [← ENat.card_congr (Equiv.ofBijective f hbij)]; simp
  exact ⟨himg, le_antisymm hle1 hge1, hgt1_cc, hcard2⟩

/-- Straight-line path `γ(t) = (t)` in `EuclideanSpace ℝ (Fin 1)` joining `0` and `e1Fin1`. -/
def gammaLin (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]

@[simp]
lemma gammaLin_apply_zero (t : ℝ) : gammaLin t 0 = t := by unfold gammaLin; rfl

/-- Counterexample showing that the exit supremum can reach `1`: along `gammaLin` in
`unitSegment1D`, `sup {t ∈ [0, 1] | φStep (gammaLin t) = 0}` equals `1`. -/
theorem exitSupStep_eq_one :
    ContinuousOn gammaLin (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, gammaLin t ∈ unitSegment1D) ∧
    φStep (gammaLin 0) = 0 ∧
    φStep (gammaLin 1) = e1Fin1 ∧
    sSup {t ∈ Set.Icc (0 : ℝ) 1 | φStep (gammaLin t) = 0} = 1 ∧
    ¬ (sSup {t ∈ Set.Icc (0 : ℝ) 1 | φStep (gammaLin t) = 0} < 1) := by
  have hfun : gammaLin = fun t : ℝ ↦ t • e1Fin1 := by ext t i; fin_cases i; simp
  have hcont : ContinuousOn gammaLin (Set.Icc 0 1) := by
    rw [hfun]; exact (continuous_id.smul continuous_const).continuousOn
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | φStep (gammaLin t) = 0}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, φStep_of_lt (by simp)⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hsup_le : sSup A ≤ 1 := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have hge_one : 1 ≤ sSup A := by
    by_contra hlt; push Not at hlt
    have hmax : max (sSup A) 0 < 1 := max_lt hlt zero_lt_one
    have h0le : 0 ≤ max (sSup A) 0 := le_max_right _ _
    have h1 : sSup A ≤ max (sSup A) 0 := le_max_left _ _
    have hm_lt1 : (max (sSup A) 0 + 1) / 2 < 1 := by linarith
    have hmA : (max (sSup A) 0 + 1) / 2 ∈ A :=
      ⟨⟨by linarith, hm_lt1.le⟩, φStep_of_lt (by simpa using hm_lt1)⟩
    have hm_le : (max (sSup A) 0 + 1) / 2 ≤ sSup A := le_csSup hA_bdd hmA
    linarith
  have hsup_eq : sSup A = 1 := le_antisymm hsup_le hge_one
  exact ⟨hcont, fun _ ht ↦ ht, φStep_of_lt (by simp), φStep_of_ge (by simp), hsup_eq,
    by rw [hsup_eq]; exact lt_irrefl 1⟩

/-- Non-locally-Lipschitz continuous curve `γSqrt(t) = (√t)` into `unitSegment1D`. -/
noncomputable def γSqrt (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![√t]

@[simp]
lemma γSqrt_apply_zero (t : ℝ) : γSqrt t 0 = √t := by unfold γSqrt; rfl

/-- `γSqrt` is continuous on `[0, 1]` and maps `[0, 1]` into `unitSegment1D`. -/
theorem continuousOn_γSqrt :
    ContinuousOn γSqrt (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γSqrt t ∈ unitSegment1D) := by
  have hfun : γSqrt = fun t : ℝ ↦ √t • e1Fin1 := by ext t i; fin_cases i; simp
  refine ⟨by rw [hfun]; exact (Real.continuous_sqrt.smul continuous_const).continuousOn, ?_⟩
  intro t ht; simp [Real.sqrt_nonneg t, Real.sqrt_le_one.mpr ht.2]

/-- Counterexample showing that a continuous curve on `[0, 1]` need not be locally Lipschitz at
`t₀ ∈ [0, 1)`: `γSqrt` fails local Lipschitz continuity at `t₀ = 0`. -/
theorem not_locallyLipschitz_γSqrt_at_zero :
    ¬ ∃ (C δ : ℝ), 0 < δ ∧
      ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ t'' ∈ Set.Icc (0 : ℝ) 1,
        |t' - 0| ≤ δ → |t'' - 0| ≤ δ →
        ‖γSqrt t' - γSqrt t''‖ ≤ C * |t' - t''| := by
  rintro ⟨C, δ, hδ, hlip⟩
  let M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  have hC_le_M : C ≤ M := by linarith [le_max_left C 0]
  let t' : ℝ := min δ (min 1 (1 / (4 * M ^ 2)))
  have ht'_pos : 0 < t' := lt_min hδ (lt_min zero_lt_one (by positivity))
  have ht'_le_δ : t' ≤ δ := min_le_left _ _
  have ht'_le_one : t' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht'_le_inv : t' ≤ 1 / (4 * M ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hbound := hlip t' ⟨ht'_pos.le, ht'_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
    (by rwa [sub_zero, abs_of_pos ht'_pos]) (by simp [hδ.le])
  have hsqrt_le : √t' ≤ ‖γSqrt t' - γSqrt 0‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t')] using
      PiLp.norm_apply_le (γSqrt t' - γSqrt 0) 0
  rw [sub_zero, abs_of_pos ht'_pos] at hbound
  have h1 : √t' ≤ M * t' :=
    hsqrt_le.trans (hbound.trans (mul_le_mul_of_nonneg_right hC_le_M ht'_pos.le))
  have h2 : √t' * 1 ≤ √t' * (M * √t') := by
    calc √t' * 1 = √t' := mul_one _
      _ ≤ M * t' := h1
      _ = M * (√t' * √t') := by rw [Real.mul_self_sqrt ht'_pos.le]
      _ = √t' * (M * √t') := by ring
  have h3 : 1 ≤ M * √t' := le_of_mul_le_mul_left h2 (Real.sqrt_pos.mpr ht'_pos)
  have h5 : (M * √t') ^ 2 = M ^ 2 * t' := by rw [mul_pow, Real.sq_sqrt ht'_pos.le]
  have h6 : M ^ 2 * t' ≤ 1 / 4 := by
    calc M ^ 2 * t' ≤ M ^ 2 * (1 / (4 * M ^ 2)) :=
          mul_le_mul_of_nonneg_left ht'_le_inv (sq_nonneg M)
      _ = 1 / 4 := by have : M ^ 2 ≠ 0 := pow_ne_zero 2 hM_pos.ne'; field_simp
  nlinarith

/-- Vertical limit segment `{0} × [-1, 1]` of the closed topologist's sine curve in `ℝ²`. -/
def topologistSineSegment : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 = 0 ∧ z 1 ∈ Set.Icc (-1 : ℝ) 1}

@[simp]
lemma mem_topologistSineSegment_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ topologistSineSegment ↔ z 0 = 0 ∧ -1 ≤ z 1 ∧ z 1 ≤ 1 := Iff.rfl

/-- Oscillating graph `{(x, sin(1 / x)) : x ∈ (0, 1]}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def topologistSineGraph : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun x : ℝ ↦ WithLp.toLp 2 ![x, Real.sin (1 / x)]) '' Set.Ioc 0 1

@[simp]
lemma mem_topologistSineGraph_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ topologistSineGraph ↔
      ∃ x : ℝ, (0 < x ∧ x ≤ 1) ∧ WithLp.toLp 2 ![x, Real.sin x⁻¹] = z := by
  simp only [topologistSineGraph, Set.mem_image, Set.mem_Ioc, one_div]

/-- Closed topologist's sine curve in `EuclideanSpace ℝ (Fin 2)`: compact connected subset whose
single connected component is not path-connected. -/
noncomputable def topologistSineCurve : Set (EuclideanSpace ℝ (Fin 2)) :=
  topologistSineSegment ∪ topologistSineGraph

/-- Unfolding lemma for `topologistSineCurve`. -/
lemma topologistSineCurve_def :
    topologistSineCurve = topologistSineSegment ∪ topologistSineGraph := by
  unfold topologistSineCurve; rfl

@[simp]
lemma mem_topologistSineCurve_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ topologistSineCurve ↔ z ∈ topologistSineSegment ∨ z ∈ topologistSineGraph :=
  Iff.rfl

/-- Right endpoint `(1, sin 1)` of `topologistSineCurve`. -/
noncomputable def topologistSineEndpoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, Real.sin 1]

@[simp]
lemma topologistSineEndpoint_apply_zero : topologistSineEndpoint 0 = 1 := by
  unfold topologistSineEndpoint; rfl

@[simp]
lemma topologistSineEndpoint_apply_one : topologistSineEndpoint 1 = Real.sin 1 := by
  unfold topologistSineEndpoint; rfl

private lemma coords_mem_of_mem_topologistSineCurve {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ topologistSineCurve) :
    z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hz with ⟨hz0, hz1⟩ | ⟨x, hx, rfl⟩
  · exact ⟨⟨by linarith, by linarith⟩, hz1⟩
  · exact ⟨⟨hx.1.le, hx.2⟩, ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩⟩

/-- `topologistSineCurve` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_topologistSineCurve : IsCompact topologistSineCurve := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  have hbdd : Bornology.IsBounded topologistSineCurve := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      fun z hz ↦ ?_
    obtain ⟨hz0, hz1⟩ := coords_mem_of_mem_topologistSineCurve hz
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hsq : z 0 ^ 2 + z 1 ^ 2 ≤ 2 ^ 2 := by nlinarith [hz0.1, hz0.2, hz1.1, hz1.2]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
  refine ⟨closure_subset_iff_isClosed.mp fun x hx ↦ ?_, hbdd⟩
  let box : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | (0 ≤ w 0 ∧ w 0 ≤ 1) ∧ (-1 ≤ w 1 ∧ w 1 ≤ 1)}
  have hc0 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hbox_closed : IsClosed box :=
    ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const))
  have hx_box : x ∈ box :=
    closure_minimal (fun z hz ↦ coords_mem_of_mem_topologistSineCurve hz) hbox_closed hx
  by_cases hx0 : x 0 = 0
  · exact Or.inl ⟨hx0, hx_box.2⟩
  · right
    have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx_box.1.1 (Ne.symm hx0)
    have hx1_eq : x 1 = Real.sin (1 / x 0) := by
      by_contra hne
      let η : ℝ := |x 1 - Real.sin (1 / x 0)| / 2
      have hη_pos : 0 < η := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      have hcont_sin : ContinuousAt (fun t : ℝ ↦ Real.sin (1 / t)) (x 0) :=
        Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx0)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_sin η hη_pos
      let ε : ℝ := min (x 0 / 2) (min δ₁ η)
      have hε_pos : 0 < ε := lt_min (half_pos hx0_pos) (lt_min hδ₁_pos hη_pos)
      obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε_pos
      rw [dist_eq_norm] at hdist
      have hz0_diff : |x 0 - z 0| < ε :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 0) hdist
      have hz1_diff : |x 1 - z 1| < η :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 1)
          (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
      have hz0_pos : 0 < z 0 := by
        have h1 := (abs_lt.mp (lt_of_lt_of_le hz0_diff (min_le_left _ _))).2; linarith
      obtain ⟨t, _, rfl⟩ : z ∈ topologistSineGraph := by
        rcases hz with ⟨hz0_eq, _⟩ | hzg; · linarith
        · exact hzg
      have ht_δ₁ : dist t (x 0) < δ₁ := by
        rw [Real.dist_eq, abs_sub_comm]
        exact lt_of_lt_of_le hz0_diff ((min_le_right _ _).trans (min_le_left _ _))
      have hsin_diff : |Real.sin (1 / t) - Real.sin (1 / x 0)| < η := by
        simpa [Real.dist_eq] using hδ₁ ht_δ₁
      have htri := abs_sub_le (x 1) (Real.sin (1 / t)) (Real.sin (1 / x 0))
      have hz1_val : (WithLp.toLp 2 ![t, Real.sin (1 / t)] : EuclideanSpace ℝ (Fin 2)) 1 =
          Real.sin (1 / t) := rfl
      rw [hz1_val] at hz1_diff
      have h2η : |x 1 - Real.sin (1 / x 0)| = 2 * η := by dsimp [η]; ring
      linarith
    refine ⟨x 0, ⟨hx0_pos, hx_box.1.2⟩, ?_⟩
    ext i; fin_cases i
    · rfl
    · exact hx1_eq.symm

/-- `topologistSineCurve` is connected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isConnected_topologistSineCurve : IsConnected topologistSineCurve := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x, Real.sin (1 / x)]
  have hg_eq : g = fun x : ℝ ↦ x • twoDimExampleE1 + Real.sin (1 / x) • twoDimExampleE2 := by
    ext x i; fin_cases i <;> simp [g]
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) := by
    rw [hg_eq]
    have hdiv : ContinuousOn (fun x : ℝ ↦ 1 / x) (Set.Ioc 0 1) :=
      continuousOn_const.div continuousOn_id fun x hx ↦ hx.1.ne'
    exact (continuousOn_id.smul continuousOn_const).add
      ((Real.continuous_sin.comp_continuousOn hdiv).smul continuousOn_const)
  have hgraph_conn : IsConnected topologistSineGraph :=
    (isConnected_Ioc zero_lt_one).image g hg_cont
  refine hgraph_conn.subset_closure Set.subset_union_right ?_
  rintro z (⟨hz0, hz1⟩ | hzg)
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let θ : ℝ := Real.arcsin (z 1)
    have hθ_sin : Real.sin θ = z 1 := Real.sin_arcsin hz1.1 hz1.2
    have hθ_bounds : -(Real.pi / 2) ≤ θ ∧ θ ≤ Real.pi / 2 := Real.arcsin_mem_Icc (z 1)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    let denom : ℝ := θ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hdenom_gt : max 1 ((k : ℝ) + 1) < denom := by
      rw [max_lt_iff]
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [denom]; push_cast
      constructor <;> nlinarith [hθ_bounds.1]
    have hdenom_pos : 0 < denom :=
      lt_of_le_of_lt zero_le_one (lt_of_le_of_lt (le_max_left _ _) hdenom_gt)
    let x : ℝ := 1 / denom
    have hx_pos : 0 < x := one_div_pos.mpr hdenom_pos
    have hx_le1 : x ≤ 1 := by
      rw [one_div_le hdenom_pos zero_lt_one, div_one]
      exact (le_max_left 1 ((k : ℝ) + 1)).trans hdenom_gt.le
    have hx_lt_ε : x < ε := by
      have h1 : 1 / ε < denom :=
        hk.trans (lt_of_lt_of_le (by linarith) ((le_max_right 1 _).trans hdenom_gt.le))
      exact (one_div_lt hdenom_pos hε).mpr h1
    have hsin_x : Real.sin (1 / x) = z 1 := by
      rw [one_div_one_div denom, Real.sin_add_nat_mul_two_pi θ (k + 1), hθ_sin]
    refine ⟨g x, ⟨x, ⟨hx_pos, hx_le1⟩, rfl⟩, ?_⟩
    have hdiff : z - g x = (-x) • twoDimExampleE1 := by
      ext i; fin_cases i
      · simp [g, hz0]
      · dsimp
        simp only [twoDimExampleE1_apply_one, mul_zero]
        have hgy : g x 1 = Real.sin (1 / x) := rfl
        rw [hgy, hsin_x, sub_self]
    have he1_norm : ‖twoDimExampleE1‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [dist_eq_norm, hdiff, norm_smul, he1_norm, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos hx_pos]
    exact hx_lt_ε
  · exact subset_closure hzg

/-- `topologistSineCurve` has a single connected component (`κ(Y) = 1`) and finite volume. -/
theorem card_connectedComponents_topologistSineCurve :
    ENat.card (ConnectedComponents topologistSineCurve) = 1 ∧
    MeasureTheory.volume topologistSineCurve < ⊤ :=
  ⟨card_connectedComponents_eq_one_of_isConnected isConnected_topologistSineCurve,
    isCompact_topologistSineCurve.measure_lt_top⟩

/-- Counterexample showing that connected components need not be path-connected: `(0, 0)` and
`(1, sin 1)` both belong to the single connected component `topologistSineCurve`, yet no
continuous curve `γ : [0, 1] → topologistSineCurve` joins `(0, 0)` to `(1, sin 1)`. -/
theorem not_joinedIn_topologistSineCurve :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ topologistSineCurve ∧
    topologistSineEndpoint ∈ topologistSineCurve ∧
    ¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      ContinuousOn γ (Set.Icc 0 1) ∧
      γ '' Set.Icc 0 1 ⊆ topologistSineCurve ∧
      γ 0 = 0 ∧
      γ 1 = topologistSineEndpoint := by
  have h1_mem : topologistSineEndpoint ∈ topologistSineCurve :=
    Or.inr ⟨1, ⟨zero_lt_one, le_rfl⟩, by ext i; fin_cases i <;> simp⟩
  refine ⟨Or.inl ⟨rfl, by norm_num⟩, h1_mem, ?_⟩
  rintro ⟨γ, hcont, himg, hγ0, hγ1⟩
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ topologistSineCurve :=
    fun t ht ↦ himg ⟨t, ht, rfl⟩
  let Z0 : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t 0 = 0}
  have h0Z : (0 : ℝ) ∈ Z0 := ⟨⟨le_rfl, zero_le_one⟩, by simp [hγ0]⟩
  have hZ_ne : Z0.Nonempty := ⟨0, h0Z⟩
  have hZ_bdd : BddAbove Z0 := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup Z0
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hZ_bdd h0Z, csSup_le hZ_ne fun _ ht ↦ ht.1.2⟩
  have hγt₀_zero : γ t₀ 0 = 0 := by
    by_contra hne
    let ε : ℝ := |γ t₀ 0| / 2
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_Icc) ε (half_pos (abs_pos.mpr hne))
    obtain ⟨t, ⟨ht_Icc, ht_z⟩, ht_gt⟩ :=
      exists_lt_of_lt_csSup hZ_ne (by linarith : t₀ - δ < t₀)
    have ht_le : t ≤ t₀ := le_csSup hZ_bdd ⟨ht_Icc, ht_z⟩
    have hdist_t : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have hnorm_lt : ‖γ t - γ t₀‖ < ε := by simpa [dist_eq_norm] using hδ ht_Icc hdist_t
    have hc0 : |γ t 0 - γ t₀ 0| ≤ ‖γ t - γ t₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ t - γ t₀) 0
    rw [ht_z, zero_sub, abs_neg] at hc0
    have hlt : |γ t₀ 0| < |γ t₀ 0| / 2 := lt_of_le_of_lt hc0 hnorm_lt
    linarith [abs_nonneg (γ t₀ 0)]
  have ht₀_lt1 : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀_Icc.2 fun heq ↦ ?_
    have h10 : γ 1 0 = 0 := heq ▸ hγt₀_zero
    rw [hγ1, topologistSineEndpoint_apply_zero] at h10; norm_num at h10
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_Icc) (1 / 2) (by norm_num)
  let δ : ℝ := min (δ₀ / 2) (1 - t₀)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have ht₁_le1 : t₀ + δ ≤ 1 := by linarith [min_le_right (δ₀ / 2) (1 - t₀)]
  let t₁ : ℝ := t₀ + δ
  have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht₀_Icc.1, lt_min (half_pos hδ₀_pos) (sub_pos.mpr ht₀_lt1)], ht₁_le1⟩
  have hosc_bound : ∀ t ∈ Set.Icc t₀ t₁, |γ t 1 - γ t₀ 1| < 1 / 2 := by
    intro t ht
    have ht_01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_Icc.1.trans ht.1, ht.2.trans ht₁_le1⟩
    have hdt : dist t t₀ < δ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      exact lt_of_le_of_lt (by dsimp [t₁] at ht; linarith [ht.2]) hδ_lt_δ₀
    have hc1 : |γ t 1 - γ t₀ 1| ≤ ‖γ t - γ t₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ t - γ t₀) 1
    exact lt_of_le_of_lt hc1 (by simpa [dist_eq_norm] using hδ₀ ht_01 hdt)
  have hγt₁_pos : 0 < γ t₁ 0 := by
    refine lt_of_le_of_ne (coords_mem_of_mem_topologistSineCurve (hmem t₁ ht₁_Icc)).1.1 fun hz ↦ ?_
    have hpos_δ : 0 < δ := lt_min (half_pos hδ₀_pos) (by linarith)
    have hle : t₁ ≤ t₀ := le_csSup hZ_bdd ⟨ht₁_Icc, hz.symm⟩
    dsimp [t₁] at hle; linarith
  have hcont0 : ContinuousOn (fun t : ℝ ↦ γ t 0) (Set.Icc t₀ t₁) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn hcont).mono
      (fun t ht ↦ ⟨ht₀_Icc.1.trans ht.1, ht.2.trans ht₁_le1⟩)
  have hivt : Set.Icc (0 : ℝ) (γ t₁ 0) ⊆ (fun t : ℝ ↦ γ t 0) '' Set.Icc t₀ t₁ := by
    have hpos_δ : 0 < δ := lt_min (half_pos hδ₀_pos) (by linarith)
    simpa [hγt₀_zero] using intermediate_value_Icc (by dsimp [t₁]; linarith : t₀ ≤ t₁) hcont0
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / γ t₁ 0)
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  let da : ℝ := Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
  let db : ℝ := 3 * Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have hda_gt : 1 / γ t₁ 0 < da :=
    hk.trans (by dsimp [da]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hdb_gt : 1 / γ t₁ 0 < db := hda_gt.trans (by dsimp [da, db]; linarith)
  have hda_pos : 0 < da := (one_div_pos.mpr hγt₁_pos).trans hda_gt
  have hdb_pos : 0 < db := (one_div_pos.mpr hγt₁_pos).trans hdb_gt
  obtain ⟨ta, hta_Icc, hta_val⟩ :=
    hivt ⟨(one_div_pos.mpr hda_pos).le, (one_div_le hda_pos hγt₁_pos).mpr hda_gt.le⟩
  obtain ⟨tb, htb_Icc, htb_val⟩ :=
    hivt ⟨(one_div_pos.mpr hdb_pos).le, (one_div_le hdb_pos hγt₁_pos).mpr hdb_gt.le⟩
  have hta_01 : ta ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_Icc.1.trans hta_Icc.1, hta_Icc.2.trans ht₁_le1⟩
  have htb_01 : tb ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_Icc.1.trans htb_Icc.1, htb_Icc.2.trans ht₁_le1⟩
  have hta_y : γ ta 1 = 1 := by
    rcases hmem ta hta_01 with ⟨hz0, _⟩ | ⟨x, _, hgx⟩
    · linarith [one_div_pos.mpr hda_pos, hta_val, hz0]
    · have hx_eq : x = 1 / da := by
        simpa [hta_val] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hgx
      have hy_eq := (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hgx).symm
      change γ ta 1 = Real.sin (1 / x) at hy_eq
      rw [hy_eq, hx_eq, one_div_one_div,
        Real.sin_add_nat_mul_two_pi (Real.pi / 2) (k + 1), Real.sin_pi_div_two]
  have htb_y : γ tb 1 = -1 := by
    rcases hmem tb htb_01 with ⟨hz0, _⟩ | ⟨x, _, hgx⟩
    · linarith [one_div_pos.mpr hdb_pos, htb_val, hz0]
    · have hx_eq : x = 1 / db := by
        simpa [htb_val] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hgx
      have hy_eq := (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hgx).symm
      change γ tb 1 = Real.sin (1 / x) at hy_eq
      have h3pi2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [hy_eq, hx_eq, one_div_one_div,
        Real.sin_add_nat_mul_two_pi (3 * Real.pi / 2) (k + 1), h3pi2,
        Real.sin_add_pi, Real.sin_pi_div_two]
  have ha_osc := hosc_bound ta hta_Icc
  have hb_osc := hosc_bound tb htb_Icc
  rw [hta_y] at ha_osc; rw [htb_y] at hb_osc
  have htri : (2 : ℝ) ≤ |1 - γ t₀ 1| + |-1 - γ t₀ 1| := by
    calc (2 : ℝ) = |(1 - γ t₀ 1) - (-1 - γ t₀ 1)| := by norm_num
      _ ≤ |1 - γ t₀ 1| + |-1 - γ t₀ 1| := abs_sub _ _
  linarith

end AppendixACounterexamples

section InteriorOptimumAndCoveringNonVacuity

/-- Interior feasible point `pInt = (1 / 4, 1 / 4)` in `twoDimExampleFeasible`. -/
noncomputable def pInt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]

@[simp]
lemma pInt_apply_zero : pInt 0 = 1 / 4 := by unfold pInt; rfl

@[simp]
lemma pInt_apply_one : pInt 1 = 1 / 4 := by unfold pInt; rfl

/-- Strictly convex quadratic cost `f(x) = ‖x - (1 / 4, 1 / 4)‖²` achieving its unique global
minimum in the interior of `twoDimExampleFeasible`. -/
noncomputable def interiorQuadCost (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x - pInt‖ ^ 2

@[simp]
lemma interiorQuadCost_apply (x : EuclideanSpace ℝ (Fin 2)) :
    interiorQuadCost x = ‖x - pInt‖ ^ 2 := by unfold interiorQuadCost; rfl

/-- `twoDimExampleFeasible` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_twoDimExampleFeasible : IsCompact twoDimExampleFeasible := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have heq : twoDimExampleFeasible = {x | (0 ≤ x 0 ∧ 0 ≤ x 1) ∧ x 0 + x 1 ≤ 1} := by
    ext x
    exact (mem_twoDimExampleFeasible_iff x).trans
      ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1⟩, h2⟩, fun ⟨⟨h0, h1⟩, h2⟩ ↦ ⟨h0, h1, h2⟩⟩
  rw [heq]
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | (0 ≤ x 0 ∧ 0 ≤ x 1) ∧ x 0 + x 1 ≤ 1} :=
    ((isClosed_le continuous_const hc0).inter (isClosed_le continuous_const hc1)).inter
      (isClosed_le (hc0.add hc1) continuous_const)
  refine ⟨hclosed, (Metric.isBounded_closedBall
    (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 2 ^ 2 := by nlinarith [hx.1.1, hx.1.2, hx.2]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩

/-- `twoDimExampleFeasible` is nonempty. -/
lemma nonempty_twoDimExampleFeasible : twoDimExampleFeasible.Nonempty :=
  ⟨0, zero_mem_twoDimExampleFeasible⟩

/-- `pInt = (1 / 4, 1 / 4)` lies in `twoDimExampleFeasible`. -/
lemma pInt_mem_twoDimExampleFeasible : pInt ∈ twoDimExampleFeasible := by
  rw [mem_twoDimExampleFeasible_iff]; norm_num

/-- `interiorQuadCost` satisfies `HasDifferentiableCost` and is uniquely minimized at `pInt` over
`twoDimExampleFeasible`. -/
theorem pInt_unique_minimizer_interiorQuadCost :
    HasDifferentiableCost (fun x (_ : Unit) ↦ interiorQuadCost x) Set.univ ∧
    IsCombinatorialOptSolution (fun _ : Unit ↦ twoDimExampleFeasible)
      (fun x _ ↦ interiorQuadCost x) () pInt ∧
    (∀ x ∈ twoDimExampleFeasible, interiorQuadCost x ≤ interiorQuadCost pInt → x = pInt) := by
  have hdiff : HasDifferentiableCost (fun x (_ : Unit) ↦ interiorQuadCost x) Set.univ := by
    rw [hasDifferentiableCost_def]
    intro _ _
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ interiorQuadCost x) =
        fun x ↦ (x 0 - 1 / 4) ^ 2 + (x 1 - 1 / 4) ^ 2 := by
      ext x; rw [interiorQuadCost_apply, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hfun]
    have hd0 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable
    have hd1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiable
    exact ((hd0.sub_const _).pow 2).add ((hd1.sub_const _).pow 2)
  refine ⟨hdiff, ?_, ?_⟩
  · rw [isCombinatorialOptSolution_def]
    exact ⟨pInt_mem_twoDimExampleFeasible, fun x' _ ↦ by simp⟩
  · intro x _ hle
    have hsq0 : ‖x - pInt‖ ^ 2 = 0 :=
      le_antisymm (by simpa [interiorQuadCost_apply] using hle) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- `pInt = (1 / 4, 1 / 4)` is not an extreme point of `convexHull ℝ twoDimExampleFeasible`. -/
theorem pInt_notMem_extremePoints_twoDimExampleFeasible :
    pInt ∉ (convexHull ℝ twoDimExampleFeasible).extremePoints ℝ := by
  intro hext
  rw [mem_extremePoints] at hext
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hv_mem : v ∈ twoDimExampleFeasible := by rw [mem_twoDimExampleFeasible_iff]; norm_num [v]
  have hseg : pInt ∈ openSegment ℝ (0 : EuclideanSpace ℝ (Fin 2)) v := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> norm_num [v]
  have h0_eq := (hext.2 0 (subset_convexHull ℝ _ zero_mem_twoDimExampleFeasible)
    v (subset_convexHull ℝ _ hv_mem) hseg).1
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0_eq
  norm_num at hc

/-- Concrete witness for the vertex limitation of linear surrogates: although `pInt` is the
unique global minimizer of the smooth cost `interiorQuadCost` on `twoDimExampleFeasible`, no
linear surrogate cost `c` can uniquely minimize `⟪c, ·⟫_ℝ` at `pInt`, and
`extremeSurrogateOptimizer` never outputs `pInt` for any cost vector `c`. -/
theorem no_unique_linearSurrogate_for_pInt :
    (∀ c : EuclideanSpace ℝ (Fin 2),
      ¬ (IsLinearSurrogateMinimizer twoDimExampleFeasible c pInt ∧
        ∀ x₁ ∈ twoDimExampleFeasible,
          IsLinearSurrogateMinimizer twoDimExampleFeasible c x₁ → x₁ = pInt)) ∧
    (∀ c : EuclideanSpace ℝ (Fin 2),
      extremeSurrogateOptimizer twoDimExampleFeasible isCompact_twoDimExampleFeasible
        nonempty_twoDimExampleFeasible c ≠ pInt) := by
  refine ⟨fun c ⟨hmin, huniq⟩ ↦ pInt_notMem_extremePoints_twoDimExampleFeasible
    (mem_extremePoints_of_unique_linearSurrogateMinimizer hmin huniq), fun c heq ↦ ?_⟩
  have hmem := extremeSurrogateOptimizer_mem_extremePoints twoDimExampleFeasible
    isCompact_twoDimExampleFeasible nonempty_twoDimExampleFeasible c
  exact pInt_notMem_extremePoints_twoDimExampleFeasible (heq ▸ hmem)

/-- Compact 2D unit square `[0, 1]² ⊆ EuclideanSpace ℝ (Fin 2)` for intended-domain verification
of the covering sample complexity bounds. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 ∈ Set.Icc (0 : ℝ) 1}

@[simp]
lemma mem_unitSquare2D_iff (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ unitSquare2D ↔ (0 ≤ y 0 ∧ y 0 ≤ 1) ∧ (0 ≤ y 1 ∧ y 1 ≤ 1) := Iff.rfl

/-- `unitSquare2D` is compact and has Lebesgue volume `1`. -/
theorem volume_unitSquare2D :
    IsCompact unitSquare2D ∧ MeasureTheory.volume unitSquare2D = 1 := by
  have himg : unitSquare2D = (WithLp.toLp 2) '' Set.Icc (0 : Fin 2 → ℝ) 1 := by
    ext y
    simp only [mem_unitSquare2D_iff, Set.mem_image, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Pi.zero_apply, Pi.one_apply]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨y.ofLp, ⟨⟨h0.1, h1.1⟩, ⟨h0.2, h1.2⟩⟩, rfl⟩,
      fun ⟨x, ⟨hlo, hhi⟩, hxy⟩ ↦ hxy ▸ ⟨⟨hlo.1, hhi.1⟩, ⟨hlo.2, hhi.2⟩⟩⟩
  have hcomp : IsCompact unitSquare2D := by
    rw [himg]; exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  have hmeas : MeasurableSet unitSquare2D := hcomp.isClosed.measurableSet
  have hvol : MeasureTheory.volume unitSquare2D = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet]
    have hpre : WithLp.toLp 2 ⁻¹' unitSquare2D = Set.Icc (0 : Fin 2 → ℝ) 1 := by
      ext y; simp [unitSquare2D, Pi.le_def, Fin.forall_fin_two]; tauto
    rw [hpre, Real.volume_Icc_pi]; simp
  exact ⟨hcomp, hvol⟩

/-- Concrete 4-point grid on `unitSquare2D` with quadrant centers `(1/4, 1/4)`, `(1/4, 3/4)`,
`(3/4, 1/4)`, and `(3/4, 3/4)`. -/
noncomputable def unitSquareGrid4 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / 4, 1 / 4]
  | 1 => WithLp.toLp 2 ![1 / 4, 3 / 4]
  | 2 => WithLp.toLp 2 ![3 / 4, 1 / 4]
  | 3 => WithLp.toLp 2 ![3 / 4, 3 / 4]

/-- Unfolding lemma for `unitSquareGrid4 0`. -/
lemma unitSquareGrid4_zero : unitSquareGrid4 0 = WithLp.toLp 2 ![1 / 4, 1 / 4] := by
  unfold unitSquareGrid4; rfl

/-- Unfolding lemma for `unitSquareGrid4 1`. -/
lemma unitSquareGrid4_one : unitSquareGrid4 1 = WithLp.toLp 2 ![1 / 4, 3 / 4] := by
  unfold unitSquareGrid4; rfl

/-- Unfolding lemma for `unitSquareGrid4 2`. -/
lemma unitSquareGrid4_two : unitSquareGrid4 2 = WithLp.toLp 2 ![3 / 4, 1 / 4] := by
  unfold unitSquareGrid4; rfl

/-- Unfolding lemma for `unitSquareGrid4 3`. -/
lemma unitSquareGrid4_three : unitSquareGrid4 3 = WithLp.toLp 2 ![3 / 4, 3 / 4] := by
  unfold unitSquareGrid4; rfl

@[simp]
lemma unitSquareGrid4_zero_apply_zero : unitSquareGrid4 0 0 = 1 / 4 := by
  rw [unitSquareGrid4_zero]; rfl

@[simp]
lemma unitSquareGrid4_zero_apply_one : unitSquareGrid4 0 1 = 1 / 4 := by
  rw [unitSquareGrid4_zero]; rfl

@[simp]
lemma unitSquareGrid4_one_apply_zero : unitSquareGrid4 1 0 = 1 / 4 := by
  rw [unitSquareGrid4_one]; rfl

@[simp]
lemma unitSquareGrid4_one_apply_one : unitSquareGrid4 1 1 = 3 / 4 := by
  rw [unitSquareGrid4_one]; rfl

@[simp]
lemma unitSquareGrid4_two_apply_zero : unitSquareGrid4 2 0 = 3 / 4 := by
  rw [unitSquareGrid4_two]; rfl

@[simp]
lemma unitSquareGrid4_two_apply_one : unitSquareGrid4 2 1 = 1 / 4 := by
  rw [unitSquareGrid4_two]; rfl

@[simp]
lemma unitSquareGrid4_three_apply_zero : unitSquareGrid4 3 0 = 3 / 4 := by
  rw [unitSquareGrid4_three]; rfl

@[simp]
lemma unitSquareGrid4_three_apply_one : unitSquareGrid4 3 1 = 3 / 4 := by
  rw [unitSquareGrid4_three]; rfl

/-- Joint intended-domain non-vacuity check on `unitSquare2D`: `unitSquareGrid4` lies in
`unitSquare2D`, `(1 / 2)`-covers `unitSquare2D`, and simultaneously instantiates both
`oneNearestNeighborRegressor_accuracy` and `card_ge_sampleComplexityLowerBound_of_isDeltaCover`
with strictly positive sample complexity lower bound `0 < N₀(1 / 2) ≤ 4`. -/
theorem unitSquare2D_joint_covering_nonvacuity :
    (∀ i : Fin 4, unitSquareGrid4 i ∈ unitSquare2D) ∧
    IsDeltaCover unitSquare2D unitSquareGrid4 ((1 / 2 : ℝ) / ((1 : ℝ≥0) : ℝ)) ∧
    0 < sampleComplexityLowerBound 2 (MeasureTheory.volume unitSquare2D).toReal 1 (1 / 2) ∧
    sampleComplexityLowerBound 2 (MeasureTheory.volume unitSquare2D).toReal 1 (1 / 2) ≤ 4 ∧
    (∀ y ∈ unitSquare2D,
      ‖oneNearestNeighborRegressor unitSquareGrid4 (id ∘ unitSquareGrid4) y - y‖ ≤ 1 / 2) := by
  classical
  have hmem : ∀ i : Fin 4, unitSquareGrid4 i ∈ unitSquare2D := by
    intro i; fin_cases i <;> norm_num
  have hcov : IsDeltaCover unitSquare2D unitSquareGrid4 ((1 / 2 : ℝ) / ((1 : ℝ≥0) : ℝ)) := by
    rw [isDeltaCover_def]
    intro y hy
    obtain ⟨hy0, hy1⟩ := (mem_unitSquare2D_iff y).mp hy
    let i : Fin 4 :=
      if y 0 ≤ 1 / 2 then (if y 1 ≤ 1 / 2 then 0 else 1)
      else (if y 1 ≤ 1 / 2 then 2 else 3)
    refine ⟨i, ?_⟩
    have hsq : ‖y - unitSquareGrid4 i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      dsimp only [i]
      split_ifs with h0 h1 h1'
      · change (y 0 - 1 / 4) ^ 2 + (y 1 - 1 / 4) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
        nlinarith [hy0.1, hy1.1]
      · change (y 0 - 1 / 4) ^ 2 + (y 1 - 3 / 4) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
        nlinarith [hy0.1, hy1.2]
      · change (y 0 - 3 / 4) ^ 2 + (y 1 - 1 / 4) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
        nlinarith [hy0.2, hy1.1]
      · change (y 0 - 3 / 4) ^ 2 + (y 1 - 3 / 4) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
        nlinarith [hy0.2, hy1.2]
    have hle : ‖y - unitSquareGrid4 i‖ ≤ 1 / 2 := by
      nlinarith [norm_nonneg (y - unitSquareGrid4 i)]
    simpa using hle
  obtain ⟨hcomp, hvol⟩ := volume_unitSquare2D
  have hpos :
      0 < sampleComplexityLowerBound 2 (MeasureTheory.volume unitSquare2D).toReal 1 (1 / 2) := by
    rw [sampleComplexityLowerBound_def, hvol, ENNReal.toReal_one]
    have hvol0 := unitBallVolume_pos 2
    positivity
  have hcov' : IsDeltaCover unitSquare2D unitSquareGrid4 ((1 / 2 : ℝ) / (1 : ℝ)) := by
    simpa using hcov
  have hcard :=
    card_ge_sampleComplexityLowerBound_of_isDeltaCover hcomp zero_lt_one (by norm_num) hcov'
  have hnn :=
    oneNearestNeighborRegressor_accuracy hmem (L := 1) zero_lt_one
      (LipschitzWith.id.lipschitzOnWith) hcov
  exact ⟨hmem, hcov, hpos, by simpa using hcard, hnn⟩

end InteriorOptimumAndCoveringNonVacuity

end Papers.arxiv_2210_12547
