/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Dionysis Kalogerias,
   "A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
   Optimization", arXiv:2205.01633, https://arxiv.org/abs/2205.01633, DOI:
   https://doi.org/10.1137/22m1494270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Continuous PDE-Constrained Optimal Control Problem

Formalization of `\eqref{generic inverse problem}`–`\eqref{generic inverse problems objective
function}` (Section 4.2.1, lines 456–471) of Pougkakiotis and Kalogerias (`arXiv:2205.01633`), on
`H¹₀(K) × L²(K)` (`K = (0, 1)²`).
-/

public section
noncomputable section

namespace Papers.arxiv_2205_01633

open Filter MeasureTheory Metric Real Set TopologicalSpace TauCeti.PDE
open TauCeti (W1p W1p0)
open scoped Distributions ENNReal InnerProductSpace Matrix

/-! ### 1. Spatial Domain `K = (0, 1)^2` -/

/-- Open unit-square spatial domain `K = (0, 1) × (0, 1) ⊂ ℝ²`. -/
@[expose] def pdeControlDomain : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
/-- Definitional unfolding of `pdeControlDomain`. -/
theorem pdeControlDomain_def : pdeControlDomain = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by rfl
/-- Measurability of `pdeControlDomain`. -/
theorem pdeControlDomain_measurableSet : MeasurableSet pdeControlDomain :=
  measurableSet_Ioo.prod measurableSet_Ioo
/-- Convexity of `pdeControlDomain`. -/
theorem pdeControlDomain_convex : Convex ℝ pdeControlDomain :=
  (convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1)
/-- Nonemptiness of `pdeControlDomain`. -/
theorem pdeControlDomain_nonempty : pdeControlDomain.Nonempty :=
  ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
/-- Boundedness of `pdeControlDomain`. -/
theorem pdeControlDomain_isBounded : Bornology.IsBounded pdeControlDomain :=
  (Metric.isBounded_Ioo (0 : ℝ) 1).prod (Metric.isBounded_Ioo (0 : ℝ) 1)

/-- Open unit square `K = (0, 1)^2` in `EuclideanSpace ℝ (Fin 2)` for Sobolev spaces. -/
def pdeSquareOpens : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}
  is_open' := (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))
/-- Definitional unfolding of the carrier of `pdeSquareOpens`. -/
theorem pdeSquareOpens_def : (pdeSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) =
    {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} := by rfl
/-- Membership characterization for `pdeSquareOpens`. -/
@[simp, grind =] theorem mem_pdeSquareOpens_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ pdeSquareOpens ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 := by rfl
/-- Nonemptiness of `pdeSquareOpens`. -/
theorem pdeSquareOpens_nonempty : (pdeSquareOpens : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
/-- Containment of `pdeSquareOpens` inside the Euclidean ball of radius `2` centered at `0`. -/
theorem pdeSquareOpens_subset_ball : (pdeSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro x hx; rw [SetLike.mem_coe, mem_pdeSquareOpens_iff] at hx; rw [Metric.mem_ball,
    dist_zero_right]
  have h0 : ‖x 0‖ ^ 2 < 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1.1, hx.1.2]
  have h1 : ‖x 1‖ ^ 2 < 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hx.2.1, hx.2.2]
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; linarith
  nlinarith [norm_nonneg x]
/-- Boundedness of `pdeSquareOpens`. -/
theorem pdeSquareOpens_isBounded :
    Bornology.IsBounded (pdeSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball.subset pdeSquareOpens_subset_ball
/-- Restricted Lebesgue measure on `pdeSquareOpens` is finite. -/
instance isFiniteMeasure_pdeSquareOpens :
    IsFiniteMeasure (volume.restrict (pdeSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨(Measure.restrict_apply_univ _).symm ▸
    (measure_mono pdeSquareOpens_subset_ball).trans_lt measure_ball_lt_top⟩

local notation "K2" => pdeControlDomain
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "I2" => (1 : Matrix (Fin 2) (Fin 2) ℝ)
local notation "μK" => volume.restrict (pdeSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))
local notation "L2K" => Lp ℝ 2 (volume.restrict (pdeSquareOpens : Set (EuclideanSpace ℝ (Fin 2))))
local notation "H10K" => W1p0 volume pdeSquareOpens 2
local notation "W1pK" => W1p volume pdeSquareOpens 2

/-! ### 2. Control Box Bounds and Admissible Control Sets -/

/-- Lower control box bound `u_a = -2` in Section 4.2.1. -/
@[expose] def pdeControlLowerBound : ℝ := -2
/-- Definitional unfolding of `pdeControlLowerBound`. -/
theorem pdeControlLowerBound_def : pdeControlLowerBound = -2 := by rfl
/-- Upper control box bound `u_b = 1.5` in Section 4.2.1. -/
@[expose] def pdeControlUpperBound : ℝ := 1.5
/-- Definitional unfolding of `pdeControlUpperBound`. -/
theorem pdeControlUpperBound_def : pdeControlUpperBound = 1.5 := by rfl
/-- Strict ordering `u_a < u_b` for the benchmark control bounds. -/
theorem pdeControlLowerBound_lt_upperBound : pdeControlLowerBound < pdeControlUpperBound := by
  norm_num [pdeControlLowerBound, pdeControlUpperBound]

private lemma real_convex_Icc {u_a u_b x₁ x₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx₁ : u_a ≤ x₁ ∧ x₁ ≤ u_b) (hx₂ : u_a ≤ x₂ ∧ x₂ ≤ u_b) :
    u_a ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ u_b :=
  ⟨(add_le_add (mul_le_mul_of_nonneg_left hx₁.1 ha) (mul_le_mul_of_nonneg_left hx₂.1 hb)).trans_eq'
    (by rw [← add_mul, hab, one_mul]), (add_le_add (mul_le_mul_of_nonneg_left hx₁.2 ha)
    (mul_le_mul_of_nonneg_left hx₂.2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩

/-- Pointwise a.e. admissible control box `{u : ℝ × ℝ → ℝ | u_a ≤ u(x) ≤ u_b a.e. on K}`. -/
def pdeControlAdmissible (u_a u_b : ℝ) : Set (ℝ × ℝ → ℝ) :=
  {u | ∀ᵐ x ∂(volume.restrict K2), u_a ≤ u x ∧ u x ≤ u_b}
/-- Definitional unfolding of `pdeControlAdmissible`. -/
theorem pdeControlAdmissible_def (u_a u_b : ℝ) : pdeControlAdmissible u_a u_b =
    {u | ∀ᵐ x ∂(volume.restrict K2), u_a ≤ u x ∧ u x ≤ u_b} := by rfl
/-- Membership characterization for `pdeControlAdmissible`. -/
@[simp, grind =] theorem mem_pdeControlAdmissible_iff (u_a u_b : ℝ) (u : ℝ × ℝ → ℝ) :
    u ∈ pdeControlAdmissible u_a u_b ↔ ∀ᵐ x ∂(volume.restrict K2), u_a ≤ u x ∧ u x ≤ u_b := Iff.rfl
/-- Convexity of the admissible control box `pdeControlAdmissible u_a u_b`. -/
theorem pdeControlAdmissible_convex (u_a u_b : ℝ) : Convex ℝ (pdeControlAdmissible u_a u_b) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab; rw [mem_pdeControlAdmissible_iff] at hu₁ hu₂ ⊢
  filter_upwards [hu₁, hu₂] with x hx₁ hx₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact real_convex_Icc ha hb hab hx₁ hx₂

/-- Admissible control box inside `L²(K)` on `pdeSquareOpens`. -/
def pdeControlAdmissibleLp (u_a u_b : ℝ) : Set L2K := {u | ∀ᵐ x ∂μK, u_a ≤ u x ∧ u x ≤ u_b}
/-- Definitional unfolding of `pdeControlAdmissibleLp`. -/
theorem pdeControlAdmissibleLp_def (u_a u_b : ℝ) :
    pdeControlAdmissibleLp u_a u_b = {u | ∀ᵐ x ∂μK, u_a ≤ u x ∧ u x ≤ u_b} := by rfl
/-- Membership characterization for `pdeControlAdmissibleLp`. -/
@[simp, grind =] theorem mem_pdeControlAdmissibleLp_iff (u_a u_b : ℝ) (u : L2K) :
    u ∈ pdeControlAdmissibleLp u_a u_b ↔ ∀ᵐ x ∂μK, u_a ≤ u x ∧ u x ≤ u_b := by rfl
/-- Convexity of the `L²(K)` admissible control box `pdeControlAdmissibleLp u_a u_b`. -/
theorem pdeControlAdmissibleLp_convex (u_a u_b : ℝ) :
    Convex ℝ (pdeControlAdmissibleLp u_a u_b) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab; rw [mem_pdeControlAdmissibleLp_iff] at hu₁ hu₂ ⊢
  filter_upwards [hu₁, hu₂, Lp.coeFn_add (a • u₁) (b • u₂), Lp.coeFn_smul a u₁,
    Lp.coeFn_smul b u₂] with x hx₁ hx₂ hadd ha_s hb_s
  rw [hadd, Pi.add_apply, ha_s, hb_s, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact real_convex_Icc ha hb hab hx₁ hx₂
/-- Nonemptiness of `pdeControlAdmissibleLp u_a u_b` whenever `u_a ≤ u_b`. -/
theorem pdeControlAdmissibleLp_nonempty {u_a u_b : ℝ} (h : u_a ≤ u_b) :
    (pdeControlAdmissibleLp u_a u_b).Nonempty := by
  refine ⟨Lp.const 2 μK u_a, (mem_pdeControlAdmissibleLp_iff u_a u_b _).2 ?_⟩
  filter_upwards [Lp.coeFn_const 2 μK u_a] with x hx; exact ⟨hx ▸ le_rfl, hx ▸ h⟩
/-- Topological closedness of `pdeControlAdmissibleLp u_a u_b` in `L²(K)`. -/
theorem pdeControlAdmissibleLp_isClosed (u_a u_b : ℝ) :
    IsClosed (pdeControlAdmissibleLp u_a u_b) := by
  refine IsSeqClosed.isClosed fun seq u hseq hlim ↦ ?_
  obtain ⟨φ, -, hφ⟩ := (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  rw [mem_pdeControlAdmissibleLp_iff]
  filter_upwards [ae_all_iff.2 fun n ↦ (mem_pdeControlAdmissibleLp_iff u_a u_b (seq n)).1
    (hseq n), hφ] with x hx hφx
  exact ⟨ge_of_tendsto' hφx fun k ↦ (hx (φ k)).1, le_of_tendsto' hφx fun k ↦ (hx (φ k)).2⟩

/-! ### 3. Continuous and Sobolev Optimal Control Objective `J(y, u)` -/

/-- Continuous PDE-constrained optimal control objective
`J(y, u) = (1/2) ‖y - ȳ‖_{L²(K)}² + (β₁/2) ‖u‖_{L¹(K)}² + (β₂/2) ‖u‖_{L²(K)}²`. -/
def pdeOptimalControlObj (y yBar u : ℝ × ℝ → ℝ) (β₁ β₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in K2, |y x - yBar x| ^ 2) + (β₁ / 2) * (∫ x in K2, |u x|) ^ 2 +
    (β₂ / 2) * (∫ x in K2, |u x| ^ 2)
/-- Definitional unfolding of `pdeOptimalControlObj`. -/
theorem pdeOptimalControlObj_def (y yBar u : ℝ × ℝ → ℝ) (β₁ β₂ : ℝ) :
    pdeOptimalControlObj y yBar u β₁ β₂ = (1 / 2 : ℝ) * (∫ x in K2, |y x - yBar x| ^ 2) +
      (β₁ / 2) * (∫ x in K2, |u x|) ^ 2 + (β₂ / 2) * (∫ x in K2, |u x| ^ 2) := by rfl
/-- Pointwise evaluation formula for `pdeOptimalControlObj`. -/
@[simp, grind =] theorem pdeOptimalControlObj_apply (y yBar u : ℝ × ℝ → ℝ) (β₁ β₂ : ℝ) :
    pdeOptimalControlObj y yBar u β₁ β₂ = (1 / 2 : ℝ) * (∫ x in K2, |y x - yBar x| ^ 2) +
      (β₁ / 2) * (∫ x in K2, |u x|) ^ 2 + (β₂ / 2) * (∫ x in K2, |u x| ^ 2) := by rfl
/-- Nonnegativity of `pdeOptimalControlObj` whenever `0 ≤ β₁` and `0 ≤ β₂`. -/
theorem pdeOptimalControlObj_nonneg (y yBar u : ℝ × ℝ → ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) : 0 ≤ pdeOptimalControlObj y yBar u β₁ β₂ := by
  have h1 : 0 ≤ ∫ x in K2, |y x - yBar x| ^ 2 :=
    setIntegral_nonneg pdeControlDomain_measurableSet fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x in K2, |u x| ^ 2 :=
    setIntegral_nonneg pdeControlDomain_measurableSet fun _ _ ↦ sq_nonneg _
  rw [pdeOptimalControlObj_apply]; positivity

/-- Sobolev optimal control objective on `H¹₀(K) × L²(K)` matching
`\eqref{generic inverse problems objective function}`. -/
def pdeOptimalControlObjSobolev (yBar : L2K) (β₁ β₂ : ℝ) (yu : H10K × L2K) : ℝ :=
  (1 / 2 : ℝ) * ‖W1p0.valueL yu.1 - yBar‖ ^ 2 +
    (β₁ / 2) * (∫ x in pdeSquareOpens, |yu.2 x|) ^ 2 + (β₂ / 2) * ‖yu.2‖ ^ 2
/-- Definitional unfolding of `pdeOptimalControlObjSobolev`. -/
theorem pdeOptimalControlObjSobolev_def (yBar : L2K) (β₁ β₂ : ℝ) :
    pdeOptimalControlObjSobolev yBar β₁ β₂ = fun yu ↦ (1 / 2 : ℝ) * ‖W1p0.valueL yu.1 - yBar‖ ^ 2 +
      (β₁ / 2) * (∫ x in pdeSquareOpens, |yu.2 x|) ^ 2 + (β₂ / 2) * ‖yu.2‖ ^ 2 := by rfl
/-- Evaluation formula for `pdeOptimalControlObjSobolev`. -/
@[simp, grind =] theorem pdeOptimalControlObjSobolev_apply (yBar : L2K) (β₁ β₂ : ℝ)
    (yu : H10K × L2K) : pdeOptimalControlObjSobolev yBar β₁ β₂ yu =
      (1 / 2 : ℝ) * ‖W1p0.valueL yu.1 - yBar‖ ^ 2 +
        (β₁ / 2) * (∫ x in pdeSquareOpens, |yu.2 x|) ^ 2 + (β₂ / 2) * ‖yu.2‖ ^ 2 := by rfl

private lemma norm_sq_lp_pdeSquareOpens (f : L2K) : ‖f‖ ^ 2 = ∫ x in pdeSquareOpens, |f x| ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, ← sq, sq_abs]

/-- Expansion of `pdeOptimalControlObjSobolev` into set integrals over `K`. -/
theorem pdeOptimalControlObjSobolev_eq_setIntegrals (yBar : L2K) (β₁ β₂ : ℝ) (yu : H10K × L2K) :
    pdeOptimalControlObjSobolev yBar β₁ β₂ yu =
      (1 / 2 : ℝ) * (∫ x in pdeSquareOpens, |W1p.value (yu.1 : W1pK) x - yBar x| ^ 2) +
        (β₁ / 2) * (∫ x in pdeSquareOpens, |yu.2 x|) ^ 2 +
        (β₂ / 2) * (∫ x in pdeSquareOpens, |yu.2 x| ^ 2) := by
  have hy : ‖W1p0.valueL yu.1 - yBar‖ ^ 2 =
      ∫ x in pdeSquareOpens, |W1p.value (yu.1 : W1pK) x - yBar x| ^ 2 := by
    rw [norm_sq_lp_pdeSquareOpens _, W1p0.valueL_apply]
    exact integral_congr_ae <| (Lp.coeFn_sub (W1p.value (yu.1 : W1pK)) yBar).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.sub_apply]
  exact (pdeOptimalControlObjSobolev_apply yBar β₁ β₂ yu).trans (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) hy) rfl)
    (congrArg ((β₂ / 2) * ·) (norm_sq_lp_pdeSquareOpens yu.2)))
/-- Nonnegativity of `pdeOptimalControlObjSobolev` for `0 ≤ β₁` and `0 ≤ β₂`. -/
theorem pdeOptimalControlObjSobolev_nonneg (yBar : L2K) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (yu : H10K × L2K) : 0 ≤ pdeOptimalControlObjSobolev yBar β₁ β₂ yu := by
  rw [pdeOptimalControlObjSobolev_apply]; positivity

private lemma convexOn_l1Norm_lp :
    ConvexOn ℝ Set.univ (fun u : L2K ↦ ∫ x in pdeSquareOpens, |u x|) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  have hu := ((Lp.memLp u).integrable one_le_two).abs; have hv :=
    ((Lp.memLp v).integrable one_le_two).abs
  have hmono : ∀ᵐ x ∂μK, |(a • u + b • v) x| ≤ a * |u x| + b * |v x| := by
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v] with
      x hadd ha_s hb_s
    rw [hadd, Pi.add_apply, ha_s, hb_s, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc |a * u x + b * v x| ≤ |a * u x| + |b * v x| := abs_add_le _ _
      _ = a * |u x| + b * |v x| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc ∫ x in pdeSquareOpens, |(a • u + b • v) x| ≤ ∫ x in pdeSquareOpens, (a * |u x| +
      b * |v x|) := integral_mono_ae ((Lp.memLp (a • u + b • v)).integrable one_le_two).abs
        ((hu.const_mul a).add (hv.const_mul b)) hmono
    _ = a • (∫ x in pdeSquareOpens, |u x|) + b • (∫ x in pdeSquareOpens, |v x|) := by
        rw [smul_eq_mul, smul_eq_mul, integral_add (hu.const_mul a) (hv.const_mul b),
          integral_const_mul, integral_const_mul]

private lemma real_convex_sub (s t u₁ u₂ yb : ℝ) (hst : s + t = 1) :
    (s * u₁ + t * u₂) - yb = s * (u₁ - yb) + t * (u₂ - yb) := by linear_combination yb * hst

local notation "valL" => W1p0.valueL

private lemma valueL_sub_convex_comb (yBar : L2K) (y₁ y₂ : H10K) {s t : ℝ} (hst : s + t = 1) :
    valL (s • y₁ + t • y₂) - yBar = s • (valL y₁ - yBar) + t • (valL y₂ - yBar) := by
  have hL : valL (s • y₁ + t • y₂) = W1p.value (s • (y₁ : W1pK) + t • (y₂ : W1pK)) :=
    (W1p0.valueL_apply _).trans (congrArg W1p.value ((Submodule.coe_add _ _).trans
      (congrArg₂ (· + ·) (Submodule.coe_smul _ _) (Submodule.coe_smul _ _))))
  have hL1 := W1p0.valueL_apply y₁; have hL2 := W1p0.valueL_apply y₂; apply Lp.ext
  filter_upwards [Lp.coeFn_sub (valL (s • y₁ + t • y₂)) yBar, Lp.coeFn_add (s • (valL y₁ - yBar))
      (t • (valL y₂ - yBar)), Lp.coeFn_smul s (valL y₁ - yBar), Lp.coeFn_smul t (valL y₂ - yBar),
    Lp.coeFn_sub (valL y₁) yBar, Lp.coeFn_sub (valL y₂) yBar, W1p.value_add_ae (s • (y₁ : W1pK))
      (t • (y₂ : W1pK)), W1p.value_smul_ae s (y₁ : W1pK), W1p.value_smul_ae t (y₂ : W1pK)] with
    x hsub hadd hsR htR hsub1 hsub2 hvadd hvs1 hvs2
  have hLx := (congrArg (fun f : L2K ↦ f x) hL).trans <| hvadd.trans <| congrArg₂ (· + ·)
    (hvs1.trans <| (smul_eq_mul s _).trans <| congrArg (s * ·) <| congrArg (fun f : L2K ↦ f x)
      hL1.symm) (hvs2.trans <| (smul_eq_mul t _).trans <| congrArg (t * ·) <|
      congrArg (fun f : L2K ↦ f x) hL2.symm)
  have hRx := hadd.trans <| congrArg₂ (· + ·) (hsR.trans <| (smul_eq_mul s _).trans <|
    congrArg (s * ·) hsub1) (htR.trans <| (smul_eq_mul t _).trans <| congrArg (t * ·) hsub2)
  exact hsub.trans ((congrArg (· - yBar x) hLx).trans ((real_convex_sub s t _ _ (yBar x)
    hst).trans hRx.symm))

/-- Global convexity of `pdeOptimalControlObjSobolev` on `H¹₀(K) × L²(K)` whenever
`0 ≤ β₁` and `0 ≤ β₂`. -/
theorem pdeOptimalControlObjSobolev_convexOn (yBar : L2K) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 ≤ β₂) : ConvexOn ℝ Set.univ (pdeOptimalControlObjSobolev yBar β₁ β₂) := by
  have hsq := (convexOn_univ_norm (E := L2K)).pow (fun _ _ ↦ norm_nonneg _) 2
  have hl1 := convexOn_l1Norm_lp.pow (fun u _ ↦ setIntegral_nonneg
    pdeSquareOpens.isOpen.measurableSet fun _ _ ↦ abs_nonneg _) 2
  refine ⟨convex_univ, fun yu₁ _ yu₂ _ s t hs ht hst ↦ ?_⟩
  have h1 := (congrArg (fun w ↦ ‖w‖ ^ 2) (valueL_sub_convex_comb yBar yu₁.1 yu₂.1 hst)).trans_le
    ((hsq.2 (Set.mem_univ (valL yu₁.1 - yBar)) (Set.mem_univ (valL yu₂.1 - yBar)) hs ht
      hst).trans_eq (congrArg₂ (· + ·) (smul_eq_mul s _) (smul_eq_mul t _)))
  have h2 := (hl1.2 (Set.mem_univ yu₁.2) (Set.mem_univ yu₂.2) hs ht hst).trans_eq
    (congrArg₂ (· + ·) (smul_eq_mul s _) (smul_eq_mul t _))
  have h3 := (hsq.2 (Set.mem_univ yu₁.2) (Set.mem_univ yu₂.2) hs ht hst).trans_eq
    (congrArg₂ (· + ·) (smul_eq_mul s _) (smul_eq_mul t _))
  have hfst : (s • yu₁ + t • yu₂).1 = s • yu₁.1 + t • yu₂.1 :=
    (Prod.fst_add _ _).trans (congrArg₂ (· + ·) (Prod.smul_fst _ _) (Prod.smul_fst _ _))
  have hsnd : (s • yu₁ + t • yu₂).2 = s • yu₁.2 + t • yu₂.2 :=
    (Prod.snd_add _ _).trans (congrArg₂ (· + ·) (Prod.smul_snd _ _) (Prod.smul_snd _ _))
  have hLHS := (pdeOptimalControlObjSobolev_apply yBar β₁ β₂ (s • yu₁ + t • yu₂)).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (fun z ↦ (1 / 2 : ℝ) * ‖valL z - yBar‖ ^ 2)
      hfst) (congrArg (fun u ↦ (β₁ / 2) * (∫ x in pdeSquareOpens, |u x|) ^ 2) hsnd))
      (congrArg (fun u ↦ (β₂ / 2) * ‖u‖ ^ 2) hsnd))
  have hsum : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ, (1 / 2 : ℝ) * (s * a₁ + t * a₂) + (β₁ / 2) * (s * b₁ +
      t * b₂) + (β₂ / 2) * (s * c₁ + t * c₂) = s • ((1 / 2 : ℝ) * a₁ + (β₁ / 2) * b₁ +
      (β₂ / 2) * c₁) + t • ((1 / 2 : ℝ) * a₂ + (β₁ / 2) * b₂ + (β₂ / 2) * c₂) := by
    intro _ _ _ _ _ _; simp only [smul_eq_mul]; ring
  have hle := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ β₁ / 2)))
    (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ β₂ / 2))
  have hRHS := congrArg₂ (· + ·) (congrArg (s • ·) (pdeOptimalControlObjSobolev_apply yBar β₁ β₂
    yu₁)) (congrArg (t • ·) (pdeOptimalControlObjSobolev_apply yBar β₁ β₂ yu₂))
  exact hLHS.trans_le ((hle.trans_eq (hsum _ _ _ _ _ _)).trans_eq hRHS.symm)

/-! ### 4. Benchmark Poisson and Convection-Diffusion Data -/

/-- Desired state `ȳ(x₁, x₂) = sin(π x₁) sin(π x₂)` for Poisson optimal control. -/
def poissonDesiredState (x : ℝ × ℝ) : ℝ := Real.sin (Real.pi * x.1) * Real.sin (Real.pi * x.2)
/-- Definitional unfolding of `poissonDesiredState`. -/
theorem poissonDesiredState_def : poissonDesiredState =
    fun x : ℝ × ℝ ↦ Real.sin (Real.pi * x.1) * Real.sin (Real.pi * x.2) := by rfl
/-- Pointwise evaluation formula for `poissonDesiredState`. -/
@[simp, grind =] theorem poissonDesiredState_apply (x : ℝ × ℝ) :
    poissonDesiredState x = Real.sin (Real.pi * x.1) * Real.sin (Real.pi * x.2) := by rfl

private lemma memLp_poissonDesiredStateEuc :
    MemLp (fun x : E2 ↦ poissonDesiredState (x 0, x 1)) 2 μK := by
  have hcont : Continuous (fun x : E2 ↦ poissonDesiredState (x 0, x 1)) :=
    (Real.continuous_sin.comp (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0))).mul
      (Real.continuous_sin.comp (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)))
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, poissonDesiredState_apply, abs_mul]
  simpa only [one_mul] using
    mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one

/-- Desired state `ȳ` for Poisson optimal control as an element of `L²(K)`. -/
def poissonDesiredStateLp : L2K := memLp_poissonDesiredStateEuc.toLp _
/-- Almost-everywhere evaluation of `poissonDesiredStateLp` on `K`. -/
theorem poissonDesiredStateLp_ae :
    poissonDesiredStateLp =ᵐ[μK] fun x ↦ poissonDesiredState (x 0, x 1) :=
  memLp_poissonDesiredStateEuc.coeFn_toLp

/-- Wind field `w(x₁, x₂) = (2 x₂ (1 - x₁)², -2 x₁ (1 - x₂²))` for convection-diffusion. -/
def convDiffWind (x : ℝ × ℝ) : ℝ × ℝ := (2 * x.2 * (1 - x.1) ^ 2, -2 * x.1 * (1 - x.2 ^ 2))
/-- Definitional unfolding of `convDiffWind`. -/
theorem convDiffWind_def : convDiffWind =
    fun x : ℝ × ℝ ↦ (2 * x.2 * (1 - x.1) ^ 2, -2 * x.1 * (1 - x.2 ^ 2)) := by rfl
/-- Pointwise evaluation formula for `convDiffWind`. -/
@[simp, grind =] theorem convDiffWind_apply (x : ℝ × ℝ) :
    convDiffWind x = (2 * x.2 * (1 - x.1) ^ 2, -2 * x.1 * (1 - x.2 ^ 2)) := by rfl

/-- Convection-diffusion wind vector field on `EuclideanSpace ℝ (Fin 2)`. -/
def convDiffWindEuc (x : E2) : E2 :=
  WithLp.toLp 2 ![2 * x 1 * (1 - x 0) ^ 2, -2 * x 0 * (1 - x 1 ^ 2)]
/-- Definitional unfolding of `convDiffWindEuc`. -/
theorem convDiffWindEuc_def : convDiffWindEuc =
    fun x : E2 ↦ WithLp.toLp 2 ![2 * x 1 * (1 - x 0) ^ 2, -2 * x 0 * (1 - x 1 ^ 2)] := by rfl
/-- Evaluation formula for `convDiffWindEuc`. -/
@[simp, grind =] theorem convDiffWindEuc_apply (x : E2) :
    convDiffWindEuc x = WithLp.toLp 2 ![2 * x 1 * (1 - x 0) ^ 2, -2 * x 0 * (1 - x 1 ^ 2)] := by rfl
/-- Global continuity of the Euclidean convection-diffusion wind field `convDiffWindEuc`. -/
theorem continuous_convDiffWindEuc : Continuous convDiffWindEuc := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  fin_cases i <;> dsimp
  · exact (h1.const_mul 2).mul ((continuous_const.sub h0).pow 2)
  · exact (h0.const_mul (-2)).mul (continuous_const.sub (h1.pow 2))

/-- Desired state `ȳ(x₁, x₂) = exp(-64 ((x₁ - 0.5)² + (x₂ - 0.5)²))` for convection-diffusion. -/
def convDiffDesiredState (x : ℝ × ℝ) : ℝ := Real.exp (-64 * ((x.1 - 0.5) ^ 2 + (x.2 - 0.5) ^ 2))
/-- Definitional unfolding of `convDiffDesiredState`. -/
theorem convDiffDesiredState_def : convDiffDesiredState =
    fun x : ℝ × ℝ ↦ Real.exp (-64 * ((x.1 - 0.5) ^ 2 + (x.2 - 0.5) ^ 2)) := by rfl
/-- Pointwise evaluation formula for `convDiffDesiredState`. -/
@[simp, grind =] theorem convDiffDesiredState_apply (x : ℝ × ℝ) :
    convDiffDesiredState x = Real.exp (-64 * ((x.1 - 0.5) ^ 2 + (x.2 - 0.5) ^ 2)) := by rfl

private lemma memLp_convDiffDesiredStateEuc :
    MemLp (fun x : E2 ↦ convDiffDesiredState (x 0, x 1)) 2 μK := by
  have hcont : Continuous (fun x : E2 ↦ convDiffDesiredState (x 0, x 1)) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).sub continuous_const).pow 2).add
        (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).sub continuous_const).pow 2)))
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, convDiffDesiredState_apply, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x 0 - 0.5), sq_nonneg (x 1 - 0.5)])

/-- Desired state `ȳ` for convection-diffusion optimal control as an element of `L²(K)`. -/
def convDiffDesiredStateLp : L2K := memLp_convDiffDesiredStateEuc.toLp _
/-- Almost-everywhere evaluation of `convDiffDesiredStateLp` on `K`. -/
theorem convDiffDesiredStateLp_ae :
    convDiffDesiredStateLp =ᵐ[μK] fun x ↦ convDiffDesiredState (x 0, x 1) :=
  memLp_convDiffDesiredStateEuc.coeFn_toLp

/-- Diffusion coefficient `ε = 0.05` for the convection-diffusion optimal control benchmark. -/
@[expose] def convDiffDiffusion : ℝ := 0.05
/-- Definitional unfolding of `convDiffDiffusion`. -/
theorem convDiffDiffusion_def : convDiffDiffusion = 0.05 := by rfl
/-- Strict positivity of `convDiffDiffusion`. -/
theorem convDiffDiffusion_pos : 0 < convDiffDiffusion := by norm_num [convDiffDiffusion]

/-! ### 5. Weak PDE State Equations, Feasible-Set Convexity, and Non-Degenerate Witness -/

/-- Weak homogeneous-Dirichlet Poisson state equation `-Δ y = u + g` on `K = (0, 1)^2`. -/
def IsPoissonStateEq (u g : L2K) (y : H10K) : Prop :=
  IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (u + g) y
/-- Definitional unfolding of `IsPoissonStateEq`. -/
theorem isPoissonStateEq_def (u g : L2K) (y : H10K) :
    IsPoissonStateEq u g y ↔ IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (u + g) y := by rfl
/-- Variational integral characterization `∫_K ∇v · ∇y = ∫_K (u + g) v` of `IsPoissonStateEq`. -/
theorem isPoissonStateEq_iff (u g : L2K) (y : H10K) : IsPoissonStateEq u g y ↔ ∀ v : H10K,
    ∫ x in pdeSquareOpens, W1p.gradient (v : W1pK) x ⬝ᵥ W1p.gradient (y : W1pK) x =
      ∫ x in pdeSquareOpens, (u + g) x * W1p.value (v : W1pK) x :=
  isWeakSolutionDirichlet_one_zero_zero_iff (u + g) y
/-- Existence and uniqueness of the weak Poisson state `y ∈ H¹₀(K)` for any `u, g ∈ L²(K)`. -/
theorem existsUnique_poissonStateEq (u g : L2K) : ∃! y : H10K, IsPoissonStateEq u g y :=
  existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball pdeSquareOpens_subset_ball (u + g)

/-- Weak homogeneous-Dirichlet convection-diffusion state equation `-ε Δ y + w · ∇y = u + g`. -/
def IsConvDiffStateEq (ε : ℝ) (w : E2 → E2) (u g : L2K) (y : H10K) : Prop :=
  IsWeakSolutionDirichlet (fun _ ↦ ε • I2) w 0 (u + g) y
/-- Definitional unfolding of `IsConvDiffStateEq`. -/
theorem isConvDiffStateEq_def (ε : ℝ) (w : E2 → E2) (u g : L2K) (y : H10K) :
    IsConvDiffStateEq ε w u g y ↔ IsWeakSolutionDirichlet (fun _ ↦ ε • I2) w 0 (u + g) y := by rfl
/-- Integral characterization of `IsConvDiffStateEq`. -/
theorem isConvDiffStateEq_iff (ε : ℝ) (w : E2 → E2) (u g : L2K) (y : H10K) :
    IsConvDiffStateEq ε w u g y ↔ ∀ v : H10K, energyFormH1 (fun _ ↦ ε • I2) w 0 (y : W1pK)
      (v : W1pK) = ∫ x in pdeSquareOpens, (u + g) x * W1p.value (v : W1pK) x :=
  isWeakSolutionDirichlet_iff (u + g) y

/-- Benchmark convection-diffusion state equation with `ε = 0.05` and wind `convDiffWindEuc`. -/
def IsBenchmarkConvDiffStateEq (u g : L2K) (y : H10K) : Prop :=
  IsConvDiffStateEq convDiffDiffusion convDiffWindEuc u g y
/-- Definitional unfolding of `IsBenchmarkConvDiffStateEq`. -/
theorem isBenchmarkConvDiffStateEq_def (u g : L2K) (y : H10K) : IsBenchmarkConvDiffStateEq u g y ↔
    IsConvDiffStateEq convDiffDiffusion convDiffWindEuc u g y := by rfl
/-- Integral characterization of `IsBenchmarkConvDiffStateEq`. -/
theorem isBenchmarkConvDiffStateEq_iff (u g : L2K) (y : H10K) :
    IsBenchmarkConvDiffStateEq u g y ↔ ∀ v : H10K,
      energyFormH1 (fun _ ↦ convDiffDiffusion • I2) convDiffWindEuc 0 (y : W1pK) (v : W1pK) =
        ∫ x in pdeSquareOpens, (u + g) x * W1p.value (v : W1pK) x :=
  isConvDiffStateEq_iff convDiffDiffusion convDiffWindEuc u g y
/-- Essential boundedness of the benchmark convection-diffusion energy integrand on `K`. -/
theorem memLp_energyIntegrand_benchmarkConvDiff :
    MemLp (fun x ↦ energyIntegrand ((fun _ ↦ convDiffDiffusion • I2) x) (convDiffWindEuc x)
      ((0 : E2 → ℝ) x)) ⊤ μK :=
  memLp_energyIntegrand_of_continuousOn pdeSquareOpens_isBounded.isCompact_closure
    continuousOn_const continuous_convDiffWindEuc.continuousOn continuousOn_const

/-- Feasible state-control pairs `(y, u) ∈ H¹₀(K) × L²(K)` satisfying `D y - u = g` weakly
and the box constraints `u_a ≤ u ≤ u_b` a.e. on `K`. -/
def pdeOptimalControlFeasible (a : E2 → M2) (b : E2 → E2) (c : E2 → ℝ) (g : L2K) (u_a u_b : ℝ) :
    Set (H10K × L2K) :=
  {yu | IsWeakSolutionDirichlet a b c (yu.2 + g) yu.1 ∧ yu.2 ∈ pdeControlAdmissibleLp u_a u_b}
/-- Definitional unfolding of `pdeOptimalControlFeasible`. -/
theorem pdeOptimalControlFeasible_def (a : E2 → M2) (b : E2 → E2) (c : E2 → ℝ) (g : L2K)
    (u_a u_b : ℝ) : pdeOptimalControlFeasible a b c g u_a u_b =
      {yu | IsWeakSolutionDirichlet a b c (yu.2 + g) yu.1 ∧
        yu.2 ∈ pdeControlAdmissibleLp u_a u_b} := by rfl
/-- Membership characterization for `pdeOptimalControlFeasible`. -/
@[simp, grind =] theorem mem_pdeOptimalControlFeasible_iff (a : E2 → M2) (b : E2 → E2)
    (c : E2 → ℝ) (g : L2K) (u_a u_b : ℝ) (yu : H10K × L2K) :
    yu ∈ pdeOptimalControlFeasible a b c g u_a u_b ↔ IsWeakSolutionDirichlet a b c (yu.2 + g) yu.1
      ∧ yu.2 ∈ pdeControlAdmissibleLp u_a u_b := by rfl

private lemma real_convex_add (s t u₁ u₂ g : ℝ) (hst : s + t = 1) :
    s * u₁ + t * u₂ + g = s * (u₁ + g) + t * (u₂ + g) := by linear_combination -g * hst
private lemma lp_convex_add (u₁ u₂ g : L2K) {s t : ℝ} (hst : s + t = 1) :
    (s • u₁ + t • u₂) + g = s • (u₁ + g) + t • (u₂ + g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (s • u₁ + t • u₂) g, Lp.coeFn_add (s • u₁) (t • u₂),
    Lp.coeFn_smul s u₁, Lp.coeFn_smul t u₂, Lp.coeFn_add (s • (u₁ + g)) (t • (u₂ + g)),
    Lp.coeFn_smul s (u₁ + g), Lp.coeFn_smul t (u₂ + g), Lp.coeFn_add u₁ g, Lp.coeFn_add u₂ g]
    with x hL0 hL1 hLs hLt hR0 hRs hRt h1g h2g
  have hLx := hL0.trans <| congrArg (· + g x) <| hL1.trans <| congrArg₂ (· + ·)
    (hLs.trans <| smul_eq_mul s _) (hLt.trans <| smul_eq_mul t _)
  have hRx := hR0.trans <| congrArg₂ (· + ·) (hRs.trans <| (smul_eq_mul s _).trans <|
    congrArg (s * ·) h1g) (hRt.trans <| (smul_eq_mul t _).trans <| congrArg (t * ·) h2g)
  exact hLx.trans ((real_convex_add s t _ _ (g x) hst).trans hRx.symm)
private lemma dirichletForcing_convex_comb (u₁ u₂ g : L2K) (v : H10K) {s t : ℝ} (hst : s + t = 1) :
    dirichletForcing ((s • u₁ + t • u₂) + g) v =
      s * dirichletForcing (u₁ + g) v + t * dirichletForcing (u₂ + g) v :=
  (congrArg (fun f ↦ dirichletForcing f v) (lp_convex_add u₁ u₂ g hst)).trans <|
    (dirichletForcing_apply _ v).trans <| (inner_add_left _ _ _).trans <| congrArg₂ (· + ·)
      ((inner_smul_left _ _ _).trans <| congrArg₂ (· * ·) (conj_trivial s)
        (dirichletForcing_apply (u₁ + g) v).symm)
      ((inner_smul_left _ _ _).trans <| congrArg₂ (· * ·) (conj_trivial t)
        (dirichletForcing_apply (u₂ + g) v).symm)
private lemma weakSolution_convex_comb {a : E2 → M2} {b : E2 → E2} {c : E2 → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ μK) {u₁ u₂ g : L2K}
    {y₁ y₂ : H10K} (h₁ : IsWeakSolutionDirichlet a b c (u₁ + g) y₁)
    (h₂ : IsWeakSolutionDirichlet a b c (u₂ + g) y₂) {s t : ℝ} (hst : s + t = 1) :
    IsWeakSolutionDirichlet a b c ((s • u₁ + t • u₂) + g) (s • y₁ + t • y₂) := by
  refine (isWeakSolutionDirichlet_iff _ _).2 fun v ↦ ?_
  have hcoe : ((s • y₁ + t • y₂ : H10K) : W1pK) = s • (y₁ : W1pK) + t • (y₂ : W1pK) :=
    (Submodule.coe_add _ _).trans (congrArg₂ (· + ·) (Submodule.coe_smul _ _)
      (Submodule.coe_smul _ _))
  have hL := (congrArg (fun z ↦ energyFormH1 a b c z (v : W1pK)) hcoe).trans <|
    (energyFormH1_add_left hcoeff _ _ _).trans <| congrArg₂ (· + ·)
      (energyFormH1_smul_left a b c s _ _) (energyFormH1_smul_left a b c t _ _)
  exact hL.trans <| (congrArg₂ (· + ·) (congrArg (s * ·) (h₁.energyFormH1_eq_dirichletForcing v))
    (congrArg (t * ·) (h₂.energyFormH1_eq_dirichletForcing v))).trans <|
    (dirichletForcing_convex_comb u₁ u₂ g v hst).symm.trans
      (dirichletForcing_apply_eq_setIntegral _ v)

/-- Convexity of the PDE-constrained optimal control feasible set `pdeOptimalControlFeasible`. -/
theorem pdeOptimalControlFeasible_convex {a : E2 → M2} {b : E2 → E2} {c : E2 → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ μK) (g : L2K) (u_a u_b : ℝ) :
    Convex ℝ (pdeOptimalControlFeasible a b c g u_a u_b) := by
  intro yu₁ hyu₁ yu₂ hyu₂ s t hs ht hst; rw [mem_pdeOptimalControlFeasible_iff] at hyu₁ hyu₂ ⊢
  have hfst : (s • yu₁ + t • yu₂).1 = s • yu₁.1 + t • yu₂.1 :=
    (Prod.fst_add _ _).trans (congrArg₂ (· + ·) (Prod.smul_fst _ _) (Prod.smul_fst _ _))
  have hsnd : (s • yu₁ + t • yu₂).2 = s • yu₁.2 + t • yu₂.2 :=
    (Prod.snd_add _ _).trans (congrArg₂ (· + ·) (Prod.smul_snd _ _) (Prod.smul_snd _ _))
  exact ⟨(congrArg₂ (fun y u ↦ IsWeakSolutionDirichlet a b c (u + g) y) hfst hsnd).mpr
    (weakSolution_convex_comb hcoeff hyu₁.1 hyu₂.1 hst),
    pdeControlAdmissibleLp_convex u_a u_b hyu₁.2 hyu₂.2 hs ht hst⟩
/-- Convexity of the Poisson optimal control feasible set. -/
theorem poissonOptimalControlFeasible_convex (g : L2K) (u_a u_b : ℝ) :
    Convex ℝ (pdeOptimalControlFeasible (fun _ ↦ 1) 0 0 g u_a u_b) :=
  pdeOptimalControlFeasible_convex (memLp_energyIntegrand_of_continuousOn
    pdeSquareOpens_isBounded.isCompact_closure continuousOn_const continuousOn_const
    continuousOn_const) g u_a u_b
/-- Convexity of the benchmark convection-diffusion optimal control feasible set. -/
theorem convDiffOptimalControlFeasible_convex (g : L2K) (u_a u_b : ℝ) :
    Convex ℝ (pdeOptimalControlFeasible (fun _ ↦ convDiffDiffusion • I2) convDiffWindEuc
      0 g u_a u_b) :=
  pdeOptimalControlFeasible_convex memLp_energyIntegrand_benchmarkConvDiff g u_a u_b

private lemma exists_smooth_bump_lp : ∃ (φ : 𝓓(pdeSquareOpens, ℝ)) (u : L2K),
    (u =ᵐ[μK] ⇑φ) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (0 < ∫ x in pdeSquareOpens, φ x ^ 2) := by
  let c : E2 := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let b : ContDiffBump c := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hsupp : Metric.closedBall c (1 / 4) ⊆ (pdeSquareOpens : Set _) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx; rw [SetLike.mem_coe, mem_pdeSquareOpens_iff]
    have hcoord (i : Fin 2) : x i ∈ Set.Ioo (0 : ℝ) 1 := by
      have hc : c i = 1 / 2 := rfl
      have hle : |x i - 1 / 2| ≤ 1 / 4 := by
        rw [← hc, ← PiLp.sub_apply, ← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ i).trans hx
      have h := abs_le.mp hle; exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    exact ⟨hcoord 0, hcoord 1⟩
  let φ : 𝓓(pdeSquareOpens, ℝ) :=
    ⟨⇑b, b.contDiff, b.hasCompactSupport, b.tsupport_eq.trans_subset hsupp⟩
  have hb_mem : MemLp (⇑b) 2 μK := MemLp.of_bound b.continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]; exact b.le_one)
  have hpos_b : 0 < ∫ x in Metric.ball c (1 / 8), b x ^ 2 := by
    have hcongr :
        ∫ x in Metric.ball c (1 / 8), b x ^ 2 = ∫ _ in Metric.ball c (1 / 8), (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_pow]
    rw [hcongr, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume c (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hsub : Metric.ball c (1 / 8) ⊆ (pdeSquareOpens : Set _) :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)).trans hsupp)
  exact ⟨φ, hb_mem.toLp b, hb_mem.coeFn_toLp, fun _ ↦ ⟨b.nonneg, b.le_one⟩,
    hpos_b.trans_le <| setIntegral_mono_set hb_mem.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hsub)⟩

/-- Non-degenerate feasibility witness for the Poisson optimal control problem on `K = (0, 1)^2`
with control box `[-2, 1.5]` and nonzero admissible control and state `(y, u)`. -/
theorem exists_nontrivial_poissonOptimalControl_witness : ∃ (u : L2K) (y : H10K),
    u ∈ pdeControlAdmissibleLp pdeControlLowerBound pdeControlUpperBound ∧ u ≠ 0 ∧
    IsPoissonStateEq u 0 y ∧ y ≠ 0 ∧
    0 < pdeOptimalControlObjSobolev poissonDesiredStateLp 1 1 (y, u) := by
  obtain ⟨φ, u, hu_ae, hφ_b, hpos_int⟩ := exists_smooth_bump_lp
  have hu_adm : u ∈ pdeControlAdmissibleLp pdeControlLowerBound pdeControlUpperBound := by
    rw [mem_pdeControlAdmissibleLp_iff]; filter_upwards [hu_ae] with x hx; rw [hx]
    exact ⟨le_trans (by norm_num [pdeControlLowerBound]) (hφ_b x).1,
      (hφ_b x).2.trans (by norm_num [pdeControlUpperBound])⟩
  have hu_ne : u ≠ 0 := fun hu0 ↦ hpos_int.ne' <| integral_eq_zero_of_ae <| by
    filter_upwards [hu_ae, Lp.coeFn_zero ℝ 2 μK] with x hxb hx0
    have hz : (0 : ℝ) = (0 : E2 → ℝ) x := rfl
    exact (sq_eq_zero_iff.mpr <| hxb.symm.trans <|
      (congrArg (fun f : L2K ↦ f x) hu0).trans (hx0.trans hz.symm)).trans hz
  obtain ⟨y, hy, -⟩ := existsUnique_poissonStateEq u 0
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hlhs : energyFormH1 (fun _ ↦ 1) 0 0 (y : W1pK) (W1p.ofTestFunctionₗ volume
        pdeSquareOpens 2 φ) = 0 := by rw [hy0, Submodule.coe_zero, energyFormH1_zero_left]
    have hrhs : ∫ x in pdeSquareOpens, (u + 0) x * φ x = ∫ x in pdeSquareOpens, φ x ^ 2 :=
      integral_congr_ae <| hu_ae.mono fun x hx ↦ by
        dsimp only; rw [congrArg (fun f : L2K ↦ f x) (add_zero u), hx, sq]
    exact hpos_int.ne' (hrhs.symm.trans ((hy.energyFormH1_ofTestFunctionₗ φ).symm.trans hlhs))
  exact ⟨u, y, hu_adm, hu_ne, hy, hy_ne, by
    rw [pdeOptimalControlObjSobolev_apply]
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)))
      (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hu_ne)))⟩
end Papers.arxiv_2205_01633
