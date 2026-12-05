module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, "Correlated Boolean Operators for Uncertainty Logic",
   arXiv:2207.10583, https://arxiv.org/abs/2207.10583, DOI:
   https://doi.org/10.1007/978-3-031-08971-8_64. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic

/-!
# Clamped Correlated Boolean Conjunction, Fréchet Bounds, and Table 1 Completeness

Formalizes Section 1 and the algebraic core of Section 2 of Miralles-Dolz, Gray, Patelli, and
Ferson (arXiv:2207.10583):
* Table 1 completeness of all 16 unary and binary Boolean operations in terms of `∧` and `¬`;
* the 13-trial coin-toss sample vector example in Eq. (1);
* the Lucas bivariate Bernoulli model in Eq. (2) and its negative-probability counterexample;
* the Fréchet inequalities for event conjunction in Eq. (3) and feasible correlation bounds in
  Eq. (4);
* the clamped correlated conjunction `corrAnd` (Eq. (5)), its equivalence on `(0, 1)²` with the
  three-branch piecewise definition, completeness at `ρ ∈ {-1, 0, 1}`, and complement identities.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_10583

/-! ### 1. Table 1 Boolean Primitives and Completeness -/

/-- Primitive real-valued Boolean negation `¬a = 1 - a` on `{0, 1}`. -/
def boolNotReal (a : ℝ) : ℝ := 1 - a

/-- Definitional unfolding of `boolNotReal`. -/
theorem boolNotReal_def (a : ℝ) : boolNotReal a = 1 - a := by rfl

/-- Primitive real-valued Boolean conjunction `a ∧ b = a * b` on `{0, 1}`. -/
def boolAndReal (a b : ℝ) : ℝ := a * b

/-- Definitional unfolding of `boolAndReal`. -/
theorem boolAndReal_def (a b : ℝ) : boolAndReal a b = a * b := by rfl

/-- Real-valued Boolean disjunction `a ∨ b = 1 - (1 - a)(1 - b)` expressed via `∧` and `¬`. -/
def boolOrReal (a b : ℝ) : ℝ := boolNotReal (boolAndReal (boolNotReal a) (boolNotReal b))

/-- Definitional unfolding of `boolOrReal`. -/
theorem boolOrReal_def (a b : ℝ) :
    boolOrReal a b = boolNotReal (boolAndReal (boolNotReal a) (boolNotReal b)) := by rfl

/-- Real-valued Boolean `nand` (`¬(a ∧ b)`) built from `boolAndReal` and `boolNotReal`. -/
def boolNandReal (a b : ℝ) : ℝ := boolNotReal (boolAndReal a b)
/-- Real-valued Boolean `nor` (`¬(a ∨ b)`) built from `boolAndReal` and `boolNotReal`. -/
def boolNorReal (a b : ℝ) : ℝ := boolNotReal (boolOrReal a b)
/-- Real-valued Boolean `xor` (`(a ∨ b) ∧ ¬(a ∧ b)`) built from `boolAndReal` and
`boolNotReal`. -/
def boolXorReal (a b : ℝ) : ℝ := boolAndReal (boolOrReal a b) (boolNandReal a b)
/-- Real-valued Boolean `equiv` (`¬(a ⊕ b)`) built from `boolAndReal` and `boolNotReal`. -/
def boolEquivReal (a b : ℝ) : ℝ := boolNotReal (boolXorReal a b)
/-- Real-valued Boolean implication (`¬a ∨ b`) built from `boolAndReal` and `boolNotReal`. -/
def boolImpliesReal (a b : ℝ) : ℝ := boolOrReal (boolNotReal a) b
/-- Real-valued Boolean inhibition (`a ∧ ¬b`) built from `boolAndReal` and `boolNotReal`. -/
def boolInhibitReal (a b : ℝ) : ℝ := boolNotReal (boolImpliesReal a b)

/-- Indicator embedding `Bool → ℝ` sending `true ↦ 1` and `false ↦ 0`. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional unfolding of `boolToReal`. -/
theorem boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := by rfl

@[simp] theorem boolToReal_true : boolToReal true = 1 := by rfl
@[simp] theorem boolToReal_false : boolToReal false = 0 := by rfl

/-- Exact Table 1 verification: for all `a, b : Bool`, the 16 unary and binary Boolean operations
(`w₁` through `w₁₆`) built from `boolAndReal` and `boolNotReal` match Boolean truth tables. -/
theorem table1_boolean_completeness (a b : Bool) :
    (boolToReal a = boolToReal a) ∧
    (boolToReal b = boolToReal b) ∧
    (boolToReal false = 0) ∧
    (boolToReal true = 1) ∧
    (boolAndReal (boolToReal a) (boolToReal b) = boolToReal (a && b)) ∧
    (boolNotReal (boolToReal a) = boolToReal (!a)) ∧
    (boolNotReal (boolToReal b) = boolToReal (!b)) ∧
    (boolOrReal (boolToReal a) (boolToReal b) = boolToReal (a || b)) ∧
    (boolNandReal (boolToReal a) (boolToReal b) = boolToReal (!(a && b))) ∧
    (boolNorReal (boolToReal a) (boolToReal b) = boolToReal (!(a || b))) ∧
    (boolXorReal (boolToReal a) (boolToReal b) = boolToReal (xor a b)) ∧
    (boolEquivReal (boolToReal a) (boolToReal b) = boolToReal (a == b)) ∧
    (boolImpliesReal (boolToReal a) (boolToReal b) = boolToReal (!a || b)) ∧
    (boolImpliesReal (boolToReal b) (boolToReal a) = boolToReal (a || !b)) ∧
    (boolInhibitReal (boolToReal a) (boolToReal b) = boolToReal (a && !b)) ∧
    (boolInhibitReal (boolToReal b) (boolToReal a) = boolToReal (b && !a)) := by
  cases a <;> cases b <;>
    simp [boolAndReal, boolNotReal, boolOrReal, boolNandReal, boolNorReal,
      boolXorReal, boolEquivReal, boolImpliesReal, boolInhibitReal]

/-! ### 2. Eq. (1) Bit-Vector Example and Sample Correlation -/

/-- First bit vector `A` from Eq. (1) (13 trials, 8 ones). -/
def sampleVecA : Fin 13 → ℝ := ![0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1]

/-- Second bit vector `B` from Eq. (1) (13 trials, 8 ones). -/
def sampleVecB : Fin 13 → ℝ := ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1]

/-- Sample mean of `sampleVecA` equals `8 / 13` (approx `0.6154`, ~`0.6` in the paper). -/
theorem sampleVecA_mean : (∑ i : Fin 13, sampleVecA i) / 13 = 8 / 13 := by
  simp only [sampleVecA, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- Sample mean of `sampleVecB` equals `8 / 13` (approx `0.6154`, ~`0.6` in the paper). -/
theorem sampleVecB_mean : (∑ i : Fin 13, sampleVecB i) / 13 = 8 / 13 := by
  simp only [sampleVecB, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- Sample Pearson correlation of `sampleVecA` and `sampleVecB` equals `7 / 20 = 0.35`, both
directly and via `ProbabilityTheory.empiricalCorrelation`. -/
theorem sampleVec_sampleCorr :
    let mA := (∑ i : Fin 13, sampleVecA i) / 13
    let mB := (∑ i : Fin 13, sampleVecB i) / 13
    let sAB := ∑ i : Fin 13, (sampleVecA i - mA) * (sampleVecB i - mB)
    let sAA := ∑ i : Fin 13, (sampleVecA i - mA) ^ 2
    let sBB := ∑ i : Fin 13, (sampleVecB i - mB) ^ 2
    sAB / √(sAA * sBB) = 7 / 20 ∧
      empiricalCorrelation sampleVecA sampleVecB = 7 / 20 := by
  intro mA mB sAB sAA sBB
  have hmA : mA = 8 / 13 := sampleVecA_mean
  have hmB : mB = 8 / 13 := sampleVecB_mean
  have hsAB : sAB = 14 / 13 := by
    dsimp [sAB]; rw [hmA, hmB]
    simp only [sampleVecA, sampleVecB, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  have hsAA : sAA = 40 / 13 := by
    dsimp [sAA]; rw [hmA]
    simp only [sampleVecA, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  have hsBB : sBB = 40 / 13 := by
    dsimp [sBB]; rw [hmB]
    simp only [sampleVecB, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hsAB, hsAA, hsBB]
    have hsq : √((40 / 13 : ℝ) * (40 / 13)) = 40 / 13 :=
      Real.sqrt_mul_self (by norm_num)
    rw [hsq]
    norm_num
  · have hmA' : sampleMean sampleVecA = 8 / 13 := by
      rw [sampleMean_apply, Fintype.card_fin]; push_cast; exact sampleVecA_mean
    have hmB' : sampleMean sampleVecB = 8 / 13 := by
      rw [sampleMean_apply, Fintype.card_fin]; push_cast; exact sampleVecB_mean
    have hsAB0 : ∑ i : Fin 13, (sampleVecA i - 8 / 13) * (sampleVecB i - 8 / 13) = 14 / 13 := by
      dsimp [sAB] at hsAB; rwa [hmA, hmB] at hsAB
    have hsAA0 : ∑ i : Fin 13, (sampleVecA i - 8 / 13) ^ 2 = 40 / 13 := by
      dsimp [sAA] at hsAA; rwa [hmA] at hsAA
    have hsBB0 : ∑ i : Fin 13, (sampleVecB i - 8 / 13) ^ 2 = 40 / 13 := by
      dsimp [sBB] at hsBB; rwa [hmB] at hsBB
    rw [empiricalCorrelation_def, sampleCovariance_def, sampleStdDev_def, sampleStdDev_def,
      sampleVariance_def, sampleVariance_def, sampleCentralMoment_def, sampleCentralMoment_def,
      Fintype.card_fin]
    push_cast
    rw [hmA', hmB', hsAB0, hsAA0, hsBB0, Real.mul_self_sqrt (by norm_num)]
    norm_num

/-! ### 3. Lucas Model, Fréchet Bounds, and Feasible Correlation Interval -/

/-- The **Lucas bivariate Bernoulli conjunction model** (Eq. (2)):
`lucasModel u v ρ = u * v + ρ * √(u * (1 - u) * v * (1 - v))`. -/
def lucasModel (u v ρ : ℝ) : ℝ := u * v + ρ * √(u * (1 - u) * v * (1 - v))

/-- Definitional unfolding of `lucasModel`. -/
theorem lucasModel_def (u v ρ : ℝ) :
    lucasModel u v ρ = u * v + ρ * √(u * (1 - u) * v * (1 - v)) := by rfl

/-- **Counterexample to the unclamped Lucas model** (Section 1, p. 3): for `P(A) = 0.3`,
`P(B) = 0.2`, and `ρ = -1`, `lucasModel` returns a negative value (`< -0.123`). -/
theorem lucasModel_neg_counterexample :
    lucasModel (3 / 10) (2 / 10) (-1) < -123 / 1000 ∧
      lucasModel (3 / 10) (2 / 10) (-1) < 0 := by
  have hprod : (3 / 10 : ℝ) * (1 - 3 / 10) * (2 / 10) * (1 - 2 / 10) = 21 / 625 := by norm_num
  have hsqrt : (1833 / 10000 : ℝ) < √(21 / 625 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hval : lucasModel (3 / 10) (2 / 10) (-1) = 3 / 50 - √(21 / 625 : ℝ) := by
    rw [lucasModel_def, hprod]; ring
  constructor <;> linarith

/-- **Fréchet inequalities for event conjunction** (Eq. (3)):
`max(P(A) + P(B) - 1, 0) ≤ P(A ∩ B) ≤ min(P(A), P(B))`. -/
theorem frechet_event_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) :
    max (μ.real A + μ.real B - 1) 0 ≤ μ.real (A ∩ B) ∧
      μ.real (A ∩ B) ≤ min (μ.real A) (μ.real B) := by
  refine ⟨max_le ?_ measureReal_nonneg,
    le_min (measureReal_mono Set.inter_subset_left) (measureReal_mono Set.inter_subset_right)⟩
  have hunion : μ.real (A ∪ B) ≤ 1 := by
    have h := measureReal_mono (μ := μ) (Set.subset_univ (A ∪ B))
    rwa [probReal_univ] at h
  have hinc := measureReal_union_add_inter (μ := μ) (s := A) hB
  linarith

/-- Lower Fréchet–Hoeffding bound `W(u, v) = max(u + v - 1, 0)` on `ℝ`. -/
def frechetW (u v : ℝ) : ℝ := max (u + v - 1) 0

/-- Definitional unfolding of `frechetW`. -/
@[simp] theorem frechetW_def (u v : ℝ) : frechetW u v = max (u + v - 1) 0 := by rfl

/-- Upper Fréchet–Hoeffding bound `M(u, v) = min(u, v)` on `ℝ`. -/
def frechetM (u v : ℝ) : ℝ := min u v

/-- Definitional unfolding of `frechetM`. -/
@[simp] theorem frechetM_def (u v : ℝ) : frechetM u v = min u v := by rfl

/-- On `[0, 1]²`, `frechetW u v ≤ u * v`. -/
lemma frechetW_le_mul {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    frechetW u v ≤ u * v := by
  refine max_le ?_ (mul_nonneg hu.1 hv.1)
  nlinarith [hu.2, hv.2]

/-- On `[0, 1]²`, `u * v ≤ frechetM u v`. -/
lemma mul_le_frechetM {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    u * v ≤ frechetM u v := by
  refine le_min ?_ ?_
  · exact mul_le_of_le_one_right hu.1 hv.2
  · exact mul_le_of_le_one_left hv.1 hu.2

/-- On `[0, 1]²`, `frechetW u v ≤ frechetM u v`. -/
lemma frechetW_le_frechetM {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    frechetW u v ≤ frechetM u v :=
  (frechetW_le_mul hu hv).trans (mul_le_frechetM hu hv)

/-- `frechetW` maps `[0, 1]²` into `[0, 1]`. -/
lemma frechetW_mem_Icc {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    frechetW u v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith [hu.2, hv.2]) zero_le_one⟩

/-- `frechetM` maps `[0, 1]²` into `[0, 1]`. -/
lemma frechetM_mem_Icc {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    frechetM u v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min hu.1 hv.1, min_le_of_left_le hu.2⟩

/-- Negating the second coordinate turns `frechetW` into `u - frechetM u v`. -/
lemma frechetW_symm_right (u v : ℝ) : frechetW u (1 - v) = u - frechetM u v := by
  simp only [frechetW_def, frechetM_def]
  rcases le_total u v with huv | huv
  · rw [min_eq_left huv, max_eq_right (by linarith)]; ring
  · rw [min_eq_right huv, max_eq_left (by linarith)]; ring

/-- Negating the second coordinate turns `frechetM` into `u - frechetW u v`. -/
lemma frechetM_symm_right (u v : ℝ) : frechetM u (1 - v) = u - frechetW u v := by
  have h := frechetW_symm_right u (1 - v)
  simp only [sub_sub_cancel] at h
  linarith

/-- Complement identity `W(1 - u, 1 - v) = 1 - u - v + W(u, v)`. -/
lemma frechetW_symm_both (u v : ℝ) : frechetW (1 - u) (1 - v) = 1 - u - v + frechetW u v := by
  simp only [frechetW_def]
  rcases le_total (u + v) 1 with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- Complement identity `M(1 - u, 1 - v) = 1 - u - v + M(u, v)`. -/
lemma frechetM_symm_both (u v : ℝ) : frechetM (1 - u) (1 - v) = 1 - u - v + frechetM u v := by
  simp only [frechetM_def]
  rcases le_total u v with h | h
  · rw [min_eq_right (by linarith), min_eq_left h]; ring
  · rw [min_eq_left (by linarith), min_eq_right h]; ring

/-- Lower feasible Pearson correlation bound `ρ̲(u, v)` from Eq. (4). -/
def corrLower (u v : ℝ) : ℝ :=
  (frechetW u v - u * v) / √(u * (1 - u) * v * (1 - v))

/-- Upper feasible Pearson correlation bound `ρ̄(u, v)` from Eq. (4). -/
def corrUpper (u v : ℝ) : ℝ :=
  (frechetM u v - u * v) / √(u * (1 - u) * v * (1 - v))

/-- Definitional unfolding of `corrLower`. -/
theorem corrLower_def (u v : ℝ) :
    corrLower u v = (frechetW u v - u * v) / √(u * (1 - u) * v * (1 - v)) := by rfl

/-- Definitional unfolding of `corrUpper`. -/
theorem corrUpper_def (u v : ℝ) :
    corrUpper u v = (frechetM u v - u * v) / √(u * (1 - u) * v * (1 - v)) := by rfl

private lemma prod_bernVar_pos {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) : 0 < u * (1 - u) * v * (1 - v) :=
  mul_pos (mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) hv.1) (sub_pos.mpr hv.2)

private lemma sqrt_bernVar_pos {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) : 0 < √(u * (1 - u) * v * (1 - v)) :=
  Real.sqrt_pos.mpr (prod_bernVar_pos hu hv)

/-- For `u, v ∈ [0, 1]`, `corrLower u v ≤ 0` and `0 ≤ corrUpper u v`. -/
theorem corrLower_nonpos {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    corrLower u v ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (frechetW_le_mul hu hv)) (Real.sqrt_nonneg _)

/-- For `u, v ∈ [0, 1]`, `0 ≤ corrUpper u v`. -/
theorem corrUpper_nonneg {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ corrUpper u v :=
  div_nonneg (sub_nonneg.mpr (mul_le_frechetM hu hv)) (Real.sqrt_nonneg _)

/-- For `u, v ∈ (0, 1)`, `-1 ≤ corrLower u v`. -/
theorem neg_one_le_corrLower {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) : -1 ≤ corrLower u v := by
  have hs := sqrt_bernVar_pos hu hv
  rw [corrLower_def, le_div_iff₀ hs]
  have hsq : (u * v - frechetW u v) ^ 2 ≤ u * (1 - u) * v * (1 - v) := by
    rcases le_total (u + v - 1) 0 with h | h
    · rw [frechetW_def, max_eq_right h, sub_zero]
      have hid : u * (1 - u) * v * (1 - v) - (u * v) ^ 2 = u * v * (1 - (u + v)) := by ring
      nlinarith [mul_pos hu.1 hv.1]
    · rw [frechetW_def, max_eq_left h]
      have hid : u * (1 - u) * v * (1 - v) - (u * v - (u + v - 1)) ^ 2 =
          (1 - u) * (1 - v) * (u + v - 1) := by ring
      nlinarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)]
  have h1 : (u * v - frechetW u v) ≤ √(u * (1 - u) * v * (1 - v)) :=
    Real.le_sqrt_of_sq_le hsq
  linarith

/-- For `u, v ∈ (0, 1)`, `corrUpper u v ≤ 1`. -/
theorem corrUpper_le_one {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) : corrUpper u v ≤ 1 := by
  have hs := sqrt_bernVar_pos hu hv
  rw [corrUpper_def, div_le_iff₀ hs]
  have hsq : (frechetM u v - u * v) ^ 2 ≤ u * (1 - u) * v * (1 - v) := by
    rcases le_total u v with huv | huv
    · rw [frechetM_def, min_eq_left huv]
      have hid : u * (1 - u) * v * (1 - v) - (u - u * v) ^ 2 = u * (1 - v) * (v - u) := by ring
      nlinarith [mul_pos hu.1 (sub_pos.mpr hv.2)]
    · rw [frechetM_def, min_eq_right huv]
      have hid : u * (1 - u) * v * (1 - v) - (v - u * v) ^ 2 = v * (1 - u) * (u - v) := by ring
      nlinarith [mul_pos hv.1 (sub_pos.mpr hu.2)]
  have h1 : (frechetM u v - u * v) ≤ √(u * (1 - u) * v * (1 - v)) :=
    Real.le_sqrt_of_sq_le hsq
  linarith

/-- For `u, v ∈ (0, 1)`, `corrLower u v < corrUpper u v` and both lie in `[-1, 1]`. -/
theorem corrBounds_mem_Icc {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    corrLower u v ∈ Set.Icc (-1 : ℝ) 1 ∧ corrUpper u v ∈ Set.Icc (-1 : ℝ) 1 ∧
      corrLower u v < corrUpper u v := by
  refine ⟨⟨neg_one_le_corrLower hu hv, (corrLower_nonpos ⟨hu.1.le, hu.2.le⟩
      ⟨hv.1.le, hv.2.le⟩).trans (by norm_num)⟩,
    ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (corrUpper_nonneg ⟨hu.1.le, hu.2.le⟩
      ⟨hv.1.le, hv.2.le⟩), corrUpper_le_one hu hv⟩, ?_⟩
  rw [corrLower_def, corrUpper_def, div_lt_div_iff_of_pos_right (sqrt_bernVar_pos hu hv)]
  have hW_lt : frechetW u v < u * v := by
    rw [frechetW_def, max_lt_iff]
    exact ⟨by nlinarith [sub_pos.mpr hu.2, sub_pos.mpr hv.2], mul_pos hu.1 hv.1⟩
  have hlt_M : u * v < frechetM u v := by
    rw [frechetM_def, lt_min_iff]
    exact ⟨mul_lt_of_lt_one_right hu.1 hv.2, mul_lt_of_lt_one_left hv.1 hu.2⟩
  linarith

/-- Concrete feasible correlation interval example from Section 1 (p. 3):
for `P(A) = 0.3` and `P(B) = 0.2`, `S = [corrLower, corrUpper] ≈ [-0.327, 0.763]`. -/
theorem corrBounds_example_03_02 :
    (-328 / 1000 : ℝ) < corrLower (3 / 10) (2 / 10) ∧
      corrLower (3 / 10) (2 / 10) < -327 / 1000 ∧
      (763 / 1000 : ℝ) < corrUpper (3 / 10) (2 / 10) ∧
      corrUpper (3 / 10) (2 / 10) < 764 / 1000 := by
  have hprod : (3 / 10 : ℝ) * (1 - 3 / 10) * (2 / 10) * (1 - 2 / 10) = 21 / 625 := by norm_num
  have hs_lo : (1833 / 10000 : ℝ) < √(21 / 625 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : √(21 / 625 : ℝ) < 1834 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hW : frechetW (3 / 10) (2 / 10) - (3 / 10) * (2 / 10) = -3 / 50 := by
    simp [frechetW]; norm_num
  have hM : frechetM (3 / 10) (2 / 10) - (3 / 10) * (2 / 10) = 7 / 50 := by
    simp [frechetM]; norm_num
  rw [corrLower_def, corrUpper_def, hprod, hW, hM]
  have hs_pos : 0 < √(21 / 625 : ℝ) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hs_pos]; nlinarith
  · rw [div_lt_iff₀ hs_pos]; nlinarith
  · rw [lt_div_iff₀ hs_pos]; nlinarith
  · rw [div_lt_iff₀ hs_pos]; nlinarith

/-- Negating the second margin swaps `corrLower` and `-corrUpper`. -/
lemma corrLower_symm_right (u v : ℝ) : corrLower u (1 - v) = -corrUpper u v := by
  rw [corrLower_def, corrUpper_def, frechetW_symm_right]
  have hid : u * (1 - u) * (1 - v) * (1 - (1 - v)) = u * (1 - u) * v * (1 - v) := by ring
  rw [hid, ← neg_div]
  congr 1; ring

/-- Negating the second margin swaps `corrUpper` and `-corrLower`. -/
lemma corrUpper_symm_right (u v : ℝ) : corrUpper u (1 - v) = -corrLower u v := by
  have h := corrLower_symm_right u (1 - v)
  simp only [sub_sub_cancel] at h
  linarith

/-- Joint negation of both margins leaves `corrLower` invariant. -/
lemma corrLower_symm_both (u v : ℝ) : corrLower (1 - u) (1 - v) = corrLower u v := by
  rw [corrLower_def, corrLower_def, frechetW_symm_both]
  have hid : (1 - u) * (1 - (1 - u)) * (1 - v) * (1 - (1 - v)) =
      u * (1 - u) * v * (1 - v) := by ring
  rw [hid]
  congr 1; ring

/-- Joint negation of both margins leaves `corrUpper` invariant. -/
lemma corrUpper_symm_both (u v : ℝ) : corrUpper (1 - u) (1 - v) = corrUpper u v := by
  rw [corrUpper_def, corrUpper_def, frechetM_symm_both]
  have hid : (1 - u) * (1 - (1 - u)) * (1 - v) * (1 - (1 - v)) =
      u * (1 - u) * v * (1 - v) := by ring
  rw [hid]
  congr 1; ring

/-! ### 4. Clamped Correlated Conjunction `corrAnd` (Eq. (5) & Section 2) -/

/-- The **clamped correlated Boolean conjunction** `C_ρ(u, v)` (Eq. (5) / Section 2):
`max(W(u, v), min(M(u, v), u * v + ρ * √(u * (1 - u) * v * (1 - v))))`.
Agrees with the three-branch ratio definition on `(0, 1)²` and extends continuously to `[0, 1]²`. -/
def corrAnd (ρ u v : ℝ) : ℝ := max (frechetW u v) (min (frechetM u v) (lucasModel u v ρ))

/-- Definitional unfolding of `corrAnd`. -/
theorem corrAnd_def (ρ u v : ℝ) :
    corrAnd ρ u v = max (frechetW u v) (min (frechetM u v) (lucasModel u v ρ)) := by rfl

/-- On `(0, 1)²`, `corrAnd ρ u v` equals the exact three-branch piecewise formula of Eq. (5) and
Section 2. -/
theorem corrAnd_eq_piecewise {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (ρ : ℝ) :
    corrAnd ρ u v =
      if ρ ≤ corrLower u v then frechetW u v
      else if corrUpper u v ≤ ρ then frechetM u v
      else lucasModel u v ρ := by
  have hs := sqrt_bernVar_pos hu hv
  have hWM := frechetW_le_frechetM ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
  have hle_W : ρ ≤ corrLower u v ↔ lucasModel u v ρ ≤ frechetW u v := by
    rw [corrLower_def, le_div_iff₀ hs, lucasModel_def]
    constructor <;> intro h <;> linarith
  have hM_le : corrUpper u v ≤ ρ ↔ frechetM u v ≤ lucasModel u v ρ := by
    rw [corrUpper_def, div_le_iff₀ hs, lucasModel_def]
    constructor <;> intro h <;> linarith
  rw [corrAnd_def]
  split_ifs with h1 h2
  · have hl : lucasModel u v ρ ≤ frechetW u v := hle_W.mp h1
    rw [min_eq_right (hl.trans hWM), max_eq_left hl]
  · have hm : frechetM u v ≤ lucasModel u v ρ := hM_le.mp h2
    rw [min_eq_left hm, max_eq_right hWM]
  · have hl_gt : frechetW u v < lucasModel u v ρ := lt_of_not_ge (hle_W.not.mp h1)
    have hm_lt : lucasModel u v ρ < frechetM u v := lt_of_not_ge (hM_le.not.mp h2)
    rw [min_eq_right hm_lt.le, max_eq_right hl_gt.le]

/-- Symmetry of `corrAnd` in its two probability arguments. -/
theorem corrAnd_comm (ρ u v : ℝ) : corrAnd ρ u v = corrAnd ρ v u := by
  simp only [corrAnd_def, frechetW_def, frechetM_def, lucasModel_def]
  have h1 : u + v - 1 = v + u - 1 := by ring
  have h2 : min u v = min v u := min_comm u v
  have h3 : u * v = v * u := mul_comm u v
  have h4 : u * (1 - u) * v * (1 - v) = v * (1 - v) * u * (1 - u) := by ring
  rw [h1, h2, h3, h4]

/-- Fréchet–Hoeffding lower bound `W(u, v) ≤ corrAnd ρ u v` holds everywhere on `[0, 1]²`. -/
theorem frechetW_le_corrAnd (ρ u v : ℝ) : frechetW u v ≤ corrAnd ρ u v :=
  le_max_left _ _

/-- Fréchet–Hoeffding upper bound `corrAnd ρ u v ≤ M(u, v)` holds on `[0, 1]²`. -/
theorem corrAnd_le_frechetM (ρ : ℝ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd ρ u v ≤ frechetM u v :=
  max_le (frechetW_le_frechetM hu hv) (min_le_left _ _)

/-- `corrAnd ρ` maps `[0, 1]²` into `[0, 1]` for every `ρ : ℝ`. -/
theorem corrAnd_mem_Icc (ρ : ℝ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd ρ u v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(frechetW_mem_Icc hu hv).1.trans (frechetW_le_corrAnd ρ u v),
    (corrAnd_le_frechetM ρ hu hv).trans (frechetM_mem_Icc hu hv).2⟩

/-- Groundedness along `v = 0` for `u ∈ [0, 1]`. -/
@[simp] theorem corrAnd_zero_right (ρ : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    corrAnd ρ u 0 = 0 := by
  have h1 := frechetW_le_corrAnd ρ u 0
  have h2 := corrAnd_le_frechetM ρ hu ⟨le_rfl, zero_le_one⟩
  simp only [frechetW_def, add_zero, frechetM_def, min_eq_right hu.1,
    max_eq_right (sub_nonpos.mpr hu.2)] at h1 h2
  exact le_antisymm h2 h1

/-- Groundedness along `u = 0` for `v ∈ [0, 1]`. -/
@[simp] theorem corrAnd_zero_left (ρ : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    corrAnd ρ 0 v = 0 := by
  rw [corrAnd_comm]; exact corrAnd_zero_right ρ hv

/-- Uniform marginal along `v = 1` for `u ∈ [0, 1]`. -/
@[simp] theorem corrAnd_one_right (ρ : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    corrAnd ρ u 1 = u := by
  have h1 := frechetW_le_corrAnd ρ u 1
  have h2 := corrAnd_le_frechetM ρ hu ⟨zero_le_one, le_rfl⟩
  simp only [frechetW_def, add_sub_cancel_right, max_eq_left hu.1, frechetM_def,
    min_eq_left hu.2] at h1 h2
  exact le_antisymm h2 h1

/-- Uniform marginal along `u = 1` for `v ∈ [0, 1]`. -/
@[simp] theorem corrAnd_one_left (ρ : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    corrAnd ρ 1 v = v := by
  rw [corrAnd_comm]; exact corrAnd_one_right ρ hv

/-- At `ρ = 0` (independence), `corrAnd 0 u v = u * v` on `[0, 1]²`. -/
@[simp] theorem corrAnd_zero {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd 0 u v = u * v := by
  simp only [corrAnd_def, lucasModel_def, zero_mul, add_zero]
  rw [min_eq_right (mul_le_frechetM hu hv), max_eq_right (frechetW_le_mul hu hv)]

/-- At `ρ ≤ -1` (in particular `ρ = -1`), `corrAnd ρ u v = W(u, v)` on `[0, 1]²`. -/
theorem corrAnd_of_le_neg_one {ρ : ℝ} (hρ : ρ ≤ -1) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd ρ u v = frechetW u v := by
  have hle : lucasModel u v ρ ≤ frechetW u v := by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp [lucasModel_def, frechetW_def, sub_nonpos.mpr hv.2]
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp [lucasModel_def, frechetW_def, hv.1]
    rcases eq_or_lt_of_le hv.1 with rfl | hv0
    · simp [lucasModel_def, frechetW_def, sub_nonpos.mpr hu.2]
    rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · simp [lucasModel_def, frechetW_def, hu.1]
    have hlow := neg_one_le_corrLower ⟨hu0, hu1⟩ ⟨hv0, hv1⟩
    have hs := sqrt_bernVar_pos ⟨hu0, hu1⟩ ⟨hv0, hv1⟩
    have hρ' : ρ ≤ corrLower u v := hρ.trans hlow
    rw [corrLower_def, le_div_iff₀ hs] at hρ'
    rw [lucasModel_def]; linarith
  rw [corrAnd_def, min_eq_right (hle.trans (frechetW_le_frechetM hu hv)), max_eq_left hle]

/-- At `ρ = -1`, `corrAnd (-1) u v = W(u, v)` on `[0, 1]²`. -/
@[simp] theorem corrAnd_neg_one {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd (-1) u v = frechetW u v :=
  corrAnd_of_le_neg_one le_rfl hu hv

/-- At `1 ≤ ρ` (in particular `ρ = 1`), `corrAnd ρ u v = M(u, v)` on `[0, 1]²`. -/
theorem corrAnd_of_one_le {ρ : ℝ} (hρ : 1 ≤ ρ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd ρ u v = frechetM u v := by
  have hge : frechetM u v ≤ lucasModel u v ρ := by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp [lucasModel_def, frechetM_def, min_eq_left hv.1]
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp [lucasModel_def, frechetM_def, min_eq_right hv.2]
    rcases eq_or_lt_of_le hv.1 with rfl | hv0
    · simp [lucasModel_def, frechetM_def, min_eq_right hu.1]
    rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · simp [lucasModel_def, frechetM_def, min_eq_left hu.2]
    have hup := corrUpper_le_one ⟨hu0, hu1⟩ ⟨hv0, hv1⟩
    have hs := sqrt_bernVar_pos ⟨hu0, hu1⟩ ⟨hv0, hv1⟩
    have hρ' : corrUpper u v ≤ ρ := hup.trans hρ
    rw [corrUpper_def, div_le_iff₀ hs] at hρ'
    rw [lucasModel_def]; linarith
  rw [corrAnd_def, min_eq_left hge, max_eq_right (frechetW_le_frechetM hu hv)]

/-- At `ρ = 1`, `corrAnd 1 u v = M(u, v)` on `[0, 1]²`. -/
@[simp] theorem corrAnd_one {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd 1 u v = frechetM u v :=
  corrAnd_of_one_le le_rfl hu hv

private lemma sub_min_eq_max_sub (u a b : ℝ) : u - min a b = max (u - a) (u - b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

private lemma sub_max_eq_min_sub (u a b : ℝ) : u - max a b = min (u - a) (u - b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

private lemma max_min_eq_min_max {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    max a (min b x) = min b (max a x) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Complement–correlation reflection in the second coordinate (Section 3):
`corrAnd (-ρ) u (1 - v) = u - corrAnd ρ u v` for `u, v ∈ [0, 1]`. -/
theorem corrAnd_neg_right (ρ : ℝ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd (-ρ) u (1 - v) = u - corrAnd ρ u v := by
  simp only [corrAnd_def, frechetW_symm_right, frechetM_symm_right]
  have hluc : lucasModel u (1 - v) (-ρ) = u - lucasModel u v ρ := by
    simp only [lucasModel_def]
    have hid : u * (1 - u) * (1 - v) * (1 - (1 - v)) = u * (1 - u) * v * (1 - v) := by ring
    rw [hid]; ring
  rw [hluc, sub_max_eq_min_sub, sub_min_eq_max_sub,
    max_min_eq_min_max (sub_le_sub_left (frechetW_le_frechetM hu hv) u)]

/-- Complement–correlation reflection in the first coordinate (Section 3):
`corrAnd (-ρ) (1 - u) v = v - corrAnd ρ u v` for `u, v ∈ [0, 1]`. -/
theorem corrAnd_neg_left (ρ : ℝ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrAnd (-ρ) (1 - u) v = v - corrAnd ρ u v := by
  rw [corrAnd_comm, corrAnd_neg_right ρ hv hu, corrAnd_comm]

/-- Double-complement (radial symmetry) identity (Section 3):
`corrAnd ρ (1 - u) (1 - v) = 1 - u - v + corrAnd ρ u v` for `u, v ∈ [0, 1]`. -/
theorem corrAnd_one_sub_one_sub (ρ : ℝ) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    corrAnd ρ (1 - u) (1 - v) = 1 - u - v + corrAnd ρ u v := by
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
  have h := corrAnd_neg_left (-ρ) hu hv'
  rw [neg_neg, corrAnd_neg_right ρ hu hv] at h
  linarith

/-- Continuity of `(u, v) ↦ corrAnd ρ u v` on `[0, 1]²` (in fact on `ℝ × ℝ`). -/
theorem continuous_corrAnd (ρ : ℝ) : Continuous (fun p : ℝ × ℝ ↦ corrAnd ρ p.1 p.2) := by
  unfold corrAnd frechetW frechetM lucasModel
  exact ((continuous_fst.add continuous_snd |>.sub continuous_const).max continuous_const).max
    ((continuous_fst.min continuous_snd).min ((continuous_fst.mul continuous_snd).add
      (continuous_const.mul (((continuous_fst.mul (continuous_const.sub continuous_fst)).mul
        continuous_snd |>.mul (continuous_const.sub continuous_snd)).sqrt))))

end Papers.arxiv_2207_10583
