module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Zachary Stevens,
   "Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations",
   arXiv:2206.02905, https://arxiv.org/abs/2206.02905. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02905.AdjointError
public import Papers.arxiv_2206_02905.ODEExamples
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Step-by-Step Well-Posedness of Continuous Galerkin `cG(1)` Linear ODEs (`arXiv:2206.02905`)

This module proves step-by-step existence, nodal uniqueness, sufficient invertibility conditions,
piecewise temporal DWR error decomposition, and multi-step non-degenerate witnesses for the
first-order Continuous Galerkin (`cG(1)`) linear ODE method
(`IsContinuousGalerkinLinearODESolutionP1`) in Jehanzeb Chaudhry and Zachary Stevens,
*Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations* (`arXiv:2206.02905`),
verified under standard Lean axioms.

## Main declarations

- Piecewise-linear grid interpolation and continuous Lagrange finite element membership:
  `Papers.arxiv_2206_02905.piecewiseLinearOnGrid`,
  `Papers.arxiv_2206_02905.piecewiseLinearOnGrid_def`,
  `Papers.arxiv_2206_02905.piecewiseLinearOnGrid_apply`,
  `Papers.arxiv_2206_02905.continuous_piecewiseLinearOnGrid`,
  `Papers.arxiv_2206_02905.piecewiseLinearOnGrid_node`,
  `Papers.arxiv_2206_02905.piecewiseLinearOnGrid_eq_on_Icc`,
  `Papers.arxiv_2206_02905.piecewiseLinearOnGrid_mem_continuousLagrangeFESpace`,
  `Papers.arxiv_2206_02905.piecewiseLinearOnGrid_ofLp_mem_continuousLagrangeFESpace`,
  `Papers.arxiv_2206_02905.hasDerivAt_piecewiseLinearOnGrid_Ioo`.
- Crank–Nicolson nodal recurrence, existence, and nodal uniqueness:
  `Papers.arxiv_2206_02905.cgP1NodalValues`,
  `Papers.arxiv_2206_02905.cgP1NodalValues_zero`,
  `Papers.arxiv_2206_02905.cgP1NodalValues_succ`,
  `Papers.arxiv_2206_02905.cgP1NodalValues_def`,
  `Papers.arxiv_2206_02905.piecewiseSlopeOnGrid`,
  `Papers.arxiv_2206_02905.piecewiseSlopeOnGrid_def`,
  `Papers.arxiv_2206_02905.piecewiseSlopeOnGrid_apply`,
  `Papers.arxiv_2206_02905.piecewiseSlopeOnGrid_eq_on_Ioo`,
  `Papers.arxiv_2206_02905.exists_isContinuousGalerkinLinearODESolutionP1`,
  `Papers.arxiv_2206_02905.eq_nodes_of_isContinuousGalerkinLinearODESolutionP1`.
- Sufficient invertibility corollaries and `q = 1` equivalence:
  `Papers.arxiv_2206_02905.exists_isContinuousGalerkinLinearODESolutionP1_of_norm_lt`,
  `Papers.arxiv_2206_02905.exists_isContinuousGalerkinLinearODESolutionP1_of_accretive`,
  `Papers.arxiv_2206_02905.isUnit_id_add_smul_harmonicOscillatorMatrix`,
  `Papers.arxiv_2206_02905.exists_isContinuousGalerkinLinearODESolutionP1_harmonicOscillator`,
  `Papers.arxiv_2206_02905.isContinuousGalerkinODESolution_one_affine_iff`.
- Piecewise temporal DWR error decomposition and multi-step `NStar = 2` witness:
  `Papers.arxiv_2206_02905.continuousGalerkinP1_temporal_error_decomposition`,
  `Papers.arxiv_2206_02905.exists_continuousGalerkinP1_error_witness`.

## Source correspondence

- `main.tex` (`arXiv:2206.02905`), Section 5.1 (`main.tex:540-565`):
  continuous Lagrange finite element space `𝒫_h^1`, Continuous Galerkin `cG(q)` at `q = 1`, and
  the `cG(1)` linear ODE scheme `IsContinuousGalerkinLinearODESolutionP1` (Crank–Nicolson
  time-stepping).
- `main.tex:279-311` (`Theorem 3.2`): piecewise temporal Dual Weighted Residual
  (DWR) error decomposition for `cG(1)` trajectories.
- `main.tex:568-615` (`Section 5.2`): unconditional
  step-by-step well-posedness of `cG(1)` for the damped harmonic oscillator across all step sizes.
-/

public section

namespace Papers.arxiv_2206_02905

open MeasureTheory Finset Set TopologicalSpace Filter
open scoped RealInnerProductSpace Topology

/-! ### 1. Piecewise-Linear Grid Interpolation and Finite Element Membership -/

section PiecewiseLinear

/-- Continuous piecewise-linear interpolant on a temporal grid `tGrid 0, ..., tGrid NStar`
taking values `vals k` at `tGrid k`:
`U(t) = vals 0 + ∑ n < NStar, max 0 (min 1 ((t - t_n) / (t_{n+1} - t_n))) •`
`(vals (n + 1) - vals n)`. -/
@[expose] noncomputable def piecewiseLinearOnGrid {E : Type*} [AddCommGroup E] [Module ℝ E]
    (NStar : ℕ) (tGrid : ℕ → ℝ) (vals : ℕ → E) (t : ℝ) : E :=
  vals 0 + ∑ n ∈ Finset.range NStar,
    max 0 (min 1 ((t - tGrid n) / (tGrid (n + 1) - tGrid n))) • (vals (n + 1) - vals n)

lemma piecewiseLinearOnGrid_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (NStar : ℕ) (tGrid : ℕ → ℝ) (vals : ℕ → E) :
    piecewiseLinearOnGrid NStar tGrid vals = fun t ↦
      vals 0 + ∑ n ∈ Finset.range NStar,
        max 0 (min 1 ((t - tGrid n) / (tGrid (n + 1) - tGrid n))) • (vals (n + 1) - vals n) :=
  rfl

@[simp, grind =]
lemma piecewiseLinearOnGrid_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (NStar : ℕ) (tGrid : ℕ → ℝ) (vals : ℕ → E) (t : ℝ) :
    piecewiseLinearOnGrid NStar tGrid vals t =
      vals 0 + ∑ n ∈ Finset.range NStar,
        max 0 (min 1 ((t - tGrid n) / (tGrid (n + 1) - tGrid n))) • (vals (n + 1) - vals n) :=
  rfl

private lemma tGrid_le_of_le {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ NStar) :
    tGrid a ≤ tGrid b := by
  induction b with
  | zero =>
    obtain rfl := Nat.le_zero.mp hab
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hb)).trans
        (htStrict k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hb)).le

private lemma sum_range_step_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {NStar m : ℕ} (hm : m < NStar) (vals : ℕ → E) (w : ℕ → ℝ)
    (hlt : ∀ n < m, w n = 1) (hgt : ∀ n, m < n → n < NStar → w n = 0) :
    vals 0 + ∑ n ∈ Finset.range NStar, w n • (vals (n + 1) - vals n) =
      vals m + w m • (vals (m + 1) - vals m) := by
  have hsplit := (Finset.sum_range_add_sum_Ico
    (fun n ↦ w n • (vals (n + 1) - vals n)) (Nat.succ_le_of_lt hm)).symm
  have htail : ∑ n ∈ Finset.Ico (m + 1) NStar, w n • (vals (n + 1) - vals n) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    rw [hgt n (Nat.lt_of_succ_le hn.1) hn.2, zero_smul]
  have hhead : ∑ n ∈ Finset.range m, w n • (vals (n + 1) - vals n) = vals m - vals 0 := by
    have hcongr : ∑ n ∈ Finset.range m, w n • (vals (n + 1) - vals n) =
        ∑ n ∈ Finset.range m, (vals (n + 1) - vals n) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hlt n (Finset.mem_range.mp hn), one_smul]
    rw [hcongr, Finset.sum_range_sub vals m]
  rw [hsplit, htail, add_zero, Finset.sum_range_succ, hhead]
  abel

/-- `piecewiseLinearOnGrid` is globally continuous on `ℝ`. -/
theorem continuous_piecewiseLinearOnGrid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (NStar : ℕ) (tGrid : ℕ → ℝ) (vals : ℕ → E) :
    Continuous (piecewiseLinearOnGrid NStar tGrid vals) := by
  rw [piecewiseLinearOnGrid_def]
  have hsum : Continuous (fun t : ℝ ↦ ∑ n ∈ Finset.range NStar,
      max 0 (min 1 ((t - tGrid n) / (tGrid (n + 1) - tGrid n))) • (vals (n + 1) - vals n)) := by
    induction Finset.range NStar using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hlin : Continuous (fun t : ℝ ↦ (t - tGrid a) / (tGrid (a + 1) - tGrid a)) :=
        (continuous_id.sub continuous_const).div_const _
      exact ((continuous_const.max (continuous_const.min hlin)).smul continuous_const).add ih
  exact continuous_const.add hsum

/-- On each subinterval `[tGrid m, tGrid (m + 1)]`, `piecewiseLinearOnGrid` reduces to the
affine interpolant between `vals m` and `vals (m + 1)`. -/
theorem piecewiseLinearOnGrid_eq_on_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {NStar : ℕ} {tGrid : ℕ → ℝ} (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (vals : ℕ → E) {m : ℕ} (hm : m < NStar) {t : ℝ}
    (ht : t ∈ Icc (tGrid m) (tGrid (m + 1))) :
    piecewiseLinearOnGrid NStar tGrid vals t =
      vals m + ((t - tGrid m) / (tGrid (m + 1) - tGrid m)) • (vals (m + 1) - vals m) := by
  rw [piecewiseLinearOnGrid_apply]
  let w : ℕ → ℝ := fun n ↦ max 0 (min 1 ((t - tGrid n) / (tGrid (n + 1) - tGrid n)))
  have hlt : ∀ n < m, w n = 1 := by
    intro n hnm
    have hnN : n < NStar := hnm.trans hm
    have hk : 0 < tGrid (n + 1) - tGrid n := sub_pos.mpr (htStrict n hnN)
    have hle : tGrid (n + 1) ≤ t :=
      (tGrid_le_of_le htStrict (Nat.succ_le_of_lt hnm) hm.le).trans ht.1
    have hge1 : 1 ≤ (t - tGrid n) / (tGrid (n + 1) - tGrid n) :=
      (one_le_div hk).mpr (by linarith)
    dsimp [w]
    rw [min_eq_left hge1, max_eq_right zero_le_one]
  have hgt : ∀ n, m < n → n < NStar → w n = 0 := by
    intro n hmn hnN
    have hk : 0 < tGrid (n + 1) - tGrid n := sub_pos.mpr (htStrict n hnN)
    have hle : t ≤ tGrid n :=
      ht.2.trans (tGrid_le_of_le htStrict (Nat.succ_le_of_lt hmn) hnN.le)
    have hle0 : (t - tGrid n) / (tGrid (n + 1) - tGrid n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hk.le
    dsimp [w]
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  have hwm : w m = (t - tGrid m) / (tGrid (m + 1) - tGrid m) := by
    have hk : 0 < tGrid (m + 1) - tGrid m := sub_pos.mpr (htStrict m hm)
    have h0 : 0 ≤ (t - tGrid m) / (tGrid (m + 1) - tGrid m) :=
      div_nonneg (sub_nonneg.mpr ht.1) hk.le
    have h1 : (t - tGrid m) / (tGrid (m + 1) - tGrid m) ≤ 1 :=
      (div_le_one hk).mpr (sub_le_sub_right ht.2 _)
    dsimp [w]
    rw [min_eq_right h1, max_eq_right h0]
  simpa only [w, hwm] using sum_range_step_weights hm vals w hlt hgt

/-- `piecewiseLinearOnGrid` interpolates the nodal values `vals k` at every grid point
`tGrid k` for `k ≤ NStar`. -/
theorem piecewiseLinearOnGrid_node {E : Type*} [AddCommGroup E] [Module ℝ E]
    {NStar : ℕ} {tGrid : ℕ → ℝ} (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (vals : ℕ → E) {k : ℕ} (hk : k ≤ NStar) :
    piecewiseLinearOnGrid NStar tGrid vals (tGrid k) = vals k := by
  cases k with
  | zero =>
    rw [piecewiseLinearOnGrid_apply]
    have hzero : ∑ n ∈ Finset.range NStar,
        max 0 (min 1 ((tGrid 0 - tGrid n) / (tGrid (n + 1) - tGrid n))) •
          (vals (n + 1) - vals n) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnN : n < NStar := Finset.mem_range.mp hn
      have hpos : 0 < tGrid (n + 1) - tGrid n := sub_pos.mpr (htStrict n hnN)
      have hle0 : (tGrid 0 - tGrid n) / (tGrid (n + 1) - tGrid n) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (tGrid_le_of_le htStrict (Nat.zero_le n) hnN.le)) hpos.le
      rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0, zero_smul]
    rw [hzero, add_zero]
  | succ m =>
    have hm : m < NStar := Nat.lt_of_succ_le hk
    have hmem : tGrid (m + 1) ∈ Icc (tGrid m) (tGrid (m + 1)) :=
      ⟨(htStrict m hm).le, le_rfl⟩
    rw [piecewiseLinearOnGrid_eq_on_Icc htStrict vals hm hmem,
      div_self (sub_ne_zero.mpr (htStrict m hm).ne'), one_smul]
    abel

/-- Every real-valued `piecewiseLinearOnGrid` lies in the degree-`1` continuous Lagrange finite
element space `continuousLagrangeFESpace ℝ (Icc (tGrid 0) (tGrid NStar)) ... 1`. -/
theorem piecewiseLinearOnGrid_mem_continuousLagrangeFESpace
    {NStar : ℕ} {tGrid : ℕ → ℝ} (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (vals : ℕ → ℝ) :
    piecewiseLinearOnGrid NStar tGrid vals ∈
      continuousLagrangeFESpace ℝ (Icc (tGrid 0) (tGrid NStar))
        {Icc (tGrid n) (tGrid (n + 1)) | n < NStar} 1 := by
  rw [mem_continuousLagrangeFESpace_iff]
  refine ⟨(continuous_piecewiseLinearOnGrid NStar tGrid vals).continuousOn, ?_⟩
  rintro τ ⟨m, hm, rfl⟩
  let c₀ : ℝ := vals m
  let c₁ : ℝ := (vals (m + 1) - vals m) / (tGrid (m + 1) - tGrid m)
  let p : ℝ → ℝ := fun t ↦ c₀ + c₁ * (t - tGrid m)
  refine ⟨p, ?_, fun t ht ↦ ?_⟩
  · rw [Polynomial.mem_polyFunSubmodule_real_iff]
    let P : Polynomial ℝ := Polynomial.C (c₀ - c₁ * tGrid m) + Polynomial.C c₁ * Polynomial.X
    refine ⟨P, Polynomial.mem_degreeLE.mpr ?_, fun t ↦ ?_⟩
    · refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1))
      · exact Polynomial.degree_C_mul_X_le c₁
    · simp only [p, P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]
      ring
  · rw [piecewiseLinearOnGrid_eq_on_Icc htStrict vals hm ht, smul_eq_mul]
    dsimp [p, c₀, c₁]
    ring

/-- Each coordinate function `t ↦ (piecewiseLinearOnGrid NStar tGrid vals t).ofLp i` of an
`ℝ^d`-valued piecewise-linear grid interpolant belongs to the degree-`1` continuous Lagrange
finite element space. -/
theorem piecewiseLinearOnGrid_ofLp_mem_continuousLagrangeFESpace {d : ℕ}
    {NStar : ℕ} {tGrid : ℕ → ℝ} (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (vals : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (fun t ↦ (piecewiseLinearOnGrid NStar tGrid vals t).ofLp i) ∈
      continuousLagrangeFESpace ℝ (Icc (tGrid 0) (tGrid NStar))
        {Icc (tGrid n) (tGrid (n + 1)) | n < NStar} 1 := by
  have heq : (fun t ↦ (piecewiseLinearOnGrid NStar tGrid vals t).ofLp i) =
      piecewiseLinearOnGrid NStar tGrid (fun n ↦ (vals n).ofLp i) := by
    funext t
    simp [piecewiseLinearOnGrid_apply]
  rw [heq]
  exact piecewiseLinearOnGrid_mem_continuousLagrangeFESpace htStrict _

/-- On each open grid subinterval `(tGrid m, tGrid (m + 1))`, `piecewiseLinearOnGrid` is
differentiable with constant slope `(tGrid (m + 1) - tGrid m)⁻¹ • (vals (m + 1) - vals m)`. -/
theorem hasDerivAt_piecewiseLinearOnGrid_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (vals : ℕ → E) {m : ℕ} (hm : m < NStar) {t : ℝ}
    (ht : t ∈ Ioo (tGrid m) (tGrid (m + 1))) :
    HasDerivAt (piecewiseLinearOnGrid NStar tGrid vals)
      ((tGrid (m + 1) - tGrid m)⁻¹ • (vals (m + 1) - vals m)) t := by
  let g : ℝ → E := fun s ↦
    vals m + ((s - tGrid m) / (tGrid (m + 1) - tGrid m)) • (vals (m + 1) - vals m)
  have hg : HasDerivAt g ((tGrid (m + 1) - tGrid m)⁻¹ • (vals (m + 1) - vals m)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - tGrid m) / (tGrid (m + 1) - tGrid m))
        ((tGrid (m + 1) - tGrid m)⁻¹) t := by
      simpa using ((hasDerivAt_id t).sub_const (tGrid m)).div_const (tGrid (m + 1) - tGrid m)
    simpa [g] using (h1.smul_const (vals (m + 1) - vals m)).const_add (vals m)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact piecewiseLinearOnGrid_eq_on_Icc htStrict vals hm (Ioo_subset_Icc_self hs)

end PiecewiseLinear

/-! ### 2. Crank–Nicolson Nodal Recurrence, Existence, and Nodal Uniqueness -/

section CrankNicolson

/-- Step-by-step Crank–Nicolson nodal recurrence for `cG(1)` applied to `u' = f̃(t) - A u`:
`u_{n+1} = (I + (k_n / 2) A)⁻¹ ((u_n - (k_n / 2) A u_n) + ∫ t in tGrid n..tGrid (n + 1), fTilde t)`,
where `k_n = tGrid (n + 1) - tGrid n`. -/
@[expose] noncomputable def cgP1NodalValues {d : ℕ}
    (fTilde : ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (tGrid : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => u₀
  | n + 1 =>
    let u_n := cgP1NodalValues fTilde A tGrid u₀ n
    let k_n := tGrid (n + 1) - tGrid n
    let lhs := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + (k_n / 2) • A
    let rhs := (u_n - ((k_n / 2) • A) u_n) + ∫ t in tGrid n..tGrid (n + 1), fTilde t
    @dite (EuclideanSpace ℝ (Fin d)) (IsUnit lhs) (Classical.propDecidable _)
      (fun h ↦ (↑(h.unit⁻¹) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) rhs)
      (fun _ ↦ 0)

@[simp, grind =]
lemma cgP1NodalValues_zero {d : ℕ}
    (fTilde : ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (tGrid : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    cgP1NodalValues fTilde A tGrid u₀ 0 = u₀ :=
  rfl

lemma cgP1NodalValues_succ {d : ℕ}
    (fTilde : ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (tGrid : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hInv : IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
      ((tGrid (n + 1) - tGrid n) / 2) • A)) :
    cgP1NodalValues fTilde A tGrid u₀ (n + 1) =
      (↑(hInv.unit⁻¹) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        ((cgP1NodalValues fTilde A tGrid u₀ n -
          (((tGrid (n + 1) - tGrid n) / 2) • A) (cgP1NodalValues fTilde A tGrid u₀ n)) +
          ∫ t in tGrid n..tGrid (n + 1), fTilde t) := by
  classical
  dsimp only [cgP1NodalValues]
  exact dite_eq_left hInv

lemma cgP1NodalValues_def {d : ℕ}
    (fTilde : ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (tGrid : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    cgP1NodalValues fTilde A tGrid u₀ = Nat.rec u₀ fun n u_n ↦
      let k_n := tGrid (n + 1) - tGrid n
      let lhs := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + (k_n / 2) • A
      let rhs := (u_n - ((k_n / 2) • A) u_n) + ∫ t in tGrid n..tGrid (n + 1), fTilde t
      @dite (EuclideanSpace ℝ (Fin d)) (IsUnit lhs) (Classical.propDecidable _)
        (fun h ↦ (↑(h.unit⁻¹) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) rhs)
        (fun _ ↦ 0) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [cgP1NodalValues]
    rw [ih]

/-- Piecewise-constant slope field matching the derivative of `piecewiseLinearOnGrid` on each
subinterval `[tGrid n, tGrid (n + 1))`. -/
@[expose] noncomputable def piecewiseSlopeOnGrid {E : Type*} [AddCommGroup E] [Module ℝ E]
    (NStar : ℕ) (tGrid : ℕ → ℝ) (vals : ℕ → E) (t : ℝ) : E :=
  ∑ n ∈ Finset.range NStar,
    Set.indicator (Ico (tGrid n) (tGrid (n + 1)))
      (fun _ ↦ (tGrid (n + 1) - tGrid n)⁻¹ • (vals (n + 1) - vals n)) t

lemma piecewiseSlopeOnGrid_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (NStar : ℕ) (tGrid : ℕ → ℝ) (vals : ℕ → E) :
    piecewiseSlopeOnGrid NStar tGrid vals = fun t ↦
      ∑ n ∈ Finset.range NStar,
        Set.indicator (Ico (tGrid n) (tGrid (n + 1)))
          (fun _ ↦ (tGrid (n + 1) - tGrid n)⁻¹ • (vals (n + 1) - vals n)) t :=
  rfl

@[simp, grind =]
lemma piecewiseSlopeOnGrid_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (NStar : ℕ) (tGrid : ℕ → ℝ) (vals : ℕ → E) (t : ℝ) :
    piecewiseSlopeOnGrid NStar tGrid vals t =
      ∑ n ∈ Finset.range NStar,
        Set.indicator (Ico (tGrid n) (tGrid (n + 1)))
          (fun _ ↦ (tGrid (n + 1) - tGrid n)⁻¹ • (vals (n + 1) - vals n)) t :=
  rfl

/-- On each open grid subinterval `(tGrid m, tGrid (m + 1))`, `piecewiseSlopeOnGrid` equals the
constant secant slope `(tGrid (m + 1) - tGrid m)⁻¹ • (vals (m + 1) - vals m)`. -/
theorem piecewiseSlopeOnGrid_eq_on_Ioo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {NStar : ℕ} {tGrid : ℕ → ℝ} (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (vals : ℕ → E) {m : ℕ} (hm : m < NStar) {t : ℝ}
    (ht : t ∈ Ioo (tGrid m) (tGrid (m + 1))) :
    piecewiseSlopeOnGrid NStar tGrid vals t =
      (tGrid (m + 1) - tGrid m)⁻¹ • (vals (m + 1) - vals m) := by
  rw [piecewiseSlopeOnGrid_apply,
    Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm)]
  · exact Set.indicator_of_mem (Ioo_subset_Ico_self ht) _
  · intro n hn hnm
    have hnN : n < NStar := Finset.mem_range.mp hn
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    rcases Nat.lt_or_gt_of_ne hnm with hlt | hgt
    · have hle : tGrid (n + 1) ≤ tGrid m :=
        tGrid_le_of_le htStrict (Nat.succ_le_of_lt hlt) hm.le
      linarith [hmem.2, ht.1]
    · have hle : tGrid (m + 1) ≤ tGrid n :=
        tGrid_le_of_le htStrict (Nat.succ_le_of_lt hgt) hnN.le
      linarith [hmem.1, ht.2]

private lemma integral_sub_div_step {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, (t - a) / (b - a) = (b - a) / 2 := by
  have hk : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2 / (2 * (b - a))) ((t - a) / (b - a)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) ((2 : ℝ) * (t - a) ^ (2 - 1) * 1) t :=
      ((hasDerivAt_id t).sub_const a).pow 2
    convert h1.div_const (2 * (b - a)) using 1
    field_simp [hk]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t - a) / (b - a)) volume a b :=
    ((continuous_id.sub continuous_const).div_const (b - a)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [hk]
  ring

private lemma integral_affine_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a < b) (u₀ u₁ : E) :
    ∫ t in a..b, (u₀ + ((t - a) / (b - a)) • (u₁ - u₀)) = ((b - a) / 2) • (u₀ + u₁) := by
  have hint₁ : IntervalIntegrable (fun _ : ℝ ↦ u₀) volume a b := intervalIntegrable_const
  have hint₂ : IntervalIntegrable (fun t : ℝ ↦ ((t - a) / (b - a)) • (u₁ - u₀)) volume a b :=
    (((continuous_id.sub continuous_const).div_const (b -
      a)).smul continuous_const).intervalIntegrable
      a b
  rw [intervalIntegral.integral_add hint₁ hint₂, intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const, integral_sub_div_step hab]
  module

private lemma integral_piecewiseLinearOnGrid_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (vals : ℕ → E) {n : ℕ} (hn : n < NStar) :
    ∫ t in tGrid n..tGrid (n + 1), piecewiseLinearOnGrid NStar tGrid vals t =
      ((tGrid (n + 1) - tGrid n) / 2) • (vals n + vals (n + 1)) := by
  have hab : tGrid n < tGrid (n + 1) := htStrict n hn
  have hcongr : EqOn (piecewiseLinearOnGrid NStar tGrid vals)
      (fun t ↦ vals n + ((t - tGrid n) / (tGrid (n + 1) - tGrid n)) • (vals (n + 1) - vals n))
      (uIcc (tGrid n) (tGrid (n + 1))) := by
    rw [uIcc_of_le hab.le]
    exact fun t ht ↦ piecewiseLinearOnGrid_eq_on_Icc htStrict vals hn ht
  rw [intervalIntegral.integral_congr hcongr, integral_affine_Icc hab]

private lemma integral_piecewiseSlopeOnGrid_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (vals : ℕ → E) {n : ℕ} (hn : n < NStar) :
    ∫ t in tGrid n..tGrid (n + 1), piecewiseSlopeOnGrid NStar tGrid vals t =
      vals (n + 1) - vals n := by
  have hab : tGrid n < tGrid (n + 1) := htStrict n hn
  have hk : tGrid (n + 1) - tGrid n ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr :
      ∫ t in Ioo (tGrid n) (tGrid (n + 1)), piecewiseSlopeOnGrid NStar tGrid vals t =
        ∫ _ in Ioo (tGrid n) (tGrid (n + 1)),
          (tGrid (n + 1) - tGrid n)⁻¹ • (vals (n + 1) - vals n) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      piecewiseSlopeOnGrid_eq_on_Ioo htStrict vals hn ht
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const,
    smul_smul, mul_inv_cancel₀ hk, one_smul]

private lemma intervalIntegrable_piecewiseSlopeOnGrid {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (vals : ℕ → E) {n : ℕ} (hn : n < NStar) :
    IntervalIntegrable (piecewiseSlopeOnGrid NStar tGrid vals) volume (tGrid n) (tGrid (n +
      1)) := by
  have hab : tGrid n < tGrid (n + 1) := htStrict n hn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (integrableOn_const (by simp [Real.volume_Ioo])).congr_fun
    (fun t ht ↦ (piecewiseSlopeOnGrid_eq_on_Ioo htStrict vals hn ht).symm) measurableSet_Ioo

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ L (g t)) volume a b := by
  refine ⟨?_, ?_⟩
  · exact (hg.1.norm.const_mul ‖L‖).mono'
      (L.continuous.comp_aestronglyMeasurable hg.1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ L.le_opNorm (g t))
  · exact (hg.2.norm.const_mul ‖L‖).mono'
      (L.continuous.comp_aestronglyMeasurable hg.2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ L.le_opNorm (g t))

private lemma clm_unit_inv_cancel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} (hT : IsUnit T) (x : E) :
    T ((↑(hT.unit⁻¹) : E →L[ℝ] E) x) = x := by
  have h1 : (T : E →L[ℝ] E) = ↑hT.unit := hT.unit_spec.symm
  calc
    T ((↑(hT.unit⁻¹) : E →L[ℝ] E) x)
        = (↑hT.unit : E →L[ℝ] E) ((↑(hT.unit⁻¹) : E →L[ℝ] E) x) :=
          DFunLike.congr_fun h1 ((↑(hT.unit⁻¹) : E →L[ℝ] E) x)
    _ = ((hT.unit * hT.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) x := rfl
    _ = x := by simp

private lemma isContinuousGalerkinLinearODESolutionP1_piecewiseLinearOnGrid {d : ℕ}
    {fTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (hfTilde : ∀ n < NStar, IntervalIntegrable fTilde volume (tGrid n) (tGrid (n + 1)))
    (hInv : ∀ n < NStar,
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ((tGrid (n + 1) - tGrid n) / 2) • A))
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    let vals := cgP1NodalValues fTilde A tGrid u₀
    let U := piecewiseLinearOnGrid NStar tGrid vals
    let U' := piecewiseSlopeOnGrid NStar tGrid vals
    U (tGrid 0) = u₀ ∧
      IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U' ∧
      (∀ n < NStar, ∀ t ∈ Ioo (tGrid n) (tGrid (n + 1)), HasDerivAt U (U' t) t) ∧
      (∀ n < NStar, IntervalIntegrable U' volume (tGrid n) (tGrid (n + 1))) := by
  intro vals U U'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (piecewiseLinearOnGrid_node htStrict vals (Nat.zero_le NStar)).trans
      (cgP1NodalValues_zero fTilde A tGrid u₀)
  · rw [isContinuousGalerkinLinearODESolutionP1_def]
    refine ⟨piecewiseLinearOnGrid_ofLp_mem_continuousLagrangeFESpace htStrict vals, ?_⟩
    intro n hn v
    have hU_int : IntervalIntegrable U volume (tGrid n) (tGrid (n + 1)) :=
      (continuous_piecewiseLinearOnGrid NStar tGrid vals).intervalIntegrable _ _
    have hU'_int : IntervalIntegrable U' volume (tGrid n) (tGrid (n + 1)) :=
      intervalIntegrable_piecewiseSlopeOnGrid htStrict vals hn
    let L_v : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ v
    have hL_apply : ∀ x : EuclideanSpace ℝ (Fin d), L_v x = ⟪x, v⟫ := fun x ↦
      (InnerProductSpace.toDual_apply_apply).trans (real_inner_comm x v)
    have hLHS : ∫ t in tGrid n..tGrid (n + 1), ⟪U' t, v⟫ =
        ⟪vals (n + 1) - vals n, v⟫ := by
      simp_rw [← hL_apply]
      rw [L_v.intervalIntegral_comp_comm hU'_int,
        integral_piecewiseSlopeOnGrid_Icc htStrict vals hn]
    have hRHS : ∫ t in tGrid n..tGrid (n + 1), ⟪fTilde t - A (U t), v⟫ =
        ⟪(∫ t in tGrid n..tGrid (n + 1), fTilde t) -
          A (((tGrid (n + 1) - tGrid n) / 2) • (vals n + vals (n + 1))), v⟫ := by
      have hint_sub : IntervalIntegrable (fun t ↦ fTilde t - A (U t))
          volume (tGrid n) (tGrid (n + 1)) :=
        (hfTilde n hn).sub (intervalIntegrable_clm_comp A hU_int)
      simp_rw [← hL_apply]
      rw [L_v.intervalIntegral_comp_comm hint_sub,
        intervalIntegral.integral_sub (hfTilde n hn) (intervalIntegrable_clm_comp A hU_int),
        A.intervalIntegral_comp_comm hU_int,
        integral_piecewiseLinearOnGrid_Icc htStrict vals hn]
    rw [hLHS, hRHS]
    congr 1
    let k_n := tGrid (n + 1) - tGrid n
    let lhs := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + (k_n / 2) • A
    have hstep : lhs (vals (n + 1)) =
        (vals n - ((k_n / 2) • A) (vals n)) + ∫ t in tGrid n..tGrid (n + 1), fTilde t := by
      dsimp only [vals]
      rw [cgP1NodalValues_succ fTilde A tGrid u₀ n (hInv n hn)]
      exact clm_unit_inv_cancel (hInv n hn) _
    have hstep_exp : vals (n + 1) + (k_n / 2) • A (vals (n + 1)) =
        (vals n - (k_n / 2) • A (vals n)) + ∫ t in tGrid n..tGrid (n + 1), fTilde t := by
      simpa [lhs] using hstep
    change vals (n + 1) - vals n =
      (∫ t in tGrid n..tGrid (n + 1), fTilde t) - A ((k_n / 2) • (vals n + vals (n + 1)))
    rw [map_smul, map_add, smul_add]
    calc
      vals (n + 1) - vals n
          = (vals (n + 1) + (k_n / 2) • A (vals (n + 1))) - vals n -
              (k_n / 2) • A (vals (n + 1)) := by abel
      _ = ((vals n - (k_n / 2) • A (vals n)) + ∫ t in tGrid n..tGrid (n + 1), fTilde t) -
            vals n - (k_n / 2) • A (vals (n + 1)) := by rw [hstep_exp]
      _ = (∫ t in tGrid n..tGrid (n + 1), fTilde t) -
            ((k_n / 2) • A (vals n) + (k_n / 2) • A (vals (n + 1))) := by abel
  · intro n hn t ht
    dsimp only [U, U']
    rw [piecewiseSlopeOnGrid_eq_on_Ioo htStrict vals hn ht]
    exact hasDerivAt_piecewiseLinearOnGrid_Ioo htStrict vals hn ht
  · intro n _
    exact intervalIntegrable_piecewiseSlopeOnGrid htStrict vals ‹n < NStar›

/-- **Step-by-Step Existence for `cG(1)` Linear ODEs**:
Under strict grid spacing `tGrid n < tGrid (n + 1)`, subinterval integrability of `f̃`, and
invertibility of `I + (k_n / 2) A` at each step, the piecewise-linear interpolant `U` of the
Crank–Nicolson nodal recurrence `cgP1NodalValues` and its piecewise-constant slope `U'` form a
solution to `IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U'` with `U(t₀) =
  u₀`. -/
theorem exists_isContinuousGalerkinLinearODESolutionP1 {d : ℕ}
    {fTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (hfTilde : ∀ n < NStar, IntervalIntegrable fTilde volume (tGrid n) (tGrid (n + 1)))
    (hInv : ∀ n < NStar,
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ((tGrid (n + 1) - tGrid n) / 2) • A))
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ U U' : ℝ → EuclideanSpace ℝ (Fin d),
      U (tGrid 0) = u₀ ∧
      IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U' ∧
      (∀ n < NStar, ∀ t ∈ Ioo (tGrid n) (tGrid (n + 1)), HasDerivAt U (U' t) t) ∧
      (∀ n < NStar, IntervalIntegrable U' volume (tGrid n) (tGrid (n + 1))) :=
  ⟨_, _, isContinuousGalerkinLinearODESolutionP1_piecewiseLinearOnGrid htStrict hfTilde hInv u₀⟩

private lemma eq_affine_on_Icc_of_mem_polyFunSubmodule_one {g : ℝ → ℝ}
    (hg : g ∈ Module.polyFunSubmodule ℝ 1) {a b : ℝ} (hab : a < b) {t : ℝ} :
    g t = g a + ((t - a) / (b - a)) * (g b - g a) := by
  obtain ⟨p, hp, heval⟩ := (Polynomial.mem_polyFunSubmodule_real_iff).mp hg
  have hp_deg : p.degree ≤ 1 := Polynomial.mem_degreeLE.mp hp
  have hp_eq := Polynomial.eq_X_add_C_of_degree_le_one hp_deg
  have hg_aff : ∀ x : ℝ, g x = p.coeff 1 * x + p.coeff 0 := by
    intro x
    rw [heval x, hp_eq]
    simp
  rw [hg_aff t, hg_aff a, hg_aff b]
  have hk : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp [hk]
  ring

/-- **Nodal Uniqueness for `cG(1)` Linear ODEs**:
Every `IsContinuousGalerkinLinearODESolutionP1` solution `U, U'` satisfying `U(t₀) = u₀` and the
subinterval Fundamental Theorem of Calculus agrees at all grid nodes `tGrid k` (`k ≤ NStar`) with
the Crank–Nicolson recurrence `cgP1NodalValues fTilde A tGrid u₀ k`. -/
theorem eq_nodes_of_isContinuousGalerkinLinearODESolutionP1 {d : ℕ}
    {fTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {NStar : ℕ} {tGrid : ℕ → ℝ} {U U' : ℝ → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d)}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (hfTilde : ∀ n < NStar, IntervalIntegrable fTilde volume (tGrid n) (tGrid (n + 1)))
    (hInv : ∀ n < NStar,
      IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        ((tGrid (n + 1) - tGrid n) / 2) • A))
    (hU : IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U')
    (hU0 : U (tGrid 0) = u₀)
    (hU_cont : ∀ n < NStar, ContinuousOn U (Icc (tGrid n) (tGrid (n + 1))))
    (hU_deriv : ∀ n < NStar, ∀ t ∈ Ioo (tGrid n) (tGrid (n + 1)), HasDerivAt U (U' t) t)
    (hU'_int : ∀ n < NStar, IntervalIntegrable U' volume (tGrid n) (tGrid (n + 1))) :
    ∀ k ≤ NStar, U (tGrid k) = cgP1NodalValues fTilde A tGrid u₀ k := by
  rw [isContinuousGalerkinLinearODESolutionP1_def] at hU
  have hU_aff : ∀ n < NStar, ∀ t ∈ Icc (tGrid n) (tGrid (n + 1)),
      U t = U (tGrid n) +
        ((t - tGrid n) / (tGrid (n + 1) - tGrid n)) • (U (tGrid (n + 1)) - U (tGrid n)) := by
    intro n hn t ht
    ext i
    have hcomp := (mem_continuousLagrangeFESpace_iff.mp (hU.1 i)).2
      (Icc (tGrid n) (tGrid (n + 1))) ⟨n, hn, rfl⟩
    obtain ⟨p, hp, heq⟩ := hcomp
    have hmem_p : p ∈ Module.polyFunSubmodule ℝ 1 := hp
    have hpa : p (tGrid n) = (U (tGrid n)).ofLp i :=
      (heq ⟨le_rfl, (htStrict n hn).le⟩).symm
    have hpb : p (tGrid (n + 1)) = (U (tGrid (n + 1))).ofLp i :=
      (heq ⟨(htStrict n hn).le, le_rfl⟩).symm
    have hpt := eq_affine_on_Icc_of_mem_polyFunSubmodule_one hmem_p (htStrict n hn) (t := t)
    have hut : (U t).ofLp i = p t := heq ht
    rw [hut, hpt, hpa, hpb]
    simp [smul_eq_mul]
  intro k hk
  induction k with
  | zero => exact hU0.trans (cgP1NodalValues_zero fTilde A tGrid u₀).symm
  | succ n ih =>
    have hn : n < NStar := Nat.lt_of_succ_le hk
    have hab : tGrid n < tGrid (n + 1) := htStrict n hn
    have hU_int : IntervalIntegrable U volume (tGrid n) (tGrid (n + 1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab.le]
      exact hU_cont n hn
    have hint_U : ∫ t in tGrid n..tGrid (n + 1), U t =
        ((tGrid (n + 1) - tGrid n) / 2) • (U (tGrid n) + U (tGrid (n + 1))) := by
      have hcongr : EqOn U
          (fun t ↦ U (tGrid n) +
            ((t - tGrid n) / (tGrid (n + 1) - tGrid n)) • (U (tGrid (n + 1)) - U (tGrid n)))
          (uIcc (tGrid n) (tGrid (n + 1))) := by
        rw [uIcc_of_le hab.le]
        exact hU_aff n hn
      rw [intervalIntegral.integral_congr hcongr, integral_affine_Icc hab]
    have hint_U' : ∫ t in tGrid n..tGrid (n + 1), U' t = U (tGrid (n + 1)) - U (tGrid n) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hU_cont n hn)
        (hU_deriv n hn) (hU'_int n hn)
    have hvec_eq : U (tGrid (n + 1)) - U (tGrid n) =
        (∫ t in tGrid n..tGrid (n + 1), fTilde t) -
          A (((tGrid (n + 1) - tGrid n) / 2) • (U (tGrid n) + U (tGrid (n + 1)))) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      let L_v : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ v
      have hL_apply : ∀ x : EuclideanSpace ℝ (Fin d), L_v x = ⟪x, v⟫ := fun x ↦
        (InnerProductSpace.toDual_apply_apply).trans (real_inner_comm x v)
      have hint_sub : IntervalIntegrable (fun t ↦ fTilde t - A (U t))
          volume (tGrid n) (tGrid (n + 1)) :=
        (hfTilde n hn).sub (intervalIntegrable_clm_comp A hU_int)
      have h1 : ∫ t in tGrid n..tGrid (n + 1), ⟪U' t, v⟫ =
          ⟪U (tGrid (n + 1)) - U (tGrid n), v⟫ := by
        simp_rw [← hL_apply]
        rw [L_v.intervalIntegral_comp_comm (hU'_int n hn), hint_U']
      have h2 : ∫ t in tGrid n..tGrid (n + 1), ⟪fTilde t - A (U t), v⟫ =
          ⟪(∫ t in tGrid n..tGrid (n + 1), fTilde t) -
            A (((tGrid (n + 1) - tGrid n) / 2) • (U (tGrid n) + U (tGrid (n + 1)))), v⟫ := by
        simp_rw [← hL_apply]
        rw [L_v.intervalIntegral_comp_comm hint_sub,
          intervalIntegral.integral_sub (hfTilde n hn) (intervalIntegrable_clm_comp A hU_int),
          A.intervalIntegral_comp_comm hU_int, hint_U]
      rw [← h1, ← h2]
      exact hU.2 n hn v
    let k_n := tGrid (n + 1) - tGrid n
    let lhs := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + (k_n / 2) • A
    have hU_step : lhs (U (tGrid (n + 1))) =
        (U (tGrid n) - ((k_n / 2) • A) (U (tGrid n))) + ∫ t in tGrid n..tGrid (n +
          1), fTilde t := by
      have hvec_exp : U (tGrid (n + 1)) - U (tGrid n) =
          (∫ t in tGrid n..tGrid (n + 1), fTilde t) -
            ((k_n / 2) • A (U (tGrid n)) + (k_n / 2) • A (U (tGrid (n + 1)))) := by
        simpa [k_n, map_add, map_smul] using hvec_eq
      change U (tGrid (n + 1)) + (k_n / 2) • A (U (tGrid (n + 1))) =
        (U (tGrid n) - (k_n / 2) • A (U (tGrid n))) + ∫ t in tGrid n..tGrid (n + 1), fTilde t
      calc
        U (tGrid (n + 1)) + (k_n / 2) • A (U (tGrid (n + 1)))
            = (U (tGrid (n + 1)) - U (tGrid n)) + U (tGrid n) +
                (k_n / 2) • A (U (tGrid (n + 1))) := by abel
        _ = ((∫ t in tGrid n..tGrid (n + 1), fTilde t) -
              ((k_n / 2) • A (U (tGrid n)) + (k_n / 2) • A (U (tGrid (n + 1))))) +
              U (tGrid n) + (k_n / 2) • A (U (tGrid (n + 1))) := by rw [hvec_exp]
        _ = (U (tGrid n) - (k_n / 2) • A (U (tGrid n))) +
              ∫ t in tGrid n..tGrid (n + 1), fTilde t := by abel
    have hc_step : lhs (cgP1NodalValues fTilde A tGrid u₀ (n + 1)) =
        (cgP1NodalValues fTilde A tGrid u₀ n -
          ((k_n / 2) • A) (cgP1NodalValues fTilde A tGrid u₀ n)) +
          ∫ t in tGrid n..tGrid (n + 1), fTilde t := by
      rw [cgP1NodalValues_succ fTilde A tGrid u₀ n (hInv n hn)]
      exact clm_unit_inv_cancel (hInv n hn) _
    have hinj : Function.Injective lhs :=
      (ContinuousLinearMap.isUnit_iff_bijective.mp (hInv n hn)).1
    apply hinj
    rw [hU_step, hc_step, ih hn.le]

end CrankNicolson

/-! ### 3. Sufficient Invertibility Conditions and `q = 1` Equivalence -/

section SufficientInvertibility

/-- **Neumann-Series Existence for `cG(1)` Linear ODEs**:
Whenever `‖((t_{n+1} - t_n) / 2) • A‖ < 1` on every step `n < NStar`, `I + (k_n / 2) A` is
invertible by Neumann series and a `cG(1)` solution exists. -/
theorem exists_isContinuousGalerkinLinearODESolutionP1_of_norm_lt {d : ℕ}
    {fTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (hfTilde : ∀ n < NStar, IntervalIntegrable fTilde volume (tGrid n) (tGrid (n + 1)))
    (hNorm : ∀ n < NStar, ‖((tGrid (n + 1) - tGrid n) / 2) • A‖ < 1)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ U U' : ℝ → EuclideanSpace ℝ (Fin d),
      U (tGrid 0) = u₀ ∧
      IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U' ∧
      (∀ n < NStar, ∀ t ∈ Ioo (tGrid n) (tGrid (n + 1)), HasDerivAt U (U' t) t) ∧
      (∀ n < NStar, IntervalIntegrable U' volume (tGrid n) (tGrid (n + 1))) := by
  refine exists_isContinuousGalerkinLinearODESolutionP1 htStrict hfTilde ?_ u₀
  intro n hn
  have hneg : ‖-(((tGrid (n + 1) - tGrid n) / 2) • A)‖ < 1 := by
    rw [norm_neg]
    exact hNorm n hn
  have hu := IsUnit.one_sub_of_norm_lt_one hneg
  rwa [sub_neg_eq_add] at hu

/-- **Unconditional Existence for Accretive Operators**:
If `A` is monotone/accretive (`0 ≤ ⟪A x, x⟫` for all `x`), then `I + (k_n / 2) A` is invertible for
all step sizes `k_n = tGrid (n + 1) - tGrid n > 0`, giving unconditional existence for `cG(1)`. -/
theorem exists_isContinuousGalerkinLinearODESolutionP1_of_accretive {d : ℕ}
    {fTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (hfTilde : ∀ n < NStar, IntervalIntegrable fTilde volume (tGrid n) (tGrid (n + 1)))
    (hAcc : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪A x, x⟫)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ U U' : ℝ → EuclideanSpace ℝ (Fin d),
      U (tGrid 0) = u₀ ∧
      IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U' ∧
      (∀ n < NStar, ∀ t ∈ Ioo (tGrid n) (tGrid (n + 1)), HasDerivAt U (U' t) t) ∧
      (∀ n < NStar, IntervalIntegrable U' volume (tGrid n) (tGrid (n + 1))) := by
  refine exists_isContinuousGalerkinLinearODESolutionP1 htStrict hfTilde ?_ u₀
  intro n hn
  let α := (tGrid (n + 1) - tGrid n) / 2
  have hα : 0 < α := half_pos (sub_pos.mpr (htStrict n hn))
  let T := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + α • A
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective T.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : T x = 0 := hx
    have h0 : ⟪T x, x⟫ = 0 := by rw [hx', inner_zero_left]
    have hexp : ⟪x, x⟫ + α * ⟪A x, x⟫ = 0 := by
      simpa [T, inner_add_left, inner_smul_left] using h0
    have hxx_nonneg : 0 ≤ ⟪x, x⟫ := real_inner_self_nonneg
    have hAxx_nonneg : 0 ≤ α * ⟪A x, x⟫ := mul_nonneg hα.le (hAcc x)
    have hxx_zero : ⟪x, x⟫ = 0 := by linarith
    exact inner_self_eq_zero.mp hxx_zero
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- For `0 < k`, `0 < m`, `0 ≤ c`, and every `α > 0`, the Crank–Nicolson system operator
`I + α • harmonicOscillatorMatrix k m c` on `ℝ²` has determinant
`1 + α (c / m) + α² (k / m) ≥ 1 > 0` and is therefore invertible. -/
theorem isUnit_id_add_smul_harmonicOscillatorMatrix
    {k m c α : ℝ} (hk : 0 < k) (hm : 0 < m) (hc : 0 ≤ c) (hα : 0 < α) :
    IsUnit (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      α • harmonicOscillatorMatrix k m c) := by
  let T := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    α • harmonicOscillatorMatrix k m c
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective T.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : T x = 0 := hx
    have h0 : (T x).ofLp 0 = 0 := by rw [hx']; rfl
    have h1 : (T x).ofLp 1 = 0 := by rw [hx']; rfl
    simp only [T, add_apply, ContinuousLinearMap.id_apply, smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, harmonicOscillatorMatrix_apply_ofLp_zero,
      harmonicOscillatorMatrix_apply_ofLp_one] at h0 h1
    have hx0 : x.ofLp 0 = α * x.ofLp 1 := by linarith
    have hdet : 0 < 1 + α * (c / m) + α ^ 2 * (k / m) := by
      have hterm1 : 0 ≤ α * (c / m) := mul_nonneg hα.le (div_nonneg hc hm.le)
      have hterm2 : 0 < α ^ 2 * (k / m) := mul_pos (sq_pos_of_pos hα) (div_pos hk hm)
      linarith
    have hprod : (1 + α * (c / m) + α ^ 2 * (k / m)) * x.ofLp 1 = 0 := by
      calc
        (1 + α * (c / m) + α ^ 2 * (k / m)) * x.ofLp 1
            = x.ofLp 1 + α * ((k / m) * (α * x.ofLp 1) + (c / m) * x.ofLp 1) := by ring
        _ = x.ofLp 1 + α * ((k / m) * x.ofLp 0 + (c / m) * x.ofLp 1) := by rw [← hx0]
        _ = 0 := h1
    have hx1 : x.ofLp 1 = 0 := (mul_eq_zero.mp hprod).resolve_left hdet.ne'
    ext i
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨by simp [hx0, hx1], by simp [hx1]⟩
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Unconditional Existence for the Damped Harmonic Oscillator (`\S 5.2`)**:
For `harmonicOscillatorMatrix k m c` with `0 < k`, `0 < m`, and `0 ≤ c`, `cG(1)` admits a
step-by-step Crank–Nicolson solution for **all** positive step sizes `tGrid n < tGrid (n + 1)`. -/
theorem exists_isContinuousGalerkinLinearODESolutionP1_harmonicOscillator
    {k m c : ℝ} (hk : 0 < k) (hm : 0 < m) (hc : 0 ≤ c)
    {fTilde : ℝ → EuclideanSpace ℝ (Fin 2)}
    {NStar : ℕ} {tGrid : ℕ → ℝ}
    (htStrict : ∀ n < NStar, tGrid n < tGrid (n + 1))
    (hfTilde : ∀ n < NStar, IntervalIntegrable fTilde volume (tGrid n) (tGrid (n + 1)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ U U' : ℝ → EuclideanSpace ℝ (Fin 2),
      U (tGrid 0) = u₀ ∧
      IsContinuousGalerkinLinearODESolutionP1 fTilde (harmonicOscillatorMatrix k m c)
        NStar tGrid U U' ∧
      (∀ n < NStar, ∀ t ∈ Ioo (tGrid n) (tGrid (n + 1)), HasDerivAt U (U' t) t) ∧
      (∀ n < NStar, IntervalIntegrable U' volume (tGrid n) (tGrid (n + 1))) :=
  exists_isContinuousGalerkinLinearODESolutionP1 htStrict hfTilde
    (fun n hn ↦ isUnit_id_add_smul_harmonicOscillatorMatrix hk hm hc
      (half_pos (sub_pos.mpr (htStrict n hn))))
    u₀

/-- **Equivalence of `cG(q)` at `q = 1` and `IsContinuousGalerkinLinearODESolutionP1`**:
For an affine/linear right-hand side `f(z, t) = f̃(t) - A z`, degree-`1` Continuous Galerkin
orthogonality against degree-`0` vector polynomials coincides with
`IsContinuousGalerkinLinearODESolutionP1`. -/
theorem isContinuousGalerkinODESolution_one_affine_iff {d : ℕ}
    (fTilde : ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (NStar : ℕ) (tGrid : ℕ → ℝ) (U U' : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsContinuousGalerkinODESolution (fun z t ↦ fTilde t - A z) NStar tGrid 1 U U' ↔
      IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U' := by
  rw [isContinuousGalerkinODESolution_def, isContinuousGalerkinLinearODESolutionP1_def]
  simp only [Nat.sub_self]
  refine and_congr_right fun _ ↦ ⟨fun h n hn v ↦ ?_, fun h n hn v hv ↦ ?_⟩
  · refine h n hn (fun _ ↦ v) fun i ↦ ?_
    rw [Polynomial.mem_polyFunSubmodule_real_iff]
    exact ⟨Polynomial.C (v.ofLp i), Polynomial.mem_degreeLE.mpr Polynomial.degree_C_le,
      fun _ ↦ (Polynomial.eval_C).symm⟩
  · have hv_const : ∀ i : Fin d, ∃ c_i : ℝ, ∀ t : ℝ, (v t).ofLp i = c_i := by
      intro i
      obtain ⟨p, hp, heval⟩ := (Polynomial.mem_polyFunSubmodule_real_iff).mp (hv i)
      have hp0 : p = Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hp)
      exact ⟨p.coeff 0, fun t ↦ by rw [heval t, hp0]; simp⟩
    choose c hc using hv_const
    let cVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 c
    have hv_eq : v = fun _ ↦ cVec := by
      funext t
      ext i
      exact hc i t
    rw [hv_eq]
    exact h n hn cVec

end SufficientInvertibility

/-! ### 4. Piecewise Temporal DWR Error Decomposition and Multi-Step Witness -/

section TemporalDWR

/-- **Piecewise Temporal DWR Error Decomposition for `cG(1)` Linear ODEs (`Theorem 3.2`,
`\S 5.1`)**: For a strong solution `u` to `u'(t) = f̃(t) - A u(t)` on `[0, T]`, a `cG(1)` solution
`U, U'` with `U(0) = u₀` and subinterval derivatives on `(tGrid i, tGrid (i + 1))`, a backward
adjoint solution `φ` on `[0, t*]` with `φ(t*) = ψ`, and any piecewise-constant adjoint interpolant
`φ_h` agreeing with `c i` on `(tGrid i, tGrid (i + 1))`, the QoI error decomposes into Dual Weighted
Residual subinterval contributions:
`Q_S(u) - Q_S(U) = ∑ i < NStar, ∫_{t_i}^{t_{i+1}}`
`  (⟪f̃(t) - A U(t), φ(t) - φ_h(t)⟫ - ⟪U'(t), φ(t) - φ_h(t)⟫) dt`. -/
theorem continuousGalerkinP1_temporal_error_decomposition {d : ℕ}
    {fTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u₀ ψ : EuclideanSpace ℝ (Fin d)} {T tStar : ℝ}
    {u U U' φ φh : ℝ → EuclideanSpace ℝ (Fin d)}
    {NStar : ℕ} {tGrid : ℕ → ℝ} {c : ℕ → EuclideanSpace ℝ (Fin d)}
    (_htStar0 : 0 < tStar) (htStarT : tStar ≤ T)
    (hu : IsODEStrongSolutionOn (fun z t ↦ fTilde t - A z) u₀ T u)
    (hU : IsContinuousGalerkinLinearODESolutionP1 fTilde A NStar tGrid U U')
    (hU0 : U 0 = u₀)
    (hU_deriv : ∀ i < NStar, ∀ t ∈ Ioo (tGrid i) (tGrid (i + 1)), HasDerivAt U (U' t) t)
    (hfTilde_cont : ContinuousOn fTilde (Icc 0 tStar))
    (hU'_int : ∀ i < NStar, IntervalIntegrable U' volume (tGrid i) (tGrid (i + 1)))
    (hφ : IsODEAdjointSolutionOn (fun z t ↦ fTilde t - A z) u U tStar ψ φ)
    (ht0 : tGrid 0 = 0) (htN : tGrid NStar = tStar)
    (htMono : ∀ i < NStar, tGrid i ≤ tGrid (i + 1))
    (hφh : ∀ i < NStar, ∀ t ∈ Ioo (tGrid i) (tGrid (i + 1)), φh t = c i) :
    odeStandardQoI tStar ψ u - odeStandardQoI tStar ψ U =
      ∑ i ∈ Finset.range NStar,
        odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U'
          (fun t ↦ φ t - φh t) (tGrid i) (tGrid (i + 1)) := by
  rw [isODEStrongSolutionOn_iff] at hu
  rw [isODEAdjointSolutionOn_iff] at hφ
  have hU_alt := hU
  rw [isContinuousGalerkinLinearODESolutionP1_def] at hU_alt
  have hU_cont : ContinuousOn U (Icc 0 tStar) := by
    have hcomp : ∀ k : Fin d, ContinuousOn (fun t ↦ (U t).ofLp k) (Icc (tGrid 0) (tGrid NStar)) :=
      fun k ↦ (mem_continuousLagrangeFESpace_iff.mp (hU_alt.1 k)).1
    have hpi : ContinuousOn (fun t ↦ WithLp.toLp 2 fun k ↦ (U t).ofLp k)
        (Icc (tGrid 0) (tGrid NStar)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr hcomp)
    rwa [ht0, htN] at hpi
  have hφ_cont : ContinuousOn φ (Icc 0 tStar) := fun t ht ↦
    (hφ.2 t ht).differentiableAt.continuousAt.continuousWithinAt
  have hgrid_sub : ∀ i < NStar, Icc (tGrid i) (tGrid (i + 1)) ⊆ Icc 0 tStar := by
    intro i hi
    have hmono' : ∀ a b : ℕ, a ≤ b → b ≤ NStar → tGrid a ≤ tGrid b := by
      intro a b hab hb
      induction b with
      | zero => obtain rfl := Nat.le_zero.mp hab; exact le_rfl
      | succ k ih =>
        rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hb)).trans
            (htMono k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hb))
    have h0 : 0 ≤ tGrid i := by rw [← ht0]; exact hmono' 0 i (Nat.zero_le i) hi.le
    have h1 : tGrid (i + 1) ≤ tStar := by rw [← htN]; exact hmono' (i + 1) NStar hi le_rfl
    exact fun x hx ↦ ⟨h0.trans hx.1, hx.2.trans h1⟩
  have hsub_eq : ∀ i ∈ Finset.range NStar,
      odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U'
          (fun t ↦ φ t - φh t) (tGrid i) (tGrid (i + 1)) =
        ⟪u (tGrid (i + 1)) - U (tGrid (i + 1)), φ (tGrid (i + 1))⟫ -
          ⟪u (tGrid i) - U (tGrid i), φ (tGrid i)⟫ := by
    intro i hi_mem
    have hi : i < NStar := Finset.mem_range.mp hi_mem
    have hi_le : tGrid i ≤ tGrid (i + 1) := htMono i hi
    have hsub := hgrid_sub i hi
    have hf_cont : ContinuousOn (fun t ↦ fTilde t - A (U t)) (Icc (tGrid i) (tGrid (i + 1))) :=
      (hfTilde_cont.mono hsub).sub (A.continuous.comp_continuousOn (hU_cont.mono hsub))
    have hφ_sub : ContinuousOn φ (Icc (tGrid i) (tGrid (i + 1))) := hφ_cont.mono hsub
    have hInt_fφ : IntervalIntegrable (fun t ↦ ⟪fTilde t - A (U t), φ t⟫)
        volume (tGrid i) (tGrid (i + 1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hi_le]
      exact hf_cont.inner hφ_sub
    have hInt_U'φ : IntervalIntegrable (fun t ↦ ⟪U' t, φ t⟫)
        volume (tGrid i) (tGrid (i + 1)) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_sub
      have hU'_i : IntegrableOn U' (Ioc (tGrid i) (tGrid (i + 1))) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hi_le).mp (hU'_int i hi)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hi_le]
      have hmeas : AEStronglyMeasurable (fun t ↦ ⟪U' t, φ t⟫)
          (volume.restrict (Ioc (tGrid i) (tGrid (i + 1)))) :=
        hU'_i.aestronglyMeasurable.inner
          ((hφ_sub.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      refine (hU'_i.norm.const_mul M).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      calc
        ‖⟪U' t, φ t⟫‖ ≤ ‖U' t‖ * ‖φ t‖ := norm_inner_le_norm _ _
        _ ≤ M * ‖U' t‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hM t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
    let L_c : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ (c i)
    have hLc_apply : ∀ x : EuclideanSpace ℝ (Fin d), L_c x = ⟪x, c i⟫ := fun x ↦
      (InnerProductSpace.toDual_apply_apply).trans (real_inner_comm x (c i))
    have hInt_fc : IntervalIntegrable (fun t ↦ ⟪fTilde t - A (U t), c i⟫)
        volume (tGrid i) (tGrid (i + 1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hi_le]
      exact hf_cont.inner continuousOn_const
    have hInt_U'c : IntervalIntegrable (fun t ↦ ⟪U' t, c i⟫)
        volume (tGrid i) (tGrid (i + 1)) := by
      simp_rw [← hLc_apply]
      exact intervalIntegrable_clm_comp L_c (hU'_int i hi)
    have hOrtho : odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U' φh
        (tGrid i) (tGrid (i + 1)) = 0 :=
      continuousGalerkinP1_orthogonality hU hi hi_le hInt_fc hInt_U'c (hφh i hi)
    have hdiff_eq :
        odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U'
            (fun t ↦ φ t - φh t) (tGrid i) (tGrid (i + 1)) =
          odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U' φ
            (tGrid i) (tGrid (i + 1)) := by
      have hsplit_int :
          odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U'
              (fun t ↦ φ t - φh t) (tGrid i) (tGrid (i + 1)) =
            odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U' φ
              (tGrid i) (tGrid (i + 1)) -
            odeIntervalErrorContribution (fun z t ↦ fTilde t - A z) U U' φh
              (tGrid i) (tGrid (i + 1)) := by
        simp only [odeIntervalErrorContribution_apply]
        have hcongr_lhs :
            ∫ t in tGrid i..tGrid (i + 1),
                (⟪fTilde t - A (U t), φ t - φh t⟫ - ⟪U' t, φ t - φh t⟫) =
              ∫ t in tGrid i..tGrid (i + 1),
                ((⟪fTilde t - A (U t), φ t⟫ - ⟪U' t, φ t⟫) -
                  (⟪fTilde t - A (U t), c i⟫ - ⟪U' t, c i⟫)) := by
          rw [intervalIntegral.integral_of_le hi_le, intervalIntegral.integral_of_le hi_le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [hφh i hi t ht, inner_sub_right, inner_sub_right]
          ring
        have hcongr_rhs :
            ∫ t in tGrid i..tGrid (i + 1),
                (⟪fTilde t - A (U t), φh t⟫ - ⟪U' t, φh t⟫) =
              ∫ t in tGrid i..tGrid (i + 1),
                (⟪fTilde t - A (U t), c i⟫ - ⟪U' t, c i⟫) := by
          rw [intervalIntegral.integral_of_le hi_le, intervalIntegral.integral_of_le hi_le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [hφh i hi t ht]
        rw [hcongr_lhs, hcongr_rhs,
          intervalIntegral.integral_sub (hInt_fφ.sub hInt_U'φ) (hInt_fc.sub hInt_U'c)]
      rw [hsplit_int, hOrtho, sub_zero]
    rw [hdiff_eq, odeIntervalErrorContribution_apply]
    have hu_cont_sub : ContinuousOn u (Icc (tGrid i) (tGrid (i + 1))) := fun t ht ↦
      (hu.2 t ⟨(hsub ht).1,
        (hsub ht).2.trans htStarT⟩).differentiableAt.continuousAt.continuousWithinAt
    have hpair_cont : ContinuousOn (fun t ↦ ⟪u t - U t, φ t⟫) (Icc (tGrid i) (tGrid (i + 1))) :=
      (hu_cont_sub.sub (hU_cont.mono hsub)).inner hφ_sub
    have hpair_deriv : ∀ t ∈ Ioo (tGrid i) (tGrid (i + 1)),
        HasDerivAt (fun s ↦ ⟪u s - U s, φ s⟫)
          (⟪fTilde t - A (U t), φ t⟫ - ⟪U' t, φ t⟫) t := by
      intro t ht
      have ht_icc : t ∈ Icc (0 : ℝ) tStar := hsub (Ioo_subset_Icc_self ht)
      have he : HasDerivAt (fun s ↦ u s - U s) ((fTilde t - A (u t)) - U' t) t :=
        (hu.2 t ⟨ht_icc.1, ht_icc.2.trans htStarT⟩).sub (hU_deriv i hi t ht)
      have hinner := he.inner ℝ (hφ.2 t ht_icc)
      rw [secantAveragedJacobian_affine fTilde A u U t, map_neg, neg_apply,
        neg_neg, ContinuousLinearMap.adjoint_inner_right, map_sub] at hinner
      convert hinner using 1
      simp only [inner_sub_left]
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hi_le hpair_cont hpair_deriv
      (hInt_fφ.sub hInt_U'φ)
  rw [Finset.sum_congr rfl hsub_eq,
    Finset.sum_range_sub (fun i ↦ ⟪u (tGrid i) - U (tGrid i), φ (tGrid i)⟫) NStar,
    ht0, htN, hu.1, hU0, sub_self, inner_zero_left, sub_zero, hφ.1, inner_sub_left]
  simp only [odeStandardQoI_apply]

/-- **Multi-Step Non-Degenerate `cG(1)` Witness (`NStar = 2`)**:
On `EuclideanSpace ℝ (Fin 1)` for `u'(t) = -u(t)`, `u(0) = e₀`, `T = t* = 2`, and `tGrid k = k`,
the Crank–Nicolson `cG(1)` solution `U` attains exact nodal values `U(0) = e₀`, `U(1) = (1/3) e₀`,
`U(2) = (1/9) e₀`, satisfies `IsContinuousGalerkinLinearODESolutionP1` and subinterval Galerkin
orthogonality against a piecewise-constant adjoint interpolant `φ_h`, and decomposes the nonzero
QoI error `Q_S(u) - Q_S(U) = exp(-2) - 1/9 ≠ 0` into Dual Weighted Residual subinterval
contributions. -/
theorem exists_continuousGalerkinP1_error_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    let fTilde : ℝ → E := fun _ ↦ 0
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let f : E → ℝ → E := fun z t ↦ fTilde t - A z
    let tGrid : ℕ → ℝ := fun k ↦ (k : ℝ)
    let u : ℝ → E := fun t ↦ Real.exp (-t) • e₀
    let U : ℝ → E := piecewiseLinearOnGrid 2 tGrid (cgP1NodalValues fTilde A tGrid e₀)
    let U' : ℝ → E := piecewiseSlopeOnGrid 2 tGrid (cgP1NodalValues fTilde A tGrid e₀)
    let φ : ℝ → E := fun t ↦ Real.exp (t - 2) • e₀
    let φh : ℝ → E := fun t ↦ if t < 1 then φ (tGrid 0) else φ (tGrid 1)
    U (tGrid 0) = e₀ ∧
      U (tGrid 1) = (1 / 3 : ℝ) • e₀ ∧
      U (tGrid 2) = (1 / 9 : ℝ) • e₀ ∧
      IsContinuousGalerkinLinearODESolutionP1 fTilde A 2 tGrid U U' ∧
      (∀ i < 2, odeIntervalErrorContribution f U U' φh (tGrid i) (tGrid (i + 1)) = 0) ∧
      odeStandardQoI 2 e₀ u - odeStandardQoI 2 e₀ U = Real.exp (-2) - 1 / 9 ∧
      odeStandardQoI 2 e₀ u - odeStandardQoI 2 e₀ U ≠ 0 ∧
      odeStandardQoI 2 e₀ u - odeStandardQoI 2 e₀ U =
        ∑ i ∈ Finset.range 2,
          odeIntervalErrorContribution f U U' (fun t ↦ φ t - φh t) (tGrid i) (tGrid (i + 1)) := by
  intro E e₀ fTilde A f tGrid u U U' φ φh
  have htStrict : ∀ n < 2, tGrid n < tGrid (n + 1) := by
    intro n _
    simp only [tGrid, Nat.cast_add, Nat.cast_one]
    linarith
  have hfTilde_int : ∀ n < 2, IntervalIntegrable fTilde volume (tGrid n) (tGrid (n + 1)) :=
    fun _ _ ↦ intervalIntegrable_const
  have hlhs_eq : ∀ n : ℕ, ContinuousLinearMap.id ℝ E + ((tGrid (n + 1) - tGrid n) / 2) • A =
      (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    intro n
    have hk : (tGrid (n + 1) - tGrid n) / 2 = (1 / 2 : ℝ) := by
      simp only [tGrid, Nat.cast_add, Nat.cast_one]
      ring
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [A, hk, add_apply, ContinuousLinearMap.id_apply, smul_apply]
    module
  have hunit_step : IsUnit ((3 / 2 : ℝ) • ContinuousLinearMap.id ℝ E) :=
    ⟨⟨(3 / 2 : ℝ) • ContinuousLinearMap.id ℝ E, (2 / 3 : ℝ) • ContinuousLinearMap.id ℝ E,
      by ext x; simp [smul_smul], by ext x; simp [smul_smul]⟩, rfl⟩
  have hInv : ∀ n < 2,
      IsUnit (ContinuousLinearMap.id ℝ E + ((tGrid (n + 1) - tGrid n) / 2) • A) := by
    intro n _
    rw [hlhs_eq n]
    exact hunit_step
  have hinj_step : Function.Injective ((3 / 2 : ℝ) • ContinuousLinearMap.id ℝ E) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hunit_step).1
  have hnode0 : cgP1NodalValues fTilde A tGrid e₀ 0 = e₀ := rfl
  have hnode1 : cgP1NodalValues fTilde A tGrid e₀ 1 = (1 / 3 : ℝ) • e₀ := by
    apply hinj_step
    have h1 : (ContinuousLinearMap.id ℝ E + ((tGrid (0 + 1) - tGrid 0) / 2) • A)
        (cgP1NodalValues fTilde A tGrid e₀ 1) =
        (cgP1NodalValues fTilde A tGrid e₀ 0 -
          (((tGrid (0 + 1) - tGrid 0) / 2) • A) (cgP1NodalValues fTilde A tGrid e₀ 0)) +
          ∫ t in tGrid 0..tGrid (0 + 1), fTilde t := by
      rw [cgP1NodalValues_succ fTilde A tGrid e₀ 0 (hInv 0 (by omega))]
      exact clm_unit_inv_cancel (hInv 0 (by omega)) _
    have hk0 : (tGrid (0 + 1) - tGrid 0) / 2 = (1 / 2 : ℝ) := by norm_num [tGrid]
    rw [hlhs_eq 0, hnode0, hk0] at h1
    rw [h1]
    simp only [A, fTilde, intervalIntegral.integral_zero, add_zero,
      smul_apply, ContinuousLinearMap.id_apply]
    module
  have hnode2 : cgP1NodalValues fTilde A tGrid e₀ 2 = (1 / 9 : ℝ) • e₀ := by
    apply hinj_step
    have h1 : (ContinuousLinearMap.id ℝ E + ((tGrid (1 + 1) - tGrid 1) / 2) • A)
        (cgP1NodalValues fTilde A tGrid e₀ 2) =
        (cgP1NodalValues fTilde A tGrid e₀ 1 -
          (((tGrid (1 + 1) - tGrid 1) / 2) • A) (cgP1NodalValues fTilde A tGrid e₀ 1)) +
          ∫ t in tGrid 1..tGrid (1 + 1), fTilde t := by
      rw [cgP1NodalValues_succ fTilde A tGrid e₀ 1 (hInv 1 (by omega))]
      exact clm_unit_inv_cancel (hInv 1 (by omega)) _
    have hk1 : (tGrid (1 + 1) - tGrid 1) / 2 = (1 / 2 : ℝ) := by norm_num [tGrid]
    rw [hlhs_eq 1, hnode1, hk1] at h1
    rw [h1]
    simp only [A, fTilde, intervalIntegral.integral_zero, add_zero,
      smul_apply, ContinuousLinearMap.id_apply]
    module
  have hU0 : U (tGrid 0) = e₀ :=
    (piecewiseLinearOnGrid_node htStrict _ (by omega : 0 ≤ 2)).trans hnode0
  have hU1 : U (tGrid 1) = (1 / 3 : ℝ) • e₀ :=
    (piecewiseLinearOnGrid_node htStrict _ (by omega : 1 ≤ 2)).trans hnode1
  have hU2 : U (tGrid 2) = (1 / 9 : ℝ) • e₀ :=
    (piecewiseLinearOnGrid_node htStrict _ (by omega : 2 ≤ 2)).trans hnode2
  have hsol_tuple :=
    isContinuousGalerkinLinearODESolutionP1_piecewiseLinearOnGrid htStrict hfTilde_int hInv e₀
  have hU_sol : IsContinuousGalerkinLinearODESolutionP1 fTilde A 2 tGrid U U' := hsol_tuple.2.1
  have hφh_piece : ∀ i < 2, ∀ t ∈ Ioo (tGrid i) (tGrid (i + 1)), φh t = φ (tGrid i) := by
    intro i hi t ht
    interval_cases i
    · have ht1 : t < 1 := by simpa [tGrid] using ht.2
      simp [φh, ht1]
    · have ht1 : ¬ t < 1 := by
        have : (1 : ℝ) < t := by simpa [tGrid] using ht.1
        linarith
      simp [φh, ht1]
  have hOrtho : ∀ i < 2, odeIntervalErrorContribution f U U' φh (tGrid i) (tGrid (i + 1)) = 0 := by
    intro i hi
    have hi_le : tGrid i ≤ tGrid (i + 1) := (htStrict i hi).le
    have hU_int : IntervalIntegrable U volume (tGrid i) (tGrid (i + 1)) :=
      (continuous_piecewiseLinearOnGrid 2 tGrid _).intervalIntegrable _ _
    have hU'_int : IntervalIntegrable U' volume (tGrid i) (tGrid (i + 1)) :=
      intervalIntegrable_piecewiseSlopeOnGrid htStrict _ hi
    let L_c : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E (φ (tGrid i))
    have hLc_apply : ∀ x : E, L_c x = ⟪x, φ (tGrid i)⟫ := fun x ↦
      (InnerProductSpace.toDual_apply_apply).trans (real_inner_comm x (φ (tGrid i)))
    have hInt₁ : IntervalIntegrable (fun t ↦ ⟪fTilde t - A (U t), φ (tGrid i)⟫)
        volume (tGrid i) (tGrid (i + 1)) := by
      simp_rw [← hLc_apply]
      exact intervalIntegrable_clm_comp L_c
        ((hfTilde_int i hi).sub (intervalIntegrable_clm_comp A hU_int))
    have hInt₂ : IntervalIntegrable (fun t ↦ ⟪U' t, φ (tGrid i)⟫)
        volume (tGrid i) (tGrid (i + 1)) := by
      simp_rw [← hLc_apply]
      exact intervalIntegrable_clm_comp L_c hU'_int
    exact continuousGalerkinP1_orthogonality hU_sol hi hi_le hInt₁ hInt₂ (hφh_piece i hi)
  have hinner : ⟪e₀, e₀⟫ = (1 : ℝ) := by
    dsimp [e₀]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hqoi : odeStandardQoI 2 e₀ u - odeStandardQoI 2 e₀ U = Real.exp (-2) - 1 / 9 := by
    have hU_at2 : U 2 = (1 / 9 : ℝ) • e₀ := by simpa [tGrid] using hU2
    simp only [odeStandardQoI_apply, u, hU_at2, inner_smul_left, conj_trivial, hinner, mul_one]
  have hqoi_ne : odeStandardQoI 2 e₀ u - odeStandardQoI 2 e₀ U ≠ 0 := by
    rw [hqoi]
    have hexp1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp2_lt : Real.exp 2 < 9 := by
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
      rw [h2]
      nlinarith
    have hexp_neg2 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    have hgt : 1 / 9 < Real.exp (-2) := by
      rw [hexp_neg2, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 2) hexp2_lt
    linarith
  have hu_sol : IsODEStrongSolutionOn f e₀ 2 u := by
    rw [isODEStrongSolutionOn_iff]
    refine ⟨by simp [u], fun t _ ↦ ?_⟩
    have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    simpa [u, f, fTilde, A, neg_smul] using hneg.smul_const e₀
  have hφ_sol : IsODEAdjointSolutionOn f u U 2 e₀ φ := by
    rw [isODEAdjointSolutionOn_iff]
    refine ⟨by simp [φ], fun t _ ↦ ?_⟩
    have hadj : (secantAveragedJacobian f u U t).adjoint = -ContinuousLinearMap.id ℝ E := by
      rw [secantAveragedJacobian_affine fTilde A u U t, map_neg, ContinuousLinearMap.adjoint_id]
    rw [hadj]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s - 2)) (Real.exp (t - 2)) t := by
      simpa using ((hasDerivAt_id t).sub_const (2 : ℝ)).exp
    simpa [φ] using hexp.smul_const e₀
  have hU0_zero : U 0 = e₀ := by simpa [tGrid] using hU0
  have hdecomp := continuousGalerkinP1_temporal_error_decomposition
    (by norm_num : (0 : ℝ) < 2) le_rfl hu_sol hU_sol hU0_zero hsol_tuple.2.2.1
    continuousOn_const hsol_tuple.2.2.2
    hφ_sol (by simp [tGrid]) (by norm_num [tGrid]) (fun i hi ↦ (htStrict i hi).le) hφh_piece
  exact ⟨hU0, hU1, hU2, hU_sol, hOrtho, hqoi, hqoi_ne, hdecomp⟩

end TemporalDWR

end Papers.arxiv_2206_02905
