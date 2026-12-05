module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_00572.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import PaperLib.Analysis.KineticTransport.GaussianMoments
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Discrete-Velocity-Direction Models: Core Structure, Minimum Entropy, and Dual Problem

This module formalizes Section 2.2 (Eqs. `eq:operator_dvdm`–`eq:J_def`, `rem:dvdm_dirNcons`,
`prop1`, Theorem 2.1 optimality/uniqueness) and the direction-norm coercivity step of Lemma 3.3
from Qian Huang, Yihong Chen, and Wen-An Yong, *Discrete-velocity-direction models of BGK-type
with minimum entropy: I. Basic idea* (`arXiv:2206.00572v1`), under standard Lean axioms:

* **Direction sets**: `IsDvdmDirectionSet`, Gram positive definiteness and sphere-compactness
  coercivity (`exists_coercive_bound`), coordinate directions `coordDir`, and planar half-circle
  directions `halfCircleDir`.
* **Discrete moments, bracket, macroscopic vector, and entropy**: `dvdmElemMoment`, `dvdmBracket`,
  `dvdmBracketVec`, `dvdmMacroVec`, `dvdmEntropy`.
* **Exponential equilibrium and Gaussian parameterization**: `dvdmDomain`, `dvdmExpEquil`,
  `dvdmSigmaSq`, `dvdmDirVel`, `dvdmDirDensity`, equivalence with `gaussianPDFReal`, and exact
  macroscopic moment formulas.
* **Entropy minimization, uniqueness, and directional non-conservation**:
  `dvdmEntropy_dvdmExpEquil_le`, `dvdmExpEquil_eq_of_macroVec_eq`, and
  `exists_dvdm_dir_nonconservation`.
* **Dual optimization problem (Proposition 2.5)**: `dvdmDualObj`, closed-form `eq:J_detail`,
  `hasGradientAt_dvdmDualObj`, centered 3-square Hessian integral decomposition,
  `strictConvexOn_dvdmDualObj`, and `dvdmDualObj_isMinOn_iff`.
-/

public section

namespace Papers.arxiv_2206_00572

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal Topology

/-! ## Discrete Velocity Direction Sets -/

/-- A family of `N` directions `l : Fin N → EuclideanSpace ℝ (Fin D)` is a valid DVDM direction
set if every direction is unit-length (`‖l m‖ = 1`) and `L^T = (l_0, …, l_{N-1})` has full
column rank `D` (equivalently, `∀ m, ⟪l m, η⟫ = 0` forces `η = 0`). -/
structure IsDvdmDirectionSet {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) : Prop where
  /-- Each discrete velocity direction has unit Euclidean norm. -/
  unit_norm : ∀ m : Fin N, ‖l m‖ = 1
  /-- The directions span `ℝ^D`, i.e., zero projection onto every `l m` forces `η = 0`. -/
  full_rank : ∀ η : EuclideanSpace ℝ (Fin D), (∀ m : Fin N, ⟪l m, η⟫_ℝ = 0) → η = 0

@[simp]
theorem isDvdmDirectionSet_iff {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) :
    IsDvdmDirectionSet l ↔
      (∀ m : Fin N, ‖l m‖ = 1) ∧
        ∀ η : EuclideanSpace ℝ (Fin D), (∀ m : Fin N, ⟪l m, η⟫_ℝ = 0) → η = 0 :=
  ⟨fun h ↦ ⟨h.unit_norm, h.full_rank⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- When `0 < D`, a full-rank direction set must contain at least one direction (`0 < N`). -/
theorem IsDvdmDirectionSet.pos_directions {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hD : 0 < D) :
    0 < N := by
  by_contra hN
  have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
  subst hN0
  let e₀ : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ⟨0, hD⟩ 1
  have he₀ : e₀ = 0 := hl.full_rank e₀ fun m ↦ Fin.elim0 m
  have hnorm : ‖e₀‖ = 1 := by simp [e₀]
  rw [he₀, norm_zero] at hnorm
  norm_num at hnorm

/-- Positive definiteness of the direction Gram quadratic form: `0 < ∑ m, ⟪l m, η⟫^2` for
`η ≠ 0`. -/
theorem IsDvdmDirectionSet.sum_inner_sq_pos {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l)
    {η : EuclideanSpace ℝ (Fin D)} (hη : η ≠ 0) :
    0 < ∑ m : Fin N, ⟪l m, η⟫_ℝ ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
    (Ne.symm fun h0 ↦ hη (hl.full_rank η fun m ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp h0 m (Finset.mem_univ m))))

/-- Coercivity of the direction norm (Lemma 3.3 opening step):
there exists `C > 0` such that `C * ‖η‖^2 ≤ ∑ m, ⟪l m, η⟫^2` for all `η ∈ ℝ^D`. -/
theorem IsDvdmDirectionSet.exists_coercive_bound {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) :
    ∃ C : ℝ, 0 < C ∧
      ∀ η : EuclideanSpace ℝ (Fin D), C * ‖η‖ ^ 2 ≤ ∑ m : Fin N, ⟪l m, η⟫_ℝ ^ 2 := by
  by_cases hD : D = 0
  · subst hD
    exact ⟨1, one_pos, fun η ↦ by simp [Subsingleton.elim η 0]⟩
  · have hD_pos : 0 < D := Nat.pos_of_ne_zero hD
    let S : Set (EuclideanSpace ℝ (Fin D)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hD_pos⟩ 1, by simp [S]⟩
    let Φ : EuclideanSpace ℝ (Fin D) → ℝ := fun η ↦ ∑ m : Fin N, ⟪l m, η⟫_ℝ ^ 2
    have hΦ_cont : Continuous Φ := by fun_prop
    obtain ⟨η₀, hη₀_mem, hη₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin D)) 1).exists_isMinOn hS_ne
        hΦ_cont.continuousOn
    have hη₀_norm : ‖η₀‖ = 1 := by simpa [S] using hη₀_mem
    have hη₀_ne : η₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hη₀_norm; norm_num at hη₀_norm
    refine ⟨Φ η₀, hl.sum_inner_sq_pos hη₀_ne, fun η ↦ ?_⟩
    by_cases hη : η = 0
    · simp [hη, Φ]
    · have hnorm_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
      let u : EuclideanSpace ℝ (Fin D) := ‖η‖⁻¹ • η
      have hu_mem : u ∈ S := by simp [S, u, norm_smul, hnorm_pos.ne']
      have hmin : Φ η₀ ≤ Φ u := hη₀_min hu_mem
      have hscale : Φ u = (‖η‖ ^ 2)⁻¹ * Φ η := by
        simp only [Φ, u, real_inner_smul_right, mul_pow, ← Finset.mul_sum, inv_pow]
      rw [hscale] at hmin
      have hsq_pos : 0 < ‖η‖ ^ 2 := sq_pos_of_pos hnorm_pos
      calc
        Φ η₀ * ‖η‖ ^ 2 ≤ ((‖η‖ ^ 2)⁻¹ * Φ η) * ‖η‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin hsq_pos.le
        _ = Φ η := by field_simp [hsq_pos.ne']

/-- Standard coordinate basis directions `m ↦ e_m` on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def coordDir (D : ℕ) (m : Fin D) : EuclideanSpace ℝ (Fin D) :=
  EuclideanSpace.single m 1

theorem coordDir_def (D : ℕ) :
    coordDir D = fun m : Fin D ↦ EuclideanSpace.single m (1 : ℝ) := by rfl

@[simp, grind =]
theorem coordDir_apply (D : ℕ) (m : Fin D) :
    coordDir D m = EuclideanSpace.single m (1 : ℝ) := by rfl

/-- Standard coordinate directions satisfy `IsDvdmDirectionSet` for every dimension `D`. -/
theorem isDvdmDirectionSet_coordDir (D : ℕ) : IsDvdmDirectionSet (coordDir D) where
  unit_norm m := by simp [coordDir_apply]
  full_rank η h := by
    ext i
    simpa [coordDir_apply, EuclideanSpace.inner_single_left] using h i

/-- Every positive dimension `D > 0` admits a non-empty DVDM direction set. -/
theorem exists_coordDir_isDvdmDirectionSet {D : ℕ} (hD : 0 < D) :
    ∃ l : Fin D → EuclideanSpace ℝ (Fin D), 0 < D ∧ IsDvdmDirectionSet l :=
  ⟨coordDir D, hD, isDvdmDirectionSet_coordDir D⟩

/-- Planar half-circle velocity directions `l_m = (cos (m π / N), sin (m π / N))` (`D = 2`). -/
noncomputable def halfCircleDir (N : ℕ) (m : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos ((m : ℝ) * Real.pi / N), Real.sin ((m : ℝ) * Real.pi / N)]

theorem halfCircleDir_def (N : ℕ) :
    halfCircleDir N = fun m : Fin N ↦
      WithLp.toLp 2 ![Real.cos ((m : ℝ) * Real.pi / N), Real.sin ((m : ℝ) * Real.pi / N)] := by
  rfl

@[simp, grind =]
theorem halfCircleDir_apply (N : ℕ) (m : Fin N) :
    halfCircleDir N m =
      WithLp.toLp 2 ![Real.cos ((m : ℝ) * Real.pi / N), Real.sin ((m : ℝ) * Real.pi / N)] := by
  rfl

/-- For `2 ≤ N`, the planar half-circle directions `halfCircleDir N` form a valid DVDM direction
set in `ℝ²`. -/
theorem isDvdmDirectionSet_halfCircleDir {N : ℕ} (hN : 2 ≤ N) :
    IsDvdmDirectionSet (halfCircleDir N) where
  unit_norm m := by
    have hsq : ‖halfCircleDir N m‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [halfCircleDir_apply, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (halfCircleDir N m)]
  full_rank η h := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let m0 : Fin N := ⟨0, by omega⟩
    let m1 : Fin N := ⟨1, by omega⟩
    have h0 := h m0
    have h1 := h m1
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0 h1
    have hη0 : η 0 = 0 := by simpa [m0, halfCircleDir_apply] using h0
    have hsin_pos : 0 < Real.sin (Real.pi / N) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hN_pos)
        (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N)))
    have hη1 : η 1 = 0 := by
      simp [m1, halfCircleDir_apply, hη0] at h1
      exact h1.resolve_right hsin_pos.ne'
    ext i
    fin_cases i <;> assumption

/-! ## Elementary Collision Invariant, Bracket, Macroscopic Vector, and Entropy -/

/-- Elementary collision invariant vector `m_m(ξ) = (1, ξ l_m, ξ² / 2) ∈ ℝ^{D+2}`. -/
noncomputable def dvdmElemMoment {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) (m : Fin N)
    (ξ : ℝ) : EuclideanSpace ℝ (Fin (D + 2)) :=
  dvdmPack 1 (ξ • l m) (ξ ^ 2 / 2)

theorem dvdmElemMoment_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) (m : Fin N) :
    dvdmElemMoment l m = fun ξ : ℝ ↦ dvdmPack 1 (ξ • l m) (ξ ^ 2 / 2) := by rfl

@[simp]
theorem dvdmHead_dvdmElemMoment {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) (m : Fin N)
    (ξ : ℝ) :
    dvdmHead (dvdmElemMoment l m ξ) = 1 := by
  rw [dvdmElemMoment, dvdmHead_dvdmPack]

@[simp]
theorem dvdmMid_dvdmElemMoment {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) (m : Fin N)
    (ξ : ℝ) :
    dvdmMid (dvdmElemMoment l m ξ) = ξ • l m := by
  rw [dvdmElemMoment, dvdmMid_dvdmPack]

@[simp]
theorem dvdmLast_dvdmElemMoment {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) (m : Fin N)
    (ξ : ℝ) :
    dvdmLast (dvdmElemMoment l m ξ) = ξ ^ 2 / 2 := by
  rw [dvdmElemMoment, dvdmLast_dvdmPack]

/-- Inner product against `dvdmElemMoment l m ξ`. -/
theorem inner_dvdmElemMoment {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) (ξ : ℝ) :
    ⟪α, dvdmElemMoment l m ξ⟫_ℝ =
      dvdmHead α + ξ * ⟪l m, dvdmMid α⟫_ℝ + dvdmLast α * (ξ ^ 2 / 2) := by
  rw [inner_eq_dvdmHead_mid_last, dvdmHead_dvdmElemMoment, dvdmMid_dvdmElemMoment,
    dvdmLast_dvdmElemMoment, real_inner_smul_right, real_inner_comm]
  ring

@[fun_prop]
theorem continuous_dvdmElemMoment {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) (m : Fin N) :
    Continuous (dvdmElemMoment l m) := by
  have h : dvdmElemMoment l m = fun ξ : ℝ ↦ (dvdmSplitCLE D).symm (1, ξ • l m, ξ ^ 2 / 2) := by
    ext ξ k; simp [dvdmElemMoment]
  rw [h]
  exact (dvdmSplitCLE D).symm.continuous.comp
    (continuous_const.prodMk ((continuous_id.smul continuous_const).prodMk
      ((continuous_id.pow 2).div_const 2)))

/-- Discrete-velocity-direction scalar bracket `⟨g_L⟩_L = ∑_m ∫_ℝ g_m(ξ) dξ`
(Eq. `eq:operator_dvdm`). -/
noncomputable def dvdmBracket {N : ℕ} (g : Fin N → ℝ → ℝ) : ℝ :=
  ∑ m : Fin N, ∫ ξ : ℝ, g m ξ

theorem dvdmBracket_def {N : ℕ} (g : Fin N → ℝ → ℝ) :
    dvdmBracket g = ∑ m : Fin N, ∫ ξ : ℝ, g m ξ := by rfl

@[simp, grind =]
theorem dvdmBracket_apply {N : ℕ} (g : Fin N → ℝ → ℝ) :
    dvdmBracket g = ∑ m : Fin N, ∫ ξ : ℝ, g m ξ := by rfl

/-- Vector-valued discrete-velocity-direction bracket `⟨g_L⟩_L = ∑_m ∫_ℝ g_m(ξ) dξ`. -/
noncomputable def dvdmBracketVec {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin N → ℝ → E) : E :=
  ∑ m : Fin N, ∫ ξ : ℝ, g m ξ

theorem dvdmBracketVec_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin N → ℝ → E) :
    dvdmBracketVec g = ∑ m : Fin N, ∫ ξ : ℝ, g m ξ := by rfl

@[simp, grind =]
theorem dvdmBracketVec_apply {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin N → ℝ → E) :
    dvdmBracketVec g = ∑ m : Fin N, ∫ ξ : ℝ, g m ξ := by rfl

theorem dvdmBracket_nonneg {N : ℕ} {g : Fin N → ℝ → ℝ} (hg : ∀ m ξ, 0 ≤ g m ξ) :
    0 ≤ dvdmBracket g :=
  Finset.sum_nonneg fun m _ ↦ integral_nonneg (hg m)

theorem dvdmBracket_add {N : ℕ} {g h : Fin N → ℝ → ℝ}
    (hg : ∀ m, Integrable (g m)) (hh : ∀ m, Integrable (h m)) :
    dvdmBracket (fun m ξ ↦ g m ξ + h m ξ) = dvdmBracket g + dvdmBracket h := by
  simp only [dvdmBracket_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ integral_add (hg m) (hh m)

theorem dvdmBracketVec_sub {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : Fin N → ℝ → E} (hg : ∀ m, Integrable (g m)) (hh : ∀ m, Integrable (h m)) :
    dvdmBracketVec (fun m ξ ↦ g m ξ - h m ξ) = dvdmBracketVec g - dvdmBracketVec h := by
  simp only [dvdmBracketVec_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ integral_sub (hg m) (hh m)

theorem inner_dvdmBracketVec {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (α : E) {g : Fin N → ℝ → E} (hg : ∀ m, Integrable (g m)) :
    ⟪α, dvdmBracketVec g⟫_ℝ = dvdmBracket (fun m ξ ↦ ⟪α, g m ξ⟫_ℝ) := by
  simp only [dvdmBracketVec_apply, dvdmBracket_apply, inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simpa only [innerSL_apply_apply] using ((innerSL ℝ α).integral_comp_comm (hg m)).symm

/-- Macroscopic moment vector `⟨m_L f_L⟩_L = (ρ, ρ U, ρ E) ∈ ℝ^{D+2}`
(Eq. `eq:macpara_dvdm`). -/
noncomputable def dvdmMacroVec {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (f : Fin N → ℝ → ℝ) : EuclideanSpace ℝ (Fin (D + 2)) :=
  dvdmBracketVec (fun m ξ ↦ f m ξ • dvdmElemMoment l m ξ)

theorem dvdmMacroVec_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D)) (f : Fin N → ℝ → ℝ) :
    dvdmMacroVec l f = dvdmBracketVec (fun m ξ ↦ f m ξ • dvdmElemMoment l m ξ) := by rfl

theorem dvdmMacroVec_apply {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (f : Fin N → ℝ → ℝ) :
    dvdmMacroVec l f = ∑ m : Fin N, ∫ ξ : ℝ, f m ξ • dvdmElemMoment l m ξ := by rfl

private noncomputable def dvdmHeadCLM (D : ℕ) : EuclideanSpace ℝ (Fin (D + 2)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin D) × ℝ)).comp
    (dvdmSplitCLE D).toContinuousLinearMap

private noncomputable def dvdmMidCLM (D : ℕ) :
    EuclideanSpace ℝ (Fin (D + 2)) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin D)) ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin D) × ℝ)).comp
      (dvdmSplitCLE D).toContinuousLinearMap)

private noncomputable def dvdmLastCLM (D : ℕ) : EuclideanSpace ℝ (Fin (D + 2)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin D)) ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin D) × ℝ)).comp
      (dvdmSplitCLE D).toContinuousLinearMap)

private lemma dvdmHeadCLM_apply {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmHeadCLM D α = dvdmHead α := by simp [dvdmHeadCLM]

private lemma dvdmMidCLM_apply {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmMidCLM D α = dvdmMid α := by simp [dvdmMidCLM]

private lemma dvdmLastCLM_apply {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmLastCLM D α = dvdmLast α := by simp [dvdmLastCLM]

/-- Head component (mass density `ρ`) of `dvdmMacroVec l f`. -/
theorem dvdmHead_dvdmMacroVec {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {f : Fin N → ℝ → ℝ} (hf : ∀ m, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ)) :
    dvdmHead (dvdmMacroVec l f) = dvdmBracket f := by
  rw [dvdmMacroVec_apply, dvdmHead_sum, dvdmBracket_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← dvdmHeadCLM_apply, ((dvdmHeadCLM D).integral_comp_comm (hf m)).symm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by simp [dvdmHeadCLM_apply])

/-- Middle component (momentum density `ρ U`) of `dvdmMacroVec l f`. -/
theorem dvdmMid_dvdmMacroVec {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {f : Fin N → ℝ → ℝ} (hf : ∀ m, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ)) :
    dvdmMid (dvdmMacroVec l f) = ∑ m : Fin N, (∫ ξ : ℝ, ξ * f m ξ) • l m := by
  rw [dvdmMacroVec_apply, dvdmMid_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← dvdmMidCLM_apply, ((dvdmMidCLM D).integral_comp_comm (hf m)).symm]
  have heq : (fun ξ : ℝ ↦ dvdmMidCLM D (f m ξ • dvdmElemMoment l m ξ)) =
      fun ξ ↦ (ξ * f m ξ) • l m := by
    ext ξ; simp [dvdmMidCLM_apply, smul_smul, mul_comm]
  rw [heq, integral_smul_const]

/-- Last component (total energy density `ρ E`) of `dvdmMacroVec l f`. -/
theorem dvdmLast_dvdmMacroVec {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {f : Fin N → ℝ → ℝ} (hf : ∀ m, Integrable (fun ξ ↦ f m ξ • dvdmElemMoment l m ξ)) :
    dvdmLast (dvdmMacroVec l f) = ∑ m : Fin N, ∫ ξ : ℝ, (ξ ^ 2 / 2) * f m ξ := by
  rw [dvdmMacroVec_apply, dvdmLast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← dvdmLastCLM_apply, ((dvdmLastCLM D).integral_comp_comm (hf m)).symm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
    simp [dvdmLastCLM_apply, mul_comm])

/-- Discrete kinetic entropy functional `H[f_L] = ⟨f_L log f_L - f_L⟩_L`
(Eq. `eq:discEntropy_def`). -/
noncomputable def dvdmEntropy {N : ℕ} (f : Fin N → ℝ → ℝ) : ℝ :=
  dvdmBracket (fun m ξ ↦ f m ξ * Real.log (f m ξ) - f m ξ)

theorem dvdmEntropy_def {N : ℕ} (f : Fin N → ℝ → ℝ) :
    dvdmEntropy f = dvdmBracket (fun m ξ ↦ f m ξ * Real.log (f m ξ) - f m ξ) := by rfl

theorem dvdmEntropy_apply {N : ℕ} (f : Fin N → ℝ → ℝ) :
    dvdmEntropy f = ∑ m : Fin N, ∫ ξ : ℝ, (f m ξ * Real.log (f m ξ) - f m ξ) := by rfl

/-! ## Dual Multiplier Domain, Exponential Equilibrium, and Gaussian Representation -/

/-- Open convex domain `𝒟 = {α ∈ ℝ^{D+2} : α_{D+1} < 0}` of admissible dual parameters. -/
def dvdmDomain {D : ℕ} : Set (EuclideanSpace ℝ (Fin (D + 2))) :=
  {α | dvdmLast α < 0}

theorem dvdmDomain_def {D : ℕ} :
    dvdmDomain (D := D) = {α : EuclideanSpace ℝ (Fin (D + 2)) | dvdmLast α < 0} := by rfl

@[simp]
theorem mem_dvdmDomain_iff {D : ℕ} {α : EuclideanSpace ℝ (Fin (D + 2))} :
    α ∈ dvdmDomain ↔ dvdmLast α < 0 := Iff.rfl

theorem isOpen_dvdmDomain {D : ℕ} : IsOpen (dvdmDomain (D := D)) :=
  isOpen_Iio.preimage continuous_dvdmLast

theorem convex_dvdmDomain {D : ℕ} : Convex ℝ (dvdmDomain (D := D)) := by
  intro α hα β hβ a b ha hb hab
  rw [mem_dvdmDomain_iff, dvdmLast_add, dvdmLast_smul, dvdmLast_smul]
  rw [mem_dvdmDomain_iff] at hα hβ
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hβ
  · linarith [mul_neg_of_pos_of_neg ha_pos hα, mul_nonpos_of_nonneg_of_nonpos hb hβ.le]

/-- Discrete exponential equilibrium `E_m(ξ) = exp ⟪α, m_m(ξ)⟫` (Eq. `eq:discreteeq`). -/
noncomputable def dvdmExpEquil {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) (ξ : ℝ) : ℝ :=
  Real.exp ⟪α, dvdmElemMoment l m ξ⟫_ℝ

theorem dvdmExpEquil_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) :
    dvdmExpEquil l α m = fun ξ ↦ Real.exp ⟪α, dvdmElemMoment l m ξ⟫_ℝ := by rfl

@[simp, grind =]
theorem dvdmExpEquil_apply {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) (ξ : ℝ) :
    dvdmExpEquil l α m ξ = Real.exp ⟪α, dvdmElemMoment l m ξ⟫_ℝ := by rfl

theorem dvdmExpEquil_pos {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) (ξ : ℝ) :
    0 < dvdmExpEquil l α m ξ :=
  Real.exp_pos _

theorem dvdmExpEquil_nonneg {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) (ξ : ℝ) :
    0 ≤ dvdmExpEquil l α m ξ :=
  (dvdmExpEquil_pos l α m ξ).le

@[fun_prop]
theorem continuous_dvdmExpEquil {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) :
    Continuous (dvdmExpEquil l α m) :=
  Real.continuous_exp.comp (continuous_const.inner (continuous_dvdmElemMoment l m))

/-- Common variance parameter `σ² = -1 / α_{D+1}` (Eq. `eq:stand_rel`). -/
noncomputable def dvdmSigmaSq {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2))) : ℝ :=
  -(dvdmLast α)⁻¹

theorem dvdmSigmaSq_def {D : ℕ} :
    dvdmSigmaSq (D := D) = fun α ↦ -(dvdmLast α)⁻¹ := by rfl

theorem dvdmSigmaSq_pos {D : ℕ} {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) :
    0 < dvdmSigmaSq α := by
  rw [dvdmSigmaSq, neg_inv]
  exact inv_pos.mpr (neg_pos.mpr hα)

/-- Directional drift velocity `u_m = ⟪l_m, σ² αHat⟫` (Eq. `eq:stand_rel`). -/
noncomputable def dvdmDirVel {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) : ℝ :=
  ⟪l m, dvdmSigmaSq α • dvdmMid α⟫_ℝ

theorem dvdmDirVel_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) :
    dvdmDirVel l α m = ⟪l m, dvdmSigmaSq α • dvdmMid α⟫_ℝ := by rfl

/-- Directional mass density `ρ_m = √(2π σ²) exp(α₀ + u_m² / (2σ²))` (Eq. `eq:stand_rel`). -/
noncomputable def dvdmDirDensity {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) : ℝ :=
  Real.sqrt (2 * Real.pi * dvdmSigmaSq α) *
    Real.exp (dvdmHead α + (dvdmDirVel l α m) ^ 2 / (2 * dvdmSigmaSq α))

theorem dvdmDirDensity_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) :
    dvdmDirDensity l α m = Real.sqrt (2 * Real.pi * dvdmSigmaSq α) *
      Real.exp (dvdmHead α + (dvdmDirVel l α m) ^ 2 / (2 * dvdmSigmaSq α)) := by rfl

theorem dvdmDirDensity_pos {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) :
    0 < dvdmDirDensity l α m :=
  mul_pos (Real.sqrt_pos.mpr (by positivity [dvdmSigmaSq_pos hα])) (Real.exp_pos _)

/-- Gaussian form of the discrete exponential equilibrium (Eq. `eq:dvdm_gau`):
`E_m(ξ) = ρ_m * gaussianPDFReal u_m σ² ξ`. -/
theorem dvdmExpEquil_eq_gaussianPDFReal {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) (ξ : ℝ) :
    dvdmExpEquil l α m ξ =
      dvdmDirDensity l α m *
        gaussianPDFReal (dvdmDirVel l α m) (Real.toNNReal (dvdmSigmaSq α)) ξ := by
  have hσ_pos : 0 < dvdmSigmaSq α := dvdmSigmaSq_pos hα
  have hσ_ne : dvdmSigmaSq α ≠ 0 := hσ_pos.ne'
  have hlast_eq : dvdmLast α = -(dvdmSigmaSq α)⁻¹ := by
    rw [dvdmSigmaSq, inv_neg, neg_neg, inv_inv]
  have hinner_eq : ⟪l m, dvdmMid α⟫_ℝ = dvdmDirVel l α m / dvdmSigmaSq α := by
    rw [dvdmDirVel, real_inner_smul_right]; field_simp [hσ_ne]
  have hexp_alg :
      ⟪α, dvdmElemMoment l m ξ⟫_ℝ =
        (dvdmHead α + (dvdmDirVel l α m) ^ 2 / (2 * dvdmSigmaSq α)) +
          (-(ξ - dvdmDirVel l α m) ^ 2 / (2 * dvdmSigmaSq α)) := by
    rw [inner_dvdmElemMoment, hinner_eq, hlast_eq]; field_simp [hσ_ne]; ring
  rw [dvdmExpEquil_apply, hexp_alg, Real.exp_add, dvdmDirDensity,
    gaussianPDFReal_def, Real.coe_toNNReal _ hσ_pos.le]
  have hsqrt_ne : Real.sqrt (2 * Real.pi * dvdmSigmaSq α) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt_ne]

private lemma integrable_const_mul_gaussianPDFReal_mul_log_sub {c : ℝ} (μ : ℝ) {v : ℝ≥0}
    (hc : 0 ≤ c) (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦
      (c * gaussianPDFReal μ v x) * Real.log (c * gaussianPDFReal μ v x) -
        c * gaussianPDFReal μ v x) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    let a₀ : ℝ := Real.log (c / Real.sqrt (2 * Real.pi * v)) - 1 - μ ^ 2 / (2 * v)
    let a₁ : ℝ := μ / v
    let a₂ : ℝ := (2 * v)⁻¹
    have harg_pos : 0 < c / Real.sqrt (2 * Real.pi * v) :=
      div_pos hc_pos (Real.sqrt_pos.mpr (by positivity))
    have heq :
        (fun x : ℝ ↦ (c * gaussianPDFReal μ v x) * Real.log (c * gaussianPDFReal μ v x) -
          c * gaussianPDFReal μ v x) =
        fun x ↦ c * (a₀ * gaussianPDFReal μ v x + a₁ * (x * gaussianPDFReal μ v x) -
          a₂ * (x ^ 2 * gaussianPDFReal μ v x)) := by
      ext x
      rw [gaussianPDFReal_def]
      have hprod :
          c * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v))) =
            (c / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x - μ) ^ 2 / (2 * v)) := by ring
      rw [hprod, Real.log_mul harg_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      dsimp only [a₀, a₁, a₂]; field_simp [hv_pos.ne']; ring
    rw [heq]
    have h0 := (integrable_gaussianPDFReal μ v).const_mul a₀
    have h1_aux : Integrable (fun x : ℝ ↦ x * gaussianPDFReal μ v x) :=
      (KineticTransport.integrable_pow_mul_gaussianPDFReal μ hv 1).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [pow_one])
    have h1 := h1_aux.const_mul a₁
    have h2 := (KineticTransport.integrable_pow_mul_gaussianPDFReal μ hv 2).const_mul a₂
    exact ((h0.add h1).sub h2).const_mul c

/-- Integrability of `ξ ↦ ξ ^ k * dvdmExpEquil l α m ξ` for `α ∈ dvdmDomain`. -/
theorem integrable_pow_mul_dvdmExpEquil {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ k * dvdmExpEquil l α m ξ) := by
  let v : ℝ≥0 := Real.toNNReal (dvdmSigmaSq α)
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (dvdmSigmaSq_pos hα))
  have heq : (fun ξ : ℝ ↦ ξ ^ k * dvdmExpEquil l α m ξ) =
      fun ξ ↦ dvdmDirDensity l α m * (ξ ^ k * gaussianPDFReal (dvdmDirVel l α m) v ξ) := by
    ext ξ; rw [dvdmExpEquil_eq_gaussianPDFReal l hα m ξ]; ring
  rw [heq]
  exact (KineticTransport.integrable_pow_mul_gaussianPDFReal (dvdmDirVel l α m) hv k).const_mul _

theorem integrable_dvdmExpEquil {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) :
    Integrable (dvdmExpEquil l α m) :=
  (integrable_pow_mul_dvdmExpEquil l hα m 0).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp)

theorem integrable_dvdmExpEquil_mul_log_sub {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) :
    Integrable (fun ξ : ℝ ↦
      dvdmExpEquil l α m ξ * Real.log (dvdmExpEquil l α m ξ) - dvdmExpEquil l α m ξ) := by
  let v : ℝ≥0 := Real.toNNReal (dvdmSigmaSq α)
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (dvdmSigmaSq_pos hα))
  refine (integrable_const_mul_gaussianPDFReal_mul_log_sub (dvdmDirVel l α m)
    (dvdmDirDensity_pos l hα m).le hv).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [dvdmExpEquil_eq_gaussianPDFReal l hα m ξ]

theorem integrable_dvdmExpEquil_smul_moment {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) :
    Integrable (fun ξ : ℝ ↦ dvdmExpEquil l α m ξ • dvdmElemMoment l m ξ) := by
  have h0 := integrable_dvdmExpEquil l hα m
  have h1 : Integrable (fun ξ : ℝ ↦ (ξ * dvdmExpEquil l α m ξ) • l m) :=
    ((integrable_pow_mul_dvdmExpEquil l hα m 1).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [pow_one])).smul_const (l m)
  have h2 : Integrable (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * dvdmExpEquil l α m ξ) :=
    ((integrable_pow_mul_dvdmExpEquil l hα m 2).div_const 2).congr
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  refine ((dvdmSplitCLE D).symm.toContinuousLinearMap.integrable_comp
    (h0.prodMk (h1.prodMk h2))).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [dvdmElemMoment, smul_smul, mul_comm]

/-- Zeroth moment `∫ E_m(ξ) dξ = ρ_m` for `α ∈ dvdmDomain`. -/
theorem integral_dvdmExpEquil {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) :
    (∫ ξ : ℝ, dvdmExpEquil l α m ξ) = dvdmDirDensity l α m := by
  let v : ℝ≥0 := Real.toNNReal (dvdmSigmaSq α)
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (dvdmSigmaSq_pos hα))
  have heq : (fun ξ : ℝ ↦ dvdmExpEquil l α m ξ) =
      fun ξ ↦ dvdmDirDensity l α m * gaussianPDFReal (dvdmDirVel l α m) v ξ :=
    funext fun ξ ↦ dvdmExpEquil_eq_gaussianPDFReal l hα m ξ
  rw [heq, integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- First moment `∫ ξ E_m(ξ) dξ = ρ_m u_m` for `α ∈ dvdmDomain`. -/
theorem integral_mul_dvdmExpEquil {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) :
    (∫ ξ : ℝ, ξ * dvdmExpEquil l α m ξ) = dvdmDirDensity l α m * dvdmDirVel l α m := by
  let v : ℝ≥0 := Real.toNNReal (dvdmSigmaSq α)
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (dvdmSigmaSq_pos hα))
  have heq : (fun ξ : ℝ ↦ ξ * dvdmExpEquil l α m ξ) =
      fun ξ ↦ dvdmDirDensity l α m * (gaussianPDFReal (dvdmDirVel l α m) v ξ • ξ) := by
    ext ξ; rw [dvdmExpEquil_eq_gaussianPDFReal l hα m ξ, smul_eq_mul]; ring
  rw [heq, integral_const_mul, ← integral_gaussianReal_eq_integral_smul hv,
    integral_id_gaussianReal]

/-- Second moment `∫ ξ² E_m(ξ) dξ = ρ_m (u_m² + σ²)` for `α ∈ dvdmDomain`. -/
theorem integral_sq_mul_dvdmExpEquil {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) :
    (∫ ξ : ℝ, ξ ^ 2 * dvdmExpEquil l α m ξ) =
      dvdmDirDensity l α m * (dvdmDirVel l α m ^ 2 + dvdmSigmaSq α) := by
  let v : ℝ≥0 := Real.toNNReal (dvdmSigmaSq α)
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (dvdmSigmaSq_pos hα))
  have heq : (fun ξ : ℝ ↦ ξ ^ 2 * dvdmExpEquil l α m ξ) =
      fun ξ ↦ dvdmDirDensity l α m * (gaussianPDFReal (dvdmDirVel l α m) v ξ • (ξ ^ 2)) := by
    ext ξ; rw [dvdmExpEquil_eq_gaussianPDFReal l hα m ξ, smul_eq_mul]; ring
  rw [heq, integral_const_mul, ← integral_gaussianReal_eq_integral_smul hv,
    TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ (dvdmSigmaSq_pos hα).le,
    add_comm]

/-- Macroscopic moment vector of the discrete exponential equilibrium `dvdmExpEquil l α`. -/
theorem dvdmMacroVec_dvdmExpEquil {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) :
    dvdmMacroVec l (dvdmExpEquil l α) =
      dvdmPack (∑ m : Fin N, dvdmDirDensity l α m)
        (∑ m : Fin N, (dvdmDirDensity l α m * dvdmDirVel l α m) • l m)
        (∑ m : Fin N, dvdmDirDensity l α m * (dvdmDirVel l α m ^ 2 + dvdmSigmaSq α) / 2) := by
  have hint := fun m ↦ integrable_dvdmExpEquil_smul_moment l hα m
  refine dvdm_ext ?_ ?_ ?_
  · rw [dvdmHead_dvdmMacroVec l hint, dvdmHead_dvdmPack, dvdmBracket_apply]
    exact Finset.sum_congr rfl fun m _ ↦ integral_dvdmExpEquil l hα m
  · rw [dvdmMid_dvdmMacroVec l hint, dvdmMid_dvdmPack]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_mul_dvdmExpEquil l hα m]
  · rw [dvdmLast_dvdmMacroVec l hint, dvdmLast_dvdmPack]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have heq : (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * dvdmExpEquil l α m ξ) =
        fun ξ ↦ (ξ ^ 2 * dvdmExpEquil l α m ξ) / 2 := funext fun _ ↦ by ring
    rw [heq, integral_div, integral_sq_mul_dvdmExpEquil l hα m]

/-! ## Minimum Entropy Optimality, Uniqueness, and Directional Non-Conservation -/

/-- **Minimum entropy optimality (Theorem 2.1, L204–216)**:
For `α ∈ dvdmDomain` and any nonnegative `f` with `dvdmMacroVec l f = dvdmMacroVec l E_L`,
`H[E_L] ≤ H[f]` with equality iff `f_m =ᵐ E_m` for every `m`. -/
theorem dvdmEntropy_dvdmExpEquil_le {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) {f : Fin N → ℝ → ℝ}
    (hf_nonneg : ∀ m ξ, 0 ≤ f m ξ)
    (hf_ent : ∀ m, Integrable (fun ξ : ℝ ↦ f m ξ * Real.log (f m ξ) - f m ξ))
    (hf_mom : ∀ m, Integrable (fun ξ : ℝ ↦ f m ξ • dvdmElemMoment l m ξ))
    (h_eq : dvdmMacroVec l f = dvdmMacroVec l (dvdmExpEquil l α)) :
    dvdmEntropy (dvdmExpEquil l α) ≤ dvdmEntropy f ∧
      (dvdmEntropy (dvdmExpEquil l α) = dvdmEntropy f ↔
        ∀ m : Fin N, f m =ᵐ[volume] dvdmExpEquil l α m) := by
  let E := dvdmExpEquil l α
  have hE_pos : ∀ m ξ, 0 < E m ξ := fun m ξ ↦ dvdmExpEquil_pos l α m ξ
  have hE_ent := fun m ↦ integrable_dvdmExpEquil_mul_log_sub l hα m
  have hE_mom := fun m ↦ integrable_dvdmExpEquil_smul_moment l hα m
  have hdiff_mom : ∀ m, Integrable (fun ξ : ℝ ↦ (f m ξ - E m ξ) • dvdmElemMoment l m ξ) :=
    fun m ↦ ((hf_mom m).sub (hE_mom m)).congr
      (Filter.Eventually.of_forall fun _ ↦ (sub_smul _ _ _).symm)
  have hlin_int : ∀ m, Integrable (fun ξ : ℝ ↦ Real.log (E m ξ) * (f m ξ - E m ξ)) := fun m ↦ by
    have hlog : (fun ξ : ℝ ↦ Real.log (E m ξ) * (f m ξ - E m ξ)) =
        fun ξ ↦ (innerSL ℝ α) ((f m ξ - E m ξ) • dvdmElemMoment l m ξ) := by
      ext ξ; simp [E, mul_comm]
    rw [hlog]; exact (innerSL ℝ α).integrable_comp (hdiff_mom m)
  have hlin_zero : dvdmBracket (fun m ξ ↦ Real.log (E m ξ) * (f m ξ - E m ξ)) = 0 := by
    have hlog : (fun m ξ ↦ Real.log (E m ξ) * (f m ξ - E m ξ)) =
        fun m ξ ↦ ⟪α, (f m ξ - E m ξ) • dvdmElemMoment l m ξ⟫_ℝ := by
      ext m ξ; simp [E, inner_smul_right, mul_comm]
    rw [hlog, ← inner_dvdmBracketVec α hdiff_mom]
    have hvec : dvdmBracketVec (fun m ξ ↦ (f m ξ - E m ξ) • dvdmElemMoment l m ξ) = 0 := by
      have hsub : (fun m ξ ↦ (f m ξ - E m ξ) • dvdmElemMoment l m ξ) =
          fun m ξ ↦ f m ξ • dvdmElemMoment l m ξ - E m ξ • dvdmElemMoment l m ξ := by
        ext m ξ k; simp [sub_smul]
      rw [hsub, dvdmBracketVec_sub hf_mom hE_mom, ← dvdmMacroVec_def, ← dvdmMacroVec_def, h_eq,
        sub_self]
    rw [hvec, inner_zero_right]
  have hbreg_int : ∀ m, Integrable (fun ξ : ℝ ↦ dvdmBregmanTerm (f m ξ) (E m ξ)) :=
    fun m ↦ ((hf_ent m).sub ((hE_ent m).add (hlin_int m))).congr
      (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, dvdmBregmanTerm_apply, E])
  have hbreg_nonneg : ∀ m ξ, 0 ≤ dvdmBregmanTerm (f m ξ) (E m ξ) :=
    fun m ξ ↦ dvdmBregmanTerm_nonneg (hf_nonneg m ξ) (hE_pos m ξ)
  have hbreg_eq :
      dvdmBracket (fun m ξ ↦ dvdmBregmanTerm (f m ξ) (E m ξ)) =
        dvdmEntropy f - dvdmEntropy E := by
    have hterm : ∀ m : Fin N, (∫ ξ : ℝ, dvdmBregmanTerm (f m ξ) (E m ξ)) =
        (∫ ξ : ℝ, (f m ξ * Real.log (f m ξ) - f m ξ)) -
          ((∫ ξ : ℝ, (E m ξ * Real.log (E m ξ) - E m ξ)) +
            (∫ ξ : ℝ, Real.log (E m ξ) * (f m ξ - E m ξ))) := fun m ↦ by
      have hsub : (fun ξ : ℝ ↦ dvdmBregmanTerm (f m ξ) (E m ξ)) =
          (fun ξ ↦ (f m ξ * Real.log (f m ξ) - f m ξ) -
            ((E m ξ * Real.log (E m ξ) - E m ξ) +
              Real.log (E m ξ) * (f m ξ - E m ξ))) := by
        ext ξ; simp only [dvdmBregmanTerm_apply]
      have hE_ent' : Integrable (fun ξ : ℝ ↦ E m ξ * Real.log (E m ξ) - E m ξ) := hE_ent m
      have hdiff : (∫ ξ : ℝ, (f m ξ * Real.log (f m ξ) - f m ξ) -
            ((E m ξ * Real.log (E m ξ) - E m ξ) +
              Real.log (E m ξ) * (f m ξ - E m ξ))) =
          (∫ ξ : ℝ, f m ξ * Real.log (f m ξ) - f m ξ) -
            ∫ ξ : ℝ, ((E m ξ * Real.log (E m ξ) - E m ξ) +
              Real.log (E m ξ) * (f m ξ - E m ξ)) :=
        integral_sub (hf_ent m) (hE_ent'.add (hlin_int m))
      have hsum : (∫ ξ : ℝ, ((E m ξ * Real.log (E m ξ) - E m ξ) +
            Real.log (E m ξ) * (f m ξ - E m ξ))) =
          (∫ ξ : ℝ, E m ξ * Real.log (E m ξ) - E m ξ) +
            ∫ ξ : ℝ, Real.log (E m ξ) * (f m ξ - E m ξ) :=
        integral_add hE_ent' (hlin_int m)
      rw [hsub, hdiff, hsum]
    simp only [dvdmBracket_apply, dvdmEntropy_apply]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change _ - (_ + dvdmBracket (fun m ξ ↦ Real.log (E m ξ) * (f m ξ - E m ξ))) = _
    rw [hlin_zero, add_zero]
  have hle : dvdmEntropy E ≤ dvdmEntropy f := by linarith [dvdmBracket_nonneg hbreg_nonneg]
  refine ⟨hle, ?_⟩
  constructor
  · intro heq m
    have hsum0 : (∑ k : Fin N, ∫ ξ : ℝ, dvdmBregmanTerm (f k ξ) (E k ξ)) = 0 := by
      change dvdmBracket (fun k ξ ↦ dvdmBregmanTerm (f k ξ) (E k ξ)) = 0; linarith
    have hm0 : (∫ ξ : ℝ, dvdmBregmanTerm (f m ξ) (E m ξ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ integral_nonneg (hbreg_nonneg k)).mp
        hsum0 m (Finset.mem_univ m)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (hbreg_nonneg m) (hbreg_int m)).mp hm0]
      with ξ hξ
    exact (dvdmBregmanTerm_eq_zero_iff (hf_nonneg m ξ) (hE_pos m ξ)).mp hξ
  · intro hae
    simp only [dvdmEntropy_apply]
    refine Finset.sum_congr rfl fun m _ ↦ integral_congr_ae ?_
    filter_upwards [hae m] with ξ hξ; rw [hξ]

/-- **Uniqueness of the exponential equilibrium multiplier (Theorem 2.1, L216–218)**:
given a full-rank direction set `l` with `0 < N`, two parameters `α, α' ∈ dvdmDomain` producing
the same `dvdmMacroVec` must be equal (`α' = α`). -/
theorem dvdmExpEquil_eq_of_macroVec_eq {D N : ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} (hl : IsDvdmDirectionSet l) (hN : 0 < N)
    {α α' : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (hα' : α' ∈ dvdmDomain)
    (h_eq : dvdmMacroVec l (dvdmExpEquil l α') = dvdmMacroVec l (dvdmExpEquil l α)) :
    α' = α := by
  have hle₁ := dvdmEntropy_dvdmExpEquil_le l hα (fun m ξ ↦ dvdmExpEquil_nonneg l α' m ξ)
    (fun m ↦ integrable_dvdmExpEquil_mul_log_sub l hα' m)
    (fun m ↦ integrable_dvdmExpEquil_smul_moment l hα' m) h_eq
  have hle₂ := dvdmEntropy_dvdmExpEquil_le l hα' (fun m ξ ↦ dvdmExpEquil_nonneg l α m ξ)
    (fun m ↦ integrable_dvdmExpEquil_mul_log_sub l hα m)
    (fun m ↦ integrable_dvdmExpEquil_smul_moment l hα m) h_eq.symm
  have hae : ∀ m : Fin N, dvdmExpEquil l α' m =ᵐ[volume] dvdmExpEquil l α m :=
    hle₁.2.mp (le_antisymm hle₁.1 hle₂.1)
  have hpt : ∀ m : Fin N, ∀ ξ : ℝ, ⟪α' - α, dvdmElemMoment l m ξ⟫_ℝ = 0 := fun m ξ ↦ by
    have hfun : dvdmExpEquil l α' m = dvdmExpEquil l α m :=
      (Continuous.ae_eq_iff_eq volume (continuous_dvdmExpEquil l α' m)
        (continuous_dvdmExpEquil l α m)).mp (hae m)
    have hval := congrArg Real.log (congrFun hfun ξ)
    simp only [dvdmExpEquil_apply, Real.log_exp] at hval
    rw [inner_sub_left, hval, sub_self]
  let δ := α' - α
  have hquad : ∀ m : Fin N, ∀ ξ : ℝ,
      dvdmHead δ + ξ * ⟪l m, dvdmMid δ⟫_ℝ + dvdmLast δ * (ξ ^ 2 / 2) = 0 := fun m ξ ↦ by
    simpa only [inner_dvdmElemMoment] using hpt m ξ
  let m0 : Fin N := ⟨0, hN⟩
  have hhead : dvdmHead δ = 0 := by simpa using hquad m0 0
  have hpos1 : ∀ m : Fin N, ⟪l m, dvdmMid δ⟫_ℝ + dvdmLast δ / 2 = 0 := fun m ↦ by
    have h1 := hquad m 1; rw [hhead] at h1; linarith
  have hneg1 : ∀ m : Fin N, -⟪l m, dvdmMid δ⟫_ℝ + dvdmLast δ / 2 = 0 := fun m ↦ by
    have h1 := hquad m (-1); rw [hhead] at h1; linarith
  have hlast : dvdmLast δ = 0 := by linarith [hpos1 m0, hneg1 m0]
  have hmid : dvdmMid δ = 0 :=
    hl.full_rank (dvdmMid δ) fun m ↦ by linarith [hpos1 m, hlast]
  exact sub_eq_zero.mp (dvdm_ext (by simpa [δ] using hhead) (by simpa [δ] using hmid)
    (by simpa [δ] using hlast))

/-- **Remark 2.2 (`rem:dvdm_dirNcons`)**: directional mass and energy are generally not conserved
individually even when the global macroscopic vector `(ρ, ρ U, ρ E)` agrees with equilibrium. -/
theorem exists_dvdm_dir_nonconservation :
    ∃ (l : Fin 2 → EuclideanSpace ℝ (Fin 2)) (α : EuclideanSpace ℝ (Fin (2 + 2)))
      (f : Fin 2 → ℝ → ℝ),
      IsDvdmDirectionSet l ∧ α ∈ dvdmDomain ∧ (∀ m ξ, 0 ≤ f m ξ) ∧
        (∀ m, Integrable (fun ξ : ℝ ↦ f m ξ * Real.log (f m ξ) - f m ξ)) ∧
        (∀ m, Integrable (fun ξ : ℝ ↦ f m ξ • dvdmElemMoment l m ξ)) ∧
        dvdmMacroVec l f = dvdmMacroVec l (dvdmExpEquil l α) ∧
        (∀ m : Fin 2, (∫ ξ : ℝ, f m ξ) ≠ dvdmDirDensity l α m) ∧
        (∀ m : Fin 2, (∫ ξ : ℝ, ξ ^ 2 * f m ξ) ≠
          dvdmDirDensity l α m * (dvdmDirVel l α m ^ 2 + dvdmSigmaSq α)) := by
  let l := coordDir 2
  let α : EuclideanSpace ℝ (Fin 4) := dvdmPack 0 0 (-1)
  have hα : α ∈ dvdmDomain := by simp [dvdmDomain, α]
  let C : ℝ := Real.sqrt (2 * Real.pi)
  let w : Fin 2 → ℝ := ![3 / 2 * C, 1 / 2 * C]
  let v : Fin 2 → ℝ≥0 := ![(1 / 2 : ℝ≥0), (5 / 2 : ℝ≥0)]
  let f : Fin 2 → ℝ → ℝ := fun m ξ ↦ w m * gaussianPDFReal 0 (v m) ξ
  have hw_nn : ∀ m, 0 ≤ w m := fun m ↦ by fin_cases m <;> dsimp [w] <;> positivity
  have hv_ne : ∀ m, v m ≠ 0 := fun m ↦ by fin_cases m <;> norm_num [v]
  have hσ : dvdmSigmaSq α = 1 := by simp [dvdmSigmaSq, α]
  have hu : ∀ m, dvdmDirVel l α m = 0 := fun m ↦ by simp [dvdmDirVel, α]
  have hρ : ∀ m, dvdmDirDensity l α m = C := fun m ↦ by simp [dvdmDirDensity, α, hσ, hu m, C]
  have hf_ent : ∀ m, Integrable (fun ξ : ℝ ↦ f m ξ * Real.log (f m ξ) - f m ξ) :=
    fun m ↦ integrable_const_mul_gaussianPDFReal_mul_log_sub 0 (hw_nn m) (hv_ne m)
  have hf_mom : ∀ m, Integrable (fun ξ : ℝ ↦ f m ξ • dvdmElemMoment l m ξ) := fun m ↦ by
    have h0 := (integrable_gaussianPDFReal 0 (v m)).const_mul (w m)
    have h1 : Integrable (fun ξ : ℝ ↦ (ξ * f m ξ) • l m) :=
      (((KineticTransport.integrable_pow_mul_gaussianPDFReal 0 (hv_ne m) 1).const_mul (w m)).congr
        (Filter.Eventually.of_forall fun ξ ↦ by dsimp [f]; ring)).smul_const (l m)
    have h2 : Integrable (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * f m ξ) :=
      (((KineticTransport.integrable_pow_mul_gaussianPDFReal 0 (hv_ne m) 2).const_mul
        (w m)).div_const 2).congr (Filter.Eventually.of_forall fun ξ ↦ by dsimp [f]; ring)
    refine ((dvdmSplitCLE 2).symm.toContinuousLinearMap.integrable_comp
      (h0.prodMk (h1.prodMk h2))).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp [dvdmElemMoment, f, smul_smul, mul_comm]
  have hint0 : ∀ m, (∫ ξ : ℝ, f m ξ) = w m := fun m ↦ by
    simp [f, integral_const_mul, integral_gaussianPDFReal_eq_one 0 (hv_ne m)]
  have hint1 : ∀ m, (∫ ξ : ℝ, ξ * f m ξ) = 0 := fun m ↦ by
    have heq : (fun ξ : ℝ ↦ ξ * f m ξ) = fun ξ ↦ w m * (gaussianPDFReal 0 (v m) ξ • ξ) :=
      funext fun ξ ↦ by simp only [f, smul_eq_mul]; ring
    rw [heq, integral_const_mul, ← integral_gaussianReal_eq_integral_smul (hv_ne m),
      integral_id_gaussianReal, mul_zero]
  have hint2 : ∀ m, (∫ ξ : ℝ, ξ ^ 2 * f m ξ) = w m * (v m : ℝ) := fun m ↦ by
    have heq : (fun ξ : ℝ ↦ ξ ^ 2 * f m ξ) =
        fun ξ ↦ w m * (gaussianPDFReal 0 (v m) ξ • (ξ ^ 2)) :=
      funext fun ξ ↦ by simp only [f, smul_eq_mul]; ring
    rw [heq, integral_const_mul, ← integral_gaussianReal_eq_integral_smul (hv_ne m),
      TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
  have hv0 : (v 0 : ℝ) = 1 / 2 := rfl
  have hv1 : (v 1 : ℝ) = 5 / 2 := rfl
  have hw0 : w 0 = 3 / 2 * C := rfl
  have hw1 : w 1 = 1 / 2 * C := rfl
  have hmacro : dvdmMacroVec l f = dvdmMacroVec l (dvdmExpEquil l α) := by
    rw [dvdmMacroVec_dvdmExpEquil l hα]
    refine dvdm_ext ?_ ?_ ?_
    · rw [dvdmHead_dvdmMacroVec l hf_mom, dvdmHead_dvdmPack, dvdmBracket_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, hint0 0, hint0 1, hρ 0, hρ 1, hw0, hw1]; ring
    · rw [dvdmMid_dvdmMacroVec l hf_mom, dvdmMid_dvdmPack, Fin.sum_univ_two, Fin.sum_univ_two,
        hint1 0, hint1 1, hu 0, hu 1]; simp
    · rw [dvdmLast_dvdmMacroVec l hf_mom, dvdmLast_dvdmPack, Fin.sum_univ_two, Fin.sum_univ_two]
      have hdiv : ∀ m, (∫ ξ : ℝ, (ξ ^ 2 / 2) * f m ξ) = w m * (v m : ℝ) / 2 := fun m ↦ by
        have heq : (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * f m ξ) = fun ξ ↦ (ξ ^ 2 * f m ξ) / 2 :=
          funext fun _ ↦ by ring
        rw [heq, integral_div, hint2 m]
      rw [hdiv 0, hdiv 1, hρ 0, hρ 1, hu 0, hu 1, hσ, hw0, hw1, hv0, hv1]; ring
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨l, α, f, isDvdmDirectionSet_coordDir 2, hα,
    fun m ξ ↦ mul_nonneg (hw_nn m) (gaussianPDFReal_nonneg _ _ _),
    hf_ent, hf_mom, hmacro, ?_, ?_⟩
  · intro m; rw [hint0 m, hρ m]; fin_cases m
    · dsimp; rw [hw0]; linarith
    · dsimp; rw [hw1]; linarith
  · intro m; rw [hint2 m, hρ m, hu m, hσ]; fin_cases m
    · dsimp; rw [hw0, hv0]; linarith
    · dsimp; rw [hw1, hv1]; linarith

/-! ## Dual Optimization Problem (Proposition 2.5) -/

/-- Dual convex objective `J(α) = ⟨exp ⟪α, m_L⟫⟩_L - ⟪ρVec, α⟫` (Eq. `eq:J_def`). -/
noncomputable def dvdmDualObj {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) : ℝ :=
  dvdmBracket (dvdmExpEquil l α) - ⟪ρVec, α⟫_ℝ

theorem dvdmDualObj_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmDualObj l ρVec α = dvdmBracket (dvdmExpEquil l α) - ⟪ρVec, α⟫_ℝ := by rfl

theorem dvdmDualObj_apply {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmDualObj l ρVec α = (∑ m : Fin N, ∫ ξ : ℝ, dvdmExpEquil l α m ξ) - ⟪ρVec, α⟫_ℝ := by rfl

/-- Closed-form expression for `J(α)` in terms of directional densities `ρ_m` on `dvdmDomain`. -/
theorem dvdmDualObj_eq_sum_dirDensity {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec : EuclideanSpace ℝ (Fin (D + 2))) {α : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) :
    dvdmDualObj l ρVec α = (∑ m : Fin N, dvdmDirDensity l α m) - ⟪ρVec, α⟫_ℝ := by
  rw [dvdmDualObj_apply]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ integral_dvdmExpEquil l hα m

/-- Closed-form Gaussian formula for `J(α)` on `dvdmDomain` (Eq. `eq:J_detail`). -/
theorem dvdmDualObj_eq_sum_gaussian {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec : EuclideanSpace ℝ (Fin (D + 2))) {α : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) :
    dvdmDualObj l ρVec α =
      (∑ m : Fin N,
        Real.sqrt (2 * Real.pi / (-dvdmLast α)) *
          Real.exp (dvdmHead α + ⟪l m, dvdmMid α⟫_ℝ ^ 2 / (2 * (-dvdmLast α)))) -
        ⟪ρVec, α⟫_ℝ := by
  rw [dvdmDualObj_eq_sum_dirDensity l ρVec hα]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hlast_pos : 0 < -dvdmLast α := neg_pos.mpr hα
  rw [dvdmDirDensity, dvdmDirVel, dvdmSigmaSq]
  have h1 : 2 * Real.pi * -(dvdmLast α)⁻¹ = 2 * Real.pi / (-dvdmLast α) := by
    rw [neg_inv, div_eq_mul_inv]
  have h2 :
      ⟪l m, -(dvdmLast α)⁻¹ • dvdmMid α⟫_ℝ ^ 2 / (2 * -(dvdmLast α)⁻¹) =
        ⟪l m, dvdmMid α⟫_ℝ ^ 2 / (2 * (-dvdmLast α)) := by
    rw [real_inner_smul_right]; field_simp [hlast_pos.ne']
  rw [h1, h2]

private lemma hasFDerivAt_dvdmDirDensity {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {α : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) (m : Fin N) :
    HasFDerivAt (fun β ↦ dvdmDirDensity l β m)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2)))
        (dvdmDirDensity l α m •
          dvdmPack 1 (dvdmDirVel l α m • l m)
            ((dvdmDirVel l α m ^ 2 + dvdmSigmaSq α) / 2))) α := by
  let s : EuclideanSpace ℝ (Fin (D + 2)) → ℝ := fun β ↦ -dvdmLast β
  let s' : EuclideanSpace ℝ (Fin (D + 2)) →L[ℝ] ℝ := -dvdmLastCLM D
  have hs : HasFDerivAt s s' α := by
    convert (dvdmLastCLM D).hasFDerivAt.neg using 1
    ext β; simp [s, dvdmLastCLM_apply]
  have hs_pos : 0 < s α := neg_pos.mpr hα
  have hσ : HasFDerivAt (fun β ↦ (s β)⁻¹) (-((s α) ^ 2)⁻¹ • s') α :=
    (hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt α hs
  have h2πσ : HasFDerivAt (fun β ↦ 2 * Real.pi * (s β)⁻¹)
      ((2 * Real.pi) • (-((s α) ^ 2)⁻¹ • s')) α := hσ.const_mul (2 * Real.pi)
  have h2πσ_ne : 2 * Real.pi * (s α)⁻¹ ≠ 0 := by positivity
  have hsqrt := h2πσ.sqrt h2πσ_ne
  let b : EuclideanSpace ℝ (Fin (D + 2)) → ℝ := fun β ↦ ⟪l m, dvdmMid β⟫_ℝ
  let b' : EuclideanSpace ℝ (Fin (D + 2)) →L[ℝ] ℝ := (innerSL ℝ (l m)).comp (dvdmMidCLM D)
  have hb : HasFDerivAt b b' α := by
    convert b'.hasFDerivAt using 1
    ext β; simp [b, b', dvdmMidCLM_apply]
  have hb2 : HasFDerivAt (fun β ↦ (b β) ^ 2) ((2 * b α) • b') α := by
    refine ((hasDerivAt_pow 2 (b α)).comp_hasFDerivAt α hb).congr_fderiv ?_
    ext η; simp [smul_eq_mul]
  have hnum : HasFDerivAt (fun β ↦ (b β) ^ 2 * (s β)⁻¹ / 2)
      ((1 / 2 : ℝ) • ((b α) ^ 2 • (-((s α) ^ 2)⁻¹ • s') +
        (s α)⁻¹ • ((2 * b α) • b'))) α := by
    refine (((hb2.mul hσ).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun β ↦ by simp [div_eq_mul_inv]; ring)).congr_fderiv ?_
    ext η; simp [smul_eq_mul]
  have hhead : HasFDerivAt (fun β ↦ dvdmHead β) (dvdmHeadCLM D) α := by
    convert (dvdmHeadCLM D).hasFDerivAt using 1
    ext β; simp [dvdmHeadCLM_apply]
  have hexp_arg : HasFDerivAt (fun β ↦ dvdmHead β + (b β) ^ 2 * (s β)⁻¹ / 2)
      (dvdmHeadCLM D + (1 / 2 : ℝ) • ((b α) ^ 2 • (-((s α) ^ 2)⁻¹ • s') +
        (s α)⁻¹ • ((2 * b α) • b'))) α :=
    hhead.add hnum
  have hprod := hsqrt.mul hexp_arg.exp
  have heq_fun :
      ((fun β ↦ Real.sqrt (2 * Real.pi * (s β)⁻¹)) *
        (fun β ↦ Real.exp (dvdmHead β + (b β) ^ 2 * (s β)⁻¹ / 2))) =
      fun β ↦ dvdmDirDensity l β m := by
    ext β
    rw [Pi.mul_apply, dvdmDirDensity, dvdmDirVel, dvdmSigmaSq]
    have hs_eq : (s β)⁻¹ = -(dvdmLast β)⁻¹ := by simp only [s]; rw [neg_inv]
    rw [hs_eq, real_inner_smul_right]
    rcases eq_or_ne (dvdmLast β) 0 with h0 | h0
    · simp [h0]
    · have hpow : (-(dvdmLast β)⁻¹ * ⟪l m, dvdmMid β⟫_ℝ) ^ 2 / (2 * -(dvdmLast β)⁻¹) =
          ⟪l m, dvdmMid β⟫_ℝ ^ 2 * -(dvdmLast β)⁻¹ / 2 := by field_simp [h0]
      rw [hpow]
  rw [heq_fun] at hprod
  refine hprod.congr_fderiv ?_
  ext η
  have hσ_eq : dvdmSigmaSq α = (s α)⁻¹ := by simp only [dvdmSigmaSq, s]; rw [neg_inv]
  have hu_eq : dvdmDirVel l α m = b α * (s α)⁻¹ := by
    simp [dvdmDirVel, b, hσ_eq, real_inner_smul_right, mul_comm]
  have hρ_eq : dvdmDirDensity l α m =
      Real.sqrt (2 * Real.pi * (s α)⁻¹) *
        Real.exp (dvdmHead α + (b α) ^ 2 * (s α)⁻¹ / 2) := by
    rw [dvdmDirDensity, hσ_eq, hu_eq]
    have hpow : (b α * (s α)⁻¹) ^ 2 / (2 * (s α)⁻¹) = (b α) ^ 2 * (s α)⁻¹ / 2 := by
      field_simp [hs_pos.ne']
    rw [hpow]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (s α)⁻¹) := Real.sqrt_pos.mpr (by positivity)
  have hsq_sqrt : Real.sqrt (2 * Real.pi / s α) ^ 2 = 2 * Real.pi / s α :=
    Real.sq_sqrt (by positivity)
  rw [InnerProductSpace.toDual_apply_apply, inner_eq_dvdmHead_mid_last, dvdmHead_smul,
    dvdmMid_smul, dvdmLast_smul, dvdmHead_dvdmPack, dvdmMid_dvdmPack, dvdmLast_dvdmPack]
  simp only [add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul,
    dvdmHeadCLM_apply, dvdmLastCLM_apply, dvdmMidCLM_apply, innerSL_apply_apply, s', b']
  rw [hρ_eq, hσ_eq, hu_eq]
  simp_rw [real_inner_smul_left]
  field_simp [hs_pos.ne', hsqrt_pos.ne']
  rw [hsq_sqrt]
  field_simp [hs_pos.ne']
  ring

/-- **Gradient of the dual objective (Proposition 2.5)**:
for `α ∈ dvdmDomain`, `∇ J(α) = dvdmMacroVec l (dvdmExpEquil l α) - ρVec`. -/
theorem hasGradientAt_dvdmDualObj {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec : EuclideanSpace ℝ (Fin (D + 2))) {α : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) :
    HasGradientAt (dvdmDualObj l ρVec)
      (dvdmMacroVec l (dvdmExpEquil l α) - ρVec) α := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let F : EuclideanSpace ℝ (Fin (D + 2)) → ℝ :=
    fun β ↦ (∑ m : Fin N, dvdmDirDensity l β m) - ⟪ρVec, β⟫_ℝ
  have hsum := HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦
    hasFDerivAt_dvdmDirDensity l hα m
  have hF : HasFDerivAt F
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2)))
        (dvdmMacroVec l (dvdmExpEquil l α) - ρVec)) α := by
    refine (hsum.sub (innerSL ℝ ρVec).hasFDerivAt).congr_fderiv ?_
    ext η
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum,
      Finset.sum_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      dvdmMacroVec_dvdmExpEquil l hα, inner_sub_left]
    congr 1
    rw [inner_eq_dvdmHead_mid_last, dvdmHead_dvdmPack, dvdmMid_dvdmPack, dvdmLast_dvdmPack,
      Finset.sum_mul, sum_inner, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_eq_dvdmHead_mid_last, dvdmHead_smul,
      dvdmMid_smul, dvdmLast_smul, dvdmHead_dvdmPack, dvdmMid_dvdmPack, dvdmLast_dvdmPack,
      smul_smul]
    ring
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_dvdmDomain.mem_nhds hα] with β hβ
  exact dvdmDualObj_eq_sum_dirDensity l ρVec hβ

/-- **Centered 3-square Hessian integral decomposition**:
in centered velocity `z = ξ - u_m`,
`∫ ⟪η, m_m(ξ)⟫² E_m(ξ) dξ = ρ_m ((A + B u_m + C(u_m² + σ²)/2)² + σ² (B + C u_m)² + σ⁴ C² / 2)`. -/
theorem integral_inner_sq_mul_dvdmExpEquil {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {α : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) (η : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) :
    (∫ ξ : ℝ, ⟪η, dvdmElemMoment l m ξ⟫_ℝ ^ 2 * dvdmExpEquil l α m ξ) =
      dvdmDirDensity l α m *
        ((dvdmHead η + ⟪l m, dvdmMid η⟫_ℝ * dvdmDirVel l α m +
            dvdmLast η * (dvdmDirVel l α m ^ 2 + dvdmSigmaSq α) / 2) ^ 2 +
          dvdmSigmaSq α * (⟪l m, dvdmMid η⟫_ℝ + dvdmLast η * dvdmDirVel l α m) ^ 2 +
          dvdmSigmaSq α ^ 2 * dvdmLast η ^ 2 / 2) := by
  let u := dvdmDirVel l α m
  let σSq := dvdmSigmaSq α
  let v : ℝ≥0 := Real.toNNReal σSq
  have hσ_pos : 0 < σSq := dvdmSigmaSq_pos hα
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hσ_pos)
  have hv_coe : (v : ℝ) = σSq := Real.coe_toNNReal σSq hσ_pos.le
  let c₀ := dvdmHead η + ⟪l m, dvdmMid η⟫_ℝ * u + dvdmLast η * u ^ 2 / 2
  let c₁ := ⟪l m, dvdmMid η⟫_ℝ + dvdmLast η * u
  let c₂ := dvdmLast η / 2
  have hexpand : ∀ ξ : ℝ, ⟪η, dvdmElemMoment l m ξ⟫_ℝ ^ 2 =
      c₀ ^ 2 + (2 * c₀ * c₁) * (ξ - u) + (c₁ ^ 2 + 2 * c₀ * c₂) * (ξ - u) ^ 2 +
        (2 * c₁ * c₂) * (ξ - u) ^ 3 + c₂ ^ 2 * (ξ - u) ^ 4 := fun ξ ↦ by
    rw [inner_dvdmElemMoment]; dsimp only [c₀, c₁, c₂]; ring
  have heq : (fun ξ : ℝ ↦ ⟪η, dvdmElemMoment l m ξ⟫_ℝ ^ 2 * dvdmExpEquil l α m ξ) =
      fun ξ ↦ dvdmDirDensity l α m *
        (gaussianPDFReal u v ξ • (⟪η, dvdmElemMoment l m ξ⟫_ℝ ^ 2)) := by
    ext ξ; rw [dvdmExpEquil_eq_gaussianPDFReal l hα m ξ, smul_eq_mul]; ring
  rw [heq, integral_const_mul, ← integral_gaussianReal_eq_integral_smul hv]
  let μ := gaussianReal u v
  change dvdmDirDensity l α m * (∫ ξ : ℝ, ⟪η, dvdmElemMoment l m ξ⟫_ℝ ^ 2 ∂μ) = _
  have hmem : ∀ k : ℕ, Integrable (fun ξ : ℝ ↦ (ξ - u) ^ k) μ := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simpa [Real.norm_eq_abs] using
        (((memLp_id_gaussianReal k).sub (memLp_const u)).integrable_norm_pow hk).mono'
          ((measurable_id.sub_const u).pow_const k).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ by simp [Real.norm_eq_abs])
  have h0 : (∫ _ : ℝ, (c₀ ^ 2 : ℝ) ∂μ) = c₀ ^ 2 := by simp [μ]
  have h1 : (∫ ξ : ℝ, (2 * c₀ * c₁) * (ξ - u) ∂μ) = 0 := by
    rw [integral_const_mul]
    have hcm : (∫ ξ : ℝ, (ξ - u) ∂μ) = centralMoment id (2 * 0 + 1) μ := by
      simp [centralMoment, μ, integral_id_gaussianReal]
    rw [hcm, TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal, mul_zero]
  have h2 : (∫ ξ : ℝ, (c₁ ^ 2 + 2 * c₀ * c₂) * (ξ - u) ^ 2 ∂μ) =
      (c₁ ^ 2 + 2 * c₀ * c₂) * σSq := by
    rw [integral_const_mul]
    have hcm : (∫ ξ : ℝ, (ξ - u) ^ 2 ∂μ) = centralMoment id (2 * 1) μ := by
      simp [centralMoment, μ, integral_id_gaussianReal]
    rw [hcm, TauCeti.Probability.centralMoment_id_two_mul_gaussianReal, hv_coe]
    simp [Nat.doubleFactorial]
  have h3 : (∫ ξ : ℝ, (2 * c₁ * c₂) * (ξ - u) ^ 3 ∂μ) = 0 := by
    rw [integral_const_mul]
    have hcm : (∫ ξ : ℝ, (ξ - u) ^ 3 ∂μ) = centralMoment id (2 * 1 + 1) μ := by
      simp [centralMoment, μ, integral_id_gaussianReal]
    rw [hcm, TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal, mul_zero]
  have h4 : (∫ ξ : ℝ, c₂ ^ 2 * (ξ - u) ^ 4 ∂μ) = c₂ ^ 2 * (3 * σSq ^ 2) := by
    rw [integral_const_mul, TauCeti.Probability.integral_sub_pow_four_gaussianReal, hv_coe]
  have hi0 : Integrable (fun _ : ℝ ↦ c₀ ^ 2) μ := integrable_const _
  have hi1 : Integrable (fun ξ : ℝ ↦ (2 * c₀ * c₁) * (ξ - u)) μ :=
    ((hmem 1).congr (Filter.Eventually.of_forall fun _ ↦ by simp)).const_mul _
  have hi2 : Integrable (fun ξ : ℝ ↦ (c₁ ^ 2 + 2 * c₀ * c₂) * (ξ - u) ^ 2) μ :=
    (hmem 2).const_mul _
  have hi3 : Integrable (fun ξ : ℝ ↦ (2 * c₁ * c₂) * (ξ - u) ^ 3) μ :=
    (hmem 3).const_mul _
  have hi4 : Integrable (fun ξ : ℝ ↦ c₂ ^ 2 * (ξ - u) ^ 4) μ :=
    (hmem 4).const_mul _
  have hi01 : Integrable (fun ξ : ℝ ↦ c₀ ^ 2 + (2 * c₀ * c₁) * (ξ - u)) μ :=
    (hi0.add hi1).congr (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply])
  have hi012 : Integrable (fun ξ : ℝ ↦
      (c₀ ^ 2 + (2 * c₀ * c₁) * (ξ - u)) + (c₁ ^ 2 + 2 * c₀ * c₂) * (ξ - u) ^ 2) μ :=
    (hi01.add hi2).congr (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply])
  have hi0123 : Integrable (fun ξ : ℝ ↦
      ((c₀ ^ 2 + (2 * c₀ * c₁) * (ξ - u)) + (c₁ ^ 2 + 2 * c₀ * c₂) * (ξ - u) ^ 2) +
        (2 * c₁ * c₂) * (ξ - u) ^ 3) μ :=
    (hi012.add hi3).congr (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply])
  have hexpand_fn : (fun ξ : ℝ ↦ ⟪η, dvdmElemMoment l m ξ⟫_ℝ ^ 2) =
      fun ξ ↦ ((c₀ ^ 2 + (2 * c₀ * c₁) * (ξ - u)) +
        (c₁ ^ 2 + 2 * c₀ * c₂) * (ξ - u) ^ 2 +
        (2 * c₁ * c₂) * (ξ - u) ^ 3) +
        c₂ ^ 2 * (ξ - u) ^ 4 := funext hexpand
  rw [hexpand_fn, integral_add hi0123 hi4, integral_add hi012 hi3,
    integral_add hi01 hi2, integral_add hi0 hi1, h0, h1, h2, h3, h4]
  congr 1; dsimp only [c₀, c₁, c₂, u, σSq]; ring

private noncomputable def dvdmLineDeriv {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρVec α η : EuclideanSpace ℝ (Fin (D + 2)))
    (s : ℝ) : ℝ :=
  (∑ m : Fin N, dvdmDirDensity l (α + s • η) m *
      (dvdmHead η + ⟪l m, dvdmMid η⟫_ℝ * dvdmDirVel l (α + s • η) m +
        dvdmLast η * (dvdmDirVel l (α + s • η) m ^ 2 + dvdmSigmaSq (α + s • η)) / 2)) -
    ⟪ρVec, η⟫_ℝ

private noncomputable def dvdmLineHessian {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (α η : EuclideanSpace ℝ (Fin (D + 2))) : ℝ :=
  ∑ m : Fin N, dvdmDirDensity l α m *
    ((dvdmHead η + ⟪l m, dvdmMid η⟫_ℝ * dvdmDirVel l α m +
        dvdmLast η * (dvdmDirVel l α m ^ 2 + dvdmSigmaSq α) / 2) ^ 2 +
      dvdmSigmaSq α * (⟪l m, dvdmMid η⟫_ℝ + dvdmLast η * dvdmDirVel l α m) ^ 2 +
      dvdmSigmaSq α ^ 2 * dvdmLast η ^ 2 / 2)

private lemma dvdmLineHessian_nonneg {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain)
    (η : EuclideanSpace ℝ (Fin (D + 2))) :
    0 ≤ dvdmLineHessian l α η :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (dvdmDirDensity_pos l hα m).le
    (by have hσ := (dvdmSigmaSq_pos hα).le; positivity)

private lemma dvdmLineHessian_pos {D N : ℕ} {l : Fin N → EuclideanSpace ℝ (Fin D)}
    (hl : IsDvdmDirectionSet l) (hN : 0 < N) {α : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) {η : EuclideanSpace ℝ (Fin (D + 2))} (hη : η ≠ 0) :
    0 < dvdmLineHessian l α η := by
  refine lt_of_le_of_ne (dvdmLineHessian_nonneg l hα η) (Ne.symm fun h0 ↦ hη ?_)
  have hm0 : ∀ m : Fin N,
      (dvdmHead η + ⟪l m, dvdmMid η⟫_ℝ * dvdmDirVel l α m +
          dvdmLast η * (dvdmDirVel l α m ^ 2 + dvdmSigmaSq α) / 2) ^ 2 +
        dvdmSigmaSq α * (⟪l m, dvdmMid η⟫_ℝ + dvdmLast η * dvdmDirVel l α m) ^ 2 +
        dvdmSigmaSq α ^ 2 * dvdmLast η ^ 2 / 2 = 0 := fun m ↦
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (dvdmDirDensity_pos l hα k).le
          (by have hσ := (dvdmSigmaSq_pos hα).le; positivity)).mp h0 m
        (Finset.mem_univ m))).resolve_left (dvdmDirDensity_pos l hα m).ne'
  have hσ_pos : 0 < dvdmSigmaSq α := dvdmSigmaSq_pos hα
  let m0 : Fin N := ⟨0, hN⟩
  have hlast : dvdmLast η = 0 := by
    have h1 : 0 ≤ (dvdmHead η + ⟪l m0, dvdmMid η⟫_ℝ * dvdmDirVel l α m0 +
        dvdmLast η * (dvdmDirVel l α m0 ^ 2 + dvdmSigmaSq α) / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ dvdmSigmaSq α * (⟪l m0, dvdmMid η⟫_ℝ + dvdmLast η * dvdmDirVel l α m0) ^ 2 :=
      mul_nonneg hσ_pos.le (sq_nonneg _)
    have h3 : 0 ≤ dvdmSigmaSq α ^ 2 * dvdmLast η ^ 2 / 2 := by positivity
    have h3z : dvdmSigmaSq α ^ 2 * dvdmLast η ^ 2 = 0 := by linarith [hm0 m0]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h3z).resolve_left (sq_pos_of_pos hσ_pos).ne')
  have hmid : dvdmMid η = 0 := by
    refine hl.full_rank (dvdmMid η) fun m ↦ ?_
    have hm := hm0 m; rw [hlast] at hm
    have h1 : 0 ≤ (dvdmHead η + ⟪l m, dvdmMid η⟫_ℝ * dvdmDirVel l α m +
        0 * (dvdmDirVel l α m ^ 2 + dvdmSigmaSq α) / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ dvdmSigmaSq α * (⟪l m, dvdmMid η⟫_ℝ + 0 * dvdmDirVel l α m) ^ 2 :=
      mul_nonneg hσ_pos.le (sq_nonneg _)
    have h3 : 0 ≤ dvdmSigmaSq α ^ 2 * (0 : ℝ) ^ 2 / 2 := by positivity
    have h2z : dvdmSigmaSq α * (⟪l m, dvdmMid η⟫_ℝ + 0 * dvdmDirVel l α m) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp (by simpa using (mul_eq_zero.mp h2z).resolve_left hσ_pos.ne')
  have hhead : dvdmHead η = 0 := by
    have hm := hm0 m0; rw [hlast, hmid, inner_zero_right] at hm
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (dvdmSigmaSq α), sq_nonneg (dvdmHead η)])
  exact dvdm_ext (by simpa using hhead) (by simpa using hmid) (by simpa using hlast)

private lemma hasDerivAt_dvdmDualObj_line {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρVec α η : EuclideanSpace ℝ (Fin (D + 2)))
    {t : ℝ} (ht : α + t • η ∈ dvdmDomain) :
    HasDerivAt (fun s : ℝ ↦ dvdmDualObj l ρVec (α + s • η))
      (dvdmLineDeriv l ρVec α η t) t := by
  have hg := (hasGradientAt_dvdmDualObj l ρVec ht).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ α + s • η) η t := by
    simpa using ((hasDerivAt_id t).smul_const η).const_add α
  refine (hg.comp_hasDerivAt t hline).congr_deriv ?_
  rw [dvdmLineDeriv, InnerProductSpace.toDual_apply_apply, dvdmMacroVec_dvdmExpEquil l ht,
    inner_sub_left, inner_eq_dvdmHead_mid_last, dvdmHead_dvdmPack, dvdmMid_dvdmPack,
    dvdmLast_dvdmPack]
  congr 1
  rw [Finset.sum_mul, sum_inner, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [real_inner_smul_left]; ring

private lemma hasDerivAt_dvdmLineDeriv {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρVec α η : EuclideanSpace ℝ (Fin (D + 2)))
    {t : ℝ} (ht : α + t • η ∈ dvdmDomain) :
    HasDerivAt (dvdmLineDeriv l ρVec α η) (dvdmLineHessian l (α + t • η) η) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ α + s • η) η t := by
    simpa using ((hasDerivAt_id t).smul_const η).const_add α
  have hterm : ∀ m : Fin N, HasDerivAt
      (fun s : ℝ ↦ dvdmDirDensity l (α + s • η) m *
        (dvdmHead η + ⟪l m, dvdmMid η⟫_ℝ * dvdmDirVel l (α + s • η) m +
          dvdmLast η * (dvdmDirVel l (α + s • η) m ^ 2 + dvdmSigmaSq (α + s • η)) / 2))
      (dvdmDirDensity l (α + t • η) m *
        ((dvdmHead η + ⟪l m, dvdmMid η⟫_ℝ * dvdmDirVel l (α + t • η) m +
            dvdmLast η * (dvdmDirVel l (α + t • η) m ^ 2 + dvdmSigmaSq (α + t • η)) / 2) ^ 2 +
          dvdmSigmaSq (α + t • η) *
            (⟪l m, dvdmMid η⟫_ℝ + dvdmLast η * dvdmDirVel l (α + t • η) m) ^ 2 +
          dvdmSigmaSq (α + t • η) ^ 2 * dvdmLast η ^ 2 / 2)) t := fun m ↦ by
    let β := α + t • η
    have hρ : HasDerivAt (fun s : ℝ ↦ dvdmDirDensity l (α + s • η) m)
        (dvdmDirDensity l β m *
          (dvdmHead η + ⟪l m, dvdmMid η⟫_ℝ * dvdmDirVel l β m +
            dvdmLast η * (dvdmDirVel l β m ^ 2 + dvdmSigmaSq β) / 2)) t := by
      refine ((hasFDerivAt_dvdmDirDensity l ht m).comp_hasDerivAt t hline).congr_deriv ?_
      rw [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
        inner_eq_dvdmHead_mid_last, dvdmHead_dvdmPack, dvdmMid_dvdmPack, dvdmLast_dvdmPack,
        real_inner_smul_left]
      ring
    have hs_pos : 0 < -dvdmLast β := neg_pos.mpr ht
    have hs_line : HasDerivAt (fun s : ℝ ↦ -dvdmLast (α + s • η)) (-dvdmLast η) t := by
      have : (fun s : ℝ ↦ -dvdmLast (α + s • η)) = fun s ↦ -dvdmLast α + s * (-dvdmLast η) := by
        ext s; simp; ring
      rw [this]
      simpa using (((hasDerivAt_id t).mul_const (-dvdmLast η)).const_add (-dvdmLast α))
    have hσ : HasDerivAt (fun s : ℝ ↦ dvdmSigmaSq (α + s • η))
        (dvdmLast η * dvdmSigmaSq β ^ 2) t := by
      have heq : (fun s : ℝ ↦ dvdmSigmaSq (α + s • η)) =
          fun s ↦ (-dvdmLast (α + s • η))⁻¹ := by
        ext s; simp only [dvdmSigmaSq]; rw [neg_inv]
      rw [heq]
      refine ((hasDerivAt_inv hs_pos.ne').comp t hs_line).congr_deriv ?_
      have hσ_eq : dvdmSigmaSq β = (-dvdmLast β)⁻¹ := by simp only [dvdmSigmaSq]; rw [neg_inv]
      rw [hσ_eq]; ring
    have hb_line : HasDerivAt (fun s : ℝ ↦ ⟪l m, dvdmMid (α + s • η)⟫_ℝ)
        ⟪l m, dvdmMid η⟫_ℝ t := by
      have : (fun s : ℝ ↦ ⟪l m, dvdmMid (α + s • η)⟫_ℝ) =
          fun s ↦ ⟪l m, dvdmMid α⟫_ℝ + s * ⟪l m, dvdmMid η⟫_ℝ := by
        ext s; simp [inner_add_right, real_inner_smul_right]
      rw [this]
      simpa using (((hasDerivAt_id t).mul_const ⟪l m, dvdmMid η⟫_ℝ).const_add
        ⟪l m, dvdmMid α⟫_ℝ)
    have hu : HasDerivAt (fun s : ℝ ↦ dvdmDirVel l (α + s • η) m)
        (dvdmSigmaSq β * (⟪l m, dvdmMid η⟫_ℝ + dvdmLast η * dvdmDirVel l β m)) t := by
      have heq : (fun s : ℝ ↦ dvdmDirVel l (α + s • η) m) =
          fun s ↦ ⟪l m, dvdmMid (α + s • η)⟫_ℝ * dvdmSigmaSq (α + s • η) := by
        ext s; simp only [dvdmDirVel, real_inner_smul_right]; rw [mul_comm]
      rw [heq]
      refine (hb_line.mul hσ).congr_deriv ?_
      have hu_eq : dvdmDirVel l β m = ⟪l m, dvdmMid β⟫_ℝ * dvdmSigmaSq β := by
        simp only [dvdmDirVel, real_inner_smul_right]; rw [mul_comm]
      rw [hu_eq]; ring
    have hM : HasDerivAt
        (fun s : ℝ ↦ dvdmHead η + ⟪l m, dvdmMid η⟫_ℝ * dvdmDirVel l (α + s • η) m +
          dvdmLast η * (dvdmDirVel l (α + s • η) m ^ 2 + dvdmSigmaSq (α + s • η)) / 2)
        (dvdmSigmaSq β * (⟪l m, dvdmMid η⟫_ℝ + dvdmLast η * dvdmDirVel l β m) ^ 2 +
          dvdmSigmaSq β ^ 2 * dvdmLast η ^ 2 / 2) t := by
      have h1 := (hu.const_mul ⟪l m, dvdmMid η⟫_ℝ).const_add (dvdmHead η)
      have h2 := (((hu.pow 2).add hσ).const_mul (dvdmLast η)).div_const 2
      refine (h1.add h2).congr_deriv ?_; ring
    refine (hρ.mul hM).congr_deriv ?_; ring
  have hsum := (HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ hterm m).sub_const ⟪ρVec, η⟫_ℝ
  exact hsum

private lemma segment_mem_dvdmDomain {D : ℕ} {α β : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) (hβ : β ∈ dvdmDomain) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    α + s • (β - α) ∈ dvdmDomain := by
  have heq : α + s • (β - α) = (1 - s) • α + s • β := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [heq]
  exact convex_dvdmDomain hα hβ (sub_nonneg.mpr hs.2) hs.1 (by ring)

private lemma convexOn_dvdmDualObj_line {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec : EuclideanSpace ℝ (Fin (D + 2))) {α β : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) (hβ : β ∈ dvdmDomain) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun s : ℝ ↦ dvdmDualObj l ρVec (α + s • (β - α))) := by
  have hmem := fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦ segment_mem_dvdmDomain hα hβ hs
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (fun s hs ↦
      (hasDerivAt_dvdmDualObj_line l ρVec α (β - α) (hmem s hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦
      (hasDerivAt_dvdmDualObj_line l ρVec α (β - α)
        (hmem s (interior_subset hs))).hasDerivWithinAt)
    (fun s hs ↦
      (hasDerivAt_dvdmLineDeriv l ρVec α (β - α)
        (hmem s (interior_subset hs))).hasDerivWithinAt)
    (fun s hs ↦ dvdmLineHessian_nonneg l (hmem s (interior_subset hs)) (β - α))

/-- **Convexity of the dual objective `dvdmDualObj` on `dvdmDomain`**. -/
theorem convexOn_dvdmDualObj {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec : EuclideanSpace ℝ (Fin (D + 2))) :
    ConvexOn ℝ dvdmDomain (dvdmDualObj l ρVec) := by
  refine ⟨convex_dvdmDomain, fun α hα β hβ a b ha hb hab ↦ ?_⟩
  have hineq := (convexOn_dvdmDualObj_line l ρVec hα hβ).2
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) ha hb hab
  have heq_pt : α + b • (β - α) = a • α + b • β := by
    have ha' : a = 1 - b := by linarith
    rw [ha', smul_sub, sub_smul, one_smul]; abel
  simpa [heq_pt] using hineq

/-- **Strict convexity of the dual objective (Proposition 2.5)**:
given a full-rank direction set `l` with `0 < N`, `dvdmDualObj l ρVec` is strictly convex on
`dvdmDomain`. -/
theorem strictConvexOn_dvdmDualObj {D N : ℕ} {l : Fin N → EuclideanSpace ℝ (Fin D)}
    (hl : IsDvdmDirectionSet l) (hN : 0 < N) (ρVec : EuclideanSpace ℝ (Fin (D + 2))) :
    StrictConvexOn ℝ dvdmDomain (dvdmDualObj l ρVec) := by
  refine ⟨convex_dvdmDomain, fun α hα β hβ hne a b ha hb hab ↦ ?_⟩
  let η := β - α
  have hη : η ≠ 0 := sub_ne_zero.mpr hne.symm
  let φ : ℝ → ℝ := fun s ↦ dvdmDualObj l ρVec (α + s • η)
  have hmem := fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦ segment_mem_dvdmDomain hα hβ hs
  have hstrict_line : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
      (fun s hs ↦
        (hasDerivAt_dvdmDualObj_line l ρVec α η (hmem s hs)).continuousAt.continuousWithinAt)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
    have hd1 : deriv φ =ᶠ[𝓝 s] dvdmLineDeriv l ρVec α η := by
      have hnhds : {u : ℝ | α + u • η ∈ dvdmDomain} ∈ 𝓝 s :=
        (isOpen_dvdmDomain.preimage
          (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
          (hmem s hs_mem)
      filter_upwards [hnhds] with u hu
      exact (hasDerivAt_dvdmDualObj_line l ρVec α η hu).deriv
    have hd2 : (deriv^[2] φ) s = dvdmLineHessian l (α + s • η) η := by
      change deriv (deriv φ) s = _
      rw [hd1.deriv_eq, (hasDerivAt_dvdmLineDeriv l ρVec α η (hmem s hs_mem)).deriv]
    rw [hd2]
    exact dvdmLineHessian_pos hl hN (hmem s hs_mem) hη
  have hineq := hstrict_line.2 (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_ne_one ha hb hab
  have heq_pt : α + b • η = a • α + b • β := by
    have ha' : a = 1 - b := by linarith
    rw [ha']; dsimp only [η]; rw [smul_sub, sub_smul, one_smul]; abel
  simpa [φ, heq_pt, η] using hineq

/-- **Characterization of dual minimizers (Proposition 2.5)**:
for `α ∈ dvdmDomain`, `α` minimizes `dvdmDualObj l ρVec` over `dvdmDomain` iff `α` solves the
exponential moment equation `dvdmMacroVec l (dvdmExpEquil l α) = ρVec`. -/
theorem dvdmDualObj_isMinOn_iff {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec : EuclideanSpace ℝ (Fin (D + 2))) {α : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) :
    IsMinOn (dvdmDualObj l ρVec) dvdmDomain α ↔
      dvdmMacroVec l (dvdmExpEquil l α) = ρVec := by
  constructor
  · intro hmin
    have h0 := (hmin.isLocalMin (isOpen_dvdmDomain.mem_nhds hα)).hasFDerivAt_eq_zero
      (hasGradientAt_dvdmDualObj l ρVec hα).hasFDerivAt
    have heq := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2)))).symm h0
    simp only [LinearIsometryEquiv.symm_apply_apply, map_zero] at heq
    exact sub_eq_zero.mp heq
  · intro hsol β hβ
    have hline0 : HasDerivAt (fun s : ℝ ↦ α + s • (β - α)) (β - α) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (β - α)).const_add α
    have hgrad0 : HasFDerivAt (dvdmDualObj l ρVec)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2)))
          (dvdmMacroVec l (dvdmExpEquil l α) - ρVec)) (α + (0 : ℝ) • (β - α)) := by
      simpa using (hasGradientAt_dvdmDualObj l ρVec hα).hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ dvdmDualObj l ρVec (α + s • (β - α)))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2)))
          (dvdmMacroVec l (dvdmExpEquil l α) - ρVec)) (β - α)) (0 : ℝ) := by
      simpa [Function.comp_def] using hgrad0.comp_hasDerivAt (0 : ℝ) hline0
    have h0_slope := (convexOn_dvdmDualObj_line l ρVec hα hβ).le_slope_of_hasDerivAt
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hcomp
    have hderiv0 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2)))
        (dvdmMacroVec l (dvdmExpEquil l α) - ρVec)) (β - α) = 0 := by
      rw [hsol, sub_self, map_zero, zero_apply]
    rw [hderiv0, slope_def_field, sub_zero, div_one] at h0_slope
    simpa using sub_nonneg.mp h0_slope

end Papers.arxiv_2206_00572
