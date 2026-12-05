module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.VariationalModel

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Backward-Euler Temporal Discretization and Picard Linearization

Uniform backward-Euler temporal discretization and frozen-state Picard linearization for coupled
$N$-continuum nonlinear Richards equations on $\mathbf{V} = [H^1_0(\Omega)]^N$ and closed
subspaces $W \subseteq \mathbf{V}$ (`arXiv:2205.11294v1`, Sections 3 and 4.4) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2205_11294.temporalStepSize`, `Papers.arxiv_2205_11294.temporalGridPoint`,
  `Papers.arxiv_2205_11294.IsBackwardEulerStep`,
  `Papers.arxiv_2205_11294.IsSubspaceBackwardEulerStep`,
  `Papers.arxiv_2205_11294.IsBackwardEulerTrajectory`
- `Papers.arxiv_2205_11294.picardStepForm`, `Papers.arxiv_2205_11294.picardStepRHS`,
  `Papers.arxiv_2205_11294.isCoercive_picardStepForm_of_symmetric`,
  `Papers.arxiv_2205_11294.isCoercive_picardStepForm_of_asymmetric`
- `Papers.arxiv_2205_11294.subspacePicardMap`, `Papers.arxiv_2205_11294.picardStepMap`,
  `Papers.arxiv_2205_11294.picardIterates`, `Papers.arxiv_2205_11294.norm_subspacePicardMap_le`,
  `Papers.arxiv_2205_11294.isFixedPt_subspacePicardMap_iff_isSubspaceBackwardEulerStep`
- `Papers.arxiv_2205_11294.continuous_subspacePicardMap`,
  `Papers.arxiv_2205_11294.exists_isSubspaceBackwardEulerStep`,
  `Papers.arxiv_2205_11294.exists_isSubspaceBackwardEulerStep_of_symmetric`,
  `Papers.arxiv_2205_11294.exists_isSubspaceBackwardEulerStep_of_asymmetric`
- `Papers.arxiv_2205_11294.MeetsPicardStoppingCriterion`,
  `Papers.arxiv_2205_11294.exists_halting_step_of_tendsto`

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Section 3 (, lines 568--672) and Section 4.4 (, `\eqref{ongmspicard}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Uniform temporal grid on `[0, T]` -/

/-- Uniform temporal step size $\tau = T / S$ dividing $[0, T]$ into $S$ subintervals. -/
def temporalStepSize (T : ℝ) (S : ℕ) : ℝ := T / (S : ℝ)
/-- Definitional unfolding of `temporalStepSize`. -/
theorem temporalStepSize_def (T : ℝ) (S : ℕ) : temporalStepSize T S = T / (S : ℝ) := by rfl
/-- Strict positivity of `temporalStepSize T S` when $0 < T$ and $0 < S$. -/
theorem temporalStepSize_pos {T : ℝ} {S : ℕ} (hT : 0 < T) (hS : 0 < S) :
    0 < temporalStepSize T S := div_pos hT (Nat.cast_pos.mpr hS)

/-- Uniform temporal grid point $t_s = s \tau$ at step index $s$. -/
def temporalGridPoint (T : ℝ) (S s : ℕ) : ℝ := (s : ℝ) * temporalStepSize T S
/-- Definitional unfolding of `temporalGridPoint`. -/
theorem temporalGridPoint_def (T : ℝ) (S s : ℕ) :
    temporalGridPoint T S s = (s : ℝ) * temporalStepSize T S := by rfl
/-- Initial temporal grid point $t_0 = 0$. -/
@[simp, grind =] theorem temporalGridPoint_zero (T : ℝ) (S : ℕ) :
    temporalGridPoint T S 0 = 0 := by simp [temporalGridPoint_def]
/-- Final temporal grid point $t_S = T$ when $0 < S$. -/
@[simp, grind =] theorem temporalGridPoint_end (T : ℝ) {S : ℕ} (hS : 0 < S) :
    temporalGridPoint T S S = T := by
  rw [temporalGridPoint_def, temporalStepSize_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hS.ne')]
/-- Increment $t_{s+1} - t_s = \tau$ between consecutive temporal grid points. -/
theorem temporalGridPoint_succ_sub (T : ℝ) (S s : ℕ) :
    temporalGridPoint T S (s + 1) - temporalGridPoint T S s = temporalStepSize T S := by
  rw [temporalGridPoint_def, temporalGridPoint_def, Nat.cast_add, Nat.cast_one]; ring
/-- Every grid point $t_s$ with $s \le S$ lies in $[0, T]$ when $0 \le T$ and $0 < S$. -/
theorem temporalGridPoint_mem_Icc {T : ℝ} {S s : ℕ} (hT : 0 ≤ T) (hS : 0 < S) (hs : s ≤ S) :
    temporalGridPoint T S s ∈ Icc 0 T := by
  have hτ : 0 ≤ temporalStepSize T S := div_nonneg hT (Nat.cast_nonneg S)
  exact ⟨mul_nonneg (Nat.cast_nonneg s) hτ,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hτ).trans_eq (temporalGridPoint_end T hS)⟩

/-! ### Backward-Euler semi-discrete and subspace nonlinear weak systems -/

section BackwardEuler
variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
  {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

private lemma integrableOn_richardsExchangeIntegrand
    (hQ : IsExchangeFamily Q β_min β_max) (i l : Fin N)
    (p : MultiContinuumSpace N Ω) (v_i : RichardsSpace Ω) :
    IntegrableOn
      (fun x ↦ Q i l x (TauCeti.W1p.value (p i).1 x) (TauCeti.W1p.value (p l).1 x) *
        (TauCeti.W1p.value (p i).1 x - TauCeti.W1p.value (p l).1 x) *
        TauCeti.W1p.value v_i.1 x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
  refine (integrable_richardsExchangeIntegrand hQ Ω i l p
    (TauCeti.W1p.value (p i).1 - TauCeti.W1p.value (p l).1) (TauCeti.W1p.value v_i.1)).congr ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (p i).1)
    (TauCeti.W1p.value (p l).1)] with x hx
  rw [hx, Pi.sub_apply]

/-- Single-step nonlinear backward-Euler weak formulation on $\mathbf{V} = [H^1_0(\Omega)]^N$. -/
def IsBackwardEulerStep (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (τ : ℝ) (p_prev : MultiContinuumSpace N Ω)
    (f_curr : MultiContinuumL2 N Ω) (p_curr : MultiContinuumSpace N Ω) : Prop :=
  0 < τ ∧ ∀ (i : Fin N) (v_i : RichardsSpace Ω),
    IntegrableOn
        (fun x ↦ κ i x (TauCeti.W1p.value (p_curr i).1 x) *
          ⟪TauCeti.W1p.gradient (p_curr i).1 x, TauCeti.W1p.gradient v_i.1 x⟫_ℝ)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
      (∀ l : Fin N, IntegrableOn
        (fun x ↦ Q i l x (TauCeti.W1p.value (p_curr i).1 x) (TauCeti.W1p.value (p_curr l).1 x) *
          (TauCeti.W1p.value (p_curr i).1 x - TauCeti.W1p.value (p_curr l).1 x) *
          TauCeti.W1p.value v_i.1 x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
      τ⁻¹ * ⟪TauCeti.W1p0.valueL (p_curr i - p_prev i), TauCeti.W1p0.valueL v_i⟫_ℝ +
        richardsDiffusionIntegral κ Ω i (p_curr i) (p_curr i) v_i +
        richardsExchangeIntegral Q Ω i p_curr p_curr v_i = ⟪f_curr i, TauCeti.W1p0.valueL v_i⟫_ℝ
/-- Definitional characterization of `IsBackwardEulerStep`. -/
@[grind =] theorem isBackwardEulerStep_iff {τ : ℝ} {p_prev p_curr : MultiContinuumSpace N Ω}
    {f_curr : MultiContinuumL2 N Ω} : IsBackwardEulerStep κ Q Ω τ p_prev f_curr p_curr ↔
      0 < τ ∧ ∀ (i : Fin N) (v_i : RichardsSpace Ω),
        IntegrableOn
            (fun x ↦ κ i x (TauCeti.W1p.value (p_curr i).1 x) *
              ⟪TauCeti.W1p.gradient (p_curr i).1 x, TauCeti.W1p.gradient v_i.1 x⟫_ℝ)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
          (∀ l : Fin N, IntegrableOn
            (fun x ↦ Q i l x (TauCeti.W1p.value (p_curr i).1 x)
                (TauCeti.W1p.value (p_curr l).1 x) *
              (TauCeti.W1p.value (p_curr i).1 x - TauCeti.W1p.value (p_curr l).1 x) *
              TauCeti.W1p.value v_i.1 x)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
          τ⁻¹ * ⟪TauCeti.W1p0.valueL (p_curr i - p_prev i), TauCeti.W1p0.valueL v_i⟫_ℝ +
            richardsDiffusionIntegral κ Ω i (p_curr i) (p_curr i) v_i +
            richardsExchangeIntegral Q Ω i p_curr p_curr v_i =
              ⟪f_curr i, TauCeti.W1p0.valueL v_i⟫_ℝ := by rfl

private theorem inner_multiContinuumValueL_sub_eq_sum (p q v : MultiContinuumSpace N Ω) :
    ⟪multiContinuumValueL N Ω (p - q), multiContinuumValueL N Ω v⟫_ℝ =
      ∑ i : Fin N, ⟪TauCeti.W1p0.valueL (p i - q i), TauCeti.W1p0.valueL (v i)⟫_ℝ :=
  (inner_multiContinuumValueL_eq_sum (multiContinuumValueL N Ω (p - q)) v).trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [multiContinuumValueL_apply_eq_valueL]; rfl)

/-- Equivalence between componentwise testing in `IsBackwardEulerStep` and coupled product-space
testing via `coupledRichardsForm`. -/
theorem isBackwardEulerStep_iff_coupledRichardsForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (τ : ℝ) (p_prev : MultiContinuumSpace N Ω)
    (f_curr : MultiContinuumL2 N Ω) (p_curr : MultiContinuumSpace N Ω) :
    IsBackwardEulerStep κ Q Ω τ p_prev f_curr p_curr ↔ 0 < τ ∧ ∀ v : MultiContinuumSpace N Ω,
      τ⁻¹ * ⟪multiContinuumValueL N Ω (p_curr - p_prev), multiContinuumValueL N Ω v⟫_ℝ +
        coupledRichardsForm hκ hQ Ω p_curr p_curr v = ⟪f_curr, multiContinuumValueL N Ω v⟫_ℝ := by
  rw [isBackwardEulerStep_iff]; refine and_congr_right fun _ ↦ ⟨fun hp v ↦ ?_, fun hp i v_i ↦ ?_⟩
  · exact (congrArg₂ (· + ·) ((congrArg (τ⁻¹ * ·)
      (inner_multiContinuumValueL_sub_eq_sum p_curr p_prev v)).trans (Finset.mul_sum _ _ _))
      (coupledRichardsForm_apply hκ hQ Ω p_curr p_curr v)).trans
      ((Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
        linarith [(hp i (v i)).2.2])).trans (inner_multiContinuumValueL_eq_sum f_curr v).symm)
  · refine ⟨integrable_richardsDiffusionIntegrand hκ Ω i (p_curr i) (p_curr i) v_i,
      fun l ↦ integrableOn_richardsExchangeIntegrand hQ i l p_curr v_i, ?_⟩
    let g : Fin N → RichardsSpace Ω := Pi.single i v_i
    obtain ⟨v, hv_def⟩ : ∃ v : MultiContinuumSpace N Ω, ∀ j, v j = g j :=
      ⟨WithLp.toLp 2 g, fun _ ↦ rfl⟩
    have hvi : v i = v_i :=
      (hv_def i).trans (Pi.single_eq_same (M := fun _ : Fin N ↦ RichardsSpace Ω) i v_i)
    have hvj : ∀ j ≠ i, v j = 0 := fun j hj ↦
      (hv_def j).trans (Pi.single_eq_of_ne (M := fun _ : Fin N ↦ RichardsSpace Ω) hj v_i)
    let term (j : Fin N) (w : RichardsSpace Ω) : ℝ :=
      τ⁻¹ * ⟪TauCeti.W1p0.valueL (p_curr j - p_prev j), TauCeti.W1p0.valueL w⟫_ℝ +
        (richardsDiffusionIntegral κ Ω j (p_curr j) (p_curr j) w +
          richardsExchangeIntegral Q Ω j p_curr p_curr w)
    have hsum : ∑ j, term j (v j) = ∑ j, ⟪f_curr j, TauCeti.W1p0.valueL (v j)⟫_ℝ :=
      (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) ((Finset.mul_sum _ _ _).symm.trans
        (congrArg (τ⁻¹ * ·) (inner_multiContinuumValueL_sub_eq_sum p_curr p_prev v).symm))
        (coupledRichardsForm_apply hκ hQ Ω p_curr p_curr v).symm)).trans
        ((hp v).trans (inner_multiContinuumValueL_eq_sum f_curr v))
    have hrhs : ∑ j, ⟪f_curr j, TauCeti.W1p0.valueL (v j)⟫_ℝ =
        ⟪f_curr i, TauCeti.W1p0.valueL (v i)⟫_ℝ :=
      Finset.sum_eq_single i (fun j _ hji ↦ by simp only [hvj j hji, map_zero, inner_zero_right])
        fun hi ↦ absurd (Finset.mem_univ i) hi
    have hsingle : term i (v i) = ⟪f_curr i, TauCeti.W1p0.valueL (v i)⟫_ℝ :=
      (Finset.sum_eq_single i (fun j _ hji ↦ by
        simp only [term, hvj j hji, map_zero, inner_zero_right, mul_zero,
          richardsDiffusionIntegral_zero_right, richardsExchangeIntegral_zero_right, add_zero])
        fun hi ↦ absurd (Finset.mem_univ i) hi).symm.trans (hsum.trans hrhs)
    simp only [term, hvi] at hsingle; linarith

/-- Single-step nonlinear backward-Euler Galerkin weak formulation on $W \subseteq \mathbf{V}$. -/
def IsSubspaceBackwardEulerStep (W : Submodule ℝ (MultiContinuumSpace N Ω))
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) (τ : ℝ)
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) (p_curr : W) : Prop :=
  0 < τ ∧ ∀ v ∈ W,
    (∀ i : Fin N,
      IntegrableOn
          (fun x ↦ κ i x (TauCeti.W1p.value ((p_curr : MultiContinuumSpace N Ω) i).1 x) *
            ⟪TauCeti.W1p.gradient ((p_curr : MultiContinuumSpace N Ω) i).1 x,
              TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
        ∀ l : Fin N, IntegrableOn
          (fun x ↦ Q i l x (TauCeti.W1p.value ((p_curr : MultiContinuumSpace N Ω) i).1 x)
              (TauCeti.W1p.value ((p_curr : MultiContinuumSpace N Ω) l).1 x) *
            (TauCeti.W1p.value ((p_curr : MultiContinuumSpace N Ω) i).1 x -
              TauCeti.W1p.value ((p_curr : MultiContinuumSpace N Ω) l).1 x) *
            TauCeti.W1p.value (v i).1 x)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
    τ⁻¹ * ⟪multiContinuumValueL N Ω (↑p_curr - p_prev), multiContinuumValueL N Ω v⟫_ℝ +
      ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i ((p_curr : MultiContinuumSpace N Ω) i)
          ((p_curr : MultiContinuumSpace N Ω) i) (v i) +
        richardsExchangeIntegral Q Ω i ↑p_curr ↑p_curr (v i)) =
      ⟪f_curr, multiContinuumValueL N Ω v⟫_ℝ
/-- Definitional characterization of `IsSubspaceBackwardEulerStep`. -/
@[grind =] theorem isSubspaceBackwardEulerStep_iff
    {W : Submodule ℝ (MultiContinuumSpace N Ω)} {τ : ℝ} {p_prev : MultiContinuumSpace N Ω}
    {f_curr : MultiContinuumL2 N Ω} {p_curr : W} :
    IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_curr ↔ 0 < τ ∧ ∀ v ∈ W,
      (∀ i : Fin N,
        IntegrableOn
            (fun x ↦ κ i x (TauCeti.W1p.value ((p_curr : MultiContinuumSpace N Ω) i).1 x) *
              ⟪TauCeti.W1p.gradient ((p_curr : MultiContinuumSpace N Ω) i).1 x,
                TauCeti.W1p.gradient (v i).1 x⟫_ℝ)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
          ∀ l : Fin N, IntegrableOn
            (fun x ↦ Q i l x (TauCeti.W1p.value ((p_curr : MultiContinuumSpace N Ω) i).1 x)
                (TauCeti.W1p.value ((p_curr : MultiContinuumSpace N Ω) l).1 x) *
              (TauCeti.W1p.value ((p_curr : MultiContinuumSpace N Ω) i).1 x -
                TauCeti.W1p.value ((p_curr : MultiContinuumSpace N Ω) l).1 x) *
              TauCeti.W1p.value (v i).1 x)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
      τ⁻¹ * ⟪multiContinuumValueL N Ω (↑p_curr - p_prev), multiContinuumValueL N Ω v⟫_ℝ +
        ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i ((p_curr : MultiContinuumSpace N Ω) i)
            ((p_curr : MultiContinuumSpace N Ω) i) (v i) +
          richardsExchangeIntegral Q Ω i ↑p_curr ↑p_curr (v i)) =
        ⟪f_curr, multiContinuumValueL N Ω v⟫_ℝ := by rfl
/-- Characterization of `IsSubspaceBackwardEulerStep` via `coupledRichardsForm`. -/
theorem isSubspaceBackwardEulerStep_iff_coupledRichardsForm
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (τ : ℝ) (p_prev : MultiContinuumSpace N Ω)
    (f_curr : MultiContinuumL2 N Ω) (p_curr : W) :
    IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_curr ↔ 0 < τ ∧ ∀ v ∈ W,
      τ⁻¹ * ⟪multiContinuumValueL N Ω (↑p_curr - p_prev), multiContinuumValueL N Ω v⟫_ℝ +
        coupledRichardsForm hκ hQ Ω ↑p_curr ↑p_curr v = ⟪f_curr, multiContinuumValueL N Ω v⟫_ℝ := by
  rw [isSubspaceBackwardEulerStep_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [coupledRichardsForm_apply]; exact (h v hv).2
  · refine ⟨fun i ↦ ⟨integrable_richardsDiffusionIntegrand hκ Ω i
        ((p_curr : MultiContinuumSpace N Ω) i) ((p_curr : MultiContinuumSpace N Ω) i) (v i),
      fun l ↦ integrableOn_richardsExchangeIntegrand hQ i l ↑p_curr (v i)⟩, ?_⟩
    rw [← coupledRichardsForm_apply hκ hQ Ω ↑p_curr ↑p_curr v]; exact h v hv

/-- Multi-step backward-Euler trajectory on $[0, T]$ with $S$ uniform steps in $\mathbf{V}$. -/
def IsBackwardEulerTrajectory (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ) (S : ℕ) (p₀ : MultiContinuumSpace N Ω)
    (f : ℕ → MultiContinuumL2 N Ω) (p : ℕ → MultiContinuumSpace N Ω) : Prop :=
  0 < T ∧ 0 < S ∧ p 0 = p₀ ∧
    ∀ s < S, IsBackwardEulerStep κ Q Ω (temporalStepSize T S) (p s) (f (s + 1)) (p (s + 1))
/-- Definitional characterization of `IsBackwardEulerTrajectory`. -/
@[grind =] theorem isBackwardEulerTrajectory_iff {T : ℝ} {S : ℕ}
    {p₀ : MultiContinuumSpace N Ω} {f : ℕ → MultiContinuumL2 N Ω}
    {p : ℕ → MultiContinuumSpace N Ω} :
    IsBackwardEulerTrajectory κ Q Ω T S p₀ f p ↔ 0 < T ∧ 0 < S ∧ p 0 = p₀ ∧ ∀ s < S,
      IsBackwardEulerStep κ Q Ω (temporalStepSize T S) (p s) (f (s + 1)) (p (s + 1)) := by rfl
end BackwardEuler

/-! ### Linearized Picard bilinear form, coercivity, and subspace Picard operator -/

section PicardLinearization

private def realInnerBilinL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y ↦ ⟪x, y⟫_ℝ) inner_add_left (fun c x y ↦ real_inner_smul_left x y c)
      inner_add_right (fun c x y ↦ real_inner_smul_right x y c))
    1 fun x y ↦ by rw [one_mul]; exact norm_inner_le_norm x y

@[simp] private theorem realInnerBilinL_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) : realInnerBilinL x y = ⟪x, y⟫_ℝ := rfl

/-- Restriction of a coercive continuous bilinear form to any submodule preserves coercivity. -/
theorem isCoercive_bilinearComp_subtypeL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsCoercive B) (W : Submodule ℝ E) :
    IsCoercive (B.bilinearComp W.subtypeL W.subtypeL) := by
  obtain ⟨α, hα, hle⟩ := hB; exact ⟨α, hα, fun w ↦ by simpa using hle (w : E)⟩

section AbstractSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Submodule ℝ E)
  [CompleteSpace W] {B : E →L[ℝ] E →L[ℝ] ℝ}

private def subspaceSolution (hB : IsCoercive B) (ℓ : StrongDual ℝ E) : W :=
  (isCoercive_bilinearComp_subtypeL hB W).solutionOfFunctional (ℓ.comp W.subtypeL)
private theorem apply_subspaceSolution (hB : IsCoercive B) (ℓ : StrongDual ℝ E) (v : W) :
    B (subspaceSolution W hB ℓ : E) (v : E) = ℓ (v : E) :=
  (isCoercive_bilinearComp_subtypeL hB W).apply_solutionOfFunctional_eq (ℓ.comp W.subtypeL) v
private theorem eq_subspaceSolution (hB : IsCoercive B) {ℓ : StrongDual ℝ E} {p : W}
    (hp : ∀ v : W, B (p : E) (v : E) = ℓ (v : E)) : p = subspaceSolution W hB ℓ :=
  (isCoercive_bilinearComp_subtypeL hB W).eq_solutionOfFunctional hp
private theorem existsUnique_subspace_bilin (hB : IsCoercive B) (ℓ : StrongDual ℝ E) :
    ∃! p : W, ∀ v : W, B (p : E) (v : E) = ℓ (v : E) :=
  (isCoercive_bilinearComp_subtypeL hB W).existsUnique_forall_eq (ℓ.comp W.subtypeL)
private theorem norm_subspaceSolution_le (hB : IsCoercive B) (ℓ : StrongDual ℝ E) {α : ℝ}
    (hα : 0 < α) (hbound : ∀ p : E, α * ‖p‖ ^ 2 ≤ B p p) : ‖subspaceSolution W hB ℓ‖ ≤ ‖ℓ‖ / α := by
  let p : W := subspaceSolution W hB ℓ
  by_cases hp0 : ‖p‖ = 0
  · rw [hp0]; exact div_nonneg (norm_nonneg _) hα.le
  · have hp_pos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0)
    have h1 : α * ‖p‖ ^ 2 ≤ ℓ (p : E) := by simpa [p, apply_subspaceSolution] using hbound (p : E)
    have h2 : ℓ (p : E) ≤ ‖ℓ‖ * ‖p‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm (p : E))
    have hle : α * ‖p‖ ≤ ‖ℓ‖ := by nlinarith [h1, h2, hp_pos]
    rwa [le_div_iff₀ hα, mul_comm]
end AbstractSubspace

variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
  {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

/-- Bundled continuous linear right-hand side functional for a backward-Euler / Picard step. -/
def picardStepRHS (Ω : Opens (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) :
    StrongDual ℝ (MultiContinuumSpace N Ω) :=
  multiContinuumForcing f_curr +
    τ⁻¹ • (realInnerBilinL (multiContinuumValueL N Ω p_prev)).comp (multiContinuumValueL N Ω)
/-- Evaluation of `picardStepRHS` on a test function `v`. -/
@[simp, grind =] theorem picardStepRHS_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)
    (v : MultiContinuumSpace N Ω) :
    picardStepRHS Ω τ p_prev f_curr v = ⟪f_curr, multiContinuumValueL N Ω v⟫_ℝ +
      τ⁻¹ * ⟪multiContinuumValueL N Ω p_prev, multiContinuumValueL N Ω v⟫_ℝ := by
  delta picardStepRHS
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, multiContinuumForcing_apply,
    realInnerBilinL_apply, smul_eq_mul]

private theorem pos_of_asymmetric_step_bound (hQ : IsExchangeFamily Q β_min β_max) (hN : 1 ≤ N)
    {τ : ℝ} (hτ : ((N : ℝ) - 1) * (β_max - β_min) / 2 < τ⁻¹) : 0 < τ := by
  let i0 : Fin N := ⟨0, hN⟩
  have hβ : β_min ≤ β_max := (hQ.bounds i0 i0 0 0 0).1.trans (hQ.bounds i0 i0 0 0 0).2
  have hN0 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  exact inv_pos.mp ((div_nonneg (mul_nonneg hN0 (sub_nonneg.mpr hβ)) zero_le_two).trans_lt hτ)

section PicardForm
variable (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)

/-- Bundled continuous bilinear form for a linearized Picard step at frozen state $\mathbf{u}$. -/
def picardStepForm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (τ : ℝ) (u : MultiContinuumSpace N Ω) :
    MultiContinuumSpace N Ω →L[ℝ] MultiContinuumSpace N Ω →L[ℝ] ℝ :=
  τ⁻¹ • realInnerBilinL.bilinearComp (multiContinuumValueL N Ω) (multiContinuumValueL N Ω) +
    coupledRichardsForm hκ hQ Ω u
/-- Evaluation of `picardStepForm` on trial state `p` and test function `v`. -/
@[simp, grind =] theorem picardStepForm_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (u p v : MultiContinuumSpace N Ω) :
    picardStepForm hκ hQ Ω τ u p v =
      τ⁻¹ * ⟪multiContinuumValueL N Ω p, multiContinuumValueL N Ω v⟫_ℝ +
        coupledRichardsForm hκ hQ Ω u p v := by
  delta picardStepForm
  simp only [add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply, realInnerBilinL_apply,
    smul_eq_mul]
/-- Symmetry of `picardStepForm` under `IsSymmetricExchange Q`. -/
theorem picardStepForm_symm (hQ_symm : IsSymmetricExchange Q)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (τ : ℝ) (u p v : MultiContinuumSpace N Ω) :
    picardStepForm hκ hQ Ω τ u p v = picardStepForm hκ hQ Ω τ u v p :=
  (picardStepForm_apply hκ hQ Ω τ u p v).trans
    ((congrArg₂ (· + ·) (congrArg (τ⁻¹ * ·) (real_inner_comm _ _))
      (coupledRichardsForm_symm hκ hQ hQ_symm Ω u p v)).trans
      (picardStepForm_apply hκ hQ Ω τ u v p).symm)
/-- Equivalence between `picardStepForm = picardStepRHS` and the difference-quotient form. -/
theorem picardStepForm_eq_picardStepRHS_iff (Ω : Opens (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)
    (u p v : MultiContinuumSpace N Ω) :
    picardStepForm hκ hQ Ω τ u p v = picardStepRHS Ω τ p_prev f_curr v ↔
      τ⁻¹ * ⟪multiContinuumValueL N Ω (p - p_prev), multiContinuumValueL N Ω v⟫_ℝ +
        coupledRichardsForm hκ hQ Ω u p v = ⟪f_curr, multiContinuumValueL N Ω v⟫_ℝ := by
  have hl := picardStepForm_apply hκ hQ Ω τ u p v
  have hr := picardStepRHS_apply Ω τ p_prev f_curr v
  have hmul : τ⁻¹ * ⟪multiContinuumValueL N Ω (p - p_prev), multiContinuumValueL N Ω v⟫_ℝ =
      τ⁻¹ * ⟪multiContinuumValueL N Ω p, multiContinuumValueL N Ω v⟫_ℝ -
        τ⁻¹ * ⟪multiContinuumValueL N Ω p_prev, multiContinuumValueL N Ω v⟫_ℝ := by
    rw [map_sub, inner_sub_left, mul_sub]
  constructor <;> intro h <;> linarith

private theorem picardStepForm_self_eq (Ω : Opens (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (u p : MultiContinuumSpace N Ω) : picardStepForm hκ hQ Ω τ u p p =
      τ⁻¹ * ‖multiContinuumValueL N Ω p‖ ^ 2 + coupledRichardsForm hκ hQ Ω u p p :=
  (picardStepForm_apply hκ hQ Ω τ u p p).trans
    (congrArg₂ (· + ·) (congrArg (τ⁻¹ * ·) (real_inner_self_eq_norm_sq _)) rfl)

/-- Uniform self-pairing lower bound for `picardStepForm` under `IsSymmetricExchange Q`. -/
theorem picardStepForm_self_ge_of_symmetric (hQ_symm : IsSymmetricExchange Q)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {τ : ℝ} (u p : MultiContinuumSpace N Ω) :
    min τ⁻¹ κ_min * ‖p‖ ^ 2 ≤ picardStepForm hκ hQ Ω τ u p p := by
  rw [norm_multiContinuumSpace_sq p, mul_add]
  linarith [picardStepForm_self_eq hκ hQ Ω τ u p,
    coupledRichardsForm_self_ge_gradNormSq hκ hQ hQ_symm Ω u p,
    mul_le_mul_of_nonneg_right (min_le_left τ⁻¹ κ_min) (sq_nonneg ‖multiContinuumValueL N Ω p‖),
    mul_le_mul_of_nonneg_right (min_le_right τ⁻¹ κ_min) (multiContinuumGradNormSq_nonneg p)]
/-- Unconditional coercivity of `picardStepForm` for $\tau > 0$ under `IsSymmetricExchange Q`. -/
theorem isCoercive_picardStepForm_of_symmetric (hQ_symm : IsSymmetricExchange Q)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {τ : ℝ} (hτ : 0 < τ) (u : MultiContinuumSpace N Ω) :
    IsCoercive (picardStepForm hκ hQ Ω τ u) :=
  ⟨min τ⁻¹ κ_min, lt_min (inv_pos.mpr hτ) hκ.pos, fun p ↦ by
    rw [mul_assoc, ← sq]; exact picardStepForm_self_ge_of_symmetric hκ hQ hQ_symm Ω u p⟩
/-- Uniform Gårding lower bound for `picardStepForm` under `IsExchangeFamily Q` ($1 \le N$). -/
theorem picardStepForm_self_ge_of_asymmetric (hN : 1 ≤ N) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {τ : ℝ} (u p : MultiContinuumSpace N Ω) :
    min (τ⁻¹ - ((N : ℝ) - 1) * (β_max - β_min) / 2) κ_min * ‖p‖ ^ 2 ≤
      picardStepForm hκ hQ Ω τ u p p := by
  rw [norm_multiContinuumSpace_sq p, mul_add]
  linarith [picardStepForm_self_eq hκ hQ Ω τ u p, coupledRichardsForm_garding hκ hQ hN Ω u p,
    mul_le_mul_of_nonneg_right (min_le_left (τ⁻¹ - ((N : ℝ) - 1) * (β_max - β_min) / 2) κ_min)
      (sq_nonneg ‖multiContinuumValueL N Ω p‖),
    mul_le_mul_of_nonneg_right (min_le_right (τ⁻¹ - ((N : ℝ) - 1) * (β_max - β_min) / 2) κ_min)
      (multiContinuumGradNormSq_nonneg p)]
/-- Coercivity of `picardStepForm` under `IsExchangeFamily Q` ($1 \le N$) for small $\tau$. -/
theorem isCoercive_picardStepForm_of_asymmetric (hN : 1 ≤ N)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {τ : ℝ}
    (hτ : ((N : ℝ) - 1) * (β_max - β_min) / 2 < τ⁻¹) (u : MultiContinuumSpace N Ω) :
    IsCoercive (picardStepForm hκ hQ Ω τ u) :=
  ⟨min (τ⁻¹ - ((N : ℝ) - 1) * (β_max - β_min) / 2) κ_min,
    lt_min (sub_pos.mpr hτ) hκ.pos, fun p ↦ by
      rw [mul_assoc, ← sq]; exact picardStepForm_self_ge_of_asymmetric hκ hQ hN Ω u p⟩
end PicardForm

section SubspacePicard
variable (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
  (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) (τ : ℝ)
  (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
  (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)

/-- Subspace Picard iteration map $G_W : W \to W$ on any complete submodule $W$. -/
def subspacePicardMap (u : W) : W :=
  subspaceSolution W (hcoerc ↑u) (picardStepRHS Ω τ p_prev f_curr)
/-- Variational identity satisfied by `subspacePicardMap` against all test functions in `W`. -/
theorem picardStepForm_subspacePicardMap (u v : W) :
    picardStepForm hκ hQ Ω τ ↑u ↑(subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u) ↑v =
      picardStepRHS Ω τ p_prev f_curr ↑v :=
  apply_subspaceSolution W (hcoerc ↑u) (picardStepRHS Ω τ p_prev f_curr) v
/-- Sequence of Picard iterates $\mathbf{p}^n = G_W^n(\mathbf{p}_{\mathrm{guess}})$ in $W$. -/
def picardIterates (p_guess : W) (n : ℕ) : W :=
  (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr)^[n] p_guess
/-- Definitional unfolding of `picardIterates`. -/
theorem picardIterates_def (p_guess : W) (n : ℕ) :
    picardIterates W hκ hQ τ hcoerc p_prev f_curr p_guess n =
      (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr)^[n] p_guess := by rfl
/-- Initial Picard iterate $\mathbf{p}^0 = \mathbf{p}_{\mathrm{guess}}$. -/
@[simp, grind =] theorem picardIterates_zero (p_guess : W) :
    picardIterates W hκ hQ τ hcoerc p_prev f_curr p_guess 0 = p_guess := by rfl
/-- One-step recurrence $\mathbf{p}^{n+1} = G_W(\mathbf{p}^n)$ for `picardIterates`. -/
@[simp, grind =] theorem picardIterates_succ (p_guess : W) (n : ℕ) :
    picardIterates W hκ hQ τ hcoerc p_prev f_curr p_guess (n + 1) =
      subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr
        (picardIterates W hκ hQ τ hcoerc p_prev f_curr p_guess n) :=
  Function.iterate_succ_apply' _ n p_guess

/-- Uniform a priori norm bound $\|G_W(\mathbf{u})\|_W \le \|\mathrm{picardStepRHS}\| / \alpha$. -/
theorem norm_subspacePicardMap_le {α : ℝ} (hα : 0 < α) (u : W)
    (hbound : ∀ p : MultiContinuumSpace N Ω, α * ‖p‖ ^ 2 ≤ picardStepForm hκ hQ Ω τ ↑u p p) :
    ‖subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u‖ ≤
      ‖picardStepRHS Ω τ p_prev f_curr‖ / α :=
  norm_subspaceSolution_le W (hcoerc ↑u) (picardStepRHS Ω τ p_prev f_curr) hα hbound
end SubspacePicard

section SubspaceChar
variable (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
  (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)

/-- Lax--Milgram unique solvability of a linearized Picard step on any complete submodule $W$. -/
theorem existsUnique_subspacePicardStep (τ : ℝ) {u : MultiContinuumSpace N Ω}
    (hu : IsCoercive (picardStepForm hκ hQ Ω τ u)) (p_prev : MultiContinuumSpace N Ω)
    (f_curr : MultiContinuumL2 N Ω) :
    ∃! p : W, ∀ v : W, picardStepForm hκ hQ Ω τ u ↑p ↑v = picardStepRHS Ω τ p_prev f_curr ↑v :=
  existsUnique_subspace_bilin W hu (picardStepRHS Ω τ p_prev f_curr)

/-- Uniqueness characterization of `subspacePicardMap`. -/
theorem eq_subspacePicardMap (τ : ℝ)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    {p_prev : MultiContinuumSpace N Ω} {f_curr : MultiContinuumL2 N Ω} {u p : W}
    (hp : ∀ v : W, picardStepForm hκ hQ Ω τ ↑u ↑p ↑v = picardStepRHS Ω τ p_prev f_curr ↑v) :
    p = subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u := eq_subspaceSolution W (hcoerc ↑u) hp

/-- Fixed points of `subspacePicardMap` coincide with nonlinear backward-Euler solutions on $W$. -/
theorem isFixedPt_subspacePicardMap_iff_isSubspaceBackwardEulerStep {τ : ℝ} (hτ : 0 < τ)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) (p : W) :
    Function.IsFixedPt (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr) p ↔
      IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p := by
  rw [Function.IsFixedPt, isSubspaceBackwardEulerStep_iff_coupledRichardsForm W hκ hQ]
  refine ⟨fun hfp ↦ ⟨hτ, fun v hv ↦ ?_⟩, fun ⟨_, hp⟩ ↦ ?_⟩
  · have hvar := picardStepForm_subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p ⟨v, hv⟩
    exact (picardStepForm_eq_picardStepRHS_iff hκ hQ Ω τ p_prev f_curr _ _ v).mp
      ((congrArg (fun q : W ↦ picardStepForm hκ hQ Ω τ ↑p ↑q v) hfp).symm.trans hvar)
  · exact (eq_subspacePicardMap W hκ hQ τ hcoerc fun v ↦
      (picardStepForm_eq_picardStepRHS_iff hκ hQ Ω τ p_prev f_curr _ _ _).mpr (hp v.1 v.2)).symm
end SubspaceChar

section AmbientPicard
variable (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
  (Ω : Opens (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
  (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
  (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)

/-- Ambient Picard iteration map $G : \mathbf{V} \to \mathbf{V}$ on `MultiContinuumSpace N Ω`. -/
def picardStepMap (u : MultiContinuumSpace N Ω) : MultiContinuumSpace N Ω :=
  (hcoerc u).solutionOfFunctional (picardStepRHS Ω τ p_prev f_curr)

/-- Definitional unfolding of `picardStepMap`. -/
theorem picardStepMap_def (u : MultiContinuumSpace N Ω) :
    picardStepMap hκ hQ Ω τ hcoerc p_prev f_curr u =
      (hcoerc u).solutionOfFunctional (picardStepRHS Ω τ p_prev f_curr) := by rfl

/-- Variational identity satisfied by `picardStepMap`. -/
theorem picardStepForm_picardStepMap (u v : MultiContinuumSpace N Ω) :
    picardStepForm hκ hQ Ω τ u (picardStepMap hκ hQ Ω τ hcoerc p_prev f_curr u) v =
      picardStepRHS Ω τ p_prev f_curr v :=
  (hcoerc u).apply_solutionOfFunctional_eq (picardStepRHS Ω τ p_prev f_curr) v
end AmbientPicard

/-- Fixed points of `picardStepMap` coincide with ambient nonlinear backward-Euler solutions. -/
theorem isFixedPt_picardStepMap_iff_isBackwardEulerStep
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) {τ : ℝ}
    (hτ : 0 < τ) (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)
    (p : MultiContinuumSpace N Ω) :
    Function.IsFixedPt (picardStepMap hκ hQ Ω τ hcoerc p_prev f_curr) p ↔
      IsBackwardEulerStep κ Q Ω τ p_prev f_curr p := by
  rw [Function.IsFixedPt, isBackwardEulerStep_iff_coupledRichardsForm hκ hQ]
  refine ⟨fun hfp ↦ ⟨hτ, fun v ↦ ?_⟩, fun ⟨_, hp⟩ ↦ ?_⟩
  · have hvar := picardStepForm_picardStepMap hκ hQ Ω τ hcoerc p_prev f_curr p v
    exact (picardStepForm_eq_picardStepRHS_iff hκ hQ Ω τ p_prev f_curr p p v).mp
      ((congrArg (fun q ↦ picardStepForm hκ hQ Ω τ p q v) hfp).symm.trans hvar)
  · exact ((hcoerc p).eq_solutionOfFunctional fun v ↦
      (picardStepForm_eq_picardStepRHS_iff hκ hQ Ω τ p_prev f_curr p p v).mpr (hp v)).symm
end PicardLinearization

/-! ### Brouwer fixed-point existence on finite-dimensional subspaces -/

section FiniteDimensionalExistence
private theorem lp_coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → Lp ℝ 2 μ) :
    ((∑ m ∈ s, g m : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ m ∈ s, g m x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ by simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ m ∈ s, g m), ih] with x hadd hsum
    rw [Pi.add_apply] at hadd; rw [hadd, hsum, Finset.sum_insert ha]

private theorem exists_continuous_ae_rep {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] {μ : Measure α} (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (L : E →L[ℝ] Lp ℝ 2 μ) :
    ∃ eval : W → α → ℝ, (∀ x, Continuous (fun u ↦ eval u x)) ∧
      (∀ u, AEStronglyMeasurable (eval u) μ) ∧ ∀ u : W, (L (u : E) : α → ℝ) =ᵐ[μ] eval u := by
  let b := Module.finBasis ℝ W; let LW : W →L[ℝ] Lp ℝ 2 μ := L.comp W.subtypeL
  refine ⟨fun u x ↦ ∑ m : Fin (Module.finrank ℝ W), b.repr u m * LW (b m) x,
    fun x ↦ continuous_finsetSum _ fun m _ ↦
      ((b.coord m).continuous_of_finiteDimensional).mul continuous_const,
    fun u ↦ Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦
      (Lp.aestronglyMeasurable _).const_mul (b.repr u m), fun u ↦ ?_⟩
  have hu : LW u = ∑ m : Fin (Module.finrank ℝ W), b.repr u m • LW (b m) := by
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ map_smul LW _ _
  filter_upwards [hu ▸ lp_coeFn_finset_sum Finset.univ _,
    Filter.eventually_all.mpr fun m ↦ Lp.coeFn_smul (b.repr u m) (LW (b m))] with x hx1 hx2
  exact hx1.trans (Finset.sum_congr rfl fun m _ ↦ hx2 m)

private theorem continuous_subspaceSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α) (hbound : ∀ u p : E, α * ‖p‖ ^ 2 ≤ B u p p)
    (hcont : ∀ p v : E, Continuous (fun u : W ↦ B (u : E) p v))
    (hcoerc : ∀ u : E, IsCoercive (B u)) (ℓ : StrongDual ℝ E) :
    Continuous (fun u : W ↦ subspaceSolution W (hcoerc (u : E)) ℓ) := by
  let G (u : W) : W := subspaceSolution W (hcoerc (u : E)) ℓ
  let b := Module.finBasis ℝ W
  let cL (m : Fin (Module.finrank ℝ W)) : W →L[ℝ] ℝ := (b.coord m).toContinuousLinearMap
  rw [continuous_iff_continuousAt]; intro u₀
  let err (u : W) : ℝ := ∑ m : Fin (Module.finrank ℝ W),
    ‖cL m‖ * |B (u₀ : E) (G u₀ : E) (b m : E) - B (u : E) (G u₀ : E) (b m : E)|
  have herr_bound (u : W) : dist (G u) (G u₀) ≤ α⁻¹ * err u := by
    rw [dist_eq_norm]; let e : W := G u - G u₀
    by_cases he0 : ‖e‖ = 0
    · rw [he0]; exact mul_nonneg (inv_nonneg.mpr hα.le)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _))
    · have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he0)
      have hco : α * ‖e‖ ^ 2 ≤ B (u : E) (e : E) (e : E) := by simpa using hbound (u : E) (e : E)
      let diffL : W →L[ℝ] ℝ := (B (u₀ : E) (G u₀ : E) - B (u : E) (G u₀ : E)).comp W.subtypeL
      have hsub_eq : B (u : E) (e : E) (e : E) = diffL e := by
        simp only [e, diffL, Submodule.coe_sub, map_sub, sub_apply, ContinuousLinearMap.comp_apply,
          Submodule.subtypeL_apply, G, apply_subspaceSolution]
      have hsum : diffL e = ∑ m : Fin (Module.finrank ℝ W), b.repr e m * diffL (b m) := by
        conv_lhs => rw [← b.sum_repr e]
        rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ map_smul diffL _ _
      have hdiff_le : diffL e ≤ err u * ‖e‖ := by
        rw [hsum, Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
        have hc : |b.repr e m| ≤ ‖cL m‖ * ‖e‖ := by
          simpa [cL, Real.norm_eq_abs] using (cL m).le_opNorm e
        exact ((le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right hc (abs_nonneg _)))).trans_eq
          (by change _ = ‖cL m‖ * |diffL (b m)| * ‖e‖; ring)
      have hle : α * ‖e‖ ≤ err u := by nlinarith [hco, hsub_eq, hdiff_le, he_pos]
      exact (inv_mul_cancel_left₀ hα.ne' ‖e‖).symm.trans_le
        (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.le))
  have hcont_err : Continuous err := continuous_finsetSum _ fun m _ ↦
    continuous_const.mul ((continuous_const.sub (hcont (G u₀ : E) (b m : E))).abs)
  have htend : Filter.Tendsto (fun u : W ↦ α⁻¹ * err u) (nhds u₀) (nhds 0) := by
    have h0 : α⁻¹ * err u₀ = 0 := by simp [err]
    rw [← h0]; exact (continuous_const.mul hcont_err).continuousAt
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) herr_bound htend)

variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
  {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

private theorem continuous_picardStepForm_in_state
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [FiniteDimensional ℝ W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2))
    (τ : ℝ) (p v : MultiContinuumSpace N Ω) :
    Continuous (fun u : W ↦ picardStepForm hκ hQ Ω τ ↑u p v) := by
  classical
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω
  let projL (i : Fin N) := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N ↦ RichardsSpace Ω) i
  choose evalW hcont_evalW hmeas_evalW hae_evalW using
    fun i : Fin N ↦ exists_continuous_ae_rep W (TauCeti.W1p0.valueL.comp (projL i))
  have hae_val (i : Fin N) (u : W) :
      (TauCeti.W1p.value ((u : MultiContinuumSpace N Ω) i).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
        evalW i u := TauCeti.W1p0.valueL_apply ((u : MultiContinuumSpace N Ω) i) ▸ hae_evalW i u
  have hdiff_cont (i : Fin N) : Continuous (fun u : W ↦
      richardsDiffusionIntegral κ Ω i ((u : MultiContinuumSpace N Ω) i) (p i) (v i)) := by
    let gp := TauCeti.W1p.gradient (p i).1; let gv := TauCeti.W1p.gradient (v i).1
    refine (continuous_of_dominated (F := fun u x ↦ κ i x (evalW i u x) * ⟪gp x, gv x⟫_ℝ)
      (bound := fun x ↦ κ_max * (‖gp x‖ * ‖gv x‖))
      (fun u ↦ (hκ.aestronglyMeasurable_comp i (hmeas_evalW i u)).mul
        (L2.integrable_inner (𝕜 := ℝ) gp gv).aestronglyMeasurable)
      (fun u ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul (hκ.norm_apply_le i x (evalW i u x))
          (norm_inner_le_norm (gp x) (gv x)) (norm_nonneg _)
          (hκ.pos.le.trans ((hκ.bounds i 0 0).1.trans (hκ.bounds i 0 0).2)))
      (((Lp.memLp gp).norm.integrable_mul (Lp.memLp gv).norm).const_mul κ_max)
      (Filter.Eventually.of_forall fun x ↦
        ((hκ_cont i x).comp (hcont_evalW i x)).mul continuous_const)).congr fun u ↦ ?_
    rw [richardsDiffusionIntegral_def]
    exact integral_congr_ae ((hae_val i u).symm.mono fun x hx ↦ congrArg (κ i x · * _) hx)
  have hexch_cont (i : Fin N) :
      Continuous (fun u : W ↦ richardsExchangeIntegral Q Ω i ↑u p (v i)) := by
    let vp (j : Fin N) : Lp ℝ 2 μ := TauCeti.W1p.value (p j).1
    let fv : Lp ℝ 2 μ := TauCeti.W1p.value (v i).1
    have hterm (l : Fin N) : Continuous (fun u : W ↦
        ∫ x, Q i l x (evalW i u x) (evalW l u x) * (vp i x - vp l x) * fv x ∂μ) := by
      let fp : Lp ℝ 2 μ := vp i - vp l
      exact continuous_of_dominated
        (F := fun u x ↦ Q i l x (evalW i u x) (evalW l u x) * (vp i x - vp l x) * fv x)
        (bound := fun x ↦ β_max * (‖fp x‖ * ‖fv x‖))
        (fun u ↦ ((hQ.aestronglyMeasurable_comp i l (hmeas_evalW i u) (hmeas_evalW l u)).mul
          ((Lp.aestronglyMeasurable (vp i)).sub (Lp.aestronglyMeasurable (vp l)))).mul
          (Lp.aestronglyMeasurable fv))
        (fun u ↦ (Lp.coeFn_sub (vp i) (vp l)).mono fun x hx ↦ by
          have hsub : ‖vp i x - vp l x‖ = ‖fp x‖ := congrArg norm hx.symm
          rw [norm_mul, norm_mul, mul_assoc, hsub]
          exact mul_le_mul_of_nonneg_right (hQ.norm_apply_le i l x (evalW i u x) (evalW l u x))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (((Lp.memLp fp).norm.integrable_mul (Lp.memLp fv).norm).const_mul β_max)
        (Filter.Eventually.of_forall fun x ↦
          (((hQ_cont i l x).comp ((hcont_evalW i x).prodMk (hcont_evalW l x))).mul
            continuous_const).mul continuous_const)
    refine (continuous_finsetSum Finset.univ fun l _ ↦ hterm l).congr fun u ↦ ?_
    rw [richardsExchangeIntegral_def]; refine Finset.sum_congr rfl fun l _ ↦ integral_congr_ae ?_
    filter_upwards [hae_val i u, hae_val l u] with x hxi hxl
    exact congrArg (· * _ * _) (congrArg₂ (Q i l x) hxi.symm hxl.symm)
  exact (continuous_const.add (continuous_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
    (hdiff_cont i).add (hexch_cont i))).congr fun u ↦
      ((picardStepForm_apply hκ hQ Ω τ _ p v).trans
        (congrArg (_ + ·) (coupledRichardsForm_apply hκ hQ Ω _ p v))).symm

/-- Continuity of `subspacePicardMap` on any finite-dimensional subspace $W$. -/
theorem continuous_subspacePicardMap
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [FiniteDimensional ℝ W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2)) (τ : ℝ) {α : ℝ} (hα : 0 < α)
    (hbound : ∀ u p : MultiContinuumSpace N Ω, α * ‖p‖ ^ 2 ≤ picardStepForm hκ hQ Ω τ u p p)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) :
    Continuous (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr) :=
  continuous_subspaceSolution W hα hbound
    (continuous_picardStepForm_in_state W hκ hQ hκ_cont hQ_cont τ) hcoerc
    (picardStepRHS Ω τ p_prev f_curr)

/-- Brouwer fixed-point existence of a nonlinear backward-Euler Galerkin solution on $W$. -/
theorem exists_isSubspaceBackwardEulerStep
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [FiniteDimensional ℝ W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2))
    {τ : ℝ} (hτ : 0 < τ) {α : ℝ} (hα : 0 < α)
    (hbound : ∀ u p : MultiContinuumSpace N Ω, α * ‖p‖ ^ 2 ≤ picardStepForm hκ hQ Ω τ u p p)
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) :
    ∃ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol := by
  have hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u) :=
    fun u ↦ ⟨α, hα, fun p ↦ by rw [mul_assoc, ← sq]; exact hbound u p⟩
  let G := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr
  let R : ℝ := ‖picardStepRHS Ω τ p_prev f_curr‖ / α
  have hmaps : MapsTo G (Metric.closedBall (0 : W) R) (Metric.closedBall (0 : W) R) := fun u _ ↦
    mem_closedBall_zero_iff.mpr (norm_subspacePicardMap_le W hκ hQ τ hcoerc p_prev f_curr hα u
      (hbound _))
  have hcont := continuous_subspacePicardMap W hκ hQ hκ_cont hQ_cont τ hα hbound hcoerc
    p_prev f_curr
  obtain ⟨y, hy⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : W) (div_nonneg (norm_nonneg _) hα.le)
    ⟨hmaps.restrict G _ _, hcont.continuousOn.mapsToRestrict hmaps⟩
  exact ⟨(y : W), (isFixedPt_subspacePicardMap_iff_isSubspaceBackwardEulerStep W hκ hQ hτ hcoerc
    p_prev f_curr (y : W)).mp (congrArg Subtype.val hy)⟩

/-- Unconditional nonlinear backward-Euler existence on finite-dimensional $W$ under
`IsSymmetricExchange Q`. -/
theorem exists_isSubspaceBackwardEulerStep_of_symmetric
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [FiniteDimensional ℝ W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2)) {τ : ℝ} (hτ : 0 < τ)
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) :
    ∃ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol :=
  exists_isSubspaceBackwardEulerStep W hκ hQ hκ_cont hQ_cont hτ (lt_min (inv_pos.mpr hτ) hκ.pos)
    (picardStepForm_self_ge_of_symmetric hκ hQ hQ_symm Ω) p_prev f_curr

/-- Nonlinear backward-Euler existence on finite-dimensional $W$ under general `IsExchangeFamily Q`
($1 \le N$) for small $\tau$. -/
theorem exists_isSubspaceBackwardEulerStep_of_asymmetric
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [FiniteDimensional ℝ W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) (hN : 1 ≤ N)
    (hκ_cont : ∀ i x, Continuous (fun s ↦ κ i x s))
    (hQ_cont : ∀ i l x, Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2))
    {τ : ℝ} (hτ : ((N : ℝ) - 1) * (β_max - β_min) / 2 < τ⁻¹)
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω) :
    ∃ p_sol : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_sol :=
  exists_isSubspaceBackwardEulerStep W hκ hQ hκ_cont hQ_cont
    (pos_of_asymmetric_step_bound hQ hN hτ) (lt_min (sub_pos.mpr hτ) hκ.pos)
    (picardStepForm_self_ge_of_asymmetric hκ hQ hN Ω) p_prev f_curr
end FiniteDimensionalExistence

/-! ### Relative successive-difference Picard stopping criterion -/

section StoppingCriterion
private theorem eventually_rel_diff_le_of_tendsto {F : Type*} [SeminormedAddCommGroup F]
    {u : ℕ → F} {L : F} (hu : Filter.Tendsto u Filter.atTop (nhds L))
    (hL : 0 < ‖L‖) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ n in Filter.atTop, 0 < ‖u n‖ ∧ ‖u (n + 1) - u n‖ / ‖u n‖ ≤ δ₀ := by
  have hsub : Filter.Tendsto (fun n ↦ ‖u (n + 1) - u n‖) Filter.atTop (nhds 0) := by
    simpa [sub_self, norm_zero] using ((hu.comp (Filter.tendsto_add_atTop_nat 1)).sub hu).norm
  have hdiv := Filter.Tendsto.div hsub hu.norm hL.ne'; rw [zero_div] at hdiv
  filter_upwards [hu.norm.eventually (lt_mem_nhds hL), hdiv.eventually (gt_mem_nhds hδ₀)]
    with n hn_pos hn_lt using ⟨hn_pos, hn_lt.le⟩

variable {d N : ℕ}

/-- Relative componentwise $L^2(\Omega)$ successive-difference stopping criterion for Picard
iteration with tolerance $\delta_0 > 0$, guarding denominator positivity explicitly. -/
def MeetsPicardStoppingCriterion (Ω : Opens (EuclideanSpace ℝ (Fin d))) (δ₀ : ℝ)
    (p_curr p_next : MultiContinuumSpace N Ω) : Prop :=
  0 < δ₀ ∧ ∀ i : Fin N, 0 < ‖TauCeti.W1p0.valueL (p_curr i)‖ ∧
    ‖TauCeti.W1p0.valueL (p_next i - p_curr i)‖ / ‖TauCeti.W1p0.valueL (p_curr i)‖ ≤ δ₀

/-- Definitional characterization of `MeetsPicardStoppingCriterion`. -/
@[grind =] theorem meetsPicardStoppingCriterion_iff
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {δ₀ : ℝ} {p_curr p_next : MultiContinuumSpace N Ω} :
    MeetsPicardStoppingCriterion Ω δ₀ p_curr p_next ↔
      0 < δ₀ ∧ ∀ i : Fin N, 0 < ‖TauCeti.W1p0.valueL (p_curr i)‖ ∧
        ‖TauCeti.W1p0.valueL (p_next i - p_curr i)‖ / ‖TauCeti.W1p0.valueL (p_curr i)‖ ≤ δ₀ := by
  rfl

/-- Any sequence in `MultiContinuumSpace N Ω` whose $[L^2(\Omega)]^N$ values converge to a limit
with non-vanishing components satisfies `MeetsPicardStoppingCriterion` at some finite step. -/
theorem exists_halting_step_of_tendsto {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {seq : ℕ → MultiContinuumSpace N Ω} {L_lim : MultiContinuumL2 N Ω}
    (htend : Filter.Tendsto (fun n ↦ multiContinuumValueL N Ω (seq n)) Filter.atTop (nhds L_lim))
    (hlim : ∀ i : Fin N, L_lim i ≠ 0) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ α : ℕ, MeetsPicardStoppingCriterion Ω δ₀ (seq α) (seq (α + 1)) := by
  have hev : ∀ i : Fin N, ∀ᶠ n in Filter.atTop, 0 < ‖TauCeti.W1p0.valueL (seq n i)‖ ∧
      ‖TauCeti.W1p0.valueL (seq (n + 1) i - seq n i)‖ /
        ‖TauCeti.W1p0.valueL (seq n i)‖ ≤ δ₀ := fun i ↦ by
    have htend_i := (((PiLp.continuous_apply 2 _ i).tendsto L_lim).comp htend).congr
      fun _ ↦ multiContinuumValueL_apply_eq_valueL _ i
    refine (eventually_rel_diff_le_of_tendsto htend_i (norm_pos_iff.mpr (hlim i)) hδ₀).mono
      fun n hn ↦ ⟨hn.1, ?_⟩
    rw [map_sub TauCeti.W1p0.valueL (seq (n + 1) i) (seq n i)]; exact hn.2
  obtain ⟨α, hα⟩ := (Filter.eventually_all.mpr hev).exists
  exact ⟨α, meetsPicardStoppingCriterion_iff.mpr ⟨hδ₀, hα⟩⟩
end StoppingCriterion

end Papers.arxiv_2205_11294
