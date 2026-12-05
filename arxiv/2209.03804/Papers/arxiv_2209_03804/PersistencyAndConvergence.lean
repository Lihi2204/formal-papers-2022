module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Powell, Jia Guo, Sai Tej Parachuri,
   John Burns, Boone Estes, Andrew Kurdila, "Kernel Methods for Regression in Continuous Time
   over Subsets and Manifolds", arXiv:2209.03804, https://arxiv.org/abs/2209.03804. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2209_03804.SubsetRKHS
public import Papers.arxiv_2209_03804.TrajectoryOperator

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Persistence of Excitation, Regressor Error Bounds, and Compactness Obstructions

Formalization of Sections 3.1 (`sec:newPE`), 3.2.1 (`sec:optimalH`), and 3.2.2 (`sec:optimalHS`,
Observation 4) of Powell, Guo, Parachuri, Burns, Estes, and Kurdila (*Kernel Methods for
Regression in Continuous Time over Subsets and Manifolds*, `arXiv:2209.03804`), under standard
Lean axioms.

## Main declarations

* PE (`eq:PE`): `HasPE`, `HasSubspacePE`, `HasSubsetPE`, `inner_trajRegOp_ge_of_hasSubspacePE`.
* Ambient (`eq:HSbound`): `optRegressor_sub_starProjection_eq`,
  `norm_optRegressor_sub_starProjection_le_of_invariant`, `tendsto_norm_optRegressor_sub`.
* Galerkin (`eq:galerkinBound`): `norm_projTrajResolvent_symm_le_of_hasSubspacePE`,
  `norm_galerkinRegressor_sub_starProjection_le_of_hasSubspacePE`,
  `tendsto_norm_galerkinRegressor_sub`.
* Observation 4: `finiteDimensional_of_compact_coercive`, `finiteDimensional_of_hasSubsetPE`.

## Source correspondence

`continuousRegression.tex` (`arXiv:2209.03804v1`): L388–535.

## Formalization Notes

L430–432, `eq:HSbound` (L466–470), and L471–474 fail without `T_φ(0, t)`-invariance of `H_S`
(automatic if `φ([0, t]) ⊆ S`); L501 prints `‖G‖` for `‖Π_S G‖`; L531 prints `T_φ(t, Δ)`.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2209_03804

/-! ### Section 3.1: Persistence of Excitation and Time-Accumulated Coercivity -/

section PersistenceOfExcitation

variable {X : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Persistence of excitation (`eq:PE`) over a normed space `V` embedded via `ι : V →L[ℝ] H`. -/
def HasPE {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : ℝ → X) (ν : Measure ℝ)
    (ι : V →L[ℝ] H) (Δ γ₁ γ₂ : ℝ) : Prop :=
  0 < Δ ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : V,
    γ₁ * ‖v‖ ^ 2 ≤ ⟪trajOp H φ ν t (t + Δ) (ι v), ι v⟫_ℝ ∧
      ⟪trajOp H φ ν t (t + Δ) (ι v), ι v⟫_ℝ ≤ γ₂ * ‖v‖ ^ 2

/-- Unfolding equality for `HasPE`. -/
theorem hasPE_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : ℝ → X)
    (ν : Measure ℝ) (ι : V →L[ℝ] H) (Δ γ₁ γ₂ : ℝ) :
    HasPE H φ ν ι Δ γ₁ γ₂ = (0 < Δ ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : V,
      γ₁ * ‖v‖ ^ 2 ≤ ⟪trajOp H φ ν t (t + Δ) (ι v), ι v⟫_ℝ ∧
        ⟪trajOp H φ ν t (t + Δ) (ι v), ι v⟫_ℝ ≤ γ₂ * ‖v‖ ^ 2) := by rfl

/-- Persistence of excitation over a submodule `V ≤ H` with the ambient `H`-norm. -/
def HasSubspacePE (φ : ℝ → X) (ν : Measure ℝ) (V : Submodule ℝ H) (Δ γ₁ γ₂ : ℝ) : Prop :=
  0 < Δ ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ t : ℝ, 0 ≤ t → ∀ g ∈ V,
    γ₁ * ‖g‖ ^ 2 ≤ ⟪trajOp H φ ν t (t + Δ) g, g⟫_ℝ ∧
      ⟪trajOp H φ ν t (t + Δ) g, g⟫_ℝ ≤ γ₂ * ‖g‖ ^ 2

/-- Unfolding equality for `HasSubspacePE`. -/
theorem hasSubspacePE_def (φ : ℝ → X) (ν : Measure ℝ) (V : Submodule ℝ H) (Δ γ₁ γ₂ : ℝ) :
    HasSubspacePE H φ ν V Δ γ₁ γ₂ = (0 < Δ ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ t : ℝ, 0 ≤ t → ∀ g ∈ V,
      γ₁ * ‖g‖ ^ 2 ≤ ⟪trajOp H φ ν t (t + Δ) g, g⟫_ℝ ∧
        ⟪trajOp H φ ν t (t + Δ) g, g⟫_ℝ ≤ γ₂ * ‖g‖ ^ 2) := by rfl

/-- Persistence of excitation over the subset native space `subsetNativeSpace H S`. -/
def HasSubsetPE (φ : ℝ → X) (ν : Measure ℝ) (S : Set X) (Δ γ₁ γ₂ : ℝ) : Prop :=
  HasSubspacePE H φ ν (subsetNativeSpace H S) Δ γ₁ γ₂

/-- Unfolding equality for `HasSubsetPE`. -/
theorem hasSubsetPE_def (φ : ℝ → X) (ν : Measure ℝ) (S : Set X) (Δ γ₁ γ₂ : ℝ) :
    HasSubsetPE H φ ν S Δ γ₁ γ₂ =
      HasSubspacePE H φ ν (subsetNativeSpace H S) Δ γ₁ γ₂ := by rfl

variable {H}

/-- Characterization of `HasPE`. -/
@[simp] theorem hasPE_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : ℝ → X)
    (ν : Measure ℝ) (ι : V →L[ℝ] H) (Δ γ₁ γ₂ : ℝ) :
    HasPE H φ ν ι Δ γ₁ γ₂ ↔ (0 < Δ ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : V,
      γ₁ * ‖v‖ ^ 2 ≤ ⟪trajOp H φ ν t (t + Δ) (ι v), ι v⟫_ℝ ∧
        ⟪trajOp H φ ν t (t + Δ) (ι v), ι v⟫_ℝ ≤ γ₂ * ‖v‖ ^ 2) := by rfl

/-- Characterization of `HasSubspacePE`. -/
@[simp] theorem hasSubspacePE_iff (φ : ℝ → X) (ν : Measure ℝ) (V : Submodule ℝ H)
    (Δ γ₁ γ₂ : ℝ) :
    HasSubspacePE H φ ν V Δ γ₁ γ₂ ↔ (0 < Δ ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ t : ℝ, 0 ≤ t → ∀ g ∈ V,
      γ₁ * ‖g‖ ^ 2 ≤ ⟪trajOp H φ ν t (t + Δ) g, g⟫_ℝ ∧
        ⟪trajOp H φ ν t (t + Δ) g, g⟫_ℝ ≤ γ₂ * ‖g‖ ^ 2) := by rfl

/-- Characterization of `HasSubsetPE`. -/
@[simp] theorem hasSubsetPE_iff (φ : ℝ → X) (ν : Measure ℝ) (S : Set X) (Δ γ₁ γ₂ : ℝ) :
    HasSubsetPE H φ ν S Δ γ₁ γ₂ ↔
      HasSubspacePE H φ ν (subsetNativeSpace H S) Δ γ₁ γ₂ := by rfl

/-- Equivalence between `HasSubspacePE` on `V` and `HasPE` for `V.subtypeL`. -/
theorem hasSubspacePE_iff_hasPE_subtypeL {φ : ℝ → X} {ν : Measure ℝ} {V : Submodule ℝ H}
    {Δ γ₁ γ₂ : ℝ} : HasSubspacePE H φ ν V Δ γ₁ γ₂ ↔ HasPE H φ ν V.subtypeL Δ γ₁ γ₂ := by
  simp only [hasSubspacePE_iff, hasPE_iff, Subtype.forall]; rfl

/-- Conversion from `HasSubspacePE` on `V` to `HasPE` for `V.subtypeL`. -/
theorem HasSubspacePE.to_hasPE {φ : ℝ → X} {ν : Measure ℝ} {V : Submodule ℝ H} {Δ γ₁ γ₂ : ℝ}
    (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂) : HasPE H φ ν V.subtypeL Δ γ₁ γ₂ :=
  hasSubspacePE_iff_hasPE_subtypeL.mp hPE

/-- Monotonicity of `HasSubspacePE` to any smaller submodule `W ≤ V`. -/
theorem HasSubspacePE.mono {φ : ℝ → X} {ν : Measure ℝ} {V W : Submodule ℝ H} {Δ γ₁ γ₂ : ℝ}
    (hWV : W ≤ V) (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂) : HasSubspacePE H φ ν W Δ γ₁ γ₂ := by
  rcases (hasSubspacePE_iff φ ν V Δ γ₁ γ₂).mp hPE with ⟨hΔ, hγ₁, hγ₁₂, hb⟩
  exact (hasSubspacePE_iff φ ν W Δ γ₁ γ₂).mpr ⟨hΔ, hγ₁, hγ₁₂, fun t ht g hg ↦ hb t ht g (hWV hg)⟩

variable {φ : ℝ → X} {ν : Measure ℝ} {Δ γ₁ γ₂ γ t : ℝ}

/-- Window length positivity from `HasPE`. -/
theorem HasPE.delta_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : V →L[ℝ] H}
    (hPE : HasPE H φ ν ι Δ γ₁ γ₂) : 0 < Δ := (hasPE_iff φ ν ι Δ γ₁ γ₂).mp hPE |>.1

/-- Lower PE constant positivity from `HasPE`. -/
theorem HasPE.gamma₁_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : V →L[ℝ] H}
    (hPE : HasPE H φ ν ι Δ γ₁ γ₂) : 0 < γ₁ := (hasPE_iff φ ν ι Δ γ₁ γ₂).mp hPE |>.2.1

private lemma inner_trajOp_zero_natMul_bounds [NullSingletonClass ν] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : V →L[ℝ] H} (hPE : HasPE H φ ν ι Δ γ₁ γ₂)
    (m : ℕ) (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) ν)
    (v : V) :
    γ₁ * (m : ℝ) * ‖v‖ ^ 2 ≤ ⟪trajOp H φ ν 0 ((m : ℝ) * Δ) (ι v), ι v⟫_ℝ ∧
      ⟪trajOp H φ ν 0 ((m : ℝ) * Δ) (ι v), ι v⟫_ℝ ≤ γ₂ * (m : ℝ) * ‖v‖ ^ 2 := by
  rcases (hasPE_iff φ ν ι Δ γ₁ γ₂).mp hPE with ⟨hΔ, -, -, hb⟩
  rw [trajOp_zero_natMul_eq_sum H hΔ.le m hInt, sum_apply, sum_inner]
  have hsum (c : ℝ) : c * (m : ℝ) * ‖v‖ ^ 2 = ∑ _k ∈ Finset.range m, c * ‖v‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hsh (k : ℕ) : ((k : ℝ) + 1) * Δ = (k : ℝ) * Δ + Δ := by ring
  refine ⟨hsum γ₁ ▸ Finset.sum_le_sum fun k _ ↦ ?_, hsum γ₂ ▸ Finset.sum_le_sum fun k _ ↦ ?_⟩ <;>
    [exact (hsh k) ▸ (hb _ (mul_nonneg k.cast_nonneg hΔ.le) v).1;
     exact (hsh k) ▸ (hb _ (mul_nonneg k.cast_nonneg hΔ.le) v).2]

/-- Time-accumulated lower bound for `trajOp` on `[0, m Δ]` under `HasPE`. -/
theorem inner_trajOp_zero_natMul_ge_of_hasPE [NullSingletonClass ν] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : V →L[ℝ] H} (hPE : HasPE H φ ν ι Δ γ₁ γ₂)
    (m : ℕ) (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) ν)
    (v : V) : γ₁ * (m : ℝ) * ‖v‖ ^ 2 ≤ ⟪trajOp H φ ν 0 ((m : ℝ) * Δ) (ι v), ι v⟫_ℝ :=
  (inner_trajOp_zero_natMul_bounds hPE m hInt v).1

/-- Time-accumulated upper bound for `trajOp` on `[0, m Δ]` under `HasPE`. -/
theorem inner_trajOp_zero_natMul_le_of_hasPE [NullSingletonClass ν] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : V →L[ℝ] H} (hPE : HasPE H φ ν ι Δ γ₁ γ₂)
    (m : ℕ) (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) ν)
    (v : V) : ⟪trajOp H φ ν 0 ((m : ℝ) * Δ) (ι v), ι v⟫_ℝ ≤ γ₂ * (m : ℝ) * ‖v‖ ^ 2 :=
  (inner_trajOp_zero_natMul_bounds hPE m hInt v).2

/-- Monotone time-accumulated lower bound for `trajOp` on `[0, t]` whenever `m * Δ ≤ t`. -/
theorem inner_trajOp_ge_of_hasPE [NullSingletonClass ν] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : V →L[ℝ] H} (hPE : HasPE H φ ν ι Δ γ₁ γ₂)
    {m : ℕ} (hm : (m : ℝ) * Δ ≤ t)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (v : V) :
    γ₁ * (m : ℝ) * ‖v‖ ^ 2 ≤ ⟪trajOp H φ ν 0 t (ι v), ι v⟫_ℝ :=
  (inner_trajOp_zero_natMul_ge_of_hasPE hPE m (hInt.mono_set (Set.Icc_subset_Icc_right hm))
    v).trans (inner_trajOp_mono_right H hm hInt (ι v))

/-- Time-accumulated lower bound for `trajRegOp` under `HasPE`. -/
theorem inner_trajRegOp_ge_of_hasPE [NullSingletonClass ν] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : V →L[ℝ] H} (hPE : HasPE H φ ν ι Δ γ₁ γ₂)
    {m : ℕ} (hm : (m : ℝ) * Δ ≤ t)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (γ : ℝ) (v : V) :
    γ₁ * (m : ℝ) * ‖v‖ ^ 2 + γ * ‖ι v‖ ^ 2 ≤ ⟪trajRegOp H φ ν γ t (ι v), ι v⟫_ℝ := by
  rw [inner_trajRegOp, real_inner_self_eq_norm_sq]
  linarith [inner_trajOp_ge_of_hasPE hPE hm hInt v]

/-- Time-accumulated coercivity lower bound for `trajRegOp` on `[0, t]` (`m * Δ ≤ t`). -/
theorem inner_trajRegOp_ge_of_hasSubspacePE [NullSingletonClass ν] {V : Submodule ℝ H}
    (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂) {m : ℕ} (hm : (m : ℝ) * Δ ≤ t)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (γ : ℝ)
    {g : H} (hg : g ∈ V) : (γ₁ * (m : ℝ) + γ) * ‖g‖ ^ 2 ≤ ⟪trajRegOp H φ ν γ t g, g⟫_ℝ := by
  linarith [show γ₁ * (m : ℝ) * ‖g‖ ^ 2 + γ * ‖g‖ ^ 2 ≤ ⟪trajRegOp H φ ν γ t g, g⟫_ℝ from
    inner_trajRegOp_ge_of_hasPE hPE.to_hasPE hm hInt γ ⟨g, hg⟩]

/-- Time-accumulated lower bound for `trajRegOp` on `[0, m Δ]` under `HasSubspacePE`. -/
theorem inner_trajRegOp_zero_natMul_ge_of_hasSubspacePE [NullSingletonClass ν] {V : Submodule ℝ H}
    (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂) (m : ℕ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) ν) (γ : ℝ)
    {g : H} (hg : g ∈ V) :
    (γ₁ * (m : ℝ) + γ) * ‖g‖ ^ 2 ≤ ⟪trajRegOp H φ ν γ ((m : ℝ) * Δ) g, g⟫_ℝ :=
  inner_trajRegOp_ge_of_hasSubspacePE hPE le_rfl hInt γ hg

/-- Time-accumulated upper bound for `trajRegOp` on `[0, m Δ]` under `HasSubspacePE`. -/
theorem inner_trajRegOp_zero_natMul_le_of_hasSubspacePE [NullSingletonClass ν] {V : Submodule ℝ H}
    (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂) (m : ℕ)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) ν) (γ : ℝ)
    {g : H} (hg : g ∈ V) :
    ⟪trajRegOp H φ ν γ ((m : ℝ) * Δ) g, g⟫_ℝ ≤ (γ₂ * (m : ℝ) + γ) * ‖g‖ ^ 2 := by
  rw [inner_trajRegOp, real_inner_self_eq_norm_sq]
  linarith [show ⟪trajOp H φ ν 0 ((m : ℝ) * Δ) g, g⟫_ℝ ≤ γ₂ * (m : ℝ) * ‖g‖ ^ 2 from
    inner_trajOp_zero_natMul_le_of_hasPE hPE.to_hasPE m hInt ⟨g, hg⟩]

end PersistenceOfExcitation

/-! ### Private Algebraic & Convergence Helpers -/

private lemma mul_norm_le_of_sq_le_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} {u w : E} (h : c * ‖u‖ ^ 2 ≤ ⟪w, u⟫_ℝ) :
    c * ‖u‖ ≤ ‖w‖ := by
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · rw [← hu0, mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right
      ((by ring : c * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2).trans_le (h.trans (real_inner_le_norm w u))) hu_pos

private lemma tendsto_const_div_linear_nat {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (γ C : ℝ) :
    Tendsto (fun m : ℕ ↦ (γ / (γ₁ * (m : ℝ) + γ)) * C) atTop (𝓝 0) := by
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, zero_mul] using
    (((tendsto_inv_atTop_zero.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      hγ₁).atTop_add tendsto_const_nhds)).const_mul γ).mul_const C)

private lemma floor_div_mul_le {t Δ : ℝ} (ht : 0 ≤ t) (hΔ : 0 < Δ) :
    (Nat.floor (t / Δ) : ℝ) * Δ ≤ t :=
  (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht hΔ.le)) hΔ.le).trans_eq
    (div_mul_cancel₀ t hΔ.ne')

private lemma tendsto_zero_of_le_floor_div {f : ℝ → ℝ} {γ₁ Δ : ℝ} (hγ₁ : 0 < γ₁) (hΔ : 0 < Δ)
    (γ C : ℝ) (h0 : ∀ t, 0 ≤ f t)
    (hle : ∀ t ≥ 0, f t ≤ (γ / (γ₁ * (Nat.floor (t / Δ) : ℝ) + γ)) * C) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_div_linear_nat hγ₁ γ C).comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hΔ))) (Eventually.of_forall h0) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hle t ht

private lemma volume_real_Icc_natMul {Δ : ℝ} (hΔ : 0 ≤ Δ) (m : ℕ) :
    (volume : Measure ℝ).real (Set.Icc 0 ((m : ℝ) * Δ)) = (m : ℝ) * Δ := by
  rw [Real.volume_real_Icc_of_le (mul_nonneg m.cast_nonneg hΔ), sub_zero]

/-! ### Section 3.2.1: Ambient Optimal Regressor, Invariance Repairs, and `eq:HSbound` -/

section RegressorBounds

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]
variable {φ : ℝ → X} {ν : Measure ℝ} {γ t Δ γ₁ γ₂ kbar : ℝ}

/-- Unconditional decomposition of `optRegressor - Π_V G` into `V`-projected and `Vᗮ`-drift. -/
theorem optRegressor_sub_starProjection_eq
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) :
    optRegressor H φ ν γ t hInt hγ G - V.starProjection G =
      (trajResolvent H φ ν γ t hInt hγ).symm
        (V.starProjection (trajOp H φ ν 0 t (G - V.starProjection G) - γ • G) +
          (trajOp H φ ν 0 t (G - V.starProjection G) -
            V.starProjection (trajOp H φ ν 0 t (G - V.starProjection G)))) := by
  let R := trajResolvent H φ ν γ t hInt hγ; apply R.injective
  rw [map_sub, optRegressor_def, R.apply_symm_apply, R.apply_symm_apply, trajResolvent_apply,
    map_sub, map_smul, trajRegOp_apply]
  conv_lhs => rw [show G = V.starProjection G + (G - V.starProjection G) by abel, map_add]
  abel

/-- Three-term unconditional decomposition separating projected residual, bias, and drift. -/
theorem optRegressor_sub_starProjection_eq_three_terms
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) :
    optRegressor H φ ν γ t hInt hγ G - V.starProjection G =
      (trajResolvent H φ ν γ t hInt hγ).symm
          (V.starProjection (trajOp H φ ν 0 t (G - V.starProjection G))) -
        γ • (trajResolvent H φ ν γ t hInt hγ).symm (V.starProjection G) +
        (trajResolvent H φ ν γ t hInt hγ).symm
          (trajOp H φ ν 0 t (G - V.starProjection G) -
            V.starProjection (trajOp H φ ν 0 t (G - V.starProjection G))) := by
  rw [optRegressor_sub_starProjection_eq hInt hγ V G]; simp only [map_sub, map_add, map_smul]

/-- Self-adjointness of `T_φ(0, t)` ensures that `V`-invariance implies `Vᗮ`-invariance. -/
theorem trajOp_orthogonal_mem_of_invariant
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    {V : Submodule ℝ H} (hinv : ∀ g ∈ V, trajOp H φ ν 0 t g ∈ V) {w : H} (hw : w ∈ Vᗮ) :
    trajOp H φ ν 0 t w ∈ Vᗮ := by
  rw [Submodule.mem_orthogonal]; intro v hv
  rw [real_inner_comm, trajOp_inner_symm H hInt w v]; exact hw _ (hinv v hv)

/-- Under `T_φ(0, t)`-invariance of `V`, `(T_φ(0, t) + γ I)⁻¹` preserves `V`. -/
theorem trajResolvent_symm_mem_of_invariant
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ)
    {V : Submodule ℝ H} [CompleteSpace V] (hinv : ∀ g ∈ V, trajOp H φ ν 0 t g ∈ V)
    {g : H} (hg : g ∈ V) : (trajResolvent H φ ν γ t hInt hγ).symm g ∈ V := by
  set u := (trajResolvent H φ ν γ t hInt hγ).symm g
  have hReg : trajRegOp H φ ν γ t u = g := by
    simpa only [trajResolvent_apply] using (trajResolvent H φ ν γ t hInt hγ).apply_symm_apply g
  have hV : trajRegOp H φ ν γ t (u - V.starProjection u) ∈ V := by
    rw [map_sub, hReg, trajRegOp_apply]
    exact V.sub_mem hg (V.add_mem (hinv _ (V.starProjection_apply_mem u))
      (V.smul_mem γ (V.starProjection_apply_mem u)))
  have hO : trajRegOp H φ ν γ t (u - V.starProjection u) ∈ Vᗮ := by
    rw [trajRegOp_apply]
    exact Vᗮ.add_mem (trajOp_orthogonal_mem_of_invariant hInt hinv
      (V.sub_starProjection_mem_orthogonal u))
      (Vᗮ.smul_mem γ (V.sub_starProjection_mem_orthogonal u))
  have hcoer := trajRegOp_coercive H hInt γ (u - V.starProjection u)
  rw [inner_self_eq_zero.mp (hO _ hV), inner_zero_left] at hcoer
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hcoer hγ) (sq_nonneg _))))) ▸
    V.starProjection_apply_mem u

/-- Under `T_φ(0, t)`-invariance of `V`, `V.starProjection` commutes with `trajOp`. -/
theorem starProjection_trajOp_comm_of_invariant
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    {V : Submodule ℝ H} [CompleteSpace V] (hinv : ∀ g ∈ V, trajOp H φ ν 0 t g ∈ V) (g : H) :
    V.starProjection (trajOp H φ ν 0 t g) = trajOp H φ ν 0 t (V.starProjection g) := by
  conv_lhs => rw [show g = V.starProjection g + (g - V.starProjection g) by abel, map_add]
  rw [map_add, V.starProjection_eq_self_iff.mpr (hinv _ (V.starProjection_apply_mem g)),
    V.starProjection_apply_eq_zero_iff.mpr
      (trajOp_orthogonal_mem_of_invariant hInt hinv (V.sub_starProjection_mem_orthogonal g)),
    add_zero]

/-- Under `T_φ(0, t)`-invariance of `V`, `V.starProjection` commutes with `trajRegOp`. -/
theorem starProjection_trajRegOp_comm_of_invariant
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    {V : Submodule ℝ H} [CompleteSpace V] (hinv : ∀ g ∈ V, trajOp H φ ν 0 t g ∈ V)
    (γ : ℝ) (g : H) :
    V.starProjection (trajRegOp H φ ν γ t g) = trajRegOp H φ ν γ t (V.starProjection g) := by
  simp only [trajRegOp_apply, map_add, map_smul,
    starProjection_trajOp_comm_of_invariant hInt hinv]

/-- Under `T_φ(0, t)`-invariance of `V`, `V.starProjection` commutes with resolvent inverse. -/
theorem starProjection_trajResolvent_symm_comm_of_invariant
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ)
    {V : Submodule ℝ H} [CompleteSpace V] (hinv : ∀ g ∈ V, trajOp H φ ν 0 t g ∈ V) (g : H) :
    V.starProjection ((trajResolvent H φ ν γ t hInt hγ).symm g) =
      (trajResolvent H φ ν γ t hInt hγ).symm (V.starProjection g) := by
  let R := trajResolvent H φ ν γ t hInt hγ; apply R.injective
  rw [R.apply_symm_apply, trajResolvent_apply,
    ← starProjection_trajRegOp_comm_of_invariant hInt hinv γ (R.symm g),
    ← trajResolvent_apply H hInt hγ, R.apply_symm_apply]

/-- Subspace resolvent norm bound under `T_φ(0, t)`-invariance and `V`-coercivity. -/
theorem norm_trajResolvent_symm_le_of_invariant
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ)
    {V : Submodule ℝ H} [CompleteSpace V] (hinv : ∀ u ∈ V, trajOp H φ ν 0 t u ∈ V)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ u ∈ V, c * ‖u‖ ^ 2 ≤ ⟪trajRegOp H φ ν γ t u, u⟫_ℝ)
    {g : H} (hg : g ∈ V) : ‖(trajResolvent H φ ν γ t hInt hγ).symm g‖ ≤ (1 / c) * ‖g‖ := by
  set u := (trajResolvent H φ ν γ t hInt hγ).symm g
  have hReg : trajRegOp H φ ν γ t u = g := by
    simpa only [trajResolvent_apply] using (trajResolvent H φ ν γ t hInt hγ).apply_symm_apply g
  rw [one_div_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact mul_norm_le_of_sq_le_inner
    (hReg ▸ hcoer u (trajResolvent_symm_mem_of_invariant hInt hγ hinv hg))

/-- Repaired ambient resolvent bound under `V`-PE (`m * Δ ≤ t`) and `T_φ(0, t)`-invariance. -/
theorem norm_trajResolvent_symm_le_of_hasSubspacePE [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂)
    {m : ℕ} (hm : (m : ℝ) * Δ ≤ t)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (hinv : ∀ u ∈ V, trajOp H φ ν 0 t u ∈ V) {g : H} (hg : g ∈ V) :
    ‖(trajResolvent H φ ν γ t hInt hγ).symm g‖ ≤ (1 / (γ₁ * (m : ℝ) + γ)) * ‖g‖ :=
  norm_trajResolvent_symm_le_of_invariant hInt hγ hinv
    (by have := hPE.to_hasPE.gamma₁_pos; positivity)
    (fun u hu ↦ inner_trajRegOp_ge_of_hasSubspacePE hPE hm hInt γ hu) hg

private lemma norm_optRegressor_sub_starProjection_le_of_zero [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂)
    {m : ℕ} (hm : (m : ℝ) * Δ ≤ t)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (hinv : ∀ u ∈ V, trajOp H φ ν 0 t u ∈ V)
    {G : H} (hzero : trajOp H φ ν 0 t (G - V.starProjection G) = 0) :
    ‖optRegressor H φ ν γ t hInt hγ G - V.starProjection G‖ ≤
      (γ / (γ₁ * (m : ℝ) + γ)) * ‖V.starProjection G‖ := by
  rw [optRegressor_sub_starProjection_eq_three_terms hInt hγ V G]
  simp only [hzero, map_zero, sub_zero, zero_sub, add_zero, norm_neg, norm_smul,
    Real.norm_of_nonneg hγ.le]
  exact (mul_le_mul_of_nonneg_left
    (norm_trajResolvent_symm_le_of_hasSubspacePE hPE hm hInt hγ hinv
      (V.starProjection_apply_mem G)) hγ.le).trans_eq (by ring)

/-- Repaired ambient error bound (`eq:HSbound`) under `T_φ(0, t)`-invariance and `V`-PE. -/
theorem norm_optRegressor_sub_starProjection_le_of_invariant [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂)
    {m : ℕ} (hm : (m : ℝ) * Δ ≤ t) (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hν : ν (Set.Icc 0 t) ≠ ⊤)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (hinv : ∀ u ∈ V, trajOp H φ ν 0 t u ∈ V) (G : H) :
    ‖optRegressor H φ ν γ t hInt hγ G - V.starProjection G‖ ≤
      (kbar ^ 2 * ν.real (Set.Icc 0 t) / (γ₁ * (m : ℝ) + γ)) * ‖G - V.starProjection G‖ +
        (γ / (γ₁ * (m : ℝ) + γ)) * ‖V.starProjection G‖ +
        (kbar ^ 2 * ν.real (Set.Icc 0 t) / γ) * ‖G - V.starProjection G‖ := by
  let Rinv := (trajResolvent H φ ν γ t hInt hγ).symm
  have hP0 : V.starProjection (trajOp H φ ν 0 t (G - V.starProjection G)) = 0 :=
    V.starProjection_apply_eq_zero_iff.mpr
      (trajOp_orthogonal_mem_of_invariant hInt hinv (V.sub_starProjection_mem_orthogonal G))
  rw [optRegressor_sub_starProjection_eq_three_terms hInt hγ V G, hP0,
    map_zero, sub_zero, zero_sub]
  have hbias : ‖-(γ • Rinv (V.starProjection G))‖ ≤
      (γ / (γ₁ * (m : ℝ) + γ)) * ‖V.starProjection G‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
    exact (mul_le_mul_of_nonneg_left (norm_trajResolvent_symm_le_of_hasSubspacePE hPE hm hInt
      hγ hinv (V.starProjection_apply_mem G)) hγ.le).trans_eq (by ring)
  have hdrift : ‖Rinv (trajOp H φ ν 0 t (G - V.starProjection G))‖ ≤
      (kbar ^ 2 * ν.real (Set.Icc 0 t) / γ) * ‖G - V.starProjection G‖ :=
    ((Rinv.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul
      (norm_trajResolvent_symm_le H hInt hγ) (((trajOp H φ ν 0 t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_trajOp_le H hk_bound hν) (norm_nonneg _)))
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have h0 : 0 ≤ kbar ^ 2 * ν.real (Set.Icc 0 t) / (γ₁ * (m : ℝ) + γ) *
      ‖G - V.starProjection G‖ := by have := hPE.to_hasPE.gamma₁_pos; positivity
  linarith [norm_add_le (-(γ • Rinv (V.starProjection G)))
    (Rinv (trajOp H φ ν 0 t (G - V.starProjection G)))]

/-- Specialization of `eq:HSbound` to Lebesgue measure `ν = volume` at `t = m * Δ`. -/
theorem norm_optRegressor_sub_starProjection_volume_le_of_invariant
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ volume V Δ γ₁ γ₂)
    (m : ℕ) (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) volume)
    (hγ : 0 < γ) (hinv : ∀ u ∈ V, trajOp H φ volume 0 ((m : ℝ) * Δ) u ∈ V) (G : H) :
    ‖optRegressor H φ volume γ ((m : ℝ) * Δ) hInt hγ G - V.starProjection G‖ ≤
      (kbar ^ 2 * ((m : ℝ) * Δ) / (γ₁ * (m : ℝ) + γ)) * ‖G - V.starProjection G‖ +
        (γ / (γ₁ * (m : ℝ) + γ)) * ‖V.starProjection G‖ +
        (kbar ^ 2 * ((m : ℝ) * Δ) / γ) * ‖G - V.starProjection G‖ := by
  simpa only [volume_real_Icc_natMul hPE.to_hasPE.delta_pos.le m] using
    norm_optRegressor_sub_starProjection_le_of_invariant hPE le_rfl hk_bound
      measure_Icc_lt_top.ne hInt hγ hinv G

/-- Trajectory-in-`S` invariance: if `φ([s, t]) ⊆ S`, `T_φ(s, t)` maps `H` into `H_S`. -/
theorem trajOp_mem_subsetNativeSpace_of_mapsTo {s t : ℝ} {S : Set X}
    (hφS : ∀ τ ∈ Set.Icc s t, φ τ ∈ S)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν) (g : H) :
    trajOp H φ ν s t g ∈ subsetNativeSpace H S := by
  rw [← (subsetNativeSpace H S).starProjection_eq_self_iff, ← subsetProj_def]
  have hcomm : subsetProj H S (trajOp H φ ν s t g) =
      ∫ τ in Set.Icc s t, subsetProj H S (evalRankOne H (φ τ) g) ∂ν := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, trajOp_def]
      using (((subsetProj H S).comp (ContinuousLinearMap.apply ℝ H g)).integral_comp_comm
        hInt).symm
  rw [hcomm, trajOp_apply H hInt g]
  refine setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
  rw [evalRankOne_apply]
  exact subsetProj_of_mem (Submodule.smul_mem _ _ (kerFun_mem_subsetNativeSpace H (hφS τ hτ)))

/-- Trajectory-in-`S` nullification: if `φ([s, t]) ⊆ S`, `T_φ(s, t) (G - Π_S G) = 0`. -/
theorem trajOp_sub_subsetProj_eq_zero_of_mapsTo {s t : ℝ} {S : Set X}
    (hφS : ∀ τ ∈ Set.Icc s t, φ τ ∈ S)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc s t) ν) (G : H) :
    trajOp H φ ν s t (G - subsetProj H S G) = 0 := by
  rw [trajOp_apply H hInt]
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
  rw [evalRankOne_apply, RKHS.coe_sub, Pi.sub_apply, subsetProj_apply_mem (hφS τ hτ),
    sub_self, zero_smul]

/-- Trajectory-in-`S` collapse: if `φ([0, t]) ⊆ S`, `optRegressor` equals `galerkinRegressor`. -/
theorem optRegressor_eq_galerkinRegressor_of_mapsTo {S : Set X}
    (hφS : ∀ τ ∈ Set.Icc 0 t, φ τ ∈ S)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G : H) :
    optRegressor H φ ν γ t hInt hγ G =
      (galerkinRegressor H φ ν γ t hInt hγ (subsetNativeSpace H S) G : H) := by
  have hmem : optRegressor H φ ν γ t hInt hγ G ∈ subsetNativeSpace H S := by
    rw [optRegressor_def]
    exact trajResolvent_symm_mem_of_invariant hInt hγ
      (fun g _ ↦ trajOp_mem_subsetNativeSpace_of_mapsTo hφS hInt g)
      (trajOp_mem_subsetNativeSpace_of_mapsTo hφS hInt G)
  exact congrArg Subtype.val (galerkinRegressor_unique_weak_eq H hInt hγ (subsetNativeSpace H S) G
    (u := ⟨optRegressor H φ ν γ t hInt hγ G, hmem⟩) fun hV ↦ optRegressor_weak_eq H hInt hγ G hV)

/-- Trajectory-in-`S` error bound: `‖g_hat - Π_S G‖ ≤ (γ / (γ₁ m + γ)) * ‖Π_S G‖`. -/
theorem norm_optRegressor_sub_subsetProj_le_of_mapsTo [NullSingletonClass ν] {S : Set X}
    (hφS : ∀ τ ∈ Set.Icc 0 t, φ τ ∈ S) (hPE : HasSubsetPE H φ ν S Δ γ₁ γ₂)
    {m : ℕ} (hm : (m : ℝ) * Δ ≤ t)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G : H) :
    ‖optRegressor H φ ν γ t hInt hγ G - subsetProj H S G‖ ≤
      (γ / (γ₁ * (m : ℝ) + γ)) * ‖subsetProj H S G‖ := by
  rw [subsetProj_def]
  exact norm_optRegressor_sub_starProjection_le_of_zero
    ((hasSubsetPE_iff φ ν S Δ γ₁ γ₂).mp hPE) hm hInt hγ
    (fun u _ ↦ trajOp_mem_subsetNativeSpace_of_mapsTo hφS hInt u)
    (by rw [← subsetProj_def]; exact trajOp_sub_subsetProj_eq_zero_of_mapsTo hφS hInt G)

/-- Discrete-time convergence `g_hat(m Δ) → G` for `G ∈ V` under `V`-PE and `T_φ`-invariance. -/
theorem tendsto_norm_optRegressor_sub_of_natMul [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂) (hγ : 0 < γ)
    (hInt : ∀ m : ℕ, IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) ν)
    (hinv : ∀ m : ℕ, ∀ u ∈ V, trajOp H φ ν 0 ((m : ℝ) * Δ) u ∈ V) {G : H} (hG : G ∈ V) :
    Tendsto (fun m : ℕ ↦ ‖optRegressor H φ ν γ ((m : ℝ) * Δ) (hInt m) hγ G - G‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (tendsto_const_div_linear_nat hPE.to_hasPE.gamma₁_pos γ ‖G‖)
  have hP : V.starProjection G = G := V.starProjection_eq_self_iff.mpr hG
  have hb := norm_optRegressor_sub_starProjection_le_of_zero hPE le_rfl (hInt m) hγ (hinv m)
    (by rw [hP, sub_self, map_zero])
  rwa [hP] at hb

/-- Continuous-time convergence `lim_{t → ∞} ‖g_hat(t, ·) - G‖ = 0` for `G ∈ V`. -/
theorem tendsto_norm_optRegressor_sub [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂) (hγ : 0 < γ)
    (hInt : ∀ t : ℝ, IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ V, trajOp H φ ν 0 t u ∈ V) {G : H} (hG : G ∈ V) :
    Tendsto (fun t : ℝ ↦ ‖optRegressor H φ ν γ t (hInt t) hγ G - G‖) atTop (𝓝 0) := by
  refine tendsto_zero_of_le_floor_div hPE.to_hasPE.gamma₁_pos hPE.to_hasPE.delta_pos γ ‖G‖
    (fun _ ↦ norm_nonneg _) fun t ht ↦ ?_
  have hP : V.starProjection G = G := V.starProjection_eq_self_iff.mpr hG
  have hb := norm_optRegressor_sub_starProjection_le_of_zero hPE
    (floor_div_mul_le ht hPE.to_hasPE.delta_pos) (hInt t) hγ (hinv t ht)
    (by rw [hP, sub_self, map_zero])
  rwa [hP] at hb

/-! ### Section 3.2.2: Unconditional Galerkin Regressor Bounds (`eq:galerkinBound`) -/

/-- Unconditional coercivity of `projTrajRegOp` on `V` under `HasSubspacePE` (`m * Δ ≤ t`). -/
theorem projTrajRegOp_coercive_of_hasSubspacePE [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂)
    {m : ℕ} (hm : (m : ℝ) * Δ ≤ t)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (γ : ℝ) (u : V) :
    (γ₁ * (m : ℝ) + γ) * ‖u‖ ^ 2 ≤ ⟪projTrajRegOp H φ ν γ t V u, u⟫_ℝ := by
  rw [inner_projTrajRegOp]; exact inner_trajRegOp_ge_of_hasSubspacePE hPE hm hInt γ u.2

/-- Unconditional operator-norm bound on `(projTrajResolvent ...)⁻¹` on `V` (`m * Δ ≤ t`). -/
theorem norm_projTrajResolvent_symm_le_of_hasSubspacePE [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂)
    {m : ℕ} (hm : (m : ℝ) * Δ ≤ t)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ) :
    ‖(projTrajResolvent H φ ν γ t hInt hγ V).symm.toContinuousLinearMap‖ ≤
      1 / (γ₁ * (m : ℝ) + γ) := by
  have hc : 0 < γ₁ * (m : ℝ) + γ := by have := hPE.to_hasPE.gamma₁_pos; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  set u := (projTrajResolvent H φ ν γ t hInt hγ V).symm w
  have hProj : projTrajRegOp H φ ν γ t V u = w := by
    rw [← projTrajResolvent_apply H hInt hγ V]
    exact (projTrajResolvent H φ ν γ t hInt hγ V).apply_symm_apply w
  change ‖u‖ ≤ (1 / (γ₁ * (m : ℝ) + γ)) * ‖w‖
  rw [one_div_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact mul_norm_le_of_sq_le_inner
    (hProj ▸ projTrajRegOp_coercive_of_hasSubspacePE hPE hm hInt γ u)

/-- Exact Galerkin error identity for `g_V - Π_V G`. -/
theorem galerkinRegressor_sub_orthogonalProjectionOnto_eq
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (V : Submodule ℝ H) [CompleteSpace V] (G : H) :
    galerkinRegressor H φ ν γ t hInt hγ V G - V.orthogonalProjectionOnto G =
      (projTrajResolvent H φ ν γ t hInt hγ V).symm
        (V.orthogonalProjectionOnto (trajOp H φ ν 0 t (G - V.starProjection G)) -
          γ • V.orthogonalProjectionOnto G) := by
  let R := projTrajResolvent H φ ν γ t hInt hγ V; apply R.injective
  rw [R.apply_symm_apply, map_sub, projTrajResolvent_apply, projTrajResolvent_apply,
    projTrajRegOp_galerkinRegressor, projTrajRegOp_apply,
    show G - V.starProjection G = G - ((V.orthogonalProjectionOnto G : V) : H) from by
      rw [V.coe_orthogonalProjectionOnto_apply], trajRegOp_apply]
  simp only [map_sub, map_add, map_smul, V.orthogonalProjectionOnto_mem_subspace_eq_self]; abel

/-- Unconditional Galerkin error bound (`eq:galerkinBound`, general measure). -/
theorem norm_galerkinRegressor_sub_starProjection_le_of_hasSubspacePE [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂)
    {m : ℕ} (hm : (m : ℝ) * Δ ≤ t) (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hν : ν (Set.Icc 0 t) ≠ ⊤)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) (G : H) :
    ‖(galerkinRegressor H φ ν γ t hInt hγ V G : H) - V.starProjection G‖ ≤
      (kbar ^ 2 * ν.real (Set.Icc 0 t) / (γ₁ * (m : ℝ) + γ)) * ‖G - V.starProjection G‖ +
        (γ / (γ₁ * (m : ℝ) + γ)) * ‖V.starProjection G‖ := by
  conv_lhs => rw [← V.coe_orthogonalProjectionOnto_apply, ← Submodule.coe_sub]
  rw [Submodule.norm_coe, galerkinRegressor_sub_orthogonalProjectionOnto_eq hInt hγ V G]
  have herr : ‖V.orthogonalProjectionOnto (trajOp H φ ν 0 t (G - V.starProjection G))‖ ≤
      kbar ^ 2 * ν.real (Set.Icc 0 t) * ‖G - V.starProjection G‖ := by
    rw [← Submodule.norm_coe, V.coe_orthogonalProjectionOnto_apply]
    exact (V.norm_starProjection_apply_le _).trans (((trajOp H φ ν 0 t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_trajOp_le H hk_bound hν) (norm_nonneg _)))
  refine (((projTrajResolvent H φ ν γ t hInt hγ V).symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul (norm_projTrajResolvent_symm_le_of_hasSubspacePE hPE hm hInt hγ)
      ((norm_sub_le _ _).trans (add_le_add herr (by
        rw [norm_smul, Real.norm_of_nonneg hγ.le, ← Submodule.norm_coe,
          V.coe_orthogonalProjectionOnto_apply])))
      (norm_nonneg _) (by have := hPE.to_hasPE.gamma₁_pos; positivity))).trans_eq (by ring)

/-- Exact `eq:galerkinBound`: Lebesgue specialization (`ν = volume`, `t = m * Δ`). -/
theorem norm_galerkinRegressor_sub_starProjection_volume_le_of_hasSubspacePE
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ volume V Δ γ₁ γ₂)
    (m : ℕ) (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) volume)
    (hγ : 0 < γ) (G : H) :
    ‖(galerkinRegressor H φ volume γ ((m : ℝ) * Δ) hInt hγ V G : H) - V.starProjection G‖ ≤
      (kbar ^ 2 * ((m : ℝ) * Δ) / (γ₁ * (m : ℝ) + γ)) * ‖G - V.starProjection G‖ +
        (γ / (γ₁ * (m : ℝ) + γ)) * ‖V.starProjection G‖ := by
  simpa only [volume_real_Icc_natMul hPE.to_hasPE.delta_pos.le m] using
    norm_galerkinRegressor_sub_starProjection_le_of_hasSubspacePE hPE le_rfl
      hk_bound measure_Icc_lt_top.ne hInt hγ G

/-- Specialization of `eq:galerkinBound` to `subsetNativeSpace H S` and `subsetProj H S`. -/
theorem norm_galerkinRegressor_sub_subsetProj_volume_le_of_hasSubsetPE {S : Set X}
    (hPE : HasSubsetPE H φ volume S Δ γ₁ γ₂)
    (m : ℕ) (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) volume)
    (hγ : 0 < γ) (G : H) :
    ‖(galerkinRegressor H φ volume γ ((m : ℝ) * Δ) hInt hγ (subsetNativeSpace H S) G : H) -
        subsetProj H S G‖ ≤
      (kbar ^ 2 * ((m : ℝ) * Δ) / (γ₁ * (m : ℝ) + γ)) * ‖G - subsetProj H S G‖ +
        (γ / (γ₁ * (m : ℝ) + γ)) * ‖subsetProj H S G‖ := by
  rw [subsetProj_def]
  exact norm_galerkinRegressor_sub_starProjection_volume_le_of_hasSubspacePE
    ((hasSubsetPE_iff φ volume S Δ γ₁ γ₂).mp hPE) m hk_bound hInt hγ G

private lemma norm_galerkinRegressor_sub_le_of_mem [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂)
    {m : ℕ} (hm : (m : ℝ) * Δ ≤ t)
    (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    (hγ : 0 < γ) {G : H} (hG : G ∈ V) :
    ‖(galerkinRegressor H φ ν γ t hInt hγ V G : H) - G‖ ≤ (γ / (γ₁ * (m : ℝ) + γ)) * ‖G‖ := by
  have hP : V.starProjection G = G := V.starProjection_eq_self_iff.mpr hG
  nth_rw 2 [← hP]
  rw [← V.coe_orthogonalProjectionOnto_apply, ← Submodule.coe_sub, Submodule.norm_coe,
    galerkinRegressor_sub_orthogonalProjectionOnto_eq hInt hγ V G]
  simp only [hP, sub_self, map_zero, zero_sub, map_neg, norm_neg]
  refine (((projTrajResolvent H φ ν γ t hInt hγ V).symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul (norm_projTrajResolvent_symm_le_of_hasSubspacePE hPE hm hInt hγ) (by
      rw [norm_smul, Real.norm_of_nonneg hγ.le, ← Submodule.norm_coe,
        V.coe_orthogonalProjectionOnto_apply, hP])
      (norm_nonneg _) (by have := hPE.to_hasPE.gamma₁_pos; positivity))).trans_eq (by ring)

/-- Unconditional discrete-time convergence `g_V(m Δ) → G` for `G ∈ V` under `HasSubspacePE`. -/
theorem tendsto_norm_galerkinRegressor_sub_of_natMul [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂) (hγ : 0 < γ)
    (hInt : ∀ m : ℕ, IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) ν)
    {G : H} (hG : G ∈ V) :
    Tendsto (fun m : ℕ ↦ ‖(galerkinRegressor H φ ν γ ((m : ℝ) * Δ) (hInt m) hγ V G : H) - G‖)
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_galerkinRegressor_sub_le_of_mem hPE le_rfl (hInt m) hγ hG)
    (tendsto_const_div_linear_nat hPE.to_hasPE.gamma₁_pos γ ‖G‖)

/-- Unconditional continuous-time convergence `lim_{t → ∞} ‖g_V(t, ·) - G‖ = 0` for `G ∈ V`. -/
theorem tendsto_norm_galerkinRegressor_sub [NullSingletonClass ν]
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂) (hγ : 0 < γ)
    (hInt : ∀ t : ℝ, IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν)
    {G : H} (hG : G ∈ V) :
    Tendsto (fun t : ℝ ↦ ‖(galerkinRegressor H φ ν γ t (hInt t) hγ V G : H) - G‖)
      atTop (𝓝 0) :=
  tendsto_zero_of_le_floor_div hPE.to_hasPE.gamma₁_pos hPE.to_hasPE.delta_pos γ ‖G‖
    (fun _ ↦ norm_nonneg _) fun t ht ↦
      norm_galerkinRegressor_sub_le_of_mem hPE (floor_div_mul_le ht hPE.to_hasPE.delta_pos)
        (hInt t) hγ hG

/-- Asymptotic tail bound for general `G : H`: `≤ (kbar² Δ / γ₁) ‖G - Π_V G‖ + ε` eventually. -/
theorem eventually_norm_galerkinRegressor_sub_starProjection_volume_le
    {V : Submodule ℝ H} [CompleteSpace V] (hPE : HasSubspacePE H φ volume V Δ γ₁ γ₂)
    (hk_bound : ∀ x : X, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
    (hInt : ∀ m : ℕ, IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) volume)
    (hγ : 0 < γ) (G : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      ‖(galerkinRegressor H φ volume γ ((m : ℝ) * Δ) (hInt m) hγ V G : H) - V.starProjection G‖ ≤
        (kbar ^ 2 * Δ / γ₁) * ‖G - V.starProjection G‖ + ε := by
  have hγ₁ := hPE.to_hasPE.gamma₁_pos
  filter_upwards [(Metric.tendsto_nhds.mp (tendsto_const_div_linear_nat
    hγ₁ γ ‖V.starProjection G‖)) ε hε] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
  have hk_mul : kbar ^ 2 * ((m : ℝ) * Δ) / (γ₁ * (m : ℝ) + γ) ≤ kbar ^ 2 * Δ / γ₁ := by
    rw [mul_div_assoc (kbar ^ 2), mul_div_assoc (kbar ^ 2)]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ (by positivity) hγ₁).mpr (by nlinarith [hPE.to_hasPE.delta_pos]))
      (sq_nonneg kbar)
  linarith [norm_galerkinRegressor_sub_starProjection_volume_le_of_hasSubspacePE hPE m hk_bound
    (hInt m) hγ G, mul_le_mul_of_nonneg_right hk_mul (norm_nonneg (G - V.starProjection G))]

end RegressorBounds

/-! ### Section 3.2.2 Observation 4: Compactness Obstruction and Finite-Dimensionality -/

section CompactPENecessity

/-- Compact coercivity finite-dimensionality: `c ‖v‖ ≤ ‖K v‖` with compact `K` implies `V` f.d. -/
theorem finiteDimensional_of_compact_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E →L[ℝ] F) (hK : IsCompactOperator K) (V : Submodule ℝ E)
    {c : ℝ} (hc : 0 < c) (hlb : ∀ v ∈ V, c * ‖v‖ ≤ ‖K v‖) : FiniteDimensional ℝ V := by
  let W : Submodule ℝ E := V.topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure V).completeSpace_coe
  have hW_lb : ∀ w ∈ W, c * ‖w‖ ≤ ‖K w‖ :=
    (isClosed_le (continuous_const.mul continuous_norm) K.continuous.norm).closure_subset_iff.mpr
      hlb
  let B : Set W := Metric.closedBall (0 : W) 1
  have hKB_tb : TotallyBounded (K '' (W.subtypeL '' B)) :=
    (hK.isCompact_closure_image_closedBall 1).totallyBounded.subset <| by
      rintro y ⟨x, ⟨w, hw, rfl⟩, rfl⟩
      exact subset_closure ⟨(w : E), by simpa only [B, Metric.mem_closedBall, dist_zero_right,
        Submodule.subtypeL_apply, Submodule.norm_coe] using hw, rfl⟩
  have hB_tb : TotallyBounded B := by
    rw [Metric.totallyBounded_iff]; intro ε hε
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
      Metric.finite_approx_of_totallyBounded hKB_tb (c * ε) (mul_pos hc hε)
    choose g _ hgz using (fun z : t ↦ let ⟨_, ⟨w, hw, hx⟩, hz⟩ := ht_sub z.2
      ⟨w, hw, by rw [← hz, ← hx]; rfl⟩ : ∀ z : t, ∃ w ∈ B, K (w : E) = z.1)
    have : Finite t := ht_fin.to_subtype
    refine ⟨Set.range g, Set.finite_range g, fun w hwB ↦ ?_⟩
    obtain ⟨z, hzt, hdist⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨(w : E), ⟨w, hwB, rfl⟩, rfl⟩)
    have hnorm : c * dist w (g ⟨z, hzt⟩) < c * ε := by
      rw [dist_eq_norm]; refine (hW_lb _ (w - g ⟨z, hzt⟩).2).trans_lt ?_
      rw [Submodule.coe_sub, map_sub, hgz ⟨z, hzt⟩]
      simpa only [Metric.mem_ball, dist_eq_norm] using hdist
    exact Set.mem_iUnion₂.mpr
      ⟨g ⟨z, hzt⟩, ⟨⟨z, hzt⟩, rfl⟩, Metric.mem_ball.mpr (lt_of_mul_lt_mul_left hnorm hc.le)⟩
  have : FiniteDimensional ℝ W := FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one
    (isCompact_iff_totallyBounded_isComplete.mpr ⟨hB_tb, Metric.isClosed_closedBall.isComplete⟩)
  exact FiniteDimensional.of_injective (Submodule.inclusion (Submodule.le_topologicalClosure V))
    (Submodule.inclusion_injective _)

/-- Abstract inner-product Observation 4: `c ‖v‖² ≤ ⟪K v, v⟫` with compact `K` implies `V` f.d. -/
theorem finiteDimensional_of_compact_coercive {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hK : IsCompactOperator K) (V : Submodule ℝ E)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ v ∈ V, c * ‖v‖ ^ 2 ≤ ⟪K v, v⟫_ℝ) :
    FiniteDimensional ℝ V :=
  finiteDimensional_of_compact_norm_le K hK V hc
    fun _ hv ↦ mul_norm_le_of_sq_le_inner (hcoer _ hv)

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Observation 4 (general `HasPE` form): compact `T_φ(t, t + Δ)` + `HasPE` forces `V` f.d. -/
theorem finiteDimensional_of_hasPE_of_isCompactOperator {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {φ : ℝ → X} {ν : Measure ℝ} {ι : V →L[ℝ] H} {Δ γ₁ γ₂ t : ℝ}
    (hPE : HasPE H φ ν ι Δ γ₁ γ₂) (ht : 0 ≤ t)
    (hcomp : IsCompactOperator (trajOp H φ ν t (t + Δ))) : FiniteDimensional ℝ V := by
  let K : V →L[ℝ] H := (trajOp H φ ν t (t + Δ)).comp ι
  have : FiniteDimensional ℝ (⊤ : Submodule ℝ V) := by
    refine finiteDimensional_of_compact_norm_le K (hcomp.comp_clm ι) ⊤
      (div_pos hPE.gamma₁_pos (by positivity : 0 < ‖ι‖ + 1)) fun v _ ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
    · rw [← hv0, mul_zero]; exact norm_nonneg _
    · have h1 : γ₁ * ‖v‖ * ‖v‖ ≤ ‖K v‖ * ((‖ι‖ + 1) * ‖v‖) :=
        (by ring : γ₁ * ‖v‖ * ‖v‖ = γ₁ * ‖v‖ ^ 2).trans_le ((hPE.2.2.2 t ht v).1.trans
          ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((ι.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)))
            (norm_nonneg _))))
      simpa only [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖ι‖ + 1)] using
        le_of_mul_le_mul_right (by linarith) hv_pos
  exact (Submodule.topEquiv (R := ℝ) (M := V)).finiteDimensional

/-- Observation 4 (kernel-continuity `HasPE` form): forces `V` finite dimensional. -/
theorem finiteDimensional_of_hasPE [TopologicalSpace X] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {φ : ℝ → X} {ν : Measure ℝ} {ι : V →L[ℝ] H} {Δ γ₁ γ₂ t : ℝ}
    (hk_cont : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
    (hPE : HasPE H φ ν ι Δ γ₁ γ₂) (ht : 0 ≤ t)
    (hφ : ContinuousOn φ (Set.Icc t (t + Δ))) (hν : ν (Set.Icc t (t + Δ)) ≠ ⊤) :
    FiniteDimensional ℝ V :=
  finiteDimensional_of_hasPE_of_isCompactOperator hPE ht
    (isCompactOperator_trajOp H (integrableOn_evalRankOneTraceClass H hk_cont hφ hν))

/-- Observation 4 (`HasSubspacePE` form): forces `V` finite dimensional. -/
theorem finiteDimensional_of_hasSubspacePE [TopologicalSpace X]
    {φ : ℝ → X} {ν : Measure ℝ} {V : Submodule ℝ H} {Δ γ₁ γ₂ t : ℝ}
    (hk_cont : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
    (hPE : HasSubspacePE H φ ν V Δ γ₁ γ₂) (ht : 0 ≤ t)
    (hφ : ContinuousOn φ (Set.Icc t (t + Δ))) (hν : ν (Set.Icc t (t + Δ)) ≠ ⊤) :
    FiniteDimensional ℝ V :=
  finiteDimensional_of_compact_coercive (trajOp H φ ν t (t + Δ))
    (isCompactOperator_trajOp H (integrableOn_evalRankOneTraceClass H hk_cont hφ hν)) V
    hPE.to_hasPE.gamma₁_pos fun _ hg ↦ (hPE.2.2.2 t ht _ hg).1

/-- Observation 4 (`HasSubsetPE` form): forces `subsetNativeSpace H S` finite dimensional. -/
theorem finiteDimensional_of_hasSubsetPE [TopologicalSpace X]
    {φ : ℝ → X} {ν : Measure ℝ} {S : Set X} {Δ γ₁ γ₂ t : ℝ}
    (hk_cont : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
    (hPE : HasSubsetPE H φ ν S Δ γ₁ γ₂) (ht : 0 ≤ t)
    (hφ : ContinuousOn φ (Set.Icc t (t + Δ))) (hν : ν (Set.Icc t (t + Δ)) ≠ ⊤) :
    FiniteDimensional ℝ (subsetNativeSpace H S) :=
  finiteDimensional_of_hasSubspacePE hk_cont ((hasSubsetPE_iff φ ν S Δ γ₁ γ₂).mp hPE) ht hφ hν

end CompactPENecessity

end Papers.arxiv_2209_03804
