module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2211_16254.Thermodynamics

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Concavity of Shifted Internal Energy and Second Fréchet Derivative

Formalizes the first half of Appendix B of
Eric J. Ching, Ryan F. Johnson, and Andrew D. Kercher, *"Positivity-preserving and entropy-bounded
discontinuous Galerkin method for the chemically reacting, compressible Euler equations. Part I: The
one-dimensional case"* (`arXiv:2211.16254`, *J. Comput. Phys.* 505 (2024) 112881) under standard
Lean axioms.

## Main declarations

* `shiftedInternalEnergyDensity_concavity_ineq`, `convex_density_pos`,
  `concaveOn_shiftedInternalEnergyDensity`,
  `shiftedInternalEnergyDensity_strict_concavity_of_vel_ne`:
  concavity of shifted internal energy density $\rho u^*(y)$ on $\{y \mid \rho(y) > 0\}$ via
  Sedrakyan's identity (Lemma ).
* `reorderedToState`, `stateToReordered`, `reorderedShiftEnergy`, `reorderedShiftEnergyGrad`,
  `hasFDerivAt_reorderedShiftEnergy`, `hasFDerivAt_reorderedShiftEnergyGrad`: exact first and second
  Fréchet derivatives of $\rho u^*$ in the reordered coordinates
  $z = (\rho v_1, \dots, \rho v_d, \rho_1, \dots, \rho_{n_s}, \rho e_t)^T$, rigorously
  identifying its Hessian matrix with `shiftedInternalEnergyHessian`.
* `shiftedInternalEnergyHessian`, `shiftedInternalEnergyHessian_symm`,
  `shiftedInternalEnergyHessian_quadForm`, `shiftedInternalEnergyHessian_quadForm_nonpos`: Hessian
  $\mathcal{H} = d^2(\rho u^*)/dz^2$ and negative semidefiniteness for $\rho > 0$.

## Source correspondence

* `manuscript_pt1.tex`:
  - Lemma  &
    Eq.:
    `concaveOn_shiftedInternalEnergyDensity`.
  - Eq.: `shiftedInternalEnergyHessian`,
    `hasFDerivAt_reorderedShiftEnergyGrad`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2211_16254

section ShiftedInternalEnergyConcavity

variable {d n_s : ℕ} (mix : ThermallyPerfectMixture n_s)

/-! ### 1. Exact Convex-Combination Concavity of $\rho u^*(y)$ -/

private theorem sedrakyan_two_term_identity {a b ρ₁ ρ₂ β : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hρβ : β * ρ₁ + (1 - β) * ρ₂ ≠ 0) :
    β * (a ^ 2 / ρ₁) + (1 - β) * (b ^ 2 / ρ₂) -
      (β * a + (1 - β) * b) ^ 2 / (β * ρ₁ + (1 - β) * ρ₂) =
      β * (1 - β) * (a * ρ₂ - b * ρ₁) ^ 2 / (ρ₁ * ρ₂ * (β * ρ₁ + (1 - β) * ρ₂)) := by
  field_simp [hρ₁, hρ₂, hρβ]
  ring

private theorem shiftedInternalEnergyDensity_convexComb_diff
    {y₁ y₂ : State d n_s} (hρ₁ : density mix y₁ ≠ 0) (hρ₂ : density mix y₂ ≠ 0)
    {β : ℝ} (hρβ : density mix (β • y₁ + (1 - β) • y₂) ≠ 0) :
    shiftedInternalEnergyDensity mix (β • y₁ + (1 - β) • y₂) -
      (β * shiftedInternalEnergyDensity mix y₁ +
        (1 - β) * shiftedInternalEnergyDensity mix y₂) =
      ∑ k : Fin d,
        β * (1 - β) *
          (stateMomentum y₁ k * density mix y₂ - stateMomentum y₂ k * density mix y₁) ^ 2 /
          (2 * density mix y₁ * density mix y₂ *
            density mix (β • y₁ + (1 - β) • y₂)) := by
  have hρ_comb : density mix (β • y₁ + (1 - β) • y₂) =
      β * density mix y₁ + (1 - β) * density mix y₂ := by
    rw [density_add, density_smul, density_smul]
  rw [shiftedInternalEnergyDensity_def, shiftedInternalEnergyDensity_def,
    shiftedInternalEnergyDensity_def]
  have hE : stateTotalEnergy (β • y₁ + (1 - β) • y₂) =
      β * stateTotalEnergy y₁ + (1 - β) * stateTotalEnergy y₂ := by
    simp [stateTotalEnergy_apply]
  have hC : ∀ i : Fin n_s, stateConc (β • y₁ + (1 - β) • y₂) i =
      β * stateConc y₁ i + (1 - β) * stateConc y₂ i := fun i ↦ by
    simp [stateConc_apply]
  have hM : ∀ k : Fin d, stateMomentum (β • y₁ + (1 - β) • y₂) k =
      β * stateMomentum y₁ k + (1 - β) * stateMomentum y₂ k := fun k ↦ by
    simp [stateMomentum_apply]
  simp_rw [hE, hC, hM, mul_add, add_mul, Finset.sum_add_distrib]
  have hlin_b0 :
      (∑ i : Fin n_s, mix.W i * (β * stateConc y₁ i) * internalEnergyCoeff mix i 0) +
        (∑ i : Fin n_s, mix.W i * ((1 - β) * stateConc y₂ i) * internalEnergyCoeff mix i 0) =
      β * (∑ i : Fin n_s, mix.W i * stateConc y₁ i * internalEnergyCoeff mix i 0) +
        (1 - β) * (∑ i : Fin n_s, mix.W i * stateConc y₂ i * internalEnergyCoeff mix i 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin_b0]
  have hkin :
      β * ((∑ k : Fin d, stateMomentum y₁ k ^ 2) / (2 * density mix y₁)) +
        (1 - β) * ((∑ k : Fin d, stateMomentum y₂ k ^ 2) / (2 * density mix y₂)) -
        (∑ k : Fin d, (β * stateMomentum y₁ k + (1 - β) * stateMomentum y₂ k) ^ 2) /
          (2 * density mix (β • y₁ + (1 - β) • y₂)) =
      ∑ k : Fin d,
        β * (1 - β) *
          (stateMomentum y₁ k * density mix y₂ - stateMomentum y₂ k * density mix y₁) ^ 2 /
          (2 * density mix y₁ * density mix y₂ *
            density mix (β • y₁ + (1 - β) • y₂)) := by
    rw [hρ_comb] at hρβ ⊢
    simp_rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsed := sedrakyan_two_term_identity
      (a := stateMomentum y₁ k) (b := stateMomentum y₂ k) hρ₁ hρ₂ hρβ
    calc β * (stateMomentum y₁ k ^ 2 / (2 * density mix y₁)) +
          (1 - β) * (stateMomentum y₂ k ^ 2 / (2 * density mix y₂)) -
          (β * stateMomentum y₁ k + (1 - β) * stateMomentum y₂ k) ^ 2 /
            (2 * (β * density mix y₁ + (1 - β) * density mix y₂))
        = (β * (stateMomentum y₁ k ^ 2 / density mix y₁) +
            (1 - β) * (stateMomentum y₂ k ^ 2 / density mix y₂) -
            (β * stateMomentum y₁ k + (1 - β) * stateMomentum y₂ k) ^ 2 /
              (β * density mix y₁ + (1 - β) * density mix y₂)) / 2 := by
          field_simp [hρ₁, hρ₂, hρβ]
      _ = β * (1 - β) *
            (stateMomentum y₁ k * density mix y₂ - stateMomentum y₂ k * density mix y₁) ^ 2 /
            (2 * density mix y₁ * density mix y₂ *
              (β * density mix y₁ + (1 - β) * density mix y₂)) := by
          rw [hsed]
          field_simp [hρ₁, hρ₂, hρβ]
  linarith

/-- Concavity inequality for shifted internal energy per unit volume $\rho u^*(y)$ on states with
positive mass density (Lemma ). -/
theorem shiftedInternalEnergyDensity_concavity_ineq
    {y₁ y₂ : State d n_s} (hρ₁ : 0 < density mix y₁) (hρ₂ : 0 < density mix y₂)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    β * shiftedInternalEnergyDensity mix y₁ +
      (1 - β) * shiftedInternalEnergyDensity mix y₂ ≤
      shiftedInternalEnergyDensity mix (β • y₁ + (1 - β) • y₂) := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hρβ : 0 < density mix (β • y₁ + (1 - β) • y₂) := by
    rw [density_add, density_smul, density_smul]
    rcases eq_or_lt_of_le hβ₀ with rfl | hβpos
    · simp [hρ₂]
    · exact add_pos_of_pos_of_nonneg (mul_pos hβpos hρ₁) (mul_nonneg h1β hρ₂.le)
  have hdiff := shiftedInternalEnergyDensity_convexComb_diff mix hρ₁.ne' hρ₂.ne' hρβ.ne'
  have hnonneg : 0 ≤ ∑ k : Fin d,
      β * (1 - β) *
        (stateMomentum y₁ k * density mix y₂ - stateMomentum y₂ k * density mix y₁) ^ 2 /
        (2 * density mix y₁ * density mix y₂ *
          density mix (β • y₁ + (1 - β) • y₂)) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    positivity
  linarith

/-- The positive-density domain $\{y \mid \rho(y) > 0\}$ is convex. -/
theorem convex_density_pos : Convex ℝ {y : State d n_s | 0 < density mix y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  simp only [Set.mem_ofPred, density_add, density_smul] at hy₁ hy₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp only [zero_add] at hab; subst hab; simpa using hy₂
  · exact add_pos_of_pos_of_nonneg (mul_pos hapos hy₁) (mul_nonneg hb hy₂.le)

/-- Shifted internal energy per unit volume $\rho u^*(y)$ is concave on $\{y \mid \rho(y) > 0\}$
(Lemma ). -/
theorem concaveOn_shiftedInternalEnergyDensity :
    ConcaveOn ℝ {y : State d n_s | 0 < density mix y} (shiftedInternalEnergyDensity mix) := by
  refine ⟨convex_density_pos mix, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have ha1 : a ≤ 1 := by linarith
  simpa [smul_eq_mul] using shiftedInternalEnergyDensity_concavity_ineq mix hy₁ hy₂ ha ha1

/-- Strict concavity of $\rho u^*(y)$ along segments connecting states with distinct velocities. -/
theorem shiftedInternalEnergyDensity_strict_concavity_of_vel_ne
    {y₁ y₂ : State d n_s} (hρ₁ : 0 < density mix y₁) (hρ₂ : 0 < density mix y₂)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hvel : ∃ k : Fin d, velocity mix y₁ k ≠ velocity mix y₂ k) :
    β * shiftedInternalEnergyDensity mix y₁ +
      (1 - β) * shiftedInternalEnergyDensity mix y₂ <
      shiftedInternalEnergyDensity mix (β • y₁ + (1 - β) • y₂) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hρβ : 0 < density mix (β • y₁ + (1 - β) • y₂) := by
    rw [density_add, density_smul, density_smul]
    exact add_pos (mul_pos hβ₀ hρ₁) (mul_pos h1β hρ₂)
  have hdiff := shiftedInternalEnergyDensity_convexComb_diff mix hρ₁.ne' hρ₂.ne' hρβ.ne'
  obtain ⟨k₀, hk₀⟩ := hvel
  have hcross : stateMomentum y₁ k₀ * density mix y₂ -
      stateMomentum y₂ k₀ * density mix y₁ ≠ 0 := by
    intro heq
    apply hk₀
    rw [velocity_apply, velocity_apply, div_eq_div_iff hρ₁.ne' hρ₂.ne']
    linarith
  have hpos : 0 < ∑ k : Fin d,
      β * (1 - β) *
        (stateMomentum y₁ k * density mix y₂ - stateMomentum y₂ k * density mix y₁) ^ 2 /
        (2 * density mix y₁ * density mix y₂ *
          density mix (β • y₁ + (1 - β) • y₂)) := by
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    have hsq : 0 < (stateMomentum y₁ k₀ * density mix y₂ -
        stateMomentum y₂ k₀ * density mix y₁) ^ 2 := sq_pos_of_ne_zero hcross
    positivity
  linarith

/-! ### 2. Reordered Coordinates, Second Fréchet Derivative, and Hessian $\mathcal{H}$ -/

/-- Reordered state map from $z = (\rho v_1, \dots, \rho v_d, \rho_1, \dots, \rho_{n_s}, \rho e_t)$
to conservative state `State d n_s` (Appendix B). -/
noncomputable def reorderedToState (z : Fin (d + n_s + 1) → ℝ) : State d n_s :=
  mkState
    (fun k ↦ z ⟨(k : ℕ), by omega⟩)
    (z ⟨d + n_s, by omega⟩)
    (fun i ↦ z ⟨d + (i : ℕ), by omega⟩ / mix.W i)

/-- Inverse coordinate map $y \mapsto (\rho v_1, \dots, \rho v_d, \rho_1, \dots, \rho_{n_s},
\rho e_t)$. -/
noncomputable def stateToReordered (y : State d n_s) : Fin (d + n_s + 1) → ℝ :=
  fun p ↦
    if hp : (p : ℕ) < d then stateMomentum y ⟨(p : ℕ), hp⟩
    else if hp' : (p : ℕ) < d + n_s then partialDensity mix y ⟨(p : ℕ) - d, by omega⟩
    else stateTotalEnergy y

theorem reorderedToState_stateToReordered (y : State d n_s) :
    reorderedToState mix (stateToReordered mix y) = y := by
  refine state_ext (fun k ↦ ?_) ?_ (fun i ↦ ?_)
  · simp [reorderedToState, stateToReordered]
  · simp [reorderedToState, stateToReordered]
  · have h1 : ¬ d + (i : ℕ) < d := by omega
    have h2 : d + (i : ℕ) < d + n_s := by omega
    simp only [reorderedToState, stateConc_mkState, stateToReordered, h1, h2, ↓reduceDIte,
      Nat.add_sub_cancel_left]
    rw [partialDensity_apply, mul_div_cancel_left₀ _ (mix.hW i).ne']

/-- Total mixture density in reordered coordinates $\rho(z) = \sum_{i=1}^{n_s} z_{d+i}$. -/
def reorderedDensity (z : Fin (d + n_s + 1) → ℝ) : ℝ :=
  ∑ i : Fin n_s, z ⟨d + (i : ℕ), by omega⟩

theorem reorderedDensity_stateToReordered (y : State d n_s) :
    reorderedDensity (stateToReordered mix y) = density mix y := by
  rw [reorderedDensity, density_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ¬ d + (i : ℕ) < d := by omega
  have h2 : d + (i : ℕ) < d + n_s := by omega
  simp [stateToReordered, h1, h2, partialDensity_apply]

/-- Shifted internal energy density $\rho u^*$ in reordered coordinates $z$. -/
noncomputable def reorderedShiftEnergy (z : Fin (d + n_s + 1) → ℝ) : ℝ :=
  shiftedInternalEnergyDensity mix (reorderedToState mix z)

theorem reorderedShiftEnergy_eq (z : Fin (d + n_s + 1) → ℝ) :
    reorderedShiftEnergy mix z =
      z ⟨d + n_s, by omega⟩ -
        (∑ k : Fin d, z ⟨(k : ℕ), by omega⟩ ^ 2) / (2 * reorderedDensity z) -
        ∑ i : Fin n_s, z ⟨d + (i : ℕ), by omega⟩ * internalEnergyCoeff mix i 0 := by
  rw [reorderedShiftEnergy, shiftedInternalEnergyDensity_def]
  have hρ : density mix (reorderedToState mix z) = reorderedDensity z := by
    rw [density_apply, reorderedDensity]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [reorderedToState, stateConc_mkState]
    exact mul_div_cancel₀ _ (mix.hW i).ne'
  rw [hρ]
  simp only [reorderedToState, stateTotalEnergy_mkState, stateMomentum_mkState, stateConc_mkState]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_cancel₀ _ (mix.hW i).ne']

/-- Gradient vector $\nabla_z (\rho u^*)$ in reordered coordinates. -/
noncomputable def reorderedShiftEnergyGrad
    (z : Fin (d + n_s + 1) → ℝ) : Fin (d + n_s + 1) → ℝ :=
  fun p ↦
    let ρ := reorderedDensity z
    if hp : (p : ℕ) < d then
      -(z ⟨(p : ℕ), by omega⟩ / ρ)
    else if hp2 : (p : ℕ) < d + n_s then
      (1 / 2 : ℝ) * (∑ k : Fin d, (z ⟨(k : ℕ), by omega⟩ / ρ) ^ 2) -
        internalEnergyCoeff mix ⟨(p : ℕ) - d, by omega⟩ 0
    else 1

/-- Linear functional $h \mapsto v \cdot h$ on $\mathbb{R}^m$. -/
noncomputable def dotLinearMap {m : ℕ} (v : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ idx : Fin m, v idx • ContinuousLinearMap.proj (R := ℝ) idx

theorem dotLinearMap_apply {m : ℕ} (v h : Fin m → ℝ) :
    dotLinearMap v h = ∑ idx : Fin m, v idx * h idx := by
  simp [dotLinearMap, smul_eq_mul]

private noncomputable def coordProj (m : ℕ) (idx : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) idx

private theorem hasFDerivAt_reorderedDensity (z : Fin (d + n_s + 1) → ℝ) :
    HasFDerivAt (reorderedDensity (d := d) (n_s := n_s))
      (∑ i : Fin n_s, coordProj (d + n_s + 1) ⟨d + (i : ℕ), by omega⟩) z := by
  have hfn : (reorderedDensity (d := d) (n_s := n_s)) =
      fun w ↦ ∑ i : Fin n_s, coordProj (d + n_s + 1) ⟨d + (i : ℕ), by omega⟩ w := by
    ext w; rfl
  rw [hfn]
  exact HasFDerivAt.fun_sum fun i _ ↦
    (coordProj (d + n_s + 1) ⟨d + (i : ℕ), by omega⟩).hasFDerivAt (x := z)

private theorem hasFDerivAt_div_real {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    {f' g' : (Fin m → ℝ) →L[ℝ] ℝ} {z : Fin m → ℝ}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hg0 : g z ≠ 0) :
    HasFDerivAt (fun w ↦ f w / g w)
      ((g z)⁻¹ • f' - (f z / g z ^ 2) • g') z := by
  have hinv : HasFDerivAt (fun w ↦ (g w)⁻¹)
      ((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) (g z)⁻¹) (g z)⁻¹).comp g') z :=
    (hasFDerivAt_inv' hg0).comp z hg
  have hmul := hf.mul hinv
  have hfn : (fun w ↦ f w / g w) = (fun w ↦ f w * (g w)⁻¹) := by
    ext w; exact div_eq_mul_inv _ _
  rw [hfn]
  convert hmul using 1
  ext h
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, neg_apply, smul_eq_mul]
  field_simp [hg0]
  ring

/-- First Fréchet derivative of $\rho u^*$ in reordered coordinates on $\{z \mid \rho(z) > 0\}$. -/
theorem hasFDerivAt_reorderedShiftEnergy {z : Fin (d + n_s + 1) → ℝ}
    (hρ : reorderedDensity z ≠ 0) :
    HasFDerivAt (reorderedShiftEnergy mix) (dotLinearMap (reorderedShiftEnergyGrad mix z)) z := by
  have hE : HasFDerivAt (fun w : Fin (d + n_s + 1) → ℝ ↦ w ⟨d + n_s, by omega⟩)
      (coordProj (d + n_s + 1) ⟨d + n_s, by omega⟩) z :=
    (coordProj (d + n_s + 1) ⟨d + n_s, by omega⟩).hasFDerivAt (x := z)
  have hNum : HasFDerivAt (fun w : Fin (d + n_s + 1) → ℝ ↦ ∑ k : Fin d, w ⟨(k : ℕ), by omega⟩ ^ 2)
      (∑ k : Fin d, (2 * z ⟨(k : ℕ), by omega⟩) •
        coordProj (d + n_s + 1) ⟨(k : ℕ), by omega⟩) z := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hk := (coordProj (d + n_s + 1) ⟨(k : ℕ), by omega⟩).hasFDerivAt (x := z)
    have hsq : (fun w : Fin (d + n_s + 1) → ℝ ↦ w ⟨(k : ℕ), by omega⟩ ^ 2) =
        fun w ↦ coordProj (d + n_s + 1) ⟨(k : ℕ), by omega⟩ w *
          coordProj (d + n_s + 1) ⟨(k : ℕ), by omega⟩ w := by
      ext w; simp [coordProj, pow_two]
    rw [hsq]
    convert hk.mul hk using 1
    ext h; simp [coordProj, smul_eq_mul]; ring
  have hDen : HasFDerivAt (fun w : Fin (d + n_s + 1) → ℝ ↦ 2 * reorderedDensity w)
      ((2 : ℝ) • ∑ i : Fin n_s, coordProj (d + n_s + 1) ⟨d + (i : ℕ), by omega⟩) z :=
    (hasFDerivAt_reorderedDensity z).const_mul 2
  have hKin := hasFDerivAt_div_real hNum hDen (mul_ne_zero two_ne_zero hρ)
  have hLin : HasFDerivAt
      (fun w : Fin (d + n_s + 1) → ℝ ↦
        ∑ i : Fin n_s, w ⟨d + (i : ℕ), by omega⟩ * internalEnergyCoeff mix i 0)
      (∑ i : Fin n_s, internalEnergyCoeff mix i 0 •
        coordProj (d + n_s + 1) ⟨d + (i : ℕ), by omega⟩) z := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi := (coordProj (d + n_s + 1) ⟨d + (i : ℕ), by omega⟩).hasFDerivAt (x := z)
    convert hi.mul_const (internalEnergyCoeff mix i 0) using 1
    ext h; simp [coordProj, mul_comm]
  have htot := (hE.sub hKin).sub hLin
  have hfun : reorderedShiftEnergy mix = fun w : Fin (d + n_s + 1) → ℝ ↦
      w ⟨d + n_s, by omega⟩ -
        (∑ k : Fin d, w ⟨(k : ℕ), by omega⟩ ^ 2) / (2 * reorderedDensity w) -
        ∑ i : Fin n_s, w ⟨d + (i : ℕ), by omega⟩ * internalEnergyCoeff mix i 0 :=
    funext (reorderedShiftEnergy_eq mix)
  rw [hfun]
  convert htot using 1
  ext h
  rw [dotLinearMap_apply]
  have hsplit : ∀ f : Fin (d + n_s + 1) → ℝ,
      (∑ p : Fin (d + n_s + 1), f p) =
        (∑ k : Fin d, f ⟨(k : ℕ), by omega⟩) +
          ((∑ i : Fin n_s, f ⟨d + (i : ℕ), by omega⟩) + f ⟨d + n_s, by omega⟩) := by
    intro f
    rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one, add_assoc]
    rfl
  rw [hsplit]
  have hg_m : ∀ k : Fin d,
      reorderedShiftEnergyGrad mix z ⟨(k : ℕ), by omega⟩ =
        -(z ⟨(k : ℕ), by omega⟩ / reorderedDensity z) := fun k ↦ by
    have hk : (k : ℕ) < d := k.2
    simp [reorderedShiftEnergyGrad, hk]
  have hg_s : ∀ i : Fin n_s,
      reorderedShiftEnergyGrad mix z ⟨d + (i : ℕ), by omega⟩ =
        (1 / 2 : ℝ) * (∑ k : Fin d, (z ⟨(k : ℕ), by omega⟩ / reorderedDensity z) ^ 2) -
          internalEnergyCoeff mix i 0 := fun i ↦ by
    have h1 : ¬ d + (i : ℕ) < d := by omega
    have h2 : d + (i : ℕ) < d + n_s := by omega
    simp only [reorderedShiftEnergyGrad, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hg_e : reorderedShiftEnergyGrad mix z ⟨d + n_s, by omega⟩ = 1 := by
    have h1 : ¬ d + n_s < d := by omega
    have h2 : ¬ d + n_s < d + n_s := by omega
    simp [reorderedShiftEnergyGrad, h1]
  simp_rw [hg_m, hg_s, hg_e]
  simp only [coordProj, sub_apply, smul_apply, FunLike.coe_sum,
    FunLike.coe_smul, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hm_sum : (∑ k : Fin d, -(z ⟨(k : ℕ), by omega⟩ / reorderedDensity z) *
      h ⟨(k : ℕ), by omega⟩) =
      -((2 * reorderedDensity z)⁻¹ *
        ∑ k : Fin d, 2 * z ⟨(k : ℕ), by omega⟩ * h ⟨(k : ℕ), by omega⟩) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hρ]
  have hs_sum : (∑ i : Fin n_s,
      ((1 / 2 : ℝ) * (∑ k : Fin d, (z ⟨(k : ℕ), by omega⟩ / reorderedDensity z) ^ 2) -
        internalEnergyCoeff mix i 0) * h ⟨d + (i : ℕ), by omega⟩) =
      (∑ k : Fin d, z ⟨(k : ℕ), by omega⟩ ^ 2) / (2 * reorderedDensity z) ^ 2 *
          (2 * ∑ i : Fin n_s, h ⟨d + (i : ℕ), by omega⟩) -
        ∑ i : Fin n_s, internalEnergyCoeff mix i 0 * h ⟨d + (i : ℕ), by omega⟩ := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    simp_rw [div_pow, ← Finset.sum_div]
    field_simp [hρ]
  rw [hm_sum, hs_sum]
  ring

/-- Hessian matrix $\mathcal{H} = \frac{d^2(\rho u^*)}{dz^2}$ in reordered coordinates
$(\rho v_1, \dots, \rho v_d, \rho_1, \dots, \rho_{n_s}, \rho e_t)$
(Equation `eq:Hessian-internal-energy`). -/
noncomputable def shiftedInternalEnergyHessian
    (y : State d n_s) : Matrix (Fin (d + n_s + 1)) (Fin (d + n_s + 1)) ℝ :=
  fun p q ↦
    let ρ := density mix y
    if hp : (p : ℕ) < d then
      if _hq : (q : ℕ) < d then
        if p = q then -(1 / ρ) else 0
      else if (q : ℕ) < d + n_s then
        velocity mix y ⟨(p : ℕ), hp⟩ / ρ
      else 0
    else if (p : ℕ) < d + n_s then
      if hq : (q : ℕ) < d then
        velocity mix y ⟨(q : ℕ), hq⟩ / ρ
      else if (q : ℕ) < d + n_s then
        -(∑ k : Fin d, velocity mix y k ^ 2) / ρ
      else 0
    else 0

theorem shiftedInternalEnergyHessian_apply (y : State d n_s) (p q : Fin (d + n_s + 1)) :
    shiftedInternalEnergyHessian mix y p q =
      let ρ := density mix y
      if hp : (p : ℕ) < d then
        if _hq : (q : ℕ) < d then
          if p = q then -(1 / ρ) else 0
        else if (q : ℕ) < d + n_s then
          velocity mix y ⟨(p : ℕ), hp⟩ / ρ
        else 0
      else if (p : ℕ) < d + n_s then
        if hq : (q : ℕ) < d then
          velocity mix y ⟨(q : ℕ), hq⟩ / ρ
        else if (q : ℕ) < d + n_s then
          -(∑ k : Fin d, velocity mix y k ^ 2) / ρ
        else 0
      else 0 := by
  rw [shiftedInternalEnergyHessian]

theorem shiftedInternalEnergyHessian_symm (y : State d n_s) :
    (shiftedInternalEnergyHessian mix y).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, shiftedInternalEnergyHessian]
  split_ifs with hp1 hq1 hpq hq2 hp2 hq3 hpq' <;>
    first | rfl | exact absurd ‹_ = _›.symm ‹_ ≠ _›

/-- Second Fréchet derivative verification (Equation `eq:Hessian-internal-energy`): the Fréchet
derivative of the $p$-th component of `reorderedShiftEnergyGrad` at
$z = \mathrm{stateToReordered}(y)$ equals the $p$-th row of `shiftedInternalEnergyHessian`. -/
theorem hasFDerivAt_reorderedShiftEnergyGrad {y : State d n_s}
    (hρ : density mix y ≠ 0) (p : Fin (d + n_s + 1)) :
    HasFDerivAt (fun w ↦ reorderedShiftEnergyGrad mix w p)
      (dotLinearMap (shiftedInternalEnergyHessian mix y p)) (stateToReordered mix y) := by
  set z := stateToReordered mix y
  have hρz : reorderedDensity z = density mix y := reorderedDensity_stateToReordered mix y
  have hρzne : reorderedDensity z ≠ 0 := hρz ▸ hρ
  have hz_m : ∀ k : Fin d, z ⟨(k : ℕ), by omega⟩ = stateMomentum y k := fun k ↦ by
    simp [z, stateToReordered]
  have hz_v : ∀ k : Fin d, z ⟨(k : ℕ), by omega⟩ / reorderedDensity z = velocity mix y k :=
    fun k ↦ by rw [hz_m, hρz, velocity_apply]
  have hsplit : ∀ f : Fin (d + n_s + 1) → ℝ,
      (∑ q : Fin (d + n_s + 1), f q) =
        (∑ k : Fin d, f ⟨(k : ℕ), by omega⟩) +
          ((∑ i : Fin n_s, f ⟨d + (i : ℕ), by omega⟩) + f ⟨d + n_s, by omega⟩) := by
    intro f
    rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one, add_assoc]
    rfl
  by_cases hp1 : (p : ℕ) < d
  · have hfn : (fun w : Fin (d + n_s + 1) → ℝ ↦ reorderedShiftEnergyGrad mix w p) =
        -(fun w : Fin (d + n_s + 1) → ℝ ↦
          coordProj (d + n_s + 1) ⟨(p : ℕ), by omega⟩ w / reorderedDensity w) := by
      ext w; simp [reorderedShiftEnergyGrad, hp1, coordProj]
    rw [hfn]
    have hnum := (coordProj (d + n_s + 1) ⟨(p : ℕ), by omega⟩).hasFDerivAt (x := z)
    have hden := hasFDerivAt_reorderedDensity (d := d) (n_s := n_s) z
    refine (hasFDerivAt_div_real hnum hden hρzne).neg.congr_fderiv ?_
    ext h
    rw [dotLinearMap_apply, hsplit]
    have hrow_m : ∀ k : Fin d,
        shiftedInternalEnergyHessian mix y p ⟨(k : ℕ), by omega⟩ =
          if p = ⟨(k : ℕ), by omega⟩ then -(1 / density mix y) else 0 := fun k ↦ by
      simp [shiftedInternalEnergyHessian, hp1]
    have hrow_s : ∀ i : Fin n_s,
        shiftedInternalEnergyHessian mix y p ⟨d + (i : ℕ), by omega⟩ =
          velocity mix y ⟨(p : ℕ), hp1⟩ / density mix y := fun i ↦ by
      have h1 : ¬ d + (i : ℕ) < d := by omega
      have h2 : d + (i : ℕ) < d + n_s := by omega
      simp [shiftedInternalEnergyHessian, hp1, h1, h2]
    have hrow_e : shiftedInternalEnergyHessian mix y p ⟨d + n_s, by omega⟩ = 0 := by
      have h1 : ¬ d + n_s < d := by omega
      simp [shiftedInternalEnergyHessian, hp1, h1]
    simp_rw [hrow_m, hrow_s, hrow_e]
    have hm_sum : (∑ k : Fin d,
        (if p = ⟨(k : ℕ), by omega⟩ then -(1 / density mix y) else 0) *
          h ⟨(k : ℕ), by omega⟩) = -(1 / density mix y) * h p := by
      rw [Finset.sum_eq_single ⟨(p : ℕ), hp1⟩]
      · simp
      · intro k _ hk
        have hne : p ≠ ⟨(k : ℕ), by omega⟩ := fun heq ↦ hk (Fin.ext (congrArg Fin.val heq).symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hs_sum : (∑ i : Fin n_s,
        (velocity mix y ⟨(p : ℕ), hp1⟩ / density mix y) * h ⟨d + (i : ℕ), by omega⟩) =
        velocity mix y ⟨(p : ℕ), hp1⟩ / density mix y *
          ∑ i : Fin n_s, h ⟨d + (i : ℕ), by omega⟩ :=
      (Finset.mul_sum _ _ _).symm
    simp only [coordProj, neg_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
      FunLike.coe_sum, Finset.sum_apply, hm_sum, hs_sum, zero_mul, add_zero]
    have hzp : z ⟨(p : ℕ), by omega⟩ = stateMomentum y ⟨(p : ℕ), hp1⟩ := hz_m ⟨(p : ℕ), hp1⟩
    rw [hzp, hρz, velocity_apply]
    simp only [smul_eq_mul, Fin.eta]
    field_simp [hρ]
    ring
  · by_cases hp2 : (p : ℕ) < d + n_s
    · have hfn : (fun w : Fin (d + n_s + 1) → ℝ ↦ reorderedShiftEnergyGrad mix w p) =
          fun w : Fin (d + n_s + 1) → ℝ ↦
            (1 / 2 : ℝ) * (∑ k : Fin d, (w ⟨(k : ℕ), by omega⟩ / reorderedDensity w) ^ 2) -
              internalEnergyCoeff mix ⟨(p : ℕ) - d, by omega⟩ 0 := by
        ext w; simp [reorderedShiftEnergyGrad, hp1, hp2]
      rw [hfn]
      have hden := hasFDerivAt_reorderedDensity (d := d) (n_s := n_s) z
      have hterm : ∀ k : Fin d, HasFDerivAt
          (fun w : Fin (d + n_s + 1) → ℝ ↦ (w ⟨(k : ℕ), by omega⟩ / reorderedDensity w) ^ 2)
          ((2 * (z ⟨(k : ℕ), by omega⟩ / reorderedDensity z)) •
            ((reorderedDensity z)⁻¹ • coordProj (d + n_s + 1) ⟨(k : ℕ), by omega⟩ -
              (z ⟨(k : ℕ), by omega⟩ / reorderedDensity z ^ 2) •
                ∑ i : Fin n_s, coordProj (d + n_s + 1) ⟨d + (i : ℕ), by omega⟩)) z := fun k ↦ by
        have hnum := (coordProj (d + n_s + 1) ⟨(k : ℕ), by omega⟩).hasFDerivAt (x := z)
        have hq := hasFDerivAt_div_real hnum hden hρzne
        have hsq : (fun w : Fin (d + n_s + 1) → ℝ ↦
              (w ⟨(k : ℕ), by omega⟩ / reorderedDensity w) ^ 2) =
            fun w ↦
              (coordProj (d + n_s + 1) ⟨(k : ℕ), by omega⟩ w / reorderedDensity w) *
                (coordProj (d + n_s + 1) ⟨(k : ℕ), by omega⟩ w / reorderedDensity w) := by
          ext w; simp [coordProj, pow_two]
        rw [hsq]
        convert hq.mul hq using 1
        ext h
        simp only [coordProj, add_apply, smul_apply, sub_apply, FunLike.coe_sum,
          ContinuousLinearMap.proj_apply, Finset.sum_apply, smul_eq_mul]
        ring
      have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k).const_mul (1 / 2 : ℝ)
      convert hsum.sub_const _ using 1
      ext h
      rw [dotLinearMap_apply, hsplit]
      have hrow_m : ∀ k : Fin d,
          shiftedInternalEnergyHessian mix y p ⟨(k : ℕ), by omega⟩ =
            velocity mix y k / density mix y := fun k ↦ by
        simp [shiftedInternalEnergyHessian, hp1, hp2]
      have hrow_s : ∀ i : Fin n_s,
          shiftedInternalEnergyHessian mix y p ⟨d + (i : ℕ), by omega⟩ =
            -(∑ k : Fin d, velocity mix y k ^ 2) / density mix y := fun i ↦ by
        have h1 : ¬ d + (i : ℕ) < d := by omega
        have h2 : d + (i : ℕ) < d + n_s := by omega
        simp [shiftedInternalEnergyHessian, hp1, hp2, h1, h2]
      have hrow_e : shiftedInternalEnergyHessian mix y p ⟨d + n_s, by omega⟩ = 0 := by
        have h1 : ¬ d + n_s < d := by omega
        simp [shiftedInternalEnergyHessian, hp1, hp2, h1]
      simp_rw [hrow_m, hrow_s, hrow_e]
      simp only [coordProj, FunLike.coe_smul, FunLike.coe_sum,
        smul_apply, sub_apply, ContinuousLinearMap.proj_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, hρz, hz_m]
      rw [Finset.mul_sum]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hs1 : (∑ k : Fin d, (1 / 2 : ℝ) * (2 * (stateMomentum y k / density mix y) *
          ((density mix y)⁻¹ * h ⟨(k : ℕ), by omega⟩))) =
          ∑ k : Fin d, velocity mix y k / density mix y * h ⟨(k : ℕ), by omega⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [velocity_apply]
        field_simp [hρ]
      have hs2 : (∑ k : Fin d, (1 / 2 : ℝ) * (2 * (stateMomentum y k / density mix y) *
          (stateMomentum y k / density mix y ^ 2 * ∑ i : Fin n_s, h ⟨d + (i : ℕ), by omega⟩))) =
          (∑ k : Fin d, velocity mix y k ^ 2) / density mix y *
            ∑ i : Fin n_s, h ⟨d + (i : ℕ), by omega⟩ := by
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [velocity_apply]
        field_simp [hρ]
      rw [hs1, hs2, ← Finset.mul_sum]
      ring
    · have hfn : (fun w ↦ reorderedShiftEnergyGrad mix w p) = fun _ ↦ 1 := by
        ext w; simp [reorderedShiftEnergyGrad, hp1, hp2]
      rw [hfn]
      convert hasFDerivAt_const (1 : ℝ) z using 1
      ext h
      rw [dotLinearMap_apply]
      have hrow0 : ∀ q : Fin (d + n_s + 1), shiftedInternalEnergyHessian mix y p q = 0 := fun q ↦ by
        simp [shiftedInternalEnergyHessian, hp1, hp2]
      simp [hrow0]

/-! ### 3. Quadratic Form and Principal Minors of $\mathcal{H}$ -/

/-- Exact quadratic form of $\mathcal{H} = d^2(\rho u^*)/dz^2$:
$w^T \mathcal{H} w = -\frac{1}{\rho} \sum_{k=1}^d (w_k - v_k \sum_{i=1}^{n_s} w_{d+i})^2$. -/
theorem shiftedInternalEnergyHessian_quadForm
    (y : State d n_s) (w : Fin (d + n_s + 1) → ℝ) :
    (∑ p : Fin (d + n_s + 1), ∑ q : Fin (d + n_s + 1),
      w p * shiftedInternalEnergyHessian mix y p q * w q) =
      -(1 / density mix y) * ∑ k : Fin d,
        (w ⟨(k : ℕ), by omega⟩ -
          velocity mix y k * ∑ i : Fin n_s, w ⟨d + (i : ℕ), by omega⟩) ^ 2 := by
  set ρ := density mix y
  set S := ∑ i : Fin n_s, w ⟨d + (i : ℕ), by omega⟩
  have hsplit : ∀ f : Fin (d + n_s + 1) → ℝ,
      (∑ p : Fin (d + n_s + 1), f p) =
        (∑ k : Fin d, f ⟨(k : ℕ), by omega⟩) +
          ((∑ i : Fin n_s, f ⟨d + (i : ℕ), by omega⟩) + f ⟨d + n_s, by omega⟩) := by
    intro f
    rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one, add_assoc]
    rfl
  rw [hsplit]
  simp_rw [hsplit]
  have h_mm : ∀ k m : Fin d,
      shiftedInternalEnergyHessian mix y ⟨(k : ℕ), by omega⟩ ⟨(m : ℕ), by omega⟩ =
        if k = m then -(1 / ρ) else 0 := fun k m ↦ by
    have hk : ((⟨(k : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := k.2
    have hm : ((⟨(m : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := m.2
    dsimp only [ρ]
    simp only [shiftedInternalEnergyHessian, hk, hm, ↓reduceDIte, Fin.ext_iff]
  have h_ms : ∀ (k : Fin d) (i : Fin n_s),
      shiftedInternalEnergyHessian mix y ⟨(k : ℕ), by omega⟩ ⟨d + (i : ℕ), by omega⟩ =
        velocity mix y k / ρ := fun k i ↦ by
    have hk : ((⟨(k : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := k.2
    have hi1 : ¬ ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
    have hi2 : ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
    have hk' : (⟨(k : ℕ), hk⟩ : Fin d) = k := rfl
    dsimp only [ρ]
    simp only [shiftedInternalEnergyHessian, hk, hi1, hi2, ↓reduceDIte, ↓reduceIte, hk']
  have h_sm : ∀ (i : Fin n_s) (k : Fin d),
      shiftedInternalEnergyHessian mix y ⟨d + (i : ℕ), by omega⟩ ⟨(k : ℕ), by omega⟩ =
        velocity mix y k / ρ := fun i k ↦ by
    have hi1 : ¬ ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
    have hi2 : ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
    have hk : ((⟨(k : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := k.2
    have hk' : (⟨(k : ℕ), hk⟩ : Fin d) = k := rfl
    dsimp only [ρ]
    simp only [shiftedInternalEnergyHessian, hi1, hi2, hk, ↓reduceDIte, ↓reduceIte, hk']
  have h_ss : ∀ i j : Fin n_s,
      shiftedInternalEnergyHessian mix y ⟨d + (i : ℕ), by omega⟩ ⟨d + (j : ℕ), by omega⟩ =
        -(∑ k : Fin d, velocity mix y k ^ 2) / ρ := fun i j ↦ by
    have hi1 : ¬ ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
    have hi2 : ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
    have hj1 : ¬ ((⟨d + (j : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
    have hj2 : ((⟨d + (j : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
    dsimp only [ρ]
    simp only [shiftedInternalEnergyHessian, hi1, hi2, hj1, hj2, ↓reduceDIte, ↓reduceIte]
  have h_ep : ∀ p : Fin (d + n_s + 1),
      shiftedInternalEnergyHessian mix y ⟨d + n_s, by omega⟩ p = 0 := fun p ↦ by
    have hp1 : ¬ ((⟨d + n_s, by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
    have hp2 : ¬ ((⟨d + n_s, by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
    simp only [shiftedInternalEnergyHessian, hp1, hp2, ↓reduceDIte, ↓reduceIte]
  have h_pe : ∀ p : Fin (d + n_s + 1),
      shiftedInternalEnergyHessian mix y p ⟨d + n_s, by omega⟩ = 0 := fun p ↦ by
    have hsym := (shiftedInternalEnergyHessian_symm mix y).apply ⟨d + n_s, by omega⟩ p
    exact hsym.trans (h_ep p)
  simp_rw [h_mm, h_ms, h_sm, h_ss, h_ep, h_pe, mul_zero, zero_mul, add_zero, Finset.sum_const_zero,
    add_zero]
  have hdiag : (∑ k : Fin d, ∑ m : Fin d,
      w ⟨(k : ℕ), by omega⟩ * (if k = m then -(1 / ρ) else 0) * w ⟨(m : ℕ), by omega⟩) =
      -(1 / ρ) * ∑ k : Fin d, w ⟨(k : ℕ), by omega⟩ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hcross1 : (∑ k : Fin d, ∑ i : Fin n_s,
      w ⟨(k : ℕ), by omega⟩ * (velocity mix y k / ρ) * w ⟨d + (i : ℕ), by omega⟩) =
      (1 / ρ) * ∑ k : Fin d, w ⟨(k : ℕ), by omega⟩ * velocity mix y k * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcross2 : (∑ i : Fin n_s, ∑ k : Fin d,
      w ⟨d + (i : ℕ), by omega⟩ * (velocity mix y k / ρ) * w ⟨(k : ℕ), by omega⟩) =
      (1 / ρ) * ∑ k : Fin d, w ⟨(k : ℕ), by omega⟩ * velocity mix y k * S := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [S]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hspec : (∑ i : Fin n_s, ∑ j : Fin n_s,
      w ⟨d + (i : ℕ), by omega⟩ * (-(∑ k : Fin d, velocity mix y k ^ 2) / ρ) *
        w ⟨d + (j : ℕ), by omega⟩) =
      -(1 / ρ) * ∑ k : Fin d, velocity mix y k ^ 2 * S ^ 2 := by
    have h1 : (∑ i : Fin n_s, ∑ j : Fin n_s,
        w ⟨d + (i : ℕ), by omega⟩ * (-(∑ k : Fin d, velocity mix y k ^ 2) / ρ) *
          w ⟨d + (j : ℕ), by omega⟩) =
        (-(∑ k : Fin d, velocity mix y k ^ 2) / ρ) * S ^ 2 := by
      dsimp only [S]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, neg_div, neg_mul, neg_mul]
    congr 1
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hmid : (∑ k : Fin d, 2 * w ⟨(k : ℕ), by omega⟩ * (velocity mix y k * S)) =
      2 * ∑ k : Fin d, w ⟨(k : ℕ), by omega⟩ * velocity mix y k * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [Finset.sum_add_distrib]
  rw [hdiag, hcross1, hcross2, hspec]
  simp only [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  dsimp only [S] at hmid ⊢
  rw [hmid]
  ring

/-- Negative semidefiniteness of $\mathcal{H} = d^2(\rho u^*)/dz^2$ for $\rho > 0$. -/
theorem shiftedInternalEnergyHessian_quadForm_nonpos
    {y : State d n_s} (hρ : 0 < density mix y) (w : Fin (d + n_s + 1) → ℝ) :
    (∑ p : Fin (d + n_s + 1), ∑ q : Fin (d + n_s + 1),
      w p * shiftedInternalEnergyHessian mix y p q * w q) ≤ 0 := by
  rw [shiftedInternalEnergyHessian_quadForm]
  have h1 : 0 ≤ 1 / density mix y := div_nonneg zero_le_one hρ.le
  have h2 : 0 ≤ ∑ k : Fin d,
      (w ⟨(k : ℕ), by omega⟩ -
        velocity mix y k * ∑ i : Fin n_s, w ⟨d + (i : ℕ), by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  nlinarith

end ShiftedInternalEnergyConcavity

end Papers.arxiv_2211_16254
