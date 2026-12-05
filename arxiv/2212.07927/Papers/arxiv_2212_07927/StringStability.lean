/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshuai Wu, Meng Zhang, Dimos V.
   Dimarogonas, "On Disturbance Propagation in Vehicular Platoons with Different Communication
   Ranges", arXiv:2212.07927 (v1), https://arxiv.org/abs/2212.07927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07927.PlatoonDynamics

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# `L^∞` String Stability via Heterogeneous Nearest-Neighbor Control

Formalizes Section 5 of Wu, Zhang, and Dimarogonas (`arXiv:2212.07927v1`):

1. **Definition 1 (, `\eqref{eq:defxi}`--`\eqref{eq:defstr}`)**: lumped error
   state `ξ = [(x - e)ᵀ, v₁ - v₀, ..., vₙ - v₀]ᵀ` (`lumpedError`), class-`K` predicate
   (`IsClassK`), and platoon-length-independent `L^∞` string stability for Carathéodory
   trajectories with essentially bounded measurable disturbances (`IsLInftyStringStable`).
2. **Closed-loop cascade (`\eqref{eq:placonv0}`, `\eqref{eq:redu1}`--`\eqref{eq:bola1}`)**:
   `controlAccelV0`, reduced slow vector field `fVec1`, and differential reformulation
   `heterogeneous_closedLoop_reformulation` showing `x' = f₁(x) + G z` and
   `ε z' = -diag(k̄_i) z + ε w`.
3. **Theorem 4 (, `platoon.tex:L889-898`)**: under heterogeneous spacing-gain
   monotonicity `∂d_1/∂x_1 + ∂d_1/∂x_2 ≥ η` and
   `∂d_i/∂x_i + ∂d_i/∂x_{i+1} ≤ ∂d_{i+1}/∂x_{i+1} + ∂d_{i+1}/∂x_{i+2} - η`, proves
   `μ_∞(∂f₁/∂x(x)) ≤ -η` (`lpLogNorm_top_jacobianF1_le`) and the sound fixed-`n` `L^∞` ISS bound
   (`linfty_iss_bound_of_heterogeneous_protocol`) with gains `α₁(s) = (1 + 2(1 + 2c)/η) s` and
   `α₂(s) = (2 / (η k₀)) s`. Also proves the Case-2 obstruction
   (`heterogeneousContractiveFormation_n_mul_le`, `not_forall_isHeterogeneousContractiveFormation`)
   showing `n * η ≤ c`, and standing-hypothesis non-vacuity for every fixed `n ≥ 1`
   (`isHeterogeneousContractiveFormation_nonvacuous`).
4. **Remark 7 (`platoon.tex:L937-952`)**: linear heterogeneous formation witness satisfying
   `\eqref{eq:cntjx1}`.

## Main declarations

* `lumpedError`, `IsClassK`, `IsLInftyStringStable`: Definition 1.
* `controlAccelV0`, `fVec1`, `jacobianF1`, `heterogeneous_closedLoop_reformulation`: control law
  `\eqref{eq:placonv0}` and cascade dynamics `\eqref{eq:redu1}`--`\eqref{eq:bola1}`.
* `IsHeterogeneousContractiveFormation`, `lpLogNorm_top_jacobianF1_le`: Theorem 4 slow-layer
  contraction bound.
* `heterogeneousContractiveFormation_n_mul_le`,
  `not_forall_isHeterogeneousContractiveFormation`: Case-2 refutation showing `(n : ℝ) * η ≤ c`
  and non-existence of uniform `(η, c)` across all `n ≥ 1`.
* `isHeterogeneousContractiveFormation_nonvacuous`: fixed-`n` standing-hypothesis witness.
* `linfty_iss_bound_of_heterogeneous_protocol`: sound fixed-`n` `L^∞` ISS bound for Carathéodory
  trajectories.
* `linearHeterogeneousMap`, `linearHeterogeneous_isHeterogeneousContractiveFormation`: Remark 7.

## Source correspondence

* `platoon.tex`, Section 5:
  - : `controlAccelV0`.
  - , , : `lumpedError`, `IsClassK`,
    `IsLInftyStringStable`.
  - , : `fVec1`, `heterogeneous_closedLoop_reformulation`.
  - Theorem 4 (, `platoon.tex:L889-898`):
    `IsHeterogeneousContractiveFormation`, `lpLogNorm_top_jacobianF1_le`,
    `heterogeneousContractiveFormation_n_mul_le`,
    `not_forall_isHeterogeneousContractiveFormation`,
    `isHeterogeneousContractiveFormation_nonvacuous`,
    `linfty_iss_bound_of_heterogeneous_protocol`.
  - Remark 7 (`platoon.tex:L937-952`): `linearHeterogeneousMap`,
    `linearHeterogeneous_isHeterogeneousContractiveFormation`.
-/

public section

open Filter Finset Matrix MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2212_07927

section Definition1StringStability

/-- Lumped error state `ξ = [(x - e)ᵀ, v₁ - v₀, ..., vₙ - v₀]ᵀ` (`\eqref{eq:defxi}`). -/
@[expose] def lumpedError {n : ℕ} (e : Fin n → ℝ) (v₀ : ℝ) (x v : Fin n → ℝ) :
    Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i ↦ x i - e i) (fun i ↦ v i - v₀)

theorem norm_top_lumpedError_eq_max {n : ℕ} (e : Fin n → ℝ) (v₀ : ℝ) (x v : Fin n → ℝ) :
    ‖WithLp.toLp ⊤ (lumpedError e v₀ x v)‖ =
      max ‖WithLp.toLp ⊤ (x - e)‖ ‖WithLp.toLp ⊤ (fun i ↦ v i - v₀)‖ := by
  simp only [PiLp.norm_toLp]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))]
    rintro (i | i)
    · have hle : ‖(x - e) i‖ ≤ ‖x - e‖ := norm_le_pi_norm (x - e) i
      simpa [lumpedError] using hle.trans (le_max_left _ _)
    · have hle : ‖(fun j ↦ v j - v₀) i‖ ≤ ‖fun j ↦ v j - v₀‖ :=
        norm_le_pi_norm (fun j ↦ v j - v₀) i
      simpa [lumpedError] using hle.trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      simpa [lumpedError] using norm_le_pi_norm (lumpedError e v₀ x v) (Sum.inl i)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      simpa [lumpedError] using norm_le_pi_norm (lumpedError e v₀ x v) (Sum.inr i)

/-- Class-`K` function predicate on `ℝ_{\ge 0}`: `α 0 = 0`, continuous on `Ici 0`, and strictly
increasing on `Ici 0`. -/
@[expose] def IsClassK (α : ℝ → ℝ) : Prop :=
  α 0 = 0 ∧ ContinuousOn α (Ici 0) ∧ StrictMonoOn α (Ici 0)

/-- **Definition 1 (, `\eqref{eq:defstr}`)**: a parameterized platoon family
`(e_n, accel_n)` is `L^∞` string stable if there exist platoon-length-independent class-`K`
functions `α₁, α₂` such that for every `n ≥ 1`, every Carathéodory trajectory
`(p₀, v₀, a₀, p, v, θ, m)` with essentially bounded measurable disturbance
`w_i(t) = θ_i(t)/m_i(t) - a₀(t)`, and every `t ≥ 0` and `i : Fin n`,
`|x_i(t) - e_i| ≤ α₁(|ξ(0)|_∞) + α₂(‖w_{[0, t]}‖_{L^∞})`. -/
@[expose] def IsLInftyStringStable
    (e : (n : ℕ) → [NeZero n] → Fin n → ℝ)
    (accel : (n : ℕ) → [NeZero n] → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∃ α₁ α₂ : ℝ → ℝ, IsClassK α₁ ∧ IsClassK α₂ ∧
    ∀ (n : ℕ) [NeZero n]
      {p₀ v₀ a₀ : ℝ → ℝ} {p v θ m : Fin n → ℝ → ℝ},
      ContinuousOn p₀ (Ici 0) →
      ContinuousOn v₀ (Ici 0) →
      (∀ i : Fin n, ContinuousOn (p i) (Ici 0)) →
      (∀ i : Fin n, ContinuousOn (v i) (Ici 0)) →
      (∀ t ≥ 0, IntegrableOn a₀ (Icc 0 t)) →
      (∀ t ≥ 0, ∀ i : Fin n, IntegrableOn (fun s ↦ θ i s / m i s) (Icc 0 t)) →
      (∀ t ≥ 0, ∀ i : Fin n, IntegrableOn
        (fun s ↦ accel n (v₀ s) (fun j ↦ spacing p₀ p j s) (fun j ↦ v j s) i +
          θ i s / m i s) (Icc 0 t)) →
      (∀ t ≥ 0, p₀ t = p₀ 0 + ∫ s in (0 : ℝ)..t, v₀ s) →
      (∀ t ≥ 0, v₀ t = v₀ 0 + ∫ s in (0 : ℝ)..t, a₀ s) →
      (∀ t ≥ 0, ∀ i : Fin n, p i t = p i 0 + ∫ s in (0 : ℝ)..t, v i s) →
      (∀ t ≥ 0, ∀ i : Fin n, v i t = v i 0 + ∫ s in (0 : ℝ)..t,
        (accel n (v₀ s) (fun j ↦ spacing p₀ p j s) (fun j ↦ v j s) i +
          θ i s / m i s)) →
      AEStronglyMeasurable (fun s j ↦ θ j s / m j s - a₀ s) (volume.restrict (Ici 0)) →
      eLpNorm (fun s ↦ WithLp.toLp ⊤ (fun j ↦ θ j s / m j s - a₀ s))
        ⊤ (volume.restrict (Ici 0)) < ⊤ →
      ∀ (t : ℝ), 0 ≤ t → ∀ (i : Fin n),
        |spacing p₀ p i t - e n i| ≤
          α₁ ‖WithLp.toLp ⊤ (lumpedError (e n) (v₀ 0)
            (fun j ↦ spacing p₀ p j 0) (fun j ↦ v j 0))‖ +
          α₂ (signalEssSupNormOn (Icc 0 t)
            (fun s ↦ WithLp.toLp ⊤ (fun j ↦ θ j s / m j s - a₀ s)))

end Definition1StringStability

section HeterogeneousCascade

/-- Nearest-neighbor velocity-broadcast control law (`\eqref{eq:placonv0}`):
`u_i / m_i = -k_i (v_i - d_i - v_0) + (∂d_i/∂x_i)(v_{i-1} - v_i)`
`+ (∂d_i/∂x_{i+1})(v_i - v_{i+1})`. -/
@[expose] noncomputable def controlAccelV0 {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (k : Fin n → ℝ)
    (v₀ : ℝ) (x v : Fin n → ℝ) (i : Fin n) : ℝ :=
  -k i * (v i - dEval d x i - v₀) +
    dPartial₁ d i (x i) (nextCoord x i) * (extVel v₀ v (i.1 : ℤ) - v i) +
    dPartial₂ d i (x i) (nextCoord x i) * (v i - extVel v₀ v (i.1 + 2 : ℤ))

/-- Reduced slow vector field `f₁(x)` in `\eqref{eq:redu1}`:
`(f₁(x))_0 = -d₁(x₁, x₂)` and `(f₁(x))_i = d_{i-1}(x_{i-1}, x_i) - d_i(x_i, x_{i+1})`. -/
@[expose] def fVec1 {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (if h : 0 < i.1 then dEval d x ⟨i.1 - 1, by omega⟩ else 0) - dEval d x i

/-- Jacobian matrix `J₁(x) = ∂f₁/∂x(x)` of `fVec1 d`. -/
@[expose] noncomputable def jacobianF1 {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      (if h : 0 < i.1 then
        dPartial₂ d ⟨i.1 - 1, by omega⟩ (x ⟨i.1 - 1, by omega⟩) (nextCoord x ⟨i.1 - 1, by omega⟩)
       else 0) - dPartial₁ d i (x i) (nextCoord x i)
    else if i.1 = j.1 + 1 then
      dPartial₁ d j (x j) (nextCoord x j)
    else if j.1 = i.1 + 1 then
      -dPartial₂ d i (x i) (nextCoord x i)
    else 0

private lemma matG_mulVec_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    (matG n *ᵥ y) i = -y i + (if h : 0 < i.1 then y ⟨i.1 - 1, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, matG_apply]
  by_cases hi0 : i.1 = 0
  · have hnot : ¬0 < i.1 := by omega
    simp only [hnot, ↓reduceDIte, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        (if i = j then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) * y j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hval : i.1 ≠ j.1 + 1 := by omega
      simp [hne.symm, hval]
    rw [hrest, add_zero, neg_one_mul]
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    simp only [hipos, ↓reduceDIte]
    let ipred : Fin n := ⟨i.1 - 1, by omega⟩
    have hne : i ≠ ipred := fun h ↦ by have := congrArg Fin.val h; dsimp [ipred] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ipred⟩)]
    have h1 : (if i = i then (-1 : ℝ) else if i.1 = i.1 + 1 then 1 else 0) = -1 := by simp
    have h2 : (if i = ipred then (-1 : ℝ) else if i.1 = ipred.1 + 1 then 1 else 0) = 1 := by
      have hval : i.1 = ipred.1 + 1 := by dsimp [ipred]; omega
      simp [hne, hval]
    rw [h1, h2]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase ipred,
        (if i = j then (-1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) * y j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ ipred := (Finset.mem_erase.mp hj).1
      have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hval : i.1 ≠ j.1 + 1 := fun hv ↦ hj1 (Fin.ext (by dsimp [ipred]; omega))
      simp [hj2.symm, hval]
    rw [hrest, add_zero]
    ring

private lemma matG_mulVec_hMap {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (matG n *ᵥ hMap d x) i = -(if h : 0 < i.1 then dEval d x ⟨i.1 - 1, by omega⟩ else 0) := by
  rw [matG_mulVec_apply]
  by_cases hi0 : i.1 = 0
  · have hnot : ¬0 < i.1 := by omega
    simp only [hnot, ↓reduceDIte, add_zero, neg_zero]
    rw [hMap_def]
    refine neg_eq_zero.mpr (Finset.sum_eq_zero fun l hl ↦ ?_)
    have hli : l.1 < i.1 := (Finset.mem_filter.mp hl).2
    omega
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    simp only [hipos, ↓reduceDIte, hMap_def]
    let ipred : Fin n := ⟨i.1 - 1, by omega⟩
    have hmem : ipred ∈ Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [ipred]; omega⟩
    have herase : (Finset.univ.filter (fun l : Fin n ↦ l.1 < i.1)).erase ipred =
        Finset.univ.filter (fun l : Fin n ↦ l.1 < ipred.1) := by
      ext l; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne', hlt⟩
        have : l.1 ≠ ipred.1 := fun hv ↦ hne' (Fin.ext hv)
        dsimp [ipred] at this ⊢; omega
      · intro hlt
        refine ⟨fun heq ↦ by rw [heq] at hlt; omega, ?_⟩
        dsimp [ipred] at hlt; omega
    rw [← Finset.add_sum_erase _ _ hmem, herase]
    ring

private lemma fVec1_eq_fVec_sub_matG_mulVec_hMap {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (x : Fin n → ℝ) :
    fVec1 d x = fVec d x - matG n *ᵥ hMap d x := by
  ext i
  simp only [fVec1, Pi.sub_apply, fVec_def]
  rw [matG_mulVec_hMap]
  ring

/-- **Closed-loop cascade reformulation (`\eqref{eq:redu1}`--`\eqref{eq:bola1}`)**:
under control protocol `\eqref{eq:placonv0}`, `x'(t) = f₁(x(t)) + G *ᵥ z(t)` and
`ε z'(t) = -diag(k̄_i) z(t) + ε w(t)`. -/
theorem heterogeneous_closedLoop_reformulation {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η₁ c : ℝ}
    (hd : IsContractiveFormation d e η₁ c)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {p₀ v₀ a₀ : ℝ → ℝ} {p v θ m : Fin n → ℝ → ℝ}
    {t : ℝ}
    (hp₀ : HasDerivAt p₀ (v₀ t) t)
    (hv₀ : HasDerivAt v₀ (a₀ t) t)
    (hp : ∀ i : Fin n, HasDerivAt (p i) (v i t) t)
    (hv : ∀ i : Fin n, HasDerivAt (v i)
      (controlAccelV0 d k (v₀ t) (fun j ↦ spacing p₀ p j t) (fun j ↦ v j t) i +
        θ i t / m i t) t) :
    let x : ℝ → Fin n → ℝ := fun s i ↦ spacing p₀ p i s
    let z : ℝ → Fin n → ℝ := fun s i ↦ zCoord d (v₀ s) (x s) (fun j ↦ v j s) i
    let w : Fin n → ℝ := fun i ↦ θ i t / m i t - a₀ t
    HasDerivAt x (fVec1 d (x t) + matG n *ᵥ z t) t ∧
      HasDerivAt (fun s ↦ epsOf k • z s)
        (-(Matrix.diagonal (kBar k) *ᵥ z t) + epsOf k • w) t := by
  intro x z w
  have hx_coord : ∀ i : Fin n, HasDerivAt (fun s ↦ x s i)
      (extVel (v₀ t) (fun j ↦ v j t) (i.1 : ℤ) - v i t) t := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hfun : (fun s ↦ x s i) = fun s ↦ p₀ s - p i s := by
        ext s; simp only [x, spacing_def, hi0, ↓reduceIte]
      rw [hfun, extVel_def, dite_eq_right (by omega)]
      exact hp₀.sub (hp i)
    · have hfun : (fun s ↦ x s i) = fun s ↦ p ⟨i.1 - 1, by omega⟩ s - p i s := by
        ext s; simp only [x, spacing_def, hi0, ↓reduceIte]
      rw [hfun, extVel_def]
      have h1 : 0 < (i.1 : ℤ) := by omega
      have h2 : ((i.1 : ℤ)).toNat ≤ n := by have := i.isLt; simp
      rw [dite_eq_left ⟨h1, h2⟩]
      have hidx : (⟨((i.1 : ℤ)).toNat - 1, by omega⟩ : Fin n) = ⟨i.1 - 1, by omega⟩ := by
        ext; simp
      rw [hidx]
      exact (hp ⟨i.1 - 1, by omega⟩).sub (hp i)
  have hx_deriv : HasDerivAt x (fun i ↦ extVel (v₀ t) (fun j ↦ v j t) (i.1 : ℤ) - v i t) t := by
    simpa using (hasFDerivAt_pi.mpr fun i ↦ (hx_coord i).hasFDerivAt).hasDerivAt
  have hx_rhs : (fun i ↦ extVel (v₀ t) (fun j ↦ v j t) (i.1 : ℤ) - v i t) =
      fVec1 d (x t) + matG n *ᵥ z t := by
    ext i
    rw [Pi.add_apply, matG_mulVec_apply]
    simp only [fVec1, dEval_def, z, zCoord_def, desiredVel_def]
    by_cases hi0 : i.1 = 0
    · have hnot : ¬0 < i.1 := by omega
      simp only [hnot, ↓reduceDIte]
      rw [extVel_def, dite_eq_right (by omega)]
      ring
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      simp only [hipos, ↓reduceDIte]
      let ipred : Fin n := ⟨i.1 - 1, by omega⟩
      rw [extVel_def]
      have h1' : 0 < (i.1 : ℤ) := by omega
      have h2' : ((i.1 : ℤ)).toNat ≤ n := by have := i.isLt; simp
      rw [dite_eq_left ⟨h1', h2'⟩]
      have hipred_eq : (⟨((i.1 : ℤ)).toNat - 1, by omega⟩ : Fin n) = ipred := by ext; simp [ipred]
      rw [hipred_eq]
      ring
  rw [hx_rhs] at hx_deriv
  refine ⟨hx_deriv, ?_⟩
  have hdEval_deriv : ∀ i : Fin n, HasDerivAt (fun s ↦ dEval d (x s) i)
      (dPartial₁ d i (x t i) (nextCoord (x t) i) *
          (extVel (v₀ t) (fun j ↦ v j t) (i.1 : ℤ) - v i t) +
        dPartial₂ d i (x t i) (nextCoord (x t) i) *
          (v i t - extVel (v₀ t) (fun j ↦ v j t) (i.1 + 2 : ℤ))) t := by
    intro i
    have hdiff : HasFDerivAt (fun u : Fin n → ℝ ↦ dEval d u i)
        ((dPartial₁ d i (x t i) (nextCoord (x t) i)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) +
          (dPartial₂ d i (x t i) (nextCoord (x t) i)) •
            (if h : i.1 + 1 < n then
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨i.1 + 1, h⟩)
             else 0)) (x t) := by
      have h1 : HasFDerivAt (fun u : Fin n → ℝ ↦ u i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) (x t) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
      have h2 : HasFDerivAt (fun u : Fin n → ℝ ↦ nextCoord u i)
          (if h : i.1 + 1 < n then
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨i.1 + 1, h⟩)
           else 0) (x t) := by
        by_cases h : i.1 + 1 < n
        · have hfun : (fun u : Fin n → ℝ ↦ nextCoord u i) = fun u ↦ u ⟨i.1 + 1, h⟩ :=
            funext fun u ↦ nextCoord_of_lt u h
          simp only [hfun, h, ↓reduceDIte]
          exact (ContinuousLinearMap.proj
            (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨i.1 + 1, h⟩).hasFDerivAt
        · have hfun : (fun u : Fin n → ℝ ↦ nextCoord u i) = fun _ ↦ (0 : ℝ) :=
            funext fun u ↦ nextCoord_of_ge u h
          simp only [hfun, h, ↓reduceDIte]
          exact hasFDerivAt_const (0 : ℝ) (x t)
      have hcomp := (hd.hasFDerivAt_uncurry i (x t i) (nextCoord (x t) i)).comp (x t) (h1.prodMk h2)
      refine hcomp.congr_fderiv ?_
      ext u; simp [smul_eq_mul]
    have hcomp := hdiff.comp_hasDerivAt t hx_deriv
    refine hcomp.congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, ← hx_rhs]
    congr 1
    by_cases h : i.1 + 1 < n
    · simp only [h, ↓reduceDIte, ContinuousLinearMap.proj_apply]
      rw [extVel_def, extVel_def]
      have h1L : 0 < (((⟨i.1 + 1, h⟩ : Fin n).1 : ℤ)) := by dsimp; omega
      have h2L : (((⟨i.1 + 1, h⟩ : Fin n).1 : ℤ)).toNat ≤ n := by dsimp; simp
      have h1R : 0 < (i.1 + 2 : ℤ) := by omega
      have hcastR : ((i.1 + 2 : ℤ)).toNat = i.1 + 2 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← Nat.cast_add, Int.toNat_natCast]
      have h2R : ((i.1 + 2 : ℤ)).toNat ≤ n := by omega
      rw [dite_eq_left ⟨h1L, h2L⟩, dite_eq_left ⟨h1R, h2R⟩]
      have hidxL : (⟨(((⟨i.1 + 1, h⟩ : Fin n).1 : ℤ)).toNat - 1, by omega⟩ : Fin n) = i := by
        ext; simp
      have hidxR : (⟨((i.1 + 2 : ℤ)).toNat - 1, by omega⟩ : Fin n) = ⟨i.1 + 1, h⟩ := by
        ext; dsimp; omega
      rw [hidxL, hidxR]
    · have hlast : i.1 + 1 = n := by omega
      simp only [h, ↓reduceDIte, zero_apply, mul_zero, hd.dPartial₂_last_eq_zero hlast, zero_mul]
  have hz_deriv : HasDerivAt z (fun i ↦ -k i * z t i + w i) t := by
    have hpi : HasFDerivAt z (ContinuousLinearMap.pi fun i ↦
        (1 : ℝ →L[ℝ] ℝ).smulRight (-k i * z t i + w i)) t := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      have h1 := (hv i).sub ((hdEval_deriv i).add hv₀)
      refine (h1.congr_deriv ?_).hasFDerivAt
      dsimp only [controlAccelV0, z, w]
      simp only [zCoord_def, desiredVel_def]
      ring
    simpa using hpi.hasDerivAt
  have hsm := hz_deriv.const_smul (epsOf k)
  refine hsm.congr_deriv ?_
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Matrix.mulVec_diagonal, smul_eq_mul,
    epsOf_def, kBar_def]
  have hkmin : kMin k ≠ 0 := (kMin_pos hk).ne'
  field_simp [hkmin]

end HeterogeneousCascade

section Theorem4StringStability

/-- Heterogeneous contractive formation condition `\eqref{eq:cntjx1}` together with
`\eqref{eq:cntj1}`: in addition to `IsContractiveFormation`, the spacing sensitivity
`∂d_i/∂x_i + ∂d_i/∂x_{i+1}` satisfies `∂d_1/∂x_1 + ∂d_1/∂x_2 ≥ η` and increases by at least `η`
at each consecutive index (`\eqref{eq:cntjx1}`, `platoon.tex:L895`). -/
structure IsHeterogeneousContractiveFormation {n : ℕ} (d : Fin n → ℝ → ℝ → ℝ) (e : Fin n → ℝ)
    (η c : ℝ) : Prop extends IsContractiveFormation d e η c where
  first_sum_ge : ∀ (i : Fin n), i.1 = 0 → ∀ a b : ℝ,
    η ≤ dPartial₁ d i a b + dPartial₂ d i a b
  step_sum_ge : ∀ (i : Fin n) (hi : i.1 + 1 < n) (a b b' : ℝ),
    dPartial₁ d i a b + dPartial₂ d i a b + η ≤
      dPartial₁ d ⟨i.1 + 1, hi⟩ b b' + dPartial₂ d ⟨i.1 + 1, hi⟩ b b'

/-- `ℓ^∞` matrix logarithmic norm bound `μ_∞(J₁(x)) ≤ -η` under Condition `\eqref{eq:cntjx1}`
(Theorem 4, first step). -/
theorem lpLogNorm_top_jacobianF1_le {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η c : ℝ}
    (hd : IsHeterogeneousContractiveFormation d e η c) (x : Fin n → ℝ) :
    Matrix.lpLogNorm ⊤ (jacobianF1 d x) ≤ -η := by
  rw [Matrix.lpLogNorm_top_eq_sup']
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  by_cases hi0 : i.1 = 0
  · have hnot0 : ¬0 < i.1 := by omega
    have hdiag : jacobianF1 d x i i = -dPartial₁ d i (x i) (nextCoord x i) := by
      simp only [jacobianF1, Matrix.of_apply, ↓reduceIte, hnot0, ↓reduceDIte, zero_sub]
    by_cases hnext : i.1 + 1 < n
    · let inext : Fin n := ⟨i.1 + 1, hnext⟩
      have hne : inext ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [inext] at this; omega
      have hsum : (∑ j ∈ Finset.univ.erase i, |jacobianF1 d x i j|) =
          -dPartial₂ d i (x i) (nextCoord x i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ inext⟩)]
        have hent : |jacobianF1 d x i inext| = -dPartial₂ d i (x i) (nextCoord x i) := by
          have hv1 : i ≠ inext := hne.symm
          have hv2 : ¬i.1 = i.1 + 1 + 1 := by omega
          have hv3 : inext.1 = i.1 + 1 := rfl
          simp only [jacobianF1, Matrix.of_apply, hv1, hv3, hv2, ↓reduceIte]
          exact abs_of_pos (neg_pos.mpr (hd.partial₂_neg i hnext (x i) (nextCoord x i)))
        have hrest : ∑ j ∈ (Finset.univ.erase i).erase inext, |jacobianF1 d x i j| = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj1 : j ≠ inext := (Finset.mem_erase.mp hj).1
          have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hv1 : i.1 ≠ j.1 + 1 := by omega
          have hv2 : j.1 ≠ i.1 + 1 := fun hv ↦ hj1 (Fin.ext hv)
          simp [jacobianF1, Matrix.of_apply, hj2.symm, hv1, hv2]
        rw [hent, hrest, add_zero]
      have hfirst := hd.first_sum_ge i hi0 (x i) (nextCoord x i)
      linarith
    · have hsum : (∑ j ∈ Finset.univ.erase i, |jacobianF1 d x i j|) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hv1 : i.1 ≠ j.1 + 1 := by omega
        have hv2 : j.1 ≠ i.1 + 1 := by omega
        simp [jacobianF1, Matrix.of_apply, hne.symm, hv1, hv2]
      have hfirst := hd.first_sum_ge i hi0 (x i) (nextCoord x i)
      have hlast : i.1 + 1 = n := by omega
      have hp2_zero :=
        hd.toIsContractiveFormation.dPartial₂_last_eq_zero hlast (x i) (nextCoord x i)
      linarith
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    let ipred : Fin n := ⟨i.1 - 1, by omega⟩
    have hpred_ne : ipred ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [ipred] at this; omega
    have hipred_lt : ipred.1 + 1 < n := by dsimp [ipred]; omega
    have hipred_succ : (⟨ipred.1 + 1, hipred_lt⟩ : Fin n) = i := by
      ext; dsimp [ipred]; omega
    have hnext_pred : nextCoord x ipred = x i := by
      rw [nextCoord_of_lt x hipred_lt, hipred_succ]
    have hdiag : jacobianF1 d x i i =
        dPartial₂ d ipred (x ipred) (x i) - dPartial₁ d i (x i) (nextCoord x i) := by
      simp only [jacobianF1, Matrix.of_apply, ↓reduceIte, hipos, ↓reduceDIte, ipred]
      rw [hnext_pred]
    by_cases hnext : i.1 + 1 < n
    · let inext : Fin n := ⟨i.1 + 1, hnext⟩
      have hnext_ne : inext ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp [inext] at this; omega
      have hnext_ne_pred : inext ≠ ipred := fun h ↦ by
        have := congrArg Fin.val h; dsimp [inext, ipred] at this; omega
      have hsum : (∑ j ∈ Finset.univ.erase i, |jacobianF1 d x i j|) =
          dPartial₁ d ipred (x ipred) (x i) - dPartial₂ d i (x i) (nextCoord x i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpred_ne, Finset.mem_univ ipred⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨hnext_ne_pred, Finset.mem_erase.mpr ⟨hnext_ne, Finset.mem_univ inext⟩⟩)]
        have hent1 :
            |jacobianF1 d x i ipred| = dPartial₁ d ipred (x ipred) (nextCoord x ipred) := by
          have hv1 : i ≠ ipred := hpred_ne.symm
          have hv2 : i.1 = ipred.1 + 1 := by dsimp [ipred]; omega
          simp only [jacobianF1, Matrix.of_apply, hv1, hv2, ↓reduceIte]
          exact abs_of_pos (hd.partial₁_pos ipred (x ipred) (nextCoord x ipred))
        have hent2 : |jacobianF1 d x i inext| = -dPartial₂ d i (x i) (nextCoord x i) := by
          have hv1 : i ≠ inext := hnext_ne.symm
          have hv2 : ¬i.1 = i.1 + 1 + 1 := by omega
          have hv3 : inext.1 = i.1 + 1 := rfl
          simp only [jacobianF1, Matrix.of_apply, hv1, hv3, hv2, ↓reduceIte]
          exact abs_of_pos (neg_pos.mpr (hd.partial₂_neg i hnext (x i) (nextCoord x i)))
        have hrest : ∑ j ∈ ((Finset.univ.erase i).erase ipred).erase inext,
            |jacobianF1 d x i j| = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj1 : j ≠ inext := (Finset.mem_erase.mp hj).1
          have hj2 : j ≠ ipred := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj3 : j ≠ i :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
          have hv1 : i.1 ≠ j.1 + 1 := fun hv ↦ hj2 (Fin.ext (by dsimp [ipred]; omega))
          have hv2 : j.1 ≠ i.1 + 1 := fun hv ↦ hj1 (Fin.ext hv)
          simp [jacobianF1, Matrix.of_apply, hj3.symm, hv1, hv2]
        rw [hent1, hent2, hrest, add_zero, hnext_pred]
        ring
      have hstep := hd.step_sum_ge ipred hipred_lt (x ipred) (x i) (nextCoord x i)
      rw [hipred_succ] at hstep
      linarith
    · have hsum : (∑ j ∈ Finset.univ.erase i, |jacobianF1 d x i j|) =
          dPartial₁ d ipred (x ipred) (x i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpred_ne, Finset.mem_univ ipred⟩)]
        have hent1 :
            |jacobianF1 d x i ipred| = dPartial₁ d ipred (x ipred) (nextCoord x ipred) := by
          have hv1 : i ≠ ipred := hpred_ne.symm
          have hv2 : i.1 = ipred.1 + 1 := by dsimp [ipred]; omega
          simp only [jacobianF1, Matrix.of_apply, hv1, hv2, ↓reduceIte]
          exact abs_of_pos (hd.partial₁_pos ipred (x ipred) (nextCoord x ipred))
        have hrest : ∑ j ∈ (Finset.univ.erase i).erase ipred, |jacobianF1 d x i j| = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj1 : j ≠ ipred := (Finset.mem_erase.mp hj).1
          have hj2 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hv1 : i.1 ≠ j.1 + 1 := fun hv ↦ hj1 (Fin.ext (by dsimp [ipred]; omega))
          have hv2 : j.1 ≠ i.1 + 1 := by omega
          simp [jacobianF1, Matrix.of_apply, hj2.symm, hv1, hv2]
        rw [hent1, hrest, add_zero, hnext_pred]
      have hstep := hd.step_sum_ge ipred hipred_lt (x ipred) (x i) (nextCoord x i)
      rw [hipred_succ] at hstep
      have hlast : i.1 + 1 = n := by omega
      have hp2_zero :=
        hd.toIsContractiveFormation.dPartial₂_last_eq_zero hlast (x i) (nextCoord x i)
      linarith

/-- Case-2 obstruction for Theorem 4 (`\eqref{eq:cntjx1}`, `platoon.tex:L889-898`): any
`IsHeterogeneousContractiveFormation d e η c` on `Fin n` forces `(n : ℝ) * η ≤ c`. -/
theorem heterogeneousContractiveFormation_n_mul_le {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η c : ℝ}
    (hd : IsHeterogeneousContractiveFormation d e η c) :
    (n : ℝ) * η ≤ c := by
  have hstep_ind : ∀ (k : ℕ) (hk : k < n),
      ((k : ℝ) + 1) * η ≤ dPartial₁ d ⟨k, hk⟩ 0 0 + dPartial₂ d ⟨k, hk⟩ 0 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa only [Nat.cast_zero, zero_add, one_mul] using hd.first_sum_ge ⟨0, hk⟩ rfl 0 0
    | succ k ih =>
      intro hk1
      have hk : k < n := Nat.lt_of_succ_lt hk1
      have hprev := ih hk
      have hst := hd.step_sum_ge ⟨k, hk⟩ hk1 0 0 0
      push_cast
      linarith
  have hn_pos : 0 < n := NeZero.pos n
  have hn1 : n - 1 < n := Nat.sub_lt hn_pos zero_lt_one
  have hlast_sum := hstep_ind (n - 1) hn1
  have hp2_zero := hd.toIsContractiveFormation.dPartial₂_last_eq_zero (i := ⟨n - 1, hn1⟩)
    (by dsimp; omega) 0 0
  have hp1_le : dPartial₁ d ⟨n - 1, hn1⟩ 0 0 ≤ c :=
    (le_abs_self _).trans (hd.partial₁_abs_le ⟨n - 1, hn1⟩ 0 0)
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub hn_pos, Nat.cast_one]
    ring
  rw [hcast, hp2_zero, add_zero] at hlast_sum
  exact hlast_sum.trans hp1_le

/-- Case-2 refutation of Theorem 4 (, `platoon.tex:L889-898`): for any family
`(d_n, e_n)` and any fixed `η > 0`, `c : ℝ`, the heterogeneous contraction condition
`IsHeterogeneousContractiveFormation (d n) (e n) η c` cannot hold uniformly for all `n ≥ 1`. -/
theorem not_forall_isHeterogeneousContractiveFormation
    (d : (n : ℕ) → [NeZero n] → Fin n → ℝ → ℝ → ℝ)
    (e : (n : ℕ) → [NeZero n] → Fin n → ℝ)
    {η c : ℝ} (hη : 0 < η) :
    ¬ ∀ (n : ℕ) [NeZero n], IsHeterogeneousContractiveFormation (d n) (e n) η c := by
  intro hall
  let N : ℕ := Nat.floor (c / η) + 2
  have hN : NeZero N := ⟨Nat.succ_ne_zero _⟩
  have hle : (N : ℝ) * η ≤ c := heterogeneousContractiveFormation_n_mul_le (hall N)
  have hlt_floor : c / η < (Nat.floor (c / η) : ℝ) + 1 := Nat.lt_floor_add_one (c / η)
  have hN_gt : c / η < (N : ℝ) := by
    have hN_eq : (N : ℝ) = (Nat.floor (c / η) : ℝ) + 2 := by
      dsimp [N]
      push_cast
      rfl
    linarith
  have hmul_gt : c < (N : ℝ) * η := by
    calc c = (c / η) * η := by field_simp [hη.ne']
      _ < (N : ℝ) * η := mul_lt_mul_of_pos_right hN_gt hη
  linarith

private lemma norm_top_matG_mulVec_le_two {n : ℕ} (z : Fin n → ℝ) :
    ‖WithLp.toLp ⊤ (matG n *ᵥ z)‖ ≤ 2 * ‖WithLp.toLp ⊤ z‖ := by
  simp only [PiLp.norm_toLp]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hz_le : ∀ j : Fin n, |z j| ≤ ‖z‖ := fun j ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm z j
  rw [Real.norm_eq_abs, matG_mulVec_apply]
  by_cases hi0 : i.1 = 0
  · have hnot : ¬0 < i.1 := by omega
    simp only [hnot, ↓reduceDIte, add_zero, abs_neg]
    linarith [hz_le i, norm_nonneg z]
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    simp only [hipos, ↓reduceDIte]
    let ipred : Fin n := ⟨i.1 - 1, by omega⟩
    calc |-z i + z ipred| ≤ |-z i| + |z ipred| := abs_add_le _ _
      _ = |z i| + |z ipred| := by rw [abs_neg]
      _ ≤ ‖z‖ + ‖z‖ := add_le_add (hz_le i) (hz_le ipred)
      _ = 2 * ‖z‖ := by ring

private lemma abs_dEval_sub_le {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η c : ℝ}
    (hd : IsContractiveFormation d e η c) (x y : Fin n → ℝ) (i : Fin n) :
    |dEval d x i - dEval d y i| ≤ 2 * c * ‖WithLp.toLp ⊤ (x - y)‖ := by
  rw [dEval_def, dEval_def]
  have hsplit : d i (x i) (nextCoord x i) - d i (y i) (nextCoord y i) =
      (d i (x i) (nextCoord x i) - d i (y i) (nextCoord x i)) +
        (d i (y i) (nextCoord x i) - d i (y i) (nextCoord y i)) := by ring
  rw [hsplit]
  have h1 : |d i (x i) (nextCoord x i) - d i (y i) (nextCoord x i)| ≤ c * |x i - y i| := by
    have hdiff : ∀ u ∈ convexHull ℝ ({x i, y i} : Set ℝ),
        HasDerivAt (fun s ↦ d i s (nextCoord x i)) (dPartial₁ d i u (nextCoord x i)) u :=
      fun u _ ↦ hd.hasDerivAt_partial₁ i u (nextCoord x i)
    have hbound : ∀ u ∈ convexHull ℝ ({x i, y i} : Set ℝ),
        ‖dPartial₁ d i u (nextCoord x i)‖ ≤ c :=
      fun u _ ↦ by simpa [Real.norm_eq_abs] using hd.partial₁_abs_le i u (nextCoord x i)
    have hx_in : x i ∈ ({x i, y i} : Set ℝ) := Set.mem_insert _ _
    have hy_in : y i ∈ ({x i, y i} : Set ℝ) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hdiff u hu).hasDerivWithinAt) hbound (convex_convexHull ℝ ({x i, y i} : Set ℝ))
      (subset_convexHull ℝ ({x i, y i} : Set ℝ) hx_in)
      (subset_convexHull ℝ ({x i, y i} : Set ℝ) hy_in)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
  have h2 : |d i (y i) (nextCoord x i) - d i (y i) (nextCoord y i)| ≤
      c * |nextCoord x i - nextCoord y i| := by
    have hdiff : ∀ w ∈ convexHull ℝ ({nextCoord x i, nextCoord y i} : Set ℝ),
        HasDerivAt (fun s ↦ d i (y i) s) (dPartial₂ d i (y i) w) w :=
      fun w _ ↦ hd.hasDerivAt_partial₂ i (y i) w
    have hbound : ∀ w ∈ convexHull ℝ ({nextCoord x i, nextCoord y i} : Set ℝ),
        ‖dPartial₂ d i (y i) w‖ ≤ c :=
      fun w _ ↦ by simpa [Real.norm_eq_abs] using hd.partial₂_abs_le i (y i) w
    have hx_in : nextCoord x i ∈ ({nextCoord x i, nextCoord y i} : Set ℝ) := Set.mem_insert _ _
    have hy_in : nextCoord y i ∈ ({nextCoord x i, nextCoord y i} : Set ℝ) :=
      Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw ↦ (hdiff w hw).hasDerivWithinAt) hbound
      (convex_convexHull ℝ ({nextCoord x i, nextCoord y i} : Set ℝ))
      (subset_convexHull ℝ ({nextCoord x i, nextCoord y i} : Set ℝ) hx_in)
      (subset_convexHull ℝ ({nextCoord x i, nextCoord y i} : Set ℝ) hy_in)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
  rw [PiLp.norm_toLp]
  have hx1 : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
  have hx2 : |nextCoord x i - nextCoord y i| ≤ ‖x - y‖ := by
    by_cases h : i.1 + 1 < n
    · simp only [nextCoord_of_lt _ h]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) ⟨i.1 + 1, h⟩
    · simp only [nextCoord_of_ge _ h, sub_self, abs_zero]
      exact norm_nonneg _
  have hc_nn := hd.c_pos.le
  calc |d i (x i) (nextCoord x i) - d i (y i) (nextCoord x i) +
          (d i (y i) (nextCoord x i) - d i (y i) (nextCoord y i))|
      ≤ |d i (x i) (nextCoord x i) - d i (y i) (nextCoord x i)| +
          |d i (y i) (nextCoord x i) - d i (y i) (nextCoord y i)| := abs_add_le _ _
    _ ≤ c * |x i - y i| + c * |nextCoord x i - nextCoord y i| := add_le_add h1 h2
    _ ≤ c * ‖x - y‖ + c * ‖x - y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hx1 hc_nn) (mul_le_mul_of_nonneg_left hx2 hc_nn)
    _ = 2 * c * ‖x - y‖ := by ring

private lemma abs_dEval_le_two_mul_c {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η c : ℝ}
    (hd : IsContractiveFormation d e η c) (x : Fin n → ℝ) (i : Fin n) :
    |dEval d x i| ≤ 2 * c * ‖WithLp.toLp ⊤ (x - e)‖ := by
  have h0 : dEval d e i = 0 := hd.eq_zero i
  simpa only [h0, sub_zero] using abs_dEval_sub_le hd x e i

private lemma absolutelyContinuousOnInterval_toLp_pi {n : ℕ} {f : ℝ → Fin n → ℝ} {a b : ℝ}
    (hf : ∀ j : Fin n, AbsolutelyContinuousOnInterval (fun s ↦ f s j) a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ WithLp.toLp ⊤ (f s)) a b := by
  classical
  let basis : Fin n → WithLp ⊤ (Fin n → ℝ) := fun j ↦ WithLp.toLp ⊤ (Pi.single j (1 : ℝ))
  have hsum : (fun s ↦ WithLp.toLp ⊤ (f s)) =
      fun s ↦ ∑ j ∈ Finset.univ, f s j • basis j := by
    ext s i
    simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      basis, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  rw [hsum]
  have hterm : ∀ j : Fin n, AbsolutelyContinuousOnInterval (fun s ↦ f s j • basis j) a b := by
    intro j
    have hlip : LipschitzWith ‖basis j‖₊ (fun r : ℝ ↦ r • basis j) :=
      LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
        rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, mul_comm, coe_nnNorm]
    exact hlip.comp_absolutelyContinuousOnInterval (hf j)
  suffices hfin : ∀ S : Finset (Fin n),
      AbsolutelyContinuousOnInterval (fun s ↦ ∑ j ∈ S, f s j • basis j) a b from
    hfin Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hconst : LipschitzWith 0 (fun _ : ℝ ↦ (0 : WithLp ⊤ (Fin n → ℝ))) :=
      LipschitzWith.const 0
    simpa only [Finset.sum_empty] using hconst.lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert j S hj ih =>
    have hfun : (fun s ↦ ∑ l ∈ insert j S, f s l • basis l) =
        fun s ↦ f s j • basis j + ∑ l ∈ S, f s l • basis l :=
      funext fun s ↦ Finset.sum_insert hj
    rw [hfun]
    exact (hterm j).add ih

private lemma jacobianF1_fderiv {n : ℕ} {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η c : ℝ}
    (hd : IsContractiveFormation d e η c) (y : Fin n → ℝ) :
    HasFDerivAt (fVec1 d) (Matrix.toLin' (jacobianF1 d y)).toContinuousLinearMap y := by
  have hfun : fVec1 d = fun u ↦ fVec d u - matG n *ᵥ hMap d u :=
    funext (fVec1_eq_fVec_sub_matG_mulVec_hMap d)
  rw [hfun]
  have h1 := hasFDerivAt_fVec hd y
  have h2 := (Matrix.toLin' (matG n)).toContinuousLinearMap.hasFDerivAt.comp y
    (hasFDerivAt_hMap hd y)
  refine (h1.sub h2).congr_fderiv ?_
  ext v j
  simp only [Pi.sub_apply, sub_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    jacobianF1, jacobianF_apply, jacobianH_apply, matG_apply, Matrix.of_apply]
  have hswap :
      (∑ k : Fin n, (if j = k then (-1 : ℝ) else if j.1 = k.1 + 1 then 1 else 0) *
        ∑ l : Fin n,
          (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < k.1),
            if m = l then dPartial₁ d m (y m) (nextCoord y m)
            else if l.1 = m.1 + 1 then dPartial₂ d m (y m) (nextCoord y m)
            else 0) * v l) =
      ∑ l : Fin n,
        (∑ k : Fin n, (if j = k then (-1 : ℝ) else if j.1 = k.1 + 1 then 1 else 0) *
          (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < k.1),
            if m = l then dPartial₁ d m (y m) (nextCoord y m)
            else if l.1 = m.1 + 1 then dPartial₂ d m (y m) (nextCoord y m)
            else 0)) * v l := by
    calc _ = ∑ k : Fin n, ∑ l : Fin n,
          (if j = k then (-1 : ℝ) else if j.1 = k.1 + 1 then 1 else 0) *
            ((∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < k.1),
              if m = l then dPartial₁ d m (y m) (nextCoord y m)
              else if l.1 = m.1 + 1 then dPartial₂ d m (y m) (nextCoord y m)
              else 0) * v l) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      _ = ∑ l : Fin n, ∑ k : Fin n,
          (if j = k then (-1 : ℝ) else if j.1 = k.1 + 1 then 1 else 0) *
            ((∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < k.1),
              if m = l then dPartial₁ d m (y m) (nextCoord y m)
              else if l.1 = m.1 + 1 then dPartial₂ d m (y m) (nextCoord y m)
              else 0) * v l) :=
          Finset.sum_comm
      _ = _ :=
          Finset.sum_congr rfl fun l _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hGH : (∑ k : Fin n,
      (if j = k then (-1 : ℝ) else if j.1 = k.1 + 1 then 1 else 0) *
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < k.1),
          if m = l then dPartial₁ d m (y m) (nextCoord y m)
          else if l.1 = m.1 + 1 then dPartial₂ d m (y m) (nextCoord y m)
          else 0)) =
      if h : 0 < j.1 then
        -(if (⟨j.1 - 1, by omega⟩ : Fin n) = l then
            dPartial₁ d ⟨j.1 - 1, by omega⟩ (y ⟨j.1 - 1, by omega⟩)
              (nextCoord y ⟨j.1 - 1, by omega⟩)
          else if l.1 = j.1 then
            dPartial₂ d ⟨j.1 - 1, by omega⟩ (y ⟨j.1 - 1, by omega⟩)
              (nextCoord y ⟨j.1 - 1, by omega⟩)
          else 0)
      else 0 := by
    by_cases hj0 : j.1 = 0
    · have hnot : ¬0 < j.1 := by omega
      simp only [hnot, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        have hsum0 : (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < j.1),
            if m = l then dPartial₁ d m (y m) (nextCoord y m)
            else if l.1 = m.1 + 1 then dPartial₂ d m (y m) (nextCoord y m)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hmj : m.1 < j.1 := (Finset.mem_filter.mp hm).2
          omega
        rw [hsum0, mul_zero]
      · have hv : j.1 ≠ k.1 + 1 := by omega
        simp [hjk, hv]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      simp only [hjpos, ↓reduceDIte]
      let jpred : Fin n := ⟨j.1 - 1, by omega⟩
      have hne : j ≠ jpred := fun h ↦ by have := congrArg Fin.val h; dsimp [jpred] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jpred⟩)]
      have h1' : (if j = j then (-1 : ℝ) else if j.1 = j.1 + 1 then 1 else 0) = -1 := by simp
      have h2' : (if j = jpred then (-1 : ℝ) else if j.1 = jpred.1 + 1 then 1 else 0) = 1 := by
        have hv : j.1 = jpred.1 + 1 := by dsimp [jpred]; omega
        simp [hne, hv]
      rw [h1', h2']
      have hrest : ∑ k ∈ (Finset.univ.erase j).erase jpred,
          (if j = k then (-1 : ℝ) else if j.1 = k.1 + 1 then 1 else 0) *
            (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < k.1),
              if m = l then dPartial₁ d m (y m) (nextCoord y m)
              else if l.1 = m.1 + 1 then dPartial₂ d m (y m) (nextCoord y m)
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk1 : k ≠ jpred := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hv : j.1 ≠ k.1 + 1 := fun hval ↦ hk1 (Fin.ext (by dsimp [jpred]; omega))
        simp [hk2.symm, hv]
      rw [hrest, add_zero]
      have hmem : jpred ∈ Finset.univ.filter (fun m : Fin n ↦ m.1 < j.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [jpred]; omega⟩
      have herase : (Finset.univ.filter (fun m : Fin n ↦ m.1 < j.1)).erase jpred =
          Finset.univ.filter (fun m : Fin n ↦ m.1 < jpred.1) := by
        ext m; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne', hlt⟩
          have : m.1 ≠ jpred.1 := fun hv ↦ hne' (Fin.ext hv)
          dsimp [jpred] at this ⊢; omega
        · intro hlt
          refine ⟨fun heq ↦ by rw [heq] at hlt; omega, ?_⟩
          dsimp [jpred] at hlt; omega
      rw [← Finset.add_sum_erase _ _ hmem, herase]
      have hv_eq : (⟨j.1 - 1, by omega⟩ : Fin n).1 + 1 = j.1 := by dsimp; omega
      dsimp [jpred]
      simp only [hv_eq]
      ring
  rcases j with ⟨jv, hjv⟩
  rcases l with ⟨lv, hlv⟩
  simp only [hGH, Fin.mk.injEq]
  by_cases hj0 : jv = 0
  · simp only [hj0]
    split_ifs <;> first | (ring; done) | (exfalso; omega)
  · have hjpos : 0 < jv := Nat.pos_of_ne_zero hj0
    simp only [hjpos, ↓reduceDIte]
    split_ifs <;>
      (try
        have hfin : (⟨jv - 1, by omega⟩ : Fin n) = ⟨lv, hlv⟩ := Fin.ext (by omega)
        rw [hfin]) <;>
      first | (ring; done) | (exfalso; omega)

private lemma dEval_absolutelyContinuousOnInterval {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η c a b : ℝ}
    (hd : IsContractiveFormation d e η c) (x : ℝ → Fin n → ℝ)
    (hx : ∀ j : Fin n, AbsolutelyContinuousOnInterval (fun s ↦ x s j) a b) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun s ↦ dEval d (x s) i) a b := by
  have hxTop : AbsolutelyContinuousOnInterval (fun s ↦ WithLp.toLp ⊤ (x s)) a b :=
    absolutelyContinuousOnInterval_toLp_pi hx
  have hlip : LipschitzWith (Real.toNNReal (2 * c))
      (fun u : WithLp ⊤ (Fin n → ℝ) ↦ dEval d u.ofLp i) :=
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      rw [Real.dist_eq, Real.coe_toNNReal _ (by linarith [hd.c_pos]), dist_eq_norm]
      have hsub := abs_dEval_sub_le hd u₁.ofLp u₂.ofLp i
      have heq : WithLp.toLp ⊤ (u₁.ofLp - u₂.ofLp) = u₁ - u₂ := by ext j; simp
      rwa [heq] at hsub
  exact hlip.comp_absolutelyContinuousOnInterval hxTop

private lemma continuousOn_nextCoord_comp {n : ℕ} (x : ℝ → Fin n → ℝ)
    (hx : ∀ j : Fin n, ContinuousOn (fun s ↦ x s j) (Ici (0 : ℝ))) (j : Fin n) :
    ContinuousOn (fun s ↦ nextCoord (x s) j) (Ici (0 : ℝ)) := by
  by_cases hj : j.1 + 1 < n
  · have hfun : (fun s ↦ nextCoord (x s) j) = fun s ↦ x s ⟨j.1 + 1, hj⟩ :=
      funext fun s ↦ nextCoord_of_lt (x s) hj
    rw [hfun]
    exact hx ⟨j.1 + 1, hj⟩
  · have hfun : (fun s ↦ nextCoord (x s) j) = fun _ ↦ (0 : ℝ) :=
      funext fun s ↦ nextCoord_of_ge (x s) hj
    rw [hfun]
    exact continuousOn_const

private lemma continuousOn_dEval_comp {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η c : ℝ}
    (hd : IsContractiveFormation d e η c) (x : ℝ → Fin n → ℝ)
    (hx : ∀ j : Fin n, ContinuousOn (fun s ↦ x s j) (Ici (0 : ℝ))) (j : Fin n) :
    ContinuousOn (fun s ↦ dEval d (x s) j) (Ici (0 : ℝ)) := by
  have hfun : (fun s ↦ dEval d (x s) j) =
      fun s ↦ Function.uncurry (d j) (x s j, nextCoord (x s) j) := rfl
  rw [hfun]
  exact (hd.diff j).continuous.comp_continuousOn
    ((hx j).prodMk (continuousOn_nextCoord_comp x hx j))

private lemma continuousOn_controlAccelV0_comp {n : ℕ}
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η c : ℝ}
    (hd : IsContractiveFormation d e η c) (k : Fin n → ℝ)
    {v₀ : ℝ → ℝ} {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ → ℝ}
    (hv₀ : ContinuousOn v₀ (Ici (0 : ℝ)))
    (hx : ∀ j : Fin n, ContinuousOn (fun s ↦ x s j) (Ici (0 : ℝ)))
    (hv : ∀ j : Fin n, ContinuousOn (v j) (Ici (0 : ℝ))) (j : Fin n) :
    ContinuousOn (fun s ↦ controlAccelV0 d k (v₀ s) (x s) (fun l ↦ v l s) j)
      (Ici (0 : ℝ)) := by
  have hext : ∀ idx : ℤ,
      ContinuousOn (fun s ↦ extVel (v₀ s) (fun l ↦ v l s) idx) (Ici (0 : ℝ)) := by
    intro idx
    by_cases hidx : 0 < idx ∧ idx.toNat ≤ n
    · have hfun : (fun s ↦ extVel (v₀ s) (fun l ↦ v l s) idx) =
          fun s ↦ v ⟨idx.toNat - 1, by omega⟩ s := by
        ext s; simp only [extVel_def, hidx, and_self, ↓reduceDIte]
      rw [hfun]
      exact hv ⟨idx.toNat - 1, by omega⟩
    · have hfun : (fun s ↦ extVel (v₀ s) (fun l ↦ v l s) idx) = v₀ := by
        ext s; simp only [extVel_def, hidx, ↓reduceDIte]
      rw [hfun]
      exact hv₀
  have hdE := continuousOn_dEval_comp hd x hx j
  have hp1 : ContinuousOn (fun s ↦ dPartial₁ d j (x s j) (nextCoord (x s) j)) (Ici (0 : ℝ)) :=
    (hd.cont_partial₁ j).comp_continuousOn ((hx j).prodMk (continuousOn_nextCoord_comp x hx j))
  have hp2 : ContinuousOn (fun s ↦ dPartial₂ d j (x s j) (nextCoord (x s) j)) (Ici (0 : ℝ)) :=
    (hd.cont_partial₂ j).comp_continuousOn ((hx j).prodMk (continuousOn_nextCoord_comp x hx j))
  exact ((continuousOn_const.mul (((hv j).sub hdE).sub hv₀)).add
    (hp1.mul ((hext (j.1 : ℤ)).sub (hv j)))).add
    (hp2.mul ((hv j).sub (hext (j.1 + 2 : ℤ))))

private lemma iss_bound_z_caratheodory {n : ℕ} [NeZero n]
    {k : Fin n → ℝ} {k₀ t : ℝ} (hk₀ : 0 < k₀) (hk : ∀ j : Fin n, k₀ ≤ k j) (ht : 0 ≤ t)
    {z w : ℝ → Fin n → ℝ}
    (hz_cont : ContinuousOn z (Icc 0 t))
    (hzTop_ac : AbsolutelyContinuousOnInterval (fun s ↦ WithLp.toLp ⊤ (z s)) 0 t)
    (hz_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      HasDerivAt z (-(Matrix.diagonal k *ᵥ z s) + w s) s)
    (hw_int : IntegrableOn w (Icc 0 t))
    (hw_bdd : eLpNorm (fun s ↦ WithLp.toLp ⊤ (w s)) ⊤ (volume.restrict (Ici 0)) < ⊤) :
    ∀ s ∈ Icc (0 : ℝ) t,
      ‖WithLp.toLp ⊤ (z s)‖ ≤
        ‖WithLp.toLp ⊤ (z 0)‖ +
          signalEssSupNormOn (Icc 0 t) (fun r ↦ WithLp.toLp ⊤ (w r)) / k₀ := by
  let toTop := (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
  let zTop : ℝ → WithLp ⊤ (Fin n → ℝ) := fun s ↦ WithLp.toLp ⊤ (z s)
  let wTop : ℝ → WithLp ⊤ (Fin n → ℝ) := fun s ↦ WithLp.toLp ⊤ (w s)
  let gZ : ℝ → WithLp ⊤ (Fin n → ℝ) → WithLp ⊤ (Fin n → ℝ) :=
    fun _ u ↦ WithLp.toLp ⊤ (-(Matrix.diagonal k *ᵥ u.ofLp))
  have hgZ_lin : ∀ s : ℝ, IsLinearMap ℝ (gZ s) := fun _ ↦
    { map_add := fun u₁ u₂ ↦ by ext j; simp [gZ, Matrix.mulVec_diagonal]; ring
      map_smul := fun r u ↦ by ext j; simp [gZ, Matrix.mulVec_diagonal]; ring }
  let hgZ_clm : ℝ → WithLp ⊤ (Fin n → ℝ) →L[ℝ] WithLp ⊤ (Fin n → ℝ) :=
    fun s ↦ ((hgZ_lin s).mk' (gZ s)).toContinuousLinearMap
  have hgZ_log : ∀ s ∈ Icc (0 : ℝ) t, ∀ u : WithLp ⊤ (Fin n → ℝ),
      (fderiv ℝ (fun r ↦ hgZ_clm s r) u).logNorm ≤ -k₀ := by
    intro s _ u
    rw [(hgZ_clm s).fderiv]
    have hmat : hgZ_clm s = Matrix.toLpCLM ⊤ (-Matrix.diagonal k) := by
      ext v j
      simp [hgZ_clm, gZ, Matrix.toLpCLM_apply, Matrix.mulVec_diagonal]
    rw [hmat, ← Matrix.lpLogNorm_def, Matrix.lpLogNorm_top_eq_sup']
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    have hsum0 : (∑ l ∈ Finset.univ.erase j, |(-Matrix.diagonal k) j l|) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hne : j ≠ l := (Finset.mem_erase.mp hl).1.symm
      simp [Matrix.diagonal_apply_ne _ hne]
    rw [hsum0, add_zero]
    simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq]
    linarith [hk j]
  have hwTop_int : IntegrableOn wTop (Icc 0 t) := by
    change Integrable (fun s ↦ toTop (w s)) (volume.restrict (Icc 0 t))
    exact toTop.integrable_comp hw_int
  have hz_rhs_int : IntegrableOn (fun s ↦ gZ s (zTop s) + wTop s) (Icc 0 t) := by
    have hgZ_cont : ContinuousOn (fun s ↦ gZ s (zTop s)) (Icc 0 t) := by
      have h1 : ContinuousOn (fun s ↦ -(Matrix.diagonal k *ᵥ z s)) (Icc 0 t) := by
        refine (continuousOn_pi.mpr fun j ↦ ?_).neg
        have hfun : (fun s ↦ (Matrix.diagonal k *ᵥ z s) j) = fun s ↦ k j * z s j := by
          ext s; simp [Matrix.mulVec_diagonal]
        rw [hfun]
        exact continuousOn_const.mul ((continuous_apply j).comp_continuousOn hz_cont)
      exact toTop.continuous.comp_continuousOn h1
    exact hgZ_cont.integrableOn_Icc.add hwTop_int
  have hzTop_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      HasDerivAt zTop (gZ s (zTop s) + wTop s) s := by
    filter_upwards [hz_ae] with s hderiv_z
    have h1 := toTop.hasFDerivAt.comp_hasDerivAt s hderiv_z
    refine h1.congr_deriv ?_
    ext j
    simp [gZ, zTop, wTop, toTop]
  have hz_sol : ∀ s ∈ Icc (0 : ℝ) t,
      zTop s = zTop 0 + ∫ τ in (0 : ℝ)..s, (gZ τ (zTop τ) + wTop τ) :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht hz_rhs_int).mp ⟨hzTop_ac, hzTop_ae⟩
  have hw_bdd_t : eLpNorm wTop ⊤ (volume.restrict (Icc 0 t)) < ⊤ :=
    eLpNorm_Icc_lt_top_of_eLpNorm_Ici_lt_top le_rfl hw_bdd
  have hw_ae_t : ∀ᵐ r ∂volume.restrict (Icc 0 t), ‖wTop r‖ ≤ signalEssSupNormOn (Icc 0 t) wTop :=
    ae_norm_le_signalEssSupNormOn hw_bdd_t
  intro s hs
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hw_ae_s : ∀ᵐ r ∂volume.restrict (Icc 0 s),
      ‖wTop r‖ ≤ signalEssSupNormOn (Icc 0 t) wTop := by
    rw [ae_restrict_iff' measurableSet_Icc] at hw_ae_t ⊢
    filter_upwards [hw_ae_t] with r hr hrs
    exact hr (hsub hrs)
  have h1 := norm_le_iss_of_eq_add_intervalIntegral
    (f := fun r u ↦ hgZ_clm r u) (x := zTop) (u := wTop)
    hk₀ (signalEssSupNormOn_nonneg (Icc 0 t) wTop) hs.1
    (fun r _ ↦ (hgZ_clm r).differentiable)
    (fun r hr u ↦ hgZ_log r (hsub hr) u)
    (fun r _ ↦ (hgZ_clm r).map_zero)
    (hz_rhs_int.mono_set hsub)
    (fun r hr ↦ hz_sol r (hsub hr))
    hw_ae_s
  rw [classKLExp_def, classKLinear_def] at h1
  have hexp : Real.exp (-k₀ * s) * ‖WithLp.toLp ⊤ (z 0)‖ ≤ ‖WithLp.toLp ⊤ (z 0)‖ :=
    mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk₀.le) hs.1))
  change ‖WithLp.toLp ⊤ (z s)‖ ≤
    Real.exp (-k₀ * s) * ‖WithLp.toLp ⊤ (z 0)‖ + signalEssSupNormOn (Icc 0 t) wTop / k₀ at h1
  linarith

private lemma iss_bound_x_caratheodory {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e : Fin n → ℝ} {η c t M_z : ℝ}
    (hd : IsHeterogeneousContractiveFormation d e η c) (hMz_nn : 0 ≤ M_z) (ht : 0 ≤ t)
    {x z : ℝ → Fin n → ℝ}
    (hx_cont : ∀ j : Fin n, ContinuousOn (fun s ↦ x s j) (Ici (0 : ℝ)))
    (hz_cont : ContinuousOn z (Icc 0 t))
    (hxShift_ac : AbsolutelyContinuousOnInterval (fun s ↦ WithLp.toLp ⊤ (x s - e)) 0 t)
    (hx_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt x (fVec1 d (x s) + matG n *ᵥ z s) s)
    (hz_bound : ∀ s ∈ Icc (0 : ℝ) t, 2 * ‖WithLp.toLp ⊤ (z s)‖ ≤ M_z) :
    ‖WithLp.toLp ⊤ (x t - e)‖ ≤
      Real.exp (-η * t) * ‖WithLp.toLp ⊤ (x 0 - e)‖ + M_z / η := by
  let toTop := (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
  let xShift : ℝ → WithLp ⊤ (Fin n → ℝ) := fun s ↦ WithLp.toLp ⊤ (x s - e)
  let f1Shift : ℝ → WithLp ⊤ (Fin n → ℝ) → WithLp ⊤ (Fin n → ℝ) :=
    fun _ u ↦ WithLp.toLp ⊤ (fVec1 d (u.ofLp + e))
  let uShift : ℝ → WithLp ⊤ (Fin n → ℝ) := fun s ↦ WithLp.toLp ⊤ (matG n *ᵥ z s)
  have hf1Shift_log : ∀ s ∈ Icc (0 : ℝ) t, ∀ u : WithLp ⊤ (Fin n → ℝ),
      (fderiv ℝ (f1Shift s) u).logNorm ≤ -η := by
    intro s _ u
    let f1Top : WithLp ⊤ (Fin n → ℝ) → WithLp ⊤ (Fin n → ℝ) :=
      fun r ↦ WithLp.toLp ⊤ (fVec1 d r.ofLp)
    have hf1Top_fderiv : ∀ r : WithLp ⊤ (Fin n → ℝ),
        HasFDerivAt f1Top (Matrix.toLpCLM ⊤ (jacobianF1 d r.ofLp)) r := by
      intro r
      have h1 := (toTop.hasFDerivAt.comp r.ofLp
        (jacobianF1_fderiv hd.toIsContractiveFormation r.ofLp)).comp
        r (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).toContinuousLinearMap.hasFDerivAt
      refine h1.congr_fderiv ?_
      ext v j; simp [Matrix.toLpCLM_apply, Matrix.toLin'_apply, toTop]
    have hfun : f1Shift s = fun r ↦ f1Top (r + WithLp.toLp ⊤ e) := rfl
    rw [hfun, fderiv_comp_add_right, (hf1Top_fderiv _).fderiv, ← Matrix.lpLogNorm_def]
    exact lpLogNorm_top_jacobianF1_le hd (u.ofLp + e)
  have hx_rhs_int : IntegrableOn (fun s ↦ f1Shift s (xShift s) + uShift s) (Icc 0 t) := by
    have hdEval_cont := continuousOn_dEval_comp hd.toIsContractiveFormation x hx_cont
    have hf1_cont : ContinuousOn (fun s ↦ fVec1 d (x s)) (Ici 0) := by
      refine continuousOn_pi.mpr fun j ↦ ?_
      by_cases hj : 0 < j.1
      · have hfun : (fun s ↦ fVec1 d (x s) j) =
            fun s ↦ dEval d (x s) ⟨j.1 - 1, by omega⟩ - dEval d (x s) j := by
          ext s; simp only [fVec1, hj, ↓reduceDIte]
        rw [hfun]
        exact (hdEval_cont ⟨j.1 - 1, by omega⟩).sub (hdEval_cont j)
      · have hfun : (fun s ↦ fVec1 d (x s) j) = fun s ↦ 0 - dEval d (x s) j := by
          ext s; simp only [fVec1, hj, ↓reduceDIte]
        rw [hfun]
        exact continuousOn_const.sub (hdEval_cont j)
    have hG_cont : ContinuousOn (fun s ↦ matG n *ᵥ z s) (Icc 0 t) :=
      (Matrix.toLin' (matG n)).continuous_of_finiteDimensional.comp_continuousOn hz_cont
    have hsum_cont : ContinuousOn (fun s ↦ f1Shift s (xShift s) + uShift s) (Icc 0 t) := by
      have h1 : ContinuousOn (fun s ↦ toTop (fVec1 d (x s))) (Icc 0 t) :=
        toTop.continuous.comp_continuousOn
          (hf1_cont.mono (Set.Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
      have h2 : ContinuousOn (fun s ↦ toTop (matG n *ᵥ z s)) (Icc 0 t) :=
        toTop.continuous.comp_continuousOn hG_cont
      convert h1.add h2 using 1
      ext s j; simp [f1Shift, uShift, xShift, toTop]
    exact hsum_cont.integrableOn_Icc
  have hxShift_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      HasDerivAt xShift (f1Shift s (xShift s) + uShift s) s := by
    filter_upwards [hx_ae] with s hxs
    have hsub : HasDerivAt (fun r ↦ x r - e) (fVec1 d (x s) + matG n *ᵥ z s) s :=
      hxs.sub_const e
    have h1 := toTop.hasFDerivAt.comp_hasDerivAt s hsub
    refine h1.congr_deriv ?_
    ext j
    simp [f1Shift, uShift, xShift, toTop]
  have hx_sol : ∀ s ∈ Icc (0 : ℝ) t,
      xShift s = xShift 0 + ∫ τ in (0 : ℝ)..s, (f1Shift τ (xShift τ) + uShift τ) :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht hx_rhs_int).mp ⟨hxShift_ac, hxShift_ae⟩
  have hx_iss := norm_le_iss_of_eq_add_intervalIntegral
    (f := f1Shift) (x := xShift) (u := uShift) hd.eta_pos hMz_nn ht
    (fun s _ ↦ toTop.differentiable.comp
      (fun u ↦ ((jacobianF1_fderiv hd.toIsContractiveFormation _).differentiableAt.comp u
        ((WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).toContinuousLinearMap.differentiableAt.add
          (differentiableAt_const e)))))
    hf1Shift_log
    (fun s _ ↦ by
      ext j
      dsimp [f1Shift, fVec1]
      simp [dEval_def, hd.eq_zero])
    hx_rhs_int
    hx_sol
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (norm_top_matG_mulVec_le_two (z s)).trans (hz_bound s hs))
  simpa only [classKLExp_def, classKLinear_def] using hx_iss

/-- **Sound fixed-`n` ISS bound for Theorem 4 (, `platoon.tex:L889-898`)**:
for a fixed platoon size `n ≥ 1`, any formation mapping `d` satisfying
`IsHeterogeneousContractiveFormation d e η c`, gains `k_i ≥ k₀ > 0`, and any Carathéodory
trajectory `(p₀, v₀, a₀, p, v, θ, m)` with essentially bounded measurable disturbance
`w_j(s) = θ_j(s) / m_j(s) - a₀(s)`, every `t ≥ 0` and `i : Fin n` satisfy
`|x_i(t) - e_i| ≤ (1 + 2(1 + 2c)/η) |ξ(0)|_∞ + (2 / (η k₀)) ‖w_{[0, t]}‖_{L^∞}`. -/
theorem linfty_iss_bound_of_heterogeneous_protocol {n : ℕ} [NeZero n]
    {d : Fin n → ℝ → ℝ → ℝ} {e k : Fin n → ℝ} {η c k₀ : ℝ}
    (hd : IsHeterogeneousContractiveFormation d e η c)
    (hk₀ : 0 < k₀) (hk : ∀ i : Fin n, k₀ ≤ k i)
    {p₀ v₀ a₀ : ℝ → ℝ} {p v θ m : Fin n → ℝ → ℝ}
    (hp₀_cont : ContinuousOn p₀ (Ici 0))
    (hv₀_cont : ContinuousOn v₀ (Ici 0))
    (hp_cont : ∀ i : Fin n, ContinuousOn (p i) (Ici 0))
    (hv_cont : ∀ i : Fin n, ContinuousOn (v i) (Ici 0))
    (ha₀_int : ∀ t ≥ 0, IntegrableOn a₀ (Icc 0 t))
    (hθm_int : ∀ t ≥ 0, ∀ i : Fin n, IntegrableOn (fun s ↦ θ i s / m i s) (Icc 0 t))
    (hp₀ : ∀ t ≥ 0, p₀ t = p₀ 0 + ∫ s in (0 : ℝ)..t, v₀ s)
    (hv₀ : ∀ t ≥ 0, v₀ t = v₀ 0 + ∫ s in (0 : ℝ)..t, a₀ s)
    (hp : ∀ t ≥ 0, ∀ i : Fin n, p i t = p i 0 + ∫ s in (0 : ℝ)..t, v i s)
    (hv : ∀ t ≥ 0, ∀ i : Fin n, v i t = v i 0 + ∫ s in (0 : ℝ)..t,
      (controlAccelV0 d k (v₀ s) (fun j ↦ spacing p₀ p j s) (fun j ↦ v j s) i +
        θ i s / m i s))
    (hw_bdd : eLpNorm (fun s ↦ WithLp.toLp ⊤ (fun j ↦ θ j s / m j s - a₀ s))
      ⊤ (volume.restrict (Ici 0)) < ⊤)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    |spacing p₀ p i t - e i| ≤
      (1 + 2 * (1 + 2 * c) / η) * ‖WithLp.toLp ⊤ (lumpedError e (v₀ 0)
        (fun j ↦ spacing p₀ p j 0) (fun j ↦ v j 0))‖ +
      (2 / (η * k₀)) * signalEssSupNormOn (Icc 0 t)
        (fun s ↦ WithLp.toLp ⊤ (fun j ↦ θ j s / m j s - a₀ s)) := by
  have hη : 0 < η := hd.eta_pos
  have hc_nn : 0 ≤ c := hd.c_pos.le
  have hk_pos : ∀ j : Fin n, 0 < k j := fun j ↦ lt_of_lt_of_le hk₀ (hk j)
  let x : ℝ → Fin n → ℝ := fun s j ↦ spacing p₀ p j s
  let z : ℝ → Fin n → ℝ := fun s j ↦ zCoord d (v₀ s) (x s) (fun l ↦ v l s) j
  let w : ℝ → Fin n → ℝ := fun s j ↦ θ j s / m j s - a₀ s
  have hx_coord_cont : ∀ j : Fin n, ContinuousOn (fun s ↦ x s j) (Ici 0) := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hfun : (fun s ↦ x s j) = fun s ↦ p₀ s - p j s := by
        ext s; simp only [x, spacing_def, hj0, ↓reduceIte]
      rw [hfun]
      exact hp₀_cont.sub (hp_cont j)
    · have hfun : (fun s ↦ x s j) = fun s ↦ p ⟨j.1 - 1, by omega⟩ s - p j s := by
        ext s; simp only [x, spacing_def, hj0, ↓reduceIte]
      rw [hfun]
      exact (hp_cont ⟨j.1 - 1, by omega⟩).sub (hp_cont j)
  have hdEval_cont := continuousOn_dEval_comp hd.toIsContractiveFormation x hx_coord_cont
  have hz_cont : ContinuousOn z (Ici 0) := by
    refine continuousOn_pi.mpr fun j ↦ ?_
    have hfun : (fun s ↦ z s j) = fun s ↦ v j s - (dEval d (x s) j + v₀ s) := rfl
    rw [hfun]
    exact (hv_cont j).sub ((hdEval_cont j).add hv₀_cont)
  have hv_rhs_int : ∀ j : Fin n, IntegrableOn
      (fun s ↦ controlAccelV0 d k (v₀ s) (x s) (fun l ↦ v l s) j + θ j s / m j s)
      (Icc 0 t) := by
    intro j
    have hctrl := continuousOn_controlAccelV0_comp hd.toIsContractiveFormation k
      hv₀_cont hx_coord_cont hv_cont j
    exact (hctrl.mono Icc_subset_Ici_self).integrableOn_Icc.add (hθm_int t ht j)
  have hp₀_ac_ae :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht (hv₀_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mpr fun s hs ↦ hp₀ s hs.1
  have hv₀_ac_ae :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht (ha₀_int t ht)).mpr fun s hs ↦ hv₀ s hs.1
  have hp_ac_ae : ∀ j : Fin n, AbsolutelyContinuousOnInterval (p j) 0 t ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt (p j) (v j s) s := fun j ↦
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht ((hv_cont j).mono Icc_subset_Ici_self).integrableOn_Icc).mpr fun s hs ↦ hp s hs.1 j
  have hv_ac_ae : ∀ j : Fin n, AbsolutelyContinuousOnInterval (v j) 0 t ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 t),
        HasDerivAt (v j) (controlAccelV0 d k (v₀ s) (x s) (fun l ↦ v l s) j + θ j s / m j s) s :=
    fun j ↦
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        ht (hv_rhs_int j)).mpr fun s hs ↦ hv s hs.1 j
  have hx_coord_ac : ∀ j : Fin n, AbsolutelyContinuousOnInterval (fun s ↦ x s j) 0 t := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hfun : (fun s ↦ x s j) = fun s ↦ p₀ s - p j s := by
        ext s; simp only [x, spacing_def, hj0, ↓reduceIte]
      rw [hfun]
      exact hp₀_ac_ae.1.sub (hp_ac_ae j).1
    · have hfun : (fun s ↦ x s j) = fun s ↦ p ⟨j.1 - 1, by omega⟩ s - p j s := by
        ext s; simp only [x, spacing_def, hj0, ↓reduceIte]
      rw [hfun]
      exact (hp_ac_ae ⟨j.1 - 1, by omega⟩).1.sub (hp_ac_ae j).1
  have hxShift_ac : AbsolutelyContinuousOnInterval (fun s ↦ WithLp.toLp ⊤ (x s - e)) 0 t :=
    absolutelyContinuousOnInterval_toLp_pi fun j ↦
      (hx_coord_ac j).sub (LipschitzWith.const (e j)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hdEval_ac := dEval_absolutelyContinuousOnInterval hd.toIsContractiveFormation x hx_coord_ac
  have hzTop_ac : AbsolutelyContinuousOnInterval (fun s ↦ WithLp.toLp ⊤ (z s)) 0 t :=
    absolutelyContinuousOnInterval_toLp_pi fun j ↦
      (hv_ac_ae j).1.sub ((hdEval_ac j).add hv₀_ac_ae.1)
  have hcas_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      HasDerivAt x (fVec1 d (x s) + matG n *ᵥ z s) s ∧
        HasDerivAt (fun r ↦ epsOf k • z r)
          (-(Matrix.diagonal (kBar k) *ᵥ z s) + epsOf k • w s) s := by
    have hp_all : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ j : Fin n, HasDerivAt (p j) (v j s) s :=
      ae_all_iff.mpr fun j ↦ (hp_ac_ae j).2
    have hv_all : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ j : Fin n,
        HasDerivAt (v j) (controlAccelV0 d k (v₀ s) (x s) (fun l ↦ v l s) j + θ j s / m j s) s :=
      ae_all_iff.mpr fun j ↦ (hv_ac_ae j).2
    filter_upwards [hp₀_ac_ae.2, hv₀_ac_ae.2, hp_all, hv_all] with s hs_p₀ hs_v₀ hs_p hs_v
    exact heterogeneous_closedLoop_reformulation hd.toIsContractiveFormation hk_pos
      hs_p₀ hs_v₀ hs_p hs_v
  have heps_pos : 0 < epsOf k := epsOf_pos hk_pos
  have hz_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      HasDerivAt z (-(Matrix.diagonal k *ᵥ z s) + w s) s := by
    filter_upwards [hcas_ae] with s hcas_s
    have hsm := hcas_s.2.const_smul (1 / epsOf k)
    have hfun : ((1 / epsOf k) • fun r ↦ epsOf k • z r) = z := by
      ext r j; simp [heps_pos.ne']
    rw [hfun] at hsm
    refine hsm.congr_deriv ?_
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Matrix.mulVec_diagonal, smul_eq_mul,
      epsOf_def, kBar_def]
    have hkmin : kMin k ≠ 0 := (kMin_pos hk_pos).ne'
    field_simp [hkmin]
  have hw_int : IntegrableOn w (Icc 0 t) := by
    classical
    have hsum : w = fun s ↦ ∑ j ∈ Finset.univ, w s j • Pi.single j (1 : ℝ) := by
      ext s j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    rw [hsum]
    suffices hfin : ∀ S : Finset (Fin n),
        IntegrableOn (fun s ↦ ∑ j ∈ S, w s j • Pi.single j (1 : ℝ)) (Icc 0 t) from
      hfin Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using integrableOn_zero
    | @insert j S hj ih =>
      have hfun : (fun s ↦ ∑ l ∈ insert j S, w s l • Pi.single l (1 : ℝ)) =
          fun s ↦ w s j • Pi.single j (1 : ℝ) + ∑ l ∈ S, w s l • Pi.single l (1 : ℝ) :=
        funext fun s ↦ Finset.sum_insert hj
      rw [hfun]
      exact (((hθm_int t ht j).sub (ha₀_int t ht)).smul_const (Pi.single j (1 : ℝ))).add ih
  have hz_bound_all := iss_bound_z_caratheodory hk₀ hk ht (hz_cont.mono Icc_subset_Ici_self)
    hzTop_ac hz_ae hw_int hw_bdd
  let wTop : ℝ → WithLp ⊤ (Fin n → ℝ) := fun s ↦ WithLp.toLp ⊤ (w s)
  let M_z : ℝ := 2 * (‖WithLp.toLp ⊤ (z 0)‖ + signalEssSupNormOn (Icc 0 t) wTop / k₀)
  have hMz_nn : 0 ≤ M_z := by
    have := signalEssSupNormOn_nonneg (Icc 0 t) wTop
    dsimp [M_z]; positivity
  have hx_iss := iss_bound_x_caratheodory hd hMz_nn ht hx_coord_cont
    (hz_cont.mono Icc_subset_Ici_self) hxShift_ac (hcas_ae.mono fun _ h ↦ h.1)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hz_bound_all s hs) zero_le_two)
  -- Step 3: Bound `|z(0)|_∞` by `(1 + 2c) |ξ(0)|_∞` and conclude
  let ξ₀ := WithLp.toLp ⊤ (lumpedError e (v₀ 0) (x 0) (fun j ↦ v j 0))
  have hx0_le : ‖WithLp.toLp ⊤ (x 0 - e)‖ ≤ ‖ξ₀‖ := by
    rw [norm_top_lumpedError_eq_max]; exact le_max_left _ _
  have hv0_le : ‖WithLp.toLp ⊤ (fun j ↦ v j 0 - v₀ 0)‖ ≤ ‖ξ₀‖ := by
    rw [norm_top_lumpedError_eq_max]; exact le_max_right _ _
  have hz0_le : ‖WithLp.toLp ⊤ (z 0)‖ ≤ (1 + 2 * c) * ‖ξ₀‖ := by
    rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    have hvj : |v j 0 - v₀ 0| ≤ ‖ξ₀‖ := by
      have h1 : |v j 0 - v₀ 0| ≤ ‖WithLp.toLp ⊤ (fun l ↦ v l 0 - v₀ 0)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun l ↦ v l 0 - v₀ 0) j
      exact h1.trans hv0_le
    have hdj : |dEval d (x 0) j| ≤ 2 * c * ‖ξ₀‖ :=
      (abs_dEval_le_two_mul_c hd.toIsContractiveFormation (x 0) j).trans
        (mul_le_mul_of_nonneg_left hx0_le (by positivity))
    have hzj : |z 0 j| ≤ |v j 0 - v₀ 0| + |dEval d (x 0) j| := by
      have heq : z 0 j = (v j 0 - v₀ 0) - dEval d (x 0) j := by
        dsimp only [z]
        rw [zCoord_def, desiredVel_def]
        ring
      rw [heq]; exact abs_sub _ _
    simp only [Real.norm_eq_abs]
    linarith
  have hxi_coord : |x t i - e i| ≤ ‖WithLp.toLp ⊤ (x t - e)‖ := by
    rw [PiLp.norm_toLp]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x t - e) i
  have hexp_x : Real.exp (-η * t) * ‖WithLp.toLp ⊤ (x 0 - e)‖ ≤ ‖ξ₀‖ := by
    calc Real.exp (-η * t) * ‖WithLp.toLp ⊤ (x 0 - e)‖ ≤ 1 * ‖WithLp.toLp ⊤ (x 0 - e)‖ :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) ht))
            (norm_nonneg _)
      _ = ‖WithLp.toLp ⊤ (x 0 - e)‖ := one_mul _
      _ ≤ ‖ξ₀‖ := hx0_le
  have hMz_div : M_z / η ≤
      (2 * (1 + 2 * c) / η) * ‖ξ₀‖ + (2 / (η * k₀)) * signalEssSupNormOn (Icc 0 t) wTop := by
    dsimp [M_z]
    have h1 : 2 * ‖WithLp.toLp ⊤ (z 0)‖ / η ≤ (2 * (1 + 2 * c) / η) * ‖ξ₀‖ := by
      calc 2 * ‖WithLp.toLp ⊤ (z 0)‖ / η
          ≤ 2 * ((1 + 2 * c) * ‖ξ₀‖) / η :=
            div_le_div_of_nonneg_right (by linarith) hη.le
        _ = (2 * (1 + 2 * c) / η) * ‖ξ₀‖ := by ring
    have h2 : 2 * (signalEssSupNormOn (Icc 0 t) wTop / k₀) / η =
        (2 / (η * k₀)) * signalEssSupNormOn (Icc 0 t) wTop := by
      field_simp [hη.ne', hk₀.ne']
    have hsplit : (2 * (‖WithLp.toLp ⊤ (z 0)‖ + signalEssSupNormOn (Icc 0 t) wTop / k₀)) / η =
        2 * ‖WithLp.toLp ⊤ (z 0)‖ / η + 2 * (signalEssSupNormOn (Icc 0 t) wTop / k₀) / η := by ring
    linarith
  linarith

end Theorem4StringStability

section Remark7LinearWitness

/-- Linear heterogeneous formation mapping (`Remark 7`, `platoon.tex:L937-952`):
`d_i(a, b) = ℓ_i^p (a - e_i) - ℓ_i^f (b - e_{i+1})` (with `ℓ_i^f = 0` at `i = n - 1`). -/
@[expose] def linearHeterogeneousMap {n : ℕ} (ℓp ℓf e : Fin n → ℝ) (i : Fin n) (a b : ℝ) : ℝ :=
  ℓp i * (a - e i) - (if i.1 + 1 < n then ℓf i else 0) * (b - nextCoord e i)

private lemma dPartial₁_linearHeterogeneousMap {n : ℕ} (ℓp ℓf e : Fin n → ℝ)
    (i : Fin n) (a b : ℝ) :
    dPartial₁ (linearHeterogeneousMap ℓp ℓf e) i a b = ℓp i := by
  have h1 : HasDerivAt (fun u ↦ linearHeterogeneousMap ℓp ℓf e i u b) (ℓp i * 1 - 0) a := by
    dsimp [linearHeterogeneousMap]
    exact ((((hasDerivAt_id a).sub_const (e i)).const_mul (ℓp i)).sub_const _).congr_deriv
      (by ring)
  rw [dPartial₁_def, h1.deriv]
  ring

private lemma dPartial₂_linearHeterogeneousMap {n : ℕ} (ℓp ℓf e : Fin n → ℝ)
    (i : Fin n) (a b : ℝ) :
    dPartial₂ (linearHeterogeneousMap ℓp ℓf e) i a b =
      -(if i.1 + 1 < n then ℓf i else 0) := by
  have h2 : HasDerivAt (fun w ↦ linearHeterogeneousMap ℓp ℓf e i a w)
      (0 - (if i.1 + 1 < n then ℓf i else 0) * 1) b := by
    dsimp [linearHeterogeneousMap]
    exact (hasDerivAt_const b _).sub (((hasDerivAt_id b).sub_const _).const_mul _)
  rw [dPartial₂_def, h2.deriv]
  ring

/-- **Remark 7 (`platoon.tex:L937-952`)**: for linear spacing mappings with `ℓ_i^p > 0`,
`ℓ_i^f > 0`, `ℓ_0^p - ℓ_0^f ≥ η > 0`, and increasing predecessor-minus-follower sensitivity
`(ℓ_i^p - ℓ_i^f) + η ≤ ℓ_{i+1}^p - ℓ_{i+1}^f`, `linearHeterogeneousMap` satisfies
`IsHeterogeneousContractiveFormation` (`\eqref{eq:cntjx1}`). -/
theorem linearHeterogeneous_isHeterogeneousContractiveFormation {n : ℕ} [NeZero n]
    {ℓp ℓf e : Fin n → ℝ} {η : ℝ} (hη : 0 < η)
    (hℓp : ∀ i, 0 < ℓp i) (hℓf : ∀ i, 0 < ℓf i)
    (hfirst : ∀ (i : Fin n), i.1 = 0 → η ≤ ℓp i - (if i.1 + 1 < n then ℓf i else 0))
    (hstep : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      (ℓp i - ℓf i) + η ≤ ℓp ⟨i.1 + 1, hi⟩ - (if i.1 + 2 < n then ℓf ⟨i.1 + 1, hi⟩ else 0)) :
    IsHeterogeneousContractiveFormation (linearHeterogeneousMap ℓp ℓf e) e η
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ max (ℓp i) (ℓf i)) where
  eta_pos := hη
  c_pos := by
    have h0 := hℓp ⟨0, NeZero.pos n⟩
    have hle := Finset.le_sup' (fun i ↦ max (ℓp i) (ℓf i)) (Finset.mem_univ ⟨0, NeZero.pos n⟩)
    exact lt_of_lt_of_le (lt_of_lt_of_le h0 (le_max_left _ _)) hle
  eq_zero i := by simp [linearHeterogeneousMap]
  diff i := by unfold linearHeterogeneousMap; fun_prop
  cont_partial₁ i := by
    have hfun : (fun p : ℝ × ℝ ↦ dPartial₁ (linearHeterogeneousMap ℓp ℓf e) i p.1 p.2) =
        fun _ ↦ ℓp i := funext fun p ↦ dPartial₁_linearHeterogeneousMap ℓp ℓf e i p.1 p.2
    rw [hfun]; exact continuous_const
  cont_partial₂ i := by
    have hfun : (fun p : ℝ × ℝ ↦ dPartial₂ (linearHeterogeneousMap ℓp ℓf e) i p.1 p.2) =
        fun _ ↦ -(if i.1 + 1 < n then ℓf i else 0) :=
      funext fun p ↦ dPartial₂_linearHeterogeneousMap ℓp ℓf e i p.1 p.2
    rw [hfun]; exact continuous_const
  last_indep i hi a b := by
    have hnot : ¬i.1 + 1 < n := by omega
    simp [linearHeterogeneousMap, hnot]
  partial₁_pos i a b := by
    rw [dPartial₁_linearHeterogeneousMap]
    exact hℓp i
  partial₂_neg i hi a b := by
    rw [dPartial₂_linearHeterogeneousMap]
    simp only [hi, ↓reduceIte]
    linarith [hℓf i]
  sum_ge i a b := by
    rw [dPartial₁_linearHeterogeneousMap, dPartial₂_linearHeterogeneousMap]
    suffices hdiff : ∀ (k : ℕ) (i : Fin n),
        i.1 = k → η ≤ ℓp i - (if i.1 + 1 < n then ℓf i else 0) by
      have := hdiff i.1 i rfl
      linarith
    intro k
    induction k with
    | zero =>
      intro i hk
      exact hfirst i hk
    | succ k ih =>
      intro i hk
      have hk_lt : k < n := by omega
      let ipred : Fin n := ⟨k, hk_lt⟩
      have hih : η ≤ ℓp ipred - (if ipred.1 + 1 < n then ℓf ipred else 0) := ih ipred rfl
      have hst := hstep ipred (by dsimp [ipred]; omega)
      have hipred_succ : (⟨ipred.1 + 1, by dsimp [ipred]; omega⟩ : Fin n) = i := by
        ext; dsimp [ipred]; omega
      rw [hipred_succ] at hst
      dsimp only [ipred] at hst
      have hipred_lt : ipred.1 + 1 < n := by dsimp [ipred]; omega
      simp only [hipred_lt, ↓reduceIte] at hih
      have hlt2 : (k + 2 < n) ↔ (i.1 + 1 < n) := by omega
      by_cases h1' : i.1 + 1 < n
      · have h2' : k + 2 < n := hlt2.mpr h1'
        simp only [h1', h2', ↓reduceIte] at hst ⊢
        linarith
      · have h2' : ¬k + 2 < n := fun h ↦ h1' (hlt2.mp h)
        simp only [h1', h2', ↓reduceIte] at hst ⊢
        linarith
  partial₁_abs_le i a b := by
    rw [dPartial₁_linearHeterogeneousMap, abs_of_pos (hℓp i)]
    exact le_trans (le_max_left _ _)
      (Finset.le_sup' (fun j ↦ max (ℓp j) (ℓf j)) (Finset.mem_univ i))
  partial₂_abs_le i a b := by
    rw [dPartial₂_linearHeterogeneousMap]
    have hle := le_trans (le_max_right (ℓp i) (ℓf i))
      (Finset.le_sup' (fun j ↦ max (ℓp j) (ℓf j)) (Finset.mem_univ i))
    have := hℓf i
    split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  first_sum_ge i hi a b := by
    rw [dPartial₁_linearHeterogeneousMap, dPartial₂_linearHeterogeneousMap]
    have hf := hfirst i hi
    linarith
  step_sum_ge i hi a b b' := by
    rw [dPartial₁_linearHeterogeneousMap, dPartial₂_linearHeterogeneousMap,
      dPartial₁_linearHeterogeneousMap, dPartial₂_linearHeterogeneousMap]
    simp only [hi, ↓reduceIte]
    have hst := hstep i hi
    by_cases h2'' : i.1 + 1 + 1 < n
    · simp only [h2'', ↓reduceIte] at hst ⊢
      linarith
    · simp only [h2'', ↓reduceIte] at hst ⊢
      linarith

/-- Non-vacuity witness for every fixed `n ≥ 1`: `IsHeterogeneousContractiveFormation` is
jointly satisfiable with `η = 1 / 2 > 0` and `c > 0` using `ℓp i = i + 1` and `ℓf i = 1 / 2`. -/
theorem isHeterogeneousContractiveFormation_nonvacuous (n : ℕ) [NeZero n] :
    ∃ (d : Fin n → ℝ → ℝ → ℝ) (e : Fin n → ℝ) (η c : ℝ),
      0 < η ∧ 0 < c ∧ IsHeterogeneousContractiveFormation d e η c := by
  let ℓp : Fin n → ℝ := fun i ↦ (i.1 : ℝ) + 1
  let ℓf : Fin n → ℝ := fun _ ↦ 1 / 2
  let e : Fin n → ℝ := fun _ ↦ 1
  have hhd := linearHeterogeneous_isHeterogeneousContractiveFormation
    (ℓp := ℓp) (ℓf := ℓf) (e := e) (η := 1 / 2)
    (by norm_num) (fun i ↦ by dsimp [ℓp]; positivity) (fun _ ↦ by dsimp [ℓf]; norm_num)
    (fun i hi ↦ by
      dsimp [ℓp, ℓf]
      rw [hi]
      split_ifs <;> norm_num)
    (fun i hi ↦ by
      dsimp [ℓp, ℓf]
      push_cast
      split_ifs <;> linarith)
  exact ⟨linearHeterogeneousMap ℓp ℓf e, e, 1 / 2, _, by norm_num, hhd.c_pos, hhd⟩

end Remark7LinearWitness

end Papers.arxiv_2212_07927
