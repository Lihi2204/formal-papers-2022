module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Hao Cheng, Xiaoxiao Geng, "An
   inverse random source problem for the Helium production-diffusion equation driven by a
   fractional Brownian motion", arXiv:2206.02359, https://arxiv.org/abs/2206.02359. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.Quadrature.Simpson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2206_02359.FbmIntegral
public import Papers.arxiv_2206_02359.SphericalBasis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Numerical Finite-Difference Discretization, Quadrature, and Spectral Truncation

This module formalizes Section 5 of Jing Li, Hao Cheng, and Xiaoxiao Geng, *"An inverse random
source problem for the Helium production-diffusion equation driven by a fractional Brownian
motion"* (`arXiv:2206.02359v1`):

1. **Grid discretization and relative noise model**: step sizes `timeStep`, `radialStep`, nodes
   `timeNode`, `radialNode`, and relative disturbance `noisyData u η ε = u + ε * u * (2 * η - 1)`.
2. **Backward-Euler / central-difference scheme and tridiagonal system**: discrete residual
   `fdResidual`, tridiagonal matrix `fdMatrix`, and right-hand side `fdRhs` for Eq (5.1),
   algebraic equivalence with `fdMatrix *ᵥ U = fdRhs`, strict row diagonal dominance with uniform
   margin `hᵣ² / hₜ`, invertibility, and Varah's `ℓ_∞` inverse stability bound.
3. **Composite Simpson quadrature**: `compositeSimpson` on `K` subintervals with fourth-derivative
   error bound `(b - a)⁵ / (2880 * K⁴) * M`.
4. **Spectral truncation and test source profiles**: truncated spectral reconstructions
   `truncatedSourceF` and `truncatedSourceGSq` (Eqs (5.2)–(5.3)) and square-integrability and
   non-degeneracy in `RadialL2 Real.pi` of the three source profiles from Examples 1–3.

## Main declarations

* `Papers.arxiv_2206_02359.timeStep`, `Papers.arxiv_2206_02359.radialStep`,
  `Papers.arxiv_2206_02359.timeNode`, `Papers.arxiv_2206_02359.radialNode`,
  `Papers.arxiv_2206_02359.noisyData`, `Papers.arxiv_2206_02359.abs_noisyData_sub_le`.
* `Papers.arxiv_2206_02359.fdResidual`, `Papers.arxiv_2206_02359.fdMatrix`,
  `Papers.arxiv_2206_02359.fdRhs`,
  `Papers.arxiv_2206_02359.fdResidual_eq_zero_iff_fdMatrix_mulVec`,
  `Papers.arxiv_2206_02359.rowDomMargin_fdMatrix_ge`,
  `Papers.arxiv_2206_02359.isStrictlyRowDiagDominant_fdMatrix`,
  `Papers.arxiv_2206_02359.isUnit_fdMatrix`,
  `Papers.arxiv_2206_02359.norm_inv_fdMatrix_mulVec_le`.
* `Papers.arxiv_2206_02359.compositeSimpson`,
  `Papers.arxiv_2206_02359.abs_compositeSimpson_sub_integral_le`.
* `Papers.arxiv_2206_02359.truncatedSourceF`,
  `Papers.arxiv_2206_02359.truncatedSourceGSq`,
  `Papers.arxiv_2206_02359.truncatedSourceGSq_rankOne`,
  `Papers.arxiv_2206_02359.example1Source`, `Papers.arxiv_2206_02359.example2Source`,
  `Papers.arxiv_2206_02359.example3Source`.

## Source correspondence

* Section 5, synthetic noisy data `u^δ(r, T)` and uniform grid step sizes `hₜ`, `hᵣ`.
* Section 5, Eq (5.1), backward-Euler / central-difference scheme and tridiagonal matrix `A`.
* Section 5, Eqs (5.2)–(5.3), `N₁`-term spectral truncation and composite Simpson quadrature.
* Section 5, Examples 1–3, smooth, piecewise linear, and piecewise constant source profiles.
-/

open Finset MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2206_02359

/-! ### Grid discretization and relative noise model -/

/-- Uniform temporal step size `hₜ = T / M`. -/
public noncomputable def timeStep (T : ℝ) (M : ℕ) : ℝ :=
  T / M

/-- Uniform radial step size `hᵣ = R₀ / N`. -/
public noncomputable def radialStep (R₀ : ℝ) (N : ℕ) : ℝ :=
  R₀ / N

/-- Temporal grid node `tₙ = n * hₜ`. -/
public noncomputable def timeNode (T : ℝ) (M n : ℕ) : ℝ :=
  (n : ℝ) * timeStep T M

/-- Radial grid node `rᵢ = i * hᵣ`. -/
public noncomputable def radialNode (R₀ : ℝ) (N i : ℕ) : ℝ :=
  (i : ℝ) * radialStep R₀ N

/-- Strict positivity of `timeStep T M` when `0 < T` and `0 < M`. -/
public theorem timeStep_pos {T : ℝ} {M : ℕ} (hT : 0 < T) (hM : 0 < M) :
    0 < timeStep T M :=
  div_pos hT (Nat.cast_pos.mpr hM)

/-- Strict positivity of `radialStep R₀ N` when `0 < R₀` and `0 < N`. -/
public theorem radialStep_pos {R₀ : ℝ} {N : ℕ} (hR₀ : 0 < R₀) (hN : 0 < N) :
    0 < radialStep R₀ N :=
  div_pos hR₀ (Nat.cast_pos.mpr hN)

/-- Initial temporal node `t₀ = 0`. -/
@[simp] public theorem timeNode_zero (T : ℝ) (M : ℕ) :
    timeNode T M 0 = 0 := by
  simp [timeNode]

/-- Final temporal node `t_M = T` when `M ≠ 0`. -/
public theorem timeNode_self (T : ℝ) {M : ℕ} (hM : M ≠ 0) :
    timeNode T M M = T := by
  simp [timeNode, timeStep, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).mpr hM)]

/-- Initial radial node `r₀ = 0`. -/
@[simp] public theorem radialNode_zero (R₀ : ℝ) (N : ℕ) :
    radialNode R₀ N 0 = 0 := by
  simp [radialNode]

/-- Outer radial node `r_N = R₀` when `N ≠ 0`. -/
public theorem radialNode_self (R₀ : ℝ) {N : ℕ} (hN : N ≠ 0) :
    radialNode R₀ N N = R₀ := by
  simp [radialNode, radialStep, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).mpr hN)]

/-- Synthetic noisy observation `u^δ = u + ε * u * (2 * η - 1)` for `η ∈ [0, 1]`. -/
public def noisyData (u η ε : ℝ) : ℝ :=
  u + ε * u * (2 * η - 1)

/-- Perturbation identity `noisyData u η ε - u = ε * u * (2 * η - 1)`. -/
@[simp] public theorem noisyData_sub_self (u η ε : ℝ) :
    noisyData u η ε - u = ε * u * (2 * η - 1) := by
  simp [noisyData]

/-- Relative noise bound `|noisyData u η ε - u| ≤ |ε| * |u|` whenever `η ∈ [0, 1]`. -/
public theorem abs_noisyData_sub_le {u η ε : ℝ} (hη : η ∈ Set.Icc 0 1) :
    |noisyData u η ε - u| ≤ |ε| * |u| := by
  rw [noisyData_sub_self, abs_mul, abs_mul]
  have h1 : |2 * η - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hη.1], by linarith [hη.2]⟩
  calc |ε| * |u| * |2 * η - 1| ≤ |ε| * |u| * 1 := by gcongr
    _ = |ε| * |u| := mul_one _

/-! ### Backward-Euler / central-difference scheme and tridiagonal system -/

/-- Extension of an interior vector `U : Fin (N - 1) → ℝ` by left boundary value `uLeft` at `0`
and right boundary value `uRight` at indices `≥ N`. -/
@[expose] public def extendBoundary {N : ℕ} (uLeft uRight : ℝ) (U : Fin (N - 1) → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then uLeft
  else if hk : k - 1 < N - 1 then U ⟨k - 1, hk⟩
  else uRight

/-- Left boundary value `extendBoundary uLeft uRight U 0 = uLeft`. -/
@[simp] public theorem extendBoundary_zero {N : ℕ} (uLeft uRight : ℝ) (U : Fin (N - 1) → ℝ) :
    extendBoundary uLeft uRight U 0 = uLeft := rfl

/-- Interior evaluation `extendBoundary uLeft uRight U (i + 1) = U i` for `i : Fin (N - 1)`. -/
@[simp] public theorem extendBoundary_succ {N : ℕ} (uLeft uRight : ℝ) (U : Fin (N - 1) → ℝ)
    (i : Fin (N - 1)) :
    extendBoundary uLeft uRight U ((i : ℕ) + 1) = U i := by
  simp [extendBoundary, i.isLt]

/-- Right boundary value `extendBoundary uLeft uRight U N = uRight` when `1 ≤ N`. -/
public theorem extendBoundary_self {N : ℕ} (hN : 1 ≤ N) (uLeft uRight : ℝ) (U : Fin (N - 1) → ℝ) :
    extendBoundary uLeft uRight U N = uRight := by
  have h0 : N ≠ 0 := by omega
  simp [extendBoundary, h0]

/-- Pointwise residual of the backward-Euler / central-difference scheme Eq (5.1) at interior
radial index `i : Fin (N - 1)` (corresponding to `r_{i+1} = (i + 1) * hᵣ`). -/
public noncomputable def fdResidual {N : ℕ} (hᵣ hₜ aₙ hₙ ΔBₙ uLeft uRight : ℝ)
    (uPrev fVec gVec U : Fin (N - 1) → ℝ) (i : Fin (N - 1)) : ℝ :=
  let u := extendBoundary uLeft uRight U
  let m := (i : ℕ) + 1
  let rₘ := (m : ℝ) * hᵣ
  (u m - uPrev i) / hₜ -
    (aₙ * ((u (m + 1) - 2 * u m + u (m - 1)) / hᵣ ^ 2 +
      (2 / rₘ) * ((u (m + 1) - u (m - 1)) / (2 * hᵣ))) +
      fVec i * hₙ + gVec i * (ΔBₙ / hₜ))

/-- Tridiagonal system matrix `A` of size `(N - 1) × (N - 1)` for the backward-Euler /
central-difference discretization on `(0, R₀)`. -/
public noncomputable def fdMatrix (N : ℕ) (hᵣ hₜ aₙ : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then hᵣ ^ 2 / hₜ + 2 * aₙ
    else if (j : ℕ) = (i : ℕ) + 1 then -aₙ * (1 / ((i : ℝ) + 1) + 1)
    else if (i : ℕ) = (j : ℕ) + 1 then aₙ * (1 / ((i : ℝ) + 1) - 1)
    else 0

/-- Right-hand side vector of the linear system `fdMatrix N hᵣ hₜ aₙ *ᵥ U = fdRhs ...`,
incorporating previous-step values, source terms, and boundary contributions. -/
public noncomputable def fdRhs {N : ℕ} (hᵣ hₜ aₙ hₙ ΔBₙ uLeft uRight : ℝ)
    (uPrev fVec gVec : Fin (N - 1) → ℝ) (i : Fin (N - 1)) : ℝ :=
  (hᵣ ^ 2 / hₜ) * uPrev i + hᵣ ^ 2 * (fVec i * hₙ) + (hᵣ ^ 2 / hₜ) * (gVec i * ΔBₙ) +
    (if (i : ℕ) = 0 then -aₙ * (1 / ((i : ℝ) + 1) - 1) * uLeft else 0) +
    (if (i : ℕ) + 1 = N - 1 then aₙ * (1 / ((i : ℝ) + 1) + 1) * uRight else 0)

private lemma fdMatrix_diag (N : ℕ) (hᵣ hₜ aₙ : ℝ) (i : Fin (N - 1)) :
    fdMatrix N hᵣ hₜ aₙ i i = hᵣ ^ 2 / hₜ + 2 * aₙ := by
  simp [fdMatrix]

private lemma fdMatrix_super (N : ℕ) (hᵣ hₜ aₙ : ℝ) (i : Fin (N - 1))
    (hi : (i : ℕ) + 1 < N - 1) :
    fdMatrix N hᵣ hₜ aₙ i ⟨(i : ℕ) + 1, hi⟩ = -aₙ * (1 / ((i : ℝ) + 1) + 1) := by
  simp [fdMatrix]

private lemma fdMatrix_sub (N : ℕ) (hᵣ hₜ aₙ : ℝ) (i : Fin (N - 1))
    (hi : 0 < (i : ℕ)) :
    fdMatrix N hᵣ hₜ aₙ i ⟨(i : ℕ) - 1, by omega⟩ = aₙ * (1 / ((i : ℝ) + 1) - 1) := by
  have h1 : (i : ℕ) ≠ (i : ℕ) - 1 := by omega
  have h2 : (i : ℕ) - 1 ≠ (i : ℕ) + 1 := by omega
  have h3 : (i : ℕ) = (i : ℕ) - 1 + 1 := by omega
  dsimp only [fdMatrix, Matrix.of_apply]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

private lemma sum_tridiag_erase {N : ℕ} (i : Fin (N - 1)) (g : Fin (N - 1) → ℝ)
    (hg : ∀ j : Fin (N - 1), j ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 →
      (i : ℕ) ≠ (j : ℕ) + 1 → g j = 0) :
    ∑ j ∈ Finset.univ.erase i, g j =
      (if hi0 : 0 < (i : ℕ) then g ⟨(i : ℕ) - 1, by omega⟩ else 0) +
      (if hi1 : (i : ℕ) + 1 < N - 1 then g ⟨(i : ℕ) + 1, hi1⟩ else 0) := by
  let S : Finset (Fin (N - 1)) :=
    (if hi0 : 0 < (i : ℕ) then {⟨(i : ℕ) - 1, by omega⟩} else ∅) ∪
    (if hi1 : (i : ℕ) + 1 < N - 1 then {⟨(i : ℕ) + 1, hi1⟩} else ∅)
  have hsub : S ⊆ Finset.univ.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
    dsimp only [S] at hj
    by_cases hi0 : 0 < (i : ℕ) <;> by_cases hi1 : (i : ℕ) + 1 < N - 1 <;>
      simp only [dite_eq_left, dite_eq_right, hi0, hi1, not_false_eq_true, Finset.mem_union,
        Finset.mem_singleton, Finset.notMem_empty, or_false, false_or] at hj
    · rcases hj with rfl | rfl <;> simp [Fin.ext_iff]; omega
    · subst hj; simp [Fin.ext_iff]; omega
    · subst hj; simp [Fin.ext_iff]
  have hzero : ∀ j ∈ Finset.univ.erase i, j ∉ S → g j = 0 := by
    intro j hj hjS
    refine hg j (Finset.mem_erase.mp hj).1 ?_ ?_
    · intro h1
      apply hjS
      have hi1 : (i : ℕ) + 1 < N - 1 := h1 ▸ j.isLt
      simp only [S, Finset.mem_union, dite_eq_left hi1, Finset.mem_singleton]
      exact Or.inr (Fin.ext h1)
    · intro h2
      apply hjS
      have hi0 : 0 < (i : ℕ) := by omega
      simp only [S, Finset.mem_union, dite_eq_left hi0, Finset.mem_singleton]
      exact Or.inl (Fin.ext (by dsimp; omega))
  rw [← Finset.sum_subset hsub hzero]
  dsimp only [S]
  by_cases hi0 : 0 < (i : ℕ) <;> by_cases hi1 : (i : ℕ) + 1 < N - 1
  · simp only [dite_eq_left hi0, dite_eq_left hi1]
    have hne : (⟨(i : ℕ) - 1, by omega⟩ : Fin (N - 1)) ≠ ⟨(i : ℕ) + 1, hi1⟩ := by
      simp [Fin.ext_iff]
    rw [Finset.sum_union (Finset.disjoint_singleton.mpr hne)]
    simp
  · simp [dite_eq_left hi0, dite_eq_right hi1]
  · simp [dite_eq_right hi0, dite_eq_left hi1]
  · simp [dite_eq_right hi0, dite_eq_right hi1]

private lemma fdMatrix_mulVec_apply (N : ℕ) (hᵣ hₜ aₙ : ℝ) (U : Fin (N - 1) → ℝ)
    (i : Fin (N - 1)) :
    (fdMatrix N hᵣ hₜ aₙ *ᵥ U) i =
      (if hi0 : 0 < (i : ℕ) then
        aₙ * (1 / ((i : ℝ) + 1) - 1) * U ⟨(i : ℕ) - 1, by omega⟩ else 0) +
      (hᵣ ^ 2 / hₜ + 2 * aₙ) * U i +
      (if hi1 : (i : ℕ) + 1 < N - 1 then
        -aₙ * (1 / ((i : ℝ) + 1) + 1) * U ⟨(i : ℕ) + 1, hi1⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    fdMatrix_diag, sum_tridiag_erase i]
  · by_cases hi0 : 0 < (i : ℕ) <;> by_cases hi1 : (i : ℕ) + 1 < N - 1 <;>
      simp only [dite_eq_left, dite_eq_right, hi0, hi1, not_false_eq_true,
        fdMatrix_sub, fdMatrix_super] <;> ring
  · intro j h0 h1 h2
    have h0' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ h0 (Fin.ext h.symm)
    simp [fdMatrix, h0', h1, h2]

/-- Algebraic equivalence between the discrete backward-Euler / central-difference residual
equations Eq (5.1) and the tridiagonal linear system `fdMatrix N hᵣ hₜ aₙ *ᵥ U = fdRhs ...`. -/
public theorem fdResidual_eq_zero_iff_fdMatrix_mulVec {N : ℕ} {hᵣ hₜ : ℝ}
    (hhᵣ : 0 < hᵣ) (hhₜ : 0 < hₜ) (aₙ hₙ ΔBₙ uLeft uRight : ℝ)
    (uPrev fVec gVec U : Fin (N - 1) → ℝ) :
    (∀ i : Fin (N - 1),
      fdResidual hᵣ hₜ aₙ hₙ ΔBₙ uLeft uRight uPrev fVec gVec U i = 0) ↔
      fdMatrix N hᵣ hₜ aₙ *ᵥ U = fdRhs hᵣ hₜ aₙ hₙ ΔBₙ uLeft uRight uPrev fVec gVec := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hr2_ne : hᵣ ^ 2 ≠ 0 := pow_ne_zero 2 hhᵣ.ne'
  have hm_pos : (0 : ℝ) < ((i : ℕ) : ℝ) + 1 := by positivity
  have hprev_eq : extendBoundary uLeft uRight U ((i : ℕ) + 1 - 1) =
      if hi0 : 0 < (i : ℕ) then U ⟨(i : ℕ) - 1, by omega⟩ else uLeft := by
    by_cases hi0 : 0 < (i : ℕ)
    · have hsub : (i : ℕ) + 1 - 1 = (i : ℕ) - 1 + 1 := by omega
      rw [hsub, dite_eq_left hi0]
      exact extendBoundary_succ uLeft uRight U ⟨(i : ℕ) - 1, by omega⟩
    · have hsub : (i : ℕ) + 1 - 1 = 0 := by omega
      rw [hsub, dite_eq_right hi0, extendBoundary_zero]
  have hnext_eq : extendBoundary uLeft uRight U ((i : ℕ) + 1 + 1) =
      if hi1 : (i : ℕ) + 1 < N - 1 then U ⟨(i : ℕ) + 1, hi1⟩ else uRight := by
    by_cases hi1 : (i : ℕ) + 1 < N - 1
    · rw [dite_eq_left hi1]
      exact extendBoundary_succ uLeft uRight U ⟨(i : ℕ) + 1, hi1⟩
    · have h0 : (i : ℕ) + 1 + 1 ≠ 0 := by omega
      have hge : ¬ ((i : ℕ) + 1 + 1 - 1 < N - 1) := by omega
      dsimp only [extendBoundary]
      rw [dite_eq_right hi1, ite_eq_right h0, dite_eq_right hge]
  have hbL : (if (i : ℕ) = 0 then -aₙ * (1 / ((i : ℝ) + 1) - 1) * uLeft else 0) =
      if hi0 : 0 < (i : ℕ) then 0 else -aₙ * (1 / ((i : ℝ) + 1) - 1) * uLeft := by
    by_cases hi0 : 0 < (i : ℕ) <;> simp [hi0, show ((i : ℕ) = 0) ↔ ¬ 0 < (i : ℕ) by omega]
  have hbR : (if (i : ℕ) + 1 = N - 1 then aₙ * (1 / ((i : ℝ) + 1) + 1) * uRight else 0) =
      if hi1 : (i : ℕ) + 1 < N - 1 then 0 else aₙ * (1 / ((i : ℝ) + 1) + 1) * uRight := by
    have := i.isLt
    by_cases hi1 : (i : ℕ) + 1 < N - 1 <;>
      simp [hi1, show ((i : ℕ) + 1 = N - 1) ↔ ¬ ((i : ℕ) + 1 < N - 1) by omega]
  have hscale : hᵣ ^ 2 * fdResidual hᵣ hₜ aₙ hₙ ΔBₙ uLeft uRight uPrev fVec gVec U i =
      (fdMatrix N hᵣ hₜ aₙ *ᵥ U) i - fdRhs hᵣ hₜ aₙ hₙ ΔBₙ uLeft uRight uPrev fVec gVec i := by
    dsimp only [fdResidual]
    rw [extendBoundary_succ, hprev_eq, hnext_eq, fdMatrix_mulVec_apply, fdRhs, hbL, hbR]
    push_cast
    by_cases hi0 : 0 < (i : ℕ) <;> by_cases hi1 : (i : ℕ) + 1 < N - 1 <;>
      simp only [dite_eq_left, dite_eq_right, hi0, hi1, not_false_eq_true] <;>
      field_simp [hhᵣ.ne', hhₜ.ne', hm_pos.ne'] <;> ring
  constructor
  · intro h
    have h0 : hᵣ ^ 2 * fdResidual hᵣ hₜ aₙ hₙ ΔBₙ uLeft uRight uPrev fVec gVec U i = 0 := by
      rw [h, mul_zero]
    rw [hscale, sub_eq_zero] at h0
    exact h0
  · intro h
    have h0 : (fdMatrix N hᵣ hₜ aₙ *ᵥ U) i -
        fdRhs hᵣ hₜ aₙ hₙ ΔBₙ uLeft uRight uPrev fVec gVec i = 0 := sub_eq_zero.mpr h
    rw [← hscale, mul_eq_zero] at h0
    exact h0.resolve_left hr2_ne

private lemma offDiagRowSum_fdMatrix_le (N : ℕ) (hᵣ hₜ : ℝ) {aₙ : ℝ}
    (haₙ : 0 < aₙ) (i : Fin (N - 1)) :
    (fdMatrix N hᵣ hₜ aₙ).offDiagRowSum i ≤ 2 * aₙ := by
  rw [Matrix.offDiagRowSum_def, sum_tridiag_erase i]
  · have hsub (hi0 : 0 < (i : ℕ)) :
        ‖fdMatrix N hᵣ hₜ aₙ i ⟨(i : ℕ) - 1, by omega⟩‖ = aₙ * (1 - 1 / ((i : ℝ) + 1)) := by
      rw [fdMatrix_sub N hᵣ hₜ aₙ i hi0, Real.norm_eq_abs, abs_mul, abs_of_pos haₙ]
      have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
      have hdiv : 1 / ((i : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      rw [abs_of_nonpos (by linarith)]; ring
    have hsup (hi1 : (i : ℕ) + 1 < N - 1) :
        ‖fdMatrix N hᵣ hₜ aₙ i ⟨(i : ℕ) + 1, hi1⟩‖ = aₙ * (1 / ((i : ℝ) + 1) + 1) := by
      rw [fdMatrix_super N hᵣ hₜ aₙ i hi1, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos haₙ,
        abs_of_pos (by positivity)]
    have hpos_div : 0 ≤ 1 / ((i : ℝ) + 1) := by positivity
    by_cases hi0 : 0 < (i : ℕ) <;> by_cases hi1 : (i : ℕ) + 1 < N - 1
    · simp only [dite_eq_left hi0, dite_eq_left hi1, hsub hi0, hsup hi1]; linarith
    · simp only [dite_eq_left hi0, dite_eq_right hi1, hsub hi0]; nlinarith
    · have hi_eq0 : (i : ℕ) = 0 := by omega
      simp only [dite_eq_right hi0, dite_eq_left hi1, hsup hi1]
      rw [hi_eq0]; norm_num; linarith
    · simp only [dite_eq_right hi0, dite_eq_right hi1]; linarith
  · intro j h0 h1 h2
    have h0' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ h0 (Fin.ext h.symm)
    simp [fdMatrix, h0', h1, h2]

/-- Uniform lower bound `hᵣ² / hₜ ≤ (fdMatrix N hᵣ hₜ aₙ).rowDomMargin i` on every row diagonal
dominance margin when `0 < hᵣ`, `0 < hₜ`, and `0 < aₙ`. -/
public theorem rowDomMargin_fdMatrix_ge {N : ℕ} {hᵣ hₜ aₙ : ℝ}
    (hhᵣ : 0 < hᵣ) (hhₜ : 0 < hₜ) (haₙ : 0 < aₙ) (i : Fin (N - 1)) :
    hᵣ ^ 2 / hₜ ≤ (fdMatrix N hᵣ hₜ aₙ).rowDomMargin i := by
  rw [Matrix.rowDomMargin_def, fdMatrix_diag, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith [offDiagRowSum_fdMatrix_le N hᵣ hₜ haₙ i]

/-- Strict row diagonal dominance of `fdMatrix N hᵣ hₜ aₙ` for `0 < hᵣ`, `0 < hₜ`, and `0 < aₙ`. -/
public theorem isStrictlyRowDiagDominant_fdMatrix {N : ℕ} {hᵣ hₜ aₙ : ℝ}
    (hhᵣ : 0 < hᵣ) (hhₜ : 0 < hₜ) (haₙ : 0 < aₙ) :
    (fdMatrix N hᵣ hₜ aₙ).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (by positivity)
    (rowDomMargin_fdMatrix_ge hhᵣ hhₜ haₙ)

/-- Invertibility (`IsUnit`) of the tridiagonal finite-difference matrix `fdMatrix N hᵣ hₜ aₙ`
for `0 < hᵣ`, `0 < hₜ`, and `0 < aₙ`. -/
public theorem isUnit_fdMatrix {N : ℕ} {hᵣ hₜ aₙ : ℝ}
    (hhᵣ : 0 < hᵣ) (hhₜ : 0 < hₜ) (haₙ : 0 < aₙ) :
    IsUnit (fdMatrix N hᵣ hₜ aₙ) :=
  (isStrictlyRowDiagDominant_fdMatrix hhᵣ hhₜ haₙ).isUnit

/-- Varah's `ℓ_∞` inverse stability bound `‖(fdMatrix N hᵣ hₜ aₙ)⁻¹ *ᵥ y‖ ≤ (hₜ / hᵣ²) * ‖y‖`
for `0 < hᵣ`, `0 < hₜ`, and `0 < aₙ`. -/
public theorem norm_inv_fdMatrix_mulVec_le {N : ℕ} {hᵣ hₜ aₙ : ℝ}
    (hhᵣ : 0 < hᵣ) (hhₜ : 0 < hₜ) (haₙ : 0 < aₙ) (y : Fin (N - 1) → ℝ) :
    ‖(fdMatrix N hᵣ hₜ aₙ)⁻¹ *ᵥ y‖ ≤ (hₜ / hᵣ ^ 2) * ‖y‖ := by
  have h := Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin
    (by positivity : 0 < hᵣ ^ 2 / hₜ) (rowDomMargin_fdMatrix_ge hhᵣ hhₜ haₙ) y
  rwa [inv_div] at h

/-! ### Composite Simpson quadrature and fourth-derivative error bound -/

/-- Composite Simpson quadrature approximation of `∫ x in a..b, φ x` over `K` uniform subintervals
of width `h = (b - a) / K`. -/
public noncomputable def compositeSimpson (φ : ℝ → ℝ) (a b : ℝ) (K : ℕ) : ℝ :=
  let h := (b - a) / K
  ∑ k ∈ Finset.range K,
    h * Quadrature.simpsonAvg φ (a + (k : ℝ) * h) (a + ((k + 1 : ℕ) : ℝ) * h)

/-- Composite Simpson quadrature with `K = 0` subintervals vanishes. -/
@[simp] public theorem compositeSimpson_zero (φ : ℝ → ℝ) (a b : ℝ) :
    compositeSimpson φ a b 0 = 0 := by
  simp [compositeSimpson]

/-- Classical fourth-derivative error bound for composite Simpson quadrature:
`|compositeSimpson φ a b K - ∫ x in a..b, φ x| ≤ (b - a)⁵ / (2880 * K⁴) * M`. -/
public theorem abs_compositeSimpson_sub_integral_le {φ : ℝ → ℝ} {a b M : ℝ} {K : ℕ}
    (hK : 0 < K) (hab : a ≤ b) (hcont : ContinuousOn φ (Set.Icc a b))
    (hdiff : ContDiffOn ℝ 4 φ (Set.Ioo a b))
    (hM : ∀ x ∈ Set.Ioo a b, |iteratedDeriv 4 φ x| ≤ M) :
    |compositeSimpson φ a b K - ∫ x in a..b, φ x| ≤
      (b - a) ^ 5 / (2880 * (K : ℝ) ^ 4) * M := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [compositeSimpson]
  · set h : ℝ := (b - a) / K
    let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab_lt) (Nat.cast_pos.mpr hK)
    have hx_mono : Monotone x := fun i j hij ↦ by dsimp only [x]; gcongr
    have hx0 : x 0 = a := by simp [x]
    have hxK : x K = b := by
      simp [x, h, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).mpr hK.ne')]
    have hx_step (k : ℕ) : x (k + 1) - x k = h := by dsimp only [x]; push_cast; ring
    have hx_Icc (k : ℕ) (hk : k ≤ K) : x k ∈ Set.Icc a b :=
      ⟨hx0 ▸ hx_mono (Nat.zero_le k), hxK ▸ hx_mono hk⟩
    have hint_all : IntervalIntegrable φ volume a b :=
      (uIcc_of_le hab ▸ hcont).intervalIntegrable
    have hint_split : ∫ t in a..b, φ t =
        ∑ k ∈ Finset.range K, ∫ t in x k..x (k + 1), φ t := by
      rw [← hx0, ← hxK]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
        hint_all.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hab]; exact hx_Icc k hk.le)
          (by rw [uIcc_of_le hab]; exact hx_Icc (k + 1) hk))).symm
    have hcell (k : ℕ) (hk : k ∈ Finset.range K) :
        |h * Quadrature.simpsonAvg φ (x k) (x (k + 1)) - ∫ t in x k..x (k + 1), φ t| ≤
          h ^ 5 / 2880 * M := by
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hxk_lt : x k < x (k + 1) := by linarith [hx_step k]
      have hsub_c : Set.Icc (x k) (x (k + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (hx_Icc k hk_lt.le).1 (hx_Icc (k + 1) hk_lt).2
      have hsub_o : Set.Ioo (x k) (x (k + 1)) ⊆ Set.Ioo a b :=
        Set.Ioo_subset_Ioo (hx_Icc k hk_lt.le).1 (hx_Icc (k + 1) hk_lt).2
      have hb := Quadrature.abs_mul_simpsonAvg_sub_integral_le_of_iteratedDeriv_four
        hxk_lt (hcont.mono hsub_c) (hdiff.mono hsub_o) (fun t ht ↦ hM t (hsub_o ht))
      rwa [hx_step k] at hb
    have hsum_eq : compositeSimpson φ a b K - ∫ t in a..b, φ t =
        ∑ k ∈ Finset.range K,
          (h * Quadrature.simpsonAvg φ (x k) (x (k + 1)) - ∫ t in x k..x (k + 1), φ t) := by
      dsimp only [compositeSimpson]
      rw [hint_split, ← Finset.sum_sub_distrib]
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    calc |compositeSimpson φ a b K - ∫ t in a..b, φ t|
        = |∑ k ∈ Finset.range K,
            (h * Quadrature.simpsonAvg φ (x k) (x (k + 1)) - ∫ t in x k..x (k + 1), φ t)| := by
          rw [hsum_eq]
      _ ≤ ∑ k ∈ Finset.range K,
            |h * Quadrature.simpsonAvg φ (x k) (x (k + 1)) - ∫ t in x k..x (k + 1), φ t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range K, (h ^ 5 / 2880 * M) := Finset.sum_le_sum hcell
      _ = (K : ℝ) * (h ^ 5 / 2880 * M) := by simp
      _ = (b - a) ^ 5 / (2880 * (K : ℝ) ^ 4) * M := by dsimp only [h]; field_simp [hK_ne]

/-! ### Spectral truncation recovery and numerical test profiles -/

/-- `N₁`-term truncated spectral series `∑_{n < N₁} fCoeff n * ωₙ(r)` from Eq (5.2). -/
public noncomputable def truncatedSourceF (R₀ : ℝ) (N₁ : ℕ) (fCoeff : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N₁, fCoeff n * eigenfun R₀ n r

/-- `N₁`-term truncated double spectral series `∑_{m, n < N₁} gProdCoeff m n * ωₘ(r) * ωₙ(r)`
from Eq (5.3) for reconstructing `g²`. -/
public noncomputable def truncatedSourceGSq (R₀ : ℝ) (N₁ : ℕ)
    (gProdCoeff : ℕ → ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range N₁,
    gProdCoeff m n * eigenfun R₀ m r * eigenfun R₀ n r

/-- Zero-term truncation of `truncatedSourceF` vanishes. -/
@[simp] public theorem truncatedSourceF_zero (R₀ : ℝ) (fCoeff : ℕ → ℝ) (r : ℝ) :
    truncatedSourceF R₀ 0 fCoeff r = 0 := by
  simp [truncatedSourceF]

/-- Zero-term truncation of `truncatedSourceGSq` vanishes. -/
@[simp] public theorem truncatedSourceGSq_zero (R₀ : ℝ) (gProdCoeff : ℕ → ℕ → ℝ) (r : ℝ) :
    truncatedSourceGSq R₀ 0 gProdCoeff r = 0 := by
  simp [truncatedSourceGSq]

/-- Rank-one factorization: when `gProdCoeff m n = c m * c n`, the `N₁`-term double series
`truncatedSourceGSq` equals the square of `truncatedSourceF R₀ N₁ c r`. -/
public theorem truncatedSourceGSq_rankOne (R₀ : ℝ) (N₁ : ℕ) (c : ℕ → ℝ) (r : ℝ) :
    truncatedSourceGSq R₀ N₁ (fun m n ↦ c m * c n) r =
      (truncatedSourceF R₀ N₁ c r) ^ 2 := by
  simp only [truncatedSourceGSq, truncatedSourceF, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Every truncated spectral series `truncatedSourceF R₀ N₁ fCoeff` belongs to `RadialL2 R₀`. -/
public theorem memLp_truncatedSourceF (R₀ : ℝ) (N₁ : ℕ) (fCoeff : ℕ → ℝ) :
    MemLp (truncatedSourceF R₀ N₁ fCoeff) 2 (radialMeasure R₀) := by
  unfold truncatedSourceF
  induction Finset.range N₁ using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    have hstep : (fun r ↦ ∑ k ∈ insert n s, fCoeff k * eigenfun R₀ k r) =
        (fun r ↦ fCoeff n * eigenfun R₀ n r) + (fun r ↦ ∑ k ∈ s, fCoeff k * eigenfun R₀ k r) := by
      ext r; simp [Finset.sum_insert hn]
    rw [hstep]
    exact ((memLp_eigenfun R₀ n).const_mul (fCoeff n)).add ih

/-- Smooth source profile from Example 1: `g(r) = sin(2 r)` on `[0, π]`. -/
public noncomputable def example1Source (r : ℝ) : ℝ :=
  Real.sin (2 * r)

/-- Continuous piecewise linear tent source profile from Example 2 on `[0, π]`. -/
public noncomputable def example2Source (r : ℝ) : ℝ :=
  if r ≤ Real.pi / 4 then 0
  else if r ≤ Real.pi / 2 then 4 * r - Real.pi
  else if r ≤ 3 * Real.pi / 4 then 3 * Real.pi - 4 * r
  else 0

/-- Piecewise constant indicator source profile from Example 3 on `[0, π]`. -/
public noncomputable def example3Source (r : ℝ) : ℝ :=
  Set.indicator (Set.Ioc (Real.pi / 3) (2 * Real.pi / 3)) 1 r

/-- `example1Source` belongs to `RadialL2 Real.pi`. -/
public theorem memLp_example1Source :
    MemLp example1Source 2 (radialMeasure Real.pi) := by
  have hmeas : Measurable example1Source :=
    Real.measurable_sin.comp (measurable_const.mul measurable_id)
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _

/-- `example2Source` belongs to `RadialL2 Real.pi`. -/
public theorem memLp_example2Source :
    MemLp example2Source 2 (radialMeasure Real.pi) := by
  have hmeas : Measurable example2Source := by
    unfold example2Source
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic ((measurable_const.mul measurable_id).sub measurable_const)
        (Measurable.ite measurableSet_Iic
          (measurable_const.sub (measurable_const.mul measurable_id)) measurable_const))
  refine MemLp.of_bound hmeas.aestronglyMeasurable (2 * Real.pi)
    (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs]; unfold example2Source
  split_ifs with h1 h2 h3
  · simp [Real.pi_nonneg]
  · rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_pos]
  · rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_pos]
  · simp [Real.pi_nonneg]

/-- `example3Source` belongs to `RadialL2 Real.pi`. -/
public theorem memLp_example3Source :
    MemLp example3Source 2 (radialMeasure Real.pi) := by
  have hmeas : Measurable example3Source := measurable_const.indicator measurableSet_Ioc
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs]; unfold example3Source; rw [Set.indicator_apply]
  split_ifs <;> norm_num

private lemma norm_toLp_ne_zero_of_continuousOn_Ioo {g : ℝ → ℝ}
    (hg : MemLp g 2 (radialMeasure Real.pi)) {a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ Set.Ioc 0 Real.pi)
    (hcont : ContinuousOn g (Set.Ioo a b)) (hpos : ∀ r ∈ Set.Ioo a b, 0 < g r) :
    ‖hg.toLp g‖ ≠ 0 := by
  intro hzero
  have hlp0 : hg.toLp g = 0 := norm_eq_zero.mp hzero
  have hae_rad : g =ᵐ[radialMeasure Real.pi] 0 := by
    filter_upwards [hg.coeFn_toLp, Lp.coeFn_zero ℝ 2 (radialMeasure Real.pi)] with r h1 h2
    rw [← h1, hlp0, h2, Pi.zero_apply]
  have hac_vol : volume.restrict (Set.Ioc 0 Real.pi) ≪ radialMeasure Real.pi := by
    refine absolutelyContinuous_withDensity_ofReal (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact sq_pos_of_pos hr.1
  have hae_ioo : ∀ᵐ r ∂volume, r ∈ Set.Ioo a b → g r = 0 := by
    have hae_ioc := hae_rad.filter_mono hac_vol.ae_le
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae_ioc
    filter_upwards [hae_ioc] with r hr hmem
    exact hr (hsub hmem)
  have hopen : IsOpen (Set.Ioo a b ∩ g ⁻¹' {0}ᶜ) :=
    hcont.isOpen_inter_preimage isOpen_Ioo isOpen_ne
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hmeas_pos : 0 < volume (Set.Ioo a b ∩ g ⁻¹' {0}ᶜ) :=
    hopen.measure_pos volume ⟨(a + b) / 2, hmid, (hpos _ hmid).ne'⟩
  have hmeas_zero : volume (Set.Ioo a b ∩ g ⁻¹' {0}ᶜ) = 0 := by
    refine measure_mono_null (s := Set.Ioo a b ∩ g ⁻¹' {0}ᶜ) ?_ (ae_iff.mp hae_ioo)
    intro _ hr himp
    exact hr.2 (himp hr.1)
  exact hmeas_pos.ne' hmeas_zero

/-- `example1Source` represents a nonzero element of `RadialL2 Real.pi`. -/
public theorem norm_toLp_example1Source_ne_zero :
    ‖memLp_example1Source.toLp example1Source‖ ≠ 0 :=
  norm_toLp_ne_zero_of_continuousOn_Ioo memLp_example1Source
    (a := 0) (b := Real.pi / 2) (half_pos Real.pi_pos)
    (fun _ hr ↦ ⟨hr.1, hr.2.le.trans (half_le_self Real.pi_nonneg)⟩)
    (by unfold example1Source; fun_prop)
    (fun _ hr ↦ Real.sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) (by linarith [hr.2]))

/-- `example2Source` represents a nonzero element of `RadialL2 Real.pi`. -/
public theorem norm_toLp_example2Source_ne_zero :
    ‖memLp_example2Source.toLp example2Source‖ ≠ 0 :=
  norm_toLp_ne_zero_of_continuousOn_Ioo memLp_example2Source
    (a := Real.pi / 4) (b := Real.pi / 2) (by linarith [Real.pi_pos])
    (fun _ hr ↦ ⟨by linarith [Real.pi_pos, hr.1], hr.2.le.trans (half_le_self Real.pi_nonneg)⟩)
    (ContinuousOn.congr (f := fun r ↦ 4 * r - Real.pi) (by fun_prop) fun _ hr ↦ by
      simp [example2Source, not_le.mpr hr.1, hr.2.le])
    (fun _ hr ↦ by
      simp only [example2Source, not_le.mpr hr.1, ↓reduceIte, hr.2.le]; linarith [hr.1])

/-- `example3Source` represents a nonzero element of `RadialL2 Real.pi`. -/
public theorem norm_toLp_example3Source_ne_zero :
    ‖memLp_example3Source.toLp example3Source‖ ≠ 0 :=
  norm_toLp_ne_zero_of_continuousOn_Ioo memLp_example3Source
    (a := Real.pi / 3) (b := 2 * Real.pi / 3) (by linarith [Real.pi_pos])
    (fun _ hr ↦ ⟨by linarith [Real.pi_pos, hr.1], by linarith [Real.pi_pos, hr.2]⟩)
    (ContinuousOn.congr (f := fun _ ↦ (1 : ℝ)) continuousOn_const fun _ hr ↦ by
      simp [example3Source, Set.Ioo_subset_Ioc_self hr])
    (fun _ hr ↦ by simp [example3Source, Set.Ioo_subset_Ioc_self hr])

end Papers.arxiv_2206_02359
