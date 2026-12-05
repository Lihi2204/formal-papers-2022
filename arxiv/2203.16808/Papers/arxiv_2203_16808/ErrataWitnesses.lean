/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import Papers.arxiv_2203_16808.Defs
public import Papers.arxiv_2203_16808.NearIdentityShift
public import Papers.arxiv_2203_16808.NearIdentityBounds
public import Papers.arxiv_2203_16808.SourceSeekingSetup
public import Papers.arxiv_2203_16808.SourceSeekingEmbedding
public import Papers.arxiv_2203_16808.SourceSeekingAveraging

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compiling Counterexamples and Repairs for Source Discrepancies (`arXiv:2203.16808v1`)

Machine-checked counterexamples on genuine carriers satisfying all standing and local
assumptions of Abdelgalil, Eldesoukey, and Taha, *Singularly Perturbed Averaging with Application
to Bio-Inspired 3D Source Seeking* (`arXiv:2203.16808v1`, `2022-03-31`,
`3d_source_seeking.tex`), together with the corresponding sharp
repaired statements documented in `README.md#formalization-notes`:

1. **Erratum 1 (`\thlabel{asmp:A}`, Assumption 2.1(2), line 105)**: codomain typo
   `\mathbb{R}^n` instead of `\mathbb{R}^m` for `g_i` (`erratum_asmpA_codomain_n_ne_m`).
2. **Erratum 2 (, line 253)**: reversed cross-product order
   `(1/4) Q^\top \nabla c(p) \times e_1` instead of `(1/4) e_1 \times (Q^\top \nabla c(p))`,
   yielding `\bar{\Lambda} \times e_1 = -(1/4)(I - e_1 e_1^\top) Q^\top \nabla c(p)` with sign
   opposite to lines 242 and 273 and to the true second-order averaged rotational field
   (`erratum_avg_rot_vel_sign_counterexample`).
3. **Erratum 3 (`\thlabel{asmp:B}`, Assumption 3.1, line 187)**: `\forall p \in \mathbb{R}^n`
   instead of `\mathbb{R}^3`, and unoriented radial unboundedness `|c(p)| → ∞` allowing convex
   paraboloids `c(p) = ‖p‖²` where trajectories diverge exponentially
   (`erratum_asmpB_unoriented_coercivity_counterexample`).
4. **Erratum 4 (–, lines 360–391)**:
   evaluating `\varphi_i, v_i, h_i` at `\tau = \omega(t - t_0)` instead of
   `\theta = \tau + \omega t_0` breaks trajectory equivalence whenever `t_0 ≠ 0`
   (`erratum_shifted_phase_t0_counterexample`).
5. **Erratum 5 (, line 388)**: `h_2` evaluates
   `\partial_w g_1(x, w, \tau)|_{w = \varphi_0(x)}` at `\varphi_0(x)` instead of `z + \varphi_0(x)`,
   producing a nonzero residual in `h_2` and an `O(\varepsilon^{-1})` term in `h_3` while
   `\varepsilon^3 h_3` stays `O(\varepsilon^2)` (`erratum_h2_partial_w_g1_residual`).
-/

@[expose] public section

open Filter Function InnerProductSpace Matrix Metric Set Topology
open scoped Gradient Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2203_16808

open ODE

/-! ### Erratum 1: Assumption 2.1(2) Codomain Typo (`\mathbb{R}^n` vs `\mathbb{R}^m`) -/

/-- **Erratum 1 counterexample (`arXiv:2203.16808v1`, Assumption 2.1(2), line 105)**: in the
rotating-frame 3D source-seeking system (`isRegularSingPert_sourceSeeking`), the slow state
space `E = ℝ³ × ℝ^{3×3}` has real dimension `n = 12` while the fast filter state space `F = ℝ²`
has real dimension `m = 2` (`n ≠ m`), so `g_i` takes values in `F` (`ℝ^m`), not `E` (`ℝ^n`). -/
theorem erratum_asmpA_codomain_n_ne_m :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ) ≠
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
    IsRegularSingPert
      (sourceSingPertF1 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)))
      (sourceSingPertF2 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)))
      (sourceSingPertF3 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)))
      (sourceSingPertG1 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)))
      (sourceSingPertG2 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)))
      (sourceSingPertG3 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)))
      (sourcePhi0 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)))
      filterA (2 * Real.pi) :=
  ⟨by norm_num [Module.finrank_prod, finrank_euclideanSpace, Module.finrank_matrix,
        Fintype.card_fin],
   isRegularSingPert_sourceSeeking contDiff_const⟩

/-! ### Erratum 2: Reversed Cross-Product Sign (, line 253) -/

/-- **Erratum 2 counterexample (`arXiv:2203.16808v1`, , line 253)**: for
the concave quadratic signal field `c(p) = 0 - (1 / 2) * ‖p - 0‖ ^ 2` (`IsSourceSeekingSignal c 0`)
evaluated at `p₀ = ![0, -4, 0]` (`∇c(p₀) = ![0, 4, 0]`) and `Q₀ = 1 ∈ SO(3)`, the printed angular
velocity formula `\bar{\Lambda}_{\text{printed}}(p₀, Q₀) = (1 / 4) ((Q₀ᵀ ∇c(p₀)) ⨯₃ e₁)` yields
`\bar{\Lambda}_{\text{printed}}(p₀, Q₀) ⨯₃ e₁ = ![0, -1, 0]`, contradicting both the orthogonal
projection `(1 / 4)(I - e₁ e₁ᵀ) Q₀ᵀ ∇c(p₀) = ![0, 1, 0]` claimed at line 273 and the rotational
component of the exact second-order averaged vector field `reducedAvgField` (line 242). Conversely,
the repaired angular velocity `sourceAvgAngVel c p₀ Q₀ = (1 / 4) (e₁ ⨯₃ (Q₀ᵀ ∇c(p₀)))` matches both
`reducedAvgField` and line 273. -/
theorem erratum_avg_rot_vel_sign_counterexample :
    let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ 0 - (1 / 2 : ℝ) * ‖p - 0‖ ^ 2
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -4, 0]
    let Q₀ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Λ_printed : Fin 3 → ℝ := (1 / 4 : ℝ) • ((Q₀ᵀ *ᵥ WithLp.ofLp (gradient c p₀)) ⨯₃ basisVec1)
    let proj_grad : Fin 3 → ℝ :=
      (1 / 4 : ℝ) • (Q₀ᵀ *ᵥ WithLp.ofLp (gradient c p₀) -
        ((Q₀ᵀ *ᵥ WithLp.ofLp (gradient c p₀)) ⬝ᵥ basisVec1) • basisVec1)
    IsSourceSeekingSignal c 0 ∧
      Λ_printed ⨯₃ basisVec1 ≠ proj_grad ∧
      (reducedAvgField (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
        (sourceSingPertF2 c) (sourceSingPertG1 c) (p₀, Q₀)).2 ≠
          Q₀ * TauCeti.crossProductMatrix ℝ Λ_printed ∧
      (reducedAvgField (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
        (sourceSingPertF2 c) (sourceSingPertG1 c) (p₀, Q₀)).2 =
          Q₀ * TauCeti.crossProductMatrix ℝ (sourceAvgAngVel c p₀ Q₀) ∧
      sourceAvgAngVel c p₀ Q₀ ⨯₃ basisVec1 = proj_grad := by
  intro c p₀ Q₀ Λ_printed proj_grad
  have hsig : IsSourceSeekingSignal c 0 := isSourceSeekingSignal_quadratic 0 0
  have hc1 : ContDiff ℝ 1 c := hsig.1.of_le (by decide)
  have hc_eq : c = fun q ↦ -(1 / 2 : ℝ) * ‖q‖ ^ 2 := by
    ext q; simp [c]
  have hgrad_p₀ : gradient c p₀ = -p₀ := by
    have hfd : HasFDerivAt c (toDual ℝ (EuclideanSpace ℝ (Fin 3)) (-p₀)) p₀ := by
      rw [hc_eq]
      refine ((hasStrictFDerivAt_norm_sq p₀).hasFDerivAt.const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
      ext v; simp [nsmul_eq_mul, toDual_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have havg_snd :
      (reducedAvgField (sourcePhi0 c) filterA (2 * Real.pi) (sourceSingPertF1 c)
        (sourceSingPertF2 c) (sourceSingPertG1 c) (p₀, Q₀)).2 =
          Q₀ * TauCeti.crossProductMatrix ℝ (sourceAvgAngVel c p₀ Q₀) := by
    rw [reducedAvgField_sourceSeeking hc1]; rfl
  have hneq_proj : Λ_printed ⨯₃ basisVec1 ≠ proj_grad := by
    intro h_eq
    have h1 := congrFun h_eq 1
    dsimp only [Λ_printed, proj_grad] at h1
    rw [hgrad_p₀] at h1
    dsimp [Q₀, p₀] at h1
    norm_num [basisVec1_def, Matrix.vecHead, Matrix.vecTail, cross_apply, dotProduct,
      Fin.sum_univ_three] at h1
  refine ⟨hsig, hneq_proj, ?_, havg_snd, sourceAvgAngVel_cross_basisVec1 c p₀ Q₀⟩
  rw [havg_snd]
  intro h_mat
  have hvec : sourceAvgAngVel c p₀ Q₀ ⨯₃ basisVec1 = Λ_printed ⨯₃ basisVec1 := by
    have hv := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ basisVec1) h_mat
    simpa only [Q₀, Matrix.one_mul, TauCeti.crossProductMatrix_mulVec] using hv
  exact hneq_proj (hvec.symm.trans (sourceAvgAngVel_cross_basisVec1 c p₀ Q₀))

/-! ### Erratum 3: Assumption 3.1 Unoriented Radial Unboundedness Counterexample -/

/-- **Erratum 3 counterexample (`arXiv:2203.16808v1`, Assumption 3.1, line 187)**: the convex
paraboloid `c(p) = ‖p‖²` satisfies `c ∈ C³(ℝ³; ℝ)`, unoriented radial unboundedness
`|c(p)| → ∞`, `∇c(p) = 0 ↔ p = 0`, and `c(0) - c(p) ≤ 1 * ‖∇c(p)‖²`, yet `sourceTargetSet 0`
is **not** GUAS on `sourcePhaseManifold` for `sourceAvgField c`. -/
theorem erratum_asmpB_unoriented_coercivity_counterexample :
    let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ ‖p‖ ^ 2
    ContDiff ℝ 3 c ∧ Tendsto (fun p ↦ |c p|) (Bornology.cobounded _) atTop ∧
      (∀ p, gradient c p = 0 ↔ p = 0) ∧ (∀ p, c 0 - c p ≤ 1 * ‖gradient c p‖ ^ 2) ∧
      ¬ IsAutGUASOn (sourceAvgField c) sourcePhaseManifold (sourceTargetSet 0) :=
  not_isAutGUASOn_convex_paraboloid_witness

/-! ### Erratum 4: Shifted Phase `θ = τ + ω t₀` vs `τ = ω(t - t₀)` for `t₀ ≠ 0` -/

/-- **Erratum 4 counterexample (`arXiv:2203.16808v1`, Equations (361)–(391))**: for `t₀ = π / 2`
and `ω = 1` (`ε = 1`), the fast-time evaluation `f₁(x, y, ω(t₀ + ε² τ))` uses phase
`θ = τ + ω t₀ = π / 2` at `τ = 0`, whereas evaluating at `τ = 0` gives `cos 0 = 1 ≠ 0 = cos(π / 2)`.
Thus `shiftedV1` must be evaluated at `θ = τ + (ε ^ 2)⁻¹ * t₀` rather than `τ`. -/
theorem erratum_shifted_phase_t0_counterexample :
    let f₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ s ↦ Real.cos s
    let φ₀ : ℝ → ℝ := fun _ ↦ 0
    let ε : ℝ := 1
    let t₀ : ℝ := Real.pi / 2
    shiftedV1 φ₀ f₁ 0 0 (0 + (ε ^ 2)⁻¹ * t₀) = 0 ∧
      shiftedV1 φ₀ f₁ 0 0 0 = 1 := by
  simp [shiftedV1_def, Real.cos_pi_div_two, Real.cos_zero]

/-! ### Erratum 5: Evaluation Point of `∂_w g₁` in `h₂` (Equation (388)) -/

/-- **Erratum 5 witness (`arXiv:2203.16808v1`, Equation (388))**: for `g₁(x, y, τ) = y² cos τ`,
`f₁ = 0`, `A = -1`, `φ₀ = 0`, `T = 2π`, the `z`-derivative of `g₁` at `z + φ₀(x)` minus that at
`φ₀(x)` applied to `φ₁(x, τ)` equals `2 z cos τ · φ₁(x, τ)`, which is nonzero whenever
`z ≠ 0`, `cos τ ≠ 0`, and `φ₁(x, τ) ≠ 0`. Dividing this `O(ε²)` mismatch by `ε³` produces the
`O(ε⁻¹)` term in `h₃`, while `ε³ h₃` remains `O(ε²)` (`IsRegularSingPert.exists_shifted_bounds`).
-/
theorem erratum_h2_partial_w_g1_residual :
    let g₁ : ℝ → ℝ → ℝ → ℝ := fun _ y τ ↦ y ^ 2 * Real.cos τ
    let φ₀ : ℝ → ℝ := fun _ ↦ 0
    ∀ (x z τ φ₁_val : ℝ),
      (fderiv ℝ (fun w ↦ g₁ x w τ) (z + φ₀ x) - fderiv ℝ (fun w ↦ g₁ x w τ) (φ₀ x)) φ₁_val =
        2 * z * Real.cos τ * φ₁_val := by
  intro g₁ φ₀ x z τ φ₁_val
  have hfd : ∀ w : ℝ,
      fderiv ℝ (fun u ↦ g₁ x u τ) w =
        ContinuousLinearMap.toSpanSingleton ℝ (2 * w * Real.cos τ) := by
    intro w
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 * Real.cos τ) (2 * w * Real.cos τ) w := by
      simpa using ((hasDerivAt_pow 2 w).mul_const (Real.cos τ))
    exact h1.hasFDerivAt.fderiv
  dsimp only [φ₀]
  rw [hfd (z + 0), hfd 0]
  simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

end Papers.arxiv_2203_16808
