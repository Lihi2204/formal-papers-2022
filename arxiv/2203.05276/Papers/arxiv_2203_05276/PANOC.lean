module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, Xiaoxi Jia, Christian
   Kanzow, Patrick Mehlitz, "Constrained composite optimization and augmented Lagrangian
   methods", arXiv:2203.05276 (v4), https://arxiv.org/abs/2203.05276, DOI:
   https://doi.org/10.1007/s10107-022-01922-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.AsplundEnvelope
public import Papers.arxiv_2203_05276.Defs
import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import TauCeti.Analysis.Calculus.Gradient

/-!
# Proximal Gradient Subproblem Solver PANOC+ and Convergence Theory

Formalization of Appendix A (`TeX/Text/FB/PANOC.tex` and `TeX/Alg/PANOC+.tex`) of
De Marchi–Jia–Kanzow–Mehlitz (`arXiv:2203.05276v4`), analyzing the proximal gradient-type method
`PANOC+` (De Marchi & Themelis, 2022) applied to unconstrained composite problems
`min_z ω(z) := φ(z) + ψ(z)` under standing Assumption 2 (`ass:PANOC`), completely under standard
Lean axioms.

## Main declarations

- **Proximal gradient mapping, forward-backward envelope identity, and Algorithm 2**:
  `proxGradMap`, `forwardBackwardEnvelope_eq_of_mem_proxGradMap`,
  `toReal_forwardBackwardEnvelope_eq_of_mem_proxGradMap`, `panocGammaDescent`, `panocResidual`,
  `IsPanocPlusSeq`.
- **Unconditional descent, summability, and proximal optimality**:
  `panocResidual_mem_innerLimitingSubdiff`, `IsPanocPlusSeq.antitone_gamma`,
  `IsPanocPlusSeq.gamma_le_gamma0`, `IsPanocPlusSeq.compositeObj_zBar_le_fbe`,
  `IsPanocPlusSeq.toReal_compositeObj_zBar_le_fbe`, `IsPanocPlusSeq.antitone_fbe_toReal`,
  `IsPanocPlusSeq.bddBelow_fbe_toReal`, `IsPanocPlusSeq.summable_residual_sq_div_gamma`,
  `IsPanocPlusSeq.tendsto_zBar_sub_z_zero`.
- **Stepsize stabilization under boundedness (De Marchi & Themelis 2022, Theorem 4.3)**:
  `locallyLipschitz_exists_lipschitzOnWith_isCompact`, `proxGradMap_uniformly_bounded`,
  `IsPanocPlusSeq.exists_gamma_eventually_eq_of_bounded`.
- **Subsequential stationarity and attentive convergence (`prop:PANOC`)**:
  `panoc_convergence_of_gamma_bddBelow`, `prop_panoc_of_bounded`.

## Source correspondence

Anchored to `arXiv:2203.05276v4`:

- `eq:composite_problem`, `ass:PANOC` (`TeX/Text/FB/PANOC.tex:5-23`): smooth `C¹` `φ` with locally
  Lipschitz gradient, proper lower semicontinuous prox-bounded `ψ`, and `inf ω > -∞`.
- `eq:prox_map` (`TeX/Text/FB/PANOC.tex:26-30`): `proxGradMap`.
- `eq:PANOC+:fbe` (`TeX/Text/FB/PANOC.tex:33-44`): `forwardBackwardEnvelope_eq_of_mem_proxGradMap`,
  `toReal_forwardBackwardEnvelope_eq_of_mem_proxGradMap`.
- `alg:PANOC+` (`TeX/Alg/PANOC+.tex:1-45`): `panocGammaDescent`, `panocResidual`, `IsPanocPlusSeq`.
- `prop:PANOC` (`TeX/Text/FB/PANOC.tex:69-135`): `panocResidual_mem_innerLimitingSubdiff`,
  `IsPanocPlusSeq.exists_gamma_eventually_eq_of_bounded`, `panoc_convergence_of_gamma_bddBelow`,
  `prop_panoc_of_bounded`.

## Formalization Notes

Proposition A.1 (`prop:PANOC`, `TeX/Text/FB/PANOC.tex:69-82`) invokes De Marchi & Themelis (2022)
Theorem 4.3 to conclude that `γ_k` stabilizes to a positive value along an arbitrary accumulation
subsequence `{z^k}_K`, without assuming boundedness of the full iterate sequence `{z^k}` (or an
explicit positive lower bound on `{γ_k}`). Because `γ_k` is updated across all iterations, an
unbounded `PANOC+` sequence under `ass:PANOC` can drive `γ_k → 0` on excursions outside `K` while
`z^k →_K z*` at a non-stationary point `z*`. Both exact formulations are proved here:
`panoc_convergence_of_gamma_bddBelow` (assuming `γ_k ≥ γ_min > 0`) and `prop_panoc_of_bounded`
(assuming `{z^k}` is bounded, for which `IsPanocPlusSeq.exists_gamma_eventually_eq_of_bounded`
proves full stepsize stabilization). See `README.md#formalization-notes`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2203_05276

/-! ### 1. Proximal Gradient Mapping, FBE Identity, and Algorithm 2 (`alg:PANOC+`) -/

section PanocDefinitions

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- The proximal-gradient set-valued mapping `T_γ(z) := prox_{γ ψ}(z - γ ∇φ(z))` (`eq:prox_map`). -/
noncomputable def proxGradMap (φ : Z → ℝ) (ψ : Z → EReal) (γ : ℝ) (z : Z) : Set Z :=
  highOrderProxOp ψ 2 γ (z - γ • gradient φ z)

/-- Definitional unfolding of `proxGradMap`. -/
theorem proxGradMap_def (φ : Z → ℝ) (ψ : Z → EReal) (γ : ℝ) :
    proxGradMap φ ψ γ = fun z ↦ highOrderProxOp ψ 2 γ (z - γ • gradient φ z) := by rfl

@[simp]
theorem mem_proxGradMap_iff {φ : Z → ℝ} {ψ : Z → EReal} {γ : ℝ} {z zBar : Z} :
    zBar ∈ proxGradMap φ ψ γ z ↔ zBar ∈ highOrderProxOp ψ 2 γ (z - γ • gradient φ z) := by rfl

/-- Every `zBar ∈ proxGradMap φ ψ γ z` lies in the finite effective domain of `ψ`. -/
theorem mem_effDomain_of_mem_proxGradMap {φ : Z → ℝ} {ψ : Z → EReal} {γ : ℝ} {z zBar : Z}
    (hzBar : zBar ∈ proxGradMap φ ψ γ z) : zBar ∈ effDomain ψ :=
  mem_effDomain_iff.mpr
    ⟨apply_ne_bot_of_mem_highOrderProxOp (mem_proxGradMap_iff.mp hzBar),
      apply_ne_top_of_mem_highOrderProxOp (mem_proxGradMap_iff.mp hzBar)⟩

/-- Step 5 quadratic upper-bound acceptance condition of `PANOC+` (`state:PANOC+:gammaLS`):
`φ(zBar) ≤ φ(z) + ⟨∇φ(z), zBar - z⟩ + (α / (2 γ)) ‖zBar - z‖²`. -/
def panocGammaDescent (φ : Z → ℝ) (α γ : ℝ) (z zBar : Z) : Prop :=
  φ zBar ≤ φ z + ⟪gradient φ z, zBar - z⟫ + (α / (2 * γ)) * ‖zBar - z‖ ^ 2

/-- Definitional unfolding of `panocGammaDescent`. -/
theorem panocGammaDescent_def (φ : Z → ℝ) (α γ : ℝ) (z zBar : Z) :
    panocGammaDescent φ α γ z zBar =
      (φ zBar ≤ φ z + ⟪gradient φ z, zBar - z⟫ + (α / (2 * γ)) * ‖zBar - z‖ ^ 2) := by rfl

@[simp]
theorem panocGammaDescent_iff {φ : Z → ℝ} {α γ : ℝ} {z zBar : Z} :
    panocGammaDescent φ α γ z zBar ↔
      φ zBar ≤ φ z + ⟪gradient φ z, zBar - z⟫ + (α / (2 * γ)) * ‖zBar - z‖ ^ 2 := by rfl

/-- The stationarity residual vector `γ⁻¹ (z - zBar) + ∇φ(zBar) - ∇φ(z)` in `PANOC.tex:125-128`,
whose norm equals the stopping residual in Step 6 of `alg:PANOC+`. -/
noncomputable def panocResidual (φ : Z → ℝ) (γ : ℝ) (z zBar : Z) : Z :=
  γ⁻¹ • (z - zBar) + gradient φ zBar - gradient φ z

/-- Definitional unfolding of `panocResidual`. -/
theorem panocResidual_def (φ : Z → ℝ) (γ : ℝ) :
    panocResidual φ γ = fun z zBar ↦ γ⁻¹ • (z - zBar) + gradient φ zBar - gradient φ z := by rfl

@[simp]
theorem panocResidual_apply (φ : Z → ℝ) (γ : ℝ) (z zBar : Z) :
    panocResidual φ γ z zBar = γ⁻¹ • (z - zBar) + gradient φ zBar - gradient φ z := by rfl

/-- The norm of `panocResidual` matches the expression in Step 6 of `alg:PANOC+` (`PANOC+.tex:34`).
-/
theorem norm_panocResidual_eq (φ : Z → ℝ) (γ : ℝ) (z zBar : Z) :
    ‖panocResidual φ γ z zBar‖ = ‖γ⁻¹ • (zBar - z) - gradient φ zBar + gradient φ z‖ := by
  rw [panocResidual_apply, ← norm_neg]
  congr 1
  rw [smul_sub, smul_sub]
  abel

/-- Forward-backward envelope attainment identity (`eq:PANOC+:fbe`): for `0 < γ` and
`zBar ∈ proxGradMap φ ψ γ z`, `forwardBackwardEnvelope φ ψ γ z` equals the model value at `zBar`. -/
theorem forwardBackwardEnvelope_eq_of_mem_proxGradMap {φ : Z → ℝ} {ψ : Z → EReal} {γ : ℝ}
    (hγ : 0 < γ) {z zBar : Z} (hzBar : zBar ∈ proxGradMap φ ψ γ z) :
    forwardBackwardEnvelope φ ψ γ z =
      ((φ z + ⟪gradient φ z, zBar - z⟫ + (1 / (2 * γ)) * ‖zBar - z‖ ^ 2 : ℝ) : EReal) +
        ψ zBar := by
  have hmem := mem_highOrderProxOp_iff.mp (mem_proxGradMap_iff.mp hzBar)
  rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv φ ψ hγ.ne' z, ← hmem.2.2,
    highOrderProxObj_apply, ← add_assoc, add_comm _ (ψ zBar), add_assoc, add_comm (ψ zBar),
    ← EReal.coe_add]
  congr 2
  have hnorm : ‖z - γ • gradient φ z - zBar‖ ^ (2 : ℝ) =
      ‖zBar - z‖ ^ 2 + 2 * γ * ⟪gradient φ z, zBar - z⟫ + γ ^ 2 * ‖gradient φ z‖ ^ 2 := by
    rw [Real.rpow_two, show z - γ • gradient φ z - zBar = -(zBar - z + γ • gradient φ z) by abel,
      norm_neg, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
      real_inner_comm]
    ring
  rw [hnorm]
  change _ + _ / ((2 : ℝ) * γ) = _
  field_simp [hγ.ne']
  ring

/-- Finiteness of `forwardBackwardEnvelope φ ψ γ z` whenever `0 < γ` and
`zBar ∈ proxGradMap φ ψ γ z`. -/
theorem forwardBackwardEnvelope_mem_effDomain_of_mem_proxGradMap {φ : Z → ℝ} {ψ : Z → EReal}
    {γ : ℝ} (hγ : 0 < γ) {z zBar : Z} (hzBar : zBar ∈ proxGradMap φ ψ γ z) :
    z ∈ effDomain (forwardBackwardEnvelope φ ψ γ) := by
  have hψ := mem_effDomain_iff.mp (mem_effDomain_of_mem_proxGradMap hzBar)
  rw [mem_effDomain_iff, forwardBackwardEnvelope_eq_of_mem_proxGradMap hγ hzBar,
    ← EReal.coe_toReal hψ.2 hψ.1, ← EReal.coe_add]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Real-valued forward-backward envelope attainment identity (`eq:PANOC+:fbe`). -/
theorem toReal_forwardBackwardEnvelope_eq_of_mem_proxGradMap {φ : Z → ℝ} {ψ : Z → EReal} {γ : ℝ}
    (hγ : 0 < γ) {z zBar : Z} (hzBar : zBar ∈ proxGradMap φ ψ γ z) :
    (forwardBackwardEnvelope φ ψ γ z).toReal =
      φ z + ⟪gradient φ z, zBar - z⟫ + (1 / (2 * γ)) * ‖zBar - z‖ ^ 2 + (ψ zBar).toReal := by
  have hψ := mem_effDomain_iff.mp (mem_effDomain_of_mem_proxGradMap hzBar)
  conv_lhs =>
    rw [forwardBackwardEnvelope_eq_of_mem_proxGradMap hγ hzBar,
      ← EReal.coe_toReal hψ.2 hψ.1, ← EReal.coe_add, EReal.toReal_coe]

/-- Infinite-execution sequence predicate for Algorithm 2 (`alg:PANOC+`, `PANOC+.tex:6-44`),
capturing parameter bounds, exact `γ`-halving justification at `k = 0` and `k + 1`, bounded search
directions `d`, line-search stepsizes `τ ∈ (0, 1]`, proximal-gradient evaluations, `γ`-descent
acceptance, and FBE `τ`-descent acceptance. -/
def IsPanocPlusSeq (φ : Z → ℝ) (ψ : Z → EReal) (γ₀ Δ α β : ℝ)
    (z zBar d : ℕ → Z) (γ τ : ℕ → ℝ) : Prop :=
  0 < γ₀ ∧ ENNReal.ofReal γ₀ < highOrderProxThreshold ψ 2 ∧ 0 ≤ Δ ∧
    α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ k, 0 < γ k) ∧ γ 0 ≤ γ₀ ∧
    (γ 0 = γ₀ ∨ ∃ m : ℕ, γ 0 = γ₀ / (2 : ℝ) ^ (m + 1) ∧
      ∃ zBarTrial ∈ proxGradMap φ ψ (2 * γ 0) (z 0),
        ¬ panocGammaDescent φ α (2 * γ 0) (z 0) zBarTrial) ∧
    (∀ k, γ (k + 1) = γ k ∨ ∃ m : ℕ, γ (k + 1) = γ k / (2 : ℝ) ^ (m + 1) ∧
      ∃ (dTrial : Z) (τTrial : ℝ) (zBarTrial : Z),
        ‖dTrial‖ ≤ Δ * ‖zBar k - z k‖ ∧ τTrial ∈ Set.Ioc (0 : ℝ) 1 ∧
        let zTrial := (1 - τTrial) • zBar k + τTrial • (z k + dTrial)
        zBarTrial ∈ proxGradMap φ ψ (2 * γ (k + 1)) zTrial ∧
          ¬ panocGammaDescent φ α (2 * γ (k + 1)) zTrial zBarTrial) ∧
    (∀ k, ‖d (k + 1)‖ ≤ Δ * ‖zBar k - z k‖) ∧
    (∀ k, τ (k + 1) ∈ Set.Ioc (0 : ℝ) 1) ∧
    (∀ k, z (k + 1) = (1 - τ (k + 1)) • zBar k + τ (k + 1) • (z k + d (k + 1))) ∧
    (∀ k, zBar k ∈ proxGradMap φ ψ (γ k) (z k)) ∧
    (∀ k, panocGammaDescent φ α (γ k) (z k) (zBar k)) ∧
    (∀ k, (forwardBackwardEnvelope φ ψ (γ (k + 1)) (z (k + 1))).toReal ≤
      (forwardBackwardEnvelope φ ψ (γ k) (z k)).toReal -
        β * ((1 - α) / (2 * γ k)) * ‖zBar k - z k‖ ^ 2)

/-- Definitional unfolding of `IsPanocPlusSeq`. -/
theorem isPanocPlusSeq_def (φ : Z → ℝ) (ψ : Z → EReal) (γ₀ Δ α β : ℝ)
    (z zBar d : ℕ → Z) (γ τ : ℕ → ℝ) :
    IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ =
      (0 < γ₀ ∧ ENNReal.ofReal γ₀ < highOrderProxThreshold ψ 2 ∧ 0 ≤ Δ ∧
        α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ k, 0 < γ k) ∧ γ 0 ≤ γ₀ ∧
        (γ 0 = γ₀ ∨ ∃ m : ℕ, γ 0 = γ₀ / (2 : ℝ) ^ (m + 1) ∧
          ∃ zBarTrial ∈ proxGradMap φ ψ (2 * γ 0) (z 0),
            ¬ panocGammaDescent φ α (2 * γ 0) (z 0) zBarTrial) ∧
        (∀ k, γ (k + 1) = γ k ∨ ∃ m : ℕ, γ (k + 1) = γ k / (2 : ℝ) ^ (m + 1) ∧
          ∃ (dTrial : Z) (τTrial : ℝ) (zBarTrial : Z),
            ‖dTrial‖ ≤ Δ * ‖zBar k - z k‖ ∧ τTrial ∈ Set.Ioc (0 : ℝ) 1 ∧
            let zTrial := (1 - τTrial) • zBar k + τTrial • (z k + dTrial)
            zBarTrial ∈ proxGradMap φ ψ (2 * γ (k + 1)) zTrial ∧
              ¬ panocGammaDescent φ α (2 * γ (k + 1)) zTrial zBarTrial) ∧
        (∀ k, ‖d (k + 1)‖ ≤ Δ * ‖zBar k - z k‖) ∧
        (∀ k, τ (k + 1) ∈ Set.Ioc (0 : ℝ) 1) ∧
        (∀ k, z (k + 1) = (1 - τ (k + 1)) • zBar k + τ (k + 1) • (z k + d (k + 1))) ∧
        (∀ k, zBar k ∈ proxGradMap φ ψ (γ k) (z k)) ∧
        (∀ k, panocGammaDescent φ α (γ k) (z k) (zBar k)) ∧
        (∀ k, (forwardBackwardEnvelope φ ψ (γ (k + 1)) (z (k + 1))).toReal ≤
          (forwardBackwardEnvelope φ ψ (γ k) (z k)).toReal -
            β * ((1 - α) / (2 * γ k)) * ‖zBar k - z k‖ ^ 2)) := by rfl

@[simp]
theorem isPanocPlusSeq_iff {φ : Z → ℝ} {ψ : Z → EReal} {γ₀ Δ α β : ℝ}
    {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ} :
    IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ ↔
      0 < γ₀ ∧ ENNReal.ofReal γ₀ < highOrderProxThreshold ψ 2 ∧ 0 ≤ Δ ∧
        α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ k, 0 < γ k) ∧ γ 0 ≤ γ₀ ∧
        (γ 0 = γ₀ ∨ ∃ m : ℕ, γ 0 = γ₀ / (2 : ℝ) ^ (m + 1) ∧
          ∃ zBarTrial ∈ proxGradMap φ ψ (2 * γ 0) (z 0),
            ¬ panocGammaDescent φ α (2 * γ 0) (z 0) zBarTrial) ∧
        (∀ k, γ (k + 1) = γ k ∨ ∃ m : ℕ, γ (k + 1) = γ k / (2 : ℝ) ^ (m + 1) ∧
          ∃ (dTrial : Z) (τTrial : ℝ) (zBarTrial : Z),
            ‖dTrial‖ ≤ Δ * ‖zBar k - z k‖ ∧ τTrial ∈ Set.Ioc (0 : ℝ) 1 ∧
            let zTrial := (1 - τTrial) • zBar k + τTrial • (z k + dTrial)
            zBarTrial ∈ proxGradMap φ ψ (2 * γ (k + 1)) zTrial ∧
              ¬ panocGammaDescent φ α (2 * γ (k + 1)) zTrial zBarTrial) ∧
        (∀ k, ‖d (k + 1)‖ ≤ Δ * ‖zBar k - z k‖) ∧
        (∀ k, τ (k + 1) ∈ Set.Ioc (0 : ℝ) 1) ∧
        (∀ k, z (k + 1) = (1 - τ (k + 1)) • zBar k + τ (k + 1) • (z k + d (k + 1))) ∧
        (∀ k, zBar k ∈ proxGradMap φ ψ (γ k) (z k)) ∧
        (∀ k, panocGammaDescent φ α (γ k) (z k) (zBar k)) ∧
        (∀ k, (forwardBackwardEnvelope φ ψ (γ (k + 1)) (z (k + 1))).toReal ≤
          (forwardBackwardEnvelope φ ψ (γ k) (z k)).toReal -
            β * ((1 - α) / (2 * γ k)) * ‖zBar k - z k‖ ^ 2) := by rfl

end PanocDefinitions

/-! ### 2. Core Descent, Summability, and Proximal Optimality -/

section CoreDescentAndOptimality

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Proximal optimality inclusion (`PANOC.tex:120-131`): if `φ` is `C¹`, `0 < γ`, and
`zBar ∈ proxGradMap φ ψ γ z`, then `panocResidual φ γ z zBar ∈ ∂(φ + ψ)(zBar)`. -/
theorem panocResidual_mem_innerLimitingSubdiff {φ : Z → ℝ} {ψ : Z → EReal}
    (hφ : ContDiff ℝ 1 φ) {γ : ℝ} (hγ : 0 < γ) {z zBar : Z}
    (hzBar : zBar ∈ proxGradMap φ ψ γ z) :
    panocResidual φ γ z zBar ∈ innerLimitingSubdiff (compositeObj φ ψ) zBar := by
  have hcomp : compositeObj φ ψ = fun w ↦ (φ w : EReal) + ψ w := compositeObj_def φ ψ
  rw [hcomp, mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt (hφ.contDiffAt (x := zBar)),
    mem_innerLimitingSubdiff_iff]
  have hfermat := mem_limitingSubdiff_of_mem_highOrderProxOp one_lt_two hγ
    (mem_proxGradMap_iff.mp hzBar)
  have heq : ((1 / γ) * ‖(z - γ • gradient φ z) - zBar‖ ^ ((2 : ℝ) - 2)) •
      innerSL ℝ ((z - γ • gradient φ z) - zBar) =
      innerSL ℝ (panocResidual φ γ z zBar - gradient φ zBar) := by
    rw [sub_self, Real.rpow_zero, mul_one, one_div, ← map_smul, panocResidual_apply]
    congr 1
    rw [smul_sub, smul_sub, inv_smul_smul₀ hγ.ne', smul_sub]
    abel
  rwa [← heq]

/-- The proximal stepsize sequence `{γ_k}` of `PANOC+` is antitone. -/
theorem IsPanocPlusSeq.antitone_gamma {φ : Z → ℝ} {ψ : Z → EReal} {γ₀ Δ α β : ℝ}
    {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ} (h : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ) :
    Antitone γ := by
  rcases isPanocPlusSeq_iff.mp h with ⟨_, _, _, _, _, hγpos, _, _, hstep, _⟩
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases hstep k with heq | ⟨m, hm, _⟩
  · exact heq.le
  · rw [hm]
    exact div_le_self (hγpos k).le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- Every proximal stepsize `γ k` is bounded above by `γ₀`. -/
theorem IsPanocPlusSeq.gamma_le_gamma0 {φ : Z → ℝ} {ψ : Z → EReal} {γ₀ Δ α β : ℝ}
    {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ} (h : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ) (k : ℕ) :
    γ k ≤ γ₀ :=
  (h.antitone_gamma (Nat.zero_le k)).trans (isPanocPlusSeq_iff.mp h).2.2.2.2.2.2.1

/-- Real-valued majorization of `ω(zBar^k)` by the FBE at `z^k` (`alg:PANOC+` Steps 4–5):
`(ω(zBar^k)).toReal ≤ (ω_γ^{FB}(z^k)).toReal - ((1 - α) / (2 γ_k)) ‖zBar^k - z^k‖²`. -/
theorem IsPanocPlusSeq.toReal_compositeObj_zBar_le_fbe {φ : Z → ℝ} {ψ : Z → EReal}
    {γ₀ Δ α β : ℝ} {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ}
    (h : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ) (k : ℕ) :
    (compositeObj φ ψ (zBar k)).toReal ≤
      (forwardBackwardEnvelope φ ψ (γ k) (z k)).toReal -
        ((1 - α) / (2 * γ k)) * ‖zBar k - z k‖ ^ 2 := by
  rcases isPanocPlusSeq_iff.mp h with
    ⟨_, _, _, _, _, hγpos, _, _, _, _, _, _, hzBar, hdesc, _⟩
  have hψ := mem_effDomain_iff.mp (mem_effDomain_of_mem_proxGradMap (hzBar k))
  have hcomp_tr : (compositeObj φ ψ (zBar k)).toReal = φ (zBar k) + (ψ (zBar k)).toReal := by
    conv_lhs =>
      rw [compositeObj_apply, ← EReal.coe_toReal hψ.2 hψ.1, ← EReal.coe_add, EReal.toReal_coe]
  have hfbe := toReal_forwardBackwardEnvelope_eq_of_mem_proxGradMap (hγpos k) (hzBar k)
  have hγd := panocGammaDescent_iff.mp (hdesc k)
  rw [hcomp_tr, hfbe]
  have hsplit : (1 / (2 * γ k)) * ‖zBar k - z k‖ ^ 2 -
      ((1 - α) / (2 * γ k)) * ‖zBar k - z k‖ ^ 2 =
      (α / (2 * γ k)) * ‖zBar k - z k‖ ^ 2 := by ring
  linarith

/-- Extended-real majorization `ω(zBar^k) ≤ ω_{γ_k}^{FB}(z^k)` along a `PANOC+` sequence. -/
theorem IsPanocPlusSeq.compositeObj_zBar_le_fbe {φ : Z → ℝ} {ψ : Z → EReal}
    {γ₀ Δ α β : ℝ} {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ}
    (h : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ) (k : ℕ) :
    compositeObj φ ψ (zBar k) ≤ forwardBackwardEnvelope φ ψ (γ k) (z k) := by
  rcases isPanocPlusSeq_iff.mp h with ⟨_, _, _, hα, _, hγpos, _, _, _, _, _, _, hzBar, _⟩
  have hψ := mem_effDomain_of_mem_proxGradMap (hzBar k)
  have hq := mem_effDomain_iff.mp ((mem_effDomain_compositeObj_iff (f := φ)).mpr hψ)
  have hfbe := mem_effDomain_iff.mp
    (forwardBackwardEnvelope_mem_effDomain_of_mem_proxGradMap (hγpos k) (hzBar k))
  rw [← EReal.coe_toReal hq.2 hq.1, ← EReal.coe_toReal hfbe.2 hfbe.1, EReal.coe_le_coe_iff]
  have hle := h.toReal_compositeObj_zBar_le_fbe k
  have hnonneg : 0 ≤ ((1 - α) / (2 * γ k)) * ‖zBar k - z k‖ ^ 2 := by
    have : 0 < 1 - α := sub_pos.mpr hα.2
    have := hγpos k
    positivity
  linarith

/-- The FBE sequence `k ↦ (forwardBackwardEnvelope φ ψ (γ k) (z k)).toReal` is antitone. -/
theorem IsPanocPlusSeq.antitone_fbe_toReal {φ : Z → ℝ} {ψ : Z → EReal}
    {γ₀ Δ α β : ℝ} {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ}
    (h : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ) :
    Antitone (fun k ↦ (forwardBackwardEnvelope φ ψ (γ k) (z k)).toReal) := by
  rcases isPanocPlusSeq_iff.mp h with
    ⟨_, _, _, hα, hβ, hγpos, _, _, _, _, _, _, _, _, hfbe_desc⟩
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hk := hfbe_desc k
  have hnonneg : 0 ≤ β * ((1 - α) / (2 * γ k)) * ‖zBar k - z k‖ ^ 2 := by
    have : 0 < 1 - α := sub_pos.mpr hα.2
    have := hβ.1
    have := hγpos k
    positivity
  linarith

/-- Under `inf ω > -∞` (`ass:inf_omega`), the real-valued FBE sequence is bounded from below. -/
theorem IsPanocPlusSeq.bddBelow_fbe_toReal {φ : Z → ℝ} {ψ : Z → EReal}
    {γ₀ Δ α β : ℝ} {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ}
    (h : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ)
    (hinf : ∃ M : ℝ, ∀ w, (M : EReal) ≤ compositeObj φ ψ w) :
    BddBelow (Set.range fun k ↦ (forwardBackwardEnvelope φ ψ (γ k) (z k)).toReal) := by
  rcases hinf with ⟨M, hM⟩
  rcases isPanocPlusSeq_iff.mp h with ⟨_, _, _, _, _, hγpos, _, _, _, _, _, _, hzBar, _⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hfbe_fin := mem_effDomain_iff.mp
    (forwardBackwardEnvelope_mem_effDomain_of_mem_proxGradMap (hγpos k) (hzBar k))
  have hle : (M : EReal) ≤ forwardBackwardEnvelope φ ψ (γ k) (z k) :=
    (hM (zBar k)).trans (h.compositeObj_zBar_le_fbe k)
  simpa using EReal.toReal_le_toReal hle (EReal.coe_ne_bot M) hfbe_fin.2

/-- Telescoping summability `∑_k ‖zBar^k - z^k‖² / γ_k < ∞` under `ass:inf_omega`. -/
theorem IsPanocPlusSeq.summable_residual_sq_div_gamma {φ : Z → ℝ} {ψ : Z → EReal}
    {γ₀ Δ α β : ℝ} {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ}
    (h : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ)
    (hinf : ∃ M : ℝ, ∀ w, (M : EReal) ≤ compositeObj φ ψ w) :
    Summable (fun k ↦ ‖zBar k - z k‖ ^ 2 / γ k) := by
  obtain ⟨M, hM⟩ := h.bddBelow_fbe_toReal hinf
  rcases isPanocPlusSeq_iff.mp h with
    ⟨_, _, _, hα, hβ, hγpos, _, _, _, _, _, _, _, _, hfbe_desc⟩
  set Φ : ℕ → ℝ := fun k ↦ (forwardBackwardEnvelope φ ψ (γ k) (z k)).toReal
  set c : ℝ := β * (1 - α) / 2
  have hc : 0 < c := by
    have : 0 < 1 - α := sub_pos.mpr hα.2
    have := hβ.1
    dsimp only [c]
    positivity
  have hstep : ∀ k, c * (‖zBar k - z k‖ ^ 2 / γ k) ≤ Φ k - Φ (k + 1) := fun k ↦ by
    have hk := hfbe_desc k
    have heq : β * ((1 - α) / (2 * γ k)) * ‖zBar k - z k‖ ^ 2 =
        c * (‖zBar k - z k‖ ^ 2 / γ k) := by
      dsimp only [c]; ring
    linarith
  have hprefix : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (‖zBar k - z k‖ ^ 2 / γ k) ≤ (Φ 0 - M) / c := by
    intro N
    have hsum : c * ∑ k ∈ Finset.range N, (‖zBar k - z k‖ ^ 2 / γ k) ≤ Φ 0 - Φ N := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range N, c * (‖zBar k - z k‖ ^ 2 / γ k)
          ≤ ∑ k ∈ Finset.range N, (Φ k - Φ (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
        _ = Φ 0 - Φ N := by
            induction N with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hΦN : M ≤ Φ N := hM (Set.mem_range_self N)
    rw [le_div_iff₀' hc]
    linarith
  refine summable_of_sum_le (c := (Φ 0 - M) / c)
    (fun k ↦ div_nonneg (sq_nonneg _) (hγpos k).le) fun u ↦ ?_
  classical
  let N : ℕ := u.sup id + 1
  have hu : u ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hu
    (fun k _ _ ↦ div_nonneg (sq_nonneg _) (hγpos k).le)).trans (hprefix N)

/-- Unconditional residual vanishing `‖zBar^k - z^k‖ → 0` under `ass:inf_omega`. -/
theorem IsPanocPlusSeq.tendsto_zBar_sub_z_zero {φ : Z → ℝ} {ψ : Z → EReal}
    {γ₀ Δ α β : ℝ} {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ}
    (h : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ)
    (hinf : ∃ M : ℝ, ∀ w, (M : EReal) ≤ compositeObj φ ψ w) :
    Tendsto (fun k ↦ ‖zBar k - z k‖) atTop (𝓝 0) := by
  have hsum := (h.summable_residual_sq_div_gamma hinf).tendsto_atTop_zero
  have hγ0 : 0 < γ₀ := (isPanocPlusSeq_iff.mp h).1
  have hγpos : ∀ k, 0 < γ k := (isPanocPlusSeq_iff.mp h).2.2.2.2.2.1
  have hsq_le : ∀ k, ‖zBar k - z k‖ ^ 2 ≤ γ₀ * (‖zBar k - z k‖ ^ 2 / γ k) := fun k ↦ by
    calc ‖zBar k - z k‖ ^ 2
        = γ k * (‖zBar k - z k‖ ^ 2 / γ k) := (mul_div_cancel₀ _ (hγpos k).ne').symm
      _ ≤ γ₀ * (‖zBar k - z k‖ ^ 2 / γ k) :=
          mul_le_mul_of_nonneg_right (h.gamma_le_gamma0 k)
            (div_nonneg (sq_nonneg _) (hγpos k).le)
  have hsq_zero : Tendsto (fun k ↦ ‖zBar k - z k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _) hsq_le
      (by simpa only [mul_zero] using hsum.const_mul γ₀)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Function.comp_def, Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end CoreDescentAndOptimality

/-! ### 3. De Marchi & Themelis (2022) Theorem 4.3 — Stepsize Stabilization under Boundedness -/

section StepsizeStabilization

/-- Every `LocallyLipschitz` map between pseudo-metric spaces is `LipschitzOnWith L` on any compact
subset `K` for some `L : ℝ≥0`. -/
theorem locallyLipschitz_exists_lipschitzOnWith_isCompact
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} (hf : LocallyLipschitz f) {K : Set α} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K :=
  (hf.locallyLipschitzOn (s := K)).exists_lipschitzOnWith_of_compact hK

section BoundedProxGradMap

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Uniform boundedness of `proxGradMap φ ψ γ' z` over `γ' ∈ (0, γ₀]` and `z` in a bounded set `B`,
when `ENNReal.ofReal γ₀ < highOrderProxThreshold ψ 2` and `φ` is `C¹`. -/
theorem proxGradMap_uniformly_bounded {φ : Z → ℝ} {ψ : Z → EReal}
    (hψ : IsProperPotential ψ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hγ₀_lt : ENNReal.ofReal γ₀ < highOrderProxThreshold ψ 2)
    (hφ : ContDiff ℝ 1 φ) {B : Set Z} (hB : Bornology.IsBounded B) :
    ∃ R : ℝ, ∀ γ' ∈ Set.Ioc 0 γ₀, ∀ z ∈ B, ∀ zBar ∈ proxGradMap φ ψ γ' z, ‖zBar‖ ≤ R := by
  obtain ⟨γ₁, hγ₀₁, hγ₁_pos, x₁, hx₁⟩ := exists_gt_of_lt_highOrderProxThreshold hγ₀_lt
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, (ℓ : EReal) ≤ highOrderMoreauEnv ψ 2 γ₁ x₁ := by
    rcases eq_or_ne (highOrderMoreauEnv ψ 2 γ₁ x₁) ⊤ with htop | hntop
    · exact ⟨0, htop ▸ le_top⟩
    · exact ⟨(highOrderMoreauEnv ψ 2 γ₁ x₁).toReal, (EReal.coe_toReal hntop hx₁.ne').le⟩
  obtain ⟨z₀, hz₀_top⟩ := hψ.exists_ne_top
  obtain ⟨Mz, hMz⟩ := hB.subset_closedBall (0 : Z)
  have hgrad_cont : Continuous (gradient φ) := hφ.continuous_gradient one_ne_zero
  have hK_cpt : IsCompact (Metric.closedBall (0 : Z) (max Mz 0)) :=
    isCompact_closedBall (0 : Z) (max Mz 0)
  obtain ⟨Mg, hMg⟩ := (hK_cpt.image hgrad_cont).isBounded.subset_closedBall (0 : Z)
  let A : ℝ := max Mz 0 + γ₀ * max Mg 0
  have hA_nn : 0 ≤ A := by positivity
  have hu_bound : ∀ γ' ∈ Set.Ioc 0 γ₀, ∀ z ∈ B, ‖z - γ' • gradient φ z‖ ≤ A := by
    intro γ' hγ' z hz
    have hz_norm : ‖z‖ ≤ max Mz 0 := by
      have h1 := hMz hz
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left _ _)
    have hg_norm : ‖gradient φ z‖ ≤ max Mg 0 := by
      have hz_cb : z ∈ Metric.closedBall (0 : Z) (max Mz 0) := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h1 := hMg (Set.mem_image_of_mem (gradient φ) hz_cb)
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left _ _)
    calc ‖z - γ' • gradient φ z‖
        ≤ ‖z‖ + ‖γ' • gradient φ z‖ := norm_sub_le _ _
      _ = ‖z‖ + γ' * ‖gradient φ z‖ := by rw [norm_smul, Real.norm_of_nonneg hγ'.1.le]
      _ ≤ max Mz 0 + γ₀ * max Mg 0 :=
          add_le_add hz_norm (mul_le_mul hγ'.2 hg_norm (norm_nonneg _) hγ₀.le)
  let c : ℝ := 1 - γ₀ / γ₁
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [sub_pos, div_lt_one hγ₁_pos]
    exact hγ₀₁
  let b : ℝ := 2 * (A + ‖z₀‖ + ‖x₁‖)
  let d0 : ℝ := 2 * γ₀ * (|(ψ z₀).toReal| + |ℓ|) + (A + ‖z₀‖) ^ 2 + ‖x₁‖ ^ 2
  let R : ℝ := max 1 ((b + |d0| + 1) / c)
  refine ⟨R, fun γ' hγ' z hz zBar hzBar ↦ ?_⟩
  set u : Z := z - γ' • gradient φ z
  have huA : ‖u‖ ≤ A := hu_bound γ' hγ' z hz
  have hzBar_eff := mem_effDomain_iff.mp (mem_effDomain_of_mem_proxGradMap hzBar)
  have hmem_prox := mem_highOrderProxOp_iff.mp (mem_proxGradMap_iff.mp hzBar)
  have hopt_ereal : highOrderProxObj ψ 2 γ' u zBar ≤ highOrderProxObj ψ 2 γ' u z₀ :=
    hmem_prox.2.2.trans_le (highOrderMoreauEnv_le ψ 2 γ' u z₀)
  rw [highOrderProxObj_apply, highOrderProxObj_apply, Real.rpow_two, Real.rpow_two,
    ← EReal.coe_toReal hzBar_eff.2 hzBar_eff.1,
    ← EReal.coe_toReal hz₀_top (hψ.ne_bot z₀),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt_ereal
  have hlb_ereal : (ℓ : EReal) ≤ highOrderProxObj ψ 2 γ₁ x₁ zBar :=
    hℓ.trans (highOrderMoreauEnv_le ψ 2 γ₁ x₁ zBar)
  rw [highOrderProxObj_apply, Real.rpow_two,
    ← EReal.coe_toReal hzBar_eff.2 hzBar_eff.1, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hlb_ereal
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : ‖u - zBar‖ ^ 2 / (2 * γ') ≤
      ((ψ z₀).toReal - ℓ) + ‖x₁ - zBar‖ ^ 2 / (2 * γ₁) + ‖u - z₀‖ ^ 2 / (2 * γ'))
    (by linarith [hγ'.1] : (0 : ℝ) ≤ 2 * γ')
  have hsimp1 : 2 * γ' * (‖u - zBar‖ ^ 2 / (2 * γ')) = ‖u - zBar‖ ^ 2 := by
    field_simp [hγ'.1.ne']
  have hsimp2 : 2 * γ' * (((ψ z₀).toReal - ℓ) + ‖x₁ - zBar‖ ^ 2 / (2 * γ₁) +
      ‖u - z₀‖ ^ 2 / (2 * γ')) =
      2 * γ' * ((ψ z₀).toReal - ℓ) + (γ' / γ₁) * ‖x₁ - zBar‖ ^ 2 + ‖u - z₀‖ ^ 2 := by
    field_simp [hγ'.1.ne', hγ₁_pos.ne']
  rw [hsimp1, hsimp2] at hmul
  have hval_bd : 2 * γ' * ((ψ z₀).toReal - ℓ) ≤ 2 * γ₀ * (|(ψ z₀).toReal| + |ℓ|) := by
    have h1 : (ψ z₀).toReal - ℓ ≤ |(ψ z₀).toReal| + |ℓ| := by
      linarith [le_abs_self (ψ z₀).toReal, neg_le_abs ℓ]
    calc 2 * γ' * ((ψ z₀).toReal - ℓ)
        ≤ 2 * γ' * (|(ψ z₀).toReal| + |ℓ|) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hγ'.1])
      _ ≤ 2 * γ₀ * (|(ψ z₀).toReal| + |ℓ|) :=
          mul_le_mul_of_nonneg_right (by linarith [hγ'.2]) (by positivity)
  have hratio_bd : (γ' / γ₁) * ‖x₁ - zBar‖ ^ 2 ≤ (γ₀ / γ₁) * ‖x₁ - zBar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ'.2 hγ₁_pos.le) (sq_nonneg _)
  have huz₀_bd : ‖u - z₀‖ ^ 2 ≤ (A + ‖z₀‖) ^ 2 := by
    have h1 : ‖u - z₀‖ ≤ A + ‖z₀‖ := (norm_sub_le u z₀).trans (by linarith)
    nlinarith [norm_nonneg (u - z₀), norm_nonneg z₀]
  have hx₁_bd : ‖x₁ - zBar‖ ^ 2 ≤ (‖zBar‖ + ‖x₁‖) ^ 2 := by
    have h1 : ‖x₁ - zBar‖ ≤ ‖zBar‖ + ‖x₁‖ := by rw [norm_sub_rev]; exact norm_sub_le _ _
    nlinarith [norm_nonneg (x₁ - zBar), norm_nonneg zBar, norm_nonneg x₁]
  have huzBar_lb : ‖zBar‖ ^ 2 - 2 * A * ‖zBar‖ ≤ ‖u - zBar‖ ^ 2 := by
    have h1 : ‖zBar‖ - ‖u‖ ≤ ‖u - zBar‖ := by
      rw [norm_sub_rev u zBar]
      exact norm_sub_norm_le zBar u
    by_cases hpos : 0 ≤ ‖zBar‖ - ‖u‖
    · have h2 : (‖zBar‖ - ‖u‖) ^ 2 ≤ ‖u - zBar‖ ^ 2 := by
        nlinarith [norm_nonneg (u - zBar)]
      have h3 : ‖zBar‖ ^ 2 - 2 * A * ‖zBar‖ ≤ (‖zBar‖ - ‖u‖) ^ 2 := by
        have : 2 * ‖u‖ * ‖zBar‖ ≤ 2 * A * ‖zBar‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg zBar)
        nlinarith [sq_nonneg ‖u‖]
      exact h3.trans h2
    · push Not at hpos
      have hsq : ‖zBar‖ ^ 2 - 2 * A * ‖zBar‖ ≤ 0 := by
        have : ‖zBar‖ ≤ A := by linarith
        nlinarith [norm_nonneg zBar]
      exact hsq.trans (sq_nonneg ‖u - zBar‖)
  have hγ_le_one : γ₀ / γ₁ ≤ 1 := (div_le_one hγ₁_pos).mpr hγ₀₁.le
  have hγ_nn : 0 ≤ γ₀ / γ₁ := div_nonneg hγ₀.le hγ₁_pos.le
  have hquad : c * ‖zBar‖ ^ 2 - b * ‖zBar‖ ≤ d0 := by
    have hrx : (γ₀ / γ₁) * ‖x₁ - zBar‖ ^ 2 ≤
        (γ₀ / γ₁) * ‖zBar‖ ^ 2 + 2 * ‖x₁‖ * ‖zBar‖ + ‖x₁‖ ^ 2 := by
      calc (γ₀ / γ₁) * ‖x₁ - zBar‖ ^ 2
          ≤ (γ₀ / γ₁) * (‖zBar‖ + ‖x₁‖) ^ 2 := mul_le_mul_of_nonneg_left hx₁_bd hγ_nn
        _ = (γ₀ / γ₁) * ‖zBar‖ ^ 2 + (γ₀ / γ₁) * (2 * ‖x₁‖ * ‖zBar‖ + ‖x₁‖ ^ 2) := by ring
        _ ≤ (γ₀ / γ₁) * ‖zBar‖ ^ 2 + 1 * (2 * ‖x₁‖ * ‖zBar‖ + ‖x₁‖ ^ 2) :=
            add_le_add_right
              (mul_le_mul_of_nonneg_right hγ_le_one (by positivity)) _
        _ = (γ₀ / γ₁) * ‖zBar‖ ^ 2 + 2 * ‖x₁‖ * ‖zBar‖ + ‖x₁‖ ^ 2 := by ring
    dsimp only [c, b, d0]
    nlinarith [norm_nonneg z₀, norm_nonneg zBar]
  by_contra hgt
  push Not at hgt
  have h1 : 1 < ‖zBar‖ := (le_max_left _ _).trans_lt hgt
  have h2 : (b + |d0| + 1) / c < ‖zBar‖ := (le_max_right _ _).trans_lt hgt
  have h3 : b + |d0| + 1 < c * ‖zBar‖ := (div_lt_iff₀' hc_pos).mp h2
  have h4 : |d0| + 1 < c * ‖zBar‖ - b := by linarith
  have h5 : |d0| + 1 < ‖zBar‖ * (c * ‖zBar‖ - b) := by
    calc |d0| + 1 = 1 * (|d0| + 1) := (one_mul _).symm
      _ < ‖zBar‖ * (c * ‖zBar‖ - b) :=
          mul_lt_mul'' h1 h4 zero_le_one (by positivity)
  linarith [le_abs_self d0, show ‖zBar‖ * (c * ‖zBar‖ - b) = c * ‖zBar‖ ^ 2 - b * ‖zBar‖ by ring]

private lemma antitone_div_two_pow_eventually_const {γ : ℕ → ℝ} {γMin : ℝ}
    (hγMin : 0 < γMin) (hpos : ∀ k, 0 < γ k) (hlb : ∀ k, γMin ≤ γ k)
    (hstep : ∀ k, γ (k + 1) = γ k ∨ ∃ m : ℕ, γ (k + 1) = γ k / (2 : ℝ) ^ (m + 1)) :
    ∃ γStar > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀, γ k = γStar := by
  let S : Set ℕ := {k | γ (k + 1) ≠ γ k}
  suffices hfin : S.Finite by
    classical
    let K₀ : ℕ := hfin.toFinset.sup id + 1
    refine ⟨γ K₀, hpos K₀, K₀, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => rfl
    | succ n ih =>
      have hnot : K₀ + n ∉ S := fun hmem ↦ by
        have hle := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
        dsimp only [id, K₀] at hle
        omega
      have heq : γ (K₀ + n + 1) = γ (K₀ + n) := not_ne_iff.mp hnot
      rw [Nat.add_succ, heq, ih]
  obtain ⟨N, hN⟩ := exists_nat_gt (γ 0 / γMin)
  have hle_half : ∀ k, γ (k + 1) ≤ (if k ∈ S then (1 / 2 : ℝ) else 1) * γ k := fun k ↦ by
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte]
      rcases hstep k with heq | ⟨m, hm⟩
      · exact False.elim (hk heq)
      · rw [hm]
        have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (m + 1) :=
                pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos m)
        have hdiv := div_le_div_of_nonneg_left (hpos k).le (by norm_num : (0 : ℝ) < 2) hpow
        linarith
    · simp only [hk, ↓reduceIte, one_mul]
      have heq : γ (k + 1) = γ k := not_ne_iff.mp hk
      exact heq.le
  by_contra hinf
  have hinf' : S.Infinite := hinf
  obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq N
  classical
  let M : ℕ := F.sup id + 1
  have hFM : ∀ k ∈ F, k < M := fun k hk ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have hprod_bound : ∀ n : ℕ,
      (2 : ℝ) ^ (F.filter (· < n)).card * γ n ≤ γ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ j ih =>
      have hfilter : F.filter (· < j + 1) =
          if j ∈ F then insert j (F.filter (· < j)) else F.filter (· < j) := by
        ext x
        simp only [Finset.mem_filter, Nat.lt_succ_iff, le_iff_lt_or_eq]
        by_cases hj : j ∈ F
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hj), Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro ⟨hxF, hlt | rfl⟩
            · exact Or.inr ⟨hxF, hlt⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hxF, hlt⟩)
            · exact ⟨hj, Or.inr rfl⟩
            · exact ⟨hxF, Or.inl hlt⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), Finset.mem_filter]
          exact ⟨fun ⟨hxF, hor⟩ ↦ ⟨hxF, hor.resolve_right fun hxj ↦ hj (hxj ▸ hxF)⟩,
            fun ⟨hxF, hlt⟩ ↦ ⟨hxF, Or.inl hlt⟩⟩
      by_cases hj : j ∈ F
      · have hjnot : j ∉ F.filter (· < j) := by simp
        rw [hfilter, ite_eq_left_iff.mpr fun h ↦ False.elim (h hj),
          Finset.card_insert_of_notMem hjnot, pow_succ]
        have hjS : j ∈ S := hFS hj
        have hstep_j := hle_half j
        simp only [hjS, ↓reduceIte] at hstep_j
        have hmul : (2 : ℝ) * γ (j + 1) ≤ γ j := by linarith
        calc (2 : ℝ) ^ (F.filter (· < j)).card * 2 * γ (j + 1)
            = (2 : ℝ) ^ (F.filter (· < j)).card * (2 * γ (j + 1)) := by ring
          _ ≤ (2 : ℝ) ^ (F.filter (· < j)).card * γ j :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ ≤ γ 0 := ih
      · rw [hfilter, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]
        have hle_j : γ (j + 1) ≤ γ j := by
          have hstep_j := hle_half j
          split_ifs at hstep_j with hjS
          · linarith [hpos j]
          · linarith
        exact (mul_le_mul_of_nonneg_left hle_j (by positivity)).trans ih
  have hF_eq : F.filter (· < M) = F := Finset.filter_true_of_mem fun k hk ↦ hFM k hk
  have hM_ineq := hprod_bound M
  rw [hF_eq, hFcard] at hM_ineq
  have hpow_gt : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ m ihm =>
      rw [Nat.cast_succ, pow_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
  have h1 : (N : ℝ) * γMin < (2 : ℝ) ^ N * γ M :=
    calc (N : ℝ) * γMin < (2 : ℝ) ^ N * γMin := mul_lt_mul_of_pos_right (hpow_gt N) hγMin
      _ ≤ (2 : ℝ) ^ N * γ M := mul_le_mul_of_nonneg_left (hlb M) (by positivity)
  have h2 : γ 0 < (N : ℝ) * γMin := (div_lt_iff₀ hγMin).mp hN
  linarith

/-- **De Marchi & Themelis (2022), Theorem 4.3 (stepsize stabilization)**:
Under standing Assumption 2 (`ass:PANOC`) and boundedness of `{z^k}`, the proximal stepsize
sequence `{γ_k}` of `PANOC+` stabilizes to a positive constant `γStar > 0` for all sufficiently
large `k`. -/
theorem IsPanocPlusSeq.exists_gamma_eventually_eq_of_bounded
    {φ : Z → ℝ} {ψ : Z → EReal} {γ₀ Δ α β : ℝ}
    {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hlip : LocallyLipschitz (gradient φ))
    (hψ : IsProperPotential ψ) (hinf : ∃ M : ℝ, ∀ w, (M : EReal) ≤ compositeObj φ ψ w)
    (hseq : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ)
    (hbdd : Bornology.IsBounded (Set.range z)) :
    ∃ γStar > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀, γ k = γStar := by
  have hres_zero := hseq.tendsto_zBar_sub_z_zero hinf
  have hres_bdd : Bornology.IsBounded (Set.range fun k ↦ ‖zBar k - z k‖) :=
    Metric.isBounded_range_of_tendsto _ hres_zero
  obtain ⟨Mz, hMz⟩ := hbdd.subset_closedBall (0 : Z)
  obtain ⟨Mr, hMr⟩ := hres_bdd.subset_closedBall (0 : ℝ)
  rcases isPanocPlusSeq_iff.mp hseq with
    ⟨hγ₀, hγ₀_lt, hΔ, hα, _, hγpos, hγ0_le, hinit, hstep, _, _, _, _, _, _⟩
  let R₁ : ℝ := max Mz 0 + (1 + Δ) * max Mr 0
  have hR₁_nn : 0 ≤ R₁ := by positivity
  have hz_in_R₁ : ∀ k, ‖z k‖ ≤ R₁ := fun k ↦ by
    have h1 := hMz (Set.mem_range_self k)
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have : 0 ≤ (1 + Δ) * max Mr 0 := by positivity
    dsimp only [R₁]
    linarith [le_max_left Mz 0]
  have htrial_in_R₁ : ∀ (k : ℕ) (dTrial : Z) (τTrial : ℝ),
      ‖dTrial‖ ≤ Δ * ‖zBar k - z k‖ → τTrial ∈ Set.Ioc (0 : ℝ) 1 →
      ‖(1 - τTrial) • zBar k + τTrial • (z k + dTrial)‖ ≤ R₁ := by
    intro k dTrial τTrial hd hτ
    have hzk : ‖z k‖ ≤ max Mz 0 := by
      have h1 := hMz (Set.mem_range_self k)
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left _ _)
    have hrk : ‖zBar k - z k‖ ≤ max Mr 0 := by
      have h1 := hMr (Set.mem_range_self k)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    have hrew : (1 - τTrial) • zBar k + τTrial • (z k + dTrial) =
        z k + (1 - τTrial) • (zBar k - z k) + τTrial • dTrial := by
      rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul, smul_add]
      abel
    rw [hrew]
    have h1m : 0 ≤ 1 - τTrial := sub_nonneg.mpr hτ.2
    calc ‖z k + (1 - τTrial) • (zBar k - z k) + τTrial • dTrial‖
        ≤ ‖z k‖ + ‖(1 - τTrial) • (zBar k - z k)‖ + ‖τTrial • dTrial‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = ‖z k‖ + (1 - τTrial) * ‖zBar k - z k‖ + τTrial * ‖dTrial‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1m, Real.norm_of_nonneg hτ.1.le]
      _ ≤ ‖z k‖ + 1 * ‖zBar k - z k‖ + 1 * (Δ * ‖zBar k - z k‖) := by
          have ha : (1 - τTrial) * ‖zBar k - z k‖ ≤ 1 * ‖zBar k - z k‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (norm_nonneg _)
          have hb : τTrial * ‖dTrial‖ ≤ 1 * (Δ * ‖zBar k - z k‖) :=
            mul_le_mul hτ.2 hd (norm_nonneg _) zero_le_one
          linarith
      _ = ‖z k‖ + (1 + Δ) * ‖zBar k - z k‖ := by ring
      _ ≤ max Mz 0 + (1 + Δ) * max Mr 0 :=
          add_le_add hzk (mul_le_mul_of_nonneg_left hrk (by positivity))
  obtain ⟨R₂, hR₂⟩ := proxGradMap_uniformly_bounded hψ hγ₀ hγ₀_lt hφ
    (Metric.isBounded_closedBall (x := (0 : Z)) (r := R₁))
  let R : ℝ := max R₁ (max R₂ 0)
  have hK_cpt : IsCompact (Metric.closedBall (0 : Z) R) := isCompact_closedBall (0 : Z) R
  obtain ⟨L, hL⟩ := locallyLipschitz_exists_lipschitzOnWith_isCompact hlip hK_cpt
  let L' : ℝ := max (L : ℝ) 1
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfail_lb : ∀ {γTrial : ℝ} {u uBar : Z},
      0 < γTrial → γTrial ≤ γ₀ → ‖u‖ ≤ R₁ →
      uBar ∈ proxGradMap φ ψ γTrial u →
      ¬ panocGammaDescent φ α γTrial u uBar →
      α / L' < γTrial := by
    intro γTrial u uBar hγt_pos hγt_le hu_norm huBar hnot
    have hu_B1 : u ∈ Metric.closedBall (0 : Z) R₁ := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hu_BR : u ∈ Metric.closedBall (0 : Z) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hu_norm.trans (le_max_left _ _)
    have huBar_norm : ‖uBar‖ ≤ R₂ := hR₂ γTrial ⟨hγt_pos, hγt_le⟩ u hu_B1 uBar huBar
    have huBar_BR : uBar ∈ Metric.closedBall (0 : Z) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact huBar_norm.trans ((le_max_left R₂ 0).trans (le_max_right _ _))
    have hdesc_L := Optimization.descent_lemma_of_lipschitzOnWith_gradient
      (f := φ) (S := Metric.closedBall (0 : Z) R) (x := u) (d := uBar - u) (α := 1) (L := L)
      (convex_closedBall (0 : Z) R) zero_le_one hu_BR
      (by simpa only [one_smul, add_sub_cancel] using huBar_BR)
      (fun w _ ↦ hφ.differentiable one_ne_zero w) hL
    have hdesc_L' : φ uBar ≤ φ u + ⟪gradient φ u, uBar - u⟫ +
        ((L : ℝ) / 2) * ‖uBar - u‖ ^ 2 := by
      simpa only [one_smul, add_sub_cancel, one_mul, one_pow, mul_one] using hdesc_L
    rw [panocGammaDescent_iff, not_le] at hnot
    have hstrict : (α / (2 * γTrial)) * ‖uBar - u‖ ^ 2 < ((L : ℝ) / 2) * ‖uBar - u‖ ^ 2 := by
      linarith
    have hnorm_pos : 0 < ‖uBar - u‖ ^ 2 := by
      by_contra h0
      have hsq0 : ‖uBar - u‖ ^ 2 = 0 := le_antisymm (not_lt.mp h0) (sq_nonneg _)
      rw [hsq0, mul_zero, mul_zero] at hstrict
      exact lt_irrefl 0 hstrict
    have hcoef_lt : α / (2 * γTrial) < L' / 2 := by
      have h1 : α / (2 * γTrial) < (L : ℝ) / 2 :=
        lt_of_mul_lt_mul_right hstrict hnorm_pos.le
      have h2 : (L : ℝ) / 2 ≤ L' / 2 :=
        div_le_div_of_nonneg_right (le_max_left _ _) zero_le_two
      exact h1.trans_le h2
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two] at hcoef_lt
    rw [div_lt_iff₀ hL'_pos]
    linarith
  let γMin : ℝ := min γ₀ (α / (2 * L'))
  have hγMin_pos : 0 < γMin := lt_min hγ₀ (div_pos hα.1 (by positivity))
  have hγ_lb : ∀ k, γMin ≤ γ k := by
    intro k
    induction k with
    | zero =>
      rcases hinit with h0 | ⟨m, hm, zBarTrial, hzBarT, hnot⟩
      · rw [h0]; exact min_le_left _ _
      · have h2le : 2 * γ 0 ≤ γ₀ := by
          rw [hm]
          have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (m + 1) :=
                  pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos m)
          have hdiv := div_le_div_of_nonneg_left hγ₀.le (by norm_num : (0 : ℝ) < 2) hpow
          linarith
        have hlt := hfail_lb (by linarith [hγpos 0]) h2le (hz_in_R₁ 0) hzBarT hnot
        have hdiv : α / (2 * L') ≤ γ 0 := by
          have : α / (2 * L') = (α / L') / 2 := by ring
          linarith
        exact (min_le_right _ _).trans hdiv
    | succ k ih =>
      rcases hstep k with heq | ⟨m, hm, dTrial, τTrial, zBarTrial, hd, hτ, hzBarT, hnot⟩
      · rw [heq]; exact ih
      · have h2le : 2 * γ (k + 1) ≤ γ₀ := by
          have h2k : 2 * γ (k + 1) ≤ γ k := by
            rw [hm]
            have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
                _ ≤ (2 : ℝ) ^ (m + 1) :=
                    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos m)
            have hdiv := div_le_div_of_nonneg_left (hγpos k).le (by norm_num : (0 : ℝ) < 2) hpow
            linarith
          exact h2k.trans (hseq.gamma_le_gamma0 k)
        have ht_norm := htrial_in_R₁ k dTrial τTrial hd hτ
        have hlt := hfail_lb (by linarith [hγpos (k + 1)]) h2le ht_norm hzBarT hnot
        have hdiv : α / (2 * L') ≤ γ (k + 1) := by
          have : α / (2 * L') = (α / L') / 2 := by ring
          linarith
        exact (min_le_right _ _).trans hdiv
  refine antitone_div_two_pow_eventually_const hγMin_pos hγpos hγ_lb fun k ↦ ?_
  rcases hstep k with heq | ⟨m, hm, _⟩
  · exact Or.inl heq
  · exact Or.inr ⟨m, hm⟩

end BoundedProxGradMap

end StepsizeStabilization

/-! ### 4. Proposition A.1 (`prop:PANOC`) — Subsequential Convergence and Stationarity -/

section PropositionPanoc

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- **Proposition A.1 (`prop:PANOC`, `PANOC.tex:69-135`) under stepsize lower bound**:
If `{γ_k}` is bounded away from `0` and `z (K j) → zStar` along a strictly monotone index map `K`,
then `zStar` is stationary for `ω = φ + ψ`, `zBar (K j) → zStar` `ω`-attentively, and `zBar (K j)`
is eventually `ε`-stationary (with `‖panocResidual‖ ≤ ε`) for every `ε > 0`. -/
theorem panoc_convergence_of_gamma_bddBelow
    {φ : Z → ℝ} {ψ : Z → EReal} {γ₀ Δ α β : ℝ}
    {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ} {K : ℕ → ℕ} {zStar : Z}
    (hφ : ContDiff ℝ 1 φ) (hψ : IsProperPotential ψ) (hlsc : LowerSemicontinuous ψ)
    (hinf : ∃ M : ℝ, ∀ w, (M : EReal) ≤ compositeObj φ ψ w)
    (hseq : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ)
    (hγ_lb : ∃ γMin > 0, ∀ k, γMin ≤ γ k)
    (hK : StrictMono K) (hz_lim : Tendsto (z ∘ K) atTop (𝓝 zStar)) :
    IsStationary (compositeObj φ ψ) zStar ∧
      Tendsto (zBar ∘ K) atTop (𝓝 zStar) ∧
      AttentiveTendsto (compositeObj φ ψ) (zBar ∘ K) zStar ∧
      ∀ ε > 0, ∀ᶠ j in atTop,
        ‖panocResidual φ (γ (K j)) (z (K j)) (zBar (K j))‖ ≤ ε ∧
          IsEpsStationary (compositeObj φ ψ) ε (zBar (K j)) := by
  obtain ⟨γMin, hγMin_pos, hγMin⟩ := hγ_lb
  rcases isPanocPlusSeq_iff.mp hseq with
    ⟨_, _, _, _, _, hγpos, _, _, _, _, _, _, hzBar_prox, _, _⟩
  have hres_K : Tendsto (fun j ↦ ‖zBar (K j) - z (K j)‖) atTop (𝓝 0) :=
    (hseq.tendsto_zBar_sub_z_zero hinf).comp hK.tendsto_atTop
  have hzBar_lim : Tendsto (zBar ∘ K) atTop (𝓝 zStar) := by
    have hdiff : Tendsto (fun j ↦ zBar (K j) - z (K j)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hres_K
    simpa [Function.comp_def, sub_add_cancel] using hdiff.add hz_lim
  have hφ_cont : Continuous φ := hφ.continuous
  have hgrad_cont : Continuous (gradient φ) := hφ.continuous_gradient one_ne_zero
  have hφz_lim : Tendsto (fun j ↦ φ (z (K j))) atTop (𝓝 (φ zStar)) :=
    (hφ_cont.tendsto zStar).comp hz_lim
  have hgrad_z_lim : Tendsto (fun j ↦ gradient φ (z (K j))) atTop (𝓝 (gradient φ zStar)) :=
    (hgrad_cont.tendsto zStar).comp hz_lim
  have hgrad_zBar_lim : Tendsto (fun j ↦ gradient φ (zBar (K j))) atTop (𝓝 (gradient φ zStar)) :=
    (hgrad_cont.tendsto zStar).comp hzBar_lim
  have hinner_zero : Tendsto (fun j ↦ ⟪gradient φ (z (K j)), zBar (K j) - z (K j)⟫)
      atTop (𝓝 0) := by
    have hdiff : Tendsto (fun j ↦ zBar (K j) - z (K j)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hres_K
    simpa only [inner_zero_right] using Filter.Tendsto.inner hgrad_z_lim hdiff
  have hquad_zero : Tendsto (fun j ↦ (1 / (2 * γ (K j))) * ‖zBar (K j) - z (K j)‖ ^ 2)
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun j ↦ ‖zBar (K j) - z (K j)‖ ^ 2 / γ (K j)) atTop (𝓝 0) :=
      (hseq.summable_residual_sq_div_gamma hinf).tendsto_atTop_zero.comp hK.tendsto_atTop
    have hmul : Tendsto (fun j ↦ (1 / 2 : ℝ) * (‖zBar (K j) - z (K j)‖ ^ 2 / γ (K j)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hsum.const_mul (1 / 2 : ℝ)
    exact hmul.congr fun j ↦ by ring
  have hinner_star_zero : Tendsto (fun j ↦ ⟪gradient φ (z (K j)), zStar - z (K j)⟫)
      atTop (𝓝 0) := by
    have hdiff : Tendsto (fun j ↦ zStar - z (K j)) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := zStar)).sub hz_lim
      simpa only [sub_self, Function.comp_def] using hsub
    simpa only [inner_zero_right] using Filter.Tendsto.inner hgrad_z_lim hdiff
  have hquad_star_zero : Tendsto (fun j ↦ (1 / (2 * γ (K j))) * ‖zStar - z (K j)‖ ^ 2)
      atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun j ↦ (1 / (2 * γMin)) * ‖zStar - z (K j)‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ zStar - z (K j)) atTop (𝓝 0) := by
        have hsub := (tendsto_const_nhds (x := zStar)).sub hz_lim
        simpa only [sub_self, Function.comp_def] using hsub
      have hd : Tendsto (fun j ↦ ‖zStar - z (K j)‖ ^ 2) atTop (𝓝 0) := by
        simpa using h1.norm.pow 2
      simpa only [mul_zero] using hd.const_mul (1 / (2 * γMin))
    refine squeeze_zero (fun j ↦ by have := hγpos (K j); positivity) (fun j ↦ ?_) hnorm_lim
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (hγMin (K j)) zero_le_two)
  set Φ0 : ℝ := (forwardBackwardEnvelope φ ψ (γ 0) (z 0)).toReal
  have hΦ_le_0 : ∀ j, (forwardBackwardEnvelope φ ψ (γ (K j)) (z (K j))).toReal ≤ Φ0 :=
    fun j ↦ hseq.antitone_fbe_toReal (Nat.zero_le (K j))
  have hψ_ub_seq : Tendsto (fun j ↦
      Φ0 - φ (z (K j)) - ⟪gradient φ (z (K j)), zBar (K j) - z (K j)⟫ -
        (1 / (2 * γ (K j))) * ‖zBar (K j) - z (K j)‖ ^ 2)
      atTop (𝓝 (Φ0 - φ zStar)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds.sub hφz_lim).sub hinner_zero).sub hquad_zero
  have hψ_zBar_le : ∀ j, (ψ (zBar (K j))).toReal ≤
      Φ0 - φ (z (K j)) - ⟪gradient φ (z (K j)), zBar (K j) - z (K j)⟫ -
        (1 / (2 * γ (K j))) * ‖zBar (K j) - z (K j)‖ ^ 2 := by
    intro j
    have hfbe := toReal_forwardBackwardEnvelope_eq_of_mem_proxGradMap
      (hγpos (K j)) (hzBar_prox (K j))
    linarith [hΦ_le_0 j]
  have hzStar_top : ψ zStar ≠ ⊤ := by
    intro htop
    have hlt_top : ((Φ0 - φ zStar + 1 : ℝ) : EReal) < ψ zStar := by
      rw [htop]; exact EReal.coe_lt_top _
    have hlsc_top := hlsc zStar ((Φ0 - φ zStar + 1 : ℝ) : EReal) hlt_top
    have hev1 := hzBar_lim.eventually hlsc_top
    have hev2 := (tendsto_order.mp hψ_ub_seq).2 (Φ0 - φ zStar + 1) (by linarith)
    obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
    change ((Φ0 - φ zStar + 1 : ℝ) : EReal) < ψ (zBar (K j)) at hj1
    have hψj := mem_effDomain_iff.mp (mem_effDomain_of_mem_proxGradMap (hzBar_prox (K j)))
    rw [← EReal.coe_toReal hψj.2 hψj.1, EReal.coe_lt_coe_iff] at hj1
    linarith [hψ_zBar_le j]
  have hzStar_eff : zStar ∈ effDomain ψ := mem_effDomain_iff.mpr ⟨hψ.ne_bot zStar, hzStar_top⟩
  have hzStar_comp_eff : zStar ∈ effDomain (compositeObj φ ψ) :=
    mem_effDomain_compositeObj_iff.mpr hzStar_eff
  have hψ_lim : Tendsto (fun j ↦ (ψ (zBar (K j))).toReal) atTop (𝓝 (ψ zStar).toReal) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hlt_lb : (((ψ zStar).toReal - δ / 2 : ℝ) : EReal) < ψ zStar := by
      conv_rhs => rw [← EReal.coe_toReal hzStar_top (hψ.ne_bot zStar)]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hlsc_lb := hlsc zStar (((ψ zStar).toReal - δ / 2 : ℝ) : EReal) hlt_lb
    have hev_lb : ∀ᶠ j in atTop, (ψ zStar).toReal - δ < (ψ (zBar (K j))).toReal := by
      have h1 := hzBar_lim.eventually hlsc_lb
      filter_upwards [h1] with j hj
      change (((ψ zStar).toReal - δ / 2 : ℝ) : EReal) < ψ (zBar (K j)) at hj
      have hψj := mem_effDomain_iff.mp (mem_effDomain_of_mem_proxGradMap (hzBar_prox (K j)))
      rw [← EReal.coe_toReal hψj.2 hψj.1, EReal.coe_lt_coe_iff] at hj
      linarith
    have hub_lim : Tendsto (fun j ↦
        φ (z (K j)) + ⟪gradient φ (z (K j)), zStar - z (K j)⟫ +
          (1 / (2 * γ (K j))) * ‖zStar - z (K j)‖ ^ 2 + (ψ zStar).toReal -
          (φ (z (K j)) + ⟪gradient φ (z (K j)), zBar (K j) - z (K j)⟫ +
            (1 / (2 * γ (K j))) * ‖zBar (K j) - z (K j)‖ ^ 2))
        atTop (𝓝 (ψ zStar).toReal) := by
      have hA : Tendsto (fun j ↦ φ (z (K j)) + ⟪gradient φ (z (K j)), zStar - z (K j)⟫ +
          (1 / (2 * γ (K j))) * ‖zStar - z (K j)‖ ^ 2 + (ψ zStar).toReal)
          atTop (𝓝 (φ zStar + (ψ zStar).toReal)) := by
        simpa using ((hφz_lim.add hinner_star_zero).add hquad_star_zero).add tendsto_const_nhds
      have hB : Tendsto (fun j ↦ φ (z (K j)) + ⟪gradient φ (z (K j)), zBar (K j) - z (K j)⟫ +
          (1 / (2 * γ (K j))) * ‖zBar (K j) - z (K j)‖ ^ 2)
          atTop (𝓝 (φ zStar)) := by
        simpa using (hφz_lim.add hinner_zero).add hquad_zero
      simpa only [add_sub_cancel_left] using hA.sub hB
    have hev_ub : ∀ᶠ j in atTop, (ψ (zBar (K j))).toReal < (ψ zStar).toReal + δ := by
      filter_upwards [(tendsto_order.mp hub_lim).2 ((ψ zStar).toReal + δ) (by linarith)] with j hj
      have hfbe_le := forwardBackwardEnvelope_le φ ψ (γ (K j)) (z (K j)) zStar
      rw [← EReal.coe_toReal hzStar_top (hψ.ne_bot zStar), ← EReal.coe_add] at hfbe_le
      have hfbe_fin := mem_effDomain_iff.mp
        (forwardBackwardEnvelope_mem_effDomain_of_mem_proxGradMap
          (hγpos (K j)) (hzBar_prox (K j)))
      have htr_le := EReal.toReal_le_toReal hfbe_le hfbe_fin.1 (EReal.coe_ne_top _)
      rw [EReal.toReal_coe,
        toReal_forwardBackwardEnvelope_eq_of_mem_proxGradMap (hγpos (K j)) (hzBar_prox (K j))]
        at htr_le
      have hrew : ‖zStar - z (K j)‖ ^ 2 / (2 * γ (K j)) =
          (1 / (2 * γ (K j))) * ‖zStar - z (K j)‖ ^ 2 := by ring
      rw [hrew] at htr_le
      linarith
    filter_upwards [hev_lb, hev_ub] with j hj1 hj2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hatt_ψ : AttentiveTendsto ψ (zBar ∘ K) zStar := by
    rw [attentiveTendsto_iff_toReal]
    exact ⟨hzStar_eff, hzBar_lim,
      Eventually.of_forall fun j ↦ mem_effDomain_of_mem_proxGradMap (hzBar_prox (K j)),
      hψ_lim⟩
  have hatt_ω : AttentiveTendsto (compositeObj φ ψ) (zBar ∘ K) zStar :=
    (attentiveTendsto_compositeObj_iff (hφ_cont.continuousAt (x := zStar))).mpr hatt_ψ
  have hres_vec_zero : Tendsto (fun j ↦ panocResidual φ (γ (K j)) (z (K j)) (zBar (K j)))
      atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun j ↦ (γ (K j))⁻¹ • (z (K j) - zBar (K j))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ j, ‖(γ (K j))⁻¹ • (z (K j) - zBar (K j))‖ ≤
          γMin⁻¹ * ‖zBar (K j) - z (K j)‖ := fun j ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hγpos (K j)).le),
          norm_sub_rev (z (K j)) (zBar (K j))]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hγMin_pos (hγMin (K j))) (norm_nonneg _)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
        (by simpa only [mul_zero] using hres_K.const_mul γMin⁻¹)
    have hterm2 : Tendsto (fun j ↦ gradient φ (zBar (K j)) - gradient φ (z (K j)))
        atTop (𝓝 0) := by
      simpa only [sub_self] using hgrad_zBar_lim.sub hgrad_z_lim
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    refine hsum.congr fun j ↦ ?_
    rw [panocResidual_apply]
    abel
  have hres_mem : ∀ j, panocResidual φ (γ (K j)) (z (K j)) (zBar (K j)) ∈
      innerLimitingSubdiff (compositeObj φ ψ) (zBar (K j)) :=
    fun j ↦ panocResidual_mem_innerLimitingSubdiff hφ (hγpos (K j)) (hzBar_prox (K j))
  have hstat : IsStationary (compositeObj φ ψ) zStar := by
    rw [isStationary_iff, mem_innerLimitingSubdiff_iff]
    have hω_fin := mem_effDomain_iff.mp hzStar_comp_eff
    have hω_tr_lim := (attentiveTendsto_iff_toReal.mp hatt_ω).2.2.2
    refine mem_limitingSubdiff_of_tendsto hω_fin.1 hω_fin.2
      (fun j ↦ mem_innerLimitingSubdiff_iff.mp (hres_mem j))
      hzBar_lim hω_tr_lim ?_
    exact ((innerSL ℝ).continuous.tendsto (0 : Z)).comp hres_vec_zero
  refine ⟨hstat, hzBar_lim, hatt_ω, fun ε hε ↦ ?_⟩
  have hev_norm : ∀ᶠ j in atTop,
      ‖panocResidual φ (γ (K j)) (z (K j)) (zBar (K j))‖ < ε := by
    simpa [dist_zero_right] using (Metric.tendsto_nhds.mp hres_vec_zero) ε hε
  filter_upwards [hev_norm] with j hj
  exact ⟨hj.le, isEpsStationary_iff.mpr ⟨_, hres_mem j, hj.le⟩⟩

/-- **Proposition A.1 (`prop:PANOC`, repaired under bounded iterates `{z^k}`)**:
Under Assumption 2 (`ass:PANOC`) and boundedness of `{z^k}`, for every accumulation point `zStar`
with `z (K j) → zStar` along a strictly monotone subsequence `K`, `zStar` is stationary for
`ω = φ + ψ`, `zBar (K j) → zStar` `ω`-attentively, and `zBar (K j)` is eventually `ε`-stationary
for every `ε > 0` (matching De Marchi & Themelis 2022, Theorem 4.3). -/
theorem prop_panoc_of_bounded [FiniteDimensional ℝ Z]
    {φ : Z → ℝ} {ψ : Z → EReal} {γ₀ Δ α β : ℝ}
    {z zBar d : ℕ → Z} {γ τ : ℕ → ℝ} {K : ℕ → ℕ} {zStar : Z}
    (hφ : ContDiff ℝ 1 φ) (hlip : LocallyLipschitz (gradient φ))
    (hψ : IsProperPotential ψ) (hlsc : LowerSemicontinuous ψ)
    (hinf : ∃ M : ℝ, ∀ w, (M : EReal) ≤ compositeObj φ ψ w)
    (hseq : IsPanocPlusSeq φ ψ γ₀ Δ α β z zBar d γ τ)
    (hbdd : Bornology.IsBounded (Set.range z))
    (hK : StrictMono K) (hz_lim : Tendsto (z ∘ K) atTop (𝓝 zStar)) :
    IsStationary (compositeObj φ ψ) zStar ∧
      Tendsto (zBar ∘ K) atTop (𝓝 zStar) ∧
      AttentiveTendsto (compositeObj φ ψ) (zBar ∘ K) zStar ∧
      ∀ ε > 0, ∀ᶠ j in atTop,
        ‖panocResidual φ (γ (K j)) (z (K j)) (zBar (K j))‖ ≤ ε ∧
          IsEpsStationary (compositeObj φ ψ) ε (zBar (K j)) := by
  obtain ⟨γStar, hγStar_pos, K₀, hK₀⟩ :=
    hseq.exists_gamma_eventually_eq_of_bounded hφ hlip hψ hinf hbdd
  have hγ_lb : ∃ γMin > 0, ∀ k, γMin ≤ γ k := by
    refine ⟨γ K₀, (isPanocPlusSeq_iff.mp hseq).2.2.2.2.2.1 K₀, fun k ↦ ?_⟩
    by_cases hk : k ≤ K₀
    · exact hseq.antitone_gamma hk
    · rw [hK₀ K₀ le_rfl, hK₀ k (le_of_not_ge hk)]
  exact panoc_convergence_of_gamma_bddBelow hφ hψ hlsc hinf hseq hγ_lb hK hz_lim

end PropositionPanoc

end Papers.arxiv_2203_05276
