module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yemi Ojo, Khaled Laib, and Ioannis Lestas, "On the synchronization of the Kuramoto-type model of
oscillators with lossy couplings", arXiv:2212.09634 (v1), https://arxiv.org/abs/2212.09634.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.ShiftInvariantStability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_09634.Defs

import PaperLib.Combinatorics.Digraph.LaplacianSpectrum
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_09634.Laplacian

/-!
# Frequency Synchronization and Equilibrium Uniqueness for Lossy Kuramoto Networks

Main Euclidean synchronization and uniqueness theorems for `arXiv:2212.09634v1`, formalized under
standard Lean axioms:

1. **Frequency synchronization and local asymptotic stability of `syncManifold δ*` (`Theorem 1`)**:
   for any equilibrium `δ*` lying in `net.syncSet γ` with `γ < π / 2 - net.maxPhaseShift`,
   the synchronization manifold `syncManifold δ* = {δ* + c · 1 | c ∈ ℝ}` is Lyapunov stable over all
   finite-horizon local solutions (`ODE.IsLyapunovStableSet`), locally asymptotically stable
   (`ODE.IsLocallyAsymptoticallyStableSet`), and has local pointwise exponential attraction with
   global forward solution existence (`ODE.HasLocalPointwiseAttractionToSet`); every individual
   equilibrium on `syncManifold δ*` satisfies canonical `ODE.IsLyapunovStable`; and trajectories
   starting sufficiently close to `syncManifold δ*` exist globally on `[0, ∞)` and converge to
   `δ_dag ∈ syncManifold δ*` in both the infinity norm on `V → ℝ` and the Euclidean 2-norm on
   `EuclideanSpace ℝ V` (`euclideanSyncManifold`), with asymptotic frequency synchronization
   `net.rhs (δ t) → 0`.
2. **Uniqueness of equilibrium phase differences (`Proposition 1`)**:
   any two equilibria `δ₁ ∈ net.syncSet γ₁` and `δ₂ ∈ net.syncSet γ₂` with
   `γ₁, γ₂ < π / 2 - net.maxPhaseShift` have identical pairwise phase differences
   `δ₁ i - δ₁ j = δ₂ i - δ₂ j` and identical oriented edge-difference vectors
   `(incMatrix ori)ᵀ *ᵥ δ₁ = (incMatrix ori)ᵀ *ᵥ δ₂`, so `δ₂ ∈ syncManifold δ₁`.

Compact phase-torus synchronization (`PhaseTorus V = V → AddCircle (2 * Real.pi)`) is formalized
in `Papers.arxiv_2212_09634.Torus`.

## Main declarations

- `euclideanSyncManifold`, `LossyKuramotoNetwork.euclideanRhs`
- `LossyKuramotoNetwork.exists_nhd_pointwiseExpConv_syncManifold`
- `LossyKuramotoNetwork.isLyapunovStableSet_syncManifold`
- `LossyKuramotoNetwork.isLocallyAsymptoticallyStableSet_syncManifold`
- `LossyKuramotoNetwork.hasLocalPointwiseAttractionToSet_syncManifold`
- `LossyKuramotoNetwork.thrmfreq_frequency_synchronization`
- `LossyKuramotoNetwork.isLocallyAsymptoticallyStableSet_euclideanSyncManifold`
- `LossyKuramotoNetwork.hasLocalPointwiseAttractionToSet_euclideanSyncManifold`
- `LossyKuramotoNetwork.lyapunovStable_of_mem_syncManifold`
- `LossyKuramotoNetwork.phaseDiff_eq_of_rhs_eq_zero_mem_syncSet`
- `LossyKuramotoNetwork.incMatrix_transpose_mulVec_eq_of_rhs_eq_zero_mem_syncSet`
- `LossyKuramotoNetwork.mem_syncManifold_of_rhs_eq_zero_mem_syncSet`

## Source correspondence

- `Revised_Root_Sync_LCSS_30-Nov-2022.tex` (`arXiv:2212.09634v1`):
  - `\label{thrmfreq}`, `\label{proofsyn-a}`:
    `LossyKuramotoNetwork.thrmfreq_frequency_synchronization`,
    `LossyKuramotoNetwork.isLyapunovStableSet_syncManifold`,
    `LossyKuramotoNetwork.isLocallyAsymptoticallyStableSet_syncManifold`,
    `LossyKuramotoNetwork.hasLocalPointwiseAttractionToSet_syncManifold`,
    `LossyKuramotoNetwork.exists_nhd_pointwiseExpConv_syncManifold`,
    `LossyKuramotoNetwork.isLocallyAsymptoticallyStableSet_euclideanSyncManifold`,
    `LossyKuramotoNetwork.hasLocalPointwiseAttractionToSet_euclideanSyncManifold`,
    `LossyKuramotoNetwork.lyapunovStable_of_mem_syncManifold`.
  - `\label{propfreq}`, `\label{proofsyn-b}`:
    `LossyKuramotoNetwork.phaseDiff_eq_of_rhs_eq_zero_mem_syncSet`,
    `LossyKuramotoNetwork.incMatrix_transpose_mulVec_eq_of_rhs_eq_zero_mem_syncSet`,
    `LossyKuramotoNetwork.mem_syncManifold_of_rhs_eq_zero_mem_syncSet`.

## Formalization Notes

In `\label{proofsyn-b}` (Appendix B), the proof asserts that `f_i(δ)` is injective on `C(γ)`,
whereas `rhs (δ + c · 1) = rhs δ` by shift invariance (witnessed in
`Papers.arxiv_2212_09634.Examples`). The statement of Proposition 1 remains
valid and is proved here via integral mean-value reduction to a strictly positive connected
out-Laplacian. See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2212_09634

/-! ### Euclidean 2-norm carrier -/

/-- The synchronization manifold `{x* + c · 1 | c ∈ ℝ}` in `EuclideanSpace ℝ V` (equipped with the
Euclidean 2-norm). -/
def euclideanSyncManifold {V : Type*} (δStar : V → ℝ) : Set (EuclideanSpace ℝ V) :=
  {x : EuclideanSpace ℝ V |
    ∃ c : ℝ, x = (EuclideanSpace.equiv V ℝ).symm δStar +
      c • (EuclideanSpace.equiv V ℝ).symm (fun _ ↦ 1)}

lemma euclideanSyncManifold_def {V : Type*} (δStar : V → ℝ) :
    euclideanSyncManifold δStar =
      {x : EuclideanSpace ℝ V |
        ∃ c : ℝ, x = (EuclideanSpace.equiv V ℝ).symm δStar +
          c • (EuclideanSpace.equiv V ℝ).symm (fun _ ↦ 1)} := by
  rfl

@[simp, grind =]
theorem mem_euclideanSyncManifold_iff {V : Type*} {δStar : V → ℝ}
    {x : EuclideanSpace ℝ V} :
    x ∈ euclideanSyncManifold δStar ↔
      EuclideanSpace.equiv V ℝ x ∈ syncManifold δStar := by
  rw [euclideanSyncManifold_def, Set.mem_ofPred_eq, mem_syncManifold_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · rw [hc, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    ext i
    simp
  · apply (EuclideanSpace.equiv V ℝ).injective
    rw [hc, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    ext i
    simp

private lemma syncManifold_eq_smul_set {V : Type*} (δStar : V → ℝ) :
    {x : V → ℝ | ∃ c : ℝ, x = δStar + c • (fun _ ↦ (1 : ℝ))} = syncManifold δStar := by
  ext x
  rw [Set.mem_ofPred_eq, mem_syncManifold_iff]
  simp [Pi.smul_def]

namespace LossyKuramotoNetwork

variable {V : Type*} [Fintype V]

/-- The lossy Kuramoto vector field transported to `EuclideanSpace ℝ V` (equipped with the
Euclidean 2-norm). -/
noncomputable def euclideanRhs (net : LossyKuramotoNetwork V) (x : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  (EuclideanSpace.equiv V ℝ).symm (net.rhs (EuclideanSpace.equiv V ℝ x))

lemma euclideanRhs_def (net : LossyKuramotoNetwork V) (x : EuclideanSpace ℝ V) :
    net.euclideanRhs x =
      (EuclideanSpace.equiv V ℝ).symm (net.rhs (EuclideanSpace.equiv V ℝ x)) := by
  rfl

@[simp]
theorem euclideanEquiv_euclideanRhs (net : LossyKuramotoNetwork V) (x : EuclideanSpace ℝ V) :
    EuclideanSpace.equiv V ℝ (net.euclideanRhs x) = net.rhs (EuclideanSpace.equiv V ℝ x) := by
  rw [net.euclideanRhs_def, ContinuousLinearEquiv.apply_symm_apply]

/-! ### Frequency synchronization and manifold stability -/

private lemma exists_splitting_isHurwitzStable [DecidableEq V] (net : LossyKuramotoNetwork V)
    {γ : ℝ} {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift)
    (hδ : δStar ∈ net.syncSet γ) :
    let A :=
      (-(Matrix.diagonal net.gain *
        net.jacobianLaplacian δStar)).mulVecLin.toContinuousLinearMap
    ∃ ℓ : (V → ℝ) →L[ℝ] ℝ,
      ℓ (fun _ ↦ 1) = 1 ∧
      ∃ hinv : ∀ w ∈ LinearMap.ker (ℓ : (V → ℝ) →ₗ[ℝ] ℝ),
        A w ∈ LinearMap.ker (ℓ : (V → ℝ) →ₗ[ℝ] ℝ),
        (A.restrict hinv).IsHurwitzStable := by
  intro A
  have : Nonempty V := net.connected.nonempty
  obtain ⟨π, _, hπ_sum, _, hW, hHurw⟩ :=
    Matrix.exists_pos_stationary_and_isHurwitzStable_restrict_neg_diagonal_mul_outLaplacian
      (net.jacobianWeightMatrix_isNonnegWeightMatrix hγ hδ)
      (net.jacobianWeightMatrix_isStronglyConnected hγ hδ)
      net.gain_pos
  let ℓ : (V → ℝ) →L[ℝ] ℝ :=
    ∑ i : V, π i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
  have hℓ_apply : ∀ u : V → ℝ, ℓ u = π ⬝ᵥ u := fun u ↦ by
    simp [ℓ, dotProduct]
  have hℓ_one : ℓ (fun _ ↦ 1) = 1 := by
    rw [hℓ_apply]
    simpa [dotProduct] using hπ_sum
  have hker : Matrix.dotProductKer π = LinearMap.ker (ℓ : (V → ℝ) →ₗ[ℝ] ℝ) := by
    ext u
    simp [Matrix.mem_dotProductKer_iff, hℓ_apply]
  have hA_eq : A = LinearMap.toContinuousLinearMap
      (-(Matrix.diagonal net.gain * (net.jacobianWeightMatrix δStar).outLaplacian)).mulVecLin := by
    dsimp only [A]
    rw [net.jacobianLaplacian_eq_outLaplacian]
  have haux : ∀ (W : Submodule ℝ (V → ℝ)), Matrix.dotProductKer π = W →
      ∃ hinv : ∀ w ∈ W, A w ∈ W, (A.restrict hinv).IsHurwitzStable := by
    intro W hEq
    subst hEq
    rw [hA_eq]
    exact ⟨hW, hHurw⟩
  obtain ⟨hinv, hhurw⟩ := haux (LinearMap.ker (ℓ : (V → ℝ) →ₗ[ℝ] ℝ)) hker
  exact ⟨ℓ, hℓ_one, hinv, hhurw⟩

private lemma rhs_add_smul_one (net : LossyKuramotoNetwork V) (δ : V → ℝ) (c : ℝ) :
    net.rhs (δ + c • (fun _ ↦ (1 : ℝ))) = net.rhs δ := by
  have hc : c • (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ c := by
    ext i; simp
  rw [hc, net.rhs_add_const]

private lemma exists_lipschitzOnWith_rhs (net : LossyKuramotoNetwork V) (δStar : V → ℝ) :
    ∃ U ∈ 𝓝 δStar, ∃ L_f : ℝ≥0, LipschitzOnWith L_f net.rhs U := by
  obtain ⟨L_f, U, hU, hL⟩ := (net.contDiff_rhs (n := 1)).contDiffAt.exists_lipschitzOnWith
  exact ⟨U, hU, L_f, hL⟩

private lemma exists_lipschitzOnWith_euclideanRhs (net : LossyKuramotoNetwork V)
    (x₀ : EuclideanSpace ℝ V) :
    ∃ U ∈ 𝓝 x₀, ∃ L_f : ℝ≥0, LipschitzOnWith L_f net.euclideanRhs U := by
  let e := EuclideanSpace.equiv V ℝ
  have hc1 : ContDiff ℝ 1 net.euclideanRhs := by
    have hfun : net.euclideanRhs =
        (e.symm : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V) ∘
          net.rhs ∘ (e : EuclideanSpace ℝ V →L[ℝ] (V → ℝ)) := by
      funext x; exact net.euclideanRhs_def x
    rw [hfun]
    exact (e.symm : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V).contDiff.comp
      ((net.contDiff_rhs (n := 1)).comp (e : EuclideanSpace ℝ V →L[ℝ] (V → ℝ)).contDiff)
  obtain ⟨L_f, U, hU, hL⟩ := hc1.contDiffAt.exists_lipschitzOnWith
  exact ⟨U, hU, L_f, hL⟩

/-- Global forward existence and quantitative exponential convergence to the synchronization
manifold: under `net.rhs δ* = 0` and `δ* ∈ net.syncSet γ` with `γ < π / 2 - net.maxPhaseShift`,
there exist an open neighborhood `Ξ` of `syncManifold δ*`, `r > 0`
(`{δ | infDist δ (syncManifold δ*) < r} ⊆ Ξ`), `K ≥ 1`, and `α > 0` such that every initial state
`δ₀ ∈ Ξ` admits a global forward ODE solution on `[0, ∞)` and every global forward ODE solution `δ`
starting in `Ξ` converges exponentially to some point `δ_dag ∈ syncManifold δ*`. -/
theorem exists_nhd_pointwiseExpConv_syncManifold (net : LossyKuramotoNetwork V) {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (heq : net.rhs δStar = 0)
    (hδ : δStar ∈ net.syncSet γ) :
    ∃ Ξ : Set (V → ℝ), IsOpen Ξ ∧ syncManifold δStar ⊆ Ξ ∧
      ∃ r > (0 : ℝ), {δ : V → ℝ | Metric.infDist δ (syncManifold δStar) < r} ⊆ Ξ ∧
      (∀ δ₀ ∈ Ξ, ∃ δ : ℝ → V → ℝ, ODE.IsGlobalForwardODESol net.rhs Set.univ δ₀ δ) ∧
      ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ δ : ℝ → V → ℝ, ODE.IsGlobalForwardODESol net.rhs Set.univ (δ 0) δ →
          δ 0 ∈ Ξ →
          ∃ δ_dag ∈ syncManifold δStar,
            (∀ t ≥ (0 : ℝ), ‖δ t - δ_dag‖ ≤
              K * Real.exp (-α * t) * Metric.infDist (δ 0) (syncManifold δStar)) ∧
            (∀ t ≥ (0 : ℝ), Metric.infDist (δ t) (syncManifold δStar) ≤
              K * Real.exp (-α * t) * Metric.infDist (δ 0) (syncManifold δStar)) ∧
            (∀ t ≥ (0 : ℝ), ‖δ t - δ 0‖ ≤ K * Metric.infDist (δ 0) (syncManifold δStar)) ∧
            Filter.Tendsto δ Filter.atTop (𝓝 δ_dag) ∧
            Filter.Tendsto (fun t ↦ ‖δ t - δ_dag‖) Filter.atTop (𝓝 0) := by
  classical
  obtain ⟨ℓ, hℓ_one, hinv, hhurw⟩ := net.exists_splitting_isHurwitzStable hγ hδ
  have hmain := ODE.exists_nhd_pointwiseExpConv_of_shiftInvariant_isHurwitzStable
    (v₀ := fun _ : V ↦ (1 : ℝ)) heq net.rhs_add_smul_one hℓ_one
    (net.hasFDerivAt_rhs δStar) (net.exists_lipschitzOnWith_rhs δStar) hinv hhurw
  simpa only [syncManifold_eq_smul_set δStar] using hmain

/-- Finite-horizon Lyapunov set stability of `syncManifold δ*`: if `δ*` is an equilibrium of
`net.rhs` in `net.syncSet γ` with `γ < π / 2 - net.maxPhaseShift`, then `syncManifold δ*` satisfies
`ODE.IsLyapunovStableSet net.rhs (syncManifold δStar)`. -/
theorem isLyapunovStableSet_syncManifold (net : LossyKuramotoNetwork V) {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (heq : net.rhs δStar = 0)
    (hδ : δStar ∈ net.syncSet γ) :
    ODE.IsLyapunovStableSet net.rhs (syncManifold δStar) := by
  classical
  obtain ⟨ℓ, hℓ_one, hinv, hhurw⟩ := net.exists_splitting_isHurwitzStable hγ hδ
  have hmain := ODE.isLyapunovStableSet_of_shiftInvariant_isHurwitzStable
    (v₀ := fun _ : V ↦ (1 : ℝ)) heq net.rhs_add_smul_one hℓ_one
    (net.hasFDerivAt_rhs δStar) hinv hhurw
  simpa only [syncManifold_eq_smul_set δStar] using hmain

/-- Local asymptotic stability of `syncManifold δ*`: if `δ*` is an equilibrium of `net.rhs` in
`net.syncSet γ` with `γ < π / 2 - net.maxPhaseShift`, then `syncManifold δ*` is locally
asymptotically stable. -/
theorem isLocallyAsymptoticallyStableSet_syncManifold (net : LossyKuramotoNetwork V) {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (heq : net.rhs δStar = 0)
    (hδ : δStar ∈ net.syncSet γ) :
    ODE.IsLocallyAsymptoticallyStableSet net.rhs (syncManifold δStar) := by
  classical
  obtain ⟨ℓ, hℓ_one, hinv, hhurw⟩ := net.exists_splitting_isHurwitzStable hγ hδ
  have hmain := ODE.isLocallyAsymptoticallyStableSet_of_shiftInvariant_isHurwitzStable
    (v₀ := fun _ : V ↦ (1 : ℝ)) heq net.rhs_add_smul_one hℓ_one
    (net.hasFDerivAt_rhs δStar) (net.exists_lipschitzOnWith_rhs δStar) hinv hhurw
  simpa only [syncManifold_eq_smul_set δStar] using hmain

/-- Local pointwise attraction to `syncManifold δ*`: if `δ*` is an equilibrium of `net.rhs` in
`net.syncSet γ` with `γ < π / 2 - net.maxPhaseShift`, then `syncManifold δ*` has local pointwise
attraction. -/
theorem hasLocalPointwiseAttractionToSet_syncManifold (net : LossyKuramotoNetwork V) {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (heq : net.rhs δStar = 0)
    (hδ : δStar ∈ net.syncSet γ) :
    ODE.HasLocalPointwiseAttractionToSet net.rhs (syncManifold δStar) := by
  classical
  obtain ⟨ℓ, hℓ_one, hinv, hhurw⟩ := net.exists_splitting_isHurwitzStable hγ hδ
  have hmain := ODE.hasLocalPointwiseAttractionToSet_of_shiftInvariant_isHurwitzStable
    (v₀ := fun _ : V ↦ (1 : ℝ)) heq net.rhs_add_smul_one hℓ_one
    (net.hasFDerivAt_rhs δStar) (net.exists_lipschitzOnWith_rhs δStar) hinv hhurw
  simpa only [syncManifold_eq_smul_set δStar] using hmain

/-- Frequency synchronization and asymptotic convergence (`Theorem 1`): if `δ*` is an equilibrium of
`net.rhs` satisfying `δ* ∈ net.syncSet γ` for some `γ < π / 2 - net.maxPhaseShift`, then
`syncManifold δ*` is locally asymptotically stable, and there exists an open neighborhood `Ξ` of
`syncManifold δ*` such that every initial state `δ₀ ∈ Ξ` admits a global forward ODE solution on
`[0, ∞)` and every global forward ODE solution `δ` starting in `Ξ` converges to some equilibrium
`δ_dag ∈ syncManifold δ*` in both the infinity norm on `V → ℝ` and the Euclidean 2-norm on
`EuclideanSpace ℝ V`, with `net.rhs (δ t) → 0`. -/
theorem thrmfreq_frequency_synchronization (net : LossyKuramotoNetwork V) {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (heq : net.rhs δStar = 0)
    (hδ : δStar ∈ net.syncSet γ) :
    ODE.IsLocallyAsymptoticallyStableSet net.rhs (syncManifold δStar) ∧
      ∃ Ξ : Set (V → ℝ), IsOpen Ξ ∧ syncManifold δStar ⊆ Ξ ∧
        (∀ δ₀ ∈ Ξ, ∃ δ : ℝ → V → ℝ, ODE.IsGlobalForwardODESol net.rhs Set.univ δ₀ δ) ∧
        ∀ δ : ℝ → V → ℝ, ODE.IsGlobalForwardODESol net.rhs Set.univ (δ 0) δ →
          δ 0 ∈ Ξ →
          ∃ δ_dag ∈ syncManifold δStar,
            Filter.Tendsto δ Filter.atTop (𝓝 δ_dag) ∧
            Filter.Tendsto (fun t ↦ ‖δ t - δ_dag‖) Filter.atTop (𝓝 0) ∧
            Filter.Tendsto (fun t ↦ ‖(EuclideanSpace.equiv V ℝ).symm (δ t - δ_dag)‖)
              Filter.atTop (𝓝 0) ∧
            Filter.Tendsto (fun t ↦ net.rhs (δ t)) Filter.atTop (𝓝 0) := by
  classical
  refine ⟨net.isLocallyAsymptoticallyStableSet_syncManifold hγ heq hδ, ?_⟩
  obtain ⟨Ξ, hΞ_open, hMΞ, _, _, _, hexist, _, _, _, _, hconv⟩ :=
    net.exists_nhd_pointwiseExpConv_syncManifold hγ heq hδ
  refine ⟨Ξ, hΞ_open, hMΞ, hexist, fun δ hδ_glob hδ0 ↦ ?_⟩
  obtain ⟨δ_dag, hδ_dag_mem, _, _, _, hlim, hnorm⟩ := hconv δ hδ_glob hδ0
  have heucl : Filter.Tendsto (fun t ↦ ‖(EuclideanSpace.equiv V ℝ).symm (δ t - δ_dag)‖)
      Filter.atTop (𝓝 0) := by
    have hsub : Filter.Tendsto (fun t ↦ δ t - δ_dag) Filter.atTop (𝓝 0) := by
      simpa only [sub_self] using hlim.sub_const δ_dag
    have hmap := ((EuclideanSpace.equiv V ℝ).symm.continuous.tendsto 0).comp hsub
    simpa only [Function.comp_def, map_zero, norm_zero] using hmap.norm
  have hrhs_cont : ContinuousAt net.rhs δ_dag := (net.hasFDerivAt_rhs δ_dag).continuousAt
  have hrhs0 : net.rhs δ_dag = 0 := net.rhs_eq_zero_of_mem_syncManifold heq hδ_dag_mem
  have hrhs_lim : Filter.Tendsto (fun t ↦ net.rhs (δ t)) Filter.atTop (𝓝 0) := by
    rw [← hrhs0]
    exact hrhs_cont.tendsto.comp hlim
  exact ⟨δ_dag, hδ_dag_mem, hlim, hnorm, heucl, hrhs_lim⟩

private lemma exists_euclidean_splitting_isHurwitzStable [DecidableEq V]
    (net : LossyKuramotoNetwork V) {γ : ℝ} {δStar : V → ℝ}
    (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (hδ : δStar ∈ net.syncSet γ) :
    let e := EuclideanSpace.equiv V ℝ
    let A :=
      (-(Matrix.diagonal net.gain *
        net.jacobianLaplacian δStar)).mulVecLin.toContinuousLinearMap
    let A_E : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
      (e.symm : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V).comp
        (A.comp (e : EuclideanSpace ℝ V →L[ℝ] (V → ℝ)))
    ∃ ℓ_E : EuclideanSpace ℝ V →L[ℝ] ℝ,
      ℓ_E (e.symm (fun _ ↦ 1)) = 1 ∧
      HasFDerivAt net.euclideanRhs A_E (e.symm δStar) ∧
      ∃ hinv_E : ∀ w ∈ LinearMap.ker (ℓ_E : EuclideanSpace ℝ V →ₗ[ℝ] ℝ),
        A_E w ∈ LinearMap.ker (ℓ_E : EuclideanSpace ℝ V →ₗ[ℝ] ℝ),
        (A_E.restrict hinv_E).IsHurwitzStable := by
  intro e A A_E
  obtain ⟨ℓ, hℓ_one, hinv, hhurw⟩ := net.exists_splitting_isHurwitzStable hγ hδ
  let ℓ_E : EuclideanSpace ℝ V →L[ℝ] ℝ := ℓ.comp (e : EuclideanSpace ℝ V →L[ℝ] (V → ℝ))
  have hℓE_one : ℓ_E (e.symm (fun _ ↦ 1)) = 1 := by
    change ℓ (e (e.symm (fun _ ↦ 1))) = 1
    rw [ContinuousLinearEquiv.apply_symm_apply, hℓ_one]
  have hfderiv_E : HasFDerivAt net.euclideanRhs A_E (e.symm δStar) := by
    have h1 := (e : EuclideanSpace ℝ V →L[ℝ] (V → ℝ)).hasFDerivAt (x := e.symm δStar)
    have h2 : HasFDerivAt net.rhs A (e (e.symm δStar)) := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact net.hasFDerivAt_rhs δStar
    have h3 := (e.symm : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V).hasFDerivAt.comp
      (e.symm δStar) (h2.comp (e.symm δStar) h1)
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ net.euclideanRhs_def x)
  have hinv_E : ∀ w ∈ LinearMap.ker (ℓ_E : EuclideanSpace ℝ V →ₗ[ℝ] ℝ),
      A_E w ∈ LinearMap.ker (ℓ_E : EuclideanSpace ℝ V →ₗ[ℝ] ℝ) := by
    intro w hw
    change ℓ (e (e.symm (A (e w)))) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hinv (e w) hw
  let W_E := LinearMap.ker (ℓ_E : EuclideanSpace ℝ V →ₗ[ℝ] ℝ)
  let W := LinearMap.ker (ℓ : (V → ℝ) →ₗ[ℝ] ℝ)
  have hmem_inv : ∀ u : W, e.symm u.1 ∈ W_E := fun u ↦ by
    change ℓ (e (e.symm u.1)) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact u.2
  let eqvW : W_E ≃L[ℝ] W :=
    { toFun := fun w ↦ ⟨e w.1, w.2⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add e w₁.1 w₂.1)
      map_smul' := fun r w ↦ Subtype.ext (map_smul e r w.1)
      invFun := fun u ↦ ⟨e.symm u.1, hmem_inv u⟩
      left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
      right_inv := fun u ↦ Subtype.ext (e.apply_symm_apply u.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk fun w ↦ w.2
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem_inv }
  have hconj :
      ((eqvW : W_E →L[ℝ] W).comp
        ((A_E.restrict hinv_E).comp (eqvW.symm : W →L[ℝ] W_E)) : W →L[ℝ] W) =
        A.restrict hinv := by
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    change e (e.symm (A (e (e.symm u.1)))) = A u.1
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hhurw_E : (A_E.restrict hinv_E).IsHurwitzStable := by
    rw [ContinuousLinearMap.isHurwitzStable_iff]
    have hcp := ContinuousLinearMap.charpoly_conj eqvW (A_E.restrict hinv_E)
    rw [hconj] at hcp
    rw [← hcp]
    exact ContinuousLinearMap.isHurwitzStable_iff.mp hhurw
  exact ⟨ℓ_E, hℓE_one, hfderiv_E, hinv_E, hhurw_E⟩

/-- Local asymptotic stability of `euclideanSyncManifold δ*` in `EuclideanSpace ℝ V` (equipped with
the Euclidean 2-norm). -/
theorem isLocallyAsymptoticallyStableSet_euclideanSyncManifold (net : LossyKuramotoNetwork V)
    {γ : ℝ} {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift)
    (heq : net.rhs δStar = 0) (hδ : δStar ∈ net.syncSet γ) :
    ODE.IsLocallyAsymptoticallyStableSet net.euclideanRhs (euclideanSyncManifold δStar) := by
  classical
  let e := EuclideanSpace.equiv V ℝ
  obtain ⟨ℓ_E, hℓE_one, hfderiv_E, hinv_E, hhurw_E⟩ :=
    net.exists_euclidean_splitting_isHurwitzStable hγ hδ
  have hf0 : net.euclideanRhs (e.symm δStar) = 0 := by
    rw [net.euclideanRhs_def, ContinuousLinearEquiv.apply_symm_apply, heq, map_zero]
  have hshift : ∀ (x : EuclideanSpace ℝ V) (c : ℝ),
      net.euclideanRhs (x + c • e.symm (fun _ ↦ 1)) = net.euclideanRhs x := by
    intro x c
    rw [net.euclideanRhs_def, net.euclideanRhs_def, map_add, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, net.rhs_add_smul_one]
  have hmain := ODE.isLocallyAsymptoticallyStableSet_of_shiftInvariant_isHurwitzStable
    hf0 hshift hℓE_one hfderiv_E (net.exists_lipschitzOnWith_euclideanRhs (e.symm δStar))
    hinv_E hhurw_E
  rw [euclideanSyncManifold_def]
  exact hmain

/-- Local pointwise attraction to `euclideanSyncManifold δ*` in `EuclideanSpace ℝ V` (equipped with
the Euclidean 2-norm). -/
theorem hasLocalPointwiseAttractionToSet_euclideanSyncManifold (net : LossyKuramotoNetwork V)
    {γ : ℝ} {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift)
    (heq : net.rhs δStar = 0) (hδ : δStar ∈ net.syncSet γ) :
    ODE.HasLocalPointwiseAttractionToSet net.euclideanRhs (euclideanSyncManifold δStar) := by
  classical
  let e := EuclideanSpace.equiv V ℝ
  obtain ⟨ℓ_E, hℓE_one, hfderiv_E, hinv_E, hhurw_E⟩ :=
    net.exists_euclidean_splitting_isHurwitzStable hγ hδ
  have hf0 : net.euclideanRhs (e.symm δStar) = 0 := by
    rw [net.euclideanRhs_def, ContinuousLinearEquiv.apply_symm_apply, heq, map_zero]
  have hshift : ∀ (x : EuclideanSpace ℝ V) (c : ℝ),
      net.euclideanRhs (x + c • e.symm (fun _ ↦ 1)) = net.euclideanRhs x := by
    intro x c
    rw [net.euclideanRhs_def, net.euclideanRhs_def, map_add, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, net.rhs_add_smul_one]
  have hmain := ODE.hasLocalPointwiseAttractionToSet_of_shiftInvariant_isHurwitzStable
    hf0 hshift hℓE_one hfderiv_E (net.exists_lipschitzOnWith_euclideanRhs (e.symm δStar))
    hinv_E hhurw_E
  rw [euclideanSyncManifold_def]
  exact hmain

/-- Lyapunov stability of every individual equilibrium on `syncManifold δ*`: if `δ*` is an
equilibrium of `net.rhs` in `net.syncSet γ` with `γ < π / 2 - net.maxPhaseShift`, then every
`δ' ∈ syncManifold δ*` satisfies canonical `ODE.IsLyapunovStable net.rhs δ'`. -/
theorem lyapunovStable_of_mem_syncManifold (net : LossyKuramotoNetwork V) {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (heq : net.rhs δStar = 0)
    (hδ : δStar ∈ net.syncSet γ) {δ' : V → ℝ} (hδ' : δ' ∈ syncManifold δStar) :
    ODE.IsLyapunovStable net.rhs δ' := by
  classical
  obtain ⟨ℓ, hℓ_one, hinv, hhurw⟩ := net.exists_splitting_isHurwitzStable hγ hδ
  have hmem : δ' ∈ {x : V → ℝ | ∃ c : ℝ, x = δStar + c • (fun _ ↦ (1 : ℝ))} := by
    rwa [syncManifold_eq_smul_set]
  exact ODE.lyapunovStable_point_of_shiftInvariant_isHurwitzStable
    (v₀ := fun _ : V ↦ (1 : ℝ)) heq net.rhs_add_smul_one hℓ_one
    (net.hasFDerivAt_rhs δStar) hinv hhurw hmem

/-! ### Uniqueness of equilibrium phase differences -/

private lemma continuous_jacobianWeightMatrix_comp_seg (net : LossyKuramotoNetwork V)
    (δ₁ δ₂ : V → ℝ) (i j : V) :
    Continuous (fun s : ℝ ↦ net.jacobianWeightMatrix ((1 - s) • δ₁ + s • δ₂) i j) := by
  by_cases hij : net.graph.Adj i j
  · have heq : (fun s : ℝ ↦ net.jacobianWeightMatrix ((1 - s) • δ₁ + s • δ₂) i j) =
        fun s : ℝ ↦ net.couplingAmp i j *
          Real.cos (((1 - s) * δ₁ i + s * δ₂ i) - ((1 - s) * δ₁ j + s * δ₂ j) -
            net.phaseShift i j) := by
      ext s
      rw [net.jacobianWeightMatrix_apply_of_adj _ hij]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    refine continuous_const.mul (Real.continuous_cos.comp ?_)
    have h1 : Continuous (fun s : ℝ ↦ (1 - s) * δ₁ i + s * δ₂ i) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have h2 : Continuous (fun s : ℝ ↦ (1 - s) * δ₁ j + s * δ₂ j) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    exact (h1.sub h2).sub continuous_const
  · have heq : (fun s : ℝ ↦ net.jacobianWeightMatrix ((1 - s) • δ₁ + s • δ₂) i j) =
        fun _ : ℝ ↦ (0 : ℝ) := by
      ext s
      exact net.jacobianWeightMatrix_apply_of_not_adj _ hij
    rw [heq]
    exact continuous_const

/-- Uniqueness of equilibrium phase differences across all vertex pairs: for any two equilibria
`δ₁ ∈ net.syncSet γ₁` and `δ₂ ∈ net.syncSet γ₂` with `γ₁, γ₂ < π / 2 - net.maxPhaseShift`, all
pairwise phase differences agree (`δ₁ i - δ₁ j = δ₂ i - δ₂ j` for every `i, j : V`). -/
theorem phaseDiff_eq_of_rhs_eq_zero_mem_syncSet (net : LossyKuramotoNetwork V) {γ₁ γ₂ : ℝ}
    {δ₁ δ₂ : V → ℝ} (hγ₁ : γ₁ < Real.pi / 2 - net.maxPhaseShift)
    (hγ₂ : γ₂ < Real.pi / 2 - net.maxPhaseShift) (hδ₁ : δ₁ ∈ net.syncSet γ₁)
    (hδ₂ : δ₂ ∈ net.syncSet γ₂) (heq₁ : net.rhs δ₁ = 0) (heq₂ : net.rhs δ₂ = 0) :
    ∀ i j : V, δ₁ i - δ₁ j = δ₂ i - δ₂ j := by
  classical
  let seg : ℝ → V → ℝ := fun s ↦ (1 - s) • δ₁ + s • δ₂
  have hseg0 : seg 0 = δ₁ := by simp [seg]
  have hseg1 : seg 1 = δ₂ := by simp [seg]
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ net.syncSet (max γ₁ γ₂) := by
    intro s hs
    rw [net.mem_syncSet_iff]
    intro i j hij
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hdiff : seg s i - seg s j = (1 - s) * (δ₁ i - δ₁ j) + s * (δ₂ i - δ₂ j) := by
      simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    calc |(1 - s) * (δ₁ i - δ₁ j) + s * (δ₂ i - δ₂ j)|
        ≤ |(1 - s) * (δ₁ i - δ₁ j)| + |s * (δ₂ i - δ₂ j)| := abs_add_le _ _
      _ = (1 - s) * |δ₁ i - δ₁ j| + s * |δ₂ i - δ₂ j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs1, abs_of_nonneg hs0]
      _ ≤ (1 - s) * γ₁ + s * γ₂ := by
          gcongr
          · exact (net.mem_syncSet_iff.mp hδ₁) i j hij
          · exact (net.mem_syncSet_iff.mp hδ₂) i j hij
      _ ≤ (1 - s) * max γ₁ γ₂ + s * max γ₁ γ₂ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max γ₁ γ₂ := by ring
  have hγ_lt : max γ₁ γ₂ < Real.pi / 2 - net.maxPhaseShift := max_lt hγ₁ hγ₂
  have hseg_deriv : ∀ s : ℝ, HasDerivAt seg (δ₂ - δ₁) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • δ₁) ((-1 : ℝ) • δ₁) s := by
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
      exact hd.smul_const δ₁
    have h2 : HasDerivAt (fun t : ℝ ↦ t • δ₂) ((1 : ℝ) • δ₂) s :=
      (hasDerivAt_id s).smul_const δ₂
    refine (h1.fun_add h2).congr_deriv ?_
    ext i
    simp
    ring
  let W : Matrix V V ℝ :=
    Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1, net.jacobianWeightMatrix (seg s) i j
  have hW_nn : W.IsNonnegWeightMatrix := by
    intro i j
    by_cases hij : net.graph.Adj i j
    · refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
      exact (net.jacobianWeightMatrix_pos_of_adj hγ_lt (hseg_mem s hs) hij).le
    · have hzero : ∀ s, net.jacobianWeightMatrix (seg s) i j = 0 := fun s ↦
        net.jacobianWeightMatrix_apply_of_not_adj _ hij
      simp [W, hzero]
  have hW_pos : ∀ {i j : V}, net.graph.Adj i j → 0 < W i j := by
    intro i j hij
    have hcont := net.continuous_jacobianWeightMatrix_comp_seg δ₁ δ₂ i j
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont.intervalIntegrable 0 1) (fun s hs ↦ ?_) zero_lt_one
    exact net.jacobianWeightMatrix_pos_of_adj hγ_lt (hseg_mem s (Set.Ioo_subset_Icc_self hs)) hij
  have hW_sc : W.IsStronglyConnected := by
    intro i j
    obtain ⟨w⟩ := net.connected i j
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons hadj _ ih => exact Relation.ReflTransGen.head (hW_pos hadj) ih
  have haux_zero : ∀ δ : V → ℝ, net.rhs δ = 0 → ∀ i : V, net.auxField δ i = 0 := by
    intro δ hδ0 i
    have hi : -net.gain i * net.auxField δ i = 0 := by
      rw [← net.rhs_eq_neg_gain_mul_auxField, hδ0, Pi.zero_apply]
    have hg : -net.gain i ≠ 0 := neg_ne_zero.mpr (net.gain_pos i).ne'
    exact (mul_eq_zero.mp hi).resolve_left hg
  have hmul : W.outLaplacian *ᵥ (δ₂ - δ₁) = 0 := by
    ext i
    have hg_deriv : ∀ s : ℝ,
        HasDerivAt (fun t : ℝ ↦ net.auxField (seg t) i)
          ((net.jacobianLaplacian (seg s) *ᵥ (δ₂ - δ₁)) i) s := by
      intro s
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp
        (seg s) (net.hasFDerivAt_auxField (seg s))
      have hd := hproj.comp_hasDerivAt s (hseg_deriv s)
      simpa only [Function.comp_def, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply] using hd
    have hterm_cont : ∀ j : V,
        Continuous (fun s : ℝ ↦
          net.jacobianWeightMatrix (seg s) i j * ((δ₂ - δ₁) i - (δ₂ - δ₁) j)) := fun j ↦
      (net.continuous_jacobianWeightMatrix_comp_seg δ₁ δ₂ i j).mul continuous_const
    have hterm_int : ∀ j : V,
        IntervalIntegrable
          (fun s : ℝ ↦ net.jacobianWeightMatrix (seg s) i j * ((δ₂ - δ₁) i - (δ₂ - δ₁) j))
          MeasureTheory.volume 0 1 := fun j ↦ (hterm_cont j).intervalIntegrable 0 1
    have hsum_eq :
        (fun s : ℝ ↦ (net.jacobianLaplacian (seg s) *ᵥ (δ₂ - δ₁)) i) =
          fun s : ℝ ↦ ∑ j : V,
            net.jacobianWeightMatrix (seg s) i j * ((δ₂ - δ₁) i - (δ₂ - δ₁) j) := by
      ext s
      rw [net.jacobianLaplacian_eq_outLaplacian, Matrix.outLaplacian_mulVec_apply]
    have hf_eq :
        (fun s ↦ ∑ j : V,
          net.jacobianWeightMatrix (seg s) i j * ((δ₂ - δ₁) i - (δ₂ - δ₁) j)) =
          ∑ j : V, fun s ↦
            net.jacobianWeightMatrix (seg s) i j * ((δ₂ - δ₁) i - (δ₂ - δ₁) j) := by
      ext s
      simp
    have hg'_int :
        IntervalIntegrable (fun s : ℝ ↦ (net.jacobianLaplacian (seg s) *ᵥ (δ₂ - δ₁)) i)
          MeasureTheory.volume 0 1 := by
      rw [hsum_eq, hf_eq]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hterm_int j
    have hftc :
        ∫ s in (0 : ℝ)..1, (net.jacobianLaplacian (seg s) *ᵥ (δ₂ - δ₁)) i =
          net.auxField (seg 1) i - net.auxField (seg 0) i :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) hg'_int
    have hint_eq0 : ∫ s in (0 : ℝ)..1, (net.jacobianLaplacian (seg s) *ᵥ (δ₂ - δ₁)) i = 0 := by
      rw [hftc, hseg1, hseg0, haux_zero δ₂ heq₂ i, haux_zero δ₁ heq₁ i, sub_zero]
    rw [Matrix.outLaplacian_mulVec_apply, Pi.zero_apply, ← hint_eq0, hsum_eq,
      intervalIntegral.integral_finsetSum (fun j _ ↦ hterm_int j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (intervalIntegral.integral_mul_const ((δ₂ - δ₁) i - (δ₂ - δ₁) j)
      (fun s : ℝ ↦ net.jacobianWeightMatrix (seg s) i j)).symm
  have hall := (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hW_nn hW_sc).mp hmul
  intro i j
  have hij := hall i j
  simp only [Pi.sub_apply] at hij
  linarith

/-- Oriented incidence edge-difference uniqueness (`Proposition 1`): for any edge orientation
`ori : net.graph.EdgeOrientation` and any two equilibria `δ₁ ∈ net.syncSet γ₁` and
`δ₂ ∈ net.syncSet γ₂` with `γ₁, γ₂ < π / 2 - net.maxPhaseShift`, the oriented edge-difference
vectors coincide (`(incMatrix ori)ᵀ *ᵥ δ₁ = (incMatrix ori)ᵀ *ᵥ δ₂`). -/
theorem incMatrix_transpose_mulVec_eq_of_rhs_eq_zero_mem_syncSet [DecidableEq V]
    (net : LossyKuramotoNetwork V) (ori : net.graph.EdgeOrientation) {γ₁ γ₂ : ℝ}
    {δ₁ δ₂ : V → ℝ} (hγ₁ : γ₁ < Real.pi / 2 - net.maxPhaseShift)
    (hγ₂ : γ₂ < Real.pi / 2 - net.maxPhaseShift) (hδ₁ : δ₁ ∈ net.syncSet γ₁)
    (hδ₂ : δ₂ ∈ net.syncSet γ₂) (heq₁ : net.rhs δ₁ = 0) (heq₂ : net.rhs δ₂ = 0) :
    (incMatrix ori).transpose *ᵥ δ₁ = (incMatrix ori).transpose *ᵥ δ₂ := by
  ext e
  rw [incMatrix_transpose_mulVec_apply, incMatrix_transpose_mulVec_apply]
  exact net.phaseDiff_eq_of_rhs_eq_zero_mem_syncSet hγ₁ hγ₂ hδ₁ hδ₂ heq₁ heq₂
    (ori.src e) (ori.dst e)

/-- Any two equilibria in `net.syncSet γ₁` and `net.syncSet γ₂` (with
`γ₁, γ₂ < π / 2 - net.maxPhaseShift`) generate the same synchronization manifold. -/
theorem mem_syncManifold_of_rhs_eq_zero_mem_syncSet (net : LossyKuramotoNetwork V) {γ₁ γ₂ : ℝ}
    {δ₁ δ₂ : V → ℝ} (hγ₁ : γ₁ < Real.pi / 2 - net.maxPhaseShift)
    (hγ₂ : γ₂ < Real.pi / 2 - net.maxPhaseShift) (hδ₁ : δ₁ ∈ net.syncSet γ₁)
    (hδ₂ : δ₂ ∈ net.syncSet γ₂) (heq₁ : net.rhs δ₁ = 0) (heq₂ : net.rhs δ₂ = 0) :
    δ₂ ∈ syncManifold δ₁ := by
  obtain ⟨i₀⟩ := net.connected.nonempty
  rw [mem_syncManifold_iff]
  refine ⟨δ₂ i₀ - δ₁ i₀, funext fun i ↦ ?_⟩
  have h := net.phaseDiff_eq_of_rhs_eq_zero_mem_syncSet hγ₁ hγ₂ hδ₁ hδ₂ heq₁ heq₂ i i₀
  simp only [Pi.add_apply]
  linarith

end LossyKuramotoNetwork

end Papers.arxiv_2212_09634
