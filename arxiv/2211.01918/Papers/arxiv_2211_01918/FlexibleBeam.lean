module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2211_01918.BeamEigenfreq
public import Papers.arxiv_2211_01918.TrajectoryPrecompactness
public import Papers.arxiv_2211_01918.TruncatedConvergence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Flexible Beam Dynamic Observer Stability and Non-Resonance Criteria

This module establishes global asymptotic stability of the infinite-dimensional Luenberger observer
error dynamics for the Euler–Bernoulli flexible beam with an attached spring-supported rigid body,
uniform exponential convergence of its $N$-mode Galerkin truncations, and exact nodal/non-resonance
criteria at the attachment coordinate $l_0 \in (0, l)$ under standard Lean axioms:

1. **Uniqueness of the characteristic root enumeration and trajectory precompactness**:
   `beamEigenfreq p` has range equal to `beamRootSet p` (`range_beamEigenfreq`), so any strictly
   increasing sequence enumerating `beamRootSet p` coincides with `beamEigenfreq p`
   (`eq_beamEigenfreq_of_strictMono_range`). Because `beamEigenfreq p` satisfies inverse-square
   summability unconditionally (`hasSummableInvFreqSq_beamEigenfreq`), every forward orbit of the
   beam observer error semigroup has compact closure (`isCompact_closure_beamErrorSemigroup_orbit`).
2. **Invariance on $\ker C$, Theorem 2, and plant–observer convergence**:
   restricting the beam error dynamics to $\ker C$ reduces to the unperturbed Hamiltonian group
   $\exp(t A) e_0$ whose sensor outputs expand into trigonometric series (`\eqref{err_sol1}`,
   `outputOperator_beamHamiltonianSemigroup_apply`). Trigonometric $L^2[0, \tau]$ linear
   independence yields `HasTrivialInvariantSubspaceInKerC (beamEigenfreq p) c hc ↔
   HasNonzeroModalOutput c` (`hasTrivialInvariantSubspaceInKerC_beamEigenfreq_iff`), proving
   **Theorem 2** (`isAsymptoticallyStableZero_beamErrorSemigroup`), full-state plant–observer norm
   convergence (`tendsto_beam_plant_sub_observer_zero`), and uniform exponential decay of every
   $N$-mode truncated error system (`exists_exponential_decay_beam_truncatedErrorTraj`).
3. **Nodal mode characterization and rational vs. irrational attachment ratios**:
   any nonzero eigenfunction vanishing at $l_0$ is a pure sinusoidal mode $A \sin(\mu x)$ with
   $\sin(\mu l_0) = \sin(\mu l) = \sin(\mu(l - l_0)) = 0$
   (`eigenfunction_eq_sin_of_l0_eq_zero`, `sin_beamMu_eq_zero_of_eigenfunction_l0_eq_zero`). When
   $l_0 / l$ is irrational (`nonresonant_of_irrational_ratio`, witnessed concretely by
   `nonresonantBeamParams` with $l = 1.875$ and $l_0 = \sqrt{2}$), every eigenspace is
   one-dimensional and `beamEigenmode p j p.l0 ≠ 0` for all $j \in \mathbb{N}$. For the rational
   simulation benchmark `benchmarkBeamParams` ($l = 1.875$, $l_0 = 1.378$), coprimality of $1378$
   and $1875$ forces any nodal wavenumber to satisfy $\mu \ge 1000 \pi$, ensuring
   `beamEigenmode benchmarkBeamParams j benchmarkBeamParams.l0 ≠ 0` whenever $\mu_j < 1000 \pi$
   (`beamEigenmode_benchmarkBeamParams_l0_ne_zero_of_mu_lt`), and in particular for all $j \le 935$
   including the simulated $N = 6, 16, 40$ truncations.

## Main declarations

* `Papers.arxiv_2211_01918.range_beamEigenfreq`,
  `Papers.arxiv_2211_01918.eq_beamEigenfreq_of_strictMono_range`: canonical characterization of
  `beamEigenfreq p` as the unique strictly increasing enumeration of `beamRootSet p`.
* `Papers.arxiv_2211_01918.hasSummableInvFreqSq_beamEigenfreq`,
  `Papers.arxiv_2211_01918.isCompact_closure_beamErrorSemigroup_orbit`,
  `Papers.arxiv_2211_01918.hasTrivialInvariantSubspaceInKerC_beamEigenfreq`,
  `Papers.arxiv_2211_01918.hasTrivialInvariantSubspaceInKerC_beamEigenfreq_iff`: unconditional
  resolvent compactness, orbit precompactness, and triviality of $\exp(t A)$-invariant subsets in
  $\ker C$ for the flexible beam.
* `Papers.arxiv_2211_01918.isAsymptoticallyStableZero_beamErrorSemigroup`,
  `Papers.arxiv_2211_01918.isAsymptoticallyStableZero_beamErrorSemigroup_of_eq_beamEigenfreq`,
  `Papers.arxiv_2211_01918.isAsymptoticallyStableZero_beamErrorSemigroup_of_strictMono_range`,
  `Papers.arxiv_2211_01918.tendsto_beam_plant_sub_observer_zero`: **Theorem 2** (global
  asymptotic stability of the flexible-beam observer error semigroup) and plant–observer norm
  convergence.
* `Papers.arxiv_2211_01918.exists_exponential_decay_beam_truncatedErrorTraj`,
  `Papers.arxiv_2211_01918.beamSimulationInitialState`,
  `Papers.arxiv_2211_01918.simulationSensorLocations_mem_Ioo_benchmarkBeamParams`: $N$-mode
  exponential convergence and simulation benchmark geometry.
* `Papers.arxiv_2211_01918.sin_beamMu_eq_zero_of_eigenfunction_l0_eq_zero`,
  `Papers.arxiv_2211_01918.eigenfunction_eq_sin_of_l0_eq_zero`,
  `Papers.arxiv_2211_01918.nonresonant_of_irrational_ratio`,
  `Papers.arxiv_2211_01918.beamEigenmode_benchmarkBeamParams_l0_ne_zero_of_mu_lt`,
  `Papers.arxiv_2211_01918.nonresonantBeamParams`,
  `Papers.arxiv_2211_01918.irrational_nonresonantBeamParams_ratio`,
  `Papers.arxiv_2211_01918.beamEigenmode_nonresonantBeamParams_l0_ne_zero`: exact nodal mode
  characterization and rational/irrational non-vanishing theorems at $l_0$.

## Source correspondence

* `root.tex`, Section VI (`\label{sec_beam}`, lines 489–529):
  Theorem 2 (lines 491–495) and its proof via `\eqref{err}`–`\eqref{err_sol1}` and Lemma 3
  (lines 497–528).
* `root.tex`, Section VII (`\label{sec_simulations}`, lines
  530–572): $N$-mode truncated error convergence, mechanical benchmark parameters ($l = 1.875$,
  $l_0 = 1.378$, line 540), piezoelectric sensor array, and initial error state.

## Formalization Notes

None specific to Theorem 2 or Section VII (using the repaired characteristic determinant
`beamCharDet` from `BeamSpectralCore`).
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2211_01918

/-! ### 1. Uniqueness of Increasing Characteristic Root Enumerations -/

/-- Any two strictly increasing sequences `ℕ → ℝ` with identical range are equal. -/
private lemma eq_of_strictMono_range_eq {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hr : Set.range f = Set.range g) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨k, hk⟩ : f n ∈ Set.range g := hr ▸ ⟨n, rfl⟩
    obtain ⟨m, hm⟩ : g n ∈ Set.range f := hr.symm ▸ ⟨n, rfl⟩
    rcases lt_trichotomy k n with hkn | rfl | hnk
    · have hgk : g k = f k := (ih k hkn).symm
      linarith [hf hkn, hk, hgk]
    · exact hk.symm
    · rcases lt_trichotomy m n with hmn | rfl | hnm
      · have hfm : f m = g m := ih m hmn
        linarith [hg hmn, hm, hfm]
      · exact hm
      · linarith [hf hnm, hg hnk, hk, hm]

/-- The range of `beamEigenfreq p` is the exact set `beamRootSet p` of positive roots of
`beamCharDet p`. -/
theorem range_beamEigenfreq (p : BeamParams) :
    Set.range (beamEigenfreq p) = beamRootSet p := by
  ext ω
  constructor
  · rintro ⟨j, rfl⟩
    exact beamEigenfreq_mem_beamRootSet p j
  · rintro ⟨hω, hdet⟩
    exact exists_beamEigenfreq_eq_of_beamCharDet_eq_zero p hω hdet

/-- Any strictly increasing sequence `ω : ℕ → ℝ` enumerating `beamRootSet p` is equal to
`beamEigenfreq p`. -/
theorem eq_beamEigenfreq_of_strictMono_range (p : BeamParams) {ω : ℕ → ℝ}
    (hω_strict : StrictMono ω) (hω_roots : Set.range ω = beamRootSet p) :
    ω = beamEigenfreq p :=
  eq_of_strictMono_range_eq hω_strict (strictMono_beamEigenfreq p)
    (hω_roots.trans (range_beamEigenfreq p).symm)

/-! ### 2. Beam Trajectory Precompactness, Invariance in `ker C`, and Asymptotic Stability -/

/-- Inverse-square frequency summability `HasSummableInvFreqSq (beamEigenfreq p)` holds
unconditionally for any mechanical parameter bundle `p : BeamParams`. -/
theorem hasSummableInvFreqSq_beamEigenfreq (p : BeamParams) :
    HasSummableInvFreqSq (beamEigenfreq p) :=
  hasSummableInvFreqSq_iff.mpr (summable_inv_sq_beamEigenfreq p)

/-- Compactness of the beam observer error resolvent operator `errorResolventOp` at any spectral
parameter `lam > 0`. -/
theorem isCompactOperator_beamErrorResolventOp
    (p : BeamParams) {r : ℕ} (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) {lam : ℝ} (hlam : 0 < lam) :
    IsCompactOperator (errorResolventOp (beamEigenfreq p) c γ hc lam hlam) :=
  isCompactOperator_errorResolventOp (beamEigenfreq p) c γ hc
    (fun j ↦ (beamEigenfreq_pos p j).ne') (hasSummableInvFreqSq_beamEigenfreq p) hlam

/-- Precompactness of forward error trajectories for the flexible beam: for any `p : BeamParams`,
square-summable output rows `c`, nonnegative observer gains `γ`, and initial error `e₀`, the
forward orbit of `errorSemigroup (beamEigenfreq p) c hc γ hγ` has compact closure in `StateSpace`.
-/
theorem isCompact_closure_beamErrorSemigroup_orbit
    (p : BeamParams) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (hγ : ∀ s : Fin r, 0 ≤ γ s) (e₀ : StateSpace) :
    IsCompact (closure (Set.image (fun t : ℝ ↦
      (errorSemigroup (beamEigenfreq p) c hc γ hγ).realOperator t e₀) (Set.Ici 0))) :=
  isCompact_closure_errorSemigroup_orbit (beamEigenfreq p) c hc γ hγ
    (fun j ↦ (beamEigenfreq_pos p j).ne') (hasSummableInvFreqSq_beamEigenfreq p) e₀

/-- Mild-solution form of forward trajectory precompactness for the flexible-beam observer error
dynamics. -/
theorem isCompact_closure_beamErrorMildSolution_orbit
    (p : BeamParams) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (hγ : ∀ s : Fin r, 0 ≤ γ s) {e₀ : StateSpace} {e : ℝ → StateSpace}
    (he : TauCeti.Semigroups.IsMildSolution (errorOperator (beamEigenfreq p) c hc γ) e₀ e) :
    IsCompact (closure (e '' Set.Ici 0)) :=
  isCompact_closure_errorMildSolution_orbit (beamEigenfreq p) c hc γ hγ
    (fun j ↦ (beamEigenfreq_pos p j).ne') (hasSummableInvFreqSq_beamEigenfreq p) he

/-- Coordinatewise trigonometric expansion of `C exp(t A) e₀` along the unperturbed beam
Hamiltonian semigroup for `t ≥ 0` and sensor index `s : Fin r`. -/
theorem outputOperator_beamHamiltonianSemigroup_apply
    (p : BeamParams) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (e₀ : StateSpace) {t : ℝ} (ht : 0 ≤ t) (s : Fin r) :
    outputOperator c hc
      ((hamiltonianSemigroup (beamEigenfreq p)).toStronglyContinuousSemigroup.realOperator t e₀)
      s =
      ∑' j : ℕ, c s j *
        (stateXi e₀ j * Real.cos (beamEigenfreq p j * t) +
          stateEta e₀ j * Real.sin (beamEigenfreq p j * t)) := by
  rw [outputOperator_apply]
  refine tsum_congr fun j ↦ ?_
  rw [stateXi_hamiltonianSemigroup_realOperator (beamEigenfreq p) ht]

/-- Exact equivalence between triviality of `exp(t A)`-invariant subsets of `ker C` and
`HasNonzeroModalOutput c` for the flexible-beam eigenfrequencies `beamEigenfreq p`. -/
theorem hasTrivialInvariantSubspaceInKerC_beamEigenfreq_iff
    (p : BeamParams) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) :
    HasTrivialInvariantSubspaceInKerC (beamEigenfreq p) c hc ↔ HasNonzeroModalOutput c :=
  hasTrivialInvariantSubspaceInKerC_iff_nonzeroModalOutput
    (isStrictlyIncreasingPositive_beamEigenfreq p) c hc

/-- If every vibration mode has at least one nonzero sensor coefficient (`HasNonzeroModalOutput c`),
then `{0}` is the only subset of `ker C` invariant under the unperturbed beam semigroup
`exp(t A)`. -/
theorem hasTrivialInvariantSubspaceInKerC_beamEigenfreq
    (p : BeamParams) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (h4 : HasNonzeroModalOutput c) :
    HasTrivialInvariantSubspaceInKerC (beamEigenfreq p) c hc :=
  (hasTrivialInvariantSubspaceInKerC_beamEigenfreq_iff p c hc).mpr h4

/-- Vanishing of the unperturbed beam output `C exp(t A) e₀ = 0` for all `t ≥ 0` forces `e₀ = 0`
whenever `HasNonzeroModalOutput c` holds. -/
theorem eq_zero_of_beamOutput_hamiltonianSemigroup_eq_zero
    (p : BeamParams) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (h4 : HasNonzeroModalOutput c) {e₀ : StateSpace}
    (hout : ∀ t : ℝ, 0 ≤ t →
      outputOperator c hc
        ((hamiltonianSemigroup (beamEigenfreq p)).toStronglyContinuousSemigroup.realOperator t e₀) =
        0) :
    e₀ = 0 :=
  hasTrivialInvariantSubspaceInKerC_beamEigenfreq p c hc h4 e₀ hout

/-- Global asymptotic stability of the zero equilibrium of the dynamic observer error semigroup for
the flexible beam with positive characteristic roots `beamEigenfreq p`, nonvanishing modal output
rows `HasNonzeroModalOutput c`, and arbitrary positive observer gains `γ_s > 0`. -/
theorem isAsymptoticallyStableZero_beamErrorSemigroup
    (p : BeamParams) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (h4 : HasNonzeroModalOutput c) (γ : Fin r → ℝ) (hγ_pos : ∀ s : Fin r, 0 < γ s) :
    IsAsymptoticallyStableZero
      (errorSemigroup (beamEigenfreq p) c hc γ fun s ↦ (hγ_pos s).le) :=
  isAsymptoticallyStableZero_errorSemigroup (beamEigenfreq p)
    (isStrictlyIncreasingPositive_beamEigenfreq p)
    (hasSummableInvFreqSq_beamEigenfreq p) c hc h4 γ hγ_pos

/-- Global asymptotic stability of `errorSemigroup ω c hc γ` when `ω` is definitionally or
propositionally equal to `beamEigenfreq p`. -/
theorem isAsymptoticallyStableZero_beamErrorSemigroup_of_eq_beamEigenfreq
    (p : BeamParams) {ω : ℕ → ℝ} (hω_eq : ω = beamEigenfreq p) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (h4 : HasNonzeroModalOutput c) (γ : Fin r → ℝ) (hγ_pos : ∀ s : Fin r, 0 < γ s) :
    IsAsymptoticallyStableZero (errorSemigroup ω c hc γ fun s ↦ (hγ_pos s).le) := by
  subst hω_eq
  exact isAsymptoticallyStableZero_beamErrorSemigroup p c hc h4 γ hγ_pos

/-- Global asymptotic stability of `errorSemigroup ω c hc γ` for any strictly increasing sequence
`ω : ℕ → ℝ` enumerating all positive roots `beamRootSet p` of the beam characteristic equation. -/
theorem isAsymptoticallyStableZero_beamErrorSemigroup_of_strictMono_range
    (p : BeamParams) {ω : ℕ → ℝ} (hω_strict : StrictMono ω)
    (hω_roots : Set.range ω = beamRootSet p) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (h4 : HasNonzeroModalOutput c) (γ : Fin r → ℝ) (hγ_pos : ∀ s : Fin r, 0 < γ s) :
    IsAsymptoticallyStableZero (errorSemigroup ω c hc γ fun s ↦ (hγ_pos s).le) :=
  isAsymptoticallyStableZero_beamErrorSemigroup_of_eq_beamEigenfreq p
    (eq_beamEigenfreq_of_strictMono_range p hω_strict hω_roots) c hc h4 γ hγ_pos

/-- Full-state norm convergence `‖z(t) - z̄(t)‖ → 0` as `t → +∞` between any mild solution `z` of
the flexible-beam plant and any mild solution `z̄` of the Luenberger observer driven by the same
control input `u` and positive observer gains `γ_s > 0`. -/
theorem tendsto_beam_plant_sub_observer_zero
    (p : BeamParams) {k r : ℕ} {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)}
    {c : Fin r → ℕ → ℝ} {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)}
    (h4 : HasNonzeroModalOutput c) {γ : Fin r → ℝ} (hγ_pos : ∀ s : Fin r, 0 < γ s)
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {z₀ zBar₀ : StateSpace}
    {z zBar : ℝ → StateSpace}
    (hz : IsPlantMildSolution (beamEigenfreq p) b hb u z₀ z)
    (hzBar : IsObserverMildSolution (beamEigenfreq p) b hb c hc γ u
      (fun t ↦ outputOperator c hc (z t)) zBar₀ zBar) :
    Tendsto (fun t : ℝ ↦ ‖z t - zBar t‖) atTop (𝓝 0) :=
  tendsto_plant_sub_observer_zero (isStrictlyIncreasingPositive_beamEigenfreq p)
    (hasSummableInvFreqSq_beamEigenfreq p) h4 hγ_pos hz hzBar

/-- Plant–observer norm convergence for any strictly increasing enumeration `ω` of
`beamRootSet p`. -/
theorem tendsto_beam_plant_sub_observer_zero_of_strictMono_range
    (p : BeamParams) {ω : ℕ → ℝ} (hω_strict : StrictMono ω)
    (hω_roots : Set.range ω = beamRootSet p) {k r : ℕ} {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)}
    {c : Fin r → ℕ → ℝ} {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)}
    (h4 : HasNonzeroModalOutput c) {γ : Fin r → ℝ} (hγ_pos : ∀ s : Fin r, 0 < γ s)
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {z₀ zBar₀ : StateSpace}
    {z zBar : ℝ → StateSpace}
    (hz : IsPlantMildSolution ω b hb u z₀ z)
    (hzBar : IsObserverMildSolution ω b hb c hc γ u
      (fun t ↦ outputOperator c hc (z t)) zBar₀ zBar) :
    Tendsto (fun t : ℝ ↦ ‖z t - zBar t‖) atTop (𝓝 0) := by
  obtain rfl := eq_beamEigenfreq_of_strictMono_range p hω_strict hω_roots
  exact tendsto_beam_plant_sub_observer_zero p h4 hγ_pos hz hzBar

/-! ### 3. Exponential Convergence of $N$-Mode Truncated Beam Error Dynamics -/

/-- Uniform exponential decay of the $N$-mode truncated observation error dynamics for the flexible
beam: whenever each of the first `N` modes has at least one nonzero sensor coefficient and all
observer gains `γ_s` are positive, there exist `M > 0` and `α > 0` such that
`‖truncatedErrorTraj N (beamEigenfreq p) c γ e₀ t‖ ≤ M * exp(-α * t) * ‖e₀‖` for all `e₀` and
`t ≥ 0`. -/
theorem exists_exponential_decay_beam_truncatedErrorTraj
    (N : ℕ) (p : BeamParams) {r : ℕ} {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ}
    (hc_nz : ∀ j : Fin N, ∃ s : Fin r, c s j ≠ 0)
    (hγ : ∀ s : Fin r, 0 < γ s) :
    ∃ M : ℝ, 0 < M ∧ ∃ α : ℝ, 0 < α ∧
      ∀ (e₀ : TruncatedStateSpace N) (t : ℝ), 0 ≤ t →
        ‖truncatedErrorTraj N (beamEigenfreq p) c γ e₀ t‖ ≤ M * Real.exp (-α * t) * ‖e₀‖ :=
  exists_exponential_decay_truncatedErrorTraj N
    (isStrictlyIncreasingPositive_beamEigenfreq p) hc_nz hγ

/-- Specialization of `exists_exponential_decay_beam_truncatedErrorTraj` under the full-spectrum
modal observability condition `HasNonzeroModalOutput c`. -/
theorem exists_exponential_decay_beam_truncatedErrorTraj_of_nonzeroModalOutput
    (N : ℕ) (p : BeamParams) {r : ℕ} {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ}
    (h4 : HasNonzeroModalOutput c) (hγ : ∀ s : Fin r, 0 < γ s) :
    ∃ M : ℝ, 0 < M ∧ ∃ α : ℝ, 0 < α ∧
      ∀ (e₀ : TruncatedStateSpace N) (t : ℝ), 0 ≤ t →
        ‖truncatedErrorTraj N (beamEigenfreq p) c γ e₀ t‖ ≤ M * Real.exp (-α * t) * ‖e₀‖ :=
  exists_exponential_decay_truncatedErrorTraj_of_forall_nat N
    (isStrictlyIncreasingPositive_beamEigenfreq p) h4 hγ

/-- Norm convergence `‖truncatedErrorTraj N (beamEigenfreq p) c γ e₀ t‖ → 0` as `t → +∞` for the
$N$-mode truncated beam error dynamics. -/
theorem tendsto_norm_beam_truncatedErrorTraj_zero
    (N : ℕ) (p : BeamParams) {r : ℕ} {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ}
    (hc_nz : ∀ j : Fin N, ∃ s : Fin r, c s j ≠ 0)
    (hγ : ∀ s : Fin r, 0 < γ s) (e₀ : TruncatedStateSpace N) :
    Tendsto (fun t : ℝ ↦ ‖truncatedErrorTraj N (beamEigenfreq p) c γ e₀ t‖) atTop (𝓝 0) :=
  tendsto_norm_truncatedErrorTraj_zero N (isStrictlyIncreasingPositive_beamEigenfreq p) hc_nz hγ e₀

/-- Canonical infinite-dimensional simulation initial error state `e(0) = (Δ(0), δ(0))` associated
with `beamEigenfreq p`, with `0`-based modal coordinates `1 / ((j + 1) * beamEigenfreq p j)`. -/
def beamSimulationInitialState (p : BeamParams) : StateSpace :=
  simulationInitialState (beamEigenfreq p) (isStrictlyIncreasingPositive_beamEigenfreq p)

theorem beamSimulationInitialState_def (p : BeamParams) :
    beamSimulationInitialState p =
      simulationInitialState (beamEigenfreq p) (isStrictlyIncreasingPositive_beamEigenfreq p) :=
  rfl

/-- Non-degeneracy of the flexible-beam simulation initial state:
`beamSimulationInitialState p ≠ 0`. -/
theorem beamSimulationInitialState_ne_zero (p : BeamParams) :
    beamSimulationInitialState p ≠ 0 :=
  simulationInitialState_ne_zero (beamEigenfreq p) (isStrictlyIncreasingPositive_beamEigenfreq p)

/-- The flexible-beam simulation initial state `beamSimulationInitialState p` lies in the domain of
the skew-adjoint Hamiltonian generator and is nonzero. -/
theorem beamSimulationInitialState_mem_domain_and_ne_zero (p : BeamParams) :
    beamSimulationInitialState p ∈ hamiltonianDomain (beamEigenfreq p) ∧
      beamSimulationInitialState p ≠ 0 :=
  ⟨simulationInitialState_mem_hamiltonianDomain (beamEigenfreq p)
      (isStrictlyIncreasingPositive_beamEigenfreq p),
    beamSimulationInitialState_ne_zero p⟩

/-- Every positive-dimension Galerkin truncation (`N > 0`) of `beamSimulationInitialState p` is
nonzero. -/
theorem truncateState_beamSimulationInitialState_ne_zero {N : ℕ} (hN : 0 < N) (p : BeamParams) :
    truncateState N (beamSimulationInitialState p) ≠ 0 :=
  truncateState_simulationInitialState_ne_zero hN (beamEigenfreq p)
    (isStrictlyIncreasingPositive_beamEigenfreq p)

/-! ### 4. Nodal Mode Characterization at the Attachment Coordinate `l₀` -/

/-- Full sinusoidal characterization of nodal eigenfunctions: if `W` is a nonzero eigenfunction of
`IsBeamEigenfunction p ω` (`ω > 0`) that vanishes at the attachment coordinate `p.l0`, then
`sin(μ * l₀) = sin(μ * l) = sin(μ * (l - l₀)) = 0` (`μ = beamMu p ω`) and `W` coincides on
`[0, l]` with `x ↦ A * sin(μ * x)` for a nonzero amplitude `A ≠ 0`. -/
theorem eigenfunction_eq_sin_of_l0_eq_zero
    (p : BeamParams) {ω : ℝ} (hω : 0 < ω) {W : ℝ → ℝ}
    (hW : IsBeamEigenfunction p ω W) (hW_ne : ∃ x ∈ Icc 0 p.l, W x ≠ 0)
    (hWl0 : W p.l0 = 0) :
    Real.sin (beamMu p ω * p.l0) = 0 ∧
      Real.sin (beamMu p ω * p.l) = 0 ∧
      Real.sin (beamMu p ω * (p.l - p.l0)) = 0 ∧
      ∃ A : ℝ, A ≠ 0 ∧ EqOn W (fun x ↦ A * Real.sin (beamMu p ω * x)) (Icc 0 p.l) := by
  let μ := beamMu p ω
  have hμ_pos : 0 < μ := beamMu_pos p hω
  obtain ⟨A₁, B₁, A₂, B₂, heqL, heqR, hm0, hm1, hm2, hjump⟩ :=
    beamEigenfunction_representation p hω hW
  let a := μ * p.l0
  let b := μ * (p.l - p.l0)
  let S₁ := Real.sin a
  let C₁ := Real.cos a
  let SH₁ := Real.sinh a
  let CH₁ := Real.cosh a
  let S₂ := Real.sin b
  let C₂ := Real.cos b
  let SH₂ := Real.sinh b
  let CH₂ := Real.cosh b
  have hSH₁_pos : 0 < SH₁ := Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l0_pos)
  have hSH₂_pos : 0 < SH₂ := Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l_sub_l0_pos)
  have hCH₁_pos : 0 < CH₁ := Real.cosh_pos a
  have hCH₂_pos : 0 < CH₂ := Real.cosh_pos b
  have hL0 : A₁ * S₁ + B₁ * SH₁ = 0 := by
    have h1 := heqL ⟨p.l0_pos.le, le_rfl⟩
    rw [hWl0, leftBeamBasis_apply] at h1
    exact h1.symm
  have hR0 : A₂ * S₂ + B₂ * SH₂ = 0 := by
    have h1 : rightBeamBasis μ p.l A₂ B₂ p.l0 = 0 := by
      rw [← hm0, ← heqL ⟨p.l0_pos.le, le_rfl⟩, hWl0]
    simpa only [rightBeamBasis_apply, b, S₂, SH₂] using h1
  have hm2' : -A₁ * S₁ + B₁ * SH₁ = -A₂ * S₂ + B₂ * SH₂ := by
    rw [iteratedDeriv_two_leftBeamBasis, iteratedDeriv_two_rightBeamBasis] at hm2
    exact mul_left_cancel₀ (pow_ne_zero 2 hμ_pos.ne') hm2
  have hBSH : B₁ * SH₁ = B₂ * SH₂ := by linarith
  have hm1' : A₁ * C₁ + A₂ * C₂ + B₁ * CH₁ + B₂ * CH₂ = 0 := by
    rw [deriv_leftBeamBasis, deriv_rightBeamBasis] at hm1
    refine mul_left_cancel₀ hμ_pos.ne' ?_
    change μ * (A₁ * Real.cos a + A₂ * Real.cos b + B₁ * Real.cosh a + B₂ * Real.cosh b) = μ * 0
    have hm1_val : μ * (A₁ * Real.cos a + B₁ * Real.cosh a) =
        -μ * (A₂ * Real.cos b + B₂ * Real.cosh b) := hm1
    linarith [hm1_val]
  have hm3' : -A₁ * C₁ - A₂ * C₂ + B₁ * CH₁ + B₂ * CH₂ = 0 := by
    rw [hWl0, mul_zero, sub_eq_zero, iteratedDeriv_three_leftBeamBasis,
      iteratedDeriv_three_rightBeamBasis] at hjump
    have hcancel := mul_left_cancel₀ (pow_ne_zero 3 hμ_pos.ne') hjump
    change -A₁ * C₁ + B₁ * CH₁ = A₂ * C₂ - B₂ * CH₂ at hcancel
    linarith [hcancel]
  have hBCH : B₁ * CH₁ + B₂ * CH₂ = 0 := by linarith [hm1', hm3']
  have hAC : A₁ * C₁ + A₂ * C₂ = 0 := by linarith [hm1', hm3']
  have hB₁0 : B₁ = 0 := by
    have hcomb : B₁ * (CH₁ * SH₂ + SH₁ * CH₂) = 0 := by
      calc B₁ * (CH₁ * SH₂ + SH₁ * CH₂)
          = B₁ * CH₁ * SH₂ + (B₁ * SH₁) * CH₂ := by ring
        _ = B₁ * CH₁ * SH₂ + (B₂ * SH₂) * CH₂ := by rw [hBSH]
        _ = (B₁ * CH₁ + B₂ * CH₂) * SH₂ := by ring
        _ = 0 := by rw [hBCH, zero_mul]
    have hpos : 0 < CH₁ * SH₂ + SH₁ * CH₂ :=
      add_pos (mul_pos hCH₁_pos hSH₂_pos) (mul_pos hSH₁_pos hCH₂_pos)
    exact (mul_eq_zero.mp hcomb).resolve_right hpos.ne'
  have hB₂0 : B₂ = 0 := by
    rw [hB₁0, zero_mul] at hBSH
    exact (mul_eq_zero.mp hBSH.symm).resolve_right hSH₂_pos.ne'
  have hAS₁ : A₁ * S₁ = 0 := by linarith [hL0, show B₁ * SH₁ = 0 by rw [hB₁0, zero_mul]]
  have hAS₂ : A₂ * S₂ = 0 := by linarith [hR0, show B₂ * SH₂ = 0 by rw [hB₂0, zero_mul]]
  have hA_or : A₁ ≠ 0 ∨ A₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hA₁0, hA₂0⟩
    obtain ⟨x, hx, hWx⟩ := hW_ne
    rcases le_or_gt x p.l0 with hle | hgt
    · have hx0 := heqL ⟨hx.1, hle⟩
      simp only [leftBeamBasis_apply, hA₁0, hB₁0, zero_mul, add_zero] at hx0
      exact hWx hx0
    · have hx0 := heqR ⟨hgt.le, hx.2⟩
      simp only [rightBeamBasis_apply, hA₂0, hB₂0, zero_mul, add_zero] at hx0
      exact hWx hx0
  have hsc₁ : S₁ ^ 2 + C₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq a
  have hsc₂ : S₂ ^ 2 + C₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq b
  have hA₁_ne : A₁ ≠ 0 := by
    intro hA₁0
    have hA₂C₂ : A₂ * C₂ = 0 := by rw [hA₁0, zero_mul, zero_add] at hAC; exact hAC
    have hA₂0 : A₂ = 0 := by
      calc A₂ = A₂ * (S₂ ^ 2 + C₂ ^ 2) := by rw [hsc₂, mul_one]
        _ = (A₂ * S₂) * S₂ + (A₂ * C₂) * C₂ := by ring
        _ = 0 := by rw [hAS₂, hA₂C₂]; ring
    exact hA_or.elim (fun h ↦ h hA₁0) (fun h ↦ h hA₂0)
  have hA₂_ne : A₂ ≠ 0 := by
    intro hA₂0
    have hA₁C₁ : A₁ * C₁ = 0 := by rw [hA₂0, zero_mul, add_zero] at hAC; exact hAC
    have hA₁0 : A₁ = 0 := by
      calc A₁ = A₁ * (S₁ ^ 2 + C₁ ^ 2) := by rw [hsc₁, mul_one]
        _ = (A₁ * S₁) * S₁ + (A₁ * C₁) * C₁ := by ring
        _ = 0 := by rw [hAS₁, hA₁C₁]; ring
    exact hA₁_ne hA₁0
  have hS₁0 : S₁ = 0 := (mul_eq_zero.mp hAS₁).resolve_left hA₁_ne
  have hS₂0 : S₂ = 0 := (mul_eq_zero.mp hAS₂).resolve_left hA₂_ne
  have hab : μ * p.l = a + b := by simp only [a, b]; ring
  have hsin_l0 : Real.sin (μ * p.l) = 0 := by
    rw [hab, Real.sin_add]; change S₁ * C₂ + C₁ * S₂ = 0; rw [hS₁0, hS₂0]; ring
  have hcos_l : Real.cos (μ * p.l) = C₁ * C₂ := by
    rw [hab, Real.cos_add]; change C₁ * C₂ - S₁ * S₂ = C₁ * C₂; rw [hS₁0, hS₂0]; ring
  have hC₁_sq : C₁ ^ 2 = 1 := by linarith [hsc₁, show S₁ ^ 2 = 0 by rw [hS₁0]; ring]
  refine ⟨hS₁0, hsin_l0, hS₂0, A₁, hA₁_ne, fun x hx ↦ ?_⟩
  rcases le_or_gt x p.l0 with hle | hgt
  · rw [heqL ⟨hx.1, hle⟩, leftBeamBasis_apply, hB₁0, zero_mul, add_zero]
  · rw [heqR ⟨hgt.le, hx.2⟩, rightBeamBasis_apply, hB₂0, zero_mul, add_zero]
    have hsub : μ * (p.l - x) = μ * p.l - μ * x := by ring
    rw [hsub, Real.sin_sub, hsin_l0, hcos_l, zero_mul, zero_sub]
    calc A₂ * -(C₁ * C₂ * Real.sin (μ * x))
        = (-(A₂ * C₂)) * C₁ * Real.sin (μ * x) := by ring
      _ = (A₁ * C₁) * C₁ * Real.sin (μ * x) := by
          rw [show -(A₂ * C₂) = A₁ * C₁ by linarith [hAC]]
      _ = A₁ * C₁ ^ 2 * Real.sin (μ * x) := by ring
      _ = A₁ * Real.sin (μ * x) := by rw [hC₁_sq, mul_one]

/-- Necessary wavenumber resonance condition for an eigenfunction node at `l₀`: if `W` is a nonzero
solution of `IsBeamEigenfunction p ω` (`ω > 0`) with `W p.l0 = 0`, then
`sin(beamMu p ω * l₀) = 0`, `sin(beamMu p ω * l) = 0`, and `sin(beamMu p ω * (l - l₀)) = 0`. -/
theorem sin_beamMu_eq_zero_of_eigenfunction_l0_eq_zero
    (p : BeamParams) {ω : ℝ} (hω : 0 < ω) {W : ℝ → ℝ}
    (hW : IsBeamEigenfunction p ω W) (hW_ne : ∃ x ∈ Icc 0 p.l, W x ≠ 0)
    (hWl0 : W p.l0 = 0) :
    Real.sin (beamMu p ω * p.l0) = 0 ∧
      Real.sin (beamMu p ω * p.l) = 0 ∧
      Real.sin (beamMu p ω * (p.l - p.l0)) = 0 := by
  obtain ⟨h1, h2, h3, _⟩ := eigenfunction_eq_sin_of_l0_eq_zero p hω hW hW_ne hWl0
  exact ⟨h1, h2, h3⟩

/-! ### 5. Irrational Attachment Ratios and Non-Resonant Beam Witness -/

/-- Non-resonance at all positive frequencies under an irrational length ratio `l₀ / l`: if
`Irrational (p.l0 / p.l)`, then `sin(μ * l₀)` and `sin(μ * (l - l₀))` never vanish simultaneously
for `ω > 0` (`μ = beamMu p ω`). -/
theorem nonresonant_of_irrational_ratio (p : BeamParams) (hirr : Irrational (p.l0 / p.l))
    {ω : ℝ} (hω : 0 < ω) :
    ¬ (Real.sin (beamMu p ω * p.l0) = 0 ∧
      Real.sin (beamMu p ω * (p.l - p.l0)) = 0) := by
  rintro ⟨h1, h2⟩
  let μ := beamMu p ω
  have hμ_pos : 0 < μ := beamMu_pos p hω
  have hsin_l : Real.sin (μ * p.l) = 0 := by
    rw [show μ * p.l = μ * p.l0 + μ * (p.l - p.l0) by ring, Real.sin_add, h1, h2]
    ring
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h1
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin_l
  have hn_ne : (n : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hn
    exact (mul_pos hμ_pos p.l_pos).ne' hn.symm
  have hrat : p.l0 / p.l = (m : ℝ) / (n : ℝ) := by
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    have hl_ne : p.l ≠ 0 := p.l_pos.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc p.l0 / p.l = (μ * p.l0) / (μ * p.l) := by field_simp
      _ = ((m : ℝ) * Real.pi) / ((n : ℝ) * Real.pi) := by rw [← hm, ← hn]
      _ = (m : ℝ) / (n : ℝ) := by field_simp
  exact hirr.ne_rational m n hrat

/-- Global eigenspace simplicity when `Irrational (p.l0 / p.l)`: every eigenspace of
`IsBeamEigenfunction p ω` (`ω > 0`) has dimension at most `1`. -/
theorem beamEigenfunction_unique_up_to_smul_of_irrational_ratio
    (p : BeamParams) (hirr : Irrational (p.l0 / p.l)) {ω : ℝ} (hω : 0 < ω)
    {W₀ W : ℝ → ℝ} (hW₀ : IsBeamEigenfunction p ω W₀)
    (hW₀_ne : ∃ x ∈ Icc 0 p.l, W₀ x ≠ 0) (hW : IsBeamEigenfunction p ω W) :
    ∃ c : ℝ, EqOn W (c • W₀) (Icc 0 p.l) :=
  beamEigenfunction_unique_up_to_smul p hω (nonresonant_of_irrational_ratio p hirr hω) hW₀ hW₀_ne hW

/-- Non-vanishing of every nonzero eigenfunction at `l₀` when `Irrational (p.l0 / p.l)`. -/
theorem eigenfunction_l0_ne_zero_of_irrational_ratio
    (p : BeamParams) (hirr : Irrational (p.l0 / p.l)) {ω : ℝ} (hω : 0 < ω)
    {W : ℝ → ℝ} (hW : IsBeamEigenfunction p ω W) (hW_ne : ∃ x ∈ Icc 0 p.l, W x ≠ 0) :
    W p.l0 ≠ 0 := fun h0 ↦ by
  obtain ⟨h1, _, h3⟩ := sin_beamMu_eq_zero_of_eigenfunction_l0_eq_zero p hω hW hW_ne h0
  exact nonresonant_of_irrational_ratio p hirr hω ⟨h1, h3⟩

/-- Non-vanishing of every canonical eigenmode `beamEigenmode p j` at `l₀` when
`Irrational (p.l0 / p.l)`. -/
theorem beamEigenmode_l0_ne_zero_of_irrational_ratio
    (p : BeamParams) (hirr : Irrational (p.l0 / p.l)) (j : ℕ) :
    beamEigenmode p j p.l0 ≠ 0 :=
  eigenfunction_l0_ne_zero_of_irrational_ratio p hirr (beamEigenfreq_pos p j)
    (isBeamEigenfunction_beamEigenmode p j).1 (isBeamEigenfunction_beamEigenmode p j).2.1

/-- Sufficient criterion for `HasNonzeroModalOutput c` from a single point-mass displacement sensor
when `Irrational (p.l0 / p.l)`: if `c s₀ j = α j * beamEigenmode p j p.l0` with `α j ≠ 0` for all
`j`, then every mode is observable (`HasNonzeroModalOutput c`). -/
theorem hasNonzeroModalOutput_of_irrational_ratio
    (p : BeamParams) (hirr : Irrational (p.l0 / p.l)) {r : ℕ} {c : Fin r → ℕ → ℝ}
    (s₀ : Fin r) {α : ℕ → ℝ} (hα : ∀ j : ℕ, α j ≠ 0)
    (hc_s₀ : ∀ j : ℕ, c s₀ j = α j * beamEigenmode p j p.l0) :
    HasNonzeroModalOutput c :=
  hasNonzeroModalOutput_iff.mpr fun j ↦
    ⟨s₀, by
      rw [hc_s₀ j]
      exact mul_ne_zero (hα j) (beamEigenmode_l0_ne_zero_of_irrational_ratio p hirr j)⟩

/-- Concrete non-resonant mechanical beam parameter bundle (`ρ = E = I = m = κ = 1`, `l = 1.875`,
`l₀ = √2`), sharing the benchmark beam length `1.875` with an irrational attachment ratio. -/
def nonresonantBeamParams : BeamParams where
  rho := 1
  E := 1
  I := 1
  m := 1
  kappa := 1
  l := 1.875
  l0 := Real.sqrt 2
  rho_pos := one_pos
  E_pos := one_pos
  I_pos := one_pos
  m_pos := one_pos
  kappa_pos := one_pos
  l_pos := by norm_num
  l0_pos := Real.sqrt_pos.mpr two_pos
  l0_lt_l := by
    calc Real.sqrt 2 < Real.sqrt (1.875 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1.875 := Real.sqrt_sq (by norm_num)

@[simp, grind =] theorem nonresonantBeamParams_rho : nonresonantBeamParams.rho = 1 := rfl
@[simp, grind =] theorem nonresonantBeamParams_E : nonresonantBeamParams.E = 1 := rfl
@[simp, grind =] theorem nonresonantBeamParams_I : nonresonantBeamParams.I = 1 := rfl
@[simp, grind =] theorem nonresonantBeamParams_m : nonresonantBeamParams.m = 1 := rfl
@[simp, grind =] theorem nonresonantBeamParams_kappa : nonresonantBeamParams.kappa = 1 := rfl
@[simp, grind =] theorem nonresonantBeamParams_l : nonresonantBeamParams.l = 1.875 := rfl
@[simp, grind =] theorem nonresonantBeamParams_l0 : nonresonantBeamParams.l0 = Real.sqrt 2 := rfl

/-- The attachment-to-length ratio `l₀ / l = √2 / 1.875` of `nonresonantBeamParams` is irrational.
-/
theorem irrational_nonresonantBeamParams_ratio :
    Irrational (nonresonantBeamParams.l0 / nonresonantBeamParams.l) := by
  rw [nonresonantBeamParams_l0, nonresonantBeamParams_l,
    show (1.875 : ℝ) = ((15 / 8 : ℚ) : ℝ) by norm_num]
  exact irrational_sqrt_two.div_ratCast (by norm_num)

/-- Every eigenspace of `nonresonantBeamParams` at any frequency `ω > 0` has dimension at most `1`.
-/
theorem beamEigenfunction_nonresonantBeamParams_unique_up_to_smul
    {ω : ℝ} (hω : 0 < ω) {W₀ W : ℝ → ℝ}
    (hW₀ : IsBeamEigenfunction nonresonantBeamParams ω W₀)
    (hW₀_ne : ∃ x ∈ Icc 0 nonresonantBeamParams.l, W₀ x ≠ 0)
    (hW : IsBeamEigenfunction nonresonantBeamParams ω W) :
    ∃ c : ℝ, EqOn W (c • W₀) (Icc 0 nonresonantBeamParams.l) :=
  beamEigenfunction_unique_up_to_smul_of_irrational_ratio
    nonresonantBeamParams irrational_nonresonantBeamParams_ratio hω hW₀ hW₀_ne hW

/-- Every canonical eigenmode `beamEigenmode nonresonantBeamParams j` is nonzero at the rigid-body
attachment point `nonresonantBeamParams.l0 = √2`. -/
theorem beamEigenmode_nonresonantBeamParams_l0_ne_zero (j : ℕ) :
    beamEigenmode nonresonantBeamParams j nonresonantBeamParams.l0 ≠ 0 :=
  beamEigenmode_l0_ne_zero_of_irrational_ratio
    nonresonantBeamParams irrational_nonresonantBeamParams_ratio j

/-! ### 6. Rational Benchmark Beam Analysis (`l = 1.875`, `l₀ = 1.378`) -/

@[simp, grind =] theorem benchmarkBeamParams_rho : benchmarkBeamParams.rho = 1 := rfl
@[simp, grind =] theorem benchmarkBeamParams_E : benchmarkBeamParams.E = 1 := rfl
@[simp, grind =] theorem benchmarkBeamParams_I : benchmarkBeamParams.I = 1 := rfl
@[simp, grind =] theorem benchmarkBeamParams_m : benchmarkBeamParams.m = 1 := rfl
@[simp, grind =] theorem benchmarkBeamParams_kappa : benchmarkBeamParams.kappa = 1 := rfl
@[simp, grind =] theorem benchmarkBeamParams_l : benchmarkBeamParams.l = 1.875 := rfl
@[simp, grind =] theorem benchmarkBeamParams_l0 : benchmarkBeamParams.l0 = 1.378 := rfl

/-- All four piezoelectric sensor coordinates `0.075, 0.716, 1.128, 1.555` lie strictly inside
`(0, benchmarkBeamParams.l)` and are distinct from the rigid-body attachment point
`benchmarkBeamParams.l0 = 1.378`. -/
theorem simulationSensorLocations_mem_Ioo_benchmarkBeamParams (i : Fin 4) :
    simulationSensorLocations i ∈ Set.Ioo 0 benchmarkBeamParams.l ∧
      simulationSensorLocations i ≠ benchmarkBeamParams.l0 := by
  refine ⟨by simpa only [benchmarkBeamParams_l] using simulationSensorLocations_mem_Ioo i, ?_⟩
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, simulationSensorLocations_def,
    benchmarkBeamParams_l0, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- Non-resonance of `benchmarkBeamParams` (`l = 15/8`, `l₀ = 689/500`) below wavenumber
`1000 * π`: because `gcd(1378, 1875) = 1`, simultaneous vanishing of `sin(μ * l₀)` and
`sin(μ * (l - l₀))` with `μ > 0` requires `μ ≥ 1000 * π`. -/
theorem nonresonant_benchmarkBeamParams_of_mu_lt {ω : ℝ} (hω : 0 < ω)
    (hμ_lt : beamMu benchmarkBeamParams ω < 1000 * Real.pi) :
    ¬ (Real.sin (beamMu benchmarkBeamParams ω * benchmarkBeamParams.l0) = 0 ∧
      Real.sin (beamMu benchmarkBeamParams ω *
        (benchmarkBeamParams.l - benchmarkBeamParams.l0)) = 0) := by
  rintro ⟨h1, h2⟩
  let μ := beamMu benchmarkBeamParams ω
  have hμ_pos : 0 < μ := beamMu_pos benchmarkBeamParams hω
  have hsin_l : Real.sin (μ * benchmarkBeamParams.l) = 0 := by
    rw [show μ * benchmarkBeamParams.l =
        μ * benchmarkBeamParams.l0 + μ * (benchmarkBeamParams.l - benchmarkBeamParams.l0) by ring,
      Real.sin_add, h1, h2]
    ring
  obtain ⟨m_int, hm⟩ := Real.sin_eq_zero_iff.mp h1
  obtain ⟨n_int, hn⟩ := Real.sin_eq_zero_iff.mp hsin_l
  have hm_pos_r : (0 : ℝ) < (m_int : ℝ) := by
    nlinarith [mul_pos hμ_pos benchmarkBeamParams.l0_pos, Real.pi_pos, hm]
  have hn_pos_r : (0 : ℝ) < (n_int : ℝ) := by
    nlinarith [mul_pos hμ_pos benchmarkBeamParams.l_pos, Real.pi_pos, hn]
  have hm_pos_z : 0 < m_int := by exact_mod_cast hm_pos_r
  have hn_pos_z : 0 < n_int := by exact_mod_cast hn_pos_r
  let m : ℕ := m_int.toNat
  let n : ℕ := n_int.toNat
  have hm_cast : (m : ℝ) = (m_int : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm_pos_z.le
  have hn_cast : (n : ℝ) = (n_int : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn_pos_z.le
  have hn_pos : 0 < n := Int.lt_toNat.mpr hn_pos_z
  rw [← hm_cast, benchmarkBeamParams_l0] at hm
  rw [← hn_cast, benchmarkBeamParams_l] at hn
  have hrel_real : ((1378 * n : ℕ) : ℝ) * Real.pi = ((1875 * m : ℕ) : ℝ) * Real.pi := by
    push_cast
    calc 1378 * (n : ℝ) * Real.pi = 1378 * ((n : ℝ) * Real.pi) := by ring
      _ = 1378 * (μ * 1.875) := by rw [hn]
      _ = 1875 * (μ * 1.378) := by ring
      _ = 1875 * ((m : ℝ) * Real.pi) := by rw [hm]
      _ = 1875 * (m : ℝ) * Real.pi := by ring
  have hrel_nat : 1378 * n = 1875 * m := by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hrel_real
  have hcop : Nat.Coprime 1875 1378 := by norm_num
  have hdvd : 1875 ∣ n := hcop.dvd_of_dvd_mul_left ⟨m, hrel_nat⟩
  have hn_ge : 1875 ≤ n := Nat.le_of_dvd hn_pos hdvd
  have hn_ge_r : (1875 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hμ_ge : 1000 * Real.pi ≤ μ := by
    have hmul_pi : 1875 * Real.pi ≤ (n : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right hn_ge_r Real.pi_pos.le
    rw [hn] at hmul_pi
    linarith
  linarith

/-- Non-vanishing of `beamEigenmode benchmarkBeamParams j` at `benchmarkBeamParams.l0 = 1.378` for
every mode `j` whose wavenumber satisfies `beamMu benchmarkBeamParams (beamEigenfreq _ j) <
1000 * π`. -/
theorem beamEigenmode_benchmarkBeamParams_l0_ne_zero_of_mu_lt {j : ℕ}
    (hμ_lt :
      beamMu benchmarkBeamParams (beamEigenfreq benchmarkBeamParams j) < 1000 * Real.pi) :
    beamEigenmode benchmarkBeamParams j benchmarkBeamParams.l0 ≠ 0 := fun h0 ↦ by
  obtain ⟨h1, _, h3⟩ := sin_beamMu_eq_zero_of_eigenfunction_l0_eq_zero benchmarkBeamParams
    (beamEigenfreq_pos benchmarkBeamParams j)
    (isBeamEigenfunction_beamEigenmode benchmarkBeamParams j).1
    (isBeamEigenfunction_beamEigenmode benchmarkBeamParams j).2.1 h0
  exact nonresonant_benchmarkBeamParams_of_mu_lt
    (beamEigenfreq_pos benchmarkBeamParams j) hμ_lt ⟨h1, h3⟩

/-- Evaluation of `beamMuDet benchmarkBeamParams` at positive integer nodal multiples
`n * π / benchmarkBeamParams.l` (`n ≥ 1`). -/
private lemma beamMuDet_benchmarkBeamParams_nodal {n : ℕ} (hn : 1 ≤ n) :
    let p := benchmarkBeamParams
    let μ := (n : ℝ) * Real.pi / p.l
    beamMuDet p μ =
      -((-1 : ℝ) ^ n) * (1 - μ ^ 4) * Real.sin (μ * p.l0) ^ 2 * Real.sinh ((n : ℝ) * Real.pi) := by
  intro p μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hμ_pos : 0 < μ := div_pos (mul_pos hn_pos Real.pi_pos) p.l_pos
  let ω := beamOmegaOfMu p μ
  have hω_pos : 0 < ω := beamOmegaOfMu_pos p hμ_pos
  have hμ_eq : beamMu p ω = μ := beamMu_beamOmegaOfMu p hμ_pos
  have hμ4 : μ ^ 4 = ω ^ 2 := by
    have h4 := beamMu_pow_four p hω_pos
    rw [hμ_eq, benchmarkBeamParams_rho, benchmarkBeamParams_E, benchmarkBeamParams_I] at h4
    simpa using h4
  have hdet_eq : beamMuDet p μ = (-2 * μ ^ 5) * beamCharDet p ω := by
    simpa only [hμ_eq] using beamMuDet_beamMu_eq p hω_pos
  have hmul := beamCharDet_mul_eq p hω_pos
  dsimp only at hmul
  rw [hμ_eq] at hmul
  rw [hdet_eq, hmul]
  have hμl : μ * p.l = (n : ℝ) * Real.pi := div_mul_cancel₀ _ p.l_pos.ne'
  have hsin_l : Real.sin (μ * p.l) = 0 := by rw [hμl, Real.sin_nat_mul_pi]
  have hsin_b : Real.sin (μ * (p.l - p.l0)) = -((-1 : ℝ) ^ n) * Real.sin (μ * p.l0) := by
    have hb : μ * (p.l - p.l0) = (n : ℝ) * Real.pi - μ * p.l0 := by
      calc μ * (p.l - p.l0) = μ * p.l - μ * p.l0 := by ring
        _ = (n : ℝ) * Real.pi - μ * p.l0 := by rw [hμl]
    rw [hb, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  rw [hsin_l, hsin_b, hμl, ← hμ4, benchmarkBeamParams_kappa, benchmarkBeamParams_m,
    benchmarkBeamParams_E, benchmarkBeamParams_I]
  ring

/-- Every strip `[2 m π / l, (2 m + 1) π / l]` with `m ≥ 1` contains a characteristic root of
`benchmarkBeamParams`. -/
private lemma exists_benchmarkBeamParams_root_in_strip {m : ℕ} (hm : 1 ≤ m) :
    let p := benchmarkBeamParams
    ∃ ω ∈ beamRootSet p,
      beamMu p ω ∈ Icc (((2 * m : ℕ) : ℝ) * Real.pi / p.l)
        (((2 * m + 1 : ℕ) : ℝ) * Real.pi / p.l) := by
  intro p
  let μ_even := ((2 * m : ℕ) : ℝ) * Real.pi / p.l
  let μ_odd := ((2 * m + 1 : ℕ) : ℝ) * Real.pi / p.l
  have hle : μ_even ≤ μ_odd := by
    dsimp only [μ_even, μ_odd]
    refine div_le_div_of_nonneg_right ?_ p.l_pos.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (2 * m)) Real.pi_pos.le
  have hμ_even_gt_one : 1 < μ_even := by
    dsimp only [μ_even, p]
    rw [benchmarkBeamParams_l, one_lt_div (by norm_num)]
    have hm_r : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m)
    nlinarith [Real.pi_gt_three]
  have hμ_odd_gt_one : 1 < μ_odd := hμ_even_gt_one.trans_le hle
  have h1_even : 1 - μ_even ^ 4 < 0 := by
    have : 1 < μ_even ^ 4 := one_lt_pow₀ hμ_even_gt_one (by norm_num)
    linarith
  have h1_odd : 1 - μ_odd ^ 4 < 0 := by
    have : 1 < μ_odd ^ 4 := one_lt_pow₀ hμ_odd_gt_one (by norm_num)
    linarith
  have hfeven : 0 ≤ beamMuDet p μ_even := by
    have heval := beamMuDet_benchmarkBeamParams_nodal (n := 2 * m) (by omega)
    dsimp only at heval
    change 0 ≤ beamMuDet benchmarkBeamParams (((2 * m : ℕ) : ℝ) * Real.pi / benchmarkBeamParams.l)
    rw [heval, Even.neg_one_pow ⟨m, by ring⟩]
    have hsh : 0 ≤ Real.sinh (((2 * m : ℕ) : ℝ) * Real.pi) :=
      (Real.sinh_pos_iff.mpr (by
        have : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
        positivity)).le
    have hpos : 0 ≤ -(1 : ℝ) * (1 - μ_even ^ 4) := by linarith
    exact mul_nonneg (mul_nonneg hpos (sq_nonneg _)) hsh
  have hfodd : beamMuDet p μ_odd ≤ 0 := by
    have heval := beamMuDet_benchmarkBeamParams_nodal (n := 2 * m + 1) (by omega)
    dsimp only at heval
    change beamMuDet benchmarkBeamParams
      (((2 * m + 1 : ℕ) : ℝ) * Real.pi / benchmarkBeamParams.l) ≤ 0
    rw [heval, Odd.neg_one_pow ⟨m, rfl⟩]
    have hsh : 0 ≤ Real.sinh (((2 * m + 1 : ℕ) : ℝ) * Real.pi) :=
      (Real.sinh_pos_iff.mpr (by positivity)).le
    have hneg : -(-1 : ℝ) * (1 - μ_odd ^ 4) ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)) hsh
  obtain ⟨μ, hμ_mem, hμ_zero⟩ :=
    intermediate_value_Icc' hle (continuous_beamMuDet p).continuousOn ⟨hfodd, hfeven⟩
  have hμ_pos : 0 < μ := zero_lt_one.trans (hμ_even_gt_one.trans_le hμ_mem.1)
  refine ⟨beamOmegaOfMu p μ, ?_, by rwa [beamMu_beamOmegaOfMu p hμ_pos]⟩
  rw [mem_beamRootSet_iff]
  refine ⟨beamOmegaOfMu_pos p hμ_pos, ?_⟩
  rw [beamMu_beamOmegaOfMu p hμ_pos]
  exact ⟨hμ_pos, hμ_zero⟩

/-- Explicit upper bound on the `j`-th wavenumber of `benchmarkBeamParams`: for every `j : ℕ`,
`beamMu benchmarkBeamParams (beamEigenfreq benchmarkBeamParams j) ≤ (2 * j + 3) * π / l`. -/
theorem beamMu_benchmarkBeamParams_beamEigenfreq_le (j : ℕ) :
    beamMu benchmarkBeamParams (beamEigenfreq benchmarkBeamParams j) ≤
      ((2 * j + 3 : ℕ) : ℝ) * Real.pi / benchmarkBeamParams.l := by
  classical
  let p := benchmarkBeamParams
  have hex : ∀ s : Fin (j + 1), ∃ k : ℕ,
      beamMu p (beamEigenfreq p k) ∈
        Icc (((2 * (s.1 + 1) : ℕ) : ℝ) * Real.pi / p.l)
          (((2 * (s.1 + 1) + 1 : ℕ) : ℝ) * Real.pi / p.l) := by
    intro s
    obtain ⟨ω, ⟨hω_pos, hω_det⟩, hμ_mem⟩ :=
      exists_benchmarkBeamParams_root_in_strip (m := s.1 + 1) (Nat.succ_pos s.1)
    obtain ⟨k, hk⟩ := exists_beamEigenfreq_eq_of_beamCharDet_eq_zero p hω_pos hω_det
    exact ⟨k, hk.symm ▸ hμ_mem⟩
  choose idx hidx using hex
  have hinj : Function.Injective idx := by
    intro s₁ s₂ heq
    by_contra hne
    wlog hlt : s₁ < s₂ generalizing s₁ s₂
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hnat_lt : 2 * (s₁.1 + 1) + 1 < 2 * (s₂.1 + 1) := by
      have : s₁.1 < s₂.1 := hlt
      omega
    have hstrip_lt :
        (((2 * (s₁.1 + 1) + 1 : ℕ) : ℝ) * Real.pi / p.l) <
          (((2 * (s₂.1 + 1) : ℕ) : ℝ) * Real.pi / p.l) := by
      refine div_lt_div_of_pos_right ?_ p.l_pos
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hnat_lt) Real.pi_pos
    have hle₁ := (hidx s₁).2
    have hge₂ := (hidx s₂).1
    rw [heq] at hle₁
    linarith
  have hex_ge : ∃ s : Fin (j + 1), j ≤ idx s := by
    by_contra hall
    push Not at hall
    have hcard := Fintype.card_le_of_injective (fun s : Fin (j + 1) ↦ (⟨idx s, hall s⟩ : Fin j))
      (fun s₁ s₂ h ↦ hinj (Fin.mk.inj h))
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨s, hs_ge⟩ := hex_ge
  have hω_le : beamEigenfreq p j ≤ beamEigenfreq p (idx s) :=
    (strictMono_beamEigenfreq p).monotone hs_ge
  have hμ_le : beamMu p (beamEigenfreq p j) ≤ beamMu p (beamEigenfreq p (idx s)) := by
    rw [beamMu_apply, beamMu_apply]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hω_le)
      (Real.rpow_pos_of_pos (div_pos p.rho_pos p.EI_pos) _).le
  have hs_bound : ((2 * (s.1 + 1) + 1 : ℕ) : ℝ) * Real.pi / p.l ≤
      ((2 * j + 3 : ℕ) : ℝ) * Real.pi / p.l := by
    refine div_le_div_of_nonneg_right ?_ p.l_pos.le
    have hnat : 2 * (s.1 + 1) + 1 ≤ 2 * j + 3 := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) Real.pi_pos.le
  exact hμ_le.trans ((hidx s).2.trans hs_bound)

/-- Every mode `j ≤ 935` of `benchmarkBeamParams` satisfies
`beamMu benchmarkBeamParams (beamEigenfreq benchmarkBeamParams j) < 1000 * π`. -/
theorem beamMu_benchmarkBeamParams_beamEigenfreq_lt_of_le {j : ℕ} (hj : j ≤ 935) :
    beamMu benchmarkBeamParams (beamEigenfreq benchmarkBeamParams j) < 1000 * Real.pi := by
  have hle := beamMu_benchmarkBeamParams_beamEigenfreq_le j
  refine hle.trans_lt ?_
  rw [benchmarkBeamParams_l, div_lt_iff₀ (by norm_num)]
  have hnat : ((2 * j + 3 : ℕ) : ℝ) ≤ 1873 := by
    have : 2 * j + 3 ≤ 1873 := by omega
    exact_mod_cast this
  nlinarith [Real.pi_pos]

/-- The fundamental wavenumber `beamMu benchmarkBeamParams (beamEigenfreq benchmarkBeamParams 0)`
is strictly below the resonant threshold `1000 * π`. -/
theorem beamMu_benchmarkBeamParams_beamEigenfreq_zero_lt :
    beamMu benchmarkBeamParams (beamEigenfreq benchmarkBeamParams 0) < 1000 * Real.pi :=
  beamMu_benchmarkBeamParams_beamEigenfreq_lt_of_le (Nat.zero_le 935)

/-- Every canonical eigenmode `beamEigenmode benchmarkBeamParams j` with `j ≤ 935` (including
the fundamental mode `j = 0` and all modes in `6`-, `16`-, and `40`-mode truncations) is nonzero
at the attachment point `benchmarkBeamParams.l0 = 1.378`. -/
theorem beamEigenmode_benchmarkBeamParams_l0_ne_zero_of_le {j : ℕ} (hj : j ≤ 935) :
    beamEigenmode benchmarkBeamParams j benchmarkBeamParams.l0 ≠ 0 :=
  beamEigenmode_benchmarkBeamParams_l0_ne_zero_of_mu_lt
    (beamMu_benchmarkBeamParams_beamEigenfreq_lt_of_le hj)

/-- Non-vanishing of the fundamental mode `beamEigenmode benchmarkBeamParams 0` at
`benchmarkBeamParams.l0 = 1.378`. -/
theorem beamEigenmode_benchmarkBeamParams_zero_l0_ne_zero :
    beamEigenmode benchmarkBeamParams 0 benchmarkBeamParams.l0 ≠ 0 :=
  beamEigenmode_benchmarkBeamParams_l0_ne_zero_of_le (Nat.zero_le 935)

end Papers.arxiv_2211_01918
