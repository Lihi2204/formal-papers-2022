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
public import Papers.arxiv_2203_16808.SecondOrderAveraging
public import Papers.arxiv_2203_16808.PeriodicBVP
public import Papers.arxiv_2203_16808.NearIdentityShift
public import Papers.arxiv_2203_16808.NearIdentityBounds
public import Papers.arxiv_2203_16808.SingularPerturbationWellPosedness
public import Papers.arxiv_2203_16808.BoundaryLayerLyapunov
public import Papers.arxiv_2203_16808.BoundaryLayerSlowBounds
public import Papers.arxiv_2203_16808.BoundaryLayerLemma
public import Papers.arxiv_2203_16808.SingularPerturbation
public import Papers.arxiv_2203_16808.SourceSeekingSetup
public import Papers.arxiv_2203_16808.SourceSeekingEmbedding
public import Papers.arxiv_2203_16808.SourceSeekingAveraging
public import Papers.arxiv_2203_16808.SourceSeekingStability
public import Papers.arxiv_2203_16808.ErrataWitnesses

/-!
# Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking

Public umbrella module exporting the Lean 4 formalization of Mahmoud Abdelgalil, Asmaa Eldesoukey,
and Haithem Taha, *Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source
Seeking* (`arXiv:2203.16808v1`, `2022-03-31`,
`3d_source_seeking.tex`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section II & Appendix A** (`Defs`, `SecondOrderAveraging`, `SingularPerturbation`):
  singularly perturbed high-amplitude, high-frequency oscillatory systems (`IsRegularSingPert`),
  reduced-order oscillatory and second-order Lie-bracket averaged systems (`reducedTildeF1`,
  `reducedTildeF2`, `reducedAvgField`), singular semi-global practical uniform asymptotic
  stability (`IsSingularlySPUASOn`, `IsSingularlySPUAS`), and **Theorem II.1**
  (`isSingularlySPUASOn_of_reducedAvgField`, `isSingularlySPUAS_of_reducedAvgField`).
* **Appendix B** (`PeriodicBVP`, `NearIdentityShift`, `NearIdentityBounds`,
  `SingularPerturbationWellPosedness`, `BoundaryLayerLyapunov`, `BoundaryLayerSlowBounds`,
  `BoundaryLayerLemma`, `SingularPerturbation`): periodic two-point boundary-value problems
  (**Lemma B.1**), near-identity shift `z = y - φ₀(x) - ε φ₁(x, θ) - ε² φ₂(x, θ)`,
  compact Lipschitz/remainder bounds, Hurwitz quadratic Lyapunov decay, periodic block-averaging
  Grönwall estimates, fast-time boundary-layer trajectory approximation (**Lemma B.2**,
  `shifted_trajectory_approx_on`, `shifted_trajectory_approx`), and original-coordinate trajectory
  estimates (**Proposition B.1**, `singPert_trajectory_approx_on`, `singPert_trajectory_approx`).
* **Sections III & IV** (`SourceSeekingSetup`, `SourceSeekingEmbedding`, `SourceSeekingAveraging`,
  `SourceSeekingStability`): 3D rigid-body kinematics on `ℝ³ × SO(3)`, narrow band-pass filter
  and non-collocated sensor law (`r = 1 / √ω`), co-rotating frame and `SO(3) ↪ ℝ⁹` Levi-Civita
  embedding, explicit second-order Lie-bracket averaging derivation of the reduced averaged
  system, LaSalle invariance proof of GUAS for `{p*} × SO(3)`, **Proposition III.1**
  (`sourceTargetSet_isSingularlySPUASOn_rotFrame`,
  `sourceTargetSet_isSingularlySPUASOn_closedLoop`),
  **Remark 3** (`not_isAutGUASOn_lieBracketAvgField`), and the **Section IV** logarithmic-quadratic
  benchmark (`logQuadraticSignal`).
* **Source discrepancy witnesses** (`ErrataWitnesses`): machine-checked counterexamples and repairs
  for the five source discrepancies documented in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2203_16808

end Papers.arxiv_2203_16808
