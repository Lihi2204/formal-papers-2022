# The Gradient Flow Equation of Rabinowitz Action Functional in a Symplectization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Urs Frauenfelder, *"The Gradient flow equation of Rabinowitz action
functional in a symplectization"* (`arXiv:2202.00281v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Discrepancies identified while formalizing Urs Frauenfelder, *"The Gradient flow equation of
Rabinowitz action functional in a symplectization"* (`arXiv:2202.00281v1`, compiled source
`main.tex`).

### 1. Sign Inside the Logarithm for `σ_u(s)` (Section 1, line 137; Section 5, line 597)

- **Source location**: `main.tex`, Section 1 (line 137) and
  Section 5 (line 597), `arXiv:2202.00281v1`.
- **Note**: For the symplectization Hamiltonian `H(r, x) = e^r - 1` (equation `(5)`), the
  radial shift `σ_u : ℝ → ℝ` is defined implicitly by `∫₀¹ H(σ_u(s)_* u(s, t)) dt = 0`, and then
  written explicitly as
  `σ_u(s) = -ln (∫₀¹ H(u(s, t)) dt - 1)`.
  Since `H(c_* (r, x)) = e^c (H(r, x) + 1) - 1`, the normalizing condition expands to
  `e^{σ_u(s)} (∫₀¹ H(u(s, t)) dt + 1) - 1 = 0`,
  whose unique real solution is
  `σ_u(s) = -ln (∫₀¹ H(u(s, t)) dt + 1)`.
  With `- 1` inside the logarithm, the argument `∫₀¹ H(u(s, t)) dt - 1` is nonpositive whenever
  `∫₀¹ H(u(s, t)) dt ≤ 1` (in particular, it equals `-1` along the contact energy hypersurface
  `H⁻¹(0) = {0} × M`), and even when `∫₀¹ H(u(s, t)) dt = 2 > 1`, `-ln (2 - 1) = 0` yields
  `∫₀¹ H(0_* u(s, t)) dt = 2 ≠ 0`.
- **Lean counterexample**:
  ```lean
  import Papers.arxiv_2202_00281.PsiMap

  open scoped Manifold
  open Papers.arxiv_2202_00281

  example :
      let u : SmoothCylinder (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (ℝ × (ℝ × ℝ × ℝ)) :=
        { toFun := fun _ ↦ (Real.log 3, (0, 0, 0))
          smooth := contMDiff_const
          periodic := fun _ _ ↦ rfl }
      let σ_printed : ℝ → ℝ := fun _ ↦
        -Real.log ((u.slice 0).meanValue symplectizationHam - 1)
      ((rShiftCylinder 𝓘(ℝ, ℝ × ℝ × ℝ) σ_printed contDiff_const u).slice 0).meanValue
          symplectizationHam = 2 ∧
        ((rShiftCylinder 𝓘(ℝ, ℝ × ℝ × ℝ)
          (shiftAngle 𝓘(ℝ, ℝ × ℝ × ℝ) u)
          (contDiff_shiftAngle u) u).slice 0).meanValue
          symplectizationHam = 0 := by
    refine ⟨?_, meanValue_symplectizationHam_shiftAngle _ 0⟩
    simp [SmoothCylinder.slice_apply, SmoothLoop.meanValue_def, symplectizationHam_def,
      Real.exp_log]
    norm_num [Real.exp_log]
  ```
- **Amended declaration**: `Papers.arxiv_2202_00281.shiftAngle` in
  [`Papers/arxiv_2202_00281/PsiMap.lean`](Papers/arxiv_2202_00281/PsiMap.lean) defines
  `shiftAngle I u s = -Real.log ((u.slice s).meanValue symplectizationHam + 1)`, and
  `meanValue_symplectizationHam_shiftAngle` proves `∫₀¹ H(σ_u(s)_* u(s, t)) dt = 0`.

### 2. Smoothness and `L¹(ℝ)` Integrability Do Not Imply `L²(ℝ)` Integrability on `ℝ` (Section 3, lines 306–307 and 354–355)

- **Source location**: `main.tex`, Section 3 (lines 306–307 before
  `Lemma 3`, and lines 354–355 in the proof of `Lemma 4` that `ℱ_b(ρ) ∈ L²(ℝ)`),
  `arXiv:2202.00281v1`.
- **Note**: The source assumes `b : ℝ → [0, ∞)` is smooth and satisfies `‖b‖_{L¹} < ∞`,
  and states that smoothness together with finite `L¹(ℝ)`-norm implies `‖b‖_{L²} < ∞`. On the
  unbounded domain `ℝ`, `C^∞(ℝ) ∩ L¹(ℝ)` is not contained in `L²(ℝ)`: a sum of smooth compactly
  supported spikes of amplitude `n` and width `~ n⁻³` centered at `s = n` (`n ≥ 1`) has
  `∫ b ds ≍ ∑ n⁻² < ∞` but `∫ b² ds ≍ ∑ n⁻¹ = ∞`. Furthermore, if `ρ ∈ W^{2,2}(ℝ)` solved
  `∂_s^2 ρ = 1 - e^{-ρ} - b`, then `b = 1 - e^{-ρ} - ∂_s^2 ρ` would necessarily lie in `L²(ℝ)`,
  so no `W^{2,2}(ℝ)` solution can exist when `b ∉ L²(ℝ)`.
- **Lean counterexample**: Proved in
  [`Papers/arxiv_2202_00281/KazdanWarner.lean`](Papers/arxiv_2202_00281/KazdanWarner.lean)
  as `exists_smooth_integrable_not_memLp_two_not_isKazdanWarnerSol`:
  ```lean
  import Papers.arxiv_2202_00281.KazdanWarner

  open MeasureTheory TauCeti Papers.arxiv_2202_00281
  open scoped ContDiff

  -- A smooth nonnegative `b ∈ C^∞(ℝ) ∩ L¹(ℝ)` with `b ∉ L²(ℝ)` admits no `W^{2,2}(ℝ)` solution.
  example :
      ∃ b : ℝ → ℝ,
        ContDiff ℝ ∞ b ∧
          (∀ s : ℝ, 0 ≤ b s) ∧
          Integrable b volume ∧
          ¬ MemLp b 2 volume ∧
          ¬ ∃ ρ : Wkp (volume : Measure ℝ) ⊤ 2 2, IsKazdanWarnerSol b ρ :=
    exists_smooth_integrable_not_memLp_two_not_isKazdanWarnerSol
  ```
- **Amended declarations**: `exists_continuous_kazdanWarner_w22_bound` (`Lemma 3`, Section 3),
  `kazdanWarnerMap` (`Lemma 4`, Section 3), and `existsUnique_kazdanWarner` (`Theorem 1`, Section 3)
  in [`Papers/arxiv_2202_00281/KazdanWarner.lean`](Papers/arxiv_2202_00281/KazdanWarner.lean)
  include the explicit hypothesis `MemLp b 2 volume` for `W^{2,2}(ℝ)` regularity, alongside the
  counterexample `exists_smooth_integrable_not_memLp_two_not_isKazdanWarnerSol`. Meanwhile,
  `existsUnique_kazdanWarner_smooth` and `memLp_of_kazdanWarner_smooth` in
  [`Papers/arxiv_2202_00281/KazdanWarnerSmooth.lean`](Papers/arxiv_2202_00281/KazdanWarnerSmooth.lean)
  establish unconditional existence and uniqueness in `C^∞(ℝ) ∩ H¹(ℝ) ∩ C_0(ℝ)` without requiring
  `b ∈ L²(ℝ)`, so `phiRadius` and `phiMap : ℳ₂ → ℳ₁` in
  [`Papers/arxiv_2202_00281/PhiMap.lean`](Papers/arxiv_2202_00281/PhiMap.lean) and `Theorem A` /
  `Theorem 2` (`psi_comp_phi`, `phi_comp_psi`, `theoremAEquiv`, `theorem_A_bijection`) in
  [`Papers/arxiv_2202_00281/MainTheorem.lean`](Papers/arxiv_2202_00281/MainTheorem.lean) hold
  unconditionally on all of `ℳ₁` and `ℳ₂`.

### 3. Minor Notational Clarifications

- **Section 1, equation `(4)` (line 109)**: The source prints
  `∂_s v(s, t) + J_t(u(s, t))(∂_t v(s, t) - τ(s) X_H(v(s, t))) = 0`,
  writing `J_t(u(s, t))` instead of `J_t(v(s, t))`. `IsConstrainedAreaFlowSol` in
  [`Papers/arxiv_2202_00281/ModuliSpaces.lean`](Papers/arxiv_2202_00281/ModuliSpaces.lean)
  evaluates `J_t` at `v(s, t)`.
- **Appendix A, line 698**: The source states that `n_* u(t) = u(nt)` leaves
  `ℒ_H = {u ∈ ℒ : ∫₀¹ H(u(t)) dt = 0}` invariant for all `n ∈ ℕ`. For `n = 0`, `(0_* u)(t) = u(0)`
  is constant and has mean value `H(u(0))` rather than `∫₀¹ H(u(t)) dt` (which fails whenever
  `H(u(0)) ≠ 0` while `∫₀¹ H(u(t)) dt = 0`). `isMeanZeroLoop_iterate` in
  [`Papers/arxiv_2202_00281/SymmetriesAndAdditivity.lean`](Papers/arxiv_2202_00281/SymmetriesAndAdditivity.lean)
  states `1 ≤ n` explicitly.
- **Appendix A, line 733**: The source writes
  `∫₀¹ H(u # v) dt = ∫₀¹ H(u) dt + ∫₀¹ H(v) dt`,
  omitting the `1/2` Jacobian factor arising from traversing `u` on `[0, 1/2]` and `v` on
  `[1/2, 1]` at speed `2`. `meanValue_loopConcat` in
  [`Papers/arxiv_2202_00281/SymmetriesAndAdditivity.lean`](Papers/arxiv_2202_00281/SymmetriesAndAdditivity.lean)
  records the exact identity `∫₀¹ H(u # v) dt = (1/2) (∫₀¹ H(u) dt + ∫₀¹ H(v) dt)`, under
  which `ℒ^{1,2}_H` closure and the multiplier obstruction for `𝒜^H` hold unchanged.

## Source & Attribution

- **Title**: *The Gradient flow equation of Rabinowitz action functional in a symplectization*
- **Author(s)**: Urs Frauenfelder
- **Copyright**: Copyright © 2022 Urs Frauenfelder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00281v1 (`arXiv:2202.00281v1`); arXiv math.SG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all main definitions, lemmas, propositions, theorems, and appendix
results of `arXiv:2202.00281v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with explicit clarifications recorded in `## Formalization Notes`:

1. The radial shift angle `σ_u(s)` normalizing `∫₀¹ H(σ_u(s)_* u(s, t)) dt = 0` is formalized
   with the corrected `+ 1` sign `σ_u(s) = -ln (∫₀¹ H(u(s, t)) dt + 1)` (`shiftAngle`), rather
   than `-ln (∫₀¹ H(u(s, t)) dt - 1)` printed in Sections 1 and 5.
2. In Section 3 (`Theorem 1`, `Lemma 3`, `Lemma 4` in `KazdanWarner.lean`), square-integrability
   `b ∈ L²(ℝ)` (`MemLp b 2 volume`) is stated explicitly for `W^{2,2}(ℝ)` solutions because
   smooth `L¹(ℝ)` functions on unbounded `ℝ` need not belong to `L²(ℝ)`. Meanwhile,
   `KazdanWarnerSmooth.lean` constructs the unique smooth `H¹(ℝ) ∩ C_0(ℝ)` solution unconditionally
   for every nonnegative `b ∈ C^∞(ℝ) ∩ L¹(ℝ)`, so `PhiMap.lean` (`Φ : ℳ₂ → ℳ₁`) and
   `MainTheorem.lean` (`Theorem A` and `Theorem 2`) hold unconditionally on all of `ℳ₁` and `ℳ₂`.
3. In Appendix A, `PiecewiseSmoothLoop` (`ℒ^{1,2}`) enforces that the tangent velocity `vel` is
   a.e. the manifold derivative of `toFun` (`ae_hasMFDerivAt`), locally `L²` in charts
   (`memLp_in_chart`), and recovers `toFun` in charts via the fundamental theorem of calculus
   (`integral_in_chart`), so `vel` and pullback `1`-form integrals are uniquely determined by
   `toFun` (`vel_ae_eq_mfderiv`, `pullbackIntegral_eq_of_toFun_eq`).

## Module Overview

- [`Papers/arxiv_2202_00281/Symplectization.lean`](Papers/arxiv_2202_00281/Symplectization.lean):
  Symplectization `(ℝ × M, ω = d(e^r α))`, radial Hamiltonian `H(r, x) = e^r - 1` (equation `(5)`),
  Hamiltonian vector field `X_H = (0, R_α)`, `ℝ`-translation action `rShift`, SFT-like almost
  complex structure families `IsSFTLikeFamily`, and an explicit witness `stdSFTLikeFamily` on
  `ℝ × ℝ³` (Sections 1–2).
- [`Papers/arxiv_2202_00281/KazdanWarner.lean`](Papers/arxiv_2202_00281/KazdanWarner.lean):
  `W^{2,2}(ℝ)` existence and uniqueness (`Theorem 1`), pointwise maximum-principle bounds
  (`Lemma 1`), energy identity (`Lemma 2`, equation `(10)`), uniform `W^{2,2}(ℝ)` estimates
  (`Lemma 3`), mapping into `L²(ℝ)` (`Lemma 4`), and Fredholm regularity of the linearization
  (`Proposition 1`) for `∂_s^2 ρ = 1 - e^{-ρ} - b` (equation `(6)`) on `ℝ` (Section 3).
- [`Papers/arxiv_2202_00281/KazdanWarnerSmooth.lean`](Papers/arxiv_2202_00281/KazdanWarnerSmooth.lean):
  Unconditional smooth `H¹(ℝ) ∩ C_0(ℝ)` existence, uniqueness, nonnegativity, and `H¹(ℝ)`
  membership (`existsUnique_kazdanWarner_smooth`, `memLp_of_kazdanWarner_smooth`) for
  `∂_s^2 ρ = 1 - e^{-ρ} - b` for all nonnegative `b ∈ C^∞(ℝ) ∩ L¹(ℝ)` without `b ∈ L²(ℝ)`
  (Sections 3–4).
- [`Papers/arxiv_2202_00281/ModuliSpaces.lean`](Papers/arxiv_2202_00281/ModuliSpaces.lean):
  Free loop space `ℒ = C^∞(S¹, N)`, cylinder space `C^∞(ℝ × S¹, N)`, Cartan/Stokes variational
  identity `∂_s ∫₀¹ u_s^* θ = ∫₀¹ dθ(∂_s u, ∂_t u) dt`, Rabinowitz gradient flow moduli space
  `ℳ₁` (equation `(3)`), and constrained area gradient flow moduli space `ℳ₂` (equation `(4)`)
  (Sections 1 and 4).
- [`Papers/arxiv_2202_00281/PsiMap.lean`](Papers/arxiv_2202_00281/PsiMap.lean): Radial shift
  `shiftAngle`, Riemannian Cauchy–Schwarz inequality for `ω(·, J_t ·)`, asymptotic decay
  `lim_{s → ±∞} σ_u(s) = 0`, slice energy identity, and the forward map `psiMap : ℳ₁ → ℳ₂`
  (Section 1).
- [`Papers/arxiv_2202_00281/PhiMap.lean`](Papers/arxiv_2202_00281/PhiMap.lean): Lagrange
  multiplier area formula `τ(s) = ∫₀¹ v_s^* λ` (`Lemma 5`), area slope
  `b_v(s) = ∂_s ∫₀¹ v_s^* λ` with `‖b_v‖_{L¹} = E(v)`, and the unconditional inverse map
  `phiMap : ℳ₂ → ℳ₁` (Section 4).
- [`Papers/arxiv_2202_00281/MainTheorem.lean`](Papers/arxiv_2202_00281/MainTheorem.lean): Proof
  that `Φ` and `Ψ` are mutual inverses (`psi_comp_phi`, `phi_comp_psi`) and unconditional
  `Theorem A` bijectivity (`theoremAEquiv`, `theorem_A_bijection`) on `ℳ₁ ↔ ℳ₂`
  (Section 5, `Theorem 2`).
- [`Papers/arxiv_2202_00281/SymmetriesAndAdditivity.lean`](Papers/arxiv_2202_00281/SymmetriesAndAdditivity.lean):
  `O(2) ⋉ ℕ` symmetries on `ℒ` and `ℒ × ℝ`, transformation laws for `𝒜^H` and `𝔞^H`,
  `W^{1,2}(S¹, N)` loop space `PiecewiseSmoothLoop`, loop concatenation `u # v`, Chas–Sullivan
  additivity `𝔞^H(u # v) = 𝔞^H(u) + 𝔞^H(v)`, and the multiplier obstruction for `𝒜^H`
  (Appendix A).
- [`PaperLib/Analysis/Sobolev/RealLineElliptic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/RealLineElliptic.lean):
  Shared whole-line Sobolev `H¹(ℝ)` / `H²(ℝ)` continuous representatives, decay at `±∞`, Agmon
  bounds, local Rellich compactness, Fredholmness of `ξ ↦ ξ'' - V ξ`, and `C¹` Nemytskii calculus.

## Source-to-Lean Correspondence

| Source Reference (`arXiv:2202.00281v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, equation `(3)` | `IsRabinowitzFlowSol`, `rabinowitzEnergy`, `ModuliSpace1` |
| Section 1, equation `(4)` | `IsConstrainedAreaFlowSol`, `constrainedAreaEnergy`, `ModuliSpace2` |
| Section 1, `σ_u(s)` & `Ψ : ℳ₁ → ℳ₂` | `shiftAngle`, `tendsto_shiftAngle_atTop`, `tendsto_shiftAngle_atBot`, `psiMap` |
| Section 1, `Theorem A` | `theoremAEquiv`, `theorem_A_bijection` |
| Section 2, equation `(5)` & SFT-like `J_t` | `symplectizationOmega`, `symplectizationHam`, `symplectizationHamField`, `IsSFTLikeFamily`, `stdSFTLikeFamily` |
| Section 3, `Theorem 1` (equation `(6)`) | `IsKazdanWarnerSol`, `kazdanWarner_unique`, `contDiff_h2ContCLM_of_isKazdanWarnerSol`, `existsUnique_kazdanWarner`, `exists_smooth_integrable_not_memLp_two_not_isKazdanWarnerSol`, `existsUnique_kazdanWarner_smooth`, `memLp_of_kazdanWarner_smooth` |
| Section 3, `Lemma 1` | `kazdanWarner_nonneg`, `kazdanWarner_le_max`, `kazdanWarner_smooth_unique`, `kazdanWarner_smooth_nonneg` |
| Section 3, `Lemma 2` (equation `(10)`) | `kazdanWarner_energy_identity` |
| Section 3, `Lemma 3` | `kazdanWarnerBoundConst`, `exists_continuous_kazdanWarner_w22_bound` |
| Section 3, `Lemma 4` | `kazdanWarnerMap`, `kazdanWarnerMap_ae` |
| Section 3, `Proposition 1` | `kazdanWarnerDerivCLM`, `hasStrictFDerivAt_kazdanWarnerMap`, `kazdanWarnerDerivCLE`, `fderiv_kazdanWarnerMap_isCLE` |
| Section 4, `Lemma 5` | `lagrangeMultiplier_eq_area` |
| Section 4, `b_v` & `Φ : ℳ₂ → ℳ₁` (equation `(16)`) | `areaSlope`, `areaSlope_eq_sliceEnergy`, `integral_areaSlope_eq_energy`, `phiRadius`, `phiMap` |
| Section 5, `Theorem 2` | `psi_comp_phi`, `phi_comp_psi` |
| Appendix A (`O(2) ⋉ ℕ` & Chas–Sullivan) | `PiecewiseSmoothLoop`, `loopReparam`, `loopReverse`, `loopIterate`, `rabinowitzAction_reparam`, `rabinowitzAction_reverse`, `rabinowitzAction_iterate`, `restrictedAreaAction_reparam`, `restrictedAreaAction_reverse`, `restrictedAreaAction_iterate`, `loopConcat`, `restrictedAreaActionPW_loopConcat`, `not_exists_rabinowitzActionPW_loopConcat_multiplier` |
