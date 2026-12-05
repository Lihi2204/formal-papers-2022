# The Gradient Flow Equation of Rabinowitz Action Functional in a Symplectization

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
  `Lemma 3.4`, and lines 354–355 in the proof of `Lemma 3.5` that `ℱ_b(ρ) ∈ L²(ℝ)`),
  `arXiv:2202.00281v1`.
- **Note**: The source assumes `b : ℝ → [0, ∞)` is smooth and satisfies `‖b‖_{L¹} < ∞`,
  and states that smoothness together with finite `L¹(ℝ)`-norm implies `‖b‖_{L²} < ∞`. On the
  unbounded domain `ℝ`, `C^∞(ℝ) ∩ L¹(ℝ)` is not contained in `L²(ℝ)`: a sum of smooth compactly
  supported spikes of amplitude `n` and width `~ n⁻³` centered at `s = n` (`n ≥ 1`) has
  `∫ b ds ≍ ∑ n⁻² < ∞` but `∫ b² ds ≍ ∑ n⁻¹ = ∞`. Furthermore, if `ρ ∈ W^{2,2}(ℝ)` solved
  `∂_s^2 ρ = 1 - e^{-ρ} - b`, then `b = 1 - e^{-ρ} - ∂_s^2 ρ` would necessarily lie in `L²(ℝ)`,
  so no `W^{2,2}(ℝ)` solution can exist when `b ∉ L²(ℝ)`.
- **Lean counterexample**:
  ```lean
  import Mathlib.Analysis.SpecialFunctions.ExpDeriv
  import Mathlib.MeasureTheory.Integral.Bochner.Basic
  import Papers.arxiv_2202_00281.KazdanWarner

  open MeasureTheory Papers.arxiv_2202_00281

  -- Any `W^{2,2}(ℝ)` solution of `∂_s^2 ρ = 1 - e^{-ρ} - b` forces `b ∈ L²(ℝ)`.
  example {b : ℝ → ℝ} (hb_nonneg : ∀ s, 0 ≤ b s)
      {ρ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2} (hρ : IsKazdanWarnerSol b ρ) :
      MemLp b 2 volume := by
    have h1 : MemLp (fun s : ℝ ↦ iteratedDeriv 2 (RealLineElliptic.h2ContCLM ρ) s) 2 volume := by
      refine (Lp.memLp (TauCeti.h2SecondDerivL ρ)).ae_eq ?_
      filter_upwards [h2SecondDerivL_ae_eq_of_contDiff_two hρ.contDiff] with s hs
      exact hs
    have h2 : MemLp (fun s : ℝ ↦ 1 - Real.exp (-RealLineElliptic.h2ContCLM ρ s)) 2 volume := by
      refine (Lp.memLp (TauCeti.h2ValueL ρ)).mono'
        (continuous_const.sub (Real.continuous_exp.comp
          (RealLineElliptic.h2ContCLM ρ).continuous.neg)).aestronglyMeasurable ?_
      filter_upwards [(RealLineElliptic.h2ContCLM_ae_eq ρ).symm] with t ht
      have hnn_t : 0 ≤ RealLineElliptic.h2ContCLM ρ t := kazdanWarner_nonneg hb_nonneg hρ t
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -RealLineElliptic.h2ContCLM ρ t ≤ 0)]),
        ht]
      linarith [Real.add_one_le_exp (-RealLineElliptic.h2ContCLM ρ t)]
    have heq : b = fun s : ℝ ↦
        (1 - Real.exp (-RealLineElliptic.h2ContCLM ρ s)) -
          iteratedDeriv 2 (RealLineElliptic.h2ContCLM ρ) s := by
      ext s
      linarith [hρ.iteratedDeriv_two s]
    rw [heq]
    exact h2.sub h1
  ```
- **Amended declarations**: `exists_continuous_kazdanWarner_w22_bound` (`Lemma 3.4`),
  `kazdanWarnerMap` (`Lemma 3.5`), and `existsUnique_kazdanWarner` (`Theorem 3.1`) in
  [`Papers/arxiv_2202_00281/KazdanWarner.lean`](Papers/arxiv_2202_00281/KazdanWarner.lean), and
  `phiRadius` and `phiMap` in
  [`Papers/arxiv_2202_00281/PhiMap.lean`](Papers/arxiv_2202_00281/PhiMap.lean), include the
  explicit hypothesis `MemLp b 2 volume`.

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
`Quot.sound`), with two explicit clarifications recorded in
`## Formalization Notes`:

1. The radial shift angle `σ_u(s)` normalizing `∫₀¹ H(σ_u(s)_* u(s, t)) dt = 0` is formalized
   with the corrected `+ 1` sign `σ_u(s) = -ln (∫₀¹ H(u(s, t)) dt + 1)` (`shiftAngle`), rather
   than `-ln (∫₀¹ H(u(s, t)) dt - 1)` printed in Sections 1 and 5.
2. In Section 3 (`Theorem 3.1`, `Lemma 3.4`, `Lemma 3.5`) and Section 4 (`Φ : ℳ₂ → ℳ₁`),
   square-integrability `b ∈ L²(ℝ)` (`MemLp b 2 volume`) is stated explicitly alongside
   smoothness and `b ∈ L¹(ℝ)` because smooth `L¹(ℝ)` functions on unbounded `ℝ` need not belong
   to `L²(ℝ)`. Consequently, `Theorem A` (`theorem_A_equiv`, `theorem_A_bijection`) establishes
   the bijection between `{x ∈ ℳ₁ : b_{Ψ(x)} ∈ L²(ℝ)}` and `{v ∈ ℳ₂ : b_v ∈ L²(ℝ)}`.

## Module Overview

- [`Papers/arxiv_2202_00281.lean`](Papers/arxiv_2202_00281/): Root module re-exporting all
  paper modules.
- [`Papers/arxiv_2202_00281/Symplectization.lean`](Papers/arxiv_2202_00281/Symplectization.lean):
  Symplectization `(ℝ × M, ω = d(e^r α))`, radial Hamiltonian `H(r, x) = e^r - 1` (equation `(5)`),
  Hamiltonian vector field `X_H = (0, R_α)`, `ℝ`-translation action `rShift`, SFT-like almost
  complex structure families `IsSFTLikeFamily`, and an explicit witness `stdSFTLikeFamily` on
  `ℝ × ℝ³` (Sections 1–2).
- [`Papers/arxiv_2202_00281/KazdanWarner.lean`](Papers/arxiv_2202_00281/KazdanWarner.lean):
  Existence and uniqueness (`Theorem 3.1`), pointwise maximum-principle bounds (`Lemma 3.2`),
  energy identity (`Lemma 3.3`, equation `(10)`), uniform `W^{2,2}(ℝ)` estimates (`Lemma 3.4`),
  mapping into `L²(ℝ)` (`Lemma 3.5`), and Fredholm regularity of the linearization
  (`Proposition 3.6`) for `∂_s^2 ρ = 1 - e^{-ρ} - b` (equation `(6)`) on `ℝ` (Section 3).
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
  multiplier area formula `τ(s) = ∫₀¹ v_s^* λ` (`Lemma 4.1`), area slope
  `b_v(s) = ∂_s ∫₀¹ v_s^* λ` with `‖b_v‖_{L¹} = E(v)`, and the inverse map `phiMap : ℳ₂ → ℳ₁`
  (Section 4).
- [`Papers/arxiv_2202_00281/MainTheorem.lean`](Papers/arxiv_2202_00281/MainTheorem.lean): Proof
  that `Φ` and `Ψ` are mutual inverses (`psi_comp_phi`, `phi_comp_psi`) and `Theorem A`
  bijectivity (`theorem_A_equiv`, `theorem_A_bijection`) (Section 5, `Theorem 5.1`).
- [`Papers/arxiv_2202_00281/SymmetriesAndAdditivity.lean`](Papers/arxiv_2202_00281/SymmetriesAndAdditivity.lean):
  `O(2) ⋉ ℕ` symmetries on `ℒ` and `ℒ × ℝ`, transformation laws for `𝒜^H` and `𝔞^H`, loop
  concatenation `u # v`, Chas–Sullivan additivity `𝔞^H(u # v) = 𝔞^H(u) + 𝔞^H(v)`, and the
  multiplier obstruction for `𝒜^H` (Appendix A).
- [`PaperLib/Analysis/Sobolev/RealLineElliptic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/RealLineElliptic.lean):
  Shared whole-line Sobolev `H¹(ℝ)` / `H²(ℝ)` continuous representatives, decay at `±∞`, Agmon
  bounds, local Rellich compactness, Fredholmness of `ξ ↦ ξ'' - V ξ`, and `C¹` Nemytskii calculus.

## Source-to-Lean Correspondence

| Source Reference (`arXiv:2202.00281v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, equation `(3)` | `IsRabinowitzFlowSol`, `rabinowitzEnergy`, `ModuliSpace1` |
| Section 1, equation `(4)` | `IsConstrainedAreaFlowSol`, `constrainedAreaEnergy`, `ModuliSpace2` |
| Section 1, `σ_u(s)` & `Ψ : ℳ₁ → ℳ₂` | `shiftAngle`, `tendsto_shiftAngle_atTop`, `tendsto_shiftAngle_atBot`, `psiMap` |
| Section 1, `Theorem A` | `theorem_A_equiv`, `theorem_A_bijection` |
| Section 2, equation `(5)` & SFT-like `J_t` | `symplectizationOmega`, `symplectizationHam`, `symplectizationHamField`, `IsSFTLikeFamily`, `stdSFTLikeFamily` |
| Section 3, `Theorem 3.1` (equation `(6)`) | `IsKazdanWarnerSol`, `kazdanWarner_unique`, `contDiff_h2ContCLM_of_isKazdanWarnerSol`, `existsUnique_kazdanWarner` |
| Section 3, `Lemma 3.2` | `kazdanWarner_nonneg`, `kazdanWarner_le_max` |
| Section 3, `Lemma 3.3` (equation `(10)`) | `kazdanWarner_energy_identity` |
| Section 3, `Lemma 3.4` | `kazdanWarnerBoundConst`, `exists_continuous_kazdanWarner_w22_bound` |
| Section 3, `Lemma 3.5` | `kazdanWarnerMap`, `kazdanWarnerMap_ae` |
| Section 3, `Proposition 3.6` | `kazdanWarnerDerivCLM`, `hasStrictFDerivAt_kazdanWarnerMap`, `kazdanWarnerDerivCLE`, `fderiv_kazdanWarnerMap_isCLE` |
| Section 4, `Lemma 4.1` | `lagrangeMultiplier_eq_area` |
| Section 4, `b_v` & `Φ : ℳ₂ → ℳ₁` (equation `(16)`) | `areaSlope`, `areaSlope_eq_sliceEnergy`, `integral_areaSlope_eq_energy`, `phiRadius`, `phiMap` |
| Section 5, `Theorem 5.1` | `psi_comp_phi`, `phi_comp_psi` |
| Appendix A (`O(2) ⋉ ℕ` & Chas–Sullivan) | `loopReparam`, `loopReverse`, `loopIterate`, `rabinowitzAction_reparam`, `rabinowitzAction_reverse`, `rabinowitzAction_iterate`, `restrictedAreaAction_reparam`, `restrictedAreaAction_reverse`, `restrictedAreaAction_iterate`, `loopConcat`, `restrictedAreaActionPW_loopConcat`, `not_exists_rabinowitzActionPW_loopConcat_multiplier` |
