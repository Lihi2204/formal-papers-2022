# Avoidance of the Lavrentiev Gap for One-Dimensional Non-Autonomous Functionals with State Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carlo Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional non
autonomous functionals with state constraints* (`arXiv:2201.07222v1`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
extra axioms.

## Source & Attribution

- **Title**: *Avoidance of the Lavrentiev gap for one-dimensional non autonomous functionals with
  state constraints*
- **Author(s)**: Carlo Mariconda
- **Copyright**: Copyright © 2022 Carlo Mariconda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07222 (`arXiv:2201.07222v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All declarations live in `namespace Papers.arxiv_2201_07222` and are exported through
`Papers/arxiv-2201.07222.lean`. The formalization covers every compiled definition, assumption,
lemma, proposition, theorem, corollary, remark, and example in `Lavrentiev_1DIM_CONVEX2.tex`
(Sections 2–6), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2**: Basic assumptions on factored Lagrangians `Λ(s, z, v) Ψ(s, z)`, `W^{1,p}` and
  Lipschitz admissible classes with state constraints, Lavrentiev gap and phenomenon definitions,
  Remark 2.2 (including Lipschitz infimum approximation and energy convergence `F(y_h) → F(y)`
  from gap avoidance under lower semicontinuity), Condition (S), Structure Assumptions `(S₀)` and
  `(A_c)`, radial/perspective convexity and subdifferentials, distance-like functions and
  well-inside subsets, Condition (D), Manià's example (Example 2.3), and linear growth from below
  (Lemma 2.15).
- **Section 3**: Uniform boundary divergence `(L_{y,Λ})`, Theorem 3.2 (Claims 1 and 2, plus
  terminal-endpoint counterpart and Remarks 3.3–3.5), Corollary 3.6 (Claims 1–3, including both
  initial- and terminal-endpoint counterparts), Remarks 3.7–3.8, and Corollary 3.9 (real-valued case
  for two-endpoint, initial-endpoint, and terminal-endpoint problems).
- **Section 4**: Perspective subgradient bounds (Lemma 4.1), Lebesgue change of variables for
  monotone absolutely continuous reparametrizations (Proposition 4.2), `L¹`/`Lᵖ` reparametrization
  approximation (Lemma 4.3), and the complete speed-reparametrization proof of Theorem 3.2.
- **Section 5**: Alberti's autonomous convex state-and-velocity-constrained example (Example 5.1,
  Parts a–d) and the constructive speed reparametrization and energy divergence for Manià's
  example (Example 5.2).
- **Section 6**: Growth condition `(M_B^t)` along `y`, direct `(M_B^t)` Theorem 3.2 gap avoidance
  (`GrowthMBtGap.lean`), derivation of `(M_B^t)` from `(B^w_{y,Λ})` and `(B'_{y,Λ})` with
  non-degenerate `ℝ²` witnesses (`GrowthMBtWitnesses.lean`), the differentiable-velocity
  Theorem 3.2 counterparts and velocity-Lipschitz growth criterion with sharpness witnesses
  (Remark 6.1(1)–(2)), finite-sum factored Lagrangian extensions `∑_{i=1}^M Λ_i Ψ_i` of Theorem 3.2
  and Corollary 3.6 (`FiniteSumExtension.lean`, `FiniteSumTwoEndpoint.lean`,
  `FiniteSumPhenomenon.lean`; Remark 6.1(3)), and explicit `ℝ²` non-degenerate joint witnesses
  (`Witnesses.lean`). The controlled-linear optimal control extension `z' = b(z) v` mentioned in
  Remark 6.1(3) (`Lavrentiev_1DIM_CONVEX2.tex:1588`) is explicitly deferred by the source paper to
  a forthcoming article `[CM6]` without a formal statement or hypotheses in `arXiv:2201.07222v1`.

## Formalization Notes

Each formalization divergence or hypothesis refinement relative to `Lavrentiev_1DIM_CONVEX2.tex`
(`arXiv:2201.07222v1`) is documented below alongside its compiling counterexample and sharp repair:

1. **Section 2.6, Remark 2.5 (`Lavrentiev_1DIM_CONVEX2.tex:480–481`): radial boundary points in `∂_r Λ`**
   - Remark 2.5 asserts that radial convexity `(A_c)` yields a nonempty convex subdifferential
     `∂_r Λ(s, z, r v)_{r=1}` for every `(s, z, v) ∈ Dom(Λ)`. At radial boundary points where
     `(1 + δ) • v ∉ Dom(Λ)` for every `δ > 0`, a convex extended-valued function can have an
     infinite vertical slope (`Papers.arxiv_2201_07222.exists_empty_radialSubdiff_on_dom_boundary`
     in `RadialSubgradient.lean`, using `Λ(s, z, w) = 1 - √(1 - w₀)` on `w₀ ≤ 1`).
   - Sharp repair: `nonempty_radialSubdiff_of_lt_top` and `nonempty_perspectiveSubdiff_of_lt_top`
     require the radial-interior hypothesis `v = 0 ∨ ∃ δ > 0, Λ(s, z, (1 + δ) • v) < ⊤`
     (`RadialSubgradient.lean`), which covers all interior points invoked in Lemma 4.1.

2. **Section 2.8, Lemma 2.15 (`Lavrentiev_1DIM_CONVEX2.tex:584–592`, `631`, `809`, `820`, `1573`): `‖y‖₁` written for `‖y'‖₁`**
   - Under linear growth from below `Λ(s, z, v) ≥ α |v| - d` and `Ψ(s, z) ≥ m_{y,Ψ} > 0`, the
     printed statement writes `‖y‖₁ ≤ (F(y) + m_{y,Ψ} d (T - t)) / (m_{y,Ψ} α)` (and the same
     notation recurs in `(B'_{y,Λ})`, Corollary 3.6(3), and Remark 6.1(1)), whereas the proof
     bounds `∫_t^T |y'(s)| ds` and combines it with `|y(s)| ≤ |y(t)| + ∫_t^T |y'(u)| du`.
   - Counterexample & sharp repair: `Papers.arxiv_2201_07222.exists_counterexample_printed_lemma_linbelow`
     (`DistanceAndGrowth.lean`) takes `y ≡ e₀` on `[0, 1]` with `Λ = ‖v‖`, `Ψ = 1` (`F(y) = 0`,
     `‖y‖₁ = 1`). `integral_norm_deriv_le_of_hasLinearGrowthBelow` bounds `‖y'‖₁` and
     `norm_le_add_of_hasLinearGrowthBelow` proves the resulting uniform state bound.

3. **Section 3.1 (Theorem 3.2, `Lavrentiev_1DIM_CONVEX2.tex:620–678`) and Section 3.2 (Corollaries 3.6 & 3.9, `Lavrentiev_1DIM_CONVEX2.tex:756–798, 848–863`): Condition `(S)`**
   - Condition `(S)` (Section 2.5, Eq. (2.3)) is omitted from the printed statements of Theorem 3.2,
     Corollary 3.6, and Corollary 3.9, though Remark 3.5 and Step `xvi` of Section 4.3 explicitly
     invoke Condition `(S)`.
   - Counterexamples & sharp repair: `Papers.arxiv_2201_07222.exists_counterexample_omitted_conditionS`
     (`ManiaExamples.lean`) and `Papers.arxiv_2201_07222.not_noLavrentievGapAt_mania_oneEndpoint`
     (`LavrentievGap.lean`) show that Manià's Lagrangian satisfies all printed hypotheses of
     Theorem 3.2 (Claims 1–2), Corollary 3.6 (Claims 1–2), and Corollary 3.9, fails Condition `(S)`,
     and exhibits a Lavrentiev gap in both the two-endpoint and one-endpoint problems. Restoring
     `HasConditionSOn p t T Λ` recovers Theorem 3.2 (`LavrentievGap.lean`) and Corollaries 3.6 and
     3.9 (`LavrentievPhenomenon.lean`).

4. **Section 3.1, Remark 3.5 (`Lavrentiev_1DIM_CONVEX2.tex:730`): openness on `I × y(I) × ℝⁿ` vs. ambient `I × ℝⁿ × ℝⁿ`**
   - Remark 3.5 states that for `dist_e`, Hypothesis `(B'_{y,Λ})` and Condition `(D)` hold if
     `Dom(Λ)` is open in `I × y(I) × ℝⁿ` and `Λ` is bounded on relatively compact subsets of
     `Dom(Λ)` in `I × y(I) × ℝⁿ`. While compact-subset boundedness yields `(B'_{y,Λ})`
     (`bddOn_wellInside_euclidDistLike_of_bddOn_compact` in `LavrentievGap.lean`), Condition `(D)`
     requires `Dom(Λ)` to be open in the ambient strip `I × ℝⁿ × ℝⁿ` rather than only in
     `I × y(I) × ℝⁿ`: `Papers.arxiv_2201_07222.exists_open_along_graph_not_hasConditionDOn`
     (`DistanceAndGrowth.lean`) takes `Λ(s, z, v) = if z = 0 then 0 else ⊤` along `y ≡ 0`, while
     `hasConditionDOn_euclidDistLike_of_isOpen_subspace` establishes Condition `(D)` under ambient
     `I × ℝⁿ × ℝⁿ` openness.

5. **Section 4.1, Lemma 4.1 (Eq. (4.1), `Lavrentiev_1DIM_CONVEX2.tex:891–950`) and Section 6 (`1573–1587`): interior velocity radius `λ₁ < λ` and `HasVelTriangleOn`**
   - Boundedness of `Λ` on well-inside subsets of `I × K × B_λ` does not keep perturbed velocities
     `(1 + δ) v` inside `B_λ` as `|v| → λ⁻`, and an arbitrary distance-like function `d` without
     the velocity-shift triangle inequality (`HasVelTriangleOn`) can jump across fibers when
     `ambientDomCompl ≠ ∅`.
   - Counterexamples & sharp repair: `Papers.arxiv_2201_07222.exists_counterexample_printed_lemma_M`
     and `Papers.arxiv_2201_07222.exists_counterexample_lemma_M_without_velTriangle`
     (`SubgradientBounds.lean`). Restricting to any `0 < lam₁ < lam` and requiring
     `HasVelTriangleOn t T d` in the extended-valued case restores Lemma 4.1
     (`SubgradientBounds.lean`), the `(M_B^t)` derivation in `GrowthMBt.lean`, and
     `FurtherDevelopments.lean` (note both `euclidDistLike` and `velDistLike` satisfy
     `HasVelTriangleOn`, and Theorem 3.2 Claim 2, Corollary 3.6 Claims 2–3, `DiffVelGap.lean`, and
     `FiniteSumTwoEndpoint.lean` require no `HasVelTriangleOn` assumption by transferring boundary
     divergence to `velDistLike`).

6. **Section 4.2, Lemma 4.3 (`Lavrentiev_1DIM_CONVEX2.tex:959–978`): uniform Lipschitz constant vs. `(‖ψ_ν‖_∞)_ν` boundedness**
   - Every bijection `ψ_ν : [t, T] → [t, T]` automatically satisfies `‖ψ_ν‖_∞ ≤ max(|t|, |T|)`,
     providing no uniform bound on `ψ_ν' = (φ_ν' ∘ ψ_ν)⁻¹`, whereas line 976 of the proof invokes a
     uniform Lipschitz constant `K` (`φ_ν' ≥ 1 / K > 0` a.e.).
   - Counterexample & sharp repair: `Papers.arxiv_2201_07222.exists_counterexample_printed_lemma_approx100`
     constructs smooth diffeomorphisms `φ_ν → id` uniformly on `[0, 1]` with `f(s) = s^{-3/4} ∈ L¹`
     and `‖f ∘ φ_ν - f‖_{L¹} → +∞`; `tendsto_L1_comp_of_uniform_lipschitz_inv` and
     `tendsto_eLpNorm_comp_sub_of_uniform_lipschitz_inv` (`ReparamApproximation.lean`) prove the
     `L¹`/`Lᵖ` result under a uniform Lipschitz constant `K`.

7. **Section 5, Example 5.1 (`Lavrentiev_1DIM_CONVEX2.tex:1449–1520`): lower semicontinuity at `z = 1` and Parts b), d)**
   - The formula defines `Λ(s, z, v) = 0` for `z ∈ [0, 1[` and `v ≤ q(z)` (`albertiLagStrict`),
     which omits `{z = 1}` and fails lower semicontinuity at `(1, 0)`
     (`not_lowerSemicontinuous_albertiLagStrict` in `AlbertiExample.lean`), whereas closing `{z = 1}`
     (`albertiLag`, matching Figure 2) yields `lowerSemicontinuous_albertiLag`; all Parts a)–d)
     are proved for both `albertiLag` and `albertiLagStrict`.
   - In Part b), the `0 < λ ≤ y'(0)` choice refers to `(B^w_{y,Λ})` rather than `(B'_{y,Λ})` (both
     hold since `Λ ≡ 0` on `Dom(Λ)`).
   - In Part d) (line 1507), `φ_ν([0, 1]) = [τ_ν, 1]` corresponds to the inverse image
     `ψ_ν([0, 1]) = [τ_ν, 1]` (`image_albertiPsiInv_Icc` in `AlbertiReparam.lean`, valid for `1 ≤ ν`),
     and `albertiPhi_switch_albertiScalar_nonpos` / `albertiPhi_switch_albertiScalar_neg_of_three_fifths`
     witness `φ_ν(t_ν) ≤ 0` when `1 / 2 < ν ≤ 1 / √2` for `y(s) = 1 - √(1 - s)`.

8. **Section 6, Remark 6.1(1)–(2) (Eqs. (6.1)–(6.2), `Lavrentiev_1DIM_CONVEX2.tex:1573–1587`): perspective subdifferential, `∀ ρ > 0`, and `Dv(v)`**
   - Line 1573 writes `P(s, z, v) ∈ ∂_r Λ(s, z, r v)_{r=1}` (`radialSubdiff`) for the perspective
     subdifferential `∂_μ [μ Λ(s, z, v / μ)]_{μ=1}` (`perspectiveSubdiff`, related via `P = Λ - Q`
     in `mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff`), and introduces Eq. (6.1)
     existentially (*"for some ... `ρ > 0`"*), which becomes vacuous on domains of finite
     `d`-radius (`Papers.arxiv_2201_07222.exists_counterexample_weak_MBt` in
     `GrowthMBtWitnesses.lean`). `HasGrowthConditionMBt` (`GrowthMBt.lean`) requires `∀ ρ > 0`.
   - Line 1587 writes `L(s, z, v) - D_v Λ(s, z, v)` for `Λ(s, z, v) - D_v Λ(s, z, v)(v)`, matching
     the Euclidean gradient dot product in the same sentence (`DiffVelGap.lean`).

9. **Section 5, Example 5.2 (`Lavrentiev_1DIM_CONVEX2.tex:1567`): strict inequality `68 ν^{3/2} / (945 √3) < F(y_ν)`**
   - Line 1567 prints `F(y_ν) ≥ ∫_0^1 (y_ν^3(s) - s)^2 (y_ν'(s))^6 ds = 68 ν^{3/2} / (945 √3)`.
     The value `68 ν^{3/2} / (945 √3)` is the exact integral over the initial linear segment
     `[0, s₀(ν)]`, whereas for `ν ≥ 2` we have `s₀(ν) < 1` and strictly positive integrand on
     `(s₀(ν), 1)`, so the `[0, 1]` integral strictly exceeds `68 ν^{3/2} / (945 √3)`.
   - `factoredEnergy_maniaReparam_ge` (`ManiaReparam.lean`) proves `≤` and
     `factoredEnergy_maniaReparam_gt` proves the strict inequality `<` for every `ν ≥ 2`, while
     `tendsto_factoredEnergy_maniaReparam_atTop` still gives `F(y_{k+2}) → +∞`.

## Module Map

| Module | Contents | Paper Sections |
| --- | --- | --- |
| `Papers/arxiv-2201.07222.lean` | Public umbrella exporting all 22 submodules | All |
| `Papers/arxiv-2201.07222/Defs.lean` | `W^{1,p}` / Lipschitz classes, factored energy, Condition (S), Structure Assumptions, Lavrentiev gap & phenomenon | Sec. 2.1–2.6 |
| `Papers/arxiv-2201.07222/DistanceAndGrowth.lean` | Distance-like functions (`euclidDistLike`, `velDistLike`), well-inside subsets, Condition (D), boundary divergence, linear growth from below (Lemma 2.15) + counterexamples | Sec. 2.7–2.8, 3.1 |
| `Papers/arxiv-2201.07222/RadialSubgradient.lean` | Radial vs. perspective convexity, radial/perspective subdifferentials, differentiable velocity identity, boundary emptiness witness | Sec. 2.6, 4.3, 6 |
| `Papers/arxiv-2201.07222/SubgradientBounds.lean` | `HasVelTriangleOn`, Lemma 4.1 perspective subgradient bounds, high/low-speed inequalities, and two sharpness counterexamples | Sec. 4.1, 4.3, 6 |
| `Papers/arxiv-2201.07222/ManiaExamples.lean` | Manià's example (Example 2.3), right-endpoint avoidance, and Condition (S) omission counterexample | Sec. 2.4, 3.1–3.2 |
| `Papers/arxiv-2201.07222/ManiaReparam.lean` | Velocity/state factorization and constructive speed reparametrization with `W^{1,1}` convergence and energy blowup (Example 5.2) | Sec. 5 (Ex. 5.2) |
| `Papers/arxiv-2201.07222/ChangeOfVariables.lean` | Proposition 4.2 change of variables and AC speed-reparametrization calculus toolkit | Sec. 4.2, 4.3 |
| `Papers/arxiv-2201.07222/ReparamApproximation.lean` | Repaired `L¹`/`Lᵖ` Lemma 4.3 and smooth counterexample to printed `(‖ψ_ν‖_∞)_ν` | Sec. 4.2 |
| `Papers/arxiv-2201.07222/ReparamEngine.lean` | Shared three-regime speed-reparametrization `W^{1,p}` convergence and abstract multiplicative energy upper-bound engine | Sec. 4.3, 6 |
| `Papers/arxiv-2201.07222/LavrentievGap.lean` | Theorem 3.2 (Claims 1 and 2), terminal-endpoint counterpart, Remarks 3.3–3.5, and Claim 1 Manià sharpness | Sec. 3.1, 4.3 |
| `Papers/arxiv-2201.07222/LavrentievPhenomenon.lean` | Corollary 3.6 (Claims 1–3, initial/terminal/two-endpoint), Remarks 3.7–3.8, and Corollary 3.9 (real-valued case) | Sec. 3.2 |
| `Papers/arxiv-2201.07222/AlbertiExample.lean` | Alberti's example setup, lower semicontinuity analysis at `z = 1`, and Part a) two-endpoint Lavrentiev phenomenon | Sec. 5 (Ex. 5.1a) |
| `Papers/arxiv-2201.07222/AlbertiReparam.lean` | Alberti's example Parts b)–d): Theorem 3.2 checks, failure of `(L_{y,Λ})`, one-endpoint avoidance, and explicit Lipschitz family `y_ν` | Sec. 5 (Ex. 5.1b–d) |
| `Papers/arxiv-2201.07222/GrowthMBt.lean` | Remark 2.2 energy convergence & infimum approximation, Growth Condition `(M_B^t)`, and `(B^w_{y,Λ}) ∧ (B'_{y,Λ}) → (M_B^t)` | Sec. 2.4, 6 (Rem. 6.1(1)) |
| `Papers/arxiv-2201.07222/GrowthMBtGap.lean` | Direct `(M_B^t)` two-endpoint Theorem 3.2 gap avoidance | Sec. 6 (Rem. 6.1(1)) |
| `Papers/arxiv-2201.07222/GrowthMBtWitnesses.lean` | Existential-`ρ` counterexample (`exists_counterexample_weak_MBt`) and `ℝ²` radially convex `(M_B^t)` witness | Sec. 6 (Rem. 6.1(1)) |
| `Papers/arxiv-2201.07222/DiffVelGap.lean` | Perspective derivative bounds and differentiable-velocity Theorem 3.2 counterparts without `(A_c)` | Sec. 6 (Rem. 6.1(2)) |
| `Papers/arxiv-2201.07222/FurtherDevelopments.lean` | Bounded well-inside velocity-Lipschitz `(M_B^t)` criterion, sharpness counterexample (`1 + sin² v₀`), and non-convex extended-valued witness | Sec. 6 (Rem. 6.1(2)) |
| `Papers/arxiv-2201.07222/FiniteSumExtension.lean` | Finite-sum factored energy `∑_{i=1}^M Λ_i Ψ_i`, predicates, and one-endpoint gap avoidance | Sec. 6 (Rem. 6.1(3)) |
| `Papers/arxiv-2201.07222/FiniteSumTwoEndpoint.lean` | Common slowdown set and two-endpoint finite-sum extension of Theorem 3.2 Claim 2 | Sec. 6 (Rem. 6.1(3)) |
| `Papers/arxiv-2201.07222/FiniteSumPhenomenon.lean` | Finite-sum extensions of Corollary 3.6 Claims 1–3 (initial, terminal, two-endpoint, and linear-growth criteria) | Sec. 6 (Rem. 6.1(3)) |
| `Papers/arxiv-2201.07222/Witnesses.lean` | Explicit `ℝ²` non-degenerate joint witnesses inhabiting Remark 6.1(2) differentiable-velocity and Remark 6.1(3) finite-sum hypotheses | Sec. 6 (Rem. 6.1(2)–(3)) |
