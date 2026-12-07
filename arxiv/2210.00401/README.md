# Formalization of Adenane–Avila-Vales–Avram–Halanay–Pérez (`arXiv:2210.00401`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory and benchmark bifurcation regimes in *"On a three-dimensional and two four-dimensional oncolytic viro-therapy models"* (`arXiv:2210.00401`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2210_00401`.

## Source & Attribution

- **Title**: *On a three-dimensional and two four-dimensional oncolytic viro-therapy models*
- **Author(s)**: Rim Adenane, Eric Avila-Vales, Florin Avram, Andrei Halanay, Angel G. C. Pérez
- **Copyright**: Copyright © 2022 Rim Adenane, Eric Avila-Vales, Florin Avram, Andrei Halanay, Angel G. C. Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00401 (`arXiv:2210.00401v1`); DOI: https://doi.org/10.1007/s40590-023-00534-y; Bol. Soc. Mat. Mex., 29, 63 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axiom profile**: Every declaration across all modules in `Papers.arxiv_2210_00401` depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no external axiom pillars, and no `RH`/`GRH` conditional axioms.
- **Mathematical coverage**:
  - **Shared ODE & model foundations (`Defs.lean`)**: nonnegative and positive orthants, epidemiological invariant boxes `viralDomain3` and `viroDomain`, vector fields `viralField3` and `viroField`, basic reproduction number `basicReprNumber`, critical burst threshold `bCrit`, boundary equilibria (`E_0`, `E_K`, `E_*`, `E_N`), exact Jacobians, `ContDiff ℝ 1` / `HasFDerivAt` proofs, and `Fin n → ℝ` invariance, comparison, local instability, and Routh–Hurwitz local asymptotic stability transfer lemmas built on canonical `Mathlib` and `PaperLib` ODE/polynomial carriers.
  - **Section 1–2 three-dimensional viral model (`ThreeDimModel.lean`)**: `nonnegOrthant3` and `viralDomain3` positive invariance, decoupling of `viroField` when `β_y = β_v = 0`, nondimensional `(K, γ)` rescaling, full classification of nonnegative equilibria, stability and instability of `E_0`, `E_K`, and `E_*`, explicit Routh–Hurwitz quartic `Φ(b)`, Lemma `l:bH` (`viral3Phi_existsUnique_root_gt_bCrit`, proving uniqueness of `b_H > b_0` via algebraic sign bounds without computer-algebra black boxes), Tian 2011 Lemma 3.10 equivalence and repair, and certified witness `bif11T_witness` (`b_0 = 5`, `27.76 < b_H < 27.77`, `E_*` locally asymptotically stable at `b = 10` and unstable at `b = 28`).
  - **Section 3.1–3.2 domain invariance, boundedness, and boundary equilibria (`FourDimBoundedness.lean`, `FourDimBoundary.lean`)**: `nonnegOrthant4` invariance, `(K, γ)` rescaling, `viroDomain_one_positivelyInvariant`, `viroDomain0Repaired` positive invariance and `viroDomain_zero_not_positivelyInvariant_counterexample`, eventual `limsup` bounds (`K`, `b γ K / δ`, `ζ`), `Viro_teo_413` equilibrium classification, saddle instability of `E_0`, transition of `E_K` across `R_0 = 1` (including the singular Lyapunov–Malkin analysis for `ε = 1, R_0 < 1`: instability on unrestricted `ℝ^4` vs. local Lyapunov stability on `nonnegOrthant4` and asymptotic convergence `(x, y, v) → (K, 0, 0)` via `isLocalLyapunovStableOn_viroEK_epsOne_nonnegOrthant4` and `tendsto_xyz_viroEK_epsOne_nonnegOrthant4`), and instability of `E_*` (`ε = 1`, and `ε = 0` when `y_e < y_*`).
  - **Section 4 `ε = 0` linear immune clearance (`FourDimEpsZero.lean`, `FourDimEpsZeroWitnesses.lean`)**: monic cubic `P(v)` interior equilibrium reduction (`eps0_interior_equilibrium_iff`), nonexistence for `y_e ≥ 1`, upper bound of two interior equilibria, repaired sign-change condition (`eps0_sign_changes_bound`), discriminant root formula (`eps0_discr_roots_eq`), repaired Lemma `l:lst0` (`isHurwitzStable_viroJacobian_viroEStar_epsZero_of_critDiscr_neg`, `isHurwitzStable_viroJacobian_viroEStar_epsZero_iff_sdiff_Icc`), `4 × 4` Routh–Hurwitz criterion (`routhHurwitz_fin_four_paper_form`), Jacobian determinant sign identity `det J(u) = -(ρ β_y u_3) β^2 β_v u_0 P'(u_2)`, unconditional proof of the paper's non-exchange-of-stability conjecture (`eps0_no_stability_exchange_of_two_interior_eq`, `eps0_at_most_one_stable_interior_equilibrium`), `BiifT17` threshold enclosures (`biifT17_thresholds`), bistability witnesses (`biifT17_b9_5_bistability`, `biifT17_b10_bistability`), and limit-cycle regime absence of interior equilibria or stable equilibria at `b = 23 > b_H` (`biifT17_b23_no_stable_attractor`).
  - **Section 5 `ε = 1` quadratic immune clearance (`FourDimEpsOne.lean`, `FourDimEpsOneWitnesses.lean`)**: cubic `Q(y)` reduction and bound `(0, y_b)`, upper bound of three interior equilibria, nonexistence for `R_0 ≤ 1`, `K → ∞` convergence and factorization, existence for `R_0 > 1`, uniqueness for `a_3 > 0`, discriminant classification and `a_1 < 0 < a_2, a_3 < 0` sign changes for `a_3 < 0`, `β → +∞` limits, Jacobian trace negativity (`viroJacobian_eps1_trace_neg_of_interior_eq`), certified benchmark bifurcation witnesses (`eps1_witness_b27`, `eps1_witness_b29_5`, `eps1_witness_b42`, `eps1_witness_b50`), and rational multiplicity witnesses (`eps1_witness_discr_zero_two_eq`, `eps1_witness_discr_pos_one_eq`).
- **Numerical figures, external software, and open questions**:
  - In `3.tex` (`fig5T`, `cy113D`) and `inter.tex` (`BiifT17`, `Bifx`, `map4`, `fig:P22`, `fig:PHI`, `EriB`, `Bif1x`, `LC-diag`, `fig:PG-01b`, `fig:PG-02`, `f:ppG-2LC`, `fig:PG-03`), numerical ODE trajectory plots, MatCont continuation thresholds (`b_H = 29.903443`, `b_{LC1} = 29.903500`, `b_{LC2} = 30.854713`, first Lyapunov coefficient `0.818234`), and Mathematica/MATLAB notebooks are empirical/numerical illustrations in the source paper. The formalization certifies all underlying equilibria, exact interval enclosures, Routh–Hurwitz stability, Jacobian instability, and nonexistence of stable equilibria at those parameter regimes (`bif11T_witness`, `biifT17_*`, `eps1_witness_*`).
  - The open question in `int.tex:90` (*Can chaos arise in model (1)?*) is stated as an open problem rather than a claimed theorem.
  - Localized algebraic typos, missing domain hypotheses, and swapped `ε = 0`/`ε = 1` labels in the preprint are documented with formal counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2210_00401.lean](Papers/arxiv_2210_00401/) — root export re-exporting all eight submodules.
- [Defs.lean](Papers/arxiv_2210_00401/Defs.lean) — domains, vector fields, equilibria, Jacobians, Fréchet derivatives, and `Fin n → ℝ` ODE stability/invariance lemmas.
- [ThreeDimModel.lean](Papers/arxiv_2210_00401/ThreeDimModel.lean) — 3D viral model, decoupling/rescaling, `Φ(b)`, `l:bH`, Tian 2011 Lemma 3.10, and `bif11T_witness`.
- [FourDimBoundedness.lean](Papers/arxiv_2210_00401/FourDimBoundedness.lean) — 4D orthant invariance, `viroDomain` / `viroDomain0Repaired` invariance, eventual `limsup` bounds, and `Viro_teo_413`.
- [FourDimBoundary.lean](Papers/arxiv_2210_00401/FourDimBoundary.lean) — boundary equilibrium stability/instability (`E_0`, `E_K`, `E_*`) for `ε = 0, 1` and Lyapunov–Malkin analysis of `E_K` at `ε = 1`.
- [FourDimEpsOne.lean](Papers/arxiv_2210_00401/FourDimEpsOne.lean) — `ε = 1` interior equilibrium cubic `Q(y)`, discriminant regimes, `K → ∞` factorization, and negative Jacobian trace.
- [FourDimEpsOneWitnesses.lean](Papers/arxiv_2210_00401/FourDimEpsOneWitnesses.lean) — `ε = 1` certified benchmark witnesses (`b = 27, 29.5, 42, 50`), multiplicity witnesses, and `ε = 1` discrepancy theorems.
- [FourDimEpsZero.lean](Papers/arxiv_2210_00401/FourDimEpsZero.lean) — `ε = 0` interior cubic `P(v)`, `Dis(b)` roots, Lemma `l:lst0`, quartic Routh–Hurwitz, and non-exchange of stability.
- [FourDimEpsZeroWitnesses.lean](Papers/arxiv_2210_00401/FourDimEpsZeroWitnesses.lean) — `ε = 0` discrepancy theorems and `BiifT17` threshold, bistability (`b = 9.5, 10`), and no-attractor (`b = 23`) witnesses.

## Formalization Notes

This document records localized mathematical discrepancies found while formalizing *On a three-dimensional and two four-dimensional oncolytic viro-therapy models* (`arXiv:2210.00401`, Rim Adenane, Eric Avila-Vales, Florin Avram, Andrei Halanay, Angel G. C. Pérez; Bol. Soc. Mat. Mex., 29, 63 (2023)). All entries below are localized discrepancies with formal counterexamples and repaired statements proved inside `namespace Papers.arxiv_2210_00401` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); there are no irreparably refuted headline theorems, and all downstream results are formalized under the repaired statements.

1. **Omitted `δ λ` prefactor relating `H(b)` and `Φ(b)` (`3.tex:78-82`)**:
   - *Source text*: `3.tex:78-82` states that positivity of `H(b) := Det(J) - Tr(J) M_2(J)` reduces to positivity of `Φ(b)` over `(b - 1)^3 β^2 ((b - 1) β + δ λ)`, omitting the positive prefactor `δ λ`.
   - *Formalization*: `Papers.arxiv_2210_00401.viral3HurwitzH_eq_div` proves the exact identity `H(b) = (δ λ) Φ(b) / ((b - 1)^3 β^2 ((b - 1) β + δ λ))`, `viral3HurwitzH_sub_viral3Phi_div` isolates the nonzero difference when `δ λ ≠ 1`, and `viral3HurwitzH_pos_iff_viral3Phi_pos` establishes the sign equivalence when `δ > 0, λ > 0, b > 1`.

2. **Missing `a_1 ≠ 0` hypothesis in Tian 2011 Lemma 3.10 (`3.tex:102-107`)**:
   - *Source text*: `3.tex:102-107` states that whenever `λ^3 + a_1 λ^2 + a_2 λ + a_3` has purely imaginary roots, `a_1 a_3 > 0`.
   - *Counterexample & repair*: `λ^3 + λ = 0` (`a_1 = 0, a_2 = 1, a_3 = 0`) has purely imaginary roots `± i`, yet `a_1 a_3 = 0` (`Papers.arxiv_2210_00401.tian11_lem3_10_counterexample`). Under the added hypothesis `a_1 ≠ 0`, `a_1 a_3 > 0` holds (`cubic_pure_imag_a1_mul_a3_pos`), and the bidirectional characterization `cubic_has_pure_imag_roots_iff` holds without `a_1 ≠ 0`.

3. **Failure of positive invariance of `Ω` when `ε = 0` and `c < ρ β_y K` (`Ch1.tex:14-25`)**:
   - *Source text*: `Ch1.tex:14-25` claims positive invariance of `Ω = {(x, y, v, z) ∈ ℝ_+^4 : x + y ≤ K, v ≤ b γ K / δ, z ≤ ζ}` with `ζ = ρ β b γ K^2 / (δ min{γ, c})` when `ε = 0`.
   - *Counterexample & repairs*: Whenever `c < ρ β_y K`, the boundary point `(0, K, 0, ζ) ∈ Ω` has `z'(0) = ζ (ρ β_y K - c) > 0`, so its trajectory exits `Ω` at some `t > 0` (`Papers.arxiv_2210_00401.viroDomain_zero_not_positivelyInvariant_counterexample`), even though every global nonnegative solution satisfies `limsup_{t → ∞} z(t) ≤ ζ` (`limsup_z_le_of_viroField`). Positive invariance holds unconditionally on the modified domain `viroDomain0Repaired` using `y + z / ρ ≤ β b γ K^2 / (δ min{γ, c})` (`viroDomain0Repaired_positivelyInvariant`), or on the original `viroDomain ... 0` under the added condition `ρ β_y K ≤ c` (`viroDomain_zero_positivelyInvariant_of_le`).

4. **Swapped `ε = 0`/`ε = 1` labels and restricted stability domain for `E_K` (`bd.tex:88-97`)**:
   - *Source text*: The theorem at `bd.tex:88-97` opens with `"When ε = 1"` while items 2–3 print `ε = 0` (contradicting the proof at `bd.tex:126-132`, where item 2 proves hyperbolic stability for `ε = 0, R_0 < 1` and item 3 applies Lyapunov–Malkin to `ε = 1, R_0 < 1`). In addition, `bd.tex:92-95` does not state that for `ε = 1` local Lyapunov stability holds on `nonnegOrthant4` rather than unrestricted `ℝ^4`.
   - *Counterexample & repairs*: For `ε = 0, R_0 < 1`, `E_K` is genuinely locally asymptotically stable (`Papers.arxiv_2210_00401.isLocallyAsymptoticallyStable_viroEK_epsZero`). For `ε = 1, R_0 < 1`, `E_K` is unstable in unrestricted `ℝ^4` along `z < 0` (`not_isLyapunovStable_viroEK_epsOne_univ`), while on `nonnegOrthant4` it is locally Lyapunov stable (`isLocalLyapunovStableOn_viroEK_epsOne_nonnegOrthant4`) with `(x(t), y(t), v(t)) → (K, 0, 0)` for nearby trajectories (`tendsto_xyz_viroEK_epsOne_nonnegOrthant4`).

5. **Missing `ε = 1` (or `y_* > y_e` when `ε = 0`) hypothesis for instability of `E_*` (`bd.tex:146`)**:
   - *Source text*: `bd.tex:146` asserts that `E_*` is unstable whenever `R_0 > 1`, without distinguishing `ε = 1` from `ε = 0`.
   - *Counterexample & repairs*: For `ε = 0` at the `BiifT17` parameters (`inter.tex:68`) with `b = 3`, one has `R_0 > 1` yet `y_* < y_e` and `E_*` is locally asymptotically stable (`Papers.arxiv_2210_00401.viroEStar_epsZero_stable_counterexample`). Instability holds unconditionally for `ε = 1, R_0 > 1` (`isLocalUnstableOn_viroEStar_viroDomain_one`) and for `ε = 0` whenever `y_e < y_*` (`isLocalUnstableOn_viroEStar_viroDomain0Repaired_of_ye_lt`).

6. **Coefficient `a_2` of `P(v)` and sign-change threshold for `ε = 0` (`inter.tex:16, 23`)**:
   - *Source text*: `inter.tex:16` omits the factor `β_y / β_v` in `y_e (1 + λ / β)` and also equates it with `b_0 y_e - b_0 + 1` (substituting `b_0 - 1 = δ / β` for `λ / β`); consequently `inter.tex:23` states the sign-change threshold `y_e ≤ max[(b_0 - 1)/b_0, b_0 - β_v / (β β_y)]`.
   - *Counterexample & repair*: `Papers.arxiv_2210_00401.eps0A2_paper_literal_diff` and `eps0A2_paper_literal_ne` quantify both algebraic discrepancies generically and on `BiifT17`, while `eps0_sign_changes_paper_literal_counterexample` exhibits valid positive parameters violating the literal `inter.tex:23` bound yet admitting two distinct interior equilibria in `posOrthant4`. The repaired bound `eps0_sign_changes_bound` uses `y_e ≤ max (λ / (β β_y / β_v + λ)) (b_0 - β_v / (β β_y))`.

7. **Sign placement in the `Dis(b) = 0` formula (`inter.tex:26-28`)**:
   - *Source text*: `inter.tex:26-28` places `(∓)` outside the square brackets `[2 √(...) - β s β_y (...)]` (`= [2 √(...) + eps0DisLin]`), negating both the radical term and `eps0DisLin` on the minus branch rather than applying `(∓)` solely to the radical term (`[eps0DisLin ∓ 2 √(...)]`).
   - *Counterexample & repair*: On `BiifT17`, the literal minus branch evaluates below `-10` where `Dis < 0` rather than at `b_{1*} ∈ (-0.007, -0.006)` (`Papers.arxiv_2210_00401.eps0Dis_paper_literal_ne_biifT17`); the exact difference-of-squares syzygy and corrected root formula `(eps0DisLin ∓ 2 β s β_y √(Q_rad^3)) / den` are proved in `eps0Dis_eq` and `eps0_discr_roots_eq`.

8. **Excluded discriminant hypothesis, closed endpoints, and sign error in Lemma `l:lst0` (`inter.tex:42-55`)**:
   - *Source text*: Lemma `l:lst0` (`inter.tex:42-44`) states `E_*` is locally stable iff `b ∈ (b_0, b_H) ∩ (b_1, b_2)^c` without requiring `λ (c - ρ β_y)^2 - 4 c (ρ β_y) ≥ 0` and with `(b_1, b_2)^c` closed at `b_1, b_2`; in addition, `inter.tex:51` writes `(1 - R_0)` in place of `(R_0 - 1)` in `y_*(b) / y_e`.
   - *Counterexamples & repairs*: When `eps0CritDiscr < 0`, `\eqref{b12}` has nonreal roots while `E_*` is Hurwitz stable on all of `(b_0, b_H)` (`Papers.arxiv_2210_00401.lst0_nonreal_b12_counterexample`, `isHurwitzStable_viroJacobian_viroEStar_epsZero_of_critDiscr_neg`). When `eps0CritDiscr ≥ 0`, at either endpoint `b = b_1` or `b = b_2` (which belong to `(b_1, b_2)^c`), `det J_4(E_*) = 0` and Hurwitz stability fails (`lst0_endpoint_not_hurwitz`); the exact Hurwitz stability locus is `(b_0, b_H) \ [b_1, b_2]` (`isHurwitzStable_viroJacobian_viroEStar_epsZero_iff_sdiff_Icc`). For `y_*(b) / y_e`, `eps0YStarRatio_paper_literal_ne` and `eps0YStarRatio_eq_repaired` establish that the literal expression equals `-y_*(b) / y_e < 0` whenever `R_0 > 1`.

9. **Typographical omissions and symbol substitutions for `ε = 1` (`inter.tex:277-278, 298, 319`)**:
   - *Source text*: `inter.tex:278` omits `s = ρ β_y` in the `-β K β_y λ δ` term of `a_1`; `inter.tex:277, 298` prints `r` instead of `λ` in `a_2` and `Q(y_b)`; and `inter.tex:319` prints `-β_v y` instead of `-β_v v` in entry `(3, 4)` (0-indexed `(2, 3)`) of `J(E)` (cf. `bd.tex:44`).
   - *Formalization*: `Papers.arxiv_2210_00401.eps1A1_paper_literal_diff` and `eps1A1_paper_literal_ne` prove the exact discrepancy in `a_1` whenever `ρ β_y ≠ 1`, `viroJacobian_eps1_2_3_discrepancy` proves the `(2, 3)` Jacobian discrepancy against `-β_v v`, and `FourDimEpsOne.lean` uses the true `λ` and `eps1A1` throughout.

10. **Parenthetical `(large β)` remark for `a_3 > 0` (`inter.tex:283`)**:
    - *Source text*: `inter.tex:283` adds `"(large β)"` to `a_3 > 0`, whereas `a_3 = (β_y s^2 / (β K c)) (β β_v c λ - β_v^2 s λ - K β^2 β_y c) → -∞` as `β → +∞`.
    - *Formalization*: `Papers.arxiv_2210_00401.eps1_large_beta_limits` and `eps1_a3_neg_eventually_large_beta` prove that `eps1A3 < 0` eventually as `β → +∞`.

11. **Strictness of `R_0 < 1` in nonexistence of `ε = 1` interior equilibria (`inter.tex:306`)**:
    - *Source text*: `inter.tex:306` states `"If R_0 < 1 there are no interior equilibrium points."`
    - *Sharpening*: `Papers.arxiv_2210_00401.eps1_no_interior_equilibrium_of_R0_le_one` proves nonexistence of interior equilibria in `posOrthant4` (and `a_0 ≤ 0`) for all `R_0 ≤ 1`.

12. **Carryover `K = 1/2` value `b_0 = 1.02299` in Figure `EriB` caption (`inter.tex:402`)**:
    - *Source text*: `inter.tex:402` states `ε = 1`, `K = 1`, `β = 87/2`, `δ = 1/2`, yet writes `b_0 = 1.02299` (the value `89/87` corresponding to `K = 1/2`).
    - *Formalization*: `Papers.arxiv_2210_00401.eriB_bCrit_discrepancy` verifies `bCrit 1 (87/2) (1/2) = 88/87 < 1.02` while `bCrit (1/2) (87/2) (1/2) = 89/87 ∈ (1.02298, 1.02299)`.
