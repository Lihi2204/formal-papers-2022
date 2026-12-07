# How to Coordinate Edge Devices for Over-the-Air Federated Learning?

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, algorithms, and worked
example in:

> Mohammad Ali Sedaghat, Ali Bereyhi, Saba Asaad, Ralf R. Mueller,
> *"How to Coordinate Edge Devices for Over-the-Air Federated Learning?"*,
> `arXiv:2211.03449v2` (2022).

## Overview & Scope

All formal declarations live inside `namespace Papers.arxiv_2211_03449` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Carriers**: Multi-antenna parameter-server receivers and device channel vectors are modeled on
  `EuclideanSpace ℂ (Fin N)` and `Matrix (Fin N) (Fin L) ℂ`. Additive white proper complex
  Gaussian receiver noise `CN(0, σ² I_N)` is modeled via
  `TauCeti.Probability.properComplexGaussianMeasure`.
- **Mathematical Coverage**: Covers all formal definitions, propositions, lemmas, theorems,
  tree-search algorithms, complexity bounds, and the worked `5 × 4` example from Sections II–VI
  of `arXiv:2211.03449v2` (Section VII reports Monte Carlo plots rather than formal statements).
- **Source Discrepancies**: Six subtle algebraic/indexing discrepancies in the compiled source
  preprint (conjugation of channel spans, non-trivial optimal phase alignment, minimal-norm
  uniqueness in ZF subproblems, homogeneous target magnitudes in Lemma 7, minimal-norm subset
  monotonicity, and Hermitian transpose / column index labeling in Example 1) are documented with
  verified counterexamples and amended theorems in `## Formalization Notes` and `Errata.lean`.

## Module Map

| Module | Paper Correspondence | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2211.03449.lean` | Umbrella export | Public re-export of all eight submodules |
| `Papers/arxiv-2211.03449/Defs.lean` | Sections II–VI (`eq:Aggr_Err1`, `eq:Aggr_error`, `MMSE_problem`, `ZF_problem`, `def:1`, `def:2`) | `conjVec`, `bilinearPair`, `channelMatrix`, `subChannelMatrix`, `gramConj`, `PowerFeasible`, `maxPowerSet`, `aggrError`, `IsMMSEOptimal`, `IsZFFeasible`, `IsZFOptimal`, `subsetReceiver`, `mmseSubsetReceiver`, `zfSubsetReceiver`, `IsMMSEFeasibleSetting`, `IsMMSEPhaseFeasibleSetting` |
| `Papers/arxiv-2211.03449/StochasticModel.lean` | Section II-A & II-B (`eq:FL_Strategy`, `eq:hat_theta`, `eq:Aggr_Err1`, `eq:Aggr_error`) | `txSignal`, `rxSignal`, `desiredAgg`, `estAgg`, `integral_norm_sq_txSignal`, `integral_noise_coord_mul_conj`, `integral_norm_sq_bilinearPair_noise`, `integral_norm_sq_estAgg_sub_desiredAgg_eq_aggrError`, `integral_norm_sq_estAgg_sub_desiredAgg_of_indepFun` |
| `Papers/arxiv-2211.03449/MMSE.lean` | Section III (`MMSE_problem`, Lemmas 1–3, `eq:mmse_final`) | `exists_isMMSEOptimal`, `lemma1_mmse_nonempty_maxPowerSet`, `lemma2_mmse_subPower_zf`, `lemma2_mmse_subPower_eq_div`, `opt_com_unit_phase`, `opt_com_eq_subsetReceiver`, `opt_com_span_conjVec`, `mmse_closed_form` |
| `Papers/arxiv-2211.03449/ZF.lean` | Sections III & IV (`ZF_problem`, Lemmas 4–7, Theorem 1, Remark 1) | `exists_isZFOptimal_of_exists_isZFFeasible`, `lemma4_zf_nonempty_maxPowerSet`, `zf_span_conjVec_of_isZFOptimal`, `lemma_zf_m_closed_form`, `lemFeasibleZF_subproblem`, `lemFeasibleZF_unique`, `th1_zf_closed_form`, `th1_homogeneous_one_antenna`, `lemm_ZF_2_card_ge_two`, `card_le_of_linearIndependent`, `lemma_two_set_zf` |
| `Papers/arxiv-2211.03449/MMSESubset.lean` | Section VI (`def:2`, Theorem 2 `mmse_1`, Lemma 9 `lemma_two_set_MMSE`) | `mmseSubsetScaling`, `isMMSEPhaseFeasibleSetting_of_all_h_ne_zero`, `mmseGVec`, `mmse_1_closed_form`, `lemma_two_set_MMSE_phase`, `lemma_two_set_MMSE` |
| `Papers/arxiv-2211.03449/TreeAlgorithm.lean` | Sections IV-B, IV-C & VI-B (Hager rank-1 update, AZF, AMMSE, `L(L+1)/2` bound) | `submatrixInvDowndate`, `inv_submatrix_eq_downdate`, `subsetReceiver_erase_downdate`, `IsMinimalFeasible`, `exists_minimalFeasible_opt`, `treeParent`, `greedyTreeSearch`, `greedyTreeSearch_checks_le`, `azfSearch`, `ammseSearch` |
| `Papers/arxiv-2211.03449/Example.lean` | Section IV-B (`exp1`, Fig. 1) & domain witnesses | `ex1H`, `linearIndependent_ex1H`, `ex1_zfSubsetReceiver_isZFFeasible_iff`, `ex1_pair03_strictly_minimal_among_feasible`, `ex1_swap03_maps_feasible_to_drawing1`, `witness_th1_zf_closed_form`, `witness_mmse_1_closed_form`, `witness_lemm_ZF_2_card_ge_two`, `witness_stochastic_aggrError` |
| `Papers/arxiv-2211.03449/Errata.lean` | Compiled source discrepancies | `erratum_opt_com_missing_conjugate`, `erratum_zero_phase_wlog_false`, `erratum_lemFeasibleZF_nonminimal`, `erratum_lemm_ZF_2_heterogeneous_phi`, `erratum_lemma_two_set_nonminimal`, `erratum_complex_phi_transpose_and_singular_gram` |

## Formalization Notes

The notes below record discrepancies between the compiled text/figures of
`CoordinationOTAFL.tex` and `Drawing1.pdf` (`arXiv:2211.03449v2`)
and the verified mathematical statements formalized in Lean 4. Every counterexample below is
proved in `Papers/arxiv-2211.03449/Errata.lean` (or `Example.lean`) on `EuclideanSpace ℂ (Fin N)`
and `Matrix (Fin N) (Fin L) ℂ` under all standing assumptions of the paper (`N ≥ L`, `P > 0`,
`σ² > 0`, `φ_ℓ ≠ 0`, and `h_ℓ ≠ 0`).

---

### 1. Missing Complex Conjugation in Lemma 3 and Equation (27)

- **Source location**: `CoordinationOTAFL.tex`, Lemma 3 (lines 292–297) and
  Equation (27) (line 322).
- **Note**: Equation (27) writes the optimal MMSE receiver with the conjugated submatrix
  `H_D^*`, whereas Lemma 3 states that `m⋆ = ∑_{ℓ ∈ D} α_ℓ h_ℓ` lies in the complex linear span
  of the un-conjugated channel vectors `{h_ℓ : ℓ ∈ D}`. Because the bilinear pairing is
  `mᵀ h_ℓ = ⟪h_ℓ^*, m⟫_ℂ`, minimizing `∑_{ℓ ∈ D} |mᵀ h_ℓ b_ℓ⋆ - φ_ℓ|² + σ² ‖m‖²` forces `m⋆`
  to lie in `span_ℂ {h_ℓ^* : ℓ ∈ D}`, not `span_ℂ {h_ℓ : ℓ ∈ D}`.
- **Counterexample (`erratum_opt_com_missing_conjugate`)**: Take `N = 2`, `L = 1`,
  `h₁ = (1, i)ᵀ`, `φ₁ = 1`, `P = 1`, and `σ² = 1`. The unique MMSE-optimal pair is
  `m⋆ = (1/3, -i/3)ᵀ` with `b₁⋆ = 1` (`D = {1}`), which lies in `span_ℂ {h₁^*}` and does not
  lie in `span_ℂ {h₁}` (every scalar multiple of `(1, i)ᵀ` has second coordinate `i` times its
  first coordinate, whereas `-i/3 ≠ i/3`).
- **Resolution**: `opt_com_span_conjVec` in `MMSE.lean` proves
  `m⋆ = ∑_{ℓ ∈ D} α_ℓ • conjVec (h ℓ)`.

---

### 2. Optimal Phases Cannot Be Normalized to Zero Without Loss of Generality (`|D| ≥ 2`)

- **Source location**: `CoordinationOTAFL.tex`, Proof of Lemma 3, Footnote 4 (line 311),
  Equation (27) (line 322), and Lemma 5 (Equation (28), line 355).
- **Note**: Footnote 4 claims that the phases `φ_ℓ` in `b_ℓ⋆ = √P e^{j φ_ℓ}` (`ℓ ∈ D`)
  can be set to `0` without loss of generality, and Equations (27) and (28) omit the diagonal
  phase matrix `U_D^* = Diag(u_ℓ^*)` (`u_ℓ = b_ℓ⋆ / √P`). While phase normalization holds when
  `|D| = 1`, for `|D| ≥ 2` the relative phases among devices in `D` are fixed by the channel
  inner products and target weights `φ_ℓ`.
- **Counterexample (`erratum_zero_phase_wlog_false`)**: Take `N = 2`, `L = 2`, `h₁ = (1, 0)ᵀ`,
  `h₂ = (-1, 1/10)ᵀ`, `φ₁ = φ₂ = 1`, `P = 1`, and `σ² = 1`. Choosing opposite-sign full-power
  scalings `b = (1, -1)` and `m = (1, 0)ᵀ` gives a feasible ZF setting with `‖m‖² = 1` and
  aggregation MSE `1`. By contrast, forcing `b = (1, 1)` (`u_ℓ = 1`) yields ZF receiver
  `(1, 20)ᵀ` with `‖m‖² = 401`, and yields aggregation MSE strictly greater than `1` for every
  receiver `m' ∈ ℂ²`.
- **Resolution**: `opt_com_eq_subsetReceiver` (`MMSE.lean`) and `lemma_zf_m_closed_form`
  (`ZF.lean`) retain the unit-modulus phase vector `u : D → ℂ` (`u_ℓ = b_ℓ⋆ / √P`) in
  `subsetReceiver h phi P reg D u`. Similarly, Definition 2 (`IsMMSEFeasibleSetting` and
  `IsMMSEPhaseFeasibleSetting` in `Defs.lean`) and Lemma 9 (`lemma_two_set_MMSE` and
  `lemma_two_set_MMSE_phase` in `MMSESubset.lean`) depend on either fixed zero phases
  (`b_ℓ = √P` on `S`, matching Definition 2's receiver formula) or compatible subset phases
  (`u₁ = u₂|_{S₁}`).

---

### 3. Non-Minimality and Complex/Singular Edge Cases in Lemma 5 and Lemma 6

- **Source location**: `CoordinationOTAFL.tex`, Lemma 5 (lines 353–362)
  and Lemma 6 (lines 385–393).
- **Discrepancies**:
  1. **Non-minimal feasible ZF settings (Lemma 6)**: An arbitrary feasible ZF setting
     `(m, {b_ℓ})` whose maximum-power set is `S` need not minimize `‖m‖²` subject to the ZF
     constraints on `S`, because components of `m` orthogonal to `{h_ℓ^* : ℓ ∈ S}` leave
     `mᵀ h_ℓ` unchanged for `ℓ ∈ S` while preserving `|φ_k / (mᵀ h_k)|² ≤ P` for `k ∉ S`.
  2. **Complex target weights in Equation (29)**: Equation (29) writes
     `φ_{D^zf}^ᵀ (H_{D^zf}^ᵀ H_{D^zf}^*)⁻¹ φ_{D^zf}` using ordinary transpose `φ^ᵀ` instead of
     conjugate transpose `φ^ᴴ` (or `Re(v^ᴴ G⁻¹ v)`).
  3. **Invertibility of `H_{D^zf}^ᵀ H_{D^zf}^*`**: When columns `{h_ℓ : ℓ ∈ D^zf}` are linearly
     dependent, `H_{D^zf}^ᵀ H_{D^zf}^*` is singular.
- **Counterexamples (`erratum_lemFeasibleZF_nonminimal`, `erratum_complex_phi_transpose_and_singular_gram`)**:
  - For `N = 2`, `L = 1`, `h₁ = (1, 0)ᵀ`, `φ₁ = 1`, `P = 1`, the pair `m = (1, 5)ᵀ`, `b₁ = 1`
    is a feasible ZF setting with maximum-power set `S = {1}`, whereas the closed-form formula
    in Equation (31) gives `(1, 0)ᵀ ≠ (1, 5)ᵀ`.
  - For `N = 1`, `L = 1`, `h₁ = (1)`, `φ₁ = i`, `P = 1`, `σ² = 1`, the optimal ZF pair
    `m = (i)`, `b₁ = 1` has aggregation MSE `1`, whereas `(σ²/P) φ₁^ᵀ (H₁^ᵀ H₁^*)⁻¹ φ₁ = i² = -1`.
  - For `N = 2`, `L = 2`, `h₁ = h₂ = (1, 0)ᵀ`, `φ₁ = φ₂ = 1`, `P = 1`, `(m = (1, 0)ᵀ, b = (1, 1))`
    is ZF-optimal with `D^zf = {1, 2}`, while `H_{D^zf}^ᵀ H_{D^zf}^*` has determinant `0`.
- **Resolution**: `lemma_zf_m_closed_form` and `lemFeasibleZF_subproblem` (`ZF.lean`) state the
  closed-form inverse under linear independence of `{h_ℓ : ℓ ∈ S}` and minimal-norm optimality
  on `S`, with `Re(v^ᴴ (H_S^ᵀ H_S^*)⁻¹ v)` in the MSE identity.

---

### 4. Homogeneous Target Magnitudes Needed in Lemma 7

- **Source location**: `CoordinationOTAFL.tex`, Lemma 7 (lines 464–467).
- **Note**: Lemma 7 states without condition on `{φ_ℓ}` that whenever the sufficient
  condition of Theorem 1 fails at `s = argmin_ℓ ‖h_ℓ‖`, at least two devices transmit at
  maximum power `P` in ZF coordination. When target magnitudes `|φ_ℓ|` differ across devices,
  a device `k ≠ s` with larger `|φ_k|` can be the sole full-power transmitter even though
  `‖h_s‖ < ‖h_k‖` and `|g_k| < |g_s|`.
- **Counterexample (`erratum_lemm_ZF_2_heterogeneous_phi`)**: Take `N = 2`, `L = 2`,
  `h₁ = (1, 0)ᵀ`, `h₂ = (2, 0)ᵀ`, `φ₁ = 1`, `φ₂ = 10`, and `P = 1`. Here `s = 1` has the
  smallest channel norm (`‖h₁‖ = 1 < 2 = ‖h₂‖`), and `|g₂| = |2/10| = 1/5 < 1 = |1/1| = |g₁|`,
  so Theorem 1's condition fails. Nevertheless, the unique optimal ZF solution is `m = (5, 0)ᵀ`,
  `b = (1/5, 1)`, in which only device `2` transmits at full power (`|D^zf| = 1 < 2`).
- **Resolution**: `lemm_ZF_2_card_ge_two` (`ZF.lean`) proves `2 ≤ |D^zf|` when `|φ_ℓ| = |φ_s|`
  for all `ℓ`.

---

### 5. Subproblem Minimality Needed in Lemma 8

- **Source location**: `CoordinationOTAFL.tex`, Lemma 8 (lines 492–497).
- **Note**: Lemma 8 is stated for arbitrary feasible ZF settings `(m₁, {b₁ℓ})` and
  `(m₂, {b₂ℓ})` with maximum-power sets `S₁ ⊆ S₂`. Because a feasible ZF setting does not
  require `m₁` to have minimal norm among receivers achieving ZF on `S₁`, an arbitrary feasible
  setting on `S₁` can have strictly larger receiver norm and MSE than a feasible setting on
  `S₂`.
- **Counterexample (`erratum_lemma_two_set_nonminimal`)**: Take `N = 2`, `L = 2`,
  `h₁ = (1, 0)ᵀ`, `h₂ = (0, 2)ᵀ`, `φ₁ = φ₂ = 1`, `P = 1`, and `σ² = 1`. Then
  `S₁ = {1} ⊆ {1, 2} = S₂`, `(m₁ = (1, 10)ᵀ, b₁ = (1, 1/20))` and
  `(m₂ = (1, 1/2)ᵀ, b₂ = (1, 1))` are both feasible ZF settings with maximum-power sets `S₁`
  and `S₂`, yet `ε(m₁, b₁) = 101 > 5/4 = ε(m₂, b₂)`.
- **Resolution**: `lemma_two_set_zf` and `lemma_two_set_zf_fixedPhase` (`ZF.lean`) prove subset
  monotonicity for minimal-norm subset receivers `subsetReceiver h phi P 0 Sᵢ uᵢ`.

---

### 6. Device Index Permutation Between Example 1 and Figure 1 (`Drawing1.pdf`)

- **Source location**: `CoordinationOTAFL.tex`, Example 1 (lines 508–533) and
  Figure 1 (`Drawing1.pdf`).
- **Note**: For the `5 × 4` channel matrix `H` printed in Equation (41) with
  `φ_ℓ = 0.25` and `P = 1`, device 4 has the smallest channel norm (`‖h₄‖² = 0.1231`) and
  belongs to every feasible ZF subset. Exact rational evaluation of all `15` nonempty subsets
  of `{1, 2, 3, 4}` shows that the `7` feasible ZF subsets are
  `{1,2,3,4}`, `{1,2,4}`, `{1,3,4}`, `{2,3,4}`, `{1,4}`, `{2,4}`, `{3,4}`
  (with `{1,2,3}`, `{1,2}`, `{1,3}` infeasible), whereas `Drawing1.pdf` depicts
  `{1,2,3,4}`, `{1,2,3}`, `{1,2,4}`, `{1,3,4}`, `{1,2}`, `{1,4}`, `{1,3}`.
- **Resolution**: `ex1_zfSubsetReceiver_isZFFeasible_iff` and
  `ex1_swap03_maps_feasible_to_drawing1` (`Example.lean`) establish the exact 15-subset
  classification for the printed matrix `H` and prove that swapping indices `1 ↔ 4`
  (`Equiv.swap (0 : Fin 4) (3 : Fin 4)`) maps the `7` feasible subsets bijectively onto the
  `7` nodes of `Drawing1.pdf`.

## Source & Attribution

- **Title**: *How to Coordinate Edge Devices for Over-the-Air Federated Learning?*
- **Author(s)**: Mohammad Ali Sedaghat, Ali Bereyhi, Saba Asaad, Ralf R. Mueller
- **Copyright**: Copyright © 2022 Mohammad Ali Sedaghat, Ali Bereyhi, Saba Asaad, Ralf R. Mueller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03449 (`arXiv:2211.03449v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
