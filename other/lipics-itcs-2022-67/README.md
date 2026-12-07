# Small Circuits Imply Efficient Arthur-Merlin Protocols (`lipics-itcs-2022-67`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2022.67`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Ezra and Ron D. Rothblum, *Small Circuits Imply Efficient Arthur-Merlin Protocols* (LIPIcs ITCS 2022).

## Source & Attribution

- **Title**: *Small Circuits Imply Efficient Arthur-Merlin Protocols*
- **Author(s)**: Michael Ezra and Ron D. Rothblum
- **Copyright**: Copyright © Michael Ezra and Ron D. Rothblum (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2022-67`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.67; LIPIcs ITCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper proves that if the inner product function $\mathrm{IP}_2(x, y) = \bigoplus_{i=1}^n x_i y_i$ over $\mathbb{F}_2$ can be approximated on at least a $5/6 + \varepsilon$ fraction of inputs by a small $\mathrm{DNF} \circ T$ circuit (a DNF formula composed with an $\mathbb{F}_2$-linear transformation $T$), then efficient Arthur–Merlin protocols follow across three models of computation:

1. **Holographic Interactive Proofs (`AM[2]-HIP`)** for $\mathcal{L}_{\mathrm{IP}}$ (Lemma 5) and **Data Streaming / Communication** (`AM[2]-DS`, `AM[2]-CC`) for $\mathrm{IP}_2$ (Corollary 6).
2. **Communication Complexity (`AM[2]-CC`)** for $N$-sparse polynomials over $\mathbb{F}_2$ (Theorem 7) and for $\mathrm{AC}^0(\oplus)$ circuits via randomized Razborov–Smolensky approximation (Corollary 8; together, Theorem 7 and Corollary 8 correspond to Theorem 3 in Section 1).
3. **Data Streaming (`AM[2d]-DS` and `AM[2]-DS`)** for degree-$d$ polynomials over $\mathbb{F}_2$ (Theorem 9; Theorem 1 in Section 1) and for $\oplus\text{Triangle}$ on arbitrary-order duplicate-free edge streams via Babai–Moran round collapse and Newman randomness reduction (Definition 10, Theorem 11; Theorem 2 in Section 1).

## Formalized Results

All public declarations live in `namespace Papers.lipics_itcs_2022_67` and are re-exported by [`Papers/lipics_itcs_2022_67.lean`](Papers/lipics_itcs_2022_67/Umbrella.lean).

| Paper Result | Lean Declaration | Module |
| --- | --- | --- |
| Definition 4 ($\mathcal{L}_{\mathrm{IP}}$) & $\mathrm{DNF} \circ T$ | `ip2`, `langIP`, `LinearCode`, `DNFCompLinear`, `DNFCompLinear.ApproximatesIP2` | `Models.lean` |
| Protocol models (`AM[2]-HIP`, `AM[2]-CC`, `AM[k]-DS`) | `AM2HIP`, `AM2CC`, `AMDS` | `Models.lean` |
| Generic compilers (Newman, `HIP → DS/CC`, Babai–Moran `AM[6] → AM[2]`) | `AM2HIP.newman_reduce`, `AM2HIP.toAM2DS`, `AM2HIP.toAM2CC`, `AMDS.collapseAM6ToAM2`, `AMDS.newman_reduce_AM2` | `Models.lean` |
| Width pruning for $\mathrm{DNF} \circ T$ (Section 1.2.1) | `exists_narrow_dnf_comp_linear` | `DNFPruning.lean` |
| Size lower bound $n \le S + 1$ for $\mathrm{IP}_2$ (spectral $L_1$ norm) | `le_size_add_one_of_approximatesIP2` | `DNFPruning.lean` |
| Lemma 5 (`AM[2]-HIP` for $\mathcal{L}_{\mathrm{IP}}$) | `lemma5_am2hip_langIP_with_error`, `lemma5_am2hip_langIP` | `InnerProductHIP.lean` |
| Corollary 6 (`AM[2]-DS` & `AM[2]-CC` for $\mathrm{IP}_2$) | `corollary6_am2ds_langIP`, `corollary6_am2cc_langIP` | `InnerProductHIP.lean` |
| Theorem 7 / Theorem 3 (`AM[2]-CC` for $N$-sparse polynomials) | `SparsePoly`, `theorem7_am2cc_sparse_poly_with_error`, `theorem7_am2cc_sparse_poly` | `Communication.lean` |
| Corollary 8 / Theorem 3 (`AM[2]-CC` for $\mathrm{AC}^0(\oplus)$) | `corollary8_am2cc_ac0_parity_exact`, `corollary8_am2cc_ac0_parity` | `Communication.lean` |
| Theorem 9 / Theorem 1 (`AM[2d]-DS` for degree-$d$ polynomials) | `exists_homog_repr`, `homogAMDS`, `theorem9_am2d_ds_low_degree_poly` | `Streaming.lean` |
| Definition 10 ($\oplus\text{Triangle}$ on arbitrary-order edge streams) | `EdgePair`, `IsValidEdgeStream`, `validEdgeStreams`, `edgeIndicator`, `triangleParity`, `langTriangleParity` | `Triangle.lean` |
| Theorem 11 / Theorem 2 (`AM[2]-DS` for $\oplus\text{Triangle}$) | `theorem11_am2_ds_triangle_parity` | `Triangle.lean` |
| Joint non-vacuity witness on intended-domain objects | `ip1ExactCircuit`, `joint_nonvacuity_witness` | `../lipics_itcs_2022_67.lean` |

## Upstream Infrastructure Reused

This formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier` without adding any paper-specific helpers to `PaperLib`:

- `Cslib.BitString`, `CslibFrontier.Foundations.Data.BitString.*` (GF(2) bitstrings, inner product, block splitting, `ZMod 2` isomorphism)
- `CslibFrontier.Logics.Propositional.DNF` (`Term`, `DNF`, `DNF.eval`)
- `CslibFrontier.Computability.Circuit.Boolean.Unbounded` & `CslibFrontier.Computability.Circuit.Boolean.AC0.Parity` (unbounded-fan-in `AC⁰(⊕)` circuits)
- `CslibFrontier.Foundations.BooleanAnalysis.LowDegree` (`lowDegree`, `monomial`) and `CslibFrontier.Foundations.BooleanAnalysis.Fourier` (Fourier analysis for the spectral norm lower bound)
- `CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games` & `Games.Repetition` (`AMGame.value`, parallel repetition)
- `CslibFrontier.Computability.Streaming.Basic` & `GraphStream` (`Cslib.Streaming.Algorithm`, `graphStream`)
- `CslibFrontier.Probability.Concentration` (Hoeffding inequality for amplification and Newman's lemma)

## Formalization Notes

1. **Self-correction identity in Lemma 5 (`InnerProductHIP.lean`)**: The proof of Lemma 5 uses the 3-shift quadratic self-correction identity `ip2_self_correct`,
   $$\mathrm{IP}_2(x, y) = \mathrm{IP}_2(x \oplus a_1, y \oplus a_2) \oplus \mathrm{IP}_2(x \oplus b_1, y \oplus b_2) \oplus \mathrm{IP}_2(x \oplus a_1 \oplus b_1, y \oplus a_2 \oplus b_2) \oplus \mathrm{IP}_2(a_1, b_2) \oplus \mathrm{IP}_2(b_1, a_2),$$
   which evaluates $\mathrm{IP}_2$ using three uniform-marginal shifts of $(x, y)$ via the single linear-code oracle $T(x, y)$ (each shift is linear: $T(x \oplus u, y \oplus v) = T(x, y) \oplus T(u, v)$). In contrast, the 3-term split $\mathrm{IP}_2(x \oplus u, v) \oplus \mathrm{IP}_2(u, y \oplus v) \oplus \mathrm{IP}_2(u, v)$ sketched in Eq. (1) of the paper queries $T(x, 0)$ and $T(0, y)$ separately rather than $T(x, y)$ alone; using `ip2_self_correct` works strictly against the single holographic oracle $T(x, y)$ while preserving the exact $5/6 + \varepsilon$ agreement threshold and 3-copy amplification factor.
2. **Exact degree bound in Corollary 8 (`Communication.lean`)**: The randomized Razborov–Smolensky construction (`smolenskyPoly`) approximates a size-$S$, depth-$d$ `AC⁰(⊕)` circuit with error at most $1/6$ by a polynomial of exact degree $D = (\max(1, \lceil \log_2(6S) \rceil))^d$ (`corollary8_am2cc_ac0_parity_exact`, `corollary8_am2cc_ac0_parity`). This matches the paper's $O((\log S)^d)$ bound (with universal constant $O(1)$ for constant depth $d$, or whenever $d \le \log_2 S$).
3. **Domain size and round-collapse exponent in Theorem 11 (`Triangle.lean`)**: `theorem11_am2_ds_triangle_parity` is stated for any $M \ge \binom{n}{2}$ with a linear code $T : \{0,1\}^{2M} \to \{0,1\}^{n'}$ (matching the $2M$-bit domain of Lemma 5, Theorem 7, and Theorem 9; in particular $M = n^3$ satisfies $\binom{n}{2} \le n^3$). Performing two Babai–Moran `MA → AM` swaps to collapse `AM[6]-DS` to `AM[2]-DS` (`AMDS.collapseAM6ToAM2`) cubes the per-round proof length $O((\log S + 1)/\varepsilon^2)$, yielding proof length and verifier space $O((\log S + 1)^3 / \varepsilon^6)$ — which matches the paper's $O(\log^3 S)$ bound for constant $\varepsilon > 0$ — and randomness at most $2 \lceil \log_2(n + 1) \rceil + 6 = O(\log n)$.
