# Tensor Network Complexity of Multilinear Maps (`toc-v018a016`)

This package is a Lean 4 (`v4.36.0`) formalization of **Per Austrin, Petteri Kaski, and Kaie
Kubjas**, *Tensor Network Complexity of Multilinear Maps* (Theory of Computing, Vol. 18, Art. 16,
2022, `doi:10.4086/toc.2022.v018a016`), proved completely under standard Lean axioms with zero
`sorry`s and zero megatheorem axioms.

Every numbered theorem, lemma, claim, corollary, and Appendix A result of the paper is formalized
in `namespace Papers.toc_v018a016` on canonical `Mathlib`, `TauCeti`, `Cslib`, and
`CslibFrontier` carriers, with four sharp boundary clarifications documented in
[Formalization Notes](#formalization-notes) alongside compiling counterexamples and repaired
theorems.

## Source & Attribution

- **Title**: *Tensor Network Complexity of Multilinear Maps*
- **Author(s)**: Per Austrin, Petteri Kaski, and Kaie Kubjas
- **Copyright**: Copyright © Per Austrin, Petteri Kaski, and Kaie Kubjas (retained under CC BY 3.0).
- **Source**: `toc-v018a016`; DOI: https://doi.org/10.4086/toc.2022.v018a016; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **`Mathlib`**: `Matrix`, `Matrix.det`, `Matrix.permanent`, `Matrix.rank`, `SimpleGraph`,
  `SimpleGraph.IsTree`, `SimpleGraph.completeGraph`, `ZMod`, `Finset`, `Fintype`.
- **`TauCeti`**: `TauCeti.UniformHypergraph`, `TauCeti.UniformHypergraph.complete`,
  `SimpleGraph.toUniformHypergraph`.
- **`CslibFrontier`**:
  - `Cslib.Tensor`, `Cslib.Tensor.mm`, `Cslib.Tensor.Rank` (`CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic`) — directly connected to rectangular matrix multiplication exponents `omegaTriple`, `omegaRect`, and `omegaRank`, and proved equal to `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega` in characteristic zero (`omegaRank_eq_cslib_omega`).
  - `Cslib.TensorNetwork`, `Cslib.TensorNetwork.contract` (`CslibFrontier.Foundations.LinearAlgebra.Tensor.Network`) — bridged to `HyperTensorNetwork.value` via `value_ofCslibTensorNetwork` in `AdjacentAndHolant.lean`.
  - `Cslib.Circuits.Arithmetic.DFT.dft`, `Cslib.Circuits.Arithmetic.DFT.cyclicConv` (`CslibFrontier.Computability.Circuit.Arithmetic.DFT.CooleyTukey`) — proved equal to our `dftCyclicMap` and `bitBilinearMap ... (bitsAddCyclic k)` in `AlgebraicUpperBounds.lean` and `ConvolutionUpperBounds.lean`.
  - `Cslib.Circuits.Frontier.Carving.BinTree`, `IsTreePartition`, `BinTree.IsSubtreeSet` (`CslibFrontier.Computability.Circuit.Carving.Basic`) — used throughout for binary execution trees, socket trees, and branch decompositions.

## Formalization Notes

Four boundary cases in the source text require a minor natural side condition or explicit term when
formalized literally; for each, we commit a compiling counterexample theorem under standard Lean
axioms together with the sharp repaired theorem and full downstream proofs:

1. **Corollary 5.2 (`paper.md:539`)**: For the identically zero
   multilinear map $A = 0$, the tensor rank is $r = \operatorname{rk} T(A) = 0$, so the stated RHS
   $\max(r, m)^k \min(r, m)$ equals $0$, whereas every tensor-network execution has positive
   contraction cost $c(A^{\otimes k}) \ge 1$ (`one_le_mapCost`, since an empty product over modes
   is $1$). Counterexample: `Papers.toc_v018a016.corollary_5_2_counterexample_zero`. Sharp repair:
   requiring `1 ≤ A.tensorRank` (equivalently $A \neq 0$), proved as
   `Papers.toc_v018a016.mapCost_kronPow_le_rank` (and `mapCost_kronPow_le_of_hasTensorRankLe`
   for any positive rank upper bound $1 \le r$).
2. **Theorem 1.1(2) (`paper.md:84`)**: Theorem 1.1(2) summarizes
   Lemma 5.6 (`paper.md:616`) as $O(n^{(\omega + \varepsilon)\mathrm{bw}(P)/2})$,
   omitting the $+ n^2$ (for graphs) / $+ n^k$ (for $k$-uniform hypergraphs) term explicitly present
   in Lemma 5.6. When $P = K_2$ (a single edge), $\mathrm{bw}(K_2) = 0$, so
   $n^{(\omega + \varepsilon)\mathrm{bw}(K_2)/2} = 1$, whereas every realization of the $K_2$-linear
   form has cost at least $n^2$ (`theorem_1_1_homForm_counterexample_K2`). Sharp repair: retaining
   the full bound $O(n^k + n^{\mathrm{bw}(P)(\omega + \varepsilon)/2})$ from Lemma 5.6 in
   `Papers.toc_v018a016.lemma_5_6_homForm`, `lemma_5_6_graph`, and `theorem_1_1_homForm`.
3. **Lemma 7.4 (`paper.md:876`)**: When a hypergraph $P$ has only a
   single edge ($|E(P)| = 1$, e.g. $P = K_2$), a socket tree for the $P$-linear form has only $1$
   leaf and no edges, so its socket-width is $w(A) = 0 < 1 = n^0 = n^{\mathrm{bw}(P)}$
   (`Papers.toc_v018a016.lemma_7_4_counterexample_single_edge`). Sharp repair: Lemma 7.4's
   socket-width bound `Papers.toc_v018a016.socketWidth_homForm_ge` holds for all hypergraphs with
   `2 ≤ P.edges.card`, while the Theorem 1.2 cost lower bound `mapCost_homForm_ge` /
   `theorem_1_2_homForm` holds unconditionally for every nonempty hypergraph `P.edges.Nonempty`
   (including single-edge hypergraphs, where `n ^ 0 = 1 ≤ mapCost`).
4. **Lemma 7.6 (`paper.md:891`)**: For $\ell = 1$ (unary Kruskal
   operator on a single $n \times r$ matrix), the socket tree has only two leaves (one input socket
   and one output socket) connected by a single edge; its unique flattening matrix has rank $n$
   rather than $n r$ whenever $r \ge 2$ (`Papers.toc_v018a016.lemma_7_6_counterexample_arity_one`).
   Sharp repair: `Papers.toc_v018a016.socketWidth_kruskal_ge` proves the exact socket-width lower
   bound for all `2 ≤ ℓ`, while `Papers.toc_v018a016.mapCost_kruskal_one_ge` directly proves the
   cost lower bound `max (n ^ 1) (n * r) ≤ mapCost` at `ℓ = 1` via input-socket volume, so
   `Papers.toc_v018a016.theorem_1_2_kruskal` holds unconditionally for all `1 ≤ ℓ`, `0 < n`,
   `0 < r`.

## Module Overview

- **Foundations & Concrete Maps**: `Defs.lean`, `RectMatMulExponent.lean`, `NetworkDefs.lean`,
  `Realization.lean`, `ConcreteMaps.lean`, `ExecutionCore.lean`, `SocketTrees.lean`,
  `ExecutionSizeTwo.lean`, `Branchwidth.lean`, `ExecutionTrees.lean`, `AdjacentAndHolant.lean`.
- **Submultiplicativity (§5.1)**: `Submultiplicativity.lean`, `LowRankSubmult.lean`.
- **Upper Bounds (§5.2–§5.8)**:
  - Fast rectangular & power matrix multiplication (§5.2): `MatMulCore.lean`, `MatMulSpecDefs.lean`,
    `MatMulSpecTree.lean`, `MatMulUpperBounds.lean`.
  - General $P$-linear forms (§5.3): `HomFormCore.lean`, `HomFormBase.lean`,
    `HomFormUpperBounds.lean`.
  - $v$-clique forms (§5.4): `CliqueUpperBound.lean`.
  - DFT, group algebras, Yates, zeta/Möbius, and subset-lattice semigroup algebras (§5.5–§5.6):
    `AlgebraicUpperBounds.lean`, `ConvolutionUpperBounds.lean`.
  - Kruskal operator (§5.7): `KruskalCore.lean`, `KruskalSideTree.lean`, `KruskalTree.lean`,
    `KruskalUpperBounds.lean`.
  - Permanent via Ryser's formula (§5.8): `PermanentUpperBound.lean`.
- **Lower Bounds (§6–§7)**: `SocketWidthLowerBound.lean`, `PaddedLowerBound.lean`,
  `ConcreteLowerBounds.lean`.
- **Headline API & Non-Vacuity**: `Main.lean`, `Papers/toc_v018a016.lean`.

## Theorem Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Claim 2.1 (`paper.md:220`) | `branchwidth_completeGraph`, `branchwidth_simpleGraph_le` | `n ≥ 3` matches 1:1; `branchwidth_simpleGraph_le` holds for any finite simple graph. | `hypergraphBranchwidth (completeGraph (Fin n)).toUniformHypergraph = (2 * n + 2) / 3` (`⌈2n/3⌉`). | `TauCeti.UniformHypergraph`, `SimpleGraph.toUniformHypergraph`, `hypergraphBranchwidth`. | Verified at `n = 4` (`bw(K_4) = 3`) in `nonvacuity_K4_homForm`; zero totalization leaks. | `FAITHFUL` |
| Lemma 4.1 / Lemma A.2 (`paper.md:461, 933`) | `exists_minCost_execution_card_le_two` | Arbitrary `HyperTensorNetwork F` over `CommSemiring F` (`Nonempty D.V`). | Existence of a minimum-cost execution whose every contraction has cardinality `≤ 2`. | `HyperTensorNetwork`, `Execution`, `netCost`, `Execution.cost`. | Exact carrier matching §4.1–§4.4; standard Lean axioms only. | `FAITHFUL` |
| Theorem 1.3 / Theorem 5.1 (`paper.md:133, 516`) | `exists_kronPow_execTree`, `mapCost_kronPow_le_amortized`, `theorem_1_3_submultiplicativity` | Any realization `R` of `A` with loopless `R.attach 0`, execution tree `t`, and `k ≥ 1`. | `mapCost (A.kronPow k hk) ≤ a(t)^(k - 1) * c(t)` and `exists_kronPow_execTree` builds the explicit tree `tk` on `R.kronPow k`. | `SocketedMap.kronPow`, `Realization.kronPow`, `execTreeAmortizedCost`, `execTreeCost`, `mapCost`. | Amortized cost matches §5.1 verbatim (both-socket vs one-socket vs zero-socket nodes); jointly exercised by §§5.2–5.6. | `FAITHFUL` |
| Corollary 5.2 (`paper.md:539`) | `mapCost_kronPow_le_rank`, `mapCost_kronPow_le_of_hasTensorRankLe`, `corollary_5_2_counterexample_zero` | Adds sharp `1 ≤ A.tensorRank` (necessary for `A = 0`; disproved without it by `corollary_5_2_counterexample_zero`). | `mapCost (A.kronPow k hk) ≤ max(r, m)^k * min(r, m)` where `r = A.tensorRank`, `m = A.maxSocketVolume`. | `SocketedMap.tensorRank`, `SocketedMap.maxSocketVolume`, `mapCost`. | Counterexample on `ℚ` under standard Lean axioms; exact repair logged in Formalization Notes. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 5.3 / Theorem 1.1(1) (`paper.md:83, 547`) | `lemma_5_3_rectMatMul`, `theorem_1_1_rectMatMul` | Arbitrary field `F`, constants `h > 0`, `ε > 0`, all `n ≥ 1`. | Zero-padded realization & binary execution tree for `matMulMap F n ⌊n^h⌋ n` with cost and op count `≤ C * n^(omegaRect F h + ε)`. | `matMulMap`, `omegaRect` (on `Cslib.Tensor.mm`/`Rank`), `PaddedRealization`, `execTreeOpCount`. | `omegaRank_eq_cslib_omega` links to `Cslib` `omega`; non-vacuity verified in `nonvacuity_rectMatMul_Q`. | `FAITHFUL` |
| Lemma 5.4 (`paper.md:579`) | `lemma_5_4_rectMatMul_ge`, `lemma_5_4_rectMatMul_le` | Arbitrary field `F`, `ε > 0`, `1 ≤ n ≤ r` (part 1) and `1 ≤ r ≤ n` (part 2). | Padded realization & execution tree for `⟨n, r, n⟩` of cost & arith op count `O(n^(ω+ε-1) r)` and `O(n^2 r^(ω+ε-2))`. | `matMulMap`, `omegaRank`, `execTreeArithOpCount`, `IsIdentityVertex`. | Uses identity-vertex contraction (`execTreeArithOpCount`) matching §5.2; zero cost on mode-relabel steps. | `FAITHFUL` |
| Lemma 5.5 (`paper.md:602`) | `lemma_5_5_powMatMul` | Arbitrary field `F`, non-negative integers `a, b, e : ℕ`, `ε > 0`, all `n ≥ 1`. | Padded realization & execution tree for `⟨n^a, n^b, n^e⟩` of cost & arith op count `O(n^(max(a+b, b+e, a+e)(ω+ε)/2))`. | `matMulMap`, `omegaRank`, `PaddedRealization`, `execTreeArithOpCount`. | Covers all 3 sorted-order cases (`a ≤ b ≤ e`, `a ≤ e ≤ b`, `b ≤ a ≤ e`) and full symmetry. | `FAITHFUL` |
| Lemma 5.6 / Theorem 1.1(2) (`paper.md:84, 616`) | `lemma_5_6_homForm`, `lemma_5_6_graph`, `lemma_5_6_homForm_bw_zero`, `theorem_1_1_homForm`, `theorem_1_1_homForm_counterexample_K2` | Arbitrary field `F`, nonempty `k`-uniform hypergraph `P` (`k ≥ 1`, generalizing graphs `k = 2`), `ε > 0`, all `n ≥ 1`. | Padded realization & execution tree for `homFormMap F P n` of cost & op count `O(n^k + n^(bw(P)(ω+ε)/2))` (Lemma 5.6 exact; repairs Theorem 1.1(2) omission at `P = K_2`). | `homFormMap`, `TauCeti.UniformHypergraph`, `hypergraphBranchwidth`, `omegaRank`. | `theorem_1_1_homForm_counterexample_K2` proves `+ n^2` is necessary; non-vacuity on `K_4` in `nonvacuity_K4_homForm`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 5.7 / Theorem 1.1(3) (`paper.md:85, 651`) | `lemma_5_7_cliqueForm`, `theorem_1_1_clique`, `omega_clique_bounds` | Arbitrary field `F`, `v ≥ 3`, `ε > 0`, all `n ≥ 1`. | `ω v / 3 ≤ β ≤ ω v / 3 + (v % 3)` and padded realization & execution tree for `K_v`-form of cost & op count `O(n^(β + ε))`. | `homFormMap`, `SimpleGraph.completeGraph`, `omegaTriple`, `omegaRank`. | Non-vacuity verified on `K_4` over `ℚ` in `nonvacuity_K4_homForm`. | `FAITHFUL` |
| Lemma 5.8 / Theorem 1.1(5a) (`paper.md:90, 663`) | `lemma_5_8_dft_cyclic`, `theorem_1_1_dft_cyclic`, `dftCyclicMap_apply_eq_cslib_dft` | Arbitrary `CommRing F`, `k ≥ 1`, `ρ : F` with `ρ^(2^(k-1)) = -1`. | Realization & execution tree for `dftCyclicMap F k ρ` with cost `≤ 2^(k+1)` and op count `≤ 3 * 2^k * k`. | `dftCyclicMap`, `Cslib.Circuits.Arithmetic.DFT.dft` (proven equal). | Generalizes fields to `CommRing F`; witness on `ZMod 5` at `k = 2, ρ = 2` in `nonvacuity_dft_groupAlg_ZMod5`. | `GENERALIZES` |
| Lemma 5.9 / Theorem 1.1(5b) (`paper.md:90, 701`) | `lemma_5_9_dft_elemAbelian`, `theorem_1_1_dft_elemAbelian` | Arbitrary `CommRing F`, `k ≥ 1`. | Realization & execution tree for `H_2^{⊗ k}` with cost `≤ 2^(k+1)` and op count `≤ 2^(k+1) * k`. | `hadamard2`, `linearMap`, `SocketedMap.kronPow`. | Direct instance of Yates' algorithm (`yates_kronPow_linear`); generalizes fields to `CommRing F`. | `GENERALIZES` |
| Lemma 5.10 / Theorem 1.1(6) (`paper.md:91, 705`) | `lemma_5_10_groupAlg_cyclic`, `lemma_5_10_groupAlg_elemAbelian`, `theorem_1_1_groupAlg_cyclic`, `theorem_1_1_groupAlg_elemAbelian`, `bitBilinearMap_cyclic_eq_cslib_cyclicConv` | Arbitrary `CommRing F` with `IsUnit (2 : F)`, `k ≥ 1` (and `ρ^(2^(k-1)) = -1` for cyclic). | Realizations & execution trees for `F[ℤ_{2^k}]` and `F[ℤ_2^k]` with cost `≤ 2^(k+1)` and op count `≤ 10 * 2^k * k`. | `bitBilinearMap`, `bitsAddCyclic`, `bitsXor`, `Cslib.Circuits.Arithmetic.DFT.cyclicConv`. | Witness on `ZMod 5` at `k = 2` in `nonvacuity_dft_groupAlg_ZMod5`; generalizes fields to `CommRing F`. | `GENERALIZES` |
| §5.6 Yates, Zeta/Möbius, Semigroup Algebras / Theorem 1.1(7) (`paper.md:92, 712–728`) | `yates_kronPow_linear`, `fast_zeta_transform`, `fast_mobius_transform`, `semigroup_inter_product`, `semigroup_union_product`, `theorem_1_1_semigroup_inter`, `theorem_1_1_semigroup_union` | `CommSemiring F` (`s, t, k ≥ 1`) for Yates; `CommRing F` (`k ≥ 1`) for zeta, Möbius, and subset-lattice products. | `O(max(s,t)^(k-1) s t k)` for Yates; `cost ≤ 2^(k+1)` and `opCount ≤ 2^(k+1) k` (resp. `10 * 2^k k`) for zeta/Möbius (resp. `∩`/`∪` products). | `linearMap`, `zeta2`, `mobius2`, `bitBilinearMap`, `bitsAnd`, `bitsOr`. | Witness on `ZMod 5` in `nonvacuity_dft_groupAlg_ZMod5`; generalizes fields to `CommRing F`. | `GENERALIZES` |
| Lemma 5.11 / Theorem 1.1(4) (`paper.md:86, 734`) | `lemma_5_11_kruskal_ge`, `lemma_5_11_kruskal_le`, `theorem_1_1_kruskal` | Arbitrary field `F`, `ℓ ≥ 1`, `ε > 0`, all `n ≥ 1`, `r ≥ 1`. | Padded realization & execution tree for `kruskalMap F ℓ n r` with cost & arith op count `O(max(n^(⌈ℓ/2⌉(ω+ε-1)) r, n^(2⌈ℓ/2⌉) r^(ω+ε-2)))`. | `kruskalMap`, `omegaRank`, `PaddedRealization`, `execTreeArithOpCount`. | Handles both even and odd `ℓ` cleanly; witness at `ℓ = 2, n = 3, r = 4` in `nonvacuity_kruskal_2_3_4`. | `FAITHFUL` |
| Lemma 5.12 (`paper.md:745`) | `lemma_5_12_kruskal_rect` | Arbitrary field `F`, `ℓ ≥ 1`, `ρ > 0`, `ε > 0`, all `n ≥ 1`. | Padded realization & execution tree for `kruskalMap F ℓ n ⌊n^ρ⌋` with cost & arith op count `O(n^(⌈ℓ/2⌉ ω(ρ/⌈ℓ/2⌉) + ε))`. | `kruskalMap`, `omegaRect`, `PaddedRealization`, `execTreeArithOpCount`. | Uses `⌈ℓ/2⌉ = (ℓ + 1) / 2` and `h = ρ / ⌈ℓ/2⌉` matching Lemma 5.12 verbatim. | `FAITHFUL` |
| Lemma 5.13 / Theorem 1.1(8) (`paper.md:93, 755`) | `lemma_5_13_permanent`, `theorem_1_1_permanent` | Arbitrary `CommRing F`, `n ≥ 1`. | Realization & execution tree for `permMap F n` via Ryser's formula with cost `≤ 3 * 2^n` and op count `≤ 17 * 2^n * n`. | `permMap`, `Matrix.permanent`. | Generalizes fields to `CommRing F`; witness at `n = 3` in `nonvacuity_det_perm_3`. | `GENERALIZES` |
| Theorem 1.4 / Claim 6.1 / Lemma 6.2 (`paper.md:144, 776–785`) | `mapCost_toForm_le`, `socketWidth_toForm_eq`, `socketWidth_le_mapCost_of_isForm`, `socketWidth_le_mapCost`, `socketWidth_le_padded_cost`, `theorem_1_4_socketWidth_le_mapCost`, `theorem_1_4_padded` | Arbitrary `SocketedMap F` over a field `F` (`CommSemiring F` for `mapCost_toForm_le`). | `c(F(A)) ≤ c(A)`, `w(F(A)) = w(A)`, `w(F) ≤ c(F)` for forms, hence `w(A) ≤ c(A)` and `w(A) ≤ P.real.cost`. | `SocketedMap.toForm`, `socketWidth`, `socketCutRank`, `mapCost`, `PaddedRealization`. | Proved in full generality via matrix flattening rank along induced socket trees. | `FAITHFUL` |
| Claim 7.1 & Lemma 7.2 / Theorem 1.2(3) (`paper.md:106, 838–842`) | `exists_balanced_edge_socketTree`, `socketWidth_perm_ge`, `socketWidth_det_ge`, `theorem_1_2_perm`, `theorem_1_2_det` | Arbitrary field `F`, `n ≥ 2`. | Balanced cut edge `n/3 ≤ k < 2n/3`, `n.choose ⌈n/3⌉ ≤ w(per), w(det)`, hence `≤ c(per), c(det)`. | `SocketTree`, `permMap`, `detMap`, `Matrix.permanent`, `Matrix.det`. | Non-vacuity witness at `n = 3` over `ℚ` in `nonvacuity_det_perm_3`. | `FAITHFUL` |
| Claim 7.3 & Lemma 7.4 / Theorem 1.2(1a) (`paper.md:104, 864–876`) | `socketCutRank_homForm_ge`, `socketWidth_homForm_ge`, `mapCost_homForm_ge`, `theorem_1_2_homForm`, `theorem_1_2_clique`, `lemma_7_4_counterexample_single_edge` | `socketWidth_homForm_ge` requires `2 ≤ P.edges.card` (sharp by `lemma_7_4_counterexample_single_edge`); `theorem_1_2_homForm` holds for all `P.edges.Nonempty`. | `n^(bw(P)) ≤ w(A)` (for `≥ 2` edges) and `n^(bw(P)) ≤ c(A)` (all nonempty `P`), yielding `n^(⌈2v/3⌉) ≤ c(K_v)` for `v ≥ 3`. | `homFormMap`, `hypergraphBranchwidth`, `socketCutRank`, `socketWidth`, `mapCost`. | Counterexample on `K_2` under standard Lean axioms; witness on `K_4` in `nonvacuity_K4_homForm`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 7.5 / Theorem 1.2(1b) (`paper.md:104, 880`) | `branchwidth_complete_uniformHypergraph`, `theorem_1_2_hyperclique` | `3 ≤ k`, `k < v` (and `n ≥ 1`, arbitrary field `F` for `theorem_1_2_hyperclique`). | `hypergraphBranchwidth (complete k (Fin v)) = v` and `n^v ≤ mapCost (homFormMap F (complete k (Fin v)) n)`. | `TauCeti.UniformHypergraph.complete`, `hypergraphBranchwidth`, `homFormMap`. | Non-vacuity witness at `k = 3, v = 4, n = 2` in `nonvacuity_hyperclique_3_4`. | `FAITHFUL` |
| Lemma 7.6 / Theorem 1.2(2) (`paper.md:105, 891`) | `socketWidth_kruskal_ge`, `mapCost_kruskal_one_ge`, `theorem_1_2_kruskal`, `lemma_7_6_counterexample_arity_one` | `socketWidth_kruskal_ge` requires `2 ≤ ℓ` (sharp by `lemma_7_6_counterexample_arity_one`); `theorem_1_2_kruskal` holds for all `1 ≤ ℓ`, `0 < n`, `0 < r`. | `max(n^ℓ, n^(⌈ℓ/2⌉) r) ≤ w(kruskalMap)` (`ℓ ≥ 2`) and `≤ mapCost (kruskalMap)` (all `ℓ ≥ 1`). | `kruskalMap`, `socketWidth`, `mapCost`. | Counterexample at `ℓ = 1, r ≥ 2` under standard Lean axioms; witness at `ℓ = 2, n = 3, r = 4` in `nonvacuity_kruskal_2_3_4`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma A.1 (`paper.md:913`) | `value_contract` | Arbitrary `HyperTensorNetwork F` over `CommSemiring F`, nonempty `W : Finset D.V`. | `(D.contract W hW).value = D.value` (up to boundary equivalence). | `HyperTensorNetwork.contract`, `HyperTensorNetwork.value`. | Exact invariance proof by distributive law over internal modes. | `FAITHFUL` |
| Lemma A.3 (`paper.md:941`) | `exists_minCost_execution_adjacent` | Loopless, connected `HyperTensorNetwork F` (`Nonempty D.V`). | Existence of a minimum-cost size-`≤ 2` execution contracting only mode-sharing (adjacent) tensor pairs. | `HyperTensorNetwork.IsLoopless`, `IsAdjacentExecTree`, `SharesMode`. | Direct formalization of Appendix A.2's tree-rotation argument. | `FAITHFUL` |
| Appendix A.3 Holant Framework (`paper.md:954`) | `SignatureGrid`, `holant`, `holant_eq_value`, `value_ofCslibTensorNetwork` | Arbitrary `SignatureGrid F S V E` over `CommSemiring F`. | `Ω.holant = Ω.toHyperTensorNetwork.value PEmpty.elim`, and equivalence with `Cslib.TensorNetwork.contract`. | `SignatureGrid`, `HyperTensorNetwork`, `Cslib.TensorNetwork`. | Exact boundary-free reduction matching Appendix A.3 and linking to `CslibFrontier`. | `FAITHFUL` |
