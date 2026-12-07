# Unraveling Attention via Convex Duality: Analysis and Interpretations of Vision Transformers

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Arda Sahiner, Tolga Ergen, Batu Ozturkler, John Pauly, Morteza Mardani,
and Mert Pilanci**, *"Unraveling Attention via Convex Duality: Analysis and Interpretations of
Vision Transformers"*, `arXiv:2205.08078v2` (2022).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
*Unraveling Attention via Convex Duality: Analysis and Interpretations of Vision Transformers*
by Arda Sahiner, Tolga Ergen, Batu Ozturkler, John Pauly, Morteza Mardani, and Mert Pilanci
(`arXiv:2205.08078v2`, `icml2022.tex`, lines 1–1622).

Each numbered entry below concerns a compiled mathematical claim in `arXiv:2205.08078v2` whose
literal statement admits a counterexample under the paper's standing assumptions, is accompanied by
a compiling counterexample on genuine matrix carriers in
`Papers/arxiv_2205_08078/Counterexamples.lean`, and is paired with the sharp amended theorem
proved under standard Lean axioms in `Papers/arxiv_2205_08078/`.

---

### 1. Hyperplane-Arrangement Count Formula `P ≤ 2r (e(n - 1) / r)^r`

- **Compiled source locations (`arXiv:2205.08078v2`)**:
  - Section 2.1, `icml2022.tex:235` (two-layer ReLU MLP background, citing Stanley, 2004; Pilanci
    & Ergen, 2020)
  - Section 3, Theorem 3.3, `icml2022.tex:318`
  - Section 4.1, Theorem 4.2, `icml2022.tex:373`
  - Section 4.2, Theorem 4.5, `icml2022.tex:448`
  - Section 4.2.1, Theorem 4.8, `icml2022.tex:497`
  - Appendix C.3, ReLU token-mixing theorem,
    `icml2022.tex:1505`
- **Note**:
  The paper bounds the number `P := |D|` of distinct homogeneous ReLU hyperplane sign patterns
  `diag(1{X u ≥ 0})` of a matrix `X` of rank `r := rank(X)` by
  `P ≤ 2r (e(n - 1) / r)^r`, where `n` is the number of training samples. Two issues arise:
  1. For a single non-zero sample `n = 1` with `r = 1` (derived from `n - 1` in the inhomogeneous
     hyperplane bound of Stanley, *An Introduction to Hyperplane Arrangements*, IAS/Park City
     Math. Series, vol. 13, 2004, where `n - 1` reflects affine rather than homogeneous central
     arrangements; compare Pilanci & Ergen, ICML 2020, `P ≤ 2 ∑_{k=0}^{r-1} choose(N - 1, k) ≤ 2r (e(N - 1)/r)^r`
     valid only when `N - 1 ≥ r ≥ 1`), the factor `(n - 1)^r` vanishes identically, yielding the
     bound `P ≤ 0`, whereas `|D| ≥ 2` for every non-zero matrix `X`.
  2. In Theorems 3.3, 4.2, 4.5, 4.8, and Appendix C.3 (`eq:permuteformer_relu_convex`), the
     stacked effective data matrix `X` has `N = n s^2` (self-attention), `N = n s d` (MLP-Mixer),
     or `N = n s` (FNO, B-FNO, PoolFormer, FNet) rows rather than `n` rows, so even for `n ≥ 2` the
     row count entering the arrangement bound depends on the spatial token count `s` (and `d` for
     MLP-Mixer), not `n` alone.
- **Lean counterexamples (`Papers/arxiv_2205_08078/Counterexamples.lean`)**:
  - `Papers.arxiv_2205_08078.errata_stanley_bound_single_sample_mlp`: for `n = 1`, `d = 1`, and
    `X = ![![1]]` (`rank(X) = 1`), `(hyperplanePatterns X).card = 2` while
    `2 * 1 * (exp 1 * (1 - 1) / 1)^1 = 0 < 2`.
  - `Papers.arxiv_2205_08078.errata_stanley_bound_multi_row_fno`: for `n = 2` (`Fin 2`),
    `S = ZMod 2` (`s = 2` tokens), `d = 2` (`Fin 2`), `X_0 = Matrix.of (fun p k ↦ if p = 0 ∧ k = 0 then 1 else 0)`,
    and `X_1 = Matrix.of (fun p k ↦ if p = 0 ∧ k = 1 then 1 else 0)`, the stacked circulant matrix
    `fnoStackedCirc X` has rank `4` and `(hyperplanePatterns (fnoStackedCirc X)).card = 16`, while
    `2 * 4 * (exp 1 * (2 - 1) / 4)^4 ≤ 8 < 16`.
- **Amended statements**:
  `Papers.arxiv_2205_08078.card_hyperplanePatterns_le_sum_choose` (`Defs.lean`) and its
  architecture specializations `mhsa_hyperplanePatterns_card_le` (`SelfAttention.lean`),
  `mixer_hyperplanePatterns_card_le` (`MLPMixer.lean`), `fno_card_hyperplanePatterns_le`, and
  `bfno_card_hyperplanePatterns_le` (`FourierNeuralOperator.lean`) prove via the Sauer–Shelah
  shattering theorem that for every matrix `X : Matrix μ d ℝ` of rank `r = X.rank`,
  `(hyperplanePatterns X).card ≤ ∑ k ∈ Finset.Iic X.rank, (Fintype.card μ).choose k`, using the
  exact row cardinality `Fintype.card μ` (`n s^2`, `n s d`, or `n s`) and holding unconditionally
  for all `n ≥ 0` and `r ≥ 0`.

---

### 2. Critical Head-Count Bound `m* ≤ n min{...}` Omitting the Spatial Token Dimension `s`

- **Compiled source locations (`arXiv:2205.08078v2`)**:
  - Section 3, Theorem 3.3, `icml2022.tex:319` (`m* ≤ n min{d^2, dc}`)
  - Section 4.1, Theorem 4.2, `icml2022.tex:374` (`m* ≤ n min{s^2, dc}`)
  - Section 4.2, Theorem 4.5, `icml2022.tex:448` (`m* ≤ n min{sd, c}`)
  - Section 4.2.1, Theorem 4.8, `icml2022.tex:497` (`m* ≤ (n/B) min{sd, c}`)
  - Appendix C.3, ReLU token-mixing theorem,
    `icml2022.tex:1505` (`m* ≤ n min{d, c}`)
  - Appendix A.1, Lemma A.2, `icml2022.tex:616, 640` (states *"for some
    `m*` ... where `m*` is the dimension of the constraints"*)
- **Note**:
  In Lemma A.2 (`icml2022.tex:626`), the primal prediction variables are the `n` matrix outputs
  `R_i = ∑_{j=1}^m g(X_i; W_{1j}) W_{2j} ∈ ℝ^{s × c}` (`i = 1, ..., n`), which lie in a real vector
  space of dimension `n s c` (or `n s (c / B)` per block in B-FNO). Conic Carathéodory
  discretization of the semi-infinite dual constraint (Shapiro, *Optimization* 58(2):133–161, 2009)
  therefore requires `m* ≤ n s c` heads (or bounded by the sum of optimal cone-factorization ranks
  `∑_{j=1}^P r_j ≤ P min{p, q}`, as in Appendix A.4 `icml2022.tex:804–815`). Writing
  `m* ≤ n min{sd, c}` (or `n min{d^2, dc}`, `n min{s^2, dc}`, `n min{d, c}`) omits the spatial
  token count `s`: whenever `s ≥ 2` and `c = 1`, `n min{sd, c} = n`, whereas a single ReLU head at
  `n = 1` produces `reluVec(...) * v^⊤` whose `s` token predictions all share the sign of the scalar
  `v ∈ ℝ` and therefore cannot match targets of opposite signs across tokens.
- **Lean counterexample (`Papers/arxiv_2205_08078/Counterexamples.lean`)**:
  `Papers.arxiv_2205_08078.errata_relu_fno_head_bound_omits_tokens`: on `n = 1` (`ι = Unit`),
  `s = 2` (`S = ZMod 2`), `d = 1` (`d = Unit`), `c = 1` (`c = Unit`), data `X_1 = ![![1], ![0]]`,
  target `Y_1 = ![![1], ![-1]]`, convex squared Frobenius loss `L(R, Y_0) = ‖R - Y_0‖_F^2`, and
  positive weight decay `β = 1 / 10 > 0`, the paper's bound gives `n min{sd, c} = 1`, yet at
  `m = 1` the primal optimal value is at least `1` while the convex optimal value is at most
  `1 / 5`, exhibiting a strict duality gap `convexVal ≤ 1 / 5 < 1 ≤ primalVal(m = 1)`. At
  `m = 2 = n s c`, exact strong duality holds.
- **Amended statements**:
  - Prediction-space Carathéodory bound `Fintype.card ι * Fintype.card s * Fintype.card c ≤ m`
    (`n s c ≤ m`, and `n s c_blk ≤ m` per block for B-FNO): proved in `lem_duality`
    (`ConicCaratheodory.lean`), `reluArchPrimalVal_eq_convexVal` and `lem_duality_relu`
    (`ReluDuality.lean`), `theo_relu_attention` (`SelfAttention.lean`), `theo_relu_mlpmixer` and
    `theo_permuteformer_relu` (`MLPMixer.lean`), and `theo_relu_fno` and `theo_relu_bfno`
    (`FourierNeuralOperator.lean`).
  - Cone-factorization rank bound `∑_j r_j ≤ m`: proved in `primal_of_cone_factorization`
    (`ReluDuality.lean`), `mhsaRelu_cone_factorization` (`SelfAttention.lean`),
    `mixerRelu_cone_factorization` (`MLPMixer.lean`), and `fnoRelu_primal_of_cone_factorization`
    (`FourierNeuralOperator.lean`).

---

### 3. Gated-ReLU Unit-Multiplicity Nuclear-Norm Relaxation Gap when `min{p, q} ≥ 2`

- **Compiled source locations (`arXiv:2205.08078v2`)**:
  - Section 2.1, eq. (8), `icml2022.tex:255–257` (two-layer Gated-ReLU MLP)
  - Appendix C.2.1, Gated-ReLU Self-Attention theorem,
    `icml2022.tex:1226–1289`
  - Appendix C.2.2, Gated-ReLU MLP-Mixer theorem,
    `icml2022.tex:1292–1359`
  - Appendix C.2.3, Gated-ReLU FNO theorem,
    `icml2022.tex:1362–1402`
  - Appendix C.2.4, Gated-ReLU B-FNO theorem,
    `icml2022.tex:1405–1449`
  - Appendix C.3, Gated-ReLU token-mixing theorem,
    `icml2022.tex:1550–1590`
- **Note**:
  In the Gated-ReLU primal objective with `m` fixed distinct gates `{h_j}_{j=1}^m` and one head
  `(W_{1j}, W_{2j})` per gate `j`, the `j`-th head contributes a single rank-`≤ 1` matrix
  `vec(W_{1j}) vec(W_{2j})^⊤` under gate mask `D_j`. In the Appendix C.2 proofs (e.g.
  `icml2022.tex:1252` vs. `1244`, `1314`, `1377`, `1424`, `1565`), Lemma A.2 is invoked per gate
  `j ∈ [m]`, replacing each rank-1 outer product with an unconstrained-rank matrix `Z_j ∈ ℝ^{p × q}`
  penalized by `β ‖Z_j‖_*`. Whenever `min{p, q} ≥ 2`, `Z_j` can have rank `≥ 2`, which a single
  primal head assigned to gate `h_j` cannot realize; consequently, the nuclear-norm convex program
  is a strict lower bound on the unit-multiplicity primal program in general, and exact equality
  holds either when `min{p, q} ≤ 1` (e.g. scalar output `c = 1` in MLPs/FNO/PoolFormer) or when
  each fixed gate pattern `h_g` is replicated across `r ≥ min{p, q}` primal heads.
- **Lean counterexample (`Papers/arxiv_2205_08078/Counterexamples.lean`)**:
  `Papers.arxiv_2205_08078.errata_gated_mlp_unit_multiplicity_gap`: for `n = d = c = 2`
  (`Fin 2`), `X = I_2`, `Y = I_2`, convex loss `L(R, Y_0) = ‖R - Y_0‖_F^2`, `β = 1 / 10 > 0`, and
  `m = 1` gate `h_1 = [1, 1]^⊤` (`D_1 = I_2`), the convex objective at `Z_1 = I_2` (`‖I_2‖_* = 2`)
  attains `1 / 5`, whereas every single-neuron primal prediction `u v^⊤` has rank `≤ 1` and
  satisfies `‖u v^⊤ - I_2‖_F^2 ≥ 1`, yielding a strict gap
  `gatedMLPConvexVal ≤ 1 / 5 < 1 ≤ gatedMLPPrimalVal`.
- **Amended statements**:
  In `GatedReluDuality.lean`, `SelfAttention.lean`, `MLPMixer.lean`, and
  `FourierNeuralOperator.lean`, every Gated-ReLU architecture is proved in three sharp forms:
  1. **Unconditional convex lower bound** (`convex ≤ primal` for any `m` gates at unit
     multiplicity): `gatedMLP_convex_le_primal`, `mhsaGated_convex_le_primal`,
     `mixerGated_convex_le_primal`, `fnoGated_convex_le_primal`, `bfnoGated_convex_le_primal`,
     `permuteformerGated_convex_le_primal`.
  2. **Exact convex = Fenchel dual equivalence**: `gatedArchConvexVal_eq_dualVal`,
     `mhsaGated_convex_eq_dual`, `mixerGated_convex_eq_dual`, `fnoGated_convex_eq_dual`.
  3. **Exact primal = convex strong duality** at unit multiplicity when `min{p, q} ≤ 1`
     (`*_primal_eq_convex_of_card_le_one`) and for general dimensions whenever each gate has head
     multiplicity `r ≥ min{p, q}` (`gatedMLP_multiplicity_eq_convex`,
     `mhsaGated_multiplicity_eq_convex`, `mixerGated_multiplicity_eq_convex`,
     `fnoGated_multiplicity_eq_convex`, `bfnoGated_multiplicity_eq_convex`,
     `permuteformerGated_multiplicity_eq_convex`).

---

### 4. Unregularized (`β = 0`) Equivalence of Linear Self-Attention and Linear MLP Requires `n = 1`

- **Compiled source location (`arXiv:2205.08078v2`)**:
  - Section 3, prose remark following Theorem 3.1, `icml2022.tex:291`:
    *"We note that when `β = 0`, the linear self-attention model (13) is equivalent to the linear
    two-layer MLP (6)."*
- **Note**:
  In the convex linear self-attention program (`eq:mhsa_linear_convex`, eq. (13)), sample `i`'s
  prediction is `∑_{k, ℓ} G_i[k, ℓ] X_i Z^{(k, ℓ)} = X_i (∑_{k, ℓ} (X_i^⊤ X_i)[k, ℓ] Z^{(k, ℓ)})`,
  which is cubic in `X_i`, whereas in a multi-sample linear MLP (`∑_{i=1}^n L(X_i W, Y_i)`) the
  prediction `X_i W` is linear in `X_i`. For a single sample `n = 1` (the setting in which eq. (6),
  `eq:linear_mlp_convex`, is written on a single matrix `X`), `W := ∑_{k, ℓ} G_1[k, ℓ] Z^{(k, ℓ)}`
  ranges over precisely the same image `{X_1 W : W ∈ ℝ^{d × c}}`, so the two models coincide. For
  `n ≥ 2` samples that are scalar multiples `X_2 = 2 X_1`, however, linear self-attention scales
  predictions by `2^3 = 8` while a linear MLP scales predictions by `2`.
- **Lean counterexample (`Papers/arxiv_2205_08078/Counterexamples.lean`)**:
  `Papers.arxiv_2205_08078.errata_mhsa_beta_zero_multi_sample_neq_mlp`: for `n = 2` (`ι = Fin 2`),
  `s = d = c = 1` (`Fin 1`), `X_1 = ![![1]]`, `X_2 = ![![2]]`, `Y_1 = ![![1]]`, `Y_2 = ![![8]]`,
  and convex loss `L(R, Y_0) = ‖R - Y_0‖_F^2` at `β = 0`, linear self-attention achieves exact zero
  loss (`mhsaLinearConvexVal = 0` at `Z = ![![1]]`), whereas `∑_{i=1}^2 ‖X_i W - Y_i‖_F^2 ≥ 36 / 5`
  for all `W ∈ ℝ^{1 × 1}`.
- **Formalized statement**:
  `Papers.arxiv_2205_08078.mhsaLinear_eq_linearMLP_of_beta_zero_single` (`SelfAttention.lean`)
  proves exact equality between `mhsaLinearConvexObj` and `linearMLPConvexObj` at `β = 0` on any
  single sample `(X, Y)` of arbitrary token, feature, and output dimensions `(s, d, c)`.

---

### Minor Typographical Conventions Normalized Silently

The following localized index/dimension slips in `icml2022.tex` are clear from the surrounding
equations and Appendix proofs and are normalized directly in the formal definitions:

1. **Section 2.1, eq. (2) (`icml2022.tex:227`)**: `\min_{\vec{w}_{2j}, \vec{w}_{2j}}` is normalized
   to minimization over `(w_{1j}, w_{2j})` (`reluMLPPrimalObj`).
2. **Section 3, Theorem 3.3, eq. `eq:mhsa_relu_convex` (`icml2022.tex:322`)**: the regularizer sum
   `\beta \sum_{j=1}^m \|\vec{Z}_j\|_{*, \mathrm{K}_j}` is normalized to `\sum_{j=1}^P` over all
   hyperplane patterns `P`, matching the data-fit sum in line 321 and the proof's final equation in
   Appendix A.4 (`icml2022.tex:800`).
3. **Section 4.1, Theorem 4.2 (`icml2022.tex:377`)**: `\vec{I}_{nd}` in `\vec{K}_j := (2\vec{D}_j - \vec{I}_{nd})\vec{X}`
   is normalized to `\vec{I}_{nsd}` to match the `nsd × s^2` stacked matrix
   `[X_1^⊤ ⊗ I_s; ...; X_n^⊤ ⊗ I_s]` (`mixerStackedKron`).
4. **Section 4.2.1 & Appendix C.2.4 (`icml2022.tex:471, 478, 482, 497` and `500, 1413`)**: in B-FNO,
   Lemma 4.6 (`icml2022.tex:468`) introduces `m / B` heads per block (`m` total heads across `B`
   blocks), while lines 471 and 478 write `\sum_{j=1}^m` per block; the formalization parameterizes
   `m` explicitly as the per-block head count (`Fin m` per block `b : B`), so `m_per_block ≥ min{s d_blk, c_blk}`
   in `theo_linear_bfno` matches `(1/B) min{sd, c}` for total heads `B · m_per_block`. Subscript
   order `\vec{Z}_{j, b}` vs. `\vec{Z}_{b, j}` (`icml2022.tex:500, 1413`) is unified consistently.
5. **Appendix C.3, Gated-ReLU theorem (`icml2022.tex:1554`)**: `\{\vec{D}_j\}_{j=1}^P` for `m`
   fixed gates `\{\vec{h}_j\}_{j=1}^m` is indexed over the `m`-gate index set `J` (`j ∈ [m]`),
   matching eq. `eq:permuteformer_gated_relu_convex` (`icml2022.tex:1558`).

## Source & Attribution

- **Title**: *Unraveling Attention via Convex Duality: Analysis and Interpretations of Vision Transformers*
- **Author(s)**: Arda Sahiner, Tolga Ergen, Batu Ozturkler, John Pauly, Morteza Mardani, Mert Pilanci
- **Copyright**: Copyright © 2022 Arda Sahiner, Tolga Ergen, Batu Ozturkler, John Pauly, Morteza Mardani, Mert Pilanci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.08078 (`arXiv:2205.08078v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized content**: Covers every mathematical definition, construction, lemma, theorem,
  corollary, equation, and analytical figure property across:
  - **Section 2 & Appendix C.1**: Frobenius, spectral, nuclear, and Minkowski-gauge constrained
    nuclear norms (`‖Z‖_{*, K}`), hyperplane sign-pattern arrangements and their Sauer–Shelah rank
    bound, Figure 2 (`fig:cvx-hull`) symmetry breaking on `2 × 2` matrices, and two-layer Linear,
    ReLU, and Gated-ReLU MLP convex equivalences.
  - **Appendix A.1**: Weight-decay rescaling equivalence (`lem:rescaling`), supporting-hyperplane
    conic Carathéodory discretization, Fenchel–Moreau biconjugation strong duality (`lem:duality`),
    compact-SVD primal weight reconstruction, and block-diagonal nuclear-norm pinching.
  - **Section 3, Appendices A.2–A.4 & Appendix C.2.1**: Multi-Head Self-Attention (MHSA) QKVW
    reparameterization, `1 / √d` weight-decay scaling equivalence, linear MHSA nuclear-norm duality
    and SVD solution bijection (`theo:lin_attention`), single-sample `β = 0` equivalence with a
    linear MLP, uncorrelated-feature block-diagonal Gram reduction (`cor:lin_attention`), ReLU MHSA
    constrained-nuclear duality and local correlation decomposition (`theo:relu_attention`,
    eq. (16)), and Gated-ReLU MHSA (`eq:mhsa_gated_relu_convex`).
  - **Section 4.1, Appendices A.5–A.6 & Appendices C.2.2, C.3**: Linear, ReLU, and Gated-ReLU
    MLP-Mixer convex duality (`theo:linear_mlpmixer`, `theo:relu_mlpmixer`,
    `eq:mlp_mixer_gated_relu_convex`), column-permuted interpretations (eqs. (19), (21)), and
    generic `h(X_i)` token-mixing convex duality specialized to PoolFormer and FNet
    (`sec:extensions`).
  - **Section 4.2, Appendices A.7–A.12 & Appendices C.2.3–C.2.4**: Two-dimensional Kronecker DFT
    (`F_h ⊗ F_w`) unitarity and circular-convolution theorem, spectral-to-spatial circulant
    reductions for FNO (`lem:fno`) and Block-Diagonal FNO (`lem:bfno`), and Linear, ReLU, and
    Gated-ReLU convex duality for FNO and B-FNO (`theo:linear_fno`, `theo:relu_fno`,
    `theo:linear_bfno`, `theo:relu_bfno`, `eq:fno_gated_relu_convex`, `eq:bfno_gated_relu_convex`).
  - **Appendix B (`icml2022.tex:1163–1176`)**: Burer–Monteiro low-rank factorization equivalence
    (`eq:bm_orig`, `eq:bm_ncvx`) and the operator-norm gradient stationarity qualification theorem
    (`icml2022.tex:1173–1175`).
- **Out-of-scope empirical sections**: Section 5 (*Numerical Results*, `icml2022.tex:510–547`) and
  the empirical experimental tables and training hyperparameters in Appendix B (`Tables 1–3`,
  `icml2022.tex:1130–1162, 1177–1208`, reporting CIFAR-100 / ImageNet-1k transfer-learning
  accuracies) contain no mathematical statements to formalize.
- **Statement repairs**: Four statement discrepancies in `arXiv:2205.08078v2` (the `2r(e(n-1)/r)^r`
  arrangement count formula at `n = 1` / multi-token rows, the missing spatial factor `s` in
  `m* ≤ n min{...}` for ReLU multi-token architectures, per-gate head multiplicity `r ≥ min{p, q}`
  for Gated-ReLU strong duality, and single-sample `n = 1` scope for the `β = 0` linear MHSA = MLP
  remark) are documented with compiling genuine-carrier counterexamples in
  `## Formalization Notes` and `Papers/arxiv_2205_08078/Counterexamples.lean`.

## Shared Mathematical Carriers

All declarations live inside `namespace Papers.arxiv_2205_08078` and are stated directly on
shared upstream carriers:

- **Matrices, Kronecker products & calculus (`Mathlib`)**: `Matrix`, `Matrix.kroneckerMap` (`⊗ₖ`),
  `Matrix.rank`, `Matrix.trace`, `ConvexOn`, `HasFDerivAt`, `fderiv`, `egauge`, and Sauer–Shelah
  shattering (`Finset.card_le_card_shatterer`).
- **Convex duality & separation (`TauCeti`)**: `TauCeti.fenchelConjugate`
  (`TauCeti.Analysis.Convex.FenchelMoreau`) and strict epigraph hyperplane separation
  `TauCeti.exists_affine_le_of_lt` (`TauCeti.Analysis.Convex.Caratheodory`).
- **Nuclear norm, compact SVD & 2D rectangular DFT (`PaperLib`)**: `Matrix.nuclearNorm`,
  `Matrix.exists_compactSVD_pos`, `Matrix.exists_polar_factor_trace_eq`, and Burer–Monteiro
  variational identities (`PaperLib.Analysis.Matrix.NuclearNorm`), together with `ZMod.dft2D`
  (`PaperLib.Analysis.Fourier.RectangularDFT`) and `Real.relu`
  (`PaperLib.Analysis.Approximation.BarronRidge`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2205_08078.lean` | Top-level root module re-exporting all ten leaf modules |
| `Papers/arxiv_2205_08078/Defs.lean` | Matrix norms, ReLU/gated masks, hyperplane arrangements, Sauer–Shelah rank bound, constrained nuclear norm `‖Z‖_{*, K}`, Figure 2 symmetry breaking, §2.1 MLP objectives |
| `Papers/arxiv_2205_08078/DualityEngine.lean` | Lemma A.1 rescaling, Fenchel–Moreau master duality, general linear SVD convex-duality & solution-recovery engine, block-diagonal nuclear-norm pinching |
| `Papers/arxiv_2205_08078/ConicCaratheodory.lean` | Supporting-hyperplane conic Carathéodory theorem and general continuous positively-1-homogeneous Lemma A.2 (`lem_duality`) |
| `Papers/arxiv_2205_08078/ReluDuality.lean` | General & block-separable ReLU 4-way strong duality (`lem_duality_relu`), global optimal primal recovery, and cone-factorization weight reconstruction |
| `Papers/arxiv_2205_08078/GatedReluDuality.lean` | General & block-separable Gated-ReLU lower bounds, dual equivalence, rank-1 & multiplicity strong duality, and §2.1 Linear/ReLU/Gated-ReLU MLP theorems |
| `Papers/arxiv_2205_08078/BurerMonteiro.lean` | Appendix B canonical matrix Fréchet gradient (`matrixGrad`), Burer–Monteiro rank equivalence, and stationarity qualification theorem |
| `Papers/arxiv_2205_08078/SelfAttention.lean` | Section 3 & Appendix C.2.1 QKVW merge, `1 / √d` scaling, Linear/Block-Diagonal/ReLU/Gated-ReLU Multi-Head Self-Attention duality and local correlation |
| `Papers/arxiv_2205_08078/MLPMixer.lean` | Section 4.1 & Appendices C.2.2, C.3 Linear/ReLU/Gated-ReLU MLP-Mixer, column-permuted programs, PoolFormer, and FNet |
| `Papers/arxiv_2205_08078/FourierNeuralOperator.lean` | Section 4.2 & Appendices C.2.3–C.2.4 2D Kronecker DFT circular convolution (`lem_fno`, `lem_bfno`) and FNO / B-FNO convex duality |
| `Papers/arxiv_2205_08078/Counterexamples.lean` | Compiling counterexamples for all four `## Formalization Notes` items plus concrete non-degenerate intended-domain joint non-vacuity checks |

## Source-to-Lean Correspondence

| Source Item (`icml2022.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| §2.1 Hyperplane arrangement bound (L235) | `card_hyperplanePatterns_le_sum_choose` | `Defs.lean` |
| §2.1 & App. C.1 Constrained nuclear norm & Fig. 2 (`const_nuc_norm`, `fig:cvx-hull`, L237–239, 1210–1221) | `constrainedNuclearNorm`, `fig2_constrainedNuclearNorm_symmetry_breaking` | `Defs.lean` |
| §2.1 Linear, ReLU, and Gated-ReLU MLPs (`eq:relu_mlp_convex`, `eq:linear_mlp_convex`, eq. (8)) | `linearMLP_primal_eq_convex`, `reluMLP_primal_eq_convex`, `gatedMLP_convex_le_primal`, `gatedMLP_primal_eq_convex_of_card_le_one`, `gatedMLP_multiplicity_eq_convex` | `GatedReluDuality.lean` |
| §3 QKVW merge & `1 / √d` scaling (`eq:mhsa_original`, `eq:mhsa_opt_primal`, L268–280, 649) | `mhsaQKVWForward_eq_mhsaMergedForward`, `mhsaSqrtScaledLinearPrimalVal_eq`, `mhsaSqrtScaledReluPrimalVal_eq` | `SelfAttention.lean` |
| Theorem 3.1 (`theo:lin_attention`, L283–289) & App. A.2 SVD bijection | `theo_lin_attention`, `mhsaLinear_duality_chain`, `mhsaLinear_svd_recovery`, `mhsaLinear_primal_to_convex_recovery` | `SelfAttention.lean` |
| §3 `β = 0` Linear MHSA = Linear MLP remark (L291) | `mhsaLinear_eq_linearMLP_of_beta_zero_single` | `SelfAttention.lean` |
| Corollary 3.2 (`cor:lin_attention`, L294–299) & App. A.3 pinching | `sum_sigmaBlockExtract_nuclearNorm_le`, `cor_lin_attention_convex`, `cor_lin_attention` | `DualityEngine.lean`, `SelfAttention.lean` |
| Theorem 3.3 (`theo:relu_attention`, L309–325), eq. (16) (L336), & App. A.4 | `theo_relu_attention`, `mhsaRelu_duality_chain`, `mhsaMaskedGramBlock_eq_local_corr`, `mhsaRelu_optimal_primal_recovery`, `mhsaRelu_cone_factorization` | `SelfAttention.lean` |
| Theorem 4.1 (`theo:linear_mlpmixer`, L352–360) & permuted eq. (19) (L363–365) | `theo_linear_mlpmixer`, `mixerLinear_duality_chain`, `mixerLinearUnpermConvexVal_eq_perm`, `mixerLinear_svd_recovery` | `MLPMixer.lean` |
| Theorem 4.2 (`theo:relu_mlpmixer`, L367–384) & permuted eq. (21) (L386–389) | `theo_relu_mlpmixer`, `mixerRelu_duality_chain`, `mixerReluUnpermConvexVal_eq_perm`, `mixerRelu_optimal_primal_recovery`, `mixerRelu_cone_factorization` | `MLPMixer.lean` |
| Lemma 4.3 (`lem:fno`, L415–421) & App. A.7 | `dft2D_conv2D`, `lem_fno`, `lem_fno_merged_surjective` | `FourierNeuralOperator.lean` |
| Theorem 4.4 (`theo:linear_fno`, L435–440) & Theorem 4.5 (`theo:relu_fno`, L442–454) | `theo_linear_fno`, `theo_linear_fno_four_way_duality`, `fnoLinear_exists_primal_of_convex`, `theo_relu_fno`, `theo_relu_fno_four_way_duality`, `fnoRelu_exists_optimal_primal`, `fnoRelu_primal_of_cone_factorization` | `FourierNeuralOperator.lean` |
| Lemma 4.6 (`lem:bfno`, L467–474) & App. A.10 | `lem_bfno`, `bfnoParamEquiv` | `FourierNeuralOperator.lean` |
| Theorem 4.7 (`theo:linear_bfno`, L481–489) & Theorem 4.8 (`theo:relu_bfno`, L491–507) | `theo_linear_bfno`, `bfnoLinear_exists_primal_of_convex`, `theo_relu_bfno` | `FourierNeuralOperator.lean` |
| Lemma A.1 (`lem:rescaling`, L586–609) | `lem_rescaling_ereal`, `lem_rescaling_sInf` | `DualityEngine.lean` |
| Lemma A.2 (`lem:duality`, L611–645) | `lem_duality`, `lem_duality_linear`, `lem_duality_relu` | `ConicCaratheodory.lean`, `DualityEngine.lean`, `ReluDuality.lean` |
| Appendix B Burer–Monteiro & qualification (`eq:bm_orig`, `eq:bm_ncvx`, L1163–1176) | `bmOrig_le_bmNcvx`, `bmOrig_eq_bmNcvx_of_rank_le`, `bm_globalMin_of_stationary_and_opNorm_grad_le` | `BurerMonteiro.lean` |
| Appendix C.2.1–C.2.4 Gated-ReLU MHSA, MLP-Mixer, FNO, B-FNO (L1225–1449) | `mhsaGated_multiplicity_eq_convex`, `mixerGated_multiplicity_eq_convex`, `fnoGated_multiplicity_eq_convex`, `bfnoGated_multiplicity_eq_convex` (+ `*_convex_le_primal`, `*_convex_eq_dual`) | `SelfAttention.lean`, `MLPMixer.lean`, `FourierNeuralOperator.lean` |
| Appendix C.3 Generic `h(X_i)`, PoolFormer, & FNet (`sec:extensions`, L1451–1590) | `theo_permuteformer_linear`, `theo_permuteformer_relu`, `permuteformerGated_multiplicity_eq_convex`, `poolFormer_linear_primal_eq_convex`, `poolFormer_relu_primal_eq_convex`, `fnet_linear_primal_eq_convex`, `fnet_relu_primal_eq_convex` | `MLPMixer.lean` |
| Formalization notes counterexamples & intended-domain non-vacuity | `errata_stanley_bound_single_sample_mlp`, `errata_stanley_bound_multi_row_fno`, `errata_relu_fno_head_bound_omits_tokens`, `errata_gated_mlp_unit_multiplicity_gap`, `errata_mhsa_beta_zero_multi_sample_neq_mlp`, `nonvacuity_*` | `Counterexamples.lean` |
